/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Carve
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0TryFromAv
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

/-!
# Certified Real-Boot Crypto Wrappers (`DECOMP`, `VERIFY_ST`, `VERIFY_PH`)
(`FiveCoreBoot0CryptoWrap`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`) composing avoidance
(`FiveCoreBoot0OuterAvoid`)
with full semantic RFC 8032 / curve25519 correctness (`Boot0Ed25519Finale`,
`FiveCoreBoot0CryptoCerts`)
for all 10 real-boot crypto calls (`DECOMP`, `VERIFY_ST`, and `VERIFY_PH` slots `0..3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (fin4_cases_mk)

private theorem cw_out_sub {a lo hi lo' hi' : Nat} (h : a < lo ∨ hi ≤ a)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : a < lo' ∨ hi' ≤ a :=
  h.imp (fun hlt => Nat.lt_of_lt_of_le hlt h1) (Nat.le_trans h2)

private theorem cw_out_mid {a lo m1 m2 hi o1 o2 : Nat}
    (h : a < lo ∨ (m1 ≤ a ∧ a < m2) ∨ hi ≤ a)
    (h1 : lo ≤ o1) (h2 : o2 ≤ m1 ∨ m2 ≤ o1) (h3 : o2 ≤ hi) : a < o1 ∨ o2 ≤ a := by
  rcases h with h | ⟨hlo, hhi⟩ | h
  · exact Or.inl (Nat.lt_of_lt_of_le h h1)
  · rcases h2 with h2 | h2
    · exact Or.inr (Nat.le_trans h2 hlo)
    · exact Or.inl (Nat.lt_of_lt_of_le hhi h2)
  · exact Or.inr (Nat.le_trans h3 h)

private theorem cw_out_mid_sub {a lo hi lo' m1 m2 hi' : Nat} (h : a < lo ∨ hi ≤ a)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : a < lo' ∨ (m1 ≤ a ∧ a < m2) ∨ hi' ≤ a :=
  match h with
  | Or.inl hlt => Or.inl (Nat.lt_of_lt_of_le hlt h1)
  | Or.inr hge => Or.inr (Or.inr (Nat.le_trans h2 hge))

private theorem cw_out_mid_of_not_in2 {a l1 h1 l2 h2 : Nat} (_h12 : h1 ≤ l2)
    (hn1 : ¬(l1 ≤ a ∧ a < h1)) (hn2 : ¬(l2 ≤ a ∧ a < h2)) :
    a < l1 ∨ (h1 ≤ a ∧ a < l2) ∨ h2 ≤ a :=
  match Nat.lt_or_ge a l1 with
  | Or.inl h => Or.inl h
  | Or.inr hge1 =>
    have hgeH1 : h1 ≤ a := Nat.le_of_not_lt fun hlt => hn1 ⟨hge1, hlt⟩
    match Nat.lt_or_ge a l2 with
    | Or.inl h => Or.inr (Or.inl ⟨hgeH1, h⟩)
    | Or.inr hge2 => Or.inr (Or.inr (Nat.le_of_not_lt fun hlt => hn2 ⟨hge2, hlt⟩))

private theorem cw_out_mid_of_not_in3 {a l1 h1 l2 h2 h3 : Nat}
    (hn1 : ¬(l1 ≤ a ∧ a < h1)) (hn2 : ¬(l2 ≤ a ∧ a < h2)) (hn3 : ¬(h2 ≤ a ∧ a < h3)) :
    a < l1 ∨ (h1 ≤ a ∧ a < l2) ∨ h3 ≤ a :=
  match Nat.lt_or_ge a l1 with
  | Or.inl h => Or.inl h
  | Or.inr hge1 =>
    have hgeH1 : h1 ≤ a := Nat.le_of_not_lt fun hlt => hn1 ⟨hge1, hlt⟩
    match Nat.lt_or_ge a l2 with
    | Or.inl h => Or.inr (Or.inl ⟨hgeH1, h⟩)
    | Or.inr hge2 =>
      have hgeH2 : h2 ≤ a := Nat.le_of_not_lt fun hlt => hn2 ⟨hge2, hlt⟩
      Or.inr (Or.inr (Nat.le_of_not_lt fun hlt => hn3 ⟨hgeH2, hlt⟩))

private theorem cw_sub_ge_of_out {a b : BitVec 32} {lo len : Nat} (hB : b.toNat = lo)
    (hLen : lo + len ≤ 2 ^ 32) (hOut : a.toNat < lo ∨ lo + len ≤ a.toNat) :
    len ≤ (a - b).toNat := by
  rw [BitVec.toNat_sub, hB]
  rcases hOut with hlt | hge
  · have hSlt : 2 ^ 32 - lo + a.toNat < 2 ^ 32 := by
      have h1 : 2 ^ 32 - lo + a.toNat < 2 ^ 32 - lo + lo := Nat.add_lt_add_left hlt _
      rwa [Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right lo len) hLen)] at h1
    rw [Nat.mod_eq_of_lt hSlt]
    exact Nat.le_trans (Nat.le_sub_of_add_le (Nat.add_comm lo len ▸ hLen)) (Nat.le_add_right _ _)
  · have hLoLeA : lo ≤ a.toNat := Nat.le_trans (Nat.le_add_right lo len) hge
    have hEq : 2 ^ 32 - lo + a.toNat = (a.toNat - lo) + 2 ^ 32 := by
      have h1 : 2 ^ 32 - lo + a.toNat = 2 ^ 32 - lo + (lo + (a.toNat - lo)) :=
        congrArg (2 ^ 32 - lo + ·) (Nat.add_sub_of_le hLoLeA).symm
      rw [h1, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right lo len) hLen),
          Nat.add_comm]
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt)]
    exact Nat.le_sub_of_add_le (Nat.add_comm lo len ▸ hge)

private theorem cw_sub_lt_of_in {a b : BitVec 32} {lo len : Nat} (hB : b.toNat = lo)
    (hLo : lo ≤ 2 ^ 32) (hIn : lo ≤ a.toNat ∧ a.toNat < lo + len) : (a - b).toNat < len := by
  rw [BitVec.toNat_sub, hB]
  have hEq : 2 ^ 32 - lo + a.toNat = (a.toNat - lo) + 2 ^ 32 := by
    have h1 : 2 ^ 32 - lo + a.toNat = 2 ^ 32 - lo + (lo + (a.toNat - lo)) :=
      congrArg (2 ^ 32 - lo + ·) (Nat.add_sub_of_le hIn.1).symm
    rw [h1, ← Nat.add_assoc, Nat.sub_add_cancel hLo, Nat.add_comm]
  rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt)]
  exact Nat.sub_lt_left_of_lt_add hIn.1 (Nat.add_comm lo len ▸ hIn.2)

private theorem cw_bv32_add2 {base : BitVec 32} {bVal o1 o2 : Nat}
    (hB : base.toNat = bVal) (hNw : bVal + o1 + o2 < 2 ^ 32) :
    (base + BitVec.ofNat 32 o1 + BitVec.ofNat 32 o2).toNat = bVal + o1 + o2 := by
  have h1 : (base + BitVec.ofNat 32 o1).toNat = bVal + o1 := by
    rw [vc_bv32_add_ofNat (hB ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ o2) hNw), hB]
  rw [vc_bv32_add_ofNat (h1 ▸ hNw), h1]

private theorem cw_enum3 {lo x : Nat} (h1 : lo ≤ x) (h2 : x ≤ lo + 2) :
    x = lo + 2 ∨ x = lo + 1 ∨ x = lo := by
  have hk : x - lo ≤ 2 := Nat.sub_le_of_le_add (Nat.add_comm _ _ ▸ h2)
  have hx : x = lo + (x - lo) := (Nat.add_sub_of_le h1).symm
  match h : x - lo, hk with
  | 2, _ => exact Or.inl (hx.trans (congrArg (lo + ·) h))
  | 1, _ => exact Or.inr (Or.inl (hx.trans (congrArg (lo + ·) h)))
  | 0, _ => exact Or.inr (Or.inr (hx.trans (congrArg (lo + ·) h)))
  | n + 3, hLe =>
    exact absurd hLe (Nat.not_le.mpr
      (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left 3 n)))

private theorem cw_ne_of_not_in {a b lo hi : Nat} (hOut : ¬(lo ≤ a ∧ a ≤ hi))
    (h1 : lo ≤ b) (h2 : b ≤ hi) : b ≠ a := fun hEq => hOut (hEq ▸ ⟨h1, h2⟩)

private theorem cw_map_range32_append_left {r s : List UInt8} (hr : r.length = 32) :
    (List.range 32).map (fun i => (r ++ s).getD i 0) = r := by
  apply List.ext_getElem (by simp [hr])
  intro i hi _
  have hi32 : i < 32 := by simp at hi; exact hi
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (hr.symm ▸ hi32),
    List.getElem?_eq_getElem (hr.symm ▸ hi32)]; rfl

private theorem cw_map_range32_append_right {r s : List UInt8}
    (hr : r.length = 32) (hs : s.length = 32) :
    (List.range 32).map (fun i => (r ++ s).getD (32 + i) 0) = s := by
  apply List.ext_getElem (by simp [hs])
  intro i hi _
  have hi32 : i < 32 := by simp at hi; exact hi
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (hr.symm ▸ Nat.le_add_right 32 i), hr, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (hs.symm ▸ hi32)]; rfl

private theorem cw_vexRBytes_length : vexRBytes.length = 32 := by decide

private theorem cw_vexSBytes_length : vexSBytes.length = 32 := by decide

private theorem cw_edIsSmallOrder_of_equiv {P A : ExtPoint}
    (hPV : P.Valid) (hAV : A.Valid) (hEq : P.Equiv A) :
    edIsSmallOrder P ↔ edIsSmallOrder A := by
  have h8 := edPointMul8_congr hPV hAV hEq
  exact ⟨fun hS => extPointEquiv_trans (edPointMul8_valid hPV) (extPointEquiv_symm h8) hS,
    fun hS => extPointEquiv_trans (edPointMul8_valid hAV) h8 hS⟩

private theorem cw_verifyRawRCalcSpec_of_equiv {prehashed : Bool}
    {pkL rL sL msg rCalc : List UInt8} {P A : ExtPoint}
    (hPV : P.Valid) (hAV : A.Valid) (hEq : P.Equiv A)
    (hSpec : VerifyRawRCalcSpec prehashed pkL rL sL msg P rCalc) :
    VerifyRawRCalcSpec prehashed pkL rL sL msg A rCalc := by
  rcases hSpec with ⟨hNaf, sNaf, i0, hI0, hDh, hSumH, hDs, hSumS, hTails, hEnc⟩
  refine ⟨hNaf, sNaf, i0, hI0, hDh, hSumH, hDs, hSumS, hTails, ?_⟩
  have hTailH : ∀ j, i0 < j → j < 256 → i8Val (hNaf j) = 0 := fun j hj1 hj2 => by
    rw [(hTails j hj1 hj2).1]; rfl
  have hTailS : ∀ j, i0 < j → j < 256 → i8Val (sNaf j) = 0 := fun j hj1 hj2 => by
    rw [(hTails j hj1 hj2).2]; rfl
  have hNegPV := edPointNeg_valid hPV; have hNegAV := edPointNeg_valid hAV
  obtain ⟨hPP, hPEq1, _⟩ := edPointEncode_projAsExt_straus_eq_edZMul hNegPV edPointBase_valid
    hDh hDs hI0 hTailH hTailS
  obtain ⟨hPA, hAEq1, _⟩ := edPointEncode_projAsExt_straus_eq_edZMul hNegAV edPointBase_valid
    hDh hDs hI0 hTailH hTailS
  have hZMulEq : (edZMul (nafSum hNaf) (edPointNeg P)).Equiv
      (edZMul (nafSum hNaf) (edPointNeg A)) := by
    rw [hSumH]; exact edNMul_congr hNegPV hNegAV (edPointNeg_congr hPV hAV hEq) _
  have hZMulPV : (edZMul (nafSum hNaf) (edPointNeg P)).Valid := by
    rw [hSumH]; exact edNMul_valid hNegPV _
  have hZMulAV : (edZMul (nafSum hNaf) (edPointNeg A)).Valid := by
    rw [hSumH]; exact edNMul_valid hNegAV _
  have hZMulBV : (edZMul (nafSum sNaf) edPointBase).Valid := by
    rw [hSumS]; exact edNMul_valid edPointBase_valid _
  have hAddEq := edPointAdd_congr hZMulPV hZMulAV hZMulBV hZMulBV hZMulEq (extPointEquiv_refl _)
  have hProjEq := extPointEquiv_trans (edPointAdd_valid hZMulAV hZMulBV)
    (extPointEquiv_trans (edPointAdd_valid hZMulPV hZMulBV) hPEq1 hAddEq)
    (extPointEquiv_symm hAEq1)
  rw [hEnc, edPointEncode_congr hPP hPA hProjEq]

/-- **Certified `DECOMP` Wrapper (`0x6001_1232 → 0x6000_ad70`, all 4 burned-in root keys):**
Executes `bao1xBoot0_decompress_correct` directly from `FiveCoreRealMemInv`, returning `tag = 1`,
`MemHasExtPoint160`, `FiveCoreRealMemInv`, `NonSramEq`, `Boot0NoBioMmio`, full `rvCalleeSaved`,
memory preservation outside `[0x611f_ea9c, 0x611f_f42c)` & `[0x611f_f83c, 0x611f_f8e0)`, AND a
1-line bridge to `Boot0StepsAvoids isCryptoPcB` whenever `0x6000_ad70` is not revisited with equal
`mmioLog`! -/
public theorem fiveCore_decomp_exec (env : MmioEnv 32) {x : BitVec 32} (k : Fin 4)
    (st : MmioState 32) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_VERIFYING_KEY_NEW)
    (hSp : st.mach.data.regs.get .sp = 0x611f_f42c#32)
    (hRa : st.mach.data.regs.get .ra = 0x6000_ad70#32)
    (hA0 : st.mach.data.regs.get .a0 = 0x611f_f83c#32)
    (hA1 : st.mach.data.regs.get .a1 = 0x611f_f954#32)
    (hPk : memLoadPk32 st.mach.data.dmem 0x611f_f954#32 (bao1xBoot0Pubkeys k).pk) :
    ∃ (n : Nat) (st' : MmioState 32) (A : ExtPoint),
      Boot0Steps env n st st' ∧ st'.mmioLog = st.mmioLog ∧
      Boot0NoBioMmio st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 0x6000_ad70#32 ∧ st'.mach.data.regs.get .sp = 0x611f_f42c#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (∀ a : BitVec 32,
        (a.toNat < 0x611f_ea9c ∨ (0x611f_f42c ≤ a.toNat ∧ a.toNat < 0x611f_f83c) ∨
         0x611f_f8e0 ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
      Mem.loadInt st'.mach.data.dmem 0x611f_f83c#32 4 = some 1 ∧
      edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys k).pk) = some A ∧
      MemHasExtPoint160 st'.mach.data.dmem 0x611f_f840#32 A ∧
      ((∀ stAv : MmioState 32,
          stAv.mach.pc = pc64 0x6000_ad70#32 → stAv.mmioLog = st.mmioLog →
          stAv.mach.data.regs.get .sp = 0x611f_f42c#32 →
          (∀ r ∈ rvCalleeSaved, stAv.mach.data.regs.get r = st.mach.data.regs.get r) →
          (∀ a : BitVec 32,
            (a.toNat < 0x611f_ea9c ∨ (0x611f_f42c ≤ a.toNat ∧ a.toNat < 0x611f_f83c) ∨
             0x611f_f8e0 ≤ a.toNat) →
            stAv.mach.data.dmem.get? a = st.mach.data.dmem.get? a) →
          FiveCoreRealMemInv x stAv.mach.data.dmem →
          ∀ m ≥ 1, ∀ s2, Boot0Steps env m stAv s2 → s2.mach.pc = pc64 0x6000_ad70#32 →
            s2.mmioLog ≠ st.mmioLog) →
        Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st') := by
  let spBase : BitVec 32 := 0x611f_ea9c#32
  let outPtr : BitVec 32 := 0x611f_f83c#32
  let pkPtr  : BitVec 32 := 0x611f_f954#32
  let pkB : Nat → UInt8 := fun i => UInt8.ofBitVec ((bao1xBoot0Pubkeys k).pk.extractLsb' (8 * i) 8)
  -- Carve stack (612 W), tag (1 W), extPoint (40 W), pk (32 B), 3 rodata tables (40 B each)
  obtain ⟨stW, r1, hS1, hOut1, _⟩ :=
    cw_mem_carve_sram_words st.mach.data.dmem st.mach.data.dmem spBase 612 hInv.2.1
      ⟨by decide, by decide⟩ (fun _ _ => rfl)
  obtain ⟨tagW, r2, hS2, hOut2, _⟩ :=
    cw_mem_carve_sram_words st.mach.data.dmem r1 outPtr 1 hInv.2.1 ⟨by decide, by decide⟩
      (fun i hi => hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi))
  obtain ⟨extW, r3, hS3, hOut3, _⟩ :=
    cw_mem_carve_sram_words st.mach.data.dmem r2 (outPtr + 4#32) 40 hInv.2.1 ⟨by decide, by decide⟩
      (fun i hi =>
        (hOut2 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi)).trans
        (hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi)))
  obtain ⟨r4, hS4, hOut4, _⟩ :=
    cw_mem_carve_byte r3 pkPtr 32 pkB (by decide) (fun i hi => by
      rw [hOut3 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi),
          hOut2 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi),
          hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi)]
      exact cw_loadInt1_get? (hPk i hi))
  obtain ⟨r5, hS5, hOut5, _⟩ :=
    cw_mem_carve_rodata st.mach.data.dmem r4 RODATA_FE2625_ONE_OFF 40 hInv.1 (by decide)
      (fun i hi => by
      rw [hOut4 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut3 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut2 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi)])
  obtain ⟨r6, hS6, hOut6, _⟩ :=
    cw_mem_carve_rodata st.mach.data.dmem r5 RODATA_EDWARDS_D_OFF 40 hInv.1 (by decide)
      (fun i hi => by
      rw [hOut5 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi),
          hOut4 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut3 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut2 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi)])
  obtain ⟨r7, hS7, hOut7, _⟩ :=
    cw_mem_carve_rodata st.mach.data.dmem r6 RODATA_SQRT_M1_OFF 40 hInv.1 (by decide)
      (fun i hi => by
      rw [hOut6 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi),
          hOut5 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi),
          hOut4 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut3 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut2 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi)])
  have hS3' : (ExtPointRegion (outPtr + 4#32) (fun i => extW i) (fun i => extW (10 + i))
      (fun i => extW (20 + i)) (fun i => extW (30 + i)) ⋆ Eq r3) r2 := by
    rw [extPointRegion_eq_pack40]
    have hAs : (CryptoRegionV2.word (outPtr + 4#32) 40
        (extPack40 (fun i => extW i) (fun i => extW (10 + i))
          (fun i => extW (20 + i)) (fun i => extW (30 + i)))).asSep =
        (CryptoRegionV2.word (outPtr + 4#32) 40 extW).asSep := by
      rw [wordRegionV2_eq_byteRegionV2, wordRegionV2_eq_byteRegionV2]
      apply byteRegionV2_congr; intro idx hIdx
      dsimp only [wordBytes]; congr 1
      unfold extPack40
      by_cases h10 : idx / 4 < 10
      · simp [h10]
      · by_cases h20 : idx / 4 < 20
        · simp only [h10, h20, ↓reduceIte]; rw [Nat.add_sub_of_le (Nat.le_of_not_lt h10)]
        · by_cases h30 : idx / 4 < 30
          · simp only [h10, h20, h30, ↓reduceIte]; rw [Nat.add_sub_of_le (Nat.le_of_not_lt h20)]
          · simp only [h10, h20, h30, ↓reduceIte]; rw [Nat.add_sub_of_le (Nat.le_of_not_lt h30)]
    rw [hAs]; exact hS3
  have hMem0 := cw_carve_sep_chain2 (cw_carve_sep_chain2 (cw_carve_sep_chain2
    (cw_carve_sep_chain2 (cw_carve_sep_chain2 (cw_carve_sep_chain2 hS1 hS2) hS3') hS4) hS5) hS6) hS7
  obtain ⟨kSem, st', stackW', xW, yW, zW, tW, hBSem, hLSem, hPcSem, hSpSem, hCalSem, hMemSem,
      hTgt, hDecImpl, _, _⟩ :=
    bao1xBoot0_decompress_correct env st (Eq r7) spBase outPtr pkPtr 0x6000_ad70#32
      stW tagW (fun i => extW i) (fun i => extW (10 + i))
      (fun i => extW (20 + i)) (fun i => extW (30 + i)) pkB
      hPc hSp hA0 hA1 hRa (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) hMem0
  obtain ⟨A, hDecA⟩ := bao1xBoot0Pubkey_decode_exists k
  have hPkEq : (List.range 32).map pkB = bv256ToLEBytes (bao1xBoot0Pubkeys k).pk :=
    cw_bv256ToLEBytes_eq_map _
  obtain ⟨hTag1, hResEq⟩ := hDecImpl A (hPkEq ▸ hDecA)
  have hRes1 : (dalekDecompressSpec pkB).1 = true :=
    Classical.byContradiction fun hF => by
      have hF' : (dalekDecompressSpec pkB).1 = false := by
        cases hc : (dalekDecompressSpec pkB).1; rfl; exact absurd hc hF
      simp [hF'] at hTag1
  obtain ⟨hTX, hTY, hTZ, hTT, hVX, hVY, hVZ, hVT, hVal, hZ1, _, _, _⟩ := hTgt hRes1
  -- Extract preserved bytes outside `[spBase, spBase+2448)` and `[outPtr, outPtr+164)`
  have hMemSemP : ((CryptoRegionV2.word spBase 612 stackW').asSep ⋆
      (CryptoRegionV2.word outPtr 1 (fun _ => 1#32)).asSep ⋆
      (CryptoRegionV2.word (outPtr + 4#32) 40 (extPack40 xW yW zW tW)).asSep ⋆
      (CryptoRegionV2.byte pkPtr 32 pkB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r7) st'.mach.data.dmem := by
    rw [hTag1, extPointRegion_eq_pack40] at hMemSem; exact hMemSem
  have hPresOut : ∀ a : BitVec 32,
      (a.toNat < 0x611f_ea9c ∨ (0x611f_f42c ≤ a.toNat ∧ a.toNat < 0x611f_f83c) ∨
       0x611f_f8e0 ≤ a.toNat) →
      st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a := by
    intro a hOut
    have hOutSp : 4 * 612 ≤ (a - spBase).toNat :=
      cw_sub_ge_of_out (lo := 0x611f_ea9c) (by decide) (by decide)
        (cw_out_mid hOut (by decide) (Or.inl (by decide)) (by decide))
    have hOutTag : 4 * 1 ≤ (a - outPtr).toNat :=
      cw_sub_ge_of_out (lo := 0x611f_f83c) (by decide) (by decide)
        (cw_out_mid hOut (by decide) (Or.inr (by decide)) (by decide))
    have hOutExt : 4 * 40 ≤ (a - (outPtr + 4#32)).toNat :=
      cw_sub_ge_of_out (lo := 0x611f_f840) (by decide) (by decide)
        (cw_out_mid hOut (by decide) (Or.inr (by decide)) (by decide))
    have hRest0 : ∀ (Q : Mem 32 → Prop),
        ((CryptoRegionV2.word spBase 612 stW).asSep ⋆
         (CryptoRegionV2.word outPtr 1 tagW).asSep ⋆
         (CryptoRegionV2.word (outPtr + 4#32) 40 extW).asSep ⋆ Q) st.mach.data.dmem →
        ∀ (w1 w2 w3 : Nat → BitVec 32),
        ((CryptoRegionV2.word spBase 612 w1).asSep ⋆
         (CryptoRegionV2.word outPtr 1 w2).asSep ⋆
         (CryptoRegionV2.word (outPtr + 4#32) 40 w3).asSep ⋆ Q) st'.mach.data.dmem →
        (∀ x y, Q x → Q y → x = y) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a := by
      intro Q h0 w1 w2 w3 h1 hDetQ
      have h0' : ((CryptoRegionV2.word spBase 612 stW).asSep ⋆
          ((CryptoRegionV2.word outPtr 1 tagW).asSep ⋆
           ((CryptoRegionV2.word (outPtr + 4#32) 40 extW).asSep ⋆ Q))) st.mach.data.dmem := by
        fperm h0
      have h1' : ((CryptoRegionV2.word spBase 612 w1).asSep ⋆
          ((CryptoRegionV2.word outPtr 1 w2).asSep ⋆
           ((CryptoRegionV2.word (outPtr + 4#32) 40 w3).asSep ⋆ Q))) st'.mach.data.dmem := by
        fperm h1
      rw [LeanQbe.T.sep_iff] at h0' h1'
      rcases h0' with ⟨a1, b1, hu1, _, ha1, hb1⟩
      rcases h1' with ⟨a1', b1', hu1', _, ha1', hb1'⟩
      rw [LeanQbe.T.sep_iff] at hb1 hb1'
      rcases hb1 with ⟨a2, b2, hu2, _, ha2, hb2⟩
      rcases hb1' with ⟨a2', b2', hu2', _, ha2', hb2'⟩
      rw [LeanQbe.T.sep_iff] at hb2 hb2'
      rcases hb2 with ⟨a3, q0, hu3, _, ha3, hq0⟩
      rcases hb2' with ⟨a3', q1, hu3', _, ha3', hq1⟩
      have hQeq : q1 = q0 := hDetQ q1 q0 hq1 hq0
      rw [← hu1', ← hu1,
          cw_union_get?_right_of_none (cw_wordRegion_get?_none (by decide) ha1' a hOutSp),
          cw_union_get?_right_of_none (cw_wordRegion_get?_none (by decide) ha1 a hOutSp),
          ← hu2', ← hu2,
          cw_union_get?_right_of_none (cw_wordRegion_get?_none (by decide) ha2' a hOutTag),
          cw_union_get?_right_of_none (cw_wordRegion_get?_none (by decide) ha2 a hOutTag),
          ← hu3', ← hu3,
          cw_union_get?_right_of_none (cw_wordRegion_get?_none (by decide) ha3' a hOutExt),
          cw_union_get?_right_of_none (cw_wordRegion_get?_none (by decide) ha3 a hOutExt), hQeq]
    have hMem0P : ((CryptoRegionV2.word spBase 612 stW).asSep ⋆
        (CryptoRegionV2.word outPtr 1 tagW).asSep ⋆
        (CryptoRegionV2.word (outPtr + 4#32) 40 extW).asSep ⋆
        ((CryptoRegionV2.byte pkPtr 32 pkB).asSep ⋆
         (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
         (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
         (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r7)) st.mach.data.dmem := by
      have hC := cw_carve_sep_chain2 (cw_carve_sep_chain2 (cw_carve_sep_chain2
        (cw_carve_sep_chain2 (cw_carve_sep_chain2 (cw_carve_sep_chain2 hS1 hS2) hS3) hS4) hS5) hS6)
          hS7
      fperm hC
    have hMemSemP' : ((CryptoRegionV2.word spBase 612 stackW').asSep ⋆
        (CryptoRegionV2.word outPtr 1 (fun _ => 1#32)).asSep ⋆
        (CryptoRegionV2.word (outPtr + 4#32) 40 (extPack40 xW yW zW tW)).asSep ⋆
        ((CryptoRegionV2.byte pkPtr 32 pkB).asSep ⋆
         (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
         (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
         (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r7)) st'.mach.data.dmem := by
      fperm hMemSemP
    exact hRest0 _ hMem0P stackW' (fun _ => 1#32) (extPack40 xW yW zW tW) hMemSemP'
      (cw_sep_det_pair (cw_sep_det_pair (cw_sep_det_pair (cw_sep_det_pair
        (cw_sep_det_region _) (cw_sep_det_region _)) (cw_sep_det_region _))
        (cw_sep_det_region _)) (cw_sep_det_eq _))
  have hSram' : SramMapped st'.mach.data.dmem := by
    intro a hLo hHi
    by_cases hIn1 : 0x611f_ea9c ≤ a.toNat ∧ a.toNat < 0x611f_f42c
    · have hM1 : ((CryptoRegionV2.word spBase 612 stackW').asSep ⋆
          ((CryptoRegionV2.word outPtr 1 (fun _ => 1#32)).asSep ⋆
           (CryptoRegionV2.word (outPtr + 4#32) 40 (extPack40 xW yW zW tW)).asSep ⋆
           (CryptoRegionV2.byte pkPtr 32 pkB).asSep ⋆
           (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
           (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
           (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r7)) st'.mach.data.dmem := by
        fperm hMemSemP
      rw [LeanQbe.T.sep_iff] at hM1; rcases hM1 with ⟨m1, m2, hu, hi, hm1, _⟩
      have hSub : (a - spBase).toNat < 4 * 612 := cw_sub_lt_of_in (by decide) (by decide) hIn1
      obtain ⟨b, hb⟩ := cw_wordRegion_get?_some (by decide) hm1 a hSub
      exact ⟨b, hu ▸ cw_union_get?_some_left hi hb⟩
    · by_cases hIn2 : 0x611f_f83c ≤ a.toNat ∧ a.toNat < 0x611f_f840
      · have hM2 : ((CryptoRegionV2.word outPtr 1 (fun _ => 1#32)).asSep ⋆
            ((CryptoRegionV2.word spBase 612 stackW').asSep ⋆
             (CryptoRegionV2.word (outPtr + 4#32) 40 (extPack40 xW yW zW tW)).asSep ⋆
             (CryptoRegionV2.byte pkPtr 32 pkB).asSep ⋆
             (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
             (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
             (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r7)) st'.mach.data.dmem := by
          fperm hMemSemP
        rw [LeanQbe.T.sep_iff] at hM2; rcases hM2 with ⟨m1, m2, hu, hi, hm1, _⟩
        have hSub : (a - outPtr).toNat < 4 * 1 := cw_sub_lt_of_in (by decide) (by decide) hIn2
        obtain ⟨b, hb⟩ := cw_wordRegion_get?_some (by decide) hm1 a hSub
        exact ⟨b, hu ▸ cw_union_get?_some_left hi hb⟩
      · by_cases hIn3 : 0x611f_f840 ≤ a.toNat ∧ a.toNat < 0x611f_f8e0
        · have hM3 : ((CryptoRegionV2.word (outPtr + 4#32) 40 (extPack40 xW yW zW tW)).asSep ⋆
              ((CryptoRegionV2.word spBase 612 stackW').asSep ⋆
               (CryptoRegionV2.word outPtr 1 (fun _ => 1#32)).asSep ⋆
               (CryptoRegionV2.byte pkPtr 32 pkB).asSep ⋆
               (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
               (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
               (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r7)) st'.mach.data.dmem :=
                 by
            fperm hMemSemP
          rw [LeanQbe.T.sep_iff] at hM3; rcases hM3 with ⟨m1, m2, hu, hi, hm1, _⟩
          have hSub : (a - (outPtr + 4#32)).toNat < 4 * 40 :=
            cw_sub_lt_of_in (by decide) (by decide) hIn3
          obtain ⟨b, hb⟩ := cw_wordRegion_get?_some (by decide) hm1 a hSub
          exact ⟨b, hu ▸ cw_union_get?_some_left hi hb⟩
        · rw [hPresOut a (cw_out_mid_of_not_in3 hIn1 hIn2 hIn3)]; exact hInv.2.1 a hLo hHi
  obtain ⟨hInv', hNs'⟩ := cw_inv_of_sram_patch hInv (fun a hOut =>
    hPresOut a (cw_out_mid_sub hOut (by decide) (by decide))) hSram'
  have hTagLoad : Mem.loadInt st'.mach.data.dmem outPtr 4 = some 1 := by
    have hM2 : ((CryptoRegionV2.word outPtr 1 (fun _ => 1#32)).asSep ⋆
        ((CryptoRegionV2.word spBase 612 stackW').asSep ⋆
         (CryptoRegionV2.word (outPtr + 4#32) 40 (extPack40 xW yW zW tW)).asSep ⋆
         (CryptoRegionV2.byte pkPtr 32 pkB).asSep ⋆
         (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
         (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
         (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r7)) st'.mach.data.dmem := by
      fperm hMemSemP
    have h0 := cw_memLoadU32_of_wordRegionV2 (by decide) hM2 0 (by decide)
    simpa [memLoadU32] using h0
  have hExt160 : MemHasExtPoint160 st'.mach.data.dmem (outPtr + 4#32) A := by
    have hM3 : (ExtPointRegion (outPtr + 4#32) xW yW zW tW ⋆
        ((CryptoRegionV2.word spBase 612 stackW').asSep ⋆
         (CryptoRegionV2.word outPtr 1 (fun _ => 1#32)).asSep ⋆
         (CryptoRegionV2.byte pkPtr 32 pkB).asSep ⋆
         (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
         (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
         (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r7)) st'.mach.data.dmem := by
      rw [extPointRegion_eq_pack40]; fperm hMemSemP
    exact cw_extPoint160_of_sep hM3 hTX hTY hTZ hTT (hResEq ▸ hVX) (hResEq ▸ hVY)
      hVZ (hResEq ▸ hVT) (hResEq ▸ hVal) (hResEq ▸ hZ1)
  refine ⟨kSem, st', A, hBSem, hLSem, boot0NoBioMmio_of_log_eq hLSem, hInv', hNs', hPcSem, hSpSem,
    hCalSem, hPresOut, hTagLoad, hDecA, hExt160, ?_⟩
  intro hNoRev
  obtain ⟨nAv, stAv, hBAv, hLAv, hInvAv, _, hPcAv, hSpAv, hCalAv, hOutAv⟩ :=
    av_decomp_sound env st spBase 0x6000_ad70#32 (some (outPtr, 164)) hInv hPc
      (by rw [hSp]; decide) (by decide) (by decide) ⟨by decide, by decide⟩ hRa (by decide)
      (by simp only [avDecompSummary]
          exact ⟨⟨by rw [hA0]; decide, by rw [hA0]; exact ⟨by decide, by decide⟩,
                  by rw [hA0]; exact Or.inr (by decide)⟩,
                 by rw [hA1]; exact Or.inl ⟨by decide, by decide⟩, trivial, by rw [hA0]; rfl⟩)
  have hLe : nAv ≤ kSem := Classical.byContradiction fun hGt => by
    have hAvK := hBAv.2 kSem (Nat.lt_of_not_ge hGt) st' hBSem
    have hPc32 : pc32 st' = 0x6000_ad70#32 := by unfold pc32; rw [hPcSem]; exact cw_pc64_to32 _
    rw [hPc32] at hAvK; revert hAvK; decide
  have hEqN : nAv = kSem := Classical.byContradiction fun hNe => by
    have hTail := boot0Steps_suffix_of_le hBAv.1 hBSem hLe
    have hContra := hNoRev stAv hPcAv hLAv (by rw [hSpAv]; decide) hCalAv
      (fun a hO => hOutAv a
        (cw_out_mid hO (by decide) (Or.inl (by decide)) (by decide))
        (cw_out_mid hO (by decide) (Or.inr (by decide)) (by decide)))
      hInvAv (kSem - nAv) (Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hLe hNe)) st' hTail hPcSem
    exact hContra hLSem
  subst hEqN
  have hEqS : stAv = st' := MmioByteSteps.deterministic hBAv.1 hBSem
  subst hEqS; exact hBAv

/-- **Certified `VERIFY_ST` Wrapper (`0x6001_3816 → 0x6000_b5c4`, `boot0` FIDO2 self-check):**
Combines `fiveCore_verify_st_avoid`, `bao1xBoot0_verify_strict_correct`, and
`sc1_boot0_self_check_accept` under causal `env' := withDigestFrom st.tick env0 sc1ChalMsg`. -/
public theorem fiveCore_verify_st_exec (env0 : MmioEnv 32) {x : BitVec 32} (st : MmioState 32)
    (hNd0 : EnvNonDigestEq env0 fiveCoreBaseEnv) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_VERIFY_STRICT)
    (hSp : st.mach.data.regs.get .sp = 0x611f_f42c#32)
    (hRa : st.mach.data.regs.get .ra = 0x6000_b5c4#32)
    (hA0 : st.mach.data.regs.get .a0 = 0x611f_f5c4#32)
    (hA1 : st.mach.data.regs.get .a1 = 0x6100_6028#32)
    (hA2 : st.mach.data.regs.get .a2 = 69#32)
    (hA3 : st.mach.data.regs.get .a3 = 0x611f_f714#32)
    (hVk : MemHasVerifyingKey st.mach.data.dmem 0x611f_f5c4#32 (bao1xBoot0Pubkeys ⟨0,
      by decide⟩).pk)
    (hMsg : MemReadsBytes st.mach.data.dmem 0x6100_6028#32 sc1MsgBytes)
    (hSig : ∀ i < 64, st.mach.data.dmem.get? (0x611f_f714#32 + BitVec.ofNat 32 i) =
      some ((sc1RBytes ++ sc1SBytes).getD i 0)) :
    let env' := withDigestFrom st.tick env0 sc1ChalMsg
    ∃ (n : Nat) (st' : MmioState 32),
      Boot0StepsAvoids env' (fun p => isCryptoPcB p = true) n st st' ∧
      Boot0NoBioMmio st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 0x6000_b5c4#32 ∧ st'.mach.data.regs.get .sp = 0x611f_f42c#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
      StrictMmioConsistent st st' sc1ChalMsg ∧
      ((∀ m ≥ 1, ∀ s2, Boot0Steps env' m st' s2 → s2.mach.pc = pc64 0x6000_b5c4#32 →
          ¬(∃ pfx, s2.mmioLog = pfx ++ st.mmioLog ∧
            (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16)))) →
        st'.mach.data.regs.get .a0 = 0#32) := by
  intro env'
  have hNd' : EnvNonDigestEq env' fiveCoreBaseEnv :=
    envNonDigestEq_trans (withDigestFrom_nonDigestEq st.tick env0 sc1ChalMsg) hNd0
  obtain ⟨nAv, stAv, hBAv, hNbAv, hInvAv, hNsAv, hPcAv, hSpAv, hCalAv, hMemAv, hStCon⟩ :=
    fiveCore_verify_st_avoid env0 sc1ChalMsg st (fiveCoreEnv_vaChReady hNd0) hInv hPc hSp hRa
      hA0 hA1 hA2 hA3
  refine ⟨nAv, stAv, hBAv, hNbAv, hInvAv, hNsAv, hPcAv, hSpAv, hCalAv, hMemAv, hStCon, ?_⟩
  intro hNoRev
  -- Carve `bao1xBoot0_verify_strict_correct` memory from `st.mach.data.dmem`
  let calWords : Nat := 1900
  let spCal : BitVec 32 := 0x611f_f42c#32 - BitVec.ofNat 32 (4 * (calWords + 104))
  let vkPtr : BitVec 32 := 0x611f_f5c4#32
  let msgPtr : BitVec 32 := 0x6100_6028#32
  let sigPtr : BitVec 32 := 0x611f_f714#32
  let sigB : Nat → UInt8 := fun i => (sc1RBytes ++ sc1SBytes).getD i 0
  let pkB : Nat → UInt8 := fun i =>
    UInt8.ofBitVec ((bao1xBoot0Pubkeys ⟨0, by decide⟩).pk.extractLsb' (8 * i) 8)
  have hSpCalSram : InSramSpan spCal (4 * (calWords + 104)) := ⟨by decide, by decide⟩
  obtain ⟨stTotW, r1, hS1, hOut1, _⟩ :=
    cw_mem_carve_sram_words st.mach.data.dmem st.mach.data.dmem spCal (calWords + 104)
      hInv.2.1 hSpCalSram (fun _ _ => rfl)
  have hVkR1 : MemHasVerifyingKey r1 vkPtr (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk :=
    cw_memHasVerifyingKey_of_agree (fun i hi =>
      hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi)) hVk
  obtain ⟨A, P, axW, ayW, azW, atW, r2, hDecA, hPV, hPEqA, hBX, hBY, hBZ, hBT,
      hAX, hAY, hAZ, hAT, hSVk, hOut2, _⟩ := cw_verifyingKey_carve (by decide) hVkR1
  obtain ⟨r3, hSSig, hOut3, _⟩ := cw_mem_carve_byte r2 sigPtr 64 sigB (by decide) (fun i hi => by
    rw [hOut2 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi),
        hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi)]
    exact hSig i hi)
  obtain ⟨r4, hSRoL, hOut4, _⟩ := cw_mem_carve_rodata st.mach.data.dmem r3 RODATA_BASEPOINT_L_OFF 36
    hInv.1 (by decide) (fun i hi => by
      rw [hOut3 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut2 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi)])
  obtain ⟨r5, hSRo1, hOut5, _⟩ := cw_mem_carve_rodata st.mach.data.dmem r4 RODATA_FE2625_ONE_OFF 40
    hInv.1 (by decide) (fun i hi => by
      rw [hOut4 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut3 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut2 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi)])
  obtain ⟨r6, hSRoD, hOut6, _⟩ := cw_mem_carve_rodata st.mach.data.dmem r5 RODATA_EDWARDS_D_OFF 40
    hInv.1 (by decide) (fun i hi => by
      rw [hOut5 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi),
          hOut4 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut3 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut2 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi)])
  obtain ⟨r7, hSRoM, _, _⟩ := cw_mem_carve_rodata st.mach.data.dmem r6 RODATA_SQRT_M1_OFF 40
    hInv.1 (by decide) (fun i hi => by
      rw [hOut6 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi),
          hOut5 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi),
          hOut4 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut3 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut2 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi)])
  have hChRest := cw_carve_sep_chain2 (cw_carve_sep_chain2 (cw_carve_sep_chain2
    (cw_carve_sep_chain2 (cw_carve_sep_chain2 hSVk hSSig) hSRoL) hSRo1) hSRoD) hSRoM
  have hRestUnique : ∀ m, (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
      (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r7) m →
      ∀ k : BitVec 32, 4 * (calWords + 104) ≤ (k - spCal).toNat →
        m.get? k = st.mach.data.dmem.get? k := by
    intro m hm k hk
    have hEqM : m = r1 :=
      cw_sep_det_pair (cw_sep_det_pair (cw_sep_det_pair (cw_sep_det_pair (cw_sep_det_pair
        (cw_sep_det_pair (cw_sep_det_vk _ _ _ _ _ _) (cw_sep_det_region _))
        (cw_sep_det_region _)) (cw_sep_det_region _)) (cw_sep_det_region _))
        (cw_sep_det_region _)) (cw_sep_det_eq _) m r1 hm hChRest
    rw [hEqM]; exact hOut1 k hk
  have hLayF := cw_layoutPreservingFrame hInv.1 hSpCalSram hRestUnique
  have hMsgF := cw_msgPreservingFrame hMsg hSpCalSram (by decide) (Or.inr (by decide)) hRestUnique
  have hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords stTotW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 104
        (fun i => stTotW (calWords + i))).asSep ⋆
      VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
      (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r7 := by
    have hAll := cw_carve_sep_chain2 (cw_carve_sep_chain2 (cw_carve_sep_chain2
      (cw_carve_sep_chain2 (cw_carve_sep_chain2 (cw_carve_sep_chain2 hS1 hSVk) hSSig) hSRoL)
      hSRo1) hSRoD) hSRoM
    rw [wordRegionV2_split_at spCal calWords 104 stTotW (by decide)] at hAll; exact hAll
  let ow := fiveCoreEnv_outerContracts hNd'
  obtain ⟨kSem, stSem, _, _, hBSem, hMmioSem, hPcSem, _, _, _, _, _, _, _, hCompl⟩ :=
    bao1xBoot0_verify_strict_correct env' ow calWords
      ⟨by decide, by rw [fiveCoreEnv_outerContracts_stackWords]; decide⟩
      st (Eq r7) spCal vkPtr msgPtr sigPtr 0x6000_b5c4#32
      stTotW (fun i => stTotW (calWords + i)) axW ayW azW atW pkB sigB sc1MsgBytes P
      hPc (by rw [hSp]; decide) hA0 hA1 (by rw [hA2]; decide) hA3 hRa (by decide) (by decide)
      hSpCalSram (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide)
      (fun h => by simp [sc1MsgBytes] at h) (by decide) (by decide)
      hBX hBY hBZ hBT hAX hAY hAZ hAT hLayF hMsgF hMem
  have hLe : nAv ≤ kSem := Classical.byContradiction fun hGt => by
    have hAvK := hBAv.2 kSem (Nat.lt_of_not_ge hGt) stSem hBSem
    have hPc32 : pc32 stSem = 0x6000_b5c4#32 := by unfold pc32; rw [hPcSem]; exact cw_pc64_to32 _
    rw [hPc32] at hAvK; revert hAvK; decide
  have hEqN : nAv = kSem := Classical.byContradiction fun hNe => by
    exact hNoRev (kSem - nAv) (Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hLe hNe)) stSem
      (boot0Steps_suffix_of_le hBAv.1 hBSem hLe) hPcSem hMmioSem
  subst hEqN
  have hEqS : stAv = stSem := MmioByteSteps.deterministic hBAv.1 hBSem
  subst hEqS
  have hPkL : (List.range 32).map pkB = bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk :=
    cw_bv256ToLEBytes_eq_map _
  have hRL : (List.range 32).map sigB = sc1RBytes := by decide
  have hSL : (List.range 32).map (fun i => sigB (32 + i)) = sc1SBytes := by decide
  obtain ⟨R, hDecR, hNotSmR⟩ := sc1R_decode_and_not_smallOrder
  obtain ⟨hDecR1, hDecR2⟩ := (dalekDecompress_sound sigB).2.1 R (by rw [hRL]; exact hDecR)
  have hNotSmP : ¬edIsSmallOrder P := fun hSm =>
    pkPt0_not_smallOrder_of_decode hDecA
      ((cw_edIsSmallOrder_of_equiv hPV (edPointDecode_valid hDecA).1 hPEqA).mp hSm)
  have hCon' : StrictMmioConsistent st stAv
      ((List.range 32).map sigB ++ (List.range 32).map pkB ++ sc1MsgBytes) := by
    rw [hRL, hPkL]; exact hStCon
  obtain ⟨rCalcB, hSpec, hIff⟩ := hCompl hCon' (hSL ▸ sc1SBytes_lt_edL) hDecR1
    (hDecR2 ▸ hNotSmR) hNotSmP
  rw [hPkL, hRL, hSL] at hSpec
  have hSpecA : VerifyRawRCalcSpec false (bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk)
      sc1RBytes sc1SBytes sc1MsgBytes A ((List.range 32).map rCalcB) :=
    cw_verifyRawRCalcSpec_of_equiv hPV (edPointDecode_valid hDecA).1 hPEqA hSpec
  exact hIff.mpr ((sc1_boot0_self_check_accept hDecA hSpecA).trans hRL.symm)

-- Pre-`c9a` (`0x6000_6c72 → 0x6001_1c42`, 10 instructions) via `avRun`
private def cwPhPre10Cfg : AvCfg :=
  { stkBytes := 992
  , argSize := fun t => if t == 0 then 192 else if t == 1 then 168 else if t == 2 then 64 else 0
  , argWritable := fun _ => false, argAlign4 := fun t => t == 0 || t == 1 || t == 2 }

private def cwPhPre10Init : AvState :=
  ⟨0x6000_6c72#32, false, avRegsInit 992 (.argPtr 0 0) (.argPtr 1 0) (.argPtr 2 0), .leaf .unk⟩

-- 820-step `0x6000_6c9a → 0x6001_3eb6` (`SW a5, 0(t6)` to `0x4002_0400`) avoiding `0x6000_6c9a`,
-- completely independent of Rust ABI padding bytes `28..31` & `161..167`!
private def cwC9aP1Init : RxState :=
  let baseIdx := (0x611f_f754 - 0x611f_c000) / 4
  let t := vaSha512Hdr924.foldl (fun (t : RxSram) (p : Nat × BitVec 32) =>
    t.set 6 (baseIdx + p.1) (some p.2)) (.leaf none)
  let r := ((((RxRegs.empty.set .sp (some 0x611f_f2ec#32))
    |>.set .a1 (some 0x611f_f375#32))
    |>.set .s0 (some 0x611f_f5c4#32)) |>.set .s1 (some 0x611f_f754#32))
  ⟨0x6000_6c9e#32, 0, r, .leaf none, t⟩

private def cwC9aP2Init : RxState :=
  let r := ((((((((((RxRegs.empty.set .ra (some 0x6000_6cbc#32))
    |>.set .sp (some 0x611f_f2dc#32)) |>.set .s0 (some 0x611f_f754#32))
    |>.set .a0 (some 0x611f_f374#32)) |>.set .a1 (some 0x611f_f754#32))
    |>.set .a2 (some 0x611f_f7f4#32)) |>.set .a3 (some 0x611f_f41c#32))
    |>.set .a4 (some 0xa8#32)) |>.set .a7 (some 0xa8#32))
    |>.set .t6 (some 0x611f_f414#32))
  ⟨0x6001_3eba#32, 0, r, .leaf none, .leaf none⟩

private def cwC9aP3Init : RxState :=
  let baseIdx := (0x611f_f374 - 0x611f_c000) / 4
  let t := vaSha512Hdr924.foldl (fun (t : RxSram) (p : Nat × BitVec 32) =>
    t.set 6 (baseIdx + p.1) (some p.2)) (.leaf none)
  let r := ((((RxRegs.empty.set .sp (some 0x611f_f1fc#32))
    |>.set .s2 (some 0x611f_f334#32)) |>.set .s3 (some 0x611f_f394#32))
    |>.set .s5 (some 28#32)) |>.set .s8 (some 0x611f_f374#32)
  ⟨0x6000_6d36#32, 0, r, .leaf none, t⟩

private noncomputable def cwAddrNoSeed (addr : BitVec 32) : Bool :=
  !(0x6002_0500 ≤ addr.toNat && addr.toNat < 0x6002_0504)

private noncomputable def cwReadNoSeed (addr : BitVec 32) : MemWidth → Bool
  | .W8 => cwAddrNoSeed addr
  | .W16 => cwAddrNoSeed addr && cwAddrNoSeed (addr + 1#32)
  | .W32 => cwAddrNoSeed addr && cwAddrNoSeed (addr + 1#32) &&
            cwAddrNoSeed (addr + 2#32) && cwAddrNoSeed (addr + 3#32)
  | .W64 => true

private noncomputable def cwOpNoSeed (s : RxState) : Operation → Bool
  | .LB _ ⟨b, .int64 imm⟩ | .LBU _ ⟨b, .int64 imm⟩ =>
    match s.regs.get b with
    | some base => cwReadNoSeed (base + imm.toBitVec.setWidth 32) .W8
    | none => true
  | .LH _ ⟨b, .int64 imm⟩ | .LHU _ ⟨b, .int64 imm⟩ =>
    match s.regs.get b with
    | some base => cwReadNoSeed (base + imm.toBitVec.setWidth 32) .W16
    | none => true
  | .LW _ ⟨b, .int64 imm⟩ =>
    match s.regs.get b with
    | some base => cwReadNoSeed (base + imm.toBitVec.setWidth 32) .W32
    | none => true
  | _ => true

private noncomputable def cwStepNoSeed (s : RxState) : Bool :=
  match boot0FetchDecodeFast s.pc with
  | none => true
  | some (_, ⟨op⟩) => cwOpNoSeed s op

private noncomputable def cwRxRunFrameNoSeed
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (avoidB : BitVec 32 → Bool) (lo hi pLo pHi : Nat) (untr : List Reg) :
    Nat → RxState → RxMmioSummary → Option (RxState × RxMmioSummary)
  | 0, s, acc => some (s, acc)
  | n + 1, s, acc =>
    if !cwStepNoSeed s then none
    else match rxStepFrame lo hi pLo pHi untr s, rxStepDirect 0#32 mmioVal avoidB s with
      | some d, some s1 =>
        cwRxRunFrameNoSeed mmioVal avoidB lo hi pLo pHi untr n s1
          ⟨acc.opt2Cnt + d.opt2Cnt, acc.digCnt + d.digCnt,
           acc.sawDig0 || d.sawDig0, acc.sawDig56 || d.sawDig56⟩
      | _, _ => none

private noncomputable def cwRxRunDirectNoSeed
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (avoidB : BitVec 32 → Bool) : Nat → RxState → Option RxState
  | 0, s => some s
  | n + 1, s =>
    if !cwStepNoSeed s then none
    else match rxStepDirect 0#32 mmioVal avoidB s with
      | some s1 => cwRxRunDirectNoSeed mmioVal avoidB n s1
      | none => none

private theorem cwAddrNoSeed_eq (seed addr : BitVec 32) (h : cwAddrNoSeed addr = true) :
    rxReadRoByte seed addr = rxReadRoByte 0#32 addr := by
  unfold cwAddrNoSeed at h; simp only [Bool.not_eq_true'] at h
  unfold rxReadRoByte rxReadRoByteGen; dsimp only
  split
  · rfl
  · split
    · rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]

private theorem cwReadNoSeed_eq (seed addr : BitVec 32) (mw : MemWidth)
    (h : cwReadNoSeed addr mw = true) : rxReadRo seed addr mw = rxReadRo 0#32 addr mw := by
  cases mw with
  | W8 => unfold rxReadRo; rw [cwAddrNoSeed_eq seed addr h]
  | W16 =>
    simp only [cwReadNoSeed, Bool.and_eq_true] at h
    unfold rxReadRo; rw [cwAddrNoSeed_eq seed addr h.1, cwAddrNoSeed_eq seed _ h.2]
  | W32 =>
    simp only [cwReadNoSeed, Bool.and_eq_true] at h
    unfold rxReadRo
    rw [cwAddrNoSeed_eq seed addr h.1.1.1, cwAddrNoSeed_eq seed _ h.1.1.2,
        cwAddrNoSeed_eq seed _ h.1.2, cwAddrNoSeed_eq seed _ h.2]
  | W64 => rfl

private theorem cwDoLoadNoSeed_eq (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (nextPc : BitVec 32) (s : RxState) (rd b : Reg) (imm : Int64) (mw : MemWidth) (sg : Bool)
    (h : (match s.regs.get b with
      | some base => cwReadNoSeed (base + imm.toBitVec.setWidth 32) mw
      | none => true) = true) :
    (match s.regs.get b with
      | none => none
      | some base =>
        let addr := base + imm.toBitVec.setWidth 32
        if !isAligned mw addr then none
        else if realUnmappedAddrB addr then
          if !isBioM0AddrB addr then
            let rv := (mmioVal s.dt addr mw.bits).map (fun v =>
              let mask := if mw == MemWidth.W8 then v &&& 0xFF#32
                          else if mw == MemWidth.W16 then v &&& 0xFFFF#32 else v
              rxSextVal mw sg mask)
            some { s with pc := nextPc, dt := s.dt + 1, regs := s.regs.set rd rv }
          else none
        else match rxReadRo seed addr mw with
          | some v =>
              some { s with pc := nextPc, dt := s.dt + 1,
                            regs := s.regs.set rd (some (rxSextVal mw sg v)) }
          | none =>
            match rxSramLoad s.sramLo s.sramHi addr mw with
            | some ov =>
                some { s with pc := nextPc, dt := s.dt + 1,
                              regs := s.regs.set rd (ov.map (rxSextVal mw sg)) }
            | none => none) =
    (match s.regs.get b with
      | none => none
      | some base =>
        let addr := base + imm.toBitVec.setWidth 32
        if !isAligned mw addr then none
        else if realUnmappedAddrB addr then
          if !isBioM0AddrB addr then
            let rv := (mmioVal s.dt addr mw.bits).map (fun v =>
              let mask := if mw == MemWidth.W8 then v &&& 0xFF#32
                          else if mw == MemWidth.W16 then v &&& 0xFFFF#32 else v
              rxSextVal mw sg mask)
            some { s with pc := nextPc, dt := s.dt + 1, regs := s.regs.set rd rv }
          else none
        else match rxReadRo 0#32 addr mw with
          | some v =>
              some { s with pc := nextPc, dt := s.dt + 1,
                            regs := s.regs.set rd (some (rxSextVal mw sg v)) }
          | none =>
            match rxSramLoad s.sramLo s.sramHi addr mw with
            | some ov =>
                some { s with pc := nextPc, dt := s.dt + 1,
                              regs := s.regs.set rd (ov.map (rxSextVal mw sg)) }
            | none => none) := by
  cases hR : s.regs.get b with
  | none => rfl
  | some base =>
    rw [hR] at h; dsimp only
    split
    · rfl
    · split
      · rfl
      · rw [cwReadNoSeed_eq seed _ mw h]

private theorem cwExecMemNoSeed_eq (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (nextPc : BitVec 32) (op : Operation) (s : RxState) (h : cwOpNoSeed s op = true) :
    rxExecMem seed mmioVal nextPc op s = rxExecMem 0#32 mmioVal nextPc op s := by
  unfold rxExecMem; dsimp only
  split
  · exact cwDoLoadNoSeed_eq seed mmioVal nextPc s _ _ _ .W8 true h
  · exact cwDoLoadNoSeed_eq seed mmioVal nextPc s _ _ _ .W16 true h
  · exact cwDoLoadNoSeed_eq seed mmioVal nextPc s _ _ _ .W32 false h
  · exact cwDoLoadNoSeed_eq seed mmioVal nextPc s _ _ _ .W8 false h
  · exact cwDoLoadNoSeed_eq seed mmioVal nextPc s _ _ _ .W16 false h
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private theorem cwFastExecMemNoSeed_eq (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (nextPc : BitVec 32) (op : Operation) (s : RxState) (h : cwOpNoSeed s op = true) :
    rxFastExecMem seed mmioVal nextPc op s = rxFastExecMem 0#32 mmioVal nextPc op s := by
  unfold rxFastExecMem; dsimp only
  split
  · cases s.regs.get _ with
    | none => rfl
    | some _ =>
      dsimp only; split
      · rfl
      · exact cwExecMemNoSeed_eq seed mmioVal nextPc _ s h
  · cases s.regs.get _ with
    | none => rfl
    | some _ =>
      dsimp only; split
      · rfl
      · exact cwExecMemNoSeed_eq seed mmioVal nextPc _ s h
  · exact cwExecMemNoSeed_eq seed mmioVal nextPc op s h

private theorem cwStepNoSeed_eq (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (avoidB : BitVec 32 → Bool) (s : RxState) (h : cwStepNoSeed s = true) :
    rxStepDirect seed mmioVal avoidB s = rxStepDirect 0#32 mmioVal avoidB s := by
  unfold rxStepDirect; dsimp only; split
  · rfl
  · cases hF : boot0FetchDecodeFast s.pc with
    | none => rfl
    | some p =>
      rcases p with ⟨sz, ⟨op⟩⟩
      dsimp only [cwStepNoSeed] at h; rw [hF] at h; dsimp only at h ⊢
      split
      · exact cwFastExecMemNoSeed_eq seed mmioVal _ _ s h
      · exact cwFastExecMemNoSeed_eq seed mmioVal _ _ s h
      · unfold rxExecOp; dsimp only
        cases rxExecAluI (s.pc + BitVec.ofNat 32 sz) op s with
        | some _ => rfl
        | none =>
          cases rxExecAluR (s.pc + BitVec.ofNat 32 sz) op s with
          | some _ => rfl
          | none =>
            cases rxExecCtrl (s.pc + BitVec.ofNat 32 sz) op s with
            | some _ => rfl
            | none => exact cwExecMemNoSeed_eq seed mmioVal _ op s h

private theorem cwRxRunFrameNoSeed_eq (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (avoidB : BitVec 32 → Bool) (lo hi pLo pHi : Nat) (untr : List Reg) :
    ∀ n s acc res, cwRxRunFrameNoSeed mmioVal avoidB lo hi pLo pHi untr n s acc = some res →
      rxRunDirectFrame seed mmioVal avoidB lo hi pLo pHi untr n s acc = some res
  | 0, _, _, _, h => h
  | n + 1, s, acc, res, h => by
    unfold cwRxRunFrameNoSeed at h
    cases hNs : cwStepNoSeed s with
    | false => simp [hNs] at h
    | true =>
      simp only [hNs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      unfold rxRunDirectFrame; rw [cwStepNoSeed_eq seed mmioVal avoidB s hNs]
      cases hF : rxStepFrame lo hi pLo pHi untr s <;> rw [hF] at h
      · cases h
      · cases hS : rxStepDirect 0#32 mmioVal avoidB s <;> rw [hS] at h
        · cases h
        · exact cwRxRunFrameNoSeed_eq seed mmioVal avoidB lo hi pLo pHi untr n _ _ res h

private theorem cwRxRunFrameNoSeed_map (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (avoidB : BitVec 32 → Bool) (lo hi pLo pHi : Nat) (untr : List Reg)
    (n : Nat) (s : RxState) (acc : RxMmioSummary) (P : RxState × RxMmioSummary → Bool)
    (h : (cwRxRunFrameNoSeed mmioVal avoidB lo hi pLo pHi untr n s acc).map P = some true) :
    (rxRunDirectFrame seed mmioVal avoidB lo hi pLo pHi untr n s acc).map P = some true := by
  cases hr : cwRxRunFrameNoSeed mmioVal avoidB lo hi pLo pHi untr n s acc with
  | none => rw [hr] at h; cases h
  | some res => rw [cwRxRunFrameNoSeed_eq seed mmioVal avoidB lo hi pLo pHi untr n s acc res hr]
                rw [hr] at h; exact h

private theorem cwRxRunDirectNoSeed_eq (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (avoidB : BitVec 32 → Bool) :
    ∀ n s res, cwRxRunDirectNoSeed mmioVal avoidB n s = some res →
      rxRunDirect seed mmioVal avoidB n s = some res
  | 0, _, _, h => h
  | n + 1, s, res, h => by
    unfold cwRxRunDirectNoSeed at h
    cases hNs : cwStepNoSeed s with
    | false => simp [hNs] at h
    | true =>
      simp only [hNs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      unfold rxRunDirect; rw [cwStepNoSeed_eq seed mmioVal avoidB s hNs]
      cases hS : rxStepDirect 0#32 mmioVal avoidB s <;> rw [hS] at h
      · cases h
      · exact cwRxRunDirectNoSeed_eq seed mmioVal avoidB n _ res h

private theorem cwRxRunDirectNoSeed_map (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (avoidB : BitVec 32 → Bool) (n : Nat) (s : RxState) (P : RxState → Bool)
    (h : (cwRxRunDirectNoSeed mmioVal avoidB n s).map P = some true) :
    (rxRunDirect seed mmioVal avoidB n s).map P = some true := by
  cases hr : cwRxRunDirectNoSeed mmioVal avoidB n s with
  | none => rw [hr] at h; cases h
  | some res => rw [cwRxRunDirectNoSeed_eq seed mmioVal avoidB n s res hr]
                rw [hr] at h; exact h

private theorem cwC9aP1_rfl (x : BitVec 32) :
    (rxRunDirectFrame x vaChMmio (fun p => p != 0x6000_6c9a#32) 0x611f_c000 0x611f_f800
        0x611f_f42c 0x611f_f800 [] 481 cwC9aP1Init ⟨0, 0, false, false⟩).map (fun p =>
      let s := p.1
      let baseIdx := (0x611f_f374 - 0x611f_c000) / 4
      (s.pc == 0x6001_3eb4#32) && (s.regs.get .ra == some 0x6000_6cbc#32) &&
      (s.regs.get .sp == some 0x611f_f2dc#32) && (s.regs.get .s0 == some 0x611f_f754#32) &&
      (s.regs.get .a0 == some 0x611f_f374#32) && (s.regs.get .a1 == some 0x611f_f754#32) &&
      (s.regs.get .a2 == some 0x611f_f7f4#32) && (s.regs.get .a3 == some 0x611f_f41c#32) &&
      (s.regs.get .a4 == some 0xa8#32) && (s.regs.get .a7 == some 0xa8#32) &&
      (s.regs.get .t6 == some 0x611f_f414#32) && (p.2.digCnt == 0) &&
      (vaSha512Hdr924.all fun q => s.sramHi.get 6 (baseIdx + q.1) == some q.2)) = some true :=
  cwRxRunFrameNoSeed_map x _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

private theorem cwC9aP2_rfl (x : BitVec 32) :
    (rxRunDirectFrame x vaChMmio (fun p => p != 0x6000_6c9a#32) 0x611f_c000 0x611f_f42c
        0x611f_f374 0x611f_f418 [] 106 cwC9aP2Init ⟨0, 0, false, false⟩).map (fun p =>
      let s := p.1
      (s.pc == 0x6000_6d32#32) && (s.regs.get .sp == some 0x611f_f1fc#32) &&
      (s.regs.get .s2 == some 0x611f_f334#32) && (s.regs.get .s3 == some 0x611f_f394#32) &&
      (s.regs.get .s8 == some 0x611f_f374#32) && (p.2.digCnt == 0)) = some true :=
  cwRxRunFrameNoSeed_map x _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

private theorem cwC9aP3_rfl (x : BitVec 32) :
    (rxRunDirect x vaChMmio (fun p => p != 0x6000_6c9a#32) 229 cwC9aP3Init).map (fun s =>
      (s.pc == 0x6001_3eb6#32) && (s.regs.get .t6 == some 0x4002_0400#32)) = some true :=
  cwRxRunDirectNoSeed_map x _ _ _ _ _ (by decide +kernel)

private theorem cw_step_avoids {env : MmioEnv 32} {P : BitVec 32 → Prop} {pc : BitVec 32}
    {s0 s1 : MmioState 32} (hPc : s0.mach.pc = pc64 pc) (hP : P pc) (hS : Boot0Step env s0 s1) :
    Boot0StepsAvoids env P 1 s0 s1 :=
  ⟨.step hS (.refl _), fun j hj sj hSj => by
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    have hEq := MmioByteSteps.deterministic hSj (.refl _)
    subst hEq; unfold pc32; rw [hPc, cw_pc64_to32]; exact hP⟩

private theorem cw_storeInt_byte0_eq {dmem : Mem 32} {src dst : BitVec 32} {b0 : UInt8} {raw : Int}
    (hLd : Mem.loadInt dmem src 4 = some raw) (hB0 : dmem.get? src = some b0) :
    (Mem.storeInt dmem dst 4 (BitVec.ofInt 32 raw).toInt).get? dst = some b0 := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at hLd
  change (([0, 1, 2, 3].map fun j => dmem.get? (src + BitVec.ofNat 32 j)).mapM id).map
    Int.ofBytes = some raw at hLd
  simp only [List.map_cons, List.map_nil, BitVec.add_zero, hB0, List.mapM_cons, List.mapM_nil,
    id_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at hLd
  cases h1 : dmem.get? (src + 1#32) with
  | none => rw [h1] at hLd; cases hLd
  | some b1 =>
    cases h2 : dmem.get? (src + 2#32) with
    | none => rw [h1, h2] at hLd; cases hLd
    | some b2 =>
      cases h3 : dmem.get? (src + 3#32) with
      | none => rw [h1, h2, h3] at hLd; cases hLd
      | some b3 =>
        rw [h1, h2, h3] at hLd
        simp only [Option.bind_some, Option.map_some, Option.some.injEq, Int.ofBytes,
          List.foldr_cons, List.foldr_nil] at hLd
        have hSt : (Mem.storeInt dmem dst 4 (BitVec.ofInt 32 raw).toInt).get? (dst +
          BitVec.ofNat 32 0) =
            some
              ((Int.toBytes 4 (BitVec.ofInt 32 raw).toInt)[0]'(by
              rw [Int.toBytes_length]
              decide)) := by
          rw [LeanQbe.T.mem_storeInt_def]
          exact storeBytes_get?_inside (by rw [Int.toBytes_length]; decide)
            (by rw [Int.toBytes_length]; decide)
        rw [BitVec.add_zero] at hSt; rw [hSt]; congr 1
        simp only [int_toBytes4_eq_u32, List.getElem_cons_zero]
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
        have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
        have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
        have hb3 : b3.toNat < 256 := b3.toBitVec.isLt
        have hRawNat : raw =
          ↑(b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) := by
          rw [← hLd]
          simp only [Int.zero_mul, Int.zero_add, Int.natCast_add, Int.natCast_mul,
            show ((256 : Nat) : Int) = 256 from rfl, Int.add_comm, Int.mul_comm]
        have hPackLt : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) < 2 ^ 32 :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_right hb0 _)
            (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 256
              (Nat.le_trans (Nat.add_le_add_right (Nat.le_sub_one_of_lt hb1) _)
                (Nat.add_le_add_left (Nat.mul_le_mul_left 256
                  (Nat.le_trans (Nat.add_le_add_right (Nat.le_sub_one_of_lt hb2) _)
                    (Nat.add_le_add_left (Nat.mul_le_mul_left 256 (Nat.le_sub_one_of_lt hb3)) _)))
                  _))) _) (by decide))
        have hBvNat : (BitVec.ofInt 32 raw).toNat =
            b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
          rw [hRawNat, BitVec.toNat_ofInt,
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hPackLt),
              Int.toNat_natCast]
        change (((BitVec.ofInt 32 raw).setWidth 8).toNat) = b0.toNat
        rw [BitVec.toNat_setWidth, hBvNat, show 2 ^ 8 = 256 from rfl,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb0]

private theorem cw_c9a_hits_mmio_no_revisit (env : MmioEnv 32) {x : BitVec 32}
    (st : MmioState 32) (hCh : VaChReady env) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6000_6c9a#32)
    (hSp : st.mach.data.regs.get .sp = 0x611f_f2ec#32)
    (hS0 : st.mach.data.regs.get .s0 = 0x611f_f5c4#32)
    (hS1 : st.mach.data.regs.get .s1 = 0x611f_f754#32)
    (hHdr : ∀ p ∈ vaSha512Hdr924,
      Mem.loadInt st.mach.data.dmem (0x611f_f754#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
        some (p.2.toNat : Int))
    (hPos : st.mach.data.dmem.get? (0x611f_f754#32 + 160#32) = some 28) :
    ∀ m ≥ 1, ∀ s2, Boot0Steps env m st s2 → s2.mach.pc = pc64 0x6000_6c9a#32 →
      s2.mmioLog ≠ st.mmioLog := by
  have hd0 : boot0FetchDecode 0x6000_6c9a#32 = some (4, ⟨.ADDI .a1 .sp (.int64 137)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  obtain ⟨st1, hSt1, hL1, hPc1, hD1, hR1⟩ := vc_step_alu env hPc hd0 (Or.inl ⟨.sp, 137, rfl, rfl⟩)
  have hChAg : ∀ (e : MmioEnv 32) (t0 : Nat), VaChReady e → RxEnvAgrees t0 e vaChMmio :=
    fun e t0 hCe dt addr w v h => by
      match w, h with
      | 32, h =>
        by_cases hA : addr = 0x4002_b00c#32
        · subst hA; simp only [vaChMmio, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h; exact hCe (t0 + dt)
        · have hF : (addr == 0x4002_b00c#32) = false := beq_false_of_ne hA
          simp only [vaChMmio, hF, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h
      | 10, h | 11, h | 12, h | 13, h | 14, h | 15, h | 16, h | 17, h | 18, h | 19, h
      | 20, h | 21, h | 22, h | 23, h | 24, h | 25, h | 26, h | 27, h | 28, h | 29, h
      | 30, h | 31, h | n + 33, h => cases h
  have hFoldHdr : ∀ (dmem : Mem 32) (base : BitVec 32) (baseIdx : Nat),
      (∀ p ∈ vaSha512Hdr924, baseIdx + p.1 < 4096 ∧
        RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * (baseIdx + p.1)) = base + BitVec.ofNat 32 (4 * p.1) ∧
        Mem.loadInt dmem (base + BitVec.ofNat 32 (4 * p.1)) 4 = some (p.2.toNat : Int)) →
      RxSramAgrees 6 RX_SRAM_HI_BASE
        (vaSha512Hdr924.foldl (fun (t : RxSram) (p : Nat × BitVec 32) =>
          t.set 6 (baseIdx + p.1) (some p.2)) (.leaf none)) dmem := by
    intro dmem base baseIdx hAll
    have hGo : ∀ (l : List (Nat × BitVec 32)) (acc : RxSram),
        RxSramAgrees 6 RX_SRAM_HI_BASE acc dmem → (∀ p ∈ l, p ∈ vaSha512Hdr924) →
        RxSramAgrees 6 RX_SRAM_HI_BASE
          (l.foldl (fun (t : RxSram) (p : Nat × BitVec 32) => t.set 6 (baseIdx +
            p.1) (some p.2)) acc)
          dmem := by
      intro l; induction l with
      | nil => intro acc hAcc _; exact hAcc
      | cons hd tl ih =>
        intro acc hAcc hSub
        obtain ⟨hLt, hEqA, hLd⟩ := hAll hd (hSub hd (by simp))
        refine ih _ (fun wIdx w hw hGet => ?_) (fun p hp => hSub p (by simp [hp]))
        by_cases he : wIdx = baseIdx + hd.1
        · subst he; rw [Tree4.get_set_same] at hGet
          have := Option.some.inj hGet; subst this; rw [hEqA]; exact hLd
        · rw [Tree4.get_set_ne 6 acc _ wIdx (some hd.2) hLt hw (Ne.symm he)] at hGet
          exact hAcc wIdx w hw hGet
    exact hGo vaSha512Hdr924 (.leaf none) (fun _ _ _ h => by rw [vc_tree4_get_leaf] at h; cases h)
      (fun _ h => h)
  -- Segment 1 (`c9a+1 → c9a+482`, 481 steps, protecting `[0x611f_f42c, 0x611f_f800)`)
  have hM1 : RxStateMatches st1.tick cwC9aP1Init st1 := by
    refine ⟨hPc1, (Nat.add_zero _).symm, ?_,
      (fun _ _ _ h => by dsimp only [cwC9aP1Init] at h; rw [vc_tree4_get_leaf] at h; cases h), ?_⟩
    · exact rxRegs_set_agrees_same .s1 _ (rxRegs_set_agrees_same .s0 _
        (rxRegs_set_agrees_same .a1 _ (rxRegs_set_agrees_same .sp _ (rxRegs_empty_agrees _)
          (by rw [hR1, regFile_get_set_of_ne _ (by decide), hSp]))
          (by rw [hR1, regFile_get_set_same _ (by decide), hSp]; decide))
        (by rw [hR1, regFile_get_set_of_ne _ (by decide), hS0]))
        (by rw [hR1, regFile_get_set_of_ne _ (by decide), hS1])
    · exact hFoldHdr st1.mach.data.dmem 0x611f_f754#32 ((0x611f_f754 - 0x611f_c000) / 4) fun p hp =>
        by
        refine ⟨?_, ?_, by rw [hD1]; exact hHdr p hp⟩ <;>
          (simp only [vaSha512Hdr924, List.mem_cons, List.not_mem_nil, or_false] at hp
           rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have hP1Dec := cwC9aP1_rfl x
  cases hR1x : rxRunDirectFrame x vaChMmio (fun p => p != 0x6000_6c9a#32) 0x611f_c000 0x611f_f800
      0x611f_f42c 0x611f_f800 [] 481 cwC9aP1Init ⟨0, 0, false, false⟩ with
  | none => rw [hR1x] at hP1Dec; cases hP1Dec
  | some p1 =>
    rcases p1 with ⟨s482, acc1⟩
    rw [hR1x] at hP1Dec
    simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true] at hP1Dec
    rcases hP1Dec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1Pc, h1Ra⟩, h1Sp⟩, h1S0⟩, h1A0⟩, h1A1⟩, h1A2⟩, h1A3⟩,
      h1A4⟩, h1A7⟩, h1T6⟩, h1Dig0⟩, h1Hdr⟩
    let envD1 := withDigestFrom st1.tick env []
    obtain ⟨st482, pfx1, hB482D, hInv482, _, _, _, hM482, hMem482, _, hLog482, _, hDig482, _, _,
      _⟩ :=
      rxRunDirectFrame_sound envD1 (by decide) (by decide) 481
        (hChAg envD1 st1.tick (vaChReady_of_nonDigestEq (withDigestFrom_nonDigestEq ..) hCh))
        (withDigestFrom_envDigestFrom st1.tick env []) (hD1.symm ▸ hInv) hM1 hR1x
    have hB482 : Boot0StepsAvoids env (fun p => (p != 0x6000_6c9a#32) = true) 481 st1 st482 :=
      cw_boot0StepsAvoids_of_withDigestFrom_zero hB482D hLog482
        (by simpa [h1Dig0] using hDig482.symm)
    -- Step 2: `LW a5, 0(a2)` (`0x6001_3eb4`) + `SW a5, 0(t6)` (`0x6001_3eb6`) copying byte 0 = 28!
    have hdLw : boot0FetchDecode 0x6001_3eb4#32 = some (2, ⟨.LW .a5 ⟨.a2, .int64 0⟩⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hdSw : boot0FetchDecode 0x6001_3eb6#32 = some (4, ⟨.SW .a5 ⟨.t6, .int64 0⟩⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hA2_482 : st482.mach.data.regs.get .a2 = 0x611f_f7f4#32 := hM482.2.2.1 .a2 _ h1A2
    have hT6_482 : st482.mach.data.regs.get .t6 = 0x611f_f414#32 := hM482.2.2.1 .t6 _ h1T6
    obtain ⟨raw40, hRaw40⟩ := sram_loadInt_isSome hInv482.2.1
      (by
        unfold InSramSpan SRAM_BASE SRAM_TOP; exact ⟨by decide,
        by decide⟩ : InSramSpan 0x611f_f7f4#32 4)
    obtain ⟨rawDst, hRawDst⟩ := sram_loadInt_isSome hInv482.2.1
      (by
        unfold InSramSpan SRAM_BASE SRAM_TOP; exact ⟨by decide,
        by decide⟩ : InSramSpan 0x611f_f414#32 4)
    obtain ⟨st483, hSt483, _, hPc483, hD483, hR483⟩ := vc_step_lw env (h1Pc ▸ hM482.1) hdLw
      (by rw [hA2_482]; decide) (by rw [hA2_482]; simpa using hRaw40)
    obtain ⟨st484, hSt484, _, hPc484, hR484, hD484⟩ := vc_step_sw env hPc483 hdSw
      (by rw [hR483, regFile_get_set_of_ne _ (by decide), hT6_482]; decide)
      (by rw [hD483, hR483, regFile_get_set_of_ne _ (by decide), hT6_482]; simpa using hRawDst)
    have hPos482 : st482.mach.data.dmem.get? 0x611f_f7f4#32 = some 28 := by
      rw [hMem482 0x611f_f7f4#32 (Or.inr (Or.inr ⟨by decide, by decide⟩)), hD1]; exact hPos
    have hD484' : st484.mach.data.dmem =
        Mem.storeInt st482.mach.data.dmem 0x611f_f414#32 4 (BitVec.ofInt 32 raw40).toInt := by
      rw [hD484, hD483, hR483, regFile_get_set_of_ne _ (by decide), hT6_482,
          regFile_get_set_same _ (by decide)]; rfl
    have hPos484 : st484.mach.data.dmem.get? 0x611f_f414#32 = some 28 := by
      rw [hD484']; exact cw_storeInt_byte0_eq hRaw40 hPos482
    have hInv484 : FiveCoreRealMemInv x st484.mach.data.dmem := by
      rw [hD484']
      have hSp4 : InSramSpan 0x611f_f414#32 4 := ⟨by decide, by decide⟩
      exact nonSramEq_preserves_realMemInv (nonSramEq_storeInt_sram hSp4 _)
        (sram_storeInt_preserves_layout hInv482.1 hSp4 _)
        (sram_storeInt_preserves_sramMapped hInv482.2.1 _ 4 (by decide) _) hInv482
    have hHdr484 : ∀ p ∈ vaSha512Hdr924,
        Mem.loadInt st484.mach.data.dmem (0x611f_f374#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
          some (p.2.toNat : Int) := fun p hp => by
      have hP7 : p.1 < 7 := by
        simp only [vaSha512Hdr924, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hLoad482 : Mem.loadInt st482.mach.data.dmem (0x611f_f374#32 +
        BitVec.ofNat 32 (4 * p.1)) 4 =
          some (p.2.toNat : Int) := by
        have hEqA : RX_SRAM_HI_BASE +
          BitVec.ofNat 32 (4 * ((0x611f_f374 - 0x611f_c000) / 4 + p.1)) =
            0x611f_f374#32 + BitVec.ofNat 32 (4 * p.1) := by
          simp only [vaSha512Hdr924, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [← hEqA]
        exact hM482.2.2.2.2 _ _ (Nat.lt_trans (Nat.add_lt_add_left hP7 _) (by decide)) (h1Hdr p hp)
      rw [← hLoad482, hD484']; apply va_loadWord_of_bytes; intro j hj
      rw [LeanQbe.T.mem_storeInt_def]
      exact storeBytes_get?_outside (by rw [Int.toBytes_length]; decide) (fun i hi heq => by
        rw [Int.toBytes_length] at hi
        have hN := congrArg BitVec.toNat heq
        have hB1 : (0x611f_f374#32 : BitVec 32).toNat = 0x611f_f374 := by decide
        have hB2 : (0x611f_f414#32 : BitVec 32).toNat = 0x611f_f414 := by decide
        have hP4 : 4 * p.1 + j < 28 :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
            (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_sub_one_of_lt hP7)) 4)
        rw [cw_bv32_add2 hB1 (by
              rw [Nat.add_assoc]
              exact Nat.lt_trans (Nat.add_lt_add_left hP4 _) (by decide)),
            vc_bv32_add_ofNat (hB2 ▸ Nat.lt_trans (Nat.add_lt_add_left hi _) (by decide)), hB2]
          at hN
        exact Nat.ne_of_lt (Nat.lt_of_lt_of_le
          (by rw [Nat.add_assoc]; exact Nat.lt_trans (Nat.add_lt_add_left hP4 _) (by decide))
          (Nat.le_add_right _ i)) hN)
    -- Segment 2 (`c9a+484 → c9a+590`, 106 steps, protecting `[0x611f_f374, 0x611f_f418)`)
    have hM484 : RxStateMatches st484.tick cwC9aP2Init st484 := by
      have hG : ∀ r : Reg, r ≠ .a5 → st484.mach.data.regs.get r = st482.mach.data.regs.get r :=
        fun r hr => by rw [hR484, hR483, regFile_get_set_of_ne _ hr.symm]
      refine ⟨hPc484, (Nat.add_zero _).symm, ?_,
        (fun _ _ _ h => by dsimp only [cwC9aP2Init] at h; rw [vc_tree4_get_leaf] at h; cases h),
        (fun _ _ _ h => by dsimp only [cwC9aP2Init] at h; rw [vc_tree4_get_leaf] at h; cases h)⟩
      exact rxRegs_set_agrees_same .t6 _ (rxRegs_set_agrees_same .a7 _ (rxRegs_set_agrees_same .a4 _
        (rxRegs_set_agrees_same .a3 _ (rxRegs_set_agrees_same .a2 _ (rxRegs_set_agrees_same .a1 _
        (rxRegs_set_agrees_same .a0 _ (rxRegs_set_agrees_same .s0 _ (rxRegs_set_agrees_same .sp _
          (rxRegs_set_agrees_same .ra _ (rxRegs_empty_agrees _)
            (by rw [hG .ra (by decide)]; exact hM482.2.2.1 .ra _ h1Ra))
          (by rw [hG .sp (by decide)]; exact hM482.2.2.1 .sp _ h1Sp))
          (by rw [hG .s0 (by decide)]; exact hM482.2.2.1 .s0 _ h1S0))
          (by rw [hG .a0 (by decide)]; exact hM482.2.2.1 .a0 _ h1A0))
          (by rw [hG .a1 (by decide)]; exact hM482.2.2.1 .a1 _ h1A1))
          (by rw [hG .a2 (by decide)]; exact hA2_482))
          (by rw [hG .a3 (by decide)]; exact hM482.2.2.1 .a3 _ h1A3))
          (by rw [hG .a4 (by decide)]; exact hM482.2.2.1 .a4 _ h1A4))
          (by rw [hG .a7 (by decide)]; exact hM482.2.2.1 .a7 _ h1A7))
          (by rw [hG .t6 (by decide)]; exact hT6_482)
    have hP2Dec := cwC9aP2_rfl x
    cases hR2x : rxRunDirectFrame x vaChMmio (fun p => p != 0x6000_6c9a#32) 0x611f_c000 0x611f_f42c
        0x611f_f374 0x611f_f418 [] 106 cwC9aP2Init ⟨0, 0, false, false⟩ with
    | none => rw [hR2x] at hP2Dec; cases hP2Dec
    | some p2 =>
      rcases p2 with ⟨s590, acc2⟩
      rw [hR2x] at hP2Dec
      simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at hP2Dec
      rcases hP2Dec with ⟨⟨⟨⟨⟨h2Pc, h2Sp⟩, h2S2⟩, h2S3⟩, h2S8⟩, h2Dig0⟩
      let envD2 := withDigestFrom st484.tick env []
      obtain ⟨st590, pfx2, hB590D, hInv590, _, _, _, hM590, hMem590, _, hLog590, _, hDig590, _, _,
        _⟩ :=
        rxRunDirectFrame_sound envD2 (by decide) (by decide) 106
          (hChAg envD2 st484.tick (vaChReady_of_nonDigestEq (withDigestFrom_nonDigestEq ..) hCh))
          (withDigestFrom_envDigestFrom st484.tick env []) hInv484 hM484 hR2x
      have hB590 : Boot0StepsAvoids env (fun p => (p != 0x6000_6c9a#32) = true) 106 st484 st590 :=
        cw_boot0StepsAvoids_of_withDigestFrom_zero hB590D hLog590
          (by simpa [h2Dig0] using hDig590.symm)
      -- Step 3 (`c9a+590 → c9a+591`): 1-step `LBU s5, 160(s8)`
      have hdLbu : boot0FetchDecode 0x6000_6d32#32 = some (4, ⟨.LBU .s5 ⟨.s8, .int64 160⟩⟩) :=
        boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
      have hPos590 : st590.mach.data.dmem.get? 0x611f_f414#32 = some 28 := by
        rw [hMem590 0x611f_f414#32 (Or.inr (Or.inr ⟨by decide, by decide⟩)), hPos484]
      have hLdPos : Mem.loadInt st590.mach.data.dmem (st590.mach.data.regs.get .s8 + 160#32) 1 =
          some (28 : Int) := by
        rw [hM590.2.2.1 .s8 _ h2S8,
          show (0x611f_f374#32 : BitVec 32) + 160#32 = 0x611f_f414#32 by decide,
            LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
        simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, hPos590,
          List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some, Option.map_some]; rfl
      obtain ⟨st591, hSt591, _, hPc591, hD591, hR591⟩ :=
        vc_step_lbu env (h2Pc ▸ hM590.1) hdLbu hLdPos
      -- Segment 3 (`c9a+591 → c9a+820`, 229 steps)
      have hM591 : RxStateMatches st591.tick cwC9aP3Init st591 := by
        refine ⟨hPc591, (Nat.add_zero _).symm, ?_,
          (fun _ _ _ h => by dsimp only [cwC9aP3Init] at h; rw [vc_tree4_get_leaf] at h; cases h),
            ?_⟩
        · exact rxRegs_set_agrees_same .s8 _ (rxRegs_set_agrees_same .s5 _
            (rxRegs_set_agrees_same .s3 _ (rxRegs_set_agrees_same .s2 _
              (rxRegs_set_agrees_same .sp _ (rxRegs_empty_agrees _)
                (by rw [hR591, regFile_get_set_of_ne _ (by decide)]; exact hM590.2.2.1 .sp _ h2Sp))
              (by rw [hR591, regFile_get_set_of_ne _ (by decide)]; exact hM590.2.2.1 .s2 _ h2S2))
              (by rw [hR591, regFile_get_set_of_ne _ (by decide)]; exact hM590.2.2.1 .s3 _ h2S3))
            (by rw [hR591, regFile_get_set_same _ (by decide)]; rfl))
            (by rw [hR591, regFile_get_set_of_ne _ (by decide)]; exact hM590.2.2.1 .s8 _ h2S8)
        · exact hFoldHdr st591.mach.data.dmem 0x611f_f374#32 ((0x611f_f374 -
            0x611f_c000) / 4) fun p hp => by
            refine ⟨?_, ?_, ?_⟩
            · simp only [vaSha512Hdr924, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            · simp only [vaSha512Hdr924, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            · rw [hD591, ← hHdr484 p hp]; apply va_loadWord_of_bytes; intro j hj
              have hP7 : p.1 < 7 := by
                simp only [vaSha512Hdr924, List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              have hB1 : (0x611f_f374#32 : BitVec 32).toNat = 0x611f_f374 := by decide
              have hP4 : 4 * p.1 + j < 28 :=
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
                  (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_sub_one_of_lt hP7)) 4)
              have hTo : (0x611f_f374#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j).toNat =
                  0x611f_f374 + 4 * p.1 + j :=
                cw_bv32_add2 hB1 (by
                  rw [Nat.add_assoc]
                  exact Nat.lt_trans (Nat.add_lt_add_left hP4 _) (by decide))
              exact hMem590 _ (Or.inr (Or.inr
                ⟨hTo ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
                 hTo ▸ by
                   rw [Nat.add_assoc]
                   exact Nat.lt_trans (Nat.add_lt_add_left hP4 _) (by decide)⟩))
      have hP3Dec := cwC9aP3_rfl x
      cases hR3x : rxRunDirect x vaChMmio (fun p => p != 0x6000_6c9a#32) 229 cwC9aP3Init with
      | none => rw [hR3x] at hP3Dec; cases hP3Dec
      | some s820 =>
        rw [hR3x] at hP3Dec
        simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at hP3Dec
        obtain ⟨st820, hB820, hInv820, _, _, _, hM820⟩ :=
          rxRunDirect_sound env 229 (hChAg env st591.tick hCh) (hD591.symm ▸ hInv590) hM591 hR3x
        have hT6_820 : st820.mach.data.regs.get .t6 = 0x4002_0400#32 := hM820.2.2.1 .t6 _ hP3Dec.2
        obtain ⟨stG, hStepG, _, hGrowG⟩ := cw_step_mmio_sw_grow env hInv820
          (hP3Dec.1 ▸ hM820.1) hdSw (by rw [hT6_820]; decide) (by rw [hT6_820]; decide)
        have hBTail := boot0StepsAvoids_trans
          (boot0StepsAvoids_trans
            (boot0StepsAvoids_trans
              (boot0StepsAvoids_trans
                (boot0StepsAvoids_trans hB482 (cw_step_avoids (h1Pc ▸ hM482.1) (by decide) hSt483))
                (cw_step_avoids hPc483 (by decide) hSt484))
              (boot0StepsAvoids_trans hB590 (cw_step_avoids (h2Pc ▸ hM590.1) (by decide) hSt591)))
            hB820)
          (cw_step_avoids (hP3Dec.1 ▸ hM820.1) (by decide) hStepG)
        have hBAll : Boot0Steps env (1 + _) st stG :=
          boot0Steps_trans (.step hSt1 (.refl _)) hBTail.1
        have hGrowAll : st.mmioLog.length < stG.mmioLog.length := by
          rcases boot0Steps_mmioLogExtends
            (boot0Steps_trans (boot0Steps_trans (boot0Steps_trans (boot0Steps_trans hB482.1
              (.step hSt483 (.step hSt484 (.refl _)))) hB590.1)
                (.step hSt591 (.refl _))) hB820.1) with
            ⟨pfx, hLp⟩
          have hL820 := congrArg List.length hLp; rw [List.length_append, hL1] at hL820
          exact Nat.lt_of_le_of_lt (hL820 ▸ Nat.le_add_left st.mmioLog.length pfx.length) hGrowG
        apply boot0Steps_no_revisit_of_avoid_and_grow hBAll _ hGrowAll
        intro j hj1 hjLt sj hSj
        have hJm : j = 1 + (j - 1) := (Nat.add_sub_of_le hj1).symm
        rw [hJm] at hSj
        obtain ⟨sm, hA, hB⟩ := cw_boot0Steps_split hSj
        have hSm : sm = st1 := MmioByteSteps.deterministic hA (.step hSt1 (.refl _))
        subst hSm
        have hAv := hBTail.2 (j - 1)
          (Nat.sub_lt_left_of_lt_add hj1 (Nat.add_comm 1 _ ▸ hjLt)) sj hB
        simp only [bne_iff_ne] at hAv; exact hAv

private theorem cw_ph_pre_tryFrom (env0 : MmioEnv 32) {x : BitVec 32} (st : MmioState 32)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_VERIFY_PREHASHED)
    (hSp : st.mach.data.regs.get .sp = 0x611f_f42c#32)
    (hRa : st.mach.data.regs.get .ra = 0x6000_b66a#32)
    (hA0 : st.mach.data.regs.get .a0 = 0x611f_f5c4#32)
    (hA1 : st.mach.data.regs.get .a1 = 0x611f_f754#32)
    (hA2 : st.mach.data.regs.get .a2 = 0x611f_f714#32)
    (hSig : ∀ i < 64, st.mach.data.dmem.get? (0x611f_f714#32 + BitVec.ofNat 32 i) =
      some ((vexRBytes ++ vexSBytes).getD i 0)) :
    ∃ (n10 nT : Nat) (st10 stBr : MmioState 32),
      Boot0StepsAvoids env0 (fun p => isCryptoPcB p = true) n10 st st10 ∧
      st10.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st10.mach.data.dmem ∧
      st10.mach.pc = pc64 0x6001_1c42#32 ∧ st10.mach.data.regs.get .sp = 0x611f_f2ec#32 ∧
      st10.mach.data.regs.get .ra = 0x6000_6c90#32 ∧ st10.mach.data.regs.get .a0 = 0x611f_f374#32 ∧
      st10.mach.data.regs.get .a1 = 0x611f_f714#32 ∧ st10.mach.data.regs.get .s0 = 0x611f_f5c4#32 ∧
      st10.mach.data.regs.get .s1 = 0x611f_f754#32 ∧
      (∀ r ∈ [Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
        st10.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Mem.loadInt st10.mach.data.dmem 0x611f_f428#32 4 =
        some ((0x6000_b66a#32 : BitVec 32).toNat : Int) ∧
      Mem.loadInt st10.mach.data.dmem 0x611f_f424#32 4 =
        some ((st.mach.data.regs.get .s0).toNat : Int) ∧
      Mem.loadInt st10.mach.data.dmem 0x611f_f420#32 4 =
        some ((st.mach.data.regs.get .s1).toNat : Int) ∧
      (∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
        st10.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
      Boot0Steps env0 (nT + 2) st10 stBr ∧ stBr.mmioLog = st.mmioLog ∧
      FiveCoreRealMemInv x stBr.mach.data.dmem ∧ NonSramEq st.mach.data.dmem stBr.mach.data.dmem ∧
      stBr.mach.pc = pc64 0x6000_6c9a#32 ∧ stBr.mach.data.regs.get .sp = 0x611f_f2ec#32 ∧
      stBr.mach.data.regs.get .s0 = 0x611f_f5c4#32 ∧ stBr.mach.data.regs.get .s1 = 0x611f_f754#32 ∧
      (∀ r ∈ [Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
        stBr.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Mem.loadInt stBr.mach.data.dmem 0x611f_f428#32 4 =
        some ((0x6000_b66a#32 : BitVec 32).toNat : Int) ∧
      Mem.loadInt stBr.mach.data.dmem 0x611f_f424#32 4 =
        some ((st.mach.data.regs.get .s0).toNat : Int) ∧
      Mem.loadInt stBr.mach.data.dmem 0x611f_f420#32 4 =
        some ((st.mach.data.regs.get .s1).toNat : Int) ∧
      (∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
        stBr.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  let spBase : BitVec 32 := 0x611f_f04c#32
  let e : AvEnv :=
    { spBase := spBase, stkBytes := 992, ra := 0x6000_b66a#32, rf0 := st.mach.data.regs
    , argBase := fun t => if t == 0 then 0x611f_f5c4#32 else if t == 1 then 0x611f_f754#32
        else if t == 2 then 0x611f_f714#32 else 0#32
    , argSize := cwPhPre10Cfg.argSize, argWritable := cwPhPre10Cfg.argWritable
    , argAlign4 := cwPhPre10Cfg.argAlign4 }
  have hE : AvEnvValid e := by
    refine ⟨by change (0x611f_f04c#32 : BitVec 32).toNat % 4 = 0; decide,
      by change 992 % 4 = 0; decide, by change 992 ≤ 16384; decide,
      ⟨by change SRAM_BASE.toNat ≤ 0x611f_f04c; decide,
       by change 0x611f_f04c + 992 ≤ SRAM_TOP.toNat; decide⟩,
      by change (0x6000_b66a#32 : BitVec 32).toNat % 2 = 0; decide, fun tag hTag hPos => ?_⟩
    match tag, hTag with
    | 0, _ | 1, _ | 2, _ =>
        dsimp only [e, cwPhPre10Cfg]; exact ⟨fun _ => by decide, Or.inl ⟨by decide, by decide⟩⟩
    | 3, _ => simp [e, cwPhPre10Cfg] at hPos
  have hM0 : AvStateMatches e cwPhPre10Init st := by
    have hG : ∀ r : Reg, cwPhPre10Init.regs.get r = match r with
      | .x0 => .lit 0#32 | .x1 => .symRa | .x2 => .spOff 992
      | .x8 => .symCal .s0 | .x9 => .symCal .s1 | .x18 => .symCal .s2 | .x19 => .symCal .s3
      | .x20 => .symCal .s4 | .x21 => .symCal .s5 | .x22 => .symCal .s6 | .x23 => .symCal .s7
      | .x24 => .symCal .s8 | .x25 => .symCal .s9 | .x26 => .symCal .s10 | .x27 => .symCal .s11
      | .x10 => .argPtr 0 0 | .x11 => .argPtr 1 0 | .x12 => .argPtr 2 0 | _ => .unk := by
      intro r; cases r <;> rfl
    refine ⟨hPc, fun r => ?_, fun _ _ h => absurd rfl h⟩
    rw [hG r]; cases r with
    | x0 => exact regFile_get_x0 _ | x1 => exact hRa | x2 =>
        exact ⟨by change 992 ≤ 992; decide, hSp⟩
    | x10 => exact ⟨by decide, Nat.zero_le _, by simp [e, hA0]⟩
    | x11 => exact ⟨by decide, Nat.zero_le _, by simp [e, hA1]⟩
    | x12 => exact ⟨by decide, Nat.zero_le _, by simp [e, hA2]⟩
    | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
    | _ => trivial
  have hP10Dec : (avRun cwPhPre10Cfg [] isCryptoPcB 10 cwPhPre10Init).map (fun s =>
      !s.done && (s.pc == 0x6001_1c42#32) && (s.regs.get .sp == .spOff 672) &&
      (s.regs.get .ra == .lit 0x6000_6c90#32) && (s.regs.get .a0 == .spOff 808) &&
      (s.regs.get .a1 == .argPtr 2 0) && (s.regs.get .s0 == .argPtr 0 0) &&
      (s.regs.get .s1 == .argPtr 1 0) && (s.stk.get 6 247 == .symRa) &&
      (s.stk.get 6 246 == .symCal .s0) && (s.stk.get 6 245 == .symCal .s1) &&
      ([Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11].all
        fun r => s.regs.get r == .symCal r)) = some true := by decide +kernel
  cases hP10 : avRun cwPhPre10Cfg [] isCryptoPcB 10 cwPhPre10Init with
  | none => rw [hP10] at hP10Dec; cases hP10Dec
  | some s10 =>
    rw [hP10] at hP10Dec; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at hP10Dec
    rcases hP10Dec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h10D, h10Pc⟩, h10Sp⟩, h10Ra⟩, h10A0⟩, h10A1⟩, h10S0⟩, h10S1⟩,
      h10RaS⟩, h10S0S⟩, h10S1S⟩, h10Cal⟩
    obtain ⟨n10, st10, hB10, hL10, hInv10, hNs10, hPres10, hM10⟩ :=
      avRun_sound env0 hE (fun _ h => by cases h) 10 hInv hM0 hP10
    have hMem10 : ∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
        st10.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a hOut =>
      hPres10 a (cw_out_sub hOut
        (by change 0x611f_c000 ≤ 0x611f_f04c; decide)
        (by change 0x611f_f04c + 992 ≤ 0x611f_f42c; decide)) (fun _ _ hw => by cases hw)
    have hRa10 : Mem.loadInt st10.mach.data.dmem 0x611f_f428#32 4 =
        some ((0x6000_b66a#32 : BitVec 32).toNat : Int) := by
      have h := hM10.2.2 247 (by change 4 * 247 + 4 ≤ 992; decide) (by rw [h10RaS]; decide)
      rw [h10RaS] at h; rcases h with ⟨v, hL, hV⟩; subst hV; exact hL
    have hS010 : Mem.loadInt st10.mach.data.dmem 0x611f_f424#32 4 =
        some ((st.mach.data.regs.get .s0).toNat : Int) := by
      have h := hM10.2.2 246 (by change 4 * 246 + 4 ≤ 992; decide) (by rw [h10S0S]; decide)
      rw [h10S0S] at h; rcases h with ⟨v, hL, hV⟩; rw [hV] at hL; exact hL
    have hS110 : Mem.loadInt st10.mach.data.dmem 0x611f_f420#32 4 =
        some ((st.mach.data.regs.get .s1).toNat : Int) := by
      have h := hM10.2.2 245 (by change 4 * 245 + 4 ≤ 992; decide) (by rw [h10S1S]; decide)
      rw [h10S1S] at h; rcases h with ⟨v, hL, hV⟩; rw [hV] at hL; exact hL
    -- `bao1xBoot0_internalSignature_tryFrom_correct` on `st10`
    let sigB : Nat → UInt8 := fun i => (vexRBytes ++ vexSBytes).getD i 0
    obtain ⟨stW, r1, hS1, hOut1, _⟩ :=
      cw_mem_carve_sram_words st10.mach.data.dmem st10.mach.data.dmem spBase 168 hInv10.2.1
        ⟨by decide, by decide⟩ (fun _ _ => rfl)
    have hEx65 : ∀ i < 65, ∃ b : UInt8, r1.get? (0x611f_f374#32 + BitVec.ofNat 32 i) = some b := by
      intro i hi
      rw [hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi)]
      have hB0 : (0x611f_f374#32 : BitVec 32).toNat = 0x611f_f374 := by decide
      have hTo : (0x611f_f374#32 + BitVec.ofNat 32 i).toNat = 0x611f_f374 + i := by
        rw [vc_bv32_add_ofNat (hB0 ▸ Nat.lt_trans (Nat.add_lt_add_left hi _) (by decide)), hB0]
      exact hInv10.2.1 _ (hTo ▸ Nat.le_trans (by decide) (Nat.le_add_right _ i))
        (hTo ▸ Nat.lt_trans (Nat.add_lt_add_left hi _) (by decide))
    let sretInit : Nat → UInt8 := fun i => if hi : i < 65 then Classical.choose (hEx65 i hi) else 0
    obtain ⟨r2b, hS2b, hOut2b, _⟩ := cw_mem_carve_byte r1 0x611f_f374#32 65 sretInit (by decide)
      (fun i hi => by simp only [sretInit, hi,
        ↓reduceDIte]; exact Classical.choose_spec (hEx65 i hi))
    obtain ⟨r3, hS3, hOut3, _⟩ :=
      cw_mem_carve_byte r2b 0x611f_f714#32 64 sigB (by decide) (fun i hi => by
      have hB0 : (0x611f_f714#32 : BitVec 32).toNat = 0x611f_f714 := by decide
      have hTo : (0x611f_f714#32 + BitVec.ofNat 32 i).toNat = 0x611f_f714 + i := by
        rw [vc_bv32_add_ofNat (hB0 ▸ Nat.lt_trans (Nat.add_lt_add_left hi _) (by decide)), hB0]
      rw [hOut2b _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi),
          hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi),
          hMem10 _ (Or.inr (hTo ▸ Nat.le_trans (by decide) (Nat.le_add_right _ i)))]
      exact hSig i hi)
    obtain ⟨r4, hS4, _, _⟩ := cw_mem_carve_rodata st10.mach.data.dmem r3 RODATA_BASEPOINT_L_OFF 36
      hInv10.1 (by decide) (fun i hi => by
        rw [hOut3 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
            hOut2b _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
            hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi)])
    have hMemT0 := cw_carve_sep_chain2 (cw_carve_sep_chain2 (cw_carve_sep_chain2 hS1 hS2b) hS3) hS4
    obtain ⟨nT, stT, stW', sretOut, hBT, hLT, hPcT, hSpT, hCalT, hMemT, hTagT, _⟩ :=
      bao1xBoot0_internalSignature_tryFrom_correct env0 st10 (Eq r4) spBase 0x611f_f374#32
        0x611f_f714#32 0x6000_6c90#32 stW sretInit sigB
        (by have h := hM10.1; rw [h10D, h10Pc] at h; exact h)
        (by have h := hM10.2.1 .sp; rw [h10Sp] at h; exact h.2)
        (by have h := hM10.2.1 .a0; rw [h10A0] at h; exact h.2)
        (by have h := hM10.2.1 .a1; rw [h10A1] at h; simpa [e] using h.2.2)
        (by have h := hM10.2.1 .ra; rw [h10Ra] at h; exact h)
        (by decide) ⟨by decide,
          by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide) hMemT0
    have hPresT : ∀ a : BitVec 32,
        (a.toNat < 0x611f_f04c ∨ (0x611f_f2ec ≤ a.toNat ∧ a.toNat < 0x611f_f374) ∨
         0x611f_f3b5 ≤ a.toNat) →
        stT.mach.data.dmem.get? a = st10.mach.data.dmem.get? a := by
      intro a hOut
      have hO1 : 4 * 168 ≤ (a - spBase).toNat :=
        cw_sub_ge_of_out (lo := 0x611f_f04c) (by decide) (by decide)
          (cw_out_mid hOut (by decide) (Or.inl (by decide)) (by decide))
      have hO2 : 65 ≤ (a - 0x611f_f374#32).toNat :=
        cw_sub_ge_of_out (lo := 0x611f_f374) (by decide) (by decide)
          (cw_out_mid hOut (by decide) (Or.inr (by decide)) (by decide))
      have h0' : ((CryptoRegionV2.word spBase 168 stW).asSep ⋆
          ((CryptoRegionV2.byte 0x611f_f374#32 65 sretInit).asSep ⋆
           ((CryptoRegionV2.byte 0x611f_f714#32 64 sigB).asSep ⋆
            (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
              Eq r4))) st10.mach.data.dmem := by
        fperm hMemT0
      have h1' : ((CryptoRegionV2.word spBase 168 stW').asSep ⋆
          ((CryptoRegionV2.byte 0x611f_f374#32 65 sretOut).asSep ⋆
           ((CryptoRegionV2.byte 0x611f_f714#32 64 sigB).asSep ⋆
            (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ Eq r4))) stT.mach.data.dmem :=
              by
        fperm hMemT
      rw [LeanQbe.T.sep_iff] at h0' h1'
      rcases h0' with ⟨a1, b1, hu1, _, ha1, hb1⟩; rcases h1' with ⟨a1', b1', hu1', _, ha1', hb1'⟩
      rw [LeanQbe.T.sep_iff] at hb1 hb1'
      rcases hb1 with ⟨a2, q0, hu2, _, ha2, hq0⟩; rcases hb1' with ⟨a2', q1, hu2', _, ha2', hq1⟩
      have hQ : q1 = q0 := cw_sep_det_pair
        (cw_sep_det_pair (cw_sep_det_region _) (cw_sep_det_region _))
          (cw_sep_det_eq _) q1 q0 hq1 hq0
      rw [← hu1', ← hu1,
          cw_union_get?_right_of_none (cw_wordRegion_get?_none (by decide) ha1' a hO1),
          cw_union_get?_right_of_none (cw_wordRegion_get?_none (by decide) ha1 a hO1),
          ← hu2', ← hu2,
          cw_union_get?_right_of_none (cw_byteRegion_get?_none (by decide) ha2' a hO2),
          cw_union_get?_right_of_none (cw_byteRegion_get?_none (by decide) ha2 a hO2), hQ]
    have hSramT : SramMapped stT.mach.data.dmem := by
      intro a hLo hHi
      by_cases hIn1 : 0x611f_f04c ≤ a.toNat ∧ a.toNat < 0x611f_f2ec
      · have hM1 : ((CryptoRegionV2.word spBase 168 stW').asSep ⋆
            ((CryptoRegionV2.byte 0x611f_f374#32 65 sretOut).asSep ⋆
             (CryptoRegionV2.byte 0x611f_f714#32 64 sigB).asSep ⋆
             (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ Eq r4)) stT.mach.data.dmem :=
               by
          fperm hMemT
        rw [LeanQbe.T.sep_iff] at hM1; rcases hM1 with ⟨m1, m2, hu, hi, hm1, _⟩
        have hSub : (a - spBase).toNat < 4 * 168 := cw_sub_lt_of_in (by decide) (by decide) hIn1
        obtain ⟨b, hb⟩ := cw_wordRegion_get?_some (by decide) hm1 a hSub
        exact ⟨b, hu ▸ cw_union_get?_some_left hi hb⟩
      · by_cases hIn2 : 0x611f_f374 ≤ a.toNat ∧ a.toNat < 0x611f_f3b5
        · have hM2 : ((CryptoRegionV2.byte 0x611f_f374#32 65 sretOut).asSep ⋆
              ((CryptoRegionV2.word spBase 168 stW').asSep ⋆
               (CryptoRegionV2.byte 0x611f_f714#32 64 sigB).asSep ⋆
               (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
                 Eq r4)) stT.mach.data.dmem := by
            fperm hMemT
          rw [LeanQbe.T.sep_iff] at hM2; rcases hM2 with ⟨m1, m2, hu, hi, hm1, _⟩
          have hSub : (a - 0x611f_f374#32).toNat < 65 :=
            cw_sub_lt_of_in (by decide) (by decide) hIn2
          obtain ⟨b, hb⟩ := cw_byteRegion_get?_some (by decide) hm1 a hSub
          exact ⟨b, hu ▸ cw_union_get?_some_left hi hb⟩
        · rw [hPresT a (cw_out_mid_of_not_in2 (by decide) hIn1 hIn2)]; exact hInv10.2.1 a hLo hHi
    obtain ⟨hInvT, hNsT⟩ := cw_inv_of_sram_patch hInv10 (fun a hOut =>
      hPresT a (cw_out_mid_sub hOut (by decide) (by decide))) hSramT
    have hSL : (List.range 32).map (fun i => sigB (32 + i)) = vexSBytes :=
      cw_map_range32_append_right cw_vexRBytes_length cw_vexSBytes_length
    have hTag0 : sretOut 0 = 0 := by rw [hTagT, hSL, ite_eq_left vexSBytes_lt_edL]
    have hByte0 : stT.mach.data.dmem.get? 0x611f_f374#32 = some 0 := by
      have hM2 : ((CryptoRegionV2.byte 0x611f_f374#32 65 sretOut).asSep ⋆
          ((CryptoRegionV2.word spBase 168 stW').asSep ⋆
           (CryptoRegionV2.byte 0x611f_f714#32 64 sigB).asSep ⋆
           (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ Eq r4)) stT.mach.data.dmem :=
             by
        fperm hMemT
      rw [LeanQbe.T.sep_iff] at hM2; rcases hM2 with ⟨m1, m2, hu, hi, hm1, _⟩
      have hEq : m1 = ((List.range 65).map sretOut).At 0x611f_f374#32 := hm1.symm
      rw [← hu]; apply cw_union_get?_some_left hi
      rw [hEq, Std.ExtHashMap.get?_eq_getElem?, get?_At _ 0x611f_f374#32 0x611f_f374#32 (by simp)]
      simp [hTag0]
    have hdLbu : boot0FetchDecode 0x6000_6c90#32 = some (4, ⟨.LBU .a0 ⟨.sp, .int64 136⟩⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hdBr : boot0FetchDecode 0x6000_6c94#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 6)⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hSpT' : stT.mach.data.regs.get .sp = 0x611f_f2ec#32 := by rw [hSpT]; decide
    have hLoad0 : Mem.loadInt stT.mach.data.dmem (stT.mach.data.regs.get .sp + 136#32) 1 = some 0 :=
      by
      rw [hSpT', show (0x611f_f2ec#32 : BitVec 32) + 136#32 = 0x611f_f374#32 by decide,
          LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
      simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, hByte0,
        List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, Option.map_some]; rfl
    obtain ⟨stLbu, hStLbu, hLLbu, hPcLbu, hDLbu, hRLbu⟩ := vc_step_lbu env0 hPcT hdLbu hLoad0
    obtain ⟨stBr, hStBr, hLBr, hPcBr, hDBr, hRBr⟩ := vc_step_br env0 hPcLbu hdBr (cond := true)
      (by decide) (Or.inl ⟨.a0, .x0, rfl,
        by rw [hRLbu, regFile_get_set_same _ (by decide), regFile_get_x0]; rfl⟩)
    have hLoadBr : ∀ addr : BitVec 32, 0x611f_f41c ≤ addr.toNat → addr.toNat + 4 < 2 ^ 32 →
        Mem.loadInt stBr.mach.data.dmem addr 4 = Mem.loadInt st10.mach.data.dmem addr 4 := by
      intro addr hLo hNw; rw [hDBr, hDLbu]; apply va_loadWord_of_bytes; intro j hj
      have hTo : (addr + BitVec.ofNat 32 j).toNat = addr.toNat + j :=
        vc_bv32_add_ofNat (Nat.lt_trans (Nat.add_lt_add_left hj _) hNw)
      exact hPresT _ (Or.inr (Or.inr (hTo ▸ Nat.le_trans (by decide)
        (Nat.le_trans hLo (Nat.le_add_right _ _)))))
    refine ⟨n10, nT, st10, stBr, hB10, hL10, hInv10,
      by have h := hM10.1; rw [h10D, h10Pc] at h; exact h,
      by have h := hM10.2.1 .sp; rw [h10Sp] at h; exact h.2,
      by have h := hM10.2.1 .ra; rw [h10Ra] at h; exact h,
      by have h := hM10.2.1 .a0; rw [h10A0] at h; exact h.2,
      by have h := hM10.2.1 .a1; rw [h10A1] at h; simpa [e] using h.2.2,
      by have h := hM10.2.1 .s0; rw [h10S0] at h; simpa [e] using h.2.2,
      by have h := hM10.2.1 .s1; rw [h10S1] at h; simpa [e] using h.2.2,
      (fun r hr => by have h := hM10.2.1 r; rw [h10Cal r hr] at h; exact h),
      hRa10, hS010, hS110, hMem10,
      boot0Steps_trans hBT (.step hStLbu (.step hStBr (.refl _))),
      by rw [hLBr, hLLbu, hLT, hL10], hDBr.symm ▸ hDLbu.symm ▸ hInvT,
      nonSramEq_trans hNs10 (hDBr ▸ hDLbu ▸ hNsT), hPcBr,
      by rw [hRBr, hRLbu, regFile_get_set_of_ne _ (by decide), hSpT'],
      by rw [hRBr, hRLbu, regFile_get_set_of_ne _ (by decide), hCalT .s0 (by simp [rvCalleeSaved])]
         have h := hM10.2.1 .s0; rw [h10S0] at h; simpa [e] using h.2.2,
      by rw [hRBr, hRLbu, regFile_get_set_of_ne _ (by decide), hCalT .s1 (by simp [rvCalleeSaved])]
         have h := hM10.2.1 .s1; rw [h10S1] at h; simpa [e] using h.2.2,
      (fun r hr => by
        have hIn : r ∈ rvCalleeSaved := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rvCalleeSaved]
        have hNe : r ≠ .a0 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [hRBr, hRLbu, regFile_get_set_of_ne _ hNe.symm, hCalT r hIn]
        have h := hM10.2.1 r; rw [h10Cal r hr] at h; exact h),
      (hLoadBr _ (by decide) (by decide)).trans hRa10,
      (hLoadBr _ (by decide) (by decide)).trans hS010,
      (hLoadBr _ (by decide) (by decide)).trans hS110,
      fun a hO => by
        rw [hDBr, hDLbu, hPresT a (cw_out_mid_sub hO (by decide) (by decide)), hMem10 a hO]⟩

private theorem cw_ph_avoids_bridge (env' : MmioEnv 32) {x : BitVec 32} {n10 nT nC : Nat}
    {st st10 stBr stE : MmioState 32} {pfx : List (MmioEvent 32)}
    (hCh : VaChReady env')
    (hB10 : Boot0StepsAvoids env' (fun p => isCryptoPcB p = true) n10 st st10)
    (hL10 : st10.mmioLog = st.mmioLog) (hInv10 : FiveCoreRealMemInv x st10.mach.data.dmem)
    (hPc10 : st10.mach.pc = pc64 0x6001_1c42#32) (hSp10 : st10.mach.data.regs.get .sp =
      0x611f_f2ec#32)
    (hRa10 : st10.mach.data.regs.get .ra = 0x6000_6c90#32)
    (hA010 : st10.mach.data.regs.get .a0 = 0x611f_f374#32)
    (hA110 : st10.mach.data.regs.get .a1 = 0x611f_f714#32)
    (hS010 : st10.mach.data.regs.get .s0 = 0x611f_f5c4#32)
    (hS110 : st10.mach.data.regs.get .s1 = 0x611f_f754#32)
    (hCal10 : ∀ r ∈ [Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
      st10.mach.data.regs.get r = st.mach.data.regs.get r)
    (hRaStk10 : Mem.loadInt st10.mach.data.dmem 0x611f_f428#32 4 =
      some ((0x6000_b66a#32 : BitVec 32).toNat : Int))
    (hS0Stk10 : Mem.loadInt st10.mach.data.dmem 0x611f_f424#32 4 =
      some ((st.mach.data.regs.get .s0).toNat : Int))
    (hS1Stk10 : Mem.loadInt st10.mach.data.dmem 0x611f_f420#32 4 =
      some ((st.mach.data.regs.get .s1).toNat : Int))
    (hMem10 : ∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
      st10.mach.data.dmem.get? a = st.mach.data.dmem.get? a)
    (hBPre : Boot0Steps env' (n10 + nT + 2) st stBr) (hLBr : stBr.mmioLog = st.mmioLog)
    (hInvBr : FiveCoreRealMemInv x stBr.mach.data.dmem)
    (hPcBr : stBr.mach.pc = pc64 0x6000_6c9a#32) (hSpBr : stBr.mach.data.regs.get .sp =
      0x611f_f2ec#32)
    (hS0Br : stBr.mach.data.regs.get .s0 = 0x611f_f5c4#32) (hS1Br : stBr.mach.data.regs.get .s1 =
      0x611f_f754#32)
    (hHdr0 : ∀ p ∈ vaSha512Hdr924,
      Mem.loadInt st.mach.data.dmem (0x611f_f754#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
        some (p.2.toNat : Int))
    (hPos0 : st.mach.data.dmem.get? (0x611f_f754#32 + 160#32) = some 28)
    (hHdrBr : ∀ p ∈ vaSha512Hdr924,
      Mem.loadInt stBr.mach.data.dmem (0x611f_f754#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
        some (p.2.toNat : Int))
    (hPosBr : stBr.mach.data.dmem.get? (0x611f_f754#32 + 160#32) = some 28)
    (hBC : Boot0StepsAvoids env' (fun p => isCryptoPcB p = true) nC stBr stE)
    (hPcE : stE.mach.pc = pc64 0x6000_b66a#32)
    (hLogE : stE.mmioLog = pfx ++ st.mmioLog)
    (hOptE : countOpt2Ifstart pfx = 1) (hDigE : countDigestReads pfx = 32)
    (hNoRev : ∀ stC : MmioState 32,
      stC.mach.pc = pc64 0x6000_b66a#32 → stC.mach.data.regs.get .sp = 0x611f_f42c#32 →
      (∀ r ∈ rvCalleeSaved, stC.mach.data.regs.get r = st.mach.data.regs.get r) →
      (∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
        stC.mach.data.dmem.get? a = st.mach.data.dmem.get? a) →
      FiveCoreRealMemInv x stC.mach.data.dmem →
      stC.mmioLog = st.mmioLog →
      ∀ m ≥ 1, ∀ s2, Boot0Steps env' m stC s2 → s2.mach.pc = pc64 0x6000_b66a#32 →
        ¬(∃ pfx, s2.mmioLog = pfx ++ st.mmioLog ∧
          (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32)))) :
    Boot0StepsAvoids env' (fun p => isCryptoPcB p = true) (n10 + nT + 2 + nC) st stE := by
  let spBase : BitVec 32 := 0x611f_f04c#32
  have hBAll : Boot0Steps env' (n10 + nT + 2 + nC) st stE := boot0Steps_trans hBPre hBC.1
  obtain ⟨nAvT, stAvT, hBAvT, hLAvT, hInvAvT, _, hPcAvT, hSpAvT, hCalAvT, hOutAvT⟩ :=
    av_try_from_sound env' st10 spBase 0x6000_6c90#32 (some (0x611f_f374#32, 65)) hInv10
      hPc10 (by rw [hSp10]; decide) (by decide) (by decide) ⟨by decide, by decide⟩ hRa10 (by decide)
      (by simp only [avTryFromSummary]
          exact ⟨⟨by rw [hA010]; decide, by rw [hA010]; exact ⟨by decide, by decide⟩,
                  by rw [hA010]; exact Or.inr (by decide)⟩,
                 ⟨by rw [hA110]; decide, by rw [hA110]; exact Or.inl ⟨by decide, by decide⟩⟩,
                 trivial, by rw [hA010]; rfl⟩)
  have hSpAvT' : stAvT.mach.data.regs.get .sp = 0x611f_f2ec#32 := by rw [hSpAvT]; decide
  have hOutAvT' : ∀ a : BitVec 32,
    (a.toNat < 0x611f_f04c ∨ (0x611f_f2ec ≤ a.toNat ∧ a.toNat < 0x611f_f374) ∨
      0x611f_f3b5 ≤ a.toNat) → stAvT.mach.data.dmem.get? a = st10.mach.data.dmem.get? a :=
    fun a hO => hOutAvT a
      (cw_out_mid hO (by decide) (Or.inl (by decide)) (by decide))
      (cw_out_mid hO (by decide) (Or.inr (by decide)) (by decide))
  obtain ⟨bAv, hBAvGet⟩ := hInvAvT.2.1 0x611f_f374#32 (by decide) (by decide)
  have hdLbu : boot0FetchDecode 0x6000_6c90#32 = some (4, ⟨.LBU .a0 ⟨.sp, .int64 136⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hdBr : boot0FetchDecode 0x6000_6c94#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 6)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hLoadAv : Mem.loadInt stAvT.mach.data.dmem (stAvT.mach.data.regs.get .sp + 136#32) 1 =
      some (bAv.toNat : Int) := by
    rw [hSpAvT', show (0x611f_f2ec#32 : BitVec 32) + 136#32 = 0x611f_f374#32 by decide,
        LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
    simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, hBAvGet,
      List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, Option.map_some, Int.ofBytes, List.foldr_cons, List.foldr_nil,
      Int.zero_mul, Int.zero_add]
  obtain ⟨stAvL, hStAvL, hLAvL, hPcAvL, hDAvL, hRAvL⟩ := vc_step_lbu env' hPcAvT hdLbu hLoadAv
  let cAv := (stAvL.mach.data.regs.get .a0 == stAvL.mach.data.regs.get .x0)
  obtain ⟨stAvB, hStAvB, hLAvB, hPcAvB, hDAvB, hRAvB⟩ := vc_step_br env' hPcAvL hdBr (cond := cAv)
    (by cases cAv <;> decide) (Or.inl ⟨.a0, .x0, rfl, rfl⟩)
  cases hcAv : cAv with
  | false =>
    let e : AvEnv :=
      { spBase := spBase, stkBytes := 992, ra := 0x6000_b66a#32, rf0 := st.mach.data.regs
      , argBase := fun t => if t == 0 then 0x611f_f5c4#32 else if t == 1 then 0x611f_f754#32
          else if t == 2 then 0x611f_f714#32 else 0#32
      , argSize := cwPhPre10Cfg.argSize, argWritable := cwPhPre10Cfg.argWritable
      , argAlign4 := cwPhPre10Cfg.argAlign4 }
    have hE : AvEnvValid e := by
      refine ⟨by change (0x611f_f04c#32 : BitVec 32).toNat % 4 = 0; decide,
        by change 992 % 4 = 0; decide, by change 992 ≤ 16384; decide,
        ⟨by change SRAM_BASE.toNat ≤ 0x611f_f04c; decide,
         by change 0x611f_f04c + 992 ≤ SRAM_TOP.toNat; decide⟩,
        by change (0x6000_b66a#32 : BitVec 32).toNat % 2 = 0; decide, fun tag hTag hPos => ?_⟩
      match tag, hTag with
      | 0, _ | 1, _ | 2, _ =>
          dsimp only [e, cwPhPre10Cfg]; exact ⟨fun _ => by decide, Or.inl ⟨by decide, by decide⟩⟩
      | 3, _ => simp [e, cwPhPre10Cfg] at hPos
    let sRejInit : AvState :=
      ⟨0x6000_6c96#32, false,
        (((avRegsInit 672 .unk .unk .unk).set .ra .unk).set .s0 .unk).set .s1 .unk,
       (((Tree4.leaf AvVal.unk).set 6 247 .symRa).set 6 246 (.symCal .s0)).set 6 245 (.symCal .s1)⟩
    have hRejDec : (avRun cwPhPre10Cfg [] isCryptoPcB 7 sRejInit).map (fun sr =>
      sr.done && (sr.regs.get .sp == .spOff 992) &&
      (rvCalleeSaved.all fun r => sr.regs.get r == .symCal r)) = some true := by decide +kernel
    cases hRej : avRun cwPhPre10Cfg [] isCryptoPcB 7 sRejInit with
    | none => rw [hRej] at hRejDec; cases hRejDec
    | some sr =>
      rw [hRej] at hRejDec; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
        beq_iff_eq, List.all_eq_true] at hRejDec
      have hLoadAvB : ∀ addr : BitVec 32, 0x611f_f41c ≤ addr.toNat → addr.toNat + 4 < 2 ^ 32 →
          Mem.loadInt stAvB.mach.data.dmem addr 4 = Mem.loadInt st10.mach.data.dmem addr 4 := by
        intro addr hLo hNw; rw [hDAvB, hDAvL]; apply va_loadWord_of_bytes; intro j hj
        have hTo : (addr + BitVec.ofNat 32 j).toNat = addr.toNat + j :=
          vc_bv32_add_ofNat (Nat.lt_trans (Nat.add_lt_add_left hj _) hNw)
        exact hOutAvT' _ (Or.inr (Or.inr (hTo ▸ Nat.le_trans (by decide)
          (Nat.le_trans hLo (Nat.le_add_right _ _)))))
      have hMRej : AvStateMatches e sRejInit stAvB := by
        have hG : ∀ r : Reg, sRejInit.regs.get r = match r with
          | .x0 => .lit 0#32 | .x2 => .spOff 672
          | .x18 => .symCal .s2 | .x19 => .symCal .s3 | .x20 => .symCal .s4 | .x21 => .symCal .s5
          | .x22 => .symCal .s6 | .x23 => .symCal .s7 | .x24 => .symCal .s8 | .x25 => .symCal .s9
          | .x26 => .symCal .s10 | .x27 => .symCal .s11 | _ => .unk := by intro r; cases r <;> rfl
        refine ⟨by rw [hcAv] at hPcAvB; exact hPcAvB, fun r => ?_, fun idx hIdx hNe => ?_⟩
        · rw [hG r]; cases r with
          | x0 => exact regFile_get_x0 _
          | x2 => exact ⟨by change 672 ≤ 992; decide,
              by change stAvB.mach.data.regs.get .sp = spBase + 672#32
                 rw [hRAvB, hRAvL, regFile_get_set_of_ne _ (by decide), hSpAvT']; decide⟩
          | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 =>
            rw [hRAvB, hRAvL, regFile_get_set_of_ne _ (by decide),
              hCalAvT _ (by simp [rvCalleeSaved])]
            exact hCal10 _ (by simp)
          | _ => trivial
        · dsimp only [e] at hIdx
          by_cases hIn : 245 ≤ idx ∧ idx ≤ 247
          · have hDec : idx = 247 ∨ idx = 246 ∨ idx = 245 := cw_enum3 hIn.1 hIn.2
            rcases hDec with rfl | rfl | rfl
            · have hS : sRejInit.stk.get 6 247 = .symRa := by decide
              rw [hS]; exact ⟨0x6000_b66a#32,
                (hLoadAvB 0x611f_f428#32 (by decide) (by decide)).trans hRaStk10, rfl⟩
            · have hS : sRejInit.stk.get 6 246 = .symCal .s0 := by decide
              rw [hS]; exact ⟨st.mach.data.regs.get .s0,
                (hLoadAvB 0x611f_f424#32 (by decide) (by decide)).trans hS0Stk10, rfl⟩
            · have hS : sRejInit.stk.get 6 245 = .symCal .s1 := by decide
              rw [hS]; exact ⟨st.mach.data.regs.get .s1,
                (hLoadAvB 0x611f_f420#32 (by decide) (by decide)).trans hS1Stk10, rfl⟩
          · have hIdxLt : idx < 4 ^ 6 :=
              Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left idx (by decide : 0 < 4))
                (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4))
                  (Nat.le_trans hIdx (by decide)))
            have hOutS : sRejInit.stk.get 6 idx = .unk := by
              dsimp only [sRejInit]
              rw [Tree4.get_set_ne 6 _ 245 idx _ (by decide) hIdxLt
                    (cw_ne_of_not_in hIn (by decide) (by decide)),
                  Tree4.get_set_ne 6 _ 246 idx _ (by decide) hIdxLt
                    (cw_ne_of_not_in hIn (by decide) (by decide)),
                  Tree4.get_set_ne 6 _ 247 idx _ (by decide) hIdxLt
                    (cw_ne_of_not_in hIn (by decide) (by decide))]
              exact vc_tree4_get_leaf AvVal.unk 6 idx
            exact absurd hOutS hNe
      obtain ⟨nR, stR, hBR, hLR, hInvR, _, hPresR, hMR⟩ :=
        avRun_sound env' hE (fun _ h => by cases h) 7 (hDAvB.symm ▸ hDAvL.symm ▸ hInvAvT) hMRej hRej
      have hBToR := vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr hB10 hBAvT)
        (vc_boot0_step_avoids hPcAvT (by decide) hStAvL))
        (vc_boot0_step_avoids hPcAvL (by decide) hStAvB)) hBR
      have hLe : n10 + nAvT + 1 + 1 + nR ≤ n10 + nT + 2 + nC :=
        Classical.byContradiction fun hGt => by
        have hAvK := hBToR.2 (n10 + nT + 2 + nC) (Nat.lt_of_not_ge hGt) stE hBAll
        have hPc32 : pc32 stE = 0x6000_b66a#32 := by unfold pc32; rw [hPcE]; exact cw_pc64_to32 _
        rw [hPc32] at hAvK; revert hAvK; decide
      have hLToR : stR.mmioLog = st.mmioLog := by rw [hLR, hLAvB, hLAvL, hLAvT, hL10]
      exfalso
      by_cases hEq : n10 + nAvT + 1 + 1 + nR = n10 + nT + 2 + nC
      · have hS := MmioByteSteps.deterministic (hEq ▸ hBToR.1) hBAll
        rw [hS, hLogE] at hLToR
        have hLen := congrArg List.length hLToR; rw [List.length_append] at hLen
        have hPos : 0 < pfx.length := by
          cases pfx with | nil => simp [countDigestReads] at hDigE | cons _ _ => simp
        exact Nat.ne_of_gt (Nat.lt_add_of_pos_left hPos) hLen
      · exact hNoRev stR (by have h := hMR.1; rw [hRejDec.1.1] at h; exact h)
          (by have h := hMR.2.1 .sp; rw [hRejDec.1.2] at h; exact h.2)
          (fun r hr => by have h := hMR.2.1 r; rw [hRejDec.2 r hr] at h; exact h)
          (fun a hO => by
            rw [hPresR a (cw_out_sub hO
                  (by change 0x611f_c000 ≤ 0x611f_f04c; decide)
                  (by change 0x611f_f04c + 992 ≤ 0x611f_f42c; decide))
                  (fun _ _ hw => by cases hw),
                hDAvB, hDAvL, hOutAvT' a (cw_out_mid_sub hO (by decide) (by decide)), hMem10 a hO])
          hInvR hLToR (n10 + nT + 2 + nC - (n10 + nAvT + 1 + 1 + nR))
          (Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hLe hEq)) stE
          (boot0Steps_suffix_of_le hBToR.1 hBAll hLe) hPcE ⟨pfx, hLogE, Or.inr ⟨hOptE, hDigE⟩⟩
  | true =>
    have hHdrAvB : ∀ p ∈ vaSha512Hdr924,
        Mem.loadInt stAvB.mach.data.dmem (0x611f_f754#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
          some (p.2.toNat : Int) := fun p hp => by
      rw [← hHdr0 p hp, hDAvB, hDAvL]; apply va_loadWord_of_bytes; intro j hj
      have hP : p.1 < 7 := by
        simp only [vaSha512Hdr924, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hB0 : (0x611f_f754#32 : BitVec 32).toNat = 0x611f_f754 := by decide
      have hP4 : 4 * p.1 + j < 28 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
          (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_sub_one_of_lt hP)) 4)
      have hTo : (0x611f_f754#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j).toNat =
          0x611f_f754 + 4 * p.1 + j :=
        cw_bv32_add2 hB0 (by
          rw [Nat.add_assoc]
          exact Nat.lt_trans (Nat.add_lt_add_left hP4 _) (by decide))
      rw [hOutAvT' _ (Or.inr (Or.inr (hTo ▸ Nat.le_trans (by decide)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))),
          hMem10 _ (Or.inr (hTo ▸ Nat.le_trans (by decide)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))]
    have hPosAvB : stAvB.mach.data.dmem.get? (0x611f_f754#32 + 160#32) = some 28 := by
      rw [hDAvB, hDAvL, hOutAvT' _ (Or.inr (Or.inr (by decide))), hMem10 _ (Or.inr (by decide)),
        hPos0]
    have hSpAvB : stAvB.mach.data.regs.get .sp = 0x611f_f2ec#32 := by
      rw [hRAvB, hRAvL, regFile_get_set_of_ne _ (by decide), hSpAvT']
    have hS0AvB : stAvB.mach.data.regs.get .s0 = 0x611f_f5c4#32 := by
      rw [hRAvB, hRAvL, regFile_get_set_of_ne _ (by decide), hCalAvT .s0 (by simp [rvCalleeSaved]),
        hS010]
    have hS1AvB : stAvB.mach.data.regs.get .s1 = 0x611f_f754#32 := by
      rw [hRAvB, hRAvL, regFile_get_set_of_ne _ (by decide), hCalAvT .s1 (by simp [rvCalleeSaved]),
        hS110]
    have hNoRevAv := cw_c9a_hits_mmio_no_revisit env' stAvB hCh
      (hDAvB.symm ▸ hDAvL.symm ▸ hInvAvT) (by rw [hcAv] at hPcAvB; exact hPcAvB)
      hSpAvB hS0AvB hS1AvB hHdrAvB hPosAvB
    have hNoRevSem := cw_c9a_hits_mmio_no_revisit env' stBr hCh hInvBr hPcBr hSpBr hS0Br hS1Br
      hHdrBr hPosBr
    have hBAvToB := vc_b_tr (vc_b_tr (vc_b_tr hB10 hBAvT)
      (vc_boot0_step_avoids hPcAvT (by decide) hStAvL))
      (vc_boot0_step_avoids hPcAvL (by decide) hStAvB)
    have hLAvToB : stAvB.mmioLog = st.mmioLog := by rw [hLAvB, hLAvL, hLAvT, hL10]
    have hEqNT : n10 + nAvT + 1 + 1 = n10 + nT + 2 := Classical.byContradiction fun hNe => by
      by_cases hLt : n10 + nAvT + 1 + 1 < n10 + nT + 2
      · exact hNoRevAv (n10 + nT + 2 - (n10 + nAvT + 1 + 1)) (Nat.sub_pos_of_lt hLt) stBr
          (boot0Steps_suffix_of_le hBAvToB.1 hBPre (Nat.le_of_lt hLt)) hPcBr
          (hLBr.trans hLAvToB.symm)
      · have hGt : n10 + nT + 2 < n10 + nAvT + 1 + 1 :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt hLt) (Ne.symm hNe)
        exact hNoRevSem (n10 + nAvT + 1 + 1 - (n10 + nT + 2)) (Nat.sub_pos_of_lt hGt) stAvB
          (boot0Steps_suffix_of_le hBPre hBAvToB.1 (Nat.le_of_lt hGt))
          (by rw [hcAv] at hPcAvB; exact hPcAvB) (hLAvToB.trans hLBr.symm)
    have hSBrEq : stAvB = stBr := MmioByteSteps.deterministic (hEqNT ▸ hBAvToB.1) hBPre
    have hBPreAv : Boot0StepsAvoids env' (fun p => isCryptoPcB p = true) (n10 + nT + 2) st stBr :=
      by
      rw [← hSBrEq, ← hEqNT]; exact hBAvToB
    exact vc_b_tr hBPreAv hBC

private theorem cw_hasherBytesWithPad_eq (m pad1 pad2 : List UInt8) :
    CombohashDriver.sha512HasherStateBytesWithPad m pad1 pad2 =
      sha512HasherStateBytesWithPad m pad1 pad2 := rfl

private theorem cw_hasherWithPad_getD_live {msg pad1 pad2 : List UInt8}
    (hp1 : pad1.length = 4) (hp2 : pad2.length = 7) {i : Nat}
    (_hi : i < 168) (hLive : i < 28 ∨ (32 ≤ i ∧ i ≤ 160)) :
    (sha512HasherStateBytesWithPad msg pad1 pad2).getD i 0 =
      (sha512HasherStateBytes msg).getD i 0 := by
  have hAux : ∀ (pfx mid p1 p2 q1 q2 : List UInt8),
      pfx.length = 28 → mid.length = 129 → p1.length = 4 → q1.length = 4 →
      p2.length = 7 → q2.length = 7 →
      (((pfx ++ p1) ++ mid) ++ p2).getD i 0 = (((pfx ++ q1) ++ mid) ++ q2).getD i 0 := by
    intro pfx mid p1 p2 q1 q2 hP hM hp1' hq1' _ _
    simp only [List.getD_eq_getElem?_getD]
    have hP1 : (pfx ++ p1).length = 32 := by simp [hP, hp1']
    have hQ1 : (pfx ++ q1).length = 32 := by simp [hP, hq1']
    have hL1 : ((pfx ++ p1) ++ mid).length = 161 := by simp [hP, hp1', hM]
    have hL2 : ((pfx ++ q1) ++ mid).length = 161 := by simp [hP, hq1', hM]
    have hLt161 : i < 161 := by
      rcases hLive with h | ⟨_, h⟩
      · exact Nat.lt_trans h (by decide)
      · exact Nat.lt_of_le_of_lt h (by decide)
    have hA1 : (((pfx ++ p1) ++ mid) ++ p2)[i]? = ((pfx ++ p1) ++ mid)[i]? :=
      List.getElem?_append_left (hL1.symm ▸ hLt161)
    have hA2 : (((pfx ++ q1) ++ mid) ++ q2)[i]? = ((pfx ++ q1) ++ mid)[i]? :=
      List.getElem?_append_left (hL2.symm ▸ hLt161)
    rw [hA1, hA2]
    rcases hLive with hLt28 | ⟨hGe32, _⟩
    · have hB1 : ((pfx ++ p1) ++ mid)[i]? = (pfx ++ p1)[i]? :=
        List.getElem?_append_left (hP1.symm ▸ Nat.lt_trans hLt28 (by decide))
      have hB2 : ((pfx ++ q1) ++ mid)[i]? = (pfx ++ q1)[i]? :=
        List.getElem?_append_left (hQ1.symm ▸ Nat.lt_trans hLt28 (by decide))
      have hC1 : (pfx ++ p1)[i]? = pfx[i]? := List.getElem?_append_left (hP.symm ▸ hLt28)
      have hC2 : (pfx ++ q1)[i]? = pfx[i]? := List.getElem?_append_left (hP.symm ▸ hLt28)
      rw [hB1, hB2, hC1, hC2]
    · have hB1 : ((pfx ++ p1) ++ mid)[i]? = mid[i - 32]? := by
        rw [List.getElem?_append_right (hP1.symm ▸ hGe32), hP1]
      have hB2 : ((pfx ++ q1) ++ mid)[i]? = mid[i - 32]? := by
        rw [List.getElem?_append_right (hQ1.symm ▸ hGe32), hQ1]
      rw [hB1, hB2]
  unfold sha512HasherStateBytesWithPad sha512HasherStateBytes
  dsimp only
  let pfx : List UInt8 :=
    ([UInt8.ofBitVec ((HW_SEG_LKEY_MEM + 0x600#32).setWidth 8),
      UInt8.ofBitVec (((HW_SEG_LKEY_MEM + 0x600#32) >>> 8).setWidth 8),
      UInt8.ofBitVec (((HW_SEG_LKEY_MEM + 0x600#32) >>> 16).setWidth 8),
      UInt8.ofBitVec (((HW_SEG_LKEY_MEM + 0x600#32) >>> 24).setWidth 8)] ++
     [UInt8.ofBitVec ((16#32 : BitVec 32).setWidth 8),
      UInt8.ofBitVec (((16#32 : BitVec 32) >>> 8).setWidth 8),
      UInt8.ofBitVec (((16#32 : BitVec 32) >>> 16).setWidth 8),
      UInt8.ofBitVec (((16#32 : BitVec 32) >>> 24).setWidth 8)] ++
     ((List.range 16).map fun k => UInt8.ofNat (((msg.length / 128) >>> (8 * k)) % 256)) ++
     [UInt8.ofBitVec (HW_COMBOHASH_BASE.setWidth 8),
      UInt8.ofBitVec ((HW_COMBOHASH_BASE >>> 8).setWidth 8),
      UInt8.ofBitVec ((HW_COMBOHASH_BASE >>> 16).setWidth 8),
      UInt8.ofBitVec ((HW_COMBOHASH_BASE >>> 24).setWidth 8)])
  let mid : List UInt8 :=
    msg.drop (128 * (msg.length / 128)) ++ List.replicate (128 - msg.length % 128) 0 ++
      [UInt8.ofNat (msg.length % 128)]
  have hA1 : pfx ++ pad1 ++ msg.drop (128 * (msg.length / 128)) ++
      List.replicate (128 - msg.length % 128) 0 ++ [UInt8.ofNat (msg.length % 128)] ++ pad2 =
      ((pfx ++ pad1) ++ mid) ++ pad2 := by
    simp only [mid, List.append_assoc]
  have hA2 : pfx ++ List.replicate 4 0 ++ msg.drop (128 * (msg.length / 128)) ++
      List.replicate (128 - msg.length % 128) 0 ++ [UInt8.ofNat (msg.length % 128)] ++
      List.replicate 7 0 =
      ((pfx ++ List.replicate 4 0) ++ mid) ++ List.replicate 7 0 := by
    simp only [mid, List.append_assoc]
  change (pfx ++ pad1 ++ msg.drop (128 * (msg.length / 128)) ++
      List.replicate (128 - msg.length % 128) 0 ++ [UInt8.ofNat (msg.length % 128)] ++
        pad2).getD i 0 =
    (pfx ++ List.replicate 4 0 ++ msg.drop (128 * (msg.length / 128)) ++
      List.replicate (128 - msg.length % 128) 0 ++ [UInt8.ofNat (msg.length % 128)] ++
      List.replicate 7 0).getD i 0
  rw [hA1, hA2]
  exact hAux pfx mid pad1 pad2 (List.replicate 4 0) (List.replicate 7 0)
    (by simp [pfx])
    (by simp only [mid, List.length_append, List.length_drop, List.length_replicate,
          List.length_cons, List.length_nil]
        have hSub : msg.length - 128 * (msg.length / 128) = msg.length % 128 :=
          Nat.sub_eq_of_eq_add (Nat.add_comm _ _ ▸ (Nat.div_add_mod msg.length 128).symm)
        rw [hSub, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ (by decide)))])
    hp1 (by decide) hp2 (by decide)

private theorem cw_ph_sem_decision (env' : MmioEnv 32) {x : BitVec 32} (k : Fin 4)
    (payload pad1 pad2 : List UInt8) (hp1 : pad1.length = 4) (hp2 : pad2.length = 7)
    (hPaySha : sha512 payload = vexStage1PhDigest) {nE : Nat}
    {st stE : MmioState 32} (hNd' : EnvNonDigestEq env' fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_VERIFY_PREHASHED)
    (hSp : st.mach.data.regs.get .sp = 0x611f_f42c#32)
    (hRa : st.mach.data.regs.get .ra = 0x6000_b66a#32)
    (hA0 : st.mach.data.regs.get .a0 = 0x611f_f5c4#32)
    (hA1 : st.mach.data.regs.get .a1 = 0x611f_f754#32)
    (hA2 : st.mach.data.regs.get .a2 = 0x611f_f714#32)
    (hVk : MemHasVerifyingKey st.mach.data.dmem 0x611f_f5c4#32 (bao1xBoot0Pubkeys k).pk)
    (hHasher : ∀ (i : Nat) (hi : i < (sha512HasherStateBytesWithPad payload pad1 pad2).length),
      st.mach.data.dmem.get? (0x611f_f754#32 + BitVec.ofNat 32 i) =
        some ((sha512HasherStateBytesWithPad payload pad1 pad2)[i]))
    (hSig : ∀ i < 64, st.mach.data.dmem.get? (0x611f_f714#32 + BitVec.ofNat 32 i) =
      some ((vexRBytes ++ vexSBytes).getD i 0))
    (hAvAll : Boot0StepsAvoids env' (fun p => isCryptoPcB p = true) nE st stE)
    (hPhCon : PrehashedMmioConsistent st stE payload
      (ed25519phDom2 1 [] ++ vexRBytes ++ bv256ToLEBytes (bao1xBoot0Pubkeys k).pk ++
        sha512 payload))
    (hNoRevE : ∀ m ≥ 1, ∀ s2, Boot0Steps env' m stE s2 → s2.mach.pc = pc64 0x6000_b66a#32 →
      ¬(∃ pfx, s2.mmioLog = pfx ++ st.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32)))) :
    stE.mach.data.regs.get .a0 = if k.val = 3 then 0#32 else 1#32 := by
  let calWords : Nat := 1900
  let spCal : BitVec 32 := 0x611f_f42c#32 - BitVec.ofNat 32 (4 * (calWords + 80))
  let sigB : Nat → UInt8 := fun i => (vexRBytes ++ vexSBytes).getD i 0
  have hSpCalSram : InSramSpan spCal (4 * (calWords + 80)) := ⟨by decide, by decide⟩
  obtain ⟨stTotW, r1, hS1, hOut1, _⟩ :=
    cw_mem_carve_sram_words st.mach.data.dmem st.mach.data.dmem spCal (calWords + 80)
      hInv.2.1 hSpCalSram (fun _ _ => rfl)
  have hVkR1 : MemHasVerifyingKey r1 0x611f_f5c4#32 (bao1xBoot0Pubkeys k).pk :=
    cw_memHasVerifyingKey_of_agree (fun i hi =>
      hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi)) hVk
  obtain ⟨A, P, axW, ayW, azW, atW, r2, hDecA, hPV, hPEqA, hBX, hBY, hBZ, hBT,
      hAX, hAY, hAZ, hAT, hSVk, hOut2, _⟩ := cw_verifyingKey_carve (by decide) hVkR1
  let hasherBs := CombohashDriver.sha512HasherStateBytesWithPad payload pad1 pad2
  have hHLen : hasherBs.length = 168 :=
    CombohashDriver.sha512HasherStateBytesWithPad_length payload pad1 pad2 hp1 hp2
  let hasherW : Nat → BitVec 32 := fun j => CombohashDriver.bytesU32LEAt hasherBs (4 * j)
  obtain ⟨r3, hSH, hOut3, _⟩ :=
    cw_mem_carve_at r2 0x611f_f754#32 hasherBs (hHLen.symm ▸ by decide) (fun i hi => by
    have hi' : i < 168 := hHLen ▸ hi
    rw [hOut2 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi'),
        hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi')]
    have hEqH : hasherBs = sha512HasherStateBytesWithPad payload pad1 pad2 :=
      cw_hasherBytesWithPad_eq payload pad1 pad2
    simpa [hEqH] using hHasher i (hEqH ▸ hi))
  rw [← wordRegionV2_bytesU32LEAt 0x611f_f754#32 42 hasherBs hHLen] at hSH
  obtain ⟨r4, hSSig, hOut4, _⟩ :=
    cw_mem_carve_byte r3 0x611f_f714#32 64 sigB (by decide) (fun i hi => by
    rw [hOut3 _ (hHLen.symm ▸ disjointSpan_sub_ge (a1 := 0x611f_f754#32) (n1 := 168)
                  (a2 := 0x611f_f714#32) (n2 := 64) (by decide) (by decide)
                  (Or.inr (by decide)) hi),
        hOut2 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi),
        hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inl (by decide)) hi)]
    exact hSig i hi)
  obtain ⟨r5, hSRoL, _, _⟩ := cw_mem_carve_rodata st.mach.data.dmem r4 RODATA_BASEPOINT_L_OFF 36
    hInv.1 (by decide) (fun i hi => by
      rw [hOut4 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut3 _ (hHLen.symm ▸ disjointSpan_sub_ge (a1 := 0x611f_f754#32) (n1 := 168)
                    (a2 := BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF) (n2 := 36)
                    (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut2 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi),
          hOut1 _ (disjointSpan_sub_ge (by decide) (by decide) (Or.inr (by decide)) hi)])
  let pkB : Nat → UInt8 := fun i =>
    UInt8.ofBitVec ((bao1xBoot0Pubkeys k).pk.extractLsb' (8 * i) 8)
  have hChRest :=
    cw_carve_sep_chain2 (cw_carve_sep_chain2 (cw_carve_sep_chain2 hSVk hSH) hSSig) hSRoL
  have hLayF : LayoutPreservingFrame spCal (calWords + 80)
      (VerifyingKeyRegion 0x611f_f5c4#32 pkB axW ayW azW atW ⋆
       (CryptoRegionV2.word 0x611f_f754#32 42 hasherW).asSep ⋆
       (CryptoRegionV2.byte 0x611f_f714#32 64 sigB).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ Eq r5) :=
    cw_layoutPreservingFrame hInv.1 hSpCalSram fun m hm a ha => by
      have hEqM : m = r1 :=
        cw_sep_det_pair (cw_sep_det_pair (cw_sep_det_pair (cw_sep_det_pair
          (cw_sep_det_vk _ _ _ _ _ _) (cw_sep_det_region _))
          (cw_sep_det_region _)) (cw_sep_det_region _)) (cw_sep_det_eq _) m r1 hm hChRest
      rw [hEqM]; exact hOut1 a ha
  have hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords stTotW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 80
        (fun i => stTotW (calWords + i))).asSep ⋆
      VerifyingKeyRegion 0x611f_f5c4#32 pkB axW ayW azW atW ⋆
      (CryptoRegionV2.word 0x611f_f754#32 42 hasherW).asSep ⋆
      (CryptoRegionV2.byte 0x611f_f714#32 64 sigB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ Eq r5 := by
    have hAll := cw_carve_sep_chain2 (cw_carve_sep_chain2 (cw_carve_sep_chain2
      (cw_carve_sep_chain2 hS1 hSVk) hSH) hSSig) hSRoL
    rw [wordRegionV2_split_at spCal calWords 80 stTotW (by decide)] at hAll; exact hAll
  let ow := fiveCoreEnv_outerContracts hNd'
  obtain ⟨kSem, stSem, _, _, hBSem, hMmioSem, hPcSem, _, _, _, _, hA0Bin, _, hCompl⟩ :=
    bao1xBoot0_verify_prehashed_correct env' ow calWords
      ⟨by decide, by rw [fiveCoreEnv_outerContracts_stackWords]; decide⟩
      st (Eq r5) spCal 0x611f_f5c4#32 0x611f_f754#32 0x611f_f714#32 0x6000_b66a#32
      stTotW (fun i => stTotW (calWords + i)) axW ayW azW atW hasherW pkB sigB
      payload P ⟨pad1, pad2, hp1, hp2, fun _ _ => rfl⟩ hPc (by rw [hSp]; decide) hA0 hA1 hA2 hRa
      (by decide) (by decide) hSpCalSram (by decide) (by decide) (Or.inr (by decide))
      (by decide) (by decide) (by decide) (by decide) hBX hBY hBZ hBT hAX hAY hAZ hAT hLayF hMem
  have hLe : nE ≤ kSem := Classical.byContradiction fun hGt => by
    have hAvK := hAvAll.2 kSem (Nat.lt_of_not_ge hGt) stSem hBSem
    have hPc32 : pc32 stSem = 0x6000_b66a#32 := by unfold pc32; rw [hPcSem]; exact cw_pc64_to32 _
    rw [hPc32] at hAvK; revert hAvK; decide
  have hEqN : nE = kSem := Classical.byContradiction fun hNe => by
    exact hNoRevE (kSem - nE) (Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hLe hNe)) stSem
      (boot0Steps_suffix_of_le hAvAll.1 hBSem hLe) hPcSem hMmioSem
  have hEqS : stE = stSem := MmioByteSteps.deterministic (hEqN ▸ hAvAll.1) hBSem
  rw [hEqS]
  have hPkL : (List.range 32).map pkB = bv256ToLEBytes (bao1xBoot0Pubkeys k).pk :=
    cw_bv256ToLEBytes_eq_map _
  have hRL : (List.range 32).map sigB = vexRBytes :=
    cw_map_range32_append_left cw_vexRBytes_length
  have hSL : (List.range 32).map (fun i => sigB (32 + i)) = vexSBytes :=
    cw_map_range32_append_right cw_vexRBytes_length cw_vexSBytes_length
  have hCon' : PrehashedMmioConsistent st stSem payload
      (ed25519phDom2 1 [] ++ (List.range 32).map sigB ++ (List.range 32).map pkB ++
        sha512 payload) := by
    rw [← hEqS, hRL, hPkL]; exact hPhCon
  obtain ⟨rCalcB, hSpec, hIff⟩ := hCompl hCon' (hSL ▸ vexSBytes_lt_edL)
  rw [hPkL, hRL, hSL, hPaySha] at hSpec
  have hSpecA : VerifyRawRCalcSpec true (bv256ToLEBytes (bao1xBoot0Pubkeys k).pk)
      vexRBytes vexSBytes vexStage1PhDigest A ((List.range 32).map rCalcB) :=
    cw_verifyRawRCalcSpec_of_equiv hPV (edPointDecode_valid hDecA).1 hPEqA hSpec
  rcases fin4_cases_mk k with rfl | rfl | rfl | rfl
  · have hNe : (List.range 32).map rCalcB ≠ (List.range 32).map sigB :=
      hRL.symm ▸ vexStage1_slot0_reject hDecA hSpecA
    rcases hA0Bin with h0 | h1
    · exact absurd (hIff.mp h0) hNe
    · exact h1
  · have hNe : (List.range 32).map rCalcB ≠ (List.range 32).map sigB :=
      hRL.symm ▸ vexStage1_slot1_reject hDecA hSpecA
    rcases hA0Bin with h0 | h1
    · exact absurd (hIff.mp h0) hNe
    · exact h1
  · have hNe : (List.range 32).map rCalcB ≠ (List.range 32).map sigB :=
      hRL.symm ▸ vexStage1_slot2_reject hDecA hSpecA
    rcases hA0Bin with h0 | h1
    · exact absurd (hIff.mp h0) hNe
    · exact h1
  · exact hIff.mpr ((vexStage1_slot3_accept hDecA hSpecA).trans hRL.symm)

/-- **Certified `VERIFY_PH` Wrapper (`0x6000_6c72 → 0x6000_b66a`, `validate_image` slots `0..3`):**
Composes `cw_ph_pre_tryFrom`, `fiveCore_verify_ph_from_c9a_avoid`, `cw_ph_avoids_bridge`, and
`cw_ph_sem_decision` over arbitrary Rust-ABI `Sha512` struct padding `(pad1, pad2)`, returning a
causally patched `env'` with `PrehashedMmioConsistent`, `countOpt2 = 1`, `countDigest = 32`,
`Boot0NoBioMmio`, `rvCalleeSaved`, memory preservation outside `[0x611f_c000, 0x611f_f42c)`, AND
`Boot0StepsAvoids` + exact `a0` under `hNoRev`! -/
public theorem fiveCore_verify_ph_exec (env0 : MmioEnv 32) {x : BitVec 32} (k : Fin 4)
    (pad1 pad2 : List UInt8) (hp1 : pad1.length = 4) (hp2 : pad2.length = 7)
    (st : MmioState 32) (hNd0 : EnvNonDigestEq env0 fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_VERIFY_PREHASHED)
    (hSp : st.mach.data.regs.get .sp = 0x611f_f42c#32)
    (hRa : st.mach.data.regs.get .ra = 0x6000_b66a#32)
    (hA0 : st.mach.data.regs.get .a0 = 0x611f_f5c4#32)
    (hA1 : st.mach.data.regs.get .a1 = 0x611f_f754#32)
    (hA2 : st.mach.data.regs.get .a2 = 0x611f_f714#32)
    (hVk : MemHasVerifyingKey st.mach.data.dmem 0x611f_f5c4#32 (bao1xBoot0Pubkeys k).pk)
    (hHasher : ∀ (i : Nat)
      (hi : i < (sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes pad1 pad2).length),
      st.mach.data.dmem.get? (0x611f_f754#32 + BitVec.ofNat 32 i) =
        some ((sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes pad1 pad2)[i]))
    (hSig : ∀ i < 64, st.mach.data.dmem.get? (0x611f_f714#32 + BitVec.ofNat 32 i) =
      some ((vexRBytes ++ vexSBytes).getD i 0)) :
    ∃ (env' : MmioEnv 32) (n : Nat) (st' : MmioState 32),
      (∀ t < st.tick, ∀ addr w, env'.mmioRead t addr w = env0.mmioRead t addr w) ∧
      EnvNonDigestEq env' env0 ∧
      Boot0StepsAvoids env' (fun p => isCryptoPcB p = true) n st st' ∧
      Boot0NoBioMmio st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 0x6000_b66a#32 ∧ st'.mach.data.regs.get .sp = 0x611f_f42c#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
      PrehashedMmioConsistent st st' vexStage1SignedPayloadBytes (vexSlotChalMsg k) ∧
      (∃ pfx, st'.mmioLog = pfx ++ st.mmioLog ∧
        countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32) ∧
      ((∀ m ≥ 1, ∀ s2, Boot0Steps env' m st' s2 → s2.mach.pc = pc64 0x6000_b66a#32 →
          ¬(∃ pfx, s2.mmioLog = pfx ++ st.mmioLog ∧
            (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32)))) →
        st'.mach.data.regs.get .a0 = if k.val = 3 then 0#32 else 1#32) := by
  obtain ⟨n10, nT, st10, stBr, hB10, hL10, hInv10, hPc10, hSp10, hRa10, hA010, hA110, hS010, hS110,
      hCal10, hRaStk10, hS0Stk10, hS1Stk10, hMem10, hBT2, hLBr, hInvBr, hNsBr, hPcBr, hSpBr,
      hS0Br, hS1Br, hCalBr, hRaStkBr, hS0StkBr, hS1StkBr, hMemBr⟩ :=
    cw_ph_pre_tryFrom env0 st hInv hPc hSp hRa hA0 hA1 hA2 hSig
  have hHLen924 : (sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes pad1 pad2).length =
    168 := by
    rw [← cw_hasherBytesWithPad_eq]
    exact CombohashDriver.sha512HasherStateBytesWithPad_length _ _ _ hp1 hp2
  obtain ⟨hHdr0, hPos0⟩ :=
    va_sha512_hdr924_of_live_bytes (msg := vexStage1SignedPayloadBytes)
      vexStage1SignedPayloadBytes_length fun i hi hLive => by
        have hK : i <
          (sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes pad1 pad2).length :=
          hHLen924.symm ▸ hi
        rw [hHasher i hK, ← cw_hasherWithPad_getD_live hp1 hp2 hi hLive,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hK]; rfl
  have hHdrBr : ∀ p ∈ vaSha512Hdr924,
      Mem.loadInt stBr.mach.data.dmem (0x611f_f754#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
        some (p.2.toNat : Int) := fun p hp => by
    rw [← hHdr0 p hp]; apply va_loadWord_of_bytes; intro j hj
    have hP : p.1 < 7 := by
      simp only [vaSha512Hdr924, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hB0 : (0x611f_f754#32 : BitVec 32).toNat = 0x611f_f754 := by decide
    have hP4 : 4 * p.1 + j < 28 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_sub_one_of_lt hP)) 4)
    have hTo : (0x611f_f754#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j).toNat =
        0x611f_f754 + 4 * p.1 + j :=
      cw_bv32_add2 hB0 (by
        rw [Nat.add_assoc]
        exact Nat.lt_trans (Nat.add_lt_add_left hP4 _) (by decide))
    exact hMemBr _ (Or.inr (hTo ▸ Nat.le_trans (by decide)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
  have hPosBr : stBr.mach.data.dmem.get? (0x611f_f754#32 + 160#32) = some 28 := by
    rw [hMemBr _ (Or.inr (by decide)), hPos0]
  obtain ⟨env', nC, stE, hAgLt, hNdE0, hBC, hNbC, hInvE, hNsC, hPcE, hSpE, hCalE, hMemC,
      hPhCon, pfx, hLogC, hOptC, hDigC⟩ :=
    fiveCore_verify_ph_from_c9a_avoid env0 vexStage1SignedPayloadBytes (vexSlotChalMsg k) stBr
      st.mach.data.regs (fiveCoreEnv_vaChReady hNd0) hInvBr hPcBr hSpBr hS0Br hS1Br
      hRaStkBr hS0StkBr hS1StkBr hCalBr hHdrBr hPosBr
  have hBPre0 : Boot0Steps env0 (n10 + (nT + 2)) st stBr := boot0Steps_trans hB10.1 hBT2
  have hTickBr : stBr.tick = st.tick + (n10 + (nT + 2)) := boot0Steps_tick_eq hBPre0
  have hTick10 : st10.tick = st.tick + n10 := boot0Steps_tick_eq hB10.1
  have hBPre' : Boot0Steps env' (n10 + nT + 2) st stBr := by
    have h := boot0Steps_env_agree_lt hBPre0
      (fun t _ ht => funext fun addr => funext fun w => hAgLt t (hTickBr ▸ ht) addr w)
      (fun t _ _ => congrFun hNdE0.1 t)
    rwa [← Nat.add_assoc] at h
  have hB10' : Boot0StepsAvoids env' (fun p => isCryptoPcB p = true) n10 st st10 :=
    ⟨boot0Steps_env_agree_lt hB10.1
       (fun t _ ht => funext fun addr => funext fun w =>
         hAgLt t (hTickBr ▸ Nat.lt_of_lt_of_le ht
           (Nat.add_le_add_left (Nat.le_add_right _ _) _)) addr w)
       (fun t _ _ => congrFun hNdE0.1 t),
     fun j hj sj hSj => hB10.2 j hj sj (boot0Steps_env_agree_lt hSj
       (fun t _ ht => funext fun addr => funext fun w =>
         (hAgLt t (hTickBr ▸ Nat.lt_of_lt_of_le (Nat.lt_trans ht (Nat.add_lt_add_left hj _))
           (Nat.add_le_add_left (Nat.le_add_right _ _) _)) addr w).symm)
       (fun t _ _ => (congrFun hNdE0.1 t).symm))⟩
  have hNd' : EnvNonDigestEq env' fiveCoreBaseEnv := envNonDigestEq_trans hNdE0 hNd0
  have hLogE : stE.mmioLog = pfx ++ st.mmioLog := by rw [hLogC, hLBr]
  have hPhCon' : PrehashedMmioConsistent st stE vexStage1SignedPayloadBytes (vexSlotChalMsg k) := by
    simpa [PrehashedMmioConsistent, hLBr] using hPhCon
  -- Unconditional `tryFrom` avoidance via `fiveCore_tryFrom_vexSig_avoids` (ZERO `hNoRev`!)
  have hSig10 : ∀ i < 64, st10.mach.data.dmem.get? (0x611f_f714#32 + BitVec.ofNat 32 i) =
      some ((vexRBytes ++ vexSBytes).getD i 0) := fun i hi => by
    have hB : (0x611f_f714#32 : BitVec 32).toNat = 0x611f_f714 := by decide
    have hTo : (0x611f_f714#32 + BitVec.ofNat 32 i).toNat = 0x611f_f714 + i :=
      vc_bv32_add_ofNat (hB ▸ Nat.lt_trans (Nat.add_lt_add_left hi _) (by decide))
    rw [hMem10 _ (Or.inr (hTo ▸ Nat.le_trans (by decide) (Nat.le_add_right _ i)))]; exact hSig i hi
  obtain ⟨stBrF, hBTfF, hInvBrF, hPcBrF, hSpBrF, hS0BrF, hS1BrF, hPrBrF⟩ :=
    fiveCore_tryFrom_vexSig_avoids env' hInv10 hPc10 hRa10 hSp10 hS010 hS110 hA010 hA110 hSig10
  have hBT2' : Boot0Steps env' (nT + 2) st10 stBr := by
    have h := boot0Steps_suffix_of_le hB10'.1 (by rwa [Nat.add_assoc] at hBPre')
      (Nat.le_add_right _ _)
    rwa [Nat.add_sub_cancel_left] at h
  have hLeTf : 3326 ≤ nT + 2 := Classical.byContradiction fun hGt => by
    have hAvK := hBTfF.2 (nT + 2) (Nat.lt_of_not_ge hGt) stBr hBT2'
    have hPc32 : pc32 stBr = 0x6000_6c9a#32 := by unfold pc32; rw [hPcBr]; exact cw_pc64_to32 _
    exact hAvK.2 hPc32
  have hLogBrF : stBrF.mmioLog = st.mmioLog := by
    obtain ⟨p1, hp1'⟩ := boot0Steps_mmioLogExtends hBTfF.1
    obtain ⟨p2, hp2'⟩ := boot0Steps_mmioLogExtends (boot0Steps_suffix_of_le hBTfF.1 hBT2' hLeTf)
    rw [hLBr, hp1', hL10] at hp2'
    have hLen := congrArg List.length hp2'
    simp only [List.length_append] at hLen
    have hP1Z : p1.length = 0 := by
      have h1 : p2.length + p1.length + st.mmioLog.length = 0 + st.mmioLog.length := by
        rw [Nat.zero_add, Nat.add_assoc]; exact hLen.symm
      exact Nat.eq_zero_of_add_eq_zero_left (Nat.add_right_cancel h1)
    have hp1Nil : p1 = [] := List.eq_nil_of_length_eq_zero hP1Z
    rw [hp1', hp1Nil, List.nil_append, hL10]
  have hHdrBrF : ∀ p ∈ vaSha512Hdr924,
      Mem.loadInt stBrF.mach.data.dmem (0x611f_f754#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
        some (p.2.toNat : Int) := fun p hp => by
    rw [← hHdr0 p hp]; apply va_loadWord_of_bytes; intro j hj
    have hP : p.1 < 7 := by
      simp only [vaSha512Hdr924, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hB0 : (0x611f_f754#32 : BitVec 32).toNat = 0x611f_f754 := by decide
    have hP4 : 4 * p.1 + j < 28 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_sub_one_of_lt hP)) 4)
    have hTo : (0x611f_f754#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j).toNat =
        0x611f_f754 + 4 * p.1 + j :=
      cw_bv32_add2 hB0 (by
        rw [Nat.add_assoc]
        exact Nat.lt_trans (Nat.add_lt_add_left hP4 _) (by decide))
    rw [hPrBrF _
          (hTo ▸ Nat.le_trans (by decide)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          (hTo ▸ by
            rw [Nat.add_assoc]
            exact Nat.lt_trans (Nat.add_lt_add_left hP4 _) (by decide)),
        hMem10 _ (Or.inr (hTo ▸ Nat.le_trans (by decide)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))]
  have hPosBrF : stBrF.mach.data.dmem.get? (0x611f_f754#32 + 160#32) = some 28 := by
    rw [hPrBrF _ (by decide) (by decide), hMem10 _ (Or.inr (by decide)), hPos0]
  have hEqTf : 3326 = nT + 2 := Classical.byContradiction fun hNe => by
    exact cw_c9a_hits_mmio_no_revisit env' stBrF (fiveCoreEnv_vaChReady hNd') hInvBrF hPcBrF
      hSpBrF hS0BrF hS1BrF hHdrBrF hPosBrF (nT + 2 - 3326)
      (Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hLeTf hNe)) stBr
      (boot0Steps_suffix_of_le hBTfF.1 hBT2' hLeTf) hPcBr (hLBr.trans hLogBrF.symm)
  have hEqBr : stBrF = stBr := MmioByteSteps.deterministic (hEqTf ▸ hBTfF.1) hBT2'
  have hBTfAv : Boot0StepsAvoids env' (fun p => isCryptoPcB p = true) (nT + 2) st10 stBr := by
    rw [← hEqBr, ← hEqTf]
    exact ⟨hBTfF.1, fun j hj sj hSj => (hBTfF.2 j hj sj hSj).1⟩
  have hBPreAv : Boot0StepsAvoids env' (fun p => isCryptoPcB p = true) (n10 + nT + 2) st stBr := by
    have h := vc_b_tr hB10' hBTfAv; rwa [← Nat.add_assoc] at h
  have hAvAll : Boot0StepsAvoids env' (fun p => isCryptoPcB p = true) (n10 + nT + 2 + nC) st stE :=
    vc_b_tr hBPreAv hBC
  refine ⟨env', n10 + nT + 2 + nC, stE,
    fun t ht addr w => hAgLt t (hTickBr ▸ Nat.lt_of_lt_of_le ht (Nat.le_add_right _ _)) addr w,
    hNdE0,
    hAvAll, boot0NoBioMmio_trans_steps hBPre' hBC.1 (boot0NoBioMmio_of_log_eq hLBr) hNbC,
    hInvE, nonSramEq_trans hNsBr hNsC, hPcE, hSpE, hCalE,
    fun a hO => (hMemC a hO).trans (hMemBr a hO), hPhCon', ⟨pfx, hLogE, hOptC, hDigC⟩, ?_⟩
  intro hNoRev
  exact cw_ph_sem_decision env' k vexStage1SignedPayloadBytes pad1 pad2 hp1 hp2
    vexStage1_prehash_sha512_exact hNd' hInv hPc hSp hRa hA0 hA1 hA2 hVk hHasher hSig hAvAll hPhCon'
    hNoRev

/-! ## 6. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_decomp_exec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_decomp_exec

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_verify_st_exec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_verify_st_exec

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_verify_ph_exec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_verify_ph_exec

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
