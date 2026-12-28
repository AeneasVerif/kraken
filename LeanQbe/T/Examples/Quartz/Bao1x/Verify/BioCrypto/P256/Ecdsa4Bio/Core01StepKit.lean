/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01IoKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.SharedSub
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.SharedCneg
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 0 & Core 1 Unified Stepping & Subroutine Lifting Kit (`Ecdsa4Bio.Core01StepKit`)

Completes the mixed pure + BIO IO stepping kit for `p256_4core_c0` and `p256_4core_c1`:
1. Decidable `PurePcSet` reflection (`checkPureHalfAt`, `checkPurePcAt`,
   `purePcSet_of_checkPurePcs`) + straight-line pure block lifter (`step_pure_block`).
2. Direct `CoreIoExec` + `BioKrakenRelScratch` lifts for all 7 already-verified shared
   subroutines (`lazy_fold_add_reg`, `fe_add`, `fe_sub`, `fe_cneg_p`, `lut8_cneg`,
   `comb4c_extract`, `divsteps_n`) on `c01TextBytes cid`.
3. `BioKrakenRelScratch`-preserving 1-step BIO IO wrappers for `mv x27/x28/x29`, `mv rd, x30`,
   `mv rd, x31`, `lw x(16+fid), imm(base)`, and `sw x(16+fid), imm(base)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Decidable `PurePcSet` Reflection & Subimage Embeddings -/

/-- Decidable check that halfword `h` of `ws` decodes under `bioDecode` to a pure
RV32E+Zmmul+`{x26, x27}` BIO instruction. -/
def checkPureHalfAt (ws : List (BitVec 32)) (h : Nat) : Bool :=
  match (wordsToHalfwords ws).drop h with
  | lo :: rest =>
    if lo.extractLsb' 0 2 == 3#2 then
      match rest with
      | hi :: _ =>
        match bioDecode lo (hi ++ lo) with
        | some d => isPureRv32eScratchBioInstr d
        | none => false
      | [] => false
    else
      match bioDecode lo (0#16 ++ lo) with
      | some d => isPureRv32eScratchBioInstr d
      | none => false
  | [] => false

/-- Decidable check that concrete PC `pc` inside `(ws, base)` decodes to a pure
RV32E+Zmmul+`{x26, x27}` BIO instruction. -/
def checkPurePcAt (ws : List (BitVec 32)) (base pc : BitVec 32) : Bool :=
  let off := pc.toNat - base.toNat
  decide (base.toNat ≤ pc.toNat ∧ off % 2 = 0) && checkPureHalfAt ws (off / 2)

private theorem pureAt_of_checkPureHalfAt {ws : List (BitVec 32)} {base : BitVec 32} {h : Nat}
    (hfit : base.toNat + 4 * ws.length ≤ 2 ^ 32)
    (hchk : checkPureHalfAt ws h = true) :
    let img := wordsToByteArray ws
    let pc := base + BitVec.ofNat 32 (2 * h)
    let off := pc.toNat - base.toNat
    off + 2 ≤ img.size →
    let lo16 := readU16LE img off
    if lo16.extractLsb' 0 2 == 3#2 then
      off + 4 ≤ img.size →
      (decode32 .RV32 (readU32LE img off)).isSome = true →
      match bioDecode lo16 (readU32LE img off) with
      | some d => isPureRv32eScratchBioInstr d = true
      | none => False
    else
      (decode16 .RV32 lo16).isSome = true →
      match bioDecode lo16 (0#16 ++ lo16) with
      | some d => isPureRv32eScratchBioInstr d = true
      | none => False := by
  unfold checkPureHalfAt at hchk
  cases hdrop : (wordsToHalfwords ws).drop h with
  | nil => rw [hdrop] at hchk; cases hchk
  | cons lo rest =>
    rw [hdrop] at hchk
    have hlenDrop : ((wordsToHalfwords ws).drop h).length = 2 * ws.length - h := by
      rw [List.length_drop, wordsToHalfwords_length]
    have hh : h < 2 * ws.length := by
      have := congrArg List.length hdrop; rw [hlenDrop] at this; simp at this; omega
    have hoff : (base + BitVec.ofNat 32 (2 * h)).toNat - base.toNat = 2 * h := by
      have h1 : base.toNat + 2 * h < 2 ^ 32 := by omega
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 2 * h < 2 ^ 32), Nat.mod_eq_of_lt h1]
      omega
    have hloEq : lo = (wordsToHalfwords ws)[h]'(by rw [wordsToHalfwords_length]; exact hh) := by
      have h1 := congrArg (fun l => l[0]?) hdrop
      rw [List.getElem?_drop, Nat.add_zero,
        List.getElem?_eq_getElem (by rw [wordsToHalfwords_length]; exact hh)] at h1
      exact (Option.some.inj h1).symm
    have hru16 : readU16LE (wordsToByteArray ws) (2 * h) = lo := by
      rw [hloEq]; exact readU16LE_wordsToByteArray ws h hh
    dsimp only
    intro h2
    rw [hoff, hru16]
    by_cases h32 : (lo.extractLsb' 0 2 == 3#2) = true
    · simp only [h32, ↓reduceIte] at hchk ⊢
      intro h4 _
      cases rest with
      | nil => cases hchk
      | cons hi tl =>
        dsimp only at hchk
        have hh1 : h + 1 < 2 * ws.length := by
          have := congrArg List.length hdrop; rw [hlenDrop] at this; simp at this; omega
        have hhiEq : hi = (wordsToHalfwords ws)[h + 1]'(by
          rw [wordsToHalfwords_length]; exact hh1) := by
          have h1 := congrArg (fun l => l[1]?) hdrop
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at h1
          rw [List.getElem?_drop,
            List.getElem?_eq_getElem (by rw [wordsToHalfwords_length]; exact hh1)] at h1
          exact (Option.some.inj h1).symm
        have hru32 : readU32LE (wordsToByteArray ws) (2 * h) = hi ++ lo := by
          have hlo' := readU16LE_wordsToByteArray ws h hh
          have hhi' := readU16LE_wordsToByteArray ws (h + 1) hh1
          rw [← hloEq] at hlo'; rw [← hhiEq] at hhi'
          rw [← hlo', ← hhi']
          unfold readU32LE readU16LE
          have hsz : 2 * h + 3 < (wordsToByteArray ws).size := by
            rw [wordsToByteArray_size]; omega
          simp only [byteAt, show 2 * h < (wordsToByteArray ws).size by omega,
            show 2 * h + 1 < (wordsToByteArray ws).size by omega,
            show 2 * h + 2 < (wordsToByteArray ws).size by omega, hsz, ↓reduceDIte]
          wnf_omega
        rw [hru32]
        cases hdec : bioDecode lo (hi ++ lo) with
        | none => rw [hdec] at hchk; cases hchk
        | some d =>
          rw [hdec] at hchk
          dsimp only at hchk ⊢
          exact hchk
    · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
      intro _
      cases hdec : bioDecode lo (0#16 ++ lo) with
      | none => rw [hdec] at hchk; cases hchk
      | some d =>
        rw [hdec] at hchk
        dsimp only at hchk ⊢
        exact hchk

/-- One-line reflection theorem: if `pcs.all (checkPurePcAt ws base) = true`, then
`PurePcSet (wordsToByteArray ws) base (fun pc => pc ∈ pcs)`. -/
theorem purePcSet_of_checkPurePcs {ws : List (BitVec 32)} {base : BitVec 32} {pcs : List
  (BitVec 32)}
    (hfit : base.toNat + 4 * ws.length ≤ 2 ^ 32)
    (hchk : pcs.all (checkPurePcAt ws base) = true) :
    PurePcSet (wordsToByteArray ws) base (fun pc => pc ∈ pcs) := by
  intro pc hpc _ _
  have h1 := (List.all_eq_true.mp hchk) pc hpc
  unfold checkPurePcAt at h1
  rw [Bool.and_eq_true, decide_eq_true_eq] at h1
  have hpcEq : pc = base + BitVec.ofNat 32 (2 * ((pc.toNat - base.toNat) / 2)) := by
    apply BitVec.eq_of_toNat_eq
    have := pc.isLt
    have := base.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hpcEq]
  exact pureAt_of_checkPureHalfAt hfit h1.2

private theorem ecdsa4_subimage_of_text {cid : CoreId} {subImg : ByteArray} {subBase : BitVec 32}
    (hfull : SubImageAt (ecdsa4Bytes cid) subImg 0#32 subBase)
    (hhi : subBase.toNat + subImg.size ≤ (c01TextBytes cid).size) :
    SubImageAt (c01TextBytes cid) subImg 0#32 subBase := by
  have htext := c01TextBytes_subimage cid
  refine ⟨by rw [c01TextBytes_size]; have :=
    c01TextWords_fit cid; rw [c01TextWords_length] at this; simp [this],
    by simp, by simpa using hhi, fun i hi => ?_⟩
  have h1 := hfull.2.2.2 i hi
  have h2 := htext.2.2.2 (subBase.toNat + i) (by omega)
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero, Nat.zero_add] at h1 h2 ⊢
  rw [← h2, h1]

theorem sharedFieldImg_subimage_text (cid : CoreId) :
    SubImageAt (c01TextBytes cid) sharedFieldImg 0#32 0x0008#32 :=
  ecdsa4_subimage_of_text (sharedFieldImg_subimage cid) (by
    rw [c01TextBytes_size, sharedFieldImg, wordsToByteArray_size, sharedFieldWords_length,
      c01TextWordCount]
    rcases cid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp only; decide)

theorem sharedCnegLutImg_subimage_text (cid : CoreId) :
    SubImageAt (c01TextBytes cid) sharedCnegLutImg 0#32 (cnegLutBase cid) :=
  ecdsa4_subimage_of_text (sharedCnegLutImg_subimage cid) (by
    rw [c01TextBytes_size, sharedCnegLutImg, wordsToByteArray_size, sharedCnegLutWords_length,
      c01TextWordCount]
    rcases cid with ⟨n, hn⟩
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp only [cnegLutBase]; decide)

theorem sharedCombExtImg_subimage_text (cid : CoreId) :
    SubImageAt (c01TextBytes cid) sharedCombExtImg 0#32 (combExtBase cid) :=
  ecdsa4_subimage_of_text (sharedCombExtImg_subimage cid) (by
    rw [c01TextBytes_size, sharedCombExtImg, wordsToByteArray_size, sharedCombExtWords_length,
      c01TextWordCount]
    rcases cid with ⟨n, hn⟩
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp only [combExtBase]; decide)

theorem sharedDivstepsImg_subimage_text_c1 :
    SubImageAt (c01TextBytes 1) sharedDivstepsImg 0#32 0x06c8#32 :=
  ecdsa4_subimage_of_text sharedDivstepsImg_subimage_c1 (by
    rw [c01TextBytes_size, sharedDivstepsImg, wordsToByteArray_size, sharedDivstepsWords_length,
      c01TextWordCount]
    decide)

private theorem sharedField_fit :
    (0x0008#32 : BitVec 32).toNat + 4 * sharedFieldWords.length ≤ 2 ^ 32 := by
  rw [sharedFieldWords_length]; decide

private theorem sharedCnegLut_fit (cid : CoreId) :
    (cnegLutBase cid).toNat + 4 * sharedCnegLutWords.length ≤ 2 ^ 32 := by
  rw [sharedCnegLutWords_length]
  rcases cid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp [cnegLutBase]

private theorem sharedCombExt_fit (cid : CoreId) :
    (combExtBase cid).toNat + 4 * sharedCombExtWords.length ≤ 2 ^ 32 := by
  rw [sharedCombExtWords_length]
  rcases cid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp [combExtBase]

private theorem sharedDivsteps_fit_c1 :
    (0x06c8#32 : BitVec 32).toNat + 4 * sharedDivstepsWords.length ≤ 2 ^ 32 := by
  rw [sharedDivstepsWords_length]; decide

/-! ## 2. Exact Fetch-PC Independence & Purity for All 7 Verified Shared Subroutines -/

theorem fetchPcs_lazyFoldAdd (a0 ra : BitVec 32) :
    fetchPcsOfLeak (lazyFoldAddLeak a0 ra) = fetchPcsOfLeak (lazyFoldAddLeak 0#32 0#32) := by
  simp [lazyFoldAddLeak, fetchPcsOfLeak]

theorem fetchPcs_feAdd (a0 a1 a2 ra : BitVec 32) :
    fetchPcsOfLeak (feAddLeak a0 a1 a2 ra) = fetchPcsOfLeak (feAddLeak 0#32 0#32 0#32 0#32) := by
  simp [feAddLeak, feAddIterLeak, lazyLoad8Leak, lazyFoldAddLeak, fetchPcsOfLeak]

theorem fetchPcs_feSub (a0 a1 a2 ra : BitVec 32) :
    fetchPcsOfLeak (feSubLeak a0 a1 a2 ra) = fetchPcsOfLeak (feSubLeak 0#32 0#32 0#32 0#32) := by
  simp [feSubLeak, feSubLimbLeak, lazyFoldSubLeak, fetchPcsOfLeak]

theorem fetchPcs_feCnegP (base a0 a1 ra : BitVec 32) :
    fetchPcsOfLeak (feCnegPLeak base a0 a1 ra) =
      fetchPcsOfLeak (feCnegPLeak base 0#32 0#32 0#32) := by
  simp [feCnegPLeak, fetchPcsOfLeak]

theorem fetchPcs_lut8Cneg (base a0 tbl : BitVec 32) (idx : Nat) (ra : BitVec 32) :
    fetchPcsOfLeak (lut8CnegLeak base a0 tbl idx ra) =
      fetchPcsOfLeak (lut8CnegLeak base 0#32 0#32 0 0#32) := by
  simp [lut8CnegLeak, feCnegPLeak, fetchPcsOfLeak]

theorem fetchPcs_comb4cExtract (base ra : BitVec 32) :
    fetchPcsOfLeak (comb4cExtractLeak base ra) = fetchPcsOfLeak (comb4cExtractLeak base 0#32) := by
  simp [comb4cExtractLeak, fetchPcsOfLeak]

theorem fetchPcs_divstepsN (base sp ra : BitVec 32) :
    fetchPcsOfLeak (divstepsNLeak base sp ra) = fetchPcsOfLeak (divstepsNLeak base 0#32 0#32) := by
  unfold divstepsNLeak divstepsSwar15Leak
  simp only [fetchPcsOfLeak_append, fetchPcsOfLeak]

private theorem pure_lazyFoldAdd_pcs :
    (fetchPcsOfLeak (lazyFoldAddLeak 0#32 0#32)).all
      (checkPurePcAt sharedFieldWords 0x0008#32) = true := by decide +kernel

private theorem pure_feAdd_pcs :
    (fetchPcsOfLeak (feAddLeak 0#32 0#32 0#32 0#32)).all
      (checkPurePcAt sharedFieldWords 0x0008#32) = true := by decide +kernel

private theorem pure_feSub_pcs :
    (fetchPcsOfLeak (feSubLeak 0#32 0#32 0#32 0#32)).all
      (checkPurePcAt sharedFieldWords 0x0008#32) = true := by decide +kernel

private theorem pure_feCnegP_pcs (cid : CoreId) :
    (fetchPcsOfLeak (feCnegPLeak (cnegLutBase cid) 0#32 0#32 0#32)).all
      (checkPurePcAt sharedCnegLutWords (cnegLutBase cid)) = true := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp only [cnegLutBase]; decide +kernel

private theorem pure_lut8Cneg_pcs (cid : CoreId) :
    (fetchPcsOfLeak (lut8CnegLeak (cnegLutBase cid) 0#32 0#32 0 0#32)).all
      (checkPurePcAt sharedCnegLutWords (cnegLutBase cid)) = true := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp only [cnegLutBase]; decide +kernel

private theorem pure_comb4cExtract_pcs (cid : CoreId) :
    (fetchPcsOfLeak (comb4cExtractLeak (combExtBase cid) 0#32)).all
      (checkPurePcAt sharedCombExtWords (combExtBase cid)) = true := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp only [combExtBase]; decide +kernel

private theorem pure_divstepsN_pcs_c1 :
    (fetchPcsOfLeak (divstepsNLeak 0x06c8#32 0#32 0#32)).all
      (checkPurePcAt sharedDivstepsWords 0x06c8#32) = true := by decide +kernel

private theorem ev_mono {α : Type} {R : α → (α → Prop) → Prop} {P Q : α → Prop} {s : α}
    (h : ∀ x, P x → Q x) (hev : Eventually R P s) : Eventually R Q s := by
  induction hev with
  | done x hx => exact .done x (h x hx)
  | step x m hs _ ih => exact .step x m hs ih

/-- **Lifted `lazy_fold_add_reg` (`0x0164`) `CoreIoExec` + `BioKrakenRelScratch` Theorem.** -/
theorem c01_lazy_fold_add_reg_io {cid : CoreId}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    {a0 ra k u0 u1 u2 u3 u4 u5 u6 u7 : BitVec 32}
    {old : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0x0008#32 348)
    (holdLen : old.length = 8)
    (ha0 : ks₀.data.regs.get .a0 = a0) (hra : ks₀.data.regs.get .ra = ra)
    (hk : ks₀.data.regs.get .a5 = k)
    (hs0 : ks₀.data.regs.get .s0 = u0) (hs1 : ks₀.data.regs.get .s1 = u1)
    (hgp : ks₀.data.regs.get .gp = u2) (htp : ks₀.data.regs.get .tp = u3)
    (h26 : ks₀.data.regs.get .x26 = u4) (h27 : ks₀.data.regs.get .x27 = u5)
    (ha1 : ks₀.data.regs.get .a1 = u6) (ha2 : ks₀.data.regs.get .a2 = u7)
    (hal : isAligned .W32 a0 = true) (hraEven : ra.getLsbD 0 = false)
    (hmem : ks₀.data.dmem =⋆ WordsAt a0 old ⋆ R) :
    let pcs := fetchPcsOfLeak (lazyFoldAddLeak 0#32 0#32)
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] pcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆ WordsAt a0 (lazyFoldAddWords u0 u1 u2 u3 u4 u5 u6 u7 k) ⋆ R) ∧
      ks'.data.regs.get .a0 = a0 ∧
      (∀ r : Reg, r ≠ .s0 → r ≠ .s1 → r ≠ .gp → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .a2 →
        ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hpure : PurePcSet sharedFieldImg 0x0008#32
      (fun pc => pc ∈ fetchPcsOfLeak (lazyFoldAddLeak a0 ra)) := by
    rw [fetchPcs_lazyFoldAdd]; exact purePcSet_of_checkPurePcs sharedField_fit pure_lazyFoldAdd_pcs
  rcases ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
  dsimp only at hpc₀ ha0 hra hk hs0 hs1 hgp htp h26 h27 ha1 ha2 hmem; subst hpc₀
  have hev := lazy_fold_add_reg_ct (csrs0 := csrs0) (tr0 :=
    []) holdLen ha0 hra hk hs0 hs1 hgp htp h26 h27
    ha1 ha2 hal hraEven hmem
  obtain ⟨c', sh', ks', hExec, hrel', hP, hdom, hoff⟩ :=
    coreIoExec_of_subimage_ct_fetchPure
      (P := fun ks =>
        ks.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (ks.data.dmem =⋆ WordsAt a0 (lazyFoldAddWords u0 u1 u2 u3 u4 u5 u6 u7 k) ⋆ R) ∧
        ks.data.regs.get .a0 = a0 ∧
        ∀ r : Reg, r ≠ .s0 → r ≠ .s1 → r ≠ .gp → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .a2 →
          ks.data.regs.get r = rf0.get r)
      (sharedFieldImg_subimage_text cid) hrel₀ hlocal₀ hpure
      (ev_mono (fun _ h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩) hev)
  rw [fetchPcs_lazyFoldAdd] at hExec
  exact ⟨c', sh', ks', hExec, hrel', hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hdom, hoff⟩

/-- **Lifted `fe_add` (`0x0074`) `CoreIoExec` + `BioKrakenRelScratch` Theorem.** -/
theorem c01_fe_add_io {cid : CoreId}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    {a0 a1 a2 ra : BitVec 32} {old xs ys : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0x0008#32 108)
    (holdLen : old.length = 8) (hxLen : xs.length = 8) (hyLen : ys.length = 8)
    (ha0 : ks₀.data.regs.get .a0 = a0) (ha1 : ks₀.data.regs.get .a1 = a1)
    (ha2 : ks₀.data.regs.get .a2 = a2) (hra : ks₀.data.regs.get .ra = ra)
    (hal0 : isAligned .W32 a0 = true) (hal1 : isAligned .W32 a1 = true)
    (hal2 : isAligned .W32 a2 = true) (hraEven : ra.getLsbD 0 = false)
    (hmem : ks₀.data.dmem =⋆ WordsAt a0 old ⋆ R)
    (hx : AliasSafeSrc a0 a1 old xs R) (hy : AliasSafeSrc a0 a2 old ys R) :
    let pcs := fetchPcsOfLeak (feAddLeak 0#32 0#32 0#32 0#32)
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] pcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆ WordsAt a0 (feAddWords xs ys) ⋆ R) ∧
      ks'.data.regs.get .a0 = a0 ∧
      (∀ r : Reg, r = .ra ∨ r = .sp ∨ r = .t1 → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hpure : PurePcSet sharedFieldImg 0x0008#32
      (fun pc => pc ∈ fetchPcsOfLeak (feAddLeak a0 a1 a2 ra)) := by
    rw [fetchPcs_feAdd]; exact purePcSet_of_checkPurePcs sharedField_fit pure_feAdd_pcs
  rcases ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
  dsimp only at hpc₀ ha0 ha1 ha2 hra hmem; subst hpc₀
  have hev := fe_add_ct (csrs0 := csrs0) (tr0 :=
    []) holdLen hxLen hyLen ha0 ha1 ha2 hra hal0 hal1 hal2 hraEven
    hmem hx hy
  obtain ⟨c', sh', ks', hExec, hrel', hP, hdom, hoff⟩ :=
    coreIoExec_of_subimage_ct_fetchPure
      (P := fun ks =>
        ks.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (ks.data.dmem =⋆ WordsAt a0 (feAddWords xs ys) ⋆ R) ∧
        ks.data.regs.get .a0 = a0 ∧
        ∀ r : Reg, r = .ra ∨ r = .sp ∨ r = .t1 → ks.data.regs.get r = rf0.get r)
      (sharedFieldImg_subimage_text cid) hrel₀ hlocal₀ hpure
      (ev_mono (fun _ h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩) hev)
  rw [fetchPcs_feAdd] at hExec
  exact ⟨c', sh', ks', hExec, hrel', hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hdom, hoff⟩

/-- **Lifted `fe_sub` (`0x00c0`) `CoreIoExec` + `BioKrakenRelScratch` Theorem.** -/
theorem c01_fe_sub_io {cid : CoreId}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    {a0 a1 a2 ra : BitVec 32} {old xs ys : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0x0008#32 184)
    (holdLen : old.length = 8)
    (ha0 : ks₀.data.regs.get .a0 = a0) (ha1 : ks₀.data.regs.get .a1 = a1)
    (ha2 : ks₀.data.regs.get .a2 = a2) (hra : ks₀.data.regs.get .ra = ra)
    (hal0 : isAligned .W32 a0 = true) (hal1 : isAligned .W32 a1 = true)
    (hal2 : isAligned .W32 a2 = true) (hraEven : ra.getLsbD 0 = false)
    (hmem : ks₀.data.dmem =⋆ WordsAt a0 old ⋆ R)
    (hx : Words8In ks₀.data.dmem a1 xs) (hy : Words8In ks₀.data.dmem a2 ys) :
    let pcs := fetchPcsOfLeak (feSubLeak 0#32 0#32 0#32 0#32)
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] pcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆ WordsAt a0 (feSubWords xs ys) ⋆ R) ∧
      ks'.data.regs.get .a0 = a0 ∧
      (∀ r : Reg, r = .ra ∨ r = .sp ∨ r = .t2 → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hpure : PurePcSet sharedFieldImg 0x0008#32
      (fun pc => pc ∈ fetchPcsOfLeak (feSubLeak a0 a1 a2 ra)) := by
    rw [fetchPcs_feSub]; exact purePcSet_of_checkPurePcs sharedField_fit pure_feSub_pcs
  rcases ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
  dsimp only at hpc₀ ha0 ha1 ha2 hra hmem hx hy; subst hpc₀
  have hev := fe_sub_ct (csrs0 := csrs0) (tr0 :=
    []) holdLen ha0 ha1 ha2 hra hal0 hal1 hal2 hraEven hmem hx hy
  obtain ⟨c', sh', ks', hExec, hrel', hP, hdom, hoff⟩ :=
    coreIoExec_of_subimage_ct_fetchPure
      (P := fun ks =>
        ks.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (ks.data.dmem =⋆ WordsAt a0 (feSubWords xs ys) ⋆ R) ∧
        ks.data.regs.get .a0 = a0 ∧
        ∀ r : Reg, r = .ra ∨ r = .sp ∨ r = .t2 → ks.data.regs.get r = rf0.get r)
      (sharedFieldImg_subimage_text cid) hrel₀ hlocal₀ hpure
      (ev_mono (fun _ h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩) hev)
  rw [fetchPcs_feSub] at hExec
  exact ⟨c', sh', ks', hExec, hrel', hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hdom, hoff⟩

/-- **Lifted `fe_cneg_p` `CoreIoExec` + `BioKrakenRelScratch` Theorem.** -/
theorem c01_fe_cneg_p_io {cid : CoreId}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    {a0 a1 ra : BitVec 32} {old xs : List (BitVec 32)} {R : Mem 32 → Prop} {neg : Bool}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt (cnegLutBase cid) 0)
    (holdLen : old.length = 8) (hxLen : xs.length = 8)
    (ha0 : ks₀.data.regs.get .a0 = a0) (ha1 : ks₀.data.regs.get .a1 = a1)
    (ha2 : ks₀.data.regs.get .a2 = if neg then 1#32 else 0#32)
    (hra : ks₀.data.regs.get .ra = ra)
    (hal0 : isAligned .W32 a0 = true) (hal1 : isAligned .W32 a1 = true)
    (hraEven : ra.getLsbD 0 = false)
    (hmem : ks₀.data.dmem =⋆ WordsAt a0 old ⋆ R) (hx : AliasSafeSrc a0 a1 old xs R) :
    let pcs := fetchPcsOfLeak (feCnegPLeak (cnegLutBase cid) 0#32 0#32 0#32)
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] pcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆ WordsAt a0 (feCnegPWords xs neg) ⋆ R) ∧
      ks'.data.regs.get .a0 = a0 ∧ ks'.data.regs.get .a1 = a1 ∧
      (∀ r : Reg, r ≠ .s0 → r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 →
        ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hpure : PurePcSet sharedCnegLutImg (cnegLutBase cid)
      (fun pc => pc ∈ fetchPcsOfLeak (feCnegPLeak (cnegLutBase cid) a0 a1 ra)) := by
    rw [fetchPcs_feCnegP]
    exact purePcSet_of_checkPurePcs (sharedCnegLut_fit cid) (pure_feCnegP_pcs cid)
  have hfit : (cnegLutBase cid).toNat + 120 ≤ 2 ^ 32 := by
    have := sharedCnegLut_fit cid; rw [sharedCnegLutWords_length] at this; exact this
  have hev : (cnegLutBase cid).toNat % 2 = 0 := by
    rcases cid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp [cnegLutBase]
  rcases ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
  dsimp only at hpc₀ ha0 ha1 ha2 hra hmem; subst hpc₀
  have hct := fe_cneg_p_ct (csrs0 := csrs0) (tr0 :=
    []) hfit hev holdLen hxLen ha0 ha1 ha2 hra hal0 hal1 hraEven
    hmem hx
  obtain ⟨c', sh', ks', hExec, hrel', hP, hdom, hoff⟩ :=
    coreIoExec_of_subimage_ct_fetchPure
      (P := fun ks =>
        ks.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (ks.data.dmem =⋆ WordsAt a0 (feCnegPWords xs neg) ⋆ R) ∧
        ks.data.regs.get .a0 = a0 ∧ ks.data.regs.get .a1 = a1 ∧
        ∀ r : Reg, r ≠ .s0 → r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 →
          ks.data.regs.get r = rf0.get r)
      (sharedCnegLutImg_subimage_text cid) hrel₀ hlocal₀ hpure
      (ev_mono (fun _ h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩) hct)
  rw [fetchPcs_feCnegP] at hExec
  exact ⟨c', sh', ks', hExec, hrel', hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2, hdom, hoff⟩

/-- **Lifted `lut8_cneg` `CoreIoExec` + `BioKrakenRelScratch` Theorem** (PC trace independent of
`idx` and `t2Val`!). -/
theorem c01_lut8_cneg_io {cid : CoreId}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    {a0 tbl ra t2Val : BitVec 32} {idx : Nat}
    {oldX oldY xs ys : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt (cnegLutBase cid) 84)
    (hidxLt : idx < 8)
    (hoxLen : oldX.length = 8) (hoyLen : oldY.length = 8)
    (hxLen : xs.length = 8) (hyLen : ys.length = 8)
    (ha0 : ks₀.data.regs.get .a0 = a0) (ha1 : ks₀.data.regs.get .a1 = tbl)
    (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 idx) (ht2 : ks₀.data.regs.get .t2 = t2Val)
    (hra : ks₀.data.regs.get .ra = ra)
    (hal0 : isAligned .W32 a0 = true) (haltbl : isAligned .W32 tbl = true)
    (hraEven : ra.getLsbD 0 = false)
    (hmem : ks₀.data.dmem =⋆ WordsAt a0 oldX ⋆ WordsAt (a0 + 32#32) oldY ⋆
      WordsAt (tbl + BitVec.ofNat 32 (64 * idx)) xs ⋆
      WordsAt (tbl + BitVec.ofNat 32 (64 * idx) + 32#32) ys ⋆ R) :
    let pcs := fetchPcsOfLeak (lut8CnegLeak (cnegLutBase cid) 0#32 0#32 0 0#32)
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] pcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆ WordsAt a0 xs ⋆ WordsAt (a0 + 32#32) (feCnegPWords ys (t2Val.getLsbD 0)) ⋆
        WordsAt (tbl + BitVec.ofNat 32 (64 * idx)) xs ⋆
        WordsAt (tbl + BitVec.ofNat 32 (64 * idx) + 32#32) ys ⋆ R) ∧
      ks'.data.regs.get .a0 = a0 + 32#32 ∧
      (∀ r : Reg, r ≠ .s0 → r ≠ .a0 → r ≠ .a1 → r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 →
        ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hpure : PurePcSet sharedCnegLutImg (cnegLutBase cid)
      (fun pc => pc ∈ fetchPcsOfLeak (lut8CnegLeak (cnegLutBase cid) a0 tbl idx ra)) := by
    rw [fetchPcs_lut8Cneg]
    exact purePcSet_of_checkPurePcs (sharedCnegLut_fit cid) (pure_lut8Cneg_pcs cid)
  have hfit : (cnegLutBase cid).toNat + 120 ≤ 2 ^ 32 := by
    have := sharedCnegLut_fit cid; rw [sharedCnegLutWords_length] at this; exact this
  have hev : (cnegLutBase cid).toNat % 2 = 0 := by
    rcases cid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp [cnegLutBase]
  rcases ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
  dsimp only at hpc₀ ha0 ha1 ha2 ht2 hra hmem; subst hpc₀
  have hct := lut8_cneg_ct (csrs0 := csrs0) (tr0 := []) hfit hev hidxLt hoxLen hoyLen hxLen hyLen
    ha0 ha1 ha2 ht2 hra hal0 haltbl hraEven hmem
  obtain ⟨c', sh', ks', hExec, hrel', hP, hdom, hoff⟩ :=
    coreIoExec_of_subimage_ct_fetchPure
      (P := fun ks =>
        ks.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (ks.data.dmem =⋆ WordsAt a0 xs ⋆ WordsAt (a0 + 32#32) (feCnegPWords ys (t2Val.getLsbD 0)) ⋆
          WordsAt (tbl + BitVec.ofNat 32 (64 * idx)) xs ⋆
          WordsAt (tbl + BitVec.ofNat 32 (64 * idx) + 32#32) ys ⋆ R) ∧
        ks.data.regs.get .a0 = a0 + 32#32 ∧
        ∀ r : Reg, r ≠ .s0 → r ≠ .a0 → r ≠ .a1 → r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 →
          ks.data.regs.get r = rf0.get r)
      (sharedCnegLutImg_subimage_text cid) hrel₀ hlocal₀ hpure
      (ev_mono (fun _ h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩) hct)
  rw [fetchPcs_lut8Cneg] at hExec
  exact ⟨c', sh', ks', hExec, hrel', hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hdom, hoff⟩

/-- **Lifted `comb4c_extract` `CoreIoExec` + `BioKrakenRelScratch` Theorem.** -/
theorem c01_comb4c_extract_io {cid : CoreId}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32} {ra : BitVec 32}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt (combExtBase cid) 0)
    (hra : ks₀.data.regs.get .ra = ra) (hraEven : ra.getLsbD 0 = false) :
    let pcs := fetchPcsOfLeak (comb4cExtractLeak (combExtBase cid) 0#32)
    let (idx, negMask) :=
      comb4cExtractSpec (ks₀.data.regs.get .a0) (ks₀.data.regs.get .a1) (ks₀.data.regs.get .a2)
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] pcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .a2 = idx ∧ ks'.data.regs.get .t2 = negMask ∧
      (∀ r : Reg, r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .t2 →
        ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hpure : PurePcSet sharedCombExtImg (combExtBase cid)
      (fun pc => pc ∈ fetchPcsOfLeak (comb4cExtractLeak (combExtBase cid) ra)) := by
    rw [fetchPcs_comb4cExtract]
    exact purePcSet_of_checkPurePcs (sharedCombExt_fit cid) (pure_comb4cExtract_pcs cid)
  have hfit : (combExtBase cid).toNat + 44 ≤ 2 ^ 32 := by
    have := sharedCombExt_fit cid; rw [sharedCombExtWords_length] at this; exact this
  have hev : (combExtBase cid).toNat % 2 = 0 := by
    rcases cid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp [combExtBase]
  rcases ks₀ with ⟨d0, pc0⟩
  dsimp only at hpc₀ hra; subst hpc₀
  have hct := comb4c_extract_ct hfit hev hraEven d0 [] hra
  dsimp only at hct
  obtain ⟨c', sh', ks', hExec, hrel', hP, _, hoff⟩ :=
    coreIoExec_of_subimage_ct_fetchPure
      (P := fun ks =>
        ks.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        ks.data.dmem = d0.dmem ∧
        ks.data.regs.get .a2 =
          (comb4cExtractSpec (d0.regs.get .a0) (d0.regs.get .a1) (d0.regs.get .a2)).1 ∧
        ks.data.regs.get .t2 =
          (comb4cExtractSpec (d0.regs.get .a0) (d0.regs.get .a1) (d0.regs.get .a2)).2 ∧
        ∀ r : Reg, r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .t2 →
          ks.data.regs.get r = d0.regs.get r)
      (sharedCombExtImg_subimage_text cid) hrel₀ hlocal₀ hpure
      (ev_mono (fun _ h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩) hct)
  rw [fetchPcs_comb4cExtract] at hExec
  exact ⟨c', sh', ks', hExec, hrel', hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2, hoff⟩

/-- **Lifted `divsteps_n` (`0x0770` on Core 1) `CoreIoExec` + `BioKrakenRelScratch` Theorem.** -/
theorem c1_divsteps_n_io
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp ra m f0 g0 oldRa : BitVec 32} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0x06c8#32 168)
    (ha0 : ks₀.data.regs.get .a0 = m) (ha1 : ks₀.data.regs.get .a1 = f0)
    (ha2 : ks₀.data.regs.get .a2 = g0) (hsp : ks₀.data.regs.get .sp = sp)
    (hra : ks₀.data.regs.get .ra = ra)
    (halSp : isAligned .W32 sp = true) (hraEven : ra.getLsbD 0 = false)
    (hmem : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec oldRa).At (sp + (-16#32))) ⋆ R) :
    let pcs := fetchPcsOfLeak (divstepsNLeak 0x06c8#32 0#32 0#32)
    let out := divstepsN30Out m f0 g0
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 1 core₀ shared₀ clks core' shared' [] pcs) ∧
      BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆ Eq ((UInt32.ofBitVec ra).At (sp + (-16#32))) ⋆ R) ∧
      ks'.data.regs.get .a0 = out.1 ∧ ks'.data.regs.get .s0 = out.2.1 ∧
      ks'.data.regs.get .s1 = out.2.2.1 ∧ ks'.data.regs.get .t0 = out.2.2.2.1 ∧
      ks'.data.regs.get .t1 = out.2.2.2.2 ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      ks'.data.regs.get .t2 = ks₀.data.regs.get .t2 ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 1 ks₀.data.dmem shared₀ shared' := by
  have hpure : PurePcSet sharedDivstepsImg 0x06c8#32
      (fun pc => pc ∈ fetchPcsOfLeak (divstepsNLeak 0x06c8#32 sp ra)) := by
    rw [fetchPcs_divstepsN]
    exact purePcSet_of_checkPurePcs sharedDivsteps_fit_c1 pure_divstepsN_pcs_c1
  rcases ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
  dsimp only at hpc₀ ha0 ha1 ha2 hsp hra hmem; subst hpc₀
  have hct := divsteps_n_ct (base := 0x06c8#32) (csrs0 := csrs0) (tr0 := []) (by decide) (by decide)
    ha0 ha1 ha2 hsp hra halSp hraEven hmem
  obtain ⟨c', sh', ks', hExec, hrel', hP, hdom, hoff⟩ :=
    coreIoExec_of_subimage_ct_fetchPure
      (P := fun ks =>
        ks.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (ks.data.dmem =⋆ Eq ((UInt32.ofBitVec ra).At (sp + (-16#32))) ⋆ R) ∧
        ks.data.csrs = csrs0 ∧
        ks.data.regs.get .a0 = (divstepsN30Out m f0 g0).1 ∧
        ks.data.regs.get .s0 = (divstepsN30Out m f0 g0).2.1 ∧
        ks.data.regs.get .s1 = (divstepsN30Out m f0 g0).2.2.1 ∧
        ks.data.regs.get .t0 = (divstepsN30Out m f0 g0).2.2.2.1 ∧
        ks.data.regs.get .t1 = (divstepsN30Out m f0 g0).2.2.2.2 ∧
        ks.data.regs.get .sp = sp ∧ ks.data.regs.get .ra = ra ∧
        ks.data.regs.get .t2 = rf0.get .t2)
      sharedDivstepsImg_subimage_text_c1 hrel₀ hlocal₀ hpure
      (ev_mono (fun _ h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2.2.2.2⟩) hct)
  rw [fetchPcs_divstepsN] at hExec
  exact ⟨c', sh', ks', hExec, hrel', hP.1, hP.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2, hdom, hoff⟩

/-! ## 3. `BioKrakenRelScratch`-Preserving 1-Step BIO IO Wrappers -/

private theorem pc_and_not1_even {pc : BitVec 32} (hev : pc.getLsbD 0 = false) :
    pc &&& ~~~1#32 = pc := by
  have h0 : pc.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at hev; omega
  wnf_omega

private theorem nextPc_add_even {pc : BitVec 32} (hev : pc.getLsbD 0 = false)
    {sz : Nat} (hsz : sz % 2 = 0) :
    ((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 = pc + BitVec.ofNat 32 sz := by
  rw [pc_and_not1_even hev]
  have h0 : pc.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at hev; omega
  have ha := pc.isLt
  have h2 : (pc + BitVec.ofNat 32 sz).toNat % 2 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  generalize pc + BitVec.ofNat 32 sz = q at h2 ⊢
  wnf_omega

private theorem add_even_bit0 {pc : BitVec 32} (hev : pc.getLsbD 0 = false)
    {sz : Nat} (hsz : sz % 2 = 0) :
    (pc + BitVec.ofNat 32 sz).getLsbD 0 = false := by
  have h0 : pc.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at hev; omega
  simp only [BitVec.getLsbD, Nat.testBit_zero, BitVec.toNat_add, BitVec.toNat_ofNat,
    decide_eq_false_iff_not]
  omega

/-- 1-step `CoreIoExec` + `BioKrakenRelScratch` rule for `mv x27, rs` (`eventMask := rs`). -/
theorem step_evMask {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {rs : Reg} {h0 sz : Nat}
    (hrel : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks)
    (hpc : c.pc = BitVec.ofNat 32 (2 * h0)) (hsz : sz % 2 = 0)
    (hchk : checkBioInsnAt (c01TextWords cid) h0 sz (.ADD .x27 .x0 rs) = true)
    (hrs : rs.toNat < 16) :
    let v := ks.data.regs.get rs
    let pc' := c.pc + BitVec.ofNat 32 sz
    let c' := { c with pc := pc', eventMask := v }
    let ks' := { data := { ks.data with regs := ks.data.regs.set .x27 v }
                 pc := Int64.ofBitVec (pc'.zeroExtend 64) }
    (∀ clk : BitVec 30, CoreIoExec cid c sh [clk] c' sh [] [c.pc]) ∧
    BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh ks' := by
  obtain ⟨d, hdec, hdsz, hdop, hwf⟩ :=
    bioDecode_of_checkBioInsnAt hrel.codeEq (c01TextWords_fit cid) hchk
  have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [pc_and_not1_even hrel.pcEven, hpc]; exact hdec
  have hv : c.regs.get rs = ks.data.regs.get rs := (hrel.regsEq rs hrs).symm
  have hpc' : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      c.pc + BitVec.ofNat 32 sz := by rw [hdsz]; exact nextPc_add_even hrel.pcEven hsz
  have hev' := add_even_bit0 hrel.pcEven hsz
  refine ⟨fun clk => ?_,
    { notTrapped := hrel.notTrapped, noPending := hrel.noPending, pcEq := rfl, pcEven := hev'
      regsEq := fun r hr => by
        rw [RegFile.get_set_of_ne _ (by intro h; subst h; exact absurd hr (by decide))]
        exact hrel.regsEq r hr
      memEq := hrel.memEq, memDom := hrel.memDom, codeEq := hrel.codeEq, codeDisj := hrel.codeDisj
      x26Eq := by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrel.x26Eq
      x27Eq := by rw [RegFile.get_set_same _ (by decide)] }⟩
  have h := coreIoExec_cmv_deviceWrite clk hrel.notTrapped hrel.noPending hdec' hwf hdop hrs
    (Or.inl rfl)
  simpa only [hpc', hv] using h

/-- 1-step `CoreIoExec` + `BioKrakenRelScratch` rule for `mv x28, rs` (`evSet`). -/
theorem step_evSet {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {rs : Reg} {h0 sz : Nat}
    (hrel : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks)
    (hpc : c.pc = BitVec.ofNat 32 (2 * h0)) (hsz : sz % 2 = 0)
    (hchk : checkBioInsnAt (c01TextWords cid) h0 sz (.ADD .x28 .x0 rs) = true)
    (hrs : rs.toNat < 16) :
    let m24 := (ks.data.regs.get rs).extractLsb' 0 24
    let pc' := c.pc + BitVec.ofNat 32 sz
    let c' := { c with pc := pc' }
    let sh' := { sh with eventBits := sh.eventBits ||| m24 }
    let ks' := { ks with pc := Int64.ofBitVec (pc'.zeroExtend 64) }
    (∀ clk : BitVec 30, CoreIoExec cid c sh [clk] c' sh' [.evSet m24] [c.pc]) ∧
    BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' := by
  obtain ⟨d, hdec, hdsz, hdop, hwf⟩ :=
    bioDecode_of_checkBioInsnAt hrel.codeEq (c01TextWords_fit cid) hchk
  have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [pc_and_not1_even hrel.pcEven, hpc]; exact hdec
  have hv : c.regs.get rs = ks.data.regs.get rs := (hrel.regsEq rs hrs).symm
  have hpc' : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      c.pc + BitVec.ofNat 32 sz := by rw [hdsz]; exact nextPc_add_even hrel.pcEven hsz
  have hev' := add_even_bit0 hrel.pcEven hsz
  refine ⟨fun clk => ?_,
    { notTrapped := hrel.notTrapped, noPending := hrel.noPending, pcEq := rfl, pcEven := hev'
      regsEq := hrel.regsEq, memEq := hrel.memEq, memDom := hrel.memDom
      codeEq := hrel.codeEq, codeDisj := hrel.codeDisj
      x26Eq := hrel.x26Eq, x27Eq := hrel.x27Eq }⟩
  have h := coreIoExec_cmv_deviceWrite clk hrel.notTrapped hrel.noPending hdec' hwf hdop hrs
    (Or.inr (Or.inl rfl))
  simpa only [hpc', hv] using h

/-- 1-step `CoreIoExec` + `BioKrakenRelScratch` rule for `mv x29, rs` (`evClr`). -/
theorem step_evClr {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {rs : Reg} {h0 sz : Nat}
    (hrel : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks)
    (hpc : c.pc = BitVec.ofNat 32 (2 * h0)) (hsz : sz % 2 = 0)
    (hchk : checkBioInsnAt (c01TextWords cid) h0 sz (.ADD .x29 .x0 rs) = true)
    (hrs : rs.toNat < 16) :
    let m24 := (ks.data.regs.get rs).extractLsb' 0 24
    let pc' := c.pc + BitVec.ofNat 32 sz
    let c' := { c with pc := pc' }
    let sh' := { sh with eventBits := sh.eventBits &&& ~~~m24 }
    let ks' := { ks with pc := Int64.ofBitVec (pc'.zeroExtend 64) }
    (∀ clk : BitVec 30, CoreIoExec cid c sh [clk] c' sh' [.evClr m24] [c.pc]) ∧
    BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' := by
  obtain ⟨d, hdec, hdsz, hdop, hwf⟩ :=
    bioDecode_of_checkBioInsnAt hrel.codeEq (c01TextWords_fit cid) hchk
  have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [pc_and_not1_even hrel.pcEven, hpc]; exact hdec
  have hv : c.regs.get rs = ks.data.regs.get rs := (hrel.regsEq rs hrs).symm
  have hpc' : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      c.pc + BitVec.ofNat 32 sz := by rw [hdsz]; exact nextPc_add_even hrel.pcEven hsz
  have hev' := add_even_bit0 hrel.pcEven hsz
  refine ⟨fun clk => ?_,
    { notTrapped := hrel.notTrapped, noPending := hrel.noPending, pcEq := rfl, pcEven := hev'
      regsEq := hrel.regsEq, memEq := hrel.memEq, memDom := hrel.memDom
      codeEq := hrel.codeEq, codeDisj := hrel.codeDisj
      x26Eq := hrel.x26Eq, x27Eq := hrel.x27Eq }⟩
  have h := coreIoExec_cmv_deviceWrite clk hrel.notTrapped hrel.noPending hdec' hwf hdop hrs
    (Or.inr (Or.inr rfl))
  simpa only [hpc', hv] using h

private theorem bioRegs_get_set_eq' (regs : BioRegs) (r : Reg) (hr0 : r ≠ .x0) (hr16 : r.toNat < 16)
    (v : BitVec 32) : (regs.set r v).get r = v := by
  cases r <;> first | exact absurd hr0 (by decide) | exact absurd hr16 (by decide) | rfl

private theorem bioRegs_get_set_ne' (regs : BioRegs) {r₁ r₂ : Reg} (hne : r₁ ≠ r₂)
    (v : BitVec 32) : (regs.set r₁ v).get r₂ = regs.get r₂ := by
  cases r₁ <;> cases r₂ <;> first | exact absurd rfl hne | rfl

private theorem bioKrakenRelScratch_setReg16 {cid : CoreId} {img : ByteArray} {base : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {pc' v : BitVec 32} {rd : Reg}
    (hrel : BioKrakenRelScratch cid img base c sh ks)
    (hev' : pc'.getLsbD 0 = false) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    BioKrakenRelScratch cid img base { c with pc := pc', regs := c.regs.set rd v } sh
      { data := { ks.data with regs := ks.data.regs.set rd v }
        pc := Int64.ofBitVec (pc'.zeroExtend 64) } :=
  { notTrapped := hrel.notTrapped, noPending := hrel.noPending, pcEq := rfl, pcEven := hev'
    regsEq := fun r hr => by
      by_cases hre : r = rd
      · subst hre
        rw [RegFile.get_set_same _ hrd0, bioRegs_get_set_eq' _ _ hrd0 hrd16]
      · rw [RegFile.get_set_of_ne _ (Ne.symm hre), bioRegs_get_set_ne' _ (Ne.symm hre)]
        exact hrel.regsEq r hr
    memEq := hrel.memEq, memDom := hrel.memDom, codeEq := hrel.codeEq, codeDisj := hrel.codeDisj
    x26Eq := by
      rw [RegFile.get_set_of_ne _ (fun h => by subst h; exact absurd hrd16 (by decide))]
      exact hrel.x26Eq
    x27Eq := by
      rw [RegFile.get_set_of_ne _ (fun h => by subst h; exact absurd hrd16 (by decide))]
      exact hrel.x27Eq }

/-- 1-step `CoreIoExec` + `BioKrakenRelScratch` rule for `mv rd, x30` (`evWait`). -/
theorem step_evWait {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {rd : Reg} {h0 sz : Nat}
    (hrel : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks)
    (hpc : c.pc = BitVec.ofNat 32 (2 * h0)) (hsz : sz % 2 = 0)
    (hchk : checkBioInsnAt (c01TextWords cid) h0 sz (.ADD rd .x0 .x30) = true)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hready : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    let v := sh.aggregatedEvents
    let pc' := c.pc + BitVec.ofNat 32 sz
    let c' := { c with pc := pc', regs := c.regs.set rd v }
    let ks' := { data := { ks.data with regs := ks.data.regs.set rd v }
                 pc := Int64.ofBitVec (pc'.zeroExtend 64) }
    (∀ clk : BitVec 30, CoreIoExec cid c sh [clk] c' sh [.evWait c.eventMask v] [c.pc]) ∧
    BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh ks' := by
  obtain ⟨d, hdec, hdsz, hdop, hwf⟩ :=
    bioDecode_of_checkBioInsnAt hrel.codeEq (c01TextWords_fit cid) hchk
  have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [pc_and_not1_even hrel.pcEven, hpc]; exact hdec
  have hpc' : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      c.pc + BitVec.ofNat 32 sz := by rw [hdsz]; exact nextPc_add_even hrel.pcEven hsz
  have hev' := add_even_bit0 hrel.pcEven hsz
  refine ⟨fun clk => ?_, bioKrakenRelScratch_setReg16 hrel hev' hrd0 hrd16⟩
  have h := coreIoExec_cmv_evWait clk hrel.notTrapped hrel.noPending hdec' hwf hdop
    hrd0 hrd16 hready
  simpa only [hpc'] using h

/-- 1-step `CoreIoExec` + `BioKrakenRelScratch` rule for `mv rd, x31` (`clkRead`). -/
theorem step_clkRead {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {rd : Reg} {h0 sz : Nat} (clk : BitVec 30)
    (hrel : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks)
    (hpc : c.pc = BitVec.ofNat 32 (2 * h0)) (hsz : sz % 2 = 0)
    (hchk : checkBioInsnAt (c01TextWords cid) h0 sz (.ADD rd .x0 .x31) = true)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let clkId := (BitVec.ofNat 2 cid.val) ++ clk
    let pc' := c.pc + BitVec.ofNat 32 sz
    let c' := { c with pc := pc', regs := c.regs.set rd clkId }
    let ks' := { data := { ks.data with regs := ks.data.regs.set rd clkId }
                 pc := Int64.ofBitVec (pc'.zeroExtend 64) }
    CoreIoExec cid c sh [clk] c' sh [.clkRead clkId] [c.pc] ∧
    BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh ks' := by
  obtain ⟨d, hdec, hdsz, hdop, hwf⟩ :=
    bioDecode_of_checkBioInsnAt hrel.codeEq (c01TextWords_fit cid) hchk
  have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [pc_and_not1_even hrel.pcEven, hpc]; exact hdec
  have hpc' : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      c.pc + BitVec.ofNat 32 sz := by rw [hdsz]; exact nextPc_add_even hrel.pcEven hsz
  have hev' := add_even_bit0 hrel.pcEven hsz
  refine ⟨?_, bioKrakenRelScratch_setReg16 hrel hev' hrd0 hrd16⟩
  have h := coreIoExec_cmv_clkRead clk hrel.notTrapped hrel.noPending hdec' hwf hdop hrd0 hrd16
  simpa only [hpc'] using h

private theorem sep_u32_loadInt {dm : Mem 32} {addr v : BitVec 32} {R : Mem 32 → Prop}
    (hsep : dm =⋆ Eq ((UInt32.ofBitVec v).At addr) ⋆ R)
    (hal : isAligned .W32 addr = true) :
    ∃ i : Int, Mem.loadInt dm addr 4 = some i ∧ BitVec.ofInt 32 i = v := by
  let d : MachineData 32 := { regs := BioRegs.toRegFile {}, dmem := dm, csrs := {} }
  let ret : BitVec 32 → MachineData 32 → Effects 32 :=
    fun w d' => Effects.done { data := d', pc := Int64.ofBitVec (w.zeroExtend 64) }
  let post : MachineState 32 → Prop := fun st => st.pc = Int64.ofBitVec (v.zeroExtend 64)
  have h1 := load_all_u32_sep (d := d) (v := UInt32.ofBitVec v) (ret := ret) (post := post) hsep hal
  have h2 : (MachineData.load d addr .W32 ret).All post := by rw [h1]; exact rfl
  unfold MachineData.load at h2
  dsimp only [MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits] at h2
  simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Kraken.Effects.All_require_read_access] at h2
  have h32 : ∀ a : BitVec 32, (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a :=
    fun a => by apply BitVec.eq_of_toNat_eq; have := a.isLt; simp [Int64.toBitVec_ofBitVec,
      BitVec.zeroExtend]
  cases hld : Mem.loadInt dm addr 4 with
  | none =>
    rw [hld] at h2
    exact False.elim h2
  | some i =>
    rw [hld] at h2
    dsimp only [Effects.All, ret, post] at h2
    have hv := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h2
    rw [h32, h32] at hv
    exact ⟨i, rfl, hv⟩

private theorem mem_loadInt_4_bytes {dm : Mem 32} {addr : BitVec 32} {i : Int}
    (h : Mem.loadInt dm addr 4 = some i) :
    ∃ b0 b1 b2 b3 : UInt8,
      dm.get? addr = some b0 ∧ dm.get? (addr + 1#32) = some b1 ∧
      dm.get? (addr + 2#32) = some b2 ∧ dm.get? (addr + 3#32) = some b3 ∧
      i = Int.ofBytes [b0, b1, b2, b3] := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h
  simp only [List.range, List.range.loop, List.map, List.mapM, List.mapM.loop, id_eq,
    BitVec.add_zero, Option.bind_eq_bind, Option.map_eq_some_iff] at h
  rcases h with ⟨bs, hbs, rfl⟩
  cases h0 : dm.get? addr with
  | none => rw [h0] at hbs; cases hbs
  | some b0 =>
    rw [h0] at hbs; simp only [Option.bind_some] at hbs
    cases h1 : dm.get? (addr + 1#32) with
    | none => rw [h1] at hbs; cases hbs
    | some b1 =>
      rw [h1] at hbs; simp only [Option.bind_some] at hbs
      cases h2 : dm.get? (addr + 2#32) with
      | none => rw [h2] at hbs; cases hbs
      | some b2 =>
        rw [h2] at hbs; simp only [Option.bind_some] at hbs
        cases h3 : dm.get? (addr + 3#32) with
        | none => rw [h3] at hbs; cases hbs
        | some b3 =>
          rw [h3] at hbs; simp only [Option.bind_some, Option.pure_def, List.reverse_cons,
            List.reverse_nil, List.nil_append, List.cons_append, Option.some.injEq] at hbs
          subst hbs; exact ⟨b0, b1, b2, b3, rfl, rfl, rfl, rfl, rfl⟩

private theorem bioReadWord32_of_sep {cid : CoreId} {sh : BioSharedState}
    {dm : Mem 32} {addr v : BitVec 32} {R : Mem 32 → Prop}
    (hmemEq : bioMemAgrees cid sh dm)
    (hsep : dm =⋆ Eq ((UInt32.ofBitVec v).At addr) ⋆ R)
    (hal : isAligned .W32 addr = true) :
    bioReadWord32 cid sh addr = v := by
  have hal2 : addr.toNat % 4 = 0 := by
    unfold isAligned at hal; simp only [beq_iff_eq] at hal; wnf_omega
  have hw : ∀ k, k < 4 → bioReadWord32 cid sh (addr + BitVec.ofNat 32 k) =
      bioReadWord32 cid sh addr := fun k hk => by
    unfold bioReadWord32 routeAddr
    rw [show (addr + BitVec.ofNat 32 k) &&& ~~~3#32 = addr &&& ~~~3#32 by wnf_omega]
  have hrb : ∀ k, k < 4 → bioReadByte cid sh (addr + BitVec.ofNat 32 k) =
      (bioReadWord32 cid sh addr).extractLsb' (8 * k) 8 := fun k hk => by
    unfold bioReadByte
    rw [hw k hk]
    have hlow : ((addr + BitVec.ofNat 32 k).extractLsb' 0 2).toNat = k := by
      have := addr.isLt
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
      omega
    rw [hlow]
    match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  obtain ⟨i, hld, hbv⟩ := sep_u32_loadInt hsep hal
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl⟩ := mem_loadInt_4_bytes hld
  have he0 := hmemEq addr b0 hb0
  rw [show addr = addr + BitVec.ofNat 32 0 by simp, hrb 0 (by decide)] at he0
  have he1 := hmemEq (addr + 1#32) b1 hb1; rw [hrb 1 (by decide)] at he1
  have he2 := hmemEq (addr + 2#32) b2 hb2; rw [hrb 2 (by decide)] at he2
  have he3 := hmemEq (addr + 3#32) b3 hb3; rw [hrb 3 (by decide)] at he3
  rw [← hbv]
  have hof : BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3]) =
      b3.toBitVec ++ (b2.toBitVec ++ (b1.toBitVec ++ b0.toBitVec)) := by
    change BitVec.ofInt 32 (((((0 : Int) * 256 + b3.toBitVec.toNat) * 256 + b2.toBitVec.toNat) *
      256 + b1.toBitVec.toNat) * 256 + b0.toBitVec.toNat) = _
    wnf_omega
  rw [hof, ← he0, ← he1, ← he2, ← he3]
  wnf_omega

/-- 1-step `CoreIoExec` + `BioKrakenRelScratch` rule for `lw x(16+fid), imm(base)`. -/
theorem step_lw_pushFifo {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {fid : FifoId} {base : Reg} {imm : Int64} {h0 sz : Nat}
    {v : BitVec 32} {R : Mem 32 → Prop}
    (hrel : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks)
    (hpc : c.pc = BitVec.ofNat 32 (2 * h0)) (hsz : sz % 2 = 0)
    (hchk : checkBioInsnAt (c01TextWords cid) h0 sz (.LW (fifoReg fid) ⟨base, .int64 imm⟩) = true)
    (hbase : base.toNat < 16) (hw : (sh.fifos.get fid).writable = true)
    (hal : isAligned .W32 (ks.data.regs.get base + imm.toBitVec.setWidth 32) = true)
    (hmem : ks.data.dmem =⋆ Eq ((UInt32.ofBitVec v).At
      (ks.data.regs.get base + imm.toBitVec.setWidth 32)) ⋆ R) :
    let pc' := c.pc + BitVec.ofNat 32 sz
    let c' := { c with pc := pc' }
    let sh' := { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
    let ks' := { ks with pc := Int64.ofBitVec (pc'.zeroExtend 64) }
    (∀ clk : BitVec 30, CoreIoExec cid c sh [clk] c' sh' [.fifoPush fid v] [c.pc]) ∧
    BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' := by
  obtain ⟨d, hdec, hdsz, hdop, hwf⟩ :=
    bioDecode_of_checkBioInsnAt hrel.codeEq (c01TextWords_fit cid) hchk
  have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [pc_and_not1_even hrel.pcEven, hpc]; exact hdec
  have hbEq : c.regs.get base = ks.data.regs.get base := (hrel.regsEq base hbase).symm
  have hvEq : bioReadWord32 cid sh (ks.data.regs.get base + imm.toBitVec.setWidth 32) = v :=
    bioReadWord32_of_sep hrel.memEq hmem hal
  have hpc' : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      c.pc + BitVec.ofNat 32 sz := by rw [hdsz]; exact nextPc_add_even hrel.pcEven hsz
  have hev' := add_even_bit0 hrel.pcEven hsz
  refine ⟨fun clk => ?_, bioKrakenRelScratch_update_fifo_pc hrel hev'⟩
  have h := coreIoExec_lw_pushFifo clk hrel.notTrapped hrel.noPending hdec' hwf hdop
    hbase hw (hbEq ▸ hal)
  simpa only [hpc', hbEq, hvEq] using h

private theorem toBytes4_eq_extract (v : BitVec 32) :
    Int.toBytes 4 v.toInt =
      [UInt8.ofBitVec (v.extractLsb' 0 8), UInt8.ofBitVec (v.extractLsb' 8 8),
       UInt8.ofBitVec (v.extractLsb' 16 8), UInt8.ofBitVec (v.extractLsb' 24 8)] := by
  have hnat : v.toInt.take 32 = (v.toNat : Int) := by
    have hlt := v.isLt; unfold Int.take; rw [BitVec.toInt_eq_toNat_bmod]
    have hb : (v.toNat : Int).bmod (2 ^ 32) % (2 : Int) ^ 32 = (v.toNat : Int) % (2 : Int) ^ 32 :=
      by
      rw [Int.bmod_def]; split <;> simp
    rw [hb, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)]
  have hlen : (Int.toBytes 4 v.toInt).length = 4 := Int.toBytes_length 4 v.toInt
  have hof := ofBytes_toBytes 4 v.toInt
  rw [show 8 * 4 = 32 from rfl, hnat] at hof
  match hbs : Int.toBytes 4 v.toInt, hlen with
  | [c0, c1, c2, c3], _ =>
    rw [hbs] at hof
    change (((((0 : Int) * 256 + c3.toBitVec.toNat) * 256 + c2.toBitVec.toNat) *
      256 + c1.toBitVec.toNat) * 256 + c0.toBitVec.toNat) = (v.toNat : Int) at hof
    have hc0 := c0.toBitVec.isLt; have hc1 := c1.toBitVec.isLt
    have hc2 := c2.toBitVec.isLt; have hc3 := c3.toBitVec.isLt
    have hv : v.toNat = c0.toBitVec.toNat + 256 * (c1.toBitVec.toNat +
        256 * (c2.toBitVec.toNat + 256 * c3.toBitVec.toNat)) := by omega
    have e0 : c0 = UInt8.ofBitVec (v.extractLsb' 0 8) := by
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]; omega
    have e1 : c1 = UInt8.ofBitVec (v.extractLsb' 8 8) := by
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    have e2 : c2 = UInt8.ofBitVec (v.extractLsb' 16 8) := by
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    have e3 : c3 = UInt8.ofBitVec (v.extractLsb' 24 8) := by
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    rw [e0, e1, e2, e3]

private theorem storeInt_domain_eq4 {dm : Mem 32} {addr old : BitVec 32} {R : Mem 32 → Prop}
    (hsep : dm =⋆ Eq ((UInt32.ofBitVec old).At addr) ⋆ R)
    (hal : isAligned .W32 addr = true) (v : BitVec 32) :
    ∀ a : BitVec 32, a ∈ Mem.storeInt dm addr 4 v.toInt ↔ a ∈ dm := by
  obtain ⟨_, hld, _⟩ := sep_u32_loadInt hsep hal
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, _⟩ := mem_loadInt_4_bytes hld
  have hm0 : addr ∈ dm :=
    Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [← Std.ExtHashMap.get?_eq_getElem?, hb0]; rfl)
  have hm1 : addr + 1#32 ∈ dm :=
    Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [← Std.ExtHashMap.get?_eq_getElem?, hb1]; rfl)
  have hm2 : addr + 2#32 ∈ dm :=
    Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [← Std.ExtHashMap.get?_eq_getElem?, hb2]; rfl)
  have hm3 : addr + 3#32 ∈ dm :=
    Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [← Std.ExtHashMap.get?_eq_getElem?, hb3]; rfl)
  intro a
  rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def,
    Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, mem_At_iff, Int.toBytes_length]
  constructor
  · rintro (hm | ⟨k, hk, rfl⟩)
    · exact hm
    · match k, hk with
      | 0, _ => simpa using hm0
      | 1, _ => exact hm1
      | 2, _ => exact hm2
      | 3, _ => exact hm3
  · exact Or.inl

private theorem addr_sub_lt4_props {addr a : BitVec 32}
    (hloc : addr.toNat < 0x1000) (hal : addr.toNat % 4 = 0) (hlt4 : (a - addr).toNat < 4) :
    a.toNat < 0x1000 ∧
    (a &&& ~~~3#32).extractLsb' 2 10 = (addr &&& ~~~3#32).extractLsb' 2 10 ∧
    (a.extractLsb' 0 2).toNat = (a - addr).toNat := by
  have ha := a.isLt; have hadd := addr.isLt
  have hsub : (a - addr).toNat = (2 ^ 32 - addr.toNat + a.toNat) % 2 ^ 32 := BitVec.toNat_sub a addr
  have haEq : a.toNat = addr.toNat + (a - addr).toNat := by omega
  refine ⟨by omega, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    have h1 : (a &&& ~~~3#32).toNat = a.toNat - a.toNat % 4 := by wnf_omega
    have h2 : (addr &&& ~~~3#32).toNat = addr.toNat := by wnf_omega
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1, h2]
    omega
  · simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]; omega

private theorem addr_same_word_lt4 {addr a : BitVec 32}
    (hlocA : a.toNat < 0x1000) (hloc : addr.toNat < 0x1000) (hal : addr.toNat % 4 = 0)
    (heq : (a &&& ~~~3#32).extractLsb' 2 10 = (addr &&& ~~~3#32).extractLsb' 2 10) :
    (a - addr).toNat < 4 := by
  wnf_omega

private theorem localRam_top4_eq_zero {x : BitVec 32} (hx : x.toNat < 0x1000) :
    ((x &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true := by
  have h1 : (x &&& ~~~3#32).toNat < 0x1000 := by wnf_omega
  simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat]; omega

/-- 1-step `CoreIoExec` + `BioKrakenRelScratch` rule for `sw x(16+fid), imm(base)` into local
SRAM `[0, 0x1000)`. -/
theorem step_sw_popFifo {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {fid : FifoId} {base : Reg} {imm : Int64} {h0 sz : Nat}
    {v old : BitVec 32} {rest : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks)
    (hpc : c.pc = BitVec.ofNat 32 (2 * h0)) (hsz : sz % 2 = 0)
    (hchk : checkBioInsnAt (c01TextWords cid) h0 sz (.SW (fifoReg fid) ⟨base, .int64 imm⟩) = true)
    (hbase : base.toNat < 16)
    (hent : (sh.fifos.get fid).entries = v :: rest)
    (hal : isAligned .W32 (ks.data.regs.get base + imm.toBitVec.setWidth 32) = true)
    (hloc : (ks.data.regs.get base + imm.toBitVec.setWidth 32).toNat < 0x1000)
    (hmem : ks.data.dmem =⋆ Eq ((UInt32.ofBitVec old).At
      (ks.data.regs.get base + imm.toBitVec.setWidth 32)) ⋆ R) :
    let addr := ks.data.regs.get base + imm.toBitVec.setWidth 32
    let pc' := c.pc + BitVec.ofNat 32 sz
    let c' := { c with pc := pc' }
    let shPop := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    let sh' := bioWriteWord32 cid shPop addr v
    let dm' := Mem.storeInt ks.data.dmem addr 4 v.toInt
    let ks' := { data := { ks.data with dmem := dm' }
                 pc := Int64.ofBitVec (pc'.zeroExtend 64) }
    (∀ clk : BitVec 30, CoreIoExec cid c sh [clk] c' sh' [.fifoPop fid v] [c.pc]) ∧
    BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
    (ks'.data.dmem =⋆ Eq ((UInt32.ofBitVec v).At addr) ⋆ R) ∧
    (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks.data.dmem) := by
  obtain ⟨d, hdec, hdsz, hdop, hwf⟩ :=
    bioDecode_of_checkBioInsnAt hrel.codeEq (c01TextWords_fit cid) hchk
  have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [pc_and_not1_even hrel.pcEven, hpc]; exact hdec
  have hbEq : c.regs.get base = ks.data.regs.get base := (hrel.regsEq base hbase).symm
  have hpc' : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      c.pc + BitVec.ofNat 32 sz := by rw [hdsz]; exact nextPc_add_even hrel.pcEven hsz
  have hev' := add_even_bit0 hrel.pcEven hsz
  let addr := ks.data.regs.get base + imm.toBitVec.setWidth 32
  let shPop := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
  let sh' := bioWriteWord32 cid shPop addr v
  have hdom : ∀ a, a ∈ Mem.storeInt ks.data.dmem addr 4 v.toInt ↔ a ∈ ks.data.dmem :=
    storeInt_domain_eq4 hmem hal v
  have hal2 : addr.toNat % 4 = 0 := by
    unfold isAligned at hal; simp only [beq_iff_eq] at hal
    have h0 : (addr.extractLsb' 0 2).toNat = 0 := by rw [hal]; rfl
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero] at h0; omega
  have hlocAddr : addr.toNat < 0x1000 := hloc
  have hrouteLocal : ∀ (x : BitVec 32), x.toNat < 0x1000 →
      routeAddr sh.filter x = .localRam ((x &&& ~~~3#32).extractLsb' 2 10) := fun x hx => by
    unfold routeAddr; dsimp only; rw [localRam_top4_eq_zero hx]; rfl
  have hrouteAddr := hrouteLocal addr hlocAddr
  have hfltEq : sh'.filter = sh.filter := by
    change (bioWriteMasked cid shPop addr v 0b1111#4).filter = sh.filter
    unfold bioWriteMasked
    rw [show routeAddr shPop.filter addr = routeAddr sh.filter addr from rfl, hrouteAddr]
  have hreadSh' : ∀ a : BitVec 32, isFlatBioAddr sh.filter a →
      bioReadByte cid sh' a =
        if (a - addr).toNat < 4 then v.extractLsb' (8 * (a - addr).toNat) 8
        else bioReadByte cid sh a := by
    intro a hfa
    change bioReadByte cid (bioWriteMasked cid shPop addr v 0b1111#4) a = _
    unfold bioWriteMasked bioReadByte bioReadWord32
    rw [show routeAddr shPop.filter addr = routeAddr sh.filter addr from rfl, hrouteAddr]
    dsimp only
    cases hra : routeAddr sh.filter a with
    | localRam widx =>
      have himem : (shPop.imems.set cid ((shPop.imems.get cid).writeMasked
          ((addr &&& ~~~3#32).extractLsb' 2 10) v 0b1111#4)).get cid =
          (sh.imems.get cid).writeMasked ((addr &&& ~~~3#32).extractLsb' 2 10) v 0b1111#4 := by
        simp [shPop, Vec4.get_set_same]
      rw [himem]
      by_cases hlt4 : (a - addr).toNat < 4
      · simp only [hlt4, ↓reduceIte]
        have ⟨haLoc, hwEq0, hlane⟩ := addr_sub_lt4_props hlocAddr hal2 hlt4
        have hwEq : widx = (addr &&& ~~~3#32).extractLsb' 2 10 := by
          have := hrouteLocal a haLoc; rw [this] at hra; cases hra; exact hwEq0
        rw [hwEq]
        have hwm : ((sh.imems.get cid).writeMasked ((addr &&&
          ~~~3#32).extractLsb' 2 10) v 0b1111#4).readWord
            ((addr &&& ~~~3#32).extractLsb' 2 10) = v := by
          have h1 : ∀ (m : WordMem 10) (k : BitVec 10),
              (m.writeMasked k v 0b1111#4).readWord k = v := fun m k => by
            simp only [WordMem.writeMasked, WordMem.writeWord, WordMem.readWord,
              show (0b1111#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
              List.lookup, beq_self_eq_true, mergeWordMask,
              show (0b1111#4 : BitVec 4).getLsbD 0 = true from rfl,
              show (0b1111#4 : BitVec 4).getLsbD 1 = true from rfl,
              show (0b1111#4 : BitVec 4).getLsbD 2 = true from rfl,
              show (0b1111#4 : BitVec 4).getLsbD 3 = true from rfl]
            wnf_omega
          exact h1 _ _
        rw [hwm, hlane]
        match (a - addr).toNat, hlt4 with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      · simp only [hlt4, ↓reduceIte]
        have hwNe : widx ≠ (addr &&& ~~~3#32).extractLsb' 2 10 := by
          intro heq
          have haLoc : a.toNat < 0x1000 := by
            rcases hfa with hlt | hperi | hmem'
            · exact hlt
            · rw [hra] at hperi; exact nomatch hperi
            · rw [hra] at hmem'; exact nomatch hmem'
          have := hrouteLocal a haLoc; rw [this] at hra; cases hra
          exact hlt4 (addr_same_word_lt4 haLoc hlocAddr hal2 heq)
        have hwm : ((sh.imems.get cid).writeMasked ((addr &&&
          ~~~3#32).extractLsb' 2 10) v 0b1111#4).readWord widx =
            (sh.imems.get cid).readWord widx := by
          simp only [WordMem.writeMasked, WordMem.writeWord, WordMem.readWord,
            show (0b1111#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            List.lookup, beq_eq_false_iff_ne.mpr hwNe]
        rw [hwm]
    | bdmaPeri _ _ | bdmaMem _ _ | bdmaUnmapped =>
      have hge4 : ¬((a - addr).toNat < 4) := by
        intro hlt4
        have haLoc := (addr_sub_lt4_props hlocAddr hal2 hlt4).1
        have hlocEq := hrouteLocal a haLoc
        rw [hra] at hlocEq
        exact nomatch hlocEq
      simp only [hge4, ↓reduceIte]
      try rfl
  refine ⟨fun clk => ?_, ?_, storeInt_sep_u32 hmem v, hdom⟩
  · have h := coreIoExec_sw_popFifo clk hrel.notTrapped hrel.noPending hdec' hwf hdop
      hbase hent (hbEq ▸ hal) (hbEq ▸ hloc)
    simpa only [hpc', hbEq] using h
  · refine
      { notTrapped := hrel.notTrapped, noPending := hrel.noPending, pcEq := rfl, pcEven := hev'
        regsEq := hrel.regsEq, x26Eq := hrel.x26Eq, x27Eq := hrel.x27Eq
        memDom := fun a ha => by rw [hfltEq]; exact hrel.memDom a ((hdom a).mp ha)
        codeDisj := fun a ha => hrel.codeDisj a ((hdom a).mp ha)
        memEq := fun a b hg => ?_
        codeEq := ⟨hrel.codeEq.1, fun off hoff => by rw [hfltEq]; exact hrel.codeEq.2.1 off hoff,
          fun off hoff => ?_⟩ }
    · have hfa := hrel.memDom a ((hdom a).mp
        (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr
          (by rw [← Std.ExtHashMap.get?_eq_getElem?, hg]; rfl)))
      rw [hreadSh' a hfa]
      change (Mem.storeInt ks.data.dmem addr 4 v.toInt).get? a = some b at hg
      rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def,
        Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
        Std.ExtHashMap.getElem?_union,
        get?_At (Int.toBytes 4 v.toInt) addr a (by rw [Int.toBytes_length]; decide),
        ← Std.ExtHashMap.get?_eq_getElem?, toBytes4_eq_extract] at hg
      by_cases hlt4 : (a - addr).toNat < 4
      · simp only [hlt4, ↓reduceIte]
        match hsub : (a - addr).toNat, hlt4 with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          rw [hsub] at hg
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.or,
            Option.some.injEq] at hg
          subst hg; rfl
      · simp only [hlt4, ↓reduceIte]
        rw [List.getElem?_eq_none (by
          simp only [List.length_cons,
          List.length_nil]; exact Nat.le_of_not_lt hlt4)] at hg
        simp only [Option.or] at hg
        exact hrel.memEq a b hg
    · rw [hreadSh' _ (hrel.codeEq.2.1 off hoff)]
      have hge4 : ¬(((0#32 + BitVec.ofNat 32 off) - addr).toNat < 4) := by
        intro hlt4
        obtain ⟨_, hld, _⟩ := sep_u32_loadInt hmem hal
        obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, _⟩ := mem_loadInt_4_bytes hld
        have hmemA : (0#32 + BitVec.ofNat 32 off) ∈ ks.data.dmem := by
          match hsub : ((0#32 + BitVec.ofNat 32 off) - addr).toNat, hlt4 with
          | 0, _ =>
            rw [show (0#32 + BitVec.ofNat 32 off) = addr by wnf_omega]
            exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by
              rw [← Std.ExtHashMap.get?_eq_getElem?, hb0]; rfl)
          | 1, _ =>
            rw [show (0#32 + BitVec.ofNat 32 off) = addr + 1#32 by wnf_omega]
            exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by
              rw [← Std.ExtHashMap.get?_eq_getElem?, hb1]; rfl)
          | 2, _ =>
            rw [show (0#32 + BitVec.ofNat 32 off) = addr + 2#32 by wnf_omega]
            exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by
              rw [← Std.ExtHashMap.get?_eq_getElem?, hb2]; rfl)
          | 3, _ =>
            rw [show (0#32 + BitVec.ofNat 32 off) = addr + 3#32 by wnf_omega]
            exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by
              rw [← Std.ExtHashMap.get?_eq_getElem?, hb3]; rfl)
        exact hrel.codeDisj _ hmemA ⟨by simp, by
          have := hrel.codeEq.1
          rw [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          simpa using hoff⟩
      simp only [hge4, ↓reduceIte]
      exact hrel.codeEq.2.2 off hoff

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01
