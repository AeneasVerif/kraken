/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.BioSymTreeBase

/-!
# Soundness Predicates & Symbolic Source/Writeback Phases (`KrakenKit.BioSymTree`)

Re-exports all core symbolic state structures from `KrakenKit.BioSymTreeBase` (`SymDag`, `SymVal`,
`RegTree18`, `WordTree4`, `SymIoOp`, `SymObs`, `BioSymState`, `BioBlockResult`) and adds:
1. **Soundness Predicates & Local SRAM / IMEM Fetch Lemmas:** `StackWindowOk`, `SymRegsMatch`,
   `SymMemMatch`, `LocalWindowFrame`, `SymIoReady`, and local SRAM / IMEM framing theorems.
2. **Symbolic Source-Operand Read & Writeback Phases:** `readSymOne`, `readSymTwoOrd`,
   `readSymTwo`, `writeSymRd`, plus their well-formedness and concrete `BioIsa` soundness proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 5b. Local SRAM / IMEM Fetch & Framing Lemmas -/

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

theorem sym_routeAddr_local_of_lt (cfg : FilterConfig) {a : BitVec 32} (h : a.toNat < 0x1000) :
    routeAddr cfg a = .localRam ((a &&& ~~~3#32).extractLsb' 2 10) := by
  have htop : (a &&& ~~~3#32).extractLsb' 28 4 = 0#4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_and,
      BitVec.getLsbD_zero]
    have ha0 : a.getLsbD (28 + i) = false := by
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
      have hpow : 0x1000 ≤ 2 ^ (28 + i) :=
        Nat.le_trans (by decide : 0x1000 ≤ 2 ^ 28) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h hpow)]
      decide
    simp [ha0]
  unfold routeAddr
  dsimp only
  rw [htop]
  rfl

theorem sym_wordIdx_of_lt (a : BitVec 32) (h : a.toNat < 0x1000) :
    (a &&& ~~~3#32).extractLsb' 2 10 = BitVec.ofNat 10 (a.toNat / 4) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlt32 : 2 + i < 32 := by omega
  have h3 : (3#32 : BitVec 32).getLsbD (2 + i) = false := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_false_iff_not]
    have hpow : 4 ≤ 2 ^ (2 + i) :=
      Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.mod_eq_of_lt (by decide : 3 < 2 ^ 32), Nat.div_eq_of_lt (by omega)]
    decide
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_and,
    BitVec.getLsbD_not, hlt32, h3, Bool.not_false, Bool.and_true]
  simp only [BitVec.getLsbD, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a.toNat / 4 < 2 ^ 10), Nat.testBit_eq_decide_div_mod_eq]
  rw [Nat.div_div_eq_div_mul, Nat.pow_add]

theorem sym_bioReadWord32_local (cid : CoreId) (sh : BioSharedState) {a : BitVec 32}
    (h : a.toNat < 0x1000) :
    bioReadWord32 cid sh a = (sh.imems.get cid).readWord (BitVec.ofNat 10 (a.toNat / 4)) := by
  unfold bioReadWord32
  rw [sym_routeAddr_local_of_lt sh.filter h, sym_wordIdx_of_lt a h]

theorem sym_packHalfwordsToWords32_getElem :
    ∀ (hs : List (BitVec 16)) (w : Nat) (hw : w < (packHalfwordsToWords32 hs).length),
      (packHalfwordsToWords32 hs)[w] =
        hs.getD (2 * w + 1) 0#16 ++ hs.getD (2 * w) 0#16
  | [], _, hw => by simp [packHalfwordsToWords32] at hw
  | [lo], w, hw => by
    have hw0 : w = 0 := by
      simp [packHalfwordsToWords32] at hw
      omega
    subst hw0
    rfl
  | lo :: hi :: rest, 0, _ => rfl
  | lo :: hi :: rest, w + 1, hw => by
    have hw' : w < (packHalfwordsToWords32 rest).length := by
      simp [packHalfwordsToWords32] at hw
      omega
    simpa [packHalfwordsToWords32, Nat.mul_succ] using
      sym_packHalfwordsToWords32_getElem rest w hw'

theorem sym_bioFetchHalf_of_imem {cid : CoreId} {img : BioCryptoImage}
    {sh : BioSharedState} {pc : BitVec 32}
    (him : ImemMatchesImage (sh.imems.get cid) img)
    (hfit : 4 * (imemWordsOfImage img).length ≤ 0x1000)
    (heven : pc.toNat % 2 = 0)
    (hidx : pc.toNat / 2 < img.textHalfwords.length) :
    bioFetchHalf cid sh pc = fetchHalfAtImg img pc ∧
    bioFetchHalf cid sh pc = img.textHalfwords[pc.toNat / 2] := by
  have hPackLen : (packHalfwordsToWords32 img.textHalfwords).length =
      (img.textHalfwords.length + 1) / 2 := packHalfwordsToWords32_length img.textHalfwords
  have hImLen : (imemWordsOfImage img).length =
      (img.textHalfwords.length + 1) / 2 + img.rodataWords.length := by
    simp [imemWordsOfImage, hPackLen]
  have hwLtPack : pc.toNat / 4 < (packHalfwordsToWords32 img.textHalfwords).length := by omega
  have hwLtIm : pc.toNat / 4 < (imemWordsOfImage img).length := by omega
  have hpcLt : pc.toNat < 0x1000 := by omega
  have hW := him (pc.toNat / 4) hwLtIm
  have hImEq : (imemWordsOfImage img)[pc.toNat / 4]'hwLtIm =
      (packHalfwordsToWords32 img.textHalfwords)[pc.toNat / 4]'hwLtPack := by
    unfold imemWordsOfImage
    exact List.getElem_append_left hwLtPack
  rw [hImEq, sym_packHalfwordsToWords32_getElem _ _ hwLtPack] at hW
  have hRd : bioReadWord32 cid sh pc =
      img.textHalfwords.getD (2 * (pc.toNat / 4) + 1) 0#16 ++
        img.textHalfwords.getD (2 * (pc.toNat / 4)) 0#16 := by
    rw [sym_bioReadWord32_local cid sh hpcLt, hW]
  have hBit : pc.getLsbD 1 = decide (pc.toNat / 2 % 2 = 1) := by
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_one]
  have hGetD : fetchHalfAtImg img pc = img.textHalfwords[pc.toNat / 2] := by
    unfold fetchHalfAtImg
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rfl
  suffices hEq : bioFetchHalf cid sh pc = fetchHalfAtImg img pc from ⟨hEq, hEq.trans hGetD⟩
  unfold bioFetchHalf bioReadHalf fetchHalfAtImg
  rw [hRd, hBit]
  by_cases hpar : pc.toNat / 2 % 2 = 1
  · have h2 : 2 * (pc.toNat / 4) + 1 = pc.toNat / 2 := by omega
    simp only [hpar, decide_true, ↓reduceIte, h2]
    exact sym_bv32_extract_hi16 _ _
  · have h2 : 2 * (pc.toNat / 4) = pc.toNat / 2 := by omega
    simp only [hpar, decide_false, Bool.false_eq_true, ↓reduceIte, h2]
    exact sym_bv32_extract_lo16 _ _

theorem sym_bioFetchWord32_of_imem {cid : CoreId} {img : BioCryptoImage}
    {sh : BioSharedState} {pc : BitVec 32}
    (him : ImemMatchesImage (sh.imems.get cid) img)
    (hfit : 4 * (imemWordsOfImage img).length ≤ 0x1000)
    (heven : pc.toNat % 2 = 0)
    (hidx1 : pc.toNat / 2 + 1 < img.textHalfwords.length) :
    bioFetchWord32 cid sh pc = fetchWord32AtImg img pc ∧
    bioFetchWord32 cid sh pc =
      img.textHalfwords[pc.toNat / 2 + 1] ++ img.textHalfwords[pc.toNat / 2]'(by omega) := by
  have hImLen : (imemWordsOfImage img).length =
      (img.textHalfwords.length + 1) / 2 + img.rodataWords.length := by
    simp [imemWordsOfImage, packHalfwordsToWords32_length]
  have hpc2Nat : (pc + 2#32).toNat = pc.toNat + 2 := by
    rw [BitVec.toNat_add, show (2#32 : BitVec 32).toNat = 2 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have h0 := sym_bioFetchHalf_of_imem him hfit heven (by omega)
  have h1 := sym_bioFetchHalf_of_imem (pc := pc + 2#32) him hfit (by omega) (by omega)
  have h1Idx : (pc + 2#32).toNat / 2 = pc.toNat / 2 + 1 := by omega
  unfold bioFetchWord32 fetchWord32AtImg
  have h0' : bioReadHalf cid sh pc = fetchHalfAtImg img pc := h0.1
  have h1' : bioReadHalf cid sh (pc + 2#32) = fetchHalfAtImg img (pc + 2#32) := h1.1
  refine ⟨by rw [h1', h0'], ?_⟩
  have h0'' : bioReadHalf cid sh pc = img.textHalfwords[pc.toNat / 2]'(by omega) := h0.2
  have h1'' : bioReadHalf cid sh (pc + 2#32) =
      img.textHalfwords[(pc + 2#32).toNat / 2]'(by omega) := h1.2
  rw [h1'', h0'']
  simp only [h1Idx]

theorem sym_bioWriteWord32_local_props {cid : CoreId} {img : BioCryptoImage}
    {memBase : BitVec 32} {depth nSlots slot : Nat} {sh : BioSharedState} {val : BitVec 32}
    (hwin : StackWindowOk img memBase depth nSlots) (hslot : slot < nSlots) :
    let addr := memBase + BitVec.ofNat 32 (4 * slot)
    let sh' := bioWriteWord32 cid sh addr val
    LocalWindowFrame cid memBase nSlots sh sh' ∧
    SharedCommStateEq sh' sh ∧
    (∀ i < nSlots,
      bioReadWord32 cid sh' (memBase + BitVec.ofNat 32 (4 * i)) =
        if i = slot then val else bioReadWord32 cid sh (memBase + BitVec.ofNat 32 (4 * i))) ∧
    (∀ a : BitVec 32, a.toNat < memBase.toNat →
      bioReadWord32 cid sh' a = bioReadWord32 cid sh a) := by
  rcases hwin with ⟨hAl, hLo, hHi, _⟩
  let addr := memBase + BitVec.ofNat 32 (4 * slot)
  have hAddrNat : addr.toNat = memBase.toNat + 4 * slot := by
    dsimp only [addr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hAddrLt : addr.toNat < 0x1000 := by omega
  have hRt := sym_routeAddr_local_of_lt sh.filter hAddrLt
  have hIdx := sym_wordIdx_of_lt addr hAddrLt
  let im' := (sh.imems.get cid).writeWord (BitVec.ofNat 10 (addr.toNat / 4)) val
  have hMergeAll : ∀ old : BitVec 32, mergeWordMask old val 15#4 = val := fun old => by
    unfold mergeWordMask
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append]
    by_cases h8 : i < 8
    · simp [h8, show i < 24 by omega, show i < 16 by omega]
    · by_cases h16 : i < 16
      · simp [h8, h16, show i < 24 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
      · by_cases h24 : i < 24
        · simp [h16, h24, show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
        · simp [h24, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
  have hShEq : bioWriteWord32 cid sh addr val = { sh with imems := sh.imems.set cid im' } := by
    unfold bioWriteWord32 bioWriteMasked
    rw [hRt, hIdx]
    dsimp only [im', WordMem.writeMasked]
    simp [hMergeAll]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [hShEq], by rw [hShEq], by rw [hShEq],
      fun o ho => hShEq.symm ▸ Vec4.get_set_of_ne _ ho.symm _, fun w hw => ?_⟩
    rw [hShEq]
    dsimp only [im']
    rw [Vec4.get_set_same]
    have hNe : BitVec.ofNat 10 (addr.toNat / 4) ≠ w := fun heq => by
      have hNat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at hNat
      rw [Nat.mod_eq_of_lt (by omega)] at hNat
      omega
    exact WordMem.readWord_writeWord_ne _ hNe _
  · rw [hShEq]
    exact sharedCommStateEq_refl _
  · intro i hi
    have hiNat : (memBase + BitVec.ofNat 32 (4 * i)).toNat = memBase.toNat + 4 * i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hiLt : (memBase + BitVec.ofNat 32 (4 * i)).toNat < 0x1000 := by omega
    rw [sym_bioReadWord32_local cid _ hiLt, sym_bioReadWord32_local cid sh hiLt, hShEq]
    dsimp only [im']
    rw [Vec4.get_set_same]
    by_cases he : i = slot
    · subst he
      rw [WordMem.readWord_writeWord_same]
      simp
    · have hNe : BitVec.ofNat 10 (addr.toNat / 4) ≠
          BitVec.ofNat 10 ((memBase + BitVec.ofNat 32 (4 * i)).toNat / 4) := fun heq => by
        have hNat := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at hNat
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hNat
        omega
      rw [WordMem.readWord_writeWord_ne _ hNe]
      simp [he]
  · intro a ha
    have haLt : a.toNat < 0x1000 := by omega
    rw [sym_bioReadWord32_local cid _ haLt, sym_bioReadWord32_local cid sh haLt, hShEq]
    dsimp only [im']
    rw [Vec4.get_set_same]
    have hNe : BitVec.ofNat 10 (addr.toNat / 4) ≠ BitVec.ofNat 10 (a.toNat / 4) := fun heq => by
      have hNat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at hNat
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hNat
      omega
    exact WordMem.readWord_writeWord_ne _ hNe _

theorem sym_imemMatchesImage_of_frame {cid : CoreId} {img : BioCryptoImage}
    {memBase : BitVec 32} {depth nSlots : Nat} {sh₀ sh₁ : BioSharedState}
    (hwin : StackWindowOk img memBase depth nSlots)
    (hfr : LocalWindowFrame cid memBase nSlots sh₀ sh₁)
    (him : ImemMatchesImage (sh₀.imems.get cid) img) :
    ImemMatchesImage (sh₁.imems.get cid) img := by
  rcases hwin with ⟨hAl, hLo, hHi, _⟩
  intro i hi
  have hwLt : (BitVec.ofNat 10 i).toNat < memBase.toNat / 4 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hfr.2.2.2.2 (BitVec.ofNat 10 i) (Or.inl hwLt)]
  exact him i hi

theorem sym_applyBioIoOps_localWindowFrame (cid : CoreId) (memBase : BitVec 32) (nSlots : Nat)
    (sh : BioSharedState) (ops : List BioIoOp) :
    LocalWindowFrame cid memBase nSlots sh (applyBioIoOps sh ops) ∧
    (applyBioIoOps sh ops).imems = sh.imems ∧
    (applyBioIoOps sh ops).extMem = sh.extMem ∧
    (applyBioIoOps sh ops).filter = sh.filter := by
  induction ops generalizing sh with
  | nil => exact ⟨LocalWindowFrame.refl cid memBase nSlots sh, rfl, rfl, rfl⟩
  | cons op rest ih =>
    have h1 : (applyBioIoOp sh op).imems = sh.imems ∧
        (applyBioIoOp sh op).extMem = sh.extMem ∧
        (applyBioIoOp sh op).filter = sh.filter ∧
        (applyBioIoOp sh op).gpio = sh.gpio := by
      cases op <;> exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨hfrR, himR, hextR, hfltR⟩ := ih (applyBioIoOp sh op)
    refine ⟨?_, himR.trans h1.1, hextR.trans h1.2.1, hfltR.trans h1.2.2.1⟩
    exact LocalWindowFrame.trans
      ⟨h1.2.1, h1.2.2.1, h1.2.2.2, fun o _ => by rw [h1.1], fun w _ => by rw [h1.1]⟩ hfrR

/-! ## 6. Symbolic Source-Operand Read & Writeback Phases (`readSymOne/Two`, `writeSymRd`) -/

/-- Read one allowed source register (`x0..x15, x26, x27` GPR, `x16..x19` FIFO, or `x30` event). -/
noncomputable def readSymOne (dag : SymDag) (nextVar : Nat) (regs : RegTree18) (r : Reg) :
    Option (SymDag × Nat × SymVal × List SymIoOp) :=
  if isSymGpr r then
    some (dag, nextVar, regs.get r, [])
  else match regToFifo? r with
  | some fid =>
    let (dag', idx) := dag.push (.var nextVar)
    some (dag', nextVar + 1, .node idx, [.fifoPop fid nextVar])
  | none =>
    if r = .x30 then
      let (dag', idx) := dag.push (.var nextVar)
      some (dag', nextVar + 1, .node idx, [.evWait (regs.get .x27) nextVar])
    else
      none

/-- Read two non-both-FIFO distinct source registers (`evWait` ordered before FIFO pops). -/
noncomputable def readSymTwoOrd (dag : SymDag) (nextVar : Nat) (regs : RegTree18) (r1 r2 : Reg) :
    Option (SymDag × Nat × SymVal × SymVal × List SymIoOp) :=
  if r2 = .x30 then
    match readSymOne dag nextVar regs r2 with
    | none => none
    | some (d1, nv1, v2, ops2) =>
      match readSymOne d1 nv1 regs r1 with
      | none => none
      | some (d2, nv2, v1, ops1) => some (d2, nv2, v1, v2, ops2 ++ ops1)
  else
    match readSymOne dag nextVar regs r1 with
    | none => none
    | some (d1, nv1, v1, ops1) =>
      match readSymOne d1 nv1 regs r2 with
      | none => none
      | some (d2, nv2, v2, ops2) => some (d2, nv2, v1, v2, ops1 ++ ops2)

/-- Read two allowed source registers matching `stepCoreCleanOp` ordering (`evWait` before FIFO
pops; ascending `fid` order on two distinct FIFOs; single pop/read when `r1 = r2`). -/
noncomputable def readSymTwo (dag : SymDag) (nextVar : Nat) (regs : RegTree18) (r1 r2 : Reg) :
    Option (SymDag × Nat × SymVal × SymVal × List SymIoOp) :=
  if r1 = r2 then
    match readSymOne dag nextVar regs r1 with
    | none => none
    | some (dag', nv', v, ops) => some (dag', nv', v, v, ops)
  else
    match regToFifo? r1, regToFifo? r2 with
    | some f1, some f2 =>
      let (d1, i1) := dag.push (.var nextVar)
      let (d2, i2) := d1.push (.var (nextVar + 1))
      if f1.val < f2.val then
        some (d2, nextVar + 2, .node i1, .node i2,
          [.fifoPop f1 nextVar, .fifoPop f2 (nextVar + 1)])
      else
        some (d2, nextVar + 2, .node i2, .node i1,
          [.fifoPop f2 nextVar, .fifoPop f1 (nextVar + 1)])
    | _, _ => readSymTwoOrd dag nextVar regs r1 r2

/-- Writeback phase for destination register `rd`: strict-CPS `RegTree18.withSet` for GPRs
`x1..x15, x26, x27`, FIFO push for `x16..x19`, event set/clear for `x28`/`x29`, no-op for `x0`. -/
noncomputable def writeSymRd (regs : RegTree18) (rd : Reg) (wbVal : SymVal) :
    Option (RegTree18 × List SymIoOp) :=
  if rd = .x0 then
    some (regs, [])
  else if isSymGpr rd then
    regs.withSet rd wbVal fun regs' => some (regs', [])
  else match regToFifo? rd with
  | some fid => some (regs, [.fifoPush fid wbVal])
  | none =>
    if rd = .x28 then some (regs, [.evSet wbVal])
    else if rd = .x29 then some (regs, [.evClr wbVal])
    else none

theorem sym_bioGprVal_eq_regs {memBase : BitVec 32} {env : Nat → BitVec 32}
    {dag : SymDag} {regs : RegTree18} {c : BioCoreState} {r : Reg}
    (hm : SymRegsMatch memBase env dag regs c) (hgpr : isSymGpr r = true) :
    bioGprVal c (BitVec.ofNat 5 r.toNat) = (regs.get r).eval memBase env dag := by
  by_cases h16 : r.toNat < 16
  · have hEq : bioGprVal c (BitVec.ofNat 5 r.toNat) = c.regs.get r := by
      cases r <;> first | rfl | exact absurd h16 (by decide)
    rw [hEq]
    exact hm.1 r h16
  · cases r <;> first
      | exact absurd (by decide) h16
      | exact hm.2.1
      | exact hm.2.2
      | exact absurd hgpr (by decide)

theorem sym_readBioReg_gpr {cid : CoreId} {memBase : BitVec 32} {env : Nat → BitVec 32}
    {dag : SymDag} {regs : RegTree18} {c : BioCoreState} {sh : BioSharedState}
    {benv : BioCoreEnv} {r : Reg}
    (hm : SymRegsMatch memBase env dag regs c) (hgpr : isSymGpr r = true) :
    readBioReg cid c sh benv r = (regs.get r).eval memBase env dag := by
  by_cases h16 : r.toNat < 16
  · have hEq : readBioReg cid c sh benv r = c.regs.get r := by
      cases r <;> first | rfl | exact absurd h16 (by decide)
    rw [hEq]
    exact hm.1 r h16
  · cases r <;> first
      | exact absurd (by decide) h16
      | exact hm.2.1
      | exact hm.2.2
      | exact absurd hgpr (by decide)

private theorem readBioReg_fifo {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {benv : BioCoreEnv} {r : Reg} {fid : FifoId} (hf : regToFifo? r = some fid) :
    readBioReg cid c sh benv r = (sh.fifos.get fid).peek := by
  cases r with
  | x16 | x17 | x18 | x19 =>
    simp only [regToFifo?, Option.some.injEq] at hf
    subst hf
    rfl
  | _ => cases hf

private theorem regToFifo?_inj {r1 r2 : Reg} {f : FifoId}
    (h1 : regToFifo? r1 = some f) (h2 : regToFifo? r2 = some f) : r1 = r2 := by
  have hf : ∀ r : Reg, regToFifo? r = some f →
      r = match f.val with | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19 := fun r h => by
    cases r with
    | x16 | x17 | x18 | x19 =>
      simp only [regToFifo?, Option.some.injEq] at h
      subst h
      rfl
    | _ => cases h
  exact (hf r1 h1).trans (hf r2 h2).symm

private theorem fin4_cases (f : FifoId) : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by
  rcases f with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))

theorem sym_popMaskedFifos_zero (sh : BioSharedState) : popMaskedFifos sh 0#4 = sh := rfl

private theorem popMaskedFifos_one (sh : BioSharedState) (fid : FifoId) (v : BitVec 32) :
    popMaskedFifos sh (1#4 <<< fid.val) = applyBioIoOp sh (.fifoPop fid v) := by
  have h3 : (3 : FifoId).val = 3 := rfl
  rcases fin4_cases fid with rfl | rfl | rfl | rfl <;>
    simp [popMaskedFifos, applyBioIoOp, Fin.val_zero, Fin.val_one, h3]

private theorem popMaskedFifos_two (sh : BioSharedState) (f1 f2 : FifoId)
    (hlt : f1.val < f2.val) (v1 v2 : BitVec 32) :
    popMaskedFifos sh ((1#4 <<< f1.val) ||| (1#4 <<< f2.val)) =
      applyBioIoOp (applyBioIoOp sh (.fifoPop f1 v1)) (.fifoPop f2 v2) := by
  have h3 : (3 : FifoId).val = 3 := rfl
  rcases fin4_cases f1 with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases f2 with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd hlt (by decide)
    | (unfold popMaskedFifos applyBioIoOp
       simp [Fin.val_zero, Fin.val_one, h3, Vec4.get_set_of_ne])

private theorem firstEmptyFifo_one {sh : BioSharedState} {fid : FifoId}
    (hr : (sh.fifos.get fid).readable = true) :
    firstEmptyFifo sh (1#4 <<< fid.val) = none := by
  have h3 : (3 : FifoId).val = 3 := rfl
  rcases fin4_cases fid with rfl | rfl | rfl | rfl <;>
    simp [firstEmptyFifo, Fin.val_zero, Fin.val_one, h3, hr]

private theorem firstEmptyFifo_two {sh : BioSharedState} {f1 f2 : FifoId}
    (hlt : f1.val < f2.val)
    (hr1 : (sh.fifos.get f1).readable = true)
    (hr2 : (sh.fifos.get f2).readable = true) :
    firstEmptyFifo sh ((1#4 <<< f1.val) ||| (1#4 <<< f2.val)) = none := by
  have h3 : (3 : FifoId).val = 3 := rfl
  rcases fin4_cases f1 with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases f2 with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd hlt (by decide)
    | simp [firstEmptyFifo, Fin.val_zero, Fin.val_one, h3, hr1, hr2]

private theorem applyBioIoOp_fifoPop_comm_get {sh : BioSharedState} {f1 f2 : FifoId}
    (hne : f1 ≠ f2) (v : BitVec 32) :
    ((applyBioIoOp sh (.fifoPop f1 v)).fifos.get f2) = sh.fifos.get f2 :=
  Vec4.get_set_of_ne _ hne _

theorem readSymOne_wf {dag dag' : SymDag} {nv nv' : Nat} {regs : RegTree18}
    {r : Reg} {v : SymVal} {ops : List SymIoOp}
    (hwf : dag.Wf) (hrwf : regs.Wf dag)
    (h : readSymOne dag nv regs r = some (dag', nv', v, ops)) :
    dag.Extends dag' ∧ v.Wf dag' ∧ (∀ op ∈ ops, op.Wf dag') := by
  unfold readSymOne at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨SymDag.extends_refl hwf, hrwf r, fun _ hm => nomatch hm⟩
  · cases hf : regToFifo? r with
    | some fid =>
      rw [hf] at h
      simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨SymDag.extends_push hwf (.var nv), Nat.lt_succ_self _,
        fun op hm => by
          rw [List.mem_singleton.mp hm]
          trivial⟩
    | none =>
      rw [hf] at h
      dsimp only at h
      split at h
      · simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        have hext := SymDag.extends_push hwf (.var nv)
        exact ⟨hext, Nat.lt_succ_self _, fun op hm => by
          rw [List.mem_singleton.mp hm]
          exact SymVal.wf_of_extends hext (hrwf .x27)⟩
      · cases h

private theorem readSymTwoOrd_wf {dag dag' : SymDag} {nv nv' : Nat} {regs : RegTree18}
    {r1 r2 : Reg} {v1 v2 : SymVal} {ops : List SymIoOp}
    (hwf : dag.Wf) (hrwf : regs.Wf dag)
    (h : readSymTwoOrd dag nv regs r1 r2 = some (dag', nv', v1, v2, ops)) :
    dag.Extends dag' ∧ v1.Wf dag' ∧ v2.Wf dag' ∧ (∀ op ∈ ops, op.Wf dag') := by
  unfold readSymTwoOrd at h
  split at h
  · cases h1 : readSymOne dag nv regs r2 with
    | none =>
      rw [h1] at h
      cases h
    | some q1 =>
      rcases q1 with ⟨d1, nv1, w2, o2⟩
      rw [h1] at h
      dsimp only at h
      cases h2 : readSymOne d1 nv1 regs r1 with
      | none =>
        rw [h2] at h
        cases h
      | some q2 =>
        rcases q2 with ⟨d2, nv2, w1, o1⟩
        rw [h2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨he1, hw2, ho2⟩ := readSymOne_wf hwf hrwf h1
        obtain ⟨he2, hw1, ho1⟩ := readSymOne_wf he1.2.1 (RegTree18.wf_of_extends he1 hrwf) h2
        refine ⟨SymDag.extends_trans he1 he2, hw1, SymVal.wf_of_extends he2 hw2,
          fun op hm => (List.mem_append.mp hm).elim
            (fun h => SymIoOp.wf_of_extends he2 (ho2 op h)) (ho1 op)⟩
  · cases h1 : readSymOne dag nv regs r1 with
    | none =>
      rw [h1] at h
      cases h
    | some q1 =>
      rcases q1 with ⟨d1, nv1, w1, o1⟩
      rw [h1] at h
      dsimp only at h
      cases h2 : readSymOne d1 nv1 regs r2 with
      | none =>
        rw [h2] at h
        cases h
      | some q2 =>
        rcases q2 with ⟨d2, nv2, w2, o2⟩
        rw [h2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨he1, hw1, ho1⟩ := readSymOne_wf hwf hrwf h1
        obtain ⟨he2, hw2, ho2⟩ := readSymOne_wf he1.2.1 (RegTree18.wf_of_extends he1 hrwf) h2
        refine ⟨SymDag.extends_trans he1 he2, SymVal.wf_of_extends he2 hw1, hw2,
          fun op hm => (List.mem_append.mp hm).elim
            (fun h => SymIoOp.wf_of_extends he2 (ho1 op h)) (ho2 op)⟩

theorem readSymTwo_wf {dag dag' : SymDag} {nv nv' : Nat} {regs : RegTree18}
    {r1 r2 : Reg} {v1 v2 : SymVal} {ops : List SymIoOp}
    (hwf : dag.Wf) (hrwf : regs.Wf dag)
    (h : readSymTwo dag nv regs r1 r2 = some (dag', nv', v1, v2, ops)) :
    dag.Extends dag' ∧ v1.Wf dag' ∧ v2.Wf dag' ∧ (∀ op ∈ ops, op.Wf dag') := by
  unfold readSymTwo at h
  split at h
  · cases h1 : readSymOne dag nv regs r1 with
    | none =>
      rw [h1] at h
      cases h
    | some q =>
      rcases q with ⟨d1, nv1, v, o1⟩
      rw [h1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨he, hv, ho⟩ := readSymOne_wf hwf hrwf h1
      exact ⟨he, hv, hv, ho⟩
  · cases hf1 : regToFifo? r1 <;> cases hf2 : regToFifo? r2 <;>
      (rw [hf1, hf2] at h
       dsimp only at h)
    case some.some f1 f2 =>
      have he1 := SymDag.extends_push hwf (.var nv)
      have he2 := SymDag.extends_push he1.2.1 (.var (nv + 1))
      have he12 := SymDag.extends_trans he1 he2
      split at h <;>
        (simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
         rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
         refine ⟨he12, ?_, ?_, fun op hm => by
           rcases List.mem_cons.mp hm with rfl | hm2
           · trivial
           · rw [List.mem_singleton.mp hm2]
             trivial⟩)
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_self _
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)
    all_goals exact readSymTwoOrd_wf hwf hrwf h

theorem readSymOne_dagWf {dag dag' : SymDag} {nv nv' : Nat} {regs : RegTree18}
    {r : Reg} {v : SymVal} {ops : List SymIoOp}
    (hwf : dag.Wf) (h : readSymOne dag nv regs r = some (dag', nv', v, ops)) : dag'.Wf := by
  unfold readSymOne at h
  split at h
  · cases h
    exact hwf
  · split at h
    · simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ SymDag.wf_push hwf (.var nv)
    · split at h
      · simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
        exact h.1 ▸ SymDag.wf_push hwf (.var nv)
      · cases h

theorem readSymTwo_dagWf {dag dag' : SymDag} {nv nv' : Nat} {regs : RegTree18}
    {r1 r2 : Reg} {v1 v2 : SymVal} {ops : List SymIoOp}
    (hwf : dag.Wf) (h : readSymTwo dag nv regs r1 r2 = some (dag', nv', v1, v2, ops)) :
    dag'.Wf := by
  have hOrd : ∀ {d d' : SymDag} {n n' : Nat} {x y : SymVal} {os : List SymIoOp},
      d.Wf → readSymTwoOrd d n regs r1 r2 = some (d', n', x, y, os) → d'.Wf := by
    intro d d' n n' x y os hd ho
    unfold readSymTwoOrd at ho
    split at ho
    · split at ho
      · cases ho
      · rename_i d1 n1 _ _ h1
        split at ho
        · cases ho
        · rename_i d2 _ _ _ h2
          cases ho
          exact readSymOne_dagWf (readSymOne_dagWf hd h1) h2
    · split at ho
      · cases ho
      · rename_i d1 n1 _ _ h1
        split at ho
        · cases ho
        · rename_i d2 _ _ _ h2
          cases ho
          exact readSymOne_dagWf (readSymOne_dagWf hd h1) h2
  unfold readSymTwo at h
  split at h
  · split at h
    · cases h
    · rename_i d1 _ _ _ h1
      cases h
      exact readSymOne_dagWf hwf h1
  · split at h
    · have hw2 := SymDag.wf_push (SymDag.wf_push hwf (.var nv)) (.var (nv + 1))
      dsimp only at h
      split at h
      · simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
        exact h.1 ▸ hw2
      · simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
        exact h.1 ▸ hw2
    · exact hOrd hwf h

theorem writeSymRd_wf {dag : SymDag} {regs regs' : RegTree18} {rd : Reg}
    {wbVal : SymVal} {ops : List SymIoOp}
    (hrwf : regs.Wf dag) (hvwf : wbVal.Wf dag)
    (h : writeSymRd regs rd wbVal = some (regs', ops)) :
    regs'.Wf dag ∧ (∀ op ∈ ops, op.Wf dag) := by
  unfold writeSymRd at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hrwf, fun _ hm => nomatch hm⟩
  · split at h
    · rw [RegTree18.withSet_eq] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨RegTree18.wf_set hrwf hvwf, fun _ hm => nomatch hm⟩
    · cases hf : regToFifo? rd with
      | some fid =>
        rw [hf] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨hrwf, fun op hm => by
          rw [List.mem_singleton.mp hm]
          exact hvwf⟩
      | none =>
        rw [hf] at h
        dsimp only at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨hrwf, fun op hm => by
            rw [List.mem_singleton.mp hm]
            exact hvwf⟩
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨hrwf, fun op hm => by
              rw [List.mem_singleton.mp hm]
              exact hvwf⟩
          · cases h

theorem readSymOne_sound {cid : CoreId} {memBase : BitVec 32} {env : Nat → BitVec 32}
    {dag dag' : SymDag} {nv nv' : Nat} {regs : RegTree18} {c : BioCoreState}
    {sh : BioSharedState} {benv : BioCoreEnv} {r : Reg} {v : SymVal} {ops : List SymIoOp}
    (hwf : dag.Wf) (hrwf : regs.Wf dag)
    (hm : SymRegsMatch memBase env dag regs c)
    (h : readSymOne dag nv regs r = some (dag', nv', v, ops))
    (hio : SymIoReady memBase env dag' sh ops) :
    let m : BitVec 4 := match regToFifo? r with | some fid => 1#4 <<< fid.val | none => 0#4
    firstEmptyFifo sh m = none ∧
    ((r == .x30) = true → c.eventMask ≠ 0#32 → (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) ∧
    readBioReg cid c sh benv r = v.eval memBase env dag' ∧
    popMaskedFifos sh m = applyBioIoOps sh (ops.map (SymIoOp.eval memBase env dag')) := by
  unfold readSymOne at h
  split at h
  · rename_i hgpr
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hnf : regToFifo? r = none := by
      cases r <;> first | rfl | exact absurd hgpr (by decide)
    have hn30 : (r == .x30) = false := by
      cases r <;> first | rfl | exact absurd hgpr (by decide)
    dsimp only
    rw [hnf, hn30]
    exact ⟨rfl, fun hc => Bool.noConfusion hc,
      sym_readBioReg_gpr hm hgpr, sym_popMaskedFifos_zero sh⟩
  · cases hf : regToFifo? r with
    | some fid =>
      rw [hf] at h
      simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      have hn30 : (r == .x30) = false := by
        cases r <;> first | rfl | cases hf
      simp only [SymIoReady] at hio
      dsimp only
      rw [hn30]
      refine ⟨firstEmptyFifo_one hio.1, fun hc => Bool.noConfusion hc, ?_, ?_⟩
      · rw [readBioReg_fifo hf]
        dsimp only [SymVal.eval]
        have hP := SymDag.eval_push_eq hwf (.var nv) env
        dsimp only [SymDag.push] at hP
        rw [hP]
        exact hio.2.1.symm
      · simp only [List.map_cons, List.map_nil, applyBioIoOps, List.foldl_cons, List.foldl_nil,
          SymIoOp.eval]
        exact popMaskedFifos_one sh fid (env nv)
    | none =>
      rw [hf] at h
      dsimp only at h
      split at h
      · rename_i hr30
        subst hr30
        simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        have hext := SymDag.extends_push hwf (.var nv)
        have hEvMask : (regs.get .x27).eval memBase env (dag.push (.var nv)).1 = c.eventMask := by
          rw [SymVal.eval_of_extends memBase env hext (hrwf .x27), hm.2.2]
        simp only [SymIoReady] at hio
        dsimp only [SymDag.push] at hEvMask
        rw [hEvMask] at hio
        dsimp only
        refine ⟨rfl, fun _ hne => hio.1 hne, ?_, ?_⟩
        · dsimp only [readBioReg, SymVal.eval]
          have hP := SymDag.eval_push_eq hwf (.var nv) env
          dsimp only [SymDag.push] at hP
          rw [hP]
          exact hio.2.1.symm
        · simp [applyBioIoOps, applyBioIoOp, SymIoOp.eval, sym_popMaskedFifos_zero]
      · cases h

private theorem readSymTwoOrd_sound {cid : CoreId} {memBase : BitVec 32} {env : Nat → BitVec 32}
    {dag dag' : SymDag} {nv nv' : Nat} {regs : RegTree18} {c : BioCoreState}
    {sh : BioSharedState} {benv : BioCoreEnv} {r1 r2 : Reg} {v1 v2 : SymVal}
    {ops : List SymIoOp}
    (hnotBoth : regToFifo? r1 = none ∨ regToFifo? r2 = none)
    (hwf : dag.Wf) (hrwf : regs.Wf dag)
    (hm : SymRegsMatch memBase env dag regs c)
    (h : readSymTwoOrd dag nv regs r1 r2 = some (dag', nv', v1, v2, ops))
    (hio : SymIoReady memBase env dag' sh ops) :
    let m1 : BitVec 4 := match regToFifo? r1 with | some fid => 1#4 <<< fid.val | none => 0#4
    let m2 : BitVec 4 := match regToFifo? r2 with | some fid => 1#4 <<< fid.val | none => 0#4
    firstEmptyFifo sh (m1 ||| m2) = none ∧
    ((r1 == .x30 || r2 == .x30) = true →
      c.eventMask ≠ 0#32 → (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) ∧
    readBioReg cid c sh benv r1 = v1.eval memBase env dag' ∧
    readBioReg cid c sh benv r2 = v2.eval memBase env dag' ∧
    popMaskedFifos sh (m1 ||| m2) = applyBioIoOps sh (ops.map (SymIoOp.eval memBase env dag')) := by
  unfold readSymTwoOrd at h
  split at h
  · rename_i hr2_30
    subst hr2_30
    cases h1 : readSymOne dag nv regs .x30 with
    | none =>
      rw [h1] at h
      cases h
    | some q1 =>
      rcases q1 with ⟨d1, nv1, w2, o2⟩
      rw [h1] at h
      dsimp only at h
      cases h2 : readSymOne d1 nv1 regs r1 with
      | none =>
        rw [h2] at h
        cases h
      | some q2 =>
        rcases q2 with ⟨d2, nv2, w1, o1⟩
        rw [h2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨he1, hw2, ho2⟩ := readSymOne_wf hwf hrwf h1
        obtain ⟨he2, hw1, ho1⟩ := readSymOne_wf he1.2.1 (RegTree18.wf_of_extends he1 hrwf) h2
        rw [symIoReady_append] at hio
        have hio2 := (symIoReady_congr_dag he2 ho2).mp hio.1
        obtain ⟨_, hev2, hrd2, hpop2⟩ :=
          readSymOne_sound (cid := cid) (benv := benv) hwf hrwf hm h1 hio2
        have hMap2 : o2.map (SymIoOp.eval memBase env d2) =
            o2.map (SymIoOp.eval memBase env d1) :=
          List.map_congr_left fun op hop => SymIoOp.eval_of_extends memBase env he2 (ho2 op hop)
        have hSh2Eq : applyBioIoOps sh (o2.map (SymIoOp.eval memBase env d2)) = sh := by
          rw [hMap2, ← hpop2]
          exact sym_popMaskedFifos_zero sh
        rw [hSh2Eq] at hio
        obtain ⟨hfe1, _, hrd1, hpop1⟩ :=
          readSymOne_sound (cid := cid) (benv := benv) he1.2.1
            (RegTree18.wf_of_extends he1 hrwf) (symRegsMatch_of_extends he1 hrwf hm) h2 hio.2
        dsimp only
        rw [show regToFifo? Reg.x30 = none from rfl, BitVec.or_zero]
        refine ⟨hfe1, fun _ hne => hev2 rfl hne, hrd1, ?_, ?_⟩
        · rw [SymVal.eval_of_extends memBase env he2 hw2]
          exact hrd2
        · rw [List.map_append, applyBioIoOps_append, hSh2Eq]
          exact hpop1
  · rename_i h2_n30
    cases h1 : readSymOne dag nv regs r1 with
    | none =>
      rw [h1] at h
      cases h
    | some q1 =>
      rcases q1 with ⟨d1, nv1, w1, o1⟩
      rw [h1] at h
      dsimp only at h
      cases h2 : readSymOne d1 nv1 regs r2 with
      | none =>
        rw [h2] at h
        cases h
      | some q2 =>
        rcases q2 with ⟨d2, nv2, w2, o2⟩
        rw [h2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨he1, hw1, ho1⟩ := readSymOne_wf hwf hrwf h1
        obtain ⟨he2, hw2, ho2⟩ := readSymOne_wf he1.2.1 (RegTree18.wf_of_extends he1 hrwf) h2
        rw [symIoReady_append] at hio
        have hio1 := (symIoReady_congr_dag he2 ho1).mp hio.1
        obtain ⟨hfe1, hev1, hrd1, hpop1⟩ :=
          readSymOne_sound (cid := cid) (benv := benv) hwf hrwf hm h1 hio1
        have hMap1 : o1.map (SymIoOp.eval memBase env d2) =
            o1.map (SymIoOp.eval memBase env d1) :=
          List.map_congr_left fun op hop => SymIoOp.eval_of_extends memBase env he2 (ho1 op hop)
        have hSh1Eq : applyBioIoOps sh (o1.map (SymIoOp.eval memBase env d2)) =
            popMaskedFifos sh
              (match regToFifo? r1 with | some fid => 1#4 <<< fid.val | none => 0#4) := by
          rw [hMap1, hpop1]
        rw [hSh1Eq] at hio
        obtain ⟨hfe2, _, hrd2, hpop2⟩ :=
          readSymOne_sound (cid := cid) (benv := benv) he1.2.1
            (RegTree18.wf_of_extends he1 hrwf) (symRegsMatch_of_extends he1 hrwf hm) h2 hio.2
        have h2Not30 : (r2 == .x30) = false := by
          cases r2 <;> first | rfl | exact absurd rfl h2_n30
        dsimp only
        rw [h2Not30, Bool.or_false]
        rcases hnotBoth with hf1 | hf2
        · rw [hf1] at hSh1Eq hio hfe2 hrd2 hpop2 ⊢
          simp only [sym_popMaskedFifos_zero] at hSh1Eq hfe2 hrd2 hpop2
          rw [BitVec.zero_or]
          refine ⟨hfe2, hev1, ?_, hrd2, ?_⟩
          · rw [SymVal.eval_of_extends memBase env he2 hw1]
            exact hrd1
          · rw [List.map_append, applyBioIoOps_append, hSh1Eq]
            exact hpop2
        · rw [hf2] at hpop2 ⊢
          simp only [sym_popMaskedFifos_zero] at hpop2
          rw [BitVec.or_zero]
          refine ⟨hfe1, hev1, ?_, ?_, ?_⟩
          · rw [SymVal.eval_of_extends memBase env he2 hw1]
            exact hrd1
          · have hr2Gpr : isSymGpr r2 = true := by
              unfold readSymOne at h2
              split at h2
              · assumption
              · rw [hf2] at h2
                cases h2
            rw [sym_readBioReg_gpr (symRegsMatch_of_extends he1 hrwf hm) hr2Gpr] at hrd2
            rw [sym_readBioReg_gpr hm hr2Gpr, ← SymVal.eval_of_extends memBase env he1 (hrwf r2)]
            exact hrd2
          · rw [List.map_append, applyBioIoOps_append, hSh1Eq, ← hpop2]

theorem readSymTwo_sound {cid : CoreId} {memBase : BitVec 32} {env : Nat → BitVec 32}
    {dag dag' : SymDag} {nv nv' : Nat} {regs : RegTree18} {c : BioCoreState}
    {sh : BioSharedState} {benv : BioCoreEnv} {r1 r2 : Reg} {v1 v2 : SymVal}
    {ops : List SymIoOp}
    (hwf : dag.Wf) (hrwf : regs.Wf dag)
    (hm : SymRegsMatch memBase env dag regs c)
    (h : readSymTwo dag nv regs r1 r2 = some (dag', nv', v1, v2, ops))
    (hio : SymIoReady memBase env dag' sh ops) :
    let m1 : BitVec 4 := match regToFifo? r1 with | some fid => 1#4 <<< fid.val | none => 0#4
    let m2 : BitVec 4 := match regToFifo? r2 with | some fid => 1#4 <<< fid.val | none => 0#4
    firstEmptyFifo sh (m1 ||| m2) = none ∧
    ((r1 == .x30 || r2 == .x30) = true →
      c.eventMask ≠ 0#32 → (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) ∧
    readBioReg cid c sh benv r1 = v1.eval memBase env dag' ∧
    readBioReg cid c sh benv r2 = v2.eval memBase env dag' ∧
    popMaskedFifos sh (m1 ||| m2) = applyBioIoOps sh (ops.map (SymIoOp.eval memBase env dag')) := by
  unfold readSymTwo at h
  split at h
  · rename_i hrEq
    subst hrEq
    cases h1 : readSymOne dag nv regs r1 with
    | none =>
      rw [h1] at h
      cases h
    | some q =>
      rcases q with ⟨d1, nv1, v, o1⟩
      rw [h1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨hfe, hev, hrd, hpop⟩ := readSymOne_sound hwf hrwf hm h1 hio
      dsimp only
      rw [BitVec.or_self, Bool.or_self]
      exact ⟨hfe, hev, hrd, hrd, hpop⟩
  · rename_i hne
    cases hf1 : regToFifo? r1 <;> cases hf2 : regToFifo? r2 <;>
      (rw [hf1, hf2] at h
       dsimp only at h)
    case some.some f1 f2 =>
      have hfNe : f1 ≠ f2 := fun he => hne (regToFifo?_inj hf1 (he ▸ hf2))
      have he1 := SymDag.extends_push hwf (.var nv)
      have he2 := SymDag.extends_push he1.2.1 (.var (nv + 1))
      have hn30_1 : (r1 == .x30) = false := by cases r1 <;> first | rfl | cases hf1
      have hn30_2 : (r2 == .x30) = false := by cases r2 <;> first | rfl | cases hf2
      have hP1 := SymDag.eval_push_eq hwf (.var nv) env
      have hP2 := SymDag.eval_push_eq he1.2.1 (.var (nv + 1)) env
      have hExt2 := he2.2.2.2 env dag.size (Nat.lt_succ_self _)
      dsimp only [SymDag.push] at hP1 hP2 hExt2
      split at h
      · rename_i hlt
        simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        simp only [SymIoReady] at hio
        obtain ⟨hr1, hp1, hr2', hp2', _⟩ := hio
        rw [applyBioIoOp_fifoPop_comm_get hfNe] at hr2' hp2'
        dsimp only
        rw [hn30_1, hn30_2]
        refine ⟨firstEmptyFifo_two hlt hr1 hr2', fun hc => Bool.noConfusion hc, ?_, ?_, ?_⟩
        · rw [readBioReg_fifo hf1]
          dsimp only [SymVal.eval]
          rw [hExt2, hP1]
          exact hp1.symm
        · rw [readBioReg_fifo hf2]
          dsimp only [SymVal.eval]
          rw [hP2]
          exact hp2'.symm
        · simp only [List.map_cons, List.map_nil, applyBioIoOps, List.foldl_cons, List.foldl_nil,
            SymIoOp.eval]
          exact popMaskedFifos_two sh f1 f2 hlt (env nv) (env (nv + 1))
      · rename_i hge
        have hlt2 : f2.val < f1.val := by
          have : f1.val ≠ f2.val := fun he => hfNe (Fin.ext he)
          omega
        simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        simp only [SymIoReady] at hio
        obtain ⟨hr2, hp2, hr1', hp1', _⟩ := hio
        rw [applyBioIoOp_fifoPop_comm_get hfNe.symm] at hr1' hp1'
        dsimp only
        rw [hn30_1, hn30_2, BitVec.or_comm ((1#4 : BitVec 4) <<< f1.val)]
        refine ⟨firstEmptyFifo_two hlt2 hr2 hr1', fun hc => Bool.noConfusion hc, ?_, ?_, ?_⟩
        · rw [readBioReg_fifo hf1]
          dsimp only [SymVal.eval]
          rw [hP2]
          exact hp1'.symm
        · rw [readBioReg_fifo hf2]
          dsimp only [SymVal.eval]
          rw [hExt2, hP1]
          exact hp2.symm
        · simp only [List.map_cons, List.map_nil, applyBioIoOps, List.foldl_cons, List.foldl_nil,
            SymIoOp.eval]
          exact popMaskedFifos_two sh f2 f1 hlt2 (env nv) (env (nv + 1))
    case none.none =>
      have hS := readSymTwoOrd_sound (cid := cid) (benv := benv) (Or.inl hf1) hwf hrwf hm h hio
      simpa only [hf1, hf2] using hS
    case none.some =>
      have hS := readSymTwoOrd_sound (cid := cid) (benv := benv) (Or.inl hf1) hwf hrwf hm h hio
      simpa only [hf1, hf2] using hS
    case some.none =>
      have hS := readSymTwoOrd_sound (cid := cid) (benv := benv) (Or.inr hf2) hwf hrwf hm h hio
      simpa only [hf1, hf2] using hS

theorem writeSymRd_sound {memBase : BitVec 32} {env : Nat → BitVec 32}
    {dag : SymDag} {regs regs' : RegTree18} {c : BioCoreState} {sh : BioSharedState}
    {benv : BioCoreEnv} {rd : Reg} {wbVal : SymVal} {wOps : List SymIoOp}
    (hm : SymRegsMatch memBase env dag regs c)
    (h : writeSymRd regs rd wbVal = some (regs', wOps))
    (hio : SymIoReady memBase env dag sh wOps) :
    checkWriteBlock sh benv rd = none ∧
    let (c1, sh1) := applyDeviceWrite c sh rd (wbVal.eval memBase env dag)
    SymRegsMatch memBase env dag regs' c1 ∧
    c1.trapped = c.trapped ∧ c1.pendingWb = c.pendingWb ∧
    sh1 = applyBioIoOps sh (wOps.map (SymIoOp.eval memBase env dag)) := by
  unfold writeSymRd at h
  split at h
  · rename_i hr0
    subst hr0
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, hm, rfl, rfl, rfl⟩
  · rename_i hrdNe0
    split at h
    · rename_i hgpr
      rw [RegTree18.withSet_eq] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hcw : checkWriteBlock sh benv rd = none := by
        cases rd <;> first | rfl | exact absurd hgpr (by decide)
      by_cases h16 : rd.toNat < 16
      · have hDw : applyDeviceWrite c sh rd (wbVal.eval memBase env dag) =
            ({ c with regs := c.regs.set rd (wbVal.eval memBase env dag) }, sh) := by
          cases rd <;> first | exact absurd rfl hrdNe0 | rfl | exact absurd h16 (by decide)
        rw [hDw]
        refine ⟨hcw, ⟨fun r hr => ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
        · rw [RegTree18.get_set]
          by_cases he : rd = r
          · subst he
            simp [BioRegs.get_set_same, hrdNe0, hr, hgpr]
          · simp [BioRegs.get_set_of_ne _ he, he, hm.1 r hr]
        · rw [RegTree18.get_set]
          have hne : rd ≠ .x26 := fun he => by
            subst he
            exact absurd h16 (by decide)
          simp [hne, hm.2.1]
        · rw [RegTree18.get_set]
          have hne : rd ≠ .x27 := fun he => by
            subst he
            exact absurd h16 (by decide)
          simp [hne, hm.2.2]
      · cases rd with
        | x26 =>
          refine ⟨hcw, ⟨fun r hr => ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
          · rw [RegTree18.get_set]
            have hne : Reg.x26 ≠ r := fun he => by
              subst he
              exact absurd hr (by decide)
            simp [hne, hm.1 r hr]
          · rw [RegTree18.get_set]
            simp [hgpr]
          · rw [RegTree18.get_set]
            simp [hm.2.2]
        | x27 =>
          refine ⟨hcw, ⟨fun r hr => ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
          · rw [RegTree18.get_set]
            have hne : Reg.x27 ≠ r := fun he => by
              subst he
              exact absurd hr (by decide)
            simp [hne, hm.1 r hr]
          · rw [RegTree18.get_set]
            simp [hm.2.1]
          · rw [RegTree18.get_set]
            simp [hgpr]
        | _ => first | exact absurd (by decide) h16 | exact absurd hgpr (by decide)
    · cases hf : regToFifo? rd with
      | some fid =>
        rw [hf] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [SymIoReady] at hio
        cases rd with
        | x16 =>
          simp only [regToFifo?, Option.some.injEq] at hf
          subst hf
          have hw : (sh.fifos.get 0).writable = true := hio.1
          exact ⟨by simp [checkWriteBlock, hw], hm, rfl, rfl, rfl⟩
        | x17 =>
          simp only [regToFifo?, Option.some.injEq] at hf
          subst hf
          have hw : (sh.fifos.get 1).writable = true := hio.1
          exact ⟨by simp [checkWriteBlock, hw], hm, rfl, rfl, rfl⟩
        | x18 =>
          simp only [regToFifo?, Option.some.injEq] at hf
          subst hf
          have hw : (sh.fifos.get 2).writable = true := hio.1
          exact ⟨by simp [checkWriteBlock, hw], hm, rfl, rfl, rfl⟩
        | x19 =>
          simp only [regToFifo?, Option.some.injEq] at hf
          subst hf
          have hw : (sh.fifos.get 3).writable = true := hio.1
          exact ⟨by simp [checkWriteBlock, hw], hm, rfl, rfl, rfl⟩
        | _ => cases hf
      | none =>
        rw [hf] at h
        dsimp only at h
        split at h
        · rename_i hr28
          subst hr28
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, hm, rfl, rfl, rfl⟩
        · split at h
          · rename_i hr29
            subst hr29
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨rfl, hm, rfl, rfl, rfl⟩
          · cases h

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
