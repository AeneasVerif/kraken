/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.FastInterp.IndirectScanKernelPathLemmas

/-!
# Soundness for Extended Counted Indirect Kernels (`IndirectScanKernelExtLemmas`)

Proves `LocalSteps` + `FrameLiveAgree` soundness (`<= std3`) for `u32ByteScatter`,
`u32MaxSkip`, `u32MaxGuard`, and unified `checkIndExtAt_local` (combining with
`IndirectScanKernelPathLemmas`).
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T
set_option autoImplicit false

/-! ## 1. Soundness of `u32ByteScatter` -/

private theorem u32ByteScatter_load {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {st offStart : Nat} {d : IndU32ByteScatterDesc}
    {hi0 : ByteArray} {src off : UInt64}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hhi : hi0.size < USize.size) (hns : fn.numSlots.toNat * 8 ≤ hi0.size)
    (hexLt : d.exitOff < slice.size) (htailOff : offStart + 4 < d.exitOff)
    (hForm : (d.sOff? = none ∧ offStart = st ∧
        slice[st]? = some (.ld4x d.sTmp d.sSrc d.sIdx 0 0xffffffff) ∧
        ([d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal].all
          (·.toNat < fn.numSlots.toNat)) = true ∧
        indSlotsAllDistinct [d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal] = true) ∨
      (∃ sOff a0 b0, d.sOff? = some sOff ∧ offStart = st + 1 ∧
        slice[st]? = some (.addM d.sTmp a0 b0 0xffffffffffffffff) ∧
        indCommArg? a0 b0 d.sIdx = some sOff ∧
        slice[st + 1]? = some (.ld4x d.sTmp d.sSrc d.sTmp 0 0xffffffff) ∧
        ([d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal, sOff].all
          (·.toNat < fn.numSlots.toNat)) = true ∧
        indSlotsAllDistinct [d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal, sOff] = true))
    (hILt : d.sIdx.toNat < fn.numSlots.toNat) (hSLt : d.sSrc.toNat < fn.numSlots.toNat)
    (hTLt : d.sTmp.toNat < fn.numSlots.toNat) (hST : d.sTmp ≠ d.sSrc)
    (pcC : USize) (hiC memC : ByteArray) (hszM : memC.size < USize.size)
    (hhiC : hiC.size = hi0.size) (hpcC : pcC.toNat = fn.entry.toNat + st)
    (hSrcC : getSlotD hiC d.sSrc = src)
    (hOffC : ∀ sOff, d.sOff? = some sOff → getSlotD hiC sOff = off)
    (ha4 : (indU32Addr src (if d.sOff?.isSome then off + getSlotD hiC d.sIdx
      else getSlotD hiC d.sIdx)).toUSize.toNat + 3 < memC.size) :
    let iC := getSlotD hiC d.sIdx
    let a4 := indU32Addr src (if d.sOff?.isSome then off + iC else iC)
    let cand := ld4 memC a4.toUSize ha4 hszM
    ∃ pc1 hi1,
      pc1.toNat = fn.entry.toNat + (offStart + 1) ∧
      LocalSteps P pcC hiC memC pc1 hi1 memC ∧
      hi1.size = hi0.size ∧ getSlotD hi1 d.sTmp = cand ∧
      (∀ s, s ≠ d.sTmp → getSlotD hi1 s = getSlotD hiC s) := by
  obtain ⟨hhiM, hnsC⟩ := indMeta hhiC hhi hns
  let iC := getSlotD hiC d.sIdx
  let a4 := indU32Addr src (if d.sOff?.isSome then off + iC else iC)
  rcases hForm with ⟨hsO, rfl, hld, _, _⟩ | ⟨sOff, a0, b0, hsO, rfl, hadd0, hcm0, hld, hBO, _⟩
  · obtain ⟨st0, hpc1⟩ := ind_step_ld4x hwf hcode hld hpcC (by omega) hszM hhiM
      (slotOk_of_lt hnsC hTLt) (slotOk_of_lt hnsC hSLt) (slotOk_of_lt hnsC hILt)
      (by simpa [a4, iC, hsO, hSrcC] using ha4)
    refine ⟨pcC + 1, _, hpc1, st0, (Frame.set_size ..).trans hhiC, ?_, ?_⟩
    · rw [getSlotD_set_same]; exact ld4_off_congr (by simp [hsO, hSrcC]) _ _
    · intro s hne; exact getSlotD_set_ne _ _ hne
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq] at hBO
    have hOLt : sOff.toNat < fn.numSlots.toNat := hBO.2.2.2.2.2.2
    have haddVal : getSlotD hiC a0 + getSlotD hiC b0 = off + iC := by
      rcases indCommArg?_spec hcm0 with ⟨ha0, hb0, _⟩ | ⟨hb0, ha0, _⟩
      · rw [ha0, hb0, hOffC sOff hsO, UInt64.add_comm]
      · rw [ha0, hb0, hOffC sOff hsO]
    have ha0Ok : Frame.SlotOk hiC a0 := by
      rcases indCommArg?_spec hcm0 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
        first | exact slotOk_of_lt hnsC hILt | exact slotOk_of_lt hnsC hOLt
    have hb0Ok : Frame.SlotOk hiC b0 := by
      rcases indCommArg?_spec hcm0 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
        first | exact slotOk_of_lt hnsC hOLt | exact slotOk_of_lt hnsC hILt
    obtain ⟨st0, hpc1⟩ := ind_step_addM hwf hcode hadd0 hpcC (by omega) hszM hhiM
      (slotOk_of_lt hnsC hTLt) ha0Ok hb0Ok
    let hi0' := Frame.set hiC d.sTmp (getSlotD hiC a0 + getSlotD hiC b0)
      (slotOk_of_lt hnsC hTLt) hhiM
    have hsz0 : hi0'.size = hi0.size := (Frame.set_size ..).trans hhiC
    obtain ⟨hhi0, hns0⟩ := indMeta hsz0 hhi hns
    have hgT0 : getSlotD hi0' d.sTmp = off + iC := by rw [getSlotD_set_same, haddVal]
    have hgS0 : getSlotD hi0' d.sSrc = src := by
      dsimp only [hi0']; rw [getSlotD_set_ne _ _ hST.symm, hSrcC]
    obtain ⟨hst1, hpc2⟩ := ind_step_ld4x hwf hcode hld hpc1 (by omega) hszM hhi0
      (slotOk_of_lt hns0 hTLt) (slotOk_of_lt hns0 hSLt) (slotOk_of_lt hns0 hTLt)
      (by simpa [a4, iC, hsO, hgT0, hgS0] using ha4)
    refine ⟨pcC + 1 + 1, _, hpc2, st0.trans hst1, (Frame.set_size ..).trans hsz0, ?_, ?_⟩
    · rw [getSlotD_set_same]; exact ld4_off_congr (by simp [iC, hsO, hgT0, hgS0]) _ _
    · intro s hne
      rw [getSlotD_set_ne _ _ hne]; dsimp only [hi0']; rw [getSlotD_set_ne _ _ hne]

private theorem u32ByteScatter_stepOne {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {st offStart : Nat} {a1 b1 : Slot} {backPc : UInt32} {d : IndU32ByteScatterDesc}
    {hi0 : ByteArray} {lim src dst off : UInt64}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hhi : hi0.size < USize.size) (hns : fn.numSlots.toNat * 8 ≤ hi0.size)
    (hexLt : d.exitOff < slice.size) (hBack : backPc.toNat = fn.entry.toNat + st)
    (htailOff : offStart + 4 < d.exitOff)
    (hAdd1 : slice[offStart + 1]? = some (.addM d.sTmp a1 b1 0xffffffffffffffff))
    (hComm1 : indCommArg? a1 b1 d.sTmp = some d.sDst)
    (hMovI : slice[offStart + 2]? = some (.movI d.sVal d.imm))
    (hSt1 : slice[offStart + 3]? = some (.st1 d.sVal d.sTmp))
    (hTail : extM_tail slice (offStart + 4) = some (d.sIdx, d.sLim, backPc, d.idx32, d.exitOff))
    (hForm : (d.sOff? = none ∧ offStart = st ∧
        slice[st]? = some (.ld4x d.sTmp d.sSrc d.sIdx 0 0xffffffff) ∧
        ([d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal].all
          (·.toNat < fn.numSlots.toNat)) = true ∧
        indSlotsAllDistinct [d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal] = true) ∨
      (∃ sOff a0 b0, d.sOff? = some sOff ∧ offStart = st + 1 ∧
        slice[st]? = some (.addM d.sTmp a0 b0 0xffffffffffffffff) ∧
        indCommArg? a0 b0 d.sIdx = some sOff ∧
        slice[st + 1]? = some (.ld4x d.sTmp d.sSrc d.sTmp 0 0xffffffff) ∧
        ([d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal, sOff].all
          (·.toNat < fn.numSlots.toNat)) = true ∧
        indSlotsAllDistinct [d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal, sOff] = true))
    (hlimMax : lim < (if d.idx32 then 0xffffffff else 0xffffffffffffffff))
    (hILt : d.sIdx.toNat < fn.numSlots.toNat) (hLLt : d.sLim.toNat < fn.numSlots.toNat)
    (hSLt : d.sSrc.toNat < fn.numSlots.toNat) (hDLt : d.sDst.toNat < fn.numSlots.toNat)
    (hTLt : d.sTmp.toNat < fn.numSlots.toNat) (hVLt : d.sVal.toNat < fn.numSlots.toNat)
    (hIL : d.sLim ≠ d.sIdx) (hIT : d.sTmp ≠ d.sIdx) (hIV : d.sVal ≠ d.sIdx)
    (hLT : d.sTmp ≠ d.sLim) (hLV : d.sVal ≠ d.sLim) (hST : d.sTmp ≠ d.sSrc)
    (hDT : d.sTmp ≠ d.sDst) (hTV : d.sVal ≠ d.sTmp)
    (pcC : USize) (hiC memC : ByteArray) (hszM : memC.size < USize.size)
    (hhiC : hiC.size = hi0.size) (hpcC : pcC.toNat = fn.entry.toNat + st)
    (hltC : getSlotD hiC d.sIdx < lim)
    (hLimC : getSlotD hiC d.sLim = lim) (hSrcC : getSlotD hiC d.sSrc = src)
    (hDstC : getSlotD hiC d.sDst = dst)
    (hOffC : ∀ sOff, d.sOff? = some sOff → getSlotD hiC sOff = off)
    (ha4 : (indU32Addr src (if d.sOff?.isSome then off + getSlotD hiC d.sIdx
      else getSlotD hiC d.sIdx)).toUSize.toNat + 3 < memC.size)
    (h1Ok : indAddr1Ok memC.size.toUInt64
      (dst + ld4 memC (indU32Addr src (if d.sOff?.isSome then off + getSlotD hiC d.sIdx
        else getSlotD hiC d.sIdx)).toUSize ha4 hszM) = true) :
    let iC := getSlotD hiC d.sIdx
    let a4 := indU32Addr src (if d.sOff?.isSome then off + iC else iC)
    let cand := ld4 memC a4.toUSize ha4 hszM
    let a1 := dst + cand
    let mem1 := st1 memC a1.toUSize d.imm (indAddr1Ok_lt hszM h1Ok)
    ∃ pcNext hiNext,
      LocalSteps P pcC hiC memC pcNext hiNext mem1 ∧
      (if iC + 1 < lim then pcNext.toNat = fn.entry.toNat + st
       else pcNext.toNat = fn.entry.toNat + d.exitOff) ∧
      hiNext.size = hi0.size ∧
      getSlotD hiNext d.sIdx = iC + 1 ∧ getSlotD hiNext d.sTmp = a1 ∧
      getSlotD hiNext d.sVal = d.imm ∧
      (∀ s, s ≠ d.sIdx → s ≠ d.sTmp → s ≠ d.sVal → getSlotD hiNext s = getSlotD hiC s) := by
  let iC := getSlotD hiC d.sIdx
  let a4 := indU32Addr src (if d.sOff?.isSome then off + iC else iC)
  let cand := ld4 memC a4.toUSize ha4 hszM
  have hPre : ∃ pc4 hi3,
      pc4.toNat = fn.entry.toNat + (offStart + 4) ∧
      LocalSteps P pcC hiC memC pc4 hi3
        (st1 memC (dst + cand).toUSize d.imm (indAddr1Ok_lt hszM h1Ok)) ∧
      hi3.size = hi0.size ∧
      getSlotD hi3 d.sIdx = iC ∧ getSlotD hi3 d.sLim = lim ∧
      getSlotD hi3 d.sTmp = dst + cand ∧ getSlotD hi3 d.sVal = d.imm ∧
      (∀ s, s ≠ d.sTmp → s ≠ d.sVal → getSlotD hi3 s = getSlotD hiC s) := by
    obtain ⟨pc1, hi1, hpc1, stL, hsz1, hgT1, hgO1⟩ :=
      u32ByteScatter_load hwf hcode hhi hns hexLt htailOff hForm hILt hSLt hTLt hST
        pcC hiC memC hszM hhiC hpcC hSrcC hOffC ha4
    obtain ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
    have hAdd1Val : getSlotD hi1 a1 + getSlotD hi1 b1 = dst + cand := by
      rcases indCommArg?_spec hComm1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · rw [hgT1, hgO1 d.sDst hDT.symm, hDstC, UInt64.add_comm]
      · rw [hgT1, hgO1 d.sDst hDT.symm, hDstC]
    have ha1Ok : Frame.SlotOk hi1 a1 := by
      rcases indCommArg?_spec hComm1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
        first | exact slotOk_of_lt hns1 hTLt | exact slotOk_of_lt hns1 hDLt
    have hb1Ok : Frame.SlotOk hi1 b1 := by
      rcases indCommArg?_spec hComm1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
        first | exact slotOk_of_lt hns1 hDLt | exact slotOk_of_lt hns1 hTLt
    obtain ⟨stA, hpc2⟩ := ind_step_addM hwf hcode hAdd1 hpc1 (by omega) hszM hhi1
      (slotOk_of_lt hns1 hTLt) ha1Ok hb1Ok
    let hi2 := Frame.set hi1 d.sTmp (getSlotD hi1 a1 + getSlotD hi1 b1)
      (slotOk_of_lt hns1 hTLt) hhi1
    have hsz2 : hi2.size = hi0.size := (Frame.set_size ..).trans hsz1
    obtain ⟨hhi2, hns2⟩ := indMeta hsz2 hhi hns
    obtain ⟨stM, hpc3⟩ := ext_step_movI hwf hcode hMovI hpc2 (by omega) hszM hhi2
      (slotOk_of_lt hns2 hVLt)
    let hi3 := Frame.set hi2 d.sVal d.imm (slotOk_of_lt hns2 hVLt) hhi2
    have hsz3 : hi3.size = hi0.size := (Frame.set_size ..).trans hsz2
    obtain ⟨hhi3, hns3⟩ := indMeta hsz3 hhi hns
    have hgT3 : getSlotD hi3 d.sTmp = dst + cand := by
      dsimp only [hi3]; rw [getSlotD_set_ne _ _ hTV.symm]
      dsimp only [hi2]; rw [getSlotD_set_same, hAdd1Val]
    have hgV3 : getSlotD hi3 d.sVal = d.imm := getSlotD_set_same ..
    have hfit1 : (getSlotD hi3 d.sTmp).toUSize.toNat < memC.size := by
      rw [hgT3]; exact indAddr1Ok_lt hszM h1Ok
    obtain ⟨stS, hpc4⟩ := ext_step_st1 hwf hcode hSt1 hpc3 (by omega) hszM hhi3
      (slotOk_of_lt hns3 hVLt) (slotOk_of_lt hns3 hTLt) hfit1
    have hmem1Eq : st1 memC (getSlotD hi3 d.sTmp).toUSize (getSlotD hi3 d.sVal) hfit1 =
        st1 memC (dst + cand).toUSize d.imm (indAddr1Ok_lt hszM h1Ok) := by
      rw [hgV3]; exact st1_off_congr (congrArg UInt64.toUSize hgT3) hfit1 _
    rw [hmem1Eq] at stS
    refine ⟨pc1 + 1 + 1 + 1, hi3, hpc4, ((stL.trans stA).trans stM).trans stS, hsz3, ?_, ?_,
      hgT3, hgV3, fun s h2 h3 => by
        dsimp only [hi3]; rw [getSlotD_set_ne _ _ h3]
        dsimp only [hi2]; rw [getSlotD_set_ne _ _ h2, hgO1 s h2]⟩
    · dsimp only [hi3]; rw [getSlotD_set_ne _ _ hIV.symm]
      dsimp only [hi2]; rw [getSlotD_set_ne _ _ hIT.symm, hgO1 d.sIdx hIT.symm]
    · dsimp only [hi3]; rw [getSlotD_set_ne _ _ hLV.symm]
      dsimp only [hi2]; rw [getSlotD_set_ne _ _ hLT.symm, hgO1 d.sLim hLT.symm, hLimC]
  obtain ⟨pc4, hi3, hpc4, stPre, hsz3, hgI3, hgL3, hgT3, hgV3, hgO3⟩ := hPre
  obtain ⟨hhi3, hns3⟩ := indMeta hsz3 hhi hns
  have hszM1 : (st1 memC (dst + cand).toUSize d.imm (indAddr1Ok_lt hszM h1Ok)).size = memC.size :=
    Array.size_uset _
  have hszM1Lt :
      (st1 memC (dst + cand).toUSize d.imm (indAddr1Ok_lt hszM h1Ok)).size < USize.size :=
    by rw [hszM1]; exact hszM
  obtain ⟨pcNext, stT, hpcNext⟩ := ext_step_tail hwf hcode hTail hexLt hpc4
    hszM1Lt hhi3 (slotOk_of_lt hns3 hILt) (slotOk_of_lt hns3 hLLt) hIL.symm
    (by rw [hgI3, hgL3]; exact hltC) (by rw [hgL3]; exact hlimMax)
  rw [hgI3, hgL3] at hpcNext; rw [hgI3] at stT
  refine ⟨pcNext, Frame.set hi3 d.sIdx (iC + 1) (slotOk_of_lt hns3 hILt) hhi3,
    stPre.trans stT, ?_, (Frame.set_size ..).trans hsz3,
    getSlotD_set_same .., by rw [getSlotD_set_ne _ _ hIT, hgT3],
    by rw [getSlotD_set_ne _ _ hIV, hgV3],
    fun s h1 h2 h3 => by rw [getSlotD_set_ne _ _ h1, hgO3 s h2 h3]⟩
  by_cases hlt1 : getSlotD hiC d.sIdx + 1 < lim
  · simp only [iC] at hpcNext; simp only [hlt1, ↓reduceIte] at hpcNext ⊢
    rw [hpcNext, UInt32.toNat_toUSize, hBack]
  · simp only [iC] at hpcNext; simp only [hlt1, ↓reduceIte] at hpcNext ⊢; exact hpcNext

private theorem checkIndU32ByteScatterAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32ByteScatterDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndU32ByteScatterAt fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndU32ByteScatterHi d hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  obtain ⟨offStart, a1, b1, backPc, hHdr, hexLt, hBack, hLSz, hAdd1, hComm1, hMovI, hSt1, hTail,
    hForm⟩ := checkIndU32ByteScatterAt_spec hchk
  have htailOff : offStart + 4 < d.exitOff := by
    rcases extM_tail_spec hTail with ⟨_, he, _⟩ | ⟨_, he, _, _⟩ <;> omega
  unfold execIndU32ByteScatterHi at hexec; dsimp only at hexec
  obtain ⟨_, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsIdx, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsLim, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsSrc, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsDst, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsTmp, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsVal, hexec⟩ := ext_dite_ok hexec
  have hOffExtract : ∃ off,
      (∀ sOff, d.sOff? = some sOff → getSlotD hi sOff = off) ∧
      (if hrng : indScatterRangeOk d.sOff?.isSome d.idx32 (Frame.get hi d.sSrc hsSrc hhi) off
            (Frame.get hi d.sIdx hsIdx hhi) (Frame.get hi d.sLim hsLim hhi) mem.size.toUInt64 then
        if hchkS : indU32ScatterCheck d.sOff?.isSome d.idx32 (Frame.get hi d.sSrc hsSrc hhi)
              (Frame.get hi d.sDst hsDst hhi) off (Frame.get hi d.sIdx hsIdx hhi)
              (Frame.get hi d.sLim hsLim hhi) mem hsz hrng (Frame.get hi d.sIdx hsIdx hhi)
              (UInt64.le_refl _) then
          let p := indU32ScatterExec d.sOff?.isSome d.idx32 (Frame.get hi d.sSrc hsSrc hhi)
            (Frame.get hi d.sDst hsDst hhi) off (Frame.get hi d.sIdx hsIdx hhi)
            (Frame.get hi d.sLim hsLim hhi) d.imm (Frame.get hi d.sIdx hsIdx hhi) 0 mem hsz hrng
            (UInt64.le_refl _) (indU32ScatterSafe_init hsz hrng hchkS)
          let r1 := indSetSz hi.size hhi hi rfl d.sIdx (Frame.get hi d.sLim hsLim hhi) hsIdx
          let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sTmp p.2 hsTmp
          let r3 := indSetSz hi.size hhi r2.1 r2.2 d.sVal d.imm hsVal
          KernelLinOut.ok d.exitOff r3.1 p.1
        else .fallback hi mem
      else .fallback hi mem) = .ok nextOff hi' mem' := by
    cases hsO : d.sOff? with
    | none =>
      simp only [hsO] at hexec ⊢
      exact ⟨0, (fun _ h => by cases h), hexec⟩
    | some sOff =>
      simp only [hsO] at hexec
      by_cases hsOk : sOff.toNat * 8 + 7 < hi.size
      · simp only [hsOk, ↓reduceDIte] at hexec
        refine ⟨Frame.get hi sOff hsOk hhi, fun s h => ?_, ?_⟩
        · cases h; exact getSlotD_eq hsOk hhi
        · simpa [hsO] using hexec
      · simp only [hsOk, ↓reduceDIte] at hexec; cases hexec
  obtain ⟨off, hgO0, hexec⟩ := hOffExtract
  obtain ⟨hrng, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hchkS, hexec⟩ := ext_dite_ok hexec
  simp only [KernelLinOut.ok.injEq] at hexec
  rcases hexec with ⟨rfl, rfl, rfl⟩
  let idx0 := Frame.get hi d.sIdx hsIdx hhi
  let lim := Frame.get hi d.sLim hsLim hhi
  let src := Frame.get hi d.sSrc hsSrc hhi
  let dst := Frame.get hi d.sDst hsDst hhi
  have hlimMax : lim < (if d.idx32 then 0xffffffff else 0xffffffffffffffff) := by
    unfold indScatterRangeOk at hrng
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng; exact hrng.1.1.1.1.2
  have hlt0 : idx0 < lim := by
    unfold indScatterRangeOk at hrng
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng; exact hrng.1.1.1.1.1
  have hCoreB : ([d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal].all
      (·.toNat < fn.numSlots.toNat)) = true ∧
      indSlotsAllDistinct [d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal] = true := by
    rcases hForm with ⟨_, _, _, hB, hD⟩ | ⟨sOff, _, _, _, _, _, _, _, hB, hD⟩
    · exact ⟨hB, hD⟩
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        indSlotsAllDistinct, indSlotNotIn, bne_iff_ne] at hB hD ⊢
      exact ⟨⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1⟩,
        ⟨hD.1.1, hD.1.2.1, hD.1.2.2.1, hD.1.2.2.2.1, hD.1.2.2.2.2.1⟩,
        ⟨hD.2.1.1, hD.2.1.2.1, hD.2.1.2.2.1, hD.2.1.2.2.2.1⟩,
        ⟨hD.2.2.1.1, hD.2.2.1.2.1, hD.2.2.1.2.2.1⟩,
        ⟨hD.2.2.2.1.1, hD.2.2.2.1.2.1⟩, hD.2.2.2.2.1.1⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, indSlotsAllDistinct, indSlotNotIn, bne_iff_ne] at hCoreB
  rcases hCoreB with ⟨⟨hILt, hLLt, hSLt, hDLt, hTLt, hVLt⟩,
    ⟨⟨hIL, hIS, hID, hIT, hIV⟩, ⟨hLS, hLD, hLT, hLV⟩, ⟨hSD, hST, hSV⟩, ⟨hDT, hDV⟩, hTV⟩⟩
  have hStepOne := u32ByteScatter_stepOne (src := src) (dst := dst) (off := off)
    hwf hcode hhi hns hexLt hBack htailOff hAdd1 hComm1 hMovI hSt1 hTail hForm hlimMax
    hILt hLLt hSLt hDLt hTLt hVLt hIL hIT hIV hLT hLV hST hDT hTV
  have hloop : ∀ (n : Nat) (pcC : USize) (hiC memC : ByteArray) (lastA1 : UInt64)
      (hszM : memC.size < USize.size)
      (hrngC : indScatterRangeOk d.sOff?.isSome d.idx32 src off idx0 lim memC.size.toUInt64 = true)
      (hhiC : hiC.size = hi.size) (hpcC : pcC.toNat = fn.entry.toNat + st)
      (hloC : idx0 ≤ getSlotD hiC d.sIdx) (hltC : getSlotD hiC d.sIdx < lim)
      (hn : lim.toNat - (getSlotD hiC d.sIdx).toNat = n + 1)
      (hLimC : getSlotD hiC d.sLim = lim) (hSrcC : getSlotD hiC d.sSrc = src)
      (hDstC : getSlotD hiC d.sDst = dst)
      (hOffC : ∀ sOff, d.sOff? = some sOff → getSlotD hiC sOff = off)
      (hsafeC : indU32ScatterSafe d.sOff?.isSome d.idx32 src dst off idx0 lim
        (getSlotD hiC d.sIdx) memC),
      let res := indU32ScatterExec d.sOff?.isSome d.idx32 src dst off idx0 lim d.imm
        (getSlotD hiC d.sIdx) lastA1 memC hszM hrngC hloC hsafeC
      ∃ pcEnd hiEnd,
        pcEnd.toNat = fn.entry.toNat + d.exitOff ∧
        LocalSteps P pcC hiC memC pcEnd hiEnd res.1 ∧
        hiEnd.size = hi.size ∧
        getSlotD hiEnd d.sIdx = lim ∧ getSlotD hiEnd d.sTmp = res.2 ∧
        getSlotD hiEnd d.sVal = d.imm ∧
        (∀ s, s ≠ d.sIdx → s ≠ d.sTmp → s ≠ d.sVal → getSlotD hiEnd s = getSlotD hiC s) := by
    intro n
    induction n with
    | zero =>
      intro pcC hiC memC lastA1 hszM hrngC hhiC hpcC hloC hltC hn hLimC hSrcC hDstC hOffC hsafeC
      have ha4C := (indScatterAddr4_lt hszM hrngC hloC hltC).1
      have h1OkC := indU32ScatterSafe_ok hszM hltC ha4C hsafeC
      obtain ⟨pcNext, hiNext, hst1, hpcN, hszN, hgIN, hgTN, hgVN, hgON⟩ :=
        hStepOne pcC hiC memC hszM hhiC hpcC hltC hLimC hSrcC hDstC hOffC ha4C h1OkC
      have hi1Eq : getSlotD hiC d.sIdx + 1 = lim :=
        UInt64.toNat.inj (by rw [ind_u64_add1_toNat hltC]; omega)
      have hnotLt : ¬ (getSlotD hiC d.sIdx + 1 < lim) := by rw [hi1Eq]; exact Nat.lt_irrefl _
      simp only [hnotLt, ↓reduceIte] at hpcN
      have hexecUnf : indU32ScatterExec d.sOff?.isSome d.idx32 src dst off idx0 lim d.imm
          (getSlotD hiC d.sIdx) lastA1 memC hszM hrngC hloC hsafeC =
          (st1 memC (dst + ld4 memC (indU32Addr src
              (if d.sOff?.isSome then off + getSlotD hiC d.sIdx
            else getSlotD hiC d.sIdx)).toUSize
            ha4C hszM).toUSize d.imm (indAddr1Ok_lt hszM h1OkC),
           dst + ld4 memC (indU32Addr src (if d.sOff?.isSome then off + getSlotD hiC d.sIdx
            else getSlotD hiC d.sIdx)).toUSize ha4C hszM) := by
        conv => lhs; rw [indU32ScatterExec]
        simp only [hltC, ↓reduceDIte]
        conv => lhs; rw [indU32ScatterExec]
        simp only [hnotLt, ↓reduceDIte]
      refine ⟨pcNext, hiNext, hpcN, ?_, hszN, by rw [hgIN, hi1Eq], ?_, hgVN, hgON⟩
      · rw [hexecUnf]; exact hst1
      · rw [hexecUnf]; exact hgTN
    | succ n ih =>
      intro pcC hiC memC lastA1 hszM hrngC hhiC hpcC hloC hltC hn hLimC hSrcC hDstC hOffC hsafeC
      let a4C := indU32Addr src (if d.sOff?.isSome then off + getSlotD hiC d.sIdx
        else getSlotD hiC d.sIdx)
      have ha4C := (indScatterAddr4_lt hszM hrngC hloC hltC).1
      let a1C := dst + ld4 memC a4C.toUSize ha4C hszM
      have h1OkC := indU32ScatterSafe_ok hszM hltC ha4C hsafeC
      obtain ⟨pcNext, hiNext, hst1, hpcN, hszN, hgIN, hgTN, hgVN, hgON⟩ :=
        hStepOne pcC hiC memC hszM hhiC hpcC hltC hLimC hSrcC hDstC hOffC ha4C h1OkC
      have haddN := ind_u64_add1_toNat hltC
      have hlt1 : getSlotD hiC d.sIdx + 1 < lim := UInt64.lt_iff_toNat_lt.mpr (by omega)
      have hlo1 : idx0 ≤ getSlotD hiC d.sIdx + 1 := UInt64.le_iff_toNat_le.mpr (by
        have : idx0.toNat ≤ (getSlotD hiC d.sIdx).toNat := hloC; omega)
      simp only [hlt1, ↓reduceIte] at hpcN
      have hOffN : ∀ sOff, d.sOff? = some sOff → getSlotD hiNext sOff = off := by
        intro sOff hsO
        rcases hForm with ⟨hN, _⟩ | ⟨sOff', _, _, hS, _, _, _, _, _, hDO⟩
        · rw [hN] at hsO; cases hsO
        · rw [hS] at hsO; cases hsO
          simp only [indSlotsAllDistinct, indSlotNotIn, List.all_cons, List.all_nil,
            Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hDO
          rw [hgON sOff hDO.1.2.2.2.2.2 hDO.2.2.2.2.1.2 hDO.2.2.2.2.2]
          exact hOffC sOff hS
      let mem1C := st1 memC a1C.toUSize d.imm (indAddr1Ok_lt hszM h1OkC)
      have hszM1 : mem1C.size = memC.size := Array.size_uset _
      have hszM1Lt : mem1C.size < USize.size := by rw [hszM1]; exact hszM
      have hrng1 : indScatterRangeOk d.sOff?.isSome d.idx32 src off idx0 lim mem1C.size.toUInt64 =
          true := by rw [hszM1]; exact hrngC
      have hsafe1 := indU32ScatterSafe_step (imm := d.imm) hszM hltC ha4C hsafeC h1OkC
      obtain ⟨pcEnd, hiEnd, hpcE, stR, hszE, hgIE, hgTE, hgVE, hgOE⟩ :=
        ih pcNext hiNext mem1C a1C hszM1Lt hrng1 hszN hpcN
          (by rw [hgIN]; exact hlo1) (by rw [hgIN]; exact hlt1) (by rw [hgIN]; omega)
          (by rw [hgON d.sLim hIL hLT.symm hLV.symm]; exact hLimC)
          (by rw [hgON d.sSrc hIS hST.symm hSV.symm]; exact hSrcC)
          (by rw [hgON d.sDst hID hDT.symm hDV.symm]; exact hDstC)
          hOffN (by rw [hgIN]; exact hsafe1)
      have hexecUnf : indU32ScatterExec d.sOff?.isSome d.idx32 src dst off idx0 lim d.imm
          (getSlotD hiC d.sIdx) lastA1 memC hszM hrngC hloC hsafeC =
          indU32ScatterExec d.sOff?.isSome d.idx32 src dst off idx0 lim d.imm
            (getSlotD hiNext d.sIdx) a1C mem1C hszM1Lt hrng1
            (by rw [hgIN]; exact hlo1) (by rw [hgIN]; exact hsafe1) := by
        conv => lhs; rw [indU32ScatterExec]
        simp only [hltC, ↓reduceDIte, hgIN, mem1C, a1C, a4C]
      refine ⟨pcEnd, hiEnd, hpcE, ?_, hszE, hgIE, ?_, hgVE, ?_⟩
      · rw [hexecUnf]; exact hst1.trans stR
      · rw [hexecUnf]; exact hgTE
      · intro s h1 h2 h3; rw [hgOE s h1 h2 h3, hgON s h1 h2 h3]
  have hgI0 : getSlotD hi d.sIdx = idx0 := getSlotD_eq hsIdx hhi
  have hgL0 : getSlotD hi d.sLim = lim := getSlotD_eq hsLim hhi
  have hgS0 : getSlotD hi d.sSrc = src := getSlotD_eq hsSrc hhi
  have hgD0 : getSlotD hi d.sDst = dst := getSlotD_eq hsDst hhi
  have hn0 : lim.toNat - idx0.toNat = (lim.toNat - idx0.toNat - 1) + 1 := by
    have : idx0.toNat < lim.toNat := hlt0; omega
  obtain ⟨pcEnd, hiEnd, hpcE, stAll, hszE, hgIE, hgTE, hgVE, hgOE⟩ :=
    hloop (lim.toNat - idx0.toNat - 1) pc hi mem 0 hsz hrng rfl (by rwa [← hHdr])
      (by rw [hgI0]; exact UInt64.le_refl _) (by rw [hgI0]; exact hlt0) (by rw [hgI0]; exact hn0)
      hgL0 hgS0 hgD0 hgO0 (by rw [hgI0]; exact indU32ScatterSafe_init hsz hrng hchkS)
  have hresEq : indU32ScatterExec d.sOff?.isSome d.idx32 src dst off idx0 lim d.imm
      (getSlotD hi d.sIdx) 0 mem hsz hrng (by rw [hgI0]; exact UInt64.le_refl _)
      (by rw [hgI0]; exact indU32ScatterSafe_init hsz hrng hchkS) =
      indU32ScatterExec d.sOff?.isSome d.idx32 src dst off idx0 lim d.imm
        idx0 0 mem hsz hrng (UInt64.le_refl _) (indU32ScatterSafe_init hsz hrng hchkS) := by
    simp only [hgI0]
  rw [hresEq] at stAll hgTE
  refine ⟨pcEnd, hiEnd, hpcE, stAll, ?_⟩
  let res := indU32ScatterExec d.sOff?.isSome d.idx32 src dst off idx0 lim d.imm
    idx0 0 mem hsz hrng (UInt64.le_refl _) (indU32ScatterSafe_init hsz hrng hchkS)
  have hhi'Sz : (indSetSz hi.size hhi (indSetSz hi.size hhi
      (indSetSz hi.size hhi hi rfl d.sIdx lim hsIdx).1
      (indSetSz hi.size hhi hi rfl d.sIdx lim hsIdx).2 d.sTmp res.2 hsTmp).1
      (indSetSz hi.size hhi (indSetSz hi.size hhi hi rfl d.sIdx lim hsIdx).1
      (indSetSz hi.size hhi hi rfl d.sIdx lim hsIdx).2 d.sTmp res.2 hsTmp).2
      d.sVal d.imm hsVal).1.size = hi.size := (indSetSz ..).2
  obtain ⟨hhiE, hnsE⟩ := indMeta hszE hhi hns
  obtain ⟨hhi', hns'⟩ := indMeta hhi'Sz hhi hns
  refine ind_frameLiveAgree_of_getSlotD hLSz hnsE hhiE hns' hhi' ?_
  intro s _ _
  rw [ext_indSetSz_get_eq, ext_indSetSz_get_eq, ext_indSetSz_get_eq]
  by_cases hV : s = d.sVal
  · subst hV; simp [hgVE]
  · by_cases hT : s = d.sTmp
    · subst hT; simp [beq_eq_false_iff_ne.mpr hTV.symm, hgTE, idx0, lim, src, dst]
    · by_cases hI : s = d.sIdx
      · subst hI
        simp [beq_eq_false_iff_ne.mpr hIV.symm, beq_eq_false_iff_ne.mpr hIT.symm, hgIE, lim]
      · simp only [beq_eq_false_iff_ne.mpr hV, beq_eq_false_iff_ne.mpr hT,
          beq_eq_false_iff_ne.mpr hI, Bool.false_eq_true, ↓reduceIte]
        exact hgOE s hI hT hV

/-! ## 2. Soundness of `u32MaxSkip` -/

private theorem checkIndU32MaxSkipAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32MaxSkipDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndU32MaxSkipAt fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndU32MaxSkipHi d hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  obtain ⟨offStart, ja, jb, shCmp, skipPc, backPc, hHdr, hexLt, hBack, hSkip, hCm1, hJeq,
    hLshr, hLdT, hCmp, hSel, hTail, hLSz, hDead, hForm⟩ := checkIndU32MaxSkipAt_spec hchk
  have htailOff : offStart + 6 < d.exitOff := by
    rcases extM_tail_spec hTail with ⟨_, he, _⟩ | ⟨_, he, _, _⟩ <;> omega
  unfold execIndU32MaxSkipHi at hexec; dsimp only at hexec
  obtain ⟨_, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsIdx, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsLim, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsArr, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsSkip, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsTbl, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsMax, hexec⟩ := ext_dite_ok hexec
  have hOffExtract : ∃ off,
      (∀ sOff, d.sOff? = some sOff → getSlotD hi sOff = off) ∧
      (let maxLim : UInt64 := if d.idx32 then 0xffffffff else 0xffffffffffffffff
       if Frame.get hi d.sIdx hsIdx hhi < Frame.get hi d.sLim hsLim hhi &&
          Frame.get hi d.sLim hsLim hhi < maxLim &&
          Frame.get hi d.sMax hsMax hhi < 0xffffffffffffffff then
         let maxF := indU32MaxSkipLoop d.sOff?.isSome d.sh (Frame.get hi d.sArr hsArr hhi) off
           (Frame.get hi d.sTbl hsTbl hhi) (Frame.get hi d.sSkip hsSkip hhi)
           (Frame.get hi d.sLim hsLim hhi) mem.size.toUInt64 mem hsz rfl
           (Frame.get hi d.sIdx hsIdx hhi) (Frame.get hi d.sMax hsMax hhi)
         if maxF != 0xffffffffffffffff then
           let r1 := indSetSz hi.size hhi hi rfl d.sIdx (Frame.get hi d.sLim hsLim hhi) hsIdx
           let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sMax maxF hsMax
           KernelLinOut.ok d.exitOff r2.1 mem
         else .fallback hi mem
       else .fallback hi mem) = .ok nextOff hi' mem' := by
    cases hsO : d.sOff? with
    | none =>
      simp only [hsO] at hexec ⊢
      exact ⟨0, (fun _ h => by cases h), hexec⟩
    | some sOff =>
      simp only [hsO] at hexec
      by_cases hsOk : sOff.toNat * 8 + 7 < hi.size
      · simp only [hsOk, ↓reduceDIte] at hexec
        refine ⟨Frame.get hi sOff hsOk hhi, fun s h => ?_, ?_⟩
        · cases h; exact getSlotD_eq hsOk hhi
        · simpa [hsO] using hexec
      · simp only [hsOk, ↓reduceDIte] at hexec; cases hexec
  obtain ⟨off, hgO0, hexec⟩ := hOffExtract
  dsimp only at hexec
  obtain ⟨hpre, hexec⟩ := ext_ite_ok hexec
  obtain ⟨hneMax, hexec⟩ := ext_ite_ok hexec
  simp only [KernelLinOut.ok.injEq] at hexec
  rcases hexec with ⟨rfl, rfl, rfl⟩
  let idx0 := Frame.get hi d.sIdx hsIdx hhi
  let lim := Frame.get hi d.sLim hsLim hhi
  let arr := Frame.get hi d.sArr hsArr hhi
  let skip := Frame.get hi d.sSkip hsSkip hhi
  let tbl := Frame.get hi d.sTbl hsTbl hhi
  let max0 := Frame.get hi d.sMax hsMax hhi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
  rcases hpre with ⟨⟨hlt0, hlimMax⟩, hmax0Lt⟩
  have hCoreB : ([d.sIdx, d.sLim, d.sArr, d.sSkip, d.sTbl, d.sMax, d.sTmp, d.sCmp].all
      (·.toNat < fn.numSlots.toNat)) = true ∧
      indSlotsAllDistinct [d.sIdx, d.sLim, d.sArr, d.sSkip, d.sTbl, d.sMax, d.sTmp, d.sCmp] =
        true := by
    rcases hForm with ⟨_, _, _, hB, hD⟩ | ⟨_, _, _, _, _, _, _, _, hB, hD⟩
    · exact ⟨hB, hD⟩
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        indSlotsAllDistinct, indSlotNotIn, bne_iff_ne] at hB hD ⊢
      exact ⟨⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1,
              hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1⟩,
        ⟨hD.1.1, hD.1.2.1, hD.1.2.2.1, hD.1.2.2.2.1, hD.1.2.2.2.2.1, hD.1.2.2.2.2.2.1,
         hD.1.2.2.2.2.2.2.1⟩,
        ⟨hD.2.1.1, hD.2.1.2.1, hD.2.1.2.2.1, hD.2.1.2.2.2.1, hD.2.1.2.2.2.2.1,
         hD.2.1.2.2.2.2.2.1⟩,
        ⟨hD.2.2.1.1, hD.2.2.1.2.1, hD.2.2.1.2.2.1, hD.2.2.1.2.2.2.1, hD.2.2.1.2.2.2.2.1⟩,
        ⟨hD.2.2.2.1.1, hD.2.2.2.1.2.1, hD.2.2.2.1.2.2.1, hD.2.2.2.1.2.2.2.1⟩,
        ⟨hD.2.2.2.2.1.1, hD.2.2.2.2.1.2.1, hD.2.2.2.2.1.2.2.1⟩,
        ⟨hD.2.2.2.2.2.1.1, hD.2.2.2.2.2.1.2.1⟩,
        hD.2.2.2.2.2.2.1.1⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, indSlotsAllDistinct, indSlotNotIn, bne_iff_ne] at hCoreB
  rcases hCoreB with ⟨⟨hILt, hLLt, hALt, hSkLt, hTbLt, hMLt, hTmLt, hCmLt⟩,
    ⟨⟨hIL, hIA, hISk, hITb, hIM, hITm, hICm⟩,
     ⟨hLA, hLSk, hLTb, hLM, hLTm, hLCm⟩,
     ⟨hASk, hATb, hAM, hATm, hACm⟩,
     ⟨hSkTb, hSkM, hSkTm, hSkCm⟩,
     ⟨hTbM, hTbTm, hTbCm⟩,
     ⟨hMTm, hMCm⟩, hTmCm⟩⟩
  have hloop : ∀ (n : Nat) (pcC : USize) (hiC : ByteArray)
      (hhiC : hiC.size = hi.size) (hpcC : pcC.toNat = fn.entry.toNat + st)
      (hltC : getSlotD hiC d.sIdx < lim)
      (hn : lim.toNat - (getSlotD hiC d.sIdx).toNat = n + 1)
      (hLimC : getSlotD hiC d.sLim = lim) (hArrC : getSlotD hiC d.sArr = arr)
      (hSkipC : getSlotD hiC d.sSkip = skip) (hTblC : getSlotD hiC d.sTbl = tbl)
      (hOffC : ∀ sOff, d.sOff? = some sOff → getSlotD hiC sOff = off)
      (hresOk : indU32MaxSkipLoop d.sOff?.isSome d.sh arr off tbl skip lim
        mem.size.toUInt64 mem hsz rfl (getSlotD hiC d.sIdx) (getSlotD hiC d.sMax) ≠
        0xffffffffffffffff),
      let maxF := indU32MaxSkipLoop d.sOff?.isSome d.sh arr off tbl skip lim
        mem.size.toUInt64 mem hsz rfl (getSlotD hiC d.sIdx) (getSlotD hiC d.sMax)
      ∃ pcEnd hiEnd,
        pcEnd.toNat = fn.entry.toNat + d.exitOff ∧
        LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧
        hiEnd.size = hi.size ∧
        getSlotD hiEnd d.sIdx = lim ∧ getSlotD hiEnd d.sMax = maxF ∧
        (∀ s, s ≠ d.sIdx → s ≠ d.sMax → s ≠ d.sTmp → s ≠ d.sCmp →
          getSlotD hiEnd s = getSlotD hiC s) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pcC hiC hhiC hpcC hltC hn hLimC hArrC hSkipC hTblC hOffC hresOk
      have hhiM : hiC.size < USize.size := hhiC ▸ hhi
      have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := hhiC ▸ hns
      let iC := getSlotD hiC d.sIdx; let maxC := getSlotD hiC d.sMax
      have hUnf := hresOk
      conv at hUnf => lhs; rw [indU32MaxSkipLoop]
      dsimp only at hUnf
      let a4 := indU32Addr arr (if d.sOff?.isSome then off + iC else iC)
      by_cases h4 : indAddr4Ok mem.size.toUInt64 a4 = true
      · simp only [a4, iC] at h4; simp only [h4, ↓reduceDIte] at hUnf
        let l := ld4 mem a4.toUSize (indAddr4Ok_lt hsz h4) hsz
        have hLoad : ∃ pc1 hi1,
            pc1.toNat = fn.entry.toNat + (offStart + 1) ∧
            LocalSteps P pcC hiC mem pc1 hi1 mem ∧
            hi1.size = hi.size ∧ getSlotD hi1 d.sTmp = l ∧
            (∀ s, s ≠ d.sTmp → getSlotD hi1 s = getSlotD hiC s) := by
          rcases hForm with ⟨hsO, rfl, hld, _, _⟩ |
            ⟨sOff, a0, b0, hsO, rfl, hadd0, hcm0, hld, hBO, _⟩
          · obtain ⟨st0, hpc1⟩ := ind_step_ld4x hwf hcode hld hpcC (by omega) hsz hhiM
              (slotOk_of_lt hnsC hTmLt) (slotOk_of_lt hnsC hALt) (slotOk_of_lt hnsC hILt)
              (by simpa [a4, iC, hsO, hArrC] using indAddr4Ok_lt hsz h4)
            refine ⟨pcC + 1, _, hpc1, st0, (Frame.set_size ..).trans hhiC, ?_, ?_⟩
            · rw [getSlotD_set_same]; exact ld4_off_congr (by simp [a4, iC, hsO, hArrC]) _ _
            · intro s hne; exact getSlotD_set_ne _ _ hne
          · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
              decide_eq_true_eq] at hBO
            have hOLt : sOff.toNat < fn.numSlots.toNat := hBO.2.2.2.2.2.2.2.2
            have haddVal : getSlotD hiC a0 + getSlotD hiC b0 = off + iC := by
              rcases indCommArg?_spec hcm0 with ⟨ha0, hb0, _⟩ | ⟨hb0, ha0, _⟩
              · rw [ha0, hb0, hOffC sOff hsO, UInt64.add_comm]
              · rw [ha0, hb0, hOffC sOff hsO]
            have ha0Ok : Frame.SlotOk hiC a0 := by
              rcases indCommArg?_spec hcm0 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
                first | exact slotOk_of_lt hnsC hILt | exact slotOk_of_lt hnsC hOLt
            have hb0Ok : Frame.SlotOk hiC b0 := by
              rcases indCommArg?_spec hcm0 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
                first | exact slotOk_of_lt hnsC hOLt | exact slotOk_of_lt hnsC hILt
            obtain ⟨st0, hpc1⟩ := ind_step_addM hwf hcode hadd0 hpcC (by omega) hsz hhiM
              (slotOk_of_lt hnsC hTmLt) ha0Ok hb0Ok
            let hi0 := Frame.set hiC d.sTmp (getSlotD hiC a0 + getSlotD hiC b0)
              (slotOk_of_lt hnsC hTmLt) hhiM
            have hsz0 : hi0.size = hi.size := (Frame.set_size ..).trans hhiC
            obtain ⟨hhi0, hns0⟩ := indMeta hsz0 hhi hns
            have hgT0 : getSlotD hi0 d.sTmp = off + iC := by rw [getSlotD_set_same, haddVal]
            have hgA0 : getSlotD hi0 d.sArr = arr := by
              dsimp only [hi0]; rw [getSlotD_set_ne _ _ hATm.symm, hArrC]
            obtain ⟨st1, hpc2⟩ := ind_step_ld4x hwf hcode hld hpc1 (by omega) hsz hhi0
              (slotOk_of_lt hns0 hTmLt) (slotOk_of_lt hns0 hALt) (slotOk_of_lt hns0 hTmLt)
              (by simpa [a4, iC, hsO, hgT0, hgA0] using indAddr4Ok_lt hsz h4)
            refine ⟨pcC + 1 + 1, _, hpc2, st0.trans st1, (Frame.set_size ..).trans hsz0, ?_, ?_⟩
            · rw [getSlotD_set_same]; exact ld4_off_congr (by simp [a4, iC, hsO, hgT0, hgA0]) _ _
            · intro s hne
              rw [getSlotD_set_ne _ _ hne]; dsimp only [hi0]; rw [getSlotD_set_ne _ _ hne]
        obtain ⟨pc1, hi1, hpc1, stL, hsz1, hgT1, hgO1⟩ := hLoad
        obtain ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
        have hjaOk : Frame.SlotOk hi1 ja := by
          rcases indCommArg?_spec hCm1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
            first | exact slotOk_of_lt hns1 hTmLt | exact slotOk_of_lt hns1 hSkLt
        have hjbOk : Frame.SlotOk hi1 jb := by
          rcases indCommArg?_spec hCm1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
            first | exact slotOk_of_lt hns1 hSkLt | exact slotOk_of_lt hns1 hTmLt
        obtain ⟨stEq, hpc2⟩ := ind_step_jeq hwf hcode hJeq hpc1 (by omega) hsz hhi1 hjaOk hjbOk
        have hcmpEq : (getSlotD hi1 ja == getSlotD hi1 jb) = (l == skip) := by
          rcases indCommArg?_spec hCm1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
          · rw [hgT1, hgO1 d.sSkip hSkTm.symm, hSkipC]
          · rw [hgT1, hgO1 d.sSkip hSkTm.symm, hSkipC, ext_beq_comm]
        rw [hcmpEq] at stEq
        have hBody : ∃ pcTail hiTail max1,
            pcTail.toNat = fn.entry.toNat + (offStart + 6) ∧
            LocalSteps P pcC hiC mem pcTail hiTail mem ∧
            hiTail.size = hi.size ∧
            getSlotD hiTail d.sIdx = iC ∧ getSlotD hiTail d.sMax = max1 ∧
            (∀ s, s ≠ d.sMax → s ≠ d.sTmp → s ≠ d.sCmp → getSlotD hiTail s = getSlotD hiC s) ∧
            indU32MaxSkipLoop d.sOff?.isSome d.sh arr off tbl skip lim
              mem.size.toUInt64 mem hsz rfl iC maxC =
              (if iC + 1 < lim then
                 indU32MaxSkipLoop d.sOff?.isSome d.sh arr off tbl skip lim
                   mem.size.toUInt64 mem hsz rfl (iC + 1) max1
               else max1) := by
          by_cases hsk : (l == skip) = true
          · rw [ite_eq_left hsk] at stEq
            refine ⟨skipPc.toUSize, hi1, maxC, by rw [UInt32.toNat_toUSize, hSkip],
              stL.trans stEq, hsz1, hgO1 d.sIdx hITm.symm, hgO1 d.sMax hMTm.symm,
              fun s _ h2 _ => hgO1 s h2, ?_⟩
            conv => lhs; rw [indU32MaxSkipLoop]
            dsimp only [iC, maxC, l, a4] at hsk ⊢
            simp only [h4, ↓reduceDIte, hsk, ↓reduceIte, hltC]
          · have hskF : (l == skip) = false := Bool.eq_false_iff.mpr hsk
            rw [ite_eq_right hsk] at stEq
            dsimp only [l, a4, iC] at hskF
            simp only [hskF, Bool.false_eq_true, ↓reduceIte] at hUnf
            let aT := indU32Addr tbl (l >>> d.sh.toUInt64)
            by_cases hT : indAddr4Ok mem.size.toUInt64 aT = true
            · have hT' : indAddr4Ok mem.size.toUInt64 aT = true := hT
              dsimp only [aT, l, a4, iC] at hT'
              simp only [hT', ↓reduceDIte] at hUnf
              let lvl := ld4 mem aT.toUSize (indAddr4Ok_lt hsz hT) hsz
              let max1 := if maxC < lvl then lvl else maxC
              obtain ⟨stSh, hpc3⟩ := ext_step_lshrI hwf hcode hLshr hpc2 (by omega) hsz hhi1
                (slotOk_of_lt hns1 hTmLt) (slotOk_of_lt hns1 hTmLt)
              let hi2 := Frame.set hi1 d.sTmp (l >>> d.sh.toUInt64) (slotOk_of_lt hns1 hTmLt) hhi1
              rw [hgT1] at stSh
              have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
              obtain ⟨hhi2, hns2⟩ := indMeta hsz2 hhi hns
              have hgT2 : getSlotD hi2 d.sTmp = l >>> d.sh.toUInt64 := getSlotD_set_same ..
              have hgTb2 : getSlotD hi2 d.sTbl = tbl := by
                dsimp only [hi2]; rw [getSlotD_set_ne _ _ hTbTm.symm, hgO1 d.sTbl hTbTm.symm, hTblC]
              obtain ⟨stLd2, hpc4⟩ := ind_step_ld4x hwf hcode hLdT hpc3 (by omega) hsz hhi2
                (slotOk_of_lt hns2 hTmLt) (slotOk_of_lt hns2 hTbLt) (slotOk_of_lt hns2 hTmLt)
                (by rw [hgTb2, hgT2]; exact indAddr4Ok_lt hsz hT)
              have hld2Eq : ld4 mem (indU32Addr (getSlotD hi2 d.sTbl) (getSlotD hi2 d.sTmp)).toUSize
                  (by rw [hgTb2, hgT2]; exact indAddr4Ok_lt hsz hT) hsz = lvl :=
                ld4_off_congr (by rw [hgTb2, hgT2]) _ _
              rw [hld2Eq] at stLd2
              let hi3 := Frame.set hi2 d.sTmp lvl (slotOk_of_lt hns2 hTmLt) hhi2
              have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
              obtain ⟨hhi3, hns3⟩ := indMeta hsz3 hhi hns
              obtain ⟨stCmp, hpc5⟩ := ext_step_cmpUgt hwf hcode hCmp hpc4 (by omega) hsz hhi3
                (slotOk_of_lt hns3 hCmLt) (slotOk_of_lt hns3 hTmLt) (slotOk_of_lt hns3 hMLt)
              have hgT3 : getSlotD hi3 d.sTmp = lvl := getSlotD_set_same ..
              have hgM3 : getSlotD hi3 d.sMax = maxC := by
                dsimp only [hi3]; rw [getSlotD_set_ne _ _ hMTm.symm]
                dsimp only [hi2]; rw [getSlotD_set_ne _ _ hMTm.symm, hgO1 d.sMax hMTm.symm]
              rw [hgT3, hgM3] at stCmp
              let hi4 := Frame.set hi3 d.sCmp (VM.vmEvalCmp 4 shCmp lvl maxC)
                (slotOk_of_lt hns3 hCmLt) hhi3
              have hsz4 : hi4.size = hi.size := (Frame.set_size ..).trans hsz3
              obtain ⟨hhi4, hns4⟩ := indMeta hsz4 hhi hns
              obtain ⟨stSel, hpc6⟩ := ind_step_select hwf hcode hSel hpc5 (by omega) hsz hhi4
                (slotOk_of_lt hns4 hMLt) (slotOk_of_lt hns4 hCmLt) (slotOk_of_lt hns4 hTmLt)
                (slotOk_of_lt hns4 hMLt)
              have hselVal : (if getSlotD hi4 d.sCmp != 0 then getSlotD hi4 d.sTmp
                  else getSlotD hi4 d.sMax) = max1 := by
                have hC4 : getSlotD hi4 d.sCmp = VM.vmEvalCmp 4 shCmp lvl maxC :=
                  getSlotD_set_same ..
                have hT4 : getSlotD hi4 d.sTmp = lvl := by
                  dsimp only [hi4]; rw [getSlotD_set_ne _ _ hTmCm.symm, hgT3]
                have hM4 : getSlotD hi4 d.sMax = maxC := by
                  dsimp only [hi4]; rw [getSlotD_set_ne _ _ hMCm.symm, hgM3]
                rw [hC4, hT4, hM4, ext_vmEvalCmp_ugt_ne0]
                by_cases hltM : maxC < lvl <;> simp [max1, hltM]
              rw [hselVal] at stSel
              let hi5 := Frame.set hi4 d.sMax max1 (slotOk_of_lt hns4 hMLt) hhi4
              have hsz5 : hi5.size = hi.size := (Frame.set_size ..).trans hsz4
              have hO5 : ∀ s, s ≠ d.sMax → s ≠ d.sTmp → s ≠ d.sCmp →
                  getSlotD hi5 s = getSlotD hiC s := by
                intro s h1 h2 h3
                dsimp only [hi5]; rw [getSlotD_set_ne _ _ h1]
                dsimp only [hi4]; rw [getSlotD_set_ne _ _ h3]
                dsimp only [hi3]; rw [getSlotD_set_ne _ _ h2]
                dsimp only [hi2]; rw [getSlotD_set_ne _ _ h2, hgO1 s h2]
              refine ⟨pc1 + 1 + 1 + 1 + 1 + 1, hi5, max1, hpc6,
                (((stL.trans stEq).trans (stSh.trans stLd2)).trans (stCmp.trans stSel)),
                hsz5, hO5 d.sIdx hIM.symm hITm.symm hICm.symm, getSlotD_set_same .., hO5, ?_⟩
              conv => lhs; rw [indU32MaxSkipLoop]
              dsimp only [iC, maxC, max1, lvl, aT, l, a4]
              simp only [h4, ↓reduceDIte, hskF, Bool.false_eq_true, ↓reduceIte, hT', hltC]
            · dsimp only [aT, l, a4, iC] at hT; simp only [hT] at hUnf; exact absurd rfl hUnf
        obtain ⟨pcTail, hiTail, max1, hpcT, stBody, hszT, hgIT, hgMT, hgOT, hLoopEq⟩ := hBody
        obtain ⟨hhiT, hnsT⟩ := indMeta hszT hhi hns
        have hgLT : getSlotD hiTail d.sLim = lim := by
          rw [hgOT d.sLim hLM.symm hLTm.symm hLCm.symm, hLimC]
        obtain ⟨pcNext, stTail, hpcNext⟩ := ext_step_tail hwf hcode hTail hexLt hpcT hsz hhiT
          (slotOk_of_lt hnsT hILt) (slotOk_of_lt hnsT hLLt) hIL.symm
          (by rw [hgIT, hgLT]; exact hltC) (by rw [hgLT]; exact hlimMax)
        rw [hgIT, hgLT] at hpcNext; rw [hgIT] at stTail
        let hiN := Frame.set hiTail d.sIdx (iC + 1) (slotOk_of_lt hnsT hILt) hhiT
        have hszN : hiN.size = hi.size := (Frame.set_size ..).trans hszT
        have haddN := ind_u64_add1_toNat hltC
        by_cases hlt1 : iC + 1 < lim
        · simp only [hlt1, ↓reduceIte] at hpcNext hLoopEq
          have hgIN : getSlotD hiN d.sIdx = iC + 1 := getSlotD_set_same ..
          have hgMN : getSlotD hiN d.sMax = max1 := by
            dsimp only [hiN]; rw [getSlotD_set_ne _ _ hIM, hgMT]
          have hON : ∀ s, s ≠ d.sIdx → s ≠ d.sMax → s ≠ d.sTmp → s ≠ d.sCmp →
              getSlotD hiN s = getSlotD hiC s := by
            intro s h1 h2 h3 h4; dsimp only [hiN]; rw [getSlotD_set_ne _ _ h1, hgOT s h2 h3 h4]
          have hOffN : ∀ sOff, d.sOff? = some sOff → getSlotD hiN sOff = off := by
            intro sOff hsO
            rcases hForm with ⟨hN, _⟩ | ⟨sOff', _, _, hS, _, _, _, _, _, hDO⟩
            · rw [hN] at hsO; cases hsO
            · rw [hS] at hsO; cases hsO
              simp only [indSlotsAllDistinct, indSlotNotIn, List.all_cons, List.all_nil,
                Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hDO
              rw [hON sOff hDO.1.2.2.2.2.2.2.2 hDO.2.2.2.2.2.1.2.2
                hDO.2.2.2.2.2.2.1.2 hDO.2.2.2.2.2.2.2]
              exact hOffC sOff hS
          have hlt1N : (iC + 1).toNat < lim.toNat := hlt1
          have haddN' : (iC + 1).toNat = (getSlotD hiC d.sIdx).toNat + 1 := haddN
          have hn1 : lim.toNat - (iC + 1).toNat = (n - 1) + 1 := by omega
          obtain ⟨pcEnd, hiEnd, hpcE, stR, hszE, hgIE, hgME, hgOE⟩ :=
            ih (n - 1) (by omega) pcNext hiN hszN
              (by rw [hpcNext, UInt32.toNat_toUSize, hBack])
              (by rw [hgIN]; exact hlt1) (by rw [hgIN]; exact hn1)
              (by rw [hON d.sLim hIL hLM.symm hLTm.symm hLCm.symm]; exact hLimC)
              (by rw [hON d.sArr hIA hAM.symm hATm.symm hACm.symm]; exact hArrC)
              (by rw [hON d.sSkip hISk hSkM.symm hSkTm.symm hSkCm.symm]; exact hSkipC)
              (by rw [hON d.sTbl hITb hTbM.symm hTbTm.symm hTbCm.symm]; exact hTblC)
              hOffN (by rw [hgIN, hgMN, ← hLoopEq]; exact hresOk)
          refine ⟨pcEnd, hiEnd, hpcE, (stBody.trans stTail).trans stR, hszE, hgIE, ?_, ?_⟩
          · rw [hLoopEq, ← hgIN, ← hgMN]; exact hgME
          · intro s h1 h2 h3 h4; rw [hgOE s h1 h2 h3 h4, hON s h1 h2 h3 h4]
        · simp only [hlt1, ↓reduceIte] at hpcNext hLoopEq
          have hi1Eq : iC + 1 = lim := UInt64.toNat.inj (by
            have hltN : (getSlotD hiC d.sIdx).toNat < lim.toNat := hltC
            have haddN' : (iC + 1).toNat = (getSlotD hiC d.sIdx).toNat + 1 := haddN
            have : ¬ (iC + 1).toNat < lim.toNat := hlt1; omega)
          refine ⟨pcNext, hiN, hpcNext, stBody.trans stTail, hszN,
            by rw [getSlotD_set_same, hi1Eq],
            by dsimp only [hiN]; rw [hLoopEq, getSlotD_set_ne _ _ hIM, hgMT],
            fun s h1 h2 h3 h4 => by dsimp only [hiN]; rw [getSlotD_set_ne _ _ h1, hgOT s h2 h3 h4]⟩
      · simp only [a4, iC] at h4; simp only [h4] at hUnf; exact absurd rfl hUnf
  have hgI0 : getSlotD hi d.sIdx = idx0 := getSlotD_eq hsIdx hhi
  have hgL0 : getSlotD hi d.sLim = lim := getSlotD_eq hsLim hhi
  have hgA0 : getSlotD hi d.sArr = arr := getSlotD_eq hsArr hhi
  have hgSk0 : getSlotD hi d.sSkip = skip := getSlotD_eq hsSkip hhi
  have hgTb0 : getSlotD hi d.sTbl = tbl := getSlotD_eq hsTbl hhi
  have hgM0 : getSlotD hi d.sMax = max0 := getSlotD_eq hsMax hhi
  have hn0 : lim.toNat - idx0.toNat = (lim.toNat - idx0.toNat - 1) + 1 := by
    have : idx0.toNat < lim.toNat := hlt0; omega
  obtain ⟨pcEnd, hiEnd, hpcE, stAll, hszE, hgIE, hgME, hgOE⟩ :=
    hloop (lim.toNat - idx0.toNat - 1) pc hi rfl (by rwa [← hHdr])
      (by rw [hgI0]; exact hlt0) (by rw [hgI0]; exact hn0)
      hgL0 hgA0 hgSk0 hgTb0 hgO0
      (by rw [hgI0, hgM0]; exact bne_iff_ne.mp hneMax)
  rw [hgI0, hgM0] at hgME
  refine ⟨pcEnd, hiEnd, hpcE, stAll, ?_⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDead
  let maxF := indU32MaxSkipLoop d.sOff?.isSome d.sh arr off tbl skip lim
    mem.size.toUInt64 mem hsz rfl idx0 max0
  have hhi'Sz : (indSetSz hi.size hhi (indSetSz hi.size hhi hi rfl d.sIdx lim hsIdx).1
      (indSetSz hi.size hhi hi rfl d.sIdx lim hsIdx).2 d.sMax maxF hsMax).1.size = hi.size :=
    (indSetSz ..).2
  obtain ⟨hhiE, hnsE⟩ := indMeta hszE hhi hns
  obtain ⟨hhi', hns'⟩ := indMeta hhi'Sz hhi hns
  refine ind_frameLiveAgree_of_getSlotD hLSz hnsE hhiE hns' hhi' ?_
  intro s hs hlive
  rw [ext_indSetSz_get_eq, ext_indSetSz_get_eq]
  have hNeTm : s ≠ d.sTmp := fun heq => by subst heq; rw [hDead.1] at hlive; cases hlive
  have hNeCm : s ≠ d.sCmp := fun heq => by subst heq; rw [hDead.2] at hlive; cases hlive
  by_cases hM : s = d.sMax
  · subst hM; simp [hgME, arr, tbl, skip, lim, idx0, max0]
  · by_cases hI : s = d.sIdx
    · subst hI; simp [beq_eq_false_iff_ne.mpr hIM.symm, hgIE, lim]
    · simp only [beq_eq_false_iff_ne.mpr hM, beq_eq_false_iff_ne.mpr hI, Bool.false_eq_true,
        ↓reduceIte]
      exact hgOE s hI hM hNeTm hNeCm

/-! ## 3. Soundness of `u32MaxGuard` -/

private theorem checkIndU32MaxGuardAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32MaxGuardDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndU32MaxGuardAt fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndU32MaxGuardHi d hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  obtain ⟨shCmp, negPc, skipPc, backPc, hHdr, hexLt, hBack, hNeg, hSkip, hLdA, hLdV, hJslt, hMov,
    hJmp, hLshr, hLdT, hCmp, hSelB, hSelM, hTail, hLSz, hDead, hBnd, hDisj⟩ :=
    checkIndU32MaxGuardAt_spec hchk
  have htailOff : st + 10 < d.exitOff := by
    rcases extM_tail_spec hTail with ⟨_, he, _⟩ | ⟨_, he, _, _⟩ <;> omega
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    indSlotsAllDistinct, indSlotNotIn, bne_iff_ne] at hBnd hDisj
  rcases hBnd with ⟨hILt, hLLt, hALt, hVLt, hTbLt, hBsLt, hMLt, hTmLt, hCmLt⟩
  rcases hDisj with ⟨⟨hIL, hIA, hIV, hITb, hIBs, hIM, hITm, hICm⟩,
    ⟨hLA, hLV, hLTb, hLBs, hLM, hLTm, hLCm⟩,
    ⟨hAV, hATb, hABs, hAM, hATm, hACm⟩,
    ⟨hVTb, hVBs, hVM, hVTm, hVCm⟩,
    ⟨hTbBs, hTbM, hTbTm, hTbCm⟩,
    ⟨hBsM, hBsTm, hBsCm⟩,
    ⟨hMTm, hMCm⟩, hTmCm⟩
  unfold execIndU32MaxGuardHi at hexec; dsimp only at hexec
  obtain ⟨_, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsIdx, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsLim, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsArr, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsVals, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsTbl, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsBest, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hsMax, hexec⟩ := ext_dite_ok hexec
  obtain ⟨hpre, hexec⟩ := ext_ite_ok hexec
  let idx0 := Frame.get hi d.sIdx hsIdx hhi
  let lim := Frame.get hi d.sLim hsLim hhi
  let arr := Frame.get hi d.sArr hsArr hhi
  let vals := Frame.get hi d.sVals hsVals hhi
  let tbl := Frame.get hi d.sTbl hsTbl hhi
  let best0 := Frame.get hi d.sBest hsBest hhi
  let max0 := Frame.get hi d.sMax hsMax hhi
  cases hRes : indU32MaxGuardLoop d.sh arr vals tbl lim mem.size.toUInt64 mem hsz rfl
      idx0 best0 max0 with
  | none => rw [hRes] at hexec; cases hexec
  | some p =>
    rcases p with ⟨bestF, maxF⟩
    rw [hRes] at hexec; simp only [KernelLinOut.ok.injEq] at hexec
    rcases hexec with ⟨rfl, rfl, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
    rcases hpre with ⟨hlt0, hlimMax⟩
    have hloop : ∀ (n : Nat) (pcC : USize) (hiC : ByteArray) (bF mF : UInt64)
        (hhiC : hiC.size = hi.size) (hpcC : pcC.toNat = fn.entry.toNat + st)
        (hltC : getSlotD hiC d.sIdx < lim)
        (hn : lim.toNat - (getSlotD hiC d.sIdx).toNat = n + 1)
        (hLimC : getSlotD hiC d.sLim = lim) (hArrC : getSlotD hiC d.sArr = arr)
        (hValsC : getSlotD hiC d.sVals = vals) (hTblC : getSlotD hiC d.sTbl = tbl)
        (hLoopRes : indU32MaxGuardLoop d.sh arr vals tbl lim mem.size.toUInt64 mem hsz rfl
          (getSlotD hiC d.sIdx) (getSlotD hiC d.sBest) (getSlotD hiC d.sMax) = some (bF, mF)),
        ∃ pcEnd hiEnd,
          pcEnd.toNat = fn.entry.toNat + d.exitOff ∧
          LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧
          hiEnd.size = hi.size ∧
          getSlotD hiEnd d.sIdx = lim ∧ getSlotD hiEnd d.sBest = bF ∧ getSlotD hiEnd d.sMax = mF ∧
          (∀ s, s ≠ d.sIdx → s ≠ d.sBest → s ≠ d.sMax → s ≠ d.sTmp → s ≠ d.sCmp →
            getSlotD hiEnd s = getSlotD hiC s) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro pcC hiC bF mF hhiC hpcC hltC hn hLimC hArrC hValsC hTblC hLoopRes
        have hhiM : hiC.size < USize.size := hhiC ▸ hhi
        have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := hhiC ▸ hns
        let iC := getSlotD hiC d.sIdx
        let bestC := getSlotD hiC d.sBest; let maxC := getSlotD hiC d.sMax
        have hUnf := hLoopRes
        conv at hUnf => lhs; rw [indU32MaxGuardLoop]
        dsimp only at hUnf
        by_cases h4 : indAddr4Ok mem.size.toUInt64 (indU32Addr arr iC) = true
        · simp only [iC] at h4; simp only [h4, ↓reduceDIte] at hUnf
          let l := ld4 mem (indU32Addr arr iC).toUSize (indAddr4Ok_lt hsz h4) hsz
          by_cases h1 : indAddr1Ok mem.size.toUInt64 (vals + l) = true
          · have h1' : indAddr1Ok mem.size.toUInt64 (vals + l) = true := h1
            dsimp only [l, iC] at h1'
            simp only [h1', ↓reduceDIte] at hUnf
            let b := ld1 mem (vals + l).toUSize (indAddr1Ok_lt hsz h1)
            obtain ⟨st0, hpc1⟩ := ind_step_ld4x hwf hcode hLdA hpcC (by omega) hsz hhiM
              (slotOk_of_lt hnsC hTmLt) (slotOk_of_lt hnsC hALt) (slotOk_of_lt hnsC hILt)
              (by rw [hArrC]; exact indAddr4Ok_lt hsz h4)
            have hld0Eq : ld4 mem (indU32Addr (getSlotD hiC d.sArr) (getSlotD hiC d.sIdx)).toUSize
                (by rw [hArrC]; exact indAddr4Ok_lt hsz h4) hsz = l :=
              ld4_off_congr (by rw [hArrC]) _ _
            rw [hld0Eq] at st0
            let hi1 := Frame.set hiC d.sTmp l (slotOk_of_lt hnsC hTmLt) hhiM
            have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hhiC
            obtain ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
            have hgT1 : getSlotD hi1 d.sTmp = l := getSlotD_set_same ..
            have hgV1 : getSlotD hi1 d.sVals = vals := by
              dsimp only [hi1]; rw [getSlotD_set_ne _ _ hVTm.symm, hValsC]
            obtain ⟨st1, hpc2⟩ := ind_step_ld1x hwf hcode hLdV hpc1 (by omega) hsz hhi1
              (slotOk_of_lt hns1 hCmLt) (slotOk_of_lt hns1 hVLt) (slotOk_of_lt hns1 hTmLt)
              (by rw [hgV1, hgT1]; exact indAddr1Ok_lt hsz h1)
            have hld1Eq : ld1 mem (getSlotD hi1 d.sVals + getSlotD hi1 d.sTmp).toUSize
                (by rw [hgV1, hgT1]; exact indAddr1Ok_lt hsz h1) = b :=
              ld1_off_congr (by rw [hgV1, hgT1]) _ _
            rw [hld1Eq] at st1
            let hi2 := Frame.set hi1 d.sCmp b (slotOk_of_lt hns1 hCmLt) hhi1
            have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
            obtain ⟨hhi2, hns2⟩ := indMeta hsz2 hhi hns
            obtain ⟨st2, hpc3⟩ := ext_step_jslt8 hwf hcode hJslt hpc2 (by omega) hsz hhi2
              (slotOk_of_lt hns2 hCmLt)
            have hgC2 : getSlotD hi2 d.sCmp = b := getSlotD_set_same ..
            rw [hgC2] at st2
            have hBody : ∃ pcTail hiTail best1 max1,
                pcTail.toNat = fn.entry.toNat + (st + 10) ∧
                LocalSteps P pcC hiC mem pcTail hiTail mem ∧
                hiTail.size = hi.size ∧
                getSlotD hiTail d.sIdx = iC ∧ getSlotD hiTail d.sBest = best1 ∧
                getSlotD hiTail d.sMax = max1 ∧
                (∀ s, s ≠ d.sBest → s ≠ d.sMax → s ≠ d.sTmp → s ≠ d.sCmp →
                  getSlotD hiTail s = getSlotD hiC s) ∧
                (if iC + 1 < lim then
                   indU32MaxGuardLoop d.sh arr vals tbl lim mem.size.toUInt64 mem hsz rfl
                     (iC + 1) best1 max1
                 else some (best1, max1)) = some (bF, mF) := by
              by_cases hneg : ((b &&& 0x80) != 0) = true
              · rw [ite_eq_left hneg] at st2
                have hneg' : ((b &&& 0x80) != 0) = true := hneg
                dsimp only [b, l, iC] at hneg'
                simp only [hneg', ↓reduceIte] at hUnf
                let aT := indU32Addr tbl (l >>> d.sh.toUInt64)
                by_cases hT : indAddr4Ok mem.size.toUInt64 aT = true
                · have hT' : indAddr4Ok mem.size.toUInt64 aT = true := hT
                  dsimp only [aT, l, iC] at hT'
                  simp only [hT', ↓reduceDIte, hltC] at hUnf
                  let lvl := ld4 mem aT.toUSize (indAddr4Ok_lt hsz hT) hsz
                  let best1 := if maxC < lvl then iC else bestC
                  let max1 := if maxC < lvl then lvl else maxC
                  have hpcNeg : negPc.toUSize.toNat = fn.entry.toNat + (st + 5) := by
                    rw [UInt32.toNat_toUSize, hNeg]
                  obtain ⟨st5, hpc6⟩ := ext_step_lshrI hwf hcode hLshr hpcNeg (by omega) hsz hhi2
                    (slotOk_of_lt hns2 hTmLt) (slotOk_of_lt hns2 hTmLt)
                  have hgT2 : getSlotD hi2 d.sTmp = l := by
                    dsimp only [hi2]; rw [getSlotD_set_ne _ _ hTmCm.symm, hgT1]
                  rw [hgT2] at st5
                  let hi3 := Frame.set hi2 d.sTmp (l >>> d.sh.toUInt64)
                    (slotOk_of_lt hns2 hTmLt) hhi2
                  have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
                  obtain ⟨hhi3, hns3⟩ := indMeta hsz3 hhi hns
                  have hgT3 : getSlotD hi3 d.sTmp = l >>> d.sh.toUInt64 := getSlotD_set_same ..
                  have hgTb3 : getSlotD hi3 d.sTbl = tbl := by
                    dsimp only [hi3]; rw [getSlotD_set_ne _ _ hTbTm.symm]
                    dsimp only [hi2]; rw [getSlotD_set_ne _ _ hTbCm.symm]
                    dsimp only [hi1]; rw [getSlotD_set_ne _ _ hTbTm.symm, hTblC]
                  obtain ⟨st6, hpc7⟩ := ind_step_ld4x hwf hcode hLdT hpc6 (by omega) hsz hhi3
                    (slotOk_of_lt hns3 hTmLt) (slotOk_of_lt hns3 hTbLt) (slotOk_of_lt hns3 hTmLt)
                    (by rw [hgTb3, hgT3]; exact indAddr4Ok_lt hsz hT)
                  have hld6Eq : ld4 mem
                        (indU32Addr (getSlotD hi3 d.sTbl) (getSlotD hi3 d.sTmp)).toUSize
                      (by rw [hgTb3, hgT3]; exact indAddr4Ok_lt hsz hT) hsz = lvl :=
                    ld4_off_congr (by rw [hgTb3, hgT3]) _ _
                  rw [hld6Eq] at st6
                  let hi4 := Frame.set hi3 d.sTmp lvl (slotOk_of_lt hns3 hTmLt) hhi3
                  have hsz4 : hi4.size = hi.size := (Frame.set_size ..).trans hsz3
                  obtain ⟨hhi4, hns4⟩ := indMeta hsz4 hhi hns
                  obtain ⟨st7, hpc8⟩ := ext_step_cmpUgt hwf hcode hCmp hpc7 (by omega) hsz hhi4
                    (slotOk_of_lt hns4 hCmLt) (slotOk_of_lt hns4 hTmLt) (slotOk_of_lt hns4 hMLt)
                  have hgT4 : getSlotD hi4 d.sTmp = lvl := getSlotD_set_same ..
                  have hgM4 : getSlotD hi4 d.sMax = maxC := by
                    dsimp only [hi4]; rw [getSlotD_set_ne _ _ hMTm.symm]
                    dsimp only [hi3]; rw [getSlotD_set_ne _ _ hMTm.symm]
                    dsimp only [hi2]; rw [getSlotD_set_ne _ _ hMCm.symm]
                    dsimp only [hi1]; rw [getSlotD_set_ne _ _ hMTm.symm]
                  rw [hgT4, hgM4] at st7
                  let hi5 := Frame.set hi4 d.sCmp (VM.vmEvalCmp 4 shCmp lvl maxC)
                    (slotOk_of_lt hns4 hCmLt) hhi4
                  have hsz5 : hi5.size = hi.size := (Frame.set_size ..).trans hsz4
                  obtain ⟨hhi5, hns5⟩ := indMeta hsz5 hhi hns
                  obtain ⟨st8, hpc9⟩ := ind_step_select hwf hcode hSelB hpc8 (by omega) hsz hhi5
                    (slotOk_of_lt hns5 hBsLt) (slotOk_of_lt hns5 hCmLt) (slotOk_of_lt hns5 hILt)
                    (slotOk_of_lt hns5 hBsLt)
                  have hC5 : getSlotD hi5 d.sCmp = VM.vmEvalCmp 4 shCmp lvl maxC :=
                    getSlotD_set_same ..
                  have hI5 : getSlotD hi5 d.sIdx = iC := by
                    dsimp only [hi5]; rw [getSlotD_set_ne _ _ hICm.symm]
                    dsimp only [hi4]; rw [getSlotD_set_ne _ _ hITm.symm]
                    dsimp only [hi3]; rw [getSlotD_set_ne _ _ hITm.symm]
                    dsimp only [hi2]; rw [getSlotD_set_ne _ _ hICm.symm]
                    dsimp only [hi1]; rw [getSlotD_set_ne _ _ hITm.symm]
                  have hBs5 : getSlotD hi5 d.sBest = bestC := by
                    dsimp only [hi5]; rw [getSlotD_set_ne _ _ hBsCm.symm]
                    dsimp only [hi4]; rw [getSlotD_set_ne _ _ hBsTm.symm]
                    dsimp only [hi3]; rw [getSlotD_set_ne _ _ hBsTm.symm]
                    dsimp only [hi2]; rw [getSlotD_set_ne _ _ hBsCm.symm]
                    dsimp only [hi1]; rw [getSlotD_set_ne _ _ hBsTm.symm]
                  have hselBVal : (if getSlotD hi5 d.sCmp != 0 then getSlotD hi5 d.sIdx
                      else getSlotD hi5 d.sBest) = best1 := by
                    rw [hC5, hI5, hBs5, ext_vmEvalCmp_ugt_ne0]
                    by_cases hltM : maxC < lvl <;> simp [best1, hltM]
                  rw [hselBVal] at st8
                  let hi6 := Frame.set hi5 d.sBest best1 (slotOk_of_lt hns5 hBsLt) hhi5
                  have hsz6 : hi6.size = hi.size := (Frame.set_size ..).trans hsz5
                  obtain ⟨hhi6, hns6⟩ := indMeta hsz6 hhi hns
                  obtain ⟨st9, hpc10⟩ := ind_step_select hwf hcode hSelM hpc9 (by omega) hsz hhi6
                    (slotOk_of_lt hns6 hMLt) (slotOk_of_lt hns6 hCmLt) (slotOk_of_lt hns6 hTmLt)
                    (slotOk_of_lt hns6 hMLt)
                  have hselMVal : (if getSlotD hi6 d.sCmp != 0 then getSlotD hi6 d.sTmp
                      else getSlotD hi6 d.sMax) = max1 := by
                    have hC6 : getSlotD hi6 d.sCmp = VM.vmEvalCmp 4 shCmp lvl maxC := by
                      dsimp only [hi6]; rw [getSlotD_set_ne _ _ hBsCm, hC5]
                    have hT6 : getSlotD hi6 d.sTmp = lvl := by
                      dsimp only [hi6]; rw [getSlotD_set_ne _ _ hBsTm]
                      dsimp only [hi5]; rw [getSlotD_set_ne _ _ hTmCm.symm, hgT4]
                    have hM6 : getSlotD hi6 d.sMax = maxC := by
                      dsimp only [hi6]; rw [getSlotD_set_ne _ _ hBsM]
                      dsimp only [hi5]; rw [getSlotD_set_ne _ _ hMCm.symm, hgM4]
                    rw [hC6, hT6, hM6, ext_vmEvalCmp_ugt_ne0]
                    by_cases hltM : maxC < lvl <;> simp [max1, hltM]
                  rw [hselMVal] at st9
                  let hi7 := Frame.set hi6 d.sMax max1 (slotOk_of_lt hns6 hMLt) hhi6
                  have hsz7 : hi7.size = hi.size := (Frame.set_size ..).trans hsz6
                  have hO7 : ∀ s, s ≠ d.sBest → s ≠ d.sMax → s ≠ d.sTmp → s ≠ d.sCmp →
                      getSlotD hi7 s = getSlotD hiC s := by
                    intro s h1 h2 h3 h4
                    dsimp only [hi7]; rw [getSlotD_set_ne _ _ h2]
                    dsimp only [hi6]; rw [getSlotD_set_ne _ _ h1]
                    dsimp only [hi5]; rw [getSlotD_set_ne _ _ h4]
                    dsimp only [hi4]; rw [getSlotD_set_ne _ _ h3]
                    dsimp only [hi3]; rw [getSlotD_set_ne _ _ h3]
                    dsimp only [hi2]; rw [getSlotD_set_ne _ _ h4]
                    dsimp only [hi1]; rw [getSlotD_set_ne _ _ h3]
                  refine ⟨negPc.toUSize + 1 + 1 + 1 + 1 + 1, hi7, best1, max1, hpc10,
                    (((st0.trans st1).trans st2).trans ((st5.trans st6).trans st7)).trans
                      (st8.trans st9),
                    hsz7, hO7 d.sIdx hIBs.symm hIM.symm hITm.symm hICm.symm,
                    by dsimp only [hi7]; rw [getSlotD_set_ne _ _ hBsM.symm, getSlotD_set_same],
                    getSlotD_set_same .., hO7, hUnf⟩
                · dsimp only [aT, l, iC] at hT; simp only [hT] at hUnf; cases hUnf
              · rw [ite_eq_right hneg] at st2
                have hneg' : ¬ ((b &&& 0x80) != 0) = true := hneg
                dsimp only [b, l, iC] at hneg'
                simp only [hneg', hltC, ↓reduceDIte] at hUnf
                obtain ⟨st3, hpc4⟩ := ind_step_mov hwf hcode hMov hpc3 (by omega) hsz hhi2
                  (slotOk_of_lt hns2 hBsLt) (slotOk_of_lt hns2 hILt)
                have hgI2 : getSlotD hi2 d.sIdx = iC := by
                  dsimp only [hi2]; rw [getSlotD_set_ne _ _ hICm.symm]
                  dsimp only [hi1]; rw [getSlotD_set_ne _ _ hITm.symm]
                rw [hgI2] at st3
                let hi3 := Frame.set hi2 d.sBest iC (slotOk_of_lt hns2 hBsLt) hhi2
                have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
                obtain ⟨hhi3, _⟩ := indMeta hsz3 hhi hns
                have st4 := ind_step_jmp hcode hJmp hpc4 hsz hhi3
                have hO3 : ∀ s, s ≠ d.sBest → s ≠ d.sMax → s ≠ d.sTmp → s ≠ d.sCmp →
                    getSlotD hi3 s = getSlotD hiC s := by
                  intro s h1 _ h3 h4
                  dsimp only [hi3]; rw [getSlotD_set_ne _ _ h1]
                  dsimp only [hi2]; rw [getSlotD_set_ne _ _ h4]
                  dsimp only [hi1]; rw [getSlotD_set_ne _ _ h3]
                refine ⟨skipPc.toUSize, hi3, iC, maxC, by rw [UInt32.toNat_toUSize, hSkip],
                  ((st0.trans st1).trans st2).trans (st3.trans st4), hsz3,
                  hO3 d.sIdx hIBs.symm hIM.symm hITm.symm hICm.symm, getSlotD_set_same ..,
                  by dsimp only [hi3]; rw [getSlotD_set_ne _ _ hBsM]
                     dsimp only [hi2]; rw [getSlotD_set_ne _ _ hMCm.symm]
                     dsimp only [hi1]; rw [getSlotD_set_ne _ _ hMTm.symm],
                  hO3, hUnf⟩
            obtain ⟨pcTail, hiTail, best1, max1, hpcT, stBody, hszT, hgIT, hgBsT, hgMT, hgOT,
              hNextRes⟩ := hBody
            obtain ⟨hhiT, hnsT⟩ := indMeta hszT hhi hns
            have hgLT : getSlotD hiTail d.sLim = lim := by
              rw [hgOT d.sLim hLBs.symm hLM.symm hLTm.symm hLCm.symm, hLimC]
            obtain ⟨pcNext, stTail, hpcNext⟩ := ext_step_tail hwf hcode hTail hexLt hpcT hsz hhiT
              (slotOk_of_lt hnsT hILt) (slotOk_of_lt hnsT hLLt) hIL.symm
              (by rw [hgIT, hgLT]; exact hltC) (by rw [hgLT]; exact hlimMax)
            rw [hgIT, hgLT] at hpcNext; rw [hgIT] at stTail
            let hiN := Frame.set hiTail d.sIdx (iC + 1) (slotOk_of_lt hnsT hILt) hhiT
            have hszN : hiN.size = hi.size := (Frame.set_size ..).trans hszT
            have haddN := ind_u64_add1_toNat hltC
            by_cases hlt1 : iC + 1 < lim
            · simp only [hlt1, ↓reduceIte] at hpcNext hNextRes
              have hgIN : getSlotD hiN d.sIdx = iC + 1 := getSlotD_set_same ..
              have hgBsN : getSlotD hiN d.sBest = best1 := by
                dsimp only [hiN]; rw [getSlotD_set_ne _ _ hIBs, hgBsT]
              have hgMN : getSlotD hiN d.sMax = max1 := by
                dsimp only [hiN]; rw [getSlotD_set_ne _ _ hIM, hgMT]
              have hON : ∀ s, s ≠ d.sIdx → s ≠ d.sBest → s ≠ d.sMax → s ≠ d.sTmp → s ≠ d.sCmp →
                  getSlotD hiN s = getSlotD hiC s := by
                intro s h1 h2 h3 h4 h5
                dsimp only [hiN]; rw [getSlotD_set_ne _ _ h1, hgOT s h2 h3 h4 h5]
              have hlt1N : (iC + 1).toNat < lim.toNat := hlt1
              have haddN' : (iC + 1).toNat = (getSlotD hiC d.sIdx).toNat + 1 := haddN
              have hn1 : lim.toNat - (iC + 1).toNat = (n - 1) + 1 := by omega
              obtain ⟨pcEnd, hiEnd, hpcE, stR, hszE, hgIE, hgBsE, hgME, hgOE⟩ :=
                ih (n - 1) (by omega) pcNext hiN bF mF hszN
                  (by rw [hpcNext, UInt32.toNat_toUSize, hBack])
                  (by rw [hgIN]; exact hlt1) (by rw [hgIN]; exact hn1)
                  (by rw [hON d.sLim hIL hLBs.symm hLM.symm hLTm.symm hLCm.symm]; exact hLimC)
                  (by rw [hON d.sArr hIA hABs.symm hAM.symm hATm.symm hACm.symm]; exact hArrC)
                  (by rw [hON d.sVals hIV hVBs.symm hVM.symm hVTm.symm hVCm.symm]; exact hValsC)
                  (by rw [hON d.sTbl hITb hTbBs.symm hTbM.symm hTbTm.symm hTbCm.symm]; exact hTblC)
                  (by rw [hgIN, hgBsN, hgMN]; exact hNextRes)
              exact ⟨pcEnd, hiEnd, hpcE, (stBody.trans stTail).trans stR, hszE, hgIE, hgBsE, hgME,
                fun s h1 h2 h3 h4 h5 => by rw [hgOE s h1 h2 h3 h4 h5, hON s h1 h2 h3 h4 h5]⟩
            · simp only [hlt1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpcNext hNextRes
              rcases hNextRes with ⟨rfl, rfl⟩
              have hi1Eq : iC + 1 = lim := UInt64.toNat.inj (by
                have hltN : (getSlotD hiC d.sIdx).toNat < lim.toNat := hltC
                have haddN' : (iC + 1).toNat = (getSlotD hiC d.sIdx).toNat + 1 := haddN
                have : ¬ (iC + 1).toNat < lim.toNat := hlt1; omega)
              refine ⟨pcNext, hiN, hpcNext, stBody.trans stTail, hszN,
                by rw [getSlotD_set_same, hi1Eq],
                by dsimp only [hiN]; rw [getSlotD_set_ne _ _ hIBs, hgBsT],
                by dsimp only [hiN]; rw [getSlotD_set_ne _ _ hIM, hgMT],
                fun s h1 h2 h3 h4 h5 => by
                  dsimp only [hiN]; rw [getSlotD_set_ne _ _ h1, hgOT s h2 h3 h4 h5]⟩
          · dsimp only [l, iC] at h1; simp only [h1] at hUnf; cases hUnf
        · simp only [iC] at h4; simp only [h4] at hUnf; cases hUnf
    have hgI0 : getSlotD hi d.sIdx = idx0 := getSlotD_eq hsIdx hhi
    have hgL0 : getSlotD hi d.sLim = lim := getSlotD_eq hsLim hhi
    have hgA0 : getSlotD hi d.sArr = arr := getSlotD_eq hsArr hhi
    have hgV0 : getSlotD hi d.sVals = vals := getSlotD_eq hsVals hhi
    have hgTb0 : getSlotD hi d.sTbl = tbl := getSlotD_eq hsTbl hhi
    have hgBs0 : getSlotD hi d.sBest = best0 := getSlotD_eq hsBest hhi
    have hgM0 : getSlotD hi d.sMax = max0 := getSlotD_eq hsMax hhi
    have hn0 : lim.toNat - idx0.toNat = (lim.toNat - idx0.toNat - 1) + 1 := by
      have : idx0.toNat < lim.toNat := hlt0; omega
    obtain ⟨pcEnd, hiEnd, hpcE, stAll, hszE, hgIE, hgBsE, hgME, hgOE⟩ :=
      hloop (lim.toNat - idx0.toNat - 1) pc hi bestF maxF rfl (by rwa [← hHdr])
        (by rw [hgI0]; exact hlt0) (by rw [hgI0]; exact hn0)
        hgL0 hgA0 hgV0 hgTb0 (by rw [hgI0, hgBs0, hgM0]; exact hRes)
    refine ⟨pcEnd, hiEnd, hpcE, stAll, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDead
    have hhi'Sz : (indSetSz hi.size hhi (indSetSz hi.size hhi
        (indSetSz hi.size hhi hi rfl d.sIdx lim hsIdx).1
        (indSetSz hi.size hhi hi rfl d.sIdx lim hsIdx).2 d.sBest bestF hsBest).1
        (indSetSz hi.size hhi (indSetSz hi.size hhi hi rfl d.sIdx lim hsIdx).1
        (indSetSz hi.size hhi hi rfl d.sIdx lim hsIdx).2 d.sBest bestF hsBest).2
        d.sMax maxF hsMax).1.size = hi.size := (indSetSz ..).2
    obtain ⟨hhiE, hnsE⟩ := indMeta hszE hhi hns
    obtain ⟨hhi', hns'⟩ := indMeta hhi'Sz hhi hns
    refine ind_frameLiveAgree_of_getSlotD hLSz hnsE hhiE hns' hhi' ?_
    intro s hs hlive
    rw [ext_indSetSz_get_eq, ext_indSetSz_get_eq, ext_indSetSz_get_eq]
    have hNeTm : s ≠ d.sTmp := fun heq => by subst heq; rw [hDead.1] at hlive; cases hlive
    have hNeCm : s ≠ d.sCmp := fun heq => by subst heq; rw [hDead.2] at hlive; cases hlive
    by_cases hM : s = d.sMax
    · subst hM; simp [hgME]
    · by_cases hBs : s = d.sBest
      · subst hBs; simp [beq_eq_false_iff_ne.mpr hBsM.symm, hgBsE]
      · by_cases hI : s = d.sIdx
        · subst hI
          simp [beq_eq_false_iff_ne.mpr hIM.symm, beq_eq_false_iff_ne.mpr hIBs.symm, hgIE, lim]
        · simp only [beq_eq_false_iff_ne.mpr hM, beq_eq_false_iff_ne.mpr hBs,
            beq_eq_false_iff_ne.mpr hI, Bool.false_eq_true, ↓reduceIte]
          exact hgOE s hI hBs hM hNeTm hNeCm

/-! ## 4. Unified `checkIndExtAt_local` -/

/-- Unified soundness of `checkIndExtAt` + `execIndExtHi` (`<= std3`). -/
public theorem checkIndExtAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {e : IndExtDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndExtAt fn slice liveIn st = some e)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + e.headerOff)
    (hexec : execIndExtHi e hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  unfold checkIndExtAt at hchk
  cases h0 : checkIndU32ByteScatterAt fn slice liveIn st with
  | some d =>
    simp only [h0, Option.some.injEq] at hchk; subst hchk
    exact checkIndU32ByteScatterAt_local hwf hfn hslice h0 hsz hhi hns hpc hexec
  | none =>
    simp only [h0] at hchk
    cases h1 : checkIndU32ChaseAt fn slice liveIn st with
    | some d =>
      simp only [h1, Option.some.injEq] at hchk; subst hchk
      exact checkIndU32ChaseAt_local hwf hfn hslice h1 hsz hhi hns hpc hexec
    | none =>
      simp only [h1] at hchk
      cases h2 : checkIndU32PathCompressAt fn slice liveIn st with
      | some d =>
        simp only [h2, Option.some.injEq] at hchk; subst hchk
        exact checkIndU32PathCompressAt_local hwf hfn hslice h2 hsz hhi hns hpc hexec
      | none =>
        simp only [h2] at hchk
        cases h3 : checkIndU32PathCompress2At fn slice liveIn st with
        | some d =>
          simp only [h3, Option.some.injEq] at hchk; subst hchk
          exact checkIndU32PathCompress2At_local hwf hfn hslice h3 hsz hhi hns hpc hexec
        | none =>
          simp only [h3] at hchk
          cases h5 : checkIndU32MaxSkipAt fn slice liveIn st with
          | some d =>
            simp only [h5, Option.some.injEq] at hchk; subst hchk
            exact checkIndU32MaxSkipAt_local hwf hfn hslice h5 hsz hhi hns hpc hexec
          | none =>
            simp only [h5] at hchk
            cases h6 : checkIndU32MaxGuardAt fn slice liveIn st with
            | some d =>
              simp only [h6, Option.some.injEq] at hchk; subst hchk
              exact checkIndU32MaxGuardAt_local hwf hfn hslice h6 hsz hhi hns hpc hexec
            | none => simp [h6] at hchk

/-! ## Mode A Form A3 (`ld4x; jvge|jvgt; incjlt`, `sOff? = none`) Soundness -/

private theorem checkIndU32U8FormA3At_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32U8Desc}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkIndU32U8FormA3At fn slice liveIn st = some d) :
    IndU32U8IterContract P fn liveIn d := by
  unfold checkIndU32U8FormA3At at hchk; dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size || st + 3 ≥ slice.size) = true
  · simp [hpre] at hchk
  · have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
        liveIn.size != slice.size || st + 3 ≥ slice.size) = false := Bool.eq_false_iff.mpr hpre
    have hst3 : st + 3 < slice.size := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] at hpreF
      exact hpreF.2
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hchk
    split at hchk <;> try cases hchk
    rename_i sCand sArr sIdx i1 sIdx2 sLim backPc hs0 hs1 hs2
    have hbrSplit : ∃ (cmpKind : UInt8) (sTbl c1 : Slot) (foundPc : UInt32),
        ((cmpKind = 2 ∧ i1 = .jvge sTbl c1 foundPc) ∨
         (cmpKind = 3 ∧ i1 = .jvgt sTbl c1 foundPc)) ∧
        (if fn.entry.toNat ≤ foundPc.toNat then
          let foundOff := foundPc.toNat - fn.entry.toNat
          let exitOff := st + 3
          let fLive := liveIn.getD foundOff #[]
          let eLive := liveIn.getD exitOff #[]
          let pcsOk := foundOff < slice.size && backPc.toNat == fn.entry.toNat + st &&
            fLive.size == fn.numSlots.toNat && eLive.size == fn.numSlots.toNat
          let regsOk := c1 == sCand && sIdx2 == sIdx
          let boundsOk := [sIdx, sLim, sArr, sTbl, sCand].all (·.toNat < fn.numSlots.toNat)
          let disjOk :=
            sIdx != sLim && sIdx != sArr && sIdx != sTbl && sIdx != sCand &&
            sLim != sArr && sLim != sTbl && sLim != sCand &&
            sArr != sTbl && sArr != sCand && sTbl != sCand
          if pcsOk && regsOk && boundsOk && disjOk then
            some { sIdx, sLim, sArr, sTbl, sCand, sOff? := none, sVal? := none,
                   cmpKind, imm := 0, idx32 := false, headerOff := st, foundOff, exitOff }
          else none
        else none) = some d := by
      cases i1 <;> simp only at hchk <;> try cases hchk
      · exact ⟨3, _, _, _, Or.inr ⟨rfl, rfl⟩, hchk⟩
      · exact ⟨2, _, _, _, Or.inl ⟨rfl, rfl⟩, hchk⟩
    obtain ⟨cmpKind, sTbl, c1, foundPc, hbrCase, hchk⟩ := hbrSplit
    by_cases hFndLe : fn.entry.toNat ≤ foundPc.toNat
    rotate_left
    · simp [hFndLe] at hchk
    simp only [hFndLe, ↓reduceIte] at hchk
    obtain ⟨hcond, hEq⟩ := ite_some_eq_some hchk; subst hEq
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
      List.all_cons, List.all_nil, Bool.and_true] at hcond
    rcases hcond with ⟨⟨⟨hPcs, hRegs⟩, hBds⟩, hDisj⟩
    rcases hPcs with ⟨⟨⟨hFndLt, hBackEq⟩, hFSz⟩, hESz⟩
    rcases hRegs with ⟨heqC1, heqIdx2⟩; subst c1; subst sIdx2
    rcases hBds with ⟨hIdxLt, hLimLt, hArrLt, hTblLt, hCandLt⟩
    rcases hDisj with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hILim, hIArr⟩, hITbl⟩, hICand⟩, hLimArr⟩, hLimTbl⟩,
      hLimCand⟩, hArrTbl⟩, hArrCand⟩, hTblCand⟩
    refine ⟨hFSz, hESz, hIdxLt, hLimLt, hArrLt, hTblLt, hCandLt,
      (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
    intro pc hi mem hsz hhi hns hpc; dsimp only; intro h4 h1
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h4 h1 ⊢
    have okC0 := slotOk_of_lt hns hCandLt
    obtain ⟨st0, hpc1⟩ := ind_step_ld4x hwf hcode hs0 hpc (by omega) hsz hhi
      okC0 (slotOk_of_lt hns hArrLt) (slotOk_of_lt hns hIdxLt) (indAddr4Ok_lt hsz h4)
    let cand := ld4 mem (indU32Addr (getSlotD hi sArr) (getSlotD hi sIdx)).toUSize
      (indAddr4Ok_lt hsz h4) hsz
    let hi1 := Frame.set hi sCand cand okC0 hhi
    have hsz1 : hi1.size = hi.size := Frame.set_size ..
    have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
    have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
    have h1Cand : getSlotD hi1 sCand = cand := getSlotD_set_same okC0 hhi
    have hpres1 : ∀ s : Slot, s ≠ sCand → getSlotD hi1 s = getSlotD hi s :=
      fun s hC => getSlotD_set_ne okC0 hhi hC
    have h1Tbl : getSlotD hi1 sTbl = getSlotD hi sTbl := hpres1 sTbl hTblCand
    have hfit1 : (getSlotD hi1 sTbl + getSlotD hi1 sCand).toUSize.toNat < mem.size := by
      rw [h1Tbl, h1Cand]; exact indAddr1Ok_lt hsz h1
    let v := ld1 mem (getSlotD hi sTbl + cand).toUSize (indAddr1Ok_lt hsz h1)
    have hld1Eq : ld1 mem (getSlotD hi1 sTbl + getSlotD hi1 sCand).toUSize hfit1 = v :=
      ld1_off_congr (by rw [h1Tbl, h1Cand]) hfit1 _
    have hst1 : LocalSteps P (pc + 1) hi1 mem
          (if indU8Hit cmpKind 0 v then foundPc.toUSize else pc + 1 + 1) hi1 mem ∧
        (pc + 1 + 1).toNat = fn.entry.toNat + (st + 2) := by
      rcases hbrCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨s1, hp2⟩ := ind_step_jvge hwf hcode hs1 hpc1 (by omega) hsz hhi1
          (slotOk_of_lt hns1 hTblLt) (slotOk_of_lt hns1 hCandLt) hfit1
        rw [hld1Eq] at s1; exact ⟨by simpa [indU8Hit] using s1, hp2⟩
      · obtain ⟨s1, hp2⟩ := ind_step_jvgt hwf hcode hs1 hpc1 (by omega) hsz hhi1
          (slotOk_of_lt hns1 hTblLt) (slotOk_of_lt hns1 hCandLt) hfit1
        rw [hld1Eq] at s1; exact ⟨by simpa [indU8Hit] using s1, hp2⟩
    obtain ⟨st1, hpc2⟩ := hst1
    by_cases hhit : indU8Hit cmpKind 0 v = true
    · simp only [hhit, ↓reduceIte] at st1
      have hhitG : indU8Hit cmpKind 0 (ld1 mem (getSlotD hi sTbl +
          ld4 mem (indU32Addr (getSlotD hi sArr) (getSlotD hi sIdx)).toUSize
            (indAddr4Ok_lt hsz h4) hsz).toUSize (indAddr1Ok_lt hsz h1)) = true := hhit
      simp only [hhitG, ↓reduceIte]
      exact ⟨foundPc.toUSize, hi1, by rw [UInt32.toNat_toUSize]; omega,
        st0.trans st1, hsz1, hpres1 sIdx hICand, h1Cand,
        (fun _ h => by cases h), fun s _ _ hC _ _ => hpres1 s hC⟩
    · have hhitF : indU8Hit cmpKind 0 v = false := Bool.eq_false_iff.mpr hhit
      simp only [hhitF, Bool.false_eq_true, ↓reduceIte] at st1
      have hhitGF : indU8Hit cmpKind 0 (ld1 mem (getSlotD hi sTbl +
          ld4 mem (indU32Addr (getSlotD hi sArr) (getSlotD hi sIdx)).toUSize
            (indAddr4Ok_lt hsz h4) hsz).toUSize (indAddr1Ok_lt hsz h1)) = false := hhitF
      simp only [hhitGF, Bool.false_eq_true, ↓reduceIte]
      intro _
      have okI1 := slotOk_of_lt hns1 hIdxLt
      obtain ⟨st2, hpc3⟩ := ind_step_incjlt hwf hcode hs2 hpc2 (by omega) hsz hhi1
        okI1 (slotOk_of_lt hns1 hLimLt) hILim
      have h1Idx : getSlotD hi1 sIdx = getSlotD hi sIdx := hpres1 sIdx hICand
      have h1Lim : getSlotD hi1 sLim = getSlotD hi sLim := hpres1 sLim hLimCand
      rw [h1Idx, h1Lim] at st2
      let hi2 := Frame.set hi1 sIdx (getSlotD hi sIdx + 1) okI1 hhi1
      have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
      have hpres2 : ∀ s : Slot, s ≠ sIdx → s ≠ sCand →
          getSlotD hi2 s = getSlotD hi s := fun s hI hC => by
        rw [getSlotD_set_ne okI1 hhi1 hI, hpres1 s hC]
      refine ⟨if getSlotD hi sIdx + 1 < getSlotD hi sLim then backPc.toUSize
          else pc + 1 + 1 + 1, hi2, ?_, (st0.trans st1).trans st2, hsz2,
        getSlotD_set_same okI1 hhi1,
        by rw [getSlotD_set_ne okI1 hhi1 hICand.symm, h1Cand],
        hpres2 sLim hILim.symm hLimCand, hpres2 sArr hIArr.symm hArrCand,
        hpres2 sTbl hITbl.symm hTblCand, (fun _ h => by cases h), (fun _ h => by cases h),
        fun s _ hI hC _ _ => hpres2 s hI hC⟩
      by_cases hlt : getSlotD hi sIdx + 1 < getSlotD hi sLim
      · simp [hlt, UInt32.toNat_toUSize, hBackEq]
      · simp [hlt, hpc3]

public theorem checkIndU32U8FormA3At_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32U8Desc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndU32U8FormA3At fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndU32U8Hi d hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧ ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' :=
  execIndU32U8_local_of_contract
    (checkIndU32U8FormA3At_contract hwf
      (extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice) hchk)
    hsz hhi hns hpc hexec

end LeanQbe.T.FastInterp
