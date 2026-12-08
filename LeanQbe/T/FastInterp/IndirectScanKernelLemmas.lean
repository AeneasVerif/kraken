/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.IndirectScanKernel
public import LeanQbe.T.FastInterp.KernelProofBase
public import LeanQbe.T.FastInterp.ScanKernelDecLemmas
public import LeanQbe.T.FastInterp.IndirectScanKernelBaseLemmas

/-!
# Soundness & Concrete Equivalence for `IndirectScanKernel` (`subop = 6`)

Proves Mode C (`u32_u32_count`), Mode D (`link32_u8_skip`), unified `checkIndirectScanAt_sound`,
`indirectScan_concrete_equiv`, and `execIndirectScanHi_exit_mem` (building on Modes A/B in
`IndirectScanKernelBaseLemmas`), `<= std3`, `0` sorry, `0` warnings.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T
set_option autoImplicit false

/-! ## 5. Mode C (`u32_u32_count`) Soundness -/

private theorem checkIndU32U32CountAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32U32CountDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndU32U32CountAt fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndU32U32CountHi d hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧ ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  unfold checkIndU32U32CountAt at hchk; dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size || st + 4 ≥ slice.size) = true
  · simp [hpre] at hchk
  · have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
        liveIn.size != slice.size || st + 4 ≥ slice.size) = false := Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hchk
    have hst4 : st + 4 < slice.size := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hpre; omega
    split at hchk <;> try cases hchk
    rename_i t0 a0 b0 t1 sBase1 t0' t1' sBound hitPc sIdx sLim backPc1 hs0 hs1 hs2 hs3
    split at hchk <;> try cases hchk
    rename_i sOff1 hmO1
    split at hchk; rotate_left; cases hchk
    rename_i hHdrC
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHdrC
    rcases hHdrC with ⟨⟨⟨heq0, heq1⟩, hBk1⟩, hHitLe⟩; subst t0'; subst t1'
    split at hchk; rotate_left; cases hchk
    rename_i hHit6
    split at hchk <;> try cases hchk
    rename_i t2 a2 b2 t3 sBase2 t2' t4 t3' imm sh4 t5 sAcc5 maskAcc sAcc t4' t5' sAcc6
      sIdx2 sLim2 backPc2 hh0 hh1 hh2 hh3 hh4 hh5
    split at hchk <;> try cases hchk
    rename_i sOff2 hmO2
    split at hchk; rotate_left; cases hchk
    rename_i hcond
    simp only [Option.some.injEq] at hchk; subst hchk
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
      List.all_cons, List.all_nil, Bool.and_true, indSlotNotIn, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨hPcs, hRegs⟩, hBds⟩, hDisj⟩, hDead⟩
    rcases hPcs with ⟨⟨hBk2, hSLvSz⟩, hHLvSz⟩
    rcases hRegs with ⟨⟨⟨⟨⟨⟨⟨heq2, heq3⟩, heq4⟩, heq5⟩, heqA5⟩, heqA6⟩, heqI2⟩, heqL2⟩
    subst t2'; subst t3'; subst t4'; subst t5'; subst sAcc5; subst sAcc6; subst sIdx2; subst sLim2
    rcases hBds with ⟨⟨hIdxLt, hLimLt, hB1Lt, hO1Lt, hBndLt, hB2Lt, hO2Lt, hAccLt⟩,
      ht0Lt, ht1Lt, ht2Lt, ht3Lt, ht4Lt, ht5Lt⟩
    rcases hDisj with ⟨⟨⟨⟨⟨⟨hILim, hIAcc⟩, hLimAcc⟩,
      ⟨hIB1, hIO1, hIBnd, hIB2, hIO2⟩⟩, ⟨hAB1, hAO1, hABnd, hAB2, hAO2⟩⟩, ht54⟩,
      ⟨ht0I, ht0L, ht0B1, ht0O1, ht0Bnd, ht0B2, ht0O2, ht0A⟩,
      ⟨ht1I, ht1L, ht1B1, ht1O1, ht1Bnd, ht1B2, ht1O2, ht1A⟩,
      ⟨ht2I, ht2L, ht2B1, ht2O1, ht2Bnd, ht2B2, ht2O2, ht2A⟩,
      ⟨ht3I, ht3L, ht3B1, ht3O1, ht3Bnd, ht3B2, ht3O2, ht3A⟩,
      ⟨ht4I, ht4L, ht4B1, ht4O1, ht4Bnd, ht4B2, ht4O2, ht4A⟩,
      ⟨ht5I, ht5L, ht5B1, ht5O1, ht5Bnd, ht5B2, ht5O2, ht5A⟩⟩
    rcases hDead with ⟨⟨ht0S, ht0H⟩, ⟨ht1S, ht1H⟩, ⟨ht2S, ht2H⟩, ⟨ht3S, ht3H⟩,
      ⟨ht4S, ht4H⟩, ⟨ht5S, ht5H⟩⟩
    have okIdx := indOk hns hIdxLt
    have okLim := indOk hns hLimLt
    have okB1 := indOk hns hB1Lt
    have okO1 := indOk hns hO1Lt
    have okBnd := indOk hns hBndLt
    have okB2 := indOk hns hB2Lt
    have okO2 := indOk hns hO2Lt
    have okAcc := indOk hns hAccLt
    unfold execIndU32U32CountHi at hexec; dsimp only at hexec
    simp only [hsz, okIdx, okLim, okB1, okO1, okBnd, okB2, okO2, okAcc, ↓reduceDIte] at hexec
    cases hcore : indU32U32CountCore (Frame.get hi sBase1 okB1 hhi) (Frame.get hi sOff1 okO1 hhi)
        (Frame.get hi sBound okBnd hhi) (Frame.get hi sBase2 okB2 hhi) (Frame.get hi sOff2 okO2 hhi)
        imm maskAcc (Frame.get hi sLim okLim hhi) mem hsz
        (Frame.get hi sIdx okIdx hhi) (Frame.get hi sAcc okAcc hhi) with
    | none => rw [hcore] at hexec; cases hexec
    | some res =>
      obtain ⟨lastHit, iF, accF⟩ := res
      rw [hcore] at hexec; simp only [KernelLinOut.ok.injEq] at hexec
      obtain ⟨rfl, rfl, rfl⟩ := hexec
      -- Induction on `n ≥ lim.toNat - i.toNat`
      have hloop : ∀ (n : Nat) (pcC : USize) (hiC : ByteArray),
          hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
          getSlotD hiC sLim = getSlotD hi sLim → getSlotD hiC sBase1 = getSlotD hi sBase1 →
          getSlotD hiC sOff1 = getSlotD hi sOff1 → getSlotD hiC sBound = getSlotD hi sBound →
          getSlotD hiC sBase2 = getSlotD hi sBase2 → getSlotD hiC sOff2 = getSlotD hi sOff2 →
          (getSlotD hi sLim).toNat - (getSlotD hiC sIdx).toNat ≤ n →
          ∀ (hitR : Bool) (iR accR : UInt64),
          indU32U32CountCore (getSlotD hi sBase1) (getSlotD hi sOff1) (getSlotD hi sBound)
            (getSlotD hi sBase2) (getSlotD hi sOff2) imm maskAcc (getSlotD hi sLim) mem hsz
            (getSlotD hiC sIdx) (getSlotD hiC sAcc) = some (hitR, iR, accR) →
          ∃ pcEnd hiEnd,
            pcEnd.toNat = fn.entry.toNat +
              (if hitR then hitPc.toNat - fn.entry.toNat + 6 else st + 4) ∧
            LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
            getSlotD hiEnd sIdx = iR ∧ getSlotD hiEnd sAcc = accR ∧
            (∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 →
              s ≠ t4 → s ≠ t5 → getSlotD hiEnd s = getSlotD hiC s) := by
        intro n; refine Nat.strongRecOn n fun n ih => by
          intro pcC hiC hszC hpcC hLC hB1C hO1C hBndC hB2C hO2C hle hitR iR accR hrun
          have hhiC : hiC.size < USize.size := by rw [hszC]; exact hhi
          have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := by rw [hszC]; exact hns
          conv at hrun => lhs; unfold indU32U32CountCore
          dsimp only at hrun; split at hrun; rotate_left; cases hrun; rename_i h1
          have ok0 := slotOk_of_lt hnsC ht0Lt; have okIC := slotOk_of_lt hnsC hIdxLt
          have okO1C := slotOk_of_lt hnsC hO1Lt
          have okA0 : Frame.SlotOk hiC a0 := by
            rcases indCommArg?_spec hmO1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          have okB0 : Frame.SlotOk hiC b0 := by
            rcases indCommArg?_spec hmO1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          obtain ⟨st0, hpc1⟩ := ind_step_addM hwf hcode hs0 hpcC (by omega) hsz hhiC ok0 okA0 okB0
          have hAdd0 : getSlotD hiC a0 + getSlotD hiC b0 = getSlotD hi sOff1 +
            getSlotD hiC sIdx := by
            rcases indCommArg?_spec hmO1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · rw [hO1C, UInt64.add_comm]
            · rw [hO1C]
          rw [hAdd0] at st0
          let hi1 := Frame.set hiC t0 (getSlotD hi sOff1 + getSlotD hiC sIdx) ok0 hhiC
          have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hszC
          have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
          have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
          have ok1 := slotOk_of_lt hns1 ht1Lt
          have hB1_1 : getSlotD hi1 sBase1 = getSlotD hi sBase1 := by
            rw [getSlotD_set_ne ok0 hhiC ht0B1, hB1C]
          have hfit1 : (indU32Addr (getSlotD hi1 sBase1) (getSlotD hi1 t0)).toUSize.toNat + 3 <
              mem.size := by rw [hB1_1, getSlotD_set_same ok0 hhiC]; exact indAddr4Ok_lt hsz h1
          obtain ⟨st1, hpc2⟩ := ind_step_ld4x hwf hcode hs1 hpc1 (by omega) hsz hhi1 ok1
            (slotOk_of_lt hns1 hB1Lt) (slotOk_of_lt hns1 ht0Lt) hfit1
          let c := ld4 mem (indU32Addr (getSlotD hi sBase1)
            (getSlotD hi sOff1 + getSlotD hiC sIdx)).toUSize (indAddr4Ok_lt hsz h1) hsz
          have hld1Eq : ld4 mem (indU32Addr (getSlotD hi1 sBase1) (getSlotD hi1 t0)).toUSize
              hfit1 hsz = c := ld4_off_congr (by rw [hB1_1, getSlotD_set_same ok0 hhiC]) hfit1 _
          rw [hld1Eq] at st1
          let hi2 := Frame.set hi1 t1 c ok1 hhi1
          have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
          have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
          have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := by rw [hsz2]; exact hns
          obtain ⟨st2, hpc3⟩ := ind_step_jult hwf hcode hs2 hpc2 (by omega) hsz hhi2
            (slotOk_of_lt hns2 ht1Lt) (slotOk_of_lt hns2 hBndLt)
          have h2_1 : getSlotD hi2 t1 = c := getSlotD_set_same ok1 hhi1
          have h2_Bnd : getSlotD hi2 sBound = getSlotD hi sBound := by
            rw [getSlotD_set_ne ok1 hhi1 ht1Bnd, getSlotD_set_ne ok0 hhiC ht0Bnd, hBndC]
          rw [h2_1, h2_Bnd] at st2
          have hpres2 : ∀ s : Slot, s ≠ t0 → s ≠ t1 → getSlotD hi2 s = getSlotD hiC s :=
            fun s h0 h1' => by rw [getSlotD_set_ne ok1 hhi1 h1', getSlotD_set_ne ok0 hhiC h0]
          by_cases hcLt : c < getSlotD hi sBound
          · simp only [hcLt, ↓reduceIte] at st2
            have hcLt' : ld4 mem (indU32Addr (getSlotD hi sBase1)
                (getSlotD hi sOff1 + getSlotD hiC sIdx)).toUSize (indAddr4Ok_lt hsz h1) hsz <
                getSlotD hi sBound := hcLt
            simp only [hcLt', ↓reduceIte] at hrun
            by_cases h2 : indAddr4Ok mem.size.toUInt64
                (indU32Addr (getSlotD hi sBase2) (getSlotD hi sOff2 + c)) = true
            rotate_left
            · have h2' : ¬(indAddr4Ok mem.size.toUInt64 (indU32Addr (getSlotD hi sBase2)
                  (getSlotD hi sOff2 + ld4 mem (indU32Addr (getSlotD hi sBase1)
                    (getSlotD hi sOff1 + getSlotD hiC sIdx)).toUSize (indAddr4Ok_lt hsz h1) hsz)) =
                  true) := h2
              simp only [h2'] at hrun; cases hrun
            have h2' : indAddr4Ok mem.size.toUInt64 (indU32Addr (getSlotD hi sBase2)
                (getSlotD hi sOff2 + ld4 mem (indU32Addr (getSlotD hi sBase1)
                  (getSlotD hi sOff1 + getSlotD hiC sIdx)).toUSize (indAddr4Ok_lt hsz h1) hsz)) =
                true := h2
            simp only [h2', ↓reduceDIte] at hrun
            by_cases hnw : getSlotD hiC sIdx < 0xffffffffffffffff
            rotate_left
            · simp only [hnw, ↓reduceDIte] at hrun; cases hrun
            simp only [hnw, ↓reduceDIte] at hrun
            have hpcHit : hitPc.toUSize.toNat = fn.entry.toNat +
              (hitPc.toNat - fn.entry.toNat) := by
              rw [UInt32.toNat_toUSize]; omega
            have ok2_2 := slotOk_of_lt hns2 ht2Lt; have ok1_2 := slotOk_of_lt hns2 ht1Lt
            have okO2_2 := slotOk_of_lt hns2 hO2Lt
            have okA2 : Frame.SlotOk hi2 a2 := by
              rcases indCommArg?_spec hmO2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
            have okB2 : Frame.SlotOk hi2 b2 := by
              rcases indCommArg?_spec hmO2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
            obtain ⟨sth0, hpcH1⟩ := ind_step_addM hwf hcode hh0 hpcHit (by omega) hsz hhi2
              ok2_2 okA2 okB2
            have h2_O2 : getSlotD hi2 sOff2 = getSlotD hi sOff2 :=
              (hpres2 sOff2 ht0O2 ht1O2).trans hO2C
            have hAdd2 : getSlotD hi2 a2 + getSlotD hi2 b2 = getSlotD hi sOff2 + c := by
              rcases indCommArg?_spec hmO2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
              · rw [h2_1, h2_O2, UInt64.add_comm]
              · rw [h2_1, h2_O2]
            rw [hAdd2] at sth0
            let hi3 := Frame.set hi2 t2 (getSlotD hi sOff2 + c) ok2_2 hhi2
            have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
            have hhi3 : hi3.size < USize.size := by rw [hsz3]; exact hhi
            have hns3 : fn.numSlots.toNat * 8 ≤ hi3.size := by rw [hsz3]; exact hns
            have ok3_3 := slotOk_of_lt hns3 ht3Lt
            have h3_B2 : getSlotD hi3 sBase2 = getSlotD hi sBase2 := by
              rw [getSlotD_set_ne ok2_2 hhi2 ht2B2, hpres2 sBase2 ht0B2 ht1B2, hB2C]
            have hfit2 : (indU32Addr (getSlotD hi3 sBase2) (getSlotD hi3 t2)).toUSize.toNat + 3 <
                mem.size := by rw [h3_B2, getSlotD_set_same ok2_2 hhi2]; exact indAddr4Ok_lt hsz h2
            obtain ⟨sth1, hpcH2⟩ := ind_step_ld4x hwf hcode hh1 hpcH1 (by omega) hsz hhi3 ok3_3
              (slotOk_of_lt hns3 hB2Lt) (slotOk_of_lt hns3 ht2Lt) hfit2
            let w := ld4 mem (indU32Addr (getSlotD hi sBase2) (getSlotD hi sOff2 + c)).toUSize
              (indAddr4Ok_lt hsz h2) hsz
            rw [ld4_off_congr (by rw [h3_B2, getSlotD_set_same ok2_2 hhi2]) hfit2
              (indAddr4Ok_lt hsz h2)] at sth1
            let hi4 := Frame.set hi3 t3 w ok3_3 hhi3
            have hsz4 : hi4.size = hi.size := (Frame.set_size ..).trans hsz3
            have hhi4 : hi4.size < USize.size := by rw [hsz4]; exact hhi
            have hns4 : fn.numSlots.toNat * 8 ≤ hi4.size := by rw [hsz4]; exact hns
            have ok4_4 := slotOk_of_lt hns4 ht4Lt
            obtain ⟨sth2, hpcH3⟩ := ind_step_cmpI hwf hcode hh2 hpcH2 (by omega) hsz hhi4
              ok4_4 (slotOk_of_lt hns4 ht3Lt)
            rw [getSlotD_set_same ok3_3 hhi3, ind_vmEvalCmp_eq0] at sth2
            let cmpV := if w == imm then (1 : UInt64) else 0
            let hi5 := Frame.set hi4 t4 cmpV ok4_4 hhi4
            have hsz5 : hi5.size = hi.size := (Frame.set_size ..).trans hsz4
            have hhi5 : hi5.size < USize.size := by rw [hsz5]; exact hhi
            have hns5 : fn.numSlots.toNat * 8 ≤ hi5.size := by rw [hsz5]; exact hns
            have ok5_5 := slotOk_of_lt hns5 ht5Lt
            obtain ⟨sth3, hpcH4⟩ := ind_step_addI hwf hcode hh3 hpcH3 (by omega) hsz hhi5
              ok5_5 (slotOk_of_lt hns5 hAccLt)
            have h5_Acc : getSlotD hi5 sAcc = getSlotD hiC sAcc := by
              rw [getSlotD_set_ne ok4_4 hhi4 ht4A, getSlotD_set_ne ok3_3 hhi3 ht3A,
                getSlotD_set_ne ok2_2 hhi2 ht2A, hpres2 sAcc ht0A ht1A]
            rw [h5_Acc] at sth3
            let hi6 := Frame.set hi5 t5 ((getSlotD hiC sAcc + 1) &&& maskAcc) ok5_5 hhi5
            have hsz6 : hi6.size = hi.size := (Frame.set_size ..).trans hsz5
            have hhi6 : hi6.size < USize.size := by rw [hsz6]; exact hhi
            have hns6 : fn.numSlots.toNat * 8 ≤ hi6.size := by rw [hsz6]; exact hns
            have okAcc_6 := slotOk_of_lt hns6 hAccLt
            obtain ⟨sth4, hpcH5⟩ := ind_step_select hwf hcode hh4 hpcH4 (by omega) hsz hhi6
              okAcc_6 (slotOk_of_lt hns6 ht4Lt) (slotOk_of_lt hns6 ht5Lt) okAcc_6
            have h6_4 : getSlotD hi6 t4 = cmpV := by
              rw [getSlotD_set_ne ok5_5 hhi5 ht54.symm, getSlotD_set_same ok4_4 hhi4]
            have h6_Acc : getSlotD hi6 sAcc = getSlotD hiC sAcc := by
              rw [getSlotD_set_ne ok5_5 hhi5 ht5A, h5_Acc]
            have hSelV : (if getSlotD hi6 t4 != 0 then getSlotD hi6 t5 else getSlotD hi6 sAcc) =
                if w == imm then (getSlotD hiC sAcc + 1) &&& maskAcc else getSlotD hiC sAcc := by
              rw [h6_4, getSlotD_set_same ok5_5 hhi5, h6_Acc]
              dsimp only [cmpV]; by_cases h : (w == imm) = true <;> simp [h]
            rw [hSelV] at sth4
            let acc1 := if w == imm then (getSlotD hiC sAcc + 1) &&& maskAcc else getSlotD hiC sAcc
            let hi7 := Frame.set hi6 sAcc acc1 okAcc_6 hhi6
            have hsz7 : hi7.size = hi.size := (Frame.set_size ..).trans hsz6
            have hhi7 : hi7.size < USize.size := by rw [hsz7]; exact hhi
            have hns7 : fn.numSlots.toNat * 8 ≤ hi7.size := by rw [hsz7]; exact hns
            have okIdx_7 := slotOk_of_lt hns7 hIdxLt
            obtain ⟨sth5, hpcH6⟩ := ind_step_incjlt hwf hcode hh5 hpcH5 (by omega) hsz hhi7
              okIdx_7 (slotOk_of_lt hns7 hLimLt) hILim
            have hpres7 : ∀ s : Slot, s ≠ sAcc → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 →
                s ≠ t4 → s ≠ t5 → getSlotD hi7 s = getSlotD hiC s :=
              fun s hA h0 h1' h2' h3 h4 h5 => by
                rw [getSlotD_set_ne okAcc_6 hhi6 hA, getSlotD_set_ne ok5_5 hhi5 h5,
                  getSlotD_set_ne ok4_4 hhi4 h4, getSlotD_set_ne ok3_3 hhi3 h3,
                  getSlotD_set_ne ok2_2 hhi2 h2', hpres2 s h0 h1']
            have h7Idx := hpres7 sIdx hIAcc ht0I ht1I ht2I ht3I ht4I ht5I
            have h7Lim := (hpres7 sLim hLimAcc ht0L ht1L ht2L ht3L ht4L ht5L).trans hLC
            rw [h7Idx, h7Lim] at sth5
            let hi8 := Frame.set hi7 sIdx (getSlotD hiC sIdx + 1) okIdx_7 hhi7
            have hsz8 : hi8.size = hi.size := (Frame.set_size ..).trans hsz7
            have h8Idx : getSlotD hi8 sIdx = getSlotD hiC sIdx + 1 := getSlotD_set_same okIdx_7 hhi7
            have h8Acc : getSlotD hi8 sAcc = acc1 := by
              rw [getSlotD_set_ne okIdx_7 hhi7 hIAcc.symm, getSlotD_set_same okAcc_6 hhi6]
            have hpres8 : ∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 →
                s ≠ t4 → s ≠ t5 → getSlotD hi8 s = getSlotD hiC s :=
              fun s hI hA h0 h1' h2' h3 h4 h5 => by
                rw [getSlotD_set_ne okIdx_7 hhi7 hI, hpres7 s hA h0 h1' h2' h3 h4 h5]
            have hAllHit : LocalSteps P pcC hiC mem
                (if getSlotD hiC sIdx + 1 < getSlotD hi sLim then backPc2.toUSize
                 else hitPc.toUSize + 1 + 1 + 1 + 1 + 1 + 1) hi8 mem :=
              (((((((st0.trans st1).trans st2).trans sth0).trans sth1).trans sth2).trans
                sth3).trans sth4).trans sth5
            by_cases hlt1 : getSlotD hiC sIdx + 1 < getSlotD hi sLim
            · simp only [hlt1, ↓reduceDIte] at hrun; simp only [hlt1, ↓reduceIte] at hAllHit
              have hinc : (getSlotD hiC sIdx + 1).toNat = (getSlotD hiC sIdx).toNat + 1 := by
                have : (getSlotD hiC sIdx).toNat < 0xffffffffffffffff := hnw
                rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
                exact Nat.mod_eq_of_lt (by omega)
              have hltN : (getSlotD hiC sIdx + 1).toNat < (getSlotD hi sLim).toNat := hlt1
              obtain ⟨pcE, hiE, hpcE, hstRest, hszE, hIE, hAE, hPE⟩ :=
                ih ((getSlotD hi sLim).toNat - (getSlotD hiC sIdx + 1).toNat) (by omega)
                  backPc2.toUSize hi8 hsz8 (by rw [UInt32.toNat_toUSize, hBk2])
                  ((hpres8 sLim hILim.symm hLimAcc ht0L ht1L ht2L ht3L ht4L ht5L).trans hLC)
                  ((hpres8 sBase1 hIB1 hAB1 ht0B1 ht1B1 ht2B1 ht3B1 ht4B1 ht5B1).trans hB1C)
                  ((hpres8 sOff1 hIO1 hAO1 ht0O1 ht1O1 ht2O1 ht3O1 ht4O1 ht5O1).trans hO1C)
                  ((hpres8 sBound hIBnd hABnd ht0Bnd ht1Bnd ht2Bnd ht3Bnd ht4Bnd ht5Bnd).trans
                    hBndC)
                  ((hpres8 sBase2 hIB2 hAB2 ht0B2 ht1B2 ht2B2 ht3B2 ht4B2 ht5B2).trans hB2C)
                  ((hpres8 sOff2 hIO2 hAO2 ht0O2 ht1O2 ht2O2 ht3O2 ht4O2 ht5O2).trans hO2C)
                  (by rw [h8Idx]; exact Nat.le_refl _) hitR iR accR (by rwa [h8Idx, h8Acc])
              exact ⟨pcE, hiE, hpcE, hAllHit.trans hstRest, hszE, hIE, hAE,
                fun s hI hA h0 h1' h2' h3 h4 h5 =>
                  (hPE s hI hA h0 h1' h2' h3 h4 h5).trans (hpres8 s hI hA h0 h1' h2' h3 h4 h5)⟩
            · simp only [hlt1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun
              simp only [hlt1, ↓reduceIte] at hAllHit; obtain ⟨rfl, rfl, rfl⟩ := hrun
              exact ⟨hitPc.toUSize + 1 + 1 + 1 + 1 + 1 + 1, hi8, hpcH6, hAllHit, hsz8,
                h8Idx, h8Acc, hpres8⟩
          · simp only [hcLt, ↓reduceIte] at st2
            have hcLt' : ¬(ld4 mem (indU32Addr (getSlotD hi sBase1)
                (getSlotD hi sOff1 + getSlotD hiC sIdx)).toUSize (indAddr4Ok_lt hsz h1) hsz <
                getSlotD hi sBound) := hcLt
            simp only [hcLt', ↓reduceIte] at hrun
            by_cases hnw : getSlotD hiC sIdx < 0xffffffffffffffff
            rotate_left
            · simp only [hnw, ↓reduceDIte] at hrun; cases hrun
            simp only [hnw, ↓reduceDIte] at hrun
            have okIdx_2 := slotOk_of_lt hns2 hIdxLt
            obtain ⟨st3, hpc4⟩ := ind_step_incjlt hwf hcode hs3 hpc3 (by omega) hsz hhi2
              okIdx_2 (slotOk_of_lt hns2 hLimLt) hILim
            have h2Idx := hpres2 sIdx ht0I ht1I
            have h2Lim := (hpres2 sLim ht0L ht1L).trans hLC
            rw [h2Idx, h2Lim] at st3
            let hi3 := Frame.set hi2 sIdx (getSlotD hiC sIdx + 1) okIdx_2 hhi2
            have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
            have h3Idx : getSlotD hi3 sIdx = getSlotD hiC sIdx + 1 := getSlotD_set_same okIdx_2 hhi2
            have hpres3 : ∀ s : Slot, s ≠ sIdx → s ≠ t0 → s ≠ t1 → getSlotD hi3 s =
              getSlotD hiC s :=
              fun s hI h0 h1' => by rw [getSlotD_set_ne okIdx_2 hhi2 hI, hpres2 s h0 h1']
            have h3Acc : getSlotD hi3 sAcc = getSlotD hiC sAcc :=
              hpres3 sAcc hIAcc.symm ht0A ht1A
            by_cases hlt1 : getSlotD hiC sIdx + 1 < getSlotD hi sLim
            · simp only [hlt1, ↓reduceDIte] at hrun; simp only [hlt1, ↓reduceIte] at st3
              have hinc : (getSlotD hiC sIdx + 1).toNat = (getSlotD hiC sIdx).toNat + 1 := by
                have : (getSlotD hiC sIdx).toNat < 0xffffffffffffffff := hnw
                rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
                exact Nat.mod_eq_of_lt (by omega)
              have hltN : (getSlotD hiC sIdx + 1).toNat < (getSlotD hi sLim).toNat := hlt1
              obtain ⟨pcE, hiE, hpcE, hstRest, hszE, hIE, hAE, hPE⟩ :=
                ih ((getSlotD hi sLim).toNat - (getSlotD hiC sIdx + 1).toNat) (by omega)
                  backPc1.toUSize hi3 hsz3 (by rw [UInt32.toNat_toUSize, hBk1])
                  ((hpres3 sLim hILim.symm ht0L ht1L).trans hLC)
                  ((hpres3 sBase1 hIB1 ht0B1 ht1B1).trans hB1C)
                  ((hpres3 sOff1 hIO1 ht0O1 ht1O1).trans hO1C)
                  ((hpres3 sBound hIBnd ht0Bnd ht1Bnd).trans hBndC)
                  ((hpres3 sBase2 hIB2 ht0B2 ht1B2).trans hB2C)
                  ((hpres3 sOff2 hIO2 ht0O2 ht1O2).trans hO2C)
                  (by rw [h3Idx]; exact Nat.le_refl _) hitR iR accR (by rwa [h3Idx, h3Acc])
              exact ⟨pcE, hiE, hpcE, (((st0.trans st1).trans st2).trans st3).trans hstRest,
                hszE, hIE, hAE, fun s hI hA h0 h1' h2' h3 h4 h5 =>
                  (hPE s hI hA h0 h1' h2' h3 h4 h5).trans (hpres3 s hI h0 h1')⟩
            · simp only [hlt1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun
              simp only [hlt1, ↓reduceIte] at st3; obtain ⟨rfl, rfl, rfl⟩ := hrun
              exact ⟨pcC + 1 + 1 + 1 + 1, hi3, hpc4, ((st0.trans st1).trans st2).trans st3,
                hsz3, h3Idx, h3Acc, fun s hI _ h0 h1' _ _ _ _ => hpres3 s hI h0 h1'⟩
      have hcore' : indU32U32CountCore (getSlotD hi sBase1) (getSlotD hi sOff1) (getSlotD hi sBound)
          (getSlotD hi sBase2) (getSlotD hi sOff2) imm maskAcc (getSlotD hi sLim) mem hsz
          (getSlotD hi sIdx) (getSlotD hi sAcc) = some (lastHit, iF, accF) := by
        simpa [getSlotD_eq okB1 hhi, getSlotD_eq okO1 hhi, getSlotD_eq okBnd hhi,
          getSlotD_eq okB2 hhi, getSlotD_eq okO2 hhi, getSlotD_eq okLim hhi,
          getSlotD_eq okIdx hhi, getSlotD_eq okAcc hhi] using hcore
      obtain ⟨pcE, hiE, hpcE, hstE, hszE, hIE, hAE, hPE⟩ :=
        hloop ((getSlotD hi sLim).toNat - (getSlotD hi sIdx).toNat) pc hi rfl hpc
          rfl rfl rfl rfl rfl rfl (Nat.le_refl _) lastHit iF accF hcore'
      let r1 := indSetSz hi.size hhi hi rfl sIdx iF okIdx
      let r2 := indSetSz hi.size hhi r1.1 r1.2 sAcc accF okAcc
      refine ⟨rfl, pcE, hiE, hpcE, hstE,
        ind_frameLiveAgree_of_getSlotD (by cases lastHit <;> assumption)
          (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
          (by rw [r2.2]; exact hns) (by rw [r2.2]; exact hhi) fun s _ hlv => ?_⟩
      by_cases hA : s = sAcc
      · subst hA; rw [hAE]; dsimp only [r2, indSetSz]; exact (getSlotD_set_same _ _).symm
      · dsimp only [r2, indSetSz]; rw [getSlotD_set_ne _ _ hA]
        by_cases hI : s = sIdx
        · subst hI; rw [hIE]; exact (getSlotD_set_same okIdx hhi).symm
        · rw [getSlotD_set_ne okIdx hhi hI]
          have neD : ∀ t : Slot,
              ((liveIn.getD (st + 4) #[]).getD t.toNat false = false ∧
               (liveIn.getD (hitPc.toNat - fn.entry.toNat + 6) #[]).getD t.toNat false = false) →
              s ≠ t := fun t ⟨hS, hH⟩ heq => by
            subst heq; cases lastHit
            · simp only [Bool.false_eq_true, ↓reduceIte] at hlv; rw [hS] at hlv; cases hlv
            · simp only [↓reduceIte] at hlv; rw [hH] at hlv; cases hlv
          exact hPE s hI hA (neD t0 ⟨ht0S, ht0H⟩) (neD t1 ⟨ht1S, ht1H⟩) (neD t2 ⟨ht2S, ht2H⟩)
            (neD t3 ⟨ht3S, ht3H⟩) (neD t4 ⟨ht4S, ht4H⟩) (neD t5 ⟨ht5S, ht5H⟩)

/-! ## 6. Mode D (`link32_u8_skip`) Soundness -/

private theorem matchIndLinkPrefix_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {bOff : Nat} {sW sVis sLink sNxt sWb sP0 sP1 sBv tWp tA0 tA1 tWp2 : Slot} {mask : UInt64}
    {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hpref : matchIndLinkPrefix slice bOff =
      some (sW, sVis, sLink, sNxt, sWb, sP0, sP1, sBv, tWp, mask, tA0, tA1, tWp2))
    (hb10 : bOff + 10 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + bOff)
    (hBds : sW.toNat < fn.numSlots.toNat ∧ sVis.toNat < fn.numSlots.toNat ∧
      sLink.toNat < fn.numSlots.toNat ∧ sNxt.toNat < fn.numSlots.toNat ∧
      sWb.toNat < fn.numSlots.toNat ∧ sP0.toNat < fn.numSlots.toNat ∧
      sP1.toNat < fn.numSlots.toNat ∧ sBv.toNat < fn.numSlots.toNat ∧
      tWp.toNat < fn.numSlots.toNat ∧ tA0.toNat < fn.numSlots.toNat ∧
      tA1.toNat < fn.numSlots.toNat)
    (hDisj :
      sW ≠ sVis ∧ sW ≠ sNxt ∧ sW ≠ sWb ∧ sW ≠ sP0 ∧ sW ≠ sP1 ∧ sW ≠ sBv ∧
      sVis ≠ sNxt ∧ sVis ≠ sWb ∧ sVis ≠ sP0 ∧ sVis ≠ sP1 ∧ sVis ≠ sBv ∧
      sNxt ≠ sWb ∧ sNxt ≠ sP0 ∧ sNxt ≠ sP1 ∧ sNxt ≠ sBv ∧
      sWb ≠ sP0 ∧ sWb ≠ sP1 ∧ sWb ≠ sBv ∧ sP0 ≠ sP1 ∧ sP0 ≠ sBv ∧ sP1 ≠ sBv ∧
      sLink ≠ sW ∧ sLink ≠ sVis ∧ sLink ≠ sNxt ∧ sLink ≠ sWb ∧ sLink ≠ sP0 ∧ sLink ≠ sP1 ∧
      sLink ≠ sBv ∧ sLink ≠ tWp ∧ sLink ≠ tA0 ∧ sLink ≠ tA1 ∧
      tWp ≠ sW ∧ tWp ≠ sVis ∧ tWp ≠ sP0 ∧ tWp ≠ sNxt ∧ tWp ≠ sP1 ∧ tWp ≠ sWb ∧
      tA0 ≠ sW ∧ tA0 ≠ sVis ∧ tA0 ≠ tWp ∧ tA0 ≠ sP0 ∧
      tA1 ≠ sW ∧ tA1 ≠ sVis ∧ tA1 ≠ tWp ∧ tA1 ≠ sP0 ∧ tA1 ≠ sNxt ∧ tA1 ≠ sP1)
    (h0 : indAddr4Ok mem.size.toUInt64
      (getSlotD hi sLink + (((getSlotD hi sW <<< 1) &&& 0xffffffff) <<< 2)) = true)
    (h1 : indAddr4Ok mem.size.toUInt64
      (getSlotD hi sLink +
        (((((getSlotD hi sW <<< 1) &&& 0xffffffff) + 1) &&& 0xffffffff) <<< 2)) = true) :
    let wp0 := (getSlotD hi sW <<< 1) &&& 0xffffffff
    let p0 := getSlotD hi sLink + (wp0 <<< 2)
    let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz h0) hsz
    let wp1 := (wp0 + 1) &&& 0xffffffff
    let p1 := getSlotD hi sLink + (wp1 <<< 2)
    let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h1) hsz
    let vis1 := getSlotD hi sVis + 1
    let bv := wb &&& mask
    ∃ hi10,
      LocalSteps P pc hi mem (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi10 mem ∧
      (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (bOff + 10) ∧
      hi10.size = hi.size ∧
      getSlotD hi10 sW = getSlotD hi sW ∧ getSlotD hi10 sVis = vis1 ∧
      getSlotD hi10 sNxt = nxt ∧ getSlotD hi10 sWb = wb ∧
      getSlotD hi10 sP0 = p0 ∧ getSlotD hi10 sP1 = p1 ∧ getSlotD hi10 sBv = bv ∧
      (∀ s : Slot, s ≠ sVis → s ≠ sNxt → s ≠ sWb → s ≠ sP0 → s ≠ sP1 → s ≠ sBv →
        s ≠ tWp → s ≠ tA0 → s ≠ tA1 → getSlotD hi10 s = getSlotD hi s) := by
  unfold matchIndLinkPrefix at hpref
  split at hpref; rotate_left; cases hpref
  split at hpref <;> try cases hpref
  rename_i tWp' sW' tA0' tWp1 sP0' a2 b2 sNxt' sP0'' tWp4d tWp4s tA1' tWp5 sP1' a6 b6
    sWb' sP1'' sVis' sVis8 sBv' sWb9 mask'
    hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9
  split at hpref <;> try cases hpref
  rename_i sLink0 sLink1 hmL0 hmL1
  split at hpref; rotate_left; cases hpref
  rename_i hEqs
  simp only [Option.some.injEq, Prod.mk.injEq] at hpref
  obtain ⟨heqW, heqVis, heqL0, heqNxt, heqWb, heqP0, heqP1, heqBv, heqWp, heqM, heqA0, heqA1,
    heqWp2⟩ := hpref
  subst sW'; subst sVis'; subst sLink0; subst sNxt'; subst sWb'; subst sP0'; subst sP1'
  subst sBv'; subst tWp'; subst mask'; subst tA0'; subst tA1'; subst tWp2
  simp only [Bool.and_eq_true, beq_iff_eq] at hEqs
  rcases hEqs with ⟨⟨⟨⟨⟨⟨⟨⟨htWp1, hsP0''⟩, htWp4d⟩, htWp4s⟩, htWp5⟩, hsL1⟩, hsP1''⟩, hsVis8⟩, hsWb9⟩
  subst tWp1; subst sP0''; subst tWp4d; subst tWp4s; subst tWp5; subst sLink1; subst sP1''
  subst sVis8; subst sWb9
  rcases hBds with ⟨hWLt, hVisLt, hLinkLt, hNxtLt, hWbLt, hP0Lt, hP1Lt, hBvLt, hWpLt, hA0Lt, hA1Lt⟩
  rcases hDisj with ⟨hWVis, hWNxt, hWWb, hWP0, hWP1, hWBv,
    hVisNxt, hVisWb, hVisP0, hVisP1, hVisBv, hNxtWb, hNxtP0, hNxtP1, hNxtBv,
    hWbP0, hWbP1, hWbBv, hP0P1, hP0Bv, hP1Bv,
    hLW, hLVis, hLNxt, hLWb, hLP0, hLP1, hLBv, hLWp, hLA0, hLA1,
    hWpW, hWpVis, hWpP0, hWpNxt, hWpP1, hWpWb,
    hA0W, hA0Vis, hA0Wp, hA0P0, hA1W, hA1Vis, hA1Wp, hA1P0, hA1Nxt, hA1P1⟩
  have hsh1 : (1 : UInt8).toUInt64 = 1 := rfl
  have hsh2 : (2 : UInt8).toUInt64 = 2 := rfl
  let wp0 := (getSlotD hi sW <<< 1) &&& 0xffffffff
  let p0 := getSlotD hi sLink + (wp0 <<< 2)
  let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz h0) hsz
  let wp1 := (wp0 + 1) &&& 0xffffffff
  let p1 := getSlotD hi sLink + (wp1 <<< 2)
  let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h1) hsz
  let vis1 := getSlotD hi sVis + 1
  let bv := wb &&& mask
  -- Step 0: shlI tWp, sW, 1, 0xffffffff
  have okWp0 := slotOk_of_lt hns hWpLt
  obtain ⟨st0, hpc1⟩ := ind_step_shlI hwf hcode hs0 hpc (by omega) hsz hhi
    okWp0 (slotOk_of_lt hns hWLt)
  rw [hsh1] at st0
  let hi1 := Frame.set hi tWp wp0 okWp0 hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size ..
  have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
  have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
  -- Step 1: shlI tA0, tWp, 2, ~0
  have okA0_1 := slotOk_of_lt hns1 hA0Lt
  obtain ⟨st1, hpc2⟩ := ind_step_shlI hwf hcode hs1 hpc1 (by omega) hsz hhi1
    okA0_1 (slotOk_of_lt hns1 hWpLt)
  rw [hsh2, getSlotD_set_same okWp0 hhi, ind_u64_and_allOnes] at st1
  let hi2 := Frame.set hi1 tA0 (wp0 <<< 2) okA0_1 hhi1
  have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
  have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
  have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := by rw [hsz2]; exact hns
  -- Step 2: addM sP0, a2, b2
  have okP0_2 := slotOk_of_lt hns2 hP0Lt
  have okA0_2 := slotOk_of_lt hns2 hA0Lt
  have okL_2 := slotOk_of_lt hns2 hLinkLt
  have okA2 : Frame.SlotOk hi2 a2 := by
    rcases indCommArg?_spec hmL0 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
  have okB2 : Frame.SlotOk hi2 b2 := by
    rcases indCommArg?_spec hmL0 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
  obtain ⟨st2, hpc3⟩ := ind_step_addM hwf hcode hs2 hpc2 (by omega) hsz hhi2 okP0_2 okA2 okB2
  have h2L : getSlotD hi2 sLink = getSlotD hi sLink := by
    rw [getSlotD_set_ne okA0_1 hhi1 hLA0, getSlotD_set_ne okWp0 hhi hLWp]
  have hAdd2 : getSlotD hi2 a2 + getSlotD hi2 b2 = p0 := by
    rcases indCommArg?_spec hmL0 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [getSlotD_set_same okA0_1 hhi1, h2L, UInt64.add_comm]
    · rw [getSlotD_set_same okA0_1 hhi1, h2L]
  rw [hAdd2] at st2
  let hi3 := Frame.set hi2 sP0 p0 okP0_2 hhi2
  have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
  have hhi3 : hi3.size < USize.size := by rw [hsz3]; exact hhi
  have hns3 : fn.numSlots.toNat * 8 ≤ hi3.size := by rw [hsz3]; exact hns
  -- Step 3: ld4 sNxt, sP0
  have okNxt_3 := slotOk_of_lt hns3 hNxtLt
  have h3P0 : getSlotD hi3 sP0 = p0 := getSlotD_set_same okP0_2 hhi2
  have hfit0 : (getSlotD hi3 sP0).toUSize.toNat + 3 < mem.size := by
    rw [h3P0]; exact indAddr4Ok_lt hsz h0
  obtain ⟨st3, hpc4⟩ := ind_step_ld4 hwf hcode hs3 hpc3 (by omega) hsz hhi3
    okNxt_3 (slotOk_of_lt hns3 hP0Lt) hfit0
  rw [ld4_off_congr (congrArg UInt64.toUSize h3P0) hfit0 (indAddr4Ok_lt hsz h0) (hsz := hsz)] at st3
  let hi4 := Frame.set hi3 sNxt nxt okNxt_3 hhi3
  have hsz4 : hi4.size = hi.size := (Frame.set_size ..).trans hsz3
  have hhi4 : hi4.size < USize.size := by rw [hsz4]; exact hhi
  have hns4 : fn.numSlots.toNat * 8 ≤ hi4.size := by rw [hsz4]; exact hns
  -- Step 4: addI tWp, tWp, 1, 0xffffffff
  have okWp_4 := slotOk_of_lt hns4 hWpLt
  obtain ⟨st4, hpc5⟩ := ind_step_addI hwf hcode hs4 hpc4 (by omega) hsz hhi4 okWp_4 okWp_4
  have h4Wp : getSlotD hi4 tWp = wp0 := by
    rw [getSlotD_set_ne okNxt_3 hhi3 hWpNxt, getSlotD_set_ne okP0_2 hhi2 hWpP0,
      getSlotD_set_ne okA0_1 hhi1 hA0Wp.symm, getSlotD_set_same okWp0 hhi]
  rw [h4Wp] at st4
  let hi5 := Frame.set hi4 tWp wp1 okWp_4 hhi4
  have hsz5 : hi5.size = hi.size := (Frame.set_size ..).trans hsz4
  have hhi5 : hi5.size < USize.size := by rw [hsz5]; exact hhi
  have hns5 : fn.numSlots.toNat * 8 ≤ hi5.size := by rw [hsz5]; exact hns
  -- Step 5: shlI tA1, tWp, 2, ~0
  have okA1_5 := slotOk_of_lt hns5 hA1Lt
  obtain ⟨st5, hpc6⟩ := ind_step_shlI hwf hcode hs5 hpc5 (by omega) hsz hhi5
    okA1_5 (slotOk_of_lt hns5 hWpLt)
  rw [hsh2, getSlotD_set_same okWp_4 hhi4, ind_u64_and_allOnes] at st5
  let hi6 := Frame.set hi5 tA1 (wp1 <<< 2) okA1_5 hhi5
  have hsz6 : hi6.size = hi.size := (Frame.set_size ..).trans hsz5
  have hhi6 : hi6.size < USize.size := by rw [hsz6]; exact hhi
  have hns6 : fn.numSlots.toNat * 8 ≤ hi6.size := by rw [hsz6]; exact hns
  -- Step 6: addM sP1, a6, b6
  have okP1_6 := slotOk_of_lt hns6 hP1Lt
  have okA1_6 := slotOk_of_lt hns6 hA1Lt
  have okL_6 := slotOk_of_lt hns6 hLinkLt
  have okA6 : Frame.SlotOk hi6 a6 := by
    rcases indCommArg?_spec hmL1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
  have okB6 : Frame.SlotOk hi6 b6 := by
    rcases indCommArg?_spec hmL1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
  obtain ⟨st6, hpc7⟩ := ind_step_addM hwf hcode hs6 hpc6 (by omega) hsz hhi6 okP1_6 okA6 okB6
  have h6L : getSlotD hi6 sLink = getSlotD hi sLink := by
    rw [getSlotD_set_ne okA1_5 hhi5 hLA1, getSlotD_set_ne okWp_4 hhi4 hLWp,
      getSlotD_set_ne okNxt_3 hhi3 hLNxt, getSlotD_set_ne okP0_2 hhi2 hLP0, h2L]
  have hAdd6 : getSlotD hi6 a6 + getSlotD hi6 b6 = p1 := by
    rcases indCommArg?_spec hmL1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [getSlotD_set_same okA1_5 hhi5, h6L, UInt64.add_comm]
    · rw [getSlotD_set_same okA1_5 hhi5, h6L]
  rw [hAdd6] at st6
  let hi7 := Frame.set hi6 sP1 p1 okP1_6 hhi6
  have hsz7 : hi7.size = hi.size := (Frame.set_size ..).trans hsz6
  have hhi7 : hi7.size < USize.size := by rw [hsz7]; exact hhi
  have hns7 : fn.numSlots.toNat * 8 ≤ hi7.size := by rw [hsz7]; exact hns
  -- Step 7: ld4 sWb, sP1
  have okWb_7 := slotOk_of_lt hns7 hWbLt
  have h7P1 : getSlotD hi7 sP1 = p1 := getSlotD_set_same okP1_6 hhi6
  have hfit1 : (getSlotD hi7 sP1).toUSize.toNat + 3 < mem.size := by
    rw [h7P1]; exact indAddr4Ok_lt hsz h1
  obtain ⟨st7, hpc8⟩ := ind_step_ld4 hwf hcode hs7 hpc7 (by omega) hsz hhi7
    okWb_7 (slotOk_of_lt hns7 hP1Lt) hfit1
  rw [ld4_off_congr (congrArg UInt64.toUSize h7P1) hfit1 (indAddr4Ok_lt hsz h1) (hsz := hsz)] at st7
  let hi8 := Frame.set hi7 sWb wb okWb_7 hhi7
  have hsz8 : hi8.size = hi.size := (Frame.set_size ..).trans hsz7
  have hhi8 : hi8.size < USize.size := by rw [hsz8]; exact hhi
  have hns8 : fn.numSlots.toNat * 8 ≤ hi8.size := by rw [hsz8]; exact hns
  -- Step 8: addI sVis, sVis, 1
  have okVis_8 := slotOk_of_lt hns8 hVisLt
  obtain ⟨st8, hpc9⟩ := ind_step_addI hwf hcode hs8 hpc8 (by omega) hsz hhi8 okVis_8 okVis_8
  have h8Vis : getSlotD hi8 sVis = getSlotD hi sVis := by
    rw [getSlotD_set_ne okWb_7 hhi7 hVisWb, getSlotD_set_ne okP1_6 hhi6 hVisP1,
      getSlotD_set_ne okA1_5 hhi5 hA1Vis.symm, getSlotD_set_ne okWp_4 hhi4 hWpVis.symm,
      getSlotD_set_ne okNxt_3 hhi3 hVisNxt, getSlotD_set_ne okP0_2 hhi2 hVisP0,
      getSlotD_set_ne okA0_1 hhi1 hA0Vis.symm, getSlotD_set_ne okWp0 hhi hWpVis.symm]
  rw [h8Vis, ind_u64_and_allOnes] at st8
  let hi9 := Frame.set hi8 sVis vis1 okVis_8 hhi8
  have hsz9 : hi9.size = hi.size := (Frame.set_size ..).trans hsz8
  have hhi9 : hi9.size < USize.size := by rw [hsz9]; exact hhi
  have hns9 : fn.numSlots.toNat * 8 ≤ hi9.size := by rw [hsz9]; exact hns
  -- Step 9: andI sBv, sWb, mask
  have okBv_9 := slotOk_of_lt hns9 hBvLt
  obtain ⟨st9, hpc10⟩ := ind_step_andI hwf hcode hs9 hpc9 (by omega) hsz hhi9
    okBv_9 (slotOk_of_lt hns9 hWbLt)
  have h9Wb : getSlotD hi9 sWb = wb := by
    rw [getSlotD_set_ne okVis_8 hhi8 hVisWb.symm, getSlotD_set_same okWb_7 hhi7]
  rw [h9Wb] at st9
  let hi10 := Frame.set hi9 sBv bv okBv_9 hhi9
  have hsz10 : hi10.size = hi.size := (Frame.set_size ..).trans hsz9
  have hpres10 : ∀ s : Slot, s ≠ sVis → s ≠ sNxt → s ≠ sWb → s ≠ sP0 → s ≠ sP1 → s ≠ sBv →
      s ≠ tWp → s ≠ tA0 → s ≠ tA1 → getSlotD hi10 s = getSlotD hi s :=
    fun s hV hN hW' hP0 hP1 hBv hWp hA0 hA1 => by
      rw [getSlotD_set_ne okBv_9 hhi9 hBv, getSlotD_set_ne okVis_8 hhi8 hV,
        getSlotD_set_ne okWb_7 hhi7 hW', getSlotD_set_ne okP1_6 hhi6 hP1,
        getSlotD_set_ne okA1_5 hhi5 hA1, getSlotD_set_ne okWp_4 hhi4 hWp,
        getSlotD_set_ne okNxt_3 hhi3 hN, getSlotD_set_ne okP0_2 hhi2 hP0,
        getSlotD_set_ne okA0_1 hhi1 hA0, getSlotD_set_ne okWp0 hhi hWp]
  refine ⟨hi10,
    ((((((((st0.trans st1).trans st2).trans st3).trans st4).trans st5).trans
      st6).trans st7).trans st8).trans st9,
    hpc10, hsz10,
    hpres10 sW hWVis hWNxt hWWb hWP0 hWP1 hWBv hWpW.symm hA0W.symm hA1W.symm,
    by rw [getSlotD_set_ne okBv_9 hhi9 hVisBv, getSlotD_set_same okVis_8 hhi8],
    by rw [getSlotD_set_ne okBv_9 hhi9 hNxtBv, getSlotD_set_ne okVis_8 hhi8 hVisNxt.symm,
        getSlotD_set_ne okWb_7 hhi7 hNxtWb, getSlotD_set_ne okP1_6 hhi6 hNxtP1,
        getSlotD_set_ne okA1_5 hhi5 hA1Nxt.symm, getSlotD_set_ne okWp_4 hhi4 hWpNxt.symm,
        getSlotD_set_same okNxt_3 hhi3],
    by rw [getSlotD_set_ne okBv_9 hhi9 hWbBv, h9Wb],
    by rw [getSlotD_set_ne okBv_9 hhi9 hP0Bv, getSlotD_set_ne okVis_8 hhi8 hVisP0.symm,
        getSlotD_set_ne okWb_7 hhi7 hWbP0.symm, getSlotD_set_ne okP1_6 hhi6 hP0P1,
        getSlotD_set_ne okA1_5 hhi5 hA1P0.symm, getSlotD_set_ne okWp_4 hhi4 hWpP0.symm,
        getSlotD_set_ne okNxt_3 hhi3 hNxtP0.symm, h3P0],
    by rw [getSlotD_set_ne okBv_9 hhi9 hP1Bv, getSlotD_set_ne okVis_8 hhi8 hVisP1.symm,
        getSlotD_set_ne okWb_7 hhi7 hWbP1.symm, h7P1],
    getSlotD_set_same okBv_9 hhi9, hpres10⟩

private theorem checkIndLink32U8D1_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndLink32U8Desc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hd1 : checkIndLink32U8D1At fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndLink32U8Hi d hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧ ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  unfold checkIndLink32U8D1At at hd1; dsimp only at hd1
  split at hd1; rotate_left; cases hd1; rename_i hst13
  split at hd1 <;> try cases hd1
  rename_i sW sVis sLink sNxt sWb sP0 sP1 sBv tWp mask tA0 tA1 tWp2 sPv a10 b10
    sBvv sPv' sBvv' imm contPc hpref hs10 hs11 hs12
  split at hd1 <;> try cases hd1
  rename_i sTbl hmTbl
  split at hd1; rotate_left; cases hd1; rename_i hTailC
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hTailC
  rcases hTailC with ⟨⟨heqPv, heqBvv⟩, hContLe⟩; subst sPv'; subst sBvv'
  split at hd1; rotate_left; cases hd1; rename_i hCont3
  split at hd1 <;> try cases hd1
  rename_i sNxtC sent endPc sPrev sWm1 sWm2 sNxtM backPc hc0 hc1 hc2 hc3
  split at hd1; rotate_left; cases hd1; rename_i hContRegs
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hContRegs
  rcases hContRegs with ⟨⟨⟨⟨⟨hsNxtC, hsWm1⟩, hsWm2⟩, hsNxtM⟩, hBkEq⟩, hEndLe⟩
  subst sNxtC; subst sWm1; subst sWm2; subst sNxtM
  split at hd1; rotate_left; cases hd1; rename_i hcond
  simp only [Option.some.injEq] at hd1; subst hd1
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    List.all_cons, List.all_nil, Bool.and_true, indSlotNotIn, List.contains_eq_mem,
    List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_true'] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨hEndLt, hBLvSz⟩, hELvSz⟩, ⟨⟨⟨⟨⟨hWLt, hPrevLt, hVisLt, hNxtLt, hWbLt,
    hP0Lt, hP1Lt, hBvLt, hPvLt, hBvvLt⟩, hLinkLt, hTblLt⟩, hWpLt⟩, hA0Lt⟩, hA1Lt⟩⟩, hPw⟩,
    ⟨⟨hWpD, hA0D⟩, hA1D⟩⟩
  rcases hPw with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
    ⟨⟨hWPr, hWVis⟩, hWNxt⟩, hWWb⟩, hWP0⟩, hWP1⟩, hWBv⟩, hWPv⟩, hWBvv⟩,
    hPrVis⟩, hPrNxt⟩, hPrWb⟩, hPrP0⟩, hPrP1⟩, hPrBv⟩, hPrPv⟩, hPrBvv⟩,
    hVisNxt⟩, hVisWb⟩, hVisP0⟩, hVisP1⟩, hVisBv⟩, hVisPv⟩, hVisBvv⟩,
    hNxtWb⟩, hNxtP0⟩, hNxtP1⟩, hNxtBv⟩, hNxtPv⟩, hNxtBvv⟩,
    hWbP0⟩, hWbP1⟩, hWbBv⟩, hWbPv⟩, hWbBvv⟩,
    hP0P1⟩, hP0Bv⟩, hP0Pv⟩, hP0Bvv⟩, hP1Bv⟩, hP1Pv⟩, hP1Bvv⟩,
    hBvPv⟩, hBvBvv⟩, hPvBvv⟩, hLTbl⟩,
    ⟨⟨⟨⟨⟨hLW, hLPr, hLVis, hLNxt, hLWb, hLP0, hLP1, hLBv, hLPv, hLBvv⟩, hLWp⟩, hLA0⟩, hLA1⟩,
     ⟨⟨⟨⟨hTW, hTPr, hTVis, hTNxt, hTWb, hTP0, hTP1, hTBv, hTPv, hTBvv⟩, hTWp⟩, hTA0⟩, hTA1⟩⟩⟩,
    hWpW⟩, hWpPr⟩, hWpVis⟩, hWpP0⟩, hWpNxt⟩, hWpP1⟩, hWpWb⟩, hWpBv⟩, hWpPv⟩,
    hA0W⟩, hA0Pr⟩, hA0Vis⟩, hA0Wp⟩, hA0P0⟩,
    hA1W⟩, hA1Pr⟩, hA1Vis⟩, hA1Wp⟩, hA1P0⟩, hA1Nxt⟩, hA1P1⟩
  have okW := indOk hns hWLt; have okPr := indOk hns hPrevLt; have okVis := indOk hns hVisLt
  have okL := indOk hns hLinkLt; have okT := indOk hns hTblLt; have okN := indOk hns hNxtLt
  have okWb := indOk hns hWbLt; have okP0 := indOk hns hP0Lt; have okP1 := indOk hns hP1Lt
  have okBv := indOk hns hBvLt; have okPv := indOk hns hPvLt; have okBvv := indOk hns hBvvLt
  unfold execIndLink32U8Hi at hexec; dsimp only at hexec
  simp only [hsz, okW, okPr, okVis, okL, okT, okN, okWb, okP0, okP1, ↓reduceDIte] at hexec
  cases hcore : indLink32U8Core false (Frame.get hi sLink okL hhi) (Frame.get hi sTbl okT hhi)
      mask imm sent none mem hsz 65536 (Frame.get hi sW okW hhi) (Frame.get hi sPrev okPr hhi)
      (Frame.get hi sVis okVis hhi) with
  | none => rw [hcore] at hexec; cases hexec
  | some res =>
    rw [hcore] at hexec
    have hOptOk : (indSlotOptOk hi.size (some sBv) && indSlotOptOk hi.size (some sPv) &&
        indSlotOptOk hi.size (some sBvv)) = true := by
      simp [indSlotOptOk, okBv, okPv, okBvv]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hOptOk, ↓reduceDIte,
      KernelLinOut.ok.injEq] at hexec
    obtain ⟨rfl, hhi'Eq, rfl⟩ := hexec
    have hloop : ∀ (fuel : Nat) (pcC : USize) (hiC : ByteArray),
        hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
        getSlotD hiC sLink = getSlotD hi sLink → getSlotD hiC sTbl = getSlotD hi sTbl →
        ∀ (r : IndLinkRes),
        indLink32U8Core false (getSlotD hi sLink) (getSlotD hi sTbl) mask imm sent none mem hsz
          fuel (getSlotD hiC sW) (getSlotD hiC sPrev) (getSlotD hiC sVis) = some r →
        ∃ pcEnd hiEnd,
          pcEnd.toNat = fn.entry.toNat + (if r.isEnd then endPc.toNat - fn.entry.toNat else st +
            13) ∧
          LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
          getSlotD hiEnd sW = r.w ∧ getSlotD hiEnd sPrev = r.prev ∧ getSlotD hiEnd sVis = r.vis ∧
          getSlotD hiEnd sNxt = r.nxt ∧ getSlotD hiEnd sWb = r.wb ∧ getSlotD hiEnd sP0 = r.p0 ∧
          getSlotD hiEnd sP1 = r.p1 ∧ getSlotD hiEnd sBv = r.bv ∧ getSlotD hiEnd sPv = r.pv ∧
          getSlotD hiEnd sBvv = r.bvv ∧
          (∀ s : Slot, s ≠ sW → s ≠ sPrev → s ≠ sVis → s ≠ sNxt → s ≠ sWb → s ≠ sP0 →
            s ≠ sP1 → s ≠ sBv → s ≠ sPv → s ≠ sBvv →
            ((liveIn.getD (st + 13) #[]).getD s.toNat false = true ∨
             (liveIn.getD (endPc.toNat - fn.entry.toNat) #[]).getD s.toNat false = true) →
            getSlotD hiEnd s = getSlotD hiC s) := by
      intro fuel; induction fuel with
      | zero => intro _ _ _ _ _ _ _ h; cases h
      | succ f ih =>
        intro pcC hiC hszC hpcC hLC hTC r hrun
        obtain ⟨hhiC, hnsC⟩ := indMeta hszC hhi hns
        unfold indLink32U8Core at hrun
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrun
        split at hrun; rotate_left; cases hrun; rename_i h0
        split at hrun; rotate_left; cases hrun; rename_i h1
        split at hrun; rotate_left; cases hrun; rename_i h2
        have h0C : indAddr4Ok mem.size.toUInt64
            (getSlotD hiC sLink + (((getSlotD hiC sW <<< 1) &&& 0xffffffff) <<< 2)) = true := by
          rwa [hLC]
        have h1C : indAddr4Ok mem.size.toUInt64
            (getSlotD hiC sLink +
              (((((getSlotD hiC sW <<< 1) &&& 0xffffffff) + 1) &&& 0xffffffff) <<< 2)) = true := by
          rwa [hLC]
        obtain ⟨hi10, hst09, hpc10, hsz10, h10W, h10Vis, h10Nxt, h10Wb, h10P0, h10P1, h10Bv,
          h10Pres⟩ := matchIndLinkPrefix_local hwf hcode hpref (by omega) hsz hhiC hnsC hpcC
            ⟨hWLt, hVisLt, hLinkLt, hNxtLt, hWbLt, hP0Lt, hP1Lt, hBvLt, hWpLt, hA0Lt, hA1Lt⟩
            ⟨hWVis, hWNxt, hWWb, hWP0, hWP1, hWBv, hVisNxt, hVisWb, hVisP0, hVisP1, hVisBv,
              hNxtWb, hNxtP0, hNxtP1, hNxtBv, hWbP0, hWbP1, hWbBv, hP0P1, hP0Bv, hP1Bv,
              hLW.symm, hLVis.symm, hLNxt.symm, hLWb.symm, hLP0.symm, hLP1.symm, hLBv.symm,
              hLWp, hLA0, hLA1, hWpW, hWpVis, hWpP0, hWpNxt, hWpP1, hWpWb,
              hA0W, hA0Vis, hA0Wp, hA0P0, hA1W, hA1Vis, hA1Wp, hA1P0, hA1Nxt, hA1P1⟩
            h0C h1C
        have hsz10' : hi10.size = hi.size := hsz10.trans hszC
        obtain ⟨hhi10, hns10⟩ := indMeta hsz10' hhi hns
        let wp0 := (getSlotD hiC sW <<< 1) &&& 0xffffffff
        let p0 := getSlotD hi sLink + (wp0 <<< 2)
        let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz h0) hsz
        let wp1 := (wp0 + 1) &&& 0xffffffff; let p1 := getSlotD hi sLink + (wp1 <<< 2)
        let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h1) hsz
        let vis1 := getSlotD hiC sVis + 1; let bv := wb &&& mask
        let pv := getSlotD hi sTbl + bv; let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz h2)
        have h10P0' : getSlotD hi10 sP0 = p0 := by simpa [p0, wp0, hLC] using h10P0
        have h10P1' : getSlotD hi10 sP1 = p1 := by simpa [p1, wp1, wp0, hLC] using h10P1
        have h10Nxt' : getSlotD hi10 sNxt = nxt := by
          rw [h10Nxt]; exact ld4_off_congr (by simp [p0, wp0, hLC]) _ _
        have h10Wb' : getSlotD hi10 sWb = wb := by
          rw [h10Wb]; exact ld4_off_congr (by simp [p1, wp1, wp0, hLC]) _ _
        have h10Bv' : getSlotD hi10 sBv = bv := by
          rw [h10Bv]; dsimp only [bv]; congr 1; exact ld4_off_congr (by simp [p1, wp1, wp0,
            hLC]) _ _
        have h10T : getSlotD hi10 sTbl = getSlotD hi sTbl :=
          (h10Pres sTbl hTVis.symm hTNxt.symm hTWb.symm hTP0.symm hTP1.symm hTBv.symm
            hTWp hTA0 hTA1).trans hTC
        have okPv10 := slotOk_of_lt hns10 hPvLt
        have okBv10 := slotOk_of_lt hns10 hBvLt; have okT10 := slotOk_of_lt hns10 hTblLt
        have okA10 : Frame.SlotOk hi10 a10 := by
          rcases indCommArg?_spec hmTbl with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
        have okB10 : Frame.SlotOk hi10 b10 := by
          rcases indCommArg?_spec hmTbl with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
        obtain ⟨st10, hpc11⟩ := ind_step_addM hwf hcode hs10 hpc10 (by omega) hsz hhi10
          okPv10 okA10 okB10
        have hAdd10 : getSlotD hi10 a10 + getSlotD hi10 b10 = pv := by
          rcases indCommArg?_spec hmTbl with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
          · rw [h10Bv', h10T, UInt64.add_comm]
          · rw [h10Bv', h10T]
        rw [hAdd10] at st10
        let hi11 := Frame.set hi10 sPv pv okPv10 hhi10
        have hsz11 : hi11.size = hi.size := (Frame.set_size ..).trans hsz10'
        obtain ⟨hhi11, hns11⟩ := indMeta hsz11 hhi hns
        have okBvv11 := slotOk_of_lt hns11 hBvvLt
        have h11Pv : getSlotD hi11 sPv = pv := getSlotD_set_same okPv10 hhi10
        have hfit2 : (getSlotD hi11 sPv).toUSize.toNat < mem.size := by
          rw [h11Pv]; exact indAddr1Ok_lt hsz h2
        obtain ⟨st11, hpc12⟩ := ind_step_ld1 hwf hcode hs11 hpc11 (by omega) hsz hhi11
          okBvv11 (slotOk_of_lt hns11 hPvLt) hfit2
        rw [ld1_off_congr (congrArg UInt64.toUSize h11Pv) hfit2 (indAddr1Ok_lt hsz h2)] at st11
        let hi12 := Frame.set hi11 sBvv bvv okBvv11 hhi11
        have hsz12 : hi12.size = hi.size := (Frame.set_size ..).trans hsz11
        obtain ⟨hhi12, hns12⟩ := indMeta hsz12 hhi hns
        have h12Pres : ∀ s : Slot, s ≠ sW → s ≠ sPrev → s ≠ sVis → s ≠ sNxt → s ≠ sWb →
            s ≠ sP0 → s ≠ sP1 → s ≠ sBv → s ≠ sPv → s ≠ sBvv →
            ((liveIn.getD (st + 13) #[]).getD s.toNat false = true ∨
             (liveIn.getD (endPc.toNat - fn.entry.toNat) #[]).getD s.toNat false = true) →
            getSlotD hi12 s = getSlotD hiC s :=
          fun s hW hPr hVi hN hWb' hP0' hP1' hBv' hPv' hBvv' hlv => by
            have neT : ∀ t : Slot,
                ((t = sW ∨ t = sPrev ∨ t = sVis ∨ t = sNxt ∨ t = sWb ∨ t = sP0 ∨ t = sP1 ∨
                  t = sBv ∨ t = sPv ∨ t = sBvv) ∨
                  ((liveIn.getD (st + 13) #[]).getD t.toNat false = false ∧
                   (liveIn.getD (endPc.toNat - fn.entry.toNat) #[]).getD t.toNat false = false)) →
                s ≠ t := fun t ht heq => by
              subst t
              rcases ht with (h|h|h|h|h|h|h|h|h|h) | ⟨hb, he⟩
              · exact hW h
              · exact hPr h
              · exact hVi h
              · exact hN h
              · exact hWb' h
              · exact hP0' h
              · exact hP1' h
              · exact hBv' h
              · exact hPv' h
              · exact hBvv' h
              · rcases hlv with h | h
                · rw [hb] at h; cases h
                · rw [he] at h; cases h
            rw [getSlotD_set_ne okBvv11 hhi11 hBvv', getSlotD_set_ne okPv10 hhi10 hPv']
            exact h10Pres s hVi hN hWb' hP0' hP1' hBv' (neT tWp hWpD) (neT tA0 hA0D) (neT tA1 hA1D)
        have h12W : getSlotD hi12 sW = getSlotD hiC sW := by
          rw [getSlotD_set_ne okBvv11 hhi11 hWBvv, getSlotD_set_ne okPv10 hhi10 hWPv, h10W]
        have h12Pr : getSlotD hi12 sPrev = getSlotD hiC sPrev := by
          rw [getSlotD_set_ne okBvv11 hhi11 hPrBvv, getSlotD_set_ne okPv10 hhi10 hPrPv,
            h10Pres sPrev hPrVis hPrNxt hPrWb hPrP0 hPrP1 hPrBv hWpPr.symm hA0Pr.symm hA1Pr.symm]
        have h12Vis : getSlotD hi12 sVis = vis1 := by
          rw [getSlotD_set_ne okBvv11 hhi11 hVisBvv, getSlotD_set_ne okPv10 hhi10 hVisPv, h10Vis]
        have h12Nxt : getSlotD hi12 sNxt = nxt := by
          rw [getSlotD_set_ne okBvv11 hhi11 hNxtBvv, getSlotD_set_ne okPv10 hhi10 hNxtPv, h10Nxt']
        have h12Wb : getSlotD hi12 sWb = wb := by
          rw [getSlotD_set_ne okBvv11 hhi11 hWbBvv, getSlotD_set_ne okPv10 hhi10 hWbPv, h10Wb']
        have h12P0 : getSlotD hi12 sP0 = p0 := by
          rw [getSlotD_set_ne okBvv11 hhi11 hP0Bvv, getSlotD_set_ne okPv10 hhi10 hP0Pv, h10P0']
        have h12P1 : getSlotD hi12 sP1 = p1 := by
          rw [getSlotD_set_ne okBvv11 hhi11 hP1Bvv, getSlotD_set_ne okPv10 hhi10 hP1Pv, h10P1']
        have h12Bv : getSlotD hi12 sBv = bv := by
          rw [getSlotD_set_ne okBvv11 hhi11 hBvBvv, getSlotD_set_ne okPv10 hhi10 hBvPv, h10Bv']
        have h12Pv : getSlotD hi12 sPv = pv := by rw [getSlotD_set_ne okBvv11 hhi11 hPvBvv, h11Pv]
        have h12Bvv : getSlotD hi12 sBvv = bvv := getSlotD_set_same okBvv11 hhi11
        obtain ⟨st12, hpc13⟩ := ind_step_jeqI hwf hcode hs12 hpc12 (by omega) hsz hhi12
          (slotOk_of_lt hns12 hBvvLt)
        rw [h12Bvv] at st12
        have hrun' : (if (bvv == imm) = true then
            if (nxt == sent) = true then
              some ⟨true, getSlotD hiC sW, getSlotD hiC sPrev, vis1, nxt, wb, p0, p1, bv, pv, bvv⟩
            else indLink32U8Core false (getSlotD hi sLink) (getSlotD hi sTbl) mask imm sent none
              mem hsz f nxt (getSlotD hiC sW) vis1
          else some ⟨false, getSlotD hiC sW, getSlotD hiC sPrev, vis1, nxt, wb, p0, p1, bv, pv,
            bvv⟩)
          = some r := hrun
        by_cases heqI : (bvv == imm) = true
        · simp only [heqI, ↓reduceIte] at st12 hrun'
          have h012 : LocalSteps P pcC hiC mem contPc.toUSize hi12 mem :=
            ((hst09.trans st10).trans st11).trans st12
          have hpcCont : contPc.toUSize.toNat =
              fn.entry.toNat + (contPc.toNat - fn.entry.toNat) := by
                rw [UInt32.toNat_toUSize]; omega
          obtain ⟨stc0, hpcC1⟩ := ind_step_jeqI hwf hcode hc0 hpcCont (by omega) hsz hhi12
            (slotOk_of_lt hns12 hNxtLt)
          rw [h12Nxt] at stc0
          by_cases hsent : (nxt == sent) = true
          · simp only [hsent, ↓reduceIte, Option.some.injEq] at stc0 hrun'; subst hrun'
            exact ⟨endPc.toUSize, hi12, by rw [UInt32.toNat_toUSize]; simp only [↓reduceIte]; omega,
              h012.trans stc0, hsz12, h12W, h12Pr, h12Vis, h12Nxt, h12Wb, h12P0, h12P1,
              h12Bv, h12Pv, h12Bvv, h12Pres⟩
          · have hsentF : (nxt == sent) = false := Bool.eq_false_iff.mpr hsent
            simp only [hsentF, Bool.false_eq_true, ↓reduceIte] at stc0 hrun'
            have okPr12 := slotOk_of_lt hns12 hPrevLt
            obtain ⟨stc1, hpcC2⟩ := ind_step_mov hwf hcode hc1 hpcC1 (by omega) hsz hhi12
              okPr12 (slotOk_of_lt hns12 hWLt)
            rw [h12W] at stc1
            let hi13 := Frame.set hi12 sPrev (getSlotD hiC sW) okPr12 hhi12
            have hsz13 : hi13.size = hi.size := (Frame.set_size ..).trans hsz12
            obtain ⟨hhi13, hns13⟩ := indMeta hsz13 hhi hns
            have okW13 := slotOk_of_lt hns13 hWLt
            obtain ⟨stc2, hpcC3⟩ := ind_step_mov hwf hcode hc2 hpcC2 (by omega) hsz hhi13
              okW13 (slotOk_of_lt hns13 hNxtLt)
            have h13Nxt : getSlotD hi13 sNxt = nxt := by
              rw [getSlotD_set_ne okPr12 hhi12 hPrNxt.symm, h12Nxt]
            rw [h13Nxt] at stc2
            let hi14 := Frame.set hi13 sW nxt okW13 hhi13
            have hsz14 : hi14.size = hi.size := (Frame.set_size ..).trans hsz13
            have hhi14 : hi14.size < USize.size := by rw [hsz14]; exact hhi
            have stc3 := ind_step_jmp hcode hc3 hpcC3 hsz hhi14
            have h14W : getSlotD hi14 sW = nxt := getSlotD_set_same okW13 hhi13
            have h14Pr : getSlotD hi14 sPrev = getSlotD hiC sW := by
              rw [getSlotD_set_ne okW13 hhi13 hWPr.symm, getSlotD_set_same okPr12 hhi12]
            have h14Vis : getSlotD hi14 sVis = vis1 := by
              rw [getSlotD_set_ne okW13 hhi13 hWVis.symm, getSlotD_set_ne okPr12 hhi12 hPrVis.symm,
                h12Vis]
            have h14L : getSlotD hi14 sLink = getSlotD hi sLink := by
              rw [getSlotD_set_ne okW13 hhi13 hLW.symm, getSlotD_set_ne okPr12 hhi12 hLPr.symm,
                getSlotD_set_ne okBvv11 hhi11 hLBvv.symm, getSlotD_set_ne okPv10 hhi10 hLPv.symm,
                h10Pres sLink hLVis.symm hLNxt.symm hLWb.symm hLP0.symm hLP1.symm hLBv.symm
                  hLWp hLA0 hLA1, hLC]
            have h14T : getSlotD hi14 sTbl = getSlotD hi sTbl := by
              rw [getSlotD_set_ne okW13 hhi13 hTW.symm, getSlotD_set_ne okPr12 hhi12 hTPr.symm,
                getSlotD_set_ne okBvv11 hhi11 hTBvv.symm, getSlotD_set_ne okPv10 hhi10 hTPv.symm,
                  h10T]
            obtain ⟨pcE, hiE, hpcE, hstRest, hszE, hWE, hPrE, hViE, hNE, hWbE, hP0E, hP1E,
              hBvE, hPvE, hBvvE, hRestP⟩ :=
              ih backPc.toUSize hi14 hsz14 (by rw [UInt32.toNat_toUSize, hBkEq]) h14L h14T r
                (by rw [h14W, h14Pr, h14Vis]; exact hrun')
            exact ⟨pcE, hiE, hpcE,
              ((((h012.trans stc0).trans stc1).trans stc2).trans stc3).trans hstRest,
              hszE, hWE, hPrE, hViE, hNE, hWbE, hP0E, hP1E, hBvE, hPvE, hBvvE,
              fun s hW hPr hVi hN hWb' hP0' hP1' hBv' hPv' hBvv' hlv =>
                (hRestP s hW hPr hVi hN hWb' hP0' hP1' hBv' hPv' hBvv' hlv).trans (by
                  rw [getSlotD_set_ne okW13 hhi13 hW, getSlotD_set_ne okPr12 hhi12 hPr]
                  exact h12Pres s hW hPr hVi hN hWb' hP0' hP1' hBv' hPv' hBvv' hlv)⟩
        · have heqIF : (bvv == imm) = false := Bool.eq_false_iff.mpr heqI
          simp only [heqIF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at st12 hrun'
          subst hrun'
          exact ⟨pcC + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, hi12, hpc13,
            ((hst09.trans st10).trans st11).trans st12, hsz12,
            h12W, h12Pr, h12Vis, h12Nxt, h12Wb, h12P0, h12P1, h12Bv, h12Pv, h12Bvv, h12Pres⟩
    have hcore' : indLink32U8Core false (getSlotD hi sLink) (getSlotD hi sTbl) mask imm sent
        none mem hsz 65536 (getSlotD hi sW) (getSlotD hi sPrev) (getSlotD hi sVis) = some res := by
      simpa [getSlotD_eq okL hhi, getSlotD_eq okT hhi, getSlotD_eq okW hhi,
        getSlotD_eq okPr hhi, getSlotD_eq okVis hhi] using hcore
    obtain ⟨pcE, hiE, hpcE, hstE, hszE, hWE, hPrE, hViE, hNE, hWbE, hP0E, hP1E, hBvE, hPvE,
      hBvvE, hPE⟩ := hloop 65536 pc hi rfl hpc rfl rfl res hcore'
    let r1 := indSetSz hi.size hhi hi rfl sW res.w okW
    let r2 := indSetSz hi.size hhi r1.1 r1.2 sPrev res.prev okPr
    let r3 := indSetSz hi.size hhi r2.1 r2.2 sVis res.vis okVis
    let r4 := indSetSz hi.size hhi r3.1 r3.2 sNxt res.nxt okN
    let r5 := indSetSz hi.size hhi r4.1 r4.2 sWb res.wb okWb
    let r6 := indSetSz hi.size hhi r5.1 r5.2 sP0 res.p0 okP0
    let r7 := indSetSz hi.size hhi r6.1 r6.2 sP1 res.p1 okP1
    let r8 := indSetSz hi.size hhi r7.1 r7.2 sBv res.bv okBv
    let r9 := indSetSz hi.size hhi r8.1 r8.2 sPv res.pv okPv
    let r10 := indSetSz hi.size hhi r9.1 r9.2 sBvv res.bvv okBvv
    rw [← hhi'Eq]
    refine ⟨rfl, pcE, hiE, hpcE, hstE,
      ind_frameLiveAgree_of_getSlotD (by cases res.isEnd <;> assumption)
        (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
        (by rw [r10.2]; exact hns) (by rw [r10.2]; exact hhi) fun s _ hlv => ?_⟩
    dsimp only [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, indSetSz]; repeat rw [getSlotD_set]
    by_cases h10 : s = sBvv; · subst h10; simp [hBvvE]
    by_cases h9 : s = sPv; · subst h9; simp [h10, hPvE]
    by_cases h8 : s = sBv; · subst h8; simp [h10, h9, hBvE]
    by_cases h7 : s = sP1; · subst h7; simp [h10, h9, h8, hP1E]
    by_cases h6 : s = sP0; · subst h6; simp [h10, h9, h8, h7, hP0E]
    by_cases h5 : s = sWb; · subst h5; simp [h10, h9, h8, h7, h6, hWbE]
    by_cases h4 : s = sNxt; · subst h4; simp [h10, h9, h8, h7, h6, h5, hNE]
    by_cases h3 : s = sVis; · subst h3; simp [h10, h9, h8, h7, h6, h5, h4, hViE]
    by_cases h2 : s = sPrev; · subst h2; simp [h10, h9, h8, h7, h6, h5, h4, h3, hPrE]
    by_cases h1 : s = sW; · subst h1; simp [h10, h9, h8, h7, h6, h5, h4, h3, h2, hWE]
    simp only [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, ↓reduceIte]
    exact hPE s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (by
      cases he : res.isEnd
      · rw [he] at hlv; simp only [Bool.false_eq_true, ↓reduceIte] at hlv; exact Or.inl hlv
      · rw [he] at hlv; simp only [↓reduceIte] at hlv; exact Or.inr hlv)

private theorem checkIndLink32U8D2_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndLink32U8Desc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hd2 : checkIndLink32U8D2At fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndLink32U8Hi d hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧ ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  unfold checkIndLink32U8D2At at hd2; dsimp only at hd2
  split at hd2; rotate_left; cases hd2; rename_i hst1
  split at hd2 <;> try cases hd2
  rename_i sWh sent bodyPc hsHdr
  split at hd2; rotate_left; cases hd2; rename_i hBodyLe
  split at hd2; rotate_left; cases hd2; rename_i hBt15
  split at hd2 <;> try cases hd2
  rename_i sW sVis sLink sNxt sWb sP0 sP1 tBv tWp mask tA0 tA1 tWp2
    a10 b10 breakPc1 tBvv sTbl tBv11 tBvv' imm breakPc2 sPrev sWm1 sWm2 sNxtM backPc
    hpref hb10 hb11 hb12 hb13 hb14 hb15
  split at hd2 <;> try cases hd2
  rename_i sSkip hmSkip
  by_cases hRegs : (sWh == sW && tBv11 == tBv && tBvv' == tBvv && breakPc2 == breakPc1 &&
      sWm1 == sW && sWm2 == sW && sNxtM == sNxt &&
      backPc.toNat == fn.entry.toNat + st && decide (fn.entry.toNat ≤ breakPc1.toNat)) = true
  rotate_left
  · simp [hRegs] at hd2
  simp only [hRegs, ↓reduceIte] at hd2
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hRegs
  rcases hRegs with ⟨⟨⟨⟨⟨⟨⟨⟨hsWh, htBv11⟩, htBvv'⟩, hBrkEq⟩, hsWm1⟩, hsWm2⟩, hsNxtM⟩, hBkEq⟩,
    hBrkLe⟩
  subst sWh; subst tBv11; subst tBvv'; subst breakPc2; subst sWm1; subst sWm2; subst sNxtM
  obtain ⟨hcond, hdEq⟩ := ite_some_eq_some hd2; subst hdEq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    List.all_cons, List.all_nil, Bool.and_true, indSlotNotIn, List.contains_eq_mem,
    List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_true'] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨hBrkLt, hBLvSz⟩, hELvSz⟩, ⟨⟨⟨hWLt, hPrevLt, hVisLt, hNxtLt, hWbLt,
    hP0Lt, hP1Lt⟩, hLinkLt, hTblLt, hSkipLt⟩, hWpLt, hA0Lt, hA1Lt, hBvLt, hBvvLt⟩⟩, hPw⟩,
    ⟨⟨⟨⟨⟨hWpD, hA0D, hA1D, hBvD, hBvvD⟩, hNxtED⟩, hWbED⟩, hP0ED⟩, hP1ED⟩⟩
  rcases hPw with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
    hWPr, hWVis⟩, hWNxt⟩, hWWb⟩, hWP0⟩, hWP1⟩, hPrVis⟩, hPrNxt⟩, hPrWb⟩, hPrP0⟩, hPrP1⟩,
    hVisNxt⟩, hVisWb⟩, hVisP0⟩, hVisP1⟩, hNxtWb⟩, hNxtP0⟩, hNxtP1⟩, hWbP0⟩, hWbP1⟩, hP0P1⟩,
    ⟨⟨⟨hLW, hLPr, hLVis, hLNxt, hLWb, hLP0, hLP1⟩, hLWp, hLA0, hLA1, hLBv, hLBvv⟩,
     ⟨⟨hTW, hTPr, hTVis, hTNxt, hTWb, hTP0, hTP1⟩, hTWp, hTA0, hTA1, hTBv, hTBvv⟩,
     ⟨⟨hSkW, hSkPr, hSkVis, hSkNxt, hSkWb, hSkP0, hSkP1⟩, hSkWp, hSkA0, hSkA1, hSkBv, hSkBvv⟩⟩⟩,
    hWpW⟩, hWpPr⟩, hWpVis⟩, hWpP0⟩, hWpNxt⟩, hWpP1⟩, hWpWb⟩,
    hA0W⟩, hA0Pr⟩, hA0Vis⟩, hA0Wp⟩, hA0P0⟩,
    hA1W⟩, hA1Pr⟩, hA1Vis⟩, hA1Wp⟩, hA1P0⟩, hA1Nxt⟩, hA1P1⟩,
    ⟨hBvW, hBvPr, hBvVis, hBvNxt, hBvWb, hBvP0, hBvP1⟩⟩,
    ⟨hBvvW, hBvvPr, hBvvVis, hBvvNxt, hBvvWb, hBvvP0, hBvvP1⟩⟩
  have okW := indOk hns hWLt; have okPr := indOk hns hPrevLt; have okVis := indOk hns hVisLt
  have okL := indOk hns hLinkLt; have okT := indOk hns hTblLt; have okN := indOk hns hNxtLt
  have okWb := indOk hns hWbLt; have okP0 := indOk hns hP0Lt; have okP1 := indOk hns hP1Lt
  have okSk := indOk hns hSkipLt
  unfold execIndLink32U8Hi at hexec; dsimp only at hexec
  simp only [hsz, okW, okPr, okVis, okL, okT, okN, okWb, okP0, okP1, okSk, ↓reduceDIte] at hexec
  cases hcore : indLink32U8Core true (Frame.get hi sLink okL hhi) (Frame.get hi sTbl okT hhi)
      mask imm sent (some (Frame.get hi sSkip okSk hhi)) mem hsz 65536
      (Frame.get hi sW okW hhi) (Frame.get hi sPrev okPr hhi) (Frame.get hi sVis okVis hhi) with
  | none => rw [hcore] at hexec; cases hexec
  | some res =>
    rw [hcore] at hexec; dsimp only at hexec
    have hloop : ∀ (fuel : Nat) (pcC : USize) (hiC : ByteArray),
        hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
        getSlotD hiC sLink = getSlotD hi sLink → getSlotD hiC sTbl = getSlotD hi sTbl →
        getSlotD hiC sSkip = getSlotD hi sSkip →
        ∀ (r : IndLinkRes),
        indLink32U8Core true (getSlotD hi sLink) (getSlotD hi sTbl) mask imm sent
          (some (getSlotD hi sSkip)) mem hsz fuel
          (getSlotD hiC sW) (getSlotD hiC sPrev) (getSlotD hiC sVis) = some r →
        ∃ pcEnd hiEnd,
          pcEnd.toNat = fn.entry.toNat + (if r.isEnd then st + 1 else
            breakPc1.toNat - fn.entry.toNat) ∧
          LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
          getSlotD hiEnd sW = r.w ∧ getSlotD hiEnd sPrev = r.prev ∧ getSlotD hiEnd sVis = r.vis ∧
          (r.isEnd = false → getSlotD hiEnd sNxt = r.nxt ∧ getSlotD hiEnd sWb = r.wb ∧
            getSlotD hiEnd sP0 = r.p0 ∧ getSlotD hiEnd sP1 = r.p1) ∧
          (∀ s : Slot, s ≠ sW → s ≠ sPrev → s ≠ sVis →
            (r.isEnd = false → s ≠ sNxt ∧ s ≠ sWb ∧ s ≠ sP0 ∧ s ≠ sP1) →
            (liveIn.getD (if r.isEnd then st + 1 else breakPc1.toNat - fn.entry.toNat) #[]).getD
              s.toNat false = true → getSlotD hiEnd s = getSlotD hiC s) := by
      intro fuel; induction fuel with
      | zero => intro _ _ _ _ _ _ _ _ h; cases h
      | succ f ih =>
        intro pcC hiC hszC hpcC hLC hTC hSkC r hrun
        obtain ⟨hhiC, hnsC⟩ := indMeta hszC hhi hns
        unfold indLink32U8Core at hrun; simp only [Bool.true_and] at hrun
        obtain ⟨stHdr, hpcEnd1⟩ := ind_step_jneI hwf hcode hsHdr hpcC hst1 hsz hhiC
          (slotOk_of_lt hnsC hWLt)
        by_cases hsent : (getSlotD hiC sW == sent) = true
        · simp only [hsent, ↓reduceIte, Option.some.injEq] at hrun; subst hrun
          have hneF : (getSlotD hiC sW != sent) = false := by rw [bne, hsent]; rfl
          rw [hneF] at stHdr; simp only [Bool.false_eq_true, ↓reduceIte] at stHdr
          exact ⟨pcC + 1, hiC, hpcEnd1, stHdr, hszC, rfl, rfl, rfl,
            (fun h => by cases h), fun _ _ _ _ _ _ => rfl⟩
        · have hsentF : (getSlotD hiC sW == sent) = false := Bool.eq_false_iff.mpr hsent
          simp only [hsentF, Bool.false_eq_true, ↓reduceIte] at hrun
          have hneT : (getSlotD hiC sW != sent) = true := by rw [bne, hsentF]; rfl
          rw [hneT] at stHdr; simp only [↓reduceIte] at stHdr
          by_cases h0 : indAddr4Ok mem.size.toUInt64
              (getSlotD hi sLink + (((getSlotD hiC sW <<< 1) &&& 0xffffffff) <<< 2)) = true
          · simp only [h0, ↓reduceDIte] at hrun
            by_cases h1 : indAddr4Ok mem.size.toUInt64
                (getSlotD hi sLink +
                  (((((getSlotD hiC sW <<< 1) &&& 0xffffffff) + 1) &&& 0xffffffff) <<< 2)) = true
            · simp only [h1, ↓reduceDIte] at hrun
              have h0C : indAddr4Ok mem.size.toUInt64
                  (getSlotD hiC sLink + (((getSlotD hiC sW <<< 1) &&& 0xffffffff) <<< 2)) =
                    true := by
                rwa [hLC]
              have h1C : indAddr4Ok mem.size.toUInt64
                  (getSlotD hiC sLink +
                    (((((getSlotD hiC sW <<< 1) &&& 0xffffffff) + 1) &&& 0xffffffff) <<< 2)) =
                      true := by
                rwa [hLC]
              have hpcB0 : bodyPc.toUSize.toNat =
                  fn.entry.toNat + (bodyPc.toNat - fn.entry.toNat) := by
                    rw [UInt32.toNat_toUSize]; omega
              obtain ⟨hi10, hst09, hpc10, hsz10, h10W, h10Vis, h10Nxt, h10Wb, h10P0, h10P1, h10Bv,
                h10Pres⟩ := matchIndLinkPrefix_local hwf hcode hpref (by omega) hsz hhiC hnsC hpcB0
                  ⟨hWLt, hVisLt, hLinkLt, hNxtLt, hWbLt, hP0Lt, hP1Lt, hBvLt, hWpLt, hA0Lt, hA1Lt⟩
                  ⟨hWVis, hWNxt, hWWb, hWP0, hWP1, hBvW, hVisNxt, hVisWb, hVisP0, hVisP1,
                    hBvVis, hNxtWb, hNxtP0, hNxtP1, hBvNxt, hWbP0, hWbP1, hBvWb,
                    hP0P1, hBvP0, hBvP1,
                    hLW.symm, hLVis.symm, hLNxt.symm, hLWb.symm, hLP0.symm, hLP1.symm, hLBv.symm,
                    hLWp.symm, hLA0.symm, hLA1.symm, hWpW, hWpVis, hWpP0, hWpNxt, hWpP1, hWpWb,
                    hA0W, hA0Vis, hA0Wp, hA0P0, hA1W, hA1Vis, hA1Wp, hA1P0, hA1Nxt, hA1P1⟩
                  h0C h1C
              have hsz10' : hi10.size = hi.size := hsz10.trans hszC
              obtain ⟨hhi10, hns10⟩ := indMeta hsz10' hhi hns
              let wp0 := (getSlotD hiC sW <<< 1) &&& 0xffffffff
              let p0 := getSlotD hi sLink + (wp0 <<< 2)
              let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz h0) hsz
              let wp1 := (wp0 + 1) &&& 0xffffffff; let p1 := getSlotD hi sLink + (wp1 <<< 2)
              let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h1) hsz
              let vis1 := getSlotD hiC sVis + 1; let bv := wb &&& mask
              have h10P0' : getSlotD hi10 sP0 = p0 := by simpa [p0, wp0, hLC] using h10P0
              have h10P1' : getSlotD hi10 sP1 = p1 := by simpa [p1, wp1, wp0, hLC] using h10P1
              have h10Nxt' : getSlotD hi10 sNxt = nxt := by
                rw [h10Nxt]; exact ld4_off_congr (by simp [p0, wp0, hLC]) _ _
              have h10Wb' : getSlotD hi10 sWb = wb := by
                rw [h10Wb]; exact ld4_off_congr (by simp [p1, wp1, wp0, hLC]) _ _
              have h10Bv' : getSlotD hi10 tBv = bv := by
                rw [h10Bv]; dsimp only [bv]; congr 1
                exact ld4_off_congr (by simp [p1, wp1, wp0, hLC]) _ _
              have h10Pr : getSlotD hi10 sPrev = getSlotD hiC sPrev :=
                h10Pres sPrev hPrVis hPrNxt hPrWb hPrP0 hPrP1 hBvPr
                  hWpPr.symm hA0Pr.symm hA1Pr.symm
              have h10Sk : getSlotD hi10 sSkip = getSlotD hi sSkip :=
                (h10Pres sSkip hSkVis.symm hSkNxt.symm hSkWb.symm hSkP0.symm hSkP1.symm hSkBv.symm
                  hSkWp.symm hSkA0.symm hSkA1.symm).trans hSkC
              have h10T : getSlotD hi10 sTbl = getSlotD hi sTbl :=
                (h10Pres sTbl hTVis.symm hTNxt.symm hTWb.symm hTP0.symm hTP1.symm hTBv.symm
                  hTWp.symm hTA0.symm hTA1.symm).trans hTC
              have h10L : getSlotD hi10 sLink = getSlotD hi sLink :=
                (h10Pres sLink hLVis.symm hLNxt.symm hLWb.symm hLP0.symm hLP1.symm hLBv.symm
                  hLWp.symm hLA0.symm hLA1.symm).trans hLC
              have neTD2 : ∀ (s t : Slot), s ≠ sW → s ≠ sPrev → s ≠ sVis →
                  s ≠ sNxt → s ≠ sWb → s ≠ sP0 → s ≠ sP1 →
                  ((t = sW ∨ t = sPrev ∨ t = sVis ∨ t = sNxt ∨ t = sWb ∨ t = sP0 ∨ t = sP1) ∨
                    ((liveIn.getD (breakPc1.toNat - fn.entry.toNat) #[]).getD t.toNat false =
                      false ∧
                     (liveIn.getD (st + 1) #[]).getD t.toNat false = false)) →
                  ((liveIn.getD (breakPc1.toNat - fn.entry.toNat) #[]).getD s.toNat false = true ∨
                   (liveIn.getD (st + 1) #[]).getD s.toNat false = true) → s ≠ t :=
                fun s t hW hPr hVi hN hWb' hP0' hP1' ht hlv heq => by
                  subst t
                  rcases ht with (h|h|h|h|h|h|h) | ⟨hb, he⟩
                  · exact hW h
                  · exact hPr h
                  · exact hVi h
                  · exact hN h
                  · exact hWb' h
                  · exact hP0' h
                  · exact hP1' h
                  · rcases hlv with h | h
                    · rw [hb] at h; cases h
                    · rw [he] at h; cases h
              have h10PresLive : ∀ s : Slot, s ≠ sW → s ≠ sPrev → s ≠ sVis →
                  s ≠ sNxt → s ≠ sWb → s ≠ sP0 → s ≠ sP1 →
                  ((liveIn.getD (breakPc1.toNat - fn.entry.toNat) #[]).getD s.toNat false = true ∨
                   (liveIn.getD (st + 1) #[]).getD s.toNat false = true) →
                  getSlotD hi10 s = getSlotD hiC s :=
                fun s hW hPr hVi hN hWb' hP0' hP1' hlv =>
                  h10Pres s hVi hN hWb' hP0' hP1'
                    (neTD2 s tBv hW hPr hVi hN hWb' hP0' hP1' hBvD hlv)
                    (neTD2 s tWp hW hPr hVi hN hWb' hP0' hP1' hWpD hlv)
                    (neTD2 s tA0 hW hPr hVi hN hWb' hP0' hP1' hA0D hlv)
                    (neTD2 s tA1 hW hPr hVi hN hWb' hP0' hP1' hA1D hlv)
              have okBv10 := slotOk_of_lt hns10 hBvLt; have okSk10 := slotOk_of_lt hns10 hSkipLt
              have okA10 : Frame.SlotOk hi10 a10 := by
                rcases indCommArg?_spec hmSkip with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
              have okB10 : Frame.SlotOk hi10 b10 := by
                rcases indCommArg?_spec hmSkip with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
              obtain ⟨stb10, hpc11⟩ := ind_step_jeq hwf hcode hb10 hpc10 (by omega) hsz hhi10
                okA10 okB10
              have hjeqSk : (getSlotD hi10 a10 == getSlotD hi10 b10) =
                (bv == getSlotD hi sSkip) := by
                rcases indCommArg?_spec hmSkip with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
                · rw [h10Bv', h10Sk]
                · rw [h10Bv', h10Sk, u64_beq_comm]
              rw [hjeqSk] at stb10
              have hrun' : (if (bv == getSlotD hi sSkip) = true then
                  some ⟨false, getSlotD hiC sW, getSlotD hiC sPrev, vis1, nxt, wb, p0, p1, bv, 0, 0⟩
                else if h2 : indAddr1Ok mem.size.toUInt64 (getSlotD hi sTbl + bv) = true then
                  let bvv := ld1 mem (getSlotD hi sTbl + bv).toUSize (indAddr1Ok_lt hsz h2)
                  if (bvv != imm) = true then
                    some ⟨false, getSlotD hiC sW, getSlotD hiC sPrev, vis1, nxt, wb, p0, p1, bv,
                      getSlotD hi sTbl + bv, bvv⟩
                  else indLink32U8Core true (getSlotD hi sLink) (getSlotD hi sTbl) mask imm sent
                    (some (getSlotD hi sSkip)) mem hsz f nxt (getSlotD hiC sW) vis1
                else none) = some r := hrun
              by_cases hsk : (bv == getSlotD hi sSkip) = true
              · simp only [hsk, ↓reduceIte, Option.some.injEq] at stb10 hrun'; subst hrun'
                refine ⟨breakPc1.toUSize, hi10,
                  by rw [UInt32.toNat_toUSize]; simp only [Bool.false_eq_true, ↓reduceIte]; omega,
                  (stHdr.trans hst09).trans stb10, hsz10', h10W, h10Pr, h10Vis,
                  fun _ => ⟨h10Nxt', h10Wb', h10P0', h10P1'⟩,
                  fun s hW hPr hVi hRest hlv => by
                    obtain ⟨hN, hWb', hP0', hP1'⟩ := hRest rfl
                    exact h10PresLive s hW hPr hVi hN hWb' hP0' hP1' (Or.inl hlv)⟩
              · have hskF : (bv == getSlotD hi sSkip) = false := Bool.eq_false_iff.mpr hsk
                simp only [hskF, Bool.false_eq_true, ↓reduceIte] at stb10 hrun'
                by_cases h2 : indAddr1Ok mem.size.toUInt64 (getSlotD hi sTbl + bv) = true
                · simp only [h2, ↓reduceDIte] at hrun'
                  have okBvv10 := slotOk_of_lt hns10 hBvvLt
                  have hfit2 : (getSlotD hi10 sTbl +
                    getSlotD hi10 tBv).toUSize.toNat < mem.size := by
                    rw [h10T, h10Bv']; exact indAddr1Ok_lt hsz h2
                  obtain ⟨stb11, hpc12⟩ := ind_step_ld1x hwf hcode hb11 hpc11 (by omega) hsz hhi10
                    okBvv10 (slotOk_of_lt hns10 hTblLt) okBv10 hfit2
                  let bvv := ld1 mem (getSlotD hi sTbl + bv).toUSize (indAddr1Ok_lt hsz h2)
                  rw [ld1_off_congr (by rw [h10T, h10Bv']) hfit2 (indAddr1Ok_lt hsz h2)] at stb11
                  let hi11 := Frame.set hi10 tBvv bvv okBvv10 hhi10
                  have hsz11 : hi11.size = hi.size := (Frame.set_size ..).trans hsz10'
                  obtain ⟨hhi11, hns11⟩ := indMeta hsz11 hhi hns
                  obtain ⟨stb12, hpc13⟩ := ind_step_jneI hwf hcode hb12 hpc12 (by omega) hsz hhi11
                    (slotOk_of_lt hns11 hBvvLt)
                  rw [getSlotD_set_same okBvv10 hhi10] at stb12
                  have h11W : getSlotD hi11 sW = getSlotD hiC sW := by
                    rw [getSlotD_set_ne okBvv10 hhi10 hBvvW, h10W]
                  have h11Pr : getSlotD hi11 sPrev = getSlotD hiC sPrev := by
                    rw [getSlotD_set_ne okBvv10 hhi10 hBvvPr, h10Pr]
                  have h11Vis : getSlotD hi11 sVis = vis1 := by
                    rw [getSlotD_set_ne okBvv10 hhi10 hBvvVis, h10Vis]
                  have h11Nxt : getSlotD hi11 sNxt = nxt := by
                    rw [getSlotD_set_ne okBvv10 hhi10 hBvvNxt, h10Nxt']
                  have h11Wb : getSlotD hi11 sWb = wb := by
                    rw [getSlotD_set_ne okBvv10 hhi10 hBvvWb, h10Wb']
                  have h11P0 : getSlotD hi11 sP0 = p0 := by
                    rw [getSlotD_set_ne okBvv10 hhi10 hBvvP0, h10P0']
                  have h11P1 : getSlotD hi11 sP1 = p1 := by
                    rw [getSlotD_set_ne okBvv10 hhi10 hBvvP1, h10P1']
                  have h11PresLive : ∀ s : Slot, s ≠ sW → s ≠ sPrev → s ≠ sVis →
                      s ≠ sNxt → s ≠ sWb → s ≠ sP0 → s ≠ sP1 →
                      ((liveIn.getD (breakPc1.toNat - fn.entry.toNat) #[]).getD s.toNat false =
                        true ∨
                       (liveIn.getD (st + 1) #[]).getD s.toNat false = true) →
                      getSlotD hi11 s = getSlotD hiC s :=
                        fun s hW hPr hVi hN hWb' hP0' hP1' hlv => by
                    rw [getSlotD_set_ne okBvv10 hhi10
                      (neTD2 s tBvv hW hPr hVi hN hWb' hP0' hP1' hBvvD hlv)]
                    exact h10PresLive s hW hPr hVi hN hWb' hP0' hP1' hlv
                  have hrun2 : (if (bvv != imm) = true then
                      some ⟨false, getSlotD hiC sW, getSlotD hiC sPrev, vis1, nxt, wb, p0, p1, bv,
                        getSlotD hi sTbl + bv, bvv⟩
                    else indLink32U8Core true (getSlotD hi sLink) (getSlotD hi sTbl) mask imm sent
                      (some (getSlotD hi sSkip)) mem hsz f nxt (getSlotD hiC sW) vis1) =
                        some r := hrun'
                  by_cases hneI : (bvv != imm) = true
                  · simp only [hneI, ↓reduceIte, Option.some.injEq] at stb12 hrun2; subst hrun2
                    refine ⟨breakPc1.toUSize, hi11,
                      by rw [UInt32.toNat_toUSize]; simp only [Bool.false_eq_true,
                        ↓reduceIte]; omega,
                      (((stHdr.trans hst09).trans stb10).trans stb11).trans stb12, hsz11,
                      h11W, h11Pr, h11Vis, fun _ => ⟨h11Nxt, h11Wb, h11P0, h11P1⟩,
                      fun s hW hPr hVi hRest hlv => by
                        obtain ⟨hN, hWb', hP0', hP1'⟩ := hRest rfl
                        exact h11PresLive s hW hPr hVi hN hWb' hP0' hP1' (Or.inl hlv)⟩
                  · have hneIF : (bvv != imm) = false := Bool.eq_false_iff.mpr hneI
                    simp only [hneIF, Bool.false_eq_true, ↓reduceIte] at stb12 hrun2
                    have okPr11 := slotOk_of_lt hns11 hPrevLt
                    obtain ⟨stb13, hpc14⟩ := ind_step_mov hwf hcode hb13 hpc13 (by omega) hsz hhi11
                      okPr11 (slotOk_of_lt hns11 hWLt)
                    rw [h11W] at stb13
                    let hi12 := Frame.set hi11 sPrev (getSlotD hiC sW) okPr11 hhi11
                    have hsz12 : hi12.size = hi.size := (Frame.set_size ..).trans hsz11
                    obtain ⟨hhi12, hns12⟩ := indMeta hsz12 hhi hns
                    have okW12 := slotOk_of_lt hns12 hWLt
                    obtain ⟨stb14, hpc15⟩ := ind_step_mov hwf hcode hb14 hpc14 (by omega) hsz hhi12
                      okW12 (slotOk_of_lt hns12 hNxtLt)
                    have h12Nxt : getSlotD hi12 sNxt = nxt := by
                      rw [getSlotD_set_ne okPr11 hhi11 hPrNxt.symm, h11Nxt]
                    rw [h12Nxt] at stb14
                    let hi13 := Frame.set hi12 sW nxt okW12 hhi12
                    have hsz13 : hi13.size = hi.size := (Frame.set_size ..).trans hsz12
                    have hhi13 : hi13.size < USize.size := by rw [hsz13]; exact hhi
                    have stb15 := ind_step_jmp hcode hb15 hpc15 hsz hhi13
                    have h13W : getSlotD hi13 sW = nxt := getSlotD_set_same okW12 hhi12
                    have h13Pr : getSlotD hi13 sPrev = getSlotD hiC sW := by
                      rw [getSlotD_set_ne okW12 hhi12 hWPr.symm, getSlotD_set_same okPr11 hhi11]
                    have h13Vis : getSlotD hi13 sVis = vis1 := by
                      rw [getSlotD_set_ne okW12 hhi12 hWVis.symm,
                        getSlotD_set_ne okPr11 hhi11 hPrVis.symm, h11Vis]
                    have h13L : getSlotD hi13 sLink = getSlotD hi sLink := by
                      rw [getSlotD_set_ne okW12 hhi12 hLW.symm,
                        getSlotD_set_ne okPr11 hhi11 hLPr.symm,
                        getSlotD_set_ne okBvv10 hhi10 hLBvv.symm, h10L]
                    have h13T : getSlotD hi13 sTbl = getSlotD hi sTbl := by
                      rw [getSlotD_set_ne okW12 hhi12 hTW.symm,
                        getSlotD_set_ne okPr11 hhi11 hTPr.symm,
                        getSlotD_set_ne okBvv10 hhi10 hTBvv.symm, h10T]
                    have h13Sk : getSlotD hi13 sSkip = getSlotD hi sSkip := by
                      rw [getSlotD_set_ne okW12 hhi12 hSkW.symm,
                        getSlotD_set_ne okPr11 hhi11 hSkPr.symm,
                        getSlotD_set_ne okBvv10 hhi10 hSkBvv.symm, h10Sk]
                    obtain ⟨pcE, hiE, hpcE, hstRest, hszE, hWE, hPrE, hViE, hBrkE, hRestP⟩ :=
                      ih backPc.toUSize hi13 hsz13 (by rw [UInt32.toNat_toUSize, hBkEq])
                        h13L h13T h13Sk r (by rw [h13W, h13Pr, h13Vis]; exact hrun2)
                    refine ⟨pcE, hiE, hpcE,
                      ((((((stHdr.trans hst09).trans stb10).trans stb11).trans stb12).trans
                        stb13).trans stb14).trans stb15 |>.trans hstRest,
                      hszE, hWE, hPrE, hViE, hBrkE, fun s hW hPr hVi hRest hlv => ?_⟩
                    rw [hRestP s hW hPr hVi hRest hlv, getSlotD_set_ne okW12 hhi12 hW,
                      getSlotD_set_ne okPr11 hhi11 hPr]
                    cases hrE : r.isEnd with
                    | false =>
                      obtain ⟨hN, hWb', hP0', hP1'⟩ := hRest hrE
                      simp only [hrE, Bool.false_eq_true, ↓reduceIte] at hlv
                      exact h11PresLive s hW hPr hVi hN hWb' hP0' hP1' (Or.inl hlv)
                    | true =>
                      simp only [hrE, ↓reduceIte] at hlv
                      exact h11PresLive s hW hPr hVi
                        (fun h => by subst h; rw [hNxtED] at hlv; cases hlv)
                        (fun h => by subst h; rw [hWbED] at hlv; cases hlv)
                        (fun h => by subst h; rw [hP0ED] at hlv; cases hlv)
                        (fun h => by subst h; rw [hP1ED] at hlv; cases hlv) (Or.inr hlv)
                · simp [h2] at hrun'
            · simp [h1] at hrun
          · simp [h0] at hrun
    have hcore' : indLink32U8Core true (getSlotD hi sLink) (getSlotD hi sTbl) mask imm sent
        (some (getSlotD hi sSkip)) mem hsz 65536 (getSlotD hi sW) (getSlotD hi sPrev)
        (getSlotD hi sVis) = some res := by
      simpa [getSlotD_eq okL hhi, getSlotD_eq okT hhi, getSlotD_eq okSk hhi,
        getSlotD_eq okW hhi, getSlotD_eq okPr hhi, getSlotD_eq okVis hhi] using hcore
    obtain ⟨pcE, hiE, hpcE, hstE, hszE, hWE, hPrE, hViE, hBrkE, hPE⟩ :=
      hloop 65536 pc hi rfl hpc rfl rfl rfl res hcore'
    let r1 := indSetSz hi.size hhi hi rfl sW res.w okW
    let r2 := indSetSz hi.size hhi r1.1 r1.2 sPrev res.prev okPr
    let r3 := indSetSz hi.size hhi r2.1 r2.2 sVis res.vis okVis
    cases hrE : res.isEnd with
    | true =>
      simp only [hrE, Bool.true_and, ↓reduceIte, KernelLinOut.ok.injEq] at hexec
      obtain ⟨rfl, hhi'Eq, rfl⟩ := hexec; rw [← hhi'Eq]
      simp only [hrE, ↓reduceIte] at hpcE hPE
      refine ⟨rfl, pcE, hiE, hpcE, hstE,
        ind_frameLiveAgree_of_getSlotD hELvSz (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
          (by rw [r3.2]; exact hns) (by rw [r3.2]; exact hhi) fun s _ hlv => ?_⟩
      dsimp only [r3, r2, r1, indSetSz]; repeat rw [getSlotD_set]
      by_cases h3 : s = sVis; · subst h3; simp [hViE]
      by_cases h2 : s = sPrev; · subst h2; simp [h3, hPrE]
      by_cases h1 : s = sW; · subst h1; simp [h3, h2, hWE]
      simp only [h3, h2, h1, ↓reduceIte]; exact hPE s h1 h2 h3 (fun h => by cases h) hlv
    | false =>
      have hOptOk : (indSlotOptOk hi.size (none : Option Slot) &&
          indSlotOptOk hi.size (none : Option Slot) &&
          indSlotOptOk hi.size (none : Option Slot)) = true := rfl
      simp only [hrE, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hOptOk, ↓reduceDIte,
        KernelLinOut.ok.injEq] at hexec
      obtain ⟨rfl, hhi'Eq, rfl⟩ := hexec; rw [← hhi'Eq]
      simp only [hrE, Bool.false_eq_true, ↓reduceIte] at hpcE hPE
      obtain ⟨hNE, hWbE, hP0E, hP1E⟩ := hBrkE hrE
      let r4 := indSetSz hi.size hhi r3.1 r3.2 sNxt res.nxt okN
      let r5 := indSetSz hi.size hhi r4.1 r4.2 sWb res.wb okWb
      let r6 := indSetSz hi.size hhi r5.1 r5.2 sP0 res.p0 okP0
      let r7 := indSetSz hi.size hhi r6.1 r6.2 sP1 res.p1 okP1
      refine ⟨rfl, pcE, hiE, hpcE, hstE,
        ind_frameLiveAgree_of_getSlotD hBLvSz (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
          (by rw [r7.2]; exact hns) (by rw [r7.2]; exact hhi) fun s _ hlv => ?_⟩
      dsimp only [r7, r6, r5, r4, r3, r2, r1, indSetSz]; repeat rw [getSlotD_set]
      by_cases h7 : s = sP1; · subst h7; simp [hP1E]
      by_cases h6 : s = sP0; · subst h6; simp [h7, hP0E]
      by_cases h5 : s = sWb; · subst h5; simp [h7, h6, hWbE]
      by_cases h4 : s = sNxt; · subst h4; simp [h7, h6, h5, hNE]
      by_cases h3 : s = sVis; · subst h3; simp [h7, h6, h5, h4, hViE]
      by_cases h2 : s = sPrev; · subst h2; simp [h7, h6, h5, h4, h3, hPrE]
      by_cases h1 : s = sW; · subst h1; simp [h7, h6, h5, h4, h3, h2, hWE]
      simp only [h7, h6, h5, h4, h3, h2, h1, ↓reduceIte]
      exact hPE s h1 h2 h3 (fun _ => ⟨h4, h5, h6, h7⟩) hlv

private theorem checkIndLink32U8At_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndLink32U8Desc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndLink32U8At fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndLink32U8Hi d hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧ ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  unfold checkIndLink32U8At at hchk; dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size) = true
  · simp [hpre] at hchk
  · have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
        liveIn.size != slice.size) = false := Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hchk
    cases hd1 : checkIndLink32U8D1At fn slice liveIn st with
    | some d1 =>
      rw [hd1] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
      exact checkIndLink32U8D1_local hwf hcode hd1 hsz hhi hns hpc hexec
    | none =>
      rw [hd1] at hchk
      exact checkIndLink32U8D2_local hwf hcode hchk hsz hhi hns hpc hexec

/-! ## 7. Unified `checkIndirectScanAt_sound` & `indirectScan_concrete_equiv` -/

private theorem checkIndirectScanAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : IndirectScanDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndirectScanAt fn slice liveIn st = some desc)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execIndirectScanHi desc hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  unfold checkIndirectScanAt at hchk
  cases h0 : checkIndU32U8At fn slice liveIn st with
  | some d =>
    simp only [h0, Option.some.injEq] at hchk; subst hchk
    obtain ⟨rfl, r⟩ := checkIndU32U8At_local hwf hfn hslice h0 hsz hhi hns hpc hexec; exact r
  | none =>
    simp only [h0] at hchk
    cases h1 : checkIndI32AbsScanAt fn slice liveIn st with
    | some d =>
      simp only [h1, Option.some.injEq] at hchk; subst hchk
      obtain ⟨rfl, r⟩ := checkIndI32AbsScanAt_local hwf hfn hslice h1 hsz hhi hns hpc hexec; exact r
    | none =>
      simp only [h1] at hchk
      cases h2 : checkIndI32AbsClearAt fn slice liveIn st with
      | some d =>
        simp only [h2, Option.some.injEq] at hchk; subst hchk
        exact checkIndI32AbsClearAt_local hwf hfn hslice h2 hsz hhi hns hpc hexec
      | none =>
        simp only [h2] at hchk
        cases h3 : checkIndU32U32CountAt fn slice liveIn st with
        | some d =>
          simp only [h3, Option.some.injEq] at hchk; subst hchk
          obtain ⟨rfl, r⟩ := checkIndU32U32CountAt_local hwf hfn hslice h3 hsz hhi hns hpc hexec
          exact r
        | none =>
          simp only [h3] at hchk
          cases h4 : checkIndLink32U8At fn slice liveIn st with
          | some d =>
            simp only [h4, Option.some.injEq] at hchk; subst hchk
            obtain ⟨rfl, r⟩ := checkIndLink32U8At_local hwf hfn hslice h4 hsz hhi hns hpc hexec
            exact r
          | none => simp [h4] at hchk

/-- Unified soundness of `checkIndirectScanAt` + `execIndirectScanHi` (`<= std3`). -/
public theorem checkIndirectScanAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : IndirectScanDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {bank : CallBank} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndirectScanAt fn slice liveIn st = some desc)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hbank : CallBankOk bank)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execIndirectScanHi desc hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem' bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  obtain ⟨pcE, hiE, hpcE, hloc, hag⟩ :=
    checkIndirectScanAt_local hwf hfn hslice hchk hsz hhi hns hpc hexec
  exact ⟨pcE, hiE, hpcE, hloc.toPackedStepRel hbank, hag⟩

/-- Concrete `VMSafeSteps` equivalence for `IndirectScanKernel` (`<= std3`). -/
public theorem indirectScan_concrete_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : IndirectScanDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {stk : List VM.SavedFrame} {rc : UInt16}
    {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndirectScanAt fn slice liveIn st = some desc)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execIndirectScanHi desc hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      VMSafeSteps P ⟨pc, hi, mem, stk, rc⟩ ⟨pcEnd, hiEnd, mem', stk, rc⟩ ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  obtain ⟨pcE, hiE, hpcE, hloc, hag⟩ :=
    checkIndirectScanAt_local hwf hfn hslice hchk hsz hhi hns hpc hexec
  exact ⟨pcE, hiE, hpcE, hloc.toVMSafeSteps stk rc, hag⟩

private theorem dite_ok_elim {P : Prop} [Decidable P] {exTy : Type} {nextOff : exTy}
    {hi mem hi' mem' : ByteArray} {t : P → KernelLinOut exTy}
    (h : (if hp : P then t hp else KernelLinOut.fallback hi mem) = .ok nextOff hi' mem') :
    ∃ hp : P, t hp = .ok nextOff hi' mem' := by
  by_cases hp : P
  · exact ⟨hp, by rwa [dite_eq_left_of_eq_true (eq_true hp)] at h⟩
  · rw [dite_eq_right_of_eq_false (eq_false hp)] at h; cases h

private theorem execIndLink32U8Hi_exit_mem {d : IndLink32U8Desc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} {nextOff : Nat}
    (hexec : execIndLink32U8Hi d hi mem hhi = .ok nextOff hi' mem') :
    nextOff ∈ (IndirectScanDesc.link32U8 d).exitOffs := by
  unfold execIndLink32U8Hi at hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  dsimp only at hexec
  split at hexec; · cases hexec
  split at hexec; · cases hexec
  rename_i _ r _
  by_cases ht : (r.isEnd && d.isTopTested) = true
  · simp only [ht, ↓reduceIte, KernelLinOut.ok.injEq] at hexec
    simp [IndirectScanDesc.exitOffs, ← hexec.1]
  · have htF : (r.isEnd && d.isTopTested) = false := Bool.eq_false_iff.mpr ht
    simp only [htF, Bool.false_eq_true, ↓reduceIte] at hexec
    obtain ⟨_, hexec⟩ := dite_ok_elim hexec
    simp only [KernelLinOut.ok.injEq] at hexec
    cases hr : r.isEnd with
    | true => rw [hr] at hexec; simp [IndirectScanDesc.exitOffs, ← hexec.1]
    | false => rw [hr] at hexec; simp [IndirectScanDesc.exitOffs, ← hexec.1]

/-- Every exit offset returned by `execIndirectScanHi` belongs to `desc.exitOffs`. -/
public theorem execIndirectScanHi_exit_mem {desc : IndirectScanDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} {nextOff : Nat}
    (hexec : execIndirectScanHi desc hi mem hhi = .ok nextOff hi' mem') :
    nextOff ∈ desc.exitOffs := by
  cases desc with
  | u32U8 d =>
    unfold execIndirectScanHi execIndU32U8Hi at hexec; dsimp only at hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; · cases hexec
    split at hexec; · cases hexec
    rename_i _ found _ _ _ _
    cases hsV : d.sVal? with
    | none =>
      simp only [hsV, KernelLinOut.ok.injEq] at hexec
      cases found <;> simp [IndirectScanDesc.exitOffs, ← hexec.1]
    | some sV =>
      simp only [hsV] at hexec; split at hexec; rotate_left; cases hexec
      simp only [KernelLinOut.ok.injEq] at hexec
      cases found <;> simp [IndirectScanDesc.exitOffs, ← hexec.1]
  | i32AbsScan d =>
    unfold execIndirectScanHi execIndI32AbsScanHi at hexec; dsimp only at hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; rotate_left; cases hexec
    cases hsU : d.sUnit? with
    | none =>
      rw [hsU] at hexec; dsimp only at hexec
      split at hexec; · cases hexec
      rename_i _ ex _ _ _ _ _ _ hc
      cases ex with
      | nonNeg =>
        simp only [KernelLinOut.ok.injEq] at hexec
        simp [IndirectScanDesc.exitOffs, hsU, ← hexec.1]
      | zero =>
        simp only [KernelLinOut.ok.injEq] at hexec
        simp [IndirectScanDesc.exitOffs, hsU, ← hexec.1]
      | fail => exact (indI32AbsScanCore_none_ne_fail _ _ _ hc).elim
    | some sU =>
      rw [hsU] at hexec; dsimp only at hexec
      split at hexec; · cases hexec
      split at hexec; · cases hexec
      rename_i _ ex _ _ _ _ _ _ _
      cases ex with
      | nonNeg =>
        simp only [KernelLinOut.ok.injEq] at hexec
        simp [IndirectScanDesc.exitOffs, hsU, ← hexec.1]
      | zero =>
        simp only [KernelLinOut.ok.injEq] at hexec
        simp [IndirectScanDesc.exitOffs, hsU, ← hexec.1]
      | fail =>
        simp only [KernelLinOut.ok.injEq] at hexec
        simp [IndirectScanDesc.exitOffs, hsU, ← hexec.1]
  | i32AbsClear d =>
    unfold execIndirectScanHi execIndI32AbsClearHi at hexec; dsimp only at hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; rotate_left; cases hexec
    split at hexec; rotate_left; cases hexec
    simp only [KernelLinOut.ok.injEq] at hexec
    simp [IndirectScanDesc.exitOffs, ← hexec.1]
  | u32U32Count d =>
    have indDiteOk : ∀ {P : Prop} [Decidable P] {t : P → KernelLinOut Nat},
        (if hp : P then t hp else KernelLinOut.fallback hi mem) = .ok nextOff hi' mem' →
        ∃ hp : P, t hp = .ok nextOff hi' mem' := by
      intro P _ t h; by_cases hp : P
      · simp only [hp, ↓reduceDIte] at h; exact ⟨hp, h⟩
      · simp only [hp, ↓reduceDIte] at h; cases h
    unfold execIndirectScanHi execIndU32U32CountHi at hexec
    obtain ⟨_, hexec⟩ := indDiteOk hexec
    dsimp only at hexec
    obtain ⟨_, hexec⟩ := indDiteOk hexec; obtain ⟨_, hexec⟩ := indDiteOk hexec
    obtain ⟨_, hexec⟩ := indDiteOk hexec; obtain ⟨_, hexec⟩ := indDiteOk hexec
    obtain ⟨_, hexec⟩ := indDiteOk hexec; obtain ⟨_, hexec⟩ := indDiteOk hexec
    obtain ⟨_, hexec⟩ := indDiteOk hexec; obtain ⟨_, hexec⟩ := indDiteOk hexec
    split at hexec; · cases hexec
    rename_i _ hit _ _ _
    simp only [KernelLinOut.ok.injEq] at hexec
    cases hit <;> simp [IndirectScanDesc.exitOffs, ← hexec.1]
  | link32U8 d => exact execIndLink32U8Hi_exit_mem hexec

end LeanQbe.T.FastInterp
