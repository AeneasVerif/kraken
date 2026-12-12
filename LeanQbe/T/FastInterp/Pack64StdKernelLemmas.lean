/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64VMStep
import LeanQbe.T.FastInterp.Pack64KernelBridge
import LeanQbe.T.FastInterp.MemKernelLemmas
import LeanQbe.T.FastInterp.LimbAddKernelLemmas
import LeanQbe.T.FastInterp.ScanKernelLemmas
import LeanQbe.T.FastInterp.Leb128KernelLemmas
import LeanQbe.T.FastInterp.MemBitKernelLemmas
import LeanQbe.T.FastInterp.IndirectScanKernelLemmas
import LeanQbe.T.FastInterp.SortShiftKernelLemmas
import LeanQbe.T.FastInterp.AddMulKernelLemmas
import LeanQbe.T.FastInterp.MemSoaKernelLemmas

/-!
# Soundness of Unified Stdlib Kernel Dispatch (`LeanQbe.T.FastInterp.Pack64StdKernelLemmas`)

Proves `stepPackLimbStd_sound : PackStepSpec P pcByte hi mem bank (stepPackLimbStd ...)` (`<= std3`,
`0` sorry, `0` unsafe) for opcode `130` covering all 9 verified pure-Lean stdlib kernels
(`subop = 0..8`):
* `MemKernel` (`subop = 0`), `ScanKernel` v2 (`subop = 2`: `u8WsRot`, `u32OrEq`, `u32ShlEq`),
  `Leb128Kernel` (`subop = 3`), `MemBitKernel` (`subop = 4`), `IndirectScanKernel` (`subop = 6`),
  and `SortShiftKernel` (`subop = 7`) via `packStepSpec_of_packedStepRel_liveAgree`.
* `LimbAddKernel` (`subop = 1`) and `ScanKernel` v1 (`subop = 2`: `u64AndNz`, `u8Ws`, `u8Dec`) via
  `Pack64LimbLemmas.packStepSpec_of_avm_liveRel`.
* `NatGcdKernel` (`subop = 5`) and `Pack64Float64` (`subop = 8`) safely delegate to `stepPackCold`
  in bit-exact `runPackedSafe` (with their refinement theorems proved separately in
  `Pack64NatGcdLemmas` and `Pack64Float64Lemmas`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T
open LeanQbe.T.Native

/-! ## 1. Unified `PackedStepRel` + `FrameLiveAgree` Combinator -/

private theorem frameLiveAgree_trans {ns : UInt16} {row : Array Bool}
    {hiA hiB hiC : ByteArray}
    (h1 : FrameLiveAgree ns row hiA hiB) (h2 : FrameLiveAgree ns row hiB hiC) :
    FrameLiveAgree ns row hiA hiC :=
  ⟨h1.1, h1.2.1, h1.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, fun s hs hlv hA hC hszA hszC => by
    have hB : Frame.SlotOk hiB s := by unfold Frame.SlotOk; have := h2.2.1; omega
    exact (h2.2.2.2.2.2 s hs hlv hB hC h2.hiA_lt hszC).trans
      (h1.2.2.2.2.2 s hs hlv hA hB hszA h1.hiB_lt)⟩

private theorem fnLiveTable_eq_bits {P : Prog} {fnIdx : Nat} (hfn : fnIdx < P.fns.size) :
    fnLiveTable P fnIdx =
      (computeLiveHintsBits P.fns (P.fns[fnIdx]'hfn) (extractSlice P.code (P.fns[fnIdx]'hfn))).map
        (bitsToRow (P.fns[fnIdx]'hfn).numSlots.toNat) := by
  unfold fnLiveTable; rw [Array.getElem?_eq_getElem hfn]

private theorem packStepSpec_of_packedStepRel_liveAgree {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {pcByte pcEnd : USize}
    {hi hiEnd hi' mem mem' : ByteArray} {bank : CallBank}
    {fnIdx exitOff : Nat} (hfn : fnIdx < P.fns.size)
    (_hexitLtFn : exitOff < P.fns[fnIdx].codeLen.toNat)
    (hexitLtCode : P.fns[fnIdx].entry.toNat + exitOff < P.code.size)
    (huniqExit : checkFnEntryUnique P fnIdx (P.fns[fnIdx].entry.toNat + exitOff) = true)
    (hpcEnd : pcEnd.toNat = P.fns[fnIdx].entry.toNat + exitOff)
    (hrel : PackedStepRel P ⟨pcByte >>> 3, hi, mem, bank⟩ (.next pcEnd hiEnd mem' bank))
    (hag : FrameLiveAgree P.fns[fnIdx].numSlots (fnLiveRow P fnIdx exitOff) hiEnd hi') :
    PackStepSpec P pcByte hi mem bank
      (.next ((UInt32.ofNat (P.fns[fnIdx].entry.toNat + exitOff)).toUSize <<< 3)
        hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  intro pc n s hpcEq hn hsr
  have hpcSame : pc = pcByte >>> 3 := by
    rw [hpcEq, pack_pcByte_shr3 hm (packHaltsAt_bankHalts ⟨s, hn, hsr⟩).bankSafe.hpc]
  subst hpcSame
  have hspec := packedStepRel_to_packStepSpec hrel n s hn hsr
  dsimp only [bankOutToByte] at hspec
  obtain ⟨pc', m, s', hm', hpcByte', hlt, hsr', hmemSz', hslowEq⟩ := hspec
  have hpcEndLt : pcEnd.toNat < P.code.size := hpcEnd ▸ hexitLtCode
  have hpc'Lt : pc'.toNat < P.code.size := (packHaltsAt_bankHalts ⟨s', hm', hsr'⟩).bankSafe.hpc
  have hpc'Eq : pc' = pcEnd := by
    have h1 : pc' * 8 = pcEnd * 8 := hpcByte'.symm.trans (pack_pc_shl3_u pcEnd)
    have h2 := congrArg (fun x : USize => x >>> 3) h1
    rw [pack_pcByte_shr3 hm hpc'Lt, pack_pcByte_shr3 hm hpcEndLt] at h2
    exact h2
  subst pc'
  obtain ⟨hspRel', hg, hlive⟩ := hsr'
  rcases hlive with ⟨hpcS', hmemS', hrcS', hbankOk', hstk', idx, hidx, hge', hlt', hfnRc', hagS'⟩
  dsimp only at hpcS' hmemS' hrcS' hbankOk' hstk' hagS'
  have hidxEq : idx = fnIdx :=
    checkFnEntryUnique_eq huniqExit hidx
      (by rw [← hpcEnd, hpcS']; exact hge')
      (by rw [← hpcEnd, hpcS']; exact hlt')
  subst idx
  have hoffEx : s'.pc.toNat - P.fns[fnIdx].entry.toNat = exitOff := by
    rw [← hpcS', hpcEnd]; omega
  rw [hoffEx] at hagS'
  have hagComp := frameLiveAgree_trans hagS' hag
  have hpcExitEq : (UInt32.ofNat (P.fns[fnIdx].entry.toNat + exitOff)).toUSize = pcEnd := by
    have hcodeLt := hg.code_lt
    apply USize.toNat.inj
    rw [hpcEnd, UInt32.toNat_toUSize, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [hpcExitEq]
  exact ⟨pcEnd, m, s', hm', pack_pc_shl3_u pcEnd, hlt,
    ⟨hspRel', hg, hpcS', hmemS', hrcS', hbankOk', hstk', fnIdx, hfn, hge', hlt', hfnRc',
      by dsimp only; rw [hoffEx]; exact hagComp⟩,
    hmemSz', hslowEq⟩

private theorem prog_fn_bound {P : Prog} {fnIdx : Nat} (hwf : P.wf = true)
    (hfn : fnIdx < P.fns.size) :
    (P.fns[fnIdx]'hfn).entry.toNat + (P.fns[fnIdx]'hfn).codeLen.toNat ≤ P.code.size := by
  unfold Prog.wf at hwf
  simp only [Bool.and_eq_true, Array.all_eq_true] at hwf
  have h := hwf.2 fnIdx hfn
  simp only [decide_eq_true_eq] at h
  exact h.1.1.2

private theorem bankCfg_numSlots_le {P : Prog} {pp : PackedProg} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} (hm : checkMeta P pp = true)
    (hp : PackHaltsByte P pcByte hi mem bank)
    {fnIdx : Nat} (hfn : fnIdx < P.fns.size)
    (huniq : checkFnEntryUnique P fnIdx (pcByte >>> 3).toNat = true) :
    (P.fns[fnIdx]'hfn).numSlots.toNat * 8 ≤ hi.size := by
  obtain ⟨pc, n, hpcEq, s, hn, hsr⟩ := hp
  have hpcSame : pc = pcByte >>> 3 := by
    rw [hpcEq, pack_pcByte_shr3 hm (packHaltsAt_bankHalts ⟨s, hn, hsr⟩).bankSafe.hpc]
  subst hpcSame
  rcases hsr.2.2 with ⟨hpcS, _, _, _, _, idx, hidx, hgeI, hltI, _, hag⟩
  dsimp only at hpcS hag
  have hidxEq : idx = fnIdx :=
    checkFnEntryUnique_eq huniq hidx (by rw [hpcS]; exact hgeI) (by rw [hpcS]; exact hltI)
  subst idx
  exact hag.2.2.2.1

/-! ## 2. `LimbAddKernel` (`subop = 1`) Bridge & Soundness -/

private theorem limbAddAddr8Ok_nat {sz : Nat} {addr : UInt64} (hsz : sz < USize.size)
    (hok : limbAddAddr8OkU64 sz.toUInt64 addr = true) : addr.toNat + 8 ≤ sz := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszNat : sz.toUInt64.toNat = sz := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  unfold limbAddAddr8OkU64 at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have h1 : addr.toNat ≤ sz := by rw [← hszNat]; exact hok.1
  have h2 : 8 ≤ (sz.toUInt64 - addr).toNat := hok.2
  rw [UInt64.toNat_sub_of_le _ _ hok.1, hszNat] at h2
  omega

private theorem limbAddRangeSafe_addr_nat {sz : Nat} {i lim base : UInt64}
    (hsz : sz < USize.size) (hsafe : limbAddRangeSafe i lim base sz) (hlt : i < lim) :
    (limbAddAddr base i).toNat + 8 ≤ sz := by
  have hfit : base.toNat + lim.toNat * 8 ≤ sz := hsafe hlt
  have hiLt : i.toNat < lim.toNat := hlt
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsh : (i <<< 3).toNat = i.toNat * 8 := by
    have hm : UInt64.toNat 3 % 64 = 3 := by decide
    rw [UInt64.toNat_shiftLeft, hm, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  unfold limbAddAddr
  rw [UInt64.toNat_add, hsh, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem readLimbAddMem64_isSome_ok1 {sz : Nat} {m : Mem 64}
    (hsz : sz < USize.size) (htot : MemTotal sz m) (base : UInt64) (len? : Option UInt64)
    {i : UInt64}
    (hok : limbAddSrc1OkU64 len?.isSome sz.toUInt64 i base (len?.getD 0) = true) :
    (readLimbAddMem64 m base len? i).isSome := by
  cases len? with
  | none =>
    simp only [readLimbAddMem64, Option.isSome_none, limbAddSrc1OkU64, Bool.false_eq_true,
      ↓reduceIte] at hok ⊢
    exact memLoad_false_isSome_of_memTotal hsz htot (limbAddAddr8Ok_nat hsz hok)
  | some len =>
    simp only [readLimbAddMem64, Option.isSome_some, Option.getD_some, limbAddSrc1OkU64,
      ↓reduceIte] at hok ⊢
    by_cases hlt : i < len
    · simp only [hlt, ↓reduceIte] at hok ⊢
      exact memLoad_false_isSome_of_memTotal hsz htot (limbAddAddr8Ok_nat hsz hok)
    · simp only [hlt, ↓reduceIte]; rfl

private theorem readLimbAddMem64_isSome_safe {sz : Nat} {m : Mem 64}
    (hsz : sz < USize.size) (htot : MemTotal sz m) (base : UInt64) (len? : Option UInt64)
    {i lim : UInt64} (hlt : i < lim)
    (hsafe : limbAddSrcSafe len?.isSome i lim base (len?.getD 0) sz) :
    (readLimbAddMem64 m base len? i).isSome := by
  cases len? with
  | none =>
    simp only [readLimbAddMem64, Option.isSome_none, limbAddSrcSafe, Bool.false_eq_true,
      ↓reduceIte] at hsafe ⊢
    exact memLoad_false_isSome_of_memTotal hsz htot (limbAddRangeSafe_addr_nat hsz hsafe hlt)
  | some len =>
    simp only [readLimbAddMem64, Option.isSome_some, Option.getD_some, limbAddSrcSafe,
      ↓reduceIte] at hsafe ⊢
    by_cases hci : i < len
    · simp only [hci, ↓reduceIte]
      have hmin : i < if len < lim then len else lim := by split <;> assumption
      exact memLoad_false_isSome_of_memTotal hsz htot (limbAddRangeSafe_addr_nat hsz hsafe hmin)
    · simp only [hci, ↓reduceIte]; rfl

private theorem limbAddLoopMem64_isSome_safe (desc : LimbAddDesc) (f : List UInt64)
    (lim : UInt64) (sz : Nat) (hsz : sz < USize.size) :
    ∀ (n : Nat) (i c : UInt64) (m : Mem 64),
      n = lim.toNat - i.toNat → MemTotal sz m →
      LimbAddLoopSafe desc.sAlen?.isSome desc.sBlen?.isSome i lim
        (AVM.frameGet f desc.sAbase) ((desc.sAlen?.map (AVM.frameGet f)).getD 0)
        (AVM.frameGet f desc.sBbase) ((desc.sBlen?.map (AVM.frameGet f)).getD 0)
        (AVM.frameGet f desc.sObase) sz →
      ∃ c' m', limbAddLoopMem64 desc f lim n i c m = some (c', m') ∧ MemTotal sz m'
  | 0, i, c, m, _, htot, _ => ⟨c, m, rfl, htot⟩
  | n + 1, i, c, m, hn, htot, hsafe => by
    have hlt : i < lim := UInt64.lt_iff_toNat_lt.mpr (by omega)
    obtain ⟨hsA, hsB, hsO⟩ := hsafe.2 hlt
    have hrA := readLimbAddMem64_isSome_safe hsz htot (AVM.frameGet f desc.sAbase)
      (desc.sAlen?.map (AVM.frameGet f)) hlt (by simpa [Option.isSome_map] using hsA)
    have hrB := readLimbAddMem64_isSome_safe hsz htot (AVM.frameGet f desc.sBbase)
      (desc.sBlen?.map (AVM.frameGet f)) hlt (by simpa [Option.isSome_map] using hsB)
    unfold limbAddLoopMem64
    simp only [hlt, ↓reduceIte]
    unfold stepLimbAddMem64
    dsimp only
    cases hA : readLimbAddMem64 m (AVM.frameGet f desc.sAbase)
        (desc.sAlen?.map (AVM.frameGet f)) i with
    | none => rw [hA] at hrA; cases hrA
    | some av =>
      cases hB : readLimbAddMem64 m (AVM.frameGet f desc.sBbase)
          (desc.sBlen?.map (AVM.frameGet f)) i with
      | none => rw [hB] at hrB; cases hrB
      | some bv =>
        dsimp only
        obtain ⟨m1, hst, htot1⟩ := memStore_isSome_of_memTotal hsz htot
          (val := (limbAddStep av bv c).1) (limbAddRangeSafe_addr_nat hsz hsO hlt)
        rw [hst]
        dsimp only
        have hi1 : (i + 1).toNat = i.toNat + 1 := by
          have := lim.toNat_lt; have : i.toNat < lim.toNat := hlt
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        have hsafe1 : LimbAddLoopSafe desc.sAlen?.isSome desc.sBlen?.isSome (i + 1) lim
            (AVM.frameGet f desc.sAbase) ((desc.sAlen?.map (AVM.frameGet f)).getD 0)
            (AVM.frameGet f desc.sBbase) ((desc.sBlen?.map (AVM.frameGet f)).getD 0)
            (AVM.frameGet f desc.sObase) sz :=
          limbAddLoopSafe_step hsafe hlt
        exact limbAddLoopMem64_isSome_safe desc f lim sz hsz n (i + 1) (limbAddStep av bv c).2 m1
          (by omega) htot1 hsafe1

private theorem checkLimbAddTailBounds_to_safe {condA condB : Bool}
    {i lim pA na pB nb pOut : UInt64} {mem : ByteArray}
    (hchk : checkLimbAddTailBounds condA condB i lim pA na pB nb pOut mem = true) :
    LimbAddLoopSafe condA condB i lim pA na pB nb pOut mem.size := by
  by_cases hsz : mem.size < USize.size
  · refine ⟨hsz, fun hlt => ?_⟩
    have hltD : decide (i < lim) = true := decide_eq_true hlt
    simp only [checkLimbAddTailBounds, hsz, ↓reduceDIte, hltD, Bool.not_true, Bool.false_or,
      Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hA, hB⟩, hO⟩
    have rangeOf : ∀ {lo hi base : UInt64},
        limbAddRangeOkU64 mem.size.toUInt64 lo hi base = true →
        limbAddRangeSafe lo hi base mem.size := by
      intro lo hi base hok hlt2
      have hlt2D : decide (lo < hi) = true := decide_eq_true hlt2
      unfold limbAddRangeOkU64 at hok
      simp only [hlt2D, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨hb, hhi⟩
      have hszNat : mem.size.toUInt64.toNat = mem.size := by
        have := USize.size_le
        rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      have hbNat : base.toNat ≤ mem.size.toUInt64.toNat := hb
      have hsub : (mem.size.toUInt64 - base).toNat = mem.size - base.toNat := by
        rw [UInt64.toNat_sub_of_le _ _ hb, hszNat]
      have hshr : ((mem.size.toUInt64 - base) >>> 3).toNat = (mem.size - base.toNat) / 8 := by
        have hm : UInt64.toNat 3 % 64 = 3 := by decide
        rw [UInt64.toNat_shiftRight, hm, hsub]; simp [Nat.shiftRight_eq_div_pow]
      have hhiNat : hi.toNat ≤ ((mem.size.toUInt64 - base) >>> 3).toNat := hhi
      omega
    have srcOf : ∀ {isCond : Bool} {base len : UInt64},
        limbAddSrcOkU64 isCond mem.size.toUInt64 i lim base len = true →
        limbAddSrcSafe isCond i lim base len mem.size := by
      intro isCond base len hs
      cases isCond
      · simp only [limbAddSrcOkU64, Bool.false_eq_true, ↓reduceIte] at hs
        simpa only [limbAddSrcSafe, Bool.false_eq_true, ↓reduceIte] using rangeOf hs
      · simp only [limbAddSrcOkU64, ↓reduceIte] at hs
        simpa only [limbAddSrcSafe, ↓reduceIte] using rangeOf hs
    exact ⟨srcOf hA, srcOf hB, rangeOf hO⟩
  · simp [checkLimbAddTailBounds, hsz] at hchk

private theorem execLimbAddAVM_isSome {desc : LimbAddDesc} {fnEntry : Nat} {s : AVM.State}
    {mem : ByteArray} (hsz : mem.size < USize.size) (htot : MemTotal mem.size s.mem)
    (hbds : checkLimbAddBounds desc.sAlen?.isSome desc.sBlen?.isSome
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
      (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
      (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
      (AVM.frameGet s.frame desc.sObase) mem = true) :
    ∃ sExec, execLimbAddAVM desc fnEntry s = some sExec := by
  have hb := hbds
  unfold checkLimbAddBounds at hb
  simp only [hsz, ↓reduceDIte, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨hA1, hB1⟩, hO1⟩, hTail⟩ := hb
  have hrA := readLimbAddMem64_isSome_ok1 hsz htot (AVM.frameGet s.frame desc.sAbase)
    (desc.sAlen?.map (AVM.frameGet s.frame))
    (by simpa [Option.isSome_map] using (limbAddSrc1ModeOkU64_to_src1 hA1))
  have hrB := readLimbAddMem64_isSome_ok1 hsz htot (AVM.frameGet s.frame desc.sBbase)
    (desc.sBlen?.map (AVM.frameGet s.frame)) (by simpa [Option.isSome_map] using hB1)
  unfold execLimbAddAVM stepLimbAddMem64
  dsimp only
  cases hA : readLimbAddMem64 s.mem (AVM.frameGet s.frame desc.sAbase)
      (desc.sAlen?.map (AVM.frameGet s.frame)) (AVM.frameGet s.frame desc.sIdx) with
  | none => rw [hA] at hrA; cases hrA
  | some av =>
    cases hB : readLimbAddMem64 s.mem (AVM.frameGet s.frame desc.sBbase)
        (desc.sBlen?.map (AVM.frameGet s.frame)) (AVM.frameGet s.frame desc.sIdx) with
    | none => rw [hB] at hrB; cases hrB
    | some bv =>
      dsimp only
      obtain ⟨m1, hst, htot1⟩ := memStore_isSome_of_memTotal hsz htot
        (val := (limbAddStep av bv (AVM.frameGet s.frame desc.sCarry)).1)
        (limbAddAddr8Ok_nat hsz hO1)
      rw [hst]
      dsimp only
      by_cases hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
      · simp only [hlt1, ↓reduceIte]
        have hsafe := checkLimbAddTailBounds_to_safe hTail
        obtain ⟨c', m', hl, _⟩ := limbAddLoopMem64_isSome_safe desc s.frame
          (AVM.frameGet s.frame desc.sLim) mem.size hsz
          ((AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx + 1).toNat)
          (AVM.frameGet s.frame desc.sIdx + 1)
          (limbAddStep av bv (AVM.frameGet s.frame desc.sCarry)).2 m1 rfl htot1 hsafe
        rw [hl]; exact ⟨_, rfl⟩
      · simp only [hlt1, ↓reduceIte]; exact ⟨_, rfl⟩

private theorem limbAddHi_refines_frame_live {ns : UInt16} {hdrRow exitRow : Array Bool}
    {desc : LimbAddDesc} {af : List UInt64} {hi mem hi' mem' : ByteArray}
    (hhi : hi.size < USize.size) (hrel : FrameLiveRel ns hdrRow af hi)
    (hb : limbAddSlotsInBounds ns.toNat desc = true)
    (hlive : limbAddSlotsLive hdrRow desc = true)
    (hexitSz : exitRow.size = ns.toNat)
    (hsub : limbAddExitLiveSubHdr ns.toNat hdrRow exitRow desc = true)
    (hrun : execLimbAddHi desc hi mem hhi = .ok () hi' mem') :
    ∃ f', execLimbAddFrame desc af mem = some (f', mem') ∧
      checkLimbAddBounds desc.sAlen?.isSome desc.sBlen?.isSome
        (AVM.frameGet af desc.sIdx) (AVM.frameGet af desc.sLim)
        (AVM.frameGet af desc.sAbase) ((desc.sAlen?.map (AVM.frameGet af)).getD 0)
        (AVM.frameGet af desc.sBbase) ((desc.sBlen?.map (AVM.frameGet af)).getD 0)
        (AVM.frameGet af desc.sObase) mem = true ∧
      FrameLiveRel ns exitRow f' hi' := by
  dsimp (config := { zeta := false }) only [limbAddSlotsInBounds] at hb
  repeat rw [Bool.and_eq_true] at hb
  repeat rw [decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨hbI, hbL⟩, hbA⟩, hbB⟩, hbO⟩, hbC⟩, hbAl⟩, hbBl⟩
  dsimp (config := { zeta := false }) only [limbAddSlotsLive] at hlive
  repeat rw [Bool.and_eq_true] at hlive
  rcases hlive with ⟨⟨⟨⟨⟨⟨⟨hlI, hlL⟩, hlA⟩, hlB⟩, hlO⟩, hlC⟩, hlAl⟩, hlBl⟩
  unfold execLimbAddHi at hrun
  dsimp only at hrun
  split at hrun; rotate_left; cases hrun
  next hsIdx =>
  split at hrun; rotate_left; cases hrun
  next hsLim =>
  split at hrun; rotate_left; cases hrun
  next hsCarry =>
  split at hrun; rotate_left; cases hrun
  next hsA =>
  split at hrun; rotate_left; cases hrun
  next hsB =>
  split at hrun; rotate_left; cases hrun
  next hsO =>
  have readOptEq : ∀ (s? : Option Slot),
      (match s? with | none => true | some s => decide (s.toNat < ns.toNat)) = true →
      (match s? with | none => true | some s => hdrRow.getD s.toNat false) = true →
      limbReadCondSlot hi hhi s? =
        some (s?.isSome, (s?.map (AVM.frameGet af)).getD 0) := by
    intro s? h1 h2
    unfold limbReadCondSlot
    cases s? with
    | none => rfl
    | some s =>
      simp only [decide_eq_true_eq] at h1
      have hok : s.toNat * 8 + 7 < hi.size := hrel.slotOk h1
      simp only [hok, ↓reduceDIte, Option.isSome_some, Option.map_some, Option.getD_some,
        hrel.get h1 h2 hok hhi]
  have hAlB : (match desc.sAlen? with
      | none => true | some s => decide (s.toNat < ns.toNat)) = true := by
    cases h : desc.sAlen? <;> simp [h] at hbAl ⊢; exact hbAl
  have hBlB : (match desc.sBlen? with
      | none => true | some s => decide (s.toNat < ns.toNat)) = true := by
    cases h : desc.sBlen? <;> simp [h] at hbBl ⊢; exact hbBl
  have hROA := readOptEq desc.sAlen? hAlB hlAl
  have hROB := readOptEq desc.sBlen? hBlB hlBl
  rw [hROA, hROB] at hrun
  dsimp only at hrun
  rw [hrel.get hbI hlI hsIdx hhi, hrel.get hbL hlL hsLim hhi, hrel.get hbC hlC hsCarry hhi,
      hrel.get hbA hlA hsA hhi, hrel.get hbB hlB hsB hhi, hrel.get hbO hlO hsO hhi] at hrun
  split at hrun; rotate_left; cases hrun
  next hchk =>
  rcases hrawOk : runLimbAddRawOk desc.sAlen?.isSome desc.sBlen?.isSome
      (AVM.frameGet af desc.sIdx) (AVM.frameGet af desc.sLim) (AVM.frameGet af desc.sCarry)
      (AVM.frameGet af desc.sAbase) ((desc.sAlen?.map (AVM.frameGet af)).getD 0)
      (AVM.frameGet af desc.sBbase) ((desc.sBlen?.map (AVM.frameGet af)).getD 0)
      (AVM.frameGet af desc.sObase) mem hchk with ⟨i', c', m'⟩
  simp only [hrawOk, KernelLinOut.ok.injEq, true_and] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  have hraw : runLimbAddRaw desc.sAlen?.isSome desc.sBlen?.isSome
      (AVM.frameGet af desc.sIdx) (AVM.frameGet af desc.sLim) (AVM.frameGet af desc.sCarry)
      (AVM.frameGet af desc.sAbase) ((desc.sAlen?.map (AVM.frameGet af)).getD 0)
      (AVM.frameGet af desc.sBbase) ((desc.sBlen?.map (AVM.frameGet af)).getD 0)
      (AVM.frameGet af desc.sObase) mem = some (i', c', m') := by
    unfold runLimbAddRaw; simp only [hchk, ↓reduceDIte, hrawOk]
  have hprop : ∀ u, u < ns.toNat → exitRow.getD u false = true →
      u ≠ desc.sIdx.toNat → u ≠ desc.sCarry.toNat → hdrRow.getD u false = true := by
    intro u hu hex hni hnc
    have hall := (allBelow_iff ns.toNat _).mp hsub u hu
    simp only [hex, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hall
    rcases hall with (rfl | rfl) | hh
    · exact absurd rfl hni
    · exact absurd rfl hnc
    · exact hh
  refine ⟨AVM.frameSet (AVM.frameSet af desc.sIdx i') desc.sCarry c', ?_, hchk,
    frameLiveRel_set2 hrel hexitSz hbI hbC i' c' hsIdx hsCarry hhi hprop⟩
  unfold execLimbAddFrame; dsimp only
  cases hA : desc.sAlen? <;> cases hB : desc.sBlen? <;>
    simp only [hA, hB, Option.isSome_none, Option.isSome_some, Option.map_none,
      Option.map_some, Option.getD_none, Option.getD_some] at hraw ⊢ <;>
    rw [hraw]

/-! ## 3. `ScanKernel` (`subop = 2`) Bridge & Soundness -/

private theorem scanAddr8Ok_nat {sz : Nat} {addr : UInt64} (hsz : sz < USize.size)
    (hok : scanAddr8OkU64 sz.toUInt64 addr = true) : addr.toNat + 8 ≤ sz := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszNat : sz.toUInt64.toNat = sz := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  unfold scanAddr8OkU64 at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have h1 : addr.toNat ≤ sz := by rw [← hszNat]; exact hok.1
  have h2 : 8 ≤ (sz.toUInt64 - addr).toNat := hok.2
  rw [UInt64.toNat_sub_of_le _ _ hok.1, hszNat] at h2
  omega

private theorem scanU64LoopMem64_isSome (idx32 : Bool) (base mask lim : UInt64)
    (sz : Nat) (hsz : sz < USize.size) (m : Mem 64) (htot : MemTotal sz m)
    (hfit : base.toNat + lim.toNat * 8 ≤ sz) (hlim : idx32 = true → lim ≤ 0xffffffff) :
    ∀ (n : Nat) (i : UInt64), n = lim.toNat - i.toNat →
      ∃ r, scanU64LoopMem64 idx32 base mask lim m n i = some r
  | 0, i, _ => ⟨(false, i, 0), rfl⟩
  | n + 1, i, hn => by
    have hlt : i < lim := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have husz : USize.size ≤ 2 ^ 64 := USize.size_le
    have haddr : (scanU64Addr base i).toNat + 8 ≤ sz := by
      have hiLt : i.toNat < lim.toNat := hlt
      have hsh : (i <<< 3).toNat = i.toNat * 8 := by
        have hm : UInt64.toNat 3 % 64 = 3 := by decide
        rw [UInt64.toNat_shiftLeft, hm, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by omega)
      unfold scanU64Addr
      rw [UInt64.toNat_add, hsh, Nat.mod_eq_of_lt (by omega)]
      omega
    have hml := memLoad_false_isSome_of_memTotal hsz htot (mask := 0xffffffffffffffff) haddr
    unfold scanU64LoopMem64
    simp only [hlt, ↓reduceIte]
    cases hld : AVM.memLoad m 8 false (scanU64Addr base i) 0xffffffffffffffff with
    | none => rw [hld] at hml; cases hml
    | some w =>
      dsimp only
      by_cases hv : (w &&& mask) != 0
      · simp only [hv, ↓reduceIte]; exact ⟨_, rfl⟩
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        have hstep : (stepScanIdx idx32 i).toNat = i.toNat + 1 := by
          have hiLt : i.toNat < lim.toNat := hlt
          have hlimLt := lim.toNat_lt
          unfold stepScanIdx
          cases h32 : idx32
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          · simp only [↓reduceIte]
            have hl32 : lim.toNat ≤ 0xffffffff := hlim h32
            have ha : (i + 1).toNat = i.toNat + 1 := by
              rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            rw [UInt64.toNat_and, ha, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
        exact scanU64LoopMem64_isSome idx32 base mask lim sz hsz m htot hfit hlim n
          (stepScanIdx idx32 i) (by omega)

private theorem execScanU64AVM_isSome {desc : ScanU64AndNzDesc} {fnEntry : Nat} {s : AVM.State}
    {mem : ByteArray} (hsz : mem.size < USize.size) (htot : MemTotal mem.size s.mem)
    (hbds : checkScanU64Bounds desc.idx32 (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sLim) (AVM.frameGet s.frame desc.sBase) mem = true) :
    ∃ sExec, execScanU64AVM desc fnEntry s = some sExec := by
  have hb := hbds
  unfold checkScanU64Bounds at hb
  simp only [hsz, ↓reduceDIte, Bool.and_eq_true] at hb
  obtain ⟨⟨hnw, h0⟩, hrng⟩ := hb
  have hml := memLoad_false_isSome_of_memTotal hsz htot (mask := 0xffffffffffffffff)
    (scanAddr8Ok_nat hsz h0)
  unfold execScanU64AVM
  dsimp only
  cases hld : AVM.memLoad s.mem 8 false
      (scanU64Addr (AVM.frameGet s.frame desc.sBase) (AVM.frameGet s.frame desc.sIdx))
      0xffffffffffffffff with
  | none => rw [hld] at hml; cases hml
  | some w0 =>
    dsimp only
    by_cases hv : (w0 &&& AVM.frameGet s.frame desc.sMask) != 0
    · simp only [hv, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have hstep0 : stepScanIdx desc.idx32 (AVM.frameGet s.frame desc.sIdx) =
          AVM.frameGet s.frame desc.sIdx + 1 := by
        unfold stepScanIdx
        unfold scanIdxNoWrapB at hnw
        cases h32 : desc.idx32
        · simp
        · simp only [h32, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hnw ⊢
          have hi : (AVM.frameGet s.frame desc.sIdx).toNat < 0xffffffff := hnw.1
          apply UInt64.toNat.inj
          have ha : (AVM.frameGet s.frame desc.sIdx + 1).toNat =
              (AVM.frameGet s.frame desc.sIdx).toNat + 1 := by
            rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          rw [UInt64.toNat_and, ha, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hstep0]
      by_cases hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
      · simp only [hlt1, ↓reduceIte]
        have hfit : (AVM.frameGet s.frame desc.sBase).toNat +
            (AVM.frameGet s.frame desc.sLim).toNat * 8 ≤ mem.size := by
          unfold scanRange8OkU64 at hrng
          have hltB : decide (AVM.frameGet s.frame desc.sIdx + 1 <
              AVM.frameGet s.frame desc.sLim) = true := decide_eq_true hlt1
          simp only [hltB, Bool.not_true, Bool.false_or, Bool.and_eq_true,
            decide_eq_true_eq] at hrng
          have husz : USize.size ≤ 2 ^ 64 := USize.size_le
          have hszNat : mem.size.toUInt64.toNat = mem.size := by
            rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
          have hsub : (mem.size.toUInt64 - AVM.frameGet s.frame desc.sBase).toNat =
              mem.size - (AVM.frameGet s.frame desc.sBase).toNat := by
            rw [UInt64.toNat_sub_of_le _ _ hrng.1, hszNat]
          have hshr : ((mem.size.toUInt64 - AVM.frameGet s.frame desc.sBase) >>> 3).toNat =
              (mem.size - (AVM.frameGet s.frame desc.sBase).toNat) / 8 := by
            have hm : UInt64.toNat 3 % 64 = 3 := by decide
            rw [UInt64.toNat_shiftRight, hm, hsub]; simp [Nat.shiftRight_eq_div_pow]
          have h1 : (AVM.frameGet s.frame desc.sBase).toNat ≤ mem.size := by
            rw [← hszNat]; exact hrng.1
          have h2 : (AVM.frameGet s.frame desc.sLim).toNat ≤
              (mem.size - (AVM.frameGet s.frame desc.sBase).toNat) / 8 := by
            rw [← hshr]; exact hrng.2
          omega
        have hlim32 : desc.idx32 = true → AVM.frameGet s.frame desc.sLim ≤ 0xffffffff := by
          intro h32; unfold scanIdxNoWrapB at hnw
          simp only [h32, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hnw; exact hnw.2
        obtain ⟨r, hr⟩ := scanU64LoopMem64_isSome desc.idx32 (AVM.frameGet s.frame desc.sBase)
          (AVM.frameGet s.frame desc.sMask) (AVM.frameGet s.frame desc.sLim) mem.size hsz s.mem
          htot hfit hlim32
          ((AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx + 1).toNat)
          (AVM.frameGet s.frame desc.sIdx + 1) rfl
        rw [hr]; exact ⟨_, rfl⟩
      · simp only [hlt1, ↓reduceIte]; exact ⟨_, rfl⟩

private theorem scanU8WsLoopMem64_isSome (pEnd : UInt64) (sz : Nat) (hsz : sz < USize.size)
    (m : Mem 64) (htot : MemTotal sz m) (hend : pEnd.toNat ≤ sz) :
    ∀ (n : Nat) (p c p1 : UInt64), n = pEnd.toNat - p.toNat → p ≤ pEnd →
      ∃ r, scanU8WsLoopMem64 pEnd m n p c p1 = some r
  | 0, p, c, p1, _, _ => ⟨(true, p, c, p1), rfl⟩
  | n + 1, p, c, p1, hn, hle => by
    have hlt : p.toNat < pEnd.toNat := by have : p.toNat ≤ pEnd.toNat := hle; omega
    have hne : (p == pEnd) = false := beq_false_of_ne (fun h => by rw [h] at hlt; omega)
    have hml := memLoad_false_isSome_of_memTotal hsz htot (addr := p) (mask := 0xff) (k := 1)
      (by omega)
    unfold scanU8WsLoopMem64
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    cases hld : AVM.memLoad m 1 false p 0xff with
    | none => rw [hld] at hml; cases hml
    | some ch =>
      dsimp only
      by_cases hws : isAsciiWs ch = true
      · simp only [hws, ↓reduceIte]
        have hp1 : (p + 1).toNat = p.toNat + 1 := by
          have := pEnd.toNat_lt
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        exact scanU8WsLoopMem64_isSome pEnd sz hsz m htot hend n (p + 1) ch (p + 1)
          (by omega) (UInt64.le_iff_toNat_le.mpr (by omega))
      · simp only [hws, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩

private theorem scanU8DecLoopMem64_isSome (pEnd lim : UInt64) (sz : Nat) (hsz : sz < USize.size)
    (m : Mem 64) (htot : MemTotal sz m) (hend : pEnd.toNat ≤ sz) :
    ∀ (n : Nat) (p val c d : UInt64), n = pEnd.toNat - p.toNat → p ≤ pEnd →
      ∃ r, scanU8DecLoopMem64 pEnd lim m n p val c d = some r
  | 0, p, val, c, d, _, _ => ⟨(.eof, p, val, c, d), rfl⟩
  | n + 1, p, val, c, d, hn, hle => by
    have hlt : p.toNat < pEnd.toNat := by have : p.toNat ≤ pEnd.toNat := hle; omega
    have hne : (p == pEnd) = false := beq_false_of_ne (fun h => by rw [h] at hlt; omega)
    have hml := memLoad_false_isSome_of_memTotal hsz htot (addr := p) (mask := 0xff) (k := 1)
      (by omega)
    unfold scanU8DecLoopMem64
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    cases hld : AVM.memLoad m 1 false p 0xff with
    | none => rw [hld] at hml; cases hml
    | some ch =>
      dsimp only
      by_cases hd : ch - 48 < 10
      · simp only [hd, ↓reduceIte]
        by_cases hval : val * 10 + (ch - 48) < lim
        · simp only [hval, ↓reduceIte]
          have hp1 : (p + 1).toNat = p.toNat + 1 := by
            have := pEnd.toNat_lt
            rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          exact scanU8DecLoopMem64_isSome pEnd lim sz hsz m htot hend n (p + 1)
            (val * 10 + (ch - 48)) ch (ch - 48) (by omega)
            (UInt64.le_iff_toNat_le.mpr (by omega))
        · simp only [hval, ↓reduceIte]; exact ⟨_, rfl⟩
      · simp only [hd, ↓reduceIte]; exact ⟨_, rfl⟩

private theorem scanU8SkipWsCore_step_indep {pEnd : UInt64} {mem : ByteArray}
    {hsz : mem.size < USize.size} {hend : pEnd.toNat ≤ mem.size} {p : UInt64}
    (hlt : p < pEnd) (c1 p1 c2 p2 : UInt64) :
    scanU8SkipWsCore pEnd mem hsz hend p c1 p1 = scanU8SkipWsCore pEnd mem hsz hend p c2 p2 := by
  unfold scanU8SkipWsCore
  simp only [hlt, ↓reduceDIte]

private theorem scanU8ParseDecCore_step_indep {pEnd lim : UInt64} {mem : ByteArray}
    {hsz : mem.size < USize.size} {hend : pEnd.toNat ≤ mem.size} {p val : UInt64}
    (hlt : p < pEnd) (c1 d1 c2 d2 : UInt64) :
    scanU8ParseDecCore pEnd lim mem hsz hend p val c1 d1 =
      scanU8ParseDecCore pEnd lim mem hsz hend p val c2 d2 := by
  unfold scanU8ParseDecCore
  simp only [hlt, ↓reduceDIte]

private theorem frameLiveRel_setOpt {ns : UInt16} {row row' : Array Bool} {af : List UInt64}
    {hi hi' : ByteArray} (hrel : FrameLiveRel ns row af hi) (hrow' : row'.size = ns.toNat)
    {s? : Option Slot} (hs : match s? with | none => True | some s => s.toNat < ns.toNat)
    (v : UInt64) (hhi : hi.size < USize.size)
    (hset : frameSetOptHi hi s? v hhi = some hi')
    (hstep : ∀ u, u < ns.toNat → row'.getD u false = true →
      optSlotEq s? u = false → row.getD u false = true) :
    FrameLiveRel ns row' (frameSetOpt af s? v) hi' ∧ hi'.size = hi.size := by
  cases s? with
  | none =>
    simp only [frameSetOptHi, Option.some.injEq] at hset; subst hset
    refine ⟨⟨hrel.1, hrow', hrel.2.2.1, hrel.2.2.2.1, fun s hlt hlv hok hsz =>
      hrel.get hlt (hstep s.toNat hlt hlv rfl) hok hsz⟩, rfl⟩
  | some s =>
    simp only [frameSetOptHi] at hset
    split at hset; rotate_left; cases hset
    next hok =>
    simp only [Option.some.injEq] at hset; subst hset
    exact ⟨hrel.set hrow' hs v hok hhi fun u hu hlv hne =>
      hstep u hu hlv (by simp [optSlotEq, hne]), Frame.set_size ..⟩

private theorem frame_get_set_self {b : ByteArray} {s t : Slot}
    (hs : Frame.SlotOk b s) (ht : Frame.SlotOk b t) (hb : b.size < USize.size)
    (ht' : Frame.SlotOk (Frame.set b s (Frame.get b s hs hb) hs hb) t)
    (hb' : (Frame.set b s (Frame.get b s hs hb) hs hb).size < USize.size) :
    Frame.get (Frame.set b s (Frame.get b s hs hb) hs hb) t ht' hb' = Frame.get b t ht hb := by
  by_cases hst : s = t
  · subst hst; exact Frame.get_set_same b s (Frame.get b s hs hb) hs hb
  · exact Frame.get_set_other b s t (Frame.get b s hs hb) hst hs ht hb

private theorem execScanU8WsHi_refines_frame {ns : UInt16} {liveIn : Array (Array Bool)}
    {desc : ScanU8WsDesc} {af : List UInt64} {hi mem hi' : ByteArray} {exitOff : Nat}
    (hhi : hi.size < USize.size)
    (hrel : FrameLiveRel ns (liveIn.getD desc.headerOff #[]) af hi)
    (hb : scanSlotsInBounds ns.toNat (.u8Ws desc) = true)
    (hlive : scanSlotsLive (liveIn.getD desc.headerOff #[]) (.u8Ws desc) = true)
    (hsub : scanExitLiveSubHdr ns.toNat liveIn (.u8Ws desc) = true)
    (hEofSz : (liveIn.getD desc.eofOff #[]).size = ns.toNat)
    (hNwSz : (liveIn.getD desc.nonWsOff #[]).size = ns.toNat)
    (hrun : execScanU8WsHi desc hi mem hhi = some (exitOff, hi')) :
    ∃ f', execScanU8WsFrame desc af mem = some (exitOff, f') ∧
      checkScanU8WsBounds (AVM.frameGet af desc.sP) (AVM.frameGet af desc.sEnd) mem = true ∧
      (exitOff = desc.eofOff ∨ exitOff = desc.nonWsOff) ∧
      FrameLiveRel ns (liveIn.getD exitOff #[]) f' hi' := by
  dsimp (config := { zeta := false }) only [scanSlotsInBounds] at hb
  repeat rw [Bool.and_eq_true] at hb
  repeat rw [decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨hbP, hbE⟩, hbC⟩, hbP1⟩
  simp only [scanSlotsLive, Bool.and_eq_true] at hlive
  rcases hlive with ⟨hlP, hlE⟩
  dsimp (config := { zeta := false }) only [scanExitLiveSubHdr] at hsub
  repeat rw [Bool.and_eq_true] at hsub
  rcases hsub with ⟨hsubEof, hsubNw⟩
  unfold execScanU8WsHi at hrun
  dsimp only at hrun
  split at hrun; rotate_left; cases hrun
  next hsP =>
  split at hrun; rotate_left; cases hrun
  next hsE =>
  let readOptS (s? : Option Slot) : Option UInt64 :=
    match s? with
    | none => some 0
    | some s => if hs : s.toNat * 8 + 7 < hi.size then some (Frame.get hi s hs hhi) else none
  have hrd : ∀ (s? : Option Slot),
      (match s? with | none => true | some s => decide (s.toNat < ns.toNat)) = true →
      ∃ v : UInt64, readOptS s? = some v ∧
        (∀ s, s? = some s → ∃ hok : Frame.SlotOk hi s, v = Frame.get hi s hok hhi) := by
    intro s? h1
    cases s? with
    | none => exact ⟨0, rfl, fun _ h => by cases h⟩
    | some s =>
      simp only [decide_eq_true_eq] at h1
      have hok : s.toNat * 8 + 7 < hi.size := hrel.slotOk h1
      exact ⟨Frame.get hi s hok hhi, by dsimp only [readOptS]; simp [hok],
        fun s' he => by cases he; exact ⟨hok, rfl⟩⟩
  have hCB : (match desc.sC? with
      | none => true | some s => decide (s.toNat < ns.toNat)) = true := by
    cases h : desc.sC? <;> simp [h] at hbC ⊢; exact hbC
  have hP1B : (match desc.sP1? with
      | none => true | some s => decide (s.toNat < ns.toNat)) = true := by
    cases h : desc.sP1? <;> simp [h] at hbP1 ⊢; exact hbP1
  obtain ⟨c0, hc0Eq, hc0Spec⟩ := hrd desc.sC? hCB
  obtain ⟨p10, hp10Eq, hp10Spec⟩ := hrd desc.sP1? hP1B
  change (match readOptS desc.sC?, readOptS desc.sP1? with
    | some cv, some pv => _
    | _, _ => none) = some (exitOff, hi') at hrun
  rw [hc0Eq, hp10Eq] at hrun
  dsimp only at hrun
  rw [hrel.get hbP hlP hsP hhi, hrel.get hbE hlE hsE hhi] at hrun
  cases hsc : scanU8SkipWs (AVM.frameGet af desc.sP) (AVM.frameGet af desc.sEnd) c0 p10 mem with
  | none => rw [hsc] at hrun; cases hrun
  | some r =>
    rcases r with ⟨isEof, pFinal, lastC, lastP1⟩
    rw [hsc] at hrun; dsimp only at hrun
    cases hst2 : frameSetOptHi (Frame.set hi desc.sP pFinal hsP hhi) desc.sC? lastC _ with
    | none => rw [hst2] at hrun; cases hrun
    | some hi2 =>
      rw [hst2] at hrun; dsimp only at hrun
      split at hrun; rotate_left; cases hrun
      next hhi2 =>
      cases hst3 : frameSetOptHi hi2 desc.sP1? lastP1 hhi2 with
      | none => rw [hst3] at hrun; cases hrun
      | some hi3 =>
        rw [hst3] at hrun; simp only [Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        unfold scanU8SkipWs at hsc
        split at hsc; rotate_left; cases hsc
        next hbds =>
        simp only [Option.some.injEq] at hsc
        let cAf := match desc.sC? with | some s => AVM.frameGet af s | none => 0
        let p1Af := match desc.sP1? with | some s => AVM.frameGet af s | none => 0
        by_cases hlt : AVM.frameGet af desc.sP < AVM.frameGet af desc.sEnd
        · have hscAf : scanU8SkipWs (AVM.frameGet af desc.sP) (AVM.frameGet af desc.sEnd)
              cAf p1Af mem = some (isEof, pFinal, lastC, lastP1) := by
            unfold scanU8SkipWs; simp only [hbds, ↓reduceDIte]
            rw [scanU8SkipWsCore_step_indep hlt cAf p1Af c0 p10, hsc]
          let mid1 : Array Bool := Array.ofFn (n := ns.toNat) fun v =>
            (liveIn.getD desc.headerOff #[]).getD v.val false || decide (v.val = desc.sP.toNat)
          let mid2 : Array Bool := Array.ofFn (n := ns.toNat) fun v =>
            mid1.getD v.val false || optSlotEq desc.sC? v.val
          have hm1Sz : mid1.size = ns.toNat := by simp [mid1]
          have hm2Sz : mid2.size = ns.toNat := by simp [mid2]
          have hm1Get : ∀ u, u < ns.toNat → mid1.getD u false =
              ((liveIn.getD desc.headerOff #[]).getD u false || decide (u = desc.sP.toNat)) := by
            intro u hu; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]
            simp [mid1]
          have hm2Get : ∀ u, u < ns.toNat → mid2.getD u false =
              (mid1.getD u false || optSlotEq desc.sC? u) := by
            intro u hu; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]
            simp [mid2]
          have hr1 := hrel.set hm1Sz hbP pFinal hsP hhi fun u hu hm hne => by
            rw [hm1Get u hu] at hm; simpa [hne] using hm
          obtain ⟨hr2, _⟩ := frameLiveRel_setOpt hr1 hm2Sz
            (by cases h : desc.sC? <;> simp_all) lastC _ hst2 fun u hu hm ho => by
            rw [hm2Get u hu, ho, Bool.or_false] at hm; exact hm
          have hrowSz : (liveIn.getD (if isEof then desc.eofOff else desc.nonWsOff) #[]).size =
              ns.toNat := by cases isEof <;> assumption
          obtain ⟨hr3, _⟩ := frameLiveRel_setOpt hr2 hrowSz
            (by cases h : desc.sP1? <;> simp_all) lastP1 hhi2 hst3 fun u hu hlv ho1 => by
            rw [hm2Get u hu, hm1Get u hu]
            cases isEof
            · simp only [Bool.false_eq_true, ↓reduceIte] at hlv
              have hall := (allBelow_iff ns.toNat _).mp hsubNw u hu
              simp only [hlv, Bool.not_true, Bool.false_or, ho1, Bool.or_false,
                Bool.or_eq_true, beq_iff_eq] at hall
              rcases hall with (rfl | hc) | hh
              · simp
              · simp [hc]
              · rw [hh]; rfl
            · simp only [↓reduceIte] at hlv
              have hall := (allBelow_iff ns.toNat _).mp hsubEof u hu
              simp only [hlv, Bool.not_true, Bool.false_or] at hall
              rw [hall]; rfl
          refine ⟨frameSetOpt (frameSetOpt (AVM.frameSet af desc.sP pFinal) desc.sC? lastC)
              desc.sP1? lastP1, ?_, hbds, by cases isEof <;> simp, hr3⟩
          unfold execScanU8WsFrame; dsimp only
          cases hsc : desc.sC? <;> cases hsp : desc.sP1? <;>
            simp only [hsc, hsp, cAf, p1Af] at hscAf ⊢ <;> rw [hscAf]
        · unfold scanU8SkipWsCore at hsc
          simp only [hlt, ↓reduceDIte, Prod.mk.injEq] at hsc
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hsc
          have hscAf : scanU8SkipWs (AVM.frameGet af desc.sP) (AVM.frameGet af desc.sEnd)
              cAf p1Af mem = some (true, AVM.frameGet af desc.sP, cAf, p1Af) := by
            unfold scanU8SkipWs; simp only [hbds, ↓reduceDIte]
            unfold scanU8SkipWsCore; simp only [hlt, ↓reduceDIte]
          have hsz1 : (Frame.set hi desc.sP (AVM.frameGet af desc.sP) hsP hhi).size = hi.size :=
            Frame.set_size ..
          have hget1 : ∀ (t : Slot) (ht : Frame.SlotOk hi t)
              (ht1 : Frame.SlotOk (Frame.set hi desc.sP (AVM.frameGet af desc.sP) hsP hhi) t)
              (hs1 : (Frame.set hi desc.sP (AVM.frameGet af desc.sP) hsP hhi).size < USize.size),
              Frame.get (Frame.set hi desc.sP (AVM.frameGet af desc.sP) hsP hhi) t ht1 hs1 =
                Frame.get hi t ht hhi := by
            intro t ht ht1 hs1
            have hpEq := (hrel.get hbP hlP hsP hhi).symm
            generalize hv : AVM.frameGet af desc.sP = vp at hpEq ht1 hs1 ⊢
            subst hpEq; exact frame_get_set_self hsP ht hhi ht1 hs1
          have h2 : hi2.size = hi.size ∧ ∀ (t : Slot) (ht : Frame.SlotOk hi t)
              (ht2 : Frame.SlotOk hi2 t) (hs2 : hi2.size < USize.size),
              Frame.get hi2 t ht2 hs2 = Frame.get hi t ht hhi := by
            cases hsc' : desc.sC? with
            | none =>
              simp only [hsc', frameSetOptHi, Option.some.injEq] at hst2; subst hst2
              exact ⟨hsz1, hget1⟩
            | some sc =>
              obtain ⟨hokC, rfl⟩ := hc0Spec sc hsc'
              simp only [hsc', frameSetOptHi] at hst2
              split at hst2; rotate_left; cases hst2
              next hokC1 =>
              simp only [Option.some.injEq] at hst2; subst hst2
              have hsz2 : (Frame.set _ sc (Frame.get hi sc hokC hhi) hokC1 (hsz1 ▸ hhi)).size =
                  hi.size := (Frame.set_size ..).trans hsz1
              refine ⟨hsz2, fun t ht ht2 hs2 => ?_⟩
              have ht1 : Frame.SlotOk
                  (Frame.set hi desc.sP (AVM.frameGet af desc.sP) hsP hhi) t := by
                unfold Frame.SlotOk at ht ⊢; rw [hsz1]; exact ht
              by_cases hst : sc = t
              · subst hst
                exact Frame.get_set_same _ sc (Frame.get hi sc hokC hhi) hokC1 (hsz1 ▸ hhi)
              · rw [Frame.get_set_other _ sc t _ hst hokC1 ht1 (hsz1 ▸ hhi)]
                exact hget1 t ht ht1 (hsz1 ▸ hhi)
          have h3 : hi3.size = hi.size ∧ ∀ (t : Slot) (ht : Frame.SlotOk hi t)
              (ht3 : Frame.SlotOk hi3 t) (hs3 : hi3.size < USize.size),
              Frame.get hi3 t ht3 hs3 = Frame.get hi t ht hhi := by
            cases hsp' : desc.sP1? with
            | none =>
              simp only [hsp', frameSetOptHi, Option.some.injEq] at hst3; subst hst3; exact h2
            | some sp1 =>
              obtain ⟨hokP1, rfl⟩ := hp10Spec sp1 hsp'
              simp only [hsp', frameSetOptHi] at hst3
              split at hst3; rotate_left; cases hst3
              next hokP12 =>
              simp only [Option.some.injEq] at hst3; subst hst3
              refine ⟨(Frame.set_size ..).trans h2.1, fun t ht ht3 hs3 => ?_⟩
              have ht2 : Frame.SlotOk hi2 t := by unfold Frame.SlotOk at ht ⊢; rw [h2.1]; exact ht
              by_cases hst : sp1 = t
              · subst hst; exact Frame.get_set_same hi2 sp1 (Frame.get hi sp1 hokP1 hhi) hokP12 hhi2
              · rw [Frame.get_set_other _ sp1 t _ hst hokP12 ht2 hhi2]
                exact h2.2 t ht ht2 hhi2
          have hAfEq : frameSetOpt (frameSetOpt (AVM.frameSet af desc.sP (AVM.frameGet af desc.sP))
              desc.sC? cAf) desc.sP1? p1Af = af := by
            have hsetSelf : ∀ (xs : List UInt64) (s : Slot), s.toNat < xs.length →
                AVM.frameSet xs s (AVM.frameGet xs s) = xs := by
              intro xs s hs; unfold AVM.frameSet AVM.frameGet
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
              exact List.set_getElem_self hs
            have h1 : AVM.frameSet af desc.sP (AVM.frameGet af desc.sP) = af :=
              hsetSelf af desc.sP (by rw [hrel.1]; exact hbP)
            rw [h1]
            have h2a : frameSetOpt af desc.sC? cAf = af := by
              cases hsc' : desc.sC? with
              | none => rfl
              | some sc =>
                simp only [hsc', frameSetOpt, cAf]
                exact hsetSelf af sc (by rw [hrel.1]; simp_all)
            rw [h2a]
            cases hsp' : desc.sP1? with
            | none => rfl
            | some sp1 =>
              simp only [hsp', frameSetOpt, p1Af]
              exact hsetSelf af sp1 (by rw [hrel.1]; simp_all)
          refine ⟨frameSetOpt (frameSetOpt (AVM.frameSet af desc.sP (AVM.frameGet af desc.sP))
              desc.sC? cAf) desc.sP1? p1Af, ?_, hbds, Or.inl rfl, ?_⟩
          · unfold execScanU8WsFrame; dsimp only
            cases hsc : desc.sC? <;> cases hsp : desc.sP1? <;>
              simp only [hsc, hsp, cAf, p1Af] at hscAf ⊢ <;> rw [hscAf] <;> simp
          · rw [hAfEq]; simp only [↓reduceIte]
            exact ⟨hrel.1, hEofSz, h3.1.symm ▸ hrel.2.2.1, h3.1.symm ▸ hhi,
              fun s hs hlv hok hsz => by
              have hok0 := hrel.slotOk hs
              rw [h3.2 s hok0 hok hsz]
              exact hrel.get hs (by
                have hall := (allBelow_iff ns.toNat _).mp hsubEof s.toNat hs
                simp only [hlv, Bool.not_true, Bool.false_or] at hall; exact hall) hok0 hhi⟩

private theorem frameSetSzHi_pres_get {hi b : ByteArray} (hhi : hi.size < USize.size)
    (hsz : b.size = hi.size) {s : Slot} {v : UInt64} (hs : s.toNat * 8 + 7 < hi.size)
    (hbG : ∀ t (ht : Frame.SlotOk hi t) (htb : Frame.SlotOk b t) (hbLt : b.size < USize.size),
      Frame.get b t htb hbLt = Frame.get hi t ht hhi)
    (hv : v = Frame.get hi s hs hhi) :
    ∀ t (ht : Frame.SlotOk hi t)
      (ht' : Frame.SlotOk (frameSetSzHi hi.size hhi b hsz s v hs).1 t)
      (hb' : (frameSetSzHi hi.size hhi b hsz s v hs).1.size < USize.size),
      Frame.get (frameSetSzHi hi.size hhi b hsz s v hs).1 t ht' hb' = Frame.get hi t ht hhi := by
  intro t ht ht' hb'
  have hbLt : b.size < USize.size := hsz ▸ hhi
  have htb : Frame.SlotOk b t := by unfold Frame.SlotOk at ht ⊢; omega
  have hsb : Frame.SlotOk b s := by unfold Frame.SlotOk; omega
  have hv' : v = Frame.get b s hsb hbLt := hv.trans (hbG s hs hsb hbLt).symm
  dsimp only [frameSetSzHi] at ht' hb' ⊢
  subst hv'
  rw [frame_get_set_self hsb htb hbLt ht' hb']
  exact hbG t ht htb hbLt

private theorem execScanU8DecHi_refines_frame {ns : UInt16} {liveIn : Array (Array Bool)}
    {desc : ScanU8DecDesc} {af : List UInt64} {hi mem hi' : ByteArray} {exitOff : Nat}
    (hhi : hi.size < USize.size)
    (hrel : FrameLiveRel ns (liveIn.getD desc.headerOff #[]) af hi)
    (hb : scanSlotsInBounds ns.toNat (.u8Dec desc) = true)
    (hlive : scanSlotsLive (liveIn.getD desc.headerOff #[]) (.u8Dec desc) = true)
    (hsub : scanExitLiveSubHdr ns.toNat liveIn (.u8Dec desc) = true)
    (hNdSz : (liveIn.getD desc.nonDigOff #[]).size = ns.toNat)
    (hOvSz : (liveIn.getD desc.ovfOff #[]).size = ns.toNat)
    (hEoSz : (liveIn.getD desc.eofOff #[]).size = ns.toNat)
    (hrun : execScanU8DecHi desc hi mem hhi = some (exitOff, hi')) :
    ∃ f', execScanU8DecFrame desc af mem = some (exitOff, f') ∧
      checkScanU8DecBounds desc.isRotated (AVM.frameGet af desc.sP)
        (AVM.frameGet af desc.sEnd) mem = true ∧
      (exitOff = desc.nonDigOff ∨ exitOff = desc.ovfOff ∨ exitOff = desc.eofOff) ∧
      FrameLiveRel ns (liveIn.getD exitOff #[]) f' hi' := by
  dsimp (config := { zeta := false }) only [scanSlotsInBounds] at hb
  repeat rw [Bool.and_eq_true] at hb
  repeat rw [decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨⟨hbP, hbE⟩, hbV⟩, hbC⟩, hbD⟩
  simp only [scanSlotsLive, Bool.and_eq_true] at hlive
  rcases hlive with ⟨⟨hlP, hlE⟩, hlV⟩
  dsimp (config := { zeta := false }) only [scanExitLiveSubHdr] at hsub
  repeat rw [Bool.and_eq_true] at hsub
  rcases hsub with ⟨⟨hsubNd, hsubOv⟩, hsubEo⟩
  unfold execScanU8DecHi at hrun
  dsimp only at hrun
  split at hrun; rotate_left; cases hrun
  next hsP =>
  split at hrun; rotate_left; cases hrun
  next hsE =>
  split at hrun; rotate_left; cases hrun
  next hsV =>
  split at hrun; rotate_left; cases hrun
  next hsC =>
  split at hrun; rotate_left; cases hrun
  next hsD =>
  rw [hrel.get hbP hlP hsP hhi, hrel.get hbE hlE hsE hhi, hrel.get hbV hlV hsV hhi] at hrun
  cases hsc : scanU8ParseDec desc.isRotated (AVM.frameGet af desc.sP) (AVM.frameGet af desc.sEnd)
      (AVM.frameGet af desc.sVal) desc.lim (Frame.get hi desc.sC hsC hhi)
      (Frame.get hi desc.sD hsD hhi) mem with
  | none => rw [hsc] at hrun; cases hrun
  | some r =>
    rcases r with ⟨ex, pFinal, valFinal, lastC, lastD⟩
    rw [hsc] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    unfold scanU8ParseDec at hsc
    split at hsc; rotate_left; cases hsc
    next hbds =>
    simp only [Option.some.injEq] at hsc
    let nextOff := match ex with
      | .nonDig => desc.nonDigOff | .ovf => desc.ovfOff | .eof => desc.eofOff
    have hnextMem : nextOff = desc.nonDigOff ∨ nextOff = desc.ovfOff ∨ nextOff = desc.eofOff := by
      cases ex <;> simp [nextOff]
    have hrowSz : (liveIn.getD nextOff #[]).size = ns.toNat := by
      cases ex <;> assumption
    by_cases hlt : AVM.frameGet af desc.sP < AVM.frameGet af desc.sEnd
    · have hscAf : scanU8ParseDec desc.isRotated (AVM.frameGet af desc.sP)
          (AVM.frameGet af desc.sEnd) (AVM.frameGet af desc.sVal) desc.lim
          (AVM.frameGet af desc.sC) (AVM.frameGet af desc.sD) mem =
          some (ex, pFinal, valFinal, lastC, lastD) := by
        unfold scanU8ParseDec; simp only [hbds, ↓reduceDIte]
        rw [scanU8ParseDecCore_step_indep hlt (AVM.frameGet af desc.sC)
          (AVM.frameGet af desc.sD) (Frame.get hi desc.sC hsC hhi)
          (Frame.get hi desc.sD hsD hhi), hsc]
      let mid1 : Array Bool := Array.ofFn (n := ns.toNat) fun v =>
        (liveIn.getD desc.headerOff #[]).getD v.val false || decide (v.val = desc.sP.toNat)
      let mid2 : Array Bool := Array.ofFn (n := ns.toNat) fun v =>
        mid1.getD v.val false || decide (v.val = desc.sVal.toNat)
      let mid3 : Array Bool := Array.ofFn (n := ns.toNat) fun v =>
        mid2.getD v.val false || decide (v.val = desc.sC.toNat)
      have hm1Sz : mid1.size = ns.toNat := by simp [mid1]
      have hm2Sz : mid2.size = ns.toNat := by simp [mid2]
      have hm3Sz : mid3.size = ns.toNat := by simp [mid3]
      have hm1Get : ∀ u, u < ns.toNat → mid1.getD u false =
          ((liveIn.getD desc.headerOff #[]).getD u false || decide (u = desc.sP.toNat)) := by
        intro u hu; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]
        simp [mid1]
      have hm2Get : ∀ u, u < ns.toNat → mid2.getD u false =
          (mid1.getD u false || decide (u = desc.sVal.toNat)) := by
        intro u hu; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]
        simp [mid2]
      have hm3Get : ∀ u, u < ns.toNat → mid3.getD u false =
          (mid2.getD u false || decide (u = desc.sC.toNat)) := by
        intro u hu; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]
        simp [mid3]
      let p1 := frameSetSzHi hi.size hhi hi rfl desc.sP pFinal hsP
      let p2 := frameSetSzHi hi.size hhi p1.1 p1.2 desc.sVal valFinal hsV
      let p3 := frameSetSzHi hi.size hhi p2.1 p2.2 desc.sC lastC hsC
      let p4 := frameSetSzHi hi.size hhi p3.1 p3.2 desc.sD lastD hsD
      have hr1 : FrameLiveRel ns mid1 (AVM.frameSet af desc.sP pFinal) p1.1 :=
        hrel.set hm1Sz hbP pFinal hsP hhi fun u hu hm hnp => by
          rw [hm1Get u hu] at hm; simpa [hnp] using hm
      have hr2 : FrameLiveRel ns mid2 (AVM.frameSet (AVM.frameSet af desc.sP pFinal)
          desc.sVal valFinal) p2.1 :=
        hr1.set hm2Sz hbV valFinal (by unfold Frame.SlotOk; rw [p1.2]; exact hsV)
          (by rw [p1.2]; exact hhi) fun u hu hm hnv => by
          rw [hm2Get u hu] at hm; simpa [hnv] using hm
      have hr3 : FrameLiveRel ns mid3 (AVM.frameSet (AVM.frameSet (AVM.frameSet af desc.sP pFinal)
          desc.sVal valFinal) desc.sC lastC) p3.1 :=
        hr2.set hm3Sz hbC lastC (by unfold Frame.SlotOk; rw [p2.2]; exact hsC)
          (by rw [p2.2]; exact hhi) fun u hu hm hnc => by
          rw [hm3Get u hu] at hm; simpa [hnc] using hm
      have hr4 : FrameLiveRel ns (liveIn.getD nextOff #[])
          (AVM.frameSet (AVM.frameSet (AVM.frameSet (AVM.frameSet af desc.sP pFinal)
            desc.sVal valFinal) desc.sC lastC) desc.sD lastD) p4.1 :=
        hr3.set hrowSz hbD lastD (by unfold Frame.SlotOk; rw [p3.2]; exact hsD)
          (by rw [p3.2]; exact hhi) fun u hu hlv hnd => by
          rw [hm3Get u hu, hm2Get u hu, hm1Get u hu]
          cases ex
          · have hall := (allBelow_iff ns.toNat _).mp hsubNd u hu
            simp only [nextOff] at hlv
            simp only [hlv, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hall
            rcases hall with ((((h1 | h2) | h3) | h4) | hh)
            · simp [h1]
            · simp [h2]
            · simp [h3]
            · exact absurd h4 hnd
            · rw [hh]; rfl
          · have hall := (allBelow_iff ns.toNat _).mp hsubOv u hu
            simp only [nextOff] at hlv
            simp only [hlv, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hall
            rcases hall with ((((h1 | h2) | h3) | h4) | hh)
            · simp [h1]
            · simp [h2]
            · simp [h3]
            · exact absurd h4 hnd
            · rw [hh]; rfl
          · simp only [nextOff] at hlv
            by_cases hrot : desc.isRotated = true
            · simp only [hrot, ↓reduceIte] at hsubEo
              have hall := (allBelow_iff ns.toNat _).mp hsubEo u hu
              simp only [hlv, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hall
              rcases hall with ((((h1 | h2) | h3) | h4) | hh)
              · simp [h1]
              · simp [h2]
              · simp [h3]
              · exact absurd h4 hnd
              · rw [hh]; rfl
            · simp only [hrot] at hsubEo
              have hall := (allBelow_iff ns.toNat _).mp hsubEo u hu
              simp only [hlv, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hall
              rcases hall with (h1 | h2) | hh
              · simp [h1]
              · simp [h2]
              · rw [hh]; rfl
      refine ⟨AVM.frameSet (AVM.frameSet (AVM.frameSet (AVM.frameSet af desc.sP pFinal)
          desc.sVal valFinal) desc.sC lastC) desc.sD lastD, ?_, hbds, hnextMem, hr4⟩
      unfold execScanU8DecFrame; dsimp only; rw [hscAf]
    · unfold scanU8ParseDecCore at hsc
      simp only [hlt, ↓reduceDIte, Prod.mk.injEq] at hsc
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsc
      have hrotF : desc.isRotated = false := by
        cases hr : desc.isRotated
        · rfl
        · exfalso; unfold checkScanU8DecBounds at hbds
          split at hbds
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbds
            exact hlt hbds.1
          · cases hbds
      have hscAf : scanU8ParseDec desc.isRotated (AVM.frameGet af desc.sP)
          (AVM.frameGet af desc.sEnd) (AVM.frameGet af desc.sVal) desc.lim
          (AVM.frameGet af desc.sC) (AVM.frameGet af desc.sD) mem =
          some (.eof, AVM.frameGet af desc.sP, AVM.frameGet af desc.sVal,
            AVM.frameGet af desc.sC, AVM.frameGet af desc.sD) := by
        unfold scanU8ParseDec; simp only [hbds, ↓reduceDIte]
        unfold scanU8ParseDecCore; simp only [hlt, ↓reduceDIte]
      have hsetSelfAf : ∀ (xs : List UInt64) (s : Slot), s.toNat < xs.length →
          AVM.frameSet xs s (AVM.frameGet xs s) = xs := by
        intro xs s hs; unfold AVM.frameSet AVM.frameGet
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
        exact List.set_getElem_self hs
      have hg1 := frameSetSzHi_pres_get hhi rfl hsP
        (fun _ _ _ _ => rfl) (hrel.get hbP hlP hsP hhi).symm
      have hg2 := frameSetSzHi_pres_get hhi (frameSetSzHi hi.size hhi hi rfl desc.sP
        (AVM.frameGet af desc.sP) hsP).2 hsV hg1 (hrel.get hbV hlV hsV hhi).symm
      have hg3 := frameSetSzHi_pres_get hhi (frameSetSzHi hi.size hhi _ _ desc.sVal
        (AVM.frameGet af desc.sVal) hsV).2 hsC hg2 rfl
      have hg4 := frameSetSzHi_pres_get hhi (frameSetSzHi hi.size hhi _ _ desc.sC
        (Frame.get hi desc.sC hsC hhi) hsC).2 hsD hg3 rfl
      have hafEq : AVM.frameSet (AVM.frameSet (AVM.frameSet (AVM.frameSet af desc.sP
          (AVM.frameGet af desc.sP)) desc.sVal (AVM.frameGet af desc.sVal))
          desc.sC (AVM.frameGet af desc.sC)) desc.sD (AVM.frameGet af desc.sD) = af := by
        rw [hsetSelfAf af desc.sP (by rw [hrel.1]; exact hbP),
            hsetSelfAf af desc.sVal (by rw [hrel.1]; exact hbV),
            hsetSelfAf af desc.sC (by rw [hrel.1]; exact hbC),
            hsetSelfAf af desc.sD (by rw [hrel.1]; exact hbD)]
      refine ⟨AVM.frameSet (AVM.frameSet (AVM.frameSet (AVM.frameSet af desc.sP
          (AVM.frameGet af desc.sP)) desc.sVal (AVM.frameGet af desc.sVal))
          desc.sC (AVM.frameGet af desc.sC)) desc.sD (AVM.frameGet af desc.sD),
        ?_, hbds, hnextMem, ?_⟩
      · unfold execScanU8DecFrame; dsimp only; rw [hscAf]
      · rw [hafEq]
        simp only [hrotF, Bool.false_eq_true, ↓reduceIte] at hsubEo ⊢
        refine ⟨hrel.1, hEoSz, by rw [(frameSetSzHi ..).2]; exact hrel.2.2.1,
          by rw [(frameSetSzHi ..).2]; exact hhi, fun s hs hlv hok hsz => ?_⟩
        have hok0 := hrel.slotOk hs
        rw [hg4 s hok0 hok hsz]
        exact hrel.get hs (by
          have hall := (allBelow_iff ns.toNat _).mp hsubEo s.toNat hs
          simp only [hlv, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hall
          rcases hall with (hP | hV) | hh
          · exact (UInt16.toNat.inj hP) ▸ hlP
          · exact (UInt16.toNat.inj hV) ▸ hlV
          · exact hh) hok0 hhi

private theorem limbAddNCore_mem_size (condA condB : Bool)
    (i lim c pA na pB nb pOut : UInt64) (mem : ByteArray)
    (hsafe : LimbAddLoopSafe condA condB i lim pA na pB nb pOut mem.size) :
    (limbAddNCore condA condB i lim c pA na pB nb pOut mem hsafe).2.size = mem.size := by
  unfold limbAddNCore
  by_cases hlt : i < lim
  · simp only [hlt, ↓reduceDIte]
    exact (limbAddNCore_mem_size condA condB (i + 1) lim _ pA na pB nb pOut _ _).trans (st8_size ..)
  · simp only [hlt, ↓reduceDIte]
termination_by lim.toNat - i.toNat
decreasing_by
  have hltNat : i.toNat < lim.toNat := hlt
  have hno : i.toNat + 1 < 2 ^ 64 := by have := lim.toNat_lt; omega
  have hstep : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  omega

private theorem runLimbAddTailOk_mem_size {condA condB : Bool}
    {i lim c pA na pB nb pOut : UInt64} {mem : ByteArray}
    (hchk : checkLimbAddTailBounds condA condB i lim pA na pB nb pOut mem = true) :
    (runLimbAddTailOk condA condB i lim c pA na pB nb pOut mem hchk).2.2.size = mem.size := by
  unfold runLimbAddTailOk
  split
  · dsimp only
    cases condA <;> cases condB <;> exact limbAddNCore_mem_size ..
  · rfl

private theorem runLimbAddRawOk_mem_size {condA condB : Bool}
    {i lim c pA na pB nb pOut : UInt64} {mem : ByteArray}
    (hchk : checkLimbAddBounds condA condB i lim pA na pB nb pOut mem = true) :
    (runLimbAddRawOk condA condB i lim c pA na pB nb pOut mem hchk).2.2.size = mem.size := by
  unfold runLimbAddRawOk
  exact (runLimbAddTailOk_mem_size _).trans (st8_size ..)

private theorem execLimbAddHi_mem_size {d : LimbAddDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} (hrun : execLimbAddHi d hi mem hhi = .ok () hi' mem') :
    mem'.size = mem.size := by
  unfold execLimbAddHi at hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  dsimp only at hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  simp only [KernelLinOut.ok.injEq, true_and] at hrun
  exact hrun.2 ▸ runLimbAddRawOk_mem_size _

private theorem execScanU64Hi_exit_mem {d : ScanU64AndNzDesc} {hi mem hi' : ByteArray}
    {hhi : hi.size < USize.size} {exitOff : Nat}
    (hrun : execScanU64Hi d hi mem hhi = some (exitOff, hi')) :
    exitOff = d.foundOff ∨ exitOff = d.exitOff := by
  unfold execScanU64Hi at hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  dsimp only at hrun
  cases hsc : scanU64AndNz _ _ _ _ _ mem with
  | none => rw [hsc] at hrun; cases hrun
  | some p =>
    rcases p with ⟨found, _, _⟩
    rw [hsc] at hrun; simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    cases found <;> simp [← hrun.1]

private theorem execScanU8WsHi_exit_mem {d : ScanU8WsDesc} {hi mem hi' : ByteArray}
    {hhi : hi.size < USize.size} {exitOff : Nat}
    (hrun : execScanU8WsHi d hi mem hhi = some (exitOff, hi')) :
    exitOff = d.eofOff ∨ exitOff = d.nonWsOff := by
  unfold execScanU8WsHi at hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  dsimp only at hrun
  split at hrun; rotate_left; cases hrun
  cases hsc : scanU8SkipWs _ _ _ _ mem with
  | none => rw [hsc] at hrun; cases hrun
  | some p =>
    rcases p with ⟨isEof, _, _, _⟩
    rw [hsc] at hrun; dsimp only at hrun
    cases hst2 : frameSetOptHi _ d.sC? _ _ with
    | none => rw [hst2] at hrun; cases hrun
    | some hi2 =>
      rw [hst2] at hrun; dsimp only at hrun
      split at hrun; rotate_left; cases hrun
      cases hst3 : frameSetOptHi hi2 d.sP1? _ _ with
      | none => rw [hst3] at hrun; cases hrun
      | some hi3 =>
        rw [hst3] at hrun; simp only [Option.some.injEq, Prod.mk.injEq] at hrun
        cases isEof <;> simp [← hrun.1]

private theorem execScanU8DecHi_exit_mem {d : ScanU8DecDesc} {hi mem hi' : ByteArray}
    {hhi : hi.size < USize.size} {exitOff : Nat}
    (hrun : execScanU8DecHi d hi mem hhi = some (exitOff, hi')) :
    exitOff = d.nonDigOff ∨ exitOff = d.ovfOff ∨ exitOff = d.eofOff := by
  unfold execScanU8DecHi at hrun
  dsimp only at hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  cases hsc : scanU8ParseDec _ _ _ _ _ _ _ mem with
  | none => rw [hsc] at hrun; cases hrun
  | some p =>
    rcases p with ⟨ex, _, _, _, _⟩
    rw [hsc] at hrun; simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    cases ex <;> simp [← hrun.1]

private theorem execScanU8WsRotHi_exit_mem {d : ScanU8WsDesc} {hi mem hi' : ByteArray}
    {hhi : hi.size < USize.size} {exitOff : Nat}
    (hrun : execScanU8WsRotHi d hi mem hhi = some (exitOff, hi')) :
    exitOff = d.eofOff ∨ exitOff = d.nonWsOff := by
  unfold execScanU8WsRotHi at hrun; dsimp only at hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  cases hsc : scanU8SkipWsRot _ _ mem with
  | none => rw [hsc] at hrun; cases hrun
  | some p =>
    rcases p with ⟨isEof, _, _⟩; rw [hsc] at hrun; dsimp only at hrun
    cases hst2 : frameSetOptHi _ d.sC? _ _ with
    | none => rw [hst2] at hrun; cases hrun
    | some hi2 =>
      rw [hst2] at hrun; simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      cases isEof <;> simp [← hrun.1]

private theorem execScanU32OrEqHi_exit_mem {d : ScanU32OrEqDesc} {hi mem hi' : ByteArray}
    {hhi : hi.size < USize.size} {exitOff : Nat}
    (hrun : execScanU32OrEqHi d hi mem hhi = some (exitOff, hi')) :
    exitOff = d.exitOff := by
  unfold execScanU32OrEqHi at hrun; dsimp only at hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; · cases hrun
  simp only [Option.some.injEq, Prod.mk.injEq] at hrun; exact hrun.1.symm

private theorem execScanU32ShlEqHi_exit_mem {d : ScanU32ShlEqDesc} {hi mem hi' : ByteArray}
    {hhi : hi.size < USize.size} {exitOff : Nat}
    (hrun : execScanU32ShlEqHi d hi mem hhi = some (exitOff, hi')) :
    exitOff = d.foundOff ∨ exitOff = d.exitOff := by
  unfold execScanU32ShlEqHi at hrun; dsimp only at hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; rotate_left; cases hrun
  split at hrun; · cases hrun
  rename_i _ found _ _
  simp only [Option.some.injEq, Prod.mk.injEq] at hrun
  cases found <;> simp [← hrun.1]

private theorem checkScanKernelAt_unpack {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : ScanKernelDesc}
    (h : checkScanKernelAt fn slice liveIn st = some d) :
    match d with
    | .u64AndNz d' => checkScanU64AndNzAt fn slice liveIn st = some d'
    | .u8Ws d' => checkScanU8WsAt fn slice liveIn st = some d'
    | .u8WsRot d' => checkScanU8WsRotAt fn slice liveIn st = some d'
    | .u8Dec d' => checkScanU8DecAt fn slice liveIn st = some d'
    | .u32OrEq d' => checkScanU32OrEqAt fn slice liveIn st = some d'
    | .u32ShlEq d' => checkScanU32ShlEqAt fn slice liveIn st = some d' := by
  unfold checkScanKernelAt at h
  cases h1 : checkScanU64AndNzAt fn slice liveIn st with
  | some x => rw [h1] at h; cases h; rfl
  | none =>
    rw [h1] at h
    cases h2 : checkScanU8WsAt fn slice liveIn st with
    | some x => rw [h2] at h; cases h; rfl
    | none =>
      rw [h2] at h
      cases h3 : checkScanU8WsRotAt fn slice liveIn st with
      | some x => rw [h3] at h; cases h; rfl
      | none =>
        rw [h3] at h
        cases h4 : checkScanU8DecAt fn slice liveIn st with
        | some x => rw [h4] at h; cases h; rfl
        | none =>
          rw [h4] at h
          cases h5 : checkScanU32OrEqAt fn slice liveIn st with
          | some x => rw [h5] at h; cases h; rfl
          | none =>
            rw [h5] at h
            cases h6 : checkScanU32ShlEqAt fn slice liveIn st with
            | some x => rw [h6] at h; cases h; rfl
            | none => rw [h6] at h; cases h

/-! ## 4. Main Soundness Theorem (`stepPackLimbStd_sound`) -/

/-- Helper proving `PackStepSpec` for all 6 `ScanKernel` (`subop = 2`) variants. -/
private theorem stepPackScan_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hp : PackHaltsByte P pcByte hi mem bank)
    {fnIdx : Nat} (hfn' : fnIdx < P.fns.size)
    {d : ScanKernelDesc}
    (hword' : checkStdKernelWord P fnIdx (P.fns[fnIdx]'hfn')
      (pcByte >>> 3).toNat (.scan d) = true)
    (h64Eq : System.Platform.numBits = 64)
    {exitOff : Nat} {hi' : ByteArray}
    (hrun : execScanKernelHi d hi mem (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hhi =
      some (exitOff, hi')) :
    PackStepSpec P pcByte hi mem bank
      (.next ((UInt32.ofNat ((P.fns[fnIdx]'hfn').entry.toNat + exitOff)).toUSize <<< 3)
        hi' mem bank) := by
  have hm := (checkPacked_sound hchk).1
  have hs := packHaltsByte_bankSafe hm hp
  have hliveTab := fnLiveTable_eq_bits hfn'
  obtain ⟨hwf, hcl, hpcHdr, huniqHdr, hexits, hchkS, hbS, hlS, hsubS⟩ :=
    checkStdKernelWord_scan hword'
  have hg : ProgLiveGate P := ⟨hwf, hcl, (checkMeta_progLiveGate hm).2.2⟩
  have hchkU := checkScanKernelAt_unpack hchkS
  cases d with
  | u64AndNz d64 =>
    dsimp only [execScanKernelHi] at hrun; dsimp only [ScanKernelDesc.headerOff] at hchkU
    have hexFound := checkStdExits_mem hexits (ex := d64.foundOff) List.mem_cons_self
    have hexExit := checkStdExits_mem hexits (ex := d64.exitOff)
      (List.mem_cons_of_mem _ List.mem_cons_self)
    have hmemEx := execScanU64Hi_exit_mem hrun
    have hexFn : exitOff < (P.fns[fnIdx]'hfn').codeLen.toNat := by
      rcases hmemEx with rfl | rfl; exact hexFound.1; exact hexExit.1
    have hexCode : (P.fns[fnIdx]'hfn').entry.toNat + exitOff < P.code.size := by
      rcases hmemEx with rfl | rfl; exact hexFound.2.1; exact hexExit.2.1
    have hexRowSz : (fnLiveRow P fnIdx exitOff).size = (P.fns[fnIdx]'hfn').numSlots.toNat :=
      hg.row_sz hfn' hexFn
    refine packStepSpec_of_avm_liveRel hchk hp h64Eq hwf hfn' hpcHdr hexFn hexCode
      huniqHdr rfl fun a0 ha0Pc hflr0 href0 htot0 => ?_
    dsimp (config := { zeta := false }) only [scanSlotsInBounds] at hbS
    repeat rw [Bool.and_eq_true] at hbS
    repeat rw [decide_eq_true_eq] at hbS
    rcases hbS with ⟨⟨⟨⟨hbI, hbL⟩, hbB⟩, hbM⟩, hbV⟩
    simp only [scanSlotsLive, Bool.and_eq_true] at hlS
    rcases hlS with ⟨⟨⟨hlI, hlL⟩, hlB⟩, hlM⟩
    dsimp (config := { zeta := false }) only [scanExitLiveSubHdr] at hsubS
    repeat rw [Bool.and_eq_true] at hsubS
    unfold execScanU64Hi at hrun
    split at hrun; rotate_left; cases hrun; next hsI =>
    split at hrun; rotate_left; cases hrun; next hsL =>
    split at hrun; rotate_left; cases hrun; next hsB =>
    split at hrun; rotate_left; cases hrun; next hsM =>
    split at hrun; rotate_left; cases hrun; next hsV =>
    dsimp only at hrun
    rw [hflr0.get hbI (by simpa [fnLiveRow, hliveTab] using hlI) hsI hs.hhi,
        hflr0.get hbL (by simpa [fnLiveRow, hliveTab] using hlL) hsL hs.hhi,
        hflr0.get hbB (by simpa [fnLiveRow, hliveTab] using hlB) hsB hs.hhi,
        hflr0.get hbM (by simpa [fnLiveRow, hliveTab] using hlM) hsM hs.hhi] at hrun
    cases hsc : scanU64AndNz d64.idx32 (AVM.frameGet a0.frame d64.sIdx)
        (AVM.frameGet a0.frame d64.sLim) (AVM.frameGet a0.frame d64.sBase)
        (AVM.frameGet a0.frame d64.sMask) mem with
    | none => rw [hsc] at hrun; cases hrun
    | some p =>
      rcases p with ⟨found, iF, vF⟩
      rw [hsc] at hrun; simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      have hbds : checkScanU64Bounds d64.idx32 (AVM.frameGet a0.frame d64.sIdx)
          (AVM.frameGet a0.frame d64.sLim) (AVM.frameGet a0.frame d64.sBase) mem = true := by
        unfold scanU64AndNz at hsc; split at hsc; assumption; cases hsc
      obtain ⟨sExec, hexec⟩ := execScanU64AVM_isSome
        (fnEntry := (P.fns[fnIdx]'hfn').entry.toNat) hs.hmem htot0 hbds
      obtain ⟨k, s', exitOff2, hkPos, hrunK, hfr2, hpcS', hmemS', hstkS', hrcS', hag2⟩ :=
        scanU64_concrete_equiv hwf (Array.getElem_mem_toList hfn') rfl
          hchkU ha0Pc hflr0.1 href0 hexec hbds
      have hfr1 : execScanU64Frame d64 a0.frame mem =
          some (if found then d64.foundOff else d64.exitOff,
            AVM.frameSet (AVM.frameSet a0.frame d64.sIdx iF) d64.sVal vF) := by
        unfold execScanU64Frame; dsimp only; rw [hsc]
      obtain ⟨hexEq, hfEq⟩ := Prod.mk.inj (Option.some.inj (hfr1.symm.trans hfr2))
      have hflr' := frameLiveRel_set2 hflr0 hexRowSz hbI hbV iF vF hsI hsV hs.hhi
        fun u hu hlv hni hnv => by
          cases found
          · simp only [Bool.false_eq_true, ↓reduceIte] at hlv
            have ha := (allBelow_iff _ _).mp hsubS.2 u hu
            have hl' : ((computeLiveHintsBits P.fns (P.fns[fnIdx]'hfn')
                (extractSlice P.code (P.fns[fnIdx]'hfn'))).map
                (bitsToRow (P.fns[fnIdx]'hfn').numSlots.toNat) |>.getD d64.exitOff #[]).getD
                u false = true := by simpa [fnLiveRow, hliveTab] using hlv
            simp only [hl', Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at ha
            rcases ha with (h1' | h2') | hh
            · exact absurd h1' hni
            · exact absurd h2' hnv
            · dsimp (config := { zeta := false }) only [ScanKernelDesc.headerOff]
              simpa [fnLiveRow, hliveTab] using hh
          · simp only [↓reduceIte] at hlv
            have ha := (allBelow_iff _ _).mp hsubS.1 u hu
            have hl' : ((computeLiveHintsBits P.fns (P.fns[fnIdx]'hfn')
                (extractSlice P.code (P.fns[fnIdx]'hfn'))).map
                (bitsToRow (P.fns[fnIdx]'hfn').numSlots.toNat) |>.getD
                d64.foundOff #[]).getD u false = true := by simpa [fnLiveRow, hliveTab] using hlv
            simp only [hl', Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at ha
            rcases ha with (h1' | h2') | hh
            · exact absurd h1' hni
            · exact absurd h2' hnv
            · dsimp (config := { zeta := false }) only [ScanKernelDesc.headerOff]
              simpa [fnLiveRow, hliveTab] using hh
      rw [hfEq] at hflr'
      exact ⟨k, s', hkPos, hrunK, hexEq ▸ hpcS', hstkS', hrcS', hmemS'.symm ▸ href0,
        hflr'.of_af_agree hag2.2.1
          (by rw [hexEq]; simpa [fnLiveRow, hliveTab] using hag2.2.2.2)⟩
  | u8Ws dWs =>
    dsimp only [execScanKernelHi] at hrun; dsimp only [ScanKernelDesc.headerOff] at hchkU
    have hexEof := checkStdExits_mem hexits (ex := dWs.eofOff) List.mem_cons_self
    have hexNw := checkStdExits_mem hexits (ex := dWs.nonWsOff)
      (List.mem_cons_of_mem _ List.mem_cons_self)
    have hEofSz : (fnLiveRow P fnIdx dWs.eofOff).size = (P.fns[fnIdx]'hfn').numSlots.toNat :=
      hg.row_sz hfn' hexEof.1
    have hNwSz : (fnLiveRow P fnIdx dWs.nonWsOff).size = (P.fns[fnIdx]'hfn').numSlots.toNat :=
      hg.row_sz hfn' hexNw.1
    have hmemEx := execScanU8WsHi_exit_mem hrun
    have hexFn : exitOff < (P.fns[fnIdx]'hfn').codeLen.toNat := by
      rcases hmemEx with rfl | rfl; exact hexEof.1; exact hexNw.1
    have hexCode : (P.fns[fnIdx]'hfn').entry.toNat + exitOff < P.code.size := by
      rcases hmemEx with rfl | rfl; exact hexEof.2.1; exact hexNw.2.1
    refine packStepSpec_of_avm_liveRel hchk hp h64Eq hwf hfn' hpcHdr hexFn hexCode
      huniqHdr rfl fun a0 ha0Pc hflr0 href0 htot0 => ?_
    obtain ⟨f', hfr1, hbds, _, hflr'⟩ := execScanU8WsHi_refines_frame
      (liveIn := fnLiveTable P fnIdx) hs.hhi hflr0 hbS
      (by dsimp only [ScanKernelDesc.headerOff] at hlS; simpa [fnLiveRow, hliveTab] using hlS)
      (by simpa [hliveTab] using hsubS) hEofSz hNwSz hrun
    have hle_end : AVM.frameGet a0.frame dWs.sP ≤ AVM.frameGet a0.frame dWs.sEnd ∧
        (AVM.frameGet a0.frame dWs.sEnd).toNat ≤ mem.size := by
      have hmemLt : mem.size < USize.size := hs.hmem
      unfold checkScanU8WsBounds at hbds
      simp only [hmemLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hbds
      have husz : USize.size ≤ 2 ^ 64 := USize.size_le
      have hszNat : mem.size.toUInt64.toNat = mem.size := by
        rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      exact ⟨hbds.1, by rw [← hszNat]; exact hbds.2⟩
    obtain ⟨r, hr⟩ := scanU8WsLoopMem64_isSome (AVM.frameGet a0.frame dWs.sEnd) mem.size
      hs.hmem a0.mem htot0 hle_end.2
      ((AVM.frameGet a0.frame dWs.sEnd).toNat - (AVM.frameGet a0.frame dWs.sP).toNat)
      (AVM.frameGet a0.frame dWs.sP)
      (match dWs.sC? with | some sc => AVM.frameGet a0.frame sc | none => 0)
      (match dWs.sP1? with | some sp1 => AVM.frameGet a0.frame sp1 | none => 0)
      rfl hle_end.1
    have hexec : ∃ sExec, execScanU8WsAVM dWs (P.fns[fnIdx]'hfn').entry.toNat a0 = some sExec := by
      rcases r with ⟨isEof, pFinal, lastC, lastP1⟩
      unfold execScanU8WsAVM; dsimp only
      cases hsc : dWs.sC? <;> cases hsp : dWs.sP1? <;>
        simp only [hsc, hsp] at hr ⊢ <;> rw [hr] <;> exact ⟨_, rfl⟩
    obtain ⟨sExec, hexec⟩ := hexec
    obtain ⟨k, s', exitOff2, hkPos, hrunK, hfr2, hpcS', hmemS', hstkS', hrcS', hag2⟩ :=
      scanU8Ws_concrete_equiv hwf (Array.getElem_mem_toList hfn') rfl
        hchkU ha0Pc hflr0.1 href0 hexec hbds
    obtain ⟨hexEq, hfEq⟩ := Prod.mk.inj (Option.some.inj (hfr1.symm.trans hfr2))
    rw [hfEq] at hflr'
    exact ⟨k, s', hkPos, hrunK, hexEq ▸ hpcS', hstkS', hrcS', hmemS'.symm ▸ href0,
      hflr'.of_af_agree hag2.2.1 (by rw [hexEq]; simpa [fnLiveRow, hliveTab] using hag2.2.2.2)⟩
  | u8WsRot dWs =>
    dsimp only [execScanKernelHi] at hrun; dsimp only [ScanKernelDesc.headerOff] at hchkU hpcHdr
    have hns := bankCfg_numSlots_le hm hp hfn' huniqHdr
    obtain ⟨pcEnd, hiEnd, hpcEnd, hrel, hag⟩ :=
      checkScanU8WsRotAt_sound hwf (Array.getElem_mem_toList hfn') rfl hchkU
        hs.hmem hs.hhi hns hs.hbank hpcHdr hrun
    have hmemEx := execScanU8WsRotHi_exit_mem hrun
    have hexMem : exitOff ∈ (StdKernelDesc.scan (.u8WsRot dWs)).exitOffs := by
      rcases hmemEx with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨hexFn, hexCode, huniqExit⟩ := checkStdExits_mem hexits hexMem
    exact packStepSpec_of_packedStepRel_liveAgree hchk hfn' hexFn hexCode huniqExit
      hpcEnd hrel (by simpa [fnLiveRow, hliveTab] using hag)
  | u8Dec dDec =>
    dsimp only [execScanKernelHi] at hrun; dsimp only [ScanKernelDesc.headerOff] at hchkU
    have hexNd := checkStdExits_mem hexits (ex := dDec.nonDigOff) List.mem_cons_self
    have hexOv := checkStdExits_mem hexits (ex := dDec.ovfOff)
      (List.mem_cons_of_mem _ List.mem_cons_self)
    have hexEo := checkStdExits_mem hexits (ex := dDec.eofOff)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hNdSz : (fnLiveRow P fnIdx dDec.nonDigOff).size = (P.fns[fnIdx]'hfn').numSlots.toNat :=
      hg.row_sz hfn' hexNd.1
    have hOvSz : (fnLiveRow P fnIdx dDec.ovfOff).size = (P.fns[fnIdx]'hfn').numSlots.toNat :=
      hg.row_sz hfn' hexOv.1
    have hEoSz : (fnLiveRow P fnIdx dDec.eofOff).size = (P.fns[fnIdx]'hfn').numSlots.toNat :=
      hg.row_sz hfn' hexEo.1
    have hmemEx := execScanU8DecHi_exit_mem hrun
    have hexFn : exitOff < (P.fns[fnIdx]'hfn').codeLen.toNat := by
      rcases hmemEx with rfl | rfl | rfl; exact hexNd.1; exact hexOv.1; exact hexEo.1
    have hexCode : (P.fns[fnIdx]'hfn').entry.toNat + exitOff < P.code.size := by
      rcases hmemEx with rfl | rfl | rfl; exact hexNd.2.1; exact hexOv.2.1; exact hexEo.2.1
    refine packStepSpec_of_avm_liveRel hchk hp h64Eq hwf hfn' hpcHdr hexFn hexCode
      huniqHdr rfl fun a0 ha0Pc hflr0 href0 htot0 => ?_
    obtain ⟨f', hfr1, hbds, _, hflr'⟩ := execScanU8DecHi_refines_frame
      (liveIn := fnLiveTable P fnIdx) hs.hhi hflr0 hbS
      (by dsimp only [ScanKernelDesc.headerOff] at hlS; simpa [fnLiveRow, hliveTab] using hlS)
      (by simpa [hliveTab] using hsubS) hNdSz hOvSz hEoSz hrun
    have hle_end : AVM.frameGet a0.frame dDec.sP ≤ AVM.frameGet a0.frame dDec.sEnd ∧
        (AVM.frameGet a0.frame dDec.sEnd).toNat ≤ mem.size := by
      have hmemLt : mem.size < USize.size := hs.hmem
      unfold checkScanU8DecBounds at hbds
      simp only [hmemLt, ↓reduceDIte, Bool.and_eq_true] at hbds
      have husz : USize.size ≤ 2 ^ 64 := USize.size_le
      have hszNat : mem.size.toUInt64.toNat = mem.size := by
        rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨?_, by rw [← hszNat]; exact decide_eq_true_eq.mp hbds.2⟩
      cases hr : dDec.isRotated <;> simp only [hr, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq] at hbds
      · exact hbds.1
      · exact UInt64.le_of_lt hbds.1
    obtain ⟨r, hr⟩ := scanU8DecLoopMem64_isSome (AVM.frameGet a0.frame dDec.sEnd) dDec.lim
      mem.size hs.hmem a0.mem htot0 hle_end.2
      ((AVM.frameGet a0.frame dDec.sEnd).toNat - (AVM.frameGet a0.frame dDec.sP).toNat)
      (AVM.frameGet a0.frame dDec.sP) (AVM.frameGet a0.frame dDec.sVal)
      (AVM.frameGet a0.frame dDec.sC) (AVM.frameGet a0.frame dDec.sD)
      rfl hle_end.1
    have hexec : ∃ sExec, execScanU8DecAVM dDec (P.fns[fnIdx]'hfn').entry.toNat a0 =
      some sExec := by
      unfold execScanU8DecAVM; dsimp only; rw [hr]; exact ⟨_, rfl⟩
    obtain ⟨sExec, hexec⟩ := hexec
    obtain ⟨k, s', exitOff2, hkPos, hrunK, hfr2, hpcS', hmemS', hstkS', hrcS', hag2⟩ :=
      scanU8Dec_concrete_equiv hwf (Array.getElem_mem_toList hfn') rfl
        hchkU ha0Pc hflr0.1 href0 hexec hbds
    obtain ⟨hexEq, hfEq⟩ := Prod.mk.inj (Option.some.inj (hfr1.symm.trans hfr2))
    rw [hfEq] at hflr'
    exact ⟨k, s', hkPos, hrunK, hexEq ▸ hpcS', hstkS', hrcS', hmemS'.symm ▸ href0,
      hflr'.of_af_agree hag2.2.1 (by rw [hexEq]; simpa [fnLiveRow, hliveTab] using hag2.2.2.2)⟩
  | u32OrEq dOr =>
    dsimp only [execScanKernelHi] at hrun; dsimp only [ScanKernelDesc.headerOff] at hchkU hpcHdr
    have hns := bankCfg_numSlots_le hm hp hfn' huniqHdr
    obtain ⟨pcEnd, hiEnd, hpcEnd, hrel, hag⟩ :=
      checkScanU32OrEqAt_sound hwf (Array.getElem_mem_toList hfn') rfl hchkU
        hs.hmem hs.hhi hns hs.hbank hpcHdr hrun
    have hmemEx := execScanU32OrEqHi_exit_mem hrun
    have hexMem : exitOff ∈ (StdKernelDesc.scan (.u32OrEq dOr)).exitOffs := by
      rw [hmemEx]; exact List.mem_cons_self
    obtain ⟨hexFn, hexCode, huniqExit⟩ := checkStdExits_mem hexits hexMem
    exact packStepSpec_of_packedStepRel_liveAgree hchk hfn' hexFn hexCode huniqExit
      hpcEnd hrel (by simpa [fnLiveRow, hliveTab] using hag)
  | u32ShlEq dSh =>
    dsimp only [execScanKernelHi] at hrun; dsimp only [ScanKernelDesc.headerOff] at hchkU hpcHdr
    have hns := bankCfg_numSlots_le hm hp hfn' huniqHdr
    obtain ⟨pcEnd, hiEnd, hpcEnd, hrel, hag⟩ :=
      checkScanU32ShlEqAt_sound hwf (Array.getElem_mem_toList hfn') rfl hchkU
        hs.hmem hs.hhi hns hs.hbank hpcHdr hrun
    have hmemEx := execScanU32ShlEqHi_exit_mem hrun
    have hexMem : exitOff ∈ (StdKernelDesc.scan (.u32ShlEq dSh)).exitOffs := by
      rcases hmemEx with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨hexFn, hexCode, huniqExit⟩ := checkStdExits_mem hexits hexMem
    exact packStepSpec_of_packedStepRel_liveAgree hchk hfn' hexFn hexCode huniqExit
      hpcEnd hrel (by simpa [fnLiveRow, hliveTab] using hag)

/-- Soundness of unified opcode `130` (`stepPackLimbStd`) under `PackStepSpec` (`<= std3`). -/
public theorem stepPackLimbStd_sound (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size)
    (hOp : pb0 w hf = stdKernelOpcode) :
    PackStepSpec P pcByte hi mem bank
      (stepPackLimbStd P pp hchk env henv w hw pcByte hi mem bank hp hf hOp) := by
  have hm := (checkPacked_sound hchk).1
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hpcB : pcByte = (pcByte >>> 3) * 8 := packHaltsByte_pcByte hm hp
  have hs := packHaltsByte_bankSafe hm hp
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hcoldSpec : ∀ (hfns' : env.fns = P.fns) (hct' : env.callTables = P.callTables)
      (hfsb' : env.fnStackBytes = P.fnStackBytes) (hro' : env.roBase = P.roBase)
      (hmem' : mem.size < USize.size)
      (hhi' : hi.size < USize.size) (hbank' : CallBankOk bank)
      (hidx' : (pimm w pcByte hf hz).toNat < env.cold.size)
      (hsafe' : VM.InstrSafe P ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
        (env.cold[(pimm w pcByte hf hz).toNat]'hidx')),
      PackStepSpec P pcByte hi mem bank
        (stepPackCold P env hfns' hct' hfsb' hro' (pcByte >>> 3) hi mem bank hmem' hhi' hbank'
          (pimm w pcByte hf hz) hidx' hsafe') := by
    intro hfns' hct' hfsb' hro' hmem' hhi' hbank' hidx' hsafe'
    refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
    have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
    subst hpcSame
    have hdec : decodeWord w env.consts env.cold pcByte hf hz =
        some (P.code.uget (pcByte >>> 3) hc.hpc) := by
      subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcB hf hOp rfl
    exact ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc,
      stepPackCold_eq_bankOutToByte hfns' hct' hfsb' hro' hc hidx'
        (decodeWord_stdKernel_ins hOp hdec) _,
      PackedStepRel.one hc _ rfl⟩
  unfold stepPackLimbStd
  dsimp only
  have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
  have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = stdKernelOpcode := by
    subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
  have hstd := checkPacked_stdKernel_sound hchk hs.hpc hOp'
  let kIdxU := (pfn23 w pcByte hf hz).toUSize
  have hkIdxEq : kIdxU.toNat =
      (pfn23 pp.words ((pcByte >>> 3) * 8) hf' (checkMeta_words_lt hm)).toNat := by
    subst hw
    simp only [kIdxU, UInt16.toNat_toUSize, pfn23_off_eq hpcB hf hf' (checkMeta_words_lt hm)]
  obtain ⟨hk, _, hfn, hword, _⟩ := hstd
  let ent := env.stdKernels.uget kIdxU (by subst henv; rw [hkIdxEq]; exact hk)
  have hentEq : ent =
      pp.stdKernels[(pfn23 pp.words ((pcByte >>> 3) * 8) hf'
        (checkMeta_words_lt hm)).toNat]'hk := by
    subst henv; simp only [ent, Array.uget, hkIdxEq, mkPackEnv]
  let fnIdx := ent.fnIdx.toNat
  have hfn' : fnIdx < P.fns.size := by dsimp only [fnIdx]; rw [hentEq]; exact hfn
  have hfnEq : env.fns.uget ent.fnIdx.toUSize (by rw [hfns, UInt32.toNat_toUSize]; exact hfn') =
      P.fns[fnIdx]'hfn' :=
    array_uget_congr_arr hfns ent.fnIdx.toUSize fnIdx (UInt32.toNat_toUSize ent.fnIdx) _ hfn'
  have hword' : checkStdKernelWord P fnIdx (P.fns[fnIdx]'hfn')
      (pcByte >>> 3).toNat ent.desc = true := by
    simpa only [fnIdx, hentEq] using hword
  have hliveTab : fnLiveTable P fnIdx =
      (computeLiveHintsBits P.fns (P.fns[fnIdx]'hfn')
        (extractSlice P.code (P.fns[fnIdx]'hfn'))).map
        (bitsToRow (P.fns[fnIdx]'hfn').numSlots.toNat) := fnLiveTable_eq_bits hfn'
  split
  rotate_left
  · next hi' mem' hrun =>
    obtain ⟨rfl, rfl⟩ := execStdKernelHi_fallback_eq hrun
    exact hcoldSpec _ _ _ _ _ _ _ _ _
  · next exitOff hi' mem' hrun =>
    cases hdesc : ent.desc with
    | mem d =>
      rw [hdesc] at hword' hrun; unfold execStdKernelHi at hrun; dsimp only at hrun
      obtain ⟨hwf, _, hpcHdr, huniqHdr, hexFn, hexCode, huniqExit, hchkM⟩ :=
        checkStdKernelWord_mem hword'
      cases hsub : execMemKernelHi d hi mem hs.hhi with
      | fallback _ _ => rw [hsub] at hrun; cases hrun
      | ok _ hi0 mem0 =>
        rw [hsub] at hrun; simp only [KernelLinOut.ok.injEq] at hrun
        obtain ⟨rfl, rfl, rfl⟩ := hrun
        rw [hfnEq]
        have hns := bankCfg_numSlots_le hm hp hfn' huniqHdr
        obtain ⟨pcEnd, hiEnd, hpcEnd, hrel, hag, _, _, _⟩ :=
          checkMemKernelAt_packedStepRel_sound (c := ⟨pcByte >>> 3, hi, mem, bank⟩)
            hwf (prog_fn_bound hwf hfn') rfl hchkM hpcHdr hns hs.hbank hsub
        exact packStepSpec_of_packedStepRel_liveAgree hchk hfn' hexFn hexCode huniqExit
          hpcEnd hrel (by simpa [fnLiveRow, hliveTab] using hag)
    | leb128 d =>
      rw [hdesc] at hword' hrun; unfold execStdKernelHi at hrun; dsimp only at hrun
      obtain ⟨hwf, _, hpcHdr, huniqHdr, hexits, hchkL⟩ := checkStdKernelWord_leb128 hword'
      cases hlin : execLeb128KernelHiLin d hi mem hs.hhi with
      | fallback _ _ => rw [hlin] at hrun; cases hrun
      | ok ex hi0 mem0 =>
        rw [hlin] at hrun; simp only [KernelLinOut.ok.injEq] at hrun
        obtain ⟨rfl, rfl, rfl⟩ := hrun
        obtain ⟨rfl, hsub⟩ := execLeb128KernelHiLin_ok hlin
        rw [hfnEq]
        have hns := bankCfg_numSlots_le hm hp hfn' huniqHdr
        obtain ⟨pcEnd, hiEnd, hpcEnd, hrel, hag, _, _⟩ :=
          checkLeb128KernelAt_packedStepRel_sound (c := ⟨pcByte >>> 3, hi, mem0, bank⟩)
            hwf (prog_fn_bound hwf hfn') rfl hchkL hpcHdr hns hs.hbank hsub
        have hexMem : d.exitOff ex ∈ [d.doneOff, d.failOff] := by
          cases ex
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
        obtain ⟨hexFn, hexCode, huniqExit⟩ := checkStdExits_mem hexits hexMem
        exact packStepSpec_of_packedStepRel_liveAgree hchk hfn' hexFn hexCode huniqExit
          hpcEnd hrel (by simpa [fnLiveRow, hliveTab] using hag)
    | memBit d =>
      rw [hdesc] at hword' hrun; unfold execStdKernelHi at hrun; dsimp only at hrun
      obtain ⟨hwf, _, hpcHdr, huniqHdr, hexits, hchkB⟩ := checkStdKernelWord_memBit hword'
      cases hsub : execMemBitKernelHi d hi mem hs.hhi with
      | fallback _ _ => rw [hsub] at hrun; cases hrun
      | ok ex hi0 mem0 =>
        rw [hsub] at hrun; simp only [KernelLinOut.ok.injEq] at hrun
        obtain ⟨rfl, rfl, rfl⟩ := hrun
        rw [hfnEq]
        have hns := bankCfg_numSlots_le hm hp hfn' huniqHdr
        obtain ⟨pcEnd, hiEnd, hpcEnd, hrel, hag, _, _, _⟩ :=
          checkMemBitKernelAt_packedStepRel_sound (c := ⟨pcByte >>> 3, hi, mem, bank⟩)
            hwf (prog_fn_bound hwf hfn') rfl hchkB hpcHdr hns hs.hbank hsub
        have hexMem : d.targetOff ex ∈ (StdKernelDesc.memBit d).exitOffs := by
          dsimp (config := { zeta := false }) only [MemBitKernelDesc.targetOff,
            StdKernelDesc.exitOffs]
          cases ex <;> cases d.op <;>
            first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ List.mem_cons_self
        obtain ⟨hexFn, hexCode, huniqExit⟩ := checkStdExits_mem hexits hexMem
        exact packStepSpec_of_packedStepRel_liveAgree hchk hfn' hexFn hexCode huniqExit
          hpcEnd hrel (by simpa [fnLiveRow, hliveTab] using hag)
    | limbAdd d =>
      rw [hdesc] at hword' hrun; unfold execStdKernelHi at hrun; dsimp only at hrun
      obtain ⟨hwf, hcl, hpcHdr, huniqHdr, hexFn, hexCode, _, hchkA, hbA, hlA, hsubA⟩ :=
        checkStdKernelWord_limbAdd hword'
      by_cases h64 : (System.Platform.numBits == 64) = true
      · simp only [h64, ↓reduceIte] at hrun
        have h64Eq : System.Platform.numBits = 64 := beq_iff_eq.mp h64
        cases hsub : execLimbAddHi d hi mem hs.hhi with
        | fallback _ _ => rw [hsub] at hrun; cases hrun
        | ok _ hi0 mem0 =>
          rw [hsub] at hrun; simp only [KernelLinOut.ok.injEq] at hrun
          obtain ⟨rfl, rfl, rfl⟩ := hrun
          rw [hfnEq]
          have hg : ProgLiveGate P :=
            ⟨hwf, hcl, (checkMeta_progLiveGate hm).2.2⟩
          have hexRowSz :
              (fnLiveRow P fnIdx d.exitOff).size = (P.fns[fnIdx]'hfn').numSlots.toNat :=
            hg.row_sz hfn' hexFn
          have hmemSz' : mem0.size = mem.size := execLimbAddHi_mem_size hsub
          refine packStepSpec_of_avm_liveRel hchk hp h64Eq hwf hfn' hpcHdr hexFn hexCode
            huniqHdr hmemSz' fun a0 ha0Pc hflr0 href0 htot0 => ?_
          obtain ⟨f', hfr, hbds, hflr'⟩ := limbAddHi_refines_frame_live hs.hhi hflr0 hbA
            (by simpa [fnLiveRow, hliveTab] using hlA) hexRowSz
            (by simpa [fnLiveRow, hliveTab] using hsubA) hsub
          obtain ⟨sExec, hexec⟩ :=
            execLimbAddAVM_isSome (fnEntry := (P.fns[fnIdx]'hfn').entry.toNat)
              hs.hmem htot0 hbds
          obtain ⟨k, s', mem2, hkPos, hrunK, hfr2, hpcS', hstkS', hrcS', _, href2, hag2⟩ :=
            limbAdd_concrete_equiv hwf (Array.getElem_mem_toList hfn') rfl hchkA ha0Pc hflr0.1
              href0 hexec hbds
          have hpairEq : (f', mem0) = (sExec.frame, mem2) := Option.some.inj (hfr.symm.trans hfr2)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpairEq
          exact ⟨k, s', hkPos, hrunK, hpcS', hstkS', hrcS', href2,
            hflr'.of_af_agree hag2.2.1 (by simpa [fnLiveRow, hliveTab] using hag2.2.2.2)⟩
      · simp only [h64, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun
    | scan d =>
      rw [hdesc] at hword' hrun; unfold execStdKernelHi at hrun; dsimp only at hrun
      by_cases h64 : (System.Platform.numBits == 64) = true
      · simp only [h64, ↓reduceIte] at hrun
        obtain ⟨rfl, hsub⟩ := execScanKernelHiLin_ok hrun
        rw [hfnEq]
        exact stepPackScan_sound hchk hp hfn' hword' (beq_iff_eq.mp h64) hsub
      · simp only [h64, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun
    | indirectScan d =>
      rw [hdesc] at hword' hrun; unfold execStdKernelHi at hrun; dsimp only at hrun
      obtain ⟨hwf, _, hpcHdr, huniqHdr, hexits, hchkI⟩ :=
        checkStdKernelWord_indirectScan hword'
      rw [hfnEq]
      have hns := bankCfg_numSlots_le hm hp hfn' huniqHdr
      obtain ⟨pcEnd, hiEnd, hpcEnd, hrel, hag⟩ :=
        checkIndirectScanAt_sound hwf (Array.getElem_mem_toList hfn') rfl hchkI
          hs.hmem hs.hhi hns hs.hbank hpcHdr hrun
      obtain ⟨hexFn, hexCode, huniqExit⟩ :=
        checkStdExits_mem hexits (execIndirectScanHi_exit_mem hrun)
      exact packStepSpec_of_packedStepRel_liveAgree hchk hfn' hexFn hexCode huniqExit
        hpcEnd hrel (by simpa [fnLiveRow, hliveTab] using hag)
    | sortShift d =>
      rw [hdesc] at hword' hrun; unfold execStdKernelHi at hrun; dsimp only at hrun
      obtain ⟨hwf, _, hpcHdr, huniqHdr, hexFn, hexCode, huniqExit, hchkSS⟩ :=
        checkStdKernelWord_sortShift hword'
      cases hsub : execSortShiftHi d hi mem hs.hhi with
      | fallback _ _ => rw [hsub] at hrun; cases hrun
      | ok _ hi0 mem0 =>
        rw [hsub] at hrun; simp only [KernelLinOut.ok.injEq] at hrun
        obtain ⟨rfl, rfl, rfl⟩ := hrun
        rw [hfnEq]
        have hns := bankCfg_numSlots_le hm hp hfn' huniqHdr
        obtain ⟨pcEnd, hiEnd, hpcEnd, hrel, _, hag⟩ :=
          sortShift_concrete_equiv hwf (Array.getElem_mem_toList hfn') rfl hchkSS
            hs.hmem hs.hhi hs.hbank hns hpcHdr hsub
        exact packStepSpec_of_packedStepRel_liveAgree hchk hfn' hexFn hexCode huniqExit
          hpcEnd hrel (by simpa [fnLiveRow, hliveTab] using hag)
    | addMul d =>
      rw [hdesc] at hword' hrun
      rw [execStdKernelHi_addMul_eq] at hrun
      obtain ⟨hwf, _, hpcHdr, huniqHdr, hexFn, hexCode, huniqExit, hchkAM⟩ :=
        checkStdKernelWord_addMul hword'
      cases hsub : execAddMulHi d hi mem hs.hhi with
      | none => rw [hsub] at hrun; cases hrun
      | some p =>
        rcases p with ⟨hi0, mem0⟩
        rw [hsub] at hrun; simp only [KernelLinOut.ok.injEq] at hrun
        obtain ⟨rfl, rfl, rfl⟩ := hrun
        rw [hfnEq]
        have hns := bankCfg_numSlots_le hm hp hfn' huniqHdr
        obtain ⟨pcEnd, hiEnd, hpcEnd, hrel, hag⟩ :=
          checkAddMulAt_packedStepRel_sound (c := ⟨pcByte >>> 3, hi, mem, bank⟩)
            hwf (Array.getElem_mem_toList hfn') rfl hchkAM hs.hmem hs.hhi hns hs.hbank
            hpcHdr hsub
        exact packStepSpec_of_packedStepRel_liveAgree hchk hfn' hexFn hexCode huniqExit
          hpcEnd hrel (by simpa [fnLiveRow, hliveTab] using hag)
    | memSoa d =>
      rw [hdesc] at hword' hrun; unfold execStdKernelHi at hrun; dsimp only at hrun
      obtain ⟨hwf, _, hpcHdr, huniqHdr, hexFn, hexCode, huniqExit, hchkS⟩ :=
        checkStdKernelWord_memSoa hword'
      cases hsub : execMemSoaHi d hi mem hs.hhi with
      | fallback _ _ => rw [hsub] at hrun; cases hrun
      | ok _ hi0 mem0 =>
        rw [hsub] at hrun; simp only [KernelLinOut.ok.injEq] at hrun
        obtain ⟨rfl, rfl, rfl⟩ := hrun
        rw [hfnEq]
        have hns := bankCfg_numSlots_le hm hp hfn' huniqHdr
        obtain ⟨pcEnd, hiEnd, hpcEnd, hrel, hag, _, _, _⟩ :=
          checkMemSoaAt_packedStepRel_sound (c := ⟨pcByte >>> 3, hi, mem, bank⟩)
            hwf (prog_fn_bound hwf hfn') rfl hchkS hpcHdr hns hs.hbank hsub
        exact packStepSpec_of_packedStepRel_liveAgree hchk hfn' hexFn hexCode huniqExit
          hpcEnd hrel (by simpa [fnLiveRow, hliveTab] using hag)
    | float64 _ =>
      rw [hdesc] at hrun; unfold execStdKernelHi at hrun; dsimp only at hrun; cases hrun

end LeanQbe.T.FastInterp
