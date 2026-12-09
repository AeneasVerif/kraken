/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.ScanKernel

/-!
# Linear Flat-Frame Executor for `ScanKernel` (`LeanQbe.T.FastInterp.ScanKernelLin`)

Zero-COW linear `KernelLinOut` flat-`ByteArray` executors (`execScanKernelHiLin`) and their
equivalence proofs split out of `ScanKernel.lean` to keep both modules well below the 2,500 LOC
hygiene limit.
-/

namespace LeanQbe.T.FastInterp

@[expose] public section

@[inline] def scanOptSlotOk (s? : @& Option Slot) (sz : Nat) : Bool :=
  match s? with
  | none => true
  | some s => s.toNat * 8 + 7 < sz

@[inline] def scanFrameSetOptLin (sz : Nat) (hlim : sz < USize.size) (hi : ByteArray)
    (hsz : hi.size = sz) (s? : @& Option Slot) (v : UInt64) (hok : scanOptSlotOk s? sz = true) :
    { out : ByteArray // out.size = sz } :=
  match hs? : s? with
  | none => ⟨hi, hsz⟩
  | some s =>
    have hs : s.toNat * 8 + 7 < sz := by
      simpa [scanOptSlotOk, hs?, decide_eq_true_eq] using hok
    frameSetSzHi sz hlim hi hsz s v hs

private theorem scanFrameSetOptLin_eq {sz : Nat} {hlim : sz < USize.size} {hi : ByteArray}
    {hsz : hi.size = sz} {s? : Option Slot} {v : UInt64}
    (hok : scanOptSlotOk s? sz = true) :
    frameSetOptHi hi s? v (hsz ▸ hlim) = some (scanFrameSetOptLin sz hlim hi hsz s? v hok).1 := by
  cases s? with
  | none => rfl
  | some s =>
    have h1 : s.toNat * 8 + 7 < sz := by simpa [scanOptSlotOk, decide_eq_true_eq] using hok
    have hs : s.toNat * 8 + 7 < hi.size := by omega
    dsimp only [frameSetOptHi, scanFrameSetOptLin, frameSetSzHi]
    simp only [hs, ↓reduceDIte]

private theorem scanU8WsOpt_none_eq {sz : Nat} {hi : ByteArray} {hsz : hi.size = sz}
    {hhi : hi.size < USize.size} {s? : Option Slot} {v : UInt64}
    (hbad : scanOptSlotOk s? sz = false) :
    frameSetOptHi hi s? v hhi = none := by
  cases s? with | none => cases hbad | some s =>
    have h1 : ¬(s.toNat * 8 + 7 < sz) := by simpa [scanOptSlotOk, decide_eq_true_eq] using hbad
    have hnb : ¬(s.toNat * 8 + 7 < hi.size) := by omega
    simp [frameSetOptHi, hnb]

private theorem scan_dec_lt {a b : UInt64} (h : a < b) :
    b.toNat - (a + 1).toNat < b.toNat - a.toNat := by
  have h1 : a.toNat < b.toNat := h
  have hno : a.toNat + 1 < 2 ^ 64 := by have := b.toNat_lt; omega
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hno]; omega

/-- Linear tail-recursive `scanU64AndNz` executor writing `hi` cleanly with 0 tuple allocs. -/
def scanU64AndNzCoreLin (desc : @& ScanU64AndNzDesc) (base mask lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : base.toNat + lim.toNat * 8 ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsIdx : desc.sIdx.toNat * 8 + 7 < sz)
    (hsVal : desc.sVal.toNat * 8 + 7 < sz) (hi : ByteArray) (hhiSz : hi.size = sz)
    (i : UInt64) : KernelLinOut Nat :=
  if hlt : i < lim then
    let addr := scanU64Addr base i
    let w := ld8 mem addr.toUSize (scanRange8_addr_ok hfit hsz hlt) hsz
    let v := w &&& mask
    if v != 0 then
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sIdx i hsIdx
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal v hsVal
      .ok desc.foundOff r2.1 mem
    else
      scanU64AndNzCoreLin desc base mask lim mem hsz hfit sz hlim hsIdx hsVal hi hhiSz
        (i + 1)
  else
    let r1 := frameSetSzHi sz hlim hi hhiSz desc.sIdx i hsIdx
    let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal 0 hsVal
    .ok desc.exitOff r2.1 mem
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt

private theorem scanU64AndNzCoreLin_eq (desc : ScanU64AndNzDesc) (base mask lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : base.toNat + lim.toNat * 8 ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsIdx : desc.sIdx.toNat * 8 + 7 < sz)
    (hsVal : desc.sVal.toNat * 8 + 7 < sz) (hi : ByteArray) (hhiSz : hi.size = sz)
    (i : UInt64) :
    scanU64AndNzCoreLin desc base mask lim mem hsz hfit sz hlim hsIdx hsVal hi hhiSz i =
      let (found, iF, vF) := scanU64AndNzCore base mask lim mem hsz hfit i
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sIdx iF hsIdx
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal vF hsVal
      .ok (if found then desc.foundOff else desc.exitOff) r2.1 mem := by
  unfold scanU64AndNzCoreLin; rw [scanU64AndNzCore_eq_unfold]
  by_cases hlt : i < lim <;> simp only [hlt, ↓reduceDIte]
  · by_cases hv : ((ld8 mem (scanU64Addr base i).toUSize (scanRange8_addr_ok hfit hsz hlt) hsz &&&
        mask) != 0) = true <;>
      simp only [hv, ↓reduceIte, Bool.false_eq_true]
    exact scanU64AndNzCoreLin_eq desc base mask lim mem hsz hfit sz hlim hsIdx hsVal hi
      hhiSz (i + 1)
  · rfl
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt

@[inline] def execScanU64HiLin (desc : @& ScanU64AndNzDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsIdx : desc.sIdx.toNat * 8 + 7 < sz then
    if hsLim : desc.sLim.toNat * 8 + 7 < sz then
      if hsBase : desc.sBase.toNat * 8 + 7 < sz then
        if hsMask : desc.sMask.toNat * 8 + 7 < sz then
          if hsVal : desc.sVal.toNat * 8 + 7 < sz then
            let i0 := Frame.get hi desc.sIdx hsIdx hhi
            let lim := Frame.get hi desc.sLim hsLim hhi
            let base := Frame.get hi desc.sBase hsBase hhi
            let mask := Frame.get hi desc.sMask hsMask hhi
            if hchk : checkScanU64Bounds desc.idx32 i0 lim base mem then
              have hsz : mem.size < USize.size := by
                by_cases h : mem.size < USize.size; exact h
                simp [checkScanU64Bounds, h] at hchk
              have hparts : scanIdxNoWrapB desc.idx32 i0 lim = true ∧
                  scanAddr8OkU64 mem.size.toUInt64 (scanU64Addr base i0) = true ∧
                  scanRange8OkU64 mem.size.toUInt64 (i0 + 1) lim base = true := by
                simpa [checkScanU64Bounds, hsz, Bool.and_eq_true, and_assoc] using hchk
              let addr0 := scanU64Addr base i0
              let w0 := ld8 mem addr0.toUSize (scanAddr8OkU64_lt hsz hparts.2.1) hsz
              let v0 := w0 &&& mask
              if v0 != 0 then
                let r1 := frameSetSzHi sz hhi hi rfl desc.sIdx i0 hsIdx
                let r2 := frameSetSzHi sz hhi r1.1 r1.2 desc.sVal v0 hsVal
                .ok desc.foundOff r2.1 mem
              else
                let i1 := i0 + 1
                if hlt : i1 < lim then
                  have hfit : base.toNat + lim.toNat * 8 ≤ mem.size := by
                    have hok := hparts.2.2
                    have hltD : decide (i0 + 1 < lim) = true := decide_eq_true hlt
                    unfold scanRange8OkU64 at hok
                    simp only [hltD, Bool.not_true, Bool.false_or, Bool.and_eq_true,
                      decide_eq_true_eq] at hok
                    have husz : USize.size ≤ 2 ^ 64 := USize.size_le
                    have hszNat : mem.size.toUInt64.toNat = mem.size := by
                      rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                    have hbNat : base.toNat ≤ mem.size.toUInt64.toNat := hok.1
                    have hsub : (mem.size.toUInt64 - base).toNat = mem.size - base.toNat := by
                      rw [UInt64.toNat_sub_of_le _ _ hok.1, hszNat]
                    have hshr : ((mem.size.toUInt64 - base) >>> 3).toNat =
                        (mem.size - base.toNat) / 8 := by
                      have hm : UInt64.toNat 3 % 64 = 3 := by decide
                      rw [UInt64.toNat_shiftRight, hm, hsub]; simp [Nat.shiftRight_eq_div_pow]
                    have hhiNat : lim.toNat ≤ ((mem.size.toUInt64 - base) >>> 3).toNat := hok.2
                    omega
                  scanU64AndNzCoreLin desc base mask lim mem hsz hfit sz hhi hsIdx hsVal hi
                    rfl i1
                else
                  let r1 := frameSetSzHi sz hhi hi rfl desc.sIdx i1 hsIdx
                  let r2 := frameSetSzHi sz hhi r1.1 r1.2 desc.sVal 0 hsVal
                  .ok desc.exitOff r2.1 mem
            else .fallback hi mem
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

private theorem execScanU64HiLin_match (desc : ScanU64AndNzDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU64HiLin desc hi mem hhi =
      match execScanU64Hi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  unfold execScanU64HiLin execScanU64Hi scanU64AndNz
  by_cases hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size
  · simp only [dite_eq_left hsIdx]
    by_cases hsLim : desc.sLim.toNat * 8 + 7 < hi.size
    · simp only [dite_eq_left hsLim]
      by_cases hsBase : desc.sBase.toNat * 8 + 7 < hi.size
      · simp only [dite_eq_left hsBase]
        by_cases hsMask : desc.sMask.toNat * 8 + 7 < hi.size
        · simp only [dite_eq_left hsMask]
          by_cases hsVal : desc.sVal.toNat * 8 + 7 < hi.size
          · simp only [dite_eq_left hsVal]
            by_cases hchk : checkScanU64Bounds desc.idx32 (Frame.get hi desc.sIdx hsIdx hhi)
                (Frame.get hi desc.sLim hsLim hhi) (Frame.get hi desc.sBase hsBase hhi) mem = true
            · simp only [dite_eq_left hchk, frameSetSzHi]
              split
              · rfl
              · by_cases hlt : Frame.get hi desc.sIdx hsIdx hhi + 1 <
                    Frame.get hi desc.sLim hsLim hhi
                · simp only [dite_eq_left hlt]; rw [scanU64AndNzCoreLin_eq]; rfl
                · simp only [dite_eq_right hlt, ↓reduceIte, Bool.false_eq_true]
            · simp only [dite_eq_right hchk]
          · simp only [dite_eq_right hsVal]
        · simp only [dite_eq_right hsMask]
      · simp only [dite_eq_right hsBase]
    · simp only [dite_eq_right hsLim]
  · simp only [dite_eq_right hsIdx]

/-- Linear tail-recursive `scanU8SkipWs` writing `hi` cleanly without tuple/Option boxes. -/
def scanU8SkipWsCoreLin (desc : @& ScanU8WsDesc) (pEnd : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsP : desc.sP.toNat * 8 + 7 < sz)
    (hOkC : scanOptSlotOk desc.sC? sz = true) (hOkP1 : scanOptSlotOk desc.sP1? sz = true)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p lastC lastP1 : UInt64) : KernelLinOut Nat :=
  if hlt : p < pEnd then
    let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)
    let p1 := p + 1
    if isAsciiWs c then
      scanU8SkipWsCoreLin desc pEnd mem hsz hend sz hlim hsP hOkC hOkP1 hi hhiSz p1 c p1
    else
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? c hOkC
      let r3 := scanFrameSetOptLin sz hlim r2.1 r2.2 desc.sP1? p1 hOkP1
      .ok desc.nonWsOff r3.1 mem
  else
    let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
    let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? lastC hOkC
    let r3 := scanFrameSetOptLin sz hlim r2.1 r2.2 desc.sP1? lastP1 hOkP1
    .ok desc.eofOff r3.1 mem
termination_by pEnd.toNat - p.toNat
decreasing_by
  have hltNat : p.toNat < pEnd.toNat := hlt
  have hno : p.toNat + 1 < 2 ^ 64 := by have := pEnd.toNat_lt; omega
  have hstep : (p + 1).toNat = p.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  omega

private theorem scanU8SkipWsCoreLin_eq (desc : ScanU8WsDesc) (pEnd : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsP : desc.sP.toNat * 8 + 7 < sz)
    (hOkC : scanOptSlotOk desc.sC? sz = true) (hOkP1 : scanOptSlotOk desc.sP1? sz = true)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p lastC lastP1 : UInt64) :
    scanU8SkipWsCoreLin desc pEnd mem hsz hend sz hlim hsP hOkC hOkP1 hi hhiSz
        p lastC lastP1 =
      let (isEof, pF, cF, p1F) := scanU8SkipWsCore pEnd mem hsz hend p lastC lastP1
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? cF hOkC
      let r3 := scanFrameSetOptLin sz hlim r2.1 r2.2 desc.sP1? p1F hOkP1
      .ok (if isEof then desc.eofOff else desc.nonWsOff) r3.1 mem := by
  unfold scanU8SkipWsCoreLin; rw [scanU8SkipWsCore_eq_unfold]
  by_cases hlt : p < pEnd <;> simp only [hlt, ↓reduceDIte]
  · by_cases hws : isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) = true <;>
      simp only [hws, ↓reduceIte, Bool.false_eq_true]
    exact scanU8SkipWsCoreLin_eq desc pEnd mem hsz hend sz hlim hsP hOkC hOkP1 hi hhiSz
      (p + 1) (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) (p + 1)
  · rfl
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt

@[inline] def execScanU8WsHiLin (desc : @& ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsP : desc.sP.toNat * 8 + 7 < sz then
    if hsEnd : desc.sEnd.toNat * 8 + 7 < sz then
      if hOkC : scanOptSlotOk desc.sC? sz then
        if hOkP1 : scanOptSlotOk desc.sP1? sz then
          let c0 : UInt64 := match hcs : desc.sC? with
            | none => 0
            | some s =>
              have hs : s.toNat * 8 + 7 < sz := by
                simpa [scanOptSlotOk, hcs, decide_eq_true_eq] using hOkC
              Frame.get hi s hs hhi
          let p10 : UInt64 := match hp1s : desc.sP1? with
            | none => 0
            | some s =>
              have hs : s.toNat * 8 + 7 < sz := by
                simpa [scanOptSlotOk, hp1s, decide_eq_true_eq] using hOkP1
              Frame.get hi s hs hhi
          let p0 := Frame.get hi desc.sP hsP hhi
          let pEnd := Frame.get hi desc.sEnd hsEnd hhi
          if hchk : checkScanU8WsBounds p0 pEnd mem then
            have hsz : mem.size < USize.size := by
              by_cases h : mem.size < USize.size; exact h
              simp [checkScanU8WsBounds, h] at hchk
            have hend : pEnd.toNat ≤ mem.size := by
              have husz : USize.size ≤ 2 ^ 64 := USize.size_le
              have hszNat : mem.size.toUInt64.toNat = mem.size := by
                rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
              simp only [checkScanU8WsBounds, hsz, ↓reduceDIte, Bool.and_eq_true,
                decide_eq_true_eq] at hchk
              have h2 : pEnd.toNat ≤ mem.size.toUInt64.toNat := hchk.2
              omega
            scanU8SkipWsCoreLin desc pEnd mem hsz hend sz hhi hsP hOkC hOkP1 hi rfl
              p0 c0 p10
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

private theorem execScanU8WsHiLin_match (desc : ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU8WsHiLin desc hi mem hhi =
      match execScanU8WsHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  rcases desc with ⟨sP, sEnd, sC?, sP1?, headerOff, eofOff, nonWsOff⟩
  unfold execScanU8WsHiLin execScanU8WsHi
  simp only [scanReadOptHi]
  by_cases hsP : sP.toNat * 8 + 7 < hi.size
  · simp only [dite_eq_left hsP]
    by_cases hsEnd : sEnd.toNat * 8 + 7 < hi.size
    · simp only [dite_eq_left hsEnd]
      cases sC? with
      | none =>
        cases sP1? with
        | none =>
          simp only [scanOptSlotOk, ↓reduceDIte]
          unfold scanU8SkipWs
          by_cases hchk : checkScanU8WsBounds (Frame.get hi sP hsP hhi)
              (Frame.get hi sEnd hsEnd hhi) mem = true
          · simp only [dite_eq_left hchk]; rw [scanU8SkipWsCoreLin_eq]
            rcases scanU8SkipWsCore .. with ⟨isEof, pF, cF, p1F⟩
            have hhi1 : (Frame.set hi sP pF hsP hhi).size < USize.size :=
              (Frame.set_size hi sP pF hsP hhi).symm ▸ hhi
            simp only [scanFrameSetOptLin, frameSetSzHi, frameSetOptHi, dite_eq_left hhi1]
          · simp only [dite_eq_right hchk]
        | some sp1 =>
          simp only [scanOptSlotOk]
          by_cases hsP1 : sp1.toNat * 8 + 7 < hi.size
          · simp only [decide_eq_true hsP1, ↓reduceDIte, dite_eq_left hsP1]
            unfold scanU8SkipWs
            by_cases hchk : checkScanU8WsBounds (Frame.get hi sP hsP hhi)
                (Frame.get hi sEnd hsEnd hhi) mem = true
            · simp only [dite_eq_left hchk]; rw [scanU8SkipWsCoreLin_eq]
              rcases scanU8SkipWsCore .. with ⟨isEof, pF, cF, p1F⟩
              have hsz1 := Frame.set_size hi sP pF hsP hhi
              have hhi1 : (Frame.set hi sP pF hsP hhi).size < USize.size := hsz1.symm ▸ hhi
              have hsP1_1 : sp1.toNat * 8 + 7 < (Frame.set hi sP pF hsP hhi).size :=
                hsz1.symm ▸ hsP1
              simp only [scanFrameSetOptLin, frameSetSzHi, frameSetOptHi, dite_eq_left hhi1,
                dite_eq_left hsP1_1]
            · simp only [dite_eq_right hchk]
          · simp only [decide_eq_false hsP1, Bool.false_eq_true, ↓reduceDIte, dite_eq_right hsP1]
      | some sc =>
        simp only [scanOptSlotOk]
        by_cases hsC : sc.toNat * 8 + 7 < hi.size
        · simp only [decide_eq_true hsC, ↓reduceDIte, dite_eq_left hsC]
          cases sP1? with
          | none =>
            simp only [↓reduceDIte]
            unfold scanU8SkipWs
            by_cases hchk : checkScanU8WsBounds (Frame.get hi sP hsP hhi)
                (Frame.get hi sEnd hsEnd hhi) mem = true
            · simp only [dite_eq_left hchk]; rw [scanU8SkipWsCoreLin_eq]
              rcases scanU8SkipWsCore .. with ⟨isEof, pF, cF, p1F⟩
              have hsz1 := Frame.set_size hi sP pF hsP hhi
              have hsC1 : sc.toNat * 8 + 7 < (Frame.set hi sP pF hsP hhi).size := hsz1.symm ▸ hsC
              have hhi1 : (Frame.set hi sP pF hsP hhi).size < USize.size := hsz1.symm ▸ hhi
              have hsz2 := Frame.set_size (Frame.set hi sP pF hsP hhi) sc cF hsC1 hhi1
              have hhi2 : (Frame.set (Frame.set hi sP pF hsP hhi) sc cF hsC1 hhi1).size <
                  USize.size := hsz2.symm ▸ hhi1
              simp only [scanFrameSetOptLin, frameSetSzHi, frameSetOptHi, dite_eq_left hsC1,
                dite_eq_left hhi2]
            · simp only [dite_eq_right hchk]
          | some sp1 =>
            by_cases hsP1 : sp1.toNat * 8 + 7 < hi.size
            · simp only [decide_eq_true hsP1, ↓reduceDIte, dite_eq_left hsP1]
              unfold scanU8SkipWs
              by_cases hchk : checkScanU8WsBounds (Frame.get hi sP hsP hhi)
                  (Frame.get hi sEnd hsEnd hhi) mem = true
              · simp only [dite_eq_left hchk]; rw [scanU8SkipWsCoreLin_eq]
                rcases scanU8SkipWsCore .. with ⟨isEof, pF, cF, p1F⟩
                have hsz1 := Frame.set_size hi sP pF hsP hhi
                have hsC1 : sc.toNat * 8 + 7 < (Frame.set hi sP pF hsP hhi).size := hsz1.symm ▸ hsC
                have hhi1 : (Frame.set hi sP pF hsP hhi).size < USize.size := hsz1.symm ▸ hhi
                have hsz2 := Frame.set_size (Frame.set hi sP pF hsP hhi) sc cF hsC1 hhi1
                have hhi2 : (Frame.set (Frame.set hi sP pF hsP hhi) sc cF hsC1 hhi1).size <
                    USize.size := hsz2.symm ▸ hhi1
                have hsP12 : sp1.toNat * 8 + 7 <
                    (Frame.set (Frame.set hi sP pF hsP hhi) sc cF hsC1 hhi1).size :=
                  hsz2.symm ▸ hsz1.symm ▸ hsP1
                simp only [scanFrameSetOptLin, frameSetSzHi, frameSetOptHi, dite_eq_left hsC1,
                  dite_eq_left hhi2, dite_eq_left hsP12]
              · simp only [dite_eq_right hchk]
            · simp only [decide_eq_false hsP1, Bool.false_eq_true, ↓reduceDIte, dite_eq_right hsP1]
        · simp only [decide_eq_false hsC, Bool.false_eq_true, ↓reduceDIte, dite_eq_right hsC]
    · simp only [dite_eq_right hsEnd]
  · simp only [dite_eq_right hsP]

/-- Linear tail-recursive `scanU8ParseDec` writing `hi` cleanly with 0 tuple/Option allocs. -/
def scanU8ParseDecCoreLin (desc : @& ScanU8DecDesc) (pEnd lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size)
    (hsP : desc.sP.toNat * 8 + 7 < sz) (hsVal : desc.sVal.toNat * 8 + 7 < sz)
    (hsC : desc.sC.toNat * 8 + 7 < sz) (hsD : desc.sD.toNat * 8 + 7 < sz)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p val lastC lastD : UInt64) :
    KernelLinOut Nat :=
  if hlt : p < pEnd then
    let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)
    let d := c - 48
    if d < 10 then
      let val' := val * 10 + d
      if val' < lim then
        scanU8ParseDecCoreLin desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
          hi hhiSz (p + 1) val' c d
      else
        let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
        let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal val' hsVal
        let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC c hsC
        let r4 := frameSetSzHi sz hlim r3.1 r3.2 desc.sD d hsD
        .ok desc.ovfOff r4.1 mem
    else
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal val hsVal
      let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC c hsC
      let r4 := frameSetSzHi sz hlim r3.1 r3.2 desc.sD d hsD
      .ok desc.nonDigOff r4.1 mem
  else
    let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
    let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal val hsVal
    let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC lastC hsC
    let r4 := frameSetSzHi sz hlim r3.1 r3.2 desc.sD lastD hsD
    .ok desc.eofOff r4.1 mem
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt

private theorem scanU8ParseDecCoreLin_eq (desc : ScanU8DecDesc) (pEnd lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size)
    (hsP : desc.sP.toNat * 8 + 7 < sz) (hsVal : desc.sVal.toNat * 8 + 7 < sz)
    (hsC : desc.sC.toNat * 8 + 7 < sz) (hsD : desc.sD.toNat * 8 + 7 < sz)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p val lastC lastD : UInt64) :
    scanU8ParseDecCoreLin desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
        hi hhiSz p val lastC lastD =
      let (ex, pF, valF, cF, dF) := scanU8ParseDecCore pEnd lim mem hsz hend p val lastC lastD
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal valF hsVal
      let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC cF hsC
      let r4 := frameSetSzHi sz hlim r3.1 r3.2 desc.sD dF hsD
      let nextOff := match ex with
        | .nonDig => desc.nonDigOff
        | .ovf => desc.ovfOff
        | .eof => desc.eofOff
      .ok nextOff r4.1 mem := by
  unfold scanU8ParseDecCoreLin; rw [scanU8ParseDecCore_eq_unfold]
  by_cases hlt : p < pEnd <;> simp only [hlt, ↓reduceDIte]
  · have hd : ((ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < 10) =
        ((ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < 10) := rfl
    by_cases hdig : (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < 10 <;>
      simp only [hdig, ↓reduceIte]
    by_cases hval : val * 10 + (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < lim <;>
      simp only [hval, ↓reduceIte]
    exact scanU8ParseDecCoreLin_eq desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
      hi hhiSz (p + 1) _ _ _
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt

@[inline] def execScanU8DecHiLin (desc : @& ScanU8DecDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsP : desc.sP.toNat * 8 + 7 < sz then
    if hsEnd : desc.sEnd.toNat * 8 + 7 < sz then
      if hsVal : desc.sVal.toNat * 8 + 7 < sz then
        if hsC : desc.sC.toNat * 8 + 7 < sz then
          if hsD : desc.sD.toNat * 8 + 7 < sz then
            let p0 := Frame.get hi desc.sP hsP hhi
            let pEnd := Frame.get hi desc.sEnd hsEnd hhi
            let val0 := Frame.get hi desc.sVal hsVal hhi
            let c0 := Frame.get hi desc.sC hsC hhi
            let d0 := Frame.get hi desc.sD hsD hhi
            if hchk : checkScanU8DecBounds desc.isRotated p0 pEnd mem then
              have hsz : mem.size < USize.size := by
                by_cases h : mem.size < USize.size; exact h
                simp [checkScanU8DecBounds, h] at hchk
              have hend : pEnd.toNat ≤ mem.size := by
                have husz : USize.size ≤ 2 ^ 64 := USize.size_le
                have hszNat : mem.size.toUInt64.toNat = mem.size := by
                  rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                simp only [checkScanU8DecBounds, hsz, ↓reduceDIte, Bool.and_eq_true,
                  decide_eq_true_eq] at hchk
                have h2 : pEnd.toNat ≤ mem.size.toUInt64.toNat := hchk.2
                omega
              scanU8ParseDecCoreLin desc pEnd desc.lim mem hsz hend sz hhi hsP hsVal hsC hsD
                hi rfl p0 val0 c0 d0
            else .fallback hi mem
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

private theorem execScanU8DecHiLin_match (desc : ScanU8DecDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU8DecHiLin desc hi mem hhi =
      match execScanU8DecHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  unfold execScanU8DecHiLin execScanU8DecHi scanU8ParseDec
  by_cases hsP : desc.sP.toNat * 8 + 7 < hi.size
  · simp only [dite_eq_left hsP]
    by_cases hsEnd : desc.sEnd.toNat * 8 + 7 < hi.size
    · simp only [dite_eq_left hsEnd]
      by_cases hsVal : desc.sVal.toNat * 8 + 7 < hi.size
      · simp only [dite_eq_left hsVal]
        by_cases hsC : desc.sC.toNat * 8 + 7 < hi.size
        · simp only [dite_eq_left hsC]
          by_cases hsD : desc.sD.toNat * 8 + 7 < hi.size
          · simp only [dite_eq_left hsD]
            by_cases hchk : checkScanU8DecBounds desc.isRotated (Frame.get hi desc.sP hsP hhi)
                (Frame.get hi desc.sEnd hsEnd hhi) mem = true
            · simp only [dite_eq_left hchk]; rw [scanU8ParseDecCoreLin_eq]; rfl
            · simp only [dite_eq_right hchk]
          · simp only [dite_eq_right hsD]
        · simp only [dite_eq_right hsC]
      · simp only [dite_eq_right hsVal]
    · simp only [dite_eq_right hsEnd]
  · simp only [dite_eq_right hsP]

/-- Linear tail-recursive rotated `scanU8SkipWsRot` executor writing `hi` cleanly. -/
def scanU8SkipWsRotCoreLin (desc : @& ScanU8WsDesc) (pEnd : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsP : desc.sP.toNat * 8 + 7 < sz)
    (hOkC : scanOptSlotOk desc.sC? sz = true)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p lastC : UInt64) : KernelLinOut Nat :=
  if hlt : p < pEnd then
    let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)
    let p1 := p + 1
    if isAsciiWs c then
      scanU8SkipWsRotCoreLin desc pEnd mem hsz hend sz hlim hsP hOkC hi hhiSz p1 c
    else
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? c hOkC
      .ok desc.nonWsOff r2.1 mem
  else
    let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
    let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? lastC hOkC
    .ok desc.eofOff r2.1 mem
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt

private theorem scanU8SkipWsRotCoreLin_eq (desc : ScanU8WsDesc) (pEnd : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsP : desc.sP.toNat * 8 + 7 < sz)
    (hOkC : scanOptSlotOk desc.sC? sz = true)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p lastC lastP1 : UInt64) :
    scanU8SkipWsRotCoreLin desc pEnd mem hsz hend sz hlim hsP hOkC hi hhiSz p lastC =
      let (isEof, pF, cF, _) := scanU8SkipWsCore pEnd mem hsz hend p lastC lastP1
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? cF hOkC
      .ok (if isEof then desc.eofOff else desc.nonWsOff) r2.1 mem := by
  unfold scanU8SkipWsRotCoreLin; rw [scanU8SkipWsCore_eq_unfold]
  by_cases hlt : p < pEnd <;> simp only [hlt, ↓reduceDIte]
  · by_cases hws : isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) = true <;>
      simp only [hws, ↓reduceIte, Bool.false_eq_true]
    exact scanU8SkipWsRotCoreLin_eq desc pEnd mem hsz hend sz hlim hsP hOkC hi hhiSz
      (p + 1) (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) (p + 1)
  · rfl
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt

@[inline] def execScanU8WsRotHiLin (desc : @& ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsP : desc.sP.toNat * 8 + 7 < sz then
    if hsEnd : desc.sEnd.toNat * 8 + 7 < sz then
      if hOkC : scanOptSlotOk desc.sC? sz then
        let p0 := Frame.get hi desc.sP hsP hhi
        let pEnd := Frame.get hi desc.sEnd hsEnd hhi
        if hchk : checkScanU8WsRotBounds p0 pEnd mem then
          have hsz : mem.size < USize.size := by
            by_cases h : mem.size < USize.size; exact h
            simp [checkScanU8WsRotBounds, h] at hchk
          have hend : pEnd.toNat ≤ mem.size := by
            simp only [checkScanU8WsRotBounds, hsz, ↓reduceDIte, Bool.and_eq_true,
              decide_eq_true_eq] at hchk
            have h2 : pEnd.toNat ≤ (scanMemU64Size mem).toNat := hchk.2
            rw [scanMemU64Size_toNat hsz] at h2
            exact h2
          scanU8SkipWsRotCoreLin desc pEnd mem hsz hend sz hhi hsP hOkC hi rfl p0 0
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

private theorem execScanU8WsRotHiLin_match (desc : ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU8WsRotHiLin desc hi mem hhi =
      match execScanU8WsRotHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  rcases desc with ⟨sP, sEnd, sC?, sP1?, headerOff, eofOff, nonWsOff⟩
  unfold execScanU8WsRotHiLin execScanU8WsRotHi
  by_cases hsP : sP.toNat * 8 + 7 < hi.size
  · simp only [dite_eq_left hsP]
    by_cases hsEnd : sEnd.toNat * 8 + 7 < hi.size
    · simp only [dite_eq_left hsEnd]
      cases sC? with
      | none =>
        simp only [scanOptSlotOk, ↓reduceDIte]
        unfold scanU8SkipWsRot
        by_cases hchk : checkScanU8WsRotBounds (Frame.get hi sP hsP hhi)
            (Frame.get hi sEnd hsEnd hhi) mem = true
        · simp only [dite_eq_left hchk]; rw [scanU8SkipWsRotCoreLin_eq (lastP1 := 0)]; rfl
        · simp only [dite_eq_right hchk]
      | some sc =>
        simp only [scanOptSlotOk]
        by_cases hsC : sc.toNat * 8 + 7 < hi.size
        · simp only [decide_eq_true hsC, ↓reduceDIte]
          unfold scanU8SkipWsRot
          by_cases hchk : checkScanU8WsRotBounds (Frame.get hi sP hsP hhi)
              (Frame.get hi sEnd hsEnd hhi) mem = true
          · simp only [dite_eq_left hchk]
            rw [scanU8SkipWsRotCoreLin_eq (lastP1 := 0)]
            rcases scanU8SkipWsCore .. with ⟨isEof, pF, cF, p1F⟩
            have hsC1 : sc.toNat * 8 + 7 < (Frame.set hi sP pF hsP hhi).size :=
              (Frame.set_size hi sP pF hsP hhi).symm ▸ hsC
            simp only [scanFrameSetOptLin, frameSetSzHi, frameSetOptHi, dite_eq_left hsC1]
          · simp only [dite_eq_right hchk]
        · simp only [decide_eq_false hsC, Bool.false_eq_true, ↓reduceDIte]
          cases scanU8SkipWsRot .. with
          | none => rfl
          | some res =>
            have hfsz : (Frame.set hi sP res.2.1 hsP hhi).size = hi.size :=
              Frame.set_size hi sP res.2.1 hsP hhi
            have hnb : ¬(sc.toNat * 8 + 7 < (Frame.set hi sP res.2.1 hsP hhi).size) :=
              hfsz.symm ▸ hsC
            simp [frameSetOptHi, dite_eq_right hnb]
    · simp only [dite_eq_right hsEnd]
  · simp only [dite_eq_right hsP]

@[inline] def execScanU32OrEqHiLin (desc : @& ScanU32OrEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsIdx : desc.sIdx.toNat * 8 + 7 < sz then
    if hsLim : desc.sLim.toNat * 8 + 7 < sz then
      if hsBase : desc.sBase.toNat * 8 + 7 < sz then
        if hsTgt : desc.sTarget.toNat * 8 + 7 < sz then
          if hsAcc : desc.sAcc.toNat * 8 + 7 < sz then
            let i0 := Frame.get hi desc.sIdx hsIdx hhi
            let lim := Frame.get hi desc.sLim hsLim hhi
            let base := Frame.get hi desc.sBase hsBase hhi
            let target := Frame.get hi desc.sTarget hsTgt hhi
            let acc0 := Frame.get hi desc.sAcc hsAcc hhi
            match scanU32OrEq desc.idx32 i0 lim base target acc0 mem with
            | none => .fallback hi mem
            | some (iFinal, accFinal) =>
              let r1 := frameSetSzHi sz hhi hi rfl desc.sIdx iFinal hsIdx
              let r2 := frameSetSzHi sz hhi r1.1 r1.2 desc.sAcc accFinal hsAcc
              .ok desc.exitOff r2.1 mem
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

private theorem execScanU32OrEqHiLin_match (desc : ScanU32OrEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU32OrEqHiLin desc hi mem hhi =
      match execScanU32OrEqHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  rw [execScanU32OrEqHi_eq_scan]
  unfold execScanU32OrEqHiLin
  simp only [frameSetSzHi]
  by_cases hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size <;> simp only [hsIdx, ↓reduceDIte]
  by_cases hsLim : desc.sLim.toNat * 8 + 7 < hi.size <;> simp only [hsLim, ↓reduceDIte]
  by_cases hsBase : desc.sBase.toNat * 8 + 7 < hi.size <;> simp only [hsBase, ↓reduceDIte]
  by_cases hsTgt : desc.sTarget.toNat * 8 + 7 < hi.size <;> simp only [hsTgt, ↓reduceDIte]
  by_cases hsAcc : desc.sAcc.toNat * 8 + 7 < hi.size <;> simp only [hsAcc, ↓reduceDIte]
  cases scanU32OrEq .. <;> rfl

@[inline] def execScanU32ShlEqHiLin (desc : @& ScanU32ShlEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsIdx : desc.sIdx.toNat * 8 + 7 < sz then
    if hsLim : desc.sLim.toNat * 8 + 7 < sz then
      if hsBase : desc.sBase.toNat * 8 + 7 < sz then
        if hsTgt : desc.sTarget.toNat * 8 + 7 < sz then
          let i0 := Frame.get hi desc.sIdx hsIdx hhi
          let lim := Frame.get hi desc.sLim hsLim hhi
          let base := Frame.get hi desc.sBase hsBase hhi
          let target := Frame.get hi desc.sTarget hsTgt hhi
          match execScanU32ShlEqStep desc hi mem hhi hsIdx i0 lim base target with
          | none => .fallback hi mem
          | some (found, hi1) =>
            .ok (if found then desc.foundOff else desc.exitOff) hi1 mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

private theorem execScanU32ShlEqHiLin_match (desc : ScanU32ShlEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU32ShlEqHiLin desc hi mem hhi =
      match execScanU32ShlEqHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  unfold execScanU32ShlEqHiLin execScanU32ShlEqHi
  by_cases hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size
  · simp only [dite_eq_left hsIdx]
    by_cases hsLim : desc.sLim.toNat * 8 + 7 < hi.size
    · simp only [dite_eq_left hsLim]
      by_cases hsBase : desc.sBase.toNat * 8 + 7 < hi.size
      · simp only [dite_eq_left hsBase]
        by_cases hsTgt : desc.sTarget.toNat * 8 + 7 < hi.size
        · simp only [dite_eq_left hsTgt]
          cases execScanU32ShlEqStep .. <;> rfl
        · simp only [dite_eq_right hsTgt]
      · simp only [dite_eq_right hsBase]
    · simp only [dite_eq_right hsLim]
  · simp only [dite_eq_right hsIdx]

/-- Zero-allocation linear unified flat-`ByteArray` executor for `ScanKernelDesc` (`KernelLinOut`).
Borrows `desc` (`@&`), writes `hi` linearly without `hi` COW clones or boxed `Option`/`Prod`. -/
@[noinline] def execScanKernelHiLin (desc : @& ScanKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  match desc with
  | .u64AndNz d => execScanU64HiLin d hi mem hhi
  | .u8Ws d => execScanU8WsHiLin d hi mem hhi
  | .u8Dec d => execScanU8DecHiLin d hi mem hhi
  | .u8WsRot d => execScanU8WsRotHiLin d hi mem hhi
  | .u32OrEq d => execScanU32OrEqHiLin d hi mem hhi
  | .u32ShlEq d => execScanU32ShlEqHiLin d hi mem hhi

private theorem execScanKernelHiLin_match (desc : ScanKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanKernelHiLin desc hi mem hhi =
      match execScanKernelHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  cases desc <;>
    dsimp only [execScanKernelHiLin, execScanKernelHi]
  · exact execScanU64HiLin_match ..
  · exact execScanU8WsHiLin_match ..
  · exact execScanU8DecHiLin_match ..
  · exact execScanU8WsRotHiLin_match ..
  · exact execScanU32OrEqHiLin_match ..
  · exact execScanU32ShlEqHiLin_match ..

public theorem execScanKernelHiLin_fallback_eq {desc : ScanKernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (h : execScanKernelHiLin desc hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  rw [execScanKernelHiLin_match] at h
  cases hx : execScanKernelHi desc hi mem hhi <;> simp only [hx] at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

public theorem execScanKernelHiLin_ok {desc : ScanKernelDesc}
    {hi mem hi' mem' : ByteArray} {off : Nat} {hhi : hi.size < USize.size}
    (h : execScanKernelHiLin desc hi mem hhi = .ok off hi' mem') :
    mem' = mem ∧ execScanKernelHi desc hi mem hhi = some (off, hi') := by
  rw [execScanKernelHiLin_match] at h
  cases hx : execScanKernelHi desc hi mem hhi <;> simp only [hx] at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

/-! ## Zero-Allocation Pure-`USize` CPS `ScanKernel` Executor (`execScanKernelHiCPS`) -/

@[inline] def scanOptSlotOkU (s? : @& Option Slot) (hiSz : USize) : Bool :=
  match s? with
  | none => true
  | some s => scanSlotByteOkU hiSz s

public theorem scanOptSlotOkU_iff {hi : ByteArray} {s? : Option Slot}
    (hhi : hi.size < USize.size) :
    scanOptSlotOkU s? hi.usize = true ↔ scanOptSlotOk s? hi.size = true := by
  cases s? with
  | none => simp [scanOptSlotOkU, scanOptSlotOk]
  | some s =>
    simp only [scanOptSlotOkU, scanOptSlotOk, decide_eq_true_iff]
    exact scanSlotByteOkU_iff hhi s

/-- Dependent CPS eliminator over `KernelLinOut Nat` (proof-only helper). -/
def scanLinOutDispatch {α : Type} (o : KernelLinOut Nat)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ o = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α) : α :=
  @KernelLinOut.casesOn Nat (fun x => o = x → α) o
    (fun ex hi' mem' h => kOk (USize.ofNat ex) hi' mem' ⟨ex, rfl, h⟩)
    (fun hi' mem' h => kFail hi' mem' h) rfl

private theorem scanLinOutDispatch_okEx {α : Type} {o : KernelLinOut Nat}
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ o = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α)
    {exitOffU : USize} {hi' mem' : ByteArray}
    (h : ∃ ex, exitOffU = USize.ofNat ex ∧ o = .ok ex hi' mem') :
    kOk exitOffU hi' mem' h = scanLinOutDispatch o kOk kFail := by
  rcases h with ⟨ex, rfl, ho⟩; subst ho; rfl

private theorem scanLinOutDispatch_fallback {α : Type} {o : KernelLinOut Nat}
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ o = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α)
    {hi' mem' : ByteArray} (h : o = .fallback hi' mem') :
    kFail hi' mem' h = scanLinOutDispatch o kOk kFail := by
  subst h; rfl

@[always_inline] def withScanSlotU {α : Type} (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (s : Slot) (onFail : (¬ s.toNat * 8 + 7 < hi.size) → α)
    (k : (v : UInt64) → (hs : s.toNat * 8 + 7 < hi.size) → v = Frame.get hi s hs hhi → α) : α :=
  if hU : scanSlotByteOkU hi.usize s then
    let hs := (scanSlotByteOkU_iff hhi s).mp hU
    k (Frame.get hi s hs hhi) hs rfl
  else
    onFail (fun h => hU ((scanSlotByteOkU_iff hhi s).mpr h))

private theorem withScanSlotU_eq {α : Type} {hi : ByteArray} {hhi : hi.size < USize.size}
    {s : Slot} {x : α}
    {onFail : (¬ s.toNat * 8 + 7 < hi.size) → α}
    {k : (v : UInt64) → (hs : s.toNat * 8 + 7 < hi.size) → v = Frame.get hi s hs hhi → α}
    (hF : ∀ h, onFail h = x) (hT : ∀ v hs hv, k v hs hv = x) :
    withScanSlotU hi hhi s onFail k = x := by
  unfold withScanSlotU; split; exact hT _ _ _; exact hF _

private theorem scan_slotGet_set_self {hi : ByteArray} {s : Slot} {v : UInt64}
    (hs : Frame.SlotOk hi s) (hhi : hi.size < USize.size)
    (hs' : Frame.SlotOk (Frame.set hi s v hs hhi) s)
    (hhi' : (Frame.set hi s v hs hhi).size < USize.size) :
    Frame.get (Frame.set hi s v hs hhi) s hs' hhi' = v := by
  unfold Frame.get Frame.set Frame.slotGet Frame.slotSet ld8 st8
  exact ByteArray.ugetUInt64LE_usetUInt64LE_self hi (Frame.slotOff s) v _

private theorem scan_slotGet_set_other {hi : ByteArray} {s1 s2 : Slot} {v : UInt64}
    (hne : s1 ≠ s2) (hs1 : Frame.SlotOk hi s1) (hs2 : Frame.SlotOk hi s2)
    (hhi : hi.size < USize.size)
    (hs2' : Frame.SlotOk (Frame.set hi s1 v hs1 hhi) s2)
    (hhi' : (Frame.set hi s1 v hs1 hhi).size < USize.size) :
    Frame.get (Frame.set hi s1 v hs1 hhi) s2 hs2' hhi' = Frame.get hi s2 hs2 hhi := by
  unfold Frame.SlotOk at hs1 hs2
  unfold Frame.get Frame.set Frame.slotGet Frame.slotSet ld8 st8
  rw [ByteArray.ugetUInt64LE_eq_bytes, ByteArray.ugetUInt64LE_eq_bytes]
  have h1 := Frame.slotOff_toNat s1
  have h2 := Frame.slotOff_toNat s2
  have hneN : s1.toNat ≠ s2.toNat := fun h => hne (UInt16.toNat.inj h)
  have hst : (Frame.slotOff s1).toNat + 8 ≤ hi.size := by omega
  have hbyte : ∀ (k : Nat) (hk : k < 8) (h' : (Frame.slotOff s2).toNat + k < _),
      (hi.usetUInt64LE (Frame.slotOff s1) v hst)[(Frame.slotOff s2).toNat + k]'h' =
        hi[(Frame.slotOff s2).toNat + k]'(by omega) := by
    intro k hk h'
    rw [ByteArray.getElem_usetUInt64LE]; split; omega; rfl
  have h0 : ∀ (h' : (Frame.slotOff s2).toNat < _),
      (hi.usetUInt64LE (Frame.slotOff s1) v hst)[(Frame.slotOff s2).toNat]'h' =
        hi[(Frame.slotOff s2).toNat]'(by omega) := by
    intro h'; rw [ByteArray.getElem_usetUInt64LE]; split; omega; rfl
  rw [h0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
    hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]

private theorem scan_frameSetSz_get_self {sz : Nat} {hlim : sz < USize.size} {hi : ByteArray}
    {hsz : hi.size = sz} {s : Slot} {v : UInt64} {hs : s.toNat * 8 + 7 < sz}
    {hs' : Frame.SlotOk (frameSetSzHi sz hlim hi hsz s v hs).1 s}
    {hlim' : (frameSetSzHi sz hlim hi hsz s v hs).1.size < USize.size} :
    Frame.get (frameSetSzHi sz hlim hi hsz s v hs).1 s hs' hlim' = v := by
  dsimp only [frameSetSzHi]; exact scan_slotGet_set_self ..

private theorem scan_frameSetSz_get_other {sz : Nat} {hlim : sz < USize.size} {hi : ByteArray}
    {hsz : hi.size = sz} {s1 s2 : Slot} {v : UInt64} (hne : s1 ≠ s2)
    {hs1 : s1.toNat * 8 + 7 < sz} {hs2 : s2.toNat * 8 + 7 < sz}
    {hs2' : Frame.SlotOk (frameSetSzHi sz hlim hi hsz s1 v hs1).1 s2}
    {hlim' : (frameSetSzHi sz hlim hi hsz s1 v hs1).1.size < USize.size} :
    Frame.get (frameSetSzHi sz hlim hi hsz s1 v hs1).1 s2 hs2' hlim' =
      Frame.get hi s2 (by unfold Frame.SlotOk; rw [hsz]; exact hs2) (by rw [hsz]; exact hlim) := by
  dsimp only [frameSetSzHi]
  exact scan_slotGet_set_other hne _ (by unfold Frame.SlotOk; rw [hsz]; exact hs2) _ hs2' hlim'

/-- Non-CPS zero-allocation `scanU64AndNz` tail loop returning a single unboxed `UInt64` `iF`. -/
def scanU64AndNzIdxFast (base mask lim : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hfit : base.toNat + lim.toNat * 8 ≤ mem.size)
    (i : UInt64) : UInt64 :=
  if hlt : i < lim then
    let w := ld8 mem (scanU64Addr base i).toUSize (scanRange8_addr_ok hfit hsz hlt) hsz
    if (w &&& mask) != 0 then i
    else scanU64AndNzIdxFast base mask lim mem hsz hfit (i + 1)
  else i
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt

public theorem scanU64AndNzIdxFast_spec (desc : ScanU64AndNzDesc) (base mask lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : base.toNat + lim.toNat * 8 ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsIdx : desc.sIdx.toNat * 8 + 7 < sz)
    (hsVal : desc.sVal.toNat * 8 + 7 < sz) (hi : ByteArray) (hhiSz : hi.size = sz) (i : UInt64) :
    let iF := scanU64AndNzIdxFast base mask lim mem hsz hfit i
    (if hlt : iF < lim then
      let w := ld8 mem (scanU64Addr base iF).toUSize (scanRange8_addr_ok hfit hsz hlt) hsz
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sIdx iF hsIdx
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal (w &&& mask) hsVal
      .ok desc.foundOff r2.1 mem
    else
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sIdx iF hsIdx
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal 0 hsVal
      .ok desc.exitOff r2.1 mem) =
    scanU64AndNzCoreLin desc base mask lim mem hsz hfit sz hlim hsIdx hsVal hi hhiSz i := by
  dsimp only; rw [scanU64AndNzIdxFast, scanU64AndNzCoreLin]
  by_cases hlt : i < lim
  · simp only [hlt, ↓reduceDIte]
    by_cases hv : ((ld8 mem (scanU64Addr base i).toUSize
        (scanRange8_addr_ok hfit hsz hlt) hsz &&& mask) != 0) = true
    · simp only [hv, ↓reduceIte, hlt, ↓reduceDIte]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact scanU64AndNzIdxFast_spec desc base mask lim mem hsz hfit sz hlim hsIdx hsVal hi hhiSz
        (i + 1)
  · simp only [hlt, ↓reduceDIte]
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt

@[inline] def execScanU64HiCPS {α : Type} (desc : @& ScanU64AndNzDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execScanU64HiLin desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execScanU64HiLin desc hi mem hhi = .fallback hi' mem' → α) : α :=
  withScanSlotU hi hhi desc.sIdx
    (fun h => kFail hi mem (by unfold execScanU64HiLin; simp only [h, ↓reduceDIte]))
    fun i0 hsIdx hi0 =>
  withScanSlotU hi hhi desc.sLim
    (fun h => kFail hi mem (by unfold execScanU64HiLin; simp only [hsIdx, h, ↓reduceDIte]))
    fun lim hsLim hlim =>
  withScanSlotU hi hhi desc.sBase
    (fun h => kFail hi mem (by unfold execScanU64HiLin; simp only [hsIdx, hsLim, h, ↓reduceDIte]))
    fun base hsBase hbase =>
  withScanSlotU hi hhi desc.sMask
    (fun h => kFail hi mem (by
      unfold execScanU64HiLin; simp only [hsIdx, hsLim, hsBase, h, ↓reduceDIte]))
    fun mask hsMask hmask =>
  if hsValU : scanSlotByteOkU hi.usize desc.sVal then
    have hsVal : desc.sVal.toNat * 8 + 7 < hi.size := (scanSlotByteOkU_iff hhi desc.sVal).mp hsValU
    if hchk : checkScanU64Bounds desc.idx32 i0 lim base mem then
      have hsz : mem.size < USize.size := by
        by_cases h : mem.size < USize.size; exact h
        simp [checkScanU64Bounds, h] at hchk
      have hparts : scanIdxNoWrapB desc.idx32 i0 lim = true ∧
          scanAddr8OkU64 mem.size.toUInt64 (scanU64Addr base i0) = true ∧
          scanRange8OkU64 mem.size.toUInt64 (i0 + 1) lim base = true := by
        simpa [checkScanU64Bounds, hsz, Bool.and_eq_true, and_assoc] using hchk
      let addr0 := scanU64Addr base i0
      let w0 := ld8 mem addr0.toUSize (scanAddr8OkU64_lt hsz hparts.2.1) hsz
      let v0 := w0 &&& mask
      if hv0 : v0 != 0 then
        let r1 := frameSetSzHi hi.size hhi hi rfl desc.sIdx i0 hsIdx
        let r2 := frameSetSzHi hi.size hhi r1.1 r1.2 desc.sVal v0 hsVal
        kOk (USize.ofNat desc.foundOff) r2.1 mem ⟨desc.foundOff, rfl, by
          unfold execScanU64HiLin
          simp only [hsIdx, hsLim, hsBase, hsMask, hsVal, ↓reduceDIte, ← hi0, ← hlim, ← hbase,
            ← hmask, hchk]
          exact ite_eq_left hv0⟩
      else
        let i1 := i0 + 1
        if hlt : i1 < lim then
          have hfit : base.toNat + lim.toNat * 8 ≤ mem.size := by
            have hok := hparts.2.2
            have hltD : decide (i0 + 1 < lim) = true := decide_eq_true hlt
            unfold scanRange8OkU64 at hok
            simp only [hltD, Bool.not_true, Bool.false_or, Bool.and_eq_true,
              decide_eq_true_eq] at hok
            have husz : USize.size ≤ 2 ^ 64 := USize.size_le
            have hszNat : mem.size.toUInt64.toNat = mem.size := by
              rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
            have hbNat : base.toNat ≤ mem.size.toUInt64.toNat := hok.1
            have hsub : (mem.size.toUInt64 - base).toNat = mem.size - base.toNat := by
              rw [UInt64.toNat_sub_of_le _ _ hok.1, hszNat]
            have hshr : ((mem.size.toUInt64 - base) >>> 3).toNat =
                (mem.size - base.toNat) / 8 := by
              have hm : UInt64.toNat 3 % 64 = 3 := by decide
              rw [UInt64.toNat_shiftRight, hm, hsub]; simp [Nat.shiftRight_eq_div_pow]
            have hhiNat : lim.toNat ≤ ((mem.size.toUInt64 - base) >>> 3).toNat := hok.2
            omega
          let iF := scanU64AndNzIdxFast base mask lim mem hsz hfit i1
          have hSpec := scanU64AndNzIdxFast_spec desc base mask lim mem hsz hfit hi.size hhi
            hsIdx hsVal hi rfl i1
          have hCore : execScanU64HiLin desc hi mem hhi =
              scanU64AndNzCoreLin desc base mask lim mem hsz hfit hi.size hhi hsIdx hsVal hi
                rfl i1 := by
            unfold execScanU64HiLin
            simp only [hsIdx, hsLim, hsBase, hsMask, hsVal, ↓reduceDIte, ← hi0, ← hlim, ← hbase,
              ← hmask, hchk]
            rw [ite_eq_right hv0, dite_eq_left hlt]
          if hltF : iF < lim then
            let w := ld8 mem (scanU64Addr base iF).toUSize (scanRange8_addr_ok hfit hsz hltF) hsz
            let r1 := frameSetSzHi hi.size hhi hi rfl desc.sIdx iF hsIdx
            let r2 := frameSetSzHi hi.size hhi r1.1 r1.2 desc.sVal (w &&& mask) hsVal
            kOk (USize.ofNat desc.foundOff) r2.1 mem ⟨desc.foundOff, rfl, by
              rw [hCore, ← hSpec]; exact dite_eq_left hltF⟩
          else
            let r1 := frameSetSzHi hi.size hhi hi rfl desc.sIdx iF hsIdx
            let r2 := frameSetSzHi hi.size hhi r1.1 r1.2 desc.sVal 0 hsVal
            kOk (USize.ofNat desc.exitOff) r2.1 mem ⟨desc.exitOff, rfl, by
              rw [hCore, ← hSpec]; exact dite_eq_right hltF⟩
        else
          let r1 := frameSetSzHi hi.size hhi hi rfl desc.sIdx i1 hsIdx
          let r2 := frameSetSzHi hi.size hhi r1.1 r1.2 desc.sVal 0 hsVal
          kOk (USize.ofNat desc.exitOff) r2.1 mem ⟨desc.exitOff, rfl, by
            unfold execScanU64HiLin
            simp only [hsIdx, hsLim, hsBase, hsMask, hsVal, ↓reduceDIte, ← hi0, ← hlim, ← hbase,
              ← hmask, hchk]
            rw [ite_eq_right hv0, dite_eq_right hlt]⟩
    else kFail hi mem (by
      unfold execScanU64HiLin
      simp only [hsIdx, hsLim, hsBase, hsMask, hsVal, ↓reduceDIte, ← hi0, ← hlim, ← hbase]
      exact dite_eq_right hchk)
  else kFail hi mem (by
    have hnv : ¬ desc.sVal.toNat * 8 + 7 < hi.size :=
      fun h => hsValU ((scanSlotByteOkU_iff hhi desc.sVal).mpr h)
    unfold execScanU64HiLin; simp only [hsIdx, hsLim, hsBase, hsMask, hnv, ↓reduceDIte])

/-- Non-CPS zero-allocation shared `scanU8SkipWs` / `scanU8SkipWsRot` tail loop returning a single
unboxed `UInt64` pointer `pF`. -/
def scanU8SkipWsPtrFast (pEnd : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size) (p : UInt64) : UInt64 :=
  if hlt : p < pEnd then
    let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)
    if isAsciiWs c then scanU8SkipWsPtrFast pEnd mem hsz hend (p + 1)
    else p
  else p
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt

public theorem scanU8_prev_ptr_lt {p0 p pEnd : UInt64} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hgt : p0 < p) (hle : p ≤ pEnd) (hend : pEnd.toNat ≤ mem.size) :
    (p - 1).toUSize.toNat < mem.size := by
  have h1 : p0.toNat < p.toNat := hgt
  have h2 : p.toNat ≤ pEnd.toNat := hle
  have hge1 : (1 : UInt64) ≤ p := UInt64.le_iff_toNat_le.mpr (by change 1 ≤ p.toNat; omega)
  have hsub : (p - 1).toNat = p.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le p 1 hge1]; rfl
  have h3 : (p - 1).toUSize.toNat = (p - 1).toNat % USize.size := UInt64.toNat_toUSize (p - 1)
  rw [h3, Nat.mod_eq_of_lt (by omega)]; omega

public theorem scanU8SkipWsPtrFast_bounds (pEnd : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size) (p0 p : UInt64)
    (hge : p0 ≤ p) (hp : p0 < p → p ≤ pEnd) :
    let pF := scanU8SkipWsPtrFast pEnd mem hsz hend p
    p0 ≤ pF ∧ (p0 < pF → pF ≤ pEnd) := by
  dsimp only; rw [scanU8SkipWsPtrFast]
  by_cases hlt : p < pEnd
  · simp only [hlt, ↓reduceDIte]
    by_cases hws : isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) = true
    · simp only [hws, ↓reduceIte]
      have h1 : p.toNat < pEnd.toNat := hlt
      have hno : p.toNat + 1 < 2 ^ 64 := by have := pEnd.toNat_lt; omega
      have hadd : (p + 1).toNat = p.toNat + 1 := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
      have hge0 : p0.toNat ≤ p.toNat := hge
      exact scanU8SkipWsPtrFast_bounds pEnd mem hsz hend p0 (p + 1)
        (UInt64.le_iff_toNat_le.mpr (by omega))
        (fun _ => UInt64.le_iff_toNat_le.mpr (by omega))
    · simp only [hws, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hge, hp⟩
  · simp only [hlt, ↓reduceDIte]
    exact ⟨hge, hp⟩
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt

public theorem scanU8SkipWsPtrFast_spec (desc : ScanU8WsDesc) (pEnd : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsP : desc.sP.toNat * 8 + 7 < sz)
    (hOkC : scanOptSlotOk desc.sC? sz = true) (hOkP1 : scanOptSlotOk desc.sP1? sz = true)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p0 c0 p10 p lastC lastP1 : UInt64)
    (hge : p0 ≤ p) (hp : p0 < p → p ≤ pEnd)
    (h0 : p = p0 → lastC = c0 ∧ lastP1 = p10)
    (hprev : ∀ (hgt : p0 < p),
      lastC = ld1 mem (p - 1).toUSize (scanU8_prev_ptr_lt hsz hgt (hp hgt) hend) ∧
      lastP1 = p) :
    let pF := scanU8SkipWsPtrFast pEnd mem hsz hend p
    (if hlt : pF < pEnd then
      let c := ld1 mem pF.toUSize (scanU8_ptr_lt hsz hlt hend)
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? c hOkC
      let r3 := scanFrameSetOptLin sz hlim r2.1 r2.2 desc.sP1? (pF + 1) hOkP1
      .ok desc.nonWsOff r3.1 mem
    else if hgt : p0 < pF then
      let cF := ld1 mem (pF - 1).toUSize
        (scanU8_prev_ptr_lt hsz hgt ((scanU8SkipWsPtrFast_bounds pEnd mem hsz hend p0 p hge hp).2
          hgt) hend)
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? cF hOkC
      let r3 := scanFrameSetOptLin sz hlim r2.1 r2.2 desc.sP1? pF hOkP1
      .ok desc.eofOff r3.1 mem
    else
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? c0 hOkC
      let r3 := scanFrameSetOptLin sz hlim r2.1 r2.2 desc.sP1? p10 hOkP1
      .ok desc.eofOff r3.1 mem) =
    scanU8SkipWsCoreLin desc pEnd mem hsz hend sz hlim hsP hOkC hOkP1 hi hhiSz p lastC lastP1 := by
  have hUnf : scanU8SkipWsPtrFast pEnd mem hsz hend p =
      (if hlt : p < pEnd then
        if isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) then
          scanU8SkipWsPtrFast pEnd mem hsz hend (p + 1)
        else p
      else p) := by
    conv => lhs; rw [scanU8SkipWsPtrFast]
  dsimp only; rw [scanU8SkipWsCoreLin]
  by_cases hlt : p < pEnd
  · simp only [hlt, ↓reduceDIte] at hUnf ⊢
    by_cases hws : isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) = true
    · simp only [hws, ↓reduceIte] at hUnf ⊢
      have h1 : p.toNat < pEnd.toNat := hlt
      have hno : p.toNat + 1 < 2 ^ 64 := by have := pEnd.toNat_lt; omega
      have hadd : (p + 1).toNat = p.toNat + 1 := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
      have hge0 : p0.toNat ≤ p.toNat := hge
      have hsub : p + 1 - 1 = p := by
        apply UInt64.toNat.inj
        have hge1 : (1 : UInt64) ≤ p + 1 := UInt64.le_iff_toNat_le.mpr (by
          change 1 ≤ (p + 1).toNat; omega)
        rw [UInt64.toNat_sub_of_le (p + 1) 1 hge1, hadd]; change p.toNat + 1 - 1 = p.toNat; omega
      have hrec := scanU8SkipWsPtrFast_spec desc pEnd mem hsz hend sz hlim hsP hOkC hOkP1 hi hhiSz
        p0 c0 p10 (p + 1) (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) (p + 1)
        (UInt64.le_iff_toNat_le.mpr (by omega))
        (fun _ => UInt64.le_iff_toNat_le.mpr (by omega))
        (fun heq => by
          have : (p + 1).toNat = p0.toNat := congrArg UInt64.toNat heq; omega)
        (fun _ => ⟨by simp only [hsub], rfl⟩)
      dsimp only at hrec
      simp only [hUnf]; exact hrec
    · simp only [hws, Bool.false_eq_true, ↓reduceIte] at hUnf ⊢
      simp only [hUnf, hlt, ↓reduceDIte]
  · simp only [hlt, ↓reduceDIte] at hUnf ⊢
    simp only [hUnf, hlt, ↓reduceDIte]
    by_cases hgt : p0 < p
    · simp only [hgt, ↓reduceDIte]
      rcases hprev hgt with ⟨hc, hp1⟩
      rw [hc, hp1]
    · simp only [hgt, ↓reduceDIte]
      have heq : p = p0 := by
        apply UInt64.toNat.inj
        have h1 : p0.toNat ≤ p.toNat := hge
        have h2 : ¬ p0.toNat < p.toNat := hgt
        omega
      rcases h0 heq with ⟨hc, hp1⟩
      rw [hc, hp1]
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt

@[inline] def execScanU8WsHiCPS {α : Type} (desc : @& ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execScanU8WsHiLin desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execScanU8WsHiLin desc hi mem hhi = .fallback hi' mem' → α) : α :=
  withScanSlotU hi hhi desc.sP
    (fun h => kFail hi mem (by unfold execScanU8WsHiLin; simp only [h, ↓reduceDIte]))
    fun p0 hsP hp0 =>
  withScanSlotU hi hhi desc.sEnd
    (fun h => kFail hi mem (by unfold execScanU8WsHiLin; simp only [hsP, h, ↓reduceDIte]))
    fun pEnd hsEnd hpEnd =>
  if hOkCU : scanOptSlotOkU desc.sC? hi.usize then
    have hOkC : scanOptSlotOk desc.sC? hi.size = true := (scanOptSlotOkU_iff hhi).mp hOkCU
    if hOkP1U : scanOptSlotOkU desc.sP1? hi.usize then
      have hOkP1 : scanOptSlotOk desc.sP1? hi.size = true := (scanOptSlotOkU_iff hhi).mp hOkP1U
      let c0 : UInt64 := match hcs : desc.sC? with
        | none => 0
        | some s =>
          have hs : s.toNat * 8 + 7 < hi.size := by
            simpa [scanOptSlotOk, hcs, decide_eq_true_eq] using hOkC
          Frame.get hi s hs hhi
      let p10 : UInt64 := match hp1s : desc.sP1? with
        | none => 0
        | some s =>
          have hs : s.toNat * 8 + 7 < hi.size := by
            simpa [scanOptSlotOk, hp1s, decide_eq_true_eq] using hOkP1
          Frame.get hi s hs hhi
      if hchk : checkScanU8WsBounds p0 pEnd mem then
        have hsz : mem.size < USize.size := by
          by_cases h : mem.size < USize.size; exact h
          simp [checkScanU8WsBounds, h] at hchk
        have hend : pEnd.toNat ≤ mem.size := by
          have husz : USize.size ≤ 2 ^ 64 := USize.size_le
          have hszNat : mem.size.toUInt64.toNat = mem.size := by
            rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
          simp only [checkScanU8WsBounds, hsz, ↓reduceDIte, Bool.and_eq_true,
            decide_eq_true_eq] at hchk
          have h2 : pEnd.toNat ≤ mem.size.toUInt64.toNat := hchk.2
          omega
        let pF := scanU8SkipWsPtrFast pEnd mem hsz hend p0
        have hSpec := scanU8SkipWsPtrFast_spec desc pEnd mem hsz hend hi.size hhi hsP hOkC hOkP1
          hi rfl p0 c0 p10 p0 c0 p10 (UInt64.le_refl p0)
          (fun h => absurd h (Nat.lt_irrefl _)) (fun _ => ⟨rfl, rfl⟩)
          (fun h => absurd h (Nat.lt_irrefl _))
        have hCore : execScanU8WsHiLin desc hi mem hhi =
            scanU8SkipWsCoreLin desc pEnd mem hsz hend hi.size hhi hsP hOkC hOkP1 hi rfl
              p0 c0 p10 := by
          unfold execScanU8WsHiLin
          simp only [hsP, hsEnd, hOkC, hOkP1, ↓reduceDIte, ← hp0, ← hpEnd, hchk]; rfl
        if hlt : pF < pEnd then
          let c := ld1 mem pF.toUSize (scanU8_ptr_lt hsz hlt hend)
          let r1 := frameSetSzHi hi.size hhi hi rfl desc.sP pF hsP
          let r2 := scanFrameSetOptLin hi.size hhi r1.1 r1.2 desc.sC? c hOkC
          let r3 := scanFrameSetOptLin hi.size hhi r2.1 r2.2 desc.sP1? (pF + 1) hOkP1
          kOk (USize.ofNat desc.nonWsOff) r3.1 mem ⟨desc.nonWsOff, rfl, by
            rw [hCore, ← hSpec]; exact dite_eq_left hlt⟩
        else if hgt : p0 < pF then
          let cF := ld1 mem (pF - 1).toUSize
            (scanU8_prev_ptr_lt hsz hgt
              ((scanU8SkipWsPtrFast_bounds pEnd mem hsz hend p0 p0 (UInt64.le_refl p0)
                (fun h => absurd h (Nat.lt_irrefl _))).2 hgt) hend)
          let r1 := frameSetSzHi hi.size hhi hi rfl desc.sP pF hsP
          let r2 := scanFrameSetOptLin hi.size hhi r1.1 r1.2 desc.sC? cF hOkC
          let r3 := scanFrameSetOptLin hi.size hhi r2.1 r2.2 desc.sP1? pF hOkP1
          kOk (USize.ofNat desc.eofOff) r3.1 mem ⟨desc.eofOff, rfl, by
            rw [hCore, ← hSpec, dite_eq_right hlt]; exact dite_eq_left hgt⟩
        else
          let r1 := frameSetSzHi hi.size hhi hi rfl desc.sP pF hsP
          let r2 := scanFrameSetOptLin hi.size hhi r1.1 r1.2 desc.sC? c0 hOkC
          let r3 := scanFrameSetOptLin hi.size hhi r2.1 r2.2 desc.sP1? p10 hOkP1
          kOk (USize.ofNat desc.eofOff) r3.1 mem ⟨desc.eofOff, rfl, by
            rw [hCore, ← hSpec, dite_eq_right hlt]; exact dite_eq_right hgt⟩
      else kFail hi mem (by
        unfold execScanU8WsHiLin
        simp only [hsP, hsEnd, hOkC, hOkP1, ↓reduceDIte, ← hp0, ← hpEnd]
        exact dite_eq_right hchk)
    else kFail hi mem (by
      have hn : ¬ scanOptSlotOk desc.sP1? hi.size = true :=
        fun h => hOkP1U ((scanOptSlotOkU_iff hhi).mpr h)
      unfold execScanU8WsHiLin; simp only [hsP, hsEnd, hOkC, ↓reduceDIte]; exact dite_eq_right hn)
  else kFail hi mem (by
    have hn : ¬ scanOptSlotOk desc.sC? hi.size = true :=
      fun h => hOkCU ((scanOptSlotOkU_iff hhi).mpr h)
    unfold execScanU8WsHiLin; simp only [hsP, hsEnd, ↓reduceDIte]; exact dite_eq_right hn)

/-- Non-CPS zero-allocation `scanU8ParseDec` tail loop returning the linearly updated frame
`ByteArray` directly (`0` heap allocations). -/
def scanU8ParseDecHiFast (desc : @& ScanU8DecDesc) (pEnd lim : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size)
    (hsP : desc.sP.toNat * 8 + 7 < sz) (hsVal : desc.sVal.toNat * 8 + 7 < sz)
    (hsC : desc.sC.toNat * 8 + 7 < sz) (hsD : desc.sD.toNat * 8 + 7 < sz)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p val lastC lastD : UInt64) : ByteArray :=
  if hlt : p < pEnd then
    let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)
    let d := c - 48
    if d < 10 then
      let val' := val * 10 + d
      if val' < lim then
        scanU8ParseDecHiFast desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
          hi hhiSz (p + 1) val' c d
      else
        let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
        let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal val' hsVal
        let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC c hsC
        (frameSetSzHi sz hlim r3.1 r3.2 desc.sD d hsD).1
    else
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal val hsVal
      let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC c hsC
      (frameSetSzHi sz hlim r3.1 r3.2 desc.sD d hsD).1
  else
    let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
    let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal val hsVal
    let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC lastC hsC
    (frameSetSzHi sz hlim r3.1 r3.2 desc.sD lastD hsD).1
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt

public theorem scanU8ParseDecHiFast_size (desc : ScanU8DecDesc) (pEnd lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size)
    (hsP : desc.sP.toNat * 8 + 7 < sz) (hsVal : desc.sVal.toNat * 8 + 7 < sz)
    (hsC : desc.sC.toNat * 8 + 7 < sz) (hsD : desc.sD.toNat * 8 + 7 < sz)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p val lastC lastD : UInt64) :
    (scanU8ParseDecHiFast desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
      hi hhiSz p val lastC lastD).size = sz := by
  rw [scanU8ParseDecHiFast]
  split
  · extract_lets; split
    · split
      · exact scanU8ParseDecHiFast_size desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
          hi hhiSz (p + 1) _ _ _
      · exact (frameSetSzHi sz hlim _ _ desc.sD _ hsD).2
    · exact (frameSetSzHi sz hlim _ _ desc.sD _ hsD).2
  · exact (frameSetSzHi sz hlim _ _ desc.sD _ hsD).2
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt (by assumption)

public theorem scanU8ParseDecHiFast_spec (desc : ScanU8DecDesc) (pEnd lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size)
    (hsP : desc.sP.toNat * 8 + 7 < sz) (hsVal : desc.sVal.toNat * 8 + 7 < sz)
    (hsC : desc.sC.toNat * 8 + 7 < sz) (hsD : desc.sD.toNat * 8 + 7 < sz)
    (hPV : desc.sP ≠ desc.sVal) (hPC : desc.sP ≠ desc.sC) (hPD : desc.sP ≠ desc.sD)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p val lastC lastD : UInt64) :
    let hi' := scanU8ParseDecHiFast desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
      hi hhiSz p val lastC lastD
    have hsz' : hi'.size = sz := scanU8ParseDecHiFast_size desc pEnd lim mem hsz hend sz hlim
      hsP hsVal hsC hsD hi hhiSz p val lastC lastD
    let pF := Frame.get hi' desc.sP (by unfold Frame.SlotOk; rw [hsz']; exact hsP)
      (by rw [hsz']; exact hlim)
    let ex :=
      if hlt : pF < pEnd then
        if (ld1 mem pF.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < 10 then desc.ovfOff
        else desc.nonDigOff
      else desc.eofOff
    .ok ex hi' mem =
      scanU8ParseDecCoreLin desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
        hi hhiSz p val lastC lastD := by
  have hgetP : ∀ (v1 v2 v3 v4 : UInt64),
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP v1 hsP
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal v2 hsVal
      let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC v3 hsC
      let r4 := frameSetSzHi sz hlim r3.1 r3.2 desc.sD v4 hsD
      Frame.get r4.1 desc.sP (by unfold Frame.SlotOk; rw [r4.2]; exact hsP)
        (by rw [r4.2]; exact hlim) = v1 := by
    intro v1 v2 v3 v4; dsimp only
    rw [scan_frameSetSz_get_other hPD.symm (hs2 := hsP),
      scan_frameSetSz_get_other hPC.symm (hs2 := hsP),
      scan_frameSetSz_get_other hPV.symm (hs2 := hsP),
      scan_frameSetSz_get_self]
  have hUnf := scanU8ParseDecHiFast.eq_1 desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
    hi hhiSz p val lastC lastD
  dsimp only; rw [scanU8ParseDecCoreLin]
  by_cases hlt : p < pEnd
  · simp only [hlt, ↓reduceDIte] at hUnf ⊢
    by_cases hd : (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < 10
    · simp only [hd, ↓reduceIte] at hUnf ⊢
      by_cases hv : val * 10 + (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < lim
      · simp only [hv, ↓reduceIte] at hUnf ⊢
        have hrec := scanU8ParseDecHiFast_spec desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
          hPV hPC hPD hi hhiSz (p + 1)
          (val * 10 + (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48))
          (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend))
          (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48)
        dsimp only at hrec
        simp only [hUnf]; exact hrec
      · simp only [hv, ↓reduceIte] at hUnf ⊢
        simp only [hUnf, hgetP, hlt, ↓reduceDIte, hd, ↓reduceIte]
    · simp only [hd, ↓reduceIte] at hUnf ⊢
      simp only [hUnf, hgetP, hlt, ↓reduceDIte, hd, ↓reduceIte]
  · simp only [hlt, ↓reduceDIte] at hUnf ⊢
    simp only [hUnf, hgetP, hlt, ↓reduceDIte]
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt

@[inline] def execScanU8DecHiCPS {α : Type} (desc : @& ScanU8DecDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execScanU8DecHiLin desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execScanU8DecHiLin desc hi mem hhi = .fallback hi' mem' → α) : α :=
  withScanSlotU hi hhi desc.sP
    (fun h => kFail hi mem (by unfold execScanU8DecHiLin; simp only [h, ↓reduceDIte]))
    fun p0 hsP hp0 =>
  withScanSlotU hi hhi desc.sEnd
    (fun h => kFail hi mem (by unfold execScanU8DecHiLin; simp only [hsP, h, ↓reduceDIte]))
    fun pEnd hsEnd hpEnd =>
  withScanSlotU hi hhi desc.sVal
    (fun h => kFail hi mem (by unfold execScanU8DecHiLin; simp only [hsP, hsEnd, h, ↓reduceDIte]))
    fun val0 hsVal hval0 =>
  withScanSlotU hi hhi desc.sC
    (fun h => kFail hi mem (by
      unfold execScanU8DecHiLin; simp only [hsP, hsEnd, hsVal, h, ↓reduceDIte]))
    fun c0 hsC hc0 =>
  withScanSlotU hi hhi desc.sD
    (fun h => kFail hi mem (by
      unfold execScanU8DecHiLin; simp only [hsP, hsEnd, hsVal, hsC, h, ↓reduceDIte]))
    fun d0 hsD hd0 =>
  if hchk : checkScanU8DecBounds desc.isRotated p0 pEnd mem then
    have hsz : mem.size < USize.size := by
      by_cases h : mem.size < USize.size; exact h
      simp [checkScanU8DecBounds, h] at hchk
    have hend : pEnd.toNat ≤ mem.size := by
      have husz : USize.size ≤ 2 ^ 64 := USize.size_le
      have hszNat : mem.size.toUInt64.toNat = mem.size := by
        rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      simp only [checkScanU8DecBounds, hsz, ↓reduceDIte, Bool.and_eq_true,
        decide_eq_true_eq] at hchk
      have h2 : pEnd.toNat ≤ mem.size.toUInt64.toNat := hchk.2
      omega
    have hCore : execScanU8DecHiLin desc hi mem hhi =
        scanU8ParseDecCoreLin desc pEnd desc.lim mem hsz hend hi.size hhi hsP hsVal hsC hsD
          hi rfl p0 val0 c0 d0 := by
      unfold execScanU8DecHiLin
      simp only [hsP, hsEnd, hsVal, hsC, hsD, ↓reduceDIte, ← hp0, ← hpEnd, ← hval0, ← hc0,
        ← hd0, hchk]
    if hdisj : desc.sP != desc.sVal && desc.sP != desc.sC && desc.sP != desc.sD then
      have hd : desc.sP ≠ desc.sVal ∧ desc.sP ≠ desc.sC ∧ desc.sP ≠ desc.sD := by
        simp only [Bool.and_eq_true, bne_iff_ne] at hdisj
        exact ⟨hdisj.1.1, hdisj.1.2, hdisj.2⟩
      let hi' := scanU8ParseDecHiFast desc pEnd desc.lim mem hsz hend hi.size hhi hsP hsVal hsC
        hsD hi rfl p0 val0 c0 d0
      have hsz' : hi'.size = hi.size := scanU8ParseDecHiFast_size desc pEnd desc.lim mem hsz hend
        hi.size hhi hsP hsVal hsC hsD hi rfl p0 val0 c0 d0
      let pF := Frame.get hi' desc.sP (by unfold Frame.SlotOk; rw [hsz']; exact hsP)
        (by rw [hsz']; exact hhi)
      let ex :=
        if hlt : pF < pEnd then
          if (ld1 mem pF.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < 10 then desc.ovfOff
          else desc.nonDigOff
        else desc.eofOff
      kOk (USize.ofNat ex) hi' mem ⟨ex, rfl, by
        rw [hCore]
        exact (scanU8ParseDecHiFast_spec desc pEnd desc.lim mem hsz hend hi.size hhi hsP hsVal hsC
          hsD hd.1 hd.2.1 hd.2.2 hi rfl p0 val0 c0 d0).symm⟩
    else
      match hm : scanU8ParseDecCoreLin desc pEnd desc.lim mem hsz hend hi.size hhi hsP hsVal hsC
          hsD hi rfl p0 val0 c0 d0 with
      | .ok ex hi' mem' => kOk (USize.ofNat ex) hi' mem' ⟨ex, rfl, hCore.trans hm⟩
      | .fallback hi' mem' => kFail hi' mem' (hCore.trans hm)
  else kFail hi mem (by
    unfold execScanU8DecHiLin
    simp only [hsP, hsEnd, hsVal, hsC, hsD, ↓reduceDIte, ← hp0, ← hpEnd]
    exact dite_eq_right hchk)

public theorem scanU8SkipWsRotPtrFast_spec (desc : ScanU8WsDesc) (pEnd : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsP : desc.sP.toNat * 8 + 7 < sz)
    (hOkC : scanOptSlotOk desc.sC? sz = true)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p0 p lastC : UInt64)
    (hge : p0 ≤ p) (hp : p0 < p → p ≤ pEnd)
    (h0 : p = p0 → lastC = 0)
    (hprev : ∀ (hgt : p0 < p),
      lastC = ld1 mem (p - 1).toUSize (scanU8_prev_ptr_lt hsz hgt (hp hgt) hend)) :
    let pF := scanU8SkipWsPtrFast pEnd mem hsz hend p
    (if hlt : pF < pEnd then
      let c := ld1 mem pF.toUSize (scanU8_ptr_lt hsz hlt hend)
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? c hOkC
      .ok desc.nonWsOff r2.1 mem
    else if hgt : p0 < pF then
      let cF := ld1 mem (pF - 1).toUSize
        (scanU8_prev_ptr_lt hsz hgt ((scanU8SkipWsPtrFast_bounds pEnd mem hsz hend p0 p hge hp).2
          hgt) hend)
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? cF hOkC
      .ok desc.eofOff r2.1 mem
    else
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? 0 hOkC
      .ok desc.eofOff r2.1 mem) =
    scanU8SkipWsRotCoreLin desc pEnd mem hsz hend sz hlim hsP hOkC hi hhiSz p lastC := by
  have hUnf : scanU8SkipWsPtrFast pEnd mem hsz hend p =
      (if hlt : p < pEnd then
        if isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) then
          scanU8SkipWsPtrFast pEnd mem hsz hend (p + 1)
        else p
      else p) := by
    conv => lhs; rw [scanU8SkipWsPtrFast]
  dsimp only; rw [scanU8SkipWsRotCoreLin]
  by_cases hlt : p < pEnd
  · simp only [hlt, ↓reduceDIte] at hUnf ⊢
    by_cases hws : isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) = true
    · simp only [hws, ↓reduceIte] at hUnf ⊢
      have h1 : p.toNat < pEnd.toNat := hlt
      have hno : p.toNat + 1 < 2 ^ 64 := by have := pEnd.toNat_lt; omega
      have hadd : (p + 1).toNat = p.toNat + 1 := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
      have hge0 : p0.toNat ≤ p.toNat := hge
      have hsub : p + 1 - 1 = p := by
        apply UInt64.toNat.inj
        have hge1 : (1 : UInt64) ≤ p + 1 := UInt64.le_iff_toNat_le.mpr (by
          change 1 ≤ (p + 1).toNat; omega)
        rw [UInt64.toNat_sub_of_le (p + 1) 1 hge1, hadd]; change p.toNat + 1 - 1 = p.toNat; omega
      have hrec := scanU8SkipWsRotPtrFast_spec desc pEnd mem hsz hend sz hlim hsP hOkC hi hhiSz
        p0 (p + 1) (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend))
        (UInt64.le_iff_toNat_le.mpr (by omega))
        (fun _ => UInt64.le_iff_toNat_le.mpr (by omega))
        (fun heq => by
          have : (p + 1).toNat = p0.toNat := congrArg UInt64.toNat heq; omega)
        (fun _ => by simp only [hsub])
      dsimp only at hrec
      simp only [hUnf]; exact hrec
    · simp only [hws, Bool.false_eq_true, ↓reduceIte] at hUnf ⊢
      simp only [hUnf, hlt, ↓reduceDIte]
  · simp only [hlt, ↓reduceDIte] at hUnf ⊢
    simp only [hUnf, hlt, ↓reduceDIte]
    by_cases hgt : p0 < p
    · simp only [hgt, ↓reduceDIte]; rw [hprev hgt]
    · simp only [hgt, ↓reduceDIte]
      have heq : p = p0 := by
        apply UInt64.toNat.inj
        have h1 : p0.toNat ≤ p.toNat := hge
        have h2 : ¬ p0.toNat < p.toNat := hgt
        omega
      rw [h0 heq]
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt

@[inline] def execScanU8WsRotHiCPS {α : Type} (desc : @& ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execScanU8WsRotHiLin desc hi mem hhi = .ok ex hi' mem') →
        α)
    (kFail : (hi' mem' : ByteArray) →
      execScanU8WsRotHiLin desc hi mem hhi = .fallback hi' mem' → α) : α :=
  withScanSlotU hi hhi desc.sP
    (fun h => kFail hi mem (by unfold execScanU8WsRotHiLin; simp only [h, ↓reduceDIte]))
    fun p0 hsP hp0 =>
  withScanSlotU hi hhi desc.sEnd
    (fun h => kFail hi mem (by unfold execScanU8WsRotHiLin; simp only [hsP, h, ↓reduceDIte]))
    fun pEnd hsEnd hpEnd =>
  if hOkCU : scanOptSlotOkU desc.sC? hi.usize then
    have hOkC : scanOptSlotOk desc.sC? hi.size = true := (scanOptSlotOkU_iff hhi).mp hOkCU
    if hchk : checkScanU8WsRotBounds p0 pEnd mem then
      have hsz : mem.size < USize.size := by
        by_cases h : mem.size < USize.size; exact h
        simp [checkScanU8WsRotBounds, h] at hchk
      have hend : pEnd.toNat ≤ mem.size := by
        simp only [checkScanU8WsRotBounds, hsz, ↓reduceDIte, Bool.and_eq_true,
          decide_eq_true_eq] at hchk
        have h2 : pEnd.toNat ≤ (scanMemU64Size mem).toNat := hchk.2
        rw [scanMemU64Size_toNat hsz] at h2
        exact h2
      let pF := scanU8SkipWsPtrFast pEnd mem hsz hend p0
      have hSpec := scanU8SkipWsRotPtrFast_spec desc pEnd mem hsz hend hi.size hhi hsP hOkC hi rfl
        p0 p0 0 (UInt64.le_refl p0) (fun h => absurd h (Nat.lt_irrefl _)) (fun _ => rfl)
        (fun h => absurd h (Nat.lt_irrefl _))
      have hCore : execScanU8WsRotHiLin desc hi mem hhi =
          scanU8SkipWsRotCoreLin desc pEnd mem hsz hend hi.size hhi hsP hOkC hi rfl p0 0 := by
        unfold execScanU8WsRotHiLin
        simp only [hsP, hsEnd, hOkC, ↓reduceDIte, ← hp0, ← hpEnd, hchk]
      if hlt : pF < pEnd then
        let c := ld1 mem pF.toUSize (scanU8_ptr_lt hsz hlt hend)
        let r1 := frameSetSzHi hi.size hhi hi rfl desc.sP pF hsP
        let r2 := scanFrameSetOptLin hi.size hhi r1.1 r1.2 desc.sC? c hOkC
        kOk (USize.ofNat desc.nonWsOff) r2.1 mem ⟨desc.nonWsOff, rfl, by
          rw [hCore, ← hSpec]; exact dite_eq_left hlt⟩
      else if hgt : p0 < pF then
        let cF := ld1 mem (pF - 1).toUSize
          (scanU8_prev_ptr_lt hsz hgt
            ((scanU8SkipWsPtrFast_bounds pEnd mem hsz hend p0 p0 (UInt64.le_refl p0)
              (fun h => absurd h (Nat.lt_irrefl _))).2 hgt) hend)
        let r1 := frameSetSzHi hi.size hhi hi rfl desc.sP pF hsP
        let r2 := scanFrameSetOptLin hi.size hhi r1.1 r1.2 desc.sC? cF hOkC
        kOk (USize.ofNat desc.eofOff) r2.1 mem ⟨desc.eofOff, rfl, by
          rw [hCore, ← hSpec, dite_eq_right hlt]; exact dite_eq_left hgt⟩
      else
        let r1 := frameSetSzHi hi.size hhi hi rfl desc.sP pF hsP
        let r2 := scanFrameSetOptLin hi.size hhi r1.1 r1.2 desc.sC? 0 hOkC
        kOk (USize.ofNat desc.eofOff) r2.1 mem ⟨desc.eofOff, rfl, by
          rw [hCore, ← hSpec, dite_eq_right hlt]; exact dite_eq_right hgt⟩
    else kFail hi mem (by
      unfold execScanU8WsRotHiLin
      simp only [hsP, hsEnd, hOkC, ↓reduceDIte, ← hp0, ← hpEnd]
      exact dite_eq_right hchk)
  else kFail hi mem (by
    have hn : ¬ scanOptSlotOk desc.sC? hi.size = true :=
      fun h => hOkCU ((scanOptSlotOkU_iff hhi).mpr h)
    unfold execScanU8WsRotHiLin; simp only [hsP, hsEnd, ↓reduceDIte]; exact dite_eq_right hn)

/-- Non-CPS zero-allocation `scanU32OrEq` tail loop returning a single `Bool`. -/
def scanU32OrEqFoundFast (base target lim : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hfit : base.toNat + lim.toNat * 4 ≤ mem.size)
    (i : UInt64) : Bool :=
  if hlt : i < lim then
    let v := ld4 mem (scanU32Addr base i).toUSize (scanRange4_addr_ok hfit hsz hlt) hsz
    if v == target then true
    else scanU32OrEqFoundFast base target lim mem hsz hfit (i + 1)
  else false
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt

public theorem scanU32OrEqFoundFast_spec (base target lim : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfit : base.toNat + lim.toNat * 4 ≤ mem.size)
    (i acc : UInt64) (hle : i ≤ lim) :
    scanU32OrEqCore base target lim mem hsz hfit i acc =
      (lim, if scanU32OrEqFoundFast base target lim mem hsz hfit i then acc ||| 1 else acc) := by
  rw [scanU32OrEqCore_eq_unfold, scanU32OrEqFoundFast]
  by_cases hlt : i < lim
  · simp only [hlt, ↓reduceDIte]
    by_cases hv : (ld4 mem (scanU32Addr base i).toUSize
        (scanRange4_addr_ok hfit hsz hlt) hsz == target) = true
    · simp only [hv, ↓reduceIte]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have h1 : i.toNat < lim.toNat := hlt
      have hno : i.toNat + 1 < 2 ^ 64 := by have := lim.toNat_lt; omega
      have hadd : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
      exact scanU32OrEqFoundFast_spec base target lim mem hsz hfit (i + 1) acc
        (UInt64.le_iff_toNat_le.mpr (by omega))
  · simp only [hlt, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    have heq : i = lim := by
      apply UInt64.toNat.inj
      have h1 : i.toNat ≤ lim.toNat := hle
      have h2 : ¬ i.toNat < lim.toNat := hlt
      omega
    rw [heq]
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt

@[inline] def execScanU32OrEqHiCPS {α : Type} (desc : @& ScanU32OrEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execScanU32OrEqHiLin desc hi mem hhi = .ok ex hi' mem') →
        α)
    (kFail : (hi' mem' : ByteArray) →
      execScanU32OrEqHiLin desc hi mem hhi = .fallback hi' mem' → α) : α :=
  withScanSlotU hi hhi desc.sIdx
    (fun h => kFail hi mem (by unfold execScanU32OrEqHiLin; simp only [h, ↓reduceDIte]))
    fun i0 hsIdx hi0 =>
  withScanSlotU hi hhi desc.sLim
    (fun h => kFail hi mem (by unfold execScanU32OrEqHiLin; simp only [hsIdx, h, ↓reduceDIte]))
    fun lim hsLim hlim =>
  withScanSlotU hi hhi desc.sBase
    (fun h => kFail hi mem (by
      unfold execScanU32OrEqHiLin; simp only [hsIdx, hsLim, h, ↓reduceDIte]))
    fun base hsBase hbase =>
  withScanSlotU hi hhi desc.sTarget
    (fun h => kFail hi mem (by
      unfold execScanU32OrEqHiLin; simp only [hsIdx, hsLim, hsBase, h, ↓reduceDIte]))
    fun target hsTgt htgt =>
  withScanSlotU hi hhi desc.sAcc
    (fun h => kFail hi mem (by
      unfold execScanU32OrEqHiLin; simp only [hsIdx, hsLim, hsBase, hsTgt, h, ↓reduceDIte]))
    fun acc0 hsAcc hacc =>
  if hchk : checkScanU32OrEqBounds desc.idx32 i0 lim base mem then
    have hsz : mem.size < USize.size := by
      by_cases h : mem.size < USize.size; exact h
      simp [checkScanU32OrEqBounds, h] at hchk
    have hparts : scanIdxNoWrapB desc.idx32 i0 lim = true ∧
        scanAddr4OkU64 mem.size.toUInt64 (scanU32Addr base i0) = true ∧
        scanRange4OkU64 mem.size.toUInt64 (i0 + 1) lim base = true := by
      simpa [checkScanU32OrEqBounds, hsz, scanMemU64Size_eq_toUInt64 hsz,
        Bool.and_eq_true, and_assoc] using hchk
    let v0 := ld4 mem (scanU32Addr base i0).toUSize (scanAddr4OkU64_lt hsz hparts.2.1) hsz
    let acc1 := if v0 == target then acc0 ||| 1 else acc0
    let i1 := i0 + 1
    let finishOr (iF accF : UInt64)
        (hres : scanU32OrEq desc.idx32 i0 lim base target acc0 mem = some (iF, accF)) : α :=
      let r1 := frameSetSzHi hi.size hhi hi rfl desc.sIdx iF hsIdx
      let r2 := frameSetSzHi hi.size hhi r1.1 r1.2 desc.sAcc accF hsAcc
      kOk (USize.ofNat desc.exitOff) r2.1 mem ⟨desc.exitOff, rfl, by
        unfold execScanU32OrEqHiLin
        simp only [hsIdx, hsLim, hsBase, hsTgt, hsAcc, ↓reduceDIte, ← hi0, ← hlim, ← hbase,
          ← htgt, ← hacc]
        rw [hres]⟩
    if hlt : i1 < lim then
      if hhit : (acc1 &&& 1) != 0 then
        finishOr lim acc1 (by
          unfold scanU32OrEq; rw [dite_eq_left hchk, dite_eq_left hlt]; exact ite_eq_left hhit)
      else
        let hfit := scanRange4OkU64_fit hsz hlt hparts.2.2
        let found := scanU32OrEqFoundFast base target lim mem hsz hfit i1
        let accF := if found then acc1 ||| 1 else acc1
        finishOr lim accF (by
          unfold scanU32OrEq
          rw [dite_eq_left hchk, dite_eq_left hlt, ite_eq_right hhit]
          exact congrArg some (scanU32OrEqFoundFast_spec base target lim mem hsz hfit i1 acc1
            (UInt64.le_of_lt hlt)))
    else
      finishOr i1 acc1 (by
        unfold scanU32OrEq; rw [dite_eq_left hchk, dite_eq_right hlt])
  else kFail hi mem (by
    unfold execScanU32OrEqHiLin
    simp only [hsIdx, hsLim, hsBase, hsTgt, hsAcc, ↓reduceDIte, ← hi0, ← hlim, ← hbase,
      ← htgt, ← hacc]
    have hn : scanU32OrEq desc.idx32 i0 lim base target acc0 mem = none := by
      unfold scanU32OrEq; exact dite_eq_right_of_eq_false (eq_false hchk)
    rw [hn])

/-- Non-CPS zero-allocation `scanU32ShlEq` tail loop returning a single unboxed `UInt64` `iF`. -/
def scanU32ShlEqIdxFast (base target maskSh lim : UInt64) (sh : UInt8)
    (mem : @& ByteArray) (hsz : mem.size < USize.size)
    (hfit : base.toNat + lim.toNat * 4 ≤ mem.size) (i : UInt64) : UInt64 :=
  if hlt : i < lim then
    let v := ld4 mem (scanU32Addr base i).toUSize (scanRange4_addr_ok hfit hsz hlt) hsz
    if ((v <<< sh.toUInt64) &&& maskSh) == target then i
    else scanU32ShlEqIdxFast base target maskSh lim sh mem hsz hfit (i + 1)
  else i
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt

public theorem scanU32ShlEqIdxFast_spec (base target maskSh lim : UInt64) (sh : UInt8)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : base.toNat + lim.toNat * 4 ≤ mem.size) (i : UInt64) :
    let iF := scanU32ShlEqIdxFast base target maskSh lim sh mem hsz hfit i
    scanU32ShlEqCore base target maskSh lim sh mem hsz hfit i = (decide (iF < lim), iF) := by
  dsimp only; rw [scanU32ShlEqCore_eq_unfold, scanU32ShlEqIdxFast]
  by_cases hlt : i < lim
  · simp only [hlt, ↓reduceDIte]
    by_cases hw : (((ld4 mem (scanU32Addr base i).toUSize
        (scanRange4_addr_ok hfit hsz hlt) hsz <<< sh.toUInt64) &&& maskSh) == target) = true
    · simp only [hw, ↓reduceIte, decide_eq_true hlt]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      exact scanU32ShlEqIdxFast_spec base target maskSh lim sh mem hsz hfit (i + 1)
  · simp only [hlt, ↓reduceDIte, decide_false]
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt

/-- Fast specialized `u32` equality scan (`sh = 0, maskSh = 0xffffffff`): zero shift/mask. -/
def scanU32EqIdxFast (base target lim : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hfit : base.toNat + lim.toNat * 4 ≤ mem.size)
    (i : UInt64) : UInt64 :=
  if hlt : i < lim then
    let v := ld4 mem (scanU32Addr base i).toUSize (scanRange4_addr_ok hfit hsz hlt) hsz
    if v == target then i
    else scanU32EqIdxFast base target lim mem hsz hfit (i + 1)
  else i
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt

private theorem scanU32EqIdxFast_eq (base target lim : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfit : base.toNat + lim.toNat * 4 ≤ mem.size)
    (i : UInt64) :
    scanU32EqIdxFast base target lim mem hsz hfit i =
      scanU32ShlEqIdxFast base target 0xffffffff lim 0 mem hsz hfit i := by
  rw [scanU32EqIdxFast, scanU32ShlEqIdxFast]
  by_cases hlt : i < lim
  · simp only [hlt, ↓reduceDIte]
    have hm : (ld4 mem (scanU32Addr base i).toUSize (scanRange4_addr_ok hfit hsz hlt) hsz <<<
        (0 : UInt8).toUInt64) &&& 0xffffffff =
        ld4 mem (scanU32Addr base i).toUSize (scanRange4_addr_ok hfit hsz hlt) hsz := by
      have hlt32 : (ld4 mem (scanU32Addr base i).toUSize
          (scanRange4_addr_ok hfit hsz hlt) hsz).toNat < 2 ^ 32 := by
        unfold ld4; exact UInt32.toNat_lt _
      apply UInt64.toNat.inj
      rw [UInt64.toNat_and, UInt64.toNat_shiftLeft]
      change (((ld4 mem _ _ hsz).toNat <<< 0) % 2 ^ 64) &&& (2 ^ 32 - 1) = (ld4 mem _ _ hsz).toNat
      rw [Nat.shiftLeft_zero, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt hlt32]
    rw [hm]; split
    · rfl
    · exact scanU32EqIdxFast_eq base target lim mem hsz hfit (i + 1)
  · simp only [hlt, ↓reduceDIte]
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt

@[inline] def execScanU32ShlEqHiCPS {α : Type} (desc : @& ScanU32ShlEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execScanU32ShlEqHiLin desc hi mem hhi = .ok ex hi' mem') →
        α)
    (kFail : (hi' mem' : ByteArray) →
      execScanU32ShlEqHiLin desc hi mem hhi = .fallback hi' mem' → α) : α :=
  withScanSlotU hi hhi desc.sIdx
    (fun h => kFail hi mem (by unfold execScanU32ShlEqHiLin; simp only [h, ↓reduceDIte]))
    fun i0 hsIdx hi0 =>
  withScanSlotU hi hhi desc.sLim
    (fun h => kFail hi mem (by unfold execScanU32ShlEqHiLin; simp only [hsIdx, h, ↓reduceDIte]))
    fun lim hsLim hlim =>
  withScanSlotU hi hhi desc.sBase
    (fun h => kFail hi mem (by
      unfold execScanU32ShlEqHiLin; simp only [hsIdx, hsLim, h, ↓reduceDIte]))
    fun base hsBase hbase =>
  withScanSlotU hi hhi desc.sTarget
    (fun h => kFail hi mem (by
      unfold execScanU32ShlEqHiLin; simp only [hsIdx, hsLim, hsBase, h, ↓reduceDIte]))
    fun target hsTgt htgt =>
  if hand : desc.isAndNz then
    let sVal := desc.andNzValSlot
    if hsValU : scanSlotByteOkU hi.usize sVal then
      have hsVal : desc.andNzValSlot.toNat * 8 + 7 < hi.size :=
        (scanSlotByteOkU_iff hhi desc.andNzValSlot).mp hsValU
      if hchk : checkScanU32AndNzBounds desc.idx32 desc.andNzStride i0 lim base mem then
        have hsz : mem.size < USize.size := by
          by_cases h : mem.size < USize.size; exact h
          simp [checkScanU32AndNzBounds, h] at hchk
        have hparts : scanStrideNoWrapB desc.idx32 desc.andNzStride i0 lim = true ∧
            scanAddr4OkU64 mem.size.toUInt64 (scanU32Addr base i0) = true ∧
            scanRange4OkU64 mem.size.toUInt64 (i0 + desc.andNzStride) lim base = true := by
          simpa [checkScanU32AndNzBounds, hsz, scanMemU64Size_eq_toUInt64 hsz,
            Bool.and_eq_true, and_assoc] using hchk
        have hsw := scanStrideNoWrapB_bounds hparts.1
        let finishAnd (found : Bool) (iF vF : UInt64)
            (hres : scanU32AndNz desc.idx32 desc.andNzStride desc.andNzMask i0 lim base mem =
              some (found, iF, vF)) : α :=
          let r1 := frameSetSzHi hi.size hhi hi rfl desc.sIdx iF hsIdx
          let hi1 := if found then (frameSetSzHi hi.size hhi r1.1 r1.2 sVal vF hsVal).1 else r1.1
          let ex := if found then desc.foundOff else desc.exitOff
          kOk (USize.ofNat ex) hi1 mem ⟨ex, rfl, by
            unfold execScanU32ShlEqHiLin execScanU32ShlEqStep; dsimp only
            simp only [hsIdx, hsLim, hsBase, hsTgt, hand, hsVal, ↓reduceDIte, ↓reduceIte,
              ← hi0, ← hlim, ← hbase, hres]
            cases found <;> rfl⟩
        let v0 := ld4 mem (scanU32Addr base i0).toUSize (scanAddr4OkU64_lt hsz hparts.2.1) hsz
        if hv0 : (v0 &&& desc.andNzMask) != 0 then
          finishAnd true i0 v0 (by
            unfold scanU32AndNz; rw [dite_eq_left hchk]; exact ite_eq_left hv0)
        else
          let i1 := i0 + desc.andNzStride
          if hlt1 : i1 < lim then
            let hfit := scanRange4OkU64_fit hsz hlt1 hparts.2.2
            let iF := scanU32AndNzIdxFast base desc.andNzMask desc.andNzStride lim
              hsw.1 hsw.2.2.2.1 mem hsz hfit i1
            if hltF : iF < lim then
              let vF := ld4 mem (scanU32Addr base iF).toUSize
                (scanRange4_addr_ok hfit hsz hltF) hsz
              finishAnd true iF vF (by
                unfold scanU32AndNz
                rw [dite_eq_left hchk, ite_eq_right hv0, dite_eq_left hlt1, dite_eq_left hltF])
            else
              finishAnd false iF 0 (by
                unfold scanU32AndNz
                rw [dite_eq_left hchk, ite_eq_right hv0, dite_eq_left hlt1, dite_eq_right hltF])
          else
            finishAnd false i1 0 (by
              unfold scanU32AndNz
              rw [dite_eq_left hchk, ite_eq_right hv0, dite_eq_right hlt1])
      else kFail hi mem (by
        unfold execScanU32ShlEqHiLin execScanU32ShlEqStep; dsimp only
        simp only [hsIdx, hsLim, hsBase, hsTgt, hand, hsVal, ↓reduceDIte, ↓reduceIte,
          ← hi0, ← hlim, ← hbase]
        have hn : scanU32AndNz desc.idx32 desc.andNzStride desc.andNzMask i0 lim base mem =
            none := by
          unfold scanU32AndNz; exact dite_eq_right_of_eq_false (eq_false hchk)
        rw [hn])
    else kFail hi mem (by
      have hnVal : ¬ desc.andNzValSlot.toNat * 8 + 7 < hi.size :=
        fun h => hsValU ((scanSlotByteOkU_iff hhi desc.andNzValSlot).mpr h)
      unfold execScanU32ShlEqHiLin execScanU32ShlEqStep; dsimp only
      simp only [hsIdx, hsLim, hsBase, hsTgt, hand, hnVal, ↓reduceDIte, ↓reduceIte])
  else if hne : desc.isNeSent then
    if hnw0 : i0 < 0xffffffffffffffff then
      let i1 := i0 + 1
      if hchk : checkScanU32ShlEqBounds false false i1 lim base mem then
        have hsz : mem.size < USize.size := by
          by_cases h : mem.size < USize.size; exact h
          simp [checkScanU32ShlEqBounds, h] at hchk
        let finishNe (found : Bool) (iF : UInt64)
            (hres : scanU32ShlEq false false 0 0xffffffff i1 lim base desc.maskSh mem =
              some (found, iF)) : α :=
          let hi1 := Frame.set hi desc.sIdx iF hsIdx hhi
          let ex := if found then desc.foundOff else desc.exitOff
          kOk (USize.ofNat ex) hi1 mem ⟨ex, rfl, by
            unfold execScanU32ShlEqHiLin execScanU32ShlEqStep
            simp only [hsIdx, hsLim, hsBase, hsTgt, hand, hne, hnw0, Bool.false_eq_true,
              ↓reduceDIte, ↓reduceIte, ← hi0, ← hlim, ← hbase, i1, hres]; rfl⟩
        if hlt : i1 < lim then
          have hok : scanRange4OkU64 mem.size.toUInt64 i1 lim base = true := by
            have hltD : decide (i1 < lim) = true := decide_eq_true hlt
            exact (by
              simpa [checkScanU32ShlEqBounds, hsz, hltD, scanMemU64Size_eq_toUInt64 hsz,
                Bool.and_eq_true] using hchk)
          let hfit := scanRange4OkU64_fit hsz hlt hok
          let iF := scanU32EqIdxFast base desc.maskSh lim mem hsz hfit i1
          have hiFEq : iF = scanU32ShlEqIdxFast base desc.maskSh 0xffffffff lim 0
              mem hsz hfit i1 := by exact scanU32EqIdxFast_eq ..
          finishNe (decide (iF < lim)) iF (by
            unfold scanU32ShlEq
            rw [dite_eq_left hchk, dite_eq_right Bool.false_ne_true, dite_eq_left hlt, hiFEq]
            exact congrArg some (scanU32ShlEqIdxFast_spec base desc.maskSh 0xffffffff lim 0
              mem hsz hfit i1))
        else
          finishNe false i1 (by
            unfold scanU32ShlEq
            rw [dite_eq_left hchk, dite_eq_right Bool.false_ne_true, dite_eq_right hlt])
      else kFail hi mem (by
        unfold execScanU32ShlEqHiLin execScanU32ShlEqStep
        simp only [hsIdx, hsLim, hsBase, hsTgt, hand, hne, hnw0, Bool.false_eq_true,
          ↓reduceDIte, ↓reduceIte, ← hi0, ← hlim, ← hbase]
        have hn : scanU32ShlEq false false 0 0xffffffff i1 lim base desc.maskSh mem = none := by
          unfold scanU32ShlEq; exact dite_eq_right_of_eq_false (eq_false hchk)
        rw [hn])
    else kFail hi mem (by
      unfold execScanU32ShlEqHiLin execScanU32ShlEqStep
      simp only [hsIdx, hsLim, hsBase, hsTgt, hand, hne, hnw0, Bool.false_eq_true,
        ↓reduceDIte, ↓reduceIte, ← hi0])
  else
  if hchk : checkScanU32ShlEqBounds desc.idx32 desc.isRotated i0 lim base mem then
    have hsz : mem.size < USize.size := by
      by_cases h : mem.size < USize.size; exact h
      simp [checkScanU32ShlEqBounds, h] at hchk
    let finishShl (found : Bool) (iF : UInt64)
        (hres : scanU32ShlEq desc.idx32 desc.isRotated desc.sh desc.maskSh i0 lim base target mem =
          some (found, iF)) : α :=
      let iOut := if found && desc.postInc then iF + 1 else iF
      let hi1 := Frame.set hi desc.sIdx iOut hsIdx hhi
      let ex := if found then desc.foundOff else desc.exitOff
      kOk (USize.ofNat ex) hi1 mem ⟨ex, rfl, by
        unfold execScanU32ShlEqHiLin execScanU32ShlEqStep
        simp only [hsIdx, hsLim, hsBase, hsTgt, hand, hne, Bool.false_eq_true, ↓reduceDIte,
          ↓reduceIte, ← hi0, ← hlim, ← hbase, ← htgt, hres]; rfl⟩
    if hrot : desc.isRotated then
      have hparts : scanIdxNoWrapB desc.idx32 i0 lim = true ∧
          scanAddr4OkU64 mem.size.toUInt64 (scanU32Addr base i0) = true ∧
          scanRange4OkU64 mem.size.toUInt64 (i0 + 1) lim base = true := by
        simpa [checkScanU32ShlEqBounds, hsz, hrot, scanMemU64Size_eq_toUInt64 hsz,
          Bool.and_eq_true, and_assoc] using hchk
      let v0 := ld4 mem (scanU32Addr base i0).toUSize (scanAddr4OkU64_lt hsz hparts.2.1) hsz
      let w0 := (v0 <<< desc.sh.toUInt64) &&& desc.maskSh
      if hw0 : w0 == target then
        finishShl true i0 (by
          unfold scanU32ShlEq; rw [dite_eq_left hchk, dite_eq_left hrot]; exact ite_eq_left hw0)
      else
        let i1 := i0 + 1
        if hlt : i1 < lim then
          let hfit := scanRange4OkU64_fit hsz hlt hparts.2.2
          let iF := if hEq : desc.sh == 0 && desc.maskSh == 0xffffffff then
              scanU32EqIdxFast base target lim mem hsz hfit i1
            else
              scanU32ShlEqIdxFast base target desc.maskSh lim desc.sh mem hsz hfit i1
          have hiFEq : iF = scanU32ShlEqIdxFast base target desc.maskSh lim desc.sh
              mem hsz hfit i1 := by
            dsimp only [iF]; split
            · rename_i hEq
              simp only [Bool.and_eq_true, beq_iff_eq] at hEq
              rw [hEq.1, hEq.2]; exact scanU32EqIdxFast_eq ..
            · rfl
          finishShl (decide (iF < lim)) iF (by
            unfold scanU32ShlEq
            rw [dite_eq_left hchk, dite_eq_left hrot, ite_eq_right hw0, dite_eq_left hlt, hiFEq]
            exact congrArg some (scanU32ShlEqIdxFast_spec base target desc.maskSh lim desc.sh
              mem hsz hfit i1))
        else
          finishShl false i1 (by
            unfold scanU32ShlEq
            rw [dite_eq_left hchk, dite_eq_left hrot, ite_eq_right hw0, dite_eq_right hlt])
    else
      if hlt : i0 < lim then
        have hok : scanRange4OkU64 mem.size.toUInt64 i0 lim base = true := by
          have hltD : decide (i0 < lim) = true := decide_eq_true hlt
          exact (by
            simpa [checkScanU32ShlEqBounds, hsz, hrot, hltD,
              scanMemU64Size_eq_toUInt64 hsz, Bool.and_eq_true] using hchk :
            _ ∧ scanRange4OkU64 mem.size.toUInt64 i0 lim base = true).2
        let hfit := scanRange4OkU64_fit hsz hlt hok
        let iF := scanU32ShlEqIdxFast base target desc.maskSh lim desc.sh mem hsz hfit i0
        finishShl (decide (iF < lim)) iF (by
          unfold scanU32ShlEq
          rw [dite_eq_left hchk, dite_eq_right hrot, dite_eq_left hlt]
          exact congrArg some (scanU32ShlEqIdxFast_spec base target desc.maskSh lim desc.sh
            mem hsz hfit i0))
      else
        finishShl false i0 (by
          unfold scanU32ShlEq; rw [dite_eq_left hchk, dite_eq_right hrot, dite_eq_right hlt])
  else kFail hi mem (by
    unfold execScanU32ShlEqHiLin execScanU32ShlEqStep
    simp only [hsIdx, hsLim, hsBase, hsTgt, hand, hne, Bool.false_eq_true, ↓reduceDIte,
      ↓reduceIte, ← hi0, ← hlim, ← hbase, ← htgt]
    have hn : scanU32ShlEq desc.idx32 desc.isRotated desc.sh desc.maskSh i0 lim base target mem =
        none := by
      unfold scanU32ShlEq; exact dite_eq_right_of_eq_false (eq_false hchk)
    rw [hn])

/-- Zero-allocation, pure-`USize` CPS flat-`ByteArray` executor for `ScanKernelDesc` (`subop = 2`).
Inlines into 6-arg `stepPackLimbStdK` and delegates loops to non-CPS single-return helpers
(`0` heap allocations, `O(1)` stack depth). -/
@[inline] def execScanKernelHiCPS {α : Type} (desc : @& ScanKernelDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execScanKernelHiLin desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execScanKernelHiLin desc hi mem hhi = .fallback hi' mem' → α) : α :=
  match desc with
  | .u64AndNz d => execScanU64HiCPS d hi mem hhi kOk kFail
  | .u8Ws d => execScanU8WsHiCPS d hi mem hhi kOk kFail
  | .u8Dec d => execScanU8DecHiCPS d hi mem hhi kOk kFail
  | .u8WsRot d => execScanU8WsRotHiCPS d hi mem hhi kOk kFail
  | .u32OrEq d => execScanU32OrEqHiCPS d hi mem hhi kOk kFail
  | .u32ShlEq d => execScanU32ShlEqHiCPS d hi mem hhi kOk kFail

public theorem execScanKernelHiCPS_eq {α : Type} (desc : ScanKernelDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execScanKernelHiLin desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execScanKernelHiLin desc hi mem hhi = .fallback hi' mem' → α) :
    execScanKernelHiCPS desc hi mem hhi kOk kFail =
      scanLinOutDispatch (execScanKernelHiLin desc hi mem hhi) kOk kFail := by
  have hOk := fun {exitOffU hi' mem'} h =>
    scanLinOutDispatch_okEx kOk kFail (exitOffU := exitOffU) (hi' := hi') (mem' := mem') h
  have hFl := fun {hi' mem'} h =>
    scanLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  cases desc with
  | u64AndNz d =>
    unfold execScanKernelHiCPS execScanU64HiCPS
    refine withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ => ?_
    split
    · split
      · extract_lets; split
        · exact hOk _
        · split
          · extract_lets; split <;> exact hOk _
          · exact hOk _
      · exact hFl _
    · exact hFl _
  | u8Ws d =>
    unfold execScanKernelHiCPS execScanU8WsHiCPS
    refine withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ => ?_
    split
    · split
      · dsimp only; split
        · split
          · exact hOk _
          · split <;> exact hOk _
        · exact hFl _
      · exact hFl _
    · exact hFl _
  | u8Dec d =>
    unfold execScanKernelHiCPS execScanU8DecHiCPS
    refine withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ => ?_
    split
    · split
      · exact hOk _
      · dsimp only; split
        · exact hOk _
        · exact hFl _
    · exact hFl _
  | u8WsRot d =>
    unfold execScanKernelHiCPS execScanU8WsRotHiCPS
    refine withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ => ?_
    split
    · split
      · extract_lets; split
        · exact hOk _
        · split <;> exact hOk _
      · exact hFl _
    · exact hFl _
  | u32OrEq d =>
    unfold execScanKernelHiCPS execScanU32OrEqHiCPS
    refine withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ => ?_
    split
    · extract_lets; split
      · split
        · exact hOk _
        · exact hOk _
      · exact hOk _
    · exact hFl _
  | u32ShlEq d =>
    unfold execScanKernelHiCPS execScanU32ShlEqHiCPS
    refine withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ => ?_
    split
    · dsimp only; split
      · split
        · split
          · exact hOk _
          · split
            · split <;> exact hOk _
            · exact hOk _
        · exact hFl _
      · exact hFl _
    · split
      · split
        · extract_lets; split
          · split <;> exact hOk _
          · exact hFl _
        · exact hFl _
      · split
        · extract_lets; split
          · extract_lets; split
            · exact hOk _
            · split <;> exact hOk _
          · split <;> exact hOk _
        · exact hFl _


end

end LeanQbe.T.FastInterp
