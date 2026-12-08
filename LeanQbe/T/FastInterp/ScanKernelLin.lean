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
          match scanU32ShlEq desc.idx32 desc.isRotated desc.sh desc.maskSh
              i0 lim base target mem with
          | none => .fallback hi mem
          | some (found, iFinal) =>
            let hi1 := Frame.set hi desc.sIdx iFinal hsIdx hhi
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
          cases scanU32ShlEq .. <;> rfl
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


end

end LeanQbe.T.FastInterp
