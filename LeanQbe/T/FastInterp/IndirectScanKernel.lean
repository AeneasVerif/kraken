/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Frame
public import LeanQbe.T.FastInterp.FuseLive

/-!
# Generic Pure-Lean Indirect Table-Scan Kernels (`LeanQbe.T.FastInterp.IndirectScanKernel`)
Standalone M1-clean (zero proof imports, zero `@[extern]`, zero `unsafe`, zero `partial`)
generic stdlib indirect-indexed scan kernels (`subop = 6`):
- **Mode A (`u32U8Scan`)**: `u32` array -> `u8`/`i8` table lookup scan
  (`kitten_propagate` replacement scan & `kissat_search_propagate` `jvge`/`jvgt` scan).
- **Mode B1 (`i32AbsI8Scan`)**: signed `i32` literal stream -> `|lit|` `i8` signed-value scan
  (LRAT `lb_rup_check` / `lb_rat_check` `rupInner` and Phase-1 clause scan).
- **Mode B2 (`i32AbsClear`)**: signed `i32` literal stream -> `mem8[vb + |lit|] = 0` clear
  (LRAT `lb_rup_check` / `lb_rat_check` trail backtrack clear; two-pass non-aliasing guard).
- **Mode C (`u32U32Count`)**: `u32` array -> guarded `u32` table equality count
  (`kissat_walk_break_value`).
- **Mode D (`link32U8Skip`)**: linked-list `u32` pair `(next, word)` -> masked `u8` table skip
  (`kitten_propagate` & `kitten_flip_literal` blocker-true watch skip).
-/

namespace LeanQbe.T.FastInterp
set_option autoImplicit false
@[expose] public section

/-! ## 1. Descriptors & Arithmetic Helpers -/
/-- Mode A: `u32` array -> `u8`/`i8` table lookup scan (`cmpKind`: 0=`!=imm`, 1=`==imm`,
2=`jvge`, 3=`jvgt`). -/
structure IndU32U8Desc where
  sIdx : Slot
  sLim : Slot
  sArr : Slot
  sTbl : Slot
  sCand : Slot
  sOff? : Option Slot
  sVal? : Option Slot
  cmpKind : UInt8
  imm : UInt64
  idx32 : Bool
  headerOff : Nat
  foundOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Mode B3 (`watchSkip`): blocker-satisfied binary & large watch compactor. -/
structure IndWatchSkipDesc where
  sP : Slot
  sQ : Slot
  sEnd : Slot
  sWstk : Slot
  sVals : Slot
  sW0 : Slot
  sCref : Slot
  sBlk : Slot
  sVptr : Slot
  sBv : Slot
  binMask : UInt64
  litMask : UInt64
  headerOff : Nat
  largeUnsatOff : Nat
  binUnsatOff : Nat
  endOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Mode C2 (`watchCount`): stride-1/2 tagged watch counter. -/
structure IndWatchCountDesc where
  sIdx : Slot
  sLim : Slot
  sBase : Slot
  sCnt : Slot
  maskBit : UInt64
  maskCnt : UInt64
  headerOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Mode B1: signed `i32` stream -> `i8` signed-value scan (`rupInner` / Phase-1). -/
structure IndI32AbsScanDesc where
  sP : Slot
  sVb : Slot
  sLit32 : Slot
  sLit : Slot
  sSign : Slot
  sIdx : Slot
  sVal : Slot
  sValOut : Slot
  sUnit? : Option Slot
  headerOff : Nat
  nonNegOff : Nat
  zeroOff : Nat
  failOff : Nat
  watchSkip? : Option IndWatchSkipDesc := none
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Canonical `IndI32AbsScanDesc` carrier wrapping an `IndWatchSkipDesc`. -/
def IndI32AbsScanDesc.ofWatchSkip (ws : IndWatchSkipDesc) : IndI32AbsScanDesc :=
  { sP := 0, sVb := 0, sLit32 := 0, sLit := 0, sSign := 0, sIdx := 0, sVal := 0, sValOut := 0,
    sUnit? := some 0, headerOff := ws.headerOff, nonNegOff := ws.largeUnsatOff,
    zeroOff := ws.binUnsatOff, failOff := ws.endOff, watchSkip? := some ws }
/-- Mode B2: signed `i32` stream -> `mem8[vb + |lit|] = 0` clear (backtrack). -/
structure IndI32AbsClearDesc where
  sP : Slot
  sEnd : Slot
  sVb : Slot
  headerOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Mode C: `u32` array -> guarded `u32` table equality count (`kissat_walk_break_value`). -/
structure IndU32U32CountDesc where
  sIdx : Slot
  sLim : Slot
  sBase1 : Slot
  sOff1 : Slot
  sBound : Slot
  sBase2 : Slot
  sOff2 : Slot
  sAcc : Slot
  imm : UInt64
  maskAcc : UInt64
  headerOff : Nat
  exitSkipOff : Nat
  exitHitOff : Nat
  watchCount? : Option IndWatchCountDesc := none
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Canonical `IndU32U32CountDesc` carrier wrapping an `IndWatchCountDesc`. -/
def IndU32U32CountDesc.ofWatchCount (wc : IndWatchCountDesc) : IndU32U32CountDesc :=
  { sIdx := 0, sLim := 0, sBase1 := 0, sOff1 := 0, sBound := 0, sBase2 := 0, sOff2 := 0,
    sAcc := 0, imm := 0, maskAcc := 0, headerOff := wc.headerOff,
    exitSkipOff := wc.exitOff, exitHitOff := wc.exitOff, watchCount? := some wc }
/-- Mode D: linked-list `u32` pair -> masked `u8` table skip (`kitten_propagate` /
`kitten_flip_literal`). -/
structure IndLink32U8Desc where
  sW : Slot
  sPrev : Slot
  sVis : Slot
  sLink : Slot
  sTbl : Slot
  sNxt : Slot
  sWb : Slot
  sP0 : Slot
  sP1 : Slot
  sBv? : Option Slot
  sPv? : Option Slot
  sBvv? : Option Slot
  sSkip? : Option Slot
  mask : UInt64
  imm : UInt64
  sent : UInt64
  isTopTested : Bool
  headerOff : Nat
  breakOff : Nat
  endOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Unified `IndirectScanKernel` (`subop = 6`) descriptor. -/
inductive IndirectScanDesc where
  | u32U8 (d : IndU32U8Desc)
  | i32AbsScan (d : IndI32AbsScanDesc)
  | i32AbsClear (d : IndI32AbsClearDesc)
  | u32U32Count (d : IndU32U32CountDesc)
  | link32U8 (d : IndLink32U8Desc)
  deriving DecidableEq, Repr, BEq
/-- Header offset of any `IndirectScanDesc`. -/
@[inline] def IndirectScanDesc.headerOff : IndirectScanDesc → Nat
  | .u32U8 d => d.headerOff
  | .i32AbsScan d => match d.watchSkip? with | some ws => ws.headerOff | none => d.headerOff
  | .i32AbsClear d => d.headerOff
  | .u32U32Count d => match d.watchCount? with | some wc => wc.headerOff | none => d.headerOff
  | .link32U8 d => d.headerOff
/-- Exit offsets of any `IndirectScanDesc`. -/
@[inline] def IndirectScanDesc.exitOffs : IndirectScanDesc → List Nat
  | .u32U8 d => [d.foundOff, d.exitOff]
  | .i32AbsScan d =>
    match d.watchSkip? with
    | some ws => [ws.largeUnsatOff, ws.binUnsatOff, ws.endOff]
    | none => if d.sUnit?.isSome then [d.nonNegOff, d.zeroOff, d.failOff]
              else [d.nonNegOff, d.zeroOff]
  | .i32AbsClear d => [d.exitOff]
  | .u32U32Count d =>
    match d.watchCount? with
    | some wc => [wc.exitOff]
    | none => [d.exitSkipOff, d.exitHitOff]
  | .link32U8 d => [d.breakOff, d.endOff]
/-- `O(1)` single-byte bounds check `addr < sz`. -/
@[inline] def indAddr1Ok (sz addr : UInt64) : Bool := addr < sz
/-- `O(1)` 4-byte bounds check `[addr, addr + 4) ⊆ [0, sz)`. -/
@[inline] def indAddr4Ok (sz addr : UInt64) : Bool := addr ≤ sz && 4 ≤ sz - addr
/-- Sign-extend low 32 bits to 64 bits (matches `VM.vmEvalSext 32 ~0`). -/
@[inline] def indSext32 (x : UInt64) : UInt64 :=
  (((x <<< 32).toInt64) >>> 32).toUInt64
/-- Arithmetic right shift by 63 (matches `VM.vmEvalAshrI 63 0 ~0`). -/
@[inline] def indAshr63 (x : UInt64) : UInt64 :=
  ((x <<< 0).toInt64 >>> (0 + 63 : UInt64).toInt64).toUInt64
/-- Sign-extend low 8 bits to 64 bits (matches `VM.vmEvalSext 56 ~0`). -/
@[inline] def indSext8 (x : UInt64) : UInt64 :=
  (((x <<< 56).toInt64) >>> 56).toUInt64
/-- Signed 64-bit `< 0` predicate (matches `VM.vmEvalCmp 6 0 x 0 != 0`). -/
@[inline] def indIsNeg64 (x : UInt64) : Bool :=
  decide (x.toInt64 < 0)
/-- Single `u32` element byte address `base + (idx <<< 2)`. -/
@[inline] def indU32Addr (base idx : UInt64) : UInt64 :=
  base + (idx <<< 2)
/-- Test whether byte `v` triggers the Mode A stop condition. -/
@[inline] def indU8Hit (cmpKind : UInt8) (imm v : UInt64) : Bool :=
  if cmpKind == 0 then v != imm
  else if cmpKind == 1 then v == imm
  else if cmpKind == 2 then (v &&& 0x80) == 0
  else v - 1 < 0x7f

end
public theorem indAddr1Ok_lt {memSize : Nat} {addr : UInt64}
    (hsz : memSize < USize.size) (hok : indAddr1Ok memSize.toUInt64 addr = true) :
    addr.toUSize.toNat < memSize := by
  unfold indAddr1Ok at hok; simp only [decide_eq_true_eq] at hok
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszNat : memSize.toUInt64.toNat = memSize := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hlt : addr.toNat < memSize := by
    have : addr.toNat < memSize.toUInt64.toNat := hok; omega
  have hltUsz : addr.toNat < USize.size := by omega
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hltUsz]; exact hlt
public theorem indAddr4Ok_lt {memSize : Nat} {addr : UInt64}
    (hsz : memSize < USize.size) (hok : indAddr4Ok memSize.toUInt64 addr = true) :
    addr.toUSize.toNat + 3 < memSize := by
  unfold indAddr4Ok at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszNat : memSize.toUInt64.toNat = memSize := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hle : addr.toNat ≤ memSize := by
    have : addr.toNat ≤ memSize.toUInt64.toNat := hok.1; omega
  have hdiff : (memSize.toUInt64 - addr).toNat = memSize - addr.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hok.1, hszNat]
  have h4 : 4 ≤ (memSize.toUInt64 - addr).toNat := hok.2
  have hltUsz : addr.toNat < USize.size := by omega
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hltUsz]; omega
@[expose] public section

/-! ## 2. Pure-Lean Zero-Trap Executors (`execIndirectScanHi`) -/
/-- Helper: write slot `s` in `hi` preserving `out.size = sz`. -/
@[inline] def indSetSz (sz : Nat) (hlim : sz < USize.size) (hi : ByteArray)
    (hsz : hi.size = sz) (s : Slot) (v : UInt64) (hs : s.toNat * 8 + 7 < sz) :
    { out : ByteArray // out.size = sz } :=
  let hs' : Frame.SlotOk hi s := by unfold Frame.SlotOk; omega
  let hhi : hi.size < USize.size := hsz ▸ hlim
  ⟨Frame.set hi s v hs' hhi, (Frame.set_size hi s v hs' hhi).trans hsz⟩
/-- Helper: optionally write slot `s?` in `hi` preserving `out.size = sz`. -/
@[inline] def indSetOptSz (sz : Nat) (hlim : sz < USize.size) (hi : ByteArray)
    (hsz : hi.size = sz) (s? : Option Slot) (v : UInt64) :
    Option { out : ByteArray // out.size = sz } :=
  match s? with
  | none => some ⟨hi, hsz⟩
  | some s =>
    if hs : s.toNat * 8 + 7 < sz then some (indSetSz sz hlim hi hsz s v hs) else none
/-- Mode A core loop (`u32_u8_scan`), rotated (always runs iteration `i` first).
Returns `some (found, iFinal, candFinal, valFinal)` or `none` if any load is OOB. -/
def indU32U8Core (idx32 hasOff : Bool) (cmpKind : UInt8) (arr tbl off lim imm : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (i : UInt64) :
    Option (Bool × UInt64 × UInt64 × UInt64) :=
  let sz := mem.size.toUInt64
  let idxEff := if hasOff then off + i else i
  let a4 := indU32Addr arr idxEff
  if h4 : indAddr4Ok sz a4 then
    let cand := ld4 mem a4.toUSize (indAddr4Ok_lt hsz h4) hsz
    let a1 := tbl + cand
    if h1 : indAddr1Ok sz a1 then
      let v := ld1 mem a1.toUSize (indAddr1Ok_lt hsz h1)
      if indU8Hit cmpKind imm v then
        some (true, i, cand, v)
      else
        if hnw : (if idx32 then i < 0xffffffff else i < 0xffffffffffffffff) then
          let i1 := i + 1
          if _hlt : i1 < lim then
            indU32U8Core idx32 hasOff cmpKind arr tbl off lim imm mem hsz i1
          else
            some (false, i1, cand, v)
        else none else none else none
termination_by lim.toNat - i.toNat
decreasing_by
  have hno : i.toNat + 1 < 2 ^ 64 := by
    cases idx32 <;> simp only [Bool.false_eq_true] at hnw
    · have : i.toNat < 0xffffffffffffffff := hnw; omega
    · have : i.toNat < 0xffffffff := hnw; omega
  have hstep : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  have hltN : (i + 1).toNat < lim.toNat := _hlt
  omega
/-- Execute Mode A (`IndU32U8Desc`) on flat frame `hi` and memory `mem`. -/
@[inline] def execIndU32U8Hi (d : @& IndU32U8Desc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsIdx : d.sIdx.toNat * 8 + 7 < sz then
      if hsLim : d.sLim.toNat * 8 + 7 < sz then
        if hsArr : d.sArr.toNat * 8 + 7 < sz then
          if hsTbl : d.sTbl.toNat * 8 + 7 < sz then
            if hsCand : d.sCand.toNat * 8 + 7 < sz then
              let off? : Option UInt64 := match d.sOff? with
                | none => some 0
                | some sO =>
                  if hO : sO.toNat * 8 + 7 < sz then some (Frame.get hi sO hO hhi) else none
              match off? with
              | none => .fallback hi mem
              | some off =>
                let i0 := Frame.get hi d.sIdx hsIdx hhi
                let lim := Frame.get hi d.sLim hsLim hhi
                let arr := Frame.get hi d.sArr hsArr hhi
                let tbl := Frame.get hi d.sTbl hsTbl hhi
                match indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm
                    mem hsz i0 with
                | none => .fallback hi mem
                | some (found, iF, candF, vF) =>
                  match d.sVal? with
                  | none =>
                    let r1 := indSetSz sz hhi hi rfl d.sIdx iF hsIdx
                    let r2 := indSetSz sz hhi r1.1 r1.2 d.sCand candF hsCand
                    .ok (if found then d.foundOff else d.exitOff) r2.1 mem
                  | some sV =>
                    if hsV : sV.toNat * 8 + 7 < sz then
                      let r1 := indSetSz sz hhi hi rfl d.sIdx iF hsIdx
                      let r2 := indSetSz sz hhi r1.1 r1.2 d.sCand candF hsCand
                      let r3 := indSetSz sz hhi r2.1 r2.2 sV vF hsV
                      .ok (if found then d.foundOff else d.exitOff) r3.1 mem
                    else .fallback hi mem else .fallback hi mem else .fallback hi mem
                    else .fallback hi mem else .fallback hi mem else .fallback hi mem
                    else .fallback hi mem
/-- Exit reason for Mode B1 (`i32_abs_i8_scan`). -/
inductive IndAbsExit where
  | nonNeg
  | zero
  | fail
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Mode B1 core loop (`i32_abs_i8_scan`), fuel-bounded.
Returns `some (exitKind, pF, lit32F, litF, signF, idxF, valOutF)`. -/
def indI32AbsScanCore (vb : UInt64) (unit? : @& Option UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) :
    Nat → UInt64 → UInt64 →
    Option (IndAbsExit × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
  | 0, _, _ => none
  | fuel + 1, p, lit32 =>
    let sz := mem.size.toUInt64
    let lit := indSext32 lit32
    let sign := indAshr63 lit
    let idx := vb + ((lit ^^^ sign) - sign)
    if h1 : indAddr1Ok sz idx then
      let raw := ld1 mem idx.toUSize (indAddr1Ok_lt hsz h1)
      let sval := indSext8 raw
      let valOut := (sval ^^^ sign) - sign
      let p1 := p + 4
      if indIsNeg64 valOut then
        match unit? with
        | some u =>
          let negLit := 0 - lit
          if u == negLit then
            some (.fail, p1, negLit, lit, sign, idx, valOut)
          else if h4 : indAddr4Ok sz p1 then
            let nxt := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h4) hsz
            if nxt != 0 then
              indI32AbsScanCore vb unit? mem hsz fuel p1 nxt
            else
              some (.zero, p1, nxt, lit, sign, idx, valOut)
          else none
        | none =>
          if h4 : indAddr4Ok sz p1 then
            let nxt := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h4) hsz
            if nxt != 0 then
              indI32AbsScanCore vb none mem hsz fuel p1 nxt
            else
              some (.zero, p1, nxt, lit, sign, idx, valOut)
          else none
      else
        some (.nonNeg, p1, lit32, lit, sign, idx, valOut)
    else none
/-- Execute Mode B1 (`IndI32AbsScanDesc`) on flat frame `hi` and memory `mem`. -/
@[inline] def execIndI32AbsScanHi (d : @& IndI32AbsScanDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsP : d.sP.toNat * 8 + 7 < sz then
      if hsVb : d.sVb.toNat * 8 + 7 < sz then
        if hsL32 : d.sLit32.toNat * 8 + 7 < sz then
          if hsLit : d.sLit.toNat * 8 + 7 < sz then
            if hsSign : d.sSign.toNat * 8 + 7 < sz then
              if hsIdx : d.sIdx.toNat * 8 + 7 < sz then
                if hsValOut : d.sValOut.toNat * 8 + 7 < sz then
                  let unit?? : Option (Option UInt64) := match d.sUnit? with
                    | none => some none
                    | some sU =>
                      if hU : sU.toNat * 8 + 7 < sz then some (some (Frame.get hi sU hU hhi))
                      else none
                  match unit?? with
                  | none => .fallback hi mem
                  | some unit? =>
                    let p0 := Frame.get hi d.sP hsP hhi
                    let vb := Frame.get hi d.sVb hsVb hhi
                    let lit320 := Frame.get hi d.sLit32 hsL32 hhi
                    match indI32AbsScanCore vb unit? mem hsz 65536 p0 lit320 with
                    | none => .fallback hi mem
                    | some (ex, pF, lit32F, litF, signF, idxF, valOutF) =>
                      let r1 := indSetSz sz hhi hi rfl d.sLit32 lit32F hsL32
                      let r2 := indSetSz sz hhi r1.1 r1.2 d.sLit litF hsLit
                      let r3 := indSetSz sz hhi r2.1 r2.2 d.sSign signF hsSign
                      let r4 := indSetSz sz hhi r3.1 r3.2 d.sIdx idxF hsIdx
                      let r5 := indSetSz sz hhi r4.1 r4.2 d.sValOut valOutF hsValOut
                      let r6 := indSetSz sz hhi r5.1 r5.2 d.sP pF hsP
                      match ex with
                      | .nonNeg => .ok d.nonNegOff r6.1 mem
                      | .zero =>
                        let r7 := indSetSz sz hhi r6.1 r6.2 d.sLit32 lit32F hsL32
                        .ok d.zeroOff r7.1 mem
                      | .fail =>
                        let r7 := indSetSz sz hhi r6.1 r6.2 d.sLit32 lit32F hsL32
                        .ok d.failOff r7.1 mem
                else .fallback hi mem else .fallback hi mem else .fallback hi mem
                else .fallback hi mem else .fallback hi mem else .fallback hi mem
                else .fallback hi mem else .fallback hi mem
/-- Mode B2 Pass 1: verify every `q ∈ [p, pEnd)` (step 4) computes an in-bounds `pa` disjoint
from `[p0, pEnd)`. -/
def indAbsClearCheck (p0 pEnd vb : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (q : UInt64) (hmod : (pEnd.toNat - q.toNat) % 4 = 0) : Bool :=
  if hlt : q < pEnd then
    have hq4 : q.toUSize.toNat + 3 < mem.size := by
      have hltN : q.toNat < pEnd.toNat := hlt
      have hqUszLt : q.toNat < USize.size := by omega
      have hqUsz : q.toUSize.toNat = q.toNat := by
        rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hqUszLt]
      omega
    let raw := ld4 mem q.toUSize hq4 hsz
    let lit := indSext32 raw
    let sign := indAshr63 lit
    let pa := vb + ((lit ^^^ sign) - sign)
    if pa < mem.size.toUInt64 && (pa < p0 || pEnd ≤ pa) then
      have hno : q.toNat + 4 < 2 ^ 64 := by
        have := pEnd.toNat_lt; have : q.toNat < pEnd.toNat := hlt; omega
      have _hstep : (q + 4).toNat = q.toNat + 4 := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
      indAbsClearCheck p0 pEnd vb mem hsz hend (q + 4) (by omega)
    else false
  else true
termination_by pEnd.toNat - q.toNat
decreasing_by
  have hltN : q.toNat < pEnd.toNat := hlt
  have hno : q.toNat + 4 < 2 ^ 64 := by have := pEnd.toNat_lt; omega
  have _hstep : (q + 4).toNat = q.toNat + 4 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  omega
def indAbsClearSafe (pEnd vb q : UInt64) (mem : ByteArray) : Prop :=
  ∃ (p0 : UInt64) (mem0 : ByteArray) (hsz0 : mem0.size < USize.size)
    (hend0 : pEnd.toNat ≤ mem0.size) (hmod0 : (pEnd.toNat - q.toNat) % 4 = 0),
    p0 ≤ q ∧ mem.size = mem0.size ∧
    indAbsClearCheck p0 pEnd vb mem0 hsz0 hend0 q hmod0 = true ∧
    ∀ k (hk : k < mem.size) (hk0 : k < mem0.size), q.toNat ≤ k → k < pEnd.toNat →
      mem[k]'hk = mem0[k]'hk0
theorem indAbsClearLd4Eq {pEnd q : UInt64} {mem mem0 : ByteArray}
    (hsz : mem.size < USize.size) (hsz0 : mem0.size < USize.size)
    (hend0 : pEnd.toNat ≤ mem0.size) (hszEq : mem.size = mem0.size)
    (hlt : q < pEnd) (hmod : (pEnd.toNat - q.toNat) % 4 = 0)
    (hq4 : q.toUSize.toNat + 3 < mem.size)
    (hagree : ∀ k (hk : k < mem.size) (hk0 : k < mem0.size),
      q.toNat ≤ k → k < pEnd.toNat → mem[k]'hk = mem0[k]'hk0) :
    ld4 mem q.toUSize hq4 hsz = ld4 mem0 q.toUSize (hszEq ▸ hq4) hsz0 := by
  have hltN : q.toNat < pEnd.toNat := hlt
  have hsz2 : mem0.size < 2 ^ System.Platform.numBits := hsz0
  have hqUsz : q.toUSize.toNat = q.toNat := by
    rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (by omega)
  have hq3 : q.toNat + 3 < pEnd.toNat := by omega
  have hb : ∀ (j : Nat) (hj : j < 4),
      mem[q.toUSize.toNat + j]'(by rw [hqUsz]; omega) =
        mem0[q.toUSize.toNat + j]'(by rw [hqUsz, ← hszEq]; omega) := fun j hj =>
    hagree (q.toUSize.toNat + j) (by rw [hqUsz]; omega) (by rw [hqUsz, ← hszEq]; omega)
      (by rw [hqUsz]; omega) (by rw [hqUsz]; omega)
  have hb0 : mem[q.toUSize.toNat]'(by rw [hqUsz]; omega) =
      mem0[q.toUSize.toNat]'(by rw [hqUsz, ← hszEq]; omega) := by
    simpa using hb 0 (by decide)
  dsimp only [ld4]
  congr 1
  rw [ByteArray.ugetUInt32LE_eq_bytes, ByteArray.ugetUInt32LE_eq_bytes,
    hb0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
theorem indAbsClearSafe_init (p0 pEnd vb : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (hmod : (pEnd.toNat - p0.toNat) % 4 = 0)
    (hchk : indAbsClearCheck p0 pEnd vb mem hsz hend p0 hmod = true) :
    indAbsClearSafe pEnd vb p0 mem :=
  ⟨p0, mem, hsz, hend, hmod, UInt64.le_refl p0, rfl, hchk, fun _ _ _ _ _ => rfl⟩
theorem indAbsClearSafe_ok {pEnd vb q : UInt64} {mem : ByteArray}
    (hsz : mem.size < USize.size) (_hend : pEnd.toNat ≤ mem.size)
    (hlt : q < pEnd) (hmod : (pEnd.toNat - q.toNat) % 4 = 0)
    (hq4 : q.toUSize.toNat + 3 < mem.size) (hsafe : indAbsClearSafe pEnd vb q mem) :
    indAddr1Ok mem.size.toUInt64
      (vb + ((indSext32 (ld4 mem q.toUSize hq4 hsz) ^^^
        indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz))) -
        indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz)))) = true := by
  rcases hsafe with ⟨p0, mem0, hsz0, hend0, hmod0, _, hszEq, hchk, hagree⟩
  have hld := indAbsClearLd4Eq hsz hsz0 hend0 hszEq hlt hmod hq4 hagree
  unfold indAbsClearCheck at hchk
  simp only [hlt, ↓reduceDIte] at hchk
  split at hchk
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    unfold indAddr1Ok; rw [hszEq, hld]; exact hcond.1
  · cases hchk
theorem indAbsClearSafe_step {pEnd vb q : UInt64} {mem : ByteArray}
    (hsz : mem.size < USize.size) (_hend : pEnd.toNat ≤ mem.size)
    (hlt : q < pEnd) (hmod : (pEnd.toNat - q.toNat) % 4 = 0)
    (hq4 : q.toUSize.toNat + 3 < mem.size) (hsafe : indAbsClearSafe pEnd vb q mem)
    (h1 : indAddr1Ok mem.size.toUInt64
      (vb + ((indSext32 (ld4 mem q.toUSize hq4 hsz) ^^^
        indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz))) -
        indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz)))) = true) :
    let pa := vb + ((indSext32 (ld4 mem q.toUSize hq4 hsz) ^^^
      indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz))) -
      indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz)))
    indAbsClearSafe pEnd vb (q + 4) (st1 mem pa.toUSize 0 (indAddr1Ok_lt hsz h1)) := by
  rcases hsafe with ⟨p0, mem0, hsz0, hend0, hmod0, hp0q, hszEq, hchk, hagree⟩
  have hld := indAbsClearLd4Eq hsz hsz0 hend0 hszEq hlt hmod hq4 hagree
  have hchk' := hchk; unfold indAbsClearCheck at hchk'; simp only [hlt, ↓reduceDIte] at hchk'
  split at hchk'; rotate_left; cases hchk'
  rename_i hcond; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
  have hltN : q.toNat < pEnd.toNat := hlt; have hp0qN : p0.toNat ≤ q.toNat := hp0q
  have hno : q.toNat + 4 < 2 ^ 64 := by have := pEnd.toNat_lt; omega
  have hstepN : (q + 4).toNat = q.toNat + 4 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  let pa := vb + ((indSext32 (ld4 mem q.toUSize hq4 hsz) ^^^
    indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz))) -
    indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz)))
  let mem1 := st1 mem pa.toUSize 0 (indAddr1Ok_lt hsz h1)
  have hsz1 : mem1.size = mem.size := Array.size_uset (indAddr1Ok_lt hsz h1)
  have hpaLt : pa.toUSize.toNat < mem.size := indAddr1Ok_lt hsz h1
  have hpaLtNat : pa.toNat < mem.size := by
    have husz : USize.size ≤ 2 ^ 64 := USize.size_le
    have hszNat : mem.size.toUInt64.toNat = mem.size := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hpaU : pa < mem.size.toUInt64 := by simpa [indAddr1Ok, decide_eq_true_eq] using h1
    exact Nat.lt_of_lt_of_eq hpaU hszNat
  have hpaUsz : pa.toUSize.toNat = pa.toNat := by
    have : mem.size < 2 ^ System.Platform.numBits := hsz
    rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (by omega)
  have hdisj : pa.toNat < p0.toNat ∨ pEnd.toNat ≤ pa.toNat := by
    dsimp only [pa]; rw [hld]; exact hcond.2
  refine ⟨p0, mem0, hsz0, hend0, by omega, UInt64.le_iff_toNat_le.mpr (by omega),
    hsz1.trans hszEq, hchk', fun k hk hk0 hklo hkhi => ?_⟩
  have hkm : k < mem.size := hsz1 ▸ hk
  have hget : mem1[k]'hk = mem[k]'hkm := by
    dsimp only [mem1, st1]
    change (mem.data.set pa.toUSize.toNat 0 hpaLt)[k]'(by simp only [Array.size_set]; exact hkm) =
      mem.data[k]'hkm
    exact Array.getElem_set_ne hpaLt hkm (by omega)
  exact hget.trans (hagree k hkm hk0 (by omega) hkhi)
/-- Mode B2 Pass 2: clear `mem8[vb + |sext32(ld4 q)|] := 0` for `q ∈ [p, pEnd)` step 4. -/
def indAbsClearExec (pEnd vb : UInt64) (q : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (hmod : (pEnd.toNat - q.toNat) % 4 = 0)
    (hsafe : indAbsClearSafe pEnd vb q mem) : ByteArray :=
  if hlt : q < pEnd then
    have hq4 : q.toUSize.toNat + 3 < mem.size := by
      have hltN : q.toNat < pEnd.toNat := hlt
      have hqUszLt : q.toNat < USize.size := by omega
      have hqUsz : q.toUSize.toNat = q.toNat := by
        rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hqUszLt]
      omega
    let raw := ld4 mem q.toUSize hq4 hsz
    let lit := indSext32 raw
    let sign := indAshr63 lit
    let pa := vb + ((lit ^^^ sign) - sign)
    have h1 : indAddr1Ok mem.size.toUInt64 pa = true :=
      indAbsClearSafe_ok hsz hend hlt hmod hq4 hsafe
    let mem1 := st1 mem pa.toUSize 0 (indAddr1Ok_lt hsz h1)
    have hsz1 : mem1.size = mem.size := Array.size_uset (indAddr1Ok_lt hsz h1)
    have hno : q.toNat + 4 < 2 ^ 64 := by
      have := pEnd.toNat_lt; have : q.toNat < pEnd.toNat := hlt; omega
    have _hstep : (q + 4).toNat = q.toNat + 4 := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
    indAbsClearExec pEnd vb (q + 4) mem1 (hsz1 ▸ hsz) (hsz1 ▸ hend) (by omega)
      (indAbsClearSafe_step hsz hend hlt hmod hq4 hsafe h1)
  else mem
termination_by pEnd.toNat - q.toNat
decreasing_by
  have hltN : q.toNat < pEnd.toNat := hlt
  have hno : q.toNat + 4 < 2 ^ 64 := by have := pEnd.toNat_lt; omega
  have _hstep : (q + 4).toNat = q.toNat + 4 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  omega
/-- Execute Mode B2 (`IndI32AbsClearDesc`) on flat frame `hi` and memory `mem`. -/
@[inline] def execIndI32AbsClearHi (d : @& IndI32AbsClearDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsP : d.sP.toNat * 8 + 7 < sz then
      if hsEnd : d.sEnd.toNat * 8 + 7 < sz then
        if hsVb : d.sVb.toNat * 8 + 7 < sz then
          let p0 := Frame.get hi d.sP hsP hhi
          let pEnd := Frame.get hi d.sEnd hsEnd hhi
          let vb := Frame.get hi d.sVb hsVb hhi
          if hord : p0 < pEnd && pEnd ≤ mem.size.toUInt64 && ((pEnd - p0) &&& 3) == 0 then
            have hparts : p0 < pEnd ∧ pEnd.toNat ≤ mem.size ∧ (pEnd.toNat - p0.toNat) % 4 = 0 := by
              have husz : USize.size ≤ 2 ^ 64 := USize.size_le
              have hszNat : mem.size.toUInt64.toNat = mem.size := by
                rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hord
              have hlt : p0 < pEnd := hord.1.1
              have hle : p0 ≤ pEnd := UInt64.le_of_lt hlt
              have hend : pEnd.toNat ≤ mem.size := by
                have : pEnd.toNat ≤ mem.size.toUInt64.toNat := hord.1.2; omega
              have hsub : (pEnd - p0).toNat = pEnd.toNat - p0.toNat :=
                UInt64.toNat_sub_of_le pEnd p0 hle
              have hm4 : (pEnd.toNat - p0.toNat) % 4 = 0 := by
                have heq := congrArg UInt64.toNat hord.2
                rw [UInt64.toNat_and, hsub] at heq
                change ((pEnd.toNat - p0.toNat) &&& (2 ^ 2 - 1)) = 0 at heq
                rwa [Nat.and_two_pow_sub_one_eq_mod] at heq
              exact ⟨hlt, hend, hm4⟩
            if hchk : indAbsClearCheck p0 pEnd vb mem hsz hparts.2.1 p0 hparts.2.2 then
              let mem' := indAbsClearExec pEnd vb p0 mem hsz hparts.2.1 hparts.2.2
                (indAbsClearSafe_init p0 pEnd vb mem hsz hparts.2.1 hparts.2.2 hchk)
              let hi' := Frame.set hi d.sP pEnd hsP hhi
              .ok d.exitOff hi' mem'
            else .fallback hi mem else .fallback hi mem else .fallback hi mem
            else .fallback hi mem else .fallback hi mem else .fallback hi mem
/-- Mode C core loop (`u32_u32_count`), rotated (`i < lim` checked on backedge).
Returns `some (lastWasHit, iFinal, accFinal)`. -/
def indU32U32CountCore (base1 off1 bound base2 off2 imm maskAcc lim : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (i acc : UInt64) :
    Option (Bool × UInt64 × UInt64) :=
  let sz := mem.size.toUInt64
  let a1 := indU32Addr base1 (off1 + i)
  if h1 : indAddr4Ok sz a1 then
    let c := ld4 mem a1.toUSize (indAddr4Ok_lt hsz h1) hsz
    if c < bound then
      let a2 := indU32Addr base2 (off2 + c)
      if h2 : indAddr4Ok sz a2 then
        let w := ld4 mem a2.toUSize (indAddr4Ok_lt hsz h2) hsz
        let acc1 := if w == imm then (acc + 1) &&& maskAcc else acc
        if hnw : i < 0xffffffffffffffff then
          let i1 := i + 1
          if _hlt : i1 < lim then
            indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz i1 acc1
          else some (true, i1, acc1)
        else none else none
    else
      if hnw : i < 0xffffffffffffffff then
        let i1 := i + 1
        if _hlt : i1 < lim then
          indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz i1 acc
        else some (false, i1, acc)
      else none else none
termination_by lim.toNat - i.toNat
decreasing_by
  all_goals
    have hno : i.toNat + 1 < 2 ^ 64 := by have : i.toNat < 0xffffffffffffffff := hnw; omega
    have hstep : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
    have hltN : (i + 1).toNat < lim.toNat := _hlt
    omega
/-- Execute Mode C (`IndU32U32CountDesc`) on flat frame `hi` and memory `mem`. -/
@[inline] def execIndU32U32CountHi (d : @& IndU32U32CountDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsIdx : d.sIdx.toNat * 8 + 7 < sz then
      if hsLim : d.sLim.toNat * 8 + 7 < sz then
        if hsB1 : d.sBase1.toNat * 8 + 7 < sz then
          if hsO1 : d.sOff1.toNat * 8 + 7 < sz then
            if hsBnd : d.sBound.toNat * 8 + 7 < sz then
              if hsB2 : d.sBase2.toNat * 8 + 7 < sz then
                if hsO2 : d.sOff2.toNat * 8 + 7 < sz then
                  if hsAcc : d.sAcc.toNat * 8 + 7 < sz then
                    let i0 := Frame.get hi d.sIdx hsIdx hhi
                    let lim := Frame.get hi d.sLim hsLim hhi
                    let b1 := Frame.get hi d.sBase1 hsB1 hhi
                    let o1 := Frame.get hi d.sOff1 hsO1 hhi
                    let bnd := Frame.get hi d.sBound hsBnd hhi
                    let b2 := Frame.get hi d.sBase2 hsB2 hhi
                    let o2 := Frame.get hi d.sOff2 hsO2 hhi
                    let acc0 := Frame.get hi d.sAcc hsAcc hhi
                    match indU32U32CountCore b1 o1 bnd b2 o2 d.imm d.maskAcc lim mem hsz i0 acc0
                      with
                    | none => .fallback hi mem
                    | some (hit, iF, accF) =>
                      let r1 := indSetSz sz hhi hi rfl d.sIdx iF hsIdx
                      let r2 := indSetSz sz hhi r1.1 r1.2 d.sAcc accF hsAcc
                      .ok (if hit then d.exitHitOff else d.exitSkipOff) r2.1 mem
                  else .fallback hi mem else .fallback hi mem else .fallback hi mem
                  else .fallback hi mem else .fallback hi mem else .fallback hi mem
                  else .fallback hi mem else .fallback hi mem else .fallback hi mem
/-- Result of Mode D (`link32_u8_skip`) loop. -/
structure IndLinkRes where
  isEnd : Bool
  w : UInt64
  prev : UInt64
  vis : UInt64
  nxt : UInt64
  wb : UInt64
  p0 : UInt64
  p1 : UInt64
  bv : UInt64
  pv : UInt64
  bvv : UInt64
  deriving DecidableEq, Repr, BEq
/-- Mode D core loop (`link32_u8_skip`), fuel-bounded (`65536`). -/
def indLink32U8Core (isTopTested : Bool) (link tbl mask imm sent : UInt64)
    (skip? : @& Option UInt64) (mem : @& ByteArray) (hsz : mem.size < USize.size) :
    Nat → UInt64 → UInt64 → UInt64 → Option IndLinkRes
  | 0, _, _, _ => none
  | fuel + 1, w, prev, vis =>
    if isTopTested && w == sent then
      some ⟨true, w, prev, vis, 0, 0, 0, 0, 0, 0, 0⟩
    else
      let sz := mem.size.toUInt64
      let wp0 := (w <<< 1) &&& 0xffffffff
      let p0 := link + (wp0 <<< 2)
      if h0 : indAddr4Ok sz p0 then
        let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz h0) hsz
        let wp1 := (wp0 + 1) &&& 0xffffffff
        let p1 := link + (wp1 <<< 2)
        if h1 : indAddr4Ok sz p1 then
          let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h1) hsz
          let vis1 := vis + 1
          let bv := wb &&& mask
          match skip? with
          | some skipLit =>
            if bv == skipLit then
              some ⟨false, w, prev, vis1, nxt, wb, p0, p1, bv, 0, 0⟩
            else
              let pv := tbl + bv
              if h2 : indAddr1Ok sz pv then
                let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz h2)
                if bvv != imm then
                  some ⟨false, w, prev, vis1, nxt, wb, p0, p1, bv, pv, bvv⟩
                else
                  indLink32U8Core isTopTested link tbl mask imm sent skip? mem hsz fuel nxt w vis1
              else none
          | none =>
            let pv := tbl + bv
            if h2 : indAddr1Ok sz pv then
              let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz h2)
              if bvv == imm then
                if nxt == sent then
                  some ⟨true, w, prev, vis1, nxt, wb, p0, p1, bv, pv, bvv⟩
                else
                  indLink32U8Core isTopTested link tbl mask imm sent none mem hsz fuel nxt w vis1
              else
                some ⟨false, w, prev, vis1, nxt, wb, p0, p1, bv, pv, bvv⟩
            else none else none else none
/-- Execute Mode D (`IndLink32U8Desc`) on flat frame `hi` and memory `mem`. -/
@[inline] def indSlotOptOk (sz : Nat) (s? : Option Slot) : Bool :=
  match s? with
  | none => true
  | some s => decide (s.toNat * 8 + 7 < sz)
@[inline] def execIndLink32U8Hi (d : @& IndLink32U8Desc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsW : d.sW.toNat * 8 + 7 < sz then
      if hsPrev : d.sPrev.toNat * 8 + 7 < sz then
        if hsVis : d.sVis.toNat * 8 + 7 < sz then
          if hsLink : d.sLink.toNat * 8 + 7 < sz then
            if hsTbl : d.sTbl.toNat * 8 + 7 < sz then
              if hsNxt : d.sNxt.toNat * 8 + 7 < sz then
                if hsWb : d.sWb.toNat * 8 + 7 < sz then
                  if hsP0 : d.sP0.toNat * 8 + 7 < sz then
                    if hsP1 : d.sP1.toNat * 8 + 7 < sz then
                      let skip?? : Option (Option UInt64) := match d.sSkip? with
                        | none => some none
                        | some sSk =>
                          if hSk : sSk.toNat * 8 + 7 < sz then
                            some (some (Frame.get hi sSk hSk hhi))
                          else none
                      match skip?? with
                      | none => .fallback hi mem
                      | some skip? =>
                        let w0 := Frame.get hi d.sW hsW hhi
                        let prev0 := Frame.get hi d.sPrev hsPrev hhi
                        let vis0 := Frame.get hi d.sVis hsVis hhi
                        let link := Frame.get hi d.sLink hsLink hhi
                        let tbl := Frame.get hi d.sTbl hsTbl hhi
                        match indLink32U8Core d.isTopTested link tbl d.mask d.imm d.sent skip?
                            mem hsz 65536 w0 prev0 vis0 with
                        | none => .fallback hi mem
                        | some r =>
                          if r.isEnd && d.isTopTested then
                            let r1 := indSetSz sz hhi hi rfl d.sW r.w hsW
                            let r2 := indSetSz sz hhi r1.1 r1.2 d.sPrev r.prev hsPrev
                            let r3 := indSetSz sz hhi r2.1 r2.2 d.sVis r.vis hsVis
                            .ok d.endOff r3.1 mem
                          else if hOpt : indSlotOptOk sz d.sBv? &&
                              indSlotOptOk sz d.sPv? && indSlotOptOk sz d.sBvv? then
                            let hsBv : ∀ s, d.sBv? = some s → s.toNat * 8 + 7 < sz := by
                              intro s hs; simp only [indSlotOptOk, hs, Bool.and_eq_true,
                                decide_eq_true_eq] at hOpt; exact hOpt.1.1
                            let hsPv : ∀ s, d.sPv? = some s → s.toNat * 8 + 7 < sz := by
                              intro s hs; simp only [indSlotOptOk, hs, Bool.and_eq_true,
                                decide_eq_true_eq] at hOpt; exact hOpt.1.2
                            let hsBvv : ∀ s, d.sBvv? = some s → s.toNat * 8 + 7 < sz := by
                              intro s hs; simp only [indSlotOptOk, hs, Bool.and_eq_true,
                                decide_eq_true_eq] at hOpt; exact hOpt.2
                            let r1 := indSetSz sz hhi hi rfl d.sW r.w hsW
                            let r2 := indSetSz sz hhi r1.1 r1.2 d.sPrev r.prev hsPrev
                            let r3 := indSetSz sz hhi r2.1 r2.2 d.sVis r.vis hsVis
                            let r4 := indSetSz sz hhi r3.1 r3.2 d.sNxt r.nxt hsNxt
                            let r5 := indSetSz sz hhi r4.1 r4.2 d.sWb r.wb hsWb
                            let r6 := indSetSz sz hhi r5.1 r5.2 d.sP0 r.p0 hsP0
                            let r7 := indSetSz sz hhi r6.1 r6.2 d.sP1 r.p1 hsP1
                            let r8 := match hBv : d.sBv? with
                              | none => r7
                              | some s => indSetSz sz hhi r7.1 r7.2 s r.bv (hsBv s hBv)
                            let r9 := match hPv : d.sPv? with
                              | none => r8
                              | some s => indSetSz sz hhi r8.1 r8.2 s r.pv (hsPv s hPv)
                            let r10 := match hBvv : d.sBvv? with
                              | none => r9
                              | some s => indSetSz sz hhi r9.1 r9.2 s r.bvv (hsBvv s hBvv)
                            .ok (if r.isEnd then d.endOff else d.breakOff) r10.1 mem
                          else .fallback hi mem else .fallback hi mem else .fallback hi mem
                          else .fallback hi mem else .fallback hi mem else .fallback hi mem
                          else .fallback hi mem else .fallback hi mem else .fallback hi mem
                          else .fallback hi mem else .fallback hi mem

end
public theorem ind_usize_toUInt64 {mem : ByteArray} (hsz : mem.size < USize.size) :
    mem.usize.toUInt64 = mem.size.toUInt64 := by
  have h1 : mem.usize.toNat = mem.size := by
    rw [ByteArray.usize, USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt hsz]
  have h64 : USize.size ≤ 2 ^ 64 := USize.size_le
  apply UInt64.toNat.inj
  show mem.usize.toUInt64.toNat = mem.size.toUInt64.toNat
  rw [USize.toNat_toUInt64, h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

public theorem indWatchRange4_fit {memSize : Nat} {base lim : UInt64}
    (hsz : memSize < USize.size)
    (h : (base ≤ memSize.toUInt64 && lim ≤ ((memSize.toUInt64 - base) >>> 2)) = true) :
    base.toNat + lim.toNat * 4 ≤ memSize := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszN : memSize.toUInt64.toNat = memSize := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hb : base.toNat ≤ memSize := by have : base.toNat ≤ memSize.toUInt64.toNat := h.1; omega
  have hsub : (memSize.toUInt64 - base).toNat = memSize - base.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ h.1, hszN]
  have hshr : ((memSize.toUInt64 - base) >>> 2).toNat = (memSize - base.toNat) / 4 := by
    rw [UInt64.toNat_shiftRight, show (2 : UInt64).toNat % 64 = 2 from rfl,
      Nat.shiftRight_eq_div_pow, hsub]
  have hl : lim.toNat ≤ (memSize - base.toNat) / 4 := by
    have : lim.toNat ≤ ((memSize.toUInt64 - base) >>> 2).toNat := h.2; omega
  omega
public theorem indWatchAddr4_ok {memSize : Nat} {base lim i : UInt64}
    (hfit : base.toNat + lim.toNat * 4 ≤ memSize) (hsz : memSize < USize.size) (hlt : i < lim) :
    (indU32Addr base i).toUSize.toNat + 3 < memSize := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hltN : i.toNat < lim.toNat := hlt
  have hshl : (i <<< 2).toNat = i.toNat * 4 := by
    rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hadd : (indU32Addr base i).toNat = base.toNat + i.toNat * 4 := by
    unfold indU32Addr; rw [UInt64.toNat_add, hshl]; exact Nat.mod_eq_of_lt (by omega)
  have hus : (indU32Addr base i).toUSize.toNat = base.toNat + i.toNat * 4 := by
    have : memSize < 2 ^ System.Platform.numBits := hsz
    rw [UInt64.toNat_toUSize, hadd]; exact Nat.mod_eq_of_lt (by omega)
  omega
public theorem indWatchCopy_fits {memSize : Nat} {wstk p0 q0 pEnd endV : UInt64}
    (hsz : memSize < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ memSize)
    (hq : q0 ≤ p0) (hp : p0 ≤ pEnd) (he : pEnd ≤ endV) :
    (indU32Addr wstk q0).toUSize.toNat + (pEnd - p0).toUSize.toNat * 4 ≤ memSize ∧
    (indU32Addr wstk p0).toUSize.toNat + (pEnd - p0).toUSize.toNat * 4 ≤ memSize := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsz2 : memSize < 2 ^ System.Platform.numBits := hsz
  have hqN : q0.toNat ≤ p0.toNat := hq; have hpN : p0.toNat ≤ pEnd.toNat := hp
  have heN : pEnd.toNat ≤ endV.toNat := he
  have hsub : (pEnd - p0).toNat = pEnd.toNat - p0.toNat := UInt64.toNat_sub_of_le _ _ hp
  have hsubU : (pEnd - p0).toUSize.toNat = pEnd.toNat - p0.toNat := by
    rw [UInt64.toNat_toUSize, hsub]; exact Nat.mod_eq_of_lt (by omega)
  have haddr : ∀ x : UInt64, x.toNat ≤ endV.toNat →
      (indU32Addr wstk x).toUSize.toNat = wstk.toNat + x.toNat * 4 := fun x hx => by
    have hshl : (x <<< 2).toNat = x.toNat * 4 := by
      rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hadd : (indU32Addr wstk x).toNat = wstk.toNat + x.toNat * 4 := by
      unfold indU32Addr; rw [UInt64.toNat_add, hshl]; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_toUSize, hadd]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsubU, haddr q0 (by omega), haddr p0 (by omega)]; constructor <;> omega
@[expose] public section
/-- Zero-allocation stride-1/2 watch counter loop (`watchCount`). Writes `sIdx` and `sCnt`
once on exit (`0` bounds checks inside loop). -/
def indWatchCountHiFast (sIdx sCnt : Slot) (base maskBit maskCnt lim : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size)
    (hfit : base.toNat + lim.toNat * 4 ≤ mem.size) (hi : ByteArray) (hhi : hi.size < USize.size)
    (hsIdx : Frame.SlotOk hi sIdx) (hsCnt : Frame.SlotOk hi sCnt) (i cnt : UInt64) : ByteArray :=
  if hlt : i < lim then
    let w := ld4 mem (indU32Addr base i).toUSize (indWatchAddr4_ok hfit hsz hlt) hsz
    let i' := if (w &&& maskBit) != 0 then i + 1 else i + 2
    let cnt' := (cnt + 1) &&& maskCnt
    indWatchCountHiFast sIdx sCnt base maskBit maskCnt lim mem hsz hfit hi hhi hsIdx hsCnt i' cnt'
  else
    let hi1 := Frame.set hi sIdx i hsIdx hhi
    have hsz1 := Frame.set_size hi sIdx i hsIdx hhi
    Frame.set hi1 sCnt cnt (by unfold Frame.SlotOk; rw [hsz1]; exact hsCnt) (hsz1 ▸ hhi)
termination_by lim.toNat - i.toNat
decreasing_by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hltN : i.toNat < lim.toNat := hlt
  have h1 : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (i + 2).toNat = i.toNat + 2 := by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  split <;> omega
/-- Execute Mode C2 (`IndWatchCountDesc`) on flat frame `hi` and memory `mem`. -/
@[inline] def execIndWatchCountHi (d : @& IndWatchCountDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsIdx : d.sIdx.toNat * 8 + 7 < sz then
      if hsLim : d.sLim.toNat * 8 + 7 < sz then
        if hsBase : d.sBase.toNat * 8 + 7 < sz then
          if hsCnt : d.sCnt.toNat * 8 + 7 < sz then
            let i0 := Frame.get hi d.sIdx hsIdx hhi
            let lim := Frame.get hi d.sLim hsLim hhi
            let base := Frame.get hi d.sBase hsBase hhi
            let cnt0 := Frame.get hi d.sCnt hsCnt hhi
            let szU := mem.size.toUInt64
            if hrg : i0 < lim && base ≤ szU && lim ≤ ((szU - base) >>> 2) then
              have hfit : base.toNat + lim.toNat * 4 ≤ mem.size :=
                indWatchRange4_fit hsz (by
                  simp only [Bool.and_eq_true] at hrg ⊢; exact ⟨hrg.1.2, hrg.2⟩)
              let hi' := indWatchCountHiFast d.sIdx d.sCnt base d.maskBit d.maskCnt lim mem hsz
                hfit hi hhi hsIdx hsCnt i0 cnt0
              .ok d.exitOff hi' mem
            else .fallback hi mem else .fallback hi mem else .fallback hi mem
            else .fallback hi mem else .fallback hi mem else .fallback hi mem
/-- Phase-1 read-only scan for `watchSkip`: skips consecutive satisfied binary & large watches,
returning stopping index `pF ≤ endV` or `0xffffffffffffffff` on OOB/alias fallback. -/
def indWatchSkipScanFast (wstk vals wLo wLen endV binMask litMask sz : UInt64)
    (needDisj : Bool) (mem : @& ByteArray) (hsz : mem.size < USize.size)
    (hszEq : sz = mem.size.toUInt64) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (p : UInt64) : UInt64 :=
  if hlt : p < endV then
    let w0 := ld4 mem (indU32Addr wstk p).toUSize (indWatchAddr4_ok hfit hsz hlt) hsz
    if (w0 &&& binMask) != 0 then
      let a := vals + (w0 &&& litMask)
      if h1 : indAddr1Ok sz a && (!needDisj || wLen ≤ a - wLo) then
        let bv := ld1 mem a.toUSize
          (indAddr1Ok_lt hsz (hszEq ▸ (Bool.and_eq_true .. |>.mp h1).1))
        if bv - 1 < 0x7f then
          indWatchSkipScanFast wstk vals wLo wLen endV binMask litMask sz needDisj
            mem hsz hszEq hfit (p + 1)
        else p
      else 0xffffffffffffffff
    else if hlt1 : p + 1 < endV then
      let a := vals + w0
      if h1 : indAddr1Ok sz a && (!needDisj || wLen ≤ a - wLo) then
        let lv := ld1 mem a.toUSize
          (indAddr1Ok_lt hsz (hszEq ▸ (Bool.and_eq_true .. |>.mp h1).1))
        if lv - 1 < 0x7f then
          indWatchSkipScanFast wstk vals wLo wLen endV binMask litMask sz needDisj
            mem hsz hszEq hfit (p + 2)
        else p
      else 0xffffffffffffffff
    else 0xffffffffffffffff
  else p
termination_by endV.toNat - p.toNat
decreasing_by
  all_goals
    have husz : USize.size ≤ 2 ^ 64 := USize.size_le
    have hltN : p.toNat < endV.toNat := hlt
    have h1 : (p + 1).toNat = p.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (p + 2).toNat = p.toNat + 2 := by
      rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl]; exact Nat.mod_eq_of_lt (by omega)
    omega
/-- Phase-2 forward in-place `u32` compaction loop (`rem` words from `srcOff` to `dstOff`). -/
def indWatchCopyLoop (dstOff srcOff rem : USize) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfitD : dstOff.toNat + rem.toNat * 4 ≤ mem.size)
    (hfitS : srcOff.toNat + rem.toNat * 4 ≤ mem.size) : ByteArray :=
  if h0 : rem == 0 then mem
  else
    have hpos : 0 < rem.toNat := Nat.pos_of_ne_zero fun hz => h0 (by
      rw [beq_iff_eq, ← @USize.ofNat_toNat rem, hz]; rfl)
    let v := ld4 mem srcOff (by omega) hsz
    let mem' := st4 mem dstOff v (by omega) hsz
    have hms : mem'.size = mem.size := by unfold mem' st4; exact ByteArray.size_usetUInt32LE ..
    have h4 : (4 : USize).toNat = 4 := by
      have := USize.le_size; change (USize.ofNat 4).toNat = 4
      rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
    have h1 : (1 : USize).toNat = 1 := by
      have := USize.le_size; change (USize.ofNat 1).toNat = 1
      rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
    have hsub : (rem - 1).toNat = rem.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, h1]; exact hpos), h1]
    have haddD : (dstOff + 4).toNat = dstOff.toNat + 4 := by
      have : mem.size < 2 ^ System.Platform.numBits := hsz
      rw [USize.toNat_add, h4, Nat.mod_eq_of_lt (by omega)]
    have haddS : (srcOff + 4).toNat = srcOff.toNat + 4 := by
      have : mem.size < 2 ^ System.Platform.numBits := hsz
      rw [USize.toNat_add, h4, Nat.mod_eq_of_lt (by omega)]
    indWatchCopyLoop (dstOff + 4) (srcOff + 4) (rem - 1) mem' (hms ▸ hsz)
      (by rw [haddD, hsub, hms]; omega) (by rw [haddS, hsub, hms]; omega)
termination_by rem.toNat
decreasing_by
  have h1 : (1 : USize).toNat = 1 := by
    have := USize.le_size; change (USize.ofNat 1).toNat = 1
    rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  have : (rem - 1).toNat = rem.toNat - 1 := by
    rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, h1]; exact hpos), h1]
  omega
/-- Bounds helper for `kl`-anchored `watchSkip` (`q0 < p0`, `q0 + 1 < p0`, `p0 ≤ endV`). -/
public theorem indWatchKl_bounds {wstk p0 q0 endV : UInt64} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hq0 : q0 < p0) (hq1 : q0 + 1 < p0) (hpE : p0 ≤ endV) :
    q0 < endV ∧ q0 + 1 < endV ∧ q0 + 2 ≤ p0 := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hq0N : q0.toNat < p0.toNat := hq0
  have hq1N : (q0 + 1).toNat < p0.toNat := hq1
  have hpEN : p0.toNat ≤ endV.toNat := hpE
  have h1 : (q0 + 1).toNat = q0.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (q0 + 2).toNat = q0.toNat + 2 := by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨UInt64.lt_iff_toNat_lt.mpr (by omega), UInt64.lt_iff_toNat_lt.mpr (by omega),
    UInt64.le_iff_toNat_le.mpr (by omega)⟩
/-- Linearly write `(w0In, crefIn)` at `wstk[q0..q0+1]` (2 `u32` stores, preserving `mem.size`). -/
@[inline] def indWatchStoreKl (wstk q0 w0In crefIn : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size)
    (h0 : (indU32Addr wstk q0).toUSize.toNat + 3 < mem.size)
    (h1 : (indU32Addr wstk (q0 + 1)).toUSize.toNat + 3 < mem.size) :
    { out : ByteArray // out.size = mem.size } :=
  let m1 := st4 mem (indU32Addr wstk q0).toUSize w0In h0 hsz
  have hm1 : m1.size = mem.size := by unfold m1 st4; exact ByteArray.size_usetUInt32LE ..
  let m2 := st4 m1 (indU32Addr wstk (q0 + 1)).toUSize crefIn (hm1 ▸ h1) (hm1 ▸ hsz)
  ⟨m2, by unfold m2 st4; rw [ByteArray.size_usetUInt32LE, hm1]⟩
/-- Execute Mode B3 (`IndWatchSkipDesc`, `kl`-anchored) on flat frame `hi` and memory `mem`. -/
@[inline] def execIndWatchSkipHi (d : @& IndWatchSkipDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsP : d.sP.toNat * 8 + 7 < sz then
    if hsQ : d.sQ.toNat * 8 + 7 < sz then
    if hsEnd : d.sEnd.toNat * 8 + 7 < sz then
    if hsWstk : d.sWstk.toNat * 8 + 7 < sz then
    if hsVals : d.sVals.toNat * 8 + 7 < sz then
    if hsW0 : d.sW0.toNat * 8 + 7 < sz then
    if hsCref : d.sCref.toNat * 8 + 7 < sz then
    if hsBlk : d.sBlk.toNat * 8 + 7 < sz then
    if hsVptr : d.sVptr.toNat * 8 + 7 < sz then
    if hsBv : d.sBv.toNat * 8 + 7 < sz then
      let p0 := Frame.get hi d.sP hsP hhi
      let q0 := Frame.get hi d.sQ hsQ hhi
      let endV := Frame.get hi d.sEnd hsEnd hhi
      let wstk := Frame.get hi d.sWstk hsWstk hhi
      let vals := Frame.get hi d.sVals hsVals hhi
      let w0In := Frame.get hi d.sW0 hsW0 hhi
      let crefIn := Frame.get hi d.sCref hsCref hhi
      let szU := mem.usize.toUInt64
      have hszEq : szU = mem.size.toUInt64 := ind_usize_toUInt64 hsz
      if hrg : q0 < p0 && q0 + 1 < p0 && p0 ≤ endV && wstk ≤ szU &&
          endV ≤ ((szU - wstk) >>> 2) then
        have hrgP : q0 < p0 ∧ q0 + 1 < p0 ∧ p0 ≤ endV ∧ wstk ≤ mem.size.toUInt64 ∧
            endV ≤ ((mem.size.toUInt64 - wstk) >>> 2) := by
          have hrg' : (q0 < p0 && q0 + 1 < p0 && p0 ≤ endV && wstk ≤ mem.size.toUInt64 &&
              endV ≤ ((mem.size.toUInt64 - wstk) >>> 2)) = true := hszEq ▸ hrg
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrg'
          exact ⟨hrg'.1.1.1.1, hrg'.1.1.1.2, hrg'.1.1.2, hrg'.1.2, hrg'.2⟩
        have hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size :=
          indWatchRange4_fit hsz
            (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hrgP.2.2.2.1, decide_eq_true hrgP.2.2.2.2⟩)
        have hklB := indWatchKl_bounds hsz hfit hrgP.1 hrgP.2.1 hrgP.2.2.1
        let q1 := q0 + 2
        if hltP : p0 < endV then
          let wLo := indU32Addr wstk q0
          let wLen := (endV - q0) <<< 2
          let pF := indWatchSkipScanFast wstk vals wLo wLen endV d.binMask d.litMask szU
            true mem hsz hszEq hfit p0
          if hltF : pF < endV then
            let w0 := ld4 mem (indU32Addr wstk pF).toUSize (indWatchAddr4_ok hfit hsz hltF) hsz
            if (w0 &&& d.binMask) != 0 then
              let blk := w0 &&& d.litMask
              let vptr := vals + blk
              if h1 : indAddr1Ok szU vptr then
                let bv := ld1 mem vptr.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
                let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz
                  (indWatchAddr4_ok hfit hsz hklB.1) (indWatchAddr4_ok hfit hsz hklB.2.1)
                let p1 := pF + 1
                let nCopy := p1 - p0
                let qF := q1 + nCopy
                let mem' := if hcp : q1 < p0 && p0 ≤ p1 && p1 ≤ endV then
                  have hf := indWatchCopy_fits (m2.2.symm ▸ hsz) (m2.2.symm ▸ hfit) hklB.2.2
                    (by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp; exact hcp.1.2)
                    (by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp; exact hcp.2)
                  indWatchCopyLoop (indU32Addr wstk q1).toUSize (indU32Addr wstk p0).toUSize
                    nCopy.toUSize m2.1 (m2.2.symm ▸ hsz) hf.1 hf.2
                  else m2.1
                let r1 := indSetSz sz hhi hi rfl d.sP p1 hsP
                let r2 := indSetSz sz hhi r1.1 r1.2 d.sQ qF hsQ
                let r3 := indSetSz sz hhi r2.1 r2.2 d.sBlk blk hsBlk
                let r4 := indSetSz sz hhi r3.1 r3.2 d.sVptr vptr hsVptr
                let r5 := indSetSz sz hhi r4.1 r4.2 d.sBv bv hsBv
                .ok d.binUnsatOff r5.1 mem'
              else .fallback hi mem
            else if hlt1 : pF + 1 < endV then
              let cref := ld4 mem (indU32Addr wstk (pF + 1)).toUSize
                (indWatchAddr4_ok hfit hsz hlt1) hsz
              let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz
                (indWatchAddr4_ok hfit hsz hklB.1) (indWatchAddr4_ok hfit hsz hklB.2.1)
              let nPre := pF - p0
              let qMid := q1 + nPre
              let mem' := if hcp : q1 < p0 && p0 < pF then
                have hf := indWatchCopy_fits (m2.2.symm ▸ hsz) (m2.2.symm ▸ hfit) hklB.2.2
                  (UInt64.le_of_lt (by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
                                       exact hcp.2))
                  (UInt64.le_of_lt hltF)
                indWatchCopyLoop (indU32Addr wstk q1).toUSize (indU32Addr wstk p0).toUSize
                  nPre.toUSize m2.1 (m2.2.symm ▸ hsz) hf.1 hf.2
                else m2.1
              let r1 := indSetSz sz hhi hi rfl d.sP (pF + 2) hsP
              let r2 := indSetSz sz hhi r1.1 r1.2 d.sQ qMid hsQ
              let r3 := indSetSz sz hhi r2.1 r2.2 d.sW0 w0 hsW0
              let r4 := indSetSz sz hhi r3.1 r3.2 d.sCref cref hsCref
              .ok d.largeUnsatOff r4.1 mem'
            else .fallback hi mem
          else if pF == endV then
            let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz
              (indWatchAddr4_ok hfit hsz hklB.1) (indWatchAddr4_ok hfit hsz hklB.2.1)
            let nCopy := endV - p0
            let qF := q1 + nCopy
            let mem' := if q1 < p0 then
              have hf := indWatchCopy_fits (m2.2.symm ▸ hsz) (m2.2.symm ▸ hfit) hklB.2.2
                (UInt64.le_of_lt hltP) (UInt64.le_refl endV)
              indWatchCopyLoop (indU32Addr wstk q1).toUSize (indU32Addr wstk p0).toUSize
                nCopy.toUSize m2.1 (m2.2.symm ▸ hsz) hf.1 hf.2
              else m2.1
            let r1 := indSetSz sz hhi hi rfl d.sP endV hsP
            let r2 := indSetSz sz hhi r1.1 r1.2 d.sQ qF hsQ
            .ok d.endOff r2.1 mem'
          else .fallback hi mem
        else
          let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz
            (indWatchAddr4_ok hfit hsz hklB.1) (indWatchAddr4_ok hfit hsz hklB.2.1)
          let r1 := indSetSz sz hhi hi rfl d.sQ q1 hsQ
          .ok d.endOff r1.1 m2.1
      else .fallback hi mem
    else .fallback hi mem else .fallback hi mem else .fallback hi mem else .fallback hi mem
    else .fallback hi mem else .fallback hi mem else .fallback hi mem else .fallback hi mem
    else .fallback hi mem else .fallback hi mem
  else .fallback hi mem
/-- Unified flat-frame executor for `IndirectScanDesc` (`subop = 6`). -/
@[noinline] def execIndirectScanHi (desc : @& IndirectScanDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  match desc with
  | .u32U8 d => execIndU32U8Hi d hi mem hhi
  | .i32AbsScan d =>
    match d.watchSkip? with
    | some ws => execIndWatchSkipHi ws hi mem hhi
    | none => execIndI32AbsScanHi d hi mem hhi
  | .i32AbsClear d => execIndI32AbsClearHi d hi mem hhi
  | .u32U32Count d =>
    match d.watchCount? with
    | some wc => execIndWatchCountHi wc hi mem hhi
    | none => execIndU32U32CountHi d hi mem hhi
  | .link32U8 d => execIndLink32U8Hi d hi mem hhi
private theorem execInd_fallback_ite {α : Type} {P : Prop} [Decidable P]
    {hi mem hi' mem' : ByteArray} {t : P → KernelLinOut α}
    (h : (if hp : P then t hp else KernelLinOut.fallback hi mem) = .fallback hi' mem')
    (ht : ∀ hp, t hp = .fallback hi' mem' → hi' = hi ∧ mem' = mem) :
    hi' = hi ∧ mem' = mem := by
  by_cases hp : P <;> simp only [hp, ↓reduceDIte] at h
  · exact ht hp h
  · cases h; exact ⟨rfl, rfl⟩
public theorem execIndirectScanHi_fallback_eq {desc : IndirectScanDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (h : execIndirectScanHi desc hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  cases desc with
  | u32U8 d =>
    unfold execIndirectScanHi execIndU32U8Hi at h; dsimp only at h
    refine execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h => ?_
    split at h; · cases h; exact ⟨rfl, rfl⟩
    split at h; · cases h; exact ⟨rfl, rfl⟩
    split at h; · cases h
    exact execInd_fallback_ite h fun _ h => by cases h
  | i32AbsScan d =>
    unfold execIndirectScanHi at h; dsimp only at h
    cases hw : d.watchSkip? with
    | some ws =>
      rw [hw] at h; unfold execIndWatchSkipHi at h; dsimp only at h
      refine execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h => ?_
      split at h; rotate_left; cases h
      split at h
      · split at h
        · split at h; · cases h
          cases h; exact ⟨rfl, rfl⟩
        · split at h; · cases h
          cases h; exact ⟨rfl, rfl⟩
      · split at h; · cases h
        cases h; exact ⟨rfl, rfl⟩
    | none =>
      rw [hw] at h; unfold execIndI32AbsScanHi at h; dsimp only at h
      refine execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h => ?_
      split at h; · cases h; exact ⟨rfl, rfl⟩
      split at h; · cases h; exact ⟨rfl, rfl⟩
      split at h <;> cases h
  | i32AbsClear d =>
    unfold execIndirectScanHi execIndI32AbsClearHi at h; dsimp only at h
    exact execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h => by cases h
  | u32U32Count d =>
    unfold execIndirectScanHi at h; dsimp only at h
    cases hw : d.watchCount? with
    | some wc =>
      rw [hw] at h; unfold execIndWatchCountHi at h; dsimp only at h
      exact execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h => by cases h
    | none =>
      rw [hw] at h; unfold execIndU32U32CountHi at h; dsimp only at h
      refine execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => ?_
      split at h; · cases h; exact ⟨rfl, rfl⟩
      cases h
  | link32U8 d =>
    unfold execIndirectScanHi execIndLink32U8Hi at h; dsimp only at h
    refine execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h => ?_
    split at h; · cases h; exact ⟨rfl, rfl⟩
    split at h; · cases h; exact ⟨rfl, rfl⟩
    split at h; · cases h
    exact execInd_fallback_ite h fun _ h => by cases h

/-! ## 3. Decidable Structural Pattern Recognizers -/
/-- Extract the other operand of a commutative op when exactly one equals `key`. -/
@[inline] def indCommArg? (a b key : Slot) : Option Slot :=
  if a == key && b != key then some b
  else if b == key && a != key then some a
  else none
/-- Check that slot `s` is distinct from every slot in `xs`. -/
@[inline] def indSlotNotIn (s : Slot) (xs : List Slot) : Bool :=
  xs.all (· != s)
/-- Recognize Mode A (`u32_u8_scan`): Variant A1 (`kitten_propagate`) & Variant A2
(`kissat_search_propagate`). -/
def checkIndU32U8At (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32U8Desc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else
    let formA1 : Option IndU32U8Desc :=
      if st + 5 < slice.size then
        match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]?, slice[st + 4]? with
        | some (.ld4x sCand sArr sIdx 0 0xffffffff),
          some (.ld1x sVal sTbl sCand1 0 255),
          some i2,
          some (.addI sIdx3d sIdx3s 1 maskIdx),
          some (.jult sIdx4 sLim backPc) =>
          let br? : Option (UInt8 × Slot × UInt64 × UInt32) := match i2 with
            | .jneI v imm fp => some (0, v, imm, fp)
            | .jeqI v imm fp => some (1, v, imm, fp)
            | _ => none
          let idx32? : Option Bool :=
            if maskIdx == 0xffffffff then some true
            else if maskIdx == 0xffffffffffffffff then some false
            else none
          match br?, idx32? with
          | some (cmpKind, v2, imm, foundPc), some idx32 =>
            if e ≤ foundPc.toNat then
              let foundOff := foundPc.toNat - e
              let exitOff := st + 5
              let fLive := liveIn.getD foundOff #[]
              let eLive := liveIn.getD exitOff #[]
              let sVal? : Option Slot :=
                if fLive.getD sVal.toNat false || eLive.getD sVal.toNat false then some sVal
                else none
              let core : List Slot := [sIdx, sLim, sArr, sTbl, sCand, sVal]
              let pcsOk :=
                foundOff < slice.size && backPc.toNat == e + st &&
                fLive.size == ns && eLive.size == ns
              let regsOk :=
                sCand1 == sCand && v2 == sVal && sIdx3d == sIdx && sIdx3s == sIdx && sIdx4 == sIdx
              let boundsOk := core.all (·.toNat < ns)
              let disjOk :=
                sIdx != sLim && sIdx != sArr && sIdx != sTbl && sIdx != sCand && sIdx != sVal &&
                sLim != sArr && sLim != sTbl && sLim != sCand && sLim != sVal &&
                sArr != sTbl && sArr != sCand && sArr != sVal &&
                sTbl != sCand && sTbl != sVal && sCand != sVal
              if pcsOk && regsOk && boundsOk && disjOk then
                some {
                  sIdx := sIdx, sLim := sLim, sArr := sArr, sTbl := sTbl, sCand := sCand,
                  sOff? := none, sVal? := sVal?, cmpKind := cmpKind, imm := imm, idx32 := idx32,
                  headerOff := st, foundOff := foundOff, exitOff := exitOff
                }
              else none else none
          | _, _ => none
        | _, _, _, _, _ => none
      else none
    match formA1 with
    | some d => some d
    | none =>
      if st + 4 < slice.size then
        match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]? with
        | some (.addM tTmp a0 b0 0xffffffffffffffff),
          some (.ld4x sCand sArr tTmp1 0 0xffffffff),
          some i2,
          some (.incjlt sIdx sLim backPc) =>
          let br? : Option (UInt8 × Slot × Slot × UInt32) := match i2 with
            | .jvge sTbl c fp => some (2, sTbl, c, fp)
            | .jvgt sTbl c fp => some (3, sTbl, c, fp)
            | _ => none
          match br?, indCommArg? a0 b0 sIdx with
          | some (cmpKind, sTbl, c2, foundPc), some sOff =>
            if e ≤ foundPc.toNat then
              let foundOff := foundPc.toNat - e
              let exitOff := st + 4
              let fLive := liveIn.getD foundOff #[]
              let eLive := liveIn.getD exitOff #[]
              let core : List Slot := [sIdx, sLim, sArr, sTbl, sCand, sOff]
              let pcsOk :=
                foundOff < slice.size && backPc.toNat == e + st &&
                fLive.size == ns && eLive.size == ns
              let regsOk := tTmp1 == tTmp && c2 == sCand
              let boundsOk := core.all (·.toNat < ns) && tTmp.toNat < ns
              let disjOk :=
                sIdx != sLim && sIdx != sArr && sIdx != sTbl && sIdx != sCand && sIdx != sOff &&
                sLim != sArr && sLim != sTbl && sLim != sCand && sLim != sOff &&
                sArr != sTbl && sArr != sCand && sArr != sOff &&
                sTbl != sCand && sTbl != sOff && sCand != sOff &&
                tTmp != sIdx && tTmp != sLim && tTmp != sArr && tTmp != sTbl && tTmp != sOff
              let deadOk :=
                tTmp == sCand || (!(fLive.getD tTmp.toNat false) && !(eLive.getD tTmp.toNat false))
              if pcsOk && regsOk && boundsOk && disjOk && deadOk then
                some {
                  sIdx := sIdx, sLim := sLim, sArr := sArr, sTbl := sTbl, sCand := sCand,
                  sOff? := some sOff, sVal? := none, cmpKind := cmpKind, imm := 0, idx32 := false,
                  headerOff := st, foundOff := foundOff, exitOff := exitOff
                }
              else none else none
          | _, _ => none
        | _, _, _, _ => none
      else none
/-- Recognize Mode B1 (`i32_abs_i8_scan`): LRAT `lb_rup_check` / `lb_rat_check`. -/
def checkIndI32AbsScanAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndI32AbsScanDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 12 ≥ slice.size then none
  else
    let nonNegOff := st + 12
    match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]?,
          slice[st + 4]?, slice[st + 5]?, slice[st + 6]?, slice[st + 7]?,
          slice[st + 8]?, slice[st + 9]?, slice[st + 10]?, slice[st + 11]? with
    | some (.sext sLit sLit32 32 0xffffffffffffffff),
      some (.ashrI sSign sLit1 63 0 0xffffffffffffffff),
      some (.xor sIdx a2 b2),
      some (.subM sIdx3d sIdx3a sSign3 0xffffffffffffffff),
      some (.addM sIdx4d a4 b4 0xffffffffffffffff),
      some (.ld1 sVal sIdx5 255),
      some (.sext sVal6d sVal6s 56 0xffffffffffffffff),
      some (.xor sVal7d a7 b7),
      some (.subM sValOut sVal8s sSign8 0xffffffffffffffff),
      some (.addI sP sP9 4 0xffffffffffffffff),
      some (.cmpI 6 sCmp sValOut10 0 0),
      some (.jnz sCmp11 contPc) =>
      match indCommArg? a4 b4 sIdx with
      | some sVb =>
        if sLit1 == sLit &&
            ((a2 == sLit && b2 == sSign) || (a2 == sSign && b2 == sLit)) &&
            sIdx3d == sIdx && sIdx3a == sIdx && sSign3 == sSign &&
            sIdx4d == sIdx && sIdx5 == sIdx &&
            sVal6d == sVal && sVal6s == sVal && sVal7d == sVal &&
            ((a7 == sVal && b7 == sSign) || (a7 == sSign && b7 == sVal)) &&
            sVal8s == sVal && sSign8 == sSign &&
            sP9 == sP && sValOut10 == sValOut && sCmp11 == sCmp &&
            e ≤ contPc.toNat then
          let contOff := contPc.toNat - e
          let cont? : Option (Option Slot × Nat × Nat) :=
            if contOff + 4 < slice.size then
              match slice[contOff]?, slice[contOff + 1]?, slice[contOff + 2]?, slice[contOff +
                3]? with
              | some (.negM sL32n sLitN 0xffffffffffffffff),
                some (.jeq aU bU failPc),
                some (.ld4 sL32l sPl 0xffffffff),
                some (.jneI sL32j 0 backPc) =>
                match indCommArg? aU bU sL32n with
                | some sUnit =>
                  if sL32n == sLit32 && sLitN == sLit && sL32l == sLit32 && sPl == sP &&
                      sL32j == sLit32 && backPc.toNat == e + st && e ≤ failPc.toNat then
                    some (some sUnit, contOff + 4, failPc.toNat - e)
                  else none
                | none => none
              | some (.ld4 sL32l sPl 0xffffffff),
                some (.jneI sL32j 0 backPc), _, _ =>
                if sL32l == sLit32 && sPl == sP && sL32j == sLit32 && backPc.toNat == e + st then
                  some (none, contOff + 2, 0)
                else none
              | _, _, _, _ => none
            else if contOff + 2 < slice.size then
              match slice[contOff]?, slice[contOff + 1]? with
              | some (.ld4 sL32l sPl 0xffffffff),
                some (.jneI sL32j 0 backPc) =>
                if sL32l == sLit32 && sPl == sP && sL32j == sLit32 && backPc.toNat == e + st then
                  some (none, contOff + 2, 0)
                else none
              | _, _ => none
            else none
          match cont? with
          | none => none
          | some (sUnit?, zeroOff, failOff) =>
            let nnLive := liveIn.getD nonNegOff #[]
            let zLive := liveIn.getD zeroOff #[]
            let fLive := if sUnit?.isSome then liveIn.getD failOff #[] else zLive
            let allS : List Slot := [sP, sVb, sLit32, sLit, sSign, sIdx, sVal, sValOut, sCmp]
            let unitOk := match sUnit? with
              | none => true
              | some sU =>
                sU.toNat < ns && failOff < slice.size && fLive.size == ns &&
                indSlotNotIn sU [sP, sLit32, sLit, sSign, sIdx, sVal, sValOut, sCmp]
            let pcsOk := zeroOff < slice.size && nnLive.size == ns && zLive.size == ns
            let boundsOk := allS.all (·.toNat < ns)
            let disjOk :=
              sP != sVb && sP != sLit32 && sP != sLit && sP != sSign && sP != sIdx &&
              sP != sVal && sP != sValOut && sP != sCmp &&
              sVb != sLit32 && sVb != sLit && sVb != sSign && sVb != sIdx &&
              sVb != sVal && sVb != sValOut && sVb != sCmp &&
              sLit != sLit32 && sLit != sSign && sLit != sIdx &&
              sLit != sVal && sLit != sValOut && sLit != sCmp &&
              sSign != sIdx && sSign != sVal && sSign != sCmp &&
              sIdx != sLit32 && sIdx != sVal && sIdx != sValOut && sIdx != sCmp &&
              sValOut != sCmp && sLit32 != sCmp &&
              (sVal == sValOut || (sVal != sLit32 && sVal != sValOut))
            let deadAll (t : Slot) : Bool :=
              !(nnLive.getD t.toNat false) && !(zLive.getD t.toNat false) &&
              !(fLive.getD t.toNat false)
            let deadOk :=
              deadAll sCmp && (sVal == sValOut || deadAll sVal)
            if unitOk && pcsOk && boundsOk && disjOk && deadOk then
              some {
                sP := sP, sVb := sVb, sLit32 := sLit32, sLit := sLit, sSign := sSign,
                sIdx := sIdx, sVal := sVal, sValOut := sValOut, sUnit? := sUnit?,
                headerOff := st, nonNegOff := nonNegOff, zeroOff := zeroOff, failOff := failOff
              }
            else none else none
      | none => none
    | _, _, _, _, _, _, _, _, _, _, _, _ => none
/-- Recognize Mode B2 (`i32_abs_clear`): LRAT `lb_rup_check` / `lb_rat_check` backtrack. -/
def checkIndI32AbsClearAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndI32AbsClearDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 10 ≥ slice.size then none
  else
    let exitOff := st + 10
    match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]?, slice[st + 4]?,
          slice[st + 5]?, slice[st + 6]?, slice[st + 7]?, slice[st + 8]?, slice[st + 9]? with
    | some (.ld4 t0 sP 0xffffffff),
      some (.sext t1 t0' 32 0xffffffffffffffff),
      some (.ashrI t2 t1' 63 0 0xffffffffffffffff),
      some (.xor t3 a3 b3),
      some (.subM t4 t3' t2' 0xffffffffffffffff),
      some (.addM t5 a5 b5 0xffffffffffffffff),
      some (.movI tZ 0),
      some (.st1 tZ' t5'),
      some (.addI sP8d sP8s 4 0xffffffffffffffff),
      some (.jne a9 b9 backPc) =>
      match indCommArg? a5 b5 t4, indCommArg? a9 b9 sP with
      | some sVb, some sEnd =>
        let eLive := liveIn.getD exitOff #[]
        let core : List Slot := [sP, sEnd, sVb]
        let temps : List Slot := [t0, t1, t2, t3, t4, t5, tZ]
        let pcsOk := backPc.toNat == e + st && eLive.size == ns
        let regsOk :=
          t0' == t0 && t1' == t1 &&
          ((a3 == t1 && b3 == t2) || (a3 == t2 && b3 == t1)) &&
          t3' == t3 && t2' == t2 && tZ' == tZ && t5' == t5 &&
          sP8d == sP && sP8s == sP
        let boundsOk := core.all (·.toNat < ns) && temps.all (·.toNat < ns)
        let disjOk :=
          sP != sEnd && sP != sVb && sEnd != sVb &&
          t2 != t1 && t3 != t2 && tZ != t5 &&
          temps.all (fun t => indSlotNotIn t core)
        let deadOk := temps.all (fun t => !(eLive.getD t.toNat false))
        if pcsOk && regsOk && boundsOk && disjOk && deadOk then
          some { sP := sP, sEnd := sEnd, sVb := sVb, headerOff := st, exitOff := exitOff }
        else none
      | _, _ => none
    | _, _, _, _, _, _, _, _, _, _ => none
/-- Recognize Mode C (`u32_u32_count`): `kissat_walk_break_value`. -/
def checkIndU32U32CountAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32U32CountDesc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 4 ≥ slice.size then none
  else
    let exitSkipOff := st + 4
    match slice[st]?, slice[st + 1]?, slice[st + 2]?, slice[st + 3]? with
    | some (.addM t0 a0 b0 0xffffffffffffffff),
      some (.ld4x t1 sBase1 t0' 0 0xffffffff),
      some (.jult t1' sBound hitPc),
      some (.incjlt sIdx sLim backPc1) =>
      match indCommArg? a0 b0 sIdx with
      | some sOff1 =>
        if t0' == t0 && t1' == t1 && backPc1.toNat == e + st && e ≤ hitPc.toNat then
          let hit := hitPc.toNat - e
          if hit + 6 < slice.size then
            let exitHitOff := hit + 6
            match slice[hit]?, slice[hit + 1]?, slice[hit + 2]?,
                  slice[hit + 3]?, slice[hit + 4]?, slice[hit + 5]? with
            | some (.addM t2 a2 b2 0xffffffffffffffff),
              some (.ld4x t3 sBase2 t2' 0 0xffffffff),
              some (.cmpI 0 t4 t3' imm _),
              some (.addI t5 sAcc5 1 maskAcc),
              some (.select sAcc t4' t5' sAcc6),
              some (.incjlt sIdx2 sLim2 backPc2) =>
              match indCommArg? a2 b2 t1 with
              | some sOff2 =>
                let sLive := liveIn.getD exitSkipOff #[]
                let hLive := liveIn.getD exitHitOff #[]
                let core : List Slot := [sIdx, sLim, sBase1, sOff1, sBound, sBase2, sOff2, sAcc]
                let temps : List Slot := [t0, t1, t2, t3, t4, t5]
                let pcsOk :=
                  backPc2.toNat == e + st && sLive.size == ns && hLive.size == ns
                let regsOk :=
                  t2' == t2 && t3' == t3 && t4' == t4 && t5' == t5 &&
                  sAcc5 == sAcc && sAcc6 == sAcc && sIdx2 == sIdx && sLim2 == sLim
                let boundsOk := core.all (·.toNat < ns) && temps.all (·.toNat < ns)
                let disjOk :=
                  sIdx != sLim && sIdx != sAcc && sLim != sAcc &&
                  indSlotNotIn sIdx [sBase1, sOff1, sBound, sBase2, sOff2] &&
                  indSlotNotIn sAcc [sBase1, sOff1, sBound, sBase2, sOff2] &&
                  t5 != t4 &&
                  temps.all (fun t => indSlotNotIn t core)
                let deadOk :=
                  temps.all (fun t =>
                    !(sLive.getD t.toNat false) && !(hLive.getD t.toNat false))
                if pcsOk && regsOk && boundsOk && disjOk && deadOk then
                  some {
                    sIdx := sIdx, sLim := sLim, sBase1 := sBase1, sOff1 := sOff1,
                    sBound := sBound, sBase2 := sBase2, sOff2 := sOff2, sAcc := sAcc,
                    imm := imm, maskAcc := maskAcc,
                    headerOff := st, exitSkipOff := exitSkipOff, exitHitOff := exitHitOff
                  }
                else none
              | none => none
            | _, _, _, _, _, _ => none
          else none else none
      | none => none
    | _, _, _, _ => none
/-- Helper: match the shared 10-op linked-list node load prefix at `bodyOff`. -/
def matchIndLinkPrefix (slice : Array Instr) (bodyOff : Nat) :
    Option (Slot × Slot × Slot × Slot × Slot × Slot × Slot × Slot × Slot × UInt64 ×
            Slot × Slot × Slot) :=
  if bodyOff + 10 ≤ slice.size then
    match slice[bodyOff]?, slice[bodyOff + 1]?, slice[bodyOff + 2]?, slice[bodyOff + 3]?,
          slice[bodyOff + 4]?, slice[bodyOff + 5]?, slice[bodyOff + 6]?, slice[bodyOff + 7]?,
          slice[bodyOff + 8]?, slice[bodyOff + 9]? with
    | some (.shlI tWp sW 1 0xffffffff),
      some (.shlI tA0 tWp1 2 0xffffffffffffffff),
      some (.addM sP0 a2 b2 0xffffffffffffffff),
      some (.ld4 sNxt sP0' 0xffffffff),
      some (.addI tWp4d tWp4s 1 0xffffffff),
      some (.shlI tA1 tWp5 2 0xffffffffffffffff),
      some (.addM sP1 a6 b6 0xffffffffffffffff),
      some (.ld4 sWb sP1' 0xffffffff),
      some (.addI sVis sVis8 1 0xffffffffffffffff),
      some (.andI sBv sWb9 mask) =>
      match indCommArg? a2 b2 tA0, indCommArg? a6 b6 tA1 with
      | some sLink0, some sLink1 =>
        if tWp1 == tWp && sP0' == sP0 && tWp4d == tWp && tWp4s == tWp && tWp5 == tWp &&
            sLink1 == sLink0 && sP1' == sP1 && sVis8 == sVis && sWb9 == sWb then
          some (sW, sVis, sLink0, sNxt, sWb, sP0, sP1, sBv, tWp, mask, tA0, tA1, tWp)
        else none
      | _, _ => none
    | _, _, _, _, _, _, _, _, _, _ => none
  else none
/-- Recognize Mode D Form D1 (`link32_u8_skip` rotated, `kitten_propagate`). -/
def checkIndLink32U8D1At (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndLink32U8Desc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if st + 13 < slice.size then
    match matchIndLinkPrefix slice st,
          slice[st + 10]?, slice[st + 11]?, slice[st + 12]? with
    | some (sW, sVis, sLink, sNxt, sWb, sP0, sP1, sBv, tWp, mask, tA0, tA1, _),
      some (.addM sPv a10 b10 0xffffffffffffffff),
      some (.ld1 sBvv sPv' 255),
      some (.jeqI sBvv' imm contPc) =>
      match indCommArg? a10 b10 sBv with
      | some sTbl =>
        if sPv' == sPv && sBvv' == sBvv && e ≤ contPc.toNat then
          let cOff := contPc.toNat - e
          if cOff + 3 < slice.size then
            match slice[cOff]?, slice[cOff + 1]?, slice[cOff + 2]?, slice[cOff + 3]? with
            | some (.jeqI sNxtC sent endPc),
              some (.mov sPrev sWm1),
              some (.mov sWm2 sNxtM),
              some (.jmp backPc) =>
              if sNxtC == sNxt && sWm1 == sW && sWm2 == sW && sNxtM == sNxt &&
                  backPc.toNat == e + st && e ≤ endPc.toNat then
                let breakOff := st + 13
                let endOff := endPc.toNat - e
                let bLive := liveIn.getD breakOff #[]
                let eLive := liveIn.getD endOff #[]
                let outs : List Slot := [sW, sPrev, sVis, sNxt, sWb, sP0, sP1, sBv, sPv, sBvv]
                let invs : List Slot := [sLink, sTbl]
                let pcsOk := endOff < slice.size && bLive.size == ns && eLive.size == ns
                let boundsOk :=
                  outs.all (·.toNat < ns) && invs.all (·.toNat < ns) &&
                  tWp.toNat < ns && tA0.toNat < ns && tA1.toNat < ns
                let pairwiseOk :=
                  sW != sPrev && sW != sVis && sW != sNxt && sW != sWb &&
                  sW != sP0 && sW != sP1 && sW != sBv && sW != sPv && sW != sBvv &&
                  sPrev != sVis && sPrev != sNxt && sPrev != sWb && sPrev != sP0 &&
                  sPrev != sP1 && sPrev != sBv && sPrev != sPv && sPrev != sBvv &&
                  sVis != sNxt && sVis != sWb && sVis != sP0 && sVis != sP1 &&
                  sVis != sBv && sVis != sPv && sVis != sBvv &&
                  sNxt != sWb && sNxt != sP0 && sNxt != sP1 && sNxt != sBv &&
                  sNxt != sPv && sNxt != sBvv &&
                  sWb != sP0 && sWb != sP1 && sWb != sBv && sWb != sPv && sWb != sBvv &&
                  sP0 != sP1 && sP0 != sBv && sP0 != sPv && sP0 != sBvv &&
                  sP1 != sBv && sP1 != sPv && sP1 != sBvv &&
                  sBv != sPv && sBv != sBvv && sPv != sBvv &&
                  sLink != sTbl &&
                  invs.all (fun v => indSlotNotIn v outs && v != tWp && v != tA0 && v != tA1) &&
                  tWp != sW && tWp != sPrev && tWp != sVis && tWp != sP0 && tWp != sNxt &&
                  tWp != sP1 && tWp != sWb && tWp != sBv && tWp != sPv &&
                  tA0 != sW && tA0 != sPrev && tA0 != sVis && tA0 != tWp && tA0 != sP0 &&
                  tA1 != sW && tA1 != sPrev && tA1 != sVis && tA1 != tWp && tA1 != sP0 &&
                  tA1 != sNxt && tA1 != sP1
                let deadTmp (t : Slot) : Bool :=
                  outs.contains t || (!(bLive.getD t.toNat false) && !(eLive.getD t.toNat false))
                let deadOk := deadTmp tWp && deadTmp tA0 && deadTmp tA1
                if pcsOk && boundsOk && pairwiseOk && deadOk then
                  some {
                    sW := sW, sPrev := sPrev, sVis := sVis, sLink := sLink, sTbl := sTbl,
                    sNxt := sNxt, sWb := sWb, sP0 := sP0, sP1 := sP1,
                    sBv? := some sBv, sPv? := some sPv, sBvv? := some sBvv, sSkip? := none,
                    mask := mask, imm := imm, sent := sent, isTopTested := false,
                    headerOff := st, breakOff := breakOff, endOff := endOff
                  }
                else none else none
            | _, _, _, _ => none
          else none else none
      | none => none
    | _, _, _, _ => none
  else none
/-- Recognize Mode D Form D2 (`link32_u8_skip` top-tested, `kitten_flip_literal`). -/
def checkIndLink32U8D2At (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndLink32U8Desc :=
  let ns := fn.numSlots.toNat
  let e := fn.entry.toNat
  if st + 1 < slice.size then
    match slice[st]? with
    | some (.jneI sWh sent bodyPc) =>
      if e ≤ bodyPc.toNat then
        let bt := bodyPc.toNat - e
        if bt + 15 < slice.size then
          match matchIndLinkPrefix slice bt,
                slice[bt + 10]?, slice[bt + 11]?, slice[bt + 12]?,
                slice[bt + 13]?, slice[bt + 14]?, slice[bt + 15]? with
          | some (sW, sVis, sLink, sNxt, sWb, sP0, sP1, tBv, tWp, mask, tA0, tA1, _),
            some (.jeq a10 b10 breakPc1),
            some (.ld1x tBvv sTbl tBv11 0 255),
            some (.jneI tBvv' imm breakPc2),
            some (.mov sPrev sWm1),
            some (.mov sWm2 sNxtM),
            some (.jmp backPc) =>
            match indCommArg? a10 b10 tBv with
            | some sSkip =>
              if sWh == sW && tBv11 == tBv && tBvv' == tBvv && breakPc2 == breakPc1 &&
                  sWm1 == sW && sWm2 == sW && sNxtM == sNxt &&
                  backPc.toNat == e + st && e ≤ breakPc1.toNat then
                let breakOff := breakPc1.toNat - e
                let endOff := st + 1
                let bLive := liveIn.getD breakOff #[]
                let eLive := liveIn.getD endOff #[]
                let outs : List Slot := [sW, sPrev, sVis, sNxt, sWb, sP0, sP1]
                let invs : List Slot := [sLink, sTbl, sSkip]
                let tmps : List Slot := [tWp, tA0, tA1, tBv, tBvv]
                let pcsOk := breakOff < slice.size && bLive.size == ns && eLive.size == ns
                let boundsOk :=
                  outs.all (·.toNat < ns) && invs.all (·.toNat < ns) &&
                  tmps.all (·.toNat < ns)
                let pairwiseOk :=
                  sW != sPrev && sW != sVis && sW != sNxt && sW != sWb &&
                  sW != sP0 && sW != sP1 &&
                  sPrev != sVis && sPrev != sNxt && sPrev != sWb &&
                  sPrev != sP0 && sPrev != sP1 &&
                  sVis != sNxt && sVis != sWb && sVis != sP0 && sVis != sP1 &&
                  sNxt != sWb && sNxt != sP0 && sNxt != sP1 &&
                  sWb != sP0 && sWb != sP1 && sP0 != sP1 &&
                  invs.all (fun v => indSlotNotIn v outs && indSlotNotIn v tmps) &&
                  tWp != sW && tWp != sPrev && tWp != sVis && tWp != sP0 && tWp != sNxt &&
                  tWp != sP1 && tWp != sWb &&
                  tA0 != sW && tA0 != sPrev && tA0 != sVis && tA0 != tWp && tA0 != sP0 &&
                  tA1 != sW && tA1 != sPrev && tA1 != sVis && tA1 != tWp && tA1 != sP0 &&
                  tA1 != sNxt && tA1 != sP1 &&
                  indSlotNotIn tBv outs && indSlotNotIn tBvv outs
                let deadTmp (t : Slot) : Bool :=
                  outs.contains t || (!(bLive.getD t.toNat false) && !(eLive.getD t.toNat false))
                let deadOk :=
                  tmps.all deadTmp &&
                  !(eLive.getD sNxt.toNat false) && !(eLive.getD sWb.toNat false) &&
                  !(eLive.getD sP0.toNat false) && !(eLive.getD sP1.toNat false)
                if pcsOk && boundsOk && pairwiseOk && deadOk then
                  some {
                    sW := sW, sPrev := sPrev, sVis := sVis, sLink := sLink, sTbl := sTbl,
                    sNxt := sNxt, sWb := sWb, sP0 := sP0, sP1 := sP1,
                    sBv? := none, sPv? := none, sBvv? := none, sSkip? := some sSkip,
                    mask := mask, imm := imm, sent := sent, isTopTested := true,
                    headerOff := st, breakOff := breakOff, endOff := endOff
                  }
                else none else none
            | none => none
          | _, _, _, _, _, _, _ => none
        else none else none
    | _ => none
  else none
/-- Recognize Mode D (`link32_u8_skip`): D1 (`kitten_propagate`, rotated) & D2
(`kitten_flip_literal`, top-tested). -/
def checkIndLink32U8At (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndLink32U8Desc :=
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else
    match checkIndLink32U8D1At fn slice liveIn st with
    | some d => some d
    | none => checkIndLink32U8D2At fn slice liveIn st
/-- Check pairwise distinctness of a `List Slot`. -/
def indSlotsAllDistinct : List Slot → Bool
  | [] => true
  | s :: rest => indSlotNotIn s rest && indSlotsAllDistinct rest
end
public section
private def indM_ld4x (disp : UInt64) : Option Instr → Option (Slot × Slot × Slot)
  | some (.ld4x d b i d' 0xffffffff) => if d' == disp then some (d, b, i) else none | _ => none
private def indM_andI : Option Instr → Option (Slot × Slot × UInt64)
  | some (.andI d a m) => some (d, a, m) | _ => none
private def indM_cmpINe0 : Option Instr → Option (Slot × Slot × UInt8)
  | some (.cmpI 1 d a 0 sh) => some (d, a, sh) | _ => none
private def indM_addI64 (imm : UInt64) : Option Instr → Option (Slot × Slot)
  | some (.addI d a imm' 0xffffffffffffffff) =>
      if imm' == imm then some (d, a) else none
  | _ => none
private def indM_addI1 : Option Instr → Option (Slot × Slot × UInt64)
  | some (.addI d a 1 m) => some (d, a, m) | _ => none
private def indM_select : Option Instr → Option (Slot × Slot × Slot × Slot)
  | some (.select d c a b) => some (d, c, a, b) | _ => none
private def indM_jult : Option Instr → Option (Slot × Slot × UInt32)
  | some (.jult a b t) => some (a, b, t) | _ => none
private def indM_jtst : Option Instr → Option (Slot × UInt64 × UInt32)
  | some (.jtst a m t) => some (a, m, t) | _ => none
private def indM_jvgt : Option Instr → Option (Slot × Slot × UInt32)
  | some (.jvgt b i t) => some (b, i, t) | _ => none
private def indM_st4x (disp : UInt64) : Option Instr → Option (Slot × Slot × Slot)
  | some (.st4x v b i d') => if d' == disp then some (v, b, i) else none | _ => none
private def indM_jmp : Option Instr → Option UInt32
  | some (.jmp t) => some t | _ => none
private def indM_addM : Option Instr → Option (Slot × Slot × Slot)
  | some (.addM d a b 0xffffffffffffffff) => some (d, a, b) | _ => none
private def indM_ld1 : Option Instr → Option (Slot × Slot)
  | some (.ld1 d a 255) => some (d, a) | _ => none
private def indM_jsgt8 : Option Instr → Option (Slot × UInt32)
  | some (.jsgt8 a t) => some (a, t) | _ => none
private theorem indM_ld4x_eq {o : Option Instr} {disp : UInt64} {d b i : Slot}
    (h : indM_ld4x disp o = some (d, b, i)) : o = some (.ld4x d b i disp 0xffffffff) := by
  cases o with | none => cases h | some ins =>
    cases ins <;> try cases h
    unfold indM_ld4x at h
    split at h
    · rename_i heq; split at h
      · rename_i hd; cases h; rw [← beq_iff_eq.mp hd]; exact heq
      · cases h
    · cases h
private theorem indM_andI_eq {o : Option Instr} {d a : Slot} {m : UInt64}
    (h : indM_andI o = some (d, a, m)) : o = some (.andI d a m) := by
  cases o with | none => cases h | some ins => cases ins <;> first | (cases h; rfl) | cases h
private theorem indM_cmpINe0_eq {o : Option Instr} {d a : Slot} {sh : UInt8}
    (h : indM_cmpINe0 o = some (d, a, sh)) : o = some (.cmpI 1 d a 0 sh) := by
  cases o with | none => cases h | some ins =>
    cases ins <;> try cases h
    unfold indM_cmpINe0 at h; split at h <;> cases h; exact ‹_›
private theorem indM_addI64_eq {o : Option Instr} {imm : UInt64} {d a : Slot}
    (h : indM_addI64 imm o = some (d, a)) : o = some (.addI d a imm 0xffffffffffffffff) := by
  cases o with | none => cases h | some ins =>
    cases ins <;> try cases h
    unfold indM_addI64 at h
    split at h
    · rename_i heq; split at h
      · rename_i hi; cases h; rw [← beq_iff_eq.mp hi]; exact heq
      · cases h
    · cases h
private theorem indM_addI1_eq {o : Option Instr} {d a : Slot} {m : UInt64}
    (h : indM_addI1 o = some (d, a, m)) : o = some (.addI d a 1 m) := by
  cases o with | none => cases h | some ins =>
    cases ins <;> try cases h
    unfold indM_addI1 at h; split at h <;> cases h; exact ‹_›
private theorem indM_select_eq {o : Option Instr} {d c a b : Slot}
    (h : indM_select o = some (d, c, a, b)) : o = some (.select d c a b) := by
  cases o with | none => cases h | some ins => cases ins <;> first | (cases h; rfl) | cases h
private theorem indM_jult_eq {o : Option Instr} {a b : Slot} {t : UInt32}
    (h : indM_jult o = some (a, b, t)) : o = some (.jult a b t) := by
  cases o with | none => cases h | some ins => cases ins <;> first | (cases h; rfl) | cases h
private theorem indM_jtst_eq {o : Option Instr} {a : Slot} {m : UInt64} {t : UInt32}
    (h : indM_jtst o = some (a, m, t)) : o = some (.jtst a m t) := by
  cases o with | none => cases h | some ins => cases ins <;> first | (cases h; rfl) | cases h
private theorem indM_jvgt_eq {o : Option Instr} {b i : Slot} {t : UInt32}
    (h : indM_jvgt o = some (b, i, t)) : o = some (.jvgt b i t) := by
  cases o with | none => cases h | some ins => cases ins <;> first | (cases h; rfl) | cases h
private theorem indM_st4x_eq {o : Option Instr} {disp : UInt64} {v b i : Slot}
    (h : indM_st4x disp o = some (v, b, i)) : o = some (.st4x v b i disp) := by
  cases o with | none => cases h | some ins =>
    cases ins <;> dsimp only [indM_st4x] at h <;> try cases h
    split at h
    · rename_i hd; cases h; rw [beq_iff_eq.mp hd]
    · cases h
private theorem indM_jmp_eq {o : Option Instr} {t : UInt32}
    (h : indM_jmp o = some t) : o = some (.jmp t) := by
  cases o with | none => cases h | some ins => cases ins <;> first | (cases h; rfl) | cases h
private theorem indM_addM_eq {o : Option Instr} {d a b : Slot}
    (h : indM_addM o = some (d, a, b)) : o = some (.addM d a b 0xffffffffffffffff) := by
  cases o with | none => cases h | some ins =>
    cases ins <;> try cases h
    unfold indM_addM at h; split at h <;> cases h; exact ‹_›
private theorem indM_ld1_eq {o : Option Instr} {d a : Slot}
    (h : indM_ld1 o = some (d, a)) : o = some (.ld1 d a 255) := by
  cases o with | none => cases h | some ins =>
    cases ins <;> try cases h
    unfold indM_ld1 at h; split at h <;> cases h; exact ‹_›
private theorem indM_jsgt8_eq {o : Option Instr} {a : Slot} {t : UInt32}
    (h : indM_jsgt8 o = some (a, t)) : o = some (.jsgt8 a t) := by
  cases o with | none => cases h | some ins => cases ins <;> first | (cases h; rfl) | cases h
private theorem indOptBind_some {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y :=
  Option.bind_eq_some_iff.mp h
/-- Recognize Mode C2 (`watchCount`): stride-1/2 tagged watch counter. -/
def checkIndWatchCountAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndWatchCountDesc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 8 ≥ slice.size then none
  else
    indM_ld4x 0 slice[st]? >>= fun (t0, sBase, sIdx) =>
    indM_andI slice[st + 1]? >>= fun (t1, t0', maskBit) =>
    indM_cmpINe0 slice[st + 2]? >>= fun (t2, t1', _) =>
    indM_addI64 1 slice[st + 3]? >>= fun (t3, sIdx3) =>
    indM_addI64 2 slice[st + 4]? >>= fun (t4, sIdx4) =>
    indM_select slice[st + 5]? >>= fun (sIdx5, t2', t3', t4') =>
    indM_addI1 slice[st + 6]? >>= fun (sCnt, sCnt6, maskCnt) =>
    indM_jult slice[st + 7]? >>= fun (sIdx7, sLim, backPc) =>
    let exitOff := st + 8
    let eLive := liveIn.getD exitOff #[]
    let core : List Slot := [sIdx, sLim, sBase, sCnt]
    let regsOk := t0' == t0 && t1' == t1 && t2' == t2 && t3' == t3 && t4' == t4 &&
      sIdx3 == sIdx && sIdx4 == sIdx && sIdx5 == sIdx && sIdx7 == sIdx && sCnt6 == sCnt &&
      (maskCnt == 0xffffffff || maskCnt == 0xffffffffffffffff) &&
      backPc.toNat == e + st && eLive.size == ns
    let boundsOk := core.all (·.toNat < ns) && [t0, t1, t2, t3, t4].all (·.toNat < ns)
    let disjOk := sIdx != sLim && sIdx != sBase && sIdx != sCnt &&
      sLim != sBase && sLim != sCnt && sBase != sCnt &&
      indSlotNotIn t0 core && indSlotNotIn t1 core && indSlotNotIn t2 core &&
      indSlotNotIn t3 core && t3 != t2 &&
      t4 != t2 && t4 != t3 && t4 != sLim && t4 != sBase && t4 != sCnt
    let deadOk := !(eLive.getD t0.toNat false) && !(eLive.getD t1.toNat false) &&
      !(eLive.getD t2.toNat false) && !(eLive.getD t3.toNat false) &&
      (t4 == sIdx || !(eLive.getD t4.toNat false))
    if regsOk && boundsOk && disjOk && deadOk then
      some { sIdx := sIdx, sLim := sLim, sBase := sBase, sCnt := sCnt,
             maskBit := maskBit, maskCnt := maskCnt, headerOff := st, exitOff := exitOff }
    else none
/-- Structural extraction lemma for `checkIndWatchCountAt` (avoids `Instr` splitters in proofs). -/
public theorem checkIndWatchCountAt_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {wc : IndWatchCountDesc}
    (h : checkIndWatchCountAt fn slice liveIn st = some wc) :
    ∃ (t0 t1 t2 t3 t4 : Slot) (sh : UInt8) (backPc : UInt32),
      wc.headerOff = st ∧ wc.exitOff = st + 8 ∧ st + 8 < slice.size ∧
      backPc.toNat = fn.entry.toNat + st ∧
      (liveIn.getD (st + 8) #[]).size = fn.numSlots.toNat ∧
      slice[st]? = some (.ld4x t0 wc.sBase wc.sIdx 0 0xffffffff) ∧
      slice[st + 1]? = some (.andI t1 t0 wc.maskBit) ∧
      slice[st + 2]? = some (.cmpI 1 t2 t1 0 sh) ∧
      slice[st + 3]? = some (.addI t3 wc.sIdx 1 0xffffffffffffffff) ∧
      slice[st + 4]? = some (.addI t4 wc.sIdx 2 0xffffffffffffffff) ∧
      slice[st + 5]? = some (.select wc.sIdx t2 t3 t4) ∧
      slice[st + 6]? = some (.addI wc.sCnt wc.sCnt 1 wc.maskCnt) ∧
      slice[st + 7]? = some (.jult wc.sIdx wc.sLim backPc) ∧
      ([wc.sIdx, wc.sLim, wc.sBase, wc.sCnt, t0, t1, t2, t3, t4].all
        (·.toNat < fn.numSlots.toNat)) = true ∧
      (wc.sIdx != wc.sLim && wc.sIdx != wc.sBase && wc.sIdx != wc.sCnt &&
       wc.sLim != wc.sBase && wc.sLim != wc.sCnt && wc.sBase != wc.sCnt &&
       indSlotNotIn t0 [wc.sIdx, wc.sLim, wc.sBase, wc.sCnt] &&
       indSlotNotIn t1 [wc.sIdx, wc.sLim, wc.sBase, wc.sCnt] &&
       indSlotNotIn t2 [wc.sIdx, wc.sLim, wc.sBase, wc.sCnt] &&
       indSlotNotIn t3 [wc.sIdx, wc.sLim, wc.sBase, wc.sCnt] && t3 != t2 &&
       t4 != t2 && t4 != t3 && t4 != wc.sLim && t4 != wc.sBase && t4 != wc.sCnt) = true ∧
      (!(liveIn.getD (st + 8) #[]).getD t0.toNat false &&
       !(liveIn.getD (st + 8) #[]).getD t1.toNat false &&
       !(liveIn.getD (st + 8) #[]).getD t2.toNat false &&
       !(liveIn.getD (st + 8) #[]).getD t3.toNat false &&
       (t4 == wc.sIdx || !(liveIn.getD (st + 8) #[]).getD t4.toNat false)) = true := by
  unfold checkIndWatchCountAt at h; dsimp only at h
  split at h; · cases h
  rename_i hpre
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, not_or] at hpre
  obtain ⟨⟨t0, sBase, sIdx⟩, h0, h⟩ := indOptBind_some h
  obtain ⟨⟨t1, t0', maskBit⟩, h1, h⟩ := indOptBind_some h
  obtain ⟨⟨t2, t1', sh⟩, h2, h⟩ := indOptBind_some h
  obtain ⟨⟨t3, sIdx3⟩, h3, h⟩ := indOptBind_some h
  obtain ⟨⟨t4, sIdx4⟩, h4, h⟩ := indOptBind_some h
  obtain ⟨⟨sIdx5, t2', t3', t4'⟩, h5, h⟩ := indOptBind_some h
  obtain ⟨⟨sCnt, sCnt6, maskCnt⟩, h6, h⟩ := indOptBind_some h
  obtain ⟨⟨sIdx7, sLim, backPc⟩, h7, hcond⟩ := indOptBind_some h
  split at hcond; rotate_left; cases hcond
  rename_i hok; cases hcond
  have hC := Bool.and_eq_true .. |>.mp hok
  have hC1 := Bool.and_eq_true .. |>.mp hC.1
  have hC2 := Bool.and_eq_true .. |>.mp hC1.1
  have hRegs := hC2.1; have hBds := hC2.2; have hDisj := hC1.2; have hDead := hC.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hRegs
  rcases hRegs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hBackEq⟩, hExSz⟩
  subst t0'; subst t1'; subst t2'; subst t3'; subst t4'
  subst sIdx3; subst sIdx4; subst sIdx5; subst sIdx7; subst sCnt6
  refine ⟨t0, t1, t2, t3, t4, sh, backPc, rfl, rfl, by omega, hBackEq, hExSz,
    indM_ld4x_eq h0, indM_andI_eq h1, indM_cmpINe0_eq h2, indM_addI64_eq h3,
    indM_addI64_eq h4, indM_select_eq h5, indM_addI1_eq h6, indM_jult_eq h7, ?_, hDisj, hDead⟩
  simpa only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc] using hBds
private def indM_watchKl (slice : Array Instr) (kl : Nat) :
    Option (Slot × Slot × Slot × Slot × Slot × Slot ×
      Slot × Slot × Slot × Slot × UInt32 × UInt32) :=
  indM_st4x 0 slice[kl]? >>= fun (sW0k, sWstkk, sQ) =>
  indM_st4x 4 slice[kl + 1]? >>= fun (sCrefk, sWstkk2, sQk2) =>
  indM_addI64 2 slice[kl + 2]? >>= fun (sQkd, sQks) =>
  indM_jult slice[kl + 3]? >>= fun (sPk, sEnd, backPcK) =>
  indM_jmp slice[kl + 4]? >>= fun endPcK =>
  some (sW0k, sWstkk, sQ, sCrefk, sWstkk2, sQk2, sQkd, sQks, sPk, sEnd, backPcK, endPcK)
private def indM_watchBin (slice : Array Instr) (bin : Nat) :
    Option (Slot × Slot × Slot × Slot × UInt64 × Slot × Slot × Slot × Slot × Slot ×
      Slot × Slot × Slot × Slot × Slot × Slot × UInt32) :=
  indM_addI64 1 slice[bin]? >>= fun (sPbd, sPbs) =>
  indM_andI slice[bin + 1]? >>= fun (sBlk, sW0b, litMask) =>
  indM_addM slice[bin + 2]? >>= fun (sVptr, a2, b2) =>
  indM_ld1 slice[bin + 3]? >>= fun (sBv, sVptr3) =>
  indM_st4x 0 slice[bin + 4]? >>= fun (sW0b4, sWstkb, sQb) =>
  indM_addI64 1 slice[bin + 5]? >>= fun (sQbd, sQbs) =>
  indM_jsgt8 slice[bin + 6]? >>= fun (sBv6, blPc) =>
  some (sPbd, sPbs, sBlk, sW0b, litMask, sVptr, a2, b2, sBv, sVptr3, sW0b4, sWstkb, sQb,
    sQbd, sQbs, sBv6, blPc)
private theorem indM_watchKl_eq {slice : Array Instr} {kl : Nat}
    {sW0k sWstkk sQ sCrefk sWstkk2 sQk2 sQkd sQks sPk sEnd : Slot} {backPcK endPcK : UInt32}
    (h : indM_watchKl slice kl =
      some (sW0k, sWstkk, sQ, sCrefk, sWstkk2, sQk2, sQkd, sQks, sPk, sEnd, backPcK, endPcK)) :
    slice[kl]? = some (.st4x sW0k sWstkk sQ 0) ∧
    slice[kl + 1]? = some (.st4x sCrefk sWstkk2 sQk2 4) ∧
    slice[kl + 2]? = some (.addI sQkd sQks 2 0xffffffffffffffff) ∧
    slice[kl + 3]? = some (.jult sPk sEnd backPcK) ∧
    slice[kl + 4]? = some (.jmp endPcK) := by
  unfold indM_watchKl at h
  obtain ⟨⟨_, _, _⟩, h0, h⟩ := indOptBind_some h
  obtain ⟨⟨_, _, _⟩, h1, h⟩ := indOptBind_some h
  obtain ⟨⟨_, _⟩, h2, h⟩ := indOptBind_some h
  obtain ⟨⟨_, _, _⟩, h3, h⟩ := indOptBind_some h
  obtain ⟨_, h4, h⟩ := indOptBind_some h; cases h
  exact ⟨indM_st4x_eq h0, indM_st4x_eq h1, indM_addI64_eq h2, indM_jult_eq h3, indM_jmp_eq h4⟩
private theorem indM_watchBin_eq {slice : Array Instr} {bin : Nat}
    {sPbd sPbs sBlk sW0b sVptr a2 b2 sBv sVptr3 sW0b4 sWstkb sQb sQbd sQbs sBv6 : Slot}
    {litMask : UInt64} {blPc : UInt32}
    (h : indM_watchBin slice bin =
      some (sPbd, sPbs, sBlk, sW0b, litMask, sVptr, a2, b2, sBv, sVptr3, sW0b4, sWstkb, sQb,
        sQbd, sQbs, sBv6, blPc)) :
    slice[bin]? = some (.addI sPbd sPbs 1 0xffffffffffffffff) ∧
    slice[bin + 1]? = some (.andI sBlk sW0b litMask) ∧
    slice[bin + 2]? = some (.addM sVptr a2 b2 0xffffffffffffffff) ∧
    slice[bin + 3]? = some (.ld1 sBv sVptr3 255) ∧
    slice[bin + 4]? = some (.st4x sW0b4 sWstkb sQb 0) ∧
    slice[bin + 5]? = some (.addI sQbd sQbs 1 0xffffffffffffffff) ∧
    slice[bin + 6]? = some (.jsgt8 sBv6 blPc) := by
  unfold indM_watchBin at h
  obtain ⟨⟨_, _⟩, h0, h⟩ := indOptBind_some h
  obtain ⟨⟨_, _, _⟩, h1, h⟩ := indOptBind_some h
  obtain ⟨⟨_, _, _⟩, h2, h⟩ := indOptBind_some h
  obtain ⟨⟨_, _⟩, h3, h⟩ := indOptBind_some h
  obtain ⟨⟨_, _, _⟩, h4, h⟩ := indOptBind_some h
  obtain ⟨⟨_, _⟩, h5, h⟩ := indOptBind_some h
  obtain ⟨⟨_, _⟩, h6, h⟩ := indOptBind_some h; cases h
  exact ⟨indM_addI64_eq h0, indM_andI_eq h1, indM_addM_eq h2, indM_ld1_eq h3,
    indM_st4x_eq h4, indM_addI64_eq h5, indM_jsgt8_eq h6⟩
private def indM_watchSt (slice : Array Instr) (st : Nat) :=
  indM_ld4x 0 slice[st]? >>= fun (sW0, sWstk, sP) =>
  indM_jtst slice[st + 1]? >>= fun (sW0_1, binMask, binPc) =>
  indM_ld4x 4 slice[st + 2]? >>= fun (sCref, sWstk2, sP2) =>
  indM_addI64 2 slice[st + 3]? >>= fun (sP3d, sP3s) =>
  indM_jvgt slice[st + 4]? >>= fun (sVals, sW0_4, klPc) =>
  if sW0_1 == sW0 && sWstk2 == sWstk && sP2 == sP && sP3d == sP && sP3s == sP && sW0_4 == sW0 then
    some (sW0, sWstk, sP, binMask, binPc, sCref, sVals, klPc)
  else none
private theorem indM_watchSt_eq {slice : Array Instr} {st : Nat}
    {sW0 sWstk sP sCref sVals : Slot} {binMask : UInt64} {binPc klPc : UInt32}
    (h : indM_watchSt slice st = some (sW0, sWstk, sP, binMask, binPc, sCref, sVals, klPc)) :
    slice[st]? = some (.ld4x sW0 sWstk sP 0 0xffffffff) ∧
    slice[st + 1]? = some (.jtst sW0 binMask binPc) ∧
    slice[st + 2]? = some (.ld4x sCref sWstk sP 4 0xffffffff) ∧
    slice[st + 3]? = some (.addI sP sP 2 0xffffffffffffffff) ∧
    slice[st + 4]? = some (.jvgt sVals sW0 klPc) := by
  unfold indM_watchSt at h
  obtain ⟨⟨_, _, _⟩, h0, h⟩ := indOptBind_some h
  obtain ⟨⟨_, _, _⟩, h1, h⟩ := indOptBind_some h
  obtain ⟨⟨_, _, _⟩, h2, h⟩ := indOptBind_some h
  obtain ⟨⟨_, _⟩, h3, h⟩ := indOptBind_some h
  obtain ⟨⟨_, _, _⟩, h4, h⟩ := indOptBind_some h
  dsimp only at h
  split at h
  · rename_i hc; cases h; simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨indM_ld4x_eq h0, indM_jtst_eq h1, indM_ld4x_eq h2, indM_addI64_eq h3, indM_jvgt_eq h4⟩
  · cases h
/-- Recognize Mode B3 (`watchSkip`, `kl`-anchored): blocker-satisfied binary & large watch
compactor, firing only once watch #0 is already satisfied (zero overhead on unsat watches). -/
def checkIndWatchSkipAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (kl : Nat) : Option IndWatchSkipDesc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || kl + 4 ≥ slice.size then none
  else
    indM_watchKl slice kl >>= fun
      (sW0k, sWstkk, sQ, sCrefk, sWstkk2, sQk2, sQkd, sQks, sPk, sEnd, backPcK, endPcK) =>
    if e ≤ backPcK.toNat && e ≤ endPcK.toNat &&
        backPcK.toNat - e + 5 < slice.size && endPcK.toNat - e < slice.size then
      let st := backPcK.toNat - e; let endOff := endPcK.toNat - e
      indM_watchSt slice st >>= fun (sW0, sWstk, sP, binMask, binPc, sCref, sVals, klPc) =>
      if e ≤ binPc.toNat && klPc.toNat == e + kl && binPc.toNat - e + 7 < slice.size then
        let bin := binPc.toNat - e
        indM_watchBin slice bin >>= fun
          (sPbd, sPbs, sBlk, sW0b, litMask, sVptr, a2, b2, sBv, sVptr3, sW0b4, sWstkb, sQb,
            sQbd, sQbs, sBv6, blPc) =>
        indCommArg? a2 b2 sBlk >>= fun sValsB =>
        if e ≤ blPc.toNat && blPc.toNat - e + 1 < slice.size then
          let bl := blPc.toNat - e
          let largeUnsatOff := st + 5; let binUnsatOff := bin + 7
          indM_jult slice[bl]? >>= fun (sPbl, sEndBl, backPcBl) =>
          indM_jmp slice[bl + 1]? >>= fun endPcBl =>
          let allSlots : List Slot :=
            [sP, sQ, sEnd, sWstk, sVals, sW0, sCref, sBlk, sVptr, sBv]
          let lLive := liveIn.getD largeUnsatOff #[]
          let bLive := liveIn.getD binUnsatOff #[]
          let eLive := liveIn.getD endOff #[]
          let regsOk := sW0k == sW0 && sWstkk == sWstk && sCrefk == sCref &&
            sWstkk2 == sWstk && sQk2 == sQ && sQkd == sQ && sQks == sQ && sPk == sP &&
            sPbd == sP && sPbs == sP && sW0b == sW0 && sValsB == sVals &&
            sVptr3 == sVptr && sW0b4 == sW0 && sWstkb == sWstk && sQb == sQ &&
            sQbd == sQ && sQbs == sQ && sBv6 == sBv && sPbl == sP && sEndBl == sEnd &&
            backPcBl == backPcK && endPcBl == endPcK &&
            lLive.size == ns && bLive.size == ns && eLive.size == ns
          let boundsOk := allSlots.all (·.toNat < ns) && indSlotsAllDistinct allSlots
          let deadOk :=
            !(lLive.getD sBlk.toNat false) && !(lLive.getD sVptr.toNat false) &&
            !(lLive.getD sBv.toNat false) &&
            !(bLive.getD sW0.toNat false) && !(bLive.getD sCref.toNat false) &&
            !(eLive.getD sW0.toNat false) && !(eLive.getD sCref.toNat false) &&
            !(eLive.getD sBlk.toNat false) && !(eLive.getD sVptr.toNat false) &&
            !(eLive.getD sBv.toNat false)
          if regsOk && boundsOk && deadOk then
            some { sP := sP, sQ := sQ, sEnd := sEnd, sWstk := sWstk, sVals := sVals,
                   sW0 := sW0, sCref := sCref, sBlk := sBlk, sVptr := sVptr, sBv := sBv,
                   binMask := binMask, litMask := litMask, headerOff := kl,
                   largeUnsatOff := largeUnsatOff, binUnsatOff := binUnsatOff, endOff := endOff }
          else none
        else none
      else none
    else none
/-- Structural extraction lemma for `checkIndWatchSkipAt` (avoids `Instr` splitters in proofs). -/
public theorem checkIndWatchSkipAt_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {kl : Nat} {ws : IndWatchSkipDesc}
    (h : checkIndWatchSkipAt fn slice liveIn kl = some ws) :
    ∃ (st bin bl : Nat) (binPc klPc blPc backPcK endPcK backPcBl : UInt32) (a2 b2 : Slot),
      ws.headerOff = kl ∧ ws.largeUnsatOff = st + 5 ∧ ws.binUnsatOff = bin + 7 ∧
      st + 5 < slice.size ∧ kl + 4 < slice.size ∧ bin + 7 < slice.size ∧ bl + 1 < slice.size ∧
      binPc.toNat = fn.entry.toNat + bin ∧ klPc.toNat = fn.entry.toNat + kl ∧
      blPc.toNat = fn.entry.toNat + bl ∧ backPcK.toNat = fn.entry.toNat + st ∧
      backPcBl.toNat = fn.entry.toNat + st ∧ endPcK.toNat = fn.entry.toNat + ws.endOff ∧
      slice[st]? = some (.ld4x ws.sW0 ws.sWstk ws.sP 0 0xffffffff) ∧
      slice[st + 1]? = some (.jtst ws.sW0 ws.binMask binPc) ∧
      slice[st + 2]? = some (.ld4x ws.sCref ws.sWstk ws.sP 4 0xffffffff) ∧
      slice[st + 3]? = some (.addI ws.sP ws.sP 2 0xffffffffffffffff) ∧
      slice[st + 4]? = some (.jvgt ws.sVals ws.sW0 klPc) ∧
      slice[kl]? = some (.st4x ws.sW0 ws.sWstk ws.sQ 0) ∧
      slice[kl + 1]? = some (.st4x ws.sCref ws.sWstk ws.sQ 4) ∧
      slice[kl + 2]? = some (.addI ws.sQ ws.sQ 2 0xffffffffffffffff) ∧
      slice[kl + 3]? = some (.jult ws.sP ws.sEnd backPcK) ∧
      slice[kl + 4]? = some (.jmp endPcK) ∧
      slice[bin]? = some (.addI ws.sP ws.sP 1 0xffffffffffffffff) ∧
      slice[bin + 1]? = some (.andI ws.sBlk ws.sW0 ws.litMask) ∧
      slice[bin + 2]? = some (.addM ws.sVptr a2 b2 0xffffffffffffffff) ∧
      slice[bin + 3]? = some (.ld1 ws.sBv ws.sVptr 255) ∧
      slice[bin + 4]? = some (.st4x ws.sW0 ws.sWstk ws.sQ 0) ∧
      slice[bin + 5]? = some (.addI ws.sQ ws.sQ 1 0xffffffffffffffff) ∧
      slice[bin + 6]? = some (.jsgt8 ws.sBv blPc) ∧
      slice[bl]? = some (.jult ws.sP ws.sEnd backPcBl) ∧
      slice[bl + 1]? = some (.jmp endPcK) ∧
      indCommArg? a2 b2 ws.sBlk = some ws.sVals ∧
      ([ws.sP, ws.sQ, ws.sEnd, ws.sWstk, ws.sVals, ws.sW0, ws.sCref, ws.sBlk, ws.sVptr,
        ws.sBv].all (·.toNat < fn.numSlots.toNat)) = true ∧
      indSlotsAllDistinct [ws.sP, ws.sQ, ws.sEnd, ws.sWstk, ws.sVals, ws.sW0, ws.sCref, ws.sBlk,
        ws.sVptr, ws.sBv] = true ∧
      (liveIn.getD (st + 5) #[]).size = fn.numSlots.toNat ∧
      (liveIn.getD (bin + 7) #[]).size = fn.numSlots.toNat ∧
      (liveIn.getD ws.endOff #[]).size = fn.numSlots.toNat ∧
      (!(liveIn.getD (st + 5) #[]).getD ws.sBlk.toNat false &&
       !(liveIn.getD (st + 5) #[]).getD ws.sVptr.toNat false &&
       !(liveIn.getD (st + 5) #[]).getD ws.sBv.toNat false &&
       !(liveIn.getD (bin + 7) #[]).getD ws.sW0.toNat false &&
       !(liveIn.getD (bin + 7) #[]).getD ws.sCref.toNat false &&
       !(liveIn.getD ws.endOff #[]).getD ws.sW0.toNat false &&
       !(liveIn.getD ws.endOff #[]).getD ws.sCref.toNat false &&
       !(liveIn.getD ws.endOff #[]).getD ws.sBlk.toNat false &&
       !(liveIn.getD ws.endOff #[]).getD ws.sVptr.toNat false &&
       !(liveIn.getD ws.endOff #[]).getD ws.sBv.toNat false) = true := by
  unfold checkIndWatchSkipAt at h; dsimp only at h
  split at h; · cases h
  rename_i hpre
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, not_or] at hpre
  obtain ⟨⟨sW0k, sWstkk, sQ, sCrefk, sWstkk2, sQk2, sQkd, sQks, sPk, sEnd, backPcK, endPcK⟩,
    hklM, h⟩ := indOptBind_some h
  split at h; rotate_left; cases h
  rename_i hStC; simp only [Bool.and_eq_true, decide_eq_true_eq] at hStC
  rcases hStC with ⟨⟨⟨hBackLe, hEndLe⟩, hStLt⟩, hEndLt⟩
  obtain ⟨⟨sW0, sWstk, sP, binMask, binPc, sCref, sVals, klPc⟩, hstM, h⟩ := indOptBind_some h
  split at h; rotate_left; cases h
  rename_i hBinC; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBinC
  rcases hBinC with ⟨⟨hBinLe, hKlEq⟩, hBinLt⟩
  obtain ⟨⟨sPbd, sPbs, sBlk, sW0b, litMask, sVptr, a2, b2, sBv, sVptr3, sW0b4, sWstkb, sQb,
    sQbd, sQbs, sBv6, blPc⟩, hbinM, h⟩ := indOptBind_some h
  obtain ⟨sValsB, hcomm, h⟩ := indOptBind_some h
  split at h; rotate_left; cases h
  rename_i hBlC; simp only [Bool.and_eq_true, decide_eq_true_eq] at hBlC
  rcases hBlC with ⟨hBlLe, hBlLt⟩
  obtain ⟨⟨sPbl, sEndBl, backPcBl⟩, hbl0, h⟩ := indOptBind_some h
  obtain ⟨endPcBl, hbl1, hcond⟩ := indOptBind_some h
  split at hcond; rotate_left; cases hcond
  rename_i hok; cases hcond
  have hC := Bool.and_eq_true .. |>.mp hok; have hC1 := Bool.and_eq_true .. |>.mp hC.1
  have hRegs := hC1.1; have hBD := Bool.and_eq_true .. |>.mp hC1.2; have hDead := hC.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hRegs
  rcases hRegs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hLSz⟩,
    hBSz⟩, hESz⟩
  obtain ⟨hs0, hs1, hs2, hs3, hs4⟩ := indM_watchSt_eq hstM
  obtain ⟨hkl0, hkl1, hkl2, hkl3, hkl4⟩ := indM_watchKl_eq hklM
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6⟩ := indM_watchBin_eq hbinM
  exact ⟨backPcBl.toNat - fn.entry.toNat, binPc.toNat - fn.entry.toNat, blPc.toNat - fn.entry.toNat,
    binPc, klPc, blPc, backPcBl, endPcBl, backPcBl, a2, b2, rfl, rfl, rfl, hStLt, by omega,
    hBinLt, hBlLt, by omega, hKlEq, by omega, by omega, by omega, by dsimp only; omega,
    hs0, hs1, hs2, hs3, hs4, hkl0, hkl1, hkl2, hkl3, hkl4, hb0, hb1, hb2, hb3, hb4, hb5, hb6,
    indM_jult_eq hbl0, indM_jmp_eq hbl1, hcomm, hBD.1, hBD.2, hLSz, hBSz, hESz, hDead⟩
end
@[expose] public section
/-- Unified decidable recognizer for all `IndirectScanKernel` modes at offset `st`. -/
def checkIndirectScanAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndirectScanDesc :=
  match checkIndU32U8At fn slice liveIn st with
  | some d => some (.u32U8 d)
  | none =>
    match checkIndI32AbsScanAt fn slice liveIn st with
    | some d => some (.i32AbsScan d)
    | none =>
      match checkIndI32AbsClearAt fn slice liveIn st with
      | some d => some (.i32AbsClear d)
      | none =>
        match checkIndU32U32CountAt fn slice liveIn st with
        | some d => some (.u32U32Count d)
        | none =>
          match checkIndLink32U8At fn slice liveIn st with
          | some d => some (.link32U8 d)
          | none =>
            match checkIndWatchCountAt fn slice liveIn st with
            | some wc => some (.u32U32Count (IndU32U32CountDesc.ofWatchCount wc))
            | none =>
              match checkIndWatchSkipAt fn slice liveIn st with
              | some ws => some (.i32AbsScan (IndI32AbsScanDesc.ofWatchSkip ws))
              | none => none
/-- Fast linear filter for functions that can contain an `IndirectScanKernel`. -/
@[inline] def isIndirectScanSeedInstr : Instr → Bool
  | .ld4 .. | .ld4x .. => true
  | _ => false
/-! ## 5. Zero-Allocation Pure-`USize` CPS `IndirectScanKernel` Helpers -/
@[inline] def indSlotByteOkU (hiSz sU : USize) : Bool :=
  sU * 8 + 7 < hiSz
public theorem indSlotByteOkU_iff {hi : ByteArray} {s : Slot} (hhi : hi.size < USize.size) :
    indSlotByteOkU hi.usize s.toUSize = true ↔ s.toNat * 8 + 7 < hi.size := by
  have hsLt : s.toNat < 65536 := s.toNat_lt
  have husz : 2 ^ 32 ≤ USize.size := USize.le_size
  have hsU : s.toUSize.toNat = s.toNat := by simp
  have h8 : (8 : USize).toNat = 8 := by
    change (USize.ofNat 8).toNat = 8
    rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  have h7 : (7 : USize).toNat = 7 := by
    change (USize.ofNat 7).toNat = 7
    rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  have hmul : (s.toUSize * 8).toNat = s.toNat * 8 := by
    rw [USize.toNat_mul, h8, hsU, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  have hadd : (s.toUSize * 8 + 7).toNat = s.toNat * 8 + 7 := by
    rw [USize.toNat_add, h7, hmul, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  have hhiU : hi.usize.toNat = hi.size := by
    rw [ByteArray.usize, USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt hhi]
  unfold indSlotByteOkU
  rw [decide_eq_true_iff, USize.lt_iff_toNat_lt, hadd, hhiU]
@[inline] def indSlotOptOkU (hiSz : USize) (s? : @& Option Slot) : Bool :=
  match s? with
  | none => true
  | some s => indSlotByteOkU hiSz s.toUSize
public theorem indSlotOptOkU_iff {hi : ByteArray} {s? : Option Slot}
    (hhi : hi.size < USize.size) :
    indSlotOptOkU hi.usize s? = true ↔ indSlotOptOk hi.size s? = true := by
  cases s? with
  | none => simp [indSlotOptOkU, indSlotOptOk]
  | some s =>
    simp only [indSlotOptOkU, indSlotOptOk, decide_eq_true_iff]
    exact indSlotByteOkU_iff hhi
/-- Dependent CPS eliminator over `KernelLinOut Nat` for `IndirectScanKernel`. -/
def indLinOutDispatch {α : Type} (o : KernelLinOut Nat)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ o = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α) : α :=
  @KernelLinOut.casesOn Nat (fun x => o = x → α) o
    (fun ex hi' mem' h => kOk (USize.ofNat ex) hi' mem' ⟨ex, rfl, h⟩)
    (fun hi' mem' h => kFail hi' mem' h) rfl
public theorem indLinOutDispatch_okEx {α : Type} {o : KernelLinOut Nat}
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ o = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α)
    {exitOffU : USize} {hi' mem' : ByteArray}
    (h : ∃ ex, exitOffU = USize.ofNat ex ∧ o = .ok ex hi' mem') :
    kOk exitOffU hi' mem' h = indLinOutDispatch o kOk kFail := by
  rcases h with ⟨ex, rfl, ho⟩; subst ho; rfl
public theorem indLinOutDispatch_fallback {α : Type} {o : KernelLinOut Nat}
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ o = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α)
    {hi' mem' : ByteArray} (h : o = .fallback hi' mem') :
    kFail hi' mem' h = indLinOutDispatch o kOk kFail := by
  subst h; rfl
@[always_inline] def withIndSlotU {α : Type} (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (s : Slot) (onFail : (¬ s.toNat * 8 + 7 < hi.size) → α)
    (k : (v : UInt64) → (hs : s.toNat * 8 + 7 < hi.size) → v = Frame.get hi s hs hhi → α) : α :=
  if hU : indSlotByteOkU hi.usize s.toUSize then
    let hs := (indSlotByteOkU_iff hhi).mp hU
    k (Frame.get hi s hs hhi) hs rfl
  else
    onFail (fun h => hU ((indSlotByteOkU_iff hhi).mpr h))
public theorem withIndSlotU_eq {α : Type} {hi : ByteArray} {hhi : hi.size < USize.size}
    {s : Slot} {x : α}
    {onFail : (¬ s.toNat * 8 + 7 < hi.size) → α}
    {k : (v : UInt64) → (hs : s.toNat * 8 + 7 < hi.size) → v = Frame.get hi s hs hhi → α}
    (hF : ∀ h, onFail h = x) (hT : ∀ v hs hv, k v hs hv = x) :
    withIndSlotU hi hhi s onFail k = x := by
  unfold withIndSlotU; split; exact hT _ _ _; exact hF _
public theorem ind_u32_sub1_eq {f : UInt32} (h0 : ¬ (f == 0) = true) :
    f.toNat = (f - 1).toNat + 1 := by
  have hne : f ≠ 0 := fun h => h0 (by simp [h])
  have hpos : 0 < f.toNat := Nat.pos_of_ne_zero fun hz => hne (UInt32.toNat.inj hz)
  have hle : (1 : UInt32) ≤ f := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ f.toNat; omega)
  rw [UInt32.toNat_sub_of_le _ _ hle]; change f.toNat = f.toNat - 1 + 1; omega
public theorem ind_slotGet_set_self {hi : ByteArray} {s : Slot} {v : UInt64}
    (hs : Frame.SlotOk hi s) (hhi : hi.size < USize.size)
    (hs' : Frame.SlotOk (Frame.set hi s v hs hhi) s)
    (hhi' : (Frame.set hi s v hs hhi).size < USize.size) :
    Frame.get (Frame.set hi s v hs hhi) s hs' hhi' = v := by
  unfold Frame.get Frame.set Frame.slotGet Frame.slotSet ld8 st8
  exact ByteArray.ugetUInt64LE_usetUInt64LE_self hi (Frame.slotOff s) v _
public theorem ind_slotGet_set_other {hi : ByteArray} {s1 s2 : Slot} {v : UInt64}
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
public theorem indSetSz_get_self {sz : Nat} {hlim : sz < USize.size} {hi : ByteArray}
    {hsz : hi.size = sz} {s : Slot} {v : UInt64} {hs : s.toNat * 8 + 7 < sz}
    {hs' : Frame.SlotOk (indSetSz sz hlim hi hsz s v hs).1 s}
    {hlim' : (indSetSz sz hlim hi hsz s v hs).1.size < USize.size} :
    Frame.get (indSetSz sz hlim hi hsz s v hs).1 s hs' hlim' = v := by
  dsimp only [indSetSz]; exact ind_slotGet_set_self ..
public theorem indSetSz_get_other {sz : Nat} {hlim : sz < USize.size} {hi : ByteArray}
    {hsz : hi.size = sz} {s1 s2 : Slot} {v : UInt64} (hne : s1 ≠ s2)
    {hs1 : s1.toNat * 8 + 7 < sz} {hs2 : s2.toNat * 8 + 7 < sz}
    {hs2' : Frame.SlotOk (indSetSz sz hlim hi hsz s1 v hs1).1 s2}
    {hlim' : (indSetSz sz hlim hi hsz s1 v hs1).1.size < USize.size} :
    Frame.get (indSetSz sz hlim hi hsz s1 v hs1).1 s2 hs2' hlim' =
      Frame.get hi s2 (by unfold Frame.SlotOk; rw [hsz]; exact hs2) (by rw [hsz]; exact hlim) := by
  dsimp only [indSetSz]
  exact ind_slotGet_set_other hne _ (by unfold Frame.SlotOk; rw [hsz]; exact hs2) _ hs2' hlim'
public theorem ind_vis_add_ne {vis0 : UInt64} {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 65536) :
    vis0 + UInt64.ofNat k ≠ vis0 := by
  intro heq
  have h := congrArg UInt64.toNat heq
  have hkN : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, hkN] at h
  have hv := vis0.toNat_lt
  by_cases hlt : vis0.toNat + k < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hmod : (vis0.toNat + k) % 2 ^ 64 = vis0.toNat + k - 2 ^ 64 := by
      have h1 : vis0.toNat + k < 2 * 2 ^ 64 := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at h; omega
public theorem ind_u64_add1_dec {i lim : UInt64} (hnw : i < 0xffffffffffffffff)
    (hlt : i + 1 < lim) : lim.toNat - (i + 1).toNat < lim.toNat - i.toNat := by
  have h1 : i.toNat < (0xffffffffffffffff : UInt64).toNat := hnw
  have h2 : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have h1u : (1 : UInt64).toNat = 1 := rfl
  have hstep : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1u]; exact Nat.mod_eq_of_lt (by omega)
  have hltN : (i + 1).toNat < lim.toNat := hlt; omega
/-- Non-CPS zero-allocation Mode A (`u32_u8_scan`) loop returning a single unboxed `UInt64`
index (`iF < lim` -> found at `iF`; `iF == lim` -> not found; `0xffffffffffffffff` -> fallback).
-/
def indU32U8IdxFast (idx32 hasOff : Bool) (cmpKind : UInt8)
    (arr tbl off lim imm sz : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64) (i : UInt64) : UInt64 :=
  let idxEff := if hasOff then off + i else i
  let a4 := indU32Addr arr idxEff
  if h4 : indAddr4Ok sz a4 then
    let cand := ld4 mem a4.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz
    let a1 := tbl + cand
    if h1 : indAddr1Ok sz a1 then
      let v := ld1 mem a1.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
      if indU8Hit cmpKind imm v then i
      else if hnw : (if idx32 then i < 0xffffffff else i < 0xffffffffffffffff) then
        let i1 := i + 1
        if i1 < lim then
          indU32U8IdxFast idx32 hasOff cmpKind arr tbl off lim imm sz mem hsz hszEq i1
        else i1
      else 0xffffffffffffffff
    else 0xffffffffffffffff
  else 0xffffffffffffffff
termination_by lim.toNat - i.toNat
decreasing_by
  have hno : i.toNat + 1 < 2 ^ 64 := by
    cases idx32 <;> simp only [Bool.false_eq_true] at hnw
    · have : i.toNat < 0xffffffffffffffff := hnw; omega
    · have : i.toNat < 0xffffffff := hnw; omega
  have hstep : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  have _ : (i + 1).toNat < lim.toNat := by assumption
  omega
/-- Constructive specification of `indU32U8IdxFast` when `i < lim < 0xffffffffffffffff`. -/
def IndU32U8IdxSpec (idx32 hasOff : Bool) (cmpKind : UInt8)
    (arr tbl off lim imm sz : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64) (i iF : UInt64) : Prop :=
  (iF < lim →
    indAddr4Ok sz (indU32Addr arr (if hasOff then off + iF else iF)) = true) ∧
  (iF < lim →
    ∀ (h4 : indAddr4Ok sz (indU32Addr arr (if hasOff then off + iF else iF)) = true),
    indAddr1Ok sz (tbl + ld4 mem (indU32Addr arr (if hasOff then off + iF else iF)).toUSize
      (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz) = true) ∧
  (iF < lim →
    ∀ (h4 : indAddr4Ok sz (indU32Addr arr (if hasOff then off + iF else iF)) = true)
    (h1 : indAddr1Ok sz (tbl + ld4 mem (indU32Addr arr (if hasOff then off + iF else iF)).toUSize
      (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz) = true),
    let cand := ld4 mem (indU32Addr arr (if hasOff then off + iF else iF)).toUSize
      (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz
    let v := ld1 mem (tbl + cand).toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
    indU32U8Core idx32 hasOff cmpKind arr tbl off lim imm mem hsz i =
      some (true, iF, cand, v)) ∧
  (iF = lim →
    indAddr4Ok sz (indU32Addr arr (if hasOff then off + (lim - 1) else lim - 1)) = true) ∧
  (iF = lim →
    ∀ (h4 : indAddr4Ok sz (indU32Addr arr (if hasOff then off + (lim - 1) else lim - 1)) = true),
    indAddr1Ok sz (tbl + ld4 mem (indU32Addr arr
      (if hasOff then off + (lim - 1) else lim - 1)).toUSize
      (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz) = true) ∧
  (iF = lim →
    ∀ (h4 : indAddr4Ok sz (indU32Addr arr (if hasOff then off + (lim - 1) else lim - 1)) = true)
    (h1 : indAddr1Ok sz (tbl + ld4 mem (indU32Addr arr
      (if hasOff then off + (lim - 1) else lim - 1)).toUSize
      (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz) = true),
    let cand := ld4 mem (indU32Addr arr (if hasOff then off + (lim - 1) else lim - 1)).toUSize
      (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz
    let v := ld1 mem (tbl + cand).toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
    indU32U8Core idx32 hasOff cmpKind arr tbl off lim imm mem hsz i =
      some (false, lim, cand, v)) ∧
  (¬ iF < lim → iF ≠ lim →
    indU32U8Core idx32 hasOff cmpKind arr tbl off lim imm mem hsz i = none)
public theorem indU32U8IdxFast_spec (idx32 hasOff : Bool) (cmpKind : UInt8)
    (arr tbl off lim imm sz : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64) (i : UInt64)
    (hlti : i < lim) (hlimMax : lim < 0xffffffffffffffff) :
    IndU32U8IdxSpec idx32 hasOff cmpKind arr tbl off lim imm sz mem hsz hszEq i
      (indU32U8IdxFast idx32 hasOff cmpKind arr tbl off lim imm sz mem hsz hszEq i) := by
  have hmaxNotLt : ¬ ((0xffffffffffffffff : UInt64) < lim) := fun h => by
    have : lim.toNat < (0xffffffffffffffff : UInt64).toNat := hlimMax
    have : (0xffffffffffffffff : UInt64).toNat < lim.toNat := h; omega
  have hmaxNe : (0xffffffffffffffff : UInt64) ≠ lim := fun h => by
    have := congrArg UInt64.toNat h
    have : lim.toNat < (0xffffffffffffffff : UInt64).toNat := hlimMax; omega
  have mkFail : indU32U8Core idx32 hasOff cmpKind arr tbl off lim imm mem hsz i = none →
      IndU32U8IdxSpec idx32 hasOff cmpKind arr tbl off lim imm sz mem hsz hszEq i
        0xffffffffffffffff := fun hN =>
    ⟨fun h => absurd h hmaxNotLt, fun h => absurd h hmaxNotLt, fun h => absurd h hmaxNotLt,
     fun h => absurd h hmaxNe, fun h => absurd h hmaxNe, fun h => absurd h hmaxNe, fun _ _ => hN⟩
  rw [indU32U8IdxFast]; dsimp only
  by_cases h4 : indAddr4Ok sz (indU32Addr arr (if hasOff then off + i else i)) = true
  · rw [dite_eq_left h4]
    by_cases h1 : indAddr1Ok sz (tbl + ld4 mem
        (indU32Addr arr (if hasOff then off + i else i)).toUSize
        (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz) = true
    · rw [dite_eq_left h1]
      by_cases hhit : indU8Hit cmpKind imm (ld1 mem
          (tbl + ld4 mem (indU32Addr arr (if hasOff then off + i else i)).toUSize
            (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz).toUSize
          (indAddr1Ok_lt hsz (hszEq ▸ h1))) = true
      · rw [ite_eq_left hhit]
        have hiNe : i ≠ lim := fun h => by
          have : i.toNat < lim.toNat := hlti; rw [h] at this; omega
        refine ⟨fun _ => h4, fun _ _ => h1, fun _ _ _ => ?_,
          fun h => absurd h hiNe, fun h => absurd h hiNe, fun h => absurd h hiNe,
          fun h => absurd hlti h⟩
        rw [indU32U8Core, dite_eq_left (hszEq ▸ h4), dite_eq_left (hszEq ▸ h1), ite_eq_left hhit]
      · rw [ite_eq_right hhit]
        by_cases hnw : (if idx32 then i < 0xffffffff else i < 0xffffffffffffffff)
        · rw [dite_eq_left hnw]
          have hno : i.toNat + 1 < 2 ^ 64 := by
            have : i.toNat < lim.toNat := hlti
            have : lim.toNat < 0xffffffffffffffff := hlimMax; omega
          have hstep : (i + 1).toNat = i.toNat + 1 := by
            rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
          by_cases hlt : i + 1 < lim
          · rw [ite_eq_left hlt]
            have hrec := indU32U8IdxFast_spec idx32 hasOff cmpKind arr tbl off lim imm sz mem
              hsz hszEq (i + 1) hlt hlimMax
            have hcore : indU32U8Core idx32 hasOff cmpKind arr tbl off lim imm mem hsz i =
                indU32U8Core idx32 hasOff cmpKind arr tbl off lim imm mem hsz (i + 1) := by
              conv => lhs; rw [indU32U8Core]
              rw [dite_eq_left (hszEq ▸ h4), dite_eq_left (hszEq ▸ h1), ite_eq_right hhit,
                dite_eq_left hnw, dite_eq_left hlt]
            unfold IndU32U8IdxSpec at hrec ⊢; rw [hcore]; exact hrec
          · rw [ite_eq_right hlt]
            have h1' : i.toNat < lim.toNat := hlti; have h2' : ¬ (i + 1).toNat < lim.toNat := hlt
            have hi1Eq : i + 1 = lim := UInt64.toNat.inj (by omega)
            have hsub : lim - 1 = i := UInt64.toNat.inj (by
              rw [UInt64.toNat_sub_of_le lim 1 (UInt64.le_iff_toNat_le.mpr (by
                change 1 ≤ lim.toNat; omega))]
              change lim.toNat - 1 = i.toNat; omega)
            rw [hi1Eq]
            have hnotLt : ¬ (lim < lim) := Nat.lt_irrefl _
            refine ⟨fun h => absurd h hnotLt, fun h => absurd h hnotLt, fun h => absurd h hnotLt,
              fun _ => hsub ▸ h4, fun _ _ => hsub ▸ h1, fun _ _ _ => ?_,
              fun _ hne => absurd rfl hne⟩
            rw [indU32U8Core, dite_eq_left (hszEq ▸ h4), dite_eq_left (hszEq ▸ h1),
              ite_eq_right hhit, dite_eq_left hnw, dite_eq_right hlt, hi1Eq]; simp only [hsub]
        · rw [dite_eq_right hnw]
          exact mkFail (by rw [indU32U8Core, dite_eq_left (hszEq ▸ h4), dite_eq_left (hszEq ▸ h1),
            ite_eq_right hhit, dite_eq_right hnw])
    · rw [dite_eq_right h1]
      exact mkFail (by rw [indU32U8Core, dite_eq_left (hszEq ▸ h4), dite_eq_right (hszEq ▸ h1)])
  · rw [dite_eq_right h4]; exact mkFail (by rw [indU32U8Core, dite_eq_right (hszEq ▸ h4)])
termination_by lim.toNat - i.toNat
decreasing_by
  have _ : i.toNat < lim.toNat := hlti
  have _ : lim.toNat < (0xffffffffffffffff : UInt64).toNat := hlimMax
  have h1u : (1 : UInt64).toNat = 1 := rfl
  have _ : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1u]; exact Nat.mod_eq_of_lt (by omega)
  have _ : (i + 1).toNat < lim.toNat := hlt
  omega
end
end LeanQbe.T.FastInterp
