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
public import LeanQbe.T.FastInterp.IndirectScanKernelExt

/-! # Generic Pure-Lean Indirect Table-Scan Kernels (`LeanQbe.T.FastInterp.IndirectScanKernel`)
Standalone M1-clean generic stdlib indirect-indexed scan kernels (`subop = 6`). -/
namespace LeanQbe.T.FastInterp
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
public section

/-! ## 1. Descriptors & Arithmetic Helpers -/
/-- Mode A: `u32` array -> `u8`/`i8` table lookup scan (`cmpKind`: 0..3). -/
structure IndU32U8Desc where
  (sIdx sLim sArr sTbl sCand : Slot) (sOff? sVal? : Option Slot) (cmpKind : UInt8)
  (imm : UInt64) (idx32 : Bool) (headerOff foundOff exitOff : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Mode B3 (`watchSkip`): blocker-satisfied binary & large watch compactor. -/
structure IndWatchSkipDesc where
  (sP sQ sEnd sWstk sVals sW0 sCref sBlk sVptr sBv : Slot) (binMask litMask : UInt64)
  (headerOff largeUnsatOff binUnsatOff endOff : Nat) deriving DecidableEq, Repr, BEq, Inhabited
/-- Mode C2 (`watchCount`): stride-1/2 tagged watch counter. -/
structure IndWatchCountDesc where
  (sIdx sLim sBase sCnt : Slot) (maskBit maskCnt : UInt64) (headerOff exitOff : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Mode B1: signed `i32` stream -> `i8` signed-value scan (`rupInner` / Phase-1). -/
structure IndI32AbsScanDesc where
  (sP sVb sLit32 sLit sSign sIdx sVal sValOut : Slot) (sUnit? : Option Slot)
  (headerOff nonNegOff zeroOff failOff : Nat) (watchSkip? : Option IndWatchSkipDesc := none)
  deriving DecidableEq, Repr, BEq, Inhabited
@[expose] def IndI32AbsScanDesc.ofWatchSkip (ws : IndWatchSkipDesc) : IndI32AbsScanDesc :=
  { sP := 0, sVb := 0, sLit32 := 0, sLit := 0, sSign := 0, sIdx := 0, sVal := 0, sValOut := 0,
    sUnit? := some 0, headerOff := ws.headerOff, nonNegOff := ws.largeUnsatOff,
    zeroOff := ws.binUnsatOff, failOff := ws.endOff, watchSkip? := some ws }
/-- Mode B2: signed `i32` stream -> `mem8[vb + |lit|] = 0` clear, or wrapped `IndExtDesc`. -/
structure IndI32AbsClearDesc where
  (sP sEnd sVb : Slot) (headerOff exitOff : Nat) (ext? : Option IndExtDesc := none)
  deriving DecidableEq, Repr, BEq, Inhabited
@[expose] def IndI32AbsClearDesc.ofExt (e : IndExtDesc) : IndI32AbsClearDesc :=
  { sP := 0, sEnd := 0, sVb := 0, headerOff := e.headerOff, exitOff := e.exitOff, ext? := some e }
/-- Mode C: `u32` array -> guarded `u32` table equality count (`kissat_walk_break_value`). -/
structure IndU32U32CountDesc where
  (sIdx sLim sBase1 sOff1 sBound sBase2 sOff2 sAcc : Slot) (imm maskAcc : UInt64)
  (headerOff exitSkipOff exitHitOff : Nat) (watchCount? : Option IndWatchCountDesc := none)
  deriving DecidableEq, Repr, BEq, Inhabited
@[expose] def IndU32U32CountDesc.ofWatchCount (wc : IndWatchCountDesc) : IndU32U32CountDesc :=
  { sIdx := 0, sLim := 0, sBase1 := 0, sOff1 := 0, sBound := 0, sBase2 := 0, sOff2 := 0, sAcc := 0,
    imm := 0, maskAcc := 0, headerOff := wc.headerOff, exitSkipOff := wc.exitOff,
    exitHitOff := wc.exitOff, watchCount? := some wc }
/-- Mode D: linked-list `u32` pair -> masked `u8` table skip. -/
structure IndLink32U8Desc where
  (sW sPrev sVis sLink sTbl sNxt sWb sP0 sP1 : Slot) (sBv? sPv? sBvv? sSkip? : Option Slot)
  (mask imm sent : UInt64) (isTopTested : Bool) (headerOff breakOff endOff : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited
/-- Unified `IndirectScanKernel` (`subop = 6`) descriptor. -/
inductive IndirectScanDesc where
  | u32U8 (d : IndU32U8Desc) | i32AbsScan (d : IndI32AbsScanDesc)
  | i32AbsClear (d : IndI32AbsClearDesc) | u32U32Count (d : IndU32U32CountDesc)
  | link32U8 (d : IndLink32U8Desc) deriving DecidableEq, Repr, BEq
end
@[expose] public section
/-- Header offset of any `IndirectScanDesc`. -/
@[inline] def IndirectScanDesc.headerOff : IndirectScanDesc → Nat
  | .u32U8 d => d.headerOff
  | .i32AbsScan d => match d.watchSkip? with | some ws => ws.headerOff | none => d.headerOff
  | .i32AbsClear d => match d.ext? with | some e => e.headerOff | none => d.headerOff
  | .u32U32Count d => match d.watchCount? with | some wc => wc.headerOff | none => d.headerOff
  | .link32U8 d => d.headerOff
/-- Exit offsets of any `IndirectScanDesc`. -/
@[inline] def IndirectScanDesc.exitOffs : IndirectScanDesc → List Nat
  | .u32U8 d => [d.foundOff, d.exitOff]
  | .i32AbsScan d => match d.watchSkip? with
    | some ws => [ws.largeUnsatOff, ws.binUnsatOff, ws.endOff]
    | none => if d.sUnit?.isSome then [d.nonNegOff, d.zeroOff, d.failOff]
              else [d.nonNegOff, d.zeroOff]
  | .i32AbsClear d => match d.ext? with | some e => [e.exitOff] | none => [d.exitOff]
  | .u32U32Count d => match d.watchCount? with
    | some wc => [wc.exitOff] | none => [d.exitSkipOff, d.exitHitOff]
  | .link32U8 d => [d.breakOff, d.endOff]
@[inline] def indSext32 (x : UInt64) : UInt64 := (((x <<< 32).toInt64) >>> 32).toUInt64
@[inline] def indAshr63 (x : UInt64) : UInt64 :=
  ((x <<< 0).toInt64 >>> (0 + 63 : UInt64).toInt64).toUInt64
@[inline] def indSext8 (x : UInt64) : UInt64 := (((x <<< 56).toInt64) >>> 56).toUInt64
@[inline] def indIsNeg64 (x : UInt64) : Bool := decide (x.toInt64 < 0)
@[inline] def indU8Hit (cmpKind : UInt8) (imm v : UInt64) : Bool :=
  if cmpKind == 0 then v != imm else if cmpKind == 1 then v == imm
  else if cmpKind == 2 then (v &&& 0x80) == 0 else v - 1 < 0x7f
/-! ## 2. Pure-Lean Zero-Trap Executors (`execIndirectScanHi`) -/
def indU32U8Core (idx32 hasOff : Bool) (cmpKind : UInt8) (arr tbl off lim imm : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (i : UInt64) :
    Option (Bool × UInt64 × UInt64 × UInt64) :=
  let sz := mem.size.toUInt64; let idxEff := if hasOff then off + i else i
  let a4 := indU32Addr arr idxEff
  if h4 : indAddr4Ok sz a4 then
    let cand := ld4 mem a4.toUSize (indAddr4Ok_lt hsz h4) hsz; let a1 := tbl + cand
    if h1 : indAddr1Ok sz a1 then
      let v := ld1 mem a1.toUSize (indAddr1Ok_lt hsz h1)
      if indU8Hit cmpKind imm v then some (true, i, cand, v)
      else if hnw : (if idx32 then i < 0xffffffff else i < 0xffffffffffffffff) then
        let i1 := i + 1
        if _hlt : i1 < lim then
          indU32U8Core idx32 hasOff cmpKind arr tbl off lim imm mem hsz i1
        else some (false, i1, cand, v)
      else none else none else none
termination_by lim.toNat - i.toNat
decreasing_by
  have hno : i.toNat + 1 < 2 ^ 64 := by
    cases idx32 <;> simp only [Bool.false_eq_true] at hnw
    (· have : i.toNat < 0xffffffffffffffff := hnw; omega); have : i.toNat < 0xffffffff := hnw; omega
  have _ : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt hno
  have _ : (i + 1).toNat < lim.toNat := _hlt; omega
/-- Execute Mode A (`IndU32U8Desc`) on flat frame `hi` and memory `mem`. -/
@[inline] def execIndU32U8Hi (d : @& IndU32U8Desc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsIdx : d.sIdx.toNat * 8 + 7 < sz then if hsLim : d.sLim.toNat * 8 + 7 < sz then
    if hsArr : d.sArr.toNat * 8 + 7 < sz then if hsTbl : d.sTbl.toNat * 8 + 7 < sz then
    if hsCand : d.sCand.toNat * 8 + 7 < sz then
      let off? : Option UInt64 := match d.sOff? with
        | none => some 0
        | some sO => if hO : sO.toNat * 8 + 7 < sz then some (Frame.get hi sO hO hhi) else none
      match off? with
      | none => .fallback hi mem
      | some off =>
        let i0 := Frame.get hi d.sIdx hsIdx hhi; let lim := Frame.get hi d.sLim hsLim hhi
        let arr := Frame.get hi d.sArr hsArr hhi; let tbl := Frame.get hi d.sTbl hsTbl hhi
        match indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm mem hsz i0 with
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
            else .fallback hi mem
    else .fallback hi mem else .fallback hi mem else .fallback hi mem
    else .fallback hi mem else .fallback hi mem
  else .fallback hi mem
end
/-- Exit reason for Mode B1 (`i32_abs_i8_scan`). -/
public inductive IndAbsExit where | nonNeg | zero | fail deriving DecidableEq, Repr, BEq, Inhabited
@[expose] public section
/-- Mode B1 core loop (`i32_abs_i8_scan`), fuel-bounded. -/
def indI32AbsScanCore (vb : UInt64) (unit? : @& Option UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) : Nat → UInt64 → UInt64 →
    Option (IndAbsExit × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
  | 0, _, _ => none
  | fuel + 1, p, lit32 =>
    let sz := mem.size.toUInt64; let lit := indSext32 lit32; let sign := indAshr63 lit
    let idx := vb + ((lit ^^^ sign) - sign)
    if h1 : indAddr1Ok sz idx then
      let raw := ld1 mem idx.toUSize (indAddr1Ok_lt hsz h1); let sval := indSext8 raw
      let valOut := (sval ^^^ sign) - sign; let p1 := p + 4
      if indIsNeg64 valOut then
        match unit? with
        | some u =>
          let negLit := 0 - lit
          if u == negLit then some (.fail, p1, negLit, lit, sign, idx, valOut)
          else if h4 : indAddr4Ok sz p1 then
            let nxt := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h4) hsz
            if nxt != 0 then indI32AbsScanCore vb unit? mem hsz fuel p1 nxt
            else some (.zero, p1, nxt, lit, sign, idx, valOut)
          else none
        | none =>
          if h4 : indAddr4Ok sz p1 then
            let nxt := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h4) hsz
            if nxt != 0 then indI32AbsScanCore vb none mem hsz fuel p1 nxt
            else some (.zero, p1, nxt, lit, sign, idx, valOut)
          else none
      else some (.nonNeg, p1, lit32, lit, sign, idx, valOut)
    else none
/-- Execute Mode B1 (`IndI32AbsScanDesc`) on flat frame `hi` and memory `mem`. -/
@[inline] def execIndI32AbsScanHi (d : @& IndI32AbsScanDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsP : d.sP.toNat * 8 + 7 < sz then if hsVb : d.sVb.toNat * 8 + 7 < sz then
    if hsL32 : d.sLit32.toNat * 8 + 7 < sz then if hsLit : d.sLit.toNat * 8 + 7 < sz then
    if hsSign : d.sSign.toNat * 8 + 7 < sz then if hsIdx : d.sIdx.toNat * 8 + 7 < sz then
    if hsValOut : d.sValOut.toNat * 8 + 7 < sz then
      let unit?? : Option (Option UInt64) := match d.sUnit? with
        | none => some none
        | some sU => if hU : sU.toNat * 8 + 7 < sz then some (some (Frame.get hi sU hU hhi))
                     else none
      match unit?? with
      | none => .fallback hi mem
      | some unit? =>
        let p0 := Frame.get hi d.sP hsP hhi; let vb := Frame.get hi d.sVb hsVb hhi
        let lit320 := Frame.get hi d.sLit32 hsL32 hhi
        match indI32AbsScanCore vb unit? mem hsz 65536 p0 lit320 with
        | none => .fallback hi mem
        | some (ex, pF, lit32F, litF, signF, idxF, valOutF) =>
          let r1 := indSetSz sz hhi hi rfl d.sLit32 lit32F hsL32
          let r2 := indSetSz sz hhi r1.1 r1.2 d.sLit litF hsLit
          let r3 := indSetSz sz hhi r2.1 r2.2 d.sSign signF hsSign
          let r4 := indSetSz sz hhi r3.1 r3.2 d.sIdx idxF hsIdx
          let r5 := indSetSz sz hhi r4.1 r4.2 d.sValOut valOutF hsValOut
          let r6 := indSetSz sz hhi r5.1 r5.2 d.sP pF hsP; match ex with
          | .nonNeg => .ok d.nonNegOff r6.1 mem
          | .zero => .ok d.zeroOff (indSetSz sz hhi r6.1 r6.2 d.sLit32 lit32F hsL32).1 mem
          | .fail => .ok d.failOff (indSetSz sz hhi r6.1 r6.2 d.sLit32 lit32F hsL32).1 mem
    else .fallback hi mem else .fallback hi mem else .fallback hi mem else .fallback hi mem
    else .fallback hi mem else .fallback hi mem else .fallback hi mem
  else .fallback hi mem
/-- Mode B2 Pass 1: verify every `q ∈ [p, pEnd)` (step 4) computes an in-bounds `pa` disjoint
from `[p0, pEnd)`. -/
def indAbsClearCheck (p0 pEnd vb : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (q : UInt64) (hmod : (pEnd.toNat - q.toNat) % 4 = 0) : Bool :=
  if hlt : q < pEnd then
    have hq4 : q.toUSize.toNat + 3 < mem.size := by
      have hltN : q.toNat < pEnd.toNat := hlt; have hqUszLt : q.toNat < USize.size := by omega
      rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hqUszLt]; omega
    let raw := ld4 mem q.toUSize hq4 hsz; let lit := indSext32 raw; let sign := indAshr63 lit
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
  have _hstep : (q + 4).toNat = q.toNat + 4 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  omega
def indAbsClearSafe (pEnd vb q : UInt64) (mem : ByteArray) : Prop :=
  ∃ (p0 : UInt64) (mem0 : ByteArray) (hsz0 : mem0.size < USize.size)
    (hend0 : pEnd.toNat ≤ mem0.size) (hmod0 : (pEnd.toNat - q.toNat) % 4 = 0),
    p0 ≤ q ∧ mem.size = mem0.size ∧
    indAbsClearCheck p0 pEnd vb mem0 hsz0 hend0 q hmod0 = true ∧
    ∀ k (hk : k < mem.size) (hk0 : k < mem0.size), q.toNat ≤ k → k < pEnd.toNat →
      mem[k]'hk = mem0[k]'hk0
private theorem indAbsClearLd4Eq {pEnd q : UInt64} {mem mem0 : ByteArray}
    (hsz : mem.size < USize.size) (hsz0 : mem0.size < USize.size) (_hend0 : pEnd.toNat ≤ mem0.size)
    (hszEq : mem.size = mem0.size) (hlt : q < pEnd) (hmod : (pEnd.toNat - q.toNat) % 4 = 0)
    (hq4 : q.toUSize.toNat + 3 < mem.size) (hagree : ∀ k (hk : k < mem.size) (hk0 : k < mem0.size),
      q.toNat ≤ k → k < pEnd.toNat → mem[k]'hk = mem0[k]'hk0) :
    ld4 mem q.toUSize hq4 hsz = ld4 mem0 q.toUSize (hszEq ▸ hq4) hsz0 := by
  have hltN : q.toNat < pEnd.toNat := hlt
  have hsz2 : mem0.size < 2 ^ System.Platform.numBits := hsz0
  have hqUsz : q.toUSize.toNat = q.toNat := by
    rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (by omega)
  have hq3 : q.toNat + 3 < pEnd.toNat := by omega
  have hb (j : Nat) (hj : j < 4) : mem[q.toUSize.toNat + j]'(by rw [hqUsz]; omega) =
      mem0[q.toUSize.toNat + j]'(by rw [hqUsz, ← hszEq]; omega) :=
    hagree (q.toUSize.toNat + j) (by rw [hqUsz]; omega) (by rw [hqUsz, ← hszEq]; omega)
      (by rw [hqUsz]; omega) (by rw [hqUsz]; omega)
  have hb0 : mem[q.toUSize.toNat]'(by rw [hqUsz]; omega) =
      mem0[q.toUSize.toNat]'(by rw [hqUsz, ← hszEq]; omega) := by simpa using hb 0 (by decide)
  dsimp only [ld4]; congr 1; rw [ByteArray.ugetUInt32LE_eq_bytes, ByteArray.ugetUInt32LE_eq_bytes,
    hb0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
theorem indAbsClearSafe_init (p0 pEnd vb : UInt64) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hend : pEnd.toNat ≤ mem.size) (hmod : (pEnd.toNat - p0.toNat) % 4 = 0)
    (hchk : indAbsClearCheck p0 pEnd vb mem hsz hend p0 hmod = true) :
    indAbsClearSafe pEnd vb p0 mem :=
  ⟨p0, mem, hsz, hend, hmod, UInt64.le_refl p0, rfl, hchk, fun _ _ _ _ _ => rfl⟩
theorem indAbsClearSafe_ok {pEnd vb q : UInt64} {mem : ByteArray} (hsz : mem.size < USize.size)
    (_hend : pEnd.toNat ≤ mem.size) (hlt : q < pEnd) (hmod : (pEnd.toNat - q.toNat) % 4 = 0)
    (hq4 : q.toUSize.toNat + 3 < mem.size) (hsafe : indAbsClearSafe pEnd vb q mem) :
    indAddr1Ok mem.size.toUInt64 (vb + ((indSext32 (ld4 mem q.toUSize hq4 hsz) ^^^
      indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz))) -
      indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz)))) = true := by
  rcases hsafe with ⟨p0, mem0, hsz0, hend0, hmod0, _, hszEq, hchk, hagree⟩
  have hld := indAbsClearLd4Eq hsz hsz0 hend0 hszEq hlt hmod hq4 hagree
  unfold indAbsClearCheck at hchk; simp only [hlt, ↓reduceDIte] at hchk; split at hchk
  · rename_i hcond; simp only [Bool.and_eq_true] at hcond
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
  refine (?_ : mem1[k]'hk = mem[k]'hkm).trans (hagree k hkm hk0 (by omega) hkhi)
  dsimp only [mem1, st1]
  change (mem.data.set pa.toUSize.toNat 0 hpaLt)[k]'(by simp only [Array.size_set]; exact hkm) =
    mem.data[k]'hkm; exact Array.getElem_set_ne hpaLt hkm (by omega)
/-- Mode B2 Pass 2: clear `mem8[vb + |sext32(ld4 q)|] := 0` for `q ∈ [p, pEnd)` step 4. -/
def indAbsClearExec (pEnd vb : UInt64) (q : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (hmod : (pEnd.toNat - q.toNat) % 4 = 0)
    (hsafe : indAbsClearSafe pEnd vb q mem) : ByteArray :=
  if hlt : q < pEnd then
    have hq4 : q.toUSize.toNat + 3 < mem.size := by
      have hltN : q.toNat < pEnd.toNat := hlt; have hqUszLt : q.toNat < USize.size := by omega
      rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hqUszLt]; omega
    let raw := ld4 mem q.toUSize hq4 hsz; let lit := indSext32 raw; let sign := indAshr63 lit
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
  have _hstep : (q + 4).toNat = q.toNat + 4 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  omega
/-- Execute Mode B2 (`IndI32AbsClearDesc`) on flat frame `hi` and memory `mem`. -/
@[inline] def execIndI32AbsClearHi (d : @& IndI32AbsClearDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsP : d.sP.toNat * 8 + 7 < sz then if hsEnd : d.sEnd.toNat * 8 + 7 < sz then
    if hsVb : d.sVb.toNat * 8 + 7 < sz then
      let p0 := Frame.get hi d.sP hsP hhi; let pEnd := Frame.get hi d.sEnd hsEnd hhi
      let vb := Frame.get hi d.sVb hsVb hhi
      if hord : p0 < pEnd && pEnd ≤ mem.size.toUInt64 && ((pEnd - p0) &&& 3) == 0 then
        have hparts : p0 < pEnd ∧ pEnd.toNat ≤ mem.size ∧ (pEnd.toNat - p0.toNat) % 4 = 0 := by
          have husz : USize.size ≤ 2 ^ 64 := USize.size_le
          have hszNat : mem.size.toUInt64.toNat = mem.size := by
            rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hord
          have hlt : p0 < pEnd := hord.1.1; have hle : p0 ≤ pEnd := UInt64.le_of_lt hlt
          have hend : pEnd.toNat ≤ mem.size := by
            have : pEnd.toNat ≤ mem.size.toUInt64.toNat := hord.1.2; omega
          have hsub : (pEnd - p0).toNat = pEnd.toNat - p0.toNat :=
            UInt64.toNat_sub_of_le pEnd p0 hle
          have hm4 : (pEnd.toNat - p0.toNat) % 4 = 0 := by
            have heq := congrArg UInt64.toNat hord.2; rw [UInt64.toNat_and, hsub] at heq
            change ((pEnd.toNat - p0.toNat) &&& (2 ^ 2 - 1)) = 0 at heq
            rwa [Nat.and_two_pow_sub_one_eq_mod] at heq
          exact ⟨hlt, hend, hm4⟩
        if hchk : indAbsClearCheck p0 pEnd vb mem hsz hparts.2.1 p0 hparts.2.2 then
          let mem' := indAbsClearExec pEnd vb p0 mem hsz hparts.2.1 hparts.2.2
            (indAbsClearSafe_init p0 pEnd vb mem hsz hparts.2.1 hparts.2.2 hchk)
          .ok d.exitOff (Frame.set hi d.sP pEnd hsP hhi) mem'
        else .fallback hi mem else .fallback hi mem
    else .fallback hi mem else .fallback hi mem else .fallback hi mem
  else .fallback hi mem
/-- Mode C core loop (`u32_u32_count`), rotated (`i < lim` checked on backedge). -/
def indU32U32CountCore (base1 off1 bound base2 off2 imm maskAcc lim : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (i acc : UInt64) :
    Option (Bool × UInt64 × UInt64) :=
  let sz := mem.size.toUInt64; let a1 := indU32Addr base1 (off1 + i)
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
    else if hnw : i < 0xffffffffffffffff then
      let i1 := i + 1
      if _hlt : i1 < lim then
        indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz i1 acc
      else some (false, i1, acc)
    else none else none
termination_by lim.toNat - i.toNat
decreasing_by
  all_goals
    have hno : i.toNat + 1 < 2 ^ 64 := by have : i.toNat < 0xffffffffffffffff := hnw; omega
    have hstep : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
    have hltN : (i + 1).toNat < lim.toNat := _hlt; omega
/-- Execute Mode C (`IndU32U32CountDesc`) on flat frame `hi` and memory `mem`. -/
@[inline] def execIndU32U32CountHi (d : @& IndU32U32CountDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsIdx : d.sIdx.toNat * 8 + 7 < sz then if hsLim : d.sLim.toNat * 8 + 7 < sz then
    if hsB1 : d.sBase1.toNat * 8 + 7 < sz then if hsO1 : d.sOff1.toNat * 8 + 7 < sz then
    if hsBnd : d.sBound.toNat * 8 + 7 < sz then if hsB2 : d.sBase2.toNat * 8 + 7 < sz then
    if hsO2 : d.sOff2.toNat * 8 + 7 < sz then if hsAcc : d.sAcc.toNat * 8 + 7 < sz then
      let i0 := Frame.get hi d.sIdx hsIdx hhi; let lim := Frame.get hi d.sLim hsLim hhi
      let b1 := Frame.get hi d.sBase1 hsB1 hhi; let o1 := Frame.get hi d.sOff1 hsO1 hhi
      let bnd := Frame.get hi d.sBound hsBnd hhi; let b2 := Frame.get hi d.sBase2 hsB2 hhi
      let o2 := Frame.get hi d.sOff2 hsO2 hhi; let acc0 := Frame.get hi d.sAcc hsAcc hhi
      match indU32U32CountCore b1 o1 bnd b2 o2 d.imm d.maskAcc lim mem hsz i0 acc0 with
      | none => .fallback hi mem
      | some (hit, iF, accF) =>
        let r1 := indSetSz sz hhi hi rfl d.sIdx iF hsIdx
        let r2 := indSetSz sz hhi r1.1 r1.2 d.sAcc accF hsAcc
        .ok (if hit then d.exitHitOff else d.exitSkipOff) r2.1 mem
    else .fallback hi mem else .fallback hi mem else .fallback hi mem else .fallback hi mem
    else .fallback hi mem else .fallback hi mem else .fallback hi mem else .fallback hi mem
  else .fallback hi mem
end
/-- Result of Mode D (`link32_u8_skip`) loop. -/
public structure IndLinkRes where
  isEnd : Bool
  (w prev vis nxt wb p0 p1 bv pv bvv : UInt64)
  deriving DecidableEq, Repr, BEq
@[expose] public section
/-- Mode D core loop (`link32_u8_skip`), fuel-bounded (`65536`). -/
def indLink32U8Core (isTopTested : Bool) (link tbl mask imm sent : UInt64)
    (skip? : @& Option UInt64) (mem : @& ByteArray) (hsz : mem.size < USize.size) :
    Nat → UInt64 → UInt64 → UInt64 → Option IndLinkRes
  | 0, _, _, _ => none
  | fuel + 1, w, prev, vis =>
    if isTopTested && w == sent then some ⟨true, w, prev, vis, 0, 0, 0, 0, 0, 0, 0⟩
    else
      let sz := mem.size.toUInt64; let wp0 := (w <<< 1) &&& 0xffffffff; let p0 := link + (wp0 <<< 2)
      if h0 : indAddr4Ok sz p0 then
        let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz h0) hsz
        let wp1 := (wp0 + 1) &&& 0xffffffff; let p1 := link + (wp1 <<< 2)
        if h1 : indAddr4Ok sz p1 then
          let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h1) hsz
          let vis1 := vis + 1; let bv := wb &&& mask
          match skip? with
          | some skipLit =>
            if bv == skipLit then some ⟨false, w, prev, vis1, nxt, wb, p0, p1, bv, 0, 0⟩
            else
              let pv := tbl + bv
              if h2 : indAddr1Ok sz pv then
                let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz h2)
                if bvv != imm then some ⟨false, w, prev, vis1, nxt, wb, p0, p1, bv, pv, bvv⟩
                else
                  indLink32U8Core isTopTested link tbl mask imm sent skip? mem hsz fuel nxt w vis1
              else none
          | none =>
            let pv := tbl + bv
            if h2 : indAddr1Ok sz pv then
              let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz h2)
              if bvv == imm then
                if nxt == sent then some ⟨true, w, prev, vis1, nxt, wb, p0, p1, bv, pv, bvv⟩
                else indLink32U8Core isTopTested link tbl mask imm sent none mem hsz fuel nxt w vis1
              else some ⟨false, w, prev, vis1, nxt, wb, p0, p1, bv, pv, bvv⟩
            else none else none else none
/-- Execute Mode D (`IndLink32U8Desc`) on flat frame `hi` and memory `mem`. -/
@[inline] def indSlotOptOk (sz : Nat) (s? : Option Slot) : Bool :=
  match s? with | none => true | some s => decide (s.toNat * 8 + 7 < sz)
@[inline] def execIndLink32U8Hi (d : @& IndLink32U8Desc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsW : d.sW.toNat * 8 + 7 < sz then if hsPrev : d.sPrev.toNat * 8 + 7 < sz then
    if hsVis : d.sVis.toNat * 8 + 7 < sz then if hsLink : d.sLink.toNat * 8 + 7 < sz then
    if hsTbl : d.sTbl.toNat * 8 + 7 < sz then if hsNxt : d.sNxt.toNat * 8 + 7 < sz then
    if hsWb : d.sWb.toNat * 8 + 7 < sz then if hsP0 : d.sP0.toNat * 8 + 7 < sz then
    if hsP1 : d.sP1.toNat * 8 + 7 < sz then
      let skip?? : Option (Option UInt64) := match d.sSkip? with
        | none => some none
        | some sSk => if hSk : sSk.toNat * 8 + 7 < sz then some (some (Frame.get hi sSk hSk hhi))
                      else none
      match skip?? with
      | none => .fallback hi mem
      | some skip? =>
        let w0 := Frame.get hi d.sW hsW hhi; let prev0 := Frame.get hi d.sPrev hsPrev hhi
        let vis0 := Frame.get hi d.sVis hsVis hhi; let link := Frame.get hi d.sLink hsLink hhi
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
            let hsBv : ∀ s, d.sBv? = some s → s.toNat * 8 + 7 < sz := fun s hs => by
              simp only [indSlotOptOk, hs, Bool.and_eq_true, decide_eq_true_eq] at hOpt
              exact hOpt.1.1
            let hsPv : ∀ s, d.sPv? = some s → s.toNat * 8 + 7 < sz := fun s hs => by
              simp only [indSlotOptOk, hs, Bool.and_eq_true, decide_eq_true_eq] at hOpt
              exact hOpt.1.2
            let hsBvv : ∀ s, d.sBvv? = some s → s.toNat * 8 + 7 < sz := fun s hs => by
              simp only [indSlotOptOk, hs, Bool.and_eq_true, decide_eq_true_eq] at hOpt
              exact hOpt.2
            let r1 := indSetSz sz hhi hi rfl d.sW r.w hsW
            let r2 := indSetSz sz hhi r1.1 r1.2 d.sPrev r.prev hsPrev
            let r3 := indSetSz sz hhi r2.1 r2.2 d.sVis r.vis hsVis
            let r4 := indSetSz sz hhi r3.1 r3.2 d.sNxt r.nxt hsNxt
            let r5 := indSetSz sz hhi r4.1 r4.2 d.sWb r.wb hsWb
            let r6 := indSetSz sz hhi r5.1 r5.2 d.sP0 r.p0 hsP0
            let r7 := indSetSz sz hhi r6.1 r6.2 d.sP1 r.p1 hsP1
            let r8 := match hBv : d.sBv? with
              | none => r7 | some s => indSetSz sz hhi r7.1 r7.2 s r.bv (hsBv s hBv)
            let r9 := match hPv : d.sPv? with
              | none => r8 | some s => indSetSz sz hhi r8.1 r8.2 s r.pv (hsPv s hPv)
            let r10 := match hBvv : d.sBvv? with
              | none => r9 | some s => indSetSz sz hhi r9.1 r9.2 s r.bvv (hsBvv s hBvv)
            .ok (if r.isEnd then d.endOff else d.breakOff) r10.1 mem
          else .fallback hi mem
    else .fallback hi mem else .fallback hi mem else .fallback hi mem else .fallback hi mem
    else .fallback hi mem else .fallback hi mem else .fallback hi mem else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem
end
public theorem ind_usize_toUInt64 {mem : ByteArray} (hsz : mem.size < USize.size) :
    mem.usize.toUInt64 = mem.size.toUInt64 := by
  have h1 : mem.usize.toNat = mem.size := by
    rw [ByteArray.usize, USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt hsz]
  have h64 : USize.size ≤ 2 ^ 64 := USize.size_le
  apply UInt64.toNat.inj; show mem.usize.toUInt64.toNat = mem.size.toUInt64.toNat
  rw [USize.toNat_toUInt64, h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
public theorem indWatchRange4_fit {memSize : Nat} {base lim : UInt64} (hsz : memSize < USize.size)
    (h : (base ≤ memSize.toUInt64 && lim ≤ ((memSize.toUInt64 - base) >>> 2)) = true) :
    base.toNat + lim.toNat * 4 ≤ memSize := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszN : memSize.toUInt64.toNat = memSize := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hb : base.toNat ≤ memSize := by have : base.toNat ≤ memSize.toUInt64.toNat := h.1; omega
  have hshr : ((memSize.toUInt64 - base) >>> 2).toNat = (memSize - base.toNat) / 4 := by
    rw [UInt64.toNat_shiftRight, show (2 : UInt64).toNat % 64 = 2 from rfl,
      Nat.shiftRight_eq_div_pow, UInt64.toNat_sub_of_le _ _ h.1, hszN]
  have : lim.toNat ≤ ((memSize.toUInt64 - base) >>> 2).toNat := h.2; omega
public theorem indWatchAddr4_ok {memSize : Nat} {base lim i : UInt64}
    (hfit : base.toNat + lim.toNat * 4 ≤ memSize) (hsz : memSize < USize.size) (hlt : i < lim) :
    (indU32Addr base i).toUSize.toNat + 3 < memSize := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le; have hltN : i.toNat < lim.toNat := hlt
  have : memSize < 2 ^ System.Platform.numBits := hsz
  have hshl : (i <<< 2).toNat = i.toNat * 4 := by
    rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  unfold indU32Addr; rw [UInt64.toNat_toUSize, UInt64.toNat_add, hshl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
public theorem indWatchCopy_fits {memSize : Nat} {wstk p0 q0 pEnd endV : UInt64}
    (hsz : memSize < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ memSize)
    (hq : q0 ≤ p0) (hp : p0 ≤ pEnd) (he : pEnd ≤ endV) :
    (indU32Addr wstk q0).toUSize.toNat + (pEnd - p0).toUSize.toNat * 4 ≤ memSize ∧
    (indU32Addr wstk p0).toUSize.toNat + (pEnd - p0).toUSize.toNat * 4 ≤ memSize := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsz2 : memSize < 2 ^ System.Platform.numBits := hsz
  have hqN : q0.toNat ≤ p0.toNat := hq; have hpN : p0.toNat ≤ pEnd.toNat := hp
  have heN : pEnd.toNat ≤ endV.toNat := he
  have hsubU : (pEnd - p0).toUSize.toNat = pEnd.toNat - p0.toNat := by
    rw [UInt64.toNat_toUSize, UInt64.toNat_sub_of_le _ _ hp]; exact Nat.mod_eq_of_lt (by omega)
  have haddr (x : UInt64) (hx : x.toNat ≤ endV.toNat) :
      (indU32Addr wstk x).toUSize.toNat = wstk.toNat + x.toNat * 4 := by
    have hshl : (x <<< 2).toNat = x.toNat * 4 := by
      rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    unfold indU32Addr; rw [UInt64.toNat_toUSize, UInt64.toNat_add, hshl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsubU, haddr q0 (by omega), haddr p0 (by omega)]; constructor <;> omega
@[expose] public section
/-- Zero-allocation stride-1/2 watch counter loop (`watchCount`). -/
def indWatchCountHiFast (sIdx sCnt : Slot) (base maskBit maskCnt lim : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size)
    (hfit : base.toNat + lim.toNat * 4 ≤ mem.size) (hi : ByteArray) (hhi : hi.size < USize.size)
    (hsIdx : Frame.SlotOk hi sIdx) (hsCnt : Frame.SlotOk hi sCnt) (i cnt : UInt64) : ByteArray :=
  if hlt : i < lim then
    let w := ld4 mem (indU32Addr base i).toUSize (indWatchAddr4_ok hfit hsz hlt) hsz
    let i' := if (w &&& maskBit) != 0 then i + 1 else i + 2; let cnt' := (cnt + 1) &&& maskCnt
    indWatchCountHiFast sIdx sCnt base maskBit maskCnt lim mem hsz hfit hi hhi hsIdx hsCnt i' cnt'
  else
    let hi1 := Frame.set hi sIdx i hsIdx hhi; have hsz1 := Frame.set_size hi sIdx i hsIdx hhi
    Frame.set hi1 sCnt cnt (by unfold Frame.SlotOk; rw [hsz1]; exact hsCnt) (hsz1 ▸ hhi)
termination_by lim.toNat - i.toNat
decreasing_by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le; have hltN : i.toNat < lim.toNat := hlt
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
    if hsIdx : d.sIdx.toNat * 8 + 7 < sz then if hsLim : d.sLim.toNat * 8 + 7 < sz then
    if hsBase : d.sBase.toNat * 8 + 7 < sz then if hsCnt : d.sCnt.toNat * 8 + 7 < sz then
      let i0 := Frame.get hi d.sIdx hsIdx hhi; let lim := Frame.get hi d.sLim hsLim hhi
      let base := Frame.get hi d.sBase hsBase hhi; let cnt0 := Frame.get hi d.sCnt hsCnt hhi
      let szU := mem.size.toUInt64
      if hrg : i0 < lim && base ≤ szU && lim ≤ ((szU - base) >>> 2) then
        have hfit : base.toNat + lim.toNat * 4 ≤ mem.size :=
          indWatchRange4_fit hsz (by simp only [Bool.and_eq_true] at hrg ⊢; exact ⟨hrg.1.2, hrg.2⟩)
        .ok d.exitOff (indWatchCountHiFast d.sIdx d.sCnt base d.maskBit d.maskCnt lim mem hsz
          hfit hi hhi hsIdx hsCnt i0 cnt0) mem
      else .fallback hi mem
    else .fallback hi mem else .fallback hi mem else .fallback hi mem else .fallback hi mem
  else .fallback hi mem
/-- Phase-1 read-only scan for `watchSkip`: skips consecutive satisfied binary & large watches. -/
def indWatchSkipScanFast (wstk vals wLo wLen endV binMask litMask sz : UInt64)
    (needDisj : Bool) (mem : @& ByteArray) (hsz : mem.size < USize.size)
    (hszEq : sz = mem.size.toUInt64) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (p : UInt64) : UInt64 :=
  if hlt : p < endV then
    let w0 := ld4 mem (indU32Addr wstk p).toUSize (indWatchAddr4_ok hfit hsz hlt) hsz
    if (w0 &&& binMask) != 0 then
      let a := vals + (w0 &&& litMask)
      if h1 : indAddr1Ok sz a && (!needDisj || wLen ≤ a - wLo) then
        let bv := ld1 mem a.toUSize (indAddr1Ok_lt hsz (hszEq ▸ (Bool.and_eq_true .. |>.mp h1).1))
        if bv - 1 < 0x7f then
          indWatchSkipScanFast wstk vals wLo wLen endV binMask litMask sz needDisj
            mem hsz hszEq hfit (p + 1)
        else p
      else 0xffffffffffffffff
    else if hlt1 : p + 1 < endV then
      let a := vals + w0
      if h1 : indAddr1Ok sz a && (!needDisj || wLen ≤ a - wLo) then
        let lv := ld1 mem a.toUSize (indAddr1Ok_lt hsz (hszEq ▸ (Bool.and_eq_true .. |>.mp h1).1))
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
    have husz : USize.size ≤ 2 ^ 64 := USize.size_le; have hltN : p.toNat < endV.toNat := hlt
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
    let v := ld4 mem srcOff (by omega) hsz; let mem' := st4 mem dstOff v (by omega) hsz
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
  rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, h1]; exact hpos), h1]; omega
/-- Bounds helper for `kl`-anchored `watchSkip` (`q0 < p0`, `q0 + 1 < p0`, `p0 ≤ endV`). -/
public theorem indWatchKl_bounds {wstk p0 q0 endV : UInt64} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hq0 : q0 < p0) (hq1 : q0 + 1 < p0) (hpE : p0 ≤ endV) :
    q0 < endV ∧ q0 + 1 < endV ∧ q0 + 2 ≤ p0 := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hq0N : q0.toNat < p0.toNat := hq0; have hq1N : (q0 + 1).toNat < p0.toNat := hq1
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
    if hsP : d.sP.toNat * 8 + 7 < sz then if hsQ : d.sQ.toNat * 8 + 7 < sz then
    if hsEnd : d.sEnd.toNat * 8 + 7 < sz then if hsWstk : d.sWstk.toNat * 8 + 7 < sz then
    if hsVals : d.sVals.toNat * 8 + 7 < sz then if hsW0 : d.sW0.toNat * 8 + 7 < sz then
    if hsCref : d.sCref.toNat * 8 + 7 < sz then if hsBlk : d.sBlk.toNat * 8 + 7 < sz then
    if hsVptr : d.sVptr.toNat * 8 + 7 < sz then if hsBv : d.sBv.toNat * 8 + 7 < sz then
      let p0 := Frame.get hi d.sP hsP hhi; let q0 := Frame.get hi d.sQ hsQ hhi
      let endV := Frame.get hi d.sEnd hsEnd hhi; let wstk := Frame.get hi d.sWstk hsWstk hhi
      let vals := Frame.get hi d.sVals hsVals hhi; let w0In := Frame.get hi d.sW0 hsW0 hhi
      let crefIn := Frame.get hi d.sCref hsCref hhi; let szU := mem.usize.toUInt64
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
          let wLo := indU32Addr wstk q0; let wLen := (endV - q0) <<< 2
          let pF := indWatchSkipScanFast wstk vals wLo wLen endV d.binMask d.litMask szU
            true mem hsz hszEq hfit p0
          if hltF : pF < endV then
            let w0 := ld4 mem (indU32Addr wstk pF).toUSize (indWatchAddr4_ok hfit hsz hltF) hsz
            if (w0 &&& d.binMask) != 0 then
              let blk := w0 &&& d.litMask; let vptr := vals + blk
              if h1 : indAddr1Ok szU vptr then
                let bv := ld1 mem vptr.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
                let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz
                  (indWatchAddr4_ok hfit hsz hklB.1) (indWatchAddr4_ok hfit hsz hklB.2.1)
                let p1 := pF + 1; let nCopy := p1 - p0; let qF := q1 + nCopy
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
              let nPre := pF - p0; let qMid := q1 + nPre
              let mem' := if hcp : q1 < p0 && p0 < pF then
                have hf := indWatchCopy_fits (m2.2.symm ▸ hsz) (m2.2.symm ▸ hfit) hklB.2.2
                  (UInt64.le_of_lt (by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
                                       exact hcp.2)) (UInt64.le_of_lt hltF)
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
            let nCopy := endV - p0; let qF := q1 + nCopy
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
          .ok d.endOff (indSetSz sz hhi hi rfl d.sQ q1 hsQ).1 m2.1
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
  | .i32AbsScan d => match d.watchSkip? with
    | some ws => execIndWatchSkipHi ws hi mem hhi | none => execIndI32AbsScanHi d hi mem hhi
  | .i32AbsClear d => match d.ext? with
    | some e => execIndExtHi e hi mem hhi | none => execIndI32AbsClearHi d hi mem hhi
  | .u32U32Count d => match d.watchCount? with
    | some wc => execIndWatchCountHi wc hi mem hhi | none => execIndU32U32CountHi d hi mem hhi
  | .link32U8 d => execIndLink32U8Hi d hi mem hhi
end
private theorem ind_ite_ok_ne_fb {p : Prop} [Decidable p] {hi0 mem0 hi1 mem1 hi' mem' : ByteArray}
    {ex : Nat} {e : KernelLinOut Nat}
    (h : (if p then KernelLinOut.ok ex hi1 mem1 else e) = .fallback hi' mem')
    (he : ¬ p → e = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0) : hi' = hi0 ∧ mem' = mem0 := by
  by_cases hp : p; · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h; exact he hp h
private theorem ind_dite_fb {p : Prop} [Decidable p] {hi0 mem0 hi' mem' : ByteArray}
    {t : p → KernelLinOut Nat} {e : ¬ p → KernelLinOut Nat} (h : dite p t e = .fallback hi' mem')
    (ht : ∀ hp, t hp = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0)
    (he : ∀ hp, e hp = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0) : hi' = hi0 ∧ mem' = mem0 := by
  by_cases hp : p; · rw [dite_eq_left hp] at h; exact ht hp h
  · rw [dite_eq_right hp] at h; exact he hp h
private theorem ind_ite_fb {p : Prop} [Decidable p] {hi0 mem0 hi' mem' : ByteArray}
    {t e : KernelLinOut Nat} (h : (if p then t else e) = .fallback hi' mem')
    (ht : t = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0)
    (he : e = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0) : hi' = hi0 ∧ mem' = mem0 := by
  by_cases hp : p; · rw [ite_eq_left hp] at h; exact ht h
  · rw [ite_eq_right hp] at h; exact he h

public theorem execIndirectScanHi_fallback_eq {desc : IndirectScanDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (h : execIndirectScanHi desc hi mem hhi = .fallback hi' mem') : hi' = hi ∧ mem' = mem := by
  unfold execIndirectScanHi at h; cases desc with
  | u32U8 d =>
    dsimp (config := { zeta := false }) only at h; unfold execIndU32U8Hi at h
    refine execInd_fallback_ite h fun hsM h => execInd_fallback_ite h fun hsI h =>
      execInd_fallback_ite h fun hsL h => execInd_fallback_ite h fun hsA h =>
      execInd_fallback_ite h fun hsT h => execInd_fallback_ite h fun _ h => ?_
    cases ho : (match d.sOff? with
      | none => some 0
      | some sO => if hO : sO.toNat * 8 + 7 < hi.size then some (Frame.get hi sO hO hhi)
                   else none) with
    | none => dsimp only at h; rw [ho] at h; cases h; exact ⟨rfl, rfl⟩
    | some off =>
      dsimp only at h; rw [ho] at h; dsimp (config := { zeta := false }) only at h
      cases hc : indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind (Frame.get hi d.sArr hsA hhi)
          (Frame.get hi d.sTbl hsT hhi) off (Frame.get hi d.sLim hsL hhi) d.imm mem hsM
          (Frame.get hi d.sIdx hsI hhi) with
      | none => rw [hc] at h; cases h; exact ⟨rfl, rfl⟩
      | some p =>
        rcases p with ⟨_, _, _, _⟩; rw [hc] at h; dsimp (config := { zeta := false }) only at h
        cases hv : d.sVal? with
        | none => rw [hv] at h; cases h
        | some _ => rw [hv] at h; exact execInd_fallback_ite h fun _ h => by cases h
  | i32AbsScan d =>
    dsimp only at h; cases hw : d.watchSkip? with
    | some ws =>
      rw [hw] at h; dsimp (config := { zeta := false }) only at h; unfold execIndWatchSkipHi at h
      refine execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h => ?_
      exact ind_dite_fb h (fun _ h => ind_dite_fb h
        (fun _ h => ind_ite_fb h (fun h => execInd_fallback_ite h fun _ h => by cases h)
          (fun h => execInd_fallback_ite h fun _ h => by cases h))
        (fun _ h => ind_ite_ok_ne_fb h fun _ h => by cases h; exact ⟨rfl, rfl⟩))
        (fun _ h => by cases h)
    | none =>
      rw [hw] at h; dsimp (config := { zeta := false }) only at h; unfold execIndI32AbsScanHi at h
      refine execInd_fallback_ite h fun hsM h => execInd_fallback_ite h fun hsP h =>
        execInd_fallback_ite h fun hsV h => execInd_fallback_ite h fun hsL32 h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h => ?_
      cases huo : (match d.sUnit? with
        | none => some none
        | some sU => if hU : sU.toNat * 8 + 7 < hi.size then some (some (Frame.get hi sU hU hhi))
                     else none) with
      | none => dsimp only at h; rw [huo] at h; cases h; exact ⟨rfl, rfl⟩
      | some unit? =>
        dsimp only at h; rw [huo] at h; dsimp (config := { zeta := false }) only at h
        cases hc : indI32AbsScanCore (Frame.get hi d.sVb hsV hhi) unit? mem hsM 65536
            (Frame.get hi d.sP hsP hhi) (Frame.get hi d.sLit32 hsL32 hhi) with
        | none => rw [hc] at h; cases h; exact ⟨rfl, rfl⟩
        | some p =>
          rcases p with ⟨ex, _, _, _, _, _, _⟩; rw [hc] at h
          dsimp (config := { zeta := false }) only at h; cases ex <;> cases h
  | i32AbsClear d =>
    dsimp only at h; cases he : d.ext? with
    | some e => rw [he] at h; exact execIndExtHi_fallback_eq h
    | none =>
      rw [he] at h; dsimp (config := { zeta := false }) only at h; unfold execIndI32AbsClearHi at h
      exact execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h => by cases h
  | u32U32Count d =>
    dsimp only at h; cases hw : d.watchCount? with
    | some _ =>
      rw [hw] at h; dsimp (config := { zeta := false }) only at h; unfold execIndWatchCountHi at h
      exact execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h => by cases h
    | none =>
      rw [hw] at h; dsimp (config := { zeta := false }) only at h; unfold execIndU32U32CountHi at h
      refine execInd_fallback_ite h fun hsM h => execInd_fallback_ite h fun hsI h =>
        execInd_fallback_ite h fun hsL h => execInd_fallback_ite h fun hsB1 h =>
        execInd_fallback_ite h fun hsO1 h => execInd_fallback_ite h fun hsBd h =>
        execInd_fallback_ite h fun hsB2 h => execInd_fallback_ite h fun hsO2 h =>
        execInd_fallback_ite h fun hsAc h => ?_
      dsimp only at h
      cases hc : indU32U32CountCore (Frame.get hi d.sBase1 hsB1 hhi) (Frame.get hi d.sOff1 hsO1 hhi)
          (Frame.get hi d.sBound hsBd hhi) (Frame.get hi d.sBase2 hsB2 hhi)
          (Frame.get hi d.sOff2 hsO2 hhi) d.imm d.maskAcc (Frame.get hi d.sLim hsL hhi) mem hsM
          (Frame.get hi d.sIdx hsI hhi) (Frame.get hi d.sAcc hsAc hhi) with
      | none => rw [hc] at h; cases h; exact ⟨rfl, rfl⟩
      | some p => rcases p with ⟨_, _, _⟩; rw [hc] at h; cases h
  | link32U8 d =>
    dsimp (config := { zeta := false }) only at h; unfold execIndLink32U8Hi at h
    refine execInd_fallback_ite h fun hsM h => execInd_fallback_ite h fun hsW h =>
      execInd_fallback_ite h fun hsPr h => execInd_fallback_ite h fun hsVi h =>
      execInd_fallback_ite h fun hsLk h => execInd_fallback_ite h fun hsTb h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h => ?_
    cases hso : (match d.sSkip? with
      | none => some none
      | some sSk => if hSk : sSk.toNat * 8 + 7 < hi.size then some (some (Frame.get hi sSk hSk hhi))
                    else none) with
    | none => dsimp only at h; rw [hso] at h; cases h; exact ⟨rfl, rfl⟩
    | some skip? =>
      dsimp only at h; rw [hso] at h; dsimp (config := { zeta := false }) only at h
      cases hc : indLink32U8Core d.isTopTested (Frame.get hi d.sLink hsLk hhi)
          (Frame.get hi d.sTbl hsTb hhi) d.mask d.imm d.sent skip? mem hsM 65536
          (Frame.get hi d.sW hsW hhi) (Frame.get hi d.sPrev hsPr hhi)
          (Frame.get hi d.sVis hsVi hhi) with
      | none => rw [hc] at h; cases h; exact ⟨rfl, rfl⟩
      | some p =>
        rcases p with ⟨_, _, _, _, _, _, _, _, _, _, _⟩; rw [hc] at h
        exact ind_ite_ok_ne_fb h fun _ h => execInd_fallback_ite h fun _ h => by cases h
/-! ## 3. Decidable Structural Pattern Recognizers -/
public section
private theorem ind_ite_some {c : Bool} {α} {x y : α} (h : (if c then some x else none) = some y) :
    c = true ∧ x = y := by cases c with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩
private theorem ind_ite_none {c : Bool} {α} {e : Option α} {y : α}
    (h : (if c then none else e) = some y) : c = false ∧ e = some y := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩
private theorem indB1 {α β} {x : Option α} {f : α → Option β} {y : β} {R : Prop}
    (h : (x >>= f) = some y) (k : ∀ a, x = some a → f a = some y → R) : R := by
  cases x with | none => cases h | some a => exact k a rfl h
private theorem indB2 {α₁ α₂ β} {x : Option (α₁ × α₂)} {f : α₁ × α₂ → Option β} {y : β} {R : Prop}
    (h : (x >>= f) = some y) (k : ∀ a₁ a₂, x = some (a₁, a₂) → f (a₁, a₂) = some y → R) : R := by
  cases x with | none => cases h | some p => rcases p with ⟨a₁, a₂⟩; exact k a₁ a₂ rfl h
private theorem indB3 {α₁ α₂ α₃ β} {x : Option (α₁ × α₂ × α₃)} {f : α₁ × α₂ × α₃ → Option β}
    {y : β} {R : Prop} (h : (x >>= f) = some y)
    (k : ∀ a₁ a₂ a₃, x = some (a₁, a₂, a₃) → f (a₁, a₂, a₃) = some y → R) : R := by
  cases x with | none => cases h | some p => rcases p with ⟨a₁, a₂, a₃⟩; exact k a₁ a₂ a₃ rfl h
private theorem indB4 {α₁ α₂ α₃ α₄ β} {x : Option (α₁ × α₂ × α₃ × α₄)}
    {f : α₁ × α₂ × α₃ × α₄ → Option β} {y : β} {R : Prop} (h : (x >>= f) = some y)
    (k : ∀ a₁ a₂ a₃ a₄, x = some (a₁, a₂, a₃, a₄) → f (a₁, a₂, a₃, a₄) = some y → R) : R := by
  cases x with
  | none => cases h | some p => rcases p with ⟨a₁, a₂, a₃, a₄⟩; exact k a₁ a₂ a₃ a₄ rfl h
private theorem ind_dite_elim {Q : Prop} [Decidable Q] {α} {t : Q → Option α}
    {y : α} {R : Prop} (h : dite Q t (fun _ => none) = some y)
    (k : ∀ hq : Q, t hq = some y → R) : R := by
  by_cases hq : Q; (· rw [dite_eq_left hq] at h; exact k hq h); rw [dite_eq_right hq] at h; cases h
private theorem iband_l {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true ..).mp h |>.1
private theorem iband_r {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true ..).mp h |>.2
private theorem ibeq_r {α} [BEq α] [LawfulBEq α] {x : Bool} {a b : α} (h : (x && (a == b)) = true) :
    a = b := beq_iff_eq.mp (iband_r h)
private theorem ibeq_0 {α} [BEq α] [LawfulBEq α] {a b : α} (h : (a == b) = true) : a = b :=
  beq_iff_eq.mp h
private theorem idec_r {p : Prop} [Decidable p] {x : Bool} (h : (x && decide p) = true) : p :=
  of_decide_eq_true (iband_r h)
private theorem idec_0 {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private abbrev OIns := Option Instr
private inductive IndOp where
  | ld4x (d b i : Slot) (disp m : UInt64) | ld1x (d b i : Slot) (disp m : UInt64)
  | ld4 (d a : Slot) (m : UInt64) | ld1 (d a : Slot) (m : UInt64) | st1 (v a : Slot)
  | st4x (v b i : Slot) (disp : UInt64) | andI (d a : Slot) (m : UInt64)
  | addI (d a : Slot) (imm m : UInt64) | addM (d a b : Slot) (m : UInt64)
  | subM (d a b : Slot) (m : UInt64) | negM (d a : Slot) (m : UInt64) | xor (d a b : Slot)
  | shlI (d a : Slot) (sh : UInt8) (m : UInt64) | sext (d a : Slot) (sh : UInt8) (m : UInt64)
  | ashrI (d a : Slot) (sh lsh : UInt8) (m : UInt64) | mov (d a : Slot)
  | movI (d : Slot) (k : UInt64) | select (d c a b : Slot)
  | cmpI (o : UInt8) (d a : Slot) (imm : UInt64) (sh : UInt8)
  | jult (a b : Slot) (t : UInt32) | incjlt (i lim : Slot) (t : UInt32) | jmp (t : UInt32)
  | jtst (a : Slot) (m : UInt64) (t : UInt32) | jvge (b i : Slot) (t : UInt32)
  | jvgt (b i : Slot) (t : UInt32) | jsgt8 (a : Slot) (t : UInt32) | jnz (c : Slot) (t : UInt32)
  | jeq (a b : Slot) (t : UInt32) | jne (a b : Slot) (t : UInt32)
  | jeqI (a : Slot) (imm : UInt64) (t : UInt32) | jneI (a : Slot) (imm : UInt64) (t : UInt32)
@[inline] private def classifyIndOp? : OIns → Option IndOp
  | some (.ld4x d b i d' m) => some (.ld4x d b i d' m)
  | some (.ld1x d b i d' m) => some (.ld1x d b i d' m)
  | some (.ld4 d a m) => some (.ld4 d a m) | some (.ld1 d a m) => some (.ld1 d a m)
  | some (.st1 v a) => some (.st1 v a) | some (.st4x v b i d') => some (.st4x v b i d')
  | some (.andI d a m) => some (.andI d a m) | some (.addI d a k m) => some (.addI d a k m)
  | some (.addM d a b m) => some (.addM d a b m) | some (.subM d a b m) => some (.subM d a b m)
  | some (.negM d a m) => some (.negM d a m) | some (.xor d a b) => some (.xor d a b)
  | some (.shlI d a sh m) => some (.shlI d a sh m) | some (.sext d a sh m) => some (.sext d a sh m)
  | some (.ashrI d a s l m) => some (.ashrI d a s l m) | some (.mov d a) => some (.mov d a)
  | some (.movI d imm) => some (.movI d imm) | some (.select d c a b) => some (.select d c a b)
  | some (.cmpI o d a k s) => some (.cmpI o d a k s) | some (.jult a b t) => some (.jult a b t)
  | some (.incjlt i l t) => some (.incjlt i l t) | some (.jtst a m t) => some (.jtst a m t)
  | some (.jvge b i t) => some (.jvge b i t) | some (.jvgt b i t) => some (.jvgt b i t)
  | some (.jsgt8 a t) => some (.jsgt8 a t) | some (.jnz c t) => some (.jnz c t)
  | some (.jmp t) => some (.jmp t) | some (.jeq a b t) => some (.jeq a b t)
  | some (.jne a b t) => some (.jne a b t) | some (.jeqI a k t) => some (.jeqI a k t)
  | some (.jneI a k t) => some (.jneI a k t) | _ => none
private def IndOp.toInstr : IndOp → Instr
  | .ld4x d b i d' m => .ld4x d b i d' m | .ld1x d b i d' m => .ld1x d b i d' m
  | .ld4 d a m => .ld4 d a m | .ld1 d a m => .ld1 d a m
  | .st1 v a => .st1 v a | .st4x v b i d' => .st4x v b i d'
  | .andI d a m => .andI d a m | .addI d a k m => .addI d a k m
  | .addM d a b m => .addM d a b m | .subM d a b m => .subM d a b m
  | .negM d a m => .negM d a m | .xor d a b => .xor d a b
  | .shlI d a sh m => .shlI d a sh m | .sext d a sh m => .sext d a sh m
  | .ashrI d a s l m => .ashrI d a s l m | .mov d a => .mov d a
  | .movI d imm => .movI d imm | .select d c a b => .select d c a b
  | .cmpI o d a k s => .cmpI o d a k s | .jult a b t => .jult a b t
  | .incjlt i l t => .incjlt i l t | .jtst a m t => .jtst a m t
  | .jvge b i t => .jvge b i t | .jvgt b i t => .jvgt b i t
  | .jsgt8 a t => .jsgt8 a t | .jnz c t => .jnz c t | .jmp t => .jmp t
  | .jeq a b t => .jeq a b t | .jne a b t => .jne a b t
  | .jeqI a k t => .jeqI a k t | .jneI a k t => .jneI a k t
private theorem classifyIndOp?_eq {o : OIns} {op : IndOp}
    (h : classifyIndOp? o = some op) : o = some op.toInstr := by
  rcases o with _ | ins; (· cases h); cases ins <;> cases h <;> rfl
@[always_inline] private def indO {β : Type} (o : OIns) (f : IndOp → Option β) : Option β :=
  match classifyIndOp? o with | some op => f op | none => none
private theorem indO_eq {β : Type} {f : IndOp → Option β} {o : OIns} {v : β} {i : Instr}
    (h : indO o f = some v) (hf : ∀ op, f op = some v → op.toInstr = i) : o = some i := by
  unfold indO at h; rcases ho : classifyIndOp? o with _ | op <;> rw [ho] at h; (· cases h)
  exact hf op h ▸ classifyIndOp?_eq ho
private def indM_ld4x (disp : UInt64) (o : OIns) := indO o fun
  | .ld4x d b i d' m => if d' == disp && m == 0xffffffff then some (d, b, i) else none | _ => none
private def indM_ld1x0 (o : OIns) := indO o fun
  | .ld1x d b i d' m => if d' == 0 && m == 255 then some (d, b, i) else none | _ => none
private def indM_ld4 (o : OIns) := indO o fun
  | .ld4 d a m => if m == 0xffffffff then some (d, a) else none | _ => none
private def indM_ld1 (o : OIns) := indO o fun
  | .ld1 d a m => if m == 255 then some (d, a) else none | _ => none
private def indM_st1 (o : OIns) := indO o fun | .st1 v a => some (v, a) | _ => none
private def indM_st4x (disp : UInt64) (o : OIns) := indO o fun
  | .st4x v b i d' => if d' == disp then some (v, b, i) else none | _ => none
private def indM_andI (o : OIns) := indO o fun | .andI d a m => some (d, a, m) | _ => none
private def indM_addIM (imm mask : UInt64) (o : OIns) := indO o fun
  | .addI d a k m => if k == imm && m == mask then some (d, a) else none | _ => none
private abbrev indM_addI64 (imm : UInt64) := indM_addIM imm 0xffffffffffffffff
private abbrev indM_addI32 (imm : UInt64) := indM_addIM imm 0xffffffff
private def indM_addI1 (o : OIns) := indO o fun
  | .addI d a k m => if k == 1 then some (d, a, m) else none | _ => none
private def indM_addM (o : OIns) := indO o fun
  | .addM d a b m => if m == 0xffffffffffffffff then some (d, a, b) else none | _ => none
private def indM_subM (o : OIns) := indO o fun
  | .subM d a b m => if m == 0xffffffffffffffff then some (d, a, b) else none | _ => none
private def indM_negM (o : OIns) := indO o fun
  | .negM d a m => if m == 0xffffffffffffffff then some (d, a) else none | _ => none
private def indM_xor (o : OIns) := indO o fun | .xor d a b => some (d, a, b) | _ => none
private def indM_shlI (sh : UInt8) (mask : UInt64) (o : OIns) := indO o fun
  | .shlI d a sh' m => if sh' == sh && m == mask then some (d, a) else none | _ => none
private def indM_sext (sh : UInt8) (o : OIns) := indO o fun
  | .sext d a sh' m => if sh' == sh && m == 0xffffffffffffffff then some (d, a) else none
  | _ => none
private def indM_ashrI63 (o : OIns) := indO o fun
  | .ashrI d a s l m => if s == 63 && l == 0 && m == 0xffffffffffffffff then some (d, a) else none
  | _ => none
private def indM_mov (o : OIns) := indO o fun | .mov d a => some (d, a) | _ => none
private def indM_movI0 (o : OIns) := indO o fun
  | .movI d k => if k == 0 then some d else none | _ => none
private def indM_select (o : OIns) := indO o fun | .select d c a b => some (d, c, a, b) | _ => none
private def indM_cmpI (op : UInt8) (o : OIns) := indO o fun
  | .cmpI o' d a k s => if o' == op then some (d, a, k, s) else none | _ => none
private def indM_jult (o : OIns) := indO o fun | .jult a b t => some (a, b, t) | _ => none
private def indM_incjlt (o : OIns) := indO o fun | .incjlt i l t => some (i, l, t) | _ => none
private def indM_jtst (o : OIns) := indO o fun | .jtst a m t => some (a, m, t) | _ => none
private def indM_jvgt (o : OIns) := indO o fun | .jvgt b i t => some (b, i, t) | _ => none
private def indM_jsgt8 (o : OIns) := indO o fun | .jsgt8 a t => some (a, t) | _ => none
private def indM_jnz (o : OIns) := indO o fun | .jnz c t => some (c, t) | _ => none
private def indM_jmp (o : OIns) := indO o fun | .jmp t => some t | _ => none
private def indM_jeq (o : OIns) := indO o fun | .jeq a b t => some (a, b, t) | _ => none
private def indM_jne (o : OIns) := indO o fun | .jne a b t => some (a, b, t) | _ => none
private def indM_jeqI (o : OIns) := indO o fun | .jeqI a k t => some (a, k, t) | _ => none
private def indM_jneI (o : OIns) := indO o fun | .jneI a k t => some (a, k, t) | _ => none
private def indM_u8Br1 (o : OIns) : Option (UInt8 × Slot × UInt64 × UInt32) := indO o fun
  | .jneI v k fp => some (0, v, k, fp) | .jeqI v k fp => some (1, v, k, fp) | _ => none
private def indM_u8Br2 (o : OIns) : Option (UInt8 × Slot × Slot × UInt32) := indO o fun
  | .jvge t c fp => some (2, t, c, fp) | .jvgt t c fp => some (3, t, c, fp) | _ => none
private theorem indM_ld4x_eq {o disp d b i} (h : indM_ld4x disp o = some (d, b, i)) :
    o = some (.ld4x d b i disp 0xffffffff) := indO_eq h fun op h => by
  (cases op <;> try cases h); obtain ⟨hc, ⟨⟩⟩ := ind_ite_some h
  rw [ibeq_0 (iband_l hc), ibeq_r hc]; rfl
private theorem indM_ld1x0_eq {o d b i} (h : indM_ld1x0 o = some (d, b, i)) :
    o = some (.ld1x d b i 0 255) := indO_eq h fun op h => by
  (cases op <;> try cases h); obtain ⟨hc, ⟨⟩⟩ := ind_ite_some h
  rw [ibeq_0 (iband_l hc), ibeq_r hc]; rfl
private theorem indM_ld4_eq {o d a} (h : indM_ld4 o = some (d, a)) :
    o = some (.ld4 d a 0xffffffff) := indO_eq h fun op h => by
  (cases op <;> try cases h); obtain ⟨hc, ⟨⟩⟩ := ind_ite_some h; rw [ibeq_0 hc]; rfl
private theorem indM_ld1_eq {o d a} (h : indM_ld1 o = some (d, a)) :
    o = some (.ld1 d a 255) := indO_eq h fun op h => by
  (cases op <;> try cases h); obtain ⟨hc, ⟨⟩⟩ := ind_ite_some h; rw [ibeq_0 hc]; rfl
private theorem indM_st1_eq {o v a} (h : indM_st1 o = some (v, a)) : o = some (.st1 v a) :=
  indO_eq h fun op h => by cases op <;> cases h; rfl
private theorem indM_st4x_eq {o disp v b i} (h : indM_st4x disp o = some (v, b, i)) :
    o = some (.st4x v b i disp) := indO_eq h fun op h => by
  (cases op <;> try cases h); obtain ⟨hc, ⟨⟩⟩ := ind_ite_some h; rw [ibeq_0 hc]; rfl
private theorem indM_andI_eq {o d a m} (h : indM_andI o = some (d, a, m)) :
    o = some (.andI d a m) := indO_eq h fun op h => by cases op <;> cases h; rfl
private theorem indM_addIM_eq {o imm mask d a} (h : indM_addIM imm mask o = some (d, a)) :
    o = some (.addI d a imm mask) := indO_eq h fun op h => by
  (cases op <;> try cases h); obtain ⟨hc, ⟨⟩⟩ := ind_ite_some h
  rw [ibeq_0 (iband_l hc), ibeq_r hc]; rfl
private theorem indM_addI64_eq {o imm d a} (h : indM_addI64 imm o = some (d, a)) :
    o = some (.addI d a imm 0xffffffffffffffff) := indM_addIM_eq h
private theorem indM_addI32_eq {o imm d a} (h : indM_addI32 imm o = some (d, a)) :
    o = some (.addI d a imm 0xffffffff) := indM_addIM_eq h
private theorem indM_addI1_eq {o d a m} (h : indM_addI1 o = some (d, a, m)) :
    o = some (.addI d a 1 m) := indO_eq h fun op h => by
  (cases op <;> try cases h); obtain ⟨hc, ⟨⟩⟩ := ind_ite_some h; rw [ibeq_0 hc]; rfl
private theorem indM_addM_eq {o d a b} (h : indM_addM o = some (d, a, b)) :
    o = some (.addM d a b 0xffffffffffffffff) := indO_eq h fun op h => by
  (cases op <;> try cases h); obtain ⟨hc, ⟨⟩⟩ := ind_ite_some h; rw [ibeq_0 hc]; rfl
private theorem indM_subM_eq {o d a b} (h : indM_subM o = some (d, a, b)) :
    o = some (.subM d a b 0xffffffffffffffff) := indO_eq h fun op h => by
  (cases op <;> try cases h); obtain ⟨hc, ⟨⟩⟩ := ind_ite_some h; rw [ibeq_0 hc]; rfl
private theorem indM_negM_eq {o d a} (h : indM_negM o = some (d, a)) :
    o = some (.negM d a 0xffffffffffffffff) := indO_eq h fun op h => by
  (cases op <;> try cases h); obtain ⟨hc, ⟨⟩⟩ := ind_ite_some h; rw [ibeq_0 hc]; rfl
private theorem indM_xor_eq {o d a b} (h : indM_xor o = some (d, a, b)) : o = some (.xor d a b) :=
  indO_eq h fun op h => by cases op <;> cases h; rfl
private theorem indM_shlI_eq {o sh mask d a} (h : indM_shlI sh mask o = some (d, a)) :
    o = some (.shlI d a sh mask) := indO_eq h fun op h => by
  (cases op <;> try cases h); obtain ⟨hc, ⟨⟩⟩ := ind_ite_some h
  rw [ibeq_0 (iband_l hc), ibeq_r hc]; rfl
private theorem indM_sext_eq {o sh d a} (h : indM_sext sh o = some (d, a)) :
    o = some (.sext d a sh 0xffffffffffffffff) := indO_eq h fun op h => by
  (cases op <;> try cases h); obtain ⟨hc, ⟨⟩⟩ := ind_ite_some h
  rw [ibeq_0 (iband_l hc), ibeq_r hc]; rfl
private theorem indM_ashrI63_eq {o d a} (h : indM_ashrI63 o = some (d, a)) :
    o = some (.ashrI d a 63 0 0xffffffffffffffff) := indO_eq h fun op h => by
  (cases op <;> try cases h); obtain ⟨hc, ⟨⟩⟩ := ind_ite_some h
  rw [ibeq_0 (iband_l (iband_l hc)), ibeq_r (iband_l hc), ibeq_r hc]; rfl
private theorem indM_mov_eq {o d a} (h : indM_mov o = some (d, a)) : o = some (.mov d a) :=
  indO_eq h fun op h => by cases op <;> cases h; rfl
private theorem indM_movI0_eq {o d} (h : indM_movI0 o = some d) : o = some (.movI d 0) :=
  indO_eq h fun op h => by
    (cases op <;> try cases h); obtain ⟨hc, rfl⟩ := ind_ite_some h; rw [ibeq_0 hc]; rfl
private theorem indM_select_eq {o d c a b} (h : indM_select o = some (d, c, a, b)) :
    o = some (.select d c a b) := indO_eq h fun op h => by cases op <;> cases h; rfl
private theorem indM_cmpI_eq {o op d a imm sh} (h : indM_cmpI op o = some (d, a, imm, sh)) :
    o = some (.cmpI op d a imm sh) := indO_eq h fun op' h => by
  (cases op' <;> try cases h); obtain ⟨hc, ⟨⟩⟩ := ind_ite_some h; rw [ibeq_0 hc]; rfl
private theorem indM_jult_eq {o a b t} (h : indM_jult o = some (a, b, t)) :
    o = some (.jult a b t) := indO_eq h fun op h => by cases op <;> cases h; rfl
private theorem indM_incjlt_eq {o i l t} (h : indM_incjlt o = some (i, l, t)) :
    o = some (.incjlt i l t) := indO_eq h fun op h => by cases op <;> cases h; rfl
private theorem indM_jtst_eq {o a m t} (h : indM_jtst o = some (a, m, t)) :
    o = some (.jtst a m t) := indO_eq h fun op h => by cases op <;> cases h; rfl
private theorem indM_jvgt_eq {o b i t} (h : indM_jvgt o = some (b, i, t)) :
    o = some (.jvgt b i t) := indO_eq h fun op h => by cases op <;> cases h; rfl
private theorem indM_jsgt8_eq {o a t} (h : indM_jsgt8 o = some (a, t)) : o = some (.jsgt8 a t) :=
  indO_eq h fun op h => by cases op <;> cases h; rfl
private theorem indM_jnz_eq {o c t} (h : indM_jnz o = some (c, t)) : o = some (.jnz c t) :=
  indO_eq h fun op h => by cases op <;> cases h; rfl
private theorem indM_jmp_eq {o t} (h : indM_jmp o = some t) : o = some (.jmp t) :=
  indO_eq h fun op h => by cases op <;> cases h; rfl
private theorem indM_jeq_eq {o a b t} (h : indM_jeq o = some (a, b, t)) : o = some (.jeq a b t) :=
  indO_eq h fun op h => by cases op <;> cases h; rfl
private theorem indM_jne_eq {o a b t} (h : indM_jne o = some (a, b, t)) : o = some (.jne a b t) :=
  indO_eq h fun op h => by cases op <;> cases h; rfl
private theorem indM_jeqI_eq {o a k t} (h : indM_jeqI o = some (a, k, t)) :
    o = some (.jeqI a k t) := indO_eq h fun op h => by cases op <;> cases h; rfl
private theorem indM_jneI_eq {o a k t} (h : indM_jneI o = some (a, k, t)) :
    o = some (.jneI a k t) := indO_eq h fun op h => by cases op <;> cases h; rfl
private theorem indM_u8Br1_eq {o : Option Instr} {k : UInt8} {v : Slot} {imm : UInt64}
    {fp : UInt32} (h : indM_u8Br1 o = some (k, v, imm, fp)) :
    (k = 0 ∧ o = some (.jneI v imm fp)) ∨ (k = 1 ∧ o = some (.jeqI v imm fp)) := by
  unfold indM_u8Br1 indO at h
  rcases ho : classifyIndOp? o with _ | op <;> rw [ho] at h; (· cases h); cases op <;> cases h
  all_goals first | exact Or.inl ⟨rfl, classifyIndOp?_eq ho⟩
                  | exact Or.inr ⟨rfl, classifyIndOp?_eq ho⟩
private theorem indM_u8Br2_eq {o : Option Instr} {k : UInt8} {sTbl c : Slot} {fp : UInt32}
    (h : indM_u8Br2 o = some (k, sTbl, c, fp)) :
    (k = 2 ∧ o = some (.jvge sTbl c fp)) ∨ (k = 3 ∧ o = some (.jvgt sTbl c fp)) := by
  unfold indM_u8Br2 indO at h
  rcases ho : classifyIndOp? o with _ | op <;> rw [ho] at h; (· cases h); cases op <;> cases h
  all_goals first | exact Or.inl ⟨rfl, classifyIndOp?_eq ho⟩
                  | exact Or.inr ⟨rfl, classifyIndOp?_eq ho⟩
public abbrev indU32U8A3Cond (ns e st sliceSz foundOff : Nat) (backPc : UInt32)
    (fLive eLive : Array Bool) (sIdx sLim sArr sTbl sCand : Slot) : Bool :=
  (foundOff < sliceSz && backPc.toNat == e + st && fLive.size == ns && eLive.size == ns) &&
  [sIdx, sLim, sArr, sTbl, sCand].all (·.toNat < ns) &&
  indSlotsAllDistinct [sIdx, sLim, sArr, sTbl, sCand]
def checkIndU32U8FormA3At (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32U8Desc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 3 ≥ slice.size then none
  else
    indM_ld4x 0 slice[st]? >>= fun (sCand, sArr, sIdx) =>
    indM_u8Br2 slice[st + 1]? >>= fun (cmpKind, sTbl, c1, foundPc) =>
    indM_incjlt slice[st + 2]? >>= fun (sIdx2, sLim, backPc) =>
    if c1 == sCand && sIdx2 == sIdx && e ≤ foundPc.toNat then
      let foundOff := foundPc.toNat - e; let exitOff := st + 3
      if indU32U8A3Cond ns e st slice.size foundOff backPc
          (liveIn.getD foundOff #[]) (liveIn.getD exitOff #[]) sIdx sLim sArr sTbl sCand then
        some { sIdx, sLim, sArr, sTbl, sCand, sOff? := none, sVal? := none,
               cmpKind, imm := 0, idx32 := false, headerOff := st, foundOff, exitOff }
      else none else none
public theorem checkIndU32U8FormA3At_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32U8Desc} {R : Prop}
    (h : checkIndU32U8FormA3At fn slice liveIn st = some d)
    (k : ∀ (sIdx sLim sArr sTbl sCand : Slot) (cmpKind : UInt8) (foundPc backPc : UInt32),
      st + 3 < slice.size → fn.entry.toNat ≤ foundPc.toNat →
      slice[st]? = some (.ld4x sCand sArr sIdx 0 0xffffffff) →
      ((cmpKind = 2 ∧ slice[st + 1]? = some (.jvge sTbl sCand foundPc)) ∨
       (cmpKind = 3 ∧ slice[st + 1]? = some (.jvgt sTbl sCand foundPc))) →
      slice[st + 2]? = some (.incjlt sIdx sLim backPc) →
      indU32U8A3Cond fn.numSlots.toNat fn.entry.toNat st slice.size (foundPc.toNat - fn.entry.toNat)
        backPc (liveIn.getD (foundPc.toNat - fn.entry.toNat) #[]) (liveIn.getD (st + 3) #[])
        sIdx sLim sArr sTbl sCand = true →
      d = { sIdx, sLim, sArr, sTbl, sCand, sOff? := none, sVal? := none, cmpKind, imm := 0,
            idx32 := false, headerOff := st, foundOff := foundPc.toNat - fn.entry.toNat,
            exitOff := st + 3 } → R) : R := by
  unfold checkIndU32U8FormA3At at h; obtain ⟨hpre, h⟩ := ind_ite_none h
  have hst3 : st + 3 < slice.size := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] at hpre; exact hpre.2
  refine indB3 h fun sCand sArr sIdx hs0 h => indB4 h fun cmpKind sTbl c1 foundPc hs1 h =>
    indB3 h fun sIdx2 sLim backPc hs2 h => ind_dite_elim h fun hrg h => ?_
  obtain ⟨hcond, hdEq⟩ := ind_ite_some h
  have hbr := indM_u8Br2_eq hs1; rw [ibeq_0 (iband_l (iband_l hrg))] at hbr
  have hi2 := indM_incjlt_eq hs2; rw [ibeq_r (iband_l hrg)] at hi2
  exact k sIdx sLim sArr sTbl sCand cmpKind foundPc backPc hst3 (idec_r hrg)
    (indM_ld4x_eq hs0) hbr hi2 hcond hdEq.symm
public abbrev indU32U8A1Cond (ns e st sliceSz foundOff : Nat) (backPc : UInt32)
    (fLive eLive : Array Bool) (sIdx sLim sArr sTbl sCand sVal : Slot) : Bool :=
  (foundOff < sliceSz && backPc.toNat == e + st && fLive.size == ns && eLive.size == ns) &&
  [sIdx, sLim, sArr, sTbl, sCand, sVal].all (·.toNat < ns) &&
  (sIdx != sLim && sIdx != sArr && sIdx != sTbl && sIdx != sCand && sIdx != sVal &&
   sLim != sArr && sLim != sTbl && sLim != sCand && sLim != sVal &&
   sArr != sTbl && sArr != sCand && sArr != sVal &&
   sTbl != sCand && sTbl != sVal && sCand != sVal)
public abbrev indU32U8A2Cond (ns e st sliceSz foundOff : Nat) (backPc : UInt32)
    (fLive eLive : Array Bool) (sIdx sLim sArr sTbl sCand sOff tTmp : Slot) : Bool :=
  (foundOff < sliceSz && backPc.toNat == e + st && fLive.size == ns && eLive.size == ns) &&
  ([sIdx, sLim, sArr, sTbl, sCand, sOff].all (·.toNat < ns) && tTmp.toNat < ns) &&
  (sIdx != sLim && sIdx != sArr && sIdx != sTbl && sIdx != sCand && sIdx != sOff &&
   sLim != sArr && sLim != sTbl && sLim != sCand && sLim != sOff &&
   sArr != sTbl && sArr != sCand && sArr != sOff &&
   sTbl != sCand && sTbl != sOff && sCand != sOff &&
   tTmp != sIdx && tTmp != sLim && tTmp != sArr && tTmp != sTbl && tTmp != sOff) &&
  (tTmp == sCand || (!(fLive.getD tTmp.toNat false) && !(eLive.getD tTmp.toNat false)))
private def checkIndU32U8FormA1 (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (st : Nat) : Option IndU32U8Desc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if st + 5 < slice.size then
    indM_ld4x 0 slice[st]? >>= fun (sCand, sArr, sIdx) =>
    indM_ld1x0 slice[st + 1]? >>= fun (sVal, sTbl, sCand1) =>
    indM_u8Br1 slice[st + 2]? >>= fun (cmpKind, v2, imm, foundPc) =>
    indM_addI1 slice[st + 3]? >>= fun (sIdx3d, sIdx3s, maskIdx) =>
    indM_jult slice[st + 4]? >>= fun (sIdx4, sLim, backPc) =>
    (if maskIdx == 0xffffffff then some true
     else if maskIdx == 0xffffffffffffffff then some false else none) >>= fun idx32 =>
    if e ≤ foundPc.toNat then
      let foundOff := foundPc.toNat - e; let exitOff := st + 5
      let fLive := liveIn.getD foundOff #[]; let eLive := liveIn.getD exitOff #[]
      let sVal? := if fLive.getD sVal.toNat false || eLive.getD sVal.toNat false then some sVal
                   else none
      let regsOk :=
        sCand1 == sCand && v2 == sVal && sIdx3d == sIdx && sIdx3s == sIdx && sIdx4 == sIdx
      if regsOk && indU32U8A1Cond ns e st slice.size foundOff backPc fLive eLive
          sIdx sLim sArr sTbl sCand sVal then
        some { sIdx, sLim, sArr, sTbl, sCand, sOff? := none, sVal?, cmpKind, imm, idx32,
               headerOff := st, foundOff, exitOff }
      else none else none else none
private def checkIndU32U8FormA2 (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32U8Desc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if st + 4 < slice.size then
    indM_addM slice[st]? >>= fun (tTmp, a0, b0) =>
    indM_ld4x 0 slice[st + 1]? >>= fun (sCand, sArr, tTmp1) =>
    indM_u8Br2 slice[st + 2]? >>= fun (cmpKind, sTbl, c2, foundPc) =>
    indM_incjlt slice[st + 3]? >>= fun (sIdx, sLim, backPc) =>
    indCommArg? a0 b0 sIdx >>= fun sOff =>
    if e ≤ foundPc.toNat then
      let foundOff := foundPc.toNat - e; let exitOff := st + 4
      let fLive := liveIn.getD foundOff #[]; let eLive := liveIn.getD exitOff #[]
      if (tTmp1 == tTmp && c2 == sCand) && indU32U8A2Cond ns e st slice.size foundOff backPc
          fLive eLive sIdx sLim sArr sTbl sCand sOff tTmp then
        some { sIdx, sLim, sArr, sTbl, sCand, sOff? := some sOff, sVal? := none,
               cmpKind, imm := 0, idx32 := false, headerOff := st, foundOff, exitOff }
      else none else none else none
/-- Recognize Mode A (`u32_u8_scan`): Variants A1 & A2. -/
def checkIndU32U8At (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32U8Desc :=
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else match checkIndU32U8FormA1 fn slice liveIn st with
    | some d => some d | none => checkIndU32U8FormA2 fn slice liveIn st
public theorem checkIndU32U8At_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32U8Desc} {R : Prop}
    (h : checkIndU32U8At fn slice liveIn st = some d)
    (kA1 : ∀ (sIdx sLim sArr sTbl sCand sVal : Slot) (cmpKind : UInt8) (imm maskIdx : UInt64)
      (foundPc backPc : UInt32) (idx32 : Bool),
      st + 5 < slice.size → fn.entry.toNat ≤ foundPc.toNat →
      slice[st]? = some (.ld4x sCand sArr sIdx 0 0xffffffff) →
      slice[st + 1]? = some (.ld1x sVal sTbl sCand 0 255) →
      ((cmpKind = 0 ∧ slice[st + 2]? = some (.jneI sVal imm foundPc)) ∨
       (cmpKind = 1 ∧ slice[st + 2]? = some (.jeqI sVal imm foundPc))) →
      slice[st + 3]? = some (.addI sIdx sIdx 1 maskIdx) →
      slice[st + 4]? = some (.jult sIdx sLim backPc) →
      (if maskIdx == 0xffffffff then some true
       else if maskIdx == 0xffffffffffffffff then some false else none) = some idx32 →
      indU32U8A1Cond fn.numSlots.toNat fn.entry.toNat st slice.size (foundPc.toNat - fn.entry.toNat)
        backPc (liveIn.getD (foundPc.toNat - fn.entry.toNat) #[]) (liveIn.getD (st + 5) #[])
        sIdx sLim sArr sTbl sCand sVal = true →
      d = { sIdx, sLim, sArr, sTbl, sCand, sOff? := none,
            sVal? := if (liveIn.getD (foundPc.toNat - fn.entry.toNat) #[]).getD sVal.toNat false ||
                        (liveIn.getD (st + 5) #[]).getD sVal.toNat false then some sVal else none,
            cmpKind, imm, idx32, headerOff := st, foundOff := foundPc.toNat - fn.entry.toNat,
            exitOff := st + 5 } → R)
    (kA2 : ∀ (sIdx sLim sArr sTbl sCand sOff tTmp a0 b0 : Slot) (cmpKind : UInt8)
      (foundPc backPc : UInt32), st + 4 < slice.size → fn.entry.toNat ≤ foundPc.toNat →
      slice[st]? = some (.addM tTmp a0 b0 0xffffffffffffffff) →
      slice[st + 1]? = some (.ld4x sCand sArr tTmp 0 0xffffffff) →
      ((cmpKind = 2 ∧ slice[st + 2]? = some (.jvge sTbl sCand foundPc)) ∨
       (cmpKind = 3 ∧ slice[st + 2]? = some (.jvgt sTbl sCand foundPc))) →
      slice[st + 3]? = some (.incjlt sIdx sLim backPc) → indCommArg? a0 b0 sIdx = some sOff →
      indU32U8A2Cond fn.numSlots.toNat fn.entry.toNat st slice.size (foundPc.toNat - fn.entry.toNat)
        backPc (liveIn.getD (foundPc.toNat - fn.entry.toNat) #[]) (liveIn.getD (st + 4) #[])
        sIdx sLim sArr sTbl sCand sOff tTmp = true →
      d = { sIdx, sLim, sArr, sTbl, sCand, sOff? := some sOff, sVal? := none, cmpKind, imm := 0,
            idx32 := false, headerOff := st, foundOff := foundPc.toNat - fn.entry.toNat,
            exitOff := st + 4 } → R) : R := by
  unfold checkIndU32U8At at h; obtain ⟨_, h⟩ := ind_ite_none h
  cases hf1 : checkIndU32U8FormA1 fn slice liveIn st with
  | some d1 =>
    rw [hf1] at h; injection h with hd1; unfold checkIndU32U8FormA1 at hf1
    refine ind_dite_elim hf1 fun hst5 hf1 => indB3 hf1 fun sCand sArr sIdx h0 hf1 =>
      indB3 hf1 fun sVal sTbl sCand1 h1 hf1 => indB4 hf1 fun cmpKind v2 imm foundPc h2 hf1 =>
      indB3 hf1 fun sIdx3d sIdx3s maskIdx h3 hf1 => indB3 hf1 fun sIdx4 sLim backPc h4 hf1 =>
      indB1 hf1 fun idx32 hidx32 hf1 => ind_dite_elim hf1 fun hFndLe hf1 => ?_
    obtain ⟨hok, hdEq⟩ := ind_ite_some hf1; let hRegs := iband_l hok; let hcond := iband_r hok
    let r3 := iband_l hRegs; let r2 := iband_l r3; let r1 := iband_l r2
    have hs1 := indM_ld1x0_eq h1; rw [ibeq_0 (iband_l r1)] at hs1
    have hbr := indM_u8Br1_eq h2; rw [ibeq_r r1] at hbr
    have hs3 := indM_addI1_eq h3; rw [ibeq_r r2, ibeq_r r3] at hs3
    have hs4 := indM_jult_eq h4; rw [ibeq_r hRegs] at hs4
    exact kA1 sIdx sLim sArr sTbl sCand sVal cmpKind imm maskIdx foundPc backPc idx32
      hst5 hFndLe (indM_ld4x_eq h0) hs1 hbr hs3 hs4 hidx32 hcond (hd1.symm.trans hdEq.symm)
  | none =>
    rw [hf1] at h; unfold checkIndU32U8FormA2 at h; refine ind_dite_elim h fun hst4 h =>
      indB3 h fun tTmp a0 b0 h0 h => indB3 h fun sCand sArr tTmp1 h1 h =>
      indB4 h fun cmpKind sTbl c2 foundPc h2 h => indB3 h fun sIdx sLim backPc h3 h =>
      indB1 h fun sOff hmOff h => ind_dite_elim h fun hFndLe h => ?_
    obtain ⟨hok, hdEq⟩ := ind_ite_some h; let hRegs := iband_l hok; let hcond := iband_r hok
    have hs1 := indM_ld4x_eq h1; rw [ibeq_0 (iband_l hRegs)] at hs1
    have hbr := indM_u8Br2_eq h2; rw [ibeq_r hRegs] at hbr
    exact kA2 sIdx sLim sArr sTbl sCand sOff tTmp a0 b0 cmpKind foundPc backPc
      hst4 hFndLe (indM_addM_eq h0) hs1 hbr (indM_incjlt_eq h3) hmOff hcond hdEq.symm
public abbrev indAbsScanCond (ns sliceSz nonNegOff zeroOff failOff : Nat)
    (liveIn : Array (Array Bool)) (sUnit? : Option Slot)
    (sP sVb sLit32 sLit sSign sIdx sVal sValOut sCmp : Slot) : Bool :=
  let nnLive := liveIn.getD nonNegOff #[]; let zLive := liveIn.getD zeroOff #[]
  let fLive := if sUnit?.isSome then liveIn.getD failOff #[] else zLive
  let unitOk := match sUnit? with
    | none => true
    | some sU => sU.toNat < ns && failOff < sliceSz && fLive.size == ns &&
        indSlotNotIn sU [sP, sLit32, sLit, sSign, sIdx, sVal, sValOut, sCmp]
  let deadAll (t : Slot) : Bool :=
    !(nnLive.getD t.toNat false) && !(zLive.getD t.toNat false) && !(fLive.getD t.toNat false)
  unitOk && (zeroOff < sliceSz && nnLive.size == ns && zLive.size == ns) &&
  [sP, sVb, sLit32, sLit, sSign, sIdx, sVal, sValOut, sCmp].all (·.toNat < ns) &&
  (sP != sVb && sP != sLit32 && sP != sLit && sP != sSign && sP != sIdx &&
   sP != sVal && sP != sValOut && sP != sCmp && sVb != sLit32 && sVb != sLit &&
   sVb != sSign && sVb != sIdx && sVb != sVal && sVb != sValOut && sVb != sCmp &&
   sLit != sLit32 && sLit != sSign && sLit != sIdx && sLit != sVal &&
   sLit != sValOut && sLit != sCmp && sSign != sIdx && sSign != sVal && sSign != sCmp &&
   sIdx != sLit32 && sIdx != sVal && sIdx != sValOut && sIdx != sCmp &&
   sValOut != sCmp && sLit32 != sCmp &&
   (sVal == sValOut || (sVal != sLit32 && sVal != sValOut))) &&
  (deadAll sCmp && (sVal == sValOut || deadAll sVal))
private def matchIndAbsContU (slice : Array Instr) (e st cOff : Nat)
    (sP sLit32 sLit : Slot) : Option (Option Slot × Nat × Nat) :=
  if cOff + 4 < slice.size then
    indM_negM slice[cOff]? >>= fun (sL32n, sLitN) =>
    indM_jeq slice[cOff + 1]? >>= fun (aU, bU, failPc) =>
    indM_ld4 slice[cOff + 2]? >>= fun (sL32l, sPl) =>
    indM_jneI slice[cOff + 3]? >>= fun (sL32j, imm3, backPc) =>
    indCommArg? aU bU sL32n >>= fun sUnit =>
    if imm3 == 0 && sL32n == sLit32 && sLitN == sLit && sL32l == sLit32 && sPl == sP &&
        sL32j == sLit32 && backPc.toNat == e + st && e ≤ failPc.toNat then
      some (some sUnit, cOff + 4, failPc.toNat - e)
    else none
  else none
private def matchIndAbsContN (slice : Array Instr) (e st cOff : Nat)
    (sP sLit32 : Slot) : Option (Option Slot × Nat × Nat) :=
  if cOff + 2 < slice.size then
    indM_ld4 slice[cOff]? >>= fun (sL32l, sPl) =>
    indM_jneI slice[cOff + 1]? >>= fun (sL32j, imm1, backPc) =>
    if imm1 == 0 && sL32l == sLit32 && sPl == sP && sL32j == sLit32 && backPc.toNat == e + st then
      some (none, cOff + 2, 0)
    else none
  else none
private theorem matchIndAbsCont_spec {slice : Array Instr} {e st cOff : Nat}
    {sP sLit32 sLit : Slot} {sUnit? : Option Slot} {zeroOff failOff : Nat}
    (h : (match matchIndAbsContU slice e st cOff sP sLit32 sLit with
          | some r => some r | none => matchIndAbsContN slice e st cOff sP sLit32) =
         some (sUnit?, zeroOff, failOff)) :
    (∀ sU, sUnit? = some sU → cOff + 4 < slice.size ∧ zeroOff = cOff + 4 ∧
      ∃ aU bU failPc backPc,
        slice[cOff]? = some (.negM sLit32 sLit 0xffffffffffffffff) ∧
        slice[cOff + 1]? = some (.jeq aU bU failPc) ∧
        slice[cOff + 2]? = some (.ld4 sLit32 sP 0xffffffff) ∧
        slice[cOff + 3]? = some (.jneI sLit32 0 backPc) ∧
        indCommArg? aU bU sLit32 = some sU ∧
        backPc.toNat = e + st ∧ e ≤ failPc.toNat ∧ failOff = failPc.toNat - e) ∧
    (sUnit? = none → cOff + 2 < slice.size ∧ zeroOff = cOff + 2 ∧
      ∃ backPc, slice[cOff]? = some (.ld4 sLit32 sP 0xffffffff) ∧
        slice[cOff + 1]? = some (.jneI sLit32 0 backPc) ∧ backPc.toNat = e + st) := by
  cases hfu : matchIndAbsContU slice e st cOff sP sLit32 sLit with
  | some r =>
    rw [hfu] at h; injection h with hr; rw [hr] at hfu; unfold matchIndAbsContU at hfu
    refine ind_dite_elim hfu fun hc4 hfu => indB2 hfu fun sL32n sLitN h0 hfu =>
      indB3 hfu fun aU bU failPc h1 hfu => indB2 hfu fun sL32l sPl h2 hfu =>
      indB3 hfu fun sL32j imm3 backPc h3 hfu => indB1 hfu fun sUnit hmU hfu => ?_
    obtain ⟨hc, he⟩ := ind_ite_some hfu
    injection he with hU hp; injection hp with hz hf; subst hU hz hf
    let r6 := iband_l hc; let r5 := iband_l r6; let r4 := iband_l r5; let r3 := iband_l r4
    let r2 := iband_l r3; let r1 := iband_l r2
    have hs0 := indM_negM_eq h0; rw [ibeq_r r1, ibeq_r r2] at hs0
    have hs2 := indM_ld4_eq h2; rw [ibeq_r r3, ibeq_r r4] at hs2
    have hs3 := indM_jneI_eq h3; rw [ibeq_r r5, ibeq_0 (iband_l r1)] at hs3; rw [ibeq_r r1] at hmU
    refine ⟨fun sU hsU => ?_, fun hN => nomatch hN⟩
    cases hsU; exact ⟨hc4, rfl, aU, bU, failPc, backPc, hs0, indM_jeq_eq h1, hs2, hs3,
      hmU, ibeq_r r6, idec_r hc, rfl⟩
  | none =>
    rw [hfu] at h; unfold matchIndAbsContN at h; refine ind_dite_elim h fun hc2 h =>
      indB2 h fun sL32l sPl h0 h => indB3 h fun sL32j imm1 backPc h1 h => ?_
    obtain ⟨hc, he⟩ := ind_ite_some h
    injection he with hU hp; injection hp with hz hf; subst hU hz hf
    let r3 := iband_l hc; let r2 := iband_l r3; let r1 := iband_l r2
    have hs0 := indM_ld4_eq h0; rw [ibeq_r r1, ibeq_r r2] at hs0
    have hs1 := indM_jneI_eq h1; rw [ibeq_r r3, ibeq_0 (iband_l r1)] at hs1
    exact ⟨(fun _ hsU => nomatch hsU), fun _ => ⟨hc2, rfl, backPc, hs0, hs1, ibeq_r hc⟩⟩
/-- Recognize Mode B1 (`i32_abs_i8_scan`): LRAT `lb_rup_check` / `lb_rat_check`. -/
def checkIndI32AbsScanAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndI32AbsScanDesc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 12 ≥ slice.size then none
  else
    indM_sext 32 slice[st]? >>= fun (sLit, sLit32) =>
    indM_ashrI63 slice[st + 1]? >>= fun (sSign, sLit1) =>
    indM_xor slice[st + 2]? >>= fun (sIdx, a2, b2) =>
    indM_subM slice[st + 3]? >>= fun (sIdx3d, sIdx3a, sSign3) =>
    indM_addM slice[st + 4]? >>= fun (sIdx4d, a4, b4) =>
    indM_ld1 slice[st + 5]? >>= fun (sVal, sIdx5) =>
    indM_sext 56 slice[st + 6]? >>= fun (sVal6d, sVal6s) =>
    indM_xor slice[st + 7]? >>= fun (sVal7d, a7, b7) =>
    indM_subM slice[st + 8]? >>= fun (sValOut, sVal8s, sSign8) =>
    indM_addI64 4 slice[st + 9]? >>= fun (sP, sP9) =>
    indM_cmpI 6 slice[st + 10]? >>= fun (sCmp, sValOut10, imm10, sh10) =>
    indM_jnz slice[st + 11]? >>= fun (sCmp11, contPc) =>
    indCommArg? a4 b4 sIdx >>= fun sVb =>
    if sLit1 == sLit && ((a2 == sLit && b2 == sSign) || (a2 == sSign && b2 == sLit)) &&
        sIdx3d == sIdx && sIdx3a == sIdx && sSign3 == sSign && sIdx4d == sIdx && sIdx5 == sIdx &&
        sVal6d == sVal && sVal6s == sVal && sVal7d == sVal &&
        ((a7 == sVal && b7 == sSign) || (a7 == sSign && b7 == sVal)) &&
        sVal8s == sVal && sSign8 == sSign && sP9 == sP &&
        sValOut10 == sValOut && imm10 == 0 && sh10 == 0 && sCmp11 == sCmp && e ≤ contPc.toNat then
      (match matchIndAbsContU slice e st (contPc.toNat - e) sP sLit32 sLit with
       | some r => some r | none => matchIndAbsContN slice e st (contPc.toNat - e) sP sLit32) >>=
        fun (sUnit?, zeroOff, failOff) =>
      if indAbsScanCond ns slice.size (st + 12) zeroOff failOff liveIn sUnit?
          sP sVb sLit32 sLit sSign sIdx sVal sValOut sCmp then
        some { sP, sVb, sLit32, sLit, sSign, sIdx, sVal, sValOut, sUnit?,
               headerOff := st, nonNegOff := st + 12, zeroOff, failOff }
      else none
    else none
public theorem checkIndI32AbsScanAt_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndI32AbsScanDesc} {R : Prop}
    (h : checkIndI32AbsScanAt fn slice liveIn st = some d)
    (k : ∀ (sP sVb sLit32 sLit sSign sIdx sVal sValOut sCmp a2 b2 a4 b4 a7 b7 : Slot)
      (contPc : UInt32) (sUnit? : Option Slot) (zeroOff failOff : Nat),
      st + 12 < slice.size → fn.entry.toNat ≤ contPc.toNat →
      slice[st]? = some (.sext sLit sLit32 32 0xffffffffffffffff) →
      slice[st + 1]? = some (.ashrI sSign sLit 63 0 0xffffffffffffffff) →
      slice[st + 2]? = some (.xor sIdx a2 b2) →
      slice[st + 3]? = some (.subM sIdx sIdx sSign 0xffffffffffffffff) →
      slice[st + 4]? = some (.addM sIdx a4 b4 0xffffffffffffffff) →
      slice[st + 5]? = some (.ld1 sVal sIdx 255) →
      slice[st + 6]? = some (.sext sVal sVal 56 0xffffffffffffffff) →
      slice[st + 7]? = some (.xor sVal a7 b7) →
      slice[st + 8]? = some (.subM sValOut sVal sSign 0xffffffffffffffff) →
      slice[st + 9]? = some (.addI sP sP 4 0xffffffffffffffff) →
      slice[st + 10]? = some (.cmpI 6 sCmp sValOut 0 0) →
      slice[st + 11]? = some (.jnz sCmp contPc) → indCommArg? a4 b4 sIdx = some sVb →
      ((a2 = sLit ∧ b2 = sSign) ∨ (a2 = sSign ∧ b2 = sLit)) →
      ((a7 = sVal ∧ b7 = sSign) ∨ (a7 = sSign ∧ b7 = sVal)) →
      ((∀ sU, sUnit? = some sU →
        let cOff := contPc.toNat - fn.entry.toNat
        cOff + 4 < slice.size ∧ zeroOff = cOff + 4 ∧
        ∃ aU bU failPc backPc,
          slice[cOff]? = some (.negM sLit32 sLit 0xffffffffffffffff) ∧
          slice[cOff + 1]? = some (.jeq aU bU failPc) ∧
          slice[cOff + 2]? = some (.ld4 sLit32 sP 0xffffffff) ∧
          slice[cOff + 3]? = some (.jneI sLit32 0 backPc) ∧
          indCommArg? aU bU sLit32 = some sU ∧ backPc.toNat = fn.entry.toNat + st ∧
          fn.entry.toNat ≤ failPc.toNat ∧ failOff = failPc.toNat - fn.entry.toNat) ∧
       (sUnit? = none →
        let cOff := contPc.toNat - fn.entry.toNat
        cOff + 2 < slice.size ∧ zeroOff = cOff + 2 ∧
        ∃ backPc, slice[cOff]? = some (.ld4 sLit32 sP 0xffffffff) ∧
          slice[cOff + 1]? = some (.jneI sLit32 0 backPc) ∧ backPc.toNat = fn.entry.toNat + st)) →
      indAbsScanCond fn.numSlots.toNat slice.size (st + 12) zeroOff failOff liveIn sUnit?
        sP sVb sLit32 sLit sSign sIdx sVal sValOut sCmp = true →
      d = { sP, sVb, sLit32, sLit, sSign, sIdx, sVal, sValOut, sUnit?,
            headerOff := st, nonNegOff := st + 12, zeroOff, failOff } → R) : R := by
  unfold checkIndI32AbsScanAt at h; obtain ⟨hpreF, h⟩ := ind_ite_none h
  have hst12 : st + 12 < slice.size :=
    Nat.lt_of_not_ge (of_decide_eq_false (Bool.or_eq_false_iff.mp hpreF).2)
  refine indB2 h fun sLit sLit32 h0 h => indB2 h fun sSign sLit1 h1 h =>
    indB3 h fun sIdx a2 b2 h2 h => indB3 h fun sIdx3d sIdx3a sSign3 h3 h =>
    indB3 h fun sIdx4d a4 b4 h4 h => indB2 h fun sVal sIdx5 h5 h =>
    indB2 h fun sVal6d sVal6s h6 h => indB3 h fun sVal7d a7 b7 h7 h =>
    indB3 h fun sValOut sVal8s sSign8 h8 h => indB2 h fun sP sP9 h9 h =>
    indB4 h fun sCmp sValOut10 imm10 sh10 h10 h => indB2 h fun sCmp11 contPc h11 h =>
    indB1 h fun sVb hmVb h => ind_dite_elim h fun hRegs h =>
    indB3 h fun sUnit? zeroOff failOff hCont h => ?_
  obtain ⟨hcond, hdEq⟩ := ind_ite_some h
  have jor : ∀ {x y u v : Slot}, ((x == u && y == v) || (x == v && y == u)) = true →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) := fun ho => by
    rcases (Bool.or_eq_true _ _).mp ho with h1 | h2
    · exact Or.inl ⟨ibeq_0 (iband_l h1), ibeq_r h1⟩
    · exact Or.inr ⟨ibeq_0 (iband_l h2), ibeq_r h2⟩
  let r17 := iband_l hRegs; let r16 := iband_l r17; let r15 := iband_l r16
  let r14 := iband_l r15; let r13 := iband_l r14; let r12 := iband_l r13
  let r11 := iband_l r12; let r10 := iband_l r11; let r9 := iband_l r10
  let r8 := iband_l r9; let r7 := iband_l r8; let r6 := iband_l r7; let r5 := iband_l r6
  let r4 := iband_l r5; let r3 := iband_l r4; let r2 := iband_l r3; let r1 := iband_l r2
  have hs1 := indM_ashrI63_eq h1; rw [ibeq_0 (iband_l r1)] at hs1
  have hs3 := indM_subM_eq h3; rw [ibeq_r r2, ibeq_r r3, ibeq_r r4] at hs3
  have hs4 := indM_addM_eq h4; rw [ibeq_r r5] at hs4
  have hs5 := indM_ld1_eq h5; rw [ibeq_r r6] at hs5
  have hs6 := indM_sext_eq h6; rw [ibeq_r r7, ibeq_r r8] at hs6
  have hs7 := indM_xor_eq h7; rw [ibeq_r r9] at hs7
  have hs8 := indM_subM_eq h8; rw [ibeq_r r11, ibeq_r r12] at hs8
  have hs9 := indM_addI64_eq h9; rw [ibeq_r r13] at hs9
  have hs10 := indM_cmpI_eq h10; rw [ibeq_r r14, ibeq_r r15, ibeq_r r16] at hs10
  have hs11 := indM_jnz_eq h11; rw [ibeq_r r17] at hs11
  exact k sP sVb sLit32 sLit sSign sIdx sVal sValOut sCmp a2 b2 a4 b4 a7 b7 contPc
    sUnit? zeroOff failOff hst12 (idec_r hRegs) (indM_sext_eq h0) hs1 (indM_xor_eq h2) hs3 hs4 hs5
    hs6 hs7 hs8 hs9 hs10 hs11 hmVb (jor (iband_r r1)) (jor (iband_r r10))
    (matchIndAbsCont_spec hCont) hcond hdEq.symm
public abbrev indAbsClearCond (ns st : Nat) (eLive : Array Bool)
    (backPc : UInt32) (e : Nat) (sP sEnd sVb t0 t1 t2 t3 t4 t5 tZ : Slot) : Bool :=
  let core : List Slot := [sP, sEnd, sVb]; let temps : List Slot := [t0, t1, t2, t3, t4, t5, tZ]
  (backPc.toNat == e + st && eLive.size == ns) &&
  (core.all (·.toNat < ns) && temps.all (·.toNat < ns)) &&
  (sP != sEnd && sP != sVb && sEnd != sVb &&
   t2 != t1 && t3 != t2 && tZ != t5 && temps.all (fun t => indSlotNotIn t core)) &&
  temps.all (fun t => !(eLive.getD t.toNat false))
/-- Recognize Mode B2 (`i32_abs_clear`): LRAT `lb_rup_check` / `lb_rat_check` backtrack. -/
def checkIndI32AbsClearAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndI32AbsClearDesc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 10 ≥ slice.size then none
  else
    indM_ld4 slice[st]? >>= fun (t0, sP) => indM_sext 32 slice[st + 1]? >>= fun (t1, t0') =>
    indM_ashrI63 slice[st + 2]? >>= fun (t2, t1') =>
    indM_xor slice[st + 3]? >>= fun (t3, a3, b3) =>
    indM_subM slice[st + 4]? >>= fun (t4, t3', t2') =>
    indM_addM slice[st + 5]? >>= fun (t5, a5, b5) => indM_movI0 slice[st + 6]? >>= fun tZ =>
    indM_st1 slice[st + 7]? >>= fun (tZ', t5') =>
    indM_addI64 4 slice[st + 8]? >>= fun (sP8d, sP8s) =>
    indM_jne slice[st + 9]? >>= fun (a9, b9, backPc) =>
    indCommArg? a5 b5 t4 >>= fun sVb => indCommArg? a9 b9 sP >>= fun sEnd =>
    let regsOk :=
      t0' == t0 && t1' == t1 && ((a3 == t1 && b3 == t2) || (a3 == t2 && b3 == t1)) &&
      t3' == t3 && t2' == t2 && tZ' == tZ && t5' == t5 && sP8d == sP && sP8s == sP
    if regsOk && indAbsClearCond ns st (liveIn.getD (st + 10) #[]) backPc e
        sP sEnd sVb t0 t1 t2 t3 t4 t5 tZ then
      some { sP, sEnd, sVb, headerOff := st, exitOff := st + 10 }
    else none
public theorem checkIndI32AbsClearAt_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndI32AbsClearDesc} {R : Prop}
    (h : checkIndI32AbsClearAt fn slice liveIn st = some d)
    (k : ∀ (sP sEnd sVb t0 t1 t2 t3 t4 t5 tZ a3 b3 a5 b5 a9 b9 : Slot) (backPc : UInt32),
      st + 10 < slice.size → slice[st]? = some (.ld4 t0 sP 0xffffffff) →
      slice[st + 1]? = some (.sext t1 t0 32 0xffffffffffffffff) →
      slice[st + 2]? = some (.ashrI t2 t1 63 0 0xffffffffffffffff) →
      slice[st + 3]? = some (.xor t3 a3 b3) →
      slice[st + 4]? = some (.subM t4 t3 t2 0xffffffffffffffff) →
      slice[st + 5]? = some (.addM t5 a5 b5 0xffffffffffffffff) →
      slice[st + 6]? = some (.movI tZ 0) → slice[st + 7]? = some (.st1 tZ t5) →
      slice[st + 8]? = some (.addI sP sP 4 0xffffffffffffffff) →
      slice[st + 9]? = some (.jne a9 b9 backPc) →
      indCommArg? a5 b5 t4 = some sVb → indCommArg? a9 b9 sP = some sEnd →
      ((a3 = t1 ∧ b3 = t2) ∨ (a3 = t2 ∧ b3 = t1)) →
      indAbsClearCond fn.numSlots.toNat st (liveIn.getD (st + 10) #[]) backPc fn.entry.toNat
        sP sEnd sVb t0 t1 t2 t3 t4 t5 tZ = true →
      d = { sP, sEnd, sVb, headerOff := st, exitOff := st + 10 } → R) : R := by
  unfold checkIndI32AbsClearAt at h; obtain ⟨hpreF, h⟩ := ind_ite_none h
  have hst10 : st + 10 < slice.size :=
    Nat.lt_of_not_ge (of_decide_eq_false (Bool.or_eq_false_iff.mp hpreF).2)
  refine indB2 h fun t0 sP h0 h => indB2 h fun t1 t0' h1 h => indB2 h fun t2 t1' h2 h =>
    indB3 h fun t3 a3 b3 h3 h => indB3 h fun t4 t3' t2' h4 h => indB3 h fun t5 a5 b5 h5 h =>
    indB1 h fun tZ h6 h => indB2 h fun tZ' t5' h7 h => indB2 h fun sP8d sP8s h8 h =>
    indB3 h fun a9 b9 backPc h9 h => indB1 h fun sVb hmVb h => indB1 h fun sEnd hmEnd h => ?_
  dsimp only at h; obtain ⟨hok, hdEq⟩ := ind_ite_some h
  let hRegs := iband_l hok; let hcond := iband_r hok
  let r7 := iband_l hRegs; let r6 := iband_l r7; let r5 := iband_l r6; let r4 := iband_l r5
  let r3 := iband_l r4; let r2 := iband_l r3; let r1 := iband_l r2
  have hs1 := indM_sext_eq h1; rw [ibeq_0 (iband_l r1)] at hs1
  have hs2 := indM_ashrI63_eq h2; rw [ibeq_r r1] at hs2
  have hs4 := indM_subM_eq h4; rw [ibeq_r r3, ibeq_r r4] at hs4
  have hs7 := indM_st1_eq h7; rw [ibeq_r r5, ibeq_r r6] at hs7
  have hs8 := indM_addI64_eq h8; rw [ibeq_r r7, ibeq_r hRegs] at hs8
  have hXor3 : (a3 = t1 ∧ b3 = t2) ∨ (a3 = t2 ∧ b3 = t1) := by
    rcases (Bool.or_eq_true _ _).mp (iband_r r2) with h1 | h2
    · exact Or.inl ⟨ibeq_0 (iband_l h1), ibeq_r h1⟩
    · exact Or.inr ⟨ibeq_0 (iband_l h2), ibeq_r h2⟩
  exact k sP sEnd sVb t0 t1 t2 t3 t4 t5 tZ a3 b3 a5 b5 a9 b9 backPc hst10
    (indM_ld4_eq h0) hs1 hs2 (indM_xor_eq h3) hs4 (indM_addM_eq h5) (indM_movI0_eq h6)
    hs7 hs8 (indM_jne_eq h9) hmVb hmEnd hXor3 hcond hdEq.symm
public theorem checkIndI32AbsClearAt_ext_none {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndI32AbsClearDesc}
    (h : checkIndI32AbsClearAt fn slice liveIn st = some d) : d.ext? = none :=
  checkIndI32AbsClearAt_spec h fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ hd => by rw [hd]
public abbrev indU32U32CountCond (ns e st : Nat) (sLive hLive : Array Bool)
    (backPc2 : UInt32) (sIdx sLim sBase1 sOff1 sBound sBase2 sOff2 sAcc t0 t1 t2 t3 t4 t5 : Slot) :
    Bool :=
  let core : List Slot := [sIdx, sLim, sBase1, sOff1, sBound, sBase2, sOff2, sAcc]
  let temps : List Slot := [t0, t1, t2, t3, t4, t5]
  (backPc2.toNat == e + st && sLive.size == ns && hLive.size == ns) &&
  (core.all (·.toNat < ns) && temps.all (·.toNat < ns)) &&
  (sIdx != sLim && sIdx != sAcc && sLim != sAcc &&
   indSlotNotIn sIdx [sBase1, sOff1, sBound, sBase2, sOff2] &&
   indSlotNotIn sAcc [sBase1, sOff1, sBound, sBase2, sOff2] &&
   t5 != t4 && temps.all (fun t => indSlotNotIn t core)) &&
  temps.all (fun t => !(sLive.getD t.toNat false) && !(hLive.getD t.toNat false))
/-- Recognize Mode C (`u32_u32_count`): `kissat_walk_break_value`. -/
def checkIndU32U32CountAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32U32CountDesc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 4 ≥ slice.size then none
  else
    indM_addM slice[st]? >>= fun (t0, a0, b0) =>
    indM_ld4x 0 slice[st + 1]? >>= fun (t1, sBase1, t0') =>
    indM_jult slice[st + 2]? >>= fun (t1', sBound, hitPc) =>
    indM_incjlt slice[st + 3]? >>= fun (sIdx, sLim, backPc1) =>
    indCommArg? a0 b0 sIdx >>= fun sOff1 =>
    if t0' == t0 && t1' == t1 && backPc1.toNat == e + st && e ≤ hitPc.toNat then
      let hit := hitPc.toNat - e
      if hit + 6 < slice.size then
        indM_addM slice[hit]? >>= fun (t2, a2, b2) =>
        indM_ld4x 0 slice[hit + 1]? >>= fun (t3, sBase2, t2') =>
        indM_cmpI 0 slice[hit + 2]? >>= fun (t4, t3', imm, _) =>
        indM_addI1 slice[hit + 3]? >>= fun (t5, sAcc5, maskAcc) =>
        indM_select slice[hit + 4]? >>= fun (sAcc, t4', t5', sAcc6) =>
        indM_incjlt slice[hit + 5]? >>= fun (sIdx2, sLim2, backPc2) =>
        indCommArg? a2 b2 t1 >>= fun sOff2 =>
        let regsOk := t2' == t2 && t3' == t3 && t4' == t4 && t5' == t5 &&
          sAcc5 == sAcc && sAcc6 == sAcc && sIdx2 == sIdx && sLim2 == sLim
        if regsOk && indU32U32CountCond ns e st (liveIn.getD (st + 4) #[])
            (liveIn.getD (hit + 6) #[]) backPc2 sIdx sLim sBase1 sOff1 sBound sBase2 sOff2 sAcc
            t0 t1 t2 t3 t4 t5 then
          some { sIdx, sLim, sBase1, sOff1, sBound, sBase2, sOff2, sAcc, imm, maskAcc,
                 headerOff := st, exitSkipOff := st + 4, exitHitOff := hit + 6 }
        else none
      else none
    else none
public theorem checkIndU32U32CountAt_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32U32CountDesc} {R : Prop}
    (h : checkIndU32U32CountAt fn slice liveIn st = some d)
    (k : ∀ (sIdx sLim sBase1 sOff1 sBound sBase2 sOff2 sAcc t0 t1 t2 t3 t4 t5 a0 b0 a2 b2 : Slot)
      (sh4 : UInt8) (imm maskAcc : UInt64) (hitPc backPc1 backPc2 : UInt32),
      st + 4 < slice.size → fn.entry.toNat ≤ hitPc.toNat →
      hitPc.toNat - fn.entry.toNat + 6 < slice.size → backPc1.toNat = fn.entry.toNat + st →
      slice[st]? = some (.addM t0 a0 b0 0xffffffffffffffff) →
      slice[st + 1]? = some (.ld4x t1 sBase1 t0 0 0xffffffff) →
      slice[st + 2]? = some (.jult t1 sBound hitPc) →
      slice[st + 3]? = some (.incjlt sIdx sLim backPc1) →
      slice[hitPc.toNat - fn.entry.toNat]? = some (.addM t2 a2 b2 0xffffffffffffffff) →
      slice[hitPc.toNat - fn.entry.toNat + 1]? = some (.ld4x t3 sBase2 t2 0 0xffffffff) →
      slice[hitPc.toNat - fn.entry.toNat + 2]? = some (.cmpI 0 t4 t3 imm sh4) →
      slice[hitPc.toNat - fn.entry.toNat + 3]? = some (.addI t5 sAcc 1 maskAcc) →
      slice[hitPc.toNat - fn.entry.toNat + 4]? = some (.select sAcc t4 t5 sAcc) →
      slice[hitPc.toNat - fn.entry.toNat + 5]? = some (.incjlt sIdx sLim backPc2) →
      indCommArg? a0 b0 sIdx = some sOff1 → indCommArg? a2 b2 t1 = some sOff2 →
      indU32U32CountCond fn.numSlots.toNat fn.entry.toNat st (liveIn.getD (st + 4) #[])
        (liveIn.getD (hitPc.toNat - fn.entry.toNat + 6) #[]) backPc2
        sIdx sLim sBase1 sOff1 sBound sBase2 sOff2 sAcc t0 t1 t2 t3 t4 t5 = true →
      d = { sIdx, sLim, sBase1, sOff1, sBound, sBase2, sOff2, sAcc, imm, maskAcc,
            headerOff := st, exitSkipOff := st + 4,
            exitHitOff := hitPc.toNat - fn.entry.toNat + 6 } → R) : R := by
  unfold checkIndU32U32CountAt at h; obtain ⟨hpreF, h⟩ := ind_ite_none h
  have hst4 : st + 4 < slice.size :=
    Nat.lt_of_not_ge (of_decide_eq_false (Bool.or_eq_false_iff.mp hpreF).2)
  refine indB3 h fun t0 a0 b0 hs0 h => indB3 h fun t1 sBase1 t0' hs1 h =>
    indB3 h fun t1' sBound hitPc hs2 h => indB3 h fun sIdx sLim backPc1 hs3 h =>
    indB1 h fun sOff1 hmO1 h => ind_dite_elim h fun hHdrC h =>
    ind_dite_elim h fun hHit6 h => indB3 h fun t2 a2 b2 hh0 h =>
    indB3 h fun t3 sBase2 t2' hh1 h => indB4 h fun t4 t3' imm sh4 hh2 h =>
    indB3 h fun t5 sAcc5 maskAcc hh3 h => indB4 h fun sAcc t4' t5' sAcc6 hh4 h =>
    indB3 h fun sIdx2 sLim2 backPc2 hh5 h => indB1 h fun sOff2 hmO2 h => ?_
  dsimp only at h; obtain ⟨hok, hdEq⟩ := ind_ite_some h
  let hRegs := iband_l hok; let hcond := iband_r hok
  let r6 := iband_l hRegs; let r5 := iband_l r6; let r4 := iband_l r5
  let r3 := iband_l r4; let r2 := iband_l r3; let r1 := iband_l r2
  have is1 := indM_ld4x_eq hs1; rw [ibeq_0 (iband_l (iband_l (iband_l hHdrC)))] at is1
  have is2 := indM_jult_eq hs2; rw [ibeq_r (iband_l (iband_l hHdrC))] at is2
  have ih1 := indM_ld4x_eq hh1; rw [ibeq_0 (iband_l r1)] at ih1
  have ih2 := indM_cmpI_eq hh2; rw [ibeq_r r1] at ih2
  have ih3 := indM_addI1_eq hh3; rw [ibeq_r r4] at ih3
  have ih4 := indM_select_eq hh4; rw [ibeq_r r2, ibeq_r r3, ibeq_r r5] at ih4
  have ih5 := indM_incjlt_eq hh5; rw [ibeq_r r6, ibeq_r hRegs] at ih5
  exact k sIdx sLim sBase1 sOff1 sBound sBase2 sOff2 sAcc t0 t1 t2 t3 t4 t5 a0 b0 a2 b2
    sh4 imm maskAcc hitPc backPc1 backPc2 hst4 (idec_r hHdrC) hHit6 (ibeq_r (iband_l hHdrC))
    (indM_addM_eq hs0) is1 is2 (indM_incjlt_eq hs3) (indM_addM_eq hh0) ih1 ih2 ih3 ih4 ih5
    hmO1 hmO2 hcond hdEq.symm
/-- Helper: match the shared 10-op linked-list node load prefix at `bodyOff`. -/
def matchIndLinkPrefix (slice : Array Instr) (bodyOff : Nat) :
    Option (Slot × Slot × Slot × Slot × Slot × Slot × Slot × Slot × Slot × UInt64 ×
            Slot × Slot × Slot) :=
  if bodyOff + 10 ≤ slice.size then
    indM_shlI 1 0xffffffff slice[bodyOff]? >>= fun (tWp, sW) =>
    indM_shlI 2 0xffffffffffffffff slice[bodyOff + 1]? >>= fun (tA0, tWp1) =>
    indM_addM slice[bodyOff + 2]? >>= fun (sP0, a2, b2) =>
    indM_ld4 slice[bodyOff + 3]? >>= fun (sNxt, sP0') =>
    indM_addI32 1 slice[bodyOff + 4]? >>= fun (tWp4d, tWp4s) =>
    indM_shlI 2 0xffffffffffffffff slice[bodyOff + 5]? >>= fun (tA1, tWp5) =>
    indM_addM slice[bodyOff + 6]? >>= fun (sP1, a6, b6) =>
    indM_ld4 slice[bodyOff + 7]? >>= fun (sWb, sP1') =>
    indM_addI64 1 slice[bodyOff + 8]? >>= fun (sVis, sVis8) =>
    indM_andI slice[bodyOff + 9]? >>= fun (sBv, sWb9, mask) =>
    indCommArg? a2 b2 tA0 >>= fun sLink0 => indCommArg? a6 b6 tA1 >>= fun sLink1 =>
    if tWp1 == tWp && sP0' == sP0 && tWp4d == tWp && tWp4s == tWp && tWp5 == tWp &&
        sLink1 == sLink0 && sP1' == sP1 && sVis8 == sVis && sWb9 == sWb then
      some (sW, sVis, sLink0, sNxt, sWb, sP0, sP1, sBv, tWp, mask, tA0, tA1, tWp)
    else none
  else none
public theorem matchIndLinkPrefix_spec {slice : Array Instr} {bOff : Nat}
    {sW sVis sLink sNxt sWb sP0 sP1 sBv tWp tA0 tA1 tWp2 : Slot} {mask : UInt64} {R : Prop}
    (h : matchIndLinkPrefix slice bOff =
      some (sW, sVis, sLink, sNxt, sWb, sP0, sP1, sBv, tWp, mask, tA0, tA1, tWp2))
    (k : ∀ (a2 b2 a6 b6 : Slot),
      slice[bOff]? = some (.shlI tWp sW 1 0xffffffff) →
      slice[bOff + 1]? = some (.shlI tA0 tWp 2 0xffffffffffffffff) →
      slice[bOff + 2]? = some (.addM sP0 a2 b2 0xffffffffffffffff) →
      slice[bOff + 3]? = some (.ld4 sNxt sP0 0xffffffff) →
      slice[bOff + 4]? = some (.addI tWp tWp 1 0xffffffff) →
      slice[bOff + 5]? = some (.shlI tA1 tWp 2 0xffffffffffffffff) →
      slice[bOff + 6]? = some (.addM sP1 a6 b6 0xffffffffffffffff) →
      slice[bOff + 7]? = some (.ld4 sWb sP1 0xffffffff) →
      slice[bOff + 8]? = some (.addI sVis sVis 1 0xffffffffffffffff) →
      slice[bOff + 9]? = some (.andI sBv sWb mask) →
      indCommArg? a2 b2 tA0 = some sLink → indCommArg? a6 b6 tA1 = some sLink → R) : R := by
  unfold matchIndLinkPrefix at h; refine ind_dite_elim h fun _ h =>
    indB2 h fun tWp' sW' h0 h => indB2 h fun tA0' tWp1 h1 h => indB3 h fun sP0' a2 b2 h2 h =>
    indB2 h fun sNxt' sP0'' h3 h => indB2 h fun tWp4d tWp4s h4 h => indB2 h fun tA1' tWp5 h5 h =>
    indB3 h fun sP1' a6 b6 h6 h => indB2 h fun sWb' sP1'' h7 h => indB2 h fun sVis' sVis8 h8 h =>
    indB3 h fun sBv' sWb9 mask' h9 h => indB1 h fun sLink0 hm0 h => indB1 h fun sLink1 hm1 h => ?_
  obtain ⟨hEqs, he⟩ := ind_ite_some h; rcases he with ⟨⟩
  let r7 := iband_l hEqs; let r6 := iband_l r7; let r5 := iband_l r6; let r4 := iband_l r5
  let r3 := iband_l r4; let r2 := iband_l r3; let r1 := iband_l r2
  have is1 := indM_shlI_eq h1; rw [ibeq_0 (iband_l r1)] at is1
  have i3 := indM_ld4_eq h3; rw [ibeq_r r1] at i3
  have is4 := indM_addI32_eq h4; rw [ibeq_r r2, ibeq_r r3] at is4
  have is5 := indM_shlI_eq h5; rw [ibeq_r r4] at is5
  have i7 := indM_ld4_eq h7; rw [ibeq_r r6] at i7
  have is8 := indM_addI64_eq h8; rw [ibeq_r r7] at is8
  have is9 := indM_andI_eq h9; rw [ibeq_r hEqs] at is9; rw [ibeq_r r5] at hm1
  exact k a2 b2 a6 b6 (indM_shlI_eq h0) is1 (indM_addM_eq h2) i3 is4 is5 (indM_addM_eq h6) i7 is8
    is9 hm0 hm1
public abbrev indLinkD1Cond (ns sliceSz endOff : Nat) (bLive eLive : Array Bool)
    (sW sPrev sVis sLink sTbl sNxt sWb sP0 sP1 sBv sPv sBvv tWp tA0 tA1 : Slot) : Bool :=
  let outs : List Slot := [sW, sPrev, sVis, sNxt, sWb, sP0, sP1, sBv, sPv, sBvv]
  let allMain : List Slot := [sW, sPrev, sVis, sNxt, sWb, sP0, sP1, sBv, sPv, sBvv, sLink, sTbl]
  let deadTmp (t : Slot) : Bool :=
    outs.contains t || (!(bLive.getD t.toNat false) && !(eLive.getD t.toNat false))
  (endOff < sliceSz && bLive.size == ns && eLive.size == ns) &&
  (allMain.all (·.toNat < ns) && [tWp, tA0, tA1].all (·.toNat < ns)) &&
  (indSlotsAllDistinct allMain &&
   indSlotNotIn sLink [tWp, tA0, tA1] && indSlotNotIn sTbl [tWp, tA0, tA1] &&
   indSlotNotIn tWp [sW, sPrev, sVis, sNxt, sWb, sP0, sP1, sBv, sPv] &&
   indSlotNotIn tA0 [sW, sPrev, sVis, tWp, sP0] &&
   indSlotNotIn tA1 [sW, sPrev, sVis, tWp, sP0, sNxt, sP1]) &&
  (deadTmp tWp && deadTmp tA0 && deadTmp tA1)
/-- Recognize Mode D Form D1 (`link32_u8_skip` rotated, `kitten_propagate`). -/
def checkIndLink32U8D1At (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndLink32U8Desc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if st + 13 < slice.size then
    matchIndLinkPrefix slice st >>= fun
      (sW, sVis, sLink, sNxt, sWb, sP0, sP1, sBv, tWp, mask, tA0, tA1, _) =>
    indM_addM slice[st + 10]? >>= fun (sPv, a10, b10) =>
    indM_ld1 slice[st + 11]? >>= fun (sBvv, sPv') =>
    indM_jeqI slice[st + 12]? >>= fun (sBvv', imm, contPc) =>
    indCommArg? a10 b10 sBv >>= fun sTbl =>
    if sPv' == sPv && sBvv' == sBvv && e ≤ contPc.toNat then
      let cOff := contPc.toNat - e
      if cOff + 3 < slice.size then
        indM_jeqI slice[cOff]? >>= fun (sNxtC, sent, endPc) =>
        indM_mov slice[cOff + 1]? >>= fun (sPrev, sWm1) =>
        indM_mov slice[cOff + 2]? >>= fun (sWm2, sNxtM) =>
        indM_jmp slice[cOff + 3]? >>= fun backPc =>
        if sNxtC == sNxt && sWm1 == sW && sWm2 == sW && sNxtM == sNxt &&
            backPc.toNat == e + st && e ≤ endPc.toNat then
          let breakOff := st + 13; let endOff := endPc.toNat - e
          if indLinkD1Cond ns slice.size endOff (liveIn.getD breakOff #[]) (liveIn.getD endOff #[])
              sW sPrev sVis sLink sTbl sNxt sWb sP0 sP1 sBv sPv sBvv tWp tA0 tA1 then
            some { sW, sPrev, sVis, sLink, sTbl, sNxt, sWb, sP0, sP1,
                   sBv? := some sBv, sPv? := some sPv, sBvv? := some sBvv, sSkip? := none,
                   mask, imm, sent, isTopTested := false, headerOff := st, breakOff, endOff }
          else none
        else none
      else none
    else none
  else none
public theorem checkIndLink32U8D1At_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndLink32U8Desc} {R : Prop}
    (h : checkIndLink32U8D1At fn slice liveIn st = some d)
    (k : ∀ (sW sPrev sVis sLink sTbl sNxt sWb sP0 sP1 sBv sPv sBvv tWp tA0 tA1 tWp2 a10 b10 : Slot)
      (mask imm sent : UInt64) (contPc endPc backPc : UInt32),
      st + 13 < slice.size → fn.entry.toNat ≤ contPc.toNat →
      contPc.toNat - fn.entry.toNat + 3 < slice.size →
      backPc.toNat = fn.entry.toNat + st → fn.entry.toNat ≤ endPc.toNat →
      matchIndLinkPrefix slice st =
        some (sW, sVis, sLink, sNxt, sWb, sP0, sP1, sBv, tWp, mask, tA0, tA1, tWp2) →
      slice[st + 10]? = some (.addM sPv a10 b10 0xffffffffffffffff) →
      slice[st + 11]? = some (.ld1 sBvv sPv 255) →
      slice[st + 12]? = some (.jeqI sBvv imm contPc) → indCommArg? a10 b10 sBv = some sTbl →
      slice[contPc.toNat - fn.entry.toNat]? = some (.jeqI sNxt sent endPc) →
      slice[contPc.toNat - fn.entry.toNat + 1]? = some (.mov sPrev sW) →
      slice[contPc.toNat - fn.entry.toNat + 2]? = some (.mov sW sNxt) →
      slice[contPc.toNat - fn.entry.toNat + 3]? = some (.jmp backPc) →
      indLinkD1Cond fn.numSlots.toNat slice.size (endPc.toNat - fn.entry.toNat)
        (liveIn.getD (st + 13) #[]) (liveIn.getD (endPc.toNat - fn.entry.toNat) #[])
        sW sPrev sVis sLink sTbl sNxt sWb sP0 sP1 sBv sPv sBvv tWp tA0 tA1 = true →
      d = { sW, sPrev, sVis, sLink, sTbl, sNxt, sWb, sP0, sP1,
            sBv? := some sBv, sPv? := some sPv, sBvv? := some sBvv, sSkip? := none,
            mask, imm, sent, isTopTested := false, headerOff := st, breakOff := st + 13,
            endOff := endPc.toNat - fn.entry.toNat } → R) : R := by
  unfold checkIndLink32U8D1At at h; refine ind_dite_elim h fun hst13 h =>
    indB1 h fun pref hpref h => ?_
  rcases pref with ⟨sW, sVis, sLink, sNxt, sWb, sP0, sP1, sBv, tWp, mask, tA0, tA1, tWp2⟩
  refine indB3 h fun sPv a10 b10 hs10 h => indB2 h fun sBvv sPv' hs11 h =>
    indB3 h fun sBvv' imm contPc hs12 h => indB1 h fun sTbl hmTbl h =>
    ind_dite_elim h fun hTailC h => ind_dite_elim h fun hCont3 h =>
    indB3 h fun sNxtC sent endPc hc0 h => indB2 h fun sPrev sWm1 hc1 h =>
    indB2 h fun sWm2 sNxtM hc2 h => indB1 h fun backPc hc3 h =>
    ind_dite_elim h fun hContR h => ?_
  obtain ⟨hcond, hdEq⟩ := ind_ite_some h
  let r4 := iband_l hContR; let r3 := iband_l r4; let r2 := iband_l r3; let r1 := iband_l r2
  have is11 := indM_ld1_eq hs11; rw [ibeq_0 (iband_l (iband_l hTailC))] at is11
  have is12 := indM_jeqI_eq hs12; rw [ibeq_r (iband_l hTailC)] at is12
  have ic0 := indM_jeqI_eq hc0; rw [ibeq_0 (iband_l r1)] at ic0
  have ic1 := indM_mov_eq hc1; rw [ibeq_r r1] at ic1
  have ic2 := indM_mov_eq hc2; rw [ibeq_r r2, ibeq_r r3] at ic2
  exact k sW sPrev sVis sLink sTbl sNxt sWb sP0 sP1 sBv sPv sBvv tWp tA0 tA1 tWp2 a10 b10
    mask imm sent contPc endPc backPc hst13 (idec_r hTailC) hCont3 (ibeq_r r4) (idec_r hContR)
    hpref (indM_addM_eq hs10) is11 is12 hmTbl ic0 ic1 ic2 (indM_jmp_eq hc3) hcond hdEq.symm
public abbrev indLinkD2Cond (ns sliceSz breakOff : Nat) (bLive eLive : Array Bool)
    (sW sPrev sVis sLink sTbl sSkip sNxt sWb sP0 sP1 tWp tA0 tA1 tBv tBvv : Slot) : Bool :=
  let outs : List Slot := [sW, sPrev, sVis, sNxt, sWb, sP0, sP1]
  let invs : List Slot := [sLink, sTbl, sSkip]; let tmps : List Slot := [tWp, tA0, tA1, tBv, tBvv]
  let deadTmp (t : Slot) : Bool :=
    outs.contains t || (!(bLive.getD t.toNat false) && !(eLive.getD t.toNat false))
  (breakOff < sliceSz && bLive.size == ns && eLive.size == ns) &&
  (outs.all (·.toNat < ns) && invs.all (·.toNat < ns) && tmps.all (·.toNat < ns)) &&
  (indSlotsAllDistinct outs &&
   invs.all (fun v => indSlotNotIn v outs && indSlotNotIn v tmps) &&
   indSlotNotIn tWp outs && indSlotNotIn tA0 [sW, sPrev, sVis, tWp, sP0] &&
   indSlotNotIn tA1 [sW, sPrev, sVis, tWp, sP0, sNxt, sP1] &&
   indSlotNotIn tBv outs && indSlotNotIn tBvv outs) &&
  (tmps.all deadTmp && !(eLive.getD sNxt.toNat false) && !(eLive.getD sWb.toNat false) &&
   !(eLive.getD sP0.toNat false) && !(eLive.getD sP1.toNat false))
/-- Recognize Mode D Form D2 (`link32_u8_skip` top-tested, `kitten_flip_literal`). -/
def checkIndLink32U8D2At (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndLink32U8Desc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if st + 1 < slice.size then
    indM_jneI slice[st]? >>= fun (sWh, sent, bodyPc) =>
    if e ≤ bodyPc.toNat then
      let bt := bodyPc.toNat - e
      if bt + 15 < slice.size then
        matchIndLinkPrefix slice bt >>= fun
          (sW, sVis, sLink, sNxt, sWb, sP0, sP1, tBv, tWp, mask, tA0, tA1, _) =>
        indM_jeq slice[bt + 10]? >>= fun (a10, b10, breakPc1) =>
        indM_ld1x0 slice[bt + 11]? >>= fun (tBvv, sTbl, tBv11) =>
        indM_jneI slice[bt + 12]? >>= fun (tBvv', imm, breakPc2) =>
        indM_mov slice[bt + 13]? >>= fun (sPrev, sWm1) =>
        indM_mov slice[bt + 14]? >>= fun (sWm2, sNxtM) =>
        indM_jmp slice[bt + 15]? >>= fun backPc => indCommArg? a10 b10 tBv >>= fun sSkip =>
        if sWh == sW && tBv11 == tBv && tBvv' == tBvv && breakPc2 == breakPc1 &&
            sWm1 == sW && sWm2 == sW && sNxtM == sNxt &&
            backPc.toNat == e + st && e ≤ breakPc1.toNat then
          let breakOff := breakPc1.toNat - e; let endOff := st + 1
          if indLinkD2Cond ns slice.size breakOff (liveIn.getD breakOff #[])
              (liveIn.getD endOff #[]) sW sPrev sVis sLink sTbl sSkip sNxt sWb sP0 sP1
              tWp tA0 tA1 tBv tBvv then
            some { sW, sPrev, sVis, sLink, sTbl, sNxt, sWb, sP0, sP1,
                   sBv? := none, sPv? := none, sBvv? := none, sSkip? := some sSkip,
                   mask, imm, sent, isTopTested := true, headerOff := st, breakOff, endOff }
          else none
        else none
      else none
    else none
  else none
public theorem checkIndLink32U8D2At_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndLink32U8Desc} {R : Prop}
    (h : checkIndLink32U8D2At fn slice liveIn st = some d)
    (k : ∀ (sW sPrev sVis sLink sTbl sSkip sNxt sWb sP0 sP1
      tWp tA0 tA1 tWp2 tBv tBvv a10 b10 : Slot)
      (mask imm sent : UInt64) (bodyPc breakPc1 backPc : UInt32),
      st + 1 < slice.size → fn.entry.toNat ≤ bodyPc.toNat →
      bodyPc.toNat - fn.entry.toNat + 15 < slice.size →
      backPc.toNat = fn.entry.toNat + st → fn.entry.toNat ≤ breakPc1.toNat →
      slice[st]? = some (.jneI sW sent bodyPc) →
      matchIndLinkPrefix slice (bodyPc.toNat - fn.entry.toNat) =
        some (sW, sVis, sLink, sNxt, sWb, sP0, sP1, tBv, tWp, mask, tA0, tA1, tWp2) →
      slice[bodyPc.toNat - fn.entry.toNat + 10]? = some (.jeq a10 b10 breakPc1) →
      slice[bodyPc.toNat - fn.entry.toNat + 11]? = some (.ld1x tBvv sTbl tBv 0 255) →
      slice[bodyPc.toNat - fn.entry.toNat + 12]? = some (.jneI tBvv imm breakPc1) →
      slice[bodyPc.toNat - fn.entry.toNat + 13]? = some (.mov sPrev sW) →
      slice[bodyPc.toNat - fn.entry.toNat + 14]? = some (.mov sW sNxt) →
      slice[bodyPc.toNat - fn.entry.toNat + 15]? = some (.jmp backPc) →
      indCommArg? a10 b10 tBv = some sSkip →
      indLinkD2Cond fn.numSlots.toNat slice.size (breakPc1.toNat - fn.entry.toNat)
        (liveIn.getD (breakPc1.toNat - fn.entry.toNat) #[]) (liveIn.getD (st + 1) #[])
        sW sPrev sVis sLink sTbl sSkip sNxt sWb sP0 sP1 tWp tA0 tA1 tBv tBvv = true →
      d = { sW, sPrev, sVis, sLink, sTbl, sNxt, sWb, sP0, sP1,
            sBv? := none, sPv? := none, sBvv? := none, sSkip? := some sSkip,
            mask, imm, sent, isTopTested := true, headerOff := st,
            breakOff := breakPc1.toNat - fn.entry.toNat, endOff := st + 1 } → R) : R := by
  unfold checkIndLink32U8D2At at h; refine ind_dite_elim h fun hst1 h =>
    indB3 h fun sWh sent bodyPc hsHdr h => ind_dite_elim h fun hBodyLe h =>
    ind_dite_elim h fun hBt15 h => indB1 h fun pref hpref h => ?_
  rcases pref with ⟨sW, sVis, sLink, sNxt, sWb, sP0, sP1, tBv, tWp, mask, tA0, tA1, tWp2⟩
  refine indB3 h fun a10 b10 breakPc1 hb10 h => indB3 h fun tBvv sTbl tBv11 hb11 h =>
    indB3 h fun tBvv' imm breakPc2 hb12 h => indB2 h fun sPrev sWm1 hb13 h =>
    indB2 h fun sWm2 sNxtM hb14 h => indB1 h fun backPc hb15 h =>
    indB1 h fun sSkip hmSkip h => ind_dite_elim h fun hRegs h => ?_
  obtain ⟨hcond, hdEq⟩ := ind_ite_some h
  let r7 := iband_l hRegs; let r6 := iband_l r7; let r5 := iband_l r6; let r4 := iband_l r5
  let r3 := iband_l r4; let r2 := iband_l r3; let r1 := iband_l r2
  have isHdr := indM_jneI_eq hsHdr; rw [ibeq_0 (iband_l r1)] at isHdr
  have ib11 := indM_ld1x0_eq hb11; rw [ibeq_r r1] at ib11
  have ib12 := indM_jneI_eq hb12; rw [ibeq_r r2, ibeq_r r3] at ib12
  have ib13 := indM_mov_eq hb13; rw [ibeq_r r4] at ib13
  have ib14 := indM_mov_eq hb14; rw [ibeq_r r5, ibeq_r r6] at ib14
  exact k sW sPrev sVis sLink sTbl sSkip sNxt sWb sP0 sP1 tWp tA0 tA1 tWp2 tBv tBvv a10 b10
    mask imm sent bodyPc breakPc1 backPc hst1 hBodyLe hBt15 (ibeq_r r7) (idec_r hRegs) isHdr hpref
    (indM_jeq_eq hb10) ib11 ib12 ib13 ib14 (indM_jmp_eq hb15) hmSkip hcond hdEq.symm
private abbrev indWatchCountDisj (sIdx sLim sBase sCnt t0 t1 t2 t3 t4 : Slot) : Bool :=
  let core := [sIdx, sLim, sBase, sCnt]
  sIdx != sLim && sIdx != sBase && sIdx != sCnt && sLim != sBase && sLim != sCnt && sBase != sCnt &&
  indSlotNotIn t0 core && indSlotNotIn t1 core && indSlotNotIn t2 core && indSlotNotIn t3 core &&
  t3 != t2 && t4 != t2 && t4 != t3 && t4 != sLim && t4 != sBase && t4 != sCnt
private abbrev indWatchCountDead (eLive : Array Bool) (sIdx t0 t1 t2 t3 t4 : Slot) : Bool :=
  !(eLive.getD t0.toNat false) && !(eLive.getD t1.toNat false) &&
  !(eLive.getD t2.toNat false) && !(eLive.getD t3.toNat false) &&
  (t4 == sIdx || !(eLive.getD t4.toNat false))
/-- Recognize Mode C2 (`watchCount`): stride-1/2 tagged watch counter. -/
def checkIndWatchCountAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndWatchCountDesc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 8 ≥ slice.size then none
  else
    indM_ld4x 0 slice[st]? >>= fun (t0, sBase, sIdx) =>
    indM_andI slice[st + 1]? >>= fun (t1, t0', maskBit) =>
    indM_cmpI 1 slice[st + 2]? >>= fun (t2, t1', imm2, _) =>
    indM_addI64 1 slice[st + 3]? >>= fun (t3, sIdx3) =>
    indM_addI64 2 slice[st + 4]? >>= fun (t4, sIdx4) =>
    indM_select slice[st + 5]? >>= fun (sIdx5, t2', t3', t4') =>
    indM_addI1 slice[st + 6]? >>= fun (sCnt, sCnt6, maskCnt) =>
    indM_jult slice[st + 7]? >>= fun (sIdx7, sLim, backPc) =>
    let exitOff := st + 8; let eLive := liveIn.getD exitOff #[]
    let regsOk := t0' == t0 && t1' == t1 && imm2 == 0 && t2' == t2 && t3' == t3 && t4' == t4 &&
      sIdx3 == sIdx && sIdx4 == sIdx && sIdx5 == sIdx && sIdx7 == sIdx && sCnt6 == sCnt &&
      (maskCnt == 0xffffffff || maskCnt == 0xffffffffffffffff) &&
      backPc.toNat == e + st && eLive.size == ns
    if regsOk && [sIdx, sLim, sBase, sCnt, t0, t1, t2, t3, t4].all (·.toNat < ns) &&
        indWatchCountDisj sIdx sLim sBase sCnt t0 t1 t2 t3 t4 &&
        indWatchCountDead eLive sIdx t0 t1 t2 t3 t4 then
      some { sIdx, sLim, sBase, sCnt, maskBit, maskCnt, headerOff := st, exitOff }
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
  unfold checkIndWatchCountAt at h; obtain ⟨hpreF, h⟩ := ind_ite_none h
  have hst8 : st + 8 < slice.size :=
    Nat.lt_of_not_ge (of_decide_eq_false (Bool.or_eq_false_iff.mp hpreF).2)
  refine indB3 h fun t0 sBase sIdx h0 h => indB3 h fun t1 t0' maskBit h1 h =>
    indB4 h fun t2 t1' imm2 sh h2 h => indB2 h fun t3 sIdx3 h3 h =>
    indB2 h fun t4 sIdx4 h4 h => indB4 h fun sIdx5 t2' t3' t4' h5 h =>
    indB3 h fun sCnt sCnt6 maskCnt h6 h => indB3 h fun sIdx7 sLim backPc h7 hcond => ?_
  dsimp only at hcond; obtain ⟨hok, hwcEq⟩ := ind_ite_some hcond; subst hwcEq
  let cDead := iband_l hok; let cDisj := iband_l cDead; let r13 := iband_l cDisj
  let r12 := iband_l r13; let r11 := iband_l r12; let r10 := iband_l r11
  let r9 := iband_l r10; let r8 := iband_l r9; let r7 := iband_l r8; let r6 := iband_l r7
  let r5 := iband_l r6; let r4 := iband_l r5; let r3 := iband_l r4; let r2 := iband_l r3
  let r1 := iband_l r2; let r0 := iband_l r1
  have is1 := indM_andI_eq h1; rw [ibeq_0 r0] at is1
  have is2 := indM_cmpI_eq h2; rw [ibeq_r r1, ibeq_r r2] at is2
  have is3 := indM_addI64_eq h3; rw [ibeq_r r6] at is3
  have is4 := indM_addI64_eq h4; rw [ibeq_r r7] at is4
  have is5 := indM_select_eq h5; rw [ibeq_r r8, ibeq_r r3, ibeq_r r4, ibeq_r r5] at is5
  have is6 := indM_addI1_eq h6; rw [ibeq_r r10] at is6
  have is7 := indM_jult_eq h7; rw [ibeq_r r9] at is7
  exact ⟨t0, t1, t2, t3, t4, sh, backPc, rfl, rfl, hst8, ibeq_r r12, ibeq_r r13,
    indM_ld4x_eq h0, is1, is2, is3, is4, is5, is6, is7, iband_r cDisj, iband_r cDead, iband_r hok⟩
private abbrev indWatchSkipDead (lLive bLive eLive : Array Bool)
    (sW0 sCref sBlk sVptr sBv : Slot) : Bool :=
  !(lLive.getD sBlk.toNat false) && !(lLive.getD sVptr.toNat false) &&
  !(lLive.getD sBv.toNat false) && !(bLive.getD sW0.toNat false) &&
  !(bLive.getD sCref.toNat false) && !(eLive.getD sW0.toNat false) &&
  !(eLive.getD sCref.toNat false) && !(eLive.getD sBlk.toNat false) &&
  !(eLive.getD sVptr.toNat false) && !(eLive.getD sBv.toNat false)
/-- Recognize Mode B3 (`watchSkip`, `kl`-anchored): blocker-satisfied binary & large watch
compactor, firing only once watch #0 is already satisfied. -/
def checkIndWatchSkipAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (kl : Nat) : Option IndWatchSkipDesc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || kl + 4 ≥ slice.size then none
  else
    indM_st4x 0 slice[kl]? >>= fun (sW0k, sWstkk, sQ) =>
    indM_st4x 4 slice[kl + 1]? >>= fun (sCrefk, sWstkk2, sQk2) =>
    indM_addI64 2 slice[kl + 2]? >>= fun (sQkd, sQks) =>
    indM_jult slice[kl + 3]? >>= fun (sPk, sEnd, backPcK) =>
    indM_jmp slice[kl + 4]? >>= fun endPcK =>
    if e ≤ backPcK.toNat && e ≤ endPcK.toNat &&
        backPcK.toNat - e + 5 < slice.size && endPcK.toNat - e < slice.size then
      let st := backPcK.toNat - e; let endOff := endPcK.toNat - e
      indM_ld4x 0 slice[st]? >>= fun (sW0, sWstk, sP) =>
      indM_jtst slice[st + 1]? >>= fun (sW0_1, binMask, binPc) =>
      indM_ld4x 4 slice[st + 2]? >>= fun (sCref, sWstk2, sP2) =>
      indM_addI64 2 slice[st + 3]? >>= fun (sP3d, sP3s) =>
      indM_jvgt slice[st + 4]? >>= fun (sVals, sW0_4, klPc) =>
      if e ≤ binPc.toNat && klPc.toNat == e + kl && binPc.toNat - e + 7 < slice.size then
        let bin := binPc.toNat - e
        indM_addI64 1 slice[bin]? >>= fun (sPbd, sPbs) =>
        indM_andI slice[bin + 1]? >>= fun (sBlk, sW0b, litMask) =>
        indM_addM slice[bin + 2]? >>= fun (sVptr, a2, b2) =>
        indM_ld1 slice[bin + 3]? >>= fun (sBv, sVptr3) =>
        indM_st4x 0 slice[bin + 4]? >>= fun (sW0b4, sWstkb, sQb) =>
        indM_addI64 1 slice[bin + 5]? >>= fun (sQbd, sQbs) =>
        indM_jsgt8 slice[bin + 6]? >>= fun (sBv6, blPc) =>
        indCommArg? a2 b2 sBlk >>= fun sValsB =>
        if e ≤ blPc.toNat && blPc.toNat - e + 1 < slice.size then
          let bl := blPc.toNat - e; let largeUnsatOff := st + 5; let binUnsatOff := bin + 7
          indM_jult slice[bl]? >>= fun (sPbl, sEndBl, backPcBl) =>
          indM_jmp slice[bl + 1]? >>= fun endPcBl =>
          let allSlots : List Slot := [sP, sQ, sEnd, sWstk, sVals, sW0, sCref, sBlk, sVptr, sBv]
          let lLive := liveIn.getD largeUnsatOff #[]; let bLive := liveIn.getD binUnsatOff #[]
          let eLive := liveIn.getD endOff #[]
          let klOk := sWstkk2 == sWstkk && sQk2 == sQ && sQkd == sQ && sQks == sQ
          let stOk := sW0_1 == sW0 && sWstk2 == sWstk && sP2 == sP && sP3d == sP &&
            sP3s == sP && sW0_4 == sW0
          let binOk := sPbs == sPbd && sVptr3 == sVptr && sW0b4 == sW0b &&
            sQbd == sQb && sQbs == sQb && sBv6 == sBv
          let regsOk := klOk && stOk && binOk &&
            sW0k == sW0 && sWstkk == sWstk && sCrefk == sCref && sPk == sP &&
            sPbd == sP && sW0b == sW0 && sValsB == sVals && sWstkb == sWstk && sQb == sQ &&
            sPbl == sP && sEndBl == sEnd && backPcBl == backPcK && endPcBl == endPcK &&
            lLive.size == ns && bLive.size == ns && eLive.size == ns
          let boundsOk := allSlots.all (·.toNat < ns) && indSlotsAllDistinct allSlots
          if regsOk && boundsOk && indWatchSkipDead lLive bLive eLive sW0 sCref sBlk sVptr sBv then
            some { sP, sQ, sEnd, sWstk, sVals, sW0, sCref, sBlk, sVptr, sBv,
                   binMask, litMask, headerOff := kl, largeUnsatOff, binUnsatOff, endOff }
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
  unfold checkIndWatchSkipAt at h; obtain ⟨hpreF, h⟩ := ind_ite_none h
  have hkl4 : kl + 4 < slice.size :=
    Nat.lt_of_not_ge (of_decide_eq_false (Bool.or_eq_false_iff.mp hpreF).2)
  refine indB3 h fun sW0k sWstkk sQ hk0 h => indB3 h fun sCrefk sWstkk2 sQk2 hk1 h =>
    indB2 h fun sQkd sQks hk2 h => indB3 h fun sPk sEnd backPcK hk3 h =>
    indB1 h fun endPcK hk4 h => ind_dite_elim h fun hStC h => ?_
  have hBackLe := idec_0 (iband_l (iband_l (iband_l hStC)))
  have hEndLe := idec_r (iband_l (iband_l hStC))
  have hStLt := idec_r (iband_l hStC)
  refine indB3 h fun sW0 sWstk sP hs0 h => indB3 h fun sW0_1 binMask binPc hs1 h =>
    indB3 h fun sCref sWstk2 sP2 hs2 h => indB2 h fun sP3d sP3s hs3 h =>
    indB3 h fun sVals sW0_4 klPc hs4 h => ind_dite_elim h fun hBinC h => ?_
  have hBinLe := idec_0 (iband_l (iband_l hBinC))
  have hKlEq := ibeq_r (iband_l hBinC); have hBinLt := idec_r hBinC
  refine indB2 h fun sPbd sPbs hb0 h => indB3 h fun sBlk sW0b litMask hb1 h =>
    indB3 h fun sVptr a2 b2 hb2 h => indB2 h fun sBv sVptr3 hb3 h =>
    indB3 h fun sW0b4 sWstkb sQb hb4 h => indB2 h fun sQbd sQbs hb5 h =>
    indB2 h fun sBv6 blPc hb6 h => indB1 h fun sValsB hcomm h =>
    ind_dite_elim h fun hBlC h => ?_
  have hBlLe := idec_0 (iband_l hBlC); have hBlLt := idec_r hBlC
  refine indB3 h fun sPbl sEndBl backPcBl hbl0 h => indB1 h fun endPcBl hbl1 hcond => ?_
  dsimp only at hcond; obtain ⟨hok, hwsEq⟩ := ind_ite_some hcond; subst hwsEq
  let cBD := iband_l hok; let hRegs := iband_l cBD; let hBD := iband_r cBD
  let g17 := iband_l hRegs; let g16 := iband_l g17; let g15 := iband_l g16
  let g14 := iband_l g15; let g13 := iband_l g14; let g12 := iband_l g13
  let g11 := iband_l g12; let g10 := iband_l g11; let g9 := iband_l g10
  let g8 := iband_l g9; let g7 := iband_l g8; let g6 := iband_l g7
  let g5 := iband_l g6; let g4 := iband_l g5; let g3 := iband_l g4
  let g2 := iband_l g3; let g1 := iband_l g2; let eKl := iband_l g1
  let eSt := iband_r g1; let eBin := iband_r g2
  let k2a := iband_l eKl; let k1a := iband_l k2a
  let t4 := iband_l eSt; let t3 := iband_l t4; let t2 := iband_l t3; let t1 := iband_l t2
  let bn4 := iband_l eBin; let bn3 := iband_l bn4; let bn2 := iband_l bn3; let bn1 := iband_l bn2
  have s1 := indM_jtst_eq hs1; rw [ibeq_0 (iband_l t1)] at s1
  have s2 := indM_ld4x_eq hs2; rw [ibeq_r t1, ibeq_r t2] at s2
  have s3 := indM_addI64_eq hs3; rw [ibeq_r t3, ibeq_r t4] at s3
  have s4 := indM_jvgt_eq hs4; rw [ibeq_r eSt] at s4
  have ik0 := indM_st4x_eq hk0; rw [ibeq_r g3, ibeq_r g4] at ik0
  have ik1 := indM_st4x_eq hk1; rw [ibeq_r g5, ibeq_0 (iband_l k1a), ibeq_r g4, ibeq_r k1a] at ik1
  have k2 := indM_addI64_eq hk2; rw [ibeq_r k2a, ibeq_r eKl] at k2
  have k3 := indM_jult_eq hk3; rw [ibeq_r g6] at k3
  have u0 := indM_addI64_eq hb0; rw [ibeq_0 (iband_l bn1), ibeq_r g7] at u0
  have u1 := indM_andI_eq hb1; rw [ibeq_r g8] at u1
  have ib3 := indM_ld1_eq hb3; rw [ibeq_r bn1] at ib3
  have ib4 := indM_st4x_eq hb4; rw [ibeq_r bn2, ibeq_r g8, ibeq_r g10, ibeq_r g11] at ib4
  have ib5 := indM_addI64_eq hb5; rw [ibeq_r bn3, ibeq_r bn4, ibeq_r g11] at ib5
  have ib6 := indM_jsgt8_eq hb6; rw [ibeq_r eBin] at ib6; rw [ibeq_r g9] at hcomm
  have ibl0 := indM_jult_eq hbl0; rw [ibeq_r g12, ibeq_r g13] at ibl0
  have ibl1 := indM_jmp_eq hbl1; rw [ibeq_r g15] at ibl1
  exact ⟨_, _, _, binPc, klPc, blPc, backPcK, endPcK, backPcBl, a2, b2, rfl, rfl, rfl,
    hStLt, hkl4, hBinLt, hBlLt, (Nat.add_sub_of_le hBinLe).symm, hKlEq,
    (Nat.add_sub_of_le hBlLe).symm, (Nat.add_sub_of_le hBackLe).symm,
    (congrArg UInt32.toNat (ibeq_r g14)).trans (Nat.add_sub_of_le hBackLe).symm,
    (Nat.add_sub_of_le hEndLe).symm, indM_ld4x_eq hs0, s1, s2, s3, s4, ik0, ik1, k2, k3,
    indM_jmp_eq hk4, u0, u1, indM_addM_eq hb2, ib3, ib4, ib5, ib6, ibl0, ibl1,
    hcomm, iband_l hBD, iband_r hBD, ibeq_r g16, ibeq_r g17,
    ibeq_r hRegs, iband_r hok⟩
end
@[expose] public section
/-- Recognize Mode D (`link32_u8_skip`): D1 (`kitten_propagate`) & D2 (`kitten_flip_literal`). -/
def checkIndLink32U8At (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndLink32U8Desc :=
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else match checkIndLink32U8D1At fn slice liveIn st with
    | some d => some d | none => checkIndLink32U8D2At fn slice liveIn st
/-- Unified decidable recognizer for all `IndirectScanKernel` modes at offset `st`. -/
def checkIndirectScanAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndirectScanDesc :=
  match checkIndU32U8At fn slice liveIn st with
  | some d => some (.u32U8 d)
  | none => match checkIndU32U8FormA3At fn slice liveIn st with
    | some d => some (.u32U8 d)
    | none => match checkIndI32AbsScanAt fn slice liveIn st with
      | some d => some (.i32AbsScan d)
      | none => match checkIndI32AbsClearAt fn slice liveIn st with
        | some d => some (.i32AbsClear d)
        | none => match checkIndU32U32CountAt fn slice liveIn st with
          | some d => some (.u32U32Count d)
          | none => match checkIndLink32U8At fn slice liveIn st with
            | some d => some (.link32U8 d)
            | none => match checkIndWatchCountAt fn slice liveIn st with
              | some wc => some (.u32U32Count (IndU32U32CountDesc.ofWatchCount wc))
              | none => match checkIndWatchSkipAt fn slice liveIn st with
                | some ws => some (.i32AbsScan (IndI32AbsScanDesc.ofWatchSkip ws))
                | none => match checkIndExtAt fn slice liveIn st with
                  | some e => some (.i32AbsClear (IndI32AbsClearDesc.ofExt e))
                  | none => none
end
/-- Fast linear filter for functions that can contain an `IndirectScanKernel`. -/
@[inline] public def isIndirectScanSeedInstr : Instr → Bool
  | .ld4 .. | .ld4x .. => true | _ => false
@[expose] public section
/-! ## 5. Zero-Allocation Pure-`USize` CPS `IndirectScanKernel` Helpers -/
@[inline] def indSlotByteOkU (hiSz sU : USize) : Bool := sU * 8 + 7 < hiSz
public theorem indSlotByteOkU_iff {hi : ByteArray} {s : Slot} (hhi : hi.size < USize.size) :
    indSlotByteOkU hi.usize s.toUSize = true ↔ s.toNat * 8 + 7 < hi.size := by
  unfold indSlotByteOkU
  have hsLt := s.toNat_lt; have husz : 2 ^ 32 ≤ USize.size := USize.le_size
  have hsU : s.toUSize.toNat = s.toNat := by simp
  have hadd : (s.toUSize * 8 + 7).toNat = s.toNat * 8 + 7 := by
    have h8 : (8 : USize).toNat = 8 := by
      change (USize.ofNat 8).toNat = 8; rw [USize.toNat_ofNat', ← USize.size_eq_two_pow]
      exact Nat.mod_eq_of_lt (by omega)
    have h7 : (7 : USize).toNat = 7 := by
      change (USize.ofNat 7).toNat = 7; rw [USize.toNat_ofNat', ← USize.size_eq_two_pow]
      exact Nat.mod_eq_of_lt (by omega)
    have hm : (s.toUSize * 8).toNat = s.toNat * 8 := by
      rw [USize.toNat_mul, h8, hsU, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
    rw [USize.toNat_add, h7, hm, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  have hhiU : hi.usize.toNat = hi.size := by
    rw [ByteArray.usize, USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt hhi]
  rw [decide_eq_true_iff, USize.lt_iff_toNat_lt, hadd, hhiU]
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
    kFail hi' mem' h = indLinOutDispatch o kOk kFail := by subst h; rfl
@[always_inline] def withIndSlotU {α : Type} (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (s : Slot) (onFail : (¬ s.toNat * 8 + 7 < hi.size) → α)
    (k : (v : UInt64) → (hs : s.toNat * 8 + 7 < hi.size) → v = Frame.get hi s hs hhi → α) : α :=
  if hU : indSlotByteOkU hi.usize s.toUSize then
    let hs := (indSlotByteOkU_iff hhi).mp hU; k (Frame.get hi s hs hhi) hs rfl
  else onFail (fun h => hU ((indSlotByteOkU_iff hhi).mpr h))
public theorem withIndSlotU_eq {α : Type} {hi : ByteArray} {hhi : hi.size < USize.size}
    {s : Slot} {x : α} {onFail : (¬ s.toNat * 8 + 7 < hi.size) → α}
    {k : (v : UInt64) → (hs : s.toNat * 8 + 7 < hi.size) → v = Frame.get hi s hs hhi → α}
    (hF : ∀ h, onFail h = x) (hT : ∀ v hs hv, k v hs hv = x) :
    withIndSlotU hi hhi s onFail k = x := by unfold withIndSlotU; split; exact hT _ _ _; exact hF _
public theorem ind_u32_sub1_eq {f : UInt32} (h0 : ¬ (f == 0) = true) :
    f.toNat = (f - 1).toNat + 1 := by
  have hne : f ≠ 0 := fun h => h0 (by simp [h])
  have hpos : 0 < f.toNat := Nat.pos_of_ne_zero fun hz => hne (UInt32.toNat.inj hz)
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by change 1 ≤ f.toNat; omega))]
  change f.toNat = f.toNat - 1 + 1; omega
public theorem indSetSz_get_self {sz : Nat} {hlim : sz < USize.size} {hi : ByteArray}
    {hsz : hi.size = sz} {s : Slot} {v : UInt64} {hs : s.toNat * 8 + 7 < sz}
    {hs' : Frame.SlotOk (indSetSz sz hlim hi hsz s v hs).1 s}
    {hlim' : (indSetSz sz hlim hi hsz s v hs).1.size < USize.size} :
    Frame.get (indSetSz sz hlim hi hsz s v hs).1 s hs' hlim' = v := by
  dsimp only [indSetSz]; unfold Frame.get Frame.set Frame.slotGet Frame.slotSet ld8 st8
  exact ByteArray.ugetUInt64LE_usetUInt64LE_self hi (Frame.slotOff s) v _
public theorem indSetSz_get_other {sz : Nat} {hlim : sz < USize.size} {hi : ByteArray}
    {hsz : hi.size = sz} {s1 s2 : Slot} {v : UInt64} (hne : s1 ≠ s2)
    {hs1 : s1.toNat * 8 + 7 < sz} {hs2 : s2.toNat * 8 + 7 < sz}
    {hs2' : Frame.SlotOk (indSetSz sz hlim hi hsz s1 v hs1).1 s2}
    {hlim' : (indSetSz sz hlim hi hsz s1 v hs1).1.size < USize.size} :
    Frame.get (indSetSz sz hlim hi hsz s1 v hs1).1 s2 hs2' hlim' =
      Frame.get hi s2 (by unfold Frame.SlotOk; rw [hsz]; exact hs2) (by rw [hsz]; exact hlim) := by
  dsimp only [indSetSz]; unfold Frame.get Frame.set Frame.slotGet Frame.slotSet ld8 st8
  rw [ByteArray.ugetUInt64LE_eq_bytes, ByteArray.ugetUInt64LE_eq_bytes]
  have h1 := Frame.slotOff_toNat s1; have h2 := Frame.slotOff_toNat s2
  have hneN : s1.toNat ≠ s2.toNat := fun h => hne (UInt16.toNat.inj h)
  have hst : (Frame.slotOff s1).toNat + 8 ≤ hi.size := by omega
  have hb (k : Nat) (hk : k < 8) (h' : (Frame.slotOff s2).toNat + k < _) :
      (hi.usetUInt64LE (Frame.slotOff s1) v hst)[(Frame.slotOff s2).toNat + k]'h' =
        hi[(Frame.slotOff s2).toNat + k]'(by omega) := by
    rw [ByteArray.getElem_usetUInt64LE]; split; omega; rfl
  have h0 (h' : (Frame.slotOff s2).toNat < _) :
      (hi.usetUInt64LE (Frame.slotOff s1) v hst)[(Frame.slotOff s2).toNat]'h' =
        hi[(Frame.slotOff s2).toNat]'(by omega) := by
    rw [ByteArray.getElem_usetUInt64LE]; split; omega; rfl
  rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega), hb 5 (by omega),
    hb 6 (by omega), hb 7 (by omega)]
public theorem ind_vis_add_ne {vis0 : UInt64} {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 65536) :
    vis0 + UInt64.ofNat k ≠ vis0 := by
  intro heq; have h := congrArg UInt64.toNat heq; have hv := vis0.toNat_lt
  have hkN : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, hkN] at h; by_cases hlt : vis0.toNat + k < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
public theorem ind_u64_add1_dec {i lim : UInt64} (hnw : i < 0xffffffffffffffff)
    (hlt : i + 1 < lim) : lim.toNat - (i + 1).toNat < lim.toNat - i.toNat := by
  have _ : i.toNat < (0xffffffffffffffff : UInt64).toNat := hnw
  have _ : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have _ : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have _ : (i + 1).toNat < lim.toNat := hlt; omega
end
public section
def indU32U8IdxFast (idx32 hasOff : Bool) (cmpKind : UInt8)
    (arr tbl off lim imm sz : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64) (i : UInt64) : UInt64 :=
  let a4 := indU32Addr arr (if hasOff then off + i else i)
  if h4 : indAddr4Ok sz a4 then
    let cand := ld4 mem a4.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz; let a1 := tbl + cand
    if h1 : indAddr1Ok sz a1 then
      if indU8Hit cmpKind imm (ld1 mem a1.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))) then i
      else if hnw : (if idx32 then i < 0xffffffff else i < 0xffffffffffffffff) then
        if i + 1 < lim then
          indU32U8IdxFast idx32 hasOff cmpKind arr tbl off lim imm sz mem hsz hszEq (i + 1)
        else i + 1
      else 0xffffffffffffffff
    else 0xffffffffffffffff
  else 0xffffffffffffffff
termination_by lim.toNat - i.toNat
decreasing_by
  have hno : i.toNat + 1 < 2 ^ 64 := by
    cases idx32 <;> simp only [Bool.false_eq_true] at hnw
    (· have : i.toNat < 0xffffffffffffffff := hnw; omega); have : i.toNat < 0xffffffff := hnw; omega
  have _ : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt hno
  have _ : (i + 1).toNat < lim.toNat := by assumption
  omega
@[expose] def IndU32U8IdxSpec (idx32 hasOff : Bool) (cmpKind : UInt8)
    (arr tbl off lim imm sz : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64) (i iF : UInt64) : Prop :=
  let aF := indU32Addr arr (if hasOff then off + iF else iF)
  let aL := indU32Addr arr (if hasOff then off + (lim - 1) else lim - 1)
  (iF < lim → indAddr4Ok sz aF = true) ∧
  (iF < lim → ∀ (h4 : indAddr4Ok sz aF = true),
    indAddr1Ok sz (tbl + ld4 mem aF.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz) = true) ∧
  (iF < lim → ∀ (h4 : indAddr4Ok sz aF = true)
    (h1 : indAddr1Ok sz (tbl + ld4 mem aF.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz) = true),
    let cand := ld4 mem aF.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz
    let v := ld1 mem (tbl + cand).toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
    indU32U8Core idx32 hasOff cmpKind arr tbl off lim imm mem hsz i = some (true, iF, cand, v)) ∧
  (iF = lim → indAddr4Ok sz aL = true) ∧
  (iF = lim → ∀ (h4 : indAddr4Ok sz aL = true),
    indAddr1Ok sz (tbl + ld4 mem aL.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz) = true) ∧
  (iF = lim → ∀ (h4 : indAddr4Ok sz aL = true)
    (h1 : indAddr1Ok sz (tbl + ld4 mem aL.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz) = true),
    let cand := ld4 mem aL.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz
    let v := ld1 mem (tbl + cand).toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
    indU32U8Core idx32 hasOff cmpKind arr tbl off lim imm mem hsz i = some (false, lim, cand, v)) ∧
  (¬ iF < lim → iF ≠ lim → indU32U8Core idx32 hasOff cmpKind arr tbl off lim imm mem hsz i = none)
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
  have mkFail (hN : indU32U8Core idx32 hasOff cmpKind arr tbl off lim imm mem hsz i = none) :
      IndU32U8IdxSpec idx32 hasOff cmpKind arr tbl off lim imm sz mem hsz hszEq i
        0xffffffffffffffff :=
    ⟨fun h => absurd h hmaxNotLt, fun h => absurd h hmaxNotLt, fun h => absurd h hmaxNotLt,
     fun h => absurd h hmaxNe, fun h => absurd h hmaxNe, fun h => absurd h hmaxNe, fun _ _ => hN⟩
  rw [indU32U8IdxFast]; dsimp only
  by_cases h4 : indAddr4Ok sz (indU32Addr arr (if hasOff then off + i else i)) = true; rotate_left
  · rw [dite_eq_right h4]; exact mkFail (by rw [indU32U8Core, dite_eq_right (hszEq ▸ h4)])
  rw [dite_eq_left h4]
  by_cases h1 : indAddr1Ok sz (tbl + ld4 mem (indU32Addr arr
      (if hasOff then off + i else i)).toUSize
      (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz) = true; rotate_left
  · rw [dite_eq_right h1]
    exact mkFail (by rw [indU32U8Core, dite_eq_left (hszEq ▸ h4), dite_eq_right (hszEq ▸ h1)])
  rw [dite_eq_left h1]
  by_cases hhit : indU8Hit cmpKind imm (ld1 mem (tbl + ld4 mem
      (indU32Addr arr (if hasOff then off + i else i)).toUSize
      (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz).toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))) = true
  · rw [ite_eq_left hhit]
    have hiNe : i ≠ lim := fun h => by have : i.toNat < lim.toNat := hlti; rw [h] at this; omega
    refine ⟨fun _ => h4, fun _ _ => h1, fun _ _ _ => ?_, fun h => absurd h hiNe,
      fun h => absurd h hiNe, fun h => absurd h hiNe, fun h => absurd hlti h⟩
    rw [indU32U8Core, dite_eq_left (hszEq ▸ h4), dite_eq_left (hszEq ▸ h1), ite_eq_left hhit]
  rw [ite_eq_right hhit]
  by_cases hnw : (if idx32 then i < 0xffffffff else i < 0xffffffffffffffff); rotate_left
  · rw [dite_eq_right hnw]
    exact mkFail (by rw [indU32U8Core, dite_eq_left (hszEq ▸ h4), dite_eq_left (hszEq ▸ h1),
      ite_eq_right hhit, dite_eq_right hnw])
  rw [dite_eq_left hnw]
  have hno : i.toNat + 1 < 2 ^ 64 := by
    have : i.toNat < lim.toNat := hlti; have : lim.toNat < 0xffffffffffffffff := hlimMax; omega
  have hstep : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  by_cases hlt : i + 1 < lim
  · rw [ite_eq_left hlt]
    have hrec := indU32U8IdxFast_spec idx32 hasOff cmpKind arr tbl off lim imm sz mem hsz hszEq
      (i + 1) hlt hlimMax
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
        change 1 ≤ lim.toNat; omega))]; change lim.toNat - 1 = i.toNat; omega)
    rw [hi1Eq]; have hnotLt : ¬ (lim < lim) := Nat.lt_irrefl _
    refine ⟨fun h => absurd h hnotLt, fun h => absurd h hnotLt, fun h => absurd h hnotLt,
      fun _ => hsub ▸ h4, fun _ _ => hsub ▸ h1, fun _ _ _ => ?_, fun _ hne => absurd rfl hne⟩
    rw [indU32U8Core, dite_eq_left (hszEq ▸ h4), dite_eq_left (hszEq ▸ h1),
      ite_eq_right hhit, dite_eq_left hnw, dite_eq_right hlt, hi1Eq]; simp only [hsub]
termination_by lim.toNat - i.toNat
decreasing_by
  have _ : i.toNat < lim.toNat := hlti; have _ : (i + 1).toNat < lim.toNat := hlt
  have _ : lim.toNat < (0xffffffffffffffff : UInt64).toNat := hlimMax
  have _ : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  omega
end
end LeanQbe.T.FastInterp
