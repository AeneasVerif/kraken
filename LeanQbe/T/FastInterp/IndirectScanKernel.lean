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
import LeanQbe.T.FastInterp.KernelMatchKit

/-! # Generic Pure-Lean Indirect Table-Scan Kernels (`LeanQbe.T.FastInterp.IndirectScanKernel`)
Standalone M1-clean generic stdlib indirect-indexed scan kernels (`subop = 6`). -/
namespace LeanQbe.T.FastInterp
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
local macro "kmL" : term => `(km_and_eq_true_left)
local macro "kmR" : term => `(km_and_eq_true_right)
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
end
public theorem ind_u64_add1_dec {i lim : UInt64} (hnw : i < 0xffffffffffffffff)
    (hlt : i + 1 < lim) : lim.toNat - (i + 1).toNat < lim.toNat - i.toNat := by
  have _ : i.toNat < (0xffffffffffffffff : UInt64).toNat := hnw
  have _ : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have _ : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have _ : (i + 1).toNat < lim.toNat := hlt; omega
private theorem ind_u64_add1_dec_idx32 {idx32 : Bool} {i lim : UInt64}
    (hnw : if idx32 then i < 0xffffffff else i < 0xffffffffffffffff) (hlt : i + 1 < lim) :
    lim.toNat - (i + 1).toNat < lim.toNat - i.toNat :=
  match idx32, hnw with
  | false, hnw => ind_u64_add1_dec hnw hlt
  | true, hnw => ind_u64_add1_dec (UInt64.lt_trans hnw (by decide)) hlt
private theorem ind_u64_add4_toNat {q pEnd : UInt64} (hlt : q < pEnd)
    (hmod : (pEnd.toNat - q.toNat) % 4 = 0) : (q + 4).toNat = q.toNat + 4 := by
  have hltN : q.toNat < pEnd.toNat := hlt; have hltP := pEnd.toNat_lt
  rw [UInt64.toNat_add, show (4 : UInt64).toNat = 4 from rfl]
  exact Nat.mod_eq_of_lt (by omega)
private theorem ind_u64_add4_dec {q pEnd : UInt64} (hlt : q < pEnd)
    (hmod : (pEnd.toNat - q.toNat) % 4 = 0) :
    pEnd.toNat - (q + 4).toNat < pEnd.toNat - q.toNat := by
  have hltN : q.toNat < pEnd.toNat := hlt
  rw [ind_u64_add4_toNat hlt hmod]; omega
private theorem ind_bool_ite_true {c t : Bool} (h : (if c then t else false) = true) :
    c = true ∧ t = true := by
  cases c with | false => cases h | true => exact ⟨rfl, h⟩
private theorem ind_u64_add12_dec {base lim i : UInt64} {memSize : Nat} {c : Bool}
    (hsz : memSize < USize.size) (hfit : base.toNat + lim.toNat * 4 ≤ memSize) (hlt : i < lim) :
    lim.toNat - (if c then i + 1 else i + 2).toNat < lim.toNat - i.toNat := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le; have hltN : i.toNat < lim.toNat := hlt
  cases c
  · have h2 : (i + 2).toNat = i.toNat + 2 := by
      rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl]; exact Nat.mod_eq_of_lt (by omega)
    change lim.toNat - (i + 2).toNat < lim.toNat - i.toNat; omega
  · have h1 : (i + 1).toNat = i.toNat + 1 := ind_u64_add1_toNat hlt
    change lim.toNat - (i + 1).toNat < lim.toNat - i.toNat; omega
@[expose] public section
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
decreasing_by exact ind_u64_add1_dec_idx32 hnw _hlt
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
decreasing_by exact ind_u64_add4_dec hlt hmod
def indAbsClearSafe (pEnd vb q : UInt64) (mem : ByteArray) : Prop :=
  ∃ (p0 : UInt64) (mem0 : ByteArray) (hsz0 : mem0.size < USize.size)
    (hend0 : pEnd.toNat ≤ mem0.size) (hmod0 : (pEnd.toNat - q.toNat) % 4 = 0),
    p0 ≤ q ∧ mem.size = mem0.size ∧
    indAbsClearCheck p0 pEnd vb mem0 hsz0 hend0 q hmod0 = true ∧
    ∀ k (hk : k < mem.size) (hk0 : k < mem0.size), q.toNat ≤ k → k < pEnd.toNat →
      mem[k]'hk = mem0[k]'hk0
private theorem indAbsClearLd4Eq {pEnd q : UInt64} {mem mem0 : ByteArray}
    (hsz : mem.size < USize.size) (hsz0 : mem0.size < USize.size) (hend0 : pEnd.toNat ≤ mem0.size)
    (hszEq : mem.size = mem0.size) (hlt : q < pEnd) (hmod : (pEnd.toNat - q.toNat) % 4 = 0)
    (hq4 : q.toUSize.toNat + 3 < mem.size) (hagree : ∀ k (hk : k < mem.size) (hk0 : k < mem0.size),
      q.toNat ≤ k → k < pEnd.toNat → mem[k]'hk = mem0[k]'hk0) :
    ld4 mem q.toUSize hq4 hsz = ld4 mem0 q.toUSize (hszEq ▸ hq4) hsz0 := by
  have hltN : q.toNat < pEnd.toNat := hlt
  have hqUsz : q.toUSize.toNat = q.toNat := by
    rw [UInt64.toNat_toUSize, ← USize.size_eq_two_pow,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_lt_of_le hltN hend0) hsz0)]
  have hq3 : q.toNat + 3 < pEnd.toNat := by omega
  have hb (j : Nat) (hj : j ≤ 3) :
      mem[q.toUSize.toNat + j]'(Nat.lt_of_le_of_lt (Nat.add_le_add_left hj _) hq4) =
      mem0[q.toUSize.toNat + j]'(hszEq ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_left hj _) hq4) :=
    hagree _ _ _ (hqUsz ▸ Nat.le_add_right _ _)
      (hqUsz ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_left hj _) hq3)
  have hb0 := hb 0 (by decide); simp only [Nat.add_zero] at hb0
  dsimp only [ld4]; congr 1
  rw [ByteArray.ugetUInt32LE_eq_bytes, ByteArray.ugetUInt32LE_eq_bytes,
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
  unfold indAbsClearCheck at hchk; rw [dite_eq_left hlt] at hchk
  obtain ⟨hcond, _⟩ := ind_bool_ite_true hchk
  unfold indAddr1Ok; rw [hszEq, hld]; exact kmL hcond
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
  unfold indAbsClearCheck at hchk; rw [dite_eq_left hlt] at hchk
  obtain ⟨hcond, hchk'⟩ := ind_bool_ite_true hchk
  have hstepN := ind_u64_add4_toNat hlt hmod
  have hltN : q.toNat < pEnd.toNat := hlt; have hp0qN : p0.toNat ≤ q.toNat := hp0q
  let pa := vb + ((indSext32 (ld4 mem q.toUSize hq4 hsz) ^^^
    indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz))) -
    indAshr63 (indSext32 (ld4 mem q.toUSize hq4 hsz)))
  let mem1 := st1 mem pa.toUSize 0 (indAddr1Ok_lt hsz h1)
  have hsz1 : mem1.size = mem.size := Array.size_uset (indAddr1Ok_lt hsz h1)
  have hpaLt : pa.toUSize.toNat < mem.size := indAddr1Ok_lt hsz h1
  have hpaUsz : pa.toUSize.toNat = pa.toNat := by
    have hltNat : pa.toNat < mem.size :=
      ind_memSize_toUInt64_toNat hsz ▸ (of_decide_eq_true (show decide (pa < _) = true from h1))
    rw [UInt64.toNat_toUSize, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (Nat.lt_trans hltNat hsz)]
  have hdisj : pa.toNat < p0.toNat ∨ pEnd.toNat ≤ pa.toNat := by
    have hdj := kmR hcond; simp only [Bool.or_eq_true, decide_eq_true_eq] at hdj
    dsimp only [pa]; rw [hld]; exact hdj
  refine ⟨p0, mem0, hsz0, hend0, by omega, UInt64.le_iff_toNat_le.mpr (by omega),
    hsz1.trans hszEq, hchk', fun k hk hk0 hklo hkhi => ?_⟩
  have hkm : k < mem.size := hsz1 ▸ hk
  have hne : pa.toUSize.toNat ≠ k := fun heq => by
    rw [hpaUsz] at heq; subst heq
    rcases hdisj with h | h
    · exact Nat.not_lt_of_ge (by omega) h
    · exact Nat.not_lt_of_ge h hkhi
  refine (?_ : mem1[k]'hk = mem[k]'hkm).trans (hagree k hkm hk0 (by omega) hkhi)
  dsimp only [mem1, st1]
  change (mem.data.set pa.toUSize.toNat 0 hpaLt)[k]'(by rw [Array.size_set]; exact hkm) =
    mem.data[k]'hkm; exact Array.getElem_set_ne hpaLt hkm hne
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
decreasing_by exact ind_u64_add4_dec hlt hmod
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
decreasing_by all_goals exact ind_u64_add1_dec hnw _hlt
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
            let hsBv : ∀ s, d.sBv? = some s → s.toNat * 8 + 7 < sz := fun _ hs =>
              of_decide_eq_true ((congrArg (indSlotOptOk sz) hs).symm.trans
                ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hOpt).1).1)
            let hsPv : ∀ s, d.sPv? = some s → s.toNat * 8 + 7 < sz := fun _ hs =>
              of_decide_eq_true ((congrArg (indSlotOptOk sz) hs).symm.trans
                ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hOpt).1).2)
            let hsBvv : ∀ s, d.sBvv? = some s → s.toNat * 8 + 7 < sz := fun _ hs =>
              of_decide_eq_true ((congrArg (indSlotOptOk sz) hs).symm.trans
                ((Bool.and_eq_true _ _).mp hOpt).2)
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
private theorem indWatchAddr4_toNat {memSize : Nat} {base lim x : UInt64}
    (hfit : base.toNat + lim.toNat * 4 ≤ memSize) (hsz : memSize < USize.size)
    (hx : x.toNat ≤ lim.toNat) : (indU32Addr base x).toUSize.toNat = base.toNat + x.toNat * 4 := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hshl : (x <<< 2).toNat = x.toNat * 4 := by
    rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hle : base.toNat + x.toNat * 4 ≤ memSize := by omega
  have hlt64 : base.toNat + x.toNat * 4 < 2 ^ 64 := by omega
  unfold indU32Addr
  rw [UInt64.toNat_toUSize, UInt64.toNat_add, hshl, Nat.mod_eq_of_lt hlt64,
    ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hsz)]
public theorem indWatchAddr4_ok {memSize : Nat} {base lim i : UInt64}
    (hfit : base.toNat + lim.toNat * 4 ≤ memSize) (hsz : memSize < USize.size) (hlt : i < lim) :
    (indU32Addr base i).toUSize.toNat + 3 < memSize := by
  have hltN : i.toNat < lim.toNat := hlt
  rw [indWatchAddr4_toNat hfit hsz (Nat.le_of_lt hltN)]; omega
public theorem indWatchCopy_fits {memSize : Nat} {wstk p0 q0 pEnd endV : UInt64}
    (hsz : memSize < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ memSize)
    (hq : q0 ≤ p0) (hp : p0 ≤ pEnd) (he : pEnd ≤ endV) :
    (indU32Addr wstk q0).toUSize.toNat + (pEnd - p0).toUSize.toNat * 4 ≤ memSize ∧
    (indU32Addr wstk p0).toUSize.toNat + (pEnd - p0).toUSize.toNat * 4 ≤ memSize := by
  have hqN : q0.toNat ≤ p0.toNat := hq; have hpN : p0.toNat ≤ pEnd.toNat := hp
  have heN : pEnd.toNat ≤ endV.toNat := he
  have hsubU : (pEnd - p0).toUSize.toNat = pEnd.toNat - p0.toNat := by
    rw [UInt64.toNat_toUSize, UInt64.toNat_sub_of_le _ _ hp, ← USize.size_eq_two_pow]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hsubU, indWatchAddr4_toNat hfit hsz (Nat.le_trans hqN (Nat.le_trans hpN heN)),
    indWatchAddr4_toNat hfit hsz (Nat.le_trans hpN heN)]; omega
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
decreasing_by exact ind_u64_add12_dec hsz hfit hlt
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
  · exact ind_u64_add12_dec (c := true) hsz hfit hlt
  · exact ind_u64_add12_dec (c := false) hsz hfit hlt
/-- Phase-2 forward in-place `u32` compaction loop (`rem` words from `srcOff` to `dstOff`). -/
def indWatchCopyLoop (dstOff srcOff rem : USize) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfitD : dstOff.toNat + rem.toNat * 4 ≤ mem.size)
    (hfitS : srcOff.toNat + rem.toNat * 4 ≤ mem.size) : ByteArray :=
  if h0 : rem == 0 then mem
  else
    have hpos : 0 < rem.toNat := Nat.pos_of_ne_zero fun hz => h0 (by
      rw [beq_iff_eq, ← @USize.ofNat_toNat rem, hz]; rfl)
    have hmul : 4 ≤ rem.toNat * 4 := Nat.le_mul_of_pos_left 4 hpos
    have hsrc4 : srcOff.toNat + 4 ≤ mem.size := Nat.le_trans (Nat.add_le_add_left hmul _) hfitS
    have hdst4 : dstOff.toNat + 4 ≤ mem.size := Nat.le_trans (Nat.add_le_add_left hmul _) hfitD
    let v := ld4 mem srcOff (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hsrc4) hsz
    let mem' := st4 mem dstOff v (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hdst4) hsz
    have hms : mem'.size = mem.size := by unfold mem' st4; exact ByteArray.size_usetUInt32LE ..
    have h4 : (4 : USize).toNat = 4 := by
      rw [show (4 : USize) = USize.ofNat 4 from rfl, USize.toNat_ofNat', ← USize.size_eq_two_pow,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) USize.le_size)]
    have h1 : (1 : USize).toNat = 1 := by
      rw [show (1 : USize) = USize.ofNat 1 from rfl, USize.toNat_ofNat', ← USize.size_eq_two_pow,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) USize.le_size)]
    have hsub : (rem - 1).toNat = rem.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (h1.symm ▸ hpos)), h1]
    have hstepMul : 4 + (rem.toNat - 1) * 4 = rem.toNat * 4 := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.add_sub_of_le hmul]
    have haddD : (dstOff + 4).toNat = dstOff.toNat + 4 := by
      rw [USize.toNat_add, h4, ← USize.size_eq_two_pow,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hdst4 hsz)]
    have haddS : (srcOff + 4).toNat = srcOff.toNat + 4 := by
      rw [USize.toNat_add, h4, ← USize.size_eq_two_pow,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hsrc4 hsz)]
    indWatchCopyLoop (dstOff + 4) (srcOff + 4) (rem - 1) mem' (hms ▸ hsz)
      (by rw [haddD, hsub, hms, Nat.add_assoc, hstepMul]; exact hfitD)
      (by rw [haddS, hsub, hms, Nat.add_assoc, hstepMul]; exact hfitS)
termination_by rem.toNat
decreasing_by exact hsub.symm ▸ Nat.sub_lt hpos (by decide)
/-- Bounds helper for `kl`-anchored `watchSkip` (`q0 < p0`, `q0 + 1 < p0`, `p0 ≤ endV`). -/
public theorem indWatchKl_bounds {wstk p0 q0 endV : UInt64} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hq0 : q0 < p0) (hq1 : q0 + 1 < p0) (hpE : p0 ≤ endV) :
    q0 < endV ∧ q0 + 1 < endV ∧ q0 + 2 ≤ p0 := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hq0N : q0.toNat < p0.toNat := hq0; have hq1N : (q0 + 1).toNat < p0.toNat := hq1
  have hpEN : p0.toNat ≤ endV.toNat := hpE
  have h1 : (q0 + 1).toNat = q0.toNat + 1 := ind_u64_add1_toNat hq0
  have h2 : (q0 + 2).toNat = q0.toNat + 2 := by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hq0N hpEN),
    UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hq1N hpEN),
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
        have hrg' : (q0 < p0 && q0 + 1 < p0 && p0 ≤ endV && wstk ≤ mem.size.toUInt64 &&
            endV ≤ ((mem.size.toUInt64 - wstk) >>> 2)) = true := hszEq ▸ hrg
        have hr4 := ((Bool.and_eq_true _ _).mp hrg').1
        have hr3 := ((Bool.and_eq_true _ _).mp hr4).1
        have hr2 := ((Bool.and_eq_true _ _).mp hr3).1
        have hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size :=
          indWatchRange4_fit hsz
            ((Bool.and_eq_true _ _).mpr ⟨((Bool.and_eq_true _ _).mp hr4).2,
              ((Bool.and_eq_true _ _).mp hrg').2⟩)
        have hklB := indWatchKl_bounds hsz hfit
          (of_decide_eq_true ((Bool.and_eq_true _ _).mp hr2).1)
          (of_decide_eq_true ((Bool.and_eq_true _ _).mp hr2).2)
          (of_decide_eq_true ((Bool.and_eq_true _ _).mp hr3).2)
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
                    (of_decide_eq_true ((Bool.and_eq_true _ _).mp
                      ((Bool.and_eq_true _ _).mp hcp).1).2)
                    (of_decide_eq_true ((Bool.and_eq_true _ _).mp hcp).2)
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
                  (UInt64.le_of_lt (of_decide_eq_true ((Bool.and_eq_true _ _).mp hcp).2))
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

private theorem fb_dite2 {p1 p2 : Prop} [Decidable p1] [Decidable p2]
    {hi0 mem0 hi' mem' : ByteArray} {t : p1 → p2 → KernelLinOut Nat}
    (h : (if h1 : p1 then if h2 : p2 then t h1 h2 else .fallback hi0 mem0
          else .fallback hi0 mem0) = .fallback hi' mem')
    (ht : ∀ h1 h2, t h1 h2 = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0) :
    hi' = hi0 ∧ mem' = mem0 :=
  execInd_fallback_ite h fun h1 h => execInd_fallback_ite h fun h2 h => ht h1 h2 h
private theorem fb_dite6 {p1 p2 p3 p4 p5 p6 : Prop} [Decidable p1] [Decidable p2] [Decidable p3]
    [Decidable p4] [Decidable p5] [Decidable p6] {hi0 mem0 hi' mem' : ByteArray}
    {t : p1 → p2 → p3 → p4 → p5 → p6 → KernelLinOut Nat}
    (h : (if h1 : p1 then if h2 : p2 then if h3 : p3 then if h4 : p4 then if h5 : p5 then
          if h6 : p6 then t h1 h2 h3 h4 h5 h6 else .fallback hi0 mem0 else .fallback hi0 mem0
          else .fallback hi0 mem0 else .fallback hi0 mem0 else .fallback hi0 mem0
          else .fallback hi0 mem0) = .fallback hi' mem')
    (ht : ∀ h1 h2 h3 h4 h5 h6, t h1 h2 h3 h4 h5 h6 = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0) :
    hi' = hi0 ∧ mem' = mem0 :=
  fb_dite2 h fun h1 h2 h => fb_dite2 h fun h3 h4 h => fb_dite2 h fun h5 h6 h =>
    ht h1 h2 h3 h4 h5 h6 h
private theorem fb_dite11 {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} [Decidable p1] [Decidable p2]
    [Decidable p3] [Decidable p4] [Decidable p5] [Decidable p6] [Decidable p7] [Decidable p8]
    [Decidable p9] [Decidable p10] [Decidable p11] {hi0 mem0 hi' mem' : ByteArray}
    {t : p1 → p2 → p3 → p4 → p5 → p6 → p7 → p8 → p9 → p10 → p11 → KernelLinOut Nat}
    (h : (if h1 : p1 then if h2 : p2 then if h3 : p3 then if h4 : p4 then if h5 : p5 then
          if h6 : p6 then if h7 : p7 then if h8 : p8 then if h9 : p9 then if h10 : p10 then
          if h11 : p11 then t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 else .fallback hi0 mem0
          else .fallback hi0 mem0 else .fallback hi0 mem0 else .fallback hi0 mem0
          else .fallback hi0 mem0 else .fallback hi0 mem0 else .fallback hi0 mem0
          else .fallback hi0 mem0 else .fallback hi0 mem0 else .fallback hi0 mem0
          else .fallback hi0 mem0) = .fallback hi' mem')
    (ht : ∀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11,
      t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 = .fallback hi' mem' → hi' = hi0 ∧ mem' = mem0) :
    hi' = hi0 ∧ mem' = mem0 :=
  fb_dite6 h fun h1 h2 h3 h4 h5 h6 h => fb_dite2 h fun h7 h8 h => fb_dite2 h fun h9 h10 h =>
    execInd_fallback_ite h fun h11 h => ht h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h
public theorem execIndirectScanHi_fallback_eq {desc : IndirectScanDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (h : execIndirectScanHi desc hi mem hhi = .fallback hi' mem') : hi' = hi ∧ mem' = mem := by
  unfold execIndirectScanHi at h; cases desc with
  | u32U8 d =>
    dsimp (config := { zeta := false }) only at h; unfold execIndU32U8Hi at h
    refine fb_dite6 h fun hsM hsI hsL hsA hsT _ h => ?_
    revert h
    generalize (match d.sOff? with
      | none => some 0
      | some sO => if hO : sO.toNat * 8 + 7 < hi.size then some (Frame.get hi sO hO hhi)
                   else none) = o
    cases o with
    | none => intro h; cases h; exact ⟨rfl, rfl⟩
    | some off =>
      intro h; dsimp only at h; revert h
      generalize indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind (Frame.get hi d.sArr hsA hhi)
          (Frame.get hi d.sTbl hsT hhi) off (Frame.get hi d.sLim hsL hhi) d.imm mem hsM
          (Frame.get hi d.sIdx hsI hhi) = res
      cases res with
      | none => intro h; cases h; exact ⟨rfl, rfl⟩
      | some p =>
        rcases p with ⟨_, _, _, _⟩; intro h; dsimp (config := { zeta := false }) only at h
        cases hv : d.sVal? with
        | none => rw [hv] at h; cases h
        | some _ => rw [hv] at h; exact execInd_fallback_ite h fun _ h => by cases h
  | i32AbsScan d =>
    dsimp only at h; cases hw : d.watchSkip? with
    | some ws =>
      rw [hw] at h; dsimp (config := { zeta := false }) only at h; unfold execIndWatchSkipHi at h
      refine fb_dite11 h fun _ _ _ _ _ _ _ _ _ _ _ h => execInd_fallback_ite h fun _ h =>
        ind_dite_fb h (fun _ h => ind_dite_fb h
          (fun _ h => ind_ite_fb h (fun h => execInd_fallback_ite h fun _ h => by cases h)
            (fun h => execInd_fallback_ite h fun _ h => by cases h))
          (fun _ h => ind_ite_ok_ne_fb h fun _ h => by cases h; exact ⟨rfl, rfl⟩))
          (fun _ h => by cases h)
    | none =>
      rw [hw] at h; dsimp (config := { zeta := false }) only at h; unfold execIndI32AbsScanHi at h
      refine fb_dite6 h fun hsM hsP hsV hsL32 _ _ h => fb_dite2 h fun _ _ h => ?_
      revert h
      generalize (match d.sUnit? with
        | none => some none
        | some sU => if hU : sU.toNat * 8 + 7 < hi.size then some (some (Frame.get hi sU hU hhi))
                     else none) = uo
      cases uo with
      | none => intro h; cases h; exact ⟨rfl, rfl⟩
      | some unit? =>
        intro h; dsimp only at h; revert h
        generalize indI32AbsScanCore (Frame.get hi d.sVb hsV hhi) unit? mem hsM 65536
            (Frame.get hi d.sP hsP hhi) (Frame.get hi d.sLit32 hsL32 hhi) = res
        cases res with
        | none => intro h; cases h; exact ⟨rfl, rfl⟩
        | some p =>
          rcases p with ⟨ex, _, _, _, _, _, _⟩; intro h
          dsimp (config := { zeta := false }) only at h; cases ex <;> cases h
  | i32AbsClear d =>
    dsimp only at h; cases he : d.ext? with
    | some e => rw [he] at h; exact execIndExtHi_fallback_eq h
    | none =>
      rw [he] at h; dsimp (config := { zeta := false }) only at h; unfold execIndI32AbsClearHi at h
      exact fb_dite2 h fun _ _ h => fb_dite2 h fun _ _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => by cases h
  | u32U32Count d =>
    dsimp only at h; cases hw : d.watchCount? with
    | some _ =>
      rw [hw] at h; dsimp (config := { zeta := false }) only at h; unfold execIndWatchCountHi at h
      exact fb_dite2 h fun _ _ h => fb_dite2 h fun _ _ h => execInd_fallback_ite h fun _ h =>
        execInd_fallback_ite h fun _ h => by cases h
    | none =>
      rw [hw] at h; dsimp (config := { zeta := false }) only at h; unfold execIndU32U32CountHi at h
      refine fb_dite6 h fun hsM hsI hsL hsB1 hsO1 hsBd h =>
        fb_dite2 h fun hsB2 hsO2 h => execInd_fallback_ite h fun hsAc h => ?_
      dsimp only at h; revert h
      generalize indU32U32CountCore (Frame.get hi d.sBase1 hsB1 hhi) (Frame.get hi d.sOff1 hsO1 hhi)
          (Frame.get hi d.sBound hsBd hhi) (Frame.get hi d.sBase2 hsB2 hhi)
          (Frame.get hi d.sOff2 hsO2 hhi) d.imm d.maskAcc (Frame.get hi d.sLim hsL hhi) mem hsM
          (Frame.get hi d.sIdx hsI hhi) (Frame.get hi d.sAcc hsAc hhi) = res
      cases res with
      | none => intro h; cases h; exact ⟨rfl, rfl⟩
      | some p => rcases p with ⟨_, _, _⟩; intro h; cases h
  | link32U8 d =>
    dsimp (config := { zeta := false }) only at h; unfold execIndLink32U8Hi at h
    refine fb_dite6 h fun hsM hsW hsPr hsVi hsLk hsTb h => fb_dite2 h fun _ _ h =>
      fb_dite2 h fun _ _ h => ?_
    revert h
    generalize (match d.sSkip? with
      | none => some none
      | some sSk => if hSk : sSk.toNat * 8 + 7 < hi.size then some (some (Frame.get hi sSk hSk hhi))
                    else none) = so
    cases so with
    | none => intro h; cases h; exact ⟨rfl, rfl⟩
    | some skip? =>
      intro h; dsimp only at h; revert h
      generalize indLink32U8Core d.isTopTested (Frame.get hi d.sLink hsLk hhi)
          (Frame.get hi d.sTbl hsTb hhi) d.mask d.imm d.sent skip? mem hsM 65536
          (Frame.get hi d.sW hsW hhi) (Frame.get hi d.sPrev hsPr hhi)
          (Frame.get hi d.sVis hsVi hhi) = res
      cases res with
      | none => intro h; cases h; exact ⟨rfl, rfl⟩
      | some p =>
        intro h; exact ind_ite_ok_ne_fb h fun _ h => execInd_fallback_ite h fun _ h => by cases h
/-! ## 3. Decidable Structural Pattern Recognizers -/
public section
private theorem ind_dite_elim {Q : Prop} [Decidable Q] {α} {t : Q → Option α}
    {y : α} {R : Prop} (h : dite Q t (fun _ => none) = some y)
    (k : ∀ hq : Q, t hq = some y → R) : R := by
  by_cases hq : Q; (· rw [dite_eq_left hq] at h; exact k hq h); rw [dite_eq_right hq] at h; cases h
private theorem idec_0 {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem iba2 {a b : Bool} {R : Prop} (h : (a && b) = true) (k : a = true → b = true → R) :
    R := let ⟨ha, hb⟩ := (Bool.and_eq_true a b).mp h; k ha hb
private theorem iba3 {a b c : Bool} {R : Prop} (h : (a && b && c) = true)
    (k : a = true → b = true → c = true → R) : R :=
  iba2 h fun h1 hc => iba2 h1 fun ha hb => k ha hb hc
private theorem iba4 {a b c d : Bool} {R : Prop} (h : (a && b && c && d) = true)
    (k : a = true → b = true → c = true → d = true → R) : R :=
  iba2 h fun h1 hd => iba3 h1 fun ha hb hc => k ha hb hc hd
private theorem iba5 {a b c d e : Bool} {R : Prop} (h : (a && b && c && d && e) = true)
    (k : a = true → b = true → c = true → d = true → e = true → R) : R :=
  iba2 h fun h1 he => iba4 h1 fun ha hb hc hd => k ha hb hc hd he
private theorem iba6 {a b c d e f : Bool} {R : Prop} (h : (a && b && c && d && e && f) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → R) : R :=
  iba2 h fun h1 hf => iba5 h1 fun ha hb hc hd he => k ha hb hc hd he hf
private theorem iba7 {a b c d e f g : Bool} {R : Prop}
    (h : (a && b && c && d && e && f && g) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → g = true → R) : R :=
  iba2 h fun h1 hg => iba6 h1 fun ha hb hc hd he hf => k ha hb hc hd he hf hg
private theorem iba8 {a b c d e f g j : Bool} {R : Prop}
    (h : (a && b && c && d && e && f && g && j) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → g = true →
      j = true → R) : R :=
  iba2 h fun h1 hj => iba7 h1 fun ha hb hc hd he hf hg => k ha hb hc hd he hf hg hj
private theorem iba9 {a b c d e f g j m : Bool} {R : Prop}
    (h : (a && b && c && d && e && f && g && j && m) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → g = true →
      j = true → m = true → R) : R :=
  iba2 h fun h1 hm => iba8 h1 fun ha hb hc hd he hf hg hj => k ha hb hc hd he hf hg hj hm
private theorem iba10 {a b c d e f g j m n : Bool} {R : Prop}
    (h : (a && b && c && d && e && f && g && j && m && n) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → g = true →
      j = true → m = true → n = true → R) : R :=
  iba2 h fun h1 hn => iba9 h1 fun ha hb hc hd he hf hg hj hm => k ha hb hc hd he hf hg hj hm hn
private theorem ijor {x y u v : Slot}
    (h : ((x == u && y == v) || (x == v && y == u)) = true) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rcases (Bool.or_eq_true _ _).mp h with h1 | h2
  · exact Or.inl ⟨beq_iff_eq.mp (kmL h1), km_beq_right h1⟩
  · exact Or.inr ⟨beq_iff_eq.mp (kmL h2), km_beq_right h2⟩
private abbrev OIns := Option Instr
private structure IndDec where
  tag : UInt8 := 0
  s0 : Slot := 0
  s1 : Slot := 0
  s2 : Slot := 0
  u0 : UInt64 := 0
  b0 : UInt8 := 0
  pc : UInt32 := 0
private def indDecNone : IndDec := {}
private def indDecRel (t : Nat) (d : IndDec) (o : OIns) : Prop :=
  match t with
  | 1 => o = some (.ld4x d.s0 d.s1 d.s2 0 0xffffffff)
  | 2 => o = some (.jvge d.s0 d.s1 d.pc) | 3 => o = some (.jvgt d.s0 d.s1 d.pc)
  | 4 => o = some (.jneI d.s0 d.u0 d.pc) | 5 => o = some (.jeqI d.s0 d.u0 d.pc)
  | 6 => o = some (.incjlt d.s0 d.s1 d.pc)
  | 7 => o = some (.ld1x d.s0 d.s1 d.s2 0 255) | 8 => o = some (.addI d.s0 d.s1 1 d.u0)
  | 9 => o = some (.addI d.s0 d.s1 2 0xffffffffffffffff)
  | 10 => o = some (.addI d.s0 d.s1 4 0xffffffffffffffff) | 11 => o = some (.jult d.s0 d.s1 d.pc)
  | 12 => o = some (.addM d.s0 d.s1 d.s2 0xffffffffffffffff) | 13 => o = some (.jeq d.s0 d.s1 d.pc)
  | 14 => o = some (.sext d.s0 d.s1 32 0xffffffffffffffff)
  | 15 => o = some (.ashrI d.s0 d.s1 63 0 0xffffffffffffffff) | 16 => o = some (.xor d.s0 d.s1 d.s2)
  | 17 => o = some (.ld1 d.s0 d.s1 255) | 18 => o = some (.subM d.s0 d.s1 d.s2 0xffffffffffffffff)
  | 19 => o = some (.cmpI 0 d.s0 d.s1 d.u0 d.b0) | 20 => o = some (.cmpI 1 d.s0 d.s1 0 d.b0)
  | 21 => o = some (.cmpI 6 d.s0 d.s1 0 0) | 22 => o = some (.jnz d.s0 d.pc)
  | 23 => o = some (.ld4 d.s0 d.s1 0xffffffff) | 24 => o = some (.movI d.s0 0)
  | 25 => o = some (.jne d.s0 d.s1 d.pc)
  | 26 => o = some (.shlI d.s0 d.s1 1 0xffffffff)
  | 27 => o = some (.shlI d.s0 d.s1 2 0xffffffffffffffff)
  | 28 => o = some (.andI d.s0 d.s1 d.u0) | 29 => o = some (.mov d.s0 d.s1)
  | 30 => o = some (.st4x d.s0 d.s1 d.s2 0) | 31 => o = some (.st4x d.s0 d.s1 d.s2 4)
  | 32 => o = some (.jmp d.pc) | 33 => o = some (.jtst d.s0 d.u0 d.pc)
  | 34 => o = some (.jsgt8 d.s0 d.pc) | _ => True
@[inline] private def indDecIf {o : OIns} (c : Bool) (d : IndDec)
    (ht : c = true → indDecRel d.tag.toNat d o) : { r : IndDec // indDecRel r.tag.toNat r o } :=
  if h : c = true then ⟨d, ht h⟩ else ⟨indDecNone, True.intro⟩
@[inline] private def indDecIf2 {o : OIns} (c1 c2 : Bool) (d1 d2 : IndDec)
    (h1 : c1 = true → indDecRel d1.tag.toNat d1 o)
    (h2 : c2 = true → indDecRel d2.tag.toNat d2 o) : { r : IndDec // indDecRel r.tag.toNat r o } :=
  if h : c1 = true then ⟨d1, h1 h⟩ else indDecIf c2 d2 h2
@[inline] private def indDecIf3 {o : OIns} (c1 c2 c3 : Bool) (d1 d2 d3 : IndDec)
    (h1 : c1 = true → indDecRel d1.tag.toNat d1 o)
    (h2 : c2 = true → indDecRel d2.tag.toNat d2 o)
    (h3 : c3 = true → indDecRel d3.tag.toNat d3 o) : { r : IndDec // indDecRel r.tag.toNat r o } :=
  if h : c1 = true then ⟨d1, h1 h⟩ else indDecIf2 c2 c3 d2 d3 h2 h3
private def indDecIns (ins : Instr) : { d : IndDec // indDecRel d.tag.toNat d (some ins) } :=
  match ins with
  | .ld4x d b i d' m => indDecIf (d' == 0 && m == 0xffffffff)
      { tag := 1, s0 := d, s1 := b, s2 := i }
      fun h => by rw [beq_iff_eq.mp (kmL h), km_beq_right h]; rfl
  | .jvge b i t => ⟨{ tag := 2, s0 := b, s1 := i, pc := t }, rfl⟩
  | .jvgt b i t => ⟨{ tag := 3, s0 := b, s1 := i, pc := t }, rfl⟩
  | .jneI a k t => ⟨{ tag := 4, s0 := a, u0 := k, pc := t }, rfl⟩
  | .jeqI a k t => ⟨{ tag := 5, s0 := a, u0 := k, pc := t }, rfl⟩
  | .incjlt i l t => ⟨{ tag := 6, s0 := i, s1 := l, pc := t }, rfl⟩
  | .ld1x d b i d' m => indDecIf (d' == 0 && m == 255) { tag := 7, s0 := d, s1 := b, s2 := i }
      fun h => by rw [beq_iff_eq.mp (kmL h), km_beq_right h]; rfl
  | .addI d a k m => indDecIf3 (k == 1) (k == 2 && m == 0xffffffffffffffff)
      (k == 4 && m == 0xffffffffffffffff)
      { tag := 8, s0 := d, s1 := a, u0 := m } { tag := 9, s0 := d, s1 := a }
      { tag := 10, s0 := d, s1 := a }
      (fun h => by rw [beq_iff_eq.mp h]; rfl)
      (fun h => by rw [beq_iff_eq.mp (kmL h), km_beq_right h]; rfl)
      (fun h => by rw [beq_iff_eq.mp (kmL h), km_beq_right h]; rfl)
  | .jult a b t => ⟨{ tag := 11, s0 := a, s1 := b, pc := t }, rfl⟩
  | .addM d a b m => indDecIf (m == 0xffffffffffffffff) { tag := 12, s0 := d, s1 := a, s2 := b }
      fun h => by rw [beq_iff_eq.mp h]; rfl
  | .jeq a b t => ⟨{ tag := 13, s0 := a, s1 := b, pc := t }, rfl⟩
  | .sext d a sh m => indDecIf (sh == 32 && m == 0xffffffffffffffff)
      { tag := 14, s0 := d, s1 := a }
      fun h => by rw [beq_iff_eq.mp (kmL h), km_beq_right h]; rfl
  | .ashrI d a s l m => indDecIf (s == 63 && l == 0 && m == 0xffffffffffffffff)
      { tag := 15, s0 := d, s1 := a }
      fun h => by rw [beq_iff_eq.mp (kmL (kmL h)), km_beq_right (kmL h), km_beq_right h]; rfl
  | .xor d a b => ⟨{ tag := 16, s0 := d, s1 := a, s2 := b }, rfl⟩
  | .ld1 d a m => indDecIf (m == 255) { tag := 17, s0 := d, s1 := a }
      fun h => by rw [beq_iff_eq.mp h]; rfl
  | .subM d a b m => indDecIf (m == 0xffffffffffffffff) { tag := 18, s0 := d, s1 := a, s2 := b }
      fun h => by rw [beq_iff_eq.mp h]; rfl
  | .cmpI o d a k s => indDecIf3 (o == 0) (o == 1 && k == 0) (o == 6 && k == 0 && s == 0)
      { tag := 19, s0 := d, s1 := a, u0 := k, b0 := s } { tag := 20, s0 := d, s1 := a, b0 := s }
      { tag := 21, s0 := d, s1 := a }
      (fun h => by rw [beq_iff_eq.mp h]; rfl)
      (fun h => by rw [beq_iff_eq.mp (kmL h), km_beq_right h]; rfl)
      (fun h => by rw [beq_iff_eq.mp (kmL (kmL h)), km_beq_right (kmL h), km_beq_right h]; rfl)
  | .jnz c t => ⟨{ tag := 22, s0 := c, pc := t }, rfl⟩
  | .ld4 d a m => indDecIf (m == 0xffffffff) { tag := 23, s0 := d, s1 := a }
      fun h => by rw [beq_iff_eq.mp h]; rfl
  | .movI d k => indDecIf (k == 0) { tag := 24, s0 := d }
      fun h => by rw [beq_iff_eq.mp h]; rfl
  | .jne a b t => ⟨{ tag := 25, s0 := a, s1 := b, pc := t }, rfl⟩
  | .shlI d a sh m => indDecIf2 (sh == 1 && m == 0xffffffff) (sh == 2 && m == 0xffffffffffffffff)
      { tag := 26, s0 := d, s1 := a } { tag := 27, s0 := d, s1 := a }
      (fun h => by rw [beq_iff_eq.mp (kmL h), km_beq_right h]; rfl)
      (fun h => by rw [beq_iff_eq.mp (kmL h), km_beq_right h]; rfl)
  | .andI d a m => ⟨{ tag := 28, s0 := d, s1 := a, u0 := m }, rfl⟩
  | .mov d a => ⟨{ tag := 29, s0 := d, s1 := a }, rfl⟩
  | .st4x v b i d' => indDecIf2 (d' == 0) (d' == 4)
      { tag := 30, s0 := v, s1 := b, s2 := i } { tag := 31, s0 := v, s1 := b, s2 := i }
      (fun h => by rw [beq_iff_eq.mp h]; rfl) (fun h => by rw [beq_iff_eq.mp h]; rfl)
  | .jmp t => ⟨{ tag := 32, pc := t }, rfl⟩
  | .jtst a m t => ⟨{ tag := 33, s0 := a, u0 := m, pc := t }, rfl⟩
  | .jsgt8 a t => ⟨{ tag := 34, s0 := a, pc := t }, rfl⟩
  | _ => ⟨indDecNone, True.intro⟩
private def indDec : OIns → IndDec
  | none => indDecNone
  | some ins => (indDecIns ins).1
private theorem indDec_sound : ∀ o : OIns, indDecRel (indDec o).tag.toNat (indDec o) o
  | none => True.intro
  | some ins => (indDecIns ins).2
private theorem iRel {o : OIns} {d : IndDec} {t : UInt8}
    (hr : indDecRel d.tag.toNat d o) (h : d.tag == t) : indDecRel t.toNat d o :=
  congrArg UInt8.toNat (beq_iff_eq.mp h) ▸ hr
private theorem iBr1 {o : OIns} {d : IndDec} (hr : indDecRel d.tag.toNat d o)
    (h : (d.tag == 4 || d.tag == 5) = true) :
    ((if d.tag == 4 then (0 : UInt8) else 1) = 0 ∧ o = some (.jneI d.s0 d.u0 d.pc)) ∨
    ((if d.tag == 4 then (0 : UInt8) else 1) = 1 ∧ o = some (.jeqI d.s0 d.u0 d.pc)) := by
  rcases (Bool.or_eq_true _ _).mp h with h4 | h5
  · exact Or.inl ⟨by rw [h4]; rfl, iRel hr h4⟩
  · have h4f : (d.tag == 4) = false := by rw [beq_iff_eq.mp h5]; rfl
    exact Or.inr ⟨by rw [h4f]; rfl, iRel hr h5⟩
private theorem iBr2 {o : OIns} {d : IndDec} (hr : indDecRel d.tag.toNat d o)
    (h : (d.tag == 2 || d.tag == 3) = true) :
    ((if d.tag == 2 then (2 : UInt8) else 3) = 2 ∧ o = some (.jvge d.s0 d.s1 d.pc)) ∨
    ((if d.tag == 2 then (2 : UInt8) else 3) = 3 ∧ o = some (.jvgt d.s0 d.s1 d.pc)) := by
  rcases (Bool.or_eq_true _ _).mp h with h2 | h3
  · exact Or.inl ⟨by rw [h2]; rfl, iRel hr h2⟩
  · have h2f : (d.tag == 2) = false := by rw [beq_iff_eq.mp h3]; rfl
    exact Or.inr ⟨by rw [h2f]; rfl, iRel hr h3⟩
@[inline] private def withIDec1 {β} (o0 : OIns) (f : IndDec → Option β) := f (indDec o0)
private theorem withIDec1_elim {β} {o0 : OIns} {f : IndDec → Option β} {y : β} {R : Prop}
    (h : withIDec1 o0 f = some y) (k : ∀ d0, indDecRel d0.tag.toNat d0 o0 → f d0 = some y → R) :
    R := k _ (indDec_sound o0) h
@[inline] private def withIDec2 {β} (o0 o1 : OIns) (f : IndDec → IndDec → Option β) :=
  f (indDec o0) (indDec o1)
private theorem withIDec2_elim {β} {o0 o1 : OIns} {f : IndDec → IndDec → Option β} {y : β}
    {R : Prop} (h : withIDec2 o0 o1 f = some y)
    (k : ∀ d0 d1, indDecRel d0.tag.toNat d0 o0 → indDecRel d1.tag.toNat d1 o1 →
      f d0 d1 = some y → R) : R := k _ _ (indDec_sound o0) (indDec_sound o1) h
@[inline] private def withIDec3 {β} (o0 o1 o2 : OIns) (f : IndDec → IndDec → IndDec → Option β) :=
  f (indDec o0) (indDec o1) (indDec o2)
private theorem withIDec3_elim {β} {o0 o1 o2 : OIns} {f : IndDec → IndDec → IndDec → Option β}
    {y : β} {R : Prop} (h : withIDec3 o0 o1 o2 f = some y)
    (k : ∀ d0 d1 d2, indDecRel d0.tag.toNat d0 o0 → indDecRel d1.tag.toNat d1 o1 →
      indDecRel d2.tag.toNat d2 o2 → f d0 d1 d2 = some y → R) : R :=
  k _ _ _ (indDec_sound o0) (indDec_sound o1) (indDec_sound o2) h
@[inline] private def withIDec4 {β} (o0 o1 o2 o3 : OIns)
    (f : IndDec → IndDec → IndDec → IndDec → Option β) :=
  f (indDec o0) (indDec o1) (indDec o2) (indDec o3)
private theorem withIDec4_elim {β} {o0 o1 o2 o3 : OIns}
    {f : IndDec → IndDec → IndDec → IndDec → Option β} {y : β} {R : Prop}
    (h : withIDec4 o0 o1 o2 o3 f = some y)
    (k : ∀ d0 d1 d2 d3, indDecRel d0.tag.toNat d0 o0 → indDecRel d1.tag.toNat d1 o1 →
      indDecRel d2.tag.toNat d2 o2 → indDecRel d3.tag.toNat d3 o3 →
      f d0 d1 d2 d3 = some y → R) : R :=
  k _ _ _ _ (indDec_sound o0) (indDec_sound o1) (indDec_sound o2) (indDec_sound o3) h
@[inline] private def withIDec5 {β} (o0 o1 o2 o3 o4 : OIns)
    (f : IndDec → IndDec → IndDec → IndDec → IndDec → Option β) :=
  f (indDec o0) (indDec o1) (indDec o2) (indDec o3) (indDec o4)
private theorem withIDec5_elim {β} {o0 o1 o2 o3 o4 : OIns}
    {f : IndDec → IndDec → IndDec → IndDec → IndDec → Option β} {y : β} {R : Prop}
    (h : withIDec5 o0 o1 o2 o3 o4 f = some y)
    (k : ∀ d0 d1 d2 d3 d4, indDecRel d0.tag.toNat d0 o0 → indDecRel d1.tag.toNat d1 o1 →
      indDecRel d2.tag.toNat d2 o2 → indDecRel d3.tag.toNat d3 o3 →
      indDecRel d4.tag.toNat d4 o4 → f d0 d1 d2 d3 d4 = some y → R) : R :=
  k _ _ _ _ _ (indDec_sound o0) (indDec_sound o1) (indDec_sound o2) (indDec_sound o3)
    (indDec_sound o4) h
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
    withIDec3 slice[st]? slice[st + 1]? slice[st + 2]? fun d0 d1 d2 =>
    if d0.tag == 1 && (d1.tag == 2 || d1.tag == 3) && d2.tag == 6 &&
        d1.s1 == d0.s0 && d2.s0 == d0.s2 && e ≤ d1.pc.toNat then
      let foundOff := d1.pc.toNat - e; let exitOff := st + 3
      let cmpKind : UInt8 := if d1.tag == 2 then 2 else 3
      if indU32U8A3Cond ns e st slice.size foundOff d2.pc
          (liveIn.getD foundOff #[]) (liveIn.getD exitOff #[]) d0.s2 d2.s1 d0.s1 d1.s0 d0.s0 then
        some { sIdx := d0.s2, sLim := d2.s1, sArr := d0.s1, sTbl := d1.s0, sCand := d0.s0,
               sOff? := none, sVal? := none, cmpKind, imm := 0, idx32 := false,
               headerOff := st, foundOff, exitOff }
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
  unfold checkIndU32U8FormA3At at h; obtain ⟨hpre, h⟩ := km_ite_none h
  have hst3 : st + 3 < slice.size :=
    Nat.lt_of_not_ge (of_decide_eq_false (Bool.or_eq_false_iff.mp hpre).2)
  refine withIDec3_elim h fun d0 d1 d2 hr0 hr1 hr2 h => ind_dite_elim h fun hrg h => ?_
  obtain ⟨hcond, hdEq⟩ := km_ite_some h
  refine iba6 hrg fun ht0 ht1 ht2 hc1 hi2 hfle => ?_
  have hbr := iBr2 hr1 ht1; rw [beq_iff_eq.mp hc1] at hbr
  have hs2 : slice[st + 2]? = _ := iRel hr2 ht2; rw [beq_iff_eq.mp hi2] at hs2
  exact k d0.s2 d2.s1 d0.s1 d1.s0 d0.s0 _ d1.pc d2.pc hst3 (idec_0 hfle) (iRel hr0 ht0)
    hbr hs2 hcond hdEq.symm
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
    withIDec5 slice[st]? slice[st + 1]? slice[st + 2]? slice[st + 3]? slice[st + 4]?
      fun d0 d1 d2 d3 d4 =>
    (if d3.u0 == 0xffffffff then some true
     else if d3.u0 == 0xffffffffffffffff then some false else none) >>= fun idx32 =>
    if e ≤ d2.pc.toNat then
      let foundOff := d2.pc.toNat - e; let exitOff := st + 5
      let fLive := liveIn.getD foundOff #[]; let eLive := liveIn.getD exitOff #[]
      let sVal? := if fLive.getD d1.s0.toNat false || eLive.getD d1.s0.toNat false then some d1.s0
                   else none
      let g1 := d0.tag == 1 && d1.tag == 7 && (d2.tag == 4 || d2.tag == 5) &&
        d3.tag == 8 && d4.tag == 11
      let g2 := d1.s2 == d0.s0 && d2.s0 == d1.s0 && d3.s0 == d0.s2 && d3.s1 == d0.s2 &&
        d4.s0 == d0.s2
      if g1 && g2 && indU32U8A1Cond ns e st slice.size foundOff d4.pc fLive eLive
          d0.s2 d4.s1 d0.s1 d1.s1 d0.s0 d1.s0 then
        some { sIdx := d0.s2, sLim := d4.s1, sArr := d0.s1, sTbl := d1.s1, sCand := d0.s0,
               sOff? := none, sVal?, cmpKind := if d2.tag == 4 then 0 else 1, imm := d2.u0,
               idx32, headerOff := st, foundOff, exitOff }
      else none else none else none
private def checkIndU32U8FormA2 (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32U8Desc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if st + 4 < slice.size then
    withIDec4 slice[st]? slice[st + 1]? slice[st + 2]? slice[st + 3]? fun d0 d1 d2 d3 =>
    indCommArg? d0.s1 d0.s2 d3.s0 >>= fun sOff =>
    if e ≤ d2.pc.toNat then
      let foundOff := d2.pc.toNat - e; let exitOff := st + 4
      let fLive := liveIn.getD foundOff #[]; let eLive := liveIn.getD exitOff #[]
      let g1 := d0.tag == 12 && d1.tag == 1 && (d2.tag == 2 || d2.tag == 3) && d3.tag == 6 &&
        d1.s2 == d0.s0 && d2.s1 == d1.s0
      if g1 && indU32U8A2Cond ns e st slice.size foundOff d3.pc
          fLive eLive d3.s0 d3.s1 d1.s1 d2.s0 d1.s0 sOff d0.s0 then
        some { sIdx := d3.s0, sLim := d3.s1, sArr := d1.s1, sTbl := d2.s0, sCand := d1.s0,
               sOff? := some sOff, sVal? := none, cmpKind := if d2.tag == 2 then 2 else 3,
               imm := 0, idx32 := false, headerOff := st, foundOff, exitOff }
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
  unfold checkIndU32U8At at h; obtain ⟨_, h⟩ := km_ite_none h
  cases hf1 : checkIndU32U8FormA1 fn slice liveIn st with
  | some d1 =>
    rw [hf1] at h; injection h with hd1; unfold checkIndU32U8FormA1 at hf1
    refine ind_dite_elim hf1 fun hst5 hf1 =>
      withIDec5_elim hf1 fun d0 d1' d2 d3 d4 hr0 hr1 hr2 hr3 hr4 hf1 =>
      km_bind1 hf1 fun idx32 hidx32 hf1 => ind_dite_elim hf1 fun hFndLe hf1 => ?_
    obtain ⟨hok, hdEq⟩ := km_ite_some hf1
    refine iba3 hok fun hg1 hg2 hcond =>
      iba5 hg1 fun ht0 ht1 ht2 ht3 ht4 =>
      iba5 hg2 fun hc1 hv2 hi3a hi3b hi4 => ?_
    have hs1 : slice[st + 1]? = _ := iRel hr1 ht1; rw [beq_iff_eq.mp hc1] at hs1
    have hbr := iBr1 hr2 ht2; rw [beq_iff_eq.mp hv2] at hbr
    have hs3 : slice[st + 3]? = _ := iRel hr3 ht3
    rw [beq_iff_eq.mp hi3a, beq_iff_eq.mp hi3b] at hs3
    have hs4 : slice[st + 4]? = _ := iRel hr4 ht4; rw [beq_iff_eq.mp hi4] at hs4
    exact kA1 d0.s2 d4.s1 d0.s1 d1'.s1 d0.s0 d1'.s0 _ d2.u0 d3.u0 d2.pc d4.pc idx32
      hst5 hFndLe (iRel hr0 ht0) hs1 hbr hs3 hs4 hidx32 hcond (hd1.symm.trans hdEq.symm)
  | none =>
    rw [hf1] at h; unfold checkIndU32U8FormA2 at h
    refine ind_dite_elim h fun hst4 h =>
      withIDec4_elim h fun d0 d1 d2 d3 hr0 hr1 hr2 hr3 h =>
      km_bind1 h fun sOff hmOff h => ind_dite_elim h fun hFndLe h => ?_
    obtain ⟨hok, hdEq⟩ := km_ite_some h
    refine iba2 hok fun hg1 hcond => iba6 hg1 fun ht0 ht1 ht2 ht3 htmp hc2 => ?_
    have hs1 : slice[st + 1]? = _ := iRel hr1 ht1; rw [beq_iff_eq.mp htmp] at hs1
    have hbr := iBr2 hr2 ht2; rw [beq_iff_eq.mp hc2] at hbr
    exact kA2 d3.s0 d3.s1 d1.s1 d2.s0 d1.s0 sOff d0.s0 d0.s1 d0.s2 _ d2.pc d3.pc
      hst4 hFndLe (iRel hr0 ht0) hs1 hbr (iRel hr3 ht3) hmOff hcond hdEq.symm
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
    withIDec1 slice[cOff + 1]? fun d1 =>
    indCommArg? d1.s0 d1.s1 sLit32 >>= fun sUnit =>
    let backPc := UInt32.ofNat (e + st)
    if (slice[cOff]? == some (.negM sLit32 sLit 0xffffffffffffffff)) && d1.tag == 13 &&
        (slice[cOff + 2]? == some (.ld4 sLit32 sP 0xffffffff)) &&
        (slice[cOff + 3]? == some (.jneI sLit32 0 backPc)) &&
        backPc.toNat == e + st && e ≤ d1.pc.toNat then
      some (some sUnit, cOff + 4, d1.pc.toNat - e)
    else none
  else none
private def matchIndAbsContN (slice : Array Instr) (e st cOff : Nat)
    (sP sLit32 : Slot) : Option (Option Slot × Nat × Nat) :=
  if cOff + 2 < slice.size then
    let backPc := UInt32.ofNat (e + st)
    if (slice[cOff]? == some (.ld4 sLit32 sP 0xffffffff)) &&
        (slice[cOff + 1]? == some (.jneI sLit32 0 backPc)) && backPc.toNat == e + st then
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
    refine ind_dite_elim hfu fun hc4 hfu => withIDec1_elim hfu fun d1 hr1 hfu =>
      km_bind1 hfu fun sUnit hmU hfu => ?_
    obtain ⟨hc, he⟩ := km_ite_some hfu
    injection he with hU hp; injection hp with hz hf; subst hU hz hf
    refine iba6 hc fun h0 ht1 h2 h3 hbk hfle => ⟨fun sU hsU => ?_, fun hN => nomatch hN⟩
    cases hsU; exact ⟨hc4, rfl, d1.s0, d1.s1, d1.pc, _, beq_iff_eq.mp h0, iRel hr1 ht1,
      beq_iff_eq.mp h2, beq_iff_eq.mp h3, hmU, beq_iff_eq.mp hbk, idec_0 hfle, rfl⟩
  | none =>
    rw [hfu] at h; unfold matchIndAbsContN at h; refine ind_dite_elim h fun hc2 h => ?_
    obtain ⟨hc, he⟩ := km_ite_some h
    injection he with hU hp; injection hp with hz hf; subst hU hz hf
    refine iba3 hc fun h0 h1 hbk => ⟨(fun _ hsU => nomatch hsU), fun _ =>
      ⟨hc2, rfl, _, beq_iff_eq.mp h0, beq_iff_eq.mp h1, beq_iff_eq.mp hbk⟩⟩
/-- Recognize Mode B1 (`i32_abs_i8_scan`): LRAT `lb_rup_check` / `lb_rat_check`. -/
def checkIndI32AbsScanAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndI32AbsScanDesc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 12 ≥ slice.size then none
  else
    withIDec5 slice[st]? slice[st + 1]? slice[st + 2]? slice[st + 4]? slice[st + 5]?
      fun d0 d1 d2 d4 d5 =>
    withIDec5 slice[st + 7]? slice[st + 8]? slice[st + 9]? slice[st + 10]? slice[st + 11]?
      fun d7 d8 d9 d10 d11 =>
    let sLit := d0.s0; let sLit32 := d0.s1; let sSign := d1.s0; let sIdx := d2.s0
    let sVal := d5.s0; let sValOut := d8.s0; let sP := d9.s0; let sCmp := d10.s0
    indCommArg? d4.s1 d4.s2 sIdx >>= fun sVb =>
    let g1 := d0.tag == 14 && d1.tag == 15 && d1.s1 == sLit && d2.tag == 16 &&
      ((d2.s1 == sLit && d2.s2 == sSign) || (d2.s1 == sSign && d2.s2 == sLit)) &&
      (slice[st + 3]? == some (.subM sIdx sIdx sSign 0xffffffffffffffff)) &&
      d4.tag == 12 && d4.s0 == sIdx && d5.tag == 17 && d5.s1 == sIdx
    let g2 := (slice[st + 6]? == some (.sext sVal sVal 56 0xffffffffffffffff)) &&
      d7.tag == 16 && d7.s0 == sVal &&
      ((d7.s1 == sVal && d7.s2 == sSign) || (d7.s1 == sSign && d7.s2 == sVal)) &&
      d8.tag == 18 && d8.s1 == sVal && d8.s2 == sSign &&
      d9.tag == 10 && d9.s1 == sP && d10.tag == 21
    let g3 := d10.s1 == sValOut && d11.tag == 22 && d11.s0 == sCmp && e ≤ d11.pc.toNat
    if g1 && g2 && g3 then
      (match matchIndAbsContU slice e st (d11.pc.toNat - e) sP sLit32 sLit with
       | some r => some r | none => matchIndAbsContN slice e st (d11.pc.toNat - e) sP sLit32) >>=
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
  unfold checkIndI32AbsScanAt at h; obtain ⟨hpreF, h⟩ := km_ite_none h
  have hst12 : st + 12 < slice.size :=
    Nat.lt_of_not_ge (of_decide_eq_false (Bool.or_eq_false_iff.mp hpreF).2)
  refine withIDec5_elim h fun d0 d1 d2 d4 d5 hr0 hr1 hr2 hr4 hr5 h =>
    withIDec5_elim h fun d7 d8 d9 d10 d11 hr7 hr8 hr9 hr10 hr11 h =>
    km_bind1 h fun sVb hmVb h => ind_dite_elim h fun hRegs h =>
    km_bind3 h fun sUnit? zeroOff failOff hCont h => ?_
  obtain ⟨hcond, hdEq⟩ := km_ite_some h
  refine iba3 hRegs fun hg1 hg2 hg3 =>
    iba10 hg1 fun ht0 ht1 h1s ht2 hxor2 hs3 ht4 h4d ht5 h5s =>
    iba10 hg2 fun hs6 ht7 h7d hxor7 ht8 h8a h8b ht9 h9s ht10 =>
    iba4 hg3 fun h10s ht11 h11s hcle => ?_
  have hs1 : slice[st + 1]? = _ := iRel hr1 ht1; rw [beq_iff_eq.mp h1s] at hs1
  have hs4 : slice[st + 4]? = _ := iRel hr4 ht4; rw [beq_iff_eq.mp h4d] at hs4
  have hs5 : slice[st + 5]? = _ := iRel hr5 ht5; rw [beq_iff_eq.mp h5s] at hs5
  have hs7 : slice[st + 7]? = _ := iRel hr7 ht7; rw [beq_iff_eq.mp h7d] at hs7
  have hs8 : slice[st + 8]? = _ := iRel hr8 ht8; rw [beq_iff_eq.mp h8a, beq_iff_eq.mp h8b] at hs8
  have hs9 : slice[st + 9]? = _ := iRel hr9 ht9; rw [beq_iff_eq.mp h9s] at hs9
  have hs10 : slice[st + 10]? = _ := iRel hr10 ht10; rw [beq_iff_eq.mp h10s] at hs10
  have hs11 : slice[st + 11]? = _ := iRel hr11 ht11; rw [beq_iff_eq.mp h11s] at hs11
  exact k d9.s0 sVb d0.s1 d0.s0 d1.s0 d2.s0 d5.s0 d8.s0 d10.s0 d2.s1 d2.s2 d4.s1 d4.s2 d7.s1 d7.s2
    d11.pc sUnit? zeroOff failOff hst12 (idec_0 hcle) (iRel hr0 ht0) hs1 (iRel hr2 ht2)
    (beq_iff_eq.mp hs3) hs4 hs5 (beq_iff_eq.mp hs6) hs7 hs8 hs9 hs10 hs11 hmVb (ijor hxor2)
    (ijor hxor7) (matchIndAbsCont_spec hCont) hcond hdEq.symm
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
    withIDec4 slice[st]? slice[st + 1]? slice[st + 2]? slice[st + 3]? fun d0 d1 d2 d3 =>
    withIDec4 slice[st + 4]? slice[st + 5]? slice[st + 6]? slice[st + 9]? fun d4 d5 d6 d9 =>
    let t0 := d0.s0; let sP := d0.s1; let t1 := d1.s0; let t2 := d2.s0
    let t3 := d3.s0; let t4 := d4.s0; let t5 := d5.s0; let tZ := d6.s0
    indCommArg? d5.s1 d5.s2 t4 >>= fun sVb => indCommArg? d9.s0 d9.s1 sP >>= fun sEnd =>
    let g1 := d0.tag == 23 && d1.tag == 14 && d1.s1 == t0 && d2.tag == 15 && d2.s1 == t1 &&
      d3.tag == 16 && ((d3.s1 == t1 && d3.s2 == t2) || (d3.s1 == t2 && d3.s2 == t1))
    let g2 := d4.tag == 18 && d4.s1 == t3 && d4.s2 == t2 && d5.tag == 12 && d6.tag == 24 &&
      (slice[st + 7]? == some (.st1 tZ t5)) &&
      (slice[st + 8]? == some (.addI sP sP 4 0xffffffffffffffff)) && d9.tag == 25
    if g1 && g2 && indAbsClearCond ns st (liveIn.getD (st + 10) #[]) d9.pc e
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
  unfold checkIndI32AbsClearAt at h; obtain ⟨hpreF, h⟩ := km_ite_none h
  have hst10 : st + 10 < slice.size :=
    Nat.lt_of_not_ge (of_decide_eq_false (Bool.or_eq_false_iff.mp hpreF).2)
  refine withIDec4_elim h fun d0 d1 d2 d3 hr0 hr1 hr2 hr3 h =>
    withIDec4_elim h fun d4 d5 d6 d9 hr4 hr5 hr6 hr9 h =>
    km_bind1 h fun sVb hmVb h => km_bind1 h fun sEnd hmEnd h => ?_
  obtain ⟨hok, hdEq⟩ := km_ite_some h
  refine iba3 hok fun hg1 hg2 hcond =>
    iba7 hg1 fun ht0 ht1 h1s ht2 h2s ht3 hxor3 =>
    iba8 hg2 fun ht4 h4a h4b ht5 ht6 hs7 hs8 ht9 => ?_
  have hs1 : slice[st + 1]? = _ := iRel hr1 ht1; rw [beq_iff_eq.mp h1s] at hs1
  have hs2 : slice[st + 2]? = _ := iRel hr2 ht2; rw [beq_iff_eq.mp h2s] at hs2
  have hs4 : slice[st + 4]? = _ := iRel hr4 ht4; rw [beq_iff_eq.mp h4a, beq_iff_eq.mp h4b] at hs4
  exact k d0.s1 sEnd sVb d0.s0 d1.s0 d2.s0 d3.s0 d4.s0 d5.s0 d6.s0 d3.s1 d3.s2 d5.s1 d5.s2
    d9.s0 d9.s1 d9.pc hst10 (iRel hr0 ht0) hs1 hs2 (iRel hr3 ht3) hs4 (iRel hr5 ht5)
    (iRel hr6 ht6) (beq_iff_eq.mp hs7) (beq_iff_eq.mp hs8) (iRel hr9 ht9) hmVb hmEnd
    (ijor hxor3) hcond hdEq.symm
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
    withIDec4 slice[st]? slice[st + 1]? slice[st + 2]? slice[st + 3]? fun d0 d1 d2 d3 =>
    let t0 := d0.s0; let t1 := d1.s0; let sBase1 := d1.s1; let sBound := d2.s1
    let sIdx := d3.s0; let sLim := d3.s1; let hitPc := d2.pc; let backPc1 := d3.pc
    indCommArg? d0.s1 d0.s2 sIdx >>= fun sOff1 =>
    if d0.tag == 12 && d1.tag == 1 && d2.tag == 11 && d3.tag == 6 &&
        d1.s2 == t0 && d2.s0 == t1 && backPc1.toNat == e + st && e ≤ hitPc.toNat then
      let hit := hitPc.toNat - e
      if hit + 6 < slice.size then
        withIDec4 slice[hit]? slice[hit + 1]? slice[hit + 2]? slice[hit + 3]? fun h0 h1 h2 h3 =>
        let t2 := h0.s0; let t3 := h1.s0; let sBase2 := h1.s1; let t4 := h2.s0
        let t5 := h3.s0; let sAcc := h3.s1; let backPc2 := UInt32.ofNat (e + st)
        indCommArg? h0.s1 h0.s2 t1 >>= fun sOff2 =>
        let g1 := h0.tag == 12 && h1.tag == 1 && h1.s2 == t2 && h2.tag == 19 && h2.s1 == t3 &&
          h3.tag == 8 && (slice[hit + 4]? == some (.select sAcc t4 t5 sAcc)) &&
          (slice[hit + 5]? == some (.incjlt sIdx sLim backPc2))
        if g1 && indU32U32CountCond ns e st (liveIn.getD (st + 4) #[])
            (liveIn.getD (hit + 6) #[]) backPc2 sIdx sLim sBase1 sOff1 sBound sBase2 sOff2 sAcc
            t0 t1 t2 t3 t4 t5 then
          some { sIdx, sLim, sBase1, sOff1, sBound, sBase2, sOff2, sAcc, imm := h2.u0,
                 maskAcc := h3.u0, headerOff := st, exitSkipOff := st + 4, exitHitOff := hit + 6 }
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
  unfold checkIndU32U32CountAt at h; obtain ⟨hpreF, h⟩ := km_ite_none h
  have hst4 : st + 4 < slice.size :=
    Nat.lt_of_not_ge (of_decide_eq_false (Bool.or_eq_false_iff.mp hpreF).2)
  refine withIDec4_elim h fun d0 d1 d2 d3 hr0 hr1 hr2 hr3 h =>
    km_bind1 h fun sOff1 hmO1 h => ind_dite_elim h fun hHdrC h =>
    ind_dite_elim h fun hHit6 h =>
    withIDec4_elim h fun h0 h1 h2 h3 hh0 hh1 hh2 hh3 h =>
    km_bind1 h fun sOff2 hmO2 h => ?_
  obtain ⟨hok, hdEq⟩ := km_ite_some h
  refine iba8 hHdrC fun ht0 ht1 ht2 ht3 h1s h2s hbk1 hhitLe =>
    iba2 hok fun hg1 hcond =>
    iba8 hg1 fun hht0 hht1 h1t hht2 h2t hht3 hsel hinc => ?_
  have is1 : slice[st + 1]? = _ := iRel hr1 ht1; rw [beq_iff_eq.mp h1s] at is1
  have is2 : slice[st + 2]? = _ := iRel hr2 ht2; rw [beq_iff_eq.mp h2s] at is2
  have ih1 : slice[d2.pc.toNat - fn.entry.toNat + 1]? = _ := iRel hh1 hht1
  rw [beq_iff_eq.mp h1t] at ih1
  have ih2 : slice[d2.pc.toNat - fn.entry.toNat + 2]? = _ := iRel hh2 hht2
  rw [beq_iff_eq.mp h2t] at ih2
  exact k d3.s0 d3.s1 d1.s1 sOff1 d2.s1 h1.s1 sOff2 h3.s1 d0.s0 d1.s0 h0.s0 h1.s0 h2.s0 h3.s0
    d0.s1 d0.s2 h0.s1 h0.s2 h2.b0 h2.u0 h3.u0 d2.pc d3.pc _ hst4 (idec_0 hhitLe) hHit6
    (beq_iff_eq.mp hbk1) (iRel hr0 ht0) is1 is2 (iRel hr3 ht3) (iRel hh0 hht0) ih1 ih2
    (iRel hh3 hht3) (beq_iff_eq.mp hsel) (beq_iff_eq.mp hinc) hmO1 hmO2 hcond hdEq.symm
/-- Helper: match the shared 10-op linked-list node load prefix at `bodyOff`. -/
def matchIndLinkPrefix (slice : Array Instr) (bodyOff : Nat) :
    Option (Slot × Slot × Slot × Slot × Slot × Slot × Slot × Slot × Slot × UInt64 ×
            Slot × Slot × Slot) :=
  if bodyOff + 10 ≤ slice.size then
    withIDec5 slice[bodyOff]? slice[bodyOff + 1]? slice[bodyOff + 2]? slice[bodyOff + 3]?
      slice[bodyOff + 5]? fun d0 d1 d2 d3 d5 =>
    withIDec4 slice[bodyOff + 6]? slice[bodyOff + 7]? slice[bodyOff + 8]? slice[bodyOff + 9]?
      fun d6 d7 d8 d9 =>
    let tWp := d0.s0; let sW := d0.s1; let tA0 := d1.s0; let sP0 := d2.s0
    let sNxt := d3.s0; let tA1 := d5.s0; let sP1 := d6.s0; let sWb := d7.s0
    let sVis := d8.s0; let sBv := d9.s0; let mask := d9.u0
    indCommArg? d2.s1 d2.s2 tA0 >>= fun sLink0 => indCommArg? d6.s1 d6.s2 tA1 >>= fun sLink1 =>
    let g1 := d0.tag == 26 && d1.tag == 27 && d1.s1 == tWp && d2.tag == 12 &&
      d3.tag == 23 && d3.s1 == sP0 &&
      (slice[bodyOff + 4]? == some (.addI tWp tWp 1 0xffffffff)) &&
      d5.tag == 27 && d5.s1 == tWp && d6.tag == 12
    let g2 := d7.tag == 23 && d7.s1 == sP1 && d8.tag == 8 && d8.s1 == sVis &&
      d8.u0 == 0xffffffffffffffff && d9.tag == 28 && d9.s1 == sWb && sLink1 == sLink0
    if g1 && g2 then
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
  unfold matchIndLinkPrefix at h
  refine ind_dite_elim h fun _ h =>
    withIDec5_elim h fun d0 d1 d2 d3 d5 hr0 hr1 hr2 hr3 hr5 h =>
    withIDec4_elim h fun d6 d7 d8 d9 hr6 hr7 hr8 hr9 h =>
    km_bind1 h fun sLink0 hm0 h => km_bind1 h fun sLink1 hm1 h => ?_
  obtain ⟨hEqs, he⟩ := km_ite_some h; rcases he with ⟨⟩
  refine iba2 hEqs fun hg1 hg2 =>
    iba10 hg1 fun ht0 ht1 h1s ht2 ht3 h3s hs4 ht5 h5s ht6 =>
    iba8 hg2 fun ht7 h7s ht8 h8s h8m ht9 h9s hlk => ?_
  have is1 : slice[bOff + 1]? = _ := iRel hr1 ht1; rw [beq_iff_eq.mp h1s] at is1
  have is3 : slice[bOff + 3]? = _ := iRel hr3 ht3; rw [beq_iff_eq.mp h3s] at is3
  have is5 : slice[bOff + 5]? = _ := iRel hr5 ht5; rw [beq_iff_eq.mp h5s] at is5
  have is7 : slice[bOff + 7]? = _ := iRel hr7 ht7; rw [beq_iff_eq.mp h7s] at is7
  have is8 : slice[bOff + 8]? = _ := iRel hr8 ht8; rw [beq_iff_eq.mp h8s, beq_iff_eq.mp h8m] at is8
  have is9 : slice[bOff + 9]? = _ := iRel hr9 ht9; rw [beq_iff_eq.mp h9s] at is9
  rw [beq_iff_eq.mp hlk] at hm1
  exact k d2.s1 d2.s2 d6.s1 d6.s2 (iRel hr0 ht0) is1 (iRel hr2 ht2) is3 (beq_iff_eq.mp hs4)
    is5 (iRel hr6 ht6) is7 is8 is9 hm0 hm1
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
    withIDec3 slice[st + 10]? slice[st + 11]? slice[st + 12]? fun d10 d11 d12 =>
    let sPv := d10.s0; let sBvv := d11.s0; let imm := d12.u0; let contPc := d12.pc
    indCommArg? d10.s1 d10.s2 sBv >>= fun sTbl =>
    if d10.tag == 12 && d11.tag == 17 && d12.tag == 5 &&
        d11.s1 == sPv && d12.s0 == sBvv && e ≤ contPc.toNat then
      let cOff := contPc.toNat - e
      if cOff + 3 < slice.size then
        withIDec2 slice[cOff]? slice[cOff + 1]? fun dc0 dc1 =>
        let sent := dc0.u0; let endPc := dc0.pc; let sPrev := dc1.s0
        let backPc := UInt32.ofNat (e + st)
        if dc0.tag == 5 && dc0.s0 == sNxt && dc1.tag == 29 && dc1.s1 == sW &&
            (slice[cOff + 2]? == some (.mov sW sNxt)) &&
            (slice[cOff + 3]? == some (.jmp backPc)) &&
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
    km_bind1 h fun pref hpref h => ?_
  rcases pref with ⟨sW, sVis, sLink, sNxt, sWb, sP0, sP1, sBv, tWp, mask, tA0, tA1, tWp2⟩
  refine withIDec3_elim h fun d10 d11 d12 hr10 hr11 hr12 h =>
    km_bind1 h fun sTbl hmTbl h => ind_dite_elim h fun hTailC h =>
    ind_dite_elim h fun hCont3 h => withIDec2_elim h fun dc0 dc1 hrc0 hrc1 h =>
    ind_dite_elim h fun hContR h => ?_
  obtain ⟨hcond, hdEq⟩ := km_ite_some h
  refine iba6 hTailC fun ht10 ht11 ht12 h11s h12s hcle =>
    iba8 hContR fun htc0 hc0s htc1 hc1s hmov hjmp hbk hele => ?_
  have is11 : slice[st + 11]? = _ := iRel hr11 ht11; rw [beq_iff_eq.mp h11s] at is11
  have is12 : slice[st + 12]? = _ := iRel hr12 ht12; rw [beq_iff_eq.mp h12s] at is12
  have ic0 : slice[d12.pc.toNat - fn.entry.toNat]? = _ := iRel hrc0 htc0
  rw [beq_iff_eq.mp hc0s] at ic0
  have ic1 : slice[d12.pc.toNat - fn.entry.toNat + 1]? = _ := iRel hrc1 htc1
  rw [beq_iff_eq.mp hc1s] at ic1
  exact k sW dc1.s0 sVis sLink sTbl sNxt sWb sP0 sP1 sBv d10.s0 d11.s0 tWp tA0 tA1 tWp2
    d10.s1 d10.s2 mask d12.u0 dc0.u0 d12.pc dc0.pc _ hst13 (idec_0 hcle) hCont3
    (beq_iff_eq.mp hbk) (idec_0 hele) hpref (iRel hr10 ht10) is11 is12 hmTbl ic0 ic1
    (beq_iff_eq.mp hmov) (beq_iff_eq.mp hjmp) hcond hdEq.symm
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
    withIDec1 slice[st]? fun dh =>
    if dh.tag == 4 && e ≤ dh.pc.toNat then
      let bt := dh.pc.toNat - e
      if bt + 15 < slice.size then
        matchIndLinkPrefix slice bt >>= fun
          (sW, sVis, sLink, sNxt, sWb, sP0, sP1, tBv, tWp, mask, tA0, tA1, _) =>
        withIDec4 slice[bt + 10]? slice[bt + 11]? slice[bt + 12]? slice[bt + 13]?
          fun db0 db1 db2 db3 =>
        let tBvv := db1.s0; let sTbl := db1.s1; let imm := db2.u0
        let breakPc1 := db0.pc; let sPrev := db3.s0; let backPc := UInt32.ofNat (e + st)
        indCommArg? db0.s0 db0.s1 tBv >>= fun sSkip =>
        let g1 := dh.s0 == sW && db0.tag == 13 && db1.tag == 7 && db1.s2 == tBv &&
          db2.tag == 4 && db2.s0 == tBvv && db2.pc == breakPc1
        let g2 := db3.tag == 29 && db3.s1 == sW &&
          (slice[bt + 14]? == some (.mov sW sNxt)) &&
          (slice[bt + 15]? == some (.jmp backPc)) && backPc.toNat == e + st && e ≤ breakPc1.toNat
        if g1 && g2 then
          let breakOff := breakPc1.toNat - e; let endOff := st + 1
          if indLinkD2Cond ns slice.size breakOff (liveIn.getD breakOff #[])
              (liveIn.getD endOff #[]) sW sPrev sVis sLink sTbl sSkip sNxt sWb sP0 sP1
              tWp tA0 tA1 tBv tBvv then
            some { sW, sPrev, sVis, sLink, sTbl, sNxt, sWb, sP0, sP1,
                   sBv? := none, sPv? := none, sBvv? := none, sSkip? := some sSkip,
                   mask, imm, sent := dh.u0, isTopTested := true, headerOff := st, breakOff,
                   endOff }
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
    withIDec1_elim h fun dh hrh h => ind_dite_elim h fun hHdr h =>
    ind_dite_elim h fun hBt15 h => km_bind1 h fun pref hpref h => ?_
  rcases pref with ⟨sW, sVis, sLink, sNxt, sWb, sP0, sP1, tBv, tWp, mask, tA0, tA1, tWp2⟩
  refine withIDec4_elim h fun db0 db1 db2 db3 hrb0 hrb1 hrb2 hrb3 h =>
    km_bind1 h fun sSkip hmSkip h => ind_dite_elim h fun hRegs h => ?_
  obtain ⟨hcond, hdEq⟩ := km_ite_some h
  refine iba2 hHdr fun hth hBodyLe => iba2 hRegs fun hg1 hg2 =>
    iba7 hg1 fun hwh htb0 htb1 hb1s htb2 hb2s hb2p =>
    iba6 hg2 fun htb3 hb3s hmov hjmp hbk hBrkLe => ?_
  have isHdr : slice[st]? = _ := iRel hrh hth; rw [beq_iff_eq.mp hwh] at isHdr
  have ib11 : slice[dh.pc.toNat - fn.entry.toNat + 11]? = _ := iRel hrb1 htb1
  rw [beq_iff_eq.mp hb1s] at ib11
  have ib12 : slice[dh.pc.toNat - fn.entry.toNat + 12]? = _ := iRel hrb2 htb2
  rw [beq_iff_eq.mp hb2s, beq_iff_eq.mp hb2p] at ib12
  have ib13 : slice[dh.pc.toNat - fn.entry.toNat + 13]? = _ := iRel hrb3 htb3
  rw [beq_iff_eq.mp hb3s] at ib13
  exact k sW db3.s0 sVis sLink db1.s1 sSkip sNxt sWb sP0 sP1 tWp tA0 tA1 tWp2 tBv db1.s0
    db0.s0 db0.s1 mask db2.u0 dh.u0 dh.pc db0.pc _ hst1 (idec_0 hBodyLe) hBt15 (beq_iff_eq.mp hbk)
    (idec_0 hBrkLe) isHdr hpref (iRel hrb0 htb0) ib11 ib12 ib13 (beq_iff_eq.mp hmov)
    (beq_iff_eq.mp hjmp) hmSkip hcond hdEq.symm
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
    withIDec5 slice[st]? slice[st + 1]? slice[st + 2]? slice[st + 3]? slice[st + 4]?
      fun d0 d1 d2 d3 d4 =>
    withIDec2 slice[st + 6]? slice[st + 7]? fun d6 d7 =>
    let t0 := d0.s0; let sBase := d0.s1; let sIdx := d0.s2; let t1 := d1.s0; let maskBit := d1.u0
    let t2 := d2.s0; let t3 := d3.s0; let t4 := d4.s0; let sCnt := d6.s0; let maskCnt := d6.u0
    let sLim := d7.s1; let exitOff := st + 8; let eLive := liveIn.getD exitOff #[]
    let g1 := d0.tag == 1 && d1.tag == 28 && d1.s1 == t0 && d2.tag == 20 && d2.s1 == t1 &&
      d3.tag == 8 && d3.s1 == sIdx && d3.u0 == 0xffffffffffffffff && d4.tag == 9 && d4.s1 == sIdx
    let g2 := (slice[st + 5]? == some (.select sIdx t2 t3 t4)) && d6.tag == 8 && d6.s1 == sCnt &&
      (maskCnt == 0xffffffff || maskCnt == 0xffffffffffffffff) &&
      d7.tag == 11 && d7.s0 == sIdx && d7.pc.toNat == e + st && eLive.size == ns
    if g1 && g2 && [sIdx, sLim, sBase, sCnt, t0, t1, t2, t3, t4].all (·.toNat < ns) &&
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
  unfold checkIndWatchCountAt at h; obtain ⟨hpreF, h⟩ := km_ite_none h
  have hst8 : st + 8 < slice.size :=
    Nat.lt_of_not_ge (of_decide_eq_false (Bool.or_eq_false_iff.mp hpreF).2)
  refine withIDec5_elim h fun d0 d1 d2 d3 d4 hr0 hr1 hr2 hr3 hr4 h =>
    withIDec2_elim h fun d6 d7 hr6 hr7 h => ?_
  obtain ⟨hok, hwcEq⟩ := km_ite_some h
  refine iba5 hok fun hg1 hg2 hall hdisj hdead =>
    iba10 hg1 fun ht0 ht1 h1s ht2 h2s ht3 h3s h3m ht4 h4s =>
    iba8 hg2 fun hsel ht6 h6s _ ht7 h7s hbk hlv => ?_
  have is1 : slice[st + 1]? = _ := iRel hr1 ht1; rw [beq_iff_eq.mp h1s] at is1
  have is2 : slice[st + 2]? = _ := iRel hr2 ht2; rw [beq_iff_eq.mp h2s] at is2
  have is3 : slice[st + 3]? = _ := iRel hr3 ht3; rw [beq_iff_eq.mp h3s, beq_iff_eq.mp h3m] at is3
  have is4 : slice[st + 4]? = _ := iRel hr4 ht4; rw [beq_iff_eq.mp h4s] at is4
  have is6 : slice[st + 6]? = _ := iRel hr6 ht6; rw [beq_iff_eq.mp h6s] at is6
  have is7 : slice[st + 7]? = _ := iRel hr7 ht7; rw [beq_iff_eq.mp h7s] at is7
  rw [← hwcEq]
  exact ⟨d0.s0, d1.s0, d2.s0, d3.s0, d4.s0, d2.b0, d7.pc, rfl, rfl, hst8, beq_iff_eq.mp hbk,
    beq_iff_eq.mp hlv, iRel hr0 ht0, is1, is2, is3, is4, beq_iff_eq.mp hsel, is6, is7,
    hall, hdisj, hdead⟩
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
    withIDec4 slice[kl]? slice[kl + 1]? slice[kl + 3]? slice[kl + 4]? fun dk0 dk1 dk3 dk4 =>
    let sW0 := dk0.s0; let sWstk := dk0.s1; let sQ := dk0.s2; let sCref := dk1.s0
    let sP := dk3.s0; let sEnd := dk3.s1; let backPcK := dk3.pc; let endPcK := dk4.pc
    let gKl := dk0.tag == 30 && dk1.tag == 31 && dk1.s1 == sWstk && dk1.s2 == sQ &&
      (slice[kl + 2]? == some (.addI sQ sQ 2 0xffffffffffffffff)) &&
      dk3.tag == 11 && dk4.tag == 32
    if gKl && e ≤ backPcK.toNat && e ≤ endPcK.toNat &&
        backPcK.toNat - e + 5 < slice.size && endPcK.toNat - e < slice.size then
      let st := backPcK.toNat - e; let endOff := endPcK.toNat - e
      withIDec2 slice[st + 1]? slice[st + 4]? fun ds1 ds4 =>
      let binMask := ds1.u0; let binPc := ds1.pc; let sVals := ds4.s0; let klPc := ds4.pc
      let gSt := (slice[st]? == some (.ld4x sW0 sWstk sP 0 0xffffffff)) &&
        ds1.tag == 33 && ds1.s0 == sW0 &&
        (slice[st + 2]? == some (.ld4x sCref sWstk sP 4 0xffffffff)) &&
        (slice[st + 3]? == some (.addI sP sP 2 0xffffffffffffffff)) &&
        ds4.tag == 3 && ds4.s1 == sW0
      if gSt && e ≤ binPc.toNat && klPc.toNat == e + kl && binPc.toNat - e + 7 < slice.size then
        let bin := binPc.toNat - e
        withIDec4 slice[bin + 1]? slice[bin + 2]? slice[bin + 3]? slice[bin + 6]?
          fun db1 db2 db3 db6 =>
        let sBlk := db1.s0; let litMask := db1.u0; let sVptr := db2.s0
        let sBv := db3.s0; let blPc := db6.pc
        indCommArg? db2.s1 db2.s2 sBlk >>= fun sValsB =>
        let gBin := (slice[bin]? == some (.addI sP sP 1 0xffffffffffffffff)) &&
          db1.tag == 28 && db1.s1 == sW0 && db2.tag == 12 && db3.tag == 17 && db3.s1 == sVptr &&
          (slice[bin + 4]? == some (.st4x sW0 sWstk sQ 0)) &&
          (slice[bin + 5]? == some (.addI sQ sQ 1 0xffffffffffffffff)) &&
          db6.tag == 34 && db6.s0 == sBv
        if gBin && sValsB == sVals && e ≤ blPc.toNat && blPc.toNat - e + 1 < slice.size then
          let bl := blPc.toNat - e; let largeUnsatOff := st + 5; let binUnsatOff := bin + 7
          let allSlots : List Slot := [sP, sQ, sEnd, sWstk, sVals, sW0, sCref, sBlk, sVptr, sBv]
          let lLive := liveIn.getD largeUnsatOff #[]; let bLive := liveIn.getD binUnsatOff #[]
          let eLive := liveIn.getD endOff #[]
          let gFin := (slice[bl]? == some (.jult sP sEnd backPcK)) &&
            (slice[bl + 1]? == some (.jmp endPcK)) &&
            lLive.size == ns && bLive.size == ns && eLive.size == ns &&
            allSlots.all (·.toNat < ns) && indSlotsAllDistinct allSlots &&
            indWatchSkipDead lLive bLive eLive sW0 sCref sBlk sVptr sBv
          if gFin then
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
  unfold checkIndWatchSkipAt at h; obtain ⟨hpreF, h⟩ := km_ite_none h
  have hkl4 : kl + 4 < slice.size :=
    Nat.lt_of_not_ge (of_decide_eq_false (Bool.or_eq_false_iff.mp hpreF).2)
  refine withIDec4_elim h fun dk0 dk1 dk3 dk4 hrk0 hrk1 hrk3 hrk4 h =>
    ind_dite_elim h fun hStC h =>
    withIDec2_elim h fun ds1 ds4 hrs1 hrs4 h =>
    ind_dite_elim h fun hBinC h =>
    withIDec4_elim h fun db1 db2 db3 db6 hrb1 hrb2 hrb3 hrb6 h =>
    km_bind1 h fun sValsB hcomm h => ind_dite_elim h fun hBlC h => ?_
  obtain ⟨hFin, hwsEq⟩ := km_ite_some h
  refine iba5 hStC fun hgKl hBackLe hEndLe hStLt _ =>
    iba7 hgKl fun htk0 htk1 hk1a hk1b hk2 htk3 htk4 =>
    iba4 hBinC fun hgSt hBinLe hKlEq hBinLt =>
    iba7 hgSt fun hs0 hts1 hs1a hs2 hs3 hts4 hs4a =>
    iba4 hBlC fun hgBin hvEq hBlLe hBlLt =>
    iba10 hgBin fun hb0 htb1 hb1a htb2 htb3 hb3a hb4 hb5 htb6 hb6a =>
    iba8 hFin fun hbl0 hbl1 hLSz hBSz hESz hall hdist hdead => ?_
  have ik1 : slice[kl + 1]? = _ := iRel hrk1 htk1
  rw [beq_iff_eq.mp hk1a, beq_iff_eq.mp hk1b] at ik1
  have is1 : slice[dk3.pc.toNat - fn.entry.toNat + 1]? = _ := iRel hrs1 hts1
  rw [beq_iff_eq.mp hs1a] at is1
  have is4 : slice[dk3.pc.toNat - fn.entry.toNat + 4]? = _ := iRel hrs4 hts4
  rw [beq_iff_eq.mp hs4a] at is4
  have ib1 : slice[ds1.pc.toNat - fn.entry.toNat + 1]? = _ := iRel hrb1 htb1
  rw [beq_iff_eq.mp hb1a] at ib1
  have ib3 : slice[ds1.pc.toNat - fn.entry.toNat + 3]? = _ := iRel hrb3 htb3
  rw [beq_iff_eq.mp hb3a] at ib3
  have ib6 : slice[ds1.pc.toNat - fn.entry.toNat + 6]? = _ := iRel hrb6 htb6
  rw [beq_iff_eq.mp hb6a] at ib6
  rw [beq_iff_eq.mp hvEq] at hcomm
  rw [← hwsEq]
  exact ⟨_, _, _, ds1.pc, ds4.pc, db6.pc, dk3.pc, dk4.pc, dk3.pc, db2.s1, db2.s2, rfl, rfl, rfl,
    idec_0 hStLt, hkl4, idec_0 hBinLt, idec_0 hBlLt, (Nat.add_sub_of_le (idec_0 hBinLe)).symm,
    beq_iff_eq.mp hKlEq, (Nat.add_sub_of_le (idec_0 hBlLe)).symm,
    (Nat.add_sub_of_le (idec_0 hBackLe)).symm, (Nat.add_sub_of_le (idec_0 hBackLe)).symm,
    (Nat.add_sub_of_le (idec_0 hEndLe)).symm, beq_iff_eq.mp hs0, is1, beq_iff_eq.mp hs2,
    beq_iff_eq.mp hs3, is4, iRel hrk0 htk0, ik1, beq_iff_eq.mp hk2, iRel hrk3 htk3,
    iRel hrk4 htk4, beq_iff_eq.mp hb0, ib1, iRel hrb2 htb2, ib3, beq_iff_eq.mp hb4,
    beq_iff_eq.mp hb5, ib6, beq_iff_eq.mp hbl0, beq_iff_eq.mp hbl1, hcomm, hall, hdist,
    beq_iff_eq.mp hLSz, beq_iff_eq.mp hBSz, beq_iff_eq.mp hESz, hdead⟩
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
  have hb (k : Nat) (hk : k ≤ 7) (h' : (Frame.slotOff s2).toNat + k < _) :
      (hi.usetUInt64LE (Frame.slotOff s1) v hst)[(Frame.slotOff s2).toNat + k]'h' =
        hi[(Frame.slotOff s2).toNat + k]'(by rw [ByteArray.size_usetUInt64LE] at h'; exact h') := by
    rw [ByteArray.getElem_usetUInt64LE]
    have hnot : ¬ ((Frame.slotOff s1).toNat ≤ (Frame.slotOff s2).toNat + k ∧
        (Frame.slotOff s2).toNat + k < (Frame.slotOff s1).toNat + 8) := by omega
    rw [ite_eq_right hnot]
  have h0 (h' : (Frame.slotOff s2).toNat < _) :
      (hi.usetUInt64LE (Frame.slotOff s1) v hst)[(Frame.slotOff s2).toNat]'h' =
        hi[(Frame.slotOff s2).toNat]'(by rw [ByteArray.size_usetUInt64LE] at h'; exact h') :=
    hb 0 (by decide) h'
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), hb 4 (by decide),
    hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
public theorem ind_vis_add_ne {vis0 : UInt64} {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 65536) :
    vis0 + UInt64.ofNat k ≠ vis0 := by
  intro heq; have h := congrArg UInt64.toNat heq; have hv := vis0.toNat_lt
  have hkN : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, hkN] at h; by_cases hlt : vis0.toNat + k < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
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
decreasing_by exact ind_u64_add1_dec_idx32 hnw (by assumption)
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
  subst hszEq
  have hmaxNotLt : ¬ ((0xffffffffffffffff : UInt64) < lim) := fun h =>
    Nat.not_lt_of_gt (UInt64.lt_iff_toNat_lt.mp hlimMax) (UInt64.lt_iff_toNat_lt.mp h)
  have hmaxNe : (0xffffffffffffffff : UInt64) ≠ lim := fun h =>
    Nat.ne_of_gt (UInt64.lt_iff_toNat_lt.mp hlimMax) (congrArg UInt64.toNat h)
  have mkFail (hN : indU32U8Core idx32 hasOff cmpKind arr tbl off lim imm mem hsz i = none) :
      IndU32U8IdxSpec idx32 hasOff cmpKind arr tbl off lim imm mem.size.toUInt64 mem hsz rfl i
        0xffffffffffffffff :=
    ⟨fun h => absurd h hmaxNotLt, fun h => absurd h hmaxNotLt, fun h => absurd h hmaxNotLt,
     fun h => absurd h hmaxNe, fun h => absurd h hmaxNe, fun h => absurd h hmaxNe, fun _ _ => hN⟩
  let a4 := indU32Addr arr (if hasOff then off + i else i)
  rw [indU32U8IdxFast]; dsimp only
  by_cases h4 : indAddr4Ok mem.size.toUInt64 a4 = true; rotate_left
  · rw [dite_eq_right h4]; exact mkFail (by rw [indU32U8Core, dite_eq_right h4])
  rw [dite_eq_left h4]
  let cand := ld4 mem a4.toUSize (indAddr4Ok_lt hsz h4) hsz
  by_cases h1 : indAddr1Ok mem.size.toUInt64 (tbl + cand) = true; rotate_left
  · rw [dite_eq_right h1]
    exact mkFail (by rw [indU32U8Core, dite_eq_left h4, dite_eq_right h1])
  rw [dite_eq_left h1]
  by_cases hhit : indU8Hit cmpKind imm (ld1 mem (tbl + cand).toUSize (indAddr1Ok_lt hsz h1)) = true
  · rw [ite_eq_left hhit]
    have hiNe : i ≠ lim := fun h => UInt64.lt_irrefl lim (h ▸ hlti)
    refine ⟨fun _ => h4, fun _ _ => h1, fun _ _ _ => ?_, fun h => absurd h hiNe,
      fun h => absurd h hiNe, fun h => absurd h hiNe, fun h => absurd hlti h⟩
    rw [indU32U8Core, dite_eq_left h4, dite_eq_left h1, ite_eq_left hhit]
  rw [ite_eq_right hhit]
  by_cases hnw : (if idx32 then i < 0xffffffff else i < 0xffffffffffffffff); rotate_left
  · rw [dite_eq_right hnw]
    exact mkFail (by rw [indU32U8Core, dite_eq_left h4, dite_eq_left h1, ite_eq_right hhit,
      dite_eq_right hnw])
  rw [dite_eq_left hnw]
  by_cases hlt : i + 1 < lim
  · rw [ite_eq_left hlt]
    have hrec := indU32U8IdxFast_spec idx32 hasOff cmpKind arr tbl off lim imm mem.size.toUInt64
      mem hsz rfl (i + 1) hlt hlimMax
    have hcore : indU32U8Core idx32 hasOff cmpKind arr tbl off lim imm mem hsz i =
        indU32U8Core idx32 hasOff cmpKind arr tbl off lim imm mem hsz (i + 1) := by
      conv => lhs; rw [indU32U8Core]
      rw [dite_eq_left h4, dite_eq_left h1, ite_eq_right hhit, dite_eq_left hnw, dite_eq_left hlt]
    unfold IndU32U8IdxSpec at hrec ⊢; rw [hcore]; exact hrec
  · rw [ite_eq_right hlt]
    have hstep := ind_u64_add1_toNat hlti
    have h1' : i.toNat < lim.toNat := hlti; have h2' : ¬ (i + 1).toNat < lim.toNat := hlt
    have hi1Eq : i + 1 = lim := UInt64.toNat.inj (by omega)
    have hsub : lim - 1 = i := UInt64.toNat.inj (by
      rw [UInt64.toNat_sub_of_le lim 1 (UInt64.le_iff_toNat_le.mpr (by
        change 1 ≤ lim.toNat; omega))]; change lim.toNat - 1 = i.toNat; omega)
    rw [hi1Eq]; have hnotLt : ¬ (lim < lim) := Nat.lt_irrefl _
    refine ⟨fun h => absurd h hnotLt, fun h => absurd h hnotLt, fun h => absurd h hnotLt,
      fun _ => hsub ▸ h4, fun _ _ => hsub ▸ h1, fun _ _ _ => ?_, fun _ hne => absurd rfl hne⟩
    rw [indU32U8Core, dite_eq_left h4, dite_eq_left h1, ite_eq_right hhit, dite_eq_left hnw,
      dite_eq_right hlt, hi1Eq]; simp only [hsub]
termination_by lim.toNat - i.toNat
decreasing_by exact ind_u64_add1_dec (UInt64.lt_trans hlti hlimMax) hlt
end
end LeanQbe.T.FastInterp
