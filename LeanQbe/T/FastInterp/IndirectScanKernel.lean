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
  deriving DecidableEq, Repr, BEq, Inhabited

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
  deriving DecidableEq, Repr, BEq, Inhabited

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
  | .i32AbsScan d => d.headerOff
  | .i32AbsClear d => d.headerOff
  | .u32U32Count d => d.headerOff
  | .link32U8 d => d.headerOff

/-- Exit offsets of any `IndirectScanDesc`. -/
@[inline] def IndirectScanDesc.exitOffs : IndirectScanDesc → List Nat
  | .u32U8 d => [d.foundOff, d.exitOff]
  | .i32AbsScan d =>
    if d.sUnit?.isSome then [d.nonNegOff, d.zeroOff, d.failOff]
    else [d.nonNegOff, d.zeroOff]
  | .i32AbsClear d => [d.exitOff]
  | .u32U32Count d => [d.exitSkipOff, d.exitHitOff]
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
        else none
    else none
  else none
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
                    else .fallback hi mem
            else .fallback hi mem
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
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
                else .fallback hi mem
              else .fallback hi mem
            else .fallback hi mem
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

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
  have hchk' := hchk
  unfold indAbsClearCheck at hchk'
  simp only [hlt, ↓reduceDIte] at hchk'
  split at hchk'
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
    have hltN : q.toNat < pEnd.toNat := hlt
    have hp0qN : p0.toNat ≤ q.toNat := hp0q
    have hno : q.toNat + 4 < 2 ^ 64 := by have := pEnd.toNat_lt; omega
    have hstepN : (q + 4).toNat = q.toNat + 4 := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
    have hmodNext : (pEnd.toNat - (q + 4).toNat) % 4 = 0 := by omega
    have hp0Next : p0 ≤ q + 4 := UInt64.le_iff_toNat_le.mpr (by omega)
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
      have hpaU : pa < mem.size.toUInt64 := by
        simpa [indAddr1Ok, decide_eq_true_eq] using h1
      exact Nat.lt_of_lt_of_eq hpaU hszNat
    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
    have hpaUsz : pa.toUSize.toNat = pa.toNat := by
      rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (by omega)
    have hdisj : pa.toNat < p0.toNat ∨ pEnd.toNat ≤ pa.toNat := by
      dsimp only [pa]; rw [hld]; exact hcond.2
    refine ⟨p0, mem0, hsz0, hend0, hmodNext, hp0Next, hsz1.trans hszEq, hchk', ?_⟩
    intro k hk hk0 hklo hkhi
    have hne : pa.toUSize.toNat ≠ k := by omega
    have hkm : k < mem.size := by rw [← hsz1]; exact hk
    have hget : mem1[k]'hk = mem[k]'hkm := by
      dsimp only [mem1, st1]
      change (mem.data.set pa.toUSize.toNat 0 hpaLt)[k]'(by
        simp only [Array.size_set]; exact hkm) = mem.data[k]'hkm
      exact Array.getElem_set_ne hpaLt hkm hne
    exact hget.trans (hagree k hkm hk0 (by omega) hkhi)
  · cases hchk'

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
            else .fallback hi mem
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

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
        else none
      else none
    else
      if hnw : i < 0xffffffffffffffff then
        let i1 := i + 1
        if _hlt : i1 < lim then
          indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz i1 acc
        else some (false, i1, acc)
      else none
  else none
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
                  else .fallback hi mem
                else .fallback hi mem
              else .fallback hi mem
            else .fallback hi mem
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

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
            else none
        else none
      else none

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
                          else .fallback hi mem
                    else .fallback hi mem
                  else .fallback hi mem
                else .fallback hi mem
              else .fallback hi mem
            else .fallback hi mem
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem

/-- Unified flat-frame executor for `IndirectScanDesc` (`subop = 6`). -/
@[noinline] def execIndirectScanHi (desc : @& IndirectScanDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  match desc with
  | .u32U8 d => execIndU32U8Hi d hi mem hhi
  | .i32AbsScan d => execIndI32AbsScanHi d hi mem hhi
  | .i32AbsClear d => execIndI32AbsClearHi d hi mem hhi
  | .u32U32Count d => execIndU32U32CountHi d hi mem hhi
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
    split at h
    · cases h
    · exact execInd_fallback_ite h fun _ h => by cases h
  | i32AbsScan d =>
    unfold execIndirectScanHi execIndI32AbsScanHi at h; dsimp only at h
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
    unfold execIndirectScanHi execIndU32U32CountHi at h; dsimp only at h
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
    split at h
    · cases h
    · exact execInd_fallback_ite h fun _ h => by cases h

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
              else none
            else none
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
              else none
            else none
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
            else none
        else none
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
          else none
        else none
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
                else none
              else none
            | _, _, _, _ => none
          else none
        else none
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
                else none
              else none
            | none => none
          | _, _, _, _, _, _, _ => none
        else none
      else none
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

public theorem ind_usize_toUInt64 {mem : ByteArray} (hsz : mem.size < USize.size) :
    mem.usize.toUInt64 = mem.size.toUInt64 := by
  have h1 : mem.usize.toNat = mem.size := by
    rw [ByteArray.usize, USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt hsz]
  have h64 : USize.size ≤ 2 ^ 64 := USize.size_le
  apply UInt64.toNat.inj
  show mem.usize.toUInt64.toNat = mem.size.toUInt64.toNat
  rw [USize.toNat_toUInt64, h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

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
  have hmaxNotLt : ¬ ((0xffffffffffffffff : UInt64) < lim) := by
    have : lim.toNat < (0xffffffffffffffff : UInt64).toNat := hlimMax
    exact fun h => by have : (0xffffffffffffffff : UInt64).toNat < lim.toNat := h; omega
  have hmaxNe : (0xffffffffffffffff : UInt64) ≠ lim := by
    intro h; have := congrArg UInt64.toNat h
    have : lim.toNat < (0xffffffffffffffff : UInt64).toNat := hlimMax; omega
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
            have h1' : i.toNat < lim.toNat := hlti
            have h2' : lim.toNat < 0xffffffffffffffff := hlimMax; omega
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
            unfold IndU32U8IdxSpec at hrec ⊢
            rw [hcore]; exact hrec
          · rw [ite_eq_right hlt]
            have h1' : i.toNat < lim.toNat := hlti
            have h2' : ¬ (i + 1).toNat < lim.toNat := hlt
            have hi1Eq : i + 1 = lim := UInt64.toNat.inj (by omega)
            have hsub : lim - 1 = i := by
              apply UInt64.toNat.inj
              have hge1 : (1 : UInt64) ≤ lim := UInt64.le_iff_toNat_le.mpr (by
                change 1 ≤ lim.toNat; omega)
              rw [UInt64.toNat_sub_of_le lim 1 hge1]; change lim.toNat - 1 = i.toNat; omega
            rw [hi1Eq]
            have hnotLt : ¬ (lim < lim) := Nat.lt_irrefl _
            refine ⟨fun h => absurd h hnotLt, fun h => absurd h hnotLt, fun h => absurd h hnotLt,
              fun _ => hsub ▸ h4, fun _ _ => hsub ▸ h1, fun _ _ _ => ?_,
              fun _ hne => absurd rfl hne⟩
            rw [indU32U8Core, dite_eq_left (hszEq ▸ h4), dite_eq_left (hszEq ▸ h1),
              ite_eq_right hhit, dite_eq_left hnw, dite_eq_right hlt, hi1Eq]
            simp only [hsub]
        · rw [dite_eq_right hnw]
          refine ⟨fun h => absurd h hmaxNotLt, fun h => absurd h hmaxNotLt,
            fun h => absurd h hmaxNotLt, fun h => absurd h hmaxNe,
            fun h => absurd h hmaxNe, fun h => absurd h hmaxNe, fun _ _ => ?_⟩
          rw [indU32U8Core, dite_eq_left (hszEq ▸ h4), dite_eq_left (hszEq ▸ h1),
            ite_eq_right hhit, dite_eq_right hnw]
    · rw [dite_eq_right h1]
      refine ⟨fun h => absurd h hmaxNotLt, fun h => absurd h hmaxNotLt,
        fun h => absurd h hmaxNotLt, fun h => absurd h hmaxNe,
        fun h => absurd h hmaxNe, fun h => absurd h hmaxNe, fun _ _ => ?_⟩
      rw [indU32U8Core, dite_eq_left (hszEq ▸ h4), dite_eq_right (hszEq ▸ h1)]
  · rw [dite_eq_right h4]
    refine ⟨fun h => absurd h hmaxNotLt, fun h => absurd h hmaxNotLt,
      fun h => absurd h hmaxNotLt, fun h => absurd h hmaxNe,
      fun h => absurd h hmaxNe, fun h => absurd h hmaxNe, fun _ _ => ?_⟩
    rw [indU32U8Core, dite_eq_right (hszEq ▸ h4)]
termination_by lim.toNat - i.toNat
decreasing_by
  have _ : i.toNat < lim.toNat := hlti
  have _ : lim.toNat < (0xffffffffffffffff : UInt64).toNat := hlimMax
  have h1u : (1 : UInt64).toNat = 1 := rfl
  have _ : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1u]; exact Nat.mod_eq_of_lt (by omega)
  have _ : (i + 1).toNat < lim.toNat := hlt
  omega

/-- Non-CPS zero-allocation Mode B1 (`i32_abs_i8_scan`) loop returning a single unboxed `UInt64`
pointer `pF` (`0xffffffffffffffff` -> fallback; otherwise final-step pointer `pF`). -/
def indI32AbsScanPtrFast (vb sz : UInt64) (hasUnit : Bool) (unitVal : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (fuel : UInt32) (p lit32 : UInt64) : UInt64 :=
  if h0 : fuel == 0 then 0xffffffffffffffff
  else
    let lit := indSext32 lit32
    let sign := indAshr63 lit
    let idx := vb + ((lit ^^^ sign) - sign)
    if h1 : indAddr1Ok sz idx then
      let raw := ld1 mem idx.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
      let valOut := (indSext8 raw ^^^ sign) - sign
      if indIsNeg64 valOut then
        if hasUnit && unitVal == 0 - lit then p
        else
          let p1 := p + 4
          if h4 : indAddr4Ok sz p1 then
            let nxt := ld4 mem p1.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz
            if nxt != 0 then
              indI32AbsScanPtrFast vb sz hasUnit unitVal mem hsz hszEq (fuel - 1) p1 nxt
            else p
          else 0xffffffffffffffff
      else p
    else 0xffffffffffffffff
termination_by fuel.toNat
decreasing_by have := ind_u32_sub1_eq h0; omega

/-- Constructive specification of `indI32AbsScanPtrFast` when `p + 4 * fuel ≤ 0xfffffffffff80000`.
-/
def IndI32AbsScanPtrSpec (vb sz : UInt64) (hasUnit : Bool) (unitVal : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (fuel : UInt32) (p0 lit320 p lit32 pF : UInt64) : Prop :=
  (pF = 0xffffffffffffffff →
    indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hsz fuel.toNat p lit32 =
      none) ∧
  (pF ≠ 0xffffffffffffffff → pF ≠ p0 → indAddr4Ok sz pF = true) ∧
  (pF ≠ 0xffffffffffffffff → ∀ (h4 : pF ≠ p0 → indAddr4Ok sz pF = true),
    let lit32F := if hpeq : pF == p0 then lit320
      else ld4 mem pF.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4 (by simpa using hpeq))) hsz
    let lit := indSext32 lit32F
    let sign := indAshr63 lit
    let idx := vb + ((lit ^^^ sign) - sign)
    indAddr1Ok sz idx = true) ∧
  (pF ≠ 0xffffffffffffffff → ∀ (h4 : pF ≠ p0 → indAddr4Ok sz pF = true)
    (h1 : indAddr1Ok sz (vb + ((indSext32 (if hpeq : pF == p0 then lit320
        else ld4 mem pF.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4 (by simpa using hpeq))) hsz) ^^^
        indAshr63 (indSext32 (if hpeq : pF == p0 then lit320
        else ld4 mem pF.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4 (by simpa using hpeq))) hsz))) -
        indAshr63 (indSext32 (if hpeq : pF == p0 then lit320
        else ld4 mem pF.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4 (by simpa using hpeq))) hsz)))) =
      true),
    let lit32F := if hpeq : pF == p0 then lit320
      else ld4 mem pF.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4 (by simpa using hpeq))) hsz
    let lit := indSext32 lit32F
    let sign := indAshr63 lit
    let idx := vb + ((lit ^^^ sign) - sign)
    let raw := ld1 mem idx.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
    let valOut := (indSext8 raw ^^^ sign) - sign
    let p1 := pF + 4
    indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hsz fuel.toNat p lit32 =
      if indIsNeg64 valOut then
        if hasUnit && unitVal == 0 - lit then
          some (.fail, p1, 0 - lit, lit, sign, idx, valOut)
        else
          some (.zero, p1, 0, lit, sign, idx, valOut)
      else
        some (.nonNeg, p1, lit32F, lit, sign, idx, valOut))

public theorem indI32AbsScanPtrFast_spec (vb sz : UInt64) (hasUnit : Bool) (unitVal : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (fuel : UInt32) (p0 lit320 p lit32 : UInt64)
    (hp0 : p0 ≤ p) (hbound : p.toNat + 4 * fuel.toNat ≤ 0xfffffffffff80000)
    (h0eq : p = p0 → lit32 = lit320)
    (h4p : p ≠ p0 → indAddr4Ok sz p = true)
    (hlitp : ∀ (hne : p ≠ p0),
      lit32 = ld4 mem p.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4p hne)) hsz) :
    IndI32AbsScanPtrSpec vb sz hasUnit unitVal mem hsz hszEq fuel p0 lit320 p lit32
      (indI32AbsScanPtrFast vb sz hasUnit unitVal mem hsz hszEq fuel p lit32) := by
  have hrecLit : ∀ (h4' : p ≠ p0 → indAddr4Ok sz p = true),
      (if hpeq : p == p0 then lit320
       else ld4 mem p.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4' (by simpa using hpeq))) hsz) =
      lit32 := by
    intro h4'
    by_cases hpeq : (p == p0) = true
    · simp only [hpeq, ↓reduceDIte]; exact (h0eq (beq_iff_eq.mp hpeq)).symm
    · rw [dite_eq_right hpeq]
      exact (hlitp (fun h => hpeq (beq_iff_eq.mpr h))).symm
  rw [indI32AbsScanPtrFast]
  by_cases h0 : (fuel == 0) = true
  · rw [dite_eq_left h0]
    have hf : fuel.toNat = 0 := congrArg UInt32.toNat (beq_iff_eq.mp h0)
    refine ⟨fun _ => by rw [hf]; rfl,
      fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h⟩
  · rw [dite_eq_right h0]
    have hfEq : fuel.toNat = (fuel - 1).toNat + 1 := ind_u32_sub1_eq h0
    have hpNeMax : p ≠ 0xffffffffffffffff := by
      intro h; have := congrArg UInt64.toNat h
      change p.toNat = 0xffffffffffffffff at this; omega
    dsimp only
    by_cases h1 : indAddr1Ok sz (vb + ((indSext32 lit32 ^^^ indAshr63 (indSext32 lit32)) -
        indAshr63 (indSext32 lit32))) = true
    · rw [dite_eq_left h1]
      by_cases hneg : indIsNeg64 ((indSext8 (ld1 mem
          (vb + ((indSext32 lit32 ^^^ indAshr63 (indSext32 lit32)) -
            indAshr63 (indSext32 lit32))).toUSize
          (indAddr1Ok_lt hsz (hszEq ▸ h1))) ^^^ indAshr63 (indSext32 lit32)) -
          indAshr63 (indSext32 lit32)) = true
      · rw [ite_eq_left hneg]
        by_cases hu : (hasUnit && unitVal == 0 - indSext32 lit32) = true
        · rw [ite_eq_left hu]
          have ⟨hhas, heq⟩ : hasUnit = true ∧ (unitVal == 0 - indSext32 lit32) = true :=
            Bool.and_eq_true_iff.mp hu
          refine ⟨fun h => absurd h hpNeMax, fun _ => h4p,
            fun _ h4' => by simp only [hrecLit h4']; exact h1,
            fun _ h4' _ => ?_⟩
          simp only [hrecLit h4', hneg, hu, ↓reduceIte]
          rw [hfEq]; conv => lhs; unfold indI32AbsScanCore
          rw [dite_eq_left (hszEq ▸ h1), ite_eq_left hneg, ite_eq_left hhas]
          dsimp only; rw [ite_eq_left heq]
        · rw [ite_eq_right hu]
          by_cases h4 : indAddr4Ok sz (p + 4) = true
          · rw [dite_eq_left h4]
            by_cases hnz : (ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz != 0) =
                true
            · rw [ite_eq_left hnz]
              have hp1Nat : (p + 4).toNat = p.toNat + 4 := by
                rw [UInt64.toNat_add]; change (p.toNat + 4) % 2 ^ 64 = p.toNat + 4
                exact Nat.mod_eq_of_lt (by omega)
              have hp0N : p0.toNat ≤ p.toNat := hp0
              have hrec := indI32AbsScanPtrFast_spec vb sz hasUnit unitVal mem hsz hszEq
                (fuel - 1) p0 lit320 (p + 4)
                (ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz)
                (UInt64.le_iff_toNat_le.mpr (by omega))
                (by omega)
                (fun heq => by have := congrArg UInt64.toNat heq; omega)
                (fun _ => h4)
                (fun _ => rfl)
              have hcore : indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hsz
                  fuel.toNat p lit32 =
                  indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hsz
                    (fuel - 1).toNat (p + 4)
                    (ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz) := by
                rw [hfEq]; conv => lhs; unfold indI32AbsScanCore
                rw [dite_eq_left (hszEq ▸ h1), ite_eq_left hneg]
                cases hasUnit
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [dite_eq_left (hszEq ▸ h4), ite_eq_left hnz]
                · have hne : ¬ (unitVal == 0 - indSext32 lit32) = true := by simpa using hu
                  simp only [↓reduceIte]
                  rw [ite_eq_right hne, dite_eq_left (hszEq ▸ h4), ite_eq_left hnz]
              unfold IndI32AbsScanPtrSpec at hrec ⊢
              rw [hcore]; exact hrec
            · rw [ite_eq_right hnz]
              have hzero : ld4 mem (p + 4).toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz = 0 := by
                simpa using hnz
              refine ⟨fun h => absurd h hpNeMax, fun _ => h4p,
                fun _ h4' => by simp only [hrecLit h4']; exact h1,
                fun _ h4' _ => ?_⟩
              simp only [hrecLit h4', hneg, hu, Bool.false_eq_true, ↓reduceIte]
              rw [hfEq]; conv => lhs; unfold indI32AbsScanCore
              rw [dite_eq_left (hszEq ▸ h1), ite_eq_left hneg]
              cases hasUnit
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [dite_eq_left (hszEq ▸ h4), ite_eq_right hnz, hzero]
              · have hne : ¬ (unitVal == 0 - indSext32 lit32) = true := by simpa using hu
                simp only [↓reduceIte]
                rw [ite_eq_right hne, dite_eq_left (hszEq ▸ h4), ite_eq_right hnz, hzero]
          · rw [dite_eq_right h4]
            refine ⟨fun _ => ?_, fun h => absurd rfl h, fun h => absurd rfl h,
              fun h => absurd rfl h⟩
            rw [hfEq]; conv => lhs; unfold indI32AbsScanCore
            rw [dite_eq_left (hszEq ▸ h1), ite_eq_left hneg]
            cases hasUnit
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [dite_eq_right (hszEq ▸ h4)]
            · have hne : ¬ (unitVal == 0 - indSext32 lit32) = true := by simpa using hu
              simp only [↓reduceIte]
              rw [ite_eq_right hne, dite_eq_right (hszEq ▸ h4)]
      · rw [ite_eq_right hneg]
        refine ⟨fun h => absurd h hpNeMax, fun _ => h4p,
          fun _ h4' => by simp only [hrecLit h4']; exact h1,
          fun _ h4' _ => ?_⟩
        simp only [hrecLit h4', hneg, Bool.false_eq_true, ↓reduceIte]
        rw [hfEq]; conv => lhs; unfold indI32AbsScanCore
        rw [dite_eq_left (hszEq ▸ h1), ite_eq_right hneg]
    · rw [dite_eq_right h1]
      refine ⟨fun _ => ?_, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h⟩
      rw [hfEq]; conv => lhs; unfold indI32AbsScanCore
      rw [dite_eq_right (hszEq ▸ h1)]
termination_by fuel.toNat
decreasing_by have := ind_u32_sub1_eq h0; omega

/-- Non-CPS zero-allocation Mode C (`u32_u32_count`) loop returning the updated frame `ByteArray`
directly (`hi` unchanged iff fallback). -/
def indU32U32CountHiFast (sIdx sAcc : Slot)
    (base1 off1 bound base2 off2 imm maskAcc lim sz : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsIdx : sIdx.toNat * 8 + 7 < hiSz) (hsAcc : sAcc.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (i acc : UInt64) : ByteArray :=
  let a1 := indU32Addr base1 (off1 + i)
  if h1 : indAddr4Ok sz a1 then
    let c := ld4 mem a1.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz
    if c < bound then
      let a2 := indU32Addr base2 (off2 + c)
      if h2 : indAddr4Ok sz a2 then
        let w := ld4 mem a2.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h2)) hsz
        let acc1 := if w == imm then (acc + 1) &&& maskAcc else acc
        if hnw : i < 0xffffffffffffffff then
          let i1 := i + 1
          if i1 < lim then
            indU32U32CountHiFast sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
              mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i1 acc1
          else
            let r1 := indSetSz hiSz hlim hi hhiSz sIdx i1 hsIdx
            (indSetSz hiSz hlim r1.1 r1.2 sAcc acc1 hsAcc).1
        else hi
      else hi
    else
      if hnw : i < 0xffffffffffffffff then
        let i1 := i + 1
        if i1 < lim then
          indU32U32CountHiFast sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
            mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i1 acc
        else
          let r1 := indSetSz hiSz hlim hi hhiSz sIdx i1 hsIdx
          (indSetSz hiSz hlim r1.1 r1.2 sAcc acc hsAcc).1
      else hi
  else hi
termination_by lim.toNat - i.toNat
decreasing_by all_goals exact ind_u64_add1_dec hnw (by assumption)

public theorem indU32U32CountHiFast_size (sIdx sAcc : Slot)
    (base1 off1 bound base2 off2 imm maskAcc lim sz : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsIdx : sIdx.toNat * 8 + 7 < hiSz) (hsAcc : sAcc.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (i acc : UInt64) :
    (indU32U32CountHiFast sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
      mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i acc).size = hiSz := by
  rw [indU32U32CountHiFast]; dsimp only
  by_cases h1 : indAddr4Ok sz (indU32Addr base1 (off1 + i)) = true
  · rw [dite_eq_left h1]
    by_cases hc : ld4 mem (indU32Addr base1 (off1 + i)).toUSize
        (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz < bound
    · rw [ite_eq_left hc]
      by_cases h2 : indAddr4Ok sz (indU32Addr base2 (off2 + ld4 mem
          (indU32Addr base1 (off1 + i)).toUSize (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz)) = true
      · rw [dite_eq_left h2]
        by_cases hnw : i < 0xffffffffffffffff
        · rw [dite_eq_left hnw]
          by_cases hlt : i + 1 < lim
          · rw [ite_eq_left hlt]
            exact indU32U32CountHiFast_size sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim
              sz mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz (i + 1) _
          · rw [ite_eq_right hlt]; exact (indSetSz hiSz hlim _ _ sAcc _ hsAcc).2
        · rw [dite_eq_right hnw]; exact hhiSz
      · rw [dite_eq_right h2]; exact hhiSz
    · rw [ite_eq_right hc]
      by_cases hnw : i < 0xffffffffffffffff
      · rw [dite_eq_left hnw]
        by_cases hlt : i + 1 < lim
        · rw [ite_eq_left hlt]
          exact indU32U32CountHiFast_size sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim
            sz mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz (i + 1) acc
        · rw [ite_eq_right hlt]; exact (indSetSz hiSz hlim _ _ sAcc _ hsAcc).2
      · rw [dite_eq_right hnw]; exact hhiSz
  · rw [dite_eq_right h1]; exact hhiSz
termination_by lim.toNat - i.toNat
decreasing_by all_goals exact ind_u64_add1_dec hnw hlt

/-- Constructive specification of `indU32U32CountHiFast`. -/
def IndU32U32CountHiSpec (sIdx sAcc : Slot)
    (base1 off1 bound base2 off2 imm maskAcc lim sz : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsIdx : sIdx.toNat * 8 + 7 < hiSz) (hsAcc : sAcc.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (i0 i acc : UInt64)
    (hi' : ByteArray) (hsz' : hi'.size = hiSz) : Prop :=
  let iF := Frame.get hi' sIdx (by unfold Frame.SlotOk; rw [hsz']; exact hsIdx)
    (by rw [hsz']; exact hlim)
  (iF = i0 → hi' = hi ∧
    indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz i acc = none) ∧
  (iF ≠ i0 → indAddr4Ok sz (indU32Addr base1 (off1 + (iF - 1))) = true) ∧
  (iF ≠ i0 → ∀ (h1 : indAddr4Ok sz (indU32Addr base1 (off1 + (iF - 1))) = true),
    let c := ld4 mem (indU32Addr base1 (off1 + (iF - 1))).toUSize
      (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz
    let hit := decide (c < bound)
    match indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz i acc with
    | none => False
    | some (hitC, iC, accC) =>
      hitC = hit ∧
      hi' = (indSetSz hiSz hlim (indSetSz hiSz hlim hi hhiSz sIdx iC hsIdx).1
        (indSetSz hiSz hlim hi hhiSz sIdx iC hsIdx).2 sAcc accC hsAcc).1)

public theorem indU32U32CountHiFast_spec (sIdx sAcc : Slot) (hneS : sIdx ≠ sAcc)
    (base1 off1 bound base2 off2 imm maskAcc lim sz : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsIdx : sIdx.toNat * 8 + 7 < hiSz) (hsAcc : sAcc.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (i0 i acc : UInt64)
    (hi0Get : Frame.get hi sIdx (by unfold Frame.SlotOk; rw [hhiSz]; exact hsIdx)
      (by rw [hhiSz]; exact hlim) = i0) (hge : i0 ≤ i) :
    IndU32U32CountHiSpec sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
      mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i0 i acc
      (indU32U32CountHiFast sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
        mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i acc)
      (indU32U32CountHiFast_size sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
        mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i acc) := by
  have hgetIdx : ∀ (v1 v2 : UInt64),
      let r1 := indSetSz hiSz hlim hi hhiSz sIdx v1 hsIdx
      let r2 := indSetSz hiSz hlim r1.1 r1.2 sAcc v2 hsAcc
      Frame.get r2.1 sIdx (by unfold Frame.SlotOk; rw [r2.2]; exact hsIdx)
        (by rw [r2.2]; exact hlim) = v1 := by
    intro v1 v2; dsimp only
    rw [indSetSz_get_other hneS.symm (hs2 := hsIdx), indSetSz_get_self]
  have hUnf := indU32U32CountHiFast.eq_1 sIdx sAcc base1 off1 bound base2 off2 imm maskAcc lim sz
    mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i acc
  unfold IndU32U32CountHiSpec; dsimp only
  by_cases h1 : indAddr4Ok sz (indU32Addr base1 (off1 + i)) = true
  · simp only [dite_eq_left h1] at hUnf
    by_cases hc : ld4 mem (indU32Addr base1 (off1 + i)).toUSize
        (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz < bound
    · simp only [ite_eq_left hc] at hUnf
      by_cases h2 : indAddr4Ok sz (indU32Addr base2 (off2 + ld4 mem
          (indU32Addr base1 (off1 + i)).toUSize (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz)) = true
      · simp only [dite_eq_left h2] at hUnf
        by_cases hnw : i < 0xffffffffffffffff
        · simp only [dite_eq_left hnw] at hUnf
          have hno : i.toNat + 1 < 2 ^ 64 := by
            have h1' : i.toNat < (0xffffffffffffffff : UInt64).toNat := hnw
            have h2' : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl; omega
          have h1u : (1 : UInt64).toNat = 1 := rfl
          have hstep : (i + 1).toNat = i.toNat + 1 := by
            rw [UInt64.toNat_add, h1u]; exact Nat.mod_eq_of_lt hno
          have hge0 : i0.toNat ≤ i.toNat := hge
          by_cases hlt : i + 1 < lim
          · simp only [ite_eq_left hlt] at hUnf
            have hrec := indU32U32CountHiFast_spec sIdx sAcc hneS base1 off1 bound base2 off2
              imm maskAcc lim sz mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i0 (i + 1)
              (if ld4 mem (indU32Addr base2 (off2 + ld4 mem (indU32Addr base1 (off1 + i)).toUSize
                  (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz)).toUSize
                  (indAddr4Ok_lt hsz (hszEq ▸ h2)) hsz == imm then (acc + 1) &&& maskAcc else acc)
              hi0Get (UInt64.le_iff_toNat_le.mpr (by omega))
            have hcore : indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz
                i acc = indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz
                (i + 1) (if ld4 mem (indU32Addr base2 (off2 + ld4 mem
                  (indU32Addr base1 (off1 + i)).toUSize
                  (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz)).toUSize
                  (indAddr4Ok_lt hsz (hszEq ▸ h2)) hsz == imm then (acc + 1) &&& maskAcc
                  else acc) := by
              conv => lhs; rw [indU32U32CountCore]
              rw [dite_eq_left (hszEq ▸ h1), ite_eq_left hc, dite_eq_left (hszEq ▸ h2),
                dite_eq_left hnw, dite_eq_left hlt]
            unfold IndU32U32CountHiSpec at hrec
            simp only [hUnf, hcore]; exact hrec
          · simp only [ite_eq_right hlt] at hUnf
            have hne : i + 1 ≠ i0 := fun heq => by
              have := congrArg UInt64.toNat heq; omega
            have hsub : i + 1 - 1 = i := by
              apply UInt64.toNat.inj
              have hge1 : (1 : UInt64) ≤ i + 1 := UInt64.le_iff_toNat_le.mpr (by
                change 1 ≤ (i + 1).toNat; omega)
              rw [UInt64.toNat_sub_of_le (i + 1) 1 hge1, hstep]
              change i.toNat + 1 - 1 = i.toNat; omega
            have hcore : indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz
                i acc = some (true, i + 1, if ld4 mem (indU32Addr base2 (off2 + ld4 mem
                  (indU32Addr base1 (off1 + i)).toUSize
                  (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz)).toUSize
                  (indAddr4Ok_lt hsz (hszEq ▸ h2)) hsz == imm then (acc + 1) &&& maskAcc
                  else acc) := by
              rw [indU32U32CountCore, dite_eq_left (hszEq ▸ h1), ite_eq_left hc,
                dite_eq_left (hszEq ▸ h2), dite_eq_left hnw, dite_eq_right hlt]
            simp only [hUnf, hgetIdx, hcore]
            refine ⟨fun h => absurd h hne, fun _ => by rw [hsub]; exact h1, fun _ _ => ?_⟩
            simp only [hsub, decide_eq_true hc, and_self]
        · simp only [dite_eq_right hnw] at hUnf
          have hcore : indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz
              i acc = none := by
            rw [indU32U32CountCore, dite_eq_left (hszEq ▸ h1), ite_eq_left hc,
              dite_eq_left (hszEq ▸ h2), dite_eq_right hnw]
          simp only [hUnf, hi0Get, hcore]
          exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h, fun h => absurd rfl h⟩
      · simp only [dite_eq_right h2] at hUnf
        have hcore : indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz
            i acc = none := by
          rw [indU32U32CountCore, dite_eq_left (hszEq ▸ h1), ite_eq_left hc,
            dite_eq_right (hszEq ▸ h2)]
        simp only [hUnf, hi0Get, hcore]
        exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h, fun h => absurd rfl h⟩
    · simp only [ite_eq_right hc] at hUnf
      by_cases hnw : i < 0xffffffffffffffff
      · simp only [dite_eq_left hnw] at hUnf
        have hno : i.toNat + 1 < 2 ^ 64 := by
          have h1' : i.toNat < (0xffffffffffffffff : UInt64).toNat := hnw
          have h2' : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl; omega
        have h1u : (1 : UInt64).toNat = 1 := rfl
        have hstep : (i + 1).toNat = i.toNat + 1 := by
          rw [UInt64.toNat_add, h1u]; exact Nat.mod_eq_of_lt hno
        have hge0 : i0.toNat ≤ i.toNat := hge
        by_cases hlt : i + 1 < lim
        · simp only [ite_eq_left hlt] at hUnf
          have hrec := indU32U32CountHiFast_spec sIdx sAcc hneS base1 off1 bound base2 off2
            imm maskAcc lim sz mem hsz hszEq hiSz hlim hsIdx hsAcc hi hhiSz i0 (i + 1) acc
            hi0Get (UInt64.le_iff_toNat_le.mpr (by omega))
          have hcore : indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz
              i acc = indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz
              (i + 1) acc := by
            conv => lhs; rw [indU32U32CountCore]
            rw [dite_eq_left (hszEq ▸ h1), ite_eq_right hc, dite_eq_left hnw, dite_eq_left hlt]
          unfold IndU32U32CountHiSpec at hrec
          simp only [hUnf, hcore]; exact hrec
        · simp only [ite_eq_right hlt] at hUnf
          have hne : i + 1 ≠ i0 := fun heq => by
            have := congrArg UInt64.toNat heq; omega
          have hsub : i + 1 - 1 = i := by
            apply UInt64.toNat.inj
            have hge1 : (1 : UInt64) ≤ i + 1 := UInt64.le_iff_toNat_le.mpr (by
              change 1 ≤ (i + 1).toNat; omega)
            rw [UInt64.toNat_sub_of_le (i + 1) 1 hge1, hstep]
            change i.toNat + 1 - 1 = i.toNat; omega
          have hcore : indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz
              i acc = some (false, i + 1, acc) := by
            rw [indU32U32CountCore, dite_eq_left (hszEq ▸ h1), ite_eq_right hc,
              dite_eq_left hnw, dite_eq_right hlt]
          simp only [hUnf, hgetIdx, hcore]
          refine ⟨fun h => absurd h hne, fun _ => by rw [hsub]; exact h1, fun _ _ => ?_⟩
          simp only [hsub, decide_eq_false hc, and_self]
      · simp only [dite_eq_right hnw] at hUnf
        have hcore : indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz
            i acc = none := by
          rw [indU32U32CountCore, dite_eq_left (hszEq ▸ h1), ite_eq_right hc, dite_eq_right hnw]
        simp only [hUnf, hi0Get, hcore]
        exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h, fun h => absurd rfl h⟩
  · simp only [dite_eq_right h1] at hUnf
    have hcore : indU32U32CountCore base1 off1 bound base2 off2 imm maskAcc lim mem hsz
        i acc = none := by
      rw [indU32U32CountCore, dite_eq_right (hszEq ▸ h1)]
    simp only [hUnf, hi0Get, hcore]
    exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h, fun h => absurd rfl h⟩
termination_by lim.toNat - i.toNat
decreasing_by all_goals exact ind_u64_add1_dec hnw hlt

/-- Non-CPS zero-allocation specialized Mode D1 (`kitten_propagate`) loop returning the updated
frame `ByteArray` directly (`Frame.get hi' d.sVis == vis0` iff fallback). -/
def indLink32U8D1HiFast (d : @& IndLink32U8Desc) (sBv sPv sBvv : Slot)
    (link tbl sz : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz) (hsBv : sBv.toNat * 8 + 7 < hiSz)
    (hsPv : sPv.toNat * 8 + 7 < hiSz) (hsBvv : sBvv.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz)
    (fuel : UInt32) (w prev vis : UInt64) : ByteArray :=
  if h0 : fuel == 0 then hi
  else
    let wp0 := (w <<< 1) &&& 0xffffffff
    let p0 := link + (wp0 <<< 2)
    if h0a : indAddr4Ok sz p0 then
      let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h0a)) hsz
      let wp1 := (wp0 + 1) &&& 0xffffffff
      let p1 := link + (wp1 <<< 2)
      if h1a : indAddr4Ok sz p1 then
        let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h1a)) hsz
        let vis1 := vis + 1
        let bv := wb &&& d.mask
        let pv := tbl + bv
        if h2a : indAddr1Ok sz pv then
          let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h2a))
          if bvv == d.imm && nxt != d.sent then
            indLink32U8D1HiFast d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim
              hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz
              (fuel - 1) nxt w vis1
          else
            let r1 := indSetSz hiSz hlim hi hhiSz d.sW w hsW
            let r2 := indSetSz hiSz hlim r1.1 r1.2 d.sPrev prev hsPrev
            let r3 := indSetSz hiSz hlim r2.1 r2.2 d.sVis vis1 hsVis
            let r4 := indSetSz hiSz hlim r3.1 r3.2 d.sNxt nxt hsNxt
            let r5 := indSetSz hiSz hlim r4.1 r4.2 d.sWb wb hsWb
            let r6 := indSetSz hiSz hlim r5.1 r5.2 d.sP0 p0 hsP0
            let r7 := indSetSz hiSz hlim r6.1 r6.2 d.sP1 p1 hsP1
            let r8 := indSetSz hiSz hlim r7.1 r7.2 sBv bv hsBv
            let r9 := indSetSz hiSz hlim r8.1 r8.2 sPv pv hsPv
            (indSetSz hiSz hlim r9.1 r9.2 sBvv bvv hsBvv).1
        else hi
      else hi
    else hi
termination_by fuel.toNat
decreasing_by have := ind_u32_sub1_eq h0; omega

public theorem indLink32U8D1HiFast_size (d : IndLink32U8Desc) (sBv sPv sBvv : Slot)
    (link tbl sz : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz) (hsBv : sBv.toNat * 8 + 7 < hiSz)
    (hsPv : sPv.toNat * 8 + 7 < hiSz) (hsBvv : sBvv.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (fuel : UInt32) (w prev vis : UInt64) :
    (indLink32U8D1HiFast d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim
      hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz fuel w prev vis).size =
      hiSz := by
  rw [indLink32U8D1HiFast]
  by_cases h0 : (fuel == 0) = true
  · rw [dite_eq_left h0]; exact hhiSz
  · rw [dite_eq_right h0]; dsimp only
    split
    · split
      · split
        · split
          · exact indLink32U8D1HiFast_size d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim
              hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz (fuel - 1) _ _ _
          · exact (indSetSz hiSz hlim _ _ sBvv _ hsBvv).2
        · exact hhiSz
      · exact hhiSz
    · exact hhiSz
termination_by fuel.toNat
decreasing_by have := ind_u32_sub1_eq h0; omega

def IndLink32U8D1HiSpec (d : IndLink32U8Desc) (sBv sPv sBvv : Slot)
    (link tbl : UInt64) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz) (hsBv : sBv.toNat * 8 + 7 < hiSz)
    (hsPv : sPv.toNat * 8 + 7 < hiSz) (hsBvv : sBvv.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz)
    (vis0 : UInt64) (fuel : UInt32) (w prev vis : UInt64)
    (hi' : ByteArray) (hsz' : hi'.size = hiSz) : Prop :=
  let visF := Frame.get hi' d.sVis (by unfold Frame.SlotOk; rw [hsz']; exact hsVis)
    (by rw [hsz']; exact hlim)
  let bvvF := Frame.get hi' sBvv (by unfold Frame.SlotOk; rw [hsz']; exact hsBvv)
    (by rw [hsz']; exact hlim)
  (visF = vis0 → hi' = hi ∧
    indLink32U8Core false link tbl d.mask d.imm d.sent none mem hsz fuel.toNat w prev vis =
      none) ∧
  (visF ≠ vis0 →
    match indLink32U8Core false link tbl d.mask d.imm d.sent none mem hsz fuel.toNat w prev vis with
    | none => False
    | some r =>
      r.isEnd = (bvvF == d.imm) ∧
      let r1 := indSetSz hiSz hlim hi hhiSz d.sW r.w hsW
      let r2 := indSetSz hiSz hlim r1.1 r1.2 d.sPrev r.prev hsPrev
      let r3 := indSetSz hiSz hlim r2.1 r2.2 d.sVis r.vis hsVis
      let r4 := indSetSz hiSz hlim r3.1 r3.2 d.sNxt r.nxt hsNxt
      let r5 := indSetSz hiSz hlim r4.1 r4.2 d.sWb r.wb hsWb
      let r6 := indSetSz hiSz hlim r5.1 r5.2 d.sP0 r.p0 hsP0
      let r7 := indSetSz hiSz hlim r6.1 r6.2 d.sP1 r.p1 hsP1
      let r8 := indSetSz hiSz hlim r7.1 r7.2 sBv r.bv hsBv
      let r9 := indSetSz hiSz hlim r8.1 r8.2 sPv r.pv hsPv
      hi' = (indSetSz hiSz hlim r9.1 r9.2 sBvv r.bvv hsBvv).1)

public theorem indLink32U8D1HiFast_spec (d : IndLink32U8Desc) (sBv sPv sBvv : Slot)
    (hVisNe : d.sVis ≠ d.sNxt ∧ d.sVis ≠ d.sWb ∧ d.sVis ≠ d.sP0 ∧ d.sVis ≠ d.sP1 ∧
      d.sVis ≠ sBv ∧ d.sVis ≠ sPv ∧ d.sVis ≠ sBvv)
    (link tbl sz : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz) (hsBv : sBv.toNat * 8 + 7 < hiSz)
    (hsPv : sPv.toNat * 8 + 7 < hiSz) (hsBvv : sBvv.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz)
    (vis0 : UInt64)
    (hvis0Get : Frame.get hi d.sVis (by unfold Frame.SlotOk; rw [hhiSz]; exact hsVis)
      (by rw [hhiSz]; exact hlim) = vis0)
    (fuel : UInt32) (steps : Nat) (hstepBound : steps + fuel.toNat ≤ 65536)
    (w prev vis : UInt64) (hvisEq : vis = vis0 + UInt64.ofNat steps) :
    IndLink32U8D1HiSpec d sBv sPv sBvv link tbl mem hsz hiSz hlim
      hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz vis0 fuel w prev vis
      (indLink32U8D1HiFast d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim
        hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz fuel w prev vis)
      (indLink32U8D1HiFast_size d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim
        hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz fuel w prev vis) := by
  have hUnf := indLink32U8D1HiFast.eq_1 d sBv sPv sBvv link tbl sz mem hsz hszEq hiSz hlim
    hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz fuel w prev vis
  unfold IndLink32U8D1HiSpec; dsimp only
  by_cases h0 : (fuel == 0) = true
  · simp only [dite_eq_left h0] at hUnf
    have hf : fuel.toNat = 0 := congrArg UInt32.toNat (beq_iff_eq.mp h0)
    simp only [hUnf, hvis0Get, hf]; exact ⟨fun _ => ⟨trivial, rfl⟩, fun h => absurd rfl h⟩
  · simp only [dite_eq_right h0] at hUnf
    have hfEq : fuel.toNat = (fuel - 1).toNat + 1 := ind_u32_sub1_eq h0
    have hvis1Eq : vis + 1 = vis0 + UInt64.ofNat (steps + 1) := by
      rw [hvisEq]; apply UInt64.toNat.inj
      have h1u : (1 : UInt64).toNat = 1 := rfl
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', h1u]
      rw [Nat.mod_eq_of_lt (a := steps) (by omega),
        Nat.mod_eq_of_lt (a := steps + 1) (by omega),
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hvis1Ne : vis + 1 ≠ vis0 := hvis1Eq ▸ ind_vis_add_ne (by omega) (by omega)
    let wp0 := (w <<< 1) &&& 0xffffffff
    let p0 := link + (wp0 <<< 2)
    by_cases h0a : indAddr4Ok sz p0 = true
    · rw [dite_eq_left h0a] at hUnf
      let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h0a)) hsz
      let wp1 := (wp0 + 1) &&& 0xffffffff
      let p1 := link + (wp1 <<< 2)
      by_cases h1a : indAddr4Ok sz p1 = true
      · rw [dite_eq_left h1a] at hUnf
        let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h1a)) hsz
        let bv := wb &&& d.mask
        let pv := tbl + bv
        by_cases h2a : indAddr1Ok sz pv = true
        · rw [dite_eq_left h2a] at hUnf
          let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h2a))
          have h2a' : indAddr1Ok mem.size.toUInt64 pv = true := by rw [← hszEq]; exact h2a
          by_cases hloop : (bvv == d.imm && nxt != d.sent) = true
          · rw [ite_eq_left hloop] at hUnf
            have hbi : (bvv == d.imm) = true := (Bool.and_eq_true_iff.mp hloop).1
            have hns : ¬ (nxt == d.sent) = true := by
              have hne := (Bool.and_eq_true_iff.mp hloop).2
              simpa [bne_iff_ne, beq_iff_eq] using hne
            have hrec := indLink32U8D1HiFast_spec d sBv sPv sBvv hVisNe link tbl sz mem hsz hszEq
              hiSz hlim hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hsBv hsPv hsBvv hi hhiSz
              vis0 hvis0Get (fuel - 1) (steps + 1) (by omega) nxt w (vis + 1) hvis1Eq
            have hcore : indLink32U8Core false link tbl d.mask d.imm d.sent none mem hsz
                fuel.toNat w prev vis =
                indLink32U8Core false link tbl d.mask d.imm d.sent none mem hsz
                  (fuel - 1).toNat nxt w (vis + 1) := by
              rw [hfEq]; conv => lhs; unfold indLink32U8Core
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              rw [dite_eq_left (hszEq ▸ h0a), dite_eq_left (hszEq ▸ h1a), dite_eq_left h2a',
                ite_eq_left hbi, ite_eq_right hns]
            unfold IndLink32U8D1HiSpec at hrec; simp only [hUnf, hcore]; exact hrec
          · rw [ite_eq_right hloop] at hUnf
            simp only [hUnf, indSetSz_get_self,
              indSetSz_get_other hVisNe.2.2.2.2.2.2.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.2.2.2.2.2.1.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.2.2.2.2.1.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.2.2.2.1.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.2.2.1.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.2.1.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.1.symm (hs2 := hsVis)]
            refine ⟨fun h => absurd h hvis1Ne, fun _ => ?_⟩
            by_cases hbi : (bvv == d.imm) = true
            · have hns : (nxt == d.sent) = true := by
                by_cases h : (nxt == d.sent) = true; exact h
                exfalso; apply hloop
                have hbne : (nxt != d.sent) = true := by simpa [bne_iff_ne, beq_iff_eq] using h
                simp [hbi, hbne]
              have hcore : indLink32U8Core false link tbl d.mask d.imm d.sent none mem hsz
                  fuel.toNat w prev vis =
                  some ⟨true, w, prev, vis + 1, nxt, wb, p0, p1, bv, pv, bvv⟩ := by
                rw [hfEq]; conv => lhs; unfold indLink32U8Core
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                rw [dite_eq_left (hszEq ▸ h0a), dite_eq_left (hszEq ▸ h1a), dite_eq_left h2a',
                  ite_eq_left hbi, ite_eq_left hns]
              rw [hcore]; exact ⟨hbi.symm, rfl⟩
            · have hcore : indLink32U8Core false link tbl d.mask d.imm d.sent none mem hsz
                  fuel.toNat w prev vis =
                  some ⟨false, w, prev, vis + 1, nxt, wb, p0, p1, bv, pv, bvv⟩ := by
                rw [hfEq]; conv => lhs; unfold indLink32U8Core
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                rw [dite_eq_left (hszEq ▸ h0a), dite_eq_left (hszEq ▸ h1a), dite_eq_left h2a',
                  ite_eq_right hbi]
              rw [hcore]; exact ⟨(Bool.eq_false_iff.mpr hbi).symm, rfl⟩
        · rw [dite_eq_right h2a] at hUnf
          have h2a' : ¬ indAddr1Ok mem.size.toUInt64 pv = true := by rw [← hszEq]; exact h2a
          have hcore : indLink32U8Core false link tbl d.mask d.imm d.sent none mem hsz
              fuel.toNat w prev vis = none := by
            rw [hfEq]; conv => lhs; unfold indLink32U8Core
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [dite_eq_left (hszEq ▸ h0a), dite_eq_left (hszEq ▸ h1a), dite_eq_right h2a']
          simp only [hUnf, hvis0Get, hcore]
          exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h⟩
      · rw [dite_eq_right h1a] at hUnf
        have hcore : indLink32U8Core false link tbl d.mask d.imm d.sent none mem hsz
            fuel.toNat w prev vis = none := by
          rw [hfEq]; conv => lhs; unfold indLink32U8Core
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [dite_eq_left (hszEq ▸ h0a), dite_eq_right (hszEq ▸ h1a)]
        simp only [hUnf, hvis0Get, hcore]
        exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h⟩
    · rw [dite_eq_right h0a] at hUnf
      have hcore : indLink32U8Core false link tbl d.mask d.imm d.sent none mem hsz
          fuel.toNat w prev vis = none := by
        rw [hfEq]; conv => lhs; unfold indLink32U8Core
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [dite_eq_right (hszEq ▸ h0a)]
      simp only [hUnf, hvis0Get, hcore]
      exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h⟩
termination_by fuel.toNat
decreasing_by have := ind_u32_sub1_eq h0; omega

end

end LeanQbe.T.FastInterp
