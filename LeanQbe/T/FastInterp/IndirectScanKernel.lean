/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Frame
public import LeanQbe.T.FastInterp.Fuse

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

end

end LeanQbe.T.FastInterp
