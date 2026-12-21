/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64StdKernelCodec
public import LeanQbe.T.FastInterp.MemKernelLin
public import LeanQbe.T.FastInterp.ScanKernelLin
public import LeanQbe.T.FastInterp.Pack64Closure

/-!
# Unified Pure-Bytecode Stdlib Kernel Side-Table, Validator & Recognizer (`Pack64StdKernel`)

M1-clean (0 proof imports, 0 `unsafe`, 0 `@[extern]`) unified dispatch side-table routing all 10
verified pure-Lean stdlib kernels (`subop = 0..4, 6..10`) through ONE secondary opcode
(`stdKernelOpcode := 130`, descriptors & `.p64` codec re-exported from `Pack64StdKernelCodec`):
* `subop = 0`: `MemKernel` (`memzero`/`memset`/`memcpy` 1/4/8-byte counted loops)
* `subop = 1`: `LimbAddKernel` (`mpn_add_n` conditional/unconditional carry-chain loops)
* `subop = 2`: `ScanKernel` (`scanU64AndNz`, `scanU8SkipWs`, `scanU8ParseDec`, `scanU8WsRot`,
  `scanU32OrEq`, `scanU32ShlEq`)
* `subop = 3`: `Leb128Kernel` (ULEB128 / SLEB128 varint decoder loops)
* `subop = 4`: `MemBitKernel` (`InvExpr`/`cmpI` word-copy, word-wise bitwise update & scan loops)
* `subop = 6`: `IndirectScanKernel` (`u32U8`, `i32AbsScan`, `i32AbsClear`, `u32U32Count`,
  `link32U8`)
* `subop = 7`: `SortShiftKernel` (insertion-sort shift & binary-heap sift-up loops)
* `subop = 8`: `Pack64Float64` (`f64u_add` / `f64u_mul` IEEE-754 canonical software float64)
* `subop = 9`: `AddMulKernel` (`mul1` / `addmul1` 1x/4x limb loops)
* `subop = 10`: `MemSoaKernel` (`2..4`-stream Struct-of-Arrays counted `memcpy` loops)
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false

namespace LeanQbe.T.FastInterp

@[expose] public section

/-! ## 2. Liveness & Bounds Predicates for `LimbAddKernel` and `ScanKernel` -/

/-- Check all slots referenced by `LimbAddDesc` are `< ns`. -/
def limbAddSlotsInBounds (ns : Nat) (d : LimbAddDesc) : Bool :=
  decide (d.sIdx.toNat < ns) &&
  decide (d.sLim.toNat < ns) &&
  decide (d.sAbase.toNat < ns) &&
  decide (d.sBbase.toNat < ns) &&
  decide (d.sObase.toNat < ns) &&
  decide (d.sCarry.toNat < ns) &&
  (match d.sAlen? with | none => true | some s => decide (s.toNat < ns)) &&
  (match d.sBlen? with | none => true | some s => decide (s.toNat < ns))

/-- Check all input slots read by `LimbAddDesc` are live at `d.headerOff`. -/
def limbAddSlotsLive (row : Array Bool) (d : LimbAddDesc) : Bool :=
  row.getD d.sIdx.toNat false &&
  row.getD d.sLim.toNat false &&
  row.getD d.sAbase.toNat false &&
  row.getD d.sBbase.toNat false &&
  row.getD d.sObase.toNat false &&
  row.getD d.sCarry.toNat false &&
  (match d.sAlen? with | none => true | some s => row.getD s.toNat false) &&
  (match d.sBlen? with | none => true | some s => row.getD s.toNat false)

/-- Check every non-`sIdx`/non-`sCarry` slot live at `d.exitOff` is also live at `d.headerOff`. -/
def limbAddExitLiveSubHdr (ns : Nat) (hdrRow exitRow : Array Bool) (d : LimbAddDesc) : Bool :=
  allBelow ns fun u =>
    !exitRow.getD u false || u == d.sIdx.toNat || u == d.sCarry.toNat ||
      hdrRow.getD u false

/-- Check all slots referenced by `ScanKernelDesc` are `< ns`. -/
def scanSlotsInBounds (ns : Nat) : ScanKernelDesc → Bool
  | .u64AndNz d =>
    decide (d.sIdx.toNat < ns) && decide (d.sLim.toNat < ns) &&
    decide (d.sBase.toNat < ns) && decide (d.sMask.toNat < ns) &&
    decide (d.sVal.toNat < ns)
  | .u8Ws d | .u8WsRot d =>
    decide (d.sP.toNat < ns) && decide (d.sEnd.toNat < ns) &&
    (match d.sC? with | none => true | some s => decide (s.toNat < ns)) &&
    (match d.sP1? with | none => true | some s => decide (s.toNat < ns))
  | .u8Dec d =>
    decide (d.sP.toNat < ns) && decide (d.sEnd.toNat < ns) &&
    decide (d.sVal.toNat < ns) && decide (d.sC.toNat < ns) &&
    decide (d.sD.toNat < ns)
  | .u32OrEq d =>
    decide (d.sIdx.toNat < ns) && decide (d.sLim.toNat < ns) &&
    decide (d.sBase.toNat < ns) && decide (d.sTarget.toNat < ns) &&
    decide (d.sAcc.toNat < ns)
  | .u32ShlEq d =>
    decide (d.sIdx.toNat < ns) && decide (d.sLim.toNat < ns) &&
    decide (d.sBase.toNat < ns) && decide (d.sTarget.toNat < ns)

/-- Check all input slots read at loop entry by `ScanKernelDesc` are live at `headerOff`. -/
def scanSlotsLive (row : Array Bool) : ScanKernelDesc → Bool
  | .u64AndNz d =>
    row.getD d.sIdx.toNat false && row.getD d.sLim.toNat false &&
    row.getD d.sBase.toNat false && row.getD d.sMask.toNat false
  | .u8Ws d | .u8WsRot d =>
    row.getD d.sP.toNat false && row.getD d.sEnd.toNat false
  | .u8Dec d =>
    row.getD d.sP.toNat false && row.getD d.sEnd.toNat false &&
    row.getD d.sVal.toNat false
  | .u32OrEq d =>
    row.getD d.sIdx.toNat false && row.getD d.sLim.toNat false &&
    row.getD d.sBase.toNat false && row.getD d.sTarget.toNat false &&
    row.getD d.sAcc.toNat false
  | .u32ShlEq d =>
    row.getD d.sIdx.toNat false && row.getD d.sLim.toNat false &&
    row.getD d.sBase.toNat false && row.getD d.sTarget.toNat false

def optSlotEq (s? : Option Slot) (u : Nat) : Bool :=
  match s? with
  | none => false
  | some s => u == s.toNat

/-- Check exit-to-header liveness propagation for every exit of `ScanKernelDesc`. -/
def scanExitLiveSubHdr (ns : Nat) (liveIn : Array (Array Bool)) : ScanKernelDesc → Bool
  | .u64AndNz d =>
    let hdr := liveIn.getD d.headerOff #[]
    let rF := liveIn.getD d.foundOff #[]
    let rE := liveIn.getD d.exitOff #[]
    allBelow ns (fun u => !rF.getD u false || u == d.sIdx.toNat || u == d.sVal.toNat ||
      hdr.getD u false) &&
    allBelow ns (fun u => !rE.getD u false || u == d.sIdx.toNat || u == d.sVal.toNat ||
      hdr.getD u false)
  | .u8Ws d =>
    let hdr := liveIn.getD d.headerOff #[]
    let rEof := liveIn.getD d.eofOff #[]
    let rNw := liveIn.getD d.nonWsOff #[]
    allBelow ns (fun u => !rEof.getD u false || hdr.getD u false) &&
    allBelow ns (fun u => !rNw.getD u false || u == d.sP.toNat ||
      optSlotEq d.sC? u || optSlotEq d.sP1? u || hdr.getD u false)
  | .u8Dec d =>
    let hdr := liveIn.getD d.headerOff #[]
    let rNd := liveIn.getD d.nonDigOff #[]
    let rOv := liveIn.getD d.ovfOff #[]
    let rEo := liveIn.getD d.eofOff #[]
    let okWr (row : Array Bool) : Bool :=
      allBelow ns fun u =>
        !row.getD u false || u == d.sP.toNat || u == d.sVal.toNat ||
          u == d.sC.toNat || u == d.sD.toNat || hdr.getD u false
    let okEo : Bool :=
      if d.isRotated then okWr rEo
      else allBelow ns fun u =>
        !rEo.getD u false || u == d.sP.toNat || u == d.sVal.toNat || hdr.getD u false
    okWr rNd && okWr rOv && okEo
  | .u8WsRot _ | .u32OrEq _ | .u32ShlEq _ => true

/-! ## 3. Per-Word Translation Validator (`checkStdKernelWord`) -/

/-- Validate that all exit offsets in `offs` lie within `fn` and `P.code` and uniquely map to
`fnIdx`. -/
def checkStdExits (P : Prog) (fnIdx : Nat) (fn : FnInfo) (offs : List Nat) : Bool :=
  offs.all fun ex =>
    decide (ex < fn.codeLen.toNat) &&
    decide (fn.entry.toNat + ex < P.code.size) &&
    checkFnEntryUnique P fnIdx (fn.entry.toNat + ex)

end

public section

/-- Validate one opcode `130` (`stdKernelOpcode`) word at `pc` against `P` and `desc`. -/
def checkStdKernelWord (P : Prog) (fnIdx : Nat) (fn : FnInfo) (pc : Nat)
    (desc : StdKernelDesc) : Bool :=
  match desc with
  | .float64 op =>
    P.wf && progClosed P &&
    decide (pc = fn.entry.toNat) &&
    checkFloat64Canon P fnIdx op
  | _ =>
    P.wf && progClosed P &&
    decide (pc = fn.entry.toNat + desc.headerOff) &&
    checkFnEntryUnique P fnIdx pc &&
    checkStdExits P fnIdx fn desc.exitOffs &&
    let slice := extractSlice P.code fn
    let liveIn := (computeLiveHintsBits P.fns fn slice).map (bitsToRow fn.numSlots.toNat)
    match desc with
    | .mem d =>
      decide (checkMemKernelAt P.fns fn slice liveIn d.headerOff = some d)
    | .limbAdd d =>
      decide (checkLimbAddAt fn slice liveIn d.headerOff = some d) &&
      limbAddSlotsInBounds fn.numSlots.toNat d &&
      limbAddSlotsLive (liveIn.getD d.headerOff #[]) d &&
      limbAddExitLiveSubHdr fn.numSlots.toNat (liveIn.getD d.headerOff #[])
        (liveIn.getD d.exitOff #[]) d
    | .scan d =>
      decide (checkScanKernelAt fn slice liveIn d.headerOff = some d) &&
      scanSlotsInBounds fn.numSlots.toNat d &&
      scanSlotsLive (liveIn.getD d.headerOff #[]) d &&
      scanExitLiveSubHdr fn.numSlots.toNat liveIn d
    | .leb128 d =>
      decide (checkLeb128KernelAt P.fns fn slice liveIn d.headerOff = some d)
    | .memBit d =>
      decide (checkMemBitKernelAt P.fns fn slice liveIn d.headerOff = some d)
    | .indirectScan d =>
      decide (checkIndirectScanAt fn slice liveIn d.headerOff = some d)
    | .sortShift d =>
      decide (checkSortShiftAt fn slice liveIn d.headerOff = some d)
    | .addMul d =>
      decide (checkAddMulAt P.fns fn slice liveIn d.headerOff = some d)
    | .memSoa d =>
      decide (checkMemSoaAt P.fns fn slice liveIn d.headerOff = some d)
    | .float64 _ => false

/-! ## 4. Single-Pass Untrusted Program Recognizer (`recognizeProgStdKernels`) -/

@[inline] private def isAddMulUmul64Instr : Instr → Bool
  | .umulw _ _ _ _ 64 0xffffffffffffffff => true
  | _ => false

/-- Recognize all stdlib kernel families (`subop = 0..9`) in one shared per-function `liveIn`
pass, skipping any PC already claimed in `skipPcs`. -/
def recognizeProgStdKernels (P : Prog) (skipPcs : Array Bool) :
    Array (Nat × StdKernelEntry) := Id.run do
  if !(P.wf && progClosed P) then return #[]
  let mut out : Array (Nat × StdKernelEntry) := #[]
  for fnIdx in [:P.fns.size] do
    if fnIdx < 65536 then
      let fn := P.fns[fnIdx]!
      let ent := fn.entry.toNat
      let f64Op? := recognizeFloat64Fn P fnIdx
      if ent < P.code.size && !skipPcs.getD ent false && out.size < 65535 then
        match f64Op? with
        | some op => out := out.push (ent, ⟨UInt32.ofNat fnIdx, .float64 op⟩)
        | none => pure ()
      let slice := extractSlice P.code fn
      let hasLeb := slice.any isLeb128TriggerInstr
      let hasAddMul := slice.any isAddMulUmul64Instr
      let hasAdd := slice.any isAddc64Instr
      let hasScan := slice.any isScanSeedInstr
      let hasSort := slice.any isSortShiftSeedInstr
      let hasInd := slice.any isIndirectScanSeedInstr
      let hasMem := slice.any isMemStoreInstr
      let hasBit := slice.any isMemBitTriggerInstr
      let hasMemSoa := slice.any isMemSoaStoreInstr
      if hasLeb || hasAddMul || hasAdd || hasScan || hasSort || hasInd || hasMem || hasBit ||
          hasMemSoa then
        let liveIn := (computeLiveHintsBits P.fns fn slice).map (bitsToRow fn.numSlots.toNat)
        for st in [:slice.size] do
          let pc := ent + st
          if pc < P.code.size && !skipPcs.getD pc false && out.size < 65535 then
            let mut cand? : Option StdKernelDesc := none
            if hasLeb then
              cand? := (checkLeb128KernelAt P.fns fn slice liveIn st).map .leb128
            if cand?.isNone && hasAddMul then
              cand? := (checkAddMulAt P.fns fn slice liveIn st).map .addMul
            if cand?.isNone && hasAdd then
              cand? := (checkLimbAddAt fn slice liveIn st).map .limbAdd
            if cand?.isNone && hasScan then
              cand? := (checkScanKernelAt fn slice liveIn st).map .scan
            if cand?.isNone && hasSort then
              cand? := (checkSortShiftAt fn slice liveIn st).map .sortShift
            if cand?.isNone && hasInd then
              cand? := (checkIndirectScanAt fn slice liveIn st).map .indirectScan
            if cand?.isNone && hasMem then
              cand? := (checkMemKernelAt P.fns fn slice liveIn st).map .mem
            if cand?.isNone && hasBit then
              cand? := (checkMemBitKernelAt P.fns fn slice liveIn st).map .memBit
            if cand?.isNone && hasMemSoa then
              cand? := (checkMemSoaAt P.fns fn slice liveIn st).map .memSoa
            match cand? with
            | some desc =>
              if !(st == 0 && f64Op?.isSome) &&
                  checkStdKernelWord P fnIdx fn pc desc then
                out := out.push (pc, ⟨UInt32.ofNat fnIdx, desc⟩)
            | none => pure ()
  return out

end

/-! ## 6. Soundness Extraction Helpers for `Pack64StdKernelLemmas` -/

public section

theorem checkStdExits_mem {P : Prog} {fnIdx : Nat} {fn : FnInfo} {offs : List Nat}
    (h : checkStdExits P fnIdx fn offs = true) {ex : Nat} (hmem : ex ∈ offs) :
    ex < fn.codeLen.toNat ∧ fn.entry.toNat + ex < P.code.size ∧
      checkFnEntryUnique P fnIdx (fn.entry.toNat + ex) = true := by
  have hall := List.all_eq_true.mp h ex hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall; exact ⟨hall.1.1, hall.1.2, hall.2⟩

theorem checkStdKernelWord_mem {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {d : MemKernelDesc} (h : checkStdKernelWord P fnIdx fn pc (.mem d) = true) :
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat + d.headerOff ∧
    checkFnEntryUnique P fnIdx pc = true ∧ d.exitOff < fn.codeLen.toNat ∧
    fn.entry.toNat + d.exitOff < P.code.size ∧
    checkFnEntryUnique P fnIdx (fn.entry.toNat + d.exitOff) = true ∧
    checkMemKernelAt P.fns fn (extractSlice P.code fn)
      ((computeLiveHintsBits P.fns fn (extractSlice P.code fn)).map
        (bitsToRow fn.numSlots.toNat)) d.headerOff = some d := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hex := checkStdExits_mem h.1.2 List.mem_cons_self
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    hex.1, hex.2.1, hex.2.2, h.2⟩

theorem checkStdKernelWord_limbAdd {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {d : LimbAddDesc} (h : checkStdKernelWord P fnIdx fn pc (.limbAdd d) = true) :
    let slice := extractSlice P.code fn
    let liveIn := (computeLiveHintsBits P.fns fn slice).map (bitsToRow fn.numSlots.toNat)
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat + d.headerOff ∧
    checkFnEntryUnique P fnIdx pc = true ∧ d.exitOff < fn.codeLen.toNat ∧
    fn.entry.toNat + d.exitOff < P.code.size ∧
    checkFnEntryUnique P fnIdx (fn.entry.toNat + d.exitOff) = true ∧
    checkLimbAddAt fn slice liveIn d.headerOff = some d ∧
    limbAddSlotsInBounds fn.numSlots.toNat d = true ∧
    limbAddSlotsLive (liveIn.getD d.headerOff #[]) d = true ∧
    limbAddExitLiveSubHdr fn.numSlots.toNat (liveIn.getD d.headerOff #[])
      (liveIn.getD d.exitOff #[]) d = true := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hex := checkStdExits_mem h.1.2 List.mem_cons_self
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    hex.1, hex.2.1, hex.2.2, h.2.1.1.1, h.2.1.1.2, h.2.1.2, h.2.2⟩

theorem checkStdKernelWord_scan {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {d : ScanKernelDesc} (h : checkStdKernelWord P fnIdx fn pc (.scan d) = true) :
    let slice := extractSlice P.code fn
    let liveIn := (computeLiveHintsBits P.fns fn slice).map (bitsToRow fn.numSlots.toNat)
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat + d.headerOff ∧
    checkFnEntryUnique P fnIdx pc = true ∧
    checkStdExits P fnIdx fn (StdKernelDesc.scan d).exitOffs = true ∧
    checkScanKernelAt fn slice liveIn d.headerOff = some d ∧
    scanSlotsInBounds fn.numSlots.toNat d = true ∧
    scanSlotsLive (liveIn.getD d.headerOff #[]) d = true ∧
    scanExitLiveSubHdr fn.numSlots.toNat liveIn d = true := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    h.1.2, h.2.1.1.1, h.2.1.1.2, h.2.1.2, h.2.2⟩

theorem checkStdKernelWord_leb128 {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {d : Leb128KernelDesc} (h : checkStdKernelWord P fnIdx fn pc (.leb128 d) = true) :
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat + d.headerOff ∧
    checkFnEntryUnique P fnIdx pc = true ∧ checkStdExits P fnIdx fn [d.doneOff, d.failOff] = true ∧
    checkLeb128KernelAt P.fns fn (extractSlice P.code fn)
      ((computeLiveHintsBits P.fns fn (extractSlice P.code fn)).map
        (bitsToRow fn.numSlots.toNat)) d.headerOff = some d := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem checkStdKernelWord_memBit {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {d : MemBitKernelDesc} (h : checkStdKernelWord P fnIdx fn pc (.memBit d) = true) :
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat + d.headerOff ∧
    checkFnEntryUnique P fnIdx pc = true ∧
    checkStdExits P fnIdx fn (StdKernelDesc.memBit d).exitOffs = true ∧
    checkMemBitKernelAt P.fns fn (extractSlice P.code fn)
      ((computeLiveHintsBits P.fns fn (extractSlice P.code fn)).map
        (bitsToRow fn.numSlots.toNat)) d.headerOff = some d := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem band6_dec {a b c d e : Bool} {p : Prop} [Decidable p]
    (h : (((((a && b) && decide p) && c) && d) && e) = true) :
    a = true ∧ b = true ∧ p ∧ c = true ∧ d = true ∧ e = true := by
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  have h4 := Bool.and_eq_true_iff.mp h3.1
  have h5 := Bool.and_eq_true_iff.mp h4.1
  exact ⟨h5.1, h5.2, of_decide_eq_true h4.2, h3.2, h2.2, h1.2⟩

theorem checkStdKernelWord_indirectScan {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {d : IndirectScanDesc} (h : checkStdKernelWord P fnIdx fn pc (.indirectScan d) = true) :
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat + d.headerOff ∧
    checkFnEntryUnique P fnIdx pc = true ∧ checkStdExits P fnIdx fn d.exitOffs = true ∧
    checkIndirectScanAt fn (extractSlice P.code fn)
      ((computeLiveHintsBits P.fns fn (extractSlice P.code fn)).map
        (bitsToRow fn.numSlots.toNat)) d.headerOff = some d := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := band6_dec h
  exact ⟨h1, h2, h3, h4, h5, of_decide_eq_true h6⟩

theorem checkStdKernelWord_sortShift {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {d : SortShiftDesc} (h : checkStdKernelWord P fnIdx fn pc (.sortShift d) = true) :
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat + d.headerOff ∧
    checkFnEntryUnique P fnIdx pc = true ∧ d.exitOff < fn.codeLen.toNat ∧
    fn.entry.toNat + d.exitOff < P.code.size ∧
    checkFnEntryUnique P fnIdx (fn.entry.toNat + d.exitOff) = true ∧
    checkSortShiftAt fn (extractSlice P.code fn)
      ((computeLiveHintsBits P.fns fn (extractSlice P.code fn)).map
        (bitsToRow fn.numSlots.toNat)) d.headerOff = some d := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hex := checkStdExits_mem h.1.2 List.mem_cons_self
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    hex.1, hex.2.1, hex.2.2, h.2⟩

theorem checkStdKernelWord_float64 {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {op : Float64Op} (h : checkStdKernelWord P fnIdx fn pc (.float64 op) = true) :
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat ∧
    checkFloat64Canon P fnIdx op = true := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem checkStdKernelWord_addMul {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {d : AddMulDesc} (h : checkStdKernelWord P fnIdx fn pc (.addMul d) = true) :
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat + d.headerOff ∧
    checkFnEntryUnique P fnIdx pc = true ∧ d.exitOff < fn.codeLen.toNat ∧
    fn.entry.toNat + d.exitOff < P.code.size ∧
    checkFnEntryUnique P fnIdx (fn.entry.toNat + d.exitOff) = true ∧
    checkAddMulAt P.fns fn (extractSlice P.code fn)
      ((computeLiveHintsBits P.fns fn (extractSlice P.code fn)).map
        (bitsToRow fn.numSlots.toNat)) d.headerOff = some d := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hex := checkStdExits_mem h.1.2 List.mem_cons_self
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    hex.1, hex.2.1, hex.2.2, h.2⟩

theorem checkStdKernelWord_memSoa {P : Prog} {fnIdx pc : Nat} {fn : FnInfo}
    {d : MemSoaDesc} (h : checkStdKernelWord P fnIdx fn pc (.memSoa d) = true) :
    P.wf = true ∧ progClosed P = true ∧ pc = fn.entry.toNat + d.headerOff ∧
    checkFnEntryUnique P fnIdx pc = true ∧ d.exitOff < fn.codeLen.toNat ∧
    fn.entry.toNat + d.exitOff < P.code.size ∧
    checkFnEntryUnique P fnIdx (fn.entry.toNat + d.exitOff) = true ∧
    checkMemSoaAt P.fns fn (extractSlice P.code fn)
      ((computeLiveHintsBits P.fns fn (extractSlice P.code fn)).map
        (bitsToRow fn.numSlots.toNat)) d.headerOff = some d := by
  unfold checkStdKernelWord at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hex := checkStdExits_mem h.1.2 List.mem_cons_self
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    hex.1, hex.2.1, hex.2.2, h.2⟩

/-- Out-of-line borrowed-descriptor linear executor for `StdKernelDesc` (`opcode 130`).
Borrows `desc` (`@&`), threads `hi` and `mem` linearly through all mutating and frame-writing
kernels (`0 lean_inc` on `desc` / `v_mem` / `v_hi`), and returns relative exit PC on `.ok`. -/
@[expose, noinline] def execStdKernelHi (desc : @& StdKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  match desc with
  | .mem d =>
    match execMemKernelHi d hi mem hhi with
    | .ok _ hi' mem' => .ok d.exitOff hi' mem'
    | .fallback hi' mem' => .fallback hi' mem'
  | .limbAdd d =>
    if System.Platform.numBits == 64 then
      match execLimbAddHi d hi mem hhi with
      | .ok _ hi' mem' => .ok d.exitOff hi' mem'
      | .fallback hi' mem' => .fallback hi' mem'
    else .fallback hi mem
  | .scan d =>
    if System.Platform.numBits == 64 then
      execScanKernelHiLin d hi mem hhi
    else .fallback hi mem
  | .leb128 d =>
    match execLeb128KernelHiLin d hi mem hhi with
    | .ok ex hi' mem' => .ok (d.exitOff ex) hi' mem'
    | .fallback hi' mem' => .fallback hi' mem'
  | .memBit d =>
    match execMemBitKernelHi d hi mem hhi with
    | .ok ex hi' mem' => .ok (d.targetOff ex) hi' mem'
    | .fallback hi' mem' => .fallback hi' mem'
  | .indirectScan d =>
    execIndirectScanHi d hi mem hhi
  | .sortShift d =>
    match execSortShiftHi d hi mem hhi with
    | .ok _ hi' mem' => .ok d.exitOff hi' mem'
    | .fallback hi' mem' => .fallback hi' mem'
  | .addMul d =>
    execAddMulHiCPS d hi mem hhi
      (fun hi' mem' _ => .ok d.exitOff hi' mem')
      (fun hi' mem' _ _ _ => .fallback hi' mem')
  | .memSoa d =>
    match execMemSoaHi d hi mem hhi with
    | .ok _ hi' mem' => .ok d.exitOff hi' mem'
    | .fallback hi' mem' => .fallback hi' mem'
  | .float64 _ => .fallback hi mem

public theorem execStdKernelHi_addMul_eq (d : AddMulDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execStdKernelHi (.addMul d) hi mem hhi =
      match execAddMulHi d hi mem hhi with
      | some (hi', mem') => .ok d.exitOff hi' mem'
      | none => .fallback hi mem := by
  unfold execStdKernelHi; dsimp only; rw [execAddMulHiCPS_eq]; unfold addMulOutDispatch
  cases execAddMulHi d hi mem hhi <;> rfl

public theorem execStdKernelHi_fallback_eq {desc : StdKernelDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} (h : execStdKernelHi desc hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  cases desc with
  | mem d =>
    dsimp only [execStdKernelHi] at h
    cases hsub : execMemKernelHi d hi mem hhi <;> simp only [hsub] at h <;> cases h
    exact execMemKernelHi_fallback_eq hsub
  | limbAdd d =>
    dsimp only [execStdKernelHi] at h; by_cases h64 : (System.Platform.numBits == 64) = true <;>
      simp only [h64, ↓reduceIte, Bool.false_eq_true] at h
    · cases hsub : execLimbAddHi d hi mem hhi <;> simp only [hsub] at h <;> cases h
      exact execLimbAddHi_fallback_eq hsub
    · cases h; exact ⟨rfl, rfl⟩
  | scan d =>
    dsimp only [execStdKernelHi] at h; by_cases h64 : (System.Platform.numBits == 64) = true <;>
      simp only [h64, ↓reduceIte, Bool.false_eq_true] at h
    · exact execScanKernelHiLin_fallback_eq h
    · cases h; exact ⟨rfl, rfl⟩
  | leb128 d =>
    dsimp only [execStdKernelHi] at h
    cases hsub : execLeb128KernelHiLin d hi mem hhi <;> simp only [hsub] at h <;> cases h
    exact execLeb128KernelHiLin_fallback_eq hsub
  | memBit d =>
    dsimp only [execStdKernelHi] at h
    cases hsub : execMemBitKernelHi d hi mem hhi <;> simp only [hsub] at h <;> cases h
    exact execMemBitKernelHi_fallback_eq hsub
  | indirectScan d => dsimp only [execStdKernelHi] at h; exact execIndirectScanHi_fallback_eq h
  | sortShift d =>
    dsimp only [execStdKernelHi] at h
    cases hsub : execSortShiftHi d hi mem hhi <;> simp only [hsub] at h <;> cases h
    exact execSortShiftHi_fallback_eq hsub
  | addMul d =>
    rw [execStdKernelHi_addMul_eq] at h
    cases hsub : execAddMulHi d hi mem hhi <;> simp only [hsub] at h <;> cases h
    exact ⟨rfl, rfl⟩
  | memSoa d =>
    dsimp only [execStdKernelHi] at h
    cases hsub : execMemSoaHi d hi mem hhi <;> simp only [hsub] at h <;> cases h
    exact execMemSoaHi_fallback_eq hsub
  | float64 _ => dsimp only [execStdKernelHi] at h; cases h; exact ⟨rfl, rfl⟩

/-! ## Zero-Allocation CPS Flat-Frame Executor for `IndirectScanDesc` (`subop = 6`) -/

private structure IndLink32U8D2SlotsOk (d : IndLink32U8Desc) (hiSz : Nat) : Prop where
  hsW : d.sW.toNat * 8 + 7 < hiSz
  hsPrev : d.sPrev.toNat * 8 + 7 < hiSz
  hsVis : d.sVis.toNat * 8 + 7 < hiSz
  hsNxt : d.sNxt.toNat * 8 + 7 < hiSz
  hsWb : d.sWb.toNat * 8 + 7 < hiSz
  hsP0 : d.sP0.toNat * 8 + 7 < hiSz
  hsP1 : d.sP1.toNat * 8 + 7 < hiSz

@[always_inline] private def indLink32U8D2Write3 (d : @& IndLink32U8Desc)
    (hiSz : Nat) (hlim : hiSz < USize.size) (hs : IndLink32U8D2SlotsOk d hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (w prev vis : UInt64) :
    { out : ByteArray // out.size = hiSz } :=
  let r1 := indSetSz hiSz hlim hi hhiSz d.sW w hs.hsW
  let r2 := indSetSz hiSz hlim r1.1 r1.2 d.sPrev prev hs.hsPrev
  indSetSz hiSz hlim r2.1 r2.2 d.sVis vis hs.hsVis

@[always_inline] private def indLink32U8D2Write7 (d : @& IndLink32U8Desc)
    (hiSz : Nat) (hlim : hiSz < USize.size) (hs : IndLink32U8D2SlotsOk d hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (w prev vis nxt wb p0 p1 : UInt64) :
    { out : ByteArray // out.size = hiSz } :=
  let r3 := indLink32U8D2Write3 d hiSz hlim hs hi hhiSz w prev vis
  let r4 := indSetSz hiSz hlim r3.1 r3.2 d.sNxt nxt hs.hsNxt
  let r5 := indSetSz hiSz hlim r4.1 r4.2 d.sWb wb hs.hsWb
  let r6 := indSetSz hiSz hlim r5.1 r5.2 d.sP0 p0 hs.hsP0
  indSetSz hiSz hlim r6.1 r6.2 d.sP1 p1 hs.hsP1

private theorem indLink32U8D2Write3_get_vis {d : IndLink32U8Desc}
    {hiSz : Nat} {hlim : hiSz < USize.size} {hs : IndLink32U8D2SlotsOk d hiSz}
    {hi : ByteArray} {hhiSz : hi.size = hiSz} {w prev vis : UInt64} {h1 h2} :
    Frame.get (indLink32U8D2Write3 d hiSz hlim hs hi hhiSz w prev vis).1 d.sVis h1 h2 = vis := by
  dsimp only [indLink32U8D2Write3]; exact indSetSz_get_self

private theorem indLink32U8D2Write3_get_w {d : IndLink32U8Desc}
    (hWPrev : d.sW ≠ d.sPrev) (hWVis : d.sW ≠ d.sVis)
    {hiSz : Nat} {hlim : hiSz < USize.size} {hs : IndLink32U8D2SlotsOk d hiSz}
    {hi : ByteArray} {hhiSz : hi.size = hiSz} {w prev vis : UInt64} {h1 h2} :
    Frame.get (indLink32U8D2Write3 d hiSz hlim hs hi hhiSz w prev vis).1 d.sW h1 h2 = w := by
  dsimp only [indLink32U8D2Write3] at h1 h2 ⊢
  rw [indSetSz_get_other hWVis.symm (hs2 := hs.hsW),
    indSetSz_get_other hWPrev.symm (hs2 := hs.hsW), indSetSz_get_self]

private theorem indLink32U8D2Write7_get_vis {d : IndLink32U8Desc}
    (hVisNe : d.sVis ≠ d.sNxt ∧ d.sVis ≠ d.sWb ∧ d.sVis ≠ d.sP0 ∧ d.sVis ≠ d.sP1)
    {hiSz : Nat} {hlim : hiSz < USize.size} {hs : IndLink32U8D2SlotsOk d hiSz}
    {hi : ByteArray} {hhiSz : hi.size = hiSz} {w prev vis nxt wb p0 p1 : UInt64} {h1 h2} :
    Frame.get (indLink32U8D2Write7 d hiSz hlim hs hi hhiSz w prev vis nxt wb p0 p1).1
      d.sVis h1 h2 = vis := by
  dsimp only [indLink32U8D2Write7] at h1 h2 ⊢
  rw [indSetSz_get_other hVisNe.2.2.2.symm (hs2 := hs.hsVis),
    indSetSz_get_other hVisNe.2.2.1.symm (hs2 := hs.hsVis),
    indSetSz_get_other hVisNe.2.1.symm (hs2 := hs.hsVis),
    indSetSz_get_other hVisNe.1.symm (hs2 := hs.hsVis), indLink32U8D2Write3_get_vis]

private theorem indLink32U8D2Write7_get_w {d : IndLink32U8Desc}
    (hWNe : d.sW ≠ d.sPrev ∧ d.sW ≠ d.sVis ∧ d.sW ≠ d.sNxt ∧ d.sW ≠ d.sWb ∧
      d.sW ≠ d.sP0 ∧ d.sW ≠ d.sP1)
    {hiSz : Nat} {hlim : hiSz < USize.size} {hs : IndLink32U8D2SlotsOk d hiSz}
    {hi : ByteArray} {hhiSz : hi.size = hiSz} {w prev vis nxt wb p0 p1 : UInt64} {h1 h2} :
    Frame.get (indLink32U8D2Write7 d hiSz hlim hs hi hhiSz w prev vis nxt wb p0 p1).1
      d.sW h1 h2 = w := by
  dsimp only [indLink32U8D2Write7] at h1 h2 ⊢
  rw [indSetSz_get_other hWNe.2.2.2.2.2.symm (hs2 := hs.hsW),
    indSetSz_get_other hWNe.2.2.2.2.1.symm (hs2 := hs.hsW),
    indSetSz_get_other hWNe.2.2.2.1.symm (hs2 := hs.hsW),
    indSetSz_get_other hWNe.2.2.1.symm (hs2 := hs.hsW),
    indLink32U8D2Write3_get_w hWNe.1 hWNe.2.1]

private theorem ind_u32_beq_zero_of_toNat {f : UInt32} (h : f.toNat = 0) : (f == 0) = true :=
  beq_iff_eq.mpr (UInt32.toNat.inj h)

private theorem ind_u32_sub1_of_succ {f : UInt32} {n : Nat} (h : f.toNat = n + 1) :
    ¬ (f == 0) = true ∧ (f - 1).toNat = n := by
  have h0 : ¬ (f == 0) = true := fun hb =>
    Nat.noConfusion (h.symm.trans (congrArg UInt32.toNat (beq_iff_eq.mp hb)))
  exact ⟨h0, Nat.succ.inj ((ind_u32_sub1_eq h0).symm.trans h)⟩

private theorem ind_vis1_add_eq {vis0 vis : UInt64} {steps n : Nat}
    (hstepBound : steps + (n + 1) ≤ 65536) (hvisEq : vis = vis0 + UInt64.ofNat steps) :
    vis + 1 = vis0 + UInt64.ofNat (steps + 1) ∧ vis + 1 ≠ vis0 := by
  have hs1Le : steps + 1 ≤ 65536 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) steps) hstepBound
  have hs1Lt : steps + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hs1Le (by decide)
  have hsLt : steps < 2 ^ 64 := Nat.lt_trans (Nat.lt_succ_self steps) hs1Lt
  have heq : vis + 1 = vis0 + UInt64.ofNat (steps + 1) := by
    rw [hvisEq]; apply UInt64.toNat.inj
    have h1u : (1 : UInt64).toNat = 1 := rfl
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat', h1u]
    rw [Nat.mod_eq_of_lt hsLt, Nat.mod_eq_of_lt hs1Lt,
      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  exact ⟨heq, heq ▸ ind_vis_add_ne (Nat.succ_le_succ (Nat.zero_le steps)) hs1Le⟩

/-- Non-CPS zero-allocation specialized Mode D2 (`kitten_flip_literal`) loop returning the updated
frame `ByteArray` directly (`Frame.get hi' d.sVis == vis0` iff fallback). -/
private def indLink32U8D2HiFast (d : @& IndLink32U8Desc) (link tbl skipVal sz : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size) (hs : IndLink32U8D2SlotsOk d hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz)
    (fuel : UInt32) (w prev vis : UInt64) : ByteArray :=
  if h0 : fuel == 0 then hi
  else if w == d.sent then
    (indLink32U8D2Write3 d hiSz hlim hs hi hhiSz w prev vis).1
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
        if bv == skipVal then
          (indLink32U8D2Write7 d hiSz hlim hs hi hhiSz w prev vis1 nxt wb p0 p1).1
        else
          let pv := tbl + bv
          if h2a : indAddr1Ok sz pv then
            let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h2a))
            if bvv != d.imm then
              (indLink32U8D2Write7 d hiSz hlim hs hi hhiSz w prev vis1 nxt wb p0 p1).1
            else
              indLink32U8D2HiFast d link tbl skipVal sz mem hsz hszEq hiSz hlim hs
                hi hhiSz (fuel - 1) nxt w vis1
          else hi
      else hi
    else hi
termination_by fuel.toNat
decreasing_by exact (ind_u32_sub1_eq h0) ▸ Nat.lt_succ_self _

private theorem indLink32U8D2HiFast_size_aux (d : IndLink32U8Desc) (link tbl skipVal sz : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size) (hs : IndLink32U8D2SlotsOk d hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) :
    ∀ (n : Nat) (fuel : UInt32) (_ : fuel.toNat = n) (w prev vis : UInt64),
    (indLink32U8D2HiFast d link tbl skipVal sz mem hsz hszEq hiSz hlim hs
      hi hhiSz fuel w prev vis).size = hiSz
  | 0, fuel, hfn, w, prev, vis => by
    rw [indLink32U8D2HiFast.eq_1, dite_eq_left (ind_u32_beq_zero_of_toNat hfn)]; exact hhiSz
  | n + 1, fuel, hfn, w, prev, vis => by
    have ⟨h0, hf1⟩ := ind_u32_sub1_of_succ hfn
    rw [indLink32U8D2HiFast.eq_1, dite_eq_right h0]
    split
    · exact (indLink32U8D2Write3 d hiSz hlim hs hi hhiSz w prev vis).2
    · dsimp only; split
      · split
        · split
          · exact (indLink32U8D2Write7 d hiSz hlim hs hi hhiSz w prev (vis + 1) _ _ _ _).2
          · split
            · split
              · exact (indLink32U8D2Write7 d hiSz hlim hs hi hhiSz w prev (vis + 1) _ _ _ _).2
              · exact indLink32U8D2HiFast_size_aux d link tbl skipVal sz mem hsz hszEq hiSz hlim
                  hs hi hhiSz n (fuel - 1) hf1 _ _ _
            · exact hhiSz
        · exact hhiSz
      · exact hhiSz

private theorem indLink32U8D2HiFast_size (d : IndLink32U8Desc) (link tbl skipVal sz : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size) (hs : IndLink32U8D2SlotsOk d hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (fuel : UInt32) (w prev vis : UInt64) :
    (indLink32U8D2HiFast d link tbl skipVal sz mem hsz hszEq hiSz hlim hs
      hi hhiSz fuel w prev vis).size = hiSz :=
  indLink32U8D2HiFast_size_aux d link tbl skipVal sz mem hsz hszEq hiSz hlim hs
    hi hhiSz fuel.toNat fuel rfl w prev vis

private def IndLink32U8D2HiSpec (d : IndLink32U8Desc) (link tbl skipVal : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hiSz : Nat) (hlim : hiSz < USize.size) (hs : IndLink32U8D2SlotsOk d hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz)
    (vis0 : UInt64) (fuelN : Nat) (w prev vis : UInt64)
    (hi' : ByteArray) (hsz' : hi'.size = hiSz) : Prop :=
  let visF := Frame.get hi' d.sVis (by unfold Frame.SlotOk; rw [hsz']; exact hs.hsVis)
    (by rw [hsz']; exact hlim)
  let wF := Frame.get hi' d.sW (by unfold Frame.SlotOk; rw [hsz']; exact hs.hsW)
    (by rw [hsz']; exact hlim)
  (visF = vis0 → hi' = hi ∧
    indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz fuelN w prev vis =
      none) ∧
  (visF ≠ vis0 →
    match indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
        fuelN w prev vis with
    | none => False
    | some r =>
      r.isEnd = (wF == d.sent) ∧
      if r.isEnd then
        hi' = (indLink32U8D2Write3 d hiSz hlim hs hi hhiSz r.w r.prev r.vis).1
      else
        hi' = (indLink32U8D2Write7 d hiSz hlim hs hi hhiSz r.w r.prev r.vis
          r.nxt r.wb r.p0 r.p1).1)

private theorem indLink32U8D2HiSpec_none {d : IndLink32U8Desc} {link tbl skipVal : UInt64}
    {mem : ByteArray} {hsz : mem.size < USize.size}
    {hiSz : Nat} {hlim : hiSz < USize.size} {hs : IndLink32U8D2SlotsOk d hiSz}
    {hi : ByteArray} {hhiSz : hi.size = hiSz} {vis0 : UInt64}
    (hvis0Get : Frame.get hi d.sVis (by unfold Frame.SlotOk; rw [hhiSz]; exact hs.hsVis)
      (by rw [hhiSz]; exact hlim) = vis0)
    {fuelN : Nat} {w prev vis : UInt64} {hi' : ByteArray} {hsz' : hi'.size = hiSz}
    (hUnf : hi' = hi)
    (hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
      fuelN w prev vis = none) :
    IndLink32U8D2HiSpec d link tbl skipVal mem hsz hiSz hlim hs hi hhiSz vis0
      fuelN w prev vis hi' hsz' := by
  subst hUnf; unfold IndLink32U8D2HiSpec; dsimp only
  rw [hvis0Get, hcore]; exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩

private theorem indLink32U8D2HiSpec_end {d : IndLink32U8Desc}
    (hWPrev : d.sW ≠ d.sPrev) (hWVis : d.sW ≠ d.sVis)
    {link tbl skipVal : UInt64} {mem : ByteArray} {hsz : mem.size < USize.size}
    {hiSz : Nat} {hlim : hiSz < USize.size} {hs : IndLink32U8D2SlotsOk d hiSz}
    {hi : ByteArray} {hhiSz : hi.size = hiSz} {vis0 : UInt64}
    {fuelN : Nat} {w prev vis : UInt64} {hi' : ByteArray} {hsz' : hi'.size = hiSz}
    (hUnf : hi' = (indLink32U8D2Write3 d hiSz hlim hs hi hhiSz w prev vis).1)
    (hsent : (w == d.sent) = true) (hvisNe : vis ≠ vis0)
    (hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
      fuelN w prev vis = some ⟨true, w, prev, vis, 0, 0, 0, 0, 0, 0, 0⟩) :
    IndLink32U8D2HiSpec d link tbl skipVal mem hsz hiSz hlim hs hi hhiSz vis0
      fuelN w prev vis hi' hsz' := by
  subst hUnf; unfold IndLink32U8D2HiSpec; dsimp only
  rw [indLink32U8D2Write3_get_vis, indLink32U8D2Write3_get_w hWPrev hWVis, hcore]
  exact ⟨fun h => absurd h hvisNe, fun _ => ⟨hsent.symm, rfl⟩⟩

private theorem indLink32U8D2HiSpec_hit7 {d : IndLink32U8Desc}
    (hVisNe : d.sVis ≠ d.sNxt ∧ d.sVis ≠ d.sWb ∧ d.sVis ≠ d.sP0 ∧ d.sVis ≠ d.sP1)
    (hWNe : d.sW ≠ d.sPrev ∧ d.sW ≠ d.sVis ∧ d.sW ≠ d.sNxt ∧ d.sW ≠ d.sWb ∧
      d.sW ≠ d.sP0 ∧ d.sW ≠ d.sP1)
    {link tbl skipVal : UInt64} {mem : ByteArray} {hsz : mem.size < USize.size}
    {hiSz : Nat} {hlim : hiSz < USize.size} {hs : IndLink32U8D2SlotsOk d hiSz}
    {hi : ByteArray} {hhiSz : hi.size = hiSz} {vis0 : UInt64}
    {fuelN : Nat} {w prev vis nxt wb p0 p1 bv pv bvv : UInt64}
    {hi' : ByteArray} {hsz' : hi'.size = hiSz}
    (hUnf : hi' = (indLink32U8D2Write7 d hiSz hlim hs hi hhiSz w prev (vis + 1) nxt wb p0 p1).1)
    (hsent : ¬ (w == d.sent) = true) (hvis1Ne : vis + 1 ≠ vis0)
    (hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
      fuelN w prev vis = some ⟨false, w, prev, vis + 1, nxt, wb, p0, p1, bv, pv, bvv⟩) :
    IndLink32U8D2HiSpec d link tbl skipVal mem hsz hiSz hlim hs hi hhiSz vis0
      fuelN w prev vis hi' hsz' := by
  subst hUnf; unfold IndLink32U8D2HiSpec; dsimp only
  rw [indLink32U8D2Write7_get_vis hVisNe, indLink32U8D2Write7_get_w hWNe, hcore]
  exact ⟨fun h => absurd h hvis1Ne, fun _ => ⟨(Bool.eq_false_iff.mpr hsent).symm, rfl⟩⟩

private theorem indLink32U8D2HiSpec_step {d : IndLink32U8Desc} {link tbl skipVal : UInt64}
    {mem : ByteArray} {hsz : mem.size < USize.size}
    {hiSz : Nat} {hlim : hiSz < USize.size} {hs : IndLink32U8D2SlotsOk d hiSz}
    {hi : ByteArray} {hhiSz : hi.size = hiSz} {vis0 : UInt64}
    {n1 n2 : Nat} {w1 prev1 vis1 w2 prev2 vis2 : UInt64}
    {hi1 hi2 : ByteArray} {hsz1 : hi1.size = hiSz} {hsz2 : hi2.size = hiSz}
    (hUnf : hi1 = hi2)
    (hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
      n1 w1 prev1 vis1 =
      indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
        n2 w2 prev2 vis2)
    (hrec : IndLink32U8D2HiSpec d link tbl skipVal mem hsz hiSz hlim hs hi hhiSz vis0
      n2 w2 prev2 vis2 hi2 hsz2) :
    IndLink32U8D2HiSpec d link tbl skipVal mem hsz hiSz hlim hs hi hhiSz vis0
      n1 w1 prev1 vis1 hi1 hsz1 := by
  subst hUnf; unfold IndLink32U8D2HiSpec at hrec ⊢; dsimp only at hrec ⊢; rw [hcore]; exact hrec

private theorem indLink32U8D2HiFast_spec_aux (d : IndLink32U8Desc)
    (hVisNe : d.sVis ≠ d.sNxt ∧ d.sVis ≠ d.sWb ∧ d.sVis ≠ d.sP0 ∧ d.sVis ≠ d.sP1)
    (hWNe : d.sW ≠ d.sPrev ∧ d.sW ≠ d.sVis ∧ d.sW ≠ d.sNxt ∧ d.sW ≠ d.sWb ∧
      d.sW ≠ d.sP0 ∧ d.sW ≠ d.sP1)
    (link tbl skipVal sz : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size) (hs : IndLink32U8D2SlotsOk d hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz) (vis0 : UInt64)
    (hvis0Get : Frame.get hi d.sVis (by unfold Frame.SlotOk; rw [hhiSz]; exact hs.hsVis)
      (by rw [hhiSz]; exact hlim) = vis0) :
    ∀ (n : Nat) (fuel : UInt32) (_ : fuel.toNat = n)
      (steps : Nat) (_ : steps + n ≤ 65536)
      (w prev vis : UInt64) (_ : vis = vis0 + UInt64.ofNat steps)
      (_ : steps = 0 → w ≠ d.sent),
    IndLink32U8D2HiSpec d link tbl skipVal mem hsz hiSz hlim hs hi hhiSz vis0 n w prev vis
      (indLink32U8D2HiFast d link tbl skipVal sz mem hsz hszEq hiSz hlim hs
        hi hhiSz fuel w prev vis)
      (indLink32U8D2HiFast_size d link tbl skipVal sz mem hsz hszEq hiSz hlim hs
        hi hhiSz fuel w prev vis)
  | 0, fuel, hfn, _, _, w, prev, vis, _, _ =>
    indLink32U8D2HiSpec_none hvis0Get
      ((indLink32U8D2HiFast.eq_1 d link tbl skipVal sz mem hsz hszEq hiSz hlim hs
        hi hhiSz fuel w prev vis).trans (dite_eq_left (ind_u32_beq_zero_of_toNat hfn))) rfl
  | n + 1, fuel, hfn, steps, hstepBound, w, prev, vis, hvisEq, hStart => by
    have ⟨h0, hf1⟩ := ind_u32_sub1_of_succ hfn
    have hUnf := (indLink32U8D2HiFast.eq_1 d link tbl skipVal sz mem hsz hszEq hiSz hlim hs
      hi hhiSz fuel w prev vis).trans (dite_eq_right h0)
    by_cases hsent : (w == d.sent) = true
    · rw [ite_eq_left hsent] at hUnf
      have hpos : 1 ≤ steps := by
        cases steps with
        | zero => exact absurd (beq_iff_eq.mp hsent) (hStart rfl)
        | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      have hsLe : steps ≤ 65536 :=
        Nat.le_trans (Nat.le_add_right steps (n + 1)) hstepBound
      exact indLink32U8D2HiSpec_end hWNe.1 hWNe.2.1 hUnf hsent
        (hvisEq ▸ ind_vis_add_ne hpos hsLe)
        (by dsimp only [indLink32U8Core]; rw [Bool.true_and, ite_eq_left hsent])
    · rw [ite_eq_right hsent] at hUnf
      have ⟨hvis1Eq, hvis1Ne⟩ := ind_vis1_add_eq hstepBound hvisEq
      have hSentCond : ¬ (true && (w == d.sent)) = true := by
        rw [Bool.true_and]; exact hsent
      let wp0 := (w <<< 1) &&& 0xffffffff
      let p0 := link + (wp0 <<< 2)
      by_cases h0a : indAddr4Ok sz p0 = true
      · rw [dite_eq_left h0a] at hUnf
        have h0a' : indAddr4Ok mem.size.toUInt64 p0 = true := hszEq ▸ h0a
        let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz h0a') hsz
        let wp1 := (wp0 + 1) &&& 0xffffffff
        let p1 := link + (wp1 <<< 2)
        by_cases h1a : indAddr4Ok sz p1 = true
        · rw [dite_eq_left h1a] at hUnf
          have h1a' : indAddr4Ok mem.size.toUInt64 p1 = true := hszEq ▸ h1a
          let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h1a') hsz
          let bv := wb &&& d.mask
          by_cases hsk : (bv == skipVal) = true
          · rw [ite_eq_left hsk] at hUnf
            exact indLink32U8D2HiSpec_hit7 hVisNe hWNe hUnf hsent hvis1Ne (by
              dsimp only [indLink32U8Core]
              rw [ite_eq_right hSentCond, dite_eq_left h0a', dite_eq_left h1a', ite_eq_left hsk])
          · rw [ite_eq_right hsk] at hUnf
            let pv := tbl + bv
            by_cases h2a : indAddr1Ok sz pv = true
            · rw [dite_eq_left h2a] at hUnf
              have h2a' : indAddr1Ok mem.size.toUInt64 pv = true := hszEq ▸ h2a
              let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz h2a')
              by_cases hne : (bvv != d.imm) = true
              · rw [ite_eq_left hne] at hUnf
                exact indLink32U8D2HiSpec_hit7 hVisNe hWNe hUnf hsent hvis1Ne (by
                  dsimp only [indLink32U8Core]
                  rw [ite_eq_right hSentCond, dite_eq_left h0a', dite_eq_left h1a',
                    ite_eq_right hsk, dite_eq_left h2a', ite_eq_left hne])
              · rw [ite_eq_right hne] at hUnf
                have hsb' : steps + 1 + n ≤ 65536 := by
                  rw [Nat.add_right_comm]; exact hstepBound
                exact indLink32U8D2HiSpec_step hUnf (by
                    dsimp only [indLink32U8Core]
                    rw [ite_eq_right hSentCond, dite_eq_left h0a', dite_eq_left h1a',
                      ite_eq_right hsk, dite_eq_left h2a', ite_eq_right hne])
                  (indLink32U8D2HiFast_spec_aux d hVisNe hWNe link tbl skipVal sz mem hsz hszEq
                    hiSz hlim hs hi hhiSz vis0 hvis0Get n (fuel - 1) hf1 (steps + 1) hsb'
                    nxt w (vis + 1) hvis1Eq (fun h => Nat.noConfusion h))
            · rw [dite_eq_right h2a] at hUnf
              have h2a' : ¬ indAddr1Ok mem.size.toUInt64 pv = true := hszEq ▸ h2a
              exact indLink32U8D2HiSpec_none hvis0Get hUnf (by
                dsimp only [indLink32U8Core]
                rw [ite_eq_right hSentCond, dite_eq_left h0a', dite_eq_left h1a',
                  ite_eq_right hsk, dite_eq_right h2a'])
        · rw [dite_eq_right h1a] at hUnf
          have h1a' : ¬ indAddr4Ok mem.size.toUInt64 p1 = true := hszEq ▸ h1a
          exact indLink32U8D2HiSpec_none hvis0Get hUnf (by
            dsimp only [indLink32U8Core]
            rw [ite_eq_right hSentCond, dite_eq_left h0a', dite_eq_right h1a'])
      · rw [dite_eq_right h0a] at hUnf
        have h0a' : ¬ indAddr4Ok mem.size.toUInt64 p0 = true := hszEq ▸ h0a
        exact indLink32U8D2HiSpec_none hvis0Get hUnf (by
          dsimp only [indLink32U8Core]; rw [ite_eq_right hSentCond, dite_eq_right h0a'])

private abbrev IndKOk (out : KernelLinOut Nat) (α : Type) :=
  (exitOffU : USize) → (hi' mem' : ByteArray) →
  (∃ ex, exitOffU = USize.ofNat ex ∧ out = .ok ex hi' mem') → α

private abbrev IndKFail (out : KernelLinOut Nat) (α : Type) :=
  (hi' mem' : ByteArray) → out = .fallback hi' mem' → α

private theorem dite_eq_const {p : Prop} [Decidable p] {α : Type} {x : α}
    {t : p → α} {e : ¬ p → α} (ht : ∀ h, t h = x) (he : ∀ h, e h = x) :
    dite p t e = x := by
  by_cases h : p
  · rw [dite_eq_left h]; exact ht h
  · rw [dite_eq_right h]; exact he h

private theorem dite_step {p : Prop} [Decidable p] {α : Type} {f : α} {t : p → α}
    (h : ∀ hp, t hp = f) : (if hp : p then t hp else f) = f :=
  dite_eq_const h (fun _ => rfl)

private theorem indLink32U8Core_sent {link tbl mask imm sent : UInt64} {skip? : Option UInt64}
    {mem : ByteArray} {hsz : mem.size < USize.size} {n : Nat} {w prev vis : UInt64}
    (hsent : (w == sent) = true) :
    indLink32U8Core true link tbl mask imm sent skip? mem hsz (n + 1) w prev vis =
      some ⟨true, w, prev, vis, 0, 0, 0, 0, 0, 0, 0⟩ := by
  change (if true && (w == sent) then _ else _) = _
  rw [Bool.true_and, ite_eq_left hsent]

private theorem indLinOutDispatch_congr {α : Type} {o1 o2 : KernelLinOut Nat} (ho : o1 = o2)
    {kOk1 : IndKOk o1 α} {kFail1 : IndKFail o1 α}
    {kOk2 : IndKOk o2 α} {kFail2 : IndKFail o2 α}
    (hok : ∀ exU hi' mem' h1 h2, kOk1 exU hi' mem' h1 = kOk2 exU hi' mem' h2)
    (hfl : ∀ hi' mem' h1 h2, kFail1 hi' mem' h1 = kFail2 hi' mem' h2) :
    indLinOutDispatch o1 kOk1 kFail1 = indLinOutDispatch o2 kOk2 kFail2 := by
  subst ho; unfold indLinOutDispatch
  cases o1 with
  | ok ex hi' mem' => exact hok _ _ _ _ _
  | fallback hi' mem' => exact hfl _ _ _ _

private theorem indLinOutDispatch_trans {α : Type} {x : α} {o1 o2 : KernelLinOut Nat}
    {kOk1 : IndKOk o1 α} {kFail1 : IndKFail o1 α}
    {kOk2 : IndKOk o2 α} {kFail2 : IndKFail o2 α}
    (hx : x = indLinOutDispatch o1 kOk1 kFail1) (ho : o2 = o1)
    (hok : ∀ exU hi' mem' h1 h2, kOk1 exU hi' mem' h1 = kOk2 exU hi' mem' h2)
    (hfl : ∀ hi' mem' h1 h2, kFail1 hi' mem' h1 = kFail2 hi' mem' h2) :
    x = indLinOutDispatch o2 kOk2 kFail2 :=
  hx.trans (indLinOutDispatch_congr ho.symm hok hfl)

private theorem ind_u64_lt_pair {a b c : UInt64} (h : (a < b && b < c) = true) :
    a < b ∧ b < c :=
  let h1 := Bool.and_eq_true_iff.mp h
  ⟨of_decide_eq_true h1.1, of_decide_eq_true h1.2⟩

private theorem ind_ok_eq {a b : Nat} {x y mem : ByteArray} (h1 : a = b) (h2 : x = y) :
    KernelLinOut.ok a x mem = KernelLinOut.ok b y mem := by
  rw [h1, h2]

private theorem ind_vis0_add_zero (vis0 : UInt64) : vis0 = vis0 + UInt64.ofNat 0 :=
  (UInt64.add_zero vis0).symm

/-! ### Mode A (`execIndU32U8HiCPS`) -/

private structure IndU32U8Ctx (d : IndU32U8Desc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (i0 lim arr tbl off : UInt64) : Prop where
  hsz : mem.size < USize.size
  hsIdx : d.sIdx.toNat * 8 + 7 < hi.size
  hsLim : d.sLim.toNat * 8 + 7 < hi.size
  hsArr : d.sArr.toNat * 8 + 7 < hi.size
  hsTbl : d.sTbl.toNat * 8 + 7 < hi.size
  hsCand : d.sCand.toNat * 8 + 7 < hi.size
  hi0 : i0 = Frame.get hi d.sIdx hsIdx hhi
  hlim : lim = Frame.get hi d.sLim hsLim hhi
  harr : arr = Frame.get hi d.sArr hsArr hhi
  htbl : tbl = Frame.get hi d.sTbl hsTbl hhi
  hoff : (d.sOff? = none ∧ off = 0) ∨
    (∃ (sO : Slot) (hO : sO.toNat * 8 + 7 < hi.size),
      d.sOff? = some sO ∧ off = Frame.get hi sO hO hhi)

private theorem execIndU32U8Hi_fail (d : IndU32U8Desc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (h : ¬ (mem.size < USize.size ∧ d.sIdx.toNat * 8 + 7 < hi.size ∧
      d.sLim.toNat * 8 + 7 < hi.size ∧ d.sArr.toNat * 8 + 7 < hi.size ∧
      d.sTbl.toNat * 8 + 7 < hi.size ∧ d.sCand.toNat * 8 + 7 < hi.size)) :
    execIndU32U8Hi d hi mem hhi = .fallback hi mem :=
  dite_step fun h1 => dite_step fun h2 => dite_step fun h3 => dite_step fun h4 =>
  dite_step fun h5 => dite_step fun h6 => absurd ⟨h1, h2, h3, h4, h5, h6⟩ h

private theorem execIndU32U8Hi_off_fail (d : IndU32U8Desc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hsz : mem.size < USize.size)
    (hsIdx : d.sIdx.toNat * 8 + 7 < hi.size) (hsLim : d.sLim.toNat * 8 + 7 < hi.size)
    (hsArr : d.sArr.toNat * 8 + 7 < hi.size) (hsTbl : d.sTbl.toNat * 8 + 7 < hi.size)
    (hsCand : d.sCand.toNat * 8 + 7 < hi.size)
    {sO : Slot} (hso : d.sOff? = some sO) (hno : ¬ sO.toNat * 8 + 7 < hi.size) :
    execIndU32U8Hi d hi mem hhi = .fallback hi mem := by
  unfold execIndU32U8Hi
  rw [dite_eq_left hsz, dite_eq_left hsIdx, dite_eq_left hsLim, dite_eq_left hsArr,
    dite_eq_left hsTbl, dite_eq_left hsCand]
  dsimp only; rw [hso]; dsimp only; rw [dite_eq_right hno]

private theorem execIndU32U8Hi_open {d : IndU32U8Desc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {i0 lim arr tbl off : UInt64}
    (hc : IndU32U8Ctx d hi mem hhi i0 lim arr tbl off) :
    execIndU32U8Hi d hi mem hhi =
      match indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm mem hc.hsz i0 with
      | none => .fallback hi mem
      | some (found, iF, candF, vF) =>
        match d.sVal? with
        | none =>
          let r1 := indSetSz hi.size hhi hi rfl d.sIdx iF hc.hsIdx
          let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sCand candF hc.hsCand
          .ok (if found then d.foundOff else d.exitOff) r2.1 mem
        | some sV =>
          if hsV : sV.toNat * 8 + 7 < hi.size then
            let r1 := indSetSz hi.size hhi hi rfl d.sIdx iF hc.hsIdx
            let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sCand candF hc.hsCand
            let r3 := indSetSz hi.size hhi r2.1 r2.2 sV vF hsV
            .ok (if found then d.foundOff else d.exitOff) r3.1 mem
          else .fallback hi mem := by
  rcases hc with ⟨hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, hi0, hlim, harr, htbl, hoff⟩
  subst hi0; subst hlim; subst harr; subst htbl
  unfold execIndU32U8Hi
  rw [dite_eq_left hsz, dite_eq_left hsIdx, dite_eq_left hsLim, dite_eq_left hsArr,
    dite_eq_left hsTbl, dite_eq_left hsCand]
  rcases hoff with ⟨hso, rfl⟩ | ⟨sO, hO, hso, rfl⟩
  · conv => lhs; dsimp only; rw (occs := .pos [1]) [hso]
    rfl
  · conv => lhs; dsimp only; rw (occs := .pos [1]) [hso]; dsimp only; rw [dite_eq_left hO]
    rfl

private theorem execIndU32U8Hi_core_none {d : IndU32U8Desc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {i0 lim arr tbl off : UInt64}
    (hc : IndU32U8Ctx d hi mem hhi i0 lim arr tbl off)
    (hN : indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm mem hc.hsz i0 =
      none) : execIndU32U8Hi d hi mem hhi = .fallback hi mem :=
  (execIndU32U8Hi_open hc).trans (by rw [hN])

private theorem execIndU32U8Hi_core_some_none {d : IndU32U8Desc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {i0 lim arr tbl off : UInt64}
    (hc : IndU32U8Ctx d hi mem hhi i0 lim arr tbl off) {found : Bool} {iF candF vF : UInt64}
    (hO' : indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm mem hc.hsz i0 =
      some (found, iF, candF, vF)) (hsv : d.sVal? = none) :
    let r1 := indSetSz hi.size hhi hi rfl d.sIdx iF hc.hsIdx
    let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sCand candF hc.hsCand
    execIndU32U8Hi d hi mem hhi = .ok (if found then d.foundOff else d.exitOff) r2.1 mem :=
  (execIndU32U8Hi_open hc).trans (by rw [hO']; dsimp only; rw [hsv])

private theorem execIndU32U8Hi_core_some_ok {d : IndU32U8Desc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {i0 lim arr tbl off : UInt64}
    (hc : IndU32U8Ctx d hi mem hhi i0 lim arr tbl off) {found : Bool} {iF candF vF : UInt64}
    (hO' : indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm mem hc.hsz i0 =
      some (found, iF, candF, vF))
    {sV : Slot} (hsv : d.sVal? = some sV) (hsV : sV.toNat * 8 + 7 < hi.size) :
    let r1 := indSetSz hi.size hhi hi rfl d.sIdx iF hc.hsIdx
    let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sCand candF hc.hsCand
    let r3 := indSetSz hi.size hhi r2.1 r2.2 sV vF hsV
    execIndU32U8Hi d hi mem hhi = .ok (if found then d.foundOff else d.exitOff) r3.1 mem :=
  (execIndU32U8Hi_open hc).trans (by rw [hO']; dsimp only; rw [hsv]; exact dite_eq_left hsV)

private theorem execIndU32U8Hi_core_some_fail {d : IndU32U8Desc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {i0 lim arr tbl off : UInt64}
    (hc : IndU32U8Ctx d hi mem hhi i0 lim arr tbl off) {found : Bool} {iF candF vF : UInt64}
    (hO' : indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm mem hc.hsz i0 =
      some (found, iF, candF, vF))
    {sV : Slot} (hsv : d.sVal? = some sV) (hnv : ¬ sV.toNat * 8 + 7 < hi.size) :
    execIndU32U8Hi d hi mem hhi = .fallback hi mem :=
  (execIndU32U8Hi_open hc).trans (by rw [hO']; dsimp only; rw [hsv]; exact dite_eq_right hnv)

@[always_inline] private def execIndU32U8FinishCPS {α : Type} (d : @& IndU32U8Desc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size) (i0 lim arr tbl off : UInt64)
    (hc : IndU32U8Ctx d hi mem hhi i0 lim arr tbl off) (found : Bool) (iF candF vF : UInt64)
    (hO' : indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm mem hc.hsz i0 =
      some (found, iF, candF, vF))
    (kOk : IndKOk (execIndU32U8Hi d hi mem hhi) α)
    (kFail : IndKFail (execIndU32U8Hi d hi mem hhi) α) : α :=
  match hsv : d.sVal? with
  | none =>
    let r1 := indSetSz hi.size hhi hi rfl d.sIdx iF hc.hsIdx
    let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sCand candF hc.hsCand
    let ex := if found then d.foundOff else d.exitOff
    kOk (USize.ofNat ex) r2.1 mem ⟨ex, rfl, execIndU32U8Hi_core_some_none hc hO' hsv⟩
  | some sV =>
    if hsVU : indSlotByteOkU hi.usize sV.toUSize then
      have hsV : sV.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsVU
      let r1 := indSetSz hi.size hhi hi rfl d.sIdx iF hc.hsIdx
      let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sCand candF hc.hsCand
      let r3 := indSetSz hi.size hhi r2.1 r2.2 sV vF hsV
      let ex := if found then d.foundOff else d.exitOff
      kOk (USize.ofNat ex) r3.1 mem ⟨ex, rfl, execIndU32U8Hi_core_some_ok hc hO' hsv hsV⟩
    else
      kFail hi mem (execIndU32U8Hi_core_some_fail hc hO' hsv
        (fun h => hsVU ((indSlotByteOkU_iff hhi).mpr h)))

private theorem execIndU32U8FinishCPS_eq {α : Type} {d : IndU32U8Desc}
    {hi mem : ByteArray} {hhi : hi.size < USize.size} {i0 lim arr tbl off : UInt64}
    {hc : IndU32U8Ctx d hi mem hhi i0 lim arr tbl off} {found : Bool} {iF candF vF : UInt64}
    {hO' : indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm mem hc.hsz i0 =
      some (found, iF, candF, vF)}
    {kOk : IndKOk (execIndU32U8Hi d hi mem hhi) α}
    {kFail : IndKFail (execIndU32U8Hi d hi mem hhi) α} :
    execIndU32U8FinishCPS d hi mem hhi i0 lim arr tbl off hc found iF candF vF hO' kOk kFail =
      indLinOutDispatch (execIndU32U8Hi d hi mem hhi) kOk kFail := by
  unfold execIndU32U8FinishCPS; split
  · exact indLinOutDispatch_okEx kOk kFail _
  · exact dite_eq_const (fun _ => indLinOutDispatch_okEx kOk kFail _)
      (fun _ => indLinOutDispatch_fallback kOk kFail _)

@[always_inline] private def execIndU32U8RunOffCPS {α : Type} (d : @& IndU32U8Desc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size) (i0 lim arr tbl off : UInt64)
    (hc : IndU32U8Ctx d hi mem hhi i0 lim arr tbl off)
    (kOk : IndKOk (execIndU32U8Hi d hi mem hhi) α)
    (kFail : IndKFail (execIndU32U8Hi d hi mem hhi) α) : α :=
  if hfast : i0 < lim && lim < 0xffffffffffffffff then
    have ⟨hlti, hlimMax⟩ := ind_u64_lt_pair hfast
    let szU64 := mem.usize.toUInt64
    have hszEq := ind_usize_toUInt64 hc.hsz
    let iF := indU32U8IdxFast d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm
      szU64 mem hc.hsz hszEq i0
    have hsp := indU32U8IdxFast_spec d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm
      szU64 mem hc.hsz hszEq i0 hlti hlimMax
    if hlt : iF < lim then
      let a4 := indU32Addr arr (if d.sOff?.isSome then off + iF else iF)
      have h4 := hsp.1 hlt
      let candF := ld4 mem a4.toUSize (indAddr4Ok_lt hc.hsz (hszEq ▸ h4)) hc.hsz
      have h1 := hsp.2.1 hlt h4
      let vF := ld1 mem (tbl + candF).toUSize (indAddr1Ok_lt hc.hsz (hszEq ▸ h1))
      execIndU32U8FinishCPS d hi mem hhi i0 lim arr tbl off hc true iF candF vF
        (hsp.2.2.1 hlt h4 h1) kOk kFail
    else if heq : iF == lim then
      have hlimEq : iF = lim := beq_iff_eq.mp heq
      let a4 := indU32Addr arr (if d.sOff?.isSome then off + (lim - 1) else lim - 1)
      have h4 := hsp.2.2.2.1 hlimEq
      let candF := ld4 mem a4.toUSize (indAddr4Ok_lt hc.hsz (hszEq ▸ h4)) hc.hsz
      have h1 := hsp.2.2.2.2.1 hlimEq h4
      let vF := ld1 mem (tbl + candF).toUSize (indAddr1Ok_lt hc.hsz (hszEq ▸ h1))
      execIndU32U8FinishCPS d hi mem hhi i0 lim arr tbl off hc false lim candF vF
        (hsp.2.2.2.2.2.1 hlimEq h4 h1) kOk kFail
    else
      kFail hi mem (execIndU32U8Hi_core_none hc
        (hsp.2.2.2.2.2.2 hlt (fun h => heq (beq_iff_eq.mpr h))))
  else
    match hm : indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm mem hc.hsz i0
    with
    | none => kFail hi mem (execIndU32U8Hi_core_none hc hm)
    | some (found, iF, candF, vF) =>
      execIndU32U8FinishCPS d hi mem hhi i0 lim arr tbl off hc found iF candF vF hm kOk kFail

private theorem execIndU32U8RunOffCPS_eq {α : Type} {d : IndU32U8Desc}
    {hi mem : ByteArray} {hhi : hi.size < USize.size} {i0 lim arr tbl off : UInt64}
    {hc : IndU32U8Ctx d hi mem hhi i0 lim arr tbl off}
    {kOk : IndKOk (execIndU32U8Hi d hi mem hhi) α}
    {kFail : IndKFail (execIndU32U8Hi d hi mem hhi) α} :
    execIndU32U8RunOffCPS d hi mem hhi i0 lim arr tbl off hc kOk kFail =
      indLinOutDispatch (execIndU32U8Hi d hi mem hhi) kOk kFail := by
  unfold execIndU32U8RunOffCPS
  refine dite_eq_const (fun _ => dite_eq_const (fun _ => execIndU32U8FinishCPS_eq)
    (fun _ => dite_eq_const (fun _ => execIndU32U8FinishCPS_eq)
      (fun _ => indLinOutDispatch_fallback kOk kFail _))) (fun _ => ?_)
  split
  · exact indLinOutDispatch_fallback kOk kFail _
  · exact execIndU32U8FinishCPS_eq

@[inline] def execIndU32U8HiCPS {α : Type} (d : @& IndU32U8Desc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndU32U8Hi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndU32U8Hi d hi mem hhi = .fallback hi' mem' → α) : α :=
  if hsz : mem.size < USize.size then
    withIndSlotU hi hhi d.sIdx
      (fun h => kFail hi mem (execIndU32U8Hi_fail d hi mem hhi (fun hp => h hp.2.1)))
      fun i0 hsIdx hi0 =>
    withIndSlotU hi hhi d.sLim
      (fun h => kFail hi mem (execIndU32U8Hi_fail d hi mem hhi (fun hp => h hp.2.2.1)))
      fun lim hsLim hlim =>
    withIndSlotU hi hhi d.sArr
      (fun h => kFail hi mem (execIndU32U8Hi_fail d hi mem hhi (fun hp => h hp.2.2.2.1)))
      fun arr hsArr harr =>
    withIndSlotU hi hhi d.sTbl
      (fun h => kFail hi mem (execIndU32U8Hi_fail d hi mem hhi (fun hp => h hp.2.2.2.2.1)))
      fun tbl hsTbl htbl =>
    if hsCandU : indSlotByteOkU hi.usize d.sCand.toUSize then
      have hsCand : d.sCand.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsCandU
      match hso : d.sOff? with
      | none =>
        execIndU32U8RunOffCPS d hi mem hhi i0 lim arr tbl 0
          ⟨hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, hi0, hlim, harr, htbl, Or.inl ⟨hso, rfl⟩⟩
          kOk kFail
      | some sO =>
        withIndSlotU hi hhi sO
          (fun h => kFail hi mem
            (execIndU32U8Hi_off_fail d hi mem hhi hsz hsIdx hsLim hsArr hsTbl hsCand hso h))
          fun off hO hv =>
        execIndU32U8RunOffCPS d hi mem hhi i0 lim arr tbl off
          ⟨hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, hi0, hlim, harr, htbl,
            Or.inr ⟨sO, hO, hso, hv⟩⟩ kOk kFail
    else kFail hi mem (execIndU32U8Hi_fail d hi mem hhi
      (fun hp => hsCandU ((indSlotByteOkU_iff hhi).mpr hp.2.2.2.2.2)))
  else kFail hi mem (execIndU32U8Hi_fail d hi mem hhi (fun hp => hsz hp.1))

private theorem execIndU32U8HiCPS_eq {α : Type} (d : IndU32U8Desc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (kOk : IndKOk (execIndU32U8Hi d hi mem hhi) α)
    (kFail : IndKFail (execIndU32U8Hi d hi mem hhi) α) :
    execIndU32U8HiCPS d hi mem hhi kOk kFail =
      indLinOutDispatch (execIndU32U8Hi d hi mem hhi) kOk kFail := by
  have hFl := fun {hi' mem'} h =>
    indLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  unfold execIndU32U8HiCPS
  refine dite_eq_const (fun _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    dite_eq_const (fun _ => ?_) (fun _ => hFl _)) (fun _ => hFl _)
  split
  · exact execIndU32U8RunOffCPS_eq
  · exact withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => execIndU32U8RunOffCPS_eq

/-! ### Mode B1 (`execIndI32AbsScanHiCPS`) -/

@[noinline] private def indI32AbsScanCoreCold (vb : UInt64) (hasUnit : Bool) (unitVal : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (p0 lit320 : UInt64) :
    Option (IndAbsExit × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hsz 65536 p0 lit320

private structure IndAbsScanCtx (d : IndI32AbsScanDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (p0 vb lit320 : UInt64) (hasUnit : Bool)
    (unitVal : UInt64) : Prop where
  hsz : mem.size < USize.size
  hsP : d.sP.toNat * 8 + 7 < hi.size
  hsVb : d.sVb.toNat * 8 + 7 < hi.size
  hsL32 : d.sLit32.toNat * 8 + 7 < hi.size
  hsLit : d.sLit.toNat * 8 + 7 < hi.size
  hsSign : d.sSign.toNat * 8 + 7 < hi.size
  hsIdx : d.sIdx.toNat * 8 + 7 < hi.size
  hsValOut : d.sValOut.toNat * 8 + 7 < hi.size
  hp0 : p0 = Frame.get hi d.sP hsP hhi
  hvb : vb = Frame.get hi d.sVb hsVb hhi
  hlit320 : lit320 = Frame.get hi d.sLit32 hsL32 hhi
  huEq : (d.sUnit? = none ∧ hasUnit = false) ∨
    (∃ (sU : Slot) (hU : sU.toNat * 8 + 7 < hi.size),
      d.sUnit? = some sU ∧ hasUnit = true ∧ unitVal = Frame.get hi sU hU hhi)

private theorem indAbsScan_p0_bound {p0 : UInt64} (hpMax : p0 < 0xfffffffffff00000) :
    p0.toNat + 4 * (65536 : UInt32).toNat ≤ 0xfffffffffff80000 :=
  Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hpMax) _) (by decide)

private theorem execIndI32AbsScanHi_fail (d : IndI32AbsScanDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (h : ¬ (mem.size < USize.size ∧ d.sP.toNat * 8 + 7 < hi.size ∧
      d.sVb.toNat * 8 + 7 < hi.size ∧ d.sLit32.toNat * 8 + 7 < hi.size ∧
      d.sLit.toNat * 8 + 7 < hi.size ∧ d.sSign.toNat * 8 + 7 < hi.size ∧
      d.sIdx.toNat * 8 + 7 < hi.size ∧ d.sValOut.toNat * 8 + 7 < hi.size)) :
    execIndI32AbsScanHi d hi mem hhi = .fallback hi mem :=
  dite_step fun h1 => dite_step fun h2 => dite_step fun h3 => dite_step fun h4 =>
  dite_step fun h5 => dite_step fun h6 => dite_step fun h7 => dite_step fun h8 =>
  absurd ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ h

private theorem execIndI32AbsScanHi_unit_fail (d : IndI32AbsScanDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (hsz : mem.size < USize.size)
    (hsP : d.sP.toNat * 8 + 7 < hi.size) (hsVb : d.sVb.toNat * 8 + 7 < hi.size)
    (hsL32 : d.sLit32.toNat * 8 + 7 < hi.size) (hsLit : d.sLit.toNat * 8 + 7 < hi.size)
    (hsSign : d.sSign.toNat * 8 + 7 < hi.size) (hsIdx : d.sIdx.toNat * 8 + 7 < hi.size)
    (hsValOut : d.sValOut.toNat * 8 + 7 < hi.size)
    {sU : Slot} (hsu : d.sUnit? = some sU) (hnu : ¬ sU.toNat * 8 + 7 < hi.size) :
    execIndI32AbsScanHi d hi mem hhi = .fallback hi mem := by
  unfold execIndI32AbsScanHi
  rw [dite_eq_left hsz, dite_eq_left hsP, dite_eq_left hsVb, dite_eq_left hsL32,
    dite_eq_left hsLit, dite_eq_left hsSign, dite_eq_left hsIdx, dite_eq_left hsValOut]
  dsimp only; rw [hsu]; dsimp only; rw [dite_eq_right hnu]

private theorem execIndI32AbsScanHi_open {d : IndI32AbsScanDesc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {p0 vb lit320 unitVal : UInt64} {hasUnit : Bool}
    (hc : IndAbsScanCtx d hi mem hhi p0 vb lit320 hasUnit unitVal) :
    execIndI32AbsScanHi d hi mem hhi =
      match indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hc.hsz
          65536 p0 lit320 with
      | none => .fallback hi mem
      | some (ex, pF, lit32F, litF, signF, idxF, valOutF) =>
        let r1 := indSetSz hi.size hhi hi rfl d.sLit32 lit32F hc.hsL32
        let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sLit litF hc.hsLit
        let r3 := indSetSz hi.size hhi r2.1 r2.2 d.sSign signF hc.hsSign
        let r4 := indSetSz hi.size hhi r3.1 r3.2 d.sIdx idxF hc.hsIdx
        let r5 := indSetSz hi.size hhi r4.1 r4.2 d.sValOut valOutF hc.hsValOut
        let r6 := indSetSz hi.size hhi r5.1 r5.2 d.sP pF hc.hsP
        match ex with
        | .nonNeg => .ok d.nonNegOff r6.1 mem
        | .zero =>
          .ok d.zeroOff (indSetSz hi.size hhi r6.1 r6.2 d.sLit32 lit32F hc.hsL32).1 mem
        | .fail =>
          .ok d.failOff (indSetSz hi.size hhi r6.1 r6.2 d.sLit32 lit32F hc.hsL32).1 mem := by
  rcases hc with ⟨hsz, hsP, hsVb, hsL32, hsLit, hsSign, hsIdx, hsValOut, hp0, hvb, hlit320, huEq⟩
  subst hp0; subst hvb; subst hlit320
  unfold execIndI32AbsScanHi
  rw [dite_eq_left hsz, dite_eq_left hsP, dite_eq_left hsVb, dite_eq_left hsL32,
    dite_eq_left hsLit, dite_eq_left hsSign, dite_eq_left hsIdx, dite_eq_left hsValOut]
  rcases huEq with ⟨hsu, rfl⟩ | ⟨sU, hU, hsu, rfl, rfl⟩
  · conv => lhs; dsimp only; rw [hsu]
    rfl
  · conv => lhs; dsimp only; rw [hsu]; dsimp only; rw [dite_eq_left hU]
    rfl

private theorem execIndI32AbsScanHi_core_none {d : IndI32AbsScanDesc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {p0 vb lit320 unitVal : UInt64} {hasUnit : Bool}
    (hc : IndAbsScanCtx d hi mem hhi p0 vb lit320 hasUnit unitVal)
    (hN : indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hc.hsz
      65536 p0 lit320 = none) : execIndI32AbsScanHi d hi mem hhi = .fallback hi mem :=
  (execIndI32AbsScanHi_open hc).trans (by rw [hN])

@[always_inline] private def execIndI32AbsScanFinishCPS {α : Type} (d : @& IndI32AbsScanDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (p0 vb lit320 : UInt64) (hasUnit : Bool) (unitVal : UInt64)
    (hc : IndAbsScanCtx d hi mem hhi p0 vb lit320 hasUnit unitVal)
    (ex : IndAbsExit) (pF lit32F litF signF idxF valOutF : UInt64)
    (hO : indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hc.hsz
      65536 p0 lit320 = some (ex, pF, lit32F, litF, signF, idxF, valOutF))
    (kOk : IndKOk (execIndI32AbsScanHi d hi mem hhi) α) : α :=
  let r1 := indSetSz hi.size hhi hi rfl d.sLit32 lit32F hc.hsL32
  let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sLit litF hc.hsLit
  let r3 := indSetSz hi.size hhi r2.1 r2.2 d.sSign signF hc.hsSign
  let r4 := indSetSz hi.size hhi r3.1 r3.2 d.sIdx idxF hc.hsIdx
  let r5 := indSetSz hi.size hhi r4.1 r4.2 d.sValOut valOutF hc.hsValOut
  let r6 := indSetSz hi.size hhi r5.1 r5.2 d.sP pF hc.hsP
  match ex, hO with
  | .nonNeg, hO =>
    kOk (USize.ofNat d.nonNegOff) r6.1 mem
      ⟨d.nonNegOff, rfl, (execIndI32AbsScanHi_open hc).trans (by rw [hO])⟩
  | .zero, hO =>
    let r7 := indSetSz hi.size hhi r6.1 r6.2 d.sLit32 lit32F hc.hsL32
    kOk (USize.ofNat d.zeroOff) r7.1 mem
      ⟨d.zeroOff, rfl, (execIndI32AbsScanHi_open hc).trans (by rw [hO])⟩
  | .fail, hO =>
    let r7 := indSetSz hi.size hhi r6.1 r6.2 d.sLit32 lit32F hc.hsL32
    kOk (USize.ofNat d.failOff) r7.1 mem
      ⟨d.failOff, rfl, (execIndI32AbsScanHi_open hc).trans (by rw [hO])⟩

private theorem execIndI32AbsScanFinishCPS_eq {α : Type} {d : IndI32AbsScanDesc}
    {hi mem : ByteArray} {hhi : hi.size < USize.size}
    {p0 vb lit320 : UInt64} {hasUnit : Bool} {unitVal : UInt64}
    {hc : IndAbsScanCtx d hi mem hhi p0 vb lit320 hasUnit unitVal}
    {ex : IndAbsExit} {pF lit32F litF signF idxF valOutF : UInt64}
    {hO : indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hc.hsz
      65536 p0 lit320 = some (ex, pF, lit32F, litF, signF, idxF, valOutF)}
    {kOk : IndKOk (execIndI32AbsScanHi d hi mem hhi) α}
    {kFail : IndKFail (execIndI32AbsScanHi d hi mem hhi) α} :
    execIndI32AbsScanFinishCPS d hi mem hhi p0 vb lit320 hasUnit unitVal hc
      ex pF lit32F litF signF idxF valOutF hO kOk =
      indLinOutDispatch (execIndI32AbsScanHi d hi mem hhi) kOk kFail := by
  unfold execIndI32AbsScanFinishCPS; cases ex <;> exact indLinOutDispatch_okEx kOk kFail _

@[always_inline] private def execIndI32AbsScanRunCPS {α : Type} (d : @& IndI32AbsScanDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (p0 vb lit320 : UInt64) (hasUnit : Bool) (unitVal : UInt64)
    (hc : IndAbsScanCtx d hi mem hhi p0 vb lit320 hasUnit unitVal)
    (kOk : IndKOk (execIndI32AbsScanHi d hi mem hhi) α)
    (kFail : IndKFail (execIndI32AbsScanHi d hi mem hhi) α) : α :=
  if hpMax : p0 < 0xfffffffffff00000 then
    let szU64 := mem.usize.toUInt64
    have hszEq := ind_usize_toUInt64 hc.hsz
    let pF := indI32AbsScanPtrFast vb szU64 hasUnit unitVal mem hc.hsz hszEq 65536 p0 lit320
    have hsp := indI32AbsScanPtrFast_spec vb szU64 hasUnit unitVal mem hc.hsz hszEq
      65536 p0 lit320 p0 lit320 (UInt64.le_refl p0) (indAbsScan_p0_bound hpMax)
      (fun _ => rfl) (fun h => absurd rfl h) (fun h => absurd rfl h)
    if hfail : pF == 0xffffffffffffffff then
      kFail hi mem (execIndI32AbsScanHi_core_none hc (hsp.1 (beq_iff_eq.mp hfail)))
    else
      have hneF : pF ≠ 0xffffffffffffffff := fun h => hfail (beq_iff_eq.mpr h)
      have h4F := hsp.2.1 hneF
      let lit32F := if hpeq : pF == p0 then lit320
        else ld4 mem pF.toUSize
          (indAddr4Ok_lt hc.hsz (hszEq ▸ h4F (fun h => hpeq (beq_iff_eq.mpr h)))) hc.hsz
      let lit := indSext32 lit32F
      let sign := indAshr63 lit
      let idx := vb + ((lit ^^^ sign) - sign)
      have h1F := hsp.2.2.1 hneF h4F
      let raw := ld1 mem idx.toUSize (indAddr1Ok_lt hc.hsz (hszEq ▸ h1F))
      let valOut := (indSext8 raw ^^^ sign) - sign
      let p1 := pF + 4
      have hEq := hsp.2.2.2 hneF h4F h1F
      have h65 : (65536 : UInt32).toNat = 65536 := rfl
      if hneg : indIsNeg64 valOut then
        if hu : hasUnit && unitVal == 0 - lit then
          execIndI32AbsScanFinishCPS d hi mem hhi p0 vb lit320 hasUnit unitVal hc
            .fail p1 (0 - lit) lit sign idx valOut
            ((h65 ▸ hEq).trans ((ite_eq_left hneg).trans (ite_eq_left hu))) kOk
        else
          execIndI32AbsScanFinishCPS d hi mem hhi p0 vb lit320 hasUnit unitVal hc
            .zero p1 0 lit sign idx valOut
            ((h65 ▸ hEq).trans ((ite_eq_left hneg).trans (ite_eq_right hu))) kOk
      else
        execIndI32AbsScanFinishCPS d hi mem hhi p0 vb lit320 hasUnit unitVal hc
          .nonNeg p1 lit32F lit sign idx valOut
          ((h65 ▸ hEq).trans (ite_eq_right hneg)) kOk
  else
    match hm : indI32AbsScanCoreCold vb hasUnit unitVal mem hc.hsz p0 lit320 with
    | none => kFail hi mem (execIndI32AbsScanHi_core_none hc hm)
    | some (ex, pF, l32, l, s, ix, vo) =>
      execIndI32AbsScanFinishCPS d hi mem hhi p0 vb lit320 hasUnit unitVal hc
        ex pF l32 l s ix vo hm kOk

private theorem execIndI32AbsScanRunCPS_eq {α : Type} {d : IndI32AbsScanDesc}
    {hi mem : ByteArray} {hhi : hi.size < USize.size}
    {p0 vb lit320 : UInt64} {hasUnit : Bool} {unitVal : UInt64}
    {hc : IndAbsScanCtx d hi mem hhi p0 vb lit320 hasUnit unitVal}
    {kOk : IndKOk (execIndI32AbsScanHi d hi mem hhi) α}
    {kFail : IndKFail (execIndI32AbsScanHi d hi mem hhi) α} :
    execIndI32AbsScanRunCPS d hi mem hhi p0 vb lit320 hasUnit unitVal hc kOk kFail =
      indLinOutDispatch (execIndI32AbsScanHi d hi mem hhi) kOk kFail := by
  unfold execIndI32AbsScanRunCPS
  refine dite_eq_const (fun _ => dite_eq_const (fun _ => indLinOutDispatch_fallback kOk kFail _)
    (fun _ => dite_eq_const
      (fun _ => dite_eq_const (fun _ => execIndI32AbsScanFinishCPS_eq)
        (fun _ => execIndI32AbsScanFinishCPS_eq))
      (fun _ => execIndI32AbsScanFinishCPS_eq))) (fun _ => ?_)
  split
  · exact indLinOutDispatch_fallback kOk kFail _
  · exact execIndI32AbsScanFinishCPS_eq

@[inline] def execIndI32AbsScanHiCPS {α : Type} (d : @& IndI32AbsScanDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndI32AbsScanHi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndI32AbsScanHi d hi mem hhi = .fallback hi' mem' → α) :
    α :=
  if hsz : mem.size < USize.size then
    withIndSlotU hi hhi d.sP
      (fun h => kFail hi mem (execIndI32AbsScanHi_fail d hi mem hhi (fun hp => h hp.2.1)))
      fun p0 hsP hp0 =>
    withIndSlotU hi hhi d.sVb
      (fun h => kFail hi mem (execIndI32AbsScanHi_fail d hi mem hhi (fun hp => h hp.2.2.1)))
      fun vb hsVb hvb =>
    withIndSlotU hi hhi d.sLit32
      (fun h => kFail hi mem (execIndI32AbsScanHi_fail d hi mem hhi (fun hp => h hp.2.2.2.1)))
      fun lit320 hsL32 hlit320 =>
    if hsLitU : indSlotByteOkU hi.usize d.sLit.toUSize then
      if hsSignU : indSlotByteOkU hi.usize d.sSign.toUSize then
        if hsIdxU : indSlotByteOkU hi.usize d.sIdx.toUSize then
          if hsValOutU : indSlotByteOkU hi.usize d.sValOut.toUSize then
            have hsLit := (indSlotByteOkU_iff hhi).mp hsLitU
            have hsSign := (indSlotByteOkU_iff hhi).mp hsSignU
            have hsIdx := (indSlotByteOkU_iff hhi).mp hsIdxU
            have hsValOut := (indSlotByteOkU_iff hhi).mp hsValOutU
            match hsu : d.sUnit? with
            | none =>
              execIndI32AbsScanRunCPS d hi mem hhi p0 vb lit320 false 0
                ⟨hsz, hsP, hsVb, hsL32, hsLit, hsSign, hsIdx, hsValOut,
                  hp0, hvb, hlit320, Or.inl ⟨hsu, rfl⟩⟩ kOk kFail
            | some sU =>
              withIndSlotU hi hhi sU
                (fun h => kFail hi mem (execIndI32AbsScanHi_unit_fail d hi mem hhi hsz hsP hsVb
                  hsL32 hsLit hsSign hsIdx hsValOut hsu h))
                fun u hU hv =>
              execIndI32AbsScanRunCPS d hi mem hhi p0 vb lit320 true u
                ⟨hsz, hsP, hsVb, hsL32, hsLit, hsSign, hsIdx, hsValOut,
                  hp0, hvb, hlit320, Or.inr ⟨sU, hU, hsu, rfl, hv⟩⟩ kOk kFail
          else kFail hi mem (execIndI32AbsScanHi_fail d hi mem hhi
            (fun hp => hsValOutU ((indSlotByteOkU_iff hhi).mpr hp.2.2.2.2.2.2.2)))
        else kFail hi mem (execIndI32AbsScanHi_fail d hi mem hhi
          (fun hp => hsIdxU ((indSlotByteOkU_iff hhi).mpr hp.2.2.2.2.2.2.1)))
      else kFail hi mem (execIndI32AbsScanHi_fail d hi mem hhi
        (fun hp => hsSignU ((indSlotByteOkU_iff hhi).mpr hp.2.2.2.2.2.1)))
    else kFail hi mem (execIndI32AbsScanHi_fail d hi mem hhi
      (fun hp => hsLitU ((indSlotByteOkU_iff hhi).mpr hp.2.2.2.2.1)))
  else kFail hi mem (execIndI32AbsScanHi_fail d hi mem hhi (fun hp => hsz hp.1))

private theorem execIndI32AbsScanHiCPS_eq {α : Type} (d : IndI32AbsScanDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : IndKOk (execIndI32AbsScanHi d hi mem hhi) α)
    (kFail : IndKFail (execIndI32AbsScanHi d hi mem hhi) α) :
    execIndI32AbsScanHiCPS d hi mem hhi kOk kFail =
      indLinOutDispatch (execIndI32AbsScanHi d hi mem hhi) kOk kFail := by
  have hFl := fun {hi' mem'} h =>
    indLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  unfold execIndI32AbsScanHiCPS
  refine dite_eq_const (fun _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    dite_eq_const (fun _ => dite_eq_const (fun _ => dite_eq_const (fun _ => dite_eq_const
      (fun _ => ?_) (fun _ => hFl _)) (fun _ => hFl _)) (fun _ => hFl _)) (fun _ => hFl _))
    (fun _ => hFl _)
  split
  · exact execIndI32AbsScanRunCPS_eq
  · exact withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => execIndI32AbsScanRunCPS_eq

/-! ### Mode B2 (`execIndI32AbsClearHiCPS`) -/

private structure IndAbsClearCtx (d : IndI32AbsClearDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (p0 pEnd vb : UInt64) : Prop where
  hsz : mem.size < USize.size
  hsP : d.sP.toNat * 8 + 7 < hi.size
  hsEnd : d.sEnd.toNat * 8 + 7 < hi.size
  hsVb : d.sVb.toNat * 8 + 7 < hi.size
  hp0 : p0 = Frame.get hi d.sP hsP hhi
  hpEnd : pEnd = Frame.get hi d.sEnd hsEnd hhi
  hvb : vb = Frame.get hi d.sVb hsVb hhi

private theorem indAbsClear_parts {p0 pEnd : UInt64} {mem : ByteArray}
    (hsz : mem.size < USize.size)
    (hord : (p0 < pEnd && pEnd ≤ mem.size.toUInt64 && ((pEnd - p0) &&& 3) == 0) = true) :
    p0 < pEnd ∧ pEnd.toNat ≤ mem.size ∧ (pEnd.toNat - p0.toNat) % 4 = 0 := by
  have hszNat : mem.size.toUInt64.toNat = mem.size := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hsz USize.size_le)
  have h1 := Bool.and_eq_true_iff.mp hord
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have hlt : p0 < pEnd := of_decide_eq_true h2.1
  have hend : pEnd.toNat ≤ mem.size := hszNat ▸ of_decide_eq_true h2.2
  have hsub : (pEnd - p0).toNat = pEnd.toNat - p0.toNat :=
    UInt64.toNat_sub_of_le pEnd p0 (UInt64.le_of_lt hlt)
  have hm4 : (pEnd.toNat - p0.toNat) % 4 = 0 := by
    have heq := congrArg UInt64.toNat (beq_iff_eq.mp h1.2)
    rw [UInt64.toNat_and, hsub] at heq
    change ((pEnd.toNat - p0.toNat) &&& (2 ^ 2 - 1)) = 0 at heq
    rwa [Nat.and_two_pow_sub_one_eq_mod] at heq
  exact ⟨hlt, hend, hm4⟩

private theorem execIndI32AbsClearHi_fail (d : IndI32AbsClearDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (h : ¬ (mem.size < USize.size ∧ d.sP.toNat * 8 + 7 < hi.size ∧
      d.sEnd.toNat * 8 + 7 < hi.size ∧ d.sVb.toNat * 8 + 7 < hi.size)) :
    execIndI32AbsClearHi d hi mem hhi = .fallback hi mem :=
  dite_step fun h1 => dite_step fun h2 => dite_step fun h3 => dite_step fun h4 =>
  absurd ⟨h1, h2, h3, h4⟩ h

private theorem execIndI32AbsClearHi_open {d : IndI32AbsClearDesc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {p0 pEnd vb : UInt64}
    (hc : IndAbsClearCtx d hi mem hhi p0 pEnd vb) :
    execIndI32AbsClearHi d hi mem hhi =
      if hord : p0 < pEnd && pEnd ≤ mem.size.toUInt64 && ((pEnd - p0) &&& 3) == 0 then
        have hparts := indAbsClear_parts hc.hsz hord
        if hchk : indAbsClearCheck p0 pEnd vb mem hc.hsz hparts.2.1 p0 hparts.2.2 then
          .ok d.exitOff (Frame.set hi d.sP pEnd hc.hsP hhi)
            (indAbsClearExec pEnd vb p0 mem hc.hsz hparts.2.1 hparts.2.2
              (indAbsClearSafe_init p0 pEnd vb mem hc.hsz hparts.2.1 hparts.2.2 hchk))
        else .fallback hi mem
      else .fallback hi mem := by
  rcases hc with ⟨hsz, hsP, hsEnd, hsVb, hp0, hpEnd, hvb⟩
  subst hp0; subst hpEnd; subst hvb; unfold execIndI32AbsClearHi
  rw [dite_eq_left hsz, dite_eq_left hsP, dite_eq_left hsEnd, dite_eq_left hsVb]

private theorem execIndI32AbsClearHi_ord_fail {d : IndI32AbsClearDesc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {p0 pEnd vb : UInt64}
    (hc : IndAbsClearCtx d hi mem hhi p0 pEnd vb)
    (hno : ¬ (p0 < pEnd && pEnd ≤ mem.size.toUInt64 && ((pEnd - p0) &&& 3) == 0) = true) :
    execIndI32AbsClearHi d hi mem hhi = .fallback hi mem :=
  (execIndI32AbsClearHi_open hc).trans (dite_eq_right hno)

private theorem execIndI32AbsClearHi_chk_fail {d : IndI32AbsClearDesc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {p0 pEnd vb : UInt64}
    (hc : IndAbsClearCtx d hi mem hhi p0 pEnd vb)
    (hord : (p0 < pEnd && pEnd ≤ mem.size.toUInt64 && ((pEnd - p0) &&& 3) == 0) = true)
    (hparts : p0 < pEnd ∧ pEnd.toNat ≤ mem.size ∧ (pEnd.toNat - p0.toNat) % 4 = 0)
    (hchk : ¬ indAbsClearCheck p0 pEnd vb mem hc.hsz hparts.2.1 p0 hparts.2.2 = true) :
    execIndI32AbsClearHi d hi mem hhi = .fallback hi mem :=
  (execIndI32AbsClearHi_open hc).trans ((dite_eq_left hord).trans (dite_eq_right hchk))

private theorem execIndI32AbsClearHi_chk_ok {d : IndI32AbsClearDesc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {p0 pEnd vb : UInt64}
    (hc : IndAbsClearCtx d hi mem hhi p0 pEnd vb)
    (hord : (p0 < pEnd && pEnd ≤ mem.size.toUInt64 && ((pEnd - p0) &&& 3) == 0) = true)
    (hparts : p0 < pEnd ∧ pEnd.toNat ≤ mem.size ∧ (pEnd.toNat - p0.toNat) % 4 = 0)
    (hchk : indAbsClearCheck p0 pEnd vb mem hc.hsz hparts.2.1 p0 hparts.2.2 = true) :
    execIndI32AbsClearHi d hi mem hhi =
      .ok d.exitOff (Frame.set hi d.sP pEnd hc.hsP hhi)
        (indAbsClearExec pEnd vb p0 mem hc.hsz hparts.2.1 hparts.2.2
          (indAbsClearSafe_init p0 pEnd vb mem hc.hsz hparts.2.1 hparts.2.2 hchk)) :=
  (execIndI32AbsClearHi_open hc).trans ((dite_eq_left hord).trans (dite_eq_left hchk))

@[always_inline] private def execIndI32AbsClearBodyCPS {α : Type} (d : @& IndI32AbsClearDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size) (p0 pEnd vb : UInt64)
    (hc : IndAbsClearCtx d hi mem hhi p0 pEnd vb)
    (kOk : IndKOk (execIndI32AbsClearHi d hi mem hhi) α)
    (kFail : IndKFail (execIndI32AbsClearHi d hi mem hhi) α) : α :=
  let szU64 := mem.usize.toUInt64
  have hszEq : szU64 = mem.size.toUInt64 := ind_usize_toUInt64 hc.hsz
  if hord : p0 < pEnd && pEnd ≤ szU64 && ((pEnd - p0) &&& 3) == 0 then
    have hord' : (p0 < pEnd && pEnd ≤ mem.size.toUInt64 && ((pEnd - p0) &&& 3) == 0) = true :=
      hszEq ▸ hord
    have hparts := indAbsClear_parts hc.hsz hord'
    if hchk : indAbsClearCheck p0 pEnd vb mem hc.hsz hparts.2.1 p0 hparts.2.2 then
      let mem' := indAbsClearExec pEnd vb p0 mem hc.hsz hparts.2.1 hparts.2.2
        (indAbsClearSafe_init p0 pEnd vb mem hc.hsz hparts.2.1 hparts.2.2 hchk)
      let hi' := Frame.set hi d.sP pEnd hc.hsP hhi
      kOk (USize.ofNat d.exitOff) hi' mem'
        ⟨d.exitOff, rfl, execIndI32AbsClearHi_chk_ok hc hord' hparts hchk⟩
    else kFail hi mem (execIndI32AbsClearHi_chk_fail hc hord' hparts hchk)
  else kFail hi mem (execIndI32AbsClearHi_ord_fail hc (hszEq ▸ hord))

private theorem execIndI32AbsClearBodyCPS_eq {α : Type} {d : IndI32AbsClearDesc}
    {hi mem : ByteArray} {hhi : hi.size < USize.size} {p0 pEnd vb : UInt64}
    {hc : IndAbsClearCtx d hi mem hhi p0 pEnd vb}
    {kOk : IndKOk (execIndI32AbsClearHi d hi mem hhi) α}
    {kFail : IndKFail (execIndI32AbsClearHi d hi mem hhi) α} :
    execIndI32AbsClearBodyCPS d hi mem hhi p0 pEnd vb hc kOk kFail =
      indLinOutDispatch (execIndI32AbsClearHi d hi mem hhi) kOk kFail := by
  unfold execIndI32AbsClearBodyCPS
  exact dite_eq_const (fun _ => dite_eq_const (fun _ => indLinOutDispatch_okEx kOk kFail _)
    (fun _ => indLinOutDispatch_fallback kOk kFail _))
    (fun _ => indLinOutDispatch_fallback kOk kFail _)

@[inline] def execIndI32AbsClearHiCPS {α : Type} (d : @& IndI32AbsClearDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndI32AbsClearHi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndI32AbsClearHi d hi mem hhi = .fallback hi' mem' → α) :
    α :=
  if hsz : mem.size < USize.size then
    withIndSlotU hi hhi d.sP
      (fun h => kFail hi mem (execIndI32AbsClearHi_fail d hi mem hhi (fun hp => h hp.2.1)))
      fun p0 hsP hp0 =>
    withIndSlotU hi hhi d.sEnd
      (fun h => kFail hi mem (execIndI32AbsClearHi_fail d hi mem hhi (fun hp => h hp.2.2.1)))
      fun pEnd hsEnd hpEnd =>
    withIndSlotU hi hhi d.sVb
      (fun h => kFail hi mem (execIndI32AbsClearHi_fail d hi mem hhi (fun hp => h hp.2.2.2)))
      fun vb hsVb hvb =>
    execIndI32AbsClearBodyCPS d hi mem hhi p0 pEnd vb ⟨hsz, hsP, hsEnd, hsVb, hp0, hpEnd, hvb⟩
      kOk kFail
  else kFail hi mem (execIndI32AbsClearHi_fail d hi mem hhi (fun hp => hsz hp.1))

private theorem execIndI32AbsClearHiCPS_eq {α : Type} (d : IndI32AbsClearDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : IndKOk (execIndI32AbsClearHi d hi mem hhi) α)
    (kFail : IndKFail (execIndI32AbsClearHi d hi mem hhi) α) :
    execIndI32AbsClearHiCPS d hi mem hhi kOk kFail =
      indLinOutDispatch (execIndI32AbsClearHi d hi mem hhi) kOk kFail := by
  have hFl := fun {hi' mem'} h =>
    indLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  unfold execIndI32AbsClearHiCPS
  exact dite_eq_const (fun _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => execIndI32AbsClearBodyCPS_eq) (fun _ => hFl _)

/-! ### Mode C (`execIndU32U32CountHiCPS`) -/

private structure IndCountCtx (d : IndU32U32CountDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (i0 lim b1 o1 bnd b2 o2 acc0 : UInt64) : Prop where
  hsz : mem.size < USize.size
  hsIdx : d.sIdx.toNat * 8 + 7 < hi.size
  hsLim : d.sLim.toNat * 8 + 7 < hi.size
  hsB1 : d.sBase1.toNat * 8 + 7 < hi.size
  hsO1 : d.sOff1.toNat * 8 + 7 < hi.size
  hsBnd : d.sBound.toNat * 8 + 7 < hi.size
  hsB2 : d.sBase2.toNat * 8 + 7 < hi.size
  hsO2 : d.sOff2.toNat * 8 + 7 < hi.size
  hsAcc : d.sAcc.toNat * 8 + 7 < hi.size
  hi0 : i0 = Frame.get hi d.sIdx hsIdx hhi
  hlim : lim = Frame.get hi d.sLim hsLim hhi
  hb1 : b1 = Frame.get hi d.sBase1 hsB1 hhi
  ho1 : o1 = Frame.get hi d.sOff1 hsO1 hhi
  hbnd : bnd = Frame.get hi d.sBound hsBnd hhi
  hb2 : b2 = Frame.get hi d.sBase2 hsB2 hhi
  ho2 : o2 = Frame.get hi d.sOff2 hsO2 hhi
  hacc : acc0 = Frame.get hi d.sAcc hsAcc hhi

private theorem execIndU32U32CountHi_fail (d : IndU32U32CountDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (h : ¬ (mem.size < USize.size ∧ d.sIdx.toNat * 8 + 7 < hi.size ∧
      d.sLim.toNat * 8 + 7 < hi.size ∧ d.sBase1.toNat * 8 + 7 < hi.size ∧
      d.sOff1.toNat * 8 + 7 < hi.size ∧ d.sBound.toNat * 8 + 7 < hi.size ∧
      d.sBase2.toNat * 8 + 7 < hi.size ∧ d.sOff2.toNat * 8 + 7 < hi.size ∧
      d.sAcc.toNat * 8 + 7 < hi.size)) :
    execIndU32U32CountHi d hi mem hhi = .fallback hi mem :=
  dite_step fun h1 => dite_step fun h2 => dite_step fun h3 => dite_step fun h4 =>
  dite_step fun h5 => dite_step fun h6 => dite_step fun h7 => dite_step fun h8 =>
  dite_step fun h9 => absurd ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ h

private theorem execIndU32U32CountHi_open {d : IndU32U32CountDesc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {i0 lim b1 o1 bnd b2 o2 acc0 : UInt64}
    (hc : IndCountCtx d hi mem hhi i0 lim b1 o1 bnd b2 o2 acc0) :
    execIndU32U32CountHi d hi mem hhi =
      match indU32U32CountCore b1 o1 bnd b2 o2 d.imm d.maskAcc lim mem hc.hsz i0 acc0 with
      | none => .fallback hi mem
      | some (hit, iF, accF) =>
        let r1 := indSetSz hi.size hhi hi rfl d.sIdx iF hc.hsIdx
        let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sAcc accF hc.hsAcc
        .ok (if hit then d.exitHitOff else d.exitSkipOff) r2.1 mem := by
  rcases hc with ⟨hsz, hsIdx, hsLim, hsB1, hsO1, hsBnd, hsB2, hsO2, hsAcc,
    hi0, hlim, hb1, ho1, hbnd, hb2, ho2, hacc⟩
  subst hi0; subst hlim; subst hb1; subst ho1; subst hbnd; subst hb2; subst ho2; subst hacc
  unfold execIndU32U32CountHi
  rw [dite_eq_left hsz, dite_eq_left hsIdx, dite_eq_left hsLim, dite_eq_left hsB1,
    dite_eq_left hsO1, dite_eq_left hsBnd, dite_eq_left hsB2, dite_eq_left hsO2,
    dite_eq_left hsAcc]; rfl

private theorem execIndU32U32CountHi_core_none {d : IndU32U32CountDesc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {i0 lim b1 o1 bnd b2 o2 acc0 : UInt64}
    (hc : IndCountCtx d hi mem hhi i0 lim b1 o1 bnd b2 o2 acc0)
    (hN : indU32U32CountCore b1 o1 bnd b2 o2 d.imm d.maskAcc lim mem hc.hsz i0 acc0 = none) :
    execIndU32U32CountHi d hi mem hhi = .fallback hi mem :=
  (execIndU32U32CountHi_open hc).trans (by rw [hN])

private theorem execIndU32U32CountHi_core_some {d : IndU32U32CountDesc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {i0 lim b1 o1 bnd b2 o2 acc0 : UInt64}
    (hc : IndCountCtx d hi mem hhi i0 lim b1 o1 bnd b2 o2 acc0) {hit : Bool} {iF accF : UInt64}
    (hm : indU32U32CountCore b1 o1 bnd b2 o2 d.imm d.maskAcc lim mem hc.hsz i0 acc0 =
      some (hit, iF, accF)) :
    let r1 := indSetSz hi.size hhi hi rfl d.sIdx iF hc.hsIdx
    let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sAcc accF hc.hsAcc
    execIndU32U32CountHi d hi mem hhi =
      .ok (if hit then d.exitHitOff else d.exitSkipOff) r2.1 mem :=
  (execIndU32U32CountHi_open hc).trans (by rw [hm])

private theorem execIndU32U32CountHi_fast_fail {d : IndU32U32CountDesc} {hi hi' mem : ByteArray}
    {hhi : hi.size < USize.size} {i0 lim b1 o1 bnd b2 o2 acc0 : UInt64}
    (hc : IndCountCtx d hi mem hhi i0 lim b1 o1 bnd b2 o2 acc0)
    (hPair : hi' = hi ∧
      indU32U32CountCore b1 o1 bnd b2 o2 d.imm d.maskAcc lim mem hc.hsz i0 acc0 = none) :
    execIndU32U32CountHi d hi mem hhi = .fallback hi' mem := by
  rw [hPair.1]; exact execIndU32U32CountHi_core_none hc hPair.2

private theorem execIndU32U32CountHi_fast_ok {d : IndU32U32CountDesc} {hi hi' mem : ByteArray}
    {hhi : hi.size < USize.size} {i0 lim b1 o1 bnd b2 o2 acc0 c : UInt64}
    (hc : IndCountCtx d hi mem hhi i0 lim b1 o1 bnd b2 o2 acc0)
    (hm : match indU32U32CountCore b1 o1 bnd b2 o2 d.imm d.maskAcc lim mem hc.hsz i0 acc0 with
      | none => False
      | some (hitC, iC, accC) =>
        hitC = decide (c < bnd) ∧
        hi' = (indSetSz hi.size hhi (indSetSz hi.size hhi hi rfl d.sIdx iC hc.hsIdx).1
          (indSetSz hi.size hhi hi rfl d.sIdx iC hc.hsIdx).2 d.sAcc accC hc.hsAcc).1) :
    execIndU32U32CountHi d hi mem hhi =
      .ok (if c < bnd then d.exitHitOff else d.exitSkipOff) hi' mem := by
  rw [execIndU32U32CountHi_open hc]
  cases hcore : indU32U32CountCore b1 o1 bnd b2 o2 d.imm d.maskAcc lim mem hc.hsz i0 acc0 with
  | none => rw [hcore] at hm; exact False.elim hm
  | some val =>
    rcases val with ⟨hitC, iC, accC⟩
    rw [hcore] at hm; rcases hm with ⟨hHitEq, hHiEq⟩
    have hEx : (if hitC then d.exitHitOff else d.exitSkipOff) =
        (if c < bnd then d.exitHitOff else d.exitSkipOff) := by
      rw [hHitEq]; by_cases hc' : c < bnd
      · rw [decide_eq_true hc', ite_eq_left hc']; rfl
      · rw [decide_eq_false hc', ite_eq_right hc']; rfl
    exact ind_ok_eq hEx hHiEq.symm

@[always_inline] private def execIndU32U32CountBodyCPS {α : Type} (d : @& IndU32U32CountDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size) (i0 lim b1 o1 bnd b2 o2 acc0 : UInt64)
    (hc : IndCountCtx d hi mem hhi i0 lim b1 o1 bnd b2 o2 acc0)
    (kOk : IndKOk (execIndU32U32CountHi d hi mem hhi) α)
    (kFail : IndKFail (execIndU32U32CountHi d hi mem hhi) α) : α :=
  if hdisj : d.sIdx != d.sAcc then
    have hneS : d.sIdx ≠ d.sAcc := bne_iff_ne.mp hdisj
    let szU64 := mem.usize.toUInt64
    have hszEq := ind_usize_toUInt64 hc.hsz
    let hi' := indU32U32CountHiFast d.sIdx d.sAcc b1 o1 bnd b2 o2 d.imm d.maskAcc lim szU64
      mem hc.hsz hszEq hi.size hhi hc.hsIdx hc.hsAcc hi rfl i0 acc0
    have hsz' := indU32U32CountHiFast_size d.sIdx d.sAcc b1 o1 bnd b2 o2 d.imm d.maskAcc lim szU64
      mem hc.hsz hszEq hi.size hhi hc.hsIdx hc.hsAcc hi rfl i0 acc0
    have hsp := indU32U32CountHiFast_spec d.sIdx d.sAcc hneS b1 o1 bnd b2 o2 d.imm d.maskAcc lim
      szU64 mem hc.hsz hszEq hi.size hhi hc.hsIdx hc.hsAcc hi rfl i0 i0 acc0 hc.hi0.symm
      (UInt64.le_refl i0)
    let iF := Frame.get hi' d.sIdx (by unfold Frame.SlotOk; rw [hsz']; exact hc.hsIdx)
      (by rw [hsz']; exact hhi)
    if hsame : iF == i0 then
      kFail hi' mem (execIndU32U32CountHi_fast_fail hc (hsp.1 (beq_iff_eq.mp hsame)))
    else
      have hneF : iF ≠ i0 := fun h => hsame (beq_iff_eq.mpr h)
      have h1 := hsp.2.1 hneF
      let c := ld4 mem (indU32Addr b1 (o1 + (iF - 1))).toUSize
        (indAddr4Ok_lt hc.hsz (hszEq ▸ h1)) hc.hsz
      let ex := if c < bnd then d.exitHitOff else d.exitSkipOff
      kOk (USize.ofNat ex) hi' mem ⟨ex, rfl, execIndU32U32CountHi_fast_ok hc (hsp.2.2 hneF h1)⟩
  else
    match hm : indU32U32CountCore b1 o1 bnd b2 o2 d.imm d.maskAcc lim mem hc.hsz i0 acc0 with
    | none => kFail hi mem (execIndU32U32CountHi_core_none hc hm)
    | some (hit, iF, accF) =>
      let r1 := indSetSz hi.size hhi hi rfl d.sIdx iF hc.hsIdx
      let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sAcc accF hc.hsAcc
      let ex := if hit then d.exitHitOff else d.exitSkipOff
      kOk (USize.ofNat ex) r2.1 mem ⟨ex, rfl, execIndU32U32CountHi_core_some hc hm⟩

private theorem execIndU32U32CountBodyCPS_eq {α : Type} {d : IndU32U32CountDesc}
    {hi mem : ByteArray} {hhi : hi.size < USize.size} {i0 lim b1 o1 bnd b2 o2 acc0 : UInt64}
    {hc : IndCountCtx d hi mem hhi i0 lim b1 o1 bnd b2 o2 acc0}
    {kOk : IndKOk (execIndU32U32CountHi d hi mem hhi) α}
    {kFail : IndKFail (execIndU32U32CountHi d hi mem hhi) α} :
    execIndU32U32CountBodyCPS d hi mem hhi i0 lim b1 o1 bnd b2 o2 acc0 hc kOk kFail =
      indLinOutDispatch (execIndU32U32CountHi d hi mem hhi) kOk kFail := by
  unfold execIndU32U32CountBodyCPS
  refine dite_eq_const (fun _ => dite_eq_const (fun _ => indLinOutDispatch_fallback kOk kFail _)
    (fun _ => indLinOutDispatch_okEx kOk kFail _)) (fun _ => ?_)
  split
  · exact indLinOutDispatch_fallback kOk kFail _
  · exact indLinOutDispatch_okEx kOk kFail _

@[inline] def execIndU32U32CountHiCPS {α : Type} (d : @& IndU32U32CountDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndU32U32CountHi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndU32U32CountHi d hi mem hhi = .fallback hi' mem' → α) :
    α :=
  if hsz : mem.size < USize.size then
    withIndSlotU hi hhi d.sIdx
      (fun h => kFail hi mem (execIndU32U32CountHi_fail d hi mem hhi (fun hp => h hp.2.1)))
      fun i0 hsIdx hi0 =>
    withIndSlotU hi hhi d.sLim
      (fun h => kFail hi mem (execIndU32U32CountHi_fail d hi mem hhi (fun hp => h hp.2.2.1)))
      fun lim hsLim hlim =>
    withIndSlotU hi hhi d.sBase1
      (fun h => kFail hi mem (execIndU32U32CountHi_fail d hi mem hhi (fun hp => h hp.2.2.2.1)))
      fun b1 hsB1 hb1 =>
    withIndSlotU hi hhi d.sOff1
      (fun h => kFail hi mem (execIndU32U32CountHi_fail d hi mem hhi (fun hp => h hp.2.2.2.2.1)))
      fun o1 hsO1 ho1 =>
    withIndSlotU hi hhi d.sBound
      (fun h => kFail hi mem (execIndU32U32CountHi_fail d hi mem hhi (fun hp => h hp.2.2.2.2.2.1)))
      fun bnd hsBnd hbnd =>
    withIndSlotU hi hhi d.sBase2
      (fun h => kFail hi mem
        (execIndU32U32CountHi_fail d hi mem hhi (fun hp => h hp.2.2.2.2.2.2.1)))
      fun b2 hsB2 hb2 =>
    withIndSlotU hi hhi d.sOff2
      (fun h => kFail hi mem
        (execIndU32U32CountHi_fail d hi mem hhi (fun hp => h hp.2.2.2.2.2.2.2.1)))
      fun o2 hsO2 ho2 =>
    withIndSlotU hi hhi d.sAcc
      (fun h => kFail hi mem
        (execIndU32U32CountHi_fail d hi mem hhi (fun hp => h hp.2.2.2.2.2.2.2.2)))
      fun acc0 hsAcc hacc =>
    execIndU32U32CountBodyCPS d hi mem hhi i0 lim b1 o1 bnd b2 o2 acc0
      ⟨hsz, hsIdx, hsLim, hsB1, hsO1, hsBnd, hsB2, hsO2, hsAcc,
        hi0, hlim, hb1, ho1, hbnd, hb2, ho2, hacc⟩ kOk kFail
  else kFail hi mem (execIndU32U32CountHi_fail d hi mem hhi (fun hp => hsz hp.1))

private theorem execIndU32U32CountHiCPS_eq {α : Type} (d : IndU32U32CountDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : IndKOk (execIndU32U32CountHi d hi mem hhi) α)
    (kFail : IndKFail (execIndU32U32CountHi d hi mem hhi) α) :
    execIndU32U32CountHiCPS d hi mem hhi kOk kFail =
      indLinOutDispatch (execIndU32U32CountHi d hi mem hhi) kOk kFail := by
  have hFl := fun {hi' mem'} h =>
    indLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  unfold execIndU32U32CountHiCPS
  exact dite_eq_const (fun _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    execIndU32U32CountBodyCPS_eq) (fun _ => hFl _)

/-! ### Mode D (`execIndLink32U8HiCPS`) -/

@[noinline] private def execIndLink32U8HiOut (d : @& IndLink32U8Desc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  execIndLink32U8Hi d hi mem hhi

@[inline] private def execIndLink32U8ColdCPS {α : Type} (d : @& IndLink32U8Desc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : IndKOk (execIndLink32U8Hi d hi mem hhi) α)
    (kFail : IndKFail (execIndLink32U8Hi d hi mem hhi) α) : α :=
  match hm : execIndLink32U8HiOut d hi mem hhi with
  | .ok ex hi' mem' => kOk (USize.ofNat ex) hi' mem' ⟨ex, rfl, hm⟩
  | .fallback hi' mem' => kFail hi' mem' hm

private theorem execIndLink32U8ColdCPS_eq {α : Type} {d : IndLink32U8Desc}
    {hi mem : ByteArray} {hhi : hi.size < USize.size}
    {kOk : IndKOk (execIndLink32U8Hi d hi mem hhi) α}
    {kFail : IndKFail (execIndLink32U8Hi d hi mem hhi) α} :
    execIndLink32U8ColdCPS d hi mem hhi kOk kFail =
      indLinOutDispatch (execIndLink32U8Hi d hi mem hhi) kOk kFail := by
  unfold execIndLink32U8ColdCPS execIndLink32U8HiOut
  split
  · exact indLinOutDispatch_okEx kOk kFail _
  · exact indLinOutDispatch_fallback kOk kFail _

private structure IndLinkCtx (d : IndLink32U8Desc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) (w0 prev0 vis0 link tbl : UInt64) : Prop where
  hsz : mem.size < USize.size
  hs : IndLink32U8D2SlotsOk d hi.size
  hsLink : d.sLink.toNat * 8 + 7 < hi.size
  hsTbl : d.sTbl.toNat * 8 + 7 < hi.size
  hw0 : w0 = Frame.get hi d.sW hs.hsW hhi
  hprev0 : prev0 = Frame.get hi d.sPrev hs.hsPrev hhi
  hvis0 : vis0 = Frame.get hi d.sVis hs.hsVis hhi
  hlink : link = Frame.get hi d.sLink hsLink hhi
  htbl : tbl = Frame.get hi d.sTbl hsTbl hhi

private theorem execIndLink32U8Hi_fail (d : IndLink32U8Desc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (h : ¬ (mem.size < USize.size ∧ d.sW.toNat * 8 + 7 < hi.size ∧
      d.sPrev.toNat * 8 + 7 < hi.size ∧ d.sVis.toNat * 8 + 7 < hi.size ∧
      d.sLink.toNat * 8 + 7 < hi.size ∧ d.sTbl.toNat * 8 + 7 < hi.size ∧
      d.sNxt.toNat * 8 + 7 < hi.size ∧ d.sWb.toNat * 8 + 7 < hi.size ∧
      d.sP0.toNat * 8 + 7 < hi.size ∧ d.sP1.toNat * 8 + 7 < hi.size)) :
    execIndLink32U8Hi d hi mem hhi = .fallback hi mem :=
  dite_step fun h1 => dite_step fun h2 => dite_step fun h3 => dite_step fun h4 =>
  dite_step fun h5 => dite_step fun h6 => dite_step fun h7 => dite_step fun h8 =>
  dite_step fun h9 => dite_step fun h10 =>
  absurd ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ h

private theorem execIndLink32U8Hi_skip_fail {d : IndLink32U8Desc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {w0 prev0 vis0 link tbl : UInt64}
    (hc : IndLinkCtx d hi mem hhi w0 prev0 vis0 link tbl)
    {sSk : Slot} (hsk : d.sSkip? = some sSk) (hnsk : ¬ sSk.toNat * 8 + 7 < hi.size) :
    execIndLink32U8Hi d hi mem hhi = .fallback hi mem := by
  unfold execIndLink32U8Hi
  rw [dite_eq_left hc.hsz, dite_eq_left hc.hs.hsW, dite_eq_left hc.hs.hsPrev,
    dite_eq_left hc.hs.hsVis, dite_eq_left hc.hsLink, dite_eq_left hc.hsTbl,
    dite_eq_left hc.hs.hsNxt, dite_eq_left hc.hs.hsWb, dite_eq_left hc.hs.hsP0,
    dite_eq_left hc.hs.hsP1]
  dsimp only; rw [hsk]; dsimp only; rw [dite_eq_right hnsk]

private theorem execIndLink32U8Hi_open {d : IndLink32U8Desc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {w0 prev0 vis0 link tbl : UInt64} {skip? : Option UInt64}
    (hc : IndLinkCtx d hi mem hhi w0 prev0 vis0 link tbl)
    (hskip : (d.sSkip? = none ∧ skip? = none) ∨
      (∃ (sSk : Slot) (hSk : sSk.toNat * 8 + 7 < hi.size),
        d.sSkip? = some sSk ∧ skip? = some (Frame.get hi sSk hSk hhi))) :
    execIndLink32U8Hi d hi mem hhi =
      let sz := hi.size
      match indLink32U8Core d.isTopTested link tbl d.mask d.imm d.sent skip?
          mem hc.hsz 65536 w0 prev0 vis0 with
      | none => .fallback hi mem
      | some r =>
        if r.isEnd && d.isTopTested then
          .ok d.endOff (indLink32U8D2Write3 d sz hhi hc.hs hi rfl r.w r.prev r.vis).1 mem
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
          let r7 := indLink32U8D2Write7 d sz hhi hc.hs hi rfl r.w r.prev r.vis
            r.nxt r.wb r.p0 r.p1
          let r8 := match hBv : d.sBv? with
            | none => r7 | some s => indSetSz sz hhi r7.1 r7.2 s r.bv (hsBv s hBv)
          let r9 := match hPv : d.sPv? with
            | none => r8 | some s => indSetSz sz hhi r8.1 r8.2 s r.pv (hsPv s hPv)
          let r10 := match hBvv : d.sBvv? with
            | none => r9 | some s => indSetSz sz hhi r9.1 r9.2 s r.bvv (hsBvv s hBvv)
          .ok (if r.isEnd then d.endOff else d.breakOff) r10.1 mem
        else .fallback hi mem := by
  rcases hc with ⟨hsz, ⟨hsW, hsPrev, hsVis, hsNxt, hsWb, hsP0, hsP1⟩,
    hsLink, hsTbl, hw0, hprev0, hvis0, hlink, htbl⟩
  subst hw0; subst hprev0; subst hvis0; subst hlink; subst htbl
  unfold execIndLink32U8Hi
  rw [dite_eq_left hsz, dite_eq_left hsW, dite_eq_left hsPrev, dite_eq_left hsVis,
    dite_eq_left hsLink, dite_eq_left hsTbl, dite_eq_left hsNxt, dite_eq_left hsWb,
    dite_eq_left hsP0, dite_eq_left hsP1]
  rcases hskip with ⟨hsk, rfl⟩ | ⟨sSk, hSk, hsk, rfl⟩
  · conv => lhs; dsimp only; rw [hsk]
    rfl
  · conv => lhs; dsimp only; rw [hsk]; dsimp only; rw [dite_eq_left hSk]
    rfl

private theorem execIndLink32U8Hi_core_none {d : IndLink32U8Desc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {w0 prev0 vis0 link tbl : UInt64} {skip? : Option UInt64}
    (hc : IndLinkCtx d hi mem hhi w0 prev0 vis0 link tbl)
    (hskip : (d.sSkip? = none ∧ skip? = none) ∨
      (∃ (sSk : Slot) (hSk : sSk.toNat * 8 + 7 < hi.size),
        d.sSkip? = some sSk ∧ skip? = some (Frame.get hi sSk hSk hhi)))
    (hN : indLink32U8Core d.isTopTested link tbl d.mask d.imm d.sent skip? mem hc.hsz
      65536 w0 prev0 vis0 = none) :
    execIndLink32U8Hi d hi mem hhi = .fallback hi mem :=
  (execIndLink32U8Hi_open hc hskip).trans (by dsimp only; rw [hN])

private theorem execIndLink32U8Hi_core_end {d : IndLink32U8Desc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {w0 prev0 vis0 link tbl : UInt64} {skip? : Option UInt64}
    (hc : IndLinkCtx d hi mem hhi w0 prev0 vis0 link tbl)
    (hskip : (d.sSkip? = none ∧ skip? = none) ∨
      (∃ (sSk : Slot) (hSk : sSk.toNat * 8 + 7 < hi.size),
        d.sSkip? = some sSk ∧ skip? = some (Frame.get hi sSk hSk hhi)))
    {r : IndLinkRes} (hr : indLink32U8Core d.isTopTested link tbl d.mask d.imm d.sent skip?
      mem hc.hsz 65536 w0 prev0 vis0 = some r) (he : (r.isEnd && d.isTopTested) = true) :
    execIndLink32U8Hi d hi mem hhi =
      .ok d.endOff (indLink32U8D2Write3 d hi.size hhi hc.hs hi rfl r.w r.prev r.vis).1 mem :=
  (execIndLink32U8Hi_open hc hskip).trans (by dsimp only; rw [hr]; dsimp only; rw [ite_eq_left he])

private theorem execIndLink32U8Hi_sent0_ok {d : IndLink32U8Desc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {w0 prev0 vis0 link tbl : UInt64} {skip? : Option UInt64}
    (hc : IndLinkCtx d hi mem hhi w0 prev0 vis0 link tbl)
    (hskip : (d.sSkip? = none ∧ skip? = none) ∨
      (∃ (sSk : Slot) (hSk : sSk.toNat * 8 + 7 < hi.size),
        d.sSkip? = some sSk ∧ skip? = some (Frame.get hi sSk hSk hhi)))
    (htop : d.isTopTested = true) (hsent0 : (w0 == d.sent) = true) :
    execIndLink32U8Hi d hi mem hhi =
      .ok d.endOff (indLink32U8D2Write3 d hi.size hhi hc.hs hi rfl w0 prev0 vis0).1 mem := by
  have hcore : indLink32U8Core d.isTopTested link tbl d.mask d.imm d.sent skip? mem hc.hsz
      65536 w0 prev0 vis0 = some ⟨true, w0, prev0, vis0, 0, 0, 0, 0, 0, 0, 0⟩ := by
    rw [htop, show (65536 : Nat) = 65535 + 1 from rfl]; exact indLink32U8Core_sent hsent0
  have h := execIndLink32U8Hi_core_end hc hskip hcore (by rw [htop]; rfl)
  dsimp only at h; exact h

private theorem execIndLink32U8Hi_d2_disj {d : IndLink32U8Desc}
    (h : (d.sVis != d.sNxt && d.sVis != d.sWb && d.sVis != d.sP0 && d.sVis != d.sP1 &&
      d.sW != d.sPrev && d.sW != d.sVis && d.sW != d.sNxt && d.sW != d.sWb &&
      d.sW != d.sP0 && d.sW != d.sP1) = true) :
    (d.sVis ≠ d.sNxt ∧ d.sVis ≠ d.sWb ∧ d.sVis ≠ d.sP0 ∧ d.sVis ≠ d.sP1) ∧
    (d.sW ≠ d.sPrev ∧ d.sW ≠ d.sVis ∧ d.sW ≠ d.sNxt ∧ d.sW ≠ d.sWb ∧
      d.sW ≠ d.sP0 ∧ d.sW ≠ d.sP1) := by
  have h1 := Bool.and_eq_true_iff.mp h; have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1; have h4 := Bool.and_eq_true_iff.mp h3.1
  have h5 := Bool.and_eq_true_iff.mp h4.1; have h6 := Bool.and_eq_true_iff.mp h5.1
  have h7 := Bool.and_eq_true_iff.mp h6.1; have h8 := Bool.and_eq_true_iff.mp h7.1
  have h9 := Bool.and_eq_true_iff.mp h8.1
  exact ⟨⟨bne_iff_ne.mp h9.1, bne_iff_ne.mp h9.2, bne_iff_ne.mp h8.2, bne_iff_ne.mp h7.2⟩,
    ⟨bne_iff_ne.mp h6.2, bne_iff_ne.mp h5.2, bne_iff_ne.mp h4.2,
     bne_iff_ne.mp h3.2, bne_iff_ne.mp h2.2, bne_iff_ne.mp h1.2⟩⟩

private theorem execIndLink32U8Hi_d1_opt {d : IndLink32U8Desc} {hi : ByteArray}
    {hhi : hi.size < USize.size} {sBv sPv sBvv : Slot}
    (h : (indSlotByteOkU hi.usize sBv.toUSize && indSlotByteOkU hi.usize sPv.toUSize &&
      indSlotByteOkU hi.usize sBvv.toUSize &&
      d.sVis != d.sNxt && d.sVis != d.sWb && d.sVis != d.sP0 && d.sVis != d.sP1 &&
      d.sVis != sBv && d.sVis != sPv && d.sVis != sBvv) = true) :
    (sBv.toNat * 8 + 7 < hi.size ∧ sPv.toNat * 8 + 7 < hi.size ∧
      sBvv.toNat * 8 + 7 < hi.size) ∧
    (d.sVis ≠ d.sNxt ∧ d.sVis ≠ d.sWb ∧ d.sVis ≠ d.sP0 ∧ d.sVis ≠ d.sP1 ∧
      d.sVis ≠ sBv ∧ d.sVis ≠ sPv ∧ d.sVis ≠ sBvv) := by
  have h1 := Bool.and_eq_true_iff.mp h; have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1; have h4 := Bool.and_eq_true_iff.mp h3.1
  have h5 := Bool.and_eq_true_iff.mp h4.1; have h6 := Bool.and_eq_true_iff.mp h5.1
  have h7 := Bool.and_eq_true_iff.mp h6.1; have h8 := Bool.and_eq_true_iff.mp h7.1
  have h9 := Bool.and_eq_true_iff.mp h8.1
  exact ⟨⟨(indSlotByteOkU_iff hhi).mp h9.1, (indSlotByteOkU_iff hhi).mp h9.2,
      (indSlotByteOkU_iff hhi).mp h8.2⟩,
    ⟨bne_iff_ne.mp h7.2, bne_iff_ne.mp h6.2, bne_iff_ne.mp h5.2, bne_iff_ne.mp h4.2,
      bne_iff_ne.mp h3.2, bne_iff_ne.mp h2.2, bne_iff_ne.mp h1.2⟩⟩

private theorem execIndLink32U8Hi_d2_fail {d : IndLink32U8Desc} {hi hi' mem : ByteArray}
    {hhi : hi.size < USize.size} {w0 prev0 vis0 link tbl sk : UInt64}
    {sSk : Slot} {hSk : sSk.toNat * 8 + 7 < hi.size}
    (hc : IndLinkCtx d hi mem hhi w0 prev0 vis0 link tbl)
    (hsk : d.sSkip? = some sSk) (hskv : sk = Frame.get hi sSk hSk hhi)
    (htop : d.isTopTested = true)
    (hPair : hi' = hi ∧ indLink32U8Core true link tbl d.mask d.imm d.sent (some sk)
      mem hc.hsz (65536 : UInt32).toNat w0 prev0 vis0 = none) :
    execIndLink32U8Hi d hi mem hhi = .fallback hi' mem := by
  have h65 : (65536 : UInt32).toNat = 65536 := rfl
  rw [hPair.1]
  exact execIndLink32U8Hi_core_none hc (Or.inr ⟨sSk, hSk, hsk, congrArg some hskv⟩)
    (by rw [htop]; exact h65 ▸ hPair.2)

private theorem execIndLink32U8Hi_d2_ok {d : IndLink32U8Desc} {hi hi' mem : ByteArray}
    {hhi : hi.size < USize.size} {w0 prev0 vis0 link tbl sk : UInt64}
    {sSk : Slot} {hSk : sSk.toNat * 8 + 7 < hi.size} {isEnd : Bool}
    (hc : IndLinkCtx d hi mem hhi w0 prev0 vis0 link tbl)
    (hsk : d.sSkip? = some sSk) (hskv : sk = Frame.get hi sSk hSk hhi)
    (htop : d.isTopTested = true)
    (hBv : d.sBv? = none) (hPv : d.sPv? = none) (hBvv : d.sBvv? = none)
    (hm : match indLink32U8Core true link tbl d.mask d.imm d.sent (some sk)
        mem hc.hsz (65536 : UInt32).toNat w0 prev0 vis0 with
      | none => False
      | some r =>
        r.isEnd = isEnd ∧
        if r.isEnd then
          hi' = (indLink32U8D2Write3 d hi.size hhi hc.hs hi rfl r.w r.prev r.vis).1
        else
          hi' = (indLink32U8D2Write7 d hi.size hhi hc.hs hi rfl r.w r.prev r.vis
            r.nxt r.wb r.p0 r.p1).1) :
    execIndLink32U8Hi d hi mem hhi = .ok (if isEnd then d.endOff else d.breakOff) hi' mem := by
  have h65 : (65536 : UInt32).toNat = 65536 := rfl
  rw [h65] at hm
  cases hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some sk) mem hc.hsz
      65536 w0 prev0 vis0 with
  | none => rw [hcore] at hm; exact False.elim hm
  | some val =>
    rw [hcore] at hm; rcases hm with ⟨hEnd, hHi⟩
    by_cases hEndB : isEnd = true
    · have hValT : val.isEnd = true := hEnd.trans hEndB
      rw [hValT, ite_eq_left rfl] at hHi
      have hRes := execIndLink32U8Hi_core_end hc (Or.inr ⟨sSk, hSk, hsk, congrArg some hskv⟩)
        (by rw [htop]; exact hcore) (by rw [hValT, htop]; rfl)
      rw [hRes, ite_eq_left hEndB]; exact ind_ok_eq rfl hHi.symm
    · have hEndF : isEnd = false := Bool.eq_false_iff.mpr hEndB
      have hValF : val.isEnd = false := hEnd.trans hEndF
      rw [hValF, ite_eq_right Bool.false_ne_true] at hHi
      have hOpt : (indSlotOptOk hi.size d.sBv? && indSlotOptOk hi.size d.sPv? &&
          indSlotOptOk hi.size d.sBvv?) = true := by rw [hBv, hPv, hBvv]; rfl
      rw [execIndLink32U8Hi_open hc (Or.inr ⟨sSk, hSk, hsk, congrArg some hskv⟩)]
      dsimp only; rw [htop, hcore]; dsimp only
      rw [hValF, Bool.false_and, ite_eq_right Bool.false_ne_true, dite_eq_left hOpt,
        ite_eq_right hEndB]
      refine ind_ok_eq (ite_eq_right Bool.false_ne_true)
        (Eq.trans (congrArg Subtype.val ?_) hHi.symm)
      split
      · split
        · split
          · rfl
          · next h => rw [hBv] at h; cases h
        · next h => rw [hPv] at h; cases h
      · next h => rw [hBvv] at h; cases h

private theorem execIndLink32U8Hi_d1_fail {d : IndLink32U8Desc} {hi hi' mem : ByteArray}
    {hhi : hi.size < USize.size} {w0 prev0 vis0 link tbl : UInt64}
    (hc : IndLinkCtx d hi mem hhi w0 prev0 vis0 link tbl)
    (hsk : d.sSkip? = none) (htopF : d.isTopTested = false)
    (hPair : hi' = hi ∧ indLink32U8Core false link tbl d.mask d.imm d.sent none
      mem hc.hsz (65536 : UInt32).toNat w0 prev0 vis0 = none) :
    execIndLink32U8Hi d hi mem hhi = .fallback hi' mem := by
  have h65 : (65536 : UInt32).toNat = 65536 := rfl
  rw [hPair.1]
  exact execIndLink32U8Hi_core_none hc (Or.inl ⟨hsk, rfl⟩) (by rw [htopF]; exact h65 ▸ hPair.2)

private theorem execIndLink32U8Hi_d1_ok {d : IndLink32U8Desc} {hi hi' mem : ByteArray}
    {hhi : hi.size < USize.size} {sBv sPv sBvv : Slot}
    (hsBv : sBv.toNat * 8 + 7 < hi.size) (hsPv : sPv.toNat * 8 + 7 < hi.size)
    (hsBvv : sBvv.toNat * 8 + 7 < hi.size)
    {w0 prev0 vis0 link tbl : UInt64} {isEnd : Bool}
    (hc : IndLinkCtx d hi mem hhi w0 prev0 vis0 link tbl)
    (hsk : d.sSkip? = none) (htopF : d.isTopTested = false)
    (hBv : d.sBv? = some sBv) (hPv : d.sPv? = some sPv) (hBvv : d.sBvv? = some sBvv)
    (hm : match indLink32U8Core false link tbl d.mask d.imm d.sent none
        mem hc.hsz (65536 : UInt32).toNat w0 prev0 vis0 with
      | none => False
      | some r =>
        r.isEnd = isEnd ∧
        let r7 := indLink32U8D2Write7 d hi.size hhi hc.hs hi rfl r.w r.prev r.vis
          r.nxt r.wb r.p0 r.p1
        let r8 := indSetSz hi.size hhi r7.1 r7.2 sBv r.bv hsBv
        let r9 := indSetSz hi.size hhi r8.1 r8.2 sPv r.pv hsPv
        hi' = (indSetSz hi.size hhi r9.1 r9.2 sBvv r.bvv hsBvv).1) :
    execIndLink32U8Hi d hi mem hhi = .ok (if isEnd then d.endOff else d.breakOff) hi' mem := by
  have h65 : (65536 : UInt32).toNat = 65536 := rfl
  rw [h65] at hm
  cases hcore : indLink32U8Core false link tbl d.mask d.imm d.sent none mem hc.hsz
      65536 w0 prev0 vis0 with
  | none => rw [hcore] at hm; exact False.elim hm
  | some val =>
    rw [hcore] at hm; rcases hm with ⟨hEnd, hHi⟩
    have hOpt : (indSlotOptOk hi.size d.sBv? && indSlotOptOk hi.size d.sPv? &&
        indSlotOptOk hi.size d.sBvv?) = true := by
      rw [hBv, hPv, hBvv]; dsimp only [indSlotOptOk]
      rw [decide_eq_true hsBv, decide_eq_true hsPv, decide_eq_true hsBvv]; rfl
    rw [execIndLink32U8Hi_open hc (Or.inl ⟨hsk, rfl⟩)]
    dsimp only; rw [htopF, hcore]; dsimp only
    rw [Bool.and_false, ite_eq_right Bool.false_ne_true, dite_eq_left hOpt]
    have hEx : (if val.isEnd then d.endOff else d.breakOff) =
        (if isEnd then d.endOff else d.breakOff) := by rw [hEnd]
    have hSetC : ∀ {r1 r2 : { out : ByteArray // out.size = hi.size }},
        r1 = r2 → ∀ s v hs', indSetSz hi.size hhi r1.1 r1.2 s v hs' =
          indSetSz hi.size hhi r2.1 r2.2 s v hs' := by
      intro _ _ hr; subst hr; intro _ _ _; rfl
    refine ind_ok_eq hEx (Eq.trans (congrArg Subtype.val ?_) hHi.symm)
    split
    · next h => rw [hBvv] at h; cases h
    · next _ h3 =>
      rw [hBvv] at h3; cases h3
      refine hSetC ?_ sBvv val.bvv _
      split
      · next h => rw [hPv] at h; cases h
      · next _ h2 =>
        rw [hPv] at h2; cases h2
        refine hSetC ?_ sPv val.pv _
        split
        · next h => rw [hBv] at h; cases h
        · next _ h1 => rw [hBv] at h1; cases h1; rfl

@[always_inline] private def execIndLink32U8Sent0CPS {α : Type} (d : @& IndLink32U8Desc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size) (w0 prev0 vis0 link tbl : UInt64)
    (hc : IndLinkCtx d hi mem hhi w0 prev0 vis0 link tbl)
    (htop : d.isTopTested = true) (hsent0 : (w0 == d.sent) = true)
    (kOk : IndKOk (execIndLink32U8Hi d hi mem hhi) α)
    (kFail : IndKFail (execIndLink32U8Hi d hi mem hhi) α) : α :=
  match hsk : d.sSkip? with
  | none =>
    let r3 := indLink32U8D2Write3 d hi.size hhi hc.hs hi rfl w0 prev0 vis0
    kOk (USize.ofNat d.endOff) r3.1 mem
      ⟨d.endOff, rfl, execIndLink32U8Hi_sent0_ok hc (Or.inl ⟨hsk, rfl⟩) htop hsent0⟩
  | some sSk =>
    withIndSlotU hi hhi sSk
      (fun h => kFail hi mem (execIndLink32U8Hi_skip_fail hc hsk h))
      fun _ hSk _ =>
      let r3 := indLink32U8D2Write3 d hi.size hhi hc.hs hi rfl w0 prev0 vis0
      kOk (USize.ofNat d.endOff) r3.1 mem
        ⟨d.endOff, rfl, execIndLink32U8Hi_sent0_ok hc (Or.inr ⟨sSk, hSk, hsk, rfl⟩) htop hsent0⟩

private theorem execIndLink32U8Sent0CPS_eq {α : Type} {d : IndLink32U8Desc}
    {hi mem : ByteArray} {hhi : hi.size < USize.size} {w0 prev0 vis0 link tbl : UInt64}
    {hc : IndLinkCtx d hi mem hhi w0 prev0 vis0 link tbl}
    {htop : d.isTopTested = true} {hsent0 : (w0 == d.sent) = true}
    {kOk : IndKOk (execIndLink32U8Hi d hi mem hhi) α}
    {kFail : IndKFail (execIndLink32U8Hi d hi mem hhi) α} :
    execIndLink32U8Sent0CPS d hi mem hhi w0 prev0 vis0 link tbl hc htop hsent0 kOk kFail =
      indLinOutDispatch (execIndLink32U8Hi d hi mem hhi) kOk kFail := by
  unfold execIndLink32U8Sent0CPS; split
  · exact indLinOutDispatch_okEx kOk kFail _
  · exact withIndSlotU_eq (fun _ => indLinOutDispatch_fallback kOk kFail _)
      fun _ _ _ => indLinOutDispatch_okEx kOk kFail _

@[always_inline] private def execIndLink32U8D2CPS {α : Type} (d : @& IndLink32U8Desc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size) (w0 prev0 vis0 link tbl szU64 : UInt64)
    (hc : IndLinkCtx d hi mem hhi w0 prev0 vis0 link tbl) (hszEq : szU64 = mem.size.toUInt64)
    (htop : d.isTopTested = true) (hsent0 : ¬ (w0 == d.sent) = true)
    (kOk : IndKOk (execIndLink32U8Hi d hi mem hhi) α)
    (kFail : IndKFail (execIndLink32U8Hi d hi mem hhi) α) : α :=
  match hsk : d.sSkip? with
  | none => execIndLink32U8ColdCPS d hi mem hhi kOk kFail
  | some sSk =>
    withIndSlotU hi hhi sSk
      (fun h => kFail hi mem (execIndLink32U8Hi_skip_fail hc hsk h))
      fun sk hSk hskv =>
    match hBv : d.sBv? with
    | some _ => execIndLink32U8ColdCPS d hi mem hhi kOk kFail
    | none => match hPv : d.sPv? with
      | some _ => execIndLink32U8ColdCPS d hi mem hhi kOk kFail
      | none => match hBvv : d.sBvv? with
        | some _ => execIndLink32U8ColdCPS d hi mem hhi kOk kFail
        | none =>
          if hdisj : d.sVis != d.sNxt && d.sVis != d.sWb && d.sVis != d.sP0 && d.sVis != d.sP1 &&
              d.sW != d.sPrev && d.sW != d.sVis && d.sW != d.sNxt && d.sW != d.sWb &&
              d.sW != d.sP0 && d.sW != d.sP1 then
            have ⟨hVisNe, hWNe⟩ := execIndLink32U8Hi_d2_disj hdisj
            let hi' := indLink32U8D2HiFast d link tbl sk szU64 mem hc.hsz hszEq hi.size hhi hc.hs
              hi rfl 65536 w0 prev0 vis0
            have hsz' := indLink32U8D2HiFast_size d link tbl sk szU64 mem hc.hsz hszEq hi.size hhi
              hc.hs hi rfl 65536 w0 prev0 vis0
            have hsp := indLink32U8D2HiFast_spec_aux d hVisNe hWNe link tbl sk szU64 mem hc.hsz
              hszEq hi.size hhi hc.hs hi rfl vis0 hc.hvis0.symm 65536 65536 rfl 0 (by decide)
              w0 prev0 vis0 (ind_vis0_add_zero vis0) (fun _ h => hsent0 (beq_iff_eq.mpr h))
            if hsame : Frame.get hi' d.sVis
                (by unfold Frame.SlotOk; rw [hsz']; exact hc.hs.hsVis)
                (by rw [hsz']; exact hhi) == vis0 then
              kFail hi' mem (execIndLink32U8Hi_d2_fail hc hsk hskv htop
                (hsp.1 (beq_iff_eq.mp hsame)))
            else
              have hneV : Frame.get hi' d.sVis
                  (by unfold Frame.SlotOk; rw [hsz']; exact hc.hs.hsVis)
                  (by rw [hsz']; exact hhi) ≠ vis0 :=
                fun h => hsame (beq_iff_eq.mpr h)
              let isEnd := Frame.get hi' d.sW
                (by unfold Frame.SlotOk; rw [hsz']; exact hc.hs.hsW)
                (by rw [hsz']; exact hhi) == d.sent
              let ex := if isEnd then d.endOff else d.breakOff
              kOk (USize.ofNat ex) hi' mem
                ⟨ex, rfl, execIndLink32U8Hi_d2_ok hc hsk hskv htop hBv hPv hBvv (hsp.2 hneV)⟩
          else execIndLink32U8ColdCPS d hi mem hhi kOk kFail

private theorem execIndLink32U8D2CPS_eq {α : Type} {d : IndLink32U8Desc}
    {hi mem : ByteArray} {hhi : hi.size < USize.size} {w0 prev0 vis0 link tbl szU64 : UInt64}
    {hc : IndLinkCtx d hi mem hhi w0 prev0 vis0 link tbl} {hszEq : szU64 = mem.size.toUInt64}
    {htop : d.isTopTested = true} {hsent0 : ¬ (w0 == d.sent) = true}
    {kOk : IndKOk (execIndLink32U8Hi d hi mem hhi) α}
    {kFail : IndKFail (execIndLink32U8Hi d hi mem hhi) α} :
    execIndLink32U8D2CPS d hi mem hhi w0 prev0 vis0 link tbl szU64 hc hszEq htop hsent0
      kOk kFail =
      indLinOutDispatch (execIndLink32U8Hi d hi mem hhi) kOk kFail := by
  unfold execIndLink32U8D2CPS; split
  · exact execIndLink32U8ColdCPS_eq
  · refine withIndSlotU_eq (fun _ => indLinOutDispatch_fallback kOk kFail _) fun _ _ _ => ?_
    split; exact execIndLink32U8ColdCPS_eq
    split; exact execIndLink32U8ColdCPS_eq
    split; exact execIndLink32U8ColdCPS_eq
    exact dite_eq_const (fun _ => dite_eq_const
      (fun _ => indLinOutDispatch_fallback kOk kFail _)
      (fun _ => indLinOutDispatch_okEx kOk kFail _)) (fun _ => execIndLink32U8ColdCPS_eq)

@[always_inline] private def execIndLink32U8D1CPS {α : Type} (d : @& IndLink32U8Desc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size) (w0 prev0 vis0 link tbl szU64 : UInt64)
    (hc : IndLinkCtx d hi mem hhi w0 prev0 vis0 link tbl) (hszEq : szU64 = mem.size.toUInt64)
    (htopF : d.isTopTested = false)
    (kOk : IndKOk (execIndLink32U8Hi d hi mem hhi) α)
    (kFail : IndKFail (execIndLink32U8Hi d hi mem hhi) α) : α :=
  match hsk : d.sSkip? with
  | some _ => execIndLink32U8ColdCPS d hi mem hhi kOk kFail
  | none =>
    match hBv : d.sBv? with
    | none => execIndLink32U8ColdCPS d hi mem hhi kOk kFail
    | some sBv => match hPv : d.sPv? with
      | none => execIndLink32U8ColdCPS d hi mem hhi kOk kFail
      | some sPv => match hBvv : d.sBvv? with
        | none => execIndLink32U8ColdCPS d hi mem hhi kOk kFail
        | some sBvv =>
          if hOptU : indSlotByteOkU hi.usize sBv.toUSize && indSlotByteOkU hi.usize sPv.toUSize &&
              indSlotByteOkU hi.usize sBvv.toUSize &&
              d.sVis != d.sNxt && d.sVis != d.sWb && d.sVis != d.sP0 && d.sVis != d.sP1 &&
              d.sVis != sBv && d.sVis != sPv && d.sVis != sBvv then
            have hP := execIndLink32U8Hi_d1_opt (hhi := hhi) hOptU
            let hi' := indLink32U8D1HiFast d sBv sPv sBvv link tbl szU64 mem hc.hsz hszEq
              hi.size hhi hc.hs.hsW hc.hs.hsPrev hc.hs.hsVis hc.hs.hsNxt hc.hs.hsWb
              hc.hs.hsP0 hc.hs.hsP1 hP.1.1 hP.1.2.1 hP.1.2.2 hi rfl 65536 w0 prev0 vis0
            have hsz' := indLink32U8D1HiFast_size d sBv sPv sBvv link tbl szU64 mem
              hc.hsz hszEq hi.size hhi hc.hs.hsW hc.hs.hsPrev hc.hs.hsVis hc.hs.hsNxt
              hc.hs.hsWb hc.hs.hsP0 hc.hs.hsP1 hP.1.1 hP.1.2.1 hP.1.2.2 hi rfl 65536 w0 prev0 vis0
            have hsp := indLink32U8D1HiFast_spec d sBv sPv sBvv hP.2 link tbl szU64
              mem hc.hsz hszEq hi.size hhi hc.hs.hsW hc.hs.hsPrev hc.hs.hsVis hc.hs.hsNxt
              hc.hs.hsWb hc.hs.hsP0 hc.hs.hsP1 hP.1.1 hP.1.2.1 hP.1.2.2 hi rfl vis0 hc.hvis0.symm
              65536 0 (by decide) w0 prev0 vis0 (ind_vis0_add_zero vis0)
            if hsame : Frame.get hi' d.sVis
                (by unfold Frame.SlotOk; rw [hsz']; exact hc.hs.hsVis)
                (by rw [hsz']; exact hhi) == vis0 then
              kFail hi' mem (execIndLink32U8Hi_d1_fail hc hsk htopF
                (hsp.1 (beq_iff_eq.mp hsame)))
            else
              have hneV : Frame.get hi' d.sVis
                  (by unfold Frame.SlotOk; rw [hsz']; exact hc.hs.hsVis)
                  (by rw [hsz']; exact hhi) ≠ vis0 :=
                fun h => hsame (beq_iff_eq.mpr h)
              let isEnd := Frame.get hi' sBvv
                (by unfold Frame.SlotOk; rw [hsz']; exact hP.1.2.2)
                (by rw [hsz']; exact hhi) == d.imm
              let ex := if isEnd then d.endOff else d.breakOff
              kOk (USize.ofNat ex) hi' mem
                ⟨ex, rfl, execIndLink32U8Hi_d1_ok hP.1.1 hP.1.2.1 hP.1.2.2 hc hsk htopF
                  hBv hPv hBvv (hsp.2 hneV)⟩
          else execIndLink32U8ColdCPS d hi mem hhi kOk kFail

private theorem execIndLink32U8D1CPS_eq {α : Type} {d : IndLink32U8Desc}
    {hi mem : ByteArray} {hhi : hi.size < USize.size} {w0 prev0 vis0 link tbl szU64 : UInt64}
    {hc : IndLinkCtx d hi mem hhi w0 prev0 vis0 link tbl} {hszEq : szU64 = mem.size.toUInt64}
    {htopF : d.isTopTested = false}
    {kOk : IndKOk (execIndLink32U8Hi d hi mem hhi) α}
    {kFail : IndKFail (execIndLink32U8Hi d hi mem hhi) α} :
    execIndLink32U8D1CPS d hi mem hhi w0 prev0 vis0 link tbl szU64 hc hszEq htopF kOk kFail =
      indLinOutDispatch (execIndLink32U8Hi d hi mem hhi) kOk kFail := by
  unfold execIndLink32U8D1CPS
  split; exact execIndLink32U8ColdCPS_eq
  split; exact execIndLink32U8ColdCPS_eq
  split; exact execIndLink32U8ColdCPS_eq
  split; exact execIndLink32U8ColdCPS_eq
  exact dite_eq_const (fun _ => dite_eq_const
    (fun _ => indLinOutDispatch_fallback kOk kFail _)
    (fun _ => indLinOutDispatch_okEx kOk kFail _)) (fun _ => execIndLink32U8ColdCPS_eq)

@[always_inline] private def execIndLink32U8BodyCPS {α : Type} (d : @& IndLink32U8Desc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size) (w0 prev0 vis0 link tbl : UInt64)
    (hc : IndLinkCtx d hi mem hhi w0 prev0 vis0 link tbl)
    (kOk : IndKOk (execIndLink32U8Hi d hi mem hhi) α)
    (kFail : IndKFail (execIndLink32U8Hi d hi mem hhi) α) : α :=
  let szU64 := mem.usize.toUInt64
  have hszEq := ind_usize_toUInt64 hc.hsz
  if htop : d.isTopTested then
    if hsent0 : w0 == d.sent then
      execIndLink32U8Sent0CPS d hi mem hhi w0 prev0 vis0 link tbl hc htop hsent0 kOk kFail
    else
      execIndLink32U8D2CPS d hi mem hhi w0 prev0 vis0 link tbl szU64 hc hszEq htop hsent0
        kOk kFail
  else
    execIndLink32U8D1CPS d hi mem hhi w0 prev0 vis0 link tbl szU64 hc hszEq
      (Bool.eq_false_iff.mpr htop) kOk kFail

private theorem execIndLink32U8BodyCPS_eq {α : Type} {d : IndLink32U8Desc}
    {hi mem : ByteArray} {hhi : hi.size < USize.size} {w0 prev0 vis0 link tbl : UInt64}
    {hc : IndLinkCtx d hi mem hhi w0 prev0 vis0 link tbl}
    {kOk : IndKOk (execIndLink32U8Hi d hi mem hhi) α}
    {kFail : IndKFail (execIndLink32U8Hi d hi mem hhi) α} :
    execIndLink32U8BodyCPS d hi mem hhi w0 prev0 vis0 link tbl hc kOk kFail =
      indLinOutDispatch (execIndLink32U8Hi d hi mem hhi) kOk kFail := by
  unfold execIndLink32U8BodyCPS
  exact dite_eq_const (fun _ => dite_eq_const
    (fun _ => execIndLink32U8Sent0CPS_eq) (fun _ => execIndLink32U8D2CPS_eq))
    (fun _ => execIndLink32U8D1CPS_eq)

@[inline] def execIndLink32U8HiCPS {α : Type} (d : @& IndLink32U8Desc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndLink32U8Hi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndLink32U8Hi d hi mem hhi = .fallback hi' mem' → α) :
    α :=
  if hsz : mem.size < USize.size then
    withIndSlotU hi hhi d.sW
      (fun h => kFail hi mem (execIndLink32U8Hi_fail d hi mem hhi (fun hp => h hp.2.1)))
      fun w0 hsW hw0 =>
    withIndSlotU hi hhi d.sPrev
      (fun h => kFail hi mem (execIndLink32U8Hi_fail d hi mem hhi (fun hp => h hp.2.2.1)))
      fun prev0 hsPrev hprev0 =>
    withIndSlotU hi hhi d.sVis
      (fun h => kFail hi mem (execIndLink32U8Hi_fail d hi mem hhi (fun hp => h hp.2.2.2.1)))
      fun vis0 hsVis hvis0 =>
    withIndSlotU hi hhi d.sLink
      (fun h => kFail hi mem (execIndLink32U8Hi_fail d hi mem hhi (fun hp => h hp.2.2.2.2.1)))
      fun link hsLink hlink =>
    withIndSlotU hi hhi d.sTbl
      (fun h => kFail hi mem (execIndLink32U8Hi_fail d hi mem hhi (fun hp => h hp.2.2.2.2.2.1)))
      fun tbl hsTbl htbl =>
    if hsNxtU : indSlotByteOkU hi.usize d.sNxt.toUSize then
      if hsWbU : indSlotByteOkU hi.usize d.sWb.toUSize then
        if hsP0U : indSlotByteOkU hi.usize d.sP0.toUSize then
          if hsP1U : indSlotByteOkU hi.usize d.sP1.toUSize then
            have hs : IndLink32U8D2SlotsOk d hi.size :=
              ⟨hsW, hsPrev, hsVis, (indSlotByteOkU_iff hhi).mp hsNxtU,
                (indSlotByteOkU_iff hhi).mp hsWbU, (indSlotByteOkU_iff hhi).mp hsP0U,
                (indSlotByteOkU_iff hhi).mp hsP1U⟩
            execIndLink32U8BodyCPS d hi mem hhi w0 prev0 vis0 link tbl
              ⟨hsz, hs, hsLink, hsTbl, hw0, hprev0, hvis0, hlink, htbl⟩ kOk kFail
          else kFail hi mem (execIndLink32U8Hi_fail d hi mem hhi
            (fun hp => hsP1U ((indSlotByteOkU_iff hhi).mpr hp.2.2.2.2.2.2.2.2.2)))
        else kFail hi mem (execIndLink32U8Hi_fail d hi mem hhi
          (fun hp => hsP0U ((indSlotByteOkU_iff hhi).mpr hp.2.2.2.2.2.2.2.2.1)))
      else kFail hi mem (execIndLink32U8Hi_fail d hi mem hhi
        (fun hp => hsWbU ((indSlotByteOkU_iff hhi).mpr hp.2.2.2.2.2.2.2.1)))
    else kFail hi mem (execIndLink32U8Hi_fail d hi mem hhi
      (fun hp => hsNxtU ((indSlotByteOkU_iff hhi).mpr hp.2.2.2.2.2.2.1)))
  else kFail hi mem (execIndLink32U8Hi_fail d hi mem hhi (fun hp => hsz hp.1))

private theorem execIndLink32U8HiCPS_eq {α : Type} (d : IndLink32U8Desc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : IndKOk (execIndLink32U8Hi d hi mem hhi) α)
    (kFail : IndKFail (execIndLink32U8Hi d hi mem hhi) α) :
    execIndLink32U8HiCPS d hi mem hhi kOk kFail =
      indLinOutDispatch (execIndLink32U8Hi d hi mem hhi) kOk kFail := by
  have hFl := fun {hi' mem'} h =>
    indLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  unfold execIndLink32U8HiCPS
  exact dite_eq_const (fun _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    dite_eq_const (fun _ => dite_eq_const (fun _ => dite_eq_const (fun _ => dite_eq_const
      (fun _ => execIndLink32U8BodyCPS_eq)
      (fun _ => hFl _)) (fun _ => hFl _)) (fun _ => hFl _)) (fun _ => hFl _)) (fun _ => hFl _)

/-- Borrowed CPS helper for `.link32U8` (exported for zero-RC `stepPackStdIndLinkK`). -/
@[expose, inline] def execIndirectScanLinkCPS {α : Type} (dl : @& IndLink32U8Desc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧
        execIndirectScanHi (.link32U8 dl) hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execIndirectScanHi (.link32U8 dl) hi mem hhi = .fallback hi' mem' → α) : α :=
  execIndLink32U8HiCPS dl hi mem hhi kOk kFail

/-- Zero-allocation, pure-`USize` CPS flat-frame executor for `IndirectScanDesc` (`subop = 6`).
Inlines into 6-arg `stepPackLimbStdK` and delegates loops to non-CPS single-return helpers
(`0` heap allocations, `O(1)` stack depth). -/
@[expose, inline] def execIndirectScanHiCPS {α : Type} (desc : @& IndirectScanDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndirectScanHi desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execIndirectScanHi desc hi mem hhi = .fallback hi' mem' → α) : α :=
  match desc with
  | .u32U8 d => execIndU32U8HiCPS d hi mem hhi kOk kFail
  | .i32AbsScan d =>
    match hw : d.watchSkip? with
    | some ws =>
      execIndWatchSkipHiCPS ws hi mem hhi
        (fun exU hi' mem' h => kOk exU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩
          exact ⟨ex, h1, by dsimp only [execIndirectScanHi]; rw [hw]; exact h2⟩))
        (fun hi' mem' h => kFail hi' mem' (by dsimp only [execIndirectScanHi]; rw [hw]; exact h))
    | none =>
      execIndI32AbsScanHiCPS d hi mem hhi
        (fun exU hi' mem' h => kOk exU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩
          exact ⟨ex, h1, by dsimp only [execIndirectScanHi]; rw [hw]; exact h2⟩))
        (fun hi' mem' h => kFail hi' mem' (by dsimp only [execIndirectScanHi]; rw [hw]; exact h))
  | .i32AbsClear d =>
    match he : d.ext? with
    | some e =>
      execIndExtHiCPS e hi mem hhi
        (fun exU hi' mem' h => kOk exU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩
          exact ⟨ex, h1, by dsimp only [execIndirectScanHi]; rw [he]; exact h2⟩))
        (fun hi' mem' h => kFail hi' mem' (by dsimp only [execIndirectScanHi]; rw [he]; exact h))
    | none =>
      execIndI32AbsClearHiCPS d hi mem hhi
        (fun exU hi' mem' h => kOk exU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩
          exact ⟨ex, h1, by dsimp only [execIndirectScanHi]; rw [he]; exact h2⟩))
        (fun hi' mem' h => kFail hi' mem' (by dsimp only [execIndirectScanHi]; rw [he]; exact h))
  | .u32U32Count d =>
    match hw : d.watchCount? with
    | some wc =>
      execIndWatchCountHiCPS wc hi mem hhi
        (fun exU hi' mem' h => kOk exU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩
          exact ⟨ex, h1, by dsimp only [execIndirectScanHi]; rw [hw]; exact h2⟩))
        (fun hi' mem' h => kFail hi' mem' (by dsimp only [execIndirectScanHi]; rw [hw]; exact h))
    | none =>
      execIndU32U32CountHiCPS d hi mem hhi
        (fun exU hi' mem' h => kOk exU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩
          exact ⟨ex, h1, by dsimp only [execIndirectScanHi]; rw [hw]; exact h2⟩))
        (fun hi' mem' h => kFail hi' mem' (by dsimp only [execIndirectScanHi]; rw [hw]; exact h))
  | .link32U8 d => execIndLink32U8HiCPS d hi mem hhi kOk kFail

public theorem execIndirectScanHiCPS_eq {α : Type} (desc : IndirectScanDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndirectScanHi desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execIndirectScanHi desc hi mem hhi = .fallback hi' mem' → α) :
    execIndirectScanHiCPS desc hi mem hhi kOk kFail =
      indLinOutDispatch (execIndirectScanHi desc hi mem hhi) kOk kFail := by
  cases desc with
  | u32U8 d => exact execIndU32U8HiCPS_eq d hi mem hhi kOk kFail
  | i32AbsScan d =>
    dsimp only [execIndirectScanHiCPS]; split
    · next ws hw =>
      exact indLinOutDispatch_trans (execIndWatchSkipHiCPS_eq ws hi mem hhi _ _)
        (by dsimp only [execIndirectScanHi]; rw [hw]) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    · next hw =>
      exact indLinOutDispatch_trans (execIndI32AbsScanHiCPS_eq d hi mem hhi _ _)
        (by dsimp only [execIndirectScanHi]; rw [hw]) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  | i32AbsClear d =>
    dsimp only [execIndirectScanHiCPS]; split
    · next e he =>
      exact indLinOutDispatch_trans (execIndExtHiCPS_eq e hi mem hhi _ _)
        (by dsimp only [execIndirectScanHi]; rw [he]) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    · next he =>
      exact indLinOutDispatch_trans (execIndI32AbsClearHiCPS_eq d hi mem hhi _ _)
        (by dsimp only [execIndirectScanHi]; rw [he]) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  | u32U32Count d =>
    dsimp only [execIndirectScanHiCPS]; split
    · next wc hw =>
      exact indLinOutDispatch_trans (execIndWatchCountHiCPS_eq wc hi mem hhi _ _)
        (by dsimp only [execIndirectScanHi]; rw [hw]) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    · next hw =>
      exact indLinOutDispatch_trans (execIndU32U32CountHiCPS_eq d hi mem hhi _ _)
        (by dsimp only [execIndirectScanHi]; rw [hw]) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  | link32U8 d => exact execIndLink32U8HiCPS_eq d hi mem hhi kOk kFail

end

end LeanQbe.T.FastInterp
