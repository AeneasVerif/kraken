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
            let cand? : Option StdKernelDesc :=
              if hasLeb then
                match checkLeb128KernelAt P.fns fn slice liveIn st with
                | some d => some (.leb128 d)
                | none => none
              else none
            let cand? : Option StdKernelDesc :=
              match cand? with
              | some _ => cand?
              | none =>
                if hasAddMul then
                  match checkAddMulAt P.fns fn slice liveIn st with
                  | some d => some (.addMul d)
                  | none => none
                else none
            let cand? : Option StdKernelDesc :=
              match cand? with
              | some _ => cand?
              | none =>
                if hasAdd then
                  match checkLimbAddAt fn slice liveIn st with
                  | some d => some (.limbAdd d)
                  | none => none
                else none
            let cand? : Option StdKernelDesc :=
              match cand? with
              | some _ => cand?
              | none =>
                if hasScan then
                  match checkScanKernelAt fn slice liveIn st with
                  | some d => some (.scan d)
                  | none => none
                else none
            let cand? : Option StdKernelDesc :=
              match cand? with
              | some _ => cand?
              | none =>
                if hasSort then
                  match checkSortShiftAt fn slice liveIn st with
                  | some d => some (.sortShift d)
                  | none => none
                else none
            let cand? : Option StdKernelDesc :=
              match cand? with
              | some _ => cand?
              | none =>
                if hasInd then
                  match checkIndirectScanAt fn slice liveIn st with
                  | some d => some (.indirectScan d)
                  | none => none
                else none
            let cand? : Option StdKernelDesc :=
              match cand? with
              | some _ => cand?
              | none =>
                if hasMem then
                  match checkMemKernelAt P.fns fn slice liveIn st with
                  | some d => some (.mem d)
                  | none => none
                else none
            let cand? : Option StdKernelDesc :=
              match cand? with
              | some _ => cand?
              | none =>
                if hasBit then
                  match checkMemBitKernelAt P.fns fn slice liveIn st with
                  | some d => some (.memBit d)
                  | none => none
                else none
            let cand? : Option StdKernelDesc :=
              match cand? with
              | some _ => cand?
              | none =>
                if hasMemSoa then
                  match checkMemSoaAt P.fns fn slice liveIn st with
                  | some d => some (.memSoa d)
                  | none => none
                else none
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

/-- Non-CPS zero-allocation specialized Mode D2 (`kitten_flip_literal`) loop returning the updated
frame `ByteArray` directly (`Frame.get hi' d.sVis == vis0` iff fallback). -/
private def indLink32U8D2HiFast (d : @& IndLink32U8Desc) (link tbl skipVal sz : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz)
    (fuel : UInt32) (w prev vis : UInt64) : ByteArray :=
  if h0 : fuel == 0 then hi
  else if w == d.sent then
    let r1 := indSetSz hiSz hlim hi hhiSz d.sW w hsW
    let r2 := indSetSz hiSz hlim r1.1 r1.2 d.sPrev prev hsPrev
    (indSetSz hiSz hlim r2.1 r2.2 d.sVis vis hsVis).1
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
          let r1 := indSetSz hiSz hlim hi hhiSz d.sW w hsW
          let r2 := indSetSz hiSz hlim r1.1 r1.2 d.sPrev prev hsPrev
          let r3 := indSetSz hiSz hlim r2.1 r2.2 d.sVis vis1 hsVis
          let r4 := indSetSz hiSz hlim r3.1 r3.2 d.sNxt nxt hsNxt
          let r5 := indSetSz hiSz hlim r4.1 r4.2 d.sWb wb hsWb
          let r6 := indSetSz hiSz hlim r5.1 r5.2 d.sP0 p0 hsP0
          (indSetSz hiSz hlim r6.1 r6.2 d.sP1 p1 hsP1).1
        else
          let pv := tbl + bv
          if h2a : indAddr1Ok sz pv then
            let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h2a))
            if bvv != d.imm then
              let r1 := indSetSz hiSz hlim hi hhiSz d.sW w hsW
              let r2 := indSetSz hiSz hlim r1.1 r1.2 d.sPrev prev hsPrev
              let r3 := indSetSz hiSz hlim r2.1 r2.2 d.sVis vis1 hsVis
              let r4 := indSetSz hiSz hlim r3.1 r3.2 d.sNxt nxt hsNxt
              let r5 := indSetSz hiSz hlim r4.1 r4.2 d.sWb wb hsWb
              let r6 := indSetSz hiSz hlim r5.1 r5.2 d.sP0 p0 hsP0
              (indSetSz hiSz hlim r6.1 r6.2 d.sP1 p1 hsP1).1
            else
              indLink32U8D2HiFast d link tbl skipVal sz mem hsz hszEq hiSz hlim
                hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi hhiSz (fuel - 1) nxt w vis1
          else hi
      else hi
    else hi
termination_by fuel.toNat
decreasing_by have := ind_u32_sub1_eq h0; omega

private theorem indLink32U8D2HiFast_size (d : IndLink32U8Desc) (link tbl skipVal sz : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz)
    (fuel : UInt32) (w prev vis : UInt64) :
    (indLink32U8D2HiFast d link tbl skipVal sz mem hsz hszEq hiSz hlim
      hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi hhiSz fuel w prev vis).size = hiSz := by
  rw [indLink32U8D2HiFast]
  by_cases h0 : (fuel == 0) = true
  · rw [dite_eq_left h0]; exact hhiSz
  · rw [dite_eq_right h0]
    split
    · exact (indSetSz hiSz hlim _ _ d.sVis _ hsVis).2
    · dsimp only; split
      · split
        · split
          · exact (indSetSz hiSz hlim _ _ d.sP1 _ hsP1).2
          · split
            · split
              · exact (indSetSz hiSz hlim _ _ d.sP1 _ hsP1).2
              · exact indLink32U8D2HiFast_size d link tbl skipVal sz mem hsz hszEq hiSz hlim
                  hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi hhiSz (fuel - 1) _ _ _
            · exact hhiSz
        · exact hhiSz
      · exact hhiSz
termination_by fuel.toNat
decreasing_by have := ind_u32_sub1_eq h0; omega

private def IndLink32U8D2HiSpec (d : IndLink32U8Desc) (link tbl skipVal : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz)
    (vis0 : UInt64) (fuel : UInt32) (w prev vis : UInt64)
    (hi' : ByteArray) (hsz' : hi'.size = hiSz) : Prop :=
  let visF := Frame.get hi' d.sVis (by unfold Frame.SlotOk; rw [hsz']; exact hsVis)
    (by rw [hsz']; exact hlim)
  let wF := Frame.get hi' d.sW (by unfold Frame.SlotOk; rw [hsz']; exact hsW)
    (by rw [hsz']; exact hlim)
  (visF = vis0 → hi' = hi ∧
    indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz fuel.toNat w prev vis =
      none) ∧
  (visF ≠ vis0 →
    match indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
        fuel.toNat w prev vis with
    | none => False
    | some r =>
      r.isEnd = (wF == d.sent) ∧
      if r.isEnd then
        let r1 := indSetSz hiSz hlim hi hhiSz d.sW r.w hsW
        let r2 := indSetSz hiSz hlim r1.1 r1.2 d.sPrev r.prev hsPrev
        hi' = (indSetSz hiSz hlim r2.1 r2.2 d.sVis r.vis hsVis).1
      else
        let r1 := indSetSz hiSz hlim hi hhiSz d.sW r.w hsW
        let r2 := indSetSz hiSz hlim r1.1 r1.2 d.sPrev r.prev hsPrev
        let r3 := indSetSz hiSz hlim r2.1 r2.2 d.sVis r.vis hsVis
        let r4 := indSetSz hiSz hlim r3.1 r3.2 d.sNxt r.nxt hsNxt
        let r5 := indSetSz hiSz hlim r4.1 r4.2 d.sWb r.wb hsWb
        let r6 := indSetSz hiSz hlim r5.1 r5.2 d.sP0 r.p0 hsP0
        hi' = (indSetSz hiSz hlim r6.1 r6.2 d.sP1 r.p1 hsP1).1)

private theorem indLink32U8D2HiFast_spec (d : IndLink32U8Desc)
    (hVisNe : d.sVis ≠ d.sNxt ∧ d.sVis ≠ d.sWb ∧ d.sVis ≠ d.sP0 ∧ d.sVis ≠ d.sP1)
    (hWNe : d.sW ≠ d.sPrev ∧ d.sW ≠ d.sVis ∧ d.sW ≠ d.sNxt ∧ d.sW ≠ d.sWb ∧
      d.sW ≠ d.sP0 ∧ d.sW ≠ d.sP1)
    (link tbl skipVal sz : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hiSz : Nat) (hlim : hiSz < USize.size)
    (hsW : d.sW.toNat * 8 + 7 < hiSz) (hsPrev : d.sPrev.toNat * 8 + 7 < hiSz)
    (hsVis : d.sVis.toNat * 8 + 7 < hiSz) (hsNxt : d.sNxt.toNat * 8 + 7 < hiSz)
    (hsWb : d.sWb.toNat * 8 + 7 < hiSz) (hsP0 : d.sP0.toNat * 8 + 7 < hiSz)
    (hsP1 : d.sP1.toNat * 8 + 7 < hiSz)
    (hi : ByteArray) (hhiSz : hi.size = hiSz)
    (vis0 : UInt64)
    (hvis0Get : Frame.get hi d.sVis (by unfold Frame.SlotOk; rw [hhiSz]; exact hsVis)
      (by rw [hhiSz]; exact hlim) = vis0)
    (fuel : UInt32) (steps : Nat) (hstepBound : steps + fuel.toNat ≤ 65536)
    (w prev vis : UInt64) (hvisEq : vis = vis0 + UInt64.ofNat steps)
    (hStart : steps = 0 → w ≠ d.sent) :
    IndLink32U8D2HiSpec d link tbl skipVal mem hsz hiSz hlim
      hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi hhiSz vis0 fuel w prev vis
      (indLink32U8D2HiFast d link tbl skipVal sz mem hsz hszEq hiSz hlim
        hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi hhiSz fuel w prev vis)
      (indLink32U8D2HiFast_size d link tbl skipVal sz mem hsz hszEq hiSz hlim
        hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi hhiSz fuel w prev vis) := by
  have hUnf := indLink32U8D2HiFast.eq_1 d link tbl skipVal sz mem hsz hszEq hiSz hlim
    hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi hhiSz fuel w prev vis
  unfold IndLink32U8D2HiSpec; dsimp only
  by_cases h0 : (fuel == 0) = true
  · simp only [dite_eq_left h0] at hUnf
    have hf : fuel.toNat = 0 := congrArg UInt32.toNat (beq_iff_eq.mp h0)
    simp only [hUnf, hvis0Get, hf]; exact ⟨fun _ => ⟨trivial, rfl⟩, fun h => absurd rfl h⟩
  · simp only [dite_eq_right h0] at hUnf
    have hfEq : fuel.toNat = (fuel - 1).toNat + 1 := ind_u32_sub1_eq h0
    by_cases hsent : (w == d.sent) = true
    · simp only [ite_eq_left hsent] at hUnf
      simp only [hUnf, indSetSz_get_self, indSetSz_get_other hWNe.2.1.symm (hs2 := hsW),
        indSetSz_get_other hWNe.1.symm (hs2 := hsW)]
      have hpos : 1 ≤ steps := by
        cases steps with
        | zero => exact absurd (beq_iff_eq.mp hsent) (hStart rfl)
        | succ _ => omega
      have hvisNe : vis ≠ vis0 := hvisEq ▸ ind_vis_add_ne hpos (by omega)
      have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
          fuel.toNat w prev vis = some ⟨true, w, prev, vis, 0, 0, 0, 0, 0, 0, 0⟩ := by
        rw [hfEq]; conv => lhs; unfold indLink32U8Core
        simp only [Bool.true_and, hsent, ↓reduceIte]
      rw [hcore]; refine ⟨fun h => absurd h hvisNe, fun _ => ?_⟩
      simp only [hsent, ↓reduceIte, and_self]
    · simp only [ite_eq_right hsent] at hUnf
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
          by_cases hsk : (bv == skipVal) = true
          · rw [ite_eq_left hsk] at hUnf
            simp only [hUnf, indSetSz_get_self,
              indSetSz_get_other hVisNe.2.2.2.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.2.2.1.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.2.1.symm (hs2 := hsVis),
              indSetSz_get_other hVisNe.1.symm (hs2 := hsVis),
              indSetSz_get_other hWNe.2.2.2.2.2.symm (hs2 := hsW),
              indSetSz_get_other hWNe.2.2.2.2.1.symm (hs2 := hsW),
              indSetSz_get_other hWNe.2.2.2.1.symm (hs2 := hsW),
              indSetSz_get_other hWNe.2.2.1.symm (hs2 := hsW),
              indSetSz_get_other hWNe.2.1.symm (hs2 := hsW),
              indSetSz_get_other hWNe.1.symm (hs2 := hsW)]
            have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
                fuel.toNat w prev vis =
                some ⟨false, w, prev, vis + 1, nxt, wb, p0, p1, bv, 0, 0⟩ := by
              rw [hfEq]; conv => lhs; unfold indLink32U8Core
              simp only [Bool.true_and, hsent, Bool.false_eq_true, ↓reduceIte]
              rw [dite_eq_left (hszEq ▸ h0a), dite_eq_left (hszEq ▸ h1a), ite_eq_left hsk]
            rw [hcore]; refine ⟨fun h => absurd h hvis1Ne, fun _ => ?_⟩
            exact ⟨(Bool.eq_false_iff.mpr hsent).symm, rfl⟩
          · rw [ite_eq_right hsk] at hUnf
            let pv := tbl + bv
            by_cases h2a : indAddr1Ok sz pv = true
            · rw [dite_eq_left h2a] at hUnf
              let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h2a))
              have h2a' : indAddr1Ok mem.size.toUInt64 pv = true := by rw [← hszEq]; exact h2a
              by_cases hne : (bvv != d.imm) = true
              · rw [ite_eq_left hne] at hUnf
                simp only [hUnf, indSetSz_get_self,
                  indSetSz_get_other hVisNe.2.2.2.symm (hs2 := hsVis),
                  indSetSz_get_other hVisNe.2.2.1.symm (hs2 := hsVis),
                  indSetSz_get_other hVisNe.2.1.symm (hs2 := hsVis),
                  indSetSz_get_other hVisNe.1.symm (hs2 := hsVis),
                  indSetSz_get_other hWNe.2.2.2.2.2.symm (hs2 := hsW),
                  indSetSz_get_other hWNe.2.2.2.2.1.symm (hs2 := hsW),
                  indSetSz_get_other hWNe.2.2.2.1.symm (hs2 := hsW),
                  indSetSz_get_other hWNe.2.2.1.symm (hs2 := hsW),
                  indSetSz_get_other hWNe.2.1.symm (hs2 := hsW),
                  indSetSz_get_other hWNe.1.symm (hs2 := hsW)]
                have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem
                    hsz fuel.toNat w prev vis =
                    some ⟨false, w, prev, vis + 1, nxt, wb, p0, p1, bv, pv, bvv⟩ := by
                  rw [hfEq]; conv => lhs; unfold indLink32U8Core
                  simp only [Bool.true_and, hsent, Bool.false_eq_true, ↓reduceIte]
                  rw [dite_eq_left (hszEq ▸ h0a), dite_eq_left (hszEq ▸ h1a), ite_eq_right hsk,
                    dite_eq_left h2a', ite_eq_left hne]
                rw [hcore]; refine ⟨fun h => absurd h hvis1Ne, fun _ => ?_⟩
                exact ⟨(Bool.eq_false_iff.mpr hsent).symm, rfl⟩
              · rw [ite_eq_right hne] at hUnf
                have hrec := indLink32U8D2HiFast_spec d hVisNe hWNe link tbl skipVal sz mem hsz
                  hszEq hiSz hlim hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi hhiSz vis0 hvis0Get
                  (fuel - 1) (steps + 1) (by omega) nxt w (vis + 1) hvis1Eq (fun h => by omega)
                have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem
                    hsz fuel.toNat w prev vis =
                    indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
                      (fuel - 1).toNat nxt w (vis + 1) := by
                  rw [hfEq]; conv => lhs; unfold indLink32U8Core
                  simp only [Bool.true_and, hsent, Bool.false_eq_true, ↓reduceIte]
                  rw [dite_eq_left (hszEq ▸ h0a), dite_eq_left (hszEq ▸ h1a), ite_eq_right hsk,
                    dite_eq_left h2a', ite_eq_right hne]
                unfold IndLink32U8D2HiSpec at hrec; simp only [hUnf, hcore]; exact hrec
            · rw [dite_eq_right h2a] at hUnf
              have h2a' : ¬ indAddr1Ok mem.size.toUInt64 pv = true := by rw [← hszEq]; exact h2a
              have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem
                  hsz fuel.toNat w prev vis = none := by
                rw [hfEq]; conv => lhs; unfold indLink32U8Core
                simp only [Bool.true_and, hsent, Bool.false_eq_true, ↓reduceIte]
                rw [dite_eq_left (hszEq ▸ h0a), dite_eq_left (hszEq ▸ h1a), ite_eq_right hsk,
                  dite_eq_right h2a']
              simp only [hUnf, hvis0Get, hcore]
              exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h⟩
        · rw [dite_eq_right h1a] at hUnf
          have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
              fuel.toNat w prev vis = none := by
            rw [hfEq]; conv => lhs; unfold indLink32U8Core
            simp only [Bool.true_and, hsent, Bool.false_eq_true, ↓reduceIte]
            rw [dite_eq_left (hszEq ▸ h0a), dite_eq_right (hszEq ▸ h1a)]
          simp only [hUnf, hvis0Get, hcore]
          exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h⟩
      · rw [dite_eq_right h0a] at hUnf
        have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent (some skipVal) mem hsz
            fuel.toNat w prev vis = none := by
          rw [hfEq]; conv => lhs; unfold indLink32U8Core
          simp only [Bool.true_and, hsent, Bool.false_eq_true, ↓reduceIte]
          rw [dite_eq_right (hszEq ▸ h0a)]
        simp only [hUnf, hvis0Get, hcore]
        exact ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd rfl h⟩
termination_by fuel.toNat
decreasing_by have := ind_u32_sub1_eq h0; omega

@[inline] def execIndU32U8HiCPS {α : Type} (d : @& IndU32U8Desc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndU32U8Hi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndU32U8Hi d hi mem hhi = .fallback hi' mem' → α) : α :=
  if hsz : mem.size < USize.size then
    withIndSlotU hi hhi d.sIdx
      (fun h => kFail hi mem (by unfold execIndU32U8Hi; simp only [hsz, h, ↓reduceDIte]))
      fun i0 hsIdx hi0 =>
    withIndSlotU hi hhi d.sLim
      (fun h => kFail hi mem (by unfold execIndU32U8Hi; simp only [hsz, hsIdx, h, ↓reduceDIte]))
      fun lim hsLim hlim =>
    withIndSlotU hi hhi d.sArr (fun h => kFail hi mem (by
        unfold execIndU32U8Hi; simp only [hsz, hsIdx, hsLim, h, ↓reduceDIte])) fun arr hsArr harr =>
    withIndSlotU hi hhi d.sTbl (fun h => kFail hi mem (by
        unfold execIndU32U8Hi; simp only [hsz, hsIdx, hsLim, hsArr, h, ↓reduceDIte]))
      fun tbl hsTbl htbl =>
    if hsCandU : indSlotByteOkU hi.usize d.sCand.toUSize then
      have hsCand : d.sCand.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsCandU
      let runWithOff (off : UInt64)
          (hoff : (d.sOff? = none ∧ off = 0) ∨
            (∃ (sO : Slot) (hO : sO.toNat * 8 + 7 < hi.size),
              d.sOff? = some sO ∧ off = Frame.get hi sO hO hhi)) : α :=
        let failA (hN : indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm
            mem hsz i0 = none) : α :=
          kFail hi mem (by
            unfold execIndU32U8Hi
            rcases hoff with ⟨hso, rfl⟩ | ⟨sO, hO, hso, rfl⟩
            · simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, ← hi0, ← hlim,
                ← harr, ← htbl, hso] at hN ⊢; rw [hN]
            · simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, ← hi0, ← hlim,
                ← harr, ← htbl, hso, hO] at hN ⊢; rw [hN])
        let finishA (found : Bool) (iF candF vF : UInt64)
            (hO' : indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm
              mem hsz i0 = some (found, iF, candF, vF)) : α :=
          match hsv : d.sVal? with
          | none =>
            let r1 := indSetSz hi.size hhi hi rfl d.sIdx iF hsIdx
            let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sCand candF hsCand
            let ex := if found then d.foundOff else d.exitOff
            kOk (USize.ofNat ex) r2.1 mem ⟨ex, rfl, by
              unfold execIndU32U8Hi
              rcases hoff with ⟨hso, rfl⟩ | ⟨sO, hO, hso, rfl⟩
              · simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, ← hi0, ← hlim,
                  ← harr, ← htbl, hso] at hO' ⊢; rw [hO']; dsimp only; rw [hsv]
              · simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, ← hi0, ← hlim,
                  ← harr, ← htbl, hso, hO] at hO' ⊢; rw [hO']; dsimp only; rw [hsv]⟩
          | some sV =>
            if hsVU : indSlotByteOkU hi.usize sV.toUSize then
              have hsV : sV.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsVU
              let r1 := indSetSz hi.size hhi hi rfl d.sIdx iF hsIdx
              let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sCand candF hsCand
              let r3 := indSetSz hi.size hhi r2.1 r2.2 sV vF hsV
              let ex := if found then d.foundOff else d.exitOff
              kOk (USize.ofNat ex) r3.1 mem ⟨ex, rfl, by
                unfold execIndU32U8Hi
                rcases hoff with ⟨hso, rfl⟩ | ⟨sO, hO, hso, rfl⟩
                · simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, ← hi0, ← hlim,
                    ← harr, ← htbl, hso] at hO' ⊢
                  rw [hO']; dsimp only; rw [hsv]; dsimp only; rw [dite_eq_left hsV]
                · simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, ← hi0, ← hlim,
                    ← harr, ← htbl, hso, hO] at hO' ⊢
                  rw [hO']; dsimp only; rw [hsv]; dsimp only; rw [dite_eq_left hsV]⟩
            else kFail hi mem (by
              have hnv : ¬ sV.toNat * 8 + 7 < hi.size :=
                fun h => hsVU ((indSlotByteOkU_iff hhi).mpr h)
              unfold execIndU32U8Hi
              rcases hoff with ⟨hso, rfl⟩ | ⟨sO, hO, hso, rfl⟩
              · simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, ← hi0, ← hlim,
                  ← harr, ← htbl, hso] at hO' ⊢
                rw [hO']; dsimp only; rw [hsv]; dsimp only; exact dite_eq_right hnv
              · simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, ← hi0, ← hlim,
                  ← harr, ← htbl, hso, hO] at hO' ⊢
                rw [hO']; dsimp only; rw [hsv]; dsimp only; exact dite_eq_right hnv)
        if hfast : i0 < lim && lim < 0xffffffffffffffff then
          have ⟨hlti, hlimMax⟩ : i0 < lim ∧ lim < 0xffffffffffffffff := by
            simpa [Bool.and_eq_true, decide_eq_true_eq] using hfast
          let szU64 := mem.usize.toUInt64
          have hszEq := ind_usize_toUInt64 hsz
          let iF := indU32U8IdxFast d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm
            szU64 mem hsz hszEq i0
          have hsp := indU32U8IdxFast_spec d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm
            szU64 mem hsz hszEq i0 hlti hlimMax
          if hlt : iF < lim then
            let a4 := indU32Addr arr (if d.sOff?.isSome then off + iF else iF)
            have h4 := hsp.1 hlt
            let candF := ld4 mem a4.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz
            have h1 := hsp.2.1 hlt h4
            let vF := ld1 mem (tbl + candF).toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
            finishA true iF candF vF (hsp.2.2.1 hlt h4 h1)
          else if heq : iF == lim then
            have hlimEq : iF = lim := beq_iff_eq.mp heq
            let a4 := indU32Addr arr (if d.sOff?.isSome then off + (lim - 1) else lim - 1)
            have h4 := hsp.2.2.2.1 hlimEq
            let candF := ld4 mem a4.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz
            have h1 := hsp.2.2.2.2.1 hlimEq h4
            let vF := ld1 mem (tbl + candF).toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
            finishA false lim candF vF (hsp.2.2.2.2.2.1 hlimEq h4 h1)
          else failA (hsp.2.2.2.2.2.2 hlt (fun h => heq (beq_iff_eq.mpr h)))
        else
          match hm : indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm
              mem hsz i0 with
          | none => failA hm
          | some (found, iF, candF, vF) => finishA found iF candF vF hm
      match hso : d.sOff? with
      | none => runWithOff 0 (Or.inl ⟨hso, rfl⟩)
      | some sO =>
        withIndSlotU hi hhi sO
          (fun h => kFail hi mem (by
            unfold execIndU32U8Hi
            simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hsCand, ↓reduceDIte, hso, h]))
          fun off hO hv => runWithOff off (Or.inr ⟨sO, hO, hso, hv⟩)
    else kFail hi mem (by
      have hn : ¬ d.sCand.toNat * 8 + 7 < hi.size :=
        fun h => hsCandU ((indSlotByteOkU_iff hhi).mpr h)
      unfold execIndU32U8Hi; simp only [hsz, hsIdx, hsLim, hsArr, hsTbl, hn, ↓reduceDIte])
  else kFail hi mem (by unfold execIndU32U8Hi; simp only [hsz, ↓reduceDIte])

@[noinline] private def indI32AbsScanCoreCold (vb : UInt64) (hasUnit : Bool) (unitVal : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (p0 lit320 : UInt64) :
    Option (IndAbsExit × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hsz 65536 p0 lit320

@[inline] def execIndI32AbsScanHiCPS {α : Type} (d : @& IndI32AbsScanDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndI32AbsScanHi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndI32AbsScanHi d hi mem hhi = .fallback hi' mem' → α) :
    α :=
  if hsz : mem.size < USize.size then
    withIndSlotU hi hhi d.sP
      (fun h => kFail hi mem (by unfold execIndI32AbsScanHi; simp only [hsz, h, ↓reduceDIte]))
      fun p0 hsP hp0 =>
    withIndSlotU hi hhi d.sVb
      (fun h => kFail hi mem (by unfold execIndI32AbsScanHi; simp only [hsz, hsP, h, ↓reduceDIte]))
      fun vb hsVb hvb =>
    withIndSlotU hi hhi d.sLit32
      (fun h => kFail hi mem (by
        unfold execIndI32AbsScanHi; simp only [hsz, hsP, hsVb, h, ↓reduceDIte]))
      fun lit320 hsL32 hlit320 =>
    if hsLitU : indSlotByteOkU hi.usize d.sLit.toUSize then
      if hsSignU : indSlotByteOkU hi.usize d.sSign.toUSize then
        if hsIdxU : indSlotByteOkU hi.usize d.sIdx.toUSize then
          if hsValOutU : indSlotByteOkU hi.usize d.sValOut.toUSize then
            have hsLit : d.sLit.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsLitU
            have hsSign : d.sSign.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsSignU
            have hsIdx : d.sIdx.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsIdxU
            have hsValOut : d.sValOut.toNat * 8 + 7 < hi.size :=
              (indSlotByteOkU_iff hhi).mp hsValOutU
            let runAbs (hasUnit : Bool) (unitVal : UInt64)
                (huEq : (d.sUnit? = none ∧ hasUnit = false) ∨
                  (∃ (sU : Slot) (hU : sU.toNat * 8 + 7 < hi.size),
                    d.sUnit? = some sU ∧ hasUnit = true ∧
                    unitVal = Frame.get hi sU hU hhi)) : α :=
              let failAbs (hN : indI32AbsScanCore vb (if hasUnit then some unitVal else none)
                  mem hsz 65536 p0 lit320 = none) : α :=
                kFail hi mem (by
                  unfold execIndI32AbsScanHi
                  rcases huEq with ⟨hsu, rfl⟩ | ⟨sU, hU, hsu, rfl, rfl⟩
                  · simp only [hsz, hsP, hsVb, hsL32, hsLit, hsSign, hsIdx, hsValOut, ↓reduceDIte,
                      ← hp0, ← hvb, ← hlit320, hsu, Bool.false_eq_true, ↓reduceIte] at hN ⊢
                    rw [hN]
                  · simp only [hsz, hsP, hsVb, hsL32, hsLit, hsSign, hsIdx, hsValOut, ↓reduceDIte,
                      ← hp0, ← hvb, ← hlit320, hsu, hU, ↓reduceIte] at hN ⊢
                    rw [hN])
              let finishAbs (ex : IndAbsExit) (pF lit32F litF signF idxF valOutF : UInt64)
                  (hO : indI32AbsScanCore vb (if hasUnit then some unitVal else none) mem hsz
                    65536 p0 lit320 = some (ex, pF, lit32F, litF, signF, idxF, valOutF)) : α :=
                let r1 := indSetSz hi.size hhi hi rfl d.sLit32 lit32F hsL32
                let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sLit litF hsLit
                let r3 := indSetSz hi.size hhi r2.1 r2.2 d.sSign signF hsSign
                let r4 := indSetSz hi.size hhi r3.1 r3.2 d.sIdx idxF hsIdx
                let r5 := indSetSz hi.size hhi r4.1 r4.2 d.sValOut valOutF hsValOut
                let r6 := indSetSz hi.size hhi r5.1 r5.2 d.sP pF hsP
                have hBase : execIndI32AbsScanHi d hi mem hhi =
                    match ex with
                    | .nonNeg => .ok d.nonNegOff r6.1 mem
                    | .zero =>
                      .ok d.zeroOff (indSetSz hi.size hhi r6.1 r6.2 d.sLit32 lit32F hsL32).1 mem
                    | .fail =>
                      .ok d.failOff
                        (indSetSz hi.size hhi r6.1 r6.2 d.sLit32 lit32F hsL32).1 mem := by
                  unfold execIndI32AbsScanHi
                  rcases huEq with ⟨hsu, rfl⟩ | ⟨sU, hU, hsu, rfl, rfl⟩
                  · simp only [hsz, hsP, hsVb, hsL32, hsLit, hsSign, hsIdx, hsValOut, ↓reduceDIte,
                      ← hp0, ← hvb, ← hlit320, hsu, Bool.false_eq_true, ↓reduceIte] at hO ⊢
                    rw [hO]; dsimp only; cases ex <;> rfl
                  · simp only [hsz, hsP, hsVb, hsL32, hsLit, hsSign, hsIdx, hsValOut, ↓reduceDIte,
                      ← hp0, ← hvb, ← hlit320, hsu, hU, ↓reduceIte] at hO ⊢
                    rw [hO]; dsimp only; cases ex <;> rfl
                match ex with
                | .nonNeg => kOk (USize.ofNat d.nonNegOff) r6.1 mem ⟨d.nonNegOff, rfl, hBase⟩
                | .zero =>
                  let r7 := indSetSz hi.size hhi r6.1 r6.2 d.sLit32 lit32F hsL32
                  kOk (USize.ofNat d.zeroOff) r7.1 mem ⟨d.zeroOff, rfl, hBase⟩
                | .fail =>
                  let r7 := indSetSz hi.size hhi r6.1 r6.2 d.sLit32 lit32F hsL32
                  kOk (USize.ofNat d.failOff) r7.1 mem ⟨d.failOff, rfl, hBase⟩
              if hpMax : p0 < 0xfffffffffff00000 then
                let szU64 := mem.usize.toUInt64
                have hszEq := ind_usize_toUInt64 hsz
                let pF := indI32AbsScanPtrFast vb szU64 hasUnit unitVal mem hsz hszEq 65536
                  p0 lit320
                have hsp := indI32AbsScanPtrFast_spec vb szU64 hasUnit unitVal mem hsz hszEq
                  65536 p0 lit320 p0 lit320 (UInt64.le_refl p0) (by
                    have : p0.toNat < 0xfffffffffff00000 := hpMax
                    have h65 : (65536 : UInt32).toNat = 65536 := rfl; omega)
                  (fun _ => rfl) (fun h => absurd rfl h) (fun h => absurd rfl h)
                if hfail : pF == 0xffffffffffffffff then
                  failAbs (hsp.1 (beq_iff_eq.mp hfail))
                else
                  have hneF : pF ≠ 0xffffffffffffffff := fun h => hfail (beq_iff_eq.mpr h)
                  have h4F := hsp.2.1 hneF
                  let lit32F := if hpeq : pF == p0 then lit320
                    else ld4 mem pF.toUSize
                      (indAddr4Ok_lt hsz (hszEq ▸ h4F (by simpa using hpeq))) hsz
                  let lit := indSext32 lit32F
                  let sign := indAshr63 lit
                  let idx := vb + ((lit ^^^ sign) - sign)
                  have h1F := hsp.2.2.1 hneF h4F
                  let raw := ld1 mem idx.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1F))
                  let valOut := (indSext8 raw ^^^ sign) - sign
                  let p1 := pF + 4
                  have hEq := hsp.2.2.2 hneF h4F h1F
                  if hneg : indIsNeg64 valOut then
                    if hu : hasUnit && unitVal == 0 - lit then
                      finishAbs .fail p1 (0 - lit) lit sign idx valOut (by
                        have h65 : (65536 : UInt32).toNat = 65536 := rfl
                        rw [h65] at hEq; rw [hEq, ite_eq_left hneg, ite_eq_left hu])
                    else
                      finishAbs .zero p1 0 lit sign idx valOut (by
                        have h65 : (65536 : UInt32).toNat = 65536 := rfl
                        rw [h65] at hEq; rw [hEq, ite_eq_left hneg, ite_eq_right hu])
                  else
                    finishAbs .nonNeg p1 lit32F lit sign idx valOut (by
                      have h65 : (65536 : UInt32).toNat = 65536 := rfl
                      rw [h65] at hEq; rw [hEq, ite_eq_right hneg])
              else
                match hm : indI32AbsScanCoreCold vb hasUnit unitVal mem hsz p0 lit320 with
                | none => failAbs hm
                | some (ex, pF, l32, l, s, ix, vo) => finishAbs ex pF l32 l s ix vo hm
            match hsu : d.sUnit? with
            | none => runAbs false 0 (Or.inl ⟨hsu, rfl⟩)
            | some sU =>
              withIndSlotU hi hhi sU
                (fun h => kFail hi mem (by
                  unfold execIndI32AbsScanHi
                  simp only [hsz, hsP, hsVb, hsL32, hsLit, hsSign, hsIdx, hsValOut, ↓reduceDIte,
                    hsu, h]))
                fun u hU hv => runAbs true u (Or.inr ⟨sU, hU, hsu, rfl, hv⟩)
          else kFail hi mem (by
            have hn : ¬ d.sValOut.toNat * 8 + 7 < hi.size :=
              fun h => hsValOutU ((indSlotByteOkU_iff hhi).mpr h)
            have hsLit := (indSlotByteOkU_iff hhi).mp hsLitU
            have hsSign := (indSlotByteOkU_iff hhi).mp hsSignU
            have hsIdx := (indSlotByteOkU_iff hhi).mp hsIdxU
            unfold execIndI32AbsScanHi
            simp only [hsz, hsP, hsVb, hsL32, hsLit, hsSign, hsIdx, hn, ↓reduceDIte])
        else kFail hi mem (by
          have hn : ¬ d.sIdx.toNat * 8 + 7 < hi.size :=
            fun h => hsIdxU ((indSlotByteOkU_iff hhi).mpr h)
          have hsLit := (indSlotByteOkU_iff hhi).mp hsLitU
          have hsSign := (indSlotByteOkU_iff hhi).mp hsSignU
          unfold execIndI32AbsScanHi
          simp only [hsz, hsP, hsVb, hsL32, hsLit, hsSign, hn, ↓reduceDIte])
      else kFail hi mem (by
        have hn : ¬ d.sSign.toNat * 8 + 7 < hi.size :=
          fun h => hsSignU ((indSlotByteOkU_iff hhi).mpr h)
        have hsLit := (indSlotByteOkU_iff hhi).mp hsLitU
        unfold execIndI32AbsScanHi
        simp only [hsz, hsP, hsVb, hsL32, hsLit, hn, ↓reduceDIte])
    else kFail hi mem (by
      have hn : ¬ d.sLit.toNat * 8 + 7 < hi.size :=
        fun h => hsLitU ((indSlotByteOkU_iff hhi).mpr h)
      unfold execIndI32AbsScanHi; simp only [hsz, hsP, hsVb, hsL32, hn, ↓reduceDIte])
  else kFail hi mem (by unfold execIndI32AbsScanHi; simp only [hsz, ↓reduceDIte])

@[inline] def execIndI32AbsClearHiCPS {α : Type} (d : @& IndI32AbsClearDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndI32AbsClearHi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndI32AbsClearHi d hi mem hhi = .fallback hi' mem' → α) :
    α :=
  if hsz : mem.size < USize.size then
    withIndSlotU hi hhi d.sP
      (fun h => kFail hi mem (by unfold execIndI32AbsClearHi; simp only [hsz, h, ↓reduceDIte]))
      fun p0 hsP hp0 =>
    withIndSlotU hi hhi d.sEnd
      (fun h => kFail hi mem (by unfold execIndI32AbsClearHi; simp only [hsz, hsP, h, ↓reduceDIte]))
      fun pEnd hsEnd hpEnd =>
    withIndSlotU hi hhi d.sVb
      (fun h => kFail hi mem (by
        unfold execIndI32AbsClearHi; simp only [hsz, hsP, hsEnd, h, ↓reduceDIte]))
      fun vb hsVb hvb =>
    let szU64 := mem.usize.toUInt64
    have hszEq : szU64 = mem.size.toUInt64 := ind_usize_toUInt64 hsz
    if hord : p0 < pEnd && pEnd ≤ szU64 && ((pEnd - p0) &&& 3) == 0 then
      have hord' : (p0 < pEnd && pEnd ≤ mem.size.toUInt64 && ((pEnd - p0) &&& 3) == 0) = true :=
        hszEq ▸ hord
      have hparts : p0 < pEnd ∧ pEnd.toNat ≤ mem.size ∧ (pEnd.toNat - p0.toNat) % 4 = 0 := by
        have husz : USize.size ≤ 2 ^ 64 := USize.size_le
        have hszNat : mem.size.toUInt64.toNat = mem.size := by
          rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hord'
        have hlt : p0 < pEnd := hord'.1.1
        have hle : p0 ≤ pEnd := UInt64.le_of_lt hlt
        have hend : pEnd.toNat ≤ mem.size := by
          have : pEnd.toNat ≤ mem.size.toUInt64.toNat := hord'.1.2; omega
        have hsub : (pEnd - p0).toNat = pEnd.toNat - p0.toNat := UInt64.toNat_sub_of_le pEnd p0 hle
        have hm4 : (pEnd.toNat - p0.toNat) % 4 = 0 := by
          have heq := congrArg UInt64.toNat hord'.2
          rw [UInt64.toNat_and, hsub] at heq
          change ((pEnd.toNat - p0.toNat) &&& (2 ^ 2 - 1)) = 0 at heq
          rwa [Nat.and_two_pow_sub_one_eq_mod] at heq
        exact ⟨hlt, hend, hm4⟩
      if hchk : indAbsClearCheck p0 pEnd vb mem hsz hparts.2.1 p0 hparts.2.2 then
        let mem' := indAbsClearExec pEnd vb p0 mem hsz hparts.2.1 hparts.2.2
          (indAbsClearSafe_init p0 pEnd vb mem hsz hparts.2.1 hparts.2.2 hchk)
        let hi' := Frame.set hi d.sP pEnd hsP hhi
        kOk (USize.ofNat d.exitOff) hi' mem' ⟨d.exitOff, rfl, by
          unfold execIndI32AbsClearHi
          simp only [hsz, hsP, hsEnd, hsVb, ↓reduceDIte, ← hp0, ← hpEnd, ← hvb, hord']
          exact dite_eq_left hchk⟩
      else kFail hi mem (by
        unfold execIndI32AbsClearHi
        simp only [hsz, hsP, hsEnd, hsVb, ↓reduceDIte, ← hp0, ← hpEnd, ← hvb, hord']
        exact dite_eq_right hchk)
    else kFail hi mem (by
      have hno : ¬ (p0 < pEnd && pEnd ≤ mem.size.toUInt64 && ((pEnd - p0) &&& 3) == 0) = true :=
        hszEq ▸ hord
      unfold execIndI32AbsClearHi
      simp only [hsz, hsP, hsEnd, hsVb, ↓reduceDIte, ← hp0, ← hpEnd, ← hvb]
      exact dite_eq_right hno)
  else kFail hi mem (by unfold execIndI32AbsClearHi; simp only [hsz, ↓reduceDIte])

@[inline] def execIndU32U32CountHiCPS {α : Type} (d : @& IndU32U32CountDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndU32U32CountHi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndU32U32CountHi d hi mem hhi = .fallback hi' mem' → α) :
    α :=
  if hsz : mem.size < USize.size then
    withIndSlotU hi hhi d.sIdx (fun h => kFail hi mem (by
        unfold execIndU32U32CountHi; simp only [hsz, h, ↓reduceDIte])) fun i0 hsIdx hi0 =>
    withIndSlotU hi hhi d.sLim (fun h => kFail hi mem (by
        unfold execIndU32U32CountHi; simp only [hsz, hsIdx, h, ↓reduceDIte])) fun lim hsLim hlim =>
    withIndSlotU hi hhi d.sBase1 (fun h => kFail hi mem (by
        unfold execIndU32U32CountHi; simp only [hsz, hsIdx, hsLim, h, ↓reduceDIte]))
      fun b1 hsB1 hb1 =>
    withIndSlotU hi hhi d.sOff1 (fun h => kFail hi mem (by
        unfold execIndU32U32CountHi; simp only [hsz, hsIdx, hsLim, hsB1, h, ↓reduceDIte]))
      fun o1 hsO1 ho1 =>
    withIndSlotU hi hhi d.sBound (fun h => kFail hi mem (by
        unfold execIndU32U32CountHi; simp only [hsz, hsIdx, hsLim, hsB1, hsO1, h, ↓reduceDIte]))
      fun bnd hsBnd hbnd =>
    withIndSlotU hi hhi d.sBase2 (fun h => kFail hi mem (by
        unfold execIndU32U32CountHi
        simp only [hsz, hsIdx, hsLim, hsB1, hsO1, hsBnd, h, ↓reduceDIte])) fun b2 hsB2 hb2 =>
    withIndSlotU hi hhi d.sOff2 (fun h => kFail hi mem (by
        unfold execIndU32U32CountHi
        simp only [hsz, hsIdx, hsLim, hsB1, hsO1, hsBnd, hsB2, h, ↓reduceDIte])) fun o2 hsO2 ho2 =>
    withIndSlotU hi hhi d.sAcc (fun h => kFail hi mem (by
        unfold execIndU32U32CountHi
        simp only [hsz, hsIdx, hsLim, hsB1, hsO1, hsBnd, hsB2, hsO2, h, ↓reduceDIte]))
      fun acc0 hsAcc hacc =>
    if hdisj : d.sIdx != d.sAcc then
      have hneS : d.sIdx ≠ d.sAcc := bne_iff_ne.mp hdisj
      let szU64 := mem.usize.toUInt64
      have hszEq := ind_usize_toUInt64 hsz
      let hi' := indU32U32CountHiFast d.sIdx d.sAcc b1 o1 bnd b2 o2 d.imm d.maskAcc lim szU64
        mem hsz hszEq hi.size hhi hsIdx hsAcc hi rfl i0 acc0
      have hsz' := indU32U32CountHiFast_size d.sIdx d.sAcc b1 o1 bnd b2 o2 d.imm d.maskAcc lim szU64
        mem hsz hszEq hi.size hhi hsIdx hsAcc hi rfl i0 acc0
      have hsp := indU32U32CountHiFast_spec d.sIdx d.sAcc hneS b1 o1 bnd b2 o2 d.imm d.maskAcc lim
        szU64 mem hsz hszEq hi.size hhi hsIdx hsAcc hi rfl i0 i0 acc0 hi0.symm (UInt64.le_refl i0)
      let iF := Frame.get hi' d.sIdx (by unfold Frame.SlotOk; rw [hsz']; exact hsIdx)
        (by rw [hsz']; exact hhi)
      if hsame : iF == i0 then
        kFail hi' mem (by
          have ⟨hhiEq, hN⟩ := hsp.1 (beq_iff_eq.mp hsame)
          dsimp only [hi']; rw [hhiEq]; unfold execIndU32U32CountHi
          simp only [hsz, hsIdx, hsLim, hsB1, hsO1, hsBnd, hsB2, hsO2, hsAcc, ↓reduceDIte,
            ← hi0, ← hlim, ← hb1, ← ho1, ← hbnd, ← hb2, ← ho2, ← hacc, hN])
      else
        have hneF : iF ≠ i0 := fun h => hsame (beq_iff_eq.mpr h)
        have h1 := hsp.2.1 hneF
        let c := ld4 mem (indU32Addr b1 (o1 + (iF - 1))).toUSize
          (indAddr4Ok_lt hsz (hszEq ▸ h1)) hsz
        let ex := if c < bnd then d.exitHitOff else d.exitSkipOff
        kOk (USize.ofNat ex) hi' mem ⟨ex, rfl, by
          have hm := hsp.2.2 hneF h1
          unfold execIndU32U32CountHi
          simp only [hsz, hsIdx, hsLim, hsB1, hsO1, hsBnd, hsB2, hsO2, hsAcc, ↓reduceDIte,
            ← hi0, ← hlim, ← hb1, ← ho1, ← hbnd, ← hb2, ← ho2, ← hacc]
          cases hcore : indU32U32CountCore b1 o1 bnd b2 o2 d.imm d.maskAcc lim mem hsz i0 acc0 with
          | none => simp only [hcore] at hm
          | some val =>
            rcases val with ⟨hitC, iC, accC⟩
            simp only [hcore] at hm
            rcases hm with ⟨hHitEq, hHiEq⟩
            have hHit' : hitC = decide (c < bnd) := hHitEq
            have hEx : (if hitC then d.exitHitOff else d.exitSkipOff) = ex := by
              rw [hHit']; dsimp only [ex]
              by_cases hc : c < bnd <;> simp [hc]
            have hOkEq : ∀ {a b : Nat} {x y : ByteArray}, a = b → x = y →
                KernelLinOut.ok a x mem = KernelLinOut.ok b y mem := by
              intro _ _ _ _ h1 h2; rw [h1, h2]
            exact hOkEq hEx hHiEq.symm⟩
    else
      match hm : indU32U32CountCore b1 o1 bnd b2 o2 d.imm d.maskAcc lim mem hsz i0 acc0 with
      | none => kFail hi mem (by
        unfold execIndU32U32CountHi
        simp only [hsz, hsIdx, hsLim, hsB1, hsO1, hsBnd, hsB2, hsO2, hsAcc, ↓reduceDIte,
          ← hi0, ← hlim, ← hb1, ← ho1, ← hbnd, ← hb2, ← ho2, ← hacc, hm])
      | some (hit, iF, accF) =>
        let r1 := indSetSz hi.size hhi hi rfl d.sIdx iF hsIdx
        let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sAcc accF hsAcc
        let ex := if hit then d.exitHitOff else d.exitSkipOff
        kOk (USize.ofNat ex) r2.1 mem ⟨ex, rfl, by
          unfold execIndU32U32CountHi
          simp only [hsz, hsIdx, hsLim, hsB1, hsO1, hsBnd, hsB2, hsO2, hsAcc, ↓reduceDIte,
            ← hi0, ← hlim, ← hb1, ← ho1, ← hbnd, ← hb2, ← ho2, ← hacc, hm]; rfl⟩
  else kFail hi mem (by unfold execIndU32U32CountHi; simp only [hsz, ↓reduceDIte])

@[noinline] private def execIndLink32U8HiOut (d : @& IndLink32U8Desc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  execIndLink32U8Hi d hi mem hhi

@[inline] private def execIndLink32U8ColdCPS {α : Type} (d : @& IndLink32U8Desc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndLink32U8Hi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndLink32U8Hi d hi mem hhi = .fallback hi' mem' → α) :
    α :=
  match hm : execIndLink32U8HiOut d hi mem hhi with
  | .ok ex hi' mem' => kOk (USize.ofNat ex) hi' mem' ⟨ex, rfl, hm⟩
  | .fallback hi' mem' => kFail hi' mem' hm

private theorem execIndLink32U8ColdCPS_eq {α : Type} {d : IndLink32U8Desc}
    {hi mem : ByteArray} {hhi : hi.size < USize.size}
    {kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndLink32U8Hi d hi mem hhi = .ok ex hi' mem') → α}
    {kFail : (hi' mem' : ByteArray) → execIndLink32U8Hi d hi mem hhi = .fallback hi' mem' → α} :
    execIndLink32U8ColdCPS d hi mem hhi kOk kFail =
      indLinOutDispatch (execIndLink32U8Hi d hi mem hhi) kOk kFail := by
  unfold execIndLink32U8ColdCPS execIndLink32U8HiOut
  split
  · exact indLinOutDispatch_okEx kOk kFail _
  · exact indLinOutDispatch_fallback kOk kFail _

@[inline] def execIndLink32U8HiCPS {α : Type} (d : @& IndLink32U8Desc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndLink32U8Hi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndLink32U8Hi d hi mem hhi = .fallback hi' mem' → α) :
    α :=
  if hsz : mem.size < USize.size then
    withIndSlotU hi hhi d.sW
      (fun h => kFail hi mem (by unfold execIndLink32U8Hi; simp only [hsz, h, ↓reduceDIte]))
      fun w0 hsW hw0 =>
    withIndSlotU hi hhi d.sPrev
      (fun h => kFail hi mem (by unfold execIndLink32U8Hi; simp only [hsz, hsW, h, ↓reduceDIte]))
      fun prev0 hsPrev hprev0 =>
    withIndSlotU hi hhi d.sVis
      (fun h => kFail hi mem (by
        unfold execIndLink32U8Hi; simp only [hsz, hsW, hsPrev, h, ↓reduceDIte]))
      fun vis0 hsVis hvis0 =>
    withIndSlotU hi hhi d.sLink
      (fun h => kFail hi mem (by
        unfold execIndLink32U8Hi; simp only [hsz, hsW, hsPrev, hsVis, h, ↓reduceDIte]))
      fun link hsLink hlink =>
    withIndSlotU hi hhi d.sTbl
      (fun h => kFail hi mem (by
        unfold execIndLink32U8Hi; simp only [hsz, hsW, hsPrev, hsVis, hsLink, h, ↓reduceDIte]))
      fun tbl hsTbl htbl =>
    if hsNxtU : indSlotByteOkU hi.usize d.sNxt.toUSize then
      if hsWbU : indSlotByteOkU hi.usize d.sWb.toUSize then
        if hsP0U : indSlotByteOkU hi.usize d.sP0.toUSize then
          if hsP1U : indSlotByteOkU hi.usize d.sP1.toUSize then
            have hsNxt : d.sNxt.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsNxtU
            have hsWb : d.sWb.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsWbU
            have hsP0 : d.sP0.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsP0U
            have hsP1 : d.sP1.toNat * 8 + 7 < hi.size := (indSlotByteOkU_iff hhi).mp hsP1U
            let szU64 := mem.usize.toUInt64
            have hszEq := ind_usize_toUInt64 hsz
            let kColdLink (_ : Unit) : α := execIndLink32U8ColdCPS d hi mem hhi kOk kFail
            if htop : d.isTopTested then
              if hsent0 : w0 == d.sent then
                match hsk : d.sSkip? with
                | none =>
                  let r1 := indSetSz hi.size hhi hi rfl d.sW w0 hsW
                  let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sPrev prev0 hsPrev
                  let r3 := indSetSz hi.size hhi r2.1 r2.2 d.sVis vis0 hsVis
                  kOk (USize.ofNat d.endOff) r3.1 mem ⟨d.endOff, rfl, by
                    unfold execIndLink32U8Hi
                    simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0, hsP1,
                      ↓reduceDIte, ← hw0, ← hprev0, ← hvis0, ← hlink, ← htbl, hsk, htop]
                    have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent none mem hsz
                        65536 w0 prev0 vis0 =
                        some ⟨true, w0, prev0, vis0, 0, 0, 0, 0, 0, 0, 0⟩ := by
                      rw [show (65536 : Nat) = 65535 + 1 from rfl]; unfold indLink32U8Core
                      simp [hsent0]
                    rw [hcore]; simp; rfl⟩
                | some sSk =>
                  withIndSlotU hi hhi sSk
                    (fun h => kFail hi mem (by
                      unfold execIndLink32U8Hi
                      simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0, hsP1,
                        ↓reduceDIte, hsk, h]))
                    fun _ hSk _ =>
                    let r1 := indSetSz hi.size hhi hi rfl d.sW w0 hsW
                    let r2 := indSetSz hi.size hhi r1.1 r1.2 d.sPrev prev0 hsPrev
                    let r3 := indSetSz hi.size hhi r2.1 r2.2 d.sVis vis0 hsVis
                    kOk (USize.ofNat d.endOff) r3.1 mem ⟨d.endOff, rfl, by
                      unfold execIndLink32U8Hi
                      simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0, hsP1,
                        ↓reduceDIte, ← hw0, ← hprev0, ← hvis0, ← hlink, ← htbl, hsk, hSk, htop]
                      have hcore : indLink32U8Core true link tbl d.mask d.imm d.sent
                          (some (Frame.get hi sSk hSk hhi)) mem hsz 65536 w0 prev0 vis0 =
                          some ⟨true, w0, prev0, vis0, 0, 0, 0, 0, 0, 0, 0⟩ := by
                        rw [show (65536 : Nat) = 65535 + 1 from rfl]; unfold indLink32U8Core
                        simp [hsent0]
                      rw [hcore]; simp; rfl⟩
              else
                match hsk : d.sSkip? with
                | none => kColdLink ()
                | some sSk =>
                  withIndSlotU hi hhi sSk
                    (fun h => kFail hi mem (by
                      unfold execIndLink32U8Hi
                      simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0, hsP1,
                        ↓reduceDIte, hsk, h]))
                    fun sk hSk hskv =>
                  match hBv : d.sBv? with
                  | some _ => kColdLink ()
                  | none => match hPv : d.sPv? with
                    | some _ => kColdLink ()
                    | none => match hBvv : d.sBvv? with
                      | some _ => kColdLink ()
                      | none =>
                        if hdisj : d.sVis != d.sNxt && d.sVis != d.sWb && d.sVis != d.sP0 &&
                            d.sVis != d.sP1 && d.sW != d.sPrev && d.sW != d.sVis &&
                            d.sW != d.sNxt && d.sW != d.sWb && d.sW != d.sP0 && d.sW != d.sP1 then
                          have hVisNe : d.sVis ≠ d.sNxt ∧ d.sVis ≠ d.sWb ∧ d.sVis ≠ d.sP0 ∧
                              d.sVis ≠ d.sP1 := by
                            simp only [Bool.and_eq_true, bne_iff_ne] at hdisj
                            exact ⟨hdisj.1.1.1.1.1.1.1.1.1, hdisj.1.1.1.1.1.1.1.1.2,
                              hdisj.1.1.1.1.1.1.1.2, hdisj.1.1.1.1.1.1.2⟩
                          have hWNe : d.sW ≠ d.sPrev ∧ d.sW ≠ d.sVis ∧ d.sW ≠ d.sNxt ∧
                              d.sW ≠ d.sWb ∧ d.sW ≠ d.sP0 ∧ d.sW ≠ d.sP1 := by
                            simp only [Bool.and_eq_true, bne_iff_ne] at hdisj
                            exact ⟨hdisj.1.1.1.1.1.2, hdisj.1.1.1.1.2, hdisj.1.1.1.2,
                              hdisj.1.1.2, hdisj.1.2, hdisj.2⟩
                          let hi' := indLink32U8D2HiFast d link tbl sk szU64 mem hsz hszEq hi.size
                            hhi hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi rfl 65536 w0 prev0 vis0
                          have hsz' := indLink32U8D2HiFast_size d link tbl sk szU64 mem hsz hszEq
                            hi.size hhi hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi rfl 65536
                            w0 prev0 vis0
                          have hsp := indLink32U8D2HiFast_spec d hVisNe hWNe link tbl sk szU64 mem
                            hsz hszEq hi.size hhi hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hi rfl vis0
                            hvis0.symm 65536 0 (by decide) w0 prev0 vis0 (by simp)
                            (fun _ h => hsent0 (beq_iff_eq.mpr h))
                          if hsame : Frame.get hi' d.sVis
                              (by unfold Frame.SlotOk; rw [hsz']; exact hsVis)
                              (by rw [hsz']; exact hhi) == vis0 then
                            kFail hi' mem (by
                              have ⟨hhiEq, hN⟩ := hsp.1 (beq_iff_eq.mp hsame)
                              have h65 : (65536 : UInt32).toNat = 65536 := rfl
                              rw [h65] at hN; dsimp only [hi']; rw [hhiEq]
                              unfold execIndLink32U8Hi
                              simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0,
                                hsP1, ↓reduceDIte, ← hw0, ← hprev0, ← hvis0, ← hlink, ← htbl, hsk,
                                hSk, ← hskv, htop, hN])
                          else
                            have hneV : Frame.get hi' d.sVis
                                (by unfold Frame.SlotOk; rw [hsz']; exact hsVis)
                                (by rw [hsz']; exact hhi) ≠ vis0 :=
                              fun h => hsame (beq_iff_eq.mpr h)
                            let isEnd := Frame.get hi' d.sW
                              (by unfold Frame.SlotOk; rw [hsz']; exact hsW)
                              (by rw [hsz']; exact hhi) == d.sent
                            let ex := if isEnd then d.endOff else d.breakOff
                            kOk (USize.ofNat ex) hi' mem ⟨ex, rfl, by
                              have hm := hsp.2 hneV
                              have h65 : (65536 : UInt32).toNat = 65536 := rfl
                              rw [h65] at hm
                              unfold execIndLink32U8Hi
                              simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0,
                                hsP1, ↓reduceDIte, ← hw0, ← hprev0, ← hvis0, ← hlink, ← htbl, hsk,
                                hSk, ← hskv, htop]
                              cases hcore : indLink32U8Core true link tbl d.mask d.imm d.sent
                                  (some sk) mem hsz 65536 w0 prev0 vis0 with
                              | none => simp only [hcore] at hm
                              | some val =>
                                simp only [hcore] at hm
                                rcases hm with ⟨hEnd, hHi⟩
                                have hOkEq : ∀ {a b : Nat} {x y : ByteArray}, a = b → x = y →
                                    KernelLinOut.ok a x mem = KernelLinOut.ok b y mem := by
                                  intro _ _ _ _ h1 h2; rw [h1, h2]
                                by_cases hEndB : isEnd = true
                                · have hEx : d.endOff = ex := (ite_eq_left hEndB).symm
                                  dsimp only [isEnd] at hEndB; rw [hEndB] at hEnd
                                  simp only [hEnd, Bool.and_self, ↓reduceIte] at hHi ⊢
                                  exact hOkEq hEx hHi.symm
                                · have hEx : d.breakOff = ex := (ite_eq_right hEndB).symm
                                  have hEndF : isEnd = false := Bool.eq_false_iff.mpr hEndB
                                  dsimp only [isEnd] at hEndF; rw [hEndF] at hEnd
                                  simp only [hEnd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                                    at hHi ⊢
                                  have hOpt : (indSlotOptOk hi.size d.sBv? &&
                                      indSlotOptOk hi.size d.sPv? &&
                                      indSlotOptOk hi.size d.sBvv?) = true := by
                                    simp [hBv, hPv, hBvv, indSlotOptOk]
                                  rw [dite_eq_left hOpt]
                                  split
                                  · split
                                    · split
                                      · exact hOkEq hEx hHi.symm
                                      · next h => rw [hBv] at h; cases h
                                    · next h => rw [hPv] at h; cases h
                                  · next h => rw [hBvv] at h; cases h⟩
                        else kColdLink ()
            else
              have htopF : d.isTopTested = false := Bool.eq_false_iff.mpr htop
              match hsk : d.sSkip? with
              | some _ => kColdLink ()
              | none =>
                match hBv : d.sBv? with
                | none => kColdLink ()
                | some sBv => match hPv : d.sPv? with
                  | none => kColdLink ()
                  | some sPv => match hBvv : d.sBvv? with
                    | none => kColdLink ()
                    | some sBvv =>
                      if hOptU : indSlotByteOkU hi.usize sBv.toUSize &&
                          indSlotByteOkU hi.usize sPv.toUSize &&
                          indSlotByteOkU hi.usize sBvv.toUSize &&
                          d.sVis != d.sNxt && d.sVis != d.sWb && d.sVis != d.sP0 &&
                          d.sVis != d.sP1 && d.sVis != sBv && d.sVis != sPv && d.sVis != sBvv then
                        have hP : (sBv.toNat * 8 + 7 < hi.size ∧ sPv.toNat * 8 + 7 < hi.size ∧
                            sBvv.toNat * 8 + 7 < hi.size) ∧
                            (d.sVis ≠ d.sNxt ∧ d.sVis ≠ d.sWb ∧ d.sVis ≠ d.sP0 ∧ d.sVis ≠ d.sP1 ∧
                            d.sVis ≠ sBv ∧ d.sVis ≠ sPv ∧ d.sVis ≠ sBvv) := by
                          simp only [Bool.and_eq_true, bne_iff_ne, indSlotByteOkU_iff hhi] at hOptU
                          exact ⟨⟨hOptU.1.1.1.1.1.1.1.1.1, hOptU.1.1.1.1.1.1.1.1.2,
                            hOptU.1.1.1.1.1.1.1.2⟩,
                            ⟨hOptU.1.1.1.1.1.1.2, hOptU.1.1.1.1.1.2, hOptU.1.1.1.1.2,
                            hOptU.1.1.1.2, hOptU.1.1.2, hOptU.1.2, hOptU.2⟩⟩
                        let hi' := indLink32U8D1HiFast d sBv sPv sBvv link tbl szU64 mem hsz hszEq
                          hi.size hhi hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hP.1.1 hP.1.2.1
                          hP.1.2.2 hi rfl 65536 w0 prev0 vis0
                        have hsz' := indLink32U8D1HiFast_size d sBv sPv sBvv link tbl szU64 mem
                          hsz hszEq hi.size hhi hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hP.1.1
                          hP.1.2.1 hP.1.2.2 hi rfl 65536 w0 prev0 vis0
                        have hsp := indLink32U8D1HiFast_spec d sBv sPv sBvv hP.2 link tbl szU64
                          mem hsz hszEq hi.size hhi hsW hsPrev hsVis hsNxt hsWb hsP0 hsP1 hP.1.1
                          hP.1.2.1 hP.1.2.2 hi rfl vis0 hvis0.symm 65536 0 (by decide)
                          w0 prev0 vis0 (by simp)
                        if hsame : Frame.get hi' d.sVis
                            (by unfold Frame.SlotOk; rw [hsz']; exact hsVis)
                            (by rw [hsz']; exact hhi) == vis0 then
                          kFail hi' mem (by
                            have ⟨hhiEq, hN⟩ := hsp.1 (beq_iff_eq.mp hsame)
                            have h65 : (65536 : UInt32).toNat = 65536 := rfl
                            rw [h65] at hN; dsimp only [hi']; rw [hhiEq]
                            unfold execIndLink32U8Hi
                            simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0,
                              hsP1, ↓reduceDIte, ← hw0, ← hprev0, ← hvis0, ← hlink, ← htbl, hsk,
                              htopF, hN])
                        else
                          have hneV : Frame.get hi' d.sVis
                              (by unfold Frame.SlotOk; rw [hsz']; exact hsVis)
                              (by rw [hsz']; exact hhi) ≠ vis0 :=
                            fun h => hsame (beq_iff_eq.mpr h)
                          let isEnd := Frame.get hi' sBvv
                            (by unfold Frame.SlotOk; rw [hsz']; exact hP.1.2.2)
                            (by rw [hsz']; exact hhi) == d.imm
                          let ex := if isEnd then d.endOff else d.breakOff
                          kOk (USize.ofNat ex) hi' mem ⟨ex, rfl, by
                            have hm := hsp.2 hneV
                            have h65 : (65536 : UInt32).toNat = 65536 := rfl
                            rw [h65] at hm
                            unfold execIndLink32U8Hi
                            simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0,
                              hsP1, ↓reduceDIte, ← hw0, ← hprev0, ← hvis0, ← hlink, ← htbl, hsk,
                              htopF]
                            cases hcore : indLink32U8Core false link tbl d.mask d.imm d.sent none
                                mem hsz 65536 w0 prev0 vis0 with
                            | none => simp only [hcore] at hm
                            | some val =>
                              simp only [hcore] at hm
                              rcases hm with ⟨hEnd, hHi⟩
                              have hOpt : (indSlotOptOk hi.size d.sBv? &&
                                  indSlotOptOk hi.size d.sPv? &&
                                  indSlotOptOk hi.size d.sBvv?) = true := by
                                simp [indSlotOptOk, hBv, hPv, hBvv, hP.1.1, hP.1.2.1, hP.1.2.2]
                              simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                              rw [dite_eq_left hOpt]
                              have hEx : (if val.isEnd then d.endOff else d.breakOff) = ex := by
                                dsimp only [ex, isEnd]; rw [hEnd]
                              have hOkEq : ∀ {a b : Nat} {x y : ByteArray}, a = b → x = y →
                                  KernelLinOut.ok a x mem = KernelLinOut.ok b y mem := by
                                intro _ _ _ _ h1 h2; rw [h1, h2]
                              have hSetC : ∀ {r1 r2 : { out : ByteArray // out.size = hi.size }},
                                  r1 = r2 → ∀ s v hs, indSetSz hi.size hhi r1.1 r1.2 s v hs =
                                    indSetSz hi.size hhi r2.1 r2.2 s v hs := by
                                intro _ _ hr; subst hr; intro _ _ _; rfl
                              refine hOkEq hEx (Eq.trans (congrArg Subtype.val ?_) hHi.symm)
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
                                  · next _ h1 => rw [hBv] at h1; cases h1; rfl⟩
                      else kColdLink ()
          else kFail hi mem (by
            have hn : ¬ d.sP1.toNat * 8 + 7 < hi.size :=
              fun h => hsP1U ((indSlotByteOkU_iff hhi).mpr h)
            have hsNxt := (indSlotByteOkU_iff hhi).mp hsNxtU
            have hsWb := (indSlotByteOkU_iff hhi).mp hsWbU
            have hsP0 := (indSlotByteOkU_iff hhi).mp hsP0U
            unfold execIndLink32U8Hi
            simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hsP0, hn, ↓reduceDIte])
        else kFail hi mem (by
          have hn : ¬ d.sP0.toNat * 8 + 7 < hi.size :=
            fun h => hsP0U ((indSlotByteOkU_iff hhi).mpr h)
          have hsNxt := (indSlotByteOkU_iff hhi).mp hsNxtU
          have hsWb := (indSlotByteOkU_iff hhi).mp hsWbU
          unfold execIndLink32U8Hi
          simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hsWb, hn, ↓reduceDIte])
      else kFail hi mem (by
        have hn : ¬ d.sWb.toNat * 8 + 7 < hi.size :=
          fun h => hsWbU ((indSlotByteOkU_iff hhi).mpr h)
        have hsNxt := (indSlotByteOkU_iff hhi).mp hsNxtU
        unfold execIndLink32U8Hi
        simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hsNxt, hn, ↓reduceDIte])
    else kFail hi mem (by
      have hn : ¬ d.sNxt.toNat * 8 + 7 < hi.size :=
        fun h => hsNxtU ((indSlotByteOkU_iff hhi).mpr h)
      unfold execIndLink32U8Hi
      simp only [hsz, hsW, hsPrev, hsVis, hsLink, hsTbl, hn, ↓reduceDIte])
  else kFail hi mem (by unfold execIndLink32U8Hi; simp only [hsz, ↓reduceDIte])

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
          rcases h with ⟨ex, h1, h2⟩; exact ⟨ex, h1, by simp [execIndirectScanHi, hw, h2]⟩))
        (fun hi' mem' h => kFail hi' mem' (by simp [execIndirectScanHi, hw, h]))
    | none =>
      execIndI32AbsScanHiCPS d hi mem hhi
        (fun exU hi' mem' h => kOk exU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩; exact ⟨ex, h1, by simp [execIndirectScanHi, hw, h2]⟩))
        (fun hi' mem' h => kFail hi' mem' (by simp [execIndirectScanHi, hw, h]))
  | .i32AbsClear d =>
    match he : d.ext? with
    | some e =>
      execIndExtHiCPS e hi mem hhi
        (fun exU hi' mem' h => kOk exU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩; exact ⟨ex, h1, by simp [execIndirectScanHi, he, h2]⟩))
        (fun hi' mem' h => kFail hi' mem' (by simp [execIndirectScanHi, he, h]))
    | none =>
      execIndI32AbsClearHiCPS d hi mem hhi
        (fun exU hi' mem' h => kOk exU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩; exact ⟨ex, h1, by simp [execIndirectScanHi, he, h2]⟩))
        (fun hi' mem' h => kFail hi' mem' (by simp [execIndirectScanHi, he, h]))
  | .u32U32Count d =>
    match hw : d.watchCount? with
    | some wc =>
      execIndWatchCountHiCPS wc hi mem hhi
        (fun exU hi' mem' h => kOk exU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩; exact ⟨ex, h1, by simp [execIndirectScanHi, hw, h2]⟩))
        (fun hi' mem' h => kFail hi' mem' (by simp [execIndirectScanHi, hw, h]))
    | none =>
      execIndU32U32CountHiCPS d hi mem hhi
        (fun exU hi' mem' h => kOk exU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩; exact ⟨ex, h1, by simp [execIndirectScanHi, hw, h2]⟩))
        (fun hi' mem' h => kFail hi' mem' (by simp [execIndirectScanHi, hw, h]))
  | .link32U8 d => execIndLink32U8HiCPS d hi mem hhi kOk kFail

private theorem dite_eq_const {p : Prop} [Decidable p] {α : Type} {x : α}
    {t : p → α} {e : ¬ p → α} (ht : ∀ h, t h = x) (he : ∀ h, e h = x) :
    dite p t e = x := by
  by_cases h : p
  · rw [dite_eq_left h]; exact ht h
  · rw [dite_eq_right h]; exact he h

private theorem execIndLink32U8HiCPS_eq {α : Type} (d : IndLink32U8Desc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndLink32U8Hi d hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → execIndLink32U8Hi d hi mem hhi = .fallback hi' mem' → α) :
    execIndLink32U8HiCPS d hi mem hhi kOk kFail =
      indLinOutDispatch (execIndLink32U8Hi d hi mem hhi) kOk kFail := by
  have hOk := fun {exitOffU hi' mem'} h =>
    indLinOutDispatch_okEx kOk kFail (exitOffU := exitOffU) (hi' := hi') (mem' := mem') h
  have hFl := fun {hi' mem'} h =>
    indLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  rcases d with ⟨sW, sPrev, sVis, sLink, sTbl, sNxt, sWb, sP0, sP1, sBv?, sPv?, sBvv?, sSkip?,
    mask, imm, sent, isTopTested, headerOff, breakOff, endOff⟩
  unfold execIndLink32U8HiCPS
  refine dite_eq_const (fun _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
    dite_eq_const (fun _ => dite_eq_const (fun _ => dite_eq_const (fun _ => dite_eq_const (fun _ =>
      dite_eq_const (fun _ => dite_eq_const (fun _ => ?_) (fun _ => ?_)) (fun _ => ?_))
      (fun _ => hFl _)) (fun _ => hFl _)) (fun _ => hFl _)) (fun _ => hFl _)) (fun _ => hFl _)
  · cases sSkip? with
    | none => exact hOk _
    | some _ => exact withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => hOk _
  · cases sSkip? with
    | none => exact execIndLink32U8ColdCPS_eq
    | some _ =>
      refine withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => ?_
      cases sBv? with | some _ => exact execIndLink32U8ColdCPS_eq | none =>
      cases sPv? with | some _ => exact execIndLink32U8ColdCPS_eq | none =>
      cases sBvv? with | some _ => exact execIndLink32U8ColdCPS_eq | none =>
      exact dite_eq_const (fun _ => dite_eq_const (fun _ => hFl _) (fun _ => hOk _))
        (fun _ => execIndLink32U8ColdCPS_eq)
  · cases sSkip? with
    | some _ => exact execIndLink32U8ColdCPS_eq
    | none =>
      cases sBv? with | none => exact execIndLink32U8ColdCPS_eq | some _ =>
      cases sPv? with | none => exact execIndLink32U8ColdCPS_eq | some _ =>
      cases sBvv? with | none => exact execIndLink32U8ColdCPS_eq | some _ =>
      exact dite_eq_const (fun _ => dite_eq_const (fun _ => hFl _) (fun _ => hOk _))
        (fun _ => execIndLink32U8ColdCPS_eq)

public theorem execIndirectScanHiCPS_eq {α : Type} (desc : IndirectScanDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execIndirectScanHi desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execIndirectScanHi desc hi mem hhi = .fallback hi' mem' → α) :
    execIndirectScanHiCPS desc hi mem hhi kOk kFail =
      indLinOutDispatch (execIndirectScanHi desc hi mem hhi) kOk kFail := by
  have hOk := fun {exitOffU hi' mem'} h =>
    indLinOutDispatch_okEx kOk kFail (exitOffU := exitOffU) (hi' := hi') (mem' := mem') h
  have hFl := fun {hi' mem'} h =>
    indLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  cases desc with
  | u32U8 d =>
    rcases d with ⟨sIdx, sLim, sArr, sTbl, sCand, sOff?, sVal?, cmpKind, imm, idx32, hOff, fOff,
      eOff⟩
    dsimp only [execIndirectScanHiCPS]; unfold execIndU32U8HiCPS
    refine dite_eq_const (fun _ =>
      withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      dite_eq_const (fun _ => ?_) (fun _ => hFl _)) (fun _ => hFl _)
    cases sOff? with
    | none =>
      refine dite_eq_const (fun _ => dite_eq_const (fun _ => ?_)
        (fun _ => dite_eq_const (fun _ => ?_) (fun _ => hFl _))) (fun _ => ?_)
      · cases sVal? with
        | none => exact hOk _
        | some _ => exact dite_eq_const (fun _ => hOk _) (fun _ => hFl _)
      · cases sVal? with
        | none => exact hOk _
        | some _ => exact dite_eq_const (fun _ => hOk _) (fun _ => hFl _)
      · split
        · exact hFl _
        · cases sVal? with
          | none => exact hOk _
          | some _ => exact dite_eq_const (fun _ => hOk _) (fun _ => hFl _)
    | some _ =>
      refine withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        dite_eq_const (fun _ => dite_eq_const (fun _ => ?_)
          (fun _ => dite_eq_const (fun _ => ?_) (fun _ => hFl _))) (fun _ => ?_)
      · cases sVal? with
        | none => exact hOk _
        | some _ => exact dite_eq_const (fun _ => hOk _) (fun _ => hFl _)
      · cases sVal? with
        | none => exact hOk _
        | some _ => exact dite_eq_const (fun _ => hOk _) (fun _ => hFl _)
      · split
        · exact hFl _
        · cases sVal? with
          | none => exact hOk _
          | some _ => exact dite_eq_const (fun _ => hOk _) (fun _ => hFl _)
  | i32AbsScan d =>
    rcases d with ⟨sP, sVb, sLit32, sLit, sSign, sIdx, sVal, sValOut, sUnit?, hOff, nOff, zOff,
      fOff, ws?⟩
    cases ws? with
    | some ws =>
      dsimp only [execIndirectScanHiCPS]
      exact execIndWatchSkipHiCPS_eq ws hi mem hhi _ _
    | none =>
      dsimp only [execIndirectScanHiCPS]; unfold execIndI32AbsScanHiCPS
      refine dite_eq_const (fun _ =>
        withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        dite_eq_const (fun _ => dite_eq_const (fun _ => dite_eq_const (fun _ => dite_eq_const
          (fun _ => ?_) (fun _ => hFl _)) (fun _ => hFl _)) (fun _ => hFl _)) (fun _ => hFl _))
        (fun _ => hFl _)
      cases sUnit? with
      | none =>
        refine dite_eq_const (fun _ => dite_eq_const (fun _ => hFl _) (fun _ =>
          dite_eq_const (fun _ => dite_eq_const (fun _ => hOk _) (fun _ => hOk _))
            (fun _ => hOk _))) (fun _ => ?_)
        split
        · exact hFl _
        · next ex _ _ _ _ _ _ _ => cases ex <;> exact hOk _
      | some _ =>
        refine withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
          dite_eq_const (fun _ => dite_eq_const (fun _ => hFl _) (fun _ =>
            dite_eq_const (fun _ => dite_eq_const (fun _ => hOk _) (fun _ => hOk _))
              (fun _ => hOk _))) (fun _ => ?_)
        split
        · exact hFl _
        · next ex _ _ _ _ _ _ _ => cases ex <;> exact hOk _
  | i32AbsClear d =>
    rcases d with ⟨sP, sEnd, sVb, hOff, eOff, ext?⟩
    cases ext? with
    | some e =>
      dsimp only [execIndirectScanHiCPS]
      exact execIndExtHiCPS_eq e hi mem hhi _ _
    | none =>
      dsimp only [execIndirectScanHiCPS]; unfold execIndI32AbsClearHiCPS
      exact dite_eq_const (fun _ =>
        withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        dite_eq_const (fun _ => dite_eq_const (fun _ => hOk _) (fun _ => hFl _)) (fun _ => hFl _))
        (fun _ => hFl _)
  | u32U32Count d =>
    rcases d with ⟨sIdx, sLim, sB1, sO1, sBnd, sB2, sO2, sAcc, imm, maskAcc, hOff, exS, exH, wc?⟩
    cases wc? with
    | some wc =>
      dsimp only [execIndirectScanHiCPS]
      exact execIndWatchCountHiCPS_eq wc hi mem hhi _ _
    | none =>
      dsimp only [execIndirectScanHiCPS]; unfold execIndU32U32CountHiCPS
      refine dite_eq_const (fun _ =>
        withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        withIndSlotU_eq (fun _ => hFl _) fun _ _ _ => withIndSlotU_eq (fun _ => hFl _) fun _ _ _ =>
        dite_eq_const (fun _ => dite_eq_const (fun _ => hFl _) (fun _ => hOk _)) (fun _ => ?_))
        (fun _ => hFl _)
      split; exact hFl _; exact hOk _
  | link32U8 d => exact execIndLink32U8HiCPS_eq d hi mem hhi kOk kFail

end

end LeanQbe.T.FastInterp
