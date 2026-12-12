/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Cec.Netlist.SeqBridge
public import LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
public import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
public import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.CecCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio

/-!
# Baochip-1x BIO Per-Module Alignment Specs & `cecProc` Step-Equivalence Bridge (`BioAlign`)

Pure Tier-0 (`<= std3`, zero external netlist excerpts — names, counts, and public RTL patterns
only) alignment rules and theorem bridges for Layer L2 module-level equivalence checking of
`bio_bdma` submodules against their Quartz architectural models:

1. **Packed-Permutation `RMap` & One-Shot `cecPost → TraceEquiv` Bridge (`<= std3`):**
   - `rmapOfPackedPerm` / `rmapOfPackedPerm_matches`: constructs a `Cec.Seq.RMap` directly from a
     kernel-checked `PackedPerm16k` permutation and an inversion bitmask `invMask : Nat`, proving
     `RMapMatchesPerm` symbolically in `O(1)`.
   - `quartzSeq_bvTraceEquiv_elabNetlist_of_cecPost`: lifts a single verified `cecProc` (`rc = 20`)
     postcondition on `encodeCecProbSized p` directly to `Quartz.Backend.TraceEquiv.TraceEquiv`
     over `elabNetStep` (eliminating `FDP1` overhead and discharging `ProbWf`, `BijectiveRMap`,
     and `RMapMatchesPerm` automatically).
   - `quartzSeq_bvTraceEquiv_aiger_of_cecPost`: companion theorem over a remapped `AigerSeq`
     (supporting modules with constant-folded inputs or multi-clock tick remapping).
2. **Declarative Per-Module Alignment Helpers (`alignModuleIoAndFlops`):**
   - Uniform name-pattern matching for RTL ports, multi-clock domain ticks, cut blackbox ports,
     1D/2D register banks (`<name>_reg_<idx>_[bit]` and `<name>_reg[bit]`), and constant-tied
     input bits (`piConsts`).
3. **Canonical Alignment Specifications for BIO Leaf Families:**
   - `pio_divider0..3` (`26` FF) ↔ `Bio.Arch.PioDivider.qPioDivider`
   - `cdc_blinded` (`9` FF, dual-clock `clk_a`/`clk_b`) ↔ `Bio.Arch.CdcBlinded.qCdcBlinded`
   - `regfifo0..3` (`299` FF, banked `MB4SRLSDFQD`) ↔ `Bio.Arch.RegFifo.qRegFifo`
   - `Ram_1rw_s_...{0..3}` (`32` FF, `clk↓` negedge + `bioram1kx32` cut) ↔
     `Bio.Arch.ImemRam.qImemRam`
   - `picorv32_regs_bio0..3` (`544` FF, `raddr1/2[5]=waddr[5]=0`, `core_id = 3..0`) ↔
     `Bio.Arch.PicoRegsBio.qPicoRegsBio`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open CecCore

/-! ## 1. Packed-Permutation `RMap` & One-Shot `cecPost → TraceEquiv` Bridge (`<= std3`) -/

public section

/-- Construct a bijective signed `Cec.Seq.RMap` directly from `(n, fwd, invMask)` with
`piConsts = []` so `RMapMatchesPerm` holds symbolically with zero per-index case splits. -/
@[expose] def rmapOfPackedPerm (n : Nat) (fwd : PackedPerm16k) (invMask : Nat) : RMap where
  entries := Array.ofFn (n := n) fun i => .goldBit (fwd.get i.val) (invMask.testBit i.val)
  piConsts := []

/-- Symbolic `RMapMatchesPerm` witness for `rmapOfPackedPerm` (`<= std3`). -/
theorem rmapOfPackedPerm_matches {n : Nat} {fwd inv : PackedPerm16k}
    (h : PackedPerm16k.checkPermBijective n fwd inv = true) (invMask : Nat) :
    RMapMatchesPerm (rmapOfPackedPerm n fwd invMask) n
      (PackedPerm16k.permFn h) (fun i => invMask.testBit i.val) := by
  refine ⟨by simp [rmapOfPackedPerm], rfl, fun j => ?_⟩
  simp [rmapOfPackedPerm, PackedPerm16k.permFn]

/-- Well-formedness of `rmapOfPackedPerm` whenever `checkPermBijective` succeeds (`<= std3`). -/
theorem rmapOfPackedPerm_wf {n I0 L0 L1 : Nat} {fwd inv : PackedPerm16k}
    (h : PackedPerm16k.checkPermBijective n fwd inv = true) (invMask : Nat)
    (hL0 : L0 = n) (hL1 : L1 = n) :
    (rmapOfPackedPerm n fwd invMask).Wf I0 L0 L1 := by
  refine
    { entries_sz := by simp [rmapOfPackedPerm, hL1]
    , entries_bd := fun i hi => by
        have hi' : i < n := by simpa [rmapOfPackedPerm] using hi
        simp only [rmapOfPackedPerm, Array.getElem_ofFn]
        rw [hL0]
        exact (PackedPerm16k.checkPermBijective_sound h i hi').1
    , pi_bd := fun _ hc => (by cases hc)
    , pi_sorted := by simp [rmapOfPackedPerm] }

/-- **One-Shot `cecPost` → Typed BitVec `TraceEquiv` over `AigerSeq` (`<= std3`):**
Lifts a single verified `cecProc` (`rc = 20#64`) postcondition on `encodeCecProbSized p` directly
to `Quartz.Backend.TraceEquiv.TraceEquiv` between `m` and `aigerNetStep g1`. -/
theorem quartzSeq_bvTraceEquiv_aiger_of_cecPost {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g0 : AigerSeq} (hg0 : checkAigSeqEq (fastCompileQSeqToAigSeq m) g0 = true)
    {g1 : AigerSeq} (hWf1 : g1.Wf)
    (hIn1 : g1.I = In.size) (hReg1 : g1.L = State.size) (hOut1 : g1.O = Out.size)
    {fwd inv : PackedPerm16k}
    (hPerm : PackedPerm16k.checkPermBijective State.size fwd inv = true)
    (invMask : Nat)
    {p : CecProb}
    (hp : checkOptCecProbEq
      (fastBuildStepMiterProb g0 g1 (rmapOfPackedPerm State.size fwd invMask)) p = true)
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (hsb0 : sb0 = encodeCecProbSized p)
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecAccept64, outs⟩) :
    TraceEquiv m (aigerNetStep g1 hIn1 hReg1 hOut1)
      (PackedPerm16k.permFn hPerm) (fun i => invMask.testBit i.val) := by
  have hc : compileWordToAigSeq (flattenQSeq m) = some g0 :=
    fastCompileQSeqToAigSeq_eq m (checkAigSeqEq_sound hg0)
  obtain ⟨hWf0, _, hL0, _, _, _⟩ :=
    compileWordToAigSeq_sound (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
  have hL0' : g0.L = State.size := by simpa using hL0
  have hrmWf : (rmapOfPackedPerm State.size fwd invMask).Wf g0.I g0.L g1.L :=
    rmapOfPackedPerm_wf hPerm invMask hL0' hReg1
  have hpStd : buildStepMiterProb g0 g1 (rmapOfPackedPerm State.size fwd invMask) = some p :=
    (fastBuildStepMiterProb_eq _ _ _).symm.trans (checkOptCecProbEq_sound hp)
  have hProbWf : ProbWf p := buildStepMiterProb_wf hWf0 hWf1 hrmWf hpStd
  have hSbList : sb0.toList = encodeCecProbOf p := by
    rw [hsb0, toList_encodeCecProbSized hProbWf]
  have hMiter : MiterEquiv p.toMiter := miterEquiv_of_cecPost_sized hProbWf hSbList hpost
  exact quartzSeq_bvTraceEquiv_aiger_of_miterEquiv m hwf hc hWf1 hIn1 hReg1 hOut1
    (PackedPerm16k.bijectiveRMap_of_checkedPerm hPerm)
    (rmapOfPackedPerm_matches hPerm invMask) hpStd hMiter

/-- **One-Shot `cecPost` → Typed BitVec `TraceEquiv` over `ElabNetlist` (`<= std3`):**
Lifts a single verified `cecProc` (`rc = 20#64`) postcondition on `encodeCecProbSized p` directly
to `Quartz.Backend.TraceEquiv.TraceEquiv` between `m` and `elabNetStep nl`. -/
theorem quartzSeq_bvTraceEquiv_elabNetlist_of_cecPost {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g0 : AigerSeq} (hg0 : checkAigSeqEq (fastCompileQSeqToAigSeq m) g0 = true)
    {nl : ElabNetlist} (hnlWf : Backend.fastCheckElabWf nl = true)
    {g1 : AigerSeq} (hg1 : checkAigSeqEq (fastElabToAigerSeq nl) g1 = true)
    (hIn : nl.piIds.size = In.size) (hReg : nl.flops.size = State.size)
    (hOut : nl.poSigs.size = Out.size)
    {fwd inv : PackedPerm16k}
    (hPerm : PackedPerm16k.checkPermBijective State.size fwd inv = true)
    (invMask : Nat)
    {p : CecProb}
    (hp : checkOptCecProbEq
      (fastBuildStepMiterProb g0 g1 (rmapOfPackedPerm State.size fwd invMask)) p = true)
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (hsb0 : sb0 = encodeCecProbSized p)
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecAccept64, outs⟩) :
    TraceEquiv m (elabNetStep nl hIn hReg hOut)
      (PackedPerm16k.permFn hPerm) (fun i => invMask.testBit i.val) := by
  have hc : compileWordToAigSeq (flattenQSeq m) = some g0 :=
    fastCompileQSeqToAigSeq_eq m (checkAigSeqEq_sound hg0)
  obtain ⟨hWf0, _, hL0, _, _, _⟩ :=
    compileWordToAigSeq_sound (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
  obtain ⟨hWf1, _, hL1, _, _⟩ :=
    fastElabToAigerSeq_toSeqCircuit_eq hnlWf (checkAigSeqEq_sound hg1)
  have hL0' : g0.L = State.size := by simpa using hL0
  have hL1' : g1.L = State.size := hL1.trans hReg
  have hrmWf : (rmapOfPackedPerm State.size fwd invMask).Wf g0.I g0.L g1.L :=
    rmapOfPackedPerm_wf hPerm invMask hL0' hL1'
  have hpStd : buildStepMiterProb g0 g1 (rmapOfPackedPerm State.size fwd invMask) = some p :=
    (fastBuildStepMiterProb_eq _ _ _).symm.trans (checkOptCecProbEq_sound hp)
  have hProbWf : ProbWf p := buildStepMiterProb_wf hWf0 hWf1 hrmWf hpStd
  have hSbList : sb0.toList = encodeCecProbOf p := by
    rw [hsb0, toList_encodeCecProbSized hProbWf]
  have hMiter : MiterEquiv p.toMiter := miterEquiv_of_cecPost_sized hProbWf hSbList hpost
  exact quartzSeq_bvTraceEquiv_elabNetlist_of_miterEquiv m hwf hg0 hnlWf hg1 hIn hReg hOut
    (PackedPerm16k.bijectiveRMap_of_checkedPerm hPerm)
    (rmapOfPackedPerm_matches hPerm invMask) hp hMiter

/-- **One-Shot `cecPost` → `MiterNonEquiv` for Negative-Control Mutants (`<= std3`):**
Certifies `MiterNonEquiv p.toMiter` when `cecProc` returns `rc = 10#64` (SAT). -/
theorem miterNonEquiv_of_stepMiter_cecPost {g0 g1 : AigerSeq} {rm : RMap} {p : CecProb}
    (hWf0 : g0.Wf) (hWf1 : g1.Wf) (hrm : rm.Wf g0.I g0.L g1.L)
    (hp : checkOptCecProbEq (fastBuildStepMiterProb g0 g1 rm) p = true)
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (hsb0 : sb0 = encodeCecProbSized p)
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecSat64, outs⟩) :
    MiterNonEquiv p.toMiter := by
  have hpStd : buildStepMiterProb g0 g1 rm = some p :=
    (fastBuildStepMiterProb_eq _ _ _).symm.trans (checkOptCecProbEq_sound hp)
  have hProbWf : ProbWf p := buildStepMiterProb_wf hWf0 hWf1 hrm hpStd
  have hSbList : sb0.toList = encodeCecProbOf p := by
    rw [hsb0, toList_encodeCecProbSized hProbWf]
  exact miterNonEquiv_of_cecPost_sized hProbWf hSbList hpost

/-! ## 2. Declarative Per-Module Alignment Types & Pure Name-Pattern Helpers -/

/-- Specification of one clock-domain tick mapping `(rootClockPortName, polarity, quartzFieldPath)`
used when aligning multi-clock (`ticksToEnables`) submodules. -/
structure TickMapRule where
  clockPort : String
  polarity  : ClockPolarity := .posedge
  goldPath  : List String
  deriving Repr, Inhabited, DecidableEq

/-- Specification of one constant-tied Gold input bit `(goldPath, bitIdx, constVal)`. -/
structure GoldPiConstRule where
  goldPath : List String
  bitIdx   : Nat := 0
  val      : Bool
  deriving Repr, Inhabited, DecidableEq

/-- Pure declarative alignment specification for one BIO module family / instance.
Contains public RTL port/register names and structural mapping rules only (no netlist text). -/
structure BioModuleAlignSpec where
  /-- Human-readable label for logs and diagnostics. -/
  label : String
  /-- Clock-domain tick mappings (used when `multiClock = true`). -/
  tickRules : List TickMapRule := []
  /-- Netlist clock port names that do not carry data (excluded from Gold `In`). -/
  clockPorts : List String := []
  /-- Extra netlist PI port mapping `(netlistPortName, bitIdx) → Option (goldPath, goldBitIdx)`.
  Overrides default exact-name matching when returning `some _`. -/
  piMapOverride : String → Nat → Option (List String × Nat) := fun _ _ => none
  /-- Extra netlist PO port mapping `(goldPath, goldBitIdx) → Option (netlistPortName, bitIdx)`.
  Overrides default exact-name matching when returning `some _`. -/
  poMapOverride : List String → Nat → Option (String × Nat) := fun _ _ => none
  /-- Netlist flop `regKey` → `(goldStatePath, goldBitIdx)`. -/
  flopMap : String → Except String (List String × Nat)
  /-- Constant-folded Gold PI bits (e.g. `raddr*[5] = 0`, `core_id = 3..0`). -/
  goldPiConsts : List GoldPiConstRule := []
  /-- Optional Gold PO paths intentionally left unmapped (normally empty for leaf modules). -/
  ignoredGoldPoPaths : List (List String) := []
  /-- Netlist PO port names explicitly allowed to remain unmapped (e.g. BIST outputs or
  non-functional hard-macro trim/clock cut pins). Any other unmapped Impl PO fails closed. -/
  allowedUnmappedImplPoPorts : List String := []

/-- Total kernel-reducible decimal parser on `List Char`. -/
@[expose] def parseNatChars? (cs : List Char) : Option Nat :=
  if cs.isEmpty || !cs.all Char.isDigit then none
  else some (cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)

/-- Extract the final `'/'`-delimited segment of a hierarchical instance path. -/
@[expose] def lastPathSeg (s : String) : String :=
  String.ofList (s.toList.reverse.takeWhile (· != '/')).reverse

/-- Enumerate all valid Synopsys DC multi-bit index decompositions of trailing numeric tokens
`nums` into exactly `n` lanes (deduplicated, preserving ranged-before-single order). -/
@[expose] def decompBitsAll : Nat → List Nat → Nat → List (List Nat)
  | 0, _, _ => []
  | _ + 1, [], n => if n == 0 then [[]] else []
  | fuel + 1, a :: rest, n =>
    let ranged : List (List Nat) :=
      match rest with
      | b :: rest2 =>
        let cnt := a - b + 1
        if a > b && cnt ≤ n then
          (decompBitsAll fuel rest2 (n - cnt)).map fun tl =>
            ((List.range cnt).map (a - ·)) ++ tl
        else []
      | [] => []
    let single : List (List Nat) :=
      if n ≥ 1 then (decompBitsAll fuel rest (n - 1)).map (a :: ·) else []
    (ranged ++ single).eraseDups

/-- Disambiguated replacement for `SiliconAlign.reportRegKeys`: resolves ambiguous multi-bit bank
names (such as `div_counter_reg_23_21_19_` where bit `22` is claimed by a sibling 1-bit flop, so
the bank must unpack to `[23, 21, 20, 19]` rather than `[23, 22, 21, 19]`) by iteratively
eliminating candidates that collide with already-claimed `(base, bit)` pairs. -/
def disambiguateReportRegKeys (report : ClockTraceReport) : Array String := Id.run do
  let unwrapped := report.flops.toArray.map fun tf => unwrapHarnessFlopInst tf.instName
  let laneCount : Std.HashMap String Nat := unwrapped.foldl (fun acc (orig, ln) =>
    acc.insert orig (max (acc.getD orig 0) (ln + 1))) {}
  let mut uniqOrigs : Array String := #[]
  let mut seenOrig : Std.HashSet String := {}
  for (orig, _) in unwrapped do
    if !seenOrig.contains orig then
      seenOrig := seenOrig.insert orig
      uniqOrigs := uniqOrigs.push orig
  let mut candsByOrig : Std.HashMap String (String × List (List Nat)) := {}
  let mut resolved : Std.HashMap String (List Nat) := {}
  let mut claimed : Std.HashSet (String × Nat) := {}
  for orig in uniqOrigs do
    let nL := laneCount.getD orig 1
    let (base, nums) := trailingNums orig
    let cands :=
      if nums.isEmpty then (if nL == 1 then [[]] else [])
      else decompBitsAll (nums.length + 2) nums nL
    candsByOrig := candsByOrig.insert orig (base, cands)
    if cands.length == 1 then
      let bits := cands.head!
      resolved := resolved.insert orig bits
      for b in bits do claimed := claimed.insert (base, b)
  for _ in [0:8] do
    let mut changed := false
    for orig in uniqOrigs do
      if resolved.contains orig then continue
      let (base, cands) := candsByOrig.getD orig ("", [])
      let valid := cands.filter fun bits => bits.all fun b => !claimed.contains (base, b)
      if valid.length == 1 then
        let bits := valid.head!
        resolved := resolved.insert orig bits
        for b in bits do claimed := claimed.insert (base, b)
        changed := true
    if !changed then break
  return unwrapped.map fun (orig, ln) =>
    let nL := laneCount.getD orig 1
    let (base, _) := trailingNums orig
    match resolved.get? orig with
    | some [] => orig
    | some bits => s!"{base}[{bits.getD ln 0}]"
    | none => regKey orig ln nL

/-- Split a canonical `SiliconAlign.regKey` (`"base[bit]"` or `"base"`) into `(base, bit?)`. -/
@[expose] def parseRegKeyBit (rk : String) : String × Option Nat :=
  let rev := rk.toList.reverse
  match rev with
  | ']' :: rest =>
    let digsRev := rest.takeWhile (· != '[')
    let after := rest.dropWhile (· != '[')
    match after with
    | '[' :: baseRev =>
      match parseNatChars? digsRev.reverse with
      | some b => (String.ofList baseRev.reverse, some b)
      | none => (rk, none)
    | _ => (rk, none)
  | _ => (rk, none)

/-- Strip trailing `'_'` characters from a string (leaving non-empty string if all `'_'`). -/
@[expose] def stripTrailingUs (s : String) : String :=
  let trimmed := (s.toList.reverse.dropWhile (· == '_')).reverse
  if trimmed.isEmpty then s else String.ofList trimmed

/-- Strip a trailing `"_reg"` suffix (after trimming trailing `'_'`). -/
@[expose] def stripRegSuffix (s : String) : String :=
  let s0 := stripTrailingUs s
  let rev := s0.toList.reverse
  match rev with
  | 'g' :: 'e' :: 'r' :: '_' :: rest =>
    if rest.isEmpty then s0 else stripTrailingUs (String.ofList rest.reverse)
  | _ => s0

/-- Default 1D register key resolver: strips optional path prefix (after last `'/'`), parses
`base[bit]`, strips `_reg`, and returns `([base], bit)`. -/
@[expose] def defaultLeafFlopMap (rk : String) : Except String (List String × Nat) := do
  let leaf := lastPathSeg rk
  let (rawBase, bit?) := parseRegKeyBit leaf
  let base := stripRegSuffix rawBase
  if base.isEmpty then
    .error s!"defaultLeafFlopMap: empty base from regKey `{rk}`"
  .ok ([base], bit?.getD 0)

/-- Parse a 2D array flop key of the form `<arrName>_reg_<elemIdx>_[<bit>]` (produced by
`SiliconAlign.regKey` on Synopsys DC `__`-separated 2D register banks such as `storage_reg_7__27_`
or `regs_reg_14__31_28_`). Returns `some ([arrName, toString elemIdx], bit)` on match. -/
@[expose] def parse2DArrayRegKey? (arrName : String) (rk : String) :
    Option (List String × Nat) :=
  let leaf := lastPathSeg rk
  let (rawBase, bit?) := parseRegKeyBit leaf
  let pfxCs := (s!"{arrName}_reg_").toList
  let baseCs := (stripTrailingUs rawBase).toList
  if baseCs.take pfxCs.length == pfxCs then
    let idxCs := baseCs.drop pfxCs.length
    match parseNatChars? idxCs with
    | some _ =>
      let canonCs := match idxCs.dropWhile (· == '0') with | [] => ['0'] | cs => cs
      some ([arrName, String.ofList canonCs], bit?.getD 0)
    | none => none
  else none

/-- Format a Quartz leaf path + bit index cleanly for diagnostics (e.g. `"storage[3][17]"`). -/
@[expose] def fmtGoldLeaf (path : List String) (bit : Nat) : String :=
  let p := ".".intercalate path
  s!"{p}[{bit}]"

/-- Build a human-readable LSB-first array of Gold bit names for `ty` (`0 .. ty.size - 1`). -/
@[expose] def goldBitLabels (ty : QType) : Array String :=
  (flattenLeafBitPathsArr ty).map fun (p, b) => fmtGoldLeaf p b

/-- Resolve `(domainRootClock, domainPolarity)` labels from an elaborated `ElabNetlist` +
`piBitKeysMsb` (mirroring `LiveWholeChip.buildDomainAudit`). -/
@[expose] def resolveDomainLabels (elabBase : ElabNetlist) (piBitKeysMsb : Array (String × Nat))
    (domains : Array ClockDomain) : Array (String × ClockPolarity) := Id.run do
  let mut idToPort : Std.HashMap NetId String := {}
  for i in [0:min elabBase.piIds.size piBitKeysMsb.size] do
    idToPort := idToPort.insert elabBase.piIds[i]! piBitKeysMsb[i]!.1
  let mut out : Array (String × ClockPolarity) := Array.mkEmpty domains.size
  for d in domains do
    let nm := match d.rootClock with
      | .net id => idToPort.getD id s!"<net:{id}>"
      | .const b => s!"<const:{b}>"
    out := out.push (nm, d.clkPol)
  return out

/-- Output of pure alignment between a Quartz `QSeqModule` and a lowered netlist module. -/
structure ModuleAlignment where
  /-- Maps each Impl PI index `0 .. implI - 1` (including leading domain ticks) to its Gold PI
  index `0 .. goldI - 1`, or `none` if the Impl PI is a clock / unused pin. -/
  implPiToGoldPi : Array (Option Nat)
  /-- Maps each Gold PO index `0 .. goldO - 1` to its Impl PO index `0 .. implO - 1`. -/
  goldPoToImplPo : Array (Option Nat)
  /-- Base bijective flop permutation `perm[implLatch] = goldLatch` (polarity `inv = false`
  initially; signed polarity is refined before JIT CEC). -/
  flopPerm : Array Nat
  /-- Sorted list of constant-tied Gold PI indices `(goldPiIdx, val)` for `RMap.piConsts`. -/
  goldPiConsts : List (Nat × Bool)
  /-- Number of connected Gold POs mapped to Impl POs. -/
  mappedPoCount : Nat
  /-- Human-readable label for each Impl PI (`0 .. implI - 1`). -/
  implPiLabels : Array String
  deriving Repr

/-- Align PIs, POs, and Flops between Quartz types `(In, State, Out)` and a lowered netlist module
using `spec`. Validates strict 1-to-1 flop bijectivity and full PO coverage. -/
def alignModule (In State Out : QType) (spec : BioModuleAlignSpec)
    (elabBase : ElabNetlist) (domains : Array ClockDomain) (multiClock : Bool)
    (piBitKeysMsb poBitKeysMsb : Array (String × Nat)) (flopRegKeys : Array String) :
    Except String ModuleAlignment := do
  let inMap := buildPathBitIndexMap In
  let outPaths := flattenLeafBitPathsArr Out
  -- 1. Build Impl PI → Gold PI map
  let numTicks := if multiClock then domains.size else 0
  let domLabels := resolveDomainLabels elabBase piBitKeysMsb domains
  let mut implPiToGold : Array (Option Nat) := Array.mkEmpty (numTicks + piBitKeysMsb.size)
  let mut implPiLabels : Array String := Array.mkEmpty (numTicks + piBitKeysMsb.size)
  if multiClock then
    for dIdx in [0:domains.size] do
      let (clkNm, pol) := domLabels[dIdx]!
      implPiLabels := implPiLabels.push s!"tick:{clkNm}/{pol.describe}"
      match spec.tickRules.find? (fun r => r.clockPort == clkNm && r.polarity == pol) with
      | some rule =>
        let some gp := inMap.get? (rule.goldPath, 0)
          | .error s!"[{spec.label}] tickRule `{clkNm}` → unknown Gold In path {rule.goldPath}"
        implPiToGold := implPiToGold.push (some gp)
      | none =>
        .error s!"[{spec.label}] unmapped clock domain #{dIdx} (`{clkNm}`/{pol.describe})"
  for (pName, bitIdx) in piBitKeysMsb do
    implPiLabels := implPiLabels.push s!"{pName}[{bitIdx}]"
    if spec.clockPorts.contains pName then
      implPiToGold := implPiToGold.push none
    else
      match spec.piMapOverride pName bitIdx with
      | some (gPath, gBit) =>
        let some gp := inMap.get? (gPath, gBit)
          | .error s!"[{spec.label}] piMapOverride `{pName}[{bitIdx}]` → unknown Gold In \
({gPath}, {gBit})"
        implPiToGold := implPiToGold.push (some gp)
      | none =>
        match inMap.get? ([pName], bitIdx) with
        | some gp => implPiToGold := implPiToGold.push (some gp)
        | none => implPiToGold := implPiToGold.push none
  -- 2. Resolve Gold piConsts and sort strictly ascending by Gold PI index
  let mut constMap : Std.HashMap Nat Bool := {}
  for rule in spec.goldPiConsts do
    let some gp := inMap.get? (rule.goldPath, rule.bitIdx)
      | .error s!"[{spec.label}] goldPiConsts unknown Gold In ({rule.goldPath}, {rule.bitIdx})"
    constMap := constMap.insert gp rule.val
  let goldPiConsts := (constMap.toList.toArray.qsort (fun a b => a.1 < b.1)).toList
  -- 3. Build Gold PO → Impl PO map (fail closed on duplicate or unmapped Impl PO keys)
  let mut poKeyToIdx : Std.HashMap (String × Nat) Nat := {}
  for j in [0:poBitKeysMsb.size] do
    let key := poBitKeysMsb[j]!
    if poKeyToIdx.contains key then
      .error s!"[{spec.label}] duplicate netlist PO bit key `{key.1}[{key.2}]`"
    poKeyToIdx := poKeyToIdx.insert key j
  let mut goldPoToImpl : Array (Option Nat) := Array.mkEmpty Out.size
  let mut mappedImplPos : Std.HashSet Nat := {}
  let mut mappedPos : Nat := 0
  for (gPath, gBit) in outPaths do
    if spec.ignoredGoldPoPaths.contains gPath then
      goldPoToImpl := goldPoToImpl.push none
    else
      let targetKey : Option (String × Nat) :=
        match spec.poMapOverride gPath gBit with
        | some k => some k
        | none => match gPath with
          | [nm] => some (nm, gBit)
          | _ => none
      match targetKey.bind (poKeyToIdx.get? ·) with
      | some implIdx =>
        goldPoToImpl := goldPoToImpl.push (some implIdx)
        mappedImplPos := mappedImplPos.insert implIdx
        mappedPos := mappedPos + 1
      | none =>
        .error s!"[{spec.label}] Gold PO {fmtGoldLeaf gPath gBit} has no matching netlist PO \
(tried {repr targetKey})"
  for j in [0:poBitKeysMsb.size] do
    if !mappedImplPos.contains j then
      let (pNm, pBit) := poBitKeysMsb[j]!
      if !spec.allowedUnmappedImplPoPorts.contains pNm then
        .error s!"[{spec.label}] unmapped netlist PO bit `{pNm}[{pBit}]` (add to \
allowedUnmappedImplPoPorts if intentionally excluded)"
  -- 4. Build bijective flop permutation via RMapBuilder
  let (perm, _) ← buildPermFromNetlistFlops State flopRegKeys (fun rk => do
    let (gPath, gBit) ← spec.flopMap rk
    .ok (gPath, gBit, false)) true
  .ok
    { implPiToGoldPi := implPiToGold
    , goldPoToImplPo := goldPoToImpl
    , flopPerm := perm
    , goldPiConsts := goldPiConsts
    , mappedPoCount := mappedPos
    , implPiLabels := implPiLabels }

/-- Reorder an `ElabNetlist`'s `piIds` and `poSigs` to match Quartz `(In, Out)` bit order
directly (dropping unmapped clock PIs), enabling zero-gap `elabNetStep` theorems via
`quartzSeq_bvTraceEquiv_elabNetlist_of_cecPost`. Fails if any Gold PI or PO is unmapped. -/
def reorderElabToGoldIo (In Out : QType) (nl : ElabNetlist) (al : ModuleAlignment) :
    Except String ElabNetlist := do
  if nl.piIds.size != al.implPiToGoldPi.size then
    .error s!"reorderElabToGoldIo: piIds size {nl.piIds.size} != {al.implPiToGoldPi.size}"
  let mut goldPiToNet : Array (Option NetId) := Array.replicate In.size none
  for i in [0:al.implPiToGoldPi.size] do
    if let some gp := al.implPiToGoldPi[i]! then
      if gp ≥ In.size then
        .error s!"reorderElabToGoldIo: gold PI {gp} >= In.size {In.size}"
      if (goldPiToNet[gp]!).isSome then
        .error s!"reorderElabToGoldIo: duplicate mapping for gold PI {gp}"
      goldPiToNet := goldPiToNet.set! gp (some nl.piIds[i]!)
  let mut newPiIds : Array NetId := Array.mkEmpty In.size
  for gp in [0:In.size] do
    let some nid := goldPiToNet[gp]!
      | .error s!"reorderElabToGoldIo: gold PI {gp} has no mapped netlist PI"
    newPiIds := newPiIds.push nid
  let mut newPoSigs : Array NetSig := Array.mkEmpty Out.size
  for j in [0:Out.size] do
    let some ipo := al.goldPoToImplPo.getD j none
      | .error s!"reorderElabToGoldIo: gold PO {j} has no mapped netlist PO"
    let some sig := nl.poSigs[ipo]?
      | .error s!"reorderElabToGoldIo: impl PO {ipo} out of bounds ({nl.poSigs.size})"
    newPoSigs := newPoSigs.push sig
  let nl' : ElabNetlist := { nl with piIds := newPiIds, poSigs := newPoSigs }
  if !Backend.fastCheckElabWf nl' then
    .error "reorderElabToGoldIo: fastCheckElabWf failed on reordered ElabNetlist"
  .ok nl'

/-! ## 3. Canonical BIO Leaf Module Alignment Specifications (Public RTL Names Only) -/

/-- Alignment specification for `pio_divider0..3` (`26` FF, single clock `clk↑`) vs
`Bio.Arch.PioDivider.qPioDivider`. -/
@[expose] def pioDividerAlignSpec (modName : String := "pio_divider0") : BioModuleAlignSpec where
  label := modName
  clockPorts := ["clk"]
  flopMap := defaultLeafFlopMap

/-- Alignment specification for `cdc_blinded` (`ctl_action_ack_cdc`, `9` FF, dual clock
`clk_a↑` + `clk_b↑`) vs `Bio.Arch.CdcBlinded.qCdcBlinded`. -/
@[expose] def cdcBlindedAlignSpec : BioModuleAlignSpec where
  label := "cdc_blinded"
  tickRules :=
    [ { clockPort := "clk_a", polarity := .posedge, goldPath := ["tick_a"] }
    , { clockPort := "clk_b", polarity := .posedge, goldPath := ["tick_b"] } ]
  clockPorts := ["clk_a", "clk_b"]
  flopMap := defaultLeafFlopMap

/-- Alignment specification for `regfifo0..3` (`299` FF, single clock `aclk↑`) vs
`Bio.Arch.RegFifo.qRegFifo`. Handles 2D banked `storage_reg_<0..7>_[0..31]` plus scalar/vector
control registers (`storage_dat1`, `level0`, `produce`, `consume`, `readable_1`). -/
@[expose] def regFifoAlignSpec (modName : String := "regfifo0") : BioModuleAlignSpec where
  label := modName
  clockPorts := ["aclk"]
  flopMap := fun rk =>
    match parse2DArrayRegKey? "storage" rk with
    | some res => .ok res
    | none => defaultLeafFlopMap rk

/-- Canonical `Ram_1rw_s` netlist module name for core copy `copyIdx ∈ {0..3}`
(`copyIdx = 0` is `mach_3__imem`, `3` is `mach_0__imem`). -/
@[expose] def ram1rwModName (copyIdx : Nat) : String :=
  s!"Ram_1rw_s_RAM_SP_1024_32_00000400_32_auto_10_32_4_1_I_rbs_rbif_slave_AW_10_DW_32{copyIdx}"

/-- Canonical `bioram1kx32` cut-port prefix inside harnessed `Ram_1rw_s` (`u/gen_RAM_SP_1024_32_m`).
-/
@[expose] def imemRamCutPrefix : String := "u_gen_RAM_SP_1024_32_m"

/-- Alignment specification for `Ram_1rw_s_...{0..3}` (`32` FF `rbmux/undft_q` on `clk↓` negedge
+ cut `bioram1kx32` macro) vs `Bio.Arch.ImemRam.qImemRam`. -/
@[expose] def imemRamAlignSpec (copyIdx : Nat) : BioModuleAlignSpec where
  label := ram1rwModName copyIdx
  tickRules :=
    [ { clockPort := "clk", polarity := .negedge, goldPath := ["tick_clk_neg"] } ]
  clockPorts := ["clk"]
  piMapOverride := fun pName bitIdx =>
    if pName == s!"bb_out__{imemRamCutPrefix}__q" then some (["rb_q"], bitIdx) else none
  poMapOverride := fun gPath gBit =>
    match gPath with
    | ["q"] => some ("q", gBit)
    | ["mem", pin] => some (s!"bb_in__{imemRamCutPrefix}__{pin}", gBit)
    | _ => none
  flopMap := defaultLeafFlopMap
  allowedUnmappedImplPoPorts :=
    "rbs_ramrdata" ::
      (["clk", "ema", "emaw", "emas", "ret1n", "wabl", "wablm", "rawl", "rawlm"].map
        (s!"bb_in__{imemRamCutPrefix}__{·}"))

/-- Alignment specification for `picorv32_regs_bio{0..3}` (`544` FF, single clock `clk↑`) vs
`Bio.Arch.PicoRegsBio.qPicoRegsBio`.

Applies the exact synthesis boundary ties from `bio_bdma.sv` (documented in `PicoRegsBio.lean`):
- `raddr1[5] = raddr2[5] = waddr[5] = 0` (`picorv32` passes 5-bit zero-extended register indices)
- `core_id` constant-folded to `3 - copyIdx` (`bio0 → 3`, `bio1 → 2`, `bio2 → 1`, `bio3 → 0`). -/
@[expose] def picoRegsBioAlignSpec (copyIdx : Nat) : BioModuleAlignSpec :=
  let coreId := 3 - copyIdx
  { label := s!"picorv32_regs_bio{copyIdx}"
  , clockPorts := ["clk"]
  , flopMap := fun rk =>
      match parse2DArrayRegKey? "regs" rk with
      | some res => .ok res
      | none => defaultLeafFlopMap rk
  , goldPiConsts :=
      [ { goldPath := ["waddr"],  bitIdx := 5, val := false }
      , { goldPath := ["raddr1"], bitIdx := 5, val := false }
      , { goldPath := ["raddr2"], bitIdx := 5, val := false }
      , { goldPath := ["core_id"], bitIdx := 0, val := coreId.testBit 0 }
      , { goldPath := ["core_id"], bitIdx := 1, val := coreId.testBit 1 } ] }

/-! ## 4. Pure Name-Pattern Unit Sanity Theorems (`<= std3`) -/

theorem decompBitsAll_ambig_ok :
    decompBitsAll 5 [23, 21, 19] 4 = [[23, 22, 21, 19], [23, 21, 20, 19]] := rfl

theorem parse2DArrayRegKey_storage_ok :
    parse2DArrayRegKey? "storage" "storage_reg_7_[27]" = some (["storage", "7"], 27) := rfl

theorem parse2DArrayRegKey_regs_ok :
    parse2DArrayRegKey? "regs" "regs_reg_14_[31]" = some (["regs", "14"], 31) := rfl

theorem defaultLeafFlopMap_rbmux_ok :
    defaultLeafFlopMap "rbmux/undft_q_reg[19]" = .ok (["undft_q"], 19) := rfl

theorem defaultLeafFlopMap_pen_ok :
    defaultLeafFlopMap "pen_reg" = .ok (["pen"], 0) := rfl

theorem picoRegsBio_coreId_map :
    (picoRegsBioAlignSpec 0).goldPiConsts.map (fun r => (r.goldPath, r.bitIdx, r.val)) =
      [(["waddr"], 5, false), (["raddr1"], 5, false), (["raddr2"], 5, false),
       (["core_id"], 0, true), (["core_id"], 1, true)] ∧
    (picoRegsBioAlignSpec 3).goldPiConsts.map (fun r => (r.goldPath, r.bitIdx, r.val)) =
      [(["waddr"], 5, false), (["raddr1"], 5, false), (["raddr2"], 5, false),
       (["core_id"], 0, false), (["core_id"], 1, false)] := by
  decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign
