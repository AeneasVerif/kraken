/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.TargetStack
public import LeanQbe.T.Native.RoSpec
public import LeanQbe.T.Native.ByteSemRoCommon
import LeanQbe.T.Logic.MemLemmas

/-!
# Arch-Free Stack-Argument Native ABI & NX Semantics (`LeanQbe.T.Native.StackAbi`)

Pure, OS-neutral, architecture-free (`0` `Amd64`, `0` `Arm64`, `0` `Kraken.X64`/`Kraken.AArch64`
imports, `0` `sorry`, `0` `unsafe`, `<= std3`) native stack-argument ABI layer extending `RoSpec`
and `ByteSemRoCommon` without modifying `NativeAbi` or `LeanQbe/Claims/*`:

* `NativeAbiExt` / `nativeArenaDomExt` / `stackArgWords`: uncapped-arity ABI descriptor supporting
  arbitrary register + 8-byte stack-passed arguments (`regArgCap = 6` on x86-64, `8` on Arm64).
* `StackMachineOps` / `assignArgsStack_i64_all` / `assignArgsStack_nativeSig_holds`: generic
  `T.frame.argRegs`-indexed register + `array64` stack-argument bridge into `Target.ArgsInStack`
  and `StackArgsMem`.
* `AbiArgsInStack`, `ConformingCallStack`, `ReturnPostStack`, `HostConfExStack`: stack-argument
  conforming-call and return contracts with `ConformingCallStack.shrink_bound`.
* `RoStackNativeSem`, `RoCodeImage.SpecStack`, `RoCodeImage.ReturnsStack`, `mkByteSemStack`:
  closed weakest-precondition and operational semantics over `NativeAbiExt`.
* `ByteSemRoBridge.spec_byteSemStack_of_fnSpecRoStack`: lifts per-base `Target.FnSpecRoStack` +
  `RoLoaded` directly to `img.SpecStack`.
* `LowStackInitOps`, `LowStackInitOk`, `stackZeros_words_split_bound`,
  `stackZeros_ra_words_split_bound`, `conformingCallStack_of_dom_core`: arch-free low-memory
  conforming call-site builder for `HostConfExStack`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.AsmV2
open LeanQbe.T.BenchmarkCertKit

/-! ## 1. Uncapped-Arity `NativeAbiExt` & `stackArgWords` -/

/-- Uncapped-arity calling convention descriptor extending `NativeAbi` to arbitrary register plus
stack-passed arguments (`args.size` unconstrained). -/
public structure NativeAbiExt where
  args : Array NativeArg
  scratch : ScratchSpec := #[]
  outs : Array (Nat × Nat) := #[]
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Construct a `NativeAbiExt` from argument descriptors, scratch sizes, and output slices. -/
@[expose] public def NativeAbiExt.ofArgs (args : Array NativeArg)
    (scratch : ScratchSpec := #[]) (outs : Array (Nat × Nat) := #[]) : NativeAbiExt :=
  { args, scratch, outs }

/-- Embed a register-only `NativeAbi` into `NativeAbiExt`. -/
@[expose] public def NativeAbiExt.ofNativeAbi (abi : NativeAbi) : NativeAbiExt :=
  { args := abi.args, scratch := abi.scratch, outs := abi.outs }

/-- Project a `NativeAbiExt` to `NativeAbi` (retaining all fields verbatim). -/
@[expose] public def NativeAbiExt.toNativeAbi (abi : NativeAbiExt) : NativeAbi :=
  { args := abi.args, scratch := abi.scratch, outs := abi.outs }

/-- Decidable check that every `(j, len)` output descriptor in `abi.outs` names an in-bounds
scratch buffer `j < abi.scratch.size` with `len ≤ abi.scratch[j]`. -/
@[expose] public def NativeAbiExt.outsWellFormed (abi : NativeAbiExt) : Bool :=
  abi.outs.toList.all fun (j, len) =>
    match abi.scratch[j]? with
    | some cap => decide (len ≤ cap)
    | none => false

/-- Decidable check that every `.scratchPtr`/`.scratchLen` references `< abi.scratch.size` and
every output slice in `abi.outs` is in bounds of its scratch buffer (no `≤ 6` arity cap). -/
@[expose] public def NativeAbiExt.scratchWellFormed (abi : NativeAbiExt) : Bool :=
  abi.args.toList.all (fun
    | .imm _ => true
    | .ptr _ => true
    | .len _ => true
    | .scratchPtr j => decide (j < abi.scratch.size)
    | .scratchLen j => decide (j < abi.scratch.size)) &&
  abi.outsWellFormed

/-- Decidable check that every `.ptr`/`.len` references `< numInputs`, every
`.scratchPtr`/`.scratchLen` references `< abi.scratch.size`, and every output slice is in bounds
(no `≤ 6` arity cap). -/
@[expose] public def NativeAbiExt.wellFormed (abi : NativeAbiExt) (numInputs : Nat) : Bool :=
  abi.args.toList.all (fun
    | .imm _ => true
    | .ptr i => decide (i < numInputs)
    | .len i => decide (i < numInputs)
    | .scratchPtr j => decide (j < abi.scratch.size)
    | .scratchLen j => decide (j < abi.scratch.size)) &&
  abi.outsWellFormed

/-- Combine `abi.wellFormed ins.size` with an additional decidable domain predicate `extra`. -/
@[expose] public def NativeAbiExt.guardDom (abi : NativeAbiExt) (extra : NativeDom) : NativeDom :=
  fun ins => abi.wellFormed ins.size && extra ins

/-- Decidable arena domain guard for `NativeAbiExt`: `abi.wellFormed ins.size` plus combined input
and scratch byte size `≤ maxBytes`. -/
@[expose] public def nativeArenaDomExt (abi : NativeAbiExt)
    (maxBytes : Nat := maxNativeArenaBytes) : NativeDom :=
  abi.guardDom fun ins =>
    decide ((ins.toList.map List.length).sum + abi.scratch.toList.sum ≤ maxBytes)

public theorem NativeAbiExt.wellFormed_of_guardDom {abi : NativeAbiExt} {extra : NativeDom}
    {ins : NativeInputs} (h : abi.guardDom extra ins = true) :
    abi.wellFormed ins.size = true := by
  unfold NativeAbiExt.guardDom at h
  simp only [Bool.and_eq_true] at h
  exact h.1

public theorem NativeAbiExt.extra_of_guardDom {abi : NativeAbiExt} {extra : NativeDom}
    {ins : NativeInputs} (h : abi.guardDom extra ins = true) :
    extra ins = true := by
  unfold NativeAbiExt.guardDom at h
  simp only [Bool.and_eq_true] at h
  exact h.2

public theorem NativeAbiExt.scratchWellFormed_of_wellFormed {abi : NativeAbiExt}
    {numInputs : Nat} (hwf : abi.wellFormed numInputs = true) :
    abi.scratchWellFormed = true := by
  unfold NativeAbiExt.wellFormed at hwf
  unfold NativeAbiExt.scratchWellFormed
  simp only [Bool.and_eq_true, List.all_eq_true] at hwf ⊢
  refine ⟨fun a ha => ?_, hwf.2⟩
  have harg := hwf.1 a ha
  cases a with
  | imm _ | ptr _ | len _ => rfl
  | scratchPtr _ | scratchLen _ => exact harg

public theorem NativeAbiExt.outsWellFormed_of_scratchWellFormed {abi : NativeAbiExt}
    (hwf : abi.scratchWellFormed = true) : abi.outsWellFormed = true := by
  unfold NativeAbiExt.scratchWellFormed at hwf
  simp only [Bool.and_eq_true] at hwf
  exact hwf.2

/-- Evaluated 64-bit stack-argument words beyond the first `regArgCap` register arguments. -/
@[expose] public def stackArgWords (abi : NativeAbiExt)
    (inBufs scrBufs : List (BitVec 64 × List UInt8)) (regArgCap : Nat) : List (BitVec 64) :=
  (abi.args.toList.drop regArgCap).map (evalNativeArg inBufs scrBufs)

public theorem stackArgWords_length (abi : NativeAbiExt)
    (inBufs scrBufs : List (BitVec 64 × List UInt8)) (regArgCap : Nat) :
    (stackArgWords abi inBufs scrBufs regArgCap).length = abi.args.size - regArgCap := by
  simp only [stackArgWords, List.length_map, List.length_drop, Array.length_toList]

/-! ## 2. Generic `StackMachineOps` & `assignArgsStack` / `StackArgsMem` Bridges -/

/-- Register-side incoming argument agreement for `abi : NativeAbiExt` across all
`T.frame.argRegs` (`6` on x86-64, `8` on Arm64). -/
@[expose] public def AbiArgsInStack (T : Target) (abi : NativeAbiExt)
    (inBufs scrBufs : List (BitVec 64 × List UInt8)) (s : T.mach.MData) : Prop :=
  ∀ (i : Nat) (hi : i < abi.args.size) (hr : i < T.frame.argRegs.length),
    T.mach.getGpr s T.frame.argRegs[i] = evalNativeArg inBufs scrBufs abi.args[i]

public theorem gprArgCount_nativeSig :
    ∀ l : List NativeArg, Isa.gprArgCount (nativeSig l) = l.length
  | [] => rfl
  | _ :: rest => by
    simp only [nativeSig, List.map_cons, Isa.gprArgCount, List.length_cons]
    exact congrArg (· + 1) (gprArgCount_nativeSig rest)

public theorem stackArgCount_nativeSig (I : Isa) (l : List NativeArg) :
    I.stackArgCount (nativeSig l) = l.length - I.frame.argRegs.length := by
  unfold Isa.stackArgCount
  rw [gprArgCount_nativeSig]

private theorem assignSigStack_i64_isSome (I : Isa)
    (hbw : I.frame.bitWidths.contains 64 = true) :
    ∀ (n : Nat) (gs : List I.Reg) (vs : List I.VReg) (si : Nat),
      (I.assignSigStack (List.replicate n i64) gs vs si).isSome = true
  | 0, _, _, _ => rfl
  | n + 1, [], vs, si => by
    have ih := assignSigStack_i64_isSome I hbw n [] vs (si + 1)
    simp only [List.replicate_succ, Isa.assignSigStack, hbw, ↓reduceIte, Option.isSome_map]
    exact ih
  | n + 1, _ :: gs, vs, si => by
    have ih := assignSigStack_i64_isSome I hbw n gs vs si
    simp only [List.replicate_succ, Isa.assignSigStack, hbw, ↓reduceIte, Option.isSome_map]
    exact ih

/-- Every `n`-argument all-`i64` signature succeeds under `assignArgsStack` on any ISA supporting
64-bit GPRs. -/
public theorem assignArgsStack_i64_all (I : Isa)
    (hbw : I.frame.bitWidths.contains 64 = true) (n : Nat) :
    (I.assignArgsStack (List.replicate n i64)).isSome = true :=
  assignSigStack_i64_isSome I hbw n I.frame.argRegs I.vec.vecArgRegs 0

private theorem assignSigStack_nativeSig_spec (T : Target)
    (hbw : T.frame.bitWidths.contains 64 = true)
    (inBufs scrBufs : List (BitVec 64 × List UInt8)) (s : T.mach.MData) :
    ∀ (l : List NativeArg) (gs : List T.Reg) (si : Nat),
      (∀ (i : Nat) (hi : i < l.length) (hr : i < gs.length),
        T.mach.getGpr s gs[i] = evalNativeArg inBufs scrBufs l[i]) →
      ∃ locs,
        T.toIsa.assignSigStack (nativeSig l) gs T.vec.vecArgRegs si = some locs ∧
        TRel (T.mach.AbiLocRegHolds s) locs (nativeArgs inBufs scrBufs l) ∧
        StackWordsHold si ((l.drop gs.length).map (evalNativeArg inBufs scrBufs))
          locs (nativeArgs inBufs scrBufs l)
  | [], _, _, _ => ⟨(), rfl, .nil, by simp [nativeSig, nativeArgs, List.drop_nil, StackWordsHold]⟩
  | a :: rest, [], si, _ => by
    obtain ⟨locs', hassign', htrel', hwords'⟩ :=
      assignSigStack_nativeSig_spec T hbw inBufs scrBufs s rest [] (si + 1)
        (fun _ _ hr => absurd hr (Nat.not_lt_zero _))
    refine ⟨(.stack si, locs'), ?_, .cons trivial htrel', ?_⟩
    · change (if T.frame.bitWidths.contains 64 then
          (T.toIsa.assignSigStack (nativeSig rest) [] T.vec.vecArgRegs (si + 1)).map
            (AbiLoc.stack si, ·) else none) = some (AbiLoc.stack si, locs')
      rw [hbw, ite_eq_left rfl, hassign']; rfl
    · simp only [List.length_nil, List.drop_zero, List.map_cons] at hwords' ⊢
      exact ⟨rfl, ⟨by decide, BitVec.setWidth_eq _⟩, hwords'⟩
  | a :: rest, r :: gs', si, hregs => by
    have hregs' : ∀ (i : Nat) (hi : i < rest.length) (hr : i < gs'.length),
        T.mach.getGpr s gs'[i] = evalNativeArg inBufs scrBufs rest[i] :=
      fun i hi hr => hregs (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hr)
    obtain ⟨locs', hassign', htrel', hwords'⟩ :=
      assignSigStack_nativeSig_spec T hbw inBufs scrBufs s rest gs' si hregs'
    have hhead : T.mach.getGpr s r = (evalNativeArg inBufs scrBufs a).setWidth 64 :=
      (hregs 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)).trans (BitVec.setWidth_eq _).symm
    refine ⟨(.gpr r, locs'), ?_, .cons ⟨by decide, hhead⟩ htrel', ?_⟩
    · change (if T.frame.bitWidths.contains 64 then
          (T.toIsa.assignSigStack (nativeSig rest) gs' T.vec.vecArgRegs si).map
            (AbiLoc.gpr r, ·) else none) = some (AbiLoc.gpr r, locs')
      rw [hbw, ite_eq_left rfl, hassign']; rfl
    · change StackWordsHold si
          (((a :: rest).drop (gs'.length + 1)).map (evalNativeArg inBufs scrBufs))
        (ts := i64 :: nativeSig rest) (AbiLoc.gpr r, locs')
        (evalNativeArg inBufs scrBufs a, nativeArgs inBufs scrBufs rest)
      simpa only [StackWordsHold, List.drop_succ_cons] using hwords'

/-- Generic `ArgsInStack` + `StackArgsMem` bridge from `AbiArgsInStack` and `array64` on any
target supporting 64-bit GPRs. -/
public theorem assignArgsStack_nativeSig_holds (T : Target)
    (hbw : T.frame.bitWidths.contains 64 = true) (abi : NativeAbiExt)
    (inBufs scrBufs : List (BitVec 64 × List UInt8)) (s : T.mach.MData)
    (hargs : AbiArgsInStack T abi inBufs scrBufs s) :
    ∃ locs,
      T.ArgsInStack (nativeArgs inBufs scrBufs abi.args.toList) s locs ∧
      ∀ (base : BitVec 64) (M : Mem 64),
        array64 base (stackArgWords abi inBufs scrBufs T.frame.argRegs.length) M →
        StackArgsMem base locs (nativeArgs inBufs scrBufs abi.args.toList) M := by
  have hregs : ∀ (i : Nat) (hi : i < abi.args.toList.length) (hr : i < T.frame.argRegs.length),
      T.mach.getGpr s T.frame.argRegs[i] = evalNativeArg inBufs scrBufs abi.args.toList[i] := by
    intro i hi hr
    have hi' : i < abi.args.size := by simpa using hi
    simpa using hargs i hi' hr
  obtain ⟨locs, hassign, htrel, hwords⟩ :=
    assignSigStack_nativeSig_spec T hbw inBufs scrBufs s abi.args.toList T.frame.argRegs 0 hregs
  refine ⟨locs, ⟨hassign, htrel⟩, fun base M hm => ?_⟩
  have hbase0 : base + BitVec.ofNat 64 (8 * 0) = base := by
    apply BitVec.eq_of_toNat_eq; simp
  exact stackArgsMem_of_array64 T.toIsa base hassign hwords (by rwa [hbase0])

/-- Arch-free stack-argument machine interface wrapping `NativeMachine` for arbitrary
`T.frame.argRegs.length` (`6` on x86-64, `8` on Arm64). -/
public structure StackMachineOps where
  mach : NativeMachine
  bitWidth64 : mach.abi.T.frame.bitWidths.contains 64 = true
  argRegs_nodup : mach.abi.T.frame.argRegs.Nodup := mach.abi.T.frameSpec.spec.argRegs_nodup

/-- Number of register-passed scalar arguments on `S`. -/
@[expose] public def StackMachineOps.regArgCap (S : StackMachineOps) : Nat :=
  S.mach.abi.T.frame.argRegs.length

public theorem StackMachineOps.regArgCap_eq (S : StackMachineOps) :
    S.mach.abi.T.frame.argRegs.length = S.regArgCap :=
  rfl

/-- Read register argument `i < S.regArgCap` from `S.mach`'s machine data. -/
@[expose] public def StackMachineOps.argAtExt (S : StackMachineOps)
    (i : Fin S.regArgCap) (s : S.mach.abi.T.mach.MData) : BitVec 64 :=
  S.mach.abi.T.mach.getGpr s (S.mach.abi.T.frame.argRegs[i.1]'i.2)

/-- Build `Target.ArgsInStack` and `StackArgsMem` from `S.argAtExt` agreement and `array64`. -/
public theorem StackMachineOps.argsInStack_nativeArgs (S : StackMachineOps)
    (abi : NativeAbiExt) (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : S.mach.abi.T.mach.MData)
    (hargs : ∀ (i : Nat) (hi : i < abi.args.size) (hr : i < S.regArgCap),
      S.argAtExt ⟨i, hr⟩ s = evalNativeArg inBufs scrBufs abi.args[i]) :
    ∃ locs,
      S.mach.abi.T.ArgsInStack (nativeArgs inBufs scrBufs abi.args.toList) s locs ∧
      ∀ (base : BitVec 64) (M : Mem 64),
        array64 base (stackArgWords abi inBufs scrBufs S.regArgCap) M →
        StackArgsMem base locs (nativeArgs inBufs scrBufs abi.args.toList) M :=
  assignArgsStack_nativeSig_holds S.mach.abi.T S.bitWidth64 abi inBufs scrBufs s hargs

/-! ## 3. `ConformingCallStack`, `ReturnPostStack`, & `HostConfExStack` -/

/-- Page-aligned (`baseAddr % 4096 = 0`) conforming call over `M : NativeMachine` and
`abi : NativeAbiExt`, separating input/scratch arenas, caller headroom + `RetAddr`, contiguous
incoming stack-argument words at `sp + raBytes`, immutable `.rodata` bytes, and caller frame `R`. -/
public structure ConformingCallStack (M : NativeMachine) (img : RoCodeImage) (baseAddr : Int64)
    (abi : NativeAbiExt) (ins : NativeInputs) (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : M.abi.T.mach.MData) (ra : Int64) (bound : Nat) (R : Mem 64 → Prop) : Prop where
  base_aligned : baseAddr.toUInt64.toNat % 4096 = 0
  matches_inputs : ArenaMatchesInputs inBufs ins
  matches_scratch : ArenaMatchesScratch scrBufs abi.scratch
  no_wrap_in : ArenaNoWrap inBufs
  no_wrap_scr : ArenaNoWrap scrBufs
  abi_wf : abi.wellFormed ins.size = true
  ra_outside : RaOutsideImage baseAddr img.text.size ra
  args_in : AbiArgsInStack M.abi.T abi inBufs scrBufs s
  stack_pre : M.abi.stackPre s (M.toAddr ra)
  mem_sep : M.abi.T.mach.mem s =⋆ (arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
    (M.abi.entryFrame s (M.toAddr ra) bound ⋆
      array64 (M.abi.T.mach.getGpr s M.abi.T.frame.sp + BitVec.ofNat 64 M.abi.T.frame.raBytes)
        (stackArgWords abi inBufs scrBufs M.abi.T.frame.argRegs.length)) ⋆
    (Eq (img.roMemAt baseAddr) ⋆ R)

/-- Shrink reserved stack region from `maxStack` down to `bound ≤ maxStack` while preserving
incoming stack-argument words and immutable `.rodata` in the frame. -/
public theorem ConformingCallStack.shrink_bound {M : NativeMachine} {img : RoCodeImage}
    {baseAddr : Int64} {abi : NativeAbiExt} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {s : M.abi.T.mach.MData} {ra : Int64}
    {maxStack bound : Nat} {R : Mem 64 → Prop}
    (hconf : ConformingCallStack M img baseAddr abi ins inBufs scrBufs s ra maxStack R)
    (hble : bound ≤ maxStack) (hM : maxStack < 2 ^ 64) :
    ∃ R', ConformingCallStack M img baseAddr abi ins inBufs scrBufs s ra bound R' := by
  let P_arena := arenaMem inBufs ⋆ arenaMem scrBufs
  let P_stk := array64
    (M.abi.T.mach.getGpr s M.abi.T.frame.sp + BitVec.ofNat 64 M.abi.T.frame.raBytes)
    (stackArgWords abi inBufs scrBufs M.abi.T.frame.argRegs.length)
  obtain ⟨mf, mR, hu1, hd1, hmf, hmR⟩ := sep_iff.mp hconf.mem_sep
  obtain ⟨ma, mfs, hu2, hd2, hma, hmfs⟩ := sep_iff.mp hmf
  obtain ⟨ms, mstk, hu3, hd3, hms, hmstk⟩ := sep_iff.mp hmfs
  obtain ⟨P_lo, hsplit⟩ := M.shrink_entryFrame s (M.toAddr ra) bound maxStack hble hM ms hms
  obtain ⟨mlo, mhi, hu4, hd4, hmlo, hmhi⟩ := sep_iff.mp hsplit
  have h1 : ((P_arena ⋆ ((P_lo ⋆ M.abi.entryFrame s (M.toAddr ra) bound) ⋆ P_stk)) ⋆
      (Eq (img.roMemAt baseAddr) ⋆ R)) (M.abi.T.mach.mem s) :=
    sep_iff.mpr ⟨mf, mR, hu1, hd1,
      sep_iff.mpr ⟨ma, mfs, hu2, hd2, hma,
        sep_iff.mpr ⟨ms, mstk, hu3, hd3,
          sep_iff.mpr ⟨mlo, mhi, hu4, hd4, hmlo, hmhi⟩, hmstk⟩⟩, hmR⟩
  have h2 : (P_arena ⋆ (M.abi.entryFrame s (M.toAddr ra) bound ⋆ P_stk) ⋆
      (Eq (img.roMemAt baseAddr) ⋆ (P_lo ⋆ R))) (M.abi.T.mach.mem s) :=
    sep_cast h1 (by ac_rfl)
  exact ⟨P_lo ⋆ R, { hconf with mem_sep := h2 }⟩

/-- Stack-argument-aware return postcondition: returns to `ra`, preserves callee-saved registers
and caller frame `R`, restores `sp`, reads `outs` (`ArenaReadsOuts`), and leaves
`M.abi.T.ExitStack` covering `[sp - bound .. sp + raBytes + 8 * k_in)`. -/
@[expose] public def ReturnPostStack (M : NativeMachine) (s : M.abi.T.mach.MData) (ra : Int64)
    (bound k_in : Nat) (R : Mem 64 → Prop) (scrBufs : List (BitVec 64 × List UInt8))
    (outsSpec : Array (Nat × Nat)) (Q : NativeObs → Prop)
    (st : M.abi.T.mach.State) : Prop :=
  M.abi.T.mach.pc st = M.toAddr ra ∧
  M.abi.calleeSavedOk s (M.abi.T.mach.data st) ∧
  M.abi.spRestored s (M.abi.T.mach.data st) ∧
  (∃ outs : NativeOutputs,
    ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st)) scrBufs outsSpec outs ∧
    Q ⟨M.abi.retGpr (M.abi.T.mach.data st), outs⟩) ∧
  ∃ m', M.abi.T.mach.mem (M.abi.T.mach.data st) =⋆
    Eq m' ⋆ M.abi.T.ExitStack (M.abi.T.mach.getGpr s M.abi.T.frame.sp) bound k_in ⋆ R

/-- Existence of a valid page-aligned NX stack-argument conforming call site for every
`domOk`-valid input. -/
@[expose] public def HostConfExStack (M : NativeMachine) (img : RoCodeImage) (entry : String)
    (abi : NativeAbiExt) (domOk : NativeDom) (maxStack : Nat) : Prop :=
  ∀ ins, domOk ins = true →
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : M.abi.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      img.entry? entry = some off ∧ off < img.codeSize ∧
      ConformingCallStack M img baseAddr abi ins inBufs scrBufs s ra maxStack R

/-! ## 4. `RoStackNativeSem`, `RoCodeImage.SpecStack`, & `mkByteSemStack` -/

/-- Architecture-parameterized NX `.rodata` + stack-argument native semantics interface over
`NativeAbiExt`. -/
public structure RoStackNativeSem where
  arch : NativeArch
  mayReturn : RoCodeImage → String → NativeAbiExt → NativeInputs → NativeObs → Prop
  wp : RoCodeImage → String → NativeAbiExt → NativeDom → NativePost → Prop
  wp_mono : ∀ {img entry abi domOk} {P Q : NativePost},
    (∀ ins obs, domOk ins = true → P ins obs → Q ins obs) →
    wp img entry abi domOk P → wp img entry abi domOk Q
  wp_sound : ∀ {img entry abi domOk Q ins obs},
    wp img entry abi domOk Q → domOk ins = true → mayReturn img entry abi ins obs → Q ins obs
  wp_total : ∀ {img entry abi domOk Q ins},
    wp img entry abi domOk Q → domOk ins = true → ∃ obs, mayReturn img entry abi ins obs

/-- Domain-gated stack-argument native specification of `img` under NX semantics `sem`. -/
@[expose] public def RoCodeImage.SpecStack (img : RoCodeImage) (sem : RoStackNativeSem)
    (domOk : NativeDom) (entry : String) (abi : NativeAbiExt) (Q : NativePost) : Prop :=
  img.arch = sem.arch ∧ sem.wp img entry abi domOk Q

/-- Operational execution observation of `img` under NX stack-argument semantics `sem`. -/
@[expose] public def RoCodeImage.ReturnsStack (img : RoCodeImage) (sem : RoStackNativeSem)
    (entry : String) (abi : NativeAbiExt) (ins : NativeInputs) (obs : NativeObs) : Prop :=
  sem.mayReturn img entry abi ins obs

public theorem RoCodeImage.post_of_returns_stack {img : RoCodeImage} {sem : RoStackNativeSem}
    {domOk : NativeDom} {entry : String} {abi : NativeAbiExt} {Q : NativePost}
    {ins : NativeInputs} {obs : NativeObs}
    (hspec : img.SpecStack sem domOk entry abi Q) (hdom : domOk ins = true)
    (hret : img.ReturnsStack sem entry abi ins obs) : Q ins obs :=
  sem.wp_sound hspec.2 hdom hret

public theorem RoCodeImage.total_of_spec_stack {img : RoCodeImage} {sem : RoStackNativeSem}
    {domOk : NativeDom} {entry : String} {abi : NativeAbiExt} {Q : NativePost}
    {ins : NativeInputs} (hspec : img.SpecStack sem domOk entry abi Q)
    (hdom : domOk ins = true) :
    ∃ obs, img.ReturnsStack sem entry abi ins obs ∧ Q ins obs := by
  obtain ⟨obs, hret⟩ := sem.wp_total hspec.2 hdom
  exact ⟨obs, hret, sem.wp_sound hspec.2 hdom hret⟩

/-- Shared operational `mayReturn` proposition for any host-free NX stack-argument semantics. -/
public abbrev ByteSemStackMayReturnCore (M : NativeMachine)
    (stepRelRo : RoCodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop)
    (img : RoCodeImage) (entry : String) (abi : NativeAbiExt) (ins : NativeInputs)
    (obs : NativeObs) : Prop :=
  ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : M.abi.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop) (st' : M.abi.T.mach.State),
    img.codeSize ≤ img.rodataOff ∧ img.rodataOff ≤ img.text.size ∧ img.text.size < 2 ^ 63 ∧
    baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
    img.entry? entry = some off ∧ off < img.codeSize ∧
    ConformingCallStack M img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
    Steps (fun (_ : Unit) => stepRelRo img baseAddr) ()
      (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) st' ∧
    M.abi.T.mach.pc st' = M.toAddr ra ∧
    M.abi.retGpr (M.abi.T.mach.data st') = obs.rc ∧
    ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st')) scrBufs abi.outs obs.outs

/-- Shared omnisemantic `wp` proposition for any host-free NX stack-argument semantics. -/
public abbrev ByteSemStackWpCore (M : NativeMachine)
    (step1Ro : RoCodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop)
    (img : RoCodeImage) (entry : String) (abi : NativeAbiExt) (domOk : NativeDom)
    (Q : NativePost) : Prop :=
  img.codeSize ≤ img.rodataOff ∧ img.rodataOff ≤ img.text.size ∧ img.text.size < 2 ^ 63 ∧
  ∃ bound, bound ≤ maxNativeStack ∧ maxNativeStack < 2 ^ 64 ∧
    HostConfExStack M img entry abi domOk maxNativeStack ∧
    (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      ∀ off, img.entry? entry = some off → off < img.codeSize →
        ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
          ConformingCallStack M img baseAddr abi ins inBufs scrBufs s ra bound R →
          Eventually (step1Ro img baseAddr)
            (ReturnPostStack M s ra bound (abi.args.size - M.abi.T.frame.argRegs.length)
              (Eq (img.roMemAt baseAddr) ⋆ R) scrBufs abi.outs (Q ins))
            (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))))

/-- Construct an architecture's closed `RoStackNativeSem` (`wp_mono`, `wp_sound`, `wp_total`) from
its NX single-step relations `step1Ro` and `stepRelRo`. -/
@[expose] public def mkByteSemStack (M : NativeMachine)
    (step1Ro : RoCodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop)
    (stepRelRo : RoCodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop)
    (hsound : ∀ {img baseAddr s st' P},
      step1Ro img baseAddr s P → stepRelRo img baseAddr s st' → P st')
    (hexists : ∀ {img baseAddr s P},
      step1Ro img baseAddr s P → ∃ st', stepRelRo img baseAddr s st' ∧ P st')
    (hstutter : ∀ {img : RoCodeImage} {baseAddr ra},
      img.codeSize ≤ img.text.size → RaOutsideImage baseAddr img.text.size ra →
      ∀ st st', M.abi.T.mach.pc st = M.toAddr ra → (stepRelRo img baseAddr st st' ↔ st' = st)) :
    RoStackNativeSem where
  arch := M.arch
  mayReturn := ByteSemStackMayReturnCore M stepRelRo
  wp := ByteSemStackWpCore M step1Ro
  wp_mono := by
    intro img entry abi domOk P Q himpl ⟨hcr, hrt, hsz, bound, hle, hM, hconfEx, hcall⟩
    refine ⟨hcr, hrt, hsz, bound, hle, hM, hconfEx,
      fun baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf => ?_⟩
    exact eventually_weaken _ _ _ _
      (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hp⟩, hmem⟩ =>
        ⟨hpc, hcal, hsp, ⟨outs, houts, himpl ins _ hdom hp⟩, hmem⟩)
      (hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf)
  wp_sound := by
    intro img entry abi domOk Q ins obs ⟨hcr, hrt, _, bound, hle, hM, _, hcall⟩ hdom hmay
    rcases hmay with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      _, _, _, hfit, hent, hoff, hconfMax, hsteps, hpc, hrc, houtsObs⟩
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    have hev : Eventually (step1Ro img baseAddr)
        (fun st => M.abi.T.mach.pc st = M.toAddr ra ∧
          ∃ outs : NativeOutputs,
            ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st)) scrBufs abi.outs outs ∧
            Q ins ⟨M.abi.retGpr (M.abi.T.mach.data st), outs⟩)
        (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) :=
      eventually_weaken _ _ _ _ (fun st hr => ⟨hr.1, hr.2.2.2.1⟩)
        (hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    obtain ⟨outs', houts', hq⟩ := eventually_sound_at_ra (e := ())
      (step1 := fun _ => step1Ro img baseAddr) (stepRel := fun _ => stepRelRo img baseAddr)
      (pc := M.abi.T.mach.pc) hsound (hstutter (Nat.le_trans hcr hrt) hconfMax.ra_outside)
      hev hsteps hpc
    have houtsEq : outs' = obs.outs := houts'.unique houtsObs
    rcases obs with ⟨rc, outs⟩
    dsimp only at hrc houtsEq; rw [hrc, houtsEq] at hq; exact hq
  wp_total := by
    intro img entry abi domOk Q ins ⟨hcr, hrt, hsz, bound, hle, hM, hconfEx, hcall⟩ hdom
    obtain ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, hfit, hent, hoff, hconfMax⟩ :=
      hconfEx ins hdom
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    obtain ⟨st', hsteps, hpost⟩ := eventually_exists_steps (e := ())
      (step1 := fun _ => step1Ro img baseAddr) (stepRel := fun _ => stepRelRo img baseAddr)
      hexists (hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    obtain ⟨hpc, _, _, ⟨outs, houts, _⟩, _⟩ := hpost
    exact ⟨⟨M.abi.retGpr (M.abi.T.mach.data st'), outs⟩,
      baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hcr, hrt, hsz, hfit, hent, hoff, hconfMax, hsteps, hpc, rfl, houts⟩

/-! ## 5. Host `FnSpecRoStack` → `RoCodeImage.SpecStack` Bridge -/

namespace ByteSemRoBridge

/-- Closed host-free NX stack-argument `RoCodeImage.SpecStack` lifting theorem (`<= std3`): lifts
any per-base `Target.FnSpecRoStack` + `RoLoaded` witness directly to `img.SpecStack semStack`. -/
public theorem spec_byteSemStack_of_fnSpecRoStack {Instr Const : Type} {Eff : Type _}
    {O : ByteSemRoOps Instr Const Eff} (B : ByteSemRoBridge O)
    {semStack : RoStackNativeSem}
    (hSemArch : semStack.arch = O.mach.arch)
    (hSemWp : ∀ img entry abi domOk Q,
      semStack.wp img entry abi domOk Q ↔
        ByteSemStackWpCore O.mach
          (fun img baseAddr s P => O.effAll (O.stepBRoDone img baseAddr s) P)
          img entry abi domOk Q)
    {img : RoCodeImage} {entry : String} {abi : NativeAbiExt} {domOk : NativeDom}
    {Q : NativePost} {bound nX : Nat} {code tail : Kraken.Program Instr Const}
    {hostOf : Int64 → O.mach.abi.T.mach.Host}
    (harch : img.arch = O.mach.arch)
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hbound : bound ≤ maxNativeStack)
    (hbw : O.mach.abi.T.frame.bitWidths.contains 64 = true)
    (_hscr : abi.scratchWellFormed = true)
    (hno : O.CodeClean code)
    (hdata : isDataOnlyProgGen tail = true)
    (hconfEx : HostConfExStack O.mach img entry abi domOk maxNativeStack)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      O.progOf h = code ++ tail ∧
      O.HostExtra baseAddr h ∧
      Kraken.Executable.sizeBefore (O.exeOf h) code.length = img.codeSize ∧
      O.RoLoaded img baseAddr h ∧
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        O.mach.abi.T.FnSpecRoStack h (img.roStateAt baseAddr) entry spec bound nX ∧
        (∀ ins, domOk ins = true → ∀ inBufs scrBufs,
          ArenaMatchesInputs inBufs ins →
          ArenaMatchesScratch scrBufs abi.scratch →
          ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
            (img.roMemAt baseAddr).inter m = ∅ →
            spec (nativeArgs inBufs scrBufs abi.args.toList) m
              (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs abi.outs outs ∧
                Q ins ⟨rets.1, outs⟩)
              (fun _ _ _ _ => False))) :
    img.SpecStack semStack domOk entry abi Q := by
  refine ⟨harch.trans hSemArch.symm, (hSemWp img entry abi domOk Q).mpr
    ⟨hcr, hrt, hsz63, bound, hbound, by unfold maxNativeStack; decide, hconfEx, ?_⟩⟩
  intro baseAddr hfit off hent _hoff ins hdom inBufs scrBufs s ra R hconf
  obtain ⟨hprog, hextra, hcodeEnd, hload, spec, hfn, hcallSpec⟩ :=
    hspecFn baseAddr hconf.base_aligned hfit
  obtain ⟨m, harena, hmEq0⟩ := BenchmarkCertKit.sep_extract_eq hconf.mem_sep
  obtain ⟨locs, hargsInStack, hstackOfArr⟩ :=
    assignArgsStack_nativeSig_holds O.mach.abi.T hbw abi inBufs scrBufs s hconf.args_in
  have hEntry : ∀ f,
      (O.mach.abi.entryFrame s (O.mach.toAddr ra) bound ⋆
        array64 (O.mach.abi.T.mach.getGpr s O.mach.abi.T.frame.sp +
            BitVec.ofNat 64 O.mach.abi.T.frame.raBytes)
          (stackArgWords abi inBufs scrBufs O.mach.abi.T.frame.argRegs.length)) f →
      O.mach.abi.T.EntryStack (O.mach.abi.T.mach.getGpr s O.mach.abi.T.frame.sp)
        (O.mach.toAddr ra) bound locs (nativeArgs inBufs scrBufs abi.args.toList) f :=
    fun _ hf => sep_mono2 (fun _ he => O.mach.abi.entry_of_entryFrame he)
      (fun _ ha => hstackOfArr _ _ ha) _ hf
  have hmemEq : (O.mach.abi.T.mach.mem s =⋆
      Eq m ⋆ O.mach.abi.T.EntryStack (O.mach.abi.T.mach.getGpr s O.mach.abi.T.frame.sp)
        (O.mach.toAddr ra) bound locs (nativeArgs inBufs scrBufs abi.args.toList) ⋆
        (Eq (img.roMemAt baseAddr) ⋆ R)) :=
    sep_mono_mid hEntry hmEq0
  have hdisjRoM : (img.roMemAt baseAddr).inter m = ∅ := by
    have hrot : ((Eq (img.roMemAt baseAddr) ⋆ Eq m) ⋆
        (O.mach.abi.T.EntryStack (O.mach.abi.T.mach.getGpr s O.mach.abi.T.frame.sp)
          (O.mach.toAddr ra) bound locs (nativeArgs inBufs scrBufs abi.args.toList) ⋆ R))
        (O.mach.abi.T.mach.mem s) :=
      sep_cast hmemEq (by ac_rfl)
    obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hrot
    obtain ⟨_, _, _, hdisj, rfl, rfl⟩ := sep_iff.mp hm1
    exact hdisj
  have ⟨hraReg, hspEntry⟩ := O.mach.abi.raReg_spEntry_of_stackPre hconf.stack_pre
  have hspSpec := hcallSpec ins hdom inBufs scrBufs hconf.matches_inputs hconf.matches_scratch m
    harena hdisjRoM
  have hevHost := hfn (nativeArgs inBufs scrBufs abi.args.toList) m _ _ hspSpec locs s
    (O.mach.toAddr ra) R hargsInStack hraReg hspEntry hmemEq
  have hlbl := B.hEntryLabel hload hent
  have hkEq : O.mach.abi.T.toIsa.stackArgCount (nativeSig abi.args.toList) =
      abi.args.size - O.mach.abi.T.frame.argRegs.length := by
    rw [stackArgCount_nativeSig, Array.length_toList]
  have hevHost' : Eventually (O.mach.abi.T.mach.step (hostOf baseAddr))
      (ReturnPostStack O.mach s ra bound
        (abi.args.size - O.mach.abi.T.frame.argRegs.length)
        (Eq (img.roMemAt baseAddr) ⋆ R) scrBufs abi.outs (Q ins))
      (O.mach.abi.T.mach.mkState s (O.mach.toAddr (baseAddr + Int64.ofNat off))) := by
    rw [← hlbl]
    refine eventually_weaken _ _ _ _ (fun st hst => ?_) hevHost
    rcases hst with ⟨hpc, ⟨rv, ⟨⟩⟩, m', ⟨outs, houts, hq⟩, hretsIn, hrest, hmemOut⟩ |
      ⟨_, _, _, _, hfalse, _⟩
    · have hrc := O.mach.abi.retGpr_eq_of_retsIn hretsIn
      have hmemOut' : (O.mach.abi.T.mach.mem (O.mach.abi.T.mach.data st) =⋆
          Eq m' ⋆
            O.mach.abi.T.ExitStack (O.mach.abi.T.mach.getGpr s O.mach.abi.T.frame.sp)
              bound (abi.args.size - O.mach.abi.T.frame.argRegs.length) ⋆
            (Eq (img.roMemAt baseAddr) ⋆ R)) := by
        rwa [← hkEq]
      have houtsBig : ArenaReadsOuts (O.mach.abi.T.mach.mem (O.mach.abi.T.mach.data st))
          scrBufs abi.outs outs :=
        houts.mono_sep (sep_cast hmemOut'
          (sep_assoc (Eq m')
            (O.mach.abi.T.ExitStack (O.mach.abi.T.mach.getGpr s O.mach.abi.T.frame.sp)
              bound (abi.args.size - O.mach.abi.T.frame.argRegs.length))
            (Eq (img.roMemAt baseAddr) ⋆ R)))
      exact ⟨hpc, O.mach.abi.calleeSavedOk_of_restored hrest,
        O.mach.abi.spRestored_of_restored hrest, ⟨outs, houtsBig, hrc ▸ hq⟩,
        m', hmemOut'⟩
    · exact False.elim hfalse
  exact B.eventually_byteStep1Ro_of_host hprog hextra hcodeEnd (Nat.le_trans hcr hrt)
    (B.hImageOfSz63 hsz63) (B.hBaseOf4096 hconf.base_aligned) hload hno hdata hconf.ra_outside
    (fun _ hr => hr.1) hevHost'

/-- Unified `FnSpecStackGen` specialization lifting any per-base `Target.FnSpecStackGen` with
`some (img.roStateAt baseAddr)` directly to `img.SpecStack semStack` (composing >6/>8-arg stack
calls cleanly with `RoState`). -/
public theorem spec_byteSemStack_of_fnSpecStackGen {Instr Const : Type} {Eff : Type _}
    {O : ByteSemRoOps Instr Const Eff} (B : ByteSemRoBridge O)
    {semStack : RoStackNativeSem}
    (hSemArch : semStack.arch = O.mach.arch)
    (hSemWp : ∀ img entry abi domOk Q,
      semStack.wp img entry abi domOk Q ↔
        ByteSemStackWpCore O.mach
          (fun img baseAddr s P => O.effAll (O.stepBRoDone img baseAddr s) P)
          img entry abi domOk Q)
    {img : RoCodeImage} {entry : String} {abi : NativeAbiExt} {domOk : NativeDom}
    {Q : NativePost} {bound nX : Nat} {code tail : Kraken.Program Instr Const}
    {hostOf : Int64 → O.mach.abi.T.mach.Host}
    (harch : img.arch = O.mach.arch)
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hbound : bound ≤ maxNativeStack)
    (hbw : O.mach.abi.T.frame.bitWidths.contains 64 = true)
    (hscr : abi.scratchWellFormed = true)
    (hno : O.CodeClean code)
    (hdata : isDataOnlyProgGen tail = true)
    (hconfEx : HostConfExStack O.mach img entry abi domOk maxNativeStack)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      O.progOf h = code ++ tail ∧
      O.HostExtra baseAddr h ∧
      Kraken.Executable.sizeBefore (O.exeOf h) code.length = img.codeSize ∧
      O.RoLoaded img baseAddr h ∧
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        O.mach.abi.T.FnSpecStackGen h (some (img.roStateAt baseAddr))
          (O.mach.abi.T.mach.labelAddr h entry) spec bound nX ∧
        (∀ ins, domOk ins = true → ∀ inBufs scrBufs,
          ArenaMatchesInputs inBufs ins →
          ArenaMatchesScratch scrBufs abi.scratch →
          ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
            (img.roMemAt baseAddr).inter m = ∅ →
            spec (nativeArgs inBufs scrBufs abi.args.toList) m
              (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs abi.outs outs ∧
                Q ins ⟨rets.1, outs⟩)
              (fun _ _ _ _ => False))) :
    img.SpecStack semStack domOk entry abi Q :=
  B.spec_byteSemStack_of_fnSpecRoStack hSemArch hSemWp harch hcr hrt hsz63 hbound hbw hscr hno
    hdata hconfEx hspecFn

end ByteSemRoBridge

/-! ## 6. Low-Memory Stack-Arg Initial Call-Site Ops & `conformingCallStack_of_dom_core` -/

/-- Split `(stackZeros maxNativeStack ++ (bytes64 ws ++ bs)).At (sp0 - maxNativeStack)` into
arena payload `bs`, entry stack `region (sp0 - b) b ⋆ array64 sp0 ws`, and low stack remainder
(`raBytes = 0` layout, e.g. AArch64 AAPCS64). -/
public theorem stackZeros_words_split_bound (sp0 : BitVec 64)
    (ws : List (BitVec 64)) (bs : List UInt8) (b : Nat)
    (hb : b ≤ maxNativeStack) (hws : 8 * ws.length ≤ maxNativeArenaBytes)
    (hbs : bs.length ≤ maxNativeArenaBytes) :
    ((stackZeros maxNativeStack ++ (bytes64 ws ++ bs)).At
      (sp0 - BitVec.ofNat 64 maxNativeStack)) =⋆
      Eq (bs.At (sp0 + BitVec.ofNat 64 (8 * ws.length))) ⋆
      (region (sp0 - BitVec.ofNat 64 b) b ⋆ array64 sp0 ws) ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - b)).At
        (sp0 - BitVec.ofNat 64 maxNativeStack)) := by
  have hwsLen : (bytes64 ws).length = 8 * ws.length := bytes64_length ws
  have hlenTot : (bytes64 ws ++ bs).length ≤ maxNativeArenaBytes + maxNativeArenaBytes := by
    rw [List.length_append, hwsLen]; omega
  have hbase := stackZeros_split_bound sp0 (bytes64 ws ++ bs) b hb
    (by unfold maxNativeStack; unfold maxNativeArenaBytes at hlenTot; omega)
  have h2 : Eq ((bytes64 ws ++ bs).At sp0) =
      (Eq ((bytes64 ws).At sp0) ⋆ Eq (bs.At (sp0 + BitVec.ofNat 64 (8 * ws.length)))) := by
    have e := Mem.At_append_sep (bytes64 ws) bs sp0
      (by rw [hwsLen]; unfold maxNativeArenaBytes at *; omega)
    rwa [hwsLen] at e
  rw [h2] at hbase
  have harr : array64 sp0 ws ((bytes64 ws).At sp0) :=
    array64_bytes sp0 ws (by unfold maxNativeArenaBytes at *; omega)
  have hbase' : ((Eq (bs.At (sp0 + BitVec.ofNat 64 (8 * ws.length))) ⋆
      (region (sp0 - BitVec.ofNat 64 b) b ⋆ Eq ((bytes64 ws).At sp0))) ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - b)).At
        (sp0 - BitVec.ofNat 64 maxNativeStack)))
      ((stackZeros maxNativeStack ++ (bytes64 ws ++ bs)).At
        (sp0 - BitVec.ofNat 64 maxNativeStack)) :=
    sep_cast hbase (by ac_rfl)
  exact sep_mono (fun _ hL => sep_mono_r (fun _ hR => sep_mono_r (fun _ he => he ▸ harr) hR) hL)
    hbase'

/-- Split `((stackZeros maxNativeStack ++ raBytes) ++ (bytes64 ws ++ bs)).At (sp0 - maxNativeStack)`
into arena payload `bs`, entry stack `(region (sp0 - b) b ⋆ cell64 sp0 ra) ⋆ array64 (sp0 + 8) ws`,
and low stack remainder (`raBytes = 8` layout, e.g. SysV x86-64). -/
public theorem stackZeros_ra_words_split_bound (sp0 : BitVec 64) (ra : Int64)
    (ws : List (BitVec 64)) (bs : List UInt8) (b : Nat)
    (hb : b ≤ maxNativeStack) (hws : 8 * ws.length ≤ maxNativeArenaBytes)
    (hbs : bs.length ≤ maxNativeArenaBytes) :
    (((stackZeros maxNativeStack ++ Int.toBytes 8 ra.toBitVec.toInt) ++
        (bytes64 ws ++ bs)).At (sp0 - BitVec.ofNat 64 maxNativeStack)) =⋆
      Eq (bs.At (sp0 + 8#64 + BitVec.ofNat 64 (8 * ws.length))) ⋆
      ((region (sp0 - BitVec.ofNat 64 b) b ⋆ cell64 sp0 ra.toBitVec) ⋆
        array64 (sp0 + 8#64) ws) ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - b)).At
        (sp0 - BitVec.ofNat 64 maxNativeStack)) := by
  have hwsLen : (bytes64 ws).length = 8 * ws.length := bytes64_length ws
  let raBytes := Int.toBytes 8 ra.toBitVec.toInt
  have hraLen : raBytes.length = 8 := Int.toBytes_length 8 _
  have hsplit0 := stackZeros_split_bound sp0 (raBytes ++ (bytes64 ws ++ bs)) b hb
    (by rw [List.length_append, hraLen, List.length_append, hwsLen]
        unfold maxNativeStack maxNativeArenaBytes at *; omega)
  have h2 : Eq ((raBytes ++ (bytes64 ws ++ bs)).At sp0) =
      (cell64 sp0 ra.toBitVec ⋆
        (Eq ((bytes64 ws).At (sp0 + 8#64)) ⋆
          Eq (bs.At (sp0 + 8#64 + BitVec.ofNat 64 (8 * ws.length))))) := by
    have e1 := Mem.At_append_sep raBytes (bytes64 ws ++ bs) sp0
      (by rw [hraLen, List.length_append, hwsLen]; unfold maxNativeArenaBytes at *; omega)
    rw [hraLen] at e1
    have e2 := Mem.At_append_sep (bytes64 ws) bs (sp0 + 8#64)
      (by rw [hwsLen]; unfold maxNativeArenaBytes at *; omega)
    rw [hwsLen] at e2
    rw [e1, e2]; rfl
  rw [h2] at hsplit0
  rw [← List.append_assoc] at hsplit0
  have harr : array64 (sp0 + 8#64) ws ((bytes64 ws).At (sp0 + 8#64)) :=
    array64_bytes (sp0 + 8#64) ws (by unfold maxNativeArenaBytes at *; omega)
  have hsplit1 : ((Eq (bs.At (sp0 + 8#64 + BitVec.ofNat 64 (8 * ws.length))) ⋆
      ((region (sp0 - BitVec.ofNat 64 b) b ⋆ cell64 sp0 ra.toBitVec) ⋆
        Eq ((bytes64 ws).At (sp0 + 8#64)))) ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - b)).At
        (sp0 - BitVec.ofNat 64 maxNativeStack)))
      (((stackZeros maxNativeStack ++ raBytes) ++ (bytes64 ws ++ bs)).At
        (sp0 - BitVec.ofNat 64 maxNativeStack)) :=
    sep_cast hsplit0 (by ac_rfl)
  exact sep_mono (fun _ hL => sep_mono_r (fun _ hR => sep_mono_r (fun _ he => he ▸ harr) hR) hL)
    hsplit1

/-- Data fields for an architecture's low-memory (`< 2^63`) stack-argument initial call-state
builder, parameterized by `stackWords`, `payload`, and `Fin A.T.frame.argRegs.length` register
values. -/
public structure LowStackInitOps (A : BenchAbi) where
  arenaBase : Nat → BitVec 64
  loAddr : BitVec 64
  mkInit : List (BitVec 64) → List UInt8 →
    (Fin A.T.frame.argRegs.length → BitVec 64) → A.T.mach.MData
  memBytes : List (BitVec 64) → List UInt8 → List UInt8
  setMem : A.T.mach.MData → Mem 64 → A.T.mach.MData

/-- Proof obligations (`Prop`) for `LowStackInitOps`, shared by `conformingCallStack_of_dom_core`.
-/
public structure LowStackInitOk {A : BenchAbi} (addrEq : A.T.mach.Addr = Int64)
    (L : LowStackInitOps A) : Prop where
  arenaBase_fit : ∀ {k : Nat}, 8 * k ≤ maxNativeArenaBytes →
    (L.arenaBase k).toNat + maxNativeArenaBytes < 2 ^ 64
  mem_eq : ∀ stackWords payload regVals,
    A.T.mach.mem (L.mkInit stackWords payload regVals) =
      (L.memBytes stackWords payload).At L.loAddr
  mem_below_2pow63 : ∀ {stackWords : List (BitVec 64)} {payload : List UInt8},
    8 * stackWords.length ≤ maxNativeArenaBytes →
    payload.length ≤ maxNativeArenaBytes →
    L.loAddr.toNat + (L.memBytes stackWords payload).length < 2 ^ 63
  stack_pre : ∀ stackWords payload regVals,
    A.stackPre (L.mkInit stackWords payload regVals) (addrEq.symm ▸ (0x1234 : Int64))
  args_eq : ∀ stackWords payload regVals (i : Fin A.T.frame.argRegs.length),
    A.T.mach.getGpr (L.mkInit stackWords payload regVals) A.T.frame.argRegs[i] = regVals i
  mem_split : ∀ {stackWords : List (BitVec 64)} {payload : List UInt8},
    8 * stackWords.length ≤ maxNativeArenaBytes →
    payload.length ≤ maxNativeArenaBytes →
    ∀ regVals,
      let s := L.mkInit stackWords payload regVals
      A.T.mach.mem s =⋆ Eq (payload.At (L.arenaBase stackWords.length)) ⋆
        (A.entryFrame s (addrEq.symm ▸ (0x1234 : Int64)) maxNativeStack ⋆
          array64 (A.T.mach.getGpr s A.T.frame.sp + BitVec.ofNat 64 A.T.frame.raBytes)
            stackWords) ⋆
        Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At L.loAddr)
  mem_setMem : ∀ s m, A.T.mach.mem (L.setMem s m) = m
  gpr_setMem : ∀ s m r, A.T.mach.getGpr (L.setMem s m) r = A.T.mach.getGpr s r
  stackPre_setMem : ∀ s m ra, A.stackPre (L.setMem s m) ra = A.stackPre s ra
  entryFrame_setMem : ∀ s m ra b, A.entryFrame (L.setMem s m) ra b = A.entryFrame s ra b

/-- Construct an explicit 4 KiB page-aligned (`baseAddr = 2^63`) NX stack-argument conforming call
site for any `nativeArenaDomExt`-valid input on any `NativeMachine` equipped with
`LowStackInitOk`. -/
public theorem conformingCallStack_of_dom_core (M : NativeMachine)
    {L : LowStackInitOps M.abi} (hL : LowStackInitOk M.addrEq L)
    {img : RoCodeImage} {entry : String} {abi : NativeAbiExt} {maxBytes : Nat}
    (_hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.codeSize)
    (hmax : maxBytes ≤ maxNativeArenaBytes)
    (hstkFit : 8 * (abi.args.size - M.abi.T.frame.argRegs.length) ≤ maxNativeArenaBytes) :
    HostConfExStack M img entry abi (nativeArenaDomExt abi maxBytes) maxNativeStack := by
  intro ins hdom
  obtain ⟨off, hoffEq, hoffLt⟩ := hent
  have habiWf : abi.wellFormed ins.size = true := NativeAbiExt.wellFormed_of_guardDom hdom
  have hsum : (ins.toList.map List.length).sum + abi.scratch.toList.sum ≤ maxBytes := by
    have hx := NativeAbiExt.extra_of_guardDom hdom; simpa using hx
  let kStack := abi.args.size - M.abi.T.frame.argRegs.length
  let aBase := L.arenaBase kStack
  let inList : List (List UInt8) := ins.toList
  let scrList : List (List UInt8) := abi.scratch.toList.map fun n => List.replicate n 0
  let inBufs := layoutBufs aBase inList
  let scrPtr0 : BitVec 64 := aBase + BitVec.ofNat 64 inList.flatten.length
  let scrBufs := layoutBufs scrPtr0 scrList
  let payload : List UInt8 := (inList ++ scrList).flatten
  let stackWords := stackArgWords abi inBufs scrBufs M.abi.T.frame.argRegs.length
  have hstkLen : stackWords.length = kStack :=
    stackArgWords_length abi inBufs scrBufs M.abi.T.frame.argRegs.length
  have hstk8 : 8 * stackWords.length ≤ maxNativeArenaBytes := by
    rw [hstkLen]; exact hstkFit
  have hscrFlat : scrList.flatten.length = abi.scratch.toList.sum := by
    rw [list_flatten_length_eq_sum]; simp [scrList, List.map_map, Function.comp_def]
  have hinFlat : inList.flatten.length = (ins.toList.map List.length).sum :=
    list_flatten_length_eq_sum inList
  have hpayLen : payload.length ≤ maxNativeArenaBytes := by
    have hfl : payload.length = inList.flatten.length + scrList.flatten.length := by
      simp [payload, List.flatten_append, List.length_append]
    omega
  let regVals (i : Fin M.abi.T.frame.argRegs.length) : BitVec 64 :=
    if h : i.1 < abi.args.size then evalNativeArg inBufs scrBufs abi.args[i.1] else 0#64
  let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
  have hbaseNat : baseAddr.toUInt64.toNat = 2 ^ 63 := by
    change (Int64.ofNat (2 ^ 63)).toBitVec.toNat = 2 ^ 63
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  have hbaseAlign : baseAddr.toUInt64.toNat % 4096 = 0 := by rw [hbaseNat]
  have hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 := by omega
  let s0 := L.mkInit stackWords payload regVals
  let roMem := img.roMemAt baseAddr
  let s := L.setMem s0 ((M.abi.T.mach.mem s0).union roMem)
  have hroLen : img.rodataList.length = img.text.size - img.rodataOff := by
    simp only [RoCodeImage.rodataList, RoCodeImage.rodataBytes, Array.length_toList]
    change (img.text.extract img.rodataOff img.text.size).size = img.text.size - img.rodataOff
    rw [ByteArray.size_extract]; omega
  have hroAddrNat : (baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff).toNat =
      2 ^ 63 + img.rodataOff := by
    have hb : baseAddr.toBitVec.toNat = 2 ^ 63 := hbaseNat
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hb]; omega
  have hdisj : (M.abi.T.mach.mem s0).inter roMem = ∅ := by
    rw [hL.mem_eq]
    exact mem_at_disj_low_high (hL.mem_below_2pow63 hstk8 hpayLen) (by omega) (by omega)
  have hpayMem : (arenaMem inBufs ⋆ arenaMem scrBufs) (payload.At aBase) := by
    have h1 := layoutBufs_arenaMem aBase (inList ++ scrList)
      (by change payload.length ≤ 2 ^ 64; unfold maxNativeArenaBytes at hpayLen; omega)
    rwa [layoutBufs_append, arenaMem_append] at h1
  let R0 : Mem 64 → Prop :=
    Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At L.loAddr)
  have hsplit0 := hL.mem_split hstk8 hpayLen regVals
  have hs0Mem : ((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      (M.abi.entryFrame s (M.toAddr 0x1234) maxNativeStack ⋆
        array64 (M.abi.T.mach.getGpr s M.abi.T.frame.sp +
          BitVec.ofNat 64 M.abi.T.frame.raBytes) stackWords) ⋆ R0)
      (M.abi.T.mach.mem s0) := by
    rw [hL.entryFrame_setMem, hL.gpr_setMem]
    rw [hstkLen] at hsplit0
    exact sep_mono (fun _ hL' => sep_mono (fun _ heq => heq ▸ hpayMem) hL') hsplit0
  have hsMem : ((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      (M.abi.entryFrame s (M.toAddr 0x1234) maxNativeStack ⋆
        array64 (M.abi.T.mach.getGpr s M.abi.T.frame.sp +
          BitVec.ofNat 64 M.abi.T.frame.raBytes) stackWords) ⋆
      (Eq (img.roMemAt baseAddr) ⋆ R0)) (M.abi.T.mach.mem s) := by
    have hcomb : (((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
        (M.abi.entryFrame s (M.toAddr 0x1234) maxNativeStack ⋆
          array64 (M.abi.T.mach.getGpr s M.abi.T.frame.sp +
            BitVec.ofNat 64 M.abi.T.frame.raBytes) stackWords) ⋆ R0) ⋆
        Eq roMem) (M.abi.T.mach.mem s) :=
      sep_iff.mpr ⟨M.abi.T.mach.mem s0, roMem, (hL.mem_setMem _ _).symm, hdisj, hs0Mem, rfl⟩
    exact sep_cast hcomb (by ac_rfl)
  have hfitA : aBase.toNat + maxNativeArenaBytes < 2 ^ 64 := hL.arenaBase_fit hstkFit
  have hinLeMax : inList.flatten.length ≤ maxNativeArenaBytes := by omega
  have hscrLeMax : inList.flatten.length + scrList.flatten.length ≤ maxNativeArenaBytes := by omega
  have hscrPtr0 : scrPtr0.toNat = aBase.toNat + inList.flatten.length := by
    change (aBase + BitVec.ofNat 64 inList.flatten.length).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have haLt := aBase.isLt
    unfold maxNativeArenaBytes at hmax hfitA hinLeMax; omega
  refine ⟨baseAddr, off, inBufs, scrBufs, s, 0x1234, R0, hfit, hoffEq, hoffLt, {
    base_aligned := hbaseAlign
    matches_inputs := ⟨by simp [inBufs, inList, layoutBufs_length], fun i hi => by
      have h := layoutBufs_getElem_snd aBase inList i (by simpa [inList] using hi)
      simpa [inBufs, inList] using h⟩
    matches_scratch := ⟨by simp [scrBufs, scrList, layoutBufs_length], fun j hj => by
      have h := layoutBufs_getElem_snd scrPtr0 scrList j (by simpa [scrList] using hj)
      simpa [scrBufs, scrList] using h⟩
    no_wrap_in := layoutBufs_noWrap aBase inList (by
      unfold maxNativeArenaBytes at hmax hfitA hinLeMax; omega)
    no_wrap_scr := layoutBufs_noWrap scrPtr0 scrList (by
      rw [hscrPtr0]
      unfold maxNativeArenaBytes at hmax hfitA hscrLeMax; omega)
    abi_wf := habiWf
    ra_outside := Or.inl (by rw [hbaseNat]; decide)
    args_in := fun i hi hr => by
      have hargEq := hL.args_eq stackWords payload regVals ⟨i, hr⟩
      dsimp only [Fin.getElem_fin] at hargEq
      rw [hL.gpr_setMem, hargEq]
      exact dite_eq_left hi
    stack_pre := by rw [hL.stackPre_setMem]; exact hL.stack_pre _ _ _
    mem_sep := hsMem }⟩

end LeanQbe.T.Native
