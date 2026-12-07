/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas

/-!
# Declarative Buffer ABIs & Arch-Free Proof Combinators (`LeanQbe.T.Exec.Abi`)

Arch-free (`<= std3`, zero `FastInterp` / `LeanQbeNative` / ISA imports) helpers built over
`LeanQbe.T.Native.Portable`:
1. `BufArg`, `NativeAbi.{ofBufArgs,buf2Work,buf2Out,outBuf2,buf1,imms}`: positional C-ABI specs
   eliminating manual buffer/scratch index bookkeeping while staying kernel-reducible via `rfl`.
2. `baInputs`, `nativeArenaDomBA`, `nativeArenaDom_baInputs`, `nativeArenaDom_of_ba`:
   O(nBufs) `ByteArray` domain check matching `nativeArenaDom`.
3. `arenaUnpack_{1_1,2_1,3_1}`, `arenaReadsOuts_at`, `arenaReadsOuts_prefix`, and
   `QbeCallSpec.{ofBuf1,ofBuf2Work,ofBuf2Out,ofOutBuf2}`: boilerplate-free `QbeCallSpec` bridges.
-/

set_option autoImplicit false

namespace LeanQbe.T.Exec

open LeanQbe.T LeanQbe.T.Native Std.ExtHashMap LeanQbe.T.ProofUtil

/-! ## 1. Declarative ABI Specs & `ByteArray` Domain Check -/

@[expose] public section

/-- Declarative C-ABI argument specification (input buffers `0..nIn-1` and scratch buffers
`0..nScr-1` are indexed automatically in left-to-right appearance order). -/
inductive BufArg where
  /-- Read-only input buffer passed as `(ptr, len)` (two sequential `i64` arguments). -/
  | roPtrLen
  /-- Read-only input buffer passed as `(ptr)` (length fixed by contract, omitted from args). -/
  | roPtr
  /-- Scratch buffer of `size` zero-initialized bytes passed as `(ptr, len)`; optionally reads back
  `outLen` bytes from offset `0` into `NativeObs.outs` when `readBack = some outLen`. -/
  | scratchPtrLen (size : Nat) (readBack : Option Nat := none)
  /-- Scratch buffer of `size` zero-initialized bytes passed as `(ptr)` (length omitted from args);
  optionally reads back `outLen` bytes from offset `0` into `NativeObs.outs`. -/
  | scratchPtr (size : Nat) (readBack : Option Nat := none)
  /-- Constant immediate 64-bit value passed directly in a register/parameter slot. -/
  | val (v : UInt64)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Internal helper for `NativeAbi.ofBufArgs` appending scratch arguments and optional readbacks. -/
def pushScratchSpec (scrIdx size : Nat) (rb? : Option Nat)
    (tail : List NativeArg × List Nat × List (Nat × Nat))
    (mkArgs : List NativeArg → List NativeArg) :
    List NativeArg × List Nat × List (Nat × Nat) :=
  let (args, scr, outs) := tail
  let outs' := match rb? with
    | some outLen => (scrIdx, outLen) :: outs
    | none => outs
  (mkArgs args, size :: scr, outs')

/-- Internal list-level compiler for `NativeAbi.ofBufArgs`. -/
def ofBufArgsList (inIdx scrIdx : Nat) :
    List BufArg → List NativeArg × List Nat × List (Nat × Nat)
  | [] => ([], [], [])
  | .roPtrLen :: rest =>
      let (args, scr, outs) := ofBufArgsList (inIdx + 1) scrIdx rest
      (.ptr inIdx :: .len inIdx :: args, scr, outs)
  | .roPtr :: rest =>
      let (args, scr, outs) := ofBufArgsList (inIdx + 1) scrIdx rest
      (.ptr inIdx :: args, scr, outs)
  | .scratchPtrLen size rb? :: rest =>
      pushScratchSpec scrIdx size rb? (ofBufArgsList inIdx (scrIdx + 1) rest)
        (fun args => .scratchPtr scrIdx :: .scratchLen scrIdx :: args)
  | .scratchPtr size rb? :: rest =>
      pushScratchSpec scrIdx size rb? (ofBufArgsList inIdx (scrIdx + 1) rest)
        (fun args => .scratchPtr scrIdx :: args)
  | .val v :: rest =>
      let (args, scr, outs) := ofBufArgsList inIdx scrIdx rest
      (.imm v :: args, scr, outs)

/-- Compile a positional `Array BufArg` specification into a `NativeAbi`. Structurally recursive
so canonical ABI presets reduce definitionally by `rfl` even with symbolic buffer lengths. -/
def NativeAbi.ofBufArgs (spec : Array BufArg) : NativeAbi :=
  let (args, scr, outs) := ofBufArgsList 0 0 spec.toList
  NativeAbi.ofArgs args.toArray scr.toArray outs.toArray

/-- Two read-only `(ptr, len)` inputs followed by a work-only `(ptr, len)` scratch buffer. -/
def NativeAbi.buf2Work (workLen : Nat) : NativeAbi :=
  NativeAbi.ofBufArgs #[.roPtrLen, .roPtrLen, .scratchPtrLen workLen none]

/-- Two read-only `(ptr, len)` inputs followed by a `(ptr, len)` output scratch buffer. -/
def NativeAbi.buf2Out (scrLen : Nat) (outLen : Nat := scrLen) : NativeAbi :=
  NativeAbi.ofBufArgs #[.roPtrLen, .roPtrLen, .scratchPtrLen scrLen (some outLen)]

/-- C-convention `(outPtr, in0Ptr, in0Len, in1Ptr, in1Len)` ABI with output readback. -/
def NativeAbi.outBuf2 (scrLen : Nat) (outLen : Nat := scrLen) : NativeAbi :=
  NativeAbi.ofBufArgs #[.scratchPtr scrLen (some outLen), .roPtrLen, .roPtrLen]

/-- Single read-only `(ptr, len)` input buffer with no scratch buffers. -/
def NativeAbi.buf1 : NativeAbi :=
  NativeAbi.ofBufArgs #[.roPtrLen]

/-- Immediate-only register/value arguments (`#[]` inputs, `#[]` scratch, `#[]` outputs). Uses
`vs.toList.map` so concrete argument vectors reduce definitionally by `rfl`. -/
def NativeAbi.imms (vs : Array UInt64) : NativeAbi :=
  NativeAbi.ofBufArgs (vs.toList.map .val).toArray

/-- C-convention `(outPtr, in0Ptr, in0Len, workPtr)` 4-argument ABI reading back `outLen` bytes
from scratch `0` (`scr0Len`) with working scratch `1` (`scr1Len`). -/
def NativeAbi.buf1_2Scr (scr0Len scr1Len : Nat) (outLen : Nat := scr0Len) : NativeAbi :=
  NativeAbi.ofBufArgs
    #[.scratchPtr scr0Len (some outLen), .roPtrLen, .scratchPtr scr1Len none]

/-- C-convention `(outPtr, in0Ptr, in0Len, in1Ptr, in1Len, workPtr)` 6-argument ABI reading back
`outLen` bytes from scratch `0` (`scr0Len`) with working scratch `1` (`scr1Len`). -/
def NativeAbi.buf2_2Scr (scr0Len scr1Len : Nat) (outLen : Nat := scr0Len) : NativeAbi :=
  NativeAbi.ofBufArgs
    #[.scratchPtr scr0Len (some outLen), .roPtrLen, .roPtrLen, .scratchPtr scr1Len none]

/-- C-convention `(outPtr, workPtr)` 2-argument zero-input ABI reading back `outLen` bytes from
scratch `0` with private working scratch `1` of size `scrLen`. -/
def NativeAbi.out1Scr1 (outLen scrLen : Nat) : NativeAbi :=
  NativeAbi.ofBufArgs #[.scratchPtr outLen (some outLen), .scratchPtr scrLen none]

/-- Convert runtime `ByteArray` inputs to `NativeInputs` (`List UInt8` per buffer). -/
def baInputs (inputs : Array ByteArray) : NativeInputs :=
  inputs.map (·.data.toList)

/-- O(nBufs) runtime arena domain check directly over `Array ByteArray`, mirroring
`nativeArenaDom` without allocating `List UInt8` copies. -/
def nativeArenaDomBA (abi : NativeAbi) (inputs : Array ByteArray)
    (maxBytes : Nat := maxNativeArenaBytes) : Bool :=
  abi.wellFormed inputs.size &&
  decide ((inputs.foldl (fun acc b => acc + b.size) 0) + abi.scratch.toList.sum ≤ maxBytes)

end

/-! ## 2. `ByteArray` Domain Equivalence & Shared Unpacking Lemmas -/

public section

private theorem foldl_ba_size_eq_sum (xs : List ByteArray) (init : Nat) :
    xs.foldl (fun acc b => acc + b.size) init = init + (xs.map ByteArray.size).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + b.size), Nat.add_assoc]

private theorem baInputs_sum_eq_foldl (inputs : Array ByteArray) :
    ((baInputs inputs).toList.map List.length).sum =
      inputs.foldl (fun acc b => acc + b.size) 0 := by
  have hfold : inputs.foldl (fun acc b => acc + b.size) 0 =
      inputs.toList.foldl (fun acc b => acc + b.size) 0 := by
    rw [← Array.foldl_toList]
  rw [hfold, foldl_ba_size_eq_sum, Nat.zero_add]
  simp only [baInputs, Array.toList_map, List.map_map]
  congr 1

/-- Evaluating `nativeArenaDom` on `baInputs inputs` agrees with `nativeArenaDomBA`. -/
theorem nativeArenaDom_baInputs (abi : NativeAbi) (inputs : Array ByteArray)
    (maxBytes : Nat := maxNativeArenaBytes) :
    nativeArenaDom abi maxBytes (baInputs inputs) = nativeArenaDomBA abi inputs maxBytes := by
  have hsz : (baInputs inputs).size = inputs.size := by simp [baInputs]
  simp only [nativeArenaDom, NativeAbi.guardDom, nativeArenaDomBA, hsz, baInputs_sum_eq_foldl]

/-- Positive runtime `nativeArenaDomBA` witness lifts directly to `nativeArenaDom`. -/
theorem nativeArenaDom_of_ba {abi : NativeAbi} {inputs : Array ByteArray} {maxBytes : Nat}
    (h : nativeArenaDomBA abi inputs maxBytes = true) :
    nativeArenaDom abi maxBytes (baInputs inputs) = true :=
  (nativeArenaDom_baInputs abi inputs maxBytes).trans h

private theorem list_get_length_le_sum {xs : List (List UInt8)} {i : Nat} (hi : i < xs.length) :
    xs[i].length ≤ (xs.map List.length).sum := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ k =>
      have hk : k < xs.length := Nat.lt_of_succ_lt_succ hi
      have hsub := ih hk
      simp only [List.getElem_cons_succ, List.map_cons, List.sum_cons]
      omega

/-- Extract `(sum input lengths) + scr0 ≤ maxBytes` from `nativeArenaDom` when `abi` has
single scratch buffer `#[scr0]`. -/
theorem nativeArenaDom_sum_scratch {abi : NativeAbi} {scr0 maxBytes : Nat}
    {ins : NativeInputs} (hdom : nativeArenaDom abi maxBytes ins = true)
    (hscr : abi.scratch = #[scr0]) :
    (ins.toList.map List.length).sum + scr0 ≤ maxBytes := by
  have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
  simpa [hscr] using hx

private theorem arenaMatchesScratch_single
    {scrBufs : List (BitVec 64 × List UInt8)} {scr0 : Nat}
    (hscr : ArenaMatchesScratch scrBufs #[scr0]) :
    ∃ ps bs, scrBufs = [(ps, bs)] ∧ bs = List.replicate scr0 0 := by
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hlen1 : scrBufs.length = 1 := by simpa using hscrLen
  rcases scrBufs with _ | ⟨⟨ps, bs⟩, scrRest⟩
  · simp at hlen1
  · rcases scrRest with _ | ⟨_, _⟩
    · have hbs : bs = List.replicate scr0 0 := by simpa using hscrEq 0 (by simp)
      exact ⟨ps, bs, rfl, hbs⟩
    · simp at hlen1

private theorem array_elem_length_le_of_sum_le {ins : NativeInputs} {bound i : Nat}
    (hsum : (ins.toList.map List.length).sum ≤ bound) (hi : i < ins.size) :
    ins[i].length ≤ bound := by
  have htl : i < ins.toList.length := by simpa using hi
  have hle := list_get_length_le_sum htl
  have heq : ins.toList[i].length = ins[i].length := by simp
  omega

/-- Unpack `1` input buffer + `1` scratch buffer from an `arenaMem` invariant. -/
theorem arenaUnpack_1_1 {ins : NativeInputs} {scr0 : Nat}
    (hins : 1 ≤ ins.size)
    (hsum : (ins.toList.map List.length).sum + scr0 ≤ maxNativeArenaBytes)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs #[scr0])
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 inRest ps bs,
      inBufs = (p0, b0) :: inRest ∧ scrBufs = [(ps, bs)] ∧
      b0.length ≤ maxNativeArenaBytes ∧ scr0 ≤ maxNativeArenaBytes ∧
      (∃ _ : 0 < ins.size, b0 = ins[0]) ∧ bs = List.replicate scr0 0 ∧
      (Eq (b0.At p0) ⋆ Eq ((List.replicate scr0 0).At ps) ⋆ arenaMem inRest) m := by
  rcases hin with ⟨hinLen, hinEq⟩
  have hlen1 : 1 ≤ inBufs.length := by omega
  obtain ⟨ps, bs, rfl, hbs⟩ := arenaMatchesScratch_single hscr
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hlen1
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hlen0 : b0.length ≤ maxNativeArenaBytes := by
      rw [hb0]; exact array_elem_length_le_of_sum_le (by omega) (by omega)
    have hm' : (Eq (b0.At p0) ⋆ Eq ((List.replicate scr0 0).At ps) ⋆ arenaMem inRest) m := by
      dsimp only [arenaMem] at hm; rw [sep_emp, hbs] at hm; exact sep_ac hm
    exact ⟨p0, b0, inRest, ps, bs, rfl, rfl, hlen0, by omega, ⟨hins, hb0⟩, hbs, hm'⟩

/-- Unpack `2` input buffers + `1` scratch buffer from an `arenaMem` invariant. -/
theorem arenaUnpack_2_1 {ins : NativeInputs} {scr0 : Nat}
    (hins : 2 ≤ ins.size)
    (hsum : (ins.toList.map List.length).sum + scr0 ≤ maxNativeArenaBytes)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs #[scr0])
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 p1 b1 inRest ps bs,
      inBufs = (p0, b0) :: (p1, b1) :: inRest ∧ scrBufs = [(ps, bs)] ∧
      b0.length ≤ maxNativeArenaBytes ∧ b1.length ≤ maxNativeArenaBytes ∧
      scr0 ≤ maxNativeArenaBytes ∧
      (∃ _ : 1 < ins.size, b0 = ins[0] ∧ b1 = ins[1]) ∧ bs = List.replicate scr0 0 ∧
      (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq ((List.replicate scr0 0).At ps) ⋆
        arenaMem inRest) m := by
  rcases hin with ⟨hinLen, hinEq⟩
  have hlen2 : 2 ≤ inBufs.length := by omega
  obtain ⟨ps, bs, rfl, hbs⟩ := arenaMatchesScratch_single hscr
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hlen2
  · simp at hlen2
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hb1 : b1 = ins[1] := hinEq 1 (by omega)
    have hlen0 : b0.length ≤ maxNativeArenaBytes := by
      rw [hb0]; exact array_elem_length_le_of_sum_le (by omega) (by omega)
    have hlen1 : b1.length ≤ maxNativeArenaBytes := by
      rw [hb1]; exact array_elem_length_le_of_sum_le (by omega) (by omega)
    have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq ((List.replicate scr0 0).At ps) ⋆
        arenaMem inRest) m := by
      dsimp only [arenaMem] at hm; rw [sep_emp, hbs] at hm; exact sep_ac hm
    exact ⟨p0, b0, p1, b1, inRest, ps, bs, rfl, rfl, hlen0, hlen1, by omega,
      ⟨by omega, hb0, hb1⟩, hbs, hm'⟩

/-- Unpack `3` input buffers + `1` scratch buffer from an `arenaMem` invariant. -/
theorem arenaUnpack_3_1 {ins : NativeInputs} {scr0 : Nat}
    (hins : 3 ≤ ins.size)
    (hsum : (ins.toList.map List.length).sum + scr0 ≤ maxNativeArenaBytes)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs #[scr0])
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 b0 p1 b1 p2 b2 inRest ps bs,
      inBufs = (p0, b0) :: (p1, b1) :: (p2, b2) :: inRest ∧ scrBufs = [(ps, bs)] ∧
      b0.length ≤ maxNativeArenaBytes ∧ b1.length ≤ maxNativeArenaBytes ∧
      b2.length ≤ maxNativeArenaBytes ∧ scr0 ≤ maxNativeArenaBytes ∧
      (∃ _ : 2 < ins.size, b0 = ins[0] ∧ b1 = ins[1] ∧ b2 = ins[2]) ∧
      bs = List.replicate scr0 0 ∧
      (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆
        Eq ((List.replicate scr0 0).At ps) ⋆ arenaMem inRest) m := by
  rcases hin with ⟨hinLen, hinEq⟩
  have hlen3 : 3 ≤ inBufs.length := by omega
  obtain ⟨ps, bs, rfl, hbs⟩ := arenaMatchesScratch_single hscr
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, inRest⟩⟩⟩
  · simp at hlen3
  · simp at hlen3
  · simp at hlen3
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hb1 : b1 = ins[1] := hinEq 1 (by omega)
    have hb2 : b2 = ins[2] := hinEq 2 (by omega)
    have hlen0 : b0.length ≤ maxNativeArenaBytes := by
      rw [hb0]; exact array_elem_length_le_of_sum_le (by omega) (by omega)
    have hlen1 : b1.length ≤ maxNativeArenaBytes := by
      rw [hb1]; exact array_elem_length_le_of_sum_le (by omega) (by omega)
    have hlen2 : b2.length ≤ maxNativeArenaBytes := by
      rw [hb2]; exact array_elem_length_le_of_sum_le (by omega) (by omega)
    have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆
        Eq ((List.replicate scr0 0).At ps) ⋆ arenaMem inRest) m := by
      dsimp only [arenaMem] at hm; rw [sep_emp, hbs] at hm; exact sep_ac hm
    exact ⟨p0, b0, p1, b1, p2, b2, inRest, ps, bs, rfl, rfl, hlen0, hlen1, hlen2, by omega,
      ⟨by omega, hb0, hb1, hb2⟩, hbs, hm'⟩

/-- Read back an exact output byte list from scratch buffer `0` under separation framing. -/
theorem arenaReadsOuts_at {m' : Mem 64} {ps : BitVec 64} {bs outBs : List UInt8}
    {R : Mem 64 → Prop} (houtLen : outBs.length ≤ 2 ^ 64) (hm' : (Eq (outBs.At ps) ⋆ R) m') :
    ArenaReadsOuts m' [(ps, bs)] #[(0, outBs.length)] #[outBs] :=
  ArenaReadsOuts.singleton (by simpa [List.getD] using loadBytes_sep_At houtLen hm')

/-- Read back prefix output bytes `outBs` from scratch buffer `0` holding `outBs ++ tailBs`. -/
theorem arenaReadsOuts_prefix {m' : Mem 64} {ps : BitVec 64} {bs outBs tailBs : List UInt8}
    {R : Mem 64 → Prop} (htot : outBs.length + tailBs.length ≤ 2 ^ 64)
    (hm' : (Eq ((outBs ++ tailBs).At ps) ⋆ R) m') :
    ArenaReadsOuts m' [(ps, bs)] #[(0, outBs.length)] #[outBs] := by
  have hmSplit : (Eq (outBs.At ps) ⋆
      (Eq (tailBs.At (ps + BitVec.ofNat 64 outBs.length)) ⋆ R)) m' := by
    rw [eq_append_At ps outBs tailBs htot] at hm'
    exact sep_ac hm'
  exact arenaReadsOuts_at (by omega) hmSplit

private theorem qbeCallSpec_ofBuf2ScratchOut_core
    {U : QbeUnit} {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    {scrLen outLen : Nat}
    {body : Func (nativeSig abi.args.toList) [i64]}
    (hmem : (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ U.mod.fns)
    (hscrSpec : abi.scratch = #[scrLen])
    (houtsSpec : abi.outs = #[(0, outLen)])
    (hwf : abi.scratchWellFormed = true)
    (hdomImp : ∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true)
    (hins2 : ∀ {ins}, nativeArenaDom abi maxNativeArenaBytes ins = true → 2 ≤ ins.size)
    (argsOf : BitVec 64 → Nat → BitVec 64 → Nat → BitVec 64 →
      Tup Val (nativeSig abi.args.toList))
    (hargs : ∀ p0 b0 p1 b1 inRest ps bs, bs.length = scrLen →
      nativeArgs ((p0, b0) :: (p1, b1) :: inRest) [(ps, bs)] abi.args.toList =
        argsOf p0 b0.length p1 b1.length ps)
    (hwp : ∀ {ins : NativeInputs}, dom ins = true →
      ∀ (hi : 1 < ins.size) (p0 p1 ps : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64),
        (ins[0]).length ≤ maxNativeArenaBytes →
        (ins[1]).length ≤ maxNativeArenaBytes →
        scrLen ≤ maxNativeArenaBytes →
        (Eq ((ins[0]).At p0) ⋆ Eq ((ins[1]).At p1) ⋆ Eq ((List.replicate scrLen 0).At ps) ⋆
          R) m →
        Func.wp U.env body (argsOf p0 (ins[0]).length p1 (ins[1]).length ps) m
          (fun vs m' => ∃ (outBs : List UInt8) (R' : Mem 64 → Prop),
            outBs.length = outLen ∧ (Eq (outBs.At ps) ⋆ R') m' ∧ post ins ⟨vs.1, #[outBs]⟩)
          (fun _ _ _ _ => False)) :
    QbeCallSpec U fn abi dom post := by
  refine ⟨body, hmem, hwf, hdomImp, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hndom := hdomImp ins hdom
  have hsum := nativeArenaDom_sum_scratch hndom hscrSpec
  have hscr' : ArenaMatchesScratch scrBufs #[scrLen] := by simpa [hscrSpec] using hscr
  obtain ⟨p0, b0, p1, b1, inRest, ps, bs, rfl, rfl, hlen0, hlen1, hscrLe,
    ⟨hi, hb0, hb1⟩, hbs, hm'⟩ := arenaUnpack_2_1 (hins2 hndom) hsum hin hscr' hm
  subst hb0; subst hb1
  have hbsLen : bs.length = scrLen := by rw [hbs, List.length_replicate]
  have htriple := hwp hdom hi p0 p1 ps (arenaMem inRest) m hlen0 hlen1 hscrLe hm'
  rw [hargs p0 ins[0] p1 ins[1] inRest ps bs hbsLen]
  refine wp_mono (fun vs m' h => ?_) (fun _ _ _ _ h => h) (body Val Cont _) m htriple
  obtain ⟨outBs, R', houtLen, hmOut, hpost⟩ := h
  have houtLe264 : outBs.length ≤ 2 ^ 64 := by
    have : outLen ≤ scrLen := by
      have hx : abi.outsWellFormed = true := NativeAbi.outsWellFormed_of_scratchWellFormed hwf
      simp [NativeAbi.outsWellFormed, hscrSpec, houtsSpec] at hx
      exact hx
    unfold maxNativeArenaBytes at hscrLe
    omega
  have hro : ArenaReadsOuts m' [(ps, bs)] abi.outs #[outBs] := by
    have hro0 := arenaReadsOuts_at (bs := bs) houtLe264 hmOut
    simpa [houtsSpec, houtLen] using hro0
  exact ⟨#[outBs], hro, hpost⟩

/-- Build a `QbeCallSpec` for a `NativeAbi.buf2Work workLen` function (2 inputs, work scratch,
no output copyback). -/
theorem QbeCallSpec.ofBuf2Work
    {U : QbeUnit} {fn : Sym} {workLen : Nat} {dom : NativeDom} {post : NativePost}
    {body : Func (nativeSig (NativeAbi.buf2Work workLen).args.toList) [i64]}
    (hmem : (⟨fn, nativeSig (NativeAbi.buf2Work workLen).args.toList, [i64], body⟩ : Fn) ∈
      U.mod.fns)
    (hdomImp : ∀ ins, dom ins = true →
      nativeArenaDom (NativeAbi.buf2Work workLen) maxNativeArenaBytes ins = true)
    (hwp : ∀ {ins : NativeInputs}, dom ins = true →
      ∀ (hi : 1 < ins.size) (p0 p1 ps : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64),
        (ins[0]).length ≤ maxNativeArenaBytes →
        (ins[1]).length ≤ maxNativeArenaBytes →
        workLen ≤ maxNativeArenaBytes →
        (Eq ((ins[0]).At p0) ⋆ Eq ((ins[1]).At p1) ⋆
          Eq ((List.replicate workLen 0).At ps) ⋆ R) m →
        Func.wp U.env body
          ⟨p0, BitVec.ofNat 64 (ins[0]).length,
            p1, BitVec.ofNat 64 (ins[1]).length,
            ps, BitVec.ofNat 64 workLen, ()⟩ m
          (fun vs _ => post ins ⟨vs.1, #[]⟩)
          (fun _ _ _ _ => False)) :
    QbeCallSpec U fn (NativeAbi.buf2Work workLen) dom post := by
  refine ⟨body, hmem, rfl, hdomImp, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hndom := hdomImp ins hdom
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hndom
  have hins2 : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, NativeAbi.buf2Work, NativeAbi.ofBufArgs,
      ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs] at hwfAbi
    omega
  have hsum := nativeArenaDom_sum_scratch hndom rfl
  obtain ⟨p0, b0, p1, b1, inRest, ps, bs, rfl, rfl, hlen0, hlen1, hscrLe,
    ⟨hi, hb0, hb1⟩, hbs, hm'⟩ := arenaUnpack_2_1 hins2 hsum hin hscr hm
  subst hb0; subst hb1
  have hbsLen : bs.length = workLen := by rw [hbs, List.length_replicate]
  have htriple := hwp hdom hi p0 p1 ps (arenaMem inRest) m hlen0 hlen1 hscrLe hm'
  simp only [nativeArgs, NativeAbi.buf2Work, NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec,
    NativeAbi.ofArgs, evalNativeArg, List.toList_toArray, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hbsLen]
  exact wp_mono (fun vs _ h => ⟨#[], ArenaReadsOuts.empty, h⟩) (fun _ _ _ _ h => h)
    (body Val Cont _) m htriple

/-- Build a `QbeCallSpec` for a `NativeAbi.buf2Out scrLen outLen` function (2 inputs + `(ptr, len)`
output scratch). -/
theorem QbeCallSpec.ofBuf2Out
    {U : QbeUnit} {fn : Sym} {scrLen outLen : Nat} {dom : NativeDom} {post : NativePost}
    (hout : outLen ≤ scrLen)
    {body : Func (nativeSig (NativeAbi.buf2Out scrLen outLen).args.toList) [i64]}
    (hmem : (⟨fn, nativeSig (NativeAbi.buf2Out scrLen outLen).args.toList, [i64], body⟩ : Fn) ∈
      U.mod.fns)
    (hdomImp : ∀ ins, dom ins = true →
      nativeArenaDom (NativeAbi.buf2Out scrLen outLen) maxNativeArenaBytes ins = true)
    (hwp : ∀ {ins : NativeInputs}, dom ins = true →
      ∀ (hi : 1 < ins.size) (p0 p1 ps : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64),
        (ins[0]).length ≤ maxNativeArenaBytes →
        (ins[1]).length ≤ maxNativeArenaBytes →
        scrLen ≤ maxNativeArenaBytes →
        (Eq ((ins[0]).At p0) ⋆ Eq ((ins[1]).At p1) ⋆
          Eq ((List.replicate scrLen 0).At ps) ⋆ R) m →
        Func.wp U.env body
          ⟨p0, BitVec.ofNat 64 (ins[0]).length,
            p1, BitVec.ofNat 64 (ins[1]).length,
            ps, BitVec.ofNat 64 scrLen, ()⟩ m
          (fun vs m' => ∃ (outBs : List UInt8) (R' : Mem 64 → Prop),
            outBs.length = outLen ∧ (Eq (outBs.At ps) ⋆ R') m' ∧ post ins ⟨vs.1, #[outBs]⟩)
          (fun _ _ _ _ => False)) :
    QbeCallSpec U fn (NativeAbi.buf2Out scrLen outLen) dom post := by
  refine qbeCallSpec_ofBuf2ScratchOut_core hmem rfl rfl ?_ hdomImp ?_
    (fun p0 len0 p1 len1 ps =>
      ⟨p0, BitVec.ofNat 64 len0, p1, BitVec.ofNat 64 len1, ps, BitVec.ofNat 64 scrLen, ()⟩)
    (fun p0 b0 p1 b1 inRest ps bs hbsLen => by
      simp [nativeArgs, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec,
        NativeAbi.ofArgs, evalNativeArg, List.getD, hbsLen]; rfl)
    hwp
  · simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, NativeAbi.buf2Out,
      NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs, hout]
  · intro ins hndom
    have hwf := NativeAbi.wellFormed_of_guardDom hndom
    simp [NativeAbi.wellFormed, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs] at hwf
    omega

/-- Build a `QbeCallSpec` for a C-style `NativeAbi.outBuf2 scrLen outLen` function
`(outPtr, in0Ptr, in0Len, in1Ptr, in1Len)`. -/
theorem QbeCallSpec.ofOutBuf2
    {U : QbeUnit} {fn : Sym} {scrLen outLen : Nat} {dom : NativeDom} {post : NativePost}
    (hout : outLen ≤ scrLen)
    {body : Func (nativeSig (NativeAbi.outBuf2 scrLen outLen).args.toList) [i64]}
    (hmem : (⟨fn, nativeSig (NativeAbi.outBuf2 scrLen outLen).args.toList, [i64], body⟩ : Fn) ∈
      U.mod.fns)
    (hdomImp : ∀ ins, dom ins = true →
      nativeArenaDom (NativeAbi.outBuf2 scrLen outLen) maxNativeArenaBytes ins = true)
    (hwp : ∀ {ins : NativeInputs}, dom ins = true →
      ∀ (hi : 1 < ins.size) (p0 p1 ps : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64),
        (ins[0]).length ≤ maxNativeArenaBytes →
        (ins[1]).length ≤ maxNativeArenaBytes →
        scrLen ≤ maxNativeArenaBytes →
        (Eq ((ins[0]).At p0) ⋆ Eq ((ins[1]).At p1) ⋆
          Eq ((List.replicate scrLen 0).At ps) ⋆ R) m →
        Func.wp U.env body
          ⟨ps, p0, BitVec.ofNat 64 (ins[0]).length,
            p1, BitVec.ofNat 64 (ins[1]).length, ()⟩ m
          (fun vs m' => ∃ (outBs : List UInt8) (R' : Mem 64 → Prop),
            outBs.length = outLen ∧ (Eq (outBs.At ps) ⋆ R') m' ∧ post ins ⟨vs.1, #[outBs]⟩)
          (fun _ _ _ _ => False)) :
    QbeCallSpec U fn (NativeAbi.outBuf2 scrLen outLen) dom post := by
  refine qbeCallSpec_ofBuf2ScratchOut_core hmem rfl rfl ?_ hdomImp ?_
    (fun p0 len0 p1 len1 ps =>
      ⟨ps, p0, BitVec.ofNat 64 len0, p1, BitVec.ofNat 64 len1, ()⟩)
    (fun p0 b0 p1 b1 inRest ps bs _ => by
      simp [nativeArgs, NativeAbi.outBuf2, NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec,
        NativeAbi.ofArgs, evalNativeArg, List.getD]; rfl)
    hwp
  · simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, NativeAbi.outBuf2,
      NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs, hout]
  · intro ins hndom
    have hwf := NativeAbi.wellFormed_of_guardDom hndom
    simp [NativeAbi.wellFormed, NativeAbi.outBuf2, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs] at hwf
    omega

/-- Build a `QbeCallSpec` for a `NativeAbi.buf1` function (1 read-only `(ptr, len)` input,
no scratch buffers, no output copyback). -/
theorem QbeCallSpec.ofBuf1
    {U : QbeUnit} {fn : Sym} {dom : NativeDom} {post : NativePost}
    {body : Func (nativeSig NativeAbi.buf1.args.toList) [i64]}
    (hmem : (⟨fn, nativeSig NativeAbi.buf1.args.toList, [i64], body⟩ : Fn) ∈ U.mod.fns)
    (hdomImp : ∀ ins, dom ins = true →
      nativeArenaDom NativeAbi.buf1 maxNativeArenaBytes ins = true)
    (hwp : ∀ {ins : NativeInputs}, dom ins = true →
      ∀ (hi : 0 < ins.size) (p0 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64),
        (ins[0]).length ≤ maxNativeArenaBytes →
        (Eq ((ins[0]).At p0) ⋆ R) m →
        Func.wp U.env body ⟨p0, BitVec.ofNat 64 (ins[0]).length, ()⟩ m
          (fun vs _ => post ins ⟨vs.1, #[]⟩)
          (fun _ _ _ _ => False)) :
    QbeCallSpec U fn NativeAbi.buf1 dom post := by
  refine ⟨body, hmem, rfl, hdomImp, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hndom := hdomImp ins hdom
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hndom
  have hins1 : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, NativeAbi.buf1, NativeAbi.ofBufArgs,
      ofBufArgsList, NativeAbi.ofArgs] at hwfAbi
    omega
  have hsum : (ins.toList.map List.length).sum ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hndom)
    simpa [NativeAbi.buf1, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs] using hx
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hlen1 : 1 ≤ inBufs.length := by omega
  have hscr0 : scrBufs.length = 0 := by
    simpa [NativeAbi.buf1, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs] using hscrLen
  rcases scrBufs with _ | ⟨_, _⟩
  · rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
    · simp at hlen1
    · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
      subst hb0
      have hlen0 : (ins[0]).length ≤ maxNativeArenaBytes :=
        array_elem_length_le_of_sum_le hsum (by omega)
      have hm' : (Eq ((ins[0]).At p0) ⋆ arenaMem inRest) m := by
        dsimp only [arenaMem] at hm; rwa [sep_emp] at hm
      have htriple := hwp hdom (by omega) p0 (arenaMem inRest) m hlen0 hm'
      simp only [nativeArgs, NativeAbi.buf1, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
        evalNativeArg, List.toList_toArray, List.getD,
        List.getElem?_cons_zero, Option.getD_some]
      exact wp_mono (fun vs _ h => ⟨#[], ArenaReadsOuts.empty, h⟩)
        (fun _ _ _ _ h => h) (body Val Cont _) m htriple
  · simp at hscr0

/-- Arithmetic bound witness for `nativeArenaDom (NativeAbi.buf2Work workLen)` on 2 inputs. -/
theorem nativeArenaDom_buf2Work_of_le {workLen : Nat} {a b : List UInt8}
    (h : a.length + b.length + workLen ≤ maxNativeArenaBytes) :
    nativeArenaDom (NativeAbi.buf2Work workLen) maxNativeArenaBytes #[a, b] = true := by
  simp only [nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, NativeAbi.buf2Work,
    NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs], ?_⟩
  simp only [NativeAbi.buf2Work, NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec,
    NativeAbi.ofArgs, List.toList_toArray, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  omega

/-- Arithmetic bound witness for `nativeArenaDom (NativeAbi.buf2Out scrLen outLen)` on 2 inputs. -/
theorem nativeArenaDom_buf2Out_of_le {scrLen outLen : Nat} (hout : outLen ≤ scrLen)
    {a b : List UInt8} (h : a.length + b.length + scrLen ≤ maxNativeArenaBytes) :
    nativeArenaDom (NativeAbi.buf2Out scrLen outLen) maxNativeArenaBytes #[a, b] = true := by
  simp only [nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, NativeAbi.buf2Out,
    NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs, hout], ?_⟩
  simp only [NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec,
    NativeAbi.ofArgs, List.toList_toArray, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  omega

private theorem arenaMatchesScratch_two
    {scrBufs : List (BitVec 64 × List UInt8)} {scr0 scr1 : Nat}
    (hscr : ArenaMatchesScratch scrBufs #[scr0, scr1]) :
    ∃ ps0 bs0 ps1 bs1, scrBufs = [(ps0, bs0), (ps1, bs1)] ∧
      bs0 = List.replicate scr0 0 ∧ bs1 = List.replicate scr1 0 := by
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hlen2 : scrBufs.length = 2 := by simpa using hscrLen
  rcases scrBufs with _ | ⟨⟨ps0, bs0⟩, _ | ⟨⟨ps1, bs1⟩, scrRest⟩⟩
  · simp at hlen2
  · simp at hlen2
  · rcases scrRest with _ | ⟨_, _⟩
    · exact ⟨ps0, bs0, ps1, bs1, rfl,
        by simpa using hscrEq 0 (by simp),
        by simpa using hscrEq 1 (by simp)⟩
    · simp at hlen2

/-- Build a `QbeCallSpec` for `NativeAbi.out1Scr1 outLen scrLen` (`(outPtr, workPtr)`). -/
theorem QbeCallSpec.ofOut1Scr1
    {U : QbeUnit} {fn : Sym} {outLen scrLen : Nat} {dom : NativeDom} {post : NativePost}
    {body : Func (nativeSig (NativeAbi.out1Scr1 outLen scrLen).args.toList) [i64]}
    (hmem : (⟨fn, nativeSig (NativeAbi.out1Scr1 outLen scrLen).args.toList, [i64], body⟩ : Fn) ∈
      U.mod.fns)
    (hdomImp : ∀ ins, dom ins = true →
      nativeArenaDom (NativeAbi.out1Scr1 outLen scrLen) maxNativeArenaBytes ins = true)
    (hwp : ∀ {ins : NativeInputs}, dom ins = true →
      ∀ (ps0 ps1 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64),
        outLen + scrLen ≤ maxNativeArenaBytes →
        (Eq ((List.replicate outLen 0).At ps0) ⋆
          Eq ((List.replicate scrLen 0).At ps1) ⋆ R) m →
        Func.wp U.env body ⟨ps0, ps1, ()⟩ m
          (fun vs m' => ∃ (outBs : List UInt8) (R' : Mem 64 → Prop),
            outBs.length = outLen ∧ (Eq (outBs.At ps0) ⋆ R') m' ∧ post ins ⟨vs.1, #[outBs]⟩)
          (fun _ _ _ _ => False)) :
    QbeCallSpec U fn (NativeAbi.out1Scr1 outLen scrLen) dom post := by
  refine ⟨body, hmem, ?_, hdomImp, ?_⟩
  · simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, NativeAbi.out1Scr1,
      NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs _ hscr _ _ m hm
  have hndom := hdomImp ins hdom
  have hsum : (ins.toList.map List.length).sum + (outLen + scrLen) ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hndom)
    simpa [NativeAbi.out1Scr1, NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec,
      NativeAbi.ofArgs] using hx
  obtain ⟨ps0, bs0, ps1, bs1, rfl, hbs0, hbs1⟩ := arenaMatchesScratch_two hscr
  have hm' : (Eq ((List.replicate outLen 0).At ps0) ⋆
      Eq ((List.replicate scrLen 0).At ps1) ⋆ arenaMem inBufs) m := by
    have hm1 : (arenaMem inBufs ⋆ (Eq ((List.replicate outLen 0).At ps0) ⋆
        Eq ((List.replicate scrLen 0).At ps1))) m := by
      simpa [arenaMem, sep_emp, hbs0, hbs1] using hm
    exact sep_ac hm1
  have htriple := hwp hdom ps0 ps1 (arenaMem inBufs) m (by omega) hm'
  have hargs : nativeArgs inBufs [(ps0, bs0), (ps1, bs1)]
      (NativeAbi.out1Scr1 outLen scrLen).args.toList = ⟨ps0, ps1, ()⟩ := by
    simp [nativeArgs, NativeAbi.out1Scr1, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, evalNativeArg, List.getD]; rfl
  rw [hargs]
  refine wp_mono (fun vs m' ⟨outBs, R', houtL, hmOut, hpost⟩ => ?_)
    (fun _ _ _ _ h => h) (body Val Cont _) m htriple
  have hle64 : outBs.length ≤ 2 ^ 64 := by unfold maxNativeArenaBytes at hsum; omega
  have hro : ArenaReadsOuts m' [(ps0, bs0), (ps1, bs1)] #[(0, outLen)] #[outBs] :=
    ArenaReadsOuts.singleton (by simpa [List.getD, houtL] using loadBytes_sep_At hle64 hmOut)
  exact ⟨#[outBs], hro, hpost⟩

/-- Build a `QbeCallSpec` for `NativeAbi.buf1_2Scr scr0Len scr1Len outLen`
(`(outPtr, in0Ptr, in0Len, workPtr)`). -/
theorem QbeCallSpec.ofBuf1_2Scr
    {U : QbeUnit} {fn : Sym} {scr0Len scr1Len outLen : Nat} {dom : NativeDom} {post : NativePost}
    (hout : outLen ≤ scr0Len)
    {body : Func (nativeSig (NativeAbi.buf1_2Scr scr0Len scr1Len outLen).args.toList) [i64]}
    (hmem : (⟨fn, nativeSig (NativeAbi.buf1_2Scr scr0Len scr1Len outLen).args.toList,
      [i64], body⟩ : Fn) ∈ U.mod.fns)
    (hdomImp : ∀ ins, dom ins = true →
      nativeArenaDom (NativeAbi.buf1_2Scr scr0Len scr1Len outLen) maxNativeArenaBytes ins = true)
    (hwp : ∀ {ins : NativeInputs}, dom ins = true →
      ∀ (hi : 0 < ins.size) (p0 ps0 ps1 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64),
        (ins[0]).length ≤ maxNativeArenaBytes →
        scr0Len + scr1Len ≤ maxNativeArenaBytes →
        (Eq ((ins[0]).At p0) ⋆ Eq ((List.replicate scr0Len 0).At ps0) ⋆
          Eq ((List.replicate scr1Len 0).At ps1) ⋆ R) m →
        Func.wp U.env body
          ⟨ps0, p0, BitVec.ofNat 64 (ins[0]).length, ps1, ()⟩ m
          (fun vs m' => ∃ (outBs : List UInt8) (R' : Mem 64 → Prop),
            outBs.length = outLen ∧ (Eq (outBs.At ps0) ⋆ R') m' ∧ post ins ⟨vs.1, #[outBs]⟩)
          (fun _ _ _ _ => False)) :
    QbeCallSpec U fn (NativeAbi.buf1_2Scr scr0Len scr1Len outLen) dom post := by
  refine ⟨body, hmem, ?_, hdomImp, ?_⟩
  · simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, NativeAbi.buf1_2Scr,
      NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs, hout]
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hndom := hdomImp ins hdom
  have hwf := NativeAbi.wellFormed_of_guardDom hndom
  have hins1 : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, NativeAbi.buf1_2Scr, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs] at hwf; omega
  have hsum : (ins.toList.map List.length).sum + (scr0Len + scr1Len) ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hndom)
    simpa [NativeAbi.buf1_2Scr, NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec,
      NativeAbi.ofArgs] using hx
  obtain ⟨ps0, bs0, ps1, bs1, rfl, hbs0, hbs1⟩ := arenaMatchesScratch_two hscr
  rcases hin with ⟨hinLen, hinEq⟩
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen; omega
  · have hb0 : b0 = ins[0]'(Nat.lt_of_lt_of_le (by decide) hins1) :=
      hinEq 0 (Nat.lt_of_lt_of_le (by decide) hins1)
    clear hinLen hinEq
    subst hb0
    have hlen0 : (ins[0]).length ≤ maxNativeArenaBytes :=
      array_elem_length_le_of_sum_le (by omega) (by omega)
    have hm' : (Eq ((ins[0]).At p0) ⋆ Eq ((List.replicate scr0Len 0).At ps0) ⋆
        Eq ((List.replicate scr1Len 0).At ps1) ⋆ arenaMem inRest) m := by
      dsimp only [arenaMem] at hm; rw [sep_emp, hbs0, hbs1] at hm; exact sep_ac hm
    have htriple := hwp hdom (by omega) p0 ps0 ps1 (arenaMem inRest) m hlen0 (by omega) hm'
    have hargs : nativeArgs ((p0, ins[0]) :: inRest) [(ps0, bs0), (ps1, bs1)]
        (NativeAbi.buf1_2Scr scr0Len scr1Len outLen).args.toList =
        ⟨ps0, p0, BitVec.ofNat 64 (ins[0]).length, ps1, ()⟩ := by
      simp [nativeArgs, NativeAbi.buf1_2Scr, NativeAbi.ofBufArgs, ofBufArgsList,
        pushScratchSpec, NativeAbi.ofArgs, evalNativeArg, List.getD]; rfl
    rw [hargs]
    refine wp_mono (fun vs m' ⟨outBs, R', houtL, hmOut, hpost⟩ => ?_)
      (fun _ _ _ _ h => h) (body Val Cont _) m htriple
    have hle64 : outBs.length ≤ 2 ^ 64 := by unfold maxNativeArenaBytes at hsum; omega
    have hro : ArenaReadsOuts m' [(ps0, bs0), (ps1, bs1)] #[(0, outLen)] #[outBs] :=
      ArenaReadsOuts.singleton (by simpa [List.getD, houtL] using loadBytes_sep_At hle64 hmOut)
    exact ⟨#[outBs], hro, hpost⟩

/-- Build a `QbeCallSpec` for `NativeAbi.buf2_2Scr scr0Len scr1Len outLen`
(`(outPtr, in0Ptr, in0Len, in1Ptr, in1Len, workPtr)` — 6-arg C ABI). -/
theorem QbeCallSpec.ofBuf2_2Scr
    {U : QbeUnit} {fn : Sym} {scr0Len scr1Len outLen : Nat} {dom : NativeDom} {post : NativePost}
    (hout : outLen ≤ scr0Len)
    {body : Func (nativeSig (NativeAbi.buf2_2Scr scr0Len scr1Len outLen).args.toList) [i64]}
    (hmem : (⟨fn, nativeSig (NativeAbi.buf2_2Scr scr0Len scr1Len outLen).args.toList,
      [i64], body⟩ : Fn) ∈ U.mod.fns)
    (hdomImp : ∀ ins, dom ins = true →
      nativeArenaDom (NativeAbi.buf2_2Scr scr0Len scr1Len outLen) maxNativeArenaBytes ins = true)
    (hwp : ∀ {ins : NativeInputs}, dom ins = true →
      ∀ (hi : 1 < ins.size) (p0 p1 ps0 ps1 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64),
        (ins[0]).length ≤ maxNativeArenaBytes →
        (ins[1]).length ≤ maxNativeArenaBytes →
        scr0Len + scr1Len ≤ maxNativeArenaBytes →
        (Eq ((ins[0]).At p0) ⋆ Eq ((ins[1]).At p1) ⋆ Eq ((List.replicate scr0Len 0).At ps0) ⋆
          Eq ((List.replicate scr1Len 0).At ps1) ⋆ R) m →
        Func.wp U.env body
          ⟨ps0, p0, BitVec.ofNat 64 (ins[0]).length, p1, BitVec.ofNat 64 (ins[1]).length,
            ps1, ()⟩ m
          (fun vs m' => ∃ (outBs : List UInt8) (R' : Mem 64 → Prop),
            outBs.length = outLen ∧ (Eq (outBs.At ps0) ⋆ R') m' ∧ post ins ⟨vs.1, #[outBs]⟩)
          (fun _ _ _ _ => False)) :
    QbeCallSpec U fn (NativeAbi.buf2_2Scr scr0Len scr1Len outLen) dom post := by
  refine ⟨body, hmem, ?_, hdomImp, ?_⟩
  · simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, NativeAbi.buf2_2Scr,
      NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs, hout]
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hndom := hdomImp ins hdom
  have hwf := NativeAbi.wellFormed_of_guardDom hndom
  have hins2 : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, NativeAbi.buf2_2Scr, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs] at hwf; omega
  have hsum : (ins.toList.map List.length).sum + (scr0Len + scr1Len) ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hndom)
    simpa [NativeAbi.buf2_2Scr, NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec,
      NativeAbi.ofArgs] using hx
  obtain ⟨ps0, bs0, ps1, bs1, rfl, hbs0, hbs1⟩ := arenaMatchesScratch_two hscr
  rcases hin with ⟨hinLen, hinEq⟩
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen; omega
  · simp at hinLen; omega
  · have hb0 : b0 = ins[0]'(Nat.lt_of_lt_of_le (by decide) hins2) :=
      hinEq 0 (Nat.lt_of_lt_of_le (by decide) hins2)
    have hb1 : b1 = ins[1]'(Nat.lt_of_lt_of_le (by decide) hins2) :=
      hinEq 1 (Nat.lt_of_lt_of_le (by decide) hins2)
    clear hinLen hinEq
    subst hb0; subst hb1
    have hlen0 : (ins[0]).length ≤ maxNativeArenaBytes :=
      array_elem_length_le_of_sum_le (by omega) (by omega)
    have hlen1 : (ins[1]).length ≤ maxNativeArenaBytes :=
      array_elem_length_le_of_sum_le (by omega) (by omega)
    have hm' : (Eq ((ins[0]).At p0) ⋆ Eq ((ins[1]).At p1) ⋆
        Eq ((List.replicate scr0Len 0).At ps0) ⋆ Eq ((List.replicate scr1Len 0).At ps1) ⋆
        arenaMem inRest) m := by
      dsimp only [arenaMem] at hm; rw [sep_emp, hbs0, hbs1] at hm; exact sep_ac hm
    have htriple := hwp hdom (by omega) p0 p1 ps0 ps1 (arenaMem inRest) m hlen0 hlen1
      (by omega) hm'
    have hargs : nativeArgs ((p0, ins[0]) :: (p1, ins[1]) :: inRest) [(ps0, bs0), (ps1, bs1)]
        (NativeAbi.buf2_2Scr scr0Len scr1Len outLen).args.toList =
        ⟨ps0, p0, BitVec.ofNat 64 (ins[0]).length, p1, BitVec.ofNat 64 (ins[1]).length,
          ps1, ()⟩ := by
      simp [nativeArgs, NativeAbi.buf2_2Scr, NativeAbi.ofBufArgs, ofBufArgsList,
        pushScratchSpec, NativeAbi.ofArgs, evalNativeArg, List.getD]; rfl
    rw [hargs]
    refine wp_mono (fun vs m' ⟨outBs, R', houtL, hmOut, hpost⟩ => ?_)
      (fun _ _ _ _ h => h) (body Val Cont _) m htriple
    have hle64 : outBs.length ≤ 2 ^ 64 := by unfold maxNativeArenaBytes at hsum; omega
    have hro : ArenaReadsOuts m' [(ps0, bs0), (ps1, bs1)] #[(0, outLen)] #[outBs] :=
      ArenaReadsOuts.singleton (by simpa [List.getD, houtL] using loadBytes_sep_At hle64 hmOut)
    exact ⟨#[outBs], hro, hpost⟩

end

end LeanQbe.T.Exec
