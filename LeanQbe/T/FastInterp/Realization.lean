/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.ParallelCompile
public import LeanQbe.T.Exec.Core
public import LeanQbe.T.Exec.Abi
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.FastInterp.Pack64Lemmas
import LeanQbe.T.FastInterp.RB64.E2ELemmas

/-!
# Universal Pure-Bytecode `FastInterpRealization` (`LeanQbe.T.FastInterp.Realization`)

Pure-bytecode verified execution realization (`Type 0`, `<= std3`, `0` custom axioms,
`0` `LeanQbeNative`, `0` `JIT` code-mapping, `0` ISA, `0` `Lean` meta imports) for any extern-free
`U : QbeUnit`:
1. `FiCompileOpts`, `compileAutoPar`, `buildProgFnIndex`, `FastInterpRealization U`, and
   `FastInterpRealization.compile`: compiles, slot-allocates (`slotAllocPar`), fuses (`fusePar`),
   packs (`packProg`), and translation-validates (`checkPacked = true`) `U.mod` **once** across
   all exported symbols, all `0..6`-arg `NativeAbi`s, and all dynamic scratch capacities.
2. `arenaTotalBytes`, `initArenaBase0`, `evalArgsBase0`, `extractOutsBase0`, `extractProbesBase0`:
   universal contiguous base-0 linear-memory marshaling (`O(N)` single-allocation `copySlice` +
   doubling `fiZerosBA`, `O(k)` scalar argument/offset computation without `ByteArray → List UInt8`
   allocation).
3. `FastInterpRealization.runChecked`, `runChecked_returns`, `runChecked_post_sized`: fuel-free,
   zero-bounds-check `Pack64VM` (`runPackedSafe`) execution of any `P : NativeProc` (`P.unit = U`)
   directly discharging `P.Returns` (`<= std3`, `0` axioms, `0` per-call `checkPacked`).
4. `FastInterpRealization.MayReturn` & `FastInterpRealization.toExecCert`: instantiates the shared
   backend-agnostic `ExecCert U` contract (`<= std3`).
5. `FiProcGuard U`, `FastInterpRealization.toCompiledProgram`, and `loadFastInterpProgram`:
   projects `FastInterpRealization U` to the shared universe-0 `CompiledProgram` handle (running
   fuel-free `runPackedSafe` whenever a `FiProcGuard U` matches and pure flat-frame `VM.stepSafe`
   with verified `O(1)` step-safety checking on arbitrary untyped `runRaw` / `probe` calls).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec

/-! ## 1. Compilation Options, `compileAutoPar`, & `FastInterpRealization U` (`Type 0`) -/

/-- Compiler frontend selector for pure-bytecode `FastInterp` lowering.
- `.rb64` (default): verified native `QBE IR → RB64 → RB64.slotAlloc → RB64.optProg (checkProgOpt) →
  Prog.toFI` pipeline (`RB64.compileModuleOpt[Par]`, zero `.legacy` fallback).
- `.legacy`: legacy direct `TFlat → FastInterp.Instr` compiler (`FastInterp.compile`) +
  legacy `FastInterp.slotAlloc` + `FastInterp.fuse`. -/
public inductive FiFrontend where
  | legacy
  | rb64
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Options controlling pure-bytecode `FastInterp` lowering (compiled once at handle load). -/
public structure FiCompileOpts where
  useSlotAlloc : Bool := true
  useFuse : Bool := true
  useParallel : Bool := true
  frontend : FiFrontend := .rb64
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Compile `M` using `Task.spawn`-parallel `compilePar` when `M.fns.length ≥ defaultParThreshold`
and sequential `compile` otherwise, paired with `res = compile M` via `compilePar_eq`
(`<= std3`). -/
@[expose] public def compileAutoPar (M : Module) :
    { res : Except CompileError Prog // res = compile M } :=
  if M.fns.length ≥ defaultParThreshold then
    ⟨compilePar M, compilePar_eq M⟩
  else
    ⟨compile M, rfl⟩

/-- Compile `M` through the verified RB64 frontend (`QbeToRB64.compileModulePar ≫ RB64.lowerPar`)
when `M.fns.length ≥ defaultParThreshold` and sequential `RB64.compileModuleToLIR` otherwise,
paired with `res = RB64.compileModuleToLIR M` (`<= std3`). -/
public def compileAutoParRB64 (M : Module) :
    { res : Except RB64.PipelineError Prog // res = RB64.compileModuleToLIR M } :=
  if M.fns.length ≥ defaultParThreshold then
    ⟨RB64.compileModuleToLIRPar M defaultParWorkers defaultParThreshold,
      RB64.compileModuleToLIRPar_eq M defaultParWorkers defaultParThreshold⟩
  else
    ⟨RB64.compileModuleToLIR M, rfl⟩

/-- Compile and natively optimize `M` through `RB64S`
(`QbeToRB64.compileModule[Par] ≫ RB64.slotAlloc[Par] ≫ RB64.optProg[Par] ≫ Prog.toFI`),
paired with `res = RB64.compileModuleOpt M useSlotAlloc useBlockOpt true` (`<= std3`). -/
public def compileAutoParRB64Opt (M : Module) (useSlotAlloc useBlockOpt : Bool) :
    { res : Except CompileError Prog //
      res = RB64.compileModuleOpt M useSlotAlloc useBlockOpt true } :=
  if M.fns.length ≥ defaultParThreshold then
    ⟨RB64.compileModuleOptPar M useSlotAlloc useBlockOpt true defaultParWorkers defaultParThreshold,
      RB64.compileModuleOptPar_eq M useSlotAlloc useBlockOpt true
        defaultParWorkers defaultParThreshold⟩
  else
    ⟨RB64.compileModuleOpt M useSlotAlloc useBlockOpt true, rfl⟩

/-- Internal structural accumulator for `buildProgFnIndex`. -/
@[expose] public def buildProgFnIndexLoop (names : Array String) (i : Nat)
    (m : Std.HashMap String Nat) : Std.HashMap String Nat :=
  if h : i < names.size then
    let nm := names[i]
    let m' := if m.contains nm then m else m.insert nm i
    buildProgFnIndexLoop names (i + 1) m'
  else
    m
termination_by names.size - i

/-- Build an `O(1)` first-occurrence symbol-to-index table matching `Prog.findFn`. -/
@[expose] public def buildProgFnIndex (P : Prog) : Std.HashMap String Nat :=
  buildProgFnIndexLoop P.fnNames 0 (Std.HashMap.emptyWithCapacity P.fnNames.size)

/-- **Pure-bytecode verified realization of `U : QbeUnit` (`Type 0`, `<= std3`, `0` axioms).**
Compiles, slot-allocates, fuses, packs, and validates `U.mod` **ONCE** for ALL exported functions,
ALL `0..6`-arg `NativeAbi`s, and ALL dynamic scratch capacities `workLen`.
Lives in `Type 0` (`U` is a parameter, not a field) so it stores directly in `IO.Ref` /
`Std.Mutex` / `CompiledProgram` without universe-erasing closures. -/
public structure FastInterpRealization (U : QbeUnit) : Type where
  prog : Prog
  packed : PackedProg
  fnIndex : Std.HashMap String Nat
  noExterns : U.mod.externs = []
  verified : VerifiedModProp U.mod prog
  checked : checkPacked prog packed = true

private def packVerifiedMod (U : QbeUnit) (hext : U.mod.externs = [])
    (vm : VerifiedMod) (hM : vm.M = U.mod) :
    Except ExecError (FastInterpRealization U) :=
  let pp := vm.pack64
  if hchk : checkPacked vm.P pp = true then
    .ok {
      prog := vm.P
      packed := pp
      fnIndex := buildProgFnIndex vm.P
      noExterns := hext
      verified := hM ▸ vm.hMod
      checked := hchk
    }
  else
    .error (.compileFailed "checkPacked failed after packProg")

private def finishRealization (U : QbeUnit) (hext : U.mod.externs = [])
    (opts : FiCompileOpts) (vm0 : VerifiedMod) (hM : vm0.M = U.mod) :
    Except ExecError (FastInterpRealization U) :=
  packVerifiedMod U hext (vm0.slotAllocFuseOpt opts.useSlotAlloc opts.useFuse opts.useParallel) hM

private def compileLegacyRealization (U : QbeUnit) (hext : U.mod.externs = [])
    (opts : FiCompileOpts) : Except ExecError (FastInterpRealization U) :=
  let ⟨cRes, hcEq⟩ :=
    if opts.useParallel then compileAutoPar U.mod else ⟨FastInterp.compile U.mod, rfl⟩
  match cRes, hcEq with
  | .error e, _ => .error (.compileFailed (reprStr e))
  | .ok _, hcEq' => finishRealization U hext opts (VerifiedMod.ofCompile hcEq'.symm) rfl

private def compileRB64Realization (U : QbeUnit) (hext : U.mod.externs = [])
    (opts : FiCompileOpts) : Except ExecError (FastInterpRealization U) :=
  let ⟨rRes, hrEq⟩ :=
    if opts.useParallel then compileAutoParRB64Opt U.mod opts.useSlotAlloc opts.useFuse
    else ⟨RB64.compileModuleOpt U.mod opts.useSlotAlloc opts.useFuse true, rfl⟩
  match rRes, hrEq with
  | .error e, _ => .error (.compileFailed (reprStr e))
  | .ok _, hrEq' => packVerifiedMod U hext (VerifiedMod.ofRB64Opt hrEq'.symm) rfl

/-- Compile, optimize, pack (`packProg`), and translation-validate (`checkPacked = true`) `U.mod`
ONCE into a `FastInterpRealization U`. Defaults to the strict native `RB64S` pipeline
(`QbeToRB64.compileModule[Par] ≫ RB64.slotAlloc[Par] ≫ RB64.optProg[Par] ≫ Prog.toFI ≫ Pack64`)
with zero `.legacy` fallback. -/
public def FastInterpRealization.compile (U : QbeUnit) (hext : U.mod.externs = [])
    (opts : FiCompileOpts := {}) : Except ExecError (FastInterpRealization U) :=
  match opts.frontend with
  | .legacy => compileLegacyRealization U hext opts
  | .rb64 => compileRB64Realization U hext opts

/-- Compile `U.mod` through the verified `RB64S` pipeline strictly (no legacy fallback) into a
`FastInterpRealization U` (`<= std3`). -/
public def FastInterpRealization.compileRB64Strict (U : QbeUnit) (hext : U.mod.externs = [])
    (opts : FiCompileOpts := { frontend := .rb64 }) :
    Except ExecError (FastInterpRealization U) :=
  compileRB64Realization U hext opts

/-! ## 2. Universal Base-0 Contiguous Multi-Buffer Arena Marshaling (`0..6` Args) -/

@[expose] public section

/-- Total byte size of contiguous base-0 linear memory `in_0 ++ ... ++ zeros(scr_0) ++ ...`. -/
def arenaTotalBytes (inputs : Array ByteArray) (scratch : ScratchSpec) : Nat :=
  inputs.foldl (fun acc b => acc + b.size) 0 + scratch.foldl (· + ·) 0

/-- Append `src` onto `dest` via `ByteArray.copySlice` (reuses `dest`'s pre-reserved capacity
in-place when `RC(dest) = 1`). -/
def appendSliceFast (dest src : ByteArray) : ByteArray :=
  if src.size == 0 then dest else src.copySlice 0 dest dest.size src.size false

/-- Build contiguous base-0 linear memory `in_0 ++ ... ++ in_{k-1} ++ zeros(∑ scratch)` in `O(N)`
via single capacity allocation + `copySlice` + doubling `fiZerosBA` (preserving `RC = 1`). -/
def initArenaBase0 (inputs : Array ByteArray) (scratch : ScratchSpec) : ByteArray :=
  let scrTotal := scratch.foldl (· + ·) 0
  let total := inputs.foldl (fun acc b => acc + b.size) 0 + scrTotal
  let acc0 := ByteArray.emptyWithCapacity total
  let acc1 := inputs.foldl appendSliceFast acc0
  if scrTotal == 0 then acc1 else appendSliceFast acc1 (fiZerosBA scrTotal)

/-- Base-0 byte offset of buffer `idx` in a list of buffer byte sizes starting at `base`
(returns `0` out-of-bounds to match `(layoutBufs ...).getD idx (0#64, [])`). -/
def bufOffsetList (base : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => base
  | sz :: rest, i + 1 => bufOffsetList (base + sz) rest i

/-- Byte length of buffer `idx` in a list of buffer byte sizes (`0` out-of-bounds). -/
def bufLenList : List Nat → Nat → Nat
  | [], _ => 0
  | sz :: _, 0 => sz
  | _ :: rest, i + 1 => bufLenList rest i

/-- Evaluate one `NativeArg` against base-0 input and scratch buffer size tables. -/
def evalArgBase0 (inSizes scrSizes : List Nat) (inTotal : Nat) : NativeArg → UInt64
  | .imm v => v
  | .ptr i => UInt64.ofNat (bufOffsetList 0 inSizes i)
  | .len i => UInt64.ofNat (bufLenList inSizes i)
  | .scratchPtr j => UInt64.ofNat (bufOffsetList inTotal scrSizes j)
  | .scratchLen j => UInt64.ofNat (bufLenList scrSizes j)

/-- Evaluate `abi.args` against the exact base-0 offsets of `inputs` and `abi.scratch`. -/
def evalArgsBase0 (inputs : Array ByteArray) (abi : NativeAbi) : List UInt64 :=
  let inSizes := inputs.toList.map ByteArray.size
  let scrSizes := abi.scratch.toList
  let inTotal := inputs.foldl (fun acc b => acc + b.size) 0
  abi.args.toList.map (evalArgBase0 inSizes scrSizes inTotal)

/-- Extract `[off .. off + len)` from `mem'` (`ByteArray.empty` when `len = 0`). -/
def extractSliceBase0 (mem' : ByteArray) (off len : Nat) : ByteArray :=
  if len == 0 then ByteArray.empty else mem'.extract off (off + len)

/-- Read back all `abi.outs : Array (Nat × Nat)` slices from final linear memory `mem'`. -/
def extractOutsBase0 (mem' : ByteArray) (inputs : Array ByteArray)
    (abi : NativeAbi) : Array ByteArray :=
  let scrSizes := abi.scratch.toList
  let inTotal := inputs.foldl (fun acc b => acc + b.size) 0
  abi.outs.map fun (j, len) =>
    extractSliceBase0 mem' (bufOffsetList inTotal scrSizes j) len

/-- Read back dynamic `ExecProbeSlices` `(scratchIdx, byteOff, byteLen)` with bounds checking. -/
def extractProbesBase0 (mem' : ByteArray) (inputs : Array ByteArray)
    (scratch : ScratchSpec) (reads : ExecProbeSlices) : Except ExecError (Array ByteArray) := do
  let scrSizes := scratch.toList
  let inTotal := inputs.foldl (fun acc b => acc + b.size) 0
  let mut out : Array ByteArray := Array.emptyWithCapacity reads.size
  for (idx, off, len) in reads do
    match scratch[idx]? with
    | none => throw (.badProbe idx off len 0)
    | some cap =>
      if off + len > cap then
        throw (.badProbe idx off len cap)
      let base := bufOffsetList inTotal scrSizes idx
      out := out.push (extractSliceBase0 mem' (base + off) len)
  return out

end

/-! ## 3. Base-0 Layout, Argument Encoding, & Output Extraction Proofs (`<= std3`) -/

private theorem emptyWithCapacity_eq_empty (n : Nat) :
    ByteArray.emptyWithCapacity n = ByteArray.empty := by
  apply ByteArray.ext
  exact Array.ext' rfl

private theorem appendSliceFast_eq_append (dest src : ByteArray) :
    appendSliceFast dest src = dest ++ src := by
  unfold appendSliceFast
  by_cases h0 : src.size = 0
  · have hb : (src.size == 0) = true := beq_iff_eq.mpr h0
    simp only [hb, ↓reduceIte]
    have hsrc : src = ByteArray.empty := by
      apply ByteArray.ext_getElem
      · rw [h0]; rfl
      · intro i hi; omega
    subst hsrc
    apply ByteArray.ext_getElem
    · simp
    · intro i _ _; simp
  · have hb : (src.size == 0) = false := beq_false_of_ne h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [ByteArray.copySlice_eq_append]
    have hex1 : dest.extract 0 dest.size = dest := ByteArray.extract_zero_size
    have hex2 : src.extract 0 (0 + src.size) = src := by
      simp [Nat.zero_add]
    have hex3 : dest.extract (dest.size + min src.size (src.data.size - 0)) dest.data.size =
        ByteArray.empty := by
      apply ByteArray.ext_getElem
      · rw [ByteArray.size_extract]; change min dest.size dest.size - _ = 0; omega
      · intro i hi; rw [ByteArray.size_extract] at hi
        change i < min dest.size dest.size - _ at hi; omega
    rw [hex1, hex2, hex3]
    apply ByteArray.ext_getElem
    · simp
    · intro i _ hi2
      exact ByteArray.getElem_append_left hi2

private theorem foldl_append_toList :
    ∀ (xs : List ByteArray) (acc : ByteArray),
      (xs.foldl (fun d s => d ++ s) acc).data.toList =
        acc.data.toList ++ (xs.map (·.data.toList)).flatten
  | [], acc => by simp
  | b :: bs, acc => by
    simp only [List.foldl_cons, List.map_cons, List.flatten_cons]
    rw [foldl_append_toList bs (acc ++ b)]
    simp [List.append_assoc]

private theorem foldl_nat_add_eq_sum :
    ∀ (xs : List Nat) (init : Nat), xs.foldl (· + ·) init = init + xs.sum
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, List.sum_cons]
    rw [foldl_nat_add_eq_sum xs (init + x), Nat.add_assoc]

private theorem foldl_ba_size_eq_sum_list :
    ∀ (xs : List ByteArray) (init : Nat),
      xs.foldl (fun acc b => acc + b.size) init = init + (xs.map ByteArray.size).sum
  | [], init => by simp
  | b :: bs, init => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [foldl_ba_size_eq_sum_list bs (init + b.size), Nat.add_assoc]

private theorem list_replicate_add {α : Type} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem ba_append_data_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  simp

private theorem scratch_flatten_eq_replicate :
    ∀ (ns : List Nat),
      (ns.map fun n => List.replicate n (0 : UInt8)).flatten = List.replicate ns.sum 0
  | [] => rfl
  | n :: ns => by
    simp only [List.map_cons, List.flatten_cons, List.sum_cons, list_replicate_add]
    rw [scratch_flatten_eq_replicate ns]

private theorem initArenaBase0_data_toList (inputs : Array ByteArray) (scratch : ScratchSpec) :
    (initArenaBase0 inputs scratch).data.toList =
      ((baInputs inputs).toList ++
        scratch.toList.map (fun n => List.replicate n (0 : UInt8))).flatten := by
  dsimp only [initArenaBase0]
  have hscrSum : scratch.foldl (· + ·) 0 = scratch.toList.sum := by
    rw [← Array.foldl_toList, foldl_nat_add_eq_sum, Nat.zero_add]
  have hfold : inputs.foldl appendSliceFast (ByteArray.emptyWithCapacity
        (inputs.foldl (fun acc b => acc + b.size) 0 + scratch.foldl (· + ·) 0)) =
      inputs.toList.foldl (fun d s => d ++ s) ByteArray.empty := by
    rw [emptyWithCapacity_eq_empty, ← Array.foldl_toList]
    congr 1; funext d s; exact appendSliceFast_eq_append d s
  rw [hfold, List.flatten_append, scratch_flatten_eq_replicate, ← hscrSum]
  have hinList : (baInputs inputs).toList = inputs.toList.map (·.data.toList) := by
    simp [baInputs]
  rw [hinList]
  by_cases h0 : scratch.foldl (· + ·) 0 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, List.replicate_zero, List.append_nil]
    simpa using foldl_append_toList inputs.toList ByteArray.empty
  · have hb : (scratch.foldl (· + ·) 0 == 0) = false := beq_false_of_ne h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte, appendSliceFast_eq_append,
      fiZerosBA_eq_zeroBytes, ba_append_data_toList, zeroBytes_data_toList]
    have hf := foldl_append_toList inputs.toList ByteArray.empty
    simpa using congrArg (· ++ List.replicate (scratch.foldl (· + ·) 0) 0) hf

public theorem initArenaBase0_size (inputs : Array ByteArray) (scratch : ScratchSpec) :
    (initArenaBase0 inputs scratch).size = arenaTotalBytes inputs scratch := by
  have hlen : (initArenaBase0 inputs scratch).data.toList.length =
      (initArenaBase0 inputs scratch).size := Array.length_toList
  rw [← hlen, initArenaBase0_data_toList, List.length_flatten, List.map_append, List.sum_append]
  unfold arenaTotalBytes
  have hin : ((baInputs inputs).toList.map List.length).sum =
      inputs.foldl (fun acc b => acc + b.size) 0 := by
    rw [← Array.foldl_toList, foldl_ba_size_eq_sum_list, Nat.zero_add]
    simp only [baInputs, Array.toList_map, List.map_map]
    rfl
  have hsc : ((scratch.toList.map fun n => List.replicate n (0 : UInt8)).map List.length).sum =
      scratch.foldl (· + ·) 0 := by
    rw [← Array.foldl_toList, foldl_nat_add_eq_sum, Nat.zero_add]
    simp [List.map_map, Function.comp_def]
  rw [hin, hsc]

private theorem layoutBufs_getD_spec (base : Nat) (bss : List (List UInt8)) (i : Nat) :
    ((layoutBufs (BitVec.ofNat 64 base) bss).getD i (0#64, [])).1 =
      BitVec.ofNat 64 (bufOffsetList base (bss.map List.length) i) ∧
    ((layoutBufs (BitVec.ofNat 64 base) bss).getD i (0#64, [])).2.length =
      bufLenList (bss.map List.length) i := by
  induction bss generalizing base i with
  | nil => simp [layoutBufs, bufOffsetList, bufLenList]
  | cons bs rest ih =>
    cases i with
    | zero => simp [layoutBufs, bufOffsetList, bufLenList, List.getD]
    | succ k =>
      have hadd : BitVec.ofNat 64 base + BitVec.ofNat 64 bs.length =
          BitVec.ofNat 64 (base + bs.length) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      simpa [layoutBufs, bufOffsetList, bufLenList, List.getD, hadd] using
        ih (base + bs.length) k

private theorem u64_ofBitVec_ofNat64 (n : Nat) :
    UInt64.ofBitVec (BitVec.ofNat 64 n) = UInt64.ofNat n := by
  apply UInt64.eq_of_toBitVec_eq; rfl

private theorem encTup_nativeArgs_eq (inBufs scrBufs : List (BitVec 64 × List UInt8)) :
    ∀ (args : List NativeArg),
      encTup (nativeArgs inBufs scrBufs args) =
        args.map (fun a => UInt64.ofBitVec (evalNativeArg inBufs scrBufs a))
  | [] => rfl
  | a :: rest => by
    show encVal (t := i64) (evalNativeArg inBufs scrBufs a) ::
        encTup (nativeArgs inBufs scrBufs rest) =
      UInt64.ofBitVec (evalNativeArg inBufs scrBufs a) ::
        rest.map (fun x => UInt64.ofBitVec (evalNativeArg inBufs scrBufs x))
    rw [encTup_nativeArgs_eq inBufs scrBufs rest]
    congr 1
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simp [encVal]

private theorem encTup_nativeArgs_base0 (inputs : Array ByteArray) (abi : NativeAbi) :
    let inList := (baInputs inputs).toList
    let scrList := abi.scratch.toList.map (fun n => List.replicate n (0 : UInt8))
    let inBufs := layoutBufs 0#64 inList
    let scrBufs := layoutBufs (BitVec.ofNat 64 inList.flatten.length) scrList
    encTup (nativeArgs inBufs scrBufs abi.args.toList) = evalArgsBase0 inputs abi := by
  intro inList scrList inBufs scrBufs
  rw [encTup_nativeArgs_eq]
  unfold evalArgsBase0
  have hinSizes : inList.map List.length = inputs.toList.map ByteArray.size := by
    simp only [inList, baInputs, Array.toList_map, List.map_map]
    rfl
  have hscrSizes : scrList.map List.length = abi.scratch.toList := by
    simp [scrList, List.map_map, Function.comp_def]
  have hinTot : inList.flatten.length = inputs.foldl (fun acc b => acc + b.size) 0 := by
    rw [list_flatten_length_eq_sum, hinSizes, ← Array.foldl_toList,
      foldl_ba_size_eq_sum_list, Nat.zero_add]
  apply List.map_congr_left
  intro a _
  cases a with
  | imm v => rfl
  | ptr i =>
    have h := (layoutBufs_getD_spec 0 inList i).1
    dsimp only [evalNativeArg, evalArgBase0]
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl] at *
    rw [h, hinSizes, u64_ofBitVec_ofNat64]
  | len i =>
    have h := (layoutBufs_getD_spec 0 inList i).2
    dsimp only [evalNativeArg, evalArgBase0]
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl] at *
    rw [h, hinSizes, u64_ofBitVec_ofNat64]
  | scratchPtr j =>
    have h := (layoutBufs_getD_spec inList.flatten.length scrList j).1
    dsimp only [evalNativeArg, evalArgBase0]
    rw [h, hscrSizes, hinTot, u64_ofBitVec_ofNat64]
  | scratchLen j =>
    have h := (layoutBufs_getD_spec inList.flatten.length scrList j).2
    dsimp only [evalNativeArg, evalArgBase0]
    rw [h, hscrSizes, u64_ofBitVec_ofNat64]

private theorem bufOffsetList_add_le_sum :
    ∀ (base : Nat) (sizes : List Nat) (j : Nat) (hj : j < sizes.length) (len : Nat),
      len ≤ sizes[j] → bufOffsetList base sizes j + len ≤ base + sizes.sum
  | _, [], _, hj, _, _ => nomatch hj
  | base, sz :: rest, 0, _, len, hle => by
    simp only [bufOffsetList, List.getElem_cons_zero, List.sum_cons] at hle ⊢
    omega
  | base, sz :: rest, k + 1, hj, len, hle => by
    simp only [bufOffsetList, List.getElem_cons_succ, List.sum_cons] at hle ⊢
    have ih := bufOffsetList_add_le_sum (base + sz) rest k (Nat.lt_of_succ_lt_succ hj) len hle
    omega

private theorem extractSliceBase0_of_loadBytes {mem' : ByteArray} {m' : Mem 64}
    {off len : Nat} {outBs : List UInt8}
    (href : MemRefines mem' m') (hsz : mem'.size < USize.size)
    (hfit : off + len ≤ mem'.size)
    (hload : m'.loadBytes (BitVec.ofNat 64 off) len = some outBs) :
    (extractSliceBase0 mem' off len).data.toList = outBs := by
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
  unfold extractSliceBase0
  by_cases h0 : len = 0
  · subst h0
    rw [mem_loadBytes_def] at hload
    simp only [List.range_zero, List.map_nil, List.mapM_nil, Option.pure_def,
      Option.some.injEq] at hload
    subst hload
    rfl
  · have hk : 1 ≤ len := Nat.pos_of_ne_zero h0
    have hbeq : (len == 0) = false := beq_false_of_ne h0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, hslice⟩ := memRefines_loadBytes href hsz hk hload
    have hoffNat : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hoffNat] at hslice
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      show (off + len) - off = len by omega,
      ← baSlice_eq_drop_take mem' off len hfit, hslice]

private theorem extractOutsBase0_of_arenaReadsOuts {mem' : ByteArray} {m' : Mem 64}
    (inputs : Array ByteArray) (abi : NativeAbi) {outs : NativeOutputs}
    (href : MemRefines mem' m')
    (hmemEq : mem'.size = arenaTotalBytes inputs abi.scratch)
    (hFit : arenaTotalBytes inputs abi.scratch < USize.size)
    (hwfOuts : abi.outsWellFormed = true)
    (hro : ArenaReadsOuts m'
      (layoutBufs (BitVec.ofNat 64 ((baInputs inputs).toList.flatten.length))
        (abi.scratch.toList.map (fun n => List.replicate n (0 : UInt8))))
      abi.outs outs) :
    (extractOutsBase0 mem' inputs abi).map (·.data.toList) = outs := by
  obtain ⟨hlenOuts, hgetOuts⟩ := hro
  apply Array.ext
  · simp [extractOutsBase0, hlenOuts]
  · intro k hk1 hk2
    have hk : k < abi.outs.size := by simpa [extractOutsBase0] using hk1
    obtain ⟨hj, hlenLe⟩ := NativeAbi.outsWellFormed_bound hwfOuts hk
    have hload := hgetOuts k hk
    let inList := (baInputs inputs).toList
    let scrList := abi.scratch.toList.map (fun n => List.replicate n (0 : UInt8))
    have hinTot : inList.flatten.length = inputs.foldl (fun acc b => acc + b.size) 0 := by
      rw [list_flatten_length_eq_sum, ← Array.foldl_toList, foldl_ba_size_eq_sum_list,
        Nat.zero_add]
      simp only [inList, baInputs, Array.toList_map, List.map_map]
      rfl
    have hscrSizes : scrList.map List.length = abi.scratch.toList := by
      simp [scrList, List.map_map, Function.comp_def]
    have hptr := (layoutBufs_getD_spec inList.flatten.length scrList abi.outs[k].1).1
    rw [hscrSizes] at hptr
    dsimp only [inList, scrList] at hptr
    rw [hptr] at hload
    rw [hinTot] at hload
    have hjList : abi.outs[k].1 < abi.scratch.toList.length := by simpa using hj
    have hsumEq : inputs.foldl (fun acc b => acc + b.size) 0 + abi.scratch.toList.sum =
        arenaTotalBytes inputs abi.scratch := by
      have hsc : abi.scratch.foldl (· + ·) 0 = abi.scratch.toList.sum := by
        rw [← Array.foldl_toList, foldl_nat_add_eq_sum, Nat.zero_add]
      unfold arenaTotalBytes
      rw [hsc]
    have hoffFit : bufOffsetList (inputs.foldl (fun acc b => acc + b.size) 0)
        abi.scratch.toList abi.outs[k].1 + abi.outs[k].2 ≤ mem'.size := by
      rw [hmemEq, ← hsumEq]
      exact bufOffsetList_add_le_sum _ abi.scratch.toList abi.outs[k].1 hjList abi.outs[k].2
        (by simpa using hlenLe)
    have hex := extractSliceBase0_of_loadBytes href (hmemEq ▸ hFit) hoffFit hload
    simpa [extractOutsBase0] using hex

/-! ## 4. Core `QbeCallSpec` -> Base-0 `VM.SafeHalts` & `P.Returns` Soundness (`<= std3`) -/

private theorem encTup_ret1_i64 (r : Tup Val [i64]) :
    encTup r = [UInt64.ofBitVec r.1] := by
  rcases r with ⟨v, ⟨⟩⟩
  simp only [encTup, encVal]
  congr 1
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp

private theorem qbeCallSpec_vm_eval {U : QbeUnit} (fi : FastInterpRealization U)
    {fnNm : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hspec : QbeCallSpec U fnNm abi dom post)
    (inputs : Array ByteArray)
    (hdom : dom (baInputs inputs) = true)
    (hFit : arenaTotalBytes inputs abi.scratch < USize.size) :
    let entryIdx := (fi.prog.findFn fnNm).getD 0
    let entryInfo := fi.prog.fns[entryIdx]?.getD default
    let mem0 := initArenaBase0 inputs abi.scratch
    let s0 := initVMState entryInfo (evalArgsBase0 inputs abi) mem0
    ∃ (hs : VM.SafeHalts fi.prog s0),
      fi.prog.findFn fnNm = some entryIdx ∧
      fi.prog.fns[entryIdx]? = some entryInfo ∧
      let res := VM.runSafe fi.prog s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      ∃ (rc : UInt64),
        res.1 = [rc] ∧
        post (baInputs inputs)
          ⟨rc.toBitVec, (extractOutsBase0 res.2 inputs abi).map (·.data.toList)⟩ := by
  intro entryIdx entryInfo mem0 s0
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
  obtain ⟨body, hmemFn, hsw, _, hwp⟩ := hspec
  let fn : Fn := ⟨fnNm, nativeSig abi.args.toList, [i64], body⟩
  change fn ∈ U.mod.fns at hmemFn
  let inList : List (List UInt8) := (baInputs inputs).toList
  let scrList : List (List UInt8) := abi.scratch.toList.map (fun n => List.replicate n (0 : UInt8))
  let scrPtr0 : BitVec 64 := BitVec.ofNat 64 inList.flatten.length
  let inBufs := layoutBufs 0#64 inList
  let scrBufs := layoutBufs scrPtr0 scrList
  have htotLen : (inList ++ scrList).flatten.length = arenaTotalBytes inputs abi.scratch := by
    have hlen : (initArenaBase0 inputs abi.scratch).data.toList.length =
        (initArenaBase0 inputs abi.scratch).size := Array.length_toList
    rw [← initArenaBase0_data_toList inputs abi.scratch, hlen, initArenaBase0_size]
  have hinFlatLe : inList.flatten.length ≤ (inList ++ scrList).flatten.length := by
    simp [List.flatten_append]
  have hscrPtr0Nat : scrPtr0.toNat = inList.flatten.length := by
    dsimp only [scrPtr0]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hinMatch : ArenaMatchesInputs inBufs (baInputs inputs) :=
    ⟨by simp [inBufs, inList, layoutBufs_length], fun i hi => by
      have h := layoutBufs_getElem_snd 0#64 inList i (by simpa [inList] using hi)
      simpa [inBufs, inList] using h⟩
  have hscrMatch : ArenaMatchesScratch scrBufs abi.scratch :=
    ⟨by simp [scrBufs, scrList, layoutBufs_length], fun j hj => by
      have h := layoutBufs_getElem_snd scrPtr0 scrList j (by simpa [scrList] using hj)
      simpa [scrBufs, scrList] using h⟩
  have hnwIn : ArenaNoWrap inBufs :=
    layoutBufs_noWrap 0#64 inList (by change 0 + inList.flatten.length < 2 ^ 64; omega)
  have hnwScr : ArenaNoWrap scrBufs :=
    layoutBufs_noWrap scrPtr0 scrList (by
      rw [hscrPtr0Nat]
      have hfl : (inList ++ scrList).flatten.length =
          inList.flatten.length + scrList.flatten.length := by
        simp [List.flatten_append]
      omega)
  let m0 : Mem 64 := ((inList ++ scrList).flatten).At 0#64
  have hm0 : (arenaMem inBufs ⋆ arenaMem scrBufs) m0 := by
    have h1 := layoutBufs_arenaMem 0#64 (inList ++ scrList) (by omega)
    have h0add : (0#64 : BitVec 64) + BitVec.ofNat 64 inList.flatten.length = scrPtr0 := by
      simp [scrPtr0]
    rw [layoutBufs_append, h0add, arenaMem_append] at h1
    exact h1
  have hwp0 := hwp (baInputs inputs) hdom inBufs scrBufs hinMatch hscrMatch hnwIn hnwScr m0 hm0
  unfold Func.wp at hwp0
  rcases List.mem_iff_append.mp hmemFn with ⟨pre, postFns, hsplit⟩
  have ⟨hwfFn, hcalls, _⟩ := U.modOk.fnsOk pre fn postFns hsplit
  have hwpMod : Func.wp (Env.ofModule U.mod U.env) fn.body
      (nativeArgs inBufs scrBufs abi.args.toList) m0
      (fun rets m' => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' scrBufs abi.outs outs ∧
        post (baInputs inputs) ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) :=
    wp_env_agree_of_callsOk
      (hwfFn Val (fun _ => Unit) Cont (fun _ => Unit)
        (nativeArgs inBufs scrBufs abi.args.toList) (Tup.units _))
      hcalls (fun g as bs hmem_g _ _ _ _ hg => ⟨by
        rcases List.mem_append.mp hmem_g with hp | he
        · exact List.mem_append_left _ (by
            rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
        · exact List.mem_append_right _ he, hg⟩)
      m0 hwp0
  haveI := fi.verified.noStackAlloc
  obtain ⟨fuel, rets, m', hrun, outs, hro, hpost⟩ :=
    interpFn_terminates_of_wp U.modOk fi.noExterns hmemFn hwpMod
  obtain ⟨steps, hrunAVM⟩ := fi.verified.compileSound hmemFn hrun
  rw [encTup_nativeArgs_base0 inputs abi, encTup_ret1_i64 rets] at hrunAVM
  obtain ⟨idx', info', hfind', hpfns', harEq⟩ := fi.verified.fnSpec hmemFn
  have hFind : fi.prog.findFn fnNm = some entryIdx := by
    dsimp only [entryIdx, fn] at hfind' ⊢; simp [hfind']
  have hidxEq : entryIdx = idx' := Option.some.inj (hFind.symm.trans hfind')
  have hEntry : fi.prog.fns[entryIdx]? = some entryInfo := by
    dsimp only [entryInfo]; rw [hidxEq]; simp [hpfns']
  have hinfoEq : entryInfo = info' := Option.some.inj ((hidxEq ▸ hEntry).symm.trans hpfns')
  have hargsLen : (evalArgsBase0 inputs abi).length ≤ entryInfo.arity.toNat := by
    rw [hinfoEq, harEq]
    dsimp only [fn, nativeSig, evalArgsBase0]
    simp
  have hmem0Sz : mem0.size < USize.size := by
    dsimp only [mem0]; rw [initArenaBase0_size]; exact hFit
  have hmem0Ref : MemRefines mem0 m0 := by
    have hr := byteArray_refines_at0 mem0 hmem0Sz
    dsimp only [mem0, m0, inList, scrList] at hr ⊢
    rwa [initArenaBase0_data_toList] at hr
  have hRel := stateRel_of_init fi.verified.wf fi.verified.closed hFind hEntry
    hargsLen hmem0Sz hmem0Ref
  obtain ⟨hs, hrs, href'⟩ := vm_refines fi.verified.wf hRel hrunAVM
  refine ⟨hs, hFind, hEntry, UInt64.ofBitVec rets.1, hrs, ?_⟩
  have hszAfter : (VM.runSafe fi.prog s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs).2.size =
      arenaTotalBytes inputs abi.scratch := by
    rw [runSafe_mem_size hs]; exact initArenaBase0_size inputs abi.scratch
  have houtsEq := extractOutsBase0_of_arenaReadsOuts inputs abi href' hszAfter hFit
    (NativeAbi.outsWellFormed_of_scratchWellFormed hsw) hro
  exact houtsEq.symm ▸ hpost

private def runPackedOrVm {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (s0 : VM.State) (hs : VM.SafeHalts P s0) : List UInt64 × ByteArray :=
  if _hlt : s0.mem.size.toUInt64 < (0x10000000000 : UInt64) then
    runPackedSafe P pp hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
  else
    VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs

private theorem runPackedOrVm_eq_runSafe {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) (s0 : VM.State) (hs : VM.SafeHalts P s0) :
    runPackedOrVm hchk s0 hs =
      VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs := by
  unfold runPackedOrVm
  split
  · next hlt =>
    exact runPackedSafe_eq_runSafe_u64 P pp hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs hlt
  · rfl

/-! ## 5. Universal Fuel-Free Proof-Carrying Execution (`runChecked` & `toExecCert`) -/

/-- Execute ANY verified `P : NativeProc` (`P.unit = U`) via pre-validated `Pack64VM`
(`runPackedSafe`, zero fuel, zero per-call `checkPacked`, zero `Classical.choose`). -/
public def FastInterpRealization.runChecked {U : QbeUnit} (fi : FastInterpRealization U)
    (P : NativeProc) (hU : P.unit = U) (inputs : Array ByteArray)
    (hdom : P.dom (inputs.map (·.data.toList)) = true)
    (hFit : arenaTotalBytes inputs P.abi.scratch < USize.size) :
    UInt64 × Array ByteArray :=
  let entryIdx := (fi.prog.findFn P.fn).getD 0
  let entryInfo := fi.prog.fns[entryIdx]?.getD default
  let mem0 := initArenaBase0 inputs P.abi.scratch
  let s0 := initVMState entryInfo (evalArgsBase0 inputs P.abi) mem0
  have hs : VM.SafeHalts fi.prog s0 :=
    (qbeCallSpec_vm_eval fi (hU ▸ P.spec) inputs hdom hFit).1
  let res := runPackedOrVm fi.checked s0 hs
  (res.1.headD 0, extractOutsBase0 res.2 inputs P.abi)

/-- **THE Universal FastInterp Soundness Theorem (`<= std3`, `0` custom axioms!):**
For ANY `NativeProc` `P` over `U` (`0..6` args, any `NativeAbi`), `fi.runChecked` ALWAYS produces
a `P.Returns` observation — immediately discharging ANY downstream theorem written against
`P.Returns` or `P.post`. -/
public theorem FastInterpRealization.runChecked_returns {U : QbeUnit}
    (fi : FastInterpRealization U) (P : NativeProc) (hU : P.unit = U)
    (inputs : Array ByteArray)
    (hdom : P.dom (inputs.map (·.data.toList)) = true)
    (hFit : arenaTotalBytes inputs P.abi.scratch < USize.size) :
    let res := fi.runChecked P hU inputs hdom hFit
    P.Returns (inputs.map (·.data.toList)) ⟨res.1.toBitVec, res.2.map (·.data.toList)⟩ := by
  refine ⟨hdom, fun post' hspec' => ?_⟩
  let entryIdx := (fi.prog.findFn P.fn).getD 0
  let entryInfo := fi.prog.fns[entryIdx]?.getD default
  let mem0 := initArenaBase0 inputs P.abi.scratch
  let s0 := initVMState entryInfo (evalArgsBase0 inputs P.abi) mem0
  have hs0 : VM.SafeHalts fi.prog s0 :=
    (qbeCallSpec_vm_eval fi (hU ▸ P.spec) inputs hdom hFit).1
  obtain ⟨hs', _, _, rc, hrs', hpost'⟩ :=
    qbeCallSpec_vm_eval fi (hU ▸ hspec') inputs hdom hFit
  have heq : runPackedOrVm fi.checked s0 hs0 =
      VM.runSafe fi.prog s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs' :=
    (runPackedOrVm_eq_runSafe fi.checked s0 hs0).trans (runSafe_irrel hs0 hs')
  dsimp only [FastInterpRealization.runChecked]
  change post' (baInputs inputs)
    ⟨((runPackedOrVm fi.checked s0 hs0).1.headD 0).toBitVec,
      (extractOutsBase0 (runPackedOrVm fi.checked s0 hs0).2 inputs P.abi).map (·.data.toList)⟩
  rw [heq, hrs']
  exact hpost'

/-- Bridge lemma: mapping `SizedBytes.toByteArray` then `toList` recovers `sizedInputs`. -/
public theorem baInputs_map_sizedBytes (sbs : Array SizedBytes) :
    (sbs.map SizedBytes.toByteArray).map (·.data.toList) = sizedInputs sbs := by
  simp [sizedInputs, Array.map_map, Function.comp_def, SizedBytes.toByteArray_data_toList]

/-- Bridge lemma: `inputsToByteArrays` is a right-inverse of `baInputs`. -/
public theorem baInputs_inputsToByteArrays (ins : NativeInputs) :
    (inputsToByteArrays ins).map (·.data.toList) = ins := by
  simp [inputsToByteArrays, Array.map_map, Function.comp_def]

/-- One-line `SizedBytes` corollary for kernel reflection theorems (e.g. `GrindCheckers/*`). -/
public theorem FastInterpRealization.runChecked_post_sized {U : QbeUnit}
    (fi : FastInterpRealization U) (P : NativeProc) (hU : P.unit = U)
    (sbs : Array SizedBytes)
    (hdom : P.dom (sizedInputs sbs) = true)
    (hFit : arenaTotalBytes (sbs.map SizedBytes.toByteArray) P.abi.scratch < USize.size) :
    let res := fi.runChecked P hU (sbs.map SizedBytes.toByteArray)
      (by rwa [baInputs_map_sizedBytes]) hFit
    P.post (sizedInputs sbs) ⟨res.1.toBitVec, res.2.map (·.data.toList)⟩ := by
  intro res
  have hpost : P.post ((sbs.map SizedBytes.toByteArray).map (·.data.toList))
      ⟨res.1.toBitVec, res.2.map (·.data.toList)⟩ :=
    NativeProc.post_of_returns (fi.runChecked_returns P hU (sbs.map SizedBytes.toByteArray)
      (by rwa [baInputs_map_sizedBytes]) hFit)
  rwa [baInputs_map_sizedBytes] at hpost

/-- Direct `Pack64VM` operational relation of `fi : FastInterpRealization U` (when the contiguous
base-0 arena fits `< USize.size`). -/
@[expose] public def FastInterpRealization.PackedMayReturn {U : QbeUnit}
    (fi : FastInterpRealization U) (fn : Sym) (abi : NativeAbi)
    (ins : NativeInputs) (obs : NativeObs) : Prop :=
  ∃ (entryIdx : Nat) (entryInfo : FnInfo) (hs : VM.SafeHalts fi.prog
      (initVMState entryInfo (evalArgsBase0 (inputsToByteArrays ins) abi)
        (initArenaBase0 (inputsToByteArrays ins) abi.scratch))),
    fi.prog.findFn fn = some entryIdx ∧
    fi.prog.fns[entryIdx]? = some entryInfo ∧
    let mem0 := initArenaBase0 (inputsToByteArrays ins) abi.scratch
    let s0 := initVMState entryInfo (evalArgsBase0 (inputsToByteArrays ins) abi) mem0
    let res :=
      if _hlt : s0.mem.size.toUInt64 < (0x10000000000 : UInt64) then
        runPackedSafe fi.prog fi.packed fi.checked s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      else
        VM.runSafe fi.prog s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
    obs = ⟨(res.1.headD 0).toBitVec,
      (extractOutsBase0 res.2 (inputsToByteArrays ins) abi).map (·.data.toList)⟩

/-- Operational relation of `fi : FastInterpRealization U` across all `nativeArenaDom`-valid
inputs (`<= 2^40` B), reducing directly to `fi.PackedMayReturn` whenever
`arenaTotalBytes (inputsToByteArrays ins) abi.scratch < USize.size` (always true on 64-bit targets)
while remaining total without assuming `USize.size = 2^64`. -/
@[expose] public def FastInterpRealization.MayReturn {U : QbeUnit}
    (fi : FastInterpRealization U) (fn : Sym) (abi : NativeAbi)
    (ins : NativeInputs) (obs : NativeObs) : Prop :=
  fi.PackedMayReturn fn abi ins obs ∨
  (¬ arenaTotalBytes (inputsToByteArrays ins) abi.scratch < USize.size ∧
    ∃ hspec : QbeCallSpec U fn abi (fun ins' => decide (ins' = ins)) (fun _ _ => True),
      NativeProc.Returns
        ⟨U, fn, abi, (fun ins' => decide (ins' = ins)), (fun _ _ => True), hspec⟩
        ins obs)

private theorem inputsToByteArrays_baInputs (inputs : Array ByteArray) :
    inputsToByteArrays (baInputs inputs) = inputs := by
  apply Array.ext
  · simp [inputsToByteArrays, baInputs]
  · intro i hi1 hi2
    simp [inputsToByteArrays, baInputs]

/-- Every `fi.runChecked` execution directly witnesses `fi.MayReturn`. -/
public theorem FastInterpRealization.mayReturn_of_runChecked {U : QbeUnit}
    (fi : FastInterpRealization U) (P : NativeProc) (hU : P.unit = U)
    (inputs : Array ByteArray)
    (hdom : P.dom (inputs.map (·.data.toList)) = true)
    (hFit : arenaTotalBytes inputs P.abi.scratch < USize.size) :
    let res := fi.runChecked P hU inputs hdom hFit
    fi.MayReturn P.fn P.abi (inputs.map (·.data.toList))
      ⟨res.1.toBitVec, res.2.map (·.data.toList)⟩ := by
  obtain ⟨hs, hFind, hEntry, _⟩ := qbeCallSpec_vm_eval fi (hU ▸ P.spec) inputs hdom hFit
  left
  unfold FastInterpRealization.PackedMayReturn
  have hba : inputsToByteArrays (inputs.map (·.data.toList)) = inputs :=
    inputsToByteArrays_baInputs inputs
  simp only [hba]
  refine ⟨(fi.prog.findFn P.fn).getD 0, fi.prog.fns[(fi.prog.findFn P.fn).getD 0]?.getD default,
    hs, hFind, hEntry, rfl⟩

/-- When the contiguous arena fits `< USize.size`, `fi.MayReturn` is equivalent to
`fi.PackedMayReturn`. -/
public theorem FastInterpRealization.mayReturn_iff_of_fit {U : QbeUnit}
    (fi : FastInterpRealization U) {fn : Sym} {abi : NativeAbi}
    {ins : NativeInputs} {obs : NativeObs}
    (hFit : arenaTotalBytes (inputsToByteArrays ins) abi.scratch < USize.size) :
    fi.MayReturn fn abi ins obs ↔ fi.PackedMayReturn fn abi ins obs := by
  unfold FastInterpRealization.MayReturn
  constructor
  · rintro (hp | ⟨hnot, _⟩)
    · exact hp
    · exact False.elim (hnot hFit)
  · exact Or.inl

/-- **Instantiate the shared `ExecCert U` contract directly from `FastInterpRealization U`
(`<= std3`, `0` custom axioms)!** -/
@[expose] public def FastInterpRealization.toExecCert {U : QbeUnit}
    (fi : FastInterpRealization U) : ExecCert U where
  exports := U.mod.fns.map Fn.name
  mayReturn := fi.MayReturn
  sound := by
    intro P hU _ ins obs hdom hmay
    subst hU
    rcases hmay with ⟨entryIdx, entryInfo, hs, hFind, hEntry, hobs⟩ | ⟨_, _, hret⟩
    · have hFit : arenaTotalBytes (inputsToByteArrays ins) P.abi.scratch < USize.size := by
        have hm := hs.safeStep.hmem
        simpa [initVMState, initArenaBase0_size] using hm
      have hdomBA : P.dom (baInputs (inputsToByteArrays ins)) = true := by
        simpa [baInputs, baInputs_inputsToByteArrays] using hdom
      refine ⟨hdom, fun post' hspec' => ?_⟩
      obtain ⟨hs', hFind', hEntry', rc, hrs', hpost'⟩ :=
        qbeCallSpec_vm_eval fi hspec' (inputsToByteArrays ins) hdomBA hFit
      have hidxEq : entryIdx = (fi.prog.findFn P.fn).getD 0 := by
        have := Option.some.inj (hFind.symm.trans hFind'); exact this
      subst hidxEq
      have hinfoEq : entryInfo = fi.prog.fns[(fi.prog.findFn P.fn).getD 0]?.getD default :=
        Option.some.inj (hEntry.symm.trans hEntry')
      subst hinfoEq
      let s0 := initVMState (fi.prog.fns[(fi.prog.findFn P.fn).getD 0]?.getD default)
        (evalArgsBase0 (inputsToByteArrays ins) P.abi)
        (initArenaBase0 (inputsToByteArrays ins) P.abi.scratch)
      have heq : runPackedOrVm fi.checked s0 hs =
          VM.runSafe fi.prog s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs' :=
        (runPackedOrVm_eq_runSafe fi.checked s0 hs).trans (runSafe_irrel hs hs')
      have hobs' : obs = ⟨((runPackedOrVm fi.checked s0 hs).1.headD 0).toBitVec,
          (extractOutsBase0 (runPackedOrVm fi.checked s0 hs).2 (inputsToByteArrays ins)
            P.abi).map (·.data.toList)⟩ := hobs
      rw [hobs', heq, hrs']
      simpa [baInputs, baInputs_inputsToByteArrays] using hpost'
    · exact ⟨hdom, fun post' hs' =>
        hret.2 post' (QbeCallSpec.monoDom (fun _ hd => by
          have heq : _ = ins := of_decide_eq_true hd
          subst heq; exact hdom) hs')⟩
  total := by
    intro P hU _ ins hdom
    subst hU
    by_cases hFit : arenaTotalBytes (inputsToByteArrays ins) P.abi.scratch < USize.size
    · have hdomBA : P.dom ((inputsToByteArrays ins).map (·.data.toList)) = true := by
        rwa [baInputs_inputsToByteArrays]
      let res := fi.runChecked P rfl (inputsToByteArrays ins) hdomBA hFit
      have hmay := fi.mayReturn_of_runChecked P rfl (inputsToByteArrays ins) hdomBA hFit
      rw [baInputs_inputsToByteArrays] at hmay
      exact ⟨⟨res.1.toBitVec, res.2.map (·.data.toList)⟩, hmay⟩
    · have hspec1 : QbeCallSpec P.unit P.fn P.abi
          (fun ins' => decide (ins' = ins)) (fun _ _ => True) :=
        QbeCallSpec.monoDom (fun _ hd => by
          have heq : _ = ins := of_decide_eq_true hd
          subst heq; exact hdom) (P.spec.mono (fun _ _ _ _ => trivial))
      let P1 : NativeProc :=
        ⟨P.unit, P.fn, P.abi, (fun ins' => decide (ins' = ins)), (fun _ _ => True), hspec1⟩
      haveI : ModuleNoStackAlloc P1.unit.mod := fi.verified.noStackAlloc
      obtain ⟨obs, hret, _⟩ := interpModule_exists_returns (P := P1) (ins := ins)
        fi.noExterns (by simp [P1])
      exact ⟨obs, Or.inr ⟨hFit, hspec1, hret⟩⟩

/-! ## 6. `FiProcGuard` (`Type 0`) & Checked Bytecode VM Runner for `CompiledProgram` -/

/-- Universe-0 (`Type 0`) `QbeCallSpec` guard enabling zero-fuel `Pack64VM` (`runPackedSafe`)
dispatch inside `CompiledProgram.runRaw` whenever `(fn, abi, inputs)` matches a verified
`NativeProc` or polymorphic `NativeProc` family. -/
public structure FiProcGuard (U : QbeUnit) : Type where
  fn : String
  check : (abi : NativeAbi) → (inputs : Array ByteArray) →
    Option (PLift (QbeCallSpec U fn abi
      (fun ins => decide (ins = baInputs inputs)) (fun _ _ => True)))

/-- Build a `FiProcGuard U` from any `P : NativeProc` (`hU : P.unit = U`). -/
@[expose] public def FiProcGuard.ofProc {U : QbeUnit} (P : NativeProc) (hU : P.unit = U) :
    FiProcGuard U where
  fn := P.fn
  check abi inputs :=
    if habi : abi = P.abi then
      if hdom : P.dom (baInputs inputs) = true then
        some ⟨habi ▸ QbeCallSpec.monoDom (fun _ hd => by
          have heq := of_decide_eq_true hd; subst heq; exact hdom)
          ((hU ▸ P.spec).mono (fun _ _ _ _ => trivial))⟩
      else none
    else none

/-- Build an `O(k)` length-only `FiProcGuard U` from a `NativeProc` whose domain is
`nativeArenaDom P.abi maxBytes` (zero `ByteArray → List UInt8` conversion at runtime). -/
@[expose] public def FiProcGuard.ofArenaProc {U : QbeUnit} (P : NativeProc) (hU : P.unit = U)
    (maxBytes : Nat := maxNativeArenaBytes)
    (hdomEq : P.dom = nativeArenaDom P.abi maxBytes := by rfl) : FiProcGuard U where
  fn := P.fn
  check abi inputs :=
    if habi : abi = P.abi then
      if hba : nativeArenaDomBA P.abi inputs maxBytes = true then
        have hdom : P.dom (baInputs inputs) = true := hdomEq ▸ nativeArenaDom_of_ba hba
        some ⟨habi ▸ QbeCallSpec.monoDom (fun _ hd => by
          have heq := of_decide_eq_true hd; subst heq; exact hdom)
          ((hU ▸ P.spec).mono (fun _ _ _ _ => trivial))⟩
      else none
    else none

private local instance instDecidableSlotOk (hi : ByteArray) (s : Slot) :
    Decidable (Frame.SlotOk hi s) :=
  inferInstanceAs (Decidable (s.toNat * 8 + 7 < hi.size))

/-- `O(1)` decision procedure for `Frame.SliceOk hi base count`. -/
private def checkSliceOk (hi : ByteArray) (base count : UInt16) :
    Option (PLift (Frame.SliceOk hi base count)) :=
  if h1 : base.toNat + count.toNat ≤ 65536 then
    if hc0 : count.toNat = 0 then
      some ⟨⟨h1, fun _ hi' => by omega⟩⟩
    else if hlast : (base.toNat + (count.toNat - 1)) * 8 + 7 < hi.size then
      some ⟨⟨h1, fun i hi' => by
        have hle : base.toNat + i ≤ base.toNat + (count.toNat - 1) := by omega
        have hmul : (base.toNat + i) * 8 ≤ (base.toNat + (count.toNat - 1)) * 8 :=
          Nat.mul_le_mul_right 8 hle
        omega⟩⟩
    else none
  else none

/-- `O(1)` decision procedure for `VM.InstrSafe P s ins` (used when `CompiledProgram.runRaw` is
invoked without a matching `FiProcGuard`). -/
private def checkInstrSafe (P : Prog) (s : VM.State) (hhi : s.hi.size < USize.size) :
    (ins : Instr) → Option (PLift (VM.InstrSafe P s ins))
  | .addM d a b _ | .subM d a b _ | .mulM d a b _
  | .and d a b | .or d a b | .xor d a b
  | .shlM d a b _ _ | .lshr d a b _ | .ashr d a b _ _
  | .rotl d a b _ _ | .rotr d a b _ _
  | .cmp _ d a b _ | .udiv0 d a b | .sdiv0 d a b _ _ =>
    if h : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b then some ⟨h⟩ else none
  | .negM d a _ | .notM d a _ | .addI d a _ _ | .subI d a _ _ | .mulI d a _ _
  | .andI d a _ | .orI d a _ | .xorI d a _
  | .shlI d a _ _ | .lshrI d a _ | .ashrI d a _ _ _
  | .rotlI d a _ _ _ | .rotrI d a _ _ _
  | .mov d a | .cmpI _ d a _ _ | .zext d a | .sext d a _ _ | .trunc d a _
  | .clz d a _ | .ctz d a _ | .popcnt d a | .bswap d a _
  | .jeq d a _ | .jne d a _ | .jult d a _ | .juge d a _ | .incjlt d a _ =>
    if h : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a then some ⟨h⟩ else none
  | .movI d _ | .stackAddr d _ | .jnz d _ | .jeqI d _ _ | .jneI d _ _
  | .jtst d _ _ | .jntst d _ _ | .jsgt8 d _ | .jslt8 d _ =>
    if h : Frame.SlotOk s.hi d then some ⟨h⟩ else none
  | .select d c a b | .umulw d c a b _ _ | .smulw d c a b _ _ _ =>
    if h : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi c ∧ Frame.SlotOk s.hi a ∧
        Frame.SlotOk s.hi b then some ⟨h⟩ else none
  | .addc d0 d1 a b c _ _ | .subb d0 d1 a b c _ =>
    if h : Frame.SlotOk s.hi d0 ∧ Frame.SlotOk s.hi d1 ∧ Frame.SlotOk s.hi a ∧
        Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi c then some ⟨h⟩ else none
  | .jmp _ => some ⟨trivial⟩
  | .trap => none
  | .udiv d a b =>
    if hs : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b then
      if hnz : Frame.get s.hi b hs.2.2 hhi ≠ 0 then
        some ⟨⟨hs.1, hs.2.1, hs.2.2, fun _ _ => hnz⟩⟩
      else none
    else none
  | .urem d a b =>
    if hs : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b then
      if hnz : Frame.get s.hi b hs.2.2 hhi ≠ 0 then
        some ⟨⟨hs.1, hs.2.1, hs.2.2, fun _ _ => hnz⟩⟩
      else none
    else none
  | .sdiv d a b sh m =>
    if hs : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b then
      if hok : (evalSdiv sh m (Frame.get s.hi a hs.2.1 hhi)
          (Frame.get s.hi b hs.2.2 hhi)).isSome = true then
        some ⟨⟨hs.1, hs.2.1, hs.2.2, fun _ _ _ => hok⟩⟩
      else none
    else none
  | .srem d a b sh m =>
    if hs : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b then
      if hok : (evalSrem sh m (Frame.get s.hi a hs.2.1 hhi)
          (Frame.get s.hi b hs.2.2 hhi)).isSome = true then
        some ⟨⟨hs.1, hs.2.1, hs.2.2, fun _ _ _ => hok⟩⟩
      else none
    else none
  | .ld1 d a _ =>
    if hs : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a then
      if hb : (Frame.get s.hi a hs.2 hhi).toUSize.toNat < s.mem.size then
        some ⟨⟨hs.1, hs.2, fun _ _ => hb⟩⟩
      else none
    else none
  | .ld2 d a _ =>
    if hs : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a then
      if hb : (Frame.get s.hi a hs.2 hhi).toUSize.toNat + 1 < s.mem.size then
        some ⟨⟨hs.1, hs.2, fun _ _ => hb⟩⟩
      else none
    else none
  | .ld4 d a _ =>
    if hs : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a then
      if hb : (Frame.get s.hi a hs.2 hhi).toUSize.toNat + 3 < s.mem.size then
        some ⟨⟨hs.1, hs.2, fun _ _ => hb⟩⟩
      else none
    else none
  | .ld8 d a _ =>
    if hs : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a then
      if hb : (Frame.get s.hi a hs.2 hhi).toUSize.toNat + 7 < s.mem.size then
        some ⟨⟨hs.1, hs.2, fun _ _ => hb⟩⟩
      else none
    else none
  | .ldBool d a =>
    if hs : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a then
      if hb : (Frame.get s.hi a hs.2 hhi).toUSize.toNat < s.mem.size then
        if hle : ld1 s.mem (Frame.get s.hi a hs.2 hhi).toUSize hb ≤ 1 then
          some ⟨⟨hs.1, hs.2, fun _ _ => ⟨hb, hle⟩⟩⟩
        else none
      else none
    else none
  | .st1 v a =>
    if hs : Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi a then
      if hb : (Frame.get s.hi a hs.2 hhi).toUSize.toNat < s.mem.size then
        some ⟨⟨hs.1, hs.2, fun _ _ => hb⟩⟩
      else none
    else none
  | .st2 v a =>
    if hs : Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi a then
      if hb : (Frame.get s.hi a hs.2 hhi).toUSize.toNat + 1 < s.mem.size then
        some ⟨⟨hs.1, hs.2, fun _ _ => hb⟩⟩
      else none
    else none
  | .st4 v a =>
    if hs : Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi a then
      if hb : (Frame.get s.hi a hs.2 hhi).toUSize.toNat + 3 < s.mem.size then
        some ⟨⟨hs.1, hs.2, fun _ _ => hb⟩⟩
      else none
    else none
  | .st8 v a =>
    if hs : Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi a then
      if hb : (Frame.get s.hi a hs.2 hhi).toUSize.toNat + 7 < s.mem.size then
        some ⟨⟨hs.1, hs.2, fun _ _ => hb⟩⟩
      else none
    else none
  | .ld4x d b i disp _ =>
    if hs : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i then
      if hb : (Frame.get s.hi b hs.2.1 hhi + (Frame.get s.hi i hs.2.2 hhi <<< 2) +
          disp).toUSize.toNat + 3 < s.mem.size then
        some ⟨⟨hs.1, hs.2.1, hs.2.2, fun _ _ _ => hb⟩⟩
      else none
    else none
  | .st4x v b i disp =>
    if hs : Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i then
      if hb : (Frame.get s.hi b hs.2.1 hhi + (Frame.get s.hi i hs.2.2 hhi <<< 2) +
          disp).toUSize.toNat + 3 < s.mem.size then
        some ⟨⟨hs.1, hs.2.1, hs.2.2, fun _ _ _ => hb⟩⟩
      else none
    else none
  | .ld1x d b i disp _ =>
    if hs : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i then
      if hb : (Frame.get s.hi b hs.2.1 hhi + Frame.get s.hi i hs.2.2 hhi +
          disp).toUSize.toNat < s.mem.size then
        some ⟨⟨hs.1, hs.2.1, hs.2.2, fun _ _ _ => hb⟩⟩
      else none
    else none
  | .st1x v b i disp =>
    if hs : Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i then
      if hb : (Frame.get s.hi b hs.2.1 hhi + Frame.get s.hi i hs.2.2 hhi +
          disp).toUSize.toNat < s.mem.size then
        some ⟨⟨hs.1, hs.2.1, hs.2.2, fun _ _ _ => hb⟩⟩
      else none
    else none
  | .ld8d d b disp _ =>
    if hs : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi b then
      if hb : (Frame.get s.hi b hs.2 hhi + disp).toUSize.toNat + 7 < s.mem.size then
        some ⟨⟨hs.1, hs.2, fun _ _ => hb⟩⟩
      else none
    else none
  | .st8d v b disp =>
    if hs : Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi b then
      if hb : (Frame.get s.hi b hs.2 hhi + disp).toUSize.toNat + 7 < s.mem.size then
        some ⟨⟨hs.1, hs.2, fun _ _ => hb⟩⟩
      else none
    else none
  | .ld8x d b i disp _ =>
    if hs : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i then
      if hb : (Frame.get s.hi b hs.2.1 hhi + (Frame.get s.hi i hs.2.2 hhi <<< 3) +
          disp).toUSize.toNat + 7 < s.mem.size then
        some ⟨⟨hs.1, hs.2.1, hs.2.2, fun _ _ _ => hb⟩⟩
      else none
    else none
  | .st8x v b i disp =>
    if hs : Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i then
      if hb : (Frame.get s.hi b hs.2.1 hhi + (Frame.get s.hi i hs.2.2 hhi <<< 3) +
          disp).toUSize.toNat + 7 < s.mem.size then
        some ⟨⟨hs.1, hs.2.1, hs.2.2, fun _ _ _ => hb⟩⟩
      else none
    else none
  | .ld4d d b disp _ =>
    if hs : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi b then
      if hb : (Frame.get s.hi b hs.2 hhi + disp).toUSize.toNat + 3 < s.mem.size then
        some ⟨⟨hs.1, hs.2, fun _ _ => hb⟩⟩
      else none
    else none
  | .st4d v b disp =>
    if hs : Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi b then
      if hb : (Frame.get s.hi b hs.2 hhi + disp).toUSize.toNat + 3 < s.mem.size then
        some ⟨⟨hs.1, hs.2, fun _ _ => hb⟩⟩
      else none
    else none
  | .ld1d d b disp _ =>
    if hs : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi b then
      if hb : (Frame.get s.hi b hs.2 hhi + disp).toUSize.toNat < s.mem.size then
        some ⟨⟨hs.1, hs.2, fun _ _ => hb⟩⟩
      else none
    else none
  | .st1d v b disp =>
    if hs : Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi b then
      if hb : (Frame.get s.hi b hs.2 hhi + disp).toUSize.toNat < s.mem.size then
        some ⟨⟨hs.1, hs.2, fun _ _ => hb⟩⟩
      else none
    else none
  | .jvgt b i _ | .jvge b i _ =>
    if hs : Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i then
      if hb : (Frame.get s.hi b hs.1 hhi + Frame.get s.hi i hs.2 hhi).toUSize.toNat <
          s.mem.size then
        some ⟨⟨hs.1, hs.2, fun _ _ _ => hb⟩⟩
      else none
    else none
  | .call fnIdx argBase _ =>
    if hfn : fnIdx.toNat < P.fns.size then
      let callee := P.fns[fnIdx.toNat]
      match checkSliceOk s.hi argBase callee.arity with
      | some ⟨hsl⟩ =>
        if har : callee.arity.toNat ≤ callee.numSlots.toNat then
          some ⟨⟨hfn, fun _ => ⟨hsl, har⟩⟩⟩
        else none
      | none => none
    else none
  | .callTable tblIdx idxSlot argBase _ arity retCount =>
    if hidx : Frame.SlotOk s.hi idxSlot then
      if htbl : tblIdx.toNat < P.callTables.size then
        let vidx := Frame.get s.hi idxSlot hidx hhi
        let tbl := P.callTables[tblIdx.toNat]
        if hv32 : vidx.toNat < 2 ^ 32 then
          if hv : vidx.toNat < tbl.size then
            let fnIdx := tbl[vidx.toNat]
            if hfn : fnIdx.toNat < P.fns.size then
              let callee := P.fns[fnIdx.toNat]
              if harEq : callee.arity = arity then
                if hrcEq : callee.retCount = retCount then
                  match checkSliceOk s.hi argBase callee.arity with
                  | some ⟨hsl⟩ =>
                    if har : callee.arity.toNat ≤ callee.numSlots.toNat then
                      some ⟨⟨hidx, htbl, fun _ _ _ =>
                        ⟨hv32, hv, fun _ => ⟨hfn, fun _ => ⟨harEq, hrcEq, hsl, har⟩⟩⟩⟩⟩
                    else none
                  | none => none
                else none
              else none
            else none
          else none
        else none
      else none
    else none
  | .ret resBase =>
    match checkSliceOk s.hi resBase s.retCount with
    | none => none
    | some ⟨hsl⟩ =>
      match hstk : s.stk with
      | [] => some ⟨⟨hsl, by simp [hstk]⟩⟩
      | saved :: _ =>
        if hsz : saved.hi.size < USize.size then
          match checkSliceOk saved.hi saved.retBase s.retCount with
          | some ⟨hsav⟩ => some ⟨⟨hsl, by simp [hstk]; exact ⟨hsz, hsav⟩⟩⟩
          | none => none
        else none

private def checkSafeStep (P : Prog) (s : VM.State) (hmem : s.mem.size < USize.size) :
    Option (PLift (VM.SafeStep P s)) :=
  if hpc : s.pc.toNat < P.code.size then
    if hhi : s.hi.size < USize.size then
      match checkInstrSafe P s hhi (P.code.uget s.pc hpc) with
      | some ⟨hins⟩ => some ⟨⟨hpc, hmem, hhi, hins⟩⟩
      | none => none
    else none
  else none

private inductive CheckedVmOut where
  | ok (rs : List UInt64) (mem : ByteArray)
  | trap
  | outOfFuel

private def runVmCheckedLoop (P : Prog) :
    (fuel : Nat) → (s : VM.State) → s.mem.size < USize.size → CheckedVmOut
  | 0, _, _ => .outOfFuel
  | fuel + 1, s, hmem =>
    match checkSafeStep P s hmem with
    | none => .trap
    | some ⟨hs⟩ =>
      have hsz := VM.stepSafe_mem_size P s hs
      match hstep : VM.stepSafe P s hs with
      | .done rs mem' => .ok rs mem'
      | .next s' =>
        have hmem' : s'.mem.size < USize.size := by rw [hstep] at hsz; exact hsz ▸ hmem
        runVmCheckedLoop P fuel s' hmem'

private def validateFiProbes (scratch : ScratchSpec) (reads : ExecProbeSlices) :
    Except ExecError Unit := do
  for (idx, off, len) in reads do
    match scratch[idx]? with
    | none => throw (.badProbe idx off len 0)
    | some cap =>
      if off + len > cap then
        throw (.badProbe idx off len cap)

private def lookupEntryInfo {U : QbeUnit} (fi : FastInterpRealization U) (fn : String) :
    Option (Nat × FnInfo) :=
  let idx? := match fi.fnIndex[fn]? with
    | some i => if fi.prog.fnNames[i]? == some fn then some i else fi.prog.findFn fn
    | none => fi.prog.findFn fn
  match idx? with
  | none => none
  | some idx => fi.prog.fns[idx]?.map (idx, ·)

private def findGuardProof {U : QbeUnit} (guards : Array (FiProcGuard U)) (fn : String)
    (abi : NativeAbi) (inputs : Array ByteArray) :
    Option (PLift (QbeCallSpec U fn abi
      (fun ins => decide (ins = baInputs inputs)) (fun _ _ => True))) := Id.run do
  for g in guards do
    if hfn : g.fn = fn then
      if let some prf := g.check abi inputs then
        return some ⟨hfn ▸ prf.down⟩
  return none

private def execFiCall {U : QbeUnit} (fi : FastInterpRealization U)
    (guards : Array (FiProcGuard U)) (fuel : Nat)
    (fn : String) (abi : NativeAbi) (inputs : Array ByteArray)
    (probes? : Option ExecProbeSlices) : Except ExecError (UInt64 × Array ByteArray) := do
  let some (_, entryInfo) := lookupEntryInfo fi fn
    | throw (.unknownEntry fn)
  if !abi.wellFormed inputs.size then
    throw (.badAbi s!"ABI ill-formed for {fn} ({inputs.size} inputs)")
  if entryInfo.arity.toNat != abi.args.size || entryInfo.retCount.toNat != 1 then
    throw (.badAbi s!"signature mismatch for {fn}")
  let tot := arenaTotalBytes inputs abi.scratch
  if !nativeArenaDomBA abi inputs then
    throw (.arenaTooLarge tot)
  if hFit : tot < USize.size then
    if let some reads := probes? then
      validateFiProbes abi.scratch reads
    let (rc, mem') ←
      match findGuardProof guards fn abi inputs with
      | some ⟨hspec⟩ =>
        let pIdx := (fi.prog.findFn fn).getD 0
        let pInfo := fi.prog.fns[pIdx]?.getD default
        let mem0 := initArenaBase0 inputs abi.scratch
        let s0 := initVMState pInfo (evalArgsBase0 inputs abi) mem0
        have hs : VM.SafeHalts fi.prog s0 :=
          (qbeCallSpec_vm_eval fi hspec inputs (by simp) hFit).1
        let res := runPackedOrVm fi.checked s0 hs
        pure (res.1.headD 0, res.2)
      | none =>
        let mem0 := initArenaBase0 inputs abi.scratch
        let s0 := initVMState entryInfo (evalArgsBase0 inputs abi) mem0
        have hmem0 : s0.mem.size < USize.size := by
          simpa [s0, mem0, initVMState, initArenaBase0_size] using hFit
        match runVmCheckedLoop fi.prog fuel s0 hmem0 with
        | .ok rs mem' => pure (rs.headD 0, mem')
        | .outOfFuel => throw (.outOfFuel fuel)
        | .trap => throw (.runtimeError s!"FastInterp runtime trap in {fn}")
    let outs ← match probes? with
      | none => pure (extractOutsBase0 mem' inputs abi)
      | some reads => extractProbesBase0 mem' inputs abi.scratch reads
    return (rc, outs)
  else
    throw (.arenaTooLarge tot)

/-- Project a compiled `FastInterpRealization U` to the shared universe-0 `CompiledProgram`
handle (supports arbitrary `0..6`-arg `NativeAbi`, dynamic `ExecProbeSlices`, parallel `runBatch`,
and `O(k)` length-only domain checking without `ByteArray → List UInt8` conversion). -/
public def FastInterpRealization.toCompiledProgram {U : QbeUnit}
    (fi : FastInterpRealization U) (initNs : Nat := 0)
    (fallbackReason? : Option String := none)
    (guards : Array (FiProcGuard U) := #[])
    (fuel : Nat := 100_000_000) : CompiledProgram where
  engine := .fastInterp
  initNs
  fallbackReason?
  exports := fi.prog.fnNames
  runRaw fn abi inputs probes? := do
    let ⟨inputsB, _⟩ ← ioBarrierEq inputs
    let t0 ← IO.monoNanosNow
    let ⟨res, _⟩ ← ioBarrierEq (execFiCall fi guards fuel fn abi inputsB probes?)
    let t1 ← IO.monoNanosNow
    match res with
    | .error e => return .error e
    | .ok (rc, outputs) =>
      return .ok {
        rc
        outputs
        telemetry := {
          engineUsed := .fastInterp
          initNs
          execNs := t1 - t0
          fallbackReason?
        }
      }

/-- Timed `IO` constructor loading `U` into a reusable pure-bytecode `CompiledProgram`. -/
public def loadFastInterpProgram (U : QbeUnit) (hext : U.mod.externs = [])
    (opts : FiCompileOpts := {})
    (guards : Array (FiProcGuard U) := #[])
    (fuel : Nat := 100_000_000) : IO (Except ExecError CompiledProgram) := do
  let t0 ← IO.monoNanosNow
  let ⟨cRes, _⟩ ← ioBarrierEq (FastInterpRealization.compile U hext opts)
  let t1 ← IO.monoNanosNow
  match cRes with
  | .error e => return .error e
  | .ok fi => return .ok (fi.toCompiledProgram (t1 - t0) none guards fuel)

end LeanQbe.T.FastInterp
