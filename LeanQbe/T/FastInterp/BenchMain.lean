/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Examples.FastInterp.SolverInstances
import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.LratBytes.Ref.Format
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Notation

/-!
# Verified Fuel-Free FastInterp Real-Solver Benchmark Executable (`FastInterp.BenchMain`)

Standalone compiled native Lean binary (`fastinterp_bench`) exercising our `100%` verified
(`<= std3`, `0` `sorry`/`unsafe`/`partial`), fuel-free, base-0 `FastInterp` runtime
(`Verified6.ofSpec` + `fiPrepass` for `kissat` by default, `--no-prepass` to disable +
`Verified6.fuse` by default, `--no-fuse` to disable + `runFastInterpWith` /
`runFastInterpRc` / `VM.runSafe`) on real solver workloads with nanosecond wall-clock timing
split into `compile_ms` (with `opt_ms` and `fuse_ms` breakouts), `initMem_ms`, and `runSafe_ms`:

- `collatz`: `collatzMod` wrapped via `FiHdr` (`[u64 n][u64 fuel]`), e.g. `collatz(27, 200)` × N.
- `lrat`: `lratBytesModule` on built-in accept/reject vectors or `--cnf` + `--lrat` files.
- `arisca`: `ariscaFiMod` on built-in `2×2` unsigned multiplier or `--aig` + `--art` files.
- `bv`: `486`-fn `bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)` on `BCONST false` or `--prog` file.
- `kissat`: `422`-fn `kissatFiMod` on one or more DIMACS `.cnf` files (`--work-mib`, `--fuel`,
  `--iters`, optional linear-time SAT model re-check via `kissatFiRecheckModelBA`).
- `self-test`: end-to-end verified check across all five solver suites asserting exact `rc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.BenchMain

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Native.Collatz

/-! ## 1. Verified `FiHdr` Base-0 Collatz Wrapper (`collatzFiMod`) -/

private def collatzFiFn : Fn :=
  tqbe $collatz_fi(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %short =b cultl %len1, 16
    jnz %short, { ret 0 }, {
      %x =l load %p1
      %p1_8 =l add %p1, 8
      %fuel =l load %p1_8
      %r =l call $collatz_check(%x, %fuel)
      ret %r
    }
  }

private def collatzFiExtern : Extern :=
  ⟨"collatz_check", [i64, i64], [i64]⟩

private def collatzFiMod : Module :=
  linkEntry collatzMod collatzFiFn collatzFiExtern

private def CollatzFiPost (bs1 : List UInt8) (rc : BitVec 64) : Prop :=
  (16 ≤ bs1.length → rc = 1#64 →
    collatzReachesOne (readU64LE bs1 8).toNat (readU64LE bs1 0).toNat) ∧
  (bs1.length < 16 → rc = 0#64)

private def collatzFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, _p2, _len2, _po, _n, ()) m Q _ =>
    ∃ (bs1 : List UInt8) (R : Mem 64 → Prop),
      p1 = 0#64 ∧
      len1 = BitVec.ofNat 64 bs1.length ∧
      bs1.length < 2 ^ 64 ∧
      (bytes 0#64 bs1 ⋆ R) m ∧
      ∀ rc : BitVec 64, CollatzFiPost bs1 rc → Q (rc, ()) m

private def collatzFiEnv : Env :=
  linkEntryEnv collatzMod collatzEnv collatzFiFn collatzFiExtern collatzFiSpec

private theorem collatzFi_wf : collatzFiFn.Wf := by
  t_wf_reify

private theorem collatzFi_callsOk : collatzFiFn.callsOk [collatzFiExtern.sig] [] := by
  simp [Fn.callsOk, collatzFiFn, Expr.callsOk, collatzFiExtern, Extern.sig]

private theorem collatzFi_wp (Γ : Env)
    (hExt : ∀ xs m Q X,
      collatzEnv "collatz_check" [i64, i64] [i64] xs m Q X →
      Γ "collatz_check" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, collatzFiSpec xs m Q X → Func.wp Γ collatzFiFn.body xs m Q X := by
  rintro ⟨p1, len1, _p2, _len2, _po, _n, ⟨⟩⟩ m Q X ⟨bs1, R, rfl, rfl, hbs_lt, hm, hQ⟩
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]
  unfold Func.wp collatzFiFn
  dsimp only [wp, Op.wp, OpCode.wp, Arg.val, vals]
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · change BitVec.ult (BitVec.ofNat 64 bs1.length) 16#64 = true at hlt
    rw [BitVec.ult, decide_eq_true_eq, hlen1, show (16#64 : BitVec 64).toNat = 16 from rfl] at hlt
    exact hQ 0#64 ⟨fun h16 _ => by omega, fun _ => rfl⟩
  · change BitVec.ult (BitVec.ofNat 64 bs1.length) 16#64 = false at hge
    rw [BitVec.ult, decide_eq_false_iff_not, hlen1,
      show (16#64 : BitVec 64).toNat = 16 from rfl] at hge
    have h16 : 16 ≤ bs1.length := by omega
    have hld0 := loadVal_bytes_u64_zero_readU64LE (by omega) (by omega) hm
    refine ⟨readU64LE bs1 0, hld0, ?_⟩
    have hld8 := loadVal_bytes_u64_readU64LE (off := 8) (by omega) (by omega) hm
    refine ⟨readU64LE bs1 8, hld8, ?_⟩
    refine ⟨fun rs m' =>
        m' = m ∧ (rs.1 = 1#64 → collatzReachesOne (readU64LE bs1 8).toNat (readU64LE bs1 0).toNat),
      X, ?_, ?_, fun _ _ _ _ h => h⟩
    · change Γ "collatz_check" [i64, i64] [i64] (readU64LE bs1 0, readU64LE bs1 8, ()) m _ X
      exact hExt (readU64LE bs1 0, readU64LE bs1 8, ()) m _ X (fun rc h => ⟨rfl, h⟩)
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨rfl, h⟩
      exact hQ rc ⟨fun _ h1 => h h1, fun hlt => by omega⟩

private theorem collatzFiMod_ok : ModuleOk collatzFiEnv collatzFiMod := by
  refine moduleOk_linkEntry collatzMod_ok rfl
    (by simp [collatzFiFn, collatzMod, collatzCheckFn, Module.names])
    (by simp [collatzMod, collatzCheckFn, collatzFiExtern, Module.sigs, Fn.sig, Extern.sig])
    collatzFi_wf collatzFi_callsOk ?_
  refine collatzFi_wp _ fun xs m Q X hsp => ?_
  exact fiEntryWrapEnv_has_ext collatzFiFn collatzFiExtern collatzFiSpec _ xs m Q X hsp

private theorem collatzFi_spec6At :
    Spec6At collatzFiEnv collatzFiMod collatzFiFn (fun _ _ _ => True)
      (fun bs1 _ _ rc _ => CollatzFiPost bs1 rc) := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  have hmem : collatzFiFn ∈ collatzFiMod.fns :=
    entry_mem_linkEntry collatzMod collatzFiFn collatzFiExtern
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  exact collatzFiMod_ok.ofModule.wp_mem hmem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hmem),
      linkEntryEnv_entry ⟨bs1, bytes (fiPtr2 bs1.length) bs2 ⋆
        region (fiPtrOut bs1.length bs2.length) n, rfl, rfl, by omega,
        sep_cast hm (by ac_rfl), fun _ h => h⟩⟩

private def collatzFi_verified6 {P : Prog}
    (hc : FastInterp.compile collatzFiMod = .ok P) : Verified6 :=
  Verified6.ofSpec collatzFiMod_ok rfl
    (entry_mem_linkEntry collatzMod collatzFiFn collatzFiExtern) collatzFi_spec6At hc

/-! ## 2. Timing Barrier, Split Verified Execution & Formatting Helpers -/

/-- Non-inlined `IO` strictness barrier carrying a propositional equality witness so pure
`compile`, `initMemRaw`, and `VM.runSafe` phases cannot float across `IO.monoNanosNow` calls while
preserving single-owner `RC = 1` on `ByteArray` linear memory. -/
@[noinline] private def ioBarrierEq {α : Type} (x : α) : IO { y : α // y = x } :=
  pure ⟨x, rfl⟩

/-- Non-inlined `IO` strictness barrier applying `f` to `x` inside `IO` so pure passes such as
`Verified6.fuse` cannot float outside `IO.monoNanosNow` timing brackets. -/
@[noinline] private def ioApplyBarrierEq {α β : Type} (f : α → β) (x : α) :
    IO { y : β // y = f x } :=
  pure ⟨f x, rfl⟩

/-- Universe-polymorphic `IO` strictness barrier for `Type u` passes (e.g. `fiPrepass` over
`Module : Type 1`) so pure optimization cannot float outside `IO.monoNanosNow` brackets. -/
@[noinline] private def ioApplyBarrierCPS {α : Type _} {β : Type _} {γ : Type}
    (f : α → β) (x : α) (k : (y : β) → y = f x → IO γ) : IO γ :=
  k (f x) rfl

/-- Optionally run `FastInterp.fuse` on `P` inside `IO` with wall-clock timing, returning the
precomputed fused `Prog` and propositional witness `P' = FastInterp.fuse P` for `Verified6.fuseWith`
(avoiding double fusion and staying in `Type 0`). -/
private def timedFuseProg (doFuse : Bool) (P : Prog) :
    IO (Nat × Option { P' : Prog // P' = FastInterp.fuse P }) := do
  if !doFuse then
    pure (0, none)
  else
    let t0 ← IO.monoNanosNow
    let ⟨Pf, hPf⟩ ← ioApplyBarrierEq FastInterp.fuse P
    let t1 ← IO.monoNanosNow
    pure (t1 - t0, some ⟨Pf, hPf⟩)

private def applyFuseOpt (V0 : Verified6)
    (opt : Option { P' : Prog // P' = FastInterp.fuse V0.P }) : Verified6 :=
  match opt with
  | some ⟨Pf, hPf⟩ => V0.fuseWith Pf hPf
  | none => V0

private theorem applyFuseOpt_pre (V0 : Verified6)
    (opt : Option { P' : Prog // P' = FastInterp.fuse V0.P }) :
    (applyFuseOpt V0 opt).Pre = V0.Pre := by
  cases opt <;> rfl

/-- Measured nanosecond timings for one or more verified `FastInterp` runs. -/
private structure RunStats where
  rc : UInt64
  initMemNs : Nat
  runSafeNs : Nat
  deriving Inhabited

/-- Compile `M` at runtime with wall-clock timing, returning the erased proof `compile M = .ok P`.
-/
private def timedCompile (M : Module) :
    IO (Except String (Nat × { P : Prog // FastInterp.compile M = .ok P })) := do
  let t0 ← IO.monoNanosNow
  let ⟨res, hres⟩ ← ioBarrierEq (FastInterp.compile M)
  let t1 ← IO.monoNanosNow
  match h : res with
  | .error e => pure (.error (reprStr e))
  | .ok P => pure (.ok (t1 - t0, ⟨P, hres.symm.trans h⟩))

/-- Execute `V : Verified6` via fuel-free `VM.runSafe` with exact nanosecond timing split between
`initMemRaw`/`initVMState` and `VM.runSafe`, passing `(rc, finalMem)` zero-copy to `k`. -/
private def runSplitWith {α : Type} (V : Verified6)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) : IO (RunStats × α) := do
  let t0 ← IO.monoNanosNow
  let ⟨s0, hs0⟩ ← ioBarrierEq
    (initVMState V.entryInfo (canonArgsList bs1.size bs2.size n) (initMemRawFast bs1 bs2 n))
  let t1 ← IO.monoNanosNow
  have hHaltsFast : VM.SafeHalts V.P
      (initVMState V.entryInfo (canonArgsList bs1.size bs2.size n) (initMemRawFast bs1 bs2 n)) := by
    rw [initMemRawFast_eq]
    exact V.hHalts bs1 bs2 n hPre hFit
  let hs : VM.SafeHalts V.P s0 := hs0.symm ▸ hHaltsFast
  let ⟨res, _⟩ ← ioBarrierEq
    (VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs)
  let t2 ← IO.monoNanosNow
  let rc := res.1.headD 0
  let out := k rc res.2
  pure (⟨rc, t1 - t0, t2 - t1⟩, out)

/-- Structural recursion helper running `iters` iterations of `runSplitWith`, accumulating total
`initMemNs` and `runSafeNs` and verifying deterministic `rc` across iterations. -/
private def runItersAux {α : Type} (V : Verified6)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    Nat → Option UInt64 → Nat → Nat → Option α → IO (Except String (RunStats × α))
  | 0, some rc, initSum, runSum, some out =>
    pure (.ok (⟨rc, initSum, runSum⟩, out))
  | 0, _, _, _, _ =>
    pure (.error "iters must be >= 1")
  | rem + 1, prevRc, initSum, runSum, _ => do
    let (st, out) ← runSplitWith V bs1 bs2 n hPre hFit k
    match prevRc with
    | some r0 =>
      if st.rc != r0 then
        pure (.error s!"non-deterministic rc: expected {r0}, got {st.rc}")
      else
        runItersAux V bs1 bs2 n hPre hFit k rem (some r0)
          (initSum + st.initMemNs) (runSum + st.runSafeNs) (some out)
    | none =>
      runItersAux V bs1 bs2 n hPre hFit k rem (some st.rc)
        (initSum + st.initMemNs) (runSum + st.runSafeNs) (some out)

private def runItersWith {α : Type} (V : Verified6)
    (bs1 bs2 : ByteArray) (n iters : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) : IO (Except String (RunStats × α)) :=
  runItersAux V bs1 bs2 n hPre hFit k (max 1 iters) none 0 0 none

/-- Format nanoseconds as fixed-3-decimal milliseconds (e.g. `12.345`). -/
private def fmtMs (ns : Nat) : String :=
  let whole := ns / 1000000
  let frac := (ns % 1000000) / 1000
  let fracStr :=
    if frac < 10 then s!"00{frac}"
    else if frac < 100 then s!"0{frac}"
    else s!"{frac}"
  s!"{whole}.{fracStr}"

private def toBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def u32BytesLE (w : UInt32) : List UInt8 :=
  [ w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8 ]

/-- Extract Kissat's `2 * mv` SAT model bytes zero-copy directly from full linear memory `mem'`
(base `0`, inner 64-byte-aligned workspace at `fiInnerWorkPtrNat len1 len2`). -/
private def extractKissatModelFromMem (len1 len2 : Nat) (mem' : ByteArray) : ByteArray :=
  let workOff := fiInnerWorkPtrNat len1 len2
  if workOff + 2376 > mem'.size then
    ByteArray.empty
  else
    let workPtr := UInt64.ofNat workOff
    let mv := (fiReadU64LEBA mem' (workOff + 2304)).toNat
    let valsPtr := fiReadU64LEBA mem' (workOff + 2368)
    if mv == 0 || valsPtr < workPtr then
      ByteArray.empty
    else
      let valsOff := (valsPtr - workPtr).toNat
      let start := workOff + valsOff
      let stop := start + 2 * mv
      if stop ≤ mem'.size then mem'.extract start stop else ByteArray.empty

/-! ## 3. Built-In Test Vectors & DIMACS Generators -/

private def mul2AigBytes : List UInt8 :=
  [ 97, 105, 103, 32, 49, 52, 32, 52, 32, 48, 32, 52, 32, 49, 48, 10
  , 49, 48, 10, 50, 50, 10, 50, 56, 10, 50, 52, 10
  , 4, 4, 4, 6, 8, 2, 8, 4, 4, 2, 5, 2, 1, 2, 6, 2, 7, 2, 1, 2 ]

private def mul2ArtBytes : List UInt8 :=
  ([ 0x31545241, 1, 0, 4, 4, 12, 6, 0, 6, 62
   , 2, 4, 6, 8, 10, 12, 14, 16, 18, 22, 24, 28
   , 0, 1, 2, 3, 8, 18, 22, 20
   , 1, 4, 0, 4, 1, 5, 0, 6, 1, 6, 2, 4, 1, 7, 2, 6
   , 6, 8, 9, 10, 12, 6, 10, 11, 14, 16
   , 22, 18, 14, 12, 10, 8 ] : List UInt32).flatMap u32BytesLE

private def trivUnsatProgBytes : List UInt8 :=
  BVProg.wordsToBytesLE [0x31505642, 1, 0, 1, 0, 0, 0, 0, 25, 1, 0, 0, 0]

private def sat3DimacsStr : String :=
  "p cnf 3 3\n1 2 0\n-1 3 0\n-2 -3 0\n"

/-- Build a standard DIMACS Pigeonhole Principle CNF `PHP(pigeons, holes)` (UNSAT when
`pigeons > holes`). -/
private def mkPhpDimacs (pigeons holes : Nat) : String :=
  let nvars := pigeons * holes
  let atLeastOne : List String :=
    (List.range pigeons).map fun i =>
      let lits := (List.range holes).map fun j => s!"{i * holes + j + 1}"
      String.intercalate " " lits ++ " 0"
  let atMostOne : List String :=
    (List.range holes).flatMap fun j =>
      (List.range pigeons).flatMap fun i1 =>
        (List.range pigeons).filterMap fun i2 =>
          if i1 < i2 then
            some s!"-{i1 * holes + j + 1} -{i2 * holes + j + 1} 0"
          else none
  let cls := atLeastOne ++ atMostOne
  s!"p cnf {nvars} {cls.length}\n" ++ String.intercalate "\n" cls ++ "\n"

/-! ## 4. CLI Parsing (Total / Structural Recursion, Zero `partial`) -/

private def parseNatArg (flag val : String) : Except String Nat :=
  match val.toNat? with
  | some n => .ok n
  | none => .error s!"{flag} expects a non-negative integer, got '{val}'"

private def parseU64Arg (flag val : String) : Except String UInt64 :=
  match val.toNat? with
  | some n => .ok (UInt64.ofNat n)
  | none => .error s!"{flag} expects an unsigned integer, got '{val}'"

private structure CollatzCfg where
  n : UInt64 := 27
  fuel : UInt64 := 200
  iters : Nat := 1

private def parseCollatzArgs : List String → CollatzCfg → Except String CollatzCfg
  | [], cfg => .ok cfg
  | "--n" :: v :: rest, cfg => do
    parseCollatzArgs rest { cfg with n := ← parseU64Arg "--n" v }
  | "--fuel" :: v :: rest, cfg => do
    parseCollatzArgs rest { cfg with fuel := ← parseU64Arg "--fuel" v }
  | "--iters" :: v :: rest, cfg => do
    parseCollatzArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | a :: _, _ => .error s!"collatz: unexpected argument '{a}'"

private structure LratCfg where
  cnfPath : Option String := none
  lratPath : Option String := none
  workBytes : Option Nat := none
  iters : Nat := 1

private def parseLratArgs : List String → LratCfg → Except String LratCfg
  | [], cfg => .ok cfg
  | "--cnf" :: v :: rest, cfg => parseLratArgs rest { cfg with cnfPath := some v }
  | "--lrat" :: v :: rest, cfg => parseLratArgs rest { cfg with lratPath := some v }
  | "--work-bytes" :: v :: rest, cfg => do
    parseLratArgs rest { cfg with workBytes := some (← parseNatArg "--work-bytes" v) }
  | "--iters" :: v :: rest, cfg => do
    parseLratArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | a :: _, _ => .error s!"lrat: unexpected argument '{a}'"

private structure AriscaCfg where
  aigPath : Option String := none
  artPath : Option String := none
  workBytes : Option Nat := none
  iters : Nat := 1

private def parseAriscaArgs : List String → AriscaCfg → Except String AriscaCfg
  | [], cfg => .ok cfg
  | "--aig" :: v :: rest, cfg => parseAriscaArgs rest { cfg with aigPath := some v }
  | "--art" :: v :: rest, cfg => parseAriscaArgs rest { cfg with artPath := some v }
  | "--work-bytes" :: v :: rest, cfg => do
    parseAriscaArgs rest { cfg with workBytes := some (← parseNatArg "--work-bytes" v) }
  | "--iters" :: v :: rest, cfg => do
    parseAriscaArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | a :: _, _ => .error s!"arisca: unexpected argument '{a}'"

private structure BvCfg where
  progPath : Option String := none
  fuel : UInt64 := 1000000
  workBytes : Option Nat := none
  iters : Nat := 1

private def parseBvArgs : List String → BvCfg → Except String BvCfg
  | [], cfg => .ok cfg
  | "--prog" :: v :: rest, cfg => parseBvArgs rest { cfg with progPath := some v }
  | "--fuel" :: v :: rest, cfg => do
    parseBvArgs rest { cfg with fuel := ← parseU64Arg "--fuel" v }
  | "--work-bytes" :: v :: rest, cfg => do
    parseBvArgs rest { cfg with workBytes := some (← parseNatArg "--work-bytes" v) }
  | "--iters" :: v :: rest, cfg => do
    parseBvArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | a :: _, _ => .error s!"bv: unexpected argument '{a}'"

private structure KissatCfg where
  cnfPaths : List String := []
  workBytes : Nat := 4 * 1024 * 1024
  fuel : UInt64 := 1000000000
  iters : Nat := 1
  checkModel : Bool := true

private def parseKissatArgs : List String → KissatCfg → Except String KissatCfg
  | [], cfg => .ok { cfg with cnfPaths := cfg.cnfPaths.reverse }
  | "--cnf" :: v :: rest, cfg =>
    parseKissatArgs rest { cfg with cnfPaths := v :: cfg.cnfPaths }
  | "--work-mib" :: v :: rest, cfg => do
    let mib ← parseNatArg "--work-mib" v
    parseKissatArgs rest { cfg with workBytes := mib * 1024 * 1024 }
  | "--work-bytes" :: v :: rest, cfg => do
    parseKissatArgs rest { cfg with workBytes := ← parseNatArg "--work-bytes" v }
  | "--fuel" :: v :: rest, cfg => do
    parseKissatArgs rest { cfg with fuel := ← parseU64Arg "--fuel" v }
  | "--iters" :: v :: rest, cfg => do
    parseKissatArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | "--check-model" :: rest, cfg =>
    parseKissatArgs rest { cfg with checkModel := true }
  | "--no-check-model" :: rest, cfg =>
    parseKissatArgs rest { cfg with checkModel := false }
  | a :: rest, cfg =>
    if a.startsWith "-" then .error s!"kissat: unexpected flag '{a}'"
    else parseKissatArgs rest { cfg with cnfPaths := a :: cfg.cnfPaths }

/-! ## 5. Subcommand Implementations -/

private def runCollatzCmd (doFuse : Bool) (args : List String) : IO UInt32 := do
  let cfg ← match parseCollatzArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  match ← timedCompile collatzFiMod with
  | .error e => IO.eprintln s!"ERROR: compile collatzFiMod failed: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := collatzFi_verified6 hc
    let (fuseNs, fuseOpt) ← timedFuseProg doFuse V0.P
    let V := applyFuseOpt V0 fuseOpt
    have hPreEq : V.Pre = V0.Pre := applyFuseOpt_pre V0 fuseOpt
    let compNs := rawCompNs + fuseNs
    let bs1 := mkFiInput1 cfg.n cfg.fuel ByteArray.empty
    let bs2 := ByteArray.empty
    if hFit : bs1.size + bs2.size + 0 < USize.size then
      match ← runItersWith V bs1 bs2 0 cfg.iters (hPreEq ▸ trivial) hFit (fun _ _ => ()) with
      | .error e => IO.eprintln s!"ERROR: {e}"; return 1
      | .ok (st, _) =>
        let runNs := st.initMemNs + st.runSafeNs
        IO.println (s!"bench=collatz n={cfg.n} fuel={cfg.fuel} iters={cfg.iters} rc={st.rc} " ++
          s!"fused={doFuse} ins={V.P.code.size} compile_ms={fmtMs compNs} " ++
          s!"fuse_ms={fmtMs fuseNs} initMem_ms={fmtMs st.initMemNs} " ++
          s!"runSafe_ms={fmtMs st.runSafeNs} run_ms={fmtMs runNs}")
        return 0
    else
      IO.eprintln "ERROR: collatz buffer exceeds USize.size"
      return 1

private def runLratCmd (doFuse : Bool) (args : List String) : IO UInt32 := do
  let cfg ← match parseLratArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  let (cnf, prf) ← match cfg.cnfPath, cfg.lratPath with
    | some cp, some lp => pure (← IO.FS.readBinFile cp, ← IO.FS.readBinFile lp)
    | none, none => pure (toBA nvDimacsBytes, toBA nvLratAcceptBytes)
    | _, _ =>
      IO.eprintln "ERROR: lrat requires both --cnf and --lrat (or neither for built-in vector)"
      return 2
  let workBytes := cfg.workBytes.getD (fiLratOutlenPolicy.sizeFor (cnf.size + prf.size))
  match ← timedCompile lratBytesModule with
  | .error e => IO.eprintln s!"ERROR: compile lratBytesModule failed: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := lratBytes_verified6 hc
    let (fuseNs, fuseOpt) ← timedFuseProg doFuse V0.P
    let V := applyFuseOpt V0 fuseOpt
    have hPreEq : V.Pre = V0.Pre := applyFuseOpt_pre V0 fuseOpt
    let compNs := rawCompNs + fuseNs
    if hFit : cnf.size + prf.size + workBytes < USize.size then
      match ← runItersWith V cnf prf workBytes cfg.iters (hPreEq ▸ trivial) hFit
          (fun _ _ => ()) with
      | .error e => IO.eprintln s!"ERROR: {e}"; return 1
      | .ok (st, _) =>
        let runNs := st.initMemNs + st.runSafeNs
        IO.println (s!"bench=lrat cnf_bytes={cnf.size} prf_bytes={prf.size} " ++
          s!"work_bytes={workBytes} iters={cfg.iters} rc={st.rc} " ++
          s!"fused={doFuse} ins={V.P.code.size} compile_ms={fmtMs compNs} " ++
          s!"fuse_ms={fmtMs fuseNs} initMem_ms={fmtMs st.initMemNs} " ++
          s!"runSafe_ms={fmtMs st.runSafeNs} run_ms={fmtMs runNs}")
        return 0
    else
      IO.eprintln "ERROR: lrat buffer exceeds USize.size"
      return 1

private def runAriscaCmd (doFuse : Bool) (args : List String) : IO UInt32 := do
  let cfg ← match parseAriscaArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  let (aig, art) ← match cfg.aigPath, cfg.artPath with
    | some ap, some rp => pure (← IO.FS.readBinFile ap, ← IO.FS.readBinFile rp)
    | none, none => pure (toBA mul2AigBytes, toBA mul2ArtBytes)
    | _, _ =>
      IO.eprintln "ERROR: arisca requires both --aig and --art (or neither for built-in 2x2 mul)"
      return 2
  let bs1 := ariscaFiInput1 aig
  let workBytes := cfg.workBytes.getD (fiAriscaOutlenPolicy.sizeFor (aig.size + art.size))
  match ← timedCompile ariscaFiMod with
  | .error e => IO.eprintln s!"ERROR: compile ariscaFiMod failed: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := ariscaFi_verified6 hc
    let (fuseNs, fuseOpt) ← timedFuseProg doFuse V0.P
    let V := applyFuseOpt V0 fuseOpt
    have hPreEq : V.Pre = V0.Pre := applyFuseOpt_pre V0 fuseOpt
    let compNs := rawCompNs + fuseNs
    if hFit : bs1.size + art.size + workBytes < USize.size then
      match ← runItersWith V bs1 art workBytes cfg.iters (hPreEq ▸ trivial) hFit
          (fun _ _ => ()) with
      | .error e => IO.eprintln s!"ERROR: {e}"; return 1
      | .ok (st, _) =>
        let runNs := st.initMemNs + st.runSafeNs
        IO.println (s!"bench=arisca aig_bytes={aig.size} art_bytes={art.size} " ++
          s!"work_bytes={workBytes} iters={cfg.iters} rc={st.rc} " ++
          s!"fused={doFuse} ins={V.P.code.size} compile_ms={fmtMs compNs} " ++
          s!"fuse_ms={fmtMs fuseNs} initMem_ms={fmtMs st.initMemNs} " ++
          s!"runSafe_ms={fmtMs st.runSafeNs} run_ms={fmtMs runNs}")
        return 0
    else
      IO.eprintln "ERROR: arisca buffer exceeds USize.size"
      return 1

private def runBvCmd (doFuse : Bool) (args : List String) : IO UInt32 := do
  let cfg ← match parseBvArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  let (prog, defWork) ← match cfg.progPath with
    | some pp =>
      let bs ← IO.FS.readBinFile pp
      pure (bs, fiBitblastOutlenPolicy.sizeFor bs.size)
    | none => pure (toBA trivUnsatProgBytes, 4096)
  let workBytes := cfg.workBytes.getD defWork
  let bs1 := bvFiInput1 cfg.fuel prog
  let bs2 := ByteArray.empty
  match ← timedCompile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) with
  | .error e => IO.eprintln s!"ERROR: compile bvFiMod failed: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := bvFi_verified6 hc
    let (fuseNs, fuseOpt) ← timedFuseProg doFuse V0.P
    let V := applyFuseOpt V0 fuseOpt
    have hPreEq : V.Pre = V0.Pre := applyFuseOpt_pre V0 fuseOpt
    let compNs := rawCompNs + fuseNs
    if hFit : bs1.size + bs2.size + workBytes < USize.size then
      match ← runItersWith V bs1 bs2 workBytes cfg.iters (hPreEq ▸ trivial) hFit
          (fun _ _ => ()) with
      | .error e => IO.eprintln s!"ERROR: {e}"; return 1
      | .ok (st, _) =>
        let runNs := st.initMemNs + st.runSafeNs
        IO.println (s!"bench=bv prog_bytes={prog.size} fuel={cfg.fuel} " ++
          s!"work_bytes={workBytes} iters={cfg.iters} rc={st.rc} " ++
          s!"fused={doFuse} ins={V.P.code.size} compile_ms={fmtMs compNs} " ++
          s!"fuse_ms={fmtMs fuseNs} initMem_ms={fmtMs st.initMemNs} " ++
          s!"runSafe_ms={fmtMs st.runSafeNs} run_ms={fmtMs runNs}")
        return 0
    else
      IO.eprintln "ERROR: bv buffer exceeds USize.size"
      return 1

private def withPreparedKissat (doPrepass doFuse : Bool) (onErr : String → IO UInt32)
    (k : Nat → Nat → Nat → Nat → (V : Verified6) → (∀ a b c, V.Pre a b c) → IO UInt32) :
    IO UInt32 := do
  if doPrepass then
    let t0 ← IO.monoNanosNow
    ioApplyBarrierCPS
      (fiPrepass LeanQbe.T.Examples.Kissat.Build.Inl.Full.fullPlan) kissatFiMod
      fun M' hM' => do
        let t1 ← IO.monoNanosNow
        let optNs := t1 - t0
        match ← timedCompile M' with
        | .error e => onErr s!"compile kissatFiOptDualMod failed: {e}"
        | .ok (rawCompNs, ⟨_, hc⟩) =>
          let V0 := kissatFiOptDual_verified6_of hM' hc
          let (fuseNs, fuseOpt) ← timedFuseProg doFuse V0.P
          let V := applyFuseOpt V0 fuseOpt
          have hPreEq : V.Pre = V0.Pre := applyFuseOpt_pre V0 fuseOpt
          k optNs rawCompNs fuseNs V0.P.code.size V (fun _ _ _ => hPreEq ▸ trivial)
  else
    match ← timedCompile kissatFiMod with
    | .error e => onErr s!"compile kissatFiMod failed: {e}"
    | .ok (rawCompNs, ⟨_, hc⟩) =>
      let V0 := kissatFiDual_full_verified6 hc
      let (fuseNs, fuseOpt) ← timedFuseProg doFuse V0.P
      let V := applyFuseOpt V0 fuseOpt
      have hPreEq : V.Pre = V0.Pre := applyFuseOpt_pre V0 fuseOpt
      k 0 rawCompNs fuseNs V0.P.code.size V (fun _ _ _ => hPreEq ▸ trivial)

private def runKissatOne (V : Verified6) (hPre : ∀ a b c, V.Pre a b c)
    (doPrepass doFuse : Bool) (optNs compNs fuseNs : Nat) (cfg : KissatCfg) (path : String) :
    IO UInt32 := do
  let cnf ← IO.FS.readBinFile path
  let bs1 := kissatFiInput1 cfg.fuel cnf
  let bs2 := ByteArray.empty
  if hFit : bs1.size + bs2.size + cfg.workBytes < USize.size then
    let res ← runItersWith V bs1 bs2 cfg.workBytes cfg.iters (hPre _ _ _) hFit fun rc mem' =>
      if rc == 10 && cfg.checkModel then
        let model := extractKissatModelFromMem bs1.size bs2.size mem'
        some (kissatFiRecheckModelBA cnf model)
      else
        none
    match res with
    | .error e => IO.eprintln s!"ERROR ({path}): {e}"; return 1
    | .ok (st, modelChk) =>
      let runNs := st.initMemNs + st.runSafeNs
      let modelStr := match modelChk with
        | some true => "ok"
        | some false => "FAIL"
        | none => "na"
      IO.println (s!"bench=kissat file={path} cnf_bytes={cnf.size} work_bytes={cfg.workBytes} " ++
        s!"fuel={cfg.fuel} iters={cfg.iters} rc={st.rc} model={modelStr} " ++
        s!"prepass={doPrepass} fused={doFuse} ins={V.P.code.size} " ++
        s!"compile_ms={fmtMs compNs} opt_ms={fmtMs optNs} fuse_ms={fmtMs fuseNs} " ++
        s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs} run_ms={fmtMs runNs}")
      if modelChk == some false then
        IO.eprintln s!"ERROR ({path}): SAT model re-check failed!"
        return 1
      return 0
  else
    IO.eprintln s!"ERROR ({path}): kissat buffer exceeds USize.size"
    return 1

private def runKissatFiles (V : Verified6) (hPre : ∀ a b c, V.Pre a b c)
    (doPrepass doFuse : Bool) (optNs compNs fuseNs : Nat) (cfg : KissatCfg) :
    List String → IO UInt32
  | [] => pure 0
  | p :: rest => do
    let rc ← runKissatOne V hPre doPrepass doFuse optNs compNs fuseNs cfg p
    if rc != 0 then pure rc
    else runKissatFiles V hPre doPrepass doFuse optNs compNs fuseNs cfg rest

private def runKissatCmd (doPrepass doFuse : Bool) (args : List String) : IO UInt32 := do
  let cfg ← match parseKissatArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  if cfg.cnfPaths.isEmpty then
    IO.eprintln "ERROR: kissat requires at least one DIMACS .cnf file"
    return 2
  withPreparedKissat doPrepass doFuse (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
    fun optNs rawCompNs fuseNs _rawIns V hPre => do
      let compNs := optNs + rawCompNs + fuseNs
      runKissatFiles V hPre doPrepass doFuse optNs compNs fuseNs cfg cfg.cnfPaths

/-! ## 6. End-to-End Verified `self-test` Subcommand -/

private def checkEq (label : String) (got exp : UInt64) : IO Bool := do
  if got == exp then
    pure true
  else
    IO.eprintln s!"FAIL [{label}]: expected rc={exp}, got rc={got}"
    pure false

private def runSelfTest (doPrepass doFuse : Bool) : IO UInt32 := do
  let mut ok := true
  -- 1. Collatz (`Verified6.ofSpec` + optional `Verified6.fuse` + `runFastInterpRc`).
  match ← timedCompile collatzFiMod with
  | .error e => IO.eprintln s!"FAIL [collatz compile]: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := collatzFi_verified6 hc
    let (fuseNs, fuseOpt) ← timedFuseProg doFuse V0.P
    let V := applyFuseOpt V0 fuseOpt
    have hPreEq : V.Pre = V0.Pre := applyFuseOpt_pre V0 fuseOpt
    let compNs := rawCompNs + fuseNs
    let cases : List (String × UInt64 × UInt64 × UInt64) :=
      [ ("collatz(6,8)", 6, 8, 1)
      , ("collatz(27,200)", 27, 200, 1)
      , ("collatz(27,50)", 27, 50, 0)
      , ("collatz(837799,1000)", 837799, 1000, 1) ]
    for (lbl, n, fuel, exp) in cases do
      let bs1 := mkFiInput1 n fuel ByteArray.empty
      if hFit : bs1.size + ByteArray.empty.size + 0 < USize.size then
        let rcDirect := runFastInterpRc V bs1 ByteArray.empty 0 (hPreEq ▸ trivial) hFit
        let (st, _) ← runSplitWith V bs1 ByteArray.empty 0 (hPreEq ▸ trivial) hFit (fun _ _ => ())
        ok := ok && (← checkEq s!"{lbl} direct" rcDirect exp)
        ok := ok && (← checkEq s!"{lbl} split" st.rc exp)
        IO.println (s!"self-test {lbl}: rc={st.rc} (expected {exp}) fused={doFuse} " ++
          s!"ins={V0.P.code.size}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
          s!"fuse_ms={fmtMs fuseNs} initMem_ms={fmtMs st.initMemNs} " ++
          s!"runSafe_ms={fmtMs st.runSafeNs}")
      else
        IO.eprintln s!"FAIL [{lbl}]: fit"; ok := false

  -- 2. LRAT (`lratBytes_verified6` + optional `Verified6.fuse` + `runFastInterpRc/With`).
  match ← timedCompile lratBytesModule with
  | .error e => IO.eprintln s!"FAIL [lrat compile]: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := lratBytes_verified6 hc
    let (fuseNs, fuseOpt) ← timedFuseProg doFuse V0.P
    let V := applyFuseOpt V0 fuseOpt
    have hPreEq : V.Pre = V0.Pre := applyFuseOpt_pre V0 fuseOpt
    let compNs := rawCompNs + fuseNs
    let cnf := toBA nvDimacsBytes
    let prfOk := toBA nvLratAcceptBytes
    let prfBad := toBA nvLratRejectBytes
    if hOk : cnf.size + prfOk.size + 512 < USize.size then
      let withOk := runFastInterpWith V cnf prfOk 512 (hPreEq ▸ trivial) hOk
        fun rc mem' => rc == 1 && mem'.size == cnf.size + prfOk.size + 512
      let (stOk, _) ← runSplitWith V cnf prfOk 512 (hPreEq ▸ trivial) hOk (fun _ _ => ())
      if !withOk then IO.eprintln "FAIL [lrat accept runFastInterpWith]"; ok := false
      ok := ok && (← checkEq "lrat(accept)" stOk.rc 1)
      IO.println (s!"self-test lrat(accept): rc={stOk.rc} (expected 1) fused={doFuse} " ++
        s!"ins={V0.P.code.size}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
        s!"fuse_ms={fmtMs fuseNs} initMem_ms={fmtMs stOk.initMemNs} " ++
        s!"runSafe_ms={fmtMs stOk.runSafeNs}")
    else
      IO.eprintln "FAIL [lrat accept]: fit"; ok := false
    if hBad : cnf.size + prfBad.size + 512 < USize.size then
      let rcBad := runFastInterpRc V cnf prfBad 512 (hPreEq ▸ trivial) hBad
      ok := ok && (← checkEq "lrat(reject)" rcBad 0)
      IO.println s!"self-test lrat(reject): rc={rcBad} (expected 0)"
    else
      IO.eprintln "FAIL [lrat reject]: fit"; ok := false

  -- 3. Arisca (`ariscaFi_verified6` + optional `Verified6.fuse` on `2×2` multiplier -> `20`).
  match ← timedCompile ariscaFiMod with
  | .error e => IO.eprintln s!"FAIL [arisca compile]: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := ariscaFi_verified6 hc
    let (fuseNs, fuseOpt) ← timedFuseProg doFuse V0.P
    let V := applyFuseOpt V0 fuseOpt
    have hPreEq : V.Pre = V0.Pre := applyFuseOpt_pre V0 fuseOpt
    let compNs := rawCompNs + fuseNs
    let bs1 := ariscaFiInput1 (toBA mul2AigBytes)
    let bs2 := toBA mul2ArtBytes
    if hFit : bs1.size + bs2.size + 16384 < USize.size then
      let rcDirect := runFastInterpRc V bs1 bs2 16384 (hPreEq ▸ trivial) hFit
      let (st, _) ← runSplitWith V bs1 bs2 16384 (hPreEq ▸ trivial) hFit (fun _ _ => ())
      ok := ok && (← checkEq "arisca(mul2) direct" rcDirect 20)
      ok := ok && (← checkEq "arisca(mul2) split" st.rc 20)
      IO.println (s!"self-test arisca(mul2): rc={st.rc} (expected 20) fused={doFuse} " ++
        s!"ins={V0.P.code.size}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
        s!"fuse_ms={fmtMs fuseNs} initMem_ms={fmtMs st.initMemNs} " ++
        s!"runSafe_ms={fmtMs st.runSafeNs}")
    else
      IO.eprintln "FAIL [arisca mul2]: fit"; ok := false

  -- 4. Bitblast (`486`-fn `bvFi_verified6` + optional `Verified6.fuse` on `BCONST false` -> `20`).
  match ← timedCompile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) with
  | .error e => IO.eprintln s!"FAIL [bv compile]: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := bvFi_verified6 hc
    let (fuseNs, fuseOpt) ← timedFuseProg doFuse V0.P
    let V := applyFuseOpt V0 fuseOpt
    have hPreEq : V.Pre = V0.Pre := applyFuseOpt_pre V0 fuseOpt
    let compNs := rawCompNs + fuseNs
    let bs1 := bvFiInput1 16 (toBA trivUnsatProgBytes)
    if hFit : bs1.size + ByteArray.empty.size + 4096 < USize.size then
      let rcDirect := runFastInterpRc V bs1 ByteArray.empty 4096 (hPreEq ▸ trivial) hFit
      let (st, _) ← runSplitWith V bs1 ByteArray.empty 4096 (hPreEq ▸ trivial) hFit (fun _ _ => ())
      ok := ok && (← checkEq "bv(BCONST false) direct" rcDirect 20)
      ok := ok && (← checkEq "bv(BCONST false) split" st.rc 20)
      IO.println (s!"self-test bv(BCONST false): rc={st.rc} (expected 20) fused={doFuse} " ++
        s!"ins={V0.P.code.size}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
        s!"fuse_ms={fmtMs fuseNs} initMem_ms={fmtMs st.initMemNs} " ++
        s!"runSafe_ms={fmtMs st.runSafeNs}")
    else
      IO.eprintln "FAIL [bv BCONST false]: fit"; ok := false

  -- 5. Kissat (`422`-fn `kissatFiMod` + optional `fiPrepass` + `Verified6.fuse` on SAT + PHP).
  let kissatRc ← withPreparedKissat doPrepass doFuse
    (fun e => do IO.eprintln s!"FAIL [kissat compile]: {e}"; return 1)
    fun optNs rawCompNs fuseNs rawIns V hPre => do
      let mut ok := ok
      let compNs := optNs + rawCompNs + fuseNs
      let workLen := 1 * 1024 * 1024
      let fuel : UInt64 := 100000000
      let satCnf := sat3DimacsStr.toUTF8
      let satBs1 := kissatFiInput1 fuel satCnf
      if hSat : satBs1.size + ByteArray.empty.size + workLen < USize.size then
        let (st, modelOk) ← runSplitWith V satBs1 ByteArray.empty workLen (hPre _ _ _) hSat
          fun rc mem' =>
            rc == 10 && kissatFiRecheckModelBA satCnf (extractKissatModelFromMem satBs1.size 0 mem')
        ok := ok && (← checkEq "kissat(sat3)" st.rc 10)
        if !modelOk then
          IO.eprintln "FAIL [kissat(sat3)]: model re-check returned false"; ok := false
        IO.println (s!"self-test kissat(sat3): rc={st.rc} model_ok={modelOk} (expected 10) " ++
          s!"prepass={doPrepass} fused={doFuse} ins={rawIns}->{V.P.code.size} " ++
          s!"compile_ms={fmtMs compNs} opt_ms={fmtMs optNs} " ++
          s!"fuse_ms={fmtMs fuseNs} initMem_ms={fmtMs st.initMemNs} " ++
          s!"runSafe_ms={fmtMs st.runSafeNs}")
      else
        IO.eprintln "FAIL [kissat(sat3)]: fit"; ok := false
      for (lbl, cnfStr) in [("php(3,2)", mkPhpDimacs 3 2), ("php(4,3)", mkPhpDimacs 4 3)] do
        let cnf := cnfStr.toUTF8
        let bs1 := kissatFiInput1 fuel cnf
        if hFit : bs1.size + ByteArray.empty.size + workLen < USize.size then
          let (st, _) ← runSplitWith V bs1 ByteArray.empty workLen (hPre _ _ _) hFit
            (fun _ _ => ())
          ok := ok && (← checkEq s!"kissat({lbl})" st.rc 20)
          IO.println (s!"self-test kissat({lbl}): rc={st.rc} (expected 20) " ++
            s!"prepass={doPrepass} fused={doFuse} ins={rawIns}->{V.P.code.size} " ++
            s!"compile_ms={fmtMs compNs} opt_ms={fmtMs optNs} " ++
            s!"fuse_ms={fmtMs fuseNs} initMem_ms={fmtMs st.initMemNs} " ++
            s!"runSafe_ms={fmtMs st.runSafeNs}")
        else
          IO.eprintln s!"FAIL [kissat({lbl})]: fit"; ok := false
      if ok then return 0 else return 1

  if ok && kissatRc == 0 then
    IO.println s!"self-test (prepass={doPrepass} fused={doFuse}): ALL PASSED"
    return 0
  else
    IO.eprintln s!"self-test (prepass={doPrepass} fused={doFuse}): FAILED"
    return 1

private def usageText : String :=
  "usage: fastinterp_bench [--no-prepass | --prepass] [--no-fuse | --fuse] <subcommand>\n" ++
  "  self-test [--no-prepass] [--no-fuse]\n" ++
  "  collatz [--no-fuse] [--n <N>] [--fuel <F>] [--iters <K>]\n" ++
  "  lrat    [--no-fuse] [--cnf <file> --lrat <file>] [--work-bytes <B>] [--iters <K>]\n" ++
  "  arisca  [--no-fuse] [--aig <file> --art <file>] [--work-bytes <B>] [--iters <K>]\n" ++
  "  bv      [--no-fuse] [--prog <file>] [--fuel <F>] [--work-bytes <B>] [--iters <K>]\n" ++
  "  kissat  [--no-prepass] [--no-fuse] [--work-mib <M> | --work-bytes <B>] [--fuel <F>]\n" ++
  "          [--iters <K>] [--check-model | --no-check-model] <cnf-file>..."

private def extractModeFlags :
    List String → Bool → Bool → List String → Bool × Bool × List String
  | [], doPrepass, doFuse, acc => (doPrepass, doFuse, acc.reverse)
  | "--no-prepass" :: rest, _, doFuse, acc => extractModeFlags rest false doFuse acc
  | "--prepass" :: rest, _, doFuse, acc => extractModeFlags rest true doFuse acc
  | "--no-fuse" :: rest, doPrepass, _, acc => extractModeFlags rest doPrepass false acc
  | "--fuse" :: rest, doPrepass, _, acc => extractModeFlags rest doPrepass true acc
  | a :: rest, doPrepass, doFuse, acc => extractModeFlags rest doPrepass doFuse (a :: acc)

private def runMain (args : List String) : IO UInt32 := do
  let (doPrepass, doFuse, restArgs) := extractModeFlags args true true []
  match restArgs with
  | [] | ["-h"] | ["--help"] =>
    IO.println usageText
    return 0
  | "self-test" :: [] => runSelfTest doPrepass doFuse
  | "self-test" :: bad :: _ =>
    IO.eprintln s!"ERROR: self-test: unexpected argument '{bad}'"
    return 2
  | "collatz" :: rest => runCollatzCmd doFuse rest
  | "lrat" :: rest => runLratCmd doFuse rest
  | "arisca" :: rest => runAriscaCmd doFuse rest
  | "bv" :: rest => runBvCmd doFuse rest
  | "kissat" :: rest => runKissatCmd doPrepass doFuse rest
  | cmd :: _ =>
    IO.eprintln s!"ERROR: unknown subcommand '{cmd}'"
    IO.eprintln usageText
    return 2

end LeanQbe.T.FastInterp.BenchMain

/-- Standalone executable entrypoint for `fastinterp_bench`. -/
public def main (args : List String) : IO UInt32 :=
  LeanQbe.T.FastInterp.BenchMain.runMain args
