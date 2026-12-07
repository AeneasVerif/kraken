/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Proofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `GrindCheckers.BvPoly.Cert`: `NativeProc`, `runExec` / `probeExec`, `FastInterp`, & `#assert_std3`

Arch-free (`0` `Amd64`/`Arm64` imports, `<= std3`) verified certificate interface for the
16-function modular `BitVec w` (`w ∈ {8, 16, 32, 64}`) sparse polynomial checker:

1. **`bvPolyUnit` & `bvPolyInterpReal`**: closed `QbeUnit` and `@[interp_realization]`
   automatically discovered by `LeanQbe.Attest.runExec` and `probeExec`.
2. **`bvPolyProc (workLen)`**: arch-free `NativeProc` (`outs = #[]`, zero copyback, length-only
   `nativeArenaDom` for kernel-fast `runExec`) + `bvPolyProc4K` / `64K` / `512K`.
3. **`probeExec` / `InterpVM` helpers**: `bvPolyInterpCallBA`, `bvPolyProbeBA` (dynamic scratch
   probing of `(acc_len, ppos)` at `work + 6 * cap * 8`), and `bvPoly_interpBA_returns`.
4. **`FastInterp` (`Verified6.slotAlloc.fuse.pack64`)**: `bvPolyVerified6`,
   `bvPoly_fastinterp_eq_sound`, and `bvPoly_fastinterp_unsat_sound`.
5. **Top-level soundness bridges (`<= std3`)**: `bvPoly_post_eq_sound`, `bvPoly_post_unsat_sound`,
   `bvPoly_returns_eq_sound`, `bvPoly_returns_unsat_sound`, and `#assert_std3` audits.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.BvPoly

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open scoped LeanQbe.T.FC

/-! ## 1. Verified `QbeUnit` & `@[interp_realization]` -/

/-- Closed verified `QbeUnit` of the 16-function `BVP1` sparse polynomial checker. -/
@[expose] public def bvPolyUnit : QbeUnit :=
  ⟨bvpoly_module, bvPolyEnv, bvPolyModule_ok⟩

public theorem bvpoly_module_externs : bvpoly_module.externs = [] := rfl

public theorem bvpoly_check_bytes_mem : bvpoly_check_bytes ∈ bvpoly_module.fns := by
  simp [bvpoly_module, bvpoly_fns]

/-- Certified interpreter realization of `bvPolyUnit`, registered for automatic
`LeanQbe.Attest.runExec` / `probeExec` discovery via `@[interp_realization]`. -/
@[expose, interp_realization] public def bvPolyInterpReal : InterpRealization bvPolyUnit :=
  InterpRealization.ofUnit bvPolyUnit bvpoly_module_externs

/-! ## 2. Arch-Free `NativeProc` (`outs = #[]`, Kernel-Fast `nativeArenaDom`) -/

/-- Zero-copyback 6-arg C ABI for `bvpoly_check_bytes(prob, plen, cert, clen, work, wlen)`. -/
@[expose] public def bvPolyAbi (workLen : Nat := 65536) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen]

/-- Decidable length-only arena domain (`prob_len + cert_len + workLen ≤ maxNativeArenaBytes`). -/
@[expose] public def bvPolyDom (workLen : Nat := 65536) : NativeDom :=
  nativeArenaDom (bvPolyAbi workLen) maxNativeArenaBytes

/-- Soundness postcondition: returns `0` or `1`, and `1` certifies `BvPolyValid` on `ins[0]`. -/
@[expose] public def bvPolyPost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 →
    ∃ (_ : 0 < ins.size) (ps : List (BitVec 64)) (p : BvPolyProb),
      bytesOf (t := i64) ps = ins[0] ∧ parseProbWords ps = some p ∧ BvPolyValid p)

private theorem len01_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp

private theorem toNat_ofNat_len {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Arch-free `QbeCallSpec` contract for `bvpoly_check_bytes` at any scratch size `workLen`. -/
public theorem bvPoly_callSpec (workLen : Nat := 65536) :
    QbeCallSpec bvPolyUnit "bvpoly_check_bytes" (bvPolyAbi workLen) (bvPolyDom workLen)
      bvPolyPost := by
  refine ⟨bvpoly_check_bytes_body, ?_, rfl, fun _ h => h, ?_⟩
  · simp [bvPolyUnit, bvpoly_module, bvpoly_fns, bvpoly_check_bytes, nativeSig,
      bvPolyAbi, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' : (bvPolyAbi workLen).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (bvPolyAbi workLen).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + workLen ≤ 2 ^ 40 := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [bvPolyAbi, NativeAbi.ofArgs, maxNativeArenaBytes] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, bvPolyAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by simpa [bvPolyAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen2
  · simp at hinLen2
  rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
  · simp at hscrLen1
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hb1 : b1 = ins[1] := hinEq 1 (by omega)
    have hb2 : b2.length = workLen := by
      have := hscrEq 0 (by simp [bvPolyAbi, NativeAbi.ofArgs])
      simp [bvPolyAbi, NativeAbi.ofArgs] at this
      rw [this, List.length_replicate]
    have hpair := len01_le_sum (xs := ins.toList) (by simpa using hinsLen)
    have hl0 : b0.length ≤ 2 ^ 40 := by
      rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
    have hl1 : b1.length ≤ 2 ^ 40 := by
      rw [hb1]; change (ins.toList[1]'(by simp; omega)).length ≤ _; omega
    have hm' : (bytes p0 b0 ⋆ bytes p1 b1 ⋆ bytes p2 b2 ⋆ arenaMem inRest) m := by
      dsimp only [arenaMem] at hm
      rw [Std.ExtHashMap.sep_emp] at hm
      simp only [bytes]
      framecalc
    refine bvpoly_check_bytes_wp bvPolyEnv (fun _ _ _ _ h => h) _ m _ _
      ⟨b0, b1, b2, arenaMem inRest, hm',
        toNat_ofNat_len (n := b0.length) (by omega),
        toNat_ofNat_len (n := b1.length) (by omega),
        toNat_ofNat_len (n := b2.length) (by omega),
        by omega, by omega, by omega,
        fun r _ _ _ hr01 _ hok =>
          ⟨#[], ArenaReadsOuts.empty, hr01, fun h1 => ?_⟩⟩
    obtain ⟨ps, p, hps, hp, hv⟩ := hok h1
    rw [hb0] at hps
    exact ⟨by omega, ps, p, hps, hp, hv⟩
  · simp at hscrLen1

/-- Arch-free verified `NativeProc` for `bvpoly_check_bytes` with scratch size `workLen` bytes. -/
@[expose] public def bvPolyProc (workLen : Nat := 65536) : NativeProc where
  unit := bvPolyUnit
  fn := "bvpoly_check_bytes"
  abi := bvPolyAbi workLen
  dom := bvPolyDom workLen
  post := bvPolyPost
  spec := bvPoly_callSpec workLen

/-- Preset `NativeProc` with `4 KiB` scratch (`cap = 64` terms). -/
@[expose] public def bvPolyProc4K : NativeProc := bvPolyProc 4096

/-- Preset `NativeProc` with `64 KiB` scratch (`cap = 1024` terms). -/
@[expose] public def bvPolyProc64K : NativeProc := bvPolyProc 65536

/-- Preset `NativeProc` with `512 KiB` scratch (`cap = 8192` terms). -/
@[expose] public def bvPolyProc512K : NativeProc := bvPolyProc 524288

/-- Sufficient arithmetic condition for `bvPolyDom workLen #[a, b] = true`. -/
public theorem bvPolyDom_of_len_le {workLen : Nat} {a b : List UInt8}
    (h : a.length + b.length + workLen ≤ maxNativeArenaBytes) :
    bvPolyDom workLen #[a, b] = true := by
  simp only [bvPolyDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, bvPolyAbi, NativeAbi.ofArgs], ?_⟩
  simp only [bvPolyAbi, NativeAbi.ofArgs, List.toList_toArray,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- Empty inputs are in `bvPolyDom` for every `workLen ≤ maxNativeArenaBytes`. -/
public theorem bvPolyDom_empty {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    bvPolyDom workLen #[ [], [] ] = true :=
  bvPolyDom_of_len_le (by simpa using hw)

/-- Consistency: `bvPoly_callSpec` is non-vacuous at every valid `workLen`. -/
public theorem bvPolyProc_consistent {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec bvPolyUnit "bvpoly_check_bytes" (bvPolyAbi workLen) (bvPolyDom workLen)
      (fun _ _ => False) :=
  (nativeProc_consistent_closed (P := bvPolyProc workLen) (ins := #[ [], [] ])
    bvpoly_module_externs (bvPolyDom_empty hw)).1

/-- Totality: every valid `workLen` has a verified `bvPolyProc` run satisfying `bvPolyPost`. -/
public theorem bvPolyProc_exists_returns {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    ∃ obs, (bvPolyProc workLen).Returns #[ [], [] ] obs ∧ bvPolyPost #[ [], [] ] obs := by
  obtain ⟨obs, hret, hpost⟩ :=
    interpModule_exists_returns (P := bvPolyProc workLen) (ins := #[ [], [] ])
      bvpoly_module_externs (bvPolyDom_empty hw)
  exact ⟨obs, hret, hpost⟩

/-! ## 3. `InterpVM` (`runExec .interpOnly`) & `probeExec` Scratch-Probe Helpers -/

/-- Pre-flattened `FlatModule` for `bvpoly_module`. -/
@[expose] public def bvPolyFlatMod : FlatModule :=
  FlatModule.ofModule bvpoly_module

/-- Execute `bvpoly_check_bytes` via the verified `InterpVM` backend (`runExec .interpOnly`). -/
@[expose] public def bvPolyInterpCallBA (workLen : Nat) (probBA certBA : ByteArray)
    (fuel : Nat := 20000000) : InterpBAResult :=
  interpFlatCallBA bvPolyFlatMod "bvpoly_check_bytes" (bvPolyAbi workLen) #[probBA, certBA] fuel

/-- Dynamic scratch-slice probe descriptor for the 16-byte state `(acc_len, ppos)` stored at
`work + 6 * (workLen >>> 6) * 8` (`probeExec` companion!). -/
@[expose] public def bvPolyStateProbeSlice (workLen : Nat) : Array (Nat × Nat × Nat) :=
  let cap := workLen >>> 6
  #[(0, 48 * cap, 16)]

/-- Execute `bvpoly_check_bytes` under `interpFlatProbeBA` (`probeExec` backend) and read back
dynamic scratch slices (default: `(acc_len, ppos)` state words). -/
@[expose] public def bvPolyProbeBA (workLen : Nat) (probBA certBA : ByteArray)
    (reads : Array (Nat × Nat × Nat) := bvPolyStateProbeSlice workLen)
    (fuel : Nat := 20000000) : InterpBAResult :=
  interpFlatProbeBA bvPolyFlatMod "bvpoly_check_bytes" (bvPolyAbi workLen)
    #[probBA, certBA] reads fuel

/-- Decode the two `u64` words `(acc_len, ppos)` from a 16-byte `bvPolyStateProbeSlice` output. -/
@[expose] public def decodeProbeState (bs : ByteArray) : Option (UInt64 × UInt64) :=
  if bs.size < 16 then none
  else
    let rd (off : Nat) : UInt64 := Id.run do
      let mut v : UInt64 := 0
      for i in [0:8] do
        v := v ||| (bs.get! (off + i)).toUInt64 <<< (UInt64.ofNat (8 * i))
      return v
    some (rd 0, rd 8)

/-! ## 4. Verified `FastInterp` (`Verified6` + `SlotAlloc` + `Fuse` + `Pack64`) -/

/-- Base-0 `FastInterp` precondition (`prob`, `cert`, `work` each `< 2^60` bytes). -/
@[expose] public def BvPolyFiPre (prob cert : List UInt8) (workLen : Nat) : Prop :=
  prob.length < 2 ^ 60 ∧ cert.length < 2 ^ 60 ∧ workLen < 2 ^ 60

/-- Base-0 `FastInterp` postcondition certifying `BvPolyValid` whenever `rc = 1`. -/
@[expose] public def BvPolyFiPost (prob _cert : List UInt8) (_workLen : Nat)
    (rc : BitVec 64) (_m' : Mem 64) : Prop :=
  (rc = 0#64 ∨ rc = 1#64) ∧
  (rc = 1#64 →
    ∃ (ps : List (BitVec 64)) (p : BvPolyProb),
      bytesOf (t := i64) ps = prob ∧ parseProbWords ps = some p ∧ BvPolyValid p)

/-- `Spec6At` contract for `bvpoly_check_bytes` at base-0 `(0, len1, len1, len2, len1+len2, n)`. -/
public theorem bvPoly_spec6At :
    Spec6At bvPolyEnv bvpoly_module bvpoly_check_bytes BvPolyFiPre BvPolyFiPost := by
  refine Spec6At.ofAllAddrs (AddrOk := fun _ _ _ => True) ⟨rfl, rfl⟩
    (fun _ _ _ _ => trivial) ?_
  intro bs1 bs2 n p1' p2' po' m ⟨h1, h2, h3⟩ _ hp1 hp2 hpo hm
  have hreg : (region po' n ⋆ (bytes p1' bs1 ⋆ bytes p2' bs2)) m := by
    framecalc using hm
  obtain ⟨wb, hwbl, hmWb⟩ := region_sep_elim hreg
  have hm3 : (bytes p1' bs1 ⋆ bytes p2' bs2 ⋆ bytes po' wb ⋆ emp) m := by
    change (bytes p1' bs1 ⋆ bytes p2' bs2 ⋆ Eq (wb.At po') ⋆ emp) m
    framecalc using hmWb
  exact bvPolyModule_ok.ofModule.wp_mem bvpoly_check_bytes_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem bvpoly_check_bytes_mem),
      bs1, bs2, wb, emp, hm3,
      toNat_ofNat_len (by omega), toNat_ofNat_len (by omega),
      (toNat_ofNat_len (by omega)).trans hwbl.symm,
      h1, h2, hwbl ▸ h3,
      fun r _ _ _ hr01 _ hok => ⟨hr01, hok⟩⟩

/-- Unoptimized runtime-compiled `Verified6` bundle for `bvpoly_module`. -/
@[expose] public def bvPolyVerified6Raw {P : Prog}
    (hc : FastInterp.compile bvpoly_module = .ok P) : Verified6 :=
  Verified6.ofSpec bvPolyModule_ok bvpoly_module_externs bvpoly_check_bytes_mem bvPoly_spec6At hc

/-- Slot-allocated and superinstruction-fused `Verified6` bundle for `bvpoly_module` (`<= std3`). -/
@[expose] public def bvPolyVerified6 {P : Prog}
    (hc : FastInterp.compile bvpoly_module = .ok P) : Verified6 :=
  (bvPolyVerified6Raw hc).slotAlloc.fuse

/-- Word-level certificate extracted from `runFastInterpPackedRc (bvPolyVerified6 hc) ... = 1`. -/
public theorem bvPoly_fastinterp_rc_valid {P : Prog}
    (hc : FastInterp.compile bvpoly_module = .ok P)
    (pp : PackedProg := (bvPolyVerified6 hc).pack64)
    (probBA certBA : ByteArray) (workLen : Nat)
    (hPre : BvPolyFiPre probBA.data.toList certBA.data.toList workLen)
    (hFit : probBA.size + certBA.size + workLen < USize.size)
    (h1 : runFastInterpPackedRc (bvPolyVerified6 hc) pp probBA certBA workLen hPre hFit = 1) :
    ∃ (ps : List (BitVec 64)) (p : BvPolyProb),
      bytesOf (t := i64) ps = probBA.data.toList ∧ parseProbWords ps = some p ∧ BvPolyValid p := by
  obtain ⟨_, _, _, _, _, hok⟩ :=
    runFastInterpPackedRc_post (bvPolyVerified6 hc) pp probBA certBA workLen hPre hFit
  exact hok (congrArg UInt64.toBitVec h1)

/-! ## 5. Injectivity of `bytesOf (t := i64)` & Top-Level Soundness Bridges (`<= std3`) -/

private theorem bv64_toInt_take64 (w : BitVec 64) :
    (w.toInt).take 64 = (w.toNat : Int) := by
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hw := w.isLt
  cases w.msb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · simp only [↓reduceIte]
    have hsub : ((w.toNat : Int) - 18446744073709551616) % 18446744073709551616 =
        (w.toNat : Int) % 18446744073709551616 := Int.sub_emod_right _ _
    change ((w.toNat : Int) - 18446744073709551616) % 18446744073709551616 = _
    rw [hsub]
    exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem toBytes8_bv64_inj {a b : BitVec 64}
    (h : Int.toBytes 8 a.toInt = Int.toBytes 8 b.toInt) : a = b := by
  have hof := congrArg Int.ofBytes h
  rw [ofBytes_toBytes 8 a.toInt, ofBytes_toBytes 8 b.toInt,
      show 8 * 8 = 64 from rfl, bv64_toInt_take64, bv64_toInt_take64] at hof
  exact BitVec.eq_of_toNat_eq (Int.ofNat.inj hof)

/-- `bytesOf (t := i64)` is injective on `List (BitVec 64)`. -/
public theorem bytesOf64_inj : ∀ {xs ys : List (BitVec 64)},
    bytesOf (t := i64) xs = bytesOf (t := i64) ys → xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h => by
    have hl := congrArg List.length h
    change (Int.toBytes 8 _ ++ _).length = 0 at hl
    rw [List.length_append, Int.toBytes_length] at hl
    omega
  | [], _ :: _, h => by
    have hl := congrArg List.length h
    change 0 = (Int.toBytes 8 _ ++ _).length at hl
    rw [List.length_append, Int.toBytes_length] at hl
    omega
  | x :: xs, y :: ys, h => by
    change Int.toBytes 8 x.toInt ++ bytesOf (t := i64) xs =
      Int.toBytes 8 y.toInt ++ bytesOf (t := i64) ys at h
    have hlen : (Int.toBytes 8 x.toInt).length = (Int.toBytes 8 y.toInt).length := by
      simp [Int.toBytes_length]
    obtain ⟨hhd, htl⟩ := List.append_inj h hlen
    rw [toBytes8_bv64_inj hhd, bytesOf64_inj htl]

/-- **Unified `NativeProc` Mode-0 Ideal-Membership / Equality Soundness (`<= std3`)**:
if `bvPolyPost ins ⟨1#64, #[]⟩` holds where `ins[0] = bytesOf (t := i64) ws` and
`parseProbWords ws = some p` with `p.mode = 0`, then for every variable assignment
`env : Nat → BitVec p.width` satisfying `HypsZero env p.hyps`,
`evalSop env p.lhsProds = evalSop env p.rhsProds`. -/
public theorem bvPoly_post_eq_sound {ins : Array (List UInt8)} {ws : List (BitVec 64)}
    {p : BvPolyProb}
    (hpost : bvPolyPost ins ⟨1#64, #[]⟩)
    (h0 : 0 < ins.size)
    (hbytes : bytesOf (t := i64) ws = ins[0])
    (hparse : parseProbWords ws = some p)
    (hmode : p.mode = 0)
    (env : Nat → BitVec p.width) (hhyps : HypsZero env p.hyps) :
    evalSop env p.lhsProds = evalSop env p.rhsProds := by
  obtain ⟨_, ps, p', hps, hp', hv⟩ := hpost.2 rfl
  have hpsEq : ps = ws := bytesOf64_inj (hps.trans hbytes.symm)
  rw [hpsEq, hparse, Option.some.injEq] at hp'
  subst hp'
  exact bvPoly_eq_sound hv hmode env hhyps

/-- **Unified `NativeProc` Mode-1 Nullstellensatz Unsatisfiability Soundness (`<= std3`)**:
if `bvPolyPost ins ⟨1#64, #[]⟩` holds where `ins[0] = bytesOf (t := i64) ws` and
`parseProbWords ws = some p` with `p.mode = 1`, then `HypsZero env p.hyps` implies `False`. -/
public theorem bvPoly_post_unsat_sound {ins : Array (List UInt8)} {ws : List (BitVec 64)}
    {p : BvPolyProb}
    (hpost : bvPolyPost ins ⟨1#64, #[]⟩)
    (h0 : 0 < ins.size)
    (hbytes : bytesOf (t := i64) ws = ins[0])
    (hparse : parseProbWords ws = some p)
    (hmode : p.mode = 1)
    (env : Nat → BitVec p.width) (hhyps : HypsZero env p.hyps) :
    False := by
  obtain ⟨_, ps, p', hps, hp', hv⟩ := hpost.2 rfl
  have hpsEq : ps = ws := bytesOf64_inj (hps.trans hbytes.symm)
  rw [hpsEq, hparse, Option.some.injEq] at hp'
  subst hp'
  exact bvPoly_unsat_sound hv hmode env hhyps

/-- Direct `NativeProc.Returns` Mode-0 equality soundness (`runExec` / `Realization` ready). -/
public theorem bvPoly_returns_eq_sound {workLen : Nat} {ins : Array (List UInt8)}
    {ws : List (BitVec 64)} {p : BvPolyProb} {obs : NativeObs}
    (hret : (bvPolyProc workLen).Returns ins obs) (hrc : obs.rc = 1#64)
    (h0 : 0 < ins.size) (hbytes : bytesOf (t := i64) ws = ins[0])
    (hparse : parseProbWords ws = some p) (hmode : p.mode = 0)
    (env : Nat → BitVec p.width) (hhyps : HypsZero env p.hyps) :
    evalSop env p.lhsProds = evalSop env p.rhsProds := by
  have hp := NativeProc.post_of_returns hret
  exact bvPoly_post_eq_sound ⟨Or.inr rfl, fun _ => hp.2 hrc⟩ h0 hbytes hparse hmode env hhyps

/-- Direct `NativeProc.Returns` Mode-1 Nullstellensatz refutation soundness. -/
public theorem bvPoly_returns_unsat_sound {workLen : Nat} {ins : Array (List UInt8)}
    {ws : List (BitVec 64)} {p : BvPolyProb} {obs : NativeObs}
    (hret : (bvPolyProc workLen).Returns ins obs) (hrc : obs.rc = 1#64)
    (h0 : 0 < ins.size) (hbytes : bytesOf (t := i64) ws = ins[0])
    (hparse : parseProbWords ws = some p) (hmode : p.mode = 1)
    (env : Nat → BitVec p.width) (hhyps : HypsZero env p.hyps) :
    False := by
  have hp := NativeProc.post_of_returns hret
  exact bvPoly_post_unsat_sound ⟨Or.inr rfl, fun _ => hp.2 hrc⟩ h0 hbytes hparse hmode env hhyps

/-- **`FastInterp` (`Pack64`) Mode-0 Equality Soundness (`<= std3`, `0` observation axioms!)**. -/
public theorem bvPoly_fastinterp_eq_sound {P : Prog}
    (hc : FastInterp.compile bvpoly_module = .ok P)
    (pp : PackedProg := (bvPolyVerified6 hc).pack64)
    (probBA certBA : ByteArray) (workLen : Nat)
    (hPre : BvPolyFiPre probBA.data.toList certBA.data.toList workLen)
    (hFit : probBA.size + certBA.size + workLen < USize.size)
    (h1 : runFastInterpPackedRc (bvPolyVerified6 hc) pp probBA certBA workLen hPre hFit = 1)
    {ws : List (BitVec 64)} {p : BvPolyProb}
    (hbytes : bytesOf (t := i64) ws = probBA.data.toList)
    (hparse : parseProbWords ws = some p) (hmode : p.mode = 0)
    (env : Nat → BitVec p.width) (hhyps : HypsZero env p.hyps) :
    evalSop env p.lhsProds = evalSop env p.rhsProds := by
  obtain ⟨ps, p', hps, hp', hv⟩ :=
    bvPoly_fastinterp_rc_valid hc pp probBA certBA workLen hPre hFit h1
  have hpsEq : ps = ws := bytesOf64_inj (hps.trans hbytes.symm)
  rw [hpsEq, hparse, Option.some.injEq] at hp'
  subst hp'
  exact bvPoly_eq_sound hv hmode env hhyps

/-- **`FastInterp` (`Pack64`) Mode-1 Nullstellensatz Soundness (`<= std3`, `0` obs axioms!)**. -/
public theorem bvPoly_fastinterp_unsat_sound {P : Prog}
    (hc : FastInterp.compile bvpoly_module = .ok P)
    (pp : PackedProg := (bvPolyVerified6 hc).pack64)
    (probBA certBA : ByteArray) (workLen : Nat)
    (hPre : BvPolyFiPre probBA.data.toList certBA.data.toList workLen)
    (hFit : probBA.size + certBA.size + workLen < USize.size)
    (h1 : runFastInterpPackedRc (bvPolyVerified6 hc) pp probBA certBA workLen hPre hFit = 1)
    {ws : List (BitVec 64)} {p : BvPolyProb}
    (hbytes : bytesOf (t := i64) ws = probBA.data.toList)
    (hparse : parseProbWords ws = some p) (hmode : p.mode = 1)
    (env : Nat → BitVec p.width) (hhyps : HypsZero env p.hyps) :
    False := by
  obtain ⟨ps, p', hps, hp', hv⟩ :=
    bvPoly_fastinterp_rc_valid hc pp probBA certBA workLen hPre hFit h1
  have hpsEq : ps = ws := bytesOf64_inj (hps.trans hbytes.symm)
  rw [hpsEq, hparse, Option.some.injEq] at hp'
  subst hp'
  exact bvPoly_unsat_sound hv hmode env hhyps

/-! ## 6. `#assert_std3` Kernel Axiom Audits -/

#assert_std3 bvPoly_eq_sound
#assert_std3 bvPoly_unsat_sound
#assert_std3 bvPolyModule_ok
#assert_std3 bvPolyInterpReal
#assert_std3 bvPoly_callSpec
#assert_std3 bvPolyProc_consistent
#assert_std3 bvPolyProc_exists_returns
#assert_std3 bvPoly_spec6At
#assert_std3 bvPoly_post_eq_sound
#assert_std3 bvPoly_post_unsat_sound
#assert_std3 bvPoly_returns_eq_sound
#assert_std3 bvPoly_returns_unsat_sound

run_meta do
  for thm in [``bvPolyVerified6, ``bvPoly_fastinterp_rc_valid,
      ``bvPoly_fastinterp_eq_sound, ``bvPoly_fastinterp_unsat_sound] do
    for ax in ← Lean.collectAxioms thm do
      unless LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom outside std3: {ax}"

end LeanQbe.T.Examples.GrindCheckers.BvPoly
