/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Proofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.MemLemmas

/-!
# Arch-Free Verified `VSP1` v1 Verilog-Span Witness Checker (`Cert.lean`)

Packages `verilogSpanMod` (`15` functions, zero mutable scratch memory, `0` ISA imports, `<= std3`)
as a portable `QbeUnit` and `NativeProc`:
- `verilogSpanUnit : QbeUnit` (`verilogSpanMod`, `verilogSpanEnv`, `verilogSpanMod_ok`).
- `verilogSpanAbi : NativeAbi := NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]`
  (`3` read-only buffers: raw Verilog `nlBs`, `ELAG` v1 `elagBs`, `VSP1` v1 `witBs`, zero scratch).
- `verilogSpanDom : NativeDom := nativeArenaDom verilogSpanAbi maxNativeArenaBytes`.
- `verilogSpanPost : NativePost`: when `obs.rc = 1#64`, `checkVerilogSpanWire ins[0] ins[1] ins[2]
  = true` holds (which combines with `checkElabAigWire ins[1] = true` via
  `checkVerilogSpanWire_sound` to discharge `ByteSpanNetlistSat`).
- `verilogSpan_callSpec`, `verilogSpanCheckProc`: proved once at QBE-IR level, shared across all
  backends (x86-64, AArch64).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.VerilogSpanNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.Seq

/-- Verified QBE unit for the 4-pass `VSP1` v1 Verilog-span witness checker. -/
@[expose] public def verilogSpanUnit : QbeUnit :=
  ⟨verilogSpanMod, verilogSpanEnv, verilogSpanMod_ok⟩

/-- Read-only 6-register C ABI for
`verilog_span_check(nl_ptr, nl_len, elag_ptr, elag_len, wit_ptr, wit_len)` with zero scratch. -/
@[expose] public def verilogSpanAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]

/-- Decidable input domain for `verilog_span_check` (`≥ 3` input buffers, total arena
`≤ maxNativeArenaBytes`). -/
@[expose] public def verilogSpanDom : NativeDom :=
  nativeArenaDom verilogSpanAbi maxNativeArenaBytes

/-- Soundness postcondition: `rc = 1#64` certifies `checkVerilogSpanWire ins[0] ins[1] ins[2] =
true`. -/
@[expose] public def verilogSpanPost : NativePost := fun ins obs =>
  obs.rc = 1#64 → (h : 2 < ins.size) →
    checkVerilogSpanWire ins[0] ins[1] ins[2] = true

/-- Any triple `(nlBs, elagBs, witBs)` with total length `≤ maxNativeArenaBytes` is admitted by
`verilogSpanDom`. -/
public theorem verilogSpanDom_triple (nlBs elagBs witBs : List UInt8)
    (hlen : nlBs.length + elagBs.length + witBs.length ≤ maxNativeArenaBytes) :
    verilogSpanDom #[nlBs, elagBs, witBs] = true := by
  simp only [verilogSpanDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true,
    decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, verilogSpanAbi,
    NativeAbi.ofArgs], ?_⟩
  simp only [verilogSpanAbi, NativeAbi.ofArgs, List.toList_toArray,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- Arch-free `QbeCallSpec` proof for `verilog_span_check` (`<= std3`). -/
public theorem verilogSpan_callSpec :
    QbeCallSpec verilogSpanUnit "verilog_span_check" verilogSpanAbi
      verilogSpanDom verilogSpanPost := by
  refine ⟨verilogSpanCheckFn.body, ?_, rfl, fun _ h => h, ?_⟩
  · simp [verilogSpanUnit, verilogSpanMod, verilogSpanCheckFn, nativeSig,
      verilogSpanAbi, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs hin hscr hnwi _hnws m hm
  have hdom' : verilogSpanAbi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + verilogSpanAbi.scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi : verilogSpanAbi.wellFormed ins.size = true := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 3 ≤ ins.size := by
    simp [NativeAbi.wellFormed, verilogSpanAbi, NativeAbi.ofArgs] at hwfAbi; omega
  have hSumLe : (ins.toList.map List.length).sum ≤ maxNativeArenaBytes := by
    simp only [NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq] at hdom'
    omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen3 : 3 ≤ inBufs.length := by omega
  have hscrLen0 : scrBufs.length = 0 := by
    simpa [verilogSpanAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, inRest⟩⟩⟩
  · simp at hinLen3
  · simp at hinLen3
  · simp at hinLen3
  · rcases scrBufs with _ | ⟨_, _⟩
    · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
      have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnwi (p1, b1) (by simp)
      have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnwi (p2, b2) (by simp)
      have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
      have hb1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
      have hb2 : b2 = ins[2]'(by omega) := hinEq 2 (by omega)
      have hb0Le : b0.length ≤ maxNativeArenaBytes := by
        have hMem : b0.length ∈ ins.toList.map List.length := by
          rw [hb0]
          exact List.mem_map.mpr ⟨ins[0]'(by omega), Array.getElem_mem_toList (by omega), rfl⟩
        have hLeSum : ∀ (x : Nat) (l : List Nat), x ∈ l → x ≤ l.sum := by
          intro x l
          induction l with
          | nil => intro h; cases h
          | cons hd tl ih =>
            intro h
            rcases List.mem_cons.mp h with rfl | htl
            · simp
            · have := ih htl; simp; omega
        exact Nat.le_trans (hLeSum _ _ hMem) hSumLe
      have hb0Len2 : b0.length + 2 < 2 ^ 64 := by
        have hMax : maxNativeArenaBytes + 2 < 2 ^ 64 := by decide
        omega
      have hLen0 : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hLen1 : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hLen2 : (BitVec.ofNat 64 b2.length).toNat = b2.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) m := by
        dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
        exact sep_cast hm (by ac_rfl)
      have hspec := (verilogSpanMod_ok.fnsOk
        [vspRd8Fn, vspRd32Fn, vspSkipLineCmtFn, vspSkipBlockCmtFn, vspSkipWsCmtsFn,
         vspPass1Fn, vspPass2InstsFn, vspPass2PortsFn, vspPass3CellsFn, vspPass4ClkFn,
         vspPass4DeadFlagsFn, vspPass4DeadOpsFn, vspPass4DeadFlopsFn, vspPass4DeadPosFn]
        verilogSpanCheckFn [] rfl).2.2
        (nativeArgs ((p0, b0) :: (p1, b1) :: (p2, b2) :: inRest) [] verilogSpanAbi.args.toList)
        m (fun rets m' => ∃ outs : NativeOutputs,
          ArenaReadsOuts m' [] verilogSpanAbi.outs outs ∧ verilogSpanPost ins ⟨rets.1, outs⟩)
        (fun _ _ _ _ => False)
      dsimp only [verilogSpanUnit, verilogSpanAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        verilogSpanCheckFn] at hspec ⊢
      refine hspec ⟨b0, b1, b2, arenaMem inRest, hLen0, hLen1, hLen2, hnw0, hb0Len2, hnw1, hnw2,
        hm', fun rc hrc => ?_⟩
      refine ⟨#[], ArenaReadsOuts.empty, fun h1 _ => ?_⟩
      have hchk : checkVerilogSpanWire b0 b1 b2 = true := hrc h1
      rwa [hb0, hb1, hb2] at hchk
    · simp at hscrLen0

/-- Arch-free `NativeProc` for `verilog_span_check` (`<= std3`). -/
@[expose] public def verilogSpanCheckProc : NativeProc where
  unit := verilogSpanUnit
  fn := "verilog_span_check"
  abi := verilogSpanAbi
  dom := verilogSpanDom
  post := verilogSpanPost
  spec := verilogSpan_callSpec

/-- Corollary: a `NativeProc.Returns` observation with `obs.rc = 1#64` directly certifies
`checkVerilogSpanWire nlBs elagBs witBs = true` (`<= std3`). -/
public theorem verilogSpanCheckProc_returns_check {nlBs elagBs witBs : List UInt8}
    {obs : NativeObs}
    (hret : verilogSpanCheckProc.Returns #[nlBs, elagBs, witBs] obs) (hrc : obs.rc = 1#64) :
    checkVerilogSpanWire nlBs elagBs witBs = true :=
  NativeProc.post_of_returns hret hrc (by simp)

/-- End-to-end corollary combining verified `ELAG` checking with a verified native
`verilogSpanCheckProc` observation (`<= std3`): yields `ByteSpanNetlistSat` for every input/state
assignment. -/
public theorem verilogSpanCheckProc_returns_sound {nlBs elagBs witBs : List UInt8}
    {obs : NativeObs}
    (hElab : checkElabAigWire elagBs = true)
    (hret : verilogSpanCheckProc.Returns #[nlBs, elagBs, witBs] obs) (hrc : obs.rc = 1#64) :
    ∃ (w : ElabAigWire) (v : VerilogSpanWire),
      parseElabAigWire elagBs = some w ∧
      parseVerilogSpanWire witBs = some v ∧
      w.toAig.Wf ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        let ρ := encodeEnvRaw w.nPi w.nFlop inp st
        let env : Nat → Bool := fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)
        ByteSpanNetlistSat nlBs w v env :=
  checkVerilogSpanWire_sound hElab (verilogSpanCheckProc_returns_check hret hrc)

#assert_std3 verilogSpanMod_ok
#assert_std3 verilogSpanUnit
#assert_std3 verilogSpan_callSpec
#assert_std3 verilogSpanCheckProc
#assert_std3 verilogSpanCheckProc_returns_check
#assert_std3 verilogSpanCheckProc_returns_sound

end LeanQbe.T.Examples.Cec.VerilogSpanNative
