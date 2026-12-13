/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Proofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Cec.NativeWpProofKit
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
open LeanQbe.T.Examples.Cec.NativeWpProofKit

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
    verilogSpanDom #[nlBs, elagBs, witBs] = true :=
  nativeArenaDom_ro3 nlBs elagBs witBs hlen

/-- Arch-free `QbeCallSpec` proof for `verilog_span_check` (`<= std3`). -/
public theorem verilogSpan_callSpec :
    QbeCallSpec verilogSpanUnit "verilog_span_check" verilogSpanAbi
      verilogSpanDom verilogSpanPost :=
  qbeCallSpec_ro3 (body := verilogSpanCheckFn.body)
    (by simp [verilogSpanUnit, verilogSpanMod, verilogSpanCheckFn])
    fun ins p0 p1 p2 b0 b1 b2 inRest m Q _ hb0 hb1 hb2 hb0Le hnw0 hnw1 hnw2 hLen0 hLen1 hLen2 hm'
        hQ => by
      dsimp only [verilogSpanUnit]; rw [verilogSpanEnv_check]
      have hb0Len2 : b0.length + 2 < 2 ^ 64 := by
        have hMax : maxNativeArenaBytes + 2 < 2 ^ 64 := by decide
        omega
      exact ⟨b0, b1, b2, arenaMem inRest, hLen0, hLen1, hLen2, hnw0, hb0Len2, hnw1, hnw2, hm',
        fun rc hrc => hQ rc m fun h1 _ => by rw [← hb0, ← hb1, ← hb2]; exact hrc h1⟩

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
