/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.CecCert
public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
public import LeanQbe.T.Amd64.Examples.NativeCec.Meta
public import LeanQbe.T.Amd64.Examples.NativeCec.Lit
import LeanQbe.T.Amd64.Examples.NativeCec.Check0
import LeanQbe.T.Amd64.Examples.NativeCec.Check1
import LeanQbe.T.Amd64.Examples.NativeCec.Check2
import LeanQbe.T.Amd64.Examples.NativeCec.Check3
import LeanQbe.T.Amd64.Examples.NativeCec.Check4
import LeanQbe.T.Amd64.Examples.NativeCec.Check5
import LeanQbe.T.Amd64.Examples.NativeCec.Check6
import LeanQbe.T.Amd64.Examples.NativeCec.Check7
import LeanQbe.T.Amd64.Examples.NativeCec.Check8
import LeanQbe.T.Amd64.Examples.NativeCec.Check9
import LeanQbe.T.Amd64.Examples.NativeCec.Check10
import LeanQbe.T.Amd64.Examples.NativeCec.Check11
import LeanQbe.T.Amd64.Examples.NativeCec.Check12
import LeanQbe.T.Amd64.Examples.NativeCec.Check13
import LeanQbe.T.Amd64.Examples.NativeCec.Check14
import LeanQbe.T.Amd64.Examples.NativeCec.Check15
import LeanQbe.T.Native.ExampleKit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCec.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCec.Lit
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check0
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check1
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check2
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check3
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check4
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check5
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check6
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check7
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check8
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check9
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check10
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check11
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check12
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check13
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check14
meta import LeanQbe.T.Amd64.Examples.NativeCec.Check15

/-!
# Closed x86-64 Realization of Combinational CEC (`LeanQbe.T.Amd64.Examples.NativeCec`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `cecImg`: kernel-validated `Nat`-literal image of `Cec.Build.Amd64.Linked.cecCert.code`
  (`556` functions, assembled from `16` sharded `ImageCheck` slices).
- `cecRealX64 : Realization byteSem cecUnit`: closed host-free realization for
  `["cec_check_bytes"]`, checked for `abiClean` (`DF`/`MXCSR`/raw-data cleanliness).
- Closed operational `ByteSteps` (`byteSem`) `Returns` and `NativeProc.Returns` witnesses for
  accept (`20#64` on `nvProbBs`) and counterexample (`10#64` on `nvBadProbBs` + `nvCexHintsBs`),
  plus `consistent` and `exists_returns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Native.ExampleKit
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Cec.LinkedPlanBridge
open LeanQbe.T.Examples.Cec.Build.Amd64
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.CecCert

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image cecImg := Linked.cecCert.code
  from
       [ ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, ds13, ds14, ds15
       , ds16, ds17, ds18, ds19, ds20, ds21, ds22, ds23, ds24, ds25, ds26, ds27, ds28, ds29
       , ds30, ds31, ds32, ds33, ds34, ds35, ds36, ds37, ds38, ds39, ds40, ds41, ds42, ds43
       , ds44, ds45, ds46, ds47, ds48, ds49, ds50, ds51, ds52, ds53 ]
  with
       [ chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, chk9, chk10, chk11, chk12, chk13
       , chk14, chk15, chk16, chk17, chk18, chk19, chk20, chk21, chk22, chk23, chk24, chk25
       , chk26, chk27, chk28, chk29, chk30, chk31, chk32, chk33, chk34, chk35, chk36, chk37
       , chk38, chk39, chk40, chk41, chk42, chk43, chk44, chk45, chk46, chk47, chk48, chk49
       , chk50, chk51, chk52, chk53 ]
  using cecMeta
  (sorted := cecMetaSorted)
  proof cecCode_eq_flatten

private theorem clean4 {p : _root_.Program → Bool}
    (happ : ∀ a b, p (a ++ b) = (p a && p b)) {d0 d1 d2 d3 : _root_.Program}
    {rest : List _root_.Program} (h0 : p d0 = true) (h1 : p d1 = true)
    (h2 : p d2 = true) (h3 : p d3 = true) (hr : p rest.flatten = true) :
    p (d0 :: d1 :: d2 :: d3 :: rest).flatten = true := by
  simp only [List.flatten_cons, happ, h0, h1, h2, h3, hr]; rfl

private theorem clean2 {p : _root_.Program → Bool}
    (happ : ∀ a b, p (a ++ b) = (p a && p b)) {d0 d1 : _root_.Program}
    (hnil : p [] = true) (h0 : p d0 = true) (h1 : p d1 = true) :
    p [d0, d1].flatten = true := by
  simp only [List.flatten_cons, List.flatten_nil, happ, h0, h1, hnil]; rfl

public theorem cec_abiClean : abiClean Linked.cecCert.code = true := by
  rw [cecCode_eq_flatten]
  exact clean4 abiClean_append abiClean_ds0 abiClean_ds1 abiClean_ds2 abiClean_ds3
    (clean4 abiClean_append abiClean_ds4 abiClean_ds5 abiClean_ds6 abiClean_ds7
    (clean4 abiClean_append abiClean_ds8 abiClean_ds9 abiClean_ds10 abiClean_ds11
    (clean4 abiClean_append abiClean_ds12 abiClean_ds13 abiClean_ds14 abiClean_ds15
    (clean4 abiClean_append abiClean_ds16 abiClean_ds17 abiClean_ds18 abiClean_ds19
    (clean4 abiClean_append abiClean_ds20 abiClean_ds21 abiClean_ds22 abiClean_ds23
    (clean4 abiClean_append abiClean_ds24 abiClean_ds25 abiClean_ds26 abiClean_ds27
    (clean4 abiClean_append abiClean_ds28 abiClean_ds29 abiClean_ds30 abiClean_ds31
    (clean4 abiClean_append abiClean_ds32 abiClean_ds33 abiClean_ds34 abiClean_ds35
    (clean4 abiClean_append abiClean_ds36 abiClean_ds37 abiClean_ds38 abiClean_ds39
    (clean4 abiClean_append abiClean_ds40 abiClean_ds41 abiClean_ds42 abiClean_ds43
    (clean4 abiClean_append abiClean_ds44 abiClean_ds45 abiClean_ds46 abiClean_ds47
    (clean4 abiClean_append abiClean_ds48 abiClean_ds49 abiClean_ds50 abiClean_ds51
    (clean2 abiClean_append abiClean_nil abiClean_ds52 abiClean_ds53)))))))))))))

public theorem cec_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + cecImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (cecImg.hostOf base).prog = true := fun _ _ => by
  change noBareRelLabelProg Linked.cecCert.code = true
  rw [cecCode_eq_flatten]
  exact clean4 noBareRelLabelProg_append noBareRel_ds0 noBareRel_ds1 noBareRel_ds2 noBareRel_ds3
    (clean4 noBareRelLabelProg_append noBareRel_ds4 noBareRel_ds5 noBareRel_ds6 noBareRel_ds7
    (clean4 noBareRelLabelProg_append noBareRel_ds8 noBareRel_ds9 noBareRel_ds10 noBareRel_ds11
    (clean4 noBareRelLabelProg_append noBareRel_ds12 noBareRel_ds13 noBareRel_ds14 noBareRel_ds15
    (clean4 noBareRelLabelProg_append noBareRel_ds16 noBareRel_ds17 noBareRel_ds18 noBareRel_ds19
    (clean4 noBareRelLabelProg_append noBareRel_ds20 noBareRel_ds21 noBareRel_ds22 noBareRel_ds23
    (clean4 noBareRelLabelProg_append noBareRel_ds24 noBareRel_ds25 noBareRel_ds26 noBareRel_ds27
    (clean4 noBareRelLabelProg_append noBareRel_ds28 noBareRel_ds29 noBareRel_ds30 noBareRel_ds31
    (clean4 noBareRelLabelProg_append noBareRel_ds32 noBareRel_ds33 noBareRel_ds34 noBareRel_ds35
    (clean4 noBareRelLabelProg_append noBareRel_ds36 noBareRel_ds37 noBareRel_ds38 noBareRel_ds39
    (clean4 noBareRelLabelProg_append noBareRel_ds40 noBareRel_ds41 noBareRel_ds42 noBareRel_ds43
    (clean4 noBareRelLabelProg_append noBareRel_ds44 noBareRel_ds45 noBareRel_ds46 noBareRel_ds47
    (clean4 noBareRelLabelProg_append noBareRel_ds48 noBareRel_ds49 noBareRel_ds50 noBareRel_ds51
    (clean2 noBareRelLabelProg_append rfl noBareRel_ds52 noBareRel_ds53)))))))))))))

public theorem cecImg_ok : ImageOk cecImg ["cec_check_bytes"] :=
  ImageOk.of_checkValidNat cecImg.valid

/-- Closed host-free x86-64 realization of `cecUnit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def cecRealX64 :
    Realization byteSem cecUnit :=
  realizeLinked cecUnit Linked.cecCert (by decide)
    cecImg ["cec_check_bytes"] cecImg_ok
    cecImg.hostOf cecImg.loaded cec_abiClean cec_noBareRelLabel

/-- Host-pinned x86-64 `CodeImage.Spec` for `cec_check_bytes`. -/
public theorem cecX64_pinned_spec (workCap : Nat := cecWorkCapDefault) :
    cecImg.Spec (pinnedSem cecImg.hostOf) (cecDom workCap) "cec_check_bytes"
      (cecAbi workCap) cecPost :=
  spec_of_linkedCert cecUnit Linked.cecCert (by decide)
    cecImg_ok cecImg.loaded List.mem_cons_self (cec_callSpec workCap)

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `cec_check_bytes`. -/
public theorem cecX64_spec (workCap : Nat := cecWorkCapDefault) :
    cecImg.Spec byteSem (cecDom workCap) "cec_check_bytes"
      (cecAbi workCap) cecPost :=
  cecRealX64.lift List.mem_cons_self (cec_callSpec workCap)

/-- Consistency: no contract of `cec_check_bytes` is vacuous on admitted inputs. -/
public theorem cecX64_consistent (workCap : Nat := cecWorkCapDefault) {ins : NativeInputs}
    (hdom : cecDom workCap ins = true) :
    ¬ QbeCallSpec cecUnit "cec_check_bytes" (cecAbi workCap) (cecDom workCap)
        (fun _ _ => False) :=
  cecRealX64.consistent (P := cecProc workCap) List.mem_cons_self hdom

/-- Totality: every admitted input has a host-free x86-64 `byteSem` run satisfying `cecPost`. -/
public theorem cecX64_exists_returns (workCap : Nat := cecWorkCapDefault) {ins : NativeInputs}
    (hdom : cecDom workCap ins = true) :
    ∃ obs, cecImg.Returns byteSem "cec_check_bytes" (cecAbi workCap) ins obs ∧
      (cecProc workCap).Returns ins obs ∧ cecPost ins obs :=
  cecRealX64.exists_returns (P := cecProc workCap) List.mem_cons_self hdom

private noncomputable abbrev x64BenchOps : ArchBenchOps where
  mach := x64Machine
  initOps := x64LowInitOps
  CodeLoaded := X64V2CodeLoaded XedKrakenDecodeRel
  byteSem := byteSem
  ProgClean h := noBareRelLabelProg h.prog = true

private theorem x64BenchOk : ArchBenchOk x64BenchOps where
  hLoaded := x64LoadedOk XedKrakenDecodeRel
  hInit := x64LowInitOk
  loAddr_ge := by unfold x64BenchOps x64LowInitOps maxNativeStack; decide
  returns_byteSem hspec hsz hdom hclean hfit0 hload off hent hoff inBufs scrBufs s R hconf hev :=
    returns_byteSem_of_pinned hspec hsz hdom hclean
      (x64V2_returns_of_eventually 0x400000 hfit0 hload off hent hoff inBufs scrBufs s 0x1234 R
        hconf hev)

/-- Closed host-free x86-64 operational `ByteSteps` `Returns` witness for accepting `CEC2` miter
(`nvProbBs`, `rax = 20#64`). -/
public theorem cecX64_returns_accept :
    cecImg.Returns byteSem "cec_check_bytes" (cecAbi cecWorkCapSmoke)
      #[nvProbBs, []] { rc := cecAccept64 } :=
  x64BenchOk.returns_linkedCert_slab2In1Scr (U := cecUnit) Linked.cecCert (by decide)
    cecImg_ok cecImg.loaded cec_noBareRelLabel List.mem_cons_self
    (cec_callSpec cecWorkCapSmoke) rfl cecDom_nvAccept
    nvSlabBytes nvWorkPtr nvProbPtr nvHintsPtr 28#64 0#64 0x280#64 cecAccept64
    (by rw [List.append_nil]; rfl) rfl rfl (by decide) rfl rfl rfl
    fun h hc hu s ra Plo h0 h1 h2 h3 h4 h5 hsp hmem =>
      eventually_weaken _ _ _ _ (fun _ ⟨hpc, _, _, hrax, _⟩ => ⟨hpc, hrax⟩)
        (cec_check_bytes_nv_accept_of_host x64BenchAbi Linked.cecCert cec_x64_legalSigAll
          h 0 hc hu s ra Plo h0 h1 h2 h3 h4 h5 hsp hmem)

/-- Closed host-free x86-64 operational `ByteSteps` `Returns` witness for counterexample `CEC2`
miter (`nvBadProbBs` + `nvCexHintsBs`, `rax = 10#64`). -/
public theorem cecX64_returns_cex :
    cecImg.Returns byteSem "cec_check_bytes" (cecAbi cecWorkCapSmoke)
      #[nvBadProbBs, nvCexHintsBs] { rc := cecSat64 } :=
  x64BenchOk.returns_linkedCert_slab2In1Scr (U := cecUnit) Linked.cecCert (by decide)
    cecImg_ok cecImg.loaded cec_noBareRelLabel List.mem_cons_self
    (cec_callSpec cecWorkCapSmoke) rfl cecDom_nvCex
    nvCexSlabBytes nvWorkPtr nvProbPtr nvHintsPtr 28#64 24#64 0x280#64 cecSat64
    rfl rfl rfl (by decide) rfl rfl rfl
    fun h hc hu s ra Plo h0 h1 h2 h3 h4 h5 hsp hmem =>
      eventually_weaken _ _ _ _ (fun _ ⟨hpc, _, _, hrax, _⟩ => ⟨hpc, hrax⟩)
        (cec_check_bytes_nv_cex_of_host x64BenchAbi Linked.cecCert cec_x64_legalSigAll
          h 0 hc hu s ra Plo h0 h1 h2 h3 h4 h5 hsp hmem)

/-- Closed arch-free `NativeProc.Returns` witness for accept (`20#64`) lifted from x86-64. -/
public theorem cecProc_x64_returns_accept :
    (cecProc cecWorkCapSmoke).Returns #[nvProbBs, []] { rc := cecAccept64 } :=
  cecRealX64.returns (P := cecProc cecWorkCapSmoke) List.mem_cons_self
    cecDom_nvAccept cecX64_returns_accept

/-- Closed arch-free `NativeProc.Returns` witness for CEX (`10#64`) lifted from x86-64. -/
public theorem cecProc_x64_returns_cex :
    (cecProc cecWorkCapSmoke).Returns #[nvBadProbBs, nvCexHintsBs] { rc := cecSat64 } :=
  cecRealX64.returns (P := cecProc cecWorkCapSmoke) List.mem_cons_self
    cecDom_nvCex cecX64_returns_cex

end LeanQbe.T.Amd64.Examples.NativeCec
