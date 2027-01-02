/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.ByteSem
public import LeanQbe.T.Examples.Native.NativeBvSolveProc
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Amd64.Examples.NativeBvSolve.Lit
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
import LeanQbe.T.Amd64.Examples.NativeCec.Check0
import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
import LeanQbe.T.Amd64.Examples.NativeBvSolve.Meta
import LeanQbe.T.Amd64.Examples.NativeBvSolve.Check0
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Meta
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Lit
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Check0
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed x86-64 Realization of `NativeBvSolveProc` (`LeanQbe.T.Amd64.Examples.NativeBvSolve`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, slim public import closure (all `Chunks` /
`Check0` / `Kissat.Build.*` imports are strictly private):
- `bvSolveImg`: kernel-validated `Nat`-literal image of `bvSolveNativeCert.code` (`483` functions,
  reusing `NativeCec.ds0..ds51` verbatim + `ds52..ds53`).
- `bvSolveRealX64 : Realization byteSem bvSolveBufUnit`: closed host-free realization for
  `["bv_solve_bytes_buf"]`, checked for `abiClean` (`DF`/`MXCSR`/raw-data cleanliness) and guarded
  by `#assert_std3`.
- Closed `bvSolveX64_spec`, `bvSolveX64_consistent`, and `bvSolveX64_exists_returns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeBvSolve

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image bvSolveImg := bvSolveNativeCert.code
  from
    [ NativeCec.ds0, NativeCec.ds1, NativeCec.ds2, NativeCec.ds3, NativeCec.ds4, NativeCec.ds5
    , NativeCec.ds6, NativeCec.ds7, NativeCec.ds8, NativeCec.ds9, NativeCec.ds10, NativeCec.ds11
    , NativeCec.ds12, NativeCec.ds13, NativeCec.ds14, NativeCec.ds15, NativeCec.ds16
    , NativeCec.ds17, NativeCec.ds18, NativeCec.ds19, NativeCec.ds20, NativeCec.ds21
    , NativeCec.ds22, NativeCec.ds23, NativeCec.ds24, NativeCec.ds25, NativeCec.ds26
    , NativeCec.ds27, NativeCec.ds28, NativeCec.ds29, NativeCec.ds30, NativeCec.ds31
    , NativeCec.ds32, NativeCec.ds33, NativeCec.ds34, NativeCec.ds35, NativeCec.ds36
    , NativeCec.ds37, NativeCec.ds38, NativeCec.ds39, NativeCec.ds40, NativeCec.ds41
    , NativeCec.ds42, NativeCec.ds43, NativeCec.ds44, NativeCec.ds45, NativeCec.ds46
    , NativeCec.ds47, NativeCec.ds48, NativeCec.ds49, NativeCec.ds50, NativeCec.ds51
    , ds52, ds53 ]
  with
    [ chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, chk9, chk10, chk11, chk12, chk13
    , chk14, chk15, chk16, chk17, chk18, chk19, chk20, chk21, chk22, chk23, chk24, chk25, chk26
    , chk27, chk28, chk29, chk30, chk31, chk32, chk33, chk34, chk35, chk36, chk37, chk38, chk39
    , chk40, chk41, chk42, chk43, chk44, chk45, chk46, chk47, chk48, chk49, chk50, chk51
    , chk52, chk53 ]
  using bvSolveMeta
  (sorted := bvSolveMetaSorted)
  proof bvSolveCode_eq_flatten

private theorem clean4 {p : Kraken.X64.Program → Bool}
    (happ : ∀ a b, p (a ++ b) = (p a && p b)) {d0 d1 d2 d3 : Kraken.X64.Program}
    {rest : List Kraken.X64.Program} (h0 : p d0 = true) (h1 : p d1 = true)
    (h2 : p d2 = true) (h3 : p d3 = true) (hr : p rest.flatten = true) :
    p (d0 :: d1 :: d2 :: d3 :: rest).flatten = true := by
  simp only [List.flatten_cons, happ, h0, h1, h2, h3, hr]; rfl

private theorem clean2 {p : Kraken.X64.Program → Bool}
    (happ : ∀ a b, p (a ++ b) = (p a && p b)) {d0 d1 : Kraken.X64.Program}
    (hnil : p [] = true) (h0 : p d0 = true) (h1 : p d1 = true) :
    p [d0, d1].flatten = true := by
  simp only [List.flatten_cons, List.flatten_nil, happ, h0, h1, hnil]; rfl

private theorem bvSolve_abiClean : abiClean bvSolveNativeCert.code = true := by
  rw [bvSolveCode_eq_flatten]
  open NativeCec in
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
    (clean2 abiClean_append abiClean_nil
      NativeBvSolve.abiClean_ds52 NativeBvSolve.abiClean_ds53)))))))))))))

private theorem bvSolve_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bvSolveImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bvSolveImg.hostOf base).prog = true := fun _ _ => by
  change noBareRelLabelProg bvSolveNativeCert.code = true
  rw [bvSolveCode_eq_flatten]
  open NativeCec in
  exact clean4 noBareRelLabelProg_append
      noBareRel_ds0 noBareRel_ds1 noBareRel_ds2 noBareRel_ds3
    (clean4 noBareRelLabelProg_append
      noBareRel_ds4 noBareRel_ds5 noBareRel_ds6 noBareRel_ds7
    (clean4 noBareRelLabelProg_append
      noBareRel_ds8 noBareRel_ds9 noBareRel_ds10 noBareRel_ds11
    (clean4 noBareRelLabelProg_append
      noBareRel_ds12 noBareRel_ds13 noBareRel_ds14 noBareRel_ds15
    (clean4 noBareRelLabelProg_append
      noBareRel_ds16 noBareRel_ds17 noBareRel_ds18 noBareRel_ds19
    (clean4 noBareRelLabelProg_append
      noBareRel_ds20 noBareRel_ds21 noBareRel_ds22 noBareRel_ds23
    (clean4 noBareRelLabelProg_append
      noBareRel_ds24 noBareRel_ds25 noBareRel_ds26 noBareRel_ds27
    (clean4 noBareRelLabelProg_append
      noBareRel_ds28 noBareRel_ds29 noBareRel_ds30 noBareRel_ds31
    (clean4 noBareRelLabelProg_append
      noBareRel_ds32 noBareRel_ds33 noBareRel_ds34 noBareRel_ds35
    (clean4 noBareRelLabelProg_append
      noBareRel_ds36 noBareRel_ds37 noBareRel_ds38 noBareRel_ds39
    (clean4 noBareRelLabelProg_append
      noBareRel_ds40 noBareRel_ds41 noBareRel_ds42 noBareRel_ds43
    (clean4 noBareRelLabelProg_append
      noBareRel_ds44 noBareRel_ds45 noBareRel_ds46 noBareRel_ds47
    (clean4 noBareRelLabelProg_append
      noBareRel_ds48 noBareRel_ds49 noBareRel_ds50 noBareRel_ds51
    (clean2 noBareRelLabelProg_append rfl
      NativeBvSolve.noBareRel_ds52 NativeBvSolve.noBareRel_ds53)))))))))))))

private theorem bvSolveImg_ok : ImageOk bvSolveImg ["bv_solve_bytes_buf"] :=
  ImageOk.of_checkValidNat bvSolveImg.valid

public theorem bvSolveRealX64_lift :
    ∀ {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost},
      fn ∈ ["bv_solve_bytes_buf"] → QbeCallSpec bvSolveBufUnit fn abi dom post →
      bvSolveImg.Spec byteSem dom fn abi post :=
  (realizeLinked bvSolveBufUnit bvSolveNativeCert (by decide)
    bvSolveImg ["bv_solve_bytes_buf"] bvSolveImg_ok
    bvSolveImg.hostOf bvSolveImg.loaded bvSolve_abiClean bvSolve_noBareRelLabel).lift

/-- Closed host-free x86-64 realization of `bvSolveBufUnit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runExec` discovery, slim public imports). -/
@[expose, native_realization] public noncomputable def bvSolveRealX64 :
    Realization byteSem bvSolveBufUnit :=
  Realization.mk bvSolveImg ["bv_solve_bytes_buf"] bvSolveRealX64_lift

#assert_std3 bvSolveRealX64

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `bv_solve_bytes_buf`. -/
public theorem bvSolveX64_spec (workCap : Nat := 262144) :
    bvSolveImg.Spec byteSem (bvSolveBufDom workCap) "bv_solve_bytes_buf"
      (bvSolveBufAbi workCap) bvSolveBufPost :=
  bvSolveRealX64.lift List.mem_cons_self (bvSolveBuf_callSpec workCap)

/-- Consistency: no contract of `bv_solve_bytes_buf` is vacuous on admitted inputs. -/
public theorem bvSolveX64_consistent (workCap : Nat := 262144)
    {ins : NativeInputs} (hdom : bvSolveBufDom workCap ins = true) :
    ¬ QbeCallSpec bvSolveBufUnit "bv_solve_bytes_buf" (bvSolveBufAbi workCap)
        (bvSolveBufDom workCap) (fun _ _ => False) :=
  bvSolveRealX64.consistent (P := bvSolveBufProc workCap) List.mem_cons_self hdom

/-- Totality: every admitted input has a host-free x86-64 `byteSem` run satisfying
`bvSolveBufPost`. -/
public theorem bvSolveX64_exists_returns (workCap : Nat := 262144)
    {ins : NativeInputs} (hdom : bvSolveBufDom workCap ins = true) :
    ∃ obs, bvSolveImg.Returns byteSem "bv_solve_bytes_buf" (bvSolveBufAbi workCap) ins obs ∧
      (bvSolveBufProc workCap).Returns ins obs ∧ bvSolveBufPost ins obs :=
  bvSolveRealX64.exists_returns (P := bvSolveBufProc workCap) List.mem_cons_self hdom

end LeanQbe.T.Amd64.Examples.NativeBvSolve
