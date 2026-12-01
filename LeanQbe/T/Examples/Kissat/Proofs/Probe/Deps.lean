/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Probe.Base
public import LeanQbe.T.Examples.Kissat.Spec.Probe.kissat_probe_delta_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Probe.kissat_probe
public import LeanQbe.T.Examples.Kissat.Proofs.Probe.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode_extended
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_resume_sparse_nosort
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_nlogpown
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_to_u64
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_dense_roundtrip
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_scale_delta_probe
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_bump_delay
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_delaying
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_watermark
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_reduce_delay
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_set_watermark
public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_reduction
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# Framed Callee Interfaces & `ProbeFramedDeps` Bundle (`Proofs.Probe.Deps`)

Provides:
1. `ProbeExtraFrame` / `ProbeExtraFrameOk` / `probeEmpFrame`, plus `probeSpecWith F`.
2. Shared framed contracts (`classifySpecWith`, `probeSparseM6CallSpec`,
   `probeDenseCallSpec`, `hasFactorCandidatesSpecWith`) covering all `8` upstream callees whose
   canonical `Spec/*` modules have not yet landed, plus `_emp` specializations.
3. `ProbeFramedDeps Γ F` bundling all `23` `Γ.Has` capabilities used across `kissat_probe`.

`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Probe

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Transitive
open LeanQbe.T.Examples.Kissat.Spec.Probe

/-! ## 1. `ProbeExtraFrame` & Framed `probeSpecWith` -/

/-- Caller-owned extra spatial frame carried outside `ProbeMem` (`min_stk`, `walk_vals`, `pad`).
-/
public abbrev ProbeExtraFrame : Type := BitVec 64 → FullHdr → Mem 64 → Prop

/-- Framing invariance condition: `F hp h` depends only on `DenseHdrFrame`-preserved fields. -/
@[expose] public def ProbeExtraFrameOk (F : ProbeExtraFrame) : Prop :=
  ∀ hp h h', DenseHdrFrame h h' → F hp h = F hp h'

/-- Empty frame predicate (`fun _ _ => emp`) for canonical unframed `Proofs.Probe.cert`. -/
@[expose] public def probeEmpFrame : ProbeExtraFrame := fun _ _ => emp

public theorem probeEmpFrame_ok : ProbeExtraFrameOk probeEmpFrame := fun _ _ _ _ => rfl

/-- Frame-parameterized version of `probeSpec`. -/
@[expose] public def probeSpecWith (F : ProbeExtraFrame) : Spec [i64, .bool] [i64] :=
  fun (hp, _initial, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ ProbeHdrBounds h ∧ ArrLensOk h probeArrs vs ∧
      ProbeSparseInv F0 h vs ∧ (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → ProbeHdrBounds h' → ArrLensOk h' probeArrs vs' →
        h'.fuel.toNat ≤ h.fuel.toNat → (r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → ProbeSparseInv F0 h' vs') →
        (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

public theorem probeSpecWith_xfree (F : ProbeExtraFrame) : Spec.XFree (probeSpecWith F) := by
  xfree

public theorem probeSpec_to_emp : Spec.Le (probeSpecWith probeEmpFrame) probeSpec := by
  rintro ⟨hp, init, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  refine ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, ?_, fun r h' ext' vs' m' hm6' hcfg' hb' hl'
      hfu' hr h20 h1 hm' =>
    hQ r h' ext' vs' m' hm6' hcfg' hb' hl' hfu' hr h20 h1 (by
      unfold probeEmpFrame; framecalc using hm')⟩
  unfold probeEmpFrame at hm
  framecalc using hm

/-! ## 2. Framed Contracts for Unported Upstream Callees -/

/-- Framed small-footprint contract for `kissat_classify(h)` preserving `ProbeSparseInv` and
core/frame fields across `M6HdrExt` classification updates. -/
@[expose] public def classifySpecWith (F : ProbeExtraFrame) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ ProbeHdrBounds h ∧ ArrLensOk h probeArrs vs ∧
      ProbeSparseInv F0 h vs ∧ (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → ProbeHdrBounds h' → ArrLensOk h' probeArrs vs' →
        h'.fuel = h.fuel → ProbeSparseInv F0 h' vs' →
        (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- Shared framed contract for M6 sparse-mode callees (`kissat_substitute`,
`kissat_binary_clauses_backbone`, `kissat_vivify`). -/
@[expose] public def probeSparseM6CallSpec (args : List Ty) (F : ProbeExtraFrame)
    (r20Inv : Bool := true) : Spec (i64 :: args) [i64] :=
  fun (hp, _) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ ProbeHdrBounds h ∧ ArrLensOk h probeArrs vs ∧
      ProbeSparseInv F0 h vs ∧ (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → ProbeHdrBounds h' → ArrLensOk h' probeArrs vs' →
        h'.fuel.toNat ≤ h.fuel.toNat → (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        (if r20Inv then ProbeSparseInv F0 h' vs' else r = 1#64 → ProbeSparseInv F0 h' vs') →
        (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Shared framed contract for dense-mode callees (`kissat_congruence`, `kissat_sweep`,
`kissat_factor`). -/
@[expose] public def probeDenseCallSpec (args : List Ty) (r20Ok : Bool) (F : ProbeExtraFrame) :
    Spec (i64 :: args) [i64] :=
  fun (hp, _) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ ProbeHdrBounds h ∧ ArrLensOk h probeArrs vs ∧
      ProbeDenseInv F0 h vs ∧ (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → ProbeHdrBounds h' → ArrLensOk h' probeArrs vs' →
        ProbeDenseInv F0 h' vs' → h.cur_vars.toNat ≤ h'.cur_vars.toNat →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (if r20Ok then r = 1#64 ∨ r = 20#64 else r = 1#64) →
        (r = 20#64 → F0.Unsat) →
        (ProbeMem hp h' ext vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed read-only contract for `kissat_has_factor_candidates(h)`. -/
@[expose] public def hasFactorCandidatesSpecWith (F : ProbeExtraFrame) : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ ProbeHdrBounds h ∧ ArrLensOk h probeArrs vs ∧
      (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ r : Bool, Q (r, ()) m

public abbrev classifySpec : Spec [i64] [] := classifySpecWith probeEmpFrame
public abbrev congruenceSpec : Spec [i64, i64] [i64] :=
  probeDenseCallSpec [i64] true probeEmpFrame
public abbrev substituteSpec : Spec [i64] [i64] := probeSparseM6CallSpec [] probeEmpFrame false
public abbrev backboneSpec : Spec [i64, i64] [i64] :=
  probeSparseM6CallSpec [i64] probeEmpFrame
public abbrev vivifySpec : Spec [i64] [i64] := probeSparseM6CallSpec [] probeEmpFrame
public abbrev sweepSpec : Spec [i64, i64, i64] [i64] :=
  probeDenseCallSpec [i64, i64] true probeEmpFrame
public abbrev hasFactorCandidatesSpec : Spec [i64] [.bool] :=
  hasFactorCandidatesSpecWith probeEmpFrame
public abbrev factorSpec : Spec [i64, i64] [i64] :=
  probeDenseCallSpec [i64] false probeEmpFrame

public theorem classifySpecWith_xfree (F : ProbeExtraFrame) :
    Spec.XFree (classifySpecWith F) := by xfree

public theorem probeSparseM6CallSpec_xfree (args : List Ty) (F : ProbeExtraFrame)
    (r20Inv : Bool := true) : Spec.XFree (probeSparseM6CallSpec args F r20Inv) := by
  intro xs m Q X X' h
  rcases xs with ⟨hp, rest⟩
  rcases h with ⟨F0, h0, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  exact ⟨F0, h0, ext, vs, R, hm6, hb, hl, hsp, hm,
    fun r h' ext' vs' m' hm6' hc' hb' hl' hfl' hr h20 hsp' hm' =>
      hQ r h' ext' vs' m' hm6' hc' hb' hl' hfl' hr h20 hsp' hm'⟩

public theorem probeDenseCallSpec_xfree (args : List Ty) (r20Ok : Bool) (F : ProbeExtraFrame) :
    Spec.XFree (probeDenseCallSpec args r20Ok F) := by
  intro xs m Q X X' h
  rcases xs with ⟨hp, rest⟩
  rcases h with ⟨F0, h0, ext, vs, R, hm6, hb, hl, hdn, hm, hQ⟩
  exact ⟨F0, h0, ext, vs, R, hm6, hb, hl, hdn, hm,
    fun r h' vs' m' hc' hb' hl' hdn' hcv' hfl' hr h20 hm' =>
      hQ r h' vs' m' hc' hb' hl' hdn' hcv' hfl' hr h20 hm'⟩

public theorem hasFactorCandidatesSpecWith_xfree (F : ProbeExtraFrame) :
    Spec.XFree (hasFactorCandidatesSpecWith F) := by xfree

/-- Core + `last_learned`/`delayed` array-equality relation preserved by header/tier helpers. -/
@[expose] public def ProbeCoreArrsEq (vs vs' : ArrVals) : Prop :=
  vs'.values = vs.values ∧ vs'.lit_mark = vs.lit_mark ∧ vs'.mark = vs.mark ∧
    vs'.flags = vs.flags ∧ vs'.level = vs.level ∧ vs'.reason = vs.reason ∧
    vs'.trail = vs.trail ∧ vs'.trail_pos = vs.trail_pos ∧ vs'.tmp_lits = vs.tmp_lits ∧
    vs'.min_clr = vs.min_clr ∧ vs'.frame_trail = vs.frame_trail ∧
    vs'.frame_dec = vs.frame_dec ∧ vs'.watch_vec = vs.watch_vec ∧ vs'.repr = vs.repr ∧
    vs'.arena = vs.arena ∧ vs'.watch_stk = vs.watch_stk ∧
    vs'.last_learned = vs.last_learned ∧ vs'.delayed = vs.delayed

public theorem ProbeCoreArrsEq.refl (vs : ArrVals) : ProbeCoreArrsEq vs vs := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Framed `get_watermark` spec for `kissat_probe_delta_ticks` (header + `ext` + `F` +
`HRel`/`Rel`). -/
@[expose] public def dtGetWmSpec (F : ProbeExtraFrame) (HRel : FullHdr → FullHdr → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop) : Spec [i64, i64] [i64] :=
  fun (hp, kind, _) m Q _ =>
    ∃ h ext R,
      kind.toNat < 8 ∧ M6Geom hp ext ∧
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ F hp h ⋆ R) m ∧
        ∀ r h' ext' m',
          M6Geom hp ext' → HRel h h' → Rel ext ext' →
            (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

/-- Framed spec for `kissat_probe_delta_ticks` with extra frame `F` and header/ext relations. -/
@[expose] public def probeDeltaTicksSpecWith (F : ProbeExtraFrame) (HRel : FullHdr → FullHdr → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop) : Spec [i64, Ty.bool] [i64] :=
  fun (hp, _, _) m Q _ =>
    ∃ h ext R,
      M6Geom hp ext ∧ (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ F hp h ⋆ R) m ∧
        ∀ r h' ext' m',
          M6Geom hp ext' → HRel h h' → Rel ext ext' →
            (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

/-- Framed contract for header/ext W2a helpers inside `kissat_probe`. -/
@[expose] public def probeHPresSpec (args rs : List Ty) (F : ProbeExtraFrame) :
    Spec (i64 :: args) rs :=
  fun (hp, _) m Q _ =>
    ∃ h ext vs R,
      M6Geom hp ext ∧ ProbeHdrBounds h ∧ ArrLensOk h probeArrs vs ∧
        (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
        ∀ (r : Tup Val rs) h' ext' vs' m',
          M6Geom hp ext' → probeView h' = probeView h → h.CfgEq h' → ProbeHdrBounds h' →
            ArrLensOk h' probeArrs vs' → h'.fuel = h.fuel → h'.probing = h.probing →
            ProbeCoreArrsEq vs vs' → (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q r m'

/-- Framed contract for `get_watermark` / `set_watermark` (`kind < 8`) inside `kissat_probe`. -/
@[expose] public def probeWmCallSpec (extraArgs rs : List Ty) (F : ProbeExtraFrame) :
    Spec (i64 :: i64 :: extraArgs) rs :=
  fun (hp, kind, _) m Q _ =>
    ∃ h ext vs R,
      kind.toNat < 8 ∧ M6Geom hp ext ∧ ProbeHdrBounds h ∧ ArrLensOk h probeArrs vs ∧
        (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
        ∀ (r : Tup Val rs) h' ext' vs' m',
          M6Geom hp ext' → probeView h' = probeView h → h.CfgEq h' → ProbeHdrBounds h' →
            ArrLensOk h' probeArrs vs' → h'.fuel = h.fuel → h'.probing = h.probing →
            ProbeCoreArrsEq vs vs' → (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q r m'

/-- Framed contract for `kissat_scale_delta_probe` inside `kissat_probe`. -/
@[expose] public def scaleDeltaProbeSpecWith (F : ProbeExtraFrame) : Spec [i64, i64] [i64] :=
  fun (hp, _, _) m Q _ =>
    ∃ h ext vs R,
      M6Geom hp ext ∧ ProbeHdrBounds h ∧ ArrLensOk h probeArrs vs ∧
        (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧ ∀ r : BitVec 64, Q (r, ()) m

/-- Framed contract for `kissat_enter_dense_mode{,_extended}` inside `kissat_probe`. -/
@[expose] public def probeEnterDenseCallSpec (args : List Ty) (F : ProbeExtraFrame) :
    Spec (i64 :: args) [Ty.bool] :=
  fun (hp, _) m Q _ =>
    ∃ F0 h ext vs R,
      M6Geom hp ext ∧ ProbeHdrBounds h ∧ ArrLensOk h probeArrs vs ∧ ProbeSparseInv F0 h vs ∧
        (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
        ∀ ok h' ext' vs' m',
          M6Geom hp ext' → h.CfgEq h' → ProbeHdrBounds h' → ArrLensOk h' probeArrs vs' →
            h'.cur_vars = h.cur_vars → h'.fuel.toNat ≤ h.fuel.toNat →
            (ok = true → ProbeDenseInv F0 h' vs') →
            (ok = false → ProbeSparseInv F0 h' vs') →
            (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m'

/-- Framed contract for `kissat_forward_dense_roundtrip` inside `kissat_probe`. -/
@[expose] public def probeFwdRoundtripSpecWith (F : ProbeExtraFrame) : Spec [i64] [] :=
  fun (hp, _) m Q _ =>
    ∃ F0 h ext vs R,
      M6Geom hp ext ∧ ProbeHdrBounds h ∧ ArrLensOk h probeArrs vs ∧ ProbeDenseInv F0 h vs ∧
        (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
        ∀ h' vs' m',
          h.CfgEq h' → ProbeHdrBounds h' → ArrLensOk h' probeArrs vs' →
            ProbeDenseInv F0 h' vs' → h'.cur_vars = h.cur_vars →
            h'.fuel = h.fuel → h'.probing = h.probing →
            (ProbeMem hp h' ext vs' ⋆ F hp h' ⋆ R) m' → Q () m'

/-- Framed contract for `kissat_resume_sparse_nosort` inside `kissat_probe`. -/
@[expose] public def probeResumeSparseSpecWith (F : ProbeExtraFrame) : Spec [i64] [i64] :=
  fun (hp, _) m Q _ =>
    ∃ F0 h ext vs R,
      M6Geom hp ext ∧ ProbeHdrBounds h ∧ ArrLensOk h probeArrs vs ∧ ProbeDenseInv F0 h vs ∧
        (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
        ∀ r h' ext' vs' m',
          M6Geom hp ext' → h.CfgEq h' → ProbeHdrBounds h' → ArrLensOk h' probeArrs vs' →
            ProbeSparseInv F0 h' vs' → h'.fuel.toNat ≤ h.fuel.toNat →
            (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
            (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

/-- Framed contract for `kissat_transitive_reduction` inside `kissat_probe`. -/
@[expose] public def probeTransRedSpecWith (F : ProbeExtraFrame) : Spec [i64, i64] [i64] :=
  fun (hp, _, _) m Q _ =>
    ∃ F0 h ext vs R,
      M6Geom hp ext ∧ ProbeHdrBounds h ∧ ArrLensOk h probeArrs vs ∧ ProbeSparseInv F0 h vs ∧
        (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
        ∀ r h' ext' vs' m',
          M6Geom hp ext' → h.CfgEq h' → ProbeHdrBounds h' → ArrLensOk h' probeArrs vs' →
            ProbeSparseInv F0 h' vs' → h'.fuel.toNat ≤ h.fuel.toNat → h'.probing = h.probing →
            (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
            (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

public theorem dtGetWmSpec_xfree (F : ProbeExtraFrame) (HRel : FullHdr → FullHdr → Prop)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec.XFree (dtGetWmSpec F HRel Rel) := by xfree

public theorem probeDeltaTicksSpecWith_xfree (F : ProbeExtraFrame)
    (HRel : FullHdr → FullHdr → Prop) (Rel : List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec.XFree (probeDeltaTicksSpecWith F HRel Rel) := by xfree

public theorem probeHPresSpec_xfree (args rs : List Ty) (F : ProbeExtraFrame) :
    Spec.XFree (probeHPresSpec args rs F) := by xfree

public theorem probeWmCallSpec_xfree (extraArgs rs : List Ty) (F : ProbeExtraFrame) :
    Spec.XFree (probeWmCallSpec extraArgs rs F) := by xfree

public theorem scaleDeltaProbeSpecWith_xfree (F : ProbeExtraFrame) :
    Spec.XFree (scaleDeltaProbeSpecWith F) := by xfree

public theorem probeEnterDenseCallSpec_xfree (args : List Ty) (F : ProbeExtraFrame) :
    Spec.XFree (probeEnterDenseCallSpec args F) := by xfree

public theorem probeFwdRoundtripSpecWith_xfree (F : ProbeExtraFrame) :
    Spec.XFree (probeFwdRoundtripSpecWith F) := by xfree

public theorem probeResumeSparseSpecWith_xfree (F : ProbeExtraFrame) :
    Spec.XFree (probeResumeSparseSpecWith F) := by xfree

public theorem probeTransRedSpecWith_xfree (F : ProbeExtraFrame) :
    Spec.XFree (probeTransRedSpecWith F) := by xfree

/-! ## 3. Framed Capability Bundle (`ProbeFramedDeps`) -/

/-- All `23` external/callee capabilities required by `kissat_probe`. -/
public structure ProbeFramedDeps (Γ : Env) (F : ProbeExtraFrame) : Prop where
  probeDt : Γ.Has "kissat_probe_delta_ticks" (probeHPresSpec [.bool] [i64] F)
  delaying : Γ.Has "kissat_delaying" (probeHPresSpec [i64] [.bool] F)
  reduceDelay : Γ.Has "kissat_reduce_delay" (probeHPresSpec [i64] [] F)
  bumpDelay : Γ.Has "kissat_bump_delay" (probeHPresSpec [i64] [] F)
  getWm : Γ.Has "kissat_get_watermark" (probeWmCallSpec [] [i64] F)
  setWm : Γ.Has "kissat_set_watermark" (probeWmCallSpec [i64] [] F)
  enterDense : Γ.Has "kissat_enter_dense_mode" (probeEnterDenseCallSpec [] F)
  enterDenseEx : Γ.Has "kissat_enter_dense_mode_extended" (probeEnterDenseCallSpec [.bool] F)
  fwdRoundtrip : Γ.Has "kissat_forward_dense_roundtrip" (probeFwdRoundtripSpecWith F)
  resumeSparse : Γ.Has "kissat_resume_sparse_nosort" (probeResumeSparseSpecWith F)
  transRed : Γ.Has "kissat_transitive_reduction" (probeTransRedSpecWith F)
  nlogpown : Γ.Has "kissat_nlogpown" kissatNlogpownSpec
  f64Mul : Γ.Has "f64u_mul" f64uMulSpec
  f64ToU64 : Γ.Has "f64u_to_u64" f64uToU64Spec
  scaleDeltaProbe : Γ.Has "kissat_scale_delta_probe" (scaleDeltaProbeSpecWith F)
  classify : Γ.Has "kissat_classify" (classifySpecWith F)
  congruence : Γ.Has "kissat_congruence" (probeDenseCallSpec [i64] true F)
  substitute : Γ.Has "kissat_substitute" (probeSparseM6CallSpec [] F false)
  backbone : Γ.Has "kissat_binary_clauses_backbone" (probeSparseM6CallSpec [i64] F)
  vivify : Γ.Has "kissat_vivify" (probeSparseM6CallSpec [] F)
  sweep : Γ.Has "kissat_sweep" (probeDenseCallSpec [i64, i64] true F)
  hasFactorCands : Γ.Has "kissat_has_factor_candidates" (hasFactorCandidatesSpecWith F)
  factor : Γ.Has "kissat_factor" (probeDenseCallSpec [i64] false F)

end LeanQbe.T.Examples.Kissat.Proofs.Probe
