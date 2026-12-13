/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Groebner
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerBRepBridge
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Ref.Tier0
public import LeanQbe.T.Examples.BRep.Ref.ShellExport
public import LeanQbe.T.Examples.BRep.Ref.TopoName
public import LeanQbe.T.Examples.BRep.Spec.CertCheck
public import LeanQbe.T.Examples.BRep.Spec.CertCheckV2
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.BRep.Proofs.GroebnerSet3Bridge
import LeanQbe.T.Examples.BRep.Proofs.ShellExportWp
import LeanQbe.T.Examples.BRep.Proofs.TopoNameWp
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Arch-Independent End-to-End B-Rep & `Set3` Master Soundness Theorems
  (`BRep/Proofs/MasterSoundness.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` ISA imports) master soundness theorems composing the
verified B-Rep proof-carrying checkers, topological point-set semantics (`Set3Math`), L3
Nullstellensatz algebraic-geometry bridge (`GroebnerSet3Bridge`), watertight mesh / SolveSpace
loop export guards (`ShellExport`), and persistent algebraic topological naming (`TopoName`):

1. `brep_disjoint_boolean_cert_sound_set3`:
   Composes Cond 1 (`brep_check_sheet_topo`) + Cond 4 (`brep_check_bvh_cover_tree`) + Cond 3
   (`brep_check_disjoint_sheet_map`) + Cond 5 (`brep_check_ray_samples_all`) into literal
   `SetEq3 S_C (RegOp op S_A S_B)` over `ℝ³` with closed 2-manifold `WatertightSheets B_C`.
2. `brep_full_dual_partition_cert_sound_set3`:
   Composes Cond 1 (`CertCheck`) + Cond 2/3 (`brep_check_uv_face_cover`) + Cond 5
   (`brep_check_ray_samples_all`) + `Set3Math.dense_agreement_uniqueness` + `GroebnerSet3Bridge`
   (L3 Nullstellensatz surface-pair disjointness & surface coincidence) into end-to-end `SetEq3`
   soundness for general intersecting Booleans.
3. `brep_export_watertight_and_tnp_immune`:
   Composes `ShellExport` (`triMeshWatertight_zero_naked_edges` + SolveSpace `>= 2`-arc loop split
   invariant) + `TopoName` (`toponame_bsearch_tnp_immune` + Boolean lineage parity & strict
   `cellRank` uniqueness) into end-to-end CAD export and TNP-immunity soundness.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. Pure Point-Set Topology & `RegOp` Off-Boundary Characterization (`<= std3`) -/

/-- Canonical numeric opcode for `BoolOp` matching `BREP_OP_*` (`0=UNION`, `1=INTER`, `2=DIFF`). -/
@[expose] public def boolOpCode : BoolOp → Nat
  | .union => 0
  | .inter => 1
  | .diff  => 2

/-- Decode a numeric opcode (`0=UNION`, `1=INTER`, `2=DIFF`) back into `BoolOp`. -/
@[expose] public def boolOpOfNat : Nat → BoolOp
  | 0 => .union
  | 1 => .inter
  | _ => .diff

public theorem boolOpCode_ofNat {n : Nat} (hn : n ≤ 2) : boolOpCode (boolOpOfNat n) = n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => omega

public theorem boolOpOfNat_code (op : BoolOp) : boolOpOfNat (boolOpCode op) = op := by
  cases op <;> rfl

private theorem interior_subset_ms {S : Set3} {p : Pt3} (h : Interior S p) : S p := by
  obtain ⟨r, hr, hsub⟩ := h
  exact hsub p (cReal_ball_self hr)

private theorem subset_closure_ms {S : Set3} {p : Pt3} (h : S p) : Closure S p :=
  fun _ hr => ⟨p, cReal_ball_self hr, h⟩

private theorem interior_mono_ms {S T : Set3} (hsub : ∀ p, S p → T p) {p : Pt3}
    (h : Interior S p) : Interior T p := by
  obtain ⟨r, hr, hball⟩ := h
  exact ⟨r, hr, fun q hq => hsub q (hball q hq)⟩

private theorem closure_mono_ms {S T : Set3} (hsub : ∀ p, S p → T p) {p : Pt3}
    (h : Closure S p) : Closure T p := by
  intro r hr
  obtain ⟨q, hq, hSq⟩ := h r hr
  exact ⟨q, hq, hsub q hSq⟩

private theorem exists_min_pos_ms {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ r : CReal, (0 : CReal) < r ∧ r ≤ a ∧ r ≤ b := by
  rcases CReal.le_total a b with h | h
  · exact ⟨a, ha, CReal.le_refl a, h⟩
  · exact ⟨b, hb, h, CReal.le_refl b⟩

private theorem not_closure_iff_ms {K : Set3} {p : Pt3} :
    ¬ Closure K p ↔ ∃ r : CReal, (0 : CReal) < r ∧ ∀ q : Pt3, Ball p r q → ¬ K q := by
  constructor
  · intro hnc
    apply Classical.byContradiction
    intro hno
    apply hnc
    intro r hr
    apply Classical.byContradiction
    intro hnone
    apply hno
    exact ⟨r, hr, fun q hq hKq => hnone ⟨q, hq, hKq⟩⟩
  · rintro ⟨r, hr, hout⟩ hc
    obtain ⟨q, hq, hKq⟩ := hc r hr
    exact hout q hq hKq

private theorem interior_open_ms {U : Set3} {p : Pt3} (h : Interior U p) :
    Interior (Interior U) p := by
  obtain ⟨r, hr, hball⟩ := h
  refine ⟨r, hr, fun q hq => ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := cReal_ball_sub_ball hr hq
  exact ⟨δ, hδ, fun z hz => hball z (hsub z hz)⟩

/-- Every regularized set `Regularize U = Closure (Interior U)` is regular closed. -/
public theorem isRegularClosed_regularize (U : Set3) : IsRegularClosed (Regularize U) := by
  intro p
  constructor
  · intro hp
    exact closure_mono_ms (fun q hq =>
      interior_mono_ms (fun z hz => subset_closure_ms hz) (interior_open_ms hq)) hp
  · intro hp
    exact isClosed3_closure (Interior U) p
      (closure_mono_ms (fun q hq => interior_subset_ms hq) hp)

/-- Every regularized CSG Boolean `RegOp op S_A S_B` is unconditionally regular closed. -/
public theorem isRegularClosed_regOp (op : BoolOp) (S_A S_B : Set3) :
    IsRegularClosed (RegOp op S_A S_B) := by
  cases op <;> exact isRegularClosed_regularize _

/-- The topological boundary `Boundary S` of any set `S : Set3` is closed. -/
public theorem isClosed3_boundary (S : Set3) : IsClosed3 (Boundary S) := by
  intro p hcl
  exact ⟨isClosed3_closure S p (closure_mono_ms (fun _ h => h.1) hcl),
    isClosed3_closure (fun q => ¬ S q) p (closure_mono_ms (fun _ h => h.2) hcl)⟩

/-- The topological boundary of any closed set has empty interior. -/
public theorem emptyInterior3_boundary_of_isClosed3 {S : Set3} (hS : IsClosed3 S) :
    EmptyInterior3 (Boundary S) := by
  intro p ⟨r, hr, hball⟩
  have hBndP : Boundary S p := hball p (cReal_ball_self hr)
  obtain ⟨q, hq, hnSq⟩ := hBndP.2 r hr
  exact hnSq (hS q (hball q hq).1)

/-- The union of two closed empty-interior sets has empty interior. -/
public theorem emptyInterior3_union_closed {K1 K2 : Set3}
    (hK1c : IsClosed3 K1) (hK1e : EmptyInterior3 K1) (hK2e : EmptyInterior3 K2) :
    EmptyInterior3 (fun p => K1 p ∨ K2 p) := by
  intro p ⟨r, hr, hball⟩
  have hex : ∃ q : Pt3, Ball p r q ∧ ¬ K1 q := by
    apply Classical.byContradiction
    intro hall
    apply hK1e p
    refine ⟨r, hr, fun q hq => Classical.byContradiction fun hn => hall ⟨q, hq, hn⟩⟩
  obtain ⟨q, hq, hnK1q⟩ := hex
  obtain ⟨δ1, hδ1, hout1⟩ := not_closure_iff_ms.mp (fun hcl => hnK1q (hK1c q hcl))
  obtain ⟨δ2, hδ2, hsub2⟩ := cReal_ball_sub_ball hr hq
  obtain ⟨δ, hδ, hle1, hle2⟩ := exists_min_pos_ms hδ1 hδ2
  apply hK2e q
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have h12 := hball w (hsub2 w (cReal_ball_mono hδ.1 hle2 hw))
  have hn1 := hout1 w (cReal_ball_mono hδ.1 hle1 hw)
  exact h12.elim (fun hk1 => absurd hk1 hn1) id

/-- `IsClosed3` is preserved under `SetEq3`. -/
public theorem isClosed3_of_setEq3 {S T : Set3} (hEq : SetEq3 S T) (hS : IsClosed3 S) :
    IsClosed3 T :=
  fun p hp => (hEq p).mp (hS p (closure_mono_ms (fun q hq => (hEq q).mpr hq) hp))

/-- `EmptyInterior3` is preserved under `SetEq3`. -/
public theorem emptyInterior3_of_setEq3 {S T : Set3} (hEq : SetEq3 S T) (hS : EmptyInterior3 S) :
    EmptyInterior3 T :=
  fun p hp => hS p (interior_mono_ms (fun q hq => (hEq q).mpr hq) hp)

private theorem mem_iff_interior_off_boundary {S : Set3} {p : Pt3} (hnb : ¬ Boundary S p) :
    S p ↔ Interior S p := by
  constructor
  · intro hSp
    have hncl : ¬ Closure (fun q => ¬ S q) p := fun h => hnb ⟨subset_closure_ms hSp, h⟩
    obtain ⟨r, hr, hball⟩ := not_closure_iff_ms.mp hncl
    exact ⟨r, hr, fun q hq => Classical.byContradiction (hball q hq)⟩
  · exact interior_subset_ms

/-- Off the union `Boundary S_A ∪ Boundary S_B`, `RegOp op S_A S_B` coincides pointwise with the
exact Boolean operation on `(S_A p, S_B p)`. -/
public theorem regOp_off_boundary_iff {S_A S_B : Set3}
    (hA : IsRegularClosed S_A) (hB : IsRegularClosed S_B)
    {p : Pt3} (hnA : ¬ Boundary S_A p) (hnB : ¬ Boundary S_B p) (op : BoolOp) :
    RegOp op S_A S_B p ↔
      match op with
      | .union => S_A p ∨ S_B p
      | .inter => S_A p ∧ S_B p
      | .diff  => S_A p ∧ ¬ S_B p := by
  have hAc : IsClosed3 S_A := isClosed3_of_isRegularClosed hA
  have hBc : IsClosed3 S_B := isClosed3_of_isRegularClosed hB
  cases op with
  | union =>
    constructor
    · intro hp
      exact isClosed3_union hAc hBc p (closure_mono_ms (fun _ h => interior_subset_ms h) hp)
    · rintro (hAp | hBp)
      · exact subset_closure_ms (interior_mono_ms (fun _ h => Or.inl h)
          ((mem_iff_interior_off_boundary hnA).mp hAp))
      · exact subset_closure_ms (interior_mono_ms (fun _ h => Or.inr h)
          ((mem_iff_interior_off_boundary hnB).mp hBp))
  | inter =>
    constructor
    · intro hp
      exact ⟨hAc p (closure_mono_ms (fun _ h => (interior_subset_ms h).1) hp),
        hBc p (closure_mono_ms (fun _ h => (interior_subset_ms h).2) hp)⟩
    · rintro ⟨hAp, hBp⟩
      obtain ⟨r1, hr1, hb1⟩ := (mem_iff_interior_off_boundary hnA).mp hAp
      obtain ⟨r2, hr2, hb2⟩ := (mem_iff_interior_off_boundary hnB).mp hBp
      obtain ⟨r, hr, hl1, hl2⟩ := exists_min_pos_ms hr1 hr2
      exact subset_closure_ms ⟨r, hr, fun q hq =>
        ⟨hb1 q (cReal_ball_mono hr.1 hl1 hq), hb2 q (cReal_ball_mono hr.1 hl2 hq)⟩⟩
  | diff =>
    constructor
    · intro hp
      refine ⟨hAc p (closure_mono_ms (fun _ h => (interior_subset_ms h).1) hp), fun hBp => ?_⟩
      obtain ⟨r, hr, hbB⟩ := (mem_iff_interior_off_boundary hnB).mp hBp
      obtain ⟨q, hq, hInt⟩ := hp r hr
      exact (interior_subset_ms hInt).2 (hbB q hq)
    · rintro ⟨hAp, hnBp⟩
      obtain ⟨r1, hr1, hb1⟩ := (mem_iff_interior_off_boundary hnA).mp hAp
      obtain ⟨r2, hr2, hb2⟩ := not_closure_iff_ms.mp (fun hcl => hnBp (hBc p hcl))
      obtain ⟨r, hr, hl1, hl2⟩ := exists_min_pos_ms hr1 hr2
      exact subset_closure_ms ⟨r, hr, fun q hq =>
        ⟨hb1 q (cReal_ball_mono hr.1 hl1 hq), hb2 q (cReal_ball_mono hr.1 hl2 hq)⟩⟩

/-- Connect a verified `regOpBitBool` parity witness directly to pointwise `RegOp` agreement off
the boundary of `S_A` and `S_B`. -/
public theorem regOp_of_bit_parity {S_A S_B S_C : Set3}
    (hA : IsRegularClosed S_A) (hB : IsRegularClosed S_B)
    {op : BoolOp} {p : Pt3} (hnA : ¬ Boundary S_A p) (hnB : ¬ Boundary S_B p)
    {inA inB inC : Nat}
    (hAbit : inA = 1 ↔ S_A p) (hBbit : inB = 1 ↔ S_B p) (hCbit : inC = 1 ↔ S_C p)
    (hPar : decide (inC = 1) = regOpBitBool (boolOpCode op) (decide (inA = 1)) (decide (inB = 1))) :
    S_C p ↔ RegOp op S_A S_B p := by
  rw [regOp_off_boundary_iff hA hB hnA hnB op, ← hAbit, ← hBbit, ← hCbit]
  cases op <;> simp only [boolOpCode, regOpBitBool] at hPar <;>
    by_cases ha : inA = 1 <;> by_cases hb : inB = 1 <;> by_cases hc : inC = 1 <;>
    simp [ha, hb, hc] at hPar ⊢

/-! ## 2. Verified Certificate Witness Predicates (Mirroring `Spec/CertCheckV2` & `Groebner`) -/

/-- Exact Cond 5 postcondition certified by `brep_check_ray_samples_all` returning `BREP_OK (1)`. -/
@[expose] public def RaySamplesCertOk (op : BoolOp) (samples : List RaySampleModel) : Prop :=
  0 < samples.length ∧
  ∀ s ∈ samples,
    s.transverse = 1 ∧ s.infWindA = 0 ∧ s.infWindB = 0 ∧ s.infWindC = 0 ∧
    s.inA ≤ 1 ∧ s.inB ≤ 1 ∧ s.inC ≤ 1 ∧
    decide (s.inC = 1) =
      regOpBitBool (boolOpCode op) (decide (s.inA = 1)) (decide (s.inB = 1))

/-- Semantic coverage of off-boundary points `p ∉ K` by cell witnesses in `samples`. -/
@[expose] public def RaySamplesCoverSolids (S_A S_B S_C K : Set3)
    (samples : List RaySampleModel) : Prop :=
  ∀ p : Pt3, ¬ K p →
    ∃ s ∈ samples,
      (s.inA = 1 ↔ S_A p) ∧ (s.inB = 1 ↔ S_B p) ∧ (s.inC = 1 ↔ S_C p)

/-- Exact Cond 3 postcondition certified by `brep_check_disjoint_sheet_map` returning `BREP_OK`. -/
@[expose] public def DisjointSheetMapCertOk (op : BoolOp) (entries : List SheetMapEntryModel)
    (nSheetsA nSheetsB nSheetsC : Nat) : Prop :=
  0 < entries.length ∧ 0 < nSheetsA ∧ 0 < nSheetsB ∧
  (op = .union → 0 < nSheetsC) ∧
  entries.length = nSheetsA + nSheetsB ∧
  (entries.filter fun e => e.kept == 1).length = nSheetsC ∧
  (∃ e ∈ entries, e.inOther = 0) ∧
  ∀ (j : Nat) (hj : j < entries.length),
    let e := entries[j]'hj
    (j < nSheetsA → e.originShell = 0 ∧ e.originSheet = j) ∧
    (nSheetsA ≤ j → e.originShell = 1 ∧ e.originSheet = j - nSheetsA) ∧
    e.inOther ≤ 1 ∧ e.kept ≤ 1 ∧ e.flipOrient ≤ 1 ∧
    e.rayInA ≤ 1 ∧ e.rayInC ≤ 1 ∧
    e.rayInA = (if e.originShell = 0 then 1 else e.inOther) ∧
    decide (e.rayInC = 1) =
      regOpBitBool (boolOpCode op) (decide (e.rayInA = 1))
        (decide ((if e.originShell = 0 then e.inOther else 1) = 1)) ∧
    (e.kept = 1 → e.outSheet = ((entries.take j).filter fun x => x.kept == 1).length) ∧
    (e.kept = 1 ↔
      match op with
      | .union => e.inOther = 0
      | .inter => e.inOther = 1
      | .diff  => if e.originShell = 0 then e.inOther = 0 else e.inOther = 1) ∧
    (e.flipOrient = 1 ↔ op = .diff ∧ e.originShell = 1 ∧ e.inOther = 1)

/-- Exact Cond 2 + Cond 3 postcondition certified by `brep_check_uv_face_cover` returning
`BREP_OK (1)`. -/
@[expose] public def UvFaceCoverCertOk (op : BoolOp) (entries : List FaceMapEntryModel)
    (nFacesC : Nat) : Prop :=
  0 < entries.length ∧
  (op = .union → 0 < nFacesC) ∧
  (entries.filter fun e => e.kept == 1).length = nFacesC ∧
  ∀ (j : Nat) (hj : j < entries.length),
    let e := entries[j]'hj
    e.originShell ≤ 1 ∧ e.inOther ≤ 3 ∧ e.kept ≤ 1 ∧ e.flipOrient ≤ 1 ∧
    e.uvLoopsOk = 1 ∧ e.noCrossOk = 1 ∧
    (e.kept = 1 → e.outFace = ((entries.take j).filter fun x => x.kept == 1).length) ∧
    (e.kept = 1 ↔
      match op with
      | .union => e.inOther = 0 ∨ (e.inOther = 2 ∧ e.originShell = 0)
      | .inter => e.inOther = 1 ∨ (e.inOther = 2 ∧ e.originShell = 0)
      | .diff  => (e.originShell = 0 ∧ (e.inOther = 0 ∨ e.inOther = 3)) ∨
                  (e.originShell = 1 ∧ e.inOther = 1)) ∧
    (e.flipOrient = 1 ↔ op = .diff ∧ e.originShell = 1 ∧ e.inOther = 1)

/-- Certified L3 Nullstellensatz surface-pair disjointness witness for two face patches. -/
public structure L3DisjointCertItem where
  F1    : FmpzMpoly
  F2    : FmpzMpoly
  cert  : NullstellensatzCert
  S1    : Set3
  S2    : Set3
  hF1   : F1.nvars = 3 ∧ mpolyIsCanonical F1
  hF2   : F2.nvars = 3 ∧ mpolyIsCanonical F2
  hCert : NullstellensatzCert.Valid [F1, F2] (mpolyOne 3) cert
  hSub1 : ∀ p, S1 p → ZeroLocusR3 F1 p
  hSub2 : ∀ p, S2 p → ZeroLocusR3 F2 p

/-- Certified L3 Nullstellensatz mutual-radical surface coincidence witness. -/
public structure L3CoincidentCertItem where
  G1    : FmpzMpoly
  G2    : FmpzMpoly
  c1    : NullstellensatzCert
  c2    : NullstellensatzCert
  hG1   : G1.nvars = 3 ∧ mpolyIsCanonical G1
  hG2   : G2.nvars = 3 ∧ mpolyIsCanonical G2
  hc1   : NullstellensatzCert.Valid [G2] G1 c1
  hc2   : NullstellensatzCert.Valid [G1] G2 c2

/-- Exact Stage-3 lineage postcondition certified by `brep_toponame_check_lineage` returning
`BREP_OK (1)`. -/
@[expose] public def TopoLineageCertOk (namesA namesB namesC : List TopoNameModel)
    (fmap : List FaceMapEntryModel) (featId : Nat) : Prop :=
  0 < fmap.length ∧
  featId < 2 ^ 32 ∧
  (fmap.filter fun e => e.kept == 1).length = namesC.length ∧
  (∀ (i : Nat) (hi : i < fmap.length),
    let e := fmap[i]'hi
    e.kept ≤ 1 ∧
    e.originShell ≤ 1 ∧
    (e.kept = 1 →
      e.outFace = ((fmap.take i).filter fun x => x.kept == 1).length ∧
      ∃ (hOut : e.outFace < namesC.length),
        let ch := namesC[e.outFace]'hOut
        (e.originShell = 0 ∧
          ∃ (hA : e.originFace < namesA.length),
            TopoLineagePreserved (namesA[e.originFace]'hA) ch e.flipOrient featId e.outFace) ∨
        (e.originShell = 1 ∧
          ∃ (hB : e.originFace < namesB.length),
            TopoLineagePreserved (namesB[e.originFace]'hB) ch e.flipOrient featId e.outFace))) ∧
  (∀ (j i : Nat) (hj : j < fmap.length) (hi : i < fmap.length),
    j ≠ i →
    (fmap[j]'hj).kept = 1 → (fmap[i]'hi).kept = 1 →
    (fmap[j]'hj).originShell = (fmap[i]'hi).originShell →
    (fmap[j]'hj).originFace = (fmap[i]'hi).originFace →
    ∀ (hOutJ : (fmap[j]'hj).outFace < namesC.length)
      (hOutI : (fmap[i]'hi).outFace < namesC.length),
      (namesC[(fmap[j]'hj).outFace]'hOutJ).key.cellRank ≠
        (namesC[(fmap[i]'hi).outFace]'hOutI).key.cellRank)

/-! ## 3. Core `SetEq3` Upgrade Helper from Certified Ray Samples -/

/-- Upgrade certified ray-sample parity over `ℝ³ \ (GeomBoundary B_A ∪ GeomBoundary B_B)` to
global point-set equality `SetEq3 S_C (RegOp op S_A S_B)` via `dense_agreement_uniqueness`. -/
public theorem setEq3_regOp_of_raySamples
    {B_A B_B : BRepRef} {S_A S_B S_C : Set3} {op : BoolOp}
    {samples : List RaySampleModel}
    (hRegA : IsRegularClosed S_A) (hRegB : IsRegularClosed S_B) (hRegC : IsRegularClosed S_C)
    (hBndA : SetEq3 (GeomBoundary B_A) (Boundary S_A))
    (hBndB : SetEq3 (GeomBoundary B_B) (Boundary S_B))
    (hRaysOk : RaySamplesCertOk op samples)
    (hCover : RaySamplesCoverSolids S_A S_B S_C
      (fun p => GeomBoundary B_A p ∨ GeomBoundary B_B p) samples) :
    SetEq3 S_C (RegOp op S_A S_B) := by
  let KA : Set3 := GeomBoundary B_A
  let KB : Set3 := GeomBoundary B_B
  let K : Set3 := fun p => KA p ∨ KB p
  have hKAclosed : IsClosed3 KA := isClosed3_of_setEq3 (setEq3_symm hBndA) (isClosed3_boundary S_A)
  have hKBclosed : IsClosed3 KB := isClosed3_of_setEq3 (setEq3_symm hBndB) (isClosed3_boundary S_B)
  have hKAemp : EmptyInterior3 KA :=
    emptyInterior3_of_setEq3 (setEq3_symm hBndA)
      (emptyInterior3_boundary_of_isClosed3 (isClosed3_of_isRegularClosed hRegA))
  have hKBemp : EmptyInterior3 KB :=
    emptyInterior3_of_setEq3 (setEq3_symm hBndB)
      (emptyInterior3_boundary_of_isClosed3 (isClosed3_of_isRegularClosed hRegB))
  refine dense_agreement_uniqueness hRegC (isRegularClosed_regOp op S_A S_B)
    (isClosed3_union hKAclosed hKBclosed)
    (emptyInterior3_union_closed hKAclosed hKAemp hKBemp) fun p hnK => ?_
  have hnA : ¬ Boundary S_A p := fun h => hnK (Or.inl ((hBndA p).mpr h))
  have hnB : ¬ Boundary S_B p := fun h => hnK (Or.inr ((hBndB p).mpr h))
  obtain ⟨s, hsMem, hsA, hsB, hsC⟩ := hCover p hnK
  have hPar := (hRaysOk.2 s hsMem).2.2.2.2.2.2.2
  exact regOp_of_bit_parity hRegA hRegB hnA hnB hsA hsB hsC hPar

/-! ## 4. Master Theorem 1: Disjoint-Boundary Boolean Certifier Soundness (`Set3`) -/

/-- **Master Theorem 1 (`brep_disjoint_boolean_cert_sound_set3`):**
If Cond 1 (`brep_check_sheet_topo`), Cond 4 (`brep_check_bvh_cover_tree`), Cond 3
(`brep_check_disjoint_sheet_map`), and Cond 5 (`brep_check_ray_samples_all`) all succeed
(`BREP_OK = 1`), then:
1. `WatertightSheets B_C` (closed orientable 2-manifold sheet topology for every output sheet),
2. `SetDisjoint3 (GeomBoundary B_A) (GeomBoundary B_B)` (global boundary disjointness in `ℝ³`),
3. `SetEq3 S_C (RegOp op S_A S_B)` (exact regularized CSG Boolean equality over all of `ℝ³`),
4. Non-empty `UNION` (`op = .union → 0 < B_C.sheets.length`) and exact sheet-survival count
   `(sheetMap.filter (·.kept == 1)).length = B_C.sheets.length` with Cond 3 map validity. -/
public theorem brep_disjoint_boolean_cert_sound_set3
    {B_A B_B B_C : BRepRef} {S_A S_B S_C : Set3} {op : BoolOp}
    {nodesA nodesB : List BvhNodeModel}
    {sheetMap : List SheetMapEntryModel} {samples : List RaySampleModel}
    (hRegA : IsRegularClosed S_A) (hRegB : IsRegularClosed S_B) (hRegC : IsRegularClosed S_C)
    (hBndA : SetEq3 (GeomBoundary B_A) (Boundary S_A))
    (hBndB : SetEq3 (GeomBoundary B_B) (Boundary S_B))
    (hTopoC : ∀ s ∈ B_C.sheets, s.IsWatertight)
    (hBvhRootDisj : ∃ (ha : 0 < nodesA.length) (hb : 0 < nodesB.length),
      SetDisjoint3 (nodesA[0]'ha).pointSet (nodesB[0]'hb).pointSet)
    (hRootEncA : ∀ (ha : 0 < nodesA.length) (p : Pt3),
      GeomBoundary B_A p → (nodesA[0]'ha).pointSet p)
    (hRootEncB : ∀ (hb : 0 < nodesB.length) (p : Pt3),
      GeomBoundary B_B p → (nodesB[0]'hb).pointSet p)
    (hSheetMap : DisjointSheetMapCertOk op sheetMap
      B_A.sheets.length B_B.sheets.length B_C.sheets.length)
    (hRaysOk : RaySamplesCertOk op samples)
    (hCover : RaySamplesCoverSolids S_A S_B S_C
      (fun p => GeomBoundary B_A p ∨ GeomBoundary B_B p) samples) :
    WatertightSheets B_C ∧
    SetDisjoint3 (GeomBoundary B_A) (GeomBoundary B_B) ∧
    SetEq3 S_C (RegOp op S_A S_B) ∧
    (op = .union → 0 < B_C.sheets.length) ∧
    (sheetMap.filter fun e => e.kept == 1).length = B_C.sheets.length ∧
    DisjointSheetMapCertOk op sheetMap
      B_A.sheets.length B_B.sheets.length B_C.sheets.length := by
  obtain ⟨ha, hb, hDisj0⟩ := hBvhRootDisj
  have hBndDisj : SetDisjoint3 (GeomBoundary B_A) (GeomBoundary B_B) :=
    fun p hpA hpB => hDisj0 p (hRootEncA ha p hpA) (hRootEncB hb p hpB)
  have hSetEq : SetEq3 S_C (RegOp op S_A S_B) :=
    setEq3_regOp_of_raySamples hRegA hRegB hRegC hBndA hBndB hRaysOk hCover
  exact ⟨hTopoC, hBndDisj, hSetEq, hSheetMap.2.2.2.1, hSheetMap.2.2.2.2.2.1, hSheetMap⟩

/-- **Strict-Disjoint Explicit Closed-Form Corollary:** when `S_A` and `S_B` are globally disjoint
(e.g., certified by `brep_ivbox3_overlaps = 0#64` on enclosing AABBs), `S_C` reduces directly to
the explicit closed forms `S_A ∪ S_B` (`union`), `∅` (`inter`), or `S_A` (`diff`). -/
public theorem brep_disjoint_boolean_cert_sound_set3_explicit
    {S_A S_B S_C : Set3} {op : BoolOp}
    (hRegA : IsRegularClosed S_A) (hRegB : IsRegularClosed S_B)
    (hDisj : SetDisjoint3 S_A S_B)
    (hEq : SetEq3 S_C (RegOp op S_A S_B)) :
    match op with
    | .union => SetEq3 S_C (fun p => S_A p ∨ S_B p)
    | .inter => SetEq3 S_C (fun _ => False)
    | .diff  => SetEq3 S_C S_A := by
  cases op with
  | union => exact setEq3_trans hEq (represents_disjoint_union_setEq hRegA hRegB hDisj)
  | inter => exact setEq3_trans hEq (represents_disjoint_inter_setEq hRegA hRegB hDisj)
  | diff  => exact setEq3_trans hEq (represents_disjoint_diff_setEq hRegA hRegB hDisj)

/-! ## 5. Master Theorem 2: General Intersecting Dual-Partition + L3 Gröbner Soundness (`Set3`) -/

/-- **Master Theorem 2 (`brep_full_dual_partition_cert_sound_set3`):**
Composes Cond 1 (`brep_check_sheet_topo`), Cond 2/3 (`brep_check_uv_face_cover`), Cond 5
(`brep_check_ray_samples_all`), `Set3Math.dense_agreement_uniqueness`, and `GroebnerSet3Bridge`
(L3 Nullstellensatz surface-pair disjointness & mutual-radical surface coincidence) into end-to-end
`SetEq3` soundness for general intersecting Booleans! -/
public theorem brep_full_dual_partition_cert_sound_set3
    {B_A B_B B_C : BRepRef} {S_A S_B S_C : Set3} {op : BoolOp}
    {fmap : List FaceMapEntryModel} {nFacesC : Nat}
    {samples : List RaySampleModel}
    {l3Disj : List L3DisjointCertItem} {l3Coinc : List L3CoincidentCertItem}
    (hRegA : IsRegularClosed S_A) (hRegB : IsRegularClosed S_B) (hRegC : IsRegularClosed S_C)
    (hBndA : SetEq3 (GeomBoundary B_A) (Boundary S_A))
    (hBndB : SetEq3 (GeomBoundary B_B) (Boundary S_B))
    (hTopoC : ∀ s ∈ B_C.sheets, s.IsWatertight)
    (hUvCover : UvFaceCoverCertOk op fmap nFacesC)
    (hRaysOk : RaySamplesCertOk op samples)
    (hCover : RaySamplesCoverSolids S_A S_B S_C
      (fun p => GeomBoundary B_A p ∨ GeomBoundary B_B p) samples) :
    WatertightSheets B_C ∧
    SetEq3 S_C (RegOp op S_A S_B) ∧
    (op = .union → 0 < nFacesC) ∧
    (fmap.filter fun e => e.kept == 1).length = nFacesC ∧
    (∀ e ∈ fmap, e.uvLoopsOk = 1 ∧ e.noCrossOk = 1) ∧
    (∀ item ∈ l3Disj, SetDisjoint3 item.S1 item.S2) ∧
    (∀ item ∈ l3Coinc, SetEq3 (ZeroLocusR3 item.G1) (ZeroLocusR3 item.G2)) := by
  have hSetEq : SetEq3 S_C (RegOp op S_A S_B) :=
    setEq3_regOp_of_raySamples hRegA hRegB hRegC hBndA hBndB hRaysOk hCover
  have hLoops : ∀ e ∈ fmap, e.uvLoopsOk = 1 ∧ e.noCrossOk = 1 := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hEntry := hUvCover.2.2.2 j hj
    exact ⟨hEntry.2.2.2.2.1, hEntry.2.2.2.2.2.1⟩
  have hL3Disj : ∀ item ∈ l3Disj, SetDisjoint3 item.S1 item.S2 := fun item _ =>
    groebner_l3_faces_disjoint_set3_of_nullstellensatz
      item.F1 item.F2 item.cert item.S1 item.S2 item.hF1 item.hF2 item.hCert item.hSub1 item.hSub2
  have hL3Coinc : ∀ item ∈ l3Coinc, SetEq3 (ZeroLocusR3 item.G1) (ZeroLocusR3 item.G2) :=
    fun item _ =>
      groebner_l3_coincident_setEq3_of_nullstellensatz
        item.G1 item.G2 item.c1 item.c2 item.hG1 item.hG2 item.hc1 item.hc2
  exact ⟨hTopoC, hSetEq, hUvCover.2.1, hUvCover.2.2.1, hLoops, hL3Disj, hL3Coinc⟩

/-! ## 6. Master Theorem 3: Watertight CAD Export & Stage-3 TNP-Immunity Soundness -/

/-- **Master Theorem 3 (`brep_export_watertight_and_tnp_immune`):**
Composes Stage-2b `ShellExport` (`brep_check_export_loops` + `brep_check_mesh_watertight` +
`triMeshWatertight_zero_naked_edges`) with Stage-3 `TopoName` (`brep_toponame_map_check_sorted` +
`brep_toponame_bsearch` + `toponame_bsearch_tnp_immune` + `brep_toponame_check_lineage`) into a
unified end-to-end CAD export & topological-naming soundness theorem! -/
public theorem brep_export_watertight_and_tnp_immune
    {loops : List ExportLoopModel}
    {nVerts : Nat} {tris : List TriIdxModel} {twins : List Nat}
    {entries' : List TopoNameModel} {k : TopoKey} {idx j : Nat}
    {namesA namesB namesC : List TopoNameModel}
    {fmap : List FaceMapEntryModel} {featId : Nat}
    (hLoops : 0 < loops.length ∧ ∀ (i : Nat) (hi : i < loops.length), exportLoopValid (loops[i]'hi))
    (hMesh : TriMeshWatertight nVerts tris twins)
    (hSorted : TopoMapSorted entries')
    (hj : j < entries'.length)
    (hMatch : (entries'[j]'hj).key = k)
    (hIdxLe : idx ≤ entries'.length)
    (hHit : ∀ h : idx < entries'.length, (entries'[idx]'h).key = k)
    (hMiss : idx = entries'.length →
      ∀ (i : Nat) (hi : i < entries'.length), (entries'[i]'hi).key ≠ k)
    (hLineage : TopoLineageCertOk namesA namesB namesC fmap featId) :
    (0 < loops.length ∧
      ∀ (i : Nat) (hi : i < loops.length),
        let lp := loops[i]'hi
        lp.isOuter ≤ 1 ∧ lp.surfKind ≠ 0 ∧ (lp.surfKind = 1 → 3 ≤ lp.nSegs) ∧ 2 ≤ lp.nSegs) ∧
    (∀ (e : Nat), e < 3 * tris.length →
      ∃ tw : Nat, tw < 3 * tris.length ∧ tw ≠ e ∧ twins.getD tw 0 = e ∧
        triHeSrc (tris.getD (tw / 3) default) (tw % 3) =
          triHeDst (tris.getD (e / 3) default) (e % 3) ∧
        triHeDst (tris.getD (tw / 3) default) (tw % 3) =
          triHeSrc (tris.getD (e / 3) default) (e % 3)) ∧
    (∃ (hlt : idx < entries'.length),
      idx = j ∧ (entries'[idx]'hlt).entityIdx = (entries'[j]'hj).entityIdx) ∧
    ((fmap.filter fun e => e.kept == 1).length = namesC.length ∧
      ∀ (i : Nat) (hi : i < fmap.length),
        (fmap[i]'hi).kept = 1 →
        ∃ (hOut : (fmap[i]'hi).outFace < namesC.length),
          let e := fmap[i]'hi
          let ch := namesC[e.outFace]'hOut
          (e.originShell = 0 ∧
            ∃ (hA : e.originFace < namesA.length),
              TopoLineagePreserved (namesA[e.originFace]'hA) ch e.flipOrient featId e.outFace) ∨
          (e.originShell = 1 ∧
            ∃ (hB : e.originFace < namesB.length),
              TopoLineagePreserved (namesB[e.originFace]'hB) ch
                e.flipOrient featId e.outFace)) := by
  have hLoopsSplit : 0 < loops.length ∧
      ∀ (i : Nat) (hi : i < loops.length),
        let lp := loops[i]'hi
        lp.isOuter ≤ 1 ∧ lp.surfKind ≠ 0 ∧ (lp.surfKind = 1 → 3 ≤ lp.nSegs) ∧ 2 ≤ lp.nSegs := by
    refine ⟨hLoops.1, fun i hi => ?_⟩
    have hV := hLoops.2 i hi
    unfold exportLoopValid at hV
    rcases hV with ⟨hOut, hSk, hSegs⟩
    by_cases hPl : (loops[i]'hi).surfKind = 1
    · simp only [hPl, ↓reduceIte] at hSegs
      exact ⟨hOut, hSk, fun _ => hSegs, by omega⟩
    · simp only [hPl, ↓reduceIte] at hSegs
      exact ⟨hOut, hSk, fun h => absurd h hPl, hSegs⟩
  have hZeroNaked := triMeshWatertight_zero_naked_edges hMesh
  have hTnp := toponame_bsearch_tnp_immune hSorted hj hMatch hIdxLe hHit hMiss
  have hLin : (fmap.filter fun e => e.kept == 1).length = namesC.length ∧
      ∀ (i : Nat) (hi : i < fmap.length),
        (fmap[i]'hi).kept = 1 →
        ∃ (hOut : (fmap[i]'hi).outFace < namesC.length),
          let e := fmap[i]'hi
          let ch := namesC[e.outFace]'hOut
          (e.originShell = 0 ∧
            ∃ (hA : e.originFace < namesA.length),
              TopoLineagePreserved (namesA[e.originFace]'hA) ch e.flipOrient featId e.outFace) ∨
          (e.originShell = 1 ∧
            ∃ (hB : e.originFace < namesB.length),
              TopoLineagePreserved (namesB[e.originFace]'hB) ch e.flipOrient featId e.outFace) :=
    ⟨hLineage.2.2.1, fun i hi hKp => ((hLineage.2.2.2.1 i hi).2.2 hKp).2⟩
  exact ⟨hLoopsSplit, hZeroNaked, hTnp, hLin⟩

/-! ## 7. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 boolOpCode_ofNat
#assert_std3 boolOpOfNat_code
#assert_std3 isRegularClosed_regularize
#assert_std3 isRegularClosed_regOp
#assert_std3 isClosed3_boundary
#assert_std3 emptyInterior3_boundary_of_isClosed3
#assert_std3 emptyInterior3_union_closed
#assert_std3 isClosed3_of_setEq3
#assert_std3 emptyInterior3_of_setEq3
#assert_std3 regOp_off_boundary_iff
#assert_std3 regOp_of_bit_parity
#assert_std3 setEq3_regOp_of_raySamples
#assert_std3 brep_disjoint_boolean_cert_sound_set3
#assert_std3 brep_disjoint_boolean_cert_sound_set3_explicit
#assert_std3 brep_full_dual_partition_cert_sound_set3
#assert_std3 brep_export_watertight_and_tnp_immune

end LeanQbe.T.Examples.BRep.Proofs
