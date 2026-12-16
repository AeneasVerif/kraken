/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.StepRelSpec
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Core Soundness Theorems for the Relational STEP AP214/AP242 B-Rep Spec
  (`BRep/Proofs/StepRelSpecMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `100%` `#assert_std3`) core soundness theorems over
`BRep/Ref/StepRelSpec.lean`:
* `step_stores_preserves_watertight`: any STEP file satisfying `StoresBRep bytes B ε` implies
  `WatertightSheets B` (exact 2-manifold sheet watertightness, zero vertex aliasing).
* `step_stores_zero_eps_set3`: for `ε = 0`, `StoresBRepSet3 W bytes B S 0` yields literal
  point-set boundary equality `SetEq3 (StepGeomBoundary F.env roots w.faceDom) (Boundary S)`.
* `step_stores_eps_hausdorff_boundary`: for any `ε ≥ 0`, bidirectional `L_∞` Hausdorff distance
  between `GeomBoundary B` and `StepGeomBoundary F.env roots w.faceDom` is bounded by `ε`.
* `step_wr5_void_orientation_sound`: AIC 514 `WR5` enforces `orient = false` (never `.T.`) on
  every void `ORIENTED_CLOSED_SHELL` in `BREP_WITH_VOIDS`, negating effective cavity face normals.
* `step_aic511_loop_vertex_closure_sound`: AIC 511 `WR1–WR10` + `StepEdgeLoopClosed` yields
  literal `EntityId` head-to-tail `VERTEX_POINT` closure with 3D `CARTESIAN_POINT`s.
* `step_complex_sorted_nodup`: strict ASCII lexicographic ordering on complex entity records
  is irreflexive and transitive, guaranteeing `Nodup` component keywords.
* `step_part21_lex_append` & `step_env_of_mem_nodup`: compositional Part 21 lexing and unique
  `EntityId` lookup helpers for `StepExport` v2 and `StepVerify` soundness bridges.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. `CReal³` Proximity, Normal-Flip & `Set3` Zero-Epsilon Lemmas -/

public theorem step_pt3DistInfLe_zero_iff (p q : Pt3) :
    Pt3DistInfLe p q (0 : CReal) ↔ p = q := by
  constructor
  · intro ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩
    have hx : p.1 = q.1 := by grind
    have hy : p.2.1 = q.2.1 := by grind
    have hz : p.2.2 = q.2.2 := by grind
    rcases p with ⟨px, py, pz⟩
    rcases q with ⟨qx, qy, qz⟩
    simp only at hx hy hz
    rw [hx, hy, hz]
  · intro h
    subst h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

public theorem step_set3EpsClose_zero_iff (A B : Set3) :
    Set3EpsClose A B (0 : CReal) ↔ SetEq3 A B := by
  constructor
  · intro ⟨hAB, hBA⟩ p
    constructor
    · intro hp
      obtain ⟨q, hBq, hdist⟩ := hAB p hp
      have hpq : p = q := (step_pt3DistInfLe_zero_iff p q).mp hdist
      exact hpq ▸ hBq
    · intro hp
      obtain ⟨q, hAq, hdist⟩ := hBA p hp
      have hpq : q = p := (step_pt3DistInfLe_zero_iff q p).mp hdist
      exact hpq ▸ hAq
  · intro heq
    refine ⟨fun p hp => ⟨p, (heq p).mp hp, (step_pt3DistInfLe_zero_iff p p).mpr rfl⟩,
            fun q hq => ⟨q, (heq q).mpr hq, (step_pt3DistInfLe_zero_iff q q).mpr rfl⟩⟩

public theorem step_effectiveNormal_void_neg (sameSense : Bool) (n : Pt3) :
    stepEffectiveNormal sameSense false n = stepPt3Neg (stepEffectiveNormal sameSense true n) := by
  rcases n with ⟨x, y, z⟩
  cases sameSense
  · change (x, y, z) = (- -x, - -y, - -z)
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> grind
  · rfl

/-! ## 2. Strict ASCII Lexicographic Order on Complex Entity Keywords -/

public theorem step_asciiBytesLt_irrefl : ∀ xs : List UInt8, stepAsciiBytesLt xs xs = false
  | [] => rfl
  | a :: as => by
      simp only [stepAsciiBytesLt]
      have hlt : ¬ (a.toNat < a.toNat) := Nat.lt_irrefl _
      simp [hlt, step_asciiBytesLt_irrefl as]

public theorem step_asciiBytesLt_trans :
    ∀ {xs ys zs : List UInt8},
      stepAsciiBytesLt xs ys = true →
      stepAsciiBytesLt ys zs = true →
      stepAsciiBytesLt xs zs = true
  | [], [], _, h1, _ => by simp [stepAsciiBytesLt] at h1
  | [], _ :: _, [], _, h2 => by simp [stepAsciiBytesLt] at h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [stepAsciiBytesLt] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [stepAsciiBytesLt] at h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
      simp only [stepAsciiBytesLt] at h1 h2 ⊢
      by_cases hab : a.toNat < b.toNat
      · by_cases hbc : b.toNat < c.toNat
        · have hac : a.toNat < c.toNat := Nat.lt_trans hab hbc
          simp [hac]
        · by_cases hcb : c.toNat < b.toNat
          · simp [hbc, hcb] at h2
          · have hbe : b.toNat = c.toNat := by omega
            have hac : a.toNat < c.toNat := by omega
            simp [hac]
      · by_cases hba : b.toNat < a.toNat
        · simp [hab, hba] at h1
        · have hae : a.toNat = b.toNat := by omega
          simp [hab, hba] at h1
          by_cases hbc : b.toNat < c.toNat
          · have hac : a.toNat < c.toNat := by omega
            simp [hac]
          · by_cases hcb : c.toNat < b.toNat
            · simp [hbc, hcb] at h2
            · simp [hbc, hcb] at h2
              have hac : ¬ (a.toNat < c.toNat) := by omega
              have hca : ¬ (c.toNat < a.toNat) := by omega
              simp [hac, hca]
              exact step_asciiBytesLt_trans h1 h2

public theorem step_asciiLt_irrefl (s : String) : ¬ stepAsciiLt s s := by
  unfold stepAsciiLt
  rw [step_asciiBytesLt_irrefl]
  decide

public theorem step_asciiLt_trans {a b c : String}
    (h1 : stepAsciiLt a b) (h2 : stepAsciiLt b c) : stepAsciiLt a c :=
  step_asciiBytesLt_trans h1 h2

private theorem step_complex_sorted_lt_tail {a : String} :
    ∀ {xs : List String}, StepComplexSorted (a :: xs) → ∀ x ∈ xs, stepAsciiLt a x
  | [], _, _, hmem => by cases hmem
  | b :: rest, ⟨hab, htail⟩, x, hmem => by
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact hab
      · exact step_asciiLt_trans hab (step_complex_sorted_lt_tail htail x hrest)

/-- Every `StepComplexSorted` complex-entity keyword list is strictly `Nodup`. -/
public theorem step_complex_sorted_nodup :
    ∀ {kws : List String}, StepComplexSorted kws → kws.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | a :: b :: rest, h => by
      have htail : (b :: rest).Nodup := step_complex_sorted_nodup h.2
      refine List.nodup_cons.mpr ⟨?_, htail⟩
      intro hmem
      exact step_asciiLt_irrefl a (step_complex_sorted_lt_tail h a hmem)

/-! ## 3. Layer R1 Compositional Lexing & Unique Entity Lookup -/

public theorem step_trivia_append {a b : List UInt8}
    (ha : StepTrivia a) (hb : StepTrivia b) : StepTrivia (a ++ b) := by
  induction ha with
  | nil => simpa using hb
  | ws ch rest hws _ ih => exact StepTrivia.ws ch (rest ++ b) hws ih
  | comment c rest hc _ ih =>
      rw [List.append_assoc]
      exact StepTrivia.comment c (rest ++ b) hc ih

/-- Concatenation of two lexed ISO 10303-21 token streams is a valid lexing of the
concatenated byte sequences. -/
public theorem step_part21_lex_append {b1 b2 : List UInt8} {t1 t2 : List Part21Tok}
    (h1 : Part21Lex b1 t1) (h2 : Part21Lex b2 t2) :
    Part21Lex (b1 ++ b2) (t1 ++ t2) := by
  induction h1 with
  | nil tr htr =>
      cases h2 with
      | nil _ htr2 => exact Part21Lex.nil (tr ++ b2) (step_trivia_append htr htr2)
      | cons tr2 tb rest2 t ts htr2 htb hrest2 =>
          have heq : tr ++ (tr2 ++ tb ++ rest2) = (tr ++ tr2) ++ tb ++ rest2 := by
            simp [List.append_assoc]
          rw [heq]
          exact Part21Lex.cons (tr ++ tr2) tb rest2 t ts (step_trivia_append htr htr2) htb hrest2
  | cons tr tb rest t ts htr htb _ ih =>
      have heq : (tr ++ tb ++ rest) ++ b2 = tr ++ tb ++ (rest ++ b2) := by
        simp [List.append_assoc]
      rw [heq]
      exact Part21Lex.cons tr tb (rest ++ b2) t (ts ++ t2) htr htb ih

private theorem find_record_of_mem_nodup :
    ∀ {rs : List StepRecord} {r : StepRecord},
      (rs.map StepRecord.id).Nodup → r ∈ rs →
      rs.find? (fun x => x.id == r.id) = some r
  | [], _, _, hmem => by cases hmem
  | hd :: tl, r, hnd, hmem => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htl
      · simp [List.find?]
      · have hne : hd.id ≠ r.id := by
          intro heq
          exact hnd.1 (heq ▸ List.mem_map_of_mem htl)
        have hbeq : (hd.id == r.id) = false := beq_false_of_ne hne
        simp only [List.find?, hbeq]
        exact find_record_of_mem_nodup hnd.2 htl

/-- Under pairwise-distinct entity IDs, `F.env r.id` resolves to `some r.entity`. -/
public theorem step_env_of_mem_nodup {F : StepFile} {r : StepRecord}
    (hnd : (F.records.map StepRecord.id).Nodup) (hmem : r ∈ F.records) :
    F.env r.id = some r.entity := by
  unfold StepFile.env
  rw [find_record_of_mem_nodup hnd hmem]

/-! ## 4. Layer R2 Soundness: AIC 514 `WR5` & AIC 511 Topological Closure -/

/-- **AIC 514 `WR5` Void-Orientation Soundness:** in any schema-valid STEP file, every void
entity referenced by any root `BREP_WITH_VOIDS` MUST be an `ORIENTED_CLOSED_SHELL` with
`orientation = false` (never `.T.`), referencing a closed 2-manifold `CLOSED_SHELL`, and its
effective cavity face normals are strictly negated relative to the underlying shell. -/
public theorem step_wr5_void_orientation_sound {F : StepFile} {roots : List EntityId}
    (hwf : StepSchemaWf F roots) {absrId nm items ctxId bwvId bnm outerId voids vId}
    (hroot : absrId ∈ roots)
    (habsr : F.env absrId = some (.advBrepRep nm items ctxId))
    (hit : bwvId ∈ items)
    (hbwv : F.env bwvId = some (.brepWithVoids bnm outerId voids))
    (hv : vId ∈ voids) :
    ∃ vnm csId,
      F.env vId = some (.orientShell vnm csId false) ∧
      StepShellManifoldClosed F.env csId ∧
      (∀ ss (n : Pt3),
        stepEffectiveNormal ss false n = stepPt3Neg (stepEffectiveNormal ss true n)) := by
  have h514 : StepAic514Wf F.env absrId := (hwf.2.2.2.2 absrId hroot).2.2
  rcases h514 with ⟨nm', items', ctxId', habsr', _, _, hitems⟩
  rw [habsr] at habsr'
  injection habsr' with hEq
  cases hEq
  have hbwvWf := hitems bwvId hit
  rw [hbwv] at hbwvWf
  rcases hbwvWf with ⟨_, _, _, hvoids⟩
  rcases hvoids vId hv with ⟨vnm, csId, hocs, hclosed, _⟩
  exact ⟨vnm, csId, hocs, hclosed, fun ss n => step_effectiveNormal_void_neg ss n⟩

/-- **AIC 511 Topological Loop Closure Soundness:** every `EDGE_LOOP` on a schema-valid
`ADVANCED_FACE` is non-empty, `Nodup`, resolves every edge to a valid `EDGE_CURVE` with 3D
`VERTEX_POINT` endpoints, and closes head-to-tail by literal `VERTEX_POINT` `EntityId` identity. -/
public theorem step_aic511_loop_vertex_closure_sound {env : StepEnv} {afId : EntityId}
    (haf : StepAic511FaceWf env afId)
    {nm bounds surfId ss fbId fnm loopId fbOri isOuter lnm oes}
    (heq : env afId = some (.advancedFace nm bounds surfId ss))
    (hfbMem : fbId ∈ bounds)
    (hfb : env fbId = some (.faceBound fnm loopId fbOri isOuter))
    (hel : env loopId = some (.edgeLoop lnm oes)) :
    StepEdgeLoopClosed env oes ∧
    ∀ i (hi : i < oes.length),
      ∃ onm ecId oeOri enm vs ve crv ess,
        env (oes[i]'hi) = some (.orientedEdge onm ecId oeOri) ∧
        env ecId = some (.edgeCurve enm vs ve crv ess) ∧
        StepVertexPoint3DWf env vs ∧ StepVertexPoint3DWf env ve ∧
        StepCurve3DWf env crv := by
  rcases haf with ⟨nm', bs', sf', ss', heq', _, _, _, hbounds⟩
  rw [heq] at heq'
  injection heq' with hE
  cases hE
  rcases hbounds fbId hfbMem with ⟨fnm', lp', fo', io', hfb', hloop⟩
  rw [hfb] at hfb'
  injection hfb' with hF
  cases hF
  rcases hloop with ⟨lnm', oes', hel', hclosed, hoes⟩ | ⟨_, _, hvl, _⟩
  · rw [hel] at hel'
    injection hel' with hL
    cases hL
    refine ⟨hclosed, fun i hi => ?_⟩
    rcases hoes (oes[i]'hi) (List.getElem_mem hi) with
      ⟨onm, ecId, oeOri, hoe, enm, vs, ve, crv, ess, hec, hvs, hve, hcrv⟩
    exact ⟨onm, ecId, oeOri, enm, vs, ve, crv, ess, hoe, hec, hvs, hve, hcrv⟩
  · rw [hel] at hvl
    cases hvl

/-! ## 5. Layer R5 Crown-Jewel Theorems: Watertightness, Hausdorff & Exact `Set3` Round-Trip -/

/-- Refinement preserves exact `SheetRef.IsWatertight` for every sheet `s` in `B`. -/
public theorem step_sheetRefines_watertight {env : StepEnv} {w : StepStorageWitness}
    {si : Nat} {s : SheetRef} {ε : CReal}
    (hr : StepSheetRefines env w si s ε) : s.IsWatertight := by
  rcases hr with ⟨hn0, hnMax, hnv, hne, hnf, hnp, heu1, heu2, _, hhes⟩
  refine ⟨hn0, hnMax, hnv, hne, hnf, hnp, ?_, heu1, heu2⟩
  intro i hi
  rcases hhes i hi with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hpole, hnonpole⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hpole, ?_⟩
  intro hnpI
  rcases hnonpole hnpI with ⟨_, _, htw1, htw2, htw3, htw4, htw5, htw6, htw7, htw8, htw9, htw10, _,
    hdeg2⟩
  exact ⟨htw1, htw2, htw3, htw4, htw5, htw6, htw7, htw8, htw9, htw10, hdeg2⟩

/-- **Headline Theorem 1 (`step_stores_preserves_watertight`):**
Any STEP file satisfying `StoresBRep bytes B ε` implies strict two-layer 2-manifold
`WatertightSheets B` (zero naked edges, exact twin involution, even Euler characteristic). -/
public theorem step_stores_preserves_watertight {bytes : ByteArray} {B : BRepSpec} {ε : CReal}
    (hs : StoresBRep bytes B ε) : WatertightSheets B := by
  rcases hs with ⟨F, roots, w, _, _, href⟩
  intro s hsMem
  obtain ⟨si, hsi, rfl⟩ := List.getElem_of_mem hsMem
  exact step_sheetRefines_watertight (href.2.2.2.2.2.1 si hsi).2.2

/-- **Zero Vertex Aliasing Theorem:** `StoresBRep` guarantees an injective canonical
`GeomVert ↔ VERTEX_POINT` witness map (`phiVert i = phiVert j → i = j`). -/
public theorem step_stores_zero_vertex_aliasing {bytes : ByteArray} {B : BRepSpec} {ε : CReal}
    (hs : StoresBRep bytes B ε) :
    ∃ (F : StepFile) (w : StepStorageWitness), Part21Parses bytes F ∧
      (∀ i j, i < B.geomVerts.length → j < B.geomVerts.length →
        w.phiVert i = w.phiVert j → i = j) ∧
      (∀ i (hi : i < B.geomVerts.length),
        ∃ pStep, StepDenoteVp F.env w.scaleMm (w.phiVert i) pStep ∧
          Pt3DistInfLe pStep (B.geomVerts[i]'hi) ε) := by
  rcases hs with ⟨F, roots, w, hp21, _, href⟩
  exact ⟨F, w, hp21, href.2.2.2.1, href.2.2.2.2.1⟩

/-- **General `ε`-Hausdorff Boundary Bound:** `StepRefines F roots w B ε` guarantees
bidirectional `L_∞` distance `≤ ε` between `GeomBoundary B` and `StepGeomBoundary`. -/
public theorem step_refines_eps_hausdorff_boundary {F : StepFile} {roots : List EntityId}
    {w : StepStorageWitness} {B : BRepSpec} {ε : CReal}
    (href : StepRefines F roots w B ε) :
    Set3EpsClose (GeomBoundary B) (StepGeomBoundary F.env roots w.faceDom) ε := by
  rcases href with ⟨_, _, _, _, _, hSheets, hRootRev⟩
  constructor
  · intro p ⟨s, hsMem, f, hfMem, hp⟩
    obtain ⟨si, hsi, rfl⟩ := List.getElem_of_mem hsMem
    obtain ⟨fi, hfi, rfl⟩ := List.getElem_of_mem hfMem
    rcases hSheets si hsi with ⟨⟨ori, hrootSh, _⟩, _, hShRef⟩
    rcases hShRef.2.2.2.2.2.2.2.2.1 with ⟨snm, afs, hcs, _, hFMap, _⟩
    rcases hFMap fi hfi with ⟨hafMem, hClose⟩
    obtain ⟨q, hq, hdist⟩ := hClose.1 p hp
    exact ⟨q, ⟨w.phiShell si, ori, snm, afs, w.phiFace si fi, hrootSh, hcs, hafMem, hq⟩, hdist⟩
  · intro q ⟨csId, ori, snm, afs, afId, hrootSh, hcs, hafMem, hq⟩
    obtain ⟨si, hsi, hcsEq⟩ := hRootRev csId ori hrootSh
    subst hcsEq
    rcases hSheets si hsi with ⟨_, _, hShRef⟩
    rcases hShRef.2.2.2.2.2.2.2.2.1 with ⟨snm', afs', hcs', _, hFMap, hFRev⟩
    rw [hcs] at hcs'
    injection hcs' with hCsEq
    cases hCsEq
    obtain ⟨fi, hfi, hAfEq⟩ := hFRev afId hafMem
    subst hAfEq
    rcases hFMap fi hfi with ⟨_, hClose⟩
    obtain ⟨p, hp, hdist⟩ := hClose.2 q hq
    exact ⟨p, ⟨B.sheets[si]'hsi, List.getElem_mem hsi, (B.sheets[si]'hsi).faces[fi]'hfi,
      List.getElem_mem hfi, hp⟩, hdist⟩

/-- **General `ε`-Hausdorff Storage Theorem (`step_stores_eps_hausdorff_boundary`):** -/
public theorem step_stores_eps_hausdorff_boundary {bytes : ByteArray} {B : BRepSpec} {ε : CReal}
    (hs : StoresBRep bytes B ε) :
    ∃ (F : StepFile) (roots : List EntityId) (w : StepStorageWitness),
      Part21Parses bytes F ∧ StepSchemaWf F roots ∧
      Set3EpsClose (GeomBoundary B) (StepGeomBoundary F.env roots w.faceDom) ε := by
  rcases hs with ⟨F, roots, w, hp21, hwf, href⟩
  exact ⟨F, roots, w, hp21, hwf, step_refines_eps_hausdorff_boundary href⟩

/-- **Headline Theorem 2 (`step_stores_zero_eps_set3`):**
For exact decimal-rational STEP files (`ε = 0`), `StoresBRepSet3 W bytes B S 0` proves
literal point-set boundary equality `SetEq3 (StepGeomBoundary F.env roots w.faceDom) (Boundary S)`
over `CReal³`! -/
public theorem step_stores_zero_eps_set3
    {W : BRepRef → Pt3 → Nat → Int → Prop}
    {bytes : ByteArray} {B : BRepSpec} {S : Set3}
    (hs : StoresBRepSet3 W bytes B S (0 : CReal)) :
    ∃ (F : StepFile) (roots : List EntityId) (w : StepStorageWitness),
      Part21Parses bytes F ∧ StepSchemaWf F roots ∧
      SetEq3 (StepGeomBoundary F.env roots w.faceDom) (Boundary S) := by
  rcases hs with ⟨⟨F, roots, w, hp21, hwf, href⟩, hRep⟩
  have hClose := step_refines_eps_hausdorff_boundary href
  have hEqGB : SetEq3 (GeomBoundary B) (StepGeomBoundary F.env roots w.faceDom) :=
    (step_set3EpsClose_zero_iff _ _).mp hClose
  exact ⟨F, roots, w, hp21, hwf, setEq3_trans (setEq3_symm hEqGB) hRep.2.2.1⟩

#assert_std3 step_pt3DistInfLe_zero_iff
#assert_std3 step_set3EpsClose_zero_iff
#assert_std3 step_effectiveNormal_void_neg
#assert_std3 step_asciiBytesLt_irrefl
#assert_std3 step_asciiBytesLt_trans
#assert_std3 step_asciiLt_irrefl
#assert_std3 step_asciiLt_trans
#assert_std3 step_complex_sorted_nodup
#assert_std3 step_trivia_append
#assert_std3 step_part21_lex_append
#assert_std3 step_env_of_mem_nodup
#assert_std3 step_wr5_void_orientation_sound
#assert_std3 step_aic511_loop_vertex_closure_sound
#assert_std3 step_sheetRefines_watertight
#assert_std3 step_stores_preserves_watertight
#assert_std3 step_stores_zero_vertex_aliasing
#assert_std3 step_refines_eps_hausdorff_boundary
#assert_std3 step_stores_eps_hausdorff_boundary
#assert_std3 step_stores_zero_eps_set3

end LeanQbe.T.Examples.BRep.Proofs
