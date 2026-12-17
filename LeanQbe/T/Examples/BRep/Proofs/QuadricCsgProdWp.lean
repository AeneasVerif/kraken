/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.QuadricCsgProdCellsWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Track `T2a` (`P6-5`) Quadric/Torus CSG Producer Cellular-Shell, Graph-Verify, & Closed Unit
  (`QuadricCsgProdWp.lean`)

FrameCalc V2.10 WP proofs for functions `11a0`–`13` (sector-entry, adjacent-ring, cellular shell
twin-pairing decomposer, branch-ring & produced-graph verifiers) and the closed
`brepQuadricCsgProdUnit` (`24` verified pure-GPR functions, `13` exported C API symbols,
`<= std3`, `0` `sorry`, `0` `maxHeartbeats` overrides).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.QuadricCsgProd
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

local macro "ql " h:term : grind => `(grind| (fsteps_nogrp; ftactic => apply wp_load64_qc $h))
local macro "qs " h:term : grind => `(grind| (fsteps_nogrp; ftactic => apply wp_store64_qc $h))
local macro "qse " e:term:max h:term:max : grind =>
  `(grind| (fsteps_nogrp; ftactic => apply wp_store64_qc_eq $e $h))

/-! ## 5. Cellular Shell Decomposer (`11`), Branch Ring (`12`), & Produced Graph (`13`) -/

private theorem bv64_mul32_w (p x : BitVec 64) :
  p + x * (32 : BitVec 64) = p + BitVec.ofNat 64 (32 * x.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem qcsgFacePatchRoArrayAt_ofNat_bv {base : BitVec 64} {fs : List QcsgFacePatchModel}
  {m : Mem 64} (hArr : QcsgFacePatchRoArrayAt base fs m) {idx : Nat} (h64 : idx < 2 ^ 64)
  (hlt : idx < fs.length) :
  QcsgFacePatchRoAt (base + BitVec.ofNat 64 idx * (64 : BitVec 64)) (fs[idx]'hlt) m := by
  rw [bv64_mul64_qc, bv64_ofNat_toNat_qc h64]; exact hArr.2 idx hlt

private theorem qcsgSurfRoArrayAt_at_bv_w {base : BitVec 64} {ss : List QcsgSurfModel}
  {m : Mem 64} (hArr : QcsgSurfRoArrayAt base ss m) (k : BitVec 64) (hk : k.toNat < ss.length) :
  QcsgSurfRoAt (base + k * (128 : BitVec 64)) (ss[k.toNat]'hk) m := by
  have h128 : base + k * (128 : BitVec 64) = base + BitVec.ofNat 64 (128 * k.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [h128]; exact hArr.2 k.toNat hk

private theorem qcsgSliceBndCount_take_succ (slice : List QcsgSectorModel)
  (cells : List QcsgCellModel) {k : Nat} (hk : k < slice.length) :
  qcsgSliceBndCount (slice.take (k + 1)) cells = qcsgSliceBndCount (slice.take k) cells +
      if qcsgCellKept cells (slice[k]'hk).cellCw ≠ qcsgCellKept cells (slice[k]'hk).cellCcw
      then 1 else 0 := by
  unfold qcsgSliceBndCount
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem qcsgSliceBndCount_le_len (slice : List QcsgSectorModel)
  (cells : List QcsgCellModel) : qcsgSliceBndCount slice cells ≤ slice.length := by
  unfold qcsgSliceBndCount
  have hGo : ∀ (ls : List QcsgSectorModel) (a : Nat), ls.foldl (fun acc s =>
      acc + if qcsgCellKept cells s.cellCw ≠ qcsgCellKept cells s.cellCcw then 1 else 0) a ≤
      a + ls.length := by
    intro ls; induction ls with
    | nil => intro a; simp
    | cons x rest ih =>
      intro a; simp only [List.foldl_cons, List.length_cons]
      by_cases h : qcsgCellKept cells x.cellCw ≠ qcsgCellKept cells x.cellCcw
      · rw [ite_eq_left h]; have := ih (a + 1); omega
      · rw [ite_eq_right h]; have := ih (a + 0); omega
  have := hGo slice 0; omega

private theorem qcsgFindFirstEnter_le (slice : List QcsgSectorModel) (cells : List QcsgCellModel)
  (k : Nat) : qcsgFindFirstEnter slice cells k ≤ slice.length := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k' ih =>
    dsimp only [qcsgFindFirstEnter]
    split
    · omega
    · cases h : slice[k']? with
      | none => exact Nat.le_refl _
      | some s =>
        dsimp only
        split
        · by_cases hlt : k' < slice.length
          · omega
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h; exact absurd h (by simp)
        · exact Nat.le_refl _

private theorem qcsgFindFirstEnter_succ_step (slice : List QcsgSectorModel)
  (cells : List QcsgCellModel) {k : Nat} (hk : k < slice.length) :
  qcsgFindFirstEnter slice cells (k + 1) = if qcsgFindFirstEnter slice cells k = slice.length ∧
      qcsgCellKept cells (slice[k]'hk).cellCw = 0 ∧
      qcsgCellKept cells (slice[k]'hk).cellCcw = 1
    then k else qcsgFindFirstEnter slice cells k := by
  have hLe := qcsgFindFirstEnter_le slice cells k
  change (if qcsgFindFirstEnter slice cells k < slice.length then qcsgFindFirstEnter slice cells k
    else match slice[k]? with
    | none => slice.length
    | some s => if qcsgCellKept cells s.cellCw = 0 ∧ qcsgCellKept cells s.cellCcw = 1
      then k else slice.length) = _
  by_cases hLt : qcsgFindFirstEnter slice cells k < slice.length
  · rw [ite_eq_left hLt, ite_eq_right (by omega)]
  · have hEq : qcsgFindFirstEnter slice cells k = slice.length := by omega
    rw [ite_eq_right hLt, List.getElem?_eq_getElem hk]; dsimp only
    by_cases h01 : qcsgCellKept cells (slice[k]'hk).cellCw = 0 ∧
      qcsgCellKept cells (slice[k]'hk).cellCcw = 1
    · rw [ite_eq_left h01, ite_eq_left ⟨hEq, h01.1, h01.2⟩]
    · rw [ite_eq_right h01, ite_eq_right (fun h => h01 ⟨h.2.1, h.2.2⟩), hEq]

private theorem qcsgPairWalkAux_irrel_zero {brId sf : Nat} {slice : List QcsgSectorModel}
  {cells : List QcsgCellModel}
  (hBit : ∀ (k : Nat) (hk : k < slice.length), qcsgCellKept cells (slice[k]'hk).cellCw ≤ 1 ∧
    qcsgCellKept cells (slice[k]'hk).cellCcw ≤ 1)
  (hLink : ∀ (k : Nat) (hk : k + 1 < slice.length),
    (slice[k]'(by omega)).cellCcw = (slice[k + 1]'hk).cellCw)
  (hWrap : ∀ (hl : slice.length - 1 < slice.length) (h0 : 0 < slice.length),
    (slice[slice.length - 1]'hl).cellCcw = (slice[0]'h0).cellCw)
  (rem : Nat) :
  ∀ (cur os1 oc1 os2 oc2 : Nat) (hc : cur < slice.length),
    qcsgCellKept cells (slice[cur]'hc).cellCw = 0 →
    qcsgPairWalkAux brId sf slice cells cur 0 os1 oc1 rem =
      qcsgPairWalkAux brId sf slice cells cur 0 os2 oc2 rem := by
  induction rem with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ rem' ih =>
    intro cur os1 oc1 os2 oc2 hc hCw0
    unfold qcsgPairWalkAux
    rw [List.getElem?_eq_getElem hc]; dsimp only
    have hNot10 : ¬ (qcsgCellKept cells (slice[cur]'hc).cellCw = 1 ∧
      qcsgCellKept cells (slice[cur]'hc).cellCcw = 0) := by omega
    by_cases h01 : qcsgCellKept cells (slice[cur]'hc).cellCw = 0 ∧
      qcsgCellKept cells (slice[cur]'hc).cellCcw = 1
    · rw [ite_eq_left h01, ite_eq_left h01]
    · rw [ite_eq_right h01, ite_eq_right h01, ite_eq_right hNot10, ite_eq_right hNot10]
      have hCcw0 : qcsgCellKept cells (slice[cur]'hc).cellCcw = 0 := by
        have := (hBit cur hc).2; omega
      have hNxtLt : (if cur + 1 = slice.length then 0 else cur + 1) < slice.length := by
        split <;> omega
      apply ih _ os1 oc1 os2 oc2 hNxtLt
      by_cases hE : cur + 1 = slice.length
      · simp only [hE, ↓reduceIte]
        have hEq : cur = slice.length - 1 := by omega
        rw [← hWrap (by omega) (by omega)]; simpa only [← hEq] using hCcw0
      · simp only [hE, ↓reduceIte]
        rw [← hLink cur (by omega)]; exact hCcw0

private theorem qcsg_or_eq0_not_valid {s : QcsgSectorModel}
  (hxr : qcsgInI64Range s.tx) (hyr : qcsgInI64Range s.ty)
  (h0 : (BitVec.ofInt 64 s.tx ||| BitVec.ofInt 64 s.ty) = 0#64)
  (hv : qcsgSectorJetValid s) : False := by
  obtain ⟨hx0, hy0⟩ := (bv64_or_eq_zero_iff_qc _ _).mp h0
  exact hv.2.2.2.elim (· ((bv64_ofInt_eq_zero_iff_qc hxr).mp hx0))
    (· ((bv64_ofInt_eq_zero_iff_qc hyr).mp hy0))

private theorem qcsg_mk_sec_jet_valid {s : QcsgSectorModel}
  (hxr : qcsgInI64Range s.tx) (hyr : qcsgInI64Range s.ty) (hkr : qcsgInI64Range s.kappa)
  (hxb : ¬ (2097152 : BitVec 64).toNat <
    ((BitVec.ofInt 64 s.tx).toNat + (1048576 : BitVec 64).toNat) % 2 ^ 64)
  (hyb : ¬ (2097152 : BitVec 64).toNat <
    ((BitVec.ofInt 64 s.ty).toNat + (1048576 : BitVec 64).toNat) % 2 ^ 64)
  (hkb : ¬ (2097152 : BitVec 64).toNat <
    ((BitVec.ofInt 64 s.kappa).toNat + (1048576 : BitVec 64).toNat) % 2 ^ 64)
  (hnz : ¬ (BitVec.ofInt 64 s.tx ||| BitVec.ofInt 64 s.ty) = 0) :
  qcsgSectorJetValid s :=
  ⟨bv64_sec_ok_qc hxr hxb, bv64_sec_ok_qc hyr hyb, bv64_sec_ok_qc hkr hkb,
    Classical.byContradiction fun h => hnz <|
      (bv64_or_eq_zero_iff_qc _ _).mpr
        ⟨(bv64_ofInt_eq_zero_iff_qc hxr).mpr (Classical.byContradiction (h ∘ Or.inl)),
          (bv64_ofInt_eq_zero_iff_qc hyr).mpr (Classical.byContradiction (h ∘ Or.inr))⟩⟩

private def QcsgDecompSecPrefix (brId nCells nFaces : Nat) (slice : List QcsgSectorModel)
  (cells : List QcsgCellModel) (patches : List QcsgFacePatchModel) (k : Nat) : Prop :=
  ∀ (i : Nat) (hi : i < slice.length), i < k →
    let s := slice[i]'hi
    s.branchId = brId ∧ s.faceId < nFaces ∧
    s.cellCw < nCells ∧ s.cellCcw < nCells ∧ s.cellCw ≠ s.cellCcw ∧
    s.orientBit ≤ 1 ∧ qcsgSectorJetValid s ∧
    (∀ (hf : s.faceId < patches.length),
      let fc := patches[s.faceId]'hf
      let kcw := qcsgCellKept cells s.cellCw
      let kccw := qcsgCellKept cells s.cellCcw
      (s.orientBit = 0 → s.cellCcw = fc.cellPos ∧ s.cellCw = fc.cellNeg) ∧
      (s.orientBit = 1 → s.cellCw = fc.cellPos ∧ s.cellCcw = fc.cellNeg) ∧
      fc.onBoundary = (if kcw ≠ kccw then 1 else 0)) ∧
    (∀ (hkn : i + 1 < slice.length), i + 1 < k →
      let sn := slice[i + 1]'hkn
      qcsgSectorJetLt s sn ∧ s.cellCcw = sn.cellCw)

private def QcsgRingSecPrefix (br : QcsgBranchModel) (sectors : List QcsgSectorModel)
  (patches : List QcsgFacePatchModel) (nCells k : Nat) : Prop :=
  ∀ (i : Nat) (_ : i < k) (hidx : br.sectorFirst + i < sectors.length),
    let s := sectors[br.sectorFirst + i]'hidx
    s.branchId = br.branchId ∧ s.faceId < patches.length ∧
    s.cellCw < nCells ∧ s.cellCcw < nCells ∧ s.cellCw ≠ s.cellCcw ∧
    s.orientBit ≤ 1 ∧ qcsgSectorJetValid s ∧
    (∀ (hf : s.faceId < patches.length),
      let fc := patches[s.faceId]'hf
      (fc.surfId = br.surfA ∨ fc.surfId = br.surfB) ∧ fc.onBoundary ≤ 1 ∧
      (s.orientBit = 0 → s.cellCcw = fc.cellPos ∧ s.cellCw = fc.cellNeg) ∧
      (s.orientBit = 1 → s.cellCw = fc.cellPos ∧ s.cellCcw = fc.cellNeg)) ∧
    (∀ (_ : i + 1 < k) (hidx2 : br.sectorFirst + i + 1 < sectors.length),
      let sn := sectors[br.sectorFirst + i + 1]'hidx2
      qcsgSectorJetLt s sn ∧ s.cellCcw = sn.cellCw)

private def QcsgGraphCellPrefix (cells : List QcsgCellModel) (op k : Nat) : Prop :=
  ∀ (j : Nat) (hj : j < cells.length), j < k →
    let cl := cells[j]'hj
    QcsgCellInputEntryOk cells.length j cl ∧
    cl.kept = qssiBoolOpBit op cl.inA cl.inB ∧ (j = 0 → cl.kept = 0)

private def QcsgGraphBranchPrefix (surfs : List QcsgSurfModel) (branches : List QcsgBranchModel)
  (sectors : List QcsgSectorModel) (patches : List QcsgFacePatchModel)
  (nCells k : Nat) : Prop :=
  ∀ (j : Nat) (hj : j < branches.length), j < k →
    let br := branches[j]'hj
    br.branchId = j ∧ br.surfA < surfs.length ∧ br.surfB < surfs.length ∧ br.surfA ≠ br.surfB ∧
    br.isTangent ≤ 1 ∧ br.sectorFirst = qcsgBranchSectorPrefix branches j ∧
    2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ sectors.length ∧
    QcsgBranchRingProducedOk br sectors patches nCells

/-- Internal 11a0. FrameCalc V2.10 WP proof for `brep_qcsg_check_sec_entry`. -/
public theorem brep_qcsg_check_sec_entry_wp (Γ : Env) :
  ∀ xs m Q X, brepQcsgCheckSecEntrySpec xs m Q X →
    Func.wp Γ brep_qcsg_check_sec_entry.body xs m Q X := by
  dsimp [brep_qcsg_check_sec_entry]
  rintro ⟨sPtr, brIdBv, nFBv, nCBv, ⟨⟩⟩ m Q X ⟨s, hSRo, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  rcases hSRo with ⟨hBid64, hFid64, hCw64, hCcw64, hOri64, hTx64, hTy64, hKp64,
    l0, l1, l2, l3, l4, l5, l6, l7⟩
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have fail6 : QcHoldQ (¬ (s.branchId = brIdBv.toNat ∧ s.faceId < nFBv.toNat ∧
    s.cellCw < nCBv.toNat ∧ s.cellCcw < nCBv.toNat ∧ s.cellCw ≠ s.cellCcw ∧
    s.orientBit ≤ 1 ∧ qcsgSectorJetValid s) → Q (6#64, ()) m) :=
    ⟨fun hN => hQ.val 6#64 (Or.inr rfl) (fail6_iff_qc hN)⟩
  unfold Func.wp brep_qcsg_check_sec_entry_body
  sym =>
    ql l0; ql l1; ql l2; ql l3; ql l4; ql l5; ql l6; ql l7
    ftactic => clear l0 l1 l2 l3 l4 l5 l6 l7
    fsteps_nogrp
    · ftactic =>
      exact fail6.val fun h => hc <| by rw [h.1]; exact qcsg_bv64_ofNat_toNat_eq_w brIdBv
    · ftactic => exact fail6.val fun h => by have := h.2.1; have := Nat.mod_eq_of_lt hFid64; omega
    · ftactic => exact fail6.val fun h => by have := h.2.2.1; have := Nat.mod_eq_of_lt hCw64; omega
    · ftactic =>
      exact fail6.val fun h => by
        have := h.2.2.2.1; have := Nat.mod_eq_of_lt hCcw64; omega
    · ftactic => exact fail6.val fun h => h.2.2.2.2.1 ((bv64_ofNat_eq_iff_qc hCw64 hCcw64).mp hc)
    · ftactic =>
      exact fail6.val fun h => by
        have := h.2.2.2.2.2.1; have := Nat.mod_eq_of_lt hOri64; omega
    · ftactic => exact fail6.val fun h => bv64_sec_fail_qc hTx64 hc h.2.2.2.2.2.2.1
    · ftactic => exact fail6.val fun h => bv64_sec_fail_qc hTy64 hc h.2.2.2.2.2.2.2.1
    · ftactic => exact fail6.val fun h => bv64_sec_fail_qc hKp64 hc h.2.2.2.2.2.2.2.2.1
    · ftactic => exact fail6.val fun h => qcsg_or_eq0_not_valid hTx64 hTy64 hc h.2.2.2.2.2.2
    · ftactic =>
      have hNz := hc; rename_i hTxB hTyB hKpB
      have hBidEq : s.branchId = brIdBv.toNat := by
        have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 s.branchId = brIdBv)
        rwa [bv64_ofNat_toNat_qc hBid64] at hn
      have hFidLt : s.faceId < nFBv.toNat := by have := Nat.mod_eq_of_lt hFid64; omega
      have hCwLt : s.cellCw < nCBv.toNat := by have := Nat.mod_eq_of_lt hCw64; omega
      have hCcwLt : s.cellCcw < nCBv.toNat := by have := Nat.mod_eq_of_lt hCcw64; omega
      have hCwNe : s.cellCw ≠ s.cellCcw := fun h =>
        (by assumption : ¬ BitVec.ofNat 64 s.cellCw = BitVec.ofNat 64 s.cellCcw) (by rw [h])
      have hOriLe : s.orientBit ≤ 1 := by have := Nat.mod_eq_of_lt hOri64; omega
      have hJetV := qcsg_mk_sec_jet_valid hTx64 hTy64 hKp64 hTxB hTyB hKpB hNz
      exact hQ.val 1#64 (Or.inl rfl)
        ⟨fun _ => ⟨hBidEq, hFidLt, hCwLt, hCcwLt, hCwNe, hOriLe, hJetV⟩, fun _ => rfl⟩

#assert_std3 brep_qcsg_check_sec_entry_wp

/-- Internal 11a. FrameCalc V2.10 WP proof for `brep_qcsg_check_ring_adj`. -/
public theorem brep_qcsg_check_ring_adj_wp (Γ : Env)
  (hCmp : Γ.Has "brep_qcsg_sector_jet_cmp" brepQcsgSectorJetCmpSpec) :
  ∀ xs m Q X, brepQcsgCheckRingAdjSpec xs m Q X →
    Func.wp Γ brep_qcsg_check_ring_adj.body xs m Q X := by
  dsimp [brep_qcsg_check_ring_adj]
  rintro ⟨secPtr, prvBv, curBv, ⟨⟩⟩ m Q X ⟨sPrv, sCur, hPrvRo, hCurRo, hPrvV, hCurV, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  have fail6 : QcHoldQ (¬ (qcsgSectorJetLt sPrv sCur ∧ sPrv.cellCcw = sCur.cellCw) →
    Q (6#64, ()) m) := ⟨fun hN => hQ.val 6#64 (Or.inr rfl) (fail6_iff_qc hN)⟩
  unfold Func.wp brep_qcsg_check_ring_adj_body
  sym =>
    fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hCmp
      dsimp only [vals, Arg.val, brepQcsgSectorJetCmpSpec]
      refine ⟨sPrv, sCur, hPrvRo, hCurRo, ?_⟩
      intro rc _ hV hRc
      have hRcEq := hRc (hV.mpr ⟨hPrvV, hCurV⟩)
      sym =>
        fsteps_nogrp
        · ftactic =>
          exact fail6.val fun h => by
            have hM1 := (qcsgSectorJetCmp_iff sPrv sCur).1.mpr h.1
            rw [hM1] at hRcEq; exact hc hRcEq
        · ftactic =>
          have hM1 : qcsgSectorJetCmp sPrv sCur = -1 := by
            rcases qcsgSectorJetCmp_cases_w sPrv sCur with h | h | h
            · exact h
            · rw [h] at hRcEq; rw [hRcEq] at hc; exact absurd hc (by decide)
            · rw [h] at hRcEq; rw [hRcEq] at hc; exact absurd hc (by decide)
          have hLt := (qcsgSectorJetCmp_iff sPrv sCur).1.mp hM1
          rcases hPrvRo with ⟨_, _, _, hPCcw64, _, _, _, _, _, _, _, lPCcw, _, _, _, _⟩
          rcases hCurRo with ⟨_, _, hCCw64, _, _, _, _, _, _, _, lCCw, _, _, _, _, _⟩
          sym =>
            ql lPCcw; ql lCCw
            ftactic => clear lPCcw lCCw
            fsteps_nogrp
            · ftactic => exact fail6.val fun h => hc <| by rw [h.2]
            · ftactic =>
             have hLk := (bv64_ofNat_eq_iff_qc hPCcw64 hCCw64).mp hc
             exact hQ.val 1#64 (Or.inl rfl) ⟨fun _ => ⟨hLt, hLk⟩, fun _ => rfl⟩

#assert_std3 brep_qcsg_check_ring_adj_wp

private theorem qcsg_decomp_prefix_step {brId nCells nFaces k : Nat} {slice : List QcsgSectorModel}
    {cells : List QcsgCellModel} {patches : List QcsgFacePatchModel} (hkLt : k < slice.length)
    (hPrev : QcsgDecompSecPrefix brId nCells nFaces slice cells patches k)
    (hEntry : let s := slice[k]'hkLt
      s.branchId = brId ∧ s.faceId < nFaces ∧ s.cellCw < nCells ∧ s.cellCcw < nCells ∧
      s.cellCw ≠ s.cellCcw ∧ s.orientBit ≤ 1 ∧ qcsgSectorJetValid s ∧
      (∀ (hf : s.faceId < patches.length),
        let fc := patches[s.faceId]'hf
        let kcw := qcsgCellKept cells s.cellCw
        let kccw := qcsgCellKept cells s.cellCcw
        (s.orientBit = 0 → s.cellCcw = fc.cellPos ∧ s.cellCw = fc.cellNeg) ∧
        (s.orientBit = 1 → s.cellCw = fc.cellPos ∧ s.cellCcw = fc.cellNeg) ∧
        fc.onBoundary = (if kcw ≠ kccw then 1 else 0)))
    (hAdj : 0 < k → qcsgSectorJetLt (slice[k - 1]'(by omega)) (slice[k]'hkLt) ∧
      (slice[k - 1]'(by omega)).cellCcw = (slice[k]'hkLt).cellCw) :
    QcsgDecompSecPrefix brId nCells nFaces slice cells patches (k + 1) := by
  intro i hi hilt
  by_cases hik : i < k
  · have hP := hPrev i hi hik
    refine ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1,
      hP.2.2.2.2.2.2.2.1, fun hkn hknlt => ?_⟩
    by_cases hkn' : i + 1 < k
    · exact hP.2.2.2.2.2.2.2.2 hkn hkn'
    · have hEq1 : i = k - 1 := by omega
      have hEq0 : k - 1 + 1 = k := by omega
      have ⟨hLt, hLk⟩ := hAdj (by omega)
      exact ⟨by simpa only [hEq1, hEq0] using hLt, by simpa only [hEq1, hEq0] using hLk⟩
  · have hEq : i = k := by omega
    subst hEq
    exact ⟨hEntry.1, hEntry.2.1, hEntry.2.2.1, hEntry.2.2.2.1, hEntry.2.2.2.2.1,
      hEntry.2.2.2.2.2.1, hEntry.2.2.2.2.2.2.1, hEntry.2.2.2.2.2.2.2, fun _ hknlt => by omega⟩

private theorem qcsg_ori1_of_ne0 {o : Nat} (ho : o ≤ 1) (hne : BitVec.ofNat 64 o ≠ 0) : o = 1 := by
  have : o ≠ 0 := fun h => hne (by rw [h]; rfl)
  omega

/-- Internal 11b. FrameCalc V2.10 WP proof for `brep_qcsg_decomp_check_ring`. -/
public theorem brep_qcsg_decomp_check_ring_wp (Γ : Env)
  (hSecChk : Γ.Has "brep_qcsg_check_sec_entry" brepQcsgCheckSecEntrySpec)
  (hAdj : Γ.Has "brep_qcsg_check_ring_adj" brepQcsgCheckRingAdjSpec) :
  ∀ xs m Q X, brepQcsgDecompCheckRingSpec xs m Q X →
    Func.wp Γ brep_qcsg_decomp_check_ring.body xs m Q X := by
  dsimp [brep_qcsg_decomp_check_ring]
  rintro ⟨secPtr, sfBv, degBv, cPtr, pPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨slice, cells, patches, pairsPtr, cap, initCnt, brId, nCells, nFaces, initBnd, pad, R,
      hDeg, hRg, hCap58, hNCEq, hNFEq, hm, hSecArr0, hCellArr0, hPatchArr0, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hSecArr : QcHoldQ _ := ⟨hSecArr0⟩; clear hSecArr0
  have hCellArr : QcHoldQ _ := ⟨hCellArr0⟩; clear hCellArr0
  have hPatchArr : QcHoldQ _ := ⟨hPatchArr0⟩; clear hPatchArr0
  let base := secPtr + BitVec.ofNat 64 (64 * sfBv.toNat)
  obtain ⟨hCap64, hBr64, hNC64, hNF64, _, lCap, lBr, lNC, lNF⟩ := qcsgTwinBufAt_loads hm
  have hNFN := bv64_ofNat_toNat_qc hNF64
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl; have h4N : (4096 : BitVec 64).toNat = 4096 := rfl
  have h16N : (16384 : BitVec 64).toNat = 16384 := rfl
  have failR : QcHoldQ (¬ QcsgDecomposeRingInputOk brId sfBv.toNat nCells nFaces slice cells
    patches → Q (16390#64, ()) m) :=
    ⟨fun hN => hQ.val 16390#64 ⟨fun _ => hN, fun _ => rfl⟩
      ⟨fun h => absurd h (by decide), fun h => absurd h.1 hN⟩ (fun h => absurd rfl h.1)⟩
  have capR : QcHoldQ ((QcsgDecomposeRingInputOk brId sfBv.toNat nCells nFaces slice cells
    patches ∧ cap < (qcsgPairBoundarySectors brId sfBv.toNat slice cells).length) →
    Q (16389#64, ()) m) :=
    ⟨fun hC => hQ.val 16389#64 ⟨fun h => absurd h (by decide), fun hN => absurd hC.1 hN⟩
      ⟨fun _ => hC, fun _ => rfl⟩ (fun h => absurd rfl h.2)⟩
  unfold Func.wp brep_qcsg_decomp_check_ring_body
  sym =>
    ql lBr; ql lNC; ql lNF; ql lCap
    ftactic => clear lBr lNC lNF lCap
    fsteps_nogrp
    · ftactic => exact failR.val fun h => by have := h.1; omega
    · ftactic => exact failR.val fun h => by have := h.2.1; unfold qcsgMaxSectors at *; omega
    · ftactic =>
      exact failR.val fun h => by
        have := h.2.2.1; unfold qcsgMaxSectors at *
        have hSub : (16384 - degBv).toNat = 16384 - degBv.toNat := by
          rw [BitVec.toNat_sub, h16N]; omega
        omega
    · ftactic =>
      exact failR.val fun h => by
        have := h.2.2.2.1; have := Nat.mod_eq_of_lt hNC64; omega
    · ftactic =>
      exact failR.val fun h => by
        have := h.2.2.2.2.1; unfold qcsgMaxCells at *; have := Nat.mod_eq_of_lt hNC64; omega
    · ftactic =>
      exact failR.val fun h => by
        have := h.2.2.2.2.2.2.1; have := congrArg BitVec.toNat hc; rw [hNFN, h0N] at this; omega
    · ftactic =>
      exact failR.val fun h => by
        have := h.2.2.2.2.2.2.2.1; unfold qcsgMaxFaces at *
        have := Nat.mod_eq_of_lt hNF64; omega
    · ftactic =>
      have hDeg2 : 2 ≤ slice.length := by omega
      have hDegMax : slice.length ≤ qcsgMaxSectors := by unfold qcsgMaxSectors; omega
      have hSfLe : sfBv.toNat + slice.length ≤ qcsgMaxSectors := by
        unfold qcsgMaxSectors
        have hSub : (16384 - degBv).toNat = 16384 - degBv.toNat := by
          rw [BitVec.toNat_sub, h16N]; omega
        omega
      have hCLo : 2 ≤ nCells := by have := Nat.mod_eq_of_lt hNC64; omega
      have hCHi : nCells ≤ qcsgMaxCells := by
        unfold qcsgMaxCells; have := Nat.mod_eq_of_lt hNC64; omega
      have hFLo : 1 ≤ nFaces := by
        have hne : nFaces ≠ 0 := fun h =>
          (by assumption : ¬ BitVec.ofNat 64 nFaces = 0) (by rw [h]; rfl)
        omega
      have hFHi : nFaces ≤ qcsgMaxFaces := by
        unfold qcsgMaxFaces; have := Nat.mod_eq_of_lt hNF64; omega
      floop_inv (inv := fun (c, ()) ml => m = ml ∧ c.toNat ≤ cells.length ∧
          ∀ (i : Nat) (hi : i < cells.length), i < c.toNat → (cells[i]'hi).kept ≤ 1)
        (μ := fun (c, ()) => cells.length - c.toNat)
      · fjump; exact ⟨rfl, by rw [h0N]; exact Nat.zero_le _, fun _ _ hi => by rw [h0N] at hi; omega⟩
      · rename_i _ih hcLe hCPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hcLt : c.toNat < cells.length := by have := Nat.mod_eq_of_lt hNC64; omega
            rcases qcsgCellRoArrayAt_at_bv hCellArr.val c hcLt with
             ⟨_, _, _, hKp64, _, _, _, _, _, _, _, lKp, _, _, _, _⟩
            sym =>
             ql lKp
             ftactic => clear lKp
             fsteps_nogrp
             · ftactic =>
              exact failR.val fun h => by
               have h1 := h.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt
               have := Nat.mod_eq_of_lt hKp64; omega
             · ftactic =>
              have hc1 := bv64_add1_toNat_qc (x := c) (by omega)
              change cells.length - (c + (1 : BitVec 64)).toNat < cells.length - c.toNat
              omega
             · ftactic =>
              have hKpLe : (cells[c.toNat]'hcLt).kept ≤ 1 := by
               have := Nat.mod_eq_of_lt hKp64; omega
              have hc1 := bv64_add1_toNat_qc (x := c) (by omega)
              refine ⟨rfl, by omega, fun i hi hilt => ?_⟩
              by_cases hie : i = c.toNat
              · subst hie; exact hKpLe
              · exact hCPrev i hi (by omega)
          · ftactic =>
            have hCAll : QcHoldQ (∀ (i : Nat) (hi : i < cells.length), (cells[i]'hi).kept ≤ 1)
             := ⟨by
              have hcEqL : c.toNat = cells.length := by have := Nat.mod_eq_of_lt hNC64; omega
              intro i hi; exact hCPrev i hi (by omega)⟩
            clear hCPrev
            have hKeptEq : ∀ (idx : Nat) (hidx : idx < cells.length),
             qcsgCellKept cells idx = (cells[idx]'hidx).kept := fun idx hidx => by
             unfold qcsgCellKept; rw [List.getElem?_eq_getElem hidx]
            sym =>
             fsteps_nogrp; ftactic =>
              floop_inv (inv := fun (k, bnd, st, ()) ml => m = ml ∧ k.toNat ≤ slice.length ∧
                bnd.toNat = qcsgSliceBndCount (slice.take k.toNat) cells ∧
                st.toNat = qcsgFindFirstEnter slice cells k.toNat ∧
                QcsgDecompSecPrefix brId nCells nFaces slice cells patches k.toNat)
               (μ := fun (k, _, _, ()) => slice.length - k.toNat)
              · fjump; exact ⟨rfl, by rw [h0N]; exact Nat.zero_le _, by rw [h0N]; rfl,
                by rw [h0N, hDeg]; rfl, fun _ _ hi => by rw [h0N] at hi; omega⟩
              · rename_i _ih hkLe hBndEq hStEq hPrev
                sym =>
                 fsteps_nogrp
                 · ftactic =>
                  have hkLt : k.toNat < slice.length := by omega
                  let s := slice[k.toNat]'hkLt
                  have hSRo := hSecArr.val.2 k.toNat hkLt
                  rw [← qcsg_bv64_slice_idx64 secPtr sfBv k] at hSRo
                  have hSRo' := hSRo
                  obtain ⟨_, hFid64, hCw64, hCcw64, hOri64, _, _, _,
                   _, l1, l2, l3, l4, _, _, _⟩ := hSRo'
                  sym =>
                   fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hSecChk
                    dsimp only [vals, Arg.val, brepQcsgCheckSecEntrySpec]
                    refine ⟨s, hSRo, ?_⟩
                    intro rcS _ hIffS
                    rw [bv64_ofNat_toNat_qc hBr64, bv64_ofNat_toNat_qc hNF64,
                     bv64_ofNat_toNat_qc hNC64] at hIffS
                    sym =>
                     fsteps_nogrp
                     · ftactic =>
                      exact failR.val fun h => by
                       have hs := h.2.2.2.2.2.2.2.2.2.2.1 k.toNat hkLt
                       exact hc (hIffS.mpr ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
                        hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩)
                     · ftactic =>
                      obtain ⟨hBidEq, hFidLt0, hCwLt0, hCcwLt0, hCwNe, hOriLe, hJetV⟩ := hIffS.mp hc
                      have hFidLt : s.faceId < patches.length := by omega
                      have hCwLt : s.cellCw < cells.length := by omega
                      have hCcwLt : s.cellCcw < cells.length := by omega
                      let fc := patches[s.faceId]'hFidLt
                      rcases qcsgFacePatchRoArrayAt_ofNat_bv hPatchArr.val hFid64
                       hFidLt with ⟨_, _, hFp64, hFn64, _, _, hFob64, _,
                        _, _, lFp, lFn, _, _, lFob, _⟩
                      sym =>
                       ql l1; ql l2; ql l3; ql l4; ql lFp; ql lFn; ql lFob
                       ftactic => clear l1 l2 l3 l4 lFp lFn lFob
                       fsteps_nogrp; ftactic =>
                        apply wp_join_group (ts := []) (P := fun _ m' => QcHoldQ (m' = m ∧
                          (s.orientBit = 0 → s.cellCcw = fc.cellPos ∧ s.cellCw = fc.cellNeg) ∧
                          (s.orientBit = 1 → s.cellCw = fc.cellPos ∧ s.cellCcw = fc.cellNeg)))
                        · rintro _Js ⟨⟩ m' ⟨⟨hm', hOri0, hOri1⟩⟩; subst m'
                          rcases qcsgCellRoArrayAt_ofNat_bv hCellArr.val hCw64 hCwLt
                           with ⟨_, _, _, hKcw64, _, _, _, _, _, _, _, lKcw, _, _, _, _⟩
                          rcases qcsgCellRoArrayAt_ofNat_bv hCellArr.val hCcw64 hCcwLt
                           with ⟨_, _, _, hKccw64, _, _, _, _, _, _, _, lKccw, _, _, _, _⟩
                          have hKcwEq := hKeptEq s.cellCw hCwLt
                          have hKccwEq := hKeptEq s.cellCcw hCcwLt
                          sym =>
                           ql lKcw; ql lKccw
                           ftactic => clear lKcw lKccw
                           fsteps_nogrp; ftactic =>
                            apply wp_join_group (ts := [i64])
                             (P := fun (e, _) m' => QcHoldQ (m' = m ∧
                              e = if qcsgCellKept cells s.cellCw ≠
                               qcsgCellKept cells s.cellCcw then 1#64 else 0#64))
                            · rintro _Js ⟨expOb, ⟨⟩⟩ m' ⟨⟨hm', hExpEq⟩⟩; subst m'
                              sym =>
                               fsteps_nogrp
                               · ftactic =>
                                exact failR.val fun h => hc <| by
                                 have hF := ((h.2.2.2.2.2.2.2.2.2.2.1 k.toNat
                                  hkLt).2.2.2.2.2.2.2.1 hFidLt).2.2
                                 rw [hExpEq, hF]; split <;> rfl
                               · ftactic =>
                                have hFobEq : fc.onBoundary = if qcsgCellKept cells s.cellCw ≠
                                  qcsgCellKept cells s.cellCcw
                                 then 1 else 0 := by
                                 have hn := congrArg BitVec.toNat hc
                                 rw [bv64_ofNat_toNat_qc hFob64, hExpEq] at hn
                                 by_cases hD : qcsgCellKept cells s.cellCw ≠
                                  qcsgCellKept cells s.cellCcw
                                 · rw [ite_eq_left hD] at hn ⊢; exact hn
                                 · rw [ite_eq_right hD] at hn ⊢; exact hn
                                apply wp_join_group (ts := []) (P := fun _ m' => QcHoldQ (m' = m ∧
                                  (0 < k.toNat → qcsgSectorJetLt (slice[k.toNat - 1]'(by omega)) s ∧
                                   (slice[k.toNat - 1]'(by omega)).cellCcw = s.cellCw)))
                                · rintro _Js ⟨⟩ m' ⟨⟨hm', hAdjOk⟩⟩; subst m'
                                  apply wp_join_group (ts := [i64, i64])
                                   (P := fun (bN, sN, _) m' => QcHoldQ (m' = m ∧
                                    bN.toNat = qcsgSliceBndCount (slice.take (k.toNat + 1)) cells ∧
                                    sN.toNat = qcsgFindFirstEnter slice cells (k.toNat + 1)))
                                  · rintro _Js ⟨bN, sN, ⟨⟩⟩ m' ⟨⟨hm', hbN, hsN⟩⟩
                                    subst m'
                                    sym =>
                                     fsteps_nogrp
                                     · ftactic =>
                                      have hk1 := bv64_add1_toNat_qc (x := k) (by omega)
                                      change slice.length - (k + (1 : BitVec 64)).toNat <
                                       slice.length - k.toNat; omega
                                     · ftactic =>
                                      have hk1 := bv64_add1_toNat_qc (x := k) (by omega)
                                      refine ⟨rfl, by omega, by rw [hk1]; exact hbN,
                                       by rw [hk1]; exact hsN, by
                                         rw [hk1]
                                         exact qcsg_decomp_prefix_step hkLt hPrev
                                           ⟨hBidEq, by omega, by omega, by omega, hCwNe, hOriLe,
                                            hJetV, fun _ => ⟨hOri0, hOri1, hFobEq⟩⟩ hAdjOk⟩
                                  · intro _Js _hJs
                                    have hBndLe : bnd.toNat ≤ slice.length := by
                                     rw [hBndEq]
                                     have := qcsgSliceBndCount_le_len (slice.take k.toNat) cells
                                     rw [List.length_take_of_le hkLe] at this
                                     omega
                                    dsimp only [Prod.fst, Prod.snd]
                                    apply qcsg_wp_eq_vc_jnz
                                    · intro hc
                                      have hDiff : qcsgCellKept cells s.cellCw ≠ qcsgCellKept cells
                                       s.cellCcw := fun hEq => by
                                       rw [hExpEq, ite_eq_right (fun h => h hEq)] at hc
                                       exact absurd hc (by decide)
                                      have hB1 : (bnd + (1 : BitVec 64)).toNat = qcsgSliceBndCount
                                        (slice.take (k.toNat + 1)) cells
                                       := by
                                       rw [bv64_add1_toNat_qc (by omega),
                                        hBndEq, qcsgSliceBndCount_take_succ
                                         slice cells hkLt, ite_eq_left hDiff]
                                      apply wp_add_vc
                                      apply wp_join_group (ts := [i64])
                                       (P := fun (sN, _) m' => QcHoldQ (m' = m ∧
                                        sN.toNat = qcsgFindFirstEnter slice cells (k.toNat + 1)))
                                      · rintro _Js2 ⟨sN, ⟨⟩⟩ m' ⟨⟨hm', hsN⟩⟩
                                        subst m'
                                        exact _hJs (bnd + 1#64, sN, ()) m ⟨⟨rfl, hB1, hsN⟩⟩
                                      · intro _Js2 _hJs2
                                        have keepSt : ¬ (qcsgFindFirstEnter slice cells k.toNat =
                                            slice.length ∧ qcsgCellKept cells s.cellCw = 0 ∧
                                            qcsgCellKept cells s.cellCcw = 1) → _Js2 (st, ()) m :=
                                          fun hN => _hJs2 (st, ()) m ⟨⟨rfl, by
                                            rw [qcsgFindFirstEnter_succ_step slice cells hkLt,
                                             ite_eq_right hN, hStEq]⟩⟩
                                        dsimp only [Prod.fst, Prod.snd]
                                        apply qcsg_wp_eq_vc_jnz
                                        · intro hcw0B
                                          have h0 : qcsgCellKept cells s.cellCw = 0 := by
                                           rw [hKcwEq]; exact (bv64_ofNat_eq_iff_qc hKcw64 (b := 0)
                                            (by decide)).mp hcw0B
                                          apply qcsg_wp_eq_vc_jnz
                                          · intro hccw1B
                                            have h1 : qcsgCellKept cells s.cellCcw = 1 := by
                                             rw [hKccwEq]; exact (bv64_ofNat_eq_iff_qc
                                              hKccw64 (b := 1) (by decide)).mp hccw1B
                                            apply qcsg_wp_eq_vv_jnz
                                            · intro hstEqB
                                              have hS : qcsgFindFirstEnter slice cells k.toNat =
                                                slice.length := by
                                               have hn := congrArg BitVec.toNat hstEqB
                                               rw [hStEq, hDeg] at hn; exact hn
                                              exact _hJs2 (k, ()) m ⟨⟨rfl, by
                                               rw [qcsgFindFirstEnter_succ_step slice cells hkLt,
                                                ite_eq_left ⟨hS, h0, h1⟩]⟩⟩
                                            · intro hstNeB
                                              exact keepSt fun ⟨hS, _, _⟩ => hstNeB
                                               (BitVec.eq_of_toNat_eq
                                                 (by rw [hStEq, hDeg]; exact hS))
                                          · intro hccwNe1B
                                            exact keepSt fun ⟨_, _, h1⟩ =>
                                             hccwNe1B (by rw [← hKccwEq, h1]; rfl)
                                        · intro hcwNe0B
                                          exact keepSt fun ⟨_, h0, _⟩ =>
                                           hcwNe0B (by rw [← hKcwEq, h0]; rfl)
                                    · intro hc
                                      have hEqC : qcsgCellKept cells s.cellCw = qcsgCellKept cells
                                       s.cellCcw :=
                                       Classical.byContradiction fun hNe => by
                                        rw [hExpEq, ite_eq_left hNe] at hc
                                        exact hc rfl
                                      have hN : ¬ (qcsgFindFirstEnter slice
                                       cells k.toNat = slice.length ∧
                                       qcsgCellKept cells s.cellCw = 0 ∧
                                       qcsgCellKept cells s.cellCcw = 1)
                                       := by omega
                                      exact _hJs (bnd, st, ()) m ⟨⟨rfl, by
                                       rw [qcsgSliceBndCount_take_succ slice cells hkLt,
                                        ite_eq_right (fun h => h hEqC)]
                                       omega, by
                                       rw [qcsgFindFirstEnter_succ_step slice cells hkLt,
                                        ite_eq_right hN, hStEq]⟩⟩
                                · intro _Js _hJs
                                  dsimp only [Prod.fst, Prod.snd]
                                  apply qcsg_wp_ugt_vc_jnz
                                  · intro hkPos0
                                    have hkPos : 0 < k.toNat := by omega
                                    have hPrvRo := hSecArr.val.2 (k.toNat - 1) (by omega)
                                    rw [← qcsg_bv64_slice_sub1_idx64 hkPos] at hPrvRo
                                    have hCurRo := hSecArr.val.2 k.toNat hkLt
                                    rw [← qcsg_bv64_slice_idx64 secPtr sfBv k] at hCurRo
                                    have hPrvV :=
                                     (hPrev (k.toNat - 1) (by omega) (by omega)).2.2.2.2.2.2.1
                                    apply qcsg_wp_sub_vc_w
                                    apply wp_call_of_spec; apply hAdj
                                    dsimp only [vals, Arg.val, brepQcsgCheckRingAdjSpec]
                                    refine ⟨slice[k.toNat - 1]'(by omega), s,
                                     hPrvRo, hCurRo, hPrvV, hJetV, ?_⟩
                                    intro rc _ hIff
                                    apply qcsg_wp_ne_vc_jnz
                                    · intro hRcNe
                                      exact failR.val fun h => by
                                       have hA := (h.2.2.2.2.2.2.2.2.2.2.1
                                        (k.toNat - 1) (by omega)).2.2.2.2.2.2.2.2
                                        (by omega)
                                       have hEq1 : k.toNat - 1 + 1 = k.toNat := by omega
                                       exact hRcNe (hIff.mpr ⟨by simpa only [hEq1] using hA.1,
                                         by simpa only [hEq1] using hA.2⟩)
                                    · intro hRc1
                                      exact _hJs () m ⟨⟨rfl, fun _ => hIff.mp hRc1⟩⟩
                                  · intro hkLe0
                                    exact _hJs () m ⟨⟨rfl, fun h => by omega⟩⟩
                            · intro _Js _hJs
                              sym =>
                               fsteps_nogrp
                               · ftactic =>
                                have hNe : qcsgCellKept cells s.cellCw ≠
                                 qcsgCellKept cells s.cellCcw := fun h =>
                                 hc <| by rw [hKcwEq, hKccwEq] at h; rw [h]
                                exact ⟨⟨rfl, by rw [ite_eq_left hNe]; rfl⟩⟩
                               · ftactic =>
                                have hEq : qcsgCellKept cells s.cellCw =
                                 qcsgCellKept cells s.cellCcw := by
                                 rw [hKcwEq, hKccwEq]
                                 exact (bv64_ofNat_eq_iff_qc hKcw64 hKccw64).mp hc
                                exact ⟨⟨rfl, by rw [ite_eq_right (fun h => h hEq)]; rfl⟩⟩
                        · intro _Js _hJs
                          sym =>
                           fsteps_nogrp
                           · ftactic =>
                            have hO0 : s.orientBit = 0 :=
                             (bv64_ofNat_eq_iff_qc hOri64 (b := 0) (by decide)).mp (by assumption)
                            exact failR.val fun h => hc <| by
                             rw [(((h.2.2.2.2.2.2.2.2.2.2.1 k.toNat
                              hkLt).2.2.2.2.2.2.2.1 hFidLt).1 hO0).1]
                           · ftactic =>
                            have hO0 : s.orientBit = 0 :=
                             (bv64_ofNat_eq_iff_qc hOri64 (b := 0) (by decide)).mp (by assumption)
                            exact failR.val fun h => hc <| by
                             rw [(((h.2.2.2.2.2.2.2.2.2.2.1 k.toNat
                              hkLt).2.2.2.2.2.2.2.1 hFidLt).1 hO0).2]
                           · ftactic =>
                            exact ⟨⟨rfl, fun _ => ⟨(bv64_ofNat_eq_iff_qc hCcw64 hFp64).mp
                              (by assumption),
                              (bv64_ofNat_eq_iff_qc hCw64 hFn64).mp hc⟩,
                             fun h => by
                              have hO0 := (bv64_ofNat_eq_iff_qc hOri64 (b := 0)
                               (by decide)).mp (by assumption)
                              dsimp only [s] at h; omega⟩⟩
                           · ftactic =>
                            have hO1 := qcsg_ori1_of_ne0 (by omega) (by assumption)
                            exact failR.val fun h => hc <| by
                             rw [(((h.2.2.2.2.2.2.2.2.2.2.1 k.toNat
                              hkLt).2.2.2.2.2.2.2.1 hFidLt).2.1 hO1).1]
                           · ftactic =>
                            have hO1 := qcsg_ori1_of_ne0 (by omega) (by assumption)
                            exact failR.val fun h => hc <| by
                             rw [(((h.2.2.2.2.2.2.2.2.2.2.1 k.toNat
                              hkLt).2.2.2.2.2.2.2.1 hFidLt).2.1 hO1).2]
                           · ftactic =>
                            have hO1 := qcsg_ori1_of_ne0 (by omega) (by assumption)
                            exact ⟨⟨rfl, fun h => by omega,
                             fun _ => ⟨(bv64_ofNat_eq_iff_qc hCw64 hFp64).mp (by assumption),
                              (bv64_ofNat_eq_iff_qc hCcw64 hFn64).mp hc⟩⟩⟩
                 · ftactic =>
                  have hkEq : k.toNat = slice.length := by omega
                  rw [hkEq, List.take_length] at hBndEq
                  rw [hkEq] at hStEq
                  have hLastRo := hSecArr.val.2 (slice.length - 1) (by omega)
                  have hLastAddr : secPtr + (sfBv + degBv - (1 : BitVec 64)) * (64 : BitVec 64) =
                   base + BitVec.ofNat 64 (64 * (slice.length - 1)) := by
                   rw [qcsg_bv64_slice_sub1_idx64 (by omega : 0 < degBv.toNat), hDeg]
                  rw [← hLastAddr] at hLastRo
                  have h0Ro := hSecArr.val.2 0 (by omega)
                  simp only [Nat.mul_zero, BitVec.add_zero] at h0Ro
                  rw [← bv64_mul64_qc secPtr sfBv] at h0Ro
                  rcases hLastRo with ⟨_, _, _, hLCcw64, _, _, _, _, _, _, _, lLCcw, _, _, _, _⟩
                  rcases h0Ro with ⟨_, _, h0Cw64, _, _, _, _, _, _, _, l0Cw, _, _, _, _, _⟩
                  have mkRing : (BitVec.ofNat 64 (slice[slice.length - 1]'(by omega)).cellCcw =
                   BitVec.ofNat 64 (slice[0]'(by omega)).cellCw) →
                   QcsgDecomposeRingInputOk brId sfBv.toNat nCells nFaces slice cells
                    patches := fun hW =>
                   ⟨hDeg2, hDegMax, hSfLe, hCLo, hCHi, hNCEq.symm, hFLo, hFHi,
                    hNFEq.symm, hCAll.val,
                    fun i hi => by
                     have hP := hPrev i hi (by omega)
                     exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1,
                      hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1,
                      fun hkn => hP.2.2.2.2.2.2.2.2 hkn (by omega)⟩,
                    fun _ _ => (bv64_ofNat_eq_iff_qc hLCcw64 h0Cw64).mp hW⟩
                  sym =>
                   ql lLCcw; ql l0Cw
                   ftactic => clear lLCcw l0Cw
                   fsteps_nogrp
                   · ftactic =>
                    exact failR.val fun h => hc <| by
                     rw [h.2.2.2.2.2.2.2.2.2.2.2 (by omega) (by omega)]
                   · ftactic =>
                    have hRing := mkRing (by assumption)
                    have hEven := qcsg_produced_branch_parity_even hRing
                    have hBndEven : bnd.toNat % 2 = 0 := by rw [hBndEq]; exact hEven
                    exfalso; apply hc
                    exact (qcsg_bv64_and1_eq0_iff_w bnd).mpr hBndEven
                   · ftactic =>
                    have hRing := mkRing (by assumption)
                    have hPairLen := (qcsg_cellular_pairing_watertight hRing).1
                    have := Nat.mod_eq_of_lt hCap64
                    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hc
                    exact capR.val ⟨hRing, by omega⟩
                   · ftactic =>
                    have hRing := mkRing (by assumption)
                    have hPairLen := (qcsg_cellular_pairing_watertight hRing).1
                    have hLeCap : (qcsgPairBoundarySectors brId sfBv.toNat slice
                     cells).length ≤ cap := by
                     have := Nat.mod_eq_of_lt hCap64
                     simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hc
                     omega
                    have hStLe := qcsgFindFirstEnter_le slice cells slice.length
                    have hNe90 : st ≠ 16390#64 := fun h => by
                     have := congrArg BitVec.toNat h; simp [hStEq] at this; omega
                    have hNe89 : st ≠ 16389#64 := fun h => by
                     have := congrArg BitVec.toNat h; simp [hStEq] at this; omega
                    have hStBv : st = BitVec.ofNat 64
                     (qcsgFindFirstEnter slice cells slice.length) := by
                     rw [← hStEq]; exact (qcsg_bv64_ofNat_toNat_eq_w st).symm
                    exact hQ.val st ⟨fun h => absurd h hNe90, fun hN => absurd hRing hN⟩
                     ⟨fun h => absurd h hNe89, fun ⟨_, hgt⟩ => by omega⟩
                     (fun _ => ⟨hRing, hLeCap, hStBv⟩)

#assert_std3 brep_qcsg_decomp_check_ring_wp

private theorem qcsgFindFirstEnter_spec_w (slice : List QcsgSectorModel)
  (cells : List QcsgCellModel) (m : Nat) (hm : m ≤ slice.length) :
  let st := qcsgFindFirstEnter slice cells m
  (st < m ∧ ∃ hst : st < slice.length, qcsgCellKept cells (slice[st]'hst).cellCw = 0 ∧
    qcsgCellKept cells (slice[st]'hst).cellCcw = 1) ∨
  (st = slice.length ∧ ∀ (k : Nat) (hk : k < m),
    ¬ (qcsgCellKept cells (slice[k]'(by omega)).cellCw = 0 ∧
      qcsgCellKept cells (slice[k]'(by omega)).cellCcw = 1)) := by
  induction m with
  | zero => exact Or.inr ⟨rfl, fun _ hk => by omega⟩
  | succ m' ih =>
    dsimp only [qcsgFindFirstEnter]; rcases ih (by omega) with ⟨hLt, hst, h0, h1⟩ | ⟨hEq, hNone⟩
    · have hLt' : qcsgFindFirstEnter slice cells m' < slice.length := by omega
      rw [ite_eq_left hLt']; exact Or.inl ⟨by omega, hst, h0, h1⟩
    · have hm' : m' < slice.length := by omega
      have hNotLt : ¬ qcsgFindFirstEnter slice cells m' < slice.length := by omega
      rw [ite_eq_right hNotLt, List.getElem?_eq_getElem hm']
      by_cases hE : qcsgCellKept cells (slice[m']'hm').cellCw = 0 ∧
        qcsgCellKept cells (slice[m']'hm').cellCcw = 1
      · dsimp only; rw [ite_eq_left hE]; exact Or.inl ⟨by omega, hm', hE.1, hE.2⟩
      · dsimp only; rw [ite_eq_right hE]
        exact Or.inr ⟨rfl, fun k hk => if hkm : k = m' then hkm ▸ hE else hNone k (by omega)⟩

/-- 11. FrameCalc V2.10 WP proof for `brep_qcsg_decompose_cellular_shells`. -/
public theorem brep_qcsg_decompose_cellular_shells_wp (Γ : Env)
  (hRingChk : Γ.Has "brep_qcsg_decomp_check_ring" brepQcsgDecompCheckRingSpec) :
  ∀ xs m Q X, brepQcsgDecomposeCellularShellsSpec xs m Q X →
    Func.wp Γ brep_qcsg_decompose_cellular_shells.body xs m Q X := by
  dsimp [brep_qcsg_decompose_cellular_shells]
  rintro ⟨secPtr, sfBv, degBv, cPtr, pPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨slice, cells, patches, pairsPtr, cap, initCnt, brId, nCells, nFaces, initBnd, pad, R,
      hDeg, hRg, hCap58, hNCEq, hNFEq, hm, hRoR, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  let base := secPtr + BitVec.ofNat 64 (64 * sfBv.toNat)
  have hSecArr : QcsgSectorRoArrayAt base slice m :=
    qcsgSectorRoArrayAt_frame (P := QcsgTwinPairSlots pairsPtr cap ⋆
      QcsgTwinBufAt outPtr pairsPtr cap initCnt brId nCells nFaces initBnd pad) hm
      (fun mR hR => (hRoR mR hR).1)
  have hCellArr : QcsgCellRoArrayAt cPtr cells m :=
    qcsgCellRoArrayAt_frame (P := QcsgTwinPairSlots pairsPtr cap ⋆
      QcsgTwinBufAt outPtr pairsPtr cap initCnt brId nCells nFaces initBnd pad) hm
      (fun mR hR => (hRoR mR hR).2.1)
  have hPatchArr : QcsgFacePatchRoArrayAt pPtr patches m :=
    qcsgFacePatchRoArrayAt_frame (P := QcsgTwinPairSlots pairsPtr cap ⋆
      QcsgTwinBufAt outPtr pairsPtr cap initCnt brId nCells nFaces initBnd pad) hm
      (fun mR hR => (hRoR mR hR).2.2)
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  unfold Func.wp brep_qcsg_decompose_cellular_shells_body
  apply wp_call_of_spec; apply hRingChk
  dsimp only [vals, Arg.val, brepQcsgDecompCheckRingSpec]
  refine ⟨slice, cells, patches, pairsPtr, cap, initCnt, brId, nCells, nFaces, initBnd, pad,
    QcsgTwinPairSlots pairsPtr cap ⋆ R, hDeg, hRg, hCap58, hNCEq, hNFEq, fperm% hm,
    hSecArr, hCellArr, hPatchArr, ?_⟩
  intro st hIff90 hIff89 hOkSt
  clear hSecArr hCellArr hPatchArr
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNotOk := hIff90.mp hc
      exact qcsg_fail6_cap_post (fun h => hNotOk h.1) (fun h => hNotOk h.1) hQ
    · ftactic =>
      have ⟨hRing, hGt⟩ := hIff89.mp hc
      exact qcsg_fail5_cap_post (fun h => by omega) ⟨hRing, hGt⟩ hQ
    · ftactic =>
      have ⟨hRing, hLeCap, hStBv⟩ := hOkSt ⟨by assumption, by assumption⟩
      have hStEq : st.toNat = qcsgFindFirstEnter slice cells slice.length := by
        have hLe := qcsgFindFirstEnter_le slice cells slice.length
        have hDegMax := hRing.2.1; unfold qcsgMaxSectors at hDegMax
        rw [hStBv, bv64_ofNat_toNat_qc (by omega)]
      have hWater := qcsg_cellular_pairing_watertight hRing
      have hPairLen := hWater.1
      have hStDeg : qcsgFindFirstEnter slice cells slice.length = slice.length := by
        have hn := congrArg BitVec.toNat hc; rw [hStEq, hDeg] at hn; exact hn
      have hPairsNil : qcsgPairBoundarySectors brId sfBv.toNat slice cells = [] := by
        unfold qcsgPairBoundarySectors; simp [hStDeg]
      have hBnd0 : qcsgSliceBndCount slice cells = 0 := by
        rw [hPairsNil] at hPairLen; simp at hPairLen; omega
      obtain ⟨ok2, ok6, hmFin⟩ := qcsgTwinBufAt_store (cnt' := 0) (nB' := 0)
        (by decide) (by decide) (fperm% hm : (QcsgTwinBufAt outPtr pairsPtr cap initCnt
          brId nCells nFaces initBnd pad ⋆ _) m)
      sym =>
        qs ok2; qs ok6
        fsteps_nogrp; ftactic =>
          refine hQ.val 1#64 _ (Or.inl rfl) ⟨fun _ => ⟨hRing, hLeCap⟩, fun _ => rfl⟩
            ⟨fun h => absurd h (by decide), fun ⟨_, hgt⟩ => by omega⟩ (fun _ => ?_)
            (fun h => absurd h (by decide))
          rw [hPairsNil, hBnd0]
          simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero,
            QcsgTwinPairArrayAt]
          exact fperm% hmFin
    · ftactic =>
      have ⟨hRing, hLeCap, hStBv⟩ := hOkSt ⟨by assumption, by assumption⟩
      have hStEq : st.toNat = qcsgFindFirstEnter slice cells slice.length := by
        have hLe := qcsgFindFirstEnter_le slice cells slice.length
        have hDegMax := hRing.2.1; unfold qcsgMaxSectors at hDegMax
        rw [hStBv, bv64_ofNat_toNat_qc (by omega)]
      have hWater := qcsg_cellular_pairing_watertight hRing
      have hPairLen := hWater.1
      have hDeg2 := hRing.1; have hDegMax := hRing.2.1; unfold qcsgMaxSectors at hDegMax
      have hCAll := hRing.2.2.2.2.2.2.2.2.2.1
      have hSecAll := hRing.2.2.2.2.2.2.2.2.2.2.1
      have hWrap := hRing.2.2.2.2.2.2.2.2.2.2.2 (by omega) (by omega)
      have hStLt : qcsgFindFirstEnter slice cells slice.length < slice.length := by
        have hLe := qcsgFindFirstEnter_le slice cells slice.length
        have hNe : qcsgFindFirstEnter slice cells slice.length ≠ slice.length := fun h =>
          hc (BitVec.eq_of_toNat_eq (by rw [hStEq, hDeg]; exact h))
        omega
      have hPairsEq : qcsgPairBoundarySectors brId sfBv.toNat slice cells =
        qcsgPairWalkAux brId sfBv.toNat slice cells st.toNat 0 0 0 slice.length := by
        unfold qcsgPairBoundarySectors; rw [← hStEq] at hStLt ⊢
        simp only [hStLt, ↓reduceIte]
      have hSt0 : ∀ hc : st.toNat < slice.length,
        qcsgCellKept cells (slice[st.toNat]'hc).cellCw = 0 := fun _ => by
        rcases qcsgFindFirstEnter_spec_w slice cells slice.length (Nat.le_refl _) with
          ⟨_, _, h0, _⟩ | ⟨hEq, _⟩
        · simpa only [← hStEq] using h0
        · omega
      have hKeptEq : ∀ (idx : Nat) (hidx : idx < cells.length),
        qcsgCellKept cells idx = (cells[idx]'hidx).kept := fun idx hidx => by
        unfold qcsgCellKept; rw [List.getElem?_eq_getElem hidx]
      have hBit : ∀ (k : Nat) (hk : k < slice.length),
        qcsgCellKept cells (slice[k]'hk).cellCw ≤ 1 ∧
        qcsgCellKept cells (slice[k]'hk).cellCcw ≤ 1 := fun k hk => by
        have hs := hSecAll k hk
        exact ⟨by rw [hKeptEq _ (by omega)]; exact hCAll _ (by omega),
          by rw [hKeptEq _ (by omega)]; exact hCAll _ (by omega)⟩
      obtain ⟨_, hBr64, _, _, lPairs, _, lBr, _, _⟩ := qcsgTwinBufAt_loads (fperm% hm :
        (QcsgTwinBufAt outPtr pairsPtr cap initCnt brId nCells nFaces initBnd pad ⋆ _) m)
      sym =>
        ql lBr; ql lPairs
        ftactic => clear lBr lPairs
        fsteps_nogrp; ftactic =>
          floop_inv (inv := fun (cur, step, inW, oSec, oCell, w, ()) ml =>
             step.toNat ≤ slice.length ∧ cur.toNat < slice.length ∧ inW.toNat ≤ 1 ∧
             (∀ hc : cur.toNat < slice.length,
              qcsgCellKept cells (slice[cur.toNat]'hc).cellCw = inW.toNat) ∧
             ∃ pref : List QcsgTwinPairModel, w.toNat = pref.length ∧
              pref ++ qcsgPairWalkAux brId sfBv.toNat slice cells cur.toNat inW.toNat
               oSec.toNat oCell.toNat (slice.length - step.toNat) =
               qcsgPairBoundarySectors brId sfBv.toNat slice cells ∧
              (QcsgTwinPairArrayAt pairsPtr pref ⋆
               QcsgTwinPairSlots (pairsPtr + BitVec.ofNat 64 (32 * pref.length))
                (cap - pref.length) ⋆
               QcsgTwinBufAt outPtr pairsPtr cap initCnt brId nCells nFaces initBnd pad
               ⋆ R) ml)
            (μ := fun (_, step, _, _, _, _, ()) => slice.length - step.toNat)
          · fjump
            refine ⟨by rw [h0N]; exact Nat.zero_le _, by omega, by rw [h0N]; decide, hSt0,
             [], by rw [h0N]; rfl, by simp [hPairsEq], ?_⟩
            simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero,
             QcsgTwinPairArrayAt]
            exact fperm% hm
          · rename_i ml _ih hStepLe hCurLt hInLe hCwIn pref hwEq hWalkEq hmL
            have hSecL := qcsgSectorRoArrayAt_frame hmL (fun mR hR => (hRoR mR hR).1)
            have hCellL := qcsgCellRoArrayAt_frame hmL (fun mR hR => (hRoR mR hR).2.1)
            sym =>
             fsteps_nogrp
             · ftactic =>
              have hStepLt : step.toNat < slice.length := by omega
              let s := slice[cur.toNat]'hCurLt
              have hSRo := hSecL.2 cur.toNat hCurLt
              rw [← qcsg_bv64_slice_idx64 secPtr sfBv cur] at hSRo
              rcases hSRo with ⟨_, _, hCw64, hCcw64, _, _, _, _, _, _, lCw, lCcw, _, _, _, _⟩
              have hSCwLt : s.cellCw < cells.length := by
               dsimp only [s]; have := (hSecAll cur.toNat hCurLt).2.2.1; omega
              have hSCcwLt : s.cellCcw < cells.length := by
               dsimp only [s]; have := (hSecAll cur.toNat hCurLt).2.2.2.1; omega
              rcases qcsgCellRoArrayAt_ofNat_bv hCellL hCw64 hSCwLt with
               ⟨_, _, _, hKcw64, _, _, _, _, _, _, _, lKcw, _, _, _, _⟩
              rcases qcsgCellRoArrayAt_ofNat_bv hCellL hCcw64 hSCcwLt with
               ⟨_, _, _, hKccw64, _, _, _, _, _, _, _, lKccw, _, _, _, _⟩
              clear hSecL hCellL
              have hKcwEq := hKeptEq s.cellCw hSCwLt
              have hKccwEq := hKeptEq s.cellCcw hSCcwLt
              let nextCur := if cur.toNat + 1 = slice.length then 0 else cur.toNat + 1
              have hNxtLt : nextCur < slice.length := by dsimp only [nextCur]; split <;> omega
              have hLinkCur : s.cellCcw = (slice[nextCur]'hNxtLt).cellCw := by
               dsimp only [nextCur]
               by_cases hE : cur.toNat + 1 = slice.length
               · simp only [hE, ↓reduceIte]
                 have hEq : cur.toNat = slice.length - 1 := by omega
                 simpa only [s, hEq] using hWrap
               · simp only [hE, ↓reduceIte]
                 exact ((hSecAll cur.toNat hCurLt).2.2.2.2.2.2.2.2 (by omega)).2
              let Pstep : Tup Val [i64, i64, i64, i64] → Mem 64 → Prop :=
               fun (inWN, osN, ocN, wN, _) m2 => inWN.toNat ≤ 1 ∧
                qcsgCellKept cells (slice[nextCur]'hNxtLt).cellCw = inWN.toNat ∧
                ∃ prefN : List QcsgTwinPairModel, wN.toNat = prefN.length ∧
                 prefN ++ qcsgPairWalkAux brId sfBv.toNat slice cells nextCur
                  inWN.toNat osN.toNat ocN.toNat
                  (slice.length - (step.toNat + 1)) =
                  qcsgPairBoundarySectors brId sfBv.toNat slice cells ∧
                 (QcsgTwinPairArrayAt pairsPtr prefN ⋆
                  QcsgTwinPairSlots (pairsPtr + BitVec.ofNat 64 (32 * prefN.length))
                   (cap - prefN.length) ⋆
                  QcsgTwinBufAt outPtr pairsPtr cap initCnt brId nCells nFaces initBnd pad ⋆ R) m2
              sym =>
               ql lCw; ql lCcw; ql lKcw; ql lKccw
               ftactic => clear lCw lCcw lKcw lKccw
               fsteps_nogrp; ftactic =>
                apply wp_join_group (ts := [i64, i64, i64, i64])
                 (P := fun xs m2 => QcHoldQ (Pstep xs m2))
                · rintro _Js ⟨inWN, osN, ocN, wN, ⟨⟩⟩ m2 ⟨⟨hInN, hCwN, prefN, hwN, hWN, hm2⟩⟩
                  have hCur1 := bv64_add1_toNat_qc (x := cur) (by omega)
                  have hStep1 := bv64_add1_toNat_qc (x := step) (by omega)
                  sym =>
                   fsteps
                   · ftactic =>
                    change slice.length - (step + (1 : BitVec 64)).toNat <
                     slice.length - step.toNat; omega
                   · ftactic =>
                    have hCE : cur.toNat + 1 = slice.length := by
                     have hn := congrArg BitVec.toNat hc
                     rw [hCur1, hDeg] at hn; exact hn
                    have hN0 : nextCur = 0 := by simp [nextCur, hCE]
                    rw [hN0] at hWN; rw [← hStep1] at hWN
                    refine ⟨by omega, by omega, hInN, fun _ => ?_, prefN, hwN, hWN, hm2⟩
                    simpa only [hN0, h0N] using hCwN
                   · ftactic =>
                    change slice.length - (step + (1 : BitVec 64)).toNat <
                     slice.length - step.toNat; omega
                   · ftactic =>
                    have hCNe : cur.toNat + 1 ≠ slice.length := fun h =>
                     hc (BitVec.eq_of_toNat_eq (by rw [hCur1, hDeg]; exact h))
                    have hN1 : nextCur = (cur + (1 : BitVec 64)).toNat := by
                     simp only [nextCur, hCNe, ↓reduceIte, hCur1]
                    rw [hN1] at hWN; rw [← hStep1] at hWN
                    refine ⟨by omega, by omega, hInN, fun _ => ?_, prefN, hwN, hWN, hm2⟩
                    simpa only [hN1] using hCwN
                · intro _Js _hJs
                  have hRemS : slice.length - step.toNat =
                   (slice.length - (step.toNat + 1)) + 1 := by omega
                  rw [hRemS, qcsgPairWalkAux, List.getElem?_eq_getElem hCurLt] at hWalkEq
                  dsimp only at hWalkEq
                  have hCwInC := hCwIn hCurLt
                  apply wp_join_group (ts := []) (P := fun _ m' => QcHoldQ (m' = ml ∧
                    ¬ (qcsgCellKept cells s.cellCw = 0 ∧ qcsgCellKept cells s.cellCcw = 1)))
                  · rintro _Jelse ⟨⟩ m' ⟨⟨hm', hNot01⟩⟩; subst m'
                    apply wp_join_group (ts := [i64, i64])
                     (P := fun (inWN, wN, _) m2 => QcHoldQ (Pstep (inWN, oSec, oCell, wN, ()) m2))
                    · rintro _Jiw ⟨inWN, wN, ⟨⟩⟩ m2 ⟨hP⟩
                      dsimp only [Blocks.get, Prod.fst, Prod.snd]
                      exact _hJs (inWN, oSec, oCell, wN, ()) m2 ⟨hP⟩
                    · intro _Jiw _hJiw
                      dsimp only [Prod.fst, Prod.snd]
                      apply qcsg_wp_eq_vc_jnz
                      · intro hKcw1B
                        have h1 : qcsgCellKept cells s.cellCw = 1 := by
                         rw [hKcwEq]; exact (bv64_ofNat_eq_iff_qc hKcw64 (b := 1)
                          (by decide)).mp hKcw1B
                        apply qcsg_wp_eq_vc_jnz
                        · intro hKccw0B
                          have h0 : qcsgCellKept cells s.cellCcw = 0 := by
                           rw [hKccwEq]; exact (bv64_ofNat_eq_iff_qc hKccw64 (b := 0)
                            (by decide)).mp hKccw0B
                          rw [ite_eq_right hNot01, ite_eq_left ⟨h1, h0⟩] at hWalkEq
                          let pr : QcsgTwinPairModel :=
                           ⟨brId, oSec.toNat, sfBv.toNat + cur.toNat, oCell.toNat⟩
                          have hLenP : pref.length + 1 ≤ cap := by
                           have hl := congrArg List.length hWalkEq; simp at hl; omega
                          let remS := cap - pref.length - 1
                          have hRemS2 : cap - pref.length = remS + 1 := by omega
                          have hAddrW : pairsPtr + w * (32 : BitVec 64) =
                           pairsPtr + BitVec.ofNat 64 (32 * pref.length) := by
                           rw [← hwEq]; exact bv64_mul32_w pairsPtr w
                          have hmSl : (QcsgTwinPairSlots (pairsPtr + w * (32 : BitVec 64))
                           (remS + 1) ⋆ (QcsgTwinPairArrayAt pairsPtr pref ⋆
                            QcsgTwinBufAt outPtr pairsPtr cap initCnt brId nCells
                             nFaces initBnd pad ⋆ R)) ml := by
                           rw [hAddrW, ← hRemS2]; exact fperm% hmL
                          obtain ⟨ts0, ts1, ts2, ts3, hmT⟩ :=
                           qcsgTwinPairSlot_store pr hBr64 oSec.isLt
                            (by dsimp only [pr]; omega) oCell.isLt hmSl
                          have hOsBv : BitVec.ofNat 64 pr.secA = oSec :=
                           qcsg_bv64_ofNat_toNat_eq_w oSec
                          have hOcBv : BitVec.ofNat 64 pr.sharedCell = oCell :=
                           qcsg_bv64_ofNat_toNat_eq_w oCell
                          have hIdxBv : BitVec.ofNat 64 pr.secB = sfBv + cur := by
                           apply BitVec.eq_of_toNat_eq
                           rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                          apply qcsg_wp_mul_vc_w; apply qcsg_wp_add_vv_w; apply wp_store64_qc ts0
                          apply qcsg_wp_mul_vc_w; apply qcsg_wp_add_vv_w; apply wp_add_vc
                          apply wp_store64_qc_eq hOsBv.symm ts1
                          apply qcsg_wp_mul_vc_w; apply qcsg_wp_add_vv_w; apply wp_add_vc
                          apply wp_store64_qc_eq hIdxBv.symm ts2
                          apply qcsg_wp_mul_vc_w; apply qcsg_wp_add_vv_w; apply wp_add_vc
                          apply wp_store64_qc_eq hOcBv.symm ts3
                          apply wp_add_vc
                          apply _hJiw ((0 : BitVec 64), w + (1 : BitVec 64), ()) _
                          have hNxtCw0 : qcsgCellKept cells (slice[nextCur]'hNxtLt).cellCw = 0 := by
                           rw [← hLinkCur]; exact h0
                          have hIrrel := qcsgPairWalkAux_irrel_zero (brId := brId)
                           (sf := sfBv.toNat) hBit
                           (fun k hk => ((hSecAll k (by omega)).2.2.2.2.2.2.2.2 hk).2)
                           (fun _ _ => hWrap) (slice.length - (step.toNat + 1)) nextCur
                           oSec.toNat oCell.toNat 0 0 hNxtLt hNxtCw0
                          have hw1 := bv64_add1_toNat_qc (x := w) (by omega)
                          refine ⟨⟨by decide, hNxtCw0, pref ++ [pr],
                           by rw [List.length_append, List.length_cons, List.length_nil, hw1, hwEq],
                           by rw [h0N, hIrrel, List.append_assoc, List.cons_append,
                            List.nil_append]; exact hWalkEq, ?_⟩⟩
                          rw [List.length_append, List.length_cons, List.length_nil,
                           qcsgTwinPairArrayAt_eq_gen, qcsg_genArrAt_append, QcsgGenArrAt]
                          have hAdd32 : pairsPtr + BitVec.ofNat 64 (32 * pref.length) +
                           32#64 = pairsPtr + BitVec.ofNat 64 (32 * (pref.length + 1)) := by
                           rw [BitVec.add_assoc]; congr 1
                           apply BitVec.eq_of_toNat_eq; c0_grind
                          have hRemEq2 : cap - (pref.length + 1) = remS := by omega
                          rw [hRemEq2, ← hAdd32]
                          simp only [show (32#64 : BitVec 64).toNat = 32 from rfl,
                           ← qcsgTwinPairArrayAt_eq_gen]
                          have hP1 : QcsgTwinPairAt (pairsPtr + BitVec.ofNat 64
                           (32 * pref.length)) pr = QcsgTwinPairAt
                           (pairsPtr + w * (32 : BitVec 64)) pr := by rw [hAddrW]
                          have hP2 : QcsgTwinPairSlots (pairsPtr + BitVec.ofNat 64
                           (32 * pref.length) + 32#64) remS = QcsgTwinPairSlots
                           (pairsPtr + w * (32 : BitVec 64) + 32#64) remS := by
                           rw [hAddrW]
                          rw [hP1, hP2]; exact fperm% [QcsgTwinPairArrayAt] hmT
                        · intro hKccwNe0B
                          have hNot10 : ¬ (qcsgCellKept cells s.cellCw = 1 ∧
                           qcsgCellKept cells s.cellCcw = 0) := by
                           rintro ⟨_, h0⟩; apply hKccwNe0B; rw [← hKccwEq, h0]; rfl
                          rw [ite_eq_right hNot01, ite_eq_right hNot10] at hWalkEq
                          have hCcw1 : qcsgCellKept cells s.cellCcw = 1 := by
                           dsimp only [s] at h1 hNot10 ⊢
                           have := (hBit cur.toNat hCurLt).2; omega
                          exact _hJiw (inW, w, ()) ml ⟨⟨hInLe,
                           by rw [← hLinkCur, hCcw1, ← hCwInC, h1],
                            pref, hwEq, hWalkEq, hmL⟩⟩
                      · intro hKcwNe1B
                        have hNot10 : ¬ (qcsgCellKept cells s.cellCw = 1 ∧
                         qcsgCellKept cells s.cellCcw = 0) := by
                         rintro ⟨h1, _⟩; apply hKcwNe1B; rw [← hKcwEq, h1]; rfl
                        have hCwNe1 : qcsgCellKept cells s.cellCw ≠ 1 := fun h =>
                         hKcwNe1B (by rw [← hKcwEq, h]; rfl)
                        have hCw0 : qcsgCellKept cells s.cellCw = 0 := by
                         dsimp only [s] at hCwNe1 ⊢
                         have := (hBit cur.toNat hCurLt).1; omega
                        have hCcw0 : qcsgCellKept cells s.cellCcw = 0 := by
                         dsimp only [s] at hCw0 hNot01 ⊢
                         have := (hBit cur.toNat hCurLt).2; omega
                        rw [ite_eq_right hNot01, ite_eq_right hNot10] at hWalkEq
                        exact _hJiw (inW, w, ()) ml ⟨⟨hInLe,
                         by rw [← hLinkCur, hCcw0, ← hCwInC, hCw0],
                          pref, hwEq, hWalkEq, hmL⟩⟩
                  · intro _Jelse _hJelse
                    dsimp only [Prod.fst, Prod.snd]
                    apply qcsg_wp_eq_vc_jnz
                    · intro hKcw0B
                      have h0 : qcsgCellKept cells s.cellCw = 0 := by
                       rw [hKcwEq]
                       exact (bv64_ofNat_eq_iff_qc hKcw64 (b := 0) (by decide)).mp hKcw0B
                      apply qcsg_wp_eq_vc_jnz
                      · intro hKccw1B
                        have h1 : qcsgCellKept cells s.cellCcw = 1 := by
                         rw [hKccwEq]; exact (bv64_ofNat_eq_iff_qc hKccw64 (b := 1)
                          (by decide)).mp hKccw1B
                        rw [ite_eq_left ⟨h0, h1⟩] at hWalkEq
                        have hIdxN : (sfBv + cur).toNat = sfBv.toNat + cur.toNat := by
                         rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                        exact _hJs (1#64, sfBv + cur, BitVec.ofNat 64 s.cellCcw, w, ()) ml
                         ⟨⟨by decide, by rw [← hLinkCur]; exact h1, pref, hwEq,
                          by rw [show (1#64).toNat = 1 from rfl, hIdxN,
                           bv64_ofNat_toNat_qc hCcw64]; exact hWalkEq, hmL⟩⟩
                      · intro hKccwNe1B
                        exact _hJelse () ml
                         ⟨⟨rfl, by rintro ⟨_, h1⟩; apply hKccwNe1B; rw [← hKccwEq, h1]; rfl⟩⟩
                    · intro hKcwNe0B
                      exact _hJelse () ml
                       ⟨⟨rfl, by rintro ⟨h0, _⟩; apply hKcwNe0B; rw [← hKcwEq, h0]; rfl⟩⟩
             · ftactic =>
              have hStepEq : step.toNat = slice.length := by omega
              rw [hStepEq, Nat.sub_self, qcsgPairWalkAux, List.append_nil] at hWalkEq
              have hBndLe : qcsgSliceBndCount slice cells ≤ slice.length :=
               qcsgSliceBndCount_le_len slice cells
              have hPrefLen : pref.length =
               (qcsgPairBoundarySectors brId sfBv.toNat slice cells).length := by
               rw [hWalkEq]
              obtain ⟨ok2, ok6, hmFin⟩ := qcsgTwinBufAt_store (cnt' := pref.length)
               (nB' := qcsgSliceBndCount slice cells) (by omega) (by omega)
               (fperm% hmL : (QcsgTwinBufAt outPtr pairsPtr cap initCnt brId nCells
                nFaces initBnd pad ⋆ _) ml)
              have hwB : w = BitVec.ofNat 64 pref.length := by
               rw [← hwEq]; exact (qcsg_bv64_ofNat_toNat_eq_w w).symm
              have hbB : w + w = BitVec.ofNat 64 (qcsgSliceBndCount slice cells) := by
               apply BitVec.eq_of_toNat_eq
               rw [BitVec.toNat_add, BitVec.toNat_ofNat, hwEq,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              dsimp only [Prod.fst, Prod.snd]
              repeat (
               first
               | apply wp_add_vc
               | apply qcsg_wp_add_vv_w
               | apply wp_store64_qc_eq hwB ok2
               | apply wp_store64_qc_eq hbB ok6)
              have hMemEq : storeMem (storeMem ml i64 (outPtr + 16#64)
               (BitVec.ofNat 64 pref.length)) i64 (outPtr + 48#64)
               (BitVec.ofNat 64 (qcsgSliceBndCount slice cells)) =
               storeMem (storeMem ml i64 (outPtr + 16#64)
                (BitVec.ofNat 64 (qcsgPairBoundarySectors brId sfBv.toNat slice
                 cells).length)) i64 (outPtr + 48#64)
                (BitVec.ofNat 64 (qcsgSliceBndCount slice cells)) := by
               rw [hWalkEq]
              rw [hWalkEq] at hmFin
              exact hQ.val 1#64 _ (Or.inl rfl) ⟨fun _ => ⟨hRing, hLeCap⟩, fun _ => rfl⟩
               ⟨fun h => absurd h (by decide), fun ⟨_, hgt⟩ => by omega⟩
               (fun _ => by rw [hMemEq]; exact fperm% hmFin)
               (fun h => absurd h (by decide))

#assert_std3 brep_qcsg_decompose_cellular_shells_wp

/-- 12. FrameCalc V2.10 WP proof for `brep_qcsg_verify_branch_ring`. -/
public theorem brep_qcsg_verify_branch_ring_wp (Γ : Env)
  (hSecChk : Γ.Has "brep_qcsg_check_sec_entry" brepQcsgCheckSecEntrySpec)
  (hAdj : Γ.Has "brep_qcsg_check_ring_adj" brepQcsgCheckRingAdjSpec) :
  ∀ xs m Q X, brepQcsgVerifyBranchRingSpec xs m Q X →
    Func.wp Γ brep_qcsg_verify_branch_ring.body xs m Q X := by
  dsimp [brep_qcsg_verify_branch_ring]
  rintro ⟨brPtr, secPtr, nSecBv, pPtr, nFBv, nCBv, ⟨⟩⟩ m Q X
    ⟨br, sectors, patches, hBrRo, hSecArr, hNSec, hPatchArr, hNF, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hSecArrQ : QcHoldQ _ := ⟨hSecArr⟩; clear hSecArr
  have hPatchArrQ : QcHoldQ _ := ⟨hPatchArr⟩; clear hPatchArr
  rcases hBrRo with ⟨hBid64, hSa64, hSb64, hSf64, hSd64, _, _, _,
    lBid, lSa, lSb, lSf, lSd, _, _, _⟩
  have hSfN := bv64_ofNat_toNat_qc hSf64; have hSdN := bv64_ofNat_toNat_qc hSd64
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl; have h4N : (4096 : BitVec 64).toNat = 4096 := rfl
  have h16N : (16384 : BitVec 64).toNat = 16384 := rfl
  have fail6 : QcHoldQ (¬ QcsgBranchRingProducedOk br sectors patches nCBv.toNat →
    Q (6#64, ()) m) := ⟨fun hN => hQ.val 6#64 (Or.inr rfl) (fail6_iff_qc hN)⟩
  let parSum : Nat → Nat := fun n =>
    (List.range n).foldl (fun acc k =>
      match sectors[br.sectorFirst + k]? with
      | none => acc
      | some s => match patches[s.faceId]? with | none => acc | some fc => acc + fc.onBoundary) 0
  unfold Func.wp brep_qcsg_verify_branch_ring_body
  sym =>
    fsteps_nogrp
    · ftactic => exact fail6.val fun h => by have := h.1; omega
    · ftactic => exact fail6.val fun h => by have := h.2.1; unfold qcsgMaxSectors at *; omega
    · ftactic =>
      exact fail6.val fun h => by
        have := h.2.2.1; have hn := congrArg BitVec.toNat hc; rw [hNF, h0N] at hn; omega
    · ftactic => exact fail6.val fun h => by have := h.2.2.2.1; unfold qcsgMaxFaces at *; omega
    · ftactic => exact fail6.val fun h => by have := h.2.2.2.2.1; omega
    · ftactic => exact fail6.val fun h => by have := h.2.2.2.2.2.1; unfold qcsgMaxCells at *; omega
    · ftactic =>
      have hSecLo : 2 ≤ sectors.length := by omega
      have hSecHi : sectors.length ≤ qcsgMaxSectors := by unfold qcsgMaxSectors; omega
      have hFLo : 1 ≤ patches.length := by
        have hne : patches.length ≠ 0 := fun h =>
          (by assumption : ¬ nFBv = 0) (BitVec.eq_of_toNat_eq (by rw [hNF, h0N]; exact h))
        omega
      have hFHi : patches.length ≤ qcsgMaxFaces := by unfold qcsgMaxFaces; omega
      have hCLo : 2 ≤ nCBv.toNat := by omega
      have hCHi : nCBv.toNat ≤ qcsgMaxCells := by unfold qcsgMaxCells; omega
      sym =>
        ql lBid; ql lSa; ql lSb; ql lSf; ql lSd
        ftactic => clear lBid lSa lSb lSf lSd
        fsteps_nogrp
        · ftactic =>
          exact fail6.val fun h => by
            have := h.2.2.2.2.2.2.1; have := Nat.mod_eq_of_lt hSd64; omega
        · ftactic =>
          exact fail6.val fun h => by
            have := h.2.2.2.2.2.2.2.1; have := Nat.mod_eq_of_lt hSf64; omega
        · ftactic =>
          exact fail6.val fun h => by
            have := h.2.2.2.2.2.2.2.1
            have hSub : (nSecBv - BitVec.ofNat 64 br.sectorFirst).toNat =
             sectors.length - br.sectorFirst := by
             rw [BitVec.toNat_sub, hNSec, hSfN]; have := Nat.mod_eq_of_lt hSf64; omega
            have := Nat.mod_eq_of_lt hSd64; omega
        · ftactic =>
          have hSdLo : 2 ≤ br.sectorDeg := by have := Nat.mod_eq_of_lt hSd64; omega
          have hSfLe : br.sectorFirst ≤ sectors.length := by have := Nat.mod_eq_of_lt hSf64; omega
          have hRg : br.sectorFirst + br.sectorDeg ≤ sectors.length := by
            have hSub : (nSecBv - BitVec.ofNat 64 br.sectorFirst).toNat =
             sectors.length - br.sectorFirst := by
             rw [BitVec.toNat_sub, hNSec, hSfN]; omega
            have := Nat.mod_eq_of_lt hSd64; omega
          floop_inv (inv := fun (bnd, k, ()) ml => m = ml ∧ k.toNat ≤ br.sectorDeg ∧
             bnd.toNat = parSum k.toNat ∧ bnd.toNat ≤ k.toNat ∧
             QcsgRingSecPrefix br sectors patches nCBv.toNat k.toNat)
            (μ := fun (_, k, ()) => br.sectorDeg - k.toNat)
          · fjump; exact ⟨rfl, by rw [h0N]; exact Nat.zero_le _, by rw [h0N]; rfl,
            by rw [h0N]; exact Nat.le_refl _, fun _ hi _ => by rw [h0N] at hi; omega⟩
          · rename_i _ih hkLe hBndEq hBndLe hPrev
            sym =>
             fsteps_nogrp
             · ftactic =>
              have hkLt : k.toNat < br.sectorDeg := by have := Nat.mod_eq_of_lt hSd64; omega
              have hIdxLt : br.sectorFirst + k.toNat < sectors.length := by omega
              have hIdxN : (BitVec.ofNat 64 br.sectorFirst + k).toNat =
               br.sectorFirst + k.toNat := by
               rw [BitVec.toNat_add, hSfN, Nat.mod_eq_of_lt (by omega)]
              let s := sectors[br.sectorFirst + k.toNat]'hIdxLt
              have hSRo := hSecArrQ.val.2 (br.sectorFirst + k.toNat) hIdxLt
              have hSAddr : secPtr + (BitVec.ofNat 64 br.sectorFirst + k) * (64 : BitVec 64)
               = secPtr + BitVec.ofNat 64 (64 * (br.sectorFirst + k.toNat)) := by
               rw [bv64_mul64_qc, hIdxN]
              rw [← hSAddr] at hSRo
              have hSRo' := hSRo
              obtain ⟨_, hFid64, hCw64, hCcw64, hOri64, _, _, _,
               _, l1, l2, l3, l4, _, _, _⟩ := hSRo'
              sym =>
               fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSecChk
                dsimp only [vals, Arg.val, brepQcsgCheckSecEntrySpec]
                refine ⟨s, hSRo, ?_⟩
                intro rcS _ hIffS
                rw [bv64_ofNat_toNat_qc hBid64, hNF] at hIffS
                sym =>
                 fsteps_nogrp
                 · ftactic =>
                  exact fail6.val fun h => by
                   have hs := h.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt
                   exact hc (hIffS.mpr ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
                    hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩)
                 · ftactic =>
                  obtain ⟨hBidEq, hFidLt, hCwLt, hCcwLt, hCwNe, hOriLe, hJetV⟩ := hIffS.mp hc
                  let fc := patches[s.faceId]'hFidLt
                  rcases qcsgFacePatchRoArrayAt_ofNat_bv hPatchArrQ.val hFid64
                   hFidLt with ⟨_, hFsid64, hFp64, hFn64, _, _, hFob64, _,
                    _, lFsid, lFp, lFn, _, _, lFob, _⟩
                  sym =>
                   ql l1; ql l2; ql l3; ql l4; ql lFsid; ql lFp; ql lFn; ql lFob
                   ftactic => clear l1 l2 l3 l4 lFsid lFp lFn lFob
                   fsteps_nogrp; ftactic =>
                    apply wp_join_group (ts := []) (P := fun _ m' => m' = m ∧
                      (fc.surfId = br.surfA ∨ fc.surfId = br.surfB))
                    · rintro _Js ⟨⟩ m' ⟨hm', hFsidOk⟩; subst m'
                      sym =>
                       fsteps_nogrp
                       · ftactic =>
                        exact fail6.val fun h => by
                         have := ((h.2.2.2.2.2.2.2.2.1 k.toNat hkLt
                          hIdxLt).2.2.2.2.2.2.2.1 hFidLt).2.1
                         have := Nat.mod_eq_of_lt hFob64; omega
                       · ftactic =>
                        have hFobLe : fc.onBoundary ≤ 1 := by
                         dsimp only [fc, s]; have := Nat.mod_eq_of_lt hFob64; omega
                        apply wp_join_group (ts := []) (P := fun _ m' => m' = m ∧ (s.orientBit = 0 →
                           s.cellCcw = fc.cellPos ∧ s.cellCw = fc.cellNeg) ∧
                          (s.orientBit = 1 → s.cellCw = fc.cellPos ∧ s.cellCcw = fc.cellNeg))
                        · rintro _Js ⟨⟩ m' ⟨hm', hOri0, hOri1⟩; subst m'
                          apply wp_join_group (ts := []) (P := fun _ m' => m' = m ∧ (0 < k.toNat →
                             qcsgSectorJetLt (sectors[br.sectorFirst + (k.toNat - 1)]'(by omega))
                              s ∧
                             (sectors[br.sectorFirst + (k.toNat - 1)]'(by omega)).cellCcw
                              = s.cellCw))
                          · rintro _Js ⟨⟩ m' ⟨hm', hAdjOk⟩; subst m'
                            have hBnd1 : (bnd + BitVec.ofNat 64 fc.onBoundary).toNat
                             = parSum (k.toNat + 1) := by
                             rw [BitVec.toNat_add, bv64_ofNat_toNat_qc hFob64,
                              Nat.mod_eq_of_lt (by omega), hBndEq]
                             dsimp only [parSum]
                             have hFidLt' : (sectors[br.sectorFirst +
                              k.toNat]'hIdxLt).faceId < patches.length := hFidLt
                             rw [List.range_succ, List.foldl_append, List.foldl_cons,
                              List.foldl_nil, List.getElem?_eq_getElem hIdxLt]
                             dsimp only
                             rw [List.getElem?_eq_getElem hFidLt']
                            sym =>
                             fsteps_nogrp
                             · ftactic =>
                              have hk1 := bv64_add1_toNat_qc (x := k) (by omega)
                              change br.sectorDeg - (k + (1 : BitVec 64)).toNat <
                               br.sectorDeg - k.toNat; omega
                             · ftactic =>
                              have hk1 := bv64_add1_toNat_qc (x := k) (by omega)
                              refine ⟨rfl, by omega, by rw [hk1]; exact hBnd1,
                               by rw [BitVec.toNat_add, bv64_ofNat_toNat_qc hFob64,
                                Nat.mod_eq_of_lt (by omega)]; omega,
                               fun i hi hidx => ?_⟩
                              rw [hk1] at hi
                              by_cases hik : i < k.toNat
                              · have hP := hPrev i hik hidx
                                refine ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1,
                                 hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1,
                                 hP.2.2.2.2.2.2.2.1, fun hkn hidx2 => ?_⟩
                                by_cases hkn' : i + 1 < k.toNat
                                · exact hP.2.2.2.2.2.2.2.2 hkn' hidx2
                                · have hEq1 : br.sectorFirst + i =
                                  br.sectorFirst + (k.toNat - 1) := by omega
                                  have hEq0 : br.sectorFirst + (k.toNat - 1) + 1 =
                                   br.sectorFirst + k.toNat := by omega
                                  have ⟨hLt, hLk⟩ := hAdjOk (by omega)
                                  dsimp only [s] at hLt hLk
                                  exact ⟨by simpa only [hEq1, hEq0] using hLt,
                                   by simpa only [hEq1, hEq0] using hLk⟩
                              · have hEq : i = k.toNat := by omega
                                subst hEq
                                exact ⟨hBidEq, hFidLt, hCwLt, hCcwLt, hCwNe, hOriLe, hJetV,
                                 fun _ => ⟨hFsidOk, hFobLe, hOri0, hOri1⟩,
                                 fun hkn _ => by omega⟩
                          · intro _Js _hJs
                            sym =>
                             fsteps_nogrp
                             · ftactic =>
                              have hkPos : 0 < k.toNat := by omega
                              have hPrvIdx : br.sectorFirst + (k.toNat - 1) <
                               sectors.length := by omega
                              have hPrvRo := hSecArrQ.val.2 _ hPrvIdx
                              have hPrvAddr : secPtr + (BitVec.ofNat 64 br.sectorFirst + k -
                                (1 : BitVec 64)) * (64 : BitVec 64) =
                               secPtr + BitVec.ofNat 64 (64 * (br.sectorFirst + (k.toNat - 1)))
                               := by
                               rw [qcsg_bv64_slice_sub1_idx64 hkPos, BitVec.add_assoc]
                               congr 1; apply BitVec.eq_of_toNat_eq
                               rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                                BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSf64,
                                Nat.mod_eq_of_lt (by omega),
                                Nat.mod_eq_of_lt (by omega),
                                Nat.mod_eq_of_lt (by omega),
                                Nat.mod_eq_of_lt (by omega)]
                               omega
                              rw [← hPrvAddr] at hPrvRo
                              have hCurRo := hSecArrQ.val.2 _ hIdxLt
                              rw [← hSAddr] at hCurRo
                              have hPrvV := (hPrev (k.toNat - 1) (by omega) hPrvIdx).2.2.2.2.2.2.1
                              apply wp_call_of_spec; apply hAdj
                              dsimp only [vals, Arg.val, brepQcsgCheckRingAdjSpec]
                              refine ⟨sectors[br.sectorFirst + (k.toNat - 1)]'hPrvIdx,
                               s, hPrvRo, hCurRo, hPrvV, hJetV, ?_⟩
                              intro rc _ hIff
                              sym =>
                               fsteps_nogrp
                               · ftactic =>
                                exact fail6.val fun h => by
                                 have hA := ((h.2.2.2.2.2.2.2.2.1 (k.toNat - 1) (by omega)
                                  hPrvIdx).2.2.2.2.2.2.2.2
                                  (by omega) (by omega))
                                 have hEq1 : br.sectorFirst + (k.toNat - 1)
                                  + 1 = br.sectorFirst + k.toNat :=
                                  by omega
                                 exact hc (hIff.mpr ⟨by simpa only [hEq1] using hA.1,
                                   by simpa only [hEq1] using hA.2⟩)
                               · ftactic => exact ⟨rfl, fun _ => hIff.mp hc⟩
                             · ftactic => exact ⟨rfl, fun h => by omega⟩
                        · intro _Js _hJs
                          sym =>
                           fsteps_nogrp
                           · ftactic =>
                            have hO0 : s.orientBit = 0 :=
                             (bv64_ofNat_eq_iff_qc hOri64 (b := 0) (by decide)).mp (by assumption)
                            exact fail6.val fun h => hc <| by
                             rw [(((h.2.2.2.2.2.2.2.2.1 k.toNat hkLt
                              hIdxLt).2.2.2.2.2.2.2.1 hFidLt).2.2.1 hO0).1]
                           · ftactic =>
                            have hO0 : s.orientBit = 0 :=
                             (bv64_ofNat_eq_iff_qc hOri64 (b := 0) (by decide)).mp (by assumption)
                            exact fail6.val fun h => hc <| by
                             rw [(((h.2.2.2.2.2.2.2.2.1 k.toNat hkLt
                              hIdxLt).2.2.2.2.2.2.2.1 hFidLt).2.2.1 hO0).2]
                           · ftactic =>
                            exact ⟨rfl, fun _ => ⟨(bv64_ofNat_eq_iff_qc hCcw64 hFp64).mp
                              (by assumption),
                              (bv64_ofNat_eq_iff_qc hCw64 hFn64).mp hc⟩,
                             fun h => by
                              have hO0 := (bv64_ofNat_eq_iff_qc hOri64 (b := 0)
                               (by decide)).mp (by assumption)
                              dsimp only [s] at h; omega⟩
                           · ftactic =>
                            have hO1 : s.orientBit = 1 := by
                             have hne : s.orientBit ≠ 0 := fun h =>
                              (by assumption : ¬ BitVec.ofNat 64 s.orientBit = 0) (by rw [h]; rfl)
                             omega
                            exact fail6.val fun h => hc <| by
                             rw [(((h.2.2.2.2.2.2.2.2.1 k.toNat hkLt
                              hIdxLt).2.2.2.2.2.2.2.1 hFidLt).2.2.2 hO1).1]
                           · ftactic =>
                            have hO1 : s.orientBit = 1 := by
                             have hne : s.orientBit ≠ 0 := fun h =>
                              (by assumption : ¬ BitVec.ofNat 64 s.orientBit = 0) (by rw [h]; rfl)
                             omega
                            exact fail6.val fun h => hc <| by
                             rw [(((h.2.2.2.2.2.2.2.2.1 k.toNat hkLt
                              hIdxLt).2.2.2.2.2.2.2.1 hFidLt).2.2.2 hO1).2]
                           · ftactic =>
                            have hO1 : s.orientBit = 1 := by
                             have hne : s.orientBit ≠ 0 := fun h =>
                              (by assumption : ¬ BitVec.ofNat 64 s.orientBit = 0) (by rw [h]; rfl)
                             omega
                            exact ⟨rfl, fun h => by omega,
                             fun _ => ⟨(bv64_ofNat_eq_iff_qc hCw64 hFp64).mp (by assumption),
                              (bv64_ofNat_eq_iff_qc hCcw64 hFn64).mp hc⟩⟩
                    · intro _Js _hJs
                      sym =>
                       fsteps_nogrp
                       · ftactic =>
                        exact fail6.val fun h => by
                         rcases ((h.2.2.2.2.2.2.2.2.1 k.toNat hkLt
                          hIdxLt).2.2.2.2.2.2.2.1 hFidLt).1 with h1 | h2
                         · exact (by assumption : ¬ BitVec.ofNat 64 fc.surfId =
                           BitVec.ofNat 64 br.surfA) (by rw [h1])
                         · exact hc (by rw [h2])
                       · ftactic => exact ⟨rfl, Or.inr ((bv64_ofNat_eq_iff_qc hFsid64 hSb64).mp hc)⟩
                       · ftactic => exact ⟨rfl, Or.inl ((bv64_ofNat_eq_iff_qc hFsid64 hSa64).mp hc)⟩
             · ftactic =>
              have hkEq : k.toNat = br.sectorDeg := by have := Nat.mod_eq_of_lt hSd64; omega
              rw [hkEq] at hBndEq
              have hLastIdx : br.sectorFirst + br.sectorDeg - 1 < sectors.length := by omega
              have h0Idx : br.sectorFirst < sectors.length := by omega
              have hLastRo := hSecArrQ.val.2 _ hLastIdx
              have hLastAddr : secPtr + (BitVec.ofNat 64 br.sectorFirst +
               BitVec.ofNat 64 br.sectorDeg - (1 : BitVec 64)) * (64 : BitVec 64) =
               secPtr + BitVec.ofNat 64 (64 * (br.sectorFirst + br.sectorDeg - 1)) := by
               rw [qcsg_bv64_slice_sub1_idx64 (by rw [hSdN]; omega), BitVec.add_assoc]
               congr 1; apply BitVec.eq_of_toNat_eq
               simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hSf64, Nat.mod_eq_of_lt hSd64,
                Nat.mod_eq_of_lt (by omega : 64 * br.sectorFirst < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 64 * (br.sectorDeg - 1) < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 64 * br.sectorFirst +
                 64 * (br.sectorDeg - 1) < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 64 * (br.sectorFirst + br.sectorDeg - 1) < 2 ^ 64)]
               omega
              rw [← hLastAddr] at hLastRo
              have h0Ro := hSecArrQ.val.2 _ h0Idx
              have h0Addr : secPtr + BitVec.ofNat 64 br.sectorFirst * (64 : BitVec 64) =
               secPtr + BitVec.ofNat 64 (64 * br.sectorFirst) := by
               rw [bv64_mul64_qc, hSfN]
              rw [← h0Addr] at h0Ro
              rcases hLastRo with ⟨_, _, _, hLCcw64, _, _, _, _, _, _, _, lLCcw, _, _, _, _⟩
              rcases h0Ro with ⟨_, _, h0Cw64, _, _, _, _, _, _, _, l0Cw, _, _, _, _, _⟩
              sym =>
               ql lLCcw; ql l0Cw
               ftactic => clear lLCcw l0Cw
               fsteps_nogrp
               · ftactic =>
                exact fail6.val fun h => hc <| by rw [h.2.2.2.2.2.2.2.2.2.1 hLastIdx h0Idx]
               · ftactic =>
                exact fail6.val fun h =>
                 hc ((qcsg_bv64_and1_eq0_iff_w bnd).mpr (by rw [hBndEq]; exact
                   h.2.2.2.2.2.2.2.2.2.2))
               · ftactic =>
                have hWrap := (bv64_ofNat_eq_iff_qc hLCcw64 h0Cw64).mp (by assumption)
                have hPar : parSum br.sectorDeg % 2 = 0 := by
                 rw [← hBndEq]; exact (qcsg_bv64_and1_eq0_iff_w bnd).mp hc
                exact hQ.val 1#64 (Or.inl rfl)
                 ⟨fun _ => ⟨hSecLo, hSecHi, hFLo, hFHi, hCLo, hCHi, hSdLo, hRg, fun i hi hidx => by
                   have hP := hPrev i (by omega) hidx
                   exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1,
                    hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1,
                    fun hkn hidx2 => hP.2.2.2.2.2.2.2.2 (by omega) hidx2⟩,
                  fun _ _ => hWrap, hPar⟩, fun _ => rfl⟩

#assert_std3 brep_qcsg_verify_branch_ring_wp

/-- Internal 13a. FrameCalc V2.10 WP proof for `brep_qcsg_check_graph_cells`. -/
public theorem brep_qcsg_check_graph_cells_wp (Γ : Env) :
  ∀ xs m Q X, brepQcsgCheckGraphCellsSpec xs m Q X →
    Func.wp Γ brep_qcsg_check_graph_cells.body xs m Q X := by
  dsimp [brep_qcsg_check_graph_cells]
  rintro ⟨cPtr, nCBv, opBv, ⟨⟩⟩ m Q X ⟨cells, hArrC0, hNC, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hArrC : QcHoldQ _ := ⟨hArrC0⟩; clear hArrC0
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl; have h4N : (4096 : BitVec 64).toNat = 4096 := rfl
  have fail6 : QcHoldQ (¬ QcsgCellsProducedOk cells opBv.toNat → Q (6#64, ()) m) :=
    ⟨fun hN => hQ.val 6#64 (Or.inr rfl) (fail6_iff_qc hN)⟩
  unfold Func.wp brep_qcsg_check_graph_cells_body
  sym =>
    fsteps_nogrp
    · ftactic => exact fail6.val fun h => by have := h.1.1; omega
    · ftactic => exact fail6.val fun h => by have := h.1.2.1; unfold qcsgMaxCells at *; omega
    · ftactic => exact fail6.val fun h => by have := h.1.2.2.1; omega
    · ftactic =>
      have hCLo : 2 ≤ cells.length := by omega
      have hCHi : cells.length ≤ qcsgMaxCells := by unfold qcsgMaxCells; omega
      have hOpLe : opBv.toNat ≤ 2 := by omega
      floop_inv (inv := fun (c, ()) ml => m = ml ∧ c.toNat ≤ cells.length ∧
          QcsgGraphCellPrefix cells opBv.toNat c.toNat)
        (μ := fun (c, ()) => cells.length - c.toNat)
      · fjump; exact ⟨rfl, by rw [h0N]; exact Nat.zero_le _, fun _ _ hj => by rw [h0N] at hj; omega⟩
      · rename_i _ih hcLe hCPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hcLt : c.toNat < cells.length := by omega
            let cl := cells[c.toNat]'hcLt
            rcases qcsgCellRoArrayAt_at_bv hArrC.val c hcLt with
             ⟨hCid64, hIa64, hIb64, hKp64, hUn64, hCmp64, hCfl64, _, l0, l1, l2, l3, l4, l5, l6, _⟩
            sym =>
             ql l0; ql l1; ql l2; ql l3; ql l4; ql l5; ql l6
             ftactic => clear l0 l1 l2 l3 l4 l5 l6
             fsteps_nogrp
             · ftactic =>
              exact fail6.val fun h => hc <| by
               rw [(h.1.2.2.2 c.toNat hcLt).1]; exact qcsg_bv64_ofNat_toNat_eq_w c
             · ftactic =>
              exact fail6.val fun h => by
               have := (h.1.2.2.2 c.toNat hcLt).2.1; have := Nat.mod_eq_of_lt hIa64; omega
             · ftactic =>
              exact fail6.val fun h => by
               have := (h.1.2.2.2 c.toNat hcLt).2.2.1; have := Nat.mod_eq_of_lt hIb64; omega
             · ftactic =>
              exact fail6.val fun h => by
               have := (h.1.2.2.2 c.toNat hcLt).2.2.2.1
               have := Nat.mod_eq_of_lt hUn64; omega
             · ftactic =>
              exact fail6.val fun h => by
               have := (h.1.2.2.2 c.toNat hcLt).2.2.2.2.1
               have := Nat.mod_eq_of_lt hCmp64; omega
             · ftactic =>
              exact fail6.val fun h => hc <| by
               rw [(h.1.2.2.2 c.toNat hcLt).2.2.2.2.2.1]; rfl
             · ftactic =>
              have hCidEq : cl.cellId = c.toNat := by
               have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 cl.cellId = c)
               rwa [bv64_ofNat_toNat_qc hCid64] at hn
              have hIaLe : cl.inA ≤ 1 := by dsimp only [cl]; have := Nat.mod_eq_of_lt hIa64; omega
              have hIbLe : cl.inB ≤ 1 := by dsimp only [cl]; have := Nat.mod_eq_of_lt hIb64; omega
              have hUnLe : cl.isUnbounded ≤ 1 := by
               dsimp only [cl]; have := Nat.mod_eq_of_lt hUn64; omega
              have hCmpLt : cl.compId < cells.length := by
               dsimp only [cl]; have := Nat.mod_eq_of_lt hCmp64; omega
              have hCflEq : cl.flags = 1 :=
               (bv64_ofNat_eq_iff_qc hCfl64 (b := 1) (by decide)).mp (by assumption)
              apply wp_join_group (ts := []) (P := fun _ m' => m' = m ∧
                (c.toNat = 0 → cl.isUnbounded = 1 ∧ cl.inA = 0 ∧ cl.inB = 0 ∧ cl.kept = 0) ∧
                (c.toNat ≠ 0 → cl.isUnbounded = 0))
              · rintro _Js ⟨⟩ m' ⟨hm', hC0, hCN0⟩; subst m'
                sym =>
                 fsteps_nogrp; ftactic =>
                  apply wp_join_group (ts := [i64]) (P := fun (ek, _) m' => m' = m ∧
                    ek = BitVec.ofNat 64 (qssiBoolOpBit opBv.toNat cl.inA cl.inB))
                  · rintro _Js ⟨ek, ⟨⟩⟩ m' ⟨hm', hEkEq⟩; subst m'
                    sym =>
                     fsteps_nogrp
                     · ftactic =>
                      exact fail6.val fun h => hc <| by
                       rw [hEkEq, (h.2 c.toNat hcLt).1]
                     · ftactic =>
                      have hc1 := bv64_add1_toNat_qc (x := c) (by omega)
                      change cells.length - (c + (1 : BitVec 64)).toNat <
                       cells.length - c.toNat; omega
                     · ftactic =>
                      have hBitLt : qssiBoolOpBit opBv.toNat cl.inA cl.inB < 2 ^ 64 := by
                       unfold qssiBoolOpBit; repeat (first | split | omega)
                      have hKpEq : cl.kept = qssiBoolOpBit opBv.toNat cl.inA cl.inB := by
                       rw [hEkEq] at hc
                       exact (bv64_ofNat_eq_iff_qc hKp64 hBitLt).mp hc
                      have hc1 := bv64_add1_toNat_qc (x := c) (by omega)
                      refine ⟨rfl, by omega, fun j hj hjlt => ?_⟩
                      by_cases hje : j = c.toNat
                      · subst hje
                        exact ⟨⟨hCidEq, hIaLe, hIbLe, hUnLe, hCmpLt, hCflEq,
                         fun h0 => ⟨(hC0 h0).1, (hC0 h0).2.1, (hC0 h0).2.2.1⟩,
                         hCN0⟩, hKpEq, fun h0 => (hC0 h0).2.2.2⟩
                      · exact hCPrev j hj (by omega)
                  · intro _Js _hJs
                    sym =>
                     fsteps_nogrp
                     · ftactic =>
                      have hOp0 : opBv.toNat = 0 := by
                       have hn := congrArg BitVec.toNat hc; rwa [h0N] at hn
                      exact ⟨rfl, by rw [hOp0]; exact qcsg_bv64_bool_or_w hIaLe hIbLe⟩
                     · ftactic =>
                      have hOpNe0 : opBv.toNat ≠ 0 := fun h =>
                       hc (BitVec.eq_of_toNat_eq (by rw [h0N]; exact h))
                      sym =>
                       fstep; fsteps_nogrp
                       · ftactic =>
                        have hOp1 : opBv.toNat = 1 := by
                         have hn := congrArg BitVec.toNat hc; rwa [h1N] at hn
                        exact ⟨rfl, by rw [hOp1]; exact qcsg_bv64_bool_and_w hIaLe hIbLe⟩
                       · ftactic =>
                        have hOp2 : opBv.toNat = 2 := by
                         have hNe1 : opBv.toNat ≠ 1 := fun h =>
                          hc (BitVec.eq_of_toNat_eq (by rw [h1N]; exact h))
                         omega
                        exact ⟨rfl, by rw [hOp2]; exact qcsg_bv64_bool_diff_w hIaLe hIbLe⟩
              · intro _Js _hJs
                sym =>
                 fsteps_nogrp
                 · ftactic =>
                  have hc0 : c.toNat = 0 := by
                   have hn := congrArg BitVec.toNat (by assumption : c = 0)
                   rwa [h0N] at hn
                  exact fail6.val fun h => hc <| by
                   rw [((h.1.2.2.2 c.toNat hcLt).2.2.2.2.2.2.1 hc0).1]; rfl
                 · ftactic =>
                  have hc0 : c.toNat = 0 := by
                   have hn := congrArg BitVec.toNat (by assumption : c = 0)
                   rwa [h0N] at hn
                  exact fail6.val fun h => hc <| by
                   rw [((h.1.2.2.2 c.toNat hcLt).2.2.2.2.2.2.1 hc0).2.1]; rfl
                 · ftactic =>
                  have hc0 : c.toNat = 0 := by
                   have hn := congrArg BitVec.toNat (by assumption : c = 0)
                   rwa [h0N] at hn
                  exact fail6.val fun h => hc <| by
                   rw [((h.1.2.2.2 c.toNat hcLt).2.2.2.2.2.2.1 hc0).2.2]; rfl
                 · ftactic =>
                  have hc0 : c.toNat = 0 := by
                   have hn := congrArg BitVec.toNat (by assumption : c = 0)
                   rwa [h0N] at hn
                  exact fail6.val fun h => hc <| by rw [(h.2 c.toNat hcLt).2 hc0]; rfl
                 · ftactic =>
                  have hc0 : c.toNat = 0 := by
                   have hn := congrArg BitVec.toNat (by assumption : c = 0)
                   rwa [h0N] at hn
                  exact ⟨rfl, fun _ =>
                   ⟨(bv64_ofNat_eq_iff_qc hUn64 (b := 1) (by decide)).mp (by assumption),
                    (bv64_ofNat_eq_iff_qc hIa64 (b := 0) (by decide)).mp (by assumption),
                    (bv64_ofNat_eq_iff_qc hIb64 (b := 0) (by decide)).mp (by assumption),
                    (bv64_ofNat_eq_iff_qc hKp64 (b := 0) (by decide)).mp (by assumption)⟩,
                   fun h => absurd hc0 h⟩
                 · ftactic =>
                  have hcNe0 : c.toNat ≠ 0 := fun h =>
                   (by assumption : ¬ c = 0) (BitVec.eq_of_toNat_eq h)
                  exact fail6.val fun h => hc <| by
                   rw [(h.1.2.2.2 c.toNat hcLt).2.2.2.2.2.2.2 hcNe0]; rfl
                 · ftactic =>
                  have hcNe0 : c.toNat ≠ 0 := fun h =>
                   (by assumption : ¬ c = 0) (BitVec.eq_of_toNat_eq h)
                  exact ⟨rfl, fun h => absurd h hcNe0,
                   fun _ => (bv64_ofNat_eq_iff_qc hUn64 (b := 0) (by decide)).mp hc⟩
          · ftactic =>
            have hcEq : c.toNat = cells.length := by omega
            exact hQ.val 1#64 (Or.inl rfl)
             ⟨fun _ => ⟨⟨hCLo, hCHi, hOpLe, fun j hj => (hCPrev j hj (by omega)).1⟩,
              fun j hj => (hCPrev j hj (by omega)).2⟩, fun _ => rfl⟩

#assert_std3 brep_qcsg_check_graph_cells_wp

/-- Internal 13b. FrameCalc V2.10 WP proof for `brep_qcsg_check_graph_patches`. -/
public theorem brep_qcsg_check_graph_patches_wp (Γ : Env) :
  ∀ xs m Q X, brepQcsgCheckGraphPatchesSpec xs m Q X →
    Func.wp Γ brep_qcsg_check_graph_patches.body xs m Q X := by
  dsimp [brep_qcsg_check_graph_patches]
  rintro ⟨cPtr, nCBv, pPtr, nFBv, nSBv, ⟨⟩⟩ m Q X
    ⟨cells, patches, hArrC0, hNC, hArrF0, hNF, hKeptLe0, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hArrC : QcHoldQ _ := ⟨hArrC0⟩; clear hArrC0
  have hArrF : QcHoldQ _ := ⟨hArrF0⟩; clear hArrF0
  have hKeptLe : QcHoldQ _ := ⟨hKeptLe0⟩; clear hKeptLe0
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have fail6 : QcHoldQ (¬ (∀ (f : Nat) (hf : f < patches.length),
    QcsgFacePatchProducedOk cells nSBv.toNat f (patches[f]'hf)) → Q (6#64, ()) m) :=
    ⟨fun hN => hQ.val 6#64 (Or.inr rfl) (fail6_iff_qc hN)⟩
  have hKeptEq : ∀ (idx : Nat) (hidx : idx < cells.length),
    qcsgCellKept cells idx = (cells[idx]'hidx).kept := fun idx hidx => by
    unfold qcsgCellKept; rw [List.getElem?_eq_getElem hidx]
  unfold Func.wp brep_qcsg_check_graph_patches_body
  sym =>
    fsteps_nogrp; ftactic =>
      floop_inv (inv := fun (f, ()) ml => m = ml ∧ f.toNat ≤ patches.length ∧
          ∀ (j : Nat) (hj : j < patches.length), j < f.toNat →
            QcsgFacePatchProducedOk cells nSBv.toNat j (patches[j]'hj))
        (μ := fun (f, ()) => patches.length - f.toNat)
      · fjump; exact ⟨rfl, by rw [h0N]; exact Nat.zero_le _, fun _ _ hj => by rw [h0N] at hj; omega⟩
      · rename_i _ih hfLe hPPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hfLt : f.toNat < patches.length := by omega
            let pf := patches[f.toNat]'hfLt
            rcases qcsgFacePatchRoArrayAt_at_bv hArrF.val f hfLt with
             ⟨hFid64, hSid64, hCp64, hCn64, hSh64, hUv64, hOb64, hOr64,
              l0, l1, l2, l3, l4, l5, l6, l7⟩
            sym =>
             ql l0; ql l1; ql l2; ql l3; ql l4; ql l5; ql l6; ql l7
             ftactic => clear l0 l1 l2 l3 l4 l5 l6 l7
             fsteps_nogrp
             · ftactic =>
              exact fail6.val fun h => hc <| by
               rw [(h f.toNat hfLt).1.1]; exact qcsg_bv64_ofNat_toNat_eq_w f
             · ftactic =>
              exact fail6.val fun h => by
               have := (h f.toNat hfLt).1.2.1; have := Nat.mod_eq_of_lt hSid64; omega
             · ftactic =>
              exact fail6.val fun h => by
               have := (h f.toNat hfLt).1.2.2.1; have := Nat.mod_eq_of_lt hCp64; omega
             · ftactic =>
              exact fail6.val fun h => by
               have := (h f.toNat hfLt).1.2.2.2.1; have := Nat.mod_eq_of_lt hCn64; omega
             · ftactic =>
              exact fail6.val fun h =>
               (h f.toNat hfLt).1.2.2.2.2.1 ((bv64_ofNat_eq_iff_qc hCp64 hCn64).mp hc)
             · ftactic =>
              exact fail6.val fun h => by
               have := (h f.toNat hfLt).1.2.2.2.2.2.1; have := Nat.mod_eq_of_lt hSh64; omega
             · ftactic =>
              exact fail6.val fun h =>
               (h f.toNat hfLt).1.2.2.2.2.2.2
                ((bv64_ofNat_eq_iff_qc hUv64 (b := 0) (by decide)).mp hc)
             · ftactic =>
              have hFidEq : pf.faceId = f.toNat := by
               have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 pf.faceId = f)
               rwa [bv64_ofNat_toNat_qc hFid64] at hn
              have hSidLt : pf.surfId < nSBv.toNat := by
               dsimp only [pf]; have := Nat.mod_eq_of_lt hSid64; omega
              have hCpLt : pf.cellPos < cells.length := by
               dsimp only [pf]; have := Nat.mod_eq_of_lt hCp64; omega
              have hCnLt : pf.cellNeg < cells.length := by
               dsimp only [pf]; have := Nat.mod_eq_of_lt hCn64; omega
              have hCpNe : pf.cellPos ≠ pf.cellNeg := fun h =>
               (by assumption : ¬ BitVec.ofNat 64 pf.cellPos = BitVec.ofNat 64 pf.cellNeg)
                (by rw [h])
              have hShLe : pf.origShell ≤ 1 := by
               dsimp only [pf]; have := Nat.mod_eq_of_lt hSh64; omega
              have hUvNe : pf.uvLoopId ≠ 0 := fun h =>
               (by assumption : ¬ BitVec.ofNat 64 pf.uvLoopId = 0) (by rw [h]; rfl)
              have hIn1 : QcsgFacePatchInputEntryOk cells.length nSBv.toNat f.toNat pf :=
               ⟨hFidEq, hSidLt, hCpLt, hCnLt, hCpNe, hShLe, hUvNe⟩
              rcases qcsgCellRoArrayAt_ofNat_bv hArrC.val hCp64 hCpLt with
               ⟨_, _, _, hKp64, _, _, _, _, _, _, _, lKp, _, _, _, _⟩
              rcases qcsgCellRoArrayAt_ofNat_bv hArrC.val hCn64 hCnLt with
               ⟨_, _, _, hKn64, _, _, _, _, _, _, _, lKn, _, _, _, _⟩
              have hKpEq := hKeptEq pf.cellPos hCpLt; have hKnEq := hKeptEq pf.cellNeg hCnLt
              have hKpLe := hKeptLe.val pf.cellPos hCpLt
              have hKnLe := hKeptLe.val pf.cellNeg hCnLt
              sym =>
               ql lKp; ql lKn
               ftactic => clear lKp lKn
               fsteps_nogrp; ftactic =>
                apply wp_join_group (ts := []) (P := fun _ m' => m' = m ∧
                  QcsgFacePatchProducedOk cells nSBv.toNat f.toNat pf)
                · rintro _Js ⟨⟩ m' ⟨hm', hPOk⟩; subst m'
                  sym =>
                   fsteps_nogrp
                   · ftactic =>
                    have hf1 := bv64_add1_toNat_qc (x := f) (by omega)
                    change patches.length - (f + (1 : BitVec 64)).toNat <
                     patches.length - f.toNat; omega
                   · ftactic =>
                    have hf1 := bv64_add1_toNat_qc (x := f) (by omega)
                    refine ⟨rfl, by omega, fun j hj hjlt => ?_⟩
                    by_cases hje : j = f.toNat
                    · subst hje; exact hPOk
                    · exact hPPrev j hj (by omega)
                · intro _Js _hJs
                  sym =>
                   fsteps_nogrp
                   · ftactic =>
                    have hEq : qcsgCellKept cells pf.cellPos = qcsgCellKept cells pf.cellNeg := by
                     rw [hKpEq, hKnEq]
                     exact (bv64_ofNat_eq_iff_qc hKp64 hKn64).mp (by assumption)
                    exact fail6.val fun h => hc <| by
                     rw [((h f.toNat hfLt).2.1 hEq).1]; rfl
                   · ftactic =>
                    have hEq : qcsgCellKept cells pf.cellPos = qcsgCellKept cells pf.cellNeg := by
                     rw [hKpEq, hKnEq]
                     exact (bv64_ofNat_eq_iff_qc hKp64 hKn64).mp (by assumption)
                    exact fail6.val fun h => hc <| by
                     rw [((h f.toNat hfLt).2.1 hEq).2]; rfl
                   · ftactic =>
                    have hEq : qcsgCellKept cells pf.cellPos = qcsgCellKept cells pf.cellNeg := by
                     rw [hKpEq, hKnEq]
                     exact (bv64_ofNat_eq_iff_qc hKp64 hKn64).mp (by assumption)
                    have hOb0 := (bv64_ofNat_eq_iff_qc hOb64 (b := 0) (by decide)).mp
                     (by assumption)
                    have hOr0 : pf.outOrient = 0 := by
                     have hi := congrArg BitVec.toInt hc
                     rwa [bv64_ofInt_toInt_qc hOr64] at hi
                    exact ⟨rfl, hIn1, fun _ => ⟨hOb0, hOr0⟩,
                     fun ⟨h1, h2⟩ => by omega, fun ⟨h1, h2⟩ => by omega⟩
                   · ftactic =>
                    have hNe : qcsgCellKept cells pf.cellPos ≠
                     qcsgCellKept cells pf.cellNeg := fun h =>
                     hc (by rw [hKpEq, hKnEq] at h; rw [h])
                    sym =>
                     fstep; fsteps_nogrp
                     · ftactic =>
                      have hKn1 : qcsgCellKept cells pf.cellNeg = 1 := by
                       rw [hKnEq]; exact (bv64_ofNat_eq_iff_qc hKn64 (b := 1)
                        (by decide)).mp (by assumption)
                      have hKp0 : qcsgCellKept cells pf.cellPos = 0 := by omega
                      exact fail6.val fun h => hc <| by
                       rw [((h f.toNat hfLt).2.2.1 ⟨hKn1, hKp0⟩).1]; rfl
                     · ftactic =>
                      have hKn1 : qcsgCellKept cells pf.cellNeg = 1 := by
                       rw [hKnEq]; exact (bv64_ofNat_eq_iff_qc hKn64 (b := 1)
                        (by decide)).mp (by assumption)
                      have hKp0 : qcsgCellKept cells pf.cellPos = 0 := by omega
                      exact fail6.val fun h => hc <| by
                       rw [((h f.toNat hfLt).2.2.1 ⟨hKn1, hKp0⟩).2]; rfl
                     · ftactic =>
                      have hKn1 : qcsgCellKept cells pf.cellNeg = 1 := by
                       rw [hKnEq]; exact (bv64_ofNat_eq_iff_qc hKn64 (b := 1)
                        (by decide)).mp (by assumption)
                      have hOb1 := (bv64_ofNat_eq_iff_qc hOb64 (b := 1) (by decide)).mp
                       (by assumption)
                      have hOr1 : pf.outOrient = 1 := by
                       have hi := congrArg BitVec.toInt hc
                       rwa [bv64_ofInt_toInt_qc hOr64] at hi
                      exact ⟨rfl, hIn1, fun h => absurd h hNe,
                       fun _ => ⟨hOb1, hOr1⟩, fun ⟨h1, _⟩ => by omega⟩
                     · ftactic =>
                      have hKn0 : qcsgCellKept cells pf.cellNeg = 0 := by
                       have hne1 : qcsgCellKept cells pf.cellNeg ≠ 1 := fun h =>
                        (by assumption : ¬ BitVec.ofNat 64 (cells[pf.cellNeg]'hCnLt).kept = 1)
                         (by rw [← hKnEq, h]; rfl)
                       omega
                      have hKp1 : qcsgCellKept cells pf.cellPos = 1 := by omega
                      exact fail6.val fun h => hc <| by
                       rw [((h f.toNat hfLt).2.2.2 ⟨hKn0, hKp1⟩).1]; rfl
                     · ftactic =>
                      have hKn0 : qcsgCellKept cells pf.cellNeg = 0 := by
                       have hne1 : qcsgCellKept cells pf.cellNeg ≠ 1 := fun h =>
                        (by assumption : ¬ BitVec.ofNat 64 (cells[pf.cellNeg]'hCnLt).kept = 1)
                         (by rw [← hKnEq, h]; rfl)
                       omega
                      have hKp1 : qcsgCellKept cells pf.cellPos = 1 := by omega
                      exact fail6.val fun h => hc <| by
                       rw [((h f.toNat hfLt).2.2.2 ⟨hKn0, hKp1⟩).2]; rfl
                     · ftactic =>
                      have hKn0 : qcsgCellKept cells pf.cellNeg = 0 := by
                       have hne1 : qcsgCellKept cells pf.cellNeg ≠ 1 := fun h =>
                        (by assumption : ¬ BitVec.ofNat 64 (cells[pf.cellNeg]'hCnLt).kept = 1)
                         (by rw [← hKnEq, h]; rfl)
                       omega
                      have hOb1 := (bv64_ofNat_eq_iff_qc hOb64 (b := 1) (by decide)).mp
                       (by assumption)
                      have hOrM : pf.outOrient = -1 := by
                       have hi := congrArg BitVec.toInt hc
                       rwa [bv64_ofInt_toInt_qc hOr64] at hi
                      exact ⟨rfl, hIn1, fun h => absurd h hNe,
                       fun ⟨h1, _⟩ => by omega, fun _ => ⟨hOb1, hOrM⟩⟩
          · ftactic =>
            have hfEq : f.toNat = patches.length := by omega
            exact hQ.val 1#64 (Or.inl rfl)
             ⟨fun _ => fun j hj => hPPrev j hj (by omega), fun _ => rfl⟩

#assert_std3 brep_qcsg_check_graph_patches_wp

/-- 13. FrameCalc V2.10 WP proof for `brep_qcsg_verify_produced_graph`. -/
public theorem brep_qcsg_verify_produced_graph_wp (Γ : Env)
  (hChk : Γ.Has "brep_qcsg_check_surf" brepQcsgCheckSurfSpec)
  (hCells : Γ.Has "brep_qcsg_check_graph_cells" brepQcsgCheckGraphCellsSpec)
  (hPatches : Γ.Has "brep_qcsg_check_graph_patches" brepQcsgCheckGraphPatchesSpec)
  (hRing : Γ.Has "brep_qcsg_verify_branch_ring" brepQcsgVerifyBranchRingSpec) :
  ∀ xs m Q X, brepQcsgVerifyProducedGraphSpec xs m Q X →
    Func.wp Γ brep_qcsg_verify_produced_graph.body xs m Q X := by
  dsimp [brep_qcsg_verify_produced_graph]
  rintro ⟨gPtr, ⟨⟩⟩ m Q X ⟨meta_, surfs, branches, sectors, cells, patches, hG, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  rcases hG with ⟨pS, pB, pSec, pC, pF,
    hNS64, hNB64, hNSec64, hNC64, hNF64, hOp64, hFl64, _, _, _, _,
    hNSEq, hNBEq, hNSecEq, hNCEq, hNFEq,
    lPS, lNS, lPB, lNB, lPSec, lNSec, lPC, lNC, lPF, lNF, lOp, lFl, _, _, _, _,
    hArrS, hArrB, hArrSec, hArrC, hArrF⟩
  have hArrSQ : QcHoldQ _ := ⟨hArrS⟩; clear hArrS
  have hArrBQ : QcHoldQ _ := ⟨hArrB⟩; clear hArrB
  have hArrSecQ : QcHoldQ _ := ⟨hArrSec⟩; clear hArrSec
  have hArrCQ : QcHoldQ _ := ⟨hArrC⟩; clear hArrC
  have hArrFQ : QcHoldQ _ := ⟨hArrF⟩; clear hArrF
  have hNSN : (BitVec.ofNat 64 meta_.nSurfs).toNat = surfs.length := by
    rw [bv64_ofNat_toNat_qc hNS64, hNSEq]
  have hNBN : (BitVec.ofNat 64 meta_.nBranches).toNat = branches.length := by
    rw [bv64_ofNat_toNat_qc hNB64, hNBEq]
  have hNSecN : (BitVec.ofNat 64 meta_.nSectors).toNat = sectors.length := by
    rw [bv64_ofNat_toNat_qc hNSec64, hNSecEq]
  have hNCN : (BitVec.ofNat 64 meta_.nCells).toNat = cells.length := by
    rw [bv64_ofNat_toNat_qc hNC64, hNCEq]
  have hNFN : (BitVec.ofNat 64 meta_.nFaces).toNat = patches.length := by
    rw [bv64_ofNat_toNat_qc hNF64, hNFEq]
  have hOpN := bv64_ofNat_toNat_qc hOp64
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl; have h4N : (4096 : BitVec 64).toNat = 4096 := rfl
  have h16N : (16384 : BitVec 64).toNat = 16384 := rfl
  have fail6 : QcHoldQ (¬ QcsgProducedGraphOk meta_ surfs branches sectors cells patches →
    Q (6#64, ()) m) := ⟨fun hN => hQ.val 6#64 (Or.inr rfl) (fail6_iff_qc hN)⟩
  unfold Func.wp brep_qcsg_verify_produced_graph_body
  sym =>
    ql lPS; ql lNS; ql lPB; ql lNB; ql lPSec; ql lNSec; ql lPC; ql lNC; ql lPF; ql lNF; ql lOp
    ql lFl
    ftactic => clear lPS lNS lPB lNB lPSec lNSec lPC lNC lPF lNF lOp lFl
    fsteps_nogrp
    · ftactic =>
      exact fail6.val fun h => by
        have := h.2.2.2.2.2.1; have := Nat.mod_eq_of_lt hOp64; omega
    · ftactic => exact fail6.val fun h => hc <| by rw [h.2.2.2.2.2.2.1]; rfl
    · ftactic =>
      exact fail6.val fun h => by
        have := h.2.2.2.2.2.2.2.1; have := Nat.mod_eq_of_lt hNS64; omega
    · ftactic =>
      exact fail6.val fun h => by
        have := h.2.2.2.2.2.2.2.2.1; unfold qcsgMaxSurfs at *
        have := Nat.mod_eq_of_lt hNS64; omega
    · ftactic =>
      exact fail6.val fun h => by
        have := h.2.2.2.2.2.2.2.2.2.1; have hn := congrArg BitVec.toNat hc
        rw [hNBN, h0N] at hn; omega
    · ftactic =>
      exact fail6.val fun h => by
        have := h.2.2.2.2.2.2.2.2.2.2.1; unfold qcsgMaxBranches at *
        have := Nat.mod_eq_of_lt hNB64; omega
    · ftactic =>
      exact fail6.val fun h => by
        have := h.2.2.2.2.2.2.2.2.2.2.2.1; have := Nat.mod_eq_of_lt hNSec64; omega
    · ftactic =>
      exact fail6.val fun h => by
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold qcsgMaxSectors at *
        have := Nat.mod_eq_of_lt hNSec64; omega
    · ftactic =>
      exact fail6.val fun h => by
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := Nat.mod_eq_of_lt hNC64; omega
    · ftactic =>
      exact fail6.val fun h => by
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold qcsgMaxCells at *
        have := Nat.mod_eq_of_lt hNC64; omega
    · ftactic =>
      exact fail6.val fun h => by
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hn := congrArg BitVec.toNat hc
        rw [hNFN, h0N] at hn; omega
    · ftactic =>
      exact fail6.val fun h => by
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold qcsgMaxFaces at *
        have := Nat.mod_eq_of_lt hNF64; omega
    · ftactic =>
      have hOpLe : meta_.op ≤ 2 := by have := Nat.mod_eq_of_lt hOp64; omega
      have hFlEq : meta_.flags = 1 :=
        (bv64_ofNat_eq_iff_qc hFl64 (b := 1) (by decide)).mp (by assumption)
      have hSLo : 2 ≤ surfs.length := by have := Nat.mod_eq_of_lt hNS64; omega
      have hSHi : surfs.length ≤ qcsgMaxSurfs := by
        unfold qcsgMaxSurfs; have := Nat.mod_eq_of_lt hNS64; omega
      have hBLo : 1 ≤ branches.length := by
        have hne : branches.length ≠ 0 := fun h =>
          (by assumption : ¬ BitVec.ofNat 64 meta_.nBranches = 0) (by rw [hNBEq, h]; rfl)
        omega
      have hBHi : branches.length ≤ qcsgMaxBranches := by
        unfold qcsgMaxBranches; have := Nat.mod_eq_of_lt hNB64; omega
      have hSecLo : 2 ≤ sectors.length := by have := Nat.mod_eq_of_lt hNSec64; omega
      have hSecHi : sectors.length ≤ qcsgMaxSectors := by
        unfold qcsgMaxSectors; have := Nat.mod_eq_of_lt hNSec64; omega
      have hCLo : 2 ≤ cells.length := by have := Nat.mod_eq_of_lt hNC64; omega
      have hCHi : cells.length ≤ qcsgMaxCells := by
        unfold qcsgMaxCells; have := Nat.mod_eq_of_lt hNC64; omega
      have hFLo : 1 ≤ patches.length := by
        have hne : patches.length ≠ 0 := fun h =>
          (by assumption : ¬ BitVec.ofNat 64 meta_.nFaces = 0) (by rw [hNFEq, h]; rfl)
        omega
      have hFHi : patches.length ≤ qcsgMaxFaces := by
        unfold qcsgMaxFaces; have := Nat.mod_eq_of_lt hNF64; omega
      floop_inv (inv := fun (i, ()) ml => m = ml ∧ i.toNat ≤ surfs.length ∧
          ∀ (j : Nat) (hj : j < surfs.length), j < i.toNat →
            (surfs[j]'hj).surfId = j ∧ QcsgSurfOk (surfs[j]'hj))
        (μ := fun (i, ()) => surfs.length - i.toNat)
      · fjump; exact ⟨rfl, by rw [h0N]; exact Nat.zero_le _, fun _ _ hj => by rw [h0N] at hj; omega⟩
      · rename_i _ih hiLe hSPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hiLt : i.toNat < surfs.length := by have := Nat.mod_eq_of_lt hNS64; omega
            have hSRo := qcsgSurfRoArrayAt_at_bv_w hArrSQ.val i hiLt
            have hSid64 := hSRo.1
            have lSid := hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            sym =>
             ql lSid
             ftactic => clear lSid
             fsteps_nogrp
             · ftactic =>
              exact fail6.val fun h => hc <| by
               rw [(h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i.toNat hiLt).1]
               exact qcsg_bv64_ofNat_toNat_eq_w i
             · ftactic =>
              have hSidEq : (surfs[i.toNat]'hiLt).surfId = i.toNat := by
               have hn := congrArg BitVec.toNat hc
               rwa [bv64_ofNat_toNat_qc hSid64] at hn
              apply wp_call_of_spec; apply hChk
              dsimp only [vals, Arg.val, brepQcsgCheckSurfSpec]
              refine ⟨surfs[i.toNat]'hiLt, hSRo, ?_⟩
              intro rc _ hIff
              sym =>
               fsteps_nogrp
               · ftactic =>
                exact fail6.val fun h =>
                 hc (hIff.mpr (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i.toNat hiLt).2)
               · ftactic =>
                have hi1 := bv64_add1_toNat_qc (x := i) (by omega)
                change surfs.length - (i + (1 : BitVec 64)).toNat < surfs.length - i.toNat; omega
               · ftactic =>
                have hSOk := hIff.mp hc
                have hi1 := bv64_add1_toNat_qc (x := i) (by omega)
                refine ⟨rfl, by omega, fun j hj hjlt => ?_⟩
                by_cases hje : j = i.toNat
                · subst hje; exact ⟨hSidEq, hSOk⟩
                · exact hSPrev j hj (by omega)
          · ftactic =>
            have hSAllQ : QcHoldQ (∀ (i : Nat) (hi : i < surfs.length),
             (surfs[i]'hi).surfId = i ∧ QcsgSurfOk (surfs[i]'hi)) := ⟨by
             have hiEq : i.toNat = surfs.length := by have := Nat.mod_eq_of_lt hNS64; omega
             intro j hj; exact hSPrev j hj (by omega)⟩
            clear hSPrev
            apply wp_call_of_spec; apply hCells
            dsimp only [vals, Arg.val, brepQcsgCheckGraphCellsSpec]
            refine ⟨cells, hArrCQ.val, hNCN, ?_⟩
            intro rcC _ hIffC
            rw [hOpN] at hIffC
            sym =>
             fsteps_nogrp
             · ftactic =>
              exact fail6.val fun h =>
               hc (hIffC.mpr h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
             · ftactic =>
              have hCellsOk : QcHoldQ (QcsgCellsProducedOk cells meta_.op) := ⟨hIffC.mp hc⟩
              have hKeptLe : ∀ (j : Nat) (hj : j < cells.length),
               (cells[j]'hj).kept ≤ 1 := fun j hj => by
               rw [(hCellsOk.val.2 j hj).1]
               have := (hCellsOk.val.1.2.2.2 j hj).2.1
               have := (hCellsOk.val.1.2.2.2 j hj).2.2.1
               unfold qssiBoolOpBit; repeat (first | split | omega)
              apply wp_call_of_spec; apply hPatches
              dsimp only [vals, Arg.val, brepQcsgCheckGraphPatchesSpec]
              refine ⟨cells, patches, hArrCQ.val, hNCN, hArrFQ.val, hNFN, hKeptLe, ?_⟩
              intro rcP _ hIffP
              rw [hNSN] at hIffP
              sym =>
               fsteps_nogrp
               · ftactic =>
                exact fail6.val fun h =>
                 hc (hIffP.mpr h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
               · ftactic =>
                have hPAllQ : QcHoldQ (∀ (f : Nat) (hf : f < patches.length),
                 QcsgFacePatchProducedOk cells surfs.length f (patches[f]'hf)) :=
                 ⟨hIffP.mp hc⟩
                sym =>
                 fsteps_nogrp; ftactic =>
                  floop_inv (inv := fun (cur, b, ()) ml => m = ml ∧ b.toNat ≤ branches.length ∧
                    cur.toNat = qcsgBranchSectorPrefix branches b.toNat ∧
                    cur.toNat ≤ sectors.length ∧
                    QcsgGraphBranchPrefix surfs branches sectors patches cells.length b.toNat)
                   (μ := fun (_, b, ()) => branches.length - b.toNat)
                  · fjump; exact ⟨rfl, by rw [h0N]; exact Nat.zero_le _,
                    by rw [h0N]; rfl, by rw [h0N]; exact Nat.zero_le _,
                    fun _ _ hj => by rw [h0N] at hj; omega⟩
                  · rename_i _ih hbLe hCurEq hCurLe hBPrev
                    sym =>
                     fsteps_nogrp
                     · ftactic =>
                      have hbLt : b.toNat < branches.length := by
                       have := Nat.mod_eq_of_lt hNB64; omega
                      let br := branches[b.toNat]'hbLt
                      have hBRo := qcsgBranchRoArrayAt_at_bv hArrBQ.val b hbLt
                      have hBRo' := hBRo
                      obtain ⟨hBid64, hSa64, hSb64, hSf64, hSd64,
                       hIst64, _, _, l0, l1, l2, l3, l4, l5, _, _⟩ := hBRo'
                      sym =>
                       ql l0; ql l1; ql l2; ql l3; ql l4; ql l5
                       ftactic => clear l0 l1 l2 l3 l4 l5
                       fsteps_nogrp
                       · ftactic =>
                        exact fail6.val fun h => hc <| by
                         rw [(h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b.toNat hbLt).1]
                         exact qcsg_bv64_ofNat_toNat_eq_w b
                       · ftactic =>
                        exact fail6.val fun h => by
                         have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.1
                         have := Nat.mod_eq_of_lt hSa64
                         have := Nat.mod_eq_of_lt hNS64; omega
                       · ftactic =>
                        exact fail6.val fun h => by
                         have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.1
                         have := Nat.mod_eq_of_lt hSb64
                         have := Nat.mod_eq_of_lt hNS64; omega
                       · ftactic =>
                        exact fail6.val fun h =>
                         (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.1
                          ((bv64_ofNat_eq_iff_qc hSa64 hSb64).mp hc)
                       · ftactic =>
                        exact fail6.val fun h => by
                         have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                          b.toNat hbLt).2.2.2.2.1
                         have := Nat.mod_eq_of_lt hIst64; omega
                       · ftactic =>
                        exact fail6.val fun h => hc <| by
                         have hSf := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                          b.toNat hbLt).2.2.2.2.2.1
                         apply BitVec.eq_of_toNat_eq
                         rw [bv64_ofNat_toNat_qc hSf64, hCurEq, hSf]
                       · ftactic =>
                        exact fail6.val fun h => by
                         have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                          b.toNat hbLt).2.2.2.2.2.2.1
                         have := Nat.mod_eq_of_lt hSd64; omega
                       · ftactic =>
                        exact fail6.val fun h => by
                         have hSf := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                          b.toNat hbLt).2.2.2.2.2.1
                         have hEnd := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                          b.toNat hbLt).2.2.2.2.2.2.2.1
                         have hSub : (BitVec.ofNat 64 meta_.nSectors -
                          cur).toNat = sectors.length - cur.toNat := by
                          rw [BitVec.toNat_sub, hNSecN]; omega
                         have := Nat.mod_eq_of_lt hSd64; omega
                       · ftactic =>
                        have hBidEq : br.branchId = b.toNat := by
                         have hn := congrArg BitVec.toNat
                          (by assumption : BitVec.ofNat 64 br.branchId = b)
                         rwa [bv64_ofNat_toNat_qc hBid64] at hn
                        have hSaLt : br.surfA < surfs.length := by
                         dsimp only [br]; have := Nat.mod_eq_of_lt hSa64
                         have := Nat.mod_eq_of_lt hNS64; omega
                        have hSbLt : br.surfB < surfs.length := by
                         dsimp only [br]; have := Nat.mod_eq_of_lt hSb64
                         have := Nat.mod_eq_of_lt hNS64; omega
                        have hSaNe : br.surfA ≠ br.surfB := fun h =>
                         (by assumption : ¬ BitVec.ofNat 64 br.surfA =
                          BitVec.ofNat 64 br.surfB) (by rw [h])
                        have hIstLe : br.isTangent ≤ 1 := by
                         dsimp only [br]; have := Nat.mod_eq_of_lt hIst64; omega
                        have hSfEq : br.sectorFirst = qcsgBranchSectorPrefix branches b.toNat := by
                         have hn := congrArg BitVec.toNat
                          (by assumption : BitVec.ofNat 64 br.sectorFirst = cur)
                         rwa [bv64_ofNat_toNat_qc hSf64, hCurEq] at hn
                        have hSdLo : 2 ≤ br.sectorDeg := by
                         dsimp only [br]; have := Nat.mod_eq_of_lt hSd64; omega
                        have hEndLe : br.sectorFirst + br.sectorDeg ≤ sectors.length := by
                         dsimp only [br] at hSfEq ⊢
                         have := Nat.mod_eq_of_lt hNSec64
                         have := Nat.mod_eq_of_lt hSd64; omega
                        apply wp_call_of_spec; apply hRing
                        dsimp only [vals, Arg.val, brepQcsgVerifyBranchRingSpec]
                        refine ⟨br, sectors, patches, hBRo, hArrSecQ.val,
                         hNSecN, hArrFQ.val, hNFN, ?_⟩
                        intro rc _ hIff
                        rw [hNCN] at hIff
                        sym =>
                         fsteps_nogrp
                         · ftactic =>
                          exact fail6.val fun h => hc (hIff.mpr
                           (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                            b.toNat hbLt).2.2.2.2.2.2.2.2)
                         · ftactic =>
                          have hb1 := bv64_add1_toNat_qc (x := b) (by omega)
                          change branches.length - (b + (1 : BitVec 64)).toNat <
                           branches.length - b.toNat; omega
                         · ftactic =>
                          have hRingOk := hIff.mp hc
                          have hCur1 : (cur + BitVec.ofNat 64 br.sectorDeg).toNat
                           = qcsgBranchSectorPrefix branches (b.toNat + 1) := by
                           rw [BitVec.toNat_add, bv64_ofNat_toNat_qc hSd64,
                            Nat.mod_eq_of_lt (by omega), hCurEq,
                            qcsgBranchSectorPrefix,
                            List.getElem?_eq_getElem hbLt]
                          have hb1 := bv64_add1_toNat_qc (x := b) (by omega)
                          refine ⟨rfl, by omega, by rw [hb1]; exact hCur1,
                           by
                             rw [hCur1, qcsgBranchSectorPrefix, List.getElem?_eq_getElem hbLt]
                             dsimp only [br] at hSfEq hEndLe; rw [← hSfEq]; omega,
                           fun j hj hjlt => ?_⟩
                          by_cases hje : j = b.toNat
                          · subst hje
                            exact ⟨hBidEq, hSaLt, hSbLt, hSaNe, hIstLe,
                             hSfEq, hSdLo, hEndLe, hRingOk⟩
                          · exact hBPrev j hj (by omega)
                     · ftactic =>
                      have hbEq : b.toNat = branches.length := by
                       have := Nat.mod_eq_of_lt hNB64; omega
                      rw [hbEq] at hCurEq
                      exact fail6.val fun h => hc <| by
                       apply BitVec.eq_of_toNat_eq
                       rw [hCurEq, hNSecN]
                       exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                     · ftactic =>
                      have hbEq : b.toNat = branches.length := by
                       have := Nat.mod_eq_of_lt hNB64; omega
                      rw [hbEq] at hCurEq
                      have hTot : qcsgBranchSectorPrefix branches
                       branches.length = sectors.length := by
                       have hn := congrArg BitVec.toNat hc
                       rwa [hCurEq, hNSecN] at hn
                      exact hQ.val 1#64 (Or.inl rfl) ⟨fun _ => ⟨hNSEq, hNBEq, hNSecEq, hNCEq, hNFEq,
                        hOpLe, hFlEq, hSLo, hSHi, hBLo, hBHi, hSecLo,
                        hSecHi, hCLo, hCHi, hFLo, hFHi, hSAllQ.val,
                        hCellsOk.val, hPAllQ.val,
                        fun j hj => hBPrev j hj (by omega), hTot⟩,
                       fun _ => rfl⟩

#assert_std3 brep_qcsg_verify_produced_graph_wp

/-! ## 6. Closed `SegCert`, `ModuleOk`, & `QbeUnit` (`brepQuadricCsgProdUnit`) -/

@[expose] public def brepQuadricCsgProdEnv : Env := Env.ofTable brepQuadricCsgProdSpecs

public theorem brepQuadricCsgProdSegCert :
  SegCert [] brepQuadricCsgProd_fns brepQuadricCsgProdSpecs := by
  intro Γ _ hOwn
  have hChk : Γ.Has "brep_qcsg_check_surf" brepQcsgCheckSurfSpec :=
    hOwn.has (e := ⟨"brep_qcsg_check_surf", [i64], [i64], brepQcsgCheckSurfSpec, false⟩)
      (by simp [brepQuadricCsgProdSpecs]) (by xfree)
  have hSgn : Γ.Has "brep_qcsg_eval_surf_sign" brepQcsgEvalSurfSignSpec :=
    hOwn.has (e := ⟨"brep_qcsg_eval_surf_sign", [i64, i64, i64, i64], [i64],
      brepQcsgEvalSurfSignSpec, false⟩) (by simp [brepQuadricCsgProdSpecs]) (by xfree)
  have hPqPC : Γ.Has "brep_qcsg_pq_plane_cyl" brepQcsgPqPlaneCylSpec :=
    hOwn.has (e := ⟨"brep_qcsg_pq_plane_cyl", [i64, i64, i64], [i64],
      brepQcsgPqPlaneCylSpec, false⟩) (by simp [brepQuadricCsgProdSpecs]) (by xfree)
  have hPqCo : Γ.Has "brep_qcsg_pq_cone" brepQcsgPqConeSpec :=
    hOwn.has (e := ⟨"brep_qcsg_pq_cone", [i64, i64, i64], [i64],
      brepQcsgPqConeSpec, false⟩) (by simp [brepQuadricCsgProdSpecs]) (by xfree)
  have hPqST : Γ.Has "brep_qcsg_pq_sph_tor" brepQcsgPqSphTorSpec :=
    hOwn.has (e := ⟨"brep_qcsg_pq_sph_tor", [i64, i64, i64], [i64],
      brepQcsgPqSphTorSpec, false⟩) (by simp [brepQuadricCsgProdSpecs]) (by xfree)
  have hPq : Γ.Has "brep_qcsg_classify_plane_quadric" brepQcsgClassifyPlaneQuadricSpec :=
    hOwn.has (e := ⟨"brep_qcsg_classify_plane_quadric", [i64, i64, i64], [i64],
      brepQcsgClassifyPlaneQuadricSpec, false⟩) (by simp [brepQuadricCsgProdSpecs]) (by xfree)
  have hCcCyl : Γ.Has "brep_qcsg_cc_cyl" brepQcsgCcCylSpec :=
    hOwn.has (e := ⟨"brep_qcsg_cc_cyl", [i64, i64, i64, i64, i64], [i64],
      brepQcsgCcCylSpec, false⟩) (by simp [brepQuadricCsgProdSpecs]) (by xfree)
  have hCcSph : Γ.Has "brep_qcsg_cc_sph" brepQcsgCcSphSpec :=
    hOwn.has (e := ⟨"brep_qcsg_cc_sph", [i64, i64, i64, i64, i64], [i64],
      brepQcsgCcSphSpec, false⟩) (by simp [brepQuadricCsgProdSpecs]) (by xfree)
  have hCcTC : Γ.Has "brep_qcsg_cc_tor_cone" brepQcsgCcTorConeSpec :=
    hOwn.has (e := ⟨"brep_qcsg_cc_tor_cone", [i64, i64, i64, i64, i64], [i64],
      brepQcsgCcTorConeSpec, false⟩) (by simp [brepQuadricCsgProdSpecs]) (by xfree)
  have hCmp : Γ.Has "brep_qcsg_sector_jet_cmp" brepQcsgSectorJetCmpSpec :=
    hOwn.has (e := ⟨"brep_qcsg_sector_jet_cmp", [i64, i64], [i64],
      brepQcsgSectorJetCmpSpec, false⟩) (by simp [brepQuadricCsgProdSpecs]) (by xfree)
  have hSecChk : Γ.Has "brep_qcsg_check_sec_entry" brepQcsgCheckSecEntrySpec :=
    hOwn.has (e := ⟨"brep_qcsg_check_sec_entry", [i64, i64, i64, i64], [i64],
      brepQcsgCheckSecEntrySpec, false⟩) (by simp [brepQuadricCsgProdSpecs]) (by xfree)
  have hAdj : Γ.Has "brep_qcsg_check_ring_adj" brepQcsgCheckRingAdjSpec :=
    hOwn.has (e := ⟨"brep_qcsg_check_ring_adj", [i64, i64, i64], [i64],
      brepQcsgCheckRingAdjSpec, false⟩) (by simp [brepQuadricCsgProdSpecs]) (by xfree)
  have hDecompChk : Γ.Has "brep_qcsg_decomp_check_ring" brepQcsgDecompCheckRingSpec :=
    hOwn.has (e := ⟨"brep_qcsg_decomp_check_ring", [i64, i64, i64, i64, i64, i64], [i64],
      brepQcsgDecompCheckRingSpec, false⟩) (by simp [brepQuadricCsgProdSpecs]) (by xfree)
  have hRing : Γ.Has "brep_qcsg_verify_branch_ring" brepQcsgVerifyBranchRingSpec :=
    hOwn.has (e := ⟨"brep_qcsg_verify_branch_ring", [i64, i64, i64, i64, i64, i64], [i64],
      brepQcsgVerifyBranchRingSpec, false⟩) (by simp [brepQuadricCsgProdSpecs]) (by xfree)
  have hGCells : Γ.Has "brep_qcsg_check_graph_cells" brepQcsgCheckGraphCellsSpec :=
    hOwn.has (e := ⟨"brep_qcsg_check_graph_cells", [i64, i64, i64], [i64],
      brepQcsgCheckGraphCellsSpec, false⟩) (by simp [brepQuadricCsgProdSpecs]) (by xfree)
  have hGPatches : Γ.Has "brep_qcsg_check_graph_patches" brepQcsgCheckGraphPatchesSpec :=
    hOwn.has (e := ⟨"brep_qcsg_check_graph_patches", [i64, i64, i64, i64, i64], [i64],
      brepQcsgCheckGraphPatchesSpec, false⟩) (by simp [brepQuadricCsgProdSpecs]) (by xfree)
  simp only [TableImpl, brepQuadricCsgProd_fns, brepQuadricCsgProdSpecs]
  exact ⟨ ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_check_surf_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_eval_surf_sign_wp Γ hChk⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_eval_surf_grad_wp Γ hSgn⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_point_in_analytic_solid_wp Γ hSgn⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_pq_plane_cyl_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_pq_cone_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_pq_sph_tor_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_classify_plane_quadric_wp Γ hChk hPqPC hPqCo hPqST⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_cc_cyl_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_cc_sph_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_cc_tor_cone_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_classify_ssi_pair_wp Γ hChk hPq hCcCyl hCcSph hCcTC⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_sector_jet_cmp_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_sort_branch_sectors_wp Γ hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_produce_bool_3cells_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_extract_bool_faces_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_check_sec_entry_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_check_ring_adj_wp Γ hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_decomp_check_ring_wp Γ hSecChk hAdj⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_decompose_cellular_shells_wp Γ hDecompChk⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_verify_branch_ring_wp Γ hSecChk hAdj⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_check_graph_cells_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_check_graph_patches_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_qcsg_verify_produced_graph_wp Γ hChk hGCells hGPatches hRing⟩,
    trivial⟩

public theorem brepQuadricCsgProdMod_checkAcyclic :
  brepQuadricCsgProdMod.checkAcyclic = true := by
  decide +kernel

public theorem brepQuadricCsgProd_allFns_wf :
  AllFns Fn.Wf brepQuadricCsgProdMod.fns := by
  simp only [AllFns, brepQuadricCsgProdMod, brepQuadricCsgProd_fns]
  exact ⟨brep_qcsg_check_surf_wf, brep_qcsg_eval_surf_sign_wf,
    brep_qcsg_eval_surf_grad_wf, brep_qcsg_point_in_analytic_solid_wf,
    brep_qcsg_pq_plane_cyl_wf, brep_qcsg_pq_cone_wf, brep_qcsg_pq_sph_tor_wf,
    brep_qcsg_classify_plane_quadric_wf, brep_qcsg_cc_cyl_wf, brep_qcsg_cc_sph_wf,
    brep_qcsg_cc_tor_cone_wf, brep_qcsg_classify_ssi_pair_wf,
    brep_qcsg_sector_jet_cmp_wf, brep_qcsg_sort_branch_sectors_wf,
    brep_qcsg_produce_bool_3cells_wf, brep_qcsg_extract_bool_faces_wf,
    brep_qcsg_check_sec_entry_wf, brep_qcsg_check_ring_adj_wf, brep_qcsg_decomp_check_ring_wf,
    brep_qcsg_decompose_cellular_shells_wf, brep_qcsg_verify_branch_ring_wf,
    brep_qcsg_check_graph_cells_wf, brep_qcsg_check_graph_patches_wf,
    brep_qcsg_verify_produced_graph_wf, trivial⟩

public theorem brepQuadricCsgProdSpecs_sigs :
  brepQuadricCsgProdSpecs.map SpecEntry.sig = brepQuadricCsgProdMod.fns.map Fn.sig := by
  rfl

public theorem brepQuadricCsgProdMod_ok :
  ModuleOk brepQuadricCsgProdEnv brepQuadricCsgProdMod :=
  ModuleOk.ofCanonicalSigs brepQuadricCsgProdMod_checkAcyclic brepQuadricCsgProd_allFns_wf
    brepQuadricCsgProdSpecs_sigs fun Γ hSat => brepQuadricCsgProdSegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def brepQuadricCsgProdUnit : QbeUnit :=
  ⟨brepQuadricCsgProdMod, brepQuadricCsgProdEnv, brepQuadricCsgProdMod_ok⟩

#assert_std3 brepQuadricCsgProdEnv
#assert_std3 brepQuadricCsgProdSegCert
#assert_std3 brepQuadricCsgProdMod_checkAcyclic
#assert_std3 brepQuadricCsgProd_allFns_wf
#assert_std3 brepQuadricCsgProdSpecs_sigs
#assert_std3 brepQuadricCsgProdMod_ok
#assert_std3 brepQuadricCsgProdUnit

end LeanQbe.T.Examples.BRep.Proofs
