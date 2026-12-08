/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Lib.WireDecode
import LeanQbe.T.Examples.Sundance.Proofs.Lib.WireLemmas
import Init.Omega

/-!
# Forward `PROB`/`CERT` Validation, Step-Cursor & Sub-Payload Bridges (`WireCert`)

Pure `<= std3` forward-decoding theorems bridging the C0 validators in `Check/Validate.lean`
and step/payload cursors directly to `Sundance.Ref.Wire` & `Sundance.Spec.Check`:
1. Exact opcode-range bridges for `sc_is_valid_node_op`, `sc_is_valid_step_op`,
   `isTseitinStepOp`, `isDtStepOp`, `isQuantStepOp`, and `routeAuxSubKind`.
2. Forward `decodeProbBytes?_of_checks` (`ProbDagWf`) and `decodeCertBytes?_of_checks`
   (`CertDagWf`, including `resolveSort` & `dagNodeChildIds` preservation under `extendDag`).
3. `decodeSteps?_stepWordOff`: exact step cursor correspondence between `stepWordOff`
   (`sc_find_step_off` / main replay loop) and `cert.steps[s]?`.
4. `decodeBbTree?_of_valid` and `decodeLitMap?_of_valid` for `subLia` and `subLrat`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.Lib

open LeanQbe.T
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check

@[expose] public section

/-! ## 1. Pure Range Predicates Matching `sc_is_valid_node_op` / `sc_is_valid_step_op` -/

/-- Exact Boolean predicate computed by `sc_is_valid_node_op`. -/
def scValidNodeOp (op : Nat) : Bool :=
  (op ≤ 0x000F) ||
  (0x0020 ≤ op && op ≤ 0x003E) ||
  (0x0040 ≤ op && op ≤ 0x006E) ||
  (0x0080 ≤ op && op ≤ 0x0082) ||
  (0x0090 ≤ op && op ≤ 0x0095) ||
  (0x00A0 ≤ op && op ≤ 0x00A4) ||
  (0x00B0 ≤ op && op ≤ 0x00D5)

/-- Exact Boolean predicate computed by `sc_is_valid_step_op`. -/
def scValidStepOp (opc : Nat) : Bool :=
  (0x0001 ≤ opc && opc ≤ 0x0004) ||
  (0x0010 ≤ opc && opc ≤ 0x001A) ||
  (0x0020 ≤ opc && opc ≤ 0x003C) ||
  (0x0040 ≤ opc && opc ≤ 0x0054) ||
  (0x0060 ≤ opc && opc ≤ 0x0064) ||
  (0x0070 ≤ opc && opc ≤ 0x0073) ||
  (0x0080 ≤ opc && opc ≤ 0x0088) ||
  (0x0090 ≤ opc && opc ≤ 0x0099) ||
  (0x00A0 ≤ opc && opc ≤ 0x00AC) ||
  (0x00B0 ≤ opc && opc ≤ 0x00B3) ||
  (0x00C0 ≤ opc && opc ≤ 0x00CE) ||
  (0x00D0 ≤ opc && opc ≤ 0x00D9) ||
  (0x00E0 ≤ opc && opc ≤ 0x00E9)

/-- Header reconstructed from `bs` via `rd32Bs` (matching `ProbHeader.ofWords?`). -/
def probHdrFromBs (bs : List UInt8) : ProbHeader :=
  { magic     := rd32Bs bs 0
    version   := rd32Bs bs 4
    nSorts    := rd32Bs bs 8
    nSyms     := rd32Bs bs 12
    nNodes    := rd32Bs bs 16
    nPool     := rd32Bs bs 20
    nLit      := rd32Bs bs 24
    nAsserts  := rd32Bs bs 28
    nLemmas   := rd32Bs bs 32
    nDt       := rd32Bs bs 36
    probBytes := rd32Bs bs 40
    romBytes  := rd32Bs bs 44
    reserved0 := rd32Bs bs 48
    reserved1 := rd32Bs bs 52
    reserved2 := rd32Bs bs 56
    reserved3 := rd32Bs bs 60 }

/-- Header reconstructed from `bs` via `rd32Bs` (matching `CertHeader.ofWords?`). -/
def certHdrFromBs (bs : List UInt8) : CertHeader :=
  { magic     := rd32Bs bs 0
    version   := rd32Bs bs 4
    nSortsX   := rd32Bs bs 8
    nSymsX    := rd32Bs bs 12
    nNodesX   := rd32Bs bs 16
    nPoolX    := rd32Bs bs 20
    nLitX     := rd32Bs bs 24
    nSteps    := rd32Bs bs 28
    stepWords    := rd32Bs bs 32
    maxDepth     := rd32Bs bs 36
    scratchBytes := rd32Bs bs 40
    auxBytes     := rd32Bs bs 44
    reserved0    := rd32Bs bs 48
    reserved1    := rd32Bs bs 52
    reserved2    := rd32Bs bs 56
    reserved3    := rd32Bs bs 60 }

/-- Wire validity predicate for `PROB.NODE` checked by `sc_validate_prob_nodes`. -/
def ProbNodesWireValid (bs : List UInt8) (nodeOff poolOff nSorts nNodes nPool : Nat) : Prop :=
  ∀ i < nNodes,
    let roff := nodeOff + 16 * i
    let a0 := (rd32Bs bs roff).toNat
    let a1 := (rd32Bs bs (roff + 4)).toNat
    let w2 := rd32Bs bs (roff + 8)
    let op := w2.toUInt16.toNat
    let ar := (w2 >>> 16).toUInt16.toNat
    let sid := (rd32Bs bs (roff + 12)).toNat
    ar ≤ 6 ∧ scValidNodeOp op = true ∧ sid < nSorts ∧
    (ar = 1 → a0 < i) ∧
    (ar = 2 → a0 < i ∧ a1 < i) ∧
    (ar = 3 → a0 + a1 ≤ nPool ∧
      ∀ k < a1, (rd32Bs bs (poolOff + 4 * (a0 + k))).toNat < i) ∧
    (ar = 6 → a0 + a1 ≤ nPool ∧
      ∀ k, 1 ≤ k → k < a1 → (rd32Bs bs (poolOff + 4 * (a0 + k))).toNat < i)

/-- Wire validity predicate for `CERT.NODEX` checked by `sc_validate_cert_nodes`
(0-based `CERT.POOLX` and `CERT.LITX` slices). -/
def CertNodesWireValid (certBs : List UInt8)
    (nxOff pxOff nPNodes nNx nPx nLx totSorts : Nat) : Prop :=
  ∀ j < nNx,
    let roff := nxOff + 16 * j
    let a0 := (rd32Bs certBs roff).toNat
    let a1 := (rd32Bs certBs (roff + 4)).toNat
    let w2 := rd32Bs certBs (roff + 8)
    let op := w2.toUInt16.toNat
    let ar := (w2 >>> 16).toUInt16.toNat
    let sid := (rd32Bs certBs (roff + 12)).toNat
    let gid := nPNodes + j
    ar ≤ 6 ∧ scValidNodeOp op = true ∧ sid < totSorts ∧
    (ar = 1 → a0 < gid) ∧
    (ar = 2 → a0 < gid ∧ a1 < gid) ∧
    (ar = 3 → a0 + a1 ≤ nPx ∧ ∀ k < a1, (rd32Bs certBs (pxOff + 4 * (a0 + k))).toNat < gid) ∧
    (ar = 4 → a0 + a1 ≤ nLx) ∧
    (ar = 6 → a0 + a1 ≤ nPx ∧
      ∀ k, 1 ≤ k → k < a1 → (rd32Bs certBs (pxOff + 4 * (a0 + k))).toNat < gid)

/-- Inductive predicate matching the exact inner `while (c < n_ctors)` loop of `sc_validate_dt`. -/
def DtCtorsWireOk (ws : Array UInt32) : Nat → Nat → Nat → Prop
  | 0, pos, posEnd => pos = posEnd ∧ posEnd ≤ ws.size
  | k + 1, pos, posEnd =>
    pos + 2 ≤ ws.size ∧
    let nSels := (ws.getD (pos + 1) 0).toNat
    pos + 2 + nSels ≤ ws.size ∧
    DtCtorsWireOk ws k (pos + 2 + nSels) posEnd

end -- @[expose] public section

public section

/-! ## 2. Opcode-Range Bridges (`sc_is_valid_node_op` / `sc_is_valid_step_op`) -/

private theorem fin_block_check (P : Nat → Prop) (lo len : Nat)
    (h : ∀ k : Fin len, P (lo + k.val)) {n : Nat} (hlo : lo ≤ n) (hhi : n < lo + len) : P n := by
  have := h ⟨n - lo, by omega⟩
  rwa [show lo + (n - lo) = n by omega] at this

theorem scValidNodeOp_imp_isSome {op : UInt16} (h : scValidNodeOp op.toNat = true) :
    (NodeOp.ofUInt16? op).isSome = true := by
  let P : Nat → Prop := fun n => (NodeOp.ofUInt16? (UInt16.ofNat n)).isSome = true
  rw [← @UInt16.ofNat_toNat op]
  change P op.toNat
  unfold scValidNodeOp at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((((h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact fin_block_check P 0x0000 16 (by decide) (by omega) (by omega)
  · exact fin_block_check P 0x0020 31 (by decide) h1 (by omega)
  · exact fin_block_check P 0x0040 47 (by decide) h1 (by omega)
  · exact fin_block_check P 0x0080 3 (by decide) h1 (by omega)
  · exact fin_block_check P 0x0090 6 (by decide) h1 (by omega)
  · exact fin_block_check P 0x00A0 5 (by decide) h1 (by omega)
  · exact fin_block_check P 0x00B0 38 (by decide) h1 (by omega)

theorem scValidStepOp_imp_isSome {opc : UInt16} (h : scValidStepOp opc.toNat = true) :
    (StepOp.ofUInt16? opc).isSome = true := by
  let P : Nat → Prop := fun n => (StepOp.ofUInt16? (UInt16.ofNat n)).isSome = true
  rw [← @UInt16.ofNat_toNat opc]
  change P opc.toNat
  unfold scValidStepOp at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with
    ((((((((((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) |
      ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
  · exact fin_block_check P 0x0001 4 (by decide) h1 (by omega)
  · exact fin_block_check P 0x0010 11 (by decide) h1 (by omega)
  · exact fin_block_check P 0x0020 29 (by decide) h1 (by omega)
  · exact fin_block_check P 0x0040 21 (by decide) h1 (by omega)
  · exact fin_block_check P 0x0060 5 (by decide) h1 (by omega)
  · exact fin_block_check P 0x0070 4 (by decide) h1 (by omega)
  · exact fin_block_check P 0x0080 9 (by decide) h1 (by omega)
  · exact fin_block_check P 0x0090 10 (by decide) h1 (by omega)
  · exact fin_block_check P 0x00A0 13 (by decide) h1 (by omega)
  · exact fin_block_check P 0x00B0 4 (by decide) h1 (by omega)
  · exact fin_block_check P 0x00C0 15 (by decide) h1 (by omega)
  · exact fin_block_check P 0x00D0 10 (by decide) h1 (by omega)
  · exact fin_block_check P 0x00E0 10 (by decide) h1 (by omega)

theorem isTseitinStepOp_of_range {opc : UInt16}
    (hlo : 0x0040 ≤ opc.toNat) (hhi : opc.toNat ≤ 0x0054) :
    ∃ op, StepOp.ofUInt16? opc = some op ∧ isTseitinStepOp op = true := by
  have hb : ∀ k : Fin 21,
      ((StepOp.ofUInt16? (UInt16.ofNat (0x0040 + k.val))).map isTseitinStepOp) = some true := by
    decide
  have h1 := fin_block_check
    (fun n => (StepOp.ofUInt16? (UInt16.ofNat n)).map isTseitinStepOp = some true)
    0x0040 21 hb hlo (by omega)
  rw [@UInt16.ofNat_toNat opc] at h1
  cases hop : StepOp.ofUInt16? opc with
  | none => rw [hop] at h1; cases h1
  | some op => rw [hop] at h1; exact ⟨op, rfl, Option.some.inj h1⟩

theorem isDtStepOp_of_range {opc : UInt16}
    (hlo : 0x00D0 ≤ opc.toNat) (hhi : opc.toNat ≤ 0x00D8) (hne : opc.toNat ≠ 0x00D5) :
    ∃ op, StepOp.ofUInt16? opc = some op ∧ isDtStepOp op = true := by
  have hb : ∀ k : Fin 9,
      0x00D0 + k.val = 0x00D5 ∨
      ((StepOp.ofUInt16? (UInt16.ofNat (0x00D0 + k.val))).map isDtStepOp) = some true := by
    decide
  have h1 := fin_block_check
    (fun n => n = 0x00D5 ∨ (StepOp.ofUInt16? (UInt16.ofNat n)).map isDtStepOp = some true)
    0x00D0 9 hb hlo (by omega)
  rcases h1 with heq | h1
  · exact absurd heq hne
  · rw [@UInt16.ofNat_toNat opc] at h1
    cases hop : StepOp.ofUInt16? opc with
    | none => rw [hop] at h1; cases h1
    | some op => rw [hop] at h1; exact ⟨op, rfl, Option.some.inj h1⟩

theorem isQuantStepOp_of_range {opc : UInt16}
    (hlo : 0x00C0 ≤ opc.toNat) (hhi : opc.toNat ≤ 0x00C2) :
    ∃ op, StepOp.ofUInt16? opc = some op ∧ isQuantStepOp op = true := by
  have hb : ∀ k : Fin 3,
      ((StepOp.ofUInt16? (UInt16.ofNat (0x00C0 + k.val))).map isQuantStepOp) = some true := by
    decide
  have h1 := fin_block_check
    (fun n => (StepOp.ofUInt16? (UInt16.ofNat n)).map isQuantStepOp = some true)
    0x00C0 3 hb hlo (by omega)
  rw [@UInt16.ofNat_toNat opc] at h1
  cases hop : StepOp.ofUInt16? opc with
  | none => rw [hop] at h1; cases h1
  | some op => rw [hop] at h1; exact ⟨op, rfl, Option.some.inj h1⟩

/-! ## 3. Section Layout Bounds & `ProbHeader` / `CertHeader` Bridges -/

theorem probLayout_bounds (hdr : ProbHeader) :
    let lay := hdr.layout
    64 = lay.sortOff ∧
    lay.sortOff + 16 * hdr.nSorts.toNat ≤ lay.symOff ∧
    lay.symOff + 16 * hdr.nSyms.toNat ≤ lay.nodeOff ∧
    lay.nodeOff + 16 * hdr.nNodes.toNat ≤ lay.poolOff ∧
    lay.poolOff + 4 * hdr.nPool.toNat ≤ lay.litOff ∧
    lay.litOff + 8 * hdr.nLit.toNat ≤ lay.assertOff ∧
    lay.assertOff + 4 * hdr.nAsserts.toNat ≤ lay.lemmaOff ∧
    lay.lemmaOff + 4 * hdr.nLemmas.toNat ≤ lay.dtOff ∧
    lay.dtOff + 4 * hdr.nDt.toNat ≤ lay.totalBytes := by
  simp only [ProbHeader.layout, probHeaderBytes, recordBytes]
  refine ⟨trivial,
    by simpa [Nat.mul_comm] using Cpc.Wire.align8_ge _,
    by simpa [Nat.mul_comm] using Cpc.Wire.align8_ge _,
    by simpa [Nat.mul_comm] using Cpc.Wire.align8_ge _,
    by simpa [Nat.mul_comm] using Cpc.Wire.align8_ge _,
    by simpa [Nat.mul_comm] using Cpc.Wire.align8_ge _,
    by simpa [Nat.mul_comm] using Cpc.Wire.align8_ge _,
    by simpa [Nat.mul_comm] using Cpc.Wire.align8_ge _,
    by simpa [Nat.mul_comm] using Cpc.Wire.align8_ge _⟩

theorem certLayout_bounds (hdr : CertHeader) :
    let lay := hdr.layout
    64 = lay.sortXOff ∧
    lay.sortXOff + 16 * hdr.nSortsX.toNat ≤ lay.symXOff ∧
    lay.symXOff + 16 * hdr.nSymsX.toNat ≤ lay.nodeXOff ∧
    lay.nodeXOff + 16 * hdr.nNodesX.toNat ≤ lay.poolXOff ∧
    lay.poolXOff + 4 * hdr.nPoolX.toNat ≤ lay.litXOff ∧
    lay.litXOff + 8 * hdr.nLitX.toNat ≤ lay.stepOff ∧
    lay.stepOff + 4 * hdr.stepWords.toNat ≤ lay.auxOff ∧
    lay.auxOff + hdr.auxBytes.toNat ≤ lay.totalBytes := by
  simp only [CertHeader.layout, certHeaderBytes, recordBytes]
  refine ⟨trivial,
    by simpa [Nat.mul_comm] using Cpc.Wire.align8_ge _,
    by simpa [Nat.mul_comm] using Cpc.Wire.align8_ge _,
    by simpa [Nat.mul_comm] using Cpc.Wire.align8_ge _,
    by simpa [Nat.mul_comm] using Cpc.Wire.align8_ge _,
    by simpa [Nat.mul_comm] using Cpc.Wire.align8_ge _,
    by simpa [Nat.mul_comm] using Cpc.Wire.align8_ge _,
    Cpc.Wire.align8_ge _⟩

theorem probHeader_ofWords?_of_bs (bs : List UInt8) (h64 : 64 ≤ bs.length) :
    ∃ hdrWs, decodeU32Array? bs 0 probHeaderWords = some hdrWs ∧
      ProbHeader.ofWords? hdrWs = some (probHdrFromBs bs) := by
  have hdec := decodeU32Array?_of_le bs 0 probHeaderWords (by simp [probHeaderWords]; omega)
  refine ⟨_, hdec, ?_⟩
  unfold ProbHeader.ofWords?
  simp only [List.size_toArray, List.length_map, List.length_range, probHeaderWords, ↓reduceDIte]
  rfl

theorem certHeader_ofWords?_of_bs (bs : List UInt8) (h64 : 64 ≤ bs.length) :
    ∃ hdrWs, decodeU32Array? bs 0 certHeaderWords = some hdrWs ∧
      CertHeader.ofWords? hdrWs = some (certHdrFromBs bs) := by
  have hdec := decodeU32Array?_of_le bs 0 certHeaderWords (by simp [certHeaderWords]; omega)
  refine ⟨_, hdec, ?_⟩
  unfold CertHeader.ofWords?
  simp only [List.size_toArray, List.length_map, List.length_range, certHeaderWords, ↓reduceDIte]
  rfl

/-! ## 4. `PROB.DT` Forward Construction from `sc_validate_dt` -/

theorem decodeDtCtorsAux_of_wireOk (ws : Array UInt32) :
    ∀ k pos posEnd acc,
      DtCtorsWireOk ws k pos posEnd →
      ∃ ctors, decodeDtCtorsAux ws k pos acc = some (ctors, posEnd)
  | 0, pos, posEnd, acc, h => by
    rcases h with ⟨rfl, _⟩
    exact ⟨acc.reverse.toArray, rfl⟩
  | k + 1, pos, posEnd, acc, ⟨h2, hle, hrest⟩ => by
    have h1 : pos + 1 < ws.size := by omega
    have hg : ws.getD (pos + 1) 0 = ws[pos + 1] := by simp [h1]
    have hle' : pos + 2 + ws[pos + 1].toNat ≤ ws.size := by simpa [hg] using hle
    have hrest' : DtCtorsWireOk ws k (pos + 2 + ws[pos + 1].toNat) posEnd := by
      simpa [hg] using hrest
    obtain ⟨ctors, hct⟩ := decodeDtCtorsAux_of_wireOk ws k (pos + 2 + ws[pos + 1].toNat)
      posEnd (⟨ws[pos], ws.extract (pos + 2) (pos + 2 + ws[pos + 1].toNat)⟩ :: acc) hrest'
    refine ⟨ctors, ?_⟩
    unfold decodeDtCtorsAux decodeSymSlice?
    simp only [h1, ↓reduceDIte, hle', ↓reduceIte, hct]

theorem dtCtorsWireOk_ge (ws : Array UInt32) :
    ∀ k pos posEnd, DtCtorsWireOk ws k pos posEnd → pos ≤ posEnd ∧ posEnd ≤ ws.size
  | 0, pos, posEnd, h => by rcases h with ⟨rfl, hsz⟩; exact ⟨Nat.le_refl _, hsz⟩
  | k + 1, pos, posEnd, ⟨_, _, hrest⟩ => by
    obtain ⟨h1, h2⟩ := dtCtorsWireOk_ge ws k _ posEnd hrest
    exact ⟨by omega, h2⟩

theorem dtValidFrom_fuel_mono (ws : Array UInt32) :
    ∀ f1 f2 pos, f1 ≤ f2 → DtValidFrom ws f1 pos → DtValidFrom ws f2 pos
  | 0, f2, pos, _, h => by
    simp only [DtValidFrom] at h
    cases f2 with
    | zero => exact h
    | succ _ => exact Or.inl h
  | f1 + 1, 0, _, hle, _ => by omega
  | f1 + 1, f2 + 1, pos, hle, h => by
    rcases h with rfl | ⟨h2, pos', hlt, hsz, hct, hrest⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h2, pos', hlt, hsz, hct, dtValidFrom_fuel_mono ws f1 f2 pos' (by omega) hrest⟩

/-- Any well-framed DT stream starting at `pos` finishes within `ws.size - pos` fuel steps. -/
theorem dtValidFrom_of_loop (ws : Array UInt32) (pos : Nat) :
    ∀ (steps : Nat),
      (∀ (p : Nat), p ≤ ws.size →
        (p = ws.size ∨
          ∃ pos', p + 2 ≤ ws.size ∧
            DtCtorsWireOk ws (ws.getD (p + 1) 0).toNat (p + 2) pos' ∧
            pos' ≤ ws.size)) →
      ws.size - pos ≤ steps →
      pos ≤ ws.size →
      DtValidFrom ws steps pos := by
  intro steps hstep
  induction steps generalizing pos with
  | zero =>
    intro hle hpos
    simp only [DtValidFrom]; omega
  | succ k ih =>
    intro hle hpos
    rcases hstep pos hpos with rfl | ⟨pos', h2, hctOk, hpos'⟩
    · exact Or.inl rfl
    · obtain ⟨hge, _⟩ := dtCtorsWireOk_ge ws _ (pos + 2) pos' hctOk
      obtain ⟨ctors, hct⟩ := decodeDtCtorsAux_of_wireOk ws _ (pos + 2) pos' [] hctOk
      exact Or.inr ⟨h2, pos', by omega, hpos', ⟨ctors, hct⟩,
        ih pos' (by omega) hpos'⟩

/-! ## 5. Forward `decodeProbBytes?_of_checks` (`ProbDagWf`) -/

private theorem dagNodeChildIds_prob_lt {dag : DagTable} {i : Nat} {n : NodeRec}
    (ha0 : n.ar = .inline1 → n.a0.toNat < i)
    (ha2 : n.ar = .inline2 → n.a0.toNat < i ∧ n.a1.toNat < i)
    (hap : n.ar = .pooled →
      n.a0.toNat + n.a1.toNat ≤ dag.pool.size ∧
      ∀ k < n.a1.toNat, (dag.pool.getD (n.a0.toNat + k) 0).toNat < i)
    (has : n.ar = .symApp →
      n.a0.toNat + n.a1.toNat ≤ dag.pool.size ∧
      ∀ k, 1 ≤ k → k < n.a1.toNat → (dag.pool.getD (n.a0.toNat + k) 0).toNat < i) :
    ∀ c ∈ dagNodeChildIds dag n, c < i := by
  intro c hc
  unfold dagNodeChildIds at hc
  cases har : n.ar with
  | inline0 | literal | symRef => simp [har] at hc
  | inline1 =>
    simp only [har, List.mem_singleton] at hc
    subst hc; exact ha0 har
  | inline2 =>
    simp only [har, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact (ha2 har).1
    · exact (ha2 har).2
  | pooled =>
    rw [har] at hc
    obtain ⟨hpb, hall⟩ := hap har
    simp only [List.mem_map] at hc
    obtain ⟨w, hw, rfl⟩ := hc
    rw [Array.mem_toList_iff] at hw
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hw
    have hkLt : k < n.a1.toNat := by simp only [Array.size_extract] at hk; omega
    have hge := hall k hkLt
    have hex : (dag.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat))[k] =
        dag.pool[n.a0.toNat + k]'(by omega) := by simp [Array.getElem_extract]
    rw [hex]; simpa [show n.a0.toNat + k < dag.pool.size by omega] using hge
  | symApp =>
    rw [har] at hc; dsimp only at hc
    obtain ⟨hpb, hargs⟩ := has har
    split at hc
    · rename_i hge1
      simp only [List.mem_map] at hc
      obtain ⟨w, hw, rfl⟩ := hc
      rw [Array.mem_toList_iff] at hw
      obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hw
      have hkLt : k < n.a1.toNat - 1 := by simp only [Array.size_extract] at hk; omega
      have hge := hargs (k + 1) (by omega) (by omega)
      have hex : (dag.pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat))[k] =
          dag.pool[n.a0.toNat + 1 + k]'(by omega) := by simp [Array.getElem_extract]
      rw [hex]
      have hidxEq : dag.pool[n.a0.toNat + 1 + k]'(by omega) =
          dag.pool[n.a0.toNat + (k + 1)]'(by omega) := by congr 1; omega
      rw [hidxEq]
      simpa [show n.a0.toNat + (k + 1) < dag.pool.size by omega] using hge
    · simp at hc

/-- Forward `decodeProbBytes?` + `DagWf` + assertion/lemma bounds from `sc_validate_prob`'s
structural checks (prior to `sc_validate_dt_decls` adding `DtDeclsWf prob`). -/
theorem decodeProbBytes?_of_checks {bs : List UInt8}
    (h64 : 64 ≤ bs.length)
    (hmag : rd32Bs bs 0 = probMagic)
    (hver : rd32Bs bs 4 = formatVersion)
    (hres : rd32Bs bs 48 = 0 ∧ rd32Bs bs 52 = 0 ∧ rd32Bs bs 56 = 0 ∧ rd32Bs bs 60 = 0)
    (hpb : (rd32Bs bs 40).toNat = (probHdrFromBs bs).layout.totalBytes)
    (hlen : bs.length = (probHdrFromBs bs).layout.totalBytes)
    (hsorts : ∀ i < (rd32Bs bs 8).toNat,
      let off := (probHdrFromBs bs).layout.sortOff + 16 * i
      (rd32Bs bs off).toNat = i ∧
      (rd32Bs bs (off + 4)).toNat ≤ 9 ∧
      ((rd32Bs bs (off + 4)).toNat = 3 → 0 < (rd32Bs bs (off + 8)).toNat) ∧
      ((rd32Bs bs (off + 4)).toNat = 4 →
        (rd32Bs bs (off + 8)).toNat < i ∧ (rd32Bs bs (off + 12)).toNat < i) ∧
      ((rd32Bs bs (off + 4)).toNat = 6 → (rd32Bs bs (off + 8)).toNat < i))
    (hsyms : ∀ i < (rd32Bs bs 12).toNat,
      ((rd32Bs bs ((probHdrFromBs bs).layout.symOff + 16 * i + 4)).toUInt8).toNat ≤ 3)
    (hnodes : ProbNodesWireValid bs (probHdrFromBs bs).layout.nodeOff
      (probHdrFromBs bs).layout.poolOff
      (rd32Bs bs 8).toNat (rd32Bs bs 16).toNat (rd32Bs bs 20).toNat)
    (hasserts : ∀ i < (rd32Bs bs 28).toNat,
      (rd32Bs bs ((probHdrFromBs bs).layout.assertOff + 4 * i)).toNat < (rd32Bs bs 16).toNat)
    (hlemmas : ∀ i < (rd32Bs bs 32).toNat,
      (rd32Bs bs ((probHdrFromBs bs).layout.lemmaOff + 4 * i)).toNat < (rd32Bs bs 16).toNat)
    (hdt : DtValidFrom
      (((List.range (rd32Bs bs 36).toNat).map
        (fun i => rd32Bs bs ((probHdrFromBs bs).layout.dtOff + 4 * i))).toArray)
      (rd32Bs bs 36).toNat 0) :
    ∃ prob : SundanceProb,
      decodeProbBytes? bs = some prob ∧
      DagWf (probToDag prob) ∧
      (∀ t ∈ prob.asserts.toList, t.toNat < prob.nodes.size) ∧
      (∀ t ∈ prob.lemmas.toList, t.toNat < prob.nodes.size) ∧
      prob.nodes.size = (rd32Bs bs 16).toNat := by
  let hdr := probHdrFromBs bs
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩ := probLayout_bounds hdr
  have hpb' : hdr.probBytes.toNat = hdr.layout.totalBytes := hpb
  have hlen' : bs.length = hdr.layout.totalBytes := hlen
  have hval : hdr.headerValid = true := by
    simp [ProbHeader.headerValid, hdr, probHdrFromBs, hmag, hver, hres]
  obtain ⟨hdrWs, hhw, hhd⟩ := probHeader_ofWords?_of_bs bs h64
  change ProbHeader.ofWords? hdrWs = some hdr at hhd
  obtain ⟨sorts, hso, hsoSz, hsoGet⟩ := decodeSortRecs?_of_valid bs hdr.layout.sortOff
    hdr.nSorts.toNat (by omega) (fun i hi => (hsorts i hi).2.1)
  obtain ⟨syms, hsy, hsySz, _⟩ := decodeSymRecs?_of_valid bs hdr.layout.symOff
    hdr.nSyms.toNat (by omega) hsyms
  obtain ⟨nodes, hno, hnoSz, hnoGet⟩ := decodeNodeRecs?_of_valid bs hdr.layout.nodeOff
    hdr.nNodes.toNat (by omega) (fun i hi => (hnodes i hi).1)
  have hpo := decodeU32Array?_of_le bs hdr.layout.poolOff hdr.nPool.toNat (by omega)
  have hli := decodeU64Array?_of_le bs hdr.layout.litOff hdr.nLit.toNat (by omega)
  have has := decodeU32Array?_of_le bs hdr.layout.assertOff hdr.nAsserts.toNat (by omega)
  have hle := decodeU32Array?_of_le bs hdr.layout.lemmaOff hdr.nLemmas.toNat (by omega)
  have hdtArr := decodeU32Array?_of_le bs hdr.layout.dtOff hdr.nDt.toNat (by omega)
  let dtRaw :=
    ((List.range hdr.nDt.toNat).map (fun i => rd32Bs bs (hdr.layout.dtOff + 4 * i))).toArray
  obtain ⟨dts, hdts⟩ := decodeDtTableAux_of_dtValidFrom dtRaw hdr.nDt.toNat 0 [] hdt
  have hdts' : decodeDtTable? dtRaw = some dts := by
    unfold decodeDtTable?
    have hsz : dtRaw.size = hdr.nDt.toNat := by simp [dtRaw]
    rw [hsz]; exact hdts
  dsimp only [dtRaw] at hdts'
  let pool :=
    ((List.range hdr.nPool.toNat).map (fun i => rd32Bs bs (hdr.layout.poolOff + 4 * i))).toArray
  let lits :=
    ((List.range hdr.nLit.toNat).map (fun i => rd64Bs bs (hdr.layout.litOff + 8 * i))).toArray
  let asserts :=
    ((List.range hdr.nAsserts.toNat).map
      (fun i => rd32Bs bs (hdr.layout.assertOff + 4 * i))).toArray
  let lemmas :=
    ((List.range hdr.nLemmas.toNat).map (fun i => rd32Bs bs (hdr.layout.lemmaOff + 4 * i))).toArray
  let prob : SundanceProb := ⟨hdr, sorts, syms, nodes, pool, lits, asserts, lemmas, dtRaw, dts⟩
  have hsortSelf : ∀ i < sorts.size, ∃ r, sorts[i]? = some r ∧ r.self.toNat = i ∧
      (r.kind = .bv → 0 < r.a.toNat) ∧
      (r.kind = .array → r.a.toNat < i ∧ r.b.toNat < i) ∧
      (r.kind = .seq → r.a.toNat < i) := by
    intro i hi
    have hi' : i < hdr.nSorts.toNat := by omega
    obtain ⟨r, hr, hself, hk, ha, hb'⟩ := hsoGet i hi'
    obtain ⟨hs0, _, hbv, harr, hseq⟩ := hsorts i hi'
    refine ⟨r, hr, by rw [hself]; exact hs0, ?_, ?_, ?_⟩
    · intro heq; rw [heq] at hk; rw [ha]; exact hbv (by rw [← hk]; rfl)
    · intro heq; rw [heq] at hk; rw [ha, hb']; exact harr (by rw [← hk]; rfl)
    · intro heq; rw [heq] at hk; rw [ha]; exact hseq (by rw [← hk]; rfl)
  have hresSort := resolveSort_of_valid sorts hsortSelf
  refine ⟨prob, ?_, ⟨?_, ?_⟩, ?_, ?_, hnoSz⟩
  · unfold decodeProbBytes?
    simp only [Option.bind_eq_bind, hhw, hhd, Option.bind_some, hval, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hpb', bne_self_eq_false, hlen', hso, hsy, hno,
      hpo, hli, has, hle, hdtArr, hdts']
    rfl
  · intro i hi
    obtain ⟨r, hr, hself, _, _, _⟩ := hsortSelf i hi
    exact ⟨by simp [prob, probToDag, hr, hself], hresSort i hi⟩
  · intro i hi n hn
    simp only [prob, probToDag] at hi hn
    have hi' : i < hdr.nNodes.toNat := by omega
    obtain ⟨r, hr, ha0, ha1, hop, har, hsid⟩ := hnoGet i hi'
    rw [hr, Option.some.injEq] at hn; subst hn
    obtain ⟨_, hopOk, hsidLt, h1, h2, h3, h6⟩ := hnodes i hi'
    refine ⟨scValidNodeOp_imp_isSome (by rw [hop]; exact hopOk),
      by rw [hsid]; simp [prob, probToDag, hsoSz]; exact hsidLt, ?_⟩
    apply dagNodeChildIds_prob_lt
    · intro h; rw [ha0]; exact h1 (by rw [← har, h]; rfl)
    · intro h; rw [ha0, ha1]; exact h2 (by rw [← har, h]; rfl)
    · intro h
      obtain ⟨hpb', hall⟩ := h3 (by rw [← har, h]; rfl)
      have hpoolSz : pool.size = (rd32Bs bs 20).toNat := by simp [pool, hdr, probHdrFromBs]
      have hpb'' : r.a0.toNat + r.a1.toNat ≤ pool.size := by rw [hpoolSz, ha0, ha1]; exact hpb'
      refine ⟨by simp only [prob, probToDag]; exact hpb'', ?_⟩
      intro k hk
      have hidx : r.a0.toNat + k < pool.size := by omega
      simp only [prob, probToDag, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx,
        Option.getD_some, pool, List.getElem_toArray, List.getElem_map, List.getElem_range]
      simp only [ha0]
      exact hall k (by rw [← ha1]; exact hk)
    · intro h
      obtain ⟨hpb', hargs⟩ := h6 (by rw [← har, h]; rfl)
      have hpoolSz : pool.size = (rd32Bs bs 20).toNat := by simp [pool, hdr, probHdrFromBs]
      have hpb'' : r.a0.toNat + r.a1.toNat ≤ pool.size := by rw [hpoolSz, ha0, ha1]; exact hpb'
      refine ⟨by simp only [prob, probToDag]; exact hpb'', ?_⟩
      intro k hk1 hk2
      have hidx : r.a0.toNat + k < pool.size := by omega
      simp only [prob, probToDag, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx,
        Option.getD_some, pool, List.getElem_toArray, List.getElem_map, List.getElem_range]
      simp only [ha0]
      exact hargs k hk1 (by rw [← ha1]; exact hk2)
  · intro t ht
    simp only [prob, asserts, List.mem_map, List.mem_range] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    rw [hnoSz]; exact hasserts i hi
  · intro t ht
    simp only [prob, lemmas, List.mem_map, List.mem_range] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    rw [hnoSz]; exact hlemmas i hi

/-! ## 6. Forward `decodeCertBytes?_of_checks` (`CertDagWf`) -/

private theorem decodeLimbsNat_append_left {lits litX : Array UInt64} (off : Nat) :
    ∀ k, off + k ≤ lits.size →
      decodeLimbsNat (lits ++ litX) off k = decodeLimbsNat lits off k
  | 0, _ => rfl
  | k + 1, hle => by
    unfold decodeLimbsNat
    have hget : (lits ++ litX).getD off 0 = lits.getD off 0 := by
      simp only [Array.getD_eq_getD_getElem?,
        Array.getElem?_append_left (by omega : off < lits.size)]
    rw [hget, decodeLimbsNat_append_left (off + 1) k (by omega)]

private theorem decodeRealLit?_append_left {R : Type} [RealField R]
    {lits litX : Array UInt64} {off count : Nat} (hle : off + count ≤ lits.size) :
    @decodeRealLit? R _ (lits ++ litX) off count = @decodeRealLit? R _ lits off count := by
  unfold decodeRealLit?
  have hle' : off + count ≤ (lits ++ litX).size := by simp; omega
  simp only [hle, hle', ↓reduceIte, array_extract_append_left lits litX off (off + count) hle]

private theorem arity_eq_of_bne_false {a b : ArityCode} (h : (a != b) = false) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem dagNatLitAt?_extendDag {prob : SundanceProb} {cert : SundanceCert}
    (hwf : ProbDagWf prob) (hcls : ProbExtClosed prob) {tid : Nat} (htid : tid < prob.nodes.size) :
    dagNatLitAt? (extendDag prob cert) tid = dagNatLitAt? (probToDag prob) tid := by
  unfold dagNatLitAt?
  have hgn : (extendDag prob cert).nodes[tid]? = prob.nodes[tid]? := by
    simp [extendDag, Array.getElem?_append_left htid]
  simp only [probToDag, hgn, Option.bind_eq_bind]
  cases hn : prob.nodes[tid]? with
  | none => rfl
  | some r =>
    simp only [Option.bind_some]
    by_cases h1 : (r.ar != .literal || NodeOp.ofUInt16? r.op != some .intPos) = true
    · simp [h1]
    · have harLit : r.ar = .literal := by
        simp only [Bool.or_eq_true] at h1
        exact arity_eq_of_bne_false (Bool.eq_false_iff.mpr fun ht => h1 (Or.inl ht))
      have hsidLt : r.sortId.toNat < prob.sorts.size := (hwf.1.2 tid htid r hn).2.1
      have hres := resolveSort_append_left prob.sorts cert.sortsX r.sortId.toNat hsidLt
      have hlitLe : r.a0.toNat + r.a1.toNat ≤ prob.lits.size :=
        (hcls.2 r (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn))).2.2.1 harLit
      have hlitLe' : r.a0.toNat + r.a1.toNat ≤ (prob.lits ++ cert.litX).size := by simp; omega
      rw [ite_eq_right_iff.mpr (fun h => (h1 h).elim), ite_eq_right_iff.mpr (fun h => (h1 h).elim)]
      simp only [extendDag, hres,
        Nat.not_lt.mpr hlitLe, Nat.not_lt.mpr hlitLe',
        array_extract_append_left prob.lits cert.litX _ _ hlitLe]
      rfl

private theorem decodeBinderVars_extendDag {prob : SundanceProb} {cert : SundanceCert}
    (hwf : ProbDagWf prob) (hcls : ProbExtClosed prob) (off : Nat) :
    ∀ k, off + k ≤ prob.pool.size →
      (∀ j < k, ∃ vtid, prob.pool[off + j]? = some vtid ∧ vtid.toNat < prob.nodes.size) →
      decodeBinderVars (extendDag prob cert) off k = decodeBinderVars (probToDag prob) off k
  | 0, _, _ => rfl
  | k + 1, hle, hall => by
    obtain ⟨vtid, hvtid, hvlt⟩ := hall 0 (by omega)
    simp only [Nat.add_zero] at hvtid
    have hgp : (extendDag prob cert).pool[off]? = some vtid := by
      simp [extendDag, Array.getElem?_append_left (by omega : off < prob.pool.size), hvtid]
    have hgn : (extendDag prob cert).nodes[vtid.toNat]? = prob.nodes[vtid.toNat]? := by
      simp [extendDag, Array.getElem?_append_left hvlt]
    unfold decodeBinderVars
    simp only [Option.bind_eq_bind, probToDag, hgp, hvtid, hgn, Option.bind_some]
    cases hvn : prob.nodes[vtid.toNat]? with
    | none => rfl
    | some vn =>
      simp only [Option.bind_some]
      by_cases hbad :
        (vn.ar != .symRef || NodeOp.ofUInt16? vn.op != some .symRef || vn.a1 != 0) = true
      · simp [hbad]
      · have hvnAr : vn.ar = .symRef := by
          simp only [Bool.or_eq_true] at hbad
          exact arity_eq_of_bne_false (Bool.eq_false_iff.mpr fun ht => hbad (Or.inl (Or.inl ht)))
        have ha0Lt : vn.a0.toNat < prob.syms.size :=
          (hcls.2 vn (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hvn))).2.1 hvnAr
        have hgs : (extendDag prob cert).syms[vn.a0.toNat]? = prob.syms[vn.a0.toNat]? := by
          simp [extendDag, Array.getElem?_append_left ha0Lt]
        simp only [hbad, Bool.false_eq_true, ↓reduceIte, hgs]
        cases hsr : prob.syms[vn.a0.toNat]? with
        | none => rfl
        | some sr =>
          simp only [Option.bind_some]
          by_cases hsb : (sr.kind != .varSym || sr.arity != 0 || sr.retSort != vn.sortId) = true
          · simp [hsb]
          · have hretLt : sr.retSort.toNat < prob.sorts.size :=
              (hcls.1 sr (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hsr))).1
            have hres : resolveSort (extendDag prob cert).sorts sr.retSort.toNat =
                resolveSort prob.sorts sr.retSort.toNat :=
              resolveSort_append_left prob.sorts cert.sortsX sr.retSort.toNat hretLt
            have hrest := decodeBinderVars_extendDag (cert := cert) hwf hcls (off + 1) k (by omega)
              (fun j hj => by
                have := hall (j + 1) (by omega)
                rwa [show off + (j + 1) = off + 1 + j by omega] at this)
            rw [ite_eq_right_iff.mpr (fun h => (hsb h).elim),
                ite_eq_right_iff.mpr (fun h => (hsb h).elim)]
            simp only [hres, hrest]
            rfl

private theorem u16_eq_dtTester_of_ofUInt16? {w : UInt16}
    (h : NodeOp.ofUInt16? w = some .dtTester) : w = NodeOp.dtTester.toUInt16 := by
  unfold NodeOp.ofUInt16? at h
  split at h <;> cases h
  rfl

private theorem evalUnaryOp_liftCertModel_ne {prob : SundanceProb} {cert : SundanceCert}
    (M₀ : Model (probToSig prob)) {op : NodeOp} (hne : op ≠ .dtTester)
    (resSort : SmtSort) (a1 : UInt32) (v0 : Σ σ : SmtSort, M₀.Val σ) :
    evalUnaryOp (liftCertModel prob cert M₀) op resSort a1 v0 =
      evalUnaryOp M₀ op resSort a1 v0 := by
  rcases v0 with ⟨σ, v⟩
  unfold evalUnaryOp
  cases op <;> first | exact (hne rfl).elim | rfl | (cases σ <;> rfl)

private theorem evalBvConcatList?_liftCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M₀ : Model (probToSig prob)) :
    ∀ vals : List (Option (Σ σ : SmtSort, M₀.Val σ)),
      @evalBvConcatList? _ (liftCertModel prob cert M₀) vals = @evalBvConcatList? _ M₀ vals
  | [] => rfl
  | [none] => rfl
  | [some ⟨σ, x⟩] => by cases σ <;> rfl
  | none :: _ :: _ => rfl
  | some ⟨σ, x⟩ :: v :: vs => by
    cases σ <;> try rfl
    simp only [evalBvConcatList?, evalBvConcatList?_liftCertModel M₀ (v :: vs)]

private theorem evalIndexedInline2Op_liftCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M₀ : Model (probToSig prob)) (op : NodeOp) (resSort : SmtSort) (c0 : Nat)
    (v1 : Σ σ : SmtSort, M₀.Val σ)
    (hnat : dagNatLitAt? (extendDag prob cert) c0 = dagNatLitAt? (probToDag prob) c0) :
    evalIndexedInline2Op (extendDag prob cert) (liftCertModel prob cert M₀) op resSort c0 v1 =
      evalIndexedInline2Op (probToDag prob) M₀ op resSort c0 v1 := by
  rcases v1 with ⟨σ, x⟩
  unfold evalIndexedInline2Op
  rw [hnat]
  cases dagNatLitAt? (probToDag prob) c0 with
  | none => rfl
  | some k =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases op <;> first | rfl | (cases σ <;> rfl)

private theorem evalBinaryOp_liftCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M₀ : Model (probToSig prob)) (op : NodeOp) (v0 v1 : Σ σ : SmtSort, M₀.Val σ) :
    evalBinaryOp (liftCertModel prob cert M₀) op v0 v1 = evalBinaryOp M₀ op v0 v1 := by
  rcases v0 with ⟨σ0, x0⟩
  rcases v1 with ⟨σ1, x1⟩
  unfold evalBinaryOp
  cases op <;> first | rfl | (cases σ0 <;> first | rfl | (cases σ1 <;> rfl))

private theorem evalPooledOp_liftCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M₀ : Model (probToSig prob)) (op : NodeOp) (resSort : SmtSort) (rawIds : List Nat)
    (vals : List (Option (Σ σ : SmtSort, M₀.Val σ)))
    (hbv : op = .bvextract →
      ∀ cHi cLo cX, rawIds = [cHi, cLo, cX] →
        dagNatLitAt? (extendDag prob cert) cHi = dagNatLitAt? (probToDag prob) cHi ∧
        dagNatLitAt? (extendDag prob cert) cLo = dagNatLitAt? (probToDag prob) cLo) :
    evalPooledOp (extendDag prob cert) (liftCertModel prob cert M₀) op resSort rawIds vals =
      evalPooledOp (probToDag prob) M₀ op resSort rawIds vals := by
  have hcv : ∀ σ, @castVal? _ (liftCertModel prob cert M₀) σ = @castVal? _ M₀ σ :=
    fun σ => funext fun v => by cases v <;> rfl
  have hbc : @evalBvConcatList? _ (liftCertModel prob cert M₀) vals =
      @evalBvConcatList? _ M₀ vals :=
    evalBvConcatList?_liftCertModel M₀ vals
  by_cases hbvOp : op = .bvextract
  · subst hbvOp
    unfold evalPooledOp
    cases vals with
    | nil => rfl
    | cons a t1 =>
      cases a with
      | none => rfl
      | some _ =>
        cases t1 with
        | nil => rfl
        | cons b t2 =>
          cases b with
          | none => rfl
          | some _ =>
            cases t2 with
            | nil => rfl
            | cons c t3 =>
              cases c with
              | none => rfl
              | some vc =>
                rcases vc with ⟨σ, x⟩
                cases σ with
                | bv w =>
                  cases t3 with
                  | cons _ _ => rfl
                  | nil =>
                    cases hraw : rawIds with
                    | nil => rfl
                    | cons cHi r1 =>
                      cases r1 with
                      | nil => rfl
                      | cons cLo r2 =>
                        cases r2 with
                        | nil => rfl
                        | cons cX r3 =>
                          cases r3 with
                          | cons _ _ => rfl
                          | nil =>
                            obtain ⟨hHi, hLo⟩ := hbv rfl cHi cLo cX hraw
                            simp only [Option.bind_eq_bind, hHi, hLo]
                            cases dagNatLitAt? (probToDag prob) cHi with
                            | none => rfl
                            | some hi =>
                              cases dagNatLitAt? (probToDag prob) cLo with
                              | none => rfl
                              | some lo =>
                                simp only [Option.bind_some]
                                by_cases hc : (decide (lo ≤ hi) && decide (hi < w) &&
                                    (resSort == .bv (hi - lo + 1))) = true <;>
                                  simp only [hc, ↓reduceIte] <;> rfl
                | _ => rfl
  · by_cases hite : op = .ite
    · subst hite
      unfold evalPooledOp
      cases vals with
      | nil => rfl
      | cons a t1 =>
        cases a with
        | none => rfl
        | some va =>
          rcases va with ⟨σ0, cond⟩
          cases σ0 with
          | bool =>
            cases t1 with
            | nil => rfl
            | cons b t2 =>
              cases b with
              | none => rfl
              | some vb =>
                rcases vb with ⟨σ1, t⟩
                cases t2 with
                | nil => rfl
                | cons c t3 =>
                  cases c with
                  | none => rfl
                  | some vc =>
                    rcases vc with ⟨σ2, e⟩
                    cases t3 with
                    | cons _ _ => rfl
                    | nil =>
                      by_cases h : σ1 = σ2
                      · subst h; simp only [↓reduceDIte]; rfl
                      · simp only [h, ↓reduceDIte]; rfl
          | _ => rfl
    · by_cases hst : op = .arrayStore
      · subst hst
        unfold evalPooledOp
        cases vals with
        | nil => rfl
        | cons a t1 =>
          cases a with
          | none => rfl
          | some va =>
            rcases va with ⟨σ0, arr⟩
            cases σ0 with
            | array si se =>
              cases t1 with
              | nil => rfl
              | cons b t2 =>
                cases b with
                | none => rfl
                | some vb =>
                  rcases vb with ⟨σ1, idx⟩
                  cases t2 with
                  | nil => rfl
                  | cons c t3 =>
                    cases c with
                    | none => rfl
                    | some vc =>
                      rcases vc with ⟨σ2, val⟩
                      cases t3 with
                      | cons _ _ => rfl
                      | nil =>
                        by_cases h : σ1 = si ∧ σ2 = se
                        · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceDIte]; rfl
                        · simp only [h, ↓reduceDIte]; rfl
            | _ => rfl
      · unfold evalPooledOp
        cases op <;> first
          | exact (hbvOp rfl).elim
          | exact (hite rfl).elim
          | exact (hst rfl).elim
          | (simp only [hcv, hbc]; rfl)
          | (rcases vals with _ | ⟨v, _⟩ <;> try rfl
             rcases v with _ | ⟨σ, x⟩ <;> first | rfl | (cases σ <;> (simp only [hcv]; rfl)))

private theorem updateList_liftCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M₀ : Model (probToSig prob)) :
    ∀ (vs : List (Nat × SmtSort)) (args : M₀.Args (vs.map Prod.snd)) (ρ : VarEnv M₀),
      @VarEnv.updateList _ (liftCertModel prob cert M₀) ρ vs args =
        @VarEnv.updateList _ M₀ ρ vs args
  | [], .nil, _ => rfl
  | (v, σ) :: vs, .cons x xs, ρ =>
    updateList_liftCertModel M₀ vs xs (ρ.update v σ x)

theorem evalDagNode_liftCertModel {prob : SundanceProb} {cert : SundanceCert}
    (hwf : ProbDagWf prob) (hcls : ProbExtClosed prob)
    (M₀ : Model (probToSig prob)) :
    ∀ i < prob.nodes.size, ∀ (ρ : VarEnv M₀),
      evalDagNode (extendDag prob cert) (liftCertModel prob cert M₀) ρ i =
        evalDagNode (probToDag prob) M₀ ρ i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi ρ
    have hgn : (extendDag prob cert).nodes[i]? = prob.nodes[i]? := by
      simp [extendDag, Array.getElem?_append_left hi]
    have hL := evalDagNode.eq_def (dag := extendDag prob cert)
      (M := liftCertModel prob cert M₀) (ρ := ρ) (i := i)
    have hR := evalDagNode.eq_def (dag := probToDag prob) (M := M₀) (ρ := ρ) (i := i)
    rw [hL, hR]
    have hgnR : (probToDag prob).nodes[i]? = prob.nodes[i]? := rfl
    rw [hgn, hgnR]
    cases hn : prob.nodes[i]? with
    | none => rfl
    | some n =>
      dsimp only
      have ⟨_, hsidLt, hchLt⟩ := hwf.1.2 i hi n hn
      have hres : resolveSort (extendDag prob cert).sorts n.sortId.toNat =
          resolveSort (probToDag prob).sorts n.sortId.toNat :=
        resolveSort_append_left prob.sorts cert.sortsX n.sortId.toNat hsidLt
      rw [hres]
      cases hop : NodeOp.ofUInt16? n.op with
      | none => rfl
      | some op =>
        cases hrs : resolveSort (probToDag prob).sorts n.sortId.toNat with
        | none => rfl
        | some resSort =>
          dsimp only
          have hnCls := hcls.2 n (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn))
          cases har : n.ar with
          | inline0 => rfl
          | symRef =>
            dsimp only
            by_cases hbad : (op != .symRef || n.a1 != 0) = true
            · rw [ite_eq_left_iff.mpr (fun h => (h hbad).elim),
                  ite_eq_left_iff.mpr (fun h => (h hbad).elim)]; rfl
            · have ha0Lt : n.a0.toNat < prob.syms.size := hnCls.2.1 har
              have hgs : (extendDag prob cert).syms[n.a0.toNat]? =
                  (probToDag prob).syms[n.a0.toNat]? := by
                simp [extendDag, probToDag, Array.getElem?_append_left ha0Lt]
              rw [ite_eq_right_iff.mpr (fun h => (hbad h).elim),
                  ite_eq_right_iff.mpr (fun h => (hbad h).elim), hgs]
              cases hsr : (probToDag prob).syms[n.a0.toNat]? with
              | none => rfl
              | some sr =>
                dsimp only
                by_cases hsrB : (sr.arity != 0 || sr.retSort != n.sortId) = true
                · rw [ite_eq_left_iff.mpr (fun h => (h hsrB).elim),
                      ite_eq_left_iff.mpr (fun h => (h hsrB).elim)]; rfl
                · rw [ite_eq_right_iff.mpr (fun h => (hsrB h).elim),
                      ite_eq_right_iff.mpr (fun h => (hsrB h).elim)]
                  by_cases hv : (sr.kind == .varSym) = true
                  · rw [ite_eq_left_iff.mpr (fun h => (h hv).elim),
                        ite_eq_left_iff.mpr (fun h => (h hv).elim)]; rfl
                  · rw [ite_eq_right_iff.mpr (fun h => (hv h).elim),
                        ite_eq_right_iff.mpr (fun h => (hv h).elim)]
                    have hsr' : prob.syms[n.a0.toNat]? = some sr := hsr
                    have hsrCls := hcls.1 sr (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hsr'))
                    have h1 : n.a0.toNat < (probToSig prob).funs.length := by
                      simp [probToSig, dagToSig, probToDag]; exact ha0Lt
                    have h2 : n.a0.toNat < (dagToSig (extendDag prob cert)).funs.length := by
                      simp [dagToSig, extendDag]; omega
                    exact evalSymApply_liftCertModel M₀ h1 h2
                      (sig_funs_get_extendDag_eq ha0Lt hsr' hsrCls.1 hsrCls.2.1 hsrCls.2.2) []
          | literal =>
            dsimp only
            have hlitLe : n.a0.toNat + n.a1.toNat ≤ (probToDag prob).lits.size := hnCls.2.2.1 har
            have hlitLe' : n.a0.toNat + n.a1.toNat ≤ (extendDag prob cert).lits.size := by
              simp [extendDag]; change n.a0.toNat + n.a1.toNat ≤ prob.lits.size at hlitLe; omega
            have hdl : decodeLimbsNat (extendDag prob cert).lits n.a0.toNat n.a1.toNat =
                decodeLimbsNat (probToDag prob).lits n.a0.toNat n.a1.toNat :=
              decodeLimbsNat_append_left n.a0.toNat n.a1.toNat hlitLe
            have hrl : @decodeRealLit? (liftCertModel prob cert M₀).R
                (liftCertModel prob cert M₀).realField
                (extendDag prob cert).lits n.a0.toNat n.a1.toNat =
                @decodeRealLit? M₀.R M₀.realField (probToDag prob).lits n.a0.toNat n.a1.toNat :=
              @decodeRealLit?_append_left M₀.R M₀.realField prob.lits cert.litX
                n.a0.toNat n.a1.toNat hlitLe
            rw [ite_eq_left_iff.mpr (fun h => (h hlitLe').elim),
                ite_eq_left_iff.mpr (fun h => (h hlitLe).elim), hdl, hrl]
            rfl
          | inline1 =>
            dsimp only
            by_cases h0 : n.a0.toNat < i
            · simp only [h0, ↓reduceDIte, ih n.a0.toNat h0 (by omega) ρ]
              cases evalDagNode (probToDag prob) M₀ ρ n.a0.toNat with
              | none => rfl
              | some v0 =>
                by_cases hdt : op = .dtTester
                · subst hdt
                  rcases v0 with ⟨σ, v⟩
                  cases σ <;> try rfl
                  rename_i dtId_val
                  have hopDt : n.op = NodeOp.dtTester.toUInt16 := u16_eq_dtTester_of_ofUInt16? hop
                  have ha1Lt : n.a1.toNat < prob.syms.size := hnCls.1 har hopDt
                  have hsr : ∃ sr, prob.syms[n.a1.toNat]? = some sr :=
                    ⟨prob.syms[n.a1.toNat], Array.getElem?_eq_getElem ha1Lt⟩
                  obtain ⟨sr, hsr⟩ := hsr
                  have hsrCls := hcls.1 sr (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hsr))
                  have h1 : n.a1.toNat < (probToSig prob).funs.length := by
                    simp [probToSig, dagToSig, probToDag]; exact ha1Lt
                  have h2 : n.a1.toNat < (dagToSig (extendDag prob cert)).funs.length := by
                    simp [dagToSig, extendDag]; omega
                  have heq := sig_funs_get_extendDag_eq (cert := cert) ha1Lt hsr
                    hsrCls.1 hsrCls.2.1 hsrCls.2.2
                  unfold evalUnaryOp
                  dsimp only
                  have hiff : isCtorVal M₀ dtId_val n.a1.toNat v ↔
                      isCtorVal (liftCertModel prob cert M₀) dtId_val n.a1.toNat v := by
                    cases M₀ with
                    | mk R rf U uNe D dNe sym dz mz dr =>
                      exact isCtorVal_iff_of_sameCarriers h1 h2 heq
                        (fun a => by
                          have h := liftCertModel_symApply_eq
                            ⟨R, rf, U, uNe, D, dNe, sym, dz, mz, dr⟩ h1 h2 heq a
                          simp only [Model.symApply, castSortVal] at h
                          exact h) v
                  exact congrArg
                    (fun p => some (⟨.bool, p⟩ : Σ σ, (liftCertModel prob cert M₀).Val σ))
                    (propext hiff.symm)
                · exact evalUnaryOp_liftCertModel_ne M₀ hdt resSort n.a1 v0
            · simp only [h0, ↓reduceDIte]; rfl
          | inline2 =>
            dsimp only
            by_cases h0 : n.a0.toNat < i
            · by_cases h1 : n.a1.toNat < i
              · simp only [h0, h1, ↓reduceDIte, ih n.a0.toNat h0 (by omega) ρ,
                  ih n.a1.toNat h1 (by omega) ρ]
                by_cases hidx : isIndexedInline2Op op = true
                · rw [ite_eq_left_iff.mpr (fun h => (h hidx).elim),
                      ite_eq_left_iff.mpr (fun h => (h hidx).elim)]
                  cases evalDagNode (probToDag prob) M₀ ρ n.a1.toNat with
                  | none => rfl
                  | some v1 =>
                    exact evalIndexedInline2Op_liftCertModel M₀ op resSort n.a0.toNat v1
                      (dagNatLitAt?_extendDag hwf hcls (by omega))
                · rw [ite_eq_right_iff.mpr (fun h => (hidx h).elim),
                      ite_eq_right_iff.mpr (fun h => (hidx h).elim)]
                  cases evalDagNode (probToDag prob) M₀ ρ n.a0.toNat with
                  | none => rfl
                  | some v0 =>
                    cases evalDagNode (probToDag prob) M₀ ρ n.a1.toNat with
                    | none => rfl
                    | some v1 => exact evalBinaryOp_liftCertModel M₀ op v0 v1
              · simp only [h0, h1, ↓reduceDIte]; rfl
            · simp only [h0, ↓reduceDIte]; rfl
          | pooled =>
            dsimp only
            have hpLe : n.a0.toNat + n.a1.toNat ≤ (probToDag prob).pool.size := hnCls.2.2.2.1 har
            have hpLe' : n.a0.toNat + n.a1.toNat ≤ (extendDag prob cert).pool.size := by
              simp [extendDag]; change n.a0.toNat + n.a1.toNat ≤ prob.pool.size at hpLe; omega
            rw [ite_eq_left_iff.mpr (fun h => (h hpLe').elim),
                ite_eq_left_iff.mpr (fun h => (h hpLe).elim)]
            split
            · by_cases h2 : 2 ≤ n.a1.toNat
              · have hgetB : (extendDag prob cert).pool[n.a0.toNat + (n.a1.toNat - 1)]? =
                    (probToDag prob).pool[n.a0.toNat + (n.a1.toNat - 1)]? := by
                  simp [extendDag, probToDag, Array.getElem?_append_left
                    (by change n.a0.toNat + n.a1.toNat ≤ prob.pool.size at hpLe; omega :
                      n.a0.toNat + (n.a1.toNat - 1) < prob.pool.size)]
                have hallB : ∀ j < n.a1.toNat - 1, ∃ vtid,
                    prob.pool[n.a0.toNat + j]? = some vtid ∧ vtid.toNat < prob.nodes.size := by
                  intro j hj
                  have hltP : n.a0.toNat + j < prob.pool.size := by
                    change n.a0.toNat + n.a1.toNat ≤ prob.pool.size at hpLe; omega
                  refine ⟨prob.pool[n.a0.toNat + j], Array.getElem?_eq_getElem hltP, ?_⟩
                  have hc : (prob.pool[n.a0.toNat + j]).toNat < i := by
                    apply hchLt
                    unfold dagNodeChildIds; rw [har]; simp only [probToDag, List.mem_map]
                    refine ⟨prob.pool[n.a0.toNat + j], Array.mem_toList_iff.mpr ?_, rfl⟩
                    rw [Array.mem_iff_getElem]
                    exact ⟨j, by simp; omega, by simp [Array.getElem_extract]⟩
                  omega
                have hdb := decodeBinderVars_extendDag (cert := cert) hwf hcls n.a0.toNat
                  (n.a1.toNat - 1)
                  (by change n.a0.toNat + n.a1.toNat ≤ prob.pool.size at hpLe; omega) hallB
                rw [ite_eq_left_iff.mpr (fun h => (h h2).elim),
                    ite_eq_left_iff.mpr (fun h => (h h2).elim), hgetB, hdb]
                split
                · rename_i hbody
                  cases decodeBinderVars (probToDag prob) n.a0.toNat (n.a1.toNat - 1) with
                  | none => rfl
                  | some vs =>
                    dsimp only
                    split
                    · have hsub : ∀ p q : Prop, p = q →
                          some (⟨.bool, p⟩ : Σ σ, (liftCertModel prob cert M₀).Val σ) =
                            some (⟨.bool, q⟩ : Σ σ, M₀.Val σ) := by rintro _ _ rfl; rfl
                      apply hsub
                      unfold evalForall
                      apply propext
                      constructor <;> intro h args
                      · have h' := h args
                        dsimp only at h' ⊢
                        rw [updateList_liftCertModel (cert := cert) M₀ vs args ρ,
                            ih _ hbody (by omega) (ρ.updateList vs args)] at h'
                        cases hev : evalDagNode (probToDag prob) M₀ (ρ.updateList vs args)
                            (((probToDag prob).pool[n.a0.toNat +
                              (n.a1.toNat - 1)]?).getD 0).toNat with
                        | none => rw [hev] at h'; exact h'
                        | some v => rw [hev] at h'; rcases v with ⟨σ, val⟩; cases σ <;> exact h'
                      · have h' := h args
                        dsimp only at h' ⊢
                        rw [updateList_liftCertModel (cert := cert) M₀ vs args ρ,
                            ih _ hbody (by omega) (ρ.updateList vs args)]
                        cases hev : evalDagNode (probToDag prob) M₀ (ρ.updateList vs args)
                            (((probToDag prob).pool[n.a0.toNat +
                              (n.a1.toNat - 1)]?).getD 0).toNat with
                        | none => rw [hev] at h'; exact h'
                        | some v => rw [hev] at h'; rcases v with ⟨σ, val⟩; cases σ <;> exact h'
                    · rfl
                · rfl
              · rw [ite_eq_right_iff.mpr (fun h => (h2 h).elim),
                    ite_eq_right_iff.mpr (fun h => (h2 h).elim)]; rfl
            · by_cases h2 : 2 ≤ n.a1.toNat
              · have hgetB : (extendDag prob cert).pool[n.a0.toNat + (n.a1.toNat - 1)]? =
                    (probToDag prob).pool[n.a0.toNat + (n.a1.toNat - 1)]? := by
                  simp [extendDag, probToDag, Array.getElem?_append_left
                    (by change n.a0.toNat + n.a1.toNat ≤ prob.pool.size at hpLe; omega :
                      n.a0.toNat + (n.a1.toNat - 1) < prob.pool.size)]
                have hallB : ∀ j < n.a1.toNat - 1, ∃ vtid,
                    prob.pool[n.a0.toNat + j]? = some vtid ∧ vtid.toNat < prob.nodes.size := by
                  intro j hj
                  have hltP : n.a0.toNat + j < prob.pool.size := by
                    change n.a0.toNat + n.a1.toNat ≤ prob.pool.size at hpLe; omega
                  refine ⟨prob.pool[n.a0.toNat + j], Array.getElem?_eq_getElem hltP, ?_⟩
                  have hc : (prob.pool[n.a0.toNat + j]).toNat < i := by
                    apply hchLt
                    unfold dagNodeChildIds; rw [har]; simp only [probToDag, List.mem_map]
                    refine ⟨prob.pool[n.a0.toNat + j], Array.mem_toList_iff.mpr ?_, rfl⟩
                    rw [Array.mem_iff_getElem]
                    exact ⟨j, by simp; omega, by simp [Array.getElem_extract]⟩
                  omega
                have hdb := decodeBinderVars_extendDag (cert := cert) hwf hcls n.a0.toNat
                  (n.a1.toNat - 1)
                  (by change n.a0.toNat + n.a1.toNat ≤ prob.pool.size at hpLe; omega) hallB
                rw [ite_eq_left_iff.mpr (fun h => (h h2).elim),
                    ite_eq_left_iff.mpr (fun h => (h h2).elim), hgetB, hdb]
                split
                · rename_i hbody
                  cases decodeBinderVars (probToDag prob) n.a0.toNat (n.a1.toNat - 1) with
                  | none => rfl
                  | some vs =>
                    dsimp only
                    split
                    · have hsub : ∀ p q : Prop, p = q →
                          some (⟨.bool, p⟩ : Σ σ, (liftCertModel prob cert M₀).Val σ) =
                            some (⟨.bool, q⟩ : Σ σ, M₀.Val σ) := by rintro _ _ rfl; rfl
                      apply hsub
                      unfold evalExists
                      apply propext
                      constructor <;> rintro ⟨args, h⟩
                      · rw [updateList_liftCertModel (cert := cert) M₀ vs args ρ,
                            ih _ hbody (by omega) (ρ.updateList vs args)] at h
                        refine ⟨args, ?_⟩
                        dsimp only
                        cases hev : evalDagNode (probToDag prob) M₀ (ρ.updateList vs args)
                            (((probToDag prob).pool[n.a0.toNat +
                              (n.a1.toNat - 1)]?).getD 0).toNat with
                        | none => rw [hev] at h; exact h
                        | some v => rw [hev] at h; rcases v with ⟨σ, val⟩; cases σ <;> exact h
                      · refine ⟨args, ?_⟩
                        dsimp only at h ⊢
                        rw [updateList_liftCertModel (cert := cert) M₀ vs args ρ,
                            ih _ hbody (by omega) (ρ.updateList vs args)]
                        cases hev : evalDagNode (probToDag prob) M₀ (ρ.updateList vs args)
                            (((probToDag prob).pool[n.a0.toNat +
                              (n.a1.toNat - 1)]?).getD 0).toNat with
                        | none => rw [hev] at h; exact h
                        | some v => rw [hev] at h; rcases v with ⟨σ, val⟩; cases σ <;> exact h
                    · rfl
                · rfl
              · rw [ite_eq_right_iff.mpr (fun h => (h2 h).elim),
                    ite_eq_right_iff.mpr (fun h => (h2 h).elim)]; rfl
            · have hextr : (extendDag prob cert).pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) =
                  (probToDag prob).pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) :=
                array_extract_append_left prob.pool cert.poolX _ _ hpLe
              have hvalsEq :
                  (((probToDag prob).pool.extract n.a0.toNat
                      (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
                    if _ : cid.toNat < i then
                      evalDagNode (extendDag prob cert) (liftCertModel prob cert M₀) ρ cid.toNat
                    else none) =
                  (((probToDag prob).pool.extract n.a0.toNat
                      (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
                    if _ : cid.toNat < i then evalDagNode (probToDag prob) M₀ ρ cid.toNat
                    else none) := by
                apply List.map_congr_left
                intro cid _
                split
                · rename_i hlt; exact ih cid.toNat hlt (by omega) ρ
                · rfl
              rw [hextr, hvalsEq]
              apply evalPooledOp_liftCertModel M₀ op resSort
              intro _ cHi cLo _ hraw
              have hmemHi : cHi < prob.nodes.size := by
                have hc : cHi < i := by
                  apply hchLt; unfold dagNodeChildIds; rw [har]
                  rw [hraw]; exact List.mem_cons_self
                omega
              have hmemLo : cLo < prob.nodes.size := by
                have hc : cLo < i := by
                  apply hchLt; unfold dagNodeChildIds; rw [har]
                  rw [hraw]; exact List.mem_cons_of_mem _ List.mem_cons_self
                omega
              exact ⟨dagNatLitAt?_extendDag hwf hcls hmemHi,
                dagNatLitAt?_extendDag hwf hcls hmemLo⟩
          | symApp =>
            dsimp only
            obtain ⟨hpLe, hsym0⟩ := hnCls.2.2.2.2 har
            have hpLe' : n.a0.toNat + n.a1.toNat ≤ (extendDag prob cert).pool.size := by
              simp [extendDag]; omega
            by_cases hge1 : 1 ≤ n.a1.toNat
            · obtain ⟨symId, hsymIdP, hsymLt⟩ := hsym0 hge1
              have hgetD : ((extendDag prob cert).pool.getD n.a0.toNat 0).toNat = symId.toNat := by
                simp [extendDag, Array.getD_eq_getD_getElem?,
                  Array.getElem?_append_left (by omega : n.a0.toNat < prob.pool.size), hsymIdP]
              have hgetD0 : ((probToDag prob).pool.getD n.a0.toNat 0).toNat = symId.toNat := by
                simp [probToDag, Array.getD_eq_getD_getElem?, hsymIdP]
              have hextr :
                  (extendDag prob cert).pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat) =
                  (probToDag prob).pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat) :=
                array_extract_append_left prob.pool cert.poolX _ _ hpLe
              have hvalsEq :
                  (((probToDag prob).pool.extract (n.a0.toNat + 1)
                      (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
                    if _ : cid.toNat < i then
                      evalDagNode (extendDag prob cert) (liftCertModel prob cert M₀) ρ cid.toNat
                    else none) =
                  (((probToDag prob).pool.extract (n.a0.toNat + 1)
                      (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
                    if _ : cid.toNat < i then evalDagNode (probToDag prob) M₀ ρ cid.toNat
                    else none) := by
                apply List.map_congr_left
                intro cid _
                split
                · rename_i hlt; exact ih cid.toNat hlt (by omega) ρ
                · rfl
              have hcond1 : (1 ≤ n.a1.toNat &&
                  n.a0.toNat + n.a1.toNat ≤ (extendDag prob cert).pool.size) = true := by
                simp [hge1, hpLe']
              have hcond2 : (1 ≤ n.a1.toNat &&
                  n.a0.toNat + n.a1.toNat ≤ (probToDag prob).pool.size) = true := by
                simp [probToDag, hge1, hpLe]
              rw [ite_eq_left_iff.mpr (fun h => (h hcond1).elim),
                  ite_eq_left_iff.mpr (fun h => (h hcond2).elim), hgetD, hgetD0, hextr, hvalsEq]
              have hsr : ∃ sr, prob.syms[symId.toNat]? = some sr :=
                ⟨prob.syms[symId.toNat], Array.getElem?_eq_getElem hsymLt⟩
              obtain ⟨sr, hsr⟩ := hsr
              have hsrCls := hcls.1 sr (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hsr))
              have h1 : symId.toNat < (probToSig prob).funs.length := by
                simp [probToSig, dagToSig, probToDag]; exact hsymLt
              have h2 : symId.toNat < (dagToSig (extendDag prob cert)).funs.length := by
                simp [dagToSig, extendDag]; omega
              exact evalSymApply_liftCertModel M₀ h1 h2
                (sig_funs_get_extendDag_eq hsymLt hsr hsrCls.1 hsrCls.2.1 hsrCls.2.2) _
            · have hf1 : (1 ≤ n.a1.toNat &&
                  n.a0.toNat + n.a1.toNat ≤ (extendDag prob cert).pool.size) = false := by
                simp [hge1]
              have hf2 : (1 ≤ n.a1.toNat &&
                  n.a0.toNat + n.a1.toNat ≤ (probToDag prob).pool.size) = false := by
                simp [hge1]
              rw [hf1, hf2]; rfl

theorem defaultVal_liftCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M₀ : Model (probToSig prob)) (σ : SmtSort) :
    (liftCertModel prob cert M₀).defaultVal σ = M₀.defaultVal σ := rfl

theorem defaultVal_restrictCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M : Model (dagToSig (extendDag prob cert))) (σ : SmtSort) :
    (restrictCertModel prob cert M).defaultVal σ = M.defaultVal σ := rfl

theorem defaultVarEnv_liftCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M₀ : Model (probToSig prob)) :
    (defaultVarEnv (liftCertModel prob cert M₀) : VarEnv M₀) = defaultVarEnv M₀ := rfl

theorem defaultVarEnv_restrictCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M : Model (dagToSig (extendDag prob cert))) :
    (defaultVarEnv (restrictCertModel prob cert M) : VarEnv M) = defaultVarEnv M := rfl

theorem liftCertModel_evalProbInExt_of_empty {prob : SundanceProb} {cert : SundanceCert}
    (hsx : cert.sortsX.size = 0) (hymx : cert.symsX.size = 0) (hnx : cert.nodesX.size = 0)
    (hpx : cert.poolX.size = 0) (hlx : cert.litX.size = 0)
    (M₀ : Model (probToSig prob)) (hprob : evalProb prob M₀) :
    EvalProbInExt prob cert (liftCertModel prob cert M₀) := by
  have hext : extendDag prob cert = probToDag prob := by
    have h1 : cert.sortsX = #[] := Array.eq_empty_of_size_eq_zero hsx
    have h2 : cert.symsX = #[] := Array.eq_empty_of_size_eq_zero hymx
    have h3 : cert.nodesX = #[] := Array.eq_empty_of_size_eq_zero hnx
    have h4 : cert.poolX = #[] := Array.eq_empty_of_size_eq_zero hpx
    have h5 : cert.litX = #[] := Array.eq_empty_of_size_eq_zero hlx
    simp [extendDag, probToDag, h1, h2, h3, h4, h5]
  have haux : ∀ (d : DagTable) (_ : d = probToDag prob),
      let M' : Model (dagToSig d) :=
        { R := M₀.R, realField := M₀.realField,
          U := M₀.U, uNonempty := M₀.uNonempty,
          D := M₀.D, dNonempty := M₀.dNonempty,
          sym := fun i =>
            let sigExt := dagToSig d
            let fExt := sigExt.funs.get i
            if h : i.val < (probToSig prob).funs.length then
              let fOrig := (probToSig prob).funs.get ⟨i.val, h⟩
              if heq : fOrig = fExt then castFunVal heq (M₀.sym ⟨i.val, h⟩)
              else defaultFunVal M₀ fExt.args fExt.ret
            else defaultFunVal M₀ fExt.args fExt.ret,
          divZ := M₀.divZ, modZ := M₀.modZ, divR := M₀.divR }
      DtModelAxioms (dagToSig d) (probToDtDecls prob) M' ∧
      ∀ tid ∈ prob.asserts.toList, evalBoolNode d M' (defaultVarEnv M') tid := by
    rintro _ rfl
    intro M'
    have hMeq : M' = M₀ := by
      cases M₀ with
      | mk R rf U uNe D dNe sym dz mz dr =>
        dsimp only [M']
        congr 1
        funext ⟨idx, hidx⟩
        simp [probToSig, hidx, castFunVal]
        rfl
    rw [hMeq]
    exact hprob
  exact haux (extendDag prob cert) hext

theorem liftCertModel_evalProbInExt {prob : SundanceProb} {cert : SundanceCert}
    (hwf : ProbDagWf prob)
    (hcls : (cert.sortsX.size = 0 ∧ cert.symsX.size = 0 ∧ cert.nodesX.size = 0 ∧
        cert.poolX.size = 0 ∧ cert.litX.size = 0) ∨ ProbExtClosed prob)
    (M₀ : Model (probToSig prob)) (hprob : evalProb prob M₀) :
    EvalProbInExt prob cert (liftCertModel prob cert M₀) := by
  rcases hcls with ⟨hsx, hymx, hnx, hpx, hlx⟩ | hcls
  · exact liftCertModel_evalProbInExt_of_empty hsx hymx hnx hpx hlx M₀ hprob
  · refine ⟨liftCertModel_dtModelAxioms hwf.2.2.2 M₀ hprob.1, fun tid htid => ?_⟩
    have hlt : tid.toNat < prob.nodes.size := hwf.2.1 tid htid
    have hhold := hprob.2 tid htid
    unfold evalBoolNode at hhold ⊢
    rw [defaultVarEnv_liftCertModel M₀,
      evalDagNode_liftCertModel (cert := cert) hwf hcls M₀ tid.toNat hlt]
    cases he : evalDagNode (probToDag prob) M₀ (defaultVarEnv M₀) tid.toNat with
    | none => rw [he] at hhold; exact hhold
    | some v =>
      rw [he] at hhold
      rcases v with ⟨σ, val⟩
      cases σ <;> exact hhold

/-- Forward `decodeCertBytes?` + `CertDagWf` + `liftCertModel` soundness theorem from
`sc_validate_cert`'s exact checks. -/
theorem decodeCertBytes?_of_checks {probBs certBs : List UInt8} {prob : SundanceProb}
    (_hprob : decodeProbBytes? probBs = some prob)
    (hprobWf : ProbDagWf prob)
    (h64 : 64 ≤ certBs.length)
    (hmag : rd32Bs certBs 0 = certMagic)
    (hver : rd32Bs certBs 4 = formatVersion)
    (hres : rd32Bs certBs 48 = 0 ∧ rd32Bs certBs 52 = 0 ∧
      rd32Bs certBs 56 = 0 ∧ rd32Bs certBs 60 = 0)
    (hlen : certBs.length = (certHdrFromBs certBs).layout.totalBytes)
    (hpoolCap : prob.pool.size + (rd32Bs certBs 20).toNat < 2 ^ 32)
    (hlitCap : prob.lits.size + (rd32Bs certBs 24).toNat < 2 ^ 32)
    (hsortsX : ∀ i < (rd32Bs certBs 8).toNat,
      let off := (certHdrFromBs certBs).layout.sortXOff + 16 * i
      let gid := prob.sorts.size + i
      (rd32Bs certBs off).toNat = gid ∧
      (rd32Bs certBs (off + 4)).toNat ≤ 9 ∧
      ((rd32Bs certBs (off + 4)).toNat = 3 → 0 < (rd32Bs certBs (off + 8)).toNat) ∧
      ((rd32Bs certBs (off + 4)).toNat = 4 →
        (rd32Bs certBs (off + 8)).toNat < gid ∧ (rd32Bs certBs (off + 12)).toNat < gid) ∧
      ((rd32Bs certBs (off + 4)).toNat = 6 → (rd32Bs certBs (off + 8)).toNat < gid))
    (hsymsX : ∀ i < (rd32Bs certBs 12).toNat,
      let off := (certHdrFromBs certBs).layout.symXOff + 16 * i
      ((rd32Bs certBs (off + 4)).toUInt8).toNat ≤ 3 ∧
      (rd32Bs certBs (off + 12)).toNat + ((rd32Bs certBs (off + 4)).toNat / 256) ≤
        (rd32Bs certBs 20).toNat)
    (hextClosed :
      (0 < (rd32Bs certBs 8).toNat ∨ 0 < (rd32Bs certBs 12).toNat ∨
       0 < (rd32Bs certBs 16).toNat ∨ 0 < (rd32Bs certBs 20).toNat ∨
       0 < (rd32Bs certBs 24).toNat) → ProbExtClosed prob)
    (hnodesX : CertNodesWireValid certBs
      (certHdrFromBs certBs).layout.nodeXOff (certHdrFromBs certBs).layout.poolXOff
      prob.nodes.size (rd32Bs certBs 16).toNat (rd32Bs certBs 20).toNat (rd32Bs certBs 24).toNat
      (prob.sorts.size + (rd32Bs certBs 8).toNat))
    (hsteps : StepsValidFrom
      (((List.range (rd32Bs certBs 32).toNat).map
        (fun i => rd32Bs certBs ((certHdrFromBs certBs).layout.stepOff + 4 * i))).toArray)
      (prob.nodes.size + (rd32Bs certBs 16).toNat)
      (rd32Bs certBs 28).toNat 0 0) :
    ∃ cert : SundanceCert,
      decodeCertBytes? certBs = some cert ∧
      CertDagWf prob cert ∧
      (∀ M₀ : Model (probToSig prob),
        evalProb prob M₀ → EvalProbInExt prob cert (liftCertModel prob cert M₀)) ∧
      cert.steps.size = (rd32Bs certBs 28).toNat := by
  let hdr := certHdrFromBs certBs
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := certLayout_bounds hdr
  have hlen' : certBs.length = hdr.layout.totalBytes := hlen
  have hval : hdr.headerValid = true := by
    simp [CertHeader.headerValid, hdr, certHdrFromBs, hmag, hver, hres]
  obtain ⟨hdrWs, hhw, hhd⟩ := certHeader_ofWords?_of_bs certBs h64
  change CertHeader.ofWords? hdrWs = some hdr at hhd
  obtain ⟨sortsX, hso, hsoSz, hsoGet⟩ := decodeSortRecs?_of_valid certBs hdr.layout.sortXOff
    hdr.nSortsX.toNat (by omega) (fun i hi => (hsortsX i hi).2.1)
  obtain ⟨symsX, hsy, hsySz, hsyGet⟩ := decodeSymRecs?_of_valid certBs hdr.layout.symXOff
    hdr.nSymsX.toNat (by omega) (fun i hi => (hsymsX i hi).1)
  obtain ⟨nodesX, hno, hnoSz, hnoGet⟩ := decodeNodeRecs?_of_valid certBs hdr.layout.nodeXOff
    hdr.nNodesX.toNat (by omega) (fun j hj => (hnodesX j hj).1)
  have hpo := decodeU32Array?_of_le certBs hdr.layout.poolXOff hdr.nPoolX.toNat (by omega)
  have hli := decodeU64Array?_of_le certBs hdr.layout.litXOff hdr.nLitX.toNat (by omega)
  have hsw := decodeU32Array?_of_le certBs hdr.layout.stepOff hdr.stepWords.toNat (by omega)
  let poolX :=
    ((List.range hdr.nPoolX.toNat).map
      (fun i => rd32Bs certBs (hdr.layout.poolXOff + 4 * i))).toArray
  let litX :=
    ((List.range hdr.nLitX.toNat).map
      (fun i => rd64Bs certBs (hdr.layout.litXOff + 8 * i))).toArray
  let stepWs :=
    ((List.range hdr.stepWords.toNat).map
      (fun i => rd32Bs certBs (hdr.layout.stepOff + 4 * i))).toArray
  obtain ⟨steps, hst, hstSz, hstAll⟩ := decodeStepsAux_of_valid stepWs
    (prob.nodes.size + hdr.nNodesX.toNat) hdr.nSteps.toNat 0 0 []
    (fun _ h => by cases h) (fun _ h => by simp at h) rfl hsteps
  dsimp only [stepWs] at hst
  let cert : SundanceCert := ⟨hdr, sortsX, symsX, nodesX, poolX, litX, steps,
    sliceBytes certBs hdr.layout.auxOff hdr.auxBytes.toNat⟩
  have hpoolXSz : poolX.size = hdr.nPoolX.toNat := by simp [poolX]
  have hlitXSz : litX.size = hdr.nLitX.toNat := by simp [litX]
  have hclsDisj :
      (cert.sortsX.size = 0 ∧ cert.symsX.size = 0 ∧ cert.nodesX.size = 0 ∧
        cert.poolX.size = 0 ∧ cert.litX.size = 0) ∨ ProbExtClosed prob := by
    by_cases hne : 0 < hdr.nSortsX.toNat ∨ 0 < hdr.nSymsX.toNat ∨
        0 < hdr.nNodesX.toNat ∨ 0 < hdr.nPoolX.toNat ∨ 0 < hdr.nLitX.toNat
    · exact Or.inr (hextClosed hne)
    · left
      simp only [cert, hsoSz, hsySz, hnoSz, hpoolXSz, hlitXSz]
      omega
  refine ⟨cert, ?_, ?_, fun M₀ hM => liftCertModel_evalProbInExt hprobWf hclsDisj M₀ hM,
    by simp only [cert, hstSz, Nat.zero_add]; rfl⟩
  · unfold decodeCertBytes? decodeSteps?
    simp only [Option.bind_eq_bind, hhw, hhd, Option.bind_some, hval, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hlen', bne_self_eq_false, hso, hsy, hno, hpo, hli, hsw, hst]
    rfl
  · refine ⟨hprobWf, ⟨?_, ?_⟩, ?_, ?_⟩
    · -- Sorts of extendDag
      have hallSorts : ∀ i < (prob.sorts ++ sortsX).size,
          ((prob.sorts ++ sortsX)[i]?).map (fun s => s.self.toNat) = some i ∧
          ∃ s, resolveSort (prob.sorts ++ sortsX) i = some s ∧ s.wf := by
        intro i
        induction i using Nat.strongRecOn with
        | ind i ih =>
          intro hi
          by_cases hilt : i < prob.sorts.size
          · have ⟨hself, s, hresS, hwf⟩ := hprobWf.1.1 i hilt
            rw [Array.getElem?_append_left hilt, resolveSort_append_left prob.sorts sortsX i hilt]
            exact ⟨hself, s, hresS, hwf⟩
          · have hj : i - prob.sorts.size < hdr.nSortsX.toNat := by
              simp only [Array.size_append, hsoSz] at hi; omega
            obtain ⟨r, hr, hself, hk, ha, hb'⟩ := hsoGet (i - prob.sorts.size) hj
            obtain ⟨hs0, _, hbv, harr, hseq⟩ := hsortsX (i - prob.sorts.size) hj
            have hget : (prob.sorts ++ sortsX)[i]? = some r := by
              rw [Array.getElem?_append_right (by omega)]; exact hr
            have hgid : prob.sorts.size + (i - prob.sorts.size) = i := by omega
            have hs0' :
                (rd32Bs certBs (hdr.layout.sortXOff + 16 * (i - prob.sorts.size))).toNat = i := by
              rw [hs0, hgid]
            refine ⟨by simp [hget, hself, hs0'], ?_⟩
            unfold resolveSort
            rw [hget]
            cases hrk : r.kind with
            | bool => exact ⟨.bool, by simp [hrk], trivial⟩
            | int => exact ⟨.int, by simp [hrk], trivial⟩
            | real => exact ⟨.real, by simp [hrk], trivial⟩
            | bv =>
              rw [hrk] at hk
              have hpos : 0 < r.a.toNat := by rw [ha]; exact hbv (by rw [← hk]; rfl)
              exact ⟨.bv r.a.toNat, by simp [hrk, hpos], hpos⟩
            | array =>
              rw [hrk] at hk
              obtain ⟨ha', hb''⟩ := harr (by rw [← hk]; rfl)
              have haLt : r.a.toNat < i := by rw [ha]; rw [hgid] at ha'; exact ha'
              have hbLt : r.b.toNat < i := by rw [hb']; rw [hgid] at hb''; exact hb''
              obtain ⟨_, sa, hsa, hwa⟩ := ih r.a.toNat haLt (by omega)
              obtain ⟨_, sb, hsb, hwb⟩ := ih r.b.toNat hbLt (by omega)
              exact ⟨.array sa sb, by simp [hrk, haLt, hbLt, hsa, hsb], ⟨hwa, hwb⟩⟩
            | usort => exact ⟨.usort r.a.toNat, by simp [hrk], trivial⟩
            | seq =>
              rw [hrk] at hk
              have haLt : r.a.toNat < i := by
                rw [ha]; rw [hgid] at hseq; exact hseq (by rw [← hk]; rfl)
              obtain ⟨_, sa, hsa, hwa⟩ := ih r.a.toNat haLt (by omega)
              exact ⟨.seq sa, by simp [hrk, haLt, hsa], hwa⟩
            | char => exact ⟨.char, by simp [hrk], trivial⟩
            | reglan => exact ⟨.regLan, by simp [hrk], trivial⟩
            | dt => exact ⟨.dt r.a.toNat, by simp [hrk], trivial⟩
      exact hallSorts
    · -- Nodes of extendDag
      intro i hi n hn
      by_cases hilt : i < prob.nodes.size
      · rw [extendDag] at hn
        simp only [cert] at hn
        rw [Array.getElem?_append_left hilt] at hn
        have ⟨hopOk, hsidLt, hch⟩ := hprobWf.1.2 i hilt n hn
        simp only [probToDag] at hsidLt
        refine ⟨hopOk, by simp only [extendDag, cert, Array.size_append]; omega, ?_⟩
        by_cases hpx0 : hdr.nPoolX.toNat = 0
        · have hpNil : poolX = #[] := by simp [poolX, hpx0]
          have hpoolEq : (extendDag prob cert).pool = prob.pool := by
            simp [extendDag, cert, hpNil]
          have hchEq : dagNodeChildIds (extendDag prob cert) n =
              dagNodeChildIds (probToDag prob) n := by
            unfold dagNodeChildIds; simp [probToDag, hpoolEq]
          rw [hchEq]; exact hch
        · have hcls := hextClosed
            (Or.inr (Or.inr (Or.inr (Or.inl (by change 0 < hdr.nPoolX.toNat; omega)))))
          have hnCls := hcls.2 n (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn))
          have hchEq : dagNodeChildIds (extendDag prob cert) n =
              dagNodeChildIds (probToDag prob) n := by
            unfold dagNodeChildIds
            cases hnar : n.ar with
            | inline0 | inline1 | inline2 | literal | symRef => simp
            | pooled =>
              have hleP : n.a0.toNat + n.a1.toNat ≤ prob.pool.size := hnCls.2.2.2.1 hnar
              simp only [extendDag, cert, probToDag]
              rw [array_extract_append_left prob.pool poolX _ _ hleP]
            | symApp =>
              have hleP : n.a0.toNat + n.a1.toNat ≤ prob.pool.size := (hnCls.2.2.2.2 hnar).1
              dsimp only
              split
              · simp only [extendDag, cert, probToDag]
                rw [array_extract_append_left prob.pool poolX _ _ hleP]
              · rfl
          rw [hchEq]; exact hch
      · -- Node in cert.nodesX (rebased by rebaseCertNode!)
        have hj : i - prob.nodes.size < hdr.nNodesX.toNat := by
          simp only [extendDag, cert, Array.size_append, Array.size_map, hnoSz] at hi; omega
        rw [extendDag] at hn; simp only [cert] at hn
        rw [Array.getElem?_append_right (by omega), Array.getElem?_map] at hn
        obtain ⟨r, hr, ha0, ha1, hop, har, hsid⟩ := hnoGet (i - prob.nodes.size) hj
        rw [hr, Option.map_some, Option.some.injEq] at hn
        subst hn
        obtain ⟨_, hopOk, hsidLt, h1, h2, h3, h4, h6⟩ := hnodesX (i - prob.nodes.size) hj
        have hgid : prob.nodes.size + (i - prob.nodes.size) = i := by omega
        have hopEq : (rebaseCertNode prob.pool.size prob.lits.size r).op = r.op := by
          cases h : r.ar <;> simp [rebaseCertNode, h]
        have hsidEq : (rebaseCertNode prob.pool.size prob.lits.size r).sortId = r.sortId := by
          cases h : r.ar <;> simp [rebaseCertNode, h]
        have harEq : (rebaseCertNode prob.pool.size prob.lits.size r).ar = r.ar := by
          cases h : r.ar <;> simp [rebaseCertNode, h]
        have ha1Eq : (rebaseCertNode prob.pool.size prob.lits.size r).a1 = r.a1 := by
          cases h : r.ar <;> simp [rebaseCertNode, h]
        refine ⟨by rw [hopEq]; exact scValidNodeOp_imp_isSome (by rw [hop]; exact hopOk),
          by rw [hsidEq, hsid]; simp only [extendDag, cert, Array.size_append, hsoSz]
             exact hsidLt, ?_⟩
        apply dagNodeChildIds_prob_lt
        · intro h
          rw [harEq] at h
          have hrb : (rebaseCertNode prob.pool.size prob.lits.size r).a0 = r.a0 := by
            unfold rebaseCertNode; rw [h]
          rw [hrb, ha0]; have ht := h1 (by rw [← har, h]; rfl); rw [hgid] at ht; exact ht
        · intro h
          rw [harEq] at h
          have hrb : (rebaseCertNode prob.pool.size prob.lits.size r).a0 = r.a0 := by
            unfold rebaseCertNode; rw [h]
          rw [hrb, ha1Eq, ha0, ha1]; have ht := h2 (by rw [← har, h]; rfl)
          rw [hgid] at ht; exact ht
        · intro h
          rw [harEq] at h
          obtain ⟨hpb', hall⟩ := h3 (by rw [← har, h]; rfl)
          have ha0Le : r.a0.toNat + r.a1.toNat ≤ hdr.nPoolX.toNat := by rw [ha0, ha1]; exact hpb'
          have hcap : prob.pool.size + hdr.nPoolX.toNat < 2 ^ 32 := hpoolCap
          have hrb : (rebaseCertNode prob.pool.size prob.lits.size r).a0.toNat =
              prob.pool.size + r.a0.toNat := by
            unfold rebaseCertNode; rw [h]; dsimp only
            rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          rw [hrb, ha1Eq]
          refine ⟨by simp only [extendDag, cert, Array.size_append, hpoolXSz]; omega, ?_⟩
          intro k hk
          have hltX : r.a0.toNat + k < poolX.size := by rw [hpoolXSz]; omega
          have hgetP : ((extendDag prob cert).pool.getD (prob.pool.size + r.a0.toNat + k) 0).toNat =
              (rd32Bs certBs (hdr.layout.poolXOff + 4 * (r.a0.toNat + k))).toNat := by
            rw [show prob.pool.size + r.a0.toNat + k = prob.pool.size + (r.a0.toNat + k) by omega]
            simp only [extendDag, cert, Array.getD_eq_getD_getElem?,
              Array.getElem?_append_right
                (by omega : prob.pool.size ≤ prob.pool.size + (r.a0.toNat + k)),
              Nat.add_sub_cancel_left, Array.getElem?_eq_getElem hltX, Option.getD_some,
              poolX, List.getElem_toArray, List.getElem_map, List.getElem_range]
          rw [hgetP, ha0]
          have ht := hall k (by rw [← ha1]; exact hk)
          rw [hgid] at ht; exact ht
        · intro h
          rw [harEq] at h
          obtain ⟨hpb', hargs⟩ := h6 (by rw [← har, h]; rfl)
          have ha0Le : r.a0.toNat + r.a1.toNat ≤ hdr.nPoolX.toNat := by rw [ha0, ha1]; exact hpb'
          have hcap : prob.pool.size + hdr.nPoolX.toNat < 2 ^ 32 := hpoolCap
          have hrb : (rebaseCertNode prob.pool.size prob.lits.size r).a0.toNat =
              prob.pool.size + r.a0.toNat := by
            unfold rebaseCertNode; rw [h]; dsimp only
            rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          rw [hrb, ha1Eq]
          refine ⟨by simp only [extendDag, cert, Array.size_append, hpoolXSz]; omega, ?_⟩
          intro k hk1 hk2
          have hltX : r.a0.toNat + k < poolX.size := by rw [hpoolXSz]; omega
          have hgetP : ((extendDag prob cert).pool.getD (prob.pool.size + r.a0.toNat + k) 0).toNat =
              (rd32Bs certBs (hdr.layout.poolXOff + 4 * (r.a0.toNat + k))).toNat := by
            rw [show prob.pool.size + r.a0.toNat + k = prob.pool.size + (r.a0.toNat + k) by omega]
            simp only [extendDag, cert, Array.getD_eq_getD_getElem?,
              Array.getElem?_append_right
                (by omega : prob.pool.size ≤ prob.pool.size + (r.a0.toNat + k)),
              Nat.add_sub_cancel_left, Array.getElem?_eq_getElem hltX, Option.getD_some,
              poolX, List.getElem_toArray, List.getElem_map, List.getElem_range]
          rw [hgetP, ha0]
          have ht := hargs k hk1 (by rw [← ha1]; exact hk2)
          rw [hgid] at ht; exact ht
    · -- Steps well-formed
      intro i hi step hstep
      obtain ⟨hop, hco, hpr⟩ := hstAll i hi step hstep
      refine ⟨hop, ?_, hpr⟩
      simpa [cert, hnoSz] using hco
    · -- CertOffsetsWf
      refine ⟨by simpa [cert, hpoolXSz, hdr, certHdrFromBs] using hpoolCap,
        by simpa [cert, hlitXSz, hdr, certHdrFromBs] using hlitCap, ?_, ?_⟩
      · intro sr hsrMem
        rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hsrMem
        obtain ⟨i, hi, rfl⟩ := hsrMem
        have hi' : i < hdr.nSymsX.toNat := by rw [← hsySz]; exact hi
        obtain ⟨r, hr, _, _, har, _, hpoff⟩ := hsyGet i hi'
        have hEq : symsX[i] = r := by
          rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at hr; exact hr
        rw [hEq, hpoff, har]
        have hshr : (rd32Bs certBs (hdr.layout.symXOff + 16 * i + 4) >>> 8).toNat =
            (rd32Bs certBs (hdr.layout.symXOff + 16 * i + 4)).toNat / 256 := by
          rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
        rw [hshr]
        have hsyB : (rd32Bs certBs (hdr.layout.symXOff + 16 * i + 12)).toNat +
            (rd32Bs certBs (hdr.layout.symXOff + 16 * i + 4)).toNat / 256 ≤ hdr.nPoolX.toNat :=
          (hsymsX i hi').2
        simpa [cert, hpoolXSz] using hsyB
      · intro n hnMem
        rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hnMem
        obtain ⟨j, hj, rfl⟩ := hnMem
        have hj' : j < hdr.nNodesX.toNat := by rw [← hnoSz]; exact hj
        obtain ⟨r, hr, ha0, ha1, _, har, _⟩ := hnoGet j hj'
        have hEq : nodesX[j] = r := by
          rw [Array.getElem?_eq_getElem hj, Option.some.injEq] at hr; exact hr
        rw [hEq]
        obtain ⟨_, _, _, _, _, h3, h4, h6⟩ := hnodesX j hj'
        constructor
        · intro hor
          cases hrar : r.ar with
          | pooled =>
            rw [ha0, ha1]
            simpa [cert, hpoolXSz, hdr, certHdrFromBs] using (h3 (by rw [← har, hrar]; rfl)).1
          | symApp =>
            rw [ha0, ha1]
            simpa [cert, hpoolXSz, hdr, certHdrFromBs] using (h6 (by rw [← har, hrar]; rfl)).1
          | inline0 | inline1 | inline2 | literal | symRef =>
            rw [hrar] at hor; cases hor
        · intro hlit
          cases hrar : r.ar with
          | literal =>
            rw [ha0, ha1]
            simpa [cert, hlitXSz, hdr, certHdrFromBs] using h4 (by rw [← har, hrar]; rfl)
          | inline0 | inline1 | inline2 | pooled | symRef | symApp =>
            rw [hrar] at hlit; cases hlit

/-! ## 7. Step Cursor Correspondence (`stepWordOff` ↔ `cert.steps[s]?`) -/

theorem decodeStepsAux_stepWordOff (bs : List UInt8) (stepOff stepWords : Nat)
    (stepWs : Array UInt32)
    (hstepWs : stepWs.size = stepWords ∧
      ∀ w < stepWords, stepWs[w]? = some (rd32Bs bs (stepOff + 4 * w))) :
    ∀ k pos acc steps,
      decodeStepsAux stepWs k pos acc = some steps →
      ∀ s < k,
        let wpos := stepWordOffAux bs stepOff s pos
        ∃ st, steps[acc.length + s]? = some st ∧
          wpos + 4 + st.hdr.nPrem.toNat + st.hdr.nArg.toNat ≤ stepWords ∧
          st.hdr.opc = (rd32Bs bs (stepOff + wpos * 4)).toUInt16 ∧
          st.hdr.flags = (rd32Bs bs (stepOff + wpos * 4) >>> 16).toUInt16 ∧
          st.hdr.concl = rd32Bs bs (stepOff + (wpos + 1) * 4) ∧
          st.hdr.nPrem = rd32Bs bs (stepOff + (wpos + 2) * 4) ∧
          st.hdr.nArg = rd32Bs bs (stepOff + (wpos + 3) * 4) ∧
          st.prems.size = st.hdr.nPrem.toNat ∧
          st.args.size = st.hdr.nArg.toNat ∧
          (∀ p < st.hdr.nPrem.toNat,
            st.prems[p]? = some (rd32Bs bs (stepOff + (wpos + 4 + p) * 4))) ∧
          (∀ a < st.hdr.nArg.toNat,
            st.args[a]? = some (rd32Bs bs (stepOff + (wpos + 4 + st.hdr.nPrem.toNat + a) * 4))) ∧
          stepWordOffAux bs stepOff (s + 1) pos =
            wpos + 4 + st.hdr.nPrem.toNat + st.hdr.nArg.toNat := by
  intro k
  induction k with
  | zero => intro _ _ _ _ s hs; omega
  | succ k ih =>
    intro pos acc steps hdec s hs
    unfold decodeStepsAux at hdec
    split at hdec
    · rename_i h3
      dsimp only at hdec
      split at hdec
      · rename_i hnext
        have hg : ∀ w (hw : w < stepWs.size), stepWs[w] = rd32Bs bs (stepOff + 4 * w) := by
          intro w hw
          have h := hstepWs.2 w (by omega)
          rw [Array.getElem?_eq_getElem hw, Option.some.injEq] at h
          exact h
        have h0 := hg pos (by omega)
        have h1 := hg (pos + 1) (by omega)
        have h2 := hg (pos + 2) (by omega)
        have h3' := hg (pos + 3) (by omega)
        let hdr := StepHeader.ofRaw ⟨stepWs[pos], stepWs[pos + 1], stepWs[pos + 2], stepWs[pos + 3]⟩
        let prems := stepWs.extract (pos + 4) (pos + 4 + hdr.nPrem.toNat)
        let args := stepWs.extract (pos + 4 + hdr.nPrem.toNat)
          (pos + 4 + hdr.nPrem.toNat + hdr.nArg.toNat)
        let stNew : DecodedStep := ⟨hdr, prems, args⟩
        have hnext' : pos + 4 + hdr.nPrem.toNat + hdr.nArg.toNat ≤ stepWs.size := hnext
        cases s with
        | zero =>
          have hpref : ∃ suf, steps.toList = (stNew :: acc).reverse ++ suf := by
            have hgen : ∀ m p a r, decodeStepsAux stepWs m p a = some r →
                ∃ suf, r.toList = a.reverse ++ suf := by
              intro m
              induction m with
              | zero =>
                intro p a r hr
                unfold decodeStepsAux at hr
                split at hr
                · cases hr; exact ⟨[], by simp⟩
                · cases hr
              | succ m ihm =>
                intro p a r hr
                unfold decodeStepsAux at hr
                split at hr
                · dsimp only at hr
                  split at hr
                  · obtain ⟨suf, hsuf⟩ := ihm _ _ r hr
                    exact ⟨_ :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf⟩
                  · cases hr
                · cases hr
            exact hgen k _ (stNew :: acc) steps hdec
          obtain ⟨suf, hsuf⟩ := hpref
          have hget : steps[acc.length + 0]? = some stNew := by
            rw [← Array.getElem?_toList, hsuf, List.reverse_cons, List.append_assoc,
              Nat.add_zero, List.getElem?_append_right (by simp)]
            simp
          have hnp : hdr.nPrem = rd32Bs bs (stepOff + (pos + 2) * 4) := by
            simp only [hdr, StepHeader.ofRaw, h2, Nat.mul_comm 4]
          have hna : hdr.nArg = rd32Bs bs (stepOff + (pos + 3) * 4) := by
            simp only [hdr, StepHeader.ofRaw, h3', Nat.mul_comm 4]
          dsimp only [stepWordOffAux]
          refine ⟨stNew, hget, ?_,
            by simp only [stNew, hdr, StepHeader.ofRaw, h0, Nat.mul_comm 4],
            by simp only [stNew, hdr, StepHeader.ofRaw, h0, Nat.mul_comm 4],
            by simp only [stNew, hdr, StepHeader.ofRaw, h1, Nat.mul_comm 4],
            hnp, hna,
            by simp only [stNew, prems, Array.size_extract]; omega,
            by simp only [stNew, args, Array.size_extract]; omega,
            ?_, ?_, ?_⟩
          · change pos + 4 + hdr.nPrem.toNat + hdr.nArg.toNat ≤ stepWords
            omega
          · intro p hp
            dsimp only [stNew] at hp ⊢
            have hlt : p < prems.size := by simp only [prems, Array.size_extract]; omega
            rw [Array.getElem?_eq_getElem hlt]
            simp only [prems, Array.getElem_extract, hg (pos + 4 + p) (by omega),
              show 4 * (pos + 4 + p) = (pos + 4 + p) * 4 by omega]
          · intro a ha
            dsimp only [stNew] at ha ⊢
            have hlt : a < args.size := by simp only [args, Array.size_extract]; omega
            rw [Array.getElem?_eq_getElem hlt]
            simp only [args, Array.getElem_extract,
              hg (pos + 4 + hdr.nPrem.toNat + a) (by omega),
              show 4 * (pos + 4 + hdr.nPrem.toNat + a) =
                (pos + 4 + hdr.nPrem.toNat + a) * 4 by omega]
          · dsimp only [stNew]; simp only [← hnp, ← hna]
        | succ s' =>
          have hnextEq : pos + 4 + (rd32Bs bs (stepOff + (pos + 2) * 4)).toNat +
              (rd32Bs bs (stepOff + (pos + 3) * 4)).toNat =
              pos + 4 + hdr.nPrem.toNat + hdr.nArg.toNat := by
            simp only [hdr, StepHeader.ofRaw, h2, h3', Nat.mul_comm 4]
          have hsub := ih (pos + 4 + hdr.nPrem.toNat + hdr.nArg.toNat) (stNew :: acc) steps hdec s'
            (by omega)
          have hposEq : stepWordOffAux bs stepOff (s' + 1) pos =
              stepWordOffAux bs stepOff s' (pos + 4 + hdr.nPrem.toNat + hdr.nArg.toNat) := by
            simp only [stepWordOffAux, hnextEq]
          have hposEq2 : stepWordOffAux bs stepOff (s' + 2) pos =
              stepWordOffAux bs stepOff (s' + 1) (pos + 4 + hdr.nPrem.toNat + hdr.nArg.toNat) := by
            simp only [stepWordOffAux, hnextEq]
          obtain ⟨st, hget, hrest⟩ := hsub
          refine ⟨st, ?_, ?_⟩
          · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 s'] using hget
          · simpa only [hposEq, hposEq2] using hrest
      · cases hdec
    · cases hdec

theorem decodeCertBytes?_stepWordOff {certBs : List UInt8} {cert : SundanceCert}
    (hcert : decodeCertBytes? certBs = some cert) {s : Nat} (hs : s < cert.steps.size) :
    let stepOff := cert.hdr.layout.stepOff
    let wpos := stepWordOff certBs stepOff s
    ∃ st, cert.steps[s]? = some st ∧
      wpos + 4 + st.hdr.nPrem.toNat + st.hdr.nArg.toNat ≤ cert.hdr.stepWords.toNat ∧
      st.hdr.opc = (rd32Bs certBs (stepOff + wpos * 4)).toUInt16 ∧
      st.hdr.flags = (rd32Bs certBs (stepOff + wpos * 4) >>> 16).toUInt16 ∧
      st.hdr.concl = rd32Bs certBs (stepOff + (wpos + 1) * 4) ∧
      st.hdr.nPrem = rd32Bs certBs (stepOff + (wpos + 2) * 4) ∧
      st.hdr.nArg = rd32Bs certBs (stepOff + (wpos + 3) * 4) ∧
      st.prems.size = st.hdr.nPrem.toNat ∧
      st.args.size = st.hdr.nArg.toNat ∧
      (∀ p < st.hdr.nPrem.toNat,
        st.prems[p]? = some (rd32Bs certBs (stepOff + (wpos + 4 + p) * 4))) ∧
      (∀ a < st.hdr.nArg.toNat,
        st.args[a]? = some (rd32Bs certBs (stepOff + (wpos + 4 + st.hdr.nPrem.toNat + a) * 4))) ∧
      stepWordOff certBs stepOff (s + 1) =
        wpos + 4 + st.hdr.nPrem.toNat + st.hdr.nArg.toNat := by
  have he := decodeCertBytes?_elim hcert
  obtain ⟨stepWs, hsw, hst⟩ := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, hswSz, hswGet⟩ := decodeU32Array?_elim hsw
  have hsz : cert.steps.size = cert.hdr.nSteps.toNat := by
    have hgen : ∀ k pos acc r, decodeStepsAux stepWs k pos acc = some r →
        r.size = acc.length + k := by
      intro k
      induction k with
      | zero =>
        intro pos acc r hr; unfold decodeStepsAux at hr
        split at hr <;> cases hr; simp
      | succ k ih =>
        intro pos acc r hr; unfold decodeStepsAux at hr
        split at hr
        · dsimp only at hr
          split at hr
          · have := ih _ _ r hr; simp at this; omega
          · cases hr
        · cases hr
    have := hgen cert.hdr.nSteps.toNat 0 [] cert.steps hst
    simpa using this
  have hres := decodeStepsAux_stepWordOff certBs cert.hdr.layout.stepOff cert.hdr.stepWords.toNat
    stepWs ⟨hswSz, hswGet⟩ cert.hdr.nSteps.toNat 0 [] cert.steps hst s (by omega)
  simpa [stepWordOff] using hres

/-! ## 8. `BbTreeNode` & `LitMapEntry` Forward Decoders -/

theorem bbTreeNode_ofBytesLE?_slice24 (bs : List UInt8) (off : Nat)
    (h : off + 24 ≤ bs.length) (htag : (rd32Bs bs off).toNat ≤ 1) :
    ∃ n : BbTreeNode,
      BbTreeNode.ofBytesLE? (sliceBytes bs off 24) = some n ∧
      n.tag.toUInt32 = rd32Bs bs off ∧
      n.w1 = rd32Bs bs (off + 4) ∧ n.w2 = rd32Bs bs (off + 8) ∧
      n.w3 = rd32Bs bs (off + 12) ∧ n.w4 = rd32Bs bs (off + 16) ∧
      n.w5 = rd32Bs bs (off + 20) := by
  have h24 : (24 : Nat) = 20 + 4 := rfl
  have h20 : (20 : Nat) = 16 + 4 := rfl
  have h16 : (16 : Nat) = 12 + 4 := rfl
  have h12 : (12 : Nat) = 8 + 4 := rfl
  have h8 : (8 : Nat) = 4 + 4 := rfl
  have hsl : sliceBytes bs off 24 =
      [bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0, bs.getD (off + 3) 0,
       bs.getD (off + 4) 0, bs.getD (off + 5) 0, bs.getD (off + 6) 0, bs.getD (off + 7) 0,
       bs.getD (off + 8) 0, bs.getD (off + 9) 0, bs.getD (off + 10) 0, bs.getD (off + 11) 0,
       bs.getD (off + 12) 0, bs.getD (off + 13) 0, bs.getD (off + 14) 0, bs.getD (off + 15) 0,
       bs.getD (off + 16) 0, bs.getD (off + 17) 0, bs.getD (off + 18) 0, bs.getD (off + 19) 0,
       bs.getD (off + 20) 0, bs.getD (off + 21) 0, bs.getD (off + 22) 0, bs.getD (off + 23) 0] := by
    rw [h24, sliceBytes_cons4 bs off 20 (by omega),
        h20, sliceBytes_cons4 bs (off + 4) 16 (by omega),
        h16, sliceBytes_cons4 bs (off + 4 + 4) 12 (by omega),
        h12, sliceBytes_cons4 bs (off + 4 + 4 + 4) 8 (by omega),
        h8, sliceBytes_cons4 bs (off + 4 + 4 + 4 + 4) 4 (by omega),
        sliceBytes_4 bs (off + 4 + 4 + 4 + 4 + 4) (by omega)]
  have htagCases : rd32Bs bs off = 0 ∨ rd32Bs bs off = 1 := by
    have : (rd32Bs bs off).toNat = 0 ∨ (rd32Bs bs off).toNat = 1 := by omega
    rw [← @UInt32.ofNat_toNat (rd32Bs bs off)]
    rcases this with h0 | h0
    · left; rw [h0]; rfl
    · right; rw [h0]; rfl
  rcases htagCases with ht0 | ht1
  · refine ⟨⟨.leafLfk, rd32Bs bs (off + 4), rd32Bs bs (off + 8), rd32Bs bs (off + 12),
      rd32Bs bs (off + 16), rd32Bs bs (off + 20)⟩, ?_, ht0.symm, rfl, rfl, rfl, rfl, rfl⟩
    rw [hsl]
    simp only [BbTreeNode.ofBytesLE?, u32OfBytesLE?, Option.bind_eq_bind, Option.bind_some]
    have : (bs.getD off 0).toUInt32 ||| ((bs.getD (off + 1) 0).toUInt32 <<< 8) |||
        ((bs.getD (off + 2) 0).toUInt32 <<< 16) ||| ((bs.getD (off + 3) 0).toUInt32 <<< 24) = 0 :=
      ht0
    rw [this]; rfl
  · refine ⟨⟨.splitInt, rd32Bs bs (off + 4), rd32Bs bs (off + 8), rd32Bs bs (off + 12),
      rd32Bs bs (off + 16), rd32Bs bs (off + 20)⟩, ?_, ht1.symm, rfl, rfl, rfl, rfl, rfl⟩
    rw [hsl]
    simp only [BbTreeNode.ofBytesLE?, u32OfBytesLE?, Option.bind_eq_bind, Option.bind_some]
    have : (bs.getD off 0).toUInt32 ||| ((bs.getD (off + 1) 0).toUInt32 <<< 8) |||
        ((bs.getD (off + 2) 0).toUInt32 <<< 16) ||| ((bs.getD (off + 3) 0).toUInt32 <<< 24) = 1 :=
      ht1
    rw [this]; rfl

theorem decodeBbTree?_of_valid (aux : List UInt8) (off count : Nat)
    (hle : off + 24 * count ≤ aux.length)
    (htag : ∀ i < count, (rd32Bs aux (off + 24 * i)).toNat ≤ 1) :
    ∃ nodes : Array BbTreeNode,
      decodeBbTree? aux off count = some nodes ∧ nodes.size = count ∧
      ∀ i < count, ∃ n : BbTreeNode, nodes[i]? = some n ∧
        n.tag.toUInt32 = rd32Bs aux (off + 24 * i) ∧
        n.w1 = rd32Bs aux (off + 24 * i + 4) ∧
        n.w2 = rd32Bs aux (off + 24 * i + 8) ∧
        n.w3 = rd32Bs aux (off + 24 * i + 12) ∧
        n.w4 = rd32Bs aux (off + 24 * i + 16) ∧
        n.w5 = rd32Bs aux (off + 24 * i + 20) := by
  let g : Nat → BbTreeNode := fun pos =>
    ⟨if rd32Bs aux pos == 0 then .leafLfk else .splitInt,
     rd32Bs aux (pos + 4), rd32Bs aux (pos + 8), rd32Bs aux (pos + 12),
     rd32Bs aux (pos + 16), rd32Bs aux (pos + 20)⟩
  have haux : ∀ k o acc, o + 24 * k ≤ aux.length →
      (∀ i < k, (rd32Bs aux (o + 24 * i)).toNat ≤ 1) →
      decodeBbTreeAux k (sliceBytes aux o (24 * k)) acc =
        some (acc.reverse ++ (List.range k).map (fun i => g (o + 24 * i))) := by
    intro k
    induction k with
    | zero => intro o acc _ _; simp [decodeBbTreeAux, sliceBytes]
    | succ k ih =>
      intro o acc hle' ht'
      have hlen : (sliceBytes aux o (24 * (k + 1))).length = 24 * (k + 1) :=
        sliceBytes_length aux o (24 * (k + 1)) hle'
      have hnotlt : ¬ (sliceBytes aux o (24 * (k + 1))).length < 24 := by omega
      have htake : (sliceBytes aux o (24 * (k + 1))).take 24 = sliceBytes aux o 24 := by
        unfold sliceBytes; rw [List.take_take, Nat.min_eq_left (by omega)]
      have hdrop :
          (sliceBytes aux o (24 * (k + 1))).drop 24 = sliceBytes aux (o + 24) (24 * k) := by
        unfold sliceBytes
        rw [List.drop_take, List.drop_drop, show 24 * (k + 1) - 24 = 24 * k by omega]
      obtain ⟨n0, hn0, ht0, hw1, hw2, hw3, hw4, hw5⟩ :=
        bbTreeNode_ofBytesLE?_slice24 aux o (by omega) (by simpa using ht' 0 (by omega))
      have hn0Eq : n0 = g o := by
        rcases n0 with ⟨tg, w1, w2, w3, w4, w5⟩
        simp only at ht0 hw1 hw2 hw3 hw4 hw5
        subst hw1; subst hw2; subst hw3; subst hw4; subst hw5
        cases tg <;> simp [g, ← ht0, BbNodeTag.toUInt32]
      rw [hn0Eq] at hn0
      unfold decodeBbTreeAux bbNodeBytes
      simp only [hnotlt, ↓reduceIte, htake, hn0, hdrop]
      rw [ih (o + 24) (g o :: acc) (by omega) (fun j hj => by
        have := ht' (j + 1) (by omega)
        rwa [show o + 24 * (j + 1) = o + 24 + 24 * j by omega] at this)]
      congr 1
      rw [List.reverse_cons, List.append_assoc, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [List.cons_append, List.nil_append, Nat.mul_zero, Nat.add_zero]
      congr 2; apply List.map_congr_left; intro j _; simp only [Function.comp_apply]; congr 1; omega
  refine ⟨((List.range count).map (fun i => g (off + 24 * i))).toArray, ?_, by simp, ?_⟩
  · unfold decodeBbTree? bbNodeBytes
    simp only [hle, ↓reduceIte, haux count off [] hle htag, List.reverse_nil, List.nil_append,
      Option.map_some]
  · intro i hi
    refine ⟨g (off + 24 * i), by simp [hi], ?_, rfl, rfl, rfl, rfl, rfl⟩
    have ht := htag i hi
    have hEq : rd32Bs aux (off + 24 * i) = 0 ∨ rd32Bs aux (off + 24 * i) = 1 := by
      have : (rd32Bs aux (off + 24 * i)).toNat = 0 ∨
          (rd32Bs aux (off + 24 * i)).toNat = 1 := by omega
      rw [← @UInt32.ofNat_toNat (rd32Bs aux (off + 24 * i))]
      rcases this with h0 | h0
      · left; rw [h0]; rfl
      · right; rw [h0]; rfl
    rcases hEq with h0 | h0 <;> simp [g, h0, BbNodeTag.toUInt32]

theorem decodeLitMap?_of_valid (aux : List UInt8) (off count : Nat)
    (hle : off + 8 * count ≤ aux.length) :
    ∃ lm : Array LitMapEntry,
      decodeLitMap? aux off count = some lm ∧ lm.size = count ∧
      ∀ i < count, lm[i]? = some ⟨rd32Bs aux (off + 8 * i), rd32Bs aux (off + 8 * i + 4)⟩ := by
  let g : Nat → LitMapEntry := fun pos => ⟨rd32Bs aux pos, rd32Bs aux (pos + 4)⟩
  have haux : ∀ k o acc, o + 8 * k ≤ aux.length →
      decodeLitMapAux k (sliceBytes aux o (8 * k)) acc =
        some (acc.reverse ++ (List.range k).map (fun i => g (o + 8 * i))) := by
    intro k
    induction k with
    | zero => intro o acc _; simp [decodeLitMapAux, sliceBytes]
    | succ k ih =>
      intro o acc hle'
      have hlen : (sliceBytes aux o (8 * (k + 1))).length = 8 * (k + 1) :=
        sliceBytes_length aux o (8 * (k + 1)) hle'
      have hnotlt : ¬ (sliceBytes aux o (8 * (k + 1))).length < 8 := by omega
      have htake : (sliceBytes aux o (8 * (k + 1))).take 8 = sliceBytes aux o 8 := by
        unfold sliceBytes; rw [List.take_take, Nat.min_eq_left (by omega)]
      have hdrop : (sliceBytes aux o (8 * (k + 1))).drop 8 = sliceBytes aux (o + 8) (8 * k) := by
        unfold sliceBytes
        rw [List.drop_take, List.drop_drop, show 8 * (k + 1) - 8 = 8 * k by omega]
      have h8 : sliceBytes aux o 8 =
          [aux.getD o 0, aux.getD (o + 1) 0, aux.getD (o + 2) 0, aux.getD (o + 3) 0,
           aux.getD (o + 4) 0, aux.getD (o + 5) 0, aux.getD (o + 6) 0, aux.getD (o + 7) 0] := by
        rw [show (8 : Nat) = 4 + 4 from rfl, sliceBytes_cons4 aux o 4 (by omega),
            sliceBytes_4 aux (o + 4) (by omega)]
      have hent : LitMapEntry.ofBytesLE? (sliceBytes aux o 8) = some (g o) := by
        rw [h8]; rfl
      unfold decodeLitMapAux litMapEntryBytes
      simp only [hnotlt, ↓reduceIte, htake, hent, hdrop]
      rw [ih (o + 8) (g o :: acc) (by omega)]
      congr 1
      rw [List.reverse_cons, List.append_assoc, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [List.cons_append, List.nil_append, Nat.mul_zero, Nat.add_zero]
      congr 2; apply List.map_congr_left; intro j _; simp only [Function.comp_apply]; congr 1; omega
  refine ⟨((List.range count).map (fun i => g (off + 8 * i))).toArray, ?_, by simp, ?_⟩
  · unfold decodeLitMap? litMapEntryBytes
    simp only [hle, ↓reduceIte, haux count off [] hle, List.reverse_nil, List.nil_append,
      Option.map_some]
  · intro i hi; simp [hi, g]

end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
