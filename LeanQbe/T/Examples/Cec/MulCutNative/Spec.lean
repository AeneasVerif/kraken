/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig

@[expose] public section

/-!
# Pure-Lean AIG Sub-Circuit Cut/Substitution Specification & Soundness
  (`LeanQbe.T.Examples.Cec.MulCutNative.Spec`)

Zero-custom-axiom (`<= std3`, `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` warnings)
specification and soundness proofs for structural AIG cut/substitution checking:

1. **Flat Little-Endian `UInt32` Wire Format (`word32At`, `MulCutProblem`, `encodeMulCutProblem`,
   `parseMulCutProblem`):**
   Header `[nPi, nCut, nOut, nTgt, nLane, nShell]` followed contiguously by `tgtAnds`, `tgtOuts`,
   `laneAnds`, `laneOuts`, `laneToTgt`, `shellAnds`, `shellOuts`, `shellToTgt`.
2. **One-Pass Linear Checker (`checkAigCutSubst`):**
   Verifies `O(|tgt| + |lanes| + |shell|)`:
   - Acyclicity (`Wf`) of `tgt`, `lanes`, and `shell`, plus output literal bounds;
   - Every lane gate `i` matches its target literal `laneToTgt[i]` via `gateMatch`
     (structural AND with optional operand swap, plus constant/idempotent rules);
   - Every shell PI `p ≤ nPi` maps to `p`, and cut-point `nPi < p ≤ nPi + nCut` maps to
     `mapLaneLit laneOuts[p - nPi - 1]`;
   - Every shell gate `j` matches `shellToTgt[j]` via `gateMatch`;
   - Every shell output `o` maps identically to `tgtOuts[o]`.
3. **Soundness & Compositional Equivalence (`checkAigCutSubst_sound`,
   `miterEquiv_of_cutSubst_lanes_shell`):**
   Composes Gold cut-subst + Impl cut-subst + lane equivalence (`shippedAriscaProc`) + shell
   equivalence (`cecFdProc`) directly into target AIG output equivalence `<= std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.MulCutNative

open LeanQbe.T.Examples.Bitblast.Ref

/-! ## 1. Little-Endian `UInt32` Word Codec & Flat Wire Format -/

/-- Upper bound `2^28` on all counts in a `MulCutProblem` header (guarantees zero `u32`/`u64`
overflow in `4 * idx` byte offsets and `2 * node` literal encodings). -/
def mulCutMaxCount : Nat := 268435456

/-- Read a little-endian `BitVec 32` word at word index `idx` (byte offset `4 * idx`) from `bs`. -/
def word32AtBv (bs : List UInt8) (idx : Nat) : BitVec 32 :=
  let off := 4 * idx
  BitVec.ofNat 32 (bs.getD off 0).toNat |||
    (BitVec.ofNat 32 (bs.getD (off + 1) 0).toNat <<< 8) |||
    (BitVec.ofNat 32 (bs.getD (off + 2) 0).toNat <<< 16) |||
    (BitVec.ofNat 32 (bs.getD (off + 3) 0).toNat <<< 24)

/-- Read a little-endian `UInt32` word at word index `idx` from `bs`. -/
def word32At (bs : List UInt8) (idx : Nat) : UInt32 :=
  UInt32.ofBitVec (word32AtBv bs idx)

/-- Encode a single `UInt32` into 4 little-endian bytes. -/
def u32ToBytesLE (w : UInt32) : List UInt8 :=
  [ UInt8.ofNat (w.toNat % 256)
  , UInt8.ofNat ((w.toNat / 256) % 256)
  , UInt8.ofNat ((w.toNat / 65536) % 256)
  , UInt8.ofNat ((w.toNat / 16777216) % 256) ]

/-- Encode a list of `UInt32` words into contiguous little-endian bytes. -/
def wordsToBytesLE (ws : List UInt32) : List UInt8 :=
  ws.flatMap u32ToBytesLE

/-- Complete AIG sub-circuit cut/substitution problem with node-correspondence witnesses. -/
structure MulCutProblem where
  nPi        : Nat
  nCut       : Nat
  nOut       : Nat
  tgt        : Aig
  tgtOuts    : Array UInt32
  lanes      : Aig
  laneOuts   : Array UInt32
  laneToTgt  : Array UInt32
  shell      : Aig
  shellOuts  : Array UInt32
  shellToTgt : Array UInt32

/-- Total `UInt32` word count of the flat wire encoding for dimensions
`(nPi, nCut, nOut, nTgt, nLane, nShell)`. -/
def mulCutTotalWords (nCut nOut nTgt nLane nShell : Nat) : Nat :=
  6 + 2 * nTgt + nOut + 2 * nLane + nCut + nLane + 2 * nShell + nOut + nShell

/-- Word offsets of all 8 payload sections in the flat `UInt32` wire format. -/
def offTgtAnds   : Nat := 6
def offTgtOuts   (nTgt : Nat) : Nat := 6 + 2 * nTgt
def offLaneAnds  (nTgt nOut : Nat) : Nat := 6 + 2 * nTgt + nOut
def offLaneOuts  (nTgt nOut nLane : Nat) : Nat := 6 + 2 * nTgt + nOut + 2 * nLane
def offLaneMap   (nTgt nOut nLane nCut : Nat) : Nat := 6 + 2 * nTgt + nOut + 2 * nLane + nCut
def offShellAnds (nTgt nOut nLane nCut : Nat) : Nat :=
  6 + 2 * nTgt + nOut + 2 * nLane + nCut + nLane
def offShellOuts (nTgt nOut nLane nCut nShell : Nat) : Nat :=
  6 + 2 * nTgt + nOut + 2 * nLane + nCut + nLane + 2 * nShell
def offShellMap  (nTgt nOut nLane nCut nShell : Nat) : Nat :=
  6 + 2 * nTgt + nOut + 2 * nLane + nCut + nLane + 2 * nShell + nOut

/-- Read `count` consecutive `(UInt32 × UInt32)` AND-gate pairs starting at word index `off`. -/
def readAndPairs (bs : List UInt8) (off count : Nat) : Array (UInt32 × UInt32) :=
  Array.ofFn (n := count) fun i =>
    (word32At bs (off + 2 * i.val), word32At bs (off + 2 * i.val + 1))

/-- Read `count` consecutive `UInt32` words starting at word index `off`. -/
def readWords (bs : List UInt8) (off count : Nat) : Array UInt32 :=
  Array.ofFn (n := count) fun i => word32At bs (off + i.val)

/-- Parse a `MulCutProblem` directly from the flat little-endian `UInt32` byte buffer. -/
def parseMulCutProblem (bs : List UInt8) : Option MulCutProblem :=
  if bs.length < 24 then none
  else
    let nPi    := (word32At bs 0).toNat
    let nCut   := (word32At bs 1).toNat
    let nOut   := (word32At bs 2).toNat
    let nTgt   := (word32At bs 3).toNat
    let nLane  := (word32At bs 4).toNat
    let nShell := (word32At bs 5).toNat
    let tot    := mulCutTotalWords nCut nOut nTgt nLane nShell
    if nPi < mulCutMaxCount && nCut < mulCutMaxCount && nOut < mulCutMaxCount &&
       nTgt < mulCutMaxCount && nLane < mulCutMaxCount && nShell < mulCutMaxCount &&
       bs.length == 4 * tot then
      let tgtAnds   := readAndPairs bs offTgtAnds nTgt
      let tgtOuts   := readWords bs (offTgtOuts nTgt) nOut
      let laneAnds  := readAndPairs bs (offLaneAnds nTgt nOut) nLane
      let laneOuts  := readWords bs (offLaneOuts nTgt nOut nLane) nCut
      let laneMap   := readWords bs (offLaneMap nTgt nOut nLane nCut) nLane
      let shellAnds := readAndPairs bs (offShellAnds nTgt nOut nLane nCut) nShell
      let shellOuts := readWords bs (offShellOuts nTgt nOut nLane nCut nShell) nOut
      let shellMap  := readWords bs (offShellMap nTgt nOut nLane nCut nShell) nShell
      some
        { nPi        := nPi
        , nCut       := nCut
        , nOut       := nOut
        , tgt        := { A := nPi, nodes := tgtAnds }
        , tgtOuts    := tgtOuts
        , lanes      := { A := nPi, nodes := laneAnds }
        , laneOuts   := laneOuts
        , laneToTgt  := laneMap
        , shell      := { A := nPi + nCut, nodes := shellAnds }
        , shellOuts  := shellOuts
        , shellToTgt := shellMap }
    else none

/-- Flatten a list of `(UInt32 × UInt32)` AND-gate pairs into `[a0, b0, a1, b1, ...]`. -/
def flattenAndPairs (ands : Array (UInt32 × UInt32)) : List UInt32 :=
  ands.toList.flatMap fun p => [p.1, p.2]

/-- Encode a `MulCutProblem` into the flat little-endian `UInt32` wire format. -/
def encodeMulCutProblem (p : MulCutProblem) : List UInt8 :=
  let hdr : List UInt32 :=
    [ UInt32.ofNat p.nPi, UInt32.ofNat p.nCut, UInt32.ofNat p.nOut
    , UInt32.ofNat p.tgt.nodes.size, UInt32.ofNat p.lanes.nodes.size
    , UInt32.ofNat p.shell.nodes.size ]
  wordsToBytesLE <|
    hdr ++
    flattenAndPairs p.tgt.nodes ++
    p.tgtOuts.toList ++
    flattenAndPairs p.lanes.nodes ++
    p.laneOuts.toList ++
    p.laneToTgt.toList ++
    flattenAndPairs p.shell.nodes ++
    p.shellOuts.toList ++
    p.shellToTgt.toList

/-! ## 2. Structural AIG Cut/Substitution Checker (`checkAigCutSubst`) -/

/-- Composed input valuation for `shell`: regular PIs `1..nPi` evaluate via `ρ`, while cut-point
PIs `nPi + 1 .. nPi + nCut` evaluate via `lanes.evalLit ρ laneOuts[p - nPi - 1]`. -/
def substEnv (nPi : Nat) (lanes : Aig) (laneOuts : Array UInt32) (ρ : Nat → Bool)
    (p : Nat) : Bool :=
  if p ≤ nPi then ρ p
  else lanes.evalLit ρ (laneOuts.getD (p - nPi - 1) 0)

/-- Map a literal of `lanes` into its witness target literal in `tgt`. -/
def mapLaneLit (nPi : Nat) (laneToTgt : Array UInt32) (l : UInt32) : UInt32 :=
  let v := (l >>> 1).toNat
  if v ≤ nPi then l
  else (laneToTgt.getD (v - nPi - 1) 0) ^^^ (l &&& 1)

/-- Map a literal of `shell` into its witness target literal in `tgt`, substituting cut-point PIs
`nPi + 1 .. nPi + nCut` via `mapLaneLit` on `laneOuts`. -/
def mapShellLit (nPi nCut : Nat) (laneToTgt laneOuts shellToTgt : Array UInt32)
    (l : UInt32) : UInt32 :=
  let v := (l >>> 1).toNat
  if v ≤ nPi then l
  else if v ≤ nPi + nCut then
    (mapLaneLit nPi laneToTgt (laneOuts.getD (v - nPi - 1) 0)) ^^^ (l &&& 1)
  else
    (shellToTgt.getD (v - nPi - nCut - 1) 0) ^^^ (l &&& 1)

/-- Check that target literal `tl` semantically equals `AND(ma, mb)` in `tgt` (covering constant
folding, idempotence, and exact structural AND gate lookup with optional operand swap). -/
def gateMatch (tgt : Aig) (nPi : Nat) (ma mb tl : UInt32) : Bool :=
  if ma == 0 || mb == 0 then tl == 0
  else if ma == 1 then tl == mb
  else if mb == 1 then tl == ma
  else if ma == mb then tl == ma
  else if (tl &&& 1) == 0 then
    let tv := (tl >>> 1).toNat
    if nPi < tv && tv - nPi - 1 < tgt.nodes.size then
      let (ta, tb) := tgt.nodes.getD (tv - nPi - 1) (0, 0)
      (ma == ta && mb == tb) || (ma == tb && mb == ta)
    else false
  else false

/-- Check `0 ≤ i < g.nodes.size` acyclicity (`g.Wf`). -/
def checkAigWf (g : Aig) : Bool :=
  (List.range g.nodes.size).all fun i =>
    let (a, b) := g.nodes.getD i (0, 0)
    decide ((a >>> 1).toNat < g.A + 1 + i) && decide ((b >>> 1).toNat < g.A + 1 + i)

/-- Complete one-pass linear structural cut/substitution verifier (`O(|tgt| + |lanes| + |shell|)`).
Matches the exact checks performed by the verified QBE-IR procedure `mul_cut_check`. -/
def checkAigCutSubst (p : MulCutProblem) : Bool :=
  let nLane  := p.lanes.nodes.size
  let nShell := p.shell.nodes.size
  decide (p.tgt.A = p.nPi) &&
  decide (p.lanes.A = p.nPi) &&
  decide (p.shell.A = p.nPi + p.nCut) &&
  decide (p.tgtOuts.size = p.nOut) &&
  decide (p.laneOuts.size = p.nCut) &&
  decide (p.laneToTgt.size = nLane) &&
  decide (p.shellOuts.size = p.nOut) &&
  decide (p.shellToTgt.size = nShell) &&
  checkAigWf p.tgt &&
  ((List.range p.nCut).all fun c =>
    decide (((p.laneOuts.getD c 0) >>> 1).toNat < p.nPi + 1 + nLane)) &&
  ((List.range nLane).all fun i =>
    let (la, lb) := p.lanes.nodes.getD i (0, 0)
    decide ((la >>> 1).toNat < p.nPi + 1 + i) &&
    decide ((lb >>> 1).toNat < p.nPi + 1 + i) &&
    gateMatch p.tgt p.nPi
      (mapLaneLit p.nPi p.laneToTgt la)
      (mapLaneLit p.nPi p.laneToTgt lb)
      (p.laneToTgt.getD i 0)) &&
  ((List.range nShell).all fun j =>
    let (la, lb) := p.shell.nodes.getD j (0, 0)
    decide ((la >>> 1).toNat < p.nPi + p.nCut + 1 + j) &&
    decide ((lb >>> 1).toNat < p.nPi + p.nCut + 1 + j) &&
    gateMatch p.tgt p.nPi
      (mapShellLit p.nPi p.nCut p.laneToTgt p.laneOuts p.shellToTgt la)
      (mapShellLit p.nPi p.nCut p.laneToTgt p.laneOuts p.shellToTgt lb)
      (p.shellToTgt.getD j 0)) &&
  ((List.range p.nOut).all fun o =>
    let sl := p.shellOuts.getD o 0
    decide ((sl >>> 1).toNat < p.nPi + p.nCut + 1 + nShell) &&
    (mapShellLit p.nPi p.nCut p.laneToTgt p.laneOuts p.shellToTgt sl == p.tgtOuts.getD o 0))

/-! ## 3. Soundness & Compositional Equivalence Proofs (`<= std3`) -/

private theorem u32_and_one_cases (l : UInt32) : (l &&& 1) = 0 ∨ (l &&& 1) = 1 := by
  have hlt : (l &&& 1).toNat < 2 := by
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
    exact Nat.mod_lt _ (by decide)
  match h : (l &&& 1).toNat, hlt with
  | 0, _ => exact Or.inl (congrArg UInt32.ofBitVec (BitVec.eq_of_toNat_eq h))
  | 1, _ => exact Or.inr (congrArg UInt32.ofBitVec (BitVec.eq_of_toNat_eq h))

private theorem evalLit_xor_and1 (g : Aig) (ρ : Nat → Bool) (t l : UInt32) :
    g.evalLit ρ (t ^^^ (l &&& 1)) = (g.evalLit ρ t ^^ ((l &&& 1) != 0)) := by
  rcases u32_and_one_cases l with h0 | h1
  · rw [h0]
    have hx : t ^^^ (0 : UInt32) = t := by
      apply congrArg UInt32.ofBitVec; exact BitVec.xor_zero
    rw [hx]; simp
  · rw [h1, Aig.evalLit_xor_one]; simp

private theorem checkAigWf_sound {g : Aig} (h : checkAigWf g = true) : g.Wf := by
  intro i hi
  unfold checkAigWf at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  have hi' := h i hi
  simp only [hi, ↓reduceDIte] at hi'
  exact hi'

private theorem gateMatch_sound {tgt : Aig} {nPi : Nat} (hA : tgt.A = nPi) (hWf : tgt.Wf)
    (ρ : Nat → Bool) {ma mb tl : UInt32} (h : gateMatch tgt nPi ma mb tl = true) :
    tgt.evalLit ρ tl = (tgt.evalLit ρ ma && tgt.evalLit ρ mb) := by
  unfold gateMatch at h
  split at h
  · rename_i hZ
    have htl : tl = 0 := beq_iff_eq.mp h
    rw [htl, Aig.evalLit_zero]
    simp only [Bool.or_eq_true, beq_iff_eq] at hZ
    rcases hZ with rfl | rfl <;> simp [Aig.evalLit_zero]
  · split at h
    · rename_i hma1
      have hma : ma = 1 := beq_iff_eq.mp hma1
      have htl : tl = mb := beq_iff_eq.mp h
      rw [hma, htl, Aig.evalLit_one, Bool.true_and]
    · split at h
      · rename_i hmb1
        have hmb : mb = 1 := beq_iff_eq.mp hmb1
        have htl : tl = ma := beq_iff_eq.mp h
        rw [hmb, htl, Aig.evalLit_one, Bool.and_true]
      · split at h
        · rename_i hEq
          have hab : ma = mb := beq_iff_eq.mp hEq
          have htl : tl = ma := beq_iff_eq.mp h
          rw [htl, hab]; cases tgt.evalLit ρ mb <;> rfl
        · split at h
          · rename_i hEven
            have hEven' : (tl &&& 1) = 0 := beq_iff_eq.mp hEven
            dsimp only at h
            split at h
            · rename_i hBnd
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
              obtain ⟨hGt, hLt⟩ := hBnd
              have hIdx : (tl >>> 1).toNat = tgt.A + 1 + ((tl >>> 1).toNat - nPi - 1) := by omega
              have hEv : tgt.evalLit ρ tl = tgt.evalNode ρ (tl >>> 1).toNat := by
                unfold Aig.evalLit; rw [hEven']; simp
              rw [hEv, hIdx, Aig.evalNode_gate hWf ρ hLt]
              simp only [hLt, ↓reduceDIte] at h
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]; rfl
              · rw [h1, h2, Bool.and_comm]; rfl
            · cases h
          · cases h

private theorem evalLit_eq_of_node_eq {g : Aig} {ρ : Nat → Bool} {l : UInt32} {b : Bool}
    (h : g.evalNode ρ (l >>> 1).toNat = b) :
    g.evalLit ρ l = (b ^^ ((l &&& 1) != 0)) := by
  unfold Aig.evalLit; rw [h]

private theorem mapLaneLit_sound {p : MulCutProblem}
    (hTgtA : p.tgt.A = p.nPi) (hLaneA : p.lanes.A = p.nPi)
    (ρ : Nat → Bool) (k : Nat)
    (hPrev : ∀ i, i < k →
      p.lanes.evalNode ρ (p.nPi + 1 + i) = p.tgt.evalLit ρ (p.laneToTgt.getD i 0))
    (l : UInt32) (hl : (l >>> 1).toNat < p.nPi + 1 + k) :
    p.lanes.evalLit ρ l = p.tgt.evalLit ρ (mapLaneLit p.nPi p.laneToTgt l) := by
  unfold mapLaneLit
  by_cases hPi : (l >>> 1).toNat ≤ p.nPi
  · simp only [hPi, ↓reduceIte]
    unfold Aig.evalLit
    by_cases hZ : (l >>> 1).toNat = 0
    · rw [hZ, Aig.evalNode_zero, Aig.evalNode_zero]
    · have h1 : 1 ≤ (l >>> 1).toNat := by omega
      rw [Aig.evalNode_atom p.lanes ρ h1 (by omega), Aig.evalNode_atom p.tgt ρ h1 (by omega)]
  · simp only [hPi, ↓reduceIte]
    have hi : (l >>> 1).toNat - p.nPi - 1 < k := by omega
    have hEqIdx : p.nPi + 1 + ((l >>> 1).toNat - p.nPi - 1) = (l >>> 1).toNat := by omega
    have hNode := hPrev ((l >>> 1).toNat - p.nPi - 1) hi
    rw [hEqIdx] at hNode
    rw [evalLit_eq_of_node_eq hNode, evalLit_xor_and1]

private theorem mapShellLit_sound {p : MulCutProblem}
    (hTgtA : p.tgt.A = p.nPi) (hShellA : p.shell.A = p.nPi + p.nCut)
    (ρ : Nat → Bool) (k : Nat)
    (hLaneOuts : ∀ c, c < p.nCut →
      p.lanes.evalLit ρ (p.laneOuts.getD c 0) =
        p.tgt.evalLit ρ (mapLaneLit p.nPi p.laneToTgt (p.laneOuts.getD c 0)))
    (hPrev : ∀ j, j < k →
      p.shell.evalNode (substEnv p.nPi p.lanes p.laneOuts ρ) (p.nPi + p.nCut + 1 + j) =
        p.tgt.evalLit ρ (p.shellToTgt.getD j 0))
    (l : UInt32) (hl : (l >>> 1).toNat < p.nPi + p.nCut + 1 + k) :
    p.shell.evalLit (substEnv p.nPi p.lanes p.laneOuts ρ) l =
      p.tgt.evalLit ρ (mapShellLit p.nPi p.nCut p.laneToTgt p.laneOuts p.shellToTgt l) := by
  unfold mapShellLit
  by_cases hPi : (l >>> 1).toNat ≤ p.nPi
  · simp only [hPi, ↓reduceIte]
    unfold Aig.evalLit
    by_cases hZ : (l >>> 1).toNat = 0
    · rw [hZ, Aig.evalNode_zero, Aig.evalNode_zero]
    · have h1 : 1 ≤ (l >>> 1).toNat := by omega
      rw [Aig.evalNode_atom p.shell _ h1 (by omega), Aig.evalNode_atom p.tgt ρ h1 (by omega)]
      simp only [substEnv, hPi, ↓reduceIte]
  · simp only [hPi, ↓reduceIte]
    by_cases hCut : (l >>> 1).toNat ≤ p.nPi + p.nCut
    · simp only [hCut, ↓reduceIte]
      have h1 : 1 ≤ (l >>> 1).toNat := by omega
      have hc : (l >>> 1).toNat - p.nPi - 1 < p.nCut := by omega
      have hAtom : p.shell.evalNode (substEnv p.nPi p.lanes p.laneOuts ρ) (l >>> 1).toNat =
          p.lanes.evalLit ρ (p.laneOuts.getD ((l >>> 1).toNat - p.nPi - 1) 0) := by
        rw [Aig.evalNode_atom p.shell _ h1 (by omega)]
        simp only [substEnv, hPi, ↓reduceIte]
      rw [evalLit_eq_of_node_eq hAtom, hLaneOuts _ hc, evalLit_xor_and1]
    · simp only [hCut, ↓reduceIte]
      have hj : (l >>> 1).toNat - p.nPi - p.nCut - 1 < k := by omega
      have hEqIdx : p.nPi + p.nCut + 1 + ((l >>> 1).toNat - p.nPi - p.nCut - 1) =
          (l >>> 1).toNat := by omega
      have hNode := hPrev ((l >>> 1).toNat - p.nPi - p.nCut - 1) hj
      rw [hEqIdx] at hNode
      rw [evalLit_eq_of_node_eq hNode, evalLit_xor_and1]

/-- **Main Soundness Theorem (`checkAigCutSubst_sound`, `<= std3`):**
If `checkAigCutSubst p = true`, then `tgt`, `lanes`, and `shell` are all well-formed AND for
every input valuation `ρ : Nat → Bool` and every output `o < p.nOut`, evaluating `shell` with its
cut-point inputs bound to `lanes.evalLit ρ` equals `tgt.evalLit ρ` on output `o`! -/
theorem checkAigCutSubst_sound (p : MulCutProblem) (h : checkAigCutSubst p = true) :
    p.tgt.Wf ∧ p.lanes.Wf ∧ p.shell.Wf ∧
    ∀ (ρ : Nat → Bool) (o : Nat), o < p.nOut →
      p.shell.evalLit (substEnv p.nPi p.lanes p.laneOuts ρ) (p.shellOuts.getD o 0) =
        p.tgt.evalLit ρ (p.tgtOuts.getD o 0) := by
  unfold checkAigCutSubst at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTgtA, hLaneA⟩, hShellA⟩, hTgtOutSz⟩, hLaneOutSz⟩, hLaneMapSz⟩,
    hShellOutSz⟩, hShellMapSz⟩, hTgtWfB⟩, hLaneOutBnd⟩, hLaneLoop⟩, hShellLoop⟩, hOutLoop⟩ := h
  have hTgtWf : p.tgt.Wf := checkAigWf_sound hTgtWfB
  have hLaneWf : p.lanes.Wf := by
    intro i hi
    have hL := hLaneLoop i hi
    simp only [hi, ↓reduceDIte] at hL
    rw [hLaneA]; exact ⟨hL.1.1, hL.1.2⟩
  have hShellWf : p.shell.Wf := by
    intro j hj
    have hS := hShellLoop j hj
    simp only [hj, ↓reduceDIte] at hS
    rw [hShellA]; exact ⟨hS.1.1, hS.1.2⟩
  refine ⟨hTgtWf, hLaneWf, hShellWf, fun ρ o ho => ?_⟩
  have hLaneNodes : ∀ i, i < p.lanes.nodes.size →
      p.lanes.evalNode ρ (p.nPi + 1 + i) = p.tgt.evalLit ρ (p.laneToTgt.getD i 0) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      have hL := hLaneLoop i hi
      simp only [hi, ↓reduceDIte] at hL
      have hGate := Aig.evalNode_gate hLaneWf ρ hi
      rw [hLaneA] at hGate
      rw [hGate]
      let ih' := fun m hm => ih m hm (Nat.lt_trans hm hi)
      have hA := mapLaneLit_sound hTgtA hLaneA ρ i ih' p.lanes.nodes[i].1 (by exact hL.1.1)
      have hB := mapLaneLit_sound hTgtA hLaneA ρ i ih' p.lanes.nodes[i].2 (by exact hL.1.2)
      rw [hA, hB]
      exact (gateMatch_sound hTgtA hTgtWf ρ hL.2).symm
  have hLaneOutsEq : ∀ c, c < p.nCut →
      p.lanes.evalLit ρ (p.laneOuts.getD c 0) =
        p.tgt.evalLit ρ (mapLaneLit p.nPi p.laneToTgt (p.laneOuts.getD c 0)) :=
    fun c hc => mapLaneLit_sound hTgtA hLaneA ρ p.lanes.nodes.size hLaneNodes
      (p.laneOuts.getD c 0) (hLaneOutBnd c hc)
  have hShellNodes : ∀ j, j < p.shell.nodes.size →
      p.shell.evalNode (substEnv p.nPi p.lanes p.laneOuts ρ) (p.nPi + p.nCut + 1 + j) =
        p.tgt.evalLit ρ (p.shellToTgt.getD j 0) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      have hS := hShellLoop j hj
      simp only [hj, ↓reduceDIte] at hS
      have hGate := Aig.evalNode_gate hShellWf (substEnv p.nPi p.lanes p.laneOuts ρ) hj
      rw [hShellA] at hGate
      rw [hGate]
      let ih' := fun m hm => ih m hm (Nat.lt_trans hm hj)
      have hA := mapShellLit_sound hTgtA hShellA ρ j hLaneOutsEq ih' p.shell.nodes[j].1
        (by exact hS.1.1)
      have hB := mapShellLit_sound hTgtA hShellA ρ j hLaneOutsEq ih' p.shell.nodes[j].2
        (by exact hS.1.2)
      rw [hA, hB]
      exact (gateMatch_sound hTgtA hTgtWf ρ hS.2).symm
  have hO := hOutLoop o ho
  have hEval := mapShellLit_sound hTgtA hShellA ρ p.shell.nodes.size hLaneOutsEq hShellNodes
    (p.shellOuts.getD o 0) hO.1
  rw [hEval, hO.2]

/-- **Compositional Cut-Equivalence Theorem (`miterEquiv_of_cutSubst_lanes_shell`, `<= std3`):**
Combines Gold cut/substitution (`hGold`) + Impl cut/substitution (`hImpl`) + cut-lane equivalence
(`hLanes`, e.g. from `shippedAriscaProc`) + shell equivalence (`hShell`, e.g. from `cecFdProc`)
directly into target AIG output equivalence across every input valuation `ρ`! -/
theorem miterEquiv_of_cutSubst_lanes_shell
    (pG pI : MulCutProblem)
    (hPi : pG.nPi = pI.nPi) (hCut : pG.nCut = pI.nCut) (hOut : pG.nOut = pI.nOut)
    (hGold : checkAigCutSubst pG = true)
    (hImpl : checkAigCutSubst pI = true)
    (hLanes : ∀ (ρ : Nat → Bool) (c : Nat), c < pG.nCut →
      pG.lanes.evalLit ρ (pG.laneOuts.getD c 0) = pI.lanes.evalLit ρ (pI.laneOuts.getD c 0))
    (hShell : ∀ (σ : Nat → Bool) (o : Nat), o < pG.nOut →
      pG.shell.evalLit σ (pG.shellOuts.getD o 0) = pI.shell.evalLit σ (pI.shellOuts.getD o 0)) :
    ∀ (ρ : Nat → Bool) (o : Nat), o < pG.nOut →
      pG.tgt.evalLit ρ (pG.tgtOuts.getD o 0) = pI.tgt.evalLit ρ (pI.tgtOuts.getD o 0) := by
  have hSG := (checkAigCutSubst_sound pG hGold).2.2.2
  have hSI := (checkAigCutSubst_sound pI hImpl).2.2.2
  intro ρ o ho
  rw [← hSG ρ o ho, ← hSI ρ o (hOut ▸ ho)]
  have hEnvEq : substEnv pG.nPi pG.lanes pG.laneOuts ρ =
      substEnv pI.nPi pI.lanes pI.laneOuts ρ := by
    funext x
    unfold substEnv
    rw [hPi]
    by_cases hx : x ≤ pI.nPi
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      by_cases hc : x - pI.nPi - 1 < pG.nCut
      · exact hLanes ρ (x - pI.nPi - 1) hc
      · have hLszG : pG.laneOuts.size = pG.nCut := by
          unfold checkAigCutSubst at hGold
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hGold
          exact hGold.1.1.1.1.1.1.1.1.2
        have hLszI : pI.laneOuts.size = pI.nCut := by
          unfold checkAigCutSubst at hImpl
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hImpl
          exact hImpl.1.1.1.1.1.1.1.1.2
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none,
            Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none,
            Aig.evalLit_zero, Aig.evalLit_zero]
  rw [hEnvEq]
  exact hShell _ o ho

/-! ## 4. `encodeMulCutProblem` / `parseMulCutProblem` Round-Trip Lemmas (`<= std3`) -/

private theorem u32ToBytesLE_length (w : UInt32) : (u32ToBytesLE w).length = 4 := rfl

theorem wordsToBytesLE_length (ws : List UInt32) : (wordsToBytesLE ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [wordsToBytesLE, List.flatMap_cons, List.length_append, List.length_cons,
      u32ToBytesLE_length]
    change 4 + (wordsToBytesLE rest).length = 4 * (rest.length + 1)
    rw [ih]; omega

theorem word32At_wordsToBytesLE (ws : List UInt32) (i : Nat) (hi : i < ws.length) :
    word32At (wordsToBytesLE ws) i = ws[i] := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w rest ih =>
    cases i with
    | zero =>
      simp only [wordsToBytesLE, List.flatMap_cons, List.getElem_cons_zero]
      unfold word32At word32AtBv u32ToBytesLE
      simp only [Nat.mul_zero, Nat.zero_add, List.cons_append, List.nil_append,
        List.getD_cons_zero, List.getD_cons_succ]
      apply congrArg UInt32.ofBitVec
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
        UInt8.toNat_ofNat', hk, decide_true, Bool.true_and,
        show (256 : Nat) = 2 ^ 8 from rfl, show (65536 : Nat) = 2 ^ 16 from rfl,
        show (16777216 : Nat) = 2 ^ 24 from rfl, Nat.testBit_mod_two_pow,
        Nat.testBit_div_two_pow]
      have hTb : ∀ j, w.toNat.testBit j = w.toBitVec.getLsbD j := fun _ => rfl
      by_cases h8 : k < 8
      · simp [h8, show k < 16 by omega, show k < 24 by omega, hTb]
      · by_cases h16 : k < 16
        · simp [h8, h16, show 8 ≤ k by omega, show k - 8 < 8 by omega,
            show k - 8 < 32 by omega, show k < 24 by omega, hTb]
        · by_cases h24 : k < 24
          · simp [h8, h16, h24, show 8 ≤ k by omega, show 16 ≤ k by omega,
              show ¬ (k - 8 < 8) by omega, show k - 16 < 8 by omega,
              show k - 16 < 32 by omega, hTb]
          · simp [h8, h16, h24, show 8 ≤ k by omega, show 16 ≤ k by omega, show 24 ≤ k by omega,
              show ¬ (k - 8 < 8) by omega, show ¬ (k - 16 < 8) by omega,
              show k - 24 < 8 by omega, show k - 24 < 32 by omega, hTb]
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      have hStep : word32At (wordsToBytesLE (w :: rest)) (j + 1) =
          word32At (wordsToBytesLE rest) j := by
        unfold word32At word32AtBv
        simp only [wordsToBytesLE, List.flatMap_cons, u32ToBytesLE, List.cons_append,
          List.nil_append, show 4 * (j + 1) = 4 * j + 4 by omega, List.getD_cons_succ]
      rw [hStep, ih j hj]
      rfl

end LeanQbe.T.Examples.Cec.MulCutNative

end
