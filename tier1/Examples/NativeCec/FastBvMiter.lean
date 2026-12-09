/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Native.CecCircuit
meta import Lean
meta import LeanQbe.T.Examples.Native.CecCircuit

/-!
# Kernel-Fast Verified `BvExpr` → `CEC2` Wire Reflection (`FastBvMiter`)

Computes `CecCircuit.bvMiterBytes c0 c1` inside the Lean 4 kernel in ~`1s` (vs >`45s` naive
`Array`/`UInt8` list reduction) using a 4-way persistent trie (`Trie4`, depth 6, capacity `4096`)
and Horner 32-bit word packing (`packWordsRev`), proved exact against `bvMiterBytes`:
- `fastBvMiterSized_spec` (`0` axioms beyond `std3`, `0` `sorry`, `0` `unsafe`)
- `cecProveBvEquivOfFast` / `cecProveBvNonEquivOfFast` bridging `fastBvMiterSized` to `CecCircuit`
-/

set_option autoImplicit false

namespace FastBvMiter

open LeanQbe.T.Native LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Spec LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Native.CecProc LeanQbe.T.Examples.Native.CecCircuit

public section

/-- Depth-bounded 4-way persistent trie mapping `CombNode` indices to AIG literals. -/
inductive Trie4 where
  | empty | leaf (v : Nat) | node (c0 c1 c2 c3 : Trie4)

end

/-- Look up index `idx` in `Trie4` (returns `0` on unpopulated branches). -/
@[expose] public def Trie4.get : Trie4 → Nat → Nat
  | .empty, _ => 0
  | .leaf v, _ => v
  | .node c0 c1 c2 c3, idx =>
    let q := idx / 4
    match idx % 4 with
    | 0 => c0.get q | 1 => c1.get q | 2 => c2.get q | _ => c3.get q

/-- Update index `idx < 4 ^ d` to `v` in `Trie4` at depth `d`. -/
@[expose] public def Trie4.setAux : Nat → Trie4 → Nat → Nat → Trie4
  | 0, _, _, v => .leaf v
  | d + 1, .empty, idx, v =>
    let q := idx / 4
    match idx % 4 with
    | 0 => .node (Trie4.setAux d .empty q v) .empty .empty .empty
    | 1 => .node .empty (Trie4.setAux d .empty q v) .empty .empty
    | 2 => .node .empty .empty (Trie4.setAux d .empty q v) .empty
    | _ => .node .empty .empty .empty (Trie4.setAux d .empty q v)
  | d + 1, .node c0 c1 c2 c3, idx, v =>
    let q := idx / 4
    match idx % 4 with
    | 0 => .node (c0.setAux d q v) c1 c2 c3
    | 1 => .node c0 (c1.setAux d q v) c2 c3
    | 2 => .node c0 c1 (c2.setAux d q v) c3
    | _ => .node c0 c1 c2 (c3.setAux d q v)
  | _, .leaf x, _, _ => .leaf x

/-- Constant-folding AIG AND step mirroring `Cec.Netlist.emitAnd` on raw `Nat` words. -/
@[expose] public def fastAnd (nPi nGates : Nat) (gatesRev : List Nat) (la lb : Nat) :
    Nat × Nat × List Nat :=
  if la == 0 || lb == 0 then (0, nGates, gatesRev)
  else if la == 1 then (lb, nGates, gatesRev)
  else if lb == 1 then (la, nGates, gatesRev)
  else if la == lb then (la, nGates, gatesRev)
  else if la == (lb ^^^ 1) then (0, nGates, gatesRev)
  else (2 * (nPi + 1 + nGates), nGates + 1, lb :: la :: gatesRev)

/-- Lower `CombNode`s to reversed 32-bit AIG gate words and a `Trie4` literal table. -/
@[expose] public def fastLowerNodes (d nPi idx nGates : Nat) (t : Trie4)
    (gatesRev : List Nat) : List CombNode → Nat × Trie4 × List Nat
  | [] => (nGates, t, gatesRev)
  | nd :: rest => match nd with
    | .const false => fastLowerNodes d nPi (idx + 1) nGates (t.setAux d idx 0) gatesRev rest
    | .const true => fastLowerNodes d nPi (idx + 1) nGates (t.setAux d idx 1) gatesRev rest
    | .input x => fastLowerNodes d nPi (idx + 1) nGates
        (t.setAux d idx (2 * (x + 1))) gatesRev rest
    | .not a => fastLowerNodes d nPi (idx + 1) nGates
        (t.setAux d idx ((t.get a) ^^^ 1)) gatesRev rest
    | .and a b =>
      let (l, ng', gr') := fastAnd nPi nGates gatesRev (t.get a) (t.get b)
      fastLowerNodes d nPi (idx + 1) ng' (t.setAux d idx l) gr' rest

/-- Shift gate-index literal `l` past `nPi` primary inputs by `2 * shift`. -/
@[expose] public def shiftLitNat (nPi shift l : Nat) : Nat :=
  if l / 2 ≤ nPi then l else l + 2 * shift

/-- Prepend shifted words from a forward word list onto `acc` in reverse order. -/
@[expose] public def pushShiftedRev (nPi shift : Nat) (acc : List Nat) :
    List Nat → List Nat
  | [] => acc
  | w :: rest => pushShiftedRev nPi shift (shiftLitNat nPi shift w :: acc) rest

/-- Prepend paired miter output words `(l0, shift l1)` onto `acc` in reverse order. -/
@[expose] public def pushZipOutsRev (nPi shift : Nat) (t0 t1 : Trie4) (acc : List Nat) :
    List Nat → List Nat → List Nat
  | o0 :: r0, o1 :: r1 => pushZipOutsRev nPi shift t0 t1
      (shiftLitNat nPi shift (t1.get o1) :: t0.get o0 :: acc) r0 r1
  | _, _ => acc

/-- Pack reversed 32-bit little-endian words in Horner order into one `Nat`. -/
@[expose] public def packWordsRev (acc : Nat) : List Nat → Nat
  | [] => acc
  | w :: rest => packWordsRev ((acc <<< 32) + w) rest

/-- Fast compiled + kernel encoder from `(c0, c1 : CombCircuit)` directly to `SizedBytes`. -/
@[expose] public def fastCombMiterSized (c0 c1 : CombCircuit) : SizedBytes :=
  let nPi := max c0.numInputs c1.numInputs
  let (ng0, t0, gr0) := fastLowerNodes 6 nPi 0 0 .empty [] c0.nodes
  let (ng1, t1, gr1) := fastLowerNodes 6 nPi 0 0 .empty [] c1.nodes
  let gr01 := pushShiftedRev nPi ng0 gr0 gr1.reverse
  let grAll := pushZipOutsRev nPi ng0 t0 t1 gr01 c0.outs c1.outs
  let totG := ng0 + ng1
  let nOut := min c0.outs.length c1.outs.length
  ⟨4 * (5 + 2 * totG + 2 * nOut),
    packWordsRev (packWordsRev 1 grAll) [nOut, totG, nPi, 2, 0x32434543]⟩

/-- Fast compiled + kernel encoder from `(c0, c1 : BvExpr w)` directly to `SizedBytes`. -/
@[expose] public def fastBvMiterSized {w : Nat} (c0 c1 : BvExpr w) : SizedBytes :=
  fastCombMiterSized c0.circuit c1.circuit

private def Trie4.Wf : Nat → Trie4 → Prop
  | _, .empty => True | 0, .leaf _ => True | _ + 1, .leaf _ => False
  | 0, .node _ _ _ _ => False
  | d + 1, .node c0 c1 c2 c3 => Wf d c0 ∧ Wf d c1 ∧ Wf d c2 ∧ Wf d c3

private theorem trie4_wf_empty (d : Nat) : Trie4.Wf d .empty := by cases d <;> trivial
private theorem trie4_div4_lt {k d : Nat} (hk : k < 4 ^ (d + 1)) : k / 4 < 4 ^ d := by
  rw [Nat.pow_succ'] at hk; exact Nat.div_lt_of_lt_mul hk

private theorem trie4_branch_eq {d idx v : Nat} {c c' : Trie4}
    (ih : ∀ q, q < 4 ^ d → c'.get q = if q == idx / 4 then v else c.get q)
    {k : Nat} (hkq : k / 4 < 4 ^ d) (hm : k % 4 = idx % 4) :
    c'.get (k / 4) = if k == idx then v else c.get (k / 4) := by
  rw [ih _ hkq]; split <;> rename_i hq
  · have hqi := beq_iff_eq.mp hq
    have : k = idx := by have := Nat.div_add_mod k 4; have := Nat.div_add_mod idx 4; omega
    simp [this]
  · have hne : k ≠ idx := fun hki => hq (beq_iff_eq.mpr (by rw [hki]))
    simp [beq_false_of_ne hne]

private theorem trie4_branch_ne {idx k : Nat} {v : Nat} (x : Nat) (hm : k % 4 ≠ idx % 4) :
    x = if k == idx then v else x := by
  have hne : k ≠ idx := fun hki => hm (by rw [hki]); simp [beq_false_of_ne hne]

private theorem trie4_setAux_spec : ∀ (d : Nat) (t : Trie4) (idx v : Nat),
    Trie4.Wf d t → idx < 4 ^ d →
    Trie4.Wf d (t.setAux d idx v) ∧
      ∀ k, k < 4 ^ d → (t.setAux d idx v).get k = if k == idx then v else t.get k
  | 0, _, idx, v, _, hidx => by
    have hi : idx = 0 := by simpa using hidx
    subst hi; refine ⟨trivial, fun k hk => ?_⟩
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp [Trie4.setAux, Trie4.get]
  | d + 1, t, idx, v, ht, hidx => by
    have hq := trie4_div4_lt hidx
    have hmod := Nat.mod_lt idx (by decide : 0 < 4)
    cases t with
    | leaf _ => exact False.elim ht
    | empty =>
      have ih := trie4_setAux_spec d .empty (idx / 4) v (trie4_wf_empty d) hq
      rcases (by omega : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3) with
          h | h | h | h
      all_goals
        simp only [Trie4.setAux, h]
        refine ⟨⟨by first | exact ih.1 | exact trie4_wf_empty d,
                 by first | exact ih.1 | exact trie4_wf_empty d,
                 by first | exact ih.1 | exact trie4_wf_empty d,
                 by first | exact ih.1 | exact trie4_wf_empty d⟩, fun k hk => ?_⟩
        have hkq := trie4_div4_lt hk; have hkmod := Nat.mod_lt k (by decide : 0 < 4)
        rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with
            hk0 | hk0 | hk0 | hk0 <;>
          simp only [Trie4.get, hk0] <;>
          first | exact trie4_branch_eq ih.2 hkq (by omega) | exact trie4_branch_ne 0 (by omega)
    | node c0 c1 c2 c3 =>
      rcases ht with ⟨w0, w1, w2, w3⟩
      have ih0 := trie4_setAux_spec d c0 (idx / 4) v w0 hq
      have ih1 := trie4_setAux_spec d c1 (idx / 4) v w1 hq
      have ih2 := trie4_setAux_spec d c2 (idx / 4) v w2 hq
      have ih3 := trie4_setAux_spec d c3 (idx / 4) v w3 hq
      rcases (by omega : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3) with
          h | h | h | h
      all_goals
        simp only [Trie4.setAux, h]
        first
        | refine ⟨⟨ih0.1, w1, w2, w3⟩, fun k hk => ?_⟩
        | refine ⟨⟨w0, ih1.1, w2, w3⟩, fun k hk => ?_⟩
        | refine ⟨⟨w0, w1, ih2.1, w3⟩, fun k hk => ?_⟩
        | refine ⟨⟨w0, w1, w2, ih3.1⟩, fun k hk => ?_⟩
        have hkq := trie4_div4_lt hk; have hkmod := Nat.mod_lt k (by decide : 0 < 4)
        rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with
            hk0 | hk0 | hk0 | hk0 <;>
          simp only [Trie4.get, hk0] <;>
          first
          | exact trie4_branch_eq ih0.2 hkq (by omega)
          | exact trie4_branch_eq ih1.2 hkq (by omega)
          | exact trie4_branch_eq ih2.2 hkq (by omega)
          | exact trie4_branch_eq ih3.2 hkq (by omega)
          | exact trie4_branch_ne _ (by omega)

private structure FastMatch (d nPi idx ng : Nat) (t : Trie4) (gr : List Nat)
    (g : Aig) (lits : Array UInt32) : Prop where
  wf : t.Wf d
  hA : g.A = nPi
  hsz : g.nodes.size = ng
  hlits : lits.size = idx
  hle : idx ≤ 4 ^ d
  hget : ∀ k < idx, t.get k = (lits.getD k 0).toNat
  hgr : gr = (g.nodes.toList.flatMap fun p => [p.1.toNat, p.2.toNat]).reverse

private theorem fastMatch_step {d nPi idx ng ng' : Nat} {t : Trie4} {gr gr' : List Nat}
    {g g' : Aig} {lits : Array UInt32} (hm : FastMatch d nPi idx ng t gr g lits)
    (hidx : idx < 4 ^ d) (hA' : g'.A = nPi) (hsz' : g'.nodes.size = ng')
    (hgr' : gr' = (g'.nodes.toList.flatMap fun p => [p.1.toNat, p.2.toNat]).reverse)
    (out : UInt32) (outN : Nat) (hout : outN = out.toNat) :
    FastMatch d nPi (idx + 1) ng' (t.setAux d idx outN) gr' g' (lits.push out) := by
  have hs := trie4_setAux_spec d t idx outN hm.wf hidx
  refine ⟨hs.1, hA', hsz', by simp [hm.hlits], by omega, fun k hk => ?_, hgr'⟩
  rw [hs.2 k (by omega)]
  by_cases hki : k = idx
  · subst hki; simp [hout, ← hm.hlits, Array.getD_eq_getD_getElem?]
  · simp only [beq_false_of_ne hki, Bool.false_eq_true, ↓reduceIte, hm.hget k (by omega)]
    have hlt : k < lits.size := by rw [hm.hlits]; omega
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hlt, hlt]

private theorem u32_xor1_toNat {l : UInt32} : l.toNat ^^^ 1 = (l ^^^ 1).toNat := by
  rw [UInt32.toNat_xor]; rfl

private theorem u32_ofNat_toNat_lt {x : Nat} (hx : x < 4294967296) :
    x = (UInt32.ofNat x).toNat := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hx]

private theorem u32_beq_toNat (x y : UInt32) : (x.toNat == y.toNat) = (x == y) :=
  Bool.eq_iff_iff.mpr ⟨fun h => beq_iff_eq.mpr
      (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (beq_iff_eq.mp h))),
    fun h => by rw [beq_iff_eq.mp h, beq_self_eq_true]⟩

private theorem checkCombNodesWf_mono {a b : Nat} (hab : a ≤ b) :
    ∀ (lim : Nat) (nds : List CombNode),
    checkCombNodesWf a lim nds = true → checkCombNodesWf b lim nds = true
  | _, [], h => h
  | lim, nd :: rest, h => by
    simp only [checkCombNodesWf, Bool.and_eq_true] at h ⊢
    refine ⟨?_, checkCombNodesWf_mono hab (lim + 1) rest h.2⟩
    cases nd <;> simp only [CombNode.checkWf, Bool.and_eq_true, decide_eq_true_eq] at * <;> omega

private theorem fastAnd_eq {nPi ng : Nat} {gr : List Nat} {g : Aig} (la lb : UInt32)
    (hA : g.A = nPi) (hsz : g.nodes.size = ng)
    (hgr : gr = (g.nodes.toList.flatMap fun p => [p.1.toNat, p.2.toNat]).reverse)
    (hbd : 2 * (nPi + 1 + ng) < 4294967296) :
    ∃ g' out, emitAnd g la lb = .ok (g', out) ∧
      (fastAnd nPi ng gr la.toNat lb.toNat).1 = out.toNat ∧
      g'.A = nPi ∧ g'.nodes.size = (fastAnd nPi ng gr la.toNat lb.toNat).2.1 ∧
      (fastAnd nPi ng gr la.toNat lb.toNat).2.1 ≤ ng + 1 ∧
      (fastAnd nPi ng gr la.toNat lb.toNat).2.2 =
        (g'.nodes.toList.flatMap fun p => [p.1.toNat, p.2.toNat]).reverse := by
  have z0 : (0 : UInt32).toNat = 0 := rfl; have o0 : (1 : UInt32).toNat = 1 := rfl
  have eq0 : (la.toNat == 0 || lb.toNat == 0) = (la == 0 || lb == 0) := by
    rw [← z0, u32_beq_toNat, u32_beq_toNat]
  have eq1 : (la.toNat == 1) = (la == 1) := by rw [← o0, u32_beq_toNat]
  have eq2 : (lb.toNat == 1) = (lb == 1) := by rw [← o0, u32_beq_toNat]
  have eq3 : (la.toNat == lb.toNat) = (la == lb) := u32_beq_toNat la lb
  have eq4 : (la.toNat == (lb.toNat ^^^ 1)) = (la == (lb ^^^ 1)) := by
    rw [u32_xor1_toNat, u32_beq_toNat]
  unfold emitAnd fastAnd
  by_cases c0 : (la.toNat == 0 || lb.toNat == 0) = true
  · refine ⟨g, 0, by simp [eq0 ▸ c0, c0, hA, hsz, hgr]⟩
  · have nc0 : (la == 0 || lb == 0) = false := by rw [← eq0]; exact Bool.eq_false_iff.mpr c0
    by_cases c1 : (la.toNat == 1) = true
    · refine ⟨g, lb, by simp [nc0, eq1 ▸ c1, c0, c1, hA, hsz, hgr]⟩
    · have nc1 : (la == 1) = false := by rw [← eq1]; exact Bool.eq_false_iff.mpr c1
      by_cases c2 : (lb.toNat == 1) = true
      · refine ⟨g, la, by simp [nc0, nc1, eq2 ▸ c2, c0, c1, c2, hA, hsz, hgr]⟩
      · have nc2 : (lb == 1) = false := by rw [← eq2]; exact Bool.eq_false_iff.mpr c2
        by_cases c3 : (la.toNat == lb.toNat) = true
        · refine ⟨g, la, by simp [nc0, nc1, nc2, eq3 ▸ c3, c0, c1, c2, c3, hA, hsz, hgr]⟩
        · have nc3 : (la == lb) = false := by rw [← eq3]; exact Bool.eq_false_iff.mpr c3
          by_cases c4 : (la.toNat == (lb.toNat ^^^ 1)) = true
          · refine ⟨g, 0, by simp [nc0, nc1, nc2, nc3, eq4 ▸ c4, c0, c1, c2, c3, c4, hA, hsz, hgr]⟩
          · have nc4 : (la == (lb ^^^ 1)) = false := by
              rw [← eq4]; exact Bool.eq_false_iff.mpr c4
            have hbdG : 2 * (g.A + 1 + g.nodes.size) < 4294967296 := by rw [hA, hsz]; exact hbd
            refine ⟨(g.pushNode la lb).1, (g.pushNode la lb).2,
              by simp [nc0, nc1, nc2, nc3, nc4, hbdG], ?_⟩
            simp only [c0, Bool.false_eq_true, ↓reduceIte, c1, c2, c3, c4]
            refine ⟨(u32_ofNat_toNat_lt hbd).trans (by simp [Aig.pushNode, hA, hsz]),
              by simp [Aig.pushNode, hA], by simp [Aig.pushNode, hsz], by omega, ?_⟩
            simp [Aig.pushNode, hgr, List.flatMap_append]

private theorem ex_bind_eq {α β : Type} {x y : α} {f : α → Except String β}
    (hx : x = y) : (do let p ← Except.ok x; f p) = f y := by subst hx; rfl

private theorem fastLowerNodes_eq : ∀ (nds : List CombNode) (d nPi idx ng : Nat)
    (t : Trie4) (gr : List Nat) (g : Aig) (lits : Array UInt32),
    FastMatch d nPi idx ng t gr g lits →
    checkCombNodesWf nPi idx nds = true →
    idx + nds.length ≤ 4 ^ d →
    2 * (nPi + 1 + ng + nds.length) < 4294967296 →
    ∃ g' lits', lowerNodesToAig g lits nds = .ok (g', lits') ∧
      g'.A = nPi ∧
      g'.nodes.size = (fastLowerNodes d nPi idx ng t gr nds).1 ∧
      g'.nodes.size ≤ ng + nds.length ∧
      (fastLowerNodes d nPi idx ng t gr nds).2.2 =
        (g'.nodes.toList.flatMap fun p => [p.1.toNat, p.2.toNat]).reverse ∧
      ((fastLowerNodes d nPi idx ng t gr nds).2.1.Wf d ∧
        ∀ k < idx + nds.length, (fastLowerNodes d nPi idx ng t gr nds).2.1.get k =
          (lits'.getD k 0).toNat)
  | [], _, _, _, _, _, _, g, lits, hm, _, _, _ =>
    ⟨g, lits, rfl, hm.hA, hm.hsz, by rw [hm.hsz]; omega, hm.hgr, hm.wf, hm.hget⟩
  | nd :: rest, d, nPi, idx, ng, t, gr, g, lits, hm, hwf, h2d, hcap => by
    simp only [checkCombNodesWf, Bool.and_eq_true] at hwf
    rcases hwf with ⟨hwfNd, hwfRest⟩
    have hidx_lt : idx < 4 ^ d := by simp at h2d; omega
    have hstepNd : ∃ g1 lits1 ng1 gr1 outN out,
        lowerNodeToAig g lits nd = .ok (g1, lits1) ∧
        g1.A = nPi ∧ g1.nodes.size = ng1 ∧ ng1 ≤ ng + 1 ∧ lits1 = lits.push out ∧
        outN = out.toNat ∧
        gr1 = (g1.nodes.toList.flatMap fun p => [p.1.toNat, p.2.toNat]).reverse ∧
        fastLowerNodes d nPi idx ng t gr (nd :: rest) =
          fastLowerNodes d nPi (idx + 1) ng1 (t.setAux d idx outN) gr1 rest := by
      cases nd with
      | const v => cases v with
        | false => exact ⟨g, lits.push 0, ng, gr, 0, 0, rfl, hm.hA, hm.hsz, by omega, rfl, rfl,
            hm.hgr, rfl⟩
        | true => exact ⟨g, lits.push 1, ng, gr, 1, 1, rfl, hm.hA, hm.hsz, by omega, rfl, rfl,
            hm.hgr, rfl⟩
      | input x =>
        simp only [CombNode.checkWf, decide_eq_true_eq] at hwfNd
        have hxbd : 2 * (x + 1) < 4294967296 := by simp at hcap; omega
        exact ⟨g, lits.push (UInt32.ofNat (2 * (x + 1))), ng, gr, 2 * (x + 1),
          UInt32.ofNat (2 * (x + 1)), by simp [lowerNodeToAig, hxbd], hm.hA, hm.hsz, by omega,
          rfl, u32_ofNat_toNat_lt hxbd, hm.hgr, rfl⟩
      | not a =>
        simp only [CombNode.checkWf, decide_eq_true_eq] at hwfNd
        have ha : t.get a = (lits.getD a 0).toNat := hm.hget a hwfNd
        exact ⟨g, lits.push (lits.getD a 0 ^^^ 1), ng, gr, t.get a ^^^ 1, lits.getD a 0 ^^^ 1,
          rfl, hm.hA, hm.hsz, by omega, rfl, by rw [ha, u32_xor1_toNat], hm.hgr, rfl⟩
      | and a b =>
        simp only [CombNode.checkWf, Bool.and_eq_true, decide_eq_true_eq] at hwfNd
        have ha := hm.hget a hwfNd.1; have hb := hm.hget b hwfNd.2
        have hbd : 2 * (nPi + 1 + ng) < 4294967296 := by simp at hcap; omega
        obtain ⟨g1, out, he, ho, hA1, hsz1, hle1, hgr1⟩ :=
          fastAnd_eq (lits.getD a 0) (lits.getD b 0) hm.hA hm.hsz hm.hgr hbd
        let r := fastAnd nPi ng gr (t.get a) (t.get b)
        rw [← ha, ← hb] at ho hsz1 hle1 hgr1
        exact ⟨g1, lits.push out, r.2.1, r.2.2, r.1, out,
          by rw [lowerNodeToAig, he], hA1, hsz1, hle1, rfl, ho, hgr1, rfl⟩
    obtain ⟨g1, lits1, ng1, gr1, outN, out, hnd, hA1, hsz1, hng1, hlits1, hout, hgr1, hfast⟩ :=
      hstepNd
    have hm1 := fastMatch_step hm hidx_lt hA1 hsz1 hgr1 out outN hout
    rw [← hlits1] at hm1
    obtain ⟨g', lits', hl, h1, h2, h3, h4, h5⟩ := fastLowerNodes_eq rest d nPi (idx + 1) ng1
      (t.setAux d idx outN) gr1 g1 lits1 hm1 hwfRest (by simp at h2d; omega)
      (by simp at hcap; omega)
    refine ⟨g', lits', ?_, h1, hfast ▸ h2, by simp only [List.length_cons]; omega,
      hfast ▸ h4, ⟨hfast ▸ h5.1, fun k hk => ?_⟩⟩
    · rw [lowerNodesToAig, hnd]; exact (ex_bind_eq rfl).trans hl
    · rw [hfast]; exact h5.2 k (by simp only [List.length_cons] at hk ⊢; omega)

private theorem shiftLitNat_eq {nPi shift : Nat} {l : UInt32}
    (hfit : 2 * ((l >>> 1).toNat + shift) + 1 < 4294967296) :
    shiftLitNat nPi shift l.toNat = (shiftAigLit nPi shift l).toNat := by
  have hdiv : (l >>> 1).toNat = l.toNat / 2 := by
    rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat % 32 = 1 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hmod : (l &&& 1).toNat = l.toNat % 2 := by
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
  unfold shiftLitNat shiftAigLit; rw [hdiv]; split
  · rfl
  · rw [hmod, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega

private theorem pushShiftedRev_eq (nPi shift : Nat) : ∀ (xs acc : List Nat),
    pushShiftedRev nPi shift acc xs = (xs.map (shiftLitNat nPi shift)).reverse ++ acc
  | [], _ => rfl
  | x :: xs, acc => by
    simp only [pushShiftedRev, List.map_cons, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append]
    exact pushShiftedRev_eq nPi shift xs (shiftLitNat nPi shift x :: acc)

private theorem flatMap_shift_gates (nPi shift : Nat) : ∀ (gs : List (UInt32 × UInt32)),
    (∀ p ∈ gs, 2 * ((p.1 >>> 1).toNat + shift) + 1 < 4294967296 ∧
      2 * ((p.2 >>> 1).toNat + shift) + 1 < 4294967296) →
    (gs.flatMap fun p => [p.1.toNat, p.2.toNat]).map (shiftLitNat nPi shift) =
      gs.flatMap fun p =>
        [(shiftAigLit nPi shift p.1).toNat, (shiftAigLit nPi shift p.2).toNat]
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p (by simp)
    have ih := flatMap_shift_gates nPi shift ps (fun q hq => h q (by simp [hq]))
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
    rw [shiftLitNat_eq hp.1, shiftLitNat_eq hp.2, ih]

private theorem pushZipOutsRev_eq (nPi shift : Nat) (t0 t1 : Trie4)
    (lits0 lits1 : Array UInt32) (lim0 lim1 : Nat)
    (ht0 : ∀ k < lim0, t0.get k = (lits0.getD k 0).toNat)
    (ht1 : ∀ k < lim1, t1.get k = (lits1.getD k 0).toNat) :
    ∀ (o0 o1 acc : List Nat), o0.length = o1.length →
      (∀ x ∈ o0, x < lim0) → (∀ x ∈ o1, x < lim1) →
      (∀ x ∈ o1, 2 * (((lits1.getD x 0) >>> 1).toNat + shift) + 1 < 4294967296) →
      pushZipOutsRev nPi shift t0 t1 acc o0 o1 =
        (((o0.map (lits0.getD · 0)).zip
          ((o1.map (lits1.getD · 0)).map (shiftAigLit nPi shift))).flatMap
          fun q => [q.1.toNat, q.2.toNat]).reverse ++ acc
  | [], [], _, _, _, _, _ => rfl
  | a :: as, b :: bs, acc, hlen, ha, hb, hfit => by
    have ha0 := ht0 a (ha a (by simp)); have hb0 := ht1 b (hb b (by simp))
    have hf := hfit b (by simp)
    have ih := pushZipOutsRev_eq nPi shift t0 t1 lits0 lits1 lim0 lim1 ht0 ht1 as bs
      (shiftLitNat nPi shift (t1.get b) :: t0.get a :: acc) (by simpa using hlen)
      (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx]))
      (fun x hx => hfit x (by simp [hx]))
    simp only [pushZipOutsRev, List.map_cons, List.zip_cons_cons, List.flatMap_cons,
      List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [ih, ha0, hb0, shiftLitNat_eq hf]

private theorem u8_and_ff (n : Nat) : (UInt8.ofNat (n &&& 0xFF)).toNat = n % 256 := by
  rw [show (0xFF : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    UInt8.toNat_ofNat', Nat.mod_mod]

private theorem littleEndian_u32LE {w : Nat} (hw : w < 4294967296) :
    littleEndian (u32LE w) = w := by
  simp only [u32LE, littleEndian, u8_and_ff, Nat.shiftRight_eq_div_pow]; omega

private theorem u32sLE_length (xs : List Nat) : (u32sLE xs).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold u32sLE at ih ⊢
    rw [List.flatMap_cons, List.length_append, show (u32LE x).length = 4 from rfl, ih]
    simp only [List.length_cons]; omega

private theorem packWordsRev_add (acc : Nat) : ∀ (ws : List Nat),
    packWordsRev acc ws = packWordsRev 0 ws + acc * 2 ^ (32 * ws.length)
  | [] => by simp [packWordsRev]
  | w :: ws => by
    have h1 := packWordsRev_add ((acc <<< 32) + w) ws
    have h2 := packWordsRev_add w ws
    simp only [packWordsRev, Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_add,
      List.length_cons, Nat.mul_add, Nat.pow_add] at h1 h2 ⊢
    rw [h1, h2]
    have hp : 2 ^ 32 * 2 ^ (32 * ws.length) = 2 ^ (32 * ws.length + 32) := by
      rw [Nat.add_comm, Nat.pow_add]
    have hp1 : 2 ^ (32 * ws.length) * 2 ^ (32 * 1) = 2 ^ (32 * ws.length + 32) := by
      rw [Nat.mul_one, Nat.pow_add]
    rw [Nat.add_mul, Nat.mul_assoc, hp, hp1]; omega

private theorem packWordsRev_append (acc : Nat) : ∀ (xs ys : List Nat),
    packWordsRev acc (xs ++ ys) = packWordsRev (packWordsRev acc xs) ys
  | [], _ => rfl
  | x :: xs, ys => packWordsRev_append ((acc <<< 32) + x) xs ys

private theorem packWordsRev_zero_eq_littleEndian : ∀ (rev : List Nat),
    (∀ w ∈ rev, w < 4294967296) → packWordsRev 0 rev = littleEndian (u32sLE rev.reverse)
  | [], _ => rfl
  | w :: rest, hbd => by
    have hw := hbd w (by simp)
    have ih := packWordsRev_zero_eq_littleEndian rest (fun x hx => hbd x (by simp [hx]))
    have hstep := packWordsRev_add w rest
    simp only [packWordsRev, Nat.zero_shiftLeft, Nat.zero_add] at hstep ⊢
    rw [hstep, ih]
    simp only [List.reverse_cons, u32sLE, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, littleEndian_append, littleEndian_u32LE hw]
    rw [← show u32sLE rest.reverse = rest.reverse.flatMap u32LE from rfl,
      u32sLE_length, List.length_reverse, show 8 * (4 * rest.length) = 32 * rest.length by omega,
      Nat.mul_comm _ w]

private theorem flatMap_pair_nat_len (ps : List (UInt32 × UInt32)) :
    (ps.flatMap fun p => [p.1.toNat, p.2.toNat]).length = 2 * ps.length := by
  induction ps with | nil => rfl | cons p ps ih => simp [List.flatMap_cons, ih]; omega

/-- Proof that `fastBvMiterSized c0 c1` denotes the exact `bvMiterBytes c0 c1` wire buffer. -/
public theorem fastBvMiterSized_spec {w : Nat} {c0 c1 : BvExpr w}
    (hcheck : checkBvPairWf c0 c1 = true)
    (h0len : c0.circuit.nodes.length < 4096) (h1len : c1.circuit.nodes.length < 4096) :
    (fastBvMiterSized c0 c1).toList = bvMiterBytes c0 c1 := by
  unfold checkBvPairWf checkCombCircuitPairWf at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨hwf0, hwf1⟩, _⟩, _⟩, houts⟩, hbd⟩
  have hmax : cecMaxNodes = 0x04000000 := rfl
  let nPi := max c0.circuit.numInputs c1.circuit.numInputs
  have hwf0' := hwf0; have hwf1' := hwf1
  simp only [CombCircuit.checkWf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    at hwf0 hwf1
  have hm0 : FastMatch 6 nPi 0 0 .empty [] { A := nPi, nodes := #[] } #[] :=
    ⟨trie4_wf_empty 6, rfl, rfl, rfl, by decide, fun _ hk => absurd hk (Nat.not_lt_zero _), rfl⟩
  have hpow : (4 ^ 6 : Nat) = 4096 := rfl
  have ⟨g0, lits0, hl0, hA0, hng0, hle0, hgr0, _, ht0⟩ := fastLowerNodes_eq c0.circuit.nodes 6
    nPi 0 0 .empty [] { A := nPi, nodes := #[] } #[] hm0
    (checkCombNodesWf_mono (Nat.le_max_left _ _) 0 _ hwf0.1) (by omega) (by omega)
  have ⟨g1, lits1, hl1, _, hng1, hle1, hgr1, _, ht1⟩ := fastLowerNodes_eq c1.circuit.nodes 6
    nPi 0 0 .empty [] { A := nPi, nodes := #[] } #[] hm0
    (checkCombNodesWf_mono (Nat.le_max_right _ _) 0 _ hwf1.1) (by omega) (by omega)
  have hc0 : c0.circuit.lowerToAig nPi = .ok (g0, c0.circuit.outs.map (lits0.getD · 0)) := by
    simp [CombCircuit.lowerToAig, show 2 * (nPi + 1) < 4294967296 by omega, hl0, bind,
      Except.bind]
  have hc1 : c1.circuit.lowerToAig nPi = .ok (g1, c1.circuit.outs.map (lits1.getD · 0)) := by
    simp [CombCircuit.lowerToAig, show 2 * (nPi + 1) < 4294967296 by omega, hl1, bind,
      Except.bind]
  have wf1 := lowerToAig_wf hwf1' (Nat.le_max_right _ _) hc1
  have hfitG : ∀ p ∈ g1.nodes.toList,
      2 * ((p.1 >>> 1).toNat + g0.nodes.size) + 1 < 4294967296 ∧
      2 * ((p.2 >>> 1).toNat + g0.nodes.size) + 1 < 4294967296 := by
    intro p hp; obtain ⟨i, hi, hpEq⟩ := List.mem_iff_getElem.mp hp
    have hi' : i < g1.nodes.size := by simpa using hi
    have hwfG := wf1.1 i hi'
    rw [Array.getElem_toList] at hpEq; subst hpEq; rw [wf1.2.1] at hwfG; omega
  have hfitO : ∀ x ∈ c1.circuit.outs,
      2 * (((lits1.getD x 0) >>> 1).toNat + g0.nodes.size) + 1 < 4294967296 := by
    intro x hx
    have hmem : lits1.getD x 0 ∈ c1.circuit.outs.map (lits1.getD · 0) :=
      List.mem_map.mpr ⟨x, hx, rfl⟩
    have := wf1.2.2.2 _ hmem; rw [wf1.2.1] at this; omega
  let res0 := fastLowerNodes 6 nPi 0 0 .empty [] c0.circuit.nodes
  let res1 := fastLowerNodes 6 nPi 0 0 .empty [] c1.circuit.nodes
  change g0.nodes.size = res0.1 at hng0; change g1.nodes.size = res1.1 at hng1
  change res0.2.2 = _ at hgr0; change res1.2.2 = _ at hgr1
  have hrev1 : res1.2.2.reverse = g1.nodes.toList.flatMap fun p => [p.1.toNat, p.2.toNat] := by
    rw [hgr1, List.reverse_reverse]
  have hsh := pushShiftedRev_eq nPi res0.1 res1.2.2.reverse res0.2.2
  rw [hrev1, flatMap_shift_gates nPi res0.1 g1.nodes.toList (by rw [← hng0]; exact hfitG),
    hgr0] at hsh
  have houtsEq := pushZipOutsRev_eq nPi res0.1 res0.2.1 res1.2.1 lits0 lits1
    c0.circuit.nodes.length c1.circuit.nodes.length
    (by simpa using ht0) (by simpa using ht1) c0.circuit.outs c1.circuit.outs
    (pushShiftedRev nPi res0.1 res0.2.2 res1.2.2.reverse) houts
    (fun x hx => hwf0.2 x hx) (fun x hx => hwf1.2 x hx) (by rw [← hng0]; exact hfitO)
  rw [hrev1, hgr0, hsh] at houtsEq
  let outs0 := c0.circuit.outs.map (lits0.getD · 0)
  let outs1 := c1.circuit.outs.map (lits1.getD · 0)
  let mOrigNodes := (g0.nodes ++ g1.nodes.map fun g =>
    (shiftAigLit g0.A g0.nodes.size g.1, shiftAigLit g0.A g0.nodes.size g.2)).toList
  let mOuts := outs0.zip (outs1.map (shiftAigLit g0.A g0.nodes.size))
  let grAll := pushZipOutsRev nPi res0.1 res0.2.1 res1.2.1
    (pushShiftedRev nPi res0.1 res0.2.2 res1.2.2.reverse) c0.circuit.outs c1.circuit.outs
  have hgrAll : grAll =
      (mOrigNodes.flatMap (fun p => [p.1.toNat, p.2.toNat]) ++
       mOuts.flatMap (fun q => [q.1.toNat, q.2.toNat])).reverse := by
    dsimp only [grAll]; rw [hrev1, hgr0, hsh, houtsEq]
    simp only [mOrigNodes, mOuts, outs0, outs1, hA0, hng0, Array.toList_append, Array.toList_map,
      List.flatMap_append, List.flatMap_map, List.reverse_append, List.append_assoc]
  let nOut := min c0.circuit.outs.length c1.circuit.outs.length
  let hdrRev := [nOut, res0.1 + res1.1, nPi, 2, 0x32434543]
  have hrevAll_bd : ∀ w ∈ grAll ++ hdrRev, w < 4294967296 := by
    intro w hw; simp only [List.mem_append] at hw; rcases hw with hw | hw
    · rw [hgrAll, List.mem_reverse, List.mem_append] at hw; rcases hw with hw | hw
      · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with ⟨p, _, rfl | rfl⟩ <;>
          first | exact UInt32.toNat_lt p.1 | exact UInt32.toNat_lt p.2
      · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with ⟨p, _, rfl | rfl⟩ <;>
          first | exact UInt32.toNat_lt p.1 | exact UInt32.toNat_lt p.2
    · simp only [hdrRev, nOut, List.mem_cons, List.not_mem_nil, or_false] at hw
      have hmo : cecMaxOut = 1048576 := rfl
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega
  have hgrLen : grAll.length = 2 * (res0.1 + res1.1) + 2 * nOut := by
    rw [hgrAll, List.length_reverse, List.length_append, flatMap_pair_nat_len, flatMap_pair_nat_len]
    simp only [mOrigNodes, mOuts, outs0, outs1, nOut, Array.length_toList, Array.size_append,
      Array.size_map, List.length_zip, List.length_map, hng0, hng1]
  have hpack := packWordsRev_add 1 (grAll ++ hdrRev)
  have hzero := packWordsRev_zero_eq_littleEndian (grAll ++ hdrRev) hrevAll_bd
  rw [packWordsRev_append] at hpack
  have hfb : fastBvMiterSized c0 c1 = SizedBytes.ofList (u32sLE (grAll ++ hdrRev).reverse) := by
    simp only [fastBvMiterSized, fastCombMiterSized, SizedBytes.ofList, encodeBytes,
      SizedBytes.mk.injEq]
    refine ⟨?_, ?_⟩
    · change 4 * (5 + 2 * (res0.1 + res1.1) + 2 * nOut) = _
      rw [u32sLE_length, List.length_reverse, List.length_append, hgrLen]
      simp only [hdrRev, nOut, List.length_cons, List.length_nil]; omega
    · change packWordsRev (packWordsRev 1 grAll) hdrRev =
        littleEndian (u32sLE (grAll ++ hdrRev).reverse) +
        2 ^ (8 * (u32sLE (grAll ++ hdrRev).reverse).length)
      rw [hpack, hzero, Nat.one_mul, ← List.length_reverse (as := grAll ++ hdrRev),
        show 32 * (grAll ++ hdrRev).reverse.length =
          8 * (4 * (grAll ++ hdrRev).reverse.length) by omega,
        ← u32sLE_length]
  rw [hfb, SizedBytes.toList_ofList]
  have hbv : bvMiterBytes c0 c1 = encodeCecProbOf (combMiterProb g0 outs0 g1 outs1) := by
    dsimp only [bvMiterBytes, combCircuitMiterBytes, combCircuitMiterProb]; rw [hc0, hc1]
  rw [hbv, encodeCecProbOf, encodeCecProb]
  have hszN : mOrigNodes.length = res0.1 + res1.1 := by
    simp only [mOrigNodes, Array.length_toList, Array.size_append, Array.size_map, hng0, hng1]
  have hszO : mOuts.length = nOut := by
    simp only [mOuts, outs0, outs1, nOut, List.length_zip, List.length_map, houts, Nat.min_self]
  have hmag : cec2Magic.toNat = 0x32434543 := rfl
  have hver : cec2Version.toNat = 2 := rfl
  simp only [combMiterProb, combMiterAig, hA0, hmag, hver, List.length_map, Array.length_toList]
  rw [show (g0.nodes ++ Array.map (fun gate =>
      (shiftAigLit nPi g0.nodes.size gate.1, shiftAigLit nPi g0.nodes.size gate.2)) g1.nodes).size =
      res0.1 + res1.1 from by rw [← hA0]; exact hszN,
    show (outs0.zip (List.map (shiftAigLit nPi g0.nodes.size) outs1)).length = nOut from by
      rw [← hA0]; exact hszO,
    List.reverse_append, hgrAll, List.reverse_reverse]
  simp only [hdrRev, mOrigNodes, mOuts, hA0, u32sLE, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.flatMap_map, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

/-- Fast well-formedness and node-capacity check for `fastBvMiterSized` reflection. -/
@[expose] public def checkBvPairFastWf {w : Nat} (c0 c1 : BvExpr w) : Bool :=
  checkBvPairWf c0 c1 &&
    decide (c0.circuit.nodes.length < 4096) &&
    decide (c1.circuit.nodes.length < 4096)

/-- One-shot `BvExpr` equivalence theorem bridged via `fastBvMiterSized`. -/
public theorem cecProveBvEquivOfFast {w : Nat} {c0 c1 : BvExpr w}
    (hcheck : checkBvPairFastWf c0 c1 = true)
    {sb0 sb1 : SizedBytes} {resOuts : NativeOutputs}
    (heq : sb0 = fastBvMiterSized c0 c1)
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecAccept64, resOuts⟩) :
    ∀ ρ : Nat → Bool, c0.evalBv ρ = c1.evalBv ρ := by
  simp only [checkBvPairFastWf, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  exact cecProveBvEquivOfSized hcheck.1.1
    ((congrArg SizedBytes.toList heq).trans
      (fastBvMiterSized_spec hcheck.1.1 hcheck.1.2 hcheck.2))
    hpost

/-- One-shot `BvExpr` counterexample theorem bridged via `fastBvMiterSized`. -/
public theorem cecProveBvNonEquivOfFast {w : Nat} {c0 c1 : BvExpr w}
    (hcheck : checkBvPairFastWf c0 c1 = true)
    {sb0 sb1 : SizedBytes} {resOuts : NativeOutputs}
    (heq : sb0 = fastBvMiterSized c0 c1)
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecSat64, resOuts⟩) :
    ∃ ρ : Nat → Bool, c0.evalBv ρ ≠ c1.evalBv ρ := by
  simp only [checkBvPairFastWf, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  exact cecProveBvNonEquivOfSized hcheck.1.1
    ((congrArg SizedBytes.toList heq).trans
      (fastBvMiterSized_spec hcheck.1.1 hcheck.1.2 hcheck.2))
    hpost

meta section

/-- Session log of `(mechanism, rc)` pairs observed by `NativeCecCircuitDemo` `runExec` calls. -/
public initialize recordedExecs : IO.Ref (Array (ExecMechanism × UInt64)) ← IO.mkRef #[]

private partial def decodeNatM (e : Lean.Expr) : Lean.MetaM Nat := do
  let e ← Lean.Meta.whnf e
  if let some n := e.rawNatLit? then return n
  throwError "native_bv: expected Nat literal, got{Lean.indentExpr e}"

private def decodeBoolM (e : Lean.Expr) : Lean.MetaM Bool := do
  let e ← Lean.Meta.whnf e
  match e.getAppFn.constName? with
  | some ``Bool.true => return true
  | some ``Bool.false => return false
  | _ => throwError "native_bv: expected Bool, got{Lean.indentExpr e}"

private partial def decodeListM {α : Type} (f : Lean.Expr → Lean.MetaM α)
    (e : Lean.Expr) : Lean.MetaM (List α) := do
  let mut cur := e
  let mut acc : Array α := #[]
  while true do
    cur ← Lean.Meta.whnf cur
    match cur.getAppFn.constName?, cur.getAppArgs with
    | some ``List.nil, _ => return acc.toList
    | some ``List.cons, #[_, hd, tl] =>
      acc := acc.push (← f hd)
      cur := tl
    | _, _ => throwError "native_bv: expected List, got{Lean.indentExpr cur}"
  return acc.toList

private def decodeCombNodeM (e : Lean.Expr) : Lean.MetaM CombNode := do
  let e ← Lean.Meta.whnf e
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``CombNode.const, #[b] => return .const (← decodeBoolM b)
  | some ``CombNode.input, #[x] => return .input (← decodeNatM x)
  | some ``CombNode.not, #[a] => return .not (← decodeNatM a)
  | some ``CombNode.and, #[a, b] => return .and (← decodeNatM a) (← decodeNatM b)
  | _, _ => throwError "native_bv: expected CombNode, got{Lean.indentExpr e}"

/-- Decode a closed `CombCircuit` expression in `MetaM` without invoking kernel reduction. -/
public def decodeCombCircuitM (e : Lean.Expr) : Lean.MetaM CombCircuit := do
  let e ← Lean.Meta.whnf e
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``CombCircuit.mk, #[ni, nds, outs] =>
    return { numInputs := ← decodeNatM ni
             nodes := ← decodeListM decodeCombNodeM nds
             outs := ← decodeListM decodeNatM outs }
  | _, _ => throwError "native_bv: expected CombCircuit, got{Lean.indentExpr e}"

end

end FastBvMiter
