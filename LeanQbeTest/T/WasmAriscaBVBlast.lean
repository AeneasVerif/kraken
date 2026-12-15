/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.AigRefLemmas
public import LeanQbe.T.Examples.Arisca.Proofs.BitblastBridge
import Init.Data.BitVec.Bitblast
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.CopyWiden
import LeanQbe.T.Native.Std3Guard

/-!
# Verified AIG Bitblast Combinators (`WasmAriscaBVBlast`)

Gate-level and word-level verified bitblast combinators over `Bitblast.Ref.Aig`
(<= std3 axioms, 0 `sorry`, 0 `native_decide`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmAriscaBVBlast

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Arisca.Proofs.BitblastBridge

public section

/-- Constant-folding AND gate constructor on `Bitblast.Ref.Aig`. -/
@[expose] def mkAnd (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  if a == 0 || b == 0 || a == (b ^^^ 1) then (g, 0)
  else if a == 1 || a == b then (g, b)
  else if b == 1 then (g, a)
  else g.pushNode a b

/-- Constant-folding OR gate constructor on `Bitblast.Ref.Aig`. -/
@[expose] def mkOr (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let res := mkAnd g (a ^^^ 1) (b ^^^ 1); (res.1, res.2 ^^^ 1)

/-- Constant-folding 3-AND XOR gate constructor. -/
@[expose] def mkXor (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let r0 := mkAnd g a b; let r1 := mkAnd r0.1 (a ^^^ 1) (b ^^^ 1)
  mkAnd r1.1 (r0.2 ^^^ 1) (r1.2 ^^^ 1)

/-- Constant-folding 1-bit MUX `c ? t : f` (`<= 3` AND gates). -/
@[expose] def mkIte (g : Aig) (c t f : UInt32) : Aig × UInt32 :=
  if t == f then (g, t)
  else let r1 := mkAnd g c t; let r2 := mkAnd r1.1 (c ^^^ 1) f; mkOr r2.1 r1.2 r2.2

/-- Bitwise map over one slice. -/
@[expose] def blastMap (f : Aig → UInt32 → Aig × UInt32) (g : Aig) :
    List UInt32 → Aig × List UInt32
  | [] => (g, [])
  | x :: xs => let r1 := f g x; let r2 := blastMap f r1.1 xs; (r2.1, r1.2 :: r2.2)

/-- Bitwise zip over two slices of equal length. -/
@[expose] def blastZip (f : Aig → UInt32 → UInt32 → Aig × UInt32) (g : Aig) :
    List UInt32 → List UInt32 → Aig × List UInt32
  | [], _ | _, [] => (g, [])
  | x :: xs, y :: ys => let r1 := f g x y; let r2 := blastZip f r1.1 xs ys; (r2.1, r1.2 :: r2.2)

/-- Bitwise MUX `c ? ts : fs` (`<= 3 * w` gates). -/
@[expose] def blastIte (g : Aig) (c : UInt32) (ts fs : List UInt32) : Aig × List UInt32 :=
  blastZip (fun g0 t f => mkIte g0 c t f) g ts fs

/-- Ripple-carry adder with carry-in `c` (`<= 9 * w` gates). -/
@[expose] def blastAddAux (g : Aig) (c : UInt32) : List UInt32 → List UInt32 → Aig × List UInt32
  | [], _ | _, [] => (g, [])
  | x :: xs, y :: ys =>
    let r1 := mkXor g x y; let r2 := mkXor r1.1 r1.2 c
    let r3 := mkAnd r2.1 x y; let r4 := mkAnd r3.1 r1.2 c
    let r5 := mkOr r4.1 r3.2 r4.2; let r6 := blastAddAux r5.1 r5.2 xs ys
    (r6.1, r2.2 :: r6.2)

/-- Top-level `w`-bit adder and subtractor on AIG slices. -/
@[expose] def blastAdd (g : Aig) (xs ys : List UInt32) : Aig × List UInt32 := blastAddAux g 0 xs ys
@[expose] def blastSub (g : Aig) (xs ys : List UInt32) : Aig × List UInt32 :=
  blastAddAux g 1 xs (ys.map (· ^^^ 1))

/-- Carry-out fold for `blastUlt` (`<= 6 * w` gates). -/
@[expose] def blastCarryAux (g : Aig) (c : UInt32) : List UInt32 → List UInt32 → Aig × UInt32
  | [], _ | _, [] => (g, c)
  | x :: xs, y :: ys =>
    let r1 := mkXor g x y; let r2 := mkAnd r1.1 x y
    let r3 := mkAnd r2.1 r1.2 c; let r4 := mkOr r3.1 r2.2 r3.2
    blastCarryAux r4.1 r4.2 xs ys

/-- Unsigned less-than `xs <u ys` (`<= 6 * w` gates). -/
@[expose] def blastUlt (g : Aig) (xs ys : List UInt32) : Aig × UInt32 :=
  let rc := blastCarryAux g 1 xs (ys.map (· ^^^ 1)); (rc.1, rc.2 ^^^ 1)

/-- Equality predicate `xs == ys` (`<= 4 * w` gates). -/
@[expose] def blastEqAux (g : Aig) (acc : UInt32) : List UInt32 → List UInt32 → Aig × UInt32
  | [], _ | _, [] => (g, acc)
  | x :: xs, y :: ys =>
    let rx := mkXor g x y; let ra := mkAnd rx.1 acc (rx.2 ^^^ 1); blastEqAux ra.1 ra.2 xs ys

/-- Top-level equality predicate `xs == ys`. -/
@[expose] def blastEq (g : Aig) (xs ys : List UInt32) : Aig × UInt32 := blastEqAux g 1 xs ys

/-- Partial product `xs &&& bit` shifted left by `s` inside width `w`. -/
@[expose] def blastPProd (w s : Nat) (g : Aig) (xs : List UInt32) (bit : UInt32) :
    Aig × List UInt32 :=
  let r := blastMap (fun g0 x => mkAnd g0 x bit) g (xs.take (w - s))
  (r.1, List.replicate (min s w) 0 ++ r.2)

/-- Shift-and-add multiplier loop `s = 0 .. last` (`<= 10 * w * w` gates). -/
@[expose] def blastMulAux (w : Nat) (xs ys : List UInt32) : Nat → Aig → Aig × List UInt32
  | 0, g => blastPProd w 0 g xs (ys.getD 0 0)
  | s + 1, g =>
    let rAcc := blastMulAux w xs ys s g
    let rPP := blastPProd w (s + 1) rAcc.1 xs (ys.getD (s + 1) 0)
    blastAdd rPP.1 rAcc.2 rPP.2

@[expose] def blastMul (w : Nat) (g : Aig) (xs ys : List UInt32) : Aig × List UInt32 :=
  match w with | 0 => (g, []) | w' + 1 => blastMulAux (w' + 1) xs ys w' g

/-- Shift-concat `(xs.shiftConcat bit)` on a `w`-bit AIG slice. -/
@[expose] def blastShiftConcat (w : Nat) (xs : List UInt32) (bit : UInt32) : List UInt32 :=
  if w == 0 then [] else bit :: xs.take (w - 1)

/-- Single step of restoring shift-subtract division (`<= 21 * w` gates). -/
@[expose] def blastDivStep (w : Nat) (g : Aig) (n d q r : List UInt32) (wn : Nat) :
    Aig × List UInt32 × List UInt32 :=
  let r' := blastShiftConcat w r (n.getD wn 0)
  let rSub := blastSub g r' d
  let rUlt := blastUlt rSub.1 r' d
  let rNextQ := blastIte rUlt.1 rUlt.2 (blastShiftConcat w q 0) (blastShiftConcat w q 1)
  let rNextR := blastIte rNextQ.1 rUlt.2 r' rSub.2
  (rNextR.1, rNextQ.2, rNextR.2)

/-- Recursive `m`-step shift-subtract division matching `BitVec.divRec`. -/
@[expose] def blastDivRec (w : Nat) (n d : List UInt32) :
    Nat → Nat → Aig → List UInt32 → List UInt32 → Aig × List UInt32 × List UInt32
  | 0, _, g, q, r => (g, q, r)
  | m + 1, wn, g, q, r =>
    let st := blastDivStep w g n d q r (wn - 1)
    blastDivRec w n d m (wn - 1) st.1 st.2.1 st.2.2

/-- Unsigned division (`isMod = false`) or remainder (`isMod = true`) (`<= 28 * w * w` gates). -/
@[expose] def blastDivMod (isMod : Bool) (w : Nat) (g : Aig) (n d : List UInt32) :
    Aig × List UInt32 :=
  let zero := List.replicate w 0
  let rEq := blastEq g d zero
  let rDiv := blastDivRec w n d w w rEq.1 zero zero
  if isMod then blastIte rDiv.1 rEq.2 n rDiv.2.2 else blastIte rDiv.1 rEq.2 zero rDiv.2.1

/-- Zero-gate slice combinators: constant, extract, constant shifts, rotates. -/
@[expose] def blastConst (w : Nat) (v : BitVec w) : List UInt32 :=
  (List.range w).map fun i => if v.getLsbD i then 1 else 0
@[expose] def blastExtract (start len : Nat) (xs : List UInt32) : List UInt32 :=
  (xs.drop start).take len ++ List.replicate (len - (xs.drop start).length) 0
@[expose] def blastShlConst (w k : Nat) (xs : List UInt32) : List UInt32 :=
  List.replicate (min k w) 0 ++ xs.take (w - k)
@[expose] def blastLshrConst (w k : Nat) (xs : List UInt32) : List UInt32 :=
  xs.drop (min k w) ++ List.replicate (min k w) 0
@[expose] def blastAshrConst (w k : Nat) (xs : List UInt32) : List UInt32 :=
  let msb := if w == 0 then 0 else xs.getD (w - 1) 0
  xs.drop (min k w) ++ List.replicate (min k w) msb
@[expose] def blastRotL (w dist : Nat) (xs : List UInt32) : List UInt32 :=
  if w == 0 then [] else let d := dist % w; xs.drop (w - d) ++ xs.take (w - d)
@[expose] def blastRotR (w dist : Nat) (xs : List UInt32) : List UInt32 :=
  if w == 0 then [] else let d := dist % w; xs.drop d ++ xs.take d

@[expose] def LitBound (g : Aig) (l : UInt32) : Prop := (l >>> 1).toNat < g.A + 1 + g.nodes.size
@[expose] def SliceBound (g : Aig) (ls : List UInt32) : Prop := ∀ l ∈ ls, LitBound g l
theorem aig_le_refl (g : Aig) : g ≤ g :=
  ⟨rfl, Nat.le_refl _, fun i hi => by rw [Array.getElem?_eq_getElem hi]⟩
theorem aig_le_trans {g1 g2 g3 : Aig} (h12 : g1 ≤ g2) (h23 : g2 ≤ g3) : g1 ≤ g3 :=
  ⟨h12.1.trans h23.1, Nat.le_trans h12.2.1 h23.2.1, fun i hi => by
    have h1 := h12.2.2 i hi; have h2 := h23.2.2 i (Nat.lt_of_lt_of_le hi h12.2.1)
    rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi h12.2.1)] at h1; simpa [← h1] using h2⟩
theorem aig_size_le {g1 g2 : Aig} (h : g1 ≤ g2) :
    g1.A + 1 + g1.nodes.size ≤ g2.A + 1 + g2.nodes.size := by have := h.1; have := h.2.1; omega
theorem litBound_zero (g : Aig) : LitBound g 0 := by
  simp only [LitBound]; change (0 : Nat) < g.A + 1 + g.nodes.size; omega
theorem litBound_one (g : Aig) : LitBound g 1 := by
  simp only [LitBound]; change (0 : Nat) < g.A + 1 + g.nodes.size; omega
theorem litBound_xor_one {g : Aig} {l : UInt32} (h : LitBound g l) : LitBound g (l ^^^ 1) := by
  have hsh : ((l ^^^ 1) >>> 1).toNat = (l >>> 1).toNat := by
    apply congrArg BitVec.toNat; apply BitVec.eq_of_getLsbD_eq; intro i
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
  simpa [LitBound, hsh] using h
theorem litBound_extend {g g' : Aig} (hext : g ≤ g') {l : UInt32} (h : LitBound g l) :
    LitBound g' l := by have := aig_size_le hext; simp only [LitBound] at h ⊢; omega
theorem sliceBound_extend {g g' : Aig} (hext : g ≤ g') {ls : List UInt32}
    (h : SliceBound g ls) : SliceBound g' ls := fun l hl => litBound_extend hext (h l hl)
theorem getD_mem {α : Type _} {xs : List α} {d : α} {i : Nat} (hi : i < xs.length) :
    xs.getD i d ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi
theorem sliceBound_getD {g : Aig} {ls : List UInt32} (h : SliceBound g ls) (i : Nat) :
    LitBound g (ls.getD i 0) := by
  by_cases hi : i < ls.length
  · exact h _ (getD_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
    exact litBound_zero g
theorem evalLit_extend_slice {g g' : Aig} (hext : g ≤ g') (σ : Nat → Bool)
    {xs : List UInt32} (hxs : SliceBound g xs) {i : Nat} (hi : i < xs.length) :
    g'.evalLit σ (xs.getD i 0) = g.evalLit σ (xs.getD i 0) :=
  Aig.evalLit_extend_node hext (hxs _ (getD_mem hi))
theorem getD_append {α : Type _} (a b : List α) (d : α) (i : Nat) :
    (a ++ b).getD i d = if i < a.length then a.getD i d else b.getD (i - a.length) d := by
  simp only [List.getD_eq_getElem?_getD]; split
  · next h => rw [List.getElem?_append_left h]
  · next h => rw [List.getElem?_append_right (Nat.le_of_not_lt h)]
theorem getD_drop {α : Type _} (a : List α) (d : α) (k i : Nat) :
    (a.drop k).getD i d = a.getD (k + i) d := by simp [List.getD_eq_getElem?_getD,
        List.getElem?_drop]
theorem getD_take {α : Type _} (a : List α) (d : α) (k i : Nat) :
    (a.take k).getD i d = if i < k then a.getD i d else d := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take]; split <;> simp
theorem getD_replicate {α : Type _} (x d : α) (n i : Nat) :
    (List.replicate n x).getD i d = if i < n then x else d := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp

theorem mkAnd_bound (g : Aig) (a b : UInt32) :
    g ≤ (mkAnd g a b).1 ∧ (mkAnd g a b).1.nodes.size ≤ g.nodes.size + 1 := by
  unfold mkAnd; split; · exact ⟨aig_le_refl g, by simp⟩
  · split; · exact ⟨aig_le_refl g, by simp⟩
    · split; · exact ⟨aig_le_refl g, by simp⟩
      · exact ⟨Aig.pushNode_extends g a b, by simp [Aig.pushNode]⟩
theorem mkOr_bound (g : Aig) (a b : UInt32) :
    g ≤ (mkOr g a b).1 ∧ (mkOr g a b).1.nodes.size ≤ g.nodes.size + 1 :=
      mkAnd_bound g (a ^^^ 1) (b ^^^ 1)
theorem mkXor_bound (g : Aig) (a b : UInt32) :
    g ≤ (mkXor g a b).1 ∧ (mkXor g a b).1.nodes.size ≤ g.nodes.size + 3 := by
  dsimp only [mkXor]
  have h1 := mkAnd_bound g a b; have h2 := mkAnd_bound (mkAnd g a b).1 (a ^^^ 1) (b ^^^ 1)
  have h3 := mkAnd_bound (mkAnd (mkAnd g a b).1 (a ^^^ 1) (b ^^^ 1)).1
    ((mkAnd g a b).2 ^^^ 1) ((mkAnd (mkAnd g a b).1 (a ^^^ 1) (b ^^^ 1)).2 ^^^ 1)
  exact ⟨aig_le_trans h1.1 (aig_le_trans h2.1 h3.1), by omega⟩
theorem mkIte_bound (g : Aig) (c t f : UInt32) :
    g ≤ (mkIte g c t f).1 ∧ (mkIte g c t f).1.nodes.size ≤ g.nodes.size + 3 := by
  dsimp only [mkIte]; split
  · exact ⟨aig_le_refl g, by simp⟩
  · have h1 := mkAnd_bound g c t; have h2 := mkAnd_bound (mkAnd g c t).1 (c ^^^ 1) f
    have h3 := mkOr_bound (mkAnd (mkAnd g c t).1 (c ^^^ 1) f).1
      (mkAnd g c t).2 (mkAnd (mkAnd g c t).1 (c ^^^ 1) f).2
    exact ⟨aig_le_trans h1.1 (aig_le_trans h2.1 h3.1), by omega⟩
theorem blastMap_bound (f : Aig → UInt32 → Aig × UInt32) (c : Nat)
    (hf : ∀ g x,
        g ≤ (f g x).1 ∧ (f g x).1.nodes.size ≤ g.nodes.size + c) (g : Aig) (xs : List UInt32) :
    g ≤ (blastMap f g xs).1 ∧ (blastMap f g xs).2.length = xs.length ∧
      (blastMap f g xs).1.nodes.size ≤ g.nodes.size + c * xs.length := by
  induction xs generalizing g with
  | nil => exact ⟨aig_le_refl g, rfl, by simp [blastMap]⟩
  | cons x xs ih =>
    have h1 := hf g x; have h2 := ih (f g x).1; simp only [blastMap, List.length_cons, Nat.mul_succ]
    exact ⟨aig_le_trans h1.1 h2.1, congrArg Nat.succ h2.2.1, by omega⟩
theorem blastZip_bound (f : Aig → UInt32 → UInt32 → Aig × UInt32) (c : Nat)
    (hf : ∀ g x y, g ≤ (f g x y).1 ∧ (f g x y).1.nodes.size ≤ g.nodes.size + c)
    (g : Aig) (xs ys : List UInt32) :
    g ≤ (blastZip f g xs ys).1 ∧ (blastZip f g xs ys).2.length ≤ xs.length ∧
      (blastZip f g xs ys).1.nodes.size ≤ g.nodes.size + c * xs.length := by
  induction xs generalizing g ys with
  | nil => exact ⟨aig_le_refl g, by simp [blastZip], by simp [blastZip]⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨aig_le_refl g, by simp [blastZip], by simp [blastZip]⟩
    | cons y ys =>
      have h1 := hf g x y; have h2 := ih (f g x y).1 ys
      simp only [blastZip, List.length_cons, Nat.mul_succ]
      exact ⟨aig_le_trans h1.1 h2.1, by omega, by omega⟩
theorem blastIte_bound (g : Aig) (c : UInt32) (ts fs : List UInt32) :
    g ≤ (blastIte g c ts fs).1 ∧ (blastIte g c ts fs).2.length ≤ ts.length ∧
      (blastIte g c ts fs).1.nodes.size ≤ g.nodes.size + 3 * ts.length :=
  blastZip_bound (fun g0 t f => mkIte g0 c t f) 3 (fun g0 t f => mkIte_bound g0 c t f) g ts fs
theorem blastAddAux_bound (g : Aig) (c : UInt32) (xs ys : List UInt32) :
    g ≤ (blastAddAux g c xs ys).1 ∧ (blastAddAux g c xs ys).2.length ≤ xs.length ∧
      (blastAddAux g c xs ys).1.nodes.size ≤ g.nodes.size + 9 * xs.length := by
  induction xs generalizing g c ys with
  | nil => exact ⟨aig_le_refl g, by simp [blastAddAux], by simp [blastAddAux]⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨aig_le_refl g, by simp [blastAddAux], by simp [blastAddAux]⟩
    | cons y ys =>
      let r1 := mkXor g x y; let r2 := mkXor r1.1 r1.2 c
      let r3 := mkAnd r2.1 x y; let r4 := mkAnd r3.1 r1.2 c; let r5 := mkOr r4.1 r3.2 r4.2
      have h1 := mkXor_bound g x y; have h2 := mkXor_bound r1.1 r1.2 c
      have h3 := mkAnd_bound r2.1 x y; have h4 := mkAnd_bound r3.1 r1.2 c
      have h5 := mkOr_bound r4.1 r3.2 r4.2; have h6 := ih r5.1 r5.2 ys
      refine ⟨aig_le_trans h1.1 (aig_le_trans h2.1 (aig_le_trans h3.1 (aig_le_trans h4.1
        (aig_le_trans h5.1 h6.1)))), ?_, ?_⟩
      · change (blastAddAux r5.1 r5.2 xs ys).2.length + 1 ≤ xs.length + 1; omega
      · change (blastAddAux r5.1 r5.2 xs ys).1.nodes.size ≤ g.nodes.size + 9 * (xs.length + 1)
        dsimp only [r1, r2, r3, r4, r5] at *; omega
theorem blastCarryAux_bound (g : Aig) (c : UInt32) (xs ys : List UInt32) :
    g ≤ (blastCarryAux g c xs ys).1 ∧
      (blastCarryAux g c xs ys).1.nodes.size ≤ g.nodes.size + 6 * xs.length := by
  induction xs generalizing g c ys with
  | nil => exact ⟨aig_le_refl g, by simp [blastCarryAux]⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨aig_le_refl g, by simp [blastCarryAux]⟩
    | cons y ys =>
      let r1 := mkXor g x y; let r2 := mkAnd r1.1 x y
      let r3 := mkAnd r2.1 r1.2 c; let r4 := mkOr r3.1 r2.2 r3.2
      have h1 := mkXor_bound g x y; have h2 := mkAnd_bound r1.1 x y
      have h3 := mkAnd_bound r2.1 r1.2 c; have h4 := mkOr_bound r3.1 r2.2 r3.2; have h5 :=
        ih r4.1 r4.2 ys
      refine ⟨aig_le_trans h1.1 (aig_le_trans h2.1 (aig_le_trans h3.1 (aig_le_trans h4.1 h5.1))),
          ?_⟩
      change (blastCarryAux r4.1 r4.2 xs ys).1.nodes.size ≤ g.nodes.size + 6 * (xs.length + 1)
      dsimp only [r1, r2, r3, r4] at *; omega
theorem blastEqAux_bound (g : Aig) (acc : UInt32) (xs ys : List UInt32) :
    g ≤ (blastEqAux g acc xs ys).1 ∧
      (blastEqAux g acc xs ys).1.nodes.size ≤ g.nodes.size + 4 * xs.length := by
  induction xs generalizing g acc ys with
  | nil => exact ⟨aig_le_refl g, by simp [blastEqAux]⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨aig_le_refl g, by simp [blastEqAux]⟩
    | cons y ys =>
      let rx := mkXor g x y; let ra := mkAnd rx.1 acc (rx.2 ^^^ 1)
      have h1 := mkXor_bound g x y; have h2 := mkAnd_bound rx.1 acc (rx.2 ^^^ 1); have h3 :=
        ih ra.1 ra.2 ys
      refine ⟨aig_le_trans h1.1 (aig_le_trans h2.1 h3.1), ?_⟩
      change (blastEqAux ra.1 ra.2 xs ys).1.nodes.size ≤ g.nodes.size + 4 * (xs.length + 1)
      dsimp only [rx, ra] at *; omega
theorem blastPProd_bound (w s : Nat) (g : Aig) (xs : List UInt32) (bit : UInt32) :
    g ≤ (blastPProd w s g xs bit).1 ∧ (blastPProd w s g xs bit).2.length ≤ w ∧
      (blastPProd w s g xs bit).1.nodes.size ≤ g.nodes.size + xs.length := by
  have hm := blastMap_bound (fun g0 x => mkAnd g0 x bit) 1 (fun g0 x => mkAnd_bound g0 x bit)
    g (xs.take (w - s))
  simp only [blastPProd, List.length_append, List.length_replicate, hm.2.1, List.length_take,
    Nat.one_mul] at hm ⊢
  exact ⟨hm.1, by omega, by omega⟩
theorem blastMul_bound (w : Nat) (g : Aig) (xs ys : List UInt32) (hxs : xs.length ≤ w) :
    g ≤ (blastMul w g xs ys).1 ∧ (blastMul w g xs ys).2.length ≤ w ∧
      (blastMul w g xs ys).1.nodes.size ≤ g.nodes.size + 10 * w * w := by
  have haux : ∀ s g0,
      g0 ≤ (blastMulAux w xs ys s g0).1 ∧ (blastMulAux w xs ys s g0).2.length ≤ w ∧
      (blastMulAux w xs ys s g0).1.nodes.size ≤ g0.nodes.size + (s + 1) * (10 * w) := by
    intro s; induction s with
    | zero => intro g0; have hp := blastPProd_bound w 0 g0 xs (ys.getD 0 0); exact ⟨hp.1, hp.2.1,
      by dsimp [blastMulAux]; omega⟩
    | succ s ih =>
      intro g0; dsimp only [blastMulAux]; have h1 := ih g0
      have h2 := blastPProd_bound w (s + 1) (blastMulAux w xs ys s g0).1 xs (ys.getD (s + 1) 0)
      have h3 :=
        blastAddAux_bound (blastPProd w (s + 1) (blastMulAux w xs ys s g0).1 xs (ys.getD
        (s + 1) 0)).1
        0 (blastMulAux w xs ys s g0).2
        (blastPProd w (s + 1) (blastMulAux w xs ys s g0).1 xs (ys.getD (s + 1) 0)).2
      rw [Nat.succ_mul]
      exact ⟨aig_le_trans h1.1 (aig_le_trans h2.1 h3.1), Nat.le_trans h3.2.1 h1.2.1,
        by dsimp only [blastAdd] at *; omega⟩
  cases w with
  | zero => exact ⟨aig_le_refl g, by simp [blastMul], by simp [blastMul]⟩
  | succ w' =>
    have h := haux w' g
    have hmul : (w' + 1) * (10 * (w' + 1)) = 10 * (w' + 1) * (w' + 1) := by
      rw [Nat.mul_left_comm, Nat.mul_assoc]
    rw [hmul] at h; simpa [blastMul] using h
theorem blastDivStep_bound (w : Nat) (g0 : Aig) (n d q r : List UInt32) (wn : Nat) :
    g0 ≤ (blastDivStep w g0 n d q r wn).1 ∧ (blastDivStep w g0 n d q r wn).2.1.length ≤ w ∧
      (blastDivStep w g0 n d q r wn).2.2.length ≤ w ∧
      (blastDivStep w g0 n d q r wn).1.nodes.size ≤ g0.nodes.size + 21 * w := by
  dsimp only [blastDivStep]
  have hsl : ∀ xs b, (blastShiftConcat w xs b).length ≤ w := by
    intro xs b; cases w <;> simp [blastShiftConcat]; omega
  have hr' : (blastShiftConcat w r (n.getD wn 0)).length ≤ w := hsl r (n.getD wn 0)
  have hq0 : (blastShiftConcat w q 0).length ≤ w := hsl q 0
  have hs := blastAddAux_bound g0 1 (blastShiftConcat w r (n.getD wn 0)) (d.map (· ^^^ 1))
  have hu := blastCarryAux_bound (blastSub g0 (blastShiftConcat w r (n.getD wn 0)) d).1 1
    (blastShiftConcat w r (n.getD wn 0)) (d.map (· ^^^ 1))
  have hnq := blastIte_bound (blastUlt (blastSub g0 (blastShiftConcat w r (n.getD wn 0)) d).1
    (blastShiftConcat w r (n.getD wn 0)) d).1
    (blastUlt (blastSub g0 (blastShiftConcat w r (n.getD wn 0)) d).1 (blastShiftConcat w r
        (n.getD wn 0)) d).2
    (blastShiftConcat w q 0) (blastShiftConcat w q 1)
  have hnr :=
    blastIte_bound (blastIte (blastUlt (blastSub g0 (blastShiftConcat w r (n.getD wn 0)) d).1
    (blastShiftConcat w r (n.getD wn 0)) d).1
    (blastUlt (blastSub g0 (blastShiftConcat w r (n.getD wn 0)) d).1 (blastShiftConcat w r
        (n.getD wn 0)) d).2
    (blastShiftConcat w q 0) (blastShiftConcat w q 1)).1
    (blastUlt (blastSub g0 (blastShiftConcat w r (n.getD wn 0)) d).1 (blastShiftConcat w r
        (n.getD wn 0)) d).2
    (blastShiftConcat w r (n.getD wn 0)) (blastSub g0 (blastShiftConcat w r (n.getD wn 0)) d).2
  refine ⟨aig_le_trans hs.1 (aig_le_trans hu.1 (aig_le_trans hnq.1 hnr.1)), ?_, ?_, ?_⟩
  · dsimp only [blastSub, blastUlt] at *; omega
  · dsimp only [blastSub, blastUlt] at *; omega
  · dsimp only [blastSub, blastUlt] at *; omega

theorem blastDivMod_bound (isMod : Bool) (w : Nat) (g : Aig) (n d : List UInt32)
    (hn : n.length ≤ w) (hd : d.length ≤ w) :
    g ≤ (blastDivMod isMod w g n d).1 ∧ (blastDivMod isMod w g n d).2.length ≤ w ∧
      (blastDivMod isMod w g n d).1.nodes.size ≤ g.nodes.size + 28 * w * w := by
  have hrec : ∀ m wn g0 q r,
      q.length ≤ w → r.length ≤ w → g0 ≤ (blastDivRec w n d m wn g0 q r).1 ∧
      (blastDivRec w n d m wn g0 q r).2.1.length ≤ w ∧
      (blastDivRec w n d m wn g0 q r).2.2.length ≤ w ∧
      (blastDivRec w n d m wn g0 q r).1.nodes.size ≤ g0.nodes.size + m * (21 * w) := by
    intro m; induction m with
    | zero => intro _ _ _ _ hq hr; exact ⟨aig_le_refl _, hq, hr, by simp [blastDivRec]⟩
    | succ m ih =>
      intro wn g0 q r _ _; dsimp only [blastDivRec]; have hs :=
        blastDivStep_bound w g0 n d q r (wn - 1)
      have hr' := ih (wn - 1) (blastDivStep w g0 n d q r (wn - 1)).1
        (blastDivStep w g0 n d q r (wn - 1)).2.1 (blastDivStep w g0 n d q r
            (wn - 1)).2.2 hs.2.1 hs.2.2.1
      rw [Nat.succ_mul]; exact ⟨aig_le_trans hs.1 hr'.1, hr'.2.1, hr'.2.2.1, by omega⟩
  dsimp only [blastDivMod]; have heq := blastEqAux_bound g 1 d (List.replicate w 0)
  have hdr :=
    hrec w w (blastEq g d (List.replicate w 0)).1 (List.replicate w 0) (List.replicate w 0)
    (by simp) (by simp)
  dsimp only [blastEq] at hdr
  have hww : w ≤ w * w := Nat.le_mul_self w
  have hm21 : w * (21 * w) = 21 * (w * w) := by rw [Nat.mul_left_comm]
  rw [hm21] at hdr
  have hdrl := hdr.2.1; have hdrr := hdr.2.2.1; have hdrn := hdr.2.2.2
  have h28 : 28 * w * w = 21 * (w * w) + 7 * (w * w) := by
    rw [Nat.mul_assoc, show 28 * (w * w) = (21 + 7) * (w * w) from rfl, Nat.add_mul]
  have h7 : 7 * w ≤ 7 * (w * w) := Nat.mul_le_mul_left 7 hww
  cases isMod <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have hi := blastIte_bound (blastDivRec w n d w w (blastEq g d (List.replicate w 0)).1
      (List.replicate w 0) (List.replicate w 0)).1 (blastEq g d (List.replicate w 0)).2
      (List.replicate w 0) (blastDivRec w n d w w (blastEq g d (List.replicate w 0)).1
      (List.replicate w 0) (List.replicate w 0)).2.1
    dsimp only [blastEq] at hi ⊢
    simp only [List.length_replicate] at hi
    exact ⟨aig_le_trans heq.1 (aig_le_trans hdr.1 hi.1), by omega, by omega⟩
  · have hi := blastIte_bound (blastDivRec w n d w w (blastEq g d (List.replicate w 0)).1
      (List.replicate w 0) (List.replicate w 0)).1 (blastEq g d (List.replicate w 0)).2
      n (blastDivRec w n d w w (blastEq g d (List.replicate w 0)).1
      (List.replicate w 0) (List.replicate w 0)).2.2
    dsimp only [blastEq] at hi ⊢
    exact ⟨aig_le_trans heq.1 (aig_le_trans hdr.1 hi.1), by omega, by omega⟩
theorem pushNode_litBound (g : Aig) (a b : UInt32) (hcap : 2 *
    (g.A + 1 + g.nodes.size) < 4294967296) :
    LitBound (g.pushNode a b).1 (g.pushNode a b).2 := by
  simp only [LitBound, Aig.pushNode]
  have h2 : (UInt32.ofNat (2 * (g.A + 1 + g.nodes.size))).toNat = 2 * (g.A + 1 + g.nodes.size) := by
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hcap]
  rw [UInt32.toNat_shiftRight, h2, show (1 : UInt32).toNat = 1 from rfl,
    show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  simp only [Array.size_push]; omega
theorem mkAnd_spec {g : Aig} (hwf : g.Wf) {a b : UInt32} (ha : LitBound g a) (hb : LitBound g b)
    (hcap : 2 * (g.A + 1 + g.nodes.size) < 4294967296) :
    let res := mkAnd g a b; g ≤ res.1 ∧ res.1.Wf ∧ LitBound res.1 res.2 ∧
      ∀ σ, res.1.evalLit σ res.2 = (g.evalLit σ a && g.evalLit σ b) := by
  unfold mkAnd; split
  · next hz =>
    refine ⟨aig_le_refl g, hwf, litBound_zero g, fun σ => ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at hz
    rcases hz with (rfl | rfl) | rfl
    · simp
    · simp
    · simp [Aig.evalLit_xor_one]
  · split
    · next h =>
      refine ⟨aig_le_refl g, hwf, hb, fun σ => ?_⟩
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | rfl <;> simp
    · split
      · next h => obtain rfl : b = 1 := beq_iff_eq.mp h; exact ⟨aig_le_refl g, hwf, ha, fun σ => by
        simp⟩
      · exact ⟨Aig.pushNode_extends g a b, Aig.pushNode_wf hwf ha hb, pushNode_litBound g a b hcap,
          fun σ => Aig.pushNode_evalLit hwf σ ha hb hcap⟩
theorem mkOr_spec {g : Aig} (hwf : g.Wf) {a b : UInt32} (ha : LitBound g a) (hb : LitBound g b)
    (hcap : 2 * (g.A + 1 + g.nodes.size) < 4294967296) :
    let res := mkOr g a b; g ≤ res.1 ∧ res.1.Wf ∧ LitBound res.1 res.2 ∧
      ∀ σ, res.1.evalLit σ res.2 = (g.evalLit σ a || g.evalLit σ b) := by
  have h := mkAnd_spec hwf (litBound_xor_one ha) (litBound_xor_one hb) hcap
  refine ⟨h.1, h.2.1, litBound_xor_one h.2.2.1, fun σ => ?_⟩
  simp only [mkOr, Aig.evalLit_xor_one, h.2.2.2 σ];
    cases g.evalLit σ a <;> cases g.evalLit σ b <;> rfl
theorem mkXor_spec {g : Aig} (hwf : g.Wf) {a b : UInt32} (ha : LitBound g a) (hb : LitBound g b)
    (hcap : 2 * ((mkXor g a b).1.A + 1 + (mkXor g a b).1.nodes.size) < 4294967296) :
    let res := mkXor g a b; g ≤ res.1 ∧ res.1.Wf ∧ LitBound res.1 res.2 ∧
      ∀ σ, res.1.evalLit σ res.2 = (g.evalLit σ a ^^ g.evalLit σ b) := by
  dsimp only [mkXor] at hcap ⊢; let r0 := mkAnd g a b; let r1 := mkAnd r0.1 (a ^^^ 1) (b ^^^ 1)
  have h1 := (mkAnd_bound r0.1 (a ^^^ 1) (b ^^^ 1)).1; have h2 :=
    (mkAnd_bound r1.1 (r0.2 ^^^ 1) (r1.2 ^^^ 1)).1
  have h02 := aig_le_trans h1 h2
  have s0 := mkAnd_spec hwf ha hb
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le (aig_le_trans
        (mkAnd_bound g a b).1 h02))) hcap)
  have s1 :=
    mkAnd_spec s0.2.1 (litBound_xor_one (litBound_extend s0.1 ha)) (litBound_xor_one
    (litBound_extend s0.1 hb))
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le h02)) hcap)
  have s2 :=
    mkAnd_spec s1.2.1 (litBound_xor_one (litBound_extend s1.1 s0.2.2.1)) (litBound_xor_one s1.2.2.1)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le h2)) hcap)
  refine ⟨aig_le_trans s0.1 (aig_le_trans s1.1 s2.1), s2.2.1, s2.2.2.1, fun σ => ?_⟩
  rw [s2.2.2.2 σ, Aig.evalLit_xor_one, Aig.evalLit_xor_one, Aig.evalLit_extend_node s1.1 s0.2.2.1,
    s1.2.2.2 σ, s0.2.2.2 σ, Aig.evalLit_xor_one, Aig.evalLit_xor_one,
    Aig.evalLit_extend_node s0.1 ha, Aig.evalLit_extend_node s0.1 hb]
  cases g.evalLit σ a <;> cases g.evalLit σ b <;> rfl
theorem mkIte_spec {g : Aig} (hwf : g.Wf) {c t f : UInt32} (hc : LitBound g c)
    (ht : LitBound g t) (hf : LitBound g f)
    (hcap : 2 * ((mkIte g c t f).1.A + 1 + (mkIte g c t f).1.nodes.size) < 4294967296) :
    let res := mkIte g c t f; g ≤ res.1 ∧ res.1.Wf ∧ LitBound res.1 res.2 ∧
      ∀ σ, res.1.evalLit σ res.2 = if g.evalLit σ c then g.evalLit σ t else g.evalLit σ f := by
  dsimp only [mkIte] at hcap ⊢
  by_cases heq : (t == f) = true
  · simp only [heq, ↓reduceIte]
    obtain rfl : t = f := beq_iff_eq.mp heq
    exact ⟨aig_le_refl g, hwf, ht, fun σ => by cases g.evalLit σ c <;> rfl⟩
  · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte] at hcap ⊢
    let r1 := mkAnd g c t; let r2 := mkAnd r1.1 (c ^^^ 1) f
    have h2 := (mkAnd_bound r1.1 (c ^^^ 1) f).1; have h3 := (mkOr_bound r2.1 r1.2 r2.2).1;
      have h13 := aig_le_trans h2 h3
    have s1 := mkAnd_spec hwf hc ht
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le (aig_le_trans
          (mkAnd_bound g c t).1 h13))) hcap)
    have s2 :=
      mkAnd_spec s1.2.1 (litBound_xor_one (litBound_extend s1.1 hc)) (litBound_extend s1.1 hf)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le h13)) hcap)
    have s3 := mkOr_spec s2.2.1 (litBound_extend s2.1 s1.2.2.1) s2.2.2.1
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le h3)) hcap)
    refine ⟨aig_le_trans s1.1 (aig_le_trans s2.1 s3.1), s3.2.1, s3.2.2.1, fun σ => ?_⟩
    rw [s3.2.2.2 σ, Aig.evalLit_extend_node s2.1 s1.2.2.1, s2.2.2.2 σ, s1.2.2.2 σ,
      Aig.evalLit_xor_one, Aig.evalLit_extend_node s1.1 hc, Aig.evalLit_extend_node s1.1 hf]
    cases g.evalLit σ c <;> cases g.evalLit σ t <;> cases g.evalLit σ f <;> rfl

theorem blastZip_le (f : Aig → UInt32 → UInt32 → Aig × UInt32)
    (hf : ∀ g x y, g ≤ (f g x y).1) (g : Aig) (xs ys : List UInt32) : g ≤ (blastZip f g xs ys).1 :=
      by
  induction xs generalizing g ys with
  | nil => exact aig_le_refl g
  | cons x xs ih => cases ys with
    | nil => exact aig_le_refl g
    | cons y ys => exact aig_le_trans (hf g x y) (ih _ ys)

theorem blastZip_spec {f : Aig → UInt32 → UInt32 → Aig × UInt32}
    {op : (Nat → Bool) → Bool → Bool → Bool} {gBase : Aig}
    (hle_f : ∀ g x y, g ≤ (f g x y).1)
    (hspec_f : ∀ {g : Aig}, gBase ≤ g → g.Wf → ∀ {a b : UInt32}, LitBound g a → LitBound g b →
      2 * ((f g a b).1.A + 1 + (f g a b).1.nodes.size) < 4294967296 →
      g ≤ (f g a b).1 ∧ (f g a b).1.Wf ∧ LitBound (f g a b).1 (f g a b).2 ∧
        ∀ σ, (f g a b).1.evalLit σ (f g a b).2 = op σ (g.evalLit σ a) (g.evalLit σ b))
    {g : Aig} (hgBase : gBase ≤ g) (hwf : g.Wf) {xs ys : List UInt32}
    (hxs : SliceBound g xs) (hys : SliceBound g ys) (hlen : xs.length = ys.length)
    (hcap : 2 * ((blastZip f g xs ys).1.A + 1 + (blastZip f g xs ys).1.nodes.size) < 4294967296) :
    (blastZip f g xs ys).1.Wf ∧ SliceBound (blastZip f g xs ys).1 (blastZip f g xs ys).2 ∧
    (blastZip f g xs ys).2.length = xs.length ∧ ∀ σ i, i < xs.length →
      (blastZip f g xs ys).1.evalLit σ ((blastZip f g xs ys).2.getD i 0) =
        op σ (g.evalLit σ (xs.getD i 0)) (g.evalLit σ (ys.getD i 0)) := by
  induction xs generalizing g ys with
  | nil => cases ys with
    | nil => exact ⟨hwf, fun _ h => by simp [blastZip] at h, rfl, fun _ _ h => by simp at h⟩
    | cons _ _ => simp at hlen
  | cons x xs ih => cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen; have hlen' : xs.length = ys.length := by omega
      have htail := blastZip_le f hle_f (f g x y).1 xs ys
      have r1 := hspec_f hgBase hwf (hxs x List.mem_cons_self) (hys y List.mem_cons_self)
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le htail)) (by
          simpa [blastZip] using hcap))
      have r2 := ih (aig_le_trans hgBase r1.1) r1.2.1
        (sliceBound_extend r1.1 (fun l hl => hxs l (List.mem_cons_of_mem x hl)))
        (sliceBound_extend r1.1 (fun l hl => hys l (List.mem_cons_of_mem y hl)))
        hlen' (by simpa [blastZip] using hcap)
      refine ⟨r2.1, fun l hl => ?_, by simp [blastZip, r2.2.2.1], fun σ i hi => ?_⟩
      · simp only [blastZip, List.mem_cons] at hl; rcases hl with rfl | hl
        · exact litBound_extend htail r1.2.2.1
        · exact r2.2.1 l hl
      · cases i with
        | zero => simp only [blastZip, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          Option.getD_some]
                  rw [Aig.evalLit_extend_node htail r1.2.2.1, r1.2.2.2 σ]
        | succ j =>
          have hj : j < xs.length := by simpa using hi
          have hbit := r2.2.2.2 σ j hj
          simp only [blastZip, List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at hbit ⊢
          rw [hbit]; rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
            evalLit_extend_slice r1.1 σ (fun l hl => hxs l (List.mem_cons_of_mem x hl)) hj,
            evalLit_extend_slice r1.1 σ (fun l hl =>
              hys l (List.mem_cons_of_mem y hl)) (hlen' ▸ hj)]

theorem blastIte_spec {g : Aig} (hwf : g.Wf) {c : UInt32} (hc : LitBound g c)
    {w : Nat} {ts fs : List UInt32} (hts : SliceBound g ts) (hfs : SliceBound g fs)
    (htlen : ts.length = w) (hflen : fs.length = w)
    (hcap : 2 * ((blastIte g c ts fs).1.A + 1 + (blastIte g c ts fs).1.nodes.size) < 4294967296) :
    let res := blastIte g c ts fs; res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
      ∀ σ (vt vf : BitVec w), SliceDenotes g σ ts vt → SliceDenotes g σ fs vf →
        SliceDenotes res.1 σ res.2 (if g.evalLit σ c then vt else vf) := by
  have rz := blastZip_spec (f := fun g0 t f => mkIte g0 c t f)
    (op := fun σ tb fb => if g.evalLit σ c then tb else fb) (gBase := g)
    (fun g0 t f => (mkIte_bound g0 c t f).1)
    (fun {g0} hg0 hwf0 {a b} ha hb hc0 => by
      have rm := mkIte_spec hwf0 (litBound_extend hg0 hc) ha hb hc0
      refine ⟨rm.1, rm.2.1, rm.2.2.1, fun σ => ?_⟩
      rw [rm.2.2.2 σ, Aig.evalLit_extend_node hg0 hc])
    (aig_le_refl g) hwf hts hfs (htlen.trans hflen.symm) (by simpa [blastIte] using hcap)
  refine ⟨rz.1, rz.2.1, rz.2.2.1.trans htlen, fun σ vt vf hvt hvf => ⟨rz.2.2.1.trans htlen,
      fun i hi => ?_⟩⟩
  dsimp only [blastIte]; rw [rz.2.2.2 σ i (by omega), hvt.2 i hi, hvf.2 i hi]
  cases g.evalLit σ c <;> simp

theorem getLsbD_add_cin {w : Nat} (va vb : BitVec w) (cin : Bool) (i : Nat) (hi : i < w) :
    (va + vb + (if cin then 1#w else 0#w)).getLsbD i =
      (va.getLsbD i ^^ vb.getLsbD i ^^ BitVec.carry i va vb cin) := by
  have hpow : 0 < 2 ^ i := Nat.two_pow_pos i
  have hmod : (va + vb + (if cin then 1#w else 0#w)).toNat =
      (va.toNat + vb.toNat + cin.toNat) % 2 ^ w := by
    cases cin <;> simp [BitVec.toNat_add, Nat.add_mod_mod, Nat.mod_add_mod]
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hmod, Nat.testBit_mod_two_pow,
    decide_eq_true hi, Bool.true_and, BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hi,
    BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat, BitVec.carry]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  have ha := Nat.mod_lt va.toNat hpow; have hb := Nat.mod_lt vb.toNat hpow
  have hda : va.toNat = va.toNat % 2 ^ i + 2 ^ i * (va.toNat / 2 ^ i) := by
    rw [Nat.mul_comm, Nat.add_comm]; exact (Nat.div_add_mod' _ _).symm
  have hdb : vb.toNat = vb.toNat % 2 ^ i + 2 ^ i * (vb.toNat / 2 ^ i) := by
    rw [Nat.mul_comm, Nat.add_comm]; exact (Nat.div_add_mod' _ _).symm
  have hsplit : va.toNat + vb.toNat + cin.toNat =
      2 ^ i * (va.toNat / 2 ^ i + vb.toNat / 2 ^ i) +
          (va.toNat % 2 ^ i + vb.toNat % 2 ^ i + cin.toNat) := by
    have h1 : va.toNat = va.toNat % 2 ^ i + 2 ^ i * (va.toNat / 2 ^ i) := hda
    have h2 : vb.toNat = vb.toNat % 2 ^ i + 2 ^ i * (vb.toNat / 2 ^ i) := hdb
    rw [Nat.mul_add]; omega
  have hdiv : (va.toNat + vb.toNat + cin.toNat) / 2 ^ i =
      va.toNat / 2 ^ i + vb.toNat / 2 ^ i +
          (va.toNat % 2 ^ i + vb.toNat % 2 ^ i + cin.toNat) / 2 ^ i := by
    rw [hsplit, Nat.mul_add_div hpow]
  rw [hdiv]; have hc : cin.toNat ≤ 1 := by cases cin <;> simp
  let a1 := va.toNat / 2 ^ i; let b1 := vb.toNat / 2 ^ i
  by_cases hge : va.toNat % 2 ^ i + vb.toNat % 2 ^ i + cin.toNat ≥ 2 ^ i
  · have hq1 : (va.toNat % 2 ^ i + vb.toNat % 2 ^ i + cin.toNat) / 2 ^ i = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    simp only [hq1, hge, decide_true]
    have hp1 : (a1 + b1 + 1) % 2 = (a1 % 2 + b1 % 2 + 1) % 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one a1 with ha2 | ha2 <;>
      rcases Nat.mod_two_eq_zero_or_one b1 with hb2 | hb2 <;>
      simp [a1, b1, ha2, hb2, hp1]
  · have hq0 : (va.toNat % 2 ^ i + vb.toNat % 2 ^ i + cin.toNat) / 2 ^ i = 0 :=
    Nat.div_eq_of_lt (by omega)
    simp only [hq0, hge, decide_false, Nat.add_zero]
    have hp0 : (a1 + b1) % 2 = (a1 % 2 + b1 % 2) % 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one a1 with ha2 | ha2 <;>
      rcases Nat.mod_two_eq_zero_or_one b1 with hb2 | hb2 <;>
      simp [a1, b1, ha2, hb2, hp0]

theorem blastAddAux_spec {g : Aig} (hwf : g.Wf) {c : UInt32} (hc : LitBound g c)
    {xs ys : List UInt32} (hxs : SliceBound g xs) (hys : SliceBound g ys) (hlen : xs.length =
        ys.length)
    (hcap : 2 * ((blastAddAux g c xs ys).1.A + 1 +
        (blastAddAux g c xs ys).1.nodes.size) < 4294967296) :
    (blastAddAux g c xs ys).1.Wf ∧ SliceBound (blastAddAux g c xs ys).1 (blastAddAux g c xs ys).2 ∧
    (blastAddAux g c xs ys).2.length = xs.length ∧
    ∀ {w : Nat} (off : Nat),
        off + xs.length = w → ∀ (σ : Nat → Bool) (va vb : BitVec w) (cin : Bool),
      (∀ j < xs.length, g.evalLit σ (xs.getD j 0) = va.getLsbD (off + j)) →
      (∀ j < ys.length, g.evalLit σ (ys.getD j 0) = vb.getLsbD (off + j)) →
      g.evalLit σ c = BitVec.carry off va vb cin → ∀ j < xs.length,
        (blastAddAux g c xs ys).1.evalLit σ ((blastAddAux g c xs ys).2.getD j 0) =
          (va + vb + (if cin then 1#w else 0#w)).getLsbD (off + j) := by
              induction xs generalizing g c ys with
  | nil => cases ys with
    | nil => exact ⟨hwf, fun _ h => by simp [blastAddAux] at h, rfl, fun _ _ _ _ _ _ _ _ _ _ hj =>
      by simp at hj⟩
    | cons _ _ => simp at hlen
  | cons x xs ih => cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen; have hlen' : xs.length = ys.length := by omega
      dsimp only [blastAddAux] at hcap ⊢; have hx := hxs x List.mem_cons_self; have hy :=
        hys y List.mem_cons_self
      let g1 := (mkXor g x y).1; let xy := (mkXor g x y).2; let g2 := (mkXor g1 xy c).1
      let g3 := (mkAnd g2 x y).1; let g4 := (mkAnd g3 xy c).1; let r5 :=
        mkOr g4 (mkAnd g2 x y).2 (mkAnd g3 xy c).2
      have hle_tail := (blastAddAux_bound r5.1 r5.2 xs ys).1; have hle4 :=
        aig_le_trans (mkOr_bound _ _ _).1 hle_tail
      have hle3 := aig_le_trans (mkAnd_bound _ _ _).1 hle4; have hle2 :=
        aig_le_trans (mkAnd_bound _ _ _).1 hle3
      have hle1 := aig_le_trans (mkXor_bound _ _ _).1 hle2
      have r1 :=
        mkXor_spec hwf hx hy (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle1)) hcap)
      have r2 := mkXor_spec r1.2.1 r1.2.2.1 (litBound_extend r1.1 hc)
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle2)) hcap)
      have hle02 := aig_le_trans r1.1 r2.1
      have r3 := mkAnd_spec r2.2.1 (litBound_extend hle02 hx) (litBound_extend hle02 hy)
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle2)) hcap)
      have hle03 := aig_le_trans hle02 r3.1
      have r4 := mkAnd_spec r3.2.1 (litBound_extend (aig_le_trans r2.1 r3.1) r1.2.2.1)
        (litBound_extend hle03 hc) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2
            (aig_size_le hle3)) hcap)
      have hle04 := aig_le_trans hle03 r4.1
      have r5s := mkOr_spec r4.2.1 (litBound_extend r4.1 r3.2.2.1) r4.2.2.1
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle4)) hcap)
      have hle05 := aig_le_trans hle04 r5s.1
      have r6 := ih r5s.2.1 r5s.2.2.1 (sliceBound_extend hle05 (fun l hl =>
        hxs l (List.mem_cons_of_mem x hl)))
        (sliceBound_extend hle05 (fun l hl => hys l (List.mem_cons_of_mem y hl))) hlen' hcap
      refine ⟨r6.1, fun l hl => ?_, by simp [r6.2.2.1],
          fun {w} off hoff σ va vb cin hxa hyb hcin j hj => ?_⟩
      · simp only [List.mem_cons] at hl; rcases hl with rfl | hl
        · exact litBound_extend (aig_le_trans r3.1 (aig_le_trans r4.1
          (aig_le_trans r5s.1 hle_tail))) r2.2.2.1
        · exact r6.2.1 l hl
      · have hlt : off < w := by simp only [List.length_cons] at hoff; omega
        have hx0 : g.evalLit σ x = va.getLsbD off := by simpa using hxa 0 (Nat.zero_lt_succ _)
        have hy0 : g.evalLit σ y = vb.getLsbD off := by simpa using hyb 0 (Nat.zero_lt_succ _)
        cases j with
        | zero =>
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
          have hrest : g2 ≤ (blastAddAux r5.1 r5.2 xs ys).1 :=
            aig_le_trans r3.1 (aig_le_trans r4.1 (aig_le_trans r5s.1 hle_tail))
          rw [Aig.evalLit_extend_node hrest r2.2.2.1, r2.2.2.2 σ, r1.2.2.2 σ,
            Aig.evalLit_extend_node r1.1 hc, hx0, hy0, hcin, ← getLsbD_add_cin va vb cin off hlt,
                Nat.add_zero]
        | succ k =>
          have hk : k < xs.length := by simpa using hj
          have hc_next : r5.1.evalLit σ r5.2 = BitVec.carry (off + 1) va vb cin := by
            rw [r5s.2.2.2 σ, Aig.evalLit_extend_node r4.1 r3.2.2.1, r4.2.2.2 σ, r3.2.2.2 σ,
              Aig.evalLit_extend_node hle02 hx, Aig.evalLit_extend_node hle02 hy,
              Aig.evalLit_extend_node (aig_le_trans r2.1 r3.1) r1.2.2.1,
              Aig.evalLit_extend_node hle03 hc, r1.2.2.2 σ, hx0, hy0, hcin, BitVec.carry_succ]
            cases va.getLsbD off <;> cases vb.getLsbD off <;> cases BitVec.carry off va vb cin <;>
                rfl
          have hsub := r6.2.2.2 (off + 1) (by simp at hoff; omega) σ va vb cin
            (fun m hm => by
              rw [evalLit_extend_slice hle05 σ (fun l hl => hxs l (List.mem_cons_of_mem x hl)) hm]
              simpa [List.getD_eq_getElem?_getD, Nat.add_assoc,
                  Nat.add_comm 1 m] using hxa (m + 1) (Nat.succ_lt_succ hm))
            (fun m hm => by
              rw [evalLit_extend_slice hle05 σ (fun l hl => hys l (List.mem_cons_of_mem y hl)) hm]
              simpa [List.getD_eq_getElem?_getD, Nat.add_assoc,
                  Nat.add_comm 1 m] using hyb (m + 1) (Nat.succ_lt_succ hm))
            hc_next k hk
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at hsub ⊢
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using hsub

theorem sliceDenotes_map_not {g : Aig} {σ : Nat → Bool} {ls : List UInt32} {w : Nat}
    {v : BitVec w} (hs : SliceDenotes g σ ls v) : SliceDenotes g σ (ls.map (· ^^^ 1)) (~~~v) := by
  refine ⟨by simp [hs.1], fun i hi => ?_⟩
  have hlen : i < ls.length := hs.1 ▸ hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen, Option.map_some,
    Option.getD_some, Aig.evalLit_xor_one]
  have hbit := hs.2 i hi; simp only [List.getD_eq_getElem?_getD, hlen, getElem?_pos,
      Option.getD_some] at hbit
  rw [hbit, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]

theorem blastAdd_spec {g : Aig} (hwf : g.Wf) {w : Nat} {xs ys : List UInt32}
    (hxs : SliceBound g xs) (hys : SliceBound g ys) (hxlen : xs.length = w) (hylen : ys.length = w)
    (hcap : 2 * ((blastAdd g xs ys).1.A + 1 + (blastAdd g xs ys).1.nodes.size) < 4294967296) :
    let res := blastAdd g xs ys; res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
      ∀ σ (va vb : BitVec w), SliceDenotes g σ xs va → SliceDenotes g σ ys vb →
        SliceDenotes res.1 σ res.2 (va + vb) := by
  have r := blastAddAux_spec hwf (litBound_zero g) hxs hys (hxlen.trans hylen.symm) hcap
  refine ⟨r.1, r.2.1, r.2.2.1.trans hxlen, fun σ va vb hva hvb => ⟨r.2.2.1.trans hxlen, fun j hj =>
    ?_⟩⟩
  simpa [blastAdd] using r.2.2.2 0 (by omega) σ va vb false
    (fun m hm => by simpa using hva.2 m (by omega)) (fun m hm => by simpa using hvb.2 m (by
      omega)) (by simp) j (by omega)

theorem blastSub_spec {g : Aig} (hwf : g.Wf) {w : Nat} {xs ys : List UInt32}
    (hxs : SliceBound g xs) (hys : SliceBound g ys) (hxlen : xs.length = w) (hylen : ys.length = w)
    (hcap : 2 * ((blastSub g xs ys).1.A + 1 + (blastSub g xs ys).1.nodes.size) < 4294967296) :
    let res := blastSub g xs ys; res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
      ∀ σ (va vb : BitVec w), SliceDenotes g σ xs va → SliceDenotes g σ ys vb →
        SliceDenotes res.1 σ res.2 (va - vb) := by
  have hnotB : SliceBound g (ys.map (· ^^^ 1)) := by
    intro l hl; simp only [List.mem_map] at hl; rcases hl with ⟨y, hy, rfl⟩
    exact litBound_xor_one (hys y hy)
  have r := blastAddAux_spec hwf (litBound_one g) hxs hnotB (by simp [hxlen, hylen]) (by
    simpa [blastSub] using hcap)
  refine ⟨r.1, r.2.1, r.2.2.1.trans hxlen, fun σ va vb hva hvb => ⟨r.2.2.1.trans hxlen, fun j hj =>
    ?_⟩⟩
  have hnv := sliceDenotes_map_not hvb
  have h := r.2.2.2 0 (by omega) σ va (~~~vb) true
    (fun m hm => by simpa using hva.2 m (by omega)) (fun m hm => by simpa using hnv.2 m (by
      simp at hm; omega))
    (by simp) j (by omega)
  have hsub : va + ~~~vb + 1#w = va - vb := by rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add,
      BitVec.add_assoc]
  simpa [blastSub, hsub] using h

theorem blastCarryAux_spec {g : Aig} (hwf : g.Wf) {c : UInt32} (hc : LitBound g c)
    {xs ys : List UInt32} (hxs : SliceBound g xs) (hys : SliceBound g ys) (hlen : xs.length =
        ys.length)
    (hcap : 2 * ((blastCarryAux g c xs ys).1.A + 1 +
        (blastCarryAux g c xs ys).1.nodes.size) < 4294967296) :
    (blastCarryAux g c xs ys).1.Wf ∧ LitBound (blastCarryAux g c xs ys).1
        (blastCarryAux g c xs ys).2 ∧
    ∀ {w : Nat} (off : Nat),
        off + xs.length = w → ∀ (σ : Nat → Bool) (va vb : BitVec w) (cin : Bool),
      (∀ j < xs.length, g.evalLit σ (xs.getD j 0) = va.getLsbD (off + j)) →
      (∀ j < ys.length, g.evalLit σ (ys.getD j 0) = vb.getLsbD (off + j)) →
      g.evalLit σ c = BitVec.carry off va vb cin →
      (blastCarryAux g c xs ys).1.evalLit σ (blastCarryAux g c xs ys).2 =
          BitVec.carry w va vb cin := by
  induction xs generalizing g c ys with
  | nil => cases ys with
    | nil => refine ⟨hwf, hc, fun {w} off hoff σ va vb cin _ _ hcin => ?_⟩
             have : off = w := by simp at hoff; omega
             subst this; simpa [blastCarryAux] using hcin
    | cons _ _ => simp at hlen
  | cons x xs ih => cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen; have hlen' : xs.length = ys.length := by omega
      dsimp only [blastCarryAux] at hcap ⊢; have hx := hxs x List.mem_cons_self; have hy :=
        hys y List.mem_cons_self
      let g1 := (mkXor g x y).1; let xy := (mkXor g x y).2; let g2 := (mkAnd g1 x y).1
      let g3 := (mkAnd g2 xy c).1; let r4 := mkOr g3 (mkAnd g1 x y).2 (mkAnd g2 xy c).2
      have hle_tail := (blastCarryAux_bound r4.1 r4.2 xs ys).1
      have hle3 := aig_le_trans (mkOr_bound _ _ _).1 hle_tail
      have hle2 := aig_le_trans (mkAnd_bound _ _ _).1 hle3; have hle1 :=
        aig_le_trans (mkAnd_bound _ _ _).1 hle2
      have r1 :=
        mkXor_spec hwf hx hy (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle1)) hcap)
      have r2 := mkAnd_spec r1.2.1 (litBound_extend r1.1 hx) (litBound_extend r1.1 hy)
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle1)) hcap)
      have hle02 := aig_le_trans r1.1 r2.1
      have r3 := mkAnd_spec r2.2.1 (litBound_extend r2.1 r1.2.2.1) (litBound_extend hle02 hc)
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle2)) hcap)
      have r4s := mkOr_spec r3.2.1 (litBound_extend r3.1 r2.2.2.1) r3.2.2.1
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle3)) hcap)
      have hle04 := aig_le_trans hle02 (aig_le_trans r3.1 r4s.1)
      have r5 := ih r4s.2.1 r4s.2.2.1 (sliceBound_extend hle04 (fun l hl =>
        hxs l (List.mem_cons_of_mem x hl)))
        (sliceBound_extend hle04 (fun l hl => hys l (List.mem_cons_of_mem y hl))) hlen' hcap
      refine ⟨r5.1, r5.2.1, fun off hoff σ va vb cin hxa hyb hcin => ?_⟩
      have hx0 : g.evalLit σ x = va.getLsbD off := by simpa using hxa 0 (Nat.zero_lt_succ _)
      have hy0 : g.evalLit σ y = vb.getLsbD off := by simpa using hyb 0 (Nat.zero_lt_succ _)
      have hc_next : r4.1.evalLit σ r4.2 = BitVec.carry (off + 1) va vb cin := by
        rw [r4s.2.2.2 σ, Aig.evalLit_extend_node r3.1 r2.2.2.1, r3.2.2.2 σ, r2.2.2.2 σ,
          Aig.evalLit_extend_node r1.1 hx, Aig.evalLit_extend_node r1.1 hy,
          Aig.evalLit_extend_node r2.1 r1.2.2.1, Aig.evalLit_extend_node hle02 hc, r1.2.2.2 σ,
          hx0, hy0, hcin, BitVec.carry_succ]
        cases va.getLsbD off <;> cases vb.getLsbD off <;> cases BitVec.carry off va vb cin <;> rfl
      exact r5.2.2 (off + 1) (by simp at hoff; omega) σ va vb cin
        (fun m hm => by
          rw [evalLit_extend_slice hle04 σ (fun l hl => hxs l (List.mem_cons_of_mem x hl)) hm]
          simpa [List.getD_eq_getElem?_getD, Nat.add_assoc,
              Nat.add_comm 1 m] using hxa (m + 1) (Nat.succ_lt_succ hm))
        (fun m hm => by
          rw [evalLit_extend_slice hle04 σ (fun l hl => hys l (List.mem_cons_of_mem y hl)) hm]
          simpa [List.getD_eq_getElem?_getD, Nat.add_assoc,
              Nat.add_comm 1 m] using hyb (m + 1) (Nat.succ_lt_succ hm))
        hc_next

theorem blastUlt_spec {g : Aig} (hwf : g.Wf) {w : Nat} {xs ys : List UInt32}
    (hxs : SliceBound g xs) (hys : SliceBound g ys) (hxlen : xs.length = w) (hylen : ys.length = w)
    (hcap : 2 * ((blastUlt g xs ys).1.A + 1 + (blastUlt g xs ys).1.nodes.size) < 4294967296) :
    let res := blastUlt g xs ys; res.1.Wf ∧ LitBound res.1 res.2 ∧
      ∀ σ (va vb : BitVec w), SliceDenotes g σ xs va → SliceDenotes g σ ys vb →
        res.1.evalLit σ res.2 = BitVec.ult va vb := by
  have hnotB : SliceBound g (ys.map (· ^^^ 1)) := by
    intro l hl; simp only [List.mem_map] at hl; rcases hl with ⟨y, hy, rfl⟩
    exact litBound_xor_one (hys y hy)
  have r := blastCarryAux_spec hwf (litBound_one g) hxs hnotB (by simp [hxlen, hylen]) (by
    simpa [blastUlt] using hcap)
  refine ⟨r.1, litBound_xor_one r.2.1, fun σ va vb hva hvb => ?_⟩
  have hnv := sliceDenotes_map_not hvb
  have hc := r.2.2 0 (by omega) σ va (~~~vb) true
    (fun m hm => by simpa using hva.2 m (by omega)) (fun m hm => by simpa using hnv.2 m (by
      simp at hm; omega)) (by simp)
  simp only [blastUlt, Aig.evalLit_xor_one, hc, BitVec.ult_eq_not_carry]

theorem blastEqAux_spec {g : Aig} (hwf : g.Wf) {acc : UInt32} (hacc : LitBound g acc)
    {xs ys : List UInt32} (hxs : SliceBound g xs) (hys : SliceBound g ys) (hlen : xs.length =
        ys.length)
    (hcap : 2 * ((blastEqAux g acc xs ys).1.A + 1 +
        (blastEqAux g acc xs ys).1.nodes.size) < 4294967296) :
    (blastEqAux g acc xs ys).1.Wf ∧ LitBound (blastEqAux g acc xs ys).1 (blastEqAux g acc xs ys).2 ∧
    ∀ {w : Nat} (off : Nat), off + xs.length = w → ∀ (σ : Nat → Bool) (va vb : BitVec w),
      (∀ j < xs.length, g.evalLit σ (xs.getD j 0) = va.getLsbD (off + j)) →
      (∀ j < ys.length, g.evalLit σ (ys.getD j 0) = vb.getLsbD (off + j)) →
      (blastEqAux g acc xs ys).1.evalLit σ (blastEqAux g acc xs ys).2 =
        (g.evalLit σ acc && decide (∀ j < xs.length,
            va.getLsbD (off + j) = vb.getLsbD (off + j))) := by
  induction xs generalizing g acc ys with
  | nil => cases ys with
    | nil => exact ⟨hwf, hacc, fun off hoff σ va vb _ _ => by simp [blastEqAux]⟩
    | cons _ _ => simp at hlen
  | cons x xs ih => cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen; have hlen' : xs.length = ys.length := by omega
      dsimp only [blastEqAux] at hcap ⊢; have hx := hxs x List.mem_cons_self; have hy :=
        hys y List.mem_cons_self
      let rx := mkXor g x y; let ra := mkAnd rx.1 acc (rx.2 ^^^ 1)
      have hle_tail := (blastEqAux_bound ra.1 ra.2 xs ys).1
      have hle_a := aig_le_trans (mkAnd_bound rx.1 acc (rx.2 ^^^ 1)).1 hle_tail
      have r1 :=
        mkXor_spec hwf hx hy (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_a)) hcap)
      have r2 := mkAnd_spec r1.2.1 (litBound_extend r1.1 hacc) (litBound_xor_one r1.2.2.1)
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_a)) hcap)
      have hle02 := aig_le_trans r1.1 r2.1
      have r3 := ih r2.2.1 r2.2.2.1 (sliceBound_extend hle02 (fun l hl =>
        hxs l (List.mem_cons_of_mem x hl)))
        (sliceBound_extend hle02 (fun l hl => hys l (List.mem_cons_of_mem y hl))) hlen' hcap
      refine ⟨r3.1, r3.2.1, fun off hoff σ va vb hxa hyb => ?_⟩
      have hrec := r3.2.2 (off + 1) (by simp at hoff; omega) σ va vb
        (fun m hm => by
          rw [evalLit_extend_slice hle02 σ (fun l hl => hxs l (List.mem_cons_of_mem x hl)) hm]
          simpa [List.getD_eq_getElem?_getD, Nat.add_assoc,
              Nat.add_comm 1 m] using hxa (m + 1) (Nat.succ_lt_succ hm))
        (fun m hm => by
          rw [evalLit_extend_slice hle02 σ (fun l hl => hys l (List.mem_cons_of_mem y hl)) hm]
          simpa [List.getD_eq_getElem?_getD, Nat.add_assoc,
              Nat.add_comm 1 m] using hyb (m + 1) (Nat.succ_lt_succ hm))
      rw [hrec, r2.2.2.2 σ, Aig.evalLit_extend_node r1.1 hacc, Aig.evalLit_xor_one, r1.2.2.2 σ]
      have hx0 : g.evalLit σ x = va.getLsbD off := by simpa using hxa 0 (Nat.zero_lt_succ _)
      have hy0 : g.evalLit σ y = vb.getLsbD off := by simpa using hyb 0 (Nat.zero_lt_succ _)
      rw [hx0, hy0]
      have hdec : decide (∀ j < xs.length + 1, va.getLsbD (off + j) = vb.getLsbD (off + j)) =
          ((!(va.getLsbD off ^^ vb.getLsbD off)) &&
            decide (∀ j < xs.length, va.getLsbD (off + 1 + j) = vb.getLsbD (off + 1 + j))) := by
        cases ha : va.getLsbD off <;> cases hb : vb.getLsbD off
        · by_cases ht : ∀ j < xs.length, va.getLsbD (off + 1 + j) = vb.getLsbD (off + 1 + j)
          · have hall : ∀ j < xs.length + 1, va.getLsbD (off + j) = vb.getLsbD (off + j) :=
                fun j hj => by
              cases j with
              | zero => simp [ha, hb]
              | succ k => simpa [Nat.add_assoc, Nat.add_comm 1 k] using ht k (by omega)
            rw [decide_eq_true ht, decide_eq_true hall]; simp
          · have hne : ¬ (∀ j < xs.length + 1, va.getLsbD (off + j) = vb.getLsbD (off + j)) :=
              fun h =>
                ht fun k hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h (k + 1) (by omega)
            simp [ht, hne]
        · have hne : ¬ (∀ j < xs.length + 1, va.getLsbD (off + j) = vb.getLsbD (off + j)) :=
            fun h => by
              have := h 0 (Nat.zero_lt_succ _); simp [ha, hb] at this
          simp [hne]
        · have hne : ¬ (∀ j < xs.length + 1, va.getLsbD (off + j) = vb.getLsbD (off + j)) :=
            fun h => by
              have := h 0 (Nat.zero_lt_succ _); simp [ha, hb] at this
          simp [hne]
        · by_cases ht : ∀ j < xs.length, va.getLsbD (off + 1 + j) = vb.getLsbD (off + 1 + j)
          · have hall : ∀ j < xs.length + 1, va.getLsbD (off + j) = vb.getLsbD (off + j) :=
                fun j hj => by
              cases j with
              | zero => simp [ha, hb]
              | succ k => simpa [Nat.add_assoc, Nat.add_comm 1 k] using ht k (by omega)
            rw [decide_eq_true ht, decide_eq_true hall]; simp
          · have hne : ¬ (∀ j < xs.length + 1, va.getLsbD (off + j) = vb.getLsbD (off + j)) :=
              fun h =>
                ht fun k hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h (k + 1) (by omega)
            simp [ht, hne]
      rw [List.length_cons, hdec, Bool.and_assoc]

theorem blastEq_spec {g : Aig} (hwf : g.Wf) {w : Nat} {xs ys : List UInt32}
    (hxs : SliceBound g xs) (hys : SliceBound g ys) (hxlen : xs.length = w) (hylen : ys.length = w)
    (hcap : 2 * ((blastEq g xs ys).1.A + 1 + (blastEq g xs ys).1.nodes.size) < 4294967296) :
    let res := blastEq g xs ys; res.1.Wf ∧ LitBound res.1 res.2 ∧
      ∀ σ (va vb : BitVec w), SliceDenotes g σ xs va → SliceDenotes g σ ys vb →
        res.1.evalLit σ res.2 = (va == vb) := by
  have r := blastEqAux_spec hwf (litBound_one g) hxs hys (hxlen.trans hylen.symm)
    (by simpa [blastEq] using hcap)
  refine ⟨r.1, r.2.1, fun σ va vb hva hvb => ?_⟩
  have h := r.2.2 0 (by omega) σ va vb (fun m hm => by simpa using hva.2 m (by omega)) (fun m hm =>
    by simpa using hvb.2 m (by omega))
  rw [Aig.evalLit_one, Bool.true_and] at h; dsimp only [blastEq] at ⊢; rw [h]
  by_cases heq : va = vb
  · subst heq; simp
  · have hne : ¬ (∀ j < xs.length, va.getLsbD (0 + j) = vb.getLsbD (0 + j)) := fun hall =>
      heq (BitVec.eq_of_getLsbD_eq fun i hi => by simpa using hall i (by omega))
    have hdec : decide (∀ j < xs.length, va.getLsbD (0 + j) = vb.getLsbD (0 + j)) = false :=
      decide_eq_false hne
    rw [hdec]; simp [heq]

theorem blastPProd_spec {w s : Nat} (hs : s < w) {g : Aig} (hwf : g.Wf)
    {xs : List UInt32} {bit : UInt32} (hxs : SliceBound g xs) (hbit : LitBound g bit)
        (hxlen : xs.length = w)
    (hcap : 2 * ((blastPProd w s g xs bit).1.A + 1 +
        (blastPProd w s g xs bit).1.nodes.size) < 4294967296) :
    let res := blastPProd w s g xs bit; res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
      ∀ σ (va : BitVec w), SliceDenotes g σ xs va →
        SliceDenotes res.1 σ res.2 (if g.evalLit σ bit then va <<< s else 0) := by
  dsimp only [blastPProd] at hcap ⊢
  have hxsTake : SliceBound g (xs.take (w - s)) := fun l hl => hxs l (List.mem_of_mem_take hl)
  have htlen : (xs.take (w - s)).length = w - s := by simp [hxlen]
  have rm : ∀ {g0 : Aig}, g0.Wf → ∀ {ls : List UInt32} {bt : UInt32},
      SliceBound g0 ls → LitBound g0 bt →
      2 * ((blastMap (fun g1 x => mkAnd g1 x bt) g0 ls).1.A + 1 +
        (blastMap (fun g1 x => mkAnd g1 x bt) g0 ls).1.nodes.size) < 4294967296 →
      (blastMap (fun g1 x => mkAnd g1 x bt) g0 ls).1.Wf ∧
        SliceBound (blastMap (fun g1 x => mkAnd g1 x bt) g0 ls).1
          (blastMap (fun g1 x => mkAnd g1 x bt) g0 ls).2 ∧
        (blastMap (fun g1 x => mkAnd g1 x bt) g0 ls).2.length = ls.length ∧
        ∀ σ i, i < ls.length → (blastMap (fun g1 x => mkAnd g1 x bt) g0 ls).1.evalLit σ
          ((blastMap (fun g1 x => mkAnd g1 x bt) g0 ls).2.getD i 0) =
            (g0.evalLit σ (ls.getD i 0) && g0.evalLit σ bt) := by
    intro g0 hwf0 ls bt hls hbt hc0; induction ls generalizing g0 with
    | nil => exact ⟨hwf0, fun _ h => by simp [blastMap] at h, rfl, fun _ _ h => by simp at h⟩
    | cons x ls' ihl =>
      have ht := (blastMap_bound (fun g1 x => mkAnd g1 x bt) 1 (fun g1 x =>
        mkAnd_bound g1 x bt) (mkAnd g0 x bt).1 ls').1
      have r1 := mkAnd_spec hwf0 (hls x List.mem_cons_self) hbt
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le (aig_le_trans
            (mkAnd_bound g0 x bt).1 ht)))
          (by simpa [blastMap] using hc0))
      have r2 := ihl r1.2.1 (sliceBound_extend r1.1 (fun l hl => hls l (List.mem_cons_of_mem x hl)))
        (litBound_extend r1.1 hbt) (by simpa [blastMap] using hc0)
      refine ⟨r2.1, fun l hl => ?_, by simp [blastMap, r2.2.2.1], fun σ i hi => ?_⟩
      · simp only [blastMap, List.mem_cons] at hl; rcases hl with rfl | hl
        · exact litBound_extend ht r1.2.2.1
        · exact r2.2.1 l hl
      · cases i with
        | zero => simp only [blastMap, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          Option.getD_some]
                  rw [Aig.evalLit_extend_node ht r1.2.2.1, r1.2.2.2 σ]
        | succ j =>
          have hj : j < ls'.length := by simpa using hi
          simp only [blastMap, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
          rw [show ls'[j]?.getD 0 = ls'.getD j 0 from rfl,
            show (blastMap (fun g1 x => mkAnd g1 x bt) (mkAnd g0 x bt).1 ls').snd[j]?.getD 0 =
              (blastMap (fun g1 x => mkAnd g1 x bt) (mkAnd g0 x bt).1 ls').snd.getD j 0 from rfl,
            r2.2.2.2 σ j hj, evalLit_extend_slice r1.1 σ (fun l hl =>
              hls l (List.mem_cons_of_mem x hl)) hj,
            Aig.evalLit_extend_node r1.1 hbt]
  have r := rm hwf hxsTake hbit hcap; have hmin : min s w = s := Nat.min_eq_left (Nat.le_of_lt hs)
  refine ⟨r.1, fun l hl => ?_, by simp [hmin, r.2.2.1, htlen]; omega, fun σ va hva =>
    ⟨by simp [hmin, r.2.2.1, htlen]; omega, fun i hi => ?_⟩⟩
  · simp only [List.mem_append, List.mem_replicate] at hl; rcases hl with ⟨_, rfl⟩ | hl
    · exact litBound_zero _
    · exact r.2.1 l hl
  · rw [getD_append, List.length_replicate, hmin]
    by_cases his : i < s
    · simp only [his, ↓reduceIte, getD_replicate, Aig.evalLit_zero];
      cases g.evalLit σ bit <;> simp [hi, his]
    · simp only [his, ↓reduceIte]; rw [r.2.2.2 σ (i - s) (by rw [htlen]; omega), getD_take]
      simp only [show i - s < w - s by omega, ↓reduceIte, hva.2 (i - s) (by omega)]
      cases g.evalLit σ bit <;> simp [BitVec.getLsbD_shiftLeft, decide_eq_true hi,
          decide_eq_false his]

theorem blastMulAux_le {w : Nat} (xs ys : List UInt32) (s : Nat) (g : Aig) :
    g ≤ (blastMulAux w xs ys s g).1 := by
  induction s generalizing g with
  | zero => exact (blastPProd_bound w 0 g xs (ys.getD 0 0)).1
  | succ s ih =>
    dsimp only [blastMulAux]
    exact aig_le_trans (ih g) (aig_le_trans (blastPProd_bound w (s + 1) _ xs _).1
        (blastAddAux_bound _ 0 _ _).1)

theorem blastMul_spec {w : Nat} {g : Aig} (hwf : g.Wf) {xs ys : List UInt32}
    (hxs : SliceBound g xs) (hys : SliceBound g ys) (hxlen : xs.length = w) (hylen : ys.length = w)
    (hcap : 2 * ((blastMul w g xs ys).1.A + 1 + (blastMul w g xs ys).1.nodes.size) < 4294967296) :
    let res := blastMul w g xs ys; res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
      ∀ σ (va vb : BitVec w), SliceDenotes g σ xs va → SliceDenotes g σ ys vb →
        SliceDenotes res.1 σ res.2 (va * vb) := by
  have haux : ∀ (s : Nat), s < w → ∀ {g0 : Aig}, g0.Wf → SliceBound g0 xs → SliceBound g0 ys →
      2 * ((blastMulAux w xs ys s g0).1.A + 1 +
        (blastMulAux w xs ys s g0).1.nodes.size) < 4294967296 →
      (blastMulAux w xs ys s g0).1.Wf ∧ SliceBound (blastMulAux w xs ys s g0).1
        (blastMulAux w xs ys s g0).2 ∧
      (blastMulAux w xs ys s g0).2.length = w ∧ ∀ σ (va vb : BitVec w),
        SliceDenotes g0 σ xs va → SliceDenotes g0 σ ys vb →
        SliceDenotes (blastMulAux w xs ys s g0).1 σ (blastMulAux w xs ys s g0).2
          (va.mulRec vb s) := by
    intro s; induction s with
    | zero =>
      intro hs g0 hwf0 hxs0 hys0 hc0; dsimp only [blastMulAux] at hc0 ⊢
      have r := blastPProd_spec hs hwf0 hxs0 (hys0 _ (getD_mem (by omega))) hxlen hc0
      refine ⟨r.1, r.2.1, r.2.2.1, fun σ va vb hva hvb => ?_⟩
      have hd := r.2.2.2 σ va hva; rw [hvb.2 0 (by omega)] at hd
      refine ⟨hd.1, fun j hj => ?_⟩; rw [hd.2 j hj, BitVec.mulRec_zero_eq]
      cases vb.getLsbD 0 <;> simp [BitVec.shiftLeft_zero]
    | succ s ih =>
      intro hs g0 hwf0 hxs0 hys0 hc0; dsimp only [blastMulAux] at hc0 ⊢
      have hle_pp :=
        (blastPProd_bound w (s + 1) (blastMulAux w xs ys s g0).1 xs (ys.getD (s + 1) 0)).1
      have hle_add := (blastAddAux_bound (blastPProd w (s + 1) (blastMulAux w xs ys s g0).1 xs
        (ys.getD (s + 1) 0)).1 0 (blastMulAux w xs ys s g0).2
        (blastPProd w (s + 1) (blastMulAux w xs ys s g0).1 xs (ys.getD (s + 1) 0)).2).1
      have rAcc := ih (by omega) hwf0 hxs0 hys0
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le (aig_le_trans hle_pp hle_add))) hc0)
      have hle01 := @blastMulAux_le w xs ys s g0
      have hm1 : ys.getD (s + 1) 0 ∈ ys := getD_mem (by omega)
      have rPP :=
        blastPProd_spec hs rAcc.1 (sliceBound_extend hle01 hxs0) (litBound_extend hle01
        (hys0 _ hm1))
        hxlen (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_add)) hc0)
      have rAdd :=
        blastAdd_spec rPP.1 (sliceBound_extend hle_pp rAcc.2.1) rPP.2.1 rAcc.2.2.1 rPP.2.2.1 hc0
      refine ⟨rAdd.1, rAdd.2.1, rAdd.2.2.1, fun σ va vb hva hvb => ?_⟩
      have hacc := (rAcc.2.2.2 σ va vb hva hvb).extend hle_pp rAcc.2.1
      have hpp := rPP.2.2.2 σ va (hva.extend hle01 hxs0)
      rw [Aig.evalLit_extend_node hle01 (hys0 _ hm1), hvb.2 (s + 1) (by omega)] at hpp
      have hsum :=
        rAdd.2.2.2 σ (va.mulRec vb s) (if vb.getLsbD (s + 1) then va <<< (s + 1) else 0) hacc hpp
      rw [← BitVec.mulRec_succ_eq va vb s] at hsum; exact hsum
  cases w with
  | zero => exact ⟨hwf, fun _ h => by simp [blastMul] at h, rfl, fun _ _ _ _ _ => ⟨rfl, fun _ h =>
    by omega⟩⟩
  | succ w' =>
    have r := haux w' (Nat.lt_succ_self w') hwf hxs hys (by simpa [blastMul] using hcap)
    refine ⟨r.1, r.2.1, r.2.2.1, fun σ va vb hva hvb => ?_⟩
    have hm := r.2.2.2 σ va vb hva hvb
    have hmul : va * vb = va.mulRec vb w' := by
      apply BitVec.eq_of_getLsbD_eq; intro j _; rw [BitVec.getLsbD_mul]
      have hrec := BitVec.mulRec_succ_eq va vb w'
      have hge : vb.getLsbD (w' + 1) = false := BitVec.getLsbD_of_ge vb _ (by omega)
      simp only [hge, Bool.false_eq_true, ↓reduceIte] at hrec; rw [hrec]; simp
    simpa [blastMul, ← hmul] using hm

theorem blastShiftConcat_spec {w : Nat} {g : Aig} {xs : List UInt32} {bit : UInt32}
    (hxs : SliceBound g xs) (hbit : LitBound g bit) (hxlen : xs.length = w) :
    SliceBound g (blastShiftConcat w xs bit) ∧ (blastShiftConcat w xs bit).length = w ∧
      ∀ σ (v : BitVec w) (b : Bool), SliceDenotes g σ xs v → g.evalLit σ bit = b →
        SliceDenotes g σ (blastShiftConcat w xs bit) (v.shiftConcat b) := by
  cases w with
  | zero => exact ⟨fun _ h => by simp [blastShiftConcat] at h, by simp [blastShiftConcat],
                   fun _ _ _ _ _ => ⟨by simp [blastShiftConcat], fun _ h => by omega⟩⟩
  | succ w' =>
    have hlen : (blastShiftConcat (w' + 1) xs bit).length = w' + 1 := by simp [blastShiftConcat,
        hxlen]
    refine ⟨fun l hl => ?_, hlen, fun σ v b hv hb => ⟨hlen, fun i hi => ?_⟩⟩
    · simp only [blastShiftConcat, beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      List.mem_cons] at hl
      rcases hl with rfl | hl; exact hbit; exact hxs l (List.mem_of_mem_take hl)
    · simp only [blastShiftConcat, beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      cases i with
      | zero => simp [hb]
      | succ j =>
        rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD,
            getD_take]
        simp only [show j < w' by omega, ↓reduceIte, hv.2 j (by omega), BitVec.getLsbD_shiftConcat]
        simp [hi]

theorem blastDivStep_spec {w : Nat} {g : Aig} (hwf : g.Wf) {n d q r : List UInt32}
    (hn : SliceBound g n) (hd : SliceBound g d) (hq : SliceBound g q) (hr : SliceBound g r)
    (hnlen : n.length = w) (hdlen : d.length = w) (hqlen : q.length = w) (hrlen : r.length = w)
        (wn : Nat)
    (hcap : 2 * ((blastDivStep w g n d q r wn).1.A + 1 +
        (blastDivStep w g n d q r wn).1.nodes.size) < 4294967296) :
    let res := blastDivStep w g n d q r wn
    res.1.Wf ∧ SliceBound res.1 res.2.1 ∧ SliceBound res.1 res.2.2 ∧ res.2.1.length = w ∧
        res.2.2.length = w ∧
      ∀ σ (vn vd vq vr : BitVec w) (wr : Nat),
        SliceDenotes g σ n vn → SliceDenotes g σ d vd → SliceDenotes g σ q vq →
          SliceDenotes g σ r vr →
        let st := BitVec.divSubtractShift { n := vn, d := vd }
          { wn := wn + 1, wr := wr, q := vq, r := vr }
        SliceDenotes res.1 σ res.2.1 st.q ∧ SliceDenotes res.1 σ res.2.2 st.r := by
  dsimp only [blastDivStep] at hcap ⊢
  let nBit := n.getD wn 0; let r' := blastShiftConcat w r nBit
  let qPos := blastShiftConcat w q 0; let qNeg := blastShiftConcat w q 1
  let rSub := blastSub g r' d; let rUlt := blastUlt rSub.1 r' d
  let rNextQ := blastIte rUlt.1 rUlt.2 qPos qNeg; let rNextR := blastIte rNextQ.1 rUlt.2 r' rSub.2
  have hle_ult := (blastCarryAux_bound rSub.1 1 r' (d.map (· ^^^ 1))).1
  have hle_nq := (blastIte_bound rUlt.1 rUlt.2 qPos qNeg).1
  have hle_nr := (blastIte_bound rNextQ.1 rUlt.2 r' rSub.2).1
  have sr' := blastShiftConcat_spec hr (sliceBound_getD hn wn) hrlen
  have sqP := blastShiftConcat_spec hq (litBound_zero g) hqlen; have sqN :=
    blastShiftConcat_spec hq (litBound_one g) hqlen
  have sSub := blastSub_spec hwf sr'.1 hd sr'.2.1 hdlen
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le (aig_le_trans hle_ult
        (aig_le_trans hle_nq hle_nr)))) hcap)
  have hle1 := (blastAddAux_bound g 1 r' (d.map (· ^^^ 1))).1
  have sUlt :=
    blastUlt_spec sSub.1 (sliceBound_extend hle1 sr'.1) (sliceBound_extend hle1 hd) sr'.2.1 hdlen
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le (aig_le_trans hle_nq hle_nr))) hcap)
  have hle2 := aig_le_trans hle1 hle_ult
  have sNQ :=
    blastIte_spec sUlt.1 sUlt.2.1 (sliceBound_extend hle2 sqP.1) (sliceBound_extend hle2 sqN.1)
    sqP.2.1 sqN.2.1 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_nr)) hcap)
  have hle3 := aig_le_trans hle2 hle_nq
  have sNR := blastIte_spec sNQ.1 (litBound_extend hle_nq sUlt.2.1) (sliceBound_extend hle3 sr'.1)
    (sliceBound_extend (aig_le_trans hle_ult hle_nq) sSub.2.1) sr'.2.1 sSub.2.2.1 hcap
  refine ⟨sNR.1, sliceBound_extend hle_nr sNQ.2.1, sNR.2.1, sNQ.2.2.1, sNR.2.2.1,
    fun σ vn vd vq vr wr hvn hvd hvq hvr => ?_⟩
  have hnBit : g.evalLit σ nBit = vn.getLsbD wn := by
    by_cases hwn : wn < w; · exact hvn.2 wn hwn
    · dsimp only [nBit]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
      Option.getD_none,
        Aig.evalLit_zero, BitVec.getLsbD_of_ge vn wn (by omega)]
  have hdr' := sr'.2.2 σ vr (vn.getLsbD wn) hvr hnBit
  have hdSub := sSub.2.2.2 σ (vr.shiftConcat (vn.getLsbD wn)) vd hdr' hvd
  have hdUlt :=
    sUlt.2.2 σ (vr.shiftConcat (vn.getLsbD wn)) vd (hdr'.extend hle1 sr'.1) (hvd.extend hle1 hd)
  have hdNQ := sNQ.2.2.2 σ (vq.shiftConcat false) (vq.shiftConcat true)
    ((sqP.2.2 σ vq false hvq (Aig.evalLit_zero g σ)).extend hle2 sqP.1)
    ((sqN.2.2 σ vq true hvq (Aig.evalLit_one g σ)).extend hle2 sqN.1)
  have hdNR := sNR.2.2.2 σ (vr.shiftConcat (vn.getLsbD wn)) (vr.shiftConcat (vn.getLsbD wn) - vd)
    (hdr'.extend hle3 sr'.1) (hdSub.extend (aig_le_trans hle_ult hle_nq) sSub.2.1)
  rw [hdUlt] at hdNQ; rw [Aig.evalLit_extend_node hle_nq sUlt.2.1, hdUlt] at hdNR
  have hQ := hdNQ.extend hle_nr sNQ.2.1
  have hlt_iff : (vr.shiftConcat (vn.getLsbD wn)).ult vd =
      decide (vr.shiftConcat (vn.getLsbD wn) < vd) := by
    simp [BitVec.ult, BitVec.lt_def]
  simp only [BitVec.divSubtractShift, Nat.add_sub_cancel]; split
  · next h => simp only [hlt_iff, h, decide_true, ↓reduceIte] at hQ hdNR; exact ⟨hQ, hdNR⟩
  · next h =>
    simp only [hlt_iff, h, decide_false, Bool.false_eq_true, ↓reduceIte] at hQ hdNR
    exact ⟨hQ, hdNR⟩

theorem blastDivRec_le (w : Nat) (n d : List UInt32) (m wn : Nat) (g : Aig) (q r : List UInt32) :
    g ≤ (blastDivRec w n d m wn g q r).1 := by
  induction m generalizing wn g q r with
  | zero => exact aig_le_refl g
  | succ m ih => exact aig_le_trans (blastDivStep_bound w g n d q r (wn - 1)).1 (ih _ _ _ _)

theorem blastDivMod_spec (isMod : Bool) {w : Nat} {g : Aig} (hwf : g.Wf) {n d : List UInt32}
    (hn : SliceBound g n) (hd : SliceBound g d) (hnlen : n.length = w) (hdlen : d.length = w)
    (hcap : 2 * ((blastDivMod isMod w g n d).1.A + 1 +
        (blastDivMod isMod w g n d).1.nodes.size) < 4294967296) :
    let res := blastDivMod isMod w g n d; res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
      ∀ σ (vn vd : BitVec w), SliceDenotes g σ n vn → SliceDenotes g σ d vd →
        SliceDenotes res.1 σ res.2 (if isMod then vn % vd else vn / vd) := by
  have hzD : ∀ (g0 : Aig) σ, SliceDenotes g0 σ (List.replicate w 0) 0#w := fun g0 σ =>
    ⟨by simp, fun i hi => by simp [hi, Aig.evalLit_zero]⟩
  have hzB : ∀ (g0 : Aig), SliceBound g0 (List.replicate w 0) := fun g0 l hl => by
    simp only [List.mem_replicate] at hl; rcases hl with ⟨_, rfl⟩; exact litBound_zero g0
  have hrec : ∀ m wn {g0 : Aig} {q r : List UInt32}, g0.Wf → SliceBound g0 n → SliceBound g0 d →
      SliceBound g0 q → SliceBound g0 r → q.length = w → r.length = w → m ≤ wn →
      2 * ((blastDivRec w n d m wn g0 q r).1.A + 1 +
        (blastDivRec w n d m wn g0 q r).1.nodes.size) < 4294967296 →
      (blastDivRec w n d m wn g0 q r).1.Wf ∧ SliceBound (blastDivRec w n d m wn g0 q r).1
        (blastDivRec w n d m wn g0 q r).2.1 ∧
      SliceBound (blastDivRec w n d m wn g0 q r).1 (blastDivRec w n d m wn g0 q r).2.2 ∧
      (blastDivRec w n d m wn g0 q r).2.1.length = w ∧
      (blastDivRec w n d m wn g0 q r).2.2.length = w ∧
      ∀ σ (vn vd vq vr : BitVec w) (wr : Nat), SliceDenotes g0 σ n vn → SliceDenotes g0 σ d vd →
        SliceDenotes g0 σ q vq → SliceDenotes g0 σ r vr →
        let out := BitVec.divRec m { n := vn, d := vd } { wn := wn, wr := wr, q := vq, r := vr }
        SliceDenotes (blastDivRec w n d m wn g0 q r).1 σ (blastDivRec w n d m wn g0 q r).2.1 out.q ∧
        SliceDenotes (blastDivRec w n d m wn g0 q r).1 σ
          (blastDivRec w n d m wn g0 q r).2.2 out.r := by
    intro m; induction m with
    | zero =>
      intro wn g0 q r hwf0 hn0 hd0 hq hr hql hrl hwn hc0
      exact ⟨hwf0, hq, hr, hql, hrl, fun _ _ _ _ _ _ _ _ hvq hvr => ⟨hvq, hvr⟩⟩
    | succ m ih =>
      intro wn g0 q r hwf0 hn0 hd0 hq hr hql hrl hwn hc0; dsimp only [blastDivRec] at hc0 ⊢
      have hle_st := (blastDivStep_bound w g0 n d q r (wn - 1)).1
      have hle_rc := blastDivRec_le w n d m (wn - 1) (blastDivStep w g0 n d q r (wn - 1)).1
        (blastDivStep w g0 n d q r (wn - 1)).2.1 (blastDivStep w g0 n d q r (wn - 1)).2.2
      have rSt := blastDivStep_spec hwf0 hn0 hd0 hq hr hnlen hdlen hql hrl (wn - 1)
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_rc)) hc0)
      have rRc := ih (wn - 1) rSt.1 (sliceBound_extend hle_st hn0) (sliceBound_extend hle_st hd0)
        rSt.2.1 rSt.2.2.1 rSt.2.2.2.1 rSt.2.2.2.2.1 (by omega) hc0
      refine ⟨rRc.1, rRc.2.1, rRc.2.2.1, rRc.2.2.2.1, rRc.2.2.2.2.1,
          fun σ vn vd vq vr wr hvn hvd hvq hvr => ?_⟩
      have hst := rSt.2.2.2.2.2 σ vn vd vq vr wr hvn hvd hvq hvr
      rw [show wn - 1 + 1 = wn by omega] at hst
      rw [BitVec.divRec_succ]
      have hsub : BitVec.divSubtractShift { n := vn, d := vd } { wn := wn, wr := wr, q := vq, r :=
        vr } =
          { wn := wn - 1, wr := wr + 1,
            q := (BitVec.divSubtractShift { n := vn, d := vd } { wn := wn, wr := wr, q := vq, r :=
              vr }).q,
            r := (BitVec.divSubtractShift { n := vn, d := vd } { wn := wn, wr := wr, q := vq, r :=
              vr }).r } := by
                  simp only [BitVec.divSubtractShift]; split <;> rfl
      rw [hsub]
      exact rRc.2.2.2.2.2 σ vn vd _ _ (wr + 1)
        (hvn.extend hle_st hn0) (hvd.extend hle_st hd0) hst.1 hst.2
  dsimp only [blastDivMod] at hcap ⊢; let zero : List UInt32 := List.replicate w 0
  have hle_eq := (blastEqAux_bound g 1 d zero).1; have hle_div :=
    blastDivRec_le w n d w w (blastEq g d zero).1 zero zero
  have hle_ite : (blastDivRec w n d w w (blastEq g d zero).1 zero zero).1 ≤
      (if isMod then blastIte (blastDivRec w n d w w (blastEq g d zero).1 zero zero).1
          (blastEq g d zero).2 n
        (blastDivRec w n d w w (blastEq g d zero).1 zero zero).2.2
      else blastIte (blastDivRec w n d w w (blastEq g d zero).1 zero zero).1
          (blastEq g d zero).2 zero
        (blastDivRec w n d w w (blastEq g d zero).1 zero zero).2.1).1 := by
    cases isMod <;> exact (blastIte_bound _ _ _ _).1
  have hzlen : zero.length = w := List.length_replicate
  have sEq := blastEq_spec hwf hd (hzB g) hdlen hzlen
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le (aig_le_trans hle_div hle_ite))) hcap)
  have sDiv :=
    hrec w w sEq.1 (sliceBound_extend hle_eq hn) (sliceBound_extend hle_eq hd) (hzB _) (hzB _)
    hzlen hzlen (Nat.le_refl w)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_ite)) hcap)
  have hcEq := litBound_extend hle_div sEq.2.1
  cases isMod
  · have sIte := blastIte_spec sDiv.1 hcEq (hzB _) sDiv.2.1 hzlen sDiv.2.2.2.1 hcap
    refine ⟨sIte.1, sIte.2.1, sIte.2.2.1, fun σ vn vd hvn hvd => ?_⟩
    have hdDiv :=
      sDiv.2.2.2.2.2 σ vn vd 0#w 0#w 0 (hvn.extend hle_eq hn) (hvd.extend hle_eq hd) (hzD _ σ)
      (hzD _ σ)
    have hdIte := sIte.2.2.2 σ 0#w _ (hzD _ σ) hdDiv.1
    rw [Aig.evalLit_extend_node hle_div sEq.2.1, sEq.2.2 σ vd 0#w hvd (hzD g σ)] at hdIte
    by_cases hdz : vd = 0#w
    · subst hdz; simpa using hdIte
    · have hpos : 0#w < vd := BitVec.lt_def.mpr (Nat.pos_of_ne_zero fun h =>
      hdz (BitVec.eq_of_toNat_eq (by simpa using h)))
      have hud := BitVec.udiv_eq_divRec hpos (n := vn)
      simpa [hdz, hud, BitVec.DivModState.init] using hdIte
  · have sIte := blastIte_spec sDiv.1 hcEq (sliceBound_extend (aig_le_trans hle_eq hle_div) hn)
      sDiv.2.2.1 hnlen sDiv.2.2.2.2.1 hcap
    refine ⟨sIte.1, sIte.2.1, sIte.2.2.1, fun σ vn vd hvn hvd => ?_⟩
    have hdDiv :=
      sDiv.2.2.2.2.2 σ vn vd 0#w 0#w 0 (hvn.extend hle_eq hn) (hvd.extend hle_eq hd) (hzD _ σ)
      (hzD _ σ)
    have hdIte := sIte.2.2.2 σ vn _ (hvn.extend (aig_le_trans hle_eq hle_div) hn) hdDiv.2
    rw [Aig.evalLit_extend_node hle_div sEq.2.1, sEq.2.2 σ vd 0#w hvd (hzD g σ)] at hdIte
    by_cases hdz : vd = 0#w
    · subst hdz; simpa using hdIte
    · have hpos : 0#w < vd := BitVec.lt_def.mpr (Nat.pos_of_ne_zero fun h =>
      hdz (BitVec.eq_of_toNat_eq (by simpa using h)))
      have hum := BitVec.umod_eq_divRec hpos (n := vn)
      simpa [hdz, hum, BitVec.DivModState.init] using hdIte

theorem blastConst_spec (g : Aig) {w : Nat} (v : BitVec w) :
    SliceBound g (blastConst w v) ∧ (blastConst w v).length = w ∧ ∀ σ,
        SliceDenotes g σ (blastConst w v) v := by
  refine ⟨fun l hl => ?_, by simp [blastConst], fun σ => ⟨by simp [blastConst], fun i hi => ?_⟩⟩
  · simp only [blastConst, List.mem_map, List.mem_range] at hl; rcases hl with ⟨_, _, rfl⟩
    split; exact litBound_one g; exact litBound_zero g
  · simp only [blastConst, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]; split
    · next hv => rw [Aig.evalLit_one]; exact hv.symm
    · next hv => rw [Aig.evalLit_zero]; exact (Bool.eq_false_iff.mpr hv).symm

theorem blastExtract_spec {w : Nat} (start len : Nat) {g : Aig} {xs : List UInt32}
    (hxs : SliceBound g xs) (hxlen : xs.length = w) :
    SliceBound g (blastExtract start len xs) ∧ (blastExtract start len xs).length = len ∧
      ∀ σ (v : BitVec w), SliceDenotes g σ xs v →
        SliceDenotes g σ (blastExtract start len xs) (BitVec.extractLsb' start len v) := by
  have hlen : (blastExtract start len xs).length = len := by simp [blastExtract, hxlen]; omega
  refine ⟨fun l hl => ?_, hlen, fun σ v hv => ⟨hlen, fun i hi => ?_⟩⟩
  · simp only [blastExtract, List.mem_append, List.mem_replicate] at hl
    rcases hl with hl | ⟨_, rfl⟩; exact hxs l (List.mem_of_mem_drop (List.mem_of_mem_take hl));
      exact litBound_zero g
  · rw [blastExtract, getD_append, List.length_take, List.length_drop, hxlen]
    by_cases hlt : start + i < w
    · simp only [show i < min len (w - start) by omega, ↓reduceIte, getD_take, hi, getD_drop,
        hv.2 (start + i) hlt, BitVec.getLsbD_extractLsb']; simp
    · simp only [show ¬ i < min len (w - start) by omega, ↓reduceIte, getD_replicate,
        show i - min len (w - start) < len - (w - start) by omega, Aig.evalLit_zero,
        BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
      exact (BitVec.getLsbD_of_ge v _ (by omega)).symm

theorem blastShlConst_spec {w k : Nat} {g : Aig} {xs : List UInt32}
    (hxs : SliceBound g xs) (hxlen : xs.length = w) :
    SliceBound g (blastShlConst w k xs) ∧ (blastShlConst w k xs).length = w ∧
      ∀ σ (v : BitVec w),
        SliceDenotes g σ xs v → SliceDenotes g σ (blastShlConst w k xs) (v <<< k) := by
  have hlen : (blastShlConst w k xs).length = w := by simp [blastShlConst, hxlen]; omega
  refine ⟨fun l hl => ?_, hlen, fun σ v hv => ⟨hlen, fun i hi => ?_⟩⟩
  · simp only [blastShlConst, List.mem_append, List.mem_replicate] at hl
    rcases hl with ⟨_, rfl⟩ | hl; exact litBound_zero g; exact hxs l (List.mem_of_mem_take hl)
  · rw [blastShlConst, getD_append, List.length_replicate]
    by_cases hik : i < min k w
    · simp only [hik, ↓reduceIte, getD_replicate, Aig.evalLit_zero];
      simp [BitVec.getLsbD_shiftLeft, show i < k by omega]
    · simp only [hik, ↓reduceIte, getD_take, show i - min k w = i - k by omega,
        show i - k < w - k by omega, ↓reduceIte, hv.2 (i - k) (by omega)]
      simp [BitVec.getLsbD_shiftLeft, decide_eq_true hi, decide_eq_false (by omega : ¬ i < k)]

theorem blastLshrConst_spec {w k : Nat} {g : Aig} {xs : List UInt32}
    (hxs : SliceBound g xs) (hxlen : xs.length = w) :
    SliceBound g (blastLshrConst w k xs) ∧ (blastLshrConst w k xs).length = w ∧
      ∀ σ (v : BitVec w),
        SliceDenotes g σ xs v → SliceDenotes g σ (blastLshrConst w k xs) (v >>> k) := by
  have hlen : (blastLshrConst w k xs).length = w := by simp [blastLshrConst, hxlen]; omega
  refine ⟨fun l hl => ?_, hlen, fun σ v hv => ⟨hlen, fun i hi => ?_⟩⟩
  · simp only [blastLshrConst, List.mem_append, List.mem_replicate] at hl
    rcases hl with hl | ⟨_, rfl⟩; exact hxs l (List.mem_of_mem_drop hl); exact litBound_zero g
  · rw [blastLshrConst, getD_append, List.length_drop, hxlen]
    by_cases hid : i < w - min k w
    · simp only [hid, ↓reduceIte, getD_drop, show min k w + i = k + i by omega,
        hv.2 (k + i) (by omega), BitVec.getLsbD_ushiftRight]
    · simp only [hid, ↓reduceIte, getD_replicate, show i - (w - min k w) < min k w by omega,
        Aig.evalLit_zero, BitVec.getLsbD_ushiftRight]
      exact (BitVec.getLsbD_of_ge v _ (by omega)).symm

theorem blastAshrConst_spec {w k : Nat} {g : Aig} {xs : List UInt32}
    (hxs : SliceBound g xs) (hxlen : xs.length = w) :
    SliceBound g (blastAshrConst w k xs) ∧ (blastAshrConst w k xs).length = w ∧
      ∀ σ (v : BitVec w), SliceDenotes g σ xs v →
        SliceDenotes g σ (blastAshrConst w k xs) (BitVec.sshiftRight v k) := by
  have hlen : (blastAshrConst w k xs).length = w := by simp [blastAshrConst, hxlen]; omega
  refine ⟨fun l hl => ?_, hlen, fun σ v hv => ⟨hlen, fun i hi => ?_⟩⟩
  · simp only [blastAshrConst, List.mem_append, List.mem_replicate] at hl
    rcases hl with hl | ⟨_, rfl⟩; exact hxs l (List.mem_of_mem_drop hl)
    cases w with | zero => simp [litBound_zero] | succ wm => exact sliceBound_getD hxs wm
  · rw [blastAshrConst, getD_append, List.length_drop, hxlen]
    by_cases hid : i < w - min k w
    · simp only [hid, ↓reduceIte, getD_drop, show min k w + i = k + i by omega,
        hv.2 (k + i) (by omega), BitVec.getLsbD_sshiftRight, show k + i < w by omega,
        ↓reduceIte]
      simp [hi]
    · simp only [hid, ↓reduceIte, getD_replicate, show i - (w - min k w) < min k w by omega]
      cases w with
      | zero => omega
      | succ wm =>
        simp only [beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          hv.2 wm (by omega), BitVec.getLsbD_sshiftRight, show ¬ k + i < wm + 1 by omega,
          BitVec.msb_eq_getLsbD_last, Nat.add_sub_cancel]
        simp; intro _; exact hi

theorem blastRotL_spec {w dist : Nat} {g : Aig} {xs : List UInt32} (hxs : SliceBound g xs)
    (hxlen : xs.length = w) :
    SliceBound g (blastRotL w dist xs) ∧ (blastRotL w dist xs).length = w ∧
      ∀ σ (v : BitVec w),
        SliceDenotes g σ xs v → SliceDenotes g σ (blastRotL w dist xs) (v.rotateLeft dist) := by
  cases w with
  | zero => exact ⟨fun _ h => by simp [blastRotL] at h, by simp [blastRotL],
      fun _ _ _ => ⟨by simp [blastRotL], fun _ h => by omega⟩⟩
  | succ wm =>
    have hdl : dist % (wm + 1) < wm + 1 := Nat.mod_lt dist (by omega)
    have hlen : (blastRotL (wm + 1) dist xs).length = wm + 1 := by simp [blastRotL, hxlen]
    refine ⟨fun l hl => ?_, hlen, fun σ v hv => ⟨hlen, fun i hi => ?_⟩⟩
    · simp only [blastRotL, beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, List.mem_append] at hl
      rcases hl with hl | hl; exact hxs l (List.mem_of_mem_drop hl);
        exact hxs l (List.mem_of_mem_take hl)
    · have hlenDrop : (xs.drop (wm + 1 - dist % (wm + 1))).length = dist % (wm + 1) := by
        rw [List.length_drop, hxlen]; omega
      simp only [blastRotL, beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, getD_append, hlenDrop,
        BitVec.getLsbD_rotateLeft, decide_eq_true hi, Bool.true_and]
      by_cases hid : i < dist % (wm + 1)
      · simp only [hid, ↓reduceIte, getD_drop]; exact hv.2 _ (by omega)
      · simp only [hid, ↓reduceIte, getD_take,
          show i - dist % (wm + 1) < wm + 1 - dist % (wm + 1) by omega]
        exact hv.2 _ (by omega)

theorem blastRotR_spec {w dist : Nat} {g : Aig} {xs : List UInt32} (hxs : SliceBound g xs)
    (hxlen : xs.length = w) :
    SliceBound g (blastRotR w dist xs) ∧ (blastRotR w dist xs).length = w ∧
      ∀ σ (v : BitVec w),
        SliceDenotes g σ xs v → SliceDenotes g σ (blastRotR w dist xs) (v.rotateRight dist) := by
  cases w with
  | zero => exact ⟨fun _ h => by simp [blastRotR] at h, by simp [blastRotR],
      fun _ _ _ => ⟨by simp [blastRotR], fun _ h => by omega⟩⟩
  | succ wm =>
    have hdl := Nat.mod_lt dist (Nat.zero_lt_succ wm)
    have hlen : (blastRotR (wm + 1) dist xs).length = wm + 1 := by
      simp only [blastRotR, beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, List.length_append,
        List.length_drop, List.length_take, hxlen]; omega
    refine ⟨fun l hl => ?_, hlen, fun σ v hv => ⟨hlen, fun i hi => ?_⟩⟩
    · simp only [blastRotR, beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, List.mem_append] at hl
      rcases hl with hl | hl; exact hxs l (List.mem_of_mem_drop hl);
        exact hxs l (List.mem_of_mem_take hl)
    · simp only [blastRotR, beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, getD_append,
        List.length_drop, hxlen, BitVec.getLsbD_rotateRight, decide_eq_true hi, Bool.true_and]
      by_cases hid : i < wm + 1 - dist % (wm + 1)
      · simp only [hid, ↓reduceIte, getD_drop]; exact hv.2 _ (by omega)
      · simp only [hid, ↓reduceIte, getD_take,
          show i - (wm + 1 - dist % (wm + 1)) < dist % (wm + 1) by omega]
        exact hv.2 _ (by omega)

theorem blastReverse_spec {w : Nat} {g : Aig} {xs : List UInt32} (hxs : SliceBound g xs)
    (hxlen : xs.length = w) :
    SliceBound g xs.reverse ∧ xs.reverse.length = w ∧
      ∀ σ (v : BitVec w), SliceDenotes g σ xs v → SliceDenotes g σ xs.reverse v.reverse := by
  refine ⟨fun l hl => hxs l (List.mem_reverse.mp hl), by simp [hxlen], fun σ v hv =>
    ⟨by simp [hxlen], fun i hi => ?_⟩⟩
  have h1 : xs.reverse.getD i 0 = xs.getD (w - 1 - i) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [hxlen]; exact hi), hxlen]
  rw [h1, hv.2 (w - 1 - i) (by omega), BitVec.getLsbD_reverse, BitVec.getMsbD]; simp [hi]


end

#assert_std3 aig_le_refl
#assert_std3 aig_le_trans
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``aig_size_le, ``litBound_zero, ``litBound_one, ``litBound_xor_one, ``litBound_extend,
  ``sliceBound_extend, ``getD_mem, ``sliceBound_getD, ``evalLit_extend_slice, ``getD_append,
  ``getD_drop, ``getD_take, ``getD_replicate, ``mkAnd_bound, ``mkOr_bound, ``mkXor_bound,
  ``mkIte_bound, ``blastMap_bound, ``blastZip_bound, ``blastIte_bound, ``blastAddAux_bound,
  ``blastCarryAux_bound, ``blastEqAux_bound, ``blastPProd_bound, ``blastMul_bound,
  ``blastDivStep_bound, ``blastDivMod_bound, ``pushNode_litBound, ``mkAnd_spec, ``mkOr_spec,
  ``mkXor_spec, ``mkIte_spec, ``blastZip_le, ``blastZip_spec, ``blastIte_spec, ``getLsbD_add_cin,
  ``blastAddAux_spec, ``sliceDenotes_map_not, ``blastAdd_spec, ``blastSub_spec,
  ``blastCarryAux_spec, ``blastUlt_spec, ``blastEqAux_spec, ``blastEq_spec, ``blastPProd_spec,
  ``blastMulAux_le, ``blastMul_spec, ``blastShiftConcat_spec, ``blastDivStep_spec,
  ``blastDivRec_le, ``blastDivMod_spec, ``blastConst_spec, ``blastExtract_spec,
  ``blastShlConst_spec, ``blastLshrConst_spec, ``blastAshrConst_spec, ``blastRotL_spec,
  ``blastRotR_spec, ``blastReverse_spec]

end LeanQbeTest.T.WasmAriscaBVBlast
