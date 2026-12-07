/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.Proof
import LeanQbe.T.Examples.Bitblast.Ref.Aig
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.CopyWiden
import LeanQbe.T.Native.Std3Guard

/-!
# Verified Pure `Bitblast.Ref.Aig` Bitblaster & AIGER Encoder (`WasmAriscaPilotTacticCore`)

Arch-neutral (`0` `Amd64`/`Arm64`/`Kraken` imports, `<= std3`, `0` `sorry`) pure `Bitblast.Ref.Aig`
bitblaster for `ArExpr` (`var`, `const`, `not`, `and`, `or`, `xor`, `add`, `mul`), binary AIGER
serializer (`aigerOfBitblast`), and soundness bridge `arisca_wasm_sound_core` via
`bitblast_to_arisca_full_solve_and_check_sound`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmAriscaPilotTacticCore

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Arisca.Spec LeanQbe.T.Examples.Arisca.Proofs.BitblastBridge
open LeanQbe.T.Examples.Arisca.WasmFull

public section

/-- Reflected bitvector AST parameterized by bitwidth `w`. -/
inductive ArExpr : Nat → Type where
  | var (base w : Nat) : ArExpr w
  | const (w : Nat) (v : BitVec w) : ArExpr w
  | ref (idx w : Nat) : ArExpr w
  | bnot {w : Nat} (a : ArExpr w) : ArExpr w
  | band {w : Nat} (a b : ArExpr w) : ArExpr w
  | bor {w : Nat} (a b : ArExpr w) : ArExpr w
  | bxor {w : Nat} (a b : ArExpr w) : ArExpr w
  | add {w : Nat} (a b : ArExpr w) : ArExpr w
  | mul {w : Nat} (a b : ArExpr w) : ArExpr w
  | shl {w : Nat} (a : ArExpr w) (k : Nat) : ArExpr w
  | lshr {w : Nat} (a : ArExpr w) (k : Nat) : ArExpr w
  | zext {w : Nat} (w' : Nat) (a : ArExpr w) : ArExpr w'
  | sext {w : Nat} (w' : Nat) (a : ArExpr w) : ArExpr w'
  deriving Repr, DecidableEq

/-- Variable valuation reading `w` consecutive 1-based AIG atoms starting at `base`. -/
@[expose] def evalVar (σ : Nat → Bool) (base w : Nat) : BitVec w :=
  (BitVec.ofBoolListLE ((List.range w).map fun i => σ (base + i))).cast (by simp)

/-- Canonical atom valuation packing a list of `w`-bit variables at `1 + k * w`. -/
@[expose] def envAtom (w : Nat) (xs : List (BitVec w)) (n : Nat) : Bool :=
  if n = 0 then false
  else (xs.getD ((n - 1) / w) 0#w).getLsbD ((n - 1) % w)

/-- Pure `BitVec w` evaluation of `ArExpr w` under atom valuation `σ` and DAG environment `env`. -/
@[expose] def ArExpr.evalEnv (σ : Nat → Bool) (env : List (Σ w, BitVec w)) :
    {w : Nat} → ArExpr w → BitVec w
  | _, .var base w => evalVar σ base w
  | _, .const _ v => v
  | _, .ref idx w => (env.getD idx ⟨0, 0#0⟩).2.setWidth w
  | _, .bnot a => ~~~(a.evalEnv σ env)
  | _, .band a b => a.evalEnv σ env &&& b.evalEnv σ env
  | _, .bor a b => a.evalEnv σ env ||| b.evalEnv σ env
  | _, .bxor a b => a.evalEnv σ env ^^^ b.evalEnv σ env
  | _, .add a b => a.evalEnv σ env + b.evalEnv σ env
  | _, .mul a b => a.evalEnv σ env * b.evalEnv σ env
  | _, .shl a k => a.evalEnv σ env <<< k
  | _, .lshr a k => a.evalEnv σ env >>> k
  | _, .zext w' a => (a.evalEnv σ env).setWidth w'
  | _, .sext w' a => (a.evalEnv σ env).signExtend w'

/-- Pure `BitVec w` evaluation of closed `ArExpr w` under atom valuation `σ : Nat → Bool`. -/
@[expose] def ArExpr.eval (σ : Nat → Bool) {w : Nat} (e : ArExpr w) : BitVec w :=
  e.evalEnv σ []

/-- Evaluate a reverse-ordered `let`-DAG (`head` = newest binding) under `σ`. -/
@[expose] def evalProgRev (σ : Nat → Bool) : List (Σ w, ArExpr w) → List (Σ w, BitVec w)
  | [] => []
  | ⟨w, e⟩ :: rest =>
    let env := evalProgRev σ rest
    ⟨w, e.evalEnv σ env⟩ :: env

/-- Checks that every `.var` lies in `[1 .. nAtoms]` and every `.ref` matches `ws`. -/
@[expose] def ArExpr.varsInEnv (nAtoms : Nat) (ws : List Nat) : {w : Nat} → ArExpr w → Bool
  | _, .var base w => decide (1 ≤ base ∧ base + w ≤ nAtoms + 1)
  | _, .const _ _ => true
  | _, .ref idx w => decide (idx < ws.length ∧ ws.getD idx 0 == w)
  | _, .bnot a => a.varsInEnv nAtoms ws
  | _, .band a b => a.varsInEnv nAtoms ws && b.varsInEnv nAtoms ws
  | _, .bor a b => a.varsInEnv nAtoms ws && b.varsInEnv nAtoms ws
  | _, .bxor a b => a.varsInEnv nAtoms ws && b.varsInEnv nAtoms ws
  | _, .add a b => a.varsInEnv nAtoms ws && b.varsInEnv nAtoms ws
  | _, .mul a b => a.varsInEnv nAtoms ws && b.varsInEnv nAtoms ws
  | _, .shl a _ => a.varsInEnv nAtoms ws
  | _, .lshr a _ => a.varsInEnv nAtoms ws
  | _, .zext _ a => a.varsInEnv nAtoms ws
  | _, .sext _ a => a.varsInEnv nAtoms ws

/-- Checks that every `.var base w` in `e` lies inside `[1 .. nAtoms]`. -/
@[expose] def ArExpr.varsIn (nAtoms : Nat) {w : Nat} (e : ArExpr w) : Bool :=
  e.varsInEnv nAtoms []

/-- Width table of a reverse-ordered `let`-DAG. -/
@[expose] def progWidths (prog : List (Σ w, ArExpr w)) : List Nat :=
  prog.map Sigma.fst

/-- Well-formedness check for a reverse-ordered `let`-DAG. -/
@[expose] def progVarsIn (nAtoms : Nat) : List (Σ w, ArExpr w) → Bool
  | [] => true
  | ⟨_, e⟩ :: rest => e.varsInEnv nAtoms (progWidths rest) && progVarsIn nAtoms rest

/-- Constant-folding AND gate constructor on `Bitblast.Ref.Aig`. -/
@[expose] def mkAnd (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  if a == 0 || b == 0 then (g, 0)
  else if a == 1 then (g, b)
  else if b == 1 then (g, a)
  else g.pushNode a b

/-- Constant-folding OR gate constructor on `Bitblast.Ref.Aig`. -/
@[expose] def mkOr (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let res := mkAnd g (a ^^^ 1) (b ^^^ 1)
  (res.1, res.2 ^^^ 1)

/-- Constant-folding 3-AND XOR gate constructor matching `arisca_certgen_cpp` XOR extraction. -/
@[expose] def mkXor (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let r0 := mkAnd g a b
  let r1 := mkAnd r0.1 (a ^^^ 1) (b ^^^ 1)
  mkAnd r1.1 (r0.2 ^^^ 1) (r1.2 ^^^ 1)

/-- Bitwise map over one slice. -/
@[expose] def blastMap (f : Aig → UInt32 → Aig × UInt32) (g : Aig) :
    List UInt32 → Aig × List UInt32
  | [] => (g, [])
  | x :: xs =>
    let r1 := f g x
    let r2 := blastMap f r1.1 xs
    (r2.1, r1.2 :: r2.2)

/-- Bitwise zip over two slices of equal length. -/
@[expose] def blastZip (f : Aig → UInt32 → UInt32 → Aig × UInt32) (g : Aig) :
    List UInt32 → List UInt32 → Aig × List UInt32
  | [], _ => (g, [])
  | _, [] => (g, [])
  | x :: xs, y :: ys =>
    let r1 := f g x y
    let r2 := blastZip f r1.1 xs ys
    (r2.1, r1.2 :: r2.2)

/-- Ripple-carry adder on AIG literal slices. -/
@[expose] def blastAddAux (g : Aig) (c : UInt32) : List UInt32 → List UInt32 → Aig × List UInt32
  | [], _ => (g, [])
  | _, [] => (g, [])
  | x :: xs, y :: ys =>
    let r1 := mkXor g x y
    let r2 := mkXor r1.1 r1.2 c
    let r3 := mkAnd r2.1 x y
    let r4 := mkAnd r3.1 r1.2 c
    let r5 := mkOr r4.1 r3.2 r4.2
    let r6 := blastAddAux r5.1 r5.2 xs ys
    (r6.1, r2.2 :: r6.2)

/-- Top-level `w`-bit adder on AIG slices. -/
@[expose] def blastAdd (g : Aig) (xs ys : List UInt32) : Aig × List UInt32 :=
  blastAddAux g 0 xs ys

/-- Partial product `xs &&& bit` shifted left by `s` inside width `w`. -/
@[expose] def blastPProd (w s : Nat) (g : Aig) (xs : List UInt32) (bit : UInt32) :
    Aig × List UInt32 :=
  let hi := xs.take (w - s)
  let r := blastMap (fun g0 x => mkAnd g0 x bit) g hi
  (r.1, List.replicate (min s w) 0 ++ r.2)

/-- Shift-and-add multiplier loop `s = 0 .. last`. -/
@[expose] def blastMulAux (w : Nat) (xs ys : List UInt32) : Nat → Aig → Aig × List UInt32
  | 0, g => blastPProd w 0 g xs (ys.getD 0 0)
  | s + 1, g =>
    let rAcc := blastMulAux w xs ys s g
    let rPP := blastPProd w (s + 1) rAcc.1 xs (ys.getD (s + 1) 0)
    blastAdd rPP.1 rAcc.2 rPP.2

/-- Top-level `w`-bit multiplier (`w ≥ 1`) on AIG slices. -/
@[expose] def blastMul (w : Nat) (g : Aig) (xs ys : List UInt32) : Aig × List UInt32 :=
  match w with
  | 0 => (g, [])
  | w' + 1 => blastMulAux (w' + 1) xs ys w' g

/-- Logical shift left by constant `k` on a `w`-bit AIG slice. -/
@[expose] def blastShl (w k : Nat) (xs : List UInt32) : List UInt32 :=
  List.replicate (min k w) 0 ++ xs.take (w - k)

/-- Logical shift right by constant `k` on a `w`-bit AIG slice. -/
@[expose] def blastLshr (w k : Nat) (xs : List UInt32) : List UInt32 :=
  xs.drop (min k w) ++ List.replicate (min k w) 0

/-- Zero-extension / truncation of a `w`-bit AIG slice to `w'` bits. -/
@[expose] def blastZext (w w' : Nat) (xs : List UInt32) : List UInt32 :=
  xs.take w' ++ List.replicate (w' - w) 0

/-- Sign-extension / truncation of a `w`-bit AIG slice to `w'` bits. -/
@[expose] def blastSext (w w' : Nat) (xs : List UInt32) : List UInt32 :=
  let msb := if w == 0 then 0 else xs.getD (w - 1) 0
  xs.take w' ++ List.replicate (w' - w) msb

/-- Pure AIG bitblaster for `ArExpr w` with DAG binding environment `aigEnv`. -/
@[expose] def blastExprEnv (g : Aig) (aigEnv : List (List UInt32)) :
    {w : Nat} → ArExpr w → Aig × List UInt32
  | _, .var base w => (g, (List.range w).map fun i => UInt32.ofNat (2 * (base + i)))
  | _, .const w v => (g, (List.range w).map fun i => if v.getLsbD i then 1 else 0)
  | _, .ref idx _ => (g, aigEnv.getD idx [])
  | _, .bnot a =>
    let r := blastExprEnv g aigEnv a
    (r.1, r.2.map (· ^^^ 1))
  | _, .band a b =>
    let ra := blastExprEnv g aigEnv a
    let rb := blastExprEnv ra.1 aigEnv b
    blastZip mkAnd rb.1 ra.2 rb.2
  | _, .bor a b =>
    let ra := blastExprEnv g aigEnv a
    let rb := blastExprEnv ra.1 aigEnv b
    blastZip mkOr rb.1 ra.2 rb.2
  | _, .bxor a b =>
    let ra := blastExprEnv g aigEnv a
    let rb := blastExprEnv ra.1 aigEnv b
    blastZip mkXor rb.1 ra.2 rb.2
  | _, .add a b =>
    let ra := blastExprEnv g aigEnv a
    let rb := blastExprEnv ra.1 aigEnv b
    blastAdd rb.1 ra.2 rb.2
  | w, .mul a b =>
    let ra := blastExprEnv g aigEnv a
    let rb := blastExprEnv ra.1 aigEnv b
    blastMul w rb.1 ra.2 rb.2
  | w, .shl a k =>
    let ra := blastExprEnv g aigEnv a
    (ra.1, blastShl w k ra.2)
  | w, .lshr a k =>
    let ra := blastExprEnv g aigEnv a
    (ra.1, blastLshr w k ra.2)
  | _, .zext (w := w) w' a =>
    let ra := blastExprEnv g aigEnv a
    (ra.1, blastZext w w' ra.2)
  | _, .sext (w := w) w' a =>
    let ra := blastExprEnv g aigEnv a
    (ra.1, blastSext w w' ra.2)

/-- Pure AIG bitblaster for closed `ArExpr w`. -/
@[expose] def blastExpr (g : Aig) {w : Nat} (e : ArExpr w) : Aig × List UInt32 :=
  blastExprEnv g [] e

/-- Bitblast a reverse-ordered `let`-DAG from `g`. -/
@[expose] def blastProgRev (g : Aig) : List (Σ w, ArExpr w) → Aig × List (List UInt32)
  | [] => (g, [])
  | ⟨_, e⟩ :: rest =>
    let rRest := blastProgRev g rest
    let rCur := blastExprEnv rRest.1 rRest.2 e
    (rCur.1, rCur.2 :: rRest.2)

/-- Bitblast two `ArExpr w` terms sequentially from `Aig.empty nAtoms`. -/
@[expose] def blastTwo (nAtoms w : Nat) (lhs rhs : ArExpr w) : Aig × List UInt32 × List UInt32 :=
  let g0 : Aig := { A := nAtoms, nodes := #[] }
  let ra := blastExpr g0 lhs
  let rb := blastExpr ra.1 rhs
  (rb.1, ra.2, rb.2)

/-- Bitblast a `let`-DAG and two `ArExpr w` terms sequentially from `Aig.empty nAtoms`. -/
@[expose] def blastDag (nAtoms w : Nat) (prog : List (Σ w, ArExpr w)) (lhs rhs : ArExpr w) :
    Aig × List UInt32 × List UInt32 :=
  let g0 : Aig := { A := nAtoms, nodes := #[] }
  let rProg := blastProgRev g0 prog
  let ra := blastExprEnv rProg.1 rProg.2 lhs
  let rb := blastExprEnv ra.1 rProg.2 rhs
  (rb.1, ra.2, rb.2)

/-- Conservative upper bound on AIG AND-nodes emitted for `ArExpr w`. -/
@[expose] def ArExpr.exprNodesBound : {w : Nat} → ArExpr w → Nat
  | _, .var _ _ => 0
  | _, .const _ _ => 0
  | _, .ref _ _ => 0
  | _, .bnot a => a.exprNodesBound
  | w, .band a b => a.exprNodesBound + b.exprNodesBound + w
  | w, .bor a b => a.exprNodesBound + b.exprNodesBound + w
  | w, .bxor a b => a.exprNodesBound + b.exprNodesBound + 3 * w
  | w, .add a b => a.exprNodesBound + b.exprNodesBound + 9 * w
  | w, .mul a b => a.exprNodesBound + b.exprNodesBound + 10 * w * w
  | _, .shl a _ => a.exprNodesBound
  | _, .lshr a _ => a.exprNodesBound
  | _, .zext _ a => a.exprNodesBound
  | _, .sext _ a => a.exprNodesBound

/-- Conservative upper bound on AIG AND-nodes emitted for reverse `let`-DAG `prog`. -/
@[expose] def progNodesBound : List (Σ w, ArExpr w) → Nat
  | [] => 0
  | ⟨_, e⟩ :: rest => e.exprNodesBound + progNodesBound rest

/-- Algebraic upper bound on `A + 1 + nodes.size` of `blastDag` (`O(|AST|)` in kernel). -/
@[expose] def dagSizeBound (nAtoms : Nat) (prog : List (Σ w, ArExpr w)) {w : Nat}
    (lhs rhs : ArExpr w) : Nat :=
  nAtoms + 1 + progNodesBound prog + lhs.exprNodesBound + rhs.exprNodesBound

/-- Unsigned 7-bit LEB128 varint encoder for binary AIGER delta words. -/
def pushVarint (ba : ByteArray) (v : Nat) : ByteArray :=
  if h : v < 128 then
    ba.push v.toUInt8
  else
    let ba' := ba.push (((v % 128) + 128).toUInt8)
    pushVarint ba' (v / 128)
termination_by v
decreasing_by omega

/-- Encode a `Bitblast.Ref.Aig` and output literals into binary AIGER format (`aig M I 0 O A\n`). -/
def aigerOfBitblast (g : Aig) (outs : List UInt32) : ByteArray := Id.run do
  let M := g.A + g.nodes.size
  let I := g.A
  let A := g.nodes.size
  let O := outs.length
  let mut hdr := s!"aig {M} {I} 0 {O} {A}\n"
  for ol in outs do
    hdr := hdr ++ s!"{ol.toNat}\n"
  let mut ba := hdr.toUTF8
  for j in [0:A] do
    let nd := I + 1 + j
    let lhs := 2 * nd
    let p := g.nodes[j]!
    let l0 := p.1.toNat
    let l1 := p.2.toNat
    let r0 := max l0 l1
    let r1 := min l0 l1
    ba := pushVarint ba (lhs - r0)
    ba := pushVarint ba (r0 - r1)
  return ba

end

/-! ## Soundness Proofs (`<= std3`, `0` `sorry`) -/

private def LitBound (g : Aig) (l : UInt32) : Prop :=
  (l >>> 1).toNat < g.A + 1 + g.nodes.size

private def SliceBound (g : Aig) (ls : List UInt32) : Prop :=
  ∀ l ∈ ls, LitBound g l

private theorem litBound_zero (g : Aig) : LitBound g 0 := by
  simp only [LitBound]; change (0 : Nat) < g.A + 1 + g.nodes.size; omega

private theorem litBound_one (g : Aig) : LitBound g 1 := by
  simp only [LitBound]
  have h1 : ((1 : UInt32) >>> 1).toNat = 0 := rfl
  rw [h1]; omega

private theorem litBound_xor_one {g : Aig} {l : UInt32} (h : LitBound g l) :
    LitBound g (l ^^^ 1) := by
  have hsh : ((l ^^^ 1) >>> 1).toNat = (l >>> 1).toNat := by
    have he : ((l ^^^ 1) >>> 1).toBitVec = (l >>> 1).toBitVec := by
      apply BitVec.eq_of_getLsbD_eq; intro i
      simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
    exact congrArg BitVec.toNat he
  simpa [LitBound, hsh] using h

private theorem litBound_extend {g g' : Aig} (hext : g ≤ g') {l : UInt32} (h : LitBound g l) :
    LitBound g' l := by
  have h1 := hext.1; have h2 := hext.2.1; simp only [LitBound] at h ⊢; omega

private theorem sliceBound_extend {g g' : Aig} (hext : g ≤ g') {ls : List UInt32}
    (h : SliceBound g ls) : SliceBound g' ls :=
  fun l hl => litBound_extend hext (h l hl)

private theorem aig_le_refl (g : Aig) : g ≤ g :=
  ⟨rfl, Nat.le_refl _, fun i hi => by rw [Array.getElem?_eq_getElem hi]⟩

private theorem aig_le_trans {g1 g2 g3 : Aig} (h12 : g1 ≤ g2) (h23 : g2 ≤ g3) : g1 ≤ g3 :=
  ⟨h12.1.trans h23.1, Nat.le_trans h12.2.1 h23.2.1, fun i hi => by
    have h1 := h12.2.2 i hi
    have h2 := h23.2.2 i (Nat.lt_of_lt_of_le hi h12.2.1)
    have hlen : i < g2.nodes.size := Nat.lt_of_lt_of_le hi h12.2.1
    rw [Array.getElem?_eq_getElem hlen] at h1
    simpa [← h1] using h2⟩

private theorem aig_size_le {g1 g2 : Aig} (h : g1 ≤ g2) :
    g1.A + 1 + g1.nodes.size ≤ g2.A + 1 + g2.nodes.size := by
  have h1 := h.1; have h2 := h.2.1; omega

private theorem pushNode_litBound (g : Aig) (a b : UInt32)
    (hcap : 2 * (g.A + 1 + g.nodes.size) < 4294967296) :
    LitBound (g.pushNode a b).1 (g.pushNode a b).2 := by
  simp only [LitBound, Aig.pushNode]
  have h2 : (UInt32.ofNat (2 * (g.A + 1 + g.nodes.size))).toNat =
      2 * (g.A + 1 + g.nodes.size) := by
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hcap]
  rw [UInt32.toNat_shiftRight, h2, show (1 : UInt32).toNat = 1 from rfl,
    show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  simp only [Array.size_push]
  omega

private theorem mkAnd_spec {g : Aig} (hwf : g.Wf) {a b : UInt32}
    (ha : LitBound g a) (hb : LitBound g b)
    (hcap : 2 * (g.A + 1 + g.nodes.size) < 4294967296) :
    let res := mkAnd g a b
    g ≤ res.1 ∧ res.1.Wf ∧ LitBound res.1 res.2 ∧
      ∀ σ, res.1.evalLit σ res.2 = (g.evalLit σ a && g.evalLit σ b) := by
  unfold mkAnd
  split
  · next hz =>
    refine ⟨aig_le_refl g, hwf, litBound_zero g, fun σ => ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at hz
    rcases hz with rfl | rfl <;> simp
  · split
    · next ha1 =>
      have h : a = 1 := beq_iff_eq.mp ha1
      subst h
      exact ⟨aig_le_refl g, hwf, hb, fun σ => by simp⟩
    · split
      · next hb1 =>
        have h : b = 1 := beq_iff_eq.mp hb1
        subst h
        exact ⟨aig_le_refl g, hwf, ha, fun σ => by simp⟩
      · refine ⟨Aig.pushNode_extends g a b, Aig.pushNode_wf hwf ha hb,
          pushNode_litBound g a b hcap, fun σ => Aig.pushNode_evalLit hwf σ ha hb hcap⟩

private theorem mkAnd_le (g : Aig) (a b : UInt32) : g ≤ (mkAnd g a b).1 := by
  unfold mkAnd
  split
  · exact aig_le_refl g
  · split
    · exact aig_le_refl g
    · split
      · exact aig_le_refl g
      · exact Aig.pushNode_extends g a b

private theorem mkOr_le (g : Aig) (a b : UInt32) : g ≤ (mkOr g a b).1 :=
  mkAnd_le g (a ^^^ 1) (b ^^^ 1)

private theorem mkXor_le (g : Aig) (a b : UInt32) : g ≤ (mkXor g a b).1 :=
  aig_le_trans (mkAnd_le _ _ _) (aig_le_trans (mkAnd_le _ _ _) (mkAnd_le _ _ _))

private theorem mkOr_spec {g : Aig} (hwf : g.Wf) {a b : UInt32}
    (ha : LitBound g a) (hb : LitBound g b)
    (hcap : 2 * (g.A + 1 + g.nodes.size) < 4294967296) :
    let res := mkOr g a b
    g ≤ res.1 ∧ res.1.Wf ∧ LitBound res.1 res.2 ∧
      ∀ σ, res.1.evalLit σ res.2 = (g.evalLit σ a || g.evalLit σ b) := by
  have h := mkAnd_spec hwf (litBound_xor_one ha) (litBound_xor_one hb) hcap
  refine ⟨h.1, h.2.1, litBound_xor_one h.2.2.1, fun σ => ?_⟩
  simp only [mkOr, Aig.evalLit_xor_one, h.2.2.2 σ]
  cases g.evalLit σ a <;> cases g.evalLit σ b <;> rfl

private theorem mkXor_spec {g : Aig} (hwf : g.Wf) {a b : UInt32}
    (ha : LitBound g a) (hb : LitBound g b)
    (hcap : 2 * ((mkXor g a b).1.A + 1 + (mkXor g a b).1.nodes.size) < 4294967296) :
    let res := mkXor g a b
    g ≤ res.1 ∧ res.1.Wf ∧ LitBound res.1 res.2 ∧
      ∀ σ, res.1.evalLit σ res.2 = (g.evalLit σ a ^^ g.evalLit σ b) := by
  dsimp only [mkXor] at hcap ⊢
  let r0 := mkAnd g a b
  let r1 := mkAnd r0.1 (a ^^^ 1) (b ^^^ 1)
  let r2 := mkAnd r1.1 (r0.2 ^^^ 1) (r1.2 ^^^ 1)
  have hle1 : r0.1 ≤ r1.1 := mkAnd_le _ _ _
  have hle2 : r1.1 ≤ r2.1 := mkAnd_le _ _ _
  have hle02 := aig_le_trans hle1 hle2
  have hcap0 : 2 * (g.A + 1 + g.nodes.size) < 4294967296 :=
    Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left 2 (aig_size_le (aig_le_trans (mkAnd_le g a b) hle02))) hcap
  have s0 := mkAnd_spec hwf ha hb hcap0
  have hcap1 : 2 * (r0.1.A + 1 + r0.1.nodes.size) < 4294967296 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle02)) hcap
  have s1 := mkAnd_spec s0.2.1 (litBound_xor_one (litBound_extend s0.1 ha))
    (litBound_xor_one (litBound_extend s0.1 hb)) hcap1
  have hcap2 : 2 * (r1.1.A + 1 + r1.1.nodes.size) < 4294967296 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle2)) hcap
  have s2 := mkAnd_spec s1.2.1
    (litBound_xor_one (litBound_extend s1.1 s0.2.2.1))
    (litBound_xor_one s1.2.2.1) hcap2
  refine ⟨aig_le_trans s0.1 (aig_le_trans s1.1 s2.1), s2.2.1, s2.2.2.1, fun σ => ?_⟩
  rw [s2.2.2.2 σ, Aig.evalLit_xor_one, Aig.evalLit_xor_one,
    Aig.evalLit_extend_node s1.1 s0.2.2.1, s1.2.2.2 σ, s0.2.2.2 σ,
    Aig.evalLit_xor_one, Aig.evalLit_xor_one,
    Aig.evalLit_extend_node s0.1 ha, Aig.evalLit_extend_node s0.1 hb]
  cases g.evalLit σ a <;> cases g.evalLit σ b <;> rfl

private theorem blastMap_le (f : Aig → UInt32 → Aig × UInt32)
    (hf : ∀ g x, g ≤ (f g x).1) (g : Aig) (xs : List UInt32) :
    g ≤ (blastMap f g xs).1 := by
  induction xs generalizing g with
  | nil => exact aig_le_refl g
  | cons x xs ih => exact aig_le_trans (hf g x) (ih (f g x).1)

private theorem blastZip_le (f : Aig → UInt32 → UInt32 → Aig × UInt32)
    (hf : ∀ g x y, g ≤ (f g x y).1) (g : Aig) (xs ys : List UInt32) :
    g ≤ (blastZip f g xs ys).1 := by
  induction xs generalizing g ys with
  | nil => exact aig_le_refl g
  | cons x xs ih =>
    cases ys with
    | nil => exact aig_le_refl g
    | cons y ys => exact aig_le_trans (hf g x y) (ih (f g x y).1 ys)

private theorem blastAddAux_le (g : Aig) (c : UInt32) (xs ys : List UInt32) :
    g ≤ (blastAddAux g c xs ys).1 := by
  induction xs generalizing g c ys with
  | nil => exact aig_le_refl g
  | cons x xs ih =>
    cases ys with
    | nil => exact aig_le_refl g
    | cons y ys =>
      let r1 := mkXor g x y
      let r2 := mkXor r1.1 r1.2 c
      let r3 := mkAnd r2.1 x y
      let r4 := mkAnd r3.1 r1.2 c
      let r5 := mkOr r4.1 r3.2 r4.2
      refine aig_le_trans (mkXor_le g x y) ?_
      refine aig_le_trans (mkXor_le r1.1 r1.2 c) ?_
      refine aig_le_trans (mkAnd_le r2.1 x y) ?_
      refine aig_le_trans (mkAnd_le r3.1 r1.2 c) ?_
      refine aig_le_trans (mkOr_le r4.1 r3.2 r4.2) ?_
      exact ih r5.1 r5.2 ys

private theorem blastPProd_le (w s : Nat) (g : Aig) (xs : List UInt32) (bit : UInt32) :
    g ≤ (blastPProd w s g xs bit).1 :=
  blastMap_le (fun g0 x => mkAnd g0 x bit) (fun g0 x => mkAnd_le g0 x bit) g (xs.take (w - s))

private theorem blastMulAux_le (w : Nat) (xs ys : List UInt32) (s : Nat) (g : Aig) :
    g ≤ (blastMulAux w xs ys s g).1 := by
  induction s generalizing g with
  | zero => exact blastPProd_le w 0 g xs (ys.getD 0 0)
  | succ s ih =>
    exact aig_le_trans (ih g)
      (aig_le_trans (blastPProd_le w (s + 1) _ xs _) (blastAddAux_le _ 0 _ _))

private theorem blastExprEnv_le (g : Aig) (aigEnv : List (List UInt32)) {w : Nat}
    (e : ArExpr w) : g ≤ (blastExprEnv g aigEnv e).1 := by
  induction e generalizing g with
  | var _ _ | const _ _ | ref _ _ => exact aig_le_refl g
  | bnot _ ih | shl _ _ ih | lshr _ _ ih | zext _ _ ih | sext _ _ ih => exact ih g
  | band _ _ iha ihb =>
    exact aig_le_trans (iha g) (aig_le_trans (ihb _) (blastZip_le _ mkAnd_le _ _ _))
  | bor _ _ iha ihb =>
    exact aig_le_trans (iha g) (aig_le_trans (ihb _) (blastZip_le _ mkOr_le _ _ _))
  | bxor _ _ iha ihb =>
    exact aig_le_trans (iha g) (aig_le_trans (ihb _) (blastZip_le _ mkXor_le _ _ _))
  | add _ _ iha ihb =>
    exact aig_le_trans (iha g) (aig_le_trans (ihb _) (blastAddAux_le _ 0 _ _))
  | @mul w _ _ iha ihb =>
    cases w with
    | zero => exact aig_le_trans (iha g) (ihb _)
    | succ _ => exact aig_le_trans (iha g) (aig_le_trans (ihb _) (blastMulAux_le _ _ _ _ _))

private theorem blastExpr_le (g : Aig) {w : Nat} (e : ArExpr w) : g ≤ (blastExpr g e).1 :=
  blastExprEnv_le g [] e

private theorem blastProgRev_le (g : Aig) (prog : List (Σ w, ArExpr w)) :
    g ≤ (blastProgRev g prog).1 := by
  induction prog generalizing g with
  | nil => exact aig_le_refl g
  | cons hd rest ih =>
    exact aig_le_trans (ih g) (blastExprEnv_le _ _ hd.2)

private theorem evalVar_getLsbD (σ : Nat → Bool) (base w i : Nat) (hi : i < w) :
    (evalVar σ base w).getLsbD i = σ (base + i) := by
  unfold evalVar
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

private theorem u32_two_mul_shr1 (k : Nat) (hk : 2 * k < 4294967296) :
    (UInt32.ofNat (2 * k) >>> 1).toNat = k ∧ (UInt32.ofNat (2 * k) &&& 1) = 0 := by
  have h2 : (UInt32.ofNat (2 * k)).toNat = 2 * k := by
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hk]
  refine ⟨?_, ?_⟩
  · rw [UInt32.toNat_shiftRight, h2, show (1 : UInt32).toNat = 1 from rfl,
      show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    omega
  · have hbv : (UInt32.ofNat (2 * k) &&& 1).toBitVec = (0 : UInt32).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      change (UInt32.ofNat (2 * k) &&& 1).toNat = (0 : UInt32).toNat
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl,
        show (0 : UInt32).toNat = 0 from rfl, Nat.and_one_is_mod, h2]
      omega
    exact congrArg UInt32.ofBitVec hbv

private theorem sliceDenotes_map_not {g : Aig} {σ : Nat → Bool} {ls : List UInt32} {w : Nat}
    {v : BitVec w} (hs : SliceDenotes g σ ls v) :
    SliceDenotes g σ (ls.map (· ^^^ 1)) (~~~v) := by
  refine ⟨by simp [hs.1], fun i hi => ?_⟩
  have hlen : i < ls.length := by rw [hs.1]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlen),
    Option.getD_some, List.getElem_map, Aig.evalLit_xor_one]
  have hbit : g.evalLit σ (ls.getD i 0) = v.getLsbD i := hs.2 i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some] at hbit
  rw [hbit, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]

private theorem blastZip_spec {f : Aig → UInt32 → UInt32 → Aig × UInt32} {op : Bool → Bool → Bool}
    (hle_f : ∀ g x y, g ≤ (f g x y).1)
    (hspec_f : ∀ {g : Aig}, g.Wf → ∀ {a b : UInt32}, LitBound g a → LitBound g b →
      2 * ((f g a b).1.A + 1 + (f g a b).1.nodes.size) < 4294967296 →
      g ≤ (f g a b).1 ∧ (f g a b).1.Wf ∧ LitBound (f g a b).1 (f g a b).2 ∧
        ∀ σ, (f g a b).1.evalLit σ (f g a b).2 = op (g.evalLit σ a) (g.evalLit σ b))
    {g : Aig} (hwf : g.Wf) {xs ys : List UInt32}
    (hxs : SliceBound g xs) (hys : SliceBound g ys) (hlen : xs.length = ys.length)
    (hcap : 2 * ((blastZip f g xs ys).1.A + 1 + (blastZip f g xs ys).1.nodes.size) < 4294967296) :
    (blastZip f g xs ys).1.Wf ∧ SliceBound (blastZip f g xs ys).1 (blastZip f g xs ys).2 ∧
    (blastZip f g xs ys).2.length = xs.length ∧
    ∀ σ i, i < xs.length →
      (blastZip f g xs ys).1.evalLit σ ((blastZip f g xs ys).2.getD i 0) =
        op (g.evalLit σ (xs.getD i 0)) (g.evalLit σ (ys.getD i 0)) := by
  induction xs generalizing g ys with
  | nil =>
    cases ys with
    | nil =>
      dsimp only [blastZip]
      exact ⟨hwf, fun _ h => False.elim (by simp at h), rfl,
        fun _ _ h => False.elim (by simp at h)⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      have hlen' : xs.length = ys.length := by omega
      have htail := blastZip_le f hle_f (f g x y).1 xs ys
      have hcap1 : 2 * ((f g x y).1.A + 1 + (f g x y).1.nodes.size) < 4294967296 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le htail))
          (by simpa [blastZip] using hcap)
      have hx : LitBound g x := hxs x List.mem_cons_self
      have hy : LitBound g y := hys y List.mem_cons_self
      have r1 := hspec_f hwf hx hy hcap1
      have hxs' : SliceBound (f g x y).1 xs :=
        sliceBound_extend r1.1 (fun l hl => hxs l (List.mem_cons_of_mem x hl))
      have hys' : SliceBound (f g x y).1 ys :=
        sliceBound_extend r1.1 (fun l hl => hys l (List.mem_cons_of_mem y hl))
      have r2 := ih r1.2.1 hxs' hys' hlen' (by simpa [blastZip] using hcap)
      refine ⟨r2.1, fun l hl => ?_, by simp [blastZip, r2.2.2.1], fun σ i hi => ?_⟩
      · simp only [blastZip, List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact litBound_extend htail r1.2.2.1
        · exact r2.2.1 l hl
      · cases i with
        | zero =>
          simp only [blastZip, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            Option.getD_some]
          rw [Aig.evalLit_extend_node htail r1.2.2.1, r1.2.2.2 σ]
        | succ j =>
          simp only [blastZip, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
          have hj : j < xs.length := by simpa using hi
          have hbit := r2.2.2.2 σ j hj
          simp only [List.getD_eq_getElem?_getD] at hbit ⊢
          rw [hbit]
          have hmx := hxs _ (List.mem_cons_of_mem x (List.getElem_mem hj))
          have hmy := hys _ (List.mem_cons_of_mem y (List.getElem_mem (hlen' ▸ hj)))
          have heqx : xs[j] = xs[j]?.getD 0 := by
            rw [List.getElem?_eq_getElem hj, Option.getD_some]
          have heqy : ys[j] = ys[j]?.getD 0 := by
            rw [List.getElem?_eq_getElem (hlen' ▸ hj), Option.getD_some]
          rw [heqx] at hmx
          rw [heqy] at hmy
          rw [Aig.evalLit_extend_node r1.1 hmx, Aig.evalLit_extend_node r1.1 hmy]

private theorem blastAddAux_spec {g : Aig} (hwf : g.Wf) {c : UInt32} (hc : LitBound g c)
    {xs ys : List UInt32} (hxs : SliceBound g xs) (hys : SliceBound g ys)
    (hlen : xs.length = ys.length)
    (hcap : 2 * ((blastAddAux g c xs ys).1.A + 1 +
      (blastAddAux g c xs ys).1.nodes.size) < 4294967296) :
    (blastAddAux g c xs ys).1.Wf ∧ SliceBound (blastAddAux g c xs ys).1 (blastAddAux g c xs ys).2 ∧
    (blastAddAux g c xs ys).2.length = xs.length ∧
    ∀ {w : Nat} (off : Nat) (_hoff : off + xs.length = w) (σ : Nat → Bool) (va vb : BitVec w),
      (∀ j < xs.length, g.evalLit σ (xs.getD j 0) = va.getLsbD (off + j)) →
      (∀ j < ys.length, g.evalLit σ (ys.getD j 0) = vb.getLsbD (off + j)) →
      g.evalLit σ c = BitVec.carry off va vb false →
      ∀ j < xs.length,
        (blastAddAux g c xs ys).1.evalLit σ ((blastAddAux g c xs ys).2.getD j 0) =
          (va + vb).getLsbD (off + j) := by
  induction xs generalizing g c ys with
  | nil =>
    cases ys with
    | nil =>
      dsimp only [blastAddAux]
      exact ⟨hwf, fun _ h => False.elim (by simp at h), rfl,
        fun _ _ _ _ _ _ _ _ _ hj => False.elim (by simp at hj)⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      have hlen' : xs.length = ys.length := by omega
      dsimp only [blastAddAux] at hcap ⊢
      have hx : LitBound g x := hxs x List.mem_cons_self
      have hy : LitBound g y := hys y List.mem_cons_self
      let g1 := (mkXor g x y).1
      let xy := (mkXor g x y).2
      let g2 := (mkXor g1 xy c).1
      let g3 := (mkAnd g2 x y).1
      let g4 := (mkAnd g3 xy c).1
      let r5 := mkOr g4 (mkAnd g2 x y).2 (mkAnd g3 xy c).2
      have hle_tail : r5.1 ≤ (blastAddAux r5.1 r5.2 xs ys).1 := blastAddAux_le _ _ xs ys
      have hle4 : g4 ≤ (blastAddAux r5.1 r5.2 xs ys).1 := aig_le_trans (mkOr_le _ _ _) hle_tail
      have hle3 : g3 ≤ (blastAddAux r5.1 r5.2 xs ys).1 := aig_le_trans (mkAnd_le _ _ _) hle4
      have hle2 : g2 ≤ (blastAddAux r5.1 r5.2 xs ys).1 := aig_le_trans (mkAnd_le _ _ _) hle3
      have hle1 : g1 ≤ (blastAddAux r5.1 r5.2 xs ys).1 := aig_le_trans (mkXor_le _ _ _) hle2
      have r1 := mkXor_spec hwf hx hy
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle1)) hcap)
      have r2 := mkXor_spec r1.2.1 r1.2.2.1 (litBound_extend r1.1 hc)
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle2)) hcap)
      have hle02 := aig_le_trans r1.1 r2.1
      have r3 := mkAnd_spec r2.2.1 (litBound_extend hle02 hx) (litBound_extend hle02 hy)
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle2)) hcap)
      have hle03 := aig_le_trans hle02 r3.1
      have r4 := mkAnd_spec r3.2.1 (litBound_extend (aig_le_trans r2.1 r3.1) r1.2.2.1)
        (litBound_extend hle03 hc)
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle3)) hcap)
      have hle04 := aig_le_trans hle03 r4.1
      have r5s := mkOr_spec r4.2.1 (litBound_extend r4.1 r3.2.2.1) r4.2.2.1
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle4)) hcap)
      have hle05 := aig_le_trans hle04 r5s.1
      have r6 := ih r5s.2.1 r5s.2.2.1
        (sliceBound_extend hle05 (fun l hl => hxs l (List.mem_cons_of_mem x hl)))
        (sliceBound_extend hle05 (fun l hl => hys l (List.mem_cons_of_mem y hl))) hlen' hcap
      refine ⟨r6.1, fun l hl => ?_, by simp [r6.2.2.1], ?_⟩
      · simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact litBound_extend
            (aig_le_trans r3.1 (aig_le_trans r4.1 (aig_le_trans r5s.1 hle_tail))) r2.2.2.1
        · exact r6.2.1 l hl
      · intro w off hoff σ va vb hxa hyb hcin j hj
        have hlt : off < w := by simp only [List.length_cons] at hoff; omega
        have hx0 : g.evalLit σ x = va.getLsbD off := by
          simpa using hxa 0 (Nat.zero_lt_succ _)
        have hy0 : g.evalLit σ y = vb.getLsbD off := by
          simpa using hyb 0 (Nat.zero_lt_succ _)
        cases j with
        | zero =>
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
          have hrest : g2 ≤ (blastAddAux r5.1 r5.2 xs ys).1 :=
            aig_le_trans r3.1 (aig_le_trans r4.1 (aig_le_trans r5s.1 hle_tail))
          rw [Aig.evalLit_extend_node hrest r2.2.2.1, r2.2.2.2 σ, r1.2.2.2 σ,
            Aig.evalLit_extend_node r1.1 hc, hx0, hy0, hcin, Bool.xor_assoc,
            ← BitVec.getLsbD_add hlt, Nat.add_zero]
        | succ k =>
          have hk : k < xs.length := by simpa using hj
          have hc_next : r5.1.evalLit σ r5.2 = BitVec.carry (off + 1) va vb false := by
            rw [r5s.2.2.2 σ, Aig.evalLit_extend_node r4.1 r3.2.2.1, r4.2.2.2 σ, r3.2.2.2 σ,
              Aig.evalLit_extend_node hle02 hx, Aig.evalLit_extend_node hle02 hy,
              Aig.evalLit_extend_node (aig_le_trans r2.1 r3.1) r1.2.2.1,
              Aig.evalLit_extend_node hle03 hc, r1.2.2.2 σ, hx0, hy0, hcin, BitVec.carry_succ]
            cases va.getLsbD off <;> cases vb.getLsbD off <;>
              cases BitVec.carry off va vb false <;> rfl
          have hsub := r6.2.2.2 (off + 1) (by simp at hoff; omega) σ va vb
            (fun m hm => by
              have h := hxa (m + 1) (Nat.succ_lt_succ hm)
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at h ⊢
              have hmB := hxs _ (List.mem_cons_of_mem x (List.getElem_mem hm))
              have heqx : xs[m] = xs[m]?.getD 0 := by
                rw [List.getElem?_eq_getElem hm, Option.getD_some]
              rw [heqx] at hmB
              rw [Aig.evalLit_extend_node hle05 hmB, h, Nat.add_assoc, Nat.add_comm 1 m])
            (fun m hm => by
              have h := hyb (m + 1) (Nat.succ_lt_succ hm)
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at h ⊢
              have hmy : m < ys.length := by omega
              have hmB := hys _ (List.mem_cons_of_mem y (List.getElem_mem hmy))
              have heqy : ys[m] = ys[m]?.getD 0 := by
                rw [List.getElem?_eq_getElem hmy, Option.getD_some]
              rw [heqy] at hmB
              rw [Aig.evalLit_extend_node hle05 hmB, h, Nat.add_assoc, Nat.add_comm 1 m])
            hc_next k hk
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at hsub ⊢
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using hsub

private theorem blastAdd_spec {g : Aig} (hwf : g.Wf) {w : Nat}
    {xs ys : List UInt32} (hxs : SliceBound g xs) (hys : SliceBound g ys)
    (hxlen : xs.length = w) (hylen : ys.length = w)
    (hcap : 2 * ((blastAdd g xs ys).1.A + 1 + (blastAdd g xs ys).1.nodes.size) < 4294967296) :
    let res := blastAdd g xs ys
    res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
      ∀ σ (va vb : BitVec w), SliceDenotes g σ xs va → SliceDenotes g σ ys vb →
        SliceDenotes res.1 σ res.2 (va + vb) := by
  have r := blastAddAux_spec hwf (litBound_zero g) hxs hys (hxlen.trans hylen.symm) hcap
  refine ⟨r.1, r.2.1, r.2.2.1.trans hxlen, fun σ va vb hva hvb => ⟨r.2.2.1.trans hxlen, ?_⟩⟩
  intro j hj
  have h := r.2.2.2 0 (by omega) σ va vb
    (fun m hm => by simpa using hva.2 m (by omega))
    (fun m hm => by simpa using hvb.2 m (by omega))
    (by simp) j (by omega)
  simpa [blastAdd] using h

private theorem blastMap_andBit {g : Aig} (hwf : g.Wf) {xs : List UInt32} {bit : UInt32}
    (hxs : SliceBound g xs) (hbit : LitBound g bit)
    (hcap : 2 * ((blastMap (fun g0 x => mkAnd g0 x bit) g xs).1.A + 1 +
      (blastMap (fun g0 x => mkAnd g0 x bit) g xs).1.nodes.size) < 4294967296) :
    (blastMap (fun g0 x => mkAnd g0 x bit) g xs).1.Wf ∧
    SliceBound (blastMap (fun g0 x => mkAnd g0 x bit) g xs).1
      (blastMap (fun g0 x => mkAnd g0 x bit) g xs).2 ∧
    (blastMap (fun g0 x => mkAnd g0 x bit) g xs).2.length = xs.length ∧
    ∀ σ i, i < xs.length →
      (blastMap (fun g0 x => mkAnd g0 x bit) g xs).1.evalLit σ
        ((blastMap (fun g0 x => mkAnd g0 x bit) g xs).2.getD i 0) =
        (g.evalLit σ (xs.getD i 0) && g.evalLit σ bit) := by
  induction xs generalizing g with
  | nil =>
    dsimp only [blastMap]
    exact ⟨hwf, fun _ h => False.elim (by simp at h), rfl,
      fun _ _ h => False.elim (by simp at h)⟩
  | cons x xs ih =>
    have htail := blastMap_le (fun g0 x => mkAnd g0 x bit) (fun g0 x => mkAnd_le g0 x bit)
      (mkAnd g x bit).1 xs
    have hcap0 : 2 * (g.A + 1 + g.nodes.size) < 4294967296 :=
      Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_left 2 (aig_size_le (aig_le_trans (mkAnd_le g x bit) htail)))
        (by simpa [blastMap] using hcap)
    have r1 := mkAnd_spec hwf (hxs x List.mem_cons_self) hbit hcap0
    have hxs' : SliceBound (mkAnd g x bit).1 xs :=
      sliceBound_extend r1.1 (fun l hl => hxs l (List.mem_cons_of_mem x hl))
    have r2 := ih r1.2.1 hxs' (litBound_extend r1.1 hbit) (by simpa [blastMap] using hcap)
    refine ⟨r2.1, fun l hl => ?_, by simp [blastMap, r2.2.2.1], fun σ i hi => ?_⟩
    · simp only [blastMap, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact litBound_extend htail r1.2.2.1
      · exact r2.2.1 l hl
    · cases i with
      | zero =>
        simp only [blastMap, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        rw [Aig.evalLit_extend_node htail r1.2.2.1, r1.2.2.2 σ]
      | succ j =>
        simp only [blastMap, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        have hj : j < xs.length := by simpa using hi
        have hbit' := r2.2.2.2 σ j hj
        simp only [List.getD_eq_getElem?_getD] at hbit' ⊢
        rw [hbit']
        have hmx := hxs _ (List.mem_cons_of_mem x (List.getElem_mem hj))
        have heqx : xs[j] = xs[j]?.getD 0 := by
          rw [List.getElem?_eq_getElem hj, Option.getD_some]
        rw [heqx] at hmx
        rw [Aig.evalLit_extend_node r1.1 hmx, Aig.evalLit_extend_node r1.1 hbit]

private theorem blastPProd_spec {w s : Nat} (hs : s < w) {g : Aig} (hwf : g.Wf)
    {xs : List UInt32} {bit : UInt32} (hxs : SliceBound g xs) (hbit : LitBound g bit)
    (hxlen : xs.length = w)
    (hcap : 2 * ((blastPProd w s g xs bit).1.A + 1 +
      (blastPProd w s g xs bit).1.nodes.size) < 4294967296) :
    let res := blastPProd w s g xs bit
    res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
      ∀ σ (va : BitVec w), SliceDenotes g σ xs va →
        SliceDenotes res.1 σ res.2 (if g.evalLit σ bit then va <<< s else 0) := by
  dsimp only [blastPProd] at hcap ⊢
  have hxsTake : SliceBound g (xs.take (w - s)) :=
    fun l hl => hxs l (List.mem_of_mem_take hl)
  have htlen : (xs.take (w - s)).length = w - s := by simp [hxlen]
  have r := blastMap_andBit hwf hxsTake hbit hcap
  have hmin : min s w = s := Nat.min_eq_left (Nat.le_of_lt hs)
  refine ⟨r.1, fun l hl => ?_, by simp [List.length_append, hmin, r.2.2.1, htlen]; omega, ?_⟩
  · simp only [List.mem_append, List.mem_replicate] at hl
    rcases hl with ⟨_, rfl⟩ | hl
    · exact litBound_zero _
    · exact r.2.1 l hl
  · intro σ va hva
    refine ⟨by simp [List.length_append, hmin, r.2.2.1, htlen]; omega, fun i hi => ?_⟩
    rw [List.getD_eq_getElem?_getD]
    by_cases his : i < s
    · have hget : (List.replicate (min s w) 0 ++
          (blastMap (fun g0 x => mkAnd g0 x bit) g (xs.take (w - s))).2)[i]? = some 0 := by
        rw [List.getElem?_append_left (by simp [hmin]; exact his), List.getElem?_replicate]
        simp [hmin, his]
      rw [hget, Option.getD_some, Aig.evalLit_zero]
      cases g.evalLit σ bit <;> simp [hi, his]
    · have hge : s ≤ i := Nat.le_of_not_lt his
      have hisub : i - s < w - s := by omega
      have hidx : i - (List.replicate (min s w) 0).length <
          (blastMap (fun g0 x => mkAnd g0 x bit) g (xs.take (w - s))).2.length := by
        simp [hmin, r.2.2.1, htlen]; exact hisub
      rw [List.getElem?_append_right (by simp [hmin]; exact hge)]
      simp only [List.length_replicate, hmin]
      have hget : (blastMap (fun g0 x => mkAnd g0 x bit) g (xs.take (w - s))).2[i - s]? =
          some ((blastMap (fun g0 x => mkAnd g0 x bit) g (xs.take (w - s))).2.getD (i - s) 0) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [hmin] using hidx),
          Option.getD_some]
      rw [hget, Option.getD_some, r.2.2.2 σ (i - s) (by rw [htlen]; exact hisub)]
      have htake : (xs.take (w - s)).getD (i - s) 0 = xs.getD (i - s) 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
        simp [hisub]
      rw [htake, hva.2 (i - s) (by omega)]
      cases hb : g.evalLit σ bit <;>
        simp [BitVec.getLsbD_shiftLeft, decide_eq_true hi, decide_eq_false his]

private theorem blastMulAux_spec {w : Nat} (xs ys : List UInt32) (s : Nat) (hs : s < w)
    {g : Aig} (hwf : g.Wf) (hxs : SliceBound g xs) (hys : SliceBound g ys)
    (hxlen : xs.length = w) (hylen : ys.length = w)
    (hcap : 2 * ((blastMulAux w xs ys s g).1.A + 1 +
      (blastMulAux w xs ys s g).1.nodes.size) < 4294967296) :
    let res := blastMulAux w xs ys s g
    res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
      ∀ σ (va vb : BitVec w), SliceDenotes g σ xs va → SliceDenotes g σ ys vb →
        SliceDenotes res.1 σ res.2 (va.mulRec vb s) := by
  induction s generalizing g with
  | zero =>
    dsimp only [blastMulAux] at hcap ⊢
    have hm0 : ys.getD 0 0 ∈ ys := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem (by omega)
    have r := blastPProd_spec hs hwf hxs (hys _ hm0) hxlen hcap
    refine ⟨r.1, r.2.1, r.2.2.1, fun σ va vb hva hvb => ?_⟩
    have hd := r.2.2.2 σ va hva
    have hy0 : g.evalLit σ (ys.getD 0 0) = vb.getLsbD 0 := hvb.2 0 (by omega)
    rw [hy0] at hd
    refine ⟨hd.1, fun j hj => ?_⟩
    rw [hd.2 j hj, BitVec.mulRec_zero_eq]
    cases vb.getLsbD 0 <;> simp [BitVec.shiftLeft_zero]
  | succ s ih =>
    dsimp only [blastMulAux] at hcap ⊢
    have hle_pp : (blastMulAux w xs ys s g).1 ≤
        (blastPProd w (s + 1) (blastMulAux w xs ys s g).1 xs (ys.getD (s + 1) 0)).1 :=
      blastPProd_le w (s + 1) _ xs _
    have hle_add := blastAddAux_le
      (blastPProd w (s + 1) (blastMulAux w xs ys s g).1 xs (ys.getD (s + 1) 0)).1 0
      (blastMulAux w xs ys s g).2
      (blastPProd w (s + 1) (blastMulAux w xs ys s g).1 xs (ys.getD (s + 1) 0)).2
    have hcap1 : 2 * ((blastMulAux w xs ys s g).1.A + 1 +
        (blastMulAux w xs ys s g).1.nodes.size) < 4294967296 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le (aig_le_trans hle_pp hle_add))) hcap
    have rAcc := ih (by omega) hwf hxs hys hcap1
    have hle01 := blastMulAux_le w xs ys s g
    have hm1 : ys.getD (s + 1) 0 ∈ ys := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem (by omega)
    have hbit : LitBound (blastMulAux w xs ys s g).1 (ys.getD (s + 1) 0) :=
      litBound_extend hle01 (hys _ hm1)
    have hcap2 : 2 * ((blastPProd w (s + 1) (blastMulAux w xs ys s g).1 xs
        (ys.getD (s + 1) 0)).1.A + 1 +
        (blastPProd w (s + 1) (blastMulAux w xs ys s g).1 xs
          (ys.getD (s + 1) 0)).1.nodes.size) < 4294967296 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_add)) hcap
    have rPP := blastPProd_spec hs rAcc.1 (sliceBound_extend hle01 hxs) hbit hxlen hcap2
    have rAdd := blastAdd_spec rPP.1 (sliceBound_extend hle_pp rAcc.2.1) rPP.2.1
      rAcc.2.2.1 rPP.2.2.1 hcap
    refine ⟨rAdd.1, rAdd.2.1, rAdd.2.2.1, fun σ va vb hva hvb => ?_⟩
    have hacc := rAcc.2.2.2 σ va vb hva hvb
    have hacc' := hacc.extend hle_pp rAcc.2.1
    have hva' := hva.extend hle01 hxs
    have hpp := rPP.2.2.2 σ va hva'
    have hys1 : (blastMulAux w xs ys s g).1.evalLit σ (ys.getD (s + 1) 0) =
        vb.getLsbD (s + 1) := by
      rw [Aig.evalLit_extend_node hle01 (hys _ hm1), hvb.2 (s + 1) (by omega)]
    rw [hys1] at hpp
    have hsum := rAdd.2.2.2 σ (va.mulRec vb s)
      (if vb.getLsbD (s + 1) then va <<< (s + 1) else 0) hacc' hpp
    have hrec : va.mulRec vb (s + 1) =
        va.mulRec vb s + (if vb.getLsbD (s + 1) = true then va <<< (s + 1) else 0) :=
      BitVec.mulRec_succ_eq va vb s
    rw [← hrec] at hsum
    exact hsum

private theorem blastMul_spec {w : Nat} {g : Aig} (hwf : g.Wf)
    {xs ys : List UInt32} (hxs : SliceBound g xs) (hys : SliceBound g ys)
    (hxlen : xs.length = w) (hylen : ys.length = w)
    (hcap : 2 * ((blastMul w g xs ys).1.A + 1 + (blastMul w g xs ys).1.nodes.size) < 4294967296) :
    let res := blastMul w g xs ys
    res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
      ∀ σ (va vb : BitVec w), SliceDenotes g σ xs va → SliceDenotes g σ ys vb →
        SliceDenotes res.1 σ res.2 (va * vb) := by
  cases w with
  | zero =>
    refine ⟨hwf, fun _ h => False.elim (by simp [blastMul] at h), rfl,
      fun _ _ _ _ _ => ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩⟩
  | succ w' =>
    have r := blastMulAux_spec xs ys w' (Nat.lt_succ_self w') hwf hxs hys hxlen hylen
      (by simpa [blastMul] using hcap)
    refine ⟨r.1, r.2.1, r.2.2.1, fun σ va vb hva hvb => ?_⟩
    have hm := r.2.2.2 σ va vb hva hvb
    have hmul : va * vb = va.mulRec vb w' := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_mul]
      have hrec := BitVec.mulRec_succ_eq va vb w'
      have hge : vb.getLsbD (w' + 1) = false := BitVec.getLsbD_of_ge vb _ (by omega)
      simp only [hge, Bool.false_eq_true, ↓reduceIte] at hrec
      rw [hrec]
      simp
    simpa [blastMul, ← hmul] using hm

private theorem blastShl_spec {w k : Nat} {g : Aig} {xs : List UInt32}
    (hxs : SliceBound g xs) (hxlen : xs.length = w) :
    SliceBound g (blastShl w k xs) ∧ (blastShl w k xs).length = w ∧
      ∀ σ (v : BitVec w), SliceDenotes g σ xs v →
        SliceDenotes g σ (blastShl w k xs) (v <<< k) := by
  have hlen : (blastShl w k xs).length = w := by
    simp [blastShl, hxlen]; omega
  refine ⟨fun l hl => ?_, hlen, fun σ v hv => ⟨hlen, fun i hi => ?_⟩⟩
  · simp only [blastShl, List.mem_append, List.mem_replicate] at hl
    rcases hl with ⟨_, rfl⟩ | hl
    · exact litBound_zero g
    · exact hxs l (List.mem_of_mem_take hl)
  · rw [blastShl, List.getD_eq_getElem?_getD]
    by_cases hik : i < min k w
    · have hget : (List.replicate (min k w) 0 ++ xs.take (w - k))[i]? = some 0 := by
        rw [List.getElem?_append_left (by simp [hik]), List.getElem?_replicate]
        simp [hik]
      rw [hget, Option.getD_some, Aig.evalLit_zero]
      have hik' : i < k := by omega
      simp [BitVec.getLsbD_shiftLeft, hik']
    · have hge : min k w ≤ i := Nat.le_of_not_lt hik
      have hge_k : k ≤ i := by omega
      have hisub : i - min k w < (xs.take (w - k)).length := by simp [hxlen]; omega
      rw [List.getElem?_append_right (by simp [hge])]
      simp only [List.length_replicate] at hisub ⊢
      have hmin : min k w ≤ k := Nat.min_le_left k w
      have hidx : i - min k w = i - k := by omega
      have heq : (xs.take (w - k))[i - min k w]? = some (xs.getD (i - k) 0) := by
        have hlt_take : i - k < w - k := by omega
        have hlt_xs : i - k < xs.length := by omega
        simp only [hidx, List.getElem?_take, hlt_take, ↓reduceIte,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_xs, Option.getD_some]
      rw [heq, Option.getD_some, hv.2 (i - k) (by omega)]
      simp [BitVec.getLsbD_shiftLeft, decide_eq_true hi, decide_eq_false (by omega : ¬ i < k)]

private theorem blastLshr_spec {w k : Nat} {g : Aig} {xs : List UInt32}
    (hxs : SliceBound g xs) (hxlen : xs.length = w) :
    SliceBound g (blastLshr w k xs) ∧ (blastLshr w k xs).length = w ∧
      ∀ σ (v : BitVec w), SliceDenotes g σ xs v →
        SliceDenotes g σ (blastLshr w k xs) (v >>> k) := by
  have hlen : (blastLshr w k xs).length = w := by
    simp [blastLshr, hxlen]; omega
  refine ⟨fun l hl => ?_, hlen, fun σ v hv => ⟨hlen, fun i hi => ?_⟩⟩
  · simp only [blastLshr, List.mem_append, List.mem_replicate] at hl
    rcases hl with hl | ⟨_, rfl⟩
    · exact hxs l (List.mem_of_mem_drop hl)
    · exact litBound_zero g
  · rw [blastLshr, List.getD_eq_getElem?_getD]
    by_cases hid : i < w - min k w
    · have hlt : i < (xs.drop (min k w)).length := by simp [hxlen]; exact hid
      rw [List.getElem?_append_left hlt, List.getElem?_drop]
      have hki : min k w + i < w := by omega
      have heq : min k w + i = k + i := by omega
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hget : xs[min k w + i]'(by omega) = xs.getD (k + i) 0 := by
        have hidx_eq : xs[min k w + i]'(by omega) = xs[k + i]'(by omega) := by
          congr 1
        rw [hidx_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
          Option.getD_some]
      rw [hget, hv.2 (k + i) (by omega), BitVec.getLsbD_ushiftRight]
    · have hge : (xs.drop (min k w)).length ≤ i := by simp [hxlen]; omega
      rw [List.getElem?_append_right hge, List.getElem?_replicate]
      have hsub : i - (xs.drop (min k w)).length < min k w := by simp [hxlen] at hge ⊢; omega
      simp only [hsub, ↓reduceIte, Option.getD_some, Aig.evalLit_zero, BitVec.getLsbD_ushiftRight]
      have hge_w : w ≤ k + i := by simp [hxlen] at hge; omega
      exact (BitVec.getLsbD_of_ge v _ hge_w).symm

private theorem blastZext_spec {w w' : Nat} {g : Aig} {xs : List UInt32}
    (hxs : SliceBound g xs) (hxlen : xs.length = w) :
    SliceBound g (blastZext w w' xs) ∧ (blastZext w w' xs).length = w' ∧
      ∀ σ (v : BitVec w), SliceDenotes g σ xs v →
        SliceDenotes g σ (blastZext w w' xs) (v.setWidth w') := by
  have hlen : (blastZext w w' xs).length = w' := by
    simp [blastZext, hxlen]; omega
  refine ⟨fun l hl => ?_, hlen, fun σ v hv => ⟨hlen, fun i hi => ?_⟩⟩
  · simp only [blastZext, List.mem_append, List.mem_replicate] at hl
    rcases hl with hl | ⟨_, rfl⟩
    · exact hxs l (List.mem_of_mem_take hl)
    · exact litBound_zero g
  · rw [blastZext, List.getD_eq_getElem?_getD]
    by_cases hiw : i < w
    · have hlt : i < (xs.take w').length := by simp [hxlen]; omega
      rw [List.getElem?_append_left hlt, List.getElem?_take]
      simp only [hi, ↓reduceIte, List.getElem?_eq_getElem (by omega : i < xs.length),
        Option.getD_some]
      have hget : xs[i]'(by omega) = xs.getD i 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hget, hv.2 i hiw, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
    · have hge : (xs.take w').length ≤ i := by simp [hxlen]; omega
      rw [List.getElem?_append_right hge, List.getElem?_replicate]
      have hsub : i - (xs.take w').length < w' - w := by simp [hxlen] at hge ⊢; omega
      simp only [hsub, ↓reduceIte, Option.getD_some, Aig.evalLit_zero, BitVec.getLsbD_setWidth,
        decide_eq_true hi, Bool.true_and]
      exact (BitVec.getLsbD_of_ge v i (by omega)).symm

private theorem blastSext_spec {w w' : Nat} {g : Aig} {xs : List UInt32}
    (hxs : SliceBound g xs) (hxlen : xs.length = w) :
    SliceBound g (blastSext w w' xs) ∧ (blastSext w w' xs).length = w' ∧
      ∀ σ (v : BitVec w), SliceDenotes g σ xs v →
        SliceDenotes g σ (blastSext w w' xs) (v.signExtend w') := by
  have hlen : (blastSext w w' xs).length = w' := by
    simp [blastSext, hxlen]; omega
  refine ⟨fun l hl => ?_, hlen, fun σ v hv => ⟨hlen, fun i hi => ?_⟩⟩
  · simp only [blastSext, List.mem_append, List.mem_replicate] at hl
    rcases hl with hl | ⟨_, rfl⟩
    · exact hxs l (List.mem_of_mem_take hl)
    · cases hw0 : w with
      | zero => simp [litBound_zero]
      | succ wm =>
        have hlt : wm < xs.length := by rw [hxlen, hw0]; omega
        simp only [beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact hxs _ (List.getElem_mem hlt)
  · rw [blastSext, List.getD_eq_getElem?_getD]
    by_cases hiw : i < w
    · have hlt : i < (xs.take w').length := by simp [hxlen]; omega
      rw [List.getElem?_append_left hlt, List.getElem?_take]
      simp only [hi, ↓reduceIte, List.getElem?_eq_getElem (by omega : i < xs.length),
        Option.getD_some]
      have hget : xs[i]'(by omega) = xs.getD i 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hget, hv.2 i hiw, BitVec.getLsbD_signExtend, decide_eq_true hi, Bool.true_and]
      simp only [hiw, ↓reduceIte]
    · have hge : (xs.take w').length ≤ i := by simp [hxlen]; omega
      rw [List.getElem?_append_right hge, List.getElem?_replicate]
      have hsub : i - (xs.take w').length < w' - w := by simp [hxlen] at hge ⊢; omega
      simp only [hsub, ↓reduceIte, Option.getD_some, BitVec.getLsbD_signExtend,
        decide_eq_true hi, Bool.true_and, hiw]
      by_cases hw0 : w = 0
      · simp only [hw0, beq_self_eq_true, ↓reduceIte, Aig.evalLit_zero, BitVec.msb_eq_getLsbD_last]
        exact (BitVec.getLsbD_of_ge v _ (by omega)).symm
      · have hpos : (w == 0) = false := beq_false_of_ne hw0
        simp only [hpos, ↓reduceIte, Bool.false_eq_true]
        have hlt : w - 1 < w := by omega
        rw [hv.2 (w - 1) hlt, BitVec.msb_eq_getLsbD_last]

private def EnvBound (g : Aig) (aigEnv : List (List UInt32)) (ws : List Nat) : Prop :=
  aigEnv.length = ws.length ∧
    ∀ i (hi : i < ws.length), SliceBound g (aigEnv.getD i []) ∧ (aigEnv.getD i []).length = ws[i]'hi

private def EnvDenotes (g : Aig) (σ : Nat → Bool) (aigEnv : List (List UInt32))
    (valEnv : List (Σ w, BitVec w)) : Prop :=
  aigEnv.length = valEnv.length ∧
    ∀ i (hi : i < valEnv.length), SliceDenotes g σ (aigEnv.getD i []) (valEnv[i]'hi).2

private theorem envBound_extend {g g' : Aig} (hext : g ≤ g') {aigEnv : List (List UInt32)}
    {ws : List Nat} (h : EnvBound g aigEnv ws) : EnvBound g' aigEnv ws :=
  ⟨h.1, fun i hi => ⟨sliceBound_extend hext (h.2 i hi).1, (h.2 i hi).2⟩⟩

private theorem envDenotes_extend {g g' : Aig} (hext : g ≤ g') {σ : Nat → Bool}
    {aigEnv : List (List UInt32)} {valEnv : List (Σ w, BitVec w)}
    (hb : EnvBound g aigEnv (valEnv.map Sigma.fst))
    (hd : EnvDenotes g σ aigEnv valEnv) : EnvDenotes g' σ aigEnv valEnv :=
  ⟨hd.1, fun i hi =>
    (hd.2 i hi).extend hext (hb.2 i (by simpa using hi)).1⟩

private theorem blastExprEnv_spec (σ : Nat → Bool) {g : Aig} (hwf : g.Wf)
    {aigEnv : List (List UInt32)} {valEnv : List (Σ w, BitVec w)}
    (hb : EnvBound g aigEnv (valEnv.map Sigma.fst))
    (hd : EnvDenotes g σ aigEnv valEnv)
    {w : Nat} (e : ArExpr w) (hvars : e.varsInEnv g.A (valEnv.map Sigma.fst) = true)
    (hcap : 2 * ((blastExprEnv g aigEnv e).1.A + 1 +
      (blastExprEnv g aigEnv e).1.nodes.size) < 4294967296) :
    let res := blastExprEnv g aigEnv e
    res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
      SliceDenotes res.1 σ res.2 (e.evalEnv σ valEnv) := by
  induction e generalizing g with
  | var base w =>
    simp only [ArExpr.varsInEnv, decide_eq_true_eq] at hvars
    dsimp only [blastExprEnv] at hcap ⊢
    have hlt2 : ∀ k, k ≤ g.A → 2 * k < 4294967296 := fun k hk => by omega
    refine ⟨hwf, fun l hl => ?_, by simp, ⟨by simp, fun i hi => ?_⟩⟩
    · simp only [List.mem_map, List.mem_range] at hl
      rcases hl with ⟨i, hi, rfl⟩
      have hsh := (u32_two_mul_shr1 (base + i) (hlt2 _ (by omega))).1
      simp only [LitBound, hsh]; omega
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
        (show i < ((List.range w).map fun i => UInt32.ofNat (2 * (base + i))).length by simp [hi]),
        Option.getD_some, List.getElem_map, List.getElem_range]
      have hpair := u32_two_mul_shr1 (base + i) (hlt2 _ (by omega))
      simp only [Aig.evalLit, hpair.1, hpair.2]
      rw [show ((0 : UInt32) != 0) = false from rfl, Bool.xor_false]
      rw [Aig.evalNode_atom _ _ (by omega) (by omega)]
      exact (evalVar_getLsbD σ base w i hi).symm
  | const w v =>
    dsimp only [blastExprEnv]
    refine ⟨hwf, fun l hl => ?_, by simp, ⟨by simp, fun i hi => ?_⟩⟩
    · simp only [List.mem_map, List.mem_range] at hl
      rcases hl with ⟨i, _, rfl⟩
      split
      · exact litBound_one g
      · exact litBound_zero g
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
        (show i < ((List.range w).map fun i => if v.getLsbD i then (1 : UInt32) else 0).length by
          simp [hi]),
        Option.getD_some, List.getElem_map, List.getElem_range]
      split
      · next hv => rw [Aig.evalLit_one]; exact hv.symm
      · next hv =>
        rw [Aig.evalLit_zero]
        exact (Bool.eq_false_iff.mpr hv).symm
  | ref idx w =>
    simp only [ArExpr.varsInEnv, decide_eq_true_eq, beq_iff_eq] at hvars
    rcases hvars with ⟨hidx, hweq⟩
    have hidx' : idx < valEnv.length := by simpa using hidx
    have hweq' : (valEnv[idx]'hidx').1 = w := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hidx', Option.map_some, Option.getD_some] at hweq
      exact hweq
    have hbIdx := hb.2 idx hidx
    have hlen : (aigEnv.getD idx []).length = w := by
      rw [hbIdx.2, List.getElem_map]; exact hweq'
    dsimp only [blastExprEnv]
    refine ⟨hwf, hbIdx.1, hlen, ⟨hlen, fun i hi => ?_⟩⟩
    have hdIdx := hd.2 idx hidx'
    have hvget : valEnv.getD idx ⟨0, 0#0⟩ = valEnv[idx]'hidx' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx', Option.getD_some]
    simp only [ArExpr.evalEnv, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
    exact (hdIdx.2 i (by omega)).trans
      (congrArg (fun p : (Σ w, BitVec w) => p.2.getLsbD i) hvget.symm)
  | bnot a ih =>
    have ra := ih hwf hb hd hvars (by simpa [blastExprEnv] using hcap)
    refine ⟨ra.1, fun l hl => ?_, by simp [blastExprEnv, ra.2.2.1], ?_⟩
    · simp only [blastExprEnv, List.mem_map] at hl
      rcases hl with ⟨x, hx, rfl⟩
      exact litBound_xor_one (ra.2.1 x hx)
    · simpa [blastExprEnv, ArExpr.evalEnv] using sliceDenotes_map_not ra.2.2.2
  | @band w a b iha ihb =>
    simp only [ArExpr.varsInEnv, Bool.and_eq_true] at hvars
    dsimp only [blastExprEnv] at hcap ⊢
    have hle_ab := blastExprEnv_le (blastExprEnv g aigEnv a).1 aigEnv b
    have hle_zip := blastZip_le _ mkAnd_le (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).1
      (blastExprEnv g aigEnv a).2 (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).2
    have hcapA := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left 2 (aig_size_le (aig_le_trans hle_ab hle_zip))) hcap
    have ra := iha hwf hb hd hvars.1 hcapA
    have hleA := blastExprEnv_le g aigEnv a
    have hvarsB : b.varsInEnv (blastExprEnv g aigEnv a).1.A (valEnv.map Sigma.fst) = true := by
      rw [← hleA.1]; exact hvars.2
    have hcapB := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_zip)) hcap
    have hbA := envBound_extend hleA hb
    have rb := ihb ra.1 hbA (envDenotes_extend hleA hb hd) hvarsB hcapB
    have rz := blastZip_spec (op := (· && ·)) mkAnd_le
      (fun {_} hwf0 {_ _} ha0 hb0 hc0 =>
        mkAnd_spec hwf0 ha0 hb0
          (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le (mkAnd_le _ _ _))) hc0))
      rb.1 (sliceBound_extend hle_ab ra.2.1) rb.2.1 (ra.2.2.1.trans rb.2.2.1.symm) hcap
    refine ⟨rz.1, rz.2.1, rz.2.2.1.trans ra.2.2.1,
      ⟨rz.2.2.1.trans ra.2.2.1, fun i hi => ?_⟩⟩
    have hm : (blastExprEnv g aigEnv a).2.getD i 0 ∈ (blastExprEnv g aigEnv a).2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ra.2.2.1]; exact hi),
        Option.getD_some]
      exact List.getElem_mem (by rw [ra.2.2.1]; exact hi)
    rw [rz.2.2.2 σ i (by rw [ra.2.2.1]; exact hi),
      Aig.evalLit_extend_node hle_ab (ra.2.1 _ hm),
      ra.2.2.2.2 i hi, rb.2.2.2.2 i hi]
    simp [ArExpr.evalEnv, BitVec.getLsbD_and]
  | @bor w a b iha ihb =>
    simp only [ArExpr.varsInEnv, Bool.and_eq_true] at hvars
    dsimp only [blastExprEnv] at hcap ⊢
    have hle_ab := blastExprEnv_le (blastExprEnv g aigEnv a).1 aigEnv b
    have hle_zip := blastZip_le _ mkOr_le (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).1
      (blastExprEnv g aigEnv a).2 (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).2
    have hcapA := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left 2 (aig_size_le (aig_le_trans hle_ab hle_zip))) hcap
    have ra := iha hwf hb hd hvars.1 hcapA
    have hleA := blastExprEnv_le g aigEnv a
    have hvarsB : b.varsInEnv (blastExprEnv g aigEnv a).1.A (valEnv.map Sigma.fst) = true := by
      rw [← hleA.1]; exact hvars.2
    have hcapB := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_zip)) hcap
    have rb := ihb ra.1 (envBound_extend hleA hb)
      (envDenotes_extend hleA hb hd) hvarsB hcapB
    have rz := blastZip_spec (op := (· || ·)) mkOr_le
      (fun {_} hwf0 {_ _} ha0 hb0 hc0 =>
        mkOr_spec hwf0 ha0 hb0
          (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le (mkOr_le _ _ _))) hc0))
      rb.1 (sliceBound_extend hle_ab ra.2.1) rb.2.1 (ra.2.2.1.trans rb.2.2.1.symm) hcap
    refine ⟨rz.1, rz.2.1, rz.2.2.1.trans ra.2.2.1,
      ⟨rz.2.2.1.trans ra.2.2.1, fun i hi => ?_⟩⟩
    have hm : (blastExprEnv g aigEnv a).2.getD i 0 ∈ (blastExprEnv g aigEnv a).2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ra.2.2.1]; exact hi),
        Option.getD_some]
      exact List.getElem_mem (by rw [ra.2.2.1]; exact hi)
    rw [rz.2.2.2 σ i (by rw [ra.2.2.1]; exact hi),
      Aig.evalLit_extend_node hle_ab (ra.2.1 _ hm),
      ra.2.2.2.2 i hi, rb.2.2.2.2 i hi]
    simp [ArExpr.evalEnv, BitVec.getLsbD_or]
  | @bxor w a b iha ihb =>
    simp only [ArExpr.varsInEnv, Bool.and_eq_true] at hvars
    dsimp only [blastExprEnv] at hcap ⊢
    have hle_ab := blastExprEnv_le (blastExprEnv g aigEnv a).1 aigEnv b
    have hle_zip := blastZip_le _ mkXor_le (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).1
      (blastExprEnv g aigEnv a).2 (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).2
    have hcapA := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left 2 (aig_size_le (aig_le_trans hle_ab hle_zip))) hcap
    have ra := iha hwf hb hd hvars.1 hcapA
    have hleA := blastExprEnv_le g aigEnv a
    have hvarsB : b.varsInEnv (blastExprEnv g aigEnv a).1.A (valEnv.map Sigma.fst) = true := by
      rw [← hleA.1]; exact hvars.2
    have hcapB := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_zip)) hcap
    have rb := ihb ra.1 (envBound_extend hleA hb)
      (envDenotes_extend hleA hb hd) hvarsB hcapB
    have rz := blastZip_spec (op := (· ^^ ·)) mkXor_le
      (fun {_} hwf0 {_ _} ha0 hb0 hc0 => mkXor_spec hwf0 ha0 hb0 hc0)
      rb.1 (sliceBound_extend hle_ab ra.2.1) rb.2.1 (ra.2.2.1.trans rb.2.2.1.symm) hcap
    refine ⟨rz.1, rz.2.1, rz.2.2.1.trans ra.2.2.1,
      ⟨rz.2.2.1.trans ra.2.2.1, fun i hi => ?_⟩⟩
    have hm : (blastExprEnv g aigEnv a).2.getD i 0 ∈ (blastExprEnv g aigEnv a).2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ra.2.2.1]; exact hi),
        Option.getD_some]
      exact List.getElem_mem (by rw [ra.2.2.1]; exact hi)
    rw [rz.2.2.2 σ i (by rw [ra.2.2.1]; exact hi),
      Aig.evalLit_extend_node hle_ab (ra.2.1 _ hm),
      ra.2.2.2.2 i hi, rb.2.2.2.2 i hi]
    simp [ArExpr.evalEnv, BitVec.getLsbD_xor]
  | @add w a b iha ihb =>
    simp only [ArExpr.varsInEnv, Bool.and_eq_true] at hvars
    dsimp only [blastExprEnv] at hcap ⊢
    have hle_ab := blastExprEnv_le (blastExprEnv g aigEnv a).1 aigEnv b
    have hle_add := blastAddAux_le (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).1 0
      (blastExprEnv g aigEnv a).2 (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).2
    have hcapA := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left 2 (aig_size_le (aig_le_trans hle_ab hle_add))) hcap
    have ra := iha hwf hb hd hvars.1 hcapA
    have hleA := blastExprEnv_le g aigEnv a
    have hvarsB : b.varsInEnv (blastExprEnv g aigEnv a).1.A (valEnv.map Sigma.fst) = true := by
      rw [← hleA.1]; exact hvars.2
    have hcapB := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_add)) hcap
    have rb := ihb ra.1 (envBound_extend hleA hb)
      (envDenotes_extend hleA hb hd) hvarsB hcapB
    have radd := blastAdd_spec rb.1 (sliceBound_extend hle_ab ra.2.1) rb.2.1
      ra.2.2.1 rb.2.2.1 hcap
    refine ⟨radd.1, radd.2.1, radd.2.2.1, ?_⟩
    exact radd.2.2.2 σ (a.evalEnv σ valEnv) (b.evalEnv σ valEnv)
      (ra.2.2.2.extend hle_ab ra.2.1) rb.2.2.2
  | @mul w a b iha ihb =>
    simp only [ArExpr.varsInEnv, Bool.and_eq_true] at hvars
    dsimp only [blastExprEnv] at hcap ⊢
    have hle_ab := blastExprEnv_le (blastExprEnv g aigEnv a).1 aigEnv b
    have hle_mul : (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).1 ≤
        (blastMul w (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).1
          (blastExprEnv g aigEnv a).2
          (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).2).1 := by
      cases w with
      | zero => exact aig_le_refl _
      | succ _ => exact blastMulAux_le _ _ _ _ _
    have hcapA := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left 2 (aig_size_le (aig_le_trans hle_ab hle_mul))) hcap
    have ra := iha hwf hb hd hvars.1 hcapA
    have hleA := blastExprEnv_le g aigEnv a
    have hvarsB : b.varsInEnv (blastExprEnv g aigEnv a).1.A (valEnv.map Sigma.fst) = true := by
      rw [← hleA.1]; exact hvars.2
    have hcapB := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_mul)) hcap
    have rb := ihb ra.1 (envBound_extend hleA hb)
      (envDenotes_extend hleA hb hd) hvarsB hcapB
    have rmul := blastMul_spec rb.1 (sliceBound_extend hle_ab ra.2.1) rb.2.1
      ra.2.2.1 rb.2.2.1 hcap
    refine ⟨rmul.1, rmul.2.1, rmul.2.2.1, ?_⟩
    exact rmul.2.2.2 σ (a.evalEnv σ valEnv) (b.evalEnv σ valEnv)
      (ra.2.2.2.extend hle_ab ra.2.1) rb.2.2.2
  | shl a k ih =>
    have ra := ih hwf hb hd hvars (by simpa [blastExprEnv] using hcap)
    have rs := blastShl_spec (k := k) ra.2.1 ra.2.2.1
    exact ⟨ra.1, rs.1, rs.2.1, rs.2.2 σ _ ra.2.2.2⟩
  | lshr a k ih =>
    have ra := ih hwf hb hd hvars (by simpa [blastExprEnv] using hcap)
    have rs := blastLshr_spec (k := k) ra.2.1 ra.2.2.1
    exact ⟨ra.1, rs.1, rs.2.1, rs.2.2 σ _ ra.2.2.2⟩
  | zext w' a ih =>
    have ra := ih hwf hb hd hvars (by simpa [blastExprEnv] using hcap)
    have rs := blastZext_spec (w' := w') ra.2.1 ra.2.2.1
    exact ⟨ra.1, rs.1, rs.2.1, rs.2.2 σ _ ra.2.2.2⟩
  | sext w' a ih =>
    have ra := ih hwf hb hd hvars (by simpa [blastExprEnv] using hcap)
    have rs := blastSext_spec (w' := w') ra.2.1 ra.2.2.1
    exact ⟨ra.1, rs.1, rs.2.1, rs.2.2 σ _ ra.2.2.2⟩

private theorem blastExpr_spec {g : Aig} (hwf : g.Wf) {w : Nat} (e : ArExpr w)
    (hvars : e.varsIn g.A = true)
    (hcap : 2 * ((blastExpr g e).1.A + 1 + (blastExpr g e).1.nodes.size) < 4294967296) :
    let res := blastExpr g e
    res.1.Wf ∧ SliceBound res.1 res.2 ∧ res.2.length = w ∧
      ∀ σ, SliceDenotes res.1 σ res.2 (e.eval σ) :=
  let r0 := blastExprEnv_spec (aigEnv := []) (valEnv := []) (fun _ => false) hwf
    ⟨rfl, fun _ hi => by simp at hi⟩ ⟨rfl, fun _ hi => by simp at hi⟩ e hvars hcap
  ⟨r0.1, r0.2.1, r0.2.2.1, fun σ =>
    (blastExprEnv_spec (aigEnv := []) (valEnv := []) σ hwf
      ⟨rfl, fun _ hi => by simp at hi⟩ ⟨rfl, fun _ hi => by simp at hi⟩ e hvars hcap).2.2.2⟩

private theorem evalProgRev_widths (σ : Nat → Bool) (prog : List (Σ w, ArExpr w)) :
    (evalProgRev σ prog).map Sigma.fst = progWidths prog := by
  induction prog with
  | nil => rfl
  | cons hd rest ih => simp [evalProgRev, progWidths, ih]

private theorem blastProgRev_spec {g : Aig} (hwf : g.Wf) (prog : List (Σ w, ArExpr w))
    (hvars : progVarsIn g.A prog = true)
    (hcap : 2 * ((blastProgRev g prog).1.A + 1 + (blastProgRev g prog).1.nodes.size) < 4294967296) :
    let res := blastProgRev g prog
    res.1.Wf ∧ EnvBound res.1 res.2 (progWidths prog) ∧
      ∀ σ, EnvDenotes res.1 σ res.2 (evalProgRev σ prog) := by
  induction prog generalizing g with
  | nil =>
    dsimp only [blastProgRev, progWidths, evalProgRev]
    exact ⟨hwf, ⟨rfl, fun _ hi => by simp at hi⟩,
      fun _ => ⟨rfl, fun _ hi => by simp at hi⟩⟩
  | cons hd rest ih =>
    rcases hd with ⟨w, e⟩
    simp only [progVarsIn, Bool.and_eq_true] at hvars
    dsimp only [blastProgRev] at hcap ⊢
    have hle_cur := blastExprEnv_le (blastProgRev g rest).1 (blastProgRev g rest).2 e
    have hcapRest := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_cur)) hcap
    have rr := ih hwf hvars.2 hcapRest
    have hleR := blastProgRev_le g rest
    have heA : (blastProgRev g rest).1.A = g.A := hleR.1.symm
    have hvarsE (σ : Nat → Bool) :
        e.varsInEnv (blastProgRev g rest).1.A ((evalProgRev σ rest).map Sigma.fst) = true := by
      rw [heA, evalProgRev_widths]; exact hvars.1
    have hbR (σ : Nat → Bool) : EnvBound (blastProgRev g rest).1 (blastProgRev g rest).2
        ((evalProgRev σ rest).map Sigma.fst) := by
      rw [evalProgRev_widths]; exact rr.2.1
    let re0 := blastExprEnv_spec (fun _ => false) rr.1 (hbR (fun _ => false))
      (rr.2.2 (fun _ => false)) e (hvarsE (fun _ => false)) hcap
    refine ⟨re0.1, ⟨by simp [progWidths, rr.2.1.1], fun i hi => ?_⟩, fun σ => ?_⟩
    · cases i with
      | zero => exact ⟨re0.2.1, by simpa [progWidths] using re0.2.2.1⟩
      | succ j =>
        have hj : j < (progWidths rest).length := by simpa [progWidths] using hi
        simpa [progWidths] using (envBound_extend hle_cur rr.2.1).2 j hj
    · have reσ := blastExprEnv_spec σ rr.1 (hbR σ) (rr.2.2 σ) e (hvarsE σ) hcap
      refine ⟨by simp [evalProgRev, (rr.2.2 σ).1], fun i hi => ?_⟩
      cases i with
      | zero => exact reσ.2.2.2
      | succ j =>
        have hj : j < (evalProgRev σ rest).length := by simpa [evalProgRev] using hi
        exact (envDenotes_extend hle_cur (hbR σ) (rr.2.2 σ)).2 j hj

private theorem mkAnd_nodes_le (g : Aig) (a b : UInt32) :
    (mkAnd g a b).1.nodes.size ≤ g.nodes.size + 1 := by
  unfold mkAnd
  split
  · dsimp; omega
  · split
    · dsimp; omega
    · split
      · dsimp; omega
      · simp [Aig.pushNode]

private theorem mkOr_nodes_le (g : Aig) (a b : UInt32) :
    (mkOr g a b).1.nodes.size ≤ g.nodes.size + 1 :=
  mkAnd_nodes_le g (a ^^^ 1) (b ^^^ 1)

private theorem mkXor_nodes_le (g : Aig) (a b : UInt32) :
    (mkXor g a b).1.nodes.size ≤ g.nodes.size + 3 := by
  dsimp only [mkXor]
  have h1 := mkAnd_nodes_le g a b
  have h2 := mkAnd_nodes_le (mkAnd g a b).1 (a ^^^ 1) (b ^^^ 1)
  have h3 := mkAnd_nodes_le (mkAnd (mkAnd g a b).1 (a ^^^ 1) (b ^^^ 1)).1
    ((mkAnd g a b).2 ^^^ 1) ((mkAnd (mkAnd g a b).1 (a ^^^ 1) (b ^^^ 1)).2 ^^^ 1)
  omega

private theorem blastMap_nodes_le (f : Aig → UInt32 → Aig × UInt32) (c : Nat)
    (hf : ∀ g x, (f g x).1.nodes.size ≤ g.nodes.size + c) (g : Aig) (xs : List UInt32) :
    (blastMap f g xs).1.nodes.size ≤ g.nodes.size + c * xs.length := by
  induction xs generalizing g with
  | nil => simp [blastMap]
  | cons x xs ih =>
    have h1 := hf g x
    have h2 := ih (f g x).1
    simp only [blastMap, List.length_cons]
    have hmul : c * (xs.length + 1) = c * xs.length + c := Nat.mul_succ c xs.length
    omega

private theorem blastZip_nodes_le (f : Aig → UInt32 → UInt32 → Aig × UInt32) (c : Nat)
    (hf : ∀ g x y, (f g x y).1.nodes.size ≤ g.nodes.size + c) (g : Aig) (xs ys : List UInt32) :
    (blastZip f g xs ys).1.nodes.size ≤ g.nodes.size + c * xs.length := by
  induction xs generalizing g ys with
  | nil => simp [blastZip]
  | cons x xs ih =>
    cases ys with
    | nil => simp [blastZip]
    | cons y ys =>
      have h1 := hf g x y
      have h2 := ih (f g x y).1 ys
      simp only [blastZip, List.length_cons]
      have hmul : c * (xs.length + 1) = c * xs.length + c := Nat.mul_succ c xs.length
      omega

private theorem blastAddAux_nodes_le (g : Aig) (c : UInt32) (xs ys : List UInt32) :
    (blastAddAux g c xs ys).1.nodes.size ≤ g.nodes.size + 9 * xs.length := by
  induction xs generalizing g c ys with
  | nil => simp [blastAddAux]
  | cons x xs ih =>
    cases ys with
    | nil => simp [blastAddAux]
    | cons y ys =>
      let r1 := mkXor g x y
      let r2 := mkXor r1.1 r1.2 c
      let r3 := mkAnd r2.1 x y
      let r4 := mkAnd r3.1 r1.2 c
      let r5 := mkOr r4.1 r3.2 r4.2
      change (blastAddAux r5.1 r5.2 xs ys).1.nodes.size ≤ g.nodes.size + 9 * (xs.length + 1)
      have h1 := mkXor_nodes_le g x y
      have h2 := mkXor_nodes_le r1.1 r1.2 c
      have h3 := mkAnd_nodes_le r2.1 x y
      have h4 := mkAnd_nodes_le r3.1 r1.2 c
      have h5 := mkOr_nodes_le r4.1 r3.2 r4.2
      have h6 := ih r5.1 r5.2 ys
      dsimp only [r1, r2, r3, r4, r5] at *
      omega

private theorem blastAdd_nodes_le (g : Aig) (xs ys : List UInt32) :
    (blastAdd g xs ys).1.nodes.size ≤ g.nodes.size + 9 * xs.length :=
  blastAddAux_nodes_le g 0 xs ys

private theorem blastPProd_len (w s : Nat) (g : Aig) (xs : List UInt32) (bit : UInt32) :
    (blastPProd w s g xs bit).2.length ≤ w := by
  simp only [blastPProd, List.length_append, List.length_replicate]
  have hml : (blastMap (fun g0 x => mkAnd g0 x bit) g (xs.take (w - s))).2.length =
      (xs.take (w - s)).length := by
    induction (xs.take (w - s)) generalizing g with
    | nil => simp [blastMap]
    | cons x tl ih => simp [blastMap, ih]
  rw [hml, List.length_take]
  omega

private theorem blastAddAux_len (g : Aig) (c : UInt32) (xs ys : List UInt32) :
    (blastAddAux g c xs ys).2.length ≤ xs.length := by
  induction xs generalizing g c ys with
  | nil => simp [blastAddAux]
  | cons x xs ih =>
    cases ys with
    | nil => simp [blastAddAux]
    | cons y ys => simp [blastAddAux]; exact ih _ _ ys

private theorem blastMulAux_len (w : Nat) (xs ys : List UInt32) (s : Nat) (g : Aig) :
    (blastMulAux w xs ys s g).2.length ≤ w := by
  cases s with
  | zero => exact blastPProd_len w 0 g xs (ys.getD 0 0)
  | succ s =>
    exact Nat.le_trans (blastAddAux_len _ 0 _ _) (blastMulAux_len w xs ys s g)

private theorem blastPProd_nodes_le (w s : Nat) (g : Aig) (xs : List UInt32) (bit : UInt32) :
    (blastPProd w s g xs bit).1.nodes.size ≤ g.nodes.size + xs.length := by
  dsimp only [blastPProd]
  have h := blastMap_nodes_le (fun g0 x => mkAnd g0 x bit) 1
    (fun g0 x => mkAnd_nodes_le g0 x bit) g (xs.take (w - s))
  rw [List.length_take] at h
  omega

private theorem blastMulAux_nodes_le (w : Nat) (xs ys : List UInt32) (s : Nat) (g : Aig)
    (hxs : xs.length ≤ w) :
    (blastMulAux w xs ys s g).1.nodes.size ≤ g.nodes.size + (s + 1) * (10 * w) := by
  induction s generalizing g with
  | zero =>
    dsimp only [blastMulAux]
    have h := blastPProd_nodes_le w 0 g xs (ys.getD 0 0)
    have hmul : (0 + 1) * (10 * w) = 10 * w := by omega
    rw [hmul]; omega
  | succ s ih =>
    dsimp only [blastMulAux]
    have h1 := ih g
    have h2 := blastPProd_nodes_le w (s + 1) (blastMulAux w xs ys s g).1 xs (ys.getD (s + 1) 0)
    have h3 := blastAdd_nodes_le
      (blastPProd w (s + 1) (blastMulAux w xs ys s g).1 xs (ys.getD (s + 1) 0)).1
      (blastMulAux w xs ys s g).2
      (blastPProd w (s + 1) (blastMulAux w xs ys s g).1 xs (ys.getD (s + 1) 0)).2
    have hlen : (blastMulAux w xs ys s g).2.length ≤ w := blastMulAux_len w xs ys s g
    have hstep : (s + 1 + 1) * (10 * w) = (s + 1) * (10 * w) + 10 * w := by
      rw [Nat.succ_mul]
    rw [hstep]
    omega

private theorem blastMul_nodes_le (w : Nat) (g : Aig) (xs ys : List UInt32) (hxs : xs.length ≤ w) :
    (blastMul w g xs ys).1.nodes.size ≤ g.nodes.size + 10 * w * w := by
  cases w with
  | zero => simp [blastMul]
  | succ w' =>
    have h := blastMulAux_nodes_le (w' + 1) xs ys w' g hxs
    have hmul : (w' + 1) * (10 * (w' + 1)) = 10 * (w' + 1) * (w' + 1) := by
      rw [Nat.mul_left_comm, Nat.mul_assoc]
    simpa [blastMul, hmul] using h

private theorem blastZip_len_le (f : Aig → UInt32 → UInt32 → Aig × UInt32)
    (g : Aig) (xs ys : List UInt32) :
    (blastZip f g xs ys).2.length ≤ xs.length := by
  induction xs generalizing g ys with
  | nil => simp [blastZip]
  | cons x xs ih =>
    cases ys with
    | nil => simp [blastZip]
    | cons y ys => simp [blastZip]; exact ih (f g x y).1 ys

private def EnvLenLe (aigEnv : List (List UInt32)) (ws : List Nat) : Prop :=
  ∀ i, i < ws.length → (aigEnv.getD i []).length ≤ ws.getD i 0

private theorem blastExprEnv_len_le {g : Aig} {aigEnv : List (List UInt32)} {ws : List Nat}
    (hlen : EnvLenLe aigEnv ws) {w : Nat} (e : ArExpr w) (nAtoms : Nat)
    (hvars : e.varsInEnv nAtoms ws = true) :
    (blastExprEnv g aigEnv e).2.length ≤ w := by
  induction e generalizing g with
  | var _ w => simp [blastExprEnv]
  | const w _ => simp [blastExprEnv]
  | ref idx w =>
    simp only [ArExpr.varsInEnv, decide_eq_true_eq, beq_iff_eq] at hvars
    rcases hvars with ⟨hidx, hweq⟩
    have hi := hlen idx hidx
    rw [hweq] at hi
    simpa [blastExprEnv] using hi
  | bnot a ih => simpa [blastExprEnv] using ih hvars
  | band a b iha _ =>
    simp only [ArExpr.varsInEnv, Bool.and_eq_true] at hvars
    exact Nat.le_trans (blastZip_len_le _ _ _ _) (iha hvars.1)
  | bor a b iha _ =>
    simp only [ArExpr.varsInEnv, Bool.and_eq_true] at hvars
    exact Nat.le_trans (blastZip_len_le _ _ _ _) (iha hvars.1)
  | bxor a b iha _ =>
    simp only [ArExpr.varsInEnv, Bool.and_eq_true] at hvars
    exact Nat.le_trans (blastZip_len_le _ _ _ _) (iha hvars.1)
  | add a b iha _ =>
    simp only [ArExpr.varsInEnv, Bool.and_eq_true] at hvars
    exact Nat.le_trans (blastAddAux_len _ 0 _ _) (iha hvars.1)
  | @mul w a b _ _ =>
    cases w with
    | zero => simp [blastExprEnv, blastMul]
    | succ w' => exact blastMulAux_len _ _ _ _ _
  | shl a k _ =>
    simp only [blastExprEnv, blastShl, List.length_append, List.length_replicate, List.length_take]
    omega
  | lshr a k ih =>
    simp only [ArExpr.varsInEnv] at hvars
    have ha := ih (g := g) hvars
    simp only [blastExprEnv, blastLshr, List.length_append, List.length_drop, List.length_replicate]
    omega
  | zext w' a ih =>
    simp only [ArExpr.varsInEnv] at hvars
    have ha := ih (g := g) hvars
    simp only [blastExprEnv, blastZext, List.length_append, List.length_take, List.length_replicate]
    omega
  | sext w' a ih =>
    simp only [ArExpr.varsInEnv] at hvars
    have ha := ih (g := g) hvars
    simp only [blastExprEnv, blastSext, List.length_append, List.length_take, List.length_replicate]
    omega

private theorem blastExprEnv_nodes_le {g : Aig} {aigEnv : List (List UInt32)} {ws : List Nat}
    (hlen : EnvLenLe aigEnv ws) {w : Nat} (e : ArExpr w) (nAtoms : Nat)
    (hvars : e.varsInEnv nAtoms ws = true) :
    (blastExprEnv g aigEnv e).1.nodes.size ≤ g.nodes.size + e.exprNodesBound := by
  induction e generalizing g with
  | var _ _ | const _ _ | ref _ _ => simp [blastExprEnv, ArExpr.exprNodesBound]
  | bnot a ih => simpa [blastExprEnv, ArExpr.exprNodesBound] using ih hvars
  | band a b iha ihb =>
    simp only [ArExpr.varsInEnv, Bool.and_eq_true] at hvars
    dsimp only [blastExprEnv, ArExpr.exprNodesBound]
    have ha := iha (g := g) hvars.1
    have hb := ihb (g := (blastExprEnv g aigEnv a).1) hvars.2
    have hzip := blastZip_nodes_le mkAnd 1 mkAnd_nodes_le
      (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).1
      (blastExprEnv g aigEnv a).2 (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).2
    have hlenA := blastExprEnv_len_le hlen a nAtoms hvars.1 (g := g)
    omega
  | bor a b iha ihb =>
    simp only [ArExpr.varsInEnv, Bool.and_eq_true] at hvars
    dsimp only [blastExprEnv, ArExpr.exprNodesBound]
    have ha := iha (g := g) hvars.1
    have hb := ihb (g := (blastExprEnv g aigEnv a).1) hvars.2
    have hzip := blastZip_nodes_le mkOr 1 mkOr_nodes_le
      (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).1
      (blastExprEnv g aigEnv a).2 (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).2
    have hlenA := blastExprEnv_len_le hlen a nAtoms hvars.1 (g := g)
    omega
  | bxor a b iha ihb =>
    simp only [ArExpr.varsInEnv, Bool.and_eq_true] at hvars
    dsimp only [blastExprEnv, ArExpr.exprNodesBound]
    have ha := iha (g := g) hvars.1
    have hb := ihb (g := (blastExprEnv g aigEnv a).1) hvars.2
    have hzip := blastZip_nodes_le mkXor 3 mkXor_nodes_le
      (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).1
      (blastExprEnv g aigEnv a).2 (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).2
    have hlenA := blastExprEnv_len_le hlen a nAtoms hvars.1 (g := g)
    omega
  | add a b iha ihb =>
    simp only [ArExpr.varsInEnv, Bool.and_eq_true] at hvars
    dsimp only [blastExprEnv, ArExpr.exprNodesBound]
    have ha := iha (g := g) hvars.1
    have hb := ihb (g := (blastExprEnv g aigEnv a).1) hvars.2
    have hadd := blastAdd_nodes_le
      (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).1
      (blastExprEnv g aigEnv a).2 (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).2
    have hlenA := blastExprEnv_len_le hlen a nAtoms hvars.1 (g := g)
    omega
  | @mul w a b iha ihb =>
    simp only [ArExpr.varsInEnv, Bool.and_eq_true] at hvars
    dsimp only [blastExprEnv, ArExpr.exprNodesBound]
    have ha := iha (g := g) hvars.1
    have hb := ihb (g := (blastExprEnv g aigEnv a).1) hvars.2
    have hlenA := blastExprEnv_len_le hlen a nAtoms hvars.1 (g := g)
    have hmul := blastMul_nodes_le w
      (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).1
      (blastExprEnv g aigEnv a).2 (blastExprEnv (blastExprEnv g aigEnv a).1 aigEnv b).2 hlenA
    omega
  | shl a _ ih | lshr a _ ih | zext _ a ih | sext _ a ih =>
    simpa [blastExprEnv, ArExpr.exprNodesBound] using ih hvars

private theorem blastProgRev_nodes_len_le (g : Aig) (prog : List (Σ w, ArExpr w)) (nAtoms : Nat)
    (hvars : progVarsIn nAtoms prog = true) :
    (blastProgRev g prog).1.nodes.size ≤ g.nodes.size + progNodesBound prog ∧
      EnvLenLe (blastProgRev g prog).2 (progWidths prog) := by
  induction prog generalizing g with
  | nil =>
    refine ⟨by simp [blastProgRev, progNodesBound], fun i hi => ?_⟩
    simp [progWidths] at hi
  | cons hd rest ih =>
    rcases hd with ⟨w, e⟩
    simp only [progVarsIn, Bool.and_eq_true] at hvars
    have rr := ih g hvars.2
    have he := blastExprEnv_nodes_le rr.2 e nAtoms hvars.1 (g := (blastProgRev g rest).1)
    have hle := blastExprEnv_len_le rr.2 e nAtoms hvars.1 (g := (blastProgRev g rest).1)
    refine ⟨?_, ?_⟩
    · simp only [blastProgRev, progNodesBound]; omega
    · intro i hi
      cases i with
      | zero =>
        simp only [blastProgRev, progWidths, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, Option.getD_some]
        exact hle
      | succ j =>
        have hj : j < (progWidths rest).length := by simpa [progWidths] using hi
        have hbj := rr.2 j hj
        simpa [blastProgRev, progWidths, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
          using hbj

private theorem blastDag_size_le (nAtoms w : Nat) (prog : List (Σ w, ArExpr w))
    (lhs rhs : ArExpr w)
    (hvars : (progVarsIn nAtoms prog &&
      (lhs.varsInEnv nAtoms (progWidths prog) &&
       rhs.varsInEnv nAtoms (progWidths prog))) = true) :
    (blastDag nAtoms w prog lhs rhs).1.A + 1 + (blastDag nAtoms w prog lhs rhs).1.nodes.size ≤
      dagSizeBound nAtoms prog lhs rhs := by
  simp only [Bool.and_eq_true] at hvars
  rcases hvars with ⟨hvp, hvl, hvr⟩
  have hp := blastProgRev_nodes_len_le { A := nAtoms, nodes := #[] } prog nAtoms hvp
  have hl := blastExprEnv_nodes_le hp.2 lhs nAtoms hvl
    (g := (blastProgRev { A := nAtoms, nodes := #[] } prog).1)
  have hr := blastExprEnv_nodes_le hp.2 rhs nAtoms hvr
    (g := (blastExprEnv (blastProgRev { A := nAtoms, nodes := #[] } prog).1
      (blastProgRev { A := nAtoms, nodes := #[] } prog).2 lhs).1)
  have hA : (blastDag nAtoms w prog lhs rhs).1.A = nAtoms := by
    have hleP := blastProgRev_le { A := nAtoms, nodes := #[] } prog
    have hleL := blastExprEnv_le (blastProgRev { A := nAtoms, nodes := #[] } prog).1
      (blastProgRev { A := nAtoms, nodes := #[] } prog).2 lhs
    have hleR := blastExprEnv_le
      (blastExprEnv (blastProgRev { A := nAtoms, nodes := #[] } prog).1
        (blastProgRev { A := nAtoms, nodes := #[] } prog).2 lhs).1
      (blastProgRev { A := nAtoms, nodes := #[] } prog).2 rhs
    dsimp only [blastDag]
    rw [← hleR.1, ← hleL.1, ← hleP.1]
  dsimp only [blastDag, dagSizeBound] at hA ⊢
  rw [hA]
  have hgn0 : ({ A := nAtoms, nodes := #[] } : Aig).nodes.size = 0 := rfl
  omega

public section

/-- Equate `evalVar σ base w` with a `BitVec w` agreeing on atom bits `[base .. base+w)`. -/
theorem evalVar_eq_of_agree {σ : Nat → Bool} {base w : Nat} {v : BitVec w}
    (h : ∀ i < w, σ (base + i) = v.getLsbD i) :
    evalVar σ base w = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [evalVar_getLsbD σ base w i hi, h i hi]

/-- Evaluates variable slot `k` (`base = 1 + k * w`) under `envAtom w xs` to `xs[k]`. -/
theorem evalVar_envAtom {w k : Nat} (hw : 0 < w) (xs : List (BitVec w)) (hk : k < xs.length) :
    evalVar (envAtom w xs) (1 + k * w) w = xs[k] := by
  apply evalVar_eq_of_agree
  intro i hi
  have hne : 1 + k * w + i ≠ 0 := by omega
  have hmul : k * w = w * k := Nat.mul_comm k w
  have heq : 1 + k * w + i - 1 = i + w * k := by omega
  have hdiv : (1 + k * w + i - 1) / w = k := by
    rw [heq, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hi, Nat.zero_add]
  have hmod : (1 + k * w + i - 1) % w = i := by
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  simp only [envAtom, hne, ↓reduceIte, hdiv, hmod, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk, Option.getD_some]

/-- Variant of `evalVar_envAtom` taking explicit `base` equality for fast tactic reflection. -/
theorem evalVar_slot {w : Nat} (hw : 0 < w) (xs : List (BitVec w)) (k base : Nat)
    (hk : k < xs.length) (hb : base = 1 + k * w) :
    evalVar (envAtom w xs) base w = xs[k] := by
  subst hb
  exact evalVar_envAtom hw xs hk

/-- Auxiliary helper for mixed-width variable valuation `envBits`. -/
@[expose] def envBitsAux : List (Σ w, BitVec w) → Nat → Bool
  | [], _ => false
  | ⟨w, v⟩ :: rest, k => if k < w then v.getLsbD k else envBitsAux rest (k - w)

/-- Heterogeneous atom valuation packing mixed-width `BitVec` variables sequentially at `1..`. -/
@[expose] def envBits (xs : List (Σ w, BitVec w)) : Nat → Bool
  | 0 => false
  | n + 1 => envBitsAux xs n

private theorem envBitsAux_slot (xs : List (Σ w, BitVec w)) (k i : Nat) (hk : k < xs.length)
    (hi : i < (xs[k]'hk).1) :
    envBitsAux xs (((xs.take k).map Sigma.fst).sum + i) = (xs[k]'hk).2.getLsbD i := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons hd tl ih =>
    rcases hd with ⟨w0, v0⟩
    cases k with
    | zero =>
      have hi' : i < w0 := by simpa using hi
      simp [envBitsAux, hi']
    | succ k' =>
      have hk' : k' < tl.length := by simpa using hk
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, envBitsAux]
      rw [Nat.add_assoc]
      have hnot : ¬ (w0 + ((List.map Sigma.fst (List.take k' tl)).sum + i) < w0) := by omega
      have hsub :
          w0 + ((List.map Sigma.fst (List.take k' tl)).sum + i) - w0 =
            (List.map Sigma.fst (List.take k' tl)).sum + i := by omega
      simp only [hnot, ↓reduceIte, hsub]
      exact ih k' hk' (by simpa using hi)

/-- Evaluates mixed-width variable slot `k` under `envBits xs`. -/
theorem evalVar_envBits_slot (xs : List (Σ w, BitVec w)) (k base w : Nat)
    (hk : k < xs.length) (hw : (xs.getD k ⟨0, 0#0⟩).1 = w)
    (hb : base = 1 + ((xs.take k).map Sigma.fst).sum) :
    evalVar (envBits xs) base w = (xs.getD k ⟨0, 0#0⟩).2.setWidth w := by
  apply evalVar_eq_of_agree
  intro i hi
  have hxget : xs.getD k ⟨0, 0#0⟩ = xs[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have hwk : (xs[k]'hk).1 = w := by rw [← hxget]; exact hw
  have hi_k : i < (xs[k]'hk).1 := by rw [hwk]; exact hi
  have hidx : base + i - 1 = ((xs.take k).map Sigma.fst).sum + i := by omega
  have hne : base + i ≠ 0 := by omega
  rw [show envBits xs (base + i) = envBitsAux xs (base + i - 1) by
    cases hbi : base + i with
    | zero => exact absurd hbi hne
    | succ m => simp [envBits]]
  rw [hidx, envBitsAux_slot xs k i hk hi_k, hxget]
  simp only [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]

/-- Rewrite helper for `BitVec` subtraction. -/
theorem sub_eq_add_not_add_one {w : Nat} (a b : BitVec w) : a - b = a + (~~~b + 1#w) := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]

/-- Rewrite helper for `BitVec` unary negation. -/
theorem neg_eq_not_add_one {w : Nat} (a : BitVec w) : -a = ~~~a + 1#w :=
  BitVec.neg_eq_not_add a

/-- Rewrite helper for `BitVec.zeroExtend`. -/
theorem zeroExtend_eq_setWidth_bv {w : Nat} (w' : Nat) (a : BitVec w) :
    a.zeroExtend w' = a.setWidth w' := rfl

/-- Rewrite helper for `BitVec.truncate`. -/
theorem truncate_eq_setWidth_bv {w : Nat} (w' : Nat) (a : BitVec w) :
    a.truncate w' = a.setWidth w' := rfl

/-- Rewrite helper for `BitVec.extractLsb'`. -/
theorem extractLsb'_eq_setWidth_ushiftRight {w : Nat} (a : BitVec w) (lo len : Nat) :
    a.extractLsb' lo len = (a >>> lo).setWidth len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

/-- Rewrite helper for `BitVec.append` (`++`). -/
theorem append_eq_shl_or {w1 w2 : Nat} (a : BitVec w1) (b : BitVec w2) :
    a ++ b = (a.setWidth (w1 + w2) <<< w2) ||| b.setWidth (w1 + w2) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases him : i < w2
  · simp [him]
  · have hge : w2 ≤ i := Nat.le_of_not_lt him
    have hbg : b.getLsbD i = false := BitVec.getLsbD_of_ge b i hge
    have hi' : i - w2 < w1 + w2 := by omega
    simp [him, hbg, hi']

/-- Rewrite helper for 1-bit `BitVec.replicate`. -/
theorem replicate_one_eq_signExtend (n : Nat) (b : BitVec 1) :
    BitVec.replicate n b = (b.signExtend n).cast (by simp) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi' : i < n := by simpa using hi
  simp only [BitVec.getLsbD_replicate, BitVec.getLsbD_cast, BitVec.getLsbD_signExtend,
    hi, hi', decide_true, Bool.true_and]
  have hm : b.msb = b.getLsbD 0 := by simp [BitVec.msb_eq_getLsbD_last]
  have hmod : i % 1 = 0 := Nat.mod_one i
  rw [hm, hmod]
  by_cases hi0 : i < 1
  · have : i = 0 := Nat.lt_one_iff.mp hi0
    subst this; simp
  · simp [hi0]

/-- Master soundness bridge for `arisca_wasm_decide`: combines pure `Bitblast.Ref.Aig`
bitblasting of `ArExpr` with `bitblast_to_arisca_full_solve_and_check_sound`
(`<= std3`, `0` `sorry`). -/
theorem arisca_wasm_sound_core {nAtoms w : Nat} (hw1 : 1 ≤ w) (hw128 : w ≤ 128)
    (lhs rhs : ArExpr w) (σ : Nat → Bool)
    (hvars : (lhs.varsIn nAtoms && rhs.varsIn nAtoms) = true)
    (hcap : 2 * ((blastTwo nAtoms w lhs rhs).1.A + 1 + (blastTwo nAtoms w lhs rhs).1.nodes.size) <
      4294967296)
    (hprop : ariscaCircuitProp 2#32
      (ariscaAigOfBitblast (blastTwo nAtoms w lhs rhs).1
        ((blastTwo nAtoms w lhs rhs).2.1 ++ (blastTwo nAtoms w lhs rhs).2.2))) :
    lhs.eval σ = rhs.eval σ := by
  simp only [Bool.and_eq_true] at hvars
  let g0 : Aig := { A := nAtoms, nodes := #[] }
  have hwf0 : g0.Wf := fun _ h => by simp [g0] at h
  have hle_ab : (blastExpr g0 lhs).1 ≤ (blastExpr (blastExpr g0 lhs).1 rhs).1 :=
    blastExpr_le _ rhs
  have hcapA : 2 * ((blastExpr g0 lhs).1.A + 1 + (blastExpr g0 lhs).1.nodes.size) < 4294967296 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_ab))
      (by simpa [blastTwo] using hcap)
  have ra := blastExpr_spec hwf0 lhs hvars.1 hcapA
  have hvarsB : rhs.varsIn (blastExpr g0 lhs).1.A = true := by
    have hA : (blastExpr g0 lhs).1.A = nAtoms := (blastExpr_le g0 lhs).1.symm
    rw [hA]; exact hvars.2
  have rb := blastExpr_spec ra.1 rhs hvarsB (by simpa [blastTwo] using hcap)
  exact bitblast_to_arisca_full_solve_and_check_sound rb.1 hw1 hw128
    (fun s => (ra.2.2.2 s).extend hle_ab ra.2.1) rb.2.2.2 hprop σ

/-- DAG-sharing soundness bridge for `arisca_wasm_decide` over reverse-ordered `let`-DAG `prog`. -/
theorem arisca_wasm_sound_dag {nAtoms w : Nat} (hw1 : 1 ≤ w) (hw128 : w ≤ 128)
    (prog : List (Σ w, ArExpr w)) (lhs rhs : ArExpr w) (σ : Nat → Bool)
    (hvars : (progVarsIn nAtoms prog &&
      (lhs.varsInEnv nAtoms (progWidths prog) &&
       rhs.varsInEnv nAtoms (progWidths prog))) = true)
    (hcap : 2 * ((blastDag nAtoms w prog lhs rhs).1.A + 1 +
      (blastDag nAtoms w prog lhs rhs).1.nodes.size) < 4294967296)
    (hprop : ariscaCircuitProp 2#32
      (ariscaAigOfBitblast (blastDag nAtoms w prog lhs rhs).1
        ((blastDag nAtoms w prog lhs rhs).2.1 ++ (blastDag nAtoms w prog lhs rhs).2.2))) :
    lhs.evalEnv σ (evalProgRev σ prog) = rhs.evalEnv σ (evalProgRev σ prog) := by
  simp only [Bool.and_eq_true] at hvars
  rcases hvars with ⟨hvp, hvl, hvr⟩
  let g0 : Aig := { A := nAtoms, nodes := #[] }
  have hwf0 : g0.Wf := fun _ h => by simp [g0] at h
  have hle_b := blastExprEnv_le (blastExprEnv (blastProgRev g0 prog).1
    (blastProgRev g0 prog).2 lhs).1 (blastProgRev g0 prog).2 rhs
  have hle_a := blastExprEnv_le (blastProgRev g0 prog).1 (blastProgRev g0 prog).2 lhs
  have hcapProg := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 2 (aig_size_le (aig_le_trans hle_a hle_b)))
    (by simpa [blastDag] using hcap)
  have rp := blastProgRev_spec hwf0 prog hvp hcapProg
  have hleP := blastProgRev_le g0 prog
  have hAP : (blastProgRev g0 prog).1.A = nAtoms := hleP.1.symm
  have hcapL := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (aig_size_le hle_b))
    (by simpa [blastDag] using hcap)
  have hbP (s : Nat → Bool) : EnvBound (blastProgRev g0 prog).1 (blastProgRev g0 prog).2
      ((evalProgRev s prog).map Sigma.fst) := by
    rw [evalProgRev_widths]; exact rp.2.1
  have hvarsL (s : Nat → Bool) :
      lhs.varsInEnv (blastProgRev g0 prog).1.A ((evalProgRev s prog).map Sigma.fst) = true := by
    rw [hAP, evalProgRev_widths]; exact hvl
  have ra (s : Nat → Bool) :=
    blastExprEnv_spec s rp.1 (hbP s) (rp.2.2 s) lhs (hvarsL s) hcapL
  have ra0 := ra (fun _ => false)
  have hvarsR (s : Nat → Bool) : rhs.varsInEnv (blastExprEnv (blastProgRev g0 prog).1
      (blastProgRev g0 prog).2 lhs).1.A ((evalProgRev s prog).map Sigma.fst) = true := by
    rw [← hle_a.1, hAP, evalProgRev_widths]; exact hvr
  have rb (s : Nat → Bool) := blastExprEnv_spec s ra0.1 (envBound_extend hle_a (hbP s))
    (envDenotes_extend hle_a (hbP s) (rp.2.2 s)) rhs (hvarsR s)
    (by simpa [blastDag] using hcap)
  have rb0 := rb (fun _ => false)
  exact bitblast_to_arisca_full_solve_and_check_sound rb0.1 hw1 hw128
    (fun s => (ra s).2.2.2.extend hle_b ra0.2.1) (fun s => (rb s).2.2.2) hprop σ

/-- Fast-capacity DAG soundness bridge using algebraic `dagSizeBound` (`0` kernel AIG reduction). -/
theorem arisca_wasm_sound_dag_fast {nAtoms w : Nat} (hw1 : 1 ≤ w) (hw128 : w ≤ 128)
    (prog : List (Σ w, ArExpr w)) (lhs rhs : ArExpr w) (σ : Nat → Bool)
    (hvars : (progVarsIn nAtoms prog &&
      (lhs.varsInEnv nAtoms (progWidths prog) &&
       rhs.varsInEnv nAtoms (progWidths prog))) = true)
    (hcap : 2 * dagSizeBound nAtoms prog lhs rhs < 4294967296)
    (hprop : ariscaCircuitProp 2#32
      (ariscaAigOfBitblast (blastDag nAtoms w prog lhs rhs).1
        ((blastDag nAtoms w prog lhs rhs).2.1 ++ (blastDag nAtoms w prog lhs rhs).2.2))) :
    lhs.evalEnv σ (evalProgRev σ prog) = rhs.evalEnv σ (evalProgRev σ prog) :=
  arisca_wasm_sound_dag hw1 hw128 prog lhs rhs σ hvars
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (blastDag_size_le nAtoms w prog lhs rhs hvars))
      hcap)
    hprop

/-- Step congruence for incrementally equating `evalProgRev σ prog` with a `BitVec` environment. -/
theorem evalProgRev_cons_step {σ : Nat → Bool} {w : Nat} {e : ArExpr w}
    {p : List (Σ w, ArExpr w)} {v : List (Σ w, BitVec w)} {val : BitVec w}
    (hp : evalProgRev σ p = v) (hv : e.evalEnv σ v = val) :
    evalProgRev σ (⟨w, e⟩ :: p) = ⟨w, val⟩ :: v := by
  simp only [evalProgRev, hp, hv]

/-- Lookup evaluation congruence for `.ref idx w` inside `evalEnv`. -/
theorem ref_evalEnv_eq {σ : Nat → Bool} {env : List (Σ w, BitVec w)}
    {idx w : Nat} {val : BitVec w}
    (h : env.getD idx ⟨0, 0#0⟩ = ⟨w, val⟩) :
    (ArExpr.ref idx w).evalEnv σ env = val :=
  (congrArg (fun p : (Σ w, BitVec w) => p.2.setWidth w) h).trans (BitVec.setWidth_eq val)

/-- Mixed-width variable evaluation congruence for `.var base w` inside `evalEnv`. -/
theorem var_envBits_eq {σEnv : List (Σ w, BitVec w)} {env : List (Σ w, BitVec w)}
    {k base w : Nat} {val : BitVec w} (hk : k < σEnv.length)
    (hget : σEnv.getD k ⟨0, 0#0⟩ = ⟨w, val⟩)
    (hb : base = 1 + ((σEnv.take k).map Sigma.fst).sum) :
    (ArExpr.var base w).evalEnv (envBits σEnv) env = val := by
  have hw : (σEnv.getD k ⟨0, 0#0⟩).1 = w := congrArg Sigma.fst hget
  have h := evalVar_envBits_slot σEnv k base w hk hw hb
  exact h.trans
    ((congrArg (fun p : (Σ w, BitVec w) => p.2.setWidth w) hget).trans (BitVec.setWidth_eq val))

end


#assert_std3 litBound_zero
#assert_std3 litBound_one
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``litBound_xor_one, ``litBound_extend, ``sliceBound_extend, ``aig_le_refl, ``aig_le_trans,
  ``aig_size_le, ``pushNode_litBound, ``mkAnd_spec, ``mkAnd_le, ``mkOr_le, ``mkXor_le,
  ``mkOr_spec, ``mkXor_spec, ``blastMap_le, ``blastZip_le, ``blastAddAux_le, ``blastPProd_le,
  ``blastMulAux_le, ``blastExprEnv_le, ``blastExpr_le, ``blastProgRev_le, ``evalVar_getLsbD,
  ``u32_two_mul_shr1, ``sliceDenotes_map_not, ``blastZip_spec, ``blastAddAux_spec,
  ``blastAdd_spec, ``blastMap_andBit, ``blastPProd_spec, ``blastMulAux_spec, ``blastMul_spec,
  ``blastShl_spec, ``blastLshr_spec, ``blastZext_spec, ``blastSext_spec, ``envBound_extend,
  ``envDenotes_extend, ``blastExprEnv_spec, ``blastExpr_spec, ``evalProgRev_widths,
  ``blastProgRev_spec, ``mkAnd_nodes_le, ``mkOr_nodes_le, ``mkXor_nodes_le, ``blastMap_nodes_le,
  ``blastZip_nodes_le, ``blastAddAux_nodes_le, ``blastAdd_nodes_le, ``blastPProd_len,
  ``blastAddAux_len, ``blastMulAux_len, ``blastPProd_nodes_le, ``blastMulAux_nodes_le,
  ``blastMul_nodes_le, ``blastZip_len_le, ``blastExprEnv_len_le, ``blastExprEnv_nodes_le,
  ``blastProgRev_nodes_len_le, ``blastDag_size_le, ``evalVar_eq_of_agree, ``evalVar_envAtom,
  ``evalVar_slot, ``envBitsAux_slot, ``evalVar_envBits_slot, ``sub_eq_add_not_add_one,
  ``neg_eq_not_add_one, ``zeroExtend_eq_setWidth_bv, ``truncate_eq_setWidth_bv,
  ``extractLsb'_eq_setWidth_ushiftRight, ``append_eq_shl_or, ``replicate_one_eq_signExtend,
  ``arisca_wasm_sound_core, ``arisca_wasm_sound_dag, ``arisca_wasm_sound_dag_fast,
  ``evalProgRev_cons_step, ``ref_evalEnv_eq, ``var_envBits_eq]

end LeanQbeTest.T.WasmAriscaPilotTacticCore
