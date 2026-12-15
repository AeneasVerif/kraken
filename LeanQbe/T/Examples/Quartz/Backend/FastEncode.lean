/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.BvAigOps
public import LeanQbe.T.Examples.Cec.BvAigBridge
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Bitblast

/-!
# Kernel-Fast `SizedBytes` Concatenation, AIGER/`CEC2` Encoding & Sharded `WordOp` Compilation
  (`Quartz.Backend.FastEncode`)

Provides pure `<= std3` kernel-fast reflection and sharded-encoding primitives for scaling
large circuits cleanly inside Lean 4:
1. **O(1) GMP `SizedBytes` Concatenation:** `sbEmpty`, `sbConcat`, `sbConcatList` with
   `sbConcat_valid` and `toList_sbConcat` (via `NatBytes.littleEndian_append`).
2. **Horner Byte/Word Packing:** `packBytesRev`, `packWordsRev`, `encodeAndsAux_append`,
   `encodeAndsSized`, `encodeAigerSeqSized`, `encodeCecProbSized` proved exact against
   `encodeAigerSeq` and `encodeCecProbOf`.
3. **O(1)-Cons `RevAig` Primitive:** `RevAig`, `RevAig.ofAig`, `revMkAndChecked`,
   `revMkAndChecked_toAig`.
4. **`RadixTree`-Backed Sharded `WordOp` Compilation:** `pushHVecTree`, `fastLookupLitVec`,
   `fastLookupLitVecBounded`, `fastCompileWordOp`, `fastCompileWordRange` with
   `fastCompileWordRange_append` and `fastCompileWordRange_eq`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg (BinTree u32Bound)
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. O(1) GMP `SizedBytes` Concatenation (`sbConcat`, `sbConcatList`) -/

/-- Empty valid `SizedBytes` buffer (`len = 0, n = 1`). -/
def sbEmpty : SizedBytes := ⟨0, 1⟩

/-- Concatenate two valid `SizedBytes` buffers in a single native GMP shift + addition. -/
def sbConcat (a b : SizedBytes) : SizedBytes :=
  ⟨a.len + b.len, (a.n - (1 <<< (8 * a.len))) + (b.n <<< (8 * a.len))⟩

/-- Concatenate a list of `SizedBytes` chunks left-to-right. -/
def sbConcatList : List SizedBytes → SizedBytes
  | [] => sbEmpty
  | b :: bs => sbConcat b (sbConcatList bs)

/-! ## 2. Fast Horner Byte & 32-Bit Word Packing (`encodeAigerSeqSized`, `encodeCecProbSized`) -/

/-- Pack reversed bytes in Horner order (`acc * 256 + b`). -/
def packBytesRev (acc : Nat) : List UInt8 → Nat
  | [] => acc
  | b :: bs => packBytesRev ((acc <<< 8) + b.toNat) bs

/-- Pack a reversed byte list directly into a canonical `SizedBytes` in `O(N)` kernel time. -/
def sbOfBytesRev (rev : List UInt8) : SizedBytes :=
  ⟨rev.length, packBytesRev 1 rev⟩

/-- Push a list of bytes in reverse onto `acc` (`O(k)` cons, zero `List.append`). -/
def pushBytesRev (acc : List UInt8) : List UInt8 → List UInt8
  | [] => acc
  | b :: bs => pushBytesRev (b :: acc) bs

/-- Tail-recursive reversed byte accumulator for `encodeAndsAux`. -/
def encodeAndsRevGo (I L : Nat) : Nat → List (UInt32 × UInt32) → List UInt8 → List UInt8
  | _, [], acc => acc
  | j, g :: rest, acc =>
    let lhs := 2 * (I + L + 1 + j)
    let acc1 := pushBytesRev acc (encodeVarint (lhs - g.2.toNat))
    let acc2 := pushBytesRev acc1 (encodeVarint (g.2.toNat - g.1.toNat))
    encodeAndsRevGo I L (j + 1) rest acc2

/-- Kernel-fast `O(N)` `SizedBytes` encoder for a slice of AIGER delta-varint AND gates. -/
def encodeAndsSized (I L j : Nat) (gs : List (UInt32 × UInt32)) : SizedBytes :=
  sbOfBytesRev (encodeAndsRevGo I L j gs [])

/-- Kernel-fast `SizedBytes` encoder for a complete `AigerSeq` (using `sbConcat` + Horner gates). -/
def encodeAigerSeqSized (g : AigerSeq) : SizedBytes :=
  let hdrSb := SizedBytes.ofList (encodeAigerHdr g.M g.I g.L g.O g.A)
  let latSb := SizedBytes.ofList (encodeLatchesGo g.I g.latchNext g.latchReset g.L 0)
  let outSb := SizedBytes.ofList (encodeLitLines g.outs.toList)
  let andSb := encodeAndsSized g.I g.L 0 g.ands.toList
  sbConcat (sbConcat (sbConcat hdrSb latSb) outSb) andSb

/-- Pack reversed 32-bit little-endian words in Horner order into one `Nat`. -/
def packWordsRev (acc : Nat) : List Nat → Nat
  | [] => acc
  | w :: rest => packWordsRev ((acc <<< 32) + w) rest

/-- Push `(p.1.toNat, p.2.toNat)` pairs in reverse onto `acc` (`O(1)` cons per word). -/
def pushPairWordsRev (acc : List Nat) : List (UInt32 × UInt32) → List Nat
  | [] => acc
  | p :: rest => pushPairWordsRev (p.2.toNat :: p.1.toNat :: acc) rest

/-- Kernel-fast `O(N)` `SizedBytes` encoder for a `CEC2` `CecProb` using 32-bit Horner packing. -/
def encodeCecProbSized (p : CecProb) : SizedBytes :=
  let rev0 := pushPairWordsRev [] p.orig.nodes.toList
  let rev1 := pushPairWordsRev rev0 p.outs
  let revAll := rev1 ++ [p.outs.length, p.orig.nodes.size, p.orig.A,
    cec2Version.toNat, cec2Magic.toNat]
  ⟨4 * (5 + 2 * p.orig.nodes.size + 2 * p.outs.length), packWordsRev 1 revAll⟩

/-! ## 3. O(1)-Cons `RevAig` Builder Mirror -/

section
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

/-- Reversed-list AIG builder (`O(1)` cons per AND gate in Lean's kernel reducer). -/
structure RevAig where
  nPi : Nat
  nGates : Nat
  gatesRev : List (UInt32 × UInt32)

end

/-- Convert a `RevAig` to a canonical `Bitblast.Ref.Aig`. -/
def RevAig.toAig (r : RevAig) : Aig where
  A := r.nPi
  nodes := r.gatesRev.reverse.toArray

/-- Convert a canonical `Bitblast.Ref.Aig` to a `RevAig`. -/
def RevAig.ofAig (g : Aig) : RevAig where
  nPi := g.A
  nGates := g.nodes.size
  gatesRev := g.nodes.toList.reverse

/-- Checked canonical AND constructor on `RevAig` mirroring `mkAndChecked`. -/
def revMkAndChecked (r : RevAig) (a b : UInt32) : Option (RevAig × UInt32) :=
  if Nat.blt (r.nPi + 1 + r.nGates) aigerMaxM then
    if a == 0 || b == 0 then some (r, 0)
    else if a == 1 then some (r, b)
    else if b == 1 then some (r, a)
    else if a == b then some (r, a)
    else if a == (b ^^^ 1) then some (r, 0)
    else
      let (l, r') := if a > b then (b, a) else (a, b)
      let lit := UInt32.ofNat (2 * (r.nPi + 1 + r.nGates))
      some ({ r with nGates := r.nGates + 1, gatesRev := (l, r') :: r.gatesRev }, lit)
  else
    none

/-! ## 4. `RadixTree`-Backed Slot Environment (`@[expose]` Kernel Primitives) -/

/-- Invariant matching `BinTree` slot table `t` against `Array` `env` on slots `< u32Bound`. -/
def TreeMatchesEnv (t : BinTree (Σ w : Nat, LitVec w))
    (env : Array (Σ w : Nat, LitVec w)) : Prop :=
  ∀ k < u32Bound, t.get? k = env[k]?

/-- Append an `HVec LitVec ws` onto `(slot, t)` in `O(|ws| log N)` without `Array.push`. -/
def pushHVecTree :
    {ws : List Nat} → HVec LitVec ws → Nat → BinTree (Σ w : Nat, LitVec w) →
      Nat × BinTree (Σ w : Nat, LitVec w)
  | [], _, slot, t => (slot, t)
  | w :: _, xs, slot, t =>
    pushHVecTree xs.2 (slot + 1) (t.insert slot ⟨w, xs.1⟩)

/-- `O(log N)` slot lookup in a `BinTree` (`RadixTree`) environment (zero `Array` indexing). -/
def fastLookupLitVec (t : BinTree (Σ w : Nat, LitVec w)) (w idx : Nat) : Array UInt32 :=
  Option.casesOn (t.get? idx) (blastConstVec w 0#w) fun p =>
    if p.1 = w then p.2 else blastConstVec w 0#w

/-- Safe bounded `O(log N)` slot lookup returning `0#w` for `idx ≥ slot` (no `< u32Bound`
hypothesis needed on operand indices when `slot ≤ u32Bound`!). -/
def fastLookupLitVecBounded (slot : Nat) (t : BinTree (Σ w : Nat, LitVec w)) (w idx : Nat) :
    Array UInt32 :=
  if Nat.blt idx slot then fastLookupLitVec t w idx else blastConstVec w 0#w

end

public section

/-! ## 5. Non-Exposed Sharded `WordOp` Compiler -/

/-- Predicate asserting all operand slot indices of `op` are strictly below `bound`. -/
def WordOpSlotsLt (bound : Nat) (op : WordOp) : Prop :=
  WordOp.casesOn op
    (fun _ _ => True)
    (fun _ a => a < bound)
    (fun _ a b => a < bound ∧ b < bound)
    (fun _ a b => a < bound ∧ b < bound)
    (fun _ a b => a < bound ∧ b < bound)
    (fun _ a b => a < bound ∧ b < bound)
    (fun _ a b => a < bound ∧ b < bound)
    (fun _ a b => a < bound ∧ b < bound)
    (fun _ _ a b => a < bound ∧ b < bound)
    (fun _ _ a b => a < bound ∧ b < bound)
    (fun _ _ a b => a < bound ∧ b < bound)
    (fun _ a b => a < bound ∧ b < bound)
    (fun _ a b => a < bound ∧ b < bound)
    (fun _ a b => a < bound ∧ b < bound)
    (fun _ _ _ a => a < bound)
    (fun _ _ a b => a < bound ∧ b < bound)
    (fun _ _ a => a < bound)
    (fun _ _ a => a < bound)
    (fun _ _ a => a < bound)
    (fun _ c a b => c < bound ∧ a < bound ∧ b < bound)

/-- Compile one `WordOp` using `BinTree` slot lookups. -/
def fastCompileWordOp (g : Aig) (t : BinTree (Σ w : Nat, LitVec w)) (op : WordOp) :
    Option (Aig × Array UInt32) :=
  WordOp.casesOn op
    (fun w val => some (g, blastConstVec w val))
    (fun w a => some (g, blastNotVec w (fastLookupLitVec t w a)))
    (fun w a b => blastAndVec g w (fastLookupLitVec t w a) (fastLookupLitVec t w b))
    (fun w a b => blastOrVec g w (fastLookupLitVec t w a) (fastLookupLitVec t w b))
    (fun w a b => blastXorVec g w (fastLookupLitVec t w a) (fastLookupLitVec t w b))
    (fun w a b => blastAddVec g w (fastLookupLitVec t w a) (fastLookupLitVec t w b))
    (fun w a b => blastSubVec g w (fastLookupLitVec t w a) (fastLookupLitVec t w b))
    (fun w a b => blastMulVec g w (fastLookupLitVec t w a) (fastLookupLitVec t w b))
    (fun w nw a s =>
      blastVarShiftVec .shl g w nw (fastLookupLitVec t w a) (fastLookupLitVec t nw s))
    (fun w nw a s =>
      blastVarShiftVec .ushr g w nw (fastLookupLitVec t w a) (fastLookupLitVec t nw s))
    (fun w nw a s =>
      blastVarShiftVec .ashr g w nw (fastLookupLitVec t w a) (fastLookupLitVec t nw s))
    (fun w a b =>
      (blastEqVec g w (fastLookupLitVec t w a) (fastLookupLitVec t w b)).map fun p =>
        (p.1, bitToVec1 p.2))
    (fun w a b =>
      (blastUltVec g w (fastLookupLitVec t w a) (fastLookupLitVec t w b)).map fun p =>
        (p.1, bitToVec1 p.2))
    (fun w a b =>
      (blastSltVec g w (fastLookupLitVec t w a) (fastLookupLitVec t w b)).map fun p =>
        (p.1, bitToVec1 p.2))
    (fun aw lo len a => some (g, blastExtractVec lo len (fastLookupLitVec t aw a)))
    (fun w1 w2 hi lo =>
      some (g, blastAppendVec w1 w2 (fastLookupLitVec t w1 hi) (fastLookupLitVec t w2 lo)))
    (fun aw w' a => some (g, blastZextVec w' (fastLookupLitVec t aw a)))
    (fun aw w' a => some (g, blastSextVec aw w' (fastLookupLitVec t aw a)))
    (fun ew n a => some (g, blastReplicateVec ew n (fastLookupLitVec t ew a)))
    (fun w c tIdx fIdx =>
      blastMuxVec g w ((fastLookupLitVec t 1 c).getD 0 0)
        (fastLookupLitVec t w tIdx) (fastLookupLitVec t w fIdx))

/-- `RadixTree`-backed chunk compiler (`O(log N)` slot update, zero `Array.push` on `env`). -/
def fastCompileWordRange :
    List WordOp → Nat → Aig → BinTree (Σ w : Nat, LitVec w) →
      Option (Nat × Aig × BinTree (Σ w : Nat, LitVec w))
  | [], slot, g, t => some (slot, g, t)
  | op :: rest, slot, g, t =>
    Option.casesOn (fastCompileWordOp g t op) none fun p =>
      fastCompileWordRange rest (slot + 1) p.1 (t.insert slot ⟨op.outWidth, p.2⟩)

/-! ## 6. Soundness Proofs for `SizedBytes`, Horner Encoders, `RevAig` & `RadixTree` Ranges -/

theorem sbEmpty_valid : sbEmpty.Valid := rfl

theorem toList_sbEmpty : sbEmpty.toList = [] := rfl

theorem sbConcat_eq_ofList {a b : SizedBytes} (ha : a.Valid) (hb : b.Valid) :
    sbConcat a b = SizedBytes.ofList (a.toList ++ b.toList) := by
  have han : a.n = a.toNat + 2 ^ (8 * a.len) := SizedBytes.n_eq_toNat_add ha
  have hbn : b.n = b.toNat + 2 ^ (8 * b.len) := SizedBytes.n_eq_toNat_add hb
  have h1a : 1 <<< (8 * a.len) = 2 ^ (8 * a.len) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  simp only [sbConcat, SizedBytes.ofList, encodeBytes, SizedBytes.mk.injEq,
    List.length_append, SizedBytes.toList_length, true_and]
  rw [han, hbn, h1a, Nat.add_sub_cancel, Nat.shiftLeft_eq,
    littleEndian_append, SizedBytes.littleEndian_toList, SizedBytes.littleEndian_toList,
    SizedBytes.toList_length, Nat.add_mul, ← Nat.pow_add, Nat.mul_comm b.toNat,
    ← Nat.mul_add, Nat.add_comm b.len a.len, Nat.add_assoc]

theorem sbConcat_valid {a b : SizedBytes} (ha : a.Valid) (hb : b.Valid) :
    (sbConcat a b).Valid := by
  rw [sbConcat_eq_ofList ha hb]
  exact SizedBytes.ofList_valid _

theorem toList_sbConcat {a b : SizedBytes} (ha : a.Valid) (hb : b.Valid) :
    (sbConcat a b).toList = a.toList ++ b.toList := by
  rw [sbConcat_eq_ofList ha hb, SizedBytes.toList_ofList]

theorem sbConcatList_valid (bs : List SizedBytes) (hall : ∀ b ∈ bs, b.Valid) :
    (sbConcatList bs).Valid := by
  induction bs with
  | nil => exact sbEmpty_valid
  | cons b bs ih =>
    exact sbConcat_valid (hall b List.mem_cons_self)
      (ih fun x hx => hall x (List.mem_cons_of_mem _ hx))

theorem toList_sbConcatList (bs : List SizedBytes) (hall : ∀ b ∈ bs, b.Valid) :
    (sbConcatList bs).toList = (bs.map SizedBytes.toList).flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := hall b List.mem_cons_self
    have hbs := sbConcatList_valid bs fun x hx => hall x (List.mem_cons_of_mem _ hx)
    dsimp only [sbConcatList]
    rw [toList_sbConcat hb hbs, ih fun x hx => hall x (List.mem_cons_of_mem _ hx),
      List.map_cons, List.flatten_cons]

private theorem hornerRev_add (B : Nat) {α : Type} (f : α → Nat) (g : Nat → List α → Nat)
    (h0 : ∀ a, g a [] = a) (h1 : ∀ a x xs, g a (x :: xs) = g ((a <<< B) + f x) xs)
    (acc : Nat) (xs : List α) : g acc xs = g 0 xs + acc * 2 ^ (B * xs.length) := by
  induction xs generalizing acc with
  | nil => rw [h0, h0, List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add]
  | cons x xs ih =>
    rw [h1, h1, ih ((acc <<< B) + f x), ih ((0 <<< B) + f x)]
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_add, List.length_cons,
      Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.add_mul, Nat.mul_assoc,
      Nat.mul_comm (2 ^ B) (2 ^ (B * xs.length)), ← Nat.add_assoc,
      Nat.add_right_comm (g 0 xs) (acc * _) _]

private theorem packBytesRev_add (acc : Nat) (bs : List UInt8) :
    packBytesRev acc bs = packBytesRev 0 bs + acc * 2 ^ (8 * bs.length) :=
  hornerRev_add 8 UInt8.toNat packBytesRev (fun _ => rfl) (fun _ _ _ => rfl) acc bs

private theorem packBytesRev_zero_eq_littleEndian (rev : List UInt8) :
    packBytesRev 0 rev = littleEndian rev.reverse := by
  induction rev with
  | nil => rfl
  | cons b rest ih =>
    have hstep := packBytesRev_add b.toNat rest
    dsimp only [packBytesRev]
    rw [Nat.zero_shiftLeft, Nat.zero_add, hstep, ih, List.reverse_cons, littleEndian_append,
      List.length_reverse]
    dsimp only [littleEndian]
    rw [Nat.mul_zero, Nat.add_zero, Nat.mul_comm]

theorem sbOfBytesRev_eq_ofList (rev : List UInt8) :
    sbOfBytesRev rev = SizedBytes.ofList rev.reverse := by
  simp only [sbOfBytesRev, SizedBytes.ofList, encodeBytes, List.length_reverse,
    SizedBytes.mk.injEq, true_and]
  rw [packBytesRev_add 1 rev, packBytesRev_zero_eq_littleEndian rev, Nat.one_mul]

theorem sbOfBytesRev_valid (rev : List UInt8) : (sbOfBytesRev rev).Valid := by
  rw [sbOfBytesRev_eq_ofList]; exact SizedBytes.ofList_valid _

theorem toList_sbOfBytesRev (rev : List UInt8) : (sbOfBytesRev rev).toList = rev.reverse := by
  rw [sbOfBytesRev_eq_ofList, SizedBytes.toList_ofList]

/-- Append-splitting lemma for `encodeAndsAux`, enabling sharded parallel AIGER gate encoding. -/
theorem encodeAndsAux_append (I L : Nat) (j : Nat) (xs ys : List (UInt32 × UInt32)) :
    encodeAndsAux I L j (xs ++ ys) =
      encodeAndsAux I L j xs ++ encodeAndsAux I L (j + xs.length) ys := by
  induction xs generalizing j with
  | nil => rfl
  | cons g xs ih =>
    dsimp only [List.cons_append, encodeAndsAux]
    simp only [List.length_cons, List.append_assoc]
    rw [ih (j + 1), Nat.add_right_comm j 1 xs.length, Nat.add_assoc j xs.length 1]

private theorem pushBytesRev_eq (acc bs : List UInt8) :
    pushBytesRev acc bs = bs.reverse ++ acc := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    dsimp only [pushBytesRev]
    rw [ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem encodeAndsRevGo_eq (I L : Nat) (j : Nat)
    (gs : List (UInt32 × UInt32)) (acc : List UInt8) :
    encodeAndsRevGo I L j gs acc = (encodeAndsAux I L j gs).reverse ++ acc := by
  induction gs generalizing j acc with
  | nil => rfl
  | cons g rest ih =>
    dsimp only [encodeAndsRevGo, encodeAndsAux]
    rw [ih, pushBytesRev_eq, pushBytesRev_eq, List.reverse_append, List.reverse_append,
      List.append_assoc, List.append_assoc]

theorem encodeAndsSized_valid (I L j : Nat) (gs : List (UInt32 × UInt32)) :
    (encodeAndsSized I L j gs).Valid :=
  sbOfBytesRev_valid _

theorem toList_encodeAndsSized (I L j : Nat) (gs : List (UInt32 × UInt32)) :
    (encodeAndsSized I L j gs).toList = encodeAndsAux I L j gs := by
  unfold encodeAndsSized
  rw [toList_sbOfBytesRev, encodeAndsRevGo_eq, List.append_nil, List.reverse_reverse]

theorem encodeAigerSeqSized_valid (g : AigerSeq) : (encodeAigerSeqSized g).Valid :=
  sbConcat_valid
    (sbConcat_valid
      (sbConcat_valid (SizedBytes.ofList_valid _) (SizedBytes.ofList_valid _))
      (SizedBytes.ofList_valid _))
    (encodeAndsSized_valid _ _ _ _)

theorem toList_encodeAigerSeqSized (g : AigerSeq) :
    (encodeAigerSeqSized g).toList = encodeAigerSeq g := by
  unfold encodeAigerSeqSized encodeAigerSeq
  have h1 := sbConcat_valid (SizedBytes.ofList_valid (encodeAigerHdr g.M g.I g.L g.O g.A))
    (SizedBytes.ofList_valid (encodeLatchesGo g.I g.latchNext g.latchReset g.L 0))
  have h2 := sbConcat_valid h1 (SizedBytes.ofList_valid (encodeLitLines g.outs.toList))
  rw [toList_sbConcat h2 (encodeAndsSized_valid _ _ _ _),
    toList_sbConcat h1 (SizedBytes.ofList_valid _),
    toList_sbConcat (SizedBytes.ofList_valid _) (SizedBytes.ofList_valid _),
    SizedBytes.toList_ofList, SizedBytes.toList_ofList, SizedBytes.toList_ofList,
    toList_encodeAndsSized]

private theorem u8_and_ff_loc (n : Nat) : (UInt8.ofNat (n &&& 0xFF)).toNat = n % 256 := by
  rw [show (0xFF : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    UInt8.toNat_ofNat', Nat.mod_mod]

private theorem nat_div_256_step (k : Nat) : k % 256 + 256 * (k / 256) = k := by
  rw [Nat.add_comm]; exact Nat.div_add_mod k 256

private theorem littleEndian_u32LE_loc {w : Nat} (hw : w < 2 ^ 32) :
    littleEndian (u32LE w) = w := by
  have hdiv3 : w / 2 ^ 24 < 256 := Nat.div_lt_of_lt_mul hw
  dsimp only [u32LE, littleEndian]
  rw [u8_and_ff_loc, u8_and_ff_loc, u8_and_ff_loc, u8_and_ff_loc,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hdiv3]
  have h1 : w / 2 ^ 24 = (w / 2 ^ 16) / 256 := by rw [Nat.div_div_eq_div_mul]
  have h2 : w / 2 ^ 16 = (w / 2 ^ 8) / 256 := by rw [Nat.div_div_eq_div_mul]
  rw [h1, nat_div_256_step, h2, nat_div_256_step, show (2 ^ 8 : Nat) = 256 from rfl,
    nat_div_256_step]

private theorem u32sLE_length_loc (xs : List Nat) : (u32sLE xs).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    unfold u32sLE at ih ⊢
    rw [List.flatMap_cons, List.length_append, show (u32LE _).length = 4 from rfl, ih,
      List.length_cons, Nat.mul_succ, Nat.add_comm]

private theorem packWordsRev_add (acc : Nat) (ws : List Nat) :
    packWordsRev acc ws = packWordsRev 0 ws + acc * 2 ^ (32 * ws.length) :=
  hornerRev_add 32 id packWordsRev (fun _ => rfl) (fun _ _ _ => rfl) acc ws

private theorem packWordsRev_zero_eq_littleEndian (rev : List Nat)
    (hbd : ∀ w ∈ rev, w < 2 ^ 32) : packWordsRev 0 rev = littleEndian (u32sLE rev.reverse) := by
  induction rev with
  | nil => rfl
  | cons w rest ih =>
    have hw := hbd w List.mem_cons_self
    have ih' := ih fun x hx => hbd x (List.mem_cons_of_mem _ hx)
    have hstep := packWordsRev_add w rest
    dsimp only [packWordsRev]
    rw [Nat.zero_shiftLeft, Nat.zero_add, hstep, ih']
    simp only [List.reverse_cons, u32sLE, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, littleEndian_append, littleEndian_u32LE_loc hw]
    rw [← show u32sLE rest.reverse = rest.reverse.flatMap u32LE from rfl,
      u32sLE_length_loc, List.length_reverse, ← Nat.mul_assoc,
      show 8 * 4 = 32 from rfl, Nat.mul_comm _ w]

private theorem pushPairWordsRev_eq (acc : List Nat) (ps : List (UInt32 × UInt32)) :
    pushPairWordsRev acc ps = (ps.flatMap fun p => [p.1.toNat, p.2.toNat]).reverse ++ acc := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    dsimp only [pushPairWordsRev]
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.reverse_cons,
      List.append_assoc]
    exact ih (p.2.toNat :: p.1.toNat :: acc)

private theorem flatMap_pair_len_loc (ps : List (UInt32 × UInt32)) :
    (ps.flatMap fun q => [q.1.toNat, q.2.toNat]).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons _ ps ih =>
    rw [List.flatMap_cons, List.length_append, show ([_, _] : List Nat).length = 2 from rfl,
      ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

private theorem mem_flatMap_pair_lt {ps : List (UInt32 × UInt32)} {w : Nat}
    (hw : w ∈ ps.flatMap fun q => [q.1.toNat, q.2.toNat]) : w < 2 ^ 32 := by
  rcases List.mem_flatMap.mp hw with ⟨q, _, hq⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact q.1.toNat_lt
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact q.2.toNat_lt
    · exact absurd hq List.not_mem_nil

theorem encodeCecProbSized_eq_ofList {p : CecProb} (hp : ProbWf p) :
    encodeCecProbSized p = SizedBytes.ofList (encodeCecProbOf p) := by
  let rev0 := pushPairWordsRev [] p.orig.nodes.toList
  let rev1 := pushPairWordsRev rev0 p.outs
  let hdrRev := [p.outs.length, p.orig.nodes.size, p.orig.A,
    cec2Version.toNat, cec2Magic.toNat]
  have hrev1 : rev1 =
      (p.orig.nodes.toList.flatMap (fun g => [g.1.toNat, g.2.toNat]) ++
       p.outs.flatMap (fun q => [q.1.toNat, q.2.toNat])).reverse := by
    dsimp only [rev1, rev0]
    rw [pushPairWordsRev_eq, pushPairWordsRev_eq, List.append_nil, List.reverse_append]
  have hlen1 : rev1.length = 2 * p.orig.nodes.size + 2 * p.outs.length := by
    rw [hrev1, List.length_reverse, List.length_append, flatMap_pair_len_loc, flatMap_pair_len_loc,
      Array.length_toList]
  have hbd : ∀ w ∈ rev1 ++ hdrRev, w < 2 ^ 32 := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rw [hrev1, List.mem_reverse] at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact mem_flatMap_pair_lt hw
      · exact mem_flatMap_pair_lt hw
    · have hnodes : p.orig.nodes.size < 2 ^ 32 :=
        Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hp.orig_bd) (by decide)
      have hA : p.orig.A < 2 ^ 32 :=
        Nat.lt_trans
          (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
            hp.orig_bd)
          (by decide)
      have houts : p.outs.length < 2 ^ 32 := Nat.lt_of_le_of_lt hp.outs_le (by decide)
      rcases List.mem_cons.mp hw with rfl | hw
      · exact houts
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact hnodes
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact hA
          · rcases List.mem_cons.mp hw with rfl | hw
            · exact cec2Version.toNat_lt
            · rcases List.mem_cons.mp hw with rfl | hw
              · exact cec2Magic.toNat_lt
              · exact absurd hw List.not_mem_nil
  have hwords : encodeCecProbOf p = u32sLE (rev1 ++ hdrRev).reverse := by
    rw [List.reverse_append, hrev1, List.reverse_reverse]
    simp only [encodeCecProbOf, encodeCecProb, hdrRev, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, u32sLE, List.flatMap_append, List.flatMap_map,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
      List.length_map, Array.length_toList]
  rw [hwords]
  simp only [encodeCecProbSized, SizedBytes.ofList, encodeBytes, SizedBytes.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [u32sLE_length_loc, List.length_reverse, List.length_append, hlen1,
      show hdrRev.length = 5 from rfl, Nat.add_comm _ 5, Nat.add_assoc]
  · change packWordsRev 1 (rev1 ++ hdrRev) = _
    rw [packWordsRev_add 1 (rev1 ++ hdrRev),
      packWordsRev_zero_eq_littleEndian (rev1 ++ hdrRev) hbd,
      Nat.one_mul, u32sLE_length_loc, List.length_reverse, ← Nat.mul_assoc,
      show 8 * 4 = 32 from rfl]

theorem encodeCecProbSized_valid {p : CecProb} (hp : ProbWf p) :
    (encodeCecProbSized p).Valid := by
  rw [encodeCecProbSized_eq_ofList hp]; exact SizedBytes.ofList_valid _

theorem toList_encodeCecProbSized {p : CecProb} (hp : ProbWf p) :
    (encodeCecProbSized p).toList = encodeCecProbOf p := by
  rw [encodeCecProbSized_eq_ofList hp, SizedBytes.toList_ofList]

theorem RevAig.ofAig_props (g : Aig) :
    (RevAig.ofAig g).gatesRev.length = (RevAig.ofAig g).nGates ∧
    (RevAig.ofAig g).toAig = g := by
  cases g with
  | mk A nodes =>
    dsimp only [RevAig.ofAig, RevAig.toAig]
    refine ⟨by rw [List.length_reverse, Array.length_toList], ?_⟩
    rw [List.reverse_reverse, Array.toArray_toList]

private theorem revAig_push_toAig {r : RevAig} (hlen : r.gatesRev.length = r.nGates)
    (l r' : UInt32) :
    (({ r with nGates := r.nGates + 1, gatesRev := (l, r') :: r.gatesRev } : RevAig).toAig,
      UInt32.ofNat (2 * (r.nPi + 1 + r.nGates))) =
      r.toAig.pushNode l r' := by
  dsimp only [RevAig.toAig, Aig.pushNode]
  have hsz : r.gatesRev.reverse.toArray.size = r.nGates := by
    rw [List.size_toArray, List.length_reverse, hlen]
  rw [hsz]
  refine Prod.ext (congrArg (Aig.mk r.nPi) ?_) rfl
  apply Array.toList_inj.mp
  rw [List.toList_toArray, Array.toList_push, List.toList_toArray, List.reverse_cons]

private theorem rev_ite_branch {c : Bool} {r r' : RevAig} {x out : UInt32}
    {rk : Option (RevAig × UInt32)} {ak : Aig × UInt32}
    (hlen : r.gatesRev.length = r.nGates)
    (hk : rk = some (r', out) → r'.gatesRev.length = r'.nGates ∧ some ak = some (r'.toAig, out))
    (h : (if c = true then some (r, x) else rk) = some (r', out)) :
    r'.gatesRev.length = r'.nGates ∧
      some (if c = true then (r.toAig, x) else ak) = some (r'.toAig, out) := by
  cases hc : c with
  | true =>
    simp only [hc, ↓reduceIte] at h ⊢
    rcases Option.some.inj h with ⟨rfl, rfl⟩
    exact ⟨hlen, rfl⟩
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact hk h

theorem revMkAndChecked_toAig {r r' : RevAig} {a b out : UInt32}
    (hlen : r.gatesRev.length = r.nGates)
    (h : revMkAndChecked r a b = some (r', out)) :
    r'.gatesRev.length = r'.nGates ∧ mkAndChecked r.toAig a b = some (r'.toAig, out) := by
  unfold revMkAndChecked at h
  unfold mkAndChecked aigMkAnd
  have hsz : r.toAig.nodes.size = r.nGates := by
    dsimp only [RevAig.toAig]; rw [List.size_toArray, List.length_reverse, hlen]
  rw [show r.toAig.A = r.nPi from rfl, hsz]
  cases hlt : Nat.blt (r.nPi + 1 + r.nGates) aigerMaxM
  · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp only [hlt, ↓reduceIte] at h ⊢
    refine rev_ite_branch hlen (fun h => rev_ite_branch hlen (fun h => rev_ite_branch hlen
      (fun h => rev_ite_branch hlen (fun h => rev_ite_branch hlen (fun h => ?_) h) h) h) h) h
    rcases Option.some.inj h with ⟨rfl, rfl⟩
    refine ⟨by rw [List.length_cons, hlen], ?_⟩
    split <;> exact congrArg some (revAig_push_toAig hlen _ _).symm

theorem treeMatchesEnv_empty :
    TreeMatchesEnv .empty (#[] : Array (Σ w : Nat, LitVec w)) :=
  fun _ _ => rfl

theorem treeMatchesEnv_push {t : BinTree (Σ w : Nat, LitVec w)}
    {env : Array (Σ w : Nat, LitVec w)} (hm : TreeMatchesEnv t env)
    (hsz : env.size < u32Bound) (v : Σ w : Nat, LitVec w) :
    TreeMatchesEnv (t.insert env.size v) (env.push v) := by
  intro k hk
  by_cases hkeq : k = env.size
  · subst hkeq
    rw [radixGet_insert_same t v hsz, Array.getElem?_push_size]
  · rw [radixGet_insert_ne t v hsz hk (Ne.symm hkeq), hm k hk]
    by_cases hlt : k < env.size
    · rw [Array.getElem?_push_lt hlt, Array.getElem?_eq_getElem hlt]
    · have hgt : env.size < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hkeq)
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt),
        Array.getElem?_eq_none (by rw [Array.size_push]; exact hgt)]

theorem pushHVecTree_matches {ws : List Nat} (xs : HVec LitVec ws)
    (t : BinTree (Σ w : Nat, LitVec w)) (env : Array (Σ w : Nat, LitVec w))
    (hm : TreeMatchesEnv t env) (hbd : env.size + ws.length ≤ u32Bound) :
    let (slot1, t1) := pushHVecTree xs env.size t
    slot1 = (pushHVec xs env).size ∧
    (pushHVec xs env).size = env.size + ws.length ∧
    TreeMatchesEnv t1 (pushHVec xs env) := by
  induction ws generalizing t env with
  | nil => exact ⟨rfl, rfl, hm⟩
  | cons w ws ih =>
    rcases xs with ⟨lv, rest⟩
    rw [List.length_cons] at hbd
    have hlt : env.size < u32Bound :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos ws.length)) hbd
    have hbd' : (env.push ⟨w, lv⟩).size + ws.length ≤ u32Bound := by
      rw [Array.size_push, Nat.add_assoc, Nat.add_comm 1 ws.length, ← Nat.add_assoc]; exact hbd
    have hrec := ih rest (t.insert env.size ⟨w, lv⟩) (env.push ⟨w, lv⟩)
      (treeMatchesEnv_push hm hlt ⟨w, lv⟩) hbd'
    dsimp only [pushHVecTree, pushHVec]
    rw [Array.size_push] at hrec
    exact ⟨hrec.1, hrec.2.1.trans (by rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ws.length,
      ← Nat.add_assoc]), hrec.2.2⟩

theorem fastLookupLitVecBounded_eq {slot : Nat} {t : BinTree (Σ w : Nat, LitVec w)}
    {env : Array (Σ w : Nat, LitVec w)} (hm : TreeMatchesEnv t env)
    (hslot : slot = env.size) (hbd : env.size ≤ u32Bound) (w idx : Nat) :
    fastLookupLitVecBounded slot t w idx = lookupLitVec env w idx := by
  subst hslot
  unfold fastLookupLitVecBounded fastLookupLitVec lookupLitVec
  by_cases hlt : idx < env.size
  · simp only [Nat.blt_eq.mpr hlt, ↓reduceIte, hm idx (Nat.lt_of_lt_of_le hlt hbd)]
    cases env[idx]? with
    | none => rfl
    | some p => rfl
  · simp only [Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp hlt), Bool.false_eq_true, ↓reduceIte,
      Array.getElem?_eq_none (Nat.le_of_not_lt hlt)]

/-- Sharded append lemma for `fastCompileWordRange`. -/
theorem fastCompileWordRange_append (xs ys : List WordOp) (slot : Nat) (g : Aig)
    (t : BinTree (Σ w : Nat, LitVec w)) :
    fastCompileWordRange (xs ++ ys) slot g t =
      (fastCompileWordRange xs slot g t).bind fun (slot1, g1, t1) =>
        fastCompileWordRange ys slot1 g1 t1 := by
  induction xs generalizing slot g t with
  | nil => rfl
  | cons op xs ih =>
    dsimp only [List.cons_append, fastCompileWordRange]
    cases fastCompileWordOp g t op with
    | none => rfl
    | some p => exact ih (slot + 1) p.1 (t.insert slot ⟨op.outWidth, p.2⟩)

theorem fastCompileWordOp_eq {g : Aig} {t : BinTree (Σ w : Nat, LitVec w)}
    {env : Array (Σ w : Nat, LitVec w)} (hm : TreeMatchesEnv t env)
    (op : WordOp) (hbd : WordOpSlotsLt u32Bound op) :
    fastCompileWordOp g t op = compileWordOp g env op := by
  have hlk : ∀ w k, k < u32Bound → fastLookupLitVec t w k = lookupLitVec env w k :=
    fun w k hk => by
      dsimp only [fastLookupLitVec, lookupLitVec]
      rw [hm k hk]
      cases env[k]? <;> rfl
  cases op with
  | const _ _ => rfl
  | not _ _ | extract _ _ _ _ | zext _ _ _ | sext _ _ _ | rep _ _ _ =>
    dsimp only [fastCompileWordOp, compileWordOp]; rw [hlk _ _ hbd]
  | and _ _ _ | or _ _ _ | xor _ _ _ | add _ _ _ | sub _ _ _ | mul _ _ _
  | shl _ _ _ _ | lshr _ _ _ _ | ashr _ _ _ _ | eq _ _ _ | ult _ _ _ | slt _ _ _
  | concat _ _ _ _ =>
    dsimp only [fastCompileWordOp, compileWordOp]; rw [hlk _ _ hbd.1, hlk _ _ hbd.2]
  | ite _ _ _ _ =>
    dsimp only [fastCompileWordOp, compileWordOp]
    rw [hlk _ _ hbd.1, hlk _ _ hbd.2.1, hlk _ _ hbd.2.2]

/-- Soundness of `fastCompileWordRange` relative to `compileWordRange`. -/
theorem fastCompileWordRange_eq (ops : List WordOp) (g : Aig)
    (t : BinTree (Σ w : Nat, LitVec w)) (env : Array (Σ w : Nat, LitVec w))
    (hm : TreeMatchesEnv t env) (hlen : env.size + ops.length ≤ u32Bound)
    (hbd : ∀ op ∈ ops, WordOpSlotsLt u32Bound op) :
    match compileWordRange ops g env, fastCompileWordRange ops env.size g t with
    | none, none => True
    | some (g1, env1), some (slot1, g2, t2) =>
      g1 = g2 ∧ slot1 = env1.size ∧ TreeMatchesEnv t2 env1
    | _, _ => False := by
  induction ops generalizing g t env with
  | nil => exact ⟨rfl, rfl, hm⟩
  | cons op rest ih =>
    have hop := fastCompileWordOp_eq (g := g) hm op (hbd op List.mem_cons_self)
    dsimp only [compileWordRange, fastCompileWordRange]
    rw [hop]
    cases compileWordOp g env op with
    | none => trivial
    | some p =>
      rw [List.length_cons] at hlen
      have hsz : env.size < u32Bound :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos rest.length)) hlen
      have hpush := treeMatchesEnv_push hm hsz ⟨op.outWidth, p.2⟩
      have hlen' : (env.push ⟨op.outWidth, p.2⟩).size + rest.length ≤ u32Bound := by
        rw [Array.size_push, Nat.add_assoc, Nat.add_comm 1 rest.length, ← Nat.add_assoc]
        exact hlen
      have hrec := ih p.1 (t.insert env.size ⟨op.outWidth, p.2⟩)
        (env.push ⟨op.outWidth, p.2⟩) hpush hlen'
        (fun x hx => hbd x (List.mem_cons_of_mem _ hx))
      dsimp only at hrec ⊢
      rwa [Array.size_push] at hrec

end

end LeanQbe.T.Examples.Quartz.Backend
