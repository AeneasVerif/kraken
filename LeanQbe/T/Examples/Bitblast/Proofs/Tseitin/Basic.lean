/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin
public import LeanQbe.T.Logic.FrameCalc.Lemmas
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Dimacs.RoundTrip
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BvBits
meta import LeanQbe.T.Logic.BvBitsTactics

/-!
# Shared Pure, Byte/Region, and `detectIteExpr` Helpers (`Proofs.Tseitin.Basic`)

Shared BitVec, `natToBytes`, `encodeDimacsLit`, `coiMarkLoop`, `pass1*`, byte/region memory
lemmas, and inline `detectIteExpr` WP lemma shared across `Proofs/Tseitin/*.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open Std Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin

open scoped LeanQbe.T.C0Grind

/-! ## 1. Pure `BitVec`, `natToBytes`, `encodeDimacsLit`, and `coiMark` Lemmas -/

public theorem bv64_sub_toNat {a b : BitVec 64} (hle : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)

public theorem bv32_lsr1_add1_toNat (x : BitVec 32) :
    ((x >>> 1) + (1 : BitVec 32)).toNat = x.toNat / 2 + 1 := by
  wnf_omega

public theorem natToBytes_lt_10 {n : Nat} (h : n < 10) :
    natToBytes n = [(48 + n).toUInt8] :=
  Dimacs.natToBytes_lt_10 h

public theorem natToBytes_ge_10 {n : Nat} (h : 10 ≤ n) :
    natToBytes n = natToBytes (n / 10) ++ [(48 + n % 10).toUInt8] :=
  Dimacs.natToBytes_ge_10 h

public theorem natToBytes_length_pos (n : Nat) : 0 < (natToBytes n).length :=
  Dimacs.natToBytes_length_pos n

public theorem natToBytes_length_le_10 {n : Nat} (hn : n < 2 ^ 32) :
    (natToBytes n).length ≤ 10 :=
  Dimacs.natToBytes_length_le_10 hn

public theorem encodeDimacsLit_eq_bv (l : BitVec 32) :
    encodeDimacsLit (litToDimacs (UInt32.ofBitVec l)) =
      (if (l &&& 1#32) == 0#32 then [] else [asciiMinus]) ++
        natToBytes ((l >>> 1).toNat + 1) ++ [asciiSpace] := by
  unfold encodeDimacsLit litToDimacs
  have h1 : (UInt32.ofBitVec l >>> 1).toNat = (l >>> 1).toNat := rfl
  have h2 : ((UInt32.ofBitVec l &&& 1) == 0) = ((l &&& 1#32) == 0#32) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    exact ⟨fun h => congrArg UInt32.toBitVec h, fun h => congrArg UInt32.ofBitVec h⟩
  rw [h1, h2]

public theorem encodeDimacsLit_length_bv (l : BitVec 32) :
    (encodeDimacsLit (litToDimacs (UInt32.ofBitVec l))).length =
      (l &&& 1#32).toNat + (natToBytes ((l >>> 1).toNat + 1)).length + 1 := by
  rw [encodeDimacsLit_eq_bv]
  have hand := bv32_and1_le_one l
  by_cases hc : ((l &&& 1#32) == 0#32) = true
  · have hz : (l &&& 1#32).toNat = 0 := by rw [beq_iff_eq.mp hc]; rfl
    simp [hc, hz, Nat.add_comm]
  · have hne : (l &&& 1#32) ≠ 0#32 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hc)
    have h1 : (l &&& 1#32).toNat = 1 := by
      have : (l &&& 1#32).toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq (by simpa using hz))
      c0_grind
    simp [hc, h1]; c0_grind

private theorem encodeDimacsLit_length_le_bv (l : BitVec 32) :
    (encodeDimacsLit (litToDimacs (UInt32.ofBitVec l))).length ≤ 12 := by
  rw [encodeDimacsLit_length_bv]
  have ha := bv32_and1_le_one l
  have hl : (l >>> 1).toNat + 1 < 2 ^ 32 := by rw [bv32_ushr1_eq_div2]; have := l.isLt; c0_grind
  have hn := natToBytes_length_le_10 hl
  c0_grind

private theorem marksToBool_getD (ms : List UInt8) {i : Nat} (hi : i < ms.length) :
    (marksToBool ms).getD i false = (ms[i] != 0) := by
  simp [marksToBool, hi]

public theorem marksToBool_replicate_false (n : Nat) :
    marksToBool (List.replicate n 0) = Array.replicate n false := by
  unfold marksToBool; apply Array.ext'; simp [List.map_replicate]

public theorem marksToBool_set_one (ms : List UInt8) (i : Nat) :
    marksToBool (if i < ms.length then ms.set i 1 else ms) =
      (marksToBool ms).setIfInBounds i true := by
  unfold marksToBool
  by_cases hi : i < ms.length
  · simp only [hi, ↓reduceIte, Array.setIfInBounds]
    have hsz : i < (ms.map (· != 0)).toArray.size := by simpa using hi
    simp only [hsz, ↓reduceDIte]; apply Array.ext'; simp [List.map_set]
  · simp [hi, Array.setIfInBounds]

public theorem marksToBool_true_of_ne (ms : List UInt8) {i : Nat} (hi : i < ms.length)
    (hne : (ms[i]'hi).toNat ≠ 0) : (marksToBool ms).getD i false = true := by
  rw [marksToBool_getD ms hi, bne_iff_ne]
  intro hz; apply hne; rw [hz]; rfl

public theorem marksToBool_false_of_eq (ms : List UInt8) {i : Nat} (hi : i < ms.length)
    (heq : (ms[i]'hi).toNat = 0) : (marksToBool ms).getD i false = false := by
  rw [marksToBool_getD ms hi, bne_eq_false_iff_eq]
  exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq)

public theorem coiMarkLoop_succ {g : Aig} {k : Nat} (hk : k < g.nodes.size)
    (marks : Array Bool) :
    coiMarkLoop g (k + 1) marks =
      coiMarkLoop g k (if marks.getD (g.A + 1 + k) false then
        match detectIte g k hk with
        | some (c, t, f) =>
          ((marks.setIfInBounds (c >>> 1).toNat true).setIfInBounds
            (t >>> 1).toNat true).setIfInBounds (f >>> 1).toNat true
        | none =>
          let gate := g.nodes[k]
          (marks.setIfInBounds (gate.1 >>> 1).toNat true).setIfInBounds (gate.2 >>> 1).toNat true
      else marks) := by
  simp only [coiMarkLoop, hk, ↓reduceDIte]; rfl

/-! ## 2. Pure `Ref.Tseitin` and Pass-1 Helpers -/

public theorem bv64_add_ofNat_toNat {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  wnf_omega

public theorem litToDimacs_neg_out {n : Nat} (hn : n < 2 ^ 31) :
    litToDimacs (UInt32.ofBitVec ((BitVec.ofNat 32 n <<< (1 : BitVec 32)) ||| 1#32)) =
      (n + 1, false) := by
  unfold litToDimacs
  have hto : (BitVec.ofNat 32 n).toNat = n := BvBits.bv_toNat_ofNat_lt (by omega)
  have h1 :
      (UInt32.ofBitVec ((BitVec.ofNat 32 n <<< (1 : BitVec 32)) ||| 1#32) >>> 1).toNat = n := by
    change (((BitVec.ofNat 32 n <<< 1) ||| 1#32) >>> 1).toNat = n
    rw [BvBits.bv32_shl1_or_one_ushiftRight1 (by omega), hto]
  have h2 :
      (UInt32.ofBitVec ((BitVec.ofNat 32 n <<< (1 : BitVec 32)) ||| 1#32) &&& 1 == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro hz
    exact BvBits.bv_or_and_self_ne_zero (x := BitVec.ofNat 32 n <<< (1 : BitVec 32))
      (m := 1#32) (by decide) (congrArg UInt32.toBitVec hz)
  rw [h1, h2]

public theorem litToDimacs_pos_out {n : Nat} (hn : n < 2 ^ 31) :
    litToDimacs (UInt32.ofBitVec (BitVec.ofNat 32 n <<< (1 : BitVec 32))) = (n + 1, true) := by
  unfold litToDimacs
  have hto : (BitVec.ofNat 32 n).toNat = n := BvBits.bv_toNat_ofNat_lt (by omega)
  have h1 : (UInt32.ofBitVec (BitVec.ofNat 32 n <<< (1 : BitVec 32)) >>> 1).toNat = n := by
    change ((BitVec.ofNat 32 n <<< 1) >>> 1).toNat = n
    rw [BvBits.bv_packed_extract_self (len := 31) (by decide) (by omega), hto]
  have h2 : (UInt32.ofBitVec (BitVec.ofNat 32 n <<< (1 : BitVec 32)) &&& 1 == 0) = true := by
    rw [beq_iff_eq]; apply UInt32.eq_of_toBitVec_eq; c0_bv_bits
  rw [h1, h2]

private theorem litToDimacs_xor1 (l : BitVec 32) :
    litToDimacs (UInt32.ofBitVec (l ^^^ 1#32)) =
      ((litToDimacs (UInt32.ofBitVec l)).1, !(litToDimacs (UInt32.ofBitVec l)).2) := by
  unfold litToDimacs
  have hsr : (l ^^^ 1#32) >>> (1 : BitVec 32) = l >>> (1 : BitVec 32) := by c0_bv_bits
  have h1 : (UInt32.ofBitVec (l ^^^ 1#32) >>> 1).toNat = (UInt32.ofBitVec l >>> 1).toNat :=
    congrArg BitVec.toNat hsr
  have heqb (x : BitVec 32) : ((UInt32.ofBitVec x &&& 1) == 0) = ((x &&& 1#32) == 0#32) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    exact ⟨congrArg UInt32.toBitVec, congrArg UInt32.ofBitVec⟩
  have hd : ((l ^^^ 1#32) &&& 1#32 == 0#32) = !((l &&& 1#32) == 0#32) := by
    rw [show (l ^^^ 1#32) &&& 1#32 = (l &&& 1#32) ^^^ 1#32 by c0_bv_bits]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (bv32_and1_le_one l) with h | h
    · rw [BitVec.eq_of_toNat_eq (by simpa using h : (l &&& 1#32).toNat = (0#32).toNat)]; decide
    · rw [BitVec.eq_of_toNat_eq (by simpa using h : (l &&& 1#32).toNat = (1#32).toNat)]; decide
  rw [h1, heqb (l ^^^ 1#32), heqb l, hd]

private def clauseMaxVar (m : Nat) (cl : Std.Internal.Sat.CNF.Clause Nat) : Nat :=
  List.foldl (fun m' l => max m' l.1) m cl.literals

public theorem foldl_max_init {α : Type} (f : α → Nat) (xs : List α) (m0 : Nat) :
    List.foldl (fun m x => max m (f x)) m0 xs =
      max m0 (List.foldl (fun m x => max m (f x)) 0 xs) := by
  induction xs generalizing m0 with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_max]; rw [ih (max m0 (f x)), ih (f x)]; c0_grind

private theorem foldl_clauseMaxVar_init (cs : List (Std.Internal.Sat.CNF.Clause Nat)) (m0 : Nat) :
    List.foldl clauseMaxVar m0 cs = max m0 (List.foldl clauseMaxVar 0 cs) := by
  induction cs generalizing m0 with
  | nil => simp
  | cons cl cs ih =>
    have hc : clauseMaxVar m0 cl = max m0 (clauseMaxVar 0 cl) := by
      unfold clauseMaxVar; exact foldl_max_init (fun l => l.1) cl.literals m0
    simp only [List.foldl_cons]; rw [hc, ih (max m0 (clauseMaxVar 0 cl)), ih (clauseMaxVar 0 cl)]
    c0_grind

private theorem cnfMaxVar_eq_foldl (cnf : Std.Internal.Sat.CNF Nat) :
    cnfMaxVar cnf = List.foldl clauseMaxVar 0 cnf.clauses.toList := by
  unfold cnfMaxVar clauseMaxVar; rw [← Array.foldl_toList]

private theorem clauses_foldl_add (init : Std.Internal.Sat.CNF Nat)
    (cs : List (Std.Internal.Sat.CNF.Clause Nat)) :
    (List.foldl Std.Internal.Sat.CNF.add init cs).clauses.toList = init.clauses.toList ++ cs := by
  induction cs generalizing init <;> simp [Std.Internal.Sat.CNF.add, List.append_assoc, *]

public theorem cnfMaxVar_root0 (g : Aig) (marks : Array Bool) :
    cnfMaxVar (tseitin g marks (UInt32.ofBitVec 0#32)) = 0 := by
  have hroot : (UInt32.ofBitVec 0#32 == 0) = true := rfl
  simp only [tseitin, hroot, ↓reduceIte, cnfMaxVar_eq_foldl, Std.Internal.Sat.CNF.add,
    Std.Internal.Sat.CNF.empty,
    Array.toList_push, List.nil_append, List.foldl_cons, List.foldl_nil, clauseMaxVar,
    Std.Internal.Sat.CNF.Clause.literals_empty]

public theorem encodeDimacs_root0 (g : Aig) (marks : Array Bool) :
    encodeDimacs (tseitin g marks (UInt32.ofBitVec 0#32)) =
      dimacsHeaderPrefix ++ natToBytes 0 ++ [asciiSpace] ++ natToBytes 1 ++
        [asciiNewline, asciiZero, asciiNewline] := by
  have hroot : (UInt32.ofBitVec 0#32 == 0) = true := rfl
  have hmax := cnfMaxVar_root0 g marks
  simp only [tseitin, hroot, ↓reduceIte] at hmax ⊢; rw [encodeDimacs, hmax]
  simp [Std.Internal.Sat.CNF.add, Std.Internal.Sat.CNF.empty, encodeDimacsClause,
    Std.Internal.Sat.CNF.Clause.literals_empty, List.append_assoc]

private def prefixClauses (g : Aig) (marks : Array Bool) (k : Nat) :
    List (Std.Internal.Sat.CNF.Clause Nat) :=
  (List.range k).flatMap fun i => if h : i < g.nodes.size then
    if marks.getD (g.A + 1 + i) false = true then
      gateClauses g i h else [] else []

private theorem prefixClauses_succ (g : Aig) (marks : Array Bool) {k : Nat}
    (hk : k < g.nodes.size) :
    prefixClauses g marks (k + 1) = prefixClauses g marks k ++
      if marks.getD (g.A + 1 + k) false = true then
        gateClauses g k hk else [] := by
  unfold prefixClauses; rw [List.range_succ, List.flatMap_append]; simp [hk]

public def pass1Mv (g : Aig) (marks : Array Bool) (root : BitVec 32)
    (k : Nat) : Nat :=
  List.foldl clauseMaxVar ((root >>> 1).toNat + 1) (prefixClauses g marks k)
public def pass1Nc (g : Aig) (marks : Array Bool) (k : Nat) : Nat :=
  1 + (prefixClauses g marks k).length
public def pass1Bytes (g : Aig) (marks : Array Bool) (k : Nat) : List UInt8 :=
  (prefixClauses g marks k).flatMap encodeDimacsClause
public def pass1BodyBytes (g : Aig) (marks : Array Bool) (root : BitVec 32)
    (k : Nat) : Nat :=
  (encodeDimacsClause
    (Std.Internal.Sat.CNF.Clause.ofLiterals [litToDimacs (UInt32.ofBitVec root)])).length +
    (pass1Bytes g marks k).length

public theorem encodeDimacsClause_ofLiterals (xs : List (Std.Internal.Sat.Literal Nat)) :
    encodeDimacsClause (Std.Internal.Sat.CNF.Clause.ofLiterals xs) =
      xs.flatMap encodeDimacsLit ++ [asciiZero, asciiNewline] := by
  unfold encodeDimacsClause; rw [Std.Internal.Sat.CNF.Clause.literals_ofLiterals]

public theorem andClauses_flatMap_eq (outNode : Nat) (l1 l2 : UInt32) :
    (andClauses outNode l1 l2).flatMap encodeDimacsClause =
      (encodeDimacsLit (outNode + 1, false) ++ encodeDimacsLit (litToDimacs l1) ++
        [asciiZero, asciiNewline]) ++
      ((encodeDimacsLit (outNode + 1, false) ++ encodeDimacsLit (litToDimacs l2) ++
        [asciiZero, asciiNewline]) ++
      (encodeDimacsLit (outNode + 1, true) ++
        encodeDimacsLit (litToDimacs (UInt32.ofBitVec (l1.toBitVec ^^^ 1#32))) ++
        encodeDimacsLit (litToDimacs (UInt32.ofBitVec (l2.toBitVec ^^^ 1#32))) ++
        [asciiZero, asciiNewline])) := by
  have hx1 := litToDimacs_xor1 l1.toBitVec; have hx2 := litToDimacs_xor1 l2.toBitVec
  simp only [UInt32.ofBitVec_toBitVec] at hx1 hx2
  simp only [andClauses, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    encodeDimacsClause_ofLiterals, ← hx1, ← hx2, List.append_assoc]

public theorem iteClauses_flatMap_eq (outNode : Nat) (c t f : UInt32) :
    (iteClauses outNode c t f).flatMap encodeDimacsClause =
      (encodeDimacsLit (litToDimacs (UInt32.ofBitVec (c.toBitVec ^^^ 1#32))) ++
        encodeDimacsLit (litToDimacs (UInt32.ofBitVec (t.toBitVec ^^^ 1#32))) ++
        encodeDimacsLit (outNode + 1, true) ++ [asciiZero, asciiNewline]) ++
      ((encodeDimacsLit (litToDimacs (UInt32.ofBitVec (c.toBitVec ^^^ 1#32))) ++
        encodeDimacsLit (litToDimacs t) ++
        encodeDimacsLit (outNode + 1, false) ++ [asciiZero, asciiNewline]) ++
      ((encodeDimacsLit (litToDimacs c) ++
        encodeDimacsLit (litToDimacs (UInt32.ofBitVec (f.toBitVec ^^^ 1#32))) ++
        encodeDimacsLit (outNode + 1, true) ++ [asciiZero, asciiNewline]) ++
      (encodeDimacsLit (litToDimacs c) ++
        encodeDimacsLit (litToDimacs f) ++
        encodeDimacsLit (outNode + 1, false) ++ [asciiZero, asciiNewline]))) := by
  have hxc := litToDimacs_xor1 c.toBitVec
  have hxt := litToDimacs_xor1 t.toBitVec
  have hxf := litToDimacs_xor1 f.toBitVec
  simp only [UInt32.ofBitVec_toBitVec] at hxc hxt hxf
  simp only [iteClauses, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    encodeDimacsClause_ofLiterals, ← hxc, ← hxt, ← hxf, List.append_assoc]

private theorem lit_pair_len (x : UInt32) :
    (encodeDimacsLit (litToDimacs x)).length +
      (encodeDimacsLit (litToDimacs (UInt32.ofBitVec (x.toBitVec ^^^ 1#32)))).length =
      2 * (natToBytes ((x >>> 1).toNat + 1)).length + 3 := by
  have h1 := encodeDimacsLit_length_bv x.toBitVec
  have h2 := encodeDimacsLit_length_bv (x.toBitVec ^^^ 1#32)
  simp only [UInt32.ofBitVec_toBitVec] at h1
  have hshr : ((x.toBitVec ^^^ 1#32) >>> 1).toNat = (x.toBitVec >>> 1).toNat :=
    congrArg BitVec.toNat (by c0_bv_bit_grind : (x.toBitVec ^^^ 1#32) >>> 1 = x.toBitVec >>> 1)
  have hpar : (x.toBitVec &&& 1#32).toNat + ((x.toBitVec ^^^ 1#32) &&& 1#32).toNat = 1 := by
    have hxor : (x.toBitVec ^^^ 1#32) &&& 1#32 = (x.toBitVec &&& 1#32) ^^^ 1#32 := by
      c0_bv_bit_grind
    rw [hxor]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (bv32_and1_le_one x.toBitVec) with hz | ho
    · have hb : x.toBitVec &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq hz; rw [hb]; decide
    · have hb : x.toBitVec &&& 1#32 = 1#32 := BitVec.eq_of_toNat_eq ho; rw [hb]; decide
  have hxshr : (x.toBitVec >>> 1).toNat = (x >>> 1).toNat := rfl
  rw [h1, h2, hshr, hxshr]; c0_grind

public theorem pass1_zero (g : Aig) (marks : Array Bool) (root : BitVec 32) :
    pass1Mv g marks root 0 = (root >>> 1).toNat + 1 ∧ pass1Nc g marks 0 = 1 ∧
      pass1Bytes g marks 0 = [] ∧ pass1BodyBytes g marks root 0 =
        (encodeDimacsLit (litToDimacs (UInt32.ofBitVec root))).length + 2 := by
  have hz : prefixClauses g marks 0 = [] := by simp [prefixClauses]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [pass1Mv, pass1Nc, pass1Bytes, pass1BodyBytes, hz, encodeDimacsClause_ofLiterals]

public theorem pass1_succ_false (g : Aig) (marks : Array Bool) (root : BitVec 32) {k : Nat}
    (hk : k < g.nodes.size) (hf : marks.getD (g.A + 1 + k) false = false) :
    pass1Mv g marks root (k + 1) = pass1Mv g marks root k ∧
      pass1Nc g marks (k + 1) = pass1Nc g marks k ∧
      pass1Bytes g marks (k + 1) = pass1Bytes g marks k ∧
      pass1BodyBytes g marks root (k + 1) = pass1BodyBytes g marks root k := by
  have hp := prefixClauses_succ g marks hk
  simp only [hf, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hp
  simp [pass1Mv, pass1Nc, pass1Bytes, pass1BodyBytes, hp]

public theorem pass1_succ_true_and (g : Aig) (marks : Array Bool) (root : BitVec 32) {k : Nat}
    (hk : k < g.nodes.size) (ht : marks.getD (g.A + 1 + k) false = true)
    (hd : detectIte g k hk = none) :
    pass1Mv g marks root (k + 1) = max (max (max (pass1Mv g marks root k) (g.A + 1 + k + 1))
        (((g.nodes[k]'hk).1 >>> 1).toNat + 1)) (((g.nodes[k]'hk).2 >>> 1).toNat + 1) ∧
      pass1Nc g marks (k + 1) = pass1Nc g marks k + 3 ∧
      pass1Bytes g marks (k + 1) = pass1Bytes g marks k ++
        (andClauses (g.A + 1 + k) (g.nodes[k]'hk).1 (g.nodes[k]'hk).2).flatMap
          encodeDimacsClause ∧
      pass1BodyBytes g marks root (k + 1) = pass1BodyBytes g marks root k +
        ((natToBytes (g.A + 1 + k + 1)).length + 11 +
          (encodeDimacsLit (litToDimacs (g.nodes[k]'hk).1)).length +
          (encodeDimacsLit (litToDimacs (g.nodes[k]'hk).2)).length +
          (encodeDimacsLit (litToDimacs (UInt32.ofBitVec
            ((g.nodes[k]'hk).1.toBitVec ^^^ 1#32)))).length +
          (encodeDimacsLit (litToDimacs (UInt32.ofBitVec
            ((g.nodes[k]'hk).2.toBitVec ^^^ 1#32)))).length +
          2 * (natToBytes (g.A + 1 + k + 1)).length) := by
  have hp := prefixClauses_succ g marks hk
  simp only [ht, ↓reduceIte, gateClauses, hd] at hp
  have hbs : pass1Bytes g marks (k + 1) = pass1Bytes g marks k ++
      (andClauses (g.A + 1 + k) (g.nodes[k]'hk).1 (g.nodes[k]'hk).2).flatMap
        encodeDimacsClause := by unfold pass1Bytes; rw [hp, List.flatMap_append]
  have hlen : ((andClauses (g.A + 1 + k) (g.nodes[k]'hk).1 (g.nodes[k]'hk).2).flatMap
      encodeDimacsClause).length = (natToBytes (g.A + 1 + k + 1)).length + 11 +
        (encodeDimacsLit (litToDimacs (g.nodes[k]'hk).1)).length +
        (encodeDimacsLit (litToDimacs (g.nodes[k]'hk).2)).length +
        (encodeDimacsLit (litToDimacs (UInt32.ofBitVec
          ((g.nodes[k]'hk).1.toBitVec ^^^ 1#32)))).length +
        (encodeDimacsLit (litToDimacs (UInt32.ofBitVec
          ((g.nodes[k]'hk).2.toBitVec ^^^ 1#32)))).length +
        2 * (natToBytes (g.A + 1 + k + 1)).length := by
    rw [andClauses_flatMap_eq]; simp only [List.length_append, List.length_cons, List.length_nil]
    have hl1 : (encodeDimacsLit (g.A + 1 + k + 1, false)).length =
        (natToBytes (g.A + 1 + k + 1)).length + 2 := by
      simp [encodeDimacsLit, asciiMinus, asciiSpace]
    have hl2 : (encodeDimacsLit (g.A + 1 + k + 1, true)).length =
        (natToBytes (g.A + 1 + k + 1)).length + 1 := by simp [encodeDimacsLit, asciiSpace]
    rw [hl1, hl2]; c0_grind
  refine ⟨?_, by unfold pass1Nc; rw [hp, List.length_append]; simp [andClauses, Nat.add_assoc],
    hbs, by unfold pass1BodyBytes; rw [hbs, List.length_append, hlen]; c0_grind⟩
  unfold pass1Mv; rw [hp, List.foldl_append]
  simp only [andClauses, List.foldl_cons, List.foldl_nil, clauseMaxVar,
    Std.Internal.Sat.CNF.Clause.literals_ofLiterals]
  have hl1 : (litToDimacs (g.nodes[k]'hk).1).1 = ((g.nodes[k]'hk).1 >>> 1).toNat + 1 := rfl
  have hl2 : (litToDimacs (g.nodes[k]'hk).2).1 = ((g.nodes[k]'hk).2 >>> 1).toNat + 1 := rfl
  rw [hl1, hl2]
  change max (max (max (max (max (max (max (List.foldl clauseMaxVar _ (prefixClauses g marks k))
    (g.A + 1 + k + 1)) (((g.nodes[k]'hk).1 >>> 1).toNat + 1)) (g.A + 1 + k + 1))
    (((g.nodes[k]'hk).2 >>> 1).toNat + 1)) (g.A + 1 + k + 1))
    (((g.nodes[k]'hk).1 >>> 1).toNat + 1)) (((g.nodes[k]'hk).2 >>> 1).toNat + 1) = _; c0_grind

public theorem pass1_succ_true_ite (g : Aig) (marks : Array Bool) (root : BitVec 32) {k : Nat}
    (hk : k < g.nodes.size) (ht : marks.getD (g.A + 1 + k) false = true) {c t f : UInt32}
    (hd : detectIte g k hk = some (c, t, f)) :
    pass1Mv g marks root (k + 1) = max (max (max (max (pass1Mv g marks root k)
        (g.A + 1 + k + 1)) ((c >>> 1).toNat + 1)) ((t >>> 1).toNat + 1)) ((f >>> 1).toNat + 1) ∧
      pass1Nc g marks (k + 1) = pass1Nc g marks k + 4 ∧
      pass1Bytes g marks (k + 1) = pass1Bytes g marks k ++
        (iteClauses (g.A + 1 + k) c t f).flatMap encodeDimacsClause ∧
      pass1BodyBytes g marks root (k + 1) = pass1BodyBytes g marks root k +
        (4 * (natToBytes (g.A + 1 + k + 1)).length + 4 * (natToBytes ((c >>> 1).toNat + 1)).length +
          2 * (natToBytes ((t >>> 1).toNat + 1)).length +
          2 * (natToBytes ((f >>> 1).toNat + 1)).length + 26) := by
  have hp := prefixClauses_succ g marks hk
  simp only [ht, ↓reduceIte, gateClauses, hd] at hp
  have hbs : pass1Bytes g marks (k + 1) = pass1Bytes g marks k ++
      (iteClauses (g.A + 1 + k) c t f).flatMap encodeDimacsClause := by
    unfold pass1Bytes; rw [hp, List.flatMap_append]
  have hlen : ((iteClauses (g.A + 1 + k) c t f).flatMap encodeDimacsClause).length =
      4 * (natToBytes (g.A + 1 + k + 1)).length + 4 * (natToBytes ((c >>> 1).toNat + 1)).length +
        2 * (natToBytes ((t >>> 1).toNat + 1)).length +
        2 * (natToBytes ((f >>> 1).toNat + 1)).length + 26 := by
    rw [iteClauses_flatMap_eq]; simp only [List.length_append, List.length_cons, List.length_nil]
    have hl1 : (encodeDimacsLit (g.A + 1 + k + 1, false)).length =
        (natToBytes (g.A + 1 + k + 1)).length + 2 := by
      simp [encodeDimacsLit, asciiMinus, asciiSpace]
    have hl2 : (encodeDimacsLit (g.A + 1 + k + 1, true)).length =
        (natToBytes (g.A + 1 + k + 1)).length + 1 := by simp [encodeDimacsLit, asciiSpace]
    have hpc := lit_pair_len c; have hpt := lit_pair_len t; have hpf := lit_pair_len f
    rw [hl1, hl2]; c0_grind
  refine ⟨?_, by unfold pass1Nc; rw [hp, List.length_append]; simp [iteClauses, Nat.add_assoc],
    hbs, by unfold pass1BodyBytes; rw [hbs, List.length_append, hlen]; c0_grind⟩
  unfold pass1Mv; rw [hp, List.foldl_append]
  simp only [iteClauses, List.foldl_cons, List.foldl_nil, clauseMaxVar,
    Std.Internal.Sat.CNF.Clause.literals_ofLiterals]
  have hlc : (litToDimacs c).1 = (c >>> 1).toNat + 1 := rfl
  have hlt : (litToDimacs t).1 = (t >>> 1).toNat + 1 := rfl
  have hlf : (litToDimacs f).1 = (f >>> 1).toNat + 1 := rfl
  rw [hlc, hlt, hlf]
  change max (max (max (max (max (max (max (max (max (max (max (max
    (List.foldl clauseMaxVar _ (prefixClauses g marks k))
    ((c >>> 1).toNat + 1)) ((t >>> 1).toNat + 1)) (g.A + 1 + k + 1))
    ((c >>> 1).toNat + 1)) ((t >>> 1).toNat + 1)) (g.A + 1 + k + 1))
    ((c >>> 1).toNat + 1)) ((f >>> 1).toNat + 1)) (g.A + 1 + k + 1))
    ((c >>> 1).toNat + 1)) ((f >>> 1).toNat + 1)) (g.A + 1 + k + 1) = _
  have hdup (x u v w : Nat) :
      max (max (max (max (max (max x u) v) w) u) v) w = max (max (max x u) v) w := by
    have h1 : max (max (max (max x u) v) w) u = max (max (max x u) v) w := by c0_grind
    have h2 : max (max (max (max x u) v) w) v = max (max (max x u) v) w := by c0_grind
    rw [h1, h2]; c0_grind
  rw [hdup, hdup]
  have hdrop (x u v w z : Nat) :
      max (max (max (max (max (max x u) v) w) u) z) w = max (max (max (max x w) u) v) z := by
    have h1 : max (max (max (max x u) v) w) u = max (max (max x u) v) w := by c0_grind
    have h2 : max (max (max x u) v) w = max (max (max x w) u) v := by c0_grind
    rw [h1, h2]; c0_grind
  exact hdrop _ _ _ _ _

public theorem pass1Bytes_len_mono {g : Aig} (marks : Array Bool) {root : BitVec 32}
    {k1 k2 : Nat} (hle : k1 ≤ k2) (hk2 : k2 ≤ g.nodes.size) :
    (pass1Bytes g marks k1).length ≤ (pass1Bytes g marks k2).length := by
  have hb : ∀ {a b : Nat}, a ≤ b → b ≤ g.nodes.size →
      pass1BodyBytes g marks root a ≤ pass1BodyBytes g marks root b := by
    intro a b hab hb_sz; induction b with
    | zero => simp [show a = 0 by c0_grind]
    | succ k ih =>
      by_cases hlt : a ≤ k
      · have hs : pass1BodyBytes g marks root k ≤ pass1BodyBytes g marks root (k + 1) := by
          by_cases hm : marks.getD (g.A + 1 + k) false = true
          · cases hd : detectIte g k (by c0_grind) with
            | none =>
              have ⟨_, _, _, h⟩ := pass1_succ_true_and g marks root (by c0_grind) hm hd; c0_grind
            | some ctf =>
              rcases ctf with ⟨c, t, f⟩
              have ⟨_, _, _, h⟩ := pass1_succ_true_ite g marks root (by c0_grind) hm hd; c0_grind
          · have ⟨_, _, _, h⟩ := pass1_succ_false g marks root (by c0_grind)
              (Bool.eq_false_iff.mpr hm); c0_grind
        exact Nat.le_trans (ih hlt (by c0_grind)) hs
      · simp [show a = k + 1 by c0_grind]
  have hm := hb hle hk2; unfold pass1BodyBytes at hm; c0_grind

public theorem pass1_end_eq (g : Aig) (marks : Array Bool) (root : BitVec 32)
    (hroot : root ≠ 0#32) :
    let cnf := tseitin g marks (UInt32.ofBitVec root)
    pass1Mv g marks root g.nodes.size = cnfMaxVar cnf ∧
      pass1Nc g marks g.nodes.size = cnf.clauses.size ∧
      8 + (natToBytes (pass1Mv g marks root g.nodes.size)).length +
          (natToBytes (pass1Nc g marks g.nodes.size)).length +
          pass1BodyBytes g marks root g.nodes.size = (encodeDimacs cnf).length ∧
      encodeDimacs cnf = dimacsHeaderPrefix ++ natToBytes (cnfMaxVar cnf) ++ [asciiSpace] ++
        natToBytes cnf.clauses.size ++ [asciiNewline] ++ pass1Bytes g marks g.nodes.size ++
        encodeDimacsClause
          (Std.Internal.Sat.CNF.Clause.ofLiterals [litToDimacs (UInt32.ofBitVec root)]) := by
  dsimp only
  have hne : (UInt32.ofBitVec root == 0) = false :=
    beq_eq_false_iff_ne.mpr fun hz => hroot (congrArg UInt32.toBitVec hz)
  have hclauses : (tseitin g marks (UInt32.ofBitVec root)).clauses.toList =
      tseitinClauses g marks ++
        [Std.Internal.Sat.CNF.Clause.ofLiterals [litToDimacs (UInt32.ofBitVec root)]] := by
    simp only [tseitin, hne, Bool.false_eq_true, ↓reduceIte, Std.Internal.Sat.CNF.add,
      Array.toList_push,
      clauses_foldl_add, Std.Internal.Sat.CNF.empty, List.nil_append]
  have hmv : pass1Mv g marks root g.nodes.size =
      cnfMaxVar (tseitin g marks (UInt32.ofBitVec root)) := by
    rw [cnfMaxVar_eq_foldl, hclauses, List.foldl_append, foldl_clauseMaxVar_init]
    simp only [List.foldl_cons, List.foldl_nil, clauseMaxVar,
      Std.Internal.Sat.CNF.Clause.literals_ofLiterals, Nat.zero_max]
    unfold pass1Mv; change List.foldl clauseMaxVar _ (tseitinClauses g marks) = _
    rw [foldl_clauseMaxVar_init]
    have hl1 : (litToDimacs (UInt32.ofBitVec root)).1 = (root >>> 1).toNat + 1 := rfl
    rw [hl1]; c0_grind
  have hnc : pass1Nc g marks g.nodes.size =
      (tseitin g marks (UInt32.ofBitVec root)).clauses.size := by
    rw [← Array.length_toList (xs := (tseitin g marks (UInt32.ofBitVec root)).clauses),
      hclauses, List.length_append, List.length_singleton, Nat.add_comm]; rfl
  have henc : encodeDimacs (tseitin g marks (UInt32.ofBitVec root)) =
      dimacsHeaderPrefix ++ natToBytes (cnfMaxVar (tseitin g marks (UInt32.ofBitVec root))) ++
        [asciiSpace] ++ natToBytes (tseitin g marks (UInt32.ofBitVec root)).clauses.size ++
        [asciiNewline] ++ pass1Bytes g marks g.nodes.size ++
        encodeDimacsClause
          (Std.Internal.Sat.CNF.Clause.ofLiterals [litToDimacs (UInt32.ofBitVec root)]) := by
    unfold encodeDimacs pass1Bytes
    change _ = _ ++ _ ++ _ ++ _ ++ _ ++ (tseitinClauses g marks).flatMap encodeDimacsClause ++ _
    rw [hclauses, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [List.append_assoc]
  refine ⟨hmv, hnc, ?_, henc⟩
  rw [henc, hmv, hnc]; unfold pass1BodyBytes; simp [dimacsHeaderPrefix, List.length_append]; omega

private theorem pass1BodyBytes_lt_pow64 {g : Aig} {marks : Array Bool} {root : BitVec 32}
    (hbd : g.A + 1 + g.nodes.size < bvDimacsBound) {k : Nat} :
    pass1BodyBytes g marks root k ≤ 14 + 40 * pass1Nc g marks k := by
  induction k with
  | zero => have hz := pass1_zero g marks root; have := encodeDimacsLit_length_le_bv root; c0_grind
  | succ k ih =>
    by_cases hlt : k < g.nodes.size
    · by_cases hm : marks.getD (g.A + 1 + k) false = true
      · cases hd : detectIte g k hlt with
        | none =>
          have ⟨_, hnc, _, hbb⟩ := pass1_succ_true_and g marks root hlt hm hd
          have h0 := natToBytes_length_le_10
            (by unfold bvDimacsBound at hbd; c0_grind : g.A + 1 + k + 1 < 2 ^ 32)
          have h1 := encodeDimacsLit_length_le_bv (g.nodes[k]'hlt).1.toBitVec
          have h2 := encodeDimacsLit_length_le_bv (g.nodes[k]'hlt).2.toBitVec
          have h3 := encodeDimacsLit_length_le_bv ((g.nodes[k]'hlt).1.toBitVec ^^^ 1#32)
          have h4 := encodeDimacsLit_length_le_bv ((g.nodes[k]'hlt).2.toBitVec ^^^ 1#32)
          simp only [UInt32.ofBitVec_toBitVec] at h1 h2; c0_grind
        | some ctf =>
          rcases ctf with ⟨c, t, f⟩
          have ⟨_, hnc, _, hbb⟩ := pass1_succ_true_ite g marks root hlt hm hd
          have h0 := natToBytes_length_le_10
            (by unfold bvDimacsBound at hbd; c0_grind : g.A + 1 + k + 1 < 2 ^ 32)
          have hu32_lt : ∀ u : UInt32, (u >>> 1).toNat + 1 < 2 ^ 32 := fun u => by
            change (u.toBitVec >>> (1 : Nat)).toNat + 1 < 2 ^ 32
            rw [bv32_ushr1_eq_div2]; have := u.toBitVec.isLt; c0_grind
          have hc := natToBytes_length_le_10 (hu32_lt c)
          have ht := natToBytes_length_le_10 (hu32_lt t)
          have hf := natToBytes_length_le_10 (hu32_lt f)
          c0_grind
      · have ⟨_, hnc, _, hbb⟩ := pass1_succ_false g marks root hlt (Bool.eq_false_iff.mpr hm); omega
    · have hp : prefixClauses g marks (k + 1) = prefixClauses g marks k := by
        unfold prefixClauses; rw [List.range_succ, List.flatMap_append]; simp [hlt]
      simp only [pass1BodyBytes, pass1Nc, pass1Bytes, hp] at ih ⊢; exact ih

/-! ## 3. Shared Byte / Region / COI Memory Helpers -/

public theorem int_toBytes1_bv8 (v : BitVec 8) :
    Int.toBytes 1 v.toInt = [UInt8.ofBitVec v] := by
  rw [← Int.toBytes_emod, Int.take, BitVec.toInt_emod_two_pow]
  exact toBytes_u8 (UInt8.ofBitVec v)

@[scoped framecalc ←] public theorem bytes_append_fc (a : BitVec 64) (xs ys : List UInt8)
    (hfit : FC.Later (xs.length + ys.length ≤ 2 ^ 64)) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) m) :
    bytes a (xs ++ ys) m :=
  FC.bytes_append_imp a xs ys hfit m h

@[scoped framecalc ←] public theorem bytes_cons2_fc (a : BitVec 64) (x y : UInt8)
    (xs : List UInt8) (hfit : FC.Later (1 + (y :: xs).length ≤ 2 ^ 64)) (m : Mem 64)
    (h : (bytes a [x] ⋆ bytes (a + BitVec.ofNat 64 1) (y :: xs)) m) :
    bytes a (x :: y :: xs) m :=
  FC.bytes_append_imp a [x] (y :: xs) hfit m h

public theorem bvCoiMemDataAt_to_hdrRegion
    {hp dataBase aigPtr marksPtr : BitVec 64} {dataAvail : Nat}
    {hdr : BVHdrState} {aigUsed : List (BitVec 64)} {marks : List UInt8} {m : Mem 64}
    (hfit : dataBase.toNat + dataAvail < 2 ^ 64)
    (haig : dataBase.toNat ≤ aigPtr.toNat)
    (hmptr : marksPtr = aigPtr + BitVec.ofNat 64 (8 * aigUsed.length))
    (hmarks_ub : marksPtr.toNat + marks.length ≤ dataBase.toNat + dataAvail)
    (haig_ub : aigPtr.toNat + 8 * aigUsed.length ≤ dataBase.toNat + dataAvail)
    (hm : bvCoiMemDataAt hp dataBase aigPtr marksPtr dataAvail hdr aigUsed marks m) :
    (bvHdrMem hp hdr ⋆ region dataBase dataAvail) m := by
  have hmptr_nat : marksPtr.toNat = aigPtr.toNat + 8 * aigUsed.length := by
    rw [hmptr]; exact bv64_add_ofNat_toNat (by c0_grind)
  have hdm : dataBase.toNat ≤ marksPtr.toNat := hmptr_nat ▸ Nat.le_trans haig (Nat.le_add_right _ _)
  have haig_eq : dataBase + BitVec.ofNat 64 (aigPtr.toNat - dataBase.toNat) = aigPtr := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_add_ofNat_toNat (by rw [Nat.add_sub_of_le haig]; exact aigPtr.isLt),
      Nat.add_sub_of_le haig]
  have hm_eq : dataBase + BitVec.ofNat 64 (marksPtr.toNat - dataBase.toNat) = marksPtr := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_add_ofNat_toNat (by rw [Nat.add_sub_of_le hdm]; exact marksPtr.isLt),
      Nat.add_sub_of_le hdm]
  have haig8 : 8 * aigUsed.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) haig_ub) hfit)
  have h1 : (bvHdrMem hp hdr ⋆ region dataBase (aigPtr.toNat - dataBase.toNat) ⋆
      region aigPtr (8 * aigUsed.length) ⋆ region marksPtr marks.length ⋆
      region (marksPtr + BitVec.ofNat 64 marks.length)
        (dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length))) m := by
    unfold bvCoiMemDataAt at hm
    have ha := sep_mono (fun _ h => array64_to_region (xs := aigUsed) haig8 h) (by fperm hm)
    exact by fperm (sep_mono (fun _ h => bytes_to_region h) (by fperm ha))
  have hme1 : aigPtr.toNat - dataBase.toNat + 8 * aigUsed.length =
      marksPtr.toNat - dataBase.toNat := by rw [hmptr_nat, ← Nat.sub_add_comm haig]
  have hme2 : marks.length + (dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length)) =
      dataBase.toNat + dataAvail - marksPtr.toNat := by
    rw [Nat.sub_add_eq, Nat.add_sub_of_le (Nat.le_sub_of_add_le' hmarks_ub)]
  have hme3 : marksPtr.toNat - dataBase.toNat + (dataBase.toNat + dataAvail - marksPtr.toNat) =
      dataAvail := by
    have hml : marksPtr.toNat ≤ dataBase.toNat + dataAvail :=
      Nat.le_trans (Nat.le_add_right _ _) hmarks_ub
    rw [← Nat.add_sub_assoc hml, ← Nat.add_assoc, Nat.sub_add_cancel hdm, Nat.add_sub_cancel_left]
  have hle64 : dataAvail ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  have h2 : (region dataBase (marksPtr.toNat - dataBase.toNat) ⋆
      (region marksPtr (dataBase.toNat + dataAvail - marksPtr.toNat) ⋆ bvHdrMem hp hdr)) m := by
    rw [← hme1, region_split (hme1.symm ▸ Nat.le_trans (Nat.le_add_right _ _) (hme3.symm ▸ hle64)),
      haig_eq, ← hme2,
      region_split (hme2.symm ▸ Nat.le_trans (Nat.le_add_left _ _) (hme3.symm ▸ hle64))]
    fperm h1
  have h3 : (region dataBase dataAvail ⋆ bvHdrMem hp hdr) m := by
    rw [← hme3, region_split (hme3.symm ▸ hle64), hm_eq]; fperm h2
  fperm h3

public theorem bvCoiMemDataAt_to_dimacsSep
    {hp dataBase aigPtr marksPtr dimacsStart : BitVec 64}
    {dataAvail : Nat} {hdr' : BVHdrState} {aigUsed : List (BitVec 64)} {marks dbs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : dataBase.toNat + dataAvail < 2 ^ 64) (haig_ge : dataBase.toNat ≤ aigPtr.toNat)
    (hmptr : marksPtr = aigPtr + BitVec.ofNat 64 (8 * aigUsed.length))
    (haig_end : aigPtr.toNat + 8 * aigUsed.length ≤ dataBase.toNat + dataAvail)
    (hm_ge : marksPtr.toNat + marks.length ≤ dimacsStart.toNat)
    (hd_end : dimacsStart.toNat + dbs.length = dataBase.toNat + dataAvail)
    (hm : (bvHdrMem hp hdr' ⋆
      region dataBase (aigPtr.toNat - dataBase.toNat) ⋆
      array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
      region (marksPtr + BitVec.ofNat 64 marks.length)
        (dimacsStart.toNat - (marksPtr.toNat + marks.length)) ⋆
      bytes dimacsStart dbs ⋆ R) m) :
    (bvHdrMem hp hdr' ⋆
      region dataBase (dimacsStart.toNat - dataBase.toNat) ⋆
      bytes dimacsStart dbs ⋆ R) m := by
  have hmptr_nat : marksPtr.toNat = aigPtr.toNat + 8 * aigUsed.length := by
    rw [hmptr]; exact bv64_add_ofNat_toNat (Nat.lt_of_le_of_lt haig_end hfit)
  have hdd : dataBase.toNat ≤ dimacsStart.toNat :=
    Nat.le_trans (Nat.le_trans haig_ge (hmptr_nat ▸ Nat.le_add_right _ _))
      (Nat.le_trans (Nat.le_add_right _ _) hm_ge)
  have hsub_eq : dataBase.toNat + (dimacsStart.toNat - dataBase.toNat) = dimacsStart.toNat :=
    Nat.add_sub_of_le hdd
  have hm0 : (bvCoiMemDataAt hp dataBase aigPtr marksPtr (dimacsStart.toNat - dataBase.toNat)
      hdr' aigUsed marks ⋆ (bytes dimacsStart dbs ⋆ R)) m := by
    unfold bvCoiMemDataAt; rw [hsub_eq]; fperm hm
  have hm1 : ((bvHdrMem hp hdr' ⋆ region dataBase (dimacsStart.toNat - dataBase.toNat)) ⋆
      (bytes dimacsStart dbs ⋆ R)) m :=
    sep_mono (fun _ h => bvCoiMemDataAt_to_hdrRegion
      (hsub_eq.symm ▸ Nat.lt_of_le_of_lt (hd_end ▸ Nat.le_add_right _ _) hfit)
      haig_ge hmptr (hsub_eq.symm ▸ hm_ge)
      (hsub_eq.symm ▸ Nat.le_trans (hmptr_nat ▸ Nat.le_add_right _ _) hm_ge) h) hm0
  fperm hm1

/-! ## 4. Shared Inline `detectIteExpr` AST & WP Lemma -/

/-- Shared PHOAS AST for inline `detectIte` used in `bv_coi_mark` and `bv_dimacs_write`. -/
@[expose] public def detectIteExpr {V L} {rs : List Ty} (aigPtr : V i64) (A lhs rhs : V i32)
    (cont : Tup V [i32, i32, i32, i32] → Expr V L rs) : Expr V L rs :=
  Expr.group (sig := [[i32, i32, i32, i32]])
    (fun _ => Blocks.cons cont Blocks.nil) fun Js =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var lhs, Arg.var rhs, ())⟩ fun p1 =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var p1.1, Arg.imm 1#32, ())⟩ fun p2 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var p2.1, Arg.imm 0#32, ())⟩ fun p3 =>
  Expr.jnz (Arg.var p3.1)
    (Expr.let_ ⟨OpCode.lshr i32, (Arg.var lhs, Arg.imm 1#32, ())⟩ fun ln =>
    Expr.let_ ⟨OpCode.lshr i32, (Arg.var rhs, Arg.imm 1#32, ())⟩ fun rn =>
    Expr.group (sig := [[i32, i32, i32, i32]])
      (fun _ => Blocks.cons (fun p =>
        Expr.jump Js.1 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1, ()))
        Blocks.nil) fun Js1 =>
    Expr.let_ ⟨OpCode.cmp CmpOp.ugt i32 Ty.bool rfl, (Arg.var ln.1, Arg.var A, ())⟩ fun c1 =>
    Expr.jnz (Arg.var c1.1)
      (Expr.let_ ⟨OpCode.cmp CmpOp.ugt i32 Ty.bool rfl, (Arg.var rn.1, Arg.var A, ())⟩ fun c2 =>
      Expr.jnz (Arg.var c2.1)
        (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ln.1, ())⟩ fun ln64 =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var ln64.1, Arg.imm 8#64, ())⟩ fun loff =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var aigPtr, Arg.var loff.1, ())⟩ fun lptr =>
        Expr.load i64 (Arg.var lptr.1) fun lp =>
        Expr.let_ ⟨OpCode.zext 32 64, (Arg.var rn.1, ())⟩ fun rn64 =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var rn64.1, Arg.imm 8#64, ())⟩ fun roff =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var aigPtr, Arg.var roff.1, ())⟩ fun rptr =>
        Expr.load i64 (Arg.var rptr.1) fun rp =>
        Expr.let_ ⟨OpCode.and i64, (Arg.var lp, Arg.imm 4294967295#64, ())⟩ fun l0a =>
        Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var l0a.1, ())⟩ fun l0 =>
        Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 32#32, ())⟩ fun s1 =>
        Expr.let_ ⟨OpCode.lshr i64, (Arg.var lp, Arg.var s1.1, ())⟩ fun l1a =>
        Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var l1a.1, ())⟩ fun l1 =>
        Expr.let_ ⟨OpCode.and i64, (Arg.var rp, Arg.imm 4294967295#64, ())⟩ fun r0a =>
        Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var r0a.1, ())⟩ fun r0 =>
        Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 32#32, ())⟩ fun s2 =>
        Expr.let_ ⟨OpCode.lshr i64, (Arg.var rp, Arg.var s2.1, ())⟩ fun r1a =>
        Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var r1a.1, ())⟩ fun r1 =>
        Expr.group (sig := [[i32, i32, i32, i32]])
          (fun _ => Blocks.cons (fun p =>
            Expr.jump Js1.1 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1, ()))
            Blocks.nil) fun Js2 =>
        Expr.let_ ⟨OpCode.xor i32, (Arg.var r0.1, Arg.imm 1#32, ())⟩ fun nr0 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
          (Arg.var l0.1, Arg.var nr0.1, ())⟩ fun m1 =>
        Expr.jnz (Arg.var m1.1)
          (Expr.let_ ⟨OpCode.xor i32, (Arg.var l1.1, Arg.imm 1#32, ())⟩ fun nl1 =>
          Expr.let_ ⟨OpCode.xor i32, (Arg.var r1.1, Arg.imm 1#32, ())⟩ fun nr1 =>
          Expr.jump Js2.1 (Arg.imm 1#32, Arg.var l0.1, Arg.var nl1.1, Arg.var nr1.1, ()))
          (Expr.group (sig := [[i32, i32, i32, i32]])
            (fun _ => Blocks.cons (fun p =>
              Expr.jump Js2.1
                (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1, ()))
              Blocks.nil) fun Js3 =>
          Expr.let_ ⟨OpCode.xor i32, (Arg.var r1.1, Arg.imm 1#32, ())⟩ fun nr1 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
            (Arg.var l0.1, Arg.var nr1.1, ())⟩ fun m2 =>
          Expr.jnz (Arg.var m2.1)
            (Expr.let_ ⟨OpCode.xor i32, (Arg.var l1.1, Arg.imm 1#32, ())⟩ fun nl1 =>
            Expr.let_ ⟨OpCode.xor i32, (Arg.var r0.1, Arg.imm 1#32, ())⟩ fun nr0 =>
            Expr.jump Js3.1 (Arg.imm 1#32, Arg.var l0.1, Arg.var nl1.1, Arg.var nr0.1, ()))
            (Expr.group (sig := [[i32, i32, i32, i32]])
              (fun _ => Blocks.cons (fun p =>
                Expr.jump Js3.1
                  (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1, ()))
                Blocks.nil) fun Js4 =>
            Expr.let_ ⟨OpCode.xor i32, (Arg.var r0.1, Arg.imm 1#32, ())⟩ fun nr0 =>
            Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
              (Arg.var l1.1, Arg.var nr0.1, ())⟩ fun m3 =>
            Expr.jnz (Arg.var m3.1)
              (Expr.let_ ⟨OpCode.xor i32, (Arg.var l0.1, Arg.imm 1#32, ())⟩ fun nl0 =>
              Expr.let_ ⟨OpCode.xor i32, (Arg.var r1.1, Arg.imm 1#32, ())⟩ fun nr1 =>
              Expr.jump Js4.1 (Arg.imm 1#32, Arg.var l1.1, Arg.var nl0.1, Arg.var nr1.1, ()))
              (Expr.group (sig := [[i32, i32, i32, i32]])
                (fun _ => Blocks.cons (fun p =>
                  Expr.jump Js4.1
                    (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1, ()))
                  Blocks.nil) fun Js5 =>
              Expr.let_ ⟨OpCode.xor i32, (Arg.var r1.1, Arg.imm 1#32, ())⟩ fun nr1 =>
              Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                (Arg.var l1.1, Arg.var nr1.1, ())⟩ fun m4 =>
              Expr.jnz (Arg.var m4.1)
                (Expr.let_ ⟨OpCode.xor i32, (Arg.var l0.1, Arg.imm 1#32, ())⟩ fun nl0 =>
                Expr.let_ ⟨OpCode.xor i32, (Arg.var r0.1, Arg.imm 1#32, ())⟩ fun nr0 =>
                Expr.jump Js5.1 (Arg.imm 1#32, Arg.var l1.1, Arg.var nl0.1, Arg.var nr0.1, ()))
                (Expr.jump Js5.1
                  (Arg.imm 0#32, Arg.imm 0#32, Arg.imm 0#32, Arg.imm 0#32, ()))))))
        (Expr.jump Js1.1 (Arg.imm 0#32, Arg.imm 0#32, Arg.imm 0#32, Arg.imm 0#32, ())))
      (Expr.jump Js1.1 (Arg.imm 0#32, Arg.imm 0#32, Arg.imm 0#32, Arg.imm 0#32, ())))
    (Expr.jump Js.1 (Arg.imm 0#32, Arg.imm 0#32, Arg.imm 0#32, Arg.imm 0#32, ()))

/-- Reusable WP proof for `detectIteExpr` matching `Ref.Tseitin.detectIte`. -/
public theorem wp_detectIteExpr {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost)
    (aigPtr : Val i64) (A : Val i32) (g : Aig) (aigUsed : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64) (k : Nat) (hk : k < g.nodes.size)
    (hA : A.toNat = g.A) (hwf : g.Wf) (haig_w : AigWordsMatch g aigUsed)
    (haig_l : aigUsed.length = g.A + 1 + g.nodes.size)
    (hm : (array64 aigPtr aigUsed ⋆ R) m)
    (cont : Tup Val [i32, i32, i32, i32] → Expr Val Cont rs)
    (hSome : ∀ c t f, detectIte g k hk = some (c, t, f) →
      wp Γ Q X (cont (1#32, c.toBitVec, t.toBitVec, f.toBitVec, ())) m)
    (hNone : detectIte g k hk = none →
      wp Γ Q X (cont (0#32, 0#32, 0#32, 0#32, ())) m) :
    wp Γ Q X (detectIteExpr aigPtr A (g.nodes[k]'hk).1.toBitVec (g.nodes[k]'hk).2.toBitVec cont)
      m := by
  let P : Val i32 × Val i32 × Val i32 × Val i32 → Prop := fun st =>
    match detectIte g k hk with
    | some (c, t, f) => st = (1#32, c.toBitVec, t.toBitVec, f.toBitVec)
    | none => st = (0#32, 0#32, 0#32, 0#32)
  have hP_cont : ∀ st, P st → wp Γ Q X (cont (st.1, st.2.1, st.2.2.1, st.2.2.2, ())) m := by
    intro st hst; dsimp only [P] at hst
    cases hd : detectIte g k hk with
    | none => rw [hd] at hst; subst hst; exact hNone hd
    | some ctf => rcases ctf with ⟨c, t, f⟩; rw [hd] at hst; subst hst; exact hSome c t f hd
  have h1ne : ∀ x y : UInt32,
      (x.toBitVec &&& y.toBitVec &&& 1#32 ≠ 0#32) ↔ ((x &&& y &&& 1) != 0) = true := by
    intro x y; simp only [bne_iff_ne]
    exact ⟨fun h hz => h (congrArg UInt32.toBitVec hz),
      fun h hz => h (UInt32.eq_of_toBitVec_eq hz)⟩
  have heq_xor : ∀ x y : UInt32,
      (x.toBitVec = y.toBitVec ^^^ 1#32) ↔ (x == (y ^^^ 1)) = true := by
    intro x y; simp only [beq_iff_eq]
    exact ⟨fun h => UInt32.eq_of_toBitVec_eq h, fun h => congrArg UInt32.toBitVec h⟩
  have hshr1_eq : ∀ x : UInt32, (x.toBitVec >>> (1 : Nat)).toNat = (x >>> 1).toNat := fun _ => rfl
  have hshr1_div : ∀ x : UInt32, x.toBitVec.toNat / 2 = (x >>> 1).toNat := by
    intro x; change x.toBitVec.toNat / 2 ^ 1 = (x.toBitVec >>> (1 : Nat)).toNat
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have ⟨hln_lt_g, hrn_lt_g⟩ := hwf k hk
  have hln_aw : ((g.nodes[k]'hk).1.toBitVec >>> (1 : Nat)).toNat < aigUsed.length := by
    rw [hshr1_eq]; c0_grind
  have hrn_aw : ((g.nodes[k]'hk).2.toBitVec >>> (1 : Nat)).toNat < aigUsed.length := by
    rw [hshr1_eq]; c0_grind
  have hln_aw64 :
      (BitVec.setWidth 64 ((g.nodes[k]'hk).1.toBitVec >>> 1#32)).toNat < aigUsed.length := by
    rw [bv32_setWidth64_toNat]; exact hln_aw
  have hrn_aw64 :
      (BitVec.setWidth 64 ((g.nodes[k]'hk).2.toBitVec >>> 1#32)).toNat < aigUsed.length := by
    rw [bv32_setWidth64_toNat]; exact hrn_aw
  have hln_div : (g.nodes[k]'hk).1.toNat / 2 < aigUsed.length := by
    rw [show (g.nodes[k]'hk).1.toNat = (g.nodes[k]'hk).1.toBitVec.toNat from rfl, hshr1_div]
    exact hln_aw
  have hrn_div : (g.nodes[k]'hk).2.toNat / 2 < aigUsed.length := by
    rw [show (g.nodes[k]'hk).2.toNat = (g.nodes[k]'hk).2.toBitVec.toNat from rfl, hshr1_div]
    exact hrn_aw
  have _ : (g.nodes[k]'hk).1.toBitVec.toNat / 2 < aigUsed.length := hln_div
  have _ : (g.nodes[k]'hk).2.toBitVec.toNat / 2 < aigUsed.length := hrn_div
  unfold detectIteExpr
  refine wp_join_state_pure (ts := [i32, i32, i32, i32])
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ())) P
    (fun _ st h => by dsimp only [Blocks.get_here]; exact hP_cont st h) fun _ hJ0 => ?_
  sym =>
    fsteps_nogrp
    · fstep
      fsteps_nogrp
      · ftactic =>
          have hneg : (((g.nodes[k]'hk).1 &&& (g.nodes[k]'hk).2 &&& 1) != 0) = true :=
            (h1ne _ _).mp (by c0_grind)
          have hln_gt : g.A < ((g.nodes[k]'hk).1 >>> 1).toNat := by
            rw [← hA, ← hshr1_div]; assumption
          have hrn_gt : g.A < ((g.nodes[k]'hk).2 >>> 1).toNat := by
            rw [← hA, ← hshr1_div]; assumption
          have hln_sub : ((g.nodes[k]'hk).1 >>> 1).toNat - (g.A + 1) < g.nodes.size := by c0_grind
          have hrn_sub : ((g.nodes[k]'hk).2 >>> 1).toNat - (g.A + 1) < g.nodes.size := by c0_grind
          let l0 := (g.nodes[((g.nodes[k]'hk).1 >>> 1).toNat - (g.A + 1)]'hln_sub).1
          let l1 := (g.nodes[((g.nodes[k]'hk).1 >>> 1).toNat - (g.A + 1)]'hln_sub).2
          let r0 := (g.nodes[((g.nodes[k]'hk).2 >>> 1).toNat - (g.A + 1)]'hrn_sub).1
          let r1 := (g.nodes[((g.nodes[k]'hk).2 >>> 1).toNat - (g.A + 1)]'hrn_sub).2
          have hlp_get : aigUsed[(g.nodes[k]'hk).1.toNat / 2]'hln_div =
              packAigGate l0 l1 := by
            have hidx : g.A + 1 + (((g.nodes[k]'hk).1 >>> 1).toNat - (g.A + 1)) =
                (g.nodes[k]'hk).1.toNat / 2 := by
              rw [show (g.nodes[k]'hk).1.toNat = (g.nodes[k]'hk).1.toBitVec.toNat from rfl,
                hshr1_div]; c0_grind
            simpa only [hidx] using haig_w.gate_eq _ hln_sub
          have hrp_get : aigUsed[(g.nodes[k]'hk).2.toNat / 2]'hrn_div =
              packAigGate r0 r1 := by
            have hidx : g.A + 1 + (((g.nodes[k]'hk).2 >>> 1).toNat - (g.A + 1)) =
                (g.nodes[k]'hk).2.toNat / 2 := by
              rw [show (g.nodes[k]'hk).2.toNat = (g.nodes[k]'hk).2.toBitVec.toNat from rfl,
                hshr1_div]; c0_grind
            simpa only [hidx] using haig_w.gate_eq _ hrn_sub
          have hdet_eq : detectIte g k hk =
              if l0 == (r0 ^^^ 1) then some (l0, l1 ^^^ 1, r1 ^^^ 1)
              else if l0 == (r1 ^^^ 1) then some (l0, l1 ^^^ 1, r0 ^^^ 1)
              else if l1 == (r0 ^^^ 1) then some (l1, l0 ^^^ 1, r1 ^^^ 1)
              else if l1 == (r1 ^^^ 1) then some (l1, l0 ^^^ 1, r0 ^^^ 1)
              else none := by
            unfold detectIte; dsimp only
            simp only [hneg, ↓reduceIte, hln_gt, hln_sub, hrn_gt, hrn_sub, and_self, ↓reduceDIte]
            dsimp +zetaDelta only [l0, l1, r0, r1]
          simp only [hlp_get, hrp_get, packAigGate_lo, packAigGate_hi]
        fsteps
        · ftactic =>
            have hm1 := (heq_xor l0 r0).mp (by assumption)
            exact hJ0 _ (by
              dsimp only [P]; rw [hdet_eq]; simp only [hm1, ↓reduceIte]; rfl)
        · ftactic =>
            have hm1 := Bool.eq_false_iff.mpr fun h =>
              absurd ((heq_xor l0 r0).mpr h) (by assumption)
            have hm2 := (heq_xor l0 r1).mp (by assumption)
            exact hJ0 _ (by
              dsimp only [P]; rw [hdet_eq]
              simp only [hm1, Bool.false_eq_true, ↓reduceIte, hm2]; rfl)
        · ftactic =>
            have hm1 := Bool.eq_false_iff.mpr fun h =>
              absurd ((heq_xor l0 r0).mpr h) (by assumption)
            have hm2 := Bool.eq_false_iff.mpr fun h =>
              absurd ((heq_xor l0 r1).mpr h) (by assumption)
            have hm3 := (heq_xor l1 r0).mp (by assumption)
            exact hJ0 _ (by
              dsimp only [P]; rw [hdet_eq]
              simp only [hm1, hm2, Bool.false_eq_true, ↓reduceIte, hm3]; rfl)
        · ftactic =>
            have hm1 := Bool.eq_false_iff.mpr fun h =>
              absurd ((heq_xor l0 r0).mpr h) (by assumption)
            have hm2 := Bool.eq_false_iff.mpr fun h =>
              absurd ((heq_xor l0 r1).mpr h) (by assumption)
            have hm3 := Bool.eq_false_iff.mpr fun h =>
              absurd ((heq_xor l1 r0).mpr h) (by assumption)
            have hm4 := (heq_xor l1 r1).mp (by assumption)
            exact hJ0 _ (by
              dsimp only [P]; rw [hdet_eq]
              simp only [hm1, hm2, hm3, Bool.false_eq_true, ↓reduceIte, hm4]; rfl)
        · ftactic =>
            have hm1 := Bool.eq_false_iff.mpr fun h =>
              absurd ((heq_xor l0 r0).mpr h) (by assumption)
            have hm2 := Bool.eq_false_iff.mpr fun h =>
              absurd ((heq_xor l0 r1).mpr h) (by assumption)
            have hm3 := Bool.eq_false_iff.mpr fun h =>
              absurd ((heq_xor l1 r0).mpr h) (by assumption)
            have hm4 := Bool.eq_false_iff.mpr fun h =>
              absurd ((heq_xor l1 r1).mpr h) (by assumption)
            exact hJ0 (0#32, 0#32, 0#32, 0#32) (by
              dsimp only [P]; rw [hdet_eq]
              simp only [hm1, hm2, hm3, hm4, Bool.false_eq_true, ↓reduceIte])
      · ftactic =>
          have hneg : (((g.nodes[k]'hk).1 &&& (g.nodes[k]'hk).2 &&& 1) != 0) = true :=
            (h1ne _ _).mp (by c0_grind)
          have hln_gt : g.A < ((g.nodes[k]'hk).1 >>> 1).toNat := by
            rw [← hA, ← hshr1_div]; assumption
          have hrn_le : ¬ g.A < ((g.nodes[k]'hk).2 >>> 1).toNat := by
            rw [← hA, ← hshr1_eq]; exact hc
          have hln_sub : ((g.nodes[k]'hk).1 >>> 1).toNat - (g.A + 1) < g.nodes.size := by c0_grind
          have hd_none : detectIte g k hk = none := by
            unfold detectIte; dsimp only
            simp only [hneg, ↓reduceIte, hln_gt, hln_sub, and_self, ↓reduceDIte, hrn_le, false_and]
          exact hJ0 _ (by dsimp only [P]; rw [hd_none])
      · ftactic =>
          have hneg : (((g.nodes[k]'hk).1 &&& (g.nodes[k]'hk).2 &&& 1) != 0) = true :=
            (h1ne _ _).mp (by c0_grind)
          have hln_le : ¬ g.A < ((g.nodes[k]'hk).1 >>> 1).toNat := by
            rw [← hA, ← hshr1_eq]; exact hc
          have hd_none : detectIte g k hk = none := by
            unfold detectIte; dsimp only
            simp only [hneg, ↓reduceIte, hln_le, false_and, ↓reduceDIte]
          exact hJ0 _ (by dsimp only [P]; rw [hd_none])
    · ftactic =>
        have hneg : (((g.nodes[k]'hk).1 &&& (g.nodes[k]'hk).2 &&& 1) != 0) = false :=
          Bool.eq_false_iff.mpr fun h => absurd ((h1ne _ _).mpr h) (by c0_grind)
        have hd_none : detectIte g k hk = none := by
          unfold detectIte; dsimp only; simp only [hneg, Bool.false_eq_true, ↓reduceIte]
        exact hJ0 _ (by dsimp only [P]; rw [hd_none])

/-! ## 5. Shared Pure Dimacs-Write Arithmetic & Pass-1/Pass-2 Lemmas -/

private theorem u32_xor1_lsr1_toNat (x : UInt32) :
    ((x ^^^ 1) >>> 1).toNat = (x >>> 1).toNat :=
  congrArg BitVec.toNat (by c0_bv_bit_grind : (x.toBitVec ^^^ 1#32) >>> 1 = x.toBitVec >>> 1)

public theorem detectIte_children_lt {g : Aig} (hwf : g.Wf) {k : Nat} (hk : k < g.nodes.size)
    {c t f : UInt32} (hd : detectIte g k hk = some (c, t, f)) :
    (c >>> 1).toNat < g.A + 1 + k ∧ (t >>> 1).toNat < g.A + 1 + k ∧
      (f >>> 1).toNat < g.A + 1 + k := by
  have hgk := hwf k hk
  simp only [detectIte] at hd
  by_cases h0 : (g.nodes[k].1 &&& g.nodes[k].2 &&& 1 != 0) = true
  · simp only [h0, ↓reduceIte] at hd
    by_cases h1 :
        g.A < (g.nodes[k].1 >>> 1).toNat ∧ (g.nodes[k].1 >>> 1).toNat - (g.A + 1) < g.nodes.size
    · simp only [h1] at hd
      by_cases h2 :
          g.A < (g.nodes[k].2 >>> 1).toNat ∧ (g.nodes[k].2 >>> 1).toNat - (g.A + 1) < g.nodes.size
      · simp only [h2] at hd
        have ⟨hc1l, hc1r⟩ := hwf _ h1.2
        have ⟨hc2l, hc2r⟩ := hwf _ h2.2
        by_cases c1 : (g.nodes[(g.nodes[k].1 >>> 1).toNat - (g.A + 1)].1 ==
            g.nodes[(g.nodes[k].2 >>> 1).toNat - (g.A + 1)].1 ^^^ 1) = true
        · simp only [c1, ↓reduceIte] at hd; rcases hd with ⟨rfl, rfl, rfl⟩
          simp only [u32_xor1_lsr1_toNat]; exact ⟨by c0_grind, by c0_grind, by c0_grind⟩
        · by_cases c2 : (g.nodes[(g.nodes[k].1 >>> 1).toNat - (g.A + 1)].1 ==
              g.nodes[(g.nodes[k].2 >>> 1).toNat - (g.A + 1)].2 ^^^ 1) = true
          · simp only [c1, Bool.false_eq_true, ↓reduceIte, c2] at hd; rcases hd with ⟨rfl, rfl, rfl⟩
            simp only [u32_xor1_lsr1_toNat]; exact ⟨by c0_grind, by c0_grind, by c0_grind⟩
          · by_cases c3 : (g.nodes[(g.nodes[k].1 >>> 1).toNat - (g.A + 1)].2 ==
                g.nodes[(g.nodes[k].2 >>> 1).toNat - (g.A + 1)].1 ^^^ 1) = true
            · simp only [c1, Bool.false_eq_true, ↓reduceIte, c2, c3] at hd
              rcases hd with ⟨rfl, rfl, rfl⟩
              simp only [u32_xor1_lsr1_toNat]; exact ⟨by c0_grind, by c0_grind, by c0_grind⟩
            · by_cases c4 : (g.nodes[(g.nodes[k].1 >>> 1).toNat - (g.A + 1)].2 ==
                  g.nodes[(g.nodes[k].2 >>> 1).toNat - (g.A + 1)].2 ^^^ 1) = true
              · simp only [c1, Bool.false_eq_true, ↓reduceIte, c2, c3, c4] at hd
                rcases hd with ⟨rfl, rfl, rfl⟩
                simp only [u32_xor1_lsr1_toNat]; exact ⟨by c0_grind, by c0_grind, by c0_grind⟩
              · simp only [c1, Bool.false_eq_true, ↓reduceIte, c2, c3, c4] at hd; cases hd
      · simp only [h2] at hd; cases hd
    · simp only [h1] at hd; cases hd
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hd; cases hd

private theorem bv32_lsr1_add1_lt {x : UInt32} {bd : Nat}
    (hlt : (x >>> 1).toNat < bd) (hbd : bd < 2 ^ 28) :
    (x.toBitVec >>> (1 : Nat) + 1#32).toNat = (x >>> 1).toNat + 1 ∧
      (x.toBitVec >>> (1 : Nat) + 1#32).toNat < 268435456 := by
  have hshr : (x.toBitVec >>> (1 : Nat)).toNat = (x >>> 1).toNat := rfl
  have hadd : (x.toBitVec >>> (1 : Nat) + 1#32).toNat = (x >>> 1).toNat + 1 := by
    rw [BitVec.toNat_add, hshr, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by c0_grind)]
  exact ⟨hadd, by rw [hadd]; c0_grind⟩

public theorem bv32_max_toNat (x y : BitVec 32) :
    (BitVec.ofNat 32 (max x.toNat y.toNat)).toNat = max x.toNat y.toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.max_lt.mpr ⟨x.isLt, y.isLt⟩)]

private theorem bv64_shl_nat2 (n : Nat) (hn : n ≤ 10) :
    BitVec.ofNat 64 n <<< (2 : Nat) = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq; wnf_omega

private theorem bv64_shl_nat1 (n : Nat) (hn : n ≤ 10) :
    BitVec.ofNat 64 n <<< (1 : Nat) = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq; wnf_omega

public theorem pass1_ite_mv_fin {g : Aig} {msB : Array Bool} {root : BitVec 32} {k : Nat}
    (hk : k < g.nodes.size) {c t f : UInt32} (hmk : msB.getD (g.A + 1 + k) false = true)
    (hd : detectIte g k hk = some (c, t, f))
    (hmv_k : pass1Mv g msB root k < 2 ^ 28) (hbd : g.A + 1 + g.nodes.size < 2 ^ 28)
    (hc_lt : (c >>> 1).toNat < g.A + 1 + k) (ht_lt : (t >>> 1).toNat < g.A + 1 + k)
    (hf_lt : (f >>> 1).toNat < g.A + 1 + k) :
    let v39 := BitVec.ofNat 32 (g.A + 1 + k) + 1#32
    let cv := c.toBitVec >>> (1 : Nat) + 1#32
    let tv := t.toBitVec >>> (1 : Nat) + 1#32
    let fv := f.toBitVec >>> (1 : Nat) + 1#32
    let mv_fin := BitVec.ofNat 32 (max fv.toNat (BitVec.ofNat 32 (max tv.toNat
      (BitVec.ofNat 32 (max cv.toNat (BitVec.ofNat 32 (max v39.toNat
        (BitVec.ofNat 32 (pass1Mv g msB root k)).toNat)).toNat)).toNat)).toNat)
    pass1Mv g msB root (k + 1) < 268435456 ∧
      mv_fin = BitVec.ofNat 32 (pass1Mv g msB root (k + 1)) := by
  have ⟨hmv1, _, _, _⟩ := pass1_succ_true_ite g msB root hk hmk hd
  have hv39 : (BitVec.ofNat 32 (g.A + 1 + k) + 1#32).toNat = g.A + 1 + k + 1 := by wnf_omega
  have ⟨hc_val, _⟩ := bv32_lsr1_add1_lt hc_lt (by c0_grind : g.A + 1 + k < 2 ^ 28)
  have ⟨ht_val, _⟩ := bv32_lsr1_add1_lt ht_lt (by c0_grind : g.A + 1 + k < 2 ^ 28)
  have ⟨hf_val, _⟩ := bv32_lsr1_add1_lt hf_lt (by c0_grind : g.A + 1 + k < 2 ^ 28)
  refine ⟨by rw [hmv1]; c0_grind, BitVec.eq_of_toNat_eq ?_⟩
  rw [bv32_max_toNat, bv32_max_toNat, bv32_max_toNat, bv32_max_toNat,
    hv39, hc_val, ht_val, hf_val, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind), hmv1]; c0_grind

public theorem pass1_and_mv_fin {g : Aig} {msB : Array Bool} {root : BitVec 32} {k : Nat}
    (hk : k < g.nodes.size) (hmk : msB.getD (g.A + 1 + k) false = true)
    (hd : detectIte g k hk = none)
    (hmv_k : pass1Mv g msB root k < 2 ^ 28) (hbd : g.A + 1 + g.nodes.size < 2 ^ 28)
    (hl0_lt : (g.nodes[k].1 >>> 1).toNat < g.A + 1 + k)
    (hl1_lt : (g.nodes[k].2 >>> 1).toNat < g.A + 1 + k) :
    let v39 := BitVec.ofNat 32 (g.A + 1 + k) + 1#32
    let l0v := (g.nodes[k]'hk).1.toBitVec >>> (1 : Nat) + 1#32
    let l1v := (g.nodes[k]'hk).2.toBitVec >>> (1 : Nat) + 1#32
    let mv_fin := BitVec.ofNat 32 (max l1v.toNat (BitVec.ofNat 32 (max l0v.toNat
      (BitVec.ofNat 32 (max v39.toNat
        (BitVec.ofNat 32 (pass1Mv g msB root k)).toNat)).toNat)).toNat)
    pass1Mv g msB root (k + 1) < 268435456 ∧
      mv_fin = BitVec.ofNat 32 (pass1Mv g msB root (k + 1)) := by
  have ⟨hmv1, _, _, _⟩ := pass1_succ_true_and g msB root hk hmk hd
  have hv39 : (BitVec.ofNat 32 (g.A + 1 + k) + 1#32).toNat = g.A + 1 + k + 1 := by wnf_omega
  have ⟨hl0_val, _⟩ := bv32_lsr1_add1_lt hl0_lt (by c0_grind : g.A + 1 + k < 2 ^ 28)
  have ⟨hl1_val, _⟩ := bv32_lsr1_add1_lt hl1_lt (by c0_grind : g.A + 1 + k < 2 ^ 28)
  refine ⟨by rw [hmv1]; c0_grind, BitVec.eq_of_toNat_eq ?_⟩
  rw [bv32_max_toNat, bv32_max_toNat, bv32_max_toNat,
    hv39, hl0_val, hl1_val, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind), hmv1]; c0_grind

public theorem pass1_ite_bb_eq {g : Aig} {msB : Array Bool} {root : BitVec 32} {k : Nat}
    (hk : k < g.nodes.size) {c t f : UInt32} (hmk : msB.getD (g.A + 1 + k) false = true)
    (hd : detectIte g k hk = some (c, t, f))
    (hbd : g.A + 1 + g.nodes.size < bvDimacsBound) (_hnc_lt : pass1Nc g msB (k + 1) < 2 ^ 28)
    (hc_lt : (c >>> 1).toNat < g.A + 1 + k) (ht_lt : (t >>> 1).toNat < g.A + 1 + k)
    (hf_lt : (f >>> 1).toNat < g.A + 1 + k) :
    (BitVec.ofNat 64 (pass1BodyBytes g msB root k) +
      BitVec.ofNat 64 (natToBytes (BitVec.ofNat 32 (g.A + 1 + k) + 1#32).toNat).length <<< 2 +
      BitVec.ofNat 64 (natToBytes (c.toBitVec >>> (1 : Nat) + 1#32).toNat).length <<< 2 +
      BitVec.ofNat 64 (natToBytes (t.toBitVec >>> (1 : Nat) + 1#32).toNat).length <<< 1 +
      BitVec.ofNat 64 (natToBytes (f.toBitVec >>> (1 : Nat) + 1#32).toNat).length <<< 1 +
      26#64) = BitVec.ofNat 64 (pass1BodyBytes g msB root (k + 1)) := by
  have ⟨_, _, _, hbb1⟩ := pass1_succ_true_ite g msB root hk hmk hd
  have hbd28 : g.A + 1 + g.nodes.size < 2 ^ 28 := by have : bvDimacsBound = 2 ^ 28 := rfl; c0_grind
  have hv39 : (BitVec.ofNat 32 (g.A + 1 + k) + 1#32).toNat = g.A + 1 + k + 1 := by wnf_omega
  have ⟨hc_val, _⟩ := bv32_lsr1_add1_lt hc_lt (by c0_grind : g.A + 1 + k < 2 ^ 28)
  have ⟨ht_val, _⟩ := bv32_lsr1_add1_lt ht_lt (by c0_grind : g.A + 1 + k < 2 ^ 28)
  have ⟨hf_val, _⟩ := bv32_lsr1_add1_lt hf_lt (by c0_grind : g.A + 1 + k < 2 ^ 28)
  rw [bv64_shl_nat2 _ (natToBytes_length_le_10 (by c0_grind)),
    bv64_shl_nat2 _ (natToBytes_length_le_10 (by c0_grind)),
    bv64_shl_nat1 _ (natToBytes_length_le_10 (by c0_grind)),
    bv64_shl_nat1 _ (natToBytes_length_le_10 (by c0_grind))]
  apply BitVec.eq_of_toNat_eq
  rw [hv39, hc_val, ht_val, hf_val]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (26#64).toNat = 26 from rfl]
  rw [hbb1]; c0_grind

public theorem pass1_and_bb_eq {g : Aig} {msB : Array Bool} {root : BitVec 32} {k : Nat}
    (hk : k < g.nodes.size) (hmk : msB.getD (g.A + 1 + k) false = true)
    (hd : detectIte g k hk = none)
    (hbd : g.A + 1 + g.nodes.size < bvDimacsBound) (_hnc_lt : pass1Nc g msB (k + 1) < 2 ^ 28) :
    (BitVec.ofNat 64 (pass1BodyBytes g msB root k) +
      (BitVec.ofNat 64 (natToBytes (BitVec.ofNat 32 (g.A + 1 + k) + 1#32).toNat).length + 2#64 +
        BitVec.ofNat 64 (encodeDimacsLit
          (litToDimacs { toBitVec := (g.nodes[k]'hk).1.toBitVec })).length + 2#64) +
      (BitVec.ofNat 64 (natToBytes (BitVec.ofNat 32 (g.A + 1 + k) + 1#32).toNat).length + 2#64 +
        BitVec.ofNat 64 (encodeDimacsLit
          (litToDimacs { toBitVec := (g.nodes[k]'hk).2.toBitVec })).length + 2#64) +
      (BitVec.ofNat 64 (natToBytes (BitVec.ofNat 32 (g.A + 1 + k) + 1#32).toNat).length + 1#64 +
        BitVec.ofNat 64 (encodeDimacsLit
          (litToDimacs { toBitVec := (g.nodes[k]'hk).1.toBitVec ^^^ 1#32 })).length +
        BitVec.ofNat 64 (encodeDimacsLit
          (litToDimacs { toBitVec := (g.nodes[k]'hk).2.toBitVec ^^^ 1#32 })).length + 2#64)) =
      BitVec.ofNat 64 (pass1BodyBytes g msB root (k + 1)) := by
  have ⟨_, _, _, hbb1⟩ := pass1_succ_true_and g msB root hk hmk hd
  have hbd28 : g.A + 1 + g.nodes.size < 2 ^ 28 := by have : bvDimacsBound = 2 ^ 28 := rfl; c0_grind
  have hv39 : (BitVec.ofNat 32 (g.A + 1 + k) + 1#32).toNat = g.A + 1 + k + 1 := by wnf_omega
  apply BitVec.eq_of_toNat_eq; rw [hv39]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    show (1#64).toNat = 1 from rfl, show (2#64).toNat = 2 from rfl]
  rw [hbb1]; c0_grind

public theorem pass1_init_eqs (g : Aig) (msB : Array Bool) (root num_atoms : BitVec 32)
    (hnum : num_atoms.toNat = g.A) (hroot : (root >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : g.A + 1 + g.nodes.size < 2 ^ 28) :
    root >>> (1 : Nat) + 1 = BitVec.ofNat 32 (pass1Mv g msB root 0) ∧
    (1 : BitVec 32) = BitVec.ofNat 32 (pass1Nc g msB 0) ∧
    BitVec.ofNat 64 (encodeDimacsLit (litToDimacs { toBitVec := root })).length + 2 =
      BitVec.ofNat 64 (pass1BodyBytes g msB root 0) ∧
    num_atoms + 1 = BitVec.ofNat 32 (g.A + 1 + 0) := by
  have ⟨hmv0, hnc0, _, hbb0⟩ := pass1_zero g msB root
  have hlit_le := encodeDimacsLit_length_le_bv root
  have hshr : (root >>> 1).toNat = root.toNat / 2 := bv32_ushr1_eq_div2 root
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [hmv0, hshr]; wnf_omega
  · rw [hnc0]; rfl
  · apply BitVec.eq_of_toNat_eq; rw [hbb0]; wnf_omega
  · apply BitVec.eq_of_toNat_eq; wnf_omega

public theorem postPass1_hdr_eqs (g : Aig) (msB : Array Bool) (root : BitVec 32)
    (hnc_lt : pass1Nc g msB g.nodes.size < 2 ^ 28)
    (hmv_lt : pass1Mv g msB root g.nodes.size < 2 ^ 28)
    (hbd : g.A + 1 + g.nodes.size < bvDimacsBound) (hrt0 : root ≠ 0#32) :
    (BitVec.ofNat 32 (pass1Mv g msB root g.nodes.size)).toNat =
      cnfMaxVar (tseitin g msB { toBitVec := root }) ∧
    (BitVec.ofNat 32 (pass1Nc g msB g.nodes.size)).toNat =
      (tseitin g msB { toBitVec := root }).clauses.size ∧
    (encodeDimacs (tseitin g msB { toBitVec := root })).length < 2 ^ 64 ∧
    ((8 : BitVec 64) +
      BitVec.ofNat 64
        (natToBytes (BitVec.ofNat 32 (pass1Mv g msB root g.nodes.size)).toNat).length +
      BitVec.ofNat 64 (natToBytes (BitVec.ofNat 32 (pass1Nc g msB g.nodes.size)).toNat).length +
      BitVec.ofNat 64 (pass1BodyBytes g msB root g.nodes.size)) =
      BitVec.ofNat 64 (encodeDimacs (tseitin g msB { toBitVec := root })).length := by
  have ⟨hmv_end, hnc_end, hdbs_len, _⟩ := pass1_end_eq g msB root hrt0
  have hmv_to : (BitVec.ofNat 32 (pass1Mv g msB root g.nodes.size)).toNat =
      pass1Mv g msB root g.nodes.size := Nat.mod_eq_of_lt (by c0_grind)
  have hnc_to : (BitVec.ofNat 32 (pass1Nc g msB g.nodes.size)).toNat =
      pass1Nc g msB g.nodes.size := Nat.mod_eq_of_lt (by c0_grind)
  have hdmv := natToBytes_length_le_10 (n := pass1Mv g msB root g.nodes.size) (by c0_grind)
  have hdnc := natToBytes_length_le_10 (n := pass1Nc g msB g.nodes.size) (by c0_grind)
  have hbb := pass1BodyBytes_lt_pow64 (g := g) (marks := msB) (root := root) hbd
    (k := g.nodes.size)
  refine ⟨hmv_to.trans hmv_end, hnc_to.trans hnc_end, by c0_grind, ?_⟩
  rw [hmv_to, hnc_to]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show ((8 : BitVec 64)).toNat = 8 from rfl]
  change _ = (encodeDimacs (tseitin g msB { toBitVec := root })).length % 2 ^ 64
  rw [← hdbs_len]; c0_grind

public theorem add_c3_assoc (a b c d r : Nat) :
    ((a + b + c + 2) + d) + r = (a + (b + (c + 2))) + (d + r) := by c0_grind

public theorem add_c3_last (a b c r : Nat) :
    (a + b + c + 2) + r = (a + (b + (c + 2))) + r := by c0_grind

public theorem add_c2_assoc (a b d r : Nat) :
    ((a + b + 2) + d) + r = (a + (b + 2)) + (d + r) := by c0_grind

public theorem cur_shift_add {base cur : BitVec 64} {pref : List UInt8} (n : Nat)
    (hcur : cur = base + BitVec.ofNat 64 pref.length) (hlt : cur.toNat + n < 2 ^ 64) :
    (base + BitVec.ofNat 64 (pref.length + n)).toNat = cur.toNat + n := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← hcur]; exact bv64_add_ofNat_toNat hlt

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
