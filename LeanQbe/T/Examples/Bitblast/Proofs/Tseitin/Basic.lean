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
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BvBits
meta import LeanQbe.T.Logic.FrameCalc.Registry

/-!
# Shared Pure, Byte/Region, and `detectIteExpr` Helpers (`Proofs.Tseitin.Basic`)

Shared BitVec, `natToBytes`, `encodeDimacsLit`, `coiMarkLoop`, `pass1*`, byte/region memory
lemmas, and inline `detectIteExpr` WP lemma shared across `Proofs/Tseitin/*.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open Std Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin

/-! ## 0. Pure `Nat`, `BitVec`, & `Sep` Micro-Kit -/

private theorem lt32_28 {n : Nat} (h : n < 2 ^ 28) : n < 2 ^ 32 := Nat.lt_trans h (by decide)
private theorem div2_add1_lt32 {n : Nat} (h : n < 2 ^ 32) : n / 2 + 1 < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.div_lt_of_lt_mul
    (Nat.lt_of_lt_of_le h (by decide : 2 ^ 32 ≤ 2 * 2 ^ 31))) 1) (by decide)
private theorem bv32_ushr1_div2 (x : BitVec 32) : (x >>> 1).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
private theorem u32_lsr1_add1_lt32 (u : UInt32) : (u >>> 1).toNat + 1 < 2 ^ 32 := by
  change (u.toBitVec >>> (1 : Nat)).toNat + 1 < 2 ^ 32
  rw [bv32_ushr1_div2]; exact div2_add1_lt32 u.toBitVec.isLt
private theorem bv32_and1_cases (x : BitVec 32) : x &&& 1#32 = 0#32 ∨ x &&& 1#32 = 1#32 := by
  have hle : (x &&& 1#32).toNat ≤ 1 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  exact (Nat.le_one_iff_eq_zero_or_eq_one.mp hle).imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq
private theorem u32_and1_eq0 (x : BitVec 32) :
    ((UInt32.ofBitVec x &&& 1) == 0) = ((x &&& 1#32) == 0#32) :=
  Bool.eq_iff_iff.mpr <| by
    simp only [beq_iff_eq]; exact ⟨congrArg UInt32.toBitVec, congrArg UInt32.ofBitVec⟩
private theorem bv32_zext64_nat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem sext32_64_32 : ((32#32 : BitVec 32).signExtend 64).toNat % 64 = 32 := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by decide), bv32_zext64_nat]; rfl
private theorem bv32_xor1_shr1 (l : BitVec 32) : (l ^^^ 1#32) >>> 1 = l >>> 1 :=
  BitVec.eq_of_getLsbD_eq fun i _ => by
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
    rw [show (1#32 : BitVec 32).getLsbD (1 + i) = false from by
      rw [Nat.add_comm]; simp [BitVec.getLsbD_one], Bool.xor_false]
private theorem bv32_xor1_and1 (l : BitVec 32) :
    (l ^^^ 1#32) &&& 1#32 = (l &&& 1#32) ^^^ 1#32 :=
  BitVec.eq_of_getLsbD_eq fun i _ => by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases l.getLsbD i <;> cases (1#32 : BitVec 32).getLsbD i <;> rfl
private theorem bv32_shl1_and1 (x : BitVec 32) : (x <<< (1 : BitVec 32)) &&& 1#32 = 0#32 :=
  BitVec.eq_of_getLsbD_eq fun i _ => by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases i with | zero => simp | succ j => simp [BitVec.getLsbD_one]
private theorem max_idem_r (a b : Nat) : max (max a b) b = max a b :=
  (Nat.max_assoc a b b).trans (congrArg (max a) (Nat.max_self b))
private theorem max_swap_r (a b c : Nat) : max (max a b) c = max (max a c) b := by
  rw [Nat.max_assoc, Nat.max_comm b c, ← Nat.max_assoc]
private theorem max_abs2 (a b c : Nat) : max (max (max a b) c) b = max (max a b) c :=
  (max_swap_r (max a b) c b).trans (congrArg (max · c) (max_idem_r a b))
private theorem max_abs3 (a b c d : Nat) :
    max (max (max (max a b) c) d) b = max (max (max a b) c) d :=
  (max_swap_r (max (max a b) c) d b).trans (congrArg (max · d) (max_abs2 a b c))
private theorem bv32_ofNat_add1_nat {n : Nat} (h : n + 1 < 2 ^ 32) :
    (BitVec.ofNat 32 n + 1#32).toNat = n + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_succ n) h), Nat.mod_eq_of_lt h]
private theorem bv64_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := (BitVec.ofNat_add a b).symm
private theorem addr_off_i64 (base : BitVec 64) (x : BitVec 32) :
    base + x.setWidth 64 * 8#64 = base + BitVec.ofNat 64 (8 * x.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_mul, bv32_zext64_nat, show (8#64 : BitVec 64).toNat = 8 from rfl,
      BitVec.toNat_ofNat, Nat.mul_comm]
private theorem rjoin {a b : BitVec 64} {n1 n2 n : Nat} (hb : b = a + BitVec.ofNat 64 n1)
    (hsum : n1 + n2 = n) (hfit : n ≤ 2 ^ 64) : (region a n1 ⋆ region b n2) = region a n :=
  hb ▸ region_merge_eq hsum hfit
private theorem and_len_alg (a l1 l2 l1' l2' : Nat) :
    (a + 2 + l1 + (1 + 1)) + ((a + 2 + l2 + (1 + 1)) + (a + 1 + l1' + l2' + (1 + 1))) =
      a + 11 + l1 + l2 + l1' + l2' + 2 * a := by
  rw [Nat.two_mul, show (11 : Nat) = 2 + (1 + 1) + 2 + (1 + 1) + 1 + (1 + 1) from rfl]
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
private theorem ite_len_alg (dn dc dt df lc lc' lt lt' lf lf' : Nat)
    (hc : lc + lc' = 2 * dc + 3) (ht : lt + lt' = 2 * dt + 3) (hf : lf + lf' = 2 * df + 3) :
    (lc' + lt' + (dn + 1) + (1 + 1)) + ((lc' + lt + (dn + 2) + (1 + 1)) +
      ((lc + lf' + (dn + 1) + (1 + 1)) + (lc + lf + (dn + 2) + (1 + 1)))) =
      4 * dn + 4 * dc + 2 * dt + 2 * df + 26 := by
  have c3 (a b c : Nat) : a + b + (c + 1) + (1 + 1) = a + b + c + 3 := by simp only [Nat.add_assoc]
  have c4 (a b c : Nat) : a + b + (c + 2) + (1 + 1) = a + b + c + 4 := by simp only [Nat.add_assoc]
  have p4 (a b c d e f g h : Nat) :
      (a + b + c + d) + (e + f + g + h) = (a + e) + (b + f) + (c + g) + (d + h) := by
    simp only [Nat.add_left_comm, Nat.add_comm]
  have p2 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
    simp only [Nat.add_left_comm, Nat.add_comm]
  have h4n : (dn + dn) + (dn + dn) = 4 * dn := by
    rw [show (4 : Nat) = 2 + 2 from rfl, Nat.add_mul, Nat.two_mul]
  have h4c : 2 * dc + 2 * dc = 4 * dc := by rw [show (4 : Nat) = 2 + 2 from rfl, Nat.add_mul]
  rw [c3 lc' lt' dn, c4 lc' lt dn, c3 lc lf' dn, c4 lc lf dn, p4 lc lf' dn 3 lc lf dn 4,
    ← Nat.add_assoc (lc' + lt' + dn + 3), p4 lc' lt' dn 3 lc' lt dn 4,
    p4 (lc' + lc') (lt' + lt) (dn + dn) (3 + 4), p2 lc' lc' lc lc, Nat.add_comm lc' lc,
    Nat.add_comm lt' lt, Nat.add_comm lf' lf, hc, ht, hf, p2 (2 * dc) 3, p2 (2 * dt) 3, h4n, h4c,
    show 3 + 3 = 6 from rfl, show 3 + 4 + (3 + 4) = 14 from rfl,
    show (26 : Nat) = 6 + 6 + 14 from rfl]
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-! ## 1. Pure `BitVec`, `natToBytes`, `encodeDimacsLit`, and `coiMark` Lemmas -/

public theorem bv64_sub_toNat {a b : BitVec 64} (hle : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)

public theorem bv32_lsr1_add1_toNat (x : BitVec 32) :
    ((x >>> 1) + (1 : BitVec 32)).toNat = x.toNat / 2 + 1 := by
  rw [BitVec.toNat_add, bv32_ushr1_div2, show (1 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (div2_add1_lt32 x.isLt)]

public theorem natToBytes_lt_10 {n : Nat} (h : n < 10) :
    natToBytes n = [(48 + n).toUInt8] := Dimacs.natToBytes_lt_10 h

public theorem natToBytes_ge_10 {n : Nat} (h : 10 ≤ n) :
    natToBytes n = natToBytes (n / 10) ++ [(48 + n % 10).toUInt8] := Dimacs.natToBytes_ge_10 h

public theorem natToBytes_length_pos (n : Nat) : 0 < (natToBytes n).length :=
  Dimacs.natToBytes_length_pos n

public theorem natToBytes_length_le_10 {n : Nat} (hn : n < 2 ^ 32) :
    (natToBytes n).length ≤ 10 := Dimacs.natToBytes_length_le_10 hn

public theorem encodeDimacsLit_eq_bv (l : BitVec 32) :
    encodeDimacsLit (litToDimacs (UInt32.ofBitVec l)) =
      (if (l &&& 1#32) == 0#32 then [] else [asciiMinus]) ++
        natToBytes ((l >>> 1).toNat + 1) ++ [asciiSpace] := by
  unfold encodeDimacsLit litToDimacs; rw [u32_and1_eq0]; rfl

public theorem encodeDimacsLit_length_bv (l : BitVec 32) :
    (encodeDimacsLit (litToDimacs (UInt32.ofBitVec l))).length =
      (l &&& 1#32).toNat + (natToBytes ((l >>> 1).toNat + 1)).length + 1 := by
  rw [encodeDimacsLit_eq_bv]
  rcases bv32_and1_cases l with h | h <;> simp [h, Nat.add_comm]

private theorem encodeDimacsLit_length_le_bv (l : BitVec 32) :
    (encodeDimacsLit (litToDimacs (UInt32.ofBitVec l))).length ≤ 12 := by
  rw [encodeDimacsLit_length_bv]
  exact Nat.add_le_add_right (Nat.add_le_add
    (by rcases bv32_and1_cases l with h | h <;> rw [h] <;> decide)
    (natToBytes_length_le_10 (u32_lsr1_add1_lt32 (UInt32.ofBitVec l)))) 1

private theorem marksToBool_getD (ms : List UInt8) {i : Nat} (hi : i < ms.length) :
    (marksToBool ms).getD i false = (ms[i] != 0) := by simp [marksToBool, hi]

public theorem marksToBool_replicate_false (n : Nat) :
    marksToBool (List.replicate n 0) = Array.replicate n false := by
  unfold marksToBool; apply Array.ext'; simp [List.map_replicate]

public theorem marksToBool_set_one (ms : List UInt8) (i : Nat) :
    marksToBool (if i < ms.length then ms.set i 1 else ms) =
      (marksToBool ms).setIfInBounds i true := by
  unfold marksToBool; by_cases hi : i < ms.length
  · simp only [hi, ↓reduceIte, Array.setIfInBounds, show i < (ms.map (· != 0)).toArray.size from by
      simpa using hi, ↓reduceDIte]; apply Array.ext'; simp [List.map_set]
  · simp [hi, Array.setIfInBounds]

public theorem marksToBool_true_of_ne (ms : List UInt8) {i : Nat} (hi : i < ms.length)
    (hne : (ms[i]'hi).toNat ≠ 0) : (marksToBool ms).getD i false = true := by
  rw [marksToBool_getD ms hi, bne_iff_ne]; intro hz; apply hne; rw [hz]; rfl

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
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h), Nat.mod_eq_of_lt h]

public theorem litToDimacs_neg_out {n : Nat} (hn : n < 2 ^ 31) :
    litToDimacs (UInt32.ofBitVec ((BitVec.ofNat 32 n <<< (1 : BitVec 32)) ||| 1#32)) =
      (n + 1, false) := by
  unfold litToDimacs
  have hto : (BitVec.ofNat 32 n).toNat = n := BvBits.bv_toNat_ofNat_lt (Nat.lt_trans hn (by decide))
  refine Prod.ext ?_ ?_
  · change (((BitVec.ofNat 32 n <<< 1) ||| 1#32) >>> 1).toNat + 1 = n + 1
    rw [BvBits.bv32_shl1_or_one_ushiftRight1 (by rw [hto]; exact hn), hto]
  · rw [beq_eq_false_iff_ne]; intro hz
    exact BvBits.bv_or_and_self_ne_zero (x := BitVec.ofNat 32 n <<< (1 : BitVec 32))
      (m := 1#32) (by decide) (congrArg UInt32.toBitVec hz)

public theorem litToDimacs_pos_out {n : Nat} (hn : n < 2 ^ 31) :
    litToDimacs (UInt32.ofBitVec (BitVec.ofNat 32 n <<< (1 : BitVec 32))) = (n + 1, true) := by
  unfold litToDimacs
  have hto : (BitVec.ofNat 32 n).toNat = n := BvBits.bv_toNat_ofNat_lt (Nat.lt_trans hn (by decide))
  refine Prod.ext ?_ (beq_iff_eq.mpr (UInt32.eq_of_toBitVec_eq (bv32_shl1_and1 _)))
  change ((BitVec.ofNat 32 n <<< 1) >>> 1).toNat + 1 = n + 1
  rw [BvBits.bv_packed_extract_self (len := 31) (by decide) (by rw [hto]; exact hn), hto]

private theorem litToDimacs_xor1 (l : BitVec 32) :
    litToDimacs (UInt32.ofBitVec (l ^^^ 1#32)) =
      ((litToDimacs (UInt32.ofBitVec l)).1, !(litToDimacs (UInt32.ofBitVec l)).2) := by
  unfold litToDimacs
  have h1 : (UInt32.ofBitVec (l ^^^ 1#32) >>> 1).toNat = (UInt32.ofBitVec l >>> 1).toNat :=
    congrArg BitVec.toNat (bv32_xor1_shr1 l)
  rw [h1, u32_and1_eq0, u32_and1_eq0, bv32_xor1_and1]
  rcases bv32_and1_cases l with h | h <;> rw [h] <;> rfl

private def clauseMaxVar (m : Nat) (cl : Std.Internal.Sat.CNF.Clause Nat) : Nat :=
  List.foldl (fun m' l => max m' l.1) m cl.literals

public theorem foldl_max_init {α : Type} (f : α → Nat) (xs : List α) (m0 : Nat) :
    List.foldl (fun m x => max m (f x)) m0 xs =
      max m0 (List.foldl (fun m x => max m (f x)) 0 xs) := by
  induction xs generalizing m0 with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, Nat.zero_max]; rw [ih, ih (f x), Nat.max_assoc]

private theorem foldl_clauseMaxVar_init (cs : List (Std.Internal.Sat.CNF.Clause Nat)) (m0 : Nat) :
    List.foldl clauseMaxVar m0 cs = max m0 (List.foldl clauseMaxVar 0 cs) := by
  induction cs generalizing m0 with
  | nil => simp
  | cons cl cs ih =>
    simp only [List.foldl_cons]
    rw [show clauseMaxVar m0 cl = max m0 (clauseMaxVar 0 cl) from
        foldl_max_init Prod.fst cl.literals m0, ih, ih (clauseMaxVar 0 cl), Nat.max_assoc]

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
    Std.Internal.Sat.CNF.empty, Array.toList_push, List.nil_append, List.foldl_cons,
    List.foldl_nil, clauseMaxVar, Std.Internal.Sat.CNF.Clause.literals_empty]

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
      if marks.getD (g.A + 1 + k) false = true then gateClauses g k hk else [] := by
  unfold prefixClauses; rw [List.range_succ, List.flatMap_append]; simp [hk]

public def pass1Mv (g : Aig) (marks : Array Bool) (root : BitVec 32) (k : Nat) : Nat :=
  List.foldl clauseMaxVar ((root >>> 1).toNat + 1) (prefixClauses g marks k)
public def pass1Nc (g : Aig) (marks : Array Bool) (k : Nat) : Nat :=
  1 + (prefixClauses g marks k).length
public def pass1Bytes (g : Aig) (marks : Array Bool) (k : Nat) : List UInt8 :=
  (prefixClauses g marks k).flatMap encodeDimacsClause
public def pass1BodyBytes (g : Aig) (marks : Array Bool) (root : BitVec 32) (k : Nat) : Nat :=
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
  have hxc := litToDimacs_xor1 c.toBitVec; have hxt := litToDimacs_xor1 t.toBitVec
  have hxf := litToDimacs_xor1 f.toBitVec
  simp only [UInt32.ofBitVec_toBitVec] at hxc hxt hxf
  simp only [iteClauses, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    encodeDimacsClause_ofLiterals, ← hxc, ← hxt, ← hxf, List.append_assoc]

private theorem encodeDimacsLit_var_len (v : Nat) :
    (encodeDimacsLit (v, false)).length = (natToBytes v).length + 2 ∧
      (encodeDimacsLit (v, true)).length = (natToBytes v).length + 1 := by
  constructor <;> simp [encodeDimacsLit, asciiMinus, asciiSpace]

private theorem lit_pair_len (x : UInt32) :
    (encodeDimacsLit (litToDimacs x)).length +
      (encodeDimacsLit (litToDimacs (UInt32.ofBitVec (x.toBitVec ^^^ 1#32)))).length =
      2 * (natToBytes ((x >>> 1).toNat + 1)).length + 3 := by
  have h1 := encodeDimacsLit_length_bv x.toBitVec
  have h2 := encodeDimacsLit_length_bv (x.toBitVec ^^^ 1#32)
  simp only [UInt32.ofBitVec_toBitVec] at h1
  have hshr : ((x.toBitVec ^^^ 1#32) >>> 1).toNat = (x >>> 1).toNat :=
    congrArg BitVec.toNat (bv32_xor1_shr1 x.toBitVec)
  have hpar : (x.toBitVec &&& 1#32).toNat + ((x.toBitVec ^^^ 1#32) &&& 1#32).toNat = 1 := by
    rw [bv32_xor1_and1]; rcases bv32_and1_cases x.toBitVec with h | h <;> rw [h] <;> decide
  rw [h1, h2, hshr, show (x.toBitVec >>> 1).toNat = (x >>> 1).toNat from rfl]
  have hre : ∀ p q d : Nat, p + q = 1 → (p + d + 1) + (q + d + 1) = 2 * d + 3 := fun p q d hp => by
    have h0 : (p + d + 1) + (q + d + 1) = (d + d) + (p + q) + 1 + 1 := by
      simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    rw [h0, hp, Nat.two_mul, Nat.add_assoc, Nat.add_assoc]
  exact hre _ _ _ hpar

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
  have hp := prefixClauses_succ g marks hk; simp only [ht, ↓reduceIte, gateClauses, hd] at hp
  have hbs : pass1Bytes g marks (k + 1) = pass1Bytes g marks k ++
      (andClauses (g.A + 1 + k) (g.nodes[k]'hk).1 (g.nodes[k]'hk).2).flatMap
        encodeDimacsClause := by unfold pass1Bytes; rw [hp, List.flatMap_append]
  refine ⟨?_, by unfold pass1Nc; rw [hp, List.length_append]; simp [andClauses, Nat.add_assoc],
    hbs, ?_⟩
  · unfold pass1Mv; rw [hp, List.foldl_append]
    simp only [andClauses, List.foldl_cons, List.foldl_nil, clauseMaxVar,
      Std.Internal.Sat.CNF.Clause.literals_ofLiterals]
    rw [show (litToDimacs (g.nodes[k]'hk).1).1 = ((g.nodes[k]'hk).1 >>> 1).toNat + 1 from rfl,
      show (litToDimacs (g.nodes[k]'hk).2).1 = ((g.nodes[k]'hk).2 >>> 1).toNat + 1 from rfl,
      max_abs2, max_abs3, max_abs2, max_idem_r]
  · unfold pass1BodyBytes; rw [hbs, List.length_append, ← Nat.add_assoc]; congr 1
    rw [andClauses_flatMap_eq]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    have ⟨hl1, hl2⟩ := encodeDimacsLit_var_len (g.A + 1 + k + 1)
    rw [hl1, hl2]; exact and_len_alg _ _ _ _ _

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
  have hp := prefixClauses_succ g marks hk; simp only [ht, ↓reduceIte, gateClauses, hd] at hp
  have hbs : pass1Bytes g marks (k + 1) = pass1Bytes g marks k ++
      (iteClauses (g.A + 1 + k) c t f).flatMap encodeDimacsClause := by
    unfold pass1Bytes; rw [hp, List.flatMap_append]
  refine ⟨?_, by unfold pass1Nc; rw [hp, List.length_append]; simp [iteClauses, Nat.add_assoc],
    hbs, ?_⟩
  · unfold pass1Mv; rw [hp, List.foldl_append]
    simp only [iteClauses, List.foldl_cons, List.foldl_nil, clauseMaxVar,
      Std.Internal.Sat.CNF.Clause.literals_ofLiterals]
    have hdup (x u v w : Nat) :
        max (max (max (max (max (max x u) v) w) u) v) w = max (max (max x u) v) w := by
      rw [max_abs3 x u v w, max_abs2 (max x u) v w, max_idem_r]
    have hdrop (x u v w z : Nat) :
        max (max (max (max (max (max x u) v) w) u) z) w = max (max (max (max x w) u) v) z := by
      rw [max_abs3 x u v w, max_swap_r (max (max x u) v) w z, max_idem_r,
        max_swap_r (max (max x u) v) z w, max_swap_r (max x u) v w, max_swap_r x u w]
    rw [show (litToDimacs c).1 = (c >>> 1).toNat + 1 from rfl,
      show (litToDimacs t).1 = (t >>> 1).toNat + 1 from rfl,
      show (litToDimacs f).1 = (f >>> 1).toNat + 1 from rfl, hdup, hdup]; exact hdrop _ _ _ _ _
  · unfold pass1BodyBytes; rw [hbs, List.length_append, ← Nat.add_assoc]; congr 1
    rw [iteClauses_flatMap_eq]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    have ⟨hl1, hl2⟩ := encodeDimacsLit_var_len (g.A + 1 + k + 1)
    rw [hl1, hl2]
    exact ite_len_alg _ _ _ _ _ _ _ _ _ _ (lit_pair_len c) (lit_pair_len t) (lit_pair_len f)

public theorem pass1Bytes_len_mono {g : Aig} (marks : Array Bool) {root : BitVec 32}
    {k1 k2 : Nat} (hle : k1 ≤ k2) (hk2 : k2 ≤ g.nodes.size) :
    (pass1Bytes g marks k1).length ≤ (pass1Bytes g marks k2).length := by
  let _ := root; induction k2 with
  | zero => rw [Nat.le_zero.mp hle]; exact Nat.le_refl _
  | succ k ih =>
    by_cases hlt : k1 ≤ k
    · exact Nat.le_trans (ih hlt (Nat.le_of_lt hk2)) (by
        unfold pass1Bytes
        rw [prefixClauses_succ g marks hk2, List.flatMap_append, List.length_append]
        exact Nat.le_add_right _ _)
    · rw [Nat.le_antisymm hle (Nat.not_le.mp hlt)]; exact Nat.le_refl _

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
      Array.toList_push, clauses_foldl_add, Std.Internal.Sat.CNF.empty, List.nil_append]
  have hmv : pass1Mv g marks root g.nodes.size =
      cnfMaxVar (tseitin g marks (UInt32.ofBitVec root)) := by
    rw [cnfMaxVar_eq_foldl, hclauses, List.foldl_append, foldl_clauseMaxVar_init]
    simp only [List.foldl_cons, List.foldl_nil, clauseMaxVar,
      Std.Internal.Sat.CNF.Clause.literals_ofLiterals, Nat.zero_max]
    unfold pass1Mv; change List.foldl clauseMaxVar _ (tseitinClauses g marks) = _
    rw [foldl_clauseMaxVar_init,
      show (litToDimacs (UInt32.ofBitVec root)).1 = (root >>> 1).toNat + 1 from rfl, Nat.max_comm]
  have hnc : pass1Nc g marks g.nodes.size =
      (tseitin g marks (UInt32.ofBitVec root)).clauses.size := by
    rw [← Array.length_toList (xs := (tseitin g marks (UInt32.ofBitVec root)).clauses),
      hclauses, List.length_append, List.length_singleton, Nat.add_comm]; rfl
  have henc : encodeDimacs (tseitin g marks (UInt32.ofBitVec root)) =
      dimacsHeaderPrefix ++ natToBytes (cnfMaxVar (tseitin g marks (UInt32.ofBitVec root))) ++
        [asciiSpace] ++ natToBytes (tseitin g marks (UInt32.ofBitVec root)).clauses.size ++
        [asciiNewline] ++ pass1Bytes g marks g.nodes.size ++ encodeDimacsClause
          (Std.Internal.Sat.CNF.Clause.ofLiterals [litToDimacs (UInt32.ofBitVec root)]) := by
    unfold encodeDimacs pass1Bytes
    change _ = _ ++ _ ++ _ ++ _ ++ _ ++ (tseitinClauses g marks).flatMap encodeDimacsClause ++ _
    rw [hclauses, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [List.append_assoc]
  refine ⟨hmv, hnc, ?_, henc⟩
  rw [henc, hmv, hnc]; unfold pass1BodyBytes
  simp only [dimacsHeaderPrefix, List.length_append, List.length_cons, List.length_nil]
  have halg (a b c d : Nat) : 8 + a + b + (c + d) = 6 + a + 1 + b + 1 + d + c := by
    rw [show (8 : Nat) = 6 + 1 + 1 from rfl]
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  exact halg _ _ _ _

private theorem pass1BodyBytes_lt_pow64 {g : Aig} {marks : Array Bool} {root : BitVec 32}
    (hbd : g.A + 1 + g.nodes.size < bvDimacsBound) {k : Nat} (hk : k ≤ g.nodes.size) :
    pass1BodyBytes g marks root k ≤ 14 + 40 * pass1Nc g marks k := by
  induction k with
  | zero =>
    have ⟨_, hnc0, _, hbb0⟩ := pass1_zero g marks root; rw [hbb0, hnc0]
    exact Nat.le_trans (Nat.add_le_add_right (encodeDimacsLit_length_le_bv root) 2) (by decide)
  | succ k ih =>
    have ih := ih (Nat.le_of_lt hk)
    by_cases hm : marks.getD (g.A + 1 + k) false = true
    · have h0 := natToBytes_length_le_10
        (lt32_28 (Nat.lt_of_le_of_lt (Nat.add_le_add_left hk (g.A + 1)) hbd))
      cases hd : detectIte g k hk with
      | none =>
        have ⟨_, hnc, _, hbb⟩ := pass1_succ_true_and g marks root hk hm hd
        have h1 := encodeDimacsLit_length_le_bv (g.nodes[k]'hk).1.toBitVec
        have h2 := encodeDimacsLit_length_le_bv (g.nodes[k]'hk).2.toBitVec
        simp only [UInt32.ofBitVec_toBitVec] at h1 h2
        rw [hbb, hnc, Nat.mul_add, ← Nat.add_assoc 14]
        exact Nat.add_le_add ih (Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right h0 11) h1) h2)
          (encodeDimacsLit_length_le_bv _)) (encodeDimacsLit_length_le_bv _))
          (Nat.mul_le_mul_left 2 h0)) (by decide))
      | some ctf =>
        rcases ctf with ⟨c, t, f⟩
        have ⟨_, hnc, _, hbb⟩ := pass1_succ_true_ite g marks root hk hm hd
        rw [hbb, hnc, Nat.mul_add, ← Nat.add_assoc 14]
        exact Nat.add_le_add ih (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (Nat.mul_le_mul_left 4 h0)
            (Nat.mul_le_mul_left 4 (natToBytes_length_le_10 (u32_lsr1_add1_lt32 c))))
          (Nat.mul_le_mul_left 2 (natToBytes_length_le_10 (u32_lsr1_add1_lt32 t))))
          (Nat.mul_le_mul_left 2 (natToBytes_length_le_10 (u32_lsr1_add1_lt32 f)))) 26)
          (by decide))
    · have ⟨_, hnc, _, hbb⟩ := pass1_succ_false g marks root hk (Bool.eq_false_iff.mpr hm)
      rw [hbb, hnc]; exact ih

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
  have hmptr_nat : marksPtr.toNat = aigPtr.toNat + 8 * aigUsed.length :=
    hmptr ▸ bv64_add_ofNat_toNat (Nat.lt_of_le_of_lt haig_ub hfit)
  have hdm : dataBase.toNat ≤ marksPtr.toNat := hmptr_nat ▸ Nat.le_trans haig (Nat.le_add_right _ _)
  have hsub_bv (x : BitVec 64) (hle : dataBase.toNat ≤ x.toNat) :
      x = dataBase + BitVec.ofNat 64 (x.toNat - dataBase.toNat) := BitVec.eq_of_toNat_eq <| by
    rw [bv64_add_ofNat_toNat (by rw [Nat.add_sub_of_le hle]; exact x.isLt), Nat.add_sub_of_le hle]
  have h1 : (bvHdrMem hp hdr ⋆ region dataBase (aigPtr.toNat - dataBase.toNat) ⋆
      region aigPtr (8 * aigUsed.length) ⋆ region marksPtr marks.length ⋆
      region (marksPtr + BitVec.ofNat 64 marks.length)
        (dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length))) m :=
    sep_mono (fun _ => sep_mono_r fun _ h => bytes_to_region h)
      (sep_mono (fun _ => sep_mono (fun _ => sep_mono_r fun _ => array64_to_region
        (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) haig_ub) hfit)))) hm)
  have hme1 : aigPtr.toNat - dataBase.toNat + 8 * aigUsed.length =
      marksPtr.toNat - dataBase.toNat := by rw [hmptr_nat, ← Nat.sub_add_comm haig]
  have hme2 : marks.length + (dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length)) =
      dataBase.toNat + dataAvail - marksPtr.toNat := by
    rw [Nat.sub_add_eq, Nat.add_sub_of_le (Nat.le_sub_of_add_le' hmarks_ub)]
  have hme3 : marksPtr.toNat - dataBase.toNat + (dataBase.toNat + dataAvail - marksPtr.toNat) =
      dataAvail := by
    rw [← Nat.add_sub_assoc (Nat.le_trans (Nat.le_add_right _ _) hmarks_ub), ← Nat.add_assoc,
      Nat.sub_add_cancel hdm, Nat.add_sub_cancel_left]
  have hle64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  rw [sep_assoc (bvHdrMem hp hdr) (region dataBase _), sep_assoc (bvHdrMem hp hdr) (_ ⋆ _),
    sep_assoc (bvHdrMem hp hdr) (_ ⋆ _ ⋆ _), sep_assoc (region dataBase _ ⋆ region aigPtr _),
    rjoin (hsub_bv aigPtr haig) hme1 (Nat.le_trans (Nat.le_add_right _ _) (hme3.symm ▸ hle64)),
    rjoin rfl hme2 (Nat.le_trans (Nat.le_add_left _ _) (hme3.symm ▸ hle64)),
    rjoin (hsub_bv marksPtr hdm) hme3 hle64] at h1
  exact h1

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
  have hmptr_nat : marksPtr.toNat = aigPtr.toNat + 8 * aigUsed.length :=
    hmptr ▸ bv64_add_ofNat_toNat (Nat.lt_of_le_of_lt haig_end hfit)
  have hsub_eq : dataBase.toNat + (dimacsStart.toNat - dataBase.toNat) = dimacsStart.toNat :=
    Nat.add_sub_of_le (Nat.le_trans (Nat.le_trans haig_ge (hmptr_nat ▸ Nat.le_add_right _ _))
      (Nat.le_trans (Nat.le_add_right _ _) hm_ge))
  rw [sep_assoc _ (bytes dimacsStart dbs) R] at hm ⊢
  refine sep_mono (fun _ h => bvCoiMemDataAt_to_hdrRegion
    (hsub_eq.symm ▸ Nat.lt_of_le_of_lt (hd_end ▸ Nat.le_add_right _ _) hfit)
    haig_ge hmptr (hsub_eq.symm ▸ hm_ge)
    (hsub_eq.symm ▸ Nat.le_trans (hmptr_nat ▸ Nat.le_add_right _ _) hm_ge) ?_) hm
  unfold bvCoiMemDataAt; rw [hsub_eq]; exact h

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

private theorem wp_fwd_join4 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {J : Cont [i32, i32, i32, i32]} {P : Val i32 × Val i32 × Val i32 × Val i32 → Prop}
    (hJ : ∀ st, P st → J (st.1, st.2.1, st.2.2.1, st.2.2.2, ()) m)
    {entry : Tup Cont [[i32, i32, i32, i32]] → Expr Val Cont rs}
    (he : ∀ J' : Cont [i32, i32, i32, i32],
      (∀ st, P st → J' (st.1, st.2.1, st.2.2.1, st.2.2.2, ()) m) →
      wp Γ Q X (entry (J', ())) m) :
    wp Γ Q X (.group (sig := [[i32, i32, i32, i32]])
      (fun _ => Blocks.cons (fun p =>
        Expr.jump J (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1, ()))
        Blocks.nil) entry) m :=
  wp_join_state_pure (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ())) P
    (fun _ st h => head_wp_jump (vs := (st.1, st.2.1, st.2.2.1, st.2.2.2, ())) rfl rfl (hJ st h)) he

private theorem wp_ite_arm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {J : Cont [i32, i32, i32, i32]} {P : Val i32 × Val i32 × Val i32 × Val i32 → Prop}
    (a b c d : UInt32) {eElse : Tup Cont [[i32, i32, i32, i32]] → Expr Val Cont rs}
    (hJ : ∀ st, P st → J (st.1, st.2.1, st.2.2.1, st.2.2.2, ()) m)
    (hHit : (a == (b ^^^ 1)) = true →
      P (1#32, a.toBitVec, c.toBitVec ^^^ 1#32, d.toBitVec ^^^ 1#32))
    (hMiss : (a == (b ^^^ 1)) = false → ∀ J' : Cont [i32, i32, i32, i32],
      (∀ st, P st → J' (st.1, st.2.1, st.2.2.1, st.2.2.2, ()) m) →
      wp Γ Q X (eElse (J', ())) m) :
    wp Γ Q X (.group (sig := [[i32, i32, i32, i32]])
      (fun _ => Blocks.cons (fun p =>
        Expr.jump J (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1, ()))
        Blocks.nil) fun J' =>
      Expr.let_ ⟨OpCode.xor i32, (Arg.var b.toBitVec, Arg.imm 1#32, ())⟩ fun nb =>
      Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
        (Arg.var a.toBitVec, Arg.var nb.1, ())⟩ fun mc =>
      Expr.jnz (Arg.var mc.1)
        (Expr.let_ ⟨OpCode.xor i32, (Arg.var c.toBitVec, Arg.imm 1#32, ())⟩ fun nc =>
        Expr.let_ ⟨OpCode.xor i32, (Arg.var d.toBitVec, Arg.imm 1#32, ())⟩ fun nd =>
        Expr.jump J'.1 (Arg.imm 1#32, Arg.var a.toBitVec, Arg.var nc.1, Arg.var nd.1, ()))
        (eElse J')) m := by
  refine wp_fwd_join4 hJ fun J' hJ' => head_wp_xor rfl rfl <| head_wp_cmp_eq rfl rfl <|
    wp_jnz_decide (a.toBitVec = b.toBitVec ^^^ 1#32)
      (by dsimp only [Arg.val]; by_cases h : a.toBitVec = b.toBitVec ^^^ 1#32 <;> simp [h])
      (fun hp => head_wp_xor rfl rfl <| head_wp_xor rfl rfl <| head_wp_jump rfl rfl <|
        hJ' _ (hHit (beq_iff_eq.mpr (UInt32.eq_of_toBitVec_eq hp))))
      (fun hn => hMiss (beq_eq_false_iff_ne.mpr fun h => hn (congrArg UInt32.toBitVec h)) J' hJ')

private theorem wp_load_gate {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aigPtr : Val i64} {idx : Val i32} {v : Val i64} {k : Val i64 → Expr Val Cont rs}
    (hld : loadVal m i64 (aigPtr + idx.setWidth 64 * 8#64) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var idx, ())⟩ fun i64v =>
      Expr.let_ ⟨OpCode.mul i64, (Arg.var i64v.1, Arg.imm 8#64, ())⟩ fun off =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var aigPtr, Arg.var off.1, ())⟩ fun ptr =>
      Expr.load i64 (Arg.var ptr.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load (by dsimp only [Arg.val, Prod.fst]) hld hk

private theorem wp_unpack_gate {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (u v : UInt32) {k : Tup Val [i32] → Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (u.toBitVec, ()) (v.toBitVec, ())) m) :
    wp Γ Q X (Expr.let_ ⟨OpCode.and i64, (Arg.var (packAigGate u v), Arg.imm 4294967295#64, ())⟩
      fun a0 => Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var a0.1, ())⟩ fun b0 =>
      Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 32#32, ())⟩ fun s =>
      Expr.let_ ⟨OpCode.lshr i64, (Arg.var (packAigGate u v), Arg.var s.1, ())⟩ fun a1 =>
      Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var a1.1, ())⟩ fun b1 => k b0 b1) m := by
  refine head_wp_and rfl rfl <| head_wp_trunc rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_lshr_imm rfl sext32_64_32 <|
    head_wp_trunc rfl (by decide) ?_
  dsimp only [Arg.val, Prod.fst]; rw [packAigGate_lo, packAigGate_hi]; exact hk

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
      (x.toBitVec &&& y.toBitVec &&& 1#32 ≠ 0#32) ↔ ((x &&& y &&& 1) != 0) = true := fun _ _ => by
    simp only [bne_iff_ne]
    exact ⟨fun h hz => h (congrArg UInt32.toBitVec hz), fun h hz => h (UInt32.eq_of_toBitVec_eq hz)⟩
  have hld_gate : ∀ (u : UInt32) (hu_lt : (u >>> 1).toNat < g.A + 1 + k)
      (hu_gt : g.A < (u >>> 1).toNat) (hsub : (u >>> 1).toNat - (g.A + 1) < g.nodes.size),
      loadVal m i64 (aigPtr + (u.toBitVec >>> (1 : Nat)).setWidth 64 * 8#64) =
        some (packAigGate (g.nodes[(u >>> 1).toNat - (g.A + 1)]'hsub).1
          (g.nodes[(u >>> 1).toNat - (g.A + 1)]'hsub).2) := fun u hu_lt hu_gt hsub => by
    have haw : (u.toBitVec >>> (1 : Nat)).toNat < aigUsed.length :=
      haig_l ▸ Nat.lt_trans hu_lt (Nat.add_lt_add_left hk _)
    have hidx : g.A + 1 + ((u >>> 1).toNat - (g.A + 1)) = (u.toBitVec >>> (1 : Nat)).toNat :=
      Nat.add_sub_of_le hu_gt
    have hget := haig_w.gate_eq _ hsub; simp only [hidx] at hget
    rw [addr_off_i64, ← hget]; exact loadVal_array64 haw hm
  have hP1 : ∀ {a b d : UInt32}, detectIte g k hk = some (a, b ^^^ 1, d ^^^ 1) →
      P (1#32, a.toBitVec, b.toBitVec ^^^ 1#32, d.toBitVec ^^^ 1#32) := fun h => by
    dsimp only [P]; rw [h]; rfl
  have hP0 (h : detectIte g k hk = none) : P (0#32, 0#32, 0#32, 0#32) := by dsimp only [P]; rw [h]
  have ⟨hln_lt_g, hrn_lt_g⟩ := hwf k hk
  unfold detectIteExpr
  refine wp_join_state_pure (ts := [i32, i32, i32, i32])
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ())) P
    (fun _ st h => by dsimp only [Blocks.get_here]; exact hP_cont st h) fun _ hJ0 => ?_
  refine head_wp_and rfl rfl <| head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <|
    wp_jnz_decide ((g.nodes[k]'hk).1.toBitVec &&& (g.nodes[k]'hk).2.toBitVec &&& 1#32 ≠ 0#32)
      (by dsimp only [Arg.val]
          by_cases h : (g.nodes[k]'hk).1.toBitVec &&& (g.nodes[k]'hk).2.toBitVec &&& 1#32 = 0#32 <;>
            simp [h]) ?_ fun hneg_n => ?_
  · intro hneg_p; have hneg := (h1ne _ _).mp hneg_p
    refine head_wp_lshr_imm rfl (c := 1) rfl <| head_wp_lshr_imm rfl (c := 1) rfl <|
      wp_fwd_join4 hJ0 fun J1 hJ1 => head_wp_cmp_ugt rfl rfl <|
      wp_jnz_decide (g.A < ((g.nodes[k]'hk).1 >>> 1).toNat)
        (by dsimp only [Arg.val]; rw [BitVec.ult, hA]; rfl) ?_ fun hln_le => ?_
    · intro hln_gt; have hln_sub := Nat.lt_trans (Nat.sub_lt_left_of_lt_add hln_gt hln_lt_g) hk
      refine head_wp_cmp_ugt rfl rfl <| wp_jnz_decide (g.A < ((g.nodes[k]'hk).2 >>> 1).toNat)
        (by dsimp only [Arg.val]; rw [BitVec.ult, hA]; rfl) ?_ fun hrn_le => ?_
      · intro hrn_gt; have hrn_sub := Nat.lt_trans (Nat.sub_lt_left_of_lt_add hrn_gt hrn_lt_g) hk
        let l0 := (g.nodes[((g.nodes[k]'hk).1 >>> 1).toNat - (g.A + 1)]'hln_sub).1
        let l1 := (g.nodes[((g.nodes[k]'hk).1 >>> 1).toNat - (g.A + 1)]'hln_sub).2
        let r0 := (g.nodes[((g.nodes[k]'hk).2 >>> 1).toNat - (g.A + 1)]'hrn_sub).1
        let r1 := (g.nodes[((g.nodes[k]'hk).2 >>> 1).toNat - (g.A + 1)]'hrn_sub).2
        have hdet_eq : detectIte g k hk =
            if l0 == (r0 ^^^ 1) then some (l0, l1 ^^^ 1, r1 ^^^ 1)
            else if l0 == (r1 ^^^ 1) then some (l0, l1 ^^^ 1, r0 ^^^ 1)
            else if l1 == (r0 ^^^ 1) then some (l1, l0 ^^^ 1, r1 ^^^ 1)
            else if l1 == (r1 ^^^ 1) then some (l1, l0 ^^^ 1, r0 ^^^ 1) else none := by
          unfold detectIte; dsimp only
          simp only [hneg, ↓reduceIte, hln_gt, hln_sub, hrn_gt, hrn_sub, and_self, ↓reduceDIte]
          dsimp +zetaDelta only [l0, l1, r0, r1]
        dsimp only [Prod.fst]
        refine wp_load_gate (hld_gate _ hln_lt_g hln_gt hln_sub) <|
          wp_load_gate (hld_gate _ hrn_lt_g hrn_gt hrn_sub) <|
          wp_unpack_gate l0 l1 <| wp_unpack_gate r0 r1 ?_
        dsimp only [Prod.fst]
        refine wp_ite_arm l0 r0 l1 r1 hJ1
          (fun hm1 => hP1 (by rw [hdet_eq]; simp only [hm1, ↓reduceIte]))
          fun hm1 _ hJ2 => wp_ite_arm l0 r1 l1 r0 hJ2
          (fun hm2 => hP1 (by rw [hdet_eq]; simp only [hm1, hm2, Bool.false_eq_true, ↓reduceIte]))
          fun hm2 _ hJ3 => wp_ite_arm l1 r0 l0 r1 hJ3
          (fun hm3 => hP1 (by
            rw [hdet_eq]; simp only [hm1, hm2, hm3, Bool.false_eq_true, ↓reduceIte]))
          fun hm3 _ hJ4 => wp_ite_arm l1 r1 l0 r0 hJ4
          (fun hm4 => hP1 (by
            rw [hdet_eq]; simp only [hm1, hm2, hm3, hm4, Bool.false_eq_true, ↓reduceIte]))
          fun hm4 _ hJ5 => head_wp_jump rfl rfl <| hJ5 _ (hP0 (by
            rw [hdet_eq]; simp only [hm1, hm2, hm3, hm4, Bool.false_eq_true, ↓reduceIte]))
      · exact head_wp_jump rfl rfl <| hJ1 _ (hP0 (by
          unfold detectIte; dsimp only
          simp only [hneg, ↓reduceIte, hln_gt, hln_sub, and_self, ↓reduceDIte, hrn_le, false_and]))
    · exact head_wp_jump rfl rfl <| hJ1 _ (hP0 (by
        unfold detectIte; dsimp only; simp only [hneg, ↓reduceIte, hln_le, false_and, ↓reduceDIte]))
  · exact head_wp_jump rfl rfl <| hJ0 _ (hP0 (by
      have hneg := Bool.eq_false_iff.mpr fun h => hneg_n ((h1ne _ _).mpr h)
      unfold detectIte; dsimp only; simp only [hneg, Bool.false_eq_true, ↓reduceIte]))

/-! ## 5. Shared Pure Dimacs-Write Arithmetic & Pass-1/Pass-2 Lemmas -/

private theorem u32_xor1_lsr1_toNat (x : UInt32) :
    ((x ^^^ 1) >>> 1).toNat = (x >>> 1).toNat := congrArg BitVec.toNat (bv32_xor1_shr1 x.toBitVec)

public theorem detectIte_children_lt {g : Aig} (hwf : g.Wf) {k : Nat} (hk : k < g.nodes.size)
    {c t f : UInt32} (hd : detectIte g k hk = some (c, t, f)) :
    (c >>> 1).toNat < g.A + 1 + k ∧ (t >>> 1).toNat < g.A + 1 + k ∧
      (f >>> 1).toNat < g.A + 1 + k := by
  have ⟨hl_lt, hr_lt⟩ := hwf k hk; simp only [detectIte] at hd
  by_cases h0 : (g.nodes[k].1 &&& g.nodes[k].2 &&& 1 != 0) = true
  · simp only [h0, ↓reduceIte] at hd
    by_cases h1 :
        g.A < (g.nodes[k].1 >>> 1).toNat ∧ (g.nodes[k].1 >>> 1).toNat - (g.A + 1) < g.nodes.size
    · simp only [h1, and_self, ↓reduceDIte] at hd
      by_cases h2 :
          g.A < (g.nodes[k].2 >>> 1).toNat ∧ (g.nodes[k].2 >>> 1).toNat - (g.A + 1) < g.nodes.size
      · simp only [h2, and_self, ↓reduceDIte] at hd
        have ⟨hc1l, hc1r⟩ := hwf _ h1.2; have ⟨hc2l, hc2r⟩ := hwf _ h2.2
        have h1l := Nat.lt_trans hc1l (Nat.add_sub_of_le h1.1 ▸ hl_lt)
        have h1r := Nat.lt_trans hc1r (Nat.add_sub_of_le h1.1 ▸ hl_lt)
        have h2l := Nat.lt_trans hc2l (Nat.add_sub_of_le h2.1 ▸ hr_lt)
        have h2r := Nat.lt_trans hc2r (Nat.add_sub_of_le h2.1 ▸ hr_lt)
        rcases hp : g.nodes[(g.nodes[k].1 >>> 1).toNat - (g.A + 1)]'h1.2 with ⟨l0, l1⟩
        rcases hq : g.nodes[(g.nodes[k].2 >>> 1).toNat - (g.A + 1)]'h2.2 with ⟨r0, r1⟩
        simp only [hp, hq] at hd h1l h1r h2l h2r
        have hfin : ∀ {a b d : UInt32}, (a >>> 1).toNat < g.A + 1 + k →
            (b >>> 1).toNat < g.A + 1 + k → (d >>> 1).toNat < g.A + 1 + k →
            some (a, b ^^^ 1, d ^^^ 1) = some (c, t, f) →
            (c >>> 1).toNat < g.A + 1 + k ∧ (t >>> 1).toNat < g.A + 1 + k ∧
              (f >>> 1).toNat < g.A + 1 + k := fun ha hb hd' he => by
          rcases he with ⟨rfl, rfl, rfl⟩; simpa only [u32_xor1_lsr1_toNat] using ⟨ha, hb, hd'⟩
        by_cases c1 : (l0 == r0 ^^^ 1) = true
        · exact hfin h1l h1r h2r (by simpa only [c1, ↓reduceIte] using hd)
        · by_cases c2 : (l0 == r1 ^^^ 1) = true
          · exact hfin h1l h1r h2l (by simpa only [c1, c2, Bool.false_eq_true, ↓reduceIte] using hd)
          · by_cases c3 : (l1 == r0 ^^^ 1) = true
            · exact hfin h1r h1l h2r
                (by simpa only [c1, c2, c3, Bool.false_eq_true, ↓reduceIte] using hd)
            · by_cases c4 : (l1 == r1 ^^^ 1) = true
              · exact hfin h1r h1l h2l
                  (by simpa only [c1, c2, c3, c4, Bool.false_eq_true, ↓reduceIte] using hd)
              · simp only [c1, c2, c3, c4, Bool.false_eq_true, ↓reduceIte] at hd; cases hd
      · simp only [h2, ↓reduceDIte] at hd; cases hd
    · simp only [h1, ↓reduceDIte] at hd; cases hd
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hd; cases hd

private theorem bv32_lsr1_add1_lt {x : UInt32} {bd : Nat}
    (hlt : (x >>> 1).toNat < bd) (hbd : bd < 2 ^ 28) :
    (x.toBitVec >>> (1 : Nat) + 1#32).toNat = (x >>> 1).toNat + 1 ∧
      (x.toBitVec >>> (1 : Nat) + 1#32).toNat < 268435456 := by
  have h1 := Nat.lt_of_le_of_lt hlt hbd
  have hadd : (x.toBitVec >>> (1 : Nat) + 1#32).toNat = (x >>> 1).toNat + 1 := by
    rw [BitVec.toNat_add, show (x.toBitVec >>> (1 : Nat)).toNat = (x >>> 1).toNat from rfl,
      show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (lt32_28 h1)]
  exact ⟨hadd, hadd.symm ▸ h1⟩

public theorem bv32_max_toNat (x y : BitVec 32) :
    (BitVec.ofNat 32 (max x.toNat y.toNat)).toNat = max x.toNat y.toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.max_lt.mpr ⟨x.isLt, y.isLt⟩)]

private theorem bv64_shl_nat (n k : Nat) (hn : n ≤ 10) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (2 ^ k * n) := BitVec.eq_of_toNat_eq <| by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hn (by decide)), Nat.mul_comm]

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
  have hk28 : g.A + 1 + k + 1 < 2 ^ 28 := Nat.lt_of_le_of_lt (Nat.add_le_add_left hk (g.A + 1)) hbd
  have hk0 := Nat.lt_of_le_of_lt (Nat.le_succ _) hk28
  have hv39 := bv32_ofNat_add1_nat (lt32_28 hk28)
  have ⟨hc_val, hc28⟩ := bv32_lsr1_add1_lt hc_lt hk0
  have ⟨ht_val, ht28⟩ := bv32_lsr1_add1_lt ht_lt hk0
  have ⟨hf_val, hf28⟩ := bv32_lsr1_add1_lt hf_lt hk0
  have hmv28 : pass1Mv g msB root (k + 1) < 2 ^ 28 := hmv1 ▸
    Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨hmv_k, hk28⟩,
      hc_val ▸ hc28⟩, ht_val ▸ ht28⟩, hf_val ▸ hf28⟩
  refine ⟨hmv28, BitVec.eq_of_toNat_eq ?_⟩
  rw [bv32_max_toNat, bv32_max_toNat, bv32_max_toNat, bv32_max_toNat, hv39, hc_val, ht_val, hf_val,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt32_28 hmv_k),
    Nat.mod_eq_of_lt (lt32_28 hmv28), hmv1, Nat.max_comm (g.A + 1 + k + 1),
    Nat.max_comm ((c >>> 1).toNat + 1), Nat.max_comm ((t >>> 1).toNat + 1),
    Nat.max_comm ((f >>> 1).toNat + 1)]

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
  have hk28 : g.A + 1 + k + 1 < 2 ^ 28 := Nat.lt_of_le_of_lt (Nat.add_le_add_left hk (g.A + 1)) hbd
  have hk0 := Nat.lt_of_le_of_lt (Nat.le_succ _) hk28
  have hv39 := bv32_ofNat_add1_nat (lt32_28 hk28)
  have ⟨hl0_val, hl028⟩ := bv32_lsr1_add1_lt hl0_lt hk0
  have ⟨hl1_val, hl128⟩ := bv32_lsr1_add1_lt hl1_lt hk0
  have hmv28 : pass1Mv g msB root (k + 1) < 2 ^ 28 := hmv1 ▸
    Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨hmv_k, hk28⟩, hl0_val ▸ hl028⟩, hl1_val ▸ hl128⟩
  refine ⟨hmv28, BitVec.eq_of_toNat_eq ?_⟩
  rw [bv32_max_toNat, bv32_max_toNat, bv32_max_toNat, hv39, hl0_val, hl1_val,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt32_28 hmv_k),
    Nat.mod_eq_of_lt (lt32_28 hmv28), hmv1, Nat.max_comm (g.A + 1 + k + 1),
    Nat.max_comm (((g.nodes[k]'hk).1 >>> 1).toNat + 1),
    Nat.max_comm (((g.nodes[k]'hk).2 >>> 1).toNat + 1)]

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
  have hk28 : g.A + 1 + k + 1 < 2 ^ 28 := Nat.lt_of_le_of_lt (Nat.add_le_add_left hk (g.A + 1)) hbd
  have hk0 := Nat.lt_of_le_of_lt (Nat.le_succ _) hk28
  have hv39 := bv32_ofNat_add1_nat (lt32_28 hk28)
  have ⟨hc_val, hc28⟩ := bv32_lsr1_add1_lt hc_lt hk0
  have ⟨ht_val, ht28⟩ := bv32_lsr1_add1_lt ht_lt hk0
  have ⟨hf_val, hf28⟩ := bv32_lsr1_add1_lt hf_lt hk0
  rw [bv64_shl_nat _ 2 (natToBytes_length_le_10 (hv39 ▸ lt32_28 hk28)),
    bv64_shl_nat _ 2 (natToBytes_length_le_10 (lt32_28 hc28)),
    bv64_shl_nat _ 1 (natToBytes_length_le_10 (lt32_28 ht28)),
    bv64_shl_nat _ 1 (natToBytes_length_le_10 (lt32_28 hf28)),
    hv39, hc_val, ht_val, hf_val, show (26#64 : BitVec 64) = BitVec.ofNat 64 26 from rfl,
    bv64_ofNat_add, bv64_ofNat_add, bv64_ofNat_add, bv64_ofNat_add, bv64_ofNat_add, hbb1]
  congr 1; simp only [Nat.add_assoc]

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
  have hv39 : (BitVec.ofNat 32 (g.A + 1 + k) + 1#32).toNat = g.A + 1 + k + 1 :=
    bv32_ofNat_add1_nat (lt32_28 (Nat.lt_of_le_of_lt (Nat.add_le_add_left hk (g.A + 1)) hbd))
  rw [hv39, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl]
  simp only [bv64_ofNat_add, hbb1]
  rw [Nat.add_assoc (pass1BodyBytes _ _ _ _), Nat.add_assoc (pass1BodyBytes _ _ _ _),
    Nat.add_assoc (_ + 2 + _ + 2)]
  exact congrArg (fun x => BitVec.ofNat 64 (pass1BodyBytes g msB root k + x))
    (and_len_alg _ _ _ _ _)

public theorem pass1_init_eqs (g : Aig) (msB : Array Bool) (root num_atoms : BitVec 32)
    (hnum : num_atoms.toNat = g.A) (hroot : (root >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : g.A + 1 + g.nodes.size < 2 ^ 28) :
    root >>> (1 : Nat) + 1 = BitVec.ofNat 32 (pass1Mv g msB root 0) ∧
    (1 : BitVec 32) = BitVec.ofNat 32 (pass1Nc g msB 0) ∧
    BitVec.ofNat 64 (encodeDimacsLit (litToDimacs { toBitVec := root })).length + 2 =
      BitVec.ofNat 64 (pass1BodyBytes g msB root 0) ∧
    num_atoms + 1 = BitVec.ofNat 32 (g.A + 1 + 0) := by
  have ⟨hmv0, hnc0, _, hbb0⟩ := pass1_zero g msB root
  refine ⟨BitVec.eq_of_toNat_eq ?_, by rw [hnc0]; rfl,
    by rw [hbb0, show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_ofNat_add],
    BitVec.eq_of_toNat_eq ?_⟩
  · rw [hmv0, BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (lt32_28 (Nat.lt_of_le_of_lt hroot hbd))]
  · rw [BitVec.toNat_add, hnum, show (1 : BitVec 32).toNat = 1 from rfl, BitVec.toNat_ofNat,
      Nat.add_zero, Nat.mod_eq_of_lt (lt32_28 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hbd))]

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
      pass1Mv g msB root g.nodes.size := Nat.mod_eq_of_lt (lt32_28 hmv_lt)
  have hnc_to : (BitVec.ofNat 32 (pass1Nc g msB g.nodes.size)).toNat =
      pass1Nc g msB g.nodes.size := Nat.mod_eq_of_lt (lt32_28 hnc_lt)
  have hbb := pass1BodyBytes_lt_pow64 (g := g) (marks := msB) (root := root) hbd (Nat.le_refl _)
  refine ⟨hmv_to.trans hmv_end, hnc_to.trans hnc_end, hdbs_len ▸ Nat.lt_of_le_of_lt
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (natToBytes_length_le_10 (lt32_28 hmv_lt))
      8) (natToBytes_length_le_10 (lt32_28 hnc_lt))) (Nat.le_trans hbb
      (Nat.add_le_add_left (Nat.mul_le_mul_left 40 (Nat.le_of_lt hnc_lt)) 14))) (by decide), ?_⟩
  rw [hmv_to, hnc_to, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    bv64_ofNat_add, bv64_ofNat_add, bv64_ofNat_add, hdbs_len]

public theorem add_c3_assoc (a b c d r : Nat) :
    ((a + b + c + 2) + d) + r = (a + (b + (c + 2))) + (d + r) := by simp only [Nat.add_assoc]

public theorem add_c3_last (a b c r : Nat) :
    (a + b + c + 2) + r = (a + (b + (c + 2))) + r := by simp only [Nat.add_assoc]

public theorem add_c2_assoc (a b d r : Nat) :
    ((a + b + 2) + d) + r = (a + (b + 2)) + (d + r) := by simp only [Nat.add_assoc]

public theorem cur_shift_add {base cur : BitVec 64} {pref : List UInt8} (n : Nat)
    (hcur : cur = base + BitVec.ofNat 64 pref.length) (hlt : cur.toNat + n < 2 ^ 64) :
    (base + BitVec.ofNat 64 (pref.length + n)).toNat = cur.toNat + n := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← hcur]; exact bv64_add_ofNat_toNat hlt

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
