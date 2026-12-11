module

public import LeanQbe.T.IL
public import LeanQbe.T.Ops
public import LeanQbe.T.WP
public import LeanQbe.T.Flat
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.MemLemmas

/-!
# Milestone 4 Benchmark Source Programs and `LeanQbe.T.Func.wp` Specifications

Target-neutral PHOAS definitions, first-order `TFlat` reifications, well-formedness proofs, and
total-correctness `Func.wp` functional specifications for two concrete RV32IM benchmark programs:

1. `addMul32 : [i32, i32, i32] → [i32]` — computes `a * b + c` (zero memory accesses, exercises
   `MUL`, `ADD`, and multi-argument ILP32 calling convention).
2. `sumArray32 : [i32, i32] → [i32]` — sums `len` consecutive 32-bit little-endian words starting
   at `arrPtr`, performing all pointer arithmetic in 32-bit `i32` and zero-extending to `i64`
   immediately before `.load i32` (strictly adhering to the RV32 pointer-only `i64` rule).
-/

set_option autoImplicit false

namespace LeanQbe.T.Rv32.Examples

open LeanQbe.T
open Std.ExtHashMap

/-! ## Shared Empty Call Environment and 32-Bit Array Predicate -/

/-- Empty call environment (neither benchmark performs function calls). -/
public abbrev emptyEnv : Env := fun _ _ _ _ _ _ _ => False

/-- Consecutive 32-bit little-endian words starting at `base` (alias for `array (t := i32)`). -/
public abbrev array32 (base : BitVec 64) (xs : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i32) base xs

/-! ## Program 1: `addMul32` (`[i32, i32, i32] → [i32]`) -/

/-- PHOAS body of `addMul32(a, b, c) = a * b + c`. -/
@[expose] public def addMul32Body : Func [i32, i32, i32] [i32] :=
  fun _ _ (a, b, c, ()) =>
    .let_ (op2 (.mul i32) (.var a) (.var b)) fun (prod, ()) =>
    .let_ (op2 (.add i32) (.var prod) (.var c)) fun (sum, ()) =>
    .ret (.var sum, ())

/-- Named typed IR function `addMul32`. -/
@[expose] public def addMul32Fn : Fn :=
  { name := "addMul32"
    as := [i32, i32, i32]
    rs := [i32]
    body := addMul32Body }

/-- First-order de Bruijn `TFlat` representation of `addMul32`. -/
@[expose] public def addMul32Flat : TFlat [i32] :=
  .let_ (op2 (.mul i32) (.var 2) (.var 1)) <|
  .let_ (op2 (.add i32) (.var 0) (.var 1)) <|
  .ret (.var 0, ())

public theorem addMul32_toTFlat :
    toTFlat (addMul32Fn.body K KL (Tup.levels addMul32Fn.as 0)) addMul32Fn.as.length 0 =
      addMul32Flat :=
  rfl

public theorem addMul32Flat_wfCheck :
    addMul32Flat.wfCheck (pushTypes addMul32Fn.as []) [] = true :=
  rfl

public theorem addMul32Flat_noHlt : addMul32Flat.noHlt = true :=
  rfl

public theorem addMul32_denoteFunc :
    denoteFunc (as := addMul32Fn.as) addMul32Flat = addMul32Fn.body :=
  rfl

public theorem addMul32Fn_wf : addMul32Fn.Wf :=
  Func.wf_of_reify rfl

/-- Total-correctness `Func.wp` specification for `addMul32`. -/
public theorem addMul32_wp (a b c : BitVec 32) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hQ : Q (a * b + c, ()) m) :
    Func.wp (fun _ _ _ _ _ _ _ => False) addMul32Fn.body (a, b, c, ()) m Q X := by
  dsimp only [Func.wp, addMul32Fn, addMul32Body, wp, Op.wp, OpCode.wp, op2, vals, Arg.val,
    lift2, Ty.hasFloat, ite_false]
  exact hQ

/-! ## Program 2: `sumArray32` (`[i32, i32] → [i32]`) -/

/-- PHOAS body of `sumArray32(arrPtr, len)`:
accumulates `acc := acc + load i32 (zext 32 64 (arrPtr + (i <<< 2)))` while `i <u len`. -/
@[expose] public def sumArray32Body : Func [i32, i32] [i32] :=
  fun _ _ (arrPtr, len, ()) =>
    loop1 (ts := [i32, i32])
      (fun lp (i, acc, ()) =>
        .let_ (op2 (.cmp .ult i32) (.var i) (.var len)) fun (cond, ()) =>
        .jnz (.var cond)
          (.let_ (op2 (.shl i32) (.var i) (.imm 2#32)) fun (off, ()) =>
           .let_ (op2 (.add i32) (.var arrPtr) (.var off)) fun (ptr32, ()) =>
           .let_ (op1 (.zext 32 64) (.var ptr32)) fun (ptr64, ()) =>
           .load i32 (.var ptr64) fun elem =>
           .let_ (op2 (.add i32) (.var acc) (.var elem)) fun (acc', ()) =>
           .let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
           .jump lp (.var i', .var acc', ()))
          (.ret (.var acc, ())))
      (fun lp => .jump lp (.imm 0#32, .imm 0#32, ()))

/-- Named typed IR function `sumArray32`. -/
@[expose] public def sumArray32Fn : Fn :=
  { name := "sumArray32"
    as := [i32, i32]
    rs := [i32]
    body := sumArray32Body }

/-- First-order de Bruijn `TFlat` representation of `sumArray32`. -/
@[expose] public def sumArray32Flat : TFlat [i32] :=
  .group (sig := [[i32, i32]])
    (.cons
      (.let_ (op2 (.cmp .ult i32) (.var 1) (.var 2)) <|
       .jnz (.var 0)
         (.let_ (op2 (.shl i32) (.var 2) (.imm 2#32)) <|
          .let_ (op2 (.add i32) (.var 5) (.var 0)) <|
          .let_ (op1 (.zext 32 64) (.var 0)) <|
          .load i32 (.var 0) <|
          .let_ (op2 (.add i32) (.var 5) (.var 0)) <|
          .let_ (op2 (.add i32) (.var 7) (.imm 1#32)) <|
          .jump (ts := [i32, i32]) 0 (.var 0, .var 1, ()))
         (.ret (.var 1, ())))
      .nil)
    (.jump (ts := [i32, i32]) 0 (.imm 0#32, .imm 0#32, ()))

public theorem sumArray32_toTFlat :
    toTFlat (sumArray32Fn.body K KL (Tup.levels sumArray32Fn.as 0)) sumArray32Fn.as.length 0 =
      sumArray32Flat :=
  rfl

public theorem sumArray32Flat_wfCheck :
    sumArray32Flat.wfCheck (pushTypes sumArray32Fn.as []) [] = true :=
  rfl

public theorem sumArray32Flat_noHlt : sumArray32Flat.noHlt = true :=
  rfl

public theorem sumArray32_denoteFunc :
    denoteFunc (as := sumArray32Fn.as) sumArray32Flat = sumArray32Fn.body :=
  rfl

public theorem sumArray32Fn_wf : sumArray32Fn.Wf :=
  Func.wf_of_reify rfl

/-- Pointer arithmetic lemma: when `arrPtr + 4 * k < 2^32`, 32-bit `arrPtr + (k <<< 2)`
zero-extended to 64 bits equals `arrPtr.zeroExtend 64 + BitVec.ofNat 64 (4 * k)`. -/
private theorem sumArray32_elemAddr (arrPtr : BitVec 32) {k : Nat}
    (hk : arrPtr.toNat + 4 * k < 2 ^ 32) :
    (arrPtr + (BitVec.ofNat 32 k <<< ((2#32).toNat % 32))).setWidth 64 =
      arrPtr.zeroExtend 64 + BitVec.ofNat 64 (i32.bytes * k) := by
  apply BitVec.eq_of_toNat_eq
  have hshl : (BitVec.ofNat 32 k <<< ((2#32).toNat % 32)).toNat = 4 * k := by
    change ((BitVec.ofNat 32 k) <<< 2).toNat = 4 * k
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have hk32 : k < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hk32, show k <<< 2 = 4 * k by omega, Nat.mod_eq_of_lt (by omega)]
  have hadd32 : (arrPtr + (BitVec.ofNat 32 k <<< ((2#32).toNat % 32))).toNat =
      arrPtr.toNat + 4 * k := by
    rw [BitVec.toNat_add, hshl, Nat.mod_eq_of_lt hk]
  have hbytes : i32.bytes = 4 := rfl
  rw [BitVec.toNat_setWidth, hadd32]
  simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    hbytes]
  have hlt64 : arrPtr.toNat + 4 * k < 2 ^ 64 := by omega
  have ha64 : arrPtr.toNat < 2 ^ 64 := by omega
  have h4k64 : 4 * k < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt h4k64,
    Nat.mod_eq_of_lt hlt64]

/-- General-postcondition `Func.wp` specification for `sumArray32`, proved via a `loop1`
invariant on the remaining suffix `xs.drop k`. -/
public theorem sumArray32_wp_post (arrPtr : BitVec 32) (xs : List (BitVec 32))
    (hbound : arrPtr.toNat + 4 * xs.length < 2 ^ 32)
    (m : Mem 64) (R : Mem 64 → Prop) (Q : Post [i32]) (X : XPost)
    (hmem : m =⋆ array (t := i32) (arrPtr.zeroExtend 64) xs ⋆ R)
    (hQ : Q (xs.foldl (· + ·) 0#32, ()) m) :
    Func.wp (fun _ _ _ _ _ _ _ => False) sumArray32Fn.body
      (arrPtr, BitVec.ofNat 32 xs.length, ()) m Q X := by
  change wp emptyEnv Q X (sumArray32Body Val Cont (arrPtr, BitVec.ofNat 32 xs.length, ())) m
  dsimp only [sumArray32Body]
  have hlen32 : xs.length < 2 ^ 32 := by omega
  refine wp_loop1 (ts := [i32, i32]) _ _ (fun n (iv, acc, ()) m' =>
      m' = m ∧ ∃ k : Nat, k ≤ xs.length ∧ n = xs.length - k ∧
        iv = BitVec.ofNat 32 k ∧
        (xs.drop k).foldl (· + ·) acc = xs.foldl (· + ·) 0#32) ?_ ?_
  · rintro J n ⟨iv, acc, ⟨⟩⟩ m' hJ ⟨hm_eq, k, hk_le, rfl, rfl, hfold⟩
    subst m'
    rw [wp_let_op2]
    dsimp only [OpCode.wp, Ty.hasFloat, ite_false, liftCmp, CmpOp.evalBits, Arg.val]
    rw [wp_jnz]
    have hk_toNat : (BitVec.ofNat 32 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlen_toNat : (BitVec.ofNat 32 xs.length).toNat = xs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen32]
    constructor
    · intro hlt_true
      have hk_lt : k < xs.length := by
        simpa [BitVec.ult, hk_toNat, hlen_toNat] using hlt_true
      rw [wp_let_op2]
      dsimp only [OpCode.wp, Ty.hasFloat, ite_false, lift2, Arg.val]
      rw [wp_let_op2]
      dsimp only [OpCode.wp, Ty.hasFloat, ite_false, lift2, Arg.val]
      rw [wp_let_op1]
      dsimp only [OpCode.wp, Arg.val]
      rw [wp_load]
      dsimp only [Arg.val]
      have haddr :
          (arrPtr + (BitVec.ofNat 32 k <<< ((2#32).toNat % 32))).setWidth 64 =
            arrPtr.zeroExtend 64 + BitVec.ofNat 64 (i32.bytes * k) :=
        sumArray32_elemAddr arrPtr (by omega)
      have hload : loadVal m i32
          ((arrPtr + (BitVec.ofNat 32 k <<< ((2#32).toNat % 32))).setWidth 64) =
          some xs[k] := by
        rw [haddr]
        exact loadVal_array (t := i32) (by decide) hk_lt hmem
      refine ⟨xs[k], hload, ?_⟩
      rw [wp_let_op2]
      dsimp only [OpCode.wp, Ty.hasFloat, ite_false, lift2, Arg.val]
      rw [wp_let_op2]
      dsimp only [OpCode.wp, Ty.hasFloat, ite_false, lift2, Arg.val]
      rw [wp_jump]
      dsimp only [vals, Arg.val]
      have hfold' : (xs.drop (k + 1)).foldl (· + ·) (acc + xs[k]) = xs.foldl (· + ·) 0#32 := by
        rw [← List.foldl_cons, ← List.drop_eq_getElem_cons hk_lt]
        exact hfold
      have hsucc : BitVec.ofNat 32 k + 1#32 = BitVec.ofNat 32 (k + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 32)]
      exact hJ (xs.length - (k + 1)) (BitVec.ofNat 32 k + 1#32, acc + xs[k], ()) m (by omega)
        ⟨rfl, k + 1, by omega, rfl, hsucc, hfold'⟩
    · intro hlt_false
      have hk_eq : k = xs.length := by
        have hnot : ¬ k < xs.length := by
          simpa [BitVec.ult, hk_toNat, hlen_toNat] using hlt_false
        omega
      rw [wp_ret]
      dsimp only [vals, Arg.val]
      subst hk_eq
      rw [List.drop_length, List.foldl_nil] at hfold
      rwa [hfold]
  · intro J hJ
    rw [wp_jump]
    dsimp only [vals, Arg.val]
    exact hJ xs.length (0#32, 0#32, ()) m ⟨rfl, 0, Nat.zero_le _, by simp, rfl, rfl⟩

/-- Total-correctness `Func.wp` specification for `sumArray32`. -/
public theorem sumArray32_wp (arrPtr : BitVec 32) (xs : List (BitVec 32))
    (hbound : arrPtr.toNat + 4 * xs.length < 2 ^ 32)
    (m : Mem 64) (R : Mem 64 → Prop) (X : XPost)
    (hmem : m =⋆ array (t := i32) (arrPtr.zeroExtend 64) xs ⋆ R) :
    Func.wp (fun _ _ _ _ _ _ _ => False) sumArray32Fn.body
      (arrPtr, BitVec.ofNat 32 xs.length, ()) m
      (fun (res, ()) m' => res = xs.foldl (· + ·) 0#32 ∧ m' = m) X :=
  sumArray32_wp_post arrPtr xs hbound m R _ X hmem ⟨rfl, rfl⟩

/-! ## Axiom Hygiene Checks (`≤ std3`) -/

/-- info: 'LeanQbe.T.Rv32.Examples.addMul32Fn_wf' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms LeanQbe.T.Rv32.Examples.addMul32Fn_wf

/-- info:
'LeanQbe.T.Rv32.Examples.addMul32_toTFlat' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.addMul32_toTFlat

/-- info:
'LeanQbe.T.Rv32.Examples.addMul32_wp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.addMul32_wp

/-- info:
'LeanQbe.T.Rv32.Examples.sumArray32Fn_wf' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.sumArray32Fn_wf

/-- info:
'LeanQbe.T.Rv32.Examples.sumArray32_toTFlat' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.sumArray32_toTFlat

/-- info:
'LeanQbe.T.Rv32.Examples.sumArray32_wp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.sumArray32_wp

end LeanQbe.T.Rv32.Examples
