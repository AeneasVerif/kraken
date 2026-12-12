module

public import LeanQbe.T.IL
public import LeanQbe.T.Ops
public import LeanQbe.T.WP
public import LeanQbe.T.Flat
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.CT.SmoothCT
import LeanQbe.T.WPLemmas

/-!
# Milestone 4 Benchmark Source Programs, `Func.wp` & `Func.IsSmoothCT` Specifications

Target-neutral PHOAS definitions (unexposed proof-only bodies), first-order `TFlat` reifications,
well-formedness proofs, SmoothCT (`Func.IsSmoothCT`) contracts, and total-correctness `Func.wp`
functional specifications for `addMul32` and `sumArray32`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Rv32.Examples

open LeanQbe.T
open LeanQbe.T.CT
open Std.ExtHashMap

/-! ## Shared Empty Call Environment and 32-Bit Array Predicate -/

/-- Empty call environment (neither benchmark performs function calls). -/
public abbrev emptyEnv : Env := fun _ _ _ _ _ _ _ => False

/-- Consecutive 32-bit little-endian words starting at `base` (alias for `array (t := i32)`). -/
public abbrev array32 (base : BitVec 64) (xs : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i32) base xs

/-! ## Program 1: `addMul32` (`[i32, i32, i32] → [i32]`) -/

/-- PHOAS body of `addMul32(a, b, c) = a * b + c` (kept unexposed; `.olean` exports only header). -/
public def addMul32Body : Func [i32, i32, i32] [i32] :=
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

/-- Secret inputs to `addMul32`: all three 32-bit operands `(a, b, c)` and heap `m`. -/
public structure AddMul32Sec where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  m : Mem 64

public theorem addMul32_toTFlat :
    toTFlat (addMul32Fn.body K KL (Tup.levels addMul32Fn.as 0)) addMul32Fn.as.length 0 =
      addMul32Flat := by
  rfl

public theorem addMul32Flat_wfCheck :
    addMul32Flat.wfCheck (pushTypes addMul32Fn.as []) [] = true := by
  rfl

public theorem addMul32Flat_noHlt : addMul32Flat.noHlt = true := by
  rfl

public theorem addMul32_denoteFunc :
    denoteFunc (as := addMul32Fn.as) addMul32Flat = addMul32Fn.body := by
  rfl

public theorem addMul32Fn_wf : addMul32Fn.Wf :=
  Func.wf_of_reify rfl

/-- Source SmoothCT specification for `addMul32Fn.body`: zero branches, zero memory accesses,
public leakage `[.retFn]`. -/
public theorem addMul32_isSmoothCT :
    Func.IsSmoothCT (Pub := Unit) (Sec := AddMul32Sec) .portable WpEnvG.empty addMul32Fn.body
      (fun _ sec => (sec.a, sec.b, sec.c, ()))
      (fun _ sec => sec.m)
      (fun _ _ => True)
      (fun _ sec rets m' => rets.1 = sec.a * sec.b + sec.c ∧ m' = sec.m)
      (fun _ => [.retFn]) := by
  intro _ ⟨a, b, c, m⟩ tr₀ _
  change wpGen (ObsSem.ctDefault .portable) WpEnvG.empty _ _
    (addMul32Body Val (ContG LeakTrace) (a, b, c, ())) m tr₀
  dsimp only [addMul32Body, wpGen, ObsSem.ctDefault, Op.wp, OpCode.wp, op2, vals, Arg.val, lift2,
    Ty.hasFloat, OpCode.leakEvents]
  exact ⟨⟨rfl, rfl⟩, by simp⟩

/-- Total-correctness `Func.wp` specification for `addMul32`. -/
public theorem addMul32_wp (a b c : BitVec 32) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hQ : Q (a * b + c, ()) m) :
    Func.wp (fun _ _ _ _ _ _ _ => False) addMul32Fn.body (a, b, c, ()) m Q X := by
  dsimp only [Func.wp, addMul32Fn, addMul32Body, wp, Op.wp, OpCode.wp, op2, vals, Arg.val,
    lift2, Ty.hasFloat, ite_false]
  exact hQ

/-! ## Program 2: `sumArray32` (`[i32, i32] → [i32]`) -/

/-- PHOAS body of `sumArray32(arrPtr, len)` (kept unexposed; `.olean` exports only header). -/
public def sumArray32Body : Func [i32, i32] [i32] :=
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

/-- Public inputs to `sumArray32`: base pointer `arrPtr` and element count `len`. -/
public structure SumArray32Pub where
  arrPtr : BitVec 32
  len    : Nat

/-- Secret inputs to `sumArray32`: the 32-bit word array `xs` and memory `m`. -/
public structure SumArray32Sec where
  xs : List (BitVec 32)
  m  : Mem 64

/-- Public source leakage trace suffix of `sumArray32` from index `k` with `rem` elements left. -/
@[expose] public def sumArray32LoopLeak (arrPtr : BitVec 32) : Nat → Nat → LeakTrace
  | _, 0 => [.branch false, .retFn]
  | k, rem + 1 =>
    .branch true ::
    .load i32 (arrPtr.zeroExtend 64 + BitVec.ofNat 64 (4 * k)) ::
    sumArray32LoopLeak arrPtr (k + 1) rem

/-- Full public source leakage trace of `sumArray32(arrPtr, len)` (independent of `xs`). -/
@[expose] public def sumArray32PubLeak (arrPtr : BitVec 32) (len : Nat) : LeakTrace :=
  sumArray32LoopLeak arrPtr 0 len

public theorem sumArray32_toTFlat :
    toTFlat (sumArray32Fn.body K KL (Tup.levels sumArray32Fn.as 0)) sumArray32Fn.as.length 0 =
      sumArray32Flat := by
  rfl

public theorem sumArray32Flat_wfCheck :
    sumArray32Flat.wfCheck (pushTypes sumArray32Fn.as []) [] = true := by
  rfl

public theorem sumArray32Flat_noHlt : sumArray32Flat.noHlt = true := by
  rfl

public theorem sumArray32_denoteFunc :
    denoteFunc (as := sumArray32Fn.as) sumArray32Flat = sumArray32Fn.body := by
  rfl

public theorem sumArray32Fn_wf : sumArray32Fn.Wf :=
  Func.wf_of_reify rfl

private theorem wpGen_loop1_sum {W : Type} {S : ObsSem W} {Γ : WpEnvG W} {rs ts : List Ty}
    {Q : PostG W rs} {X : XPostG W}
    (body : ContG W ts → Tup Val ts → Expr Val (ContG W) rs)
    (init : ContG W ts → Expr Val (ContG W) rs)
    (I : Nat → Tup Val ts → Mem 64 → W → Prop)
    (hstep : ∀ J : ContG W ts, ∀ n xs m w,
      (∀ n' xs' m' w', n' < n → I n' xs' m' w' → J xs' m' w') →
      I n xs m w → wpGen S Γ Q X (body J xs) m w)
    {m : Mem 64} {w : W}
    (hinit : ∀ J : ContG W ts, (∀ n xs m w, I n xs m w → J xs m w) →
      wpGen S Γ Q X (init J) m w) :
    wpGen S Γ Q X (loop1 body init) m w := by
  intro (J, ()) ⟨hJ, _⟩
  apply hinit J
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs m' w' hI
    exact hJ xs m' w'
      (hstep J n xs m' w' (fun n' xs' m'' w'' hlt hI' => ih n' hlt xs' m'' w'' hI') hI)

private theorem sumArray32_elemAddr (arrPtr : BitVec 32) {k : Nat}
    (hk : arrPtr.toNat + 4 * k < 2 ^ 32) :
    (arrPtr + (BitVec.ofNat 32 k <<< ((2#32).toNat % 32))).setWidth 64 =
      arrPtr.zeroExtend 64 + BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  have hshl : (BitVec.ofNat 32 k <<< ((2#32).toNat % 32)).toNat = 4 * k := by
    change ((BitVec.ofNat 32 k) <<< 2).toNat = 4 * k
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), show k <<< 2 = 4 * k by omega,
      Nat.mod_eq_of_lt (by omega)]
  have hadd32 : (arrPtr + (BitVec.ofNat 32 k <<< ((2#32).toNat % 32))).toNat =
      arrPtr.toNat + 4 * k := by
    rw [BitVec.toNat_add, hshl, Nat.mod_eq_of_lt hk]
  rw [BitVec.toNat_setWidth, hadd32]
  simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : arrPtr.toNat + 4 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : arrPtr.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : arrPtr.toNat + 4 * k < 2 ^ 64)]

/-- General SmoothCT specification for `sumArray32Fn.body` parameterized over any `prof` and `Γ`. -/
public theorem sumArray32_isSmoothCT_gen (prof : DoitProfile) (Γ : WpEnvG LeakTrace) :
    Func.IsSmoothCT (Pub := SumArray32Pub) (Sec := SumArray32Sec) prof Γ sumArray32Fn.body
      (fun pub _ => (pub.arrPtr, BitVec.ofNat 32 pub.len, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.xs.length = pub.len ∧
        pub.arrPtr.toNat + 4 * pub.len < 2 ^ 32 ∧
        ∃ R64, sec.m =⋆ array (t := i32) (pub.arrPtr.zeroExtend 64) sec.xs ⋆ R64)
      (fun _ sec rets m' => rets.1 = sec.xs.foldl (· + ·) 0#32 ∧ m' = sec.m)
      (fun pub => sumArray32PubLeak pub.arrPtr pub.len) := by
  rintro ⟨arrPtr, len⟩ ⟨xs, m⟩ tr₀ ⟨hlen_eq, hbound, R64, hmem⟩
  dsimp only at hlen_eq hbound hmem
  change wpGen (ObsSem.ctDefault prof) Γ _ _
    (sumArray32Body Val (ContG LeakTrace) (arrPtr, BitVec.ofNat 32 len, ())) m tr₀
  dsimp only [sumArray32Body]
  have hlen32 : len < 2 ^ 32 := by omega
  refine wpGen_loop1_sum (ts := [i32, i32]) _ _
    (fun rem (iv, acc, ()) m' tr =>
      m' = m ∧ ∃ k : Nat, k ≤ len ∧ rem = len - k ∧
        iv = BitVec.ofNat 32 k ∧
        tr ++ sumArray32LoopLeak arrPtr k rem = tr₀ ++ sumArray32PubLeak arrPtr len ∧
        (xs.drop k).foldl (· + ·) acc = xs.foldl (· + ·) 0#32)
    ?_ ?_
  · rintro J rem ⟨iv, acc, ⟨⟩⟩ m' tr hJ ⟨hmEq, k, hk_le, rfl, rfl, htr, hfold⟩
    subst m'
    change wpGen (ObsSem.ctDefault prof) Γ _ _
      (.jnz (.var ((BitVec.ofNat 32 k).ult (BitVec.ofNat 32 len))) _ _) m (tr ++ [])
    rw [List.append_nil]
    change (((BitVec.ofNat 32 k).ult (BitVec.ofNat 32 len) = true → _) ∧
            ((BitVec.ofNat 32 k).ult (BitVec.ofNat 32 len) = false → _))
    have hk_toNat : (BitVec.ofNat 32 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlen_toNat : (BitVec.ofNat 32 len).toNat = len := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen32]
    constructor
    · intro hlt_true
      have hk_lt : k < len := by simpa [BitVec.ult, hk_toNat, hlen_toNat] using hlt_true
      have hk_xs : k < xs.length := by omega
      have hrem_eq : len - k = (len - (k + 1)) + 1 := by omega
      change wpGen (ObsSem.ctDefault prof) Γ _ _ _ m
        ((((tr ++ [.branch ((BitVec.ofNat 32 k).ult (BitVec.ofNat 32 len))]) ++ []) ++ []) ++ [])
      rw [hlt_true]; simp only [List.append_nil]
      have haddr := sumArray32_elemAddr arrPtr (k := k) (by omega)
      have hload : loadVal m i32
          ((arrPtr + (BitVec.ofNat 32 k <<< ((2#32).toNat % 32))).setWidth 64) =
          some xs[k] := by
        rw [haddr]; exact loadVal_array (t := i32) (by decide) hk_xs hmem
      refine ⟨xs[k], hload, ?_⟩
      change J (BitVec.ofNat 32 k + 1#32, acc + xs[k], ()) m
        ((((tr ++ [.branch true]) ++ [.load i32 _]) ++ []) ++ [])
      simp only [List.append_nil]
      dsimp only [Arg.val, lift2]
      rw [haddr]
      have hsucc : BitVec.ofNat 32 k + 1#32 = BitVec.ofNat 32 (k + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 32)]
      have htr' :
          ((tr ++ [.branch true]) ++
            [.load i32 (arrPtr.zeroExtend 64 + BitVec.ofNat 64 (4 * k))]) ++
            sumArray32LoopLeak arrPtr (k + 1) (len - (k + 1)) =
          tr₀ ++ sumArray32PubLeak arrPtr len := by
        rw [hrem_eq] at htr
        dsimp only [sumArray32LoopLeak] at htr
        simpa [List.append_assoc] using htr
      have hfold' : (xs.drop (k + 1)).foldl (· + ·) (acc + xs[k]) = xs.foldl (· + ·) 0#32 := by
        rw [← List.foldl_cons, ← List.drop_eq_getElem_cons hk_xs]; exact hfold
      exact hJ (len - (k + 1)) (BitVec.ofNat 32 k + 1#32, acc + xs[k], ()) m _
        (by omega) ⟨rfl, k + 1, by omega, rfl, hsucc, htr', hfold'⟩
    · intro hlt_false
      have hk_eq : k = len := by
        have hnot : ¬ k < len := by simpa [BitVec.ult, hk_toNat, hlen_toNat] using hlt_false
        omega
      subst k
      change (acc = xs.foldl (· + ·) 0#32 ∧ m = m) ∧
        ((tr ++ [.branch ((BitVec.ofNat 32 len).ult (BitVec.ofNat 32 len))]) ++ [.retFn]) =
          tr₀ ++ sumArray32PubLeak arrPtr len
      rw [hlt_false]
      rw [Nat.sub_self] at htr
      dsimp only [sumArray32LoopLeak] at htr
      have hdrop : xs.drop len = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop, List.foldl_nil] at hfold
      exact ⟨⟨hfold, rfl⟩, by simpa [List.append_assoc] using htr⟩
  · intro J hJ
    change J (0#32, 0#32, ()) m tr₀
    exact hJ len (0#32, 0#32, ()) m tr₀ ⟨rfl, 0, Nat.zero_le _, by simp, rfl, rfl, rfl⟩

/-- Source SmoothCT specification for `sumArray32Fn.body` under `.portable` and `WpEnvG.empty`. -/
public theorem sumArray32_isSmoothCT :
    Func.IsSmoothCT (Pub := SumArray32Pub) (Sec := SumArray32Sec)
      .portable WpEnvG.empty sumArray32Fn.body
      (fun pub _ => (pub.arrPtr, BitVec.ofNat 32 pub.len, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.xs.length = pub.len ∧
        pub.arrPtr.toNat + 4 * pub.len < 2 ^ 32 ∧
        ∃ R64, sec.m =⋆ array (t := i32) (pub.arrPtr.zeroExtend 64) sec.xs ⋆ R64)
      (fun _ sec rets m' => rets.1 = sec.xs.foldl (· + ·) 0#32 ∧ m' = sec.m)
      (fun pub => sumArray32PubLeak pub.arrPtr pub.len) :=
  sumArray32_isSmoothCT_gen .portable WpEnvG.empty

/-- General-postcondition `Func.wp` specification for `sumArray32`, projected from
`sumArray32_isSmoothCT_gen`. -/
public theorem sumArray32_wp_post (arrPtr : BitVec 32) (xs : List (BitVec 32))
    (hbound : arrPtr.toNat + 4 * xs.length < 2 ^ 32)
    (m : Mem 64) (R : Mem 64 → Prop) (Q : Post [i32]) (X : XPost)
    (hmem : m =⋆ array (t := i32) (arrPtr.zeroExtend 64) xs ⋆ R)
    (hQ : Q (xs.foldl (· + ·) 0#32, ()) m) :
    Func.wp (fun _ _ _ _ _ _ _ => False) sumArray32Fn.body
      (arrPtr, BitVec.ofNat 32 xs.length, ()) m Q X := by
  have hwp0 := (sumArray32_isSmoothCT_gen .portable (WpEnvG.ignoreTrace emptyEnv)).to_wp
    sumArray32Fn_wf (pub := ⟨arrPtr, xs.length⟩) (sec := ⟨xs, m⟩) ⟨rfl, hbound, R, hmem⟩
  exact wp_mono (fun ⟨res, ⟨⟩⟩ m' ⟨hr, hm⟩ => by subst hm; subst hr; exact hQ)
    (fun _ _ _ _ => False.elim) _ m hwp0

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
