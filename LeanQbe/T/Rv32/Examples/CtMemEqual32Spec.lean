/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Ops
public import LeanQbe.T.WP
public import LeanQbe.T.Flat
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.CT.SmoothCT

/-!
# Constant-Time `ct_memequal32` (`ct.pdf` §8.1) Source Spec & SmoothCT Proof

Target-neutral PHOAS definition, first-order `TFlat` reification, well-formedness proof,
single-copy SmoothCT (`Func.IsSmoothCT`) functional + leakage-independence proof, standard
`Func.wp` projection, and two-run noninterference corollary for `ctMemEqual32`.

`ctMemEqual32(xPtr : i64, yPtr : i64, n : i32) : [i32]` compares two 32-bit word arrays
`xs, ys : List (BitVec 32)` of public length `n` in constant time:
* Performs all pointer arithmetic in 32-bit `i32` (via `trunc 64 32` / `add i32` / `zext 32 64`)
  strictly adhering to the RV32IM pointer-only `i64` whitelist.
* Accumulates `acc := acc | (w1 ^ w2)` across all `n` words with no secret-dependent branches and
  no variable-latency operations (`udiv`/`sdiv`/`urem`/`srem`).
* Computes the final boolean-to-word result branchlessly via `cmp .eq i32` + `select i32`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Rv32.Examples

open LeanQbe.T
open LeanQbe.T.CT
open Std.ExtHashMap

@[expose] public section

/-! ## Public / Secret Input Partition and Deterministic Public Leakage Trace -/

/-- Public inputs to `ctMemEqual32`: array base pointers `(xPtr, yPtr)` and word count `n`. -/
structure CtMemEqual32Pub where
  xPtr : BitVec 64
  yPtr : BitVec 64
  n : Nat

/-- Secret inputs to `ctMemEqual32`: the two 32-bit word arrays `xs, ys` and memory `m`. -/
structure CtMemEqual32Sec where
  xs : List (BitVec 32)
  ys : List (BitVec 32)
  m : Mem 64

/-- Validity precondition linking public pointers/length to secret arrays stored in `m`.
Allows arbitrary aliasing between `xs` and `ys` (including `xPtr = yPtr`) since `ctMemEqual32`
is read-only. -/
def CtMemEqual32Valid (pub : CtMemEqual32Pub) (sec : CtMemEqual32Sec) : Prop :=
  sec.xs.length = pub.n ∧
  sec.ys.length = pub.n ∧
  pub.xPtr.toNat + 4 * pub.n < 2 ^ 32 ∧
  pub.yPtr.toNat + 4 * pub.n < 2 ^ 32 ∧
  (∃ Rx, sec.m =⋆ array (t := i32) pub.xPtr sec.xs ⋆ Rx) ∧
  (∃ Ry, sec.m =⋆ array (t := i32) pub.yPtr sec.ys ⋆ Ry)

/-- Functional postcondition of `ctMemEqual32`: returns `1#32` iff `xs == ys`, else `0#32`,
leaving memory completely unmodified. -/
def CtMemEqual32Post (_ : CtMemEqual32Pub) (sec : CtMemEqual32Sec)
    (rets : Tup Val [i32]) (m' : Mem 64) : Prop :=
  rets.1 = (if sec.xs == sec.ys then 1#32 else 0#32) ∧ m' = sec.m

/-- Public leakage trace suffix emitted by `ctMemEqual32` starting at iteration `k` with `rem`
iterations remaining. -/
def ctMemEqual32LoopLeak (xPtr yPtr : BitVec 64) : Nat → Nat → LeakTrace
  | _, 0 => [.branch false, .retFn]
  | k, rem + 1 =>
      .branch true ::
      .load i32 (xPtr + BitVec.ofNat 64 (4 * k)) ::
      .load i32 (yPtr + BitVec.ofNat 64 (4 * k)) ::
      ctMemEqual32LoopLeak xPtr yPtr (k + 1) rem

/-- Full deterministic public leakage trace of `ctMemEqual32(xPtr, yPtr, n)`.
Depends strictly on `(xPtr, yPtr, n)` and is completely independent of secret contents `xs, ys`. -/
def ctMemEqual32PubLeak (xPtr yPtr : BitVec 64) (n : Nat) : LeakTrace :=
  ctMemEqual32LoopLeak xPtr yPtr 0 n

end

/-! ## PHOAS Definition and First-Order `TFlat` Reification -/

/-- PHOAS body of `ctMemEqual32(xPtr, yPtr, n)`. -/
public def ctMemEqual32 : Func [i64, i64, i32] [i32] :=
  fun _ _ (xPtr, yPtr, n, ()) =>
    .let_ (op1 (.trunc 64 32) (.var xPtr)) fun (xPtr32, ()) =>
    .let_ (op1 (.trunc 64 32) (.var yPtr)) fun (yPtr32, ()) =>
    loop1 (ts := [i32, i32])
      (fun lp (i, acc, ()) =>
        .let_ (op2 (.cmp .ult i32) (.var i) (.var n)) fun (cond, ()) =>
        .jnz (.var cond)
          (.let_ (op2 (.shl i32) (.var i) (.imm 2#32)) fun (off, ()) =>
           .let_ (op2 (.add i32) (.var xPtr32) (.var off)) fun (px32, ()) =>
           .let_ (op1 (.zext 32 64) (.var px32)) fun (px64, ()) =>
           .load i32 (.var px64) fun w1 =>
           .let_ (op2 (.add i32) (.var yPtr32) (.var off)) fun (py32, ()) =>
           .let_ (op1 (.zext 32 64) (.var py32)) fun (py64, ()) =>
           .load i32 (.var py64) fun w2 =>
           .let_ (op2 (.xor i32) (.var w1) (.var w2)) fun (diff, ()) =>
           .let_ (op2 (.or i32) (.var acc) (.var diff)) fun (acc', ()) =>
           .let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
           .jump lp (.var i', .var acc', ()))
          (.let_ (op2 (.cmp .eq i32) (.var acc) (.imm 0#32)) fun (isZero, ()) =>
           .let_ (op3 (.select i32) (.var isZero) (.imm 1#32) (.imm 0#32)) fun (res, ()) =>
           .ret (.var res, ())))
      (fun lp => .jump lp (.imm 0#32, .imm 0#32, ()))

@[expose] public section

/-- Named typed IR function `ctMemEqual32`. -/
def ctMemEqual32Fn : Fn :=
  { name := "ctMemEqual32"
    as := [i64, i64, i32]
    rs := [i32]
    body := ctMemEqual32 }

/-- First-order de Bruijn `TFlat` representation of `ctMemEqual32`. -/
def ctMemEqual32Flat : TFlat [i32] :=
  .let_ (op1 (.trunc 64 32) (.var 2)) <|
  .let_ (op1 (.trunc 64 32) (.var 2)) <|
  .group (sig := [[i32, i32]])
    (.cons
      (.let_ (op2 (.cmp .ult i32) (.var 1) (.var 4)) <|
       .jnz (.var 0)
         (.let_ (op2 (.shl i32) (.var 2) (.imm 2#32)) <|
          .let_ (op2 (.add i32) (.var 5) (.var 0)) <|
          .let_ (op1 (.zext 32 64) (.var 0)) <|
          .load i32 (.var 0) <|
          .let_ (op2 (.add i32) (.var 7) (.var 3)) <|
          .let_ (op1 (.zext 32 64) (.var 0)) <|
          .load i32 (.var 0) <|
          .let_ (op2 (.xor i32) (.var 3) (.var 0)) <|
          .let_ (op2 (.or i32) (.var 9) (.var 0)) <|
          .let_ (op2 (.add i32) (.var 11) (.imm 1#32)) <|
          .jump (ts := [i32, i32]) 0 (.var 0, .var 1, ()))
         (.let_ (op2 (.cmp .eq i32) (.var 1) (.imm 0#32)) <|
          .let_ (op3 (.select i32) (.var 0) (.imm 1#32) (.imm 0#32)) <|
          .ret (.var 0, ())))
      .nil)
    (.jump (ts := [i32, i32]) 0 (.imm 0#32, .imm 0#32, ()))

end

public section

theorem ctMemEqual32Flat_eq :
    toTFlat (ctMemEqual32 K KL (Tup.levels [i64, i64, i32] 0)) 3 0 = ctMemEqual32Flat := by
  rfl

theorem ctMemEqual32_toTFlat :
    toTFlat (ctMemEqual32Fn.body K KL (Tup.levels ctMemEqual32Fn.as 0))
      ctMemEqual32Fn.as.length 0 = ctMemEqual32Flat := by
  rfl

private theorem ctMemEqual32Flat_wfCheck :
    ctMemEqual32Flat.wfCheck (pushTypes ctMemEqual32Fn.as []) [] = true := by
  rfl

private theorem ctMemEqual32Flat_noHlt : ctMemEqual32Flat.noHlt = true := by
  rfl

private theorem ctMemEqual32_denoteFunc :
    denoteFunc (as := ctMemEqual32Fn.as) ctMemEqual32Flat = ctMemEqual32Fn.body := by
  rfl

theorem ctMemEqual32_wf : ctMemEqual32.Wf :=
  Func.wf_of_reify (f := ctMemEqual32) rfl

theorem ctMemEqual32Fn_wf : ctMemEqual32Fn.Wf :=
  ctMemEqual32_wf

/-! ## Private Arithmetic, Bitwise, and `wpGen` Loop Helpers -/

private theorem wpGen_loop1 {W : Type} {S : ObsSem W} {Γ : WpEnvG W} {rs ts : List Ty}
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
    exact hJ xs m' w' (hstep J n xs m' w' (fun n' xs' m'' w'' hlt hI' => ih n' hlt xs' m'' w'' hI')
      hI)

/-- Pointer arithmetic lemma: when `ptr.toNat + 4 * k < 2^32`, truncating `ptr` to 32 bits,
adding `k <<< 2`, and zero-extending back to 64 bits yields `ptr + BitVec.ofNat 64 (4 * k)`. -/
private theorem ctMemEqual32_elemAddr (ptr : BitVec 64) {k : Nat}
    (hk : ptr.toNat + 4 * k < 2 ^ 32) :
    (ptr.setWidth 32 + (BitVec.ofNat 32 k <<< ((2#32).toNat % 32))).setWidth 64 =
      ptr + BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  have hptr32 : (ptr.setWidth 32).toNat = ptr.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hshl : (BitVec.ofNat 32 k <<< ((2#32).toNat % 32)).toNat = 4 * k := by
    change ((BitVec.ofNat 32 k) <<< 2).toNat = 4 * k
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), show k <<< 2 = 4 * k by omega,
      Nat.mod_eq_of_lt (by omega)]
  have hadd32 : (ptr.setWidth 32 + (BitVec.ofNat 32 k <<< ((2#32).toNat % 32))).toNat =
      ptr.toNat + 4 * k := by
    rw [BitVec.toNat_add, hptr32, hshl, Nat.mod_eq_of_lt hk]
  rw [BitVec.toNat_setWidth, hadd32, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : ptr.toNat + 4 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : ptr.toNat + 4 * k < 2 ^ 64)]

private theorem bv32_or_eq_zero_iff (a b : BitVec 32) :
    (a ||| b) = 0#32 ↔ a = 0#32 ∧ b = 0#32 := by
  constructor
  · intro h
    constructor
    · ext i hi
      have hbit := congrArg (·[i]) h
      simp at hbit ⊢
      exact hbit.1
    · ext i hi
      have hbit := congrArg (·[i]) h
      simp at hbit ⊢
      exact hbit.2
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem bv32_xor_eq_zero_iff (a b : BitVec 32) :
    (a ^^^ b) = 0#32 ↔ a = b := by
  constructor
  · intro h
    ext i hi
    have hbit := congrArg (·[i]) h
    simp at hbit
    exact hbit
  · rintro rfl
    exact BitVec.xor_self

/-! ## Single-Copy SmoothCT Contract (`Func.IsSmoothCT`) -/

/-- General SmoothCT theorem for `ctMemEqual32` parameterized over any DOIT profile `prof` and
any callee environment `Γ` (since `ctMemEqual32` makes no calls and uses only zero-leakage ops). -/
theorem ctMemEqual32_isSmoothCT_gen (prof : DoitProfile) (Γ : WpEnvG LeakTrace) :
    Func.IsSmoothCT prof Γ ctMemEqual32
      (fun pub _ => (pub.xPtr, pub.yPtr, BitVec.ofNat 32 pub.n, ()))
      (fun _ sec => sec.m)
      CtMemEqual32Valid
      CtMemEqual32Post
      (fun pub => ctMemEqual32PubLeak pub.xPtr pub.yPtr pub.n) := by
  rintro ⟨xPtr, yPtr, n⟩ ⟨xs, ys, m⟩ tr₀
    ⟨hxs_len, hys_len, hxBound, hyBound, ⟨Rx, hxMem⟩, ⟨Ry, hyMem⟩⟩
  dsimp only at hxs_len hys_len hxBound hyBound hxMem hyMem
  change wpGen (ObsSem.ctDefault prof) Γ _ _
    (ctMemEqual32 Val (ContG LeakTrace) (xPtr, yPtr, BitVec.ofNat 32 n, ())) m tr₀
  dsimp only [ctMemEqual32]
  -- Step 1: trunc xPtr and yPtr to 32 bits
  change wpGen (ObsSem.ctDefault prof) Γ _ _ _ m (tr₀ ++ [])
  rw [List.append_nil]
  change wpGen (ObsSem.ctDefault prof) Γ _ _ _ m (tr₀ ++ [])
  rw [List.append_nil]
  have hn32 : n < 2 ^ 32 := by omega
  refine wpGen_loop1 (ts := [i32, i32]) _ _
    (fun rem (iv, acc, ()) m' tr =>
      m' = m ∧ ∃ k : Nat, k ≤ n ∧ rem = n - k ∧
        iv = BitVec.ofNat 32 k ∧
        tr ++ ctMemEqual32LoopLeak xPtr yPtr k rem = tr₀ ++ ctMemEqual32PubLeak xPtr yPtr n ∧
        ((acc = 0#32 ∧ xs.drop k = ys.drop k) ↔ xs = ys))
    ?_ ?_
  · rintro J rem ⟨iv, acc, ⟨⟩⟩ m' tr hJ ⟨hm_eq, k, hk_le, rfl, rfl, htr, hinv⟩
    subst m'
    -- Step 2: cond := ult i n
    change wpGen (ObsSem.ctDefault prof) Γ _ _
      (.jnz (.var ((BitVec.ofNat 32 k).ult (BitVec.ofNat 32 n))) _ _) m (tr ++ [])
    rw [List.append_nil]
    -- Step 3: jnz cond
    change (((BitVec.ofNat 32 k).ult (BitVec.ofNat 32 n) = true → _) ∧
            ((BitVec.ofNat 32 k).ult (BitVec.ofNat 32 n) = false → _))
    have hk_toNat : (BitVec.ofNat 32 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hn_toNat : (BitVec.ofNat 32 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn32]
    constructor
    · intro hlt_true
      have hk_lt : k < n := by
        simpa [BitVec.ult, hk_toNat, hn_toNat] using hlt_true
      have hk_xs : k < xs.length := by omega
      have hk_ys : k < ys.length := by omega
      have hrem_eq : n - k = (n - (k + 1)) + 1 := by omega
      -- off := i <<< 2; px32 := xPtr32 + off; px64 := zext px32
      change wpGen (ObsSem.ctDefault prof) Γ _ _ _ m
        ((((tr ++ [.branch ((BitVec.ofNat 32 k).ult (BitVec.ofNat 32 n))]) ++ []) ++ []) ++ [])
      rw [hlt_true]
      simp only [List.append_nil]
      -- load w1
      have haddr_x :
          (xPtr.setWidth 32 + (BitVec.ofNat 32 k <<< ((2#32).toNat % 32))).setWidth 64 =
            xPtr + BitVec.ofNat 64 (4 * k) :=
        ctMemEqual32_elemAddr xPtr (by omega)
      have hload_x : loadVal m i32
          ((xPtr.setWidth 32 + (BitVec.ofNat 32 k <<< ((2#32).toNat % 32))).setWidth 64) =
          some xs[k] := by
        rw [haddr_x]
        exact loadVal_array (t := i32) (by decide) hk_xs hxMem
      refine ⟨xs[k], hload_x, ?_⟩
      -- py32 := yPtr32 + off; py64 := zext py32
      change wpGen (ObsSem.ctDefault prof) Γ _ _ _ m
        ((((tr ++ [.branch true]) ++ [.load i32 _]) ++ []) ++ [])
      simp only [List.append_nil]
      -- load w2
      have haddr_y :
          (yPtr.setWidth 32 + (BitVec.ofNat 32 k <<< ((2#32).toNat % 32))).setWidth 64 =
            yPtr + BitVec.ofNat 64 (4 * k) :=
        ctMemEqual32_elemAddr yPtr (by omega)
      have hload_y : loadVal m i32
          ((yPtr.setWidth 32 + (BitVec.ofNat 32 k <<< ((2#32).toNat % 32))).setWidth 64) =
          some ys[k] := by
        rw [haddr_y]
        exact loadVal_array (t := i32) (by decide) hk_ys hyMem
      refine ⟨ys[k], hload_y, ?_⟩
      -- diff := w1 ^ w2; acc' := acc | diff; i' := i + 1; jump lp (i', acc')
      change J (BitVec.ofNat 32 k + 1#32, acc ||| (xs[k] ^^^ ys[k]), ()) m
        ((((((tr ++ [.branch true]) ++ [.load i32 _]) ++ [.load i32 _]) ++ []) ++ []) ++ [])
      simp only [List.append_nil]
      have hsucc : BitVec.ofNat 32 k + 1#32 = BitVec.ofNat 32 (k + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 32)]
      have htr' :
          (((tr ++ [.branch true]) ++ [.load i32 (xPtr + BitVec.ofNat 64 (4 * k))]) ++
            [.load i32 (yPtr + BitVec.ofNat 64 (4 * k))]) ++
            ctMemEqual32LoopLeak xPtr yPtr (k + 1) (n - (k + 1)) =
          tr₀ ++ ctMemEqual32PubLeak xPtr yPtr n := by
        rw [hrem_eq] at htr
        dsimp only [ctMemEqual32LoopLeak] at htr
        simpa [List.append_assoc] using htr
      have hinv' :
          ((acc ||| (xs[k] ^^^ ys[k])) = 0#32 ∧ xs.drop (k + 1) = ys.drop (k + 1)) ↔ xs = ys := by
        rw [bv32_or_eq_zero_iff, bv32_xor_eq_zero_iff, ← hinv,
          List.drop_eq_getElem_cons hk_xs, List.drop_eq_getElem_cons hk_ys, List.cons.injEq]
        exact ⟨fun ⟨⟨ha, he⟩, hd⟩ => ⟨ha, ⟨he, hd⟩⟩, fun ⟨ha, ⟨he, hd⟩⟩ => ⟨⟨ha, he⟩, hd⟩⟩
      dsimp only [Arg.val, lift2]
      rw [haddr_x, haddr_y]
      exact hJ (n - (k + 1)) (BitVec.ofNat 32 k + 1#32, acc ||| (xs[k] ^^^ ys[k]), ()) m _
        (by omega) ⟨rfl, k + 1, by omega, rfl, hsucc, htr', hinv'⟩
    · intro hlt_false
      have hk_eq : k = n := by
        have hnot : ¬ k < n := by
          simpa [BitVec.ult, hk_toNat, hn_toNat] using hlt_false
        omega
      subst k
      -- isZero := (acc == 0); res := select isZero 1 0; ret res
      change CtMemEqual32Post ⟨xPtr, yPtr, n⟩ ⟨xs, ys, m⟩
          (if (acc == 0#32) = true then 1#32 else 0#32, ()) m ∧
        ((((tr ++ [.branch ((BitVec.ofNat 32 n).ult (BitVec.ofNat 32 n))]) ++ []) ++ []) ++
          [.retFn]) =
          tr₀ ++ ctMemEqual32PubLeak xPtr yPtr n
      rw [hlt_false]
      rw [Nat.sub_self] at htr
      dsimp only [ctMemEqual32LoopLeak] at htr
      simp only [List.append_nil] at htr ⊢
      have hdrop_x : xs.drop n = [] := List.drop_eq_nil_of_le (by omega)
      have hdrop_y : ys.drop n = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop_x, hdrop_y] at hinv
      have hacc_iff : acc = 0#32 ↔ xs = ys := by simpa using hinv
      refine ⟨⟨?_, rfl⟩, ?_⟩
      · by_cases hxy : xs = ys
        · have hacc : acc = 0#32 := hacc_iff.mpr hxy
          simp [hxy, hacc]
        · have hacc : acc ≠ 0#32 := fun h => hxy (hacc_iff.mp h)
          have hbeq : (acc == 0#32) = false := beq_false_of_ne hacc
          have hxyb : (xs == ys) = false := beq_false_of_ne hxy
          simp [hbeq, hxyb]
      · simpa [List.append_assoc] using htr
  · intro J hJ
    change J (0#32, 0#32, ()) m tr₀
    exact hJ n (0#32, 0#32, ()) m tr₀ ⟨rfl, 0, Nat.zero_le _, by simp, rfl, rfl, by simp⟩

/-- Primary SmoothCT specification of `ctMemEqual32` under `.portable` and `WpEnvG.empty`:
proves functional correctness (`1#32` iff `xs == ys`, memory unchanged) and exact deterministic
public leakage `ctMemEqual32PubLeak xPtr yPtr n` simultaneously in single-copy `Func.wpCt`. -/
theorem ctMemEqual32_isSmoothCT :
    Func.IsSmoothCT .portable WpEnvG.empty ctMemEqual32
      (fun pub _ => (pub.xPtr, pub.yPtr, BitVec.ofNat 32 pub.n, ()))
      (fun _ sec => sec.m)
      CtMemEqual32Valid
      CtMemEqual32Post
      (fun pub => ctMemEqual32PubLeak pub.xPtr pub.yPtr pub.n) :=
  ctMemEqual32_isSmoothCT_gen .portable WpEnvG.empty

/-- Projection to standard `Func.wp` via `Func.IsSmoothCT.to_wp`, ready for direct composition
with `LeanQbe.T.Rv32.compileRv32_byteSem_sound_framed`. -/
theorem ctMemEqual32_wp (Γ₀ : Env) (xPtr yPtr : BitVec 64) (xs ys : List (BitVec 32))
    (m : Mem 64)
    (hlen : xs.length = ys.length)
    (hxBound : xPtr.toNat + 4 * xs.length < 2 ^ 32)
    (hyBound : yPtr.toNat + 4 * ys.length < 2 ^ 32)
    (hxMem : ∃ Rx, m =⋆ array (t := i32) xPtr xs ⋆ Rx)
    (hyMem : ∃ Ry, m =⋆ array (t := i32) yPtr ys ⋆ Ry) :
    Func.wp Γ₀ ctMemEqual32 (xPtr, yPtr, BitVec.ofNat 32 xs.length, ()) m
      (fun (res, ()) m' => res = (if xs == ys then 1#32 else 0#32) ∧ m' = m)
      (fun _ _ _ _ => False) :=
  (ctMemEqual32_isSmoothCT_gen .portable (WpEnvG.ignoreTrace Γ₀)).to_wp ctMemEqual32_wf
    (pub := ⟨xPtr, yPtr, xs.length⟩) (sec := ⟨xs, ys, m⟩)
    ⟨rfl, hlen.symm, hxBound, by dsimp only; omega, hxMem, hyMem⟩

/-- Two-run constant-time noninterference + functional correctness corollary via
`Func.smoothCT_noninterference`: any two valid secret array pairs `(xs₁, ys₁)` and `(xs₂, ys₂)`
at the same public pointers and length `(xPtr, yPtr, n)` emit the exact same leakage trace `L`. -/
theorem ctMemEqual32_smoothCT_noninterference
    {pub : CtMemEqual32Pub} {sec₁ sec₂ : CtMemEqual32Sec}
    (hv₁ : CtMemEqual32Valid pub sec₁) (hv₂ : CtMemEqual32Valid pub sec₂)
    (tr₀ : LeakTrace := []) :
    ∃ L : LeakTrace,
      ctMemEqual32.wpCt .portable WpEnvG.empty
        (pub.xPtr, pub.yPtr, BitVec.ofNat 32 pub.n, ()) sec₁.m tr₀
        (fun rets m' tr' => CtMemEqual32Post pub sec₁ rets m' ∧ tr' = tr₀ ++ L)
        (fun _ _ _ _ _ => False) ∧
      ctMemEqual32.wpCt .portable WpEnvG.empty
        (pub.xPtr, pub.yPtr, BitVec.ofNat 32 pub.n, ()) sec₂.m tr₀
        (fun rets m' tr' => CtMemEqual32Post pub sec₂ rets m' ∧ tr' = tr₀ ++ L)
        (fun _ _ _ _ _ => False) :=
  Func.smoothCT_noninterference ctMemEqual32_isSmoothCT hv₁ hv₂ tr₀

end

/-! ## Strict Axiom Hygiene Checks (`<= std3`) -/

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_wf' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_wf

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32Flat_eq' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32Flat_eq

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_isSmoothCT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_isSmoothCT

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_wp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_wp

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_smoothCT_noninterference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_smoothCT_noninterference

end LeanQbe.T.Rv32.Examples
