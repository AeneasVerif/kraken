/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Logic.Bytes

/-!
# `GrindCheckers.CommRing.Wire`: `CRP1` Binary RPN Wire Format & Linear Kernel `denoteExprK`

Binary wire format `CRP1` for verified `CommRing` polynomial normalization (`Mode 0: RING_EQ`)
and opaque-certificate ideal membership / refutation (`Mode 1: IDEAL_EQ`, `Mode 2: IDEAL_UNSAT`):

* `probBA` is a sequence of 64-bit little-endian `u64` words:
  - Word `0`: `magic` (`0x31505243` = `'CRP1'`) in low 32 bits, `mode ∈ {0, 1, 2}` in high 32 bits.
  - Word `1`: `n_exprs` in low 32 bits, `0` in high 32 bits.
  - Followed by `n_exprs` RPN expressions, each laid out as `[len : u64, inst_0, ...,
    inst_{len-1}]`.
* Each RPN instruction is strictly `8` bytes (`1` `u64` word): `op = w & 0xFF`, `arg = w >>> 8`:
  - `0 = PUSH_VAR`: push `ctx.get arg`
  - `1 = PUSH_INT64`: push signed 56-bit integer `coef56K arg` (`[-2^55, 2^55 - 1]`)
  - `2 = ADD`, `3 = SUB`, `4 = NEG`, `5 = MUL`, `6 = POW` (`a ^ arg`)
  - Certificate-only opcodes (`certBA`, NEVER denoted by kernel):
    `7 = PUSH_HYP`, `8 = PUSH_STEP`, `9 = STORE_STEP`.
* `denoteExprK` uses ONLY `Nat.rec`, `Bool.rec`, `List.rec`, `Nat.shiftRight`, and `Nat.land`
  for linear `O(|RPN|)` kernel reduction matching `Lean.Grind.CommRing.Expr.denote`
  (`denoteExprK_eq`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Native.Curve25519Limbs

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-! ## 1. Wire Constants & Opcodes -/

def crpMagic : Nat := 0x31505243
def crpModeEq : Nat := 0
def crpModeIdealEq : Nat := 1
def crpModeIdealUnsat : Nat := 2

def opPushVar : Nat := 0
def opPushInt : Nat := 1
def opAdd : Nat := 2
def opSub : Nat := 3
def opNeg : Nat := 4
def opMul : Nat := 5
def opPow : Nat := 6
def opPushHyp : Nat := 7
def opPushStep : Nat := 8
def opStoreStep : Nat := 9

/-- Low 64-bit word of a little-endian stream `r`. -/
abbrev low64 (r : Nat) : Nat := Nat.land r 18446744073709551615

/-- Advance a little-endian stream `r` by one 64-bit word. -/
abbrev next64 (r : Nat) : Nat := Nat.shiftRight r 64

/-- Advance a little-endian stream `r` by `k` 64-bit words. -/
abbrev skip64 (r k : Nat) : Nat := Nat.shiftRight r (Nat.mul 64 k)

/-- Signed 56-bit two's-complement integer value for `arg < 2^56`. -/
noncomputable def coef56K (arg : Nat) : Int :=
  Bool.rec (Int.negSucc (Nat.sub 72057594037927935 arg)) (Int.ofNat arg)
    (Nat.blt arg 36028797018963968)

/-- Kernel-fast ring numeral matching `denoteInt (coef56K arg)`. -/
noncomputable def denoteInt56K {α : Type} [Ring α] (arg : Nat) : α :=
  Bool.rec (- OfNat.ofNat (Nat.sub 72057594037927936 arg)) (OfNat.ofNat arg)
    (Nat.blt arg 36028797018963968)

theorem denoteInt56K_eq_denoteInt {α : Type} [Ring α] (arg : Nat) (h : arg < 72057594037927936) :
    denoteInt56K (α := α) arg = denoteInt (coef56K arg) := by
  unfold denoteInt56K coef56K
  cases hb : Nat.blt arg 36028797018963968
  · have hge : 36028797018963968 ≤ arg := by
      have : ¬ (arg < 36028797018963968) := by
        intro hlt
        have ht : Nat.blt arg 36028797018963968 = true := by rw [Nat.blt_eq]; exact hlt
        rw [hb] at ht; cases ht
      omega
    have heq : Nat.sub 72057594037927936 arg = (Nat.sub 72057594037927935 arg).succ := by
      show 72057594037927936 - arg = (72057594037927935 - arg) + 1; omega
    show - OfNat.ofNat (Nat.sub 72057594037927936 arg) =
      - OfNat.ofNat (Nat.sub 72057594037927935 arg).succ
    rw [heq]
  · rfl

theorem denoteInt_eq_intCast {α : Type} [Ring α] (k : Int) :
    denoteInt (α := α) k = Int.cast k := by
  cases k with
  | ofNat n => exact (Ring.intCast_ofNat n).symm
  | negSucc n =>
    change - OfNat.ofNat n.succ = Int.cast (Int.negSucc n)
    have hns : Int.negSucc n = - ((n.succ : Nat) : Int) := by
      rw [Int.negSucc_eq]; omega
    rw [hns, Ring.intCast_neg]
    exact congrArg Neg.neg (Ring.intCast_ofNat n.succ).symm

theorem denoteInt56K_eq_intCast {α : Type} [Ring α] (arg : Nat) (h : arg < 72057594037927936) :
    denoteInt56K (α := α) arg = Int.cast (coef56K arg) := by
  rw [denoteInt56K_eq_denoteInt arg h, denoteInt_eq_intCast]

/-! ## 2. Specification Decoder (`rpnToExpr`) & Kernel-Fast `denoteExprK` -/

/-- One RPN step on an `Expr` stack (specification decoder). -/
noncomputable def rpnExprStep (w : Nat) (stk : List CommRing.Expr) : List CommRing.Expr :=
  let op := Nat.land w 255
  let arg := Nat.shiftRight w 8
  Bool.rec
    (Bool.rec
      (Bool.rec
        (Bool.rec
          (Bool.rec
            (Bool.rec
              (Bool.rec stk
                (List.rec stk (fun a t _ => CommRing.Expr.pow a arg :: t) stk)
                (Nat.beq op 6))
              (List.rec stk (fun b t _ =>
                List.rec (b :: t) (fun a t' _ => CommRing.Expr.mul a b :: t') t) stk)
              (Nat.beq op 5))
            (List.rec stk (fun a t _ => CommRing.Expr.neg a :: t) stk)
            (Nat.beq op 4))
          (List.rec stk (fun b t _ =>
            List.rec (b :: t) (fun a t' _ => CommRing.Expr.sub a b :: t') t) stk)
          (Nat.beq op 3))
        (List.rec stk (fun b t _ =>
          List.rec (b :: t) (fun a t' _ => CommRing.Expr.add a b :: t') t) stk)
        (Nat.beq op 2))
      (CommRing.Expr.num (coef56K arg) :: stk)
      (Nat.beq op 1))
    (CommRing.Expr.var arg :: stk)
    (Nat.beq op 0)

/-- Run `len` RPN instructions from stream `r` on an `Expr` stack. -/
noncomputable def rpnExprLoop (len : Nat) : Nat → List CommRing.Expr → List CommRing.Expr :=
  Nat.rec (fun _ stk => stk)
    (fun _ ih r stk => ih (next64 r) (rpnExprStep (low64 r) stk))
    len

/-- Decode `len` RPN words from stream `r` into a `Lean.Grind.CommRing.Expr`. -/
noncomputable def rpnToExpr (len r : Nat) : CommRing.Expr :=
  List.rec (CommRing.Expr.num 0) (fun e _ _ => e) (rpnExprLoop len r [])

/-- Kernel-fast one-step RPN evaluator using ONLY `Bool.rec`/`List.rec`/`Nat.land`/`Nat.shiftRight`.
-/
noncomputable def rpnStepK {α : Type} [Ring α] (ctx : Context α) (w : Nat) (stk : List α) :
    List α :=
  let op := Nat.land w 255
  let arg := Nat.shiftRight w 8
  Bool.rec
    (Bool.rec
      (Bool.rec
        (Bool.rec
          (Bool.rec
            (Bool.rec
              (Bool.rec stk
                (List.rec stk (fun a t _ => (a ^ arg) :: t) stk)
                (Nat.beq op 6))
              (List.rec stk (fun b t _ =>
                List.rec (b :: t) (fun a t' _ => (a * b) :: t') t) stk)
              (Nat.beq op 5))
            (List.rec stk (fun a t _ => (-a) :: t) stk)
            (Nat.beq op 4))
          (List.rec stk (fun b t _ =>
            List.rec (b :: t) (fun a t' _ => (a - b) :: t') t) stk)
          (Nat.beq op 3))
        (List.rec stk (fun b t _ =>
          List.rec (b :: t) (fun a t' _ => (a + b) :: t') t) stk)
        (Nat.beq op 2))
      (denoteInt56K arg :: stk)
      (Nat.beq op 1))
    (ctx.get arg :: stk)
    (Nat.beq op 0)

/-- Kernel-fast `Nat.rec` loop over `len` 64-bit RPN words in `r`. -/
noncomputable def rpnLoopK {α : Type} [Ring α] (ctx : Context α) (len : Nat) :
    Nat → List α → List α :=
  Nat.rec (fun _ stk => stk)
    (fun _ ih r stk => ih (next64 r) (rpnStepK ctx (low64 r) stk))
    len

/-- Linear `O(|RPN|)` kernel-fast denotation of `len` RPN words in `r`. -/
noncomputable def denoteExprK {α : Type} [Ring α] (ctx : Context α) (len r : Nat) : α :=
  List.rec (OfNat.ofNat 0) (fun x _ _ => x) (rpnLoopK ctx len r [])

theorem shiftRight8_lt_of_lt64 (w : Nat) (hw : w < 2 ^ 64) :
    Nat.shiftRight w 8 < 72057594037927936 := by
  change w >>> 8 < 72057594037927936
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem low64_eq_mod (r : Nat) : low64 r = r % 2 ^ 64 := by
  change r &&& (2 ^ 64 - 1) = r % 2 ^ 64
  exact Nat.and_two_pow_sub_one_eq_mod r 64

theorem next64_eq_div (r : Nat) : next64 r = r / 2 ^ 64 := by
  change r >>> 64 = r / 2 ^ 64
  exact Nat.shiftRight_eq_div_pow r 64

theorem skip64_eq_div (r k : Nat) : skip64 r k = r / 2 ^ (64 * k) := by
  change r >>> (64 * k) = r / 2 ^ (64 * k)
  exact Nat.shiftRight_eq_div_pow r (64 * k)

theorem low64_lt (r : Nat) : low64 r < 2 ^ 64 := by
  rw [low64_eq_mod]
  exact Nat.mod_lt r (by decide)

theorem rpnStepK_map {α : Type} [Ring α] (ctx : Context α) (w : Nat) (hw : w < 2 ^ 64)
    (stk : List CommRing.Expr) :
    rpnStepK ctx w (stk.map (CommRing.Expr.denote ctx)) =
      (rpnExprStep w stk).map (CommRing.Expr.denote ctx) := by
  unfold rpnStepK rpnExprStep
  dsimp only
  cases Nat.beq (Nat.land w 255) 0
  · cases Nat.beq (Nat.land w 255) 1
    · cases Nat.beq (Nat.land w 255) 2
      · cases Nat.beq (Nat.land w 255) 3
        · cases Nat.beq (Nat.land w 255) 4
          · cases Nat.beq (Nat.land w 255) 5
            · cases Nat.beq (Nat.land w 255) 6
              · rfl
              · cases stk <;> rfl
            · cases stk with
              | nil => rfl
              | cons b t => cases t <;> rfl
          · cases stk <;> rfl
        · cases stk with
          | nil => rfl
          | cons b t => cases t <;> rfl
      · cases stk with
        | nil => rfl
        | cons b t => cases t <;> rfl
    · simp only [List.map_cons]
      congr 1
      exact denoteInt56K_eq_denoteInt _ (shiftRight8_lt_of_lt64 w hw)
  · rfl

theorem rpnLoopK_map {α : Type} [Ring α] (ctx : Context α) (len r : Nat)
    (stk : List CommRing.Expr) :
    rpnLoopK ctx len r (stk.map (CommRing.Expr.denote ctx)) =
      (rpnExprLoop len r stk).map (CommRing.Expr.denote ctx) := by
  induction len generalizing r stk with
  | zero => rfl
  | succ k ih =>
    change rpnLoopK ctx k (next64 r) (rpnStepK ctx (low64 r) (stk.map (CommRing.Expr.denote ctx))) =
      (rpnExprLoop k (next64 r) (rpnExprStep (low64 r) stk)).map (CommRing.Expr.denote ctx)
    rw [rpnStepK_map ctx (low64 r) (low64_lt r) stk]
    exact ih (next64 r) (rpnExprStep (low64 r) stk)

/-- `denoteExprK` agrees exactly with `Lean.Grind.CommRing.Expr.denote` of `rpnToExpr`. -/
public theorem denoteExprK_eq {α : Type} [Ring α] (ctx : Context α) (len r : Nat) :
    denoteExprK ctx len r = (rpnToExpr len r).denote ctx := by
  unfold denoteExprK rpnToExpr
  have h := rpnLoopK_map ctx len r []
  simp only [List.map_nil] at h
  rw [h]
  cases rpnExprLoop len r [] <;> rfl

/-! ## 3. Multi-Expression Problem Stream Denotations (`prob.n`) -/

/-- Advance past one `[len, inst_0, ..., inst_{len-1}]` expression block in stream `r`. -/
abbrev skipOneExprK (r : Nat) : Nat :=
  skip64 r (Nat.add (low64 r) 1)

/-- Advance past `m` expression blocks in stream `r`. -/
noncomputable def skipExprsK (m : Nat) : Nat → Nat :=
  Nat.rec (fun r => r) (fun _ ih r => ih (skipOneExprK r)) m

/-- Denote the head expression block `[len, inst_0, ..., inst_{len-1}]` in stream `r`. -/
noncomputable def denoteHeadExprK {α : Type} [Ring α] (ctx : Context α) (r : Nat) : α :=
  denoteExprK ctx (low64 r) (next64 r)

/-- Body of `prob.n` after the 2-word (128-bit) `CRP1` header. -/
abbrev probBody (n : Nat) : Nat := Nat.shiftRight n 128

/-- Mode 0 (`RING_EQ`): denote the LHS expression (expression 0) of `prob.n`. -/
noncomputable def denoteLhsK {α : Type} [Ring α] (ctx : Context α) (n : Nat) : α :=
  denoteHeadExprK ctx (probBody n)

/-- Mode 0 (`RING_EQ`): denote the RHS expression (expression 1) of `prob.n`. -/
noncomputable def denoteRhsK {α : Type} [Ring α] (ctx : Context α) (n : Nat) : α :=
  denoteHeadExprK ctx (skipOneExprK (probBody n))

/-- Denote `m` hypothesis expressions in stream `r` as a conjunction `e_0 = 0 ∧ ... ∧ e_{m-1} = 0`.
-/
noncomputable def denoteHypsStreamK {α : Type} [Ring α] (ctx : Context α) (m : Nat) : Nat → Prop :=
  Nat.rec (fun _ => True)
    (fun _ ih r => denoteHeadExprK ctx r = 0 ∧ ih (skipOneExprK r))
    m

/-- Mode 1 (`IDEAL_EQ`) / Mode 2 (`IDEAL_UNSAT`): denote the first `m` hypothesis expressions of
`prob.n`. -/
noncomputable def denoteHypsK {α : Type} [Ring α] (ctx : Context α) (m n : Nat) : Prop :=
  denoteHypsStreamK ctx m (probBody n)

/-- Mode 1 (`IDEAL_EQ`): denote the goal LHS expression (expression `m`) of `prob.n`. -/
noncomputable def denoteGoalLhsK {α : Type} [Ring α] (ctx : Context α) (m n : Nat) : α :=
  denoteHeadExprK ctx (skipExprsK m (probBody n))

/-- Mode 1 (`IDEAL_EQ`): denote the goal RHS expression (expression `m + 1`) of `prob.n`. -/
noncomputable def denoteGoalRhsK {α : Type} [Ring α] (ctx : Context α) (m n : Nat) : α :=
  denoteHeadExprK ctx (skipOneExprK (skipExprsK m (probBody n)))

/-! ## 4. Word-Array Bridge (`streamOf`, `bytes64`, `exists_words`, `array64_eq_bytes`) -/

/-- Little-endian `Nat` value of a list of 64-bit words. -/
def wordStream : List (BitVec 64) → Nat
  | [] => 0
  | w :: t => w.toNat + 2 ^ 64 * wordStream t

theorem low64_wordStream_cons (w : BitVec 64) (t : List (BitVec 64)) :
    low64 (wordStream (w :: t)) = w.toNat := by
  rw [low64_eq_mod]
  unfold wordStream
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.isLt]

theorem next64_wordStream_cons (w : BitVec 64) (t : List (BitVec 64)) :
    next64 (wordStream (w :: t)) = wordStream t := by
  rw [next64_eq_div]
  change (w.toNat + 2 ^ 64 * wordStream t) / 2 ^ 64 = wordStream t
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt w.isLt, Nat.zero_add]

theorem skip64_wordStream (ws : List (BitVec 64)) (k : Nat) :
    skip64 (wordStream ws) k = wordStream (ws.drop k) := by
  induction k generalizing ws with
  | zero => simp [skip64]
  | succ k ih =>
    cases ws with
    | nil =>
      simp only [wordStream, List.drop_nil, skip64_eq_div, Nat.zero_div]
    | cons w t =>
      simp only [List.drop_succ_cons, ← ih t]
      rw [skip64_eq_div, skip64_eq_div, Nat.mul_add, Nat.mul_one, Nat.pow_add,
        Nat.mul_comm (2 ^ (64 * k)), ← Nat.div_div_eq_div_mul]
      rw [← next64_eq_div, next64_wordStream_cons]

theorem wordStream_mod_pow64 (ws : List (BitVec 64)) (k : Nat) (h : ws.length ≤ k) :
    wordStream ws < 2 ^ (64 * k) := by
  induction ws generalizing k with
  | nil => simp [wordStream]; exact Nat.pow_pos (by decide)
  | cons w t ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      simp only [List.length_cons] at h
      have ht := ih k (by omega)
      have hw := w.isLt
      unfold wordStream
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (64 * k))]
      have : w.toNat + 2 ^ 64 * wordStream t < 2 ^ 64 + 2 ^ 64 * (2 ^ (64 * k) - 1) := by
        have h1 : wordStream t ≤ 2 ^ (64 * k) - 1 := by omega
        have h2 : 2 ^ 64 * wordStream t ≤ 2 ^ 64 * (2 ^ (64 * k) - 1) :=
          Nat.mul_le_mul_left _ h1
        omega
      have hpos : 1 ≤ 2 ^ (64 * k) := Nat.pow_pos (by decide)
      calc w.toNat + 2 ^ 64 * wordStream t
          < 2 ^ 64 + 2 ^ 64 * (2 ^ (64 * k) - 1) := this
        _ = 2 ^ 64 * (1 + (2 ^ (64 * k) - 1)) := by rw [Nat.mul_add, Nat.mul_one]
        _ = 2 ^ 64 * 2 ^ (64 * k) := by rw [Nat.add_sub_cancel' hpos]

private theorem limbsVal_eq_wordStream (ws : List (BitVec 64)) : limbsVal ws = wordStream ws := by
  induction ws with
  | nil => rfl
  | cons w t ih => show w.toNat + 2 ^ 64 * limbsVal t = _; rw [ih]; rfl

theorem littleEndian_bytes64_eq (ws : List (BitVec 64)) :
    littleEndian (bytes64 ws) = wordStream ws := by
  rw [littleEndian_bytes64, limbsVal_eq_wordStream]

theorem low64_mod_ge (r m : Nat) (h : 64 ≤ m) :
    low64 (r % 2 ^ m) = low64 r := by
  rw [low64_eq_mod, low64_eq_mod]
  exact Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 2 h)

theorem next64_mod_ge (r m : Nat) (h : 64 ≤ m) :
    next64 (r % 2 ^ m) = next64 r % 2 ^ (m - 64) := by
  rw [next64_eq_div, next64_eq_div]
  have hm : m = (m - 64) + 64 := by omega
  conv => lhs; rw [hm, Nat.pow_add]
  rw [Nat.mod_mul_left_div_self]

theorem skip64_mod_ge (r k m : Nat) (h : 64 * k ≤ m) :
    skip64 (r % 2 ^ m) k = skip64 r k % 2 ^ (m - 64 * k) := by
  rw [skip64_eq_div, skip64_eq_div]
  have hm : m = (m - 64 * k) + 64 * k := by omega
  conv => lhs; rw [hm, Nat.pow_add]
  rw [Nat.mod_mul_left_div_self]

theorem rpnLoopK_mod {α : Type} [Ring α] (ctx : Context α) (len r m : Nat)
    (h : 64 * len ≤ m) (stk : List α) :
    rpnLoopK ctx len (r % 2 ^ m) stk = rpnLoopK ctx len r stk := by
  induction len generalizing r m stk with
  | zero => rfl
  | succ k ih =>
    change rpnLoopK ctx k (next64 (r % 2 ^ m)) (rpnStepK ctx (low64 (r % 2 ^ m)) stk) =
      rpnLoopK ctx k (next64 r) (rpnStepK ctx (low64 r) stk)
    rw [low64_mod_ge r m (by omega), next64_mod_ge r m (by omega)]
    exact ih (next64 r) (m - 64) (by omega) _

theorem denoteExprK_mod {α : Type} [Ring α] (ctx : Context α) (len r m : Nat)
    (h : 64 * len ≤ m) :
    denoteExprK ctx len (r % 2 ^ m) = denoteExprK ctx len r := by
  unfold denoteExprK
  rw [rpnLoopK_mod ctx len r m h []]

private theorem toBytes_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8, ← Int.toBytes_emod 8 x]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]

/-- Every byte list of length `8 * k` is `bytes64 ws` for a `k`-word list `ws`. -/
public theorem exists_words :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 8 * k → ∃ ws : List (BitVec 64), ws.length = k ∧ bytes64 ws = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by omega
    have hlen1 : (bs.take 8).length = 8 := List.length_take_of_le h8
    have hlen2 : (bs.drop 8).length = 8 * k := by rw [List.length_drop, hlen]; omega
    obtain ⟨ws, hws, hbw⟩ := exists_words k (bs.drop 8) hlen2
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) :: ws, by simp [hws], ?_⟩
    change Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))).toInt ++ bytes64 ws = bs
    rw [hbw, toBytes_ofInt64_eq]
    have htb := Int.toBytes_ofBytes_all (bs.take 8)
    rw [hlen1] at htb
    rw [htb]
    exact List.take_append_drop 8 bs

private theorem bytesOf_i64_eq_bytes64 (ws : List (BitVec 64)) :
    bytesOf (t := i64) ws = bytes64 ws := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    change Int.toBytes 8 ((toBits i64 w).setWidth 64).toInt ++ bytesOf (t := i64) t =
      Int.toBytes 8 w.toInt ++ bytes64 t
    rw [ih]
    rfl

/-- An `array64` of words is identical to `bytes` of `bytes64`. -/
public theorem array64_eq_bytes (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) : array64 p ws = bytes p (bytes64 ws) := by
  funext m
  apply propext
  constructor
  · intro hm
    rw [array64_eq_array] at hm
    exact ((array_eq_bytesOf (t := i64) p ws h hm).trans
      (congrArg (·.At p) (bytesOf_i64_eq_bytes64 ws))).symm
  · intro hm
    rw [← hm]
    exact array64_bytes p ws h

/-- Split an `array64` at word index `k`. -/
public theorem array64_split (p : BitVec 64) (ws : List (BitVec 64)) (k : Nat)
    (hk : k ≤ ws.length) (h : 8 * ws.length ≤ 2 ^ 64) :
    array64 p ws =
      (array64 p (ws.take k) ⋆ array64 (p + BitVec.ofNat 64 (8 * k)) (ws.drop k)) := by
  have htake : (ws.take k).length = k := List.length_take_of_le hk
  have hdrop : (ws.drop k).length = ws.length - k := List.length_drop
  rw [array64_eq_bytes p ws h,
    array64_eq_bytes p (ws.take k) (by omega),
    array64_eq_bytes _ (ws.drop k) (by omega)]
  have hcat : bytes64 ws = bytes64 (ws.take k) ++ bytes64 (ws.drop k) := by
    conv => lhs; rw [← List.take_append_drop k ws]
    clear hk h htake hdrop
    induction (ws.take k) with
    | nil => rfl
    | cons w t ih =>
      show Int.toBytes 8 w.toInt ++ bytes64 (t ++ ws.drop k) =
        (Int.toBytes 8 w.toInt ++ bytes64 t) ++ bytes64 (ws.drop k)
      rw [ih, List.append_assoc]
  rw [hcat]
  have hbl : (bytes64 (ws.take k)).length = 8 * k := by rw [bytes64_length, htake]
  have hbr : (bytes64 (ws.drop k)).length = 8 * (ws.length - k) := by rw [bytes64_length, hdrop]
  have hsep := eq_append_At p (bytes64 (ws.take k)) (bytes64 (ws.drop k)) (by omega)
  rw [hbl] at hsep
  exact hsep

/-! ## 5. Pure-Lean Encoders (`CommRing.Expr` & Cert AST → `ByteArray`) -/

/-- Encode one 64-bit word as 8 little-endian bytes. -/
def pushU64LE (ba : ByteArray) (w : UInt64) : ByteArray :=
  ba.push (w.toUInt8)
    |>.push ((w >>> 8).toUInt8)
    |>.push ((w >>> 16).toUInt8)
    |>.push ((w >>> 24).toUInt8)
    |>.push ((w >>> 32).toUInt8)
    |>.push ((w >>> 40).toUInt8)
    |>.push ((w >>> 48).toUInt8)
    |>.push ((w >>> 56).toUInt8)

/-- Encode a list of `UInt64` words into a little-endian `ByteArray`. -/
def wordsToBA (ws : Array UInt64) : ByteArray :=
  ws.foldl pushU64LE (ByteArray.emptyWithCapacity (8 * ws.size))

/-- Encode an `Int` literal into RPN `UInt64` instructions (1 word if `∈ [-2^55, 2^55 - 1]`,
base-`2^50` Horner decomposition for arbitrary-precision integers). -/
def emitIntAux : Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n < 36028797018963968 then
      acc.push ((UInt64.ofNat n <<< 8) ||| 1)
    else
      let base : Nat := 1125899906842624 -- 2^50
      let hi := n / base
      let lo := n % base
      let acc := emitIntAux fuel hi acc
      let acc := acc.push ((UInt64.ofNat base <<< 8) ||| 1)
      let acc := acc.push 5 -- MUL
      if lo == 0 then acc
      else
        let acc := acc.push ((UInt64.ofNat lo <<< 8) ||| 1)
        acc.push 2 -- ADD

/-- Encode an arbitrary `Int` constant into RPN words. -/
def emitIntRpn (k : Int) (acc : Array UInt64) : Array UInt64 :=
  if -36028797018963968 ≤ k && k < 36028797018963968 then
    let u : UInt64 := if k ≥ 0 then UInt64.ofNat k.toNat
      else UInt64.ofNat (72057594037927936 - k.natAbs)
    acc.push ((u <<< 8) ||| 1)
  else if k ≥ 0 then
    emitIntAux 64 k.toNat acc
  else
    (emitIntAux 64 k.natAbs acc).push 4 -- NEG

/-- Compile a `Lean.Grind.CommRing.Expr` into RPN `UInt64` instructions. -/
def compileExprRpn : CommRing.Expr → Array UInt64 → Array UInt64
  | .num k, acc => emitIntRpn k acc
  | .natCast k, acc => emitIntRpn (Int.ofNat k) acc
  | .intCast k, acc => emitIntRpn k acc
  | .var v, acc => acc.push ((UInt64.ofNat v <<< 8) ||| 0)
  | .neg a, acc => (compileExprRpn a acc).push 4
  | .add a b, acc => (compileExprRpn b (compileExprRpn a acc)).push 2
  | .sub a b, acc => (compileExprRpn b (compileExprRpn a acc)).push 3
  | .mul a b, acc => (compileExprRpn b (compileExprRpn a acc)).push 5
  | .pow a e, acc => (compileExprRpn a acc).push ((UInt64.ofNat e <<< 8) ||| 6)

/-- Append `[len, inst_0, ..., inst_{len-1}]` for `e` to `words`. -/
def appendExprBlock (words : Array UInt64) (e : CommRing.Expr) : Array UInt64 :=
  let rpn := compileExprRpn e #[]
  (words.push (UInt64.ofNat rpn.size)) ++ rpn

/-- Encode a Mode 0 (`RING_EQ`) problem `(lhs, rhs)` into `probBA`. -/
def encodeProbEq (lhs rhs : CommRing.Expr) : ByteArray :=
  let w0 : UInt64 := UInt64.ofNat crpMagic ||| (UInt64.ofNat crpModeEq <<< 32)
  let w1 : UInt64 := 2
  let ws := appendExprBlock (appendExprBlock #[w0, w1] lhs) rhs
  wordsToBA ws

/-- Encode a Mode 1 (`IDEAL_EQ`) problem `(hyps, lhs, rhs)` into `probBA`. -/
def encodeProbIdealEq (hyps : Array CommRing.Expr) (lhs rhs : CommRing.Expr) : ByteArray :=
  let w0 : UInt64 := UInt64.ofNat crpMagic ||| (UInt64.ofNat crpModeIdealEq <<< 32)
  let w1 : UInt64 := UInt64.ofNat (hyps.size + 2)
  let ws := hyps.foldl appendExprBlock #[w0, w1]
  let ws := appendExprBlock (appendExprBlock ws lhs) rhs
  wordsToBA ws

/-- Encode a Mode 2 (`IDEAL_UNSAT`) problem `hyps` into `probBA`. -/
def encodeProbIdealUnsat (hyps : Array CommRing.Expr) : ByteArray :=
  let w0 : UInt64 := UInt64.ofNat crpMagic ||| (UInt64.ofNat crpModeIdealUnsat <<< 32)
  let w1 : UInt64 := UInt64.ofNat hyps.size
  let ws := hyps.foldl appendExprBlock #[w0, w1]
  wordsToBA ws

/-- Certificate RPN AST supporting Nullstellensatz cofactors and `Stepwise` Gröbner DAGs. -/
inductive CertExpr where
  | expr (e : CommRing.Expr)
  | hyp (idx : Nat)
  | step (idx : Nat)
  | neg (a : CertExpr)
  | add (a b : CertExpr)
  | sub (a b : CertExpr)
  | mul (a b : CertExpr)
  | pow (a : CertExpr) (e : Nat)
  deriving Inhabited, Repr

/-- Compile a `CertExpr` into certificate RPN `UInt64` instructions. -/
def compileCertExpr : CertExpr → Array UInt64 → Array UInt64
  | .expr e, acc => compileExprRpn e acc
  | .hyp i, acc => acc.push ((UInt64.ofNat i <<< 8) ||| 7)
  | .step s, acc => acc.push ((UInt64.ofNat s <<< 8) ||| 8)
  | .neg a, acc => (compileCertExpr a acc).push 4
  | .add a b, acc => (compileCertExpr b (compileCertExpr a acc)).push 2
  | .sub a b, acc => (compileCertExpr b (compileCertExpr a acc)).push 3
  | .mul a b, acc => (compileCertExpr b (compileCertExpr a acc)).push 5
  | .pow a e, acc => (compileCertExpr a acc).push ((UInt64.ofNat e <<< 8) ||| 6)

/-- Encode a `Stepwise` certificate: intermediate steps (`STORE_STEP`) followed by final expr. -/
def encodeCertSteps (steps : Array CertExpr) (final : CertExpr) : ByteArray :=
  let ws := steps.foldl (fun acc st => (compileCertExpr st acc).push 9) #[]
  let ws := compileCertExpr final ws
  wordsToBA ws

end LeanQbe.T.Examples.GrindCheckers.CommRing
