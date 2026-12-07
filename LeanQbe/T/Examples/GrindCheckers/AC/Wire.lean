/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# `GrindCheckers.AC.Wire`: the `AC01` binary wire format and kernel-fast `denoteAcK`

Binary format (`u32` little-endian words) and linear-time kernel denotations for `Init.Grind.AC`
(`Assoc` + optional `Comm` + optional `IdempotentOp` + optional `LawfulIdentity`):

* `prob` header (4 × `u32` = 16 B): `[magic = 0x31304341 ('AC01'), mode, flags, n_hyps]`,
  followed by `2 + 2 * n_hyps` length-prefixed RPN expressions (`[n_toks : u32][tok_0 ..]`),
  where `tok < 2^31` pushes atom `tok` and `tok = 0x80000000` applies `ctx.op`.
* `cert` (Mode 0: empty; Mode 1: `[n_steps : u32]` followed by `n_steps` framed rewrite steps
  `[hyp_idx, dir, pre_len, suf_len, pre..., suf...]`) is NEVER denoted by the kernel.
* `denoteGoalLhsK`, `denoteGoalRhsK`, and `hypsHoldK` use `Nat.rec`, `Bool.rec`, `List.rec`,
  `Nat.shiftRight`, `Nat.land`, and `Nat.blt` only.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.GrindCheckers.AC

open Lean.Grind.AC

universe u

/-! ## 1. Wire Constants & Kernel-Fast Stream Readers -/

/-- Little-endian ASCII `'AC01'` (`0x31304341`). -/
def acMagic : Nat := 0x31304341

/-- Binary operator token in RPN streams (`0x80000000`). -/
def acOpTok : Nat := 2147483648

/-- Low 32-bit word of a `Nat` stream. -/
abbrev w32 (s : Nat) : Nat := Nat.land s 4294967295

/-- Advance a `Nat` stream by one 32-bit word. -/
abbrev drop32 (s : Nat) : Nat := Nat.shiftRight s 32

/-- Header word 0: magic (`0x31304341`). -/
abbrev probMagicK (prob : Nat) : Nat := w32 prob

/-- Header word 1: mode (`0` = `AC_NORM_EQ`, `1` = `AC_CHAIN_CERT`). -/
abbrev probModeK (prob : Nat) : Nat := w32 (Nat.shiftRight prob 32)

/-- Header word 2: algebraic flags (`1` = `Comm`, `2` = `Idem`, `4` = `LawfulIdentity`). -/
abbrev probFlagsK (prob : Nat) : Nat := w32 (Nat.shiftRight prob 64)

/-- Header word 3: number of input equations `n_hyps`. -/
abbrev probNHypsK (prob : Nat) : Nat := w32 (Nat.shiftRight prob 96)

/-- Expression payload stream starting at word 4 (bit 128). -/
abbrev probBodyK (prob : Nat) : Nat := Nat.shiftRight prob 128

/-- Pop top `(b, a)` from `stk` and push `ctx.op a b`. -/
noncomputable def rpnOpK {α : Type u} (ctx : Context α) (stk : List α) : List α :=
  List.rec [] (fun b rest _ =>
    List.rec [b] (fun a rest' _ => ctx.op a b :: rest') rest) stk

/-- Execute one RPN token (`tok < 2^31` pushes `Var.denote ctx tok`, else `rpnOpK`). -/
noncomputable def rpnStepK {α : Type u} (ctx : Context α) (tok : Nat) (stk : List α) : List α :=
  Bool.rec (rpnOpK ctx stk) (Var.denote ctx tok :: stk) (Nat.blt tok 2147483648)

/-- Evaluate `rem` RPN tokens from stream `s` onto `stk` and return the top element. -/
noncomputable def rpnLoopK {α : Type u} (ctx : Context α) (rem : Nat) :
    Nat → List α → α :=
  Nat.rec
    (fun _ stk => List.rec (Var.denote ctx 0) (fun top _ _ => top) stk)
    (fun _ ih s stk => ih (drop32 s) (rpnStepK ctx (w32 s) stk))
    rem

/-- Denote the length-prefixed RPN expression at the head of stream `s`. -/
noncomputable def denoteExprAtK {α : Type u} (ctx : Context α) (s : Nat) : α :=
  rpnLoopK ctx (w32 s) (drop32 s) []

/-- Skip one length-prefixed RPN expression (`1 + w32 s` words = `32 * (1 + w32 s)` bits). -/
noncomputable def skipExprAtK (s : Nat) : Nat :=
  Nat.shiftRight s (Nat.mul 32 (Nat.add 1 (w32 s)))

/-- Kernel-fast denotation of the goal LHS (`expr 0` in `prob`). -/
noncomputable def denoteGoalLhsK {α : Type u} (ctx : Context α) (prob : Nat) : α :=
  denoteExprAtK ctx (probBodyK prob)

/-- Kernel-fast denotation of the goal RHS (`expr 1` in `prob`). -/
noncomputable def denoteGoalRhsK {α : Type u} (ctx : Context α) (prob : Nat) : α :=
  denoteExprAtK ctx (skipExprAtK (probBodyK prob))

/-- Stream position of hypothesis 0 (`expr 2` in `prob`). -/
noncomputable def probHypsStartK (prob : Nat) : Nat :=
  skipExprAtK (skipExprAtK (probBodyK prob))

/-- Conjunction of `c + 1` input equations starting at stream `s`. -/
noncomputable def hypsLoopLastK {α : Type u} (ctx : Context α) (c : Nat) : Nat → Prop :=
  Nat.rec
    (fun s => denoteExprAtK ctx s = denoteExprAtK ctx (skipExprAtK s))
    (fun _ ih s =>
      denoteExprAtK ctx s = denoteExprAtK ctx (skipExprAtK s) ∧
        ih (skipExprAtK (skipExprAtK s)))
    c

/-- Kernel-fast conjunction of all `probNHypsK prob` input equations in `prob`. -/
noncomputable def hypsHoldK {α : Type u} (ctx : Context α) (prob : Nat) : Prop :=
  Nat.rec True (fun c _ => hypsLoopLastK ctx c (probHypsStartK prob)) (probNHypsK prob)

/-! ## 2. 32-Bit Word Streams & Sentinel-Invariant Slicing -/

/-- Little-endian `Nat` value of a list of 32-bit words. -/
def stream32 : List (BitVec 32) → Nat
  | [] => 0
  | w :: ws => w.toNat + 4294967296 * stream32 ws

private theorem pow32_succ (k : Nat) : 2 ^ (32 * (k + 1)) = 4294967296 * 2 ^ (32 * k) := by
  rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]

theorem stream32_lt (ws : List (BitVec 32)) : stream32 ws < 2 ^ (32 * ws.length) := by
  induction ws with
  | nil => simp [stream32]
  | cons w rest ih =>
    simp only [stream32, List.length_cons, pow32_succ]
    have hw := w.isLt
    omega

theorem stream32_append (xs ys : List (BitVec 32)) :
    stream32 (xs ++ ys) = stream32 xs + 2 ^ (32 * xs.length) * stream32 ys := by
  induction xs with
  | nil => simp [stream32]
  | cons w rest ih =>
    simp only [List.cons_append, stream32, List.length_cons, pow32_succ, ih]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

private theorem w32_add_mul32 (a b : Nat) (ha : a < 4294967296) :
    w32 (a + 4294967296 * b) = a := by
  change (a + 4294967296 * b) &&& (2 ^ 32 - 1) = a
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem drop32_add_mul32 (a b : Nat) (ha : a < 4294967296) :
    drop32 (a + 4294967296 * b) = b := by
  change (a + 4294967296 * b) >>> 32 = b
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem shiftRight_stream32_add (ws : List (BitVec 32)) (extra k : Nat) (hk : k ≤ ws.length) :
    Nat.shiftRight (stream32 ws + 2 ^ (32 * ws.length) * extra) (32 * k) =
      stream32 (ws.drop k) + 2 ^ (32 * (ws.length - k)) * extra := by
  induction k generalizing ws with
  | zero => simp
  | succ k ih =>
    cases ws with
    | nil => simp at hk
    | cons w rest =>
      have hk' : k ≤ rest.length := by simpa using hk
      have hhead : stream32 (w :: rest) + 2 ^ (32 * (w :: rest).length) * extra =
          w.toNat + 4294967296 * (stream32 rest + 2 ^ (32 * rest.length) * extra) := by
        simp only [stream32, List.length_cons, pow32_succ]
        rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      have hsh : 32 * (k + 1) = 32 + 32 * k := by omega
      change (stream32 (w :: rest) + 2 ^ (32 * (w :: rest).length) * extra) >>> (32 * (k + 1)) = _
      rw [hhead, hsh, Nat.shiftRight_add]
      change Nat.shiftRight (drop32 _) (32 * k) = _
      rw [drop32_add_mul32 _ _ w.isLt, ih rest hk']
      simp

theorem w32_shiftRight_stream32 (ws : List (BitVec 32)) (extra idx : Nat) (hi : idx < ws.length) :
    w32 (Nat.shiftRight (stream32 ws + 2 ^ (32 * ws.length) * extra) (32 * idx)) =
      (ws[idx]).toNat := by
  rw [shiftRight_stream32_add ws extra idx (Nat.le_of_lt hi)]
  have hdrop := List.drop_eq_getElem_cons hi
  rw [hdrop]
  have hlen : ws.length - idx = ((ws.drop (idx + 1)).length + 1) := by
    rw [List.length_drop]; omega
  rw [hlen, pow32_succ]
  simp only [stream32]
  rw [Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
  exact w32_add_mul32 _ _ ws[idx].isLt

/-! ## 3. Sequence Denotation, RPN Flatten Soundness & Normalization Laws -/

/-- Right-associated denotation of a non-empty list of elements in `α`. -/
noncomputable def listDenote {α : Type u} (ctx : Context α) : List α → α
  | [] => Var.denote ctx 0
  | [x] => x
  | x :: y :: rest => ctx.op x (listDenote ctx (y :: rest))

/-- Convert a non-empty `u32` variable list into an `Init.Grind.AC.Seq`. -/
def seqOfBv32 : List (BitVec 32) → Seq
  | [] => .var 0
  | [x] => .var x.toNat
  | x :: y :: rest => .cons x.toNat (seqOfBv32 (y :: rest))

/-- Denotation of a `u32` variable sequence via `Context`. -/
noncomputable def seqDenote {α : Type u} (ctx : Context α) (xs : List (BitVec 32)) : α :=
  (seqOfBv32 xs).denote ctx

theorem seqDenote_eq_listDenote {α : Type u} (ctx : Context α) (xs : List (BitVec 32)) :
    seqDenote ctx xs = listDenote ctx (xs.map fun v => Var.denote ctx v.toNat) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y tl =>
      change ctx.op (Var.denote ctx x.toNat) (seqDenote ctx (y :: tl)) = _
      rw [ih]; rfl

theorem listDenote_append {α : Type u} (ctx : Context α) [inst : Std.Associative ctx.op]
    {xs ys : List α} (hxs : xs ≠ []) (hys : ys ≠ []) :
    listDenote ctx (xs ++ ys) = ctx.op (listDenote ctx xs) (listDenote ctx ys) := by
  induction xs with
  | nil => exact absurd rfl hxs
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => exact absurd rfl hys
      | cons y yt => rfl
    | cons x2 xt =>
      change ctx.op x (listDenote ctx ((x2 :: xt) ++ ys)) =
        ctx.op (ctx.op x (listDenote ctx (x2 :: xt))) (listDenote ctx ys)
      rw [ih (List.cons_ne_nil _ _), Std.Associative.assoc (self := inst)]

theorem seqDenote_append {α : Type u} (ctx : Context α) [Std.Associative ctx.op]
    {xs ys : List (BitVec 32)} (hxs : xs ≠ []) (hys : ys ≠ []) :
    seqDenote ctx (xs ++ ys) = ctx.op (seqDenote ctx xs) (seqDenote ctx ys) := by
  rw [seqDenote_eq_listDenote, seqDenote_eq_listDenote, seqDenote_eq_listDenote, List.map_append]
  exact listDenote_append ctx (by simpa using hxs) (by simpa using hys)

/-- Pure single-token transition of `ac_flatten_rpn`. -/
def rpnFlatStep (st : Option (Nat × List (BitVec 32))) (tok : BitVec 32) :
    Option (Nat × List (BitVec 32)) :=
  match st with
  | none => none
  | some (d, acc) =>
    if tok.toNat < 2147483648 then
      some (d + 1, acc ++ [tok])
    else if tok == 0x80000000#32 && decide (2 ≤ d) then
      some (d - 1, acc)
    else
      none

/-- Pure full-stream run of `ac_flatten_rpn`. -/
def rpnFlatRun (toks : List (BitVec 32)) : Option (Nat × List (BitVec 32)) :=
  toks.foldl rpnFlatStep (some (0, []))

private theorem foldl_rpnFlatStep_none (toks : List (BitVec 32)) :
    toks.foldl rpnFlatStep none = none := by
  induction toks with
  | nil => rfl
  | cons _ rest ih => exact ih

private theorem rpnLoopK_stream32_invariant {α : Type u} (ctx : Context α)
    [inst : Std.Associative ctx.op] (toks : List (BitVec 32)) (extra : Nat)
    (stk : List α) (d : Nat) (acc : List (BitVec 32))
    (hd : stk.length = d) (hlen : d ≤ acc.length) (h0 : d = 0 → acc = [])
    (hden : d ≠ 0 → listDenote ctx stk.reverse = seqDenote ctx acc)
    {vars : List (BitVec 32)}
    (hrun : toks.foldl rpnFlatStep (some (d, acc)) = some (1, vars)) :
    0 < vars.length ∧
      rpnLoopK ctx toks.length (stream32 toks + 2 ^ (32 * toks.length) * extra) stk =
        seqDenote ctx vars := by
  induction toks generalizing extra stk d acc with
  | nil =>
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    refine ⟨by omega, ?_⟩
    cases stk with
    | nil => simp at hd
    | cons top rest =>
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hd)
      subst hrest
      have h1 := hden (by decide)
      change top = seqDenote ctx acc
      exact h1
  | cons tok rest ih =>
    have hhead : stream32 (tok :: rest) + 2 ^ (32 * (tok :: rest).length) * extra =
        tok.toNat + 4294967296 * (stream32 rest + 2 ^ (32 * rest.length) * extra) := by
      simp only [stream32, List.length_cons, pow32_succ]
      rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    have hstep : rpnLoopK ctx (tok :: rest).length
        (stream32 (tok :: rest) + 2 ^ (32 * (tok :: rest).length) * extra) stk =
        rpnLoopK ctx rest.length (stream32 rest + 2 ^ (32 * rest.length) * extra)
          (rpnStepK ctx tok.toNat stk) := by
      change rpnLoopK ctx rest.length (drop32 _) (rpnStepK ctx (w32 _) stk) = _
      rw [hhead, w32_add_mul32 _ _ tok.isLt, drop32_add_mul32 _ _ tok.isLt]
    rw [hstep]
    simp only [List.foldl_cons, rpnFlatStep] at hrun
    split at hrun
    · next hlt =>
      have hblt : Nat.blt tok.toNat 2147483648 = true := Nat.blt_eq.mpr hlt
      have hrpn : rpnStepK ctx tok.toNat stk = Var.denote ctx tok.toNat :: stk := by
        unfold rpnStepK; rw [hblt]
      rw [hrpn]
      refine ih extra (Var.denote ctx tok.toNat :: stk) (d + 1) (acc ++ [tok])
        (by simp [hd]) (by simp; omega) (by omega) (fun _ => ?_) hrun
      by_cases hd0 : d = 0
      · have hstk : stk = [] := List.eq_nil_of_length_eq_zero (hd.trans hd0)
        rw [hstk, h0 hd0]; rfl
      · have hneS : stk.reverse ≠ [] := by
          intro h
          exact hd0 (hd.symm.trans (List.length_eq_zero_iff.mpr (List.reverse_eq_nil_iff.mp h)))
        have hneA : acc ≠ [] := List.ne_nil_of_length_pos (by omega)
        rw [List.reverse_cons, listDenote_append ctx hneS (List.cons_ne_nil _ _),
          seqDenote_append ctx hneA (List.cons_ne_nil _ _), hden hd0]
        rfl
    · next hge =>
      split at hrun
      · next hop =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hop
        rcases hop with ⟨rfl, hd2⟩
        cases stk with
        | nil => simp at hd; omega
        | cons b stk1 =>
          cases stk1 with
          | nil => simp at hd; omega
          | cons a stk2 =>
            have hrpn : rpnStepK ctx (0x80000000#32 : BitVec 32).toNat (b :: a :: stk2) =
                ctx.op a b :: stk2 := rfl
            rw [hrpn]
            refine ih extra (ctx.op a b :: stk2) (d - 1) acc
              (by simp at hd ⊢; omega) (by omega) (by omega) (fun _ => ?_) hrun
            have hp : listDenote ctx (ctx.op a b :: stk2).reverse =
                listDenote ctx (b :: a :: stk2).reverse := by
              rw [List.reverse_cons, List.reverse_cons, List.reverse_cons, List.append_assoc]
              cases hrev : stk2.reverse with
              | nil => rfl
              | cons z zs =>
                change listDenote ctx ((z :: zs) ++ [ctx.op a b]) =
                  listDenote ctx ((z :: zs) ++ [a, b])
                rw [listDenote_append ctx (List.cons_ne_nil _ _) (List.cons_ne_nil _ _),
                  listDenote_append ctx (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]
                rfl
            rw [hp]
            exact hden (by omega)
      · rw [foldl_rpnFlatStep_none] at hrun; cases hrun

/-- **RPN Flatten Soundness**: if `rpnFlatRun toks = some (1, vars)`, then `vars` is non-empty and
`denoteExprAtK` at a stream starting with `(toks.length :: toks)` equals `seqDenote ctx vars`. -/
theorem denoteExprAtK_of_rpnFlatRun {α : Type u} (ctx : Context α) [Std.Associative ctx.op]
    (lenW : BitVec 32) (toks : List (BitVec 32)) (tail : List (BitVec 32)) (extra : Nat)
    (hlen : lenW.toNat = toks.length)
    {vars : List (BitVec 32)} (hrun : rpnFlatRun toks = some (1, vars)) :
    0 < vars.length ∧
      denoteExprAtK ctx
        (stream32 ((lenW :: toks) ++ tail) + 2 ^ (32 * ((lenW :: toks) ++ tail).length) * extra) =
        seqDenote ctx vars := by
  have hs : stream32 ((lenW :: toks) ++ tail) +
        2 ^ (32 * ((lenW :: toks) ++ tail).length) * extra =
      lenW.toNat + 4294967296 *
        (stream32 toks + 2 ^ (32 * toks.length) *
          (stream32 tail + 2 ^ (32 * tail.length) * extra)) := by
    simp only [List.cons_append, stream32, stream32_append, List.length_cons,
      List.length_append, pow32_succ, Nat.mul_add, Nat.pow_add]
    grind
  unfold denoteExprAtK
  rw [hs, w32_add_mul32 _ _ lenW.isLt, drop32_add_mul32 _ _ lenW.isLt, hlen]
  exact rpnLoopK_stream32_invariant ctx toks _ [] 0 [] rfl (Nat.le_refl _) (fun _ => rfl)
    (fun h => absurd rfl h) hrun

theorem skipExprAtK_stream32 (lenW : BitVec 32) (toks tail : List (BitVec 32)) (extra : Nat)
    (hlen : lenW.toNat = toks.length) :
    skipExprAtK
      (stream32 ((lenW :: toks) ++ tail) + 2 ^ (32 * ((lenW :: toks) ++ tail).length) * extra) =
      stream32 tail + 2 ^ (32 * tail.length) * extra := by
  have h1 : w32 (stream32 ((lenW :: toks) ++ tail) +
      2 ^ (32 * ((lenW :: toks) ++ tail).length) * extra) = lenW.toNat := by
    have h0 := w32_shiftRight_stream32 ((lenW :: toks) ++ tail) extra 0 (by simp)
    simpa using h0
  unfold skipExprAtK
  rw [h1, hlen]
  have hsh := shiftRight_stream32_add ((lenW :: toks) ++ tail) extra (1 + toks.length)
    (by simp; omega)
  have hdrop : ((lenW :: toks) ++ tail).drop (1 + toks.length) = tail := by
    rw [Nat.add_comm, List.cons_append, List.drop_succ_cons, List.drop_left]
  have hrem : ((lenW :: toks) ++ tail).length - (1 + toks.length) = tail.length := by
    simp; omega
  rw [hdrop, hrem] at hsh
  exact hsh

/-! ### `erase0` Soundness (`LawfulIdentity`) -/

/-- Erase `0#32` atoms from `xs`, keeping `[0#32]` if all elements were `0#32`. -/
def erase0Bv32 (xs : List (BitVec 32)) : List (BitVec 32) :=
  if (xs.filter (· != 0#32)).isEmpty then [0#32] else xs.filter (· != 0#32)

theorem erase0Bv32_pos {xs : List (BitVec 32)} : 0 < (erase0Bv32 xs).length := by
  unfold erase0Bv32
  split
  · simp
  · next h => exact List.length_pos_iff.mpr (by simpa using h)

theorem seqDenote_erase0Bv32 {α : Type u} (ctx : Context α)
    [instI : Std.LawfulIdentity ctx.op (Var.denote ctx 0)]
    (xs : List (BitVec 32)) (hpos : 0 < xs.length) :
    seqDenote ctx (erase0Bv32 xs) = seqDenote ctx xs := by
  induction xs with
  | nil => simp at hpos
  | cons x rest ih =>
    cases rest with
    | nil =>
      unfold erase0Bv32
      by_cases hx : x = 0#32
      · subst hx; simp [seqDenote, seqOfBv32]
      · have hne : (x != 0#32) = true := bne_iff_ne.mpr hx
        simp [hne]
    | cons y tl =>
      have hrestPos : 0 < (y :: tl).length := by simp
      have hcons : seqDenote ctx (x :: y :: tl) =
          ctx.op (Var.denote ctx x.toNat) (seqDenote ctx (y :: tl)) := rfl
      rw [hcons, ← ih hrestPos]
      unfold erase0Bv32
      by_cases hx : x = 0#32
      · subst hx
        simp only [bne_self_eq_false, Bool.false_eq_true, not_false_eq_true,
          List.filter_cons_of_neg]
        change _ = ctx.op (Var.denote ctx 0) _
        rw [Std.LawfulLeftIdentity.left_id (self := instI.toLawfulLeftIdentity)]
      · have hne : (x != 0#32) = true := bne_iff_ne.mpr hx
        have hfc : List.filter (· != 0#32) (x :: y :: tl) =
            x :: List.filter (· != 0#32) (y :: tl) := by
          simp [List.filter_cons, hne]
        rw [hfc]
        cases hf : List.filter (· != 0#32) (y :: tl) with
        | nil =>
          simp only [List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte]
          change Var.denote ctx x.toNat = ctx.op (Var.denote ctx x.toNat) (Var.denote ctx 0)
          exact (Std.LawfulRightIdentity.right_id (self := instI.toLawfulRightIdentity) _).symm
        | cons z zs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          rfl

/-! ### Permutation (`sort`) Soundness (`Commutative`) -/

theorem listDenote_perm {α : Type u} (ctx : Context α)
    [instA : Std.Associative ctx.op] [instC : Std.Commutative ctx.op]
    {xs ys : List α} (hp : List.Perm xs ys) :
    listDenote ctx xs = listDenote ctx ys := by
  induction hp with
  | nil => rfl
  | cons x hperm ih =>
    rename_i l1 l2
    cases l1 with
    | nil =>
      have hl2 : l2 = [] := hperm.nil_eq.symm
      subst hl2; rfl
    | cons a as =>
      cases l2 with
      | nil =>
        have hl1 : a :: as = [] := hperm.symm.nil_eq.symm
        cases hl1
      | cons b bs =>
        simp only [listDenote]
        rw [ih]
  | swap x y l =>
    cases l with
    | nil =>
      simp only [listDenote]
      exact Std.Commutative.comm (self := instC) y x
    | cons z zs =>
      simp only [listDenote]
      rw [← Std.Associative.assoc (self := instA),
        Std.Commutative.comm (self := instC) y x,
        Std.Associative.assoc (self := instA)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem seqDenote_perm {α : Type u} (ctx : Context α)
    [Std.Associative ctx.op] [Std.Commutative ctx.op]
    {xs ys : List (BitVec 32)} (hp : List.Perm xs ys) :
    seqDenote ctx xs = seqDenote ctx ys := by
  rw [seqDenote_eq_listDenote, seqDenote_eq_listDenote]
  exact listDenote_perm ctx (hp.map _)

/-! ### `eraseDup` Soundness (`IdempotentOp`) -/

/-- Collapse adjacent equal elements starting after `prev`. -/
def dedupAux (prev : BitVec 32) : List (BitVec 32) → List (BitVec 32)
  | [] => []
  | x :: rest => if x == prev then dedupAux prev rest else x :: dedupAux x rest

/-- Collapse adjacent equal `u32` atoms in `xs`. -/
def dedupBv32 : List (BitVec 32) → List (BitVec 32)
  | [] => []
  | x :: rest => x :: dedupAux x rest

theorem dedupAux_snoc (prev : BitVec 32) (xs : List (BitVec 32)) (v : BitVec 32) :
    dedupAux prev (xs ++ [v]) =
      if v == (dedupAux prev xs).getLastD prev then dedupAux prev xs
      else dedupAux prev xs ++ [v] := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, dedupAux]
    split
    · exact ih prev
    · rw [ih x]
      have hlast : (x :: dedupAux x rest).getLastD prev = (dedupAux x rest).getLastD x := by
        cases dedupAux x rest <;> rfl
      rw [hlast]
      split <;> simp

theorem seqDenote_dedupBv32 {α : Type u} (ctx : Context α)
    [instA : Std.Associative ctx.op] [instD : Std.IdempotentOp ctx.op]
    (xs : List (BitVec 32)) :
    seqDenote ctx (dedupBv32 xs) = seqDenote ctx xs := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    suffices ∀ (p : BitVec 32) (l : List (BitVec 32)),
        seqDenote ctx (p :: dedupAux p l) = seqDenote ctx (p :: l) from this x rest
    intro p0 l
    induction l generalizing p0 with
    | nil => rfl
    | cons y tl ih =>
      simp only [dedupAux]
      by_cases hy : (y == p0) = true
      · simp only [hy, ↓reduceIte]
        have heq : y = p0 := eq_of_beq hy
        subst heq
        rw [ih y]
        cases tl with
        | nil =>
          change Var.denote ctx y.toNat = ctx.op (Var.denote ctx y.toNat) (Var.denote ctx y.toNat)
          exact (Std.IdempotentOp.idempotent (self := instD) _).symm
        | cons z zs =>
          change ctx.op (Var.denote ctx y.toNat) (seqDenote ctx (z :: zs)) =
            ctx.op (Var.denote ctx y.toNat)
              (ctx.op (Var.denote ctx y.toNat) (seqDenote ctx (z :: zs)))
          rw [← Std.Associative.assoc (self := instA),
            Std.IdempotentOp.idempotent (self := instD)]
      · simp only [hy]
        change ctx.op (Var.denote ctx p0.toNat) (seqDenote ctx (y :: dedupAux y tl)) =
          ctx.op (Var.denote ctx p0.toNat) (seqDenote ctx (y :: tl))
        rw [ih y]

/-! ### Combined `NormRel` & `AcAlgOk` -/

/-- Algebraic laws required by `flags` (`1` = `Comm`, `2` = `Idem`, `4` = `LawfulIdentity`). -/
def AcAlgOk {α : Type u} (ctx : Context α) (flags : Nat) : Prop :=
  Std.Associative ctx.op ∧
  (flags &&& 1 ≠ 0 → Std.Commutative ctx.op) ∧
  (flags &&& 2 ≠ 0 → Std.IdempotentOp ctx.op) ∧
  (flags &&& 4 ≠ 0 → Std.LawfulIdentity ctx.op (Var.denote ctx 0))

/-- Ring/group-free relational contract of `ac_norm_seq(arr, tmp, n, flags)`. -/
def NormRel (flags : BitVec 32) (ys xs : List (BitVec 32)) : Prop :=
  ∃ s1 s2 : List (BitVec 32),
    s1 = (if flags &&& 4#32 != 0#32 then erase0Bv32 xs else xs) ∧
    (if flags &&& 1#32 != 0#32 then List.Perm s2 s1 else s2 = s1) ∧
    ys = (if flags &&& 2#32 != 0#32 then dedupBv32 s2 else s2)

theorem NormRel.sound {α : Type u} {ctx : Context α} {flags : BitVec 32}
    (halg : AcAlgOk ctx flags.toNat) {ys xs : List (BitVec 32)}
    (hpos : 0 < xs.length) (hn : NormRel flags ys xs) :
    0 < ys.length ∧ seqDenote ctx ys = seqDenote ctx xs := by
  rcases halg with ⟨hAssoc, hComm, hIdem, hId⟩
  haveI : Std.Associative ctx.op := hAssoc
  rcases hn with ⟨s1, s2, hs1, hs2, hys⟩
  have hs1Info : 0 < s1.length ∧ seqDenote ctx s1 = seqDenote ctx xs := by
    subst hs1
    by_cases h4 : (flags &&& 4#32 != 0#32) = true
    · simp only [h4, ↓reduceIte]
      have h4n : flags.toNat &&& 4 ≠ 0 := by
        have hne : flags &&& 4#32 ≠ 0#32 := bne_iff_ne.mp h4
        intro hz
        exact hne (BitVec.eq_of_toNat_eq (by simpa [BitVec.toNat_and] using hz))
      haveI := hId h4n
      exact ⟨erase0Bv32_pos, seqDenote_erase0Bv32 ctx xs hpos⟩
    · simp only [h4]
      exact ⟨hpos, rfl⟩
  have hs2Info : 0 < s2.length ∧ seqDenote ctx s2 = seqDenote ctx s1 := by
    by_cases h1 : (flags &&& 1#32 != 0#32) = true
    · simp only [h1, ↓reduceIte] at hs2
      have h1n : flags.toNat &&& 1 ≠ 0 := by
        have hne : flags &&& 1#32 ≠ 0#32 := bne_iff_ne.mp h1
        intro hz
        exact hne (BitVec.eq_of_toNat_eq (by simpa [BitVec.toNat_and] using hz))
      haveI := hComm h1n
      exact ⟨hs2.length_eq ▸ hs1Info.1, seqDenote_perm ctx hs2⟩
    · simp only [h1] at hs2
      subst hs2
      exact ⟨hs1Info.1, rfl⟩
  subst hys
  by_cases h2 : (flags &&& 2#32 != 0#32) = true
  · simp only [h2, ↓reduceIte]
    have h2n : flags.toNat &&& 2 ≠ 0 := by
      have hne : flags &&& 2#32 ≠ 0#32 := bne_iff_ne.mp h2
      intro hz
      exact hne (BitVec.eq_of_toNat_eq (by simpa [BitVec.toNat_and] using hz))
    haveI := hIdem h2n
    have hdpos : 0 < (dedupBv32 s2).length := by
      cases s2 with
      | nil => simp at hs2Info
      | cons _ _ => simp [dedupBv32]
    exact ⟨hdpos, (seqDenote_dedupBv32 ctx s2).trans (hs2Info.2.trans hs1Info.2)⟩
  · simp only [h2]
    exact ⟨hs2Info.1, hs2Info.2.trans hs1Info.2⟩

/-- Congruence of `seqDenote` under framed rewriting `pre ++ pat ++ suf -> pre ++ rep ++ suf`. -/
theorem seqDenote_framed_congr {α : Type u} (ctx : Context α) [Std.Associative ctx.op]
    (pre pat rep suf : List (BitVec 32))
    (hpat : 0 < pat.length) (hrep : 0 < rep.length)
    (heq : seqDenote ctx pat = seqDenote ctx rep) :
    seqDenote ctx (pre ++ pat ++ suf) = seqDenote ctx (pre ++ rep ++ suf) := by
  have hp1 : pat ≠ [] := List.ne_nil_of_length_pos hpat
  have hr1 : rep ≠ [] := List.ne_nil_of_length_pos hrep
  have hmid : seqDenote ctx (pre ++ pat) = seqDenote ctx (pre ++ rep) := by
    cases pre with
    | nil => simpa using heq
    | cons a as =>
      rw [seqDenote_append ctx (List.cons_ne_nil _ _) hp1,
        seqDenote_append ctx (List.cons_ne_nil _ _) hr1, heq]
  cases suf with
  | nil => simpa using hmid
  | cons b bs =>
    have hpp : pre ++ pat ≠ [] := by simp [hp1]
    have hpr : pre ++ rep ≠ [] := by simp [hr1]
    rw [seqDenote_append ctx hpp (List.cons_ne_nil _ _),
      seqDenote_append ctx hpr (List.cons_ne_nil _ _), hmid]

/-! ## 4. Direct Bridge to `Init.Grind.AC.Expr` -/

/-- Encode an `Init.Grind.AC.Expr` (with variable indices `< 2^31`) into RPN `u32` tokens. -/
def encodeAcExprRpn : Expr → List (BitVec 32)
  | .var x => [BitVec.ofNat 32 x]
  | .op a b => encodeAcExprRpn a ++ encodeAcExprRpn b ++ [0x80000000#32]

/-- Bounded variable predicate on `Init.Grind.AC.Expr` (`x < 2^31`). -/
def ExprVarsLt (e : Expr) : Prop :=
  match e with
  | .var x => x < 2147483648
  | .op a b => ExprVarsLt a ∧ ExprVarsLt b

private theorem rpnLoopK_encodeAcExpr {α : Type u} (ctx : Context α)
    (e : Expr) (hv : ExprVarsLt e) (rest : List (BitVec 32)) (extra : Nat) (stk : List α) :
    rpnLoopK ctx (encodeAcExprRpn e ++ rest).length
      (stream32 (encodeAcExprRpn e ++ rest) + 2 ^ (32 * (encodeAcExprRpn e ++ rest).length) * extra)
      stk =
    rpnLoopK ctx rest.length (stream32 rest + 2 ^ (32 * rest.length) * extra)
      (e.denote ctx :: stk) := by
  induction e generalizing rest stk with
  | var x =>
    have hx : x < 2147483648 := hv
    have hx32 : x < 2 ^ 32 := Nat.lt_trans hx (by decide)
    have hbv : (BitVec.ofNat 32 x).toNat = x := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx32]
    have hhead : stream32 (BitVec.ofNat 32 x :: rest) +
        2 ^ (32 * (BitVec.ofNat 32 x :: rest).length) * extra =
        (BitVec.ofNat 32 x).toNat +
          4294967296 * (stream32 rest + 2 ^ (32 * rest.length) * extra) := by
      simp only [stream32, List.length_cons, pow32_succ]
      rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    simp only [encodeAcExprRpn, List.singleton_append]
    change rpnLoopK ctx rest.length (drop32 _) (rpnStepK ctx (w32 _) stk) = _
    rw [hhead, w32_add_mul32 _ _ (BitVec.isLt _), drop32_add_mul32 _ _ (BitVec.isLt _), hbv]
    have hblt : Nat.blt x 2147483648 = true := Nat.blt_eq.mpr hx
    unfold rpnStepK; rw [hblt]
  | op a b iha ihb =>
    rcases hv with ⟨hva, hvb⟩
    simp only [encodeAcExprRpn, List.append_assoc, List.singleton_append]
    rw [iha hva (encodeAcExprRpn b ++ 0x80000000#32 :: rest) stk,
      ihb hvb (0x80000000#32 :: rest) (a.denote ctx :: stk)]
    have hhead : stream32 (0x80000000#32 :: rest) +
        2 ^ (32 * (0x80000000#32 :: rest).length) * extra =
        (0x80000000#32 : BitVec 32).toNat +
          4294967296 * (stream32 rest + 2 ^ (32 * rest.length) * extra) := by
      simp only [stream32, List.length_cons, pow32_succ]
      rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    change rpnLoopK ctx rest.length (drop32 _) (rpnStepK ctx (w32 _) _) = _
    rw [hhead, w32_add_mul32 _ _ (BitVec.isLt _), drop32_add_mul32 _ _ (BitVec.isLt _)]
    rfl

/-- `denoteExprAtK` on an encoded `Init.Grind.AC.Expr` agrees with `Expr.denote`. -/
theorem denoteExprAtK_encodeAcExpr {α : Type u} (ctx : Context α)
    (e : Expr) (hv : ExprVarsLt e) (tail : List (BitVec 32)) (extra : Nat)
    (hlenLt : (encodeAcExprRpn e).length < 4294967296) :
    let toks := encodeAcExprRpn e
    let lenW := BitVec.ofNat 32 toks.length
    denoteExprAtK ctx
      (stream32 ((lenW :: toks) ++ tail) + 2 ^ (32 * ((lenW :: toks) ++ tail).length) * extra) =
      e.denote ctx := by
  intro toks lenW
  have hlen : lenW.toNat = toks.length := by
    dsimp only [lenW]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]
  have hs : stream32 ((lenW :: toks) ++ tail) +
        2 ^ (32 * ((lenW :: toks) ++ tail).length) * extra =
      lenW.toNat + 4294967296 *
        (stream32 toks + 2 ^ (32 * toks.length) *
          (stream32 tail + 2 ^ (32 * tail.length) * extra)) := by
    simp only [List.cons_append, stream32, stream32_append, List.length_cons,
      List.length_append, pow32_succ, Nat.mul_add, Nat.pow_add]
    grind
  unfold denoteExprAtK
  rw [hs, w32_add_mul32 _ _ lenW.isLt, drop32_add_mul32 _ _ lenW.isLt, hlen]
  have h1 := rpnLoopK_encodeAcExpr ctx e hv [] (stream32 tail + 2 ^ (32 * tail.length) * extra) []
  simp only [List.append_nil] at h1
  dsimp only [toks]
  rw [h1]
  rfl

/-! ## 5. Word-Indexed Expression & Mode 0 / Mode 1 Certificate Soundness -/

/-- Slice `len` 32-bit words starting at word index `off`. -/
def slice32 (ws : List (BitVec 32)) (off len : Nat) : List (BitVec 32) :=
  (ws.drop off).take len

/-- Word-offset expression flatten certificate: at `pos` in `ps`, `ps[pos]` is `n_toks`,
`pos + 1 + n_toks ≤ ps.length`, and `rpnFlatRun` produces `vars`. -/
def ExprFlattensAt (ps : List (BitVec 32)) (pos : Nat) (vars : List (BitVec 32)) : Prop :=
  ∃ hlt : pos < ps.length,
    let n_toks := ps[pos].toNat
    pos + 1 + n_toks ≤ ps.length ∧
    rpnFlatRun (slice32 ps (pos + 1) n_toks) = some (1, vars)

theorem denoteExprAt_of_flattensAt {α : Type u} (ctx : Context α) [Std.Associative ctx.op]
    (ps : List (BitVec 32)) (extra pos : Nat) {vars : List (BitVec 32)}
    (hf : ExprFlattensAt ps pos vars) :
    ∃ hlt : pos < ps.length,
      let nextPos := pos + 1 + ps[pos].toNat
      0 < vars.length ∧
      nextPos ≤ ps.length ∧
      denoteExprAtK ctx
        (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * pos)) =
        seqDenote ctx vars ∧
      skipExprAtK (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * pos)) =
        Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * nextPos) := by
  rcases hf with ⟨hlt, hle, hrun⟩
  refine ⟨hlt, ?_⟩
  dsimp only
  let lenW := ps[pos]
  let n_toks := lenW.toNat
  let toks := slice32 ps (pos + 1) n_toks
  let tail := ps.drop (pos + 1 + n_toks)
  have htoksLen : toks.length = n_toks := by
    simp only [toks, slice32, List.length_take, List.length_drop, n_toks, lenW]; omega
  have hdrop : ps.drop pos = (lenW :: toks) ++ tail := by
    rw [List.drop_eq_getElem_cons hlt]
    simp only [List.cons_append, List.cons.injEq, true_and, lenW, toks, slice32, tail, n_toks]
    have htd := List.take_append_drop n_toks (ps.drop (pos + 1))
    have hadd : n_toks + (pos + 1) = pos + 1 + n_toks := by omega
    rw [List.drop_drop, Nat.add_comm (pos + 1) n_toks, hadd] at htd
    exact htd.symm
  have hremLen : ps.length - pos = ((lenW :: toks) ++ tail).length := by
    have := congrArg List.length hdrop
    simpa [List.length_drop] using this
  have hshPos := shiftRight_stream32_add ps extra pos (Nat.le_of_lt hlt)
  rw [hdrop, hremLen] at hshPos
  have ⟨hvPos, hden⟩ := denoteExprAtK_of_rpnFlatRun ctx lenW toks tail extra htoksLen.symm hrun
  have hskip := skipExprAtK_stream32 lenW toks tail extra htoksLen.symm
  have hshNext := shiftRight_stream32_add ps extra (pos + 1 + n_toks) hle
  have htailLen : ps.length - (pos + 1 + n_toks) = tail.length := by
    simp [tail]
  refine ⟨hvPos, hle, ?_, ?_⟩
  · rw [hshPos]; exact hden
  · rw [hshPos, hskip, hshNext, htailLen]

/-- Mode 0 (`AC_NORM_EQ`) pure word-level validity predicate (`cert` empty). -/
def AcMode0Valid (ps : List (BitVec 32)) : Prop :=
  5 ≤ ps.length ∧
  ps[0]?.getD 0#32 = BitVec.ofNat 32 acMagic ∧
  ps[1]?.getD 1#32 = 0#32 ∧
  ∃ (flags : BitVec 32) (va vb na nb : List (BitVec 32)),
    ps[2]? = some flags ∧
    ps[3]? = some 0#32 ∧
    ExprFlattensAt ps 4 va ∧
    (∃ h4 : 4 < ps.length, ExprFlattensAt ps (5 + ps[4].toNat) vb) ∧
    NormRel flags na va ∧
    NormRel flags nb vb ∧
    na = nb

theorem AcMode0Valid.sound {α : Type u} {ctx : Context α} {ps : List (BitVec 32)} (extra : Nat)
    (h : AcMode0Valid ps)
    (halg : AcAlgOk ctx (probFlagsK (stream32 ps + 2 ^ (32 * ps.length) * extra))) :
    denoteGoalLhsK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra) =
    denoteGoalRhsK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra) := by
  rcases h with ⟨hlen5, _, _, flags, va, vb, na, nb, hf2, _, hflA, ⟨h4, hflB⟩, hnA, hnB, heq⟩
  have hprobFlags : probFlagsK (stream32 ps + 2 ^ (32 * ps.length) * extra) = flags.toNat := by
    have hw := w32_shiftRight_stream32 ps extra 2 (by omega)
    have hp2 : ps[2]'(by omega) = flags := by
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hf2; exact hf2
    simpa [probFlagsK, hp2] using hw
  rw [hprobFlags] at halg
  haveI : Std.Associative ctx.op := halg.1
  obtain ⟨_, hvaPos, _, hdenA, hskipA⟩ := denoteExprAt_of_flattensAt ctx ps extra 4 hflA
  obtain ⟨_, hvbPos, _, hdenB, _⟩ := denoteExprAt_of_flattensAt ctx ps extra (5 + ps[4].toNat) hflB
  have hna := NormRel.sound halg hvaPos hnA
  have hnb := NormRel.sound halg hvbPos hnB
  have hposR : 4 + 1 + ps[4].toNat = 5 + ps[4].toNat := by omega
  unfold denoteGoalLhsK denoteGoalRhsK probBodyK
  change denoteExprAtK ctx (Nat.shiftRight _ (32 * 4)) =
    denoteExprAtK ctx (skipExprAtK (Nat.shiftRight _ (32 * 4)))
  rw [hdenA, hskipA, hposR, hdenB, ← hna.2, ← hnb.2, heq]

/-- Validated hypothesis offset table produced by `ac_scan_hyps`: maps each `k < offs.length` to
its word position `offs[k]` in `ps`, advancing from `pos0` to `posEnd`. -/
inductive ScanHypsRel (ps : List (BitVec 32)) (pos0 : Nat) : Nat → List (BitVec 32) → Prop
  | nil : ScanHypsRel ps pos0 pos0 []
  | snoc {pos : Nat} {offs : List (BitVec 32)}
      (hprev : ScanHypsRel ps pos0 pos offs)
      (hl : pos < ps.length)
      (hr : pos + 1 + ps[pos].toNat < ps.length)
      (hend : pos + 1 + ps[pos].toNat + 1 + ps[pos + 1 + ps[pos].toNat].toNat ≤ ps.length) :
      ScanHypsRel ps pos0
        (pos + 1 + ps[pos].toNat + 1 + ps[pos + 1 + ps[pos].toNat].toNat)
        (offs ++ [BitVec.ofNat 32 pos])

private theorem skipExprAtK_at_pos (ps : List (BitVec 32)) (extra pos : Nat)
    (hl : pos < ps.length) (hle : pos + 1 + ps[pos].toNat ≤ ps.length) :
    skipExprAtK (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * pos)) =
      Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra)
        (32 * (pos + 1 + ps[pos].toNat)) := by
  let lenW := ps[pos]
  let n_toks := lenW.toNat
  let toks := slice32 ps (pos + 1) n_toks
  let tail := ps.drop (pos + 1 + n_toks)
  have htoksLen : lenW.toNat = toks.length := by
    simp only [toks, slice32, List.length_take, List.length_drop, n_toks, lenW]; omega
  have hdrop : ps.drop pos = (lenW :: toks) ++ tail := by
    rw [List.drop_eq_getElem_cons hl]
    simp only [List.cons_append, List.cons.injEq, true_and, lenW, toks, slice32, tail, n_toks]
    have htd := List.take_append_drop n_toks (ps.drop (pos + 1))
    have hadd : n_toks + (pos + 1) = pos + 1 + n_toks := by omega
    rw [List.drop_drop, Nat.add_comm (pos + 1) n_toks, hadd] at htd
    exact htd.symm
  have hremLen : ps.length - pos = ((lenW :: toks) ++ tail).length := by
    have := congrArg List.length hdrop
    simpa [List.length_drop] using this
  have hshPos := shiftRight_stream32_add ps extra pos (Nat.le_of_lt hl)
  rw [hdrop, hremLen] at hshPos
  have hskip := skipExprAtK_stream32 lenW toks tail extra htoksLen
  have hshNext := shiftRight_stream32_add ps extra (pos + 1 + n_toks) hle
  have htailLen : ps.length - (pos + 1 + n_toks) = tail.length := by simp [tail]
  rw [hshPos, hskip, hshNext, htailLen]

private def hypsAllK {α : Type u} (ctx : Context α) : Nat → Nat → Prop
  | 0, _ => True
  | k + 1, s =>
    denoteExprAtK ctx s = denoteExprAtK ctx (skipExprAtK s) ∧
      hypsAllK ctx k (skipExprAtK (skipExprAtK s))

private theorem hypsLoopLastK_imp_hypsAllK {α : Type u} (ctx : Context α) (c s : Nat) :
    hypsLoopLastK ctx c s → hypsAllK ctx (c + 1) s := by
  induction c generalizing s with
  | zero => intro h; exact ⟨h, trivial⟩
  | succ c ih =>
    rintro ⟨h0, hrest⟩
    exact ⟨h0, ih _ hrest⟩

private theorem scanHypsRel_sound {α : Type u} (ctx : Context α)
    {ps : List (BitVec 32)} (hpsLt : ps.length < 4294967296) (extra : Nat)
    {pos0 posEnd : Nat} {offs : List (BitVec 32)}
    (hscan : ScanHypsRel ps pos0 posEnd offs) (rem : Nat)
    (hall : hypsAllK ctx (offs.length + rem)
      (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * pos0))) :
    hypsAllK ctx rem
      (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * posEnd)) ∧
    ∀ j (hj : j < offs.length),
      ∃ hl : offs[j].toNat < ps.length,
        offs[j].toNat + 1 + ps[offs[j].toNat].toNat < ps.length ∧
        denoteExprAtK ctx
          (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * offs[j].toNat)) =
        denoteExprAtK ctx
          (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra)
            (32 * (offs[j].toNat + 1 + ps[offs[j].toNat].toNat))) := by
  induction hscan generalizing rem with
  | nil =>
    exact ⟨by simpa using hall, fun j hj => by simp at hj⟩
  | @snoc pos offs0 hprev hl hr hend ih =>
    have hlen : (offs0 ++ [BitVec.ofNat 32 pos]).length + rem = offs0.length + (rem + 1) := by
      simp; omega
    rw [hlen] at hall
    obtain ⟨hrem1, hprevOk⟩ := ih (rem + 1) hall
    rcases hrem1 with ⟨hEq, hNext⟩
    have hsk1 := skipExprAtK_at_pos ps extra pos hl (Nat.le_of_lt hr)
    have hsk2 := skipExprAtK_at_pos ps extra (pos + 1 + ps[pos].toNat) hr hend
    rw [hsk1] at hEq hNext
    rw [hsk2] at hNext
    refine ⟨hNext, fun j hj => ?_⟩
    have hjCases : j < offs0.length ∨ j = offs0.length := by simp at hj; omega
    rcases hjCases with hjLt | rfl
    · rw [List.getElem_append_left hjLt]
      exact hprevOk j hjLt
    · have hget : (offs0 ++ [BitVec.ofNat 32 pos])[offs0.length] = BitVec.ofNat 32 pos := by
        simp
      have hbv : (BitVec.ofNat 32 pos).toNat = pos := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hl hpsLt)]
      simp only [hget, hbv]
      exact ⟨hl, hr, hEq⟩

/-- Verified multi-step framed rewrite/superposition chain over validated hypothesis offsets. -/
inductive ChainStepsRel (ps : List (BitVec 32)) (flags : BitVec 32)
    (offs cur0 : List (BitVec 32)) : List (BitVec 32) → Prop
  | refl : ChainStepsRel ps flags offs cur0 cur0
  | step {cur : List (BitVec 32)}
      (hprev : ChainStepsRel ps flags offs cur0 cur)
      (k : Nat) (hk : k < offs.length)
      (hl : offs[k].toNat < ps.length)
      (dir : Nat) (hdir : dir ≤ 1)
      (pre pat rep suf cand curNext : List (BitVec 32))
      (hpat : ExprFlattensAt ps
        (if dir = 0 then offs[k].toNat else offs[k].toNat + 1 + ps[offs[k].toNat].toNat) pat)
      (hrep : ExprFlattensAt ps
        (if dir = 0 then offs[k].toNat + 1 + ps[offs[k].toNat].toNat else offs[k].toNat) rep)
      (hcand : NormRel flags cand (pre ++ pat ++ suf))
      (heq : cur = cand)
      (hnext : NormRel flags curNext (pre ++ rep ++ suf)) :
      ChainStepsRel ps flags offs cur0 curNext

private theorem chainStepsRel_sound {α : Type u} {ctx : Context α} {flags : BitVec 32}
    (halg : AcAlgOk ctx flags.toNat) {ps offs : List (BitVec 32)} (extra : Nat)
    (hhyps : ∀ j (hj : j < offs.length),
      ∃ hl : offs[j].toNat < ps.length,
        offs[j].toNat + 1 + ps[offs[j].toNat].toNat < ps.length ∧
        denoteExprAtK ctx
          (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * offs[j].toNat)) =
        denoteExprAtK ctx
          (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra)
            (32 * (offs[j].toNat + 1 + ps[offs[j].toNat].toNat))))
    {cur0 cur : List (BitVec 32)} (hc : ChainStepsRel ps flags offs cur0 cur) :
    seqDenote ctx cur = seqDenote ctx cur0 := by
  haveI : Std.Associative ctx.op := halg.1
  induction hc with
  | refl => rfl
  | step _ k hk hl dir hdir pre pat rep suf cand curNext hpat hrep hcand heq hnext ih =>
    obtain ⟨_, _, hhypEq⟩ := hhyps k hk
    obtain ⟨_, hpatPos, _, hpatDen, _⟩ := denoteExprAt_of_flattensAt ctx ps extra _ hpat
    obtain ⟨_, hrepPos, _, hrepDen, _⟩ := denoteExprAt_of_flattensAt ctx ps extra _ hrep
    have hsideEq : seqDenote ctx pat = seqDenote ctx rep := by
      have hd : dir = 0 ∨ dir = 1 := by omega
      rcases hd with rfl | rfl
      · simp only [↓reduceIte] at hpatDen hrepDen
        rw [← hpatDen, ← hrepDen, hhypEq]
      · simp only [ Nat.one_ne_zero, ↓reduceIte] at hpatDen hrepDen
        rw [← hpatDen, ← hrepDen, hhypEq]
    have hcandDen := (NormRel.sound halg (by simp; omega) hcand).2
    have hnextDen := (NormRel.sound halg (by simp; omega) hnext).2
    have hcongr := seqDenote_framed_congr ctx pre pat rep suf hpatPos hrepPos hsideEq
    rw [hnextDen, ← hcongr, ← hcandDen, ← heq, ih]

/-- Mode 1 (`AC_CHAIN_CERT`) pure word-level validity predicate (`cert` existential). -/
def AcMode1Valid (ps : List (BitVec 32)) : Prop :=
  ps.length < 4294967296 ∧
  5 ≤ ps.length ∧
  ps[0]?.getD 0#32 = BitVec.ofNat 32 acMagic ∧
  ps[1]?.getD 0#32 = 1#32 ∧
  ∃ (flags nHypsW : BitVec 32) (va vb cur0 curF nb offs : List (BitVec 32)) (posEnd : Nat),
    ps[2]? = some flags ∧
    ps[3]? = some nHypsW ∧
    ExprFlattensAt ps 4 va ∧
    (∃ h4 : 4 < ps.length,
      let rhsPos := 5 + ps[4].toNat
      ExprFlattensAt ps rhsPos vb ∧
      ∃ hr : rhsPos < ps.length,
        ScanHypsRel ps (rhsPos + 1 + ps[rhsPos].toNat) posEnd offs) ∧
    offs.length = nHypsW.toNat ∧
    NormRel flags cur0 va ∧
    ChainStepsRel ps flags offs cur0 curF ∧
    NormRel flags nb vb ∧
    curF = nb

theorem AcMode1Valid.sound {α : Type u} {ctx : Context α} {ps : List (BitVec 32)} (extra : Nat)
    (h : AcMode1Valid ps)
    (halg : AcAlgOk ctx (probFlagsK (stream32 ps + 2 ^ (32 * ps.length) * extra)))
    (hhyps : hypsHoldK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)) :
    denoteGoalLhsK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra) =
    denoteGoalRhsK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra) := by
  rcases h with ⟨hpsLt, hlen5, _, _, flags, nHypsW, va, vb, cur0, curF, nb, offs, posEnd,
    hf2, hf3, hflA, ⟨h4, hflB, hr, hscan⟩, hoffsLen, hn0, hchain, hnB, heq⟩
  let N := stream32 ps + 2 ^ (32 * ps.length) * extra
  have hprobFlags : probFlagsK N = flags.toNat := by
    have hw := w32_shiftRight_stream32 ps extra 2 (by omega)
    have hp2 : ps[2]'(by omega) = flags := by
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hf2; exact hf2
    simpa [probFlagsK, hp2, N] using hw
  have hprobNHyps : probNHypsK N = nHypsW.toNat := by
    have hw := w32_shiftRight_stream32 ps extra 3 (by omega)
    have hp3 : ps[3]'(by omega) = nHypsW := by
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hf3; exact hf3
    simpa [probNHypsK, hp3, N] using hw
  rw [hprobFlags] at halg
  haveI : Std.Associative ctx.op := halg.1
  obtain ⟨_, hvaPos, _, hdenA, hskipA⟩ := denoteExprAt_of_flattensAt ctx ps extra 4 hflA
  obtain ⟨_, hvbPos, _, hdenB, hskipB⟩ :=
    denoteExprAt_of_flattensAt ctx ps extra (5 + ps[4].toNat) hflB
  have hposR : 4 + 1 + ps[4].toNat = 5 + ps[4].toNat := by omega
  have hhypsStart : probHypsStartK N =
      Nat.shiftRight N (32 * (5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat)) := by
    unfold probHypsStartK probBodyK
    change skipExprAtK (skipExprAtK (Nat.shiftRight N (32 * 4))) = _
    rw [hskipA]
    exact (congrArg (fun x => skipExprAtK (Nat.shiftRight N (32 * x))) hposR).trans hskipB
  have hall : hypsAllK ctx (offs.length + 0)
      (Nat.shiftRight N (32 * (5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat))) := by
    rw [Nat.add_zero, hoffsLen]
    unfold hypsHoldK at hhyps
    rw [hprobNHyps, hhypsStart] at hhyps
    cases hn : nHypsW.toNat with
    | zero => trivial
    | succ c =>
      rw [hn] at hhyps
      exact hypsLoopLastK_imp_hypsAllK ctx c _ hhyps
  have hhypsOk := (scanHypsRel_sound ctx hpsLt extra hscan 0 hall).2
  have hcur0 := NormRel.sound halg hvaPos hn0
  have hnb := NormRel.sound halg hvbPos hnB
  have hchainEq := chainStepsRel_sound halg extra hhypsOk hchain
  unfold denoteGoalLhsK denoteGoalRhsK probBodyK
  change denoteExprAtK ctx (Nat.shiftRight N (32 * 4)) =
    denoteExprAtK ctx (skipExprAtK (Nat.shiftRight N (32 * 4)))
  rw [hdenA, hskipA, hposR, hdenB, ← hcur0.2, ← hchainEq, heq, hnb.2]

/-- Unified word-level certificate established when `ac_check_bytes` returns `1#64`. -/
def AcCheckValid (ps : List (BitVec 32)) : Prop :=
  AcMode0Valid ps ∨ AcMode1Valid ps

theorem AcCheckValid.sound {α : Type u} {ctx : Context α} {ps : List (BitVec 32)} (extra : Nat)
    (h : AcCheckValid ps)
    (halg : AcAlgOk ctx (probFlagsK (stream32 ps + 2 ^ (32 * ps.length) * extra)))
    (hhyps : hypsHoldK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)) :
    denoteGoalLhsK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra) =
    denoteGoalRhsK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra) := by
  rcases h with h0 | h1
  · exact h0.sound extra halg
  · exact h1.sound extra halg hhyps



end LeanQbe.T.Examples.GrindCheckers.AC
