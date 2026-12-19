/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnProofKit
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.CommRing.RpnEvalStepKit`: Shared `eval_step` (`op >= 2`) WP & Postcondition Kit

Consolidates the ring-polymorphic `eval_step` arithmetic (`op ∈ 2..6`: `ADD`, `SUB`, `NEG`, `MUL`,
`POW`) and certificate (`op ∈ 7..9`: `PUSH_HYP`, `PUSH_STEP`, `STORE_STEP`) pure postcondition
lemmas and WP proofs across Profile A (`BitVec 64`) and Profile B (`[CommRing α]`).

For `2 ≤ (w &&& 255#64).toNat`, the `op == 0` and `op == 1` branches are dead and the remaining
PHOAS continuation of `crp_int_eval_step_body` equals `exprRenameCalls bv64ToIntSym` of
`crp_bv64_eval_step_body` by `rfl` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC.Ext

open LeanQbe.T.Examples.GrindCheckers.Common
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-! ## 1. `opNegSpec`, `opPowSpec` & Shared Ring `rpnStepK` Equations (`op ∈ 2..6`) -/

@[expose] public section

namespace CrpRpnKit

/-- Kit-level contract for `op_neg`. -/
public def opNegSpec (K : CrpRpnKit) : Spec [i64, i64] [i64] :=
  fun ⟨work, unit, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr : List (BitVec 64)) (st : K.St) (R : Mem 64 → Prop),
      (K.WorkMem work unit.toNat hdr st ⋆ R) mem ∧
      K.StateWf unit.toNat hdr st ∧
      K.IdealSound hdr st ∧
      ∀ (r : BitVec 64) (hdr' : List (BitVec 64)) (st' : K.St) (mem' : Mem 64),
        (K.WorkMem work unit.toNat hdr' st' ⋆ R) mem' →
        (r ≠ 0#64 →
          1 ≤ (hdr.getD 2 0#64).toNat ∧
          K.StateWf unit.toNat hdr' st' ∧
          K.IdealSound hdr' st' ∧
          K.Extends hdr st hdr' st' ∧
          hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          CrpStkPres hdr hdr' ((hdr.getD 2 0#64).toNat - 1) ∧
          (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
            K.stkDen i ctx hdr' st' ((hdr.getD 2 0#64).toNat - 1) =
              - K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 1))) →
        Q (r, ()) mem'

/-- Kit-level contract for `op_pow`. -/
public def opPowSpec (K : CrpRpnKit) : Spec [i64, i64, i64] [i64] :=
  fun ⟨work, unit, exp, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr : List (BitVec 64)) (st : K.St) (R : Mem 64 → Prop),
      (K.WorkMem work unit.toNat hdr st ⋆ R) mem ∧
      K.StateWf unit.toNat hdr st ∧
      K.IdealSound hdr st ∧
      ∀ (r : BitVec 64) (hdr' : List (BitVec 64)) (st' : K.St) (mem' : Mem 64),
        (K.WorkMem work unit.toNat hdr' st' ⋆ R) mem' →
        (r ≠ 0#64 →
          1 ≤ (hdr.getD 2 0#64).toNat ∧
          K.StateWf unit.toNat hdr' st' ∧
          K.IdealSound hdr' st' ∧
          K.Extends hdr st hdr' st' ∧
          hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          CrpStkPres hdr hdr' ((hdr.getD 2 0#64).toNat - 1) ∧
          (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
            K.stkDen i ctx hdr' st' ((hdr.getD 2 0#64).toNat - 1) =
              (K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 1)) ^ exp.toNat)) →
        Q (r, ()) mem'

/-- Kit-level contract for `check_cert_unsat` parameterized by `UnsatGoal`. -/
public def checkCertUnsatSpec (K : CrpRpnKit)
    (UnsatGoal : List (BitVec 64) → K.St → Prop) : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr : List (BitVec 64)) (st : K.St) (cs : List (BitVec 64)) (R : Mem 64 → Prop),
      (K.WorkMem work unit.toNat hdr st ⋆ array64 cert cs ⋆ R) mem ∧
      cs.length = cwords.toNat ∧ cs.length < 2 ^ 58 ∧
      hdr.getD 2 0#64 = 0#64 ∧ K.StateWf unit.toNat hdr st ∧ K.IdealSound hdr st ∧
      ∀ (r : BitVec 64) (hdr' : List (BitVec 64)) (st' : K.St) (mem' : Mem 64),
        (K.WorkMem work unit.toNat hdr' st' ⋆ array64 cert cs ⋆ R) mem' →
        (r = 1#64 → UnsatGoal hdr st) →
        Q (r, ()) mem'

end CrpRpnKit

/-- Shared PHOAS `while (e > 0)` binary-exponentiation loop and stack-top store continuation
of `crp_{bv64,int}_op_pow`, parameterized by `powStepSym`. -/
@[reducible] public def opPowLoopExpr (powStepSym : Sym)
    (work unit exp sp aid : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js =>
      Blocks.cons
        (fun (p : Tup Val [i64]) =>
          Expr.let_ (op2 (.cmp .ugt i64 .bool rfl) (.var p.fst) (.imm 0)) fun p_1 =>
          Expr.jnz (.var p_1.fst)
            (Expr.call powStepSym (as := [i64, i64, i64]) (bs := [i64])
              (.var work, .var unit, .var p.fst, ()) fun p_2 =>
              Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (.var p_2.fst) (.imm 0)) fun p_3 =>
              Expr.jnz (.var p_3.fst) (.ret (.imm 0, ()))
                (Expr.let_ (op2 (.lshr i64) (.var p.fst) (.imm 1)) fun p =>
                  Expr.jump Js.fst (.var p.fst, ())))
            (Expr.let_ (op2 (.add i64) (.imm 64) (.var sp)) fun p =>
            Expr.let_ (op2 (.sub i64) (.var p.fst) (.imm 1)) fun p =>
            Expr.let_ (op2 (.mul i64) (.var p.fst) (.imm 8)) fun p =>
            Expr.let_ (op2 (.add i64) (.var work) (.var p.fst)) fun p =>
            Expr.let_ (op2 (.mul i64) (.imm 10) (.imm 8)) fun p_2 =>
            Expr.let_ (op2 (.add i64) (.var work) (.var p_2.fst)) fun p_3 =>
            Expr.load i64 (.var p_3.fst) fun ld =>
            Expr.store (.var ld) (.var p.fst)
              (Expr.let_ (op2 (.add i64) (.imm 128) (.var sp)) fun p =>
              Expr.let_ (op2 (.sub i64) (.var p.fst) (.imm 1)) fun p =>
              Expr.let_ (op2 (.mul i64) (.var p.fst) (.imm 8)) fun p =>
              Expr.let_ (op2 (.add i64) (.var work) (.var p.fst)) fun p =>
              Expr.let_ (op2 (.mul i64) (.imm 11) (.imm 8)) fun p_4 =>
              Expr.let_ (op2 (.add i64) (.var work) (.var p_4.fst)) fun p_5 =>
              Expr.load i64 (.var p_5.fst) fun ld =>
              Expr.store (.var ld) (.var p.fst)
                (Expr.let_ (op2 (.add i64) (.imm 192) (.var sp)) fun p =>
                Expr.let_ (op2 (.sub i64) (.var p.fst) (.imm 1)) fun p =>
                Expr.let_ (op2 (.mul i64) (.var p.fst) (.imm 8)) fun p =>
                Expr.let_ (op2 (.add i64) (.var work) (.var p.fst)) fun p =>
                Expr.store (t := i64) (.var aid) (.var p.fst) (.ret (.imm 1, ()))))))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (.var exp, ())

/-- Mode 0 (`RING_EQ`) call continuation of `crp_{bv64,int}_check_words`. -/
@[reducible] public def checkWordsMode0Expr (diffSym : Sym)
    (prob pwords work unit : BitVec 64) : Expr Val Cont [i64] :=
  Expr.call diffSym (as := [i64, i64, i64, i64, i64]) (bs := [i64])
    (.var prob, .var pwords, .var work, .var unit, .imm 2, ()) fun rD =>
    Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (.var rD.fst) (.imm 0)) fun c0 =>
    Expr.jnz (.var c0.fst) (.ret (.imm 0, ()))
      (Expr.let_ (op2 (.mul i64) (.imm 128) (.imm 8)) fun o1 =>
      Expr.let_ (op2 (.add i64) (.var work) (.var o1.fst)) fun o2 =>
      Expr.load i64 (.var o2.fst) fun ld =>
      Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (.var ld) (.imm 0)) fun c1 =>
      Expr.jnz (.var c1.fst) (.ret (.imm 1, ())) (.ret (.imm 0, ())))

/-- Mode 1 (`IDEAL_EQ`) call continuation of `crp_{bv64,int}_check_words`. -/
@[reducible] public def checkWordsMode1Expr (hypsSym diffSym certEqSym : Sym)
    (prob pwords cert cwords work unit m : BitVec 64) : Expr Val Cont [i64] :=
  Expr.call hypsSym (as := [i64, i64, i64, i64, i64]) (bs := [i64])
    (.var prob, .var pwords, .var work, .var unit, .var m, ()) fun pos =>
    Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (.var pos.fst) (.imm 0)) fun c0 =>
    Expr.jnz (.var c0.fst) (.ret (.imm 0, ()))
      (Expr.call diffSym (as := [i64, i64, i64, i64, i64]) (bs := [i64])
        (.var prob, .var pwords, .var work, .var unit, .var pos.fst, ()) fun rD =>
        Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (.var rD.fst) (.imm 0)) fun c1 =>
        Expr.jnz (.var c1.fst) (.ret (.imm 0, ()))
          (Expr.call certEqSym (as := [i64, i64, i64, i64]) (bs := [i64])
            (.var cert, .var cwords, .var work, .var unit, ()) fun rC =>
            .ret (.var rC.fst, ())))

/-- Mode 2 (`IDEAL_UNSAT`) call continuation of `crp_{bv64,int}_check_words`. -/
@[reducible] public def checkWordsMode2Expr (hypsSym certUnsatSym : Sym)
    (prob pwords cert cwords work unit nExprs : BitVec 64) : Expr Val Cont [i64] :=
  Expr.call hypsSym (as := [i64, i64, i64, i64, i64]) (bs := [i64])
    (.var prob, .var pwords, .var work, .var unit, .var nExprs, ()) fun pos =>
    Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (.var pos.fst) (.imm 0)) fun c0 =>
    Expr.jnz (.var c0.fst) (.ret (.imm 0, ()))
      (Expr.call certUnsatSym (as := [i64, i64, i64, i64]) (bs := [i64])
        (.var cert, .var cwords, .var work, .var unit, ()) fun rC =>
        .ret (.var rC.fst, ()))

end

private theorem nat_sub2_add1 {n : Nat} (h : 2 ≤ n) : n - 2 + 1 = n - 1 :=
  Nat.sub_sub n 1 1 ▸ Nat.sub_add_cancel (Nat.le_sub_of_add_le h)

private theorem nat_sub1_lt {n : Nat} (h : 1 ≤ n) : n - 1 < n :=
  Nat.sub_lt h (by decide)

private theorem nat_sub2_lt {n : Nat} (h : 2 ≤ n) : n - 2 < n :=
  Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h) (by decide)

private theorem nat_lt_of_lt_sub {s n k : Nat} (hs : s < n - k) : s < n :=
  Nat.lt_of_lt_of_le hs (Nat.sub_le n k)

private theorem nat_sub_le_of_le {n k m : Nat} (h : n ≤ m) : n - k ≤ m :=
  Nat.le_trans (Nat.sub_le n k) h

private theorem bv64_add1_lt {a : BitVec 64} {n : Nat} (h : a.toNat < n) (hn : n < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 :=
  bv64_add1_toNat a (Nat.lt_of_le_of_lt h hn)

private theorem hdr_add_le_lt {hdr : List (BitVec 64)} {c x u : Nat}
    (hl : hdr.length = 2048) (hc : c + u < 2048) (hx : x ≤ u) : c + x < hdr.length :=
  hl ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_left hx c) hc

private theorem hdr_add_lt {hdr : List (BitVec 64)} {c x u : Nat}
    (hl : hdr.length = 2048) (hc : c + u ≤ 2048) (hx : x < u) : c + x < hdr.length :=
  hl ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx c) hc

private theorem add_ne_add_of_lt {a b x y : Nat} (h : a + x < b) : a + x ≠ b + y :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right b y))

private theorem scratch_ne {u k : Nat} (hu : u < 5 ∨ u = 7 ∨ 64 ≤ u)
    (h5 : 5 ≤ k) (h7 : k ≠ 7) (h64 : k < 64) : u ≠ k := by
  rcases hu with hlt | rfl | hge
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt h5)
  · exact h7.symm
  · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h64 hge)

private theorem rpnStepK_of_op_arg {α : Type} [CommRing α] (ctx : Context α) (w : BitVec 64)
    {op arg : Nat} (hop : (w &&& 255#64).toNat = op) (harg : (w >>> 8#64).toNat = arg)
    (stk : List α) :
    rpnStepK ctx w.toNat stk =
      Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec stk
        (List.rec stk (fun a t _ => (a ^ arg) :: t) stk) (Nat.beq op 6))
        (List.rec stk (fun b t _ => List.rec (b :: t) (fun a t' _ => (a * b) :: t') t) stk)
          (Nat.beq op 5))
        (List.rec stk (fun a t _ => (-a) :: t) stk) (Nat.beq op 4))
        (List.rec stk (fun b t _ => List.rec (b :: t) (fun a t' _ => (a - b) :: t') t) stk)
          (Nat.beq op 3))
        (List.rec stk (fun b t _ => List.rec (b :: t) (fun a t' _ => (a + b) :: t') t) stk)
          (Nat.beq op 2))
        (denoteInt56K arg :: stk) (Nat.beq op 1))
        (ctx.get arg :: stk) (Nat.beq op 0) := by
  have hland : Nat.land w.toNat 255 = op := by rw [← hop, BitVec.toNat_and]; rfl
  have hushr : Nat.shiftRight w.toNat 8 = arg := by
    rw [← harg, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]; rfl
  dsimp only [rpnStepK]; rw [hland, hushr]

private theorem rpnStepK_op2 {α : Type} [CommRing α] (ctx : Context α) (w : BitVec 64)
    (h : (w &&& 255#64).toNat = 2) (b a : α) (t : List α) :
    rpnStepK ctx w.toNat (b :: a :: t) = (a + b) :: t := rpnStepK_of_op_arg ctx w h rfl _

private theorem rpnStepK_op3 {α : Type} [CommRing α] (ctx : Context α) (w : BitVec 64)
    (h : (w &&& 255#64).toNat = 3) (b a : α) (t : List α) :
    rpnStepK ctx w.toNat (b :: a :: t) = (a - b) :: t := rpnStepK_of_op_arg ctx w h rfl _

private theorem rpnStepK_op4 {α : Type} [CommRing α] (ctx : Context α) (w : BitVec 64)
    (h : (w &&& 255#64).toNat = 4) (a : α) (t : List α) :
    rpnStepK ctx w.toNat (a :: t) = (-a) :: t := rpnStepK_of_op_arg ctx w h rfl _

private theorem rpnStepK_op5 {α : Type} [CommRing α] (ctx : Context α) (w : BitVec 64)
    (h : (w &&& 255#64).toNat = 5) (b a : α) (t : List α) :
    rpnStepK ctx w.toNat (b :: a :: t) = (a * b) :: t := rpnStepK_of_op_arg ctx w h rfl _

private theorem rpnStepK_op6 {α : Type} [CommRing α] (ctx : Context α) (w : BitVec 64)
    (h : (w &&& 255#64).toNat = 6) (a : α) (t : List α) :
    rpnStepK ctx w.toNat (a :: t) = (a ^ (w >>> 8#64).toNat) :: t :=
  rpnStepK_of_op_arg ctx w h rfl _

/-! ## 2. Pure Stack & Header Transition Lemmas on `CrpRpnKit` -/

namespace CrpRpnKit

private theorem extends_stkDen (K : CrpRpnKit) {unit : Nat}
    {hdr hdr' : List (BitVec 64)} {st st' : K.St}
    (hwf : K.StateWf unit hdr st) (hm0 : K.MemWf unit st) (hm1 : K.MemWf unit st')
    (hext : K.Extends hdr st hdr' st') (hwf' : K.StateWf unit hdr' st')
    {s : Nat} (hs : s < (hdr.getD 2 0#64).toNat)
    (hb : hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64)
    (hl : hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64)
    (i : K.Idx) (ctx : Context (K.RingOf i)) :
    K.stkDen i ctx hdr' st' s = K.stkDen i ctx hdr st s := by
  dsimp only [stkDen]; rw [hb, hl]
  exact K.extends_sliceDen hwf hm0 hm1 hext hwf'
    (((K.stateWf_stacks hwf).2.2.2.1 s hs).1) i ctx

private theorem extends_stepDen (K : CrpRpnKit) {unit : Nat}
    {hdr hdr' : List (BitVec 64)} {st st' : K.St}
    (hwf : K.StateWf unit hdr st) (hm0 : K.MemWf unit st) (hm1 : K.MemWf unit st')
    (hext : K.Extends hdr st hdr' st') (hwf' : K.StateWf unit hdr' st')
    {t : Nat} (ht : t < (hdr.getD 4 0#64).toNat)
    (hbt : hdr'.getD (768 + t) 0#64 = hdr.getD (768 + t) 0#64)
    (hlt : hdr'.getD (1280 + t) 0#64 = hdr.getD (1280 + t) 0#64)
    (i : K.Idx) (ctx : Context (K.RingOf i)) :
    K.stepDen i ctx hdr' st' t = K.stepDen i ctx hdr st t := by
  dsimp only [stepDen]; rw [hbt, hlt]
  exact K.extends_sliceDen hwf hm0 hm1 hext hwf' ((K.stateWf_stacks hwf).2.2.2.2.2 t ht) i ctx

private theorem stkList_ext (K : CrpRpnKit) {unit : Nat}
    {hdr hdr' : List (BitVec 64)} {st st' : K.St}
    (hwf : K.StateWf unit hdr st) (hm0 : K.MemWf unit st) (hm1 : K.MemWf unit st')
    (hext : K.Extends hdr st hdr' st') (hwf' : K.StateWf unit hdr' st')
    (i : K.Idx) (ctx : Context (K.RingOf i)) :
    ∀ k ≤ (hdr.getD 2 0#64).toNat,
      (∀ s < k, hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
        hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64) →
      K.stkList i ctx hdr' st' k = K.stkList i ctx hdr st k
  | 0, _, _ => rfl
  | k + 1, hk, hstk => by
    dsimp only [stkList]
    have htop := hstk k (Nat.lt_succ_self k)
    rw [K.extends_stkDen hwf hm0 hm1 hext hwf' (Nat.lt_of_succ_le hk) htop.1 htop.2 i ctx,
      K.stkList_ext hwf hm0 hm1 hext hwf' i ctx k (Nat.le_of_succ_le hk)
        (fun s hs => hstk s (Nat.lt_succ_of_lt hs))]

private theorem stkList_unfold1 (K : CrpRpnKit) (i : K.Idx) (ctx : Context (K.RingOf i))
    (hdr : List (BitVec 64)) (st : K.St) {n : Nat} (h1 : 1 ≤ n) :
    K.stkList i ctx hdr st n =
      K.stkDen i ctx hdr st (n - 1) :: K.stkList i ctx hdr st (n - 1) := by
  conv => lhs; rw [(Nat.sub_add_cancel h1).symm]; dsimp only [stkList]

private theorem stkList_unfold2 (K : CrpRpnKit) (i : K.Idx) (ctx : Context (K.RingOf i))
    (hdr : List (BitVec 64)) (st : K.St) {n : Nat} (h2 : 2 ≤ n) :
    K.stkList i ctx hdr st n =
      K.stkDen i ctx hdr st (n - 1) :: K.stkDen i ctx hdr st (n - 2) ::
        K.stkList i ctx hdr st (n - 2) := by
  rw [K.stkList_unfold1 i ctx hdr st (Nat.le_trans (by decide) h2), ← nat_sub2_add1 h2]; rfl

private theorem eval_addsub_stk (K : CrpRpnKit) {unit : Nat}
    {hdr hdr' : List (BitVec 64)} {st st' : K.St} {w neg_b : BitVec 64}
    (hm0 : K.MemWf unit st) (hm1 : K.MemWf unit st')
    (hwf : K.StateWf unit hdr st) (hwf' : K.StateWf unit hdr' st')
    (hext' : K.Extends hdr st hdr' st')
    (hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat)
    (hsp' : (hdr'.getD 2 0#64).toNat = (hdr.getD 2 0#64).toNat - 1)
    (hstk' : CrpStkPres hdr hdr' ((hdr.getD 2 0#64).toNat - 2))
    (htop : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.stkDen i ctx hdr' st' ((hdr.getD 2 0#64).toNat - 2) =
        if neg_b ≠ 0#64 then
          K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 2) -
            K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 1)
        else
          K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 2) +
            K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 1))
    (hop : (neg_b = 0#64 ∧ (w &&& 255#64).toNat = 2) ∨ (neg_b = 1#64 ∧ (w &&& 255#64).toNat = 3))
    (i : K.Idx) (ctx : Context (K.RingOf i)) :
    K.stkList i ctx hdr' st' (hdr'.getD 2 0#64).toNat =
      rpnStepK ctx w.toNat (K.stkList i ctx hdr st (hdr.getD 2 0#64).toNat) := by
  have hsp1 : (hdr'.getD 2 0#64).toNat = ((hdr.getD 2 0#64).toNat - 2) + 1 :=
    hsp'.trans (nat_sub2_add1 hsp2).symm
  have hstk0 := K.stkList_unfold2 i ctx hdr st hsp2
  have htl := K.stkList_ext hwf hm0 hm1 hext' hwf' i ctx
    ((hdr.getD 2 0#64).toNat - 2) (Nat.sub_le _ 2)
    (fun s hs => ⟨(hstk' s hs).1, (hstk' s hs).2.1⟩)
  rcases hop with ⟨rfl, hop2⟩ | ⟨rfl, hop3⟩
  · rw [hsp1, hstk0, rpnStepK_op2 ctx w hop2]
    dsimp only [stkList]; rw [htl]; congr 1
    exact (htop i ctx).trans (ite_eq_right_of_eq_false _ _ (eq_false (fun h => h rfl)))
  · rw [hsp1, hstk0, rpnStepK_op3 ctx w hop3]
    dsimp only [stkList]; rw [htl]; congr 1
    exact (htop i ctx).trans (ite_eq_left_of_eq_true _ _ (eq_true (by decide)))

private theorem eval_unop_stk (K : CrpRpnKit) {unit : Nat}
    {hdr hdr' : List (BitVec 64)} {st st' : K.St} {w : BitVec 64}
    (hm0 : K.MemWf unit st) (hm1 : K.MemWf unit st')
    (hwf : K.StateWf unit hdr st) (hwf' : K.StateWf unit hdr' st')
    (hext' : K.Extends hdr st hdr' st')
    (hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat) (hsp' : hdr'.getD 2 0#64 = hdr.getD 2 0#64)
    (hstk' : CrpStkPres hdr hdr' ((hdr.getD 2 0#64).toNat - 1))
    (hop : ((w &&& 255#64).toNat = 4 ∧ ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
          K.stkDen i ctx hdr' st' ((hdr.getD 2 0#64).toNat - 1) =
            - K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 1)) ∨
      ((w &&& 255#64).toNat = 6 ∧ ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
          K.stkDen i ctx hdr' st' ((hdr.getD 2 0#64).toNat - 1) =
            (K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 1)) ^ (w >>> 8#64).toNat))
    (i : K.Idx) (ctx : Context (K.RingOf i)) :
    K.stkList i ctx hdr' st' (hdr'.getD 2 0#64).toNat =
      rpnStepK ctx w.toNat (K.stkList i ctx hdr st (hdr.getD 2 0#64).toNat) := by
  have hstk0 := K.stkList_unfold1 i ctx hdr st hsp1
  have htl := K.stkList_ext hwf hm0 hm1 hext' hwf' i ctx
    ((hdr.getD 2 0#64).toNat - 1) (Nat.sub_le _ 1)
    (fun s hs => ⟨(hstk' s hs).1, (hstk' s hs).2.1⟩)
  rcases hop with ⟨hop4, htop⟩ | ⟨hop6, htop⟩
  · rw [hsp', hstk0, rpnStepK_op4 ctx w hop4,
      K.stkList_unfold1 i ctx hdr' st' hsp1, htop i ctx, htl]
  · rw [hsp', hstk0, rpnStepK_op6 ctx w hop6,
      K.stkList_unfold1 i ctx hdr' st' hsp1, htop i ctx, htl]

private theorem stk_slot_wf_of_eq {hdr hdr' : List (BitVec 64)} {s : Nat}
    (hb : hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64)
    (hl : hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64)
    (hi : hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64)
    (ht : hdr'.getD 1 0#64 = hdr.getD 1 0#64)
    (h : (hdr.getD (64 + s) 0#64).toNat + (hdr.getD (128 + s) 0#64).toNat ≤
      (hdr.getD 1 0#64).toNat ∧
      (hdr.getD (192 + s) 0#64 = 0#64 ∨ hdr.getD (192 + s) 0#64 = 1#64)) :
    (hdr'.getD (64 + s) 0#64).toNat + (hdr'.getD (128 + s) 0#64).toNat ≤
      (hdr'.getD 1 0#64).toNat ∧
      (hdr'.getD (192 + s) 0#64 = 0#64 ∨ hdr'.getD (192 + s) 0#64 = 1#64) := by
  rw [hb, hl, hi, ht]; exact h

private theorem pair_slot_wf_of_eq {hdr hdr' : List (BitVec 64)} {a b : Nat}
    (h1 : hdr'.getD a 0#64 = hdr.getD a 0#64) (h2 : hdr'.getD b 0#64 = hdr.getD b 0#64)
    (ht : hdr'.getD 1 0#64 = hdr.getD 1 0#64)
    (h : (hdr.getD a 0#64).toNat + (hdr.getD b 0#64).toNat ≤ (hdr.getD 1 0#64).toNat) :
    (hdr'.getD a 0#64).toNat + (hdr'.getD b 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat := by
  rw [h1, h2, ht]; exact h

private theorem hdr_stack_top_post (K : CrpRpnKit) {unit : Nat}
    {hdr1 hdr' : List (BitVec 64)} {st1 : K.St} {top : Nat} {b l id : BitVec 64}
    (hm1 : K.MemWf unit st1) (hwf1 : K.StateWf unit hdr1 st1) (hideal1 : K.IdealSound hdr1 st1)
    (htopLt : top < 64) (htopLe : top ≤ (hdr1.getD 2 0#64).toNat)
    (hg0 : hdr'.getD 0 0#64 = hdr1.getD 0 0#64) (hg1 : hdr'.getD 1 0#64 = hdr1.getD 1 0#64)
    (hg2 : (hdr'.getD 2 0#64).toNat = top + 1)
    (hg3 : hdr'.getD 3 0#64 = hdr1.getD 3 0#64) (hg4 : hdr'.getD 4 0#64 = hdr1.getD 4 0#64)
    (hg7 : hdr'.getD 7 0#64 = hdr1.getD 7 0#64)
    (hgB : hdr'.getD (64 + top) 0#64 = b) (hgL : hdr'.getD (128 + top) 0#64 = l)
    (hgI : hdr'.getD (192 + top) 0#64 = id)
    (hgStk : ∀ s < top,
      hdr'.getD (64 + s) 0#64 = hdr1.getD (64 + s) 0#64 ∧
      hdr'.getD (128 + s) 0#64 = hdr1.getD (128 + s) 0#64 ∧
      hdr'.getD (192 + s) 0#64 = hdr1.getD (192 + s) 0#64)
    (hgHyp : ∀ h, hdr'.getD (256 + h) 0#64 = hdr1.getD (256 + h) 0#64 ∧
      hdr'.getD (512 + h) 0#64 = hdr1.getD (512 + h) 0#64)
    (hgStp : ∀ t, hdr'.getD (768 + t) 0#64 = hdr1.getD (768 + t) 0#64 ∧
      hdr'.getD (1280 + t) 0#64 = hdr1.getD (1280 + t) 0#64)
    (hbl : b.toNat + l.toNat ≤ (hdr1.getD 1 0#64).toNat)
    (hid01 : id = 0#64 ∨ id = 1#64)
    (hidZero : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      (∀ h < (hdr1.getD 3 0#64).toNat, K.hypDen i ctx hdr1 st1 h = 0) →
      id = 1#64 → K.sliceDen i ctx st1 b.toNat l.toNat = 0) :
    K.StateWf unit hdr' st1 ∧ K.IdealSound hdr' st1 ∧ K.Extends hdr1 st1 hdr' st1 := by
  have hs1 := K.stateWf_stacks hwf1
  have hwf' : K.StateWf unit hdr' st1 :=
    K.stateWf_of_hdr_core hwf1 hg0 hg1 hg7
      ⟨hg2 ▸ htopLt, hg3 ▸ hs1.2.1, hg4 ▸ hs1.2.2.1,
       fun s hs => by
         by_cases hlt : s < top
         · have hq := hgStk s hlt
           exact stk_slot_wf_of_eq hq.1 hq.2.1 hq.2.2 hg1
             (hs1.2.2.2.1 s (Nat.lt_of_lt_of_le hlt htopLe))
         · rw [eq_of_lt_succ_not_lt (hg2 ▸ hs) hlt, hgB, hgL, hgI, hg1]; exact ⟨hbl, hid01⟩,
       fun h hh => pair_slot_wf_of_eq (hgHyp h).1 (hgHyp h).2 hg1
         (hs1.2.2.2.2.1 h (hg3 ▸ hh)),
       fun t ht => pair_slot_wf_of_eq (hgStp t).1 (hgStp t).2 hg1
         (hs1.2.2.2.2.2 t (hg4 ▸ ht))⟩
  have hext : K.Extends hdr1 st1 hdr' st1 :=
    K.extends_step_grow hg0 hg1 hg3 hg7 (hg4 ▸ Nat.le_refl _) (fun h _ => hgHyp h)
      (fun t _ => hgStp t)
  refine ⟨hwf', fun i ctx hhyps => ?_, hext⟩
  have hhyps1 : ∀ h < (hdr1.getD 3 0#64).toNat, K.hypDen i ctx hdr1 st1 h = 0 := fun h hh => by
    rw [← K.extends_hypDen hwf1 hm1 hm1 hext hwf' hh i ctx]; exact hhyps h (hg3 ▸ hh)
  have hb1 := hideal1 i ctx hhyps1
  refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
  · by_cases hlt : s < top
    · have hq := hgStk s hlt
      have hs1' := Nat.lt_of_lt_of_le hlt htopLe
      rw [K.extends_stkDen hwf1 hm1 hm1 hext hwf' hs1' hq.1 hq.2.1 i ctx]
      exact hb1.1 s hs1' (hq.2.2 ▸ hid)
    · have hse := eq_of_lt_succ_not_lt (hg2 ▸ hs) hlt
      rw [hse]; dsimp only [stkDen]; rw [hgB, hgL]
      exact hidZero i ctx hhyps1 (hgI ▸ hse ▸ hid)
  · have ht1 : t < (hdr1.getD 4 0#64).toNat := hg4 ▸ ht
    rw [K.extends_stepDen hwf1 hm1 hm1 hext hwf' ht1 (hgStp t).1 (hgStp t).2 i ctx]
    exact hb1.2 t ht1

private theorem eval_op5_post (K : CrpRpnKit) {unit : Nat}
    {hdr hdr1 hdr' : List (BitVec 64)} {st st1 : K.St} {w aid bid : BitVec 64}
    (hh1L : hdr1.length = 2048) (hm0 : K.MemWf unit st) (hm1 : K.MemWf unit st1)
    (hwf : K.StateWf unit hdr st) (hideal : K.IdealSound hdr st)
    (hwf1 : K.StateWf unit hdr1 st1) (hideal1 : K.IdealSound hdr1 st1)
    (hext1 : K.Extends hdr st hdr1 st1)
    (hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat) (hop5 : (w &&& 255#64).toNat = 5)
    (hspEq1 : hdr1.getD 2 0#64 = hdr.getD 2 0#64)
    (hnsEq1 : hdr1.getD 4 0#64 = hdr.getD 4 0#64)
    (hstk1 : CrpStkPres hdr hdr1 (hdr.getD 2 0#64).toNat)
    (h56 : (hdr1.getD 5 0#64).toNat + (hdr1.getD 6 0#64).toNat ≤ (hdr1.getD 1 0#64).toNat)
    (haid : aid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 2)) 0#64)
    (hbid : bid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (hden : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.sliceDen i ctx st1 (hdr1.getD 5 0#64).toNat (hdr1.getD 6 0#64).toNat =
        K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 2) *
          K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 1))
    (hhdr' : hdr' = (((hdr1.set 2 (hdr.getD 2 0#64 - 1#64)).set
      (64 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 5 0#64)).set
      (128 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 6 0#64)).set
      (192 + ((hdr.getD 2 0#64).toNat - 2)) (aid ||| bid)) :
    K.StateWf unit hdr' st1 ∧ K.IdealSound hdr' st1 ∧ K.Extends hdr st hdr' st1 ∧
    hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.stkList i ctx hdr' st1 (hdr'.getD 2 0#64).toNat =
        rpnStepK ctx w.toNat (K.stkList i ctx hdr st (hdr.getD 2 0#64).toNat)) := by
  have hs0 := K.stateWf_stacks hwf
  let sp2 := (hdr.getD 2 0#64).toNat - 2
  have hsp2Lt : sp2 < (hdr.getD 2 0#64).toNat := nat_sub2_lt hsp2
  have hsp1Lt : (hdr.getD 2 0#64).toNat - 1 < (hdr.getD 2 0#64).toNat :=
    nat_sub1_lt (Nat.le_trans (by decide) hsp2)
  have hspSub : (hdr.getD 2 0#64 - 1#64).toNat = sp2 + 1 :=
    (bv64_sub_ofNat_toNat _ 1 (Nat.le_trans (by decide) hsp2)).trans (nat_sub2_add1 hsp2).symm
  have hsl := hhdr'.symm ▸ hdr_set4_op5_slots (hdr1 := hdr1) (sp2 := sp2)
    (v2 := hdr.getD 2 0#64 - 1#64) (v3 := hdr1.getD 5 0#64) (v4 := hdr1.getD 6 0#64)
    (v5 := aid ||| bid) hh1L (Nat.lt_of_lt_of_le hsp2Lt hs0.1)
  have hbor := bv64_bor_ideal_eq1 (haid ▸ (hs0.2.2.2.1 sp2 hsp2Lt).2)
    (hbid ▸ (hs0.2.2.2.1 _ hsp1Lt).2)
  have hp := K.hdr_stack_top_post hm1 hwf1 hideal1 (Nat.lt_of_lt_of_le hsp2Lt hs0.1)
    (hspEq1 ▸ Nat.sub_le _ 2) hsl.1.1 hsl.2.1 (hsl.2.2.2.1 ▸ hspSub) hsl.1.2.1 hsl.1.2.2.1
    hsl.2.2.1 hsl.2.2.2.2.1 hsl.2.2.2.2.2.1 hsl.2.2.2.2.2.2.1 hsl.2.2.2.2.2.2.2
    hsl.1.2.2.2.1 hsl.1.2.2.2.2 h56 hbor.1 fun i ctx hhyps1 hid => by
      have hb0 := hideal i ctx fun h hh => by
        rw [← K.extends_hypDen hwf hm0 hm1 hext1 hwf1 hh i ctx]
        exact hhyps1 h ((K.extends_ttop_nh hext1).2.1 ▸ hh)
      rw [hden i ctx]
      rcases hbor.2.mp hid with h1 | h2
      · rw [hb0.1 sp2 hsp2Lt (haid ▸ h1), Semiring.zero_mul]
      · rw [hb0.1 _ hsp1Lt (hbid ▸ h2), Semiring.mul_zero]
  have hext := K.extends_trans hext1 hp.2.2
  refine ⟨hp.1, hp.2.1, hext, hsl.1.2.2.1.trans hnsEq1, fun i ctx => ?_⟩
  rw [hsl.2.2.2.1, hspSub, K.stkList_unfold2 i ctx hdr st hsp2, rpnStepK_op5 ctx w hop5]
  dsimp only [stkList]; congr 1
  · dsimp only [stkDen]; rw [hsl.2.2.2.2.1, hsl.2.2.2.2.2.1]; exact hden i ctx
  · exact K.stkList_ext hwf hm0 hm1 hext hp.1 i ctx sp2 (Nat.sub_le _ 2) fun s hs =>
      ⟨(hsl.2.2.2.2.2.2.2 s hs).1.trans (hstk1 s (nat_lt_of_lt_sub hs)).1,
       (hsl.2.2.2.2.2.2.2 s hs).2.1.trans (hstk1 s (nat_lt_of_lt_sub hs)).2.1⟩

private theorem eval_op78_finish (K : CrpRpnKit) {unit : Nat}
    {hdr pk4 : List (BitVec 64)} {st : K.St} {b l : BitVec 64}
    (hhL : hdr.length = 2048) (hm0 : K.MemWf unit st)
    (hwf : K.StateWf unit hdr st) (hideal : K.IdealSound hdr st)
    (hspLt : (hdr.getD 2 0#64).toNat < 64)
    (hbnd : b.toNat + l.toNat ≤ (hdr.getD 1 0#64).toNat)
    (hzero : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      (∀ h < (hdr.getD 3 0#64).toNat, K.hypDen i ctx hdr st h = 0) →
      K.sliceDen i ctx st b.toNat l.toNat = 0)
    (hpk4 : pk4 = (((hdr.set (64 + (hdr.getD 2 0#64).toNat) b).set
      (128 + (hdr.getD 2 0#64).toNat) l).set (192 + (hdr.getD 2 0#64).toNat) 1#64).set
      2 (hdr.getD 2 0#64 + 1#64)) :
    K.StateWf unit pk4 st ∧ K.IdealSound pk4 st ∧ K.Extends hdr st pk4 st := by
  let sp := (hdr.getD 2 0#64).toNat
  have hsp1 : (hdr.getD 2 0#64 + 1#64).toNat = sp + 1 := bv64_add1_lt hspLt (by decide)
  have hfull : pk4 = (((((hdr.set 0 (hdr.getD 0 0#64)).set 1 (hdr.getD 1 0#64)).set
      (64 + sp) b).set (128 + sp) l).set (192 + sp) 1#64).set 2 (hdr.getD 2 0#64 + 1#64) := by
    rw [hdr_set_noop hdr 0 (hdr2048_lt hhL (by decide)),
      hdr_set_noop hdr 1 (hdr2048_lt hhL (by decide)), hpk4]
  have hsl := hfull.symm ▸ hdr_set6_push_slots (hdr := hdr) (sp := sp) (v0 := hdr.getD 0 0#64)
    (v1 := hdr.getD 1 0#64) (v2 := b) (v3 := l) (v4 := 1#64)
    (v5 := hdr.getD 2 0#64 + 1#64) hhL hspLt
  have hg7 : pk4.getD 7 0#64 = hdr.getD 7 0#64 := by
    rw [hpk4, bv64_getD_set_ne _ _ _ _ (by decide),
      bv64_getD_set_ne _ _ _ _ (add_ne_of_lt (by decide)),
      bv64_getD_set_ne _ _ _ _ (add_ne_of_lt (by decide)),
      bv64_getD_set_ne _ _ _ _ (add_ne_of_lt (by decide))]
  exact K.hdr_stack_top_post hm0 hwf hideal hspLt (Nat.le_refl _)
    hsl.1 hsl.2.1 (hsl.2.2.1 ▸ hsp1) hsl.2.2.2.1 hsl.2.2.2.2.1 hg7
    hsl.2.2.2.2.2.1 hsl.2.2.2.2.2.2.1 hsl.2.2.2.2.2.2.2.1
    hsl.2.2.2.2.2.2.2.2.1 hsl.2.2.2.2.2.2.2.2.2.1 hsl.2.2.2.2.2.2.2.2.2.2
    hbnd (Or.inr rfl) (fun i ctx hh _ => hzero i ctx hh)

private theorem eval_op9_post (K : CrpRpnKit) {unit : Nat}
    {hdr hdr' : List (BitVec 64)} {st : K.St}
    (hhL : hdr.length = 2048) (hm0 : K.MemWf unit st)
    (hwf : K.StateWf unit hdr st) (hideal : K.IdealSound hdr st)
    (hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat) (hnsLt : (hdr.getD 4 0#64).toNat < 512)
    (hid1 : hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 = 1#64)
    (hhdr' : hdr' = (((hdr.set (768 + (hdr.getD 4 0#64).toNat)
      (hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)).set
      (1280 + (hdr.getD 4 0#64).toNat)
      (hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)).set
      4 (hdr.getD 4 0#64 + 1#64)).set 2 (hdr.getD 2 0#64 - 1#64)) :
    K.StateWf unit hdr' st ∧ K.IdealSound hdr' st ∧ K.Extends hdr st hdr' st := by
  have hs0 := K.stateWf_stacks hwf
  let sp := (hdr.getD 2 0#64).toNat
  let ns := (hdr.getD 4 0#64).toNat
  have hns1 : (hdr.getD 4 0#64 + 1#64).toNat = ns + 1 := bv64_add1_lt hnsLt (by decide)
  have hspSub : (hdr.getD 2 0#64 - 1#64).toNat = sp - 1 := bv64_sub_ofNat_toNat _ 1 hsp1
  have hsl := hhdr'.symm ▸ hdr_set4_op9_slots (hdr := hdr) (ns := ns)
    (v1 := hdr.getD (64 + (sp - 1)) 0#64) (v2 := hdr.getD (128 + (sp - 1)) 0#64)
    (v3 := hdr.getD 4 0#64 + 1#64) (v4 := hdr.getD 2 0#64 - 1#64) hhL hnsLt
  have hg2Nat : (hdr'.getD 2 0#64).toNat = sp - 1 := hsl.2.2.1 ▸ hspSub
  have hg4Nat : (hdr'.getD 4 0#64).toNat = ns + 1 := hsl.2.2.2.2.1 ▸ hns1
  have hwf' : K.StateWf unit hdr' st :=
    K.stateWf_of_hdr_core hwf hsl.1 hsl.2.1 hsl.2.2.2.2.2.1
      ⟨hg2Nat ▸ nat_sub_le_of_le hs0.1, hsl.2.2.2.1 ▸ hs0.2.1, hg4Nat ▸ hnsLt,
       fun s hs =>
         have hsLt : s < sp := nat_lt_of_lt_sub (hg2Nat ▸ hs)
         have hq := hsl.2.2.2.2.2.2.2.2.1 s (Nat.lt_of_lt_of_le hsLt hs0.1)
         stk_slot_wf_of_eq hq.1 hq.2.1 hq.2.2 hsl.2.1 (hs0.2.2.2.1 s hsLt),
       fun h hh =>
         have hh0 := hsl.2.2.2.1 ▸ hh
         have hq := hsl.2.2.2.2.2.2.2.2.2.1 h (Nat.lt_of_lt_of_le hh0 hs0.2.1)
         pair_slot_wf_of_eq hq.1 hq.2 hsl.2.1 (hs0.2.2.2.2.1 h hh0),
       fun t ht => by
         by_cases hlt : t < ns
         · have hq := hsl.2.2.2.2.2.2.2.2.2.2 t hlt
           exact pair_slot_wf_of_eq hq.1 hq.2 hsl.2.1 (hs0.2.2.2.2.2 t hlt)
         · rw [eq_of_lt_succ_not_lt (hg4Nat ▸ ht) hlt, hsl.2.2.2.2.2.2.1,
             hsl.2.2.2.2.2.2.2.1, hsl.2.1]
           exact (hs0.2.2.2.1 (sp - 1) (nat_sub1_lt hsp1)).1⟩
  have hext : K.Extends hdr st hdr' st :=
    K.extends_step_grow hsl.1 hsl.2.1 hsl.2.2.2.1 hsl.2.2.2.2.2.1 (hg4Nat ▸ Nat.le_succ ns)
      (fun h hh => hsl.2.2.2.2.2.2.2.2.2.1 h (Nat.lt_of_lt_of_le hh hs0.2.1))
      hsl.2.2.2.2.2.2.2.2.2.2
  refine ⟨hwf', fun i ctx hhyps => ?_, hext⟩
  have hb := hideal i ctx fun h hh => by
    rw [← K.extends_hypDen hwf hm0 hm0 hext hwf' hh i ctx]; exact hhyps h (hsl.2.2.2.1 ▸ hh)
  refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
  · have hsLt : s < sp := nat_lt_of_lt_sub (hg2Nat ▸ hs)
    have hq := hsl.2.2.2.2.2.2.2.2.1 s (Nat.lt_of_lt_of_le hsLt hs0.1)
    rw [K.extends_stkDen hwf hm0 hm0 hext hwf' hsLt hq.1 hq.2.1 i ctx]
    exact hb.1 s hsLt (hq.2.2 ▸ hid)
  · by_cases hlt : t < ns
    · have hq := hsl.2.2.2.2.2.2.2.2.2.2 t hlt
      rw [K.extends_stepDen hwf hm0 hm0 hext hwf' hlt hq.1 hq.2 i ctx]; exact hb.2 t hlt
    · rw [eq_of_lt_succ_not_lt (hg4Nat ▸ ht) hlt]; dsimp only [stepDen]
      rw [hsl.2.2.2.2.2.2.1, hsl.2.2.2.2.2.2.2.1]
      exact hb.1 (sp - 1) (nat_sub1_lt hsp1) hid1

/-! ## 3. Shared WP Proofs for `eval_step` (`op ∈ 2..6` and `op >= 7`) -/

private theorem op_absurd_lt {P : Prop} {w : BitVec 64} {n k : Nat}
    (hge : n ≤ (w &&& 255#64).toNat) (hk : k < n) (hk256 : k < 256)
    (heq : w &&& 255#64 = BitVec.ofNat 64 k) : P := by
  have h1 : (w &&& 255#64).toNat = k := by
    rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk256 (by decide))]
  exact absurd (h1 ▸ hge) (Nat.not_le_of_lt hk)

private theorem bv64_toNat_eq_imm {x : BitVec 64} {k : Nat} (hk : k < 256)
    (h : x = BitVec.ofNat 64 k) : x.toNat = k := by
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))]

private theorem wp_load_hdr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {work : BitVec 64} {a : Arg Val i64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Val i64 → Expr Val Cont rs} (i : Nat) {v : BitVec 64}
    (ha : a.val = work + BitVec.ofNat 64 (8 * i)) (hi : i < hdr.length)
    (hv : hdr.getD i 0#64 = v) (hm : (array64 work hdr ⋆ R) m)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m :=
  wp_load_array64 ha hi hm ((bv64_getElem_getD0 hdr hi rfl).trans hv ▸ hk)

private theorem wp_load_imm_hdr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {work : BitVec 64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i64 → Expr Val Cont rs} (i : Nat) {v : BitVec 64}
    (hi : i < hdr.length) (hv : hdr.getD i 0#64 = v) (hm : (array64 work hdr ⋆ R) m)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm (BitVec.ofNat 64 i), .imm 8, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var work, .var p1.1, ())) fun p2 =>
      .load i64 (.var p2.1) k) m :=
  wp_mul_add (wp_load_hdr i (addr_mul8_imm work i) hi hv hm hk)

private theorem wp_load_sub_hdr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {work sp : BitVec 64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i64 → Expr Val Cont rs} (c d : Nat) {v : BitVec 64}
    (hc : d ≤ c) (hcHi : c ≤ 256) (hspLo : d ≤ sp.toNat) (hspHi : sp.toNat ≤ 64)
    (hi : c + (sp.toNat - d) < hdr.length) (hv : hdr.getD (c + (sp.toNat - d)) 0#64 = v)
    (hm : (array64 work hdr ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.imm (BitVec.ofNat 64 c), .var sp, ())) fun p1 =>
      .let_ (Op.mk (.sub i64) (.var p1.1, .imm (BitVec.ofNat 64 d), ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.1, .imm 8, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (.var work, .var p3.1, ())) fun p4 =>
      .load i64 (.var p4.1) k) m :=
  wp_add_sub_mul_add (wp_load_hdr _ (addr_slot_sub work c d sp hc hcHi hspLo hspHi) hi hv hm hk)

private theorem wp_copy_imm_to_sub {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {work sp : BitVec 64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (c d src : Nat) {v : BitVec 64}
    (hc : d ≤ c) (hcHi : c ≤ 256) (hspLo : d ≤ sp.toNat) (hspHi : sp.toNat ≤ 64)
    (hsrc : src < hdr.length) (hdst : c + (sp.toNat - d) < hdr.length)
    (hv : hdr.getD src 0#64 = v) (hm : (array64 work hdr ⋆ R) m)
    (hk : ∀ m', (array64 work (hdr.set (c + (sp.toNat - d)) v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.imm (BitVec.ofNat 64 c), .var sp, ())) fun p1 =>
      .let_ (Op.mk (.sub i64) (.var p1.1, .imm (BitVec.ofNat 64 d), ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.1, .imm 8, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (.var work, .var p3.1, ())) fun p4 =>
      .let_ (Op.mk (.mul i64) (.imm (BitVec.ofNat 64 src), .imm 8, ())) fun s1 =>
      .let_ (Op.mk (.add i64) (.var work, .var s1.1, ())) fun s2 =>
      .load i64 (.var s2.1) fun vl => .store (.var vl) (.var p4.1) k) m :=
  wp_add_sub_mul_add (wp_mul_add (wp_load_hdr src (addr_mul8_imm work src) hsrc hv hm
    (wp_store_array64 (addr_slot_sub work c d sp hc hcHi hspLo hspHi) hdst hm hk)))

private theorem wp_copy_add_to_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {work dx sx : BitVec 64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (dst src : Nat) {v : BitVec 64}
    (hdO : dst ≤ 1536) (hsO : src ≤ 1536) (hdx : dx.toNat < 1024) (hsx : sx.toNat < 1024)
    (hsrc : src + sx.toNat < hdr.length) (hdst : dst + dx.toNat < hdr.length)
    (hv : hdr.getD (src + sx.toNat) 0#64 = v) (hm : (array64 work hdr ⋆ R) m)
    (hk : ∀ m', (array64 work (hdr.set (dst + dx.toNat) v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.imm (BitVec.ofNat 64 dst), .var dx, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 8, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var work, .var p2.1, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (.imm (BitVec.ofNat 64 src), .var sx, ())) fun s1 =>
      .let_ (Op.mk (.mul i64) (.var s1.1, .imm 8, ())) fun s2 =>
      .let_ (Op.mk (.add i64) (.var work, .var s2.1, ())) fun s3 =>
      .load i64 (.var s3.1) fun vl => .store (.var vl) (.var p3.1) k) m :=
  wp_add_mul_add (wp_add_mul_add (wp_load_hdr (src + sx.toNat)
    (kit_addr_add_c_mul8 work src sx hsO hsx) hsrc hv hm
    (wp_store_array64 (kit_addr_add_c_mul8 work dst dx hdO hdx) hdst hm hk)))

private theorem wp_copy_sub_to_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {work dx sp : BitVec 64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (dst src d : Nat) {v : BitVec 64}
    (hdO : dst ≤ 1536) (hdx : dx.toNat < 1024) (hc : d ≤ src) (hcHi : src ≤ 256)
    (hspLo : d ≤ sp.toNat) (hspHi : sp.toNat ≤ 64)
    (hsrc : src + (sp.toNat - d) < hdr.length) (hdst : dst + dx.toNat < hdr.length)
    (hv : hdr.getD (src + (sp.toNat - d)) 0#64 = v) (hm : (array64 work hdr ⋆ R) m)
    (hk : ∀ m', (array64 work (hdr.set (dst + dx.toNat) v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.imm (BitVec.ofNat 64 dst), .var dx, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 8, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var work, .var p2.1, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (.imm (BitVec.ofNat 64 src), .var sp, ())) fun s1 =>
      .let_ (Op.mk (.sub i64) (.var s1.1, .imm (BitVec.ofNat 64 d), ())) fun s2 =>
      .let_ (Op.mk (.mul i64) (.var s2.1, .imm 8, ())) fun s3 =>
      .let_ (Op.mk (.add i64) (.var work, .var s3.1, ())) fun s4 =>
      .load i64 (.var s4.1) fun vl => .store (.var vl) (.var p3.1) k) m :=
  wp_add_mul_add (wp_add_sub_mul_add (wp_load_hdr _
    (addr_slot_sub work src d sp hc hcHi hspLo hspHi) hsrc hv hm
    (wp_store_array64 (kit_addr_add_c_mul8 work dst dx hdO hdx) hdst hm hk)))

private theorem wp_call_jnz0 {Γ : Env} {as : List Ty} {f : Sym} {S : Spec as [i64]}
    (hHas : Γ.Has f S) {args : Tup (Arg Val) as}
    {e : Tup Val [i64] → Expr Val Cont [i64]} {hint : InlineHint}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hS : S (vals args) m
      (fun r m' => (r.1 = 0#64 → Q (0#64, ()) m') ∧ (r.1 ≠ 0#64 → wp Γ Q X (e r) m')) X) :
    wp Γ Q X (.call f (bs := [i64]) args (fun r =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var r.1, .imm 0, ())) fun c =>
      .jnz (.var c.1) (.ret (.imm 0, ())) (e r)) hint) m :=
  ⟨_, X, hHas _ _ _ _ hS, fun _ _ hp => wp_jnz_eq hp.1 hp.2, fun _ _ _ _ h => h⟩

private theorem wp_eval_step_ge2 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {a1 b1 c1 a2 b2 b3 a4 b4 a5 b5 : Arg Val i64} {w allow_cert : BitVec 64}
    {t0 t1 : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
      Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    {e2 e3 e4 e5 e9 : Expr Val Cont [i64]}
    {e6 e7 e8 : Tup Val [i64] → Expr Val Cont [i64]}
    (hopGe2 : 2 ≤ (w &&& 255#64).toNat) (hfail : Q (0#64, ()) m)
    (h2 : (w &&& 255#64).toNat = 2 → wp Γ Q X e2 m)
    (h3 : (w &&& 255#64).toNat = 3 → wp Γ Q X e3 m)
    (h4 : (w &&& 255#64).toNat = 4 → wp Γ Q X e4 m)
    (h5 : (w &&& 255#64).toNat = 5 → wp Γ Q X e5 m)
    (h6 : (w &&& 255#64).toNat = 6 → wp Γ Q X (e6 (w >>> 8, ())) m)
    (h7 : allow_cert ≠ 0#64 → wp Γ Q X (e7 (w >>> 8, ())) m)
    (h8 : allow_cert ≠ 0#64 → wp Γ Q X (e8 (w >>> 8, ())) m)
    (h9 : allow_cert ≠ 0#64 → wp Γ Q X e9 m) :
    wp Γ Q X (
      .let_ (Op.mk (.mul i64) (a1, b1, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (c1, .var p1.1, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (a2, b2, ())) fun p3 =>
      .let_ (Op.mk (.mul i64) (.var p3.1, b3, ())) fun p4 =>
      .let_ (Op.mk (.add i64) (.var p2.1, .var p4.1, ())) fun p5 =>
      .let_ (Op.mk (.mul i64) (a4, b4, ())) fun p6 =>
      .let_ (Op.mk (.add i64) (.var p5.1, .var p6.1, ())) fun p7 =>
      .let_ (Op.mk (.mul i64) (a5, b5, ())) fun p8 =>
      .let_ (Op.mk (.and i64) (.var w, .imm 255, ())) fun op =>
      .let_ (Op.mk (.lshr i64) (.var w, .imm 8, ())) fun arg =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var op.1, .imm 0, ())) fun b0 =>
        .jnz (.var b0.1) (t0 p2 p5 p7 p8 op arg)
      (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var op.1, .imm 1, ())) fun b1 =>
        .jnz (.var b1.1) (t1 p2 p5 p7 p8 op arg)
      (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var op.1, .imm 2, ())) fun b2 =>
        .jnz (.var b2.1) e2
      (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var op.1, .imm 3, ())) fun b3 =>
        .jnz (.var b3.1) e3
      (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var op.1, .imm 4, ())) fun b4 =>
        .jnz (.var b4.1) e4
      (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var op.1, .imm 5, ())) fun b5 =>
        .jnz (.var b5.1) e5
      (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var op.1, .imm 6, ())) fun b6 =>
        .jnz (.var b6.1) (e6 arg)
      (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var allow_cert, .imm 0, ())) fun bc =>
        .jnz (.var bc.1) (.ret (.imm 0, ()))
      (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var op.1, .imm 7, ())) fun b7 =>
        .jnz (.var b7.1) (e7 arg)
      (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var op.1, .imm 8, ())) fun b8 =>
        .jnz (.var b8.1) (e8 arg)
      (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var op.1, .imm 9, ())) fun b9 =>
        .jnz (.var b9.1) e9 (.ret (.imm 0, ()))))))))))))) m :=
  wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add (wp_step_mul_i64
    (wp_step_and_i64 (kit_wp_step_lshr8_i64
      (wp_jnz_eq (fun h => op_absurd_lt hopGe2 (k := 0) (by decide) (by decide) h) fun _ =>
       wp_jnz_eq (fun h => op_absurd_lt hopGe2 (k := 1) (by decide) (by decide) h) fun _ =>
       wp_jnz_eq (fun h => h2 (bv64_toNat_eq_imm (by decide) h)) fun _ =>
       wp_jnz_eq (fun h => h3 (bv64_toNat_eq_imm (by decide) h)) fun _ =>
       wp_jnz_eq (fun h => h4 (bv64_toNat_eq_imm (by decide) h)) fun _ =>
       wp_jnz_eq (fun h => h5 (bv64_toNat_eq_imm (by decide) h)) fun _ =>
       wp_jnz_eq (fun h => h6 (bv64_toNat_eq_imm (by decide) h)) fun _ =>
       wp_jnz_eq (fun _ => hfail) fun hallow =>
       wp_jnz_eq (fun _ => h7 hallow) fun _ =>
       wp_jnz_eq (fun _ => h8 hallow) fun _ =>
       wp_jnz_eq (fun _ => h9 hallow) fun _ => hfail)))))))

private theorem wp_load_sub3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {work sp : BitVec 64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Expr Val Cont rs} (d : Nat)
    (hd : d ≤ 64) (hspLo : d ≤ sp.toNat) (hspHi : sp.toNat ≤ 64) (hhL : hdr.length = 2048)
    (hm : (array64 work hdr ⋆ R) m)
    (hk : wp Γ Q X (k (hdr.getD (64 + (sp.toNat - d)) 0#64)
      (hdr.getD (128 + (sp.toNat - d)) 0#64) (hdr.getD (192 + (sp.toNat - d)) 0#64)) m) :
    wp Γ Q X (
      .let_ (Op.mk (.add i64) (.imm 64, .var sp, ())) fun a1 =>
      .let_ (Op.mk (.sub i64) (.var a1.1, .imm (BitVec.ofNat 64 d), ())) fun a2 =>
      .let_ (Op.mk (.mul i64) (.var a2.1, .imm 8, ())) fun a3 =>
      .let_ (Op.mk (.add i64) (.var work, .var a3.1, ())) fun a4 => .load i64 (.var a4.1) fun v1 =>
      .let_ (Op.mk (.add i64) (.imm 128, .var sp, ())) fun b1 =>
      .let_ (Op.mk (.sub i64) (.var b1.1, .imm (BitVec.ofNat 64 d), ())) fun b2 =>
      .let_ (Op.mk (.mul i64) (.var b2.1, .imm 8, ())) fun b3 =>
      .let_ (Op.mk (.add i64) (.var work, .var b3.1, ())) fun b4 => .load i64 (.var b4.1) fun v2 =>
      .let_ (Op.mk (.add i64) (.imm 192, .var sp, ())) fun c1 =>
      .let_ (Op.mk (.sub i64) (.var c1.1, .imm (BitVec.ofNat 64 d), ())) fun c2 =>
      .let_ (Op.mk (.mul i64) (.var c2.1, .imm 8, ())) fun c3 =>
      .let_ (Op.mk (.add i64) (.var work, .var c3.1, ())) fun c4 =>
      .load i64 (.var c4.1) fun v3 => k v1 v2 v3) m :=
  have hle := nat_sub_le_of_le (k := d) hspHi
  wp_load_sub_hdr 64 d hd (by decide) hspLo hspHi (hdr_add_le_lt hhL (by decide) hle) rfl hm
    (wp_load_sub_hdr 128 d (Nat.le_trans hd (by decide)) (by decide) hspLo hspHi
      (hdr_add_le_lt hhL (by decide) hle) rfl hm
      (wp_load_sub_hdr 192 d (Nat.le_trans hd (by decide)) (by decide) hspLo hspHi
        (hdr_add_le_lt hhL (by decide) hle) rfl hm hk))

private theorem wp_load2_uge2 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {work arg : BitVec 64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i64 → Expr Val Cont [i64]} (limIdx : Nat) (hlim : limIdx < 2048)
    (hhL : hdr.length = 2048) (hm : (array64 work hdr ⋆ R) m) (hfail : Q (0#64, ()) m)
    (hk : (hdr.getD 2 0#64).toNat < 64 → arg.toNat < (hdr.getD limIdx 0#64).toNat →
      wp Γ Q X (k (hdr.getD 2 0#64)) m) :
    wp Γ Q X (
      .let_ (Op.mk (.mul i64) (.imm 2, .imm 8, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var work, .var p1.1, ())) fun p2 => .load i64 (.var p2.1) fun sp =>
      .let_ (Op.mk (.mul i64) (.imm (BitVec.ofNat 64 limIdx), .imm 8, ())) fun q1 =>
      .let_ (Op.mk (.add i64) (.var work, .var q1.1, ())) fun q2 => .load i64 (.var q2.1) fun lim =>
      .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var sp, .imm 64, ())) fun c0 =>
      .jnz (.var c0.1) (.ret (.imm 0, ()))
        (.let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var arg, .var lim, ())) fun c1 =>
        .jnz (.var c1.1) (.ret (.imm 0, ())) (k sp))) m :=
  wp_load_imm_hdr 2 (hdr2048_lt hhL (by decide)) rfl hm
    (wp_load_imm_hdr limIdx (hdr2048_lt hhL hlim) rfl hm
      (wp_jnz_uge (fun _ => hfail) fun hspLt =>
        wp_jnz_uge (fun _ => hfail) fun hargLt => hk hspLt hargLt))

public theorem eval_step_ge2_wp (K : CrpRpnKit) (Γ : Env)
    (hAdd : Γ.Has "crp_bv64_op_addsub" K.opAddSubSpec)
    (hNeg : Γ.Has "crp_bv64_op_neg" K.opNegSpec)
    (hMul : Γ.Has "crp_bv64_mul_slices" K.mulSlicesSpec)
    (hPow : Γ.Has "crp_bv64_op_pow" K.opPowSpec)
    (work unit w allow_cert : BitVec 64) (mem : Mem 64)
    (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (hopGe2 : 2 ≤ (w &&& 255#64).toNat)
    (hspec : K.evalStepSpec (work, unit, w, allow_cert, ()) mem Q X) :
    Func.wp Γ crp_bv64_eval_step_body (work, unit, w, allow_cert, ()) mem Q X := by
  refine hspec.elim fun hdr hspec => hspec.elim fun st hspec => hspec.elim fun R hspec => ?_
  have hm := hspec.1; have hwf := hspec.2.1
  have hideal := hspec.2.2.1; have hQ := hspec.2.2.2
  have hsp0 := K.splitHdr hm
  refine hsp0.2.2.elim fun Rhdr hspR => ?_
  have hhL := hsp0.1; have hm0 := hsp0.2.1; have hsepH := hspR.1; have hreH := hspR.2
  have hs0 := K.stateWf_stacks hwf
  have hfail : Q (0#64, ()) mem := hQ 0#64 hdr st mem hm (fun h => absurd rfl h)
  dsimp only [Func.wp, crp_bv64_eval_step_body, op1, op2]
  refine wp_eval_step_ge2 hopGe2 hfail
    (fun hop2 => ?_) (fun hop3 => ?_) (fun hop4 => ?_) (fun hop5 => ?_) (fun hop6 => ?_)
    (fun hallowNe => ?_) (fun hallowNe => ?_) (fun hallowNe => ?_)
  · -- op == 2 (ADD)
    refine kit_call_step_ret hAdd (work, unit, 0#64, ())
      ⟨hdr, st, R, hm, hwf, hideal, fun r hdr' st' m' hm' hpost =>
        hQ r hdr' st' m' hm' fun hr =>
          let p := hpost hr
          ⟨p.2.1, p.2.2.1, p.2.2.2.1, fun _ =>
            ⟨p.2.2.2.2.2.1, K.eval_addsub_stk hm0 (K.splitHdr hm').2.1 hwf p.2.1 p.2.2.2.1
              p.1 p.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 (Or.inl ⟨rfl, hop2⟩)⟩⟩⟩
  · -- op == 3 (SUB)
    refine kit_call_step_ret hAdd (work, unit, 1#64, ())
      ⟨hdr, st, R, hm, hwf, hideal, fun r hdr' st' m' hm' hpost =>
        hQ r hdr' st' m' hm' fun hr =>
          let p := hpost hr
          ⟨p.2.1, p.2.2.1, p.2.2.2.1, fun _ =>
            ⟨p.2.2.2.2.2.1, K.eval_addsub_stk hm0 (K.splitHdr hm').2.1 hwf p.2.1 p.2.2.2.1
              p.1 p.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 (Or.inr ⟨rfl, hop3⟩)⟩⟩⟩
  · -- op == 4 (NEG)
    refine kit_call_step_ret hNeg (work, unit, ())
      ⟨hdr, st, R, hm, hwf, hideal, fun r hdr' st' m' hm' hpost =>
        hQ r hdr' st' m' hm' fun hr =>
          let p := hpost hr
          ⟨p.2.1, p.2.2.1, p.2.2.2.1, fun _ =>
            ⟨p.2.2.2.2.2.1, K.eval_unop_stk hm0 (K.splitHdr hm').2.1 hwf p.2.1 p.2.2.2.1
              p.1 p.2.2.2.2.1 p.2.2.2.2.2.2.1 (Or.inl ⟨hop4, p.2.2.2.2.2.2.2⟩)⟩⟩⟩
  · -- op == 5 (MUL)
    refine wp_load_imm_hdr 2 (hdr2048_lt hhL (by decide)) rfl hsepH ?_
    refine wp_jnz_ult (fun _ => hfail) fun hsp2' => ?_
    have hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat := hsp2'
    have hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat := Nat.le_trans (by decide) hsp2
    have hle2 := nat_sub_le_of_le (k := 2) hs0.1
    refine wp_load_sub3 2 (by decide) hsp2 hs0.1 hhL hsepH ?_
    refine wp_load_sub3 1 (by decide) hsp1 hs0.1 hhL hsepH ?_
    refine wp_call_jnz0 hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨hdr, st, R, hm, hwf, hideal, (hs0.2.2.2.1 _ (nat_sub2_lt hsp2)).1,
      (hs0.2.2.2.1 _ (nat_sub1_lt hsp1)).1, fun r1 hdr1 st1 mem1 hm1 hmulP =>
        ⟨fun _ => hQ 0#64 hdr1 st1 mem1 hm1 (fun h => absurd rfl h), fun hr1Ne => ?_⟩⟩
    have hsp1h := K.splitHdr hm1
    refine hsp1h.2.2.elim fun Rh1 hsp1R => ?_
    have hh1L := hsp1h.1
    refine wp_mul_add (wp_step_sub_i64 (wp_store_array64 (i := 2) (addr_mul8_imm work 2)
      (hdr2048_lt hh1L (by decide)) hsp1R.1 fun m1 hm1a => ?_))
    refine wp_copy_imm_to_sub 64 2 5 (by decide) (by decide) hsp2 hs0.1
      (set_lt (hdr2048_lt hh1L (by decide))) (set_lt (hdr_add_le_lt hh1L (by decide) hle2))
      (bv64_getD_set_ne _ _ _ _ (by decide)) hm1a fun m2 hm2 => ?_
    have hg6 : ((hdr1.set 2 (hdr.getD 2 0#64 - 1#64)).set
        (64 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 5 0#64)).getD 6 0#64 =
        hdr1.getD 6 0#64 := by
      rw [bv64_getD_set_ne _ _ _ _ (add_ne_of_lt (by decide)),
        bv64_getD_set_ne _ _ _ _ (by decide)]
    refine wp_copy_imm_to_sub 128 2 6 (by decide) (by decide) hsp2 hs0.1
      (set_lt (set_lt (hdr2048_lt hh1L (by decide))))
      (set_lt (set_lt (hdr_add_le_lt hh1L (by decide) hle2))) hg6 hm2 fun m3 hm3 => ?_
    refine wp_add_sub_mul_add (wp_step_or_i64 (wp_store_array64
      (addr_slot_sub work 192 2 _ (by decide) (by decide) hsp2 hs0.1)
      (set_lt (set_lt (set_lt (hdr_add_le_lt hh1L (by decide) hle2)))) hm3 fun mF hmF => ?_))
    have pm := hmulP hr1Ne
    have hpost := K.eval_op5_post hh1L hm0 hsp1h.2.1 hwf hideal pm.1 pm.2.1 pm.2.2.1
      hsp2 hop5 pm.2.2.2.1 pm.2.2.2.2.1 pm.2.2.2.2.2.1 pm.2.2.2.2.2.2.2.1 rfl rfl
      pm.2.2.2.2.2.2.2.2 rfl
    exact hQ 1#64 _ st1 mF (hsp1R.2 _ mF (len_set (len_set (len_set (len_set hh1L)))) hmF)
      fun _ => ⟨hpost.1, hpost.2.1, hpost.2.2.1, fun _ => ⟨hpost.2.2.2.1, hpost.2.2.2.2⟩⟩
  · -- op == 6 (POW)
    refine kit_call_step_ret hPow (work, unit, w >>> 8, ())
      ⟨hdr, st, R, hm, hwf, hideal, fun r hdr' st' m' hm' hpost =>
        hQ r hdr' st' m' hm' fun hr =>
          let p := hpost hr
          ⟨p.2.1, p.2.2.1, p.2.2.2.1, fun _ =>
            ⟨p.2.2.2.2.2.1, K.eval_unop_stk hm0 (K.splitHdr hm').2.1 hwf p.2.1 p.2.2.2.1
              p.1 p.2.2.2.2.1 p.2.2.2.2.2.2.1
              (Or.inr ⟨hop6, fun i ctx => by
                rw [BitVec.ushiftRight_eq']; exact p.2.2.2.2.2.2.2 i ctx⟩)⟩⟩⟩
  · -- op == 7 (PUSH_HYP)
    refine wp_load2_uge2 3 (by decide) hhL hsepH hfail fun hspLt hargLt => ?_
    have harg512 : (w >>> 8).toNat < 512 :=
      Nat.lt_of_lt_of_le hargLt (Nat.le_trans hs0.2.1 (by decide))
    have harg1024 : (w >>> 8).toNat < 1024 := Nat.lt_trans harg512 (by decide)
    have hsp1024 : (hdr.getD 2 0#64).toNat < 1024 := Nat.lt_trans hspLt (by decide)
    refine wp_copy_add_to_add 64 256 (by decide) (by decide) hsp1024 harg1024
      (hdr_add_lt hhL (by decide) harg512) (hdr_add_lt hhL (by decide) hspLt)
      rfl hsepH fun m1 hm1 => ?_
    have hne := add_ne_add_of_lt (b := 512) (y := (w >>> 8).toNat)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hspLt 64) (by decide))
    refine wp_copy_add_to_add 128 512 (by decide) (by decide) hsp1024 harg1024
      (set_lt (hdr_add_lt hhL (by decide) harg512)) (set_lt (hdr_add_lt hhL (by decide) hspLt))
      (bv64_getD_set_ne _ _ _ _ hne) hm1 fun m2 hm2 => ?_
    refine wp_add_mul_add (wp_store_array64
      (kit_addr_add_c_mul8 work 192 _ (by decide) hsp1024)
      (set_lt (set_lt (hdr_add_lt hhL (by decide) hspLt))) hm2 fun m3 hm3 => ?_)
    refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (i := 2) (addr_mul8_imm work 2)
      (set_lt (set_lt (set_lt (hdr2048_lt hhL (by decide))))) hm3 fun mF hmF => ?_))
    have hpost := K.eval_op78_finish hhL hm0 hwf hideal hspLt
      (hs0.2.2.2.2.1 _ hargLt) (fun _ _ hhyps => hhyps _ hargLt) rfl
    exact hQ 1#64 _ st mF (hreH _ mF (len_set (len_set (len_set (len_set hhL)))) hmF)
      fun _ => ⟨hpost.1, hpost.2.1, hpost.2.2, fun h0 => absurd h0 hallowNe⟩
  · -- op == 8 (PUSH_STEP)
    refine wp_load2_uge2 4 (by decide) hhL hsepH hfail fun hspLt hargLt => ?_
    have harg512 : (w >>> 8).toNat < 512 := Nat.lt_of_lt_of_le hargLt hs0.2.2.1
    have harg1024 : (w >>> 8).toNat < 1024 := Nat.lt_trans harg512 (by decide)
    have hsp1024 : (hdr.getD 2 0#64).toNat < 1024 := Nat.lt_trans hspLt (by decide)
    refine wp_copy_add_to_add 64 768 (by decide) (by decide) hsp1024 harg1024
      (hdr_add_lt hhL (by decide) harg512) (hdr_add_lt hhL (by decide) hspLt)
      rfl hsepH fun m1 hm1 => ?_
    have hne := add_ne_add_of_lt (b := 1280) (y := (w >>> 8).toNat)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hspLt 64) (by decide))
    refine wp_copy_add_to_add 128 1280 (by decide) (by decide) hsp1024 harg1024
      (set_lt (hdr_add_lt hhL (by decide) harg512)) (set_lt (hdr_add_lt hhL (by decide) hspLt))
      (bv64_getD_set_ne _ _ _ _ hne) hm1 fun m2 hm2 => ?_
    refine wp_add_mul_add (wp_store_array64
      (kit_addr_add_c_mul8 work 192 _ (by decide) hsp1024)
      (set_lt (set_lt (hdr_add_lt hhL (by decide) hspLt))) hm2 fun m3 hm3 => ?_)
    refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (i := 2) (addr_mul8_imm work 2)
      (set_lt (set_lt (set_lt (hdr2048_lt hhL (by decide))))) hm3 fun mF hmF => ?_))
    have hpost := K.eval_op78_finish hhL hm0 hwf hideal hspLt
      (hs0.2.2.2.2.2 _ hargLt) (fun i ctx hhyps => (hideal i ctx hhyps).2 _ hargLt) rfl
    exact hQ 1#64 _ st mF (hreH _ mF (len_set (len_set (len_set (len_set hhL)))) hmF)
      fun _ => ⟨hpost.1, hpost.2.1, hpost.2.2, fun h0 => absurd h0 hallowNe⟩
  · -- op == 9 (STORE_STEP)
    refine wp_load_imm_hdr 2 (hdr2048_lt hhL (by decide)) rfl hsepH ?_
    refine wp_load_imm_hdr 4 (hdr2048_lt hhL (by decide)) rfl hsepH ?_
    refine wp_jnz_ult (fun _ => hfail) fun hsp1 => ?_
    refine wp_jnz_uge (fun _ => hfail) fun hnsLt => ?_
    have hle1 := nat_sub_le_of_le (k := 1) hs0.1
    have hns1024 : (hdr.getD 4 0#64).toNat < 1024 := Nat.lt_trans hnsLt (by decide)
    refine wp_load_sub_hdr 192 1 (by decide) (by decide) hsp1 hs0.1
      (hdr_add_le_lt hhL (by decide) hle1) rfl hsepH ?_
    refine wp_jnz_ne (fun _ => hfail) fun hid1 => ?_
    refine wp_copy_sub_to_add 768 64 1 (by decide) hns1024 (by decide) (by decide) hsp1 hs0.1
      (hdr_add_le_lt hhL (by decide) hle1) (hdr_add_lt hhL (by decide) hnsLt)
      rfl hsepH fun m1 hm1 => ?_
    have hne := (add_ne_add_of_lt (b := 768) (y := (hdr.getD 4 0#64).toNat)
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left hle1 128) (by decide))).symm
    refine wp_copy_sub_to_add 1280 128 1 (by decide) hns1024 (by decide) (by decide) hsp1 hs0.1
      (set_lt (hdr_add_le_lt hhL (by decide) hle1)) (set_lt (hdr_add_lt hhL (by decide) hnsLt))
      (bv64_getD_set_ne _ _ _ _ hne) hm1 fun m2 hm2 => ?_
    refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (i := 4) (addr_mul8_imm work 4)
      (set_lt (set_lt (hdr2048_lt hhL (by decide)))) hm2 fun m3 hm3 => ?_))
    refine wp_mul_add (wp_step_sub_i64 (wp_store_array64 (i := 2) (addr_mul8_imm work 2)
      (set_lt (set_lt (set_lt (hdr2048_lt hhL (by decide))))) hm3 fun mF hmF => ?_))
    have hpost := K.eval_op9_post hhL hm0 hwf hideal hsp1 hnsLt hid1 rfl
    exact hQ 1#64 _ st mF (hreH _ mF (len_set (len_set (len_set (len_set hhL)))) hmF)
      fun _ => ⟨hpost.1, hpost.2.1, hpost.2.2, fun h0 => absurd h0 hallowNe⟩

public theorem eval_step_op26_wp (K : CrpRpnKit) (Γ : Env)
    (hAdd : Γ.Has "crp_bv64_op_addsub" K.opAddSubSpec)
    (hNeg : Γ.Has "crp_bv64_op_neg" K.opNegSpec)
    (hMul : Γ.Has "crp_bv64_mul_slices" K.mulSlicesSpec)
    (hPow : Γ.Has "crp_bv64_op_pow" K.opPowSpec)
    (work unit w allow_cert : BitVec 64) (mem : Mem 64)
    (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (hopGe2 : 2 ≤ (w &&& 255#64).toNat) (hopLt7 : (w &&& 255#64).toNat < 7)
    (hspec : K.evalStepSpec (work, unit, w, allow_cert, ()) mem Q X) :
    Func.wp Γ crp_bv64_eval_step_body (work, unit, w, allow_cert, ()) mem Q X :=
  let _ := hopLt7
  K.eval_step_ge2_wp Γ hAdd hNeg hMul hPow work unit w allow_cert mem Q X hopGe2 hspec

/-! ## 3b. Shared `op_pow` Pure Postconditions & Loop/Exit WP on `CrpRpnKit` -/

private theorem hdr_scratch_pres (K : CrpRpnKit) {unit : Nat}
    {hdr hdr' : List (BitVec 64)} {st : K.St}
    (hm0 : K.MemWf unit st) (hwf : K.StateWf unit hdr st) (hideal : K.IdealSound hdr st)
    (hpres : ∀ u, u < 5 ∨ u = 7 ∨ 64 ≤ u → hdr'.getD u 0#64 = hdr.getD u 0#64) :
    K.StateWf unit hdr' st ∧ K.IdealSound hdr' st ∧ K.Extends hdr st hdr' st := by
  have hg0 := hpres 0 (Or.inl (by decide))
  have hg1 := hpres 1 (Or.inl (by decide))
  have hg2 := hpres 2 (Or.inl (by decide))
  have hg3 := hpres 3 (Or.inl (by decide))
  have hg4 := hpres 4 (Or.inl (by decide))
  have hg7 := hpres 7 (Or.inr (Or.inl rfl))
  have hge : ∀ c s, 64 ≤ c → hdr'.getD (c + s) 0#64 = hdr.getD (c + s) 0#64 := fun c s hc =>
    hpres _ (Or.inr (Or.inr (Nat.le_trans hc (Nat.le_add_right c s))))
  have hs0 := K.stateWf_stacks hwf
  have hwf' : K.StateWf unit hdr' st :=
    K.stateWf_of_hdr_core hwf hg0 hg1 hg7
      ⟨hg2 ▸ hs0.1, hg3 ▸ hs0.2.1, hg4 ▸ hs0.2.2.1,
       fun s hs => stk_slot_wf_of_eq (hge 64 s (by decide)) (hge 128 s (by decide))
         (hge 192 s (by decide)) hg1 (hs0.2.2.2.1 s (hg2 ▸ hs)),
       fun h hh => pair_slot_wf_of_eq (hge 256 h (by decide)) (hge 512 h (by decide)) hg1
         (hs0.2.2.2.2.1 h (hg3 ▸ hh)),
       fun t ht => pair_slot_wf_of_eq (hge 768 t (by decide)) (hge 1280 t (by decide)) hg1
         (hs0.2.2.2.2.2 t (hg4 ▸ ht))⟩
  have hext : K.Extends hdr st hdr' st :=
    K.extends_step_grow hg0 hg1 hg3 hg7 (hg4 ▸ Nat.le_refl _)
      (fun h _ => ⟨hge 256 h (by decide), hge 512 h (by decide)⟩)
      (fun t _ => ⟨hge 768 t (by decide), hge 1280 t (by decide)⟩)
  refine ⟨hwf', fun i ctx hhyps => ?_, hext⟩
  have hb := hideal i ctx fun h hh => by
    rw [← K.extends_hypDen hwf hm0 hm0 hext hwf' hh i ctx]; exact hhyps h (hg3 ▸ hh)
  refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
  · have hs0' : s < (hdr.getD 2 0#64).toNat := hg2 ▸ hs
    rw [K.extends_stkDen hwf hm0 hm0 hext hwf' hs0' (hge 64 s (by decide))
      (hge 128 s (by decide)) i ctx]
    exact hb.1 s hs0' (hge 192 s (by decide) ▸ hid)
  · have ht0 : t < (hdr.getD 4 0#64).toNat := hg4 ▸ ht
    rw [K.extends_stepDen hwf hm0 hm0 hext hwf' ht0 (hge 768 t (by decide))
      (hge 1280 t (by decide)) i ctx]
    exact hb.2 t ht0

public theorem mul_slices_zero_post (K : CrpRpnKit) {unit : Nat}
    {hdr pk2 : List (BitVec 64)} {st : K.St} {abase alen bbase blen : BitVec 64}
    (hhL : hdr.length = 2048) (hm0 : K.MemWf unit st)
    (hwf : K.StateWf unit hdr st) (hideal : K.IdealSound hdr st)
    (h0 : alen = 0#64 ∨ blen = 0#64)
    (hpk2 : pk2 = (hdr.set 5 (hdr.getD 1 0#64)).set 6 0#64) :
    K.StateWf unit pk2 st ∧ K.IdealSound pk2 st ∧ K.Extends hdr st pk2 st ∧
    pk2.getD 2 0#64 = hdr.getD 2 0#64 ∧ pk2.getD 4 0#64 = hdr.getD 4 0#64 ∧
    CrpStkPres hdr pk2 (hdr.getD 2 0#64).toNat ∧
    (∀ u, 10 ≤ u → u ≤ 13 → pk2.getD u 0#64 = hdr.getD u 0#64) ∧
    (pk2.getD 5 0#64).toNat + (pk2.getD 6 0#64).toNat ≤ (pk2.getD 1 0#64).toNat ∧
    (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.sliceDen i ctx st (pk2.getD 5 0#64).toNat (pk2.getD 6 0#64).toNat =
        K.sliceDen i ctx st abase.toNat alen.toNat *
          K.sliceDen i ctx st bbase.toNat blen.toNat) := by
  have hgOth : ∀ u, u ≠ 5 → u ≠ 6 → pk2.getD u 0#64 = hdr.getD u 0#64 := fun u h5 h6 => by
    rw [hpk2, bv64_getD_set_ne _ _ _ _ h6.symm, bv64_getD_set_ne _ _ _ _ h5.symm]
  have hp := K.hdr_scratch_pres hm0 hwf hideal fun u hu =>
    hgOth u (scratch_ne hu (by decide) (by decide) (by decide))
      (scratch_ne hu (by decide) (by decide) (by decide))
  have hg5 : pk2.getD 5 0#64 = hdr.getD 1 0#64 := by
    rw [hpk2, bv64_getD_set_ne _ _ _ _ (by decide),
      bv64_getD_set_self _ _ _ (hdr2048_lt hhL (by decide))]
  have hg6 : pk2.getD 6 0#64 = 0#64 := by
    rw [hpk2, bv64_getD_set_self _ _ _ (set_lt (hdr2048_lt hhL (by decide)))]
  refine ⟨hp.1, hp.2.1, hp.2.2, hgOth 2 (by decide) (by decide), hgOth 4 (by decide) (by decide),
    fun s _ => ⟨hgOth (64 + s) (add_ne_of_lt (by decide)) (add_ne_of_lt (by decide)),
      hgOth (128 + s) (add_ne_of_lt (by decide)) (add_ne_of_lt (by decide)),
      hgOth (192 + s) (add_ne_of_lt (by decide)) (add_ne_of_lt (by decide))⟩,
    fun u h10 _ => hgOth u (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h10))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h10)),
    by rw [hg5, hg6, hgOth 1 (by decide) (by decide),
        show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]; exact Nat.le_refl _,
    fun i ctx => ?_⟩
  rw [hg5, hg6, show (0#64 : BitVec 64).toNat = 0 from rfl, K.sliceDen_zero]
  rcases h0 with rfl | rfl
  · rw [show (0#64 : BitVec 64).toNat = 0 from rfl, K.sliceDen_zero, Semiring.zero_mul]
  · rw [show (0#64 : BitVec 64).toNat = 0 from rfl, K.sliceDen_zero, Semiring.mul_zero]

private theorem op_pow_finish (K : CrpRpnKit) {unit : Nat}
    {hdr hdr1 hdr' : List (BitVec 64)} {st0 st1 : K.St}
    {rb rl newId : BitVec 64} {exp : Nat}
    (hh1L : hdr1.length = 2048) (hm0 : K.MemWf unit st0) (hm1 : K.MemWf unit st1)
    (hwf : K.StateWf unit hdr st0) (hideal : K.IdealSound hdr st0)
    (hwf1 : K.StateWf unit hdr1 st1) (hideal1 : K.IdealSound hdr1 st1)
    (hext1 : K.Extends hdr st0 hdr1 st1)
    (hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat)
    (hspEq1 : hdr1.getD 2 0#64 = hdr.getD 2 0#64)
    (hnsEq1 : hdr1.getD 4 0#64 = hdr.getD 4 0#64)
    (hstk1 : CrpStkPres hdr hdr1 (hdr.getD 2 0#64).toNat)
    (hrBnd : rb.toNat + rl.toNat ≤ (hdr1.getD 1 0#64).toNat)
    (hnewId : newId = 0#64 ∨
      (newId = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 ∧ 0 < exp))
    (hden : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.sliceDen i ctx st1 rb.toNat rl.toNat =
        (K.stkDen i ctx hdr st0 ((hdr.getD 2 0#64).toNat - 1)) ^ exp)
    (hhdr' : hdr' = ((hdr1.set (64 + ((hdr.getD 2 0#64).toNat - 1)) rb).set
      (128 + ((hdr.getD 2 0#64).toNat - 1)) rl).set (192 + ((hdr.getD 2 0#64).toNat - 1)) newId) :
    1 ≤ (hdr.getD 2 0#64).toNat ∧ K.StateWf unit hdr' st1 ∧ K.IdealSound hdr' st1 ∧
    K.Extends hdr st0 hdr' st1 ∧ hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
    hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧ CrpStkPres hdr hdr' ((hdr.getD 2 0#64).toNat - 1) ∧
    (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.stkDen i ctx hdr' st1 ((hdr.getD 2 0#64).toNat - 1) =
        (K.stkDen i ctx hdr st0 ((hdr.getD 2 0#64).toNat - 1)) ^ exp) := by
  have hs0 := K.stateWf_stacks hwf
  let top := (hdr.getD 2 0#64).toNat - 1
  have htopLt0 : top < (hdr.getD 2 0#64).toNat := nat_sub1_lt hsp1
  have htop64 : top < 64 := Nat.lt_of_lt_of_le htopLt0 hs0.1
  have hsl := hhdr'.symm ▸ hdr_set3_powFinish_slots (hdr1 := hdr1) (sp1 := top) (v1 := rb)
    (v2 := rl) (v3 := newId) hh1L htop64
  have hnid01 : newId = 0#64 ∨ newId = 1#64 :=
    hnewId.elim Or.inl fun h => h.1 ▸ (hs0.2.2.2.1 top htopLt0).2
  have hg2Nat : (hdr'.getD 2 0#64).toNat = top + 1 := by
    rw [hsl.2.2.1, hspEq1]; exact (Nat.sub_add_cancel hsp1).symm
  have hp := K.hdr_stack_top_post hm1 hwf1 hideal1 htop64 (hspEq1 ▸ Nat.sub_le _ 1)
    hsl.1.1 hsl.2.1 hg2Nat hsl.1.2.1 hsl.1.2.2.1 hsl.2.2.2.1
    hsl.2.2.2.2.1 hsl.2.2.2.2.2.1 hsl.2.2.2.2.2.2.1 hsl.2.2.2.2.2.2.2
    hsl.1.2.2.2.1 hsl.1.2.2.2.2 hrBnd hnid01 fun i ctx hhyps1 hid => by
      have hb0 := hideal i ctx fun h hh => by
        rw [← K.extends_hypDen hwf hm0 hm1 hext1 hwf1 hh i ctx]
        exact hhyps1 h ((K.extends_ttop_nh hext1).2.1 ▸ hh)
      rcases hnewId with rfl | ⟨rfl, hexpPos⟩
      · exact absurd hid (by decide)
      · rw [hden i ctx, hb0.1 top htopLt0 hid]
        cases exp with
        | zero => exact absurd hexpPos (by decide)
        | succ k => rw [Semiring.pow_succ, Semiring.mul_zero]
  exact ⟨hsp1, hp.1, hp.2.1, K.extends_trans hext1 hp.2.2, hsl.2.2.1.trans hspEq1,
    hsl.1.2.2.1.trans hnsEq1,
    fun s hs => ⟨(hsl.2.2.2.2.2.2.2 s hs).1.trans (hstk1 s (nat_lt_of_lt_sub hs)).1,
      (hsl.2.2.2.2.2.2.2 s hs).2.1.trans (hstk1 s (nat_lt_of_lt_sub hs)).2.1,
      (hsl.2.2.2.2.2.2.2 s hs).2.2.trans (hstk1 s (nat_lt_of_lt_sub hs)).2.2⟩,
    fun i ctx => by dsimp only [stkDen]; rw [hsl.2.2.2.2.1, hsl.2.2.2.2.2.1]; exact hden i ctx⟩

public theorem op_pow_exp0_finish (K : CrpRpnKit) {unit : Nat}
    {hdr pkH1 pkH4 : List (BitVec 64)} {st0 st1 : K.St} {exp : BitVec 64}
    (hhL : hdr.length = 2048) (hm0 : K.MemWf unit st0) (hm1 : K.MemWf unit st1)
    (hwf : K.StateWf unit hdr st0) (hideal : K.IdealSound hdr st0)
    (hwf1 : K.StateWf unit pkH1 st1) (hideal1 : K.IdealSound pkH1 st1)
    (hext1 : K.Extends hdr st0 pkH1 st1)
    (hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat) (hexp0 : exp.toNat = 0)
    (h1Bnd : (hdr.getD 1 0#64).toNat + 1 ≤ (pkH1.getD 1 0#64).toNat)
    (honeDen : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.sliceDen i ctx st1 (hdr.getD 1 0#64).toNat 1 = 1)
    (hpkH1 : pkH1 = hdr.set 1 (hdr.getD 1 0#64 + 1#64))
    (hpkH4 : pkH4 = ((pkH1.set (64 + ((hdr.getD 2 0#64).toNat - 1)) (hdr.getD 1 0#64)).set
      (128 + ((hdr.getD 2 0#64).toNat - 1)) 1#64).set
      (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64) :
    1 ≤ (hdr.getD 2 0#64).toNat ∧ K.StateWf unit pkH4 st1 ∧ K.IdealSound pkH4 st1 ∧
    K.Extends hdr st0 pkH4 st1 ∧ pkH4.getD 2 0#64 = hdr.getD 2 0#64 ∧
    pkH4.getD 4 0#64 = hdr.getD 4 0#64 ∧ CrpStkPres hdr pkH4 ((hdr.getD 2 0#64).toNat - 1) ∧
    (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.stkDen i ctx pkH4 st1 ((hdr.getD 2 0#64).toNat - 1) =
        (K.stkDen i ctx hdr st0 ((hdr.getD 2 0#64).toNat - 1)) ^ exp.toNat) :=
  K.op_pow_finish (exp := exp.toNat) (hpkH1 ▸ len_set hhL) hm0 hm1 hwf hideal hwf1 hideal1
    hext1 hsp1 (by rw [hpkH1, bv64_getD_set_ne _ _ _ _ (by decide)])
    (by rw [hpkH1, bv64_getD_set_ne _ _ _ _ (by decide)])
    (fun s _ => ⟨by rw [hpkH1, bv64_getD_set_ne _ _ _ _ (add_ne_of_lt (by decide)).symm],
      by rw [hpkH1, bv64_getD_set_ne _ _ _ _ (add_ne_of_lt (by decide)).symm],
      by rw [hpkH1, bv64_getD_set_ne _ _ _ _ (add_ne_of_lt (by decide)).symm]⟩)
    h1Bnd (Or.inl rfl)
    (fun i ctx => by rw [hexp0, Semiring.pow_zero]; exact honeDen i ctx) hpkH4

private def PowLoopInv (K : CrpRpnKit) (work unit exp : BitVec 64)
    (hdr : List (BitVec 64)) (st0 : K.St) (R : Mem 64 → Prop) :
    Tup Val [i64] → Mem 64 → Prop :=
  fun p ml =>
    ∃ (hdrL : List (BitVec 64)) (stL : K.St),
      (K.WorkMem work unit.toNat hdrL stL ⋆ R) ml ∧
      K.StateWf unit.toNat hdrL stL ∧ K.IdealSound hdrL stL ∧ K.Extends hdr st0 hdrL stL ∧
      hdrL.getD 2 0#64 = hdr.getD 2 0#64 ∧ hdrL.getD 4 0#64 = hdr.getD 4 0#64 ∧
      CrpStkPres hdr hdrL (hdr.getD 2 0#64).toNat ∧
      (hdrL.getD 10 0#64).toNat + (hdrL.getD 11 0#64).toNat ≤ (hdrL.getD 1 0#64).toNat ∧
      (hdrL.getD 12 0#64).toNat + (hdrL.getD 13 0#64).toNat ≤ (hdrL.getD 1 0#64).toNat ∧
      (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
        K.sliceDen i ctx stL (hdrL.getD 10 0#64).toNat (hdrL.getD 11 0#64).toNat *
          (K.sliceDen i ctx stL (hdrL.getD 12 0#64).toNat (hdrL.getD 13 0#64).toNat) ^ p.1.toNat =
        (K.stkDen i ctx hdr st0 ((hdr.getD 2 0#64).toNat - 1)) ^ exp.toNat)

public theorem op_pow_loop_wp (K : CrpRpnKit) (powStepSym : Sym) (Γ : Env)
    (hStep : Γ.Has powStepSym K.powStepSpec)
    (work unit exp ttop curB curL aid sp : BitVec 64)
    (hdr pkH1 pkH5 : List (BitVec 64)) (st0 st1 : K.St)
    (R : Mem 64 → Prop) (m5 : Mem 64) (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (hhL : hdr.length = 2048) (hm0 : K.MemWf unit.toNat st0)
    (hwf : K.StateWf unit.toNat hdr st0) (hideal : K.IdealSound hdr st0)
    (hwm5 : (K.WorkMem work unit.toNat pkH5 st1 ⋆ R) m5)
    (hwf1 : K.StateWf unit.toNat pkH1 st1) (hideal1 : K.IdealSound pkH1 st1)
    (hext1 : K.Extends hdr st0 pkH1 st1)
    (hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat) (hexpPos : 0 < exp.toNat)
    (hspEq : sp = hdr.getD 2 0#64) (_httEq : ttop = hdr.getD 1 0#64)
    (hcbEq : curB = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (hclEq : curL = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (haidEq : aid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (h1Bnd : ttop.toNat + 1 ≤ (pkH1.getD 1 0#64).toNat)
    (honeDen : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.sliceDen i ctx st1 ttop.toNat 1 = 1)
    (hpkH1 : pkH1 = hdr.set 1 (ttop + 1#64))
    (hpkH5 : pkH5 = (((pkH1.set 10 ttop).set 11 1#64).set 12 curB).set 13 curL)
    (hQ : ∀ (r : BitVec 64) (hdr' : List (BitVec 64)) (st' : K.St) (mem' : Mem 64),
      (K.WorkMem work unit.toNat hdr' st' ⋆ R) mem' →
      (r ≠ 0#64 →
        1 ≤ (hdr.getD 2 0#64).toNat ∧ K.StateWf unit.toNat hdr' st' ∧ K.IdealSound hdr' st' ∧
        K.Extends hdr st0 hdr' st' ∧ hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
        hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
        CrpStkPres hdr hdr' ((hdr.getD 2 0#64).toNat - 1) ∧
        (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
          K.stkDen i ctx hdr' st' ((hdr.getD 2 0#64).toNat - 1) =
            (K.stkDen i ctx hdr st0 ((hdr.getD 2 0#64).toNat - 1)) ^ exp.toNat)) →
      Q (r, ()) mem') :
    wp Γ Q X (opPowLoopExpr powStepSym work unit exp sp aid) m5 := by
  have hm1 : K.MemWf unit.toNat st1 := (K.splitHdr hwm5).2.1
  have hs0 := K.stateWf_stacks hwf
  have hh1L : pkH1.length = 2048 := hpkH1 ▸ len_set hhL
  have h5Oth : ∀ u, u ≠ 10 → u ≠ 11 → u ≠ 12 → u ≠ 13 →
      pkH5.getD u 0#64 = pkH1.getD u 0#64 := fun u h10 h11 h12 h13 => by
    rw [hpkH5, bv64_getD_set_ne _ _ _ _ h13.symm, bv64_getD_set_ne _ _ _ _ h12.symm,
      bv64_getD_set_ne _ _ _ _ h11.symm, bv64_getD_set_ne _ _ _ _ h10.symm]
  have hp5 := K.hdr_scratch_pres hm1 hwf1 hideal1 fun u hu =>
    h5Oth u (scratch_ne hu (by decide) (by decide) (by decide))
      (scratch_ne hu (by decide) (by decide) (by decide))
      (scratch_ne hu (by decide) (by decide) (by decide))
      (scratch_ne hu (by decide) (by decide) (by decide))
  have hg10 : pkH5.getD 10 0#64 = ttop := by
    rw [hpkH5, bv64_getD_set_ne _ _ _ _ (by decide), bv64_getD_set_ne _ _ _ _ (by decide),
      bv64_getD_set_ne _ _ _ _ (by decide), bv64_getD_set_self _ _ _ (hdr2048_lt hh1L (by decide))]
  have hg11 : pkH5.getD 11 0#64 = 1#64 := by
    rw [hpkH5, bv64_getD_set_ne _ _ _ _ (by decide), bv64_getD_set_ne _ _ _ _ (by decide),
      bv64_getD_set_self _ _ _ (set_lt (hdr2048_lt hh1L (by decide)))]
  have hg12 : pkH5.getD 12 0#64 = curB := by
    rw [hpkH5, bv64_getD_set_ne _ _ _ _ (by decide),
      bv64_getD_set_self _ _ _ (set_lt (set_lt (hdr2048_lt hh1L (by decide))))]
  have hg13 : pkH5.getD 13 0#64 = curL := by
    rw [hpkH5, bv64_getD_set_self _ _ _ (set_lt (set_lt (set_lt (hdr2048_lt hh1L (by decide)))))]
  have hcurBnd : curB.toNat + curL.toNat ≤ (hdr.getD 1 0#64).toNat := by
    rw [hcbEq, hclEq]; exact (hs0.2.2.2.1 _ (nat_sub1_lt hsp1)).1
  have h5Ge64 : ∀ c s, 64 ≤ c → pkH5.getD (c + s) 0#64 = hdr.getD (c + s) 0#64 := fun c s hc => by
    have hne : ∀ k < 64, c + s ≠ k := fun k hk =>
      Nat.ne_of_gt (Nat.lt_of_lt_of_le hk (Nat.le_trans hc (Nat.le_add_right c s)))
    rw [h5Oth _ (hne 10 (by decide)) (hne 11 (by decide)) (hne 12 (by decide))
      (hne 13 (by decide)), hpkH1, bv64_getD_set_ne _ _ _ _ (hne 1 (by decide)).symm]
  dsimp only [opPowLoopExpr, op1, op2]
  refine wp_loop_inv (ts := [i64]) (K.PowLoopInv work unit exp hdr st0 R)
    (fun p _ => p.1.toNat) (fun J hJ => ?_) (fun J p ml hinv ih => ?_)
  · refine hJ (exp, ()) m5 ⟨pkH5, st1, hwm5, hp5.1, hp5.2.1, K.extends_trans hext1 hp5.2.2,
      by rw [h5Oth 2 (by decide) (by decide) (by decide) (by decide), hpkH1,
          bv64_getD_set_ne _ _ _ _ (by decide)],
      by rw [h5Oth 4 (by decide) (by decide) (by decide) (by decide), hpkH1,
          bv64_getD_set_ne _ _ _ _ (by decide)],
      fun s _ => ⟨h5Ge64 64 s (by decide), h5Ge64 128 s (by decide), h5Ge64 192 s (by decide)⟩,
      by rw [hg10, hg11, h5Oth 1 (by decide) (by decide) (by decide) (by decide)]; exact h1Bnd,
      by rw [hg12, hg13, h5Oth 1 (by decide) (by decide) (by decide) (by decide)]
         exact Nat.le_trans hcurBnd (K.extends_ttop_nh hext1).1,
      fun i ctx => by
        rw [hg10, hg11, hg12, hg13, show (1#64 : BitVec 64).toNat = 1 from rfl, honeDen i ctx,
          Semiring.one_mul, K.extends_sliceDen hwf hm0 hm1 hext1 hwf1 hcurBnd i ctx, hcbEq, hclEq]
        rfl⟩
  · dsimp only [Blocks.get_here]
    refine hinv.elim fun hdrL hinv => hinv.elim fun stL hi => ?_
    refine wp_jnz_ugt (fun hePosL => ?_) fun heLe0 => ?_
    · refine wp_call_jnz0 hStep ?_; dsimp only [vals, Arg.val]
      refine ⟨hdrL, stL, R, hi.1, hi.2.1, hi.2.2.1, hePosL, hi.2.2.2.2.2.2.2.1,
        hi.2.2.2.2.2.2.2.2.1, fun r hdrL2 stL2 memL2 hmL2 hstepPost =>
          ⟨fun _ => hQ 0#64 hdrL2 stL2 memL2 hmL2 (fun h => absurd rfl h), fun hrNe => ?_⟩⟩
      refine kit_wp_step_lshr1_i64 ?_
      have ps := hstepPost hrNe
      have hshr : (p.1 >>> 1).toNat = p.1.toNat / 2 := by
        rw [BitVec.toNat_ushiftRight]; exact Nat.shiftRight_eq_div_pow p.1.toNat 1
      refine ih (p.1 >>> 1, ()) memL2 (hshr ▸ Nat.div_lt_self hePosL (by decide))
        ⟨hdrL2, stL2, hmL2, ps.1, ps.2.1, K.extends_trans hi.2.2.2.1 ps.2.2.1,
          ps.2.2.2.1.trans hi.2.2.2.2.1, ps.2.2.2.2.1.trans hi.2.2.2.2.2.1,
          fun s hs =>
            have hsL : s < (hdrL.getD 2 0#64).toNat := hi.2.2.2.2.1 ▸ hs
            ⟨(ps.2.2.2.2.2.1 s hsL).1.trans (hi.2.2.2.2.2.2.1 s hs).1,
             (ps.2.2.2.2.2.1 s hsL).2.1.trans (hi.2.2.2.2.2.2.1 s hs).2.1,
             (ps.2.2.2.2.2.1 s hsL).2.2.trans (hi.2.2.2.2.2.2.1 s hs).2.2⟩,
          ps.2.2.2.2.2.2.1, ps.2.2.2.2.2.2.2.1,
          fun i ctx => by rw [hshr, ps.2.2.2.2.2.2.2.2 i ctx, hi.2.2.2.2.2.2.2.2.2 i ctx]⟩
    · have he0 : p.1.toNat = 0 := Nat.eq_zero_of_le_zero heLe0
      have hden0 : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
          K.sliceDen i ctx stL (hdrL.getD 10 0#64).toNat (hdrL.getD 11 0#64).toNat =
            (K.stkDen i ctx hdr st0 ((hdr.getD 2 0#64).toNat - 1)) ^ exp.toNat :=
        fun i ctx => by
          have hd := hi.2.2.2.2.2.2.2.2.2 i ctx
          rw [he0, Semiring.pow_zero, Semiring.mul_one] at hd; exact hd
      have hspL := K.splitHdr hi.1
      refine hspL.2.2.elim fun RhL hspLR => ?_
      have hhLL := hspL.1
      have hsp1L : 1 ≤ sp.toNat := hspEq.symm ▸ hsp1
      have hspLeL : sp.toNat ≤ 64 := hspEq.symm ▸ hs0.1
      have hle1 := nat_sub_le_of_le (k := 1) hspLeL
      refine wp_copy_imm_to_sub 64 1 10 (by decide) (by decide) hsp1L hspLeL
        (hdr2048_lt hhLL (by decide)) (hdr_add_le_lt hhLL (by decide) hle1) rfl hspLR.1
        fun m1 hm1 => ?_
      refine wp_copy_imm_to_sub 128 1 11 (by decide) (by decide) hsp1L hspLeL
        (set_lt (hdr2048_lt hhLL (by decide))) (set_lt (hdr_add_le_lt hhLL (by decide) hle1))
        (bv64_getD_set_ne _ _ _ _ (add_ne_of_lt (by decide))) hm1 fun m2 hm2 => ?_
      refine wp_add_sub_mul_add (wp_store_array64
        (addr_slot_sub work 192 1 sp (by decide) (by decide) hsp1L hspLeL)
        (set_lt (set_lt (hdr_add_le_lt hhLL (by decide) hle1))) hm2 fun mF hmF => ?_)
      rw [hspEq] at hmF
      have hpost := K.op_pow_finish hhLL hm0 hspL.2.1 hwf hideal hi.2.1 hi.2.2.1 hi.2.2.2.1
        hsp1 hi.2.2.2.2.1 hi.2.2.2.2.2.1 hi.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.1
        (Or.inr ⟨haidEq, hexpPos⟩) hden0 rfl
      exact hQ 1#64 _ stL mF (hspLR.2 _ mF (len_set (len_set (len_set hhLL))) hmF) fun _ => hpost

/-! ## 3c. Shared `check_words` Mode 0 / Mode 1 / Mode 2 WP Proofs on `CrpRpnKit` -/

private theorem mode_sep_rejoin {W P Rt C R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ P ⋆ (Rt ⋆ C ⋆ R)) m) : (W ⋆ (Rt ⋆ (P ⋆ C ⋆ R))) m := by
  rw [sep_assoc, sep_assoc, sep_comm_l P Rt] at h; rw [sep_assoc P C R]; exact h

private theorem mode_sep_rejoin_c {W C Rt P R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ C ⋆ (Rt ⋆ P ⋆ R)) m) : (W ⋆ (Rt ⋆ (P ⋆ C ⋆ R))) m := by
  rw [sep_assoc, sep_assoc, sep_comm_l C Rt, sep_comm_l C P] at h; rw [sep_assoc P C R]; exact h

private theorem mode_sep_out {W P C R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ (P ⋆ C ⋆ R)) m) : (P ⋆ C ⋆ W ⋆ R) m := by
  rw [sep_assoc P C R, sep_comm_l W P, sep_comm_l W C] at h
  rw [sep_assoc (P ⋆ C) W R, sep_assoc P C (W ⋆ R)]; exact h

private theorem mode_sep_cert {W P Rt C R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ P ⋆ (Rt ⋆ C ⋆ R)) m) : (W ⋆ C ⋆ (Rt ⋆ P ⋆ R)) m := by
  rw [sep_assoc, sep_assoc, sep_comm_l P Rt, sep_comm_l P C, sep_comm_l Rt C] at h
  rw [sep_assoc, sep_assoc]; exact h

private theorem mode_ret0 (K : CrpRpnKit) {ProbValid : Prop} {work unit prob cert : BitVec 64}
    {ps cs hdr : List (BitVec 64)} {wlen : Nat} {st : K.St}
    {Rtail R : Mem 64 → Prop} {m : Mem 64} {Q : Tup Val [i64] → Mem 64 → Prop}
    (hm : (K.WorkMem work unit.toNat hdr st ⋆ array64 prob ps ⋆
      (Rtail ⋆ array64 cert cs ⋆ R)) m)
    (hRejoin : ∀ (hdr' : List (BitVec 64)) (st' : K.St) (Ro : Mem 64 → Prop) (m' : Mem 64),
      (K.WorkMem work unit.toNat hdr' st' ⋆ (Rtail ⋆ Ro)) m' →
      ∃ ws' : List (BitVec 64), ws'.length = wlen ∧ (array64 work ws' ⋆ Ro) m')
    (hQ : ∀ (r : BitVec 64) (ws' : List (BitVec 64)) (mem' : Mem 64),
      ws'.length = wlen →
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆ R) mem' →
      (r = 1#64 → ProbValid) → Q (r, ()) mem') :
    Q (0#64, ()) m :=
  (hRejoin hdr st (array64 prob ps ⋆ array64 cert cs ⋆ R) m (mode_sep_rejoin hm)).elim
    fun ws' hws' => hQ 0#64 ws' m hws'.1 (mode_sep_out hws'.2) (fun h => absurd h (by decide))

public theorem check_words_mode0_wp (K : CrpRpnKit) (ProbValid : Prop)
    (diffSym : Sym) (Γ : Env) (hDiff : Γ.Has diffSym K.evalDiffSpec)
    (prob pwords cert work unit : BitVec 64)
    (ps cs : List (BitVec 64)) (wlen : Nat) (hdr0 : List (BitVec 64)) (st0 : K.St)
    (Rtail R : Mem 64 → Prop) (m1 : Mem 64) (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (hpsL : ps.length = pwords.toNat) (hps58 : ps.length < 2 ^ 58)
    (hsp0 : hdr0.getD 2 0#64 = 0#64)
    (hwf0 : K.StateWf unit.toNat hdr0 st0) (hideal0 : K.IdealSound hdr0 st0)
    (hwm0 : (K.WorkMem work unit.toNat hdr0 st0 ⋆ array64 prob ps ⋆
      (Rtail ⋆ array64 cert cs ⋆ R)) m1)
    (hRejoin : ∀ (hdr' : List (BitVec 64)) (st' : K.St) (Ro : Mem 64 → Prop) (m' : Mem 64),
      (K.WorkMem work unit.toNat hdr' st' ⋆ (Rtail ⋆ Ro)) m' →
      ∃ ws' : List (BitVec 64), ws'.length = wlen ∧ (array64 work ws' ⋆ Ro) m')
    (hValid : (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      denoteHeadExprK ctx (probBody (wordStream ps)) =
        denoteHeadExprK ctx (skipOneExprK (probBody (wordStream ps)))) → ProbValid)
    (hQ : ∀ (r : BitVec 64) (ws' : List (BitVec 64)) (mem' : Mem 64),
      ws'.length = wlen →
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆ R) mem' →
      (r = 1#64 → ProbValid) → Q (r, ()) mem') :
    wp Γ Q X (checkWordsMode0Expr diffSym prob pwords work unit) m1 := by
  dsimp only [checkWordsMode0Expr, op1, op2]
  refine wp_call_jnz0 hDiff ?_; dsimp only [vals, Arg.val]
  refine ⟨hdr0, st0, ps, Rtail ⋆ array64 cert cs ⋆ R, hwm0, hpsL, hps58, hsp0, hwf0, hideal0,
    fun rD hdr1 st1 m2 hm2 hdiffP =>
      ⟨fun _ => K.mode_ret0 hm2 hRejoin hQ, fun hrDNe => ?_⟩⟩
  have hdiffDen := (hdiffP hrDNe).2.2.2.2
  have hsp1 := K.splitHdr (sep2_1 hm2)
  refine hsp1.2.2.elim fun R1 hsp1R => ?_
  refine wp_load_imm_hdr 128 (hdr2048_lt hsp1.1 (by decide)) rfl hsp1R.1 ?_
  refine wp_jnz_eq (fun hlen0 => ?_) fun _ => K.mode_ret0 hm2 hRejoin hQ
  refine (hRejoin hdr1 st1 (array64 prob ps ⋆ array64 cert cs ⋆ R) m2
    (mode_sep_rejoin hm2)).elim fun ws' hws' => ?_
  refine hQ 1#64 ws' m2 hws'.1 (mode_sep_out hws'.2) fun _ => hValid fun i ctx => ?_
  have hd := hdiffDen i ctx
  have hz : K.stkDen i ctx hdr1 st1 0 = 0 := by
    have h0 : hdr1.getD 128 0#64 = 0#64 := hlen0
    show K.sliceDen i ctx st1 _ (hdr1.getD 128 0#64).toNat = 0
    rw [h0]; exact K.sliceDen_zero i ctx st1 _
  rw [hz, show BitVec.toNat (2 : BitVec 64) = 2 from rfl, ← probBody_wordStream] at hd
  exact crp_eq_of_sub_eq_zero hd.symm

public theorem check_words_mode1_wp (K : CrpRpnKit) (ProbValid : Prop)
    (hypsSym diffSym certEqSym : Sym) (Γ : Env)
    (hHyps : Γ.Has hypsSym K.loadHypsSpec)
    (hDiff : Γ.Has diffSym K.evalDiffSpec)
    (hCertEq : Γ.Has certEqSym K.checkCertEqSpec)
    (prob pwords cert cwords work unit m : BitVec 64)
    (ps cs : List (BitVec 64)) (wlen : Nat) (hdr0 : List (BitVec 64)) (st0 : K.St)
    (Rtail R : Mem 64 → Prop) (m1 : Mem 64) (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (hpsL : ps.length = pwords.toNat) (hps58 : ps.length < 2 ^ 58) (hp2 : 2 ≤ ps.length)
    (hcsL : cs.length = cwords.toNat) (hcs58 : cs.length < 2 ^ 58)
    (hm256 : m.toNat ≤ 256)
    (hsp0 : hdr0.getD 2 0#64 = 0#64) (hnh0 : hdr0.getD 3 0#64 = 0#64)
    (hns0 : hdr0.getD 4 0#64 = 0#64)
    (hwf0 : K.StateWf unit.toNat hdr0 st0) (hideal0 : K.IdealSound hdr0 st0)
    (hwm0 : (K.WorkMem work unit.toNat hdr0 st0 ⋆ array64 prob ps ⋆
      (Rtail ⋆ array64 cert cs ⋆ R)) m1)
    (hRejoin : ∀ (hdr' : List (BitVec 64)) (st' : K.St) (Ro : Mem 64 → Prop) (m' : Mem 64),
      (K.WorkMem work unit.toNat hdr' st' ⋆ (Rtail ⋆ Ro)) m' →
      ∃ ws' : List (BitVec 64), ws'.length = wlen ∧ (array64 work ws' ⋆ Ro) m')
    (hValid : (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      denoteHypsK ctx m.toNat (wordStream ps) →
      denoteHeadExprK ctx (skipExprsK m.toNat (probBody (wordStream ps))) =
        denoteHeadExprK ctx (skipOneExprK (skipExprsK m.toNat (probBody (wordStream ps))))) →
      ProbValid)
    (hQ : ∀ (r : BitVec 64) (ws' : List (BitVec 64)) (mem' : Mem 64),
      ws'.length = wlen →
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆ R) mem' →
      (r = 1#64 → ProbValid) → Q (r, ()) mem') :
    wp Γ Q X (checkWordsMode1Expr hypsSym diffSym certEqSym prob pwords cert cwords work unit m)
      m1 := by
  dsimp only [checkWordsMode1Expr, op1, op2]
  refine wp_call_jnz0 hHyps ?_; dsimp only [vals, Arg.val]
  refine ⟨hdr0, st0, ps, Rtail ⋆ array64 cert cs ⋆ R, hwm0, hpsL, hps58, hp2, hm256,
    hsp0, hnh0, hns0, hwf0, hideal0, fun pos0 hdrH stH mH hmH hhypsP =>
      ⟨fun _ => K.mode_ret0 hmH hRejoin hQ, fun hposNe => ?_⟩⟩
  have ph := hhypsP hposNe
  have hmH_wf : K.MemWf unit.toNat stH := (K.splitHdr (sep2_1 hmH)).2.1
  refine wp_call_jnz0 hDiff ?_; dsimp only [vals, Arg.val]
  refine ⟨hdrH, stH, ps, Rtail ⋆ array64 cert cs ⋆ R, hmH, hpsL, hps58, ph.2.2.2.1, ph.2.1,
    ph.2.2.1, fun rD hdr1 st1 m2 hm2 hdiffP =>
      ⟨fun _ => K.mode_ret0 hm2 hRejoin hQ, fun hrDNe => ?_⟩⟩
  have pd := hdiffP hrDNe
  have hm1_wf : K.MemWf unit.toNat st1 := (K.splitHdr (sep2_1 hm2)).2.1
  refine kit_call_step_ret hCertEq (cert, cwords, work, unit, ())
    ⟨hdr1, st1, cs, Rtail ⋆ array64 prob ps ⋆ R, mode_sep_cert hm2, hcsL, hcs58, pd.2.2.2.1,
     pd.1, pd.2.1, fun rC hdr2 st2 m3 hm3 hcertP => ?_⟩
  refine (hRejoin hdr2 st2 (array64 prob ps ⋆ array64 cert cs ⋆ R) m3
    (mode_sep_rejoin_c hm3)).elim fun ws' hws' => ?_
  refine hQ rC ws' m3 hws'.1 (mode_sep_out hws'.2) fun hrC => hValid fun i ctx hhypsIn => ?_
  have hnh1 := (K.extends_ttop_nh pd.2.2.1).2.1
  have hhyps1 : ∀ h < (hdr1.getD 3 0#64).toNat, K.hypDen i ctx hdr1 st1 h = 0 := fun h hh => by
    rw [hnh1, ph.2.2.2.2.1] at hh
    rw [K.extends_hypDen ph.2.1 hmH_wf hm1_wf pd.2.2.1 pd.1 (ph.2.2.2.2.1 ▸ hh) i ctx]
    exact ph.2.2.2.2.2.2 i ctx hhypsIn h hh
  have hd := pd.2.2.2.2 i ctx
  rw [hcertP hrC i ctx hhyps1, ← ph.2.2.2.2.2.1] at hd
  exact crp_eq_of_sub_eq_zero hd.symm

public theorem check_words_mode2_wp (K : CrpRpnKit) (ProbValid : Prop)
    (UnsatGoal : List (BitVec 64) → K.St → Prop)
    (hypsSym certUnsatSym : Sym) (Γ : Env)
    (hHyps : Γ.Has hypsSym K.loadHypsSpec)
    (hCertUnsat : Γ.Has certUnsatSym (K.checkCertUnsatSpec UnsatGoal))
    (prob pwords cert cwords work unit nExprs : BitVec 64)
    (ps cs : List (BitVec 64)) (wlen : Nat) (hdr0 : List (BitVec 64)) (st0 : K.St)
    (Rtail R : Mem 64 → Prop) (m1 : Mem 64) (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (hpsL : ps.length = pwords.toNat) (hps58 : ps.length < 2 ^ 58) (hp2 : 2 ≤ ps.length)
    (hcsL : cs.length = cwords.toNat) (hcs58 : cs.length < 2 ^ 58)
    (hm256 : nExprs.toNat ≤ 256)
    (hsp0 : hdr0.getD 2 0#64 = 0#64) (hnh0 : hdr0.getD 3 0#64 = 0#64)
    (hns0 : hdr0.getD 4 0#64 = 0#64)
    (hwf0 : K.StateWf unit.toNat hdr0 st0) (hideal0 : K.IdealSound hdr0 st0)
    (hwm0 : (K.WorkMem work unit.toNat hdr0 st0 ⋆ array64 prob ps ⋆
      (Rtail ⋆ array64 cert cs ⋆ R)) m1)
    (hRejoin : ∀ (hdr' : List (BitVec 64)) (st' : K.St) (Ro : Mem 64 → Prop) (m' : Mem 64),
      (K.WorkMem work unit.toNat hdr' st' ⋆ (Rtail ⋆ Ro)) m' →
      ∃ ws' : List (BitVec 64), ws'.length = wlen ∧ (array64 work ws' ⋆ Ro) m')
    (hValid : ∀ (hdrH : List (BitVec 64)) (stH : K.St),
      hdrH.getD 3 0#64 = nExprs →
      (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
        denoteHypsK ctx nExprs.toNat (wordStream ps) →
        ∀ h < nExprs.toNat, K.hypDen i ctx hdrH stH h = 0) →
      UnsatGoal hdrH stH → ProbValid)
    (hQ : ∀ (r : BitVec 64) (ws' : List (BitVec 64)) (mem' : Mem 64),
      ws'.length = wlen →
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆ R) mem' →
      (r = 1#64 → ProbValid) → Q (r, ()) mem') :
    wp Γ Q X (checkWordsMode2Expr hypsSym certUnsatSym prob pwords cert cwords work unit nExprs)
      m1 := by
  dsimp only [checkWordsMode2Expr, op1, op2]
  refine wp_call_jnz0 hHyps ?_; dsimp only [vals, Arg.val]
  refine ⟨hdr0, st0, ps, Rtail ⋆ array64 cert cs ⋆ R, hwm0, hpsL, hps58, hp2, hm256,
    hsp0, hnh0, hns0, hwf0, hideal0, fun pos0 hdrH stH mH hmH hhypsP =>
      ⟨fun _ => K.mode_ret0 hmH hRejoin hQ, fun hposNe => ?_⟩⟩
  have ph := hhypsP hposNe
  refine kit_call_step_ret hCertUnsat (cert, cwords, work, unit, ())
    ⟨hdrH, stH, cs, Rtail ⋆ array64 prob ps ⋆ R, mode_sep_cert hmH, hcsL, hcs58, ph.2.2.2.1,
     ph.2.1, ph.2.2.1, fun rC hdr1 st1 m2 hm2 hunsatP => ?_⟩
  refine (hRejoin hdr1 st1 (array64 prob ps ⋆ array64 cert cs ⋆ R) m2
    (mode_sep_rejoin_c hm2)).elim fun ws' hws' => ?_
  exact hQ rC ws' m2 hws'.1 (mode_sep_out hws'.2) fun hrC =>
    hValid hdrH stH ph.2.2.2.2.1 ph.2.2.2.2.2.2 (hunsatP hrC)

end CrpRpnKit

/-! ## 4. Profile A (`BitVec 64`) `opNeg` / `opPow` Environment Adapters -/

public section

theorem bv64_has_opNeg {Γ : Env} (hNeg : Γ.Has "crp_bv64_op_neg" bv64OpNegSpec) :
    Γ.Has "crp_bv64_op_neg" bv64RpnKit.opNegSpec := fun xs m Q X h =>
  h.elim fun hdr h => h.elim fun st h => h.elim fun R h =>
  hNeg xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    R, h.1, h.2.1, (bv64RpnKit_ideal_iff hdr st).mp h.2.2.1,
    fun r hdr' tm' tc' m' hm' hpost =>
      h.2.2.2 r hdr' ⟨st.pool, tm', tc', st.tmpMon, st.tmpCoef, st.ix, st.ix2⟩ m' hm' fun hr =>
        let p := hpost hr
        ⟨p.1, p.2.1, (bv64RpnKit_ideal_iff _ _).mpr p.2.2.1, p.2.2.2.1, p.2.2.2.2.1,
          p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, fun _ ctx => p.2.2.2.2.2.2.2 ctx⟩⟩

theorem bv64_has_powStep {Γ : Env} (hStep : Γ.Has "crp_bv64_pow_step" bv64PowStepSpec) :
    Γ.Has "crp_bv64_pow_step" bv64RpnKit.powStepSpec := fun xs m Q X h =>
  h.elim fun hdr h => h.elim fun st h => h.elim fun R h =>
  hStep xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    R, h.1, h.2.1, (bv64RpnKit_ideal_iff hdr st).mp h.2.2.1,
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hpost =>
      h.2.2.2.2.2.2 r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hr =>
        let p := hpost hr
        ⟨p.1, (bv64RpnKit_ideal_iff _ _).mpr p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1,
          p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, fun _ ctx => p.2.2.2.2.2.2.2.2 ctx⟩⟩

theorem bv64_has_opPow {Γ : Env} (hPow : Γ.Has "crp_bv64_op_pow" bv64OpPowSpec) :
    Γ.Has "crp_bv64_op_pow" bv64RpnKit.opPowSpec := fun xs m Q X h =>
  h.elim fun hdr h => h.elim fun st h => h.elim fun R h =>
  hPow xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    R, h.1, h.2.1, (bv64RpnKit_ideal_iff hdr st).mp h.2.2.1,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hpost =>
      h.2.2.2 r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hr =>
        let p := hpost hr
        ⟨p.1, p.2.1, (bv64RpnKit_ideal_iff _ _).mpr p.2.2.1, p.2.2.2.1, p.2.2.2.2.1,
          p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, fun _ ctx => p.2.2.2.2.2.2.2 ctx⟩⟩

theorem bv64_has_loadHyps {Γ : Env} (h : Γ.Has "crp_bv64_load_hyps" bv64LoadHypsSpec) :
    Γ.Has "crp_bv64_load_hyps" bv64RpnKit.loadHypsSpec := fun xs mem Q X q =>
  q.elim fun hdr q => q.elim fun st q => q.elim fun ps q => q.elim fun R q =>
  h xs mem Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2, ps, R,
    q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1,
    q.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.1,
    (bv64RpnKit_ideal_iff hdr st).mp q.2.2.2.2.2.2.2.2.2.1,
    fun pos hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hp =>
      q.2.2.2.2.2.2.2.2.2.2 pos hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hpos =>
        let p := hp hpos
        ⟨p.1, p.2.1, (bv64RpnKit_ideal_iff _ _).mpr p.2.2.1, p.2.2.2.1, p.2.2.2.2.1,
          p.2.2.2.2.2.1, fun _ ctx => p.2.2.2.2.2.2 ctx⟩⟩

theorem bv64_has_evalDiff {Γ : Env} (h : Γ.Has "crp_bv64_eval_diff" bv64EvalDiffSpec) :
    Γ.Has "crp_bv64_eval_diff" bv64RpnKit.evalDiffSpec := fun xs mem Q X q =>
  q.elim fun hdr q => q.elim fun st q => q.elim fun ps q => q.elim fun R q =>
  h xs mem Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2, ps, R,
    q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, (bv64RpnKit_ideal_iff hdr st).mp q.2.2.2.2.2.1,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hp =>
      q.2.2.2.2.2.2 r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hr =>
        let p := hp hr
        ⟨p.1, (bv64RpnKit_ideal_iff _ _).mpr p.2.1, p.2.2.1, p.2.2.2.1,
          fun _ ctx => p.2.2.2.2 ctx⟩⟩

theorem bv64_has_checkCertEq {Γ : Env} (h : Γ.Has "crp_bv64_check_cert_eq" bv64CheckCertEqSpec) :
    Γ.Has "crp_bv64_check_cert_eq" bv64RpnKit.checkCertEqSpec := fun xs mem Q X q =>
  q.elim fun hdr q => q.elim fun st q => q.elim fun cs q => q.elim fun R q =>
  h xs mem Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2, cs, R,
    q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, (bv64RpnKit_ideal_iff hdr st).mp q.2.2.2.2.2.1,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hp =>
      q.2.2.2.2.2.2 r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hr _ ctx =>
        hp hr ctx⟩

theorem bv64_has_checkCertUnsat {Γ : Env}
    (h : Γ.Has "crp_bv64_check_cert_unsat" bv64CheckCertUnsatSpec) :
    Γ.Has "crp_bv64_check_cert_unsat"
      (bv64RpnKit.checkCertUnsatSpec fun hdr st =>
        ∀ ctx : Context (BitVec 64),
          (∀ j < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr st.pool st.tmon st.tcoef j = 0#64) →
          False) := fun xs mem Q X q =>
  q.elim fun hdr q => q.elim fun st q => q.elim fun cs q => q.elim fun R q =>
  h xs mem Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2, cs, R,
    q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, (bv64RpnKit_ideal_iff hdr st).mp q.2.2.2.2.2.1,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hp =>
      q.2.2.2.2.2.2 r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' hp⟩

end

end LeanQbe.T.Examples.GrindCheckers.CommRing
