/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnProofKit
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas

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

private theorem rpnStepK_op26_ring {α : Type} [CommRing α] (ctx : Context α) (w : BitVec 64)
    (stk : List α) :
    let op := (w &&& 255#64).toNat
    let arg := (w >>> 8#64).toNat
    (op = 2 → ∀ b a t, stk = b :: a :: t → rpnStepK ctx w.toNat stk = (a + b) :: t) ∧
    (op = 3 → ∀ b a t, stk = b :: a :: t → rpnStepK ctx w.toNat stk = (a - b) :: t) ∧
    (op = 4 → ∀ a t, stk = a :: t → rpnStepK ctx w.toNat stk = (-a) :: t) ∧
    (op = 5 → ∀ b a t, stk = b :: a :: t → rpnStepK ctx w.toNat stk = (a * b) :: t) ∧
    (op = 6 → ∀ a t, stk = a :: t → rpnStepK ctx w.toNat stk = (a ^ arg) :: t) := by
  have hland : (w &&& 255#64).toNat = Nat.land w.toNat 255 := by rw [BitVec.toNat_and]; rfl
  have hushr : (w >>> 8#64).toNat = Nat.shiftRight w.toNat 8 := by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]; rfl
  exact ⟨fun h b a t hs => by subst hs; unfold rpnStepK; rw [← hland, h]; rfl,
    fun h b a t hs => by subst hs; unfold rpnStepK; rw [← hland, h]; rfl,
    fun h a t hs => by subst hs; unfold rpnStepK; rw [← hland, h]; rfl,
    fun h b a t hs => by subst hs; unfold rpnStepK; rw [← hland, h]; rfl,
    fun h a t hs => by subst hs; unfold rpnStepK; rw [← hland, h, ← hushr]; rfl⟩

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
  unfold stkDen; rw [hb, hl]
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
  unfold stepDen; rw [hbt, hlt]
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
    rw [K.extends_stkDen hwf hm0 hm1 hext hwf' (by omega) htop.1 htop.2 i ctx,
      K.stkList_ext hwf hm0 hm1 hext hwf' i ctx k (by omega)
        (fun s hs => hstk s (Nat.lt_succ_of_lt hs))]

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
  have hsp1 : (hdr'.getD 2 0#64).toNat = ((hdr.getD 2 0#64).toNat - 2) + 1 := by omega
  have hstk0 : K.stkList i ctx hdr st (hdr.getD 2 0#64).toNat =
      K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 1) ::
      K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 2) ::
      K.stkList i ctx hdr st ((hdr.getD 2 0#64).toNat - 2) := by
    conv => lhs; rw [show (hdr.getD 2 0#64).toNat = ((hdr.getD 2 0#64).toNat - 2) + 2 by omega]
    dsimp only [stkList]
    rw [show (hdr.getD 2 0#64).toNat - 2 + 1 = (hdr.getD 2 0#64).toNat - 1 by omega]
  have htl := K.stkList_ext hwf hm0 hm1 hext' hwf' i ctx
    ((hdr.getD 2 0#64).toNat - 2) (by omega) (fun s hs => ⟨(hstk' s hs).1, (hstk' s hs).2.1⟩)
  rcases hop with ⟨rfl, hop2⟩ | ⟨rfl, hop3⟩
  · rw [hsp1, (rpnStepK_op26_ring ctx w _).1 hop2 _ _ _ hstk0]
    dsimp only [stkList]; rw [htl]; congr 1; simpa using htop i ctx
  · rw [hsp1, (rpnStepK_op26_ring ctx w _).2.1 hop3 _ _ _ hstk0]
    dsimp only [stkList]; rw [htl]; congr 1; simpa using htop i ctx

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
  have hspEq : (hdr.getD 2 0#64).toNat = ((hdr.getD 2 0#64).toNat - 1) + 1 := by omega
  have hstk0 : K.stkList i ctx hdr st (hdr.getD 2 0#64).toNat =
      K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 1) ::
      K.stkList i ctx hdr st ((hdr.getD 2 0#64).toNat - 1) := by
    conv => lhs; rw [hspEq]; dsimp only [stkList]
  have htl := K.stkList_ext hwf hm0 hm1 hext' hwf' i ctx
    ((hdr.getD 2 0#64).toNat - 1) (by omega) (fun s hs => ⟨(hstk' s hs).1, (hstk' s hs).2.1⟩)
  rcases hop with ⟨hop4, htop⟩ | ⟨hop6, htop⟩
  · rw [hsp', (rpnStepK_op26_ring ctx w _).2.2.1 hop4 _ _ hstk0]
    conv => lhs; rw [hspEq]; dsimp only [stkList]; rw [htop i ctx, htl]
  · rw [hsp', (rpnStepK_op26_ring ctx w _).2.2.2.2 hop6 _ _ hstk0]
    conv => lhs; rw [hspEq]; dsimp only [stkList]; rw [htop i ctx, htl]

private theorem eval_op5_post (K : CrpRpnKit) {unit : Nat}
    {hdr hdr1 hdr' : List (BitVec 64)} {st st1 : K.St} {aid bid : BitVec 64}
    (hh1L : hdr1.length = 2048) (hm0 : K.MemWf unit st) (hm1 : K.MemWf unit st1)
    (hwf : K.StateWf unit hdr st) (hideal : K.IdealSound hdr st)
    (hwf1 : K.StateWf unit hdr1 st1) (hideal1 : K.IdealSound hdr1 st1)
    (hext1 : K.Extends hdr st hdr1 st1)
    (hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat)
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
        (K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 2) *
          K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 1)) ::
          K.stkList i ctx hdr st ((hdr.getD 2 0#64).toNat - 2)) := by
  obtain ⟨hspLe, _, _, hstkWf0, _, _⟩ := K.stateWf_stacks hwf
  obtain ⟨_, hnh1, hns1, hstkWf1, hhypWf1, hstpWf1⟩ := K.stateWf_stacks hwf1
  let sp2 := (hdr.getD 2 0#64).toNat - 2
  have hspSub : (hdr.getD 2 0#64 - 1#64).toNat = sp2 + 1 := by
    rw [bv64_sub_ofNat_toNat _ 1 (by omega)]; dsimp only [sp2]; omega
  obtain ⟨⟨hg0, hg3, hg4, hgHyp, hgStp⟩, hg1, hg7, hg2, hgB, hgL, hgI, hgStk⟩ :=
    hdr_set4_op5_slots (hdr1 := hdr1) (sp2 := sp2) (v2 := hdr.getD 2 0#64 - 1#64)
      (v3 := hdr1.getD 5 0#64) (v4 := hdr1.getD 6 0#64) (v5 := aid ||| bid) hh1L (by omega)
  rw [← hhdr'] at hg0 hg3 hg4 hgHyp hgStp hg1 hg7 hg2 hgB hgL hgI hgStk
  have ha01 : aid = 0#64 ∨ aid = 1#64 := haid ▸ (hstkWf0 sp2 (by omega)).2
  have hb01 : bid = 0#64 ∨ bid = 1#64 :=
    hbid ▸ (hstkWf0 ((hdr.getD 2 0#64).toNat - 1) (by omega)).2
  have hbor := bv64_bor_ideal_eq1 ha01 hb01
  have hwf' : K.StateWf unit hdr' st1 :=
    K.stateWf_of_hdr_core hwf1 hg0 hg1 hg7
      ⟨by rw [hg2, hspSub]; omega, by rw [hg3]; exact hnh1, by rw [hg4]; exact hns1,
       fun s hs => by
         rw [hg2, hspSub] at hs; rw [hg1]
         by_cases hlt : s < sp2
         · obtain ⟨a, b, c⟩ := hgStk s hlt; rw [a, b, c]
           exact hstkWf1 s (by rw [hspEq1]; omega)
         · have hse : s = sp2 := by omega
           subst hse; rw [hgB, hgL, hgI]; exact ⟨h56, hbor.1⟩,
       fun h hh => by
         rw [hg3] at hh; obtain ⟨a, b⟩ := hgHyp h; rw [a, b, hg1]; exact hhypWf1 h hh,
       fun t ht => by
         rw [hg4] at ht; obtain ⟨a, b⟩ := hgStp t; rw [a, b, hg1]; exact hstpWf1 t ht⟩
  have hext1' : K.Extends hdr1 st1 hdr' st1 :=
    K.extends_step_grow hg0 hg1 hg3 hg7 (by rw [hg4]; exact Nat.le_refl _)
      (fun h _ => hgHyp h) (fun t _ => hgStp t)
  have hext := K.extends_trans hext1 hext1'
  have hideal' : K.IdealSound hdr' st1 := fun i ctx hhyps => by
    have hhyps1 : ∀ h < (hdr1.getD 3 0#64).toNat, K.hypDen i ctx hdr1 st1 h = 0 := fun h hh => by
      rw [← K.extends_hypDen hwf1 hm1 hm1 hext1' hwf' hh i ctx]
      exact hhyps h (by rw [hg3]; exact hh)
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat, K.hypDen i ctx hdr st h = 0 := fun h hh => by
      rw [← K.extends_hypDen hwf hm0 hm1 hext1 hwf1 hh i ctx]
      exact hhyps1 h (by rw [(K.extends_ttop_nh hext1).2.1]; exact hh)
    have hb1 := hideal1 i ctx hhyps1
    have hb0 := hideal i ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2, hspSub] at hs
      by_cases hlt : s < sp2
      · obtain ⟨a, b, c⟩ := hgStk s hlt; rw [c] at hid
        rw [K.extends_stkDen hwf1 hm1 hm1 hext1' hwf' (by rw [hspEq1]; omega) a b i ctx]
        exact hb1.1 s (by rw [hspEq1]; omega) hid
      · have hse : s = sp2 := by omega
        subst hse; rw [hgI] at hid; unfold stkDen; rw [hgB, hgL, hden i ctx]
        rcases hbor.2.mp hid with h1 | h2
        · rw [hb0.1 sp2 (by omega) (haid ▸ h1), Semiring.zero_mul]
        · rw [hb0.1 ((hdr.getD 2 0#64).toNat - 1) (by omega) (hbid ▸ h2), Semiring.mul_zero]
    · rw [hg4] at ht
      rw [K.extends_stepDen hwf1 hm1 hm1 hext1' hwf' ht (hgStp t).1 (hgStp t).2 i ctx]
      exact hb1.2 t ht
  refine ⟨hwf', hideal', hext, hg4.trans hnsEq1, fun i ctx => ?_⟩
  rw [hg2, hspSub]; dsimp only [stkList]; congr 1
  · unfold stkDen; rw [hgB, hgL]; exact hden i ctx
  · exact K.stkList_ext hwf hm0 hm1 hext hwf' i ctx sp2 (by omega)
      fun s hs => ⟨(hgStk s hs).1.trans (hstk1 s (by omega)).1,
        (hgStk s hs).2.1.trans (hstk1 s (by omega)).2.1⟩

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
  have hsp1 : (hdr.getD 2 0#64 + 1#64).toNat = sp + 1 := bv64_add1_toNat _ (by omega)
  have hfull : pk4 = (((((hdr.set 0 (hdr.getD 0 0#64)).set 1 (hdr.getD 1 0#64)).set
      (64 + sp) b).set (128 + sp) l).set (192 + sp) 1#64).set 2 (hdr.getD 2 0#64 + 1#64) := by
    rw [hdr_set_noop hdr 0 (by omega), hdr_set_noop hdr 1 (by omega), hpk4]
  obtain ⟨hg0, hg1, hg2, hg3, hg4, hgB, hgL, hgI, hgStk, hgHyp, hgStp⟩ :=
    hdr_set6_push_slots (hdr := hdr) (sp := sp) (v0 := hdr.getD 0 0#64)
      (v1 := hdr.getD 1 0#64) (v2 := b) (v3 := l) (v4 := 1#64)
      (v5 := hdr.getD 2 0#64 + 1#64) hhL hspLt
  rw [← hfull] at hg0 hg1 hg2 hg3 hg4 hgB hgL hgI hgStk hgHyp hgStp
  have hg7 : pk4.getD 7 0#64 = hdr.getD 7 0#64 := by
    rw [hpk4]; repeat rw [bv64_getD_set_ne _ _ _ _ (by omega)]
  obtain ⟨_, hnh, hns, hstkWf, hhypWf, hstpWf⟩ := K.stateWf_stacks hwf
  have hwf' : K.StateWf unit pk4 st :=
    K.stateWf_of_hdr_core hwf hg0 hg1 hg7
      ⟨by rw [hg2, hsp1]; omega, by rw [hg3]; exact hnh, by rw [hg4]; exact hns,
       fun s hs => by
         rw [hg2, hsp1] at hs; rw [hg1]
         by_cases hlt : s < sp
         · obtain ⟨a, b', c⟩ := hgStk s hlt; rw [a, b', c]; exact hstkWf s hlt
         · have hse : s = sp := by omega
           subst hse; rw [hgB, hgL, hgI]; exact ⟨hbnd, Or.inr rfl⟩,
       fun h hh => by
         rw [hg3] at hh; obtain ⟨a, b'⟩ := hgHyp h; rw [a, b', hg1]; exact hhypWf h hh,
       fun t ht => by
         rw [hg4] at ht; obtain ⟨a, b'⟩ := hgStp t; rw [a, b', hg1]; exact hstpWf t ht⟩
  have hext : K.Extends hdr st pk4 st :=
    K.extends_step_grow hg0 hg1 hg3 hg7 (by rw [hg4]; exact Nat.le_refl _)
      (fun h _ => hgHyp h) (fun t _ => hgStp t)
  refine ⟨hwf', fun i ctx hhyps => ?_, hext⟩
  have hh0 : ∀ h < (hdr.getD 3 0#64).toNat, K.hypDen i ctx hdr st h = 0 := fun h hh => by
    rw [← K.extends_hypDen hwf hm0 hm0 hext hwf' hh i ctx]; exact hhyps h (by rw [hg3]; exact hh)
  have hb := hideal i ctx hh0
  refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
  · rw [hg2, hsp1] at hs
    by_cases hlt : s < sp
    · obtain ⟨a, b', c⟩ := hgStk s hlt; rw [c] at hid
      rw [K.extends_stkDen hwf hm0 hm0 hext hwf' hlt a b' i ctx]; exact hb.1 s hlt hid
    · have hse : s = sp := by omega
      subst hse; unfold stkDen; rw [hgB, hgL]; exact hzero i ctx hh0
  · rw [hg4] at ht
    rw [K.extends_stepDen hwf hm0 hm0 hext hwf' ht (hgStp t).1 (hgStp t).2 i ctx]
    exact hb.2 t ht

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
  obtain ⟨hspLe, hnhLe, _, hstkWf, hhypWf, hstepWf⟩ := K.stateWf_stacks hwf
  let sp := (hdr.getD 2 0#64).toNat
  let ns := (hdr.getD 4 0#64).toNat
  have hns1 : (hdr.getD 4 0#64 + 1#64).toNat = ns + 1 := bv64_add1_toNat _ (by omega)
  have hspSub : (hdr.getD 2 0#64 - 1#64).toNat = sp - 1 := bv64_sub_ofNat_toNat _ 1 hsp1
  obtain ⟨hg0, hg1, hg2, hg3, hg4, hg7, hgSB, hgSL, hstk, hhyp, hstep⟩ :=
    hdr_set4_op9_slots (hdr := hdr) (ns := ns) (v1 := hdr.getD (64 + (sp - 1)) 0#64)
      (v2 := hdr.getD (128 + (sp - 1)) 0#64) (v3 := hdr.getD 4 0#64 + 1#64)
      (v4 := hdr.getD 2 0#64 - 1#64) hhL hnsLt
  rw [← hhdr'] at hg0 hg1 hg2 hg3 hg4 hg7 hgSB hgSL hstk hhyp hstep
  have hwf' : K.StateWf unit hdr' st :=
    K.stateWf_of_hdr_core hwf hg0 hg1 hg7
      ⟨by rw [hg2, hspSub]; omega, by rw [hg3]; exact hnhLe, by rw [hg4, hns1]; omega,
       fun s hs => by
         rw [hg2, hspSub] at hs
         obtain ⟨a, b, c⟩ := hstk s (by omega); rw [a, b, c, hg1]; exact hstkWf s (by omega),
       fun h hh => by
         rw [hg3] at hh
         obtain ⟨a, b⟩ := hhyp h (by omega); rw [a, b, hg1]; exact hhypWf h hh,
       fun t ht => by
         rw [hg4, hns1] at ht; rw [hg1]
         by_cases hlt : t < ns
         · obtain ⟨a, b⟩ := hstep t hlt; rw [a, b]; exact hstepWf t hlt
         · have hte : t = ns := by omega
           subst hte; rw [hgSB, hgSL]; exact (hstkWf (sp - 1) (by omega)).1⟩
  have hext : K.Extends hdr st hdr' st :=
    K.extends_step_grow hg0 hg1 hg3 hg7 (by rw [hg4, hns1]; omega)
      (fun h hh => hhyp h (Nat.lt_of_lt_of_le hh hnhLe)) (fun t ht => hstep t ht)
  refine ⟨hwf', fun i ctx hhyps => ?_, hext⟩
  have hb := hideal i ctx fun h hh => by
    rw [← K.extends_hypDen hwf hm0 hm0 hext hwf' hh i ctx]; exact hhyps h (by rw [hg3]; exact hh)
  refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
  · rw [hg2, hspSub] at hs
    obtain ⟨a, b, c⟩ := hstk s (by omega); rw [c] at hid
    rw [K.extends_stkDen hwf hm0 hm0 hext hwf' (by omega) a b i ctx]
    exact hb.1 s (by omega) hid
  · rw [hg4, hns1] at ht
    by_cases hlt : t < ns
    · obtain ⟨a, b⟩ := hstep t hlt
      rw [K.extends_stepDen hwf hm0 hm0 hext hwf' hlt a b i ctx]; exact hb.2 t hlt
    · have hte : t = ns := by omega
      subst hte; unfold stepDen; rw [hgSB, hgSL]; exact hb.1 (sp - 1) (by omega) hid1

/-! ## 3. Shared WP Proofs for `eval_step` (`op ∈ 2..6` and `op >= 7`) -/

private theorem kit_list_len_set {α : Type} {l : List α} {i n : Nat} {v : α}
    (h : l.length = n) : (l.set i v).length = n := by
  rw [List.length_set, h]

private theorem kit_set_len {α : Type} {l : List α} {i k : Nat} {v : α}
    (h : k < l.length) : k < (l.set i v).length := by
  rw [List.length_set]; exact h

private theorem kit_hdr_lt {h : List (BitVec 64)} (hl : h.length = 2048) {i : Nat}
    (hi : i < 2048) : i < h.length :=
  hl ▸ hi

private theorem kit_ne_add_lo {a b s : Nat} (h : a < b) : b + s ≠ a :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_right b s))

private theorem op_absurd_lt {P : Prop} {w : BitVec 64} {n k : Nat}
    (hge : n ≤ (w &&& 255#64).toNat) (hk : k < n) (hk256 : k < 256)
    (heq : w &&& 255#64 = BitVec.ofNat 64 k) : P := by
  have h1 : (w &&& 255#64).toNat = k := by
    rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk256 (by decide))]
  exact absurd (h1 ▸ hge) (Nat.not_le_of_lt hk)

private theorem op_ne_val {w : BitVec 64} {k : Nat} (hk256 : k < 256)
    (hne : w &&& 255#64 ≠ BitVec.ofNat 64 k) : (w &&& 255#64).toNat ≠ k := by
  intro h
  refine hne (BitVec.eq_of_toNat_eq ?_)
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk256 (by decide))]

public theorem eval_step_op26_wp (K : CrpRpnKit) (Γ : Env)
    (hAdd : Γ.Has "crp_bv64_op_addsub" K.opAddSubSpec)
    (hNeg : Γ.Has "crp_bv64_op_neg" K.opNegSpec)
    (hMul : Γ.Has "crp_bv64_mul_slices" K.mulSlicesSpec)
    (hPow : Γ.Has "crp_bv64_op_pow" K.opPowSpec)
    (work unit w allow_cert : BitVec 64) (mem : Mem 64)
    (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (hopGe2 : 2 ≤ (w &&& 255#64).toNat) (hopLt7 : (w &&& 255#64).toNat < 7)
    (hspec : K.evalStepSpec (work, unit, w, allow_cert, ()) mem Q X) :
    Func.wp Γ crp_bv64_eval_step_body (work, unit, w, allow_cert, ()) mem Q X := by
  rcases hspec with ⟨hdr, st, R, hm, hwf, hideal, hQ⟩
  have hm0 : K.MemWf unit.toNat st := (K.splitHdr hm).2.1
  have hfail : Q (0#64, ()) mem := hQ 0#64 hdr st mem hm (fun h => absurd rfl h)
  unfold Func.wp crp_bv64_eval_step_body; dsimp only [op1, op2]
  refine kit_wp_mul_add (kit_wp_step_mul_i64 (kit_wp_mul_add (kit_wp_mul_add
    (kit_wp_step_mul_i64 (kit_wp_step_and_i64 (kit_wp_step_lshr8_i64 ?_))))))
  refine kit_wp_jnz_eq (fun h => op_absurd_lt hopGe2 (k := 0) (by decide) (by decide) h)
    fun _ => ?_
  refine kit_wp_jnz_eq (fun h => op_absurd_lt hopGe2 (k := 1) (by decide) (by decide) h)
    fun _ => ?_
  refine kit_wp_jnz_eq (fun hc2 => ?_) fun hne2 => ?_
  · -- op == 2 (ADD)
    dsimp only [Arg.val] at hc2
    have hop2 : (w &&& 255#64).toNat = 2 := by
      change w &&& 255#64 = 2#64 at hc2; rw [hc2]; rfl
    refine kit_call_step_ret hAdd (work, unit, 0#64, ())
      ⟨hdr, st, R, hm, hwf, hideal, fun r hdr' st' m' hm' hpost => ?_⟩
    refine hQ r hdr' st' m' hm' fun hr => ?_
    obtain ⟨hsp2, hwf', hideal', hext', hsp', hns', hstk', htop⟩ := hpost hr
    exact ⟨hwf', hideal', hext', fun _ => ⟨hns', K.eval_addsub_stk hm0 (K.splitHdr hm').2.1
      hwf hwf' hext' hsp2 hsp' hstk' htop (Or.inl ⟨rfl, hop2⟩)⟩⟩
  · refine kit_wp_jnz_eq (fun hc3 => ?_) fun hne3 => ?_
    · -- op == 3 (SUB)
      dsimp only [Arg.val] at hc3
      have hop3 : (w &&& 255#64).toNat = 3 := by
        change w &&& 255#64 = 3#64 at hc3; rw [hc3]; rfl
      refine kit_call_step_ret hAdd (work, unit, 1#64, ())
        ⟨hdr, st, R, hm, hwf, hideal, fun r hdr' st' m' hm' hpost => ?_⟩
      refine hQ r hdr' st' m' hm' fun hr => ?_
      obtain ⟨hsp2, hwf', hideal', hext', hsp', hns', hstk', htop⟩ := hpost hr
      exact ⟨hwf', hideal', hext', fun _ => ⟨hns', K.eval_addsub_stk hm0 (K.splitHdr hm').2.1
        hwf hwf' hext' hsp2 hsp' hstk' htop (Or.inr ⟨rfl, hop3⟩)⟩⟩
    · refine kit_wp_jnz_eq (fun hc4 => ?_) fun hne4 => ?_
      · -- op == 4 (NEG)
        dsimp only [Arg.val] at hc4
        have hop4 : (w &&& 255#64).toNat = 4 := by
          change w &&& 255#64 = 4#64 at hc4; rw [hc4]; rfl
        refine kit_call_step_ret hNeg (work, unit, ())
          ⟨hdr, st, R, hm, hwf, hideal, fun r hdr' st' m' hm' hpost => ?_⟩
        refine hQ r hdr' st' m' hm' fun hr => ?_
        obtain ⟨hsp1, hwf', hideal', hext', hsp', hns', hstk', htop⟩ := hpost hr
        exact ⟨hwf', hideal', hext', fun _ => ⟨hns', K.eval_unop_stk hm0 (K.splitHdr hm').2.1
          hwf hwf' hext' hsp1 hsp' hstk' (Or.inl ⟨hop4, htop⟩)⟩⟩
      · refine kit_wp_jnz_eq (fun hc5 => ?_) fun hne5 => ?_
        · -- op == 5 (MUL)
          dsimp only [Arg.val] at hc5
          have hop5 : (w &&& 255#64).toNat = 5 := by
            change w &&& 255#64 = 5#64 at hc5; rw [hc5]; rfl
          obtain ⟨hhL, _, Rhdr, hsepH, _⟩ := K.splitHdr hm
          obtain ⟨hspLe, _, _, hstkWf0, _, _⟩ := K.stateWf_stacks hwf
          clear hopGe2 hopLt7 hc5 hne2 hne3 hne4
          have hh2 := kit_hdr_lt hhL (by decide : 2 < 2048)
          refine kit_wp_mul_add (wp_load_array64 (i := 2) (kit_addr_mul8_imm work 2) hh2 hsepH ?_)
          refine kit_wp_jnz_ult (fun _ => by rw [wp_ret]; exact hfail) fun hspGe2 => ?_
          dsimp only [Arg.val] at hspGe2; clear hfail
          have hsEq : hdr[2]'hh2 = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr hh2 rfl
          have hsp2' : 2 ≤ (hdr[2]'hh2).toNat := hspGe2
          have hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat := hsEq ▸ hsp2'
          have hspLe' : (hdr[2]'hh2).toNat ≤ 64 := hsEq.symm ▸ hspLe
          have haB : 64 + ((hdr[2]'hh2).toNat - 2) < hdr.length := by rw [hhL]; omega
          have haL : 128 + ((hdr[2]'hh2).toNat - 2) < hdr.length := by rw [hhL]; omega
          have haI : 192 + ((hdr[2]'hh2).toNat - 2) < hdr.length := by rw [hhL]; omega
          have hbB : 64 + ((hdr[2]'hh2).toNat - 1) < hdr.length := by rw [hhL]; omega
          have hbL : 128 + ((hdr[2]'hh2).toNat - 1) < hdr.length := by rw [hhL]; omega
          have hbI : 192 + ((hdr[2]'hh2).toNat - 1) < hdr.length := by rw [hhL]; omega
          refine kit_wp_add_sub_mul_add (wp_load_array64
            (kit_addr_slot_sub work 64 2 _ (by decide) (by decide) hsp2' hspLe') haB hsepH ?_)
          refine kit_wp_add_sub_mul_add (wp_load_array64
            (kit_addr_slot_sub work 128 2 _ (by decide) (by decide) hsp2' hspLe') haL hsepH ?_)
          refine kit_wp_add_sub_mul_add (wp_load_array64
            (kit_addr_slot_sub work 192 2 _ (by decide) (by decide) hsp2' hspLe') haI hsepH ?_)
          refine kit_wp_add_sub_mul_add (wp_load_array64
            (kit_addr_slot_sub work 64 1 _ (by decide) (by decide)
              (Nat.le_trans (by decide) hsp2') hspLe') hbB hsepH ?_)
          refine kit_wp_add_sub_mul_add (wp_load_array64
            (kit_addr_slot_sub work 128 1 _ (by decide) (by decide)
              (Nat.le_trans (by decide) hsp2') hspLe') hbL hsepH ?_)
          refine kit_wp_add_sub_mul_add (wp_load_array64
            (kit_addr_slot_sub work 192 1 _ (by decide) (by decide)
              (Nat.le_trans (by decide) hsp2') hspLe') hbI hsepH ?_)
          clear hsepH
          have habnd : (hdr[64 + ((hdr[2]'hh2).toNat - 2)]'haB).toNat +
              (hdr[128 + ((hdr[2]'hh2).toNat - 2)]'haL).toNat ≤ (hdr.getD 1 0#64).toNat := by
            rw [bv64_getElem_getD0 hdr haB (by rw [hsEq]),
              bv64_getElem_getD0 hdr haL (by rw [hsEq])]
            exact (hstkWf0 ((hdr.getD 2 0#64).toNat - 2) (by omega)).1
          have hbbnd : (hdr[64 + ((hdr[2]'hh2).toNat - 1)]'hbB).toNat +
              (hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hbL).toNat ≤ (hdr.getD 1 0#64).toNat := by
            rw [bv64_getElem_getD0 hdr hbB (by rw [hsEq]),
              bv64_getElem_getD0 hdr hbL (by rw [hsEq])]
            exact (hstkWf0 ((hdr.getD 2 0#64).toNat - 1) (by omega)).1
          refine kit_call_step hMul
            (work, unit, hdr[64 + ((hdr[2]'hh2).toNat - 2)]'haB,
             hdr[128 + ((hdr[2]'hh2).toNat - 2)]'haL,
             hdr[64 + ((hdr[2]'hh2).toNat - 1)]'hbB,
             hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hbL, ())
            ⟨hdr, st, R, hm, hwf, hideal, habnd, hbbnd,
             fun r1 hdr1 st1 mem1 hm1 hmulP => ?_⟩
          dsimp only
          refine kit_wp_jnz_eq
            (fun _ => by rw [wp_ret]; exact hQ 0#64 hdr1 st1 mem1 hm1 (fun h => absurd rfl h))
            fun hr1Ne => ?_
          dsimp only [Arg.val] at hr1Ne
          obtain ⟨hwf1, hideal1, hext1, hsp1, hns1, hstk1, _, h56, hden1⟩ := hmulP hr1Ne
          obtain ⟨hh1L, hm1Wf, Rh1, hsep1, hre1⟩ := K.splitHdr hm1
          have hden1' : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
              K.sliceDen i ctx st1 (hdr1.getD 5 0#64).toNat (hdr1.getD 6 0#64).toNat =
                K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 2) *
                  K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 1) :=
            fun i ctx => by
              have h := hden1 i ctx
              rw [bv64_getElem_getD0 hdr haB (by rw [hsEq]),
                bv64_getElem_getD0 hdr haL (by rw [hsEq]),
                bv64_getElem_getD0 hdr hbB (by rw [hsEq]),
                bv64_getElem_getD0 hdr hbL (by rw [hsEq])] at h
              exact h
          clear hm1 hm hmulP hden1 hr1Ne
          refine kit_wp_mul_add (kit_wp_step_sub_i64
            (wp_store_array64 (i := 2) (kit_addr_mul8_imm work 2)
              (kit_hdr_lt hh1L (by decide)) hsep1 fun m1a hm1a => ?_))
          dsimp only [Arg.val] at hm1a
          have hpk1_5 : 5 < (hdr1.set 2 (hdr[2]'hh2 - 1)).length :=
            kit_set_len (kit_hdr_lt hh1L (by decide))
          have hpk1_aB : 64 + ((hdr[2]'hh2).toNat - 2) <
              (hdr1.set 2 (hdr[2]'hh2 - 1)).length :=
            kit_set_len (by rw [hh1L]; omega)
          refine kit_wp_add_sub_mul_add (kit_wp_mul_add
            (wp_load_array64 (i := 5) (kit_addr_mul8_imm work 5) hpk1_5 hm1a ?_))
          refine wp_store_array64
            (kit_addr_slot_sub work 64 2 _ (by decide) (by decide) hsp2' hspLe') hpk1_aB
            hm1a fun m1b hm1b => ?_
          dsimp only [Arg.val] at hm1b
          have hpk2_6 : 6 < ((hdr1.set 2 (hdr[2]'hh2 - 1)).set
              (64 + ((hdr[2]'hh2).toNat - 2))
              ((hdr1.set 2 (hdr[2]'hh2 - 1))[5]'hpk1_5)).length :=
            kit_set_len (kit_set_len (kit_hdr_lt hh1L (by decide)))
          have hpk2_aL : 128 + ((hdr[2]'hh2).toNat - 2) <
              ((hdr1.set 2 (hdr[2]'hh2 - 1)).set (64 + ((hdr[2]'hh2).toNat - 2))
                ((hdr1.set 2 (hdr[2]'hh2 - 1))[5]'hpk1_5)).length :=
            kit_set_len (kit_set_len (by rw [hh1L]; omega))
          refine kit_wp_add_sub_mul_add (kit_wp_mul_add
            (wp_load_array64 (i := 6) (kit_addr_mul8_imm work 6) hpk2_6 hm1b ?_))
          refine wp_store_array64
            (kit_addr_slot_sub work 128 2 _ (by decide) (by decide) hsp2' hspLe') hpk2_aL
            hm1b fun m1c hm1c => ?_
          dsimp only [Arg.val] at hm1c
          refine kit_wp_add_sub_mul_add (kit_wp_step_or_i64
            (wp_store_array64
              (kit_addr_slot_sub work 192 2 (hdr[2]'hh2) (by decide) (by decide) hsp2' hspLe')
              (kit_set_len (kit_set_len (kit_set_len (by rw [hh1L]; omega))))
              hm1c fun mF hmF => ?_))
          rw [wp_ret]; dsimp only [Arg.val] at hmF
          have hg5 : (hdr1.set 2 (hdr[2]'hh2 - 1))[5]'hpk1_5 = hdr1.getD 5 0#64 := by
            rw [bv64_getElem_getD0 _ hpk1_5 rfl, bv64_getD_set_ne _ _ _ _ (by decide)]
          have hg6 : ((hdr1.set 2 (hdr[2]'hh2 - 1)).set (64 + ((hdr[2]'hh2).toNat - 2))
              ((hdr1.set 2 (hdr[2]'hh2 - 1))[5]'hpk1_5))[6]'hpk2_6 = hdr1.getD 6 0#64 := by
            rw [bv64_getElem_getD0 _ hpk2_6 rfl,
              bv64_getD_set_ne _ _ _ _ (kit_ne_add_lo (by decide)),
              bv64_getD_set_ne _ _ _ _ (by decide)]
          have hpk4Eq :
              ((((hdr1.set 2 (hdr[2]'hh2 - 1)).set (64 + ((hdr[2]'hh2).toNat - 2))
                  ((hdr1.set 2 (hdr[2]'hh2 - 1))[5]'hpk1_5)).set
                (128 + ((hdr[2]'hh2).toNat - 2))
                (((hdr1.set 2 (hdr[2]'hh2 - 1)).set (64 + ((hdr[2]'hh2).toNat - 2))
                  ((hdr1.set 2 (hdr[2]'hh2 - 1))[5]'hpk1_5))[6]'hpk2_6)).set
                (192 + ((hdr[2]'hh2).toNat - 2))
                (hdr[192 + ((hdr[2]'hh2).toNat - 2)]'haI |||
                 hdr[192 + ((hdr[2]'hh2).toNat - 1)]'hbI)) =
              (((hdr1.set 2 (hdr.getD 2 0#64 - 1#64)).set
                (64 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 5 0#64)).set
                (128 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 6 0#64)).set
                (192 + ((hdr.getD 2 0#64).toNat - 2))
                (hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 2)) 0#64 |||
                 hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64) := by
            rw [hg6, hg5, bv64_getElem_getD0 hdr haI (by rw [hsEq]),
              bv64_getElem_getD0 hdr hbI (by rw [hsEq]), hsEq]; rfl
          have hwmF := hre1 _ mF
            (kit_list_len_set (kit_list_len_set (kit_list_len_set (kit_list_len_set hh1L)))) hmF
          have hpost := K.eval_op5_post hh1L hm0 hm1Wf hwf hideal hwf1 hideal1 hext1
            hsp2 hsp1 hns1 hstk1 h56 rfl rfl hden1' hpk4Eq
          refine hQ 1#64 _ st1 mF hwmF fun _ =>
            ⟨hpost.1, hpost.2.1, hpost.2.2.1, fun _ => ⟨hpost.2.2.2.1, fun i ctx => ?_⟩⟩
          have hstk0 : K.stkList i ctx hdr st (hdr.getD 2 0#64).toNat =
              K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 1) ::
              K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 2) ::
              K.stkList i ctx hdr st ((hdr.getD 2 0#64).toNat - 2) := by
            conv =>
              lhs
              rw [show (hdr.getD 2 0#64).toNat =
                ((hdr.getD 2 0#64).toNat - 2) + 2 by omega]
            dsimp only [stkList]
            rw [show (hdr.getD 2 0#64).toNat - 2 + 1 =
              (hdr.getD 2 0#64).toNat - 1 by omega]
          rw [hpost.2.2.2.2 i ctx, (rpnStepK_op26_ring ctx w _).2.2.2.1 hop5 _ _ _ hstk0]
        · -- op == 6 (POW)
          refine kit_wp_jnz_eq (fun hc6 => ?_) fun hne6 => ?_
          · dsimp only [Arg.val] at hc6
            have hop6 : (w &&& 255#64).toNat = 6 := by
              change w &&& 255#64 = 6#64 at hc6; rw [hc6]; rfl
            refine kit_call_step_ret hPow (work, unit, w >>> 8, ())
              ⟨hdr, st, R, hm, hwf, hideal, fun r hdr' st' m' hm' hpost => ?_⟩
            refine hQ r hdr' st' m' hm' fun hr => ?_
            obtain ⟨hsp1, hwf', hideal', hext', hsp', hns', hstk', htop⟩ := hpost hr
            exact ⟨hwf', hideal', hext', fun _ => ⟨hns', K.eval_unop_stk hm0 (K.splitHdr hm').2.1
              hwf hwf' hext' hsp1 hsp' hstk'
              (Or.inr ⟨hop6, fun i ctx => by
                simpa [BitVec.ushiftRight_eq'] using htop i ctx⟩)⟩⟩
          · dsimp only [Arg.val] at hne2 hne3 hne4 hne5 hne6
            have h2 := op_ne_val (k := 2) (by decide) hne2
            have h3 := op_ne_val (k := 3) (by decide) hne3
            have h4 := op_ne_val (k := 4) (by decide) hne4
            have h5 := op_ne_val (k := 5) (by decide) hne5
            have h6 := op_ne_val (k := 6) (by decide) hne6
            omega

private theorem eval_step_cert_wp (K : CrpRpnKit) (Γ : Env)
    (work unit w allow_cert : BitVec 64) (mem : Mem 64)
    (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (hopGe7 : 7 ≤ (w &&& 255#64).toNat)
    (hspec : K.evalStepSpec (work, unit, w, allow_cert, ()) mem Q X) :
    Func.wp Γ crp_bv64_eval_step_body (work, unit, w, allow_cert, ()) mem Q X := by
  rcases hspec with ⟨hdr, st, R, hm, hwf, hideal, hQ⟩
  have hfail : Q (0#64, ()) mem := hQ 0#64 hdr st mem hm (fun h => absurd rfl h)
  obtain ⟨hhL, hm0, Rhdr, hsepH, hreH⟩ := K.splitHdr hm
  obtain ⟨hspLe, hnhLe, hnsLe, _, hhypWf, hstepWf⟩ := K.stateWf_stacks hwf
  clear hm
  unfold Func.wp crp_bv64_eval_step_body; dsimp only [op1, op2]
  refine kit_wp_mul_add (kit_wp_step_mul_i64 (kit_wp_mul_add (kit_wp_mul_add
    (kit_wp_step_mul_i64 (kit_wp_step_and_i64 (kit_wp_step_lshr8_i64 ?_))))))
  refine kit_wp_jnz_eq (fun h => op_absurd_lt hopGe7 (k := 0) (by decide) (by decide) h) fun _ => ?_
  refine kit_wp_jnz_eq (fun h => op_absurd_lt hopGe7 (k := 1) (by decide) (by decide) h) fun _ => ?_
  refine kit_wp_jnz_eq (fun h => op_absurd_lt hopGe7 (k := 2) (by decide) (by decide) h) fun _ => ?_
  refine kit_wp_jnz_eq (fun h => op_absurd_lt hopGe7 (k := 3) (by decide) (by decide) h) fun _ => ?_
  refine kit_wp_jnz_eq (fun h => op_absurd_lt hopGe7 (k := 4) (by decide) (by decide) h) fun _ => ?_
  refine kit_wp_jnz_eq (fun h => op_absurd_lt hopGe7 (k := 5) (by decide) (by decide) h) fun _ => ?_
  refine kit_wp_jnz_eq (fun h => op_absurd_lt hopGe7 (k := 6) (by decide) (by decide) h) fun _ => ?_
  refine kit_wp_jnz_eq (fun _ => by rw [wp_ret]; exact hfail) fun hallowNe => ?_
  dsimp only [Arg.val] at hallowNe; clear hopGe7
  have hh2 := kit_hdr_lt hhL (by decide : 2 < 2048)
  refine kit_wp_jnz_eq (fun _ => ?_) fun _ => ?_
  · -- op == 7 (PUSH_HYP)
    have hh3 := kit_hdr_lt hhL (by decide : 3 < 2048)
    refine kit_wp_mul_add (wp_load_array64 (i := 2) (kit_addr_mul8_imm work 2) hh2 hsepH ?_)
    refine kit_wp_mul_add (wp_load_array64 (i := 3) (kit_addr_mul8_imm work 3) hh3 hsepH ?_)
    refine kit_wp_jnz_uge (fun _ => by rw [wp_ret]; exact hfail) fun hspLt' => ?_
    refine kit_wp_jnz_uge (fun _ => by rw [wp_ret]; exact hfail) fun hargLt' => ?_
    dsimp only [Arg.val] at hspLt' hargLt'; clear hfail
    have hsEq : hdr[2]'hh2 = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr hh2 rfl
    have hspLt : (hdr.getD 2 0#64).toNat < 64 := hsEq ▸ hspLt'
    have hargLt : (w >>> 8).toNat < (hdr.getD 3 0#64).toNat :=
      (bv64_getElem_getD0 hdr hh3 rfl) ▸ hargLt'
    have harg1024 : (w >>> 8).toNat < 1024 := Nat.lt_of_lt_of_le hargLt (by omega)
    have hsp1024 : (hdr[2]'hh2).toNat < 1024 := Nat.lt_trans hspLt' (by decide)
    have hHB : 256 + (w >>> 8).toNat < hdr.length := by rw [hhL]; omega
    have hhB : 64 + (hdr[2]'hh2).toNat < hdr.length := by rw [hhL]; omega
    refine kit_wp_add_mul_add (kit_wp_add_mul_add
      (wp_load_array64 (kit_addr_add_c_mul8 work 256 (w >>> 8) (by decide) harg1024)
        hHB hsepH ?_))
    refine wp_store_array64 (kit_addr_add_c_mul8 work 64 (hdr[2]'hh2) (by decide) hsp1024)
      hhB hsepH fun m1 hm1 => ?_
    dsimp only [Arg.val] at hm1
    have hHL : 512 + (w >>> 8).toNat <
        (hdr.set (64 + (hdr[2]'hh2).toNat) (hdr[256 + (w >>> 8).toNat]'hHB)).length :=
      kit_set_len (by rw [hhL]; omega)
    refine kit_wp_add_mul_add (kit_wp_add_mul_add
      (wp_load_array64 (kit_addr_add_c_mul8 work 512 (w >>> 8) (by decide) harg1024)
        hHL hm1 ?_))
    refine wp_store_array64 (kit_addr_add_c_mul8 work 128 (hdr[2]'hh2) (by decide) hsp1024)
      (kit_set_len (by rw [hhL]; omega)) hm1 fun m2 hm2 => ?_
    dsimp only [Arg.val] at hm2
    refine kit_wp_add_mul_add (wp_store_array64
      (kit_addr_add_c_mul8 work 192 (hdr[2]'hh2) (by decide) hsp1024)
      (kit_set_len (kit_set_len (by rw [hhL]; omega))) hm2 fun m3 hm3 => ?_)
    dsimp only [Arg.val] at hm3
    refine kit_wp_mul_add (kit_wp_step_add_i64 (wp_store_array64 (i := 2)
      (kit_addr_mul8_imm work 2)
      (kit_set_len (kit_set_len (kit_set_len hh2))) hm3 fun mF hmF => ?_))
    rw [wp_ret]; dsimp only [Arg.val] at hmF
    have hgHB : hdr[256 + (w >>> 8).toNat]'hHB = hdr.getD (256 + (w >>> 8).toNat) 0#64 :=
      bv64_getElem_getD0 hdr hHB rfl
    have hgHL : (hdr.set (64 + (hdr[2]'hh2).toNat) (hdr[256 + (w >>> 8).toNat]'hHB))[512 +
        (w >>> 8).toNat]'hHL = hdr.getD (512 + (w >>> 8).toNat) 0#64 := by
      rw [bv64_getElem_getD0 _ hHL rfl, bv64_getD_set_ne _ _ _ _ (by rw [hsEq]; omega)]
    have hpk4Eq :
        ((((hdr.set (64 + (hdr[2]'hh2).toNat) (hdr[256 + (w >>> 8).toNat]'hHB)).set
            (128 + (hdr[2]'hh2).toNat)
            ((hdr.set (64 + (hdr[2]'hh2).toNat) (hdr[256 + (w >>> 8).toNat]'hHB))[512 +
              (w >>> 8).toNat]'hHL)).set
          (192 + (hdr[2]'hh2).toNat) 1).set 2 (hdr[2]'hh2 + 1)) =
        (((hdr.set (64 + (hdr.getD 2 0#64).toNat)
            (hdr.getD (256 + (w >>> 8).toNat) 0#64)).set
          (128 + (hdr.getD 2 0#64).toNat)
          (hdr.getD (512 + (w >>> 8).toNat) 0#64)).set
          (192 + (hdr.getD 2 0#64).toNat) 1#64).set 2 (hdr.getD 2 0#64 + 1#64) := by
      rw [hgHL, hgHB, hsEq]; rfl
    have hwmF := hreH _ mF
      (kit_list_len_set (kit_list_len_set (kit_list_len_set (kit_list_len_set hhL)))) hmF
    have hpost := K.eval_op78_finish hhL hm0 hwf hideal hspLt (hhypWf _ hargLt)
      (fun _ _ hhyps => hhyps _ hargLt) hpk4Eq
    exact hQ 1#64 _ st mF hwmF fun _ =>
      ⟨hpost.1, hpost.2.1, hpost.2.2, fun h0 => absurd h0 hallowNe⟩
  · refine kit_wp_jnz_eq (fun _ => ?_) fun _ => ?_
    · -- op == 8 (PUSH_STEP)
      have hh4 := kit_hdr_lt hhL (by decide : 4 < 2048)
      refine kit_wp_mul_add (wp_load_array64 (i := 2) (kit_addr_mul8_imm work 2) hh2 hsepH ?_)
      refine kit_wp_mul_add (wp_load_array64 (i := 4) (kit_addr_mul8_imm work 4) hh4 hsepH ?_)
      refine kit_wp_jnz_uge (fun _ => by rw [wp_ret]; exact hfail) fun hspLt' => ?_
      refine kit_wp_jnz_uge (fun _ => by rw [wp_ret]; exact hfail) fun hargLt' => ?_
      dsimp only [Arg.val] at hspLt' hargLt'; clear hfail
      have hsEq : hdr[2]'hh2 = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr hh2 rfl
      have hspLt : (hdr.getD 2 0#64).toNat < 64 := hsEq ▸ hspLt'
      have hargLt : (w >>> 8).toNat < (hdr.getD 4 0#64).toNat :=
        (bv64_getElem_getD0 hdr hh4 rfl) ▸ hargLt'
      have harg1024 : (w >>> 8).toNat < 1024 := Nat.lt_of_lt_of_le hargLt (by omega)
      have hsp1024 : (hdr[2]'hh2).toNat < 1024 := Nat.lt_trans hspLt' (by decide)
      have hSB : 768 + (w >>> 8).toNat < hdr.length := by rw [hhL]; omega
      have hhB : 64 + (hdr[2]'hh2).toNat < hdr.length := by rw [hhL]; omega
      refine kit_wp_add_mul_add (kit_wp_add_mul_add
        (wp_load_array64 (kit_addr_add_c_mul8 work 768 (w >>> 8) (by decide) harg1024)
          hSB hsepH ?_))
      refine wp_store_array64 (kit_addr_add_c_mul8 work 64 (hdr[2]'hh2) (by decide) hsp1024)
        hhB hsepH fun m1 hm1 => ?_
      dsimp only [Arg.val] at hm1
      have hSL : 1280 + (w >>> 8).toNat <
          (hdr.set (64 + (hdr[2]'hh2).toNat) (hdr[768 + (w >>> 8).toNat]'hSB)).length :=
        kit_set_len (by rw [hhL]; omega)
      refine kit_wp_add_mul_add (kit_wp_add_mul_add
        (wp_load_array64 (kit_addr_add_c_mul8 work 1280 (w >>> 8) (by decide) harg1024)
          hSL hm1 ?_))
      refine wp_store_array64 (kit_addr_add_c_mul8 work 128 (hdr[2]'hh2) (by decide) hsp1024)
        (kit_set_len (by rw [hhL]; omega)) hm1 fun m2 hm2 => ?_
      dsimp only [Arg.val] at hm2
      refine kit_wp_add_mul_add (wp_store_array64
        (kit_addr_add_c_mul8 work 192 (hdr[2]'hh2) (by decide) hsp1024)
        (kit_set_len (kit_set_len (by rw [hhL]; omega))) hm2 fun m3 hm3 => ?_)
      dsimp only [Arg.val] at hm3
      refine kit_wp_mul_add (kit_wp_step_add_i64 (wp_store_array64 (i := 2)
        (kit_addr_mul8_imm work 2)
        (kit_set_len (kit_set_len (kit_set_len hh2))) hm3 fun mF hmF => ?_))
      rw [wp_ret]; dsimp only [Arg.val] at hmF
      have hgSB : hdr[768 + (w >>> 8).toNat]'hSB = hdr.getD (768 + (w >>> 8).toNat) 0#64 :=
        bv64_getElem_getD0 hdr hSB rfl
      have hgSL : (hdr.set (64 + (hdr[2]'hh2).toNat) (hdr[768 + (w >>> 8).toNat]'hSB))[1280 +
          (w >>> 8).toNat]'hSL = hdr.getD (1280 + (w >>> 8).toNat) 0#64 := by
        rw [bv64_getElem_getD0 _ hSL rfl, bv64_getD_set_ne _ _ _ _ (by omega)]
      have hpk4Eq :
          ((((hdr.set (64 + (hdr[2]'hh2).toNat) (hdr[768 + (w >>> 8).toNat]'hSB)).set
              (128 + (hdr[2]'hh2).toNat)
              ((hdr.set (64 + (hdr[2]'hh2).toNat) (hdr[768 + (w >>> 8).toNat]'hSB))[1280 +
                (w >>> 8).toNat]'hSL)).set
            (192 + (hdr[2]'hh2).toNat) 1).set 2 (hdr[2]'hh2 + 1)) =
          (((hdr.set (64 + (hdr.getD 2 0#64).toNat)
              (hdr.getD (768 + (w >>> 8).toNat) 0#64)).set
            (128 + (hdr.getD 2 0#64).toNat)
            (hdr.getD (1280 + (w >>> 8).toNat) 0#64)).set
            (192 + (hdr.getD 2 0#64).toNat) 1#64).set 2 (hdr.getD 2 0#64 + 1#64) := by
        rw [hgSL, hgSB, hsEq]; rfl
      have hwmF := hreH _ mF
        (kit_list_len_set (kit_list_len_set (kit_list_len_set (kit_list_len_set hhL)))) hmF
      have hpost := K.eval_op78_finish hhL hm0 hwf hideal hspLt (hstepWf _ hargLt)
        (fun i ctx hhyps => (hideal i ctx hhyps).2 _ hargLt) hpk4Eq
      exact hQ 1#64 _ st mF hwmF fun _ =>
        ⟨hpost.1, hpost.2.1, hpost.2.2, fun h0 => absurd h0 hallowNe⟩
    · refine kit_wp_jnz_eq (fun _ => ?_) fun _ => by rw [wp_ret]; exact hfail
      -- op == 9 (STORE_STEP)
      have hh4 := kit_hdr_lt hhL (by decide : 4 < 2048)
      refine kit_wp_mul_add (wp_load_array64 (i := 2) (kit_addr_mul8_imm work 2) hh2 hsepH ?_)
      refine kit_wp_mul_add (wp_load_array64 (i := 4) (kit_addr_mul8_imm work 4) hh4 hsepH ?_)
      refine kit_wp_jnz_ult (fun _ => by rw [wp_ret]; exact hfail) fun hsp1' => ?_
      refine kit_wp_jnz_uge (fun _ => by rw [wp_ret]; exact hfail) fun hnsLt' => ?_
      dsimp only [Arg.val] at hsp1' hnsLt'
      have hsEq : hdr[2]'hh2 = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr hh2 rfl
      have hnEq : hdr[4]'hh4 = hdr.getD 4 0#64 := bv64_getElem_getD0 hdr hh4 rfl
      have hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat := hsEq ▸ hsp1'
      have hnsLt : (hdr.getD 4 0#64).toNat < 512 := hnEq ▸ hnsLt'
      have hspLe' : (hdr[2]'hh2).toNat ≤ 64 := hsEq.symm ▸ hspLe
      have hns1024 : (hdr[4]'hh4).toNat < 1024 := Nat.lt_trans hnsLt' (by decide)
      have htI : 192 + ((hdr[2]'hh2).toNat - 1) < hdr.length := by rw [hhL]; omega
      have htB : 64 + ((hdr[2]'hh2).toNat - 1) < hdr.length := by rw [hhL]; omega
      refine kit_wp_add_sub_mul_add (wp_load_array64
        (kit_addr_slot_sub work 192 1 _ (by decide) (by decide) hsp1' hspLe') htI hsepH ?_)
      refine kit_wp_jnz_ne (fun _ => by rw [wp_ret]; exact hfail) fun hid1' => ?_
      dsimp only [Arg.val] at hid1'; clear hfail
      have hid1 : hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 = 1#64 := by
        rw [← bv64_getElem_getD0 hdr htI (by rw [hsEq])]; exact hid1'
      refine kit_wp_add_mul_add (kit_wp_add_sub_mul_add
        (wp_load_array64 (kit_addr_slot_sub work 64 1 _ (by decide) (by decide) hsp1' hspLe')
          htB hsepH ?_))
      refine wp_store_array64 (kit_addr_add_c_mul8 work 768 (hdr[4]'hh4) (by decide) hns1024)
        (by rw [hhL]; omega) hsepH fun m1 hm1 => ?_
      dsimp only [Arg.val] at hm1
      have htL : 128 + ((hdr[2]'hh2).toNat - 1) <
          (hdr.set (768 + (hdr[4]'hh4).toNat) (hdr[64 + ((hdr[2]'hh2).toNat - 1)]'htB)).length :=
        kit_set_len (by rw [hhL]; omega)
      refine kit_wp_add_mul_add (kit_wp_add_sub_mul_add
        (wp_load_array64 (kit_addr_slot_sub work 128 1 _ (by decide) (by decide) hsp1' hspLe')
          htL hm1 ?_))
      refine wp_store_array64 (kit_addr_add_c_mul8 work 1280 (hdr[4]'hh4) (by decide) hns1024)
        (kit_set_len (by rw [hhL, hnEq]; omega)) hm1 fun m2 hm2 => ?_
      dsimp only [Arg.val] at hm2
      refine kit_wp_mul_add (kit_wp_step_add_i64 (wp_store_array64 (i := 4)
        (kit_addr_mul8_imm work 4) (kit_set_len (kit_set_len hh4)) hm2 fun m3 hm3 => ?_))
      dsimp only [Arg.val] at hm3
      refine kit_wp_mul_add (kit_wp_step_sub_i64 (wp_store_array64 (i := 2)
        (kit_addr_mul8_imm work 2) (kit_set_len (kit_set_len (kit_set_len hh2)))
        hm3 fun mF hmF => ?_))
      rw [wp_ret]; dsimp only [Arg.val] at hmF
      have hgTB : hdr[64 + ((hdr[2]'hh2).toNat - 1)]'htB =
          hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
        bv64_getElem_getD0 hdr htB (by rw [hsEq])
      have hgTL : (hdr.set (768 + (hdr[4]'hh4).toNat)
          (hdr[64 + ((hdr[2]'hh2).toNat - 1)]'htB))[128 + ((hdr[2]'hh2).toNat - 1)]'htL =
          hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 := by
        rw [bv64_getElem_getD0 _ htL (by rw [hsEq]), bv64_getD_set_ne _ _ _ _ (by omega)]
      have hpk4Eq :
          ((((hdr.set (768 + (hdr[4]'hh4).toNat)
              (hdr[64 + ((hdr[2]'hh2).toNat - 1)]'htB)).set
            (1280 + (hdr[4]'hh4).toNat)
            ((hdr.set (768 + (hdr[4]'hh4).toNat)
              (hdr[64 + ((hdr[2]'hh2).toNat - 1)]'htB))[128 +
                ((hdr[2]'hh2).toNat - 1)]'htL)).set
            4 (hdr[4]'hh4 + 1)).set 2 (hdr[2]'hh2 - 1)) =
          (((hdr.set (768 + (hdr.getD 4 0#64).toNat)
              (hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)).set
            (1280 + (hdr.getD 4 0#64).toNat)
            (hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)).set
            4 (hdr.getD 4 0#64 + 1#64)).set 2 (hdr.getD 2 0#64 - 1#64) := by
        rw [hgTL, hgTB, hsEq, hnEq]; rfl
      have hwmF := hreH _ mF
        (kit_list_len_set (kit_list_len_set (kit_list_len_set (kit_list_len_set hhL)))) hmF
      have hpost := K.eval_op9_post hhL hm0 hwf hideal hsp1 hnsLt hid1 hpk4Eq
      exact hQ 1#64 _ st mF hwmF fun _ =>
        ⟨hpost.1, hpost.2.1, hpost.2.2, fun h0 => absurd h0 hallowNe⟩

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
  by_cases h7 : (w &&& 255#64).toNat < 7
  · exact K.eval_step_op26_wp Γ hAdd hNeg hMul hPow work unit w allow_cert mem Q X hopGe2 h7 hspec
  · exact K.eval_step_cert_wp Γ work unit w allow_cert mem Q X (by omega) hspec

/-! ## 3b. Shared `op_pow` Pure Postconditions & Loop/Exit WP on `CrpRpnKit` -/

public theorem hdr_scratch_pres (K : CrpRpnKit) {unit : Nat}
    {hdr hdr' : List (BitVec 64)} {st : K.St}
    (hm0 : K.MemWf unit st) (hwf : K.StateWf unit hdr st) (hideal : K.IdealSound hdr st)
    (hpres : ∀ u, u < 5 ∨ u = 7 ∨ 64 ≤ u → hdr'.getD u 0#64 = hdr.getD u 0#64) :
    K.StateWf unit hdr' st ∧ K.IdealSound hdr' st ∧ K.Extends hdr st hdr' st := by
  have hg0 := hpres 0 (by omega); have hg1 := hpres 1 (by omega)
  have hg2 := hpres 2 (by omega); have hg3 := hpres 3 (by omega)
  have hg4 := hpres 4 (by omega); have hg7 := hpres 7 (by omega)
  obtain ⟨hspLe, hnhLe, hnsLe, hstkWf, hhypWf, hstpWf⟩ := K.stateWf_stacks hwf
  have hwf' : K.StateWf unit hdr' st :=
    K.stateWf_of_hdr_core hwf hg0 hg1 hg7
      ⟨by rw [hg2]; exact hspLe, by rw [hg3]; exact hnhLe, by rw [hg4]; exact hnsLe,
       fun s hs => by
         rw [hg2] at hs
         rw [hpres (64 + s) (by omega), hpres (128 + s) (by omega), hpres (192 + s) (by omega), hg1]
         exact hstkWf s hs,
       fun h hh => by
         rw [hg3] at hh; rw [hpres (256 + h) (by omega), hpres (512 + h) (by omega), hg1]
         exact hhypWf h hh,
       fun t ht => by
         rw [hg4] at ht; rw [hpres (768 + t) (by omega), hpres (1280 + t) (by omega), hg1]
         exact hstpWf t ht⟩
  have hext : K.Extends hdr st hdr' st :=
    K.extends_step_grow hg0 hg1 hg3 hg7 (by rw [hg4]; exact Nat.le_refl _)
      (fun h _ => ⟨hpres (256 + h) (by omega), hpres (512 + h) (by omega)⟩)
      (fun t _ => ⟨hpres (768 + t) (by omega), hpres (1280 + t) (by omega)⟩)
  refine ⟨hwf', fun i ctx hhyps => ?_, hext⟩
  have hb := hideal i ctx fun h hh => by
    rw [← K.extends_hypDen hwf hm0 hm0 hext hwf' hh i ctx]; exact hhyps h (by rw [hg3]; exact hh)
  refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
  · rw [hg2] at hs; rw [hpres (192 + s) (by omega)] at hid
    rw [K.extends_stkDen hwf hm0 hm0 hext hwf' hs (hpres (64 + s) (by omega))
      (hpres (128 + s) (by omega)) i ctx]
    exact hb.1 s hs hid
  · rw [hg4] at ht
    rw [K.extends_stepDen hwf hm0 hm0 hext hwf' ht (hpres (768 + t) (by omega))
      (hpres (1280 + t) (by omega)) i ctx]
    exact hb.2 t ht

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
    rw [hpk2, bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
  obtain ⟨hwf', hideal', hext⟩ :=
    K.hdr_scratch_pres hm0 hwf hideal fun u hu => hgOth u (by omega) (by omega)
  have hg5 : pk2.getD 5 0#64 = hdr.getD 1 0#64 := by
    rw [hpk2, bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by simp [hhL])]
  have hg6 : pk2.getD 6 0#64 = 0#64 := by rw [hpk2, bv64_getD_set_self _ _ _ (by simp [hhL])]
  refine ⟨hwf', hideal', hext, hgOth 2 (by omega) (by omega), hgOth 4 (by omega) (by omega),
    fun s _ => ⟨hgOth (64 + s) (by omega) (by omega), hgOth (128 + s) (by omega) (by omega),
      hgOth (192 + s) (by omega) (by omega)⟩,
    fun u _ _ => hgOth u (by omega) (by omega),
    by rw [hg5, hg6, hgOth 1 (by omega) (by omega)]; simp, fun i ctx => ?_⟩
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
  subst hhdr'
  obtain ⟨hspLe0, _, _, hstkWf0, _, _⟩ := K.stateWf_stacks hwf
  obtain ⟨hspLe1, hnh1, hns1, hstkWf1, hhypWf1, hstpWf1⟩ := K.stateWf_stacks hwf1
  let top := (hdr.getD 2 0#64).toNat - 1
  obtain ⟨⟨hg0, hg3, hg4, hgHyp, hgStp⟩, hg1, hg2, hg7, hgB, hgL, hgI, hgStkLt⟩ :=
    hdr_set3_powFinish_slots (hdr1 := hdr1) (sp1 := top) (v1 := rb) (v2 := rl) (v3 := newId)
      hh1L (by omega)
  have hnid01 : newId = 0#64 ∨ newId = 1#64 :=
    hnewId.elim Or.inl fun ⟨h, _⟩ => h ▸ (hstkWf0 top (by omega)).2
  have hwf' : K.StateWf unit
      (((hdr1.set (64 + top) rb).set (128 + top) rl).set (192 + top) newId) st1 :=
    K.stateWf_of_hdr_core hwf1 hg0 hg1 hg7
      ⟨by rw [hg2]; exact hspLe1, by rw [hg3]; exact hnh1, by rw [hg4]; exact hns1,
       fun s hs => by
         rw [hg2, hspEq1] at hs; rw [hg1]
         by_cases hlt : s < top
         · rw [(hgStkLt s hlt).1, (hgStkLt s hlt).2.1, (hgStkLt s hlt).2.2]
           exact hstkWf1 s (by rw [hspEq1]; exact hs)
         · rw [show s = top by omega, hgB, hgL, hgI]; exact ⟨hrBnd, hnid01⟩,
       fun h hh => by rw [hg3] at hh; rw [(hgHyp h).1, (hgHyp h).2, hg1]; exact hhypWf1 h hh,
       fun t ht => by rw [hg4] at ht; rw [(hgStp t).1, (hgStp t).2, hg1]; exact hstpWf1 t ht⟩
  have hext1' : K.Extends hdr1 st1
      (((hdr1.set (64 + top) rb).set (128 + top) rl).set (192 + top) newId) st1 :=
    K.extends_step_grow hg0 hg1 hg3 hg7 (by rw [hg4]; exact Nat.le_refl _)
      (fun h _ => hgHyp h) (fun t _ => hgStp t)
  have htopDen : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.stkDen i ctx (((hdr1.set (64 + top) rb).set (128 + top) rl).set (192 + top) newId) st1 top =
        (K.stkDen i ctx hdr st0 top) ^ exp :=
    fun i ctx => by unfold stkDen; rw [hgB, hgL]; exact hden i ctx
  have hideal' : K.IdealSound
      (((hdr1.set (64 + top) rb).set (128 + top) rl).set (192 + top) newId) st1 :=
    fun i ctx hhyps => by
      have hhyps1 : ∀ h < (hdr1.getD 3 0#64).toNat, K.hypDen i ctx hdr1 st1 h = 0 := fun h hh => by
        rw [← K.extends_hypDen hwf1 hm1 hm1 hext1' hwf' hh i ctx]
        exact hhyps h (by rw [hg3]; exact hh)
      have hb1 := hideal1 i ctx hhyps1
      have hb0 := hideal i ctx fun h hh => by
        rw [← K.extends_hypDen hwf hm0 hm1 hext1 hwf1 hh i ctx]
        exact hhyps1 h (by rw [(K.extends_ttop_nh hext1).2.1]; exact hh)
      refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
      · rw [hg2, hspEq1] at hs
        by_cases hlt : s < top
        · rw [(hgStkLt s hlt).2.2] at hid
          rw [K.extends_stkDen hwf1 hm1 hm1 hext1' hwf' (by rw [hspEq1]; exact hs)
            (hgStkLt s hlt).1 (hgStkLt s hlt).2.1 i ctx]
          exact hb1.1 s (by rw [hspEq1]; exact hs) hid
        · have hse : s = top := by omega
          rw [hse, hgI] at hid; rw [hse]
          rcases hnewId with rfl | ⟨rfl, hexpPos⟩
          · exact absurd hid (by decide)
          · rw [htopDen i ctx, hb0.1 top (by omega) hid]
            cases exp with | zero => omega | succ k => rw [Semiring.pow_succ, Semiring.mul_zero]
      · rw [hg4] at ht
        rw [K.extends_stepDen hwf1 hm1 hm1 hext1' hwf' ht (hgStp t).1 (hgStp t).2 i ctx]
        exact hb1.2 t ht
  exact ⟨hsp1, hwf', hideal', K.extends_trans hext1 hext1', hg2.trans hspEq1, hg4.trans hnsEq1,
    fun s hs => ⟨(hgStkLt s hs).1.trans (hstk1 s (by omega)).1,
      (hgStkLt s hs).2.1.trans (hstk1 s (by omega)).2.1,
      (hgStkLt s hs).2.2.trans (hstk1 s (by omega)).2.2⟩, htopDen⟩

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
  K.op_pow_finish (exp := exp.toNat) (by rw [hpkH1]; simp [hhL]) hm0 hm1 hwf hideal hwf1 hideal1
    hext1 hsp1 (by rw [hpkH1, bv64_getD_set_ne _ _ _ _ (by omega)])
    (by rw [hpkH1, bv64_getD_set_ne _ _ _ _ (by omega)])
    (fun s _ => ⟨by rw [hpkH1, bv64_getD_set_ne _ _ _ _ (by omega)],
      by rw [hpkH1, bv64_getD_set_ne _ _ _ _ (by omega)],
      by rw [hpkH1, bv64_getD_set_ne _ _ _ _ (by omega)]⟩)
    (by simpa using h1Bnd) (Or.inl rfl)
    (fun i ctx => by rw [hexp0, Semiring.pow_zero]; exact honeDen i ctx) hpkH4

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
  obtain ⟨hspLe, _, _, hstkWf0, _, _⟩ := K.stateWf_stacks hwf
  have h5Oth : ∀ u, u ≠ 10 → u ≠ 11 → u ≠ 12 → u ≠ 13 →
      pkH5.getD u 0#64 = pkH1.getD u 0#64 := fun u h10 h11 h12 h13 => by
    rw [hpkH5, bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
  obtain ⟨hwf5, hideal5, hext15⟩ := K.hdr_scratch_pres hm1 hwf1 hideal1
    fun u hu => h5Oth u (by omega) (by omega) (by omega) (by omega)
  have hext05 := K.extends_trans hext1 hext15
  have hg10 : pkH5.getD 10 0#64 = ttop := by
    rw [hpkH5, bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by simp [hpkH1, hhL])]
  have hg11 : pkH5.getD 11 0#64 = 1#64 := by
    rw [hpkH5, bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp [hpkH1, hhL])]
  have hg12 : pkH5.getD 12 0#64 = curB := by
    rw [hpkH5, bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp [hpkH1, hhL])]
  have hg13 : pkH5.getD 13 0#64 = curL := by
    rw [hpkH5, bv64_getD_set_self _ _ _ (by simp [hpkH1, hhL])]
  have hcurBnd : curB.toNat + curL.toNat ≤ (hdr.getD 1 0#64).toNat := by
    rw [hcbEq, hclEq]; exact (hstkWf0 ((hdr.getD 2 0#64).toNat - 1) (by omega)).1
  unfold opPowLoopExpr; dsimp only [op1, op2]
  refine wp_loop_inv (ts := [i64])
    (fun (e, ()) ml =>
      ∃ (hdrL : List (BitVec 64)) (stL : K.St),
        (K.WorkMem work unit.toNat hdrL stL ⋆ R) ml ∧
        K.StateWf unit.toNat hdrL stL ∧ K.IdealSound hdrL stL ∧ K.Extends hdr st0 hdrL stL ∧
        hdrL.getD 2 0#64 = hdr.getD 2 0#64 ∧ hdrL.getD 4 0#64 = hdr.getD 4 0#64 ∧
        CrpStkPres hdr hdrL (hdr.getD 2 0#64).toNat ∧
        (hdrL.getD 10 0#64).toNat + (hdrL.getD 11 0#64).toNat ≤ (hdrL.getD 1 0#64).toNat ∧
        (hdrL.getD 12 0#64).toNat + (hdrL.getD 13 0#64).toNat ≤ (hdrL.getD 1 0#64).toNat ∧
        (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
          K.sliceDen i ctx stL (hdrL.getD 10 0#64).toNat (hdrL.getD 11 0#64).toNat *
            (K.sliceDen i ctx stL (hdrL.getD 12 0#64).toNat (hdrL.getD 13 0#64).toNat) ^ e.toNat =
          (K.stkDen i ctx hdr st0 ((hdr.getD 2 0#64).toNat - 1)) ^ exp.toNat))
    (fun (e, ()) _ => e.toNat)
    (fun J hJ => ?_) (fun J (e, ()) ml hinv ih => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    refine hJ (exp, ()) m5 ⟨pkH5, st1, hwm5, hwf5, hideal5, hext05,
      by rw [h5Oth 2 (by omega) (by omega) (by omega) (by omega), hpkH1,
          bv64_getD_set_ne _ _ _ _ (by omega)],
      by rw [h5Oth 4 (by omega) (by omega) (by omega) (by omega), hpkH1,
          bv64_getD_set_ne _ _ _ _ (by omega)],
      fun s _ => ⟨by rw [h5Oth (64 + s) (by omega) (by omega) (by omega) (by omega), hpkH1,
          bv64_getD_set_ne _ _ _ _ (by omega)],
        by rw [h5Oth (128 + s) (by omega) (by omega) (by omega) (by omega), hpkH1,
          bv64_getD_set_ne _ _ _ _ (by omega)],
        by rw [h5Oth (192 + s) (by omega) (by omega) (by omega) (by omega), hpkH1,
          bv64_getD_set_ne _ _ _ _ (by omega)]⟩, ?_, ?_, fun i ctx => ?_⟩
    · rw [hg10, hg11, h5Oth 1 (by omega) (by omega) (by omega) (by omega)]
      simpa only [show (1#64 : BitVec 64).toNat = 1 from rfl] using h1Bnd
    · have httLe := (K.extends_ttop_nh hext1).1
      rw [hg12, hg13, h5Oth 1 (by omega) (by omega) (by omega) (by omega)]; omega
    · rw [hg10, hg11, hg12, hg13, show (1#64 : BitVec 64).toNat = 1 from rfl,
        honeDen i ctx, Semiring.one_mul,
        K.extends_sliceDen hwf hm0 hm1 hext1 hwf1 hcurBnd i ctx, hcbEq, hclEq]
      rfl
  · dsimp only [Blocks.get_here]
    rcases hinv with ⟨hdrL, stL, hwmL, hwfL, hidealL, hextL, hspL, hnsL, hstkL,
      hrBndL, hcBndL, hdenL⟩
    refine kit_wp_jnz_ugt (fun hePosL' => ?_) fun heLe0 => ?_
    · -- loop body: e > 0
      dsimp only [Arg.val] at hePosL'
      have hePosL : 0 < e.toNat := hePosL'
      refine kit_call_step hStep (work, unit, e, ())
        ⟨hdrL, stL, R, hwmL, hwfL, hidealL, hePosL, hrBndL, hcBndL,
         fun r hdrL2 stL2 memL2 hmL2 hstepPost => ?_⟩
      dsimp only
      refine kit_wp_jnz_eq
        (fun _ => by rw [wp_ret]; exact hQ 0#64 hdrL2 stL2 memL2 hmL2 (fun h => absurd rfl h))
        fun hrNe => ?_
      dsimp only [Arg.val] at hrNe
      refine kit_wp_step_lshr1_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
      obtain ⟨hwfL2, hidealL2, hextL2, hspL2, hnsL2, hstkL2, hrBndL2, hcBndL2, hstepDen⟩ :=
        hstepPost hrNe
      have hshr : (e >>> 1).toNat = e.toNat / 2 := by
        rw [BitVec.toNat_ushiftRight]; exact Nat.shiftRight_eq_div_pow e.toNat 1
      refine ih (e >>> 1, ()) memL2 (by dsimp only; rw [hshr]; omega)
        ⟨hdrL2, stL2, hmL2, hwfL2, hidealL2, K.extends_trans hextL hextL2,
          hspL2.trans hspL, hnsL2.trans hnsL,
          fun s hs => by
            have hsL : s < (hdrL.getD 2 0#64).toNat := by rw [hspL]; exact hs
            exact ⟨(hstkL2 s hsL).1.trans (hstkL s hs).1,
              (hstkL2 s hsL).2.1.trans (hstkL s hs).2.1,
              (hstkL2 s hsL).2.2.trans (hstkL s hs).2.2⟩,
          hrBndL2, hcBndL2, fun i ctx => by rw [hshr, hstepDen i ctx, hdenL i ctx]⟩
    · -- loop exit: e == 0
      dsimp only [Arg.val] at heLe0
      have he0 : e.toNat = 0 := by
        change e.toNat ≤ (0#64 : BitVec 64).toNat at heLe0; exact Nat.eq_zero_of_le_zero heLe0
      have hden0 : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
          K.sliceDen i ctx stL (hdrL.getD 10 0#64).toNat (hdrL.getD 11 0#64).toNat =
            (K.stkDen i ctx hdr st0 ((hdr.getD 2 0#64).toNat - 1)) ^ exp.toNat :=
        fun i ctx => by
          have hd := hdenL i ctx
          rw [he0, Semiring.pow_zero, Semiring.mul_one] at hd; exact hd
      obtain ⟨hhLL, hmL, RhL, hsepHL, hreL⟩ := K.splitHdr hwmL
      have hspLeL : sp.toNat ≤ 64 := hspEq.symm ▸ hspLe
      have hsp1L : 1 ≤ sp.toNat := hspEq.symm ▸ hsp1
      clear hwmL hwm5 hStep ih hcBndL hdenL he0 heLe0 hwf5 hideal5 hext15 hext05 h5Oth
        hwf1 hideal1 hext1 h1Bnd honeDen
      have hL10 := kit_hdr_lt hhLL (by decide : 10 < 2048)
      have hB : 64 + (sp.toNat - 1) < hdrL.length := by rw [hhLL]; omega
      refine kit_wp_add_sub_mul_add (kit_wp_mul_add
        (wp_load_array64 (i := 10) (kit_addr_mul8_imm work 10) hL10 hsepHL ?_))
      refine wp_store_array64
        (kit_addr_slot_sub work 64 1 sp (by decide) (by decide) hsp1L hspLeL)
        hB hsepHL fun m1 hm1 => ?_
      dsimp only [Arg.val] at hm1
      have hpk1_11 : 11 < (hdrL.set (64 + (sp.toNat - 1)) (hdrL[10]'hL10)).length :=
        kit_set_len (kit_hdr_lt hhLL (by decide))
      refine kit_wp_add_sub_mul_add (kit_wp_mul_add
        (wp_load_array64 (i := 11) (kit_addr_mul8_imm work 11) hpk1_11 hm1 ?_))
      refine wp_store_array64
        (kit_addr_slot_sub work 128 1 sp (by decide) (by decide) hsp1L hspLeL)
        (kit_set_len (by rw [hhLL]; omega)) hm1 fun m2 hm2 => ?_
      dsimp only [Arg.val] at hm2
      refine kit_wp_add_sub_mul_add (wp_store_array64
        (kit_addr_slot_sub work 192 1 sp (by decide) (by decide) hsp1L hspLeL)
        (kit_set_len (kit_set_len (by rw [hhLL]; omega))) hm2 fun mF hmF => ?_)
      rw [wp_ret]; dsimp only [Arg.val] at hmF
      have hg10L : hdrL[10]'hL10 = hdrL.getD 10 0#64 := bv64_getElem_getD0 hdrL hL10 rfl
      have hg11L : (hdrL.set (64 + (sp.toNat - 1)) (hdrL[10]'hL10))[11]'hpk1_11 =
          hdrL.getD 11 0#64 := by
        rw [bv64_getElem_getD0 _ hpk1_11 rfl, bv64_getD_set_ne _ _ _ _ (by omega)]
      have hpk3Eq :
          (((hdrL.set (64 + (sp.toNat - 1)) (hdrL[10]'hL10)).set (128 + (sp.toNat - 1))
              ((hdrL.set (64 + (sp.toNat - 1)) (hdrL[10]'hL10))[11]'hpk1_11)).set
            (192 + (sp.toNat - 1)) aid) =
          ((hdrL.set (64 + ((hdr.getD 2 0#64).toNat - 1)) (hdrL.getD 10 0#64)).set
            (128 + ((hdr.getD 2 0#64).toNat - 1)) (hdrL.getD 11 0#64)).set
            (192 + ((hdr.getD 2 0#64).toNat - 1)) aid := by
        rw [hg11L, hg10L, hspEq]
      have hwmF := hreL _ mF
        (kit_list_len_set (kit_list_len_set (kit_list_len_set hhLL))) hmF
      have hpost := K.op_pow_finish hhLL hm0 hmL hwf hideal hwfL hidealL hextL hsp1 hspL
        hnsL hstkL hrBndL (Or.inr ⟨haidEq, hexpPos⟩) hden0 hpk3Eq
      exact hQ 1#64 _ stL mF hwmF fun _ => hpost

/-! ## 3c. Shared `check_words` Mode 0 / Mode 1 / Mode 2 WP Proofs on `CrpRpnKit` -/

private theorem mode_sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m :=
  sep_cast h (by ac_rfl)

private theorem mode_sep_rejoin {W P Rt C R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ P ⋆ (Rt ⋆ C ⋆ R)) m) : (W ⋆ (Rt ⋆ (P ⋆ C ⋆ R))) m :=
  sep_cast h (by ac_rfl)

private theorem mode_sep_rejoin_c {W C Rt P R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ C ⋆ (Rt ⋆ P ⋆ R)) m) : (W ⋆ (Rt ⋆ (P ⋆ C ⋆ R))) m :=
  sep_cast h (by ac_rfl)

private theorem mode_sep_out {W P C R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ (P ⋆ C ⋆ R)) m) : (P ⋆ C ⋆ W ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem mode_sep_cert {W P Rt C R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ P ⋆ (Rt ⋆ C ⋆ R)) m) : (W ⋆ C ⋆ (Rt ⋆ P ⋆ R)) m :=
  sep_cast h (by ac_rfl)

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
  unfold checkWordsMode0Expr; dsimp only [op1, op2]
  refine kit_call_step hDiff (prob, pwords, work, unit, 2#64, ())
    ⟨hdr0, st0, ps, Rtail ⋆ array64 cert cs ⋆ R, hwm0, hpsL, hps58, hsp0, hwf0, hideal0,
     fun rD hdr1 st1 m2 hm2 hdiffP => ?_⟩
  dsimp only
  refine kit_wp_jnz_eq (fun _ => ?_) fun hrDNe => ?_
  · rw [wp_ret]
    obtain ⟨ws', hws'L, hmF⟩ := hRejoin hdr1 st1 (array64 prob ps ⋆ array64 cert cs ⋆ R) m2
      (mode_sep_rejoin hm2)
    exact hQ 0#64 ws' m2 hws'L (mode_sep_out hmF) (fun h => absurd h (by decide))
  · dsimp only [Arg.val] at hrDNe
    obtain ⟨_, _, _, _, hdiffDen⟩ := hdiffP hrDNe
    obtain ⟨hh1L, _, R1, hsep1, _⟩ := K.splitHdr (mode_sep_assoc_r hm2)
    have h1_128 := kit_hdr_lt hh1L (by decide : 128 < 2048)
    refine kit_wp_mul_add (wp_load_array64 (i := 128) (kit_addr_mul8_imm work 128) h1_128 hsep1 ?_)
    refine kit_wp_jnz_eq (fun hcLen0 => ?_) fun _ => ?_
    · rw [wp_ret]; dsimp only [Arg.val] at hcLen0
      have hlen0 : hdr1.getD 128 0#64 = 0#64 := by
        rw [← bv64_getElem_getD0 hdr1 h1_128 rfl]; exact hcLen0
      obtain ⟨ws', hws'L, hmF⟩ := hRejoin hdr1 st1 (array64 prob ps ⋆ array64 cert cs ⋆ R) m2
        (mode_sep_rejoin hm2)
      refine hQ 1#64 ws' m2 hws'L (mode_sep_out hmF) fun _ => hValid fun i ctx => ?_
      have hd := hdiffDen i ctx
      have hz : K.stkDen i ctx hdr1 st1 0 = 0 := by
        unfold stkDen
        simp only [Nat.add_zero, hlen0, show (0#64 : BitVec 64).toNat = 0 from rfl]
        exact K.sliceDen_zero i ctx st1 _
      rw [hz, show (2#64 : BitVec 64).toNat = 2 from rfl, ← probBody_wordStream] at hd
      exact crp_eq_of_sub_eq_zero hd.symm
    · rw [wp_ret]
      obtain ⟨ws', hws'L, hmF⟩ := hRejoin hdr1 st1 (array64 prob ps ⋆ array64 cert cs ⋆ R) m2
        (mode_sep_rejoin hm2)
      exact hQ 0#64 ws' m2 hws'L (mode_sep_out hmF) (fun h => absurd h (by decide))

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
  unfold checkWordsMode1Expr; dsimp only [op1, op2]
  refine kit_call_step hHyps (prob, pwords, work, unit, m, ())
    ⟨hdr0, st0, ps, Rtail ⋆ array64 cert cs ⋆ R, hwm0, hpsL, hps58, hp2, hm256,
     hsp0, hnh0, hns0, hwf0, hideal0, fun pos0 hdrH stH mH hmH hhypsP => ?_⟩
  dsimp only
  refine kit_wp_jnz_eq (fun _ => ?_) fun hposNe => ?_
  · rw [wp_ret]
    obtain ⟨ws', hws'L, hmF⟩ := hRejoin hdrH stH (array64 prob ps ⋆ array64 cert cs ⋆ R) mH
      (mode_sep_rejoin hmH)
    exact hQ 0#64 ws' mH hws'L (mode_sep_out hmF) (fun h => absurd h (by decide))
  · dsimp only [Arg.val] at hposNe
    obtain ⟨_, hwfH, hidealH, hspH, hnhH, hskipH, hhypsDenH⟩ := hhypsP hposNe
    have hmH_wf : K.MemWf unit.toNat stH := (K.splitHdr (mode_sep_assoc_r hmH)).2.1
    refine kit_call_step hDiff (prob, pwords, work, unit, pos0, ())
      ⟨hdrH, stH, ps, Rtail ⋆ array64 cert cs ⋆ R, hmH, hpsL, hps58, hspH, hwfH, hidealH,
       fun rD hdr1 st1 m2 hm2 hdiffP => ?_⟩
    dsimp only; clear hmH hwm0 hhypsP hposNe
    refine kit_wp_jnz_eq (fun _ => ?_) fun hrDNe => ?_
    · rw [wp_ret]
      obtain ⟨ws', hws'L, hmF⟩ := hRejoin hdr1 st1 (array64 prob ps ⋆ array64 cert cs ⋆ R) m2
        (mode_sep_rejoin hm2)
      exact hQ 0#64 ws' m2 hws'L (mode_sep_out hmF) (fun h => absurd h (by decide))
    · dsimp only [Arg.val] at hrDNe
      obtain ⟨hwf1, hideal1, hext1, hsp1, hdiffDen⟩ := hdiffP hrDNe
      have hm1_wf : K.MemWf unit.toNat st1 := (K.splitHdr (mode_sep_assoc_r hm2)).2.1
      have hwmC := mode_sep_cert hm2; clear hm2 hdiffP hrDNe
      refine kit_call_step_ret hCertEq (cert, cwords, work, unit, ())
        ⟨hdr1, st1, cs, Rtail ⋆ array64 prob ps ⋆ R, hwmC, hcsL, hcs58, hsp1, hwf1, hideal1,
         fun rC hdr2 st2 m3 hm3 hcertP => ?_⟩
      obtain ⟨ws', hws'L, hmF⟩ := hRejoin hdr2 st2 (array64 prob ps ⋆ array64 cert cs ⋆ R) m3
        (mode_sep_rejoin_c hm3)
      refine hQ rC ws' m3 hws'L (mode_sep_out hmF)
        fun hrC => hValid fun i ctx hhypsIn => ?_
      have hnh1 := (K.extends_ttop_nh hext1).2.1
      have hhyps1 : ∀ h < (hdr1.getD 3 0#64).toNat, K.hypDen i ctx hdr1 st1 h = 0 :=
        fun h hh => by
          rw [hnh1, hnhH] at hh
          rw [K.extends_hypDen hwfH hmH_wf hm1_wf hext1 hwf1 (by rw [hnhH]; exact hh) i ctx]
          exact hhypsDenH i ctx hhypsIn h hh
      have hd := hdiffDen i ctx
      rw [hcertP hrC i ctx hhyps1, ← hskipH] at hd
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
  unfold checkWordsMode2Expr; dsimp only [op1, op2]
  refine kit_call_step hHyps (prob, pwords, work, unit, nExprs, ())
    ⟨hdr0, st0, ps, Rtail ⋆ array64 cert cs ⋆ R, hwm0, hpsL, hps58, hp2, hm256,
     hsp0, hnh0, hns0, hwf0, hideal0, fun pos0 hdrH stH mH hmH hhypsP => ?_⟩
  dsimp only
  refine kit_wp_jnz_eq (fun _ => ?_) fun hposNe => ?_
  · rw [wp_ret]
    obtain ⟨ws', hws'L, hmF⟩ := hRejoin hdrH stH (array64 prob ps ⋆ array64 cert cs ⋆ R) mH
      (mode_sep_rejoin hmH)
    exact hQ 0#64 ws' mH hws'L (mode_sep_out hmF) (fun h => absurd h (by decide))
  · dsimp only [Arg.val] at hposNe
    obtain ⟨_, hwfH, hidealH, hspH, hnhH, _, hhypsDenH⟩ := hhypsP hposNe
    have hwmC := mode_sep_cert hmH; clear hmH hwm0 hhypsP hposNe
    refine kit_call_step_ret hCertUnsat (cert, cwords, work, unit, ())
      ⟨hdrH, stH, cs, Rtail ⋆ array64 prob ps ⋆ R, hwmC, hcsL, hcs58, hspH, hwfH, hidealH,
       fun rC hdr1 st1 m2 hm2 hunsatP => ?_⟩
    obtain ⟨ws', hws'L, hmF⟩ := hRejoin hdr1 st1 (array64 prob ps ⋆ array64 cert cs ⋆ R) m2
      (mode_sep_rejoin_c hm2)
    exact hQ rC ws' m2 hws'L (mode_sep_out hmF) fun hrC =>
      hValid hdrH stH hnhH hhypsDenH (hunsatP hrC)

end CrpRpnKit

/-! ## 4. Profile A (`BitVec 64`) `opNeg` / `opPow` Environment Adapters -/

public section

theorem bv64_has_opNeg {Γ : Env} (hNeg : Γ.Has "crp_bv64_op_neg" bv64OpNegSpec) :
    Γ.Has "crp_bv64_op_neg" bv64RpnKit.opNegSpec := by
  intro xs m Q X ⟨hdr, st, R, hm, hwf, hideal, hQ⟩
  refine hNeg xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    R, hm, hwf, (bv64RpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' tm' tc' m' hm' hpost =>
      hQ r hdr' ⟨st.pool, tm', tc', st.tmpMon, st.tmpCoef, st.ix, st.ix2⟩ m' hm' fun hr => ?_⟩
  obtain ⟨hsp1, hwf', hideal', hext', h2, h4, hstk, hden⟩ := hpost hr
  exact ⟨hsp1, hwf', (bv64RpnKit_ideal_iff _ _).mpr hideal', hext', h2, h4, hstk,
    fun _ ctx => hden ctx⟩

theorem bv64_has_powStep {Γ : Env} (hStep : Γ.Has "crp_bv64_pow_step" bv64PowStepSpec) :
    Γ.Has "crp_bv64_pow_step" bv64RpnKit.powStepSpec := by
  intro xs m Q X ⟨hdr, st, R, hm, hwf, hideal, hePos, hrBnd, hcBnd, hQ⟩
  refine hStep xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    R, hm, hwf, (bv64RpnKit_ideal_iff hdr st).mp hideal, hePos, hrBnd, hcBnd,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hpost =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2, h4, hstk, hr', hc', hden⟩ := hpost hr
  exact ⟨hwf', (bv64RpnKit_ideal_iff _ _).mpr hideal', hext', h2, h4, hstk, hr', hc',
    fun _ ctx => hden ctx⟩

theorem bv64_has_opPow {Γ : Env} (hPow : Γ.Has "crp_bv64_op_pow" bv64OpPowSpec) :
    Γ.Has "crp_bv64_op_pow" bv64RpnKit.opPowSpec := by
  intro xs m Q X ⟨hdr, st, R, hm, hwf, hideal, hQ⟩
  refine hPow xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    R, hm, hwf, (bv64RpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hpost =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hr => ?_⟩
  obtain ⟨hsp1, hwf', hideal', hext', h2, h4, hstk, hden⟩ := hpost hr
  exact ⟨hsp1, hwf', (bv64RpnKit_ideal_iff _ _).mpr hideal', hext', h2, h4, hstk,
    fun _ ctx => hden ctx⟩

theorem bv64_has_loadHyps {Γ : Env} (h : Γ.Has "crp_bv64_load_hyps" bv64LoadHypsSpec) :
    Γ.Has "crp_bv64_load_hyps" bv64RpnKit.loadHypsSpec := by
  intro xs m Q X ⟨hdr, st, ps, R, hm, h1, h2, h3, h4, h5, h6, h7, hwf, hideal, hQ⟩
  refine h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    ps, R, hm, h1, h2, h3, h4, h5, h6, h7, hwf, (bv64RpnKit_ideal_iff hdr st).mp hideal,
    fun pos hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hp =>
      hQ pos hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hpos => ?_⟩
  obtain ⟨a, hwf', hideal', b, c, d, e⟩ := hp hpos
  exact ⟨a, hwf', (bv64RpnKit_ideal_iff _ _).mpr hideal', b, c, d, fun _ ctx => e ctx⟩

theorem bv64_has_evalDiff {Γ : Env} (h : Γ.Has "crp_bv64_eval_diff" bv64EvalDiffSpec) :
    Γ.Has "crp_bv64_eval_diff" bv64RpnKit.evalDiffSpec := by
  intro xs m Q X ⟨hdr, st, ps, R, hm, h1, h2, h3, hwf, hideal, hQ⟩
  refine h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    ps, R, hm, h1, h2, h3, hwf, (bv64RpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hp =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2', hden⟩ := hp hr
  exact ⟨hwf', (bv64RpnKit_ideal_iff _ _).mpr hideal', hext', h2', fun _ ctx => hden ctx⟩

theorem bv64_has_checkCertEq {Γ : Env} (h : Γ.Has "crp_bv64_check_cert_eq" bv64CheckCertEqSpec) :
    Γ.Has "crp_bv64_check_cert_eq" bv64RpnKit.checkCertEqSpec := by
  intro xs m Q X ⟨hdr, st, cs, R, hm, h1, h2, h3, hwf, hideal, hQ⟩
  exact h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    cs, R, hm, h1, h2, h3, hwf, (bv64RpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hp =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hr _ ctx => hp hr ctx⟩

theorem bv64_has_checkCertUnsat {Γ : Env}
    (h : Γ.Has "crp_bv64_check_cert_unsat" bv64CheckCertUnsatSpec) :
    Γ.Has "crp_bv64_check_cert_unsat"
      (bv64RpnKit.checkCertUnsatSpec fun hdr st =>
        ∀ ctx : Context (BitVec 64),
          (∀ j < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr st.pool st.tmon st.tcoef j = 0#64) →
          False) := by
  intro xs m Q X ⟨hdr, st, cs, R, hm, h1, h2, h3, hwf, hideal, hQ⟩
  exact h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    cs, R, hm, h1, h2, h3, hwf, (bv64RpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hp =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' hp⟩

end

end LeanQbe.T.Examples.GrindCheckers.CommRing
