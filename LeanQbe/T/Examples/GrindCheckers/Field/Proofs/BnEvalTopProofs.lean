/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Field.Spec
public import LeanQbe.T.Examples.GrindCheckers.Field.Program
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.Helpers
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64EvalProofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64TopProofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64DriverProofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.BnGcdReduceProofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.BnArithProofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.BnEvalTagsProofs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.WPLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# Top-Level WP Proofs for `frat_bn_eval_expr` and `frat_eval_bn`
(`GrindCheckers.Field.Proofs.BnEvalTopProofs`)

Completes the remaining RPN tag steps (`0/1`, `2/3`, `6/7`), proves the BigNum RPN evaluator
loop theorem `frat_bn_eval_expr_wp`, and proves the arbitrary-precision Mode-0 fallback driver
`frat_eval_bn_wp` (`framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Field.Proofs

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.ProofUtil
open LeanQbe.T.Native
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.GrindCheckers.Field
open LeanQbe.T.Examples.GrindCheckers.Field.Wire
open LeanQbe.T.Examples.GrindCheckers.Field.Spec

/-! ## 1. `Arg`-Generic Call Wrapper & Arithmetic Helpers -/

public theorem frat_bn_eval_expr_call_wp {Γ : Env}
    (hCallee : Γ.Has "frat_bn_eval_expr" fratBnEvalExprSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {wordsPtr nWords nOps stkPtr workPtr : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (wXs lhsSave stkXs : List (BitVec 64)) {R : Mem 64 → Prop}
    (hnW : nWords.val.toNat = wXs.length)
    (hfit : 8 * wXs.length ≤ 2 ^ 64)
    (hlhs : lhsSave.length = 99) (hstk : stkXs.length = 6336)
    (hm : (array64 wordsPtr.val wXs ⋆ array64 workPtr.val lhsSave ⋆
      bnScrAny (workPtr.val + 792#64) ⋆ array64 stkPtr.val stkXs ⋆ R) m)
    (hk : ∀ rc stkXs' m',
      stkXs'.length = 6336 →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∃ q : Rat,
        runRpnRat nOps.val.toNat nWords.val.toNat (limbsVal wXs) [] = some q ∧
        BnSlotInv (stkXs'.extract 0 99) q) →
      (array64 wordsPtr.val wXs ⋆ array64 workPtr.val lhsSave ⋆
        bnScrAny (workPtr.val + 792#64) ⋆ array64 stkPtr.val stkXs' ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "frat_bn_eval_expr"
      (wordsPtr, nWords, nOps, stkPtr, workPtr, ()) k) m :=
  ⟨fun res m' => wp Γ Q X (k res) m', X,
    hCallee _ m _ _ ⟨wXs, lhsSave, stkXs, R, hnW, hfit, hlhs, hstk, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem rat_add_neg_sub (a b : Rat) : a + -b = a - b := by
  simp only [Rat.add_def, Rat.sub_def, Rat.neg_num, Rat.neg_den, Int.neg_mul, Int.sub_eq_add_neg]

private theorem bv64_toInt_nonneg_msb0 (ew : BitVec 64) (h : ew >>> 63#64 = 0#64) :
    0 ≤ ew.toInt := by
  have ht := congrArg BitVec.toNat h
  change (ew >>> (63#64 : BitVec 64).toNat).toNat = 0 at ht
  rw [BitVec.toNat_ushiftRight, show (63#64 : BitVec 64).toNat = 63 from rfl,
    Nat.shiftRight_eq_div_pow] at ht
  have hlt : ew.toNat < 2 ^ 63 := (Nat.div_eq_zero_iff.mp ht).resolve_left (by decide)
  rw [BitVec.toInt_eq_toNat_cond]
  simp [show 2 * ew.toNat < 2 ^ 64 by omega]

/-! ## 2. Tag Proofs (`0/1`, `2/3`, `6/7`) for `frat_bn_eval_expr` -/

private theorem bn_eval_tag01_wp {Γ : Env}
    (hAdd : Γ.Has "frat_bn_add" fratBnAddSpec)
    {Q : Post [i64]} {X : XPost}
    {wXs lhsSave stk : List (BitVec 64)}
    {wordsPtr stkPtr workPtr pos pos1 sp ld tag : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {rstk : List Rat}
    {Js : Cont [i64, i64]}
    {rest : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hposLt : pos.toNat < wXs.length) (hwLen : wXs.length < 2 ^ 64)
    (hlhsL : lhsSave.length = 99)
    (hpos1 : pos1 = pos + 1#64) (hld : ld = wXs[pos.toNat]!) (htag : tag = ld &&& 255#64)
    (hinv : BnStackInv stk sp.toNat rstk)
    (hm : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk R ml)
    (hExit : BnExitOk Q wordsPtr stkPtr workPtr wXs lhsSave R)
    (hJs : BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js)
    (hRest : tag ≠ 0#64 → tag ≠ 1#64 →
      ∀ (J' : Cont [i64, i64]),
        BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R
          (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk J' →
        wp Γ Q X (rest (J', ())) ml) :
    wp Γ Q X
      (Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
        Expr.let_ (op2 (.cmp .ult i64 Ty.bool) (Arg.var sp) (Arg.imm 2#64)) fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
          (Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "frat_bn_add"
              (Arg.var stkPtr, Arg.var sp, Arg.var workPtr, ()) fun prc =>
            Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var prc.fst) (Arg.imm 0#64)) fun pz =>
            Expr.jnz (Arg.var pz.fst) (Expr.ret (Arg.imm 0#64, ()))
              (Expr.let_ (op2 (.sub i64) (Arg.var sp) (Arg.imm 1#64)) fun psp =>
               Expr.jump Js (Arg.var pos1, Arg.var psp.fst, ()))) Blocks.nil)
          fun Jadd =>
          Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var tag) (Arg.imm 1#64)) fun peq1 =>
          Expr.jnz (Arg.var peq1.fst)
            (Expr.let_ (op2 (.sub i64) (Arg.var sp) (Arg.imm 1#64)) fun p =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 99#64) (Arg.var p.fst)) fun p =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 8#64) (Arg.var p.fst)) fun p =>
             Expr.let_ (op2 (.add i64) (Arg.var stkPtr) (Arg.var p.fst)) fun ptop =>
             Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
               Expr.jump Jadd.fst ()) Blocks.nil)
             fun Jneg =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p1 =>
             Expr.let_ (op2 (.add i64) (Arg.var ptop.fst) (Arg.var p1.fst)) fun p2 =>
             Expr.load i64 (Arg.var p2.fst) fun ldn =>
             Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var ldn) (Arg.imm 0#64)) fun p3 =>
             Expr.jnz (Arg.var p3.fst)
               (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p4 =>
                Expr.let_ (op2 (.add i64) (Arg.var ptop.fst) (Arg.var p4.fst)) fun p5 =>
                Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p6 =>
                Expr.let_ (op2 (.add i64) (Arg.var ptop.fst) (Arg.var p6.fst)) fun p7 =>
                Expr.load i64 (Arg.var p7.fst) fun lds =>
                Expr.let_ (op2 (.sub i64) (Arg.imm 1#64) (Arg.var lds)) fun p8 =>
                Expr.store (Arg.var p8.fst) (Arg.var p5.fst) (Expr.jump Jneg.fst ()))
               (Expr.jump Jneg.fst ()))
            (Expr.jump Jadd.fst ()))) Blocks.nil)
      fun J01 =>
      Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var tag) (Arg.imm 0#64)) fun p0 =>
      Expr.jnz (Arg.var p0.fst) (Expr.jump J01.fst ())
        (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var tag) (Arg.imm 1#64)) fun p1 =>
         Expr.jnz (Arg.var p1.fst) (Expr.jump J01.fst ())
           (Expr.group
             (fun _ => Blocks.cons
               (fun (p : Tup Val [i64, i64]) =>
                 Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ()))
               Blocks.nil)
             rest))) ml := by
  intro ⟨J01, ⟨⟩⟩ ⟨hJ01, _⟩
  have hRun : (tag = 0#64 ∨ tag = 1#64) → J01 () ml := by
    intro htag01
    apply hJ01 () ml
    refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
    · intro hspB
      dsimp only [Arg.val, CmpOp.evalBits] at hspB
      have hsp2 : 2 ≤ sp.toNat := by
        have h := of_decide_eq_false hspB
        rw [show (2#64 : BitVec 64).toNat = 2 from rfl] at h; omega
      rcases h0 : rstk with _ | ⟨b, _ | ⟨a, restR⟩⟩
      · exfalso; have := hinv.2.2.1; rw [h0] at this; simp at this; omega
      · exfalso; have := hinv.2.2.1; rw [h0] at this; simp at this; omega
      have hinvBA : BnStackInv stk sp.toNat (b :: a :: restR) := by simpa [h0] using hinv
      have hsub1 : (sp - 1#64).toNat = sp.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, show (1#64).toNat = 1 from rfl]; omega)]
        rfl
      intro ⟨Jadd, ⟨⟩⟩ ⟨hJadd, _⟩
      let target : Rat := if tag = 1#64 then -b else b
      have hDoAdd : ∀ (stk' : List (BitVec 64)) (ml' : Mem 64),
          stk'.length = 6336 →
          BnStackInv stk' sp.toNat (target :: a :: restR) →
          BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk' R ml' →
          Jadd () ml' := by
        intro stk' ml' _ hinv' hm'
        apply hJadd () ml'
        have hmCall : (array64 stkPtr stk' ⋆ array64 workPtr lhsSave ⋆
            bnScrAny (workPtr + 792#64) ⋆ (array64 wordsPtr wXs ⋆ R)) ml' := by
          unfold BnEvalMem at hm'; framecalc using hm'
        apply frat_bn_add_fn_call_wp hAdd stk' lhsSave target a restR
          (by dsimp [Arg.val]; exact hsp2) (by dsimp [Arg.val]; exact hinv') hlhsL
          (by dsimp [Arg.val]; exact hmCall)
        intro rc stk'' m'' hlen'' hrc hinv'' hm''
        dsimp only [Arg.val] at hinv'' hm''
        have hm''Out : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk'' R m'' := by
          unfold BnEvalMem; framecalc using hm''
        refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
        · intro _; rw [wp_ret]; exact hExit stk'' m'' hlen'' hm''Out
        · intro hrcNzB
          dsimp only [Arg.val, CmpOp.evalBits] at hrcNzB
          have hrc1 : rc = 1#64 :=
            hrc.elim (fun h0 => absurd h0 (of_decide_eq_false hrcNzB)) id
          have hinv2 := hinv'' hrc1
          rw [← hsub1] at hinv2
          refine wp_step_sub_i64 ?_; rw [wp_jump]
          dsimp only [vals, Arg.val]
          have hpos1N : pos1.toNat = pos.toNat + 1 := by
            rw [hpos1, BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
          have hw : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) = ld.toNat := by
            rw [limbsVal_drop_mask64 hposLt, hld]
          have hres : a + target = if tag = 1#64 then a - b else a + b := by
            dsimp only [target]
            by_cases h1 : tag = 1#64
            · simp [h1, rat_add_neg_sub]
            · simp [h1]
          have hstep : stepRpnRat (wXs.length - pos.toNat)
              (limbsVal wXs >>> (64 * pos.toNat)) rstk =
              some (wXs.length - pos1.toNat, limbsVal wXs >>> (64 * pos1.toNat),
                (a + target) :: restR) := by
            rw [h0, hres]
            rcases htag01 with heq0 | heq1
            · have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 0 := by
                rw [hw]; have := congrArg BitVec.toNat heq0; rw [htag] at this
                simpa [BitVec.toNat_and] using this
              have hne1 : tag ≠ 1#64 := by rw [heq0]; decide
              rw [ite_eq_right hne1, stepRpnRat_tag0 (by omega) htagW, hpos1N, nat_shift_drop_one,
                show wXs.length - (pos.toNat + 1) = wXs.length - pos.toNat - 1 by omega]
            · have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 1 := by
                rw [hw]; have := congrArg BitVec.toNat heq1; rw [htag] at this
                simpa [BitVec.toNat_and] using this
              rw [ite_eq_left heq1, stepRpnRat_tag1 (by omega) htagW, hpos1N, nat_shift_drop_one,
                show wXs.length - (pos.toNat + 1) = wXs.length - pos.toNat - 1 by omega]
          exact hJs pos1 (sp - 1#64) stk'' _ _ _ m'' (by omega) hlen'' hinv2 hstep rfl rfl hm''Out
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · intro heq1B
        dsimp only [Arg.val, CmpOp.evalBits] at heq1B
        have heq1 : tag = 1#64 := of_decide_eq_true heq1B
        refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_
        refine wp_step_add_i64 ?_
        refine bn_neg_top_wp (by omega) (by dsimp [Arg.val]) hinvBA hm ?_
        intro stk' ml' hlen' hinv' hm'
        rw [wp_jump]
        have htgt : target = -b := by dsimp only [target]; rw [ite_eq_left heq1]
        exact hDoAdd stk' ml' hlen' (by rwa [htgt]) hm'
      · intro hne1B
        dsimp only [Arg.val, CmpOp.evalBits] at hne1B
        have hne1 : tag ≠ 1#64 := of_decide_eq_false hne1B
        rw [wp_jump]
        have htgt : target = b := by dsimp only [target]; rw [ite_eq_right hne1]
        exact hDoAdd stk ml hinv.1 (by rwa [htgt]) hm
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro heq0B
    dsimp only [Arg.val, CmpOp.evalBits] at heq0B
    rw [wp_jump]; exact hRun (Or.inl (of_decide_eq_true heq0B))
  · intro hne0B
    dsimp only [Arg.val, CmpOp.evalBits] at hne0B
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro heq1B
      dsimp only [Arg.val, CmpOp.evalBits] at heq1B
      rw [wp_jump]; exact hRun (Or.inr (of_decide_eq_true heq1B))
    · intro hne1B
      dsimp only [Arg.val, CmpOp.evalBits] at hne1B
      exact bn_wp_forward_join2 hJs
        (hRest (of_decide_eq_false hne0B) (of_decide_eq_false hne1B))

private theorem bn_eval_tag23_wp {Γ : Env}
    (hSwap : Γ.Has "frat_bn_swap_num_den" fratBnSwapNumDenSpec)
    (hMul : Γ.Has "frat_bn_mul" fratBnMulSpec)
    {Q : Post [i64]} {X : XPost}
    {wXs lhsSave stk : List (BitVec 64)}
    {wordsPtr stkPtr workPtr scrT2 pos pos1 sp ld tag : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {rstk : List Rat}
    {Js : Cont [i64, i64]}
    {rest : Expr Val Cont [i64]}
    (hposLt : pos.toNat < wXs.length) (hwLen : wXs.length < 2 ^ 64)
    (hlhsL : lhsSave.length = 99) (hscrT2 : scrT2 = (workPtr + 792#64) + 2400#64)
    (hpos1 : pos1 = pos + 1#64) (hld : ld = wXs[pos.toNat]!) (htag : tag = ld &&& 255#64)
    (hinv : BnStackInv stk sp.toNat rstk)
    (hm : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk R ml)
    (hExit : BnExitOk Q wordsPtr stkPtr workPtr wXs lhsSave R)
    (hJs : BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js)
    (hRest : tag ≠ 2#64 → tag ≠ 3#64 → wp Γ Q X rest ml) :
    wp Γ Q X
      (Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
        Expr.let_ (op2 (.cmp .ult i64 Ty.bool) (Arg.var sp) (Arg.imm 2#64)) fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
          (Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "frat_bn_mul"
              (Arg.var stkPtr, Arg.var sp, Arg.var workPtr, ()) fun prc =>
            Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var prc.fst) (Arg.imm 0#64)) fun pz =>
            Expr.jnz (Arg.var pz.fst) (Expr.ret (Arg.imm 0#64, ()))
              (Expr.let_ (op2 (.sub i64) (Arg.var sp) (Arg.imm 1#64)) fun psp =>
               Expr.jump Js (Arg.var pos1, Arg.var psp.fst, ()))) Blocks.nil)
          fun Jmul =>
          Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var tag) (Arg.imm 3#64)) fun peq3 =>
          Expr.jnz (Arg.var peq3.fst)
            (Expr.let_ (op2 (.sub i64) (Arg.var sp) (Arg.imm 1#64)) fun p =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 99#64) (Arg.var p.fst)) fun p =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 8#64) (Arg.var p.fst)) fun p =>
             Expr.let_ (op2 (.add i64) (Arg.var stkPtr) (Arg.var p.fst)) fun ptop =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p1 =>
             Expr.let_ (op2 (.add i64) (Arg.var ptop.fst) (Arg.var p1.fst)) fun p2 =>
             Expr.load i64 (Arg.var p2.fst) fun ldn =>
             Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var ldn) (Arg.imm 0#64)) fun p3 =>
             Expr.jnz (Arg.var p3.fst) (Expr.ret (Arg.imm 0#64, ()))
               (Expr.call (as := [i64, i64]) (bs := []) "frat_bn_swap_num_den"
                 (Arg.var ptop.fst, Arg.var scrT2, ()) fun _ =>
                Expr.jump Jmul.fst ()))
            (Expr.jump Jmul.fst ()))) Blocks.nil)
      fun J23 =>
      Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var tag) (Arg.imm 2#64)) fun p2 =>
      Expr.jnz (Arg.var p2.fst) (Expr.jump J23.fst ())
        (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var tag) (Arg.imm 3#64)) fun p3 =>
         Expr.jnz (Arg.var p3.fst) (Expr.jump J23.fst ()) rest)) ml := by
  intro ⟨J23, ⟨⟩⟩ ⟨hJ23, _⟩
  have hRun : (tag = 2#64 ∨ tag = 3#64) → J23 () ml := by
    intro htag23
    apply hJ23 () ml
    refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
    · intro hspB
      dsimp only [Arg.val, CmpOp.evalBits] at hspB
      have hsp2 : 2 ≤ sp.toNat := by
        have h := of_decide_eq_false hspB
        rw [show (2#64 : BitVec 64).toNat = 2 from rfl] at h; omega
      rcases h0 : rstk with _ | ⟨b, _ | ⟨a, restR⟩⟩
      · exfalso; have := hinv.2.2.1; rw [h0] at this; simp at this; omega
      · exfalso; have := hinv.2.2.1; rw [h0] at this; simp at this; omega
      have hinvBA : BnStackInv stk sp.toNat (b :: a :: restR) := by simpa [h0] using hinv
      have hsub1 : (sp - 1#64).toNat = sp.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, show (1#64).toNat = 1 from rfl]; omega)]
        rfl
      intro ⟨Jmul, ⟨⟩⟩ ⟨hJmul, _⟩
      let target : Rat := if tag = 3#64 then b⁻¹ else b
      have hDoMul : ∀ (stk' : List (BitVec 64)) (ml' : Mem 64),
          stk'.length = 6336 →
          (tag = 3#64 → b ≠ 0) →
          BnStackInv stk' sp.toNat (target :: a :: restR) →
          BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk' R ml' →
          Jmul () ml' := by
        intro stk' ml' _ hbnz hinv' hm'
        apply hJmul () ml'
        have hmCall : (array64 stkPtr stk' ⋆ array64 workPtr lhsSave ⋆
            bnScrAny (workPtr + 792#64) ⋆ (array64 wordsPtr wXs ⋆ R)) ml' := by
          unfold BnEvalMem at hm'; framecalc using hm'
        apply frat_bn_mul_fn_call_wp hMul stk' lhsSave target a restR
          (by dsimp [Arg.val]; exact hsp2) (by dsimp [Arg.val]; exact hinv') hlhsL
          (by dsimp [Arg.val]; exact hmCall)
        intro rc stk'' m'' hlen'' hrc hinv'' hm''
        dsimp only [Arg.val] at hinv'' hm''
        have hm''Out : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk'' R m'' := by
          unfold BnEvalMem; framecalc using hm''
        refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
        · intro _; rw [wp_ret]; exact hExit stk'' m'' hlen'' hm''Out
        · intro hrcNzB
          dsimp only [Arg.val, CmpOp.evalBits] at hrcNzB
          have hrc1 : rc = 1#64 :=
            hrc.elim (fun h0 => absurd h0 (of_decide_eq_false hrcNzB)) id
          have hinv2 := hinv'' hrc1
          rw [← hsub1] at hinv2
          refine wp_step_sub_i64 ?_; rw [wp_jump]
          dsimp only [vals, Arg.val]
          have hpos1N : pos1.toNat = pos.toNat + 1 := by
            rw [hpos1, BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
          have hw : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) = ld.toNat := by
            rw [limbsVal_drop_mask64 hposLt, hld]
          have hres : a * target = if tag = 3#64 then a / b else a * b := by
            dsimp only [target]
            by_cases h3 : tag = 3#64
            · simp [h3, Rat.div_def]
            · simp [h3]
          have hstep : stepRpnRat (wXs.length - pos.toNat)
              (limbsVal wXs >>> (64 * pos.toNat)) rstk =
              some (wXs.length - pos1.toNat, limbsVal wXs >>> (64 * pos1.toNat),
                (a * target) :: restR) := by
            rw [h0, hres]
            rcases htag23 with heq2 | heq3
            · have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 2 := by
                rw [hw]; have := congrArg BitVec.toNat heq2; rw [htag] at this
                simpa [BitVec.toNat_and] using this
              have hne3 : tag ≠ 3#64 := by rw [heq2]; decide
              rw [ite_eq_right hne3, stepRpnRat_tag2 (by omega) htagW, hpos1N, nat_shift_drop_one,
                show wXs.length - (pos.toNat + 1) = wXs.length - pos.toNat - 1 by omega]
            · have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 3 := by
                rw [hw]; have := congrArg BitVec.toNat heq3; rw [htag] at this
                simpa [BitVec.toNat_and] using this
              rw [ite_eq_left heq3, stepRpnRat_tag3 (by omega) htagW (hbnz heq3), hpos1N,
                nat_shift_drop_one,
                show wXs.length - (pos.toNat + 1) = wXs.length - pos.toNat - 1 by omega]
          exact hJs pos1 (sp - 1#64) stk'' _ _ _ m'' (by omega) hlen'' hinv2 hstep rfl rfl hm''Out
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · intro heq3B
        dsimp only [Arg.val, CmpOp.evalBits] at heq3B
        have heq3 : tag = 3#64 := of_decide_eq_true heq3B
        refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_
        refine wp_step_add_i64 ?_
        refine bn_inv_top_wp hSwap (by omega) (by dsimp [Arg.val]) hscrT2 hinvBA hm hExit ?_
        intro stk' ml' hbNz hlen' hinv' hm'
        rw [wp_jump]
        have htgt : target = b⁻¹ := by dsimp only [target]; rw [ite_eq_left heq3]
        exact hDoMul stk' ml' hlen' (fun _ => hbNz) (by rwa [htgt]) hm'
      · intro hne3B
        dsimp only [Arg.val, CmpOp.evalBits] at hne3B
        have hne3 : tag ≠ 3#64 := of_decide_eq_false hne3B
        rw [wp_jump]
        have htgt : target = b := by dsimp only [target]; rw [ite_eq_right hne3]
        exact hDoMul stk ml hinv.1 (fun h => absurd h hne3) (by rwa [htgt]) hm
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro heq2B
    dsimp only [Arg.val, CmpOp.evalBits] at heq2B
    rw [wp_jump]; exact hRun (Or.inl (of_decide_eq_true heq2B))
  · intro hne2B
    dsimp only [Arg.val, CmpOp.evalBits] at hne2B
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro heq3B
      dsimp only [Arg.val, CmpOp.evalBits] at heq3B
      rw [wp_jump]; exact hRun (Or.inr (of_decide_eq_true heq3B))
    · intro hne3B
      dsimp only [Arg.val, CmpOp.evalBits] at hne3B
      exact hRest (of_decide_eq_false hne2B) (of_decide_eq_false hne3B)

private theorem bn_eval_tag67_wp {Γ : Env}
    (hSwap : Γ.Has "frat_bn_swap_num_den" fratBnSwapNumDenSpec)
    (hPow : Γ.Has "frat_bn_pow" fratBnPowSpec)
    {Q : Post [i64]} {X : XPost}
    {wXs lhsSave stk : List (BitVec 64)}
    {wordsPtr nWords stkPtr workPtr scrT2 pos pos1 sp ld tag : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {rstk : List Rat}
    {Js : Cont [i64, i64]}
    (hposLt : pos.toNat < wXs.length) (hwLen : wXs.length < 2 ^ 64)
    (hnWords : nWords.toNat = wXs.length)
    (hlhsL : lhsSave.length = 99) (hscrT2 : scrT2 = (workPtr + 792#64) + 2400#64)
    (hpos1 : pos1 = pos + 1#64) (hld : ld = wXs[pos.toNat]!) (htag : tag = ld &&& 255#64)
    (hinv : BnStackInv stk sp.toNat rstk)
    (hm : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk R ml)
    (hExit : BnExitOk Q wordsPtr stkPtr workPtr wXs lhsSave R)
    (hJs : BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js) :
    wp Γ Q X
      (Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
        Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var sp) (Arg.imm 0#64)) fun p0 =>
        Expr.jnz (Arg.var p0.fst) (Expr.ret (Arg.imm 0#64, ()))
          (Expr.let_ (op2 (.cmp .uge i64 Ty.bool) (Arg.var pos1) (Arg.var nWords)) fun p1 =>
           Expr.jnz (Arg.var p1.fst) (Expr.ret (Arg.imm 0#64, ()))
             (Expr.let_ (op2 (.mul i64) (Arg.var pos1) (Arg.imm 8#64)) fun p2 =>
              Expr.let_ (op2 (.add i64) (Arg.var wordsPtr) (Arg.var p2.fst)) fun p3 =>
              Expr.load i64 (Arg.var p3.fst) fun ld_ew =>
              Expr.let_ (op2 (.add i64) (Arg.var pos1) (Arg.imm 1#64)) fun ppos2 =>
              Expr.let_ (op2 (.sub i64) (Arg.var sp) (Arg.imm 1#64)) fun p4 =>
              Expr.let_ (op2 (.mul i64) (Arg.imm 99#64) (Arg.var p4.fst)) fun p5 =>
              Expr.let_ (op2 (.mul i64) (Arg.imm 8#64) (Arg.var p5.fst)) fun p6 =>
              Expr.let_ (op2 (.add i64) (Arg.var stkPtr) (Arg.var p6.fst)) fun ptop =>
              Expr.group (fun _ => Blocks.cons (fun (pew : Tup Val [i64]) =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "frat_bn_pow"
                  (Arg.var ptop.fst, Arg.var pew.fst, Arg.var workPtr, ()) fun prc =>
                Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var prc.fst) (Arg.imm 0#64)) fun pz =>
                Expr.jnz (Arg.var pz.fst) (Expr.ret (Arg.imm 0#64, ()))
                  (Expr.jump Js (Arg.var ppos2.fst, Arg.var sp, ()))) Blocks.nil)
              fun Jpow =>
              Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var tag) (Arg.imm 7#64)) fun peq7 =>
              Expr.jnz (Arg.var peq7.fst)
                (Expr.let_ (op1 (.sext 32 64) (Arg.imm 63#32)) fun psh =>
                 Expr.let_ (op2 (.lshr i64) (Arg.var ld_ew) (Arg.var psh.fst)) fun pmsb =>
                 Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var pmsb.fst) (Arg.imm 0#64)) fun pnz =>
                 Expr.jnz (Arg.var pnz.fst)
                   (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p7 =>
                    Expr.let_ (op2 (.add i64) (Arg.var ptop.fst) (Arg.var p7.fst)) fun p8 =>
                    Expr.load i64 (Arg.var p8.fst) fun ldn =>
                    Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var ldn) (Arg.imm 0#64)) fun pn0 =>
                    Expr.jnz (Arg.var pn0.fst) (Expr.ret (Arg.imm 0#64, ()))
                      (Expr.call (as := [i64, i64]) (bs := []) "frat_bn_swap_num_den"
                        (Arg.var ptop.fst, Arg.var scrT2, ()) fun _ =>
                       Expr.let_ (op2 (.sub i64) (Arg.imm 0#64) (Arg.var ld_ew)) fun pneg_ew =>
                       Expr.jump Jpow.fst (Arg.var pneg_ew.fst, ())))
                   (Expr.jump Jpow.fst (Arg.var ld_ew, ())))
                (Expr.jump Jpow.fst (Arg.var ld_ew, ()))))) Blocks.nil)
      fun J67 =>
      Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var tag) (Arg.imm 6#64)) fun p6 =>
      Expr.jnz (Arg.var p6.fst) (Expr.jump J67.fst ())
        (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var tag) (Arg.imm 7#64)) fun p7 =>
         Expr.jnz (Arg.var p7.fst) (Expr.jump J67.fst ())
           (Expr.ret (Arg.imm 0#64, ())))) ml := by
  intro ⟨J67, ⟨⟩⟩ ⟨hJ67, _⟩
  have hRun : (tag = 6#64 ∨ tag = 7#64) → J67 () ml := by
    intro htag67
    apply hJ67 () ml
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
    · intro hspB
      dsimp only [Arg.val, CmpOp.evalBits] at hspB
      have hsp1 : 1 ≤ sp.toNat := bv64_toNat_pos_of_ne (of_decide_eq_false hspB)
      rcases h0 : rstk with _ | ⟨a, restR⟩
      · exfalso; have := hinv.2.2.1; rw [h0] at this; simp at this; omega
      have hinvA : BnStackInv stk sp.toNat (a :: restR) := by simpa [h0] using hinv
      have hpos1N : pos1.toNat = pos.toNat + 1 := by
        rw [hpos1, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      refine wp_step_cmp_i64 .uge ?_; rw [wp_jnz]; constructor
      · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
      · intro hremB
        dsimp only [Arg.val, CmpOp.evalBits] at hremB
        have hpos1Lt : pos1.toNat < wXs.length := by
          have h := of_decide_eq_false hremB; rw [hnWords] at h; omega
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine bn_wp_load_words (idx := pos1.toNat)
          (by dsimp only [Arg.val]; exact bv64_words_addr wordsPtr pos1) hpos1Lt hm ?_
        have hsub1 : (sp - 1#64).toNat = sp.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, show (1#64).toNat = 1 from rfl]; omega)]
          rfl
        refine wp_step_add_i64 ?_; refine wp_step_sub_i64 ?_
        refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        dsimp only [Arg.val]
        intro ⟨Jpow, ⟨⟩⟩ ⟨hJpow, _⟩
        let ew := wXs[pos1.toNat]!
        have hDoPow : ∀ (stk' : List (BitVec 64)) (expAbs : BitVec 64) (baseQ : Rat)
            (ml' : Mem 64),
            stk'.length = 6336 →
            (tag = 6#64 → expAbs = ew ∧ baseQ = a) →
            (tag = 7#64 → ¬ (ew.toInt < 0 ∧ a = 0) ∧ baseQ ^ expAbs.toNat = a ^ ew.toInt) →
            BnStackInv stk' sp.toNat (baseQ :: restR) →
            BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk' R ml' →
            Jpow (expAbs, ()) ml' := by
          intro stk' expAbs baseQ ml' hlen' hcase6 hcase7 hinv' hm'
          apply hJpow (expAbs, ()) ml'
          have hsp64 : sp.toNat ≤ 64 := hinv'.2.1
          obtain ⟨pre, slotXs, post, hpreDef, hslotDef, hpostDef, _, hslotL, _, hspStk⟩ :=
            bnStack_split_slot stkPtr stk' (sp.toNat - 1) hlen' (by omega)
          let topPtr := stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 1#64))
          have htopAddr : topPtr = stkPtr + BitVec.ofNat 64 (8 * (99 * (sp.toNat - 1))) := by
            change stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 1#64)) = _
            rw [bn_slot_addr_eq stkPtr (sp - 1#64) (by omega), hsub1]
          have htopInv : BnSlotInv slotXs baseQ := by
            have h := bnStackInv_get hinv' (idx := sp.toNat - 1) (by omega)
            rw [show sp.toNat - 1 - (sp.toNat - 1) = 0 by omega,
              show (baseQ :: restR)[0]! = baseQ from rfl] at h
            rwa [← hslotDef] at h
          have hmCall : (array64 topPtr slotXs ⋆ array64 workPtr lhsSave ⋆
              bnScrAny (workPtr + 792#64) ⋆
              (array64 stkPtr pre ⋆
                array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * (sp.toNat - 1) + 99))) post ⋆
                array64 wordsPtr wXs ⋆ R)) ml' := by
            unfold BnEvalMem at hm'; rw [hspStk, ← htopAddr] at hm'; framecalc using hm'
          apply frat_bn_pow_fn_call_wp hPow slotXs lhsSave baseQ htopInv hlhsL
            (by dsimp [Arg.val, topPtr]; dsimp [topPtr] at hmCall; exact hmCall)
          intro rc slot' m'' hslot'L hrc hslot'Ok hm''
          dsimp only [Arg.val] at hslot'Ok hm''
          have hjStk := bnStack_join_slot stkPtr stk' pre slot' post (sp.toNat - 1) hlen'
            (by omega) hpreDef hpostDef hslot'L
          dsimp only at hjStk
          have hm''Out :
              BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave (pre ++ slot' ++ post) R m'' := by
            unfold BnEvalMem
            rw [← hjStk.2.2.2, ← htopAddr]; dsimp [topPtr]; framecalc using hm''
          refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
          · intro _; rw [wp_ret]; exact hExit _ m'' hjStk.1 hm''Out
          · intro hrcNzB
            dsimp only [Arg.val, CmpOp.evalBits] at hrcNzB
            have hrc1 : rc = 1#64 :=
              hrc.elim (fun h0 => absurd h0 (of_decide_eq_false hrcNzB)) id
            have hinv'' := bnStackInv_replace_top hsp1 hinv' hjStk.1 hjStk.2.2.1
              (by rw [hjStk.2.1]; exact hslot'Ok hrc1)
            rw [wp_jump]
            have hpos2N : (pos1 + 1#64).toNat = pos.toNat + 2 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), hpos1N, Nat.mod_eq_of_lt (by omega)]
            have hw : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) = ld.toNat := by
              rw [limbsVal_drop_mask64 hposLt, hld]
            have hewW : ((limbsVal wXs >>> (64 * pos.toNat) >>> 64) &&& mask64) = ew.toNat := by
              rw [nat_shift_drop_one, ← hpos1N, limbsVal_drop_mask64 hpos1Lt]
            have hstep : stepRpnRat (wXs.length - pos.toNat)
                (limbsVal wXs >>> (64 * pos.toNat)) rstk =
                some (wXs.length - (pos1 + 1#64).toNat,
                  limbsVal wXs >>> (64 * (pos1 + 1#64).toNat),
                  (baseQ ^ expAbs.toNat) :: restR) := by
              rw [h0]
              rcases htag67 with heq6 | heq7
              · have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 6 := by
                  rw [hw]; have := congrArg BitVec.toNat heq6; rw [htag] at this
                  simpa [BitVec.toNat_and] using this
                have hc6 := hcase6 heq6
                rw [stepRpnRat_tag6 (by omega) htagW, hc6.1, hc6.2, hewW, hpos2N,
                  nat_shift_drop_one, nat_shift_drop_one,
                  show wXs.length - (pos.toNat + 2) = wXs.length - pos.toNat - 2 by omega]
              · have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 7 := by
                  rw [hw]; have := congrArg BitVec.toNat heq7; rw [htag] at this
                  simpa [BitVec.toNat_and] using this
                have hc7 := hcase7 heq7
                have hewBV :
                    BitVec.ofNat 64 ((limbsVal wXs >>> (64 * pos.toNat) >>> 64) &&& mask64) =
                    ew := by
                  apply BitVec.eq_of_toNat_eq
                  rw [hewW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ew.isLt]
                have hdiv0 : ¬ ((BitVec.ofNat 64 ((limbsVal wXs >>> (64 * pos.toNat) >>> 64) &&&
                    mask64)).toInt < 0 ∧ a = 0) := by
                  rw [hewBV]; exact hc7.1
                rw [stepRpnRat_tag7 (by omega) htagW hdiv0, hewBV, hc7.2, hpos2N,
                  nat_shift_drop_one, nat_shift_drop_one,
                  show wXs.length - (pos.toNat + 2) = wXs.length - pos.toNat - 2 by omega]
            exact hJs (pos1 + 1#64) sp _ _ _ _ m'' (by omega) hjStk.1 hinv'' hstep rfl rfl hm''Out
        refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
        · intro heq7B
          dsimp only [Arg.val, CmpOp.evalBits] at heq7B
          have heq7 : tag = 7#64 := of_decide_eq_true heq7B
          refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_
          refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
          · intro hmsbNzB
            dsimp only [Arg.val, CmpOp.evalBits] at hmsbNzB
            have hmsbNz : ew >>> 63#64 ≠ 0#64 := by
              have h := of_decide_eq_true hmsbNzB
              rwa [show (BitVec.signExtend 64 63#32).toNat % 64 = 63 by decide] at h
            refine bn_inv_top_wp hSwap hsp1 (by rfl) hscrT2 hinvA hm hExit ?_
            intro stk' ml' haNz hlen' hinv' hm'
            refine wp_step_sub_i64 ?_; rw [wp_jump]
            dsimp only [vals, Arg.val]
            exact hDoPow stk' (0#64 - ew) a⁻¹ ml' hlen'
              (fun h6 => absurd (h6.symm.trans heq7) (by decide))
              (fun _ => ⟨fun h => haNz h.2, (zpow_neg_bv64 a ew hmsbNz).symm⟩)
              hinv' hm'
          · intro hmsb0B
            dsimp only [Arg.val, CmpOp.evalBits] at hmsb0B
            have hmsb0 : ew >>> 63#64 = 0#64 := by
              have h := Classical.not_not.mp (of_decide_eq_false hmsb0B)
              rwa [show (BitVec.signExtend 64 63#32).toNat % 64 = 63 by decide] at h
            rw [wp_jump]
            exact hDoPow stk ew a ml hinv.1
              (fun h6 => absurd (h6.symm.trans heq7) (by decide))
              (fun _ => ⟨fun h => absurd h.1 (Int.not_lt.mpr (bv64_toInt_nonneg_msb0 ew hmsb0)),
                (zpow_nonneg_bv64 a ew hmsb0).symm⟩)
              hinvA hm
        · intro hne7B
          dsimp only [Arg.val, CmpOp.evalBits] at hne7B
          have hne7 : tag ≠ 7#64 := of_decide_eq_false hne7B
          rw [wp_jump]
          exact hDoPow stk ew a ml hinv.1 (fun _ => ⟨rfl, rfl⟩)
            (fun h7 => absurd h7 hne7) hinvA hm
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro heq6B
    dsimp only [Arg.val, CmpOp.evalBits] at heq6B
    rw [wp_jump]; exact hRun (Or.inl (of_decide_eq_true heq6B))
  · intro hne6B
    dsimp only [Arg.val, CmpOp.evalBits] at hne6B
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro heq7B
      dsimp only [Arg.val, CmpOp.evalBits] at heq7B
      rw [wp_jump]; exact hRun (Or.inr (of_decide_eq_true heq7B))
    · intro _
      rw [wp_ret]; exact hExit stk ml hinv.1 hm

/-! ## 3. `frat_bn_eval_expr_wp` -/

public theorem frat_bn_eval_expr_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hRed : Γ.Has "frat_bn_reduce_and_store" fratBnReduceAndStoreSpec)
    (hSwap : Γ.Has "frat_bn_swap_num_den" fratBnSwapNumDenSpec)
    (hAdd : Γ.Has "frat_bn_add" fratBnAddSpec)
    (hMul : Γ.Has "frat_bn_mul" fratBnMulSpec)
    (hPow : Γ.Has "frat_bn_pow" fratBnPowSpec) :
    ∀ xs m Q X, fratBnEvalExprSpec xs m Q X →
      Func.wp Γ frat_bn_eval_expr.body xs m Q X := by
  rintro ⟨wordsPtr, nWords, nOps, stkPtr, workPtr, ⟨⟩⟩ m Q X
    ⟨wXs, lhsSave, stkXs, R, hnWords, hwLenBytes, hlhsL, hstkL, hm, hQ⟩
  have hwLen : wXs.length < 2 ^ 64 := by omega
  have hExit : BnExitOk Q wordsPtr stkPtr workPtr wXs lhsSave R := by
    intro stk' m' hlen' hm'
    have hmOut : (array64 wordsPtr wXs ⋆ array64 workPtr lhsSave ⋆
        bnScrAny (workPtr + 792#64) ⋆ array64 stkPtr stk' ⋆ R) m' := by
      have hac : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk' R =
          (array64 wordsPtr wXs ⋆ array64 workPtr lhsSave ⋆
            bnScrAny (workPtr + 792#64) ⋆ array64 stkPtr stk' ⋆ R) := by
        unfold BnEvalMem; ac_rfl
      exact hac ▸ hm'
    exact hQ 0#64 stk' m' hlen' (Or.inl rfl) (by simp) hmOut
  let Inv : Nat → Tup Val [i64, i64, i64] → Mem 64 → Prop :=
    fun n ⟨pos, opsDone, sp, ⟨⟩⟩ ml =>
      ∃ stk' rstk,
        n = nOps.toNat - opsDone.toNat ∧
        opsDone.toNat ≤ nOps.toNat ∧
        pos.toNat ≤ wXs.length ∧
        BnStackInv stk' sp.toNat rstk ∧
        runRpnPrefix opsDone.toNat wXs.length (limbsVal wXs) [] =
          some (wXs.length - pos.toNat, limbsVal wXs >>> (64 * pos.toNat), rstk) ∧
        BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk' R ml
  dsimp only [Func.wp, frat_bn_eval_expr, frat_bn_eval_expr_body]
  t_wp_unfold
  refine wp_loop_group Inv ?_ ?_
  · rintro J n ⟨pos, opsDone, sp, ⟨⟩⟩ ml hIH
      ⟨stk', rstk, hn, hopsLe, hposLe, hinv, hpre, hmL⟩
    dsimp only [Blocks.get_here]
    refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
    · intro hltB
      dsimp only [Arg.val, CmpOp.evalBits] at hltB
      have hopsLt : opsDone.toNat < nOps.toNat := of_decide_eq_true hltB
      refine wp_step_cmp_i64 .uge ?_; rw [wp_jnz]; constructor
      · intro _; rw [wp_ret]; exact hExit stk' ml hinv.1 hmL
      · intro hposB
        dsimp only [Arg.val, CmpOp.evalBits] at hposB
        have hposLt : pos.toNat < wXs.length := by
          have h := of_decide_eq_false hposB; rw [hnWords] at h; omega
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine bn_wp_load_words (idx := pos.toNat)
          (by dsimp only [Arg.val]; exact bv64_words_addr wordsPtr pos) hposLt hmL ?_
        refine wp_step_add_i64 ?_; refine wp_step_add_i64 ?_; refine wp_step_and_i64 ?_
        dsimp only [Arg.val]
        intro ⟨Js, ⟨⟩⟩ ⟨hJs, _⟩
        have hStepOk : BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R
            (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js := by
          intro pos' sp' stk'' rstk' rem' s' ml' hpos' _ hinv' hstep' rfl rfl hm''
          apply hJs (pos', sp', ()) ml'
          rw [wp_jump]; dsimp only [vals, Arg.val]
          have hops1N : (opsDone + 1#64).toNat = opsDone.toNat + 1 := by
            have := nOps.isLt
            rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
          have hpre' := runRpnPrefix_snoc hpre hstep'
          rw [← hops1N] at hpre'
          exact hIH (nOps.toNat - (opsDone + 1#64).toNat) (pos', opsDone + 1#64, sp', ()) ml'
            (by omega) ⟨stk'', rstk', rfl, by omega, hpos', hinv', hpre', hm''⟩
        refine bn_eval_tag8_wp hposLt hwLen rfl rfl rfl hinv hmL hExit hStepOk ?_
        intro _ J1 hJ1; dsimp only
        refine bn_eval_tag10_wp hposLt hwLen rfl rfl rfl hinv hmL hExit hJ1 ?_
        intro _ J2 hJ2; dsimp only
        refine bn_eval_tag9_wp hCopy hTrim hposLt hwLen hnWords rfl rfl rfl hinv hmL hExit hJ2 ?_
        intro _ J3 hJ3; dsimp only
        refine bn_eval_tag11_wp hCopy hRed hposLt hwLen hnWords hlhsL rfl rfl rfl rfl rfl
          hinv hmL hExit hJ3 ?_
        intro _ J4 hJ4; dsimp only
        refine bn_eval_tag5_wp hposLt hwLen rfl rfl rfl hinv hmL hExit hJ4 ?_
        intro _ J5 hJ5; dsimp only
        refine bn_eval_tag4_wp hSwap hposLt hwLen rfl rfl rfl rfl hinv hmL hExit hJ5 ?_
        intro _ J6 hJ6; dsimp only
        refine bn_eval_tag01_wp hAdd hposLt hwLen hlhsL rfl rfl rfl hinv hmL hExit hJ6 ?_
        intro _ _ J7 hJ7; dsimp only
        refine bn_eval_tag23_wp hSwap hMul hposLt hwLen hlhsL rfl rfl rfl rfl hinv hmL hExit hJ7 ?_
        intro _ _
        exact bn_eval_tag67_wp hSwap hPow hposLt hwLen hnWords hlhsL rfl rfl rfl rfl
          hinv hmL hExit hJ7
    · intro hgeB
      dsimp only [Arg.val, CmpOp.evalBits] at hgeB
      have hopsEq : opsDone.toNat = nOps.toNat := by
        have h := of_decide_eq_false hgeB; omega
      refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
      · intro _; rw [wp_ret]; exact hExit stk' ml hinv.1 hmL
      · intro hposEqB
        dsimp only [Arg.val, CmpOp.evalBits] at hposEqB
        have hposEq : pos.toNat = wXs.length := by
          have h := Classical.not_not.mp (of_decide_eq_false hposEqB)
          have ht := congrArg BitVec.toNat h
          rw [hnWords] at ht; exact ht
        refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
        · intro _; rw [wp_ret]; exact hExit stk' ml hinv.1 hmL
        · intro hspEqB
          dsimp only [Arg.val, CmpOp.evalBits] at hspEqB
          have hsp1 : sp.toNat = 1 := by
            have h := Classical.not_not.mp (of_decide_eq_false hspEqB)
            subst h; rfl
          rcases h0 : rstk with _ | ⟨q, _ | _⟩
          · exfalso; have := hinv.2.2.1; rw [h0] at this; simp at this; omega
          · rw [wp_ret]
            have hmOut : (array64 wordsPtr wXs ⋆ array64 workPtr lhsSave ⋆
                bnScrAny (workPtr + 792#64) ⋆ array64 stkPtr stk' ⋆ R) ml := by
              have hac : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk' R =
                  (array64 wordsPtr wXs ⋆ array64 workPtr lhsSave ⋆
                    bnScrAny (workPtr + 792#64) ⋆ array64 stkPtr stk' ⋆ R) := by
                unfold BnEvalMem; ac_rfl
              exact hac ▸ hmL
            refine hQ 1#64 stk' ml hinv.1 (Or.inr rfl) (fun _ => ?_) hmOut
            rw [hopsEq, hposEq, Nat.sub_self, h0, ← hnWords] at hpre
            refine ⟨q, runRpnRat_of_runRpnPrefix hpre, ?_⟩
            have htop := bnStackInv_get hinv (idx := 0) (by omega)
            simpa [hsp1, h0] using htop
          · exfalso; have := hinv.2.2.1; rw [h0] at this; simp at this; omega
  · intro J hJ
    rw [wp_jump]; dsimp only [vals, Arg.val]
    have hstkInv0 : BnStackInv stkXs 0 [] := ⟨hstkL, by decide, rfl, fun _ h => by omega⟩
    have hm0 : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stkXs R m := by
      have hac : (array64 wordsPtr wXs ⋆ array64 workPtr lhsSave ⋆
          bnScrAny (workPtr + 792#64) ⋆ array64 stkPtr stkXs ⋆ R) =
          BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stkXs R := by
        unfold BnEvalMem; ac_rfl
      exact hac ▸ hm
    exact hJ nOps.toNat (0#64, 0#64, 0#64, ()) m
      ⟨stkXs, [], by simp, Nat.zero_le _, Nat.zero_le _, hstkInv0, by simp [runRpnPrefix], hm0⟩

/-! ## 4. `frat_eval_bn_wp` -/

private theorem cmpResult64_eq_zero_iff (x y : Nat) :
    cmpResult64 x y = 0#64 ↔ x = y := by
  unfold cmpResult64
  by_cases hlt : x < y
  · simp [hlt]; omega
  · by_cases hgt : x > y
    · simp [hlt, hgt]; omega
    · simp [hlt, hgt]; omega

private theorem bnSlot_both_zero_eq {slotL slotR : List (BitVec 64)} {qL qR : Rat}
    (hL : BnSlotInv slotL qL) (hR : BnSlotInv slotR qR)
    (hln0 : slotL[1]! = 0#64) (hrn0 : slotR[1]! = 0#64) : qL = qR := by
  rcases hL with ⟨_, _, _, _, _, _, _, _, hqL⟩
  rcases hR with ⟨_, _, _, _, _, _, _, _, hqR⟩
  rw [hqL, hqR, hln0, hrn0, BitVec.toNat_zero,
    show slotL.extract 3 3 = [] by simp [List.extract_eq_take_drop],
    show slotR.extract 3 3 = [] by simp [List.extract_eq_take_drop],
    limbsVal_nil, ratOfSigned_zero_num, ratOfSigned_zero_num]

private theorem bn_work_eq (workPtr : BitVec 64)
    (lhsSave p1 p2 t1 t2 ga gb q r g stkXs tail : List (BitVec 64))
    (hl : lhsSave.length = 99) (hwf : BnScrWf p1 p2 t1 t2 ga gb q r g)
    (hs : stkXs.length = 6336) :
    array64 workPtr
      (lhsSave ++ p1 ++ p2 ++ t1 ++ t2 ++ ga ++ gb ++ q ++ r ++ g ++ stkXs ++ tail) =
    (array64 workPtr lhsSave ⋆
      bnScrMem (workPtr + 792#64) p1 p2 t1 t2 ga gb q r g ⋆
      array64 (workPtr + 7992#64) stkXs ⋆
      array64 (workPtr + 58680#64) tail) := by
  rcases hwf with ⟨hp1, hp2, ht1, ht2, hga, hgb, hq, hr, hg⟩
  unfold bnScrMem
  simp only [List.append_assoc, array64_append, hl, hp1, hp2, ht1, ht2, hga, hgb, hq, hr, hg, hs,
    ptr_add_nat_bn, sep_assoc]

private theorem bn_work_decompose {wXs : List (BitVec 64)} (hlen : 7335 ≤ wXs.length) :
    ∃ lhsSave p1 p2 t1 t2 ga gb q r g stkXs tail : List (BitVec 64),
      lhsSave.length = 99 ∧ BnScrWf p1 p2 t1 t2 ga gb q r g ∧
      stkXs.length = 6336 ∧ tail.length = wXs.length - 7335 ∧
      wXs = lhsSave ++ p1 ++ p2 ++ t1 ++ t2 ++ ga ++ gb ++ q ++ r ++ g ++ stkXs ++ tail := by
  let lhsSave := wXs.take 99; let r1 := wXs.drop 99
  let p1 := r1.take 100; let r2 := r1.drop 100
  let p2 := r2.take 100; let r3 := r2.drop 100
  let t1 := r3.take 100; let r4 := r3.drop 100
  let t2 := r4.take 100; let r5 := r4.drop 100
  let ga := r5.take 100; let r6 := r5.drop 100
  let gb := r6.take 100; let r7 := r6.drop 100
  let q := r7.take 100; let r8 := r7.drop 100
  let r := r8.take 100; let r9 := r8.drop 100
  let g := r9.take 100; let r10 := r9.drop 100
  let stkXs := r10.take 6336; let tail := r10.drop 6336
  have hr10 : r10.length = wXs.length - 999 := by
    simp [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
  refine ⟨lhsSave, p1, p2, t1, t2, ga, gb, q, r, g, stkXs, tail,
    List.length_take_of_le (by omega),
    ⟨List.length_take_of_le (by simp [r1]; omega),
     List.length_take_of_le (by simp [r2, r1]; omega),
     List.length_take_of_le (by simp [r3, r2, r1]; omega),
     List.length_take_of_le (by simp [r4, r3, r2, r1]; omega),
     List.length_take_of_le (by simp [r5, r4, r3, r2, r1]; omega),
     List.length_take_of_le (by simp [r6, r5, r4, r3, r2, r1]; omega),
     List.length_take_of_le (by simp [r7, r6, r5, r4, r3, r2, r1]; omega),
     List.length_take_of_le (by simp [r8, r7, r6, r5, r4, r3, r2, r1]; omega),
     List.length_take_of_le (by simp [r9, r8, r7, r6, r5, r4, r3, r2, r1]; omega)⟩,
    List.length_take_of_le (by omega),
    by simp [tail, hr10]; omega, ?_⟩
  simp only [List.append_assoc, stkXs, tail, g, r, q, gb, ga, t2, t1, p2, p1, lhsSave,
    List.take_append_drop, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]

private theorem frat_eval_bn_cmp_slots_wp {Γ : Env}
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    {Q : Post [i64]} {X : XPost}
    {workPtr : BitVec 64} {slot1 stk2 : List (BitVec 64)}
    {qL qR : Rat} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hslot1L : slot1.length = 99) (hstk2L : stk2.length = 6336)
    (hslot1Inv : BnSlotInv slot1 qL) (hslotR : BnSlotInv (stk2.extract 0 99) qR)
    (hm3Any : (bnScrAny (workPtr + 792#64) ⋆
      (array64 workPtr slot1 ⋆ array64 (workPtr + 7992#64) stk2 ⋆ R)) m3)
    (hFinish : ∀ (rc : BitVec 64) (mF : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 → qL = qR) →
      (bnScrAny (workPtr + 792#64) ⋆
        (array64 workPtr slot1 ⋆ array64 (workPtr + 7992#64) stk2 ⋆ R)) mF →
      Q (rc, ()) mF) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p =>
       Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p.fst)) fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p =>
       Expr.let_ (op2 (.add i64) (Arg.var (workPtr + 8#64 * 999#64)) (Arg.var p.fst)) fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld_1 =>
       Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
         Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p =>
         Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p.fst)) fun p =>
         Expr.load i64 (Arg.var p.fst) fun ld_2 =>
         Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p =>
         Expr.let_ (op2 (.add i64) (Arg.var (workPtr + 8#64 * 999#64)) (Arg.var p.fst)) fun p =>
         Expr.load i64 (Arg.var p.fst) fun ld_3 =>
         Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var ld) (Arg.imm 0#64)) fun p =>
         Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
           (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var ld_1) (Arg.imm 0#64)) fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
              (Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var ld_2) (Arg.var ld_3)) fun p =>
               Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
                 (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p =>
                  Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p.fst)) fun p =>
                  Expr.load i64 (Arg.var p.fst) fun ld_4 =>
                  Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p =>
                  Expr.let_ (op2 (.add i64) (Arg.var (workPtr + 8#64 * 999#64)) (Arg.var p.fst))
                    fun p =>
                  Expr.load i64 (Arg.var p.fst) fun ld_5 =>
                  Expr.let_ (op2 (.mul i64) (Arg.imm 8#64) (Arg.imm 99#64)) fun p =>
                  Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p.fst)) fun p =>
                  Expr.let_ (op2 (.mul i64) (Arg.imm 8#64) (Arg.imm 199#64)) fun p_1 =>
                  Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p_1.fst)) fun p_2 =>
                  Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.imm 24#64)) fun p_3 =>
                  Expr.let_ (op2 (.add i64) (Arg.var (workPtr + 8#64 * 999#64)) (Arg.imm 408#64))
                    fun p_4 =>
                  Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
                    (Arg.var p_3.fst, Arg.var ld, Arg.var p_4.fst, Arg.var ld_5,
                      Arg.var p.fst, ()) fun p_5 =>
                  Expr.let_ (op2 (.add i64) (Arg.var (workPtr + 8#64 * 999#64)) (Arg.imm 24#64))
                    fun p_6 =>
                  Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.imm 408#64)) fun p_7 =>
                  Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
                    (Arg.var p_6.fst, Arg.var ld_1, Arg.var p_7.fst, Arg.var ld_4,
                      Arg.var p_2.fst, ()) fun p_8 =>
                  Expr.group (fun _ => Blocks.cons (fun (p : Tup Val [i64]) =>
                    Expr.ret (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_cmp"
                    (Arg.var p.fst, Arg.var p_5.fst, Arg.var p_2.fst, Arg.var p_8.fst, ())
                    fun p =>
                  Expr.let_ (op1 (.sext 32 64) (Arg.imm (0 : BitVec 32))) fun p_9 =>
                  Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var p.fst) (Arg.var p_9.fst))
                    fun p =>
                  Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1#64, ()))
                    (Expr.jump Js.fst (Arg.imm 0#64, ())))))) Blocks.nil)
       fun Js =>
       Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var ld) (Arg.imm 0#64)) fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var ld_1) (Arg.imm 0#64)) fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 1#64, ())) (Expr.jump Js.fst ()))
         (Expr.jump Js.fst ())) m3 := by
  let stkPtr := workPtr + 7992#64
  have hstk0_add : stkPtr + BitVec.ofNat 64 (8 * (99 * 0)) = stkPtr := by
    change stkPtr + 0#64 = stkPtr; exact BitVec.add_zero stkPtr
  obtain ⟨p1, p2, t1, t2, ga, gb, q, r, g, hwf3, hm3Scr⟩ := unpack_bnScrAny hm3Any
  rcases hwf3 with ⟨hp1L, hp2L, ht1L, ht2L, hgaL, hgbL, hqL_len, hrL, hgL⟩
  obtain ⟨pre2, slot2, post2, _, hslot2Def, _, _, hslot2L, _, hspStk2⟩ :=
    bnStack_split_slot stkPtr stk2 0 hstk2L (by decide)
  rw [hstk0_add] at hspStk2
  have hslot2Inv : BnSlotInv slot2 qR := hslot2Def ▸ hslotR
  obtain ⟨hdrL, numL, denL, _, _, _, hhdrLL, hnumLL, hdenLL, hgL0, hgL1, hgL2,
    hnumLTk, hdenLTk, hspSlotL⟩ := bnSlot_split3 workPtr slot1 hslot1L
  obtain ⟨hdrR, numR, denR, _, _, _, hhdrRL, hnumRL, hdenRL, hgR0, hgR1, hgR2,
    hnumRTk, hdenRTk, hspSlotR⟩ := bnSlot_split3 stkPtr slot2 hslot2L
  have hmHdrL : (array64 workPtr hdrL ⋆
      (array64 (workPtr + 24#64) numL ⋆ array64 (workPtr + 408#64) denL ⋆
        array64 stkPtr hdrR ⋆ array64 (stkPtr + 24#64) numR ⋆
        array64 (stkPtr + 408#64) denR ⋆
        array64 stkPtr pre2 ⋆
        array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * 0 + 99))) post2 ⋆
        bnScrMem (workPtr + 792#64) p1 p2 t1 t2 ga gb q r g ⋆ R)) m3 := by
    unfold bnScrMem at hm3Scr ⊢
    dsimp [stkPtr] at hspStk2 hspSlotR ⊢
    rw [hspStk2, hspSlotL, hspSlotR] at hm3Scr
    framecalc using hm3Scr
  have hmHdrR : (array64 stkPtr hdrR ⋆
      (array64 workPtr hdrL ⋆ array64 (workPtr + 24#64) numL ⋆
        array64 (workPtr + 408#64) denL ⋆
        array64 (stkPtr + 24#64) numR ⋆ array64 (stkPtr + 408#64) denR ⋆
        array64 stkPtr pre2 ⋆
        array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * 0 + 99))) post2 ⋆
        bnScrMem (workPtr + 792#64) p1 p2 t1 t2 ga gb q r g ⋆ R)) m3 := by
    unfold bnScrMem at hmHdrL ⊢; framecalc using hmHdrL
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 1) (by dsimp [Arg.val]) (by omega) hmHdrL ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 1) (by dsimp [Arg.val, stkPtr]) (by omega) hmHdrR ?_
  have hhL0 : hdrL[0]'(by omega) = slot1[0]! := by
    rw [← getElem!_pos hdrL 0 (by omega)]; exact hgL0
  have hhL1 : hdrL[1]'(by omega) = slot1[1]! := by
    rw [← getElem!_pos hdrL 1 (by omega)]; exact hgL1
  have hhL2 : hdrL[2]'(by omega) = slot1[2]! := by
    rw [← getElem!_pos hdrL 2 (by omega)]; exact hgL2
  have hhR0 : hdrR[0]'(by omega) = slot2[0]! := by
    rw [← getElem!_pos hdrR 0 (by omega)]; exact hgR0
  have hhR1 : hdrR[1]'(by omega) = slot2[1]! := by
    rw [← getElem!_pos hdrR 1 (by omega)]; exact hgR1
  have hhR2 : hdrR[2]'(by omega) = slot2[2]! := by
    rw [← getElem!_pos hdrR 2 (by omega)]; exact hgR2
  intro ⟨Jz, ⟨⟩⟩ ⟨hJz, _⟩
  dsimp only
  have hElse : Jz () m3 := by
    apply hJz () m3
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_load_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hmHdrL ?_
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_load_array64 (i := 0) (by dsimp [Arg.val, stkPtr]) (by omega) hmHdrR ?_
    have hRej0 : Q (0#64, ()) m3 := hFinish 0#64 m3 (Or.inl rfl) (by simp) hm3Any
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hRej0
    · intro hlnNzB
      dsimp only [Arg.val, CmpOp.evalBits] at hlnNzB
      have hlnNz : slot1[1]! ≠ 0#64 := hhL1 ▸ of_decide_eq_false hlnNzB
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · intro _; rw [wp_ret]; exact hRej0
      · intro hrnNzB
        dsimp only [Arg.val, CmpOp.evalBits] at hrnNzB
        have hrnNz : slot2[1]! ≠ 0#64 := hhR1 ▸ of_decide_eq_false hrnNzB
        refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
        · intro _; rw [wp_ret]; exact hRej0
        · intro hsEqB
          dsimp only [Arg.val, CmpOp.evalBits] at hsEqB
          have hsEq : slot1[0]! = slot2[0]! := by
            have h := Classical.not_not.mp (of_decide_eq_false hsEqB)
            rwa [hhL0, hhR0] at h
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_load_array64 (i := 2) (by dsimp [Arg.val]) (by omega) hmHdrL ?_
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_load_array64 (i := 2) (by dsimp [Arg.val, stkPtr]) (by omega) hmHdrR ?_
          t_wp_unfold
          rcases hslot1Inv with ⟨_, hnLLe, _, hdLLe, hllNL, _, _, hdLPos, hqLEq⟩
          rcases hslot2Inv with ⟨_, hnRLe, _, hdRLe, hllNR, _, _, hdRPos, hqREq⟩
          let nL := limbsVal (numL.take slot1[1]!.toNat)
          let dL := limbsVal (denL.take slot1[2]!.toNat)
          let nR := limbsVal (numR.take slot2[1]!.toNat)
          let dR := limbsVal (denR.take slot2[2]!.toNat)
          have hnLPos : 0 < nL := by
            dsimp [nL]; rw [hnumLTk _ hnLLe]
            exact (limbLenNat_pos_iff _).mp (by rw [hllNL]; exact bv64_toNat_pos_of_ne hlnNz)
          have hnRPos : 0 < nR := by
            dsimp [nR]; rw [hnumRTk _ hnRLe]
            exact (limbLenNat_pos_iff _).mp (by rw [hllNR]; exact bv64_toNat_pos_of_ne hrnNz)
          have hdLPos' : 0 < dL := by dsimp [dL]; rw [hdenLTk _ hdLLe]; exact hdLPos
          have hdRPos' : 0 < dR := by dsimp [dR]; rw [hdenRTk _ hdRLe]; exact hdRPos
          apply frat_bn_mul_call_wp hMul numL denR p1
            (by dsimp [Arg.val]; rw [hhL1]; omega)
            (by dsimp [Arg.val]; rw [hhR2]; omega)
            (by dsimp [Arg.val]; rw [hhL1, hhR2]; omega)
            (by dsimp [Arg.val]; rw [hhL1, hhR2]; omega)
            (by
              dsimp [Arg.val]; unfold bnScrMem at hmHdrL
              dsimp [stkPtr] at hmHdrL; framecalc using hmHdrL)
          intro p1' m4 hp1'L hlp1Le hp1'V hm4
          dsimp only [Arg.val] at hlp1Le hp1'V hm4 ⊢
          rw [hhL1, hhR2] at hlp1Le hp1'V ⊢
          have hlp1_to : (BitVec.ofNat 64 (limbLenNat (nL * dR))).toNat =
              limbLenNat (nL * dR) := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [nL, dR]; omega)]
          t_wp_unfold
          apply frat_bn_mul_call_wp hMul numR denL p2
            (by dsimp [Arg.val]; rw [hhR1]; omega)
            (by dsimp [Arg.val]; rw [hhL2]; omega)
            (by dsimp [Arg.val]; rw [hhR1, hhL2]; omega)
            (by dsimp [Arg.val]; rw [hhR1, hhL2]; omega)
            (by dsimp [Arg.val]; framecalc using hm4)
          intro p2' m5 hp2'L hlp2Le hp2'V hm5
          dsimp only [Arg.val] at hlp2Le hp2'V hm5 ⊢
          rw [hhR1, hhL2] at hlp2Le hp2'V ⊢
          have hlp2_to : (BitVec.ofNat 64 (limbLenNat (nR * dL))).toNat =
              limbLenNat (nR * dL) := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [nR, dL]; omega)]
          have h792_800 : workPtr + 792#64 + 800#64 = workPtr + 8#64 * 199#64 := by
            rw [BitVec.add_assoc]; rfl
          have hm5Scr : (bnScrMem (workPtr + 792#64) p1' p2' t1 t2 ga gb q r g ⋆
              (array64 workPtr slot1 ⋆ array64 (workPtr + 7992#64) stk2 ⋆ R)) m5 := by
            unfold bnScrMem
            rw [h792_800, hspStk2, hspSlotL, hspSlotR]
            dsimp [stkPtr] at hm5 ⊢
            framecalc using hm5
          have hwf5 : BnScrWf p1' p2' t1 t2 ga gb q r g :=
            ⟨by omega, by omega, ht1L, ht2L, hgaL, hgbL, hqL_len, hrL, hgL⟩
          have hm5Any : (bnScrAny (workPtr + 792#64) ⋆
              (array64 workPtr slot1 ⋆ array64 (workPtr + 7992#64) stk2 ⋆ R)) m5 :=
            sep_mono (fun _ => bnScrMem_intro_any hwf5) hm5Scr
          intro ⟨Jret, ⟨⟩⟩ ⟨hJret, _⟩
          dsimp only
          apply frat_bn_cmp_call_wp hCmp p1' p2'
            (by dsimp [Arg.val]; rw [hlp1_to]; dsimp [nL, dR]; omega)
            (by dsimp [Arg.val]; rw [hlp2_to]; dsimp [nR, dL]; omega)
            (by dsimp [Arg.val]; framecalc using hm5)
          refine wp_step_sext32_64 ?_
          refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
          · intro hcmpEqB
            rw [wp_jump]; apply hJret (1#64, ()) m5; rw [wp_ret]
            dsimp only [Arg.val, CmpOp.evalBits] at hcmpEqB
            rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
              hlp1_to, hlp2_to, hp1'V, hp2'V] at hcmpEqB
            have hcross : nL * dR = nR * dL :=
              (cmpResult64_eq_zero_iff _ _).mp (of_decide_eq_true hcmpEqB)
            have hqEq : qL = qR := by
              rw [hqLEq, hqREq, ← hnumLTk _ hnLLe, ← hdenLTk _ hdLLe,
                ← hnumRTk _ hnRLe, ← hdenRTk _ hdRLe, hsEq]
              exact (ratOfSigned_eq_iff_cross hdLPos' hdRPos').mpr
                (Or.inr ⟨hnLPos, hnRPos, rfl, hcross⟩)
            exact hFinish 1#64 m5 (Or.inr rfl) (fun _ => hqEq) hm5Any
          · intro _
            rw [wp_jump]; apply hJret (0#64, ()) m5; rw [wp_ret]
            exact hFinish 0#64 m5 (Or.inl rfl) (by simp) hm5Any
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro hln0B
    dsimp only [Arg.val, CmpOp.evalBits] at hln0B
    have hln0 : slot1[1]! = 0#64 := hhL1 ▸ of_decide_eq_true hln0B
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro hrn0B
      dsimp only [Arg.val, CmpOp.evalBits] at hrn0B
      have hrn0 : slot2[1]! = 0#64 := hhR1 ▸ of_decide_eq_true hrn0B
      rw [wp_ret]
      exact hFinish 1#64 m3 (Or.inr rfl)
        (fun _ => bnSlot_both_zero_eq hslot1Inv hslot2Inv hln0 hrn0) hm3Any
    · intro _; rw [wp_jump]; exact hElse
  · intro _; rw [wp_jump]; exact hElse

public theorem frat_eval_bn_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hEval : Γ.Has "frat_bn_eval_expr" fratBnEvalExprSpec) :
    ∀ xs m Q X, fratEvalBnSpec xs m Q X →
      Func.wp Γ frat_eval_bn.body xs m Q X := by
  rintro ⟨probPtr, totalWords, workPtr, workWords, ⟨⟩⟩ m Q X
    ⟨probBs, wXs, R, hdiv, h32, hprobLt, htotW, hworkW, hmag, hlOpsNz, hrOpsNz, hlWPos, hltW,
      hm, hQ⟩
  have hprobMul : probBs.length = 8 * totalWords.toNat := by omega
  obtain ⟨pWords, hpLen, hpVal, hbytesEq⟩ :=
    bytes_to_array64_field (a := probPtr) hprobMul (by omega)
  have hlwEq : pWords[2]!.toNat = (littleEndian probBs >>> 128) &&& mask64 := by
    rw [limbsVal_elem_toNat (by omega), hpVal]
  let lw := pWords[2]!.toNat
  have hltW' : 4 + lw < pWords.length := by rw [hpLen]; simpa only [lw, hlwEq] using hltW
  have hsp := prob_words_split3 probPtr pWords lw hltW' (by omega)
  dsimp only at hsp
  rcases hsp with ⟨hhdrL, hlhsWL, hrhsWL, hg1, hg2, hg3, hptrR, hpSplit⟩
  let hdr := pWords.take 4
  let lhsWXs := pWords.extract 4 (4 + lw)
  let rhsWXs := pWords.drop (4 + lw)
  change hdr.length = 4 at hhdrL
  change lhsWXs.length = lw at hlhsWL
  change rhsWXs.length = pWords.length - 4 - lw at hrhsWL
  change hdr[1]! = pWords[1]! at hg1
  change hdr[2]! = pWords[2]! at hg2
  change hdr[3]! = pWords[3]! at hg3
  change array64 probPtr pWords =
    (array64 probPtr hdr ⋆ array64 (probPtr + 32#64) lhsWXs ⋆
      array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs) at hpSplit
  dsimp only [Func.wp, frat_eval_bn, frat_eval_bn_body]
  refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
  · intro _; rw [wp_ret]; exact hQ 0#64 wXs m rfl (Or.inl rfl) (by simp) hm
  · intro hwwB
    have hwwGe : 7335 ≤ workWords.toNat := by
      dsimp only [Arg.val, CmpOp.evalBits] at hwwB
      have h := of_decide_eq_false hwwB
      change ¬ (workWords.toNat < 7335) at h; omega
    obtain ⟨lhsSave0, p1_0, p2_0, t1_0, t2_0, ga0, gb0, q0, r0, g0, stk0, tail0,
      hlhs0L, hwf0, hstk0L, htail0L, hwXsCat⟩ := bn_work_decompose (wXs := wXs) (by omega)
    have hm0 : (array64 probPtr hdr ⋆
        (array64 (probPtr + 32#64) lhsWXs ⋆
          array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆
          array64 workPtr lhsSave0 ⋆
          bnScrMem (workPtr + 792#64) p1_0 p2_0 t1_0 t2_0 ga0 gb0 q0 r0 g0 ⋆
          array64 (workPtr + 7992#64) stk0 ⋆
          array64 (workPtr + 58680#64) tail0 ⋆ R)) m := by
      have hmU := hm
      rw [hbytesEq, hpSplit, hwXsCat,
        bn_work_eq workPtr lhsSave0 p1_0 p2_0 t1_0 t2_0 ga0 gb0 q0 r0 g0 stk0 tail0
          hlhs0L hwf0 hstk0L] at hmU
      unfold bnScrMem at hmU ⊢; framecalc using hmU
    clear hm
    let mInit := m
    have hFinishAny : ∀ (rc : BitVec 64) (sv st : List (BitVec 64)) (mF : Mem 64),
        sv.length = 99 → st.length = 6336 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → validFratRpnEq probBs) →
        (bnScrAny (workPtr + 792#64) ⋆
          (array64 workPtr sv ⋆ array64 (workPtr + 7992#64) st ⋆
            array64 (workPtr + 58680#64) tail0 ⋆
            array64 probPtr hdr ⋆ array64 (probPtr + 32#64) lhsWXs ⋆
            array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆ R)) mF →
        Q (rc, ()) mF := by
      intro rc sv st mF hsvL hstL hrc hok hmF
      obtain ⟨p1', p2', t1', t2', ga', gb', q', r', g', hwf', hmScrF⟩ := unpack_bnScrAny hmF
      have hlen' :
          (sv ++ p1' ++ p2' ++ t1' ++ t2' ++ ga' ++ gb' ++ q' ++ r' ++ g' ++ st ++ tail0).length =
          wXs.length := by
        rcases hwf' with ⟨hp1', hp2', ht1', ht2', hga', hgb', hq', hr', hg'⟩
        simp [hsvL, hp1', hp2', ht1', ht2', hga', hgb', hq', hr', hg', hstL, htail0L]; omega
      have hmJoinF : (bytes probPtr probBs ⋆
          array64 workPtr
            (sv ++ p1' ++ p2' ++ t1' ++ t2' ++ ga' ++ gb' ++ q' ++ r' ++ g' ++ st ++ tail0) ⋆
          R) mF := by
        rw [hbytesEq, hpSplit,
          bn_work_eq workPtr sv p1' p2' t1' t2' ga' gb' q' r' g' st tail0 hsvL hwf' hstL]
        have hac : (bnScrMem (workPtr + 792#64) p1' p2' t1' t2' ga' gb' q' r' g' ⋆
            (array64 workPtr sv ⋆ array64 (workPtr + 7992#64) st ⋆
              array64 (workPtr + 58680#64) tail0 ⋆
              array64 probPtr hdr ⋆ array64 (probPtr + 32#64) lhsWXs ⋆
              array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆ R)) =
            ((array64 probPtr hdr ⋆ array64 (probPtr + 32#64) lhsWXs ⋆
                array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs) ⋆
              (array64 workPtr sv ⋆
                bnScrMem (workPtr + 792#64) p1' p2' t1' t2' ga' gb' q' r' g' ⋆
                array64 (workPtr + 7992#64) st ⋆ array64 (workPtr + 58680#64) tail0) ⋆ R) := by
          generalize bnScrMem (workPtr + 792#64) p1' p2' t1' t2' ga' gb' q' r' g' = Pscr
          ac_rfl
        exact hac ▸ hmScrF
      exact hQ rc _ mF hlen' hrc hok hmJoinF
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_load_array64 (i := 1) (by dsimp [Arg.val]) (by omega) hm0 ?_
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_load_array64 (i := 2) (by dsimp [Arg.val]) (by omega) hm0 ?_
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_load_array64 (i := 3) (by dsimp [Arg.val]) (by omega) hm0 ?_
    have hh1 : hdr[1]'(by omega) = pWords[1]! := by
      rw [← getElem!_pos hdr 1 (by omega)]; exact hg1
    have hh2 : hdr[2]'(by omega) = pWords[2]! := by
      rw [← getElem!_pos hdr 2 (by omega)]; exact hg2
    have hh3 : hdr[3]'(by omega) = pWords[3]! := by
      rw [← getElem!_pos hdr 3 (by omega)]; exact hg3
    t_wp_unfold
    have hm0Any : (bnScrAny (workPtr + 792#64) ⋆
        (array64 (probPtr + 32#64) lhsWXs ⋆ array64 workPtr lhsSave0 ⋆
          array64 (workPtr + 7992#64) stk0 ⋆
          array64 probPtr hdr ⋆ array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆
          array64 (workPtr + 58680#64) tail0 ⋆ R)) mInit := by
      have hm0Scr : (bnScrMem (workPtr + 792#64) p1_0 p2_0 t1_0 t2_0 ga0 gb0 q0 r0 g0 ⋆
          (array64 (probPtr + 32#64) lhsWXs ⋆ array64 workPtr lhsSave0 ⋆
            array64 (workPtr + 7992#64) stk0 ⋆
            array64 probPtr hdr ⋆ array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆
            array64 (workPtr + 58680#64) tail0 ⋆ R)) mInit := by framecalc using hm0
      exact sep_mono (fun _ => bnScrMem_intro_any hwf0) hm0Scr
    have hmEvalL : (array64 (probPtr + 32#64) lhsWXs ⋆ array64 workPtr lhsSave0 ⋆
        bnScrAny (workPtr + 792#64) ⋆ array64 (workPtr + 7992#64) stk0 ⋆
        (array64 probPtr hdr ⋆ array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆
          array64 (workPtr + 58680#64) tail0 ⋆ R)) mInit := by
      have hac : (bnScrAny (workPtr + 792#64) ⋆
          (array64 (probPtr + 32#64) lhsWXs ⋆ array64 workPtr lhsSave0 ⋆
            array64 (workPtr + 7992#64) stk0 ⋆
            array64 probPtr hdr ⋆ array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆
            array64 (workPtr + 58680#64) tail0 ⋆ R)) =
          (array64 (probPtr + 32#64) lhsWXs ⋆ array64 workPtr lhsSave0 ⋆
            bnScrAny (workPtr + 792#64) ⋆ array64 (workPtr + 7992#64) stk0 ⋆
            (array64 probPtr hdr ⋆ array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆
              array64 (workPtr + 58680#64) tail0 ⋆ R)) := by ac_rfl
      exact hac ▸ hm0Any
    apply frat_bn_eval_expr_call_wp hEval lhsWXs lhsSave0 stk0
      (by dsimp [Arg.val]; rw [hh2, hlhsWL])
      (by rw [hlhsWL]; omega)
      hlhs0L hstk0L
      (by dsimp [Arg.val]; exact hmEvalL)
    intro rcL stk1 m1 hstk1L hrcL hokL hm1
    dsimp only [Arg.val] at hokL hm1
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]
      refine hFinishAny 0#64 lhsSave0 stk1 m1 hlhs0L hstk1L (Or.inl rfl) (by simp) ?_
      have hac : (array64 (probPtr + 32#64) lhsWXs ⋆ array64 workPtr lhsSave0 ⋆
          bnScrAny (workPtr + 792#64) ⋆ array64 (workPtr + 8#64 * 999#64) stk1 ⋆
          (array64 probPtr hdr ⋆ array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆
            array64 (workPtr + 58680#64) tail0 ⋆ R)) =
          (bnScrAny (workPtr + 792#64) ⋆
            (array64 workPtr lhsSave0 ⋆ array64 (workPtr + 7992#64) stk1 ⋆
              array64 (workPtr + 58680#64) tail0 ⋆
              array64 probPtr hdr ⋆ array64 (probPtr + 32#64) lhsWXs ⋆
              array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆ R)) := by
        rw [show (8#64 : BitVec 64) * 999#64 = 7992#64 by decide]; ac_rfl
      exact hac ▸ hm1
    · intro hrcLNzB
      dsimp only [Arg.val, CmpOp.evalBits] at hrcLNzB
      have hrcL1 : rcL = 1#64 :=
        hrcL.elim (fun h0 => absurd h0 (of_decide_eq_false hrcLNzB)) id
      obtain ⟨qL, hrunL, hslotL⟩ := hokL hrcL1
      rw [hh1, hh2] at hrunL
      -- Copy `stk1[0..99)` to `workPtr` (`lhsSave`)
      let stkPtr := workPtr + 7992#64
      have h8_999 : (8 : BitVec 64) * 999 = 7992#64 := by decide
      rw [h8_999, show (32 : BitVec 64) = 32#64 from rfl] at hm1
      obtain ⟨pre1, slot1, post1, hpre1Def, hslot1Def, hpost1Def, hpre1L, hslot1L, _, hspStk1⟩ :=
        bnStack_split_slot stkPtr stk1 0 hstk1L (by decide)
      have hpre1Nil : pre1 = [] := List.eq_nil_of_length_eq_zero hpre1L
      have hslot1Eq : slot1 = stk1.extract 0 99 := hslot1Def
      apply frat_bn_copy_call_wp hCopy lhsSave0 slot1
        (R := array64 stkPtr pre1 ⋆
          array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * 0 + 99))) post1 ⋆
          bnScrAny (workPtr + 792#64) ⋆
          array64 probPtr hdr ⋆ array64 (probPtr + 32#64) lhsWXs ⋆
          array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆
          array64 (workPtr + 58680#64) tail0 ⋆ R)
        (by dsimp [Arg.val]; omega) (by dsimp [Arg.val]; omega)
        (by
          dsimp only [Arg.val]
          rw [h8_999]
          have hstk0_add : stkPtr + BitVec.ofNat 64 (8 * (99 * 0)) = stkPtr := by
            change stkPtr + 0#64 = stkPtr; exact BitVec.add_zero stkPtr
          rw [hstk0_add] at hspStk1
          rw [hspStk1] at hm1
          dsimp [stkPtr, hdr, lhsWXs, rhsWXs, lw] at hm1 ⊢
          generalize bnScrAny (workPtr + 792#64) = Pscr at hm1 ⊢
          framecalc using hm1)
      intro m2 hm2
      dsimp only [Arg.val] at hm2
      rw [h8_999] at hm2
      have hcopyEq : slot1.take (BitVec.toNat (99 : BitVec 64)) ++
          lhsSave0.drop (BitVec.toNat (99 : BitVec 64)) = slot1 := by
        change slot1.take 99 ++ lhsSave0.drop 99 = slot1
        rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]
      rw [hcopyEq] at hm2
      have hslot1Inv : BnSlotInv slot1 qL := hslot1Eq ▸ hslotL
      have hstk0_add : stkPtr + BitVec.ofNat 64 (8 * (99 * 0)) = stkPtr := by
        change stkPtr + 0#64 = stkPtr; exact BitVec.add_zero stkPtr
      have hspStk1' := hspStk1
      rw [hstk0_add] at hspStk1'
      have hrhsPtrEq : probPtr + (8 : BitVec 64) * ((4 : BitVec 64) + hdr[2]'(by omega)) =
          probPtr + BitVec.ofNat 64 (8 * (4 + lw)) := by
        change probPtr + 8#64 * (4#64 + hdr[2]'(by omega)) = _
        rw [hh2, show pWords[2]! = BitVec.ofNat 64 lw by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt pWords[2]!.isLt]]
        exact hptrR
      have hrhsWordsEq :
          ((totalWords - (4 : BitVec 64)) - hdr[2]'(by omega)).toNat = rhsWXs.length := by
        change ((totalWords - 4#64) - hdr[2]'(by omega)).toNat = rhsWXs.length
        rw [hh2, hrhsWL]
        have ht1 : (totalWords - 4#64).toNat = pWords.length - 4 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                rw [show (4#64).toNat = 4 from rfl]; omega)),
            hpLen]; rfl
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [ht1]; omega)), ht1]
      have hmEvalR : (array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆
          array64 workPtr slot1 ⋆ bnScrAny (workPtr + 792#64) ⋆
          array64 stkPtr stk1 ⋆
          (array64 probPtr hdr ⋆ array64 (probPtr + 32#64) lhsWXs ⋆
            array64 (workPtr + 58680#64) tail0 ⋆ R)) m2 := by
        have hm2' := hm2
        rw [hspStk1']
        dsimp [stkPtr, hdr, lhsWXs, rhsWXs, lw] at hm2' ⊢
        generalize bnScrAny (workPtr + 792#64) = Pscr at hm2' ⊢
        framecalc using hm2'
      apply frat_bn_eval_expr_call_wp hEval rhsWXs slot1 stk1
        (by dsimp [Arg.val]; exact hrhsWordsEq)
        (by rw [hrhsWL]; omega)
        hslot1L hstk1L
        (by dsimp only [Arg.val]; rw [h8_999, hrhsPtrEq]; exact hmEvalR)
      intro rcR stk2 m3 hstk2L hrcR hokR hm3
      dsimp only [Arg.val] at hokR hm3
      rw [h8_999, hrhsPtrEq] at hm3
      have hm3Any : (bnScrAny (workPtr + 792#64) ⋆
          (array64 workPtr slot1 ⋆ array64 (workPtr + 7992#64) stk2 ⋆
            array64 (workPtr + 58680#64) tail0 ⋆
            array64 probPtr hdr ⋆ array64 (probPtr + 32#64) lhsWXs ⋆
            array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆ R)) m3 := by
        have hac : (array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆
            array64 workPtr slot1 ⋆ bnScrAny (workPtr + 792#64) ⋆
            array64 (workPtr + 7992#64) stk2 ⋆
            (array64 probPtr hdr ⋆ array64 (probPtr + 32#64) lhsWXs ⋆
              array64 (workPtr + 58680#64) tail0 ⋆ R)) =
            (bnScrAny (workPtr + 792#64) ⋆
              (array64 workPtr slot1 ⋆ array64 (workPtr + 7992#64) stk2 ⋆
                array64 (workPtr + 58680#64) tail0 ⋆
                array64 probPtr hdr ⋆ array64 (probPtr + 32#64) lhsWXs ⋆
                array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆ R)) := by ac_rfl
        exact hac ▸ hm3
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · intro _; rw [wp_ret]
        exact hFinishAny 0#64 slot1 stk2 m3 hslot1L hstk2L (Or.inl rfl) (by simp) hm3Any
      · intro hrcRNzB
        dsimp only [Arg.val, CmpOp.evalBits] at hrcRNzB
        have hrcR1 : rcR = 1#64 :=
          hrcR.elim (fun h0 => absurd h0 (of_decide_eq_false hrcRNzB)) id
        obtain ⟨qR, hrunR, hslotR⟩ := hokR hrcR1
        rw [hh3, hrhsWordsEq, hrhsWL] at hrunR
        have hValidOfEq : qL = qR → validFratRpnEq probBs := fun hqEq =>
          validFratRpnEq_of_evals hdiv h32 (by rw [hpLen, htotW]) hpVal hmag hlOpsNz hrOpsNz
            hlWPos (by rw [hpLen]; exact hltW) hrunL hrunR hqEq
        have hRFrame : (bnScrAny (workPtr + 792#64) ⋆
            (array64 workPtr slot1 ⋆ array64 (workPtr + 7992#64) stk2 ⋆
              (array64 (workPtr + 58680#64) tail0 ⋆
                array64 probPtr hdr ⋆ array64 (probPtr + 32#64) lhsWXs ⋆
                array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆ R))) =
            (bnScrAny (workPtr + 792#64) ⋆
              (array64 workPtr slot1 ⋆ array64 (workPtr + 7992#64) stk2 ⋆
                array64 (workPtr + 58680#64) tail0 ⋆
                array64 probPtr hdr ⋆ array64 (probPtr + 32#64) lhsWXs ⋆
                array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆ R)) := by ac_rfl
        exact frat_eval_bn_cmp_slots_wp hMul hCmp hslot1L hstk2L hslot1Inv hslotR
          (hRFrame.symm ▸ hm3Any)
          fun rc mF hrc hok hmF =>
            hFinishAny rc slot1 stk2 mF hslot1L hstk2L hrc (fun h1 => hValidOfEq (hok h1))
              (hRFrame ▸ hmF)

end LeanQbe.T.Examples.GrindCheckers.Field.Proofs
