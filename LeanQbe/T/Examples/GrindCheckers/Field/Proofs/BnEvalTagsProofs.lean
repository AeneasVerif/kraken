/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Field.Spec
public import LeanQbe.T.Examples.GrindCheckers.Field.Program
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.Helpers
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64EvalProofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.BnGcdReduceProofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.BnArithProofs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.WPLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# Shared Combinators and Tag Steps (`8, 10, 9, 11, 5, 4`) for `frat_bn_eval_expr`
(`GrindCheckers.Field.Proofs.BnEvalTagsProofs`)

Provides separation-logic frame helpers (`BnEvalMem`, `BnExitOk`, `BnStepJoinOk`), word-slice copy
from the RPN instruction stream (`frat_bn_copy_from_words_wp`), reusable top-of-stack negation and
inversion WP helpers (`bn_neg_top_wp`, `bn_inv_top_wp`), and verified tag-dispatch proofs for
tags `8, 10, 9, 11, 5, 4` (`framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Field.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.GrindCheckers.Field
open LeanQbe.T.Examples.GrindCheckers.Field.Wire
open LeanQbe.T.Examples.GrindCheckers.Field.Spec

/-! ## 0. Private Arithmetic, List, and Separation-Logic Helpers -/

private theorem bn_lt64_of_not_ule {sp : BitVec 64}
    (h : decide ((64#64 : BitVec 64).toNat ≤ sp.toNat) = false) : sp.toNat < 64 :=
  Nat.lt_of_not_ge (of_decide_eq_false h)

private theorem bn_le_of_not_ugt {a b : BitVec 64}
    (h : decide (b.toNat < a.toNat) = false) : a.toNat ≤ b.toNat :=
  Nat.le_of_not_lt (of_decide_eq_false h)

private theorem bn_eq0_of_not_ugt0 {a : BitVec 64}
    (h : decide ((0#64 : BitVec 64).toNat < a.toNat) = false) : a.toNat = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (of_decide_eq_false h))

private theorem bn_bit01_of_lt2 {v : BitVec 64} (h : v.toNat < 2) : v = 0#64 ∨ v = 1#64 :=
  match hv : v.toNat, h with
  | 0, _ => Or.inl (BitVec.eq_of_toNat_eq hv)
  | 1, _ => Or.inr (BitVec.eq_of_toNat_eq hv)

private theorem bn_add_le_of_le_sub {a b c : Nat} (h : a ≤ b - c) (hc : c ≤ b) : c + a ≤ b := by
  rw [Nat.add_comm]; exact Nat.add_le_of_le_sub hc h

private theorem bn_bv_add_toNat_of_le {a b : BitVec 64} {n : Nat}
    (h : a.toNat + b.toNat ≤ n) (hn : n < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h hn)]

private theorem bn_bv_sub_toNat_of_le {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

private theorem bn_neg_beq_eq {v : BitVec 64} {w : Nat} (hv : v.toNat = w) :
    (v == 1#64) = (w == 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← hv]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

private theorem bn_ratOfSigned_eq_div (isNegB : Bool) (nNat dNat : Nat) :
    ratOfSigned isNegB nNat dNat =
      (((if isNegB = true then -(nNat : Int) else (nNat : Int) : Int) : Rat) / (dNat : Rat)) := by
  have hcast (k : Nat) : ((k : Int) : Rat) = (k : Rat) := Rat.ext (by simp) (by simp)
  rw [ratOfSigned_eq_divInt]
  cases isNegB <;> simp [Rat.div_def, Rat.divInt_eq_div, hcast]

private theorem bn_take1_eq {xs : List (BitVec 64)} {n : Nat} {v : BitVec 64}
    (hL : xs.length = n + 1) (h0 : xs[0]! = v) : xs.take 1 = [v] := by
  cases xs with
  | nil => exact absurd hL (Nat.zero_ne_add_one n)
  | cons x _ => rw [show x = v from h0]; rfl

private theorem bn_set0_get0 {xs : List (BitVec 64)} {v : BitVec 64}
    (hpos : 0 < xs.length) : (xs.set 0 v)[0]! = v := by
  rw [getElem!_pos _ 0 (by rw [List.length_set]; exact hpos), List.getElem_set_self]

private theorem bn_len3_set12 {hdr : List (BitVec 64)} {v0 v1 v2 : BitVec 64}
    (hhL : hdr.length = 3) (h0 : hdr[0]! = v0) : ((hdr.set 1 v1).set 2 v2) = [v0, v1, v2] := by
  match hdr, hhL, h0 with
  | [x0, _, _], _, h0 => rw [show x0 = v0 from h0]; rfl

private theorem wp_load_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base arrBase : BitVec 64} (idx : Nat) {k : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : BitVec 64 → Expr Val Cont rs}
    (ha : base + k.val * 8#64 = arrBase + BitVec.ofNat 64 (8 * idx))
    (hi : idx < xs.length)
    (hm : (array64 arrBase xs ⋆ R) m)
    (hc : wp Γ Q X (cont xs[idx]!) m) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) k (Arg.imm 8#64)) fun p1 =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var p1.fst)) fun p2 =>
       Expr.load i64 (Arg.var p2.fst) cont) m := by
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := idx) (by dsimp only [Arg.val]; exact ha) hi hm ?_
  rwa [getElem!_pos xs idx hi] at hc

private theorem wp_store_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base arrBase : BitVec 64} (idx : Nat) {k v : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (ha : base + k.val * 8#64 = arrBase + BitVec.ofNat 64 (8 * idx))
    (hi : idx < xs.length)
    (hm : (array64 arrBase xs ⋆ R) m)
    (hc : ∀ m', (array64 arrBase (xs.set idx v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) k (Arg.imm 8#64)) fun p1 =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var p1.fst)) fun p2 =>
       Expr.store v (Arg.var p2.fst) cont) m := by
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  exact wp_store_array64 (i := idx) (by dsimp only [Arg.val]; exact ha) hi hm hc

private def bnScrRestT2 (scrBase : BitVec 64)
    (p1 p2 t1 ga gb q r g : List (BitVec 64)) : Mem 64 → Prop :=
  array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
  array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 3200#64) ga ⋆
  array64 (scrBase + 4000#64) gb ⋆ array64 (scrBase + 4800#64) q ⋆
  array64 (scrBase + 5600#64) r ⋆ array64 (scrBase + 6400#64) g

private theorem bnScrMem_eq_t2 (scrBase : BitVec 64)
    (p1 p2 t1 t2 ga gb q r g : List (BitVec 64)) :
    bnScrMem scrBase p1 p2 t1 t2 ga gb q r g =
      array64 (scrBase + 2400#64) t2 ⋆ bnScrRestT2 scrBase p1 p2 t1 ga gb q r g := by
  unfold bnScrMem bnScrRestT2; ac_rfl

private def bnScrRestT12 (scrBase : BitVec 64)
    (p1 p2 ga gb q r g : List (BitVec 64)) : Mem 64 → Prop :=
  array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
  array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
  array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
  array64 (scrBase + 6400#64) g

private theorem bnScrMem_eq_t12 (scrBase : BitVec 64)
    (p1 p2 t1 t2 ga gb q r g : List (BitVec 64)) :
    bnScrMem scrBase p1 p2 t1 t2 ga gb q r g =
      array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
        bnScrRestT12 scrBase p1 p2 ga gb q r g := by
  unfold bnScrMem bnScrRestT12; ac_rfl

private theorem bnScr_to_any {scrBase : BitVec 64}
    {p1 p2 t1 t2 ga gb q r g : List (BitVec 64)} {R' : Mem 64 → Prop} {m : Mem 64}
    (hwf : BnScrWf p1 p2 t1 t2 ga gb q r g)
    (hm : (bnScrMem scrBase p1 p2 t1 t2 ga gb q r g ⋆ R') m) :
    (bnScrAny scrBase ⋆ R') m :=
  sep_mono (fun _ => bnScrMem_intro_any hwf) hm

/-! ## 1. Loop Memory Predicate, Join Combinators, and Stream Slice Copy -/

@[expose] public def BnEvalMem (wordsPtr stkPtr workPtr : BitVec 64)
    (wXs lhsSave stk : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 stkPtr stk ⋆ array64 wordsPtr wXs ⋆ array64 workPtr lhsSave ⋆
    bnScrAny (workPtr + 792#64) ⋆ R

@[expose] public def BnExitOk (Q : Post [i64]) (wordsPtr stkPtr workPtr : BitVec 64)
    (wXs lhsSave : List (BitVec 64)) (R : Mem 64 → Prop) : Prop :=
  ∀ (stk' : List (BitVec 64)) (ml' : Mem 64),
    stk'.length = 6336 →
    BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk' R ml' →
    Q (0#64, ()) ml'

@[expose] public def BnStepJoinOk (wXs lhsSave : List (BitVec 64))
    (wordsPtr stkPtr workPtr : Val i64) (R : Mem 64 → Prop)
    (rem s : Nat) (rstk : List Rat) (J : Cont [i64, i64]) : Prop :=
  ∀ (pos' sp' : Val i64) (stk' : List (BitVec 64)) (rstk' : List Rat)
    (rem' s' : Nat) (ml' : Mem 64),
    pos'.toNat ≤ wXs.length →
    stk'.length = 6336 →
    BnStackInv stk' sp'.toNat rstk' →
    stepRpnRat rem s rstk = some (rem', s', rstk') →
    rem' = wXs.length - pos'.toNat →
    s' = limbsVal wXs >>> (64 * pos'.toNat) →
    BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk' R ml' →
    J (pos', sp', ()) ml'

public theorem bn_wp_forward_join2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wXs lhsSave : List (BitVec 64)} {wordsPtr stkPtr workPtr : Val i64}
    {R : Mem 64 → Prop} {rem s : Nat} {rstk : List Rat}
    {Js : Cont [i64, i64]}
    {rest : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hJs : BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R rem s rstk Js)
    (hk : ∀ (J' : Cont [i64, i64]),
      BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R rem s rstk J' →
      wp Γ Q X (rest (J', ())) m) :
    wp Γ Q X
      (Expr.group
        (fun _ => Blocks.cons
          (fun (p : Tup Val [i64, i64]) => Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ()))
          Blocks.nil)
        rest) m := by
  refine wp_join
    (fun (p : Tup Val [i64, i64]) => Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ()))
    (fun J' => rest (J', ())) (fun p ml => Js p ml) ?_ ?_
  · intro ⟨a, b, ⟨⟩⟩ ml hml; rw [wp_jump]; exact hml
  · intro J' hJ'
    apply hk J'
    intro pos' sp' stk' rstk' rem' s' ml' hp hlen hinv hstep hrem hs' hm'
    exact hJ' (pos', sp', ()) ml'
      (hJs pos' sp' stk' rstk' rem' s' ml' hp hlen hinv hstep hrem hs' hm')

public theorem bn_words_addr_8mul (base idx : BitVec 64) :
    base + (8 : BitVec 64) * idx = base + BitVec.ofNat 64 (8 * idx.toNat) := by
  congr 1

public theorem bn_wp_load_words {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {wordsPtr stkPtr workPtr : BitVec 64} {wXs lhsSave stk : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {idx : Nat} {a : Arg Val i64}
    {k : BitVec 64 → Expr Val Cont rs}
    (ha : a.val = wordsPtr + BitVec.ofNat 64 (8 * idx))
    (hi : idx < wXs.length)
    (hm : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk R m)
    (hk : wp Γ Q X (k wXs[idx]!) m) :
    wp Γ Q X (Expr.load i64 a k) m := by
  have hm' : (array64 wordsPtr wXs ⋆
      (array64 stkPtr stk ⋆ array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R)) m := by
    unfold BnEvalMem at hm; exact sep_cast hm (by ac_rfl)
  refine wp_load_array64 ha hi hm' ?_
  rwa [getElem!_pos wXs idx hi] at hk

/-- Copy `n` words from `wordsPtr + 8 * off` (`off + n ≤ wXs.length`) into `dstXs`. -/
public theorem frat_bn_copy_from_words_wp {Γ : Env} (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst src n : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64}
    {wordsPtr : BitVec 64} (dstXs wXs : List (BitVec 64)) (off : Nat) {R' : Mem 64 → Prop}
    (hsrc : src.val = wordsPtr + BitVec.ofNat 64 (8 * off))
    (hoff : off + n.val.toNat ≤ wXs.length)
    (hdst : n.val.toNat ≤ dstXs.length)
    (hm : (array64 dst.val dstXs ⋆ array64 wordsPtr wXs ⋆ R') m)
    (hk : ∀ dstXs' m',
      dstXs'.length = dstXs.length →
      limbsVal (dstXs'.take n.val.toNat) =
        (limbsVal wXs >>> (64 * off)) % 2 ^ (64 * n.val.toNat) →
      (array64 dst.val dstXs' ⋆ array64 wordsPtr wXs ⋆ R') m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy" (dst, src, n, ()) k) m := by
  obtain ⟨mid, hmid⟩ : ∃ l, l = wXs.extract off (off + n.val.toNat) := ⟨_, rfl⟩
  have hmidL : mid.length = n.val.toNat := by
    rw [hmid, List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.length_take,
      List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hoff)]
  have hsp := array64_extract_range wordsPtr wXs off n.val.toNat hoff
  obtain ⟨Rext, hRext⟩ : ∃ P : Mem 64 → Prop, P =
      (array64 wordsPtr (wXs.take off) ⋆
        array64 (wordsPtr + BitVec.ofNat 64 (8 * (off + n.val.toNat)))
          (wXs.drop (off + n.val.toNat)) ⋆ R') := ⟨_, rfl⟩
  have hmSub : (array64 dst.val dstXs ⋆ array64 src.val mid ⋆ Rext) m := by
    rw [hRext, hsrc, hmid]; rw [hsp] at hm; exact sep_cast hm (by ac_rfl)
  apply frat_bn_copy_call_wp hCopy dstXs mid hdst (Nat.le_of_eq hmidL.symm) hmSub
  intro m' hm'
  let dstXs' := mid.take n.val.toNat ++ dstXs.drop n.val.toNat
  have hdst'L : dstXs'.length = dstXs.length :=
    list_take_drop_len (Nat.le_of_eq hmidL.symm) hdst
  have hdst'V : limbsVal (dstXs'.take n.val.toNat) =
      (limbsVal wXs >>> (64 * off)) % 2 ^ (64 * n.val.toNat) := by
    dsimp only [dstXs']
    rw [list_take_drop_take (Nat.le_of_eq hmidL.symm),
      List.take_of_length_le (Nat.le_of_eq hmidL), hmid]
    exact limbsVal_extract wXs off n.val.toNat
  have hmOut : (array64 dst.val dstXs' ⋆ array64 wordsPtr wXs ⋆ R') m' := by
    rw [hRext, hsrc, hmid] at hm'
    rw [hsp]; dsimp only [dstXs']; rw [hmid]; exact sep_cast hm' (by ac_rfl)
  exact hk dstXs' m' hdst'L hdst'V hmOut

/-! ## 1b. Private `BnEvalMem` Slot-Split / Rejoin Helpers -/

private def bnEvalSlotRestNoW (stkPtr workPtr : BitVec 64)
    (lhsSave pre post : List (BitVec 64)) (idx : Nat) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 stkPtr pre ⋆
    array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * idx + 99))) post ⋆
    array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R

private def bnEvalSlotRest (wordsPtr stkPtr workPtr : BitVec 64)
    (wXs lhsSave pre post : List (BitVec 64)) (idx : Nat) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 stkPtr pre ⋆
    array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * idx + 99))) post ⋆
    array64 wordsPtr wXs ⋆ array64 workPtr lhsSave ⋆
    bnScrAny (workPtr + 792#64) ⋆ R

private theorem bnEvalSlotRest_eq_noW (wordsPtr stkPtr workPtr : BitVec 64)
    (wXs lhsSave pre post : List (BitVec 64)) (idx : Nat) (R : Mem 64 → Prop) :
    bnEvalSlotRest wordsPtr stkPtr workPtr wXs lhsSave pre post idx R =
      array64 wordsPtr wXs ⋆ bnEvalSlotRestNoW stkPtr workPtr lhsSave pre post idx R := by
  unfold bnEvalSlotRest bnEvalSlotRestNoW; ac_rfl

private def bnEvalSlotRestNoWork (wordsPtr stkPtr : BitVec 64)
    (wXs pre post : List (BitVec 64)) (idx : Nat) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 stkPtr pre ⋆
    array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * idx + 99))) post ⋆
    array64 wordsPtr wXs ⋆ R

private theorem bnEvalSlotRest_eq_noWork (wordsPtr stkPtr workPtr : BitVec 64)
    (wXs lhsSave pre post : List (BitVec 64)) (idx : Nat) (R : Mem 64 → Prop) :
    bnEvalSlotRest wordsPtr stkPtr workPtr wXs lhsSave pre post idx R =
      array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆
        bnEvalSlotRestNoWork wordsPtr stkPtr wXs pre post idx R := by
  unfold bnEvalSlotRest bnEvalSlotRestNoWork; ac_rfl

private theorem bnEvalMem_split_slot {wordsPtr stkPtr workPtr slotPtr : BitVec 64}
    {wXs lhsSave stk pre slotXs post : List (BitVec 64)} {idx : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (haddr : slotPtr = stkPtr + BitVec.ofNat 64 (8 * (99 * idx)))
    (hspStk : array64 stkPtr stk = array64 stkPtr pre ⋆
      array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * idx))) slotXs ⋆
      array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * idx + 99))) post)
    (hm : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk R m) :
    (array64 slotPtr slotXs ⋆ bnEvalSlotRest wordsPtr stkPtr workPtr wXs lhsSave pre post idx R)
      m := by
  unfold BnEvalMem at hm; unfold bnEvalSlotRest
  rw [hspStk, ← haddr] at hm; exact sep_cast hm (by ac_rfl)

private theorem bnEvalMem_join_slot {wordsPtr stkPtr workPtr slotPtr : BitVec 64}
    {wXs lhsSave pre slot' post : List (BitVec 64)} {idx : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (haddr : slotPtr = stkPtr + BitVec.ofNat 64 (8 * (99 * idx)))
    (hjStk : array64 stkPtr pre ⋆
      array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * idx))) slot' ⋆
      array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * idx + 99))) post =
      array64 stkPtr (pre ++ slot' ++ post))
    (hm : (array64 slotPtr slot' ⋆
      bnEvalSlotRest wordsPtr stkPtr workPtr wXs lhsSave pre post idx R) m) :
    BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave (pre ++ slot' ++ post) R m := by
  unfold BnEvalMem; unfold bnEvalSlotRest at hm
  rw [← hjStk, ← haddr]; exact sep_cast hm (by ac_rfl)

private theorem bn_push_slot_mem {wordsPtr stkPtr workPtr dstPtr sp : BitVec 64}
    {wXs lhsSave stk pre slot' post : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {q : Rat} {rstk : List Rat}
    (hspLt : sp.toNat < 64) (hinv : BnStackInv stk sp.toNat rstk)
    (hpreDef : pre = stk.take (99 * sp.toNat))
    (hpostDef : post = stk.drop (99 * sp.toNat + 99))
    (hdstAddr : dstPtr = stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat)))
    (hslot' : BnSlotInv slot' q)
    (hm : (array64 dstPtr slot' ⋆
      bnEvalSlotRest wordsPtr stkPtr workPtr wXs lhsSave pre post sp.toNat R) m) :
    ∃ stk', stk'.length = 6336 ∧ BnStackInv stk' (sp + 1#64).toNat (q :: rstk) ∧
      BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk' R m := by
  have hjStk := bnStack_join_slot stkPtr stk pre slot' post sp.toNat
    hinv.1 hspLt hpreDef hpostDef hslot'.1
  dsimp only at hjStk
  have hsp1N : (sp + 1#64).toNat = sp.toNat + 1 := bv64_add1_toNat_of_lt hspLt (by decide)
  have hinv' := bnStackInv_push hspLt hinv hjStk.1 hjStk.2.2.1 (by rwa [hjStk.2.1])
  rw [← hsp1N] at hinv'
  exact ⟨pre ++ slot' ++ post, hjStk.1, hinv', bnEvalMem_join_slot hdstAddr hjStk.2.2.2 hm⟩

private theorem bn_replace_top_mem {wordsPtr stkPtr workPtr topPtr sp : BitVec 64}
    {wXs lhsSave stk pre slot' post : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {a b : Rat} {restR : List Rat}
    (hsp1 : 1 ≤ sp.toNat) (hinv : BnStackInv stk sp.toNat (a :: restR))
    (hpreDef : pre = stk.take (99 * (sp.toNat - 1)))
    (hpostDef : post = stk.drop (99 * (sp.toNat - 1) + 99))
    (haddr : topPtr = stkPtr + BitVec.ofNat 64 (8 * (99 * (sp.toNat - 1))))
    (hslot' : BnSlotInv slot' b)
    (hm : (array64 topPtr slot' ⋆
      bnEvalSlotRest wordsPtr stkPtr workPtr wXs lhsSave pre post (sp.toNat - 1) R) m) :
    ∃ stk', stk'.length = 6336 ∧ BnStackInv stk' sp.toNat (b :: restR) ∧
      BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk' R m := by
  have hidxLt : sp.toNat - 1 < 64 :=
    Nat.sub_lt_left_of_lt_add hsp1 (Nat.lt_succ_of_le hinv.2.1)
  have hjStk := bnStack_join_slot stkPtr stk pre slot' post (sp.toNat - 1)
    hinv.1 hidxLt hpreDef hpostDef hslot'.1
  dsimp only at hjStk
  have hinv' := bnStackInv_replace_top hsp1 hinv hjStk.1 hjStk.2.2.1 (by rwa [hjStk.2.1])
  exact ⟨pre ++ slot' ++ post, hjStk.1, hinv', bnEvalMem_join_slot haddr hjStk.2.2.2 hm⟩

/-! ## 2. Canonical `BnSlotInv` Constructors for Literals, Negation, and Nonzero Check -/

public theorem bnSlotInv_of_u64_lit {sv nl mag : BitVec 64}
    {num den : List (BitVec 64)}
    (hnL : num.length = 48) (hdL : den.length = 48)
    (hd0 : den[0]! = 1#64)
    (hnl : nl = if mag = 0#64 then 0#64 else 1#64)
    (hsv0 : mag = 0#64 → sv = 0#64)
    (hsv01 : sv = 0#64 ∨ sv = 1#64)
    (hnum0 : mag ≠ 0#64 → num[0]! = mag) :
    BnSlotInv ([sv, nl, 1#64] ++ num ++ den)
      (ratOfSigned (sv == 1#64) mag.toNat 1) := by
  by_cases hm0 : mag = 0#64
  · subst hm0
    rw [hsv0 rfl, hnl, ite_eq_left rfl, BitVec.toNat_zero, ratOfSigned_zero_num]
    exact bnSlotInv_zero hnL hdL hd0
  · rw [hnl, ite_eq_right hm0]
    have hmagPos : 0 < mag.toNat := bv64_toNat_pos_of_ne hm0
    have hnum1 : num.take 1 = [mag] := bn_take1_eq hnL (hnum0 hm0)
    have hden1 : den.take 1 = [1#64] := bn_take1_eq hdL hd0
    refine bnSlotInv_of_parts hnL hdL (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
    · rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hnum1, limbsVal_singleton]
      exact limbLenNat_eq_one_of_pos_lt hmagPos mag.isLt
    · rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hden1, limbsVal_singleton]
      exact limbLenNat_eq_one_of_pos_lt (by decide) (by decide)
    · rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hnum1, limbsVal_singleton]
      exact hsv01.elim Or.inl (fun h1 => Or.inr ⟨h1, hmagPos⟩)
    · rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hden1, limbsVal_singleton]; decide
    · rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hnum1, hden1,
        limbsVal_singleton, limbsVal_singleton]
      rfl

public theorem bnSlotInv_of_trimmed_nat {nl : Nat} {num den : List (BitVec 64)}
    (hnL : num.length = 48) (hdL : den.length = 48) (hnl48 : nl ≤ 48)
    (hd0 : den[0]! = 1#64) :
    let tn := trimLenLoop num nl
    BnSlotInv ([0#64, BitVec.ofNat 64 tn, 1#64] ++ num ++ den)
      ((limbsVal (num.take nl) : Nat) : Rat) := by
  intro tn
  have htn48 : tn ≤ 48 := Nat.le_trans (trimLenLoop_le num nl) hnl48
  have htn_to : (BitVec.ofNat 64 tn).toNat = tn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt htn48 (by decide))]
  have hden1 : den.take 1 = [1#64] := bn_take1_eq hdL hd0
  have hnlNum : nl ≤ num.length := hnL ▸ hnl48
  have htk : limbsVal (num.take tn) = limbsVal (num.take nl) := limbsVal_trimLenLoop num nl hnlNum
  refine bnSlotInv_of_parts hnL hdL (by rw [htn_to]; exact htn48) (by decide) (by decide)
    ?_ ?_ (Or.inl rfl) ?_ ?_
  · rw [htn_to, htk]; exact limbLenNat_trimLenLoop (xs := num) (n := nl) hnlNum
  · rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hden1, limbsVal_singleton]
    exact limbLenNat_eq_one_of_pos_lt (by decide) (by decide)
  · rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hden1, limbsVal_singleton]; decide
  · rw [htn_to, show (1#64 : BitVec 64).toNat = 1 from rfl, hden1, htk, limbsVal_singleton,
      show (0#64 == 1#64) = false from rfl]
    exact (rat_div_nat_one _).symm

public theorem bnSlotInv_neg_nz {hdr num den : List (BitVec 64)} {a : Rat}
    (hhL : hdr.length = 3) (hnL : num.length = 48) (hdL : den.length = 48)
    (hslot : BnSlotInv (hdr ++ num ++ den) a) (hnNz : hdr[1]! ≠ 0#64) :
    BnSlotInv ((hdr.set 0 (1#64 - hdr[0]!)) ++ num ++ den) (-a) := by
  match hdr, hhL, hslot, hnNz with
  | [h0, h1, h2], _, hslot, hnNz =>
    rcases hslot with ⟨_, hnLe, hd1, hdLe, hllN, hllD, hsInv, hdPos, haEq⟩
    change h1.toNat ≤ 48 at hnLe
    change 1 ≤ h2.toNat at hd1
    change h2.toNat ≤ 48 at hdLe
    have hexN : ([h0, h1, h2] ++ num ++ den).extract 3 (3 + h1.toNat) = num.take h1.toNat := by
      rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.append_assoc,
        List.drop_append_of_le_length (Nat.le_refl 3), List.drop_of_length_le (Nat.le_refl 3),
        List.nil_append, List.take_append_of_le_length (by rw [hnL]; exact hnLe)]
    have hexD : ([h0, h1, h2] ++ num ++ den).extract 51 (51 + h2.toNat) = den.take h2.toNat := by
      have h51 : ([h0, h1, h2] ++ num).length = 51 := by rw [List.length_append, hnL]; rfl
      rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.drop_append, h51,
        Nat.sub_self, List.drop_of_length_le (Nat.le_of_eq h51), List.nil_append, List.drop_zero]
    change limbLenNat (limbsVal (([h0, h1, h2] ++ num ++ den).extract 3 (3 + h1.toNat))) =
      h1.toNat at hllN
    change limbLenNat (limbsVal (([h0, h1, h2] ++ num ++ den).extract 51 (51 + h2.toNat))) =
      h2.toNat at hllD
    change h0 = 0#64 ∨ h0 = 1#64 ∧ 0 < limbsVal (([h0, h1, h2] ++ num ++ den).extract 3
      (3 + h1.toNat)) at hsInv
    change 0 < limbsVal (([h0, h1, h2] ++ num ++ den).extract 51 (51 + h2.toNat)) at hdPos
    change a = ratOfSigned (h0 == 1#64)
      (limbsVal (([h0, h1, h2] ++ num ++ den).extract 3 (3 + h1.toNat)))
      (limbsVal (([h0, h1, h2] ++ num ++ den).extract 51 (51 + h2.toNat))) at haEq
    rw [hexN] at hllN hsInv haEq
    rw [hexD] at hllD hdPos haEq
    have hnPos : 0 < limbsVal (num.take h1.toNat) :=
      (limbLenNat_pos_iff _).mp (Nat.lt_of_lt_of_eq (bv64_toNat_pos_of_ne hnNz) hllN.symm)
    refine bnSlotInv_of_parts hnL hdL hnLe hd1 hdLe hllN hllD ?_ hdPos ?_
    · rcases hsInv with h0z | ⟨h01, _⟩
      · rw [h0z]; exact Or.inr ⟨by change 1#64 - 0#64 = 1#64; decide, hnPos⟩
      · rw [h01]; exact Or.inl (by change 1#64 - 1#64 = 0#64; decide)
    · rw [haEq]
      rcases hsInv with h0z | ⟨h01, _⟩
      · rw [h0z]
        change -(ratOfSigned (0#64 == 1#64) _ _) = ratOfSigned ((1#64 - 0#64) == 1#64) _ _
        exact (ratOfSigned_neg false _ _).symm
      · rw [h01]
        change -(ratOfSigned (1#64 == 1#64) _ _) = ratOfSigned ((1#64 - 1#64) == 1#64) _ _
        exact (ratOfSigned_neg true _ _).symm

public theorem bnSlotInv_neg_zero {slotXs : List (BitVec 64)} {a : Rat}
    (hslot : BnSlotInv slotXs a) (hn0 : slotXs[1]! = 0#64) :
    BnSlotInv slotXs (-a) := by
  have ha0 : a = 0 := by
    rcases hslot with ⟨_, _, _, _, _, _, _, _, haEq⟩
    rw [haEq, hn0, BitVec.toNat_zero,
      show slotXs.extract 3 3 = [] by rw [List.extract_eq_take_drop, Nat.sub_self, List.take_zero],
      limbsVal_nil, ratOfSigned_zero_num]
  subst ha0; rw [Rat.neg_zero]; exact hslot

public theorem bnSlotInv_ne_zero_of_nlen_ne {slotXs : List (BitVec 64)} {a : Rat}
    (hslot : BnSlotInv slotXs a) (hnNz : slotXs[1]! ≠ 0#64) : a ≠ 0 := by
  rcases hslot with ⟨_, _, _, _, hllN, _, _, hdPos, haEq⟩
  have hnPos : 0 < limbsVal (slotXs.extract 3 (3 + slotXs[1]!.toNat)) :=
    (limbLenNat_pos_iff _).mp (Nat.lt_of_lt_of_eq (bv64_toNat_pos_of_ne hnNz) hllN.symm)
  intro h0
  rw [haEq, ratOfSigned, ite_eq_right (Nat.ne_of_gt hdPos)] at h0
  have hmul := congrArg (· * (limbsVal (slotXs.extract 51 (51 + slotXs[2]!.toNat)) : Rat)) h0
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (natCast_rat_ne_zero hdPos),
    Rat.mul_one, Rat.zero_mul] at hmul
  have hcastNz := natCast_rat_ne_zero hnPos
  cases hsg : (slotXs[0]! == 1#64)
  · rw [hsg, ite_eq_right (by decide)] at hmul; exact hcastNz hmul
  · rw [hsg, ite_eq_left rfl] at hmul
    have h := congrArg (-·) hmul
    rw [Rat.neg_neg, Rat.neg_zero] at h
    exact hcastNz h

/-! ## 3. Shared Top-of-Stack Negation, Inversion, and 1-Limb Literal Store Helpers -/

/-- Shared WP proof for `if (((u64 *)top)[1] != 0) ((u64 *)top)[0] = 1 - ((u64 *)top)[0];`
(reused by Tag 5 and Tag 1). -/
public theorem bn_neg_top_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wordsPtr stkPtr workPtr sp topPtr : Val i64}
    {wXs lhsSave stk : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    {a : Rat} {restR : List Rat} {kAfter : Expr Val Cont [i64]}
    (hsp1 : 1 ≤ sp.toNat)
    (htopPtr : topPtr = stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 1#64)))
    (hinv : BnStackInv stk sp.toNat (a :: restR))
    (hm : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk R ml)
    (hk : ∀ stk' ml',
      stk'.length = 6336 →
      BnStackInv stk' sp.toNat ((-a) :: restR) →
      BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk' R ml' →
      wp Γ Q X kAfter ml') :
    wp Γ Q X
      (Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) => kAfter) Blocks.nil)
        fun Js =>
        Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p1 =>
        Expr.let_ (op2 (.add i64) (Arg.var topPtr) (Arg.var p1.fst)) fun p2 =>
        Expr.load i64 (Arg.var p2.fst) fun ldn =>
        Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var ldn) (Arg.imm 0#64)) fun p3 =>
        Expr.jnz (Arg.var p3.fst)
          (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p4 =>
           Expr.let_ (op2 (.add i64) (Arg.var topPtr) (Arg.var p4.fst)) fun p5 =>
           Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p6 =>
           Expr.let_ (op2 (.add i64) (Arg.var topPtr) (Arg.var p6.fst)) fun p7 =>
           Expr.load i64 (Arg.var p7.fst) fun lds =>
           Expr.let_ (op2 (.sub i64) (Arg.imm 1#64) (Arg.var lds)) fun p8 =>
           Expr.store (Arg.var p8.fst) (Arg.var p5.fst) (Expr.jump Js.fst ()))
          (Expr.jump Js.fst ())) ml := by
  have hlen : stk.length = 6336 := hinv.1
  have hsub1 : (sp - 1#64).toNat = sp.toNat - 1 := bv64_sub1_toNat_of_pos hsp1
  have hidxLt : sp.toNat - 1 < 64 :=
    Nat.sub_lt_left_of_lt_add hsp1 (Nat.lt_succ_of_le hinv.2.1)
  have haddr : topPtr = stkPtr + BitVec.ofNat 64 (8 * (99 * (sp.toNat - 1))) := by
    rw [htopPtr, bn_slot_addr_eq stkPtr (sp - 1#64) (by rw [hsub1]; exact hidxLt), hsub1]
  obtain ⟨pre, slotXs, post, hpreDef, hslotDef, hpostDef, _, hslotL, _, hspStk⟩ :=
    bnStack_split_slot stkPtr stk (sp.toNat - 1) hlen hidxLt
  obtain ⟨hdr, num, den, hhdrDef, hnumDef, hdenDef, hhdrL, hnumL, hdenL, _, hg1, _, _, _,
    hspSlot⟩ := bnSlot_split3 topPtr slotXs hslotL
  have hslotEq : slotXs = hdr ++ num ++ den := by
    have h1 : hdr ++ num = slotXs.take 51 := by
      rw [hhdrDef, hnumDef, List.extract_eq_take_drop, ← List.take_add]
    rw [h1, hdenDef, List.take_append_drop]
  have htopInv : BnSlotInv slotXs a := by
    have h := bnStackInv_get hinv (idx := sp.toNat - 1) (Nat.sub_lt hsp1 (by decide))
    rw [Nat.sub_self, show (a :: restR)[0]! = a from rfl] at h
    rwa [← hslotDef] at h
  obtain ⟨Rrest, hRrest⟩ : ∃ P : Mem 64 → Prop, P =
      bnEvalSlotRest wordsPtr stkPtr workPtr wXs lhsSave pre post (sp.toNat - 1) R := ⟨_, rfl⟩
  have hmHdr : (array64 topPtr hdr ⋆
      (array64 (topPtr + 24#64) num ⋆ array64 (topPtr + 408#64) den ⋆ Rrest)) ml := by
    have hmS := bnEvalMem_split_slot haddr hspStk hm
    rw [← hRrest, hspSlot] at hmS; exact sep_cast hmS (by ac_rfl)
  intro ⟨Js, ⟨⟩⟩ ⟨hJs, _⟩
  dsimp only
  refine wp_load_off 1 rfl (by rw [hhdrL]; decide) hmHdr ?_
  refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
  · intro hnNzB
    dsimp only [Arg.val, CmpOp.evalBits] at hnNzB
    have hnNz : hdr[1]! ≠ 0#64 := of_decide_eq_true hnNzB
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_load_off 0 rfl (by rw [hhdrL]; decide) hmHdr ?_
    refine wp_step_sub_i64 ?_
    refine wp_store_array64 (i := 0) (by dsimp only [Arg.val]; rfl)
      (by rw [hhdrL]; decide) hmHdr ?_
    intro m1 hm1
    apply hJs () m1
    dsimp only [Arg.val] at hm1
    let hdr' := hdr.set 0 (1#64 - hdr[0]!)
    have hhdr'L : hdr'.length = 3 := by rw [List.length_set, hhdrL]
    let slot' := hdr' ++ num ++ den
    have hjSlot := bnSlot_join3 topPtr hdr' num den hhdr'L hnumL hdenL
    have hm1S : (array64 topPtr slot' ⋆
        bnEvalSlotRest wordsPtr stkPtr workPtr wXs lhsSave pre post (sp.toNat - 1) R) m1 := by
      rw [← hRrest, ← hjSlot.2]; exact sep_cast hm1 (by ac_rfl)
    have hslotNeg : BnSlotInv slot' (-a) :=
      bnSlotInv_neg_nz hhdrL hnumL hdenL (hslotEq ▸ htopInv) hnNz
    obtain ⟨stk', hlen', hinv', hm1Out⟩ :=
      bn_replace_top_mem hsp1 hinv hpreDef hpostDef haddr hslotNeg hm1S
    exact hk stk' m1 hlen' hinv' hm1Out
  · intro hn0B
    dsimp only [Arg.val, CmpOp.evalBits] at hn0B
    have hn0 : slotXs[1]! = 0#64 := by
      rw [← hg1]; exact Classical.not_not.mp (of_decide_eq_false hn0B)
    apply hJs () ml
    have hslotNeg := bnSlotInv_neg_zero htopInv hn0
    have hinv' := bnStackInv_replace_top hsp1 hinv hlen (fun _ _ => rfl) (by rwa [← hslotDef])
    exact hk stk ml hlen hinv' hm

/-- Shared WP proof for `if (((u64 *)top)[1] == 0) return 0; frat_bn_swap_num_den(top, scr_t2);`
(reused by Tag 4, Tag 3, and Tag 7). -/
public theorem bn_inv_top_wp {Γ : Env}
    (hSwap : Γ.Has "frat_bn_swap_num_den" fratBnSwapNumDenSpec)
    {Q : Post [i64]} {X : XPost}
    {wordsPtr stkPtr workPtr sp topPtr tmpPtr : Val i64}
    {wXs lhsSave stk : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    {a : Rat} {restR : List Rat} {kAfter : Tup Val [] → Expr Val Cont [i64]}
    (hsp1 : 1 ≤ sp.toNat)
    (htopPtr : topPtr = stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 1#64)))
    (htmpPtr : tmpPtr = (workPtr + 792#64) + 2400#64)
    (hinv : BnStackInv stk sp.toNat (a :: restR))
    (hm : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk R ml)
    (hExit : BnExitOk Q wordsPtr stkPtr workPtr wXs lhsSave R)
    (hk : ∀ stk' ml',
      a ≠ 0 →
      stk'.length = 6336 →
      BnStackInv stk' sp.toNat (a⁻¹ :: restR) →
      BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk' R ml' →
      wp Γ Q X (kAfter ()) ml') :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p1 =>
       Expr.let_ (op2 (.add i64) (Arg.var topPtr) (Arg.var p1.fst)) fun p2 =>
       Expr.load i64 (Arg.var p2.fst) fun ldn =>
       Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var ldn) (Arg.imm 0#64)) fun p3 =>
       Expr.jnz (Arg.var p3.fst) (Expr.ret (Arg.imm 0#64, ()))
         (Expr.call (as := [i64, i64]) (bs := []) "frat_bn_swap_num_den"
           (Arg.var topPtr, Arg.var tmpPtr, ()) kAfter)) ml := by
  have hlen : stk.length = 6336 := hinv.1
  have hsub1 : (sp - 1#64).toNat = sp.toNat - 1 := bv64_sub1_toNat_of_pos hsp1
  have hidxLt : sp.toNat - 1 < 64 :=
    Nat.sub_lt_left_of_lt_add hsp1 (Nat.lt_succ_of_le hinv.2.1)
  have haddr : topPtr = stkPtr + BitVec.ofNat 64 (8 * (99 * (sp.toNat - 1))) := by
    rw [htopPtr, bn_slot_addr_eq stkPtr (sp - 1#64) (by rw [hsub1]; exact hidxLt), hsub1]
  obtain ⟨pre, slotXs, post, hpreDef, hslotDef, hpostDef, _, hslotL, _, hspStk⟩ :=
    bnStack_split_slot stkPtr stk (sp.toNat - 1) hlen hidxLt
  have htopInv : BnSlotInv slotXs a := by
    have h := bnStackInv_get hinv (idx := sp.toNat - 1) (Nat.sub_lt hsp1 (by decide))
    rw [Nat.sub_self, show (a :: restR)[0]! = a from rfl] at h
    rwa [← hslotDef] at h
  have hmSlot := bnEvalMem_split_slot haddr hspStk hm
  refine wp_load_off 1 rfl (by rw [hslotL]; decide) hmSlot ?_
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro _; rw [wp_ret]; exact hExit stk ml hlen hm
  · intro hnNzB
    dsimp only [Arg.val, CmpOp.evalBits] at hnNzB
    have haNz : a ≠ 0 := bnSlotInv_ne_zero_of_nlen_ne htopInv (of_decide_eq_false hnNzB)
    obtain ⟨scrBase, hscrBase⟩ : ∃ x : BitVec 64, x = workPtr + 792#64 := ⟨_, rfl⟩
    obtain ⟨R0, hR0⟩ : ∃ P : Mem 64 → Prop, P =
        (array64 stkPtr pre ⋆
          array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * (sp.toNat - 1) + 99))) post ⋆
          array64 wordsPtr wXs ⋆ array64 workPtr lhsSave ⋆ R) := ⟨_, rfl⟩
    have hmUnp : (bnScrAny scrBase ⋆ (array64 topPtr slotXs ⋆ R0)) ml := by
      unfold bnEvalSlotRest at hmSlot
      rw [hR0, hscrBase]; exact sep_cast hmSlot (by ac_rfl)
    obtain ⟨p1, p2, t1, t2, ga, gb, q, r, g,
      ⟨hp1L, hp2L, ht1L, ht2L, hgaL, hgbL, hqL, hrL, hgL⟩, hmScr⟩ := unpack_bnScrAny hmUnp
    rw [bnScrMem_eq_t2] at hmScr
    apply frat_bn_swap_call_wp hSwap slotXs t2 a haNz htopInv ht2L
      (R := bnScrRestT2 scrBase p1 p2 t1 ga gb q r g ⋆ R0)
      (by dsimp only [Arg.val]; rw [htmpPtr, ← hscrBase]; exact sep_cast hmScr (by ac_rfl))
    intro slot' t2' m1 ht2'L hslot' hm1
    dsimp only [Arg.val] at hm1
    have hm1Scr : (bnScrMem scrBase p1 p2 t1 t2' ga gb q r g ⋆ (array64 topPtr slot' ⋆ R0)) m1 := by
      rw [bnScrMem_eq_t2]; rw [htmpPtr, ← hscrBase] at hm1; exact sep_cast hm1 (by ac_rfl)
    have hm1Any := bnScr_to_any ⟨hp1L, hp2L, ht1L, ht2'L, hgaL, hgbL, hqL, hrL, hgL⟩ hm1Scr
    have hm1Slot : (array64 topPtr slot' ⋆
        bnEvalSlotRest wordsPtr stkPtr workPtr wXs lhsSave pre post (sp.toNat - 1) R) m1 := by
      unfold bnEvalSlotRest; rw [hR0, hscrBase] at hm1Any; exact sep_cast hm1Any (by ac_rfl)
    obtain ⟨stk', hlen', hinv', hm1Out⟩ :=
      bn_replace_top_mem hsp1 hinv hpreDef hpostDef haddr hslot' hm1Slot
    exact hk stk' m1 haNz hlen' hinv' hm1Out

/-- Shared 1-limb literal tail WP after storing `sv` at `dst[0]` (used by Tag 8 and Tag 10). -/
private theorem bn_store_u64_lit_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pos1 sp dstPtr sv mag : Val i64}
    {hdr1 num den : List (BitVec 64)} {Rrest : Mem 64 → Prop} {m1 : Mem 64}
    {Js : Cont [i64, i64]}
    (hhdr1L : hdr1.length = 3) (hhdr1_0 : hdr1[0]! = sv)
    (hnumL : num.length = 48) (hdenL : den.length = 48)
    (hsv0 : mag = 0#64 → sv = 0#64) (hsv01 : sv = 0#64 ∨ sv = 1#64)
    (hm1 : (array64 dstPtr hdr1 ⋆ (array64 (dstPtr + 24#64) num ⋆
      array64 (dstPtr + 408#64) den ⋆ Rrest)) m1)
    (hDone : ∀ slot' m',
      BnSlotInv slot' (ratOfSigned (sv == 1#64) mag.toNat 1) →
      (array64 dstPtr slot' ⋆ Rrest) m' →
      Js (pos1, sp + 1#64, ()) m') :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p6 =>
       Expr.let_ (op2 (.add i64) (Arg.var dstPtr) (Arg.var p6.fst)) fun p7 =>
       Expr.group
         (fun _ => Blocks.cons
           (fun (p8 : Tup Val [i64]) =>
             Expr.store (Arg.var p8.fst) (Arg.var p7.fst)
               (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p9 =>
                Expr.let_ (op2 (.add i64) (Arg.var dstPtr) (Arg.var p9.fst)) fun p10 =>
                Expr.store (Arg.imm (t := i64) 1#64) (Arg.var p10.fst)
                  (Expr.group
                    (fun _ => Blocks.cons
                      (fun (_ : Tup Val []) =>
                        Expr.let_ (op2 (.mul i64) (Arg.imm 51#64) (Arg.imm 8#64)) fun p51 =>
                        Expr.let_ (op2 (.add i64) (Arg.var dstPtr) (Arg.var p51.fst)) fun p52 =>
                        Expr.store (Arg.imm (t := i64) 1#64) (Arg.var p52.fst)
                          (Expr.let_ (op2 (.add i64) (Arg.var sp) (Arg.imm 1#64)) fun psp =>
                           Expr.jump Js (Arg.var pos1, Arg.var psp.fst, ())))
                      Blocks.nil)
                    fun J2 =>
                    Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var mag) (Arg.imm 0#64)) fun p11 =>
                    Expr.jnz (Arg.var p11.fst)
                      (Expr.let_ (op2 (.mul i64) (Arg.imm 3#64) (Arg.imm 8#64)) fun p12 =>
                       Expr.let_ (op2 (.add i64) (Arg.var dstPtr) (Arg.var p12.fst)) fun p13 =>
                       Expr.store (Arg.var mag) (Arg.var p13.fst) (Expr.jump J2.fst ()))
                      (Expr.jump J2.fst ()))))
           Blocks.nil)
         fun J1 =>
         Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var mag) (Arg.imm 0#64)) fun peq =>
         Expr.jnz (Arg.var peq.fst)
           (Expr.jump J1.fst (Arg.imm 0#64, ()))
           (Expr.jump J1.fst (Arg.imm 1#64, ()))) m1 := by
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  intro ⟨J1, ⟨⟩⟩ ⟨hJ1, _⟩
  dsimp only
  have hAfterNl : ∀ nl : BitVec 64,
      nl = (if mag = 0#64 then 0#64 else 1#64) → J1 (nl, ()) m1 := by
    intro nl hnl
    apply hJ1 (nl, ()) m1
    refine wp_store_array64 (i := 1) (by dsimp only [Arg.val]; rfl)
      (by rw [hhdr1L]; decide) hm1 ?_
    intro m2 hm2
    refine wp_store_off 2 rfl (by rw [List.length_set, hhdr1L]; decide) hm2 ?_
    intro m3 hm3
    dsimp only [Arg.val] at hm3
    rw [bn_len3_set12 hhdr1L hhdr1_0] at hm3
    intro ⟨J2, ⟨⟩⟩ ⟨hJ2, _⟩
    dsimp only
    have hAfterNum : ∀ (num' : List (BitVec 64)) (m4 : Mem 64),
        num'.length = 48 → (mag ≠ 0#64 → num'[0]! = mag) →
        (array64 (dstPtr + 408#64) den ⋆
          (array64 dstPtr [sv, nl, 1#64] ⋆ array64 (dstPtr + 24#64) num' ⋆ Rrest)) m4 →
        J2 () m4 := by
      intro num' m4 hnum'L hnum'0 hm4
      apply hJ2 () m4
      refine wp_store_off 0 (arrBase := dstPtr + 408#64) (BitVec.add_zero _).symm
        (by rw [hdenL]; decide) hm4 ?_
      intro m5 hm5
      refine wp_step_add_i64 ?_; rw [wp_jump]
      dsimp only [vals, Arg.val] at hm5 ⊢
      let den' := den.set 0 1#64
      have hden'L : den'.length = 48 := by rw [List.length_set, hdenL]
      have hjSlot := bnSlot_join3 dstPtr [sv, nl, 1#64] num' den' rfl hnum'L hden'L
      have hm5Out : (array64 dstPtr ([sv, nl, 1#64] ++ num' ++ den') ⋆ Rrest) m5 := by
        rw [← hjSlot.2]; dsimp only [den']; exact sep_cast hm5 (by ac_rfl)
      have hd0 : den'[0]! = 1#64 := bn_set0_get0 (by rw [hdenL]; decide)
      exact hDone _ m5 (bnSlotInv_of_u64_lit hnum'L hden'L hd0 hnl hsv0 hsv01 hnum'0) hm5Out
    refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
    · intro _
      have hm3Num : (array64 (dstPtr + 24#64) num ⋆
          (array64 dstPtr [sv, nl, 1#64] ⋆ array64 (dstPtr + 408#64) den ⋆ Rrest)) m3 :=
        sep_cast hm3 (by ac_rfl)
      refine wp_store_off 0 (arrBase := dstPtr + 24#64) (BitVec.add_zero _).symm
        (by rw [hnumL]; decide) hm3Num ?_
      intro m4 hm4
      rw [wp_jump]; dsimp only [Arg.val] at hm4
      exact hAfterNum (num.set 0 mag) m4 (by rw [List.length_set, hnumL])
        (fun _ => bn_set0_get0 (by rw [hnumL]; decide)) (sep_cast hm4 (by ac_rfl))
    · intro hzB
      dsimp only [Arg.val, CmpOp.evalBits] at hzB
      have hmag0 : mag = 0#64 := Classical.not_not.mp (of_decide_eq_false hzB)
      rw [wp_jump]
      exact hAfterNum num m3 hnumL (fun hne => absurd hmag0 hne) (sep_cast hm3 (by ac_rfl))
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro heqB
    dsimp only [Arg.val, CmpOp.evalBits] at heqB
    rw [wp_jump]; exact hAfterNl 0#64 (by rw [ite_eq_left (of_decide_eq_true heqB)])
  · intro hneB
    dsimp only [Arg.val, CmpOp.evalBits] at hneB
    rw [wp_jump]; exact hAfterNl 1#64 (by rw [ite_eq_right (of_decide_eq_false hneB)])

/-! ## 4. Tag Proofs (`8, 10, 9, 11, 5, 4`) for `frat_bn_eval_expr` -/

public theorem bn_eval_tag8_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wXs lhsSave stk : List (BitVec 64)} {wordsPtr stkPtr workPtr pos pos1 sp ld tag : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {rstk : List Rat}
    {Js : Cont [i64, i64]}
    {rest : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hposLt : pos.toNat < wXs.length) (hwLen : wXs.length < 2 ^ 64)
    (hpos1 : pos1 = pos + 1#64) (hld : ld = wXs[pos.toNat]!) (htag : tag = ld &&& 255#64)
    (hinv : BnStackInv stk sp.toNat rstk)
    (hm : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk R ml)
    (hExit : BnExitOk Q wordsPtr stkPtr workPtr wXs lhsSave R)
    (hJs : BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js)
    (hRest : tag ≠ 8#64 →
      ∀ (J' : Cont [i64, i64]),
        BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R
          (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk J' →
        wp Γ Q X (rest (J', ())) ml) :
    wp Γ Q X
      (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var tag) (Arg.imm 8#64)) fun p12 =>
       Expr.jnz (Arg.var p12.fst)
         (Expr.let_ (op2 (.cmp .uge i64 Ty.bool) (Arg.var sp) (Arg.imm 64#64)) fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
            (Expr.let_ (op1 (.sext 32 64) (Arg.imm 8#32)) fun p =>
             Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p.fst)) fun pv =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 99#64) (Arg.var sp)) fun p1 =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 8#64) (Arg.var p1.fst)) fun p2 =>
             Expr.let_ (op2 (.add i64) (Arg.var stkPtr) (Arg.var p2.fst)) fun p3 =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p4 =>
             Expr.let_ (op2 (.add i64) (Arg.var p3.fst) (Arg.var p4.fst)) fun p5 =>
             Expr.store (Arg.imm (t := i64) 0#64) (Arg.var p5.fst)
               (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p6 =>
                Expr.let_ (op2 (.add i64) (Arg.var p3.fst) (Arg.var p6.fst)) fun p7 =>
                Expr.group
                  (fun _ => Blocks.cons
                    (fun (p8 : Tup Val [i64]) =>
                      Expr.store (Arg.var p8.fst) (Arg.var p7.fst)
                        (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p9 =>
                         Expr.let_ (op2 (.add i64) (Arg.var p3.fst) (Arg.var p9.fst)) fun p10 =>
                         Expr.store (Arg.imm (t := i64) 1#64) (Arg.var p10.fst)
                           (Expr.group
                             (fun _ => Blocks.cons
                               (fun (_ : Tup Val []) =>
                                 Expr.let_ (op2 (.mul i64) (Arg.imm 51#64) (Arg.imm 8#64))
                                   fun p51 =>
                                 Expr.let_ (op2 (.add i64) (Arg.var p3.fst) (Arg.var p51.fst))
                                   fun p52 =>
                                 Expr.store (Arg.imm (t := i64) 1#64) (Arg.var p52.fst)
                                   (Expr.let_ (op2 (.add i64) (Arg.var sp) (Arg.imm 1#64))
                                     fun psp =>
                                    Expr.jump Js (Arg.var pos1, Arg.var psp.fst, ())))
                               Blocks.nil)
                             fun J2 =>
                             Expr.let_ (op2 (.cmp .ne i64 Ty.bool)
                               (Arg.var pv.fst) (Arg.imm 0#64)) fun p11 =>
                             Expr.jnz (Arg.var p11.fst)
                               (Expr.let_ (op2 (.mul i64) (Arg.imm 3#64) (Arg.imm 8#64))
                                 fun p12 =>
                                Expr.let_ (op2 (.add i64) (Arg.var p3.fst) (Arg.var p12.fst))
                                  fun p13 =>
                                Expr.store (Arg.var pv.fst) (Arg.var p13.fst)
                                  (Expr.jump J2.fst ()))
                               (Expr.jump J2.fst ()))))
                    Blocks.nil)
                  fun J1 =>
                  Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var pv.fst) (Arg.imm 0#64)) fun peq =>
                  Expr.jnz (Arg.var peq.fst)
                    (Expr.jump J1.fst (Arg.imm 0#64, ()))
                    (Expr.jump J1.fst (Arg.imm 1#64, ())))))
         (Expr.group
           (fun _ => Blocks.cons
             (fun (p : Tup Val [i64, i64]) => Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ()))
             Blocks.nil)
           rest)) ml := by
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro heq8B
    dsimp only [Arg.val, CmpOp.evalBits] at heq8B
    have heq8 : tag = 8#64 := of_decide_eq_true heq8B
    refine wp_step_cmp_i64 .uge ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
    · intro hspB
      dsimp only [Arg.val, CmpOp.evalBits, BitVec.ule] at hspB
      have hspLt : sp.toNat < 64 := bn_lt64_of_not_ule hspB
      obtain ⟨pre, slotXs, post, hpreDef, _, hpostDef, _, hslotL, _, hspStk⟩ :=
        bnStack_split_slot stkPtr stk sp.toNat hinv.1 hspLt
      obtain ⟨dstPtr, hdstDef⟩ : ∃ x : BitVec 64, x = stkPtr + 8#64 * (99#64 * sp) := ⟨_, rfl⟩
      have hdstAddr : dstPtr = stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat)) :=
        hdstDef ▸ bn_slot_addr_eq stkPtr sp hspLt
      obtain ⟨hdr, num, den, _, _, _, hhdrL, hnumL, hdenL, _, _, _, _, _, hspSlot⟩ :=
        bnSlot_split3 dstPtr slotXs hslotL
      obtain ⟨Rrest, hRrest⟩ : ∃ P : Mem 64 → Prop, P =
          bnEvalSlotRest wordsPtr stkPtr workPtr wXs lhsSave pre post sp.toNat R := ⟨_, rfl⟩
      have hmHdr : (array64 dstPtr hdr ⋆ (array64 (dstPtr + 24#64) num ⋆
          array64 (dstPtr + 408#64) den ⋆ Rrest)) ml := by
        have hmS := bnEvalMem_split_slot hdstAddr hspStk hm
        rw [← hRrest, hspSlot] at hmS; exact sep_cast hmS (by ac_rfl)
      refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_
      refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      dsimp only [Arg.val]
      rw [show stkPtr + (8#64 : BitVec 64) * (99#64 * sp) = dstPtr from hdstDef.symm]
      refine wp_store_off 0 rfl (by rw [hhdrL]; decide) hmHdr ?_
      intro m1 hm1
      dsimp only [Arg.val] at hm1 ⊢
      refine bn_store_u64_lit_tail_wp (by rw [List.length_set, hhdrL])
        (bn_set0_get0 (by rw [hhdrL]; decide)) hnumL hdenL (fun _ => rfl) (Or.inl rfl) hm1 ?_
      intro slot' m' htop' hm'
      have hpos1N : pos1.toNat = pos.toNat + 1 := hpos1 ▸ bv64_add1_toNat_of_lt hposLt hwLen
      have hw : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) = ld.toNat := by
        rw [limbsVal_drop_mask64 hposLt, hld]
      have hv_to : (ld >>> ((BitVec.signExtend 64 8#32).toNat % 64)).toNat =
          (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 8 := by
        rw [show (BitVec.signExtend 64 8#32).toNat % 64 = 8 by decide,
          BitVec.toNat_ushiftRight, hw]
      rw [hv_to, show (0#64 == 1#64) = false from rfl, rat_div_nat_one] at htop'
      rw [hRrest] at hm'
      obtain ⟨stk', hlen', hinv', hmOut⟩ :=
        bn_push_slot_mem hspLt hinv hpreDef hpostDef hdstAddr htop' hm'
      have htagW := bv64_word_tag_eq hposLt hld htag heq8 (by decide)
      have hstep : stepRpnRat (wXs.length - pos.toNat)
          (limbsVal wXs >>> (64 * pos.toNat)) rstk =
          some (wXs.length - pos1.toNat, limbsVal wXs >>> (64 * pos1.toNat),
            (((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 8 : Nat) : Rat) :: rstk) := by
        rw [stepRpnRat_tag8 (Nat.sub_pos_of_lt hposLt) htagW, hpos1N, nat_shift_drop_one,
          Nat.sub_sub]
      exact hJs pos1 (sp + 1#64) stk' _ _ _ m' (hpos1N ▸ hposLt) hlen' hinv' hstep rfl rfl hmOut
  · intro hne8B
    dsimp only [Arg.val, CmpOp.evalBits] at hne8B
    exact bn_wp_forward_join2 hJs (hRest (of_decide_eq_false hne8B))

public theorem bn_eval_tag10_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wXs lhsSave stk : List (BitVec 64)} {wordsPtr stkPtr workPtr pos pos1 sp ld tag : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {rstk : List Rat}
    {Js : Cont [i64, i64]}
    {rest : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hposLt : pos.toNat < wXs.length) (hwLen : wXs.length < 2 ^ 64)
    (hpos1 : pos1 = pos + 1#64) (hld : ld = wXs[pos.toNat]!) (htag : tag = ld &&& 255#64)
    (hinv : BnStackInv stk sp.toNat rstk)
    (hm : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk R ml)
    (hExit : BnExitOk Q wordsPtr stkPtr workPtr wXs lhsSave R)
    (hJs : BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js)
    (hRest : tag ≠ 10#64 →
      ∀ (J' : Cont [i64, i64]),
        BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R
          (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk J' →
        wp Γ Q X (rest (J', ())) ml) :
    wp Γ Q X
      (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var tag) (Arg.imm 10#64)) fun p13 =>
       Expr.jnz (Arg.var p13.fst)
         (Expr.let_ (op2 (.cmp .uge i64 Ty.bool) (Arg.var sp) (Arg.imm 64#64)) fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
            (Expr.let_ (op1 (.sext 32 64) (Arg.imm 8#32)) fun p =>
             Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p.fst)) fun p =>
             Expr.let_ (op2 (.and i64) (Arg.var p.fst) (Arg.imm 1#64)) fun pneg =>
             Expr.let_ (op1 (.sext 32 64) (Arg.imm 9#32)) fun p1 =>
             Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p1.fst)) fun pmag =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 99#64) (Arg.var sp)) fun p3 =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 8#64) (Arg.var p3.fst)) fun p4 =>
             Expr.let_ (op2 (.add i64) (Arg.var stkPtr) (Arg.var p4.fst)) fun p5 =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p6 =>
             Expr.let_ (op2 (.add i64) (Arg.var p5.fst) (Arg.var p6.fst)) fun p7 =>
             Expr.group
               (fun _ => Blocks.cons
                 (fun (psv : Tup Val [i64]) =>
                   Expr.store (Arg.var psv.fst) (Arg.var p7.fst)
                     (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p6 =>
                      Expr.let_ (op2 (.add i64) (Arg.var p5.fst) (Arg.var p6.fst)) fun p7 =>
                      Expr.group
                        (fun _ => Blocks.cons
                          (fun (p8 : Tup Val [i64]) =>
                            Expr.store (Arg.var p8.fst) (Arg.var p7.fst)
                              (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p9 =>
                               Expr.let_ (op2 (.add i64) (Arg.var p5.fst) (Arg.var p9.fst))
                                 fun p10 =>
                               Expr.store (Arg.imm (t := i64) 1#64) (Arg.var p10.fst)
                                 (Expr.group
                                   (fun _ => Blocks.cons
                                     (fun (_ : Tup Val []) =>
                                       Expr.let_ (op2 (.mul i64) (Arg.imm 51#64) (Arg.imm 8#64))
                                         fun p51 =>
                                       Expr.let_ (op2 (.add i64) (Arg.var p5.fst) (Arg.var p51.fst))
                                         fun p52 =>
                                       Expr.store (Arg.imm (t := i64) 1#64) (Arg.var p52.fst)
                                         (Expr.let_ (op2 (.add i64) (Arg.var sp) (Arg.imm 1#64))
                                           fun psp =>
                                          Expr.jump Js (Arg.var pos1, Arg.var psp.fst, ())))
                                     Blocks.nil)
                                   fun J2 =>
                                   Expr.let_ (op2 (.cmp .ne i64 Ty.bool)
                                     (Arg.var pmag.fst) (Arg.imm 0#64)) fun p11 =>
                                   Expr.jnz (Arg.var p11.fst)
                                     (Expr.let_ (op2 (.mul i64) (Arg.imm 3#64) (Arg.imm 8#64))
                                       fun p12 =>
                                      Expr.let_ (op2 (.add i64) (Arg.var p5.fst) (Arg.var p12.fst))
                                        fun p13 =>
                                      Expr.store (Arg.var pmag.fst) (Arg.var p13.fst)
                                        (Expr.jump J2.fst ()))
                                     (Expr.jump J2.fst ()))))
                          Blocks.nil)
                        fun J1 =>
                        Expr.let_ (op2 (.cmp .eq i64 Ty.bool)
                          (Arg.var pmag.fst) (Arg.imm 0#64)) fun peq =>
                        Expr.jnz (Arg.var peq.fst)
                          (Expr.jump J1.fst (Arg.imm 0#64, ()))
                          (Expr.jump J1.fst (Arg.imm 1#64, ()))))
                 Blocks.nil)
               fun J0 =>
               Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var pmag.fst) (Arg.imm 0#64)) fun p8 =>
               Expr.jnz (Arg.var p8.fst)
                 (Expr.jump J0.fst (Arg.imm 0#64, ()))
                 (Expr.jump J0.fst (Arg.var pneg.fst, ()))))
         (Expr.group
           (fun _ => Blocks.cons
             (fun (p : Tup Val [i64, i64]) => Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ()))
             Blocks.nil)
           rest)) ml := by
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro heq10B
    dsimp only [Arg.val, CmpOp.evalBits] at heq10B
    have heq10 : tag = 10#64 := of_decide_eq_true heq10B
    refine wp_step_cmp_i64 .uge ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
    · intro hspB
      dsimp only [Arg.val, CmpOp.evalBits, BitVec.ule] at hspB
      have hspLt : sp.toNat < 64 := bn_lt64_of_not_ule hspB
      obtain ⟨pre, slotXs, post, hpreDef, _, hpostDef, _, hslotL, _, hspStk⟩ :=
        bnStack_split_slot stkPtr stk sp.toNat hinv.1 hspLt
      obtain ⟨dstPtr, hdstDef⟩ : ∃ x : BitVec 64, x = stkPtr + 8#64 * (99#64 * sp) := ⟨_, rfl⟩
      have hdstAddr : dstPtr = stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat)) :=
        hdstDef ▸ bn_slot_addr_eq stkPtr sp hspLt
      obtain ⟨hdr, num, den, _, _, _, hhdrL, hnumL, hdenL, _, _, _, _, _, hspSlot⟩ :=
        bnSlot_split3 dstPtr slotXs hslotL
      obtain ⟨Rrest, hRrest⟩ : ∃ P : Mem 64 → Prop, P =
          bnEvalSlotRest wordsPtr stkPtr workPtr wXs lhsSave pre post sp.toNat R := ⟨_, rfl⟩
      have hmHdr : (array64 dstPtr hdr ⋆ (array64 (dstPtr + 24#64) num ⋆
          array64 (dstPtr + 408#64) den ⋆ Rrest)) ml := by
        have hmS := bnEvalMem_split_slot hdstAddr hspStk hm
        rw [← hRrest, hspSlot] at hmS; exact sep_cast hmS (by ac_rfl)
      refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_; refine wp_step_and_i64 ?_
      refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_
      refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      dsimp only [Arg.val]
      rw [show stkPtr + (8#64 : BitVec 64) * (99#64 * sp) = dstPtr from hdstDef.symm]
      let negVal : BitVec 64 := ld >>> ((BitVec.signExtend 64 8#32).toNat % 64) &&& 1#64
      let magVal : BitVec 64 := ld >>> ((BitVec.signExtend 64 9#32).toNat % 64)
      have hneg01 : negVal = 0#64 ∨ negVal = 1#64 :=
        bn_bit01_of_lt2 (Nat.and_lt_two_pow _ (n := 1) (by decide))
      intro ⟨J0, ⟨⟩⟩ ⟨hJ0, _⟩
      dsimp only
      have hAfterSv : ∀ sv : BitVec 64,
          sv = (if magVal = 0#64 then 0#64 else negVal) → J0 (sv, ()) ml := by
        intro sv hsv
        apply hJ0 (sv, ()) ml
        refine wp_store_array64 (i := 0) (by dsimp only [Arg.val]; rfl)
          (by rw [hhdrL]; decide) hmHdr ?_
        intro m1 hm1
        dsimp only [Arg.val] at hm1 ⊢
        have hsv01 : sv = 0#64 ∨ sv = 1#64 := by
          rw [hsv]; by_cases hm0 : magVal = 0#64
          · rw [ite_eq_left hm0]; exact Or.inl rfl
          · rw [ite_eq_right hm0]; exact hneg01
        refine bn_store_u64_lit_tail_wp (by rw [List.length_set, hhdrL])
          (bn_set0_get0 (by rw [hhdrL]; decide)) hnumL hdenL
          (fun hm0 => by rw [hsv, ite_eq_left hm0]) hsv01 hm1 ?_
        intro slot' m' htop' hm'
        have hpos1N : pos1.toNat = pos.toNat + 1 := hpos1 ▸ bv64_add1_toNat_of_lt hposLt hwLen
        have hw : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) = ld.toNat := by
          rw [limbsVal_drop_mask64 hposLt, hld]
        have hmagN : magVal.toNat = (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 9 := by
          dsimp only [magVal]; rw [BitVec.toNat_ushiftRight, hw]; rfl
        have hnegB : (negVal == 1#64) =
            ((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 8 &&& 1 == 1) :=
          bn_neg_beq_eq (by
            dsimp only [negVal]; rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hw]; rfl)
        let zInt : Int :=
          if ((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 8 &&& 1 == 1) = true
          then -↑((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 9)
          else ↑((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 9)
        have hqEq : ratOfSigned (sv == 1#64) magVal.toNat 1 = (zInt : Rat) := by
          have hst := signed_tag10_eq
            ((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 8 &&& 1 == 1)
            ((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 9) rfl rfl
          change (zInt : Rat) = _ at hst
          rw [hst, ← hmagN, hsv]
          by_cases hm0 : magVal = 0#64
          · rw [hm0]; simp [ratOfSigned_zero_num]
          · have hmnz : (magVal.toNat == 0) = false :=
              beq_false_of_ne (Nat.ne_of_gt (bv64_toNat_pos_of_ne hm0))
            rw [ite_eq_right hm0, hmnz, ite_eq_right (by decide), hnegB]
        rw [hqEq] at htop'
        rw [hRrest] at hm'
        obtain ⟨stk', hlen', hinv', hmOut⟩ :=
          bn_push_slot_mem hspLt hinv hpreDef hpostDef hdstAddr htop' hm'
        have htagW := bv64_word_tag_eq hposLt hld htag heq10 (by decide)
        have hstep : stepRpnRat (wXs.length - pos.toNat)
            (limbsVal wXs >>> (64 * pos.toNat)) rstk =
            some (wXs.length - pos1.toNat, limbsVal wXs >>> (64 * pos1.toNat),
              (zInt : Rat) :: rstk) := by
          rw [stepRpnRat_tag10 (Nat.sub_pos_of_lt hposLt) htagW, hpos1N, nat_shift_drop_one,
            Nat.sub_sub]
        exact hJs pos1 (sp + 1#64) stk' _ _ _ m' (hpos1N ▸ hposLt) hlen' hinv' hstep rfl rfl hmOut
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · intro hm0B
        dsimp only [Arg.val, CmpOp.evalBits] at hm0B
        rw [wp_jump]; exact hAfterSv 0#64 (by rw [ite_eq_left (of_decide_eq_true hm0B)])
      · intro hmnzB
        dsimp only [Arg.val, CmpOp.evalBits] at hmnzB
        rw [wp_jump]; exact hAfterSv negVal (by rw [ite_eq_right (of_decide_eq_false hmnzB)])
  · intro hne10B
    dsimp only [Arg.val, CmpOp.evalBits] at hne10B
    exact bn_wp_forward_join2 hJs (hRest (of_decide_eq_false hne10B))

public theorem bn_eval_tag9_wp {Γ : Env}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    {Q : Post [i64]} {X : XPost}
    {wXs lhsSave stk : List (BitVec 64)}
    {wordsPtr nWords stkPtr workPtr pos pos1 sp ld tag : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {rstk : List Rat}
    {Js : Cont [i64, i64]}
    {rest : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hposLt : pos.toNat < wXs.length) (hwLen : wXs.length < 2 ^ 64)
    (hnWords : nWords.toNat = wXs.length)
    (hpos1 : pos1 = pos + 1#64) (hld : ld = wXs[pos.toNat]!) (htag : tag = ld &&& 255#64)
    (hinv : BnStackInv stk sp.toNat rstk)
    (hm : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk R ml)
    (hExit : BnExitOk Q wordsPtr stkPtr workPtr wXs lhsSave R)
    (hJs : BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js)
    (hRest : tag ≠ 9#64 →
      ∀ (J' : Cont [i64, i64]),
        BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R
          (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk J' →
        wp Γ Q X (rest (J', ())) ml) :
    wp Γ Q X
      (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var tag) (Arg.imm 9#64)) fun p14 =>
       Expr.jnz (Arg.var p14.fst)
         (Expr.let_ (op1 (.sext 32 64) (Arg.imm 24#32)) fun p =>
          Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p.fst)) fun p =>
          Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var p.fst) (Arg.imm 0#64)) fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
            (Expr.let_ (op2 (.cmp .uge i64 Ty.bool) (Arg.var sp) (Arg.imm 64#64)) fun p =>
             Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
               (Expr.let_ (op1 (.sext 32 64) (Arg.imm 8#32)) fun p =>
                Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p.fst)) fun p =>
                Expr.let_ (op2 (.and i64) (Arg.var p.fst) (Arg.imm 65535#64)) fun pnl =>
                Expr.let_ (op2 (.sub i64) (Arg.var nWords) (Arg.var pos1)) fun p1 =>
                Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var pnl.fst) (Arg.var p1.fst))
                  fun p2 =>
                Expr.jnz (Arg.var p2.fst) (Expr.ret (Arg.imm 0#64, ()))
                  (Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var pnl.fst) (Arg.imm 48#64))
                    fun p3 =>
                   Expr.jnz (Arg.var p3.fst) (Expr.ret (Arg.imm 0#64, ()))
                     (Expr.let_ (op2 (.mul i64) (Arg.imm 99#64) (Arg.var sp)) fun p4 =>
                      Expr.let_ (op2 (.mul i64) (Arg.imm 8#64) (Arg.var p4.fst)) fun p5 =>
                      Expr.let_ (op2 (.add i64) (Arg.var stkPtr) (Arg.var p5.fst)) fun p6 =>
                      Expr.group
                        (fun _ => Blocks.cons
                          (fun (_ : Tup Val []) =>
                            Expr.let_ (op2 (.add i64) (Arg.var p6.fst) (Arg.imm 24#64)) fun p8 =>
                            Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
                              (Arg.var p8.fst, Arg.var pnl.fst, ()) fun p9 =>
                            Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p10 =>
                            Expr.let_ (op2 (.add i64) (Arg.var p6.fst) (Arg.var p10.fst))
                              fun p11 =>
                            Expr.store (Arg.imm (t := i64) 0#64) (Arg.var p11.fst)
                              (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p12 =>
                               Expr.let_ (op2 (.add i64) (Arg.var p6.fst) (Arg.var p12.fst))
                                 fun p13 =>
                               Expr.store (Arg.var p9.fst) (Arg.var p13.fst)
                                 (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                                   fun p14 =>
                                  Expr.let_ (op2 (.add i64) (Arg.var p6.fst) (Arg.var p14.fst))
                                    fun p15 =>
                                  Expr.store (Arg.imm (t := i64) 1#64) (Arg.var p15.fst)
                                    (Expr.let_ (op2 (.mul i64) (Arg.imm 51#64) (Arg.imm 8#64))
                                      fun p16 =>
                                     Expr.let_ (op2 (.add i64) (Arg.var p6.fst) (Arg.var p16.fst))
                                       fun p17 =>
                                     Expr.store (Arg.imm (t := i64) 1#64) (Arg.var p17.fst)
                                       (Expr.let_ (op2 (.add i64) (Arg.var pos1) (Arg.var pnl.fst))
                                         fun pidx =>
                                        Expr.let_ (op2 (.add i64) (Arg.var sp) (Arg.imm 1#64))
                                          fun psp =>
                                        Expr.jump Js (Arg.var pidx.fst, Arg.var psp.fst, ()))))))
                          Blocks.nil)
                        fun Jcp =>
                        Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var pnl.fst) (Arg.imm 0#64))
                          fun p7 =>
                        Expr.jnz (Arg.var p7.fst)
                          (Expr.let_ (op2 (.add i64) (Arg.var p6.fst) (Arg.imm 24#64)) fun p8 =>
                           Expr.let_ (op2 (.mul i64) (Arg.imm 8#64) (Arg.var pos1)) fun p9 =>
                           Expr.let_ (op2 (.add i64) (Arg.var wordsPtr) (Arg.var p9.fst))
                             fun p10 =>
                           Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                             (Arg.var p8.fst, Arg.var p10.fst, Arg.var pnl.fst, ()) fun _ =>
                           Expr.jump Jcp.fst ())
                          (Expr.jump Jcp.fst ()))))))
         (Expr.group
           (fun _ => Blocks.cons
             (fun (p : Tup Val [i64, i64]) => Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ()))
             Blocks.nil)
           rest)) ml := by
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro heq9B
    dsimp only [Arg.val, CmpOp.evalBits] at heq9B
    have heq9 : tag = 9#64 := of_decide_eq_true heq9B
    refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_
    refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
    · intro hhiB
      dsimp only [Arg.val, CmpOp.evalBits] at hhiB
      have hhi : ld >>> 24 = 0#64 := by
        have h := Classical.not_not.mp (of_decide_eq_false hhiB)
        rwa [show (BitVec.signExtend 64 24#32).toNat % 64 = 24 by decide] at h
      refine wp_step_cmp_i64 .uge ?_; rw [wp_jnz]; constructor
      · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
      · intro hspB
        dsimp only [Arg.val, CmpOp.evalBits, BitVec.ule] at hspB
        have hspLt : sp.toNat < 64 := bn_lt64_of_not_ule hspB
        refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_; refine wp_step_and_i64 ?_
        dsimp only [Arg.val]
        let nl : BitVec 64 := ld >>> ((BitVec.signExtend 64 8#32).toNat % 64) &&& 65535#64
        have hpos1N : pos1.toNat = pos.toNat + 1 := hpos1 ▸ bv64_add1_toNat_of_lt hposLt hwLen
        have hpos1Le : pos1.toNat ≤ wXs.length := hpos1N ▸ hposLt
        refine wp_step_sub_i64 ?_; refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
        · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
        · intro hremB
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hremB
          have hnlLeRem : nl.toNat ≤ wXs.length - pos1.toNat := by
            have h1 := bn_le_of_not_ugt hremB
            rwa [bn_bv_sub_toNat_of_le (hnWords ▸ hpos1Le), hnWords] at h1
          have hpos1nlLe : pos1.toNat + nl.toNat ≤ wXs.length :=
            bn_add_le_of_le_sub hnlLeRem hpos1Le
          refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
          · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
          · intro h48B
            dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at h48B
            have hnl48 : nl.toNat ≤ 48 := bn_le_of_not_ugt h48B
            obtain ⟨pre, slotXs, post, hpreDef, _, hpostDef, _, hslotL, _, hspStk⟩ :=
              bnStack_split_slot stkPtr stk sp.toNat hinv.1 hspLt
            obtain ⟨dstPtr, hdstDef⟩ :
                ∃ x : BitVec 64, x = stkPtr + 8#64 * (99#64 * sp) := ⟨_, rfl⟩
            have hdstAddr : dstPtr = stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat)) :=
              hdstDef ▸ bn_slot_addr_eq stkPtr sp hspLt
            obtain ⟨hdr, num, den, _, _, _, hhdrL, hnumL, hdenL, _, _, _, _, _, hspSlot⟩ :=
              bnSlot_split3 dstPtr slotXs hslotL
            obtain ⟨RnoW, hRnoW⟩ : ∃ P : Mem 64 → Prop, P =
                bnEvalSlotRestNoW stkPtr workPtr lhsSave pre post sp.toNat R := ⟨_, rfl⟩
            have hmSplit : (array64 (dstPtr + 24#64) num ⋆ array64 wordsPtr wXs ⋆
                (array64 dstPtr hdr ⋆ array64 (dstPtr + 408#64) den ⋆ RnoW)) ml := by
              have hmS := bnEvalMem_split_slot hdstAddr hspStk hm
              rw [bnEvalSlotRest_eq_noW, ← hRnoW, hspSlot] at hmS
              exact sep_cast hmS (by ac_rfl)
            refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
            dsimp only [Arg.val]
            rw [show stkPtr + (8#64 : BitVec 64) * (99#64 * sp) = dstPtr from hdstDef.symm]
            intro ⟨Jcp, ⟨⟩⟩ ⟨hJcp, _⟩
            dsimp only [Arg.val]
            have hAfterCopy : ∀ (num' : List (BitVec 64)) (m1 : Mem 64),
                num'.length = 48 →
                limbsVal (num'.take nl.toNat) =
                  (limbsVal wXs >>> (64 * pos1.toNat)) % 2 ^ (64 * nl.toNat) →
                (array64 (dstPtr + 24#64) num' ⋆ array64 wordsPtr wXs ⋆
                  (array64 dstPtr hdr ⋆ array64 (dstPtr + 408#64) den ⋆ RnoW)) m1 →
                Jcp () m1 := by
              intro num' m1 hnum'L hnum'V hm1
              apply hJcp () m1
              refine wp_step_add_i64 ?_
              apply frat_bn_trim_call_wp hTrim num'
                (by change nl.toNat ≤ num'.length; rw [hnum'L]; exact hnl48)
                (R := array64 wordsPtr wXs ⋆ array64 dstPtr hdr ⋆
                  array64 (dstPtr + 408#64) den ⋆ RnoW)
                (by
                  dsimp only [Arg.val]
                  change (array64 (dstPtr + 24#64) num' ⋆ _) m1
                  exact sep_cast hm1 (by ac_rfl))
              have hm1H : (array64 dstPtr hdr ⋆
                  (array64 (dstPtr + 24#64) num' ⋆ array64 (dstPtr + 408#64) den ⋆
                    array64 wordsPtr wXs ⋆ RnoW)) m1 := sep_cast hm1 (by ac_rfl)
              refine wp_store_off 0 rfl (by rw [hhdrL]; decide) hm1H ?_
              intro m2 hm2
              refine wp_store_off 1 rfl (by rw [List.length_set, hhdrL]; decide) hm2 ?_
              intro m3 hm3
              refine wp_store_off 2 rfl (by rw [List.length_set, List.length_set, hhdrL]; decide)
                hm3 ?_
              intro m4 hm4
              dsimp only [Arg.val] at hm4
              rw [list_len3_set3 hhdrL] at hm4
              obtain ⟨tn, htn⟩ : ∃ n, n = trimLenLoop num' nl.toNat := ⟨_, rfl⟩
              rw [← htn] at hm4
              have hm4Den : (array64 (dstPtr + 408#64) den ⋆
                  (array64 dstPtr [0#64, BitVec.ofNat 64 tn, 1#64] ⋆
                    array64 (dstPtr + 24#64) num' ⋆ array64 wordsPtr wXs ⋆ RnoW)) m4 :=
                sep_cast hm4 (by ac_rfl)
              refine wp_store_off 0 (arrBase := dstPtr + 408#64) (BitVec.add_zero _).symm
                (by rw [hdenL]; decide) hm4Den ?_
              intro m5 hm5
              refine wp_step_add_i64 ?_; refine wp_step_add_i64 ?_; rw [wp_jump]
              dsimp only [vals, Arg.val] at hm5 ⊢
              let den' := den.set 0 1#64
              have hden'L : den'.length = 48 := by rw [List.length_set, hdenL]
              let slot' := [0#64, BitVec.ofNat 64 tn, 1#64] ++ num' ++ den'
              have hjSlot := bnSlot_join3 dstPtr [0#64, BitVec.ofNat 64 tn, 1#64]
                num' den' rfl hnum'L hden'L
              have hm5Slot : (array64 dstPtr slot' ⋆
                  bnEvalSlotRest wordsPtr stkPtr workPtr wXs lhsSave pre post sp.toNat R) m5 := by
                rw [bnEvalSlotRest_eq_noW, ← hRnoW, ← hjSlot.2]
                dsimp only [den']; exact sep_cast hm5 (by ac_rfl)
              have hd0 : den'[0]! = 1#64 := bn_set0_get0 (by rw [hdenL]; decide)
              have hslot' := bnSlotInv_of_trimmed_nat hnum'L hden'L hnl48 hd0
              dsimp only at hslot'
              rw [← htn, hnum'V, hpos1N, ← nat_shift_drop_one] at hslot'
              obtain ⟨stk', hlen', hinv', hm5Out⟩ :=
                bn_push_slot_mem hspLt hinv hpreDef hpostDef hdstAddr hslot' hm5Slot
              have hw : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) = ld.toNat := by
                rw [limbsVal_drop_mask64 hposLt, hld]
              have htagW := bv64_word_tag_eq hposLt hld htag heq9 (by decide)
              have hhiW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 24 = 0 := by
                rw [hw]; have := congrArg BitVec.toNat hhi
                simpa [BitVec.toNat_ushiftRight] using this
              have hnlW : nl.toNat =
                  (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 8 &&& 65535 := by
                dsimp only [nl]; rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hw]; rfl
              have hpos2N : (pos1 + nl).toNat = pos1.toNat + nl.toNat :=
                bn_bv_add_toNat_of_le hpos1nlLe hwLen
              have hnlLeSub : nl.toNat ≤ wXs.length - pos.toNat - 1 := by
                rw [Nat.sub_sub, ← hpos1N]; exact hnlLeRem
              have hstep : stepRpnRat (wXs.length - pos.toNat)
                  (limbsVal wXs >>> (64 * pos.toNat)) rstk =
                  some (wXs.length - (pos1 + nl).toNat,
                    limbsVal wXs >>> (64 * (pos1 + nl).toNat),
                    (((limbsVal wXs >>> (64 * pos.toNat) >>> 64) % 2 ^ (64 * nl.toNat) : Nat) :
                      Rat) :: rstk) := by
                rw [stepRpnRat_tag9 (Nat.sub_pos_of_lt hposLt) htagW hhiW hnlW hnlLeSub,
                  hpos2N, nat_shift_drop_one, ← hpos1N, ← Nat.shiftRight_add,
                  Nat.sub_sub _ pos.toNat 1, ← hpos1N, Nat.sub_sub, ← Nat.mul_add]
              exact hJs (pos1 + nl) (sp + 1#64) stk' _ _ _ m5
                (hpos2N ▸ hpos1nlLe) hlen' hinv' hstep rfl rfl hm5Out
            refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
            · intro _
              refine wp_step_add_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
              apply frat_bn_copy_from_words_wp (wordsPtr := wordsPtr) hCopy num wXs pos1.toNat
                (R' := array64 dstPtr hdr ⋆ array64 (dstPtr + 408#64) den ⋆ RnoW)
                (by dsimp only [Arg.val]; exact bn_words_addr_8mul wordsPtr pos1)
                (by change pos1.toNat + nl.toNat ≤ wXs.length; exact hpos1nlLe)
                (by change nl.toNat ≤ num.length; rw [hnumL]; exact hnl48)
                (by dsimp only [Arg.val]; exact hmSplit)
              intro num' m1 hnum'L hnum'V hm1
              change limbsVal (num'.take nl.toNat) =
                (limbsVal wXs >>> (64 * pos1.toNat)) % 2 ^ (64 * nl.toNat) at hnum'V
              rw [wp_jump]; dsimp only [Arg.val] at hm1
              exact hAfterCopy num' m1 (hnum'L.trans hnumL) hnum'V hm1
            · intro hnl0B
              have hnl0 : nl.toNat = 0 := bn_eq0_of_not_ugt0 hnl0B
              rw [wp_jump]
              exact hAfterCopy num ml hnumL
                (by
                  rw [hnl0, List.take_zero, limbsVal_nil, Nat.mul_zero, Nat.pow_zero, Nat.mod_one])
                hmSplit
  · intro hne9B
    dsimp only [Arg.val, CmpOp.evalBits] at hne9B
    exact bn_wp_forward_join2 hJs (hRest (of_decide_eq_false hne9B))

public theorem bn_eval_tag11_wp {Γ : Env}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hRed : Γ.Has "frat_bn_reduce_and_store" fratBnReduceAndStoreSpec)
    {Q : Post [i64]} {X : XPost}
    {wXs lhsSave stk : List (BitVec 64)}
    {wordsPtr nWords stkPtr workPtr scrT1 scrT2 pos pos1 sp ld tag : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {rstk : List Rat}
    {Js : Cont [i64, i64]}
    {rest : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hposLt : pos.toNat < wXs.length) (hwLen : wXs.length < 2 ^ 64)
    (hnWords : nWords.toNat = wXs.length) (hlhsL : lhsSave.length = 99)
    (hscrT1 : scrT1 = (workPtr + 792#64) + 1600#64)
    (hscrT2 : scrT2 = (workPtr + 792#64) + 2400#64)
    (hpos1 : pos1 = pos + 1#64) (hld : ld = wXs[pos.toNat]!) (htag : tag = ld &&& 255#64)
    (hinv : BnStackInv stk sp.toNat rstk)
    (hm : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk R ml)
    (hExit : BnExitOk Q wordsPtr stkPtr workPtr wXs lhsSave R)
    (hJs : BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js)
    (hRest : tag ≠ 11#64 →
      ∀ (J' : Cont [i64, i64]),
        BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R
          (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk J' →
        wp Γ Q X (rest (J', ())) ml) :
    wp Γ Q X
      (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var tag) (Arg.imm 11#64)) fun p15 =>
       Expr.jnz (Arg.var p15.fst)
         (Expr.let_ (op1 (.sext 32 64) (Arg.imm 48#32)) fun p =>
          Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p.fst)) fun p =>
          Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var p.fst) (Arg.imm 0#64)) fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
            (Expr.let_ (op2 (.cmp .uge i64 Ty.bool) (Arg.var sp) (Arg.imm 64#64)) fun p =>
             Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
               (Expr.let_ (op1 (.sext 32 64) (Arg.imm 8#32)) fun p =>
                Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p.fst)) fun p =>
                Expr.let_ (op2 (.and i64) (Arg.var p.fst) (Arg.imm 1#64)) fun pneg =>
                Expr.let_ (op1 (.sext 32 64) (Arg.imm 16#32)) fun p1 =>
                Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p1.fst)) fun p2 =>
                Expr.let_ (op2 (.and i64) (Arg.var p2.fst) (Arg.imm 65535#64)) fun pnl =>
                Expr.let_ (op1 (.sext 32 64) (Arg.imm 32#32)) fun p4 =>
                Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p4.fst)) fun p5 =>
                Expr.let_ (op2 (.and i64) (Arg.var p5.fst) (Arg.imm 65535#64)) fun pdl =>
                Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var pdl.fst) (Arg.imm 0#64)) fun p7 =>
                Expr.jnz (Arg.var p7.fst) (Expr.ret (Arg.imm 0#64, ()))
                  (Expr.let_ (op2 (.add i64) (Arg.var pnl.fst) (Arg.var pdl.fst)) fun p8 =>
                   Expr.let_ (op2 (.sub i64) (Arg.var nWords) (Arg.var pos1)) fun p9 =>
                   Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var p8.fst) (Arg.var p9.fst))
                     fun p10 =>
                   Expr.jnz (Arg.var p10.fst) (Expr.ret (Arg.imm 0#64, ()))
                     (Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var pnl.fst) (Arg.imm 48#64))
                       fun p11 =>
                      Expr.jnz (Arg.var p11.fst) (Expr.ret (Arg.imm 0#64, ()))
                        (Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var pdl.fst) (Arg.imm 48#64))
                          fun p12 =>
                         Expr.jnz (Arg.var p12.fst) (Expr.ret (Arg.imm 0#64, ()))
                           (Expr.group
                             (fun _ => Blocks.cons
                               (fun (_ : Tup Val []) =>
                                 Expr.let_ (op2 (.add i64) (Arg.var pos1) (Arg.var pnl.fst))
                                   fun p14 =>
                                 Expr.let_ (op2 (.mul i64) (Arg.imm 8#64) (Arg.var p14.fst))
                                   fun p15 =>
                                 Expr.let_ (op2 (.add i64) (Arg.var wordsPtr) (Arg.var p15.fst))
                                   fun p16 =>
                                 Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                                   (Arg.var scrT1, Arg.var p16.fst, Arg.var pdl.fst, ()) fun _ =>
                                 Expr.let_ (op2 (.add i64) (Arg.var pos1) (Arg.var pnl.fst))
                                   fun p17 =>
                                 Expr.let_ (op2 (.add i64) (Arg.var p17.fst) (Arg.var pdl.fst))
                                   fun pidx =>
                                 Expr.let_ (op2 (.mul i64) (Arg.imm 99#64) (Arg.var sp)) fun p18 =>
                                 Expr.let_ (op2 (.mul i64) (Arg.imm 8#64) (Arg.var p18.fst))
                                   fun p19 =>
                                 Expr.let_ (op2 (.add i64) (Arg.var stkPtr) (Arg.var p19.fst))
                                   fun pdst =>
                                 Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                                   "frat_bn_reduce_and_store"
                                   (Arg.var pneg.fst, Arg.var pnl.fst, Arg.var pdl.fst,
                                    Arg.var pdst.fst, Arg.var workPtr, ()) fun prc =>
                                 Expr.let_ (op2 (.cmp .eq i64 Ty.bool)
                                   (Arg.var prc.fst) (Arg.imm 0#64)) fun pz =>
                                 Expr.jnz (Arg.var pz.fst) (Expr.ret (Arg.imm 0#64, ()))
                                   (Expr.let_ (op2 (.add i64) (Arg.var sp) (Arg.imm 1#64))
                                     fun psp =>
                                    Expr.jump Js (Arg.var pidx.fst, Arg.var psp.fst, ())))
                               Blocks.nil)
                             fun Jcp =>
                             Expr.let_ (op2 (.cmp .ugt i64 Ty.bool)
                               (Arg.var pnl.fst) (Arg.imm 0#64)) fun p =>
                             Expr.jnz (Arg.var p.fst)
                               (Expr.let_ (op2 (.mul i64) (Arg.imm 8#64) (Arg.var pos1)) fun p14 =>
                                Expr.let_ (op2 (.add i64) (Arg.var wordsPtr) (Arg.var p14.fst))
                                  fun p15 =>
                                Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                                  (Arg.var scrT2, Arg.var p15.fst, Arg.var pnl.fst, ()) fun _ =>
                                Expr.jump Jcp.fst ())
                               (Expr.jump Jcp.fst ()))))))))
         (Expr.group
           (fun _ => Blocks.cons
             (fun (p : Tup Val [i64, i64]) => Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ()))
             Blocks.nil)
           rest)) ml := by
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro heq11B
    dsimp only [Arg.val, CmpOp.evalBits] at heq11B
    have heq11 : tag = 11#64 := of_decide_eq_true heq11B
    refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_
    refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
    · intro hhiB
      dsimp only [Arg.val, CmpOp.evalBits] at hhiB
      have hhi : ld >>> 48 = 0#64 := by
        have h := Classical.not_not.mp (of_decide_eq_false hhiB)
        rwa [show (BitVec.signExtend 64 48#32).toNat % 64 = 48 by decide] at h
      refine wp_step_cmp_i64 .uge ?_; rw [wp_jnz]; constructor
      · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
      · intro hspB
        dsimp only [Arg.val, CmpOp.evalBits, BitVec.ule] at hspB
        have hspLt : sp.toNat < 64 := bn_lt64_of_not_ule hspB
        refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_; refine wp_step_and_i64 ?_
        refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_; refine wp_step_and_i64 ?_
        refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_; refine wp_step_and_i64 ?_
        dsimp only [Arg.val]
        let isNeg : BitVec 64 := ld >>> ((BitVec.signExtend 64 8#32).toNat % 64) &&& 1#64
        let nl : BitVec 64 := ld >>> ((BitVec.signExtend 64 16#32).toNat % 64) &&& 65535#64
        let dl : BitVec 64 := ld >>> ((BitVec.signExtend 64 32#32).toNat % 64) &&& 65535#64
        have hsumLt : nl.toNat + dl.toNat < 2 ^ 64 := Nat.lt_trans
          (Nat.add_lt_add (Nat.and_lt_two_pow _ (n := 16) (by decide))
            (Nat.and_lt_two_pow _ (n := 16) (by decide))) (by decide)
        have hpos1N : pos1.toNat = pos.toNat + 1 := hpos1 ▸ bv64_add1_toNat_of_lt hposLt hwLen
        have hpos1Le : pos1.toNat ≤ wXs.length := hpos1N ▸ hposLt
        refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
        · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
        · intro hdl0B
          dsimp only [Arg.val, CmpOp.evalBits] at hdl0B
          have hdlPos : 0 < dl.toNat := bv64_toNat_pos_of_ne (of_decide_eq_false hdl0B)
          refine wp_step_add_i64 ?_; refine wp_step_sub_i64 ?_
          refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
          · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
          · intro hremB
            dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hremB
            have hnldlLe : nl.toNat + dl.toNat ≤ wXs.length - pos1.toNat := by
              have h1 := bn_le_of_not_ugt hremB
              rwa [bn_bv_sub_toNat_of_le (hnWords ▸ hpos1Le), hnWords,
                BitVec.toNat_add, Nat.mod_eq_of_lt hsumLt] at h1
            have hpos1nldlLe : pos1.toNat + nl.toNat + dl.toNat ≤ wXs.length := by
              rw [Nat.add_assoc]; exact bn_add_le_of_le_sub hnldlLe hpos1Le
            have hpos1nlLe : pos1.toNat + nl.toNat ≤ wXs.length :=
              Nat.le_trans (Nat.le_add_right _ _) hpos1nldlLe
            refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
            · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
            · intro hnl48B
              dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hnl48B
              have hnl48 : nl.toNat ≤ 48 := bn_le_of_not_ugt hnl48B
              refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
              · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
              · intro hdl48B
                dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hdl48B
                have hdl48 : dl.toNat ≤ 48 := bn_le_of_not_ugt hdl48B
                obtain ⟨scrBase, hscrBase⟩ : ∃ x : BitVec 64, x = workPtr + 792#64 := ⟨_, rfl⟩
                have hmUnp : (bnScrAny scrBase ⋆
                    (array64 stkPtr stk ⋆ array64 wordsPtr wXs ⋆ array64 workPtr lhsSave ⋆ R))
                    ml := by
                  unfold BnEvalMem at hm; rw [hscrBase]; exact sep_cast hm (by ac_rfl)
                obtain ⟨p1, p2, t1, t2, ga, gb, q, r, g,
                  ⟨hp1L, hp2L, ht1L, ht2L, hgaL, hgbL, hqL, hrL, hgL⟩, hmScr⟩ :=
                  unpack_bnScrAny hmUnp
                rw [bnScrMem_eq_t12] at hmScr
                rw [← hscrBase] at hscrT1 hscrT2
                rw [← hscrT1, ← hscrT2] at hmScr
                obtain ⟨pre, slotXs, post, hpreDef, _, hpostDef, _, hslotL, _, hspStk⟩ :=
                  bnStack_split_slot stkPtr stk sp.toNat hinv.1 hspLt
                obtain ⟨dstPtr, hdstDef⟩ :
                    ∃ x : BitVec 64, x = stkPtr + 8#64 * (99#64 * sp) := ⟨_, rfl⟩
                have hdstAddr : dstPtr = stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat)) :=
                  hdstDef ▸ bn_slot_addr_eq stkPtr sp hspLt
                obtain ⟨R0, hR0⟩ : ∃ P : Mem 64 → Prop, P =
                    (bnScrRestT12 scrBase p1 p2 ga gb q r g ⋆ array64 stkPtr stk ⋆
                      array64 workPtr lhsSave ⋆ R) := ⟨_, rfl⟩
                intro ⟨Jcp, ⟨⟩⟩ ⟨hJcp, _⟩
                dsimp only
                have hAfterT2 : ∀ (t2' : List (BitVec 64)) (m1 : Mem 64),
                    t2'.length = 100 →
                    limbsVal (t2'.take nl.toNat) =
                      (limbsVal wXs >>> (64 * pos1.toNat)) % 2 ^ (64 * nl.toNat) →
                    (array64 scrT1 t1 ⋆ array64 wordsPtr wXs ⋆
                      (array64 scrT2 t2' ⋆ R0)) m1 →
                    Jcp () m1 := by
                  intro t2' m1 ht2'L ht2'V hm1
                  apply hJcp () m1
                  refine wp_step_add_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
                  have hpos1nlN : (pos1 + nl).toNat = pos1.toNat + nl.toNat :=
                    bn_bv_add_toNat_of_le hpos1nlLe hwLen
                  apply frat_bn_copy_from_words_wp (wordsPtr := wordsPtr)
                    hCopy t1 wXs (pos1.toNat + nl.toNat)
                    (R' := array64 scrT2 t2' ⋆ R0)
                    (by
                      dsimp only [Arg.val]
                      change wordsPtr + (8 : BitVec 64) * (pos1 + nl) = _
                      rw [bn_words_addr_8mul wordsPtr (pos1 + nl), hpos1nlN])
                    (by change pos1.toNat + nl.toNat + dl.toNat ≤ wXs.length; exact hpos1nldlLe)
                    (by
                      change dl.toNat ≤ t1.length; rw [ht1L]
                      exact Nat.le_trans hdl48 (by decide))
                    (by dsimp only [Arg.val]; exact hm1)
                  intro t1' m2 ht1'L ht1'V hm2
                  change limbsVal (t1'.take dl.toNat) =
                    (limbsVal wXs >>> (64 * (pos1.toNat + nl.toNat))) % 2 ^ (64 * dl.toNat)
                    at ht1'V
                  dsimp only [Arg.val] at hm2 ⊢
                  refine wp_step_add_i64 ?_; refine wp_step_add_i64 ?_
                  refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
                  dsimp only [Arg.val]
                  rw [show stkPtr + (8#64 : BitVec 64) * (99#64 * sp) = dstPtr from hdstDef.symm]
                  have hneg01 : isNeg = 0#64 ∨ isNeg = 1#64 :=
                    bn_bit01_of_lt2 (Nat.and_lt_two_pow _ (n := 1) (by decide))
                  obtain ⟨Rpost, hRpost⟩ : ∃ P : Mem 64 → Prop, P =
                      bnEvalSlotRestNoWork wordsPtr stkPtr wXs pre post sp.toNat R := ⟨_, rfl⟩
                  have hm2Red : (array64 workPtr lhsSave ⋆
                      bnScrMem (workPtr + 792#64) p1 p2 t1' t2' ga gb q r g ⋆
                      array64 dstPtr slotXs ⋆ Rpost) m2 := by
                    rw [← hscrBase, bnScrMem_eq_t12, hRpost]; unfold bnEvalSlotRestNoWork
                    rw [hR0, hspStk, ← hdstAddr, hscrT1, hscrT2] at hm2
                    exact sep_cast hm2 (by ac_rfl)
                  apply frat_bn_reduce_call_wp hRed lhsSave p1 p2 t1' t2' ga gb q r g slotXs
                    (by exact hneg01)
                    (by change nl.toNat ≤ 100; exact Nat.le_trans hnl48 (by decide))
                    (by change dl.toNat ≤ 100; exact Nat.le_trans hdl48 (by decide))
                    hslotL hlhsL
                    ⟨hp1L, hp2L, ht1'L.trans ht1L, ht2'L, hgaL, hgbL, hqL, hrL, hgL⟩
                    (R := Rpost) (by dsimp only [Arg.val]; exact hm2Red)
                  intro rc slot' m3 hslot'L hrc hrcOk hm3
                  change (rc = 1#64 → 0 < limbsVal (t1'.take dl.toNat) ∧
                    BnSlotInv slot' (ratOfSigned (isNeg == 1#64)
                      (limbsVal (t2'.take nl.toNat)) (limbsVal (t1'.take dl.toNat)))) at hrcOk
                  dsimp only [Arg.val] at hm3 ⊢
                  have hm3Slot : (array64 dstPtr slot' ⋆
                      bnEvalSlotRest wordsPtr stkPtr workPtr wXs lhsSave
                        pre post sp.toNat R) m3 := by
                    rw [bnEvalSlotRest_eq_noWork, ← hRpost]; exact sep_cast hm3 (by ac_rfl)
                  have hjStk := bnStack_join_slot stkPtr stk pre slot' post sp.toNat
                    hinv.1 hspLt hpreDef hpostDef hslot'L
                  dsimp only at hjStk
                  have hm3Out := bnEvalMem_join_slot hdstAddr hjStk.2.2.2 hm3Slot
                  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
                  · intro _; rw [wp_ret]; exact hExit _ m3 hjStk.1 hm3Out
                  · intro hrcNzB
                    dsimp only [Arg.val, CmpOp.evalBits] at hrcNzB
                    have hrc1 : rc = 1#64 :=
                      hrc.elim (fun h0 => absurd h0 (of_decide_eq_false hrcNzB)) id
                    obtain ⟨hdValPos, hslot'Inv⟩ := hrcOk hrc1
                    refine wp_step_add_i64 ?_; rw [wp_jump]
                    dsimp only [vals, Arg.val]
                    have hw : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) = ld.toNat := by
                      rw [limbsVal_drop_mask64 hposLt, hld]
                    have htagW := bv64_word_tag_eq hposLt hld htag heq11 (by decide)
                    have hhiW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 48 = 0 := by
                      rw [hw]; have := congrArg BitVec.toNat hhi
                      simpa [BitVec.toNat_ushiftRight] using this
                    have hnlW : nl.toNat =
                        (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 16 &&& 65535 := by
                      dsimp only [nl]; rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hw]; rfl
                    have hdlW : dl.toNat =
                        (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 32 &&& 65535 := by
                      dsimp only [dl]; rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hw]; rfl
                    have hnegB : (isNeg == 1#64) =
                        ((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 8 &&& 1 == 1) :=
                      bn_neg_beq_eq (by
                        dsimp only [isNeg]
                        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hw]; rfl)
                    have hnShift : limbsVal wXs >>> (64 * pos1.toNat) =
                        limbsVal wXs >>> (64 * pos.toNat) >>> 64 := by
                      rw [hpos1N, nat_shift_drop_one]
                    have hdShift : limbsVal wXs >>> (64 * (pos1.toNat + nl.toNat)) =
                        limbsVal wXs >>> (64 * pos.toNat) >>> 64 >>> (64 * nl.toNat) := by
                      rw [Nat.mul_add, Nat.shiftRight_add, hnShift]
                    rw [ht1'V, hdShift] at hdValPos hslot'Inv
                    rw [ht2'V, hnShift, hnegB, bn_ratOfSigned_eq_div] at hslot'Inv
                    obtain ⟨stk', hlen', hinv', hm3Out'⟩ :=
                      bn_push_slot_mem hspLt hinv hpreDef hpostDef hdstAddr hslot'Inv hm3Slot
                    have hpos3N : ((pos1 + nl) + dl).toNat =
                        pos1.toNat + nl.toNat + dl.toNat := by
                      have h := bn_bv_add_toNat_of_le (a := pos1 + nl) (b := dl)
                        (by rw [hpos1nlN]; exact hpos1nldlLe) hwLen
                      rwa [hpos1nlN] at h
                    have hleRem : nl.toNat + dl.toNat ≤ wXs.length - pos.toNat - 1 := by
                      rw [Nat.sub_sub, ← hpos1N]; exact hnldlLe
                    have hstep := stepRpnRat_tag11 (stk := rstk) (Nat.sub_pos_of_lt hposLt)
                      htagW hhiW hnlW hdlW (Nat.ne_of_gt hdlPos) hleRem (Nat.ne_of_gt hdValPos)
                    dsimp only at hstep
                    have hremEq : wXs.length - pos.toNat - 1 - (nl.toNat + dl.toNat) =
                        wXs.length - ((pos1 + nl) + dl).toNat := by
                      rw [hpos3N, Nat.add_assoc, Nat.sub_sub _ pos.toNat 1, ← hpos1N, Nat.sub_sub]
                    have hsEq : limbsVal wXs >>> (64 * pos.toNat) >>> 64 >>>
                        (64 * nl.toNat) >>> (64 * dl.toNat) =
                        limbsVal wXs >>> (64 * ((pos1 + nl) + dl).toNat) := by
                      rw [← hdShift, ← Nat.shiftRight_add, hpos3N, ← Nat.mul_add]
                    exact hJs ((pos1 + nl) + dl) (sp + 1#64) stk' _ _ _ m3
                      (hpos3N ▸ hpos1nldlLe) hlen' hinv' hstep hremEq hsEq hm3Out'
                refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
                · intro _
                  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
                  apply frat_bn_copy_from_words_wp (wordsPtr := wordsPtr) hCopy t2 wXs pos1.toNat
                    (R' := array64 scrT1 t1 ⋆ R0)
                    (by dsimp only [Arg.val]; exact bn_words_addr_8mul wordsPtr pos1)
                    (by change pos1.toNat + nl.toNat ≤ wXs.length; exact hpos1nlLe)
                    (by
                      change nl.toNat ≤ t2.length; rw [ht2L]
                      exact Nat.le_trans hnl48 (by decide))
                    (by dsimp only [Arg.val]; rw [hR0]; exact sep_cast hmScr (by ac_rfl))
                  intro t2' m1 ht2'L ht2'V hm1
                  change limbsVal (t2'.take nl.toNat) =
                    (limbsVal wXs >>> (64 * pos1.toNat)) % 2 ^ (64 * nl.toNat) at ht2'V
                  rw [wp_jump]; dsimp only [Arg.val] at hm1
                  exact hAfterT2 t2' m1 (ht2'L.trans ht2L) ht2'V (sep_cast hm1 (by ac_rfl))
                · intro hnl0B
                  have hnl0 : nl.toNat = 0 := bn_eq0_of_not_ugt0 hnl0B
                  rw [wp_jump]
                  exact hAfterT2 t2 ml ht2L
                    (by rw [hnl0, List.take_zero, limbsVal_nil, Nat.mul_zero, Nat.pow_zero,
                      Nat.mod_one])
                    (by rw [hR0]; exact sep_cast hmScr (by ac_rfl))
  · intro hne11B
    dsimp only [Arg.val, CmpOp.evalBits] at hne11B
    exact bn_wp_forward_join2 hJs (hRest (of_decide_eq_false hne11B))

public theorem bn_eval_tag5_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wXs lhsSave stk : List (BitVec 64)} {wordsPtr stkPtr workPtr pos pos1 sp ld tag : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {rstk : List Rat}
    {Js : Cont [i64, i64]}
    {rest : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hposLt : pos.toNat < wXs.length) (hwLen : wXs.length < 2 ^ 64)
    (hpos1 : pos1 = pos + 1#64) (hld : ld = wXs[pos.toNat]!) (htag : tag = ld &&& 255#64)
    (hinv : BnStackInv stk sp.toNat rstk)
    (hm : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk R ml)
    (hExit : BnExitOk Q wordsPtr stkPtr workPtr wXs lhsSave R)
    (hJs : BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js)
    (hRest : tag ≠ 5#64 →
      ∀ (J' : Cont [i64, i64]),
        BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R
          (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk J' →
        wp Γ Q X (rest (J', ())) ml) :
    wp Γ Q X
      (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var tag) (Arg.imm 5#64)) fun peq =>
       Expr.jnz (Arg.var peq.fst)
         (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var sp) (Arg.imm 0#64)) fun p0 =>
          Expr.jnz (Arg.var p0.fst) (Expr.ret (Arg.imm 0#64, ()))
            (Expr.let_ (op2 (.sub i64) (Arg.var sp) (Arg.imm 1#64)) fun p =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 99#64) (Arg.var p.fst)) fun p =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 8#64) (Arg.var p.fst)) fun p =>
             Expr.let_ (op2 (.add i64) (Arg.var stkPtr) (Arg.var p.fst)) fun ptop =>
             Expr.group
               (fun _ => Blocks.cons
                 (fun (_ : Tup Val []) => Expr.jump Js (Arg.var pos1, Arg.var sp, ()))
                 Blocks.nil)
               fun Jn =>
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
                  Expr.store (Arg.var p8.fst) (Arg.var p5.fst) (Expr.jump Jn.fst ()))
                 (Expr.jump Jn.fst ())))
         (Expr.group
           (fun _ => Blocks.cons
             (fun (p : Tup Val [i64, i64]) => Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ()))
             Blocks.nil)
           rest)) ml := by
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro heq5B
    dsimp only [Arg.val, CmpOp.evalBits] at heq5B
    have heq5 : tag = 5#64 := of_decide_eq_true heq5B
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
    · intro hspB
      dsimp only [Arg.val, CmpOp.evalBits] at hspB
      have hsp1 : 1 ≤ sp.toNat := bv64_toNat_pos_of_ne (of_decide_eq_false hspB)
      rcases hRstk : rstk with _ | ⟨a, restR⟩
      · have h := hinv.2.2.1; rw [hRstk] at h; exact False.elim (Nat.ne_of_gt hsp1 h.symm)
      have hinvA : BnStackInv stk sp.toNat (a :: restR) := hRstk ▸ hinv
      refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_
      refine wp_step_add_i64 ?_
      refine bn_neg_top_wp hsp1 (by dsimp only [Arg.val]; rfl) hinvA hm ?_
      intro stk' ml' hlen' hinv' hm'
      rw [wp_jump]
      have hpos1N : pos1.toNat = pos.toNat + 1 := hpos1 ▸ bv64_add1_toNat_of_lt hposLt hwLen
      have htagW := bv64_word_tag_eq hposLt hld htag heq5 (by decide)
      have hstep : stepRpnRat (wXs.length - pos.toNat)
          (limbsVal wXs >>> (64 * pos.toNat)) rstk =
          some (wXs.length - pos1.toNat, limbsVal wXs >>> (64 * pos1.toNat), (-a) :: restR) := by
        rw [hRstk, stepRpnRat_tag5 (Nat.sub_pos_of_lt hposLt) htagW, hpos1N, nat_shift_drop_one,
          Nat.sub_sub]
      exact hJs pos1 sp stk' _ _ _ ml' (hpos1N ▸ hposLt) hlen' hinv' hstep rfl rfl hm'
  · intro hne5B
    dsimp only [Arg.val, CmpOp.evalBits] at hne5B
    exact bn_wp_forward_join2 hJs (hRest (of_decide_eq_false hne5B))

public theorem bn_eval_tag4_wp {Γ : Env}
    (hSwap : Γ.Has "frat_bn_swap_num_den" fratBnSwapNumDenSpec)
    {Q : Post [i64]} {X : XPost}
    {wXs lhsSave stk : List (BitVec 64)}
    {wordsPtr stkPtr workPtr scrT2 pos pos1 sp ld tag : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {rstk : List Rat}
    {Js : Cont [i64, i64]}
    {rest : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hposLt : pos.toNat < wXs.length) (hwLen : wXs.length < 2 ^ 64)
    (hscrT2 : scrT2 = (workPtr + 792#64) + 2400#64)
    (hpos1 : pos1 = pos + 1#64) (hld : ld = wXs[pos.toNat]!) (htag : tag = ld &&& 255#64)
    (hinv : BnStackInv stk sp.toNat rstk)
    (hm : BnEvalMem wordsPtr stkPtr workPtr wXs lhsSave stk R ml)
    (hExit : BnExitOk Q wordsPtr stkPtr workPtr wXs lhsSave R)
    (hJs : BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js)
    (hRest : tag ≠ 4#64 →
      ∀ (J' : Cont [i64, i64]),
        BnStepJoinOk wXs lhsSave wordsPtr stkPtr workPtr R
          (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk J' →
        wp Γ Q X (rest (J', ())) ml) :
    wp Γ Q X
      (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var tag) (Arg.imm 4#64)) fun peq =>
       Expr.jnz (Arg.var peq.fst)
         (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var sp) (Arg.imm 0#64)) fun p0 =>
          Expr.jnz (Arg.var p0.fst) (Expr.ret (Arg.imm 0#64, ()))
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
                Expr.jump Js (Arg.var pos1, Arg.var sp, ()))))
         (Expr.group
           (fun _ => Blocks.cons
             (fun (p : Tup Val [i64, i64]) => Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ()))
             Blocks.nil)
           rest)) ml := by
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro heq4B
    dsimp only [Arg.val, CmpOp.evalBits] at heq4B
    have heq4 : tag = 4#64 := of_decide_eq_true heq4B
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hExit stk ml hinv.1 hm
    · intro hspB
      dsimp only [Arg.val, CmpOp.evalBits] at hspB
      have hsp1 : 1 ≤ sp.toNat := bv64_toNat_pos_of_ne (of_decide_eq_false hspB)
      rcases hRstk : rstk with _ | ⟨a, restR⟩
      · have h := hinv.2.2.1; rw [hRstk] at h; exact False.elim (Nat.ne_of_gt hsp1 h.symm)
      have hinvA : BnStackInv stk sp.toNat (a :: restR) := hRstk ▸ hinv
      refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_
      refine wp_step_add_i64 ?_
      refine bn_inv_top_wp hSwap hsp1 (by dsimp only [Arg.val]; rfl) hscrT2 hinvA hm hExit ?_
      intro stk' ml' haNz hlen' hinv' hm'
      rw [wp_jump]
      have hpos1N : pos1.toNat = pos.toNat + 1 := hpos1 ▸ bv64_add1_toNat_of_lt hposLt hwLen
      have htagW := bv64_word_tag_eq hposLt hld htag heq4 (by decide)
      have hstep : stepRpnRat (wXs.length - pos.toNat)
          (limbsVal wXs >>> (64 * pos.toNat)) rstk =
          some (wXs.length - pos1.toNat, limbsVal wXs >>> (64 * pos1.toNat), a⁻¹ :: restR) := by
        rw [hRstk, stepRpnRat_tag4 (Nat.sub_pos_of_lt hposLt) htagW haNz,
          hpos1N, nat_shift_drop_one, Nat.sub_sub]
      exact hJs pos1 sp stk' _ _ _ ml' (hpos1N ▸ hposLt) hlen' hinv' hstep rfl rfl hm'
  · intro hne4B
    dsimp only [Arg.val, CmpOp.evalBits] at hne4B
    exact bn_wp_forward_join2 hJs (hRest (of_decide_eq_false hne4B))

end LeanQbe.T.Examples.GrindCheckers.Field.Proofs
