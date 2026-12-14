/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# FrameCalc WP Proofs: Loose-BVar, Arrow, & Implicit-Inference (`ProofsCoreAlgImplicit.lean`)
`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry` FrameCalc WP soundness proofs for:
`lk_expr_has_loose_bvar`, `lk_expr_is_arrow`, `lk_has_loose_bvars_in_domain`,
`lk_expr_infer_implicit_n`, and `lk_expr_infer_implicit` (`Core/Instantiate.lean`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgImplicit

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 Rep Std.Alloc.Spec
open Std.Alloc.Spec.Slab Std.Alloc.Growable.Spec.MultiHeap Std.Alloc.Growable.Proofs.MultiHeap
open Runtime.LeanObj Runtime.HashMap Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsContainers
open Runtime.ProofsContainers2 Runtime.ProofsHashMap Instantiate Spec ProofsData
open ProofsCoreAlgReplace ProofsCoreAlgLevel ProofsCoreAlgLevel2 ProofsCoreAlgCommon
open ProofsCoreAlgPset
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Models & Mathematical Soundness Lemmas -/

/-- Pure `is_arrow` predicate matching `lk_expr_is_arrow` (`expr.cpp:243-251`). -/
@[expose] def lkExprIsArrow : LkExpr → Bool
  | .forallE _ _ body _ => !body.hasLooseBVar 0
  | _ => false
/-- Number of leading `forallE` binders on `e`. -/
@[expose] def lkForallDepth : LkExpr → Nat
  | .forallE _ _ body _ => lkForallDepth body + 1
  | _ => 0
/-- Pure `has_loose_bvars_in_domain` matching `lk_has_loose_bvars_in_domain` (`expr.cpp:325-342`).
-/
@[expose] def lkHasLooseBVarsInDomain (b : LkExpr) (vidx : Nat) (strict : Bool) : Bool :=
  match b with
  | .forallE _ dom body bi =>
    if dom.hasLooseBVar vidx then if bi == .default then true else lkHasLooseBVarsInDomain body
      (vidx + 1) strict || lkHasLooseBVarsInDomain body 0 strict
    else lkHasLooseBVarsInDomain body (vidx + 1) strict
  | _ => !strict && b.hasLooseBVar vidx
/-- Pure `infer_implicit(e, num_params, strict)` matching `lk_expr_infer_implicit_n`
(`expr.cpp:438-454`). -/
@[expose] def lkExprInferImplicitN : LkExpr → Nat → Bool → LkExpr
  | e, 0, _ => e
  | .forallE nm ty body bi, n + 1, strict =>
    let body' := lkExprInferImplicitN body n strict
    let nbi := if bi == .default && lkHasLooseBVarsInDomain body' 0 strict then .implicit else bi
    .forallE nm ty body' nbi
  | e, _ + 1, _ => e
theorem lkForallDepth_inferImplicitN (e : LkExpr) (n : Nat) (s : Bool) :
    lkForallDepth (lkExprInferImplicitN e n s) = lkForallDepth e := by
  induction n generalizing e <;> cases e <;> simp [lkExprInferImplicitN, lkForallDepth, *]
theorem lkExprMemAt_bvr_le {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop}
    {m : Mem 64} {e : LkExpr} {p : BitVec 64} (he : lkExprMemAt NatAt IntAt m e p) :
    e.structLooseBVarRange ≤ lkExprMaxBvr ∧ lkDataLooseBVarRange e.data = e.structLooseBVarRange :=
  by
  have mk := lkDataLooseBVarRange_mkData; induction e generalizing p with
  | bvar _ => rcases he with ⟨_, hi, _⟩
              exact ⟨by simp only [LkExpr.structLooseBVarRange]; omega, mk _ _ _ _ _ _ _ (by omega)⟩
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    exact ⟨Nat.zero_le _, mk _ _ _ _ _ _ _ (Nat.zero_le _)⟩
  | app f a ihf iha =>
    rcases he with ⟨_, _, _, _, _, _, _, _, hf, ha⟩
    have ⟨_, hf2⟩ := ihf hf; have ⟨_, ha2⟩ := iha ha
    have hle : Nat.max f.structLooseBVarRange a.structLooseBVarRange ≤ lkExprMaxBvr := by
      unfold Nat.max; omega
    exact ⟨hle, by
      simp only [LkExpr.data, lkExprMkAppData_eq_mkData, LkExpr.structLooseBVarRange, hf2, ha2]
      exact mk _ _ _ _ _ _ _ hle⟩
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    rcases he with ⟨_, _, _, _, _, _, _, _, _, _, ht, hb⟩
    have ⟨_, ht2⟩ := iht ht; have ⟨_, hb2⟩ := ihb hb
    have hle : Nat.max t.structLooseBVarRange (b.structLooseBVarRange - 1) ≤ lkExprMaxBvr := by
      unfold Nat.max; omega
    exact ⟨hle, (by simp only [LkExpr.data, LkExpr.structLooseBVarRange, ht2, hb2]
                    exact mk _ _ _ _ _ _ _ hle)⟩
  | letE _ t v b _ iht ihv ihb =>
    rcases he with ⟨_, _, _, _, _, _, _, _, _, _, _, ht, hv, hb⟩
    have ⟨_, ht2⟩ := iht ht; have ⟨_, hv2⟩ := ihv hv; have ⟨_, hb2⟩ := ihb hb
    have hle : Nat.max (Nat.max t.structLooseBVarRange v.structLooseBVarRange)
        (b.structLooseBVarRange - 1) ≤ lkExprMaxBvr := by unfold Nat.max; omega
    exact ⟨hle, (by simp only [LkExpr.data, LkExpr.structLooseBVarRange, ht2, hv2, hb2]
                    exact mk _ _ _ _ _ _ _ hle)⟩
  | mdata _ _ ih => rcases he with ⟨_, _, _, _, _, _, _, _, _, he'⟩; have ⟨h1, h2⟩ := ih he'
                    exact ⟨h1, (by simp only [LkExpr.data, LkExpr.structLooseBVarRange, h2]
                                   exact mk _ _ _ _ _ _ _ h1)⟩
  | proj _ _ _ ih => rcases he with ⟨_, _, _, _, _, _, _, _, _, _, _, he'⟩; have ⟨h1, h2⟩ := ih he'
                     exact ⟨h1, (by simp only [LkExpr.data, LkExpr.structLooseBVarRange, h2]
                                    exact mk _ _ _ _ _ _ _ h1)⟩
theorem lkExpr_hasLooseBVar_false_of_range_le (e : LkExpr) (idx : Nat)
    (hle : e.structLooseBVarRange ≤ idx) : e.hasLooseBVar idx = false := by
  induction e generalizing idx with
  | bvar _ => simp only [LkExpr.structLooseBVarRange] at hle
              simp only [LkExpr.hasLooseBVar, beq_eq_false_iff_ne]; omega
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => rfl
  | app _ _ ihf iha => simp only [LkExpr.structLooseBVarRange, Nat.max] at hle
                       simp only [LkExpr.hasLooseBVar, ihf idx (by omega), iha idx (by omega),
                         Bool.or_self]
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
    simp only [LkExpr.structLooseBVarRange, Nat.max] at hle
    simp only [LkExpr.hasLooseBVar, iht idx (by omega), ihb (idx + 1) (by omega), Bool.or_self]
  | letE _ _ _ _ _ iht ihv ihb =>
    simp only [LkExpr.structLooseBVarRange, Nat.max] at hle
    simp only [LkExpr.hasLooseBVar, iht idx (by omega), ihv idx (by omega),
      ihb (idx + 1) (by omega), Bool.or_self]
  | mdata _ _ ih | proj _ _ _ ih => exact ih idx hle
theorem lkExpr_hasLooseBVar_top_of_range_pos (e : LkExpr) (hpos : 0 < e.structLooseBVarRange) :
    e.hasLooseBVar (e.structLooseBVarRange - 1) = true := by
  induction e with
  | bvar _ => simp [LkExpr.structLooseBVarRange, LkExpr.hasLooseBVar]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => simp [LkExpr.structLooseBVarRange] at hpos
  | app f a ihf iha =>
    simp only [LkExpr.structLooseBVarRange, LkExpr.hasLooseBVar, Nat.max] at hpos ⊢
    rcases Nat.le_total a.structLooseBVarRange f.structLooseBVarRange with h | h
    · rw [Nat.max_eq_left h] at hpos ⊢; simp [ihf hpos]
    · rw [Nat.max_eq_right h] at hpos ⊢; simp [iha hpos]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    simp only [LkExpr.structLooseBVarRange, LkExpr.hasLooseBVar, Nat.max] at hpos ⊢
    rcases Nat.le_total (b.structLooseBVarRange - 1) t.structLooseBVarRange with h | h
    · rw [Nat.max_eq_left h] at hpos ⊢; simp [iht hpos]
    · rw [Nat.max_eq_right h] at hpos ⊢
      simp [show b.structLooseBVarRange - 1 - 1 + 1 = b.structLooseBVarRange - 1 by omega,
        ihb (by omega)]
  | letE _ t v b _ iht ihv ihb =>
    simp only [LkExpr.structLooseBVarRange, LkExpr.hasLooseBVar, Nat.max] at hpos ⊢
    rcases Nat.le_total (b.structLooseBVarRange - 1)
        (max t.structLooseBVarRange v.structLooseBVarRange) with hmb | hmb
    · rw [Nat.max_eq_left hmb] at hpos ⊢
      rcases Nat.le_total v.structLooseBVarRange t.structLooseBVarRange with htv | htv
      · rw [Nat.max_eq_left htv] at hpos ⊢; simp [iht hpos]
      · rw [Nat.max_eq_right htv] at hpos ⊢; simp [ihv hpos]
    · rw [Nat.max_eq_right hmb] at hpos ⊢
      simp [show b.structLooseBVarRange - 1 - 1 + 1 = b.structLooseBVarRange - 1 by omega,
        ihb (by omega)]
  | mdata _ _ ih | proj _ _ _ ih => exact ih hpos
theorem lkExpr_hasLooseBVar0_of_range_le_one {b : LkExpr} (hle : b.structLooseBVarRange ≤ 1) :
    (!b.hasLooseBVar 0) = decide (b.structLooseBVarRange = 0) := by
  by_cases h0 : b.structLooseBVarRange = 0
  · rw [lkExpr_hasLooseBVar_false_of_range_le b 0 (by omega)]; simp [h0]
  · have ht := lkExpr_hasLooseBVar_top_of_range_pos b (by omega)
    rw [show b.structLooseBVarRange = 1 by omega] at ht; simp [ht, h0]
private theorem lkCtorGet_cell_lift {p v : BitVec 64} {idx : BitVec 32} {off : BitVec 64} {R F : Mem
  64 → Prop} {mR m' : Mem 64} {Q : Post [i64]} {X : XPost} (hoff : p + 8#64 + (idx.setWidth 64 <<<
  3) = p + off) (hc : (cell64 (p + off) v ⋆ R) mR) (hF : (F ⋆ Eq mR) m') (hQ : Q (v, ()) m') :
  lkCtorGetSpec (p, idx, ()) m' Q X := ⟨v, R ⋆ F, by rw [hoff]; exact sep_eq_lift hc hF, hQ⟩
theorem lkExprMemAt_forall_dom_lift {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int →
  Prop} {F : Mem 64 → Prop} {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') {nm : LkName} {ty body : LkExpr}
  {bi : LkBinderInfo} {p : BitVec 64} (he : lkExprMemAt NatAt IntAt mR (.forallE nm ty body bi) p)
  {Q : Post [i64]} {X : XPost} (hQ : ∀ tp, lkExprMemAt NatAt IntAt mR ty tp → Q (tp, ()) m') :
    lkCtorGetSpec (p, (1 : BitVec 32), ()) m' Q X := by
  rcases he with ⟨_, hdr, np, tp, bp, R, _, _, hm, _, ht, _⟩
  exact lkCtorGet_cell_lift (bv64_add_off1_l p) (R := LeanObjHdr.bytesRep.atPtr p hdr ⋆
    cell64 (p + 8#64) np ⋆ cell64 (p + 24#64) bp ⋆ cell64 (p + 32#64) _ ⋆
    cell (t := i8) (p + 40#64) bi.toU8 ⋆ R) (by sep_ac hm) hF (hQ tp ht)
theorem lkExprMemAt_forall_body_lift {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int →
  Prop} {F : Mem 64 → Prop} {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') {nm : LkName} {ty body : LkExpr}
  {bi : LkBinderInfo} {p : BitVec 64} (he : lkExprMemAt NatAt IntAt mR (.forallE nm ty body bi) p)
  {Q : Post [i64]} {X : XPost} (hQ : ∀ bp, lkExprMemAt NatAt IntAt mR body bp → Q (bp, ()) m') :
    lkCtorGetSpec (p, (2 : BitVec 32), ()) m' Q X := by
  rcases he with ⟨_, hdr, np, tp, bp, R, _, _, hm, _, _, hb⟩
  exact lkCtorGet_cell_lift (bv64_add_off2_c p) (R := LeanObjHdr.bytesRep.atPtr p hdr ⋆
    cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆ cell64 (p + 32#64) _ ⋆
    cell (t := i8) (p + 40#64) bi.toU8 ⋆ R) (by sep_ac hm) hF (hQ bp hb)
theorem lkExprMemAt_forall_bi_lift {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') {nm : LkName} {ty body : LkExpr} {bi : LkBinderInfo} {p : BitVec 64}
    (he : lkExprMemAt NatAt IntAt mR (.forallE nm ty body bi) p) {Q : Post [i32]} {X : XPost}
    (hQ : Q (bi.toU8.setWidth 32, ()) m') : lkExprBinderInfoSpec (p, ()) m' Q X := by
  rcases he with ⟨hns, hdr, np, tp, bp, R, htag, _, hm, _, _, _⟩
  refine ⟨hns, hdr, (cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) bp ⋆
      cell64 (p + 32#64) (LkExpr.forallE nm ty body bi).data ⋆ R) ⋆ F, ?_⟩; rw [ite_eq_left (Or.inr
    htag)]
  have h1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell (t := i8) (p + 40#64) bi.toU8) ⋆
      (cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) bp ⋆
       cell64 (p + 32#64) (LkExpr.forallE nm ty body bi).data ⋆ R)) mR := by sep_ac hm
  have h2 := sep_eq_lift h1 hF
  exact ⟨bi.toU8, by sep_ac h2, hQ⟩

end

/-! ## 2. Shared `wp` Steppers, `PsetBuf`, Generic DAG Invariant, & 2-Word Stack Helpers -/

local macro "call_spec " h:ident : tactic =>
  `(tactic| (apply wp_call_of_spec; apply $h; dsimp only [vals, Arg.val]))
local macro "wp_op" : tactic =>
  `(tactic| (rw [wp]; dsimp only [Op.wp, OpCode.wp, op2, lift2, liftCmp, CmpOp.evalBits, vals,
    Arg.val]))
local macro "wp_jnz" : tactic => `(tactic| (rw [wp]; dsimp only [Arg.val]))
local macro "fstep " t:term : tactic => `(tactic| (sym => fsteps; tactic => exact $t))
local macro "bv64" : term => `(BitVec.ofNat 64)
local macro "amIns" : term => `(AllocMap.insert)
local macro "SRG" : term => `(SameRegionsGeom)
local macro "MHI" : term => `(MultiHeapInv)
local macro "EMem" : term => `(lkExprMemAt)
theorem bv64_ult_max_t {x : BitVec 64} (h : 0x01000000 < x.toNat) :
    (0x01000000#64 : BitVec 64).ult x = true := by simp [BitVec.ult, h]
theorem bv64_ult_max_f {x : BitVec 64} (h : ¬ 0x01000000 < x.toNat) :
    (0x01000000#64 : BitVec 64).ult x = false := by simp [BitVec.ult, h]
theorem sep_swap12 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (B ⋆ (A ⋆ C)) m := by sep_ac h
theorem sep_rot2 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (B ⋆ (A ⋆ C)) m := by sep_ac h
section WpSteps
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
theorem wp_cmp_eq32_true {a b : BitVec 32} {t e : Expr Val Cont rs} (h : a = b)
    (ht : wp Γ Q X t m) : wp Γ Q X (.let_ (op2 (.cmp .eq i32) (Arg.var a) (Arg.imm b)) fun p =>
      .jnz (Arg.var p.fst) t e) m := by wp_op; rw [wp]; subst h; simp [ht]
theorem wp_cmp_eq32_false {a b : BitVec 32} {t e : Expr Val Cont rs} (h : a ≠ b)
    (he : wp Γ Q X e m) : wp Γ Q X (.let_ (op2 (.cmp .eq i32) (Arg.var a) (Arg.imm b)) fun p =>
      .jnz (Arg.var p.fst) t e) m := by wp_op; rw [wp]; simp [h, he]
theorem wp_cmp_ne32_true {a b : BitVec 32} {t e : Expr Val Cont rs} (h : a ≠ b)
    (ht : wp Γ Q X t m) : wp Γ Q X (.let_ (op2 (.cmp .ne i32) (Arg.var a) (Arg.imm b)) fun p =>
      .jnz (Arg.var p.fst) t e) m := by wp_op; rw [wp]; simp [h, ht]
theorem wp_cmp_ne32_false {a b : BitVec 32} {t e : Expr Val Cont rs} (h : a = b)
    (he : wp Γ Q X e m) : wp Γ Q X (.let_ (op2 (.cmp .ne i32) (Arg.var a) (Arg.imm b)) fun p =>
      .jnz (Arg.var p.fst) t e) m := by wp_op; rw [wp]; subst h; simp [he]
theorem wp_pass_i64 {J0 : Cont [i64]} {entry : Tup Cont [[i64]] → Expr Val Cont rs} (he : ∀ J : Cont
  [i64], (∀ v m', J0 (v, ()) m' → J (v, ()) m') → wp Γ Q X (entry (J, ())) m) : wp Γ Q X (.group
  (sig := [[i64]]) (fun _ => .cons (fun p => .jump J0 (Arg.var p.fst, ())) .nil) entry) m :=
  wp_join_state1 (t := i64) (α := BitVec 64) id (fun v m' => J0 (v, ()) m') (fun _ _ _ h => h) he
theorem wp_dead_join0 {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (he : ∀ J : Cont [], wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join_state0 (α := Unit) (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun J _ => he J)
end WpSteps
abbrev Slot24s := List (BitVec 64 × BitVec 64 × BitVec 64)
abbrev PairWork := List (BitVec 64 × BitVec 64 × LkExpr)
abbrev pairBs {α : Type} (st : List (BitVec 64 × BitVec 64 × α)) (tl : List UInt8) :=
  bytes64 (lkPairWords st) ++ tl
structure PsetBuf (psRaw : BitVec 64) (psCap : Nat) where
  entries : BitVec 64
  cap : BitVec 64
  len : BitVec 64
  es : Slot24s
  allocCap : Nat
def pLive (live0 : AllocMap) (psRaw : BitVec 64) (psCap : Nat) (stk : BitVec 64) (stkCap : Nat)
    (pb : PsetBuf psRaw psCap) : AllocMap :=
  let base := (amIns live0 psRaw psCap).insert stk stkCap
  if pb.entries = 0#64 then base else amIns base pb.entries pb.allocCap
def PsetBuf.mem {psRaw : BitVec 64} {psCap : Nat} (pb : PsetBuf psRaw psCap) : Mem 64 → Prop :=
  lkPsetHdrMem psRaw pb.entries pb.cap pb.len ⋆
    lkSlot24BufFoot pb.entries pb.cap pb.es pb.allocCap ⋆ region (psRaw + 24#64) (psCap - 24)
def PsetBuf.Wf {psRaw : BitVec 64} {psCap : Nat} (pb : PsetBuf psRaw psCap) (live0 : AllocMap) (stk
  : BitVec 64) : Prop := 24 ≤ psCap ∧ psCap ≤ 2 ^ 64 ∧ (pb.entries = 0#64 ↔ pb.cap = 0#64) ∧
  pb.len.toNat ≤ pb.cap.toNat ∧ pb.cap.toNat < 2 ^ 59 ∧ (pb.entries ≠ 0#64 → pb.entries ≠ psRaw ∧
  pb.entries ≠ stk ∧ live0 pb.entries = none ∧ pb.es.length = pb.cap.toNat ∧ lkHmapCountUsed pb.es ≤
  pb.len.toNat ∧ pb.cap.toNat * 24 ≤ pb.allocCap ∧ pb.allocCap ≤ 2 ^ 64)
def PsetBuf.Has {psRaw : BitVec 64} {psCap : Nat} (pb : PsetBuf psRaw psCap) (a b : BitVec 64) :
    Prop := pb.entries ≠ 0#64 ∧ ∃ e ∈ pb.es, e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b
local macro "psetStkMem" rt:term:max psRaw:term:max stk:term:max regs:term:max live0:term:max
  psCap:term:max stkCap:term:max pb:term:max bs:term:max F:term:max mR:term:max m:term:max : term =>
  `((MHI $rt $regs (pLive $live0 $psRaw $psCap $stk $stkCap $pb) ⋆ bytes $stk $bs ⋆ ($pb).mem ⋆ $F ⋆
  Eq $mR) $m)
local macro "psetStkMemF" rt:term:max psRaw:term:max stk:term:max regs:term:max live0:term:max
  psCap:term:max stkCap:term:max pb:term:max bs:term:max F:term:max mR:term:max : term => `(MHI $rt
  $regs (pLive $live0 $psRaw $psCap $stk $stkCap $pb) ⋆ bytes $stk $bs ⋆ ($pb).mem ⋆ $F ⋆ Eq $mR)
structure PsetStkWf (regs0 regs : List RegionEntry) (live0 : AllocMap)
    (psRaw cap stk top : BitVec 64) (psCap stkCap : Nat) (pb : PsetBuf psRaw psCap)
    (st : PairWork) (tail : List UInt8) : Prop where
  geom : SRG regs0 regs
  stk0 : stk ≠ 0#64
  nePS : stk ≠ psRaw
  liveStk : live0 stk = none
  pbWf : pb.Wf live0 stk
  stLen : st.length = top.toNat
  topLe : top.toNat ≤ cap.toNat
  capPos : 0 < cap.toNat
  capLe : cap.toNat ≤ 0x01000000
  stkCapLe : 16 * cap.toNat ≤ stkCap
  totLen : 16 * st.length + tail.length = stkCap
  stkFit : stk.toNat + stkCap < 2 ^ 64
abbrev PsetBrkSt (psRaw : BitVec 64) (psCap : Nat) := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32
  × BitVec 32 × List RegionEntry × Nat × PsetBuf psRaw psCap × List UInt8
abbrev PsetLoopSt (psRaw : BitVec 64) (psCap : Nat) := BitVec 64 × BitVec 64 × BitVec 64 × List
  RegionEntry × Nat × PsetBuf psRaw psCap × PairWork × List UInt8
abbrev PsetBrkInv (regs0 : List RegionEntry) (live0 : AllocMap) (psRaw : BitVec 64)
    (psCap : Nat) (target : Bool) (b : PsetBrkSt psRaw psCap) : Prop :=
  let (_, stk, _, found, oom, regs, stkCap, pb, bs) := b
  SRG regs0 regs ∧ stk ≠ 0#64 ∧ stk ≠ psRaw ∧ live0 stk = none ∧
    bs.length = stkCap ∧ pb.Wf live0 stk ∧ (oom ≠ 0#32 ∨ found = if target then 1#32 else 0#32)
theorem PsetStkWf.bsLen {regs0 regs : List RegionEntry} {live0 : AllocMap} {psRaw cap stk top :
  BitVec 64} {psCap stkCap : Nat} {pb : PsetBuf psRaw psCap} {st : PairWork} {tail : List UInt8} (h
  : PsetStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail) :
    (pairBs st tail).length = stkCap := by
  rw [List.length_append, bytes64_length, lkPairWords_length]; have := h.totLen; omega
theorem PsetStkWf.upd {regs0 regs regs' : List RegionEntry} {live0 : AllocMap} {psRaw cap stk top :
  BitVec 64} {psCap stkCap : Nat} {pb pb' : PsetBuf psRaw psCap} {st : PairWork} {tail : List UInt8}
  (h : PsetStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail) (hg : SRG regs0 regs')
  (hp : pb'.Wf live0 stk) : PsetStkWf regs0 regs' live0 psRaw cap stk top psCap stkCap pb' st tail
  := ⟨hg, h.stk0, h.nePS, h.liveStk, hp, h.stLen, h.topLe, h.capPos, h.capLe, h.stkCapLe, h.totLen,
  h.stkFit⟩
theorem lkCell3_to_region24 {p a b c : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) ⋆ F) m) :
    (region p 24 ⋆ F) m := by
  have h1 : ((region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8) ⋆ F) m :=
    sep_mono (fun _ hx => sep_mono2 (sep_mono2 (fun _ => cell64_to_region8)
      (fun _ => cell64_to_region8)) (fun _ => cell64_to_region8) _ hx) hm
  rwa [region_merge_off (n := 16) (by bv_omega) rfl (by decide),
    region_merge_off (n := 24) (by bv_omega) rfl (by decide)] at h1
theorem lkRegion_to_psetHdr {p : BitVec 64} {cap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hle : 24 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ F) m) :
    ∃ e0 c0 l0, (lkPsetHdrMem p e0 c0 l0 ⋆ region (p + 24#64) (cap - 24) ⋆ F) m := by
  have hsp : region p cap = (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
      region (p + 24#64) (cap - 24)) := by
    rw [region_split_at (a := 8) (by omega) hfit, region_split_at (p := p + 8#64) (a := 8)
      (by omega) (by omega), region_split_at (p := p + 8#64 + 8#64) (a := 8) (by omega) (by omega),
      show p + 8#64 + 8#64 = p + 16#64 by bv_omega, show p + 16#64 + 8#64 = p + 24#64 by bv_omega,
      show cap - 8 - 8 - 8 = cap - 24 by omega]; ac_rfl
  rw [hsp] at hm
  have st : ∀ {q : BitVec 64} {R : Mem 64 → Prop}, (region q 8 ⋆ R) m → ∃ v, (cell64 q v ⋆ R) m :=
    fun h => sep_ex_l.mp (sep_mono (P' := fun m' => ∃ v : BitVec 64, cell64 _ v m')
      (fun _ => region_to_cell_bits (b := 8)) h)
  obtain ⟨e0, hm1⟩ := st (by sep_ac hm : (region p 8 ⋆ (region (p + 8#64) 8 ⋆
    region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24) ⋆ F)) m)
  obtain ⟨c0, hm2⟩ := st (by sep_ac hm1 : (region (p + 8#64) 8 ⋆ (cell64 p e0 ⋆
    region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24) ⋆ F)) m)
  obtain ⟨l0, hm3⟩ := st (by sep_ac hm2 : (region (p + 16#64) 8 ⋆ (cell64 p e0 ⋆
    cell64 (p + 8#64) c0 ⋆ region (p + 24#64) (cap - 24) ⋆ F)) m)
  exact ⟨e0, c0, l0, by unfold lkPsetHdrMem; sep_ac hm3⟩
theorem lkPsetHdr_to_region {p e0 c0 l0 : BitVec 64} {cap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hle : 24 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (lkPsetHdrMem p e0 c0 l0 ⋆ region (p + 24#64) (cap - 24) ⋆ F) m) : (region p cap ⋆ F) m :=
  by
  unfold lkPsetHdrMem at hm
  have h1 := lkCell3_to_region24 (by sep_ac hm : ((cell64 p e0 ⋆ cell64 (p + 8#64) c0 ⋆
    cell64 (p + 16#64) l0) ⋆ (region (p + 24#64) (cap - 24) ⋆ F)) m)
  have h2 : ((region p 24 ⋆ region (p + 24#64) (cap - 24)) ⋆ F) m := by sep_ac h1
  rwa [region_merge_off (n := cap) rfl (by omega) hfit] at h2
theorem lkSlot24Array_to_region_aux : ∀ (p : BitVec 64) (es : Slot24s) (F : Mem 64 → Prop) (m : Mem
  64), es.length * 24 ≤ 2 ^ 64 → (lkSlot24Array p es ⋆ F) m → (region p (es.length * 24) ⋆ F) m
  | _, [], _, _, _, hm => by simp [region_zero, lkSlot24Array] at hm ⊢; exact hm
  | p, e :: es, F, m, hfit, hm => by
      simp only [lkSlot24Array, lkSlot24Cell] at hm
      have h1 := lkCell3_to_region24 (by sep_ac hm : ((cell64 p e.1 ⋆ cell64 (p + 8#64) e.2.1 ⋆
        cell64 (p + 16#64) e.2.2) ⋆ (lkSlot24Array (p + 24#64) es ⋆ F)) m)
      have h2 := lkSlot24Array_to_region_aux (p + 24#64) es (region p 24 ⋆ F) m
        (by simp at hfit; omega) (by sep_ac h1)
      have h3 : ((region p 24 ⋆ region (p + 24#64) (es.length * 24)) ⋆ F) m := by sep_ac h2
      rwa [region_merge_off (n := (e :: es).length * 24) rfl (by simp; omega) hfit] at h3
theorem lkSlot24Buf_to_region {p cap : BitVec 64} {es : Slot24s} {allocCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (he0 : p ≠ 0#64) (hlen : es.length = cap.toNat)
    (hle : cap.toNat * 24 ≤ allocCap) (hfit : allocCap ≤ 2 ^ 64)
    (hm : (lkSlot24BufFoot p cap es allocCap ⋆ F) m) : (region p allocCap ⋆ F) m := by
  unfold lkSlot24BufFoot at hm; rw [ite_eq_right he0] at hm
  have h1 := lkSlot24Array_to_region_aux p es (region (p + bv64 (cap.toNat * 24)) (allocCap -
    cap.toNat * 24) ⋆ F) m (by omega) (by sep_ac hm)
  rw [hlen] at h1; have h2 : ((region p (cap.toNat * 24) ⋆ region (p + bv64 (cap.toNat * 24))
    (allocCap - cap.toNat * 24)) ⋆ F) m := by sep_ac h1
  rwa [region_merge_off (n := allocCap) rfl (by omega) hfit] at h2
theorem allocMap_erase_insert_self (M : AllocMap) (p : BitVec 64) (c : Nat) (hnone : M p = none) :
    (amIns M p c).erase p = M := by
  funext q; unfold AllocMap.erase AllocMap.insert; by_cases hq : q = p <;> simp [hq, hnone]
theorem allocMap_insert_comm (M : AllocMap) {p q : BitVec 64} {cp cq : Nat} (hne : p ≠ q) :
    amIns (amIns M p cp) q cq = amIns (amIns M q cq) p cp := by
  funext r; unfold AllocMap.insert
  by_cases hrp : r = p <;> by_cases hrq : r = q <;> simp [hrp, hrq, hne, hne.symm]
section PsetLive
variable {live0 : AllocMap} {psRaw stk : BitVec 64} {psCap stkCap : Nat} {pb : PsetBuf psRaw psCap}
theorem psetStkLive_stk_some (hwf : pb.Wf live0 stk) :
    pLive live0 psRaw psCap stk stkCap pb stk = some stkCap := by
  unfold pLive; by_cases he : pb.entries = 0#64
  · rw [ite_eq_left he]; simp [AllocMap.insert]
  · rw [ite_eq_right he]; simp [AllocMap.insert, (hwf.2.2.2.2.2 he).2.1.symm]
theorem psetStkLive_erase_stk (hnePS : stk ≠ psRaw) (hliveStk : live0 stk = none) (hwf : pb.Wf live0
  stk) : (pLive live0 psRaw psCap stk stkCap pb).erase stk = if pb.entries = 0#64 then amIns live0
  psRaw psCap else amIns (amIns live0 psRaw psCap) pb.entries pb.allocCap := by
  unfold pLive; by_cases he : pb.entries = 0#64
  · rw [ite_eq_left he, ite_eq_left he]
    exact allocMap_erase_insert_self _ _ _ (by simp [AllocMap.insert, hnePS, hliveStk])
  · rw [ite_eq_right he, ite_eq_right he]; have hneE := (hwf.2.2.2.2.2 he).2.1
    funext q; unfold AllocMap.erase AllocMap.insert
    by_cases hq : q = stk <;> by_cases hqe : q = pb.entries <;>
      simp [hq, hqe, hneE, hneE.symm, hnePS, hliveStk]
theorem psetStkLive_realloc {np : BitVec 64} {newStkCap : Nat} (hnePS : stk ≠ psRaw) (hliveStk :
  live0 stk = none) (hwf : pb.Wf live0 stk) (hnoneNp : (pLive live0 psRaw psCap stk stkCap pb).erase
  stk np = none) : np ≠ psRaw ∧ live0 np = none ∧ pb.Wf live0 np ∧ amIns ((pLive live0 psRaw psCap
  stk stkCap pb).erase stk) np newStkCap = pLive live0 psRaw psCap np newStkCap pb := by
  rw [psetStkLive_erase_stk hnePS hliveStk hwf] at hnoneNp ⊢
  by_cases he : pb.entries = 0#64
  · rw [ite_eq_left he] at hnoneNp ⊢
    have hnpPS : np ≠ psRaw := fun h => by subst h; simp [AllocMap.insert] at hnoneNp
    exact ⟨hnpPS, by simpa [AllocMap.insert, hnpPS] using hnoneNp,
      ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, fun h => absurd he h⟩,
      by unfold pLive; rw [ite_eq_left he]⟩
  · rw [ite_eq_right he] at hnoneNp ⊢
    have hnpE : np ≠ pb.entries := fun h => by subst h; simp [AllocMap.insert] at hnoneNp
    have hnpPS : np ≠ psRaw := fun h => by subst h; simp [AllocMap.insert, hnpE] at hnoneNp
    refine ⟨hnpPS, by simpa [AllocMap.insert, hnpE, hnpPS] using hnoneNp,
      ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, fun h =>
        let h' := hwf.2.2.2.2.2 h; ⟨h'.1, hnpE.symm, h'.2.2⟩⟩,
      by unfold pLive; rw [ite_eq_right he]; exact allocMap_insert_comm _ hnpE.symm⟩
end PsetLive
theorem lkPsetHdr_free_step {rt psRaw : BitVec 64} {regs : List RegionEntry} {live0 : AllocMap}
  {psCap : Nat} {F : Mem 64 → Prop} {mR m : Mem 64} {Q : Post []} {X : XPost} (hps0 : psRaw ≠ 0#64)
  (hlivePS : live0 psRaw = none) (hps24 : 24 ≤ psCap) (hpsLt : psCap ≤ 2 ^ 64) (hm : (MHI rt regs
  (amIns live0 psRaw psCap) ⋆ lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap -
  24) ⋆ F ⋆ Eq mR) m) (hQ : ∀ regs' m', SRG regs regs' → (MHI rt regs' live0 ⋆ F ⋆ Eq mR) m' →
      Q () m') : c0MheapFreeSpec (rt, psRaw, ()) m Q X := by
  have hmr := lkPsetHdr_to_region hps24 hpsLt (by sep_ac hm :
    (lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆
      (MHI rt regs (amIns live0 psRaw psCap) ⋆ F ⋆ Eq mR)) m)
  refine ⟨regs, amIns live0 psRaw psCap, F ⋆ Eq mR, ?_⟩; rw [ite_eq_right hps0]
  refine ⟨psCap, by simp [AllocMap.insert], by sep_ac hmr, fun r' m' hg hm' =>
    hQ r' m' hg (by rw [allocMap_erase_insert_self _ _ _ hlivePS] at hm'; sep_ac hm')⟩
theorem lkPsetBuf_brk_wp {Γ : Env} (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hDestroy : Γ.Has
  "lk_pset_destroy" lkPsetDestroySpec) {rt psRaw : BitVec 64} {target : Bool} {regs0 : List
  RegionEntry} {live0 : AllocMap} {psCap : Nat} {b : PsetBrkSt psRaw psCap} {F : Mem 64 → Prop} {mR
  m : Mem 64} {Q : Post [i32]} {X : XPost} (hps0 : psRaw ≠ 0#64) (hlivePS : live0 psRaw = none)
  (hinv : PsetBrkInv regs0 live0 psRaw psCap target b) (hm : psetStkMem rt psRaw b.2.1 b.2.2.2.2.2.1
  live0 psCap b.2.2.2.2.2.2.1 b.2.2.2.2.2.2.2.1 b.2.2.2.2.2.2.2.2 F mR m) (hQ0 : ∀ res regs' m', SRG
  regs0 regs' → (MHI rt regs' live0 ⋆ F ⋆ Eq mR) m' → (res = (if target then 1#32 else 0#32) ∨ res =
  2#32) → Q (res, ()) m') : wp Γ Q X (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var
  rt, Arg.var b.2.1, ()) fun _ => .call (as := [i64, i64]) (bs := []) "lk_pset_destroy" (Arg.var rt,
  Arg.var psRaw, ()) fun _ => .call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt,
  Arg.var psRaw, ()) fun _ => .group (sig := [[i32]]) (fun _ => .cons (fun p => .ret (Arg.var p.fst,
  ())) .nil) fun Js => .let_ (op2 (.cmp .ne i32) (Arg.var b.2.2.2.2.1) (Arg.imm 0)) fun p => .jnz
  (Arg.var p.fst)
            (.jump Js.fst (Arg.imm 2, ())) (.jump Js.fst (Arg.var b.2.2.2.1, ()))) m := by
  rcases b with ⟨_, stk, _, found, oom, regs, stkCap, pb, bs⟩; dsimp only at hm
  rcases hinv with ⟨hgeom, hstk0, hnePS, hliveStk, hlen, hwf, hres⟩
  call_spec hFree; dsimp only [c0MheapFreeSpec]
  refine ⟨regs, pLive live0 psRaw psCap stk stkCap pb, pb.mem ⋆ F ⋆ Eq mR, ?_⟩
  rw [ite_eq_right hstk0]
  refine ⟨stkCap, psetStkLive_stk_some hwf, bytes_to_region_sep hlen (by sep_ac hm),
    fun regs1 m1 hgeom1 hm1 => ?_⟩
  rw [psetStkLive_erase_stk hnePS hliveStk hwf] at hm1; call_spec hDestroy
  dsimp only [lkPsetDestroySpec]
  have finishPS : ∀ regs2 m2, SRG regs1 regs2 → (MHI rt regs2 (amIns live0 psRaw psCap) ⋆
      lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆ F ⋆ Eq mR) m2 →
      wp Γ Q X (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var psRaw, ())
        fun _ => .group (sig := [[i32]]) (fun _ => .cons (fun p => .ret (Arg.var p.fst, ())) .nil)
          fun Js => .let_ (op2 (.cmp .ne i32) (Arg.var oom) (Arg.imm 0)) fun p =>
            .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 2, ())) (.jump Js.fst (Arg.var found, ())))
        m2 := fun regs2 m2 hgeom2 hm2 => by
    call_spec hFree; refine lkPsetHdr_free_step hps0 hlivePS hwf.1 hwf.2.1 hm2 fun r3 m3 hg3 hm3 =>
      ?_
    have hgt := SameRegionsGeom.trans hgeom (SameRegionsGeom.trans (SameRegionsGeom.trans hgeom1
      hgeom2) hg3)
    refine wp_join_state1 (t := i32) (α := BitVec 32) id (fun r m' => m' = m3 ∧ (r = (if target
      then 1#32 else 0#32) ∨ r = 2#32)) (fun _ r _ ⟨hmE, hr⟩ => hmE ▸ hQ0 r r3 m3 hgt hm3 hr)
      fun _ hJ => ?_
    by_cases ho : oom = 0#32
    · exact wp_cmp_ne32_false ho (hJ found m3 ⟨rfl, Or.inl (hres.resolve_left fun h => h ho)⟩)
    · exact wp_cmp_ne32_true ho (hJ 2#32 m3 ⟨rfl, Or.inr rfl⟩)
  by_cases he : pb.entries = 0#64
  · rw [ite_eq_left he] at hm1; refine ⟨regs1, amIns live0 psRaw psCap, pb.entries, pb.cap, pb.len,
      region (psRaw + 24#64) (psCap - 24) ⋆ F ⋆ Eq mR, ?_⟩
    rw [ite_eq_left he]; unfold PsetBuf.mem lkSlot24BufFoot at hm1; rw [ite_eq_left he] at hm1
    exact ⟨by rw [← he]; sep_ac hm1, fun m2 hm2 => finishPS regs1 m2 (SameRegionsGeom.refl regs1)
      (by sep_ac hm2)⟩
  · rw [ite_eq_right he] at hm1; have hE := hwf.2.2.2.2.2 he; unfold PsetBuf.mem at hm1
    have hm1r := lkSlot24Buf_to_region he hE.2.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2 (by sep_ac hm1 :
      (lkSlot24BufFoot pb.entries pb.cap pb.es pb.allocCap ⋆ (MHI rt regs1 (amIns (amIns live0 psRaw
      psCap) pb.entries pb.allocCap) ⋆ lkPsetHdrMem psRaw pb.entries pb.cap pb.len ⋆ region (psRaw +
      24#64) (psCap - 24) ⋆ F ⋆ Eq mR)) m1)
    refine ⟨regs1, amIns (amIns live0 psRaw psCap) pb.entries pb.allocCap, pb.entries, pb.cap,
      pb.len, region (psRaw + 24#64) (psCap - 24) ⋆ F ⋆ Eq mR, ?_⟩; rw [ite_eq_right he]
    refine ⟨pb.allocCap, by simp [AllocMap.insert], by sep_ac hm1r, fun r2 m2 hg2 hm2 => ?_⟩
    rw [allocMap_erase_insert_self _ _ _ (by simp [AllocMap.insert, hE.1, hE.2.2.1])] at hm2
    exact finishPS r2 m2 hg2 (by sep_ac hm2)
theorem lkPsetBuf_insert_step {rt psRaw stk a b : BitVec 64} {regs : List RegionEntry} {live0 :
  AllocMap} {psCap stkCap : Nat} {pb : PsetBuf psRaw psCap} {R : Mem 64 → Prop} {m : Mem 64} {Q :
  Post [i32]} {X : XPost} (hwf : pb.Wf live0 stk) (hm : (MHI rt regs (pLive live0 psRaw psCap stk
  stkCap pb) ⋆ pb.mem ⋆ R) m) (hQ : ∀ (r : BitVec 32) (regs' : List RegionEntry) (pb' : PsetBuf
  psRaw psCap) (m' : Mem 64), SRG regs regs' → pb'.Wf live0 stk → (MHI rt regs' (pLive live0 psRaw
  psCap stk stkCap pb') ⋆ pb'.mem ⋆ R) m' → ((r = 2#32) ∨ (r = 0#32 ∧ pb.Has a b ∧ (∀ x y, pb'.Has x
  y ↔ pb.Has x y)) ∨ (r = 1#32 ∧ ∀ x y, pb'.Has x y ↔ (x = a ∧ y = b) ∨ pb.Has x y)) → Q (r, ()) m')
  :
    lkPsetInsertStrongSpec (rt, psRaw, a, b, ()) m Q X := by
  dsimp only [lkPsetInsertStrongSpec]; have hliveE : pb.entries ≠ 0#64 →
      pLive live0 psRaw psCap stk stkCap pb pb.entries = some pb.allocCap := fun he => by
    unfold pLive; rw [ite_eq_right he]; simp [AllocMap.insert]
  refine ⟨regs, pLive live0 psRaw psCap stk stkCap pb, pb.entries, pb.cap, pb.len, pb.es,
    pb.allocCap, region (psRaw + 24#64) (psCap - 24) ⋆ R, hwf.2.2.1, fun he =>
      let hE := hwf.2.2.2.2.2 he
      ⟨hE.2.2.2.1, hwf.2.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2, hliveE he⟩,
    by unfold PsetBuf.mem at hm; sep_ac hm, ?_⟩
  by_cases hhit : pb.entries ≠ 0#64 ∧ lkPsetProbeAux pb.es (pb.cap - 1#64) a b (lkHashPair a b &&&
    (pb.cap - 1#64)) pb.cap.toNat = true
  · rw [ite_eq_left hhit]; exact hQ 0#32 regs pb m (SameRegionsGeom.refl regs) hwf hm (Or.inr
    (Or.inl ⟨rfl, ⟨hhit.1, lkPsetProbeAux_true_mem _ _ _ _ _ _ hhit.2⟩, fun _ _ => Iff.rfl⟩))
  rw [ite_eq_right hhit]
  rintro r m' (⟨rfl, _, hm'⟩ | ⟨regs1, live1, entries1, cap1, es1, allocCap1, hgeom1, he1, hc1,
    hes1, hcapLt1, hle1, hfit1, _, hcnt1, hmem1, hnoReh, hReh, hmatch⟩)
  · exact hQ 2#32 regs pb m' (SameRegionsGeom.refl regs) hwf (by unfold PsetBuf.mem; sep_ac hm')
      (Or.inl rfl)
  have hBase : entries1 ≠ psRaw ∧ entries1 ≠ stk ∧ live0 entries1 = none ∧
      live1 = pLive live0 psRaw psCap stk stkCap ⟨entries1, cap1, pb.len, es1, allocCap1⟩ ∧
      pb.len.toNat < cap1.toNat := by
    by_cases hre : pb.cap = 0#64 ∨ pb.cap.ult ((pb.len + 1#64) * 2#64) = true
    · obtain ⟨hnone1, hlenLt1, _, hlive1Eq⟩ := hReh hre
      have hbaseNone : ((amIns live0 psRaw psCap).insert stk stkCap) entries1 = none ∧
          live1 = pLive live0 psRaw psCap stk stkCap ⟨entries1, cap1, pb.len, es1,
            allocCap1⟩ := by
        rw [hlive1Eq]; unfold pLive at hnone1 ⊢; by_cases he : pb.entries = 0#64
        · rw [ite_eq_left he] at hnone1; rw [ite_eq_left he, ite_eq_left he, ite_eq_right he1]
          exact ⟨hnone1, rfl⟩
        · rw [ite_eq_right he] at hnone1; rw [ite_eq_right he, ite_eq_right he, ite_eq_right he1]
          have hneE : entries1 ≠ pb.entries := fun h => by subst h; simp [AllocMap.insert] at hnone1
          have hE := hwf.2.2.2.2.2 he; refine ⟨by simpa [AllocMap.insert, hneE] using hnone1, ?_⟩
          funext q; unfold AllocMap.erase AllocMap.insert
          by_cases hq : q = pb.entries <;> by_cases hq1 : q = entries1 <;>
            simp [hq, hq1, hneE, hneE.symm, hE.1, hE.2.1, hE.2.2.1]
      have hneStk : entries1 ≠ stk := fun h => by subst h; simp [AllocMap.insert] at hbaseNone
      have hnePS : entries1 ≠ psRaw := fun h => by
        subst h; simp [AllocMap.insert, hneStk] at hbaseNone
      exact ⟨hnePS, hneStk, by simpa [AllocMap.insert, hneStk, hnePS] using hbaseNone.1,
        hbaseNone.2, hlenLt1⟩
    · have hc0 : pb.cap ≠ 0#64 := fun h => hre (Or.inl h)
      have hgf : pb.cap.ult ((pb.len + 1#64) * 2#64) = false :=
        Bool.eq_false_iff.mpr fun h => hre (Or.inr h)
      obtain ⟨_, rfl, rfl, rfl, rfl, rfl⟩ := hnoReh hc0 hgf
      have hE := hwf.2.2.2.2.2 (fun h => hc0 (hwf.2.2.1.mp h))
      have hlen1 : pb.len.toNat < pb.cap.toNat := by
        have := hwf.2.2.2.2.1; have := hwf.2.2.2.1
        have hmul : ((pb.len + 1#64) * 2#64).toNat = (pb.len.toNat + 1) * 2 := by
          rw [BitVec.toNat_mul, bv64_add1_toNat (by omega),
            show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
        unfold BitVec.ult at hgf; rw [hmul] at hgf; simp only [decide_eq_false_iff_not] at hgf
        omega
      exact ⟨hE.1, hE.2.1, hE.2.2.1, rfl, hlen1⟩
  obtain ⟨hnePS, hneStk, h0, hlive1Eq, hlenLt1⟩ := hBase
  have hcntLe : lkHmapCountUsed es1 ≤ pb.len.toNat := by
    rw [hcnt1]; split
    · exact Nat.zero_le _
    · rename_i he0; exact (hwf.2.2.2.2.2 he0).2.2.2.2.1
  let pbN : PsetBuf psRaw psCap := ⟨entries1, cap1, pb.len, es1, allocCap1⟩
  have hwfN : pbN.Wf live0 stk := ⟨hwf.1, hwf.2.1, ⟨fun h => absurd h he1, fun h => absurd h hc1⟩,
    by dsimp [pbN]; omega, hcapLt1, fun _ => ⟨hnePS, hneStk, h0, hes1, hcntLe, hle1, hfit1⟩⟩
  cases hpr : lkPsetInsProbe es1 cap1 a b with
  | none =>
    rw [hpr] at hmatch; rcases hmatch with ⟨rfl, hm'⟩
    exact hQ 2#32 regs1 pbN m' hgeom1 hwfN
      (by rw [hlive1Eq] at hm'; unfold PsetBuf.mem; dsimp only [pbN]; sep_ac hm') (Or.inl rfl)
  | some opt =>
    cases opt with
    | none =>
      rw [hpr] at hmatch; rcases hmatch with ⟨rfl, hm'⟩
      refine hQ 0#32 regs1 pbN m' hgeom1 hwfN
        (by rw [hlive1Eq] at hm'; unfold PsetBuf.mem; dsimp only [pbN]; sep_ac hm')
        (Or.inr (Or.inl ⟨rfl, (hmem1 a b).mp (lkPsetInsProbe_some_none_mem hpr), fun x y => by
          unfold PsetBuf.Has; dsimp only [pbN]; simp only [he1, ne_eq, not_false_eq_true, true_and]
          exact hmem1 x y⟩))
    | some dst =>
      rw [hpr] at hmatch; rcases hmatch with ⟨rfl, hdstLt, hdst0, hm'⟩
      let pb' : PsetBuf psRaw psCap :=
        ⟨entries1, cap1, pb.len + 1#64, es1.set dst.toNat (a, b, 1#64), allocCap1⟩
      have hdstB : dst.toNat < es1.length := by omega
      rw [getD_eq_getElem hdstB] at hdst0
      have hl1 : (pb.len + 1#64).toNat = pb.len.toNat + 1 := bv64_add1_toNat (by omega)
      have hcnt' : lkHmapCountUsed (es1.set dst.toNat (a, b, 1#64)) ≤ (pb.len + 1#64).toNat := by
        rw [lkHmapCountUsed_set_zero hdstB hdst0, hl1]; omega
      refine hQ 1#32 regs1 pb' m' hgeom1 ⟨hwf.1, hwf.2.1, ⟨fun h => absurd h he1,
          fun h => absurd h hc1⟩, by change (pb.len + 1#64).toNat ≤ cap1.toNat; rw [hl1]; omega,
          hcapLt1, fun _ => ⟨hnePS, hneStk, h0, by dsimp [pb']; simp [hes1], hcnt', hle1, hfit1⟩⟩
        (by rw [hlive1Eq] at hm'; unfold PsetBuf.mem; dsimp only [pb']; sep_ac hm')
        (Or.inr (Or.inr ⟨rfl, fun x y => ?_⟩))
      unfold PsetBuf.Has; dsimp only [pb']; simp only [he1, ne_eq, not_false_eq_true, true_and]
      constructor
      · rintro ⟨e, he, hst, rfl, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he; rw [List.length_set] at hj
        by_cases hji : j = dst.toNat
        · subst hji; rw [List.getElem_set_self] at *; exact Or.inl ⟨rfl, rfl⟩
        · rw [List.getElem_set_ne (Ne.symm hji)] at hst ⊢
          exact Or.inr ((hmem1 _ _).mp ⟨es1[j]'hj, List.getElem_mem hj, hst, rfl, rfl⟩)
      · rintro (⟨rfl, rfl⟩ | hhas)
        · have h := List.getElem_mem (l := es1.set dst.toNat (x, y, 1#64)) (n := dst.toNat)
            (by simp [hdstB])
          rw [List.getElem_set_self] at h; exact ⟨(x, y, 1#64), h, rfl, rfl, rfl⟩
        · obtain ⟨e, he, hst, h1, h2⟩ := (hmem1 x y).mpr hhas
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have hji : j ≠ dst.toNat := fun heq => by subst heq; rw [hdst0] at hst; cases hst
          have h := List.getElem_mem (l := es1.set dst.toNat (a, b, 1#64)) (n := j) (by simp [hj])
          rw [List.getElem_set_ne (Ne.symm hji)] at h; exact ⟨es1[j]'hj, h, hst, h1, h2⟩
def LkDagWorkInv {psRaw : BitVec 64} {psCap : Nat} (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec
  64 → Int → Prop) (mR : Mem 64) (pred : LkExpr → Nat → Bool) (rank : LkExpr → Nat) (target : Bool)
  (pb : PsetBuf psRaw psCap) (st : PairWork) : Prop := if target = false then ∀ x ∈ st, pred x.2.2
  x.2.1.toNat = false else ∃ x ∈ st, pred x.2.2 x.2.1.toNat = true ∧ ∀ p w e', pb.Has p w → EMem
  NatAt IntAt mR e' p → pred e' w.toNat = true → rank x.2.2 < rank e'
section DagWork
variable {psRaw : BitVec 64} {psCap : Nat} {NatAt : BitVec 64 → Nat → Prop}
  {IntAt : BitVec 64 → Int → Prop} {mR : Mem 64} {pred : LkExpr → Nat → Bool}
  {rank : LkExpr → Nat} {target : Bool} {pb pb' : PsetBuf psRaw psCap}
theorem lkDagWorkInv_init {ep w : BitVec 64} {e0 : LkExpr} :
    LkDagWorkInv NatAt IntAt mR pred rank (pred e0 w.toNat)
      (⟨0#64, 0#64, 0#64, [], 0⟩ : PsetBuf psRaw psCap) [(ep, w, e0)] := by
  unfold LkDagWorkInv; cases h : pred e0 w.toNat
  · simp [h]
  · simp only [Bool.true_eq_false, ↓reduceIte]
    exact ⟨(ep, w, e0), by simp, h, fun _ _ _ hhas => absurd rfl hhas.1⟩
theorem lkDagWorkInv_nil_false (h : LkDagWorkInv NatAt IntAt mR pred rank target pb []) :
    target = false := by unfold LkDagWorkInv at h; cases target <;> simp at h ⊢
theorem lkDagWorkInv_true_of_mem {st : PairWork} {x : BitVec 64 × BitVec 64 × LkExpr}
    (hinv : LkDagWorkInv NatAt IntAt mR pred rank target pb st) (hmem : x ∈ st)
    (ht : pred x.2.2 x.2.1.toNat = true) : target = true := by
  cases target
  · unfold LkDagWorkInv at hinv; simp only [↓reduceIte] at hinv; have := hinv x hmem; simp_all
  · rfl
theorem lkDagWorkInv_skip_false {stInit : PairWork} {cp w : BitVec 64} {cur : LkExpr}
    (hinv : LkDagWorkInv NatAt IntAt mR pred rank target pb (stInit ++ [(cp, w, cur)]))
    (hf : pred cur w.toNat = false) : LkDagWorkInv NatAt IntAt mR pred rank target pb stInit := by
  unfold LkDagWorkInv at hinv ⊢; cases target
  · simp only [↓reduceIte] at hinv ⊢; exact fun x hx => hinv x (List.mem_append_left _ hx)
  · simp only [Bool.true_eq_false, ↓reduceIte] at hinv ⊢
    rcases hinv with ⟨x, hx, hxt, hmin⟩; rcases List.mem_append.mp hx with hL | hR
    · exact ⟨x, hL, hxt, hmin⟩
    · simp at hR; subst hR; simp_all
theorem lkDagWorkInv_skip_cached {stInit : PairWork} {cp w : BitVec 64} {cur : LkExpr} (hinv :
  LkDagWorkInv NatAt IntAt mR pred rank target pb (stInit ++ [(cp, w, cur)])) (hcur : EMem NatAt
  IntAt mR cur cp) (hhas : pb.Has cp w) (heqv : ∀ x y, pb'.Has x y ↔ pb.Has x y) :
    LkDagWorkInv NatAt IntAt mR pred rank target pb' stInit := by
  unfold LkDagWorkInv at hinv ⊢; cases target
  · simp only [↓reduceIte] at hinv ⊢; exact fun x hx => hinv x (List.mem_append_left _ hx)
  · simp only [Bool.true_eq_false, ↓reduceIte] at hinv ⊢
    rcases hinv with ⟨x, hx, hxt, hmin⟩; rcases List.mem_append.mp hx with hL | hR
    · exact ⟨x, hL, hxt, fun p w' e' hp => hmin p w' e' ((heqv p w').mp hp)⟩
    · simp at hR; subst hR; dsimp only at hxt hmin; have := hmin cp w cur hhas hcur hxt; omega
theorem lkDagWorkInv_expand {stInit children : PairWork} {cp w : BitVec 64} {cur : LkExpr} (hdet :
  LkExprMemDet NatAt IntAt mR) (hinv : LkDagWorkInv NatAt IntAt mR pred rank target pb (stInit ++
  [(cp, w, cur)])) (hcur : EMem NatAt IntAt mR cur cp) (hchEq : pred cur w.toNat = children.any (fun
  c => pred c.2.2 c.2.1.toNat)) (hchRk : ∀ c ∈ children, rank c.2.2 < rank cur) (hpb : ∀ p v,
  pb'.Has p v → (p = cp ∧ v = w) ∨ pb.Has p v) :
    LkDagWorkInv NatAt IntAt mR pred rank target pb' (stInit ++ children) := by
  unfold LkDagWorkInv at hinv ⊢; cases target
  · simp only [↓reduceIte] at hinv ⊢; intro x hx
    rcases List.mem_append.mp hx with hL | hR
    · exact hinv x (List.mem_append_left _ hL)
    · have hf := hinv (cp, w, cur) (by simp); dsimp only at hf; rw [hchEq] at hf
      cases hc : pred x.2.2 x.2.1.toNat
      · rfl
      · rw [List.any_eq_true.mpr ⟨x, hR, hc⟩] at hf; exact Bool.noConfusion hf
  · simp only [Bool.true_eq_false, ↓reduceIte] at hinv ⊢; rcases hinv with ⟨x, hx, hxt, hmin⟩
    let Goal := ∃ y ∈ stInit ++ children, pred y.2.2 y.2.1.toNat = true ∧ ∀ p v e', pb'.Has p v →
      EMem NatAt IntAt mR e' p → pred e' v.toNat = true → rank y.2.2 < rank e'
    have mkX : x ∈ stInit → (∀ e', EMem NatAt IntAt mR e' cp → pred e' w.toNat = true →
        rank x.2.2 < rank e') → Goal := fun hL hG =>
      ⟨x, List.mem_append_left _ hL, hxt, fun p v e' hp he' heT =>
        (hpb p v hp).elim (fun ⟨rfl, rfl⟩ => hG e' he' heT) (fun hold => hmin p v e' hold he' heT)⟩
    by_cases hcurT : pred cur w.toNat = true
    · rw [hcurT] at hchEq; obtain ⟨c, hcMem, hcT⟩ := List.any_eq_true.mp hchEq.symm
      have hcRk := hchRk c hcMem
      have mkC : rank c.2.2 ≤ rank x.2.2 → Goal := fun hle =>
        ⟨c, List.mem_append_right _ hcMem, hcT, fun p v e' hp he' heT => by
          rcases hpb p v hp with ⟨rfl, rfl⟩ | hold
          · rw [hdet p e' cur he' hcur]; exact hcRk
          · have := hmin p v e' hold he' heT; omega⟩
      rcases List.mem_append.mp hx with hL | hR
      · by_cases hcmp : rank x.2.2 ≤ rank c.2.2
        · exact mkX hL fun e' he' _ => by rw [hdet cp e' cur he' hcur]; omega
        · exact mkC (by omega)
      · simp at hR; subst hR; dsimp only at *; exact mkC (by omega)
    · have hcurF : pred cur w.toNat = false := Bool.eq_false_iff.mpr hcurT
      rcases List.mem_append.mp hx with hL | hR
      · exact mkX hL fun e' he' heT => by rw [hdet cp e' cur he' hcur, hcurF] at heT; cases heT
      · simp at hR; subst hR; dsimp only at hxt; rw [hcurF] at hxt; cases hxt
end DagWork
section PairBuf
variable {α : Type} {stk top : BitVec 64} {rawCap : Nat}
  {st : List (BitVec 64 × BitVec 64 × α)} {tail : List UInt8} {G : Mem 64 → Prop} {m : Mem 64}
theorem lkPairBuf_eq (stk pa pb : BitVec 64) (x : α) (st : List (BitVec 64 × BitVec 64 × α)) (tl :
  List UInt8) (hfit : 16 * (st.length + 1) + tl.length ≤ 2 ^ 64) : bytes stk (pairBs (st ++ [(pa,
  pb, x)]) tl) = (bytes stk (bytes64 (lkPairWords st)) ⋆ cell64 (stk + bv64 (16 * st.length)) pa ⋆
  cell64 (stk + bv64 (16 * st.length + 8)) pb ⋆
      bytes (stk + bv64 (16 * (st.length + 1))) tl) := by
  have h1 : (bytes64 (lkPairWords st)).length = 16 * st.length := by
    rw [bytes64_length, lkPairWords_length]; omega
  rw [show pairBs (st ++ [(pa, pb, x)]) tl = bytes64 (lkPairWords st) ++
      (Int.toBytes 8 pa.toInt ++ (Int.toBytes 8 pb.toInt ++ tl)) by
    unfold pairBs; rw [lkPairWords_append, bytes64_append]; simp [lkPairWords, bytes64,
      List.append_assoc]]
  rw [bytes_append_split stk _ _ (16 * st.length) h1 (by simp [Int.toBytes_length, h1]; omega),
    bytes_append_split _ _ _ 8 (Int.toBytes_length 8 _) (by simp [Int.toBytes_length]; omega),
    bytes_append_split _ _ _ 8 (Int.toBytes_length 8 _) (by simp [Int.toBytes_length]; omega)]
  simp only [FC.cell64_eq_bytes, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 16 * st.length + 8 + 8 = 16 * (st.length + 1) by omega]; ac_rfl
theorem lkPairBufPushPrep (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 60) (htail16 :
  16 ≤ tail.length) (htotLen : 16 * st.length + tail.length = rawCap) (hfit : stk.toNat + rawCap < 2
  ^ 64) (hm : (bytes stk (pairBs st tail) ⋆ G) m) : ∃ v0 v1 : BitVec 64, stk + ((top <<< (1 : BitVec
  64)) * (8 : BitVec 64)) = stk + bv64 (16 * st.length) ∧ stk + (((top <<< (1 : BitVec 64)) + 1#64)
  * (8 : BitVec 64)) = stk + bv64 (16 * st.length + 8) ∧ (cell64 (stk + bv64 (16 * st.length)) v0 ⋆
  (cell64 (stk + bv64 (16 * st.length + 8)) v1 ⋆ (bytes stk (bytes64 (lkPairWords st)) ⋆
          bytes (stk + bv64 (16 * (st.length + 1))) (tail.drop 16) ⋆ G))) m := by
  have hpwLen : (lkPairWords st).length = 2 * st.length := lkPairWords_length st
  obtain ⟨v0, hsp0⟩ := bytes_u64_push_split (stk := stk) (xs := lkPairWords st) (tail := tail)
    (F := G) (by omega) (by rw [hpwLen]; omega) hm
  rw [show 8 * (lkPairWords st).length = 16 * st.length by rw [hpwLen]; omega,
    show 8 * ((lkPairWords st).length + 1) = 16 * st.length + 8 by rw [hpwLen]; omega] at hsp0
  have htail8' : 8 ≤ (tail.drop 8).length := by rw [List.length_drop]; omega
  rw [bytes_prefix (stk + bv64 (16 * st.length + 8)) (tail.drop 8) 8 htail8'
    (by rw [List.length_drop]; omega), List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 16 * st.length + 8 + 8 = 16 * (st.length + 1) by omega] at hsp0
  obtain ⟨v1, hsp2⟩ := sep_ex_l.mp (sep_mono (P' := fun m' => ∃ v : BitVec 64, cell64 (stk + bv64
    (16 * st.length + 8)) v m') (fun _ h => bytes8_to_cell64 (List.length_take_of_le htail8') h)
    (by sep_ac hsp0 : (bytes (stk + bv64 (16 * st.length + 8)) ((tail.drop 8).take 8) ⋆ (cell64 (stk
    + bv64 (16 * st.length)) v0 ⋆ bytes stk (bytes64 (lkPairWords st)) ⋆ bytes (stk + bv64 (16 *
    (st.length + 1))) (tail.drop 16) ⋆ G)) m))
  exact ⟨v0, v1, by rw [lkPairAddr0 stk top htopLt, hstlen],
    by rw [lkPairAddr1 stk top htopLt, hstlen], by sep_ac hsp2⟩
theorem lkPairBufPush1Step {pa : BitVec 64} {pbArg : Arg Val i64} {x : α} {Γ : Env} {rs : List Ty}
  {Q : Post rs} {X : XPost} (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 60) (htail16
  : 16 ≤ tail.length) (htotLen : 16 * st.length + tail.length = rawCap) (hfit : stk.toNat + rawCap <
  2 ^ 64) (hm : (bytes stk (pairBs st tail) ⋆ G) m) {k : Tup Val [i64] → Expr Val Cont rs} (hk : ∀
  m', (bytes stk (pairBs (st ++ [(pa, pbArg.val, x)]) (tail.drop 16)) ⋆ G) m' → wp Γ Q X (k (top +
  1#64, ())) m') : wp Γ Q X (.let_ (op2 (.shl i64) (Arg.var top) (Arg.imm 1)) fun p1 => .let_ (op2
  (.mul i64) (Arg.var p1.fst) (Arg.imm 8)) fun p2 => .let_ (op2 (.add i64) (Arg.var stk) (Arg.var
  p2.fst)) fun p3 => .store (t := i64) (Arg.var pa) (Arg.var p3.fst) (.let_ (op2 (.shl i64) (Arg.var
  top) (Arg.imm 1)) fun p4 => .let_ (op2 (.add i64) (Arg.var p4.fst) (Arg.imm 1)) fun p5 => .let_
  (op2 (.mul i64) (Arg.var p5.fst) (Arg.imm 8)) fun p6 => .let_ (op2 (.add i64) (Arg.var stk)
  (Arg.var p6.fst)) fun p7 => .store (t := i64) pbArg (Arg.var p7.fst)
          (.let_ (op2 (.add i64) (Arg.var top) (Arg.imm 1)) k))) m := by
  obtain ⟨v0, v1, haddr0, haddr1, hsp⟩ := lkPairBufPushPrep hstlen htopLt htail16 htotLen hfit hm
  wp_op; wp_op; wp_op; refine store_cell64_step _ pa hsp haddr0 fun m1 hm1 => ?_
  wp_op; wp_op; wp_op; wp_op
  refine store_cell64_step _ pbArg.val (sep_swap12 hm1) haddr1 fun m2 hm2 => ?_
  wp_op; exact hk m2 (by rw [lkPairBuf_eq stk pa pbArg.val x st (tail.drop 16)
    (by rw [List.length_drop]; omega)]; sep_ac hm2)
theorem lkPairBufPush1StepAdd {pa pb : BitVec 64} {x : α} {Γ : Env} {rs : List Ty} {Q : Post rs} {X
  : XPost} (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 60) (htail16 : 16 ≤
  tail.length) (htotLen : 16 * st.length + tail.length = rawCap) (hfit : stk.toNat + rawCap < 2 ^
  64) (hm : (bytes stk (pairBs st tail) ⋆ G) m) {k : Tup Val [i64] → Expr Val Cont rs} (hk : ∀ m',
  (bytes stk (pairBs (st ++ [(pa, pb + 1#64, x)]) (tail.drop 16)) ⋆ G) m' → wp Γ Q X (k (top + 1#64,
  ())) m') : wp Γ Q X (.let_ (op2 (.shl i64) (Arg.var top) (Arg.imm 1)) fun p1 => .let_ (op2 (.mul
  i64) (Arg.var p1.fst) (Arg.imm 8)) fun p2 => .let_ (op2 (.add i64) (Arg.var stk) (Arg.var p2.fst))
  fun p3 => .store (t := i64) (Arg.var pa) (Arg.var p3.fst) (.let_ (op2 (.add i64) (Arg.var pb)
  (Arg.imm 1)) fun p4 => .let_ (op2 (.shl i64) (Arg.var top) (Arg.imm 1)) fun p5 => .let_ (op2 (.add
  i64) (Arg.var p5.fst) (Arg.imm 1)) fun p6 => .let_ (op2 (.mul i64) (Arg.var p6.fst) (Arg.imm 8))
  fun p7 => .let_ (op2 (.add i64) (Arg.var stk) (Arg.var p7.fst)) fun p8 => .store (t := i64)
  (Arg.var p4.fst) (Arg.var p8.fst)
          (.let_ (op2 (.add i64) (Arg.var top) (Arg.imm 1)) k))) m := by
  obtain ⟨v0, v1, haddr0, haddr1, hsp⟩ := lkPairBufPushPrep hstlen htopLt htail16 htotLen hfit hm
  wp_op; wp_op; wp_op; refine store_cell64_step _ pa hsp haddr0 fun m1 hm1 => ?_
  wp_op; wp_op; wp_op; wp_op; wp_op
  refine store_cell64_step _ (pb + 1#64) (sep_swap12 hm1) haddr1 fun m2 hm2 => ?_
  wp_op; exact hk m2 (by rw [lkPairBuf_eq stk pa (pb + 1#64) x st (tail.drop 16)
    (by rw [List.length_drop]; omega)]; sep_ac hm2)
end PairBuf
theorem lkPsetBuf_oom_cleanup {Γ : Env} (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hPsetDest :
  Γ.Has "lk_pset_destroy" lkPsetDestroySpec) {rt psRaw : BitVec 64} {regs0 regs1 : List RegionEntry}
  {live0 : AllocMap} {psCap : Nat} {F : Mem 64 → Prop} {mR m3 : Mem 64} {Q : Post [i32]} {X : XPost}
  (hgeom1 : SRG regs0 regs1) (hps0 : psRaw ≠ 0#64) (hlivePS : live0 psRaw = none) (hps24 : 24 ≤
  psCap) (hpsLt : psCap ≤ 2 ^ 64) (hm3 : (MHI rt regs1 (amIns live0 psRaw psCap) ⋆ (lkPsetHdrMem
  psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆ F ⋆ Eq mR)) m3) (hOom : ∀ regs' m',
  SRG regs0 regs' → (MHI rt regs' live0 ⋆ F ⋆ Eq mR) m' → Q (2#32, ()) m') : wp Γ Q X (.call (as :=
  [i64, i64]) (bs := []) "lk_pset_destroy" (Arg.var rt, Arg.var psRaw, ()) fun _ => .call (as :=
  [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var psRaw, ())
        fun _ => .ret (Arg.imm 2, ())) m3 := by
  call_spec hPsetDest; dsimp only [lkPsetDestroySpec]
  refine ⟨regs1, amIns live0 psRaw psCap, 0#64, 0#64, 0#64,
    region (psRaw + 24#64) (psCap - 24) ⋆ F ⋆ Eq mR, ?_⟩; simp only [↓reduceIte]
  refine ⟨by sep_ac hm3, fun m4 hm4 => ?_⟩; call_spec hFree
  exact lkPsetHdr_free_step hps0 hlivePS hps24 hpsLt (by sep_ac hm4)
    fun regs3 m5 hgeom3 hm5 => hOom regs3 m5 (SameRegionsGeom.trans hgeom1 hgeom3) hm5
theorem lkPsetBuf_stk_init_prep {rt psRaw raw : BitVec 64} {regs2 : List RegionEntry} {live0 :
  AllocMap} {psCap stkCap0 : Nat} {F : Mem 64 → Prop} {mR m3 : Mem 64} (hps24 : 24 ≤ psCap) (hpsLt :
  psCap ≤ 2 ^ 64) (hstk16 : 16 ≤ stkCap0) (hstkFit : raw.toNat + stkCap0 < 2 ^ 64) (hliveStk1 :
  (amIns live0 psRaw psCap) raw = none) (hm3 : (MHI rt regs2 ((amIns live0 psRaw psCap).insert raw
  stkCap0) ⋆ region raw stkCap0 ⋆ (lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap
  - 24) ⋆ F ⋆ Eq mR)) m3) :
    let pb0 : PsetBuf psRaw psCap := ⟨0#64, 0#64, 0#64, [], 0⟩
    raw ≠ psRaw ∧ live0 raw = none ∧ pb0.Wf live0 raw ∧
    ∃ (bs0 : List UInt8) (v0 v1 : BitVec 64), bs0.length = stkCap0 ∧ (cell64 (raw + bv64 0) v0 ⋆
      (cell64 (raw + bv64 8) v1 ⋆ bytes raw (bytes64 (lkPairWords ([] : PairWork))) ⋆ bytes (raw +
      bv64 16) (bs0.drop 16) ⋆ (MHI rt regs2 (pLive live0 psRaw psCap raw stkCap0 pb0) ⋆
         pb0.mem ⋆ F ⋆ Eq mR))) m3 := by
  let pb0 : PsetBuf psRaw psCap := ⟨0#64, 0#64, 0#64, [], 0⟩
  have hnePS : raw ≠ psRaw := fun h => by subst h; simp [AllocMap.insert] at hliveStk1
  have hwf : pb0.Wf live0 raw := ⟨hps24, hpsLt, ⟨fun _ => rfl, fun _ => rfl⟩,
    (by dsimp [pb0]; decide), (by dsimp [pb0]; decide), fun h => absurd rfl h⟩
  obtain ⟨bs0, hbs0Len, hm3r⟩ := region_sep_unpack (sep_rot2 hm3)
  have hm3' : (bytes raw (pairBs ([] : PairWork) bs0) ⋆
      (MHI rt regs2 (pLive live0 psRaw psCap raw stkCap0 pb0) ⋆ pb0.mem ⋆ F ⋆ Eq mR)) m3 := by
    unfold pairBs pLive PsetBuf.mem lkSlot24BufFoot
    simp only [pb0, ↓reduceIte, lkPairWords, bytes64, List.flatMap_nil, List.nil_append, sep_emp]
    sep_ac hm3r
  obtain ⟨v0, v1, _, _, hsp0⟩ := lkPairBufPushPrep (st := ([] : PairWork)) (top := 0#64)
    rfl (by decide) (by omega) (by simp [hbs0Len]) hstkFit hm3'
  exact ⟨hnePS, by simpa [AllocMap.insert, hnePS] using hliveStk1, hwf, bs0, v0, v1, hbs0Len,
    by sep_ac hsp0⟩
theorem lkPsetBuf_pop_step {rt psRaw cap stk top : BitVec 64} {regs0 regs : List RegionEntry} {live0
  : AllocMap} {psCap stkCap : Nat} {pb : PsetBuf psRaw psCap} {st : PairWork} {tail : List UInt8} {F
  : Mem 64 → Prop} {mR mL : Mem 64} (htopZ : top ≠ 0#64) (hwf : PsetStkWf regs0 regs live0 psRaw cap
  stk top psCap stkCap pb st tail) (hmL : psetStkMem rt psRaw stk regs live0 psCap stkCap pb (pairBs
  st tail) F mR mL) : ∃ (stInit : PairWork) (curP w : BitVec 64) (cur : LkExpr), st = stInit ++
  [(curP, w, cur)] ∧ (top - 1#64).toNat = stInit.length ∧ stk + (((top - 1#64) <<< (1 : BitVec 64))
  * (8 : BitVec 64)) = stk + bv64 (16 * stInit.length) ∧ stk + ((((top - 1#64) <<< (1 : BitVec 64))
  + 1#64) * (8 : BitVec 64)) = stk + bv64 (16 * stInit.length + 8) ∧ PsetStkWf regs0 regs live0
  psRaw cap stk (top - 1#64) psCap stkCap pb stInit (Int.toBytes 8 curP.toInt ++ Int.toBytes 8
  w.toInt ++ tail) ∧ (cell64 (stk + bv64 (16 * stInit.length)) curP ⋆ (cell64 (stk + bv64 (16 *
  stInit.length + 8)) w ⋆ bytes stk (bytes64 (lkPairWords stInit)) ⋆ bytes (stk + bv64 (16 *
  (stInit.length + 1))) tail ⋆ (MHI rt regs (pLive live0 psRaw psCap stk stkCap pb) ⋆ pb.mem ⋆ F ⋆
  Eq mR))) mL ∧ psetStkMem rt psRaw stk regs live0 psCap stkCap pb
        (pairBs stInit (Int.toBytes 8 curP.toInt ++ Int.toBytes 8 w.toInt ++ tail)) F mR mL := by
  have htopPos : 0 < top.toNat := Nat.pos_of_ne_zero fun h => htopZ (BitVec.eq_of_toNat_eq h)
  have hstlen := hwf.stLen; have htotLen := hwf.totLen; have htopLe := hwf.topLe
  have hcapLe := hwf.capLe; have hfit := hwf.stkFit; obtain ⟨stInit, ⟨curP, w, cur⟩, rfl⟩ :=
    list_exists_snoc (show st ≠ [] from fun h => by subst h; simp at hstlen; omega)
  simp only [List.length_append, List.length_singleton] at hstlen htotLen
  have hsub : (top - 1#64).toNat = stInit.length := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  have hboth := hmL; rw [lkPairBuf_eq stk curP w cur stInit tail (by omega)] at hboth
  have hm_end : psetStkMem rt psRaw stk regs live0 psCap stkCap pb
      (pairBs stInit (Int.toBytes 8 curP.toInt ++ Int.toBytes 8 w.toInt ++ tail)) F mR mL := by
    unfold pairBs at hmL ⊢; rw [lkPairWords_append, bytes64_append] at hmL
    simpa [lkPairWords, bytes64, List.append_assoc] using hmL
  exact ⟨stInit, curP, w, cur, rfl, hsub,
    by rw [lkPairAddr0 stk (top - 1#64) (by rw [hsub]; omega), hsub],
    by rw [lkPairAddr1 stk (top - 1#64) (by rw [hsub]; omega), hsub],
    ⟨hwf.geom, hwf.stk0, hwf.nePS, hwf.liveStk, hwf.pbWf, hsub.symm, by rw [hsub]; omega,
      hwf.capPos, hcapLe, hwf.stkCapLe, by simp [Int.toBytes_length]; omega, hfit⟩,
    by sep_ac hboth, hm_end⟩
theorem lkPsetPairRealloc {Γ : Env} (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) {rt
  psRaw cap stk top : BitVec 64} {k : Nat} {oomArg : Arg Val i32} {regs0 regs1 : List RegionEntry}
  {live0 : AllocMap} {psCap stkCap : Nat} {pb1 : PsetBuf psRaw psCap} {stInit : PairWork} {tail1 :
  List UInt8} {F : Mem 64 → Prop} {mR m1 : Mem 64} {Q : Post [i32]} {X : XPost} {B : Cont [i64, i64,
  i64, i32, i32]} {Jre : Cont [i64, i64, i32]} (hk : k ≤ 4) (hoom0 : oomArg.val = 0#32) (hwf :
  PsetStkWf regs0 regs1 live0 psRaw cap stk top psCap stkCap pb1 stInit tail1) (hm1 : psetStkMem rt
  psRaw stk regs1 live0 psCap stkCap pb1 (pairBs stInit tail1) F mR m1) (hOom : ∀ m', psetStkMem rt
  psRaw stk regs1 live0 psCap stkCap pb1 (pairBs stInit tail1) F mR m' → B (cap, stk, top, 0#32,
  1#32, ()) m') (hOk : ∀ cap' stk' regs2 stkCap' tail' m2, PsetStkWf regs0 regs2 live0 psRaw cap'
  stk' top psCap stkCap' pb1 stInit tail' → top.toNat + k ≤ cap'.toNat → psetStkMem rt psRaw stk'
  regs2 live0 psCap stkCap' pb1 (pairBs stInit tail') F mR m2 → Jre (cap', stk', 0#32, ()) m2) :
    wp Γ Q X (.let_ (op2 (.add i64) (Arg.var top) (Arg.imm (bv64 k))) fun p1 =>
      .let_ (op2 (.cmp .ugt i64) (Arg.var p1.fst) (Arg.var cap)) fun p2 => .jnz (Arg.var p2.fst)
        (.let_ (op2 (.shl i64) (Arg.var cap) (Arg.imm 1)) fun p3 => .let_ (op2 (.add i64)
          (Arg.var p3.fst) (Arg.imm (bv64 k))) fun p4 => .let_ (op2 (.cmp .ule i64)
          (Arg.var p4.fst) (Arg.var cap)) fun p5 => .jnz (Arg.var p5.fst)
          (.jump B (Arg.var cap, Arg.var stk, Arg.var top, Arg.imm 0, Arg.imm 1, ()))
          (.let_ (op2 (.cmp .ugt i64) (Arg.var p4.fst) (Arg.imm 0x01000000)) fun p6 =>
            .jnz (Arg.var p6.fst)
              (.jump B (Arg.var cap, Arg.var stk, Arg.var top, Arg.imm 0, Arg.imm 1, ()))
              (.let_ (op2 (.shl i64) (Arg.var p4.fst) (Arg.imm 4)) fun p7 =>
               .call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
                 (Arg.var rt, Arg.var stk, Arg.var p7.fst, ()) fun p8 =>
               .let_ (op2 (.cmp .eq i64) (Arg.var p8.fst) (Arg.imm 0)) fun p9 =>
               .jnz (Arg.var p9.fst) (.jump B (Arg.var cap, Arg.var stk, Arg.var top, Arg.imm 0,
                 Arg.imm 1, ())) (.jump Jre (Arg.var p4.fst, Arg.var p8.fst, Arg.imm 0, ())))))
        (.jump Jre (Arg.var cap, Arg.var stk, oomArg, ()))) m1 := by
  have htopK : (top + bv64 k).toNat = top.toNat + k := by
    have := hwf.topLe; have := hwf.capLe
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  wp_op; wp_op; wp_jnz
  by_cases hgrow : cap.toNat < top.toNat + k
  · have hultT : cap.ult (top + bv64 k) = true := by unfold BitVec.ult; rw [htopK]; simp [hgrow]
    refine ⟨fun _ => ?_, fun hf => absurd (hultT.symm.trans hf) (by decide)⟩
    have hcp := hwf.capPos; have hcl := hwf.capLe; let ncap := (cap <<< (1 : BitVec 64)) + bv64 k
    have hncap : ncap.toNat = 2 * cap.toNat + k := by
      have hsh : (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat := by
        rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_add, hsh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hnewSz : (ncap <<< (4 : BitVec 64)).toNat = 16 * (2 * cap.toNat + k) := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hncap, show (4 : BitVec 64).toNat = 4 from
        rfl, Nat.shiftLeft_eq, Nat.mul_comm _ 16, Nat.mod_eq_of_lt (by omega)]
    have huleF : ncap.ule cap = false := by unfold BitVec.ule; rw [hncap]; simp; omega
    wp_op; wp_op; wp_op; wp_jnz
    refine ⟨fun ht => absurd (ht.symm.trans huleF) (by decide), fun _ => ?_⟩
    wp_op; wp_jnz
    by_cases hbig : 0x01000000 < ncap.toNat
    · refine ⟨fun _ => by rw [wp]; exact hOom m1 hm1,
        fun hf => absurd ((bv64_ult_max_t hbig).symm.trans hf) (by decide)⟩
    · refine ⟨fun ht => absurd (ht.symm.trans (bv64_ult_max_f hbig)) (by decide), fun _ => ?_⟩
      wp_op; call_spec hRealloc; dsimp only [c0MheapReallocSpec]; rw [ite_eq_right hwf.stk0]
      refine ⟨regs1, pLive live0 psRaw psCap stk stkCap pb1, pb1.mem ⋆ F ⋆ Eq mR, stkCap,
        pairBs stInit tail1, psetStkLive_stk_some hwf.pbWf, hwf.bsLen, by sep_ac hm1, ?_⟩
      split
      · rename_i hz; have h0 := congrArg BitVec.toNat hz
        change (ncap <<< (4 : BitVec 64)).toNat = 0 at h0; rw [hnewSz] at h0; omega
      · rintro np m2 (⟨rfl, _, hm2⟩ | ⟨regs2, newCap, bs', hgeom2, hnp0, _, hnewLe, _, _, _,
          hfit', hnoneNp, hbsLen', hpre', hm2⟩)
        · fstep (by sep_ac hm2)
        · obtain ⟨hnePS', hliveNp, hpb1Wf', hliveEq⟩ :=
            psetStkLive_realloc hwf.nePS hwf.liveStk hwf.pbWf hnoneNp
          rw [hliveEq] at hm2
          have hpwLen : 8 * (lkPairWords stInit).length = 16 * stInit.length := by
            rw [lkPairWords_length]; omega
          have hnewLe' : 16 * (2 * cap.toNat + k) ≤ newCap := by
            change (ncap <<< (4 : BitVec 64)).toNat ≤ newCap at hnewLe; rwa [hnewSz] at hnewLe
          have hbsEq : bs' = pairBs stInit (bs'.drop (16 * stInit.length)) := by
            have := hwf.totLen; have := hwf.stLen; have := hwf.topLe
            unfold pairBs; rw [← hpwLen]; exact bytes_u64_realloc_eq hpre' (by omega)
              (by change _ ≤ (ncap <<< (4 : BitVec 64)).toNat; rw [hnewSz]; omega)
          rw [hbsEq] at hm2
          fstep hOk ncap np regs2 newCap (bs'.drop (16 * stInit.length)) m2
            ⟨SameRegionsGeom.trans hwf.geom hgeom2, hnp0, hnePS', hliveNp, hpb1Wf', hwf.stLen,
              by have := hwf.topLe; rw [hncap]; omega, by rw [hncap]; omega, by omega,
              by rw [hncap]; exact hnewLe',
              by rw [List.length_drop, hbsLen']; have := hwf.stLen; have := hwf.topLe; omega,
              hfit'⟩ (by have := hwf.topLe; rw [hncap]; omega) (by sep_ac hm2)
  · have hultF : cap.ult (top + bv64 k) = false := by unfold BitVec.ult; rw [htopK]; simp [hgrow]
    refine ⟨fun ht => absurd (ht.symm.trans hultF) (by decide), fun _ => ?_⟩
    rw [wp]; dsimp only [vals]; rw [hoom0]; exact hOk cap stk regs1 stkCap tail1 m1 hwf (by omega)
      hm1

/-! ## 3. `lk_expr_has_loose_bvar` & `lk_expr_is_arrow` Specs & WP Proofs -/

@[expose] public def lkExprHasLooseBVarSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, ep, idx, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop) (e : LkExpr) (regs : List
      RegionEntry) (live : AllocMap) (F : Mem 64 → Prop) (mR : Mem 64), (MultiHeapInv rt regs live ⋆
      F ⋆ Eq mR) m ∧ LkExprMemDet NatAt IntAt mR ∧ lkExprMemAt NatAt IntAt mR e ep ∧ ∀ (res : BitVec
      32) (regs' : List RegionEntry) (m' : Mem 64), SameRegionsGeom regs regs' → (MultiHeapInv rt
      regs' live ⋆ F ⋆ Eq mR) m' → (res = (if e.hasLooseBVar idx.toNat then 1#32 else 0#32) ∨ res =
      2#32) → Q (res, ()) m'
def lkExprWorkSize : PairWork → Nat
  | [] => 0
  | (_, _, e) :: rest => lkExprSize e + lkExprWorkSize rest
theorem lkExprWorkSize_append (a b : PairWork) :
    lkExprWorkSize (a ++ b) = lkExprWorkSize a + lkExprWorkSize b := by
  induction a <;> simp [lkExprWorkSize, *, Nat.add_assoc]

public theorem lk_expr_has_loose_bvar_wp (Γ : Env) (hMalloc : Γ.Has "c0_mheap_malloc"
  c0MheapMallocSpec) (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) (hFree : Γ.Has
  "c0_mheap_free" c0MheapFreeSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has
  "lk_ctor_get" lkCtorGetSpec) (hRange : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec)
  (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec) (hPsetInit : Γ.Has "lk_pset_init"
  lkPsetInitSpec) (hPsetIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec) (hPsetDest : Γ.Has
  "lk_pset_destroy" lkPsetDestroySpec) : ∀ xs m Q X, lkExprHasLooseBVarSpec xs m Q X → Func.wp Γ
  lk_expr_has_loose_bvar.body xs m Q X :=
  by
  dsimp [lk_expr_has_loose_bvar]
  rintro ⟨rt, ep, idx, ⟨⟩⟩ m0 Q X ⟨NatAt, IntAt, e0, regs0, live0, F, mR, hm0, hdet, he0, hQ0⟩
  unfold Func.wp lk_expr_has_loose_bvar_body
  have hm0R : ((MHI rt regs0 live0 ⋆ F) ⋆ Eq mR) m0 := by sep_ac hm0
  have ⟨hbvrLe0, hbvrEq0⟩ := lkExprMemAt_bvr_le he0
  call_spec hRange; refine lkExprMemAt_looseBVarRange_lift hm0R he0 ?_
  have hr0Nat : (bv64 (lkDataLooseBVarRange e0.data)).toNat = e0.structLooseBVarRange :=
    by rw [hbvrEq0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkExprMaxBvr at hbvrLe0; omega)]
  by_cases hshort0 : e0.structLooseBVarRange ≤ idx.toNat
  · have hule : (bv64 (lkDataLooseBVarRange e0.data)).ule idx = true := by
      unfold BitVec.ule; rw [hr0Nat]; simp [hshort0]
    fstep hQ0 0#32 regs0 m0 (SameRegionsGeom.refl regs0) hm0
      (Or.inl (by rw [lkExpr_hasLooseBVar_false_of_range_le e0 idx.toNat hshort0]; rfl))
  have hule : (bv64 (lkDataLooseBVarRange e0.data)).ule idx = false := by
    unfold BitVec.ule; rw [hr0Nat]; simp [hshort0]
  sym => fsteps_nogrp; ftactic =>
  call_spec hMalloc; dsimp only [c0MheapMallocSpec]
  refine ⟨regs0, live0, F ⋆ Eq mR, by sep_ac hm0, ?_⟩
  rintro psRaw m1 (⟨rfl, _, hm1⟩ | ⟨regs1, psCap, hgeom1, hps0, _, hpsGe, hpsLt, _, _, _,
    hlivePS, hm1⟩)
  · fstep hQ0 2#32 regs0 m1 (SameRegionsGeom.refl regs0) (by sep_ac hm1) (Or.inr rfl)
  have hps24 : 24 ≤ psCap := by simpa using hpsGe
  obtain ⟨eInit, cInit, lInit, hm1p⟩ := lkRegion_to_psetHdr hps24 (by omega) (sep_rot2 hm1)
  sym => fsteps_nogrp; ftactic =>
  call_spec hPsetInit; dsimp only [lkPsetInitSpec]
  refine ⟨eInit, cInit, lInit, region (psRaw + 24#64) (psCap - 24) ⋆
    MHI rt regs1 (amIns live0 psRaw psCap) ⋆ F ⋆ Eq mR, by sep_ac hm1p, fun m2 hm2 => ?_⟩
  sym => fsteps_nogrp; ftactic =>
  call_spec hMalloc; dsimp only [c0MheapMallocSpec]
  refine ⟨regs1, amIns live0 psRaw psCap, lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆
    region (psRaw + 24#64) (psCap - 24) ⋆ F ⋆ Eq mR, by sep_ac hm2, ?_⟩
  rintro raw m3 (⟨rfl, _, hm3⟩ | ⟨regs2, stkCap0, hgeom2, hstk0, _, hstkGe, _, _, _, hstkFit,
    hliveStk1, hm3⟩)
  · sym => fsteps_nogrp; ftactic =>
    exact lkPsetBuf_oom_cleanup hFree hPsetDest hgeom1 hps0 hlivePS hps24 (by omega) hm3
      (fun r m' hg hm' => hQ0 2#32 r m' hg hm' (Or.inr rfl))
  have hstk512 : 512 ≤ stkCap0 := by
    simpa [show ((32 : BitVec 64) <<< (4 : BitVec 64)).toNat = 512 by decide] using hstkGe
  obtain ⟨hnePS, hliveStk0, hpb0Wf, bs0, v0, v1, hbs0Len, hsp0a⟩ :=
    lkPsetBuf_stk_init_prep hps24 (by omega) (by omega) hstkFit hliveStk1 hm3
  let pb0 : PsetBuf psRaw psCap := ⟨0#64, 0#64, 0#64, [], 0⟩; clear hm3
  sym => fsteps_nogrp; ftactic =>
  rename_i m5 hm5; have hm5'' : psetStkMem rt psRaw raw regs2 live0 psCap stkCap0 pb0
      (pairBs [(ep, idx, e0)] (bs0.drop 16)) F mR m5 := by
    rw [show [(ep, idx, e0)] = [] ++ [(ep, idx, e0)] from rfl, lkPairBuf_eq raw ep idx e0 []
      (bs0.drop 16) (by simp [List.length_drop]; omega)]; sep_ac hm5
  clear hm0 hm0R hm1 hm1p hm2 hm5 hsp0a
  refine wp_while_record_break (β := PsetBrkSt psRaw psCap) (α := PsetLoopSt psRaw psCap)
    (fun b => (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, ()))
    (PsetBrkInv regs0 live0 psRaw psCap (e0.hasLooseBVar idx.toNat))
    (fun ⟨_, stk, _, _, _, regs, stkCap, pb, bs⟩ =>
      psetStkMemF rt psRaw stk regs live0 psCap stkCap pb bs F mR)
    (fun s => (s.1, s.2.1, s.2.2.1, ())) (fun s => lkExprWorkSize s.2.2.2.2.2.2.1)
    (fun ⟨cap, stk, top, regs, stkCap, pb, st, tail⟩ =>
      PsetStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail ∧
      (∀ x ∈ st, EMem NatAt IntAt mR x.2.2 x.1) ∧ LkDagWorkInv NatAt IntAt mR
        (fun e w => e.hasLooseBVar w) lkExprSize (e0.hasLooseBVar idx.toNat) pb st)
    (fun ⟨_, stk, _, regs, stkCap, pb, st, tail⟩ =>
      psetStkMemF rt psRaw stk regs live0 psCap stkCap pb (pairBs st tail) F mR) emp ?_ ?_ ?_
  · rintro _B b mB hinv hmB; rw [sep_emp] at hmB; dsimp only at hmB; simp only [Blocks.get]
    exact lkPsetBuf_brk_wp hFree hPsetDest hps0 hlivePS hinv hmB hQ0
  · rintro _B _L ⟨cap, stk, top, regs, stkCap, pb, st, tail⟩ mL hBrk ih ⟨hwf, hstMem, hdag⟩ hmL
    rw [sep_emp] at hmL; dsimp only at hmL; simp only [Blocks.get]
    by_cases htopZ : top = 0#64
    · subst htopZ; have hnil : st = [] := List.eq_nil_of_length_eq_zero hwf.stLen; subst hnil
      fstep hBrk (cap, stk, 0#64, 0#32, 0#32, regs, stkCap, pb, pairBs ([] : PairWork) tail) mL
        ⟨hwf.geom, hwf.stk0, hwf.nePS, hwf.liveStk, hwf.bsLen, hwf.pbWf,
          Or.inr (by simp [lkDagWorkInv_nil_false hdag])⟩ (by rw [sep_emp]; exact hmL)
    have hugt : (0#64 : BitVec 64).ult top = true := by
      have hp : 0 < top.toNat := Nat.pos_of_ne_zero fun h => htopZ (BitVec.eq_of_toNat_eq h)
      simp [BitVec.ult, hp]
    obtain ⟨stInit, curP, want, cur, rfl, htopSub, haddr0, haddr1, hwf1, hpop, hmL_norm⟩ :=
      lkPsetBuf_pop_step htopZ hwf hmL
    let tail1 := Int.toBytes 8 curP.toInt ++ Int.toBytes 8 want.toInt ++ tail
    have hcurM : EMem NatAt IntAt mR cur curP := hstMem (curP, want, cur) (by simp)
    have hstInitM : ∀ x ∈ stInit, EMem NatAt IntAt mR x.2.2 x.1 :=
      fun x hx => hstMem x (List.mem_append_left _ hx)
    have hmL_R : ((MHI rt regs (pLive live0 psRaw psCap stk stkCap pb) ⋆
        bytes stk (pairBs stInit tail1) ⋆ pb.mem ⋆ F) ⋆ Eq mR) mL := by sep_ac hmL_norm
    have hmeasDrop : lkExprWorkSize stInit < lkExprWorkSize (stInit ++ [(curP, want, cur)]) := by
      rw [lkExprWorkSize_append]; simp only [lkExprWorkSize]; have := lkExprSize_pos cur; omega
    have mkBrk : ∀ {regs' pb' m'} (found' oom' : BitVec 32), PsetStkWf regs0 regs' live0 psRaw cap
      stk (top - 1#64) psCap stkCap pb' stInit tail1 → (oom' ≠ 0#32 ∨ found' = if e0.hasLooseBVar
      idx.toNat then 1#32 else 0#32) → psetStkMem rt psRaw stk regs' live0 psCap stkCap pb' (pairBs
      stInit tail1) F mR m' → _B (cap, stk, top - 1#64, found', oom', ()) m' :=
      fun {regs' pb' m'} found' oom' hw hres hm' =>
        hBrk (cap, stk, top - 1#64, found', oom', regs', stkCap, pb', pairBs stInit tail1) m'
          ⟨hw.geom, hw.stk0, hw.nePS, hw.liveStk, hw.bsLen, hw.pbWf, hres⟩
          (by rw [sep_emp]; exact hm')
    clear hmL; sym => fsteps_nogrp; ftactic =>
    clear hpop; call_spec hRange; refine lkExprMemAt_looseBVarRange_lift hmL_R hcurM ?_
    have ⟨hbvrLeC, hbvrEqC⟩ := lkExprMemAt_bvr_le hcurM
    have hrCNat : (bv64 (lkDataLooseBVarRange cur.data)).toNat = cur.structLooseBVarRange := by
      rw [hbvrEqC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkExprMaxBvr at hbvrLeC; omega)]
    by_cases hskipR : cur.structLooseBVarRange ≤ want.toNat
    · have huleC : (bv64 (lkDataLooseBVarRange cur.data)).ule want = true := by
        unfold BitVec.ule; rw [hrCNat]; simp [hskipR]
      fstep ih (cap, stk, top - 1#64, regs, stkCap, pb, stInit, tail1) mL hmeasDrop ⟨hwf1, hstInitM,
        lkDagWorkInv_skip_false hdag (lkExpr_hasLooseBVar_false_of_range_le cur want.toNat hskipR)⟩
        (by rw [sep_emp]; exact hmL_norm)
    have huleC : (bv64 (lkDataLooseBVarRange cur.data)).ule want = false := by
      unfold BitVec.ule; rw [hrCNat]; simp [hskipR]
    have hw1 : (want + 1#64).toNat = want.toNat + 1 :=
      bv64_add1_toNat (by unfold lkExprMaxBvr at hbvrLeC; omega)
    sym => fsteps_nogrp; ftactic =>
    call_spec hTag; refine lkExprMemAt_tag_lift hmL_R hcurM ?_
    by_cases htag0 : lkExprTag cur = 0#32
    · cases cur <;> simp [lkExprTag] at htag0
      rename_i bi; dsimp only [lkExprTag]; refine wp_cmp_eq32_true rfl ?_; call_spec hGet
      rcases hcurM with ⟨_, _, hdr, ip, R, _, _, hmB, _, hipSc, hipUnb⟩
      refine lkCtorGet_cell_lift (bv64_add_off0_l curP) (R := LeanObjHdr.bytesRep.atPtr curP hdr ⋆
        cell64 (curP + 16#64) (LkExpr.bvar bi).data ⋆ R) (by sep_ac hmB) hmL_R ?_
      have hand1 : (ip &&& 1#64) ≠ 0#64 := (isTaggedScalar_iff_and1_ne ip).mp hipSc
      by_cases hbiEq : (ip >>> (1 : BitVec 64)) = want
      · have hbiNat : bi = want.toNat := by
          rw [← hipUnb]; change (ip >>> (1 : BitVec 64)).toNat = want.toNat; rw [hbiEq]
        fstep mkBrk 1#32 0#32 hwf1 (Or.inr (by simp [lkDagWorkInv_true_of_mem hdag
          (x := (curP, want, .bvar bi)) (by simp) (by simp [LkExpr.hasLooseBVar, hbiNat])]))
          hmL_norm
      · have hbiNe : bi ≠ want.toNat := fun heq => hbiEq <| BitVec.eq_of_toNat_eq (by
          change (lkUnbox ip).toNat = want.toNat; rw [hipUnb, heq])
        fstep ih (cap, stk, top - 1#64, regs, stkCap, pb, stInit, tail1) mL hmeasDrop ⟨hwf1,
          hstInitM, lkDagWorkInv_skip_false hdag (by simp [LkExpr.hasLooseBVar, hbiNe])⟩
          (by rw [sep_emp]; exact hmL_norm)
    refine wp_cmp_eq32_false htag0 ?_
    refine wp_join_state1 (t := i32) (α := List RegionEntry × PsetBuf psRaw psCap) (fun _ => 0#32)
      (fun ⟨regs1, pb1⟩ m1 =>
        PsetStkWf regs0 regs1 live0 psRaw cap stk (top - 1#64) psCap stkCap pb1 stInit tail1 ∧
        (∀ p v, pb1.Has p v → (p = curP ∧ v = want) ∨ pb.Has p v) ∧
        psetStkMem rt psRaw stk regs1 live0 psCap stkCap pb1 (pairBs stInit tail1) F mR m1)
      (fun _J2 ⟨regs1, pb1⟩ m1 ⟨hwfJ, hpb1Has, hm1⟩ => ?_) (fun J2 hJ2 => ?_)
    · dsimp only [Blocks.get]; refine wp_join_state (ts := [i64, i64, i32])
        (α := BitVec 64 × BitVec 64 × List RegionEntry × Nat × PsetBuf psRaw psCap × List UInt8)
        (fun s => (s.1, s.2.1, 0#32, ()))
        (fun ⟨cap', stk', regs2, stkCap', pb2, tail'⟩ m2 =>
          PsetStkWf regs0 regs2 live0 psRaw cap' stk' (top - 1#64) psCap stkCap' pb2 stInit tail' ∧
          (∀ p v, pb2.Has p v → (p = curP ∧ v = want) ∨ pb.Has p v) ∧
          (top - 1#64).toNat + 3 ≤ cap'.toNat ∧ psetStkMem rt psRaw stk' regs2 live0 psCap stkCap'
            pb2 (pairBs stInit tail') F mR m2) ?_ ?_
      · rintro _Jre ⟨cap', stk', regs2, stkCap', pb2, tail'⟩ m2 ⟨hwf2, hpb2Has, htop3, hm2⟩
        dsimp only [Blocks.get]
        refine wp_join_state1 (t := i64) (α := BitVec 64 × PairWork × List UInt8) (fun s => s.1)
          (fun ⟨top', st', tail''⟩ m3 =>
            lkExprWorkSize st' < lkExprWorkSize (stInit ++ [(curP, want, cur)]) ∧
            PsetStkWf regs0 regs2 live0 psRaw cap' stk' top' psCap stkCap' pb2 st' tail'' ∧
            (∀ x ∈ st', EMem NatAt IntAt mR x.2.2 x.1) ∧
            LkDagWorkInv NatAt IntAt mR (fun e w => e.hasLooseBVar w) lkExprSize
              (e0.hasLooseBVar idx.toNat) pb2 st' ∧ psetStkMem rt psRaw stk' regs2 live0 psCap
              stkCap' pb2 (pairBs st' tail'') F mR m3)
          (fun _Jt ⟨top', st', tail''⟩ m3 ⟨hmeas, hwf3, hmem', hdag', hm3⟩ =>
            ih (cap', stk', top', regs2, stkCap', pb2, st', tail'') m3 hmeas
              ⟨hwf3, hmem', hdag'⟩ (by rw [sep_emp]; exact hm3)) (fun Jt hJt => ?_)
        let G2 := MHI rt regs2 (pLive live0 psRaw psCap stk' stkCap' pb2) ⋆ pb2.mem ⋆ F ⋆ Eq mR
        have hm2G : (bytes stk' (pairBs stInit tail') ⋆ G2) m2 := by dsimp only [G2]; sep_ac hm2
        have htop1 : (top - 1#64 + 1#64).toNat = stInit.length + 1 := by
          have := hwf2.capLe; rw [bv64_add1_toNat (by rw [htopSub]; omega), htopSub]
        have htop2 : (top - 1#64 + 1#64 + 1#64).toNat = stInit.length + 2 := by
          have := hwf2.capLe; rw [bv64_add1_toNat (by rw [htop1]; omega), htop1]
        have htop3' : (top - 1#64 + 1#64 + 1#64 + 1#64).toNat = stInit.length + 3 := by
          have := hwf2.capLe; rw [bv64_add1_toNat (by rw [htop2]; omega), htop2]
        have hLiftR : ∀ {stX : PairWork} {tailX : List UInt8} {mX : Mem 64},
            (bytes stk' (pairBs stX tailX) ⋆ G2) mX → ((MHI rt regs2 (pLive live0
              psRaw psCap stk' stkCap' pb2) ⋆ bytes stk' (pairBs stX tailX) ⋆ pb2.mem ⋆ F) ⋆ Eq mR)
              mX := fun h => by dsimp only [G2] at h; sep_ac h
        have mkPush : ∀ {top' ch tl' m'}, lkExprWorkSize ch < lkExprSize cur → stInit.length +
          ch.length = top'.toNat → top'.toNat ≤ cap'.toNat → 16 * (stInit.length + ch.length) +
          tl'.length = stkCap' → (∀ x ∈ ch, EMem NatAt IntAt mR x.2.2 x.1) → cur.hasLooseBVar
          want.toNat = ch.any (fun c => c.2.2.hasLooseBVar c.2.1.toNat) → (∀ c ∈ ch, lkExprSize
          c.2.2 < lkExprSize cur) → (bytes stk' (pairBs (stInit ++ ch) tl') ⋆ G2) m' → Jt (top', ())
          m' :=
          fun {top' ch tl' m'} hsz hln hle htl hmc heq hrk hm' =>
            hJt (top', stInit ++ ch, tl') m'
              ⟨by rw [lkExprWorkSize_append, lkExprWorkSize_append]; simp [lkExprWorkSize]; omega,
               ⟨hwf2.geom, hwf2.stk0, hwf2.nePS, hwf2.liveStk, hwf2.pbWf,
                by rw [List.length_append]; exact hln, hle, hwf2.capPos, hwf2.capLe, hwf2.stkCapLe,
                by rw [List.length_append]; exact htl, hwf2.stkFit⟩,
               fun x hx => (List.mem_append.mp hx).elim (hstInitM x) (hmc x),
               lkDagWorkInv_expand hdet hdag hcurM heq hrk hpb2Has,
               by dsimp only [G2] at hm'; sep_ac hm'⟩
        have htl48 : 48 ≤ tail'.length := by have := hwf2.totLen; have := hwf2.stkCapLe; omega
        have mkPush1 : ∀ {p1 w1 e1 m'}, EMem NatAt IntAt mR e1 p1 → lkExprSize e1 < lkExprSize cur →
          cur.hasLooseBVar want.toNat = e1.hasLooseBVar w1.toNat → (bytes stk' (pairBs (stInit ++
          [(p1, w1, e1)]) (tail'.drop 16)) ⋆ G2) m' → Jt (top - 1#64 + 1#64, ()) m' := fun {p1 w1 e1
          m'} hm1 hsz heq hm' => mkPush (by simp [lkExprWorkSize]; exact hsz) (by simp [htop1])
          (by rw [htop1]; omega) (by have := hwf2.totLen; simp [List.length_drop]; omega)
          (fun x hx => by simp at hx; subst hx; exact hm1) (by simpa using heq)
          (fun c hc => by simp at hc; subst hc; exact hsz) hm'
        have mkPush2 : ∀ {p1 w1 e1 p2 w2 e2 m'}, EMem NatAt IntAt mR e1 p1 →
            EMem NatAt IntAt mR e2 p2 → lkExprSize e1 + lkExprSize e2 < lkExprSize cur →
            cur.hasLooseBVar want.toNat = (e1.hasLooseBVar w1.toNat || e2.hasLooseBVar w2.toNat) →
            (bytes stk' (pairBs ((stInit ++ [(p1, w1, e1)]) ++ [(p2, w2, e2)])
              ((tail'.drop 16).drop 16)) ⋆ G2) m' → Jt (top - 1#64 + 1#64 + 1#64, ()) m' :=
          fun {p1 w1 e1 p2 w2 e2 m'} h1 h2 hsz heq hm' =>
            mkPush (ch := [(p1, w1, e1), (p2, w2, e2)]) (tl' := (tail'.drop 16).drop 16)
              (by simp [lkExprWorkSize]; exact hsz) (by simp [htop2]) (by rw [htop2]; omega)
              (by have := hwf2.totLen; simp [List.length_drop]; omega)
              (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
              (by simpa using heq) (fun c hc => by
                have := lkExprSize_pos e1; have := lkExprSize_pos e2
                simp at hc; rcases hc with rfl | rfl <;> (dsimp only; omega))
              (by rwa [List.append_assoc] at hm')
        have htLt60 : (top - 1#64).toNat < 2 ^ 60 := by have := hwf2.capLe; omega
        have ht1Lt60 : (top - 1#64 + 1#64).toNat < 2 ^ 60 := by
          have := hwf2.capLe; rw [htop1]; omega
        have htl1 : 16 ≤ (tail'.drop 16).length := by rw [List.length_drop]; omega
        have htot1 : 16 * (stInit ++ [(curP, want, cur)]).length + (tail'.drop 16).length =
            stkCap' := by have := hwf2.totLen; simp [List.length_drop]; omega
        have htot1' : ∀ {a b c}, 16 * (stInit ++ [(a, b, c)]).length + (tail'.drop 16).length =
            stkCap' := fun {_ _ _} => by simpa using htot1
        clear hmL_norm hmL_R hm1 hm2 hBrk ih hJt mkBrk
        cases cur with
        | bvar _ => exact absurd rfl htag0
        | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
          simp [LkExpr.structLooseBVarRange] at hskipR
        | app f a =>
          rcases hcurM with ⟨_, hdr, fp, ap, R, _, _, hmA, hfM, haM⟩
          refine wp_cmp_eq32_true rfl ?_; call_spec hGet
          refine lkCtorGet_cell_lift (bv64_add_off1_l curP) (R := LeanObjHdr.bytesRep.atPtr curP
            hdr ⋆ cell64 (curP + 8#64) fp ⋆ cell64 (curP + 24#64) _ ⋆ R) (by sep_ac hmA)
            (hLiftR hm2G) (lkPairBufPush1Step (x := a) htopSub.symm htLt60 (by omega) hwf2.totLen
              hwf2.stkFit hm2G fun m3 hm3 => ?_)
          call_spec hGet; refine lkCtorGet_cell_lift (bv64_add_off0_l curP) (R :=
            LeanObjHdr.bytesRep.atPtr curP hdr ⋆ cell64 (curP + 16#64) ap ⋆ cell64 (curP + 24#64) _
            ⋆ R) (by sep_ac hmA) (hLiftR hm3) (lkPairBufPush1Step (top := top - 1#64 + 1#64)
              (x := f) (by simp [htop1]) ht1Lt60 htl1 htot1' hwf2.stkFit hm3 fun m4 hm4 =>
              mkPush2 haM hfM (by simp [lkExprSize]; omega)
                (by simp only [LkExpr.hasLooseBVar]; exact Bool.or_comm _ _) hm4)
        | lam nm ty b bi | forallE nm ty b bi =>
          dsimp only [lkExprTag]; rcases hcurM with ⟨_, hdr, np, tp, bp, R, _, _, hmB, _, htM, hbM⟩
          refine wp_cmp_eq32_false (by decide) (wp_pass_i64 fun J1 hJ1 => wp_join_state0 (α := Unit)
            (fun _ m' => m' = m2) (fun _ _ m' _ => ?_) (fun _ hJb => by
              first | exact wp_cmp_eq32_true rfl (hJb () m2 rfl)
                    | exact wp_cmp_eq32_false (by decide) (wp_cmp_eq32_true rfl (hJb () m2 rfl))))
          subst m'; call_spec hGet
          refine lkCtorGet_cell_lift (bv64_add_off2_c curP) (R := LeanObjHdr.bytesRep.atPtr curP
            hdr ⋆ cell64 (curP + 8#64) np ⋆ cell64 (curP + 16#64) tp ⋆ cell64 (curP + 32#64) _ ⋆
            cell (t := i8) (curP + 40#64) bi.toU8 ⋆ R) (by sep_ac hmB) (hLiftR hm2G)
            (lkPairBufPush1StepAdd (pb := want) (x := b) htopSub.symm htLt60 (by omega) hwf2.totLen
              hwf2.stkFit hm2G fun m3 hm3 => ?_)
          call_spec hGet; refine lkCtorGet_cell_lift (bv64_add_off1_l curP) (R :=
            LeanObjHdr.bytesRep.atPtr curP hdr ⋆ cell64 (curP + 8#64) np ⋆ cell64 (curP + 24#64) bp
            ⋆ cell64 (curP + 32#64) _ ⋆ cell (t := i8) (curP + 40#64) bi.toU8 ⋆ R) (by sep_ac hmB)
            (hLiftR hm3) (lkPairBufPush1Step (top := top - 1#64 + 1#64) (x := ty) (by simp [htop1])
              ht1Lt60 htl1 htot1' hwf2.stkFit hm3 fun m4 hm4 => hJ1 _ m4 (mkPush2 hbM htM
                (by simp [lkExprSize]; omega)
                (by simp only [LkExpr.hasLooseBVar, hw1]; exact Bool.or_comm _ _) hm4))
        | letE nm ty val b nd =>
          dsimp only [lkExprTag]
          rcases hcurM with ⟨_, hdr, np, tp, vp, bp, R, _, _, hmL0, _, htM, hvM, hbM⟩
          refine wp_cmp_eq32_false (by decide) (wp_pass_i64 fun J1 hJ1 => wp_dead_join0 fun _ =>
            wp_cmp_eq32_false (by decide) (wp_cmp_eq32_false (by decide)
              (wp_pass_i64 fun J2' hJ2' => wp_cmp_eq32_true rfl ?_)))
          call_spec hGet; refine lkCtorGet_cell_lift (bv64_add_off3_c curP) (R :=
            LeanObjHdr.bytesRep.atPtr curP hdr ⋆ cell64 (curP + 8#64) np ⋆ cell64 (curP + 16#64) tp
            ⋆ cell64 (curP + 24#64) vp ⋆ cell64 (curP + 40#64) _ ⋆ cell (t := i8) (curP + 48#64) _
            ⋆ R) (by sep_ac hmL0) (hLiftR hm2G) (lkPairBufPush1StepAdd (pb := want) (x := b)
              htopSub.symm htLt60 (by omega) hwf2.totLen hwf2.stkFit hm2G fun m3 hm3 => ?_)
          call_spec hGet; refine lkCtorGet_cell_lift (bv64_add_off2_c curP) (R :=
            LeanObjHdr.bytesRep.atPtr curP hdr ⋆ cell64 (curP + 8#64) np ⋆ cell64 (curP + 16#64) tp
            ⋆ cell64 (curP + 32#64) bp ⋆ cell64 (curP + 40#64) _ ⋆ cell (t := i8) (curP + 48#64) _
            ⋆ R) (by sep_ac hmL0) (hLiftR hm3) (lkPairBufPush1Step (top := top - 1#64 + 1#64)
              (x := val) (by simp [htop1]) ht1Lt60 htl1 htot1' hwf2.stkFit hm3 fun m4 hm4 => ?_)
          call_spec hGet; refine lkCtorGet_cell_lift (bv64_add_off1_l curP) (R :=
            LeanObjHdr.bytesRep.atPtr curP hdr ⋆ cell64 (curP + 8#64) np ⋆ cell64 (curP + 24#64) vp
            ⋆ cell64 (curP + 32#64) bp ⋆ cell64 (curP + 40#64) _ ⋆ cell (t := i8) (curP + 48#64) _
            ⋆ R) (by sep_ac hmL0) (hLiftR hm4) (lkPairBufPush1Step (top := top - 1#64 + 1#64 + 1#64)
              (x := ty) (by simp [htop2]) (by have := hwf2.capLe; rw [htop2]; omega)
              (by simp [List.length_drop]; omega)
              (by have := hwf2.totLen; simp [List.length_drop]; omega) hwf2.stkFit hm4 fun m5 hm5 =>
            hJ2' _ m5 (hJ1 _ m5 (mkPush (top' := top - 1#64 + 1#64 + 1#64 + 1#64) (ch := [(bp, want
            + 1#64, b), (vp, want, val), (tp, want, ty)]) (tl' := ((tail'.drop 16).drop 16).drop 16)
            (by simp only [lkExprWorkSize, lkExprSize]; omega) (by rw [htop3']; rfl)
            (by rw [htop3']; omega) (by have := hwf2.totLen; simp [List.length_drop]; omega)
              (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
              (by simp only [LkExpr.hasLooseBVar, List.any_cons, List.any_nil, Bool.or_false, hw1]
                  cases ty.hasLooseBVar want.toNat <;> cases val.hasLooseBVar want.toNat <;>
                  cases b.hasLooseBVar (want.toNat + 1) <;> rfl)
              (fun c hc => by simp at hc; rcases hc with rfl | rfl | rfl <;>
                (simp only [lkExprSize]; omega))
              (by rwa [List.append_assoc, List.append_assoc] at hm5))))
        | mdata md e' =>
          dsimp only [lkExprTag]; rcases hcurM with ⟨_, hdr, mp, ep', R, _, _, hmM, _, heM⟩
          refine wp_cmp_eq32_false (by decide) (wp_pass_i64 fun J1 hJ1 => wp_dead_join0 fun _ =>
            wp_cmp_eq32_false (by decide) (wp_cmp_eq32_false (by decide)
              (wp_pass_i64 fun J2' hJ2' => wp_cmp_eq32_false (by decide)
                (wp_pass_i64 fun J3' hJ3' => wp_cmp_eq32_true rfl ?_))))
          call_spec hGet; refine lkCtorGet_cell_lift (bv64_add_off1_l curP) (R :=
            LeanObjHdr.bytesRep.atPtr curP hdr ⋆ cell64 (curP + 8#64) mp ⋆ cell64 (curP + 24#64) _
            ⋆ R) (by sep_ac hmM) (hLiftR hm2G) (lkPairBufPush1Step (x := e') htopSub.symm htLt60
              (by omega) hwf2.totLen hwf2.stkFit hm2G fun m3 hm3 => hJ3' _ m3 (hJ2' _ m3 (hJ1 _ m3
                (mkPush1 heM (by simp [lkExprSize]) rfl hm3))))
        | proj sn pi e' =>
          dsimp only [lkExprTag]; rcases hcurM with ⟨_, hdr, sp, ip, ep', R, _, _, hmP, _, _, heM⟩
          refine wp_cmp_eq32_false (by decide) (wp_pass_i64 fun J1 hJ1 => wp_dead_join0 fun _ =>
            wp_cmp_eq32_false (by decide) (wp_cmp_eq32_false (by decide) (wp_pass_i64 fun J2' hJ2'
              => wp_cmp_eq32_false (by decide) (wp_pass_i64 fun J3' hJ3' => wp_cmp_eq32_false
              (by decide) (wp_pass_i64 fun J4' hJ4' => wp_cmp_eq32_true rfl ?_)))))
          call_spec hGet; refine lkCtorGet_cell_lift (bv64_add_off2_c curP) (R :=
            LeanObjHdr.bytesRep.atPtr curP hdr ⋆ cell64 (curP + 8#64) sp ⋆ cell64 (curP + 16#64) ip
            ⋆ cell64 (curP + 32#64) _ ⋆ R) (by sep_ac hmP) (hLiftR hm2G) (lkPairBufPush1Step
              (x := e') htopSub.symm htLt60 (by omega) hwf2.totLen hwf2.stkFit hm2G fun m3 hm3 =>
              hJ4' _ m3 (hJ3' _ m3 (hJ2' _ m3 (hJ1 _ m3
                (mkPush1 heM (by simp [lkExprSize]) rfl hm3)))))
      · intro _ hJre; exact lkPsetPairRealloc hRealloc (k := 3) (by decide) rfl hwfJ hm1
          (fun m' hm' => mkBrk 0#32 1#32 hwfJ (Or.inl (by decide)) hm')
          (fun c' s' r2 sc' t' m2 hwf2 h3 hm2 =>
            hJre (c', s', r2, sc', pb1, t') m2 ⟨hwf2, hpb1Has, h3, hm2⟩)
    · call_spec hUnsh; refine lkExprMemAt_isLikelyUnshared_lift hmL_R hcurM fun unsh hunsh => ?_
      rcases hunsh with rfl | rfl
      · refine wp_cmp_eq32_true rfl ?_; call_spec hPsetIns
        refine lkPsetBuf_insert_step hwf1.pbWf (R := bytes stk (pairBs stInit tail1) ⋆ F ⋆ Eq mR)
          (by sep_ac hmL_norm) fun r regs1 pb1 m1 hgeom1 hpb1Wf hm1 hres => ?_
        have hwf01 := hwf1.upd (SameRegionsGeom.trans hwf1.geom hgeom1) hpb1Wf
        rcases hres with rfl | ⟨rfl, hhas, heqv⟩ | ⟨rfl, heqv⟩
        · exact wp_cmp_eq32_true rfl (mkBrk 0#32 1#32 hwf01 (Or.inl (by decide)) (by sep_ac hm1))
        · exact wp_cmp_eq32_false (by decide) (wp_cmp_eq32_true rfl (ih (cap, stk, top - 1#64,
          regs1, stkCap, pb1, stInit, tail1) m1 hmeasDrop ⟨hwf01, hstInitM, lkDagWorkInv_skip_cached
          hdag hcurM hhas heqv⟩ (by rw [sep_emp]; sep_ac hm1)))
        · exact wp_cmp_eq32_false (by decide) (wp_cmp_eq32_false (by decide)
            (hJ2 (regs1, pb1) m1 ⟨hwf01, fun p v h => (heqv p v).mp h, by sep_ac hm1⟩))
      · exact wp_cmp_eq32_false (by decide) (hJ2 (regs, pb) mL
          ⟨hwf1, fun _ _ h => Or.inr h, hmL_norm⟩)
  · intro _ _ _ hL
    exact hL (32#64, raw, 1#64, regs2, stkCap0, pb0, [(ep, idx, e0)], bs0.drop 16) m5
      ⟨⟨SameRegionsGeom.trans hgeom1 hgeom2, hstk0, hnePS, hliveStk0, hpb0Wf, rfl, by decide,
          by decide, by decide, hstk512, by simp [List.length_drop, hbs0Len]; omega, hstkFit⟩,
        fun x hx => by simp at hx; subst hx; exact he0, lkDagWorkInv_init⟩
      (by rw [sep_emp]; exact hm5'')

@[expose] public def lkExprIsArrowSpec : Spec [i64, i64] [i32] :=
  fun (rt, ep, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop) (e : LkExpr) (regs : List
      RegionEntry) (live : AllocMap) (F : Mem 64 → Prop) (mR : Mem 64), (MultiHeapInv rt regs live ⋆
      F ⋆ Eq mR) m ∧ LkExprMemDet NatAt IntAt mR ∧ lkExprMemAt NatAt IntAt mR e ep ∧ ∀ (res : BitVec
      32) (regs' : List RegionEntry) (m' : Mem 64), SameRegionsGeom regs regs' → (MultiHeapInv rt
      regs' live ⋆ F ⋆ Eq mR) m' → (res = (if lkExprIsArrow e then 1#32 else 0#32) ∨ res = 2#32) → Q
      (res, ()) m'

public theorem lk_expr_is_arrow_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has
  "lk_ctor_get" lkCtorGetSpec) (hHasBV : Γ.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec)
  (hHasBVar : Γ.Has "lk_expr_has_loose_bvar" lkExprHasLooseBVarSpec) :
    ∀ xs m Q X, lkExprIsArrowSpec xs m Q X → Func.wp Γ lk_expr_is_arrow.body xs m Q X := by
  dsimp [lk_expr_is_arrow]
  rintro ⟨rt, ep, ⟨⟩⟩ m Q X ⟨NatAt, IntAt, e, regs, live, F, mR, hm, hdet, he, hQ⟩
  unfold Func.wp lk_expr_is_arrow_body
  have hmR : ((MHI rt regs live ⋆ F) ⋆ Eq mR) m := by sep_ac hm
  call_spec hTag; refine lkExprMemAt_tag_lift hmR he ?_
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _
  | lam _ _ _ _ | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    dsimp only [lkExprTag]; fstep hQ 0#32 regs m (SameRegionsGeom.refl regs) hm (Or.inl rfl)
  | forallE nm ty body bi =>
    dsimp only [lkExprTag]; sym => fsteps_nogrp; ftactic =>
    call_spec hGet; refine lkExprMemAt_forall_body_lift hmR he fun bp hbody => ?_
    call_spec hHasBV; refine lkExprMemAt_hasLooseBVars_lift hmR he ?_
    by_cases hnz : lkDataLooseBVarRange (LkExpr.forallE nm ty body bi).data ≠ 0
    · rw [ite_eq_left hnz]; sym => fsteps_nogrp; ftactic =>
      call_spec hHasBVar; refine ⟨NatAt, IntAt, body, regs, live, F, mR, hm, hdet, hbody,
        fun h regs' m' hgeom hm' hres => ?_⟩
      rcases hres with rfl | rfl
      · cases hb0 : body.hasLooseBVar 0 <;>
          fstep hQ _ regs' m' hgeom hm' (Or.inl (by simp [lkExprIsArrow, hb0]))
      · fstep hQ 2#32 regs' m' hgeom hm' (Or.inr rfl)
    · have hz : lkDataLooseBVarRange (LkExpr.forallE nm ty body bi).data = 0 :=
        Classical.not_not.mp hnz
      rw [ite_eq_right hnz]; have hfe := (lkExprMemAt_bvr_le he).2
      have hbe := (lkExprMemAt_bvr_le hbody).2
      have harr := lkExpr_hasLooseBVar0_of_range_le_one (b := body) (by
        rw [hz] at hfe; simp only [LkExpr.structLooseBVarRange, Nat.max] at hfe; omega)
      sym => fsteps_nogrp; ftactic =>
      refine wp_join_state1 (t := i32) (α := BitVec 32) id (fun v m' => m' = m ∧ v = if
        lkExprIsArrow (.forallE nm ty body bi) then 1#32 else 0#32) (fun _ v _ ⟨hmE, hv⟩ => hmE ▸ hv
        ▸ hQ _ regs m (SameRegionsGeom.refl regs) hm (Or.inl rfl)) fun _ hJ => ?_
      call_spec hHasBV; refine lkExprMemAt_hasLooseBVars_lift hmR hbody ?_
      by_cases hbnz : lkDataLooseBVarRange body.data ≠ 0
      · rw [ite_eq_left hbnz]; fstep ⟨rfl, by simp [lkExprIsArrow, harr,
          show body.structLooseBVarRange ≠ 0 by omega]⟩
      · rw [ite_eq_right hbnz]; fstep ⟨rfl, by simp [lkExprIsArrow, harr,
          show body.structLooseBVarRange = 0 by omega]⟩

/-! ## 4. `lk_has_loose_bvars_in_domain` Spec & WP Proof -/

@[expose] public def lkHasLooseBVarsInDomainSpec : Spec [i64, i64, i64, i32] [i32] :=
  fun (rt, bp, vidx, strict, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop) (b : LkExpr) (regs : List
      RegionEntry) (live : AllocMap) (F : Mem 64 → Prop) (mR : Mem 64), (MultiHeapInv rt regs live ⋆
      F ⋆ Eq mR) m ∧ LkExprMemDet NatAt IntAt mR ∧ lkExprMemAt NatAt IntAt mR b bp ∧ vidx.toNat +
      lkForallDepth b < 2 ^ 64 ∧ ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
      SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ F ⋆ Eq mR) m' → (res = (if
      lkHasLooseBVarsInDomain b vidx.toNat (strict != 0#32) then 1#32 else 0#32) ∨ res = 2#32) → Q
      (res, ()) m'
def lkForallPow3Sum : PairWork → Nat
  | [] => 0
  | (_, _, e) :: rest => 3 ^ lkForallDepth e + lkForallPow3Sum rest
theorem lkForallPow3Sum_append (a b : PairWork) :
    lkForallPow3Sum (a ++ b) = lkForallPow3Sum a + lkForallPow3Sum b := by
  induction a <;> simp [lkForallPow3Sum, *, Nat.add_assoc]
theorem lkBinderInfo_toU8_eq0_iff (bi : LkBinderInfo) :
    bi.toU8.setWidth 32 = 0#32 ↔ bi = .default := by cases bi <;> decide
theorem lkHasLooseBVarsInDomain_not_forall {e : LkExpr} {v : Nat} {s : Bool}
    (hnf : lkExprTag e ≠ 7#32) : lkHasLooseBVarsInDomain e v s = (!s && e.hasLooseBVar v) := by
  cases e <;> simp [lkExprTag] at hnf <;> rfl

public theorem lk_has_loose_bvars_in_domain_wp (Γ : Env) (hMalloc : Γ.Has "c0_mheap_malloc"
  c0MheapMallocSpec) (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) (hFree : Γ.Has
  "c0_mheap_free" c0MheapFreeSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has
  "lk_ctor_get" lkCtorGetSpec) (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec) (hHasBVar :
  Γ.Has "lk_expr_has_loose_bvar" lkExprHasLooseBVarSpec) (hPsetInit : Γ.Has "lk_pset_init"
  lkPsetInitSpec) (hPsetIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec) (hPsetDest : Γ.Has
  "lk_pset_destroy" lkPsetDestroySpec) : ∀ xs m Q X, lkHasLooseBVarsInDomainSpec xs m Q X →
      Func.wp Γ lk_has_loose_bvars_in_domain.body xs m Q X := by
  dsimp [lk_has_loose_bvars_in_domain]
  rintro ⟨rt, bp0, vidx0, strict, ⟨⟩⟩ m0 Q X
    ⟨NatAt, IntAt, b0, regs0, live0, F, mR, hm0, hdet, hb0, hvdep0, hQ0⟩
  unfold Func.wp lk_has_loose_bvars_in_domain_body
  let strB := strict != 0#32; let pred : LkExpr → Nat → Bool := fun e v =>
    lkHasLooseBVarsInDomain e v strB
  call_spec hMalloc; dsimp only [c0MheapMallocSpec]
  refine ⟨regs0, live0, F ⋆ Eq mR, by sep_ac hm0, ?_⟩
  rintro psRaw m1 (⟨rfl, _, hm1⟩ | ⟨regs1, psCap, hgeom1, hps0, _, hpsGe, hpsLt, _, _, _,
    hlivePS, hm1⟩)
  · fstep hQ0 2#32 regs0 m1 (SameRegionsGeom.refl regs0) (by sep_ac hm1) (Or.inr rfl)
  have hps24 : 24 ≤ psCap := by simpa using hpsGe
  obtain ⟨eInit, cInit, lInit, hm1p⟩ := lkRegion_to_psetHdr hps24 (by omega) (sep_rot2 hm1)
  sym => fsteps_nogrp; ftactic =>
  call_spec hPsetInit; dsimp only [lkPsetInitSpec]
  refine ⟨eInit, cInit, lInit, region (psRaw + 24#64) (psCap - 24) ⋆
    MHI rt regs1 (amIns live0 psRaw psCap) ⋆ F ⋆ Eq mR, by sep_ac hm1p, fun m2 hm2 => ?_⟩
  sym => fsteps_nogrp; ftactic =>
  call_spec hMalloc; dsimp only [c0MheapMallocSpec]
  refine ⟨regs1, amIns live0 psRaw psCap, lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆
    region (psRaw + 24#64) (psCap - 24) ⋆ F ⋆ Eq mR, by sep_ac hm2, ?_⟩
  rintro raw m3 (⟨rfl, _, hm3⟩ | ⟨regs2, stkCap0, hgeom2, hstk0, _, hstkGe, _, _, _, hstkFit,
    hliveStk1, hm3⟩)
  · sym => fsteps_nogrp; ftactic =>
    exact lkPsetBuf_oom_cleanup hFree hPsetDest hgeom1 hps0 hlivePS hps24 (by omega) hm3
      (fun r m' hg hm' => hQ0 2#32 r m' hg hm' (Or.inr rfl))
  have hstk256 : 256 ≤ stkCap0 := by
    simpa [show ((16 : BitVec 64) <<< (4 : BitVec 64)).toNat = 256 by decide] using hstkGe
  obtain ⟨hnePS, hliveStk0, hpb0Wf, bs0, v0, v1, hbs0Len, hsp0a⟩ :=
    lkPsetBuf_stk_init_prep hps24 (by omega) (by omega) hstkFit hliveStk1 hm3
  let pb0 : PsetBuf psRaw psCap := ⟨0#64, 0#64, 0#64, [], 0⟩; clear hm3
  sym => fsteps_nogrp; ftactic =>
  rename_i m5 hm5; have hm5'' : psetStkMem rt psRaw raw regs2 live0 psCap stkCap0 pb0
      (pairBs [(bp0, vidx0, b0)] (bs0.drop 16)) F mR m5 := by
    rw [show [(bp0, vidx0, b0)] = [] ++ [(bp0, vidx0, b0)] from rfl, lkPairBuf_eq raw bp0 vidx0 b0
      [] (bs0.drop 16) (by simp [List.length_drop]; omega)]; sep_ac hm5
  clear hm0 hm1 hm1p hm2 hm5 hsp0a
  refine wp_while_record_break (β := PsetBrkSt psRaw psCap) (α := PsetLoopSt psRaw psCap)
    (fun b => (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, ()))
    (PsetBrkInv regs0 live0 psRaw psCap (pred b0 vidx0.toNat))
    (fun ⟨_, stk, _, _, _, regs, stkCap, pb, bs⟩ =>
      psetStkMemF rt psRaw stk regs live0 psCap stkCap pb bs F mR)
    (fun s => (s.1, s.2.1, s.2.2.1, ())) (fun s => lkForallPow3Sum s.2.2.2.2.2.2.1)
    (fun ⟨cap, stk, top, regs, stkCap, pb, st, tail⟩ =>
      PsetStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail ∧
      (∀ x ∈ st, EMem NatAt IntAt mR x.2.2 x.1 ∧ x.2.1.toNat + lkForallDepth x.2.2 < 2 ^ 64) ∧
      LkDagWorkInv NatAt IntAt mR pred lkForallDepth (pred b0 vidx0.toNat) pb st)
    (fun ⟨_, stk, _, regs, stkCap, pb, st, tail⟩ =>
      psetStkMemF rt psRaw stk regs live0 psCap stkCap pb (pairBs st tail) F mR) emp ?_ ?_ ?_
  · rintro _B b mB hinv hmB; rw [sep_emp] at hmB; dsimp only at hmB; simp only [Blocks.get]
    exact lkPsetBuf_brk_wp hFree hPsetDest hps0 hlivePS hinv hmB hQ0
  · rintro _B _L ⟨cap, stk, top, regs, stkCap, pb, st, tail⟩ mL hBrk ih ⟨hwf, hstMem, hdag⟩ hmL
    rw [sep_emp] at hmL; dsimp only at hmL; simp only [Blocks.get]
    by_cases htopZ : top = 0#64
    · subst htopZ; have hnil : st = [] := List.eq_nil_of_length_eq_zero hwf.stLen; subst hnil
      fstep hBrk (cap, stk, 0#64, 0#32, 0#32, regs, stkCap, pb, pairBs ([] : PairWork) tail) mL
        ⟨hwf.geom, hwf.stk0, hwf.nePS, hwf.liveStk, hwf.bsLen, hwf.pbWf,
          Or.inr (by simp [lkDagWorkInv_nil_false hdag])⟩ (by rw [sep_emp]; exact hmL)
    have hugt : (0#64 : BitVec 64).ult top = true := by
      have hp : 0 < top.toNat := Nat.pos_of_ne_zero fun h => htopZ (BitVec.eq_of_toNat_eq h)
      simp [BitVec.ult, hp]
    obtain ⟨stInit, curP, cv, cur, rfl, htopSub, haddr0, haddr1, hwf1, hpop, hmL_norm⟩ :=
      lkPsetBuf_pop_step htopZ hwf hmL
    let tail1 := Int.toBytes 8 curP.toInt ++ Int.toBytes 8 cv.toInt ++ tail
    have ⟨hcurM, hcurDep⟩ := hstMem (curP, cv, cur) (by simp)
    have hstInitM : ∀ x ∈ stInit, EMem NatAt IntAt mR x.2.2 x.1 ∧ x.2.1.toNat + lkForallDepth x.2.2
      < 2 ^ 64 := fun x hx => hstMem x (List.mem_append_left _ hx)
    have hmeasDrop : lkForallPow3Sum stInit < lkForallPow3Sum (stInit ++ [(curP, cv, cur)]) := by
      rw [lkForallPow3Sum_append]; simp only [lkForallPow3Sum]
      have : 0 < 3 ^ lkForallDepth cur := Nat.pow_pos (by decide); omega
    have mkBrk : ∀ {regs' pb' m'} (found' oom' : BitVec 32), PsetStkWf regs0 regs' live0 psRaw cap
      stk (top - 1#64) psCap stkCap pb' stInit tail1 → (oom' ≠ 0#32 ∨ found' = if pred b0
      vidx0.toNat then 1#32 else 0#32) → psetStkMem rt psRaw stk regs' live0 psCap stkCap pb'
      (pairBs stInit tail1) F mR m' → _B (cap, stk, top - 1#64, found', oom', ()) m' :=
      fun {regs' pb' m'} found' oom' hw hres hm' =>
        hBrk (cap, stk, top - 1#64, found', oom', regs', stkCap, pb', pairBs stInit tail1) m'
          ⟨hw.geom, hw.stk0, hw.nePS, hw.liveStk, hw.bsLen, hw.pbWf, hres⟩
          (by rw [sep_emp]; exact hm')
    clear hmL; sym => fsteps_nogrp; ftactic =>
    clear hpop; call_spec hPsetIns
    refine lkPsetBuf_insert_step hwf1.pbWf (R := bytes stk (pairBs stInit tail1) ⋆ F ⋆ Eq mR)
      (by sep_ac hmL_norm) fun r regs1 pb1 m1 hgeom1 hpb1Wf hm1 hres => ?_
    have hwf01 := hwf1.upd (SameRegionsGeom.trans hwf1.geom hgeom1) hpb1Wf
    rcases hres with rfl | ⟨rfl, hhas, heqv⟩ | ⟨rfl, hpb1Eqv⟩
    · exact wp_cmp_eq32_true rfl (mkBrk 0#32 1#32 hwf01 (Or.inl (by decide)) (by sep_ac hm1))
    · exact wp_cmp_eq32_false (by decide) (wp_cmp_eq32_true rfl (ih (cap, stk, top - 1#64, regs1,
      stkCap, pb1, stInit, tail1) m1 hmeasDrop ⟨hwf01, hstInitM, lkDagWorkInv_skip_cached hdag hcurM
      hhas heqv⟩ (by rw [sep_emp]; sep_ac hm1)))
    refine wp_cmp_eq32_false (by decide) (wp_cmp_eq32_false (by decide) ?_)
    have hm1_norm : psetStkMem rt psRaw stk regs1 live0 psCap stkCap pb1 (pairBs stInit tail1) F mR
        m1 := by sep_ac hm1
    have hm1_R : ((MHI rt regs1 (pLive live0 psRaw psCap stk stkCap pb1) ⋆
        bytes stk (pairBs stInit tail1) ⋆ pb1.mem ⋆ F) ⋆ Eq mR) m1 := by sep_ac hm1_norm
    clear hmL_norm hm1; refine wp_join_state (ts := [i64, i64, i64, i32, i32])
      (α := BitVec 64 × BitVec 64 × BitVec 64 × List RegionEntry × Nat × PairWork × List UInt8)
      (fun s => (s.1, s.2.1, s.2.2.1, 0#32, 0#32, ()))
      (fun ⟨cap', stk', top', regs', stkCap', st', tail'⟩ m' =>
        lkForallPow3Sum st' < lkForallPow3Sum (stInit ++ [(curP, cv, cur)]) ∧
        PsetStkWf regs0 regs' live0 psRaw cap' stk' top' psCap stkCap' pb1 st' tail' ∧
        (∀ x ∈ st', EMem NatAt IntAt mR x.2.2 x.1 ∧ x.2.1.toNat + lkForallDepth x.2.2 < 2 ^ 64) ∧
        LkDagWorkInv NatAt IntAt mR pred lkForallDepth (pred b0 vidx0.toNat) pb1 st' ∧
        psetStkMem rt psRaw stk' regs' live0 psCap stkCap' pb1 (pairBs st' tail') F mR m')
      (fun _ ⟨c', s', t', r', sc', st', tl'⟩ m' ⟨hm, hwf', hxm, hd', hmem'⟩ =>
        ih (c', s', t', r', sc', pb1, st', tl') m' hm ⟨hwf', hxm, hd'⟩
          (by rw [sep_emp]; exact hmem')) (fun _ hJ2 => ?_)
    call_spec hTag; refine lkExprMemAt_tag_lift hm1_R hcurM ?_
    by_cases hfe : lkExprTag cur = 7#32
    · cases cur <;> simp [lkExprTag] at hfe
      rename_i nm dom body bi; dsimp only [lkExprTag]; refine wp_cmp_eq32_true rfl ?_
      call_spec hGet; refine lkExprMemAt_forall_dom_lift hm1_R hcurM fun domP hdomM => ?_
      call_spec hGet; refine lkExprMemAt_forall_body_lift hm1_R hcurM fun bodyP hbodyM => ?_
      call_spec hHasBVar; refine ⟨NatAt, IntAt, dom, regs1, pLive live0 psRaw psCap stk stkCap pb1,
        bytes stk (pairBs stInit tail1) ⋆ pb1.mem ⋆ F, mR, by sep_ac hm1_norm, hdet, hdomM,
        fun h regs2 m2 hgeom2 hm2 hres => ?_⟩
      have hwf02 := hwf01.upd (SameRegionsGeom.trans hwf01.geom hgeom2) hwf01.pbWf
      have hm2_norm : psetStkMem rt psRaw stk regs2 live0 psCap stkCap pb1 (pairBs stInit tail1) F
          mR m2 := by sep_ac hm2
      have hm2_R : ((MHI rt regs2 (pLive live0 psRaw psCap stk stkCap pb1) ⋆
          bytes stk (pairBs stInit tail1) ⋆ pb1.mem ⋆ F) ⋆ Eq mR) m2 := by sep_ac hm2_norm
      rcases hres with rfl | rfl
      · refine wp_cmp_eq32_false (by split <;> decide) ?_
        let pzVal : BitVec 32 := if dom.hasLooseBVar cv.toNat then 1#32 else 0#32
        refine wp_join_state (ts := [i32, i32]) (α := Unit) (fun _ => (0#32, pzVal, ()))
          (fun _ m' => m' = m2 ∧ (dom.hasLooseBVar cv.toNat = true → bi ≠ .default))
          (fun _ _ m' ⟨_, hbiNe⟩ => ?_) (fun _ hJ3 => ?_)
        · subst m'; refine wp_join_state (ts := [i64, i64, i32]) (α := BitVec 64 × BitVec 64 × List
          RegionEntry × Nat × List UInt8) (fun s => (s.1, s.2.1, 0#32, ()))
            (fun ⟨cap', stk', regs3, stkCap', tail'⟩ m3 =>
              PsetStkWf regs0 regs3 live0 psRaw cap' stk' (top - 1#64) psCap stkCap' pb1 stInit
                tail' ∧ (top - 1#64).toNat + 2 ≤ cap'.toNat ∧ psetStkMem rt psRaw stk' regs3 live0
                psCap stkCap' pb1 (pairBs stInit tail') F mR m3) ?_ ?_
          · rintro _ ⟨cap', stk', regs3, stkCap', tail'⟩ m3 ⟨hwf3, htop2, hm3⟩
            dsimp only [Blocks.get]; have hcv1 : (cv + 1#64).toNat = cv.toNat + 1 :=
              bv64_add1_toNat (by simp [lkForallDepth] at hcurDep; omega)
            have htop1 : (top - 1#64 + 1#64).toNat = stInit.length + 1 := by
              have := hwf3.capLe; rw [bv64_add1_toNat (by rw [htopSub]; omega), htopSub]
            have htop2' : (top - 1#64 + 1#64 + 1#64).toNat = stInit.length + 2 := by
              have := hwf3.capLe; rw [bv64_add1_toNat (by rw [htop1]; omega), htop1]
            let G3 := MHI rt regs3 (pLive live0 psRaw psCap stk' stkCap' pb1) ⋆ pb1.mem ⋆ F ⋆ Eq mR
            have hm3G : (bytes stk' (pairBs stInit tail') ⋆ G3) m3 := by dsimp only [G3]; sep_ac hm3
            have htl32 : 32 ≤ tail'.length := by have := hwf3.totLen; have := hwf3.stkCapLe; omega
            refine lkPairBufPush1StepAdd (pb := cv) (x := body) htopSub.symm
              (by have := hwf3.capLe; omega) (by omega) hwf3.totLen hwf3.stkFit hm3G
              fun m4 hm4 => ?_
            refine wp_join_state1 (t := i64) (α := BitVec 64 × PairWork × List UInt8) (fun s => s.1)
              (fun ⟨top', st', tail''⟩ m' =>
                lkForallPow3Sum st' < lkForallPow3Sum (stInit ++ [(curP, cv,
                  .forallE nm dom body bi)]) ∧
                PsetStkWf regs0 regs3 live0 psRaw cap' stk' top' psCap stkCap' pb1 st' tail'' ∧
                (∀ x ∈ st', EMem NatAt IntAt mR x.2.2 x.1 ∧
                  x.2.1.toNat + lkForallDepth x.2.2 < 2 ^ 64) ∧
                LkDagWorkInv NatAt IntAt mR pred lkForallDepth (pred b0 vidx0.toNat) pb1 st' ∧
                psetStkMem rt psRaw stk' regs3 live0 psCap stkCap' pb1 (pairBs st' tail'') F mR m')
              (fun _ ⟨t', st', tl''⟩ m' h => hJ2 (cap', stk', t', regs3, stkCap', st', tl'') m' h)
              (fun _ hJp => ?_)
            have hpowPos : 0 < 3 ^ lkForallDepth body := Nat.pow_pos (by decide)
            have hpow3 : 3 ^ lkForallDepth (.forallE nm dom body bi) =
                3 ^ lkForallDepth body * 3 := by simp [lkForallDepth, Nat.pow_succ]
            have hbodyDep1 : (cv + 1#64).toNat + lkForallDepth body < 2 ^ 64 := by
              rw [hcv1]; simp [lkForallDepth] at hcurDep; omega
            have hbodyDep0 : (0#64 : BitVec 64).toNat + lkForallDepth body < 2 ^ 64 := by
              simp [lkForallDepth] at hcurDep ⊢; omega
            cases hdomB : dom.hasLooseBVar cv.toNat
            · dsimp only [pzVal]; rw [hdomB]; simp only [Bool.false_eq_true, ↓reduceIte]
              refine wp_cmp_ne32_false rfl (hJp (top - 1#64 + 1#64, stInit ++ [(bodyP, cv + 1#64,
                body)], tail'.drop 16) m4 ⟨(by rw [lkForallPow3Sum_append, lkForallPow3Sum_append]
                                               simp only [lkForallPow3Sum, hpow3]; omega),
                ⟨hwf3.geom, hwf3.stk0, hwf3.nePS, hwf3.liveStk, hwf3.pbWf, (by simp [htop1]),
                  (by rw [htop1]; omega), hwf3.capPos, hwf3.capLe, hwf3.stkCapLe,
                  (by have := hwf3.totLen; simp [List.length_drop]; omega), hwf3.stkFit⟩,
                fun x hx => (List.mem_append.mp hx).elim (hstInitM x)
                  (fun hR => by simp at hR; subst hR; exact ⟨hbodyM, hbodyDep1⟩),
                lkDagWorkInv_expand hdet hdag hcurM (children := [(bodyP, cv + 1#64, body)])
                  (by dsimp only [pred]; conv => lhs; unfold lkHasLooseBVarsInDomain
                      simp [hdomB, hcv1])
                  (fun c hc => by simp at hc; subst hc; simp [lkForallDepth])
                  (fun p v hp => (hpb1Eqv p v).mp hp), by dsimp only [G3] at hm4; sep_ac hm4⟩)
            · dsimp only [pzVal]; rw [hdomB]; simp only [↓reduceIte]
              have hbiNe' : (bi == .default) = false := beq_false_of_ne (hbiNe hdomB)
              refine wp_cmp_ne32_true (by decide) (lkPairBufPush1Step (top := top - 1#64 + 1#64)
                (pbArg := Arg.imm 0) (x := body) (by simp [htop1])
                (by have := hwf3.capLe; rw [htop1]; omega) (by rw [List.length_drop]; omega)
                (by have := hwf3.totLen; simp [List.length_drop]; omega) hwf3.stkFit hm4
                fun m5 hm5 => hJp (top - 1#64 + 1#64 + 1#64, stInit ++ [(bodyP, cv + 1#64, body),
                  (bodyP, 0#64, body)], (tail'.drop 16).drop 16) m5
                  ⟨(by rw [lkForallPow3Sum_append, lkForallPow3Sum_append]
                       simp only [lkForallPow3Sum, hpow3]; omega),
                   ⟨hwf3.geom, hwf3.stk0, hwf3.nePS, hwf3.liveStk, hwf3.pbWf, (by simp [htop2']),
                    (by rw [htop2']; omega), hwf3.capPos, hwf3.capLe, hwf3.stkCapLe,
                    (by have := hwf3.totLen; simp [List.length_drop]; omega), hwf3.stkFit⟩,
                   fun x hx => (List.mem_append.mp hx).elim (hstInitM x) (fun hR => by
                     simp at hR; rcases hR with rfl | rfl
                     · exact ⟨hbodyM, hbodyDep1⟩
                     · exact ⟨hbodyM, hbodyDep0⟩),
                   lkDagWorkInv_expand hdet hdag hcurM
                     (children := [(bodyP, cv + 1#64, body), (bodyP, 0#64, body)])
                     (by dsimp only [pred]; conv => lhs; unfold lkHasLooseBVarsInDomain
                         simp [hdomB, hbiNe', hcv1])
                     (fun c hc => by simp at hc; rcases hc with rfl | rfl <;> simp [lkForallDepth])
                     (fun p v hp => (hpb1Eqv p v).mp hp),
                   by dsimp only [G3] at hm5; rw [List.append_assoc] at hm5; sep_ac hm5⟩)
          · intro _ hJre; exact lkPsetPairRealloc hRealloc (k := 2) (by decide) rfl hwf02 hm2_norm
              (fun m' hm' => mkBrk 0#32 1#32 hwf02 (Or.inl (by decide)) hm')
              (fun c' s' r3 sc' t' m3 hwf3 h2 hm3 => hJre (c', s', r3, sc', t') m3 ⟨hwf3, h2, hm3⟩)
        · cases hdomB : dom.hasLooseBVar cv.toNat
          · simp only [Bool.false_eq_true, ↓reduceIte]; refine wp_cmp_ne32_false rfl ?_
            have hJ := hJ3 () m2 ⟨rfl, fun h => by rw [hdomB] at h; cases h⟩
            dsimp only [pzVal] at hJ; rw [hdomB] at hJ; exact hJ
          · simp only [↓reduceIte]; refine wp_cmp_ne32_true (by decide) ?_
            call_spec hBI; refine lkExprMemAt_forall_bi_lift hm2_R hcurM ?_
            by_cases hbi0 : bi = .default
            · refine wp_cmp_eq32_true ((lkBinderInfo_toU8_eq0_iff bi).mpr hbi0)
                (mkBrk 1#32 0#32 hwf02 (Or.inr (by simp [lkDagWorkInv_true_of_mem hdag
                  (x := (curP, cv, .forallE nm dom body bi)) (by simp)
                  (by dsimp only [pred]; unfold lkHasLooseBVarsInDomain; simp [hdomB, hbi0])]))
                  hm2_norm)
            · have hJ := hJ3 () m2 ⟨rfl, fun _ => hbi0⟩
              dsimp only [pzVal] at hJ; rw [hdomB] at hJ
              exact wp_cmp_eq32_false (fun h => hbi0 ((lkBinderInfo_toU8_eq0_iff bi).mp h)) hJ
      · exact wp_cmp_eq32_true rfl (mkBrk 0#32 1#32 hwf02 (Or.inl (by decide)) hm2_norm)
    · refine wp_cmp_eq32_false hfe ?_
      refine wp_join_state (ts := [i32, i32]) (α := List RegionEntry) (fun _ => (0#32, 0#32, ()))
        (fun regs2 m2 => SRG regs0 regs2 ∧ pred cur cv.toNat = false ∧ psetStkMem rt psRaw stk regs2
        live0 psCap stkCap pb1 (pairBs stInit tail1) F mR m2) (fun _ regs2 m2 ⟨hg2, hpf, hm2⟩ => hJ2
        (cap, stk, top - 1#64, regs2, stkCap, stInit, tail1) m2 ⟨hmeasDrop, hwf01.upd hg2
        hwf01.pbWf, hstInitM,
        (by simpa using (lkDagWorkInv_expand hdet hdag hcurM (children := []) (by simp [hpf]) (fun _
        h => by simp at h) (fun p v hp => (hpb1Eqv p v).mp hp))), hm2⟩) (fun _ hJns => ?_)
      by_cases hstr0 : strict = 0#32
      · refine wp_cmp_eq32_true hstr0 ?_; call_spec hHasBVar
        refine ⟨NatAt, IntAt, cur, regs1, pLive live0 psRaw psCap stk stkCap pb1,
          bytes stk (pairBs stInit tail1) ⋆ pb1.mem ⋆ F, mR, by sep_ac hm1_norm, hdet, hcurM,
          fun h regs2 m2 hgeom2 hm2 hres => ?_⟩
        have hwf02 := hwf01.upd (SameRegionsGeom.trans hwf01.geom hgeom2) hwf01.pbWf
        have hm2_norm : psetStkMem rt psRaw stk regs2 live0 psCap stkCap pb1 (pairBs stInit tail1) F
            mR m2 := by sep_ac hm2
        rcases hres with rfl | rfl
        · cases hbC : cur.hasLooseBVar cv.toNat
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact wp_cmp_eq32_false (by decide) (wp_cmp_ne32_false rfl (hJns regs2 m2 ⟨hwf02.geom,
              by dsimp only [pred]; rw [lkHasLooseBVarsInDomain_not_forall hfe, hbC]; simp,
              hm2_norm⟩))
          · simp only [↓reduceIte]; have hstrF : strB = false := by simp [strB, hstr0]
            have htrue := lkDagWorkInv_true_of_mem hdag (x := (curP, cv, cur)) (by simp) (by
              dsimp only [pred]; rw [lkHasLooseBVarsInDomain_not_forall hfe, hstrF, hbC]; rfl)
            exact wp_cmp_eq32_false (by decide) (wp_cmp_ne32_true (by decide)
              (mkBrk 1#32 0#32 hwf02 (Or.inr (by simp [htrue])) hm2_norm))
        · exact wp_cmp_eq32_true rfl (mkBrk 0#32 1#32 hwf02 (Or.inl (by decide)) hm2_norm)
      · have hstrT : strB = true := by simp [strB, hstr0]
        have hpf : pred cur cv.toNat = false := by
          dsimp only [pred]; rw [lkHasLooseBVarsInDomain_not_forall hfe, hstrT]; rfl
        exact wp_cmp_eq32_false hstr0 (hJns regs1 m1 ⟨hwf01.geom, hpf, hm1_norm⟩)
  · intro _ _ _ hL
    exact hL (16#64, raw, 1#64, regs2, stkCap0, pb0, [(bp0, vidx0, b0)], bs0.drop 16) m5
      ⟨⟨SameRegionsGeom.trans hgeom1 hgeom2, hstk0, hnePS, hliveStk0, hpb0Wf, rfl, by decide,
          by decide, by decide, hstk256, by simp [List.length_drop, hbs0Len]; omega, hstkFit⟩,
        fun x hx => by simp at hx; subst hx; exact ⟨hb0, hvdep0⟩, lkDagWorkInv_init⟩
      (by rw [sep_emp]; exact hm5'')

/-! ## 5. `lk_expr_infer_implicit_n` & `lk_expr_infer_implicit` Specs & WP Proofs -/

/-- World capability bundling `lk_has_loose_bvars_in_domain` on `(W.Inv s ext ⋆ F) m`. -/
@[expose] public def LkHasLooseBVarsInDomainOk {rt pool : BitVec 64} {σ : Type} (W : LkBaseWorld rt
  pool σ) : Prop := ∀ {s ext b bp vidx strict F m Q X}, W.RealE s b bp → vidx.toNat + lkForallDepth
  b < 2 ^ 64 → (W.Inv s ext ⋆ F) m → (∀ (r : BitVec 32) (s' : σ) (m' : Mem 64), W.Step s s' → (W.Inv
  s' ext ⋆ F) m' → (r = (if lkHasLooseBVarsInDomain b vidx.toNat (strict != 0#32) then 1#32 else
  0#32) ∨ r = 2#32) → Q (r, ()) m') → lkHasLooseBVarsInDomainSpec (rt, bp, vidx, strict, ()) m Q X

@[expose] public def lkExprInferImplicitNSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun (rt, ep, num_params, strict, ()) m Q _ =>
    ∃ (pool : BitVec 64) (σ : Type) (W : LkBaseWorld rt pool σ) (_O : LkExprWorldOps W) (_hDom :
      LkHasLooseBVarsInDomainOk W) (s0 : σ) (ext : AllocMap) (e : LkExpr) (F : Mem 64 → Prop),
      W.RealE s0 e ep ∧ lkForallDepth e < 2 ^ 64 ∧ (W.Inv s0 ext ⋆ F) m ∧ ∀ (r : BitVec 64) (s' : σ)
      (m' : Mem 64), W.Step s0 s' → (W.Inv s' ext ⋆ F) m' → (r = 0#64 ∨ W.RealE s'
      (lkExprInferImplicitN e num_params.toNat (strict != 0#32)) r) → Q (r, ()) m'

@[expose] public def lkExprInferImplicitSpec : Spec [i64, i64, i32] [i64] :=
  fun (rt, ep, strict, ()) m Q _ =>
    ∃ (pool : BitVec 64) (σ : Type) (W : LkBaseWorld rt pool σ) (_O : LkExprWorldOps W) (_hDom :
      LkHasLooseBVarsInDomainOk W) (s0 : σ) (ext : AllocMap) (e : LkExpr) (F : Mem 64 → Prop),
      W.RealE s0 e ep ∧ lkForallDepth e < 2 ^ 64 ∧ (W.Inv s0 ext ⋆ F) m ∧ ∀ (r : BitVec 64) (s' : σ)
      (m' : Mem 64), W.Step s0 s' → (W.Inv s' ext ⋆ F) m' → (r = 0#64 ∨ W.RealE s'
      (lkExprInferImplicitN e 0xFFFFFFFF (strict != 0#32)) r) → Q (r, ()) m'
structure PiItem where
  ptr : BitVec 64
  nm : LkName
  ty : LkExpr
  body : LkExpr
  bi : LkBinderInfo
abbrev piBs (items : List PiItem) (tl : List UInt8) := bytes64 (items.map PiItem.ptr) ++ tl
def lkRebuildPi (strict : Bool) : List PiItem → LkExpr → LkExpr
  | [], acc => acc
  | it :: rest, acc =>
    let b' := lkRebuildPi strict rest acc
    let nbi := if it.bi == .default && lkHasLooseBVarsInDomain b' 0 strict then .implicit else it.bi
    .forallE it.nm it.ty b' nbi
theorem lkRebuildPi_snoc (strict : Bool) (xs : List PiItem) (it : PiItem) (acc : LkExpr) :
    lkRebuildPi strict (xs ++ [it]) acc = lkRebuildPi strict xs
      (.forallE it.nm it.ty acc (if it.bi == .default && lkHasLooseBVarsInDomain acc 0 strict then
        .implicit else it.bi)) := by
  induction xs <;> simp [lkRebuildPi, *]
theorem lkForallDepth_rebuildPi (strict : Bool) (xs : List PiItem) (acc : LkExpr) :
    lkForallDepth (lkRebuildPi strict xs acc) = xs.length + lkForallDepth acc := by
  induction xs <;> simp [lkRebuildPi, lkForallDepth, *]; omega
theorem lkExprInferImplicitN_not_forall {e : LkExpr} {n : Nat} {s : Bool}
    (hnf : lkExprTag e ≠ 7#32) : lkExprInferImplicitN e n s = e := by
  cases n <;> cases e <;> simp [lkExprTag, lkExprInferImplicitN] at hnf ⊢
theorem piBs_length {items : List PiItem} {tl : List UInt8} {rawCap : Nat}
    (h : 8 * items.length + tl.length = rawCap) : (piBs items tl).length = rawCap := by
  unfold piBs; rw [List.length_append, bytes64_length, List.length_map]; exact h
structure PiArrWf (ext : AllocMap) (cap pis cnt : BitVec 64) (rawCap : Nat) (items : List PiItem)
    (tail : List UInt8) : Prop where
  pis0 : pis ≠ 0#64
  hext : ext pis = none
  hlen : items.length = cnt.toNat
  hcntLe : cnt.toNat ≤ cap.toNat
  hcapPos : 0 < cap.toNat
  hcapLe : cap.toNat ≤ 0x01000000
  hcap8 : 8 * cap.toNat ≤ rawCap
  htot : 8 * items.length + tail.length = rawCap
  hfit : pis.toNat + rawCap < 2 ^ 64
theorem lkWorldFreePis {Γ : Env} {rt pool pis : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {s : σ} {ext : AllocMap} {rawCap : Nat} {bs : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hpis0 : pis ≠ 0#64) (hext : ext pis = none)
    (hlen : bs.length = rawCap) (hm : (W.Inv s (amIns ext pis rawCap) ⋆ bytes pis bs ⋆ F) m)
    {k : Tup Val [] → Expr Val Cont rs} (hk : ∀ m', (W.Inv s ext ⋆ F) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var pis, ())
      k) m := by
  call_spec hFree
  exact W.free_ok hpis0 (AllocMap.insert_self ext pis rawCap) (bytes_to_region_sep hlen hm)
    fun m' hm' => by rw [allocMap_erase_insert_self _ _ _ hext] at hm'; exact hk m' hm'
theorem lkWordBuf_eq (base x : BitVec 64) (ws : List (BitVec 64)) (tl : List UInt8) (hfit : 8 *
  (ws.length + 1) + tl.length ≤ 2 ^ 64) : bytes base (bytes64 (ws ++ [x]) ++ tl) = (bytes base
  (bytes64 ws) ⋆ cell64 (base + bv64 (8 * ws.length)) x ⋆
      bytes (base + bv64 (8 * (ws.length + 1))) tl) := by
  have h1 : (bytes64 ws).length = 8 * ws.length := bytes64_length ws
  rw [show bytes64 (ws ++ [x]) ++ tl = bytes64 ws ++ (Int.toBytes 8 x.toInt ++ tl) by
    rw [bytes64_append, bytes64_singleton, List.append_assoc],
    bytes_append_split base _ _ (8 * ws.length) h1 (by simp [Int.toBytes_length, h1]; omega),
    bytes_append_split _ _ _ 8 (Int.toBytes_length 8 _) (by simp [Int.toBytes_length]; omega)]
  simp only [FC.cell64_eq_bytes, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 8 * ws.length + 8 = 8 * (ws.length + 1) by omega]; ac_rfl
theorem lkWorldPisPushPrep {pis cnt : BitVec 64} {rawCap : Nat} {items : List PiItem} {tail : List
  UInt8} {G : Mem 64 → Prop} {m : Mem 64} (hlen : items.length = cnt.toNat) (ht8 : 8 ≤ tail.length)
  (htot : 8 * items.length + tail.length = rawCap) (hfit : pis.toNat + rawCap < 2 ^ 64) (hm : (bytes
  pis (piBs items tail) ⋆ G) m) : ∃ v0 : BitVec 64, pis + cnt * 8#64 = pis + bv64 (8 * items.length)
  ∧ (cell64 (pis + bv64 (8 * items.length)) v0 ⋆ (bytes pis (bytes64 (items.map PiItem.ptr)) ⋆ bytes
  (pis + bv64 (8 * (items.length + 1))) (tail.drop 8) ⋆ G)) m := by
  obtain ⟨v0, hsp⟩ := bytes_u64_push_split (stk := pis) (xs := items.map PiItem.ptr) (tail := tail)
    (F := G) ht8 (by simp; omega) hm
  simp only [List.length_map] at hsp; refine ⟨v0, ?_, hsp⟩
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
theorem lkWorldPisPopPrep {pis cnt : BitVec 64} {rawCap : Nat} {items : List PiItem} {tail : List
  UInt8} {G : Mem 64 → Prop} {m : Mem 64} (hcnt0 : cnt ≠ 0#64) (hlen : items.length = cnt.toNat)
  (hlt : cnt.toNat < 2 ^ 61) (htot : 8 * items.length + tail.length = rawCap) (hfit : pis.toNat +
  rawCap < 2 ^ 64) (hm : (bytes pis (piBs items tail) ⋆ G) m) : ∃ (init : List PiItem) (it :
  PiItem), items = init ++ [it] ∧ (cnt - 1#64).toNat = init.length ∧ pis + (cnt - 1#64) * 8#64 = pis
  + bv64 (8 * init.length) ∧ 8 * init.length + (Int.toBytes 8 it.ptr.toInt ++ tail).length = rawCap
  ∧ (cell64 (pis + bv64 (8 * init.length)) it.ptr ⋆ (bytes pis (bytes64 (init.map PiItem.ptr)) ⋆
  bytes (pis + bv64 (8 * (init.length + 1))) tail ⋆ G)) m ∧
      (bytes pis (piBs init (Int.toBytes 8 it.ptr.toInt ++ tail)) ⋆ G) m := by
  have hpos : 0 < cnt.toNat := Nat.pos_of_ne_zero fun h => hcnt0 (BitVec.eq_of_toNat_eq h)
  obtain ⟨init, it, rfl⟩ := list_exists_snoc (show items ≠ [] from fun h => by
    subst h; simp at hlen; omega)
  simp only [List.length_append, List.length_singleton] at hlen htot
  have hsub : (cnt - 1#64).toNat = init.length := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  have hm1 : (bytes pis (bytes64 (init.map PiItem.ptr ++ [it.ptr]) ++ tail) ⋆ G) m := by
    unfold piBs at hm; simpa [List.map_append] using hm
  have hsp := hm1; rw [lkWordBuf_eq pis it.ptr (init.map PiItem.ptr) tail (by simp; omega)] at hsp
  simp only [List.length_map] at hsp
  have hm2 : (bytes pis (piBs init (Int.toBytes 8 it.ptr.toInt ++ tail)) ⋆ G) m := by
    unfold piBs; rw [bytes64_append, bytes64_singleton, List.append_assoc] at hm1; exact hm1
  refine ⟨init, it, rfl, hsub, ?_, by simp [Int.toBytes_length]; omega, by sep_ac hsp, hm2⟩
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

public theorem lk_expr_infer_implicit_n_wp (Γ : Env) (hMalloc : Γ.Has "c0_mheap_malloc"
  c0MheapMallocSpec) (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) (hFree : Γ.Has
  "c0_mheap_free" c0MheapFreeSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has
  "lk_ctor_get" lkCtorGetSpec) (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec"
  lkDecCoreSpec) (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec) (hInDom : Γ.Has
  "lk_has_loose_bvars_in_domain" lkHasLooseBVarsInDomainSpec) (hUpdBi : Γ.Has
  "lk_expr_update_binding_bi" lkExprUpdateBindingBiSpec) : ∀ xs m Q X, lkExprInferImplicitNSpec xs m
  Q X →
      Func.wp Γ lk_expr_infer_implicit_n.body xs m Q X := by
  dsimp [lk_expr_infer_implicit_n]
  rintro ⟨rt, ep, num_params, strict, ⟨⟩⟩ m0 Q X
    ⟨pool, σ, W, O, hDom, s0, ext, e0, F, he0, hdep0, hm0, hQ0⟩
  unfold Func.wp lk_expr_infer_implicit_n_body; let strB := strict != 0#32
  have doRetSelf : lkExprInferImplicitN e0 num_params.toNat strB = e0 →
      wp Γ Q X (.call (as := [i64]) (bs := []) "lk_inc" (Arg.var ep, ())
        fun _ => .ret (Arg.var ep, ())) m0 := fun hEq => by
    call_spec hInc; exact W.inc_ok (W.valid_of_realE he0) hm0 fun s1 m1 hst1 hm1 =>
      hQ0 ep s1 m1 hst1 hm1 (Or.inr (hEq.symm ▸ W.realE_mono hst1 he0))
  refine wp_join_state0 (α := Unit) (fun _ m' => m' = m0 ∧ lkExprInferImplicitN e0 num_params.toNat
    strB = e0) (fun _ _ m' ⟨hmE, hEq⟩ => hmE ▸ doRetSelf hEq) (fun _ hJret => ?_)
  by_cases hnp0 : num_params = 0#64
  · subst hnp0; fstep hJret () m0 ⟨rfl, by cases e0 <;> rfl⟩
  sym => fsteps_nogrp; ftactic =>
  call_spec hTag; refine O.expr_tag_ok he0 hm0 ?_
  by_cases hfe0 : lkExprTag e0 = 7#32
  · rw [hfe0]; sym => fsteps_nogrp; ftactic =>
    call_spec hMalloc; refine W.malloc_ok hm0 ?_
    rintro raw m1 (⟨rfl, hm1⟩ | ⟨rawCap0, hraw0, hge0, _, hfit0, hext0, hm1⟩)
    · fstep hQ0 0#64 s0 m1 (W.step_refl s0) hm1 (Or.inl rfl)
    have hcap128 : 128 ≤ rawCap0 := by
      simpa [show ((16 : BitVec 64) <<< (3 : BitVec 64)).toNat = 128 by decide] using hge0
    obtain ⟨bs0, hbs0Len, hm1b⟩ := region_sep_unpack (sep_rot2 hm1)
    have hm1' : (W.Inv s0 (amIns ext raw rawCap0) ⋆ bytes raw (piBs [] bs0) ⋆ F) m1 := by
      simp only [piBs, List.map_nil, bytes64, List.flatMap_nil, List.nil_append]; sep_ac hm1b
    clear hm0 hm1 hm1b; sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × σ × Nat ×
        List PiItem × List UInt8 × LkExpr)
      (fun a => (a.1, a.2.1, a.2.2.1, a.2.2.2.1, ())) (fun a => lkForallDepth a.2.2.2.2.2.2.2.2)
      (fun ⟨cap, pis, cnt, cur, s, rawCap, items, tail, curE⟩ =>
        W.Step s0 s ∧ PiArrWf ext cap pis cnt rawCap items tail ∧ cnt.toNat ≤ num_params.toNat ∧
        (∀ it ∈ items, W.RealE s (.forallE it.nm it.ty it.body it.bi) it.ptr) ∧
        W.RealE s curE cur ∧ lkForallDepth curE ≤ lkForallDepth e0 ∧
        lkRebuildPi strB items (lkExprInferImplicitN curE (num_params.toNat - cnt.toNat) strB) =
          lkExprInferImplicitN e0 num_params.toNat strB)
      (fun ⟨_, pis, _, _, s, rawCap, items, tail, _⟩ =>
        W.Inv s (amIns ext pis rawCap) ⋆ bytes pis (piBs items tail) ⋆ F) emp
      (fun _ hL1 => hL1 (16#64, raw, 0#64, ep, s0, rawCap0, [], bs0, e0) m1
        ⟨W.step_refl s0, ⟨hraw0, hext0, rfl, by decide, by decide, by decide, hcap128,
          by simp [hbs0Len], hfit0⟩, Nat.zero_le _, fun _ h => by simp at h, he0, Nat.le_refl _,
          by simp [lkRebuildPi]⟩ (by rw [sep_emp]; exact hm1')) ?_
    rintro _L1 ⟨cap, pis, cnt, cur, s, rawCap, items, tail, curE⟩ mL
      ⟨hst, haw, hcntNp, hitM, hcurM, hdepL, hrebL⟩ hmL ih
    rw [sep_emp] at hmL; dsimp only at hmL; simp only [Blocks.get]
    have hbsLen := piBs_length haw.htot; have hmL_inv : (W.Inv s (amIns ext pis rawCap) ⋆
        (bytes pis (piBs items tail) ⋆ F)) mL := by sep_ac hmL
    refine wp_join_state0 (α := Unit) (fun _ mB => mB = mL ∧
        lkRebuildPi strB items curE = lkExprInferImplicitN e0 num_params.toNat strB)
      (fun _ _ mB ⟨hmBE, hrebB⟩ => ?_) (fun _ hBrk => ?_)
    · subst mB; call_spec hInc
      refine W.inc_ok (W.valid_of_realE hcurM) hmL_inv fun sI mI hstI hmI => ?_
      have hstBI := W.step_trans hst hstI
      refine wp_while_record (α := BitVec 64 × BitVec 64 × σ × List PiItem × List UInt8 × LkExpr)
        (fun a => (a.1, a.2.1, ())) (fun a => a.2.2.2.1.length)
        (fun ⟨cnt2, acc, s2, items2, tail2, accE⟩ =>
          W.Step s0 s2 ∧ items2.length = cnt2.toNat ∧ cnt2.toNat < 2 ^ 61 ∧
          8 * items2.length + tail2.length = rawCap ∧
          (∀ it ∈ items2, W.RealE s2 (.forallE it.nm it.ty it.body it.bi) it.ptr) ∧
          W.RealE s2 accE acc ∧ lkForallDepth accE ≤ lkForallDepth e0 ∧
          lkRebuildPi strB items2 accE = lkExprInferImplicitN e0 num_params.toNat strB)
        (fun ⟨_, _, s2, items2, tail2, _⟩ =>
          W.Inv s2 (amIns ext pis rawCap) ⋆ bytes pis (piBs items2 tail2) ⋆ F) emp
        (fun _ hL2 => hL2 (cnt, cur, sI, items, tail, curE) mI ⟨hstBI, haw.hlen,
          (by have := haw.hcntLe; have := haw.hcapLe; omega), haw.htot, fun it h =>
          W.realE_mono hstI (hitM it h), W.realE_mono hstI hcurM, hdepL, hrebB⟩
          (by rw [sep_emp]; sep_ac hmI)) ?_
      rintro _L2 ⟨cnt2, acc, s2, items2, tail2, accE⟩ m2
        ⟨hst2, hlen2, hlt2, htot2, hit2, hacc2, hdep2, hreb2⟩ hm2 ih2
      rw [sep_emp] at hm2; dsimp only at hm2; simp only [Blocks.get]
      by_cases hcnt0 : cnt2 = 0#64
      · subst hcnt0; have hnil : items2 = [] := List.eq_nil_of_length_eq_zero hlen2; subst hnil
        sym => fsteps_nogrp; ftactic =>
        refine lkWorldFreePis hFree haw.pis0 haw.hext (piBs_length htot2) hm2 fun m3 hm3 =>
          hQ0 acc s2 m3 hst2 hm3 (Or.inr ((by simpa [lkRebuildPi] using hreb2 : accE = _) ▸ hacc2))
      have hugt : (0#64 : BitVec 64).ult cnt2 = true := by
        have hp : 0 < cnt2.toNat := Nat.pos_of_ne_zero fun h => hcnt0 (BitVec.eq_of_toNat_eq h)
        simp [BitVec.ult, hp]
      obtain ⟨init, it, rfl, hsub, haddr2, htot3, hm2_pop, hm2_norm⟩ :=
        lkWorldPisPopPrep hcnt0 hlen2 hlt2 htot2 haw.hfit (by sep_ac hm2 :
          (bytes pis (piBs items2 tail2) ⋆ (W.Inv s2 (amIns ext pis rawCap) ⋆ F)) m2)
      have hitLast : W.RealE s2 (.forallE it.nm it.ty it.body it.bi) it.ptr := hit2 it (by simp)
      have hitInit : ∀ x ∈ init, W.RealE s2 (.forallE x.nm x.ty x.body x.bi) x.ptr :=
        fun x hx => hit2 x (List.mem_append_left _ hx)
      let tail3 := Int.toBytes 8 it.ptr.toInt ++ tail2
      have hm2' : (W.Inv s2 (amIns ext pis rawCap) ⋆ (bytes pis (piBs init tail3) ⋆ F)) m2 := by
        sep_ac hm2_norm
      clear hm2; sym => fsteps_nogrp; ftactic =>
      clear hm2_pop; call_spec hBI; refine O.expr_binder_info_ok (Or.inr hitLast) hm2' ?_
      let nbiM : LkBinderInfo :=
        if it.bi == .default && lkHasLooseBVarsInDomain accE 0 strB then .implicit else it.bi
      refine wp_join_state1 (t := i32) (α := σ) (fun _ => nbiM.toU8.setWidth 32) (fun s3 m3 =>
        W.Step s2 s3 ∧ (W.Inv s3 (amIns ext pis rawCap) ⋆ (bytes pis (piBs init tail3) ⋆ F)) m3)
        (fun _ s3 m3 ⟨hst3, hm3⟩ => ?_) (fun _ hJbi => ?_)
      · call_spec hGet; refine O.expr_forall_dom_ok (W.realE_mono hst3 hitLast) hm3 fun domP hdp =>
          ?_
        call_spec hInc; refine W.inc_ok (W.valid_of_realE hdp) hm3 fun s4 m4 hst4 hm4 => ?_
        have hst34 := W.step_trans hst3 hst4; call_spec hUpdBi
        refine O.upd_binding_bi_ok (nbi := nbiM) (W.realE_mono hst34 hitLast)
          (W.realE_mono hst4 hdp) (W.realE_mono hst34 hacc2) hm4 fun acc' s5 m5 hst5 hm5 hres => ?_
        have hst35 := W.step_trans hst34 hst5
        rcases hres with rfl | ⟨_, hacc'M⟩
        · sym => fsteps_nogrp; ftactic =>
          exact lkWorldFreePis hFree haw.pis0 haw.hext (piBs_length htot3) (by sep_ac hm5)
            fun m6 hm6 => hQ0 0#64 s5 m6 (W.step_trans hst2 hst35) hm6 (Or.inl rfl)
        · have hreb3 : lkRebuildPi strB init (.forallE it.nm it.ty accE nbiM) =
              lkExprInferImplicitN e0 num_params.toNat strB := by
            rwa [lkRebuildPi_snoc] at hreb2
          have hdep3 : lkForallDepth (.forallE it.nm it.ty accE nbiM) ≤ lkForallDepth e0 := by
            have h1 := lkForallDepth_rebuildPi strB init (.forallE it.nm it.ty accE nbiM)
            rw [hreb3, lkForallDepth_inferImplicitN] at h1; omega
          fstep ih2 (cnt2 - 1#64, acc', s5, init, tail3, .forallE it.nm it.ty accE nbiM) m5
            (by simp) ⟨W.step_trans hst2 hst35, hsub.symm, by rw [hsub]; simp at hlen2; omega,
              htot3, fun x hx => W.realE_mono hst35 (hitInit x hx), hacc'M, hdep3, hreb3⟩
            (by rw [sep_emp]; sep_ac hm5)
      · by_cases hbi0 : it.bi = .default
        · refine wp_cmp_eq32_true ((lkBinderInfo_toU8_eq0_iff it.bi).mpr hbi0) ?_; call_spec hInDom
          refine hDom hacc2 (by change 0 + lkForallDepth accE < 2 ^ 64; omega) hm2'
            fun indom s3 m3 hst3 hm3 hres => ?_
          rcases hres with rfl | rfl
          · refine wp_cmp_eq32_false (by split <;> decide) ?_
            refine wp_join_state1 (t := i32) (α := BitVec 32) id
              (fun v m' => m' = m3 ∧ v = nbiM.toU8.setWidth 32)
              (fun _ _ _ ⟨hmE, hv⟩ => hmE ▸ hv ▸ hJbi s3 m3 ⟨hst3, hm3⟩) (fun _ hJnd => ?_)
            dsimp only; rw [show BitVec.toNat (0 : BitVec 64) = 0 from rfl]
            cases hind : lkHasLooseBVarsInDomain accE 0 strB
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact wp_cmp_ne32_false rfl (hJnd _ m3 ⟨rfl, by simp [nbiM, hbi0, hind]⟩)
            · simp only [↓reduceIte]
              exact wp_cmp_ne32_true (by decide) (hJnd _ m3 ⟨rfl, by simp [nbiM, hbi0, hind]; rfl⟩)
          · refine wp_cmp_eq32_true rfl ?_; call_spec hDec
            refine W.dec_ok (W.valid_mono hst3 (W.valid_of_realE hacc2)) hm3
              fun _ s4 m4 hst4 hm4 =>
              lkWorldFreePis hFree haw.pis0 haw.hext (piBs_length htot3) (by sep_ac hm4)
                fun m5 hm5 => hQ0 0#64 s4 m5 (W.step_trans hst2 (W.step_trans hst3 hst4)) hm5
                  (Or.inl rfl)
        · have hnbi : nbiM = it.bi := by simp [nbiM, hbi0]
          exact wp_cmp_eq32_false (fun h => hbi0 ((lkBinderInfo_toU8_eq0_iff it.bi).mp h))
            (hnbi ▸ hJbi s2 m2 ⟨W.step_refl s2, hm2'⟩)
    · by_cases hltNp : cnt.toNat < num_params.toNat
      · have hultT : cnt.ult num_params = true := by simp [BitVec.ult, hltNp]
        sym => fsteps_nogrp; ftactic =>
        call_spec hTag; refine O.expr_tag_ok hcurM hmL_inv ?_
        by_cases hfe : lkExprTag curE = 7#32
        · cases curE <;> simp [lkExprTag] at hfe
          rename_i nm ty body bi; dsimp only [lkExprTag]; refine wp_cmp_eq32_true rfl ?_
          refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × Nat × List UInt8)
            (fun a => (a.1, a.2.1, ())) (fun ⟨cap', pis', rawCap', tail'⟩ m' => PiArrWf ext cap'
            pis' cnt rawCap' items tail' ∧ cnt.toNat < cap'.toNat ∧ (W.Inv s (amIns ext pis'
            rawCap') ⋆ bytes pis' (piBs items tail') ⋆ F) m') ?_ ?_
          · rintro _ ⟨cap', pis', rawCap', tail'⟩ m2 ⟨haw', hcntLt', hm2⟩; dsimp only [Blocks.get]
            have htl8 : 8 ≤ tail'.length := by
              have := haw'.hlen; have := haw'.htot; have := haw'.hcap8; omega
            obtain ⟨v0, haddr, hsp⟩ := lkWorldPisPushPrep haw'.hlen htl8 haw'.htot haw'.hfit
              (by sep_ac hm2 : (bytes pis' (piBs items tail') ⋆
                (W.Inv s (amIns ext pis' rawCap') ⋆ F)) m2)
            t_wp_unfold; refine store_cell64_step _ cur hsp haddr fun m3 hm3 => ?_
            let itNew : PiItem := ⟨cur, nm, ty, body, bi⟩
            have hm3' : (bytes pis' (piBs (items ++ [itNew]) (tail'.drop 8)) ⋆
                (W.Inv s (amIns ext pis' rawCap') ⋆ F)) m3 := by
              have := haw'.htot; have := haw'.hfit
              unfold piBs; rw [List.map_append, List.map_singleton, lkWordBuf_eq pis' cur (items.map
                PiItem.ptr) (tail'.drop 8) (by simp [List.length_drop]; omega)]
              simp only [List.length_map]; sep_ac hm3
            have hcnt1 : (cnt + 1#64).toNat = cnt.toNat + 1 :=
              bv64_add1_toNat (by have := haw'.hcapLe; omega)
            wp_op; refine ⟨_, _, hGet _ _ _ _ ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
            refine O.expr_forall_body_ok hcurM (sep_swap12 hm3') fun bp hbodyM => ?_
            have hreb' : lkRebuildPi strB (items ++ [itNew])
                (lkExprInferImplicitN body (num_params.toNat - (cnt + 1#64).toNat) strB) =
                lkExprInferImplicitN e0 num_params.toNat strB := by
              rw [lkRebuildPi_snoc, hcnt1]
              have hsub : num_params.toNat - cnt.toNat = (num_params.toNat - (cnt.toNat + 1)) + 1 :=
                by omega
              rw [hsub, lkExprInferImplicitN] at hrebL; exact hrebL
            exact ih (cap', pis', cnt + 1#64, bp, s, rawCap', items ++ [itNew], tail'.drop 8, body)
              m3 (by simp [lkForallDepth]) ⟨hst, ⟨haw'.pis0, haw'.hext, by simp [haw'.hlen, hcnt1],
              by rw [hcnt1]; omega, haw'.hcapPos, haw'.hcapLe, haw'.hcap8,
                by have := haw'.htot; simp [List.length_drop]; omega, haw'.hfit⟩,
                by rw [hcnt1]; omega, fun x hx => (List.mem_append.mp hx).elim (hitM x) (fun hR =>
                  by simp at hR; subst hR; exact hcurM), hbodyM,
                by simp [lkForallDepth] at hdepL; omega, hreb'⟩ (by rw [sep_emp]; sep_ac hm3')
          · intro _ hJgr
            by_cases hfull : cap = cnt
            · subst hfull; obtain ⟨hncap, huleF, hnewSz, hnewSzNe⟩ :=
                lkStackReallocArith haw.hcapPos (by have := haw.hcapLe; omega)
              let ncap := cap <<< (1 : BitVec 64)
              wp_op; wp_jnz; refine ⟨fun _ => ?_, fun hf => by simp at hf⟩; wp_op
              refine wp_join_state0 (α := Unit) (fun _ mF => mF = mL) (fun _ _ mF hmF => hmF ▸
                lkWorldFreePis hFree haw.pis0 haw.hext hbsLen hmL fun m2 hm2 =>
                  hQ0 0#64 s m2 hst hm2 (Or.inl rfl)) (fun _ hJfail => ?_)
              wp_op; wp_jnz; refine ⟨fun ht => absurd (ht.symm.trans huleF) (by decide),
                fun _ => ?_⟩
              wp_op; wp_jnz
              by_cases hbig : 0x01000000 < ncap.toNat
              · refine ⟨fun _ => hJfail () mL rfl,
                  fun hf => absurd ((bv64_ult_max_t hbig).symm.trans hf) (by decide)⟩
              · refine ⟨fun ht => absurd (ht.symm.trans (bv64_ult_max_f hbig)) (by decide),
                  fun _ => ?_⟩
                wp_op; call_spec hRealloc
                refine W.realloc_ok (AllocMap.insert_self ext pis rawCap) hbsLen hnewSzNe hmL ?_
                rintro np m2 (⟨rfl, hm2⟩ | ⟨newCap, bs', hnp0, hnewLe, _, hfit', hnoneNp, hbsLen',
                  hpre', hm2⟩)
                · sym => fsteps_nogrp; ftactic =>
                  exact lkWorldFreePis hFree haw.pis0 haw.hext hbsLen hm2 fun m3 hm3 =>
                    hQ0 0#64 s m3 hst hm3 (Or.inl rfl)
                · rw [allocMap_erase_insert_self _ _ _ haw.hext] at hnoneNp hm2
                  have hnewLe' : 8 * (2 * cap.toNat) ≤ newCap := by
                    change (ncap <<< (3 : BitVec 64)).toNat ≤ newCap at hnewLe
                    rwa [hnewSz] at hnewLe
                  have hbsEq : bs' = piBs items (bs'.drop (8 * items.length)) := by
                    have := haw.hlen; have := haw.htot
                    unfold piBs; rw [show 8 * items.length = 8 * (items.map PiItem.ptr).length by
                      simp]
                    exact bytes_u64_realloc_eq hpre' (by simp; omega)
                      (by change _ ≤ (ncap <<< (3 : BitVec 64)).toNat; rw [hnewSz]; simp; omega)
                  rw [hbsEq] at hm2
                  fstep hJgr (ncap, np, newCap, bs'.drop (8 * items.length)) m2
                    ⟨⟨hnp0, hnoneNp, haw.hlen, by have := haw.hcapPos; rw [hncap]; omega,
                      by have := haw.hcapPos; rw [hncap]; omega, by omega,
                      by rw [hncap]; exact hnewLe',
                      by have := haw.hlen; rw [List.length_drop, hbsLen']; omega, hfit'⟩,
                      by have := haw.hcapPos; rw [hncap]; omega, hm2⟩
            · have hne : cnt ≠ cap := fun h => hfull h.symm
              fstep hJgr (cap, pis, rawCap, tail) mL
                ⟨haw, Nat.lt_of_le_of_ne haw.hcntLe (fun h => hne (BitVec.eq_of_toNat_eq h)), hmL⟩
        · rw [lkExprInferImplicitN_not_forall hfe] at hrebL
          exact wp_cmp_eq32_false hfe (hBrk () mL ⟨rfl, hrebL⟩)
      · have hultF : cnt.ult num_params = false := by simp [BitVec.ult, hltNp]
        rw [show num_params.toNat - cnt.toNat = 0 by omega, lkExprInferImplicitN] at hrebL
        fstep hBrk () mL ⟨rfl, hrebL⟩
  · exact wp_cmp_ne32_true hfe0 (hJret () m0 ⟨rfl, lkExprInferImplicitN_not_forall hfe0⟩)

public theorem lk_expr_infer_implicit_wp (Γ : Env) (hInferN : Γ.Has "lk_expr_infer_implicit_n"
  lkExprInferImplicitNSpec) : ∀ xs m Q X, lkExprInferImplicitSpec xs m Q X →
      Func.wp Γ lk_expr_infer_implicit.body xs m Q X := by
  rintro ⟨rt, ep, strict, ⟨⟩⟩ m Q X ⟨pool, σ, W, O, hDom, s0, ext, e, F, he, hdep, hm, hQ⟩
  unfold lk_expr_infer_implicit Func.wp lk_expr_infer_implicit_body; call_spec hInferN
  exact ⟨pool, σ, W, O, hDom, s0, ext, e, F, he, hdep, hm, fun r s' m' hst hm' hres =>
    hQ r s' m' hst hm' (by simpa [show (0xFFFFFFFF#64 : BitVec 64).toNat = 0xFFFFFFFF from rfl]
      using hres)⟩

/-! ## 6. `XFree` Theorems -/

public theorem lkExprHasLooseBVarSpec_xfree : lkExprHasLooseBVarSpec.XFree := by xfree
public theorem lkExprIsArrowSpec_xfree : lkExprIsArrowSpec.XFree := by xfree
public theorem lkHasLooseBVarsInDomainSpec_xfree : lkHasLooseBVarsInDomainSpec.XFree := by xfree
public theorem lkExprInferImplicitNSpec_xfree : lkExprInferImplicitNSpec.XFree := by xfree
public theorem lkExprInferImplicitSpec_xfree : lkExprInferImplicitSpec.XFree := by xfree

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgImplicit
