/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.OneLitHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.OneLitCtx
public import LeanQbe.T.Examples.Kissat.Src.Learn
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Large-Clause Branch for `kissat_one_literal_on_conflict_level`
Pure `FC.Head` + `ControlComb` WP proof of the large-clause branch (`h.confl_type ≠ 1#64`)
of `kissat_one_literal_on_conflict_level`, factored into opaque `noncomputable` sub-AST layers
and modular tail, watch-ensure, watch-swap, position-loop, and scan-loop theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Src.Learn
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat`/`BitVec`, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem ol_c0_bit : ∀ j : Fin 32, j.1 < 30 → (0xC0000000#32)[j.1] = false := by decide
private theorem ol_bv32_and_c0_of_lt {x : BitVec 32} (hx : x.toNat < 2 ^ 30) :
    (x &&& 0xC0000000#32) = 0#32 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [BitVec.getElem_and, BitVec.getElem_zero]
  rcases Nat.lt_or_ge i 30 with hlt | hge
  · rw [ol_c0_bit ⟨i, hi⟩ hlt, Bool.and_false]
  · rw [BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hge)),
      Bool.false_and]
private theorem ol_bv64_ne_zero_pos {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)
private theorem ol_bv32_add1 {k : Nat} : BitVec.ofNat 32 k + 1 = BitVec.ofNat 32 (k + 1) :=
  (BitVec.ofNat_add k 1).symm
private theorem ol_bv32_zext64_eq_ofNat (x : BitVec 32) :
    BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, bv32_setWidth64_toNat,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))])
private theorem ol_addr_u32_add (base : BitVec 64) (idx : BitVec 32) (k : Nat) :
    base + (idx.setWidth 64 + BitVec.ofNat 64 k) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (idx.toNat + k)) := by
  congr 1
  change (idx.setWidth 64 + BitVec.ofNat 64 k) * 4#64 = BitVec.ofNat 64 (4 * (idx.toNat + k))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, ol_bv32_zext64_eq_ofNat, BitVec.mul_comm]
private theorem ol_addr_cr3_j (base : BitVec 64) (cref j : BitVec 32) :
    base + (cref.setWidth 64 + 3#64 + j.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (cref.toNat + 3 + j.toNat)) := by
  congr 1
  change (cref.setWidth 64 + 3#64 + j.setWidth 64) * 4#64 =
    BitVec.ofNat 64 (4 * (cref.toNat + 3 + j.toNat))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_add,
    ol_bv32_zext64_eq_ofNat cref, ol_bv32_zext64_eq_ofNat j, BitVec.mul_comm]
private theorem ol_addr_u32_shr1 (base : BitVec 64) (x : BitVec 32) :
    base + (x >>> (1 : Nat)).setWidth 64 * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (x.toNat / 2)) := by
  congr 1
  rw [← Common.bv64_mul4_eq, bv32_setWidth64_toNat, bv32_shr1_toNat]; rfl
private theorem ol_lt_2_cases {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    cases n with
    | zero => exact Or.inr rfl
    | succ m => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 m))
private theorem ol_pos_lt_csz {pos_n csz_val : Nat} (hp : pos_n < 2) (hc : 3 ≤ csz_val) :
    pos_n < csz_val :=
  Nat.lt_of_lt_of_le (Nat.lt_trans hp (by decide : 2 < 3)) hc
private theorem ol_add3_k_lt {a k s n : Nat} (hk : k < s) (h : a + 3 + s ≤ n) : a + 3 + k < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (a + 3)) h
private theorem ol_add2_lt {a s n : Nat} (h : a + 3 + s ≤ n) : a + 2 < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) a)
    (Nat.le_trans (Nat.le_add_right _ s) h)
private theorem ol_sub_succ_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem ol_lt_of_lt_succ_ne {a b : Nat} (h : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne
private theorem ol_2cv_lt31 {cv mv : Nat} (hcv : cv ≤ mv) (hmv : mv < 2 * dimacsBound) :
    2 * cv < 2 ^ 31 - 1 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv)
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv (by decide : 0 < 2)) (by decide))
private theorem ol_getElem_eq_getD {xs : List (BitVec 32)} {i : Nat} (hi : i < xs.length) :
    xs[i]'hi = xs[i]?.getD 0#32 := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
private theorem ol_ite_false {P A B : Prop} [Decidable P] (h : ¬ P) (hb : B) :
    if P then A else B := by
  rw [ite_eq_right h]; exact hb
private theorem ol_list_splice_self {α : Type _} (xs : List α) (off len : Nat) :
    xs.take off ++ (xs.drop off).take len ++ xs.drop (off + len) = xs := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
private theorem ol_pushWatchHdr_self (h : FullHdr) : pushWatchHdr h h.wlen h.wusable = h := by
  have h1 : h.set_wlen h.wlen = h := FullHdr.toBytes_inj (by
    rw [← FullHdr.set_wlen_toBytes, ← FullHdr.slice_wlen]; exact ol_list_splice_self h.toBytes 56 8)
  have h2 : h.set_wusable h.wusable = h := FullHdr.toBytes_inj (by
    rw [← FullHdr.set_wusable_toBytes, ← FullHdr.slice_wusable]
    exact ol_list_splice_self h.toBytes 464 8)
  unfold pushWatchHdr; rw [h1, h2]
private theorem ol_sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rw [sep_assoc] at h; exact h
private theorem ol_sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := by rw [← sep_assoc] at h; exact h
private theorem ol_focus_ar {H A L R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ L ⋆ R) m) : (A ⋆ (H ⋆ (L ⋆ R))) m := by
  rw [sep_comm H A, sep_assoc, sep_assoc] at h; exact h
private theorem ol_unfocus_ar {H A L R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (H ⋆ (L ⋆ R))) m) : (H ⋆ A ⋆ L ⋆ R) m := by
  rw [← sep_assoc, ← sep_assoc, sep_comm A H] at h; exact h
private theorem ol_focus_lvl {H A L R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ L ⋆ R) m) : (L ⋆ ((H ⋆ A) ⋆ R)) m := by
  rw [sep_comm (H ⋆ A) L, sep_assoc] at h; exact h

/-! ## 1. Opaque Context & Hierarchical `noncomputable` Sub-ASTs -/

private noncomputable def updW3 (vs : ArrVals) (wv ws wso : List (BitVec 32)) : ArrVals :=
  { vs with watch_vec := wv, watch_stk := ws, wsort := wso }
private noncomputable def updAr (vs : ArrVals) (ar : List (BitVec 32)) : ArrVals :=
  { vs with arena := ar }
private noncomputable def updW2 (vs : ArrVals) (wv ws : List (BitVec 32)) : ArrVals :=
  { vs with watch_vec := wv, watch_stk := ws }
private def OlEnv (Γ : Env) (F : OneLitExtraFrame) : Prop :=
  ((∀ hp h₁ h₂, OneLitFrameInv h₁ h₂ → F hp h₁ = F hp h₂) ∧
   (∀ a m Q X, oneLitDefragSpecWith F a m Q X → Γ "kissat_defrag_vectors" [i64] [] a m Q X) ∧
   (∀ a m Q X, oneLitDetSpecWith F a m Q X →
     Γ "kissat_determine_new_level" [i64, i64] [i64] a m Q X) ∧
   (∀ a m Q X, oneLitBtSpecWith F a m Q X →
     Γ "kissat_backtrack_after_conflict" [i64, i64] [] a m Q X)) ∧
  ((∀ a m Q X, oneLitAsgnSpecWith F a m Q X →
     Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X) ∧
   (∀ a m Q X, oneLitUnwSpecWith F a m Q X →
     Γ "kissat_unwatch_large" [i64, i32, i32] [] a m Q X) ∧
   (∀ a m Q X, oneLitPushSpecWith F a m Q X →
     Γ "kissat_push_watch" [i64, i32, i32, i32, i32] [.bool] a m Q X))
private def OlLargeCtx (F0 : CNF Nat) (F_cur : List (List Nat)) (cut csz_val : Nat)
    (h : FullHdr) (vs : ArrVals) (cref : BitVec 32) : Prop :=
  ((OneLitLengthsOk h vs ∧ LearnCutCoreInvW F0 F_cur cut h vs ∧
    SparseWatchLargePairs0 h vs ∧ LearnConflictOkCut F_cur cut h vs) ∧
   (h.confl_type ≠ 1#64 ∧ h.confl_ref.toNat ∈ arenaClauseRefs h vs.arena ∧
    arenaClauseGarb vs.arena h.confl_ref.toNat = false ∧
    (∀ l ∈ arenaClauseLits vs.arena h.confl_ref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8))) ∧
  ((cref.toNat = h.confl_ref.toNat ∧ cref.toNat < 2 ^ 31 - 1 ∧
    csz_val = arenaClauseSize vs.arena cref.toNat ∧ 3 ≤ csz_val) ∧
   (cref.toNat + 3 + csz_val ≤ h.arena_len.toNat ∧ csz_val < 2 ^ 32 ∧
    ∀ q < csz_val,
      let l := vs.arena[cref.toNat + 3 + q]?.getD 0#32
      l.toNat ∈ arenaClauseLits vs.arena cref.toNat ∧ l.toNat < 2 * h.cur_vars.toNat ∧
      (vs.level[l.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat))
private def OlWJoinInv (F_cur : List (List Nat)) (hp : BitVec 64) (h_in : FullHdr)
    (vs_in : ArrVals) (F : OneLitExtraFrame) (R : Mem 64 → Prop)
    (wl wu : BitVec 64) (wv ws wso : List (BitVec 32)) (m : Mem 64) : Prop :=
  let h_d := pushWatchHdr h_in wl wu
  let vs_d := updW3 vs_in wv ws wso
  OneLitLengthsOk h_d vs_d ∧
  SparseWatchesInv F_cur h_d vs_d.arena vs_d.watch_vec vs_d.watch_stk ∧
  SparseWatchLargePairs0 h_d vs_d ∧
  (OneLitMem hp h_d vs_d ⋆ (F hp h_d ⋆ R)) m
private def OlPosLoopInv (F0 : CNF Nat) (F_cur : List (List Nat)) (cut1 csz_val : Nat)
    (hp clvlv : BitVec 64) (cref : BitVec 32) (h h1 : FullHdr) (vs vs1 : ArrVals)
    (F : OneLitExtraFrame) (R : Mem 64 → Prop)
    (pos_n : Nat) (h_c : FullHdr) (vs_c : ArrVals) (m_c : Mem 64) : Prop :=
  pos_n ≤ 2 ∧
  OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_c vs vs1 vs_c ∧
  (OneLitMem hp h_c vs_c ⋆ (F hp h_c ⋆ R)) m_c
private noncomputable def olArCr3LdAst (ar_ptr : BitVec 64) (cref jv : BitVec 32)
    (k : BitVec 32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var cref, ())) fun p0 =>
  .let_ (Op.mk (.add i64) (.var p0.fst, .imm 3, ())) fun p1 =>
  .let_ (Op.mk (.zext 32 64) (.var jv, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var p1.fst, .var p2.fst, ())) fun p3 =>
  .let_ (Op.mk (.mul i64) (.var p3.fst, .imm 4, ())) fun p4 =>
  .let_ (Op.mk (.add i64) (.var ar_ptr, .var p4.fst, ())) fun p5 =>
  .load i32 (.var p5.fst) k
private noncomputable def olLvlShr1LdAst (lvl_ptr : BitVec 64) (lit : BitVec 32)
    (k : BitVec 32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.lshr i32) (.var lit, .imm 1, ())) fun p0 =>
  .let_ (Op.mk (.zext 32 64) (.var p0.fst, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var lvl_ptr, .var p2.fst, ())) fun p3 =>
  .load i32 (.var p3.fst) k
private noncomputable def olCheckWspace2Ast (hp : BitVec 64) (e₁ e₂ : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm 40, ())) fun p1 =>
  .load i64 (.var p1.fst) fun ld1 =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 56, ())) fun p2 =>
  .load i64 (.var p2.fst) fun ld2 =>
  .let_ (Op.mk (.sub i64) (.var ld1, .var ld2, ())) fun p3 =>
  .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p3.fst, .imm 2, ())) fun p4 =>
  .jnz (.var p4.fst) e₁ e₂
private noncomputable def olOomRet2Ast (hp : BitVec 64) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm 760, ())) fun p =>
  .store (t := i64) (.imm 1) (.var p.fst) (.ret (.imm 2#64, ()))
private noncomputable def oneLitLargeTailAst (hp jlvlv : BitVec 64)
    (forcedv cref : BitVec 32) : Expr Val Cont [i64] :=
  .call (as := [i64, i64]) (bs := [i64]) "kissat_determine_new_level"
    (.var hp, .var jlvlv, ()) fun p =>
  .call (as := [i64, i64]) (bs := []) "kissat_backtrack_after_conflict"
    (.var hp, .var p.fst, ()) fun _ =>
  .let_ (Op.mk (.trunc 64 32) (.var jlvlv, ())) fun p_1 =>
  .call (as := [i64, i32, i32, i32]) (bs := []) "kissat_assign_at_level"
    (.var hp, .var forcedv, .var cref, .var p_1.fst, ()) fun _ =>
  .ret (.imm 1#64, ())
private noncomputable def oneLitEnsure2Ast (hp : BitVec 64) (Jd : Cont []) :
    Expr Val Cont [i64] :=
  olCheckWspace2Ast hp
    (.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ =>
        olCheckWspace2Ast hp (olOomRet2Ast hp) (.jump Jd ())) Blocks.nil)
      fun Js =>
        .let_ (Op.mk (.add i64) (.var hp, .imm 464, ())) fun p_53 =>
        .load i64 (.var p_53.fst) fun ld =>
        .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ld, .imm 0, ())) fun p_54 =>
        .jnz (.var p_54.fst)
          (.call (as := [i64]) (bs := []) "kissat_defrag_vectors" (.var hp, ())
            fun _ => .jump Js.fst ())
          (.jump Js.fst ()))
    (.jump Jd ())
private noncomputable def oneLitSwap2StoresAst (ar_ptr : BitVec 64)
    (cref lit_pos high_lit posv hpv : BitVec 32) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var cref, ())) fun p =>
  .let_ (Op.mk (.add i64) (.var p.fst, .imm 3, ())) fun p =>
  .let_ (Op.mk (.zext 32 64) (.var posv, ())) fun p_42 =>
  .let_ (Op.mk (.add i64) (.var p.fst, .var p_42.fst, ())) fun p =>
  .let_ (Op.mk (.mul i64) (.var p.fst, .imm 4, ())) fun p =>
  .let_ (Op.mk (.add i64) (.var ar_ptr, .var p.fst, ())) fun p =>
  .store (t := i32) (.var high_lit) (.var p.fst)
    (.let_ (Op.mk (.zext 32 64) (.var cref, ())) fun p =>
     .let_ (Op.mk (.add i64) (.var p.fst, .imm 3, ())) fun p =>
     .let_ (Op.mk (.zext 32 64) (.var hpv, ())) fun p_43 =>
     .let_ (Op.mk (.add i64) (.var p.fst, .var p_43.fst, ())) fun p =>
     .let_ (Op.mk (.mul i64) (.var p.fst, .imm 4, ())) fun p =>
     .let_ (Op.mk (.add i64) (.var ar_ptr, .var p.fst, ())) fun p =>
     .store (t := i32) (.var lit_pos) (.var p.fst) k)
private noncomputable def oneLitSwapPushAst (hp ar_ptr : BitVec 64)
    (cref lit_pos high_lit posv hpv oth : BitVec 32) (Js_out : Cont []) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.and i32) (.var oth, .imm 2147483647, ())) fun p_50 =>
  .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
    (.var hp, .var high_lit, .var p_50.fst, .var cref, .imm 2, ()) fun p_51 =>
  .jnz (.var p_51.fst)
    (oneLitSwap2StoresAst ar_ptr cref lit_pos high_lit posv hpv
      (.call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
        (.var hp, .var lit_pos, .var cref, ()) fun _ => .jump Js_out ()))
    (olOomRet2Ast hp)
private noncomputable def oneLitLargeSwapAst (hp ar_ptr : BitVec 64)
    (cref lit_pos high_lit posv hpv : BitVec 32) (Js_out : Cont []) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var hpv, .imm 1, ())) fun p_41 =>
  .jnz (.var p_41.fst)
    (.let_ (Op.mk (.zext 32 64) (.var cref, ())) fun p_42 =>
     .let_ (Op.mk (.add i64) (.var p_42.fst, .imm 3, ())) fun p_43 =>
     .let_ (Op.mk (.xor i32) (.var posv, .imm 1, ())) fun p_44 =>
     .let_ (Op.mk (.zext 32 64) (.var p_44.fst, ())) fun p_45 =>
     .let_ (Op.mk (.add i64) (.var p_43.fst, .var p_45.fst, ())) fun p_46 =>
     .let_ (Op.mk (.mul i64) (.var p_46.fst, .imm 4, ())) fun p_47 =>
     .let_ (Op.mk (.add i64) (.var ar_ptr, .var p_47.fst, ())) fun p_48 =>
     .load i32 (.var p_48.fst) fun oth =>
     .group (sig := [[]])
       (fun _ => Blocks.cons (fun _ =>
         oneLitSwapPushAst hp ar_ptr cref lit_pos high_lit posv hpv oth Js_out) Blocks.nil)
       fun Js => oneLitEnsure2Ast hp Js.fst)
    (oneLitSwap2StoresAst ar_ptr cref lit_pos high_lit posv hpv (.jump Js_out ()))
private noncomputable def oneLitPosJIterAst (ar_ptr lvl_ptr : BitVec 64)
    (cref hlv hpv jv : BitVec 32) (Js_1 : Cont [i32, i32, i32]) : Expr Val Cont [i64] :=
  olArCr3LdAst ar_ptr cref jv fun ld_c =>
  olLvlShr1LdAst lvl_ptr ld_c fun ld_cl =>
  .group (sig := [[i32, i32]])
    (fun _ => Blocks.cons (fun p_hl =>
      .let_ (Op.mk (.add i32) (.var jv, .imm 1, ())) fun p_j =>
      .jump Js_1 (.var p_hl.fst, .var p_hl.snd.fst, .var p_j.fst, ())) Blocks.nil)
    fun Js_hl =>
    .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var ld_cl, .var hlv, ())) fun p_g =>
    .jnz (.var p_g.fst)
      (.jump Js_hl.fst (.var ld_cl, .var jv, ())) (.jump Js_hl.fst (.var hlv, .var hpv, ()))
private noncomputable def oneLitPosAfterJAst (hp ar_ptr : BitVec 64)
    (cref lit_pos posv hpv : BitVec 32) (Js : Cont [i32]) : Expr Val Cont [i64] :=
  .group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      .let_ (Op.mk (.add i32) (.var posv, .imm 1, ())) fun p_n =>
      .jump Js (.var p_n.fst, ())) Blocks.nil)
    fun Js_inc =>
    .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var hpv, .var posv, ())) fun p_15 =>
    .jnz (.var p_15.fst)
      (olArCr3LdAst ar_ptr cref hpv fun ld_2 =>
       .group (sig := [[]])
         (fun _ => Blocks.cons (fun _ => .jump Js_inc.fst ()) Blocks.nil)
         fun Js_sw =>
         oneLitLargeSwapAst hp ar_ptr cref lit_pos ld_2 posv hpv Js_sw.fst)
      (.jump Js_inc.fst ())
private noncomputable def oneLitPosBodyAst (hp ar_ptr lvl_ptr : BitVec 64)
    (cref csz posv : BitVec 32) (Js : Cont [i32]) : Expr Val Cont [i64] :=
  olArCr3LdAst ar_ptr cref posv fun ld =>
  olLvlShr1LdAst lvl_ptr ld fun ld_1 =>
  .let_ (Op.mk (.add i32) (.var posv, .imm 1, ())) fun p_12 =>
  .group (sig := [[i32, i32, i32]])
    (fun Js_1 => Blocks.cons (fun p_13 =>
      .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p_13.snd.snd.fst, .var csz, ())) fun p_14 =>
      .jnz (.var p_14.fst)
        (oneLitPosJIterAst ar_ptr lvl_ptr cref p_13.fst p_13.snd.fst p_13.snd.snd.fst Js_1.fst)
        (oneLitPosAfterJAst hp ar_ptr cref ld posv p_13.snd.fst Js)) Blocks.nil)
    fun Js_1 => .jump Js_1.fst (.var ld_1, .var posv, .var p_12.fst, ())
private noncomputable def oneLitLargePosLoopAst (hp ar_ptr lvl_ptr jlvlv cntv : BitVec 64)
    (cref csz forcedv : BitVec 32) : Expr Val Cont [i64] :=
  .group (sig := [[i32]])
    (fun Js => Blocks.cons (fun p =>
      .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p.fst, .imm 2, ())) fun p_1 =>
      .jnz (.var p_1.fst)
        (oneLitPosBodyAst hp ar_ptr lvl_ptr cref csz p.fst Js.fst)
        (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var cntv, .imm 1, ())) fun p =>
         .jnz (.var p.fst) (.ret (.imm 0, ()))
           (oneLitLargeTailAst hp jlvlv forcedv cref))) Blocks.nil)
    fun Js => .jump Js.fst (.imm 0, ())
private noncomputable def oneLitPostScanAst (hp ar_ptr lvl_ptr clvlv jlvlv cntv : BitVec 64)
    (cref csz forcedv : BitVec 32) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var clvlv, .imm 0, ())) fun p_17 =>
  .jnz (.var p_17.fst) (.ret (.imm 20, ()))
    (.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ =>
        oneLitLargePosLoopAst hp ar_ptr lvl_ptr jlvlv cntv cref csz forcedv) Blocks.nil)
      fun Js =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 160, ())) fun p_18 =>
      .load i64 (.var p_18.fst) fun ld =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var clvlv, .var ld, ())) fun p_19 =>
      .jnz (.var p_19.fst)
        (.call (as := [i64, i64]) (bs := []) "kissat_backtrack_after_conflict"
          (.var hp, .var clvlv, ()) fun _ => .jump Js.fst ())
        (.jump Js.fst ()))
private noncomputable def oneLitScanDispatchAst (clvlv jlvlv cntv ll : BitVec 64)
    (forcedv li iv : BitVec 32) (Js : Cont [i64, i64, i64, i32, i32]) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i64, i64, i32]])
    (fun _ => Blocks.cons (fun p1 =>
      .let_ (Op.mk (.add i32) (.var iv, .imm 1, ())) fun p_18 =>
      .jump Js (.var p1.fst, .var p1.snd.fst, .var p1.snd.snd.fst,
        .var p1.snd.snd.snd.fst, .var p_18.fst, ())) Blocks.nil)
    fun Js1 =>
    .group (sig := [[]])
      (fun _ => Blocks.cons (fun _ =>
        .group (sig := [[i64]])
          (fun _ => Blocks.cons (fun p_19 =>
            .jump Js1.fst (.var ll, .var p_19.fst, .imm 1, .var li, ())) Blocks.nil)
          fun Jjl =>
          .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var cntv, .imm 0, ())) fun p0 =>
          .jnz (.var p0.fst) (.jump Jjl.fst (.imm 0, ())) (.jump Jjl.fst (.var clvlv, ())))
        Blocks.nil)
      fun Jif =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var cntv, .imm 0, ())) fun p_18 =>
      .jnz (.var p_18.fst) (.jump Jif.fst ())
        (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ll, .var clvlv, ())) fun p_19 =>
         .jnz (.var p_19.fst) (.jump Jif.fst ())
           (.group (sig := [[i64, i64]])
             (fun _ => Blocks.cons (fun p =>
               .jump Js1.fst (.var clvlv, .var p.fst, .var p.snd.fst, .var forcedv, ())) Blocks.nil)
             fun Js2 =>
             .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var ll, .var clvlv, ())) fun p_20 =>
             .jnz (.var p_20.fst)
               (.group (sig := [[i64]])
                 (fun _ => Blocks.cons (fun p =>
                   .let_ (Op.mk (.add i64) (.var cntv, .imm 1, ())) fun p_21 =>
                   .jump Js2.fst (.var p.fst, .var p_21.fst, ())) Blocks.nil)
                 fun Jj =>
                 .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var clvlv, .var jlvlv, ())) fun p_21 =>
                 .jnz (.var p_21.fst) (.jump Jj.fst (.var ll, ())) (.jump Jj.fst (.var jlvlv, ())))
               (.group (sig := [[i64]])
                 (fun _ => Blocks.cons (fun p =>
                   .jump Js2.fst (.var p.fst, .var cntv, ())) Blocks.nil)
                 fun Jj =>
                 .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ll, .var jlvlv, ())) fun p_21 =>
                 .jnz (.var p_21.fst) (.jump Jj.fst (.var ll, ()))
                   (.jump Jj.fst (.var jlvlv, ())))))
private noncomputable def oneLitScanBodyAst (ar_ptr lvl_ptr : BitVec 64) (cref : BitVec 32)
    (clvlv jlvlv cntv : BitVec 64) (forcedv iv : BitVec 32)
    (Js : Cont [i64, i64, i64, i32, i32]) : Expr Val Cont [i64] :=
  olArCr3LdAst ar_ptr cref iv fun ld_6 =>
  olLvlShr1LdAst lvl_ptr ld_6 fun ld =>
  .let_ (Op.mk (.zext 32 64) (.var ld, ())) fun p =>
  oneLitScanDispatchAst clvlv jlvlv cntv p.fst forcedv ld_6 iv Js
private noncomputable def oneLitScanLoopAst (hp ar_ptr lvl_ptr : BitVec 64)
    (cref csz : BitVec 32) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i64, i64, i32, i32]])
    (fun Js => Blocks.cons (fun p_15 =>
      .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p_15.snd.snd.snd.snd.fst, .var csz, ()))
        fun p_16 =>
      .jnz (.var p_16.fst)
        (oneLitScanBodyAst ar_ptr lvl_ptr cref p_15.fst p_15.snd.fst p_15.snd.snd.fst
          p_15.snd.snd.snd.fst p_15.snd.snd.snd.snd.fst Js.fst)
        (oneLitPostScanAst hp ar_ptr lvl_ptr p_15.fst p_15.snd.fst p_15.snd.snd.fst
          cref csz p_15.snd.snd.snd.fst)) Blocks.nil)
    fun Js => .jump Js.fst (.imm 0, .imm 0, .imm 0, .imm 4294967295, .imm 0, ())
private noncomputable def oneLitLargeEntryAst (hp ar_ptr lvl_ptr : BitVec 64) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm 176, ())) fun p_5 =>
  .load i64 (.var p_5.fst) fun ld_3 =>
  .let_ (Op.mk (.trunc 64 32) (.var ld_3, ())) fun p_6 =>
  .let_ (Op.mk (.zext 32 64) (.var p_6.fst, ())) fun p_7 =>
  .let_ (Op.mk (.add i64) (.var p_7.fst, .imm 3, ())) fun p_8 =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 48, ())) fun p_9 =>
  .load i64 (.var p_9.fst) fun ld_4 =>
  .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var p_8.fst, .var ld_4, ())) fun p_10 =>
  .jnz (.var p_10.fst) (.ret (.imm 2, ()))
    (.let_ (Op.mk (.zext 32 64) (.var p_6.fst, ())) fun p_11 =>
     .let_ (Op.mk (.add i64) (.var p_11.fst, .imm 2, ())) fun p_12 =>
     .let_ (Op.mk (.mul i64) (.var p_12.fst, .imm 4, ())) fun p_13 =>
     .let_ (Op.mk (.add i64) (.var ar_ptr, .var p_13.fst, ())) fun p_14 =>
     .load i32 (.var p_14.fst) fun ld_5 =>
     oneLitScanLoopAst hp ar_ptr lvl_ptr p_6.fst ld_5)
private noncomputable def oneLitBinBranchAst (hp lvl_ptr ar_ptr : BitVec 64) :
    Expr Val Cont [i64] :=
  exprJnzT <| exprLetK [.bool] (true, ()) <| exprLoadK i64 1#64 <|
    exprLetK [i64] (hp + 528#64, ()) <| exprLoadK i64 ar_ptr <|
    exprLetK [i64] (hp + 112#64, ()) <| exprLoadK i64 lvl_ptr <|
    exprLetK [i64] (hp + 80#64, ()) <|
    kissat_one_literal_on_conflict_level_body Val Cont (hp, ())
private noncomputable def oneLitTopAst (hp : BitVec 64) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm 80, ())) fun p_1 =>
  .load i64 (.var p_1.fst) fun ld =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 112, ())) fun p_2 =>
  .load i64 (.var p_2.fst) fun ld_1 =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 528, ())) fun p_3 =>
  .load i64 (.var p_3.fst) fun ld_2 =>
  .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var ld_2, .imm 1, ())) fun p_4 =>
  .jnz (.var p_4.fst) (oneLitBinBranchAst hp ld ld_1) (oneLitLargeEntryAst hp ld_1 ld)
private theorem oneLit_body_eq (hp : BitVec 64) :
    kissat_one_literal_on_conflict_level_body Val Cont (hp, ()) = oneLitTopAst hp :=
  rfl

/-! ## 2. `O(1)` Head-Step Combinators, Bounds & Dispatch Helpers -/

section HeadComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
private theorem ol_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)
private theorem ol_st_hdr {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.fst) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'
private theorem ol_ld_ar_cr2 {base : BitVec 64} {xs : List (BitVec 32)} {cref : BitVec 32}
    {R : Mem 64 → Prop} {k : BitVec 32 → Expr Val Cont rs}
    (hlt : cref.toNat + 2 < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[cref.toNat + 2]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var cref, ())) fun p0 =>
      .let_ (Op.mk (.add i64) (.var p0.fst, .imm 2, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var base, .var p2.fst, ())) fun p3 =>
      .load i32 (.var p3.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ol_addr_u32_add base cref 2) hlt hm hk
private theorem ol_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ol_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ol_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem ol_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem ol_join_pure {ts : List Ty}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (P : α → Prop)
    (hbody : ∀ (J : Cont ts) (st : α), P st →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st)) m)
    (hentry : ∀ (J : Cont ts), (∀ st, P st → J (proj st) m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_join_state proj (fun st m' => m' = m ∧ P st)
    (fun J st _ ⟨hm, hp⟩ => hm ▸ hbody J st hp)
    (fun J hJ => hentry J fun st hp => hJ st m ⟨rfl, hp⟩)
private theorem ol_join_pure0 {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : Prop)
    (hbody : ∀ (J : Cont []), P → wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  ol_join_pure (α := Unit) (fun _ => ()) (fun _ => P)
    (fun J _ hp => hbody J hp) (fun J hJ => hentry J (hJ ()))
private theorem ol_join_pure1 {t : Ty}
    {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (P : Val t → Prop)
    (hbody : ∀ (J : Cont [t]) (v : Val t), P v →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (hentry : ∀ (J : Cont [t]), (∀ v, P v → J (v, ()) m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  ol_join_pure (fun v : Val t => (v, ())) P hbody hentry

end HeadComb

private theorem ol_ld_ar_cr3 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 32)} {cref j : BitVec 32}
    {jn : Nat} {R : Mem 64 → Prop} {k : BitVec 32 → Expr Val Cont [i64]}
    (hj : j.toNat = jn) (hlt : cref.toNat + 3 + jn < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[cref.toNat + 3 + jn]'hlt)) m) :
    wp Γ Q X (olArCr3LdAst base cref j k) m := by
  dsimp only [olArCr3LdAst]
  exact head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (hj ▸ ol_addr_cr3_j base cref j) hlt hm hk
private theorem ol_ld_lvl_shr1 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 32)} {lit : BitVec 32}
    {R : Mem 64 → Prop} {k : BitVec 32 → Expr Val Cont [i64]}
    (hlt : lit.toNat / 2 < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[lit.toNat / 2]'hlt)) m) :
    wp Γ Q X (olLvlShr1LdAst base lit k) m := by
  dsimp only [olLvlShr1LdAst]
  exact head_wp_lshr_imm (c := 1) rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ol_addr_u32_shr1 base lit) hlt hm hk
private theorem ol_check_wspace2_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {e₁ e₂ : Expr Val Cont [i64]}
    (hm : (Eq (h.At hp) ⋆ R) m) (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (olCheckWspace2Ast hp e₁ e₂) m := by
  dsimp only [olCheckWspace2Ast]
  exact ol_ld_hdr (by decide) (FullHdr.slice_wcap h) hm <|
    ol_ld_hdr (by decide) (FullHdr.slice_wlen h) hm <|
    head_wp_sub rfl rfl <| head_wp_cmp_ult rfl rfl <|
    head_wp_jnz rfl (fun _ => hT) (fun _ => hF)
private theorem ol_oom_ret2_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h h_i : FullHdr} {vs vs_i : ArrVals}
    {F : OneLitExtraFrame} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m_i : Mem 64}
    (hF : ∀ hp h₁ h₂, OneLitFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    (hpost : OneLitConflPost F0 F_cur h (h_i.set_oom 1#64) vs vs_i 2#64)
    (hm : (OneLitMem hp h_i vs_i ⋆ (F hp h_i ⋆ R)) m_i)
    (hQ : OneLitPostF F0 F_cur hp h vs F R Q) :
    wp Γ Q X (olOomRet2Ast hp) m_i := by
  dsimp only [olOomRet2Ast]
  exact ol_st_hdr (by decide) (FullHdr.slice_oom h_i) (FullHdr.set_oom_toBytes h_i 1#64)
    (ol_sep_assoc_r hm) fun m' hm' =>
    head_wp_ret rfl <| hQ 2#64 (h_i.set_oom 1#64) vs_i m' hpost (by
      dsimp only [OneLitMem]
      rw [← hF hp h_i (h_i.set_oom 1#64) ⟨rfl, rfl, rfl, rfl, rfl⟩,
        ← ArrSet.congr_hdr (h := h_i) (h' := h_i.set_oom 1#64) rfl]
      exact ol_sep_assoc_l hm')
private theorem ol_swap2Stores_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 32)} {cref lit_pos high_lit posv hpv : BitVec 32}
    {pos_n hp_n : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hpos : posv.toNat = pos_n) (hhp : hpv.toNat = hp_n)
    (hpos_bd : cref.toNat + 3 + pos_n < xs.length) (hhp_bd : cref.toNat + 3 + hp_n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base ((xs.set (cref.toNat + 3 + pos_n) high_lit).set
        (cref.toNat + 3 + hp_n) lit_pos) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (oneLitSwap2StoresAst base cref lit_pos high_lit posv hpv k) m := by
  dsimp only [oneLitSwap2StoresAst]
  exact head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (hpos ▸ ol_addr_cr3_j base cref posv) hpos_bd hm
      fun _ hm1 =>
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (hhp ▸ ol_addr_cr3_j base cref hpv)
      (List.length_set.symm ▸ hhp_bd) hm1 hk
private theorem ol_off3_bds {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut1 csz_val idx_n : Nat} {h_c : FullHdr} {vs_c : ArrVals} {cref : BitVec 32}
    (hlen : OneLitLengthsOk h_c vs_c) (hw : LearnCutCoreInvW F0 F_cur cut1 h_c vs_c)
    (href : cref.toNat ∈ arenaClauseRefs h_c vs_c.arena)
    (hng : arenaClauseGarb vs_c.arena cref.toNat = false)
    (hsz : arenaClauseSize vs_c.arena cref.toNat = csz_val)
    (hidx_lt : idx_n < csz_val)
    (hcsz_bd : cref.toNat + 3 + csz_val ≤ h_c.arena_len.toNat) :
    cref.toNat + 3 + idx_n < vs_c.arena.length ∧
    (vs_c.arena[cref.toNat + 3 + idx_n]?.getD 0#32).toNat < 2 * h_c.cur_vars.toNat ∧
    (vs_c.arena[cref.toNat + 3 + idx_n]?.getD 0#32).toNat / 2 < vs_c.level.length := by
  have har_bd : cref.toNat + 3 + csz_val ≤ vs_c.arena.length :=
    Nat.le_trans hcsz_bd (hlen.arena_len_arr.symm ▸ hlen.arena_len_le)
  have hbd : cref.toNat + 3 + idx_n < vs_c.arena.length := ol_add3_k_lt hidx_lt har_bd
  have hm : (vs_c.arena[cref.toNat + 3 + idx_n]?.getD 0#32).toNat ∈
      arenaClauseLits vs_c.arena cref.toNat :=
    mem_arenaClauseLits (hsz.symm ▸ hidx_lt) hbd
  have hlt := hw.arena.lits_lt cref.toNat href hng _ hm
  exact ⟨hbd, hlt,
    hlen.level_len.symm ▸ Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hlt) hlen.cur_vars_le⟩
private theorem ol_arena_lits_ne_of_nodup {ar : List (BitVec 32)} {cref i j : Nat}
    (hnd : ((arenaClauseLits ar cref).map (· / 2)).Nodup)
    (hbd : cref + 3 + arenaClauseSize ar cref ≤ ar.length)
    (hi : i < arenaClauseSize ar cref) (hj : j < arenaClauseSize ar cref) (hne : i ≠ j) :
    (ar[cref + 3 + i]?.getD 0#32).toNat ≠ (ar[cref + 3 + j]?.getD 0#32).toNat := by
  intro heq; apply hne
  have hlen : ((arenaClauseLits ar cref).map (· / 2)).length = arenaClauseSize ar cref := by
    unfold arenaClauseLits
    rw [List.length_map, List.length_map, List.length_take, List.length_drop,
      Nat.min_eq_left (Nat.le_sub_of_add_le' hbd)]
  have hg : ∀ (k : Nat) (hk : k < arenaClauseSize ar cref),
      ((arenaClauseLits ar cref).map (· / 2))[k]'(hlen.symm ▸ hk) =
        (ar[cref + 3 + k]?.getD 0#32).toNat / 2 := fun k hk => by
    have h1 : k < (arenaClauseLits ar cref).length := by
      rw [← List.length_map (f := (· / 2)), hlen]; exact hk
    rw [List.getElem_map]
    have h2 : (arenaClauseLits ar cref)[k]'h1 = (ar[cref + 3 + k]?.getD 0#32).toNat := by
      unfold arenaClauseLits at h1 ⊢
      rw [List.getElem_map, List.getElem_take, List.getElem_drop,
        List.getElem?_eq_getElem (ol_add3_k_lt hk hbd), Option.getD_some]
    rw [h2]
  exact (List.Nodup.getElem_inj hnd (hi := hlen.symm ▸ hi) (hj := hlen.symm ▸ hj)).mp
    (by rw [hg i hi, hg j hj, heq])
private theorem oneLit_large_ret20_post {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals}
    (hlen : OneLitLengthsOk h vs) (hw : LearnCutCoreInvW F0 F_cur cut h vs)
    (hunsat : F0.Unsat) :
    OneLitConflPost F0 F_cur h h vs vs 20#64 :=
  { cfg_eq := rfl, lengths := hlen, ret_cases := Or.inr (Or.inr (Or.inr rfl)),
    cur_vars_eq := rfl, arena_len_eq := rfl, fuel_eq := rfl, probing_eq := rfl,
    tmp_len_eq := rfl, min_clr_len_eq := rfl, extend_len_eq := rfl,
    cur_level_le := Nat.le_refl _, arena_refs_eq := rfl, first_reducible_eq := rfl,
    on_20 := fun _ => ⟨hunsat, hw.toLearnOtfsCoreInvW, rfl⟩,
    on_1 := fun hc => by cases hc
    on_2 := fun hc => by cases hc
    on_0 := fun hc => by cases hc }
private theorem oneLit_large_ret0_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut1 csz_val : Nat} {cref : BitVec 32} {clvlv : BitVec 64}
    {h h1 h_cur : FullHdr} {vs vs1 vs_cur : ArrVals}
    (hbin : h.confl_type ≠ 1#64) (hobt : OneLitBtInv F0 F_cur h h1 vs vs1 cut1 clvlv.toNat)
    (hcref_eq : cref.toNat = h.confl_ref.toNat)
    (hpi : OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_cur vs vs1 vs_cur)
    (hcl_pos : 0 < clvlv.toNat) (hcl_le : clvlv.toNat ≤ h.cur_level.toNat) :
    OneLitConflPost F0 F_cur h h_cur vs vs_cur 0#64 :=
  { cfg_eq := hpi.cfg_eq, lengths := hpi.len, ret_cases := Or.inl rfl,
    cur_vars_eq := hpi.cv, arena_len_eq := hpi.al, fuel_eq := hpi.fuel,
    probing_eq := hpi.prob, tmp_len_eq := hpi.tl, min_clr_len_eq := hpi.mcl,
    extend_len_eq := hpi.el, cur_level_le := hpi.cl.symm ▸ hcl_le,
    arena_refs_eq := hpi.refs_eq, first_reducible_eq := hpi.fr,
    on_20 := fun hc => by cases hc
    on_1 := fun hc => by cases hc
    on_2 := fun hc => by cases hc
    on_0 := fun _ => ⟨cut1, hpi.te.symm ▸ hobt.hw1.cut_le, hpi.hw, hpi.cl.symm ▸ hcl_pos,
      oneLit_large_exit0_confl hbin hobt hcref_eq hpi, fun _ => hpi.lp0⟩ }
private theorem ol_pos_j_dispatch_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hlv hpv jv ld_cl : BitVec 32} {Js_1 : Cont [i32, i32, i32]}
    (h1 : Js_1 (ld_cl, jv, jv + 1, ()) m) (h2 : Js_1 (hlv, hpv, jv + 1, ()) m) :
    wp Γ Q X (.group (sig := [[i32, i32]])
      (fun _ => Blocks.cons (fun p_hl =>
        .let_ (Op.mk (.add i32) (.var jv, .imm 1, ())) fun p_j =>
        .jump Js_1 (.var p_hl.fst, .var p_hl.snd.fst, .var p_j.fst, ())) Blocks.nil)
      fun Js_hl =>
      .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var ld_cl, .var hlv, ())) fun p_g =>
      .jnz (.var p_g.fst)
        (.jump Js_hl.fst (.var ld_cl, .var jv, ()))
        (.jump Js_hl.fst (.var hlv, .var hpv, ()))) m :=
  ol_join_pure (fun st : BitVec 32 × BitVec 32 => (st.1, st.2, ()))
    (fun st => Js_1 (st.1, st.2, jv + 1, ()) m)
    (fun _ _ hst => by rw [Blocks.get_here]; exact head_wp_add rfl rfl (head_wp_jump rfl rfl hst))
    (fun _ hJ => ol_jnz_ugt rfl rfl
      (fun _ => head_wp_jump rfl rfl (hJ (ld_cl, jv) h1))
      (fun _ => head_wp_jump rfl rfl (hJ (hlv, hpv) h2)))
private theorem ol_scan_dispatch_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {clvlv jlvlv cntv ll : BitVec 64} {forcedv li iv : BitVec 32}
    {Js : Cont [i64, i64, i64, i32, i32]}
    (h1 : (cntv = 0#64 ∨ (cntv ≠ 0#64 ∧ clvlv.toNat < ll.toNat)) →
      Js (ll, if cntv = 0#64 then 0#64 else clvlv, 1#64, li, iv + 1, ()) m)
    (h2 : cntv ≠ 0#64 → ll = clvlv →
      ∀ jl', (jl' = ll ∨ jl' = jlvlv) → Js (clvlv, jl', cntv + 1#64, forcedv, iv + 1, ()) m)
    (h3 : cntv ≠ 0#64 → ll.toNat < clvlv.toNat →
      ∀ jl', ((jlvlv.toNat < ll.toNat ∧ jl' = ll) ∨ (ll.toNat ≤ jlvlv.toNat ∧ jl' = jlvlv)) →
        Js (clvlv, jl', cntv, forcedv, iv + 1, ()) m) :
    wp Γ Q X (oneLitScanDispatchAst clvlv jlvlv cntv ll forcedv li iv Js) m := by
  dsimp only [oneLitScanDispatchAst]
  refine ol_join_pure (fun st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 =>
      (st.1, st.2.1, st.2.2.1, st.2.2.2, ()))
    (fun st => Js (st.1, st.2.1, st.2.2.1, st.2.2.2, iv + 1, ()) m)
    (fun _ _ hst => by rw [Blocks.get_here]; exact head_wp_add rfl rfl (head_wp_jump rfl rfl hst))
    (fun _ hJs1 => ?_)
  refine ol_join_pure0 (cntv = 0#64 ∨ (cntv ≠ 0#64 ∧ clvlv.toNat < ll.toNat))
    (fun _ hjc => by
      rw [Blocks.get_here]
      refine ol_join_pure1 (fun jl' => jl' = if cntv = 0#64 then 0#64 else clvlv)
        (fun _ jl' he => by
          rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs1 (ll, jl', 1#64, li) (he ▸ h1 hjc)))
        (fun _ hJjl => ol_jnz_eq (va := cntv) (vb := 0#64) rfl rfl
          (fun hc0 => head_wp_jump rfl rfl (hJjl 0#64 (ite_eq_left hc0).symm))
          (fun hne => head_wp_jump rfl rfl (hJjl clvlv (ite_eq_right hne).symm))))
    (fun _ hJif => ?_)
  refine ol_jnz_eq (va := cntv) (vb := 0#64) rfl rfl
    (fun hc0 => head_wp_jump rfl rfl (hJif (Or.inl hc0))) (fun hne0 => ?_)
  refine ol_jnz_ugt (va := ll) (vb := clvlv) rfl rfl
    (fun hlt => head_wp_jump rfl rfl (hJif (Or.inr ⟨hne0, hlt⟩))) (fun hle => ?_)
  refine ol_join_pure (fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
    (fun st => Js (clvlv, st.1, st.2, forcedv, iv + 1, ()) m)
    (fun _ st hst => by
      rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs1 (clvlv, st.1, st.2, forcedv) hst))
    (fun _ hJs2 => ?_)
  refine ol_jnz_eq (va := ll) (vb := clvlv) rfl rfl
    (fun heq => ol_join_pure1 (fun jl' => jl' = ll ∨ jl' = jlvlv)
      (fun _ jl' hj => by
        rw [Blocks.get_here]
        exact head_wp_add rfl rfl
          (head_wp_jump rfl rfl (hJs2 (jl', cntv + 1#64) (h2 hne0 heq jl' hj))))
      (fun _ hJj => ol_jnz_ugt (va := clvlv) (vb := jlvlv) rfl rfl
        (fun _ => head_wp_jump rfl rfl (hJj ll (Or.inl rfl)))
        (fun _ => head_wp_jump rfl rfl (hJj jlvlv (Or.inr rfl)))))
    (fun hne =>
      have hlt : ll.toNat < clvlv.toNat :=
        Nat.lt_of_le_of_ne hle fun he => hne (BitVec.eq_of_toNat_eq he)
      ol_join_pure1
        (fun jl' => (jlvlv.toNat < ll.toNat ∧ jl' = ll) ∨ (ll.toNat ≤ jlvlv.toNat ∧ jl' = jlvlv))
        (fun _ jl' hj => by
          rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs2 (jl', cntv) (h3 hne0 hlt jl' hj)))
        (fun _ hJj => ol_jnz_ugt (va := ll) (vb := jlvlv) rfl rfl
          (fun hgt => head_wp_jump rfl rfl (hJj ll (Or.inl ⟨hgt, rfl⟩)))
          (fun hge => head_wp_jump rfl rfl (hJj jlvlv (Or.inr ⟨hge, rfl⟩)))))

/-! ## 3. Large-Clause Tail WP (`oneLitLargeTailAst`) -/

private theorem oneLit_large_tail_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut1 csz_val : Nat} {hp clvlv jlvlv : BitVec 64} {cref forcedv : BitVec 32}
    {h h1 h_c : FullHdr} {vs vs1 vs_c : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m_c : Mem 64} {F : OneLitExtraFrame} (hEnv : OlEnv Γ F)
    (hpi : OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_c vs vs1 vs_c)
    (hcl_pos : 0 < clvlv.toNat) (hcl_le : clvlv.toNat ≤ h.cur_level.toNat)
    (hjl_lt : jlvlv.toNat < clvlv.toNat) (hcr32 : cref.toNat < 2 ^ 31 - 1)
    (hfm_c : forcedv.toNat ∈ arenaClauseLits vs_c.arena cref.toNat)
    (hoth_c : ∀ q ∈ arenaClauseLits vs_c.arena cref.toNat,
      q = forcedv.toNat ∨ (vs_c.values[q]?.getD 0#8 = 0xFF#8 ∧
        (vs_c.level[q / 2]?.getD 0#32).toNat ≤ jlvlv.toNat))
    (hflv_c : (vs_c.level[forcedv.toNat / 2]?.getD 0#32).toNat = clvlv.toNat)
    (hfm_lt : forcedv.toNat < 2 * h_c.cur_vars.toNat)
    (hm_c : (OneLitMem hp h_c vs_c ⋆ (F hp h_c ⋆ R)) m_c)
    (hQ : OneLitPostF F0 F_cur hp h vs F R Q) :
    wp Γ Q X (oneLitLargeTailAst hp jlvlv forcedv cref) m_c := by
  dsimp only [oneLitLargeTailAst]
  refine head_wp_call rfl <| hEnv.1.2.2.1 _ _ _ _
    ⟨h_c, vs_c, R, hpi.len, hm_c, fun nlvl m_c' _ hnlvl_bds hm_c' => ?_⟩
  have hnl := hnlvl_bds (hpi.cl.symm ▸ hcl_pos) (hpi.cl.symm ▸ hjl_lt)
  have hnl_lt : nlvl.toNat < clvlv.toNat := hpi.cl ▸ hnl.2
  have hcref_lg : (cref &&& 0x80000000#32) = 0#32 :=
    (bv32_lit_lo31_msb0 (Nat.lt_trans hcr32 (by decide))).2.2
  have hpre : OneLitTailPre F0 F_cur h h_c vs vs_c cut1 clvlv.toNat jlvlv.toNat forcedv cref :=
    { cfg_eq := hpi.cfg_eq, len := hpi.len, hw := hpi.hw, cl_eq := hpi.cl, cl_le := hcl_le,
      cv_eq := hpi.cv, al_eq := hpi.al, fuel_eq := hpi.fuel, prob_eq := hpi.prob,
      tl_eq := hpi.tl, mcl_eq := hpi.mcl, el_eq := hpi.el, fr_eq := hpi.fr,
      refs_eq := hpi.refs_eq, forced_lt := hfm_lt, forced_lvl := hflv_c,
      rsn_ne := bv32_lit_neq_ff hcr32,
      rsn_pre := by
        rw [ite_eq_right (fun hc => absurd hcref_lg hc)]
        exact ⟨hpi.cref_mem, hpi.ng, hfm_c, hoth_c⟩ }
  refine head_wp_call rfl <| hEnv.1.2.2.2 _ _ _ _
    ⟨F0, F_cur, h_c, vs_c, R, hpi.len, hpi.hw.toLearnOtfsCoreInvW,
      fun hlt => Nat.lt_of_lt_of_le hlt (Nat.le_trans hpi.hw.cur_level_le
        (Nat.le_trans hpi.len.trail_end_le hpi.len.cur_vars_le)),
      hm_c', fun te2 prop2 cl2 unass2 ta2 ba2 hl2 qsi2 qss2 vs2 m2 hbt2 hm2 => ?_⟩
  have hlen2 := oneLitLengths_of_backtrack hpi.len hbt2
  refine head_wp_trunc (va := jlvlv) rfl (by decide) <| head_wp_call rfl <| hEnv.2.1 _ _ _ _
    ⟨backtrackHdr h_c te2 prop2 cl2 unass2 ta2 ba2 hl2 qsi2 qss2, vs2, R, hlen2, hm2, ?_⟩
  dsimp only [Arg.val, vals]
  have hng := (oneLit_assign_ret1_post hpre rfl hnl.1 hnl_lt hbt2
    (flags3 := vs2.flags) (qp3 := vs2.q_prev) (qn3 := vs2.q_next)
    (hp3 := vs2.heap) (ps3 := vs2.pos) (phases3 := vs2.phases)
    (unass3 := unass2) (unfl3 := h_c.unflushed) (qsi3 := qsi2) (qss3 := qss2)
    (qf3 := h_c.q_first) (ql3 := h_c.q_last) (hl3 := hl2)
    hlen2.flags_len hlen2.phases_len hlen2.q_prev_len hlen2.q_next_len
    hlen2.heap_len_arr hlen2.pos_len).1
  refine ol_ite_false hng fun unass3 unfl3 qsi3 qss3 qf3 ql3 hl3 flags3 qp3 qn3 hp3 ps3 phases3
    m3 hfl3 hph3 hqp3 hqn3 hhp3 hps3 _ hm3 => ?_
  exact head_wp_ret rfl <| hQ 1#64
    (assignLvlDeactHdr (backtrackHdr h_c te2 prop2 cl2 unass2 ta2 ba2 hl2 qsi2 qss2)
      unass3 unfl3 qsi3 qss3 qf3 ql3 hl3)
    (assignLvlDeactArrVals (backtrackHdr h_c te2 prop2 cl2 unass2 ta2 ba2 hl2 qsi2 qss2)
      vs2 forcedv cref (jlvlv.setWidth 32) flags3 qp3 qn3 hp3 ps3 phases3)
    m3 (oneLit_assign_ret1_post hpre rfl hnl.1 hnl_lt hbt2
      (unass3 := unass3) (unfl3 := unfl3) (qsi3 := qsi3) (qss3 := qss3)
      (qf3 := qf3) (ql3 := ql3) (hl3 := hl3) hfl3 hph3 hqp3 hqn3 hhp3 hps3).2 hm3

/-! ## 4. Watch-Stack Ensure-2 & Swap-Push WP -/

private theorem oneLit_wstack_ensure2_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut1 csz_val : Nat} {hp clvlv : BitVec 64} {cref : BitVec 32}
    {h h1 h_in : FullHdr} {vs vs1 vs_in : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]}
    {X : XPost} {Jd : Cont []} {m_in : Mem 64} {F : OneLitExtraFrame} (hEnv : OlEnv Γ F)
    (hpi : OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_in vs vs1 vs_in)
    (hcl_le : clvlv.toNat ≤ h.cur_level.toNat)
    (hm_in : (OneLitMem hp h_in vs_in ⋆ (F hp h_in ⋆ R)) m_in)
    (hQ : OneLitPostF F0 F_cur hp h vs F R Q)
    (hJd : ∀ (wl wu : BitVec 64) (wv ws wso : List (BitVec 32)) (m_d : Mem 64),
      OlWJoinInv F_cur hp h_in vs_in F R wl wu wv ws wso m_d → Jd () m_d) :
    wp Γ Q X (oneLitEnsure2Ast hp Jd) m_in := by
  dsimp only [oneLitEnsure2Ast]
  have hinv0 : OlWJoinInv F_cur hp h_in vs_in F R h_in.wlen h_in.wusable
      vs_in.watch_vec vs_in.watch_stk vs_in.wsort m_in := by
    unfold OlWJoinInv; rw [ol_pushWatchHdr_self h_in]
    exact ⟨hpi.len, hpi.hw.watches, hpi.lp0, hm_in⟩
  refine ol_check_wspace2_wp (ol_sep_assoc_r hm_in) ?_
    (head_wp_jump rfl rfl (hJd h_in.wlen h_in.wusable vs_in.watch_vec vs_in.watch_stk vs_in.wsort
      m_in hinv0))
  refine wp_join_state0 (fun st : BitVec 64 × BitVec 64 × List (BitVec 32) ×
      List (BitVec 32) × List (BitVec 32) => fun m_i =>
    OlWJoinInv F_cur hp h_in vs_in F R st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 m_i) ?_ ?_
  · intro _ st m_i hinv_i
    rw [Blocks.get_here]
    exact ol_check_wspace2_wp (ol_sep_assoc_r hinv_i.2.2.2)
      (ol_oom_ret2_wp hEnv.1.1 (oneLit_oom2_post (h_w := pushWatchHdr h_in st.1 st.2.1)
        (vs_w := updW3 vs_in st.2.2.1 st.2.2.2.1 st.2.2.2.2) hpi hcl_le rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv_i.1 hinv_i.2.1)
        hinv_i.2.2.2 hQ)
      (head_wp_jump rfl rfl (hJd st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 m_i hinv_i))
  · intro Ji hJi
    refine ol_ld_hdr (by decide) (FullHdr.slice_wusable h_in) (ol_sep_assoc_r hm_in) <|
      ol_jnz_ugt rfl rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJi
          (h_in.wlen, h_in.wusable, vs_in.watch_vec, vs_in.watch_stk, vs_in.wsort) m_in hinv0))
    refine head_wp_call rfl <| hEnv.1.2.1 _ _ _ _
      ⟨h_in, vs_in, R, hpi.len, SparseWatchesInv.toLayout hpi.hw.watches, hm_in,
        fun wv' ws' wso' wl' m' hlen' hlay' _ hsame hm' => ?_⟩
    have hsw' := sparseWatches_of_same_slices (h' := pushWatchHdr h_in wl' 0#64) hpi.hw.watches
      rfl hlay' (fun _ hr => hr) hsame hpi.hw.watches.srch_ok
      (fun _ _ h0 hng => ⟨h0, hng, rfl, rfl⟩)
    have hlp' := sparseWatchLargePairs0_of_same_slices (h' := pushWatchHdr h_in wl' 0#64)
      (vs' := updW3 vs_in wv' ws' wso') hpi.lp0 rfl rfl (fun _ hr => hr) hsame
      (fun _ _ hng => ⟨hng, rfl, rfl⟩)
    exact head_wp_jump rfl rfl (hJi (wl', 0#64, wv', ws', wso') m'
      ⟨oneLitLengths_of_defrag hpi.len hlen', hsw', hlp', hm'⟩)
private theorem oneLit_large_swap_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut1 csz_val pos_n hp_n : Nat} {hp clvlv : BitVec 64} {cref lit_pos high_lit : BitVec 32}
    {h h1 h_in : FullHdr} {vs vs1 vs_in : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]}
    {X : XPost} {Js_out : Cont []} {m_in : Mem 64} {F : OneLitExtraFrame} (hEnv : OlEnv Γ F)
    (hpi : OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_in vs vs1 vs_in)
    (hcl_le : clvlv.toNat ≤ h.cur_level.toNat)
    (hcr32 : cref.toNat < 2 ^ 31 - 1) (hcsz_ge3 : 3 ≤ csz_val)
    (hpos_lt2 : pos_n < 2) (hhp_lt : hp_n < csz_val)
    (hcsz_bd : cref.toNat + 3 + csz_val ≤ h_in.arena_len.toNat)
    (hlit_pos : lit_pos = vs_in.arena[cref.toNat + 3 + pos_n]?.getD 0#32)
    (hhigh : high_lit = vs_in.arena[cref.toNat + 3 + hp_n]?.getD 0#32)
    (hhi_lt : high_lit.toNat < 2 * h_in.cur_vars.toNat)
    (hm_in : (OneLitMem hp h_in vs_in ⋆ (F hp h_in ⋆ R)) m_in)
    (hQ : OneLitPostF F0 F_cur hp h vs F R Q)
    (hJs : ∀ (h_out : FullHdr) (vs_out : ArrVals) (m_out : Mem 64),
      OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_out vs vs1 vs_out →
      (OneLitMem hp h_out vs_out ⋆ (F hp h_out ⋆ R)) m_out → Js_out () m_out) :
    wp Γ Q X (oneLitLargeSwapAst hp h_in.arena cref lit_pos high_lit (BitVec.ofNat 32 pos_n)
      (BitVec.ofNat 32 hp_n) Js_out) m_in := by
  dsimp only [oneLitLargeSwapAst]
  have har_in_lt : h_in.arena_len.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hpi.len.arena_len_le hpi.len.arena_cap_lt
  have hpos_lt_csz : pos_n < csz_val := ol_pos_lt_csz hpos_lt2 hcsz_ge3
  have hpos_32 : (BitVec.ofNat 32 pos_n).toNat = pos_n :=
    bv32_ofNat_toNat (Nat.lt_trans hpos_lt2 (by decide))
  have hhp_32 : (BitVec.ofNat 32 hp_n).toNat = hp_n :=
    bv32_ofNat_toNat (Nat.lt_trans (Nat.lt_of_lt_of_le hhp_lt
      (Nat.le_trans (Nat.le_add_left _ _) hcsz_bd)) (Nat.lt_trans har_in_lt (by decide)))
  have hpos_info := ol_off3_bds hpi.len hpi.hw hpi.cref_mem hpi.ng hpi.sz hpos_lt_csz hcsz_bd
  have hhp_info := ol_off3_bds hpi.len hpi.hw hpi.cref_mem hpi.ng hpi.sz hhp_lt hcsz_bd
  let oth_n := pos_n ^^^ 1
  have hoth_lt2 : oth_n < 2 := by rcases ol_lt_2_cases hpos_lt2 with rfl | rfl <;> decide
  have hxor_toNat : ((BitVec.ofNat 32 pos_n) ^^^ 1#32).toNat = oth_n := by
    rw [bv32_xor1_toNat, hpos_32]
  have hoth_info := ol_off3_bds hpi.len hpi.hw hpi.cref_mem hpi.ng hpi.sz
    (ol_pos_lt_csz hoth_lt2 hcsz_ge3) hcsz_bd
  have hcr_30 : (cref &&& 0xC0000000#32) = 0#32 :=
    ol_bv32_and_c0_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_add_right _ csz_val)) hcsz_bd)
      har_in_lt) (by decide))
  refine ol_jnz_ugt rfl rfl (fun hgt_raw => ?_) (fun hle_raw => ?_)
  · have hhp_gt1 : 1 < hp_n := hhp_32 ▸ hgt_raw
    refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_xor rfl rfl <|
      head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
      head_wp_add rfl rfl <|
      wp_load_array (t := i32) (by decide)
        (hxor_toNat ▸ ol_addr_cr3_j h_in.arena cref (BitVec.ofNat 32 pos_n ^^^ 1#32))
        hoth_info.1 (ol_focus_ar (oneLitMem_extract_arena_level hm_in)) ?_
    let oth := vs_in.arena[cref.toNat + 3 + oth_n]'hoth_info.1
    have hoth_eq : oth = vs_in.arena[cref.toNat + 3 + oth_n]?.getD 0#32 :=
      ol_getElem_eq_getD hoth_info.1
    have hoth_lt' : oth.toNat < 2 * h_in.cur_vars.toNat := hoth_eq.symm ▸ hoth_info.2.1
    have hoth_31 : oth.toNat < 2 ^ 31 - 1 :=
      Nat.lt_trans hoth_lt' (ol_2cv_lt31 hpi.len.cur_vars_le hpi.len.max_vars_lt)
    have hoth_m := bv32_lit_lo31_msb0 (Nat.lt_trans hoth_31 (by decide))
    refine wp_join_state0 (fun st : BitVec 64 × BitVec 64 × List (BitVec 32) ×
        List (BitVec 32) × List (BitVec 32) => fun m_d =>
      OlWJoinInv F_cur hp h_in vs_in F R st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 m_d) ?_ ?_
    · intro _ st m_d hinv_d
      rw [Blocks.get_here]; dsimp only [oneLitSwapPushAst]
      let h_d := pushWatchHdr h_in st.1 st.2.1
      let vs_d := updW3 vs_in st.2.2.1 st.2.2.2.1 st.2.2.2.2
      have hw_cut_d := oneLit_cut_with_watches (h' := h_d) (vs' := vs_d) hpi.hw rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv_d.2.1
      refine head_wp_and (va := oth) (vb := 0x7FFFFFFF#32) rfl rfl <| head_wp_call rfl <|
        hEnv.2.2.2 _ _ _ _
        ⟨h_d, vs_d, R, hinv_d.1, SparseWatchesInv.toLayout hinv_d.2.1,
          fun hc => absurd hc (by decide),
          fun _ => ⟨hoth_m.1.symm ▸ bv32_lit_neq_ff hoth_31, bv32_lit_neq_ff hcr32⟩, hinv_d.2.2.2,
          fun ok_p wv_p ws_p wso_p wl_p wu_p m_p hlen_p hlay_p hoth_p hT hF_p hm_p => ?_⟩
      let h_p := pushWatchHdr h_d wl_p wu_p
      let vs_p := updW3 vs_d wv_p ws_p wso_p
      have hlen_p' : OneLitLengthsOk h_p vs_p := oneLitLengths_of_pushWatch hinv_d.1 hlen_p
      refine head_wp_jnz rfl (fun hok_t => ?_) (fun hok_f => ?_)
      · have hT_p := hT hok_t
        have hsw := swapCl_preserves_slices_parts (i := pos_n) (j := hp_n)
          (hinv_d.1.arena_len_arr.symm ▸ hinv_d.1.arena_len_le) hw_cut_d hpi.cref_mem
          (hpi.sz.symm ▸ hpos_lt_csz) (hpi.sz.symm ▸ hhp_lt)
        have hlit_pos_d : lit_pos = vs_d.arena[cref.toNat + 3 + pos_n]?.getD 0#32 := hlit_pos
        have hhigh_d : high_lit = vs_d.arena[cref.toNat + 3 + hp_n]?.getD 0#32 := hhigh
        dsimp only at hsw
        rw [← hlit_pos_d, ← hhigh_d] at hsw
        let ar_sw :=
          (vs_in.arena.set (cref.toNat + 3 + pos_n) high_lit).set (cref.toNat + 3 + hp_n) lit_pos
        have hsw_sl := sparseWatchSlices_of_push_large (h' := h_p) hsw.1 rfl rfl hlay_p hoth_p
          hT_p.2.2.1 hT_p.2.2.2.1 hT_p.2.2.2.2.1 (hT_p.2.2.2.2.2 rfl) hoth_m.2.1
          (Nat.lt_trans hcr32 (by decide)) (hsw.2.2.1.symm ▸ hpi.cref_mem)
        refine ol_swap2Stores_wp hpos_32 hhp_32 hpos_info.1 hhp_info.1
          (ol_focus_ar (oneLitMem_extract_arena_level (h := h_p) (vs := vs_p) hm_p))
          fun m_s2 hm_s2 => ?_
        let vs_sw := updAr vs_p ar_sw
        have hlen_sw : OneLitLengthsOk h_p vs_sw := oneLitLengths_with_arena hlen_p'
          (List.length_set.trans (List.length_set.trans hlen_p'.arena_len_arr))
        refine head_wp_call rfl <| hEnv.2.2.1 _ _ _ _
          ⟨F_cur, h_p, vs_sw, R, hlen_sw, hw_cut_d.dense_zero, hsw_sl,
            oneLitMem_repack_arena_level (ol_unfocus_ar hm_s2),
            fun wv_u ws_u wu_u m_u hwv_u hws_u _ hsl_u hsub_u hnot_u hm_u => ?_⟩
        let h_u := h_p.set_wusable wu_u
        let vs_u := updW2 vs_sw wv_u ws_u
        have hpos_lt' : lit_pos.toNat < 2 * h_in.cur_vars.toNat := hlit_pos.symm ▸ hpos_info.2.1
        have hnot_u' : ∀ pr ∈ arenaWatchLargePairs ws_u (watchOff wv_u lit_pos.toNat)
            (watchSize wv_u lit_pos.toNat), pr.2 ≠ cref :=
          hnot_u hpos_lt' hcr_30 (by
            have hc := hw_cut_d.arena.refs_wf cref.toNat hpi.cref_mem
            have hbd_c : cref.toNat + 3 + arenaClauseSize vs_in.arena cref.toNat ≤
                vs_in.arena.length :=
              Nat.le_trans (Nat.le_trans hc.2.2.1 hc.2.2.2.1)
                (hinv_d.1.arena_len_arr.symm ▸ hinv_d.1.arena_len_le)
            have hne_pos_hi : lit_pos.toNat ≠ high_lit.toNat := by
              rw [hlit_pos, hhigh]
              exact ol_arena_lits_ne_of_nodup (hw_cut_d.arena_nodup cref.toNat hpi.cref_mem hpi.ng)
                hbd_c (hpi.sz.symm ▸ hpos_lt_csz) (hpi.sz.symm ▸ hhp_lt)
                (Nat.ne_of_lt (Nat.lt_of_lt_of_le hpos_lt2 hhp_gt1))
            have hp0 := hoth_p lit_pos.toNat hpos_lt' hne_pos_hi
            change ((arenaWatchLargePairs ws_p (watchOff wv_p lit_pos.toNat)
              (watchSize wv_p lit_pos.toNat)).map (·.2.toNat)).Nodup
            rw [hp0.1, arenaWatchLargePairs_congr_slice hp0.2]
            exact (hinv_d.2.1.large_pairs_ok lit_pos.toNat hpos_lt').1)
        have hu_w := oneLit_push_swap_unw_watches
          (h_p := h_p) (ar_sw := ar_sw) (wu_u := wu_u)
          hinv_d.2.1 hinv_d.2.2.1 hw_cut_d.arena hw_cut_d.arena_nodup
          (hinv_d.1.arena_len_arr.symm ▸ hinv_d.1.arena_len_le)
          hw_cut_d.dense_zero rfl rfl rfl rfl
          hoth_p hT_p.2.2.1 hT_p.2.2.2.1 hT_p.2.2.2.2.1 (hT_p.2.2.2.2.2 rfl)
          hoth_m.2.1 (hoth_m.1.symm ▸ hoth_lt')
          hhi_lt hpi.cref_mem hpi.ng hpos_lt2 hhp_gt1 (hpi.sz.symm ▸ hhp_lt) hlit_pos hhigh rfl
          hsl_u hsw.2.1 hsw.2.2.1 (hsw.2.2.2.2.1.trans hpi.ng) hsw.2.2.2.2.2.2.1 hsub_u hnot_u'
        have hw_u0 := hsw.2.2.2.2.2.2.2 (h_w := h_u) rfl rfl rfl rfl rfl rfl hu_w.1
        have hw_u := oneLit_cut_with_watches (vs' := vs_u) hw_u0 rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl hu_w.1
        exact head_wp_jump rfl rfl (hJs h_u vs_u m_u
          ⟨hpi.cfg_eq, oneLitLengths_of_unwatchLarge hlen_sw hwv_u hws_u, hw_u,
            SparseWatchLargePairs0.congr rfl rfl rfl rfl rfl rfl hu_w.2,
            hpi.cv, hpi.cl, hpi.al, hpi.fuel, hpi.prob, hpi.tl, hpi.mcl, hpi.el, hpi.fr, hpi.vals,
            hpi.lvl, hpi.trl, hpi.te, hpi.ct, hpi.cr, hsw.2.2.1.trans hpi.refs_eq,
            hsw.2.2.1.symm ▸ hpi.cref_mem, hsw.2.2.2.2.1.trans hpi.ng, hsw.2.2.2.1.trans hpi.sz,
            fun q => hsw.2.2.2.2.2.1.mem_iff.trans (hpi.lits q)⟩ hm_u)
      · have hsw_pf := sparseWatches_of_same_slices (h' := h_p) hinv_d.2.1 rfl hlay_p
          (fun _ hr => hr)
          (fun l hl => if hle : l = high_lit.toNat then hle ▸ hF_p hok_f hhi_lt
            else hoth_p l hl hle)
          hinv_d.2.1.srch_ok (fun _ _ h0 hng => ⟨h0, hng, rfl, rfl⟩)
        exact ol_oom_ret2_wp hEnv.1.1 (oneLit_oom2_post (h_w := h_p) (vs_w := vs_p) hpi hcl_le
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          hlen_p' hsw_pf) (vs_i := vs_p) hm_p hQ
    · intro Jd hJd
      exact oneLit_wstack_ensure2_wp hEnv hpi hcl_le hm_in hQ fun wl_d wu_d wv_d ws_d wso_d m_d
        hinv_d => hJd (wl_d, wu_d, wv_d, ws_d, wso_d) m_d hinv_d
  · have hhp_lt2 : hp_n < 2 := Nat.lt_succ_of_le (hhp_32 ▸ hle_raw)
    have hpi_sw := oneLit_swap_arena_inv hpi hpos_lt_csz hhp_lt hpos_lt2 hhp_lt2 hlit_pos hhigh
    exact ol_swap2Stores_wp hpos_32 hhp_32 hpos_info.1 hhp_info.1
      (ol_focus_ar (oneLitMem_extract_arena_level hm_in)) fun m_s2 hm_s2 =>
      head_wp_jump rfl rfl (hJs h_in
        (updAr vs_in ((vs_in.arena.set (cref.toNat + 3 + pos_n) high_lit).set
          (cref.toNat + 3 + hp_n) lit_pos))
        m_s2 hpi_sw (oneLitMem_repack_arena_level (ol_unfocus_ar hm_s2)))

/-! ## 5. Position-Swap Loop (`pos < 2`) + Exit Dispatch WP -/

private theorem oneLit_large_pos_loop_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut cut1 csz_val : Nat} {hp clvlv jlvlv cntv : BitVec 64} {cref forcedv : BitVec 32}
    {h h1 : FullHdr} {vs vs1 : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m1 : Mem 64} {F : OneLitExtraFrame} (hEnv : OlEnv Γ F)
    (hctx : OlLargeCtx F0 F_cur cut csz_val h vs cref)
    (hobt : OneLitBtInv F0 F_cur h h1 vs vs1 cut1 clvlv.toNat)
    (hcl_pos : 0 < clvlv.toNat) (hcl_le : clvlv.toNat ≤ h.cur_level.toNat)
    (hcnt_ge1 : 1 ≤ cntv.toNat)
    (huniq1 : cntv = 1#64 → ∃ q_f < csz_val,
      forcedv = vs.arena[cref.toNat + 3 + q_f]?.getD 0#32 ∧
      (vs.level[forcedv.toNat / 2]?.getD 0#32).toNat = clvlv.toNat ∧
      (0 < clvlv.toNat → jlvlv.toNat < clvlv.toNat) ∧
      ∀ q' < csz_val, q' ≠ q_f →
        (vs.level[(vs.arena[cref.toNat + 3 + q']?.getD 0#32).toNat / 2]?.getD
          0#32).toNat ≤ jlvlv.toNat)
    (hm1 : (OneLitMem hp h1 vs1 ⋆ (F hp h1 ⋆ R)) m1)
    (hQ : OneLitPostF F0 F_cur hp h vs F R Q) :
    wp Γ Q X (oneLitLargePosLoopAst hp h.arena h.level jlvlv cntv cref (BitVec.ofNat 32 csz_val)
      forcedv) m1 := by
  dsimp only [oneLitLargePosLoopAst]
  have hpi0 : OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h1 vs vs1 vs1 :=
    { cfg_eq := hobt.cfg_eq, len := hobt.len1, hw := hobt.hw1,
      lp0 := SparseWatchLargePairs0.congr hobt.cv_eq hobt.al_eq hobt.dm_eq
        hobt.ar_eq hobt.wv_eq hobt.ws_eq hctx.1.1.2.2.1,
      cv := hobt.cv_eq, cl := hobt.cl1_eq, al := hobt.al_eq,
      fuel := hobt.fuel_eq, prob := hobt.prob_eq, tl := hobt.tl_eq,
      mcl := hobt.mcl_eq, el := hobt.el_eq, fr := hobt.fr_eq,
      vals := rfl, lvl := rfl, trl := rfl, te := rfl, ct := rfl, cr := rfl,
      refs_eq := by unfold arenaClauseRefs; rw [hobt.al_eq, hobt.ar_eq],
      cref_mem := by
        unfold arenaClauseRefs; rw [hobt.al_eq, hobt.ar_eq, hctx.2.1.1]; exact hctx.1.2.2.1,
      ng := by rw [hobt.ar_eq, hctx.2.1.1]; exact hctx.1.2.2.2.1,
      sz := by unfold arenaClauseSize; rw [hobt.ar_eq]; exact hctx.2.1.2.2.1.symm,
      lits := fun q => by
        unfold arenaClauseLits arenaClauseSize; rw [hobt.ar_eq, hctx.2.1.1] }
  refine wp_while_state (ts := [i32])
    (fun st : Nat × FullHdr × ArrVals => (BitVec.ofNat 32 st.1, ()))
    (fun st => 2 - st.1)
    (fun st m_c => OlPosLoopInv F0 F_cur cut1 csz_val hp clvlv cref h h1 vs vs1 F R
      st.1 st.2.1 st.2.2 m_c) ?_ ?_
  · intro _ hLp
    exact head_wp_jump rfl rfl (hLp (0, h1, vs1) m1 ⟨Nat.zero_le _, hpi0, hm1⟩)
  · rintro _ ⟨pos_n, h_c, vs_c⟩ m_c hinv_p ih_p
    dsimp only at hinv_p ih_p; rw [Blocks.get_here]; dsimp only
    have hpi := hinv_p.2.1; have hm_c := hinv_p.2.2
    have hpos_32 : (BitVec.ofNat 32 pos_n).toNat = pos_n :=
      bv32_ofNat_toNat (Nat.lt_of_le_of_lt hinv_p.1 (by decide))
    have hcsz_bd_c : cref.toNat + 3 + csz_val ≤ h_c.arena_len.toNat := hpi.al.symm ▸ hctx.2.2.1
    refine ol_jnz_ult (va := BitVec.ofNat 32 pos_n) (vb := 2#32) rfl rfl (fun hpos_raw => ?_)
      (fun _ => ?_)
    · dsimp only [oneLitPosBodyAst]
      have hpos_lt2 : pos_n < 2 := hpos_32 ▸ hpos_raw
      have hpos_info := ol_off3_bds hpi.len hpi.hw hpi.cref_mem hpi.ng hpi.sz
        (ol_pos_lt_csz hpos_lt2 hctx.2.1.2.2.2) hcsz_bd_c
      let lit_pos := vs_c.arena[cref.toNat + 3 + pos_n]'hpos_info.1
      have hlit_pos_eq : lit_pos = vs_c.arena[cref.toNat + 3 + pos_n]?.getD 0#32 :=
        ol_getElem_eq_getD hpos_info.1
      have hpos_lvl' : lit_pos.toNat / 2 < vs_c.level.length := hlit_pos_eq.symm ▸ hpos_info.2.2
      have hca_ptr : h_c.arena = h.arena := congrArg FullHdrCfg.arena hpi.cfg_eq
      have hcl_ptr : h_c.level = h.level := congrArg FullHdrCfg.level hpi.cfg_eq
      have hm_c_ex := oneLitMem_extract_arena_level hm_c
      rw [hca_ptr, hcl_ptr] at hm_c_ex
      refine ol_ld_ar_cr3 hpos_32 hpos_info.1 (ol_focus_ar hm_c_ex) <|
        ol_ld_lvl_shr1 hpos_lvl' (ol_focus_lvl hm_c_ex) <| head_wp_add rfl rfl ?_
      refine wp_while_state_pure (ts := [i32, i32, i32])
        (fun st : BitVec 32 × Nat × Nat =>
          (st.1, BitVec.ofNat 32 st.2.1, BitVec.ofNat 32 st.2.2, ()))
        (fun st => csz_val - st.2.2)
        (fun st => pos_n + 1 ≤ st.2.2 ∧ st.2.2 ≤ csz_val ∧ pos_n ≤ st.2.1 ∧ st.2.1 < st.2.2) ?_ ?_
      · intro _ hLj
        exact head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [ol_bv32_add1])
          (hLj (vs_c.level[lit_pos.toNat / 2]'hpos_lvl', pos_n, pos_n + 1)
            ⟨Nat.le_refl _, Nat.succ_le_of_lt (ol_pos_lt_csz hpos_lt2 hctx.2.1.2.2.2),
             Nat.le_refl _, Nat.lt_succ_self _⟩)
      · rintro _ ⟨hlv, hp_n, j_n⟩ hinv_j ih_j
        dsimp only at hinv_j ih_j; rw [Blocks.get_here]; dsimp only
        have hj_32 : (BitVec.ofNat 32 j_n).toNat = j_n :=
          bv32_ofNat_toNat (Nat.lt_of_le_of_lt hinv_j.2.1 hctx.2.2.2.1)
        have hcsz_32 : (BitVec.ofNat 32 csz_val).toNat = csz_val := bv32_ofNat_toNat hctx.2.2.2.1
        refine ol_jnz_ult (va := BitVec.ofNat 32 j_n) (vb := BitVec.ofNat 32 csz_val) rfl rfl
          (fun hj_raw => ?_) (fun hge_raw => ?_)
        · dsimp only [oneLitPosJIterAst]
          have hj_lt : j_n < csz_val := by rw [hj_32, hcsz_32] at hj_raw; exact hj_raw
          have hj_info := ol_off3_bds hpi.len hpi.hw hpi.cref_mem hpi.ng hpi.sz hj_lt hcsz_bd_c
          have hj_lvl' :
              (vs_c.arena[cref.toNat + 3 + j_n]'hj_info.1).toNat / 2 < vs_c.level.length := by
            have h := hj_info.2.2
            rwa [List.getElem?_eq_getElem hj_info.1, Option.getD_some] at h
          refine ol_ld_ar_cr3 hj_32 hj_info.1 (ol_focus_ar hm_c_ex) <|
            ol_ld_lvl_shr1 hj_lvl' (ol_focus_lvl hm_c_ex) <|
            ol_pos_j_dispatch_wp
              (by
                rw [ol_bv32_add1]
                exact ih_j (_, j_n, j_n + 1) (ol_sub_succ_lt hj_lt)
                  ⟨Nat.le_trans hinv_j.1 (Nat.le_succ _), Nat.succ_le_of_lt hj_lt,
                   Nat.le_trans (Nat.le_succ pos_n) hinv_j.1, Nat.lt_succ_self _⟩)
              (by
                rw [ol_bv32_add1]
                exact ih_j (hlv, hp_n, j_n + 1) (ol_sub_succ_lt hj_lt)
                  ⟨Nat.le_trans hinv_j.1 (Nat.le_succ _), Nat.succ_le_of_lt hj_lt,
                   hinv_j.2.2.1, Nat.lt_succ_of_lt hinv_j.2.2.2⟩)
        · have hj_eq : j_n = csz_val :=
            Nat.le_antisymm hinv_j.2.1 (by rw [hj_32, hcsz_32] at hge_raw; exact hge_raw)
          have hhp_lt : hp_n < csz_val := hj_eq ▸ hinv_j.2.2.2
          dsimp only [oneLitPosAfterJAst]
          refine wp_join_state0 (fun st : FullHdr × ArrVals => fun mb =>
            OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 st.1 vs vs1 st.2 ∧
            (OneLitMem hp st.1 st.2 ⋆ (F hp st.1 ⋆ R)) mb) ?_ ?_
          · intro _ st mb hst
            rw [Blocks.get_here]
            exact head_wp_add rfl rfl <|
              head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [ol_bv32_add1])
                (ih_p (pos_n + 1, st.1, st.2) mb (ol_sub_succ_lt hpos_lt2)
                  ⟨Nat.succ_le_of_lt hpos_lt2, hst.1, hst.2⟩)
          · intro Jinc hJinc
            refine ol_jnz_ne rfl rfl (fun _ => ?_)
              (fun _ => head_wp_jump rfl rfl (hJinc (h_c, vs_c) m_c ⟨hpi, hm_c⟩))
            have hhp_32 : (BitVec.ofNat 32 hp_n).toNat = hp_n :=
              bv32_ofNat_toNat (Nat.lt_trans hhp_lt hctx.2.2.2.1)
            have hhp_info := ol_off3_bds hpi.len hpi.hw hpi.cref_mem hpi.ng hpi.sz hhp_lt hcsz_bd_c
            let high_lit := vs_c.arena[cref.toNat + 3 + hp_n]'hhp_info.1
            have hhi_eq : high_lit = vs_c.arena[cref.toNat + 3 + hp_n]?.getD 0#32 :=
              ol_getElem_eq_getD hhp_info.1
            refine ol_ld_ar_cr3 hhp_32 hhp_info.1 (ol_focus_ar hm_c_ex) <|
              wp_join_state0 (fun st : FullHdr × ArrVals => fun mb =>
                OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 st.1 vs vs1 st.2 ∧
                (OneLitMem hp st.1 st.2 ⋆ (F hp st.1 ⋆ R)) mb)
                (fun _ st mb hst => by
                  rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJinc st mb hst))
                (fun _ hJsw => by
                  rw [← hca_ptr]
                  exact oneLit_large_swap_wp hEnv hpi hcl_le hctx.2.1.2.1 hctx.2.1.2.2.2
                    hpos_lt2 hhp_lt hcsz_bd_c hlit_pos_eq hhi_eq
                    (by
                      change high_lit.toNat < 2 * h_c.cur_vars.toNat
                      rw [hhi_eq]; exact hhp_info.2.1)
                    hm_c hQ fun h_o vs_o m_o hpo hmo => hJsw (h_o, vs_o) m_o ⟨hpo, hmo⟩)
    · refine ol_jnz_ugt (va := cntv) (vb := 1#64) rfl rfl
        (fun _ => head_wp_ret rfl (hQ 0#64 h_c vs_c m_c
          (oneLit_large_ret0_post hctx.1.2.1 hobt hctx.2.1.1 hpi hcl_pos hcl_le) hm_c))
        (fun hle_cnt => ?_)
      have hcnt_eq1 : cntv = 1#64 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hle_cnt hcnt_ge1)
      have ⟨q_f, hqf⟩ := huniq1 hcnt_eq1
      have hex1 := oneLit_large_exit1_prep hobt hctx.1.2.2.2.2 hctx.2.1.1 hctx.2.1.2.2.1
        hctx.2.2.2.2 hcl_pos hqf.1 hqf.2.1 hqf.2.2.1 hqf.2.2.2.1 hqf.2.2.2.2 hpi
      exact oneLit_large_tail_wp hEnv hpi hcl_pos hcl_le (hqf.2.2.2.1 hcl_pos) hctx.2.1.2.1
        hex1.1 hex1.2.1 hex1.2.2.1 hex1.2.2.2 hm_c hQ

/-! ## 6. Scan-Loop Step & Main Large-Clause Branch Theorem -/

private theorem ol_scan_inv_eq {h : FullHdr} {vs : ArrVals} {cref forcedv : BitVec 32}
    {csz_val i : Nat} {clvlv jlvlv cntv ll jl' : BitVec 64}
    (hcsz_lt32 : csz_val < 2 ^ 32) (hilt : i < csz_val)
    (hscan_inv : OneLitScanInv h vs cref forcedv csz_val i clvlv jlvlv cntv)
    (hll_le : ll.toNat ≤ h.cur_level.toNat)
    (hll_val : ll.toNat =
      (vs.level[(vs.arena[cref.toNat + 3 + i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hne0 : cntv ≠ 0#64) (heq : ll = clvlv) (hjl_or : jl' = ll ∨ jl' = jlvlv) :
    OneLitScanInv h vs cref forcedv csz_val (i + 1) clvlv jl' (cntv + 1#64) := by
  have hpi : 0 < i :=
    Nat.lt_of_le_of_ne (Nat.zero_le _) fun he => hne0 (hscan_inv.2.2.2.2.1 he.symm).2.2.1
  have hcnt_lt : cntv.toNat + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt
      (Nat.le_trans hscan_inv.2.2.2.1 hscan_inv.1) hcsz_lt32)) (by decide)
  have hcnt1 : (cntv + 1#64).toNat = cntv.toNat + 1 := bv64_add1_toNat hcnt_lt
  have hipos := hscan_inv.2.2.2.2.2.1 hpi
  refine ⟨Nat.succ_le_of_lt hilt, hscan_inv.2.1,
    hjl_or.elim (fun h => h ▸ hll_le) (fun h => h ▸ hscan_inv.2.2.1),
    hcnt1.symm ▸ Nat.succ_le_succ hscan_inv.2.2.2.1, fun h0 => Nat.noConfusion h0,
    fun _ => ⟨hcnt1.symm ▸ Nat.le_add_left 1 cntv.toNat, fun q hq => by
       by_cases hqi : q = i
       · subst hqi; exact Nat.le_of_eq (hll_val.symm.trans (congrArg BitVec.toNat heq))
       · exact hipos.2.1 q (ol_lt_of_lt_succ_ne hq hqi),
     hipos.2.2.imp fun q ⟨hq, hqe⟩ => ⟨Nat.lt_succ_of_lt hq, hqe⟩⟩,
    fun _ heq1 => by
      have h0 : cntv.toNat = 0 :=
        Nat.add_right_cancel (hcnt1.symm.trans (congrArg BitVec.toNat heq1))
      exact absurd (h0 ▸ hipos.1) (Nat.not_le.mpr (by decide : 0 < 1))⟩
private theorem ol_scan_inv_lt {h : FullHdr} {vs : ArrVals} {cref forcedv : BitVec 32}
    {csz_val i : Nat} {clvlv jlvlv cntv ll jl' : BitVec 64}
    (hilt : i < csz_val)
    (hscan_inv : OneLitScanInv h vs cref forcedv csz_val i clvlv jlvlv cntv)
    (hll_le : ll.toNat ≤ h.cur_level.toNat)
    (hll_val : ll.toNat =
      (vs.level[(vs.arena[cref.toNat + 3 + i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hne0 : cntv ≠ 0#64) (hlt_ll : ll.toNat < clvlv.toNat)
    (hjl_or : (jlvlv.toNat < ll.toNat ∧ jl' = ll) ∨ (ll.toNat ≤ jlvlv.toNat ∧ jl' = jlvlv)) :
    OneLitScanInv h vs cref forcedv csz_val (i + 1) clvlv jl' cntv := by
  have hpi : 0 < i :=
    Nat.lt_of_le_of_ne (Nat.zero_le _) fun he => hne0 (hscan_inv.2.2.2.2.1 he.symm).2.2.1
  have hipos := hscan_inv.2.2.2.2.2.1 hpi
  have hjl'_le : jl'.toNat ≤ h.cur_level.toNat :=
    hjl_or.elim (fun h => h.2 ▸ hll_le) (fun h => h.2 ▸ hscan_inv.2.2.1)
  have hll_j : ll.toNat ≤ jl'.toNat :=
    hjl_or.elim (fun h => h.2 ▸ Nat.le_refl _) (fun h => h.2 ▸ h.1)
  have hj_j : jlvlv.toNat ≤ jl'.toNat :=
    hjl_or.elim (fun h => h.2 ▸ Nat.le_of_lt h.1) (fun h => h.2 ▸ Nat.le_refl _)
  refine ⟨Nat.succ_le_of_lt hilt, hscan_inv.2.1, hjl'_le, Nat.le_succ_of_le hscan_inv.2.2.2.1,
    fun h0 => Nat.noConfusion h0,
    fun _ => ⟨hipos.1, fun q hq => by
       by_cases hqi : q = i
       · subst hqi; rw [← hll_val]; exact Nat.le_of_lt hlt_ll
       · exact hipos.2.1 q (ol_lt_of_lt_succ_ne hq hqi),
     hipos.2.2.imp fun q ⟨hq, hqe⟩ => ⟨Nat.lt_succ_of_lt hq, hqe⟩⟩,
    fun _ h1 => ?_⟩
  obtain ⟨q_f, hqf_lt, hf_eq, hf_lv, hjl_lt, hoth⟩ := hscan_inv.2.2.2.2.2.2 hpi h1
  refine ⟨q_f, Nat.lt_succ_of_lt hqf_lt, hf_eq, hf_lv,
    fun hpos => hjl_or.elim (fun h => h.2 ▸ hlt_ll) (fun h => h.2 ▸ hjl_lt hpos),
    fun q' hq' hq'n => ?_⟩
  by_cases hqi : q' = i
  · subst hqi; rw [← hll_val]; exact hll_j
  · exact Nat.le_trans (hoth q' (ol_lt_of_lt_succ_ne hq' hqi) hq'n) hj_j
private theorem oneLit_scan_body_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut csz_val i : Nat} {hp clvlv jlvlv cntv : BitVec 64} {cref forcedv : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {Js : Cont [i64, i64, i64, i32, i32]} {m : Mem 64} {F : OneLitExtraFrame}
    (hctx : OlLargeCtx F0 F_cur cut csz_val h vs cref)
    (hilt : i < csz_val) (hi_32 : (BitVec.ofNat 32 i).toNat = i)
    (hscan_inv : OneLitScanInv h vs cref forcedv csz_val i clvlv jlvlv cntv)
    (hm_ex : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.level vs.level ⋆
      (ArrSet h ((oneLitArrays.erase .arena).erase .level) vs ⋆ (F hp h ⋆ R))) m)
    (ih : ∀ st' : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × Nat,
      csz_val - st'.2.2.2.2 < csz_val - i →
      OneLitScanInv h vs cref st'.2.2.2.1 csz_val st'.2.2.2.2 st'.1 st'.2.1 st'.2.2.1 →
      Js (st'.1, st'.2.1, st'.2.2.1, st'.2.2.2.1, BitVec.ofNat 32 st'.2.2.2.2, ()) m) :
    wp Γ Q X (oneLitScanBodyAst h.arena h.level cref clvlv jlvlv cntv forcedv
      (BitVec.ofNat 32 i) Js) m := by
  dsimp only [oneLitScanBodyAst]
  have hri := ol_off3_bds hctx.1.1.1 hctx.1.1.2.1
    (hctx.2.1.1.symm ▸ hctx.1.2.2.1) (hctx.2.1.1.symm ▸ hctx.1.2.2.2.1)
    hctx.2.1.2.2.1.symm hilt hctx.2.2.1
  let li := vs.arena[cref.toNat + 3 + i]'hri.1
  have hli_get : vs.arena[cref.toNat + 3 + i]?.getD 0#32 = li :=
    (ol_getElem_eq_getD hri.1).symm
  have hri_lvl' : li.toNat / 2 < vs.level.length := hli_get ▸ hri.2.2
  let ll : BitVec 64 := (vs.level[li.toNat / 2]'hri_lvl').setWidth 64
  have hll_val : ll.toNat =
      (vs.level[(vs.arena[cref.toNat + 3 + i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
    rw [hli_get, List.getElem?_eq_getElem hri_lvl', Option.getD_some]
    exact bv32_setWidth64_toNat _
  have hll_le : ll.toNat ≤ h.cur_level.toNat := hll_val.symm ▸ (hctx.2.2.2.2 i hilt).2.2
  have hdec := ol_sub_succ_lt hilt
  refine ol_ld_ar_cr3 hi_32 hri.1 (ol_focus_ar hm_ex) <|
    ol_ld_lvl_shr1 hri_lvl' (ol_focus_lvl hm_ex) <|
    head_wp_zext (va := vs.level[li.toNat / 2]'hri_lvl') rfl (by decide) <|
    ol_scan_dispatch_wp ?_ ?_ ?_
  · intro hjcond
    have hhi := oneLit_scan_take_hi hscan_inv.2.1 hscan_inv.2.2.2.2.1 hscan_inv.2.2.2.2.2.1
      hli_get hll_val hll_le hjcond
    rw [ol_bv32_add1]
    exact ih (ll, if cntv = 0#64 then 0#64 else clvlv, 1#64, li, i + 1) hdec
      ⟨Nat.succ_le_of_lt hilt, hhi.1, hhi.2.1, hhi.2.2.2.1, fun h0 => Nat.noConfusion h0,
       fun _ => ⟨hhi.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2.1⟩, fun _ => hhi.2.2.2.2.2.2⟩
  · intro hne0 heq jl' hjl_or
    rw [ol_bv32_add1]
    exact ih (clvlv, jl', cntv + 1#64, forcedv, i + 1) hdec
      (ol_scan_inv_eq hctx.2.2.2.1 hilt hscan_inv hll_le hll_val hne0 heq hjl_or)
  · intro hne0 hlt_ll jl' hjl_or
    rw [ol_bv32_add1]
    exact ih (clvlv, jl', cntv, forcedv, i + 1) hdec
      (ol_scan_inv_lt hilt hscan_inv hll_le hll_val hne0 hlt_ll hjl_or)

/-- Pure `FC.Head` WP proof of the large-clause branch (`h.confl_type ≠ 1#64`) of
`kissat_one_literal_on_conflict_level`. -/
public theorem oneLit_large_branch_wp (Γ : Env) (F : OneLitExtraFrame)
    (hF : ∀ hp h₁ h₂, OneLitFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    (hDefrag : ∀ a m Q X, oneLitDefragSpecWith F a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hDet : ∀ a m Q X, oneLitDetSpecWith F a m Q X →
      Γ "kissat_determine_new_level" [i64, i64] [i64] a m Q X)
    (hBt : ∀ a m Q X, oneLitBtSpecWith F a m Q X →
      Γ "kissat_backtrack_after_conflict" [i64, i64] [] a m Q X)
    (hAss : ∀ a m Q X, oneLitAsgnSpecWith F a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hUnw : ∀ a m Q X, oneLitUnwSpecWith F a m Q X →
      Γ "kissat_unwatch_large" [i64, i32, i32] [] a m Q X)
    (hPush : ∀ a m Q X, oneLitPushSpecWith F a m Q X →
      Γ "kissat_push_watch" [i64, i32, i32, i32, i32] [.bool] a m Q X)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {hp : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hlen : OneLitLengthsOk h vs) (hw : LearnCutCoreInvW F0 F_cur cut h vs)
    (hlp : SparseWatchLargePairs0 h vs)
    (hconfl : LearnConflictOkCut F_cur cut h vs) (hbin : h.confl_type ≠ 1#64)
    (hm : (OneLitMem hp h vs ⋆ (F hp h ⋆ R)) m)
    (hQ : OneLitPostF F0 F_cur hp h vs F R Q) :
    Func.wp Γ kissat_one_literal_on_conflict_level_body (hp, ()) m Q X := by
  have hEnv : OlEnv Γ F := ⟨⟨hF, hDefrag, hDet, hBt⟩, ⟨hAss, hUnw, hPush⟩⟩
  have har_lt : h.arena_len.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hlen.arena_len_le hlen.arena_cap_lt
  have hcr_lg : h.confl_ref.toNat ∈ arenaClauseRefs h vs.arena ∧
      arenaClauseGarb vs.arena h.confl_ref.toNat = false ∧
      ∀ l ∈ arenaClauseLits vs.arena h.confl_ref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 := by
    rcases hconfl.1 with ⟨h1, _⟩ | ⟨_, href, hng, hf⟩
    · exact absurd h1 hbin
    · exact ⟨href, hng, hf⟩
  have hwf := hw.arena.refs_wf h.confl_ref.toNat hcr_lg.1
  have hwf_bd : h.confl_ref.toNat + 3 + arenaClauseSize vs.arena h.confl_ref.toNat ≤
      h.arena_len.toNat := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
  have hcr_lt_dim : h.confl_ref.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 3)
      (Nat.le_add_right _ _)) hwf_bd) har_lt
  let cref : BitVec 32 := h.confl_ref.setWidth 32
  have hcref_eq : cref.toNat = h.confl_ref.toNat :=
    bv64_setWidth32_toNat (Nat.lt_trans hcr_lt_dim (by decide))
  let csz_val := arenaClauseSize vs.arena cref.toNat
  have hcsz_ge3 : 3 ≤ csz_val := by dsimp only [csz_val]; rw [hcref_eq]; exact hwf.2.1
  have hcsz_bd : cref.toNat + 3 + csz_val ≤ h.arena_len.toNat := by
    dsimp only [csz_val]; rw [hcref_eq]; exact hwf_bd
  have hcsz_lt32 : csz_val < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left csz_val _) hcsz_bd) har_lt)
      (by decide)
  have hcr2_bd : cref.toNat + 2 < vs.arena.length :=
    ol_add2_lt (Nat.le_trans hcsz_bd (hlen.arena_len_arr.symm ▸ hlen.arena_len_le))
  have hcsz_raw : vs.arena[cref.toNat + 2]'hcr2_bd = BitVec.ofNat 32 csz_val := by
    apply BitVec.eq_of_toNat_eq
    rw [bv32_ofNat_toNat hcsz_lt32]
    dsimp only [csz_val]; unfold arenaClauseSize
    rw [List.getElem?_eq_getElem hcr2_bd, Option.getD_some]
  have hctx : OlLargeCtx F0 F_cur cut csz_val h vs cref :=
    ⟨⟨⟨hlen, hw, hlp, hconfl⟩, ⟨hbin, hcr_lg.1, hcr_lg.2.1, hcr_lg.2.2⟩⟩,
     ⟨⟨hcref_eq, hcref_eq.symm ▸ Nat.lt_trans hcr_lt_dim (by decide), rfl, hcsz_ge3⟩,
      ⟨hcsz_bd, hcsz_lt32, oneLit_scan_lits_ok hw hcr_lg.1 hcr_lg.2.1 hcr_lg.2.2 hcref_eq rfl
        hcsz_bd hlen.arena_len_le hlen.arena_len_arr⟩⟩⟩
  have hm_ex := oneLitMem_extract_arena_level hm
  refine func_wp_eq (oneLit_body_eq hp) ?_
  dsimp only [oneLitTopAst]
  refine ol_ld_hdr (by decide) (FullHdr.slice_level h) (ol_sep_assoc_r hm) <|
    ol_ld_hdr (by decide) (FullHdr.slice_arena h) (ol_sep_assoc_r hm) <|
    ol_ld_hdr (by decide) (FullHdr.slice_confl_type h) (ol_sep_assoc_r hm) <|
    ol_jnz_eq rfl rfl (fun heq => absurd heq hbin) (fun _ => ?_)
  dsimp only [oneLitLargeEntryAst]
  refine ol_ld_hdr (by decide) (FullHdr.slice_confl_ref h) (ol_sep_assoc_r hm) <|
    head_wp_trunc (va := h.confl_ref) rfl (by decide) <|
    head_wp_zext (va := cref) rfl (by decide) <|
    head_wp_add (va := cref.setWidth 64) (vb := 3#64) rfl rfl <|
    ol_ld_hdr (by decide) (FullHdr.slice_arena_len h) (ol_sep_assoc_r hm) <|
    ol_jnz_ugt (va := cref.setWidth 64 + 3#64) (vb := h.arena_len) rfl rfl
      (fun hgt => absurd hgt (Nat.not_lt.mpr (by
        rw [bv64_add3_toNat (bv32_setWidth64_toNat cref ▸ Nat.lt_trans
          (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ csz_val) hcsz_bd) har_lt)
          (by decide)), bv32_setWidth64_toNat]
        exact Nat.le_trans (Nat.le_add_right _ csz_val) hcsz_bd))) (fun _ => ?_)
  refine ol_ld_ar_cr2 (cref := cref) hcr2_bd (ol_focus_ar hm_ex) ?_
  rw [hcsz_raw]
  dsimp only [oneLitScanLoopAst]
  refine wp_while_state_pure (ts := [i64, i64, i64, i32, i32])
    (fun st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × Nat =>
      (st.1, st.2.1, st.2.2.1, st.2.2.2.1, BitVec.ofNat 32 st.2.2.2.2, ()))
    (fun st => csz_val - st.2.2.2.2)
    (fun st => OneLitScanInv h vs cref st.2.2.2.1 csz_val st.2.2.2.2 st.1 st.2.1 st.2.2.1) ?_ ?_
  · intro _ hLs
    refine head_wp_jump rfl rfl (hLs (0#64, 0#64, 0#64, 0xFFFFFFFF#32, 0) ?_)
    unfold OneLitScanInv
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.le_refl _,
      fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h0 => absurd h0 (Nat.lt_irrefl _),
      fun h0 => absurd h0 (Nat.lt_irrefl _)⟩
  · rintro _ ⟨clvlv, jlvlv, cntv, forcedv, i⟩ hscan_inv ih
    dsimp only at hscan_inv ih; rw [Blocks.get_here]; dsimp only
    have hi_32 : (BitVec.ofNat 32 i).toNat = i :=
      bv32_ofNat_toNat (Nat.lt_of_le_of_lt hscan_inv.1 hcsz_lt32)
    have hcsz_32 : (BitVec.ofNat 32 csz_val).toNat = csz_val := bv32_ofNat_toNat hcsz_lt32
    refine ol_jnz_ult (va := BitVec.ofNat 32 i) (vb := BitVec.ofNat 32 csz_val) rfl rfl
      (fun hilt_raw => oneLit_scan_body_wp hctx
        (by rw [hi_32, hcsz_32] at hilt_raw; exact hilt_raw) hi_32 hscan_inv hm_ex ih)
      (fun hge_raw => ?_)
    have hi_eq : i = csz_val :=
      Nat.le_antisymm hscan_inv.1 (by rw [hi_32, hcsz_32] at hge_raw; exact hge_raw)
    rcases hi_eq.symm with rfl
    dsimp only [oneLitPostScanAst]
    have hcsz_pos : 0 < csz_val := Nat.lt_of_lt_of_le (by decide : 0 < 3) hcsz_ge3
    have hipos := hscan_inv.2.2.2.2.2.1 hcsz_pos
    refine ol_jnz_eq (va := clvlv) (vb := 0#64) rfl rfl (fun hcl0 => ?_) (fun hcl_ne0 => ?_)
    · have hunsat := oneLit_scan_unsat hw hcr_lg.1 hcr_lg.2.1 hcr_lg.2.2 hcref_eq rfl
        fun q hq => by have := hipos.2.1 q hq; rwa [hcl0] at this
      exact head_wp_ret rfl (hQ 20#64 h vs m (oneLit_large_ret20_post hlen hw hunsat) hm)
    · have hcl_pos : 0 < clvlv.toNat := ol_bv64_ne_zero_pos hcl_ne0
      have hbt_lt := oneLit_large_bt_lt hbin hcref_eq rfl hipos.2.1
      refine wp_join_state0 (fun st : FullHdr × ArrVals × Nat => fun m1 =>
        OneLitBtInv F0 F_cur h st.1 vs st.2.1 st.2.2 clvlv.toNat ∧
        (OneLitMem hp st.1 st.2.1 ⋆ (F hp st.1 ⋆ R)) m1) ?_ ?_
      · intro _ st m1 hst
        rw [Blocks.get_here]
        exact oneLit_large_pos_loop_wp hEnv hctx hst.1 hcl_pos hscan_inv.2.1 hipos.1
          (hscan_inv.2.2.2.2.2.2 hcsz_pos) hst.2 hQ
      · intro Jbt hJbt
        refine ol_ld_hdr (by decide) (FullHdr.slice_cur_level h) (ol_sep_assoc_r hm) <|
          ol_jnz_ult rfl rfl (fun hlt_cl => ?_) (fun hle_cl => ?_)
        · refine head_wp_call rfl <| hBt _ _ _ _
            ⟨F0, F_cur, h, vs, R, hlen, hw.toLearnOtfsCoreInvW,
              fun hlt => Nat.lt_of_lt_of_le hlt (Nat.le_trans hw.cur_level_le
                (Nat.le_trans hlen.trail_end_le hlen.cur_vars_le)),
              hm, fun te1 prop1 cl1 unass1 ta1 ba1 hl1 qsi1 qss1 vs1 m1 hbt1 hm1_c => ?_⟩
          have ⟨cut1, hobt⟩ := oneLit_after_bt_call hlen hw hconfl rfl hcl_pos hlt_cl hbt_lt hbt1
          exact head_wp_jump rfl rfl
            (hJbt (backtrackHdr h te1 prop1 cl1 unass1 ta1 ba1 hl1 qsi1 qss1, vs1, cut1) m1
              ⟨hobt, hm1_c⟩)
        · have ⟨cut1, hobt⟩ := oneLit_after_bt_keep hlen hw hconfl hcl_pos hscan_inv.2.1 hle_cl
          exact head_wp_jump rfl rfl (hJbt (h, vs, cut1) m ⟨hobt, hm⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Learn
