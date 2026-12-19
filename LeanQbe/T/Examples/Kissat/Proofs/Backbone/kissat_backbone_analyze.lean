/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas

/-!
# WP Soundness Proof for `kissat_backbone_analyze`
(`Proofs.Backbone.kissat_backbone_analyze`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Backbone

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Src.Backbone
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat`, `BitVec` & Separation Micro-Kit -/

private theorem ba_lit_div2_lt {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) : l / 2 < mv :=
  Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hl) hcv

private theorem ba_ofNat64_sw32 (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, Common.bv32_setWidth64_toNat,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem ba_addr_u32 (base : BitVec 64) {idx : BitVec 32} {n : Nat} (hn : idx.toNat = n) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn; congr 1; rw [← Common.bv64_mul4_eq, Common.bv32_setWidth64_toNat]; rfl

private theorem ba_addr_u64 (base : BitVec 64) {idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn; exact congrArg (base + ·) (Common.bv64_mul4_eq idx).symm

private theorem ba_addr_u8 (base : BitVec 64) {idx : BitVec 32} {n : Nat} (hn : idx.toNat = n) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * n) := by
  subst hn; congr 1; rw [show i8.bytes = 1 from rfl, Nat.one_mul, ba_ofNat64_sw32]

private theorem ba_add1_64 {k te mv : Nat} {kb : BitVec 64} (he : kb.toNat = k)
    (hk : k < te) (hte : te ≤ mv) (hmv : mv < 2 * dimacsBound) : (kb + 1#64).toNat = k + 1 :=
  he ▸ bv64_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le (he ▸ hk) hte))
    (Nat.lt_trans (Nat.succ_lt_succ hmv) (by decide : 2 * dimacsBound + 1 < 2 ^ 64)))

private theorem ba_getElem_getD {α : Type} {xs : List α} {i : Nat} {d : α} (hi : i < xs.length) :
    xs[i]'hi = xs[i]?.getD d := by rw [List.getElem?_eq_getElem hi, Option.getD_some]

private def BbMem (h : FullHdr) (vs : ArrVals) (hp : BitVec 64) (R : Mem 64 → Prop)
    (mrk : List (BitVec 8)) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ ArrSet h bbAnalyzeArrs { vs with mark := mrk } ⋆ R) m

section Sep
variable {A B C : Mem 64 → Prop} {m : Mem 64}
private theorem sep_f1 (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rw [sep_assoc] at h; exact h
private theorem sep_f2 (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by
  rw [sep_comm A B, sep_assoc] at h; exact h
private theorem sep_u2 (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by
  rw [← sep_assoc, sep_comm B A] at h; exact h
end Sep

private theorem ba_mem_mark_self {h : FullHdr} {vs : ArrVals} {hp : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h bbAnalyzeArrs vs ⋆ R) m) : BbMem h vs hp R vs.mark m := by
  unfold BbMem; rw [arrSet_bbAnalyze]; rw [arrSet_bbAnalyze] at hm; exact hm

private theorem ba_mem_unmark_self {h : FullHdr} {vs : ArrVals} {hp : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : BbMem h vs hp R vs.mark m) :
    (Eq (h.At hp) ⋆ ArrSet h bbAnalyzeArrs vs ⋆ R) m := by
  unfold BbMem at hm; rw [arrSet_bbAnalyze] at hm; rw [arrSet_bbAnalyze]; exact hm

private theorem ba_mem_lvl {h : FullHdr} {vs : ArrVals} {hp : BitVec 64} {R : Mem 64 → Prop}
    {mrk : List (BitVec 8)} {m : Mem 64} (hm : BbMem h vs hp R mrk m) :
    (array (t := i32) h.level vs.level ⋆ (array (t := i32) h.reason vs.reason ⋆
      (array (t := i32) h.trail vs.trail ⋆ (array (t := i8) h.mark mrk ⋆ (Eq (h.At hp) ⋆ R))))) m :=
  by unfold BbMem at hm; rw [arrSet_bbAnalyze] at hm; exact sep_f1 (sep_f1 (sep_f1 (sep_f2 hm)))

private theorem ba_mem_rsn {h : FullHdr} {vs : ArrVals} {hp : BitVec 64} {R : Mem 64 → Prop}
    {mrk : List (BitVec 8)} {m : Mem 64} (hm : BbMem h vs hp R mrk m) :
    (array (t := i32) h.reason vs.reason ⋆ (array (t := i32) h.level vs.level ⋆
      (array (t := i32) h.trail vs.trail ⋆ (array (t := i8) h.mark mrk ⋆ (Eq (h.At hp) ⋆ R))))) m :=
  by unfold BbMem at hm; rw [arrSet_bbAnalyze] at hm; exact sep_f2 (sep_f1 (sep_f1 (sep_f2 hm)))

private theorem ba_mem_trl {h : FullHdr} {vs : ArrVals} {hp : BitVec 64} {R : Mem 64 → Prop}
    {mrk : List (BitVec 8)} {m : Mem 64} (hm : BbMem h vs hp R mrk m) :
    (array (t := i32) h.trail vs.trail ⋆ ((array (t := i32) h.level vs.level ⋆
      array (t := i32) h.reason vs.reason) ⋆ (array (t := i8) h.mark mrk ⋆
        (Eq (h.At hp) ⋆ R)))) m := by
  unfold BbMem at hm; rw [arrSet_bbAnalyze] at hm; exact sep_f2 (sep_f1 (sep_f2 hm))

private theorem ba_mem_mrk {h : FullHdr} {vs : ArrVals} {hp : BitVec 64} {R : Mem 64 → Prop}
    {mrk : List (BitVec 8)} {m : Mem 64} (hm : BbMem h vs hp R mrk m) :
    (array (t := i8) h.mark mrk ⋆ ((Eq (h.At hp) ⋆ (array (t := i32) h.level vs.level ⋆
      array (t := i32) h.reason vs.reason ⋆ array (t := i32) h.trail vs.trail)) ⋆ R)) m := by
  unfold BbMem at hm; rw [arrSet_bbAnalyze, ← sep_assoc (Eq (h.At hp))] at hm; exact sep_f2 hm

private theorem ba_mem_mrk_inv {h : FullHdr} {vs : ArrVals} {hp : BitVec 64} {R : Mem 64 → Prop}
    {mrk : List (BitVec 8)} {m : Mem 64}
    (hm : (array (t := i8) h.mark mrk ⋆ ((Eq (h.At hp) ⋆ (array (t := i32) h.level vs.level ⋆
      array (t := i32) h.reason vs.reason ⋆ array (t := i32) h.trail vs.trail)) ⋆ R)) m) :
    BbMem h vs hp R mrk m := by
  unfold BbMem; rw [arrSet_bbAnalyze, ← sep_assoc (Eq (h.At hp))]; exact sep_u2 hm

/-! ## 1. `O(1)` Head-Step & Memory Combinators -/

private def baLdHdr (hp : BitVec 64) (off : Nat) (k : Val i64 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p => .load i64 (.var p.1) k

private def baLd32 (p : BitVec 64) (idx : BitVec 32) (k : Val i32 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var p, .var p2.1, ())) fun pa => .load i32 (.var pa.1) k

private def baLd32Shr1 (p : BitVec 64) (x : BitVec 32) (k : Val i32 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .let_ (Op.mk (.lshr i32) (.var x, .imm 1, ())) fun p0 => baLd32 p p0.1 k

private def baLd32_64 (p idx : BitVec 64) (k : Val i32 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p, .var p1.1, ())) fun pa => .load i32 (.var pa.1) k

private def baLd8 (p : BitVec 64) (idx : BitVec 32) (k : Val i8 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p, .var p1.1, ())) fun pa => .load i8 (.var pa.1) k

private def baSt8 (p : BitVec 64) (idx v : BitVec 32) (k : Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p, .var p1.1, ())) fun pa =>
  .let_ (Op.mk (.trunc 32 8) (.imm v, ())) fun pv => .store (t := i8) (.var pv.1) (.var pa.1) k

private def baSt8Shr1 (p : BitVec 64) (x v : BitVec 32) (k : Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .let_ (Op.mk (.lshr i32) (.var x, .imm 1, ())) fun p0 => baSt8 p p0.1 v k

private def baCmpJnz {n : Nat} (op : CmpOp) (a b : Arg Val (.bits n))
    (e1 e2 : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  .let_ (Op.mk (.cmp op (.bits n) .bool rfl) (a, b, ())) fun c => .jnz (.var c.1) e1 e2

private def baMrk0Jnz (op : CmpOp) (x : BitVec 8) (e1 e2 : Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun a =>
  .let_ (Op.mk (.zext 8 32) (.var x, ())) fun b =>
  .let_ (Op.mk (.zext 8 32) (.var a.1, ())) fun c => baCmpJnz op (.var b.1) (.var c.1) e1 e2

section StepComb
variable {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64} {R : Mem 64 → Prop}
variable {h : FullHdr} {vs : ArrVals} {hp : BitVec 64} {mrk : List (BitVec 8)}
variable {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i32]}

private theorem ba_ld_hdr {val : BitVec 64} {off : Nat} {k : Val i64 → Expr Val Cont [i32]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : BbMem h vs hp R mrk m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (baLdHdr hp off k) m :=
  head_wp_add rfl rfl <| by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp
    have hm1 : (bytes hp h.toBytes ⋆ (ArrSet h bbAnalyzeArrs { vs with mark := mrk } ⋆ R)) m :=
      sep_f1 hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk

private theorem ba_ld_lvl_shr1 {x : BitVec 32} {k : Val i32 → Expr Val Cont [i32]}
    (hlt : x.toNat / 2 < vs.level.length) (hm : BbMem h vs hp R mrk m)
    (hk : wp Γ Q X (k (vs.level[x.toNat / 2]?.getD 0#32)) m) :
    wp Γ Q X (baLd32Shr1 h.level x k) m :=
  head_wp_lshr_imm rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide)
      (ba_addr_u32 h.level (bv32_shr1_toNat x)) hlt (ba_mem_lvl hm)
      (ba_getElem_getD hlt ▸ hk)

private theorem ba_ld_rsn {idx : BitVec 32} {i : Nat} {k : Val i32 → Expr Val Cont [i32]}
    (hi : idx.toNat = i) (hlt : i < vs.reason.length) (hm : BbMem h vs hp R mrk m)
    (hk : wp Γ Q X (k (vs.reason[i]?.getD 0xFFFFFFFF#32)) m) :
    wp Γ Q X (baLd32 h.reason idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ba_addr_u32 h.reason hi) hlt (ba_mem_rsn hm)
      (ba_getElem_getD hlt ▸ hk)

private theorem ba_ld_trl {idx : BitVec 64} {i : Nat} {k : Val i32 → Expr Val Cont [i32]}
    (hi : idx.toNat = i) (hlt : i < vs.trail.length) (hm : BbMem h vs hp R mrk m)
    (hk : wp Γ Q X (k (vs.trail[i]?.getD 0#32)) m) :
    wp Γ Q X (baLd32_64 h.trail idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ba_addr_u64 h.trail hi) hlt (ba_mem_trl hm)
      (ba_getElem_getD hlt ▸ hk)

private theorem ba_ld_mrk {idx : BitVec 32} {i : Nat} {k : Val i8 → Expr Val Cont [i32]}
    (hi : idx.toNat = i) (hlt : i < mrk.length) (hm : BbMem h vs hp R mrk m)
    (hk : wp Γ Q X (k (mrk[i]?.getD 0#8)) m) :
    wp Γ Q X (baLd8 h.mark idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (ba_addr_u8 h.mark hi) hlt (ba_mem_mrk hm)
      (ba_getElem_getD hlt ▸ hk)

private theorem ba_st_mrk {idx v : BitVec 32} {i : Nat} {k : Expr Val Cont [i32]}
    (hi : idx.toNat = i) (hlt : i < mrk.length) (hm : BbMem h vs hp R mrk m)
    (hk : ∀ m', BbMem h vs hp R (mrk.set i (v.truncate 8)) m' → wp Γ Q X k m') :
    wp Γ Q X (baSt8 h.mark idx v k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i8) (by decide) (ba_addr_u8 h.mark hi) hlt (ba_mem_mrk hm)
      fun m' hm' => hk m' (ba_mem_mrk_inv hm')

private theorem ba_st_mrk_shr1 {x v : BitVec 32} {k : Expr Val Cont [i32]}
    (hlt : x.toNat / 2 < mrk.length) (hm : BbMem h vs hp R mrk m)
    (hk : ∀ m', BbMem h vs hp R (mrk.set (x.toNat / 2) (v.truncate 8)) m' → wp Γ Q X k m') :
    wp Γ Q X (baSt8Shr1 h.mark x v k) m :=
  head_wp_lshr_imm rfl (by decide) <| ba_st_mrk (bv32_shr1_toNat x) hlt hm hk

private theorem ba_jnz_eq (hT : a.val = b.val → wp Γ Q X e₁ m)
    (hF : a.val ≠ b.val → wp Γ Q X e₂ m) : wp Γ Q X (baCmpJnz .eq a b e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem ba_jnz_ne (hT : a.val ≠ b.val → wp Γ Q X e₁ m)
    (hF : a.val = b.val → wp Γ Q X e₂ m) : wp Γ Q X (baCmpJnz .ne a b e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem ba_jnz_ult (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : ¬ a.val.toNat < b.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (baCmpJnz .ult a b e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (of_decide_eq_false hf))

private theorem ba_jnz_ugt (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (baCmpJnz .ugt a b e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem ba_mrk0_eq {x : BitVec 8} (hT : x = 0#8 → wp Γ Q X e₁ m)
    (hF : x ≠ 0#8 → wp Γ Q X e₂ m) : wp Γ Q X (baMrk0Jnz .eq x e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    ba_jnz_eq (fun h => hT ((bv8_zext32_eq0 x).mp h))
      (fun h => hF fun h0 => h ((bv8_zext32_eq0 x).mpr h0))

private theorem ba_mrk0_ne {x : BitVec 8} (hT : x ≠ 0#8 → wp Γ Q X e₁ m)
    (hF : x = 0#8 → wp Γ Q X e₂ m) : wp Γ Q X (baMrk0Jnz .ne x e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    ba_jnz_ne (fun h => hT fun h0 => h ((bv8_zext32_eq0 x).mpr h0))
      (fun h => hF ((bv8_zext32_eq0 x).mp h))

end StepComb

/-! ## 2. Loop Invariants & Pure Trace Lemmas -/

private def BbAnalyzeOutInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (hp : BitVec 64) (R : Mem 64 → Prop) (st : BitVec 64 × BitVec 32 × List (BitVec 8))
    (m' : Mem 64) : Prop :=
  st.2.2.length = h.max_vars.toNat ∧
  (∀ v < h.max_vars.toNat, st.2.2[v]?.getD 0#8 ≠ 0#8 →
    ∃ i, h.res_sz.toNat ≤ i ∧ i < h.trail_end.toNat ∧
      (vs.trail[i]?.getD 0#32).toNat / 2 = v) ∧
  (st.2.1 ≠ 0xFFFFFFFF#32 →
    st.2.1.toNat < 2 * h.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [st.2.1.toNat ^^^ 1])) ∧
  BbMem h vs hp R st.2.2 m'

private def BbAnalyzeTraceInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (hp : BitVec 64) (saved : Nat) (R : Mem 64 → Prop)
    (st : BitVec 64 × List (BitVec 8)) (m' : Mem 64) : Prop :=
  st.2.length = h.max_vars.toNat ∧
  h.res_sz.toNat ≤ st.1.toNat ∧ st.1.toNat ≤ h.trail_end.toNat ∧
  (∃ i1 i2, h.res_sz.toNat ≤ i1 ∧ i1 < i2 ∧ saved ≤ i2 ∧ i2 < st.1.toNat ∧
    (∀ v < h.max_vars.toNat, st.2[v]?.getD 0#8 ≠ 0#8 ↔
      v = (vs.trail[i1]?.getD 0#32).toNat / 2 ∨
      v = (vs.trail[i2]?.getD 0#32).toNat / 2) ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vs.trail[i1]?.getD 0#32).toNat ^^^ 1,
                  (vs.trail[i2]?.getD 0#32).toNat ^^^ 1])) ∧
  BbMem h vs hp R st.2 m'

private def BbAnalyzeClearInv (h : FullHdr) (vs : ArrVals) (hp : BitVec 64) (R : Mem 64 → Prop)
    (st : BitVec 64 × List (BitVec 8)) (m' : Mem 64) : Prop :=
  st.2.length = h.max_vars.toNat ∧
  h.res_sz.toNat ≤ st.1.toNat ∧ st.1.toNat ≤ h.trail_end.toNat ∧
  (∀ v < h.max_vars.toNat, st.2[v]?.getD 0#8 ≠ 0#8 →
    ∃ i, st.1.toNat ≤ i ∧ i < h.trail_end.toNat ∧
      (vs.trail[i]?.getD 0#32).toNat / 2 = v) ∧
  BbMem h vs hp R st.2 m'

private theorem bb_analyze_init_trace {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {c0 c1 : BitVec 32} {saved : Nat} (hpre : BbAnalyzePre F_cur h vs c0 c1 saved)
    {idx0 idx1 : Nat} (hidx0_ge : saved ≤ idx0) (hidx0_lt : idx0 < h.trail_end.toNat)
    (hidx0_eq : (vs.trail[idx0]?.getD 0#32).toNat = c0.toNat ^^^ 1)
    (hidx1_ge : h.res_sz.toNat ≤ idx1) (hidx1_lt : idx1 < h.trail_end.toNat)
    (hidx1_eq : (vs.trail[idx1]?.getD 0#32).toNat = c1.toNat ^^^ 1)
    (hidx_ne : idx0 ≠ idx1) {hp : BitVec 64} {R : Mem 64 → Prop} {mt : Mem 64}
    (hmt : BbMem h vs hp R ((vs.mark.set (c0.toNat / 2) 1#8).set (c1.toNat / 2) 1#8) mt) :
    BbAnalyzeTraceInv F_cur h vs hp saved R
      (h.trail_end, (vs.mark.set (c0.toNat / 2) 1#8).set (c1.toNat / 2) 1#8) mt := by
  have hm_len : vs.mark.length = h.max_vars.toNat := hpre.hdr_ok.arrs_ok .mark (by decide)
  have hc0v : c0.toNat / 2 < h.max_vars.toNat := ba_lit_div2_lt hpre.c0_lt hpre.hdr_ok.cur_vars_le
  have hc1v : c1.toNat / 2 < h.max_vars.toNat := ba_lit_div2_lt hpre.c1_lt hpre.hdr_ok.cur_vars_le
  have hmi_iff : ∀ v < h.max_vars.toNat,
      ((vs.mark.set (c0.toNat / 2) 1#8).set (c1.toNat / 2) 1#8)[v]?.getD 0#8 ≠ 0#8 ↔
        v = c0.toNat / 2 ∨ v = c1.toNat / 2 := fun v hv => by
    by_cases h1 : v = c1.toNat / 2
    · subst h1
      rw [List.getElem?_set_self (by rw [List.length_set, hm_len]; exact hc1v), Option.getD_some]
      exact ⟨fun _ => Or.inr rfl, fun _ => by decide⟩
    · rw [List.getElem?_set_ne (Ne.symm h1)]
      by_cases h0 : v = c0.toNat / 2
      · subst h0
        rw [List.getElem?_set_self (hm_len ▸ hc0v), Option.getD_some]
        exact ⟨fun _ => Or.inl rfl, fun _ => by decide⟩
      · rw [List.getElem?_set_ne (Ne.symm h0), hpre.trail_ok.mrk_zero v hv]
        exact ⟨fun hne => absurd rfl hne,
          fun ho => ho.elim (fun he => absurd he h0) (fun he => absurd he h1)⟩
  refine ⟨by rw [List.length_set, List.length_set, hm_len],
    Nat.le_trans hpre.saved0_le (Nat.le_of_lt hpre.probe_seg.1), Nat.le_refl _, ?_, hmt⟩
  rcases Nat.lt_or_gt_of_ne hidx_ne with h01 | h10
  · refine ⟨idx0, idx1, Nat.le_trans hpre.saved0_le hidx0_ge, h01,
      Nat.le_trans hidx0_ge (Nat.le_of_lt h01), hidx1_lt, fun v hv => by
        rw [hidx0_eq, hidx1_eq, nat_xor1_div2, nat_xor1_div2]; exact hmi_iff v hv,
      by rw [hidx0_eq, hidx1_eq, nat_xor1_xor1, nat_xor1_xor1]; exact hpre.ent_c⟩
  · refine ⟨idx1, idx0, hidx1_ge, h10, hidx0_ge, hidx0_lt, fun v hv => by
      rw [hidx0_eq, hidx1_eq, nat_xor1_div2, nat_xor1_div2, or_comm]; exact hmi_iff v hv,
      by rw [hidx0_eq, hidx1_eq, nat_xor1_xor1, nat_xor1_xor1]; exact bb_entails_comm2 hpre.ent_c⟩

private theorem bb_analyze_clear_mrk2 {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {c0 c1 : BitVec 32} {saved : Nat} (hpre : BbAnalyzePre F_cur h vs c0 c1 saved)
    {mrk_c : List (BitVec 8)} (hmc_len : mrk_c.length = h.max_vars.toNat)
    (hmc_dom : ∀ v < h.max_vars.toNat, mrk_c[v]?.getD 0#8 ≠ 0#8 →
      ∃ i, h.res_sz.toNat ≤ i ∧ i < h.trail_end.toNat ∧
        (vs.trail[i]?.getD 0#32).toNat / 2 = v) :
    let mrk_c2 := (mrk_c.set (c0.toNat / 2) 0#8).set (c1.toNat / 2) 0#8
    mrk_c2.length = h.max_vars.toNat ∧
    ∀ v < h.max_vars.toNat, mrk_c2[v]?.getD 0#8 ≠ 0#8 →
      ∃ i, h.res_sz.toNat ≤ i ∧ i < h.trail_end.toNat ∧
        (vs.trail[i]?.getD 0#32).toNat / 2 = v := by
  have hc0v : c0.toNat / 2 < mrk_c.length :=
    hmc_len.symm ▸ ba_lit_div2_lt hpre.c0_lt hpre.hdr_ok.cur_vars_le
  have hc1v : c1.toNat / 2 < (mrk_c.set (c0.toNat / 2) 0#8).length := by
    rw [List.length_set, hmc_len]; exact ba_lit_div2_lt hpre.c1_lt hpre.hdr_ok.cur_vars_le
  refine ⟨by rw [List.length_set, List.length_set, hmc_len], fun v hv hnz => ?_⟩
  by_cases h1 : v = c1.toNat / 2
  · subst h1; rw [List.getElem?_set_self hc1v, Option.getD_some] at hnz; exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm h1)] at hnz
    by_cases h0 : v = c0.toNat / 2
    · subst h0; rw [List.getElem?_set_self hc0v, Option.getD_some] at hnz; exact absurd rfl hnz
    · rw [List.getElem?_set_ne (Ne.symm h0)] at hnz; exact hmc_dom v hv hnz

private theorem bb_analyze_trace_nz_dom {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {c0 c1 : BitVec 32} {saved : Nat} (hpre : BbAnalyzePre F_cur h vs c0 c1 saved)
    {t : BitVec 64} {mrk_t : List (BitVec 8)}
    {i1 i2 : Nat} (hi12 : i1 < i2) (hi2_lt : i2 < t.toNat) (ht_le : t.toNat ≤ h.trail_end.toNat)
    (hdom : ∀ v < h.max_vars.toNat, mrk_t[v]?.getD 0#8 ≠ 0#8 →
      v = (vs.trail[i1]?.getD 0#32).toNat / 2 ∨ v = (vs.trail[i2]?.getD 0#32).toNat / 2)
    (hm_znz : mrk_t[(vs.trail[t.toNat - 1]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8) :
    t.toNat - 1 = i2 := by
  have ht_pos : 0 < t.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hi2_lt
  have ht1_lt : t.toNat - 1 < h.trail_end.toNat :=
    Nat.lt_of_lt_of_le (Nat.sub_lt ht_pos Nat.zero_lt_one) ht_le
  have hi2_te : i2 < h.trail_end.toNat := Nat.lt_of_lt_of_le hi2_lt ht_le
  have hzv_lt : (vs.trail[t.toNat - 1]?.getD 0#32).toNat / 2 < h.max_vars.toNat :=
    ba_lit_div2_lt (hpre.trail_ok.trl_lits_lt _ ht1_lt) hpre.hdr_ok.cur_vars_le
  rcases hdom _ hzv_lt hm_znz with he1 | he2
  · have h := hpre.trail_ok.trl_vars_nodup _ i1 ht1_lt (Nat.lt_trans hi12 hi2_te) he1
    exact absurd hi12 (Nat.not_lt_of_ge (h ▸ Nat.le_sub_one_of_lt hi2_lt))
  · exact hpre.trail_ok.trl_vars_nodup _ i2 ht1_lt hi2_te he2

private theorem bb_analyze_clear_mrk1_dom {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {c0 c1 : BitVec 32} {saved : Nat} (hpre : BbAnalyzePre F_cur h vs c0 c1 saved)
    {mrk_t : List (BitVec 8)} (hmt_len : mrk_t.length = h.max_vars.toNat)
    {i1 i2 : Nat} (hi12 : i1 < i2) (hi2_lt : i2 < h.trail_end.toNat)
    (hdom : ∀ v < h.max_vars.toNat, mrk_t[v]?.getD 0#8 ≠ 0#8 ↔
      v = (vs.trail[i1]?.getD 0#32).toNat / 2 ∨ v = (vs.trail[i2]?.getD 0#32).toNat / 2) :
    let v2 := (vs.trail[i2]?.getD 0#32).toNat / 2
    let mrk1 := mrk_t.set v2 0#8
    mrk1.length = h.max_vars.toNat ∧
    ∀ v < h.max_vars.toNat, mrk1[v]?.getD 0#8 ≠ 0#8 ↔
      v = (vs.trail[i1]?.getD 0#32).toNat / 2 := by
  intro v2 mrk1
  have hv2_mrk : v2 < mrk_t.length :=
    hmt_len.symm ▸ ba_lit_div2_lt (hpre.trail_ok.trl_lits_lt i2 hi2_lt) hpre.hdr_ok.cur_vars_le
  have hv1_ne_v2 : (vs.trail[i1]?.getD 0#32).toNat / 2 ≠ v2 := fun he =>
    Nat.ne_of_lt hi12 (hpre.trail_ok.trl_vars_nodup i1 i2 (Nat.lt_trans hi12 hi2_lt) hi2_lt he)
  refine ⟨by rw [List.length_set, hmt_len], fun v hv => by
    dsimp only [mrk1]
    by_cases he : v = v2
    · subst he; rw [List.getElem?_set_self hv2_mrk, Option.getD_some]
      exact ⟨fun hne => absurd rfl hne, fun h => absurd h.symm hv1_ne_v2⟩
    · rw [List.getElem?_set_ne (Ne.symm he), hdom v hv]
      exact ⟨fun ho => ho.elim id fun h2 => absurd h2 he, Or.inl⟩⟩

private theorem bb_analyze_trace_res {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {c0 c1 : BitVec 32} {saved : Nat} (hpre : BbAnalyzePre F_cur h vs c0 c1 saved)
    {t : BitVec 64} {mrk_t : List (BitVec 8)} (hmt_len : mrk_t.length = h.max_vars.toNat)
    (ht_le : t.toNat ≤ h.trail_end.toNat)
    {i1 i2 : Nat} (hi1_ge : h.res_sz.toNat ≤ i1) (hi12 : i1 < i2) (hi2_sav : saved ≤ i2)
    (hi2_lt : i2 < t.toNat) (hi2_eq : t.toNat - 1 = i2)
    (hdom : ∀ v < h.max_vars.toNat, mrk_t[v]?.getD 0#8 ≠ 0#8 ↔
      v = (vs.trail[i1]?.getD 0#32).toNat / 2 ∨ v = (vs.trail[i2]?.getD 0#32).toNat / 2)
    (hent2 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vs.trail[i1]?.getD 0#32).toNat ^^^ 1,
                  (vs.trail[i2]?.getD 0#32).toNat ^^^ 1]))
    {z rsn : BitVec 32} (hz_eq : z = vs.trail[t.toNat - 1]?.getD 0#32)
    (hrsn_eq : rsn = vs.reason[z.toNat / 2]?.getD 0xFFFFFFFF#32)
    (hrsn_ne_ff : rsn ≠ 0xFFFFFFFF#32) :
    let p_l := (rsn &&& pwLitMask) ^^^ 1#32
    let v2 := z.toNat / 2
    let mrk1 := mrk_t.set v2 0#8
    p_l.toNat < 2 * h.cur_vars.toNat ∧
    (mrk1[p_l.toNat / 2]?.getD 0#8 ≠ 0#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [p_l.toNat ^^^ 1])) ∧
    (mrk1[p_l.toNat / 2]?.getD 0#8 = 0#8 →
      ∃ j1 j2, h.res_sz.toNat ≤ j1 ∧ j1 < j2 ∧ saved ≤ j2 ∧ j2 < t.toNat - 1 ∧
        (∀ v < h.max_vars.toNat, (mrk1.set (p_l.toNat / 2) 1#8)[v]?.getD 0#8 ≠ 0#8 ↔
          v = (vs.trail[j1]?.getD 0#32).toNat / 2 ∨
          v = (vs.trail[j2]?.getD 0#32).toNat / 2) ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [(vs.trail[j1]?.getD 0#32).toNat ^^^ 1,
                      (vs.trail[j2]?.getD 0#32).toNat ^^^ 1])) := by
  intro p_l v2 mrk1
  have hi2_te : i2 < h.trail_end.toNat := Nat.lt_of_lt_of_le hi2_lt ht_le
  have hrsn_get : vs.reason[(vs.trail[i2]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = rsn := by
    rw [← hi2_eq, ← hz_eq, hrsn_eq]
  have hi2_gt_s : saved < i2 := Nat.lt_of_le_of_ne hi2_sav fun he => by
    rw [← he, hpre.rsn_sav] at hrsn_get; exact hrsn_ne_ff hrsn_get.symm
  obtain ⟨_, _, hent_z, j, hj_ge, hj_lt, hj_eq⟩ :=
    (hpre.probe_seg.2.2 i2 hi2_sav hi2_te).2 hi2_gt_s
  rw [hrsn_get] at hent_z hj_eq
  have hp_eq : p_l.toNat = (vs.trail[j]?.getD 0#32).toNat := by
    dsimp only [p_l]; rw [bv32_xor1_toNat, hj_eq]
  have hj_te : j < h.trail_end.toNat := Nat.lt_trans hj_lt hi2_te
  have hp_lt : p_l.toNat < 2 * h.cur_vars.toNat := hp_eq ▸ hpre.trail_ok.trl_lits_lt j hj_te
  have hpv_lt : p_l.toNat / 2 < h.max_vars.toNat := ba_lit_div2_lt hp_lt hpre.hdr_ok.cur_vars_le
  obtain ⟨hm1_len, hm1_iff⟩ := bb_analyze_clear_mrk1_dom hpre hmt_len hi12 hi2_te hdom
  have hm1_eq : mrk1 = mrk_t.set ((vs.trail[i2]?.getD 0#32).toNat / 2) 0#8 := by
    dsimp only [mrk1, v2]; rw [hz_eq, hi2_eq]
  have hent_res : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [p_l.toNat ^^^ 1, (vs.trail[i1]?.getD 0#32).toNat ^^^ 1]) := by
    refine backbone_resolve2 (bb_entails_comm2 hent2) ?_
    dsimp only [p_l]; rw [bv32_xor1_toNat, nat_xor1_xor1]; exact hent_z
  refine ⟨hp_lt, fun hm1_pnz => ?_, fun hm1_pz => ?_⟩
  · rw [hm1_eq] at hm1_pnz
    have hj_eq_i1 : j = i1 :=
      hpre.trail_ok.trl_vars_nodup j i1 hj_te (Nat.lt_trans hi12 hi2_te)
        (by rw [← hp_eq]; exact (hm1_iff _ hpv_lt).mp hm1_pnz)
    exact backbone_collapse_eq (by rw [← hj_eq_i1, ← hp_eq] at hent_res; exact hent_res)
  · have hj_ne_i1 : j ≠ i1 := fun he => by
      subst he; have hnz := (hm1_iff _ hpv_lt).mpr (by rw [hp_eq])
      rw [← hm1_eq] at hnz; exact hnz hm1_pz
    have hm1_pv : p_l.toNat / 2 < mrk1.length := by rw [hm1_eq, hm1_len]; exact hpv_lt
    have hm2_iff : ∀ v < h.max_vars.toNat,
        (mrk1.set (p_l.toNat / 2) 1#8)[v]?.getD 0#8 ≠ 0#8 ↔
          v = (vs.trail[j]?.getD 0#32).toNat / 2 ∨
          v = (vs.trail[i1]?.getD 0#32).toNat / 2 := fun v hv => by
      by_cases he : v = p_l.toNat / 2
      · subst he; rw [List.getElem?_set_self hm1_pv, Option.getD_some]
        exact ⟨fun _ => Or.inl (by rw [hp_eq]), fun _ => by decide⟩
      · rw [List.getElem?_set_ne (Ne.symm he), hm1_eq, hm1_iff v hv]
        exact ⟨Or.inr, fun ho => ho.elim (fun h_eq => absurd (by rw [hp_eq]; exact h_eq) he) id⟩
    rcases Nat.lt_or_gt_of_ne hj_ne_i1 with hji | hij
    · exact ⟨j, i1, Nat.le_trans hpre.saved0_le hj_ge, hji,
        Nat.le_trans hj_ge (Nat.le_of_lt hji), hi2_eq.symm ▸ hi12, hm2_iff,
        by rwa [hp_eq] at hent_res⟩
    · exact ⟨i1, j, hi1_ge, hij, hj_ge, hi2_eq.symm ▸ hj_lt,
        fun v hv => by rw [or_comm]; exact hm2_iff v hv,
        bb_entails_comm2 (by rwa [hp_eq] at hent_res)⟩

/-! ## 3. Clear-Loop & Resolution-Step WP Lemmas -/

private theorem bb_analyze_clear_grp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {c0 c1 : BitVec 32} {saved : Nat}
    {hp : BitVec 64} {R : Mem 64 → Prop} (hpre : BbAnalyzePre F_cur h vs c0 c1 saved)
    {t_c : BitVec 64} {res : BitVec 32} {mrk_c : List (BitVec 8)} {m_cl : Mem 64}
    (hout : BbAnalyzeOutInv F_cur h vs hp R (t_c, res, mrk_c) m_cl)
    (hQ : ∀ (uip : BitVec 32) (mrk' : List (BitVec 8)) (m' : Mem 64),
      BbAnalyzePost F_cur h uip mrk' →
      (Eq (h.At hp) ⋆ ArrSet h bbAnalyzeArrs { vs with mark := mrk' } ⋆ R) m' →
      Q (uip, ()) m') :
    wp Γ Q X
      (baSt8Shr1 h.mark c0 0#32 <| baSt8Shr1 h.mark c1 0#32 <|
        Expr.group (sig := [[i64]])
          (fun Js => Blocks.cons (fun p_9 =>
            baLdHdr hp 144 fun ld =>
              baCmpJnz .ult (.var p_9.1) (.var ld)
                (baLd32_64 h.trail p_9.1 fun trl_l =>
                  baSt8Shr1 h.mark trl_l 0#32 <|
                    .let_ (Op.mk (.add i64) (.var p_9.1, .imm 1, ())) fun p_13 =>
                      .jump Js.1 (.var p_13.1, ()))
                (.ret (.var res, ()))) Blocks.nil)
          (fun Js => .jump Js.1 (.var h.res_sz, ()))) m_cl := by
  rcases hout with ⟨hmc_len, hmc_dom, hres_ok, hm_cl⟩
  have htrl_len : vs.trail.length = h.max_vars.toNat := hpre.hdr_ok.arrs_ok .trail (by decide)
  have hc0v : c0.toNat / 2 < mrk_c.length :=
    hmc_len.symm ▸ ba_lit_div2_lt hpre.c0_lt hpre.hdr_ok.cur_vars_le
  have hc1v : c1.toNat / 2 < (mrk_c.set (c0.toNat / 2) 0#8).length := by
    rw [List.length_set, hmc_len]; exact ba_lit_div2_lt hpre.c1_lt hpre.hdr_ok.cur_vars_le
  refine ba_st_mrk_shr1 hc0v hm_cl fun m1 hm1 => ba_st_mrk_shr1 hc1v hm1 fun m2 hm2 => ?_
  obtain ⟨hmc2_len, hmc2_dom⟩ := bb_analyze_clear_mrk2 hpre hmc_len hmc_dom
  refine wp_while_state1 (fun st : BitVec 64 × List (BitVec 8) => st.1)
    (fun st => h.trail_end.toNat - st.1.toNat) (BbAnalyzeClearInv h vs hp R)
    (fun _ hJk => hJk (h.res_sz, _) m2
      ⟨hmc2_len, Nat.le_refl _, Nat.le_trans hpre.saved0_le (Nat.le_of_lt hpre.probe_seg.1),
       hmc2_dom, hm2⟩) ?_
  rintro Jk ⟨k, mrk_k⟩ mk ⟨hmk_len, hk_ge, hk_le, hmk_dom, hmk⟩ ihk
  rw [Blocks.get_here]
  refine ba_ld_hdr (by decide) (FullHdr.slice_trail_end h) hmk <| ba_jnz_ult (fun hk_lt => ?_)
    fun hnk => ?_
  · have hk_trl : k.toNat < vs.trail.length :=
      htrl_len.symm ▸ Nat.lt_of_lt_of_le hk_lt hpre.hdr_ok.trail_end_le
    let zk := vs.trail[k.toNat]?.getD 0#32
    have hzk_mrk : zk.toNat / 2 < mrk_k.length :=
      hmk_len.symm ▸ ba_lit_div2_lt (hpre.trail_ok.trl_lits_lt k.toNat hk_lt)
        hpre.hdr_ok.cur_vars_le
    refine ba_ld_trl rfl hk_trl hmk <| ba_st_mrk_shr1 hzk_mrk hmk fun mk' hmk' =>
      head_wp_add rfl rfl ?_
    have hk1 : (k + 1#64).toNat = k.toNat + 1 :=
      ba_add1_64 rfl hk_lt hpre.hdr_ok.trail_end_le hpre.hdr_ok.max_vars_lt
    refine ihk (k + 1#64, mrk_k.set (zk.toNat / 2) 0#8) mk'
      (hk1 ▸ Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _))
      ⟨by rw [List.length_set, hmk_len], hk1 ▸ Nat.le_trans hk_ge (Nat.le_succ _),
       hk1 ▸ Nat.succ_le_of_lt hk_lt, fun v hv hnz => ?_, hmk'⟩
    have hv_ne : v ≠ zk.toNat / 2 := fun he => by
      subst he; rw [List.getElem?_set_self hzk_mrk, Option.getD_some] at hnz; exact hnz rfl
    rw [List.getElem?_set_ne hv_ne.symm] at hnz
    obtain ⟨i, hi1, hi2, hieq⟩ := hmk_dom v hv hnz
    have hi_ne : i ≠ k.toNat := fun he => hv_ne (he ▸ hieq).symm
    exact ⟨i, hk1 ▸ Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hi1 hi_ne.symm), hi2, hieq⟩
  · have hk_eq : k.toNat = h.trail_end.toNat := Nat.le_antisymm hk_le (Nat.le_of_not_lt hnk)
    exact head_wp_ret rfl <| hQ res mrk_k mk
      ⟨hmk_len, fun v hv => Classical.byContradiction fun hnz => by
        obtain ⟨i, hi1, hi2, _⟩ := hmk_dom v hv hnz
        exact Nat.not_lt_of_ge (hk_eq ▸ hi1) hi2, hres_ok⟩ hmk

private theorem bb_analyze_trace_res_grp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {c0 c1 : BitVec 32} {saved : Nat}
    {hp t : BitVec 64} {R : Mem 64 → Prop} (hpre : BbAnalyzePre F_cur h vs c0 c1 saved)
    {mrk_t : List (BitVec 8)} (hmt_len : mrk_t.length = h.max_vars.toNat)
    (ht_le : t.toNat ≤ h.trail_end.toNat)
    {i1 i2 : Nat} (hi1_ge : h.res_sz.toNat ≤ i1) (hi12 : i1 < i2) (hi2_sav : saved ≤ i2)
    (hi2_lt : i2 < t.toNat) (hi2_eq : t.toNat - 1 = i2)
    (hdom : ∀ v < h.max_vars.toNat, mrk_t[v]?.getD 0#8 ≠ 0#8 ↔
      v = (vs.trail[i1]?.getD 0#32).toNat / 2 ∨ v = (vs.trail[i2]?.getD 0#32).toNat / 2)
    (hent2 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vs.trail[i1]?.getD 0#32).toNat ^^^ 1,
                  (vs.trail[i2]?.getD 0#32).toNat ^^^ 1]))
    {z rsn : BitVec 32} (hz_eq : z = vs.trail[t.toNat - 1]?.getD 0#32)
    (hrsn_eq : rsn = vs.reason[z.toNat / 2]?.getD 0xFFFFFFFF#32)
    (hrsn_ne_ff : rsn ≠ 0xFFFFFFFF#32) {mpk : Mem 64}
    (hmpk : BbMem h vs hp R (mrk_t.set (z.toNat / 2) 0#8) mpk)
    {B : Cont [i64, i32]} {L : Cont [i64]}
    (hB : ∀ st m'', BbAnalyzeOutInv F_cur h vs hp R st m'' → B (st.1, st.2.1, ()) m'')
    (hL : ∀ st' m'', st'.1.toNat < t.toNat →
      BbAnalyzeTraceInv F_cur h vs hp saved R st' m'' → L (st'.1, ()) m'') :
    wp Γ Q X
      (.let_ (Op.mk (.and i32) (.var rsn, .imm 2147483647, ())) fun p =>
        .let_ (Op.mk (.xor i32) (.var p.1, .imm 1, ())) fun p_l =>
          .let_ (Op.mk (.lshr i32) (.var p_l.1, .imm 1, ())) fun pv =>
            baLd8 h.mark pv.1 fun ld =>
              baMrk0Jnz .ne ld
                (.jump B (.var (t - 1#64), .var p_l.1, ()))
                (baSt8 h.mark pv.1 1#32 <| .jump L (.var (t - 1#64), ()))) mpk := by
  have ht_pos : 0 < t.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hi2_lt
  have htsub : (t - 1#64).toNat = t.toNat - 1 := Common.bv64_sub1_toNat ht_pos
  have hi2_te : i2 < h.trail_end.toNat := Nat.lt_of_lt_of_le hi2_lt ht_le
  obtain ⟨_, hm1_iff⟩ := bb_analyze_clear_mrk1_dom hpre hmt_len hi12 hi2_te hdom
  have hmrk1_iff : ∀ v < h.max_vars.toNat,
      (mrk_t.set (z.toNat / 2) 0#8)[v]?.getD 0#8 ≠ 0#8 ↔
        v = (vs.trail[i1]?.getD 0#32).toNat / 2 := by rw [hz_eq, hi2_eq]; exact hm1_iff
  obtain ⟨hp_lt, hp_uip, hp_step⟩ := bb_analyze_trace_res hpre hmt_len ht_le hi1_ge hi12 hi2_sav
    hi2_lt hi2_eq hdom hent2 hz_eq hrsn_eq hrsn_ne_ff
  let p_l := (rsn &&& 2147483647#32) ^^^ 1#32
  have hpv_mrk : p_l.toNat / 2 < (mrk_t.set (z.toNat / 2) 0#8).length := by
    rw [List.length_set, hmt_len]; exact ba_lit_div2_lt hp_lt hpre.hdr_ok.cur_vars_le
  refine head_wp_and rfl rfl <| head_wp_xor rfl rfl <| head_wp_lshr_imm rfl (by decide) <|
    ba_ld_mrk (bv32_shr1_toNat p_l) hpv_mrk hmpk <| ba_mrk0_ne (fun hm1_pnz => ?_) fun hm1_pz => ?_
  · exact head_wp_jump rfl rfl <| hB (t - 1#64, p_l, mrk_t.set (z.toNat / 2) 0#8) mpk
      ⟨by rw [List.length_set, hmt_len],
       fun v hv hnz => ⟨i1, hi1_ge, Nat.lt_trans hi12 hi2_te, ((hmrk1_iff v hv).mp hnz).symm⟩,
       fun _ => ⟨hp_lt, hp_uip hm1_pnz⟩, hmpk⟩
  · obtain ⟨j1, j2, hj1_ge, hj12, hj2_sav, hj2_lt, hj_dom, hj_ent⟩ := hp_step hm1_pz
    refine ba_st_mrk (bv32_shr1_toNat p_l) hpv_mrk hmpk fun m2 hm2 => head_wp_jump rfl rfl ?_
    exact hL (t - 1#64, (mrk_t.set (z.toNat / 2) 0#8).set (p_l.toNat / 2) 1#8) m2
      (htsub ▸ Nat.sub_lt ht_pos Nat.zero_lt_one)
      ⟨by rw [List.length_set, List.length_set, hmt_len],
       htsub ▸ Nat.le_sub_one_of_lt (Nat.lt_of_le_of_lt hi1_ge (Nat.lt_trans hi12 hi2_lt)),
       htsub ▸ Nat.le_trans (Nat.sub_le _ 1) ht_le,
       ⟨j1, j2, hj1_ge, hj12, hj2_sav, htsub ▸ hj2_lt, hj_dom, hj_ent⟩, hm2⟩

/-! ## 4. Main WP Soundness Theorem -/

/-- FrameCalc WP soundness proof for `kissat_backbone_analyze`. -/
public theorem kissat_backbone_analyze_wp (Γ : Env) :
    ∀ a m Q X, backboneAnalyzeSpec a m Q X →
      Func.wp Γ kissat_backbone_analyze_body a m Q X := by
  rintro ⟨hp, c0, c1, saved, ⟨⟩⟩ m0 Q X ⟨F_cur, h, vs, R, hpre, hm0_raw, hQ⟩
  have hm0 : BbMem h vs hp R vs.mark m0 := ba_mem_mark_self hm0_raw
  have hlvl_len : vs.level.length = h.max_vars.toNat := hpre.hdr_ok.arrs_ok .level (by decide)
  have hrsns_len : vs.reason.length = h.max_vars.toNat := hpre.hdr_ok.arrs_ok .reason (by decide)
  have htrl_len : vs.trail.length = h.max_vars.toNat := hpre.hdr_ok.arrs_ok .trail (by decide)
  have hmrk_len : vs.mark.length = h.max_vars.toNat := hpre.hdr_ok.arrs_ok .mark (by decide)
  have hc0_mv : c0.toNat / 2 < h.max_vars.toNat := ba_lit_div2_lt hpre.c0_lt hpre.hdr_ok.cur_vars_le
  have hc1_mv : c1.toNat / 2 < h.max_vars.toNat := ba_lit_div2_lt hpre.c1_lt hpre.hdr_ok.cur_vars_le
  obtain ⟨idx0, hidx0_ge, hidx0_lt, hidx0_eq⟩ := hpre.idx0_ex
  dsimp only [Func.wp, kissat_backbone_analyze_body, Prod.fst, Prod.snd]
  refine ba_ld_hdr (by decide) (FullHdr.slice_level h) hm0 <|
    ba_ld_hdr (by decide) (FullHdr.slice_reason h) hm0 <|
    ba_ld_hdr (by decide) (FullHdr.slice_trail h) hm0 <|
    ba_ld_hdr (by decide) (FullHdr.slice_mark h) hm0 <|
    ba_ld_hdr (by decide) (FullHdr.slice_res_sz h) hm0 <|
    ba_ld_lvl_shr1 (hlvl_len.symm ▸ hc1_mv) hm0 <| ba_jnz_eq (fun hlv1_0 => ?_) fun hlv1_ne => ?_
  · have hc1_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [c1.toNat ^^^ 1]) := by
      rcases hpre.idx1_ex with ⟨_, h1⟩ | ⟨idx1, hidx1_lt, hidx1_eq⟩
      · exact h1
      · have h1 := hpre.trail_ok.l0_entails idx1 hidx1_lt
          (by rw [hidx1_eq, nat_xor1_div2]; exact congrArg BitVec.toNat hlv1_0)
        rwa [hidx1_eq] at h1
    exact head_wp_xor rfl rfl <| head_wp_ret rfl <| hQ (c0 ^^^ 1#32) vs.mark m0
      ⟨hmrk_len, hpre.trail_ok.mrk_zero, fun _ =>
        ⟨by rw [bv32_xor1_toNat]; exact litNeg_lt_two_mul hpre.c0_lt,
         by rw [bv32_xor1_toNat, nat_xor1_xor1]; exact backbone_resolve_l0 hpre.ent_c hc1_ent⟩⟩
      (ba_mem_unmark_self hm0)
  · refine ba_ld_lvl_shr1 (hlvl_len.symm ▸ hc0_mv) hm0 <|
      ba_jnz_eq (fun hlv0_0 => ?_) fun _ => ?_
    · have hc0_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [c0.toNat ^^^ 1]) := by
        have h1 := hpre.trail_ok.l0_entails idx0 hidx0_lt
          (by rw [hidx0_eq, nat_xor1_div2]; exact congrArg BitVec.toNat hlv0_0)
        rwa [hidx0_eq] at h1
      exact head_wp_xor rfl rfl <| head_wp_ret rfl <| hQ (c1 ^^^ 1#32) vs.mark m0
        ⟨hmrk_len, hpre.trail_ok.mrk_zero, fun _ =>
          ⟨by rw [bv32_xor1_toNat]; exact litNeg_lt_two_mul hpre.c1_lt,
           by rw [bv32_xor1_toNat, nat_xor1_xor1]
              exact backbone_resolve_l0 (bb_entails_comm2 hpre.ent_c) hc0_ent⟩⟩
        (ba_mem_unmark_self hm0)
    · refine ba_jnz_eq (fun hce => ?_) fun hc_ne => ?_
      · subst hce
        exact head_wp_xor rfl rfl <| head_wp_ret rfl <| hQ (c0 ^^^ 1#32) vs.mark m0
          ⟨hmrk_len, hpre.trail_ok.mrk_zero, fun _ =>
            ⟨by rw [bv32_xor1_toNat]; exact litNeg_lt_two_mul hpre.c0_lt,
             by rw [bv32_xor1_toNat, nat_xor1_xor1]; exact backbone_collapse_eq hpre.ent_c⟩⟩
          (ba_mem_unmark_self hm0)
      · rcases hpre.idx1_ex with ⟨hlv1_z, _⟩ | ⟨idx1, hidx1_lt, hidx1_eq⟩
        · exact absurd (BitVec.eq_of_toNat_eq (hlv1_z : _ = (0#32).toNat)) hlv1_ne
        have hidx1_ge : h.res_sz.toNat ≤ idx1 :=
          Classical.byContradiction fun hlt => by
            have h1 := hpre.trail_ok.saved0_lvl0 idx1 (Nat.lt_of_not_le hlt)
            rw [hidx1_eq, nat_xor1_div2] at h1; exact hlv1_ne (BitVec.eq_of_toNat_eq h1)
        have hidx_ne : idx0 ≠ idx1 := fun he => by
          subst he; have h1 := congrArg (· ^^^ 1) (hidx0_eq.symm.trans hidx1_eq)
          rw [nat_xor1_xor1, nat_xor1_xor1] at h1; exact hc_ne (BitVec.eq_of_toNat_eq h1)
        refine ba_st_mrk_shr1 (hmrk_len.symm ▸ hc0_mv) hm0 fun m1 hm1 =>
          ba_st_mrk_shr1 (by rw [List.length_set, hmrk_len]; exact hc1_mv) hm1 fun m2 hm2 =>
          ba_ld_hdr (by decide) (FullHdr.slice_trail_end h) hm2 ?_
        refine wp_while_break_state
          (fun st : BitVec 64 × BitVec 32 × List (BitVec 8) => (st.1, st.2.1, ()))
          (BbAnalyzeOutInv F_cur h vs hp R)
          (fun st : BitVec 64 × List (BitVec 8) => (st.1, ()))
          (fun st => st.1.toNat) (BbAnalyzeTraceInv F_cur h vs hp saved.toNat R)
          (fun _ ⟨_, _, _⟩ _ hout => by
            rw [Blocks.get_here]; exact bb_analyze_clear_grp hpre hout hQ)
          ?_ (fun _ _ _ hL => head_wp_jump rfl rfl <| hL (h.trail_end, _) m2
            (bb_analyze_init_trace hpre hidx0_ge hidx0_lt hidx0_eq hidx1_ge hidx1_lt hidx1_eq
              hidx_ne hm2))
        intro B L ⟨t, mrk_t⟩ mt hB hL ⟨hmt_len, ht_ge, ht_le,
          ⟨i1, i2, hi1_ge, hi12, hi2_sav, hi2_lt, hdom, hent2⟩, hmt⟩
        rw [Blocks.get_here]
        refine ba_jnz_ugt (fun _ => ?_) fun hle =>
          absurd (Nat.lt_of_le_of_lt hi1_ge (Nat.lt_trans hi12 hi2_lt)) (Nat.not_lt_of_ge hle)
        have ht_pos : 0 < t.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hi2_lt
        have ht_sub : (t - 1#64).toNat = t.toNat - 1 := Common.bv64_sub1_toNat ht_pos
        have ht1_te : t.toNat - 1 < h.trail_end.toNat :=
          Nat.lt_of_lt_of_le (Nat.sub_lt ht_pos Nat.zero_lt_one) ht_le
        have ht1_trl : t.toNat - 1 < vs.trail.length :=
          htrl_len.symm ▸ Nat.lt_of_lt_of_le ht1_te hpre.hdr_ok.trail_end_le
        let z := vs.trail[t.toNat - 1]?.getD 0#32
        have hzv_mv : z.toNat / 2 < h.max_vars.toNat :=
          ba_lit_div2_lt (hpre.trail_ok.trl_lits_lt _ ht1_te) hpre.hdr_ok.cur_vars_le
        have hzv_mrk : z.toNat / 2 < mrk_t.length := hmt_len.symm ▸ hzv_mv
        refine head_wp_sub rfl rfl <| ba_ld_trl ht_sub ht1_trl hmt <|
          head_wp_lshr_imm rfl (by decide) <| ba_ld_mrk (bv32_shr1_toNat z) hzv_mrk hmt <|
          ba_mrk0_eq (fun hm_z0 => ?_) fun hm_znz => ?_
        · have hi2_ne : i2 ≠ t.toNat - 1 := fun he =>
            ((hdom _ hzv_mv).mpr (Or.inr (by rw [he]))) hm_z0
          exact head_wp_jump rfl rfl <| hL (t - 1#64, mrk_t) mt
            (ht_sub ▸ Nat.sub_lt ht_pos Nat.zero_lt_one)
            ⟨hmt_len, ht_sub ▸ Nat.le_sub_one_of_lt (Nat.lt_of_le_of_lt hi1_ge
              (Nat.lt_trans hi12 hi2_lt)), ht_sub ▸ Nat.le_trans (Nat.sub_le _ 1) ht_le,
             ⟨i1, i2, hi1_ge, hi12, hi2_sav,
              ht_sub ▸ Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hi2_lt) hi2_ne, hdom, hent2⟩, hmt⟩
        · have hi2_eq : t.toNat - 1 = i2 :=
            bb_analyze_trace_nz_dom hpre hi12 hi2_lt ht_le (fun v hv => (hdom v hv).mp) hm_znz
          have hi2_te : i2 < h.trail_end.toNat := Nat.lt_of_lt_of_le hi2_lt ht_le
          obtain ⟨_, hm1_iff⟩ := bb_analyze_clear_mrk1_dom hpre hmt_len hi12 hi2_te hdom
          let mrk1 := mrk_t.set (z.toNat / 2) 0#8
          have hmrk1_iff : ∀ v < h.max_vars.toNat, mrk1[v]?.getD 0#8 ≠ 0#8 ↔
              v = (vs.trail[i1]?.getD 0#32).toNat / 2 := by
            dsimp only [mrk1, z]; rw [hi2_eq]; exact hm1_iff
          have hbrk : ∀ m1, BbMem h vs hp R mrk1 m1 →
              B (t - 1#64, 0xFFFFFFFF#32, ()) m1 := fun m1 hm1 =>
            hB (t - 1#64, 0xFFFFFFFF#32, mrk1) m1
              ⟨by rw [List.length_set, hmt_len],
               fun v hv hnz => ⟨i1, hi1_ge, Nat.lt_trans hi12 hi2_te,
                 ((hmrk1_iff v hv).mp hnz).symm⟩, fun hc => absurd rfl hc, hm1⟩
          refine ba_st_mrk (bv32_shr1_toNat z) hzv_mrk hmt fun m1 hm1 =>
            ba_ld_rsn (bv32_shr1_toNat z) (hrsns_len.symm ▸ hzv_mv) hm1 <|
            ba_jnz_eq (fun _ => head_wp_jump rfl rfl (hbrk m1 hm1)) fun hrsn_ne_ff =>
            head_wp_and rfl rfl <|
            ba_jnz_eq (fun _ => head_wp_jump rfl rfl (hbrk m1 hm1)) fun _ =>
            bb_analyze_trace_res_grp hpre hmt_len ht_le hi1_ge hi12 hi2_sav hi2_lt hi2_eq hdom
              hent2 rfl rfl hrsn_ne_ff hm1 hB hL

end LeanQbe.T.Examples.Kissat.Proofs.Backbone
