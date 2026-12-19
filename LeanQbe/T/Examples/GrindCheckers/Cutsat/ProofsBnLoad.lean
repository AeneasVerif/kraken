/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# FrameCalc WP Proof for `lia_load_prob_bn` (`GrindCheckers.Cutsat.ProofsBnLoad`)

Proves (`set_option framecalc.check true`, `<= std3`):
- `lia_load_prob_bn_wp`: Mode 1 (`LcnfC0BigNum`) problem loader soundness, unified onto
  `RuleSemantics` (`parseTermsW_succ_right`, `evalTermsList_append`, `parseHypsW_*`,
  `hw0_kind_nterms`) and `ProofsBnHelpers` (`sbn_slot_copy_wf`, `slot_disj`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open scoped LeanQbe.T.FC

/-! ## 0. Pure Arithmetic, Separation & Head-Step Micro-Kit -/

private theorem nat_mul_add_lt {a b k f : Nat} (h : a < b) (hk : k < f) : a * f + k < b * f :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.succ_mul a f ▸ Nat.mul_le_mul_right f h)

private theorem nat_2add_lt {k n : Nat} (h : k < n) : 2 + k < n + 2 :=
  Nat.add_comm 2 k ▸ Nat.add_lt_add_right h 2

private theorem nat_2add_ne0 (k : Nat) : 0 ≠ 2 + k :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_add_right 2 k))

private theorem nat_2add_ne1 (k : Nat) : 1 ≠ 2 + k :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 k))

private theorem nat_2add_ne {a b : Nat} (h : a ≠ b) : 2 + a ≠ 2 + b :=
  fun he => h (Nat.add_left_cancel he)

private theorem nat_lt_of_lt_succ_ne {u v : Nat} (h1 : u < v + 1) (h2 : u ≠ v) : u < v :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) h2

private theorem nat_sub_succ_lt {n k : Nat} (h : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self k)

private theorem nat_slot_bnd {base nVars ss fstr k len : Nat}
    (hfstr : fstr = 1 + (nVars + 2) * ss) (hb : base + fstr ≤ len) (hk : k < nVars + 2) :
    base + 1 + k * ss + ss ≤ len := by
  have h1 : k * ss + ss ≤ (nVars + 2) * ss := mul_step_le hk
  rw [Nat.add_assoc base 1 (k * ss), Nat.add_assoc base (1 + k * ss) ss,
    Nat.add_assoc 1 (k * ss) ss]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left h1 1) base) (hfstr ▸ hb)

private theorem nat_2_le_ss {ss maxLimbs : Nat} (hss : ss = maxLimbs + 2) : 2 ≤ ss :=
  hss ▸ Nat.le_add_left 2 maxLimbs

private theorem nat_3_le_ss {ss maxLimbs : Nat} (hml : 1 ≤ maxLimbs) (hss : ss = maxLimbs + 2) :
    3 ≤ ss :=
  hss ▸ Nat.add_le_add_right hml 2

private theorem nat_ml2_le_ss {ss maxLimbs : Nat} (hss : ss = maxLimbs + 2) : 2 + maxLimbs ≤ ss :=
  hss ▸ Nat.add_comm maxLimbs 2 ▸ Nat.le_refl _

private theorem nat_ss_lt58 {ss maxLimbs : Nat} (hml : maxLimbs ≤ 64) (hss : ss = maxLimbs + 2) :
    ss < 2 ^ 58 :=
  Nat.lt_of_le_of_lt (hss ▸ Nat.add_le_add_right hml 2) (by decide)

private theorem nat_slot_idx_bv {v ssBv : BitVec 64} {nVars maxLimbs ss : Nat}
    (hssBv : ssBv.toNat = ss) (hml : maxLimbs ≤ 64) (hnv : nVars ≤ 4096)
    (hss : ss = maxLimbs + 2) (hv : v.toNat < nVars) :
    ((2#64 + v) * ssBv).toNat = (2 + v.toNat) * ss := by
  have hv2 : 2 + v.toNat ≤ 4098 := Nat.add_le_add_left (Nat.le_trans (Nat.le_of_lt hv) hnv) 2
  have hss66 : ss ≤ 66 := hss ▸ Nat.add_le_add_right hml 2
  have hadd : (2#64 + v).toNat = 2 + v.toNat :=
    bv64_add_toNat 2#64 v (Nat.lt_of_le_of_lt hv2 (by decide))
  rw [bv64_mul_toNat _ _ (by
    rw [hadd, hssBv]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hv2 hss66) (by decide)), hadd, hssBv]

private theorem nat_fstr_le {nVars maxLimbs ss fstr : Nat}
    (hml : maxLimbs ≤ 64) (hnv : nVars ≤ 4096) (hss : ss = maxLimbs + 2)
    (hfstr : fstr = 1 + (nVars + 2) * ss) : fstr ≤ 1 + 4098 * 66 :=
  hfstr ▸ Nat.add_le_add_left
    (Nat.mul_le_mul (Nat.add_le_add_right hnv 2) (hss ▸ Nat.add_le_add_right hml 2)) 1

private theorem nat_tstr_bounds {maxLimbs cap : Nat}
    (hml : maxLimbs ≤ 64) (hcap : cap = 2 * maxLimbs + 2) :
    maxLimbs + 2 ≤ cap + 2 ∧ cap + 2 < 2 ^ 58 := by
  have h1 : maxLimbs ≤ cap := hcap ▸ Nat.le_trans
    (Nat.le_mul_of_pos_left maxLimbs (by decide : 0 < 2)) (Nat.le_add_right _ 2)
  have h2 : cap + 2 ≤ 132 :=
    hcap ▸ Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hml) 2) 2
  exact ⟨Nat.add_le_add_right h1 2, Nat.lt_of_le_of_lt h2 (by decide)⟩

private theorem nat_offT_add2_le {off t nTerms psLen : Nat}
    (ht : t < nTerms) (hb : off + 3 + 2 * nTerms ≤ psLen) : off + 3 + 2 * t + 2 ≤ psLen := by
  have h1 : 2 * t + 2 ≤ 2 * nTerms := Nat.mul_succ 2 t ▸ Nat.mul_le_mul_left 2 ht
  rw [Nat.add_assoc (off + 3)]
  exact Nat.le_trans (Nat.add_le_add_left h1 (off + 3)) hb

private theorem nat_len_append6 {a b c d e f n : Nat}
    (ha : a = n) (hb : b = n) (hc : c = n) (hd : d = n) (he : e = n) (hf : f = n) :
    a + b + c + d + e + f = 6 * n := by
  subst ha hb hc hd he hf
  rw [Nat.succ_mul 5, Nat.succ_mul 4, Nat.succ_mul 3, Nat.succ_mul 2, Nat.succ_mul 1, Nat.one_mul]

private theorem sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h

private theorem sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : ((A ⋆ B) ⋆ C) m := (sep_assoc A B C).symm ▸ h

private theorem sep_splice_back {base ptr : BitVec 64} {xs sl' : List (BitVec 64)}
    {off len : Nat} {G R : Mem 64 → Prop} {m : Mem 64}
    (hIn : array64 ptr sl' ⋆ G = array64 base (xs.take off ++ sl' ++ xs.drop (off + len)))
    (hm : (array64 ptr sl' ⋆ (G ⋆ R)) m) :
    (array64 base (xs.take off ++ sl' ++ xs.drop (off + len)) ⋆ R) m :=
  congrArg (· ⋆ R) hIn ▸ sep_assoc_r hm

private theorem sep_split2_in {A1 A2 B1 B2 R : Mem 64 → Prop} {m : Mem 64}
    (h : ((A1 ⋆ A2) ⋆ (B1 ⋆ B2) ⋆ R) m) : (A2 ⋆ B2 ⋆ (A1 ⋆ B1 ⋆ R)) m := by fperm h

private theorem sep_split2_out {A1 A2 B1 B2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A2 ⋆ B2 ⋆ (A1 ⋆ B1 ⋆ R)) m) : ((A1 ⋆ A2) ⋆ (B1 ⋆ B2) ⋆ R) m := by fperm h

private theorem sep_hdr_in {P F T0 T1 T2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ F ⋆ T0 ⋆ T1 ⋆ T2 ⋆ R) m) : (P ⋆ F ⋆ (T0 ⋆ T1 ⋆ T2 ⋆ R)) m := by fperm h

private theorem sep_hdr_back {P F T0 T1 T2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ (P ⋆ (T0 ⋆ T1 ⋆ T2 ⋆ R))) m) : (P ⋆ F ⋆ T0 ⋆ T1 ⋆ T2 ⋆ R) m := by fperm h

private theorem sep5_4_back {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := by fperm h

private theorem sep_tstep_in {P V G T0 T1 T2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (T1 ⋆ (P ⋆ (V ⋆ G) ⋆ T0 ⋆ T2 ⋆ R)) m) : (V ⋆ T1 ⋆ T2 ⋆ T0 ⋆ (P ⋆ G ⋆ R)) m := by fperm h

private theorem sep_tstep_out {P V G T0 T1 T2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (V ⋆ T1 ⋆ T2 ⋆ T0 ⋆ (P ⋆ G ⋆ R)) m) : (P ⋆ (V ⋆ G) ⋆ T0 ⋆ T1 ⋆ T2 ⋆ R) m := by fperm h

private theorem sep_tstep_splice {P base ptr tmp0 tmp1 tmp2 : BitVec 64}
    {ps fs sl' t0 t1 t2 : List (BitVec 64)} {off len : Nat} {G R : Mem 64 → Prop} {m : Mem 64}
    (hIn : array64 ptr sl' ⋆ G = array64 base (fs.take off ++ sl' ++ fs.drop (off + len)))
    (hm : (array64 ptr sl' ⋆ array64 tmp1 t1 ⋆ array64 tmp2 t2 ⋆ array64 tmp0 t0 ⋆
      (array64 P ps ⋆ G ⋆ R)) m) :
    (array64 P ps ⋆ array64 base (fs.take off ++ sl' ++ fs.drop (off + len)) ⋆
      array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆ array64 tmp2 t2 ⋆ R) m := by
  have hre := sep_tstep_out hm; rwa [hIn] at hre

private theorem sep_copy_in {V T1 T2 T0 F : Mem 64 → Prop} {m : Mem 64}
    (h : (V ⋆ T1 ⋆ T2 ⋆ T0 ⋆ F) m) : (V ⋆ T2 ⋆ (T1 ⋆ T0 ⋆ F)) m := by fperm h

private theorem sep_copy_out {V T1 T2 T0 F : Mem 64 → Prop} {m : Mem 64}
    (h : (V ⋆ T2 ⋆ (T1 ⋆ T0 ⋆ F)) m) : (V ⋆ T1 ⋆ T2 ⋆ T0 ⋆ F) m := by fperm h

private theorem sep_tmp_in {P M F T0 T1 T2 T3 T4 T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ (P ⋆ M ⋆ F ⋆ R)) m) :
    (P ⋆ F ⋆ T0 ⋆ T1 ⋆ T2 ⋆ (M ⋆ (T3 ⋆ T4 ⋆ T5 ⋆ R))) m := by fperm h

private theorem sep_tmp_out {P M F T0 T1 T2 T3 T4 T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ F ⋆ T0 ⋆ T1 ⋆ T2 ⋆ (M ⋆ (T3 ⋆ T4 ⋆ T5 ⋆ R))) m) :
    (T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ (P ⋆ M ⋆ F ⋆ R)) m := by fperm h

private theorem ex1 {α : Type} {P : α → Prop} {G : Prop}
    (h : ∃ a, P a) (k : ∀ a, P a → G) : G := h.elim k

private theorem ex1_2 {α : Type} {P Q : α → Prop} {G : Prop}
    (h : ∃ a, P a ∧ Q a) (k : ∀ a, P a → Q a → G) : G := h.elim fun a hp => k a hp.1 hp.2

private theorem ex4 {α β γ δ : Type} {P : α → β → γ → δ → Prop} {G : Prop}
    (h : ∃ a b c d, P a b c d) (k : ∀ a b c d, P a b c d → G) : G :=
  h.elim fun a h => h.elim fun b h => h.elim fun c h => h.elim fun d hp => k a b c d hp

private theorem ex5 {α β γ δ ε : Type} {P : α → β → γ → δ → ε → Prop} {G : Prop}
    (h : ∃ a b c d e, P a b c d e) (k : ∀ a b c d e, P a b c d e → G) : G :=
  h.elim fun a h => h.elim fun b h => h.elim fun c h => h.elim fun d h =>
    h.elim fun e hp => k a b c d e hp

private theorem and6 {A1 A2 A3 A4 A5 A6 G : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6) (k : A1 → A2 → A3 → A4 → A5 → A6 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

private theorem and10 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 G : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2

private theorem and11 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 G : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2

private theorem and12 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 G : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2

private theorem and14 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 G : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ A13 ∧ A14)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → A14 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem wp_while_i64_1 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {body : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont [i64]}
    {entry : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (meas : BitVec 64 → Nat) (I : BitVec 64 → Mem 64 → Prop)
    (hentry : ∀ J : Cont [i64],
      (∀ a m', I a m' → J (a, ()) m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont [i64]) (a : BitVec 64) (m' : Mem 64), I a m' →
      (∀ a' m'', meas a' < meas a → I a' m'' → J (a', ()) m'') →
      wp Γ Q X (body (J, ()) (a, ())) m') :
    wp Γ Q X (Expr.group (fun J => Blocks.cons (body J) Blocks.nil) entry) m :=
  wp_while_record_mem id (fun p => meas p.1) (fun p m' => I p.1 m')
    (fun J hJ => hentry J (fun a m' hI => hJ (a, ()) m' hI))
    (fun J p m' hI hRec => by
      rcases p with ⟨a, ⟨⟩⟩
      exact hbody J a m' hI (fun a' m'' hm hI' => hRec (a', ()) m'' hm hI'))

private theorem wp_while_i64_2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {body : Tup Cont [[i64, i64]] → Tup Val [i64, i64] → Expr Val Cont [i64]}
    {entry : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (meas : BitVec 64 → BitVec 64 → Nat) (I : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (hentry : ∀ J : Cont [i64, i64],
      (∀ a b m', I a b m' → J (a, b, ()) m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont [i64, i64]) (a b : BitVec 64) (m' : Mem 64), I a b m' →
      (∀ a' b' m'', meas a' b' < meas a b → I a' b' m'' → J (a', b', ()) m'') →
      wp Γ Q X (body (J, ()) (a, b, ())) m') :
    wp Γ Q X (Expr.group (fun J => Blocks.cons (body J) Blocks.nil) entry) m :=
  wp_while_record_mem id (fun p => meas p.1 p.2.1) (fun p m' => I p.1 p.2.1 m')
    (fun J hJ => hentry J (fun a b m' hI => hJ (a, b, ()) m' hI))
    (fun J p m' hI hRec => by
      rcases p with ⟨a, b, ⟨⟩⟩
      exact hbody J a b m' hI (fun a' b' m'' hm hI' => hRec (a', b', ()) m'' hm hI'))

private theorem wp_ret_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {v : BitVec 64}
    (h : Q (v, ()) m) : wp Γ Q X (.ret (.imm (t := i64) v, ())) m := by
  rw [wp_ret]; exact h

private theorem wp_load_getD {Γ : Env} {Q : Post [i64]} {X : XPost}
    {base arrBase : BitVec 64} (idx : Nat) {k : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : BitVec 64 → Expr Val Cont [i64]}
    (ha : base + k.val * 8#64 = arrBase + BitVec.ofNat 64 (8 * idx))
    (hi : idx < xs.length) (hm : (array64 arrBase xs ⋆ R) m)
    (hc : wp Γ Q X (cont (xs.getD idx 0#64)) m) :
    wp Γ Q X (.let_ (opMul k (.imm 8#64)) fun p1 =>
      .let_ (opAdd (.var base) (.var p1.fst)) fun p2 =>
      .load i64 (.var p2.fst) cont) m :=
  wp_step_mul_i64 (wp_step_add_i64 (wp_load_array64 ha hi hm (getD0_eq_getElem xs idx hi ▸ hc)))

private theorem wp_load_imm_getD {Γ : Env} {Q : Post [i64]} {X : XPost}
    {base : BitVec 64} (idx : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : BitVec 64 → Expr Val Cont [i64]}
    (hi : idx < xs.length) (hm : (array64 base xs ⋆ R) m)
    (hc : wp Γ Q X (cont (xs.getD idx 0#64)) m) :
    wp Γ Q X (.let_ (opMul (.imm (BitVec.ofNat 64 idx)) (.imm 8#64)) fun p1 =>
      .let_ (opAdd (.var base) (.var p1.fst)) fun p2 =>
      .load i64 (.var p2.fst) cont) m :=
  wp_load_getD idx (addr_mul8_imm base idx) hi hm hc

private theorem wp_store_imm_arg {Γ : Env} {Q : Post [i64]} {X : XPost}
    {base : BitVec 64} (idx : Nat) {v : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont [i64]}
    (hi : idx < xs.length) (hm : (array64 base xs ⋆ R) m)
    (hc : ∀ m', (array64 base (xs.set idx v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.let_ (opMul (.imm (BitVec.ofNat 64 idx)) (.imm 8#64)) fun p1 =>
      .let_ (opAdd (.var base) (.var p1.fst)) fun p2 =>
      .store v (.var p2.fst) cont) m :=
  wp_store_off idx (addr_mul8_imm base idx) hi hm hc

private theorem wp_store_zero2 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {p : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i64]} (h2 : 2 ≤ xs.length) (hm : (array64 p xs ⋆ R) m)
    (hk : ∀ m', (array64 p ((xs.set 0 0#64).set 1 0#64) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (.let_ (opMul (.imm 0) (.imm 8)) fun p1 =>
       .let_ (opAdd (.var p) (.var p1.fst)) fun p2 =>
       .store (t := i64) (.imm 0) (.var p2.fst)
       (.let_ (opMul (.imm 1) (.imm 8)) fun p3 =>
        .let_ (opAdd (.var p) (.var p3.fst)) fun p4 =>
        .store (t := i64) (.imm 0) (.var p4.fst) k)) m :=
  wp_store_imm_arg 0 (Nat.lt_of_lt_of_le (by decide) h2) hm fun _ hm1 =>
    wp_store_imm_arg 1 (set_lt (Nat.lt_of_lt_of_le (by decide) h2)) hm1 hk

/-! ## 1. Pure Slot, Splice & Decoder Helpers -/

private theorem bnFact_set_kind_preserves_other (fs : List (BitVec 64))
    (nVars maxLimbs ss fstr i idx : Nat) (kind : BitVec 64)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hidx : idx < i) (hiBnd : (i + 1) * fstr ≤ fs.length)
    (hwf : bnFactSlotsWf fs nVars maxLimbs ss fstr idx) :
    bnFactSlotsWf (fs.set (i * fstr) kind) nVars maxLimbs ss fstr idx ∧
    decodeBnFact (fs.set (i * fstr) kind) nVars ss fstr idx =
      decodeBnFact fs nVars ss fstr idx := by
  have hle : (idx + 1) * fstr ≤ i * fstr := Nat.mul_le_mul_right fstr hidx
  have hiLe : i * fstr ≤ (i + 1) * fstr := Nat.mul_le_mul_right fstr (Nat.le_succ i)
  have hlen : (idx + 1) * fstr ≤ (fs.set (i * fstr) kind).length := by
    rw [List.length_set]; exact Nat.le_trans hle (Nat.le_trans hiLe hiBnd)
  have heq : ∀ k, k < fstr →
      (fs.set (i * fstr) kind).getD (idx * fstr + k) 0#64 = fs.getD (idx * fstr + k) 0#64 :=
    fun k hk => getD0_set_ne fs (i * fstr) (idx * fstr + k) kind
      (Nat.ne_of_lt (nat_mul_add_lt hidx hk))
  exact ⟨bnFactSlotsWf_of_eq_region fs _ nVars maxLimbs ss fstr idx hss hfstr hlen heq hwf,
    decodeBnFact_of_eq_region fs _ nVars maxLimbs ss fstr idx hss hfstr hlen heq hwf⟩

private theorem bnFact_splice_preserves_other (fs ys : List (BitVec 64))
    (nVars maxLimbs ss fstr i off : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hy : ys.length = ss) (hoffLo : i * fstr + 1 ≤ off) (hoffHi : off + ss ≤ fs.length) :
    let fs' := fs.take off ++ ys ++ fs.drop (off + ss)
    fs'.length = fs.length ∧
    fs'.getD (i * fstr) 0#64 = fs.getD (i * fstr) 0#64 ∧
    (∀ idx, idx < i → bnFactSlotsWf fs nVars maxLimbs ss fstr idx →
      bnFactSlotsWf fs' nVars maxLimbs ss fstr idx ∧
      decodeBnFact fs' nVars ss fstr idx = decodeBnFact fs nVars ss fstr idx) := by
  dsimp only
  have hlen := list_splice_length fs ys off ss hoffHi hy
  have hiOff : i * fstr < off := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hoffLo
  refine ⟨hlen, list_splice_getD_lt fs ys off ss (i * fstr) hoffHi hiOff, fun idx hidx hwf => ?_⟩
  have hle : (idx + 1) * fstr ≤ i * fstr := Nat.mul_le_mul_right fstr hidx
  have hidxLen : (idx + 1) * fstr ≤ (fs.take off ++ ys ++ fs.drop (off + ss)).length :=
    hlen.symm ▸ Nat.le_trans hle (Nat.le_trans (Nat.le_of_lt hiOff)
      (Nat.le_trans (Nat.le_add_right _ _) hoffHi))
  have heq : ∀ k, k < fstr →
      (fs.take off ++ ys ++ fs.drop (off + ss)).getD (idx * fstr + k) 0#64 =
        fs.getD (idx * fstr + k) 0#64 :=
    fun k hk => list_splice_getD_lt fs ys off ss (idx * fstr + k) hoffHi
      (Nat.lt_trans (nat_mul_add_lt hidx hk) hiOff)
  exact ⟨bnFactSlotsWf_of_eq_region fs _ nVars maxLimbs ss fstr idx hss hfstr hidxLen heq hwf,
    decodeBnFact_of_eq_region fs _ nVars maxLimbs ss fstr idx hss hfstr hidxLen heq hwf⟩

private theorem bnFact_splice_slot_wf (fs ys : List (BitVec 64))
    (maxLimbs ss base slotIdx : Nat)
    (hss : ss = maxLimbs + 2) (hb : base + 1 + slotIdx * ss + ss ≤ fs.length)
    (hy : ys.length = ss) (hyWf : sbnSlotWf ys 0 maxLimbs) :
    let off := base + 1 + slotIdx * ss
    let fs' := fs.take off ++ ys ++ fs.drop (off + ss)
    sbnSlotWf fs' off maxLimbs ∧
    decodeSbnAt fs' off = decodeSbnAt ys 0 ∧
    (∀ k, k ≠ slotIdx → sbnSlotWf fs (base + 1 + k * ss) maxLimbs →
      sbnSlotWf fs' (base + 1 + k * ss) maxLimbs ∧
      decodeSbnAt fs' (base + 1 + k * ss) = decodeSbnAt fs (base + 1 + k * ss)) := by
  dsimp only
  refine ⟨sbnSlotWf_splice_self fs ys _ maxLimbs ss hss hb hy hyWf,
    decodeSbnAt_splice_self fs ys _ maxLimbs ss hss hb hy hyWf, fun k hne hwf => ?_⟩
  have hdisj := slot_disj (base + 1) k slotIdx maxLimbs ss hss hne
  exact ⟨sbnSlotWf_splice_disjoint fs ys _ ss _ maxLimbs hb hy hdisj hwf,
    decodeSbnAt_splice_disjoint fs ys _ ss _ maxLimbs hb hy hdisj hwf⟩

private theorem decodeBnFact_coeffs_splice (fs ys : List (BitVec 64))
    (nVars maxLimbs ss fstr idx vr : Nat)
    (hss : ss = maxLimbs + 2) (hvr : vr < nVars)
    (hb : idx * fstr + 1 + (2 + vr) * ss + ss ≤ fs.length)
    (hy : ys.length = ss) (hyWf : sbnSlotWf ys 0 maxLimbs)
    (hwf : bnFactSlotsWf fs nVars maxLimbs ss fstr idx) :
    let off := idx * fstr + 1 + (2 + vr) * ss
    let fs' := fs.take off ++ ys ++ fs.drop (off + ss)
    (decodeBnFact fs' nVars ss fstr idx).coeffs =
      (decodeBnFact fs nVars ss fstr idx).coeffs.set vr (decodeSbnAt ys 0) := by
  dsimp only
  have hsp := bnFact_splice_slot_wf fs ys maxLimbs ss (idx * fstr) (2 + vr) hss hb hy hyWf
  apply List.ext_getElem
  · simp only [decodeBnFact, List.length_map, List.length_range, List.length_set]
  · intro k hk1 _
    simp only [decodeBnFact, List.length_map, List.length_range] at hk1
    by_cases heq : k = vr
    · subst heq
      simp only [decodeBnFact, List.getElem_map, List.getElem_range, List.getElem_set_self]
      exact hsp.2.1
    · simp only [decodeBnFact, List.getElem_map, List.getElem_range,
        List.getElem_set_ne (Ne.symm heq)]
      exact (hsp.2.2 (2 + k) (nat_2add_ne heq) (hwf (2 + k) (nat_2add_lt hk1))).2

/-! ## 2. Factored `d_slot` / `c_slot` Init & Inner Loops -/

private theorem lia_load_prob_bn_init_dc {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFrom : Γ.Has "sbn_from_i64" sbnFromI64Spec)
    {facts : BitVec 64} {fsCur fs1 : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {nVars maxLimbs ss fstr : Nat} {i baseBv dPtr ssBv kind c d : BitVec 64}
    {exitExpr : Expr Val Cont [i64]}
    (hssBv : ssBv.toNat = ss)
    (hmlPos : 1 ≤ maxLimbs) (hmlLe : maxLimbs ≤ 64)
    (hssEq : ss = maxLimbs + 2) (hfstrEq : fstr = 1 + (nVars + 2) * ss)
    (hbaseEq : baseBv.toNat = i.toNat * fstr)
    (hdAddr : dPtr = facts + BitVec.ofNat 64 (8 * (i.toNat * fstr + 1)))
    (hbaseBnd : i.toNat * fstr + fstr ≤ fsCur.length)
    (hfs1Len : fs1.length = fsCur.length)
    (hm1 : (array64 facts fs1 ⋆ R) m1)
    (hfs1Pres : ∀ idx, idx < i.toNat →
      bnFactSlotsWf fs1 nVars maxLimbs ss fstr idx ∧
      decodeBnFact fs1 nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx)
    (hfs1k : fs1.getD (i.toNat * fstr) 0#64 = kind)
    (hFail : ∀ fs' m', fs'.length = fsCur.length →
      (array64 facts fs' ⋆ R) m' → Q (0#64, ()) m')
    (hExit : ∀ (fsC : List (BitVec 64)) (mC : Mem 64),
      fsC.length = fsCur.length →
      (array64 facts fsC ⋆ R) mC →
      (∀ idx, idx < i.toNat →
        bnFactSlotsWf fsC nVars maxLimbs ss fstr idx ∧
        decodeBnFact fsC nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx) →
      fsC.getD (i.toNat * fstr) 0#64 = kind →
      sbnSlotWf fsC (i.toNat * fstr + 1) maxLimbs →
      decodeSbnAt fsC (i.toNat * fstr + 1) = Int.ofNat d.toNat →
      sbnSlotWf fsC (i.toNat * fstr + 1 + ss) maxLimbs →
      decodeSbnAt fsC (i.toNat * fstr + 1 + ss) = c.toInt →
      wp Γ Q X exitExpr mC) :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ =>
          Blocks.cons
            (fun _ =>
              .let_ (opMul (.var baseBv) (.imm 8)) fun p1 =>
              .let_ (opAdd (.var facts) (.var p1.fst)) fun p2 =>
              .let_ (opMul (.imm 1) (.imm 8)) fun p3 =>
              .let_ (opAdd (.var p2.fst) (.var p3.fst)) fun p4 =>
              .let_ (opMul (.var ssBv) (.imm 8)) fun p5 =>
              .let_ (opAdd (.var p4.fst) (.var p5.fst)) fun p6 =>
              .call (as := [i64, i64]) (bs := [i64]) "sbn_from_i64"
                (.var p6.fst, .var c, ()) fun c1 =>
              .let_ (opCmp .eq (.var c1.fst) (.imm 0)) fun p7 =>
              .jnz (.var p7.fst) eDivRet0 exitExpr)
            Blocks.nil)
        fun Jd =>
          .let_ (opCmp .eq (.var d) (.imm 0)) fun pd =>
          .jnz (.var pd.fst)
            (.let_ (opMul (.imm 0) (.imm 8)) fun q1 =>
             .let_ (opAdd (.var dPtr) (.var q1.fst)) fun q2 =>
             .store (t := i64) (.imm 0) (.var q2.fst)
             (.let_ (opMul (.imm 1) (.imm 8)) fun q3 =>
              .let_ (opAdd (.var dPtr) (.var q3.fst)) fun q4 =>
              .store (t := i64) (.imm 0) (.var q4.fst)
              (.jump Jd.fst ())))
            (.let_ (opMul (.imm 0) (.imm 8)) fun r1 =>
             .let_ (opAdd (.var dPtr) (.var r1.fst)) fun r2 =>
             .store (t := i64) (.imm 0) (.var r2.fst)
             (.let_ (opMul (.imm 1) (.imm 8)) fun r3 =>
              .let_ (opAdd (.var dPtr) (.var r3.fst)) fun r4 =>
              .store (t := i64) (.imm 1) (.var r4.fst)
              (.let_ (opMul (.imm 2) (.imm 8)) fun r5 =>
               .let_ (opAdd (.var dPtr) (.var r5.fst)) fun r6 =>
               .store (t := i64) (.var d) (.var r6.fst)
               (.jump Jd.fst ()))))) m1 := by
  let P_d : Tup Val [] → Mem 64 → Prop := fun _ mD =>
    ∃ fsD : List (BitVec 64),
      fsD.length = fsCur.length ∧ (array64 facts fsD ⋆ R) mD ∧
      (∀ idx, idx < i.toNat →
        bnFactSlotsWf fsD nVars maxLimbs ss fstr idx ∧
        decodeBnFact fsD nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx) ∧
      fsD.getD (i.toNat * fstr) 0#64 = kind ∧
      sbnSlotWf fsD (i.toNat * fstr + 1) maxLimbs ∧
      decodeSbnAt fsD (i.toNat * fstr + 1) = Int.ofNat d.toNat
  refine gc_wp_join_tup _ _ P_d ?_ ?_
  · intro _ mD hD
    refine ex1 hD fun fsD hD => and6 hD fun hfsDLen hmD hDPres hDk hDdWf hDdDec => ?_
    refine wp_mul_add (wp_mul_add (wp_mul_add ?_))
    let offC := i.toNat * fstr + 1 + ss
    have hoffCBnd1 : i.toNat * fstr + 1 + 1 * ss + ss ≤ fsD.length :=
      nat_slot_bnd hfstrEq (hfsDLen.symm ▸ hbaseBnd) (Nat.succ_lt_succ (Nat.succ_pos nVars))
    have hoffCBnd : offC + ss ≤ fsD.length := by simpa only [Nat.one_mul] using hoffCBnd1
    let cPtr := facts + baseBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64
    have hcAddr : cPtr = facts + BitVec.ofNat 64 (8 * offC) :=
      ptr_off_add3_eq facts baseBv 1#64 ssBv (i.toNat * fstr) 1 ss hbaseEq rfl hssBv
    refine ex1_2 (bn_slice1_ex facts cPtr fsD offC ss hoffCBnd hcAddr) fun GC hCOut hCIn => ?_
    have hcSliceLen : ((fsD.drop offC).take ss).length = ss := take_drop_len hoffCBnd
    rw [hCOut] at hmD
    refine call_step hFrom ⟨(fsD.drop offC).take ss, maxLimbs, GC ⋆ R, hmlPos, hmlLe,
      hcSliceLen.symm ▸ hssEq.symm ▸ Nat.le_refl _,
      hcSliceLen.symm ▸ nat_ss_lt58 hmlLe hssEq, sep_assoc_l hmD, ?_⟩
    intro retC cSlice' mC hretC hc'Len0 hmC hCPost
    have hc'Len : cSlice'.length = ss := hc'Len0.trans hcSliceLen
    let fsC := fsD.take offC ++ cSlice' ++ fsD.drop (offC + ss)
    have hfsCLen : fsC.length = fsCur.length :=
      (list_splice_length fsD cSlice' offC ss hoffCBnd hc'Len).trans hfsDLen
    have hmCRe : (array64 facts fsC ⋆ R) mC := sep_splice_back (hCIn cSlice' hc'Len) hmC
    refine wp_jnz_eq (fun _ => wp_ret_imm (hFail fsC mC hfsCLen hmCRe)) (fun hretNe => ?_)
    have hCP := hCPost (bv64_eq1 hretC hretNe)
    have hCOther := bnFact_splice_preserves_other fsD cSlice' nVars maxLimbs ss fstr
      i.toNat offC hssEq hfstrEq hc'Len (Nat.le_add_right _ ss) hoffCBnd
    have hCSlot := bnFact_splice_slot_wf fsD cSlice' maxLimbs ss (i.toNat * fstr) 1
      hssEq hoffCBnd1 hc'Len hCP.1
    have hDd0 : sbnSlotWf fsD (i.toNat * fstr + 1 + 0 * ss) maxLimbs := by
      rwa [Nat.zero_mul, Nat.add_zero]
    have hdC := hCSlot.2.2 0 (by decide) hDd0
    rw [Nat.one_mul] at hCSlot hdC
    rw [Nat.zero_mul, Nat.add_zero] at hdC
    exact hExit fsC mC hfsCLen hmCRe
      (fun idx hidx => let h := hCOther.2.2 idx hidx (hDPres idx hidx).1
        ⟨h.1, h.2.trans (hDPres idx hidx).2⟩)
      (hCOther.2.1.trans hDk) hdC.1 (hdC.2.trans hDdDec) hCSlot.1 (hCSlot.2.1.trans hCP.2)
  · intro Jd hJd
    let offD := i.toNat * fstr + 1
    have hoffDBnd0 : i.toNat * fstr + 1 + 0 * ss + ss ≤ fs1.length :=
      nat_slot_bnd hfstrEq (hfs1Len.symm ▸ hbaseBnd) (Nat.succ_pos _)
    have hoffDBnd : offD + ss ≤ fs1.length := by
      simpa only [Nat.zero_mul, Nat.add_zero] using hoffDBnd0
    refine ex1_2 (bn_slice1_ex facts dPtr fs1 offD ss hoffDBnd hdAddr) fun GD hDOut hDIn => ?_
    let dSlice := (fs1.drop offD).take ss
    have hdSliceLen : dSlice.length = ss := take_drop_len hoffDBnd
    rw [hDOut] at hm1
    have hm1' := sep_assoc_l hm1
    have hDone : ∀ (d' : List (BitVec 64)) (m' : Mem 64),
        d'.length = ss → sbnSlotWf d' 0 maxLimbs → decodeSbnAt d' 0 = Int.ofNat d.toNat →
        (array64 dPtr d' ⋆ (GD ⋆ R)) m' → Jd.fst () m' := by
      intro d' m' hd'Len hd'Wf hd'Dec hm'
      let fsD := fs1.take offD ++ d' ++ fs1.drop (offD + ss)
      have hm'Re : (array64 facts fsD ⋆ R) m' := sep_splice_back (hDIn d' hd'Len) hm'
      have hDOther := bnFact_splice_preserves_other fs1 d' nVars maxLimbs ss fstr
        i.toNat offD hssEq hfstrEq hd'Len (Nat.le_refl _) hoffDBnd
      have hDSlot := bnFact_splice_slot_wf fs1 d' maxLimbs ss (i.toNat * fstr) 0
        hssEq hoffDBnd0 hd'Len hd'Wf
      rw [Nat.zero_mul, Nat.add_zero] at hDSlot
      exact hJd () m' ⟨fsD, (list_splice_length fs1 d' offD ss hoffDBnd hd'Len).trans hfs1Len,
        hm'Re, fun idx hidx => let h := hDOther.2.2 idx hidx (hfs1Pres idx hidx).1
          ⟨h.1, h.2.trans (hfs1Pres idx hidx).2⟩,
        hDOther.2.1.trans hfs1k, hDSlot.1, hDSlot.2.1.trans hd'Dec⟩
    refine wp_jnz_eq (fun hd0 => ?_) (fun hdNe => ?_)
    · refine wp_store_zero2 (hdSliceLen.symm ▸ nat_2_le_ss hssEq) hm1' fun m2 hm2 => ?_
      have hzw := sbnSlotWf_zero_write dSlice maxLimbs
        (hdSliceLen.symm ▸ nat_ml2_le_ss hssEq)
      exact hDone _ m2 (len_set (len_set hdSliceLen)) hzw.1
        (hzw.2.trans (congrArg (fun x : BitVec 64 => Int.ofNat x.toNat) (hd0 : d = 0#64).symm)) hm2
    · have h3 : 3 ≤ dSlice.length := hdSliceLen.symm ▸ nat_3_le_ss hmlPos hssEq
      refine wp_store_imm_arg 0 (Nat.lt_of_lt_of_le (by decide) h3) hm1' fun _ hm2 =>
        wp_store_imm_arg 1 (set_lt (Nat.lt_of_lt_of_le (by decide) h3)) hm2 fun _ hm3 =>
        wp_store_imm_arg 2 (set_lt (set_lt (Nat.lt_of_lt_of_le (by decide) h3))) hm3
          fun m4 hm4 => ?_
      have hup := sbnSlotWf_u64_pos dSlice d maxLimbs hmlPos
        (hdSliceLen.symm ▸ hssEq.symm ▸ Nat.le_refl _) hdNe
      exact hDone _ m4 (len_set (len_set (len_set hdSliceLen))) hup.1 hup.2 hm4

private theorem lia_load_prob_bn_zero_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {facts : BitVec 64} {fsCur fsC : List (BitVec 64)} {R : Mem 64 → Prop} {mC : Mem 64}
    {nVars maxLimbs ss fstr : Nat} {i baseBv nvBv ssBv kind d : BitVec 64}
    {cInt : Int} {exitExpr : Expr Val Cont [i64]}
    (hnvBv : nvBv.toNat = nVars) (hssBv : ssBv.toNat = ss)
    (hmlLe : maxLimbs ≤ 64) (hnvLe : nVars ≤ 4096)
    (hssEq : ss = maxLimbs + 2) (hfstrEq : fstr = 1 + (nVars + 2) * ss)
    (hbaseEq : baseBv.toNat = i.toNat * fstr)
    (hbaseBnd : i.toNat * fstr + fstr ≤ fsCur.length)
    (hfsCLen : fsC.length = fsCur.length)
    (hmC : (array64 facts fsC ⋆ R) mC)
    (hCPres : ∀ idx, idx < i.toNat →
      bnFactSlotsWf fsC nVars maxLimbs ss fstr idx ∧
      decodeBnFact fsC nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx)
    (hCk : fsC.getD (i.toNat * fstr) 0#64 = kind)
    (hCdWf : sbnSlotWf fsC (i.toNat * fstr + 1) maxLimbs)
    (hCdDec : decodeSbnAt fsC (i.toNat * fstr + 1) = Int.ofNat d.toNat)
    (hCcWf : sbnSlotWf fsC (i.toNat * fstr + 1 + ss) maxLimbs)
    (hCcDec : decodeSbnAt fsC (i.toNat * fstr + 1 + ss) = cInt)
    (hExit : ∀ (fsV : List (BitVec 64)) (mV : Mem 64),
      fsV.length = fsCur.length →
      (array64 facts fsV ⋆ R) mV →
      (∀ idx, idx < i.toNat →
        bnFactSlotsWf fsV nVars maxLimbs ss fstr idx ∧
        decodeBnFact fsV nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx) →
      fsV.getD (i.toNat * fstr) 0#64 = kind →
      bnFactSlotsWf fsV nVars maxLimbs ss fstr i.toNat →
      decodeSbnAt fsV (i.toNat * fstr + 1) = Int.ofNat d.toNat →
      decodeSbnAt fsV (i.toNat * fstr + 1 + ss) = cInt →
      (∀ ctx, dotEval ctx (decodeBnFact fsV nVars ss fstr i.toNat).coeffs = 0) →
      wp Γ Q X exitExpr mV) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Jv =>
          Blocks.cons
            (fun pv =>
              .let_ (opCmp .ult (.var pv.fst) (.var nvBv)) fun pc =>
              .jnz (.var pc.fst)
                (.let_ (opMul (.var baseBv) (.imm 8)) fun p1 =>
                 .let_ (opAdd (.var facts) (.var p1.fst)) fun p2 =>
                 .let_ (opMul (.imm 1) (.imm 8)) fun p3 =>
                 .let_ (opAdd (.var p2.fst) (.var p3.fst)) fun p4 =>
                 .let_ (opAdd (.imm 2) (.var pv.fst)) fun p5 =>
                 .let_ (opMul (.var p5.fst) (.var ssBv)) fun p6 =>
                 .let_ (opMul (.var p6.fst) (.imm 8)) fun p7 =>
                 .let_ (opAdd (.var p4.fst) (.var p7.fst)) fun p8 =>
                 .let_ (opMul (.imm 0) (.imm 8)) fun p9 =>
                 .let_ (opAdd (.var p8.fst) (.var p9.fst)) fun p10 =>
                 .store (t := i64) (.imm 0) (.var p10.fst)
                 (.let_ (opMul (.imm 1) (.imm 8)) fun p11 =>
                  .let_ (opAdd (.var p8.fst) (.var p11.fst)) fun p12 =>
                  .store (t := i64) (.imm 0) (.var p12.fst)
                  (.let_ (opAdd (.var pv.fst) (.imm 1)) fun p13 =>
                   .jump Jv.fst (.var p13.fst, ()))))
                exitExpr)
            Blocks.nil)
        fun Jv => .jump Jv.fst (.imm 0, ())) mC := by
  let I_v : BitVec 64 → Mem 64 → Prop := fun v mV =>
    ∃ fsV : List (BitVec 64),
      fsV.length = fsCur.length ∧ (array64 facts fsV ⋆ R) mV ∧ v.toNat ≤ nVars ∧
      (∀ idx, idx < i.toNat →
        bnFactSlotsWf fsV nVars maxLimbs ss fstr idx ∧
        decodeBnFact fsV nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx) ∧
      fsV.getD (i.toNat * fstr) 0#64 = kind ∧
      sbnSlotWf fsV (i.toNat * fstr + 1) maxLimbs ∧
      decodeSbnAt fsV (i.toNat * fstr + 1) = Int.ofNat d.toNat ∧
      sbnSlotWf fsV (i.toNat * fstr + 1 + ss) maxLimbs ∧
      decodeSbnAt fsV (i.toNat * fstr + 1 + ss) = cInt ∧
      ∀ u, u < v.toNat →
        sbnSlotWf fsV (i.toNat * fstr + 1 + (2 + u) * ss) maxLimbs ∧
        decodeSbnAt fsV (i.toNat * fstr + 1 + (2 + u) * ss) = 0
  refine wp_while_i64_1 (fun v => nVars - v.toNat) I_v
    (fun Jv hJv => hJv 0#64 mC
      ⟨fsC, hfsCLen, hmC, Nat.zero_le _, hCPres, hCk, hCdWf, hCdDec, hCcWf, hCcDec,
        fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  intro Jv v mV hIv hVRec
  refine ex1 hIv fun fsV hIv =>
    and10 hIv fun hfsVLen hmV hvLe hVPres hVk hVdWf hVdDec hVcWf hVcDec hVu => ?_
  refine wp_ult_jnz (a := v) (fun hvCond => ?_) (fun hvNotCond => ?_)
  · have hvLt : v.toNat < nVars := hnvBv ▸ hvCond
    refine wp_mul_add (wp_mul_add (wp_step_add_i64 (wp_step_mul_i64 (wp_mul_add ?_))))
    let offV := i.toNat * fstr + 1 + (2 + v.toNat) * ss
    have hoffVBnd : offV + ss ≤ fsV.length :=
      nat_slot_bnd hfstrEq (hfsVLen.symm ▸ hbaseBnd) (nat_2add_lt hvLt)
    have hidxBv : ((2#64 + v) * ssBv).toNat = (2 + v.toNat) * ss :=
      nat_slot_idx_bv hssBv hmlLe hnvLe hssEq hvLt
    let vsPtr := facts + baseBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64
    have hvsAddr : vsPtr = facts + BitVec.ofNat 64 (8 * offV) :=
      ptr_off_add3_eq facts baseBv 1#64 ((2#64 + v) * ssBv)
        (i.toNat * fstr) 1 ((2 + v.toNat) * ss) hbaseEq rfl hidxBv
    refine ex1_2 (bn_slice1_ex facts vsPtr fsV offV ss hoffVBnd hvsAddr) fun GV hVOut hVIn => ?_
    let vSlice := (fsV.drop offV).take ss
    have hvSliceLen : vSlice.length = ss := take_drop_len hoffVBnd
    rw [hVOut] at hmV
    refine wp_store_zero2 (hvSliceLen.symm ▸ nat_2_le_ss hssEq) (sep_assoc_l hmV) fun m2 hm2 => ?_
    refine wp_step_add_i64 ?_
    let v2 := (vSlice.set 0 0#64).set 1 0#64
    have hv2Len : v2.length = ss := len_set (len_set hvSliceLen)
    let fsV' := fsV.take offV ++ v2 ++ fsV.drop (offV + ss)
    have hm2Re : (array64 facts fsV' ⋆ R) m2 := sep_splice_back (hVIn v2 hv2Len) hm2
    have hzv := sbnSlotWf_zero_write vSlice maxLimbs
      (hvSliceLen.symm ▸ nat_ml2_le_ss hssEq)
    have hOther := bnFact_splice_preserves_other fsV v2 nVars maxLimbs ss fstr
      i.toNat offV hssEq hfstrEq hv2Len (Nat.le_add_right _ _) hoffVBnd
    have hSlot := bnFact_splice_slot_wf fsV v2 maxLimbs ss (i.toNat * fstr) (2 + v.toNat)
      hssEq hoffVBnd hv2Len hzv.1
    have hVd0 : sbnSlotWf fsV (i.toNat * fstr + 1 + 0 * ss) maxLimbs := by
      rwa [Nat.zero_mul, Nat.add_zero]
    have hVc1 : sbnSlotWf fsV (i.toNat * fstr + 1 + 1 * ss) maxLimbs := by rwa [Nat.one_mul]
    have hd' := hSlot.2.2 0 (nat_2add_ne0 v.toNat) hVd0
    have hc' := hSlot.2.2 1 (nat_2add_ne1 v.toNat) hVc1
    rw [Nat.zero_mul, Nat.add_zero] at hd'; rw [Nat.one_mul] at hc'
    have hv1 : (v + 1#64).toNat = v.toNat + 1 :=
      bv64_add1_toNat v (Nat.lt_of_le_of_lt (Nat.le_trans hvLt hnvLe) (by decide))
    refine hVRec (v + 1#64) m2 (hv1.symm ▸ nat_sub_succ_lt hvLt)
      ⟨fsV', (list_splice_length fsV v2 offV ss hoffVBnd hv2Len).trans hfsVLen,
        hm2Re, hv1.symm ▸ hvLt,
        fun idx hidx => let h := hOther.2.2 idx hidx (hVPres idx hidx).1
          ⟨h.1, h.2.trans (hVPres idx hidx).2⟩,
        hOther.2.1.trans hVk, hd'.1, hd'.2.trans hVdDec, hc'.1, hc'.2.trans hVcDec,
        fun u hu => ?_⟩
    rw [hv1] at hu
    by_cases heq : u = v.toNat
    · subst heq; exact ⟨hSlot.1, hSlot.2.1.trans hzv.2⟩
    · have huLt : u < v.toNat := nat_lt_of_lt_succ_ne hu heq
      have hu2 := hSlot.2.2 (2 + u) (nat_2add_ne heq) (hVu u huLt).1
      exact ⟨hu2.1, hu2.2.trans (hVu u huLt).2⟩
  · have hvEq : v.toNat = nVars := Nat.le_antisymm hvLe (hnvBv ▸ hvNotCond)
    have hwfI : bnFactSlotsWf fsV nVars maxLimbs ss fstr i.toNat := by
      intro k hk
      match k with
      | 0 => rwa [Nat.zero_mul, Nat.add_zero]
      | 1 => rwa [Nat.one_mul]
      | u + 2 =>
        have hu : u < v.toNat := hvEq.symm ▸ Nat.lt_of_add_lt_add_right hk
        rw [Nat.add_comm u 2]; exact (hVu u hu).1
    have hdot0 : ∀ ctx, dotEval ctx (decodeBnFact fsV nVars ss fstr i.toNat).coeffs = 0 := by
      intro ctx; refine dotEval_zero_of_forall _ _ fun u hu => ?_
      simp only [decodeBnFact, List.length_map, List.length_range] at hu
      simp only [decodeBnFact, List.getElem_map, List.getElem_range]
      exact (hVu u (hvEq.symm ▸ hu)).2
    exact hExit fsV mV hfsVLen hmV hVPres hVk hwfI hVdDec hVcDec hdot0

private noncomputable abbrev eBnCopyTmp2
    (vsP tmp2 : BitVec 64) (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (opMul (.imm 0) (.imm 8)) fun p20 =>
  .let_ (opAdd (.var vsP) (.var p20.fst)) fun p21 =>
  .let_ (opMul (.imm 0) (.imm 8)) fun p22 =>
  .let_ (opAdd (.var tmp2) (.var p22.fst)) fun p23 =>
  .load i64 (.var p23.fst) fun ld2 =>
  .store (t := i64) (.var ld2) (.var p21.fst)
  (.let_ (opMul (.imm 1) (.imm 8)) fun p24 =>
   .let_ (opAdd (.var vsP) (.var p24.fst)) fun p25 =>
   .let_ (opMul (.imm 1) (.imm 8)) fun p26 =>
   .let_ (opAdd (.var tmp2) (.var p26.fst)) fun p27 =>
   .load i64 (.var p27.fst) fun ld3 =>
   .store (t := i64) (.var ld3) (.var p25.fst)
   (.let_ (opMul (.imm 2) (.imm 8)) fun p28 =>
    .let_ (opAdd (.var vsP) (.var p28.fst)) fun p29 =>
    .let_ (opMul (.imm 2) (.imm 8)) fun p30 =>
    .let_ (opAdd (.var tmp2) (.var p30.fst)) fun p31 =>
    .let_ (opMul (.imm 1) (.imm 8)) fun p32 =>
    .let_ (opAdd (.var tmp2) (.var p32.fst)) fun p33 =>
    .load i64 (.var p33.fst) fun ld4 =>
    .call (as := [i64, i64, i64]) (bs := []) "bn_copy"
      (.var p29.fst, .var p31.fst, .var ld4, ()) fun _ => k))

private theorem lia_load_prob_bn_copy_back {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {vsP tmp2 : BitVec 64} {vSlice t2' : List (BitVec 64)} {R : Mem 64 → Prop} {m2 : Mem 64}
    {maxLimbs : Nat} {k : Expr Val Cont [i64]}
    (hmlLe : maxLimbs ≤ 64) (hvLen : maxLimbs + 2 ≤ vSlice.length)
    (ht2Wf : sbnSlotWf t2' 0 maxLimbs)
    (hm2 : (array64 vsP vSlice ⋆ array64 tmp2 t2' ⋆ R) m2)
    (hk : ∀ (vNew : List (BitVec 64)) (m5 : Mem 64),
      vNew.length = vSlice.length → sbnSlotWf vNew 0 maxLimbs →
      decodeSbnAt vNew 0 = decodeSbnAt t2' 0 →
      (array64 vsP vNew ⋆ array64 tmp2 t2' ⋆ R) m5 → wp Γ Q X k m5) :
    wp Γ Q X (eBnCopyTmp2 vsP tmp2 k) m2 := by
  have hv2 : 2 ≤ vSlice.length := Nat.le_trans (Nat.le_add_left 2 maxLimbs) hvLen
  have ht2Len : 2 + maxLimbs ≤ t2'.length := Nat.zero_add 2 ▸ ht2Wf.1
  have ht2 : 2 ≤ t2'.length := Nat.le_trans (Nat.le_add_right 2 maxLimbs) ht2Len
  have ht0 : 0 < t2'.length := Nat.lt_of_lt_of_le (by decide) ht2
  have ht1 : 1 < t2'.length := Nat.lt_of_lt_of_le (by decide) ht2
  have hv0 : 0 < vSlice.length := Nat.lt_of_lt_of_le (by decide) hv2
  have hv1 : 1 < vSlice.length := Nat.lt_of_lt_of_le (by decide) hv2
  let h0 := t2'.getD 0 0#64
  let h1 := t2'.getD 1 0#64
  refine wp_mul_add (wp_load_imm_getD 0 ht0 (sep2_2 hm2) ?_)
  refine wp_store_array64 (i := 0) (addr_mul8_imm vsP 0) hv0 (sep2_1 hm2) fun _ hm3 => ?_
  have hm3' := sep2_1_back hm3
  refine wp_mul_add (wp_load_imm_getD 1 ht1 (sep2_2 hm3') ?_)
  refine wp_store_array64 (i := 1) (addr_mul8_imm vsP 1) (set_lt hv1) (sep2_1 hm3')
    fun m4 hm4 => ?_
  have hm4' : (array64 vsP ((vSlice.set 0 h0).set 1 h1) ⋆ array64 tmp2 t2' ⋆ R) m4 :=
    sep2_1_back hm4
  refine wp_mul_add (wp_mul_add (wp_load_imm_getD 1 ht1 (sep2_2 hm4') ?_))
  have hm4Split : (array64 (vsP + 16#64) (vSlice.drop 2) ⋆ array64 (tmp2 + 16#64) (t2'.drop 2) ⋆
      (array64 vsP [h0, h1] ⋆ array64 tmp2 (t2'.take 2) ⋆ R)) m4 := by
    rw [list_set01_eq vSlice h0 h1 hv2, ← sbnSlot_join2 vsP h0 h1 (vSlice.drop 2),
      sbnSlot_split2 tmp2 t2' ht2] at hm4'
    exact sep_split2_in hm4'
  have hh1Le : (t2'.getD 1 0#64).toNat ≤ maxLimbs := Nat.zero_add 1 ▸ ht2Wf.2.2.1
  refine call_step hCopy ⟨vSlice.drop 2, t2'.drop 2,
    array64 vsP [h0, h1] ⋆ array64 tmp2 (t2'.take 2) ⋆ R,
    (by rw [List.length_drop]
        exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_right hh1Le 2) hvLen)),
    (by rw [List.length_drop]
        exact Nat.le_sub_of_add_le' (Nat.le_trans (Nat.add_le_add_left hh1Le 2) ht2Len)),
    hm4Split, ?_⟩
  intro m5 hm5
  have hm5' : (array64 (vsP + 16#64) ((t2'.drop 2).take h1.toNat ++ (vSlice.drop 2).drop h1.toNat) ⋆
      array64 (tmp2 + 16#64) (t2'.drop 2) ⋆
      (array64 vsP [h0, h1] ⋆ array64 tmp2 (t2'.take 2) ⋆ R)) m5 := hm5
  have hsc := sbn_slot_copy_wf t2' vSlice maxLimbs hmlLe ht2Wf hvLen
  have hm5Re : (array64 vsP (h0 :: h1 :: ((t2'.drop 2).take h1.toNat ++
      (vSlice.drop 2).drop h1.toNat)) ⋆ array64 tmp2 t2' ⋆ R) m5 := by
    have hre := sep_split2_out hm5'
    rwa [sbnSlot_join2 vsP h0 h1 _, ← sbnSlot_split2 tmp2 t2' ht2] at hre
  exact hk _ m5 hsc.1 hsc.2.1 hsc.2.2 hm5Re

private noncomputable abbrev eBnLoadTermStep
    (prob facts tmp0 tmp1 tmp2 baseBv nvBv mlBv ssBv offT t : BitVec 64)
    (Jt : Cont [i64, i64]) : Expr Val Cont [i64] :=
  .let_ (opMul (.var offT) (.imm 8)) fun p3 =>
  .let_ (opAdd (.var prob) (.var p3.fst)) fun p4 =>
  .load i64 (.var p4.fst) fun ld =>
  .let_ (opAdd (.var offT) (.imm 1)) fun p5 =>
  .let_ (opMul (.var p5.fst) (.imm 8)) fun p6 =>
  .let_ (opAdd (.var prob) (.var p6.fst)) fun p7 =>
  .load i64 (.var p7.fst) fun ld1 =>
  .let_ (opAdd (.var offT) (.imm 2)) fun p8 =>
  .let_ (opCmp .uge (.var ld) (.var nvBv)) fun p9 =>
  .jnz (.var p9.fst) eDivRet0
  (.call (as := [i64, i64]) (bs := [i64]) "sbn_from_i64"
    (.var tmp1, .var ld1, ()) fun c1 =>
   .let_ (opCmp .eq (.var c1.fst) (.imm 0)) fun p10 =>
   .jnz (.var p10.fst) eDivRet0
   (.let_ (opMul (.var baseBv) (.imm 8)) fun p11 =>
    .let_ (opAdd (.var facts) (.var p11.fst)) fun p12 =>
    .let_ (opMul (.imm 1) (.imm 8)) fun p13 =>
    .let_ (opAdd (.var p12.fst) (.var p13.fst)) fun p14 =>
    .let_ (opAdd (.imm 2) (.var ld)) fun p15 =>
    .let_ (opMul (.var p15.fst) (.var ssBv)) fun p16 =>
    .let_ (opMul (.var p16.fst) (.imm 8)) fun p17 =>
    .let_ (opAdd (.var p14.fst) (.var p17.fst)) fun p18 =>
    .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_add_signed"
      (.var p18.fst, .var tmp1, .var tmp2, .var tmp0, .var mlBv, ()) fun c2 =>
    .let_ (opCmp .eq (.var c2.fst) (.imm 0)) fun p19 =>
    .jnz (.var p19.fst) eDivRet0
    (eBnCopyTmp2 p18.fst tmp2
      (.let_ (opAdd (.var t) (.imm 1)) fun p34 =>
       .jump Jt (.var p8.fst, .var p34.fst, ())))))

private theorem lia_load_prob_bn_term_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hFrom : Γ.Has "sbn_from_i64" sbnFromI64Spec)
    (hAdd : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    {prob facts tmp0 tmp1 tmp2 : BitVec 64}
    {ps fsT t0 t1 t2 : List (BitVec 64)} {R : Mem 64 → Prop} {mT : Mem 64}
    {nVars maxLimbs ss fstr tstr : Nat}
    {i baseBv nvBv mlBv ssBv offT t : BitVec 64} {Jt : Cont [i64, i64]}
    (hnvBv : nvBv.toNat = nVars) (hmlBv : mlBv.toNat = maxLimbs) (hssBv : ssBv.toNat = ss)
    (hmlPos : 1 ≤ maxLimbs) (hmlLe : maxLimbs ≤ 64) (hnvLe : nVars ≤ 4096)
    (hssEq : ss = maxLimbs + 2) (hfstrEq : fstr = 1 + (nVars + 2) * ss)
    (htstrLo : maxLimbs + 2 ≤ tstr) (htstrHi : tstr < 2 ^ 58)
    (ht0Len : t0.length = tstr) (ht1Len : t1.length = tstr) (ht2Len : t2.length = tstr)
    (hpsLt : ps.length < 2 ^ 58) (hoffTBnd : offT.toNat + 2 ≤ ps.length)
    (hbaseEq : baseBv.toNat = i.toNat * fstr)
    (hbaseBnd : i.toNat * fstr + fstr ≤ fsT.length)
    (hfsTWf : bnFactSlotsWf fsT nVars maxLimbs ss fstr i.toNat)
    (hmT : (array64 prob ps ⋆ array64 facts fsT ⋆ array64 tmp0 t0 ⋆
      array64 tmp1 t1 ⋆ array64 tmp2 t2 ⋆ R) mT)
    (hFail : ∀ fs' t0' t1' t2' m',
      fs'.length = fsT.length → t0'.length = tstr → t1'.length = tstr → t2'.length = tstr →
      (array64 prob ps ⋆ array64 facts fs' ⋆ array64 tmp0 t0' ⋆
        array64 tmp1 t1' ⋆ array64 tmp2 t2' ⋆ R) m' →
      Q (0#64, ()) m')
    (hStep : ∀ (vr cf : BitVec 64) (vNew t0' t1' t2' : List (BitVec 64)) (m' : Mem 64),
      vr = ps.getD offT.toNat 0#64 → cf = ps.getD (offT.toNat + 1) 0#64 →
      vr.toNat < nVars → vNew.length = ss →
      t0'.length = tstr → t1'.length = tstr → t2'.length = tstr →
      sbnSlotWf vNew 0 maxLimbs →
      decodeSbnAt vNew 0 =
        decodeSbnAt fsT (i.toNat * fstr + 1 + (2 + vr.toNat) * ss) + cf.toInt →
      let offV := i.toNat * fstr + 1 + (2 + vr.toNat) * ss
      (array64 prob ps ⋆ array64 facts (fsT.take offV ++ vNew ++ fsT.drop (offV + ss)) ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 tmp2 t2' ⋆ R) m' →
      Jt (offT + 2#64, t + 1#64, ()) m') :
    wp Γ Q X
      (eBnLoadTermStep prob facts tmp0 tmp1 tmp2 baseBv nvBv mlBv ssBv offT t Jt) mT := by
  have hoff0 : offT.toNat < ps.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hoffTBnd
  have hoff1 : offT.toNat + 1 < ps.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) hoffTBnd
  have hoff164 : offT.toNat + 1 < 2 ^ 64 := Nat.lt_trans (Nat.lt_trans hoff1 hpsLt) (by decide)
  have hmTP := sep5_1 hmT
  refine wp_load_getD offT.toNat (addr_mul8_var prob offT) hoff0 hmTP ?_
  refine wp_step_add_i64 (wp_load_getD (offT.toNat + 1)
    (addr_add_mul8 prob offT 1#64 hoff164) hoff1 hmTP ?_)
  refine wp_step_add_i64 ?_
  let vr := ps.getD offT.toNat 0#64
  let cf := ps.getD (offT.toNat + 1) 0#64
  refine wp_jnz_uge (fun _ => wp_ret_imm (hFail fsT t0 t1 t2 mT rfl ht0Len ht1Len ht2Len hmT))
    (fun hvrLt0 => ?_)
  have hvrLt : vr.toNat < nVars := hnvBv ▸ hvrLt0
  refine call_step hFrom ⟨t1, maxLimbs,
    array64 prob ps ⋆ array64 facts fsT ⋆ array64 tmp0 t0 ⋆ array64 tmp2 t2 ⋆ R,
    hmlPos, hmlLe, ht1Len.symm ▸ htstrLo, ht1Len.symm ▸ htstrHi, sep5_4 hmT, ?_⟩
  intro ret1 t1' m1 hret1 ht1'0 hm1 hFromPost
  have ht1'Len : t1'.length = tstr := ht1'0.trans ht1Len
  refine wp_jnz_eq (fun _ => wp_ret_imm (hFail fsT t0 t1' t2 m1 rfl ht0Len ht1'Len ht2Len
    (sep5_4_back hm1))) (fun hret1Ne => ?_)
  have hFP := hFromPost (bv64_eq1 hret1 hret1Ne)
  have ht1Dec : decodeSbnAt t1' 0 = cf.toInt := hFP.2
  refine wp_mul_add (wp_mul_add (wp_step_add_i64 (wp_step_mul_i64 (wp_mul_add ?_))))
  let offV := i.toNat * fstr + 1 + (2 + vr.toNat) * ss
  have hoffVBnd : offV + ss ≤ fsT.length := nat_slot_bnd hfstrEq hbaseBnd (nat_2add_lt hvrLt)
  have hidxBv : ((2#64 + vr) * ssBv).toNat = (2 + vr.toNat) * ss :=
    nat_slot_idx_bv hssBv hmlLe hnvLe hssEq hvrLt
  let vsPtr := facts + baseBv * 8#64 + 1#64 * 8#64 + (2#64 + vr) * ssBv * 8#64
  have hvsAddr : vsPtr = facts + BitVec.ofNat 64 (8 * offV) :=
    ptr_off_add3_eq facts baseBv 1#64 ((2#64 + vr) * ssBv)
      (i.toNat * fstr) 1 ((2 + vr.toNat) * ss) hbaseEq rfl hidxBv
  refine ex1_2 (bn_slice1_ex facts vsPtr fsT offV ss hoffVBnd hvsAddr) fun GV hVOut hVIn => ?_
  let vSlice := (fsT.drop offV).take ss
  have hvSliceLen : vSlice.length = ss := take_drop_len hoffVBnd
  have hslotWf := hfsTWf (2 + vr.toNat) (nat_2add_lt hvrLt)
  have hvSliceWf : sbnSlotWf vSlice 0 maxLimbs :=
    sbnSlotWf_slice_of fsT offV maxLimbs ss hssEq hoffVBnd hslotWf
  have hvSliceDec : decodeSbnAt vSlice 0 = decodeSbnAt fsT offV :=
    decodeSbnAt_slice fsT offV maxLimbs ss hssEq hoffVBnd hslotWf.2.2.1
  rw [hVOut] at hm1
  refine call_step hAdd ⟨vSlice, t1', t2, t0, array64 prob ps ⋆ GV ⋆ R,
    hmlBv.symm ▸ hmlPos, hmlBv.symm ▸ hmlLe, hmlBv.symm ▸ hvSliceWf, hmlBv.symm ▸ hFP.1,
    hmlBv.symm ▸ ht2Len.symm ▸ htstrLo,
    hmlBv.symm ▸ ht0Len.symm ▸ Nat.le_trans (Nat.add_le_add_left (by decide) maxLimbs) htstrLo,
    hvSliceLen.symm ▸ nat_ss_lt58 hmlLe hssEq,
    ht1'Len.symm ▸ htstrHi, ht2Len.symm ▸ htstrHi, ht0Len.symm ▸ htstrHi,
    sep_tstep_in hm1, ?_⟩
  intro ret2 t2' t0' m2 hret2 ht2'0 ht0'0 hm2 hAddPost
  have ht2'Len : t2'.length = tstr := ht2'0.trans ht2Len
  have ht0'Len : t0'.length = tstr := ht0'0.trans ht0Len
  refine wp_jnz_eq (fun _ => wp_ret_imm
    (hFail _ t0' t1' t2' m2 (list_splice_length fsT vSlice offV ss hoffVBnd hvSliceLen)
      ht0'Len ht1'Len ht2'Len (sep_tstep_splice (hVIn vSlice hvSliceLen) hm2))) (fun hret2Ne => ?_)
  have hAP := hAddPost (bv64_eq1 hret2 hret2Ne)
  have ht2Wf : sbnSlotWf t2' 0 maxLimbs := hmlBv ▸ (hAP.1 : sbnSlotWf t2' 0 mlBv.toNat)
  refine lia_load_prob_bn_copy_back hCopy hmlLe (hvSliceLen.symm ▸ hssEq.symm ▸ Nat.le_refl _)
    ht2Wf (sep_copy_in hm2) fun vNew m5 hvNewLen0 hvNewWf hvNewDec hm5 => ?_
  refine wp_step_add_i64 ?_
  have hvNewLen : vNew.length = ss := hvNewLen0.trans hvSliceLen
  exact hStep vr cf vNew t0' t1' t2' m5 rfl rfl hvrLt hvNewLen ht0'Len ht1'Len ht2'Len
    hvNewWf (by rw [hvNewDec, hAP.2, hvSliceDec, ht1Dec])
    (sep_tstep_splice (hVIn vNew hvNewLen) (sep_copy_out hm5))

private theorem lia_load_prob_bn_term_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hFrom : Γ.Has "sbn_from_i64" sbnFromI64Spec)
    (hAdd : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    {prob facts tmp0 tmp1 tmp2 : BitVec 64}
    {ps fsCur fsV t0 t1 t2 : List (BitVec 64)} {R : Mem 64 → Prop} {mV : Mem 64}
    {nVars maxLimbs ss fstr tstr : Nat}
    {off offInit i baseBv nvBv mlBv ssBv nTerms kind d : BitVec 64} {cInt : Int}
    {exitExpr : BitVec 64 × BitVec 64 × PUnit → Expr Val Cont [i64]}
    (hnvBv : nvBv.toNat = nVars) (hmlBv : mlBv.toNat = maxLimbs) (hssBv : ssBv.toNat = ss)
    (hmlPos : 1 ≤ maxLimbs) (hmlLe : maxLimbs ≤ 64) (hnvLe : nVars ≤ 4096)
    (hssEq : ss = maxLimbs + 2) (hfstrEq : fstr = 1 + (nVars + 2) * ss)
    (htstrLo : maxLimbs + 2 ≤ tstr) (htstrHi : tstr < 2 ^ 58)
    (ht0Len : t0.length = tstr) (ht1Len : t1.length = tstr) (ht2Len : t2.length = tstr)
    (hpsLt : ps.length < 2 ^ 58) (hoffInit : offInit.toNat = off.toNat + 3)
    (hntBnd : off.toNat + 3 + 2 * nTerms.toNat ≤ ps.length)
    (hbaseEq : baseBv.toNat = i.toNat * fstr)
    (hbaseBnd : i.toNat * fstr + fstr ≤ fsCur.length)
    (hfsVLen : fsV.length = fsCur.length)
    (hmV : (array64 prob ps ⋆ array64 facts fsV ⋆ array64 tmp0 t0 ⋆
      array64 tmp1 t1 ⋆ array64 tmp2 t2 ⋆ R) mV)
    (hVPres : ∀ idx, idx < i.toNat →
      bnFactSlotsWf fsV nVars maxLimbs ss fstr idx ∧
      decodeBnFact fsV nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx)
    (hVk : fsV.getD (i.toNat * fstr) 0#64 = kind)
    (hVwf : bnFactSlotsWf fsV nVars maxLimbs ss fstr i.toNat)
    (hVdDec : decodeSbnAt fsV (i.toNat * fstr + 1) = Int.ofNat d.toNat)
    (hVcDec : decodeSbnAt fsV (i.toNat * fstr + 1 + ss) = cInt)
    (hVdot : ∀ ctx, dotEval ctx (decodeBnFact fsV nVars ss fstr i.toNat).coeffs = 0)
    (hFail : ∀ fs' t0' t1' t2' m',
      fs'.length = fsCur.length → t0'.length = tstr → t1'.length = tstr → t2'.length = tstr →
      (array64 prob ps ⋆ array64 facts fs' ⋆ array64 tmp0 t0' ⋆
        array64 tmp1 t1' ⋆ array64 tmp2 t2' ⋆ R) m' →
      Q (0#64, ()) m')
    (hExit : ∀ (offEnd tEnd : BitVec 64) (fsT t0' t1' t2' : List (BitVec 64)) (mT : Mem 64),
      offEnd.toNat = off.toNat + 3 + 2 * nTerms.toNat →
      fsT.length = fsCur.length →
      t0'.length = tstr → t1'.length = tstr → t2'.length = tstr →
      (array64 prob ps ⋆ array64 facts fsT ⋆ array64 tmp0 t0' ⋆
        array64 tmp1 t1' ⋆ array64 tmp2 t2' ⋆ R) mT →
      (∀ idx, idx < i.toNat →
        bnFactSlotsWf fsT nVars maxLimbs ss fstr idx ∧
        decodeBnFact fsT nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx) →
      fsT.getD (i.toNat * fstr) 0#64 = kind →
      bnFactSlotsWf fsT nVars maxLimbs ss fstr i.toNat →
      decodeSbnAt fsT (i.toNat * fstr + 1) = Int.ofNat d.toNat →
      decodeSbnAt fsT (i.toNat * fstr + 1 + ss) = cInt →
      (parseTermsW ps (off.toNat + 3) nTerms.toNat).all (fun p => decide (p.1 < nVars)) = true →
      (∀ ctx, dotEval ctx (decodeBnFact fsT nVars ss fstr i.toNat).coeffs =
        evalTermsList ctx 0 (parseTermsW ps (off.toNat + 3) nTerms.toNat)) →
      wp Γ Q X (exitExpr (offEnd, tEnd, ())) mT) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Jt =>
          Blocks.cons
            (fun p =>
              .let_ (opCmp .ult (.var p.snd.fst) (.var nTerms)) fun pc =>
              .jnz (.var pc.fst)
                (eBnLoadTermStep prob facts tmp0 tmp1 tmp2 baseBv nvBv mlBv ssBv
                  p.fst p.snd.fst Jt.fst)
                (exitExpr p))
            Blocks.nil)
        fun Jt => .jump Jt.fst (.var offInit, .imm 0, ())) mV := by
  let I_t : BitVec 64 → BitVec 64 → Mem 64 → Prop := fun offT t mT =>
    ∃ (fsT t0T t1T t2T : List (BitVec 64)),
      fsT.length = fsCur.length ∧
      t0T.length = tstr ∧ t1T.length = tstr ∧ t2T.length = tstr ∧
      (array64 prob ps ⋆ array64 facts fsT ⋆ array64 tmp0 t0T ⋆
        array64 tmp1 t1T ⋆ array64 tmp2 t2T ⋆ R) mT ∧
      t.toNat ≤ nTerms.toNat ∧ offT.toNat = off.toNat + 3 + 2 * t.toNat ∧
      (∀ idx, idx < i.toNat →
        bnFactSlotsWf fsT nVars maxLimbs ss fstr idx ∧
        decodeBnFact fsT nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx) ∧
      fsT.getD (i.toNat * fstr) 0#64 = kind ∧
      bnFactSlotsWf fsT nVars maxLimbs ss fstr i.toNat ∧
      decodeSbnAt fsT (i.toNat * fstr + 1) = Int.ofNat d.toNat ∧
      decodeSbnAt fsT (i.toNat * fstr + 1 + ss) = cInt ∧
      (parseTermsW ps (off.toNat + 3) t.toNat).all (fun p => decide (p.1 < nVars)) = true ∧
      ∀ ctx, dotEval ctx (decodeBnFact fsT nVars ss fstr i.toNat).coeffs =
        evalTermsList ctx 0 (parseTermsW ps (off.toNat + 3) t.toNat)
  refine wp_while_i64_2 (fun _ t => nTerms.toNat - t.toNat) I_t
    (fun Jt hJt => hJt offInit 0#64 mV
      ⟨fsV, t0, t1, t2, hfsVLen, ht0Len, ht1Len, ht2Len, hmV, Nat.zero_le _,
        hoffInit.trans (Nat.add_zero _).symm,
        hVPres, hVk, hVwf, hVdDec, hVcDec, rfl, hVdot⟩) ?_
  intro Jt offT t mT hIt hTRec
  refine ex4 hIt fun fsT t0T t1T t2T hIt =>
    and14 hIt fun hfsTLen ht0TLen ht1TLen ht2TLen hmT htLe hoffT hTPres hTk hTwf
      hTdDec hTcDec hTall hTdot => ?_
  refine wp_ult_jnz (a := t) (fun htLt => ?_) (fun htNotCond => ?_)
  · have hoffTBnd : offT.toNat + 2 ≤ ps.length := hoffT.symm ▸ nat_offT_add2_le htLt hntBnd
    refine lia_load_prob_bn_term_step hCopy hFrom hAdd (offT := offT) (t := t)
      hnvBv hmlBv hssBv hmlPos hmlLe hnvLe hssEq hfstrEq htstrLo htstrHi
      ht0TLen ht1TLen ht2TLen hpsLt hoffTBnd hbaseEq (hfsTLen.symm ▸ hbaseBnd) hTwf hmT
      (fun fs' t0' t1' t2' m' h1 h2 h3 h4 hm' => hFail fs' t0' t1' t2' m' (h1.trans hfsTLen)
        h2 h3 h4 hm') ?_
    intro vr cf vNew t0' t1' t2' m' hvrGet hcfGet hvrLt hvNewLen ht0'Len ht1'Len ht2'Len
      hvNewWf hvNewDec
    dsimp only; intro hm'
    let offV := i.toNat * fstr + 1 + (2 + vr.toNat) * ss
    have hoffVBnd : offV + ss ≤ fsT.length :=
      nat_slot_bnd hfstrEq (hfsTLen.symm ▸ hbaseBnd) (nat_2add_lt hvrLt)
    let fsT' := fsT.take offV ++ vNew ++ fsT.drop (offV + ss)
    have hOther := bnFact_splice_preserves_other fsT vNew nVars maxLimbs ss fstr
      i.toNat offV hssEq hfstrEq hvNewLen (Nat.le_add_right _ _) hoffVBnd
    have hSlot := bnFact_splice_slot_wf fsT vNew maxLimbs ss (i.toNat * fstr) (2 + vr.toNat)
      hssEq hoffVBnd hvNewLen hvNewWf
    have hwf' : bnFactSlotsWf fsT' nVars maxLimbs ss fstr i.toNat := by
      intro k hk
      by_cases heq : k = 2 + vr.toNat
      · subst heq; exact hSlot.1
      · exact (hSlot.2.2 k heq (hTwf k hk)).1
    have hd' := hSlot.2.2 0 (nat_2add_ne0 vr.toNat) (hTwf 0 (Nat.succ_pos _))
    have hc' := hSlot.2.2 1 (nat_2add_ne1 vr.toNat) (hTwf 1 (Nat.succ_lt_succ (Nat.succ_pos _)))
    rw [Nat.zero_mul, Nat.add_zero] at hd'; rw [Nat.one_mul] at hc'
    have htSucc : (t + 1#64).toNat = t.toNat + 1 :=
      bv64_add1_toNat t (Nat.lt_of_le_of_lt htLt nTerms.isLt)
    have hoff2 : (offT + 2#64).toNat = offT.toNat + 2 :=
      bv64_add_k_toNat offT 2 (Nat.lt_trans (Nat.lt_of_le_of_lt hoffTBnd hpsLt) (by decide))
    refine hTRec (offT + 2#64) (t + 1#64) m' (htSucc.symm ▸ nat_sub_succ_lt htLt)
      ⟨fsT', t0', t1', t2',
        (list_splice_length fsT vNew offV ss hoffVBnd hvNewLen).trans hfsTLen,
        ht0'Len, ht1'Len, ht2'Len, hm', htSucc.symm ▸ htLt,
        by rw [hoff2, htSucc, hoffT, Nat.mul_succ, Nat.add_assoc],
        fun idx hidx => let h := hOther.2.2 idx hidx (hTPres idx hidx).1
          ⟨h.1, h.2.trans (hTPres idx hidx).2⟩,
        hOther.2.1.trans hTk, hwf', hd'.2.trans hTdDec, hc'.2.trans hTcDec, ?_, ?_⟩
    · rw [htSucc, parseTermsW_succ_right, List.all_append, hTall, ← hoffT, ← hvrGet]
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, decide_eq_true_eq]
      exact hvrLt
    · intro ctx
      rw [htSucc, parseTermsW_succ_right, evalTermsList_append,
        ← hoffT, ← hvrGet, ← hcfGet, ← hTdot ctx,
        decodeBnFact_coeffs_splice fsT vNew nVars maxLimbs ss fstr i.toNat vr.toNat
          hssEq hvrLt hoffVBnd hvNewLen hvNewWf hTwf]
      have hgetC : (decodeBnFact fsT nVars ss fstr i.toNat).coeffs.getD vr.toNat 0 =
          decodeSbnAt fsT offV := by
        simp only [decodeBnFact, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hvrLt, Option.map_some, Option.getD_some, offV]
      rw [hvNewDec, ← hgetC]
      exact dotEval_set_add ctx (decodeBnFact fsT nVars ss fstr i.toNat).coeffs vr.toNat cf.toInt
        (by simp only [decodeBnFact, List.length_map, List.length_range]; exact hvrLt)
  · have htEq : t.toNat = nTerms.toNat := Nat.le_antisymm htLe htNotCond
    exact hExit offT t fsT t0T t1T t2T mT (htEq ▸ hoffT) hfsTLen ht0TLen ht1TLen ht2TLen hmT
      hTPres hTk hTwf hTdDec hTcDec (htEq ▸ hTall) (htEq ▸ hTdot)

/-! ## 3. Prologue, Outer-Loop Header, and `lia_load_prob_bn_wp` -/

private theorem wp_bn_load_prologue {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mPtr tmp : BitVec 64} {ms : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hmsLen : ms.length = 16) (hmM : (array64 mPtr ms ⋆ R) m)
    (hk : wp Γ Q X (k (ms.getD 0 0#64) (ms.getD 1 0#64) (ms.getD 5 0#64)
      (ms.getD 6 0#64) (ms.getD 7 0#64)
      (tmp + (ms.getD 8 0#64 + 2#64) * 8#64, ())
      (tmp + 2#64 * (ms.getD 8 0#64 + 2#64) * 8#64, ())) m) :
    wp Γ Q X
      (.let_ (opMul (.imm 0) (.imm 8)) fun p1 =>
       .let_ (opAdd (.var mPtr) (.var p1.fst)) fun p2 =>
       .load i64 (.var p2.fst) fun nv =>
       .let_ (opMul (.imm 1) (.imm 8)) fun p3 =>
       .let_ (opAdd (.var mPtr) (.var p3.fst)) fun p4 =>
       .load i64 (.var p4.fst) fun nh =>
       .let_ (opMul (.imm 5) (.imm 8)) fun p5 =>
       .let_ (opAdd (.var mPtr) (.var p5.fst)) fun p6 =>
       .load i64 (.var p6.fst) fun ml =>
       .let_ (opMul (.imm 6) (.imm 8)) fun p7 =>
       .let_ (opAdd (.var mPtr) (.var p7.fst)) fun p8 =>
       .load i64 (.var p8.fst) fun ss =>
       .let_ (opMul (.imm 7) (.imm 8)) fun p9 =>
       .let_ (opAdd (.var mPtr) (.var p9.fst)) fun p10 =>
       .load i64 (.var p10.fst) fun fs =>
       .let_ (opMul (.imm 8) (.imm 8)) fun p11 =>
       .let_ (opAdd (.var mPtr) (.var p11.fst)) fun p12 =>
       .load i64 (.var p12.fst) fun cap =>
       .let_ (opAdd (.var cap) (.imm 2)) fun ts =>
       .let_ (opMul (.var ts.fst) (.imm 8)) fun p13 =>
       .let_ (opAdd (.var tmp) (.var p13.fst)) fun t1 =>
       .let_ (opMul (.imm 2) (.var ts.fst)) fun p14 =>
       .let_ (opMul (.var p14.fst) (.imm 8)) fun p15 =>
       .let_ (opAdd (.var tmp) (.var p15.fst)) fun t2 =>
       k nv nh ml ss fs t1 t2) m :=
  wp_load_imm_getD 0 (hmsLen.symm ▸ by decide) hmM
    (wp_load_imm_getD 1 (hmsLen.symm ▸ by decide) hmM
    (wp_load_imm_getD 5 (hmsLen.symm ▸ by decide) hmM
    (wp_load_imm_getD 6 (hmsLen.symm ▸ by decide) hmM
    (wp_load_imm_getD 7 (hmsLen.symm ▸ by decide) hmM
    (wp_load_imm_getD 8 (hmsLen.symm ▸ by decide) hmM
    (wp_step_add_i64 (wp_mul_add (wp_step_mul_i64 (wp_mul_add hk)))))))))

private theorem lia_load_prob_bn_outer_hdr {Γ : Env} {Q : Post [i64]} {X : XPost}
    {prob pwords facts off i fsBv : BitVec 64}
    {ps fsCur : List (BitVec 64)} {R : Mem 64 → Prop} {mCur : Mem 64}
    {nVars maxLimbs ss fstr maxFacts : Nat}
    {exitExpr : Tup Val [i64] → BitVec 64 → BitVec 64 → Tup Val [i64] →
      Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hpwords : pwords.toNat = ps.length) (hpsLt : ps.length < 2 ^ 58)
    (hoffLe : off.toNat ≤ ps.length)
    (hfsBv : fsBv.toNat = fstr) (hssEq : ss = maxLimbs + 2)
    (hfstrEq : fstr = 1 + (nVars + 2) * ss)
    (hfstrLe : fstr ≤ 1 + 4098 * 66) (hmfLe : maxFacts ≤ 4096)
    (hiMf : i.toNat < maxFacts) (hfsLen : fsCur.length = maxFacts * fstr)
    (hwfCur : ∀ idx, idx < i.toNat → bnFactSlotsWf fsCur nVars maxLimbs ss fstr idx)
    (hmCur : (array64 prob ps ⋆ array64 facts fsCur ⋆ R) mCur)
    (hFail : Q (0#64, ()) mCur)
    (hExit : ∀ (m1 : Mem 64),
      let hw0 := ps.getD off.toNat 0#64
      let kind := hw0 &&& 255#64
      let nTerms := hw0 >>> 8#64
      let c := ps.getD (off.toNat + 1) 0#64
      let d := ps.getD (off.toNat + 2) 0#64
      let fs1 := fsCur.set (i.toNat * fstr) kind
      off.toNat + 3 ≤ ps.length →
      (off + 3#64).toNat = off.toNat + 3 →
      kind.toNat ≤ 2 → (kind.toNat = 2 → 0 < d.toNat) →
      off.toNat + 3 + 2 * nTerms.toNat ≤ ps.length →
      (i * fsBv).toNat = i.toNat * fstr →
      i.toNat * fstr + fstr ≤ fsCur.length →
      fs1.length = fsCur.length →
      (array64 facts fs1 ⋆ (array64 prob ps ⋆ R)) m1 →
      (∀ idx, idx < i.toNat →
        bnFactSlotsWf fs1 nVars maxLimbs ss fstr idx ∧
        decodeBnFact fs1 nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx) →
      fs1.getD (i.toNat * fstr) 0#64 = kind →
      wp Γ Q X (exitExpr (nTerms, ()) c d (off + 3#64, ()) (i * fsBv, ())
        (facts + (i * fsBv) * 8#64 + 1#64 * 8#64, ())) m1) :
    wp Γ Q X
      (.let_ (opAdd (.var off) (.imm 3)) fun p1 =>
       .let_ (opCmp .ugt (.var p1.fst) (.var pwords)) fun p2 =>
       .jnz (.var p2.fst) eDivRet0
       (.let_ (opMul (.var off) (.imm 8)) fun p3 =>
        .let_ (opAdd (.var prob) (.var p3.fst)) fun p4 =>
        .load i64 (.var p4.fst) fun hw0 =>
        .let_ (op2 (.and i64) (.var hw0) (.imm 255)) fun kind =>
        .let_ (op2 (.lshr i64) (.var hw0) (.imm 8)) fun nTerms =>
        .let_ (opAdd (.var off) (.imm 1)) fun p5 =>
        .let_ (opMul (.var p5.fst) (.imm 8)) fun p6 =>
        .let_ (opAdd (.var prob) (.var p6.fst)) fun p7 =>
        .load i64 (.var p7.fst) fun c =>
        .let_ (opAdd (.var off) (.imm 2)) fun p8 =>
        .let_ (opMul (.var p8.fst) (.imm 8)) fun p9 =>
        .let_ (opAdd (.var prob) (.var p9.fst)) fun p10 =>
        .load i64 (.var p10.fst) fun d =>
        .let_ (opAdd (.var off) (.imm 3)) fun offInit =>
        .let_ (opCmp .ugt (.var kind.fst) (.imm 2)) fun p11 =>
        .jnz (.var p11.fst) eDivRet0
        (Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun _ =>
            .let_ (opCmp .ugt (.var nTerms.fst) (.imm 268435455)) fun p12 =>
            .jnz (.var p12.fst) eDivRet0
            (.let_ (opMul (.imm 2) (.var nTerms.fst)) fun p13 =>
             .let_ (opAdd (.var offInit.fst) (.var p13.fst)) fun p14 =>
             .let_ (opCmp .ugt (.var p14.fst) (.var pwords)) fun p15 =>
             .jnz (.var p15.fst) eDivRet0
             (.let_ (opMul (.var i) (.var fsBv)) fun baseBv =>
              .let_ (opMul (.var baseBv.fst) (.imm 8)) fun p16 =>
              .let_ (opAdd (.var facts) (.var p16.fst)) fun p17 =>
              .store (t := i64) (.var kind.fst) (.var p17.fst)
              (.let_ (opMul (.var baseBv.fst) (.imm 8)) fun p18 =>
               .let_ (opAdd (.var facts) (.var p18.fst)) fun p19 =>
               .let_ (opMul (.imm 1) (.imm 8)) fun p20 =>
               .let_ (opAdd (.var p19.fst) (.var p20.fst)) fun dPtr =>
               exitExpr nTerms c d offInit baseBv dPtr))))
            Blocks.nil)
          fun Jsc =>
            .let_ (opCmp .eq (.var kind.fst) (.imm 2)) fun p21 =>
            .jnz (.var p21.fst)
              (.let_ (opCmp .eq (.var d) (.imm 0)) fun p22 =>
               .jnz (.var p22.fst) eDivRet0 (.jump Jsc.fst ()))
              (.jump Jsc.fst ())))) mCur := by
  have hoff3Lt64 : off.toNat + 3 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt hoffLe hpsLt) 3) (by decide)
  have hoff3Eq : (off + 3#64).toNat = off.toNat + 3 := bv64_add_k_toNat off 3 hoff3Lt64
  refine wp_step_add_i64 (wp_jnz_ugt (fun _ => wp_ret_imm hFail) (fun hoff3Le => ?_))
  have hoff3 : off.toNat + 3 ≤ ps.length := hpwords ▸ hoff3Eq ▸ hoff3Le
  have hoff0 : off.toNat < ps.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hoff3
  have hoff1 : off.toNat + 1 < ps.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) _) hoff3
  have hoff2 : off.toNat + 2 < ps.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hoff3
  have hmCurP := sep2_1 hmCur
  refine wp_load_getD off.toNat (addr_mul8_var prob off) hoff0 hmCurP ?_
  refine wp_step_and_i64 (wp_step_lshr_i64 ?_)
  refine wp_step_add_i64 (wp_load_getD (off.toNat + 1)
    (addr_add_mul8 prob off 1#64 (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _)
      hoff3Lt64)) hoff1 hmCurP ?_)
  refine wp_step_add_i64 (wp_load_getD (off.toNat + 2)
    (addr_add_mul8 prob off 2#64 (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _)
      hoff3Lt64)) hoff2 hmCurP ?_)
  refine wp_step_add_i64 ?_
  let hw0 := ps.getD off.toNat 0#64
  let kind := hw0 &&& 255#64
  let nTerms := hw0 >>> 8#64
  let d := ps.getD (off.toNat + 2) 0#64
  refine wp_jnz_ugt (fun _ => wp_ret_imm hFail) (fun hkindLe => ?_)
  refine gc_wp_join_tup _ _ (fun _ mJ => mCur = mJ ∧ (kind.toNat = 2 → 0 < d.toNat)) ?_ ?_
  · rintro ⟨⟩ mJ ⟨rfl, hdivOk⟩
    refine wp_jnz_ugt (fun _ => wp_ret_imm hFail) (fun hntLe => ?_)
    refine wp_step_mul_i64 (wp_step_add_i64 (wp_jnz_ugt (fun _ => wp_ret_imm hFail)
      (fun hntBnd0 => ?_)))
    have h2ntLt64 : 2 * nTerms.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hntLe) (by decide)
    have h2ntEq : (2#64 * nTerms).toNat = 2 * nTerms.toNat :=
      bv64_mul_toNat 2#64 nTerms h2ntLt64
    have hsumLt64 : (off + 3#64).toNat + (2#64 * nTerms).toNat < 2 ^ 64 := by
      rw [hoff3Eq, h2ntEq]
      exact Nat.lt_trans (Nat.add_lt_add_of_lt_of_le
        (Nat.add_lt_add_right (Nat.lt_of_le_of_lt hoffLe hpsLt) 3)
        (Nat.mul_le_mul_left 2 hntLe)) (by decide)
    have hntBnd0' : (off + 3#64 + 2#64 * nTerms).toNat ≤ pwords.toNat := hntBnd0
    have hntBnd : off.toNat + 3 + 2 * nTerms.toNat ≤ ps.length := by
      rw [bv64_add_toNat _ _ hsumLt64, hoff3Eq, h2ntEq, hpwords] at hntBnd0'; exact hntBnd0'
    have hbaseEq : (i * fsBv).toNat = i.toNat * fstr :=
      hfsBv ▸ bv64_mul_toNat i fsBv (hfsBv.symm ▸ Nat.lt_of_le_of_lt
        (Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hiMf) hmfLe) hfstrLe) (by decide))
    have hbaseBnd : i.toNat * fstr + fstr ≤ fsCur.length := by
      rw [hfsLen]; exact mul_step_le hiMf
    have hfstrPos : 0 < fstr := hfstrEq.symm ▸ Nat.add_pos_left Nat.zero_lt_one _
    have hbaseLt : i.toNat * fstr < fsCur.length :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hfstrPos) hbaseBnd
    refine wp_step_mul_i64 (wp_store_off (i.toNat * fstr)
      (addr_mul8 facts (i * fsBv) _ hbaseEq) hbaseLt (sep2_2 hmCur) fun m1 hm1 => ?_)
    refine wp_mul_add (wp_mul_add ?_)
    exact hExit m1 hoff3 hoff3Eq hkindLe hdivOk hntBnd hbaseEq hbaseBnd List.length_set hm1
      (fun idx hidx => bnFact_set_kind_preserves_other fsCur nVars maxLimbs ss fstr
        i.toNat idx kind hssEq hfstrEq hidx
        (Nat.succ_mul i.toNat fstr ▸ hbaseBnd) (hwfCur idx hidx))
      (getD0_set_self fsCur _ kind hbaseLt)
  · intro Jsc hJsc
    refine wp_jnz_eq (fun _ => wp_jnz_eq (fun _ => wp_ret_imm hFail)
      (fun hdNe => hJsc () mCur ⟨rfl, fun _ => bv64_pos_of_ne0 hdNe⟩))
      (fun hkNe => hJsc () mCur ⟨rfl, fun hk2 => absurd (BitVec.eq_of_toNat_eq hk2) hkNe⟩)

/-- WP soundness proof for `lia_load_prob_bn(prob, pwords, meta, facts, tmp)`. -/
public theorem lia_load_prob_bn_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hFrom : Γ.Has "sbn_from_i64" sbnFromI64Spec)
    (hAdd : Γ.Has "sbn_add_signed" sbnAddSignedSpec) :
    ∀ xs m Q X, liaLoadProbBnSpec xs m Q X → Func.wp Γ lia_load_prob_bn_body xs m Q X := by
  rintro ⟨prob, pwords, mPtr, facts, tmp, ⟨⟩⟩ m Q X hSpec
  refine ex5 hSpec fun ps ms fs ts R hSpec =>
    and12 hSpec fun hpwords hps2 hpsLt hmagic hnvEq hnhEq hcfg
      hnhLe hfsLen htsLen hm hQ => ?_
  refine and12 hcfg fun hmsLen hmlPos hmlLe hnvLe hmfLe _ _ _ hssEq hfstrEq hcapEq _ => ?_
  let nVars := (ms.getD 0 0#64).toNat
  let nHyps := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat
  let maxLimbs := (ms.getD 5 0#64).toNat
  let ss := (ms.getD 6 0#64).toNat
  let fstr := (ms.getD 7 0#64).toNat
  let cap := (ms.getD 8 0#64).toNat
  let tstr := cap + 2
  have hfstrLe : fstr ≤ 1 + 4098 * 66 := nat_fstr_le hmlLe hnvLe hssEq hfstrEq
  have htstrB := nat_tstr_bounds hmlLe hcapEq
  obtain ⟨htmp1Eq, htmp2Eq, _, _, _⟩ := bn_tmp_ptrs5_eq tmp (ms.getD 8 0#64) cap rfl
  let tmp1Ptr := tmp + (ms.getD 8 0#64 + 2#64) * 8#64
  let tmp2Ptr := tmp + 2#64 * (ms.getD 8 0#64 + 2#64) * 8#64
  obtain ⟨t0Init, t1Init, t2Init, t3, t4, t5, ht0Len, ht1Len, ht2Len, ht3Len, ht4Len, ht5Len,
    hmTmp⟩ := bn_tmp_split6_sep htsLen (sep4_4 hm)
  let R_tmp := array64 (tmp + BitVec.ofNat 64 (8 * (3 * tstr))) t3 ⋆
    array64 (tmp + BitVec.ofNat 64 (8 * (4 * tstr))) t4 ⋆
    array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) t5 ⋆ R
  have hmInit : (array64 prob ps ⋆ array64 facts fs ⋆ array64 tmp t0Init ⋆
      array64 tmp1Ptr t1Init ⋆ array64 tmp2Ptr t2Init ⋆ (array64 mPtr ms ⋆ R_tmp)) m := by
    rw [← htmp1Eq, ← htmp2Eq] at hmTmp; exact sep_tmp_in hmTmp
  have hRejoin : ∀ fs' t0' t1' t2' m',
      t0'.length = tstr → t1'.length = tstr → t2'.length = tstr →
      (array64 prob ps ⋆ array64 facts fs' ⋆ array64 tmp t0' ⋆ array64 tmp1Ptr t1' ⋆
        array64 tmp2Ptr t2' ⋆ (array64 mPtr ms ⋆ R_tmp)) m' →
      ∃ ts', ts'.length = ts.length ∧
        (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ array64 tmp ts' ⋆ R) m' := by
    intro fs' t0' t1' t2' m' h0 h1 h2 hm'
    refine ⟨t0' ++ t1' ++ t2' ++ t3 ++ t4 ++ t5, ?_, ?_⟩
    · simp only [List.length_append]
      exact (nat_len_append6 h0 h1 h2 ht3Len ht4Len ht5Len).trans htsLen.symm
    · have hm'' := sep_tmp_out hm'
      dsimp only [tmp1Ptr, tmp2Ptr, tstr, cap] at hm''
      rw [htmp1Eq, htmp2Eq] at hm''
      exact sep4_4_back (bn_tmp_rejoin6_sep h0 h1 h2 ht3Len ht4Len ht5Len hm'')
  have hFail : ∀ fs' t0' t1' t2' m',
      fs'.length = fs.length → t0'.length = tstr → t1'.length = tstr → t2'.length = tstr →
      (array64 prob ps ⋆ array64 facts fs' ⋆ array64 tmp t0' ⋆ array64 tmp1Ptr t1' ⋆
        array64 tmp2Ptr t2' ⋆ (array64 mPtr ms ⋆ R_tmp)) m' →
      Q (0#64, ()) m' := by
    intro fs' t0' t1' t2' m' hfl h0 h1 h2 hm'
    obtain ⟨ts', hts'Len, hm'Re⟩ := hRejoin fs' t0' t1' t2' m' h0 h1 h2 hm'
    exact hQ 0#64 fs' ts' m' (Or.inl rfl) hfl hts'Len hm'Re (fun h => absurd h (by decide))
  let I_outer : BitVec 64 → BitVec 64 → Mem 64 → Prop := fun off i mCur =>
    ∃ (fsCur t0Cur t1Cur t2Cur : List (BitVec 64)) (hypsCur : List LiaHyp),
      fsCur.length = fs.length ∧
      t0Cur.length = tstr ∧ t1Cur.length = tstr ∧ t2Cur.length = tstr ∧
      (array64 prob ps ⋆ array64 facts fsCur ⋆ array64 tmp t0Cur ⋆ array64 tmp1Ptr t1Cur ⋆
        array64 tmp2Ptr t2Cur ⋆ (array64 mPtr ms ⋆ R_tmp)) mCur ∧
      i.toNat ≤ nHyps ∧ off.toNat ≤ ps.length ∧
      parseHypsW ps nVars 2 i.toNat = some (hypsCur, off.toNat) ∧
      hypsCur.length = i.toNat ∧
      (∀ idx, idx < i.toNat → bnFactSlotsWf fsCur nVars maxLimbs ss fstr idx) ∧
      ∀ (ctx : Context), (∀ h ∈ hypsCur, h.holds ctx) →
        ∀ idx, idx < i.toNat → (decodeBnFact fsCur nVars ss fstr idx).holds ctx
  dsimp only [Func.wp, lia_load_prob_bn_body]
  refine wp_bn_load_prologue hmsLen (sep4_2 hm) ?_
  refine wp_while_i64_2 (fun _ i => nHyps - i.toNat) I_outer
    (fun J hJ => hJ 2#64 0#64 m
      ⟨fs, t0Init, t1Init, t2Init, [], rfl, ht0Len, ht1Len, ht2Len, hmInit,
        Nat.zero_le _, hps2, rfl, rfl,
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩) ?_
  intro J off i mCur hIo hRec
  refine ex5 hIo fun fsCur t0Cur t1Cur t2Cur hypsCur hIo =>
    and11 hIo fun hfsCurLen ht0C ht1C ht2C hmCur hiLe hoffLe hparse hhypsLen hwfCur hholdsCur => ?_
  refine wp_ult_jnz (fun hiLt => ?_) (fun hiGe => ?_)
  · have hiMf : i.toNat < maxFacts := Nat.lt_of_lt_of_le hiLt hnhLe
    refine lia_load_prob_bn_outer_hdr hpwords hpsLt hoffLe rfl hssEq hfstrEq hfstrLe hmfLe hiMf
      (hfsCurLen.trans hfsLen) hwfCur (sep_hdr_in hmCur)
      (hFail fsCur t0Cur t1Cur t2Cur mCur hfsCurLen ht0C ht1C ht2C hmCur) ?_
    intro m1
    dsimp only
    intro hoff3 hoff3Eq hkindLe hdivOk hntBnd hbaseEq hbaseBnd hfs1Len hm1 hfs1Pres hfs1k
    let hw0 := ps.getD off.toNat 0#64
    let kind := hw0 &&& 255#64
    let nTerms := hw0 >>> 8#64
    let c := ps.getD (off.toNat + 1) 0#64
    let d := ps.getD (off.toNat + 2) 0#64
    have hkn := hw0_kind_nterms hw0
    have hkindEq := hkn.1; have hntEq := hkn.2
    refine lia_load_prob_bn_init_dc hFrom rfl hmlPos hmlLe hssEq hfstrEq hbaseEq
      (ptr_off_add2_eq facts (i * ms.getD 7 0#64) 1#64 (i.toNat * fstr) 1 hbaseEq rfl)
      hbaseBnd hfs1Len hm1 hfs1Pres hfs1k
      (fun fs' m' hlen' hm' => hFail fs' t0Cur t1Cur t2Cur m' (hlen'.trans hfsCurLen)
        ht0C ht1C ht2C (sep_hdr_back hm')) ?_
    intro fsC mC hfsCLen hmC hCPres hCk hCdWf hCdDec hCcWf hCcDec
    refine lia_load_prob_bn_zero_loop rfl rfl hmlLe hnvLe hssEq hfstrEq hbaseEq hbaseBnd
      hfsCLen hmC hCPres hCk hCdWf hCdDec hCcWf hCcDec ?_
    intro fsV mV hfsVLen hmV hVPres hVk hVwf hVdDec hVcDec hVdot
    refine lia_load_prob_bn_term_loop hCopy hFrom hAdd (R := array64 mPtr ms ⋆ R_tmp)
      rfl rfl rfl hmlPos hmlLe hnvLe hssEq hfstrEq htstrB.1 htstrB.2 ht0C ht1C ht2C hpsLt
      hoff3Eq hntBnd hbaseEq hbaseBnd hfsVLen (sep_hdr_back hmV) hVPres hVk hVwf hVdDec hVcDec
      hVdot
      (fun fs' t0' t1' t2' m' h1 h2 h3 h4 hm' => hFail fs' t0' t1' t2' m' (h1.trans hfsCurLen)
        h2 h3 h4 hm') ?_
    intro offEnd _ fsT t0T t1T t2T mT hoffEnd hfsTLen ht0T ht1T ht2T hmT hTPres hTk hTwf
      hTdDec hTcDec hTall hTdot
    refine wp_step_add_i64 ?_
    let hNew : LiaHyp :=
      ⟨hw0.toNat % 256, d.toNat, c.toInt, parseTermsW ps (off.toNat + 3) (hw0.toNat / 256)⟩
    have hkindLe' : hw0.toNat % 256 ≤ 2 := hkindEq ▸ hkindLe
    have hoffEnd' : offEnd.toNat = off.toNat + 3 + 2 * (hw0.toNat / 256) := by
      rw [← hntEq]; exact hoffEnd
    have h1parse : parseHypsW ps nVars off.toNat 1 = some ([hNew], offEnd.toNat) := by
      have h := parseHypsW_one ps nVars off.toNat hoff3 hkindLe'
        (fun hk2 => hdivOk (hkindEq.trans hk2)) (hntEq ▸ hntBnd) (hntEq ▸ hTall)
      rwa [← hoffEnd'] at h
    have hiSucc : (i + 1#64).toNat = i.toNat + 1 :=
      bv64_add1_toNat i (Nat.lt_of_le_of_lt (Nat.le_trans hiMf hmfLe) (by decide))
    have hparseNext : parseHypsW ps nVars 2 (i + 1#64).toNat =
        some (hypsCur ++ [hNew], offEnd.toNat) :=
      hiSucc.symm ▸ parseHypsW_append ps nVars i.toNat 1 2 off.toNat offEnd.toNat
        hypsCur [hNew] hparse h1parse
    refine hRec offEnd (i + 1#64) mT (hiSucc.symm ▸ nat_sub_succ_lt hiLt)
      ⟨fsT, t0T, t1T, t2T, hypsCur ++ [hNew], hfsTLen.trans hfsCurLen, ht0T, ht1T, ht2T, hmT,
        hiSucc.symm ▸ hiLt, hoffEnd.symm ▸ hntBnd, hparseNext,
        by simp only [List.length_append, List.length_singleton, hhypsLen, hiSucc], ?_, ?_⟩
    · intro idx hidx; rw [hiSucc] at hidx
      by_cases hlt : idx < i.toNat
      · exact (hTPres idx hlt).1
      · exact eq_of_lt_succ_not_lt hidx hlt ▸ hTwf
    · intro ctx hAll idx hidx; rw [hiSucc] at hidx
      by_cases hlt : idx < i.toNat
      · rw [(hTPres idx hlt).2]
        exact hholdsCur ctx (fun h hh => hAll h (List.mem_append_left _ hh)) idx hlt
      · rw [eq_of_lt_succ_not_lt hidx hlt]
        exact fact_holds_of_hyp ctx (decodeBnFact fsT nVars ss fstr i.toNat) hNew
          (by dsimp only [decodeBnFact, hNew]; rw [hTk, hkindEq])
          hkindLe' (fun hk2 => hdivOk (hkindEq.trans hk2))
          hTdDec hTcDec
          (show _ = evalTermsList ctx 0 (parseTermsW ps (off.toNat + 3) (hw0.toNat / 256)) from
            hntEq ▸ (hTdot ctx :
              _ = evalTermsList ctx 0 (parseTermsW ps (off.toNat + 3) nTerms.toNat)))
          (hAll hNew (List.mem_append_right _ (List.mem_singleton_self _)))
  · have hiEq : i.toNat = nHyps := Nat.le_antisymm hiLe hiGe
    obtain ⟨tsEnd, htsEndLen, hmEnd⟩ :=
      hRejoin fsCur t0Cur t1Cur t2Cur mCur ht0C ht1C ht2C hmCur
    refine wp_ret_imm (hQ 1#64 fsCur tsEnd mCur (Or.inr rfl) hfsCurLen htsEndLen hmEnd fun _ => ?_)
    exact ⟨hypsCur, parseProbW_of_hyps ps nVars nHyps hypsCur off.toNat hps2 hmagic hnvEq hnhEq
      (hiEq ▸ hparse), hhypsLen.trans hiEq,
      fun idx hidx => hwfCur idx (hiEq.symm ▸ hidx),
      fun ctx hall idx hidx => hholdsCur ctx hall idx (hiEq.symm ▸ hidx)⟩

end LeanQbe.T.Examples.GrindCheckers.Cutsat
