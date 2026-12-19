/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# Mode 1 Top-Level WP Proofs: `lia_check_bn` & `lia_check_bytes` (`ProofsBnCheck`)

Complete FrameCalc WP soundness proofs (`<= std3`, zero `sorry`, `set_option framecalc.check true`)
for:
- `lia_check_bn(prob, pwords, cert, cwords, work, wwords)` (`liaCheckWordsSpec`)
- `lia_check_bytes(prob, plen, cert, clen, work, wlen)` (`liaCheckBytesSpec`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

/-! ## 1. Arithmetic, List, & Separation-Logic Helpers -/

private theorem bv64_eq01_of_ne2 {r : BitVec 64}
    (h : r = 0#64 ∨ r = 1#64 ∨ r = 2#64) (hne : r ≠ 2#64) : r = 0#64 ∨ r = 1#64 := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd rfl hne

private theorem bv_add_bd (a b : BitVec 64) {ua ub : Nat}
    (ha : a.toNat ≤ ua) (hb : b.toNat ≤ ub) (h : ua + ub < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat ∧ (a + b).toNat ≤ ua + ub :=
  let hs := Nat.add_le_add ha hb
  let he := bv64_add_toNat a b (Nat.lt_of_le_of_lt hs h)
  ⟨he, he ▸ hs⟩

private theorem bv_mul_bd (a b : BitVec 64) {ua ub : Nat}
    (ha : a.toNat ≤ ua) (hb : b.toNat ≤ ub) (h : ua * ub < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat ∧ (a * b).toNat ≤ ua * ub :=
  let hs := Nat.mul_le_mul ha hb
  let he := bv64_mul_toNat a b (Nat.lt_of_le_of_lt hs h)
  ⟨he, he ▸ hs⟩

private theorem eq_mul_div8 {n : Nat} (h : n % 8 = 0) : n = 8 * (n / 8) := by
  have h1 := Nat.div_add_mod n 8
  rw [h, Nat.add_zero] at h1
  exact h1.symm

private theorem mul8_le_pow64_of_div8 {k n : Nat} (hk : k = n / 8) (hn : n < 2 ^ 60) :
    8 * k ≤ 2 ^ 64 :=
  Nat.le_trans (hk ▸ Nat.mul_div_le n 8) (Nat.le_of_lt (Nat.lt_trans hn (by decide)))

private theorem div8_lt_pow58 {k n : Nat} (hk : k = n / 8) (hn : n < 2 ^ 60) : k < 2 ^ 58 :=
  hk ▸ Nat.div_lt_of_lt_mul (Nat.lt_trans hn (by decide))

private theorem join6_len {α : Type} {ms fs bs as ts ws : List α} {k1 k2 k3 k4 k5 : Nat}
    (h1 : ms.length = k1) (h2 : fs.length = k2) (h3 : bs.length = k3)
    (h4 : as.length = k4) (h5 : ts.length = k5)
    (htot : k1 + k2 + k3 + k4 + k5 ≤ ws.length) :
    (ms ++ fs ++ bs ++ as ++ ts ++ ws.drop (k1 + k2 + k3 + k4 + k5)).length = ws.length := by
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    List.length_append, List.length_drop, h1, h2, h3, h4, h5, Nat.add_sub_of_le htot]

private theorem bn_layout_bounds (nv mf md ml : BitVec 64)
    (hmlLe : ml.toNat ≤ 64) (hnvLe : nv.toNat ≤ 4096)
    (hmfLe : mf.toNat ≤ 4096) (hmdLe : md.toNat ≤ 256) :
    let ss := ml + 2#64
    let fstr := 1#64 + (nv + 2#64) * ss
    let cap := 2#64 * ml + 2#64
    let astr := 2#64 * (cap + 1#64)
    let fw := mf * fstr
    let bw := md * (fstr + 1#64)
    let aw := (nv + 1#64) * astr
    let tw := 6#64 * (cap + 2#64)
    let tot := 16#64 + fw + bw + aw + tw
    ss.toNat = ml.toNat + 2 ∧
    fstr.toNat = 1 + (nv.toNat + 2) * ss.toNat ∧
    cap.toNat = 2 * ml.toNat + 2 ∧
    astr.toNat = 2 * (cap.toNat + 1) ∧
    fw.toNat = mf.toNat * fstr.toNat ∧
    bw.toNat = md.toNat * (fstr.toNat + 1) ∧
    aw.toNat = (nv.toNat + 1) * astr.toNat ∧
    tw.toNat = 6 * (cap.toNat + 2) ∧
    tot.toNat = 16 + mf.toNat * fstr.toNat + md.toNat * (fstr.toNat + 1) +
      (nv.toNat + 1) * astr.toNat + 6 * (cap.toNat + 2) ∧
    mf.toNat * fstr.toNat < 2 ^ 58 ∧
    16 + mf.toNat * fstr.toNat < 2 ^ 58 ∧
    md.toNat * (fstr.toNat + 1) < 2 ^ 58 ∧
    16 + mf.toNat * fstr.toNat + md.toNat * (fstr.toNat + 1) < 2 ^ 58 ∧
    (nv.toNat + 1) * astr.toNat < 2 ^ 58 := by
  intro ss fstr cap astr fw bw aw tw tot
  have ⟨hss, hssLe⟩ := bv_add_bd ml 2#64 hmlLe (Nat.le_refl 2) (by decide)
  have ⟨hnv2, hnv2Le⟩ := bv_add_bd nv 2#64 hnvLe (Nat.le_refl 2) (by decide)
  have ⟨hmul0, hmulLe⟩ := bv_mul_bd (nv + 2#64) ss hnv2Le hssLe (by decide)
  have ⟨hfstr0, hfstrLe⟩ := bv_add_bd 1#64 ((nv + 2#64) * ss) (Nat.le_refl 1) hmulLe (by decide)
  have ⟨h2ml, h2mlLe⟩ := bv_mul_bd 2#64 ml (Nat.le_refl 2) hmlLe (by decide)
  have ⟨hcap0, hcapLe⟩ := bv_add_bd (2#64 * ml) 2#64 h2mlLe (Nat.le_refl 2) (by decide)
  have ⟨hc1, hc1Le⟩ := bv_add_bd cap 1#64 hcapLe (Nat.le_refl 1) (by decide)
  have ⟨hastr0, hastrLe⟩ := bv_mul_bd 2#64 (cap + 1#64) (Nat.le_refl 2) hc1Le (by decide)
  have ⟨hfw, hfwLe⟩ := bv_mul_bd mf fstr hmfLe hfstrLe (by decide)
  have ⟨hf1, hf1Le⟩ := bv_add_bd fstr 1#64 hfstrLe (Nat.le_refl 1) (by decide)
  have ⟨hbw0, hbwLe⟩ := bv_mul_bd md (fstr + 1#64) hmdLe hf1Le (by decide)
  have ⟨hn1, hn1Le⟩ := bv_add_bd nv 1#64 hnvLe (Nat.le_refl 1) (by decide)
  have ⟨haw0, hawLe⟩ := bv_mul_bd (nv + 1#64) astr hn1Le hastrLe (by decide)
  have ⟨hc2, hc2Le⟩ := bv_add_bd cap 2#64 hcapLe (Nat.le_refl 2) (by decide)
  have ⟨htw0, htwLe⟩ := bv_mul_bd 6#64 (cap + 2#64) (Nat.le_refl 6) hc2Le (by decide)
  have ⟨hs1, hs1Le⟩ := bv_add_bd 16#64 fw (Nat.le_refl 16) hfwLe (by decide)
  have ⟨hs2, hs2Le⟩ := bv_add_bd (16#64 + fw) bw hs1Le hbwLe (by decide)
  have ⟨hs3, hs3Le⟩ := bv_add_bd (16#64 + fw + bw) aw hs2Le hawLe (by decide)
  have ⟨hs4, _⟩ := bv_add_bd (16#64 + fw + bw + aw) tw hs3Le htwLe (by decide)
  have hbw : bw.toNat = md.toNat * (fstr.toNat + 1) := by rw [hbw0, hf1]; rfl
  have haw : aw.toNat = (nv.toNat + 1) * astr.toNat := by rw [haw0, hn1]; rfl
  have htw : tw.toNat = 6 * (cap.toNat + 2) := by rw [htw0, hc2]; rfl
  exact ⟨hss, by rw [hfstr0, hmul0, hnv2]; rfl, by rw [hcap0, h2ml]; rfl,
    by rw [hastr0, hc1]; rfl, hfw, hbw, haw, htw,
    by rw [hs4, hs3, hs2, hs1, hfw, hbw, haw, htw]; rfl,
    Nat.lt_of_le_of_lt (hfw ▸ hfwLe) (by decide),
    Nat.lt_of_le_of_lt (hfw ▸ hs1 ▸ hs1Le) (by decide),
    Nat.lt_of_le_of_lt (hbw ▸ hbwLe) (by decide),
    Nat.lt_of_le_of_lt (hbw ▸ hfw ▸ hs1 ▸ hs2 ▸ hs2Le) (by decide),
    Nat.lt_of_le_of_lt (haw ▸ hawLe) (by decide)⟩

private theorem sep6_1 {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R)) m := by fperm h

private theorem sep6_2 {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R)) m := by fperm h

private theorem sep6_2_back {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m := by fperm h

private theorem sep6_acc {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m) : (A ⋆ B ⋆ C ⋆ E ⋆ F ⋆ (D ⋆ R)) m := by fperm h

private theorem sep6_acc_back {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ E ⋆ F ⋆ (D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m := by fperm h

private theorem sep6_ceil {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m) : (A ⋆ B ⋆ C ⋆ F ⋆ (D ⋆ E ⋆ R)) m := by fperm h

private theorem sep6_ceil_back {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ F ⋆ (D ⋆ E ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m := by fperm h

private theorem sep6_branch {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m) : (A ⋆ B ⋆ C ⋆ D ⋆ F ⋆ (E ⋆ R)) m := by fperm h

private theorem sep6_branch_back {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ F ⋆ (E ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m := by fperm h

private theorem sep7_load {A B C D E F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ R) m) : (A ⋆ C ⋆ D ⋆ G ⋆ (B ⋆ E ⋆ F ⋆ R)) m := by fperm h

private theorem sep7_load_back {A B C D E F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ C ⋆ D ⋆ G ⋆ (B ⋆ E ⋆ F ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ R) m := by fperm h

private theorem sep7_drop1 {A B C D E F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ R) m) : (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ (A ⋆ R)) m := by fperm h

private theorem sep7_drop1_back {A B C D E F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ (A ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ R) m := by fperm h

private theorem sep_split6_work {P C M F B A T Tail R : Mem 64 → Prop} {m : Mem 64}
    (h : ((M ⋆ F ⋆ B ⋆ A ⋆ T ⋆ Tail) ⋆ (P ⋆ C ⋆ R)) m) :
    (M ⋆ (P ⋆ C ⋆ F ⋆ B ⋆ A ⋆ T ⋆ Tail ⋆ R)) m := by fperm h

private theorem sep_after_meta {P C M F B A T Tail R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ (P ⋆ C ⋆ F ⋆ B ⋆ A ⋆ T ⋆ Tail ⋆ R)) m) :
    (P ⋆ C ⋆ M ⋆ F ⋆ B ⋆ A ⋆ T ⋆ (Tail ⋆ R)) m := by fperm h

private theorem sep_join6_in {P C M F B A T Tail R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ M ⋆ F ⋆ B ⋆ A ⋆ T ⋆ (Tail ⋆ R)) m) :
    ((M ⋆ F ⋆ B ⋆ A ⋆ T ⋆ Tail) ⋆ (P ⋆ C ⋆ R)) m := by fperm h

private theorem wp_store16 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : Val i64} {v : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < 16) (hl : xs.length = 16) (hm : (array64 base xs ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m', (xs.set i v.val).length = 16 → (array64 base (xs.set i v.val) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm (BitVec.ofNat 64 i)) (Arg.imm 8#64)) fun p1 =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var p1.fst)) fun p2 =>
       Expr.store v (Arg.var p2.fst) k) m := by
  refine wp_step_mul_i64 (wp_step_add_i64 (wp_store_array64 (i := i) ?_ (hl.symm ▸ hi) hm ?_))
  · dsimp only [Arg.val]; exact addr_mul8_imm base i
  · exact fun m' hm' => hk m' (len_set hl) hm'

private noncomputable def eStore16 (work : BitVec 64) (i : Nat) (v : Arg Val i64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (op2 (.mul i64) (Arg.imm (BitVec.ofNat 64 i)) (Arg.imm 8#64)) fun p1 =>
  Expr.let_ (op2 (.add i64) (Arg.var work) (Arg.var p1.fst)) fun p2 =>
  Expr.store v (Arg.var p2.fst) k

private theorem lia_check_bn_init_meta {Γ : Env} {Q : Post [i64]} {X : XPost}
    {work v0 v1 v2 v4 v5 v6 v7 v8 v9 : BitVec 64}
    {ms0 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont [i64]}
    (hms0 : ms0.length = 16) (hm : (array64 work ms0 ⋆ R) m)
    (hk : ∀ m',
      (v0 :: v1 :: v2 :: 0#64 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 ::
        4#64 :: 0#64 :: ms0.drop 12).length = 16 →
      (array64 work (v0 :: v1 :: v2 :: 0#64 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 ::
        4#64 :: 0#64 :: ms0.drop 12) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (eStore16 work 0 (.var v0) (eStore16 work 1 (.var v1) (eStore16 work 2 (.var v2)
      (eStore16 work 3 (.imm 0) (eStore16 work 4 (.var v4) (eStore16 work 5 (.var v5)
      (eStore16 work 6 (.var v6) (eStore16 work 7 (.var v7) (eStore16 work 8 (.var v8)
      (eStore16 work 9 (.var v9) (eStore16 work 10 (.imm 4) (eStore16 work 11 (.imm 0)
        k)))))))))))) m := by
  dsimp only [eStore16]
  refine wp_store16 0 (by decide) hms0 hm fun _ h1 hm1 =>
    wp_store16 1 (by decide) h1 hm1 fun _ h2 hm2 =>
    wp_store16 2 (by decide) h2 hm2 fun _ h3 hm3 =>
    wp_store16 3 (by decide) h3 hm3 fun _ h4 hm4 =>
    wp_store16 4 (by decide) h4 hm4 fun _ h5 hm5 =>
    wp_store16 5 (by decide) h5 hm5 fun _ h6 hm6 =>
    wp_store16 6 (by decide) h6 hm6 fun _ h7 hm7 =>
    wp_store16 7 (by decide) h7 hm7 fun _ h8 hm8 =>
    wp_store16 8 (by decide) h8 hm8 fun _ h9 hm9 =>
    wp_store16 9 (by decide) h9 hm9 fun _ h10 hm10 =>
    wp_store16 10 (by decide) h10 hm10 fun _ h11 hm11 =>
    wp_store16 11 (by decide) h11 hm11 fun m12 h12 hm12 => ?_
  dsimp only [Arg.val] at h12 hm12
  rw [list_set12_eq ms0 v0 v1 v2 0 v4 v5 v6 v7 v8 v9 4 0 hms0] at h12 hm12
  exact hk m12 h12 hm12

private theorem wp_join_fwd {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {J : Cont [i64]} {P : Tup Val [i64] → Mem 64 → Prop}
    {entry : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (hJ : ∀ p m', P p m' → J p m')
    (he : ∀ J' : Tup Cont [[i64]], (∀ p m', P p m' → J'.fst p m') → wp Γ Q X (entry J') m) :
    wp Γ Q X (Expr.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun p => Expr.jump J (Arg.var p.fst, ())) Blocks.nil) entry) m :=
  gc_wp_join_tup _ entry P (fun p m' hp => by rw [wp_jump]; exact hJ p m' hp) he

/-! ## 2. Mode 1 Configuration Predicates & Step-Dispatch Helpers -/

private def BnCfgMatches (nv mf md ml ss fstr cap astr : BitVec 64)
    (ms : List (BitVec 64)) : Prop :=
  ms.length = 16 ∧
  ms.getD 0 0#64 = nv ∧ ms.getD 2 0#64 = mf ∧ ms.getD 4 0#64 = md ∧
  ms.getD 5 0#64 = ml ∧ ms.getD 6 0#64 = ss ∧ ms.getD 7 0#64 = fstr ∧
  ms.getD 8 0#64 = cap ∧ ms.getD 9 0#64 = astr

private theorem bnCfgMatches_of_same {nv mf md ml ss fstr cap astr : BitVec 64}
    {ms ms' : List (BitVec 64)}
    (hm : BnCfgMatches nv mf md ml ss fstr cap astr ms) (hs : BnMetaSameCfg ms ms') :
    BnCfgMatches nv mf md ml ss fstr cap astr ms' :=
  ⟨hs.1, hs.2.1.trans hm.2.1, hs.2.2.1.trans hm.2.2.1, hs.2.2.2.1.trans hm.2.2.2.1,
    hs.2.2.2.2.1.trans hm.2.2.2.2.1, hs.2.2.2.2.2.1.trans hm.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.1.trans hm.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1.trans hm.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.trans hm.2.2.2.2.2.2.2.2⟩

private def BnCfgValid (nv mf md ml ss fstr cap astr : BitVec 64) : Prop :=
  1 ≤ ml.toNat ∧ ml.toNat ≤ 64 ∧ nv.toNat ≤ 4096 ∧ mf.toNat ≤ 4096 ∧
  md.toNat ≤ 256 ∧ 1 ≤ mf.toNat ∧ 1 ≤ md.toNat ∧
  ss.toNat = ml.toNat + 2 ∧ fstr.toNat = 1 + (nv.toNat + 2) * ss.toNat ∧
  cap.toNat = 2 * ml.toNat + 2 ∧ astr.toNat = 2 * (cap.toNat + 1)

private theorem bnCfg_toMetaCfg {nv mf md ml ss fstr cap astr : BitVec 64}
    {ms : List (BitVec 64)}
    (hv : BnCfgValid nv mf md ml ss fstr cap astr)
    (hm : BnCfgMatches nv mf md ml ss fstr cap astr ms) : BnMetaCfg ms := by
  rcases hm with ⟨hl, h0, h2, h4, h5, h6, h7, h8, h9⟩
  dsimp only [BnMetaCfg]
  rw [h0, h2, h4, h5, h6, h7, h8, h9]
  exact ⟨hl, hv⟩

/-- State bundle passed across one iteration of `lia_check_bn`'s replay loop. -/
private def BnStepPost (cert work factsP bstackP accP tmpP : BitVec 64)
    (nv mf md ml ss fstr cap astr : BitVec 64)
    (cs : List (BitVec 64)) (R : Mem 64 → Prop) (offPrev : Nat)
    (hyps : List LiaHyp) : BitVec 64 × PUnit → Mem 64 → Prop :=
  fun ⟨st, ()⟩ m' =>
    ∃ ms' fs' bs' as' ts',
      (st = 0#64 ∨ st = 1#64) ∧
      ms'.length = 16 ∧ fs'.length = mf.toNat * fstr.toNat ∧
      bs'.length = md.toNat * (fstr.toNat + 1) ∧
      as'.length = (nv.toNat + 1) * astr.toNat ∧ ts'.length = 6 * (cap.toNat + 2) ∧
      (array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bs' ⋆ array64 accP as' ⋆ array64 tmpP ts' ⋆ R) m' ∧
      (st = 1#64 →
        BnCfgMatches nv mf md ml ss fstr cap astr ms' ∧
        (ms'.getD 1 0#64).toNat ≤ mf.toNat ∧
        (ms'.getD 3 0#64).toNat ≤ md.toNat ∧
        offPrev + 1 ≤ (ms'.getD 10 0#64).toNat ∧
        (ms'.getD 10 0#64).toNat ≤ cs.length ∧
        (∀ i, i < (ms'.getD 1 0#64).toNat →
          bnFactSlotsWf fs' nv.toNat ml.toNat ss.toNat fstr.toNat i) ∧
        (∀ j, j < (ms'.getD 3 0#64).toNat →
          bnFrameSlotsWf bs' nv.toNat ml.toNat ss.toNat fstr.toNat j) ∧
        BnBStackBounds bs' fstr.toNat (ms'.getD 1 0#64).toNat (ms'.getD 3 0#64).toNat ∧
        ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → BnSemInv ctx ms' fs' bs')

private theorem bnStepPost_append
    {cert work factsP bstackP accP tmpP nv mf md ml ss fstr cap astr ret : BitVec 64}
    {cs mp1 ms' fsW fs' bsW as' ts' : List (BitVec 64)} {R : Mem 64 → Prop} {m' : Mem 64}
    {offPrev : Nat} {hyps : List LiaHyp}
    (hmat : BnCfgMatches nv mf md ml ss fstr cap astr mp1)
    (hsp : (mp1.getD 3 0#64).toNat ≤ md.toNat)
    (hoff : (mp1.getD 10 0#64).toNat = offPrev + 1)
    (hBwf : ∀ j, j < (mp1.getD 3 0#64).toNat →
      bnFrameSlotsWf bsW nv.toNat ml.toNat ss.toNat fstr.toNat j)
    (hBs : BnBStackBounds bsW fstr.toNat (mp1.getD 1 0#64).toNat (mp1.getD 3 0#64).toNat)
    (hInv : ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → BnSemInv ctx mp1 fsW bsW)
    (hret : ret = 0#64 ∨ ret = 1#64)
    (hml' : ms'.length = 16) (hfl' : fs'.length = mf.toNat * fstr.toNat)
    (hbl : bsW.length = md.toNat * (fstr.toNat + 1))
    (hal' : as'.length = (nv.toNat + 1) * astr.toNat) (htl' : ts'.length = 6 * (cap.toNat + 2))
    (hm' : (array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
      array64 bstackP bsW ⋆ array64 accP as' ⋆ array64 tmpP ts' ⋆ R) m')
    (hok : ret = 1#64 →
      BnMetaSameCfg mp1 ms' ∧ ms'.getD 3 0#64 = mp1.getD 3 0#64 ∧
      (ms'.getD 1 0#64).toNat = (mp1.getD 1 0#64).toNat + 1 ∧
      (mp1.getD 1 0#64).toNat + 1 ≤ (mp1.getD 2 0#64).toNat ∧
      (mp1.getD 10 0#64).toNat ≤ (ms'.getD 10 0#64).toNat ∧
      (ms'.getD 10 0#64).toNat ≤ cs.length ∧
      (∀ i, i < (mp1.getD 1 0#64).toNat →
        decodeBnFact fs' (mp1.getD 0 0#64).toNat (mp1.getD 6 0#64).toNat
          (mp1.getD 7 0#64).toNat i =
        decodeBnFact fsW (mp1.getD 0 0#64).toNat (mp1.getD 6 0#64).toNat
          (mp1.getD 7 0#64).toNat i) ∧
      (∀ i, i < (mp1.getD 1 0#64).toNat + 1 →
        bnFactSlotsWf fs' (mp1.getD 0 0#64).toNat (mp1.getD 5 0#64).toNat
          (mp1.getD 6 0#64).toNat (mp1.getD 7 0#64).toNat i) ∧
      ∀ (ctx : Context),
        (∀ i, i < (mp1.getD 1 0#64).toNat →
          (decodeBnFact fsW (mp1.getD 0 0#64).toNat (mp1.getD 6 0#64).toNat
            (mp1.getD 7 0#64).toNat i).holds ctx) →
        (decodeBnFact fs' (mp1.getD 0 0#64).toNat (mp1.getD 6 0#64).toNat
          (mp1.getD 7 0#64).toNat (mp1.getD 1 0#64).toNat).holds ctx) :
    BnStepPost cert work factsP bstackP accP tmpP nv mf md ml ss fstr cap astr cs R offPrev hyps
      (ret, ()) m' := by
  refine ⟨ms', fs', bsW, as', ts', hret, hml', hfl', hbl, hal', htl', hm', fun hr1 => ?_⟩
  rcases hmat with ⟨hml, hm0, hm2, hm4, hm5, hm6, hm7, hm8, hm9⟩
  have ⟨hsame', hsp', hnf', hmax', hoff1, hoff2, hpre', hfwf', hsnd'⟩ := hok hr1
  refine ⟨bnCfgMatches_of_same ⟨hml, hm0, hm2, hm4, hm5, hm6, hm7, hm8, hm9⟩ hsame',
    hnf'.symm ▸ hm2 ▸ hmax', hsp'.symm ▸ hsp, hoff ▸ hoff1, hoff2,
    fun i hi => by have h1 := hfwf' i (hnf' ▸ hi); rwa [hm0, hm5, hm6, hm7] at h1,
    fun j hj => hBwf j (hsp' ▸ hj),
    ⟨fun j hj => hnf'.symm ▸ Nat.lt_succ_of_lt (hBs.1 j (hsp' ▸ hj)),
      fun j k hjk hk => hBs.2 j k hjk (hsp' ▸ hk)⟩,
    fun ctx hh => BnSemInv_append_fact ctx mp1 ms' fsW fs' bsW hsame' hsp' hnf' hmax'
      hpre' hfwf' (hsnd' ctx) (hInv ctx hh)⟩

private theorem lia_check_bn_acc_call {Γ : Env} {Q : Post [i64]} {X : XPost}
    {fn : String} (hFn : Γ.Has fn liaStepBnAccSpec)
    {cert cwords work factsP bstackP accP tmpP nv mf md ml ss fstr cap astr : BitVec 64}
    {cs mp1 fsW bsW asW tsW : List (BitVec 64)} {R : Mem 64 → Prop}
    {m1 : Mem 64} {offPrev : Nat} {hyps : List LiaHyp} {J : Cont [i64]}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hval : BnCfgValid nv mf md ml ss fstr cap astr)
    (hmat : BnCfgMatches nv mf md ml ss fstr cap astr mp1)
    (hfl : fsW.length = mf.toNat * fstr.toNat) (hbl : bsW.length = md.toNat * (fstr.toNat + 1))
    (hal : asW.length = (nv.toNat + 1) * astr.toNat) (htl : tsW.length = 6 * (cap.toNat + 2))
    (hnf : (mp1.getD 1 0#64).toNat ≤ mf.toNat) (hsp : (mp1.getD 3 0#64).toNat ≤ md.toNat)
    (hoff : (mp1.getD 10 0#64).toNat = offPrev + 1) (hoffLe : offPrev + 1 ≤ cs.length)
    (hFwf : ∀ i, i < (mp1.getD 1 0#64).toNat →
      bnFactSlotsWf fsW nv.toNat ml.toNat ss.toNat fstr.toNat i)
    (hBwf : ∀ j, j < (mp1.getD 3 0#64).toNat →
      bnFrameSlotsWf bsW nv.toNat ml.toNat ss.toNat fstr.toNat j)
    (hBs : BnBStackBounds bsW fstr.toNat (mp1.getD 1 0#64).toNat (mp1.getD 3 0#64).toNat)
    (hInv : ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → BnSemInv ctx mp1 fsW bsW)
    (hm1 : (array64 cert cs ⋆ array64 work mp1 ⋆ array64 factsP fsW ⋆
      array64 bstackP bsW ⋆ array64 accP asW ⋆ array64 tmpP tsW ⋆ R) m1)
    (hJ : ∀ p m', BnStepPost cert work factsP bstackP accP tmpP nv mf md ml ss fstr cap astr
      cs R offPrev hyps p m' → J p m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) fn
        (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP, Arg.var accP,
          Arg.var tmpP, ())
        fun r => Expr.jump J (Arg.var r.fst, ())) m1 := by
  have hmCfg := bnCfg_toMetaCfg hval hmat
  rcases hmat with ⟨hml, hm0, hm2, hm4, hm5, hm6, hm7, hm8, hm9⟩
  have hmat' : BnCfgMatches nv mf md ml ss fstr cap astr mp1 :=
    ⟨hml, hm0, hm2, hm4, hm5, hm6, hm7, hm8, hm9⟩
  refine call_step hFn ?_
  dsimp only [liaStepBnAccSpec, vals, Tup.map, Arg.val]
  refine ⟨cs, mp1, fsW, asW, tsW, array64 bstackP bsW ⋆ R,
    hcw, hcsLt, hmCfg, hm2.symm ▸ hnf, hoff.symm ▸ hoffLe,
    hm2.symm ▸ hm7.symm ▸ hfl, hm0.symm ▸ hm9.symm ▸ hal, hm8.symm ▸ htl,
    fun i hi => by rw [hm0, hm5, hm6, hm7]; exact hFwf i hi, sep6_acc hm1, ?_⟩
  intro ret ms' fs' as' ts' m' hret hml' hfl' hal' htl' hm' hok
  rw [wp_jump]
  exact hJ (ret, ()) m' (bnStepPost_append hmat' hsp hoff hBwf hBs hInv hret hml'
    (hfl'.trans hfl) hbl (hal'.trans hal) (htl'.trans htl) (sep6_acc_back hm') hok)

private noncomputable def eBnDispatchBody
    (cert cwords work factsP bstackP accP tmpP op : BitVec 64) (Jst : Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var op) (Arg.imm 1)) fun p1 =>
  Expr.jnz (Arg.var p1.fst)
    (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lia_farkas_bn"
      (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP, Arg.var accP,
        Arg.var tmpP, ())
      fun r => Expr.jump Jst (Arg.var r.fst, ()))
    (Expr.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun p => Expr.jump Jst (Arg.var p.fst, ())) Blocks.nil)
      fun J2 =>
        Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var op) (Arg.imm 2)) fun p2 =>
        Expr.jnz (Arg.var p2.fst)
          (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "lia_ceildiv_bn"
            (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP, Arg.var tmpP, ())
            fun r => Expr.jump J2.fst (Arg.var r.fst, ()))
          (Expr.group (sig := [[i64]])
            (fun _ => Blocks.cons (fun p => Expr.jump J2.fst (Arg.var p.fst, ())) Blocks.nil)
            fun J3 =>
              Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var op) (Arg.imm 3)) fun p3 =>
              Expr.jnz (Arg.var p3.fst)
                (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lia_dvdcomb_bn"
                  (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP, Arg.var accP,
                    Arg.var tmpP, ())
                  fun r => Expr.jump J3.fst (Arg.var r.fst, ()))
                (Expr.group (sig := [[i64]])
                  (fun _ => Blocks.cons (fun p => Expr.jump J3.fst (Arg.var p.fst, ())) Blocks.nil)
                  fun J4 =>
                    Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var op) (Arg.imm 4)) fun p4 =>
                    Expr.jnz (Arg.var p4.fst)
                      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                        "lia_dvdtight_bn"
                        (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP, Arg.var accP,
                          Arg.var tmpP, ())
                        fun r => Expr.jump J4.fst (Arg.var r.fst, ()))
                      (Expr.group (sig := [[i64]])
                        (fun _ => Blocks.cons (fun p => Expr.jump J4.fst (Arg.var p.fst, ()))
                          Blocks.nil)
                        fun J5 =>
                          Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var op) (Arg.imm 5))
                            fun p5 =>
                          Expr.jnz (Arg.var p5.fst)
                            (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                              "lia_branch_bn"
                              (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP,
                                Arg.var bstackP, Arg.var tmpP, ())
                              fun r => Expr.jump J5.fst (Arg.var r.fst, ()))
                            (Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var op) (Arg.imm 6))
                              fun p6 =>
                            Expr.jnz (Arg.var p6.fst)
                              (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                                "lia_unsat_bn"
                                (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP,
                                  Arg.var bstackP, Arg.var tmpP, ())
                                fun r =>
                                  Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var r.fst)
                                    (Arg.imm 2)) fun p2' =>
                                  Expr.jnz (Arg.var p2'.fst)
                                    (Expr.ret (Arg.imm (t := i64) 1, ()))
                                    (Expr.jump J5.fst (Arg.var r.fst, ())))
                              (Expr.ret (Arg.imm (t := i64) 0, ())))))))

private theorem lia_check_bn_dispatch {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFarkas : Γ.Has "lia_farkas_bn" liaStepBnAccSpec)
    (hCeil : Γ.Has "lia_ceildiv_bn" liaCeilDivBnSpec)
    (hDvdComb : Γ.Has "lia_dvdcomb_bn" liaStepBnAccSpec)
    (hDvdTight : Γ.Has "lia_dvdtight_bn" liaStepBnAccSpec)
    (hBranch : Γ.Has "lia_branch_bn" liaBranchBnSpec)
    (hUnsat : Γ.Has "lia_unsat_bn" liaUnsatBnSpec)
    {cert cwords work factsP bstackP accP tmpP op nv mf md ml ss fstr cap astr : BitVec 64}
    {cs mp1 fsW bsW asW tsW : List (BitVec 64)} {R : Mem 64 → Prop}
    {m1 : Mem 64} {offPrev : Nat} {hyps : List LiaHyp} {Jst : Cont [i64]}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hval : BnCfgValid nv mf md ml ss fstr cap astr)
    (hmat : BnCfgMatches nv mf md ml ss fstr cap astr mp1)
    (hfl : fsW.length = mf.toNat * fstr.toNat) (hbl : bsW.length = md.toNat * (fstr.toNat + 1))
    (hal : asW.length = (nv.toNat + 1) * astr.toNat) (htl : tsW.length = 6 * (cap.toNat + 2))
    (hnf : (mp1.getD 1 0#64).toNat ≤ mf.toNat) (hsp : (mp1.getD 3 0#64).toNat ≤ md.toNat)
    (hoff : (mp1.getD 10 0#64).toNat = offPrev + 1) (hoffLe : offPrev + 1 ≤ cs.length)
    (hFwf : ∀ i, i < (mp1.getD 1 0#64).toNat →
      bnFactSlotsWf fsW nv.toNat ml.toNat ss.toNat fstr.toNat i)
    (hBwf : ∀ j, j < (mp1.getD 3 0#64).toNat →
      bnFrameSlotsWf bsW nv.toNat ml.toNat ss.toNat fstr.toNat j)
    (hBs : BnBStackBounds bsW fstr.toNat (mp1.getD 1 0#64).toNat (mp1.getD 3 0#64).toNat)
    (hInv : ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → BnSemInv ctx mp1 fsW bsW)
    (hm1 : (array64 cert cs ⋆ array64 work mp1 ⋆ array64 factsP fsW ⋆
      array64 bstackP bsW ⋆ array64 accP asW ⋆ array64 tmpP tsW ⋆ R) m1)
    (hFail : Q (0#64, ()) m1)
    (hWin : ∀ (ms' fs' ts' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = mf.toNat * fstr.toNat → ts'.length = 6 * (cap.toNat + 2) →
      (array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bsW ⋆ array64 accP asW ⋆ array64 tmpP ts' ⋆ R) m' →
      (∀ ctx, ¬ (∀ h ∈ hyps, h.holds ctx)) → Q (1#64, ()) m')
    (hJst : ∀ p m', BnStepPost cert work factsP bstackP accP tmpP nv mf md ml ss fstr cap astr
      cs R offPrev hyps p m' → Jst p m') :
    wp Γ Q X (eBnDispatchBody cert cwords work factsP bstackP accP tmpP op Jst) m1 := by
  have hmCfg := bnCfg_toMetaCfg hval hmat
  rcases hmat with ⟨hml, hm0, hm2, hm4, hm5, hm6, hm7, hm8, hm9⟩
  have hmat' : BnCfgMatches nv mf md ml ss fstr cap astr mp1 :=
    ⟨hml, hm0, hm2, hm4, hm5, hm6, hm7, hm8, hm9⟩
  dsimp only [eBnDispatchBody]
  refine wp_jnz_eq (fun _ => lia_check_bn_acc_call hFarkas hcw hcsLt hval hmat' hfl hbl hal htl
    hnf hsp hoff hoffLe hFwf hBwf hBs hInv hm1 hJst) fun _ =>
    wp_join_fwd hJst fun J2 hJ2 => wp_jnz_eq (fun _ => ?_) fun _ =>
    wp_join_fwd hJ2 fun J3 hJ3 => wp_jnz_eq (fun _ => lia_check_bn_acc_call hDvdComb hcw hcsLt
      hval hmat' hfl hbl hal htl hnf hsp hoff hoffLe hFwf hBwf hBs hInv hm1 hJ3) fun _ =>
    wp_join_fwd hJ3 fun J4 hJ4 => wp_jnz_eq (fun _ => lia_check_bn_acc_call hDvdTight hcw hcsLt
      hval hmat' hfl hbl hal htl hnf hsp hoff hoffLe hFwf hBwf hBs hInv hm1 hJ4) fun _ =>
    wp_join_fwd hJ4 fun J5 hJ5 => wp_jnz_eq (fun _ => ?_) fun _ =>
    wp_jnz_eq (fun _ => ?_) fun _ => by rw [wp_ret]; exact hFail
  · refine call_step hCeil ?_
    dsimp only [liaCeilDivBnSpec, vals, Tup.map, Arg.val]
    refine ⟨cs, mp1, fsW, tsW, array64 bstackP bsW ⋆ array64 accP asW ⋆ R,
      hcw, hcsLt, hmCfg, hm2.symm ▸ hnf, hoff.symm ▸ hoffLe,
      hm2.symm ▸ hm7.symm ▸ hfl, hm8.symm ▸ htl,
      fun i hi => by rw [hm0, hm5, hm6, hm7]; exact hFwf i hi, sep6_ceil hm1, ?_⟩
    intro ret ms' fs' ts' m' hret hml' hfl' htl' hm' hok
    rw [wp_jump]
    exact hJ2 (ret, ()) m' (bnStepPost_append hmat' hsp hoff hBwf hBs hInv hret hml'
      (hfl'.trans hfl) hbl hal (htl'.trans htl) (sep6_ceil_back hm') hok)
  · refine call_step hBranch ?_
    dsimp only [liaBranchBnSpec, vals, Tup.map, Arg.val]
    refine ⟨cs, mp1, fsW, bsW, tsW, array64 accP asW ⋆ R,
      hcw, hcsLt, hmCfg, hm2.symm ▸ hnf, hm4.symm ▸ hsp, hoff.symm ▸ hoffLe,
      hm2.symm ▸ hm7.symm ▸ hfl, hm4.symm ▸ hm7.symm ▸ hbl, hm8.symm ▸ htl,
      fun i hi => by rw [hm0, hm5, hm6, hm7]; exact hFwf i hi,
      fun j hj => by rw [hm0, hm5, hm6, hm7]; exact hBwf j hj, sep6_branch hm1, ?_⟩
    intro ret ms' fs' bs' ts' m' hret hml' hfl' hbl' htl' hm' hok
    rw [wp_jump]
    refine hJ5 (ret, ()) m' ⟨ms', fs', bs', asW, ts', hret, hml',
      hfl'.trans hfl, hbl'.trans hbl, hal, htl'.trans htl, sep6_branch_back hm', fun hr1 => ?_⟩
    have ⟨hsame', hnf', hmax', hsp', hmd', hoff1, hoff2, hfwf', hbwf', hBs', hInv'⟩ := hok hr1
    refine ⟨bnCfgMatches_of_same hmat' hsame', hnf'.symm ▸ hm2 ▸ hmax', hsp'.symm ▸ hm4 ▸ hmd',
      hoff ▸ hoff1, hoff2,
      fun i hi => by have h1 := hfwf' i (hnf' ▸ hi); rwa [hm0, hm5, hm6, hm7] at h1,
      fun j hj => by have h1 := hbwf' j (hsp' ▸ hj); rwa [hm0, hm5, hm6, hm7] at h1,
      ?_, fun ctx hh => hInv' ctx (hInv ctx hh)⟩
    rw [hnf', hsp']
    have h1 := hBs' (hm7.symm ▸ hBs)
    rwa [hm7] at h1
  · refine call_step hUnsat ?_
    dsimp only [liaUnsatBnSpec, vals, Tup.map, Arg.val]
    refine ⟨cs, mp1, fsW, bsW, tsW, array64 accP asW ⋆ R,
      hcw, hcsLt, hmCfg, hm2.symm ▸ hnf, hm4.symm ▸ hsp, hoff.symm ▸ hoffLe,
      hm2.symm ▸ hm7.symm ▸ hfl, hm4.symm ▸ hm7.symm ▸ hbl, hm8.symm ▸ htl,
      fun i hi => by rw [hm0, hm5, hm6, hm7]; exact hFwf i hi,
      fun j hj => by rw [hm0, hm5, hm6, hm7]; exact hBwf j hj,
      hm7.symm ▸ hBs, sep6_branch hm1, ?_⟩
    intro ret ms' fs' ts' m' hret hml' hfl' htl' hm' hpop hroot
    refine wp_jnz_eq (fun hr2 => by
      rw [wp_ret]
      exact hWin ms' fs' ts' m' hml' (hfl'.trans hfl) (htl'.trans htl) (sep6_branch_back hm')
        (fun ctx hh => hroot hr2 ctx (hInv ctx hh))) fun hne2 => ?_
    rw [wp_jump]
    refine hJ5 (ret, ()) m' ⟨ms', fs', bsW, asW, ts', bv64_eq01_of_ne2 hret hne2, hml',
      hfl'.trans hfl, hbl, hal, htl'.trans htl, sep6_branch_back hm', fun hr1 => ?_⟩
    have ⟨hsame', hnf', hsp', hoff1, hoff2, hfwf', hBs', hInv'⟩ := hpop hr1
    refine ⟨bnCfgMatches_of_same hmat' hsame', hm2 ▸ hnf',
      Nat.le_trans (Nat.le_add_right _ 1) (hsp' ▸ hsp), hoff ▸ hoff1, hoff2,
      fun i hi => by have h1 := hfwf' i hi; rwa [hm0, hm5, hm6, hm7] at h1,
      fun j hj => hBwf j (hsp' ▸ Nat.lt_succ_of_lt hj),
      hm7 ▸ hBs', fun ctx hh => hInv' ctx (hInv ctx hh)⟩

/-! ## 3. Replay Loop (`lia_check_bn_loop`) & `lia_check_bn_wp` -/

private noncomputable def eBnDispatchLoop
    (cert cwords work factsP bstackP accP tmpP : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun Jw =>
      Blocks.cons
        (fun _ =>
          Expr.let_ (op2 (.mul i64) (Arg.imm 10) (Arg.imm 8)) fun p0 =>
          Expr.let_ (op2 (.add i64) (Arg.var work) (Arg.var p0.fst)) fun p1 =>
          Expr.load i64 (Arg.var p1.fst) fun ld0 =>
          Expr.let_ (op2 (.cmp .ult i64 .bool rfl) (Arg.var ld0) (Arg.var cwords)) fun pc =>
          Expr.jnz (Arg.var pc.fst)
            (Expr.let_ (op2 (.mul i64) (Arg.imm 10) (Arg.imm 8)) fun q0 =>
            Expr.let_ (op2 (.add i64) (Arg.var work) (Arg.var q0.fst)) fun q1 =>
            Expr.load i64 (Arg.var q1.fst) fun ldOff =>
            Expr.let_ (op2 (.mul i64) (Arg.var ldOff) (Arg.imm 8)) fun q2 =>
            Expr.let_ (op2 (.add i64) (Arg.var cert) (Arg.var q2.fst)) fun q3 =>
            Expr.load i64 (Arg.var q3.fst) fun ldOp =>
            Expr.let_ (op2 (.mul i64) (Arg.imm 10) (Arg.imm 8)) fun q4 =>
            Expr.let_ (op2 (.add i64) (Arg.var work) (Arg.var q4.fst)) fun q5 =>
            Expr.let_ (op2 (.add i64) (Arg.var ldOff) (Arg.imm 1)) fun q6 =>
            Expr.store (t := i64) (Arg.var q6.fst) (Arg.var q5.fst)
            (Expr.group (sig := [[i64]])
              (fun _ =>
                Blocks.cons
                  (fun pst =>
                    Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var pst.fst) (Arg.imm 0)) fun pz =>
                    Expr.jnz (Arg.var pz.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                      (Expr.jump Jw.fst ()))
                  Blocks.nil)
              fun Jst =>
                eBnDispatchBody cert cwords work factsP bstackP accP tmpP ldOp Jst.fst))
            (Expr.ret (Arg.imm (t := i64) 0, ())))
        Blocks.nil)
    fun Jw => Expr.jump Jw.fst ()

private theorem lia_check_bn_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFarkas : Γ.Has "lia_farkas_bn" liaStepBnAccSpec)
    (hCeil : Γ.Has "lia_ceildiv_bn" liaCeilDivBnSpec)
    (hDvdComb : Γ.Has "lia_dvdcomb_bn" liaStepBnAccSpec)
    (hDvdTight : Γ.Has "lia_dvdtight_bn" liaStepBnAccSpec)
    (hBranch : Γ.Has "lia_branch_bn" liaBranchBnSpec)
    (hUnsat : Γ.Has "lia_unsat_bn" liaUnsatBnSpec)
    {cert cwords work factsP bstackP accP tmpP nv mf md ml ss fstr cap astr : BitVec 64}
    {cs ms0 fs0 bs0 as0 ts0 : List (BitVec 64)} {R : Mem 64 → Prop}
    {m0 : Mem 64} {hyps : List LiaHyp}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hval : BnCfgValid nv mf md ml ss fstr cap astr)
    (hmat0 : BnCfgMatches nv mf md ml ss fstr cap astr ms0)
    (hfl0 : fs0.length = mf.toNat * fstr.toNat) (hbl0 : bs0.length = md.toNat * (fstr.toNat + 1))
    (hal0 : as0.length = (nv.toNat + 1) * astr.toNat) (htl0 : ts0.length = 6 * (cap.toNat + 2))
    (hnf0 : (ms0.getD 1 0#64).toNat ≤ mf.toNat) (hsp0 : (ms0.getD 3 0#64).toNat ≤ md.toNat)
    (hoff0 : (ms0.getD 10 0#64).toNat ≤ cs.length)
    (hFwf0 : ∀ i, i < (ms0.getD 1 0#64).toNat →
      bnFactSlotsWf fs0 nv.toNat ml.toNat ss.toNat fstr.toNat i)
    (hBwf0 : ∀ j, j < (ms0.getD 3 0#64).toNat →
      bnFrameSlotsWf bs0 nv.toNat ml.toNat ss.toNat fstr.toNat j)
    (hBs0 : BnBStackBounds bs0 fstr.toNat (ms0.getD 1 0#64).toNat (ms0.getD 3 0#64).toNat)
    (hInv0 : ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → BnSemInv ctx ms0 fs0 bs0)
    (hm0 : (array64 cert cs ⋆ array64 work ms0 ⋆ array64 factsP fs0 ⋆
      array64 bstackP bs0 ⋆ array64 accP as0 ⋆ array64 tmpP ts0 ⋆ R) m0)
    (hFail : ∀ ms' fs' bs' as' ts' m',
      ms'.length = 16 → fs'.length = mf.toNat * fstr.toNat →
      bs'.length = md.toNat * (fstr.toNat + 1) → as'.length = (nv.toNat + 1) * astr.toNat →
      ts'.length = 6 * (cap.toNat + 2) →
      (array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bs' ⋆ array64 accP as' ⋆ array64 tmpP ts' ⋆ R) m' → Q (0#64, ()) m')
    (hWin : ∀ ms' fs' bs' as' ts' m',
      ms'.length = 16 → fs'.length = mf.toNat * fstr.toNat →
      bs'.length = md.toNat * (fstr.toNat + 1) → as'.length = (nv.toNat + 1) * astr.toNat →
      ts'.length = 6 * (cap.toNat + 2) →
      (array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bs' ⋆ array64 accP as' ⋆ array64 tmpP ts' ⋆ R) m' →
      (∀ ctx, ¬ (∀ h ∈ hyps, h.holds ctx)) → Q (1#64, ()) m') :
    wp Γ Q X (eBnDispatchLoop cert cwords work factsP bstackP accP tmpP) m0 := by
  let I_loop : Nat → Mem 64 → Prop :=
    fun offN mW =>
      ∃ (msW fsW bsW asW tsW : List (BitVec 64)),
        BnCfgMatches nv mf md ml ss fstr cap astr msW ∧
        fsW.length = mf.toNat * fstr.toNat ∧ bsW.length = md.toNat * (fstr.toNat + 1) ∧
        asW.length = (nv.toNat + 1) * astr.toNat ∧ tsW.length = 6 * (cap.toNat + 2) ∧
        (array64 cert cs ⋆ array64 work msW ⋆ array64 factsP fsW ⋆
          array64 bstackP bsW ⋆ array64 accP asW ⋆ array64 tmpP tsW ⋆ R) mW ∧
        (msW.getD 1 0#64).toNat ≤ mf.toNat ∧ (msW.getD 3 0#64).toNat ≤ md.toNat ∧
        (msW.getD 10 0#64).toNat = offN ∧ offN ≤ cs.length ∧
        (∀ i, i < (msW.getD 1 0#64).toNat →
          bnFactSlotsWf fsW nv.toNat ml.toNat ss.toNat fstr.toNat i) ∧
        (∀ j, j < (msW.getD 3 0#64).toNat →
          bnFrameSlotsWf bsW nv.toNat ml.toNat ss.toNat fstr.toNat j) ∧
        BnBStackBounds bsW fstr.toNat (msW.getD 1 0#64).toNat (msW.getD 3 0#64).toNat ∧
        ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → BnSemInv ctx msW fsW bsW
  dsimp only [eBnDispatchLoop]
  refine wp_while_record_mem (fun _ => ()) (fun offN => cs.length - offN) I_loop
    (fun Jw hJw => hJw (ms0.getD 10 0#64).toNat m0
      ⟨ms0, fs0, bs0, as0, ts0, hmat0, hfl0, hbl0, hal0, htl0, hm0,
        hnf0, hsp0, rfl, hoff0, hFwf0, hBwf0, hBs0, hInv0⟩) ?_
  rintro Jw offN mW ⟨msW, fsW, bsW, asW, tsW, hmatW, hflW, hblW, halW, htlW, hmW,
    hnfW, hspW, hoffEq, hoffW, hFwfW, hBwfW, hBsW, hInvW⟩ hWRec
  have hmlW : msW.length = 16 := hmatW.1
  have h10lt : 10 < msW.length := hmlW.symm ▸ by decide
  have hmw10 : msW[10]'h10lt = msW.getD 10 0#64 := (getD0_eq_getElem msW 10 h10lt).symm
  dsimp only [Blocks.get]
  refine wp_load_imm 10 h10lt (sep6_2 hmW) ?_
  refine wp_jnz_ult (fun hlt => ?_) (fun _ => by
    rw [wp_ret]; exact hFail msW fsW bsW asW tsW mW hmlW hflW hblW halW htlW hmW)
  have hoffLt : (msW.getD 10 0#64).toNat < cs.length := by
    dsimp only [Arg.val] at hlt; rwa [hmw10, hcw] at hlt
  have hoffLt58 : (msW.getD 10 0#64).toNat < 2 ^ 58 := Nat.lt_trans hoffLt hcsLt
  refine wp_load_imm 10 h10lt (sep6_2 hmW) ?_
  refine wp_load_off (msW.getD 10 0#64).toNat ?_ hoffLt (sep6_1 hmW) ?_
  · dsimp only [Arg.val]; rw [hmw10]; exact addr_mul8_var cert (msW.getD 10 0#64)
  refine wp_step_mul_i64 (wp_step_add_i64 (wp_step_add_i64 ?_))
  refine wp_store_array64 (i := 10) (by dsimp only [Arg.val]; exact addr_mul8_imm work 10)
    h10lt (sep6_2 hmW) fun m1' hm1' => ?_
  dsimp only [Arg.val] at hm1'
  rw [hmw10] at hm1'
  let mp1' := msW.set 10 (msW.getD 10 0#64 + 1#64)
  have hmp1Len : mp1'.length = 16 := len_set hmlW
  have hgetNe : ∀ k, k ≠ 10 → mp1'.getD k 0#64 = msW.getD k 0#64 := fun k hne =>
    getD0_set_ne msW 10 k _ hne
  have hmp1Mat : BnCfgMatches nv mf md ml ss fstr cap astr mp1' :=
    ⟨hmp1Len,
      (hgetNe 0 (by decide)).trans hmatW.2.1,
      (hgetNe 2 (by decide)).trans hmatW.2.2.1,
      (hgetNe 4 (by decide)).trans hmatW.2.2.2.1,
      (hgetNe 5 (by decide)).trans hmatW.2.2.2.2.1,
      (hgetNe 6 (by decide)).trans hmatW.2.2.2.2.2.1,
      (hgetNe 7 (by decide)).trans hmatW.2.2.2.2.2.2.1,
      (hgetNe 8 (by decide)).trans hmatW.2.2.2.2.2.2.2.1,
      (hgetNe 9 (by decide)).trans hmatW.2.2.2.2.2.2.2.2⟩
  have hmp1_1 : mp1'.getD 1 0#64 = msW.getD 1 0#64 := hgetNe 1 (by decide)
  have hmp1_3 : mp1'.getD 3 0#64 = msW.getD 3 0#64 := hgetNe 3 (by decide)
  have hmp1_10 : (mp1'.getD 10 0#64).toNat = offN + 1 := by
    rw [getD0_set_self msW 10 _ h10lt]
    exact (bv64_add1_toNat _ (Nat.lt_trans (Nat.add_lt_add_right hoffLt58 1) (by decide))).trans
      (congrArg (· + 1) hoffEq)
  have hmp1Inv : ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → BnSemInv ctx mp1' fsW bsW := by
    intro ctx hh
    have h0 := hInvW ctx hh
    dsimp only [BnSemInv] at h0 ⊢
    rw [hgetNe 0 (by decide), hmp1_1, hgetNe 2 (by decide), hmp1_3,
      hgetNe 4 (by decide), hgetNe 5 (by decide), hgetNe 6 (by decide), hgetNe 7 (by decide)]
    exact h0
  have hm1'' : (array64 cert cs ⋆ array64 work mp1' ⋆ array64 factsP fsW ⋆
      array64 bstackP bsW ⋆ array64 accP asW ⋆ array64 tmpP tsW ⋆ R) m1' := sep6_2_back hm1'
  refine gc_wp_join_tup _ _
    (BnStepPost cert work factsP bstackP accP tmpP nv mf md ml ss fstr cap astr cs R offN hyps)
    ?_ ?_
  · rintro ⟨st, ⟨⟩⟩ m' ⟨ms', fs', bs', as', ts', hst, hml', hfl', hbl', hal', htl', hm', hok⟩
    refine wp_jnz_eq (fun _ => by
        rw [wp_ret]; exact hFail ms' fs' bs' as' ts' m' hml' hfl' hbl' hal' htl' hm')
      fun hne => by
        rw [wp_jump]
        have ⟨hmat', hnf', hsp', h10l, h10u, hFwf', hBwf', hBs', hInv'⟩ := hok (bv64_eq1 hst hne)
        exact hWRec (ms'.getD 10 0#64).toNat m'
          (Nat.sub_lt_sub_left (hoffEq ▸ hoffLt) (Nat.lt_of_succ_le h10l))
          ⟨ms', fs', bs', as', ts', hmat', hfl', hbl', hal', htl', hm',
            hnf', hsp', rfl, h10u, hFwf', hBwf', hBs', hInv'⟩
  · intro Jst hJst
    exact lia_check_bn_dispatch hFarkas hCeil hDvdComb hDvdTight hBranch hUnsat
      hcw hcsLt hval hmp1Mat hflW hblW halW htlW
      (hmp1_1.symm ▸ hnfW) (hmp1_3.symm ▸ hspW) hmp1_10 (hoffEq ▸ hoffLt)
      (hmp1_1.symm ▸ hFwfW) (hmp1_3.symm ▸ hBwfW) (hmp1_1.symm ▸ hmp1_3.symm ▸ hBsW)
      hmp1Inv hm1'' (hFail mp1' fsW bsW asW tsW m1' hmp1Len hflW hblW halW htlW hm1'')
      (fun ms' fs' ts' m' hml' hfl' htl' hm' hUns =>
        hWin ms' fs' bsW asW ts' m' hml' hfl' hblW halW htl' hm' hUns)
      hJst

private theorem lia_check_bn_after_init {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hLoad : Γ.Has "lia_load_prob_bn" liaLoadProbBnSpec)
    (hFarkas : Γ.Has "lia_farkas_bn" liaStepBnAccSpec)
    (hCeil : Γ.Has "lia_ceildiv_bn" liaCeilDivBnSpec)
    (hDvdComb : Γ.Has "lia_dvdcomb_bn" liaStepBnAccSpec)
    (hDvdTight : Γ.Has "lia_dvdtight_bn" liaStepBnAccSpec)
    (hBranch : Γ.Has "lia_branch_bn" liaBranchBnSpec)
    (hUnsat : Γ.Has "lia_unsat_bn" liaUnsatBnSpec)
    {prob pwords cert cwords work factsP bstackP accP tmpP
      nv mf md ml ss fstr cap astr nHypsBv : BitVec 64}
    {ps cs mp12 fs0 bs0 as0 ts0 : List (BitVec 64)} {R : Mem 64 → Prop} {m12 : Mem 64}
    (hpw : pwords.toNat = ps.length) (hps2 : 2 ≤ ps.length) (hpsLt : ps.length < 2 ^ 58)
    (hcw : cwords.toNat = cs.length) (hcs4 : 4 ≤ cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hmagic : (ps.getD 0 0#64).toNat % 2 ^ 32 = LIA_PROB_MAGIC)
    (hnvDiv : (ps.getD 0 0#64).toNat / 2 ^ 32 = nv.toNat)
    (hnhEq : (ps.getD 1 0#64).toNat = nHypsBv.toNat)
    (hnhMf : nHypsBv.toNat ≤ mf.toNat)
    (hval : BnCfgValid nv mf md ml ss fstr cap astr)
    (hmat : BnCfgMatches nv mf md ml ss fstr cap astr mp12)
    (hmp12_1 : mp12.getD 1 0#64 = nHypsBv)
    (hmp12_3 : mp12.getD 3 0#64 = 0#64)
    (hmp12_10 : mp12.getD 10 0#64 = 4#64)
    (hfl0 : fs0.length = mf.toNat * fstr.toNat) (hbl0 : bs0.length = md.toNat * (fstr.toNat + 1))
    (hal0 : as0.length = (nv.toNat + 1) * astr.toNat) (htl0 : ts0.length = 6 * (cap.toNat + 2))
    (hm12 : (array64 prob ps ⋆ array64 cert cs ⋆ array64 work mp12 ⋆
      array64 factsP fs0 ⋆ array64 bstackP bs0 ⋆ array64 accP as0 ⋆ array64 tmpP ts0 ⋆ R) m12)
    (hFail : ∀ ms' fs' bs' as' ts' m',
      ms'.length = 16 → fs'.length = mf.toNat * fstr.toNat →
      bs'.length = md.toNat * (fstr.toNat + 1) → as'.length = (nv.toNat + 1) * astr.toNat →
      ts'.length = 6 * (cap.toNat + 2) →
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bs' ⋆ array64 accP as' ⋆ array64 tmpP ts' ⋆ R) m' → Q (0#64, ()) m')
    (hWin : ∀ ms' fs' bs' as' ts' m' hyps,
      ms'.length = 16 → fs'.length = mf.toNat * fstr.toNat →
      bs'.length = md.toNat * (fstr.toNat + 1) → as'.length = (nv.toNat + 1) * astr.toNat →
      ts'.length = 6 * (cap.toNat + 2) →
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bs' ⋆ array64 accP as' ⋆ array64 tmpP ts' ⋆ R) m' →
      parseProbW ps = some (nv.toNat, hyps) →
      (∀ ctx, ¬ (∀ h ∈ hyps, h.holds ctx)) → Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "lia_load_prob_bn"
        (Arg.var prob, Arg.var pwords, Arg.var work, Arg.var factsP, Arg.var tmpP, ())
        fun ok =>
        Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var ok.fst) (Arg.imm 0)) fun pz =>
        Expr.jnz (Arg.var pz.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
          (eBnDispatchLoop cert cwords work factsP bstackP accP tmpP)) m12 := by
  have hmp12Cfg := bnCfg_toMetaCfg hval hmat
  refine call_step hLoad ?_
  dsimp only [liaLoadProbBnSpec, vals, Tup.map, Arg.val]
  refine ⟨ps, mp12, fs0, ts0, array64 cert cs ⋆ array64 bstackP bs0 ⋆ array64 accP as0 ⋆ R,
    hpw, hps2, hpsLt, hmagic, hmat.2.1.symm ▸ hnvDiv, hmp12_1.symm ▸ hnhEq, hmp12Cfg,
    hmp12_1.symm ▸ hmat.2.2.1.symm ▸ hnhMf,
    hmat.2.2.1.symm ▸ hmat.2.2.2.2.2.2.1.symm ▸ hfl0,
    hmat.2.2.2.2.2.2.2.1.symm ▸ htl0, sep7_load hm12, ?_⟩
  intro okLoad fsL tsL mL hokLoad hfsLLen htsLLen hmL hLoaded
  have hmL' := sep7_load_back hmL
  refine wp_jnz_eq (fun _ => by
      rw [wp_ret]
      exact hFail mp12 fsL bs0 as0 tsL mL hmat.1 (hfsLLen.trans hfl0) hbl0 hal0
        (htsLLen.trans htl0) hmL')
    fun hne => ?_
  have ⟨hyps, hParse, _, hInitWf, hInitHolds⟩ := hLoaded (bv64_eq1 hokLoad hne)
  have hParse' : parseProbW ps = some (nv.toNat, hyps) := hmat.2.1 ▸ hParse
  have hInitWf' : ∀ i, i < nHypsBv.toNat →
      bnFactSlotsWf fsL nv.toNat ml.toNat ss.toNat fstr.toNat i := fun i hi => by
    have h1 := hInitWf i (hmp12_1.symm ▸ hi)
    rwa [hmat.2.1, hmat.2.2.2.2.1, hmat.2.2.2.2.2.1, hmat.2.2.2.2.2.2.1] at h1
  refine lia_check_bn_loop hFarkas hCeil hDvdComb hDvdTight hBranch hUnsat
    (ms0 := mp12) (fs0 := fsL) (bs0 := bs0) (as0 := as0) (ts0 := tsL)
    (R := array64 prob ps ⋆ R) hcw hcsLt hval hmat
    (hfsLLen.trans hfl0) hbl0 hal0 (htsLLen.trans htl0)
    (hmp12_1.symm ▸ hnhMf) (hmp12_3.symm ▸ Nat.zero_le _) (hmp12_10.symm ▸ hcs4)
    (hmp12_1.symm ▸ hInitWf')
    (fun _ hj => absurd (hmp12_3 ▸ hj) (Nat.not_lt_zero _))
    ⟨fun _ hj => absurd (hmp12_3 ▸ hj) (Nat.not_lt_zero _),
     fun _ _ _ hk => absurd (hmp12_3 ▸ hk) (Nat.not_lt_zero _)⟩
    (fun ctx hHyps => by
      rw [GrindScalarCoeff.bnSemInv_eq, hmat.2.1, hmp12_1, hmat.2.2.1, hmp12_3,
        hmat.2.2.2.1, hmat.2.2.2.2.1, hmat.2.2.2.2.2.1, hmat.2.2.2.2.2.2.1,
        hmat.2.2.2.2.2.2.2.1, hmat.2.2.2.2.2.2.2.2]
      exact (GrindScalarCoeff.bigNum _ _ _ _ _ _ _ _).check_init_semInv ctx fsL bs0
        nHypsBv.toNat hnhMf hInitWf' fun i hi => by
          have h1 := hInitHolds ctx hHyps i (hmp12_1.symm ▸ hi)
          rwa [hmat.2.1, hmat.2.2.2.2.2.1, hmat.2.2.2.2.2.2.1] at h1)
    (sep7_drop1 hmL')
    (fun ms' fs' bs' as' ts' m' hml' hfl' hbl' hal' htl' hm' =>
      hFail ms' fs' bs' as' ts' m' hml' hfl' hbl' hal' htl' (sep7_drop1_back hm'))
    (fun ms' fs' bs' as' ts' m' hml' hfl' hbl' hal' htl' hm' hUns =>
      hWin ms' fs' bs' as' ts' m' hyps hml' hfl' hbl' hal' htl' (sep7_drop1_back hm') hParse' hUns)

private noncomputable def eGuard0 (op : CmpOp) (a b : Arg Val i64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (op2 (.cmp op i64 .bool rfl) a b) fun c => Expr.jnz (.var c.fst) (.ret (.imm 0, ())) k

private noncomputable def eLoadImm (base : BitVec 64) (i : Nat)
    (k : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (op2 (.mul i64) (.imm (BitVec.ofNat 64 i)) (.imm 8)) fun p0 =>
  Expr.let_ (op2 (.add i64) (.var base) (.var p0.fst)) fun p1 => Expr.load i64 (.var p1.fst) k

private noncomputable def eBnAfterLayout (prob pwords cert cwords work
    nv nh mf md ml ss fstr cap astr factsP bstackP accP tmpP : BitVec 64) :
    Expr Val Cont [i64] :=
  eStore16 work 0 (.var nv) (eStore16 work 1 (.var nh) (eStore16 work 2 (.var mf)
  (eStore16 work 3 (.imm 0) (eStore16 work 4 (.var md) (eStore16 work 5 (.var ml)
  (eStore16 work 6 (.var ss) (eStore16 work 7 (.var fstr) (eStore16 work 8 (.var cap)
  (eStore16 work 9 (.var astr) (eStore16 work 10 (.imm 4) (eStore16 work 11 (.imm 0)
    (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "lia_load_prob_bn"
      (Arg.var prob, Arg.var pwords, Arg.var work, Arg.var factsP, Arg.var tmpP, ())
      fun ok =>
      eGuard0 .eq (Arg.var ok.fst) (Arg.imm 0)
        (eBnDispatchLoop cert cwords work factsP bstackP accP tmpP)))))))))))))

private noncomputable def eBnLayoutBody (prob pwords cert cwords work wwords
    nv nh mf md ml : BitVec 64) : Expr Val Cont [i64] :=
  Expr.let_ (op2 (.add i64) (.var ml) (.imm 2)) fun ss =>
  Expr.let_ (op2 (.add i64) (.var nv) (.imm 2)) fun nv2 =>
  Expr.let_ (op2 (.mul i64) (.var nv2.fst) (.var ss.fst)) fun m1 =>
  Expr.let_ (op2 (.add i64) (.imm 1) (.var m1.fst)) fun fstr =>
  Expr.let_ (op2 (.mul i64) (.imm 2) (.var ml)) fun m2 =>
  Expr.let_ (op2 (.add i64) (.var m2.fst) (.imm 2)) fun cap =>
  Expr.let_ (op2 (.add i64) (.var cap.fst) (.imm 1)) fun cp1 =>
  Expr.let_ (op2 (.mul i64) (.imm 2) (.var cp1.fst)) fun astr =>
  Expr.let_ (op2 (.mul i64) (.var mf) (.var fstr.fst)) fun fw =>
  Expr.let_ (op2 (.add i64) (.var fstr.fst) (.imm 1)) fun fs1 =>
  Expr.let_ (op2 (.mul i64) (.var md) (.var fs1.fst)) fun bw =>
  Expr.let_ (op2 (.add i64) (.var nv) (.imm 1)) fun nv1 =>
  Expr.let_ (op2 (.mul i64) (.var nv1.fst) (.var astr.fst)) fun aw =>
  Expr.let_ (op2 (.add i64) (.var cap.fst) (.imm 2)) fun cp2 =>
  Expr.let_ (op2 (.mul i64) (.imm 6) (.var cp2.fst)) fun tw =>
  Expr.let_ (op2 (.add i64) (.imm 16) (.var fw.fst)) fun s1 =>
  Expr.let_ (op2 (.add i64) (.var s1.fst) (.var bw.fst)) fun s2 =>
  Expr.let_ (op2 (.add i64) (.var s2.fst) (.var aw.fst)) fun s3 =>
  Expr.let_ (op2 (.add i64) (.var s3.fst) (.var tw.fst)) fun tot =>
  eGuard0 .ugt (.var tot.fst) (.var wwords) (
  Expr.let_ (op2 (.mul i64) (.imm 16) (.imm 8)) fun p0 =>
  Expr.let_ (op2 (.add i64) (.var work) (.var p0.fst)) fun fp =>
  Expr.let_ (op2 (.mul i64) (.var fw.fst) (.imm 8)) fun p1 =>
  Expr.let_ (op2 (.add i64) (.var fp.fst) (.var p1.fst)) fun bp =>
  Expr.let_ (op2 (.mul i64) (.var bw.fst) (.imm 8)) fun p2 =>
  Expr.let_ (op2 (.add i64) (.var bp.fst) (.var p2.fst)) fun ap =>
  Expr.let_ (op2 (.mul i64) (.var aw.fst) (.imm 8)) fun p3 =>
  Expr.let_ (op2 (.add i64) (.var ap.fst) (.var p3.fst)) fun tp =>
  eBnAfterLayout prob pwords cert cwords work nv nh mf md ml
    ss.fst fstr.fst cap.fst astr.fst fp.fst bp.fst ap.fst tp.fst)

private noncomputable def eBnCheckBody
    (prob pwords cert cwords work wwords : BitVec 64) : Expr Val Cont [i64] :=
  eGuard0 .ult (.var pwords) (.imm 2) (
  eGuard0 .ult (.var cwords) (.imm 4) (
  eLoadImm prob 0 fun pw0 =>
  Expr.let_ (op2 (.and i64) (.var pw0) (.imm 0xffffffff#64)) fun pmag =>
  Expr.let_ (op2 (.lshr i64) (.var pw0) (.imm 32)) fun nv =>
  eLoadImm prob 1 fun nh =>
  eGuard0 .ne (.var pmag.fst) (.imm 0x3141494c#64) (
  eLoadImm cert 2 fun mf =>
  eLoadImm cert 3 fun param =>
  Expr.let_ (op2 (.and i64) (.var param) (.imm 0xffffffff#64)) fun ml =>
  Expr.let_ (op2 (.lshr i64) (.var param) (.imm 32)) fun md =>
  eGuard0 .eq (.var ml.fst) (.imm 0) (
  eGuard0 .ugt (.var ml.fst) (.imm 64) (
  eGuard0 .ugt (.var nv.fst) (.imm 4096) (
  eGuard0 .ugt (.var nh) (.imm 4096) (
  eGuard0 .ugt (.var mf) (.imm 4096) (
  eGuard0 .ugt (.var md.fst) (.imm 256) (
  eGuard0 .ult (.var mf) (.var nh) (
  eGuard0 .eq (.var mf) (.imm 0) (
  eGuard0 .eq (.var md.fst) (.imm 0) (
  eBnLayoutBody prob pwords cert cwords work wwords nv.fst nh mf md.fst ml.fst))))))))))))

private theorem wp_guard0_ult {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Expr Val Cont [i64]}
    (hf : wp Γ Q X (.ret (.imm 0, ())) m) (hk : b.val.toNat ≤ a.val.toNat → wp Γ Q X k m) :
    wp Γ Q X (eGuard0 .ult a b k) m := wp_jnz_ult (fun _ => hf) hk

private theorem wp_guard0_ugt {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Expr Val Cont [i64]}
    (hf : wp Γ Q X (.ret (.imm 0, ())) m) (hk : a.val.toNat ≤ b.val.toNat → wp Γ Q X k m) :
    wp Γ Q X (eGuard0 .ugt a b k) m := wp_jnz_ugt (fun _ => hf) hk

private theorem wp_guard0_eq {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Expr Val Cont [i64]}
    (hf : wp Γ Q X (.ret (.imm 0, ())) m) (hk : a.val ≠ b.val → wp Γ Q X k m) :
    wp Γ Q X (eGuard0 .eq a b k) m := wp_jnz_eq (fun _ => hf) hk

private theorem wp_guard0_ne {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Expr Val Cont [i64]}
    (hf : wp Γ Q X (.ret (.imm 0, ())) m) (hk : a.val = b.val → wp Γ Q X k m) :
    wp Γ Q X (eGuard0 .ne a b k) m := wp_jnz_ne (fun _ => hf) hk

private theorem wp_eLoadImm {Γ : Env} {Q : Post [i64]} {X : XPost} {base : BitVec 64}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} (i : Nat) (hi : i < xs.length)
    (hm : (array64 base xs ⋆ R) m) {k : BitVec 64 → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (eLoadImm base i k) m :=
  wp_load_imm i hi hm hk

/-- WP soundness of `lia_check_bn`. -/
public theorem lia_check_bn_wp (Γ : Env)
    (hLoad : Γ.Has "lia_load_prob_bn" liaLoadProbBnSpec)
    (hFarkas : Γ.Has "lia_farkas_bn" liaStepBnAccSpec)
    (hCeil : Γ.Has "lia_ceildiv_bn" liaCeilDivBnSpec)
    (hDvdComb : Γ.Has "lia_dvdcomb_bn" liaStepBnAccSpec)
    (hDvdTight : Γ.Has "lia_dvdtight_bn" liaStepBnAccSpec)
    (hBranch : Γ.Has "lia_branch_bn" liaBranchBnSpec)
    (hUnsat : Γ.Has "lia_unsat_bn" liaUnsatBnSpec) :
    ∀ xs m Q X, liaCheckWordsSpec xs m Q X → Func.wp Γ lia_check_bn_body xs m Q X := by
  rintro ⟨prob, pwords, cert, cwords, work, wwords, ⟨⟩⟩ m Q X
    ⟨ps, cs, ws, R, hpw, hcw, hww, hpsLt, hcsLt, hwsLt, hm, hQ⟩
  have hFailTop : ∀ (ws' : List (BitVec 64)) (m' : Mem 64),
      ws'.length = ws.length →
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆ R) m' → Q (0#64, ()) m' :=
    fun ws' m' hwl hm' => hQ 0#64 ws' m' (Or.inl rfl) hwl hm' (fun h => absurd h (by decide))
  have hRetFail : wp Γ Q X (Expr.ret (Arg.imm (t := i64) 0, ())) m := by
    rw [wp_ret]; exact hFailTop ws m rfl hm
  dsimp only [Func.wp, lia_check_bn_body]
  change wp Γ Q X (eBnCheckBody prob pwords cert cwords work wwords) m
  dsimp only [eBnCheckBody]
  refine wp_guard0_ult hRetFail fun hp2 => wp_guard0_ult hRetFail fun hc4 => ?_
  have hps2 : 2 ≤ ps.length := hpw ▸ hp2
  have hcs4 : 4 ≤ cs.length := hcw ▸ hc4
  have hp0lt : 0 < ps.length := Nat.lt_of_lt_of_le (by decide) hps2
  have hp1lt : 1 < ps.length := Nat.lt_of_lt_of_le (by decide) hps2
  have hc2lt : 2 < cs.length := Nat.lt_of_lt_of_le (by decide) hcs4
  have hc3lt : 3 < cs.length := Nat.lt_of_lt_of_le (by decide) hcs4
  refine wp_eLoadImm 0 hp0lt (sep3_1 hm) ?_
  refine wp_step_and_i64 (wp_step_lshr_i64 ?_)
  refine wp_eLoadImm 1 hp1lt (sep3_1 hm) ?_
  refine wp_guard0_ne hRetFail fun hmag => ?_
  refine wp_eLoadImm 2 hc2lt (sep3_2 hm) ?_
  refine wp_eLoadImm 3 hc3lt (sep3_2 hm) ?_
  refine wp_step_and_i64 (wp_step_lshr_i64 ?_)
  refine wp_guard0_eq hRetFail fun hmlNe =>
    wp_guard0_ugt hRetFail fun hmlLe =>
    wp_guard0_ugt hRetFail fun hnvLe =>
    wp_guard0_ugt hRetFail fun _ =>
    wp_guard0_ugt hRetFail fun hmfLe =>
    wp_guard0_ugt hRetFail fun hmdLe =>
    wp_guard0_ult hRetFail fun hnhMf =>
    wp_guard0_eq hRetFail fun hmfNe =>
    wp_guard0_eq hRetFail fun hmdNe => ?_
  dsimp only [Arg.val] at hmag hmlNe hmlLe hnvLe hmfLe hmdLe hnhMf hmfNe hmdNe ⊢
  let pw0 := ps[0]'hp0lt
  let nVarsBv := pw0 >>> 32
  let nHypsBv := ps[1]'hp1lt
  let maxFactsBv := cs[2]'hc2lt
  let param := cs[3]'hc3lt
  let maxLimbsBv := param &&& 0xffffffff#64
  let maxDepthBv := param >>> 32
  obtain ⟨hmagic, hnvDiv0⟩ := prob_magic_div pw0 hmag
  have hnvDiv : pw0.toNat / 2 ^ 32 = nVarsBv.toNat := hnvDiv0.symm
  have hmlPos : 1 ≤ maxLimbsBv.toNat := bv64_pos_of_ne0 hmlNe
  have hmfPos : 1 ≤ maxFactsBv.toNat := bv64_pos_of_ne0 hmfNe
  have hmdPos : 1 ≤ maxDepthBv.toNat := bv64_pos_of_ne0 hmdNe
  dsimp only [eBnLayoutBody]
  refine wp_step_add_i64 (wp_step_add_i64 (wp_step_mul_i64 (wp_step_add_i64
    (wp_step_mul_i64 (wp_step_add_i64 (wp_step_add_i64 (wp_step_mul_i64
    (wp_step_mul_i64 (wp_step_add_i64 (wp_step_mul_i64 (wp_step_add_i64
    (wp_step_mul_i64 (wp_step_add_i64 (wp_step_mul_i64
    (wp_step_add_i64 (wp_step_add_i64 (wp_step_add_i64 (wp_step_add_i64 ?_))))))))))))))))))
  refine wp_guard0_ugt hRetFail fun htotBvLe => ?_
  dsimp only [Arg.val] at htotBvLe ⊢
  let ssBv := maxLimbsBv + 2#64
  let fstrBv := 1#64 + (nVarsBv + 2#64) * ssBv
  let capBv := 2#64 * maxLimbsBv + 2#64
  let astrBv := 2#64 * (capBv + 1#64)
  obtain ⟨hssNat, hfstrNat, hcapNat, hastrNat, hfwBv, hbwBv, hawBv, htwBv, htotBv,
    hfw58, h16f58, hbw58, h16fb58, haw58⟩ :=
    bn_layout_bounds nVarsBv maxFactsBv maxDepthBv maxLimbsBv hmlLe hnvLe hmfLe hmdLe
  have hval : BnCfgValid nVarsBv maxFactsBv maxDepthBv maxLimbsBv ssBv fstrBv capBv astrBv :=
    ⟨hmlPos, hmlLe, hnvLe, hmfLe, hmdLe, hmfPos, hmdPos, hssNat, hfstrNat, hcapNat, hastrNat⟩
  let fWords := maxFactsBv.toNat * fstrBv.toNat
  let bWords := maxDepthBv.toNat * (fstrBv.toNat + 1)
  let aWords := (nVarsBv.toNat + 1) * astrBv.toNat
  let tWords := 6 * (capBv.toNat + 2)
  have htotLe : 16 + fWords + bWords + aWords + tWords ≤ ws.length := by
    rw [← hww, ← htotBv]; exact htotBvLe
  let factsP := work + BitVec.ofNat 64 (8 * 16)
  let bstackP := work + BitVec.ofNat 64 (8 * (16 + fWords))
  let accP := work + BitVec.ofNat 64 (8 * (16 + fWords + bWords))
  let tmpP := work + BitVec.ofNat 64 (8 * (16 + fWords + bWords + aWords))
  let tailP := work + BitVec.ofNat 64 (8 * (16 + fWords + bWords + aWords + tWords))
  let tailL := ws.drop (16 + fWords + bWords + aWords + tWords)
  have ht4 : 16 + fWords + bWords + aWords ≤ ws.length := le_of_add_le_left htotLe
  have ht3 : 16 + fWords + bWords ≤ ws.length := le_of_add_le_left ht4
  have ht2 : 16 + fWords ≤ ws.length := le_of_add_le_left ht3
  have ht1 : 16 ≤ ws.length := le_of_add_le_left ht2
  have hm0Len : (ws.take 16).length = 16 := List.length_take_of_le ht1
  have hf0Len : ((ws.drop 16).take fWords).length = fWords := take_drop_len ht2
  have hb0Len : ((ws.drop (16 + fWords)).take bWords).length = bWords := take_drop_len ht3
  have ha0Len : ((ws.drop (16 + fWords + bWords)).take aWords).length = aWords := take_drop_len ht4
  have ht0Len : ((ws.drop (16 + fWords + bWords + aWords)).take tWords).length = tWords :=
    take_drop_len htotLe
  have hRejoin : ∀ (ms' fs' bs' as' ts' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fWords → bs'.length = bWords →
      as'.length = aWords → ts'.length = tWords →
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bs' ⋆ array64 accP as' ⋆ array64 tmpP ts' ⋆
        (array64 tailP tailL ⋆ R)) m' →
      ∃ ws' : List (BitVec 64), ws'.length = ws.length ∧
        (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆ R) m' := by
    intro ms' fs' bs' as' ts' m' hml hfl hbl hal htl hm'
    refine ⟨ms' ++ fs' ++ bs' ++ as' ++ ts' ++ tailL,
      join6_len hml hfl hbl hal htl htotLe, ?_⟩
    have h1 := sep_join6_in hm'
    rw [array64_join6 work ms' fs' bs' as' ts' tailL hml hfl hbl hal htl] at h1
    exact sep3_3_back h1
  have hmWork : (array64 work (ws.take 16) ⋆
      (array64 prob ps ⋆ array64 cert cs ⋆
        array64 factsP ((ws.drop 16).take fWords) ⋆
        array64 bstackP ((ws.drop (16 + fWords)).take bWords) ⋆
        array64 accP ((ws.drop (16 + fWords + bWords)).take aWords) ⋆
        array64 tmpP ((ws.drop (16 + fWords + bWords + aWords)).take tWords) ⋆
        array64 tailP tailL ⋆ R)) m := by
    have h1 := sep3_3 hm
    rw [array64_split6 work ws 16 fWords bWords aWords tWords htotLe] at h1
    exact sep_split6_work h1
  refine wp_mul_add (wp_mul_add (wp_mul_add (wp_mul_add ?_)))
  dsimp only [Arg.val]
  have hfpEq : work + 16#64 * 8#64 = factsP := rfl
  have hbpEq : factsP + maxFactsBv * fstrBv * 8#64 = bstackP :=
    addr_mul8_add work 16 _ fWords (by decide) hfwBv hfw58
  have hapEq : bstackP + maxDepthBv * (fstrBv + 1#64) * 8#64 = accP :=
    addr_mul8_add work (16 + fWords) _ bWords h16f58 hbwBv hbw58
  have htpEq : accP + (nVarsBv + 1#64) * astrBv * 8#64 = tmpP :=
    addr_mul8_add work (16 + fWords + bWords) _ aWords h16fb58 hawBv haw58
  dsimp only [eBnAfterLayout]
  refine lia_check_bn_init_meta
    (v0 := nVarsBv) (v1 := nHypsBv) (v2 := maxFactsBv) (v4 := maxDepthBv)
    (v5 := maxLimbsBv) (v6 := ssBv) (v7 := fstrBv) (v8 := capBv) (v9 := astrBv)
    hm0Len hmWork fun m12 h12' hm12' => ?_
  let mp12 := nVarsBv :: nHypsBv :: maxFactsBv :: 0#64 :: maxDepthBv :: maxLimbsBv ::
    ssBv :: fstrBv :: capBv :: astrBv :: 4#64 :: 0#64 :: (ws.take 16).drop 12
  have hAfter := lia_check_bn_after_init (X := X) hLoad hFarkas hCeil hDvdComb hDvdTight
    hBranch hUnsat
    (factsP := factsP) (bstackP := bstackP) (accP := accP) (tmpP := tmpP)
    (nv := nVarsBv) (mf := maxFactsBv) (md := maxDepthBv) (ml := maxLimbsBv)
    (ss := ssBv) (fstr := fstrBv) (cap := capBv) (astr := astrBv) (nHypsBv := nHypsBv)
    (mp12 := mp12) (fs0 := (ws.drop 16).take fWords)
    (bs0 := (ws.drop (16 + fWords)).take bWords)
    (as0 := (ws.drop (16 + fWords + bWords)).take aWords)
    (ts0 := (ws.drop (16 + fWords + bWords + aWords)).take tWords)
    (R := array64 tailP tailL ⋆ R) hpw hps2 hpsLt hcw hcs4 hcsLt
    (by rw [getD0_eq_getElem ps 0 hp0lt]; exact hmagic)
    (by rw [getD0_eq_getElem ps 0 hp0lt]; exact hnvDiv)
    (by rw [getD0_eq_getElem ps 1 hp1lt])
    hnhMf hval ⟨h12', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
    hf0Len hb0Len ha0Len ht0Len (sep_after_meta hm12')
    (fun ms' fs' bs' as' ts' m' hml' hfl' hbl' hal' htl' hm' => by
      have ⟨ws', hwl', hmw'⟩ := hRejoin ms' fs' bs' as' ts' m' hml' hfl' hbl' hal' htl' hm'
      exact hFailTop ws' m' hwl' hmw')
    (fun ms' fs' bs' as' ts' m' hyps hml' hfl' hbl' hal' htl' hm' hParse hUns => by
      have ⟨ws', hwl', hmw'⟩ := hRejoin ms' fs' bs' as' ts' m' hml' hfl' hbl' hal' htl' hm'
      exact hQ 1#64 ws' m' (Or.inr rfl) hwl' hmw' (fun _ => ⟨nVarsBv.toNat, hyps, hParse, hUns⟩))
  rw [← htpEq, ← hapEq, ← hbpEq, ← hfpEq] at hAfter
  exact hAfter

/-! ## 4. Top-Level Byte-Buffer Bridge: `lia_check_bytes_wp` -/

/-- WP soundness of `lia_check_bytes(prob, plen, cert, clen, work, wlen)`. -/
public theorem lia_check_bytes_wp (Γ : Env)
    (hFast : Γ.Has "lia_check_fast" liaCheckWordsSpec)
    (hBn : Γ.Has "lia_check_bn" liaCheckWordsSpec) :
    ∀ xs m Q X, liaCheckBytesSpec xs m Q X → Func.wp Γ lia_check_bytes_body xs m Q X := by
  rintro ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ m Q X
    ⟨pb, cb, R, hpl, hcl, hpbLt, hcbLt, hwlLt, hm, hQ⟩
  have hRetFail : wp Γ Q X (Expr.ret (Arg.imm (t := i64) 0, ())) m := by
    rw [wp_ret]; exact hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  dsimp only [Func.wp, lia_check_bytes_body]
  refine wp_step_and_i64 (wp_jnz_ne (fun _ => hRetFail) fun hp7 =>
    wp_step_and_i64 (wp_jnz_ne (fun _ => hRetFail) fun hc7 =>
      wp_step_lshr_i64 (wp_step_lshr_i64 (wp_step_lshr_i64
        (wp_jnz_ult (fun _ => hRetFail) fun hc4 => ?_)))))
  dsimp only [Arg.val] at hp7 hc7 hc4 ⊢
  have hplMod : pb.length % 8 = 0 := hpl ▸ toNat_mod8_of_and7 plen hp7
  have hclMod : cb.length % 8 = 0 := hcl ▸ toNat_mod8_of_and7 clen hc7
  obtain ⟨ps, hpsLen, hpsB⟩ := exists_words64 (pb.length / 8) pb (eq_mul_div8 hplMod)
  obtain ⟨cs, hcsLen, hcsB⟩ := exists_words64 (cb.length / 8) cb (eq_mul_div8 hclMod)
  have hpwNat : (plen >>> 3).toNat = ps.length := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hpl, hpsLen]
  have hcwNat : (clen >>> 3).toNat = cs.length := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hcl, hcsLen]
  have hwwNat : (wlen >>> 3).toNat = wlen.toNat / 8 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hcs4 : 4 ≤ cs.length := hcwNat ▸ hc4
  have hps8 : 8 * ps.length ≤ 2 ^ 64 := mul8_le_pow64_of_div8 hpsLen hpbLt
  have hcs8 : 8 * cs.length ≤ 2 ^ 64 := mul8_le_pow64_of_div8 hcsLen hcbLt
  have hmCert : (array64 cert cs ⋆ (bytes prob pb ⋆ region work wlen.toNat ⋆ R)) m := by
    rw [array64_eq_bytes_lia cert cs hcs8, hcsB]; exact sep3_2 hm
  have hCall : ∀ (fn : String), Γ.Has fn liaCheckWordsSpec →
      wp Γ Q X
        (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) fn
          (Arg.var prob, Arg.var (plen >>> 3), Arg.var cert,
            Arg.var (clen >>> 3), Arg.var work, Arg.var (wlen >>> 3), ())
          fun r => Expr.ret (Arg.var r.fst, ())) m := by
    intro fn hFn
    obtain ⟨ws, wtail, hwsLen, hwtLen, hmw1⟩ :=
      region_to_array64_tail work wlen.toNat hwlLt (sep3_3 hm)
    have hmArr : (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws ⋆
        (bytes (work + BitVec.ofNat 64 (8 * (wlen.toNat / 8))) wtail ⋆ R)) m := by
      rw [array64_eq_bytes_lia prob ps hps8, hpsB, array64_eq_bytes_lia cert cs hcs8, hcsB]
      fperm hmw1
    refine call_step hFn ?_
    dsimp only [liaCheckWordsSpec, vals, Tup.map, Arg.val]
    refine ⟨ps, cs, ws, bytes (work + BitVec.ofNat 64 (8 * (wlen.toNat / 8))) wtail ⋆ R,
      hpwNat, hcwNat, hwwNat.trans hwsLen.symm,
      div8_lt_pow58 hpsLen hpbLt, div8_lt_pow58 hcsLen hcbLt,
      div8_lt_pow58 hwsLen hwlLt, hmArr, ?_⟩
    intro ret ws' m' hret hwl' hm' hok
    rw [wp_ret]
    refine hQ ret m' hret ?_ fun hr1 => ?_
    · rw [array64_eq_bytes_lia prob ps hps8, hpsB,
        array64_eq_bytes_lia cert cs hcs8, hcsB] at hm'
      have h1 := array64_tail_to_region work wlen.toNat hwlLt ws' wtail
        (hwl'.trans hwsLen) hwtLen (by fperm hm')
      fperm h1
    · have ⟨nVars, hyps, hParse, hUns⟩ := hok hr1
      exact ⟨ps, nVars, hyps, hpsB, hParse, hUns⟩
  refine wp_load_imm 0 (Nat.lt_of_lt_of_le (by decide) hcs4) hmCert ?_
  refine wp_jnz_ne (fun _ => hRetFail) fun _ => ?_
  refine wp_load_imm 1 (Nat.lt_of_lt_of_le (by decide) hcs4) hmCert ?_
  refine wp_jnz_eq (fun _ => hCall "lia_check_fast" hFast) fun _ =>
    wp_jnz_eq (fun _ => hCall "lia_check_bn" hBn) fun _ => hRetFail

end LeanQbe.T.Examples.GrindCheckers.Cutsat
