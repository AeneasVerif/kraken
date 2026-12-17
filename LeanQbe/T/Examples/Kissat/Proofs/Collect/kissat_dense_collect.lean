/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_dense_collect` (`Proofs.Collect.kissat_dense_collect`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat`, `BitVec` & `O(1)` Head-Step Micro-Kit -/

private theorem dc_lt_add3 {r n : Nat} (h : r + 3 ≤ n) : r < n :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) h

private theorem dc_add1_lt_add3 {r n : Nat} (h : r + 3 ≤ n) : r + 1 < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) r) h

private theorem dc_add2_lt_add3 {r n : Nat} (h : r + 3 ≤ n) : r + 2 < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) r) h

private theorem dc_le_add3 {a b : Nat} : a ≤ a + 3 + b :=
  Nat.le_trans (Nat.le_add_right a 3) (Nat.le_add_right _ _)

private theorem dc_lt_add3_add {a b : Nat} : a < a + 3 + b :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) (Nat.le_add_right _ _)

private theorem dc_sub_lt_sub {n a b : Nat} (hab : a < b) (hbn : b ≤ n) : n - b < n - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hab hbn) hab

private theorem dc_ofNat_succ (w k : Nat) :
    BitVec.ofNat w k + 1 = BitVec.ofNat w (k + 1) :=
  (BitVec.ofNat_add k 1).symm

private theorem dc_mul4_ofNat (k : Nat) : BitVec.ofNat 64 k * 4#64 = BitVec.ofNat 64 (4 * k) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm, Nat.mul_mod_mod])

private theorem dc_bv64_trunc32_ofNat {n : Nat} (h : n < 2 ^ 64) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h])

private theorem dc_bv32_zext64_ofNat {n : Nat} (h : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by
    rw [Common.bv32_setWidth64_toNat, bv32_ofNat_toNat h,
      bv64_ofNat_toNat (Nat.lt_trans h (by decide))])

private theorem dc_bv64_add3_zext (dst : Nat) (szw : BitVec 32) :
    BitVec.ofNat 64 dst + 3 + BitVec.setWidth 64 szw = BitVec.ofNat 64 (dst + 3 + szw.toNat) :=
  have h64 : BitVec.setWidth 64 szw = BitVec.ofNat 64 szw.toNat :=
    BitVec.eq_of_toNat_eq (by
      rw [Common.bv32_setWidth64_toNat, bv64_ofNat_toNat (Nat.lt_trans szw.isLt (by decide))])
  by rw [h64]; change BitVec.ofNat 64 dst + BitVec.ofNat 64 3 + BitVec.ofNat 64 szw.toNat = _
     rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]

private theorem dc_set3_ne {ar : List (BitVec 32)} {dst i : Nat} {a b c : BitVec 32}
    (h : i < dst ∨ dst + 3 ≤ i) :
    (((ar.set dst a).set (dst + 1) b).set (dst + 2) c)[i]? = ar[i]? := by
  have hne : ∀ k < 3, dst + k ≠ i := fun k hk => h.elim
    (fun hi => Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right dst k)))
    (fun hi => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk dst) hi))
  rw [List.getElem?_set_ne (hne 2 (by decide)), List.getElem?_set_ne (hne 1 (by decide)),
    List.getElem?_set_ne (by simpa only [Nat.add_zero] using hne 0 (by decide))]

private theorem sep_focus2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by
  rw [Std.ExtHashMap.sep_comm A B, Std.ExtHashMap.sep_assoc] at h; exact h

private theorem sep_unfocus2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by
  rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm B A] at h; exact h

private theorem dc_ld_hdr {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat} {val : BitVec 64}
    {k : Val i64 → Expr Val Cont []} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, Std.ExtHashMap.sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)

private theorem dc_st_hdr {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat} {v0 : BitVec 64}
    {v : Arg Val i64} {k : Expr Val Cont []} (hoff : off + 8 ≤ 1152)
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
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, Std.ExtHashMap.sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, Std.ExtHashMap.sep_assoc]; exact hm'

private theorem dc_ld_ar {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {P Qr : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {k : BitVec 32 → Expr Val Cont []} (hn : idx = BitVec.ofNat 64 n) (hlt : n < xs.length)
    (hm : (P ⋆ array (t := i32) base xs ⋆ Qr) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p =>
      .load i32 (.var p.fst) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx * 4#64) rfl rfl <|
    wp_load_array (t := i32) (by decide)
      (show base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) by rw [hn, dc_mul4_ofNat])
      hlt (sep_focus2 hm) hk

private theorem dc_st_ar {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {P Qr : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {v : Arg Val i32} {k : Expr Val Cont []} (hn : idx = BitVec.ofNat 64 n) (hlt : n < xs.length)
    (hm : (P ⋆ array (t := i32) base xs ⋆ Qr) m)
    (hk : ∀ m', (P ⋆ array (t := i32) base (xs.set n v.val) ⋆ Qr) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p =>
      .store (t := i32) v (.var p.fst) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx * 4#64) rfl rfl <|
    wp_store_array (t := i32) (by decide)
      (show base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) by rw [hn, dc_mul4_ofNat])
      hlt (sep_focus2 hm) fun m' hm' => hk m' (sep_unfocus2 hm')

private theorem dc_addr_add3_zext {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {idx k : Nat} {k' : BitVec 32} (hk : k' = BitVec.ofNat 32 k)
    (hlt32 : k < 2 ^ 32) {K : Tup Val [i64] → Expr Val Cont []}
    (h : wp Γ Q X (K (base + BitVec.ofNat 64 (4 * (idx + 3 + k)), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 idx), .imm 3#64, ())) fun p1 =>
      .let_ (Op.mk (.zext 32 64) (.var k', ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var p1.fst, .var p2.fst, ())) fun p3 =>
      .let_ (Op.mk (.mul i64) (.var p3.fst, .imm 4#64, ())) fun p4 =>
      .let_ (Op.mk (.add i64) (.var base, .var p4.fst, ())) K) m :=
  head_wp_add (va := BitVec.ofNat 64 idx) (vb := 3#64) rfl rfl <|
    head_wp_zext (va := k') rfl (by decide) <|
    head_wp_add (va := BitVec.ofNat 64 idx + 3#64) (vb := k'.setWidth 64) rfl rfl <|
    head_wp_mul (va := BitVec.ofNat 64 idx + 3#64 + k'.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := (BitVec.ofNat 64 idx + 3#64 + k'.setWidth 64) * 4#64)
      rfl rfl <| by
        rw [hk, dc_bv32_zext64_ofNat hlt32]
        change wp Γ Q X (K (base +
          (BitVec.ofNat 64 idx + BitVec.ofNat 64 3 + BitVec.ofNat 64 k) * 4#64, ())) m
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, dc_mul4_ofNat]; exact h

private theorem dc_jnz_ult {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64} {n : Nat}
    {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont []}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem dc_jnz_ugt_false {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64} {n : Nat}
    {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont []}
    (hle : a.val.toNat ≤ b.val.toNat) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => absurd (of_decide_eq_true ht) (Nat.not_lt.mpr hle)) (fun _ => hF)

private theorem dc_jnz_ule_false {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64} {n : Nat}
    {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont []}
    (hlt : b.val.toNat < a.val.toNat) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
    (fun ht => absurd (of_decide_eq_true ht) (Nat.not_le.mpr hlt)) (fun _ => hF)

private theorem dc_jnz_ne {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64} {n : Nat}
    {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont []}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem dc_jnz_eq {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64} {n : Nat}
    {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont []}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

/-! ## 1. Compaction Prefix Invariant & Pure Arena Lemmas -/

private noncomputable abbrev dcFinalHdr (h : FullHdr) (dst fred ni nr : Nat) : FullHdr :=
  ((((h.set_arena_len (BitVec.ofNat 64 dst)).set_arena_garbage 0#64).set_first_reducible
    (BitVec.ofNat 64 fred)).set_num_irred (BitVec.ofNat 64 ni)).set_num_redundant
    (BitVec.ofNat 64 nr)

private abbrev DcLoopMem (hp : BitVec 64) (h : FullHdr) (ar ll : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ (array (t := i32) h.last_learned ll ⋆ R)

private def DenseCompPrefix (P : Prop) (F_cur : List (List Nat)) (cv dst : Nat)
    (ar : List (BitVec 32)) : Prop :=
  ArenaClausesInv F_cur cv dst ar ∧
  (∀ r ∈ arenaClauseRefs ar dst,
    arenaClauseGarb ar r = false ∧ (arenaHdr ar r &&& 0x00800000#32) = 0#32) ∧
  ArenaVarsNodup dst ar ∧
  (P → Arena.arenaLargeSrchOk (arenaClauseRefs ar dst) ar)

private theorem denseCompPrefix_zero {P : Prop} {F_cur : List (List Nat)} {cv : Nat}
    {ar : List (BitVec 32)} : DenseCompPrefix P F_cur cv 0 ar :=
  have hnil : ∀ r, r ∉ arenaClauseRefs ar 0 := fun _ h => List.not_mem_nil h
  ⟨⟨Or.inl rfl, fun r h => absurd h (hnil r), fun r h => absurd h (hnil r),
    fun r h => absurd h (hnil r), fun r h => absurd h (hnil r)⟩,
   fun r h => absurd h (hnil r), fun r h => absurd h (hnil r), fun _ r h => absurd h (hnil r)⟩

private theorem dc_arenaSkipShrk_extend {ar ar' : List (BitVec 32)} {alen1 alen2 t : Nat}
    (hle : alen1 ≤ alen2) (ht : t < alen1) (hsent : ar[t]? = some 0xFFFFFFFF#32)
    (hpre : ∀ i < alen1, ar'[i]? = ar[i]?) :
    ∀ {f1 f2 p : Nat}, p ≤ t → t - p < f1 → t - p < f2 →
      arenaSkipShrk ar' alen2 p f2 = arenaSkipShrk ar alen1 p f1 := by
  intro f1; induction f1 with
  | zero => intro _ _ _ hf1 _; exact absurd hf1 (Nat.not_lt_zero _)
  | succ f1 ih =>
    intro f2; cases f2 with
    | zero => intro _ _ _ hf2; exact absurd hf2 (Nat.not_lt_zero _)
    | succ f2 =>
      intro p hpt hf1 hf2
      have hp1 : p < alen1 := Nat.lt_of_le_of_lt hpt ht
      have hp2 : p < alen2 := Nat.lt_of_lt_of_le hp1 hle
      unfold arenaSkipShrk; simp only [hp1, hp2, ↓reduceIte, hpre p hp1]
      by_cases hne : ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
      · rw [ite_eq_left hne, ite_eq_left hne]
        have hplt : p < t := Nat.lt_of_le_of_ne hpt fun he => by subst he; simp [hsent] at hne
        have hsub := Nat.sub_lt_sub_left hplt (Nat.lt_succ_self p)
        exact ih (Nat.succ_le_of_lt hplt)
          (Nat.lt_of_lt_of_le hsub (Nat.le_of_lt_succ hf1))
          (Nat.lt_of_lt_of_le hsub (Nat.le_of_lt_succ hf2))
      · rw [ite_eq_right hne, ite_eq_right hne]

private theorem dc_arenaNextOff_extend {F_cur : List (List Nat)} {cv alen1 alen2 : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv alen1 ar) (hle : alen1 ≤ alen2)
    (hpre : ∀ i < alen1, ar'[i]? = ar[i]?) :
    ∀ r ∈ arenaClauseRefs ar alen1, arenaNextOff ar' alen2 r = arenaNextOff ar alen1 r := by
  intro r hr
  have hwf := ha.refs_wf r hr
  have hfit : r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ alen1 := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
  have hsz_eq : (ar'[r + 2]?.getD 0#32).toNat = (ar[r + 2]?.getD 0#32).toNat := by
    rw [hpre (r + 2) (dc_add2_lt_add3 hwf.1)]
  unfold arenaNextOff
  rw [ite_eq_right (Nat.not_lt.mpr hwf.1), ite_eq_right (Nat.not_lt.mpr (Nat.le_trans hwf.1 hle)),
    hsz_eq, ite_eq_right (Nat.not_lt.mpr hfit),
    ite_eq_right (Nat.not_lt.mpr (Nat.le_trans hfit hle)), hpre r (dc_lt_add3 hwf.1)]
  by_cases hsh : (ar[r]?.getD 0#32 &&& 0x00800000#32) = 0#32
  · simp [hsh]
  · simp only [hsh, ↓reduceIte, ne_eq, not_false_eq_true]
    obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh
    exact dc_arenaSkipShrk_extend hle ht2 hsent hpre ht1
      (Nat.sub_lt_sub_right ht1 ht2) (Nat.sub_lt_sub_right ht1 (Nat.lt_of_lt_of_le ht2 hle))

private theorem dc_arenaNextOff_end {ar' : List (BitVec 32)} {dst sz : Nat}
    (hnoshrk : (ar'[dst]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hsz : (ar'[dst + 2]?.getD 0#32).toNat = sz) :
    arenaNextOff ar' (dst + 3 + sz) dst = dst + 3 + sz := by
  unfold arenaNextOff
  simp only [Nat.not_lt.mpr (Nat.le_add_right (dst + 3) sz), ↓reduceIte, hsz,
    Nat.lt_irrefl, hnoshrk, ne_eq, not_true_eq_false]

private theorem dc_arenaClauseRefs_append {F_cur : List (List Nat)} {cv dst new_sz : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv dst ar)
    (hhold : ∀ i < dst, ar'[i]? = ar[i]?)
    (hnoshrk : (ar'[dst]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hsz : (ar'[dst + 2]?.getD 0#32).toNat = new_sz) :
    arenaClauseRefs ar' (dst + 3 + new_sz) = arenaClauseRefs ar dst ++ [dst] := by
  have hnxt_hold := dc_arenaNextOff_extend ha (alen2 := dst + 3 + new_sz) dc_le_add3 hhold
  have hnxt_d := dc_arenaNextOff_end hnoshrk hsz
  have hnot3 : ∀ x, ¬ (x + 3 ≤ x) := fun _ =>
    Nat.not_le.mpr (Nat.lt_add_of_pos_right (by decide : 0 < 3))
  have hbase : ∀ f, arenaScanRefs ar' (dst + 3 + new_sz) dst (f + (3 + new_sz)) =
      arenaScanRefs ar dst dst f ++ [dst] := fun f => by
    have h0 : arenaScanRefs ar dst dst f = [] := by
      cases f with | zero => rfl | succ _ => simp only [arenaScanRefs, hnot3, ↓reduceIte]
    rw [h0, List.nil_append,
      show f + (3 + new_sz) = (f + (2 + new_sz)) + 1 from congrArg (f + ·) (Nat.succ_add 2 new_sz)]
    simp only [arenaScanRefs, Nat.le_add_right, ↓reduceIte, hnxt_d]
    rw [show f + (2 + new_sz) = (f + (1 + new_sz)) + 1 from
      congrArg (f + ·) (Nat.succ_add 1 new_sz)]
    simp only [arenaScanRefs, hnot3, ↓reduceIte]
  have go : ∀ fuel pos, dst - pos ≤ fuel →
      (pos = dst ∨ (pos + 3 ≤ dst ∧ pos ∈ arenaClauseRefs ar dst)) →
      arenaScanRefs ar' (dst + 3 + new_sz) pos (fuel + (3 + new_sz)) =
        arenaScanRefs ar dst pos fuel ++ [dst] := by
    intro fuel; induction fuel with
    | zero =>
      intro pos hf hpos; rcases hpos with rfl | ⟨hp3, _⟩
      · exact hbase 0
      · exact absurd (dc_lt_add3 hp3)
          (Nat.not_lt.mpr (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hf)))
    | succ f ih =>
      intro pos hf hpos; rcases hpos with rfl | ⟨hp3, hmem⟩
      · exact hbase (f + 1)
      · have hb := (arenaNextOff_bounds (ar := ar) (alen := dst) hp3).1
        rw [Nat.add_right_comm f 1 (3 + new_sz), arenaScanRefs.eq_2, arenaScanRefs.eq_2]
        simp only [Nat.le_trans hp3 dc_le_add3, hp3, ↓reduceIte, hnxt_hold pos hmem,
          List.cons_append]
        refine congrArg (pos :: ·) (ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
          (Nat.sub_lt_sub_left (dc_lt_add3 hp3) (dc_lt_add3 hb)) hf)) ?_)
        exact (arenaClauseRefs_next_mem ha hmem).imp id fun hm => ⟨(ha.refs_wf _ hm).1, hm⟩
  rcases ha.len_ok with rfl | h3
  · simpa only [arenaClauseRefs, Nat.zero_add] using go 0 0 (Nat.le_refl _) (Or.inl rfl)
  · have h0_mem := arenaClauseRefs_zero_mem ha (Nat.lt_of_lt_of_le (by decide : 0 < 3) h3)
    have hgo := go dst 0 (Nat.le_refl _) (Or.inr ⟨Nat.zero_add 3 ▸ h3, h0_mem⟩)
    exact (congrArg (arenaScanRefs ar' (dst + 3 + new_sz) 0) (Nat.add_assoc dst 3 new_sz)).trans hgo

private theorem dc_lastLearnedWf_of_all_sentinel {alen : Nat} {ar ll : List (BitVec 32)}
    (h : ∀ j < 16, ll[j]? = some 0xFFFFFFFF#32) : LastLearnedWf alen ar ll :=
  fun i hi => Or.inl (by rw [h i (Nat.lt_trans hi (by decide)), Option.getD_some])

private theorem bv32_clear_shrk_bits (hdr : BitVec 32) :
    ((hdr &&& ~~~0x00800000#32) &&& 0x00800000#32) = 0#32 ∧
    ((hdr &&& ~~~0x00800000#32) &&& 0x00080000#32) = (hdr &&& 0x00080000#32) :=
  ⟨by rw [BitVec.and_assoc,
        show (~~~0x00800000#32 &&& 0x00800000#32 : BitVec 32) = 0#32 from rfl, BitVec.and_zero],
   by rw [BitVec.and_assoc,
        show (~~~0x00800000#32 &&& 0x00080000#32 : BitVec 32) = 0x00080000#32 from rfl]⟩

private theorem denseCompPrefix_append {P : Prop} {F_cur : List (List Nat)} {cv dst sz : Nat}
    {ar ar' : List (BitVec 32)} (hcmp : DenseCompPrefix P F_cur cv dst ar) (hsz3 : 3 ≤ sz)
    (hlen : dst ≤ ar.length) (hlen' : dst + 3 + sz ≤ ar'.length)
    (hhold : ∀ i < dst, ar'[i]? = ar[i]?)
    (hnoshrk : (ar'[dst]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hnogarb : (ar'[dst]?.getD 0#32 &&& 0x00080000#32) = 0#32)
    (hsz : (ar'[dst + 2]?.getD 0#32).toNat = sz)
    (hlits_lt : ∀ j < sz, (ar'[dst + 3 + j]?.getD 0#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((ar'.drop (dst + 3)).take sz).map BitVec.toNat)))
    (hnodup_new : ((((ar'.drop (dst + 3)).take sz).map BitVec.toNat).map (· / 2)).Nodup)
    (hsrch_new : P → 2 ≤ (ar'[dst + 1]?.getD 0#32).toNat ∧
      (ar'[dst + 1]?.getD 0#32).toNat < sz) :
    DenseCompPrefix P F_cur cv (dst + 3 + sz) ar' := by
  rcases hcmp with ⟨hca, hnsg, hnd, hsrch⟩
  have hnxt_hold := dc_arenaNextOff_extend hca (alen2 := dst + 3 + sz) dc_le_add3 hhold
  have hrefs := dc_arenaClauseRefs_append hca hhold hnoshrk hsz
  have hmem_split : ∀ {r}, r ∈ arenaClauseRefs ar' (dst + 3 + sz) →
      r ∈ arenaClauseRefs ar dst ∨ r = dst := fun hr => by
    rwa [hrefs, List.mem_append, List.mem_singleton] at hr
  have hold_cl : ∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧ arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := fun r hr => by
    have hwf := hca.refs_wf r hr
    have hfitr : r + 3 + arenaClauseSize ar r ≤ dst := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
    have hszr : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; rw [hhold (r + 2) (dc_add2_lt_add3 hwf.1)]
    refine ⟨hszr, by unfold arenaClauseGarb arenaHdr; rw [hhold r (dc_lt_add3 hwf.1)],
      arenaClauseLits_eq_of_hold (Nat.le_trans hfitr hlen)
        (hszr.symm ▸ Nat.le_trans hfitr (Nat.le_trans dc_le_add3 hlen')) hszr
        fun j hj => hhold (r + 3 + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (r + 3)) hfitr)⟩
  have hno_new : ∀ r ∈ arenaClauseRefs ar' (dst + 3 + sz),
      arenaClauseGarb ar' r = false ∧ (arenaHdr ar' r &&& 0x00800000#32) = 0#32 := fun r hr => by
    rcases hmem_split hr with hr | rfl
    · have h0 := hhold r (dc_lt_add3 (hca.refs_wf r hr).1)
      have ho := hnsg r hr
      exact ⟨by unfold arenaClauseGarb arenaHdr; rw [h0]; exact ho.1,
        by unfold arenaHdr; rw [h0]; exact ho.2⟩
    · exact ⟨by unfold arenaClauseGarb arenaHdr; simp [hnogarb], hnoshrk⟩
  have hsz_dst : arenaClauseSize ar' dst = sz := hsz
  have hnew_lits : arenaClauseLits ar' dst = ((ar'.drop (dst + 3)).take sz).map BitVec.toNat := by
    unfold arenaClauseLits; rw [hsz_dst]
  have ha' : ArenaClausesInv F_cur cv (dst + 3 + sz) ar' := by
    refine ⟨Or.inr (Nat.le_trans (Nat.le_add_left 3 dst) (Nat.le_add_right _ _)), ?_,
      fun r hr hsh => absurd (hno_new r hr).2 hsh, ?_, ?_⟩
    · intro r hr; rcases hmem_split hr with hr | rfl
      · have hwf := hca.refs_wf r hr; rw [hnxt_hold r hr, (hold_cl r hr).1]
        exact ⟨Nat.le_trans hwf.1 dc_le_add3, hwf.2.1, hwf.2.2.1,
          Nat.le_trans hwf.2.2.2.1 dc_le_add3,
          Or.inr (Nat.le_trans (Nat.add_le_add_right hwf.2.2.2.1 3) (Nat.le_add_right _ _))⟩
      · rw [dc_arenaNextOff_end hnoshrk hsz, hsz_dst]
        exact ⟨Nat.le_add_right _ _, hsz3, Nat.le_refl _, Nat.le_refl _, Or.inl rfl⟩
    · intro r hr hng l hl; rcases hmem_split hr with hr | rfl
      · rw [(hold_cl r hr).2.1] at hng; rw [(hold_cl r hr).2.2] at hl
        exact hca.lits_lt r hr hng l hl
      · obtain ⟨j, hj, rfl⟩ := (arenaClauseLits_mem_iff (hsz_dst.symm ▸ hlen')).mp hl
        exact hlits_lt j (hsz_dst ▸ hj)
    · intro r hr hng; rcases hmem_split hr with hr | rfl
      · rw [(hold_cl r hr).2.1] at hng; rw [(hold_cl r hr).2.2]; exact hca.entails r hr hng
      · rw [hnew_lits]; exact hent
  refine ⟨ha', hno_new, fun r hr _ => ?_, fun hP r hr hng => ?_⟩
  · rcases hmem_split hr with hr | rfl
    · rw [(hold_cl r hr).2.2]; exact hnd r hr (hnsg r hr).1
    · rw [hnew_lits]; exact hnodup_new
  · rcases hmem_split hr with hr | rfl
    · have hwf := hca.refs_wf r hr
      rw [hhold r (dc_lt_add3 hwf.1)] at hng
      rw [hhold (r + 1) (dc_add1_lt_add3 hwf.1), hhold (r + 2) (dc_add2_lt_add3 hwf.1)]
      exact hsrch hP r hr hng
    · rw [hsz]; exact hsrch_new hP

private theorem denseCompPrefix_copy_step {P : Prop} {F_cur : List (List Nat)}
    {cv dst src sz : Nat} {ar0 ar ar1 : List (BitVec 32)} {alen cap : Nat} {nhdr szw : BitVec 32}
    (ha0 : ArenaClausesInv F_cur cv alen ar0) (hnd0 : ArenaVarsNodup alen ar0)
    (hsrc_mem : src ∈ arenaClauseRefs ar0 alen) (hgarb0 : arenaClauseGarb ar0 src = false)
    (hsrch0 : P → Arena.arenaLargeSrchOk (arenaClauseRefs ar0 alen) ar0)
    (hcmp : DenseCompPrefix P F_cur cv dst ar) (hsz3 : 3 ≤ sz)
    (hsz_vs : sz = arenaClauseSize ar0 src) (hds : dst ≤ src) (hal : alen ≤ cap)
    (har_len : ar.length = cap) (har1_len : ar1.length = cap) (har0_len : ar0.length = cap)
    (hpre1 : ∀ i < dst, ar1[i]? = ar[i]?) (h01 : ar1[dst]? = some nhdr)
    (h11 : ar1[dst + 1]? = ar0[src + 1]?)
    (hshrk0 : (nhdr &&& 0x00800000#32) = 0#32) (hng0 : (nhdr &&& 0x00080000#32) = 0#32)
    (h21 : ar1[dst + 2]? = some szw) (hszw_eq : szw.toNat = sz)
    (hlits1 : ∀ j < sz, ar1[dst + 3 + j]? = ar0[src + 3 + j]?) :
    DenseCompPrefix P F_cur cv (dst + 3 + sz) ar1 := by
  have hwf0 := ha0.refs_wf src hsrc_mem
  have hfit0 : src + 3 + sz ≤ alen := hsz_vs.symm ▸ Nat.le_trans hwf0.2.2.1 hwf0.2.2.2.1
  have hbd_src : src + 3 + sz ≤ ar0.length := har0_len.symm ▸ Nat.le_trans hfit0 hal
  have hbd_dst : dst + 3 + sz ≤ ar1.length := har1_len.symm ▸ Nat.le_trans
    (Nat.add_le_add_right (Nat.add_le_add_right hds 3) sz) (Nat.le_trans hfit0 hal)
  have hdst_ar : dst ≤ ar.length := har_len.symm ▸ Nat.le_trans dc_le_add3 (har1_len ▸ hbd_dst)
  have hleq : ((ar1.drop (dst + 3)).take sz).map BitVec.toNat = arenaClauseLits ar0 src := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take, List.length_drop, arenaClauseLits, ← hsz_vs]
      rw [Nat.min_eq_left (Nat.le_sub_of_add_le' hbd_dst),
        Nat.min_eq_left (Nat.le_sub_of_add_le' hbd_src)]
    · intro j hj1 _
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop, arenaClauseLits]
      have hj_sz : j < sz := by
        simp only [List.length_map, List.length_take, List.length_drop] at hj1
        exact Nat.lt_of_lt_of_le hj1 (Nat.min_le_left _ _)
      have hja := hlits1 j hj_sz
      rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_sz _) hbd_dst),
        List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_sz _) hbd_src)] at hja
      exact congrArg BitVec.toNat (Option.some.inj hja)
  refine denseCompPrefix_append hcmp hsz3 hdst_ar hbd_dst hpre1
    (by rw [h01, Option.getD_some]; exact hshrk0) (by rw [h01, Option.getD_some]; exact hng0)
    (by rw [h21, Option.getD_some]; exact hszw_eq)
    (fun j hj => by
      rw [hlits1 j hj]
      exact ha0.lits_lt src hsrc_mem hgarb0 _
        ((arenaClauseLits_mem_iff (hsz_vs ▸ hbd_src)).mpr ⟨j, hsz_vs ▸ hj, rfl⟩))
    (by rw [hleq]; exact ha0.entails src hsrc_mem hgarb0)
    (by rw [hleq]; exact hnd0 src hsrc_mem hgarb0)
    (fun hP => by rw [h11, hsz_vs]; exact hsrch0 hP src hsrc_mem hgarb0)

private def CopyLoopPure (alen acap src dst : Nat) (ar ar0 : List (BitVec 32))
    (nhdr szw : BitVec 32) (k : Nat) (arK : List (BitVec 32)) : Prop :=
  k ≤ szw.toNat ∧ arK.length = acap ∧
  (∀ i < dst, arK[i]? = ar[i]?) ∧
  (∀ i, dst + 3 + k ≤ i → i < alen → arK[i]? = ar[i]?) ∧
  (∀ i, src + 3 + k ≤ i → i < alen → arK[i]? = ar0[i]?) ∧
  arK[dst]? = some nhdr ∧ arK[dst + 1]? = ar0[src + 1]? ∧ arK[dst + 2]? = some szw ∧
  (∀ j < k, arK[dst + 3 + j]? = ar0[src + 3 + j]?)

private theorem dc_copy_init_pure {alen acap src dst : Nat} {ar ar0 : List (BitVec 32)}
    {nhdr szw : BitVec 32} (hds : dst ≤ src) (hsrc3 : src + 3 ≤ alen)
    (hdst3_len : dst + 3 ≤ ar.length) (har_len : ar.length = acap)
    (hsrc1 : src + 1 < ar.length) (hsuf : ∀ i, src ≤ i → i < alen → ar[i]? = ar0[i]?) :
    CopyLoopPure alen acap src dst ar ar0 nhdr szw 0
      (((ar.set dst nhdr).set (dst + 1) (ar[src + 1]'hsrc1)).set (dst + 2) szw) := by
  refine ⟨Nat.zero_le _, by simp only [List.length_set, har_len],
    fun i hi => dc_set3_ne (.inl hi), fun i hi1 _ => dc_set3_ne (.inr hi1),
    fun i hi1 hi2 => (dc_set3_ne (.inr (Nat.le_trans (Nat.add_le_add_right hds 3) hi1))).trans
      (hsuf i (Nat.le_trans (Nat.le_add_right src 3) hi1) hi2), ?_, ?_, ?_,
    fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide : 0 < 2))),
      List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self dst)),
      List.getElem?_set_self (dc_lt_add3 hdst3_len)]
  · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self (dst + 1))),
      List.getElem?_set_self (by simp only [List.length_set]; exact dc_add1_lt_add3 hdst3_len),
      ← List.getElem?_eq_getElem]
    exact hsuf (src + 1) (Nat.le_succ src) (dc_add1_lt_add3 hsrc3)
  · rw [List.getElem?_set_self (by simp only [List.length_set]; exact dc_add2_lt_add3 hdst3_len)]

private theorem dc_copy_step_pure {alen acap src dst k : Nat} {ar ar0 arK : List (BitVec 32)}
    {nhdr szw : BitVec 32} (hds : dst ≤ src) (hk_lt : k < szw.toNat)
    (hsrc_al' : src + 3 + k < alen) (hsrc_lt' : src + 3 + k < arK.length)
    (hdst_lt' : dst + 3 + k < arK.length)
    (hp : CopyLoopPure alen acap src dst ar ar0 nhdr szw k arK) :
    CopyLoopPure alen acap src dst ar ar0 nhdr szw (k + 1)
      (arK.set (dst + 3 + k) (arK[src + 3 + k]'hsrc_lt')) := by
  rcases hp with ⟨_, harK_len, hpreK, houtK, hsufK, h0K, h1K, h2K, hlitsK⟩
  have hl_eq : arK[src + 3 + k]? = ar0[src + 3 + k]? := hsufK _ (Nat.le_refl _) hsrc_al'
  have hne_hdr : ∀ c < 3, dst + 3 + k ≠ dst + c := fun c hc =>
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc dst) (Nat.le_add_right _ _))
  refine ⟨Nat.succ_le_of_lt hk_lt, List.length_set.trans harK_len,
    fun i hi => by
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi dc_le_add3))]; exact hpreK i hi,
    fun i hi1 hi2 => by
      rw [List.getElem?_set_ne (Nat.ne_of_lt
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self (dst + 3 + k)) hi1))]
      exact houtK i (Nat.le_trans (Nat.le_succ (dst + 3 + k)) hi1) hi2,
    fun i hi1 hi2 => by
      rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hds 3) k)
          (Nat.lt_succ_self (src + 3 + k))) hi1))]
      exact hsufK i (Nat.le_trans (Nat.le_succ (src + 3 + k)) hi1) hi2,
    by rw [List.getElem?_set_ne (by simpa only [Nat.add_zero] using hne_hdr 0 (by decide))]
       exact h0K,
    by rw [List.getElem?_set_ne (hne_hdr 1 (by decide))]; exact h1K,
    by rw [List.getElem?_set_ne (hne_hdr 2 (by decide))]; exact h2K, fun j hj => ?_⟩
  by_cases hjk : j = k
  · subst hjk; rw [List.getElem?_set_self hdst_lt', List.getElem?_eq_getElem hsrc_lt'] at *
    exact hl_eq
  · have hjlt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjk
    rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hjlt (dst + 3)))]
    exact hlitsK j hjlt

private theorem dc_finish {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {dst fred ni nr : Nat} {ar llL : List (BitVec 32)}
    {mL : Mem 64} {Q : Tup Val [] → Mem 64 → Prop}
    (hac_b : h.arena_cap.toNat < 2 ^ 30) (hdst_le : dst ≤ h.arena_cap.toNat)
    (har_len : ar.length = h.arena_cap.toNat) (hllL_len : llL.length = 16)
    (hcmp : DenseCompPrefix
      (Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena)
      F_cur h.cur_vars.toNat dst ar)
    (hfr_ok : FirstReducibleOk dst (BitVec.ofNat 64 fred) ar)
    (hdone : ∀ i < 16, llL[i]? = some 0xFFFFFFFF#32)
    (hmL : (Eq ((dcFinalHdr h dst fred ni nr).At hp) ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.last_learned llL ⋆ R) mL)
    (hQ : ∀ (alen' fred' ni' nr' : BitVec 64) (ar' ll' : List (BitVec 32)) (m' : Mem 64),
      let h' := ((((h.set_arena_len alen').set_arena_garbage 0#64).set_first_reducible
        fred').set_num_irred ni').set_num_redundant nr'
      let vs' := (vs.set .arena ar').set .last_learned ll'
      alen'.toNat ≤ h.arena_cap.toNat → ArrLensOk h' collectDenseArrs vs' →
      ArenaClausesInv F_cur h.cur_vars.toNat alen'.toNat ar' →
      ArenaVarsNodup alen'.toNat ar' → LastLearnedWf alen'.toNat ar' ll' →
      FirstReducibleOk alen'.toNat fred' ar' →
      (Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena →
        Arena.arenaLargeSrchOk (arenaClauseRefs ar' alen'.toNat) ar') →
      (∀ r ∈ arenaClauseRefs ar' alen'.toNat,
        arenaClauseGarb ar' r = false ∧ (arenaHdr ar' r &&& 0x00800000#32) = 0#32) →
      (Eq (h'.At hp) ⋆ ArrSet h' collectDenseArrs vs' ⋆ R) m' → Q () m') :
    Q () mL := by
  have hal' : (BitVec.ofNat 64 dst).toNat = dst :=
    bv64_ofNat_toNat (Nat.lt_trans (Nat.lt_of_le_of_lt hdst_le hac_b) (by decide))
  have hlen' : ArrLensOk (dcFinalHdr h dst fred ni nr) collectDenseArrs
      ((vs.set .arena ar).set .last_learned llL) := fun a ha => by
    rw [expectedArrLen_congr_hdr (rfl : h.CfgEq (dcFinalHdr h dst fred ni nr))]
    simp only [collectDenseArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl; exact har_len; exact hllL_len
  exact hQ (BitVec.ofNat 64 dst) (BitVec.ofNat 64 fred) (BitVec.ofNat 64 ni) (BitVec.ofNat 64 nr)
    ar llL mL (hal'.symm ▸ hdst_le) hlen' (hal'.symm ▸ hcmp.1) (hal'.symm ▸ hcmp.2.2.1)
    (dc_lastLearnedWf_of_all_sentinel hdone) (hal'.symm ▸ hfr_ok)
    (fun hP => hal'.symm ▸ hcmp.2.2.2 hP) (hal'.symm ▸ hcmp.2.1) (by
      simp only [collectDenseArrs, ArrSet.cons, ArrSet.nil, arrset_simp,
        Std.ExtHashMap.sep_emp, ← Std.ExtHashMap.sep_assoc]
      exact hmL)

/-! ## 2. Main WP Proof (`kissat_dense_collect_wp`) -/

public theorem kissat_dense_collect_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    ∀ xs m Q X, denseCollectSpec xs m Q X →
      Func.wp Γ kissat_dense_collect_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, F_cur, vs, R, _hmv, hac, _hcv, hal, hlen, ha0, hnd0, hm0, hQ⟩
  change BitVec 64 at hp
  let P0 := Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena
  dsimp only [Func.wp, kissat_dense_collect_body]
  have har0_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hll0_len : vs.last_learned.length = 16 := hlen .last_learned (by decide)
  have hac_b : h.arena_cap.toNat < 2 ^ 30 := Nat.lt_trans hac (by decide : 2 * dimacsBound < 2 ^ 30)
  have hal_b30 : h.arena_len.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt hal hac_b
  simp only [collectDenseArrs, ArrSet.cons, ArrSet.nil, arrset_simp, Std.ExtHashMap.sep_emp] at hm0
  rw [Std.ExtHashMap.sep_assoc] at hm0
  refine dc_ld_hdr (by decide) (FullHdr.slice_arena h) hm0 <|
    dc_ld_hdr (by decide) (FullHdr.slice_arena_len h) hm0 ?_
  have hm0_lp : DcLoopMem hp h vs.arena vs.last_learned R m0 := by
    rw [Std.ExtHashMap.sep_assoc, ← Std.ExtHashMap.sep_assoc] at hm0; exact hm0
  refine wp_join_state (ts := [i64, i64, i64, i64, i64])
    (α := Nat × Nat × Nat × Nat × Nat × List (BitVec 32))
    (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, BitVec.ofNat 64 st.2.2.1,
      BitVec.ofNat 64 st.2.2.2.1, BitVec.ofNat 64 st.2.2.2.2.1, ()))
    (fun st mE =>
      st.2.1 ≤ h.arena_cap.toNat ∧ st.2.2.2.2.2.length = h.arena_cap.toNat ∧
      st.2.2.1 < 2 ^ 64 ∧ FirstReducibleOk st.2.1 (BitVec.ofNat 64 st.2.2.1) st.2.2.2.2.2 ∧
      st.2.2.2.1 < 2 ^ 64 ∧ st.2.2.2.2.1 < 2 ^ 64 ∧
      DenseCompPrefix P0 F_cur h.cur_vars.toNat st.2.1 st.2.2.2.2.2 ∧
      DcLoopMem hp h st.2.2.2.2.2 vs.last_learned R mE) ?_ ?_
  · rintro _ ⟨_src, dst, fred, ni, nr, ar⟩ mE
      ⟨hdst_le, har_len, _hfr_b, hfr_ok, _hni_b, _hnr_b, hcmp, hmE⟩
    dsimp only; rw [Blocks.get_here]; dsimp only [DcLoopMem] at hmE ⊢
    rw [Std.ExtHashMap.sep_assoc] at hmE
    refine dc_st_hdr (by decide) (FullHdr.slice_arena_len h)
        (FullHdr.set_arena_len_toBytes h _) hmE fun _ hm1 =>
      dc_st_hdr (by decide) (FullHdr.slice_arena_garbage _)
        (FullHdr.set_arena_garbage_toBytes _ _) hm1 fun _ hm2 =>
      dc_st_hdr (by decide) (FullHdr.slice_first_reducible _)
        (FullHdr.set_first_reducible_toBytes _ _) hm2 fun _ hm3 =>
      dc_st_hdr (by decide) (FullHdr.slice_num_irred _)
        (FullHdr.set_num_irred_toBytes _ _) hm3 fun _ hm4 =>
      dc_st_hdr (by decide) (FullHdr.slice_num_redundant _)
        (FullHdr.set_num_redundant_toBytes _ _) hm4 fun m5 hm5 =>
      dc_ld_hdr (by decide) (FullHdr.slice_last_learned _) hm5 ?_
    let h' := dcFinalHdr h dst fred ni nr
    have hm5' : (Eq (h'.At hp) ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.last_learned vs.last_learned ⋆ R) m5 := by
      rw [← Std.ExtHashMap.sep_assoc, ← Std.ExtHashMap.sep_assoc] at hm5; exact hm5
    refine wp_while_state1 (t := i64) (α := Nat × List (BitVec 32))
      (fun st => BitVec.ofNat 64 st.1) (fun st => 16 - st.1)
      (fun st mL =>
        st.1 ≤ 16 ∧ st.2.length = 16 ∧ (∀ i < st.1, st.2[i]? = some 0xFFFFFFFF#32) ∧
        (Eq (h'.At hp) ⋆ array (t := i32) h.arena ar ⋆
          array (t := i32) h.last_learned st.2 ⋆ R) mL) ?_ ?_
    · intro Jll hJll
      exact head_wp_jump rfl rfl (hJll (0, vs.last_learned) _
        ⟨Nat.zero_le _, hll0_len, fun _ hi => absurd hi (Nat.not_lt_zero _), hm5'⟩)
    · rintro Jll ⟨li, llL⟩ mL ⟨hli_le, hllL_len, hdone, hmL⟩ ihL
      dsimp only; rw [Blocks.get_here]; dsimp only
      have hli_to64 : (BitVec.ofNat 64 li).toNat = li :=
        bv64_ofNat_toNat (Nat.lt_of_le_of_lt hli_le (by decide))
      refine dc_jnz_ult (fun hlt => ?_) (fun hge => ?_)
      · have hli_lt : li < 16 := hli_to64 ▸ hlt
        refine dc_st_ar rfl (hllL_len.symm ▸ hli_lt) hmL fun mL' hmL' =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <| by
            dsimp only [Arg.val, vals]; rw [dc_ofNat_succ]
            refine ihL (li + 1, llL.set li 0xFFFFFFFF#32) mL'
              (Nat.sub_lt_sub_left hli_lt (Nat.lt_succ_self li))
              ⟨Nat.succ_le_of_lt hli_lt, List.length_set.trans hllL_len, fun i hi => ?_, hmL'⟩
            by_cases heq : i = li
            · subst heq; exact List.getElem?_set_self (hllL_len.symm ▸ hli_lt)
            · rw [List.getElem?_set_ne (Ne.symm heq)]
              exact hdone i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) heq)
      · have hli_eq : li = 16 := Nat.le_antisymm hli_le (hli_to64 ▸ hge)
        subst hli_eq
        exact head_wp_ret rfl (dc_finish hac_b hdst_le har_len hllL_len hcmp hfr_ok hdone hmL hQ)
  · intro Jexit hJexit
    refine wp_while_state (ts := [i64, i64, i64, i64, i64])
      (α := Nat × Nat × Nat × Nat × Nat × List (BitVec 32))
      (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, BitVec.ofNat 64 st.2.2.1,
        BitVec.ofNat 64 st.2.2.2.1, BitVec.ofNat 64 st.2.2.2.2.1, ()))
      (fun st => h.arena_len.toNat - st.1)
      (fun st mL =>
        st.1 ≤ h.arena_len.toNat ∧ st.2.1 ≤ st.1 ∧
        (st.1 = h.arena_len.toNat ∨ st.1 ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
        st.2.2.2.2.2.length = h.arena_cap.toNat ∧
        (∀ i, st.1 ≤ i → i < h.arena_len.toNat → st.2.2.2.2.2[i]? = vs.arena[i]?) ∧
        st.2.2.1 < 2 ^ 64 ∧ FirstReducibleOk st.2.1 (BitVec.ofNat 64 st.2.2.1) st.2.2.2.2.2 ∧
        st.2.2.2.1 ≤ st.1 ∧ st.2.2.2.2.1 ≤ st.1 ∧
        DenseCompPrefix P0 F_cur h.cur_vars.toNat st.2.1 st.2.2.2.2.2 ∧
        DcLoopMem hp h st.2.2.2.2.2 vs.last_learned R mL) ?_ ?_
    · intro J0 hJ0
      refine head_wp_jump rfl rfl (hJ0 (0, 0, 0xFFFFFFFF, 0, 0, vs.arena) m0
        ⟨Nat.zero_le _, Nat.zero_le _, ?_, har0_len, fun _ _ _ => rfl,
          (by decide : 0xFFFFFFFF < 2 ^ 64), Or.inl rfl, Nat.zero_le _, Nat.zero_le _,
          denseCompPrefix_zero, hm0_lp⟩)
      exact ha0.len_ok.imp Eq.symm fun h3 =>
        arenaClauseRefs_zero_mem ha0 (Nat.lt_of_lt_of_le (by decide) h3)
    · rintro J0 ⟨src, dst, fred, ni, nr, ar⟩ mL
        ⟨hsrc_le, hds, hsrc_pos, har_len, hsuf, hfr_b, hfr_ok, hni_b, hnr_b, hcmp, hmL⟩ ih
      dsimp only; rw [Blocks.get_here]; dsimp only
      have hsrc_lt30 : src < 2 ^ 30 := Nat.lt_of_le_of_lt hsrc_le hal_b30
      have hsrc_lt64 : src < 2 ^ 64 := Nat.lt_trans hsrc_lt30 (by decide)
      have hsrc_to64 : (BitVec.ofNat 64 src).toNat = src := bv64_ofNat_toNat hsrc_lt64
      refine dc_jnz_ult (fun hlt_raw => ?_) (fun hge_raw => ?_)
      · have hsrc_lt : src < h.arena_len.toNat := hsrc_to64 ▸ hlt_raw
        have hsrc_mem := hsrc_pos.resolve_left (Nat.ne_of_lt hsrc_lt)
        have hwf0 := ha0.refs_wf src hsrc_mem
        have hsrc3 : src + 3 ≤ h.arena_len.toNat := hwf0.1
        have hsrc3_to64 : (BitVec.ofNat 64 src + 3#64).toNat = src + 3 := by
          change (BitVec.ofNat 64 src + BitVec.ofNat 64 3).toNat = src + 3
          rw [← BitVec.ofNat_add,
            bv64_ofNat_toNat (Nat.lt_trans (Nat.lt_of_le_of_lt hsrc3 hal_b30) (by decide))]
        have hdr_eq := hsuf src (Nat.le_refl _) (dc_lt_add3 hsrc3)
        have sz_eq := hsuf (src + 2) (Nat.le_add_right src 2) (dc_add2_lt_add3 hsrc3)
        have har_src : src < ar.length := har_len.symm ▸ Nat.lt_of_lt_of_le (dc_lt_add3 hsrc3) hal
        have har_src1 : src + 1 < ar.length :=
          har_len.symm ▸ Nat.lt_of_lt_of_le (dc_add1_lt_add3 hsrc3) hal
        have har_src2 : src + 2 < ar.length :=
          har_len.symm ▸ Nat.lt_of_lt_of_le (dc_add2_lt_add3 hsrc3) hal
        have hnext_eq : arenaNextOff ar h.arena_len.toNat src =
            arenaNextOff vs.arena h.arena_len.toNat src :=
          arenaNextOff_congr_block hdr_eq sz_eq fun k hk1 hk2 =>
            hsuf k (Nat.le_trans dc_le_add3 hk1) (Nat.lt_of_lt_of_le hk2 hwf0.2.2.2.1)
        have hnext_pos := arenaClauseRefs_next_mem ha0 hsrc_mem
        refine head_wp_add rfl rfl <| dc_jnz_ugt_false (hsrc3_to64.symm ▸ hsrc3) <|
          dc_ld_ar rfl har_src hmL <|
          head_wp_add rfl rfl <| dc_ld_ar (BitVec.ofNat_add src 2).symm har_src2 hmL <|
          head_wp_trunc rfl (by decide) <| head_wp_call rfl <|
          hNext (hp, BitVec.setWidth 32 (BitVec.ofNat 64 src), ()) mL _ X
            ⟨h, ar, array (t := i32) h.last_learned vs.last_learned ⋆ R,
              ⟨hal, har_len, Nat.lt_trans hac_b (by decide)⟩, hmL, ?_⟩
        dsimp only
        rw [dc_bv64_trunc32_ofNat hsrc_lt64,
          bv32_ofNat_toNat (Nat.lt_trans hsrc_lt30 (by decide)), hnext_eq]
        let nsrc := arenaNextOff vs.arena h.arena_len.toNat src
        let hdr := ar[src]'har_src; let szw := ar[src + 2]'har_src2; let sz := szw.toNat
        have hnsrc_ext : BitVec.setWidth 64 (BitVec.ofNat 32 nsrc) = BitVec.ofNat 64 nsrc :=
          dc_bv32_zext64_ofNat (Nat.lt_trans (Nat.lt_of_le_of_lt hwf0.2.2.2.1 hal_b30) (by decide))
        have hsrc_lt_nsrc : src < nsrc := Nat.lt_of_lt_of_le dc_lt_add3_add hwf0.2.2.1
        have hnsrc_dec := dc_sub_lt_sub hsrc_lt_nsrc hwf0.2.2.2.1
        have hsrc_le_nsrc := Nat.le_of_lt hsrc_lt_nsrc
        have hsrc1_le_nsrc := Nat.succ_le_of_lt hsrc_lt_nsrc
        have hsz_vs : sz = arenaClauseSize vs.arena src := by
          unfold arenaClauseSize; rw [← sz_eq, List.getElem?_eq_getElem har_src2, Option.getD_some]
        have hsz3 : 3 ≤ sz := hsz_vs.symm ▸ hwf0.2.1
        have hnsrc_ge_sz : src + 3 + sz ≤ nsrc := hsz_vs.symm ▸ hwf0.2.2.1
        have hsz_al : src + 3 + sz ≤ h.arena_len.toNat := Nat.le_trans hnsrc_ge_sz hwf0.2.2.2.1
        have hsum_to64 : (BitVec.ofNat 64 src + 3 + BitVec.setWidth 64 szw).toNat = src + 3 + sz :=
          by rw [dc_bv64_add3_zext,
            bv64_ofNat_toNat (Nat.lt_trans (Nat.lt_of_le_of_lt hsz_al hal_b30) (by decide))]
        refine head_wp_zext rfl (by decide) <| head_wp_and rfl rfl <|
          dc_jnz_ne (fun _ => head_wp_jump rfl rfl <| by
            dsimp only [Arg.val, vals]; rw [hnsrc_ext]
            exact ih (nsrc, dst, fred, ni, nr, ar) mL hnsrc_dec
              ⟨hwf0.2.2.2.1, Nat.le_trans hds hsrc_le_nsrc, hnext_pos, har_len,
                fun i hi1 hi2 => hsuf i (Nat.le_trans hsrc_le_nsrc hi1) hi2,
                hfr_b, hfr_ok, Nat.le_trans hni_b hsrc_le_nsrc,
                Nat.le_trans hnr_b hsrc_le_nsrc, hcmp, hmL⟩)
            (fun hgarb_eq => ?_)
        dsimp only [Arg.val] at hgarb_eq; change (hdr &&& 0x00080000#32) = 0#32 at hgarb_eq
        refine dc_jnz_ule_false (Nat.lt_of_lt_of_le (by decide : 1 < 3) hsz3) <|
          head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
          dc_jnz_ugt_false (hsum_to64.symm ▸ hsz_al) <|
          head_wp_not_bits rfl <| head_wp_and rfl rfl <|
          head_wp_add rfl rfl <| dc_ld_ar (BitVec.ofNat_add src 1).symm har_src1 hmL ?_
        have hgarb0 : arenaClauseGarb vs.arena src = false := by
          unfold arenaClauseGarb arenaHdr
          rw [← hdr_eq, List.getElem?_eq_getElem har_src, Option.getD_some]
          change ((hdr &&& 0x00080000#32) != 0#32) = false; rw [hgarb_eq]; rfl
        let nhdr := hdr &&& ~~~0x00800000#32
        have hbits := bv32_clear_shrk_bits hdr
        have hng_nh : (nhdr &&& 0x00080000#32) = 0#32 := by rw [hbits.2, hgarb_eq]
        have hdst3_len : dst + 3 ≤ ar.length :=
          har_len.symm ▸ Nat.le_trans (Nat.add_le_add_right hds 3) (Nat.le_trans hsrc3 hal)
        have hdst_lt64 : dst < 2 ^ 64 := Nat.lt_of_le_of_lt hds hsrc_lt64
        refine wp_join0 (fun m1 => ∃ ar1 : List (BitVec 32),
          ar1.length = h.arena_cap.toNat ∧
          (∀ i < dst, ar1[i]? = ar[i]?) ∧
          (∀ i, dst + 3 + sz ≤ i → i < h.arena_len.toNat → ar1[i]? = ar[i]?) ∧
          ar1[dst]? = some nhdr ∧ ar1[dst + 1]? = vs.arena[src + 1]? ∧ ar1[dst + 2]? = some szw ∧
          (∀ j < sz, ar1[dst + 3 + j]? = vs.arena[src + 3 + j]?) ∧
          DcLoopMem hp h ar1 vs.last_learned R m1) ?_ ?_
        · rintro _ m1 ⟨ar1, har1_len, hpre1, hout1, h01, h11, h21, hlits1, hm1⟩
          rw [Blocks.get_here]; dsimp only
          have hcmp1 : DenseCompPrefix P0 F_cur h.cur_vars.toNat (dst + 3 + sz) ar1 :=
            denseCompPrefix_copy_step ha0 hnd0 hsrc_mem hgarb0 id hcmp hsz3 hsz_vs hds hal
              har_len har1_len har0_len hpre1 h01 h11 hbits.1 hng_nh h21 rfl hlits1
          have hrefs1 : arenaClauseRefs ar1 (dst + 3 + sz) = arenaClauseRefs ar dst ++ [dst] :=
            dc_arenaClauseRefs_append hcmp.1 hpre1
              (by rw [h01, Option.getD_some]; exact hbits.1) (by rw [h21, Option.getD_some])
          have hfr_keep : FirstReducibleOk (dst + 3 + sz) (BitVec.ofNat 64 fred) ar1 :=
            hfr_ok.imp id fun hm => by rw [hrefs1]; exact List.mem_append_left _ hm
          have hdst_nxt_le : dst + 3 + sz ≤ nsrc :=
            Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hds 3) sz) hnsrc_ge_sz
          refine wp_join_state (ts := [i64, i64, i64]) (α := Nat × Nat × Nat)
            (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, BitVec.ofNat 64 st.2.2, ()))
            (fun st m2 =>
              st.1 < 2 ^ 64 ∧ FirstReducibleOk (dst + 3 + sz) (BitVec.ofNat 64 st.1) ar1 ∧
              st.2.1 ≤ nsrc ∧ st.2.2 ≤ nsrc ∧ DcLoopMem hp h ar1 vs.last_learned R m2) ?_ ?_
          · rintro _ ⟨fred', ni', nr'⟩ m2 ⟨hfr', hfr_ok', hni', hnr', hm2⟩
            dsimp only; rw [Blocks.get_here]; dsimp only
            refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
              head_wp_jump rfl rfl <| by
                dsimp only [Arg.val, vals]; rw [hnsrc_ext, dc_bv64_add3_zext dst szw]
                exact ih (nsrc, dst + 3 + sz, fred', ni', nr', ar1) m2 hnsrc_dec
                  ⟨hwf0.2.2.2.1, hdst_nxt_le, hnext_pos, har1_len,
                    fun i hi1 hi2 => (hout1 i (Nat.le_trans hdst_nxt_le hi1) hi2).trans
                      (hsuf i (Nat.le_trans hsrc_le_nsrc hi1) hi2),
                    hfr', hfr_ok', hni', hnr', hcmp1, hm2⟩
          · intro Jr hJr
            refine head_wp_and rfl rfl <| dc_jnz_ne (fun _ => ?_) (fun _ => ?_)
            · refine wp_join_state (ts := [i64]) (α := Nat) (fun s => (BitVec.ofNat 64 s, ()))
                (fun fred' m2 => fred' < 2 ^ 64 ∧
                  FirstReducibleOk (dst + 3 + sz) (BitVec.ofNat 64 fred') ar1 ∧ m2 = m1) ?_ ?_
              · rintro _ fred' m2 ⟨hfr', hfr_ok', hm2_eq⟩
                subst m2; dsimp only; rw [Blocks.get_here]; dsimp only
                refine head_wp_add rfl rfl <| head_wp_jump rfl rfl <| by
                  dsimp only [Arg.val, vals]; rw [dc_ofNat_succ]
                  exact hJr (fred', ni, nr + 1) m1
                    ⟨hfr', hfr_ok', Nat.le_trans hni_b hsrc_le_nsrc,
                      Nat.le_trans (Nat.add_le_add_right hnr_b 1) hsrc1_le_nsrc, hm1⟩
              · intro Jfr hJfr
                refine dc_jnz_eq
                  (fun _ => head_wp_jump rfl rfl <| hJfr dst m1 ⟨hdst_lt64, Or.inr (by
                    rw [bv64_ofNat_toNat hdst_lt64, hrefs1]
                    exact List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩)
                  (fun _ => head_wp_jump rfl rfl <| hJfr fred m1 ⟨hfr_b, hfr_keep, rfl⟩)
            · refine head_wp_add rfl rfl <| head_wp_jump rfl rfl <| by
                dsimp only [Arg.val, vals]; rw [dc_ofNat_succ]
                exact hJr (fred, ni + 1, nr) m1
                  ⟨hfr_b, hfr_keep, Nat.le_trans (Nat.add_le_add_right hni_b 1) hsrc1_le_nsrc,
                    Nat.le_trans hnr_b hsrc_le_nsrc, hm1⟩
        · intro Jcp hJcp
          refine dc_jnz_ne (fun _ => ?_) (fun hds_eq_bv => ?_)
          · refine dc_st_ar rfl (dc_lt_add3 hdst3_len) hmL fun m1 hm1 =>
              head_wp_add rfl rfl <|
              dc_st_ar (BitVec.ofNat_add dst 1).symm
                (by rw [List.length_set]; exact dc_add1_lt_add3 hdst3_len) hm1 fun m2 hm2 =>
              head_wp_add rfl rfl <|
              dc_st_ar (BitVec.ofNat_add dst 2).symm
                (by rw [List.length_set, List.length_set]; exact dc_add2_lt_add3 hdst3_len)
                hm2 fun m3 hm3 => ?_
            refine wp_while_state1 (t := i32) (α := Nat × List (BitVec 32))
              (fun st => BitVec.ofNat 32 st.1) (fun st => sz - st.1)
              (fun st mK =>
                CopyLoopPure h.arena_len.toNat h.arena_cap.toNat src dst ar vs.arena nhdr szw st.1
                  st.2 ∧ DcLoopMem hp h st.2 vs.last_learned R mK) ?_ ?_
            · intro Jk hJk
              exact head_wp_jump rfl rfl (hJk (0, _) m3
                ⟨dc_copy_init_pure hds hsrc3 hdst3_len har_len har_src1 hsuf, hm3⟩)
            · rintro Jk ⟨k, arK⟩ mK ⟨hpure, hmK⟩ ihk
              dsimp only; rw [Blocks.get_here]; dsimp only
              have hk_lt32 : k < 2 ^ 32 := Nat.lt_of_le_of_lt hpure.1 szw.isLt
              have hk_to32 : (BitVec.ofNat 32 k).toNat = k := bv32_ofNat_toNat hk_lt32
              refine dc_jnz_ult (fun hk_raw => ?_) (fun hk_ge => ?_)
              · have hk_lt : k < sz := hk_to32 ▸ hk_raw
                have hsrc_al' : src + 3 + k < h.arena_len.toNat :=
                  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt (src + 3)) hsz_al
                have hsrc_lt' : src + 3 + k < arK.length :=
                  hpure.2.1.symm ▸ Nat.lt_of_lt_of_le hsrc_al' hal
                have hdst_lt' : dst + 3 + k < arK.length :=
                  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hds 3) k) hsrc_lt'
                refine dc_addr_add3_zext rfl hk_lt32 <| dc_addr_add3_zext rfl hk_lt32 <|
                  wp_load_array (t := i32) (by decide) rfl hsrc_lt' (sep_focus2 hmK) <|
                  wp_store_array (t := i32) (by decide) rfl hdst_lt' (sep_focus2 hmK)
                    fun mK' hmK' => head_wp_add rfl rfl <| head_wp_jump rfl rfl <| by
                      dsimp only [Arg.val, vals]; rw [dc_ofNat_succ]
                      exact ihk (k + 1, arK.set (dst + 3 + k) (arK[src + 3 + k]'hsrc_lt')) mK'
                        (Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self k))
                        ⟨dc_copy_step_pure hds hk_lt hsrc_al' hsrc_lt' hdst_lt' hpure,
                          sep_unfocus2 hmK'⟩
              · have hksz : k = sz := Nat.le_antisymm hpure.1 (hk_to32 ▸ hk_ge)
                subst hksz; rcases hpure with ⟨_, hlenK, hpreK, houtK, _, h0K, h1K, h2K, hlitsK⟩
                exact head_wp_jump rfl rfl
                  (hJcp mK ⟨arK, hlenK, hpreK, houtK, h0K, h1K, h2K, hlitsK, hmK⟩)
          · have hds_eq : dst = src := by
              dsimp only [Arg.val] at hds_eq_bv
              have hc := congrArg BitVec.toNat hds_eq_bv
              rwa [bv64_ofNat_toNat hdst_lt64, hsrc_to64] at hc
            refine dc_st_ar rfl (dc_lt_add3 hdst3_len) hmL fun m1 hm1 =>
              head_wp_jump rfl rfl <| hJcp m1 ⟨ar.set dst nhdr, List.length_set.trans har_len,
                fun i hi => List.getElem?_set_ne (Nat.ne_of_gt hi),
                fun i hi1 _ => List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le
                  dc_lt_add3_add hi1)),
                List.getElem?_set_self (dc_lt_add3 hdst3_len),
                by rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_succ_self dst)), hds_eq]
                   exact hsuf _ (Nat.le_succ src) (dc_add1_lt_add3 hsrc3),
                by rw [List.getElem?_set_ne
                     (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2))), hds_eq]
                   exact List.getElem?_eq_getElem har_src2,
                fun j hj => by
                  rw [List.getElem?_set_ne (Nat.ne_of_lt dc_lt_add3_add), hds_eq]
                  exact hsuf _ dc_le_add3
                    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (src + 3)) hsz_al), hm1⟩
      · have hsrc_eq : src = h.arena_len.toNat := Nat.le_antisymm hsrc_le (hsrc_to64 ▸ hge_raw)
        subst hsrc_eq
        exact head_wp_jump rfl rfl (hJexit (h.arena_len.toNat, dst, fred, ni, nr, ar) mL
          ⟨Nat.le_trans hds hal, har_len, hfr_b, hfr_ok,
            Nat.lt_of_le_of_lt hni_b hsrc_lt64, Nat.lt_of_le_of_lt hnr_b hsrc_lt64, hcmp, hmL⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Collect
