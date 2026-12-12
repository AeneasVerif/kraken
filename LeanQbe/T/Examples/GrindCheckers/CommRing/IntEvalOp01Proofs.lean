/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntEvalLemmas

/-!
# `GrindCheckers.CommRing.IntEvalOp01Proofs`: Profile B `PUSH_VAR` & `PUSH_INT64` WP Proofs

Proves `eval_step_op01_wp` (`op ∈ {0, 1}`) (`<= std3`, `0` sorry).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T

private theorem wp_step_add_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) k) m := by
  rw [wp_let_add_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_mul_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) k) m := by
  rw [wp_let_mul_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (c.val + a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) fun p =>
      .let_ (Op.mk (.add i64) (c, .var p.1, ())) k) m :=
  wp_step_mul_i64 (wp_step_add_i64 hk)

private theorem wp_add_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c d : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (d.val + (a.val + b.val) * c.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, c, ())) fun q =>
      .let_ (Op.mk (.add i64) (d, .var q.1, ())) k) m :=
  wp_step_add_i64 (wp_mul_add hk)

private theorem wp_step_and_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (a, b, ())) k) m := by
  rw [wp_let_and_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_or_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val ||| b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or i64) (a, b, ())) k) m := by
  rw [wp_let_or_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_shl_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val <<< (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (a, b, ())) k) m := by
  rw [wp_let_shl_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_lshr_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (a, b, ())) k) m := by
  rw [wp_let_lshr_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_ashr_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.sshiftRight (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.ashr i64) (a, b, ())) k) m := by
  rw [wp_let_ashr_eq]; dsimp only [lift2, i64]; exact hk

private theorem wp_step_sext32_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val (.bits 32)} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.signExtend 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (a, ())) k) m := by
  rw [wp_let_sext_eq]; exact hk

private theorem wp_jnz_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val = b.val → wp Γ Q X t m) (he : a.val ≠ b.val → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_eq_beq]
  exact ⟨fun h => ht (beq_iff_eq.mp h), fun h => he (beq_eq_false_iff_ne.mp h)⟩

private theorem wp_jnz_ugt {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toNat < a.val.toNat → wp Γ Q X t m)
    (he : a.val.toNat ≤ b.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ugt_eq]; unfold BitVec.ult
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_lt.mp (of_decide_eq_false h))⟩

private theorem wp_jnz_uge {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toNat ≤ a.val.toNat → wp Γ Q X t m)
    (he : a.val.toNat < b.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_uge_eq]; unfold BitVec.ule
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_le.mp (of_decide_eq_false h))⟩

private theorem addr_mul8_imm (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 i * 8 = p + BitVec.ofNat 64 (8 * i) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]

private theorem addr_mul8_var (p x : BitVec 64) :
    p + x * 8 = p + BitVec.ofNat 64 (8 * x.toNat) :=
  Common.addr_mul8 p x x.toNat rfl

private theorem addr_add_c_mul8 (p : BitVec 64) (c : Nat) (x : BitVec 64)
    (hc : c ≤ 256) (hx : x.toNat < 64) :
    p + (BitVec.ofNat 64 c + x) * 8 = p + BitVec.ofNat 64 (8 * (c + x.toNat)) := by
  have hadd : (BitVec.ofNat 64 c + x).toNat = c + x.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_of_le_of_lt hc hx) (by decide))]
  exact Common.addr_mul8 p _ _ hadd

private theorem sep4_1 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_1_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep4_2 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_2_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep4_3 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_3_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep4_4 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_4_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (A ⋆ B ⋆ C ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem set_len {l : List (BitVec 64)} {i : Nat} {v : BitVec 64} {k : Nat}
    (h : k < l.length) : k < (l.set i v).length := by
  rw [List.length_set]; exact h

private theorem set_len_eq {l : List (BitVec 64)} {i n : Nat} {v : BitVec 64}
    (h : l.length = n) : (l.set i v).length = n := by
  rw [List.length_set]; exact h

public theorem eval_step_op01_wp (Γ : Env) (work unit w allow_cert : BitVec 64)
    (mem : Mem 64) (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (hopLt2 : (w &&& 255#64).toNat < 2)
    (hspec : intEvalStepSpec (work, unit, w, allow_cert, ()) mem Q X) :
    Func.wp Γ crp_int_eval_step_body (work, unit, w, allow_cert, ()) mem Q X := by
  rcases hspec with ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
    R, hs⟩
  rcases hs with ⟨hm, hwf, hideal, hQ⟩
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut mem hm
      (fun h => absurd rfl h)
  have hspE := intWorkMem_split_hptc_eval hm
  have hhL := hspE.1; have hpL := hspE.2.1; have htmL := hspE.2.2.1
  have htcL := hspE.2.2.2.1; have hbpL := hspE.2.2.2.2.1; have hu58 := hspE.2.2.2.2.2.2.1
  rcases hspE.2.2.2.2.2.2.2 with ⟨Rrest, hsep, hre⟩
  clear hspE
  unfold Func.wp crp_int_eval_step_body
  dsimp only [op1, op2]
  refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add (wp_step_mul_i64
    (wp_step_and_i64 (wp_step_lshr_i64 (wp_jnz_eq (fun hcOp0 => ?_) fun hcOpNe0 => ?_)))))))
  · -- op == 0 (`PUSH_VAR`)
    have hop0 : (w &&& 255#64).toNat = 0 := by
      dsimp only [Arg.val] at hcOp0
      change (w &&& 255).toNat = 0; rw [hcOp0]; rfl
    clear hcOp0 hopLt2
    refine wp_jnz_uge (fun _ => hfail) fun hargLt => ?_
    refine wp_mul_add (wp_load_array64 (i := 2) (addr_mul8_imm work 2) (hhL ▸ by decide)
      (sep4_1 hsep) ?_)
    refine wp_mul_add (wp_load_array64 (i := 0) (addr_mul8_imm work 0) (hhL ▸ by decide)
      (sep4_1 hsep) ?_)
    refine wp_mul_add (wp_load_array64 (i := 1) (addr_mul8_imm work 1) (hhL ▸ by decide)
      (sep4_1 hsep) ?_)
    refine wp_jnz_uge (fun _ => hfail) fun hspLt' => ?_
    refine wp_step_add_i64 (wp_jnz_ugt (fun _ => hfail) fun hcM => ?_)
    refine wp_jnz_uge (fun _ => hfail) fun httLt' => ?_
    have hmEq : hdr[0]'(hhL ▸ by decide) = hdr.getD 0 0#64 :=
      bv64_getElem_getD0 hdr (hhL ▸ by decide) rfl
    have htEq : hdr[1]'(hhL ▸ by decide) = hdr.getD 1 0#64 :=
      bv64_getElem_getD0 hdr (hhL ▸ by decide) rfl
    have hsEq : hdr[2]'(hhL ▸ by decide) = hdr.getD 2 0#64 :=
      bv64_getElem_getD0 hdr (hhL ▸ by decide) rfl
    have hspLt : (hdr.getD 2 0#64).toNat < 64 := hsEq ▸ hspLt'
    have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := htEq ▸ httLt'
    have hmtopFit' : (hdr[0]'(hhL ▸ by decide)).toNat + 2 ≤ 3 * unit.toNat := by
      have h3u : (3 * unit).toNat = 3 * unit.toNat := by
        rw [BitVec.toNat_mul, show (3 : BitVec 64).toNat = 3 from rfl,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt
            (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 16))
              (Nat.le_add_left _ 2048)) hu58) (by decide))]
      have hm2 : (hdr[0]'(hhL ▸ by decide) + 2).toNat =
          (hdr[0]'(hhL ▸ by decide)).toNat + 2 := by
        have hmLe : (hdr[0]'(hhL ▸ by decide)).toNat ≤ 3 * unit.toNat :=
          hmEq.symm ▸ hwf.2.1
        rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right
            (Nat.lt_of_le_of_lt hmLe (Nat.lt_of_le_of_lt
              (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 16))
                (Nat.le_add_left _ 2048)) hu58)) 2) (by decide))]
      dsimp only [Arg.val] at hcM
      rwa [h3u, hm2] at hcM
    have hmtopFit : (hdr.getD 0 0#64).toNat + 2 ≤ 3 * unit.toNat := hmEq ▸ hmtopFit'
    have hm1eq : (hdr[0]'(hhL ▸ by decide) + 1).toNat =
        (hdr[0]'(hhL ▸ by decide)).toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) hmtopFit')
          (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 16))
            (Nat.le_add_left _ 2048)) hu58)) (by decide))]
    refine wp_mul_add (wp_store_array64 (addr_mul8_var (intPtrPool work) _)
      (hpL ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hmtopFit')
      (sep4_2 hsep) fun m1 hm1 => ?_)
    refine wp_add_mul_add (wp_step_shl_i64 (wp_step_or_i64
      (wp_store_array64 (Common.addr_mul8 (intPtrPool work) _ _ hm1eq)
        (set_len (hpL ▸ hmtopFit')) hm1 fun m2 hm2 => ?_)))
    refine wp_mul_add (wp_store_array64 (addr_mul8_var (intPtrTmon work unit) _)
      (htmL ▸ httLt') (sep4_3 (sep4_2_back hm2)) fun m3 hm3 => ?_)
    refine wp_mul_add (wp_store_array64 (addr_mul8_var (intPtrTcoef work unit) _)
      (htcL ▸ httLt') (sep4_4 (sep4_3_back hm3)) fun m4 hm4 => ?_)
    have hh0 : 0 < hdr.length := hhL ▸ by decide
    have hh1 : 1 < hdr.length := hhL ▸ by decide
    have hh2 : 2 < hdr.length := hhL ▸ by decide
    have hhB : 64 + (hdr[2]'hh2).toNat < hdr.length :=
      hhL ▸ Nat.lt_trans (Nat.add_lt_add_left hspLt' 64) (by decide)
    have hhLv : 128 + (hdr[2]'hh2).toNat < hdr.length :=
      hhL ▸ Nat.lt_trans (Nat.add_lt_add_left hspLt' 128) (by decide)
    have hhI : 192 + (hdr[2]'hh2).toNat < hdr.length :=
      hhL ▸ Nat.lt_trans (Nat.add_lt_add_left hspLt' 192) (by decide)
    refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 0) hh0
      (sep4_1 (sep4_4_back hm4)) fun m5 hm5 => ?_))
    refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 1) (set_len hh1)
      hm5 fun m6 hm6 => ?_))
    refine wp_add_mul_add (wp_store_array64 (addr_add_c_mul8 work 64 _ (by decide) hspLt')
      (set_len (set_len hhB)) hm6 fun m7 hm7 => ?_)
    refine wp_add_mul_add (wp_store_array64 (addr_add_c_mul8 work 128 _ (by decide) hspLt')
      (set_len (set_len (set_len hhLv))) hm7 fun m8 hm8 => ?_)
    refine wp_add_mul_add (wp_store_array64 (addr_add_c_mul8 work 192 _ (by decide) hspLt')
      (set_len (set_len (set_len (set_len hhI)))) hm8 fun m9 hm9 => ?_)
    refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 2)
      (set_len (set_len (set_len (set_len (set_len hh2))))) hm9 fun mF hmF => ?_))
    dsimp only [Arg.val] at hmF
    have hpkH6 : ((((((hdr.set 0 (hdr[0]'hh0 + 2)).set 1 (hdr[1]'hh1 + 1)).set
        (64 + (hdr[2]'hh2).toNat) (hdr[1]'hh1)).set
        (128 + (hdr[2]'hh2).toNat) 1).set (192 + (hdr[2]'hh2).toNat) 0).set
        2 (hdr[2]'hh2 + 1)) =
        (((((hdr.set 0 (hdr[0]'hh0 + 2#64)).set 1 (hdr[1]'hh1 + 1#64)).set
          (64 + (hdr.getD 2 0#64).toNat) (hdr[1]'hh1)).set
          (128 + (hdr.getD 2 0#64).toNat) 1#64).set
          (192 + (hdr.getD 2 0#64).toNat) 0#64).set
          2 (hdr.getD 2 0#64 + 1#64) := by
      rw [hsEq]; rfl
    obtain ⟨hwf', hideal', hext', hpost4⟩ := int_eval_op0_finish hhL hpL htmL htcL hbpL
      hwf hideal hu58 hop0 hargLt hspLt hmtopFit httLt hmEq htEq rfl rfl rfl hpkH6
    have hwmF := hre _ _ _ _ mF
      (set_len_eq (set_len_eq (set_len_eq (set_len_eq (set_len_eq (set_len_eq hhL))))))
      (set_len_eq (set_len_eq hpL)) (set_len_eq htmL) (set_len_eq htcL) (sep4_1_back hmF)
    exact hQ 1#64 _ _ _ _ tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut mF hwmF
      fun _ => ⟨hwf', hideal', hext', fun _ => hpost4⟩
  · -- op != 0 -> op == 1 (`PUSH_INT64`)
    have hopNe0 : (w &&& 255#64).toNat ≠ 0 := by
      dsimp only [Arg.val] at hcOpNe0
      intro hz; exact hcOpNe0 (BitVec.eq_of_toNat_eq hz)
    have hop1 : (w &&& 255#64).toNat = 1 :=
      Nat.le_antisymm (Nat.le_of_lt_succ hopLt2) (Nat.pos_of_ne_zero hopNe0)
    clear hcOpNe0 hopNe0 hopLt2
    refine wp_jnz_eq (fun _ => ?_) fun hcOpNe1 => by
      dsimp only [Arg.val] at hcOpNe1
      exact absurd (BitVec.eq_of_toNat_eq hop1) hcOpNe1
    have hh1 : 1 < hdr.length := hhL ▸ by decide
    have hh2 : 2 < hdr.length := hhL ▸ by decide
    refine wp_mul_add (wp_load_array64 (i := 2) (addr_mul8_imm work 2) hh2 (sep4_1 hsep) ?_)
    refine wp_mul_add (wp_load_array64 (i := 1) (addr_mul8_imm work 1) hh1 (sep4_1 hsep) ?_)
    refine wp_jnz_uge (fun _ => hfail) fun hspLt' => ?_
    refine wp_jnz_uge (fun _ => hfail) fun httLt' => ?_
    have htEq : hdr[1]'hh1 = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr hh1 rfl
    have hsEq : hdr[2]'hh2 = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr hh2 rfl
    have hspLt : (hdr.getD 2 0#64).toNat < 64 := hsEq ▸ hspLt'
    have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := htEq ▸ httLt'
    have hhB : 64 + (hdr[2]'hh2).toNat < hdr.length :=
      hhL ▸ Nat.lt_trans (Nat.add_lt_add_left hspLt' 64) (by decide)
    have hhLv : 128 + (hdr[2]'hh2).toNat < hdr.length :=
      hhL ▸ Nat.lt_trans (Nat.add_lt_add_left hspLt' 128) (by decide)
    have hhI : 192 + (hdr[2]'hh2).toNat < hdr.length :=
      hhL ▸ Nat.lt_trans (Nat.add_lt_add_left hspLt' 192) (by decide)
    refine wp_step_sext32_64 (wp_step_ashr_i64 (wp_step_sext32_64
      (wp_jnz_eq (fun hcSv0 => ?_) fun _ => ?_)))
    · -- sv == 0
      refine wp_add_mul_add (wp_store_array64 (addr_add_c_mul8 work 64 _ (by decide) hspLt') hhB
        (sep4_1 hsep) fun m1 hm1 => ?_)
      refine wp_add_mul_add (wp_store_array64 (addr_add_c_mul8 work 128 _ (by decide) hspLt')
        (set_len hhLv) hm1 fun m2 hm2 => ?_)
      refine wp_add_mul_add (wp_store_array64 (addr_add_c_mul8 work 192 _ (by decide) hspLt')
        (set_len (set_len hhI)) hm2 fun m3 hm3 => ?_)
      refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 2)
        (set_len (set_len (set_len hh2))) hm3 fun mF hmF => ?_))
      dsimp only [Arg.val] at hcSv0 hmF
      have hpkH4 : ((((hdr.set (64 + (hdr[2]'hh2).toNat) (hdr[1]'hh1)).set
          (128 + (hdr[2]'hh2).toNat) 0).set (192 + (hdr[2]'hh2).toNat) 0).set
          2 (hdr[2]'hh2 + 1)) =
          (((hdr.set (64 + (hdr.getD 2 0#64).toNat) (hdr.getD 1 0#64)).set
            (128 + (hdr.getD 2 0#64).toNat) 0#64).set
            (192 + (hdr.getD 2 0#64).toNat) 0#64).set
            2 (hdr.getD 2 0#64 + 1#64) := by
        rw [hsEq, htEq]; rfl
      obtain ⟨hwf', hideal', hext', hpost4⟩ := int_eval_op1z_finish hhL hpL htmL htcL hbpL
        hwf hideal hop1 hcSv0 hspLt rfl hpkH4
      have hwmF := hre _ pool tmon tcoef mF
        (set_len_eq (set_len_eq (set_len_eq (set_len_eq hhL))))
        hpL htmL htcL (sep4_1_back hmF)
      exact hQ 1#64 _ pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut mF hwmF
        fun _ => ⟨hwf', hideal', hext', fun _ => hpost4⟩
    · -- sv != 0
      refine wp_mul_add (wp_store_array64 (addr_mul8_var (intPtrTmon work unit) _)
        (htmL ▸ httLt') (sep4_3 hsep) fun m1 hm1 => ?_)
      refine wp_mul_add (wp_step_shl_i64 (wp_step_or_i64
        (wp_store_array64 (addr_mul8_var (intPtrTcoef work unit) _)
          (htcL ▸ httLt') (sep4_4 (sep4_3_back hm1)) fun m2 hm2 => ?_)))
      refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 1) hh1
        (sep4_1 (sep4_4_back hm2)) fun m3 hm3 => ?_))
      refine wp_add_mul_add (wp_store_array64 (addr_add_c_mul8 work 64 _ (by decide) hspLt')
        (set_len hhB) hm3 fun m4 hm4 => ?_)
      refine wp_add_mul_add (wp_store_array64 (addr_add_c_mul8 work 128 _ (by decide) hspLt')
        (set_len (set_len hhLv)) hm4 fun m5 hm5 => ?_)
      refine wp_add_mul_add (wp_store_array64 (addr_add_c_mul8 work 192 _ (by decide) hspLt')
        (set_len (set_len (set_len hhI))) hm5 fun m6 hm6 => ?_)
      refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 2)
        (set_len (set_len (set_len (set_len hh2)))) hm6 fun mF hmF => ?_))
      dsimp only [Arg.val] at hmF
      have hpkH5 : (((((hdr.set 1 (hdr[1]'hh1 + 1)).set
          (64 + (hdr[2]'hh2).toNat) (hdr[1]'hh1)).set
          (128 + (hdr[2]'hh2).toNat) 1).set (192 + (hdr[2]'hh2).toNat) 0).set
          2 (hdr[2]'hh2 + 1)) =
          ((((hdr.set 1 (hdr.getD 1 0#64 + 1#64)).set
            (64 + (hdr.getD 2 0#64).toNat) (hdr.getD 1 0#64)).set
            (128 + (hdr.getD 2 0#64).toNat) 1#64).set
            (192 + (hdr.getD 2 0#64).toNat) 0#64).set
            2 (hdr.getD 2 0#64 + 1#64) := by
        rw [hsEq, htEq]; rfl
      have hpkM : tmon.set (hdr[1]'hh1).toNat 0 = tmon.set (hdr.getD 1 0#64).toNat 0#64 := by
        rw [htEq]; rfl
      have hpkC : tcoef.set (hdr[1]'hh1).toNat
          ((w.sshiftRight (((8 : BitVec 32).signExtend 64).toNat % 64)) <<<
            (((1 : BitVec 64).toNat) % 64) ||| 1) =
          tcoef.set (hdr.getD 1 0#64).toNat ((w.sshiftRight 8 <<< 1#64) ||| 1#64) := by
        rw [htEq]; rfl
      obtain ⟨hwf', hideal', hext', hpost4⟩ := int_eval_op1nz_finish hhL hpL htmL htcL hbpL
        hwf hideal hu58 hop1 hspLt httLt rfl hpkM hpkC hpkH5
      have hwmF := hre _ pool _ _ mF
        (set_len_eq (set_len_eq (set_len_eq (set_len_eq (set_len_eq hhL)))))
        hpL (set_len_eq htmL) (set_len_eq htcL) (sep4_1_back hmF)
      exact hQ 1#64 _ pool _ _ tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut mF hwmF
        fun _ => ⟨hwf', hideal', hext', fun _ => hpost4⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
