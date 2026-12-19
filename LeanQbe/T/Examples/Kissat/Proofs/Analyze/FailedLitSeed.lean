/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.FailedLitPost
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc Conflict-Seeding Helpers for `kissat_analyze_failed_literal` (`FailedLitSeed.lean`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure Arithmetic, Separation & `O(1)` Head-Step Micro-Kit -/

public theorem fl_bv32_zext64_mul4 (v : BitVec 32) :
    BitVec.setWidth 64 v * 4#64 = BitVec.ofNat 64 (4 * v.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, Common.bv32_setWidth64_toNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])

private theorem fl_bv32_zext64_eq_ofNat1 (v : BitVec 32) :
    BitVec.setWidth 64 v = BitVec.ofNat 64 (1 * v.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [Common.bv32_setWidth64_toNat, Nat.one_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))])

private theorem fl_lt_2p32_of_lt_2mv {x cv mv : Nat} (hx : x < 2 * cv) (hcv : cv ≤ mv)
    (hmv : mv < 2 * dimacsBound) : x < 2 ^ 32 :=
  Nat.lt_trans hx
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv)
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv (by decide)) (by decide)))

private theorem fl_u1_toNat {u : BitVec 64} {cv mv : Nat} (hu : u.toNat ≤ cv) (hcv : cv ≤ mv)
    (hmv : mv < 2 * dimacsBound) : (u + 1#64).toNat = u.toNat + 1 :=
  bv64_add1_toNat
    (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt (Nat.le_trans hu hcv) hmv) 1)
      (by decide))

private theorem sep_pull2 {X Y Z T : Mem 64 → Prop} :
    X ⋆ (Y ⋆ (Z ⋆ T)) = Z ⋆ (X ⋆ (Y ⋆ T)) := by rw [sep_comm_l Y Z, sep_comm_l X Z]

private theorem sep_pull3 {A B C X T : Mem 64 → Prop} :
    A ⋆ (B ⋆ (C ⋆ (X ⋆ T))) = X ⋆ (A ⋆ (B ⋆ (C ⋆ T))) := by
  rw [sep_comm_l C X, sep_comm_l B X, sep_comm_l A X]

private theorem sep_pull4 {A B C D X T : Mem 64 → Prop} :
    A ⋆ (B ⋆ (C ⋆ (D ⋆ (X ⋆ T)))) = X ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ T)))) := by
  rw [sep_comm_l D X, sep_comm_l C X, sep_comm_l B X, sep_comm_l A X]

private theorem sep_f1 {A B T : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ T)) m) :
    (B ⋆ (A ⋆ T)) m := sep_comm_l A B T ▸ h

private theorem sep_f2 {A B C T : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ T))) m) :
    (C ⋆ (A ⋆ (B ⋆ T))) m := sep_pull2 ▸ h

private theorem sep_f3 {A B C D T : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ T)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ T)))) m := sep_pull3 ▸ h

private theorem sep_f4 {A B C D E T : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ T))))) m) : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ T))))) m := sep_pull4 ▸ h

private theorem sep_u4 {A B C D E T : Mem 64 → Prop} {m : Mem 64}
    (h : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ T))))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ T))))) m :=
  sep_pull4.symm ▸ h

private theorem sep_focus_seed {H E V M L Rs Tr Tm Fd A W Rest Fh R : Mem 64 → Prop} :
    H ⋆ E ⋆ V ⋆ M ⋆ L ⋆ Rs ⋆ Tr ⋆ Tm ⋆ Fd ⋆ A ⋆ W ⋆ Rest ⋆ Fh ⋆ R =
    (H ⋆ (M ⋆ (L ⋆ (A ⋆ (W ⋆ (E ⋆ (V ⋆ (Rs ⋆ (Tr ⋆ (Tm ⋆ (Fd ⋆ (Rest ⋆ (Fh ⋆ R))))))))))))) := by
  simp only [sep_assoc]
  rw [sep_pull2 (X := E) (Y := V) (Z := M), sep_pull2 (X := E) (Y := V) (Z := L),
    sep_pull4 (A := Rs) (B := Tr) (C := Tm) (D := Fd) (X := A),
    sep_pull2 (X := E) (Y := V) (Z := A),
    sep_pull4 (A := Rs) (B := Tr) (C := Tm) (D := Fd) (X := W),
    sep_pull2 (X := E) (Y := V) (Z := W)]

private theorem fl_bytes_at_slice {hp : BitVec 64} {a b c : List UInt8} {off : Nat}
    {val : BitVec 64} (ha : a.length = off) (hb : b = Int.toBytes 8 val.toInt)
    (hc : c.length = 1152 - (off + 8)) (hoff : off + 8 ≤ 1152) :
    Eq ((a ++ b ++ c).At hp) = (cell64 (hp + BitVec.ofNat 64 off) val ⋆
      (Eq (a.At hp) ⋆ Eq (c.At (hp + BitVec.ofNat 64 (off + 8))))) := by
  have h2 : b.length = 8 := hb ▸ Int.toBytes_length _ _
  have hfit2 : 8 + (1152 - (off + 8)) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) 8) (by decide)
  have hfit1 : off + (8 + (1152 - (off + 8))) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.le_add_right off 8) hoff)
      (Nat.add_le_add_left (Nat.sub_le _ _) 8)) (by decide)
  rw [List.append_assoc,
    Mem.At_append_sep _ _ hp (by simp only [List.length_append, ha, h2, hc]; exact hfit1),
    Mem.At_append_sep _ _ _ (by simp only [h2, hc]; exact hfit2),
    ha, h2, hb, BitVec.add_assoc, ← BitVec.ofNat_add,
    ← sep_assoc, sep_comm (Eq (a.At hp)), sep_assoc]; rfl

private theorem fl_hdr_split {h : FullHdr} {hp : BitVec 64} {off : Nat} {val : BitVec 64}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) :
    Eq (h.At hp) = (cell64 (hp + BitVec.ofNat 64 off) val ⋆
      (Eq ((h.toBytes.take off).At hp) ⋆
       Eq ((h.toBytes.drop (off + 8)).At (hp + BitVec.ofNat 64 (off + 8))))) := by
  have hbl := FullHdr.toBytes_length h
  have hsp : h.toBytes = h.toBytes.take off ++ (h.toBytes.drop off).take 8 ++
      h.toBytes.drop (off + 8) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  change Eq (h.toBytes.At hp) = _; conv => lhs; rw [hsp]
  exact fl_bytes_at_slice
    (List.length_take_of_le (hbl.symm ▸ Nat.le_trans (Nat.le_add_right off 8) hoff))
    hslice (by rw [List.length_drop, hbl]) hoff

section StepComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem fl_zext32_64 {v : BitVec 32} {k : K1 rs i64}
    (hk : wp Γ Q X (k (v.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var v, ())) k) m :=
  head_wp_zext (va := v) rfl (by decide) hk

private theorem fl_add64 {a b : BitVec 64} {k : K1 rs i64} (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .var b, ())) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl hk

private theorem fl_add64_imm {a c : BitVec 64} {k : K1 rs i64} (hk : wp Γ Q X (k (a + c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .imm c, ())) k) m :=
  head_wp_add (va := a) (vb := c) rfl rfl hk

private theorem fl_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  fl_add64_imm <| wp_load_cell64 (by rw [fl_hdr_split hoff hslice, sep_assoc] at hm; exact hm) hk

private theorem fl_ld_hdr_trunc {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : K1 rs i32} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k (val.setWidth 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) fun ld => .let_ (Op.mk (.trunc 64 32) (.var ld, ())) k) m :=
  fl_ld_hdr hoff hslice hm <| head_wp_trunc (va := val) rfl (by decide) hk

private theorem fl_st_hdr {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v0 val : BitVec 64} {k : Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) (.var val) (.var p.fst) k) m :=
  fl_add64_imm <| wp_store_cell64 (by rw [fl_hdr_split hoff hslice, sep_assoc] at hm; exact hm)
    fun m' hm' => hk m' (by
      have hbl := FullHdr.toBytes_length h
      have hr : Eq (h'.At hp) = (cell64 (hp + BitVec.ofNat 64 off) val ⋆
          (Eq ((h.toBytes.take off).At hp) ⋆
           Eq ((h.toBytes.drop (off + 8)).At (hp + BitVec.ofNat 64 (off + 8))))) := by
        change Eq (h'.toBytes.At hp) = _; rw [← hupd]
        exact fl_bytes_at_slice
          (List.length_take_of_le (hbl.symm ▸ Nat.le_trans (Nat.le_add_right off 8) hoff))
          rfl (by rw [List.length_drop, hbl]) hoff
      rw [hr, sep_assoc]; exact hm')

private theorem fl_ld_arena {H M L T : Mem 64 → Prop} {pArena idx : BitVec 64}
    {ar : List (BitVec 32)} {k : BitVec 32 → Expr Val Cont rs} (hlt : idx.toNat < ar.length)
    (hm : (H ⋆ (M ⋆ (L ⋆ (array (t := i32) pArena ar ⋆ T)))) m)
    (hk : wp Γ Q X (k (ar[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var pArena, .var o.fst, ())) fun p =>
      .load i32 (.var p.fst) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <| fl_add64 <|
    wp_load_array (t := i32) (by decide)
      (show pArena + idx * 4#64 = pArena + BitVec.ofNat 64 (4 * idx.toNat) by
        rw [Common.bv64_mul4_eq])
      hlt (sep_f3 hm) hk

private theorem fl_ld_arena_add2 {H M L T : Mem 64 → Prop} {pArena : BitVec 64} {cr : BitVec 32}
    {ar : List (BitVec 32)} {k : BitVec 32 → Expr Val Cont rs}
    (hlt : (cr.setWidth 64 + 2#64).toNat < ar.length)
    (hm : (H ⋆ (M ⋆ (L ⋆ (array (t := i32) pArena ar ⋆ T)))) m)
    (hk : wp Γ Q X (k (ar[(cr.setWidth 64 + 2#64).toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var cr, ())) fun z =>
      .let_ (Op.mk (.add i64) (.var z.fst, .imm 2, ())) fun c2 =>
      .let_ (Op.mk (.mul i64) (.var c2.fst, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var pArena, .var o.fst, ())) fun p =>
      .load i32 (.var p.fst) k) m :=
  fl_zext32_64 <| fl_add64_imm <| fl_ld_arena hlt hm hk

private theorem fl_ld_arena_add3i {H M L T : Mem 64 → Prop} {pArena : BitVec 64} {cr i : BitVec 32}
    {ar : List (BitVec 32)} {k : BitVec 32 → Expr Val Cont rs}
    (hlt : (cr.setWidth 64 + 3#64 + i.setWidth 64).toNat < ar.length)
    (hm : (H ⋆ (M ⋆ (L ⋆ (array (t := i32) pArena ar ⋆ T)))) m)
    (hk : wp Γ Q X (k (ar[(cr.setWidth 64 + 3#64 + i.setWidth 64).toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var cr, ())) fun a1 =>
      .let_ (Op.mk (.add i64) (.var a1.fst, .imm 3, ())) fun a2 =>
      .let_ (Op.mk (.zext 32 64) (.var i, ())) fun a3 =>
      .let_ (Op.mk (.add i64) (.var a2.fst, .var a3.fst, ())) fun a4 =>
      .let_ (Op.mk (.mul i64) (.var a4.fst, .imm 4, ())) fun a5 =>
      .let_ (Op.mk (.add i64) (.var pArena, .var a5.fst, ())) fun a6 =>
      .load i32 (.var a6.fst) k) m :=
  fl_zext32_64 <| fl_add64_imm <| fl_zext32_64 <| fl_add64 <| fl_ld_arena hlt hm hk

private theorem fl_jnz_eq {n : Nat} {a b : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : a = b → wp Γ Q X e₁ m) (hF : a ≠ b → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var a, .var b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem fl_zext_uge_false {v : BitVec 32} {cv : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (hlt : v.toNat < cv.toNat) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var v, ())) fun z =>
      .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var z.fst, .var cv, ())) fun b =>
      .jnz (.var b.fst) e₁ e₂) m :=
  fl_zext32_64 <| head_wp_cmp_uge (va := v.setWidth 64) (vb := cv) rfl rfl <| head_wp_jnz rfl
    (fun ht => absurd (of_decide_eq_true ht)
      (Nat.not_le.mpr (Common.bv32_setWidth64_toNat v ▸ hlt)))
    (fun _ => hF)

private theorem fl_chk_cr3_al {h0 : FullHdr} {hp alen : BitVec 64} {cr : BitVec 32}
    {R : Mem 64 → Prop} {e₁ e₂ : Expr Val Cont rs} (hal_eq : h0.arena_len = alen)
    (hle : (cr.setWidth 64 + 3#64).toNat ≤ alen.toNat) (hm : (Eq (h0.At hp) ⋆ R) m)
    (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var cr, ())) fun z =>
      .let_ (Op.mk (.add i64) (.var z.fst, .imm 3, ())) fun c3 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 48, ())) fun pal =>
      .load i64 (.var pal.fst) fun al =>
      .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var c3.fst, .var al, ())) fun b =>
      .jnz (.var b.fst) e₁ e₂) m :=
  fl_zext32_64 <| fl_add64_imm <| fl_ld_hdr (by decide) (hal_eq ▸ FullHdr.slice_arena_len h0) hm <|
    head_wp_cmp_ugt (va := cr.setWidth 64 + 3#64) (vb := alen) rfl rfl <| head_wp_jnz rfl
      (fun ht => absurd (of_decide_eq_true ht) (Nat.not_lt.mpr hle)) (fun _ => hF)

private theorem fl_chk_crsz_al {h0 : FullHdr} {hp alen : BitVec 64} {cr csz : BitVec 32}
    {R : Mem 64 → Prop} {e₁ e₂ : Expr Val Cont rs} (hal_eq : h0.arena_len = alen)
    (hle : (cr.setWidth 64 + 3#64 + csz.setWidth 64).toNat ≤ alen.toNat)
    (hm : (Eq (h0.At hp) ⋆ R) m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var cr, ())) fun z =>
      .let_ (Op.mk (.add i64) (.var z.fst, .imm 3, ())) fun c3 =>
      .let_ (Op.mk (.zext 32 64) (.var csz, ())) fun zs =>
      .let_ (Op.mk (.add i64) (.var c3.fst, .var zs.fst, ())) fun cs =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 48, ())) fun pal =>
      .load i64 (.var pal.fst) fun al =>
      .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var cs.fst, .var al, ())) fun b =>
      .jnz (.var b.fst) e₁ e₂) m :=
  fl_zext32_64 <| fl_add64_imm <| fl_zext32_64 <| fl_add64 <|
    fl_ld_hdr (by decide) (hal_eq ▸ FullHdr.slice_arena_len h0) hm <|
    head_wp_cmp_ugt (va := cr.setWidth 64 + 3#64 + csz.setWidth 64) (vb := alen) rfl rfl <|
    head_wp_jnz rfl (fun ht => absurd (of_decide_eq_true ht) (Nat.not_lt.mpr hle)) (fun _ => hF)

end StepComb

/-! ## 2. Conflict-Seeding Expressions, Postcondition & Shared Step Helpers -/

@[expose] public noncomputable def flSeedBinExpr (hp pMark pLevel pWs1 cv : BitVec 64) (nf
    : BitVec 32)
    (Jseed : Cont [i64, .bool]) : Expr Val Cont [i64] :=
  let op64 (co : OpCode [i64, i64] [i64]) (a b : Arg Val i64) := Op.mk co (a, b, ())
  .let_ (op64 (.add i64) (.var hp) (.imm 536)) fun p1 =>
  .load i64 (.var p1.fst) fun ld0 =>
  .let_ (Op.mk (.trunc 64 32) (.var ld0, ())) fun c0 =>
  .let_ (op64 (.add i64) (.var hp) (.imm 544)) fun p2 =>
  .load i64 (.var p2.fst) fun ld1 =>
  .let_ (Op.mk (.trunc 64 32) (.var ld1, ())) fun c1 =>
  .group (sig := [[i64, .bool]]) (fun _ => .cons (fun p =>
      .jump Jseed (.var p.fst, .var p.snd.fst, ())) .nil) fun J60 =>
    .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var c0.fst, .var nf, ())) fun q0 =>
    .jnz (.var q0.fst) (.jump J60.fst (.imm 0, .imm true, ()))
      (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var c1.fst, .var nf, ())) fun q1 =>
       .jnz (.var q1.fst) (.jump J60.fst (.imm 0, .imm true, ()))
         (.let_ (Op.mk (.lshr i32) (.var c0.fst, .imm 1, ())) fun v0 =>
          .let_ (Op.mk (.lshr i32) (.var c1.fst, .imm 1, ())) fun v1 =>
          .let_ (Op.mk (.zext 32 64) (.var v0.fst, ())) fun z0 =>
          .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var z0.fst, .var cv, ())) fun b0 =>
          .jnz (.var b0.fst) (.ret (.imm 0, ()))
            (.let_ (Op.mk (.zext 32 64) (.var v1.fst, ())) fun z1 =>
             .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var z1.fst, .var cv, ())) fun b1 =>
             .jnz (.var b1.fst) (.ret (.imm 0, ()))
               (.group (sig := [[i64]]) (fun _ => .cons (fun u1 =>
                  .group (sig := [[i64]]) (fun _ => .cons (fun u2 =>
                      .jump J60.fst (.var u2.fst, .imm false, ())) .nil) fun J71 =>
                    .let_ (Op.mk (.zext 32 64) (.var v1.fst, ())) fun x1 =>
                    .let_ (op64 (.mul i64) (.var x1.fst) (.imm 4)) fun x2 =>
                    .let_ (op64 (.add i64) (.var pLevel) (.var x2.fst)) fun x3 =>
                    .load i32 (.var x3.fst) fun lv1 =>
                    .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var lv1, .imm 0, ())) fun x4 =>
                    .jnz (.var x4.fst)
                      (.let_ (Op.mk (.zext 32 64) (.var v1.fst, ())) fun y1 =>
                       .let_ (op64 (.add i64) (.var pMark) (.var y1.fst)) fun y2 =>
                       .load i8 (.var y2.fst) fun m1 =>
                       .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun t0 =>
                       .let_ (Op.mk (.zext 8 32) (.var m1, ())) fun zm =>
                       .let_ (Op.mk (.zext 8 32) (.var t0.fst, ())) fun zt =>
                       .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var zm.fst, .var zt.fst, ()))
                         fun eqm =>
                       .jnz (.var eqm.fst)
                         (.let_ (Op.mk (.zext 32 64) (.var v1.fst, ())) fun a1 =>
                          .let_ (op64 (.add i64) (.var pMark) (.var a1.fst)) fun a2 =>
                          .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun t1 =>
                          .store (t := i8) (.var t1.fst) (.var a2.fst)
                            (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun mcl1 =>
                             .load i64 (.var mcl1.fst) fun lm1 =>
                             .let_ (op64 (.mul i64) (.var lm1) (.imm 4)) fun w1 =>
                             .let_ (op64 (.add i64) (.var pWs1) (.var w1.fst)) fun w2 =>
                             .store (t := i32) (.var v1.fst) (.var w2.fst)
                               (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun mcl2 =>
                                .load i64 (.var mcl2.fst) fun lm2 =>
                                .let_ (op64 (.add i64) (.var lm2) (.imm 1)) fun lm3 =>
                                .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun mcl3 =>
                                .store (t := i64) (.var lm3.fst) (.var mcl3.fst)
                                  (.let_ (op64 (.add i64) (.var u1.fst) (.imm 1)) fun u1' =>
                                   .jump J71.fst (.var u1'.fst, ())))))
                         (.jump J71.fst (.var u1.fst, ())))
                      (.jump J71.fst (.var u1.fst, ()))) .nil) fun J69 =>
                .let_ (Op.mk (.zext 32 64) (.var v0.fst, ())) fun x1 =>
                .let_ (op64 (.mul i64) (.var x1.fst) (.imm 4)) fun x2 =>
                .let_ (op64 (.add i64) (.var pLevel) (.var x2.fst)) fun x3 =>
                .load i32 (.var x3.fst) fun lv0 =>
                .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var lv0, .imm 0, ())) fun x4 =>
                .jnz (.var x4.fst)
                  (.let_ (Op.mk (.zext 32 64) (.var v0.fst, ())) fun y1 =>
                   .let_ (op64 (.add i64) (.var pMark) (.var y1.fst)) fun y2 =>
                   .load i8 (.var y2.fst) fun m0 =>
                   .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun t0 =>
                   .let_ (Op.mk (.zext 8 32) (.var m0, ())) fun zm =>
                   .let_ (Op.mk (.zext 8 32) (.var t0.fst, ())) fun zt =>
                   .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var zm.fst, .var zt.fst, ())) fun eqm =>
                   .jnz (.var eqm.fst)
                     (.let_ (Op.mk (.zext 32 64) (.var v0.fst, ())) fun a1 =>
                      .let_ (op64 (.add i64) (.var pMark) (.var a1.fst)) fun a2 =>
                      .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun t1 =>
                      .store (t := i8) (.var t1.fst) (.var a2.fst)
                        (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun mcl1 =>
                         .load i64 (.var mcl1.fst) fun lm1 =>
                         .let_ (op64 (.mul i64) (.var lm1) (.imm 4)) fun w1 =>
                         .let_ (op64 (.add i64) (.var pWs1) (.var w1.fst)) fun w2 =>
                         .store (t := i32) (.var v0.fst) (.var w2.fst)
                           (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun mcl2 =>
                            .load i64 (.var mcl2.fst) fun lm2 =>
                            .let_ (op64 (.add i64) (.var lm2) (.imm 1)) fun lm3 =>
                            .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun mcl3 =>
                            .store (t := i64) (.var lm3.fst) (.var mcl3.fst)
                              (.let_ (op64 (.add i64) (.imm 0) (.imm 1)) fun u1' =>
                               .jump J69.fst (.var u1'.fst, ())))))
                     (.jump J69.fst (.imm 0, ())))
                  (.jump J69.fst (.imm 0, ()))))))

/-- Shared post-seeding predicate passed to `Jseed` by both `fl_seed_bin_wp` and
`fl_seed_large_wp`. -/
@[expose] public def FlSeedPost (F_cur : List (List Nat)) (cut : Nat) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop)
    (un : BitVec 64) (dn : Bool) (m1 : Mem 64) : Prop :=
  ∃ h1 vs1, un.toNat ≤ h.cur_vars.toNat ∧ FailedStateOk h h1 vs vs1 cut ∧
    (!dn → un.toNat = (flIdxs vs1.mark vs.trail h.trail_end.toNat).length ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause (flLits vs1.mark vs.trail h.trail_end.toNat))) ∧
    (FlFocusMem hp h h1 ext vs1 ⋆ F hp h1 ⋆ R) m1

private def FlSeedTail (hp : BitVec 64) (h h1 : FullHdr) (ext : List (BitVec 64))
    (vs1 : ArrVals) (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  array64 (hp - 2304#64) ext ⋆ (array (t := i8) h.values vs1.values ⋆
    (array (t := i32) h.reason vs1.reason ⋆ (array (t := i32) h.trail vs1.trail ⋆
      (array (t := i32) h.tmp_lits vs1.tmp_lits ⋆ (array (t := i32) h.frame_dec vs1.frame_dec ⋆
        (ArrSet h failedLitRestTags vs1 ⋆ (F hp h1 ⋆ R)))))))

private def FlSeedMem (hp : BitVec 64) (h h1 : FullHdr) (ext : List (BitVec 64))
    (vs1 : ArrVals) (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Eq (h1.At hp) ⋆ (array (t := i8) h.mark vs1.mark ⋆ (array (t := i32) h.level vs1.level ⋆
    (array (t := i32) h.arena vs1.arena ⋆ (array (t := i32) h.work_stk1 vs1.work_stk1 ⋆
      FlSeedTail hp h h1 ext vs1 F R))))

private def FlSeedMarkMem (hp : BitVec 64) (h h1 : FullHdr) (ext : List (BitVec 64))
    (vs1 : ArrVals) (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop)
    (v : Nat) : Mem 64 → Prop :=
  Eq (h1.At hp) ⋆ (array (t := i8) h.mark (vs1.mark.set v 1#8) ⋆
    (array (t := i32) h.level vs1.level ⋆ (array (t := i32) h.arena vs1.arena ⋆
      (array (t := i32) h.work_stk1 vs1.work_stk1 ⋆ FlSeedTail hp h h1 ext vs1 F R))))

private theorem flSeedMem_eq {hp : BitVec 64} {h h1 : FullHdr} {ext : List (BitVec 64)}
    {vs1 : ArrVals} {F : BitVec 64 → FullHdr → Mem 64 → Prop} {R : Mem 64 → Prop} :
    (FlFocusMem hp h h1 ext vs1 ⋆ F hp h1 ⋆ R) = FlSeedMem hp h h1 ext vs1 F R :=
  sep_focus_seed

private theorem fl_trail_of_pos {F0 : CNF Nat} {F_cur : List (List Nat)} {cut l : Nat}
    {h : FullHdr} {vs : ArrVals} (hw : FailedLitCutCoreInvW F0 F_cur cut h vs)
    (hl_lt : l < 2 * h.cur_vars.toNat) (hfals : vs.values[l]?.getD 0#8 = 255#8)
    (hpos : 0 < (vs.level[l / 2]?.getD 0#32).toNat) :
    ∃ m < h.trail_end.toNat, (vs.trail[m]?.getD 0#32).toNat = l ^^^ 1 :=
  hw.vals_pos_on_trail (l ^^^ 1) (litNeg_lt_two_mul hl_lt) ((hw.vals_neg_iff l hl_lt).mp hfals)
    (by rw [fl_xor1_div2]; exact hpos)

private theorem fl_seed_lit_skip {F0 : CNF Nat} {F_cur : List (List Nat)} {cut t q : Nat}
    {h : FullHdr} {vs : ArrVals} {mrk : List (BitVec 8)}
    (hw : FailedLitCutCoreInvW F0 F_cur cut h vs) (_ht_le : t ≤ h.trail_end.toNat)
    (hq_lt : q < 2 * h.cur_vars.toNat) (hfals : vs.values[q]?.getD 0#8 = 255#8)
    (hpos : 0 < (vs.level[q / 2]?.getD 0#32).toNat →
      mrk[q / 2]?.getD 0#8 ≠ 0#8 ∧ ∃ m < t, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) ∨ q ∈ flLits mrk vs.trail t := by
  by_cases hlv0 : (vs.level[q / 2]?.getD 0#32).toNat = 0
  · exact Or.inl (hw.vals_level0_sound (q ^^^ 1) (litNeg_lt_two_mul hq_lt)
      ((hw.vals_neg_iff q hq_lt).mp hfals) (by rw [fl_xor1_div2]; exact hlv0))
  · obtain ⟨hmrk, m, hm_t, hm_eq⟩ := hpos (Nat.pos_of_ne_zero hlv0)
    have hmem : m ∈ flIdxs mrk vs.trail t :=
      flIdxs_mem_iff.mpr ⟨hm_t, by rw [hm_eq, fl_xor1_div2]; exact hmrk⟩
    exact Or.inr (List.mem_map.mpr ⟨m, hmem, by rw [hm_eq, fl_xor1_xor1]⟩)

private theorem fl_check_mark_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {cut : Nat} {hp : BitVec 64} {h h1 : FullHdr}
    {ext : List (BitVec 64)} {vs vs1 : ArrVals}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {q : BitVec 32} {kPush kSkip : Expr Val Cont [i64]}
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs) (hok : FailedStateOk h h1 vs vs1 cut)
    (hq_lt : q.toNat < 2 * h.cur_vars.toNat) (hfals : vs.values[q.toNat]?.getD 0#8 = 255#8)
    (hm : FlSeedMem hp h h1 ext vs1 F R m)
    (hPush : 0 < (vs.level[q.toNat / 2]?.getD 0#32).toNat →
      vs1.mark[q.toNat / 2]?.getD 0#8 = 0#8 →
      ∀ m', FlSeedMarkMem hp h h1 ext vs1 F R (q.toNat / 2) m' → wp Γ Q X kPush m')
    (hSkip : ((cnfOfClauses F_cur).EntailsClause (cnfClause [q.toNat ^^^ 1]) ∨
      q.toNat ∈ flLits vs1.mark vs.trail h.trail_end.toNat) → wp Γ Q X kSkip m) :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var (q >>> (1 : Nat)), ())) fun x1 =>
       .let_ (Op.mk (.mul i64) (.var x1.fst, .imm 4, ())) fun x2 =>
       .let_ (Op.mk (.add i64) (.var h.level, .var x2.fst, ())) fun x3 =>
       .load i32 (.var x3.fst) fun llv =>
       .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var llv, .imm 0, ())) fun x4 =>
       .jnz (.var x4.fst)
         (.let_ (Op.mk (.zext 32 64) (.var (q >>> (1 : Nat)), ())) fun y1 =>
          .let_ (Op.mk (.add i64) (.var h.mark, .var y1.fst, ())) fun y2 =>
          .load i8 (.var y2.fst) fun mk =>
          .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun t0 =>
          .let_ (Op.mk (.zext 8 32) (.var mk, ())) fun zm =>
          .let_ (Op.mk (.zext 8 32) (.var t0.fst, ())) fun zt =>
          .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var zm.fst, .var zt.fst, ())) fun eqm =>
          .jnz (.var eqm.fst)
            (.let_ (Op.mk (.zext 32 64) (.var (q >>> (1 : Nat)), ())) fun d1 =>
             .let_ (Op.mk (.add i64) (.var h.mark, .var d1.fst, ())) fun d2 =>
             .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun t1 =>
             .store (t := i8) (.var t1.fst) (.var d2.fst) kPush)
            kSkip)
         kSkip) m := by
  have hmv : h1.max_vars = h.max_vars := by rw [hok.hdr]; rfl
  have hlvl_eq : vs1.level = vs.level := by rw [hok.vals]
  have hv_mv : q.toNat / 2 < h.max_vars.toNat :=
    Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hq_lt) hpre.lengths.cur_vars_le
  have hv_lvl : q.toNat / 2 < vs1.level.length := (hmv ▸ hok.len.level_len).symm ▸ hv_mv
  have hv_mrk : q.toNat / 2 < vs1.mark.length := (hmv ▸ hok.len.mark_len).symm ▸ hv_mv
  have hl_addr : h.level + (q >>> (1 : Nat)).setWidth 64 * 4#64 =
      h.level + BitVec.ofNat 64 (4 * (q.toNat / 2)) := by
    rw [fl_bv32_zext64_mul4, bv32_shr1_toNat]
  have hm_addr : h.mark + (q >>> (1 : Nat)).setWidth 64 =
      h.mark + BitVec.ofNat 64 (1 * (q.toNat / 2)) := by
    rw [fl_bv32_zext64_eq_ofNat1, bv32_shr1_toNat]
  have hlv_get : (vs.level[q.toNat / 2]?.getD 0#32).toNat = (vs1.level[q.toNat / 2]'hv_lvl).toNat :=
    by rw [← hlvl_eq, List.getElem?_eq_getElem hv_lvl, Option.getD_some]
  have hmk_get : vs1.mark[q.toNat / 2]?.getD 0#8 = vs1.mark[q.toNat / 2]'hv_mrk := by
    rw [List.getElem?_eq_getElem hv_mrk, Option.getD_some]
  have htr := fl_trail_of_pos hpre.core hq_lt hfals
  refine fl_zext32_64 <| head_wp_mul (va := (q >>> (1 : Nat)).setWidth 64) (vb := 4#64) rfl rfl <|
    fl_add64 <| wp_load_array (t := i32) (by decide) hl_addr hv_lvl (sep_f2 hm) <|
    head_wp_cmp_ugt (va := vs1.level[q.toNat / 2]'hv_lvl) (vb := 0#32) rfl rfl <|
    head_wp_jnz rfl (fun ht => ?_) (fun hf => hSkip <| fl_seed_lit_skip hpre.core (Nat.le_refl _)
      hq_lt hfals fun hpos => absurd (hlv_get ▸ hpos) (of_decide_eq_false hf))
  refine fl_zext32_64 <| fl_add64 <|
    wp_load_array (t := i8) (by decide) hm_addr hv_mrk (sep_f1 hm) <|
    head_wp_trunc_lit (v := 0#8) (by decide) rfl <|
    head_wp_zext (va := vs1.mark[q.toNat / 2]'hv_mrk) rfl (by decide) <|
    head_wp_zext_lit (v := 0#32) (by decide) rfl <|
    fl_jnz_eq (fun heq => ?_) (fun hne => hSkip <| fl_seed_lit_skip hpre.core (Nat.le_refl _)
      hq_lt hfals fun hp => ⟨fun hz => hne ((bv8_zext32_eq0_iff _).mpr (hmk_get ▸ hz)), htr hp⟩)
  exact fl_zext32_64 <| fl_add64 <| head_wp_trunc_lit (v := 1#8) (by decide) rfl <|
    wp_store_array (t := i8) (by decide) hm_addr hv_mrk (sep_f1 hm) fun m' hm' =>
      hPush (hlv_get.symm ▸ of_decide_eq_true ht)
        (hmk_get.symm ▸ (bv8_zext32_eq0_iff _).mp heq) m' (sep_f1 hm')

private theorem fl_seed_push_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {cut : Nat} {hp : BitVec 64} {h h1 : FullHdr}
    {ext : List (BitVec 64)} {vs vs1 : ArrVals}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {q : BitVec 32} {kDone : Expr Val Cont [i64]}
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs) (hcl1 : h.cur_level.toNat = 1)
    (hok : FailedStateOk h h1 vs vs1 cut) (hq_lt : q.toNat < 2 * h.cur_vars.toNat)
    (hfals : vs.values[q.toNat]?.getD 0#8 = 255#8)
    (hcut : (vs.level[q.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat →
      ∃ mc < cut, (vs.trail[mc]?.getD 0#32).toNat = q.toNat ^^^ 1)
    (hmrk0 : vs1.mark[q.toNat / 2]?.getD 0#8 = 0#8)
    (hlvl_pos : 0 < (vs.level[q.toNat / 2]?.getD 0#32).toNat)
    (hm : FlSeedMarkMem hp h h1 ext vs1 F R (q.toNat / 2) m)
    (hk : ∀ h2 vs2 m2, FailedStateOk h h2 vs vs2 cut →
      (flIdxs vs2.mark vs.trail h.trail_end.toNat).length =
        (flIdxs vs1.mark vs.trail h.trail_end.toNat).length + 1 →
      (∀ l ∈ flLits vs1.mark vs.trail h.trail_end.toNat,
        l ∈ flLits vs2.mark vs.trail h.trail_end.toNat) →
      ((cnfOfClauses F_cur).EntailsClause (cnfClause [q.toNat ^^^ 1]) ∨
        q.toNat ∈ flLits vs2.mark vs.trail h.trail_end.toNat) →
      FlSeedMem hp h h2 ext vs2 F R m2 → wp Γ Q X kDone m2) :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (.var hp, .imm 272, ())) fun mcl1 =>
       .load i64 (.var mcl1.fst) fun lm1 =>
       .let_ (Op.mk (.mul i64) (.var lm1, .imm 4, ())) fun w1 =>
       .let_ (Op.mk (.add i64) (.var h.work_stk1, .var w1.fst, ())) fun w2 =>
       .store (t := i32) (.var (q >>> (1 : Nat))) (.var w2.fst)
         (.let_ (Op.mk (.add i64) (.var hp, .imm 272, ())) fun mcl2 =>
          .load i64 (.var mcl2.fst) fun lm2 =>
          .let_ (Op.mk (.add i64) (.var lm2, .imm 1, ())) fun lm3 =>
          .let_ (Op.mk (.add i64) (.var hp, .imm 272, ())) fun mcl3 =>
          .store (t := i64) (.var lm3.fst) (.var mcl3.fst) kDone)) m := by
  have hq_t := fl_trail_of_pos hpre.core hq_lt hfals hlvl_pos
  have hlv_cl : (vs.level[q.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat := by
    obtain ⟨mt, hmt_te, hmt_eq⟩ := hq_t
    have hle := hpre.core.vals_lvl_le _ (hpre.core.trail_lits_lt mt hmt_te)
      (hpre.core.trail_vals_true mt hmt_te)
    rw [hmt_eq, fl_xor1_div2] at hle; rw [hcl1]; exact Nat.le_antisymm (hcl1 ▸ hle) hlvl_pos
  obtain ⟨hmcl_lt, hok2, hlen2, hpres2, hin2⟩ :=
    fl_push_step hpre.core hcl1 hok (Nat.le_refl _) hq_lt hmrk0 hlvl_pos hq_t (hcut hlv_cl)
  have hmv : h1.max_vars = h.max_vars := by rw [hok.hdr]; rfl
  have hmcl_ws : h1.min_clr_len.toNat < vs1.work_stk1.length := by
    rw [hok.len.work_stk1_len, hmv]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hmcl_lt hpre.lengths.cur_vars_le)
      (Nat.le_mul_of_pos_left _ (by decide))
  refine fl_ld_hdr (by decide) (FullHdr.slice_min_clr_len h1) hm <|
    head_wp_mul (va := h1.min_clr_len) (vb := 4#64) rfl rfl <| fl_add64 <|
    wp_store_array (t := i32) (by decide)
      (show h.work_stk1 + h1.min_clr_len * 4#64 =
        h.work_stk1 + BitVec.ofNat 64 (4 * h1.min_clr_len.toNat) by rw [Common.bv64_mul4_eq])
      hmcl_ws (sep_f4 hm) fun m1 hm1 => ?_
  have hm1' := sep_u4 hm1
  refine fl_ld_hdr (by decide) (FullHdr.slice_min_clr_len h1) hm1' <| fl_add64_imm <|
    fl_st_hdr (by decide) (FullHdr.slice_min_clr_len h1) (FullHdr.set_min_clr_len_toBytes h1 _)
      hm1' fun m2 hm2 => ?_
  let h2 := h1.set_min_clr_len (h1.min_clr_len + 1#64)
  let vs2 : ArrVals :=
    { vs1 with mark := vs1.mark.set (q.toNat / 2) 1#8,
               work_stk1 := vs1.work_stk1.set h1.min_clr_len.toNat (q >>> 1#32) }
  have htail : FlSeedTail hp h h1 ext vs1 F R = FlSeedTail hp h h2 ext vs2 F R := by
    dsimp only [FlSeedTail]; rw [hF hp h1 h2 rfl rfl rfl]; dsimp only [vs2]
    rw [← flRest_set_mark_ws1 h vs1 (vs1.mark.set (q.toNat / 2) 1#8)
      (vs1.work_stk1.set h1.min_clr_len.toNat (q >>> 1#32))]
  rw [htail] at hm2; exact hk h2 vs2 m2 hok2 hlen2 hpres2 hin2 hm2

/-! ## 3. Binary & Large Conflict-Seeding Proofs (`fl_seed_bin_wp`, `fl_seed_large_wp`) -/

public theorem fl_seed_bin_wp {Γ Q X}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h h0 : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {nf : BitVec 32} {m : Mem 64} {Jseed : Cont [i64, .bool]}
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs) (hcl1 : h.cur_level.toNat = 1)
    (hct1 : h.confl_type = 1#64) (hh0 : h0 = h.set_min_clr_len 0#64)
    (hok0 : FailedStateOk h h0 vs vs cut)
    (hm0 : (FlFocusMem hp h h0 ext vs ⋆ F hp h0 ⋆ R) m)
    (hJseed : ∀ un dn m1, FlSeedPost F_cur cut hp h ext vs F R un dn m1 → Jseed (un, dn, ()) m1) :
    wp Γ Q X (flSeedBinExpr hp h.mark h.level h.work_stk1 h.cur_vars nf Jseed) m := by
  rcases hpre.conflict_ok.1 with ⟨_, hc0_lt, hc1_lt, hf0, hf1, hent_bin⟩ | ⟨hne, _⟩
  · have hconfl2 := hpre.conflict_ok.2; rw [ite_eq_left hct1] at hconfl2
    have hct_eq0 : h0.confl_lit0 = h.confl_lit0 := by rw [hh0]; rfl
    have hct_eq1 : h0.confl_lit1 = h.confl_lit1 := by rw [hh0]; rfl
    let c0 := h.confl_lit0.setWidth 32; let c1 := h.confl_lit1.setWidth 32
    have hc0_to : c0.toNat = h.confl_lit0.toNat :=
      bv64_setWidth32_toNat
        (fl_lt_2p32_of_lt_2mv hc0_lt hpre.lengths.cur_vars_le hpre.lengths.max_vars_lt)
    have hc1_to : c1.toNat = h.confl_lit1.toNat :=
      bv64_setWidth32_toNat
        (fl_lt_2p32_of_lt_2mv hc1_lt hpre.lengths.cur_vars_le hpre.lengths.max_vars_lt)
    have hfl0_nil : flIdxs vs.mark vs.trail h.trail_end.toNat = [] :=
      flIdxs_eq_nil_of_zero fun j hj => hpre.mrk_zero ((vs.trail[j]?.getD 0#32).toNat / 2)
        (Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul (hpre.core.trail_lits_lt j hj))
          hpre.lengths.cur_vars_le)
    have hm0s : FlSeedMem hp h h0 ext vs F R m := flSeedMem_eq ▸ hm0
    dsimp only [flSeedBinExpr]
    refine fl_ld_hdr_trunc (by decide) (hct_eq0 ▸ FullHdr.slice_confl_lit0 h0) hm0s <|
      fl_ld_hdr_trunc (by decide) (hct_eq1 ▸ FullHdr.slice_confl_lit1 h0) hm0s ?_
    refine wp_join_group (ts := [i64, .bool])
      (fun xs m1 => FlSeedPost F_cur cut hp h ext vs F R xs.1 xs.2.1 m1)
      (fun _ ⟨un, dn, ⟨⟩⟩ m1 hst => by
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJseed un dn m1 hst)) ?_
    intro J60 hJ60
    have hdn_t : FlSeedPost F_cur cut hp h ext vs F R 0#64 true m :=
      ⟨h0, vs, Nat.zero_le _, hok0, fun h => Bool.noConfusion h, hm0⟩
    refine fl_jnz_eq (fun _ => head_wp_jump rfl rfl (hJ60 (0#64, true, ()) m hdn_t)) fun _ =>
      fl_jnz_eq (fun _ => head_wp_jump rfl rfl (hJ60 (0#64, true, ()) m hdn_t)) fun _ =>
      head_wp_lshr_imm (va := c0) (c := 1) rfl rfl <|
      head_wp_lshr_imm (va := c1) (c := 1) rfl rfl <|
      fl_zext_uge_false (by rw [bv32_shr1_toNat, hc0_to]; exact Nat.div_lt_of_lt_mul hc0_lt) <|
      fl_zext_uge_false (by rw [bv32_shr1_toNat, hc1_to]; exact Nat.div_lt_of_lt_mul hc1_lt) ?_
    refine wp_join_group (ts := [i64])
      (fun xs m1 => ∃ ha vsa, xs.1.toNat ≤ h.cur_vars.toNat ∧ FailedStateOk h ha vs vsa cut ∧
        xs.1.toNat = (flIdxs vsa.mark vs.trail h.trail_end.toNat).length ∧
        ((cnfOfClauses F_cur).EntailsClause (cnfClause [c0.toNat ^^^ 1]) ∨
          c0.toNat ∈ flLits vsa.mark vs.trail h.trail_end.toNat) ∧
        FlSeedMem hp h ha ext vsa F R m1) ?_ ?_
    · rintro _ ⟨u1, ⟨⟩⟩ m1 ⟨ha, vsa, hu1_le, hoka, hu1_eq, hc0_in, hm1⟩
      rw [Blocks.get_here]
      refine wp_join_group (ts := [i64])
        (fun xs m2 => ∃ hb vsb, xs.1.toNat ≤ h.cur_vars.toNat ∧ FailedStateOk h hb vs vsb cut ∧
          xs.1.toNat = (flIdxs vsb.mark vs.trail h.trail_end.toNat).length ∧
          ((cnfOfClauses F_cur).EntailsClause (cnfClause [c0.toNat ^^^ 1]) ∨
            c0.toNat ∈ flLits vsb.mark vs.trail h.trail_end.toNat) ∧
          ((cnfOfClauses F_cur).EntailsClause (cnfClause [c1.toNat ^^^ 1]) ∨
            c1.toNat ∈ flLits vsb.mark vs.trail h.trail_end.toNat) ∧
          FlSeedMem hp h hb ext vsb F R m2) ?_ ?_
      · rintro _ ⟨u2, ⟨⟩⟩ m2 ⟨hb, vsb, hu2_le, hokb, hu2_eq, hc0_b, hc1_b, hm2⟩
        rw [Blocks.get_here]
        have hent_sb : (cnfOfClauses F_cur).EntailsClause
            (cnfClause (flLits vsb.mark vs.trail h.trail_end.toNat)) := by
          refine fl_entails_of_clause (hc0_to ▸ hc1_to ▸ hent_bin) fun q hq => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl; exact hc0_b; exact hc1_b
        exact head_wp_jump rfl rfl (hJ60 (u2, false, ()) m2
          ⟨hb, vsb, hu2_le, hokb, fun _ => ⟨hu2_eq, hent_sb⟩, flSeedMem_eq.symm ▸ hm2⟩)
      · intro J71 hJ71
        refine fl_check_mark_wp hpre hoka (hc1_to ▸ hc1_lt) (hc1_to ▸ hf1) hm1
          (fun hlvl_pos hmrk0 m1' hm1' =>
            fl_seed_push_wp hF hpre hcl1 hoka (hc1_to ▸ hc1_lt) (hc1_to ▸ hf1)
              (hc1_to ▸ hconfl2.2) hmrk0 hlvl_pos hm1' fun hb vsb m2 hokb hlen hpres hc1_in hm2 =>
              fl_add64_imm <| head_wp_jump rfl rfl <| by
                have hu2 : (u1 + 1#64).toNat =
                    (flIdxs vsb.mark vs.trail h.trail_end.toNat).length := by
                  rw [fl_u1_toNat hu1_le hpre.lengths.cur_vars_le hpre.lengths.max_vars_lt,
                    hu1_eq, hlen]
                exact hJ71 (u1 + 1#64, ()) m2
                  ⟨hb, vsb, hu2 ▸ Nat.le_trans (flIdxs_length_le _ _ _) hpre.lengths.trail_end_le,
                    hokb, hu2, hc0_in.elim Or.inl fun h => Or.inr (hpres _ h), hc1_in, hm2⟩)
          fun hc1_in => head_wp_jump rfl rfl (hJ71 (u1, ()) m1
            ⟨ha, vsa, hu1_le, hoka, hu1_eq, hc0_in, hc1_in, hm1⟩)
    · intro J69 hJ69
      refine fl_check_mark_wp hpre hok0 (hc0_to ▸ hc0_lt) (hc0_to ▸ hf0) hm0s
        (fun hlvl_pos hmrk0 m1' hm1' =>
          fl_seed_push_wp hF hpre hcl1 hok0 (hc0_to ▸ hc0_lt) (hc0_to ▸ hf0)
            (hc0_to ▸ hconfl2.1) hmrk0 hlvl_pos hm1' fun ha vsa m1 hoka hlen _ hc0_in hm1 =>
            head_wp_add (va := 0#64) (vb := 1#64) rfl rfl <| head_wp_jump rfl rfl <| by
              have hu1 : (0#64 + 1#64).toNat =
                  (flIdxs vsa.mark vs.trail h.trail_end.toNat).length := by
                rw [hlen, hfl0_nil]; rfl
              exact hJ69 (0#64 + 1#64, ()) m1
                ⟨ha, vsa, hu1 ▸ Nat.le_trans (flIdxs_length_le _ _ _) hpre.lengths.trail_end_le,
                  hoka, hu1, hc0_in, hm1⟩)
        fun hc0_in => head_wp_jump rfl rfl (hJ69 (0#64, ()) m
          ⟨h0, vs, Nat.zero_le _, hok0, by rw [hfl0_nil]; rfl, hc0_in, hm0s⟩)
  · exact absurd (hct1.symm.trans hne) (by decide)

@[expose] public noncomputable def flSeedLargeExpr (hp pMark pLevel pArena pWs1 cv : BitVec 64)
    (nf : BitVec 32)
    (Jseed : Cont [i64, .bool]) : Expr Val Cont [i64] :=
  let op64 (co : OpCode [i64, i64] [i64]) (a b : Arg Val i64) := Op.mk co (a, b, ())
  .let_ (op64 (.add i64) (.var hp) (.imm 176)) fun p1 =>
  .load i64 (.var p1.fst) fun ld =>
  .let_ (Op.mk (.trunc 64 32) (.var ld, ())) fun cr =>
  .let_ (Op.mk (.zext 32 64) (.var cr.fst, ())) fun zcr =>
  .let_ (op64 (.add i64) (.var zcr.fst) (.imm 3)) fun cr3 =>
  .let_ (op64 (.add i64) (.var hp) (.imm 48)) fun pal =>
  .load i64 (.var pal.fst) fun al =>
  .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var cr3.fst, .var al, ())) fun b0 =>
  .jnz (.var b0.fst) (.ret (.imm 0, ()))
    (.let_ (Op.mk (.zext 32 64) (.var cr.fst, ())) fun zcr2 =>
     .let_ (op64 (.add i64) (.var zcr2.fst) (.imm 2)) fun cr2 =>
     .let_ (op64 (.mul i64) (.var cr2.fst) (.imm 4)) fun off2 =>
     .let_ (op64 (.add i64) (.var pArena) (.var off2.fst)) fun pa2 =>
     .load i32 (.var pa2.fst) fun csz =>
     .let_ (Op.mk (.zext 32 64) (.var cr.fst, ())) fun zcr3 =>
     .let_ (op64 (.add i64) (.var zcr3.fst) (.imm 3)) fun cr3' =>
     .let_ (Op.mk (.zext 32 64) (.var csz, ())) fun zcsz =>
     .let_ (op64 (.add i64) (.var cr3'.fst) (.var zcsz.fst)) fun crsz =>
     .let_ (op64 (.add i64) (.var hp) (.imm 48)) fun pal2 =>
     .load i64 (.var pal2.fst) fun al2 =>
     .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var crsz.fst, .var al2, ())) fun b1 =>
     .jnz (.var b1.fst) (.ret (.imm 0, ()))
       (.group (sig := [[i64, .bool, i32]]) (fun _ => .cons (fun p =>
           .jump Jseed (.var p.fst, .var p.snd.fst, ())) .nil) fun J74 =>
         .group (sig := [[i64, i32]]) (fun J75 => .cons (fun p =>
           .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p.snd.fst, .var csz, ())) fun cmp =>
           .jnz (.var cmp.fst)
             (.let_ (Op.mk (.zext 32 64) (.var cr.fst, ())) fun a1 =>
              .let_ (op64 (.add i64) (.var a1.fst) (.imm 3)) fun a2 =>
              .let_ (Op.mk (.zext 32 64) (.var p.snd.fst, ())) fun a3 =>
              .let_ (op64 (.add i64) (.var a2.fst) (.var a3.fst)) fun a4 =>
              .let_ (op64 (.mul i64) (.var a4.fst) (.imm 4)) fun a5 =>
              .let_ (op64 (.add i64) (.var pArena) (.var a5.fst)) fun a6 =>
              .load i32 (.var a6.fst) fun lit =>
              .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var lit, .var nf, ())) fun eqnf =>
              .jnz (.var eqnf.fst) (.jump J74.fst (.var p.fst, .imm true, .var p.snd.fst, ()))
                (.let_ (Op.mk (.lshr i32) (.var lit, .imm 1, ())) fun lv =>
                 .let_ (Op.mk (.zext 32 64) (.var lv.fst, ())) fun zlv =>
                 .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var zlv.fst, .var cv, ())) fun oob =>
                 .jnz (.var oob.fst)
                   (.call (as := [i64]) (bs := []) "kissat_reset_analyzed" (.var hp, ()) fun _ =>
                     .ret (.imm 0, ()))
                   (.group (sig := [[i64]]) (fun _ => .cons (fun un =>
                       .let_ (Op.mk (.add i32) (.var p.snd.fst, .imm 1, ())) fun i1 =>
                       .jump J75.fst (.var un.fst, .var i1.fst, ())) .nil) fun J90 =>
                     .let_ (Op.mk (.zext 32 64) (.var lv.fst, ())) fun x1 =>
                     .let_ (op64 (.mul i64) (.var x1.fst) (.imm 4)) fun x2 =>
                     .let_ (op64 (.add i64) (.var pLevel) (.var x2.fst)) fun x3 =>
                     .load i32 (.var x3.fst) fun llv =>
                     .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var llv, .imm 0, ())) fun x4 =>
                     .jnz (.var x4.fst)
                       (.let_ (Op.mk (.zext 32 64) (.var lv.fst, ())) fun y1 =>
                        .let_ (op64 (.add i64) (.var pMark) (.var y1.fst)) fun y2 =>
                        .load i8 (.var y2.fst) fun mk =>
                        .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun t0 =>
                        .let_ (Op.mk (.zext 8 32) (.var mk, ())) fun zm =>
                        .let_ (Op.mk (.zext 8 32) (.var t0.fst, ())) fun zt =>
                        .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var zm.fst, .var zt.fst, ()))
                          fun eqm =>
                        .jnz (.var eqm.fst)
                          (.let_ (Op.mk (.zext 32 64) (.var lv.fst, ())) fun d1 =>
                           .let_ (op64 (.add i64) (.var pMark) (.var d1.fst)) fun d2 =>
                           .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun t1 =>
                           .store (t := i8) (.var t1.fst) (.var d2.fst)
                             (.group (sig := [[]]) (fun _ => .cons (fun _ =>
                                 .let_ (op64 (.add i64) (.var p.fst) (.imm 1)) fun u1 =>
                                 .jump J90.fst (.var u1.fst, ())) .nil) fun J106 =>
                               .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m1 =>
                               .load i64 (.var m1.fst) fun lm1 =>
                               .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var lm1, .var cv, ()))
                                 fun b2 =>
                               .jnz (.var b2.fst)
                                 (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m2 =>
                                  .load i64 (.var m2.fst) fun lm2 =>
                                  .let_ (op64 (.mul i64) (.var lm2) (.imm 4)) fun w1 =>
                                  .let_ (op64 (.add i64) (.var pWs1) (.var w1.fst)) fun w2 =>
                                  .store (t := i32) (.var lv.fst) (.var w2.fst)
                                    (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m3 =>
                                     .load i64 (.var m3.fst) fun lm3 =>
                                     .let_ (op64 (.add i64) (.var lm3) (.imm 1)) fun lm4 =>
                                     .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun m4 =>
                                     .store (t := i64) (.var lm4.fst) (.var m4.fst)
                                       (.jump J106.fst ())))
                                 (.jump J106.fst ())))
                          (.jump J90.fst (.var p.fst, ())))
                       (.jump J90.fst (.var p.fst, ())))))
             (.jump J74.fst (.var p.fst, .imm false, .var p.snd.fst, ()))) .nil)
         fun J75 => .jump J75.fst (.imm 0, .imm 0, ())))

public theorem fl_seed_large_wp {Γ Q X}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h h0 : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {nf : BitVec 32} {m : Mem 64} {Jseed : Cont [i64, .bool]}
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs) (hcl1 : h.cur_level.toNat = 1)
    (hct_ne : h.confl_type ≠ 1#64) (hh0 : h0 = h.set_min_clr_len 0#64)
    (hok0 : FailedStateOk h h0 vs vs cut)
    (hm0 : (FlFocusMem hp h h0 ext vs ⋆ F hp h0 ⋆ R) m)
    (hJseed : ∀ un dn m1, FlSeedPost F_cur cut hp h ext vs F R un dn m1 → Jseed (un, dn, ()) m1) :
    wp Γ Q X (flSeedLargeExpr hp h.mark h.level h.arena h.work_stk1 h.cur_vars nf Jseed) m := by
  have hw0 := hpre.core
  rcases hpre.conflict_ok.1 with ⟨h1, _⟩ | ⟨_, href, hng, hfals⟩
  · exact absurd h1 hct_ne
  · have hconfl2 := hpre.conflict_ok.2; rw [ite_eq_right hct_ne] at hconfl2
    have hwf := hw0.arena.refs_wf _ href
    have hcr0_eq : h0.confl_ref = h.confl_ref := by rw [hh0]; rfl
    have hal0_eq : h0.arena_len = h.arena_len := by rw [hh0]; rfl
    have hal_lt32 : h.arena_len.toNat < 2 ^ 32 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt hpre.lengths.arena_len_le hpre.lengths.arena_cap_lt)
        (by decide)
    let cr32 := h.confl_ref.setWidth 32
    have hcr_to : cr32.toNat = h.confl_ref.toNat :=
      bv64_setWidth32_toNat
        (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hwf.1)
          (Nat.le_of_lt hal_lt32))
    obtain ⟨hcr2_lt, hcsz_eq, hcsz_bd, hcsz_lits_len⟩ :=
      fl_arena_clause_sz hpre.lengths hok0.len rfl hal0_eq hcr_to
        ⟨hwf.1, hwf.2.1, Nat.le_trans hwf.2.2.1 hwf.2.2.2.1⟩
    let csz := vs.arena[(cr32.setWidth 64 + 2#64).toNat]'hcr2_lt
    have hcsz_le : h.confl_ref.toNat + 3 + csz.toNat ≤ h.arena_len.toNat :=
      hcsz_eq.symm ▸ Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
    have hcr3_to : (cr32.setWidth 64 + 3#64).toNat = h.confl_ref.toNat + 3 := by
      rw [bv64_add3_toNat (by
          rw [Common.bv32_setWidth64_toNat, hcr_to]
          exact Nat.lt_trans (Nat.lt_of_le_of_lt hwf.1 hal_lt32) (by decide)),
        Common.bv32_setWidth64_toNat, hcr_to]
    have hcrsz_to : (cr32.setWidth 64 + 3#64 + csz.setWidth 64).toNat =
        h.confl_ref.toNat + 3 + csz.toNat := by
      rw [bv64_add3_zext_toNat (by
          rw [Common.bv32_setWidth64_toNat, hcr_to]
          exact Nat.lt_trans (Nat.lt_of_le_of_lt hcsz_le hal_lt32) (by decide)),
        Common.bv32_setWidth64_toNat, hcr_to]
    have hfl0_nil : flIdxs vs.mark vs.trail h.trail_end.toNat = [] :=
      flIdxs_eq_nil_of_zero fun j hj => hpre.mrk_zero ((vs.trail[j]?.getD 0#32).toNat / 2)
        (Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul (hw0.trail_lits_lt j hj))
          hpre.lengths.cur_vars_le)
    have hm0s : FlSeedMem hp h h0 ext vs F R m := flSeedMem_eq ▸ hm0
    dsimp only [flSeedLargeExpr]
    refine fl_ld_hdr_trunc (by decide) (hcr0_eq ▸ FullHdr.slice_confl_ref h0) hm0s <|
      fl_chk_cr3_al hal0_eq (hcr3_to.symm ▸ hwf.1) hm0s <|
      fl_ld_arena_add2 hcr2_lt hm0s <|
      fl_chk_crsz_al hal0_eq (hcrsz_to.symm ▸ hcsz_le) hm0s ?_
    refine wp_join_group (ts := [i64, .bool, i32])
      (fun xs m1 => FlSeedPost F_cur cut hp h ext vs F R xs.1 xs.2.1 m1)
      (fun _ ⟨un, dn, _, ⟨⟩⟩ m1 hst => by
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJseed un dn m1 hst)) ?_
    intro J74 hJ74
    refine wp_loop_group
      (fun n xs m1 => ∃ hi vsi, xs.2.1.toNat ≤ csz.toNat ∧ csz.toNat - xs.2.1.toNat = n ∧
        FailedStateOk h hi vs vsi cut ∧
        xs.1.toNat = (flIdxs vsi.mark vs.trail h.trail_end.toNat).length ∧
        (∀ q ∈ (arenaClauseLits vs.arena h.confl_ref.toNat).take xs.2.1.toNat,
          (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) ∨
          q ∈ flLits vsi.mark vs.trail h.trail_end.toNat) ∧
        FlSeedMem hp h hi ext vsi F R m1) ?_ ?_
    · rintro J75 _ ⟨ui, i, ⟨⟩⟩ m1 ih ⟨hi, vsi, hi_le, hμ, hoki, hui_eq, hcovi, hm1⟩
      rw [Blocks.get_here]
      have hui_bd : ui.toNat ≤ h.cur_vars.toNat :=
        Nat.le_trans (hui_eq ▸ flIdxs_length_le _ _ _) hpre.lengths.trail_end_le
      refine head_wp_cmp_ult (va := i) (vb := csz) rfl rfl <|
        head_wp_jnz rfl (fun ht => ?_) (fun hf => ?_)
      · have hi_lt : i.toNat < csz.toNat := of_decide_eq_true ht
        have har_i : vsi.arena = vs.arena := by rw [hoki.vals]
        obtain ⟨hlit_ar, hlit_ll, hlit_get, hlit_mem⟩ :=
          fl_arena_clause_lit hpre.lengths hoki.len har_i hcr_to hcsz_bd (hcsz_eq ▸ hi_lt)
        let lit := vsi.arena[(cr32.setWidth 64 + 3#64 + i.setWidth 64).toNat]'hlit_ar
        have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat :=
          hw0.arena.lits_lt _ href hng _ hlit_mem
        have hi1_to : (i + 1#32).toNat = i.toNat + 1 := bv32_add1_toNat hi_lt csz.isLt
        refine fl_ld_arena_add3i hlit_ar hm1 <|
          fl_jnz_eq (fun _ => head_wp_jump rfl rfl (hJ74 (ui, true, i, ()) m1
            ⟨hi, vsi, hui_bd, hoki, fun h => Bool.noConfusion h, flSeedMem_eq.symm ▸ hm1⟩))
            fun _ =>
          head_wp_lshr_imm (va := lit) (c := 1) rfl rfl <|
          fl_zext_uge_false (by rw [bv32_shr1_toNat]; exact Nat.div_lt_of_lt_mul hlit_lt) ?_
        refine wp_join_group (ts := [i64])
          (fun xs m2 => ∃ hi' vsi', FailedStateOk h hi' vs vsi' cut ∧
            xs.1.toNat = (flIdxs vsi'.mark vs.trail h.trail_end.toNat).length ∧
            (∀ q ∈ (arenaClauseLits vs.arena h.confl_ref.toNat).take (i.toNat + 1),
              (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) ∨
              q ∈ flLits vsi'.mark vs.trail h.trail_end.toNat) ∧
            FlSeedMem hp h hi' ext vsi' F R m2) ?_ ?_
        · rintro _ ⟨ui', ⟨⟩⟩ m2 ⟨hi', vsi', hok', hui', hcov', hm2⟩
          rw [Blocks.get_here]
          exact head_wp_add (va := i) (vb := 1#32) rfl rfl <| head_wp_jump rfl rfl <|
            ih (csz.toNat - (i + 1#32).toNat) (ui', i + 1#32, ()) m2
              (hμ ▸ hi1_to.symm ▸ Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self i.toNat))
              ⟨hi', vsi', hi1_to.symm ▸ Nat.succ_le_of_lt hi_lt, rfl, hok', hui',
                hi1_to.symm ▸ hcov', hm2⟩
        · intro J90 hJ90
          refine fl_check_mark_wp hpre hoki hlit_lt (hfals _ hlit_mem) hm1
            (fun hlvl_pos hmrk0 m2 hm2 => ?_)
            fun hlit_in => head_wp_jump rfl rfl (hJ90 (ui, ()) m1 ⟨hi, vsi, hoki, hui_eq,
              fl_take_succ_list _ hlit_ll _ hcovi (hlit_get ▸ hlit_in), hm1⟩)
          have hmcl_lt : hi.min_clr_len.toNat < h.cur_vars.toNat :=
            have hcv_i : hi.cur_vars = h.cur_vars := by rw [hoki.hdr]; rfl
            hcv_i ▸ (anaMarksCov_push hoki.len.max_vars_lt hoki.len.cur_vars_le
              hoki.len.mark_len hoki.len.work_stk1_len hoki.cov
              (hcv_i.symm ▸ Nat.div_lt_of_lt_mul hlit_lt) hmrk0 (by decide : 1#8 ≠ 0#8)).1
          refine wp_join_group (ts := [])
            (fun _ m3 => ∃ hi' vsi', FailedStateOk h hi' vs vsi' cut ∧
              (ui + 1#64).toNat = (flIdxs vsi'.mark vs.trail h.trail_end.toNat).length ∧
              (∀ q ∈ (arenaClauseLits vs.arena h.confl_ref.toNat).take (i.toNat + 1),
                (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) ∨
                q ∈ flLits vsi'.mark vs.trail h.trail_end.toNat) ∧
              FlSeedMem hp h hi' ext vsi' F R m3) ?_ ?_
          · rintro _ ⟨⟩ m3 ⟨hi', vsi', hok', hui', hcov', hm3⟩
            rw [Blocks.get_here]
            exact fl_add64_imm <| head_wp_jump rfl rfl <|
              hJ90 (ui + 1#64, ()) m3 ⟨hi', vsi', hok', hui', hcov', hm3⟩
          · intro J106 hJ106
            exact fl_ld_hdr (by decide) (FullHdr.slice_min_clr_len hi) hm2 <|
              head_wp_cmp_ult (va := hi.min_clr_len) (vb := h.cur_vars) rfl rfl <|
              head_wp_jnz rfl (fun _ =>
                fl_seed_push_wp hF hpre hcl1 hoki hlit_lt (hfals _ hlit_mem)
                  (hconfl2 _ hlit_mem) hmrk0 hlvl_pos hm2
                  fun hi' vsi' m3 hok2 hlen2 hpres2 hlit_in hm3 =>
                    head_wp_jump rfl rfl <| hJ106 () m3
                      ⟨hi', vsi', hok2,
                        by rw [fl_u1_toNat hui_bd hpre.lengths.cur_vars_le
                            hpre.lengths.max_vars_lt, hlen2, hui_eq],
                        fl_take_succ_list _ hlit_ll _
                          (fun q hq => (hcovi q hq).elim Or.inl fun hm => Or.inr (hpres2 q hm))
                          (hlit_get ▸ hlit_in), hm3⟩)
                (fun hne => absurd hmcl_lt (of_decide_eq_false hne))
      · have htake_all : (arenaClauseLits vs.arena h.confl_ref.toNat).take i.toNat =
            arenaClauseLits vs.arena h.confl_ref.toNat := by
          rw [Nat.le_antisymm hi_le (Nat.le_of_not_lt (of_decide_eq_false hf)),
            hcsz_eq, ← hcsz_lits_len]
          exact List.take_length
        rw [htake_all] at hcovi
        exact head_wp_jump rfl rfl (hJ74 (ui, false, i, ()) m1
          ⟨hi, vsi, hui_bd, hoki, fun _ => ⟨hui_eq,
            fl_entails_of_clause (hw0.arena.entails _ href hng) hcovi⟩,
            flSeedMem_eq.symm ▸ hm1⟩)
    · intro J75 hJ75
      exact head_wp_jump rfl rfl (hJ75 _ (0#64, 0#32, ()) m
        ⟨h0, vs, Nat.zero_le _, rfl, hok0, by rw [hfl0_nil]; rfl,
          fun _ hq => absurd hq (List.not_mem_nil), hm0s⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
