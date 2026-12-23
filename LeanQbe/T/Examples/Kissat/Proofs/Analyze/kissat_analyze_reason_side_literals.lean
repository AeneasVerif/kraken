/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze
public import LeanQbe.T.Examples.Kissat.Src.Analyze
public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_analyze_reason_side_literals`
(`Proofs.Analyze.kissat_analyze_reason_side_literals`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Src.Analyze
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat`, `BitVec`, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem ar_sub_succ_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)

private theorem ar_lt_two_mul {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < 2 * c :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 h2) (Nat.le_mul_of_pos_left c (by decide))

private theorem ar_ofNat64_sw32 (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, Common.bv32_setWidth64_toNat,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem ar_addr_u8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) := by
  congr 1; rw [show i8.bytes = 1 from rfl, Nat.one_mul, ar_ofNat64_sw32]

private theorem ar_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  congr 1; rw [← Common.bv64_mul4_eq, Common.bv32_setWidth64_toNat]; rfl

private theorem ar_addr_u64 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  congrArg (base + ·) (Common.bv64_mul4_eq idx).symm

private theorem ar_addr_add2 (base : BitVec 64) (r : BitVec 32) :
    base + (r.setWidth 64 + 2#64) * 4#64 = base + BitVec.ofNat 64 (i32.bytes * (r.toNat + 2)) := by
  congr 1
  change (r.setWidth 64 + 2#64) * 4#64 = BitVec.ofNat 64 (4 * (r.toNat + 2))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, ar_ofNat64_sw32, BitVec.mul_comm]

private theorem ar_addr_add3_j (base : BitVec 64) (r j : BitVec 32) :
    base + (r.setWidth 64 + 3#64 + j.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (r.toNat + 3 + j.toNat)) := by
  congr 1
  change (r.setWidth 64 + 3#64 + j.setWidth 64) * 4#64 =
    BitVec.ofNat 64 (4 * (r.toNat + 3 + j.toNat))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_add, ar_ofNat64_sw32 r, ar_ofNat64_sw32 j,
    BitVec.mul_comm]

private theorem bv32_zext_add3_toNat (x : BitVec 32) :
    (x.setWidth 64 + 3).toNat = x.toNat + 3 := by
  rw [BitVec.toNat_add, Common.bv32_setWidth64_toNat, show (3 : BitVec 64).toNat = 3 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right x.isLt 3) (by decide))]

private theorem bv32_zext_add3_add_toNat (x y : BitVec 32) :
    (x.setWidth 64 + 3 + y.setWidth 64).toNat = x.toNat + 3 + y.toNat := by
  rw [BitVec.toNat_add, bv32_zext_add3_toNat x, Common.bv32_setWidth64_toNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right x.isLt 3) y.isLt)
      (by decide))]

section SepKit
variable {A B C D E F G H X Y : Mem 64 → Prop} {m : Mem 64}

private theorem sep_pull1 : A ⋆ (B ⋆ C) = B ⋆ (A ⋆ C) := sep_comm_l A B C
private theorem sep_pull2 : A ⋆ (B ⋆ (C ⋆ D)) = C ⋆ (A ⋆ (B ⋆ D)) := by
  rw [sep_comm_l B C, sep_comm_l A C]
private theorem sep_pull3 : A ⋆ (B ⋆ (C ⋆ (D ⋆ E))) = D ⋆ (A ⋆ (B ⋆ (C ⋆ E))) := by
  rw [sep_comm_l C D, sep_comm_l B D, sep_comm_l A D]
private theorem sep_pull4 : A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F)))) = E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ F)))) := by
  rw [sep_comm_l D E, sep_comm_l C E, sep_comm_l B E, sep_comm_l A E]
private theorem sep_pull5 :
    A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ G))))) = F ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ G))))) := by
  rw [sep_comm_l E F, sep_comm_l D F, sep_comm_l C F, sep_comm_l B F, sep_comm_l A F]
private theorem sep_pull6 :
    A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ H)))))) =
      G ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ H)))))) := by
  rw [sep_comm_l F G, sep_comm_l E G, sep_comm_l D G, sep_comm_l C G, sep_comm_l B G,
    sep_comm_l A G]

private theorem sep_f1 (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := sep_pull1 ▸ h
private theorem sep_u1 (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ (B ⋆ C)) m := sep_pull1.symm ▸ h
private theorem sep_f2 (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ (B ⋆ D))) m := sep_pull2 ▸ h
private theorem sep_u2 (h : (C ⋆ (A ⋆ (B ⋆ D))) m) : (A ⋆ (B ⋆ (C ⋆ D))) m := sep_pull2.symm ▸ h
private theorem sep_f3 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ E)))) m :=
  sep_pull3 ▸ h
private theorem sep_f4 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m) :
    (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ F))))) m := sep_pull4 ▸ h
private theorem sep_f5 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ G)))))) m) :
    (F ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ G)))))) m := sep_pull5 ▸ h
private theorem sep_f6 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ H))))))) m) :
    (G ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ H))))))) m := sep_pull6 ▸ h

private theorem sep_pack_reasons :
    ((((((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) ⋆ F) ⋆ G) ⋆ H) ⋆ (X ⋆ Y)) =
      (A ⋆ (C ⋆ (H ⋆ (D ⋆ (G ⋆ (F ⋆ (E ⋆ (B ⋆ (X ⋆ Y))))))))) := by
  simp only [sep_assoc]
  rw [sep_comm_l B C, sep_pull5 (A := B) (B := D) (C := E) (D := F) (E := G) (F := H),
    sep_comm_l B D, sep_pull3 (A := B) (B := E) (C := F) (D := G),
    sep_pull2 (A := B) (B := E) (C := F), sep_comm_l B E]

end SepKit

private def arLdHdr (hp : BitVec 64) (off : Nat) (k : Val i64 → Expr Val Cont []) :
    Expr Val Cont [] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p => .load i64 (.var p.1) k

private def arStHdr (hp : BitVec 64) (off : Nat) (v : Arg Val i64) (k : Expr Val Cont []) :
    Expr Val Cont [] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
    .store (t := i64) v (.var p.1) k

private def arLd8 (p : BitVec 64) (idx : BitVec 32) (k : Val i8 → Expr Val Cont []) :
    Expr Val Cont [] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p, .var p1.1, ())) fun pa => .load i8 (.var pa.1) k

private def arSt8 (p : BitVec 64) (idx v : BitVec 32) (k : Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p, .var p1.1, ())) fun pa =>
  .let_ (Op.mk (.trunc 32 8) (.imm v, ())) fun pv => .store (t := i8) (.var pv.1) (.var pa.1) k

private def arLd32_32 (p : BitVec 64) (idx : BitVec 32) (k : Val i32 → Expr Val Cont []) :
    Expr Val Cont [] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var p, .var p2.1, ())) fun pa => .load i32 (.var pa.1) k

private def arLd32_64 (p idx : BitVec 64) (k : Val i32 → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p, .var p1.1, ())) fun pa => .load i32 (.var pa.1) k

private def arSt32_64 (p idx : BitVec 64) (v : BitVec 32) (k : Expr Val Cont []) :
    Expr Val Cont [] :=
  .let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p, .var p1.1, ())) fun pa =>
    .store (t := i32) (.var v) (.var pa.1) k

private def arLd32Add2 (p : BitVec 64) (r : BitVec 32) (k : Val i32 → Expr Val Cont []) :
    Expr Val Cont [] :=
  .let_ (Op.mk (.zext 32 64) (.var r, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p1.1, .imm 2, ())) fun p2 =>
  .let_ (Op.mk (.mul i64) (.var p2.1, .imm 4, ())) fun p3 =>
  .let_ (Op.mk (.add i64) (.var p, .var p3.1, ())) fun pa => .load i32 (.var pa.1) k

private def arLd32Add3J (p : BitVec 64) (r j : BitVec 32) (k : Val i32 → Expr Val Cont []) :
    Expr Val Cont [] :=
  .let_ (Op.mk (.zext 32 64) (.var r, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p1.1, .imm 3, ())) fun p2 =>
  .let_ (Op.mk (.zext 32 64) (.var j, ())) fun p3 =>
  .let_ (Op.mk (.add i64) (.var p2.1, .var p3.1, ())) fun p4 =>
  .let_ (Op.mk (.mul i64) (.var p4.1, .imm 4, ())) fun p5 =>
  .let_ (Op.mk (.add i64) (.var p, .var p5.1, ())) fun pa => .load i32 (.var pa.1) k

private def arCmpJnz {n : Nat} (op : CmpOp) (a b : Arg Val (.bits n))
    (e1 e2 : Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (Op.mk (.cmp op (.bits n) .bool rfl) (a, b, ())) fun c => .jnz (.var c.1) e1 e2

private def arMrk0Eq (x : BitVec 8) (e1 e2 : Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun a =>
  .let_ (Op.mk (.zext 8 32) (.var x, ())) fun b =>
  .let_ (Op.mk (.zext 8 32) (.var a.1, ())) fun c => arCmpJnz .eq (.var b.1) (.var c.1) e1 e2

section StepKit
variable {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64} {R : Mem 64 → Prop}
variable {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont []}

private theorem ar_ld_hdr {h : FullHdr} {hp val : BitVec 64} {off : Nat}
    {k : Val i64 → Expr Val Cont []} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) : wp Γ Q X (arLdHdr hp off k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)

private theorem ar_st_hdr {h h' : FullHdr} {hp v0 : BitVec 64} {off : Nat}
    {v : Arg Val i64} {k : Expr Val Cont []} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X (arStHdr hp off v k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem ar_ld8 {p : BitVec 64} {xs : List (BitVec 8)} {idx : BitVec 32}
    {k : Val i8 → Expr Val Cont []} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i8) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (arLd8 p idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (ar_addr_u8 p idx) hlt hm hk

private theorem ar_st8 {p : BitVec 64} {xs : List (BitVec 8)} {idx v : BitVec 32}
    {k : Expr Val Cont []} (hlt : idx.toNat < xs.length) (hm : (array (t := i8) p xs ⋆ R) m)
    (hk : ∀ m', (array (t := i8) p (xs.set idx.toNat (v.setWidth 8)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (arSt8 p idx v k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i8) (by decide) (ar_addr_u8 p idx) hlt hm hk

private theorem ar_ld32_32 {p : BitVec 64} {xs : List (BitVec 32)} {idx : BitVec 32}
    {k : Val i32 → Expr Val Cont []} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (arLd32_32 p idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ar_addr_u32 p idx) hlt hm hk

private theorem ar_ld32_64 {p idx : BitVec 64} {xs : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont []} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (arLd32_64 p idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ar_addr_u64 p idx) hlt hm hk

private theorem ar_st32_64 {p idx : BitVec 64} {xs : List (BitVec 32)} {v : BitVec 32}
    {k : Expr Val Cont []} (hlt : idx.toNat < xs.length) (hm : (array (t := i32) p xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) p (xs.set idx.toNat v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (arSt32_64 p idx v k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (ar_addr_u64 p idx) hlt hm hk

private theorem ar_ld32_add2 {p : BitVec 64} {xs : List (BitVec 32)} {r : BitVec 32}
    {k : Val i32 → Expr Val Cont []} (hlt : r.toNat + 2 < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[r.toNat + 2]'hlt)) m) :
    wp Γ Q X (arLd32Add2 p r k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide) (ar_addr_add2 p r) hlt hm hk

private theorem ar_ld32_add3_j {p : BitVec 64} {xs : List (BitVec 32)} {r j : BitVec 32}
    {k : Val i32 → Expr Val Cont []} (hlt : r.toNat + 3 + j.toNat < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[r.toNat + 3 + j.toNat]'hlt)) m) :
    wp Γ Q X (arLd32Add3J p r j k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ar_addr_add3_j p r j) hlt hm hk

private theorem ar_jnz_eq (hT : a.val = b.val → wp Γ Q X e₁ m)
    (hF : a.val ≠ b.val → wp Γ Q X e₂ m) : wp Γ Q X (arCmpJnz .eq a b e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem ar_jnz_ne (hT : a.val ≠ b.val → wp Γ Q X e₁ m)
    (hF : a.val = b.val → wp Γ Q X e₂ m) : wp Γ Q X (arCmpJnz .ne a b e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem ar_jnz_ult (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (arCmpJnz .ult a b e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem ar_jnz_ule (hT : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat < a.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (arCmpJnz .ule a b e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem ar_jnz_ugt (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (arCmpJnz .ugt a b e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem ar_jnz_uge (hT : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat < b.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (arCmpJnz .uge a b e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem ar_mrk0_eq {x : BitVec 8} (hT : x = 0#8 → wp Γ Q X e₁ m)
    (hF : x ≠ 0#8 → wp Γ Q X e₂ m) : wp Γ Q X (arMrk0Eq x e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    ar_jnz_eq (fun h => hT ((bv8_zext32_eq0_iff x).mp h))
      (fun h => hF fun h0 => h ((bv8_zext32_eq0_iff x).mpr h0))

end StepKit

/-! ## 1. Pure Header-Frame, Memory Packing & Mark-Coverage Helpers -/

private theorem analyzeReasonsHdr_idem (h : FullHdr) (m1 t1 m2 t2 : BitVec 64) :
    analyzeReasonsHdr (analyzeReasonsHdr h m1 t1) m2 t2 = analyzeReasonsHdr h m2 t2 := by
  cases h; rfl

private theorem set_mcl_eq_analyzeReasonsHdr (h : FullHdr) (w : BitVec 64) :
    h.set_min_clr_len w = analyzeReasonsHdr h w h.search_ticks := by
  cases h; rfl

private theorem analyzeReasonsHdr_set_mcl (h : FullHdr) (m t m' : BitVec 64) :
    (analyzeReasonsHdr h m t).set_min_clr_len m' = analyzeReasonsHdr h m' t := by
  cases h; rfl

private theorem analyzeReasonsHdr_set_ticks (h : FullHdr) (m t t' : BitVec 64) :
    (analyzeReasonsHdr h m t).set_search_ticks t' = analyzeReasonsHdr h m t' := by
  cases h; rfl

private theorem reasonsOutHdrRel_frame {exactHdr : Bool} {h h' : FullHdr} {mcl' : BitVec 64}
    (hr : reasonsOutHdrRel exactHdr h h' mcl') : RestoreBumpHdrFrame h h' := by
  cases exactHdr
  · exact hr.1
  · rcases hr with ⟨_, rfl⟩; exact ⟨rfl, rfl, rfl⟩

private theorem reasonsOutHdrRel_mcl {exactHdr : Bool} {h h' : FullHdr} {mcl' : BitVec 64}
    (hr : reasonsOutHdrRel exactHdr h h' mcl') : h'.min_clr_len = mcl' := by
  cases exactHdr
  · exact hr.2
  · rcases hr with ⟨_, rfl⟩; rfl

private theorem reasonsOutHdrRel_of_set_mcl (exactHdr : Bool) (h : FullHdr) (w : BitVec 64) :
    reasonsOutHdrRel exactHdr h (h.set_min_clr_len w) w := by
  cases exactHdr
  · exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  · exact ⟨h.search_ticks, set_mcl_eq_analyzeReasonsHdr h w⟩

private theorem reasonsOutHdrRel_trans_call {exactHdr : Bool} {h h1 h2 : FullHdr} {m1 : BitVec 64}
    (h01 : reasonsOutHdrRel exactHdr h h1 m1) (h12 : reasonsCallHdrRel exactHdr h1 h2) :
    reasonsOutHdrRel exactHdr h h2 m1 := by
  cases exactHdr
  · exact ⟨RestoreBumpHdrFrame.trans h01.1 h12.1, h12.2.trans h01.2⟩
  · subst h12; exact h01

private theorem reasonsOutHdrRel_upd {exactHdr : Bool} {h h1 : FullHdr} {m1 m2 t2 : BitVec 64}
    (h01 : reasonsOutHdrRel exactHdr h h1 m1) :
    reasonsOutHdrRel exactHdr h (analyzeReasonsHdr h1 m2 t2) m2 := by
  cases exactHdr
  · exact ⟨RestoreBumpHdrFrame.trans h01.1 ⟨rfl, rfl, rfl⟩, rfl⟩
  · rcases h01 with ⟨t1, rfl⟩; exact ⟨t2, analyzeReasonsHdr_idem h m1 t1 m2 t2⟩

private theorem hfr_mv {h1 h2 : FullHdr} (f : RestoreBumpHdrFrame h1 h2) :
    h2.max_vars = h1.max_vars := congrArg FullHdrCfg.max_vars f.cfg
private theorem hfr_cv {h1 h2 : FullHdr} (f : RestoreBumpHdrFrame h1 h2) :
    h2.cur_vars = h1.cur_vars := congrArg CoreHdrExceptMcl.cur_vars f.core
private theorem hfr_al {h1 h2 : FullHdr} (f : RestoreBumpHdrFrame h1 h2) :
    h2.arena_len = h1.arena_len := congrArg CoreHdrExceptMcl.arena_len f.core

private theorem reasonsBounds_of_frame {hp : BitVec 64} {h h' : FullHdr}
    {ext ext' : List (BitVec 64)} {mrk mrk' : List (BitVec 8)}
    {lvl rsns tmp ar ws1 ws1' : List (BitVec 32)}
    (hpre : AnalyzeReasonsPre hp h ext mrk lvl rsns tmp ar ws1)
    (hfr : RestoreBumpHdrFrame h h') (hm6 : M6Geom hp ext')
    (hmrk : mrk'.length = h.max_vars.toNat) (hws1 : ws1'.length = 2 * h.max_vars.toNat)
    (hmcl : h'.min_clr_len.toNat ≤ h.max_vars.toNat) :
    AnalyzeReasonsBounds hp h' ext' mrk' lvl rsns tmp ar ws1' := by
  have hmv := hfr_mv hfr
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hfr.cfg
  have hcv := hfr_cv hfr
  have hal := hfr_al hfr
  have htl : h'.tmp_len = h.tmp_len := congrArg CoreHdrExceptMcl.tmp_len hfr.core
  exact
    { m6 := hm6, max_vars_lt := hmv ▸ hpre.max_vars_lt, arena_cap_lt := hac ▸ hpre.arena_cap_lt,
      cur_vars_le := hcv ▸ hmv ▸ hpre.cur_vars_le, arena_len_le := hal ▸ hac ▸ hpre.arena_len_le,
      tmp_len_le := htl ▸ hmv ▸ hpre.tmp_len_le, min_clr_len_le := hmv ▸ hmcl,
      mrk_len := hmv ▸ hmrk, lvl_len := hmv ▸ hpre.lvl_len, rsns_len := hmv ▸ hpre.rsns_len,
      tmp_len_arr := hmv ▸ hpre.tmp_len_arr, ar_len := hac ▸ hpre.ar_len,
      ws1_len := hmv ▸ hws1 }

private theorem reasons_push_cov {h h_a : FullHdr} {mrk : List (BitVec 8)}
    {ws1 : List (BitVec 32)} {ov : BitVec 32}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hfr : RestoreBumpHdrFrame h h_a) (hml : mrk.length = h.max_vars.toNat)
    (hwl : ws1.length = 2 * h.max_vars.toNat) (hcov : AnaMarksCov h_a mrk ws1)
    (hov_lt : ov.toNat < h.cur_vars.toNat) (hmrk0 : mrk[ov.toNat]?.getD 0#8 = 0#8) :
    h_a.min_clr_len.toNat < h.cur_vars.toNat ∧
    AnaMarksCov (h_a.set_min_clr_len (h_a.min_clr_len + 1)) (mrk.set ov.toNat 1#8)
      (ws1.set h_a.min_clr_len.toNat ov) := by
  have hmv := hfr_mv hfr; have hcv := hfr_cv hfr
  have hpush := anaMarksCov_push (hmv ▸ hmv_lt) (hcv ▸ hmv ▸ hcv_le)
    (hmv ▸ hml) (hmv ▸ hwl) hcov (hcv ▸ hov_lt) hmrk0 (by decide : (1#8 : BitVec 8) ≠ 0#8)
  have hov_bv : BitVec.ofNat 32 ov.toNat = ov :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ov.isLt])
  refine ⟨hcv ▸ hpush.1, ?_⟩
  have h2 := hpush.2; rw [hov_bv] at h2; exact h2

private theorem reasons_clear_step {h_p : FullHdr} {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
    {ci : BitVec 64} {cvi : BitVec 32}
    (hrem : ∀ v < h_p.max_vars.toNat, mrk[v]?.getD 0#8 ≠ 0#8 →
      ∃ k, ci.toNat ≤ k ∧ k < h_p.min_clr_len.toNat ∧ (ws1[k]?.getD 0#32).toNat = v)
    (hci_lt : ci.toNat < h_p.min_clr_len.toNat)
    (hcvi_eq : cvi.toNat = (ws1[ci.toNat]?.getD 0#32).toNat)
    (hcvi_ml : cvi.toNat < mrk.length) :
    ∀ v < h_p.max_vars.toNat, (mrk.set cvi.toNat 0#8)[v]?.getD 0#8 ≠ 0#8 →
      ∃ k, (ci + 1).toNat ≤ k ∧ k < h_p.min_clr_len.toNat ∧ (ws1[k]?.getD 0#32).toNat = v := by
  have hci1 : (ci + 1).toNat = ci.toNat + 1 := bv64_add1_toNat_lt hci_lt
  intro v hv hnz
  by_cases hvc : v = cvi.toNat
  · subst hvc; rw [List.getElem?_set_self hcvi_ml, Option.getD_some] at hnz; exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm hvc)] at hnz
    obtain ⟨k, hge, hlt, heq⟩ := hrem v hv hnz
    have hne : k ≠ ci.toNat := fun hk => hvc (by subst hk; exact heq.symm.trans hcvi_eq.symm)
    exact ⟨k, hci1.symm ▸ Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hge (Ne.symm hne)), hlt, heq⟩

/-- Canonical right-associated spatial layout shared across every phase without repacking. -/
private def ArFocusMem (hp : BitVec 64) (h h_cur : FullHdr) (ext : List (BitVec 64))
    (mrk : List (BitVec 8)) (lvl rsns tmp ar ws1 : List (BitVec 32))
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h_cur.At hp) ⋆ (array (t := i8) h.mark mrk ⋆ (array (t := i32) h.work_stk1 ws1 ⋆
    (array (t := i32) h.level lvl ⋆ (array (t := i32) h.arena ar ⋆
      (array (t := i32) h.tmp_lits tmp ⋆ (array (t := i32) h.reason rsns ⋆
        (array64 (hp - 2304#64) ext ⋆ (F hp h ⋆ R))))))))) m

private theorem ar_to_focus {F : BitVec 64 → FullHdr → Mem 64 → Prop} {hp : BitVec 64}
    {h h_cur : FullHdr} {ext : List (BitVec 64)} {mrk : List (BitVec 8)}
    {lvl rsns tmp ar ws1 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hF : ∀ hp h h', RestoreBumpHdrFrame h h' → F hp h = F hp h')
    (hfr : RestoreBumpHdrFrame h h_cur)
    (hm : (AnalyzeReasonsMem hp h_cur ext mrk lvl rsns tmp ar ws1 ⋆ F hp h_cur ⋆ R) m) :
    ArFocusMem hp h h_cur ext mrk lvl rsns tmp ar ws1 F R m := by
  have hm1 : h_cur.mark = h.mark := congrArg FullHdrCfg.mark hfr.cfg
  have hl1 : h_cur.level = h.level := congrArg FullHdrCfg.level hfr.cfg
  have hr1 : h_cur.reason = h.reason := congrArg FullHdrCfg.reason hfr.cfg
  have ht1 : h_cur.tmp_lits = h.tmp_lits := congrArg FullHdrCfg.tmp_lits hfr.cfg
  have ha1 : h_cur.arena = h.arena := congrArg FullHdrCfg.arena hfr.cfg
  have hw1 : h_cur.work_stk1 = h.work_stk1 := congrArg FullHdrCfg.work_stk1 hfr.cfg
  rw [← hF hp h h_cur hfr] at hm
  dsimp only [AnalyzeReasonsMem] at hm
  rw [hm1, hl1, hr1, ht1, ha1, hw1, sep_assoc (p := _ ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _)] at hm
  unfold ArFocusMem; exact sep_pack_reasons ▸ hm

private theorem ar_of_focus {F : BitVec 64 → FullHdr → Mem 64 → Prop} {hp : BitVec 64}
    {h h_cur : FullHdr} {ext : List (BitVec 64)} {mrk : List (BitVec 8)}
    {lvl rsns tmp ar ws1 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hF : ∀ hp h h', RestoreBumpHdrFrame h h' → F hp h = F hp h')
    (hfr : RestoreBumpHdrFrame h h_cur)
    (hm : ArFocusMem hp h h_cur ext mrk lvl rsns tmp ar ws1 F R m) :
    (AnalyzeReasonsMem hp h_cur ext mrk lvl rsns tmp ar ws1 ⋆ F hp h_cur ⋆ R) m := by
  have hm1 : h_cur.mark = h.mark := congrArg FullHdrCfg.mark hfr.cfg
  have hl1 : h_cur.level = h.level := congrArg FullHdrCfg.level hfr.cfg
  have hr1 : h_cur.reason = h.reason := congrArg FullHdrCfg.reason hfr.cfg
  have ht1 : h_cur.tmp_lits = h.tmp_lits := congrArg FullHdrCfg.tmp_lits hfr.cfg
  have ha1 : h_cur.arena = h.arena := congrArg FullHdrCfg.arena hfr.cfg
  have hw1 : h_cur.work_stk1 = h.work_stk1 := congrArg FullHdrCfg.work_stk1 hfr.cfg
  rw [← hF hp h h_cur hfr]
  dsimp only [AnalyzeReasonsMem]
  rw [hm1, hl1, hr1, ht1, ha1, hw1, sep_assoc (p := _ ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _)]
  exact sep_pack_reasons.symm ▸ hm

private def PushInv (hp : BitVec 64) (h h1 : FullHdr) (lvl : List (BitVec 32))
    (Rest : Mem 64 → Prop) (ma : Mem 64) : Prop :=
  ∃ (mcl_a tk_a : BitVec 64) (mrk_a : List (BitVec 8)) (ws1_a : List (BitVec 32)),
    let h_a := analyzeReasonsHdr h1 mcl_a tk_a
    mrk_a.length = h.max_vars.toNat ∧ ws1_a.length = 2 * h.max_vars.toNat ∧
    AnaMarksCov h_a mrk_a ws1_a ∧
    (Eq (h_a.At hp) ⋆ (array (t := i8) h.mark mrk_a ⋆
      (array (t := i32) h.work_stk1 ws1_a ⋆ (array (t := i32) h.level lvl ⋆ Rest)))) ma

private def RsnInv (hp : BitVec 64) (h h1 : FullHdr) (lvl ar : List (BitVec 32))
    (Rest : Mem 64 → Prop) (ma : Mem 64) : Prop :=
  PushInv hp h h1 lvl (array (t := i32) h.arena ar ⋆ Rest) ma

private def ReasonsAllowInv (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hp : BitVec 64) (h h1 : FullHdr) (ext1 : List (BitVec 64))
    (lvl rsns tmp ar : List (BitVec 32)) (R : Mem 64 → Prop) (ma : Mem 64) : Prop :=
  RsnInv hp h h1 lvl ar (array (t := i32) h.tmp_lits tmp ⋆
    (array (t := i32) h.reason rsns ⋆ (array64 (hp - 2304#64) ext1 ⋆ (F hp h ⋆ R)))) ma

private def ReasonsPostInv (exactHdr : Bool) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (lvl rsns tmp ar : List (BitVec 32)) (R : Mem 64 → Prop) (mp : Mem 64) : Prop :=
  ∃ (h_p : FullHdr) (ext_p : List (BitVec 64)) (mrk_p : List (BitVec 8))
    (ws1_p : List (BitVec 32)),
    reasonsOutHdrRel exactHdr h h_p h_p.min_clr_len ∧ M6Geom hp ext_p ∧ ExtRel ext ext_p ∧
    mrk_p.length = h.max_vars.toNat ∧ ws1_p.length = 2 * h.max_vars.toNat ∧
    AnaMarksCov h_p mrk_p ws1_p ∧
    (AnalyzeReasonsMem hp h_p ext_p mrk_p lvl rsns tmp ar ws1_p ⋆ F hp h_p ⋆ R) mp

/-! ## 2. Factored Phase Sub-WP Lemmas -/

private def arPushOvExpr (hp pMrk pAna pLvl cv : BitVec 64) (ov : BitVec 32) (Jout : Cont []) :
    Expr Val Cont [] :=
  .let_ (Op.mk (.zext 32 64) (.var ov, ())) fun p1 =>
  arCmpJnz .ult (.var p1.1) (.var cv)
    (arLd32_32 pLvl ov fun ld1 =>
     arCmpJnz .ugt (.var ld1) (.imm 0)
       (arLd8 pMrk ov fun ld2 =>
        arMrk0Eq ld2
          (arLdHdr hp 272 fun ld3 =>
           arCmpJnz .ult (.var ld3) (.var cv)
             (arSt8 pMrk ov 1#32
               (arLdHdr hp 272 fun ld4 =>
                arSt32_64 pAna ld4 ov
                  (arLdHdr hp 272 fun ld5 =>
                   .let_ (Op.mk (.add i64) (.var ld5, .imm 1, ())) fun p22 =>
                   arStHdr hp 272 (.var p22.1) (.jump Jout ()))))
             (.jump Jout ()))
          (.jump Jout ()))
       (.jump Jout ()))
    (.jump Jout ())

private theorem reasons_push_ov_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h h1 : FullHdr} {lvl : List (BitVec 32)}
    {Rest : Mem 64 → Prop} {ov : BitVec 32} {m0 : Mem 64} {Jout : Cont []}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hlvl0 : lvl.length = h.max_vars.toNat)
    (hfr1 : RestoreBumpHdrFrame h h1)
    (hinv : PushInv hp h h1 lvl Rest m0)
    (hJ : ∀ m', PushInv hp h h1 lvl Rest m' → Jout () m') :
    wp Γ Q X (arPushOvExpr hp h.mark h.work_stk1 h.level h.cur_vars ov Jout) m0 := by
  rcases hinv with ⟨mcl_a, tk_a, mrk_a, ws1_a, hml_a, hwl_a, hcov_a, hm0⟩
  let h_a := analyzeReasonsHdr h1 mcl_a tk_a
  have hfr_a : RestoreBumpHdrFrame h h_a := RestoreBumpHdrFrame.trans hfr1 ⟨rfl, rfl, rfl⟩
  have hstay : Jout () m0 := hJ m0 ⟨mcl_a, tk_a, mrk_a, ws1_a, hml_a, hwl_a, hcov_a, hm0⟩
  refine head_wp_zext rfl (by decide) <| ar_jnz_ult (fun hov_lt0 => ?_)
    (fun _ => head_wp_jump rfl rfl hstay)
  have hov_lt : ov.toNat < h.cur_vars.toNat := Common.bv32_setWidth64_toNat ov ▸ hov_lt0
  have hov_lvl : ov.toNat < lvl.length := hlvl0.symm ▸ Nat.lt_of_lt_of_le hov_lt hcv_le
  have hov_ml : ov.toNat < mrk_a.length := hml_a.symm ▸ Nat.lt_of_lt_of_le hov_lt hcv_le
  refine ar_ld32_32 hov_lvl (sep_f3 hm0) <|
    ar_jnz_ugt (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hstay)
  refine ar_ld8 hov_ml (sep_f1 hm0) <| ar_mrk0_eq (fun hmrk0_el => ?_)
    (fun _ => head_wp_jump rfl rfl hstay)
  have hmrk0 : mrk_a[ov.toNat]?.getD 0#8 = 0#8 := by
    rw [List.getElem?_eq_getElem hov_ml, Option.getD_some]; exact hmrk0_el
  refine ar_ld_hdr (by decide) (FullHdr.slice_min_clr_len h_a) hm0 <|
    ar_jnz_ult (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hstay)
  have hpush := reasons_push_cov hmv_lt hcv_le hfr_a hml_a hwl_a hcov_a hov_lt hmrk0
  have hmcl_ws1 : mcl_a.toNat < ws1_a.length :=
    hwl_a.symm ▸ ar_lt_two_mul hpush.1 hcv_le
  refine ar_st8 hov_ml (sep_f1 hm0) fun m1 hm1 => ?_
  have hm1' := sep_u1 hm1
  refine ar_ld_hdr (by decide) (FullHdr.slice_min_clr_len h_a) hm1' <|
    ar_st32_64 hmcl_ws1 (sep_f2 hm1') fun m2 hm2 => ?_
  have hm2' := sep_u2 hm2
  refine ar_ld_hdr (by decide) (FullHdr.slice_min_clr_len h_a) hm2' <|
    head_wp_add rfl rfl <| ar_st_hdr (by decide) (FullHdr.slice_min_clr_len h_a)
      ((FullHdr.set_min_clr_len_toBytes h_a (mcl_a + 1#64)).trans
        (congrArg FullHdr.toBytes (analyzeReasonsHdr_set_mcl h1 mcl_a tk_a (mcl_a + 1#64))))
      hm2' fun m3 hm3 => head_wp_jump rfl rfl ?_
  refine hJ m3 ⟨mcl_a + 1#64, tk_a, mrk_a.set ov.toNat 1#8, ws1_a.set mcl_a.toNat ov,
    (List.length_set ..).trans hml_a, (List.length_set ..).trans hwl_a, ?_, hm3⟩
  have h2 := hpush.2; rw [analyzeReasonsHdr_set_mcl] at h2; exact h2

private def arClearExpr (hp pMrk pAna cv : BitVec 64) : Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun Jc => .cons (fun xs =>
    let ci := xs.1
    arLdHdr hp 272 fun mcl =>
    arCmpJnz .ult (.var ci) (.var mcl)
      (arLd32_64 pAna ci fun cvi =>
       .group (sig := [[]]) (fun _ => .cons (fun _ =>
         .let_ (Op.mk (.add i64) (.var ci, .imm 1, ())) fun ci1 =>
         .jump Jc.1 (.var ci1.1, ())) .nil)
         fun J18 =>
           .let_ (Op.mk (.zext 32 64) (.var cvi, ())) fun p5 =>
           arCmpJnz .ult (.var p5.1) (.var cv)
             (arSt8 pMrk cvi 0#32 (.jump J18.1 ()))
             (.jump J18.1 ()))
      (.ret ())) .nil)
    fun Jc => .jump Jc.1 (.imm 0, ())

private theorem reasons_clear_wp {Γ : Env} {Q : Post []} {X : XPost} {exactHdr : Bool}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {mrk : List (BitVec 8)} {lvl rsns tmp ar ws1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {mp : Mem 64}
    (hF : ∀ hp h h', RestoreBumpHdrFrame h h' → F hp h = F hp h')
    (hpre : AnalyzeReasonsPre hp h ext mrk lvl rsns tmp ar ws1) (hprob0 : h.probing = 0#64)
    (hpost : ReasonsPostInv exactHdr F ExtRel hp h ext lvl rsns tmp ar R mp)
    (hQ : ∀ h' mcl' ext' mrk' ws1' m',
      reasonsOutHdrRel exactHdr h h' mcl' →
      AnalyzeReasonsPostRel ExtRel hp h ext ext' mrk mrk' ws1 ws1' mcl' →
      (AnalyzeReasonsMem hp h' ext' mrk' lvl rsns tmp ar ws1' ⋆ F hp h' ⋆ R) m' → Q () m') :
    wp Γ Q X (arClearExpr hp h.mark h.work_stk1 h.cur_vars) mp := by
  rcases hpost with ⟨h_p, ext_p, mrk_p, ws1_p, hout_p, hm6_p, hw2a_p, hml_p, hwl_p, hcov_p, hm_p⟩
  have hfr_p := reasonsOutHdrRel_frame hout_p
  have hcv_le := hpre.cur_vars_le
  have hmcl_p_cv : h_p.min_clr_len.toNat ≤ h.cur_vars.toNat := hfr_cv hfr_p ▸ hcov_p.1
  have hm_pf := ar_to_focus hF hfr_p hm_p
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 8)) (fun st => st.1)
    (fun st => h_p.min_clr_len.toNat - st.1.toNat)
    (fun st mc => st.1.toNat ≤ h_p.min_clr_len.toNat ∧ st.2.length = h.max_vars.toNat ∧
      (∀ v < h_p.max_vars.toNat, st.2[v]?.getD 0#8 ≠ 0#8 →
        ∃ k, st.1.toNat ≤ k ∧ k < h_p.min_clr_len.toNat ∧ (ws1_p[k]?.getD 0#32).toNat = v) ∧
      ArFocusMem hp h h_p ext_p st.2 lvl rsns tmp ar ws1_p F R mc)
    (fun _ hJ => head_wp_jump rfl rfl <| hJ (0#64, mrk_p) mp
      ⟨Nat.zero_le _, hml_p, fun v hv hnz => by
        obtain ⟨k, hk, heq⟩ := hcov_p.2.2.2 v hv hnz; exact ⟨k, Nat.zero_le _, hk, heq⟩, hm_pf⟩) ?_
  intro _ ⟨ci, mrkC⟩ mc ⟨hci_le, hmlC, hremC, hmc⟩ hRec
  rw [Blocks.get_here]; dsimp only
  refine ar_ld_hdr (by decide) (FullHdr.slice_min_clr_len h_p) hmc <|
    ar_jnz_ult (fun hci_lt => ?_) (fun hci_ge => ?_)
  · have hci_ws : ci.toNat < ws1_p.length :=
      hwl_p.symm ▸ ar_lt_two_mul (Nat.lt_of_lt_of_le hci_lt hmcl_p_cv) hcv_le
    have hcvi_eq : (ws1_p[ci.toNat]'hci_ws).toNat = (ws1_p[ci.toNat]?.getD 0#32).toNat := by
      rw [List.getElem?_eq_getElem hci_ws, Option.getD_some]
    have hcvi_cv : (ws1_p[ci.toNat]'hci_ws).toNat < h.cur_vars.toNat :=
      hfr_cv hfr_p ▸ (hcvi_eq ▸ (hcov_p.2.2.1 ci.toNat hci_lt).1)
    have hcvi_ml : (ws1_p[ci.toNat]'hci_ws).toNat < mrkC.length :=
      hmlC.symm ▸ Nat.lt_of_lt_of_le hcvi_cv hcv_le
    have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := bv64_add1_toNat_lt hci_lt
    refine ar_ld32_64 hci_ws (sep_f2 hmc) <| wp_join0
      (fun mc' => ∃ mrk' : List (BitVec 8), mrk'.length = h.max_vars.toNat ∧
        (∀ v < h_p.max_vars.toNat, mrk'[v]?.getD 0#8 ≠ 0#8 →
          ∃ k, (ci + 1#64).toNat ≤ k ∧ k < h_p.min_clr_len.toNat ∧
            (ws1_p[k]?.getD 0#32).toNat = v) ∧
        ArFocusMem hp h h_p ext_p mrk' lvl rsns tmp ar ws1_p F R mc')
      (fun _ mc' ⟨mrk', hml', hrem', hmc'⟩ => by
        rw [Blocks.get_here]
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hRec (ci + 1#64, mrk') mc' (hci1.symm ▸ ar_sub_succ_lt hci_lt)
            ⟨hci1.symm ▸ hci_lt, hml', hrem', hmc'⟩)
      (fun _ hJ18 => head_wp_zext rfl (by decide) <| ar_jnz_ult
        (fun _ => ar_st8 hcvi_ml (sep_f1 hmc) fun mc' hmc' => head_wp_jump rfl rfl <|
          hJ18 mc' ⟨mrkC.set _ 0#8, (List.length_set ..).trans hmlC,
            reasons_clear_step hremC hci_lt hcvi_eq hcvi_ml, sep_u1 hmc'⟩)
        (fun hge => by
          dsimp only [Arg.val, Prod.fst] at hge; rw [Common.bv32_setWidth64_toNat] at hge
          exact absurd hcvi_cv (Nat.not_lt_of_ge hge)))
  · have hmz : MrkZero h mrkC := fun v hv =>
      Classical.byContradiction fun hnz => by
        obtain ⟨k, hge, hlt, _⟩ := hremC v ((hfr_mv hfr_p).symm ▸ hv) hnz
        exact Nat.not_lt_of_ge (Nat.le_trans hci_ge hge) hlt
    exact head_wp_ret rfl <| hQ h_p h_p.min_clr_len ext_p mrkC ws1_p mc hout_p
      ⟨hm6_p, hw2a_p, hmlC.trans hpre.mrk_len.symm, hwl_p.trans hpre.ws1_len.symm,
        Nat.le_trans hmcl_p_cv hcv_le, hmz,
        fun _ => ⟨hmcl_p_cv, fun k hk => hfr_cv hfr_p ▸ (hcov_p.2.2.1 k hk).1⟩,
        fun hne => absurd hprob0 hne⟩ (ar_of_focus hF hfr_p hmc)

private def arRollbackExpr (hp pMrk pAna cv saved lim : BitVec 64) (Jpost : Cont []) :
    Expr Val Cont [] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ => .jump Jpost ()) .nil)
    fun J24 =>
      arLdHdr hp 272 fun mcl =>
      arCmpJnz .ugt (.var mcl) (.var lim)
        (.group (sig := [[]]) (fun J28 => .cons (fun _ =>
          arLdHdr hp 272 fun mcl2 =>
          arCmpJnz .ugt (.var mcl2) (.var saved)
            (arLdHdr hp 272 fun mcl3 =>
             .let_ (Op.mk (.sub i64) (.var mcl3, .imm 1, ())) fun m1 =>
             arStHdr hp 272 (.var m1.1)
               (arLdHdr hp 272 fun mcl4 =>
                arLd32_64 pAna mcl4 fun rv =>
                .group (sig := [[]]) (fun _ => .cons (fun _ => .jump J28.1 ()) .nil)
                  fun J32 =>
                    .let_ (Op.mk (.zext 32 64) (.var rv, ())) fun p10 =>
                    arCmpJnz .ult (.var p10.1) (.var cv)
                      (arSt8 pMrk rv 0#32 (.jump J32.1 ()))
                      (.jump J32.1 ())))
            (.call "kissat_bump_delay" (as := [i64, i64]) (bs := []) (.var hp, .imm 0, ())
              fun _ => .jump J24.1 ())) .nil)
          fun J28 => .jump J28.1 ())
        (.call "kissat_reduce_delay" (as := [i64, i64]) (bs := []) (.var hp, .imm 0, ())
          fun _ => .jump J24.1 ())

private theorem reasons_rollback_wp {Γ : Env} {Q : Post []} {X : XPost} {exactHdr : Bool}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    {hp : BitVec 64} {h h1 : FullHdr} {ext ext1 : List (BitVec 64)}
    {mrk : List (BitVec 8)} {lvl rsns tmp ar ws1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {w2 lim : BitVec 64} {mr : Mem 64} {Jpost : Cont []}
    (hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    (hF : ∀ hp h h', RestoreBumpHdrFrame h h' → F hp h = F hp h')
    (hBumpDelay : Γ.Has "kissat_bump_delay" (reasonsM6CallSpecWith exactHdr F [i64] [] ExtRel))
    (hReduceDelay : Γ.Has "kissat_reduce_delay" (reasonsM6CallSpecWith exactHdr F [i64] [] ExtRel))
    (hpre : AnalyzeReasonsPre hp h ext mrk lvl rsns tmp ar ws1)
    (hout1 : reasonsOutHdrRel exactHdr h h1 w2)
    (hm6_1 : M6Geom hp ext1) (hw2a_01 : ExtRel ext ext1)
    (hinv_a : ReasonsAllowInv F hp h h1 ext1 lvl rsns tmp ar R mr)
    (hJpost : ∀ mp, ReasonsPostInv exactHdr F ExtRel hp h ext lvl rsns tmp ar R mp → Jpost () mp) :
    wp Γ Q X (arRollbackExpr hp h.mark h.work_stk1 h.cur_vars w2 lim Jpost) mr := by
  have hfr1 := reasonsOutHdrRel_frame hout1
  have hcv_le := hpre.cur_vars_le
  let callDelay : ∀ (name : String),
      Γ.Has name (reasonsM6CallSpecWith exactHdr F [i64] [] ExtRel) →
      ∀ (mcl_d tk_d : BitVec 64) (mrk_d : List (BitVec 8)) (ws1_d : List (BitVec 32))
        (md : Mem 64) (J24 : Cont []),
      let h_d := analyzeReasonsHdr h1 mcl_d tk_d
      mrk_d.length = h.max_vars.toNat → ws1_d.length = 2 * h.max_vars.toNat →
      AnaMarksCov h_d mrk_d ws1_d →
      ArFocusMem hp h h_d ext1 mrk_d lvl rsns tmp ar ws1_d F R md →
      (∀ mp, ReasonsPostInv exactHdr F ExtRel hp h ext lvl rsns tmp ar R mp → J24 () mp) →
      wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) name (.var hp, .imm 0, ())
        fun _ => .jump J24 ()) md := by
    intro name hCall mcl_d tk_d mrk_d ws1_d md J24 h_d hml_d hwl_d hcov_d hmd hJ24
    have hfr_d : RestoreBumpHdrFrame h h_d := RestoreBumpHdrFrame.trans hfr1 ⟨rfl, rfl, rfl⟩
    have hout_d : reasonsOutHdrRel exactHdr h h_d mcl_d := reasonsOutHdrRel_upd hout1
    have hb_d := reasonsBounds_of_frame hpre hfr_d hm6_1 hml_d hwl_d
      (Nat.le_trans (hfr_cv hfr_d ▸ hcov_d.1) hcv_le)
    refine wp_call_of_spec _ _ (hCall (hp, 0#64, ()) md _ X ?_)
    refine ⟨h_d, ext1, mrk_d, lvl, rsns, tmp, ar, ws1_d, R, hb_d, ar_of_focus hF hfr_d hmd,
      fun () h2 ext2 m2 hr2 hm6_2 hw2a_2 hm2 => ?_⟩
    have hout2 := reasonsOutHdrRel_trans_call hout_d hr2
    have hfr2 := reasonsOutHdrRel_frame hout2
    have hcov2 := anaMarksCov_congr_hdr (h := h_d) (h' := h2)
      ((hfr_mv hfr2).trans (hfr_mv hfr_d).symm) ((hfr_cv hfr2).trans (hfr_cv hfr_d).symm)
      (reasonsOutHdrRel_mcl hout2) hcov_d
    exact head_wp_jump rfl rfl <| hJ24 m2 ⟨h2, ext2, mrk_d, ws1_d,
      (reasonsOutHdrRel_mcl hout2).symm ▸ hout2, hm6_2, hExtTrans hw2a_01 hw2a_2,
      hml_d, hwl_d, hcov2, hm2⟩
  refine wp_join0 (ReasonsPostInv exactHdr F ExtRel hp h ext lvl rsns tmp ar R)
    (fun _ mp hpp => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJpost mp hpp))
    fun J24 hJ24 => ?_
  rcases hinv_a with ⟨mcl_a, tk_a, mrk_a, ws1_a, hml_a, hwl_a, hcov_a, hmr⟩
  let h_a := analyzeReasonsHdr h1 mcl_a tk_a
  refine ar_ld_hdr (by decide) (FullHdr.slice_min_clr_len h_a) hmr <| ar_jnz_ugt (fun _ => ?_)
    (fun _ => callDelay "kissat_reduce_delay" hReduceDelay mcl_a tk_a mrk_a ws1_a mr J24
      hml_a hwl_a hcov_a hmr hJ24)
  refine wp_while_state0 (α := BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 32))
    (fun st => st.1.toNat)
    (fun st mr' =>
      let h_r := analyzeReasonsHdr h1 st.1 st.2.1
      st.2.2.1.length = h.max_vars.toNat ∧ st.2.2.2.length = 2 * h.max_vars.toNat ∧
      AnaMarksCov h_r st.2.2.1 st.2.2.2 ∧
      ArFocusMem hp h h_r ext1 st.2.2.1 lvl rsns tmp ar st.2.2.2 F R mr')
    (fun _ hJr => head_wp_jump rfl rfl <| hJr (mcl_a, tk_a, mrk_a, ws1_a) mr
      ⟨hml_a, hwl_a, hcov_a, hmr⟩) ?_
  intro _ ⟨mcl_r, tk_r, mrk_r, ws1_r⟩ mr' ⟨hml_r, hwl_r, hcov_r, hmr'⟩ ihr
  rw [Blocks.get_here]; dsimp only at hml_r hwl_r hcov_r hmr' ⊢
  let h_r := analyzeReasonsHdr h1 mcl_r tk_r
  have hfr_r : RestoreBumpHdrFrame h h_r := RestoreBumpHdrFrame.trans hfr1 ⟨rfl, rfl, rfl⟩
  have hmcl_r_cv : mcl_r.toNat ≤ h.cur_vars.toNat := hfr_cv hfr_r ▸ hcov_r.1
  refine ar_ld_hdr (by decide) (FullHdr.slice_min_clr_len h_r) hmr' <| ar_jnz_ugt (fun hgt => ?_)
    (fun _ => callDelay "kissat_bump_delay" hBumpDelay mcl_r tk_r mrk_r ws1_r mr' J24
      hml_r hwl_r hcov_r hmr' hJ24)
  have hmcl_pos : 0 < mcl_r.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
  have hm1_toNat : (mcl_r - 1#64).toNat = mcl_r.toNat - 1 := Common.bv64_sub1_toNat hmcl_pos
  have hm1_ws : (mcl_r - 1#64).toNat < ws1_r.length :=
    hwl_r.symm ▸ ar_lt_two_mul
      (Nat.lt_of_lt_of_le (hm1_toNat.symm ▸ Nat.sub_lt hmcl_pos Nat.one_pos) hmcl_r_cv) hcv_le
  have hpop := anaMarksCov_pop (hfr_cv hfr_r ▸ hfr_mv hfr_r ▸ hcv_le)
    (hfr_mv hfr_r ▸ hml_r) (hfr_mv hfr_r ▸ hwl_r) hcov_r hmcl_pos
  have hrv_cv : (ws1_r[(mcl_r - 1#64).toNat]'hm1_ws).toNat < h.cur_vars.toNat := by
    have h1' := hfr_cv hfr_r ▸ hpop.1
    change (ws1_r[(mcl_r - 1#64).toNat]?.getD 0#32).toNat < h.cur_vars.toNat at h1'
    rwa [List.getElem?_eq_getElem hm1_ws, Option.getD_some] at h1'
  have hrv_ml : (ws1_r[(mcl_r - 1#64).toNat]'hm1_ws).toNat < mrk_r.length :=
    hml_r.symm ▸ Nat.lt_of_lt_of_le hrv_cv hcv_le
  let h_r1 := analyzeReasonsHdr h1 (mcl_r - 1#64) tk_r
  refine ar_ld_hdr (by decide) (FullHdr.slice_min_clr_len h_r) hmr' <| head_wp_sub rfl rfl <|
    ar_st_hdr (by decide) (FullHdr.slice_min_clr_len h_r)
      ((FullHdr.set_min_clr_len_toBytes h_r (mcl_r - 1#64)).trans
        (congrArg FullHdr.toBytes (analyzeReasonsHdr_set_mcl h1 mcl_r tk_r (mcl_r - 1#64))))
      hmr' fun mr1 hmr1 =>
    ar_ld_hdr (by decide) (FullHdr.slice_min_clr_len h_r1) hmr1 <|
    ar_ld32_64 hm1_ws (sep_f2 hmr1) <| wp_join0
      (fun mr'' => ∃ mrk'' : List (BitVec 8), mrk''.length = h.max_vars.toNat ∧
        AnaMarksCov h_r1 mrk'' ws1_r ∧
        ArFocusMem hp h h_r1 ext1 mrk'' lvl rsns tmp ar ws1_r F R mr'')
      (fun _ mr'' ⟨mrk'', hml'', hcov'', hmr''⟩ => by
        rw [Blocks.get_here]
        exact head_wp_jump rfl rfl <| ihr (mcl_r - 1#64, tk_r, mrk'', ws1_r) mr''
          (hm1_toNat ▸ Nat.sub_lt hmcl_pos Nat.one_pos) ⟨hml'', hwl_r, hcov'', hmr''⟩)
      (fun _ hJ32 => head_wp_zext rfl (by decide) <| ar_jnz_ult
        (fun _ => ar_st8 hrv_ml (sep_f1 hmr1) fun mr'' hmr'' => head_wp_jump rfl rfl <|
          hJ32 mr'' ⟨mrk_r.set _ 0#8, (List.length_set ..).trans hml_r, by
            have h2 := hpop.2
            change AnaMarksCov (h_r.set_min_clr_len (mcl_r - 1#64))
              (mrk_r.set (ws1_r[(mcl_r - 1#64).toNat]?.getD 0#32).toNat 0#8) ws1_r at h2
            rw [List.getElem?_eq_getElem hm1_ws, Option.getD_some,
              analyzeReasonsHdr_set_mcl] at h2
            exact h2, sep_u1 hmr''⟩)
        (fun hge => by
          dsimp only [Arg.val, Prod.fst] at hge; rw [Common.bv32_setWidth64_toNat] at hge
          exact absurd hrv_cv (Nat.not_lt_of_ge hge)))

private def arRsnBodyExpr (hp pMrk pAna pLvl pAr cv lim : BitVec 64) (rsn : BitVec 32)
    (Jrs : Cont []) : Expr Val Cont [] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .group (sig := [[]]) (fun _ => .cons (fun _ => .jump Jrs ()) .nil)
      fun J34 =>
        arCmpJnz .ne (.var rsn) (.imm 4294967295)
          (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun q2 =>
           .let_ (Op.mk (.add i64) (.var q2.1, .imm 3, ())) fun q3 =>
           arLdHdr hp 48 fun al1 =>
           arCmpJnz .ule (.var q3.1) (.var al1)
             (arLd32Add2 pAr rsn fun sz =>
              .group (sig := [[]]) (fun _ => .cons (fun _ => .jump J34.1 ()) .nil)
                fun J40 =>
                  arCmpJnz .uge (.var sz) (.imm 3)
                    (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun q11 =>
                     .let_ (Op.mk (.add i64) (.var q11.1, .imm 3, ())) fun q12 =>
                     .let_ (Op.mk (.zext 32 64) (.var sz, ())) fun q13 =>
                     .let_ (Op.mk (.add i64) (.var q12.1, .var q13.1, ())) fun q14 =>
                     arLdHdr hp 48 fun al2 =>
                     arCmpJnz .ule (.var q14.1) (.var al2)
                       (arLdHdr hp 600 fun tk =>
                        .let_ (Op.mk (.add i64) (.var tk, .imm 1, ())) fun tk1 =>
                        arStHdr hp 600 (.var tk1.1)
                          (.group (sig := [[i32]]) (fun J46 => .cons (fun j_t =>
                            let j := j_t.1
                            arCmpJnz .ult (.var j) (.var sz)
                              (arLdHdr hp 272 fun mcl =>
                               arCmpJnz .ule (.var mcl) (.var lim)
                                 (arLd32Add3J pAr rsn j fun lit =>
                                  .let_ (Op.mk (.lshr i32) (.var lit, .imm 1, ())) fun ov =>
                                  .group (sig := [[]]) (fun _ => .cons (fun _ =>
                                    .let_ (Op.mk (.add i32) (.var j, .imm 1, ())) fun j1 =>
                                    .jump J46.1 (.var j1.1, ())) .nil)
                                    fun J52 =>
                                      arPushOvExpr hp pMrk pAna pLvl cv ov.1 J52.1)
                                 (.jump J40.1 ()))
                              (.jump J40.1 ())) .nil)
                            fun J46 => .jump J46.1 (.imm 0, ())))
                       (.jump J40.1 ()))
                    (.jump J40.1 ()))
             (.jump J34.1 ()))
          (.jump J34.1 ())) .nil)
    fun J32 =>
      arCmpJnz .ne (.var rsn) (.imm 4294967295)
        (.let_ (Op.mk (.and i32) (.var rsn, .imm 2147483648, ())) fun b2 =>
         arCmpJnz .ne (.var b2.1) (.imm 0)
           (.let_ (Op.mk (.and i32) (.var rsn, .imm 2147483647, ())) fun b4 =>
            .let_ (Op.mk (.lshr i32) (.var b4.1, .imm 1, ())) fun ov =>
            .group (sig := [[]]) (fun _ => .cons (fun _ => .jump Jrs ()) .nil)
              fun J38 => arPushOvExpr hp pMrk pAna pLvl cv ov.1 J38.1)
           (.jump J32.1 ()))
        (.jump J32.1 ())

private theorem reasons_rsn_body_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h h1 : FullHdr} {lvl ar : List (BitVec 32)}
    {Rest : Mem 64 → Prop} {lim : BitVec 64} {rsn : BitVec 32} {mi : Mem 64} {Jrs : Cont []}
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (har0 : ar.length = h.arena_cap.toNat)
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hlvl0 : lvl.length = h.max_vars.toNat)
    (hfr1 : RestoreBumpHdrFrame h h1)
    (hinv_i : RsnInv hp h h1 lvl ar Rest mi)
    (hJrs : ∀ m', RsnInv hp h h1 lvl ar Rest m' → Jrs () m') :
    wp Γ Q X (arRsnBodyExpr hp h.mark h.work_stk1 h.level h.arena h.cur_vars lim rsn Jrs) mi := by
  refine wp_join0 (fun m' => mi = m') ?_ (fun _ hJ32 =>
    ar_jnz_ne (fun _ => head_wp_and rfl rfl <| ar_jnz_ne
      (fun _ => head_wp_and rfl rfl <| head_wp_lshr_imm (c := 1) rfl rfl <|
        wp_join0 (RsnInv hp h h1 lvl ar Rest)
          (fun _ m'' hst => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJrs m'' hst))
          (fun _ hJ38 => reasons_push_ov_wp hmv_lt hcv_le hlvl0 hfr1 hinv_i hJ38))
      (fun _ => head_wp_jump rfl rfl (hJ32 mi rfl)))
      (fun _ => head_wp_jump rfl rfl (hJ32 mi rfl)))
  intro _ m' hm'; subst hm'; rw [Blocks.get_here]
  rcases hinv_i with ⟨mcl_i, tk_i, mrk_i, ws1_i, hml_i, hwl_i, hcov_i, hmi⟩
  let h_i := analyzeReasonsHdr h1 mcl_i tk_i
  have hfr_i : RestoreBumpHdrFrame h h_i := RestoreBumpHdrFrame.trans hfr1 ⟨rfl, rfl, rfl⟩
  have hal_i : h_i.arena_len = h.arena_len := hfr_al hfr_i
  have hinv_back : RsnInv hp h h1 lvl ar Rest mi :=
    ⟨mcl_i, tk_i, mrk_i, ws1_i, hml_i, hwl_i, hcov_i, hmi⟩
  refine wp_join0 (RsnInv hp h h1 lvl ar Rest)
    (fun _ m' hst => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJrs m' hst))
    fun _ hJ34 => ar_jnz_ne (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJ34 mi hinv_back))
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    ar_ld_hdr (by decide) (FullHdr.slice_arena_len h_i) hmi <|
    ar_jnz_ule (fun h3le => ?_) (fun _ => head_wp_jump rfl rfl (hJ34 mi hinv_back))
  have hrsn3 : rsn.toNat + 3 ≤ h.arena_len.toNat := by
    dsimp only [Arg.val, Prod.fst] at h3le
    rw [bv32_zext_add3_toNat, hal_i] at h3le; exact h3le
  have hsz_lt : rsn.toNat + 2 < ar.length :=
    har0.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) rsn.toNat)
      (Nat.le_trans hrsn3 hal_le)
  let sz := ar[rsn.toNat + 2]'hsz_lt
  refine ar_ld32_add2 hsz_lt (sep_f4 hmi) <| wp_join0 (RsnInv hp h h1 lvl ar Rest)
    (fun _ m' hst => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ34 m' hst))
    fun _ hJ40 => ar_jnz_uge (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJ40 mi hinv_back))
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| ar_ld_hdr (by decide) (FullHdr.slice_arena_len h_i) hmi <|
    ar_jnz_ule (fun hfit0 => ?_) (fun _ => head_wp_jump rfl rfl (hJ40 mi hinv_back))
  have hfit : rsn.toNat + 3 + sz.toNat ≤ h.arena_len.toNat := by
    dsimp only [Arg.val, Prod.fst] at hfit0
    rw [bv32_zext_add3_add_toNat, hal_i] at hfit0; exact hfit0
  refine ar_ld_hdr (by decide) (FullHdr.slice_search_ticks h_i) hmi <| head_wp_add rfl rfl <|
    ar_st_hdr (by decide) (FullHdr.slice_search_ticks h_i)
      ((FullHdr.set_search_ticks_toBytes h_i (tk_i + 1#64)).trans
        (congrArg FullHdr.toBytes (analyzeReasonsHdr_set_ticks h1 mcl_i tk_i (tk_i + 1#64))))
      hmi fun m_tk hm_tk => ?_
  refine wp_while_state1 (α := BitVec 32) id (fun j => sz.toNat - j.toNat)
    (fun j mj => j.toNat ≤ sz.toNat ∧ RsnInv hp h h1 lvl ar Rest mj)
    (fun _ hJ46 => head_wp_jump rfl rfl <| hJ46 0#32 m_tk ⟨Nat.zero_le _,
      mcl_i, tk_i + 1#64, mrk_i, ws1_i, hml_i, hwl_i,
      anaMarksCov_congr_hdr (h := h_i) (h' := analyzeReasonsHdr h1 mcl_i (tk_i + 1#64))
        rfl rfl rfl hcov_i, hm_tk⟩) ?_
  intro _ j mj ⟨_, mcl_j, tk_j, mrk_j, ws1_j, hml_j, hwl_j, hcov_j, hmj⟩ hRec
  rw [Blocks.get_here]; dsimp only
  let h_j := analyzeReasonsHdr h1 mcl_j tk_j
  have hinv_j : RsnInv hp h h1 lvl ar Rest mj :=
    ⟨mcl_j, tk_j, mrk_j, ws1_j, hml_j, hwl_j, hcov_j, hmj⟩
  refine ar_jnz_ult (fun hj_lt => ?_) (fun _ => head_wp_jump rfl rfl (hJ40 mj hinv_j))
  refine ar_ld_hdr (by decide) (FullHdr.slice_min_clr_len h_j) hmj <|
    ar_jnz_ule (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJ40 mj hinv_j))
  have hj_ar : rsn.toNat + 3 + j.toNat < ar.length :=
    har0.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt (rsn.toNat + 3))
      (Nat.le_trans hfit hal_le)
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := bv32_add1_toNat hj_lt sz.isLt
  refine ar_ld32_add3_j hj_ar (sep_f4 hmj) <| head_wp_lshr_imm (c := 1) rfl rfl <|
    wp_join0 (RsnInv hp h h1 lvl ar Rest)
      (fun _ mj' hst' => by
        rw [Blocks.get_here]
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hRec (j + 1#32) mj' (hj1.symm ▸ ar_sub_succ_lt hj_lt) ⟨hj1.symm ▸ hj_lt, hst'⟩)
      (fun _ hJ52 => reasons_push_ov_wp hmv_lt hcv_le hlvl0 hfr1 hinv_j hJ52)

private def arMarkStepExpr (pMrk pAna cv w : BitVec 64) (av : BitVec 32) (J : Cont [i64]) :
    Expr Val Cont [] :=
  .let_ (Op.mk (.zext 32 64) (.var av, ())) fun p1 =>
  arCmpJnz .ult (.var p1.1) (.var cv)
    (arLd8 pMrk av fun ld =>
     arMrk0Eq ld
       (arSt8 pMrk av 1#32
         (arSt32_64 pAna w av
           (.let_ (Op.mk (.add i64) (.var w, .imm 1, ())) fun w1 => .jump J (.var w1.1, ()))))
       (.jump J (.var w, ())))
    (.jump J (.var w, ()))

private theorem reasons_mark_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {h : FullHdr} {mrk1 : List (BitVec 8)} {ws1_1 : List (BitVec 32)}
    {Hdr Rest : Mem 64 → Prop} {w : BitVec 64} {av : BitVec 32} {ml : Mem 64} {J : Cont [i64]}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hml1 : mrk1.length = h.max_vars.toNat) (hwl1 : ws1_1.length = 2 * h.max_vars.toNat)
    (hcov1 : AnaMarksCov (h.set_min_clr_len w) mrk1 ws1_1)
    (hm : (Hdr ⋆ (array (t := i8) h.mark mrk1 ⋆ (array (t := i32) h.work_stk1 ws1_1 ⋆ Rest))) ml)
    (hJ : ∀ w' mrk' ws1' ml',
      mrk'.length = h.max_vars.toNat → ws1'.length = 2 * h.max_vars.toNat →
      AnaMarksCov (h.set_min_clr_len w') mrk' ws1' →
      (Hdr ⋆ (array (t := i8) h.mark mrk' ⋆ (array (t := i32) h.work_stk1 ws1' ⋆ Rest))) ml' →
      J (w', ()) ml') :
    wp Γ Q X (arMarkStepExpr h.mark h.work_stk1 h.cur_vars w av J) ml := by
  have hstay : J (w, ()) ml := hJ w mrk1 ws1_1 ml hml1 hwl1 hcov1 hm
  refine head_wp_zext rfl (by decide) <| ar_jnz_ult (fun hav_lt0 => ?_)
    (fun _ => head_wp_jump rfl rfl hstay)
  have hav_lt : av.toNat < h.cur_vars.toNat := Common.bv32_setWidth64_toNat av ▸ hav_lt0
  have hav_ml : av.toNat < mrk1.length := hml1.symm ▸ Nat.lt_of_lt_of_le hav_lt hcv_le
  refine ar_ld8 hav_ml (sep_f1 hm) <| ar_mrk0_eq (fun hmrk0_el => ?_)
    (fun _ => head_wp_jump rfl rfl hstay)
  have hmrk0 : mrk1[av.toNat]?.getD 0#8 = 0#8 := by
    rw [List.getElem?_eq_getElem hav_ml, Option.getD_some]; exact hmrk0_el
  have hpush := reasons_push_cov hmv_lt hcv_le (h_a := h.set_min_clr_len w) ⟨rfl, rfl, rfl⟩
    hml1 hwl1 hcov1 hav_lt hmrk0
  have hw_ws1 : w.toNat < ws1_1.length := hwl1.symm ▸ ar_lt_two_mul hpush.1 hcv_le
  refine ar_st8 hav_ml (sep_f1 hm) fun m1 hm1 =>
    ar_st32_64 hw_ws1 (sep_f2 (sep_u1 hm1)) fun m2 hm2 =>
    head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      hJ (w + 1#64) (mrk1.set av.toNat 1#8) (ws1_1.set w.toNat av) m2
        ((List.length_set ..).trans hml1) ((List.length_set ..).trans hwl1) ?_ (sep_u2 hm2)
  have hsh : (h.set_min_clr_len w).set_min_clr_len (w + 1#64) = h.set_min_clr_len (w + 1#64) := by
    cases h; rfl
  exact hsh ▸ hpush.2

private def arTmpStepExpr (pMrk pLvl pAna cv w : BitVec 64) (tv : BitVec 32) (J : Cont [i64]) :
    Expr Val Cont [] :=
  .let_ (Op.mk (.zext 32 64) (.var tv, ())) fun p1 =>
  arCmpJnz .ult (.var p1.1) (.var cv)
    (arLd32_32 pLvl tv fun lval =>
     arCmpJnz .ugt (.var lval) (.imm 0)
       (arLd8 pMrk tv fun ld =>
        arMrk0Eq ld
          (arCmpJnz .ult (.var w) (.var cv)
            (arSt8 pMrk tv 1#32
              (arSt32_64 pAna w tv
                (.let_ (Op.mk (.add i64) (.var w, .imm 1, ())) fun w1 =>
                 .jump J (.var w1.1, ()))))
            (.jump J (.var w, ())))
          (.jump J (.var w, ())))
       (.jump J (.var w, ())))
    (.jump J (.var w, ()))

private theorem reasons_tmp_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {h : FullHdr} {mrk2 : List (BitVec 8)} {lvl ws1_2 : List (BitVec 32)}
    {Hdr Rest : Mem 64 → Prop} {w2 : BitVec 64} {tv : BitVec 32} {m2 : Mem 64} {J : Cont [i64]}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hlvl0 : lvl.length = h.max_vars.toNat)
    (hml2 : mrk2.length = h.max_vars.toNat) (hwl2 : ws1_2.length = 2 * h.max_vars.toNat)
    (hcov2 : AnaMarksCov (h.set_min_clr_len w2) mrk2 ws1_2)
    (hm : (Hdr ⋆ (array (t := i8) h.mark mrk2 ⋆ (array (t := i32) h.work_stk1 ws1_2 ⋆
      (array (t := i32) h.level lvl ⋆ Rest)))) m2)
    (hJ : ∀ w' mrk' ws1' m',
      mrk'.length = h.max_vars.toNat → ws1'.length = 2 * h.max_vars.toNat →
      AnaMarksCov (h.set_min_clr_len w') mrk' ws1' →
      (Hdr ⋆ (array (t := i8) h.mark mrk' ⋆ (array (t := i32) h.work_stk1 ws1' ⋆
        (array (t := i32) h.level lvl ⋆ Rest)))) m' → J (w', ()) m') :
    wp Γ Q X (arTmpStepExpr h.mark h.level h.work_stk1 h.cur_vars w2 tv J) m2 := by
  have hstay : J (w2, ()) m2 := hJ w2 mrk2 ws1_2 m2 hml2 hwl2 hcov2 hm
  refine head_wp_zext rfl (by decide) <| ar_jnz_ult (fun htv_lt0 => ?_)
    (fun _ => head_wp_jump rfl rfl hstay)
  have htv_lt : tv.toNat < h.cur_vars.toNat := Common.bv32_setWidth64_toNat tv ▸ htv_lt0
  have htv_lvl : tv.toNat < lvl.length := hlvl0.symm ▸ Nat.lt_of_lt_of_le htv_lt hcv_le
  have htv_ml : tv.toNat < mrk2.length := hml2.symm ▸ Nat.lt_of_lt_of_le htv_lt hcv_le
  refine ar_ld32_32 htv_lvl (sep_f3 hm) <| ar_jnz_ugt (fun _ => ?_)
    (fun _ => head_wp_jump rfl rfl hstay)
  refine ar_ld8 htv_ml (sep_f1 hm) <| ar_mrk0_eq (fun hmrk0_el => ?_)
    (fun _ => head_wp_jump rfl rfl hstay)
  refine ar_jnz_ult (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hstay)
  have hmrk0 : mrk2[tv.toNat]?.getD 0#8 = 0#8 := by
    rw [List.getElem?_eq_getElem htv_ml, Option.getD_some]; exact hmrk0_el
  have hpush := reasons_push_cov hmv_lt hcv_le (h_a := h.set_min_clr_len w2) ⟨rfl, rfl, rfl⟩
    hml2 hwl2 hcov2 htv_lt hmrk0
  have hw_ws1 : w2.toNat < ws1_2.length := hwl2.symm ▸ ar_lt_two_mul hpush.1 hcv_le
  refine ar_st8 htv_ml (sep_f1 hm) fun m3 hm3 =>
    ar_st32_64 hw_ws1 (sep_f2 (sep_u1 hm3)) fun m4 hm4 =>
    head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      hJ (w2 + 1#64) (mrk2.set tv.toNat 1#8) (ws1_2.set w2.toNat tv) m4
        ((List.length_set ..).trans hml2) ((List.length_set ..).trans hwl2) ?_ (sep_u2 hm4)
  have hsh : (h.set_min_clr_len w2).set_min_clr_len (w2 + 1#64) = h.set_min_clr_len (w2 + 1#64) :=
    by cases h; rfl
  exact hsh ▸ hpush.2

private def arAllowLoopExpr (hp pMrk pAna pLvl pTmp pRsn pAr cv tlen_r w2 lim : BitVec 64)
    (Jpost : Cont []) : Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun Jloop => .cons (fun xs =>
    let i := xs.1
    .group (sig := [[]]) (fun _ => .cons (fun _ =>
      arRollbackExpr hp pMrk pAna cv w2 lim Jpost) .nil)
      fun Jr =>
      arCmpJnz .ult (.var i) (.var tlen_r)
        (arLdHdr hp 272 fun mcl =>
         arCmpJnz .ule (.var mcl) (.var lim)
           (arLd32_64 pTmp i fun raw =>
            .let_ (Op.mk (.lshr i32) (.var raw, .imm 1, ())) fun uv =>
            .group (sig := [[i32]]) (fun _ => .cons (fun rsn_t =>
              .group (sig := [[]]) (fun _ => .cons (fun _ =>
                .let_ (Op.mk (.add i64) (.var i, .imm 1, ())) fun i1 =>
                .jump Jloop.1 (.var i1.1, ())) .nil)
                fun Jrs => arRsnBodyExpr hp pMrk pAna pLvl pAr cv lim rsn_t.1 Jrs.1) .nil)
              fun Jgot =>
              .let_ (Op.mk (.zext 32 64) (.var uv.1, ())) fun p6 =>
              arCmpJnz .ult (.var p6.1) (.var cv)
                (arLd32_32 pRsn uv.1 fun rsn => .jump Jgot.1 (.var rsn, ()))
                (.jump Jgot.1 (.imm 4294967295, ())))
           (.jump Jr.1 ()))
        (.jump Jr.1 ())) .nil)
    fun Jloop => .jump Jloop.1 (.imm 0, ())

private theorem reasons_allow_loop_wp {Γ : Env} {Q : Post []} {X : XPost} {exactHdr : Bool}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    {hp : BitVec 64} {h h1 : FullHdr} {ext ext1 : List (BitVec 64)}
    {mrk : List (BitVec 8)} {lvl rsns tmp ar ws1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {mrk2 : List (BitVec 8)} {ws1_2 : List (BitVec 32)}
    {tlen_r w2 : BitVec 64} {m1 : Mem 64} {Jpost : Cont []}
    (hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    (hF : ∀ hp h h', RestoreBumpHdrFrame h h' → F hp h = F hp h')
    (hBumpDelay : Γ.Has "kissat_bump_delay" (reasonsM6CallSpecWith exactHdr F [i64] [] ExtRel))
    (hReduceDelay : Γ.Has "kissat_reduce_delay" (reasonsM6CallSpecWith exactHdr F [i64] [] ExtRel))
    (hpre : AnalyzeReasonsPre hp h ext mrk lvl rsns tmp ar ws1)
    (hout1 : reasonsOutHdrRel exactHdr h h1 w2)
    (hm6_1 : M6Geom hp ext1) (hw2a_01 : ExtRel ext ext1)
    (hml2 : mrk2.length = h.max_vars.toNat) (hwl2 : ws1_2.length = 2 * h.max_vars.toNat)
    (hcov1' : AnaMarksCov h1 mrk2 ws1_2)
    (hm1 : (AnalyzeReasonsMem hp h1 ext1 mrk2 lvl rsns tmp ar ws1_2 ⋆ F hp h1 ⋆ R) m1)
    (htr_le : tlen_r.toNat ≤ h.cur_vars.toNat)
    (hJpost : ∀ mp, ReasonsPostInv exactHdr F ExtRel hp h ext lvl rsns tmp ar R mp → Jpost () mp) :
    wp Γ Q X (arAllowLoopExpr hp h.mark h.work_stk1 h.level h.tmp_lits h.reason h.arena h.cur_vars
      tlen_r w2 (w2 * 10#64) Jpost) m1 := by
  have hfr1 := reasonsOutHdrRel_frame hout1
  have hcv_le := hpre.cur_vars_le
  refine wp_while_state1 (α := BitVec 64) id (fun i => tlen_r.toNat - i.toNat)
    (fun i mi => i.toNat ≤ tlen_r.toNat ∧ ReasonsAllowInv F hp h h1 ext1 lvl rsns tmp ar R mi)
    (fun _ hJ => head_wp_jump rfl rfl <| hJ 0#64 m1 ⟨Nat.zero_le _, by
      have heq1 : analyzeReasonsHdr h1 h1.min_clr_len h1.search_ticks = h1 := by cases h1; rfl
      exact ⟨h1.min_clr_len, h1.search_ticks, mrk2, ws1_2, hml2, hwl2, heq1.symm ▸ hcov1',
        heq1.symm ▸ ar_to_focus hF hfr1 hm1⟩⟩) ?_
  intro _ i mi ⟨_, mcl_i, tk_i, mrk_i, ws1_i, hml_i, hwl_i, hcov_i, hmi⟩ hRec
  rw [Blocks.get_here]; dsimp only
  let h_i := analyzeReasonsHdr h1 mcl_i tk_i
  have hinv_i : ReasonsAllowInv F hp h h1 ext1 lvl rsns tmp ar R mi :=
    ⟨mcl_i, tk_i, mrk_i, ws1_i, hml_i, hwl_i, hcov_i, hmi⟩
  refine wp_join0 (ReasonsAllowInv F hp h h1 ext1 lvl rsns tmp ar R)
    (fun _ mr hinv_a => by
      rw [Blocks.get_here]
      exact reasons_rollback_wp (ExtRel := ExtRel) (fun {_ _ _} h1 h2 => hExtTrans h1 h2)
        hF hBumpDelay hReduceDelay hpre hout1 hm6_1 hw2a_01 hinv_a hJpost)
    fun _ hJr => ar_jnz_ult (fun hi_lt => ?_) (fun _ => head_wp_jump rfl rfl (hJr mi hinv_i))
  refine ar_ld_hdr (by decide) (FullHdr.slice_min_clr_len h_i) hmi <|
    ar_jnz_ule (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJr mi hinv_i))
  have hi_tmp : i.toNat < tmp.length :=
    hpre.tmp_len_arr.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi_lt htr_le) hcv_le
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat_lt hi_lt
  refine ar_ld32_64 hi_tmp (sep_f5 hmi) <| head_wp_lshr_imm (c := 1) rfl rfl <|
    wp_join_group (ts := [i32]) (fun _ m' => mi = m')
      (fun _ xs m' hm' => by
        subst hm'; rw [Blocks.get_here]
        exact wp_join0 (ReasonsAllowInv F hp h h1 ext1 lvl rsns tmp ar R)
          (fun _ mi' hst => by
            rw [Blocks.get_here]
            exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
              hRec (i + 1#64) mi' (hi1.symm ▸ ar_sub_succ_lt hi_lt) ⟨hi1.symm ▸ hi_lt, hst⟩)
          (fun _ hJrs => reasons_rsn_body_wp hpre.arena_len_le hpre.ar_len hpre.max_vars_lt
            hcv_le hpre.lvl_len hfr1 hinv_i hJrs))
      (fun _ hJgot => head_wp_zext rfl (by decide) <| ar_jnz_ult
        (fun huv_lt => ar_ld32_32
          (hpre.rsns_len.symm ▸ Nat.lt_of_lt_of_le (Common.bv32_setWidth64_toNat _ ▸ huv_lt) hcv_le)
          (sep_f6 hmi) <| head_wp_jump rfl rfl (hJgot _ mi rfl))
        (fun _ => head_wp_jump rfl rfl (hJgot _ mi rfl)))

/-! ## 3. Main Framed & Pure WP Theorems -/

public theorem kissat_analyze_reason_side_literals_wp_framed (Γ : Env) (exactHdr : Bool)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hExtRefl : ∀ e, ExtRel e e)
    (hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    (hF : ∀ hp h h', RestoreBumpHdrFrame h h' → F hp h = F hp h')
    (hDelaying : Γ.Has "kissat_delaying" (reasonsM6CallSpecWith exactHdr F [i64] [.bool] ExtRel))
    (hDrAllow : Γ.Has "kissat_decision_rate_allow"
      (reasonsM6CallSpecWith exactHdr F [] [.bool] ExtRel))
    (hBumpDelay : Γ.Has "kissat_bump_delay" (reasonsM6CallSpecWith exactHdr F [i64] [] ExtRel))
    (hReduceDelay : Γ.Has "kissat_reduce_delay"
      (reasonsM6CallSpecWith exactHdr F [i64] [] ExtRel)) :
    ∀ a m Q X, reasonsCallSpecWith exactHdr F ExtRel a m Q X →
      Func.wp Γ kissat_analyze_reason_side_literals_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, mrk, lvl, rsns, tmp, ar, ws1, R, hpre, hm, hQ⟩
  have hmv_lt := hpre.max_vars_lt; have hcv_le := hpre.cur_vars_le
  have hmrk0 := hpre.mrk_len; have hlvl0 := hpre.lvl_len
  have htmp0 := hpre.tmp_len_arr; have hws10 := hpre.ws1_len
  have hmf := ar_to_focus hF (RestoreBumpHdrFrame.refl h) hm
  let LoopState : BitVec 64 → Mem 64 → Prop := fun w ml =>
    ∃ (mrk1 : List (BitVec 8)) (ws1_1 : List (BitVec 32)),
      mrk1.length = h.max_vars.toNat ∧ ws1_1.length = 2 * h.max_vars.toNat ∧
      AnaMarksCov (h.set_min_clr_len w) mrk1 ws1_1 ∧
      ArFocusMem hp h h ext mrk1 lvl rsns tmp ar ws1_1 F R ml
  dsimp only [Func.wp, kissat_analyze_reason_side_literals_body, Prod.fst, Prod.snd]
  refine ar_ld_hdr (by decide) (FullHdr.slice_probing h) hmf <| ar_jnz_ne (fun hpnz => ?_)
    (fun hprob0 => ?_)
  · have hout : reasonsOutHdrRel exactHdr h h h.min_clr_len := by
      cases exactHdr
      · exact ⟨RestoreBumpHdrFrame.refl h, rfl⟩
      · exact ⟨h.search_ticks, by cases h; rfl⟩
    exact head_wp_ret rfl <| hQ h h.min_clr_len ext mrk ws1 m hout
      ⟨hpre.m6, hExtRefl ext, rfl, rfl, hpre.min_clr_len_le, hpre.mrk_zero,
        fun h0 => absurd h0 hpnz, fun _ => rfl⟩ hm
  · refine ar_ld_hdr (by decide) (FullHdr.slice_cur_vars h) hmf <|
      ar_ld_hdr (by decide) (FullHdr.slice_res_sz h) hmf <|
      wp_join_group (ts := [i64]) (fun xs m1 => xs.1.toNat ≤ h.cur_vars.toNat ∧ m1 = m) ?_
        (fun _ hJa => ar_jnz_ugt (fun _ => head_wp_jump rfl rfl (hJa _ m ⟨Nat.le_refl _, rfl⟩))
          (fun hle => head_wp_jump rfl rfl (hJa _ m ⟨hle, rfl⟩)))
    intro _ xs m1 ⟨hana_le, hmEq⟩; subst m1; rw [Blocks.get_here]
    let ana_n := xs.1
    refine ar_ld_hdr (by decide) (FullHdr.slice_mark h) hmf <|
      ar_ld_hdr (by decide) (FullHdr.slice_work_stk1 h) hmf <|
      ar_ld_hdr (by decide) (FullHdr.slice_tmp_lits h) hmf <|
      ar_ld_hdr (by decide) (FullHdr.slice_level h) hmf <|
      ar_ld_hdr (by decide) (FullHdr.slice_reason h) hmf <|
      ar_ld_hdr (by decide) (FullHdr.slice_arena h) hmf ?_
    refine wp_while_state (α := BitVec 64 × BitVec 64) (fun st => (st.1, st.2, ()))
      (fun st => ana_n.toNat - st.2.toNat)
      (fun st ml => st.2.toNat ≤ ana_n.toNat ∧ LoopState st.1 ml)
      (fun _ hJ => head_wp_jump rfl rfl <| hJ (0#64, 0#64) m ⟨Nat.zero_le _, mrk, ws1, hmrk0,
        hws10, anaMarksCov_empty hpre.mrk_zero rfl, hmf⟩) ?_
    intro _ ⟨w, k⟩ ml ⟨_, mrk1, ws1_1, hml1, hwl1, hcov1, hm1⟩ hRec
    rw [Blocks.get_here]; dsimp only
    refine ar_jnz_ult (fun hk_lt => ?_) (fun _ => ?_)
    · have hk_ws1 : k.toNat < ws1_1.length :=
        hwl1.symm ▸ ar_lt_two_mul (Nat.lt_of_lt_of_le hk_lt hana_le) hcv_le
      have hk1 : (k + 1#64).toNat = k.toNat + 1 := bv64_add1_toNat_lt hk_lt
      refine ar_ld32_64 hk_ws1 (sep_f2 hm1) <| wp_join_group (ts := [i64])
        (fun xs2 m2 => LoopState xs2.1 m2)
        (fun _ xs2 m2 hst2 => by
          rw [Blocks.get_here]
          exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            hRec (xs2.1, k + 1#64) m2 (hk1.symm ▸ ar_sub_succ_lt hk_lt) ⟨hk1.symm ▸ hk_lt, hst2⟩)
        (fun _ hJ => reasons_mark_step_wp hmv_lt hcv_le hml1 hwl1 hcov1 hm1
          fun w' mrk' ws1' ml' hml' hwl' hcov' hm' =>
            hJ (w', ()) ml' ⟨mrk', ws1', hml', hwl', hcov', hm'⟩)
    · refine ar_ld_hdr (by decide) (FullHdr.slice_tmp_len h) hm1 <|
        wp_join_group (ts := [i64]) (fun xs2 m2 => LoopState xs2.1 m2) ?_ ?_
      · intro _ xs2 m2 ⟨mrk2, ws1_2, hml2, hwl2, hcov2, hm2⟩
        rw [Blocks.get_here]
        let w2 := xs2.1; let h_w2 := h.set_min_clr_len w2
        refine ar_st_hdr (by decide) (FullHdr.slice_min_clr_len h)
          (FullHdr.set_min_clr_len_toBytes h w2) hm2 fun m3 hm3 =>
          ar_jnz_eq (fun hw2_0 => ?_) (fun _ => ?_)
        · have hw2_eq : w2 = 0#64 := hw2_0
          have hm3' := ar_of_focus hF (h := h) (h_cur := h_w2) ⟨rfl, rfl, rfl⟩
            (show ArFocusMem hp h h_w2 ext mrk2 lvl rsns tmp ar ws1_2 F R m3 from hm3)
          exact head_wp_ret rfl <| hQ h_w2 0#64 ext mrk2 ws1_2 m3
            (hw2_eq ▸ reasonsOutHdrRel_of_set_mcl exactHdr h 0#64)
            ⟨hpre.m6, hExtRefl ext, hml2.trans hmrk0.symm, hwl2.trans hws10.symm,
              by change (0#64 : BitVec 64).toNat ≤ _; exact Nat.zero_le _,
              mrkZero_of_anaMarksCov_zero (h := h_w2) hcov2 hw2_eq,
              fun _ => ⟨by change (0#64 : BitVec 64).toNat ≤ _; exact Nat.zero_le _,
                fun _ hk => absurd hk (Nat.not_lt_zero _)⟩,
              fun hne => absurd hprob0 hne⟩ hm3'
        · refine wp_join0 (ReasonsPostInv exactHdr F ExtRel hp h ext lvl rsns tmp ar R)
            (fun _ mp hpost => by
              rw [Blocks.get_here]; exact reasons_clear_wp hF hpre hprob0 hpost hQ)
            fun _ hJpost => ?_
          have hw2_cv : w2.toNat ≤ h.cur_vars.toNat := hcov2.1
          have hb_w2 := reasonsBounds_of_frame hpre (h' := h_w2) ⟨rfl, rfl, rfl⟩ hpre.m6 hml2 hwl2
            (show h_w2.min_clr_len.toNat ≤ h.max_vars.toNat from Nat.le_trans hw2_cv hcv_le)
          refine wp_call_of_spec _ _ (hDelaying (hp, 0#64, ()) m3 _ X ?_)
          refine ⟨h_w2, ext, mrk2, lvl, rsns, tmp, ar, ws1_2, R, hb_w2,
            ar_of_focus hF (h := h) (h_cur := h_w2) ⟨rfl, rfl, rfl⟩
              (show ArFocusMem hp h h_w2 ext mrk2 lvl rsns tmp ar ws1_2 F R m3 from hm3),
            fun ⟨dl, ⟨⟩⟩ h0 ext0 m0 hr0 hm6_0 hw2a_0 hm0 => ?_⟩
          have hout0 := reasonsOutHdrRel_trans_call (reasonsOutHdrRel_of_set_mcl exactHdr h w2) hr0
          have hfr0 := reasonsOutHdrRel_frame hout0
          have hcov0 := anaMarksCov_congr_hdr (h := h_w2) (h' := h0)
            (congrArg FullHdrCfg.max_vars hfr0.cfg) (congrArg CoreHdrExceptMcl.cur_vars hfr0.core)
            (reasonsOutHdrRel_mcl hout0) hcov2
          refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl <| hJpost m0
            ⟨h0, ext0, mrk2, ws1_2, (reasonsOutHdrRel_mcl hout0).symm ▸ hout0,
              hm6_0, hw2a_0, hml2, hwl2, hcov0, hm0⟩) fun _ => ?_
          have hb0 := reasonsBounds_of_frame hpre hfr0 hm6_0 hml2 hwl2
            ((reasonsOutHdrRel_mcl hout0).symm ▸ Nat.le_trans hw2_cv hcv_le)
          refine wp_call_of_spec _ _ (hDrAllow (hp, ()) m0 _ X ?_)
          refine ⟨h0, ext0, mrk2, lvl, rsns, tmp, ar, ws1_2, R, hb0, hm0,
            fun ⟨allow, ⟨⟩⟩ h1 ext1 m1 hr1 hm6_1 hw2a_1 hm1 => ?_⟩
          have hout1 := reasonsOutHdrRel_trans_call hout0 hr1
          have hfr1 := reasonsOutHdrRel_frame hout1
          have hw2a_01 := hExtTrans hw2a_0 hw2a_1
          have hcov1' := anaMarksCov_congr_hdr (h := h_w2) (h' := h1)
            (congrArg FullHdrCfg.max_vars hfr1.cfg) (congrArg CoreHdrExceptMcl.cur_vars hfr1.core)
            (reasonsOutHdrRel_mcl hout1) hcov2
          refine head_wp_jnz rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl <| hJpost m1
            ⟨h1, ext1, mrk2, ws1_2, (reasonsOutHdrRel_mcl hout1).symm ▸ hout1,
              hm6_1, hw2a_01, hml2, hwl2, hcov1', hm1⟩)
          have hm1f := ar_to_focus hF hfr1 hm1
          refine head_wp_mul rfl rfl <| ar_ld_hdr (by decide) (FullHdr.slice_tmp_len h1) hm1f <|
            wp_join_group (ts := [i64]) (fun xs3 mt => xs3.1.toNat ≤ h.cur_vars.toNat ∧ mt = m1)
              (fun _ xs3 _ ⟨htr_le, hmEq⟩ => by
                subst hmEq; rw [Blocks.get_here]
                exact reasons_allow_loop_wp (ExtRel := ExtRel)
                  (fun {_ _ _} h1 h2 => hExtTrans h1 h2) hF hBumpDelay hReduceDelay hpre hout1
                  hm6_1 hw2a_01 hml2 hwl2 hcov1' hm1 htr_le hJpost)
              (fun _ hJt => ar_jnz_ugt
                (fun _ => head_wp_jump rfl rfl (hJt _ m1 ⟨Nat.le_refl _, rfl⟩))
                (fun hle => head_wp_jump rfl rfl (hJt _ m1 ⟨hle, rfl⟩)))
      · intro _ hJw2
        refine ar_jnz_ule (fun _ => ?_)
          (fun _ => head_wp_jump rfl rfl (hJw2 (w, ()) ml ⟨mrk1, ws1_1, hml1, hwl1, hcov1, hm1⟩))
        refine wp_while_state (α := BitVec 64 × BitVec 64) (fun st => (st.1, st.2, ()))
          (fun st => st.2.toNat) (fun st m2 => st.2.toNat ≤ h.tmp_len.toNat ∧ LoopState st.1 m2)
          (fun _ hJ => head_wp_jump rfl rfl <| hJ (w, h.tmp_len) ml
            ⟨Nat.le_refl _, mrk1, ws1_1, hml1, hwl1, hcov1, hm1⟩) ?_
        intro _ ⟨w2, ti⟩ m2 ⟨hti_le, mrk2, ws1_2, hml2, hwl2, hcov2, hm2⟩ hRec2
        rw [Blocks.get_here]; dsimp only
        refine ar_jnz_ugt (fun hti_pos => ?_)
          (fun _ => head_wp_jump rfl rfl (hJw2 (w2, ()) m2 ⟨mrk2, ws1_2, hml2, hwl2, hcov2, hm2⟩))
        have hti1_to : (ti - 1#64).toNat = ti.toNat - 1 := Common.bv64_sub1_toNat hti_pos
        have hti1_lt : (ti - 1#64).toNat < h.tmp_len.toNat :=
          hti1_to ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hti_pos Nat.one_pos) hti_le
        have hti1_tmp : (ti - 1#64).toNat < tmp.length :=
          htmp0.symm ▸ Nat.lt_of_lt_of_le hti1_lt hpre.tmp_len_le
        refine head_wp_sub rfl rfl <| ar_ld32_64 hti1_tmp (sep_f5 hm2) <|
          head_wp_lshr_imm (c := 1) rfl rfl <| wp_join_group (ts := [i64])
            (fun xs3 m3 => LoopState xs3.1 m3)
            (fun _ xs3 m3 hst3 => by
              rw [Blocks.get_here]
              exact head_wp_jump rfl rfl <| hRec2 (xs3.1, ti - 1#64) m3
                (hti1_to ▸ Nat.sub_lt hti_pos Nat.one_pos)
                ⟨hti1_to ▸ Nat.le_trans (Nat.sub_le _ 1) hti_le, hst3⟩)
            (fun _ hJ => reasons_tmp_step_wp hmv_lt hcv_le hlvl0 hml2 hwl2 hcov2 hm2
              fun w' mrk' ws1' m' hml' hwl' hcov' hm' =>
                hJ (w', ()) m' ⟨mrk', ws1', hml', hwl', hcov', hm'⟩)

public theorem kissat_analyze_reason_side_literals_wp (Γ : Env)
    (hDelaying : Γ.Has "kissat_delaying" (m6DelayW2aSpec [i64] [.bool]))
    (hDrAllow : Γ.Has "kissat_decision_rate_allow" (m6DelayW2aSpec [] [.bool]))
    (hBumpDelay : Γ.Has "kissat_bump_delay" (m6DelayW2aSpec [i64] []))
    (hReduceDelay : Γ.Has "kissat_reduce_delay" (m6DelayW2aSpec [i64] [])) :
    ∀ a m Q X, Spec.Analyze.analyzeReasonsSpec a m Q X →
      Func.wp Γ kissat_analyze_reason_side_literals_body a m Q X :=
  fun a m Q X hs =>
    kissat_analyze_reason_side_literals_wp_framed Γ true analyzeEmpFrame (ExtRel := M6ExtW2aRel)
      M6ExtW2aRel.refl M6ExtW2aRel.trans (fun _ _ _ _ => rfl)
      (hDelaying.of_le reasonsM6CallSpecWith_of_spec)
      (hDrAllow.of_le reasonsM6CallSpecWith_of_spec)
      (hBumpDelay.of_le reasonsM6CallSpecWith_of_spec)
      (hReduceDelay.of_le reasonsM6CallSpecWith_of_spec)
      a m Q X (analyzeReasonsSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
