/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Factor.CommitWatchHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Factor
public import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

set_option autoImplicit false

open _root_.Std.ExtHashMap _root_.LeanQbe.T _root_.LeanQbe.T.FC FC.Head
open _root_.LeanQbe.T.Examples.Kissat _root_.LeanQbe.T.Examples.Kissat.Proofs.Clause
open _root_.LeanQbe.T.Examples.Kissat.Proofs.Watch _root_.LeanQbe.T.Examples.Kissat.Spec
open _root_.LeanQbe.T.Examples.Kissat.Spec.Arena _root_.LeanQbe.T.Examples.Kissat.Spec.Backtrack
open _root_.LeanQbe.T.Examples.Kissat.Spec.Dense _root_.LeanQbe.T.Examples.Kissat.Spec.Factor
open _root_.LeanQbe.T.Examples.Kissat.Spec.Watch

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

/-! ## 0. Pure Arithmetic, Separation & `O(1)` `FC.Head` Micro-Kit -/

private theorem ca_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem ca_sub_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem ca_eq_le {a b : Nat} (h1 : a ≤ b) (h2 : ¬a < b) : a = b :=
  Nat.le_antisymm h1 (Nat.le_of_not_lt h2)
private theorem ca_add_lt {a b c d : Nat} (hb : b < c) (hle : a + c ≤ d) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb a) hle
private theorem ca_add2_lt {a n : Nat} (h : a + 3 ≤ n) : a + 2 < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) a) h
private theorem ca_bv32_succ {i : Nat} (hi : i + 1 < 2 ^ 32)
    (hm : (BitVec.ofNat 32 i).toNat = i) : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, hm, show (1#32 : BitVec 32).toNat = 1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi])
private theorem ca_bv32_eq {i : Nat} {x : BitVec 32} (hm : (BitVec.ofNat 32 i).toNat = i)
    (hx : i = x.toNat) : BitVec.ofNat 32 i = x := BitVec.eq_of_toNat_eq (hm.trans hx)
private theorem ca_getD_lt {xs : List (BitVec 32)} {i b : Nat} (hi : i < xs.length)
    (h : (xs[i]?.getD 0#32).toNat < b) : (xs[i]'hi).toNat < b := by
  rwa [List.getElem?_eq_getElem hi, Option.getD_some] at h
private theorem ca_getD_le {xs : List (BitVec 32)} {i a b : Nat} (hi : i < xs.length)
    (h : a + (xs[i]?.getD 0#32).toNat ≤ b) : a + (xs[i]'hi).toNat ≤ b := by
  rwa [List.getElem?_eq_getElem hi, Option.getD_some] at h
private theorem ca_addr_u64 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]; rfl)
private theorem ca_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  rw [ca_addr_u64, Common.bv32_setWidth64_toNat]
private theorem ca_ar_off2 (cref : BitVec 32) :
    (BitVec.setWidth 64 cref + 2#64).toNat = cref.toNat + 2 := by
  rw [BitVec.toNat_add, Common.bv32_setWidth64_toNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right cref.isLt 2) (by decide))]
private theorem ca_ar_off3 (cref j : BitVec 32) :
    ((BitVec.setWidth 64 cref + 3#64) + BitVec.setWidth 64 j).toNat = cref.toNat + 3 + j.toNat := by
  have h2 : (BitVec.setWidth 64 cref + 3#64).toNat = cref.toNat + 3 := by
    rw [Common.bv64_add3_toNat (Common.bv32_setWidth64_toNat cref ▸
      Nat.lt_trans (Nat.add_lt_add_right cref.isLt 3) (by decide)), Common.bv32_setWidth64_toNat]
  rw [Common.bv64_add_u32_toNat (h2.symm ▸ Nat.lt_trans
    (Nat.add_lt_add (Nat.add_lt_add_right cref.isLt 3) j.isLt) (by decide)), h2]
private theorem bv64_shl1_add1_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32 + 1#64).toNat = 2 * x.toNat + 1 := by
  rw [show BitVec.signExtend 64 1#32 = 1#64 by decide, BitVec.toNat_add]
  have hsh : (BitVec.setWidth 64 x <<< 1#64).toNat = 2 * x.toNat := by
    change (BitVec.setWidth 64 x <<< (1 : Nat)).toNat = 2 * x.toNat
    rw [BitVec.toNat_shiftLeft, Common.bv32_setWidth64_toNat, Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mul_comm, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt (by decide))
        (by decide))]
  rw [hsh, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt
    (Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left x.isLt (by decide)) 1)
      (by decide))]
private theorem ca_fill_bnds {h : FullHdr} {wslen : Nat} (hb : FactorHdrBounds h)
    (hws : wslen = 2 * h.max_vars.toNat) :
    wslen % 2 = 0 ∧ h.cur_vars.toNat ≤ wslen / 2 ∧ h.cur_vars.toNat + 4 < 2 ^ 64 := by
  have hcv := hb.toDenseHdrBounds.cur_vars_le
  have hcv29 := Nat.lt_of_le_of_lt hcv hb.toDenseHdrBounds.max_vars_lt
  exact ⟨hws ▸ Nat.mul_mod_right 2 _, by rw [hws, Nat.mul_div_right _ (by decide)]; exact hcv,
    Nat.lt_trans (Nat.add_lt_add_right hcv29 4) (by decide)⟩
section SepKit
variable {H A1 A2 A3 A4 A5 A6 A7 A8 A9 Rest A B C D E RR R : Mem 64 → Prop}
private theorem ca_sw : ((A ⋆ B) ⋆ C) = ((A ⋆ C) ⋆ B) := by
  rw [sep_assoc, sep_comm B C, ← sep_assoc]
private theorem ca_sep9_eq :
    (H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ emp))))))))) ⋆ RR) =
    (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ RR) := by
  rw [sep_emp, ← sep_assoc H A1, ← sep_assoc (H ⋆ A1) A2, ← sep_assoc (H ⋆ A1 ⋆ A2) A3,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3) A4, ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4) A5,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) A6, ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6) A7,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7) A8]
private theorem ca_s2 : (A ⋆ B ⋆ C) = (B ⋆ A ⋆ C) := by rw [sep_comm A B]
private theorem ca_s3_1 : (A ⋆ B ⋆ C ⋆ D) = (A ⋆ (B ⋆ (C ⋆ D))) := by
  rw [sep_assoc (A ⋆ B), sep_assoc A B]
private theorem ca_s3_2 : (A ⋆ B ⋆ C ⋆ D) = (B ⋆ (A ⋆ (C ⋆ D))) := by rw [sep_comm A B, ca_s3_1]
private theorem ca_s3_3 : (A ⋆ B ⋆ C ⋆ D) = (C ⋆ (A ⋆ B ⋆ D)) := by
  rw [sep_comm (A ⋆ B) C, sep_assoc C]
private theorem ca_s3_d2 : (A ⋆ B ⋆ C ⋆ D) = (A ⋆ C ⋆ (B ⋆ D)) := by
  rw [ca_sw (A := A) (B := B) (C := C), sep_assoc (A ⋆ C) B D]
private theorem ca_s3_rot : (A ⋆ B ⋆ C ⋆ D) = (B ⋆ C ⋆ (A ⋆ D)) := by
  rw [sep_comm A B, sep_assoc B A C, sep_comm A C, ← sep_assoc B C A, sep_assoc (B ⋆ C) A D]
private theorem ca_s4_1 : (A ⋆ B ⋆ C ⋆ D ⋆ E) = (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) := by
  rw [sep_assoc (A ⋆ B ⋆ C), sep_assoc (A ⋆ B), sep_assoc A]
private theorem ca_s4_2 : (A ⋆ B ⋆ C ⋆ D ⋆ E) = (B ⋆ (A ⋆ (C ⋆ (D ⋆ E)))) := by
  rw [sep_comm A B, ca_s4_1]
private theorem ca_s4_rot : (A ⋆ B ⋆ C ⋆ D ⋆ E) = (C ⋆ D ⋆ (A ⋆ B ⋆ E)) := by
  rw [sep_comm (A ⋆ B) C, sep_assoc C (A ⋆ B) D, sep_comm (A ⋆ B) D, ← sep_assoc C D (A ⋆ B),
    sep_assoc (C ⋆ D) (A ⋆ B) E]
private theorem ca_s4_d2 : (A ⋆ B ⋆ C ⋆ D ⋆ E) = (A ⋆ C ⋆ D ⋆ (B ⋆ E)) := by
  rw [ca_sw (A := A) (B := B) (C := C), ca_sw (A := A ⋆ C) (B := B) (C := D),
    sep_assoc (A ⋆ C ⋆ D) B E]
private theorem ca_cm_lwp_eq : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R)) =
    (H ⋆ A2 ⋆ A3 ⋆ (A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ Rest ⋆ R)) := by
  rw [ca_sw (A := H) (B := A1) (C := A2), ca_sw (A := H ⋆ A2) (B := A1) (C := A3),
    ← sep_assoc (H ⋆ A2 ⋆ A3 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9) Rest R]
  repeat rw [sep_assoc (H ⋆ A2 ⋆ A3)]
private theorem ca_cm_ltc_eq : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R)) =
    (A3 ⋆ A5 ⋆ (H ⋆ A1 ⋆ A2 ⋆ A4 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ Rest ⋆ R)) := by
  rw [ca_sw (A := H ⋆ A1 ⋆ A2) (B := A3) (C := A4), sep_comm (H ⋆ A1 ⋆ A2 ⋆ A4) A3,
    sep_assoc A3 _ A5, sep_comm _ A5, ← sep_assoc A3 A5,
    ← sep_assoc (A3 ⋆ A5 ⋆ (H ⋆ A1 ⋆ A2 ⋆ A4) ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9) Rest R]
  repeat rw [sep_assoc (A3 ⋆ A5)]
private theorem ca_cm_sb_eq : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R)) =
    (A9 ⋆ (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ Rest ⋆ R)) := by
  rw [sep_comm (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8) A9, sep_assoc A9,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8) Rest]
private theorem ca_cm_wsort_eq : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R)) =
    (A6 ⋆ (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ Rest ⋆ R)) := by
  rw [sep_comm (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) A6,
    ← sep_assoc (A6 ⋆ (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) ⋆ A7 ⋆ A8 ⋆ A9) Rest R]
  repeat rw [sep_assoc A6]
private theorem ca_cm_hdr_eq : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R)) =
    (H ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R))) := by repeat rw [sep_assoc H]
private theorem ca_cm_hdr_repr_eq : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R)) =
    (H ⋆ A8 ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A9 ⋆ (Rest ⋆ R))) := by
  rw [ca_cm_hdr_eq, sep_comm (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7) A8, sep_assoc A8, sep_assoc A8,
    ← sep_assoc H A8]
private theorem ca_cm_ar_eq : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R)) =
    (A3 ⋆ (H ⋆ A1 ⋆ A2 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R))) := by
  rw [sep_comm (H ⋆ A1 ⋆ A2) A3]; repeat rw [sep_assoc A3]
end SepKit
section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
private theorem ca_hdr_sp {h : FullHdr} {hp v : Val i64} {off : Nat} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt) :
    bytes hp h.toBytes = (cell64 (hp + BitVec.ofNat 64 off) v ⋆
      (bytes hp (h.toBytes.take off) ⋆ bytes (hp + BitVec.ofNat 64 (off + 8))
        (h.toBytes.drop (off + 8)))) := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rwa [hs] at hsp
private theorem ca_ld_hdr {h : FullHdr} {hp : Val i64} {off : Nat} {v : BitVec 64}
    {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt)
    (hm : ∃ R, (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (cwFld hp (BitVec.ofNat 64 off) k) m :=
  Exists.elim hm fun R hmR => head_wp_add (va := hp) (vb := BitVec.ofNat 64 off) rfl rfl (by
    have hm1 : (bytes hp h.toBytes ⋆ R) m := hmR
    rw [ca_hdr_sp hoff hs, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)
private theorem ca_st_hdr {h h' : FullHdr} {hp v0 : Val i64} {v : Arg Val i64} {off : Nat}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (cwSetFld hp (BitVec.ofNat 64 off) v k) m :=
  head_wp_add (va := hp) (vb := BitVec.ofNat 64 off) rfl rfl (by
    have hbl := FullHdr.toBytes_length h; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [ca_hdr_sp hoff hs, sep_assoc] at hm1
    refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_; change (bytes hp h'.toBytes ⋆ R) m'
    rw [← hu, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8
      (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide)), sep_assoc]; exact hm')
private theorem ca_idx32 {ptr idx : Val i64} {xs : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont rs} (hlt : idx.toNat < xs.length)
    (hm : ∃ R, (array (t := i32) ptr xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (cwIdx32 ptr idx k) m :=
  Exists.elim hm fun _ hmR => head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := ptr) rfl rfl <|
    wp_load_array (t := i32) (by decide) (ca_addr_u64 ptr idx) hlt hmR hk
private theorem ca_zidx32 {ptr : Val i64} {idx : Val i32} {xs : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont rs} (hlt : idx.toNat < xs.length)
    (hm : ∃ R, (array (t := i32) ptr xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (cwZIdx32 ptr idx k) m :=
  Exists.elim hm fun _ hmR => head_wp_zext (va := idx) rfl (by decide) <|
    head_wp_mul (vb := 4#64) rfl rfl <| head_wp_add (va := ptr) rfl rfl <|
    wp_load_array (t := i32) (by decide) (ca_addr_u32 ptr idx) hlt hmR hk
private theorem ca_zidx32_st {ptr : Val i64} {idx : Val i32} {v : Arg Val i32}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hlt : idx.toNat < xs.length) (hm : (array (t := i32) ptr xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) ptr (xs.set idx.toNat v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (cwZIdx32Ptr ptr idx fun p => .store v (.var p) k) m :=
  head_wp_zext (va := idx) rfl (by decide) <| head_wp_mul (vb := 4#64) rfl rfl <|
    head_wp_add (va := ptr) rfl rfl <|
    wp_store_array (t := i32) (by decide) (ca_addr_u32 ptr idx) hlt hm hk
private theorem ca_cmp_eq_jnz {n : Nat} {a b : BitVec n} {tbr fbr : Expr Val Cont rs}
    (ht : a = b → wp Γ Q X tbr m) (hf : a ≠ b → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.cmp .eq (.bits n)) (.var a) (.imm b) fun c => .jnz (.var c) tbr fbr) m :=
  head_wp_cmp_eq (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl (fun h => ht (eq_of_beq h))
    (fun h => hf fun heq => Bool.false_ne_true (h.symm.trans (beq_iff_eq.mpr heq)))
private theorem ca_cmp_ne_jnz {n : Nat} {a : BitVec n} {b : Arg Val (.bits n)} {vb : BitVec n}
    {tbr fbr : Expr Val Cont rs} (hb : b.val = vb)
    (ht : a ≠ vb → wp Γ Q X tbr m) (hf : a = vb → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.cmp .ne (.bits n)) (.var a) b fun c => .jnz (.var c) tbr fbr) m :=
  head_wp_cmp_ne (va := a) rfl hb <| head_wp_jnz rfl (fun h => ht (bne_iff_ne.mp h))
    (fun h => hf (Classical.byContradiction fun hne =>
      Bool.false_ne_true (h.symm.trans (bne_iff_ne.mpr hne))))
private theorem ca_cmp_ult64_jnz {a b : BitVec 64} {tbr fbr : Expr Val Cont rs}
    (ht : a.toNat < b.toNat → wp Γ Q X tbr m) (hf : ¬a.toNat < b.toNat → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.cmp .ult i64) (.var a) (.var b) fun c => .jnz (.var c) tbr fbr) m :=
  head_wp_cmp_ult (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (of_decide_eq_false h))
private theorem ca_cmp_ugt_jnz {n : Nat} {a b : BitVec n} {tbr fbr : Expr Val Cont rs}
    (ht : b.toNat < a.toNat → wp Γ Q X tbr m) (hf : ¬b.toNat < a.toNat → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.cmp .ugt (.bits n)) (.var a) (.imm b) fun c => .jnz (.var c) tbr fbr) m :=
  head_wp_cmp_ugt (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (of_decide_eq_false h))
private theorem ca_ld_ar_cr3_j {ar_p : Val i64} {cref j : Val i32} {ar : List (BitVec 32)}
    {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hlt : cref.toNat + 3 + j.toNat < ar.length) (hm : (array (t := i32) ar_p ar ⋆ R) m)
    (hk : wp Γ Q X (k (ar[cref.toNat + 3 + j.toNat]'hlt)) m) :
    wp Γ Q X (cwU (.zext 32 64) (.var cref) fun ze => cwB (.add i64) (.var ze) (.imm 3#64)
      fun ze3 => cwU (.zext 32 64) (.var j) fun zj => cwB (.add i64) (.var ze3) (.var zj)
      fun ai => cwIdx32 ar_p ai k) m :=
  head_wp_zext (va := cref) rfl (by decide) <| head_wp_add (vb := 3#64) rfl rfl <|
    head_wp_zext (va := j) rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_mul (vb := 4#64) rfl rfl <| head_wp_add (va := ar_p) rfl rfl <|
    wp_load_array (t := i32) (by decide)
      (by dsimp only [Arg.val]; rw [ca_addr_u64, ca_ar_off3]) hlt hm hk
private theorem ca_ld_csz {ar_p : Val i64} {e : Val i32} {ar : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont rs} (he3 : e.toNat + 3 ≤ ar.length)
    (hm : ∃ R, (array (t := i32) ar_p ar ⋆ R) m)
    (hk : wp Γ Q X (k (ar[e.toNat + 2]'(ca_add2_lt he3))) m) :
    wp Γ Q X (cwU (.zext 32 64) (.var e) fun zl => cwB (.add i64) (.var zl) (.imm 2#64) fun csi =>
      cwIdx32 ar_p csi k) m := by
  have he2 : (BitVec.setWidth 64 e + 2#64).toNat < ar.length := ca_ar_off2 e ▸ ca_add2_lt he3
  refine head_wp_zext (va := e) rfl (by decide) <|
    head_wp_add (va := BitVec.setWidth 64 e) (vb := 2#64) rfl rfl <| ca_idx32 he2 hm ?_
  have h : ar[(BitVec.setWidth 64 e + 2#64).toNat]'he2 = ar[e.toNat + 2]'(ca_add2_lt he3) := by
    congr 1; exact ca_ar_off2 e
  rwa [h]
private theorem ca_ro_zidx {sb_p : Val i64} {ro : Val i32} {q : Nat} {sb : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont rs} (hqmn : (BitVec.ofNat 32 q).toNat = q)
    (hsb : sb.length < 2 ^ 32) (hrq : ro.toNat + q < sb.length)
    (hm : ∃ R, (array (t := i32) sb_p sb ⋆ R) m) (hk : wp Γ Q X (k (sb[ro.toNat + q]'hrq)) m) :
    wp Γ Q X (cwB (.add i32) (.var ro) (.var (BitVec.ofNat 32 q)) fun si =>
      cwZIdx32 sb_p si k) m := by
  have hidx_eq : (ro + BitVec.ofNat 32 q).toNat = ro.toNat + q := by
    rw [BitVec.toNat_add, hqmn, Nat.mod_eq_of_lt (Nat.lt_trans hrq hsb)]
  refine head_wp_add (va := ro) (vb := BitVec.ofNat 32 q) rfl rfl <|
    ca_zidx32 (hidx_eq.symm ▸ hrq) hm ?_
  have h : sb[(ro + BitVec.ofNat 32 q).toNat]'(hidx_eq.symm ▸ hrq) = sb[ro.toNat + q]'hrq := by
    congr 1
  rwa [h]
end HeadKit

/-! ## 1. Pure BVA Extension, Quotient, and `TmpCopyInv` / `ArenaCopyInv` Helpers -/

public theorem list_nodup_lt_length_le : ∀ (n : Nat) (xs : List Nat),
    xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n
  | 0, xs, _, hlt => by
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ => exact absurd (hlt x (.head _)) (Nat.not_lt_zero _)
  | n + 1, xs, hnd, hlt => by
    by_cases hmem : n ∈ xs
    · have ih := list_nodup_lt_length_le n (xs.erase n) (hnd.erase n) fun x hx =>
        ca_lt_succ_ne (hlt x (List.mem_of_mem_erase hx)) fun heq => hnd.not_mem_erase (heq ▸ hx)
      rw [List.length_erase_of_mem hmem] at ih
      exact Nat.sub_add_cancel (List.length_pos_of_mem hmem) ▸ Nat.add_le_add_right ih 1
    · exact Nat.le_trans (list_nodup_lt_length_le n xs hnd fun x hx =>
        ca_lt_succ_ne (hlt x hx) fun heq => hmem (heq ▸ hx)) (Nat.le_succ n)
public theorem commit_bvaExtend_ok {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals} {bk bump : Nat}
    (hw : FactorWitnessInv F0 F_cur h0 vs0)
    (hm : FactorBvaMatrixInv F_cur h0 vs0 (bk + 1) bump) :
    let fv := h0.cur_vars.toNat
    let fvLit := 2 * fv + 1
    let F_cur' := bvaExtendFormula F_cur fvLit (bvaFactors vs0.scratch_buf bk) (bvaQuotients hm)
    Ref.ExtUnsatSound F0 (fv + 1) F_cur' ∧
      (Ref.cnfOfClauses F_cur').Entails (Ref.cnfOfClauses F_cur) ∧
      (∀ t, t ≤ bk →
        (Ref.cnfOfClauses F_cur').EntailsClause
          (Ref.cnfClause [2 * fv, (vs0.scratch_buf[t]?.getD 0#32).toNat])) ∧
      (∀ (m : Nat)
        (hm_lt : m <
          (vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + bk]?.getD 0#32).toNat),
        (Ref.cnfOfClauses F_cur').EntailsClause
          (Ref.cnfClause (fvLit :: (bvaQuotients hm)[m]'(by
            rw [bvaQuotients_length]; exact hm_lt)))) := by
  intro fv fvLit F_cur'
  have hdiv : fvLit / 2 = fv := by rw [Nat.mul_add_div (by decide : 0 < 2)]; rfl
  have hfac_lt : ∀ f ∈ bvaFactors vs0.scratch_buf bk, f < 2 * fv := fun f hf => by
    rcases bvaFactors_mem_iff.mp hf with ⟨q, hq, rfl⟩
    exact (hm.2.2.2.2.2 q (Nat.lt_succ_of_le hq)).1
  have hq_lt : ∀ res ∈ bvaQuotients hm, ∀ x ∈ res, x < 2 * fv := fun res hres x hx => by
    rcases List.mem_iff_getElem.mp hres with ⟨m, hm_lt, rfl⟩
    rw [bvaQuotients_length hm] at hm_lt; exact (bvaQuotients_spec hm hm_lt).1 x hx
  refine ⟨extUnsatSound_bvaExtend hw.ext_sound hdiv hfac_lt hq_lt
    (fun f hf res hres => bvaQuotients_mem_entails hm hres hf),
    bvaExtendFormula_entails F_cur fvLit _ _, fun t ht => ?_, fun m hm_lt =>
    bvaExtendFormula_entails_quot F_cur fvLit _ _ (bvaQuotients_getElem_mem hm hm_lt)⟩
  have h := bvaExtendFormula_entails_bin F_cur fvLit (bvaFactors vs0.scratch_buf bk)
    (bvaQuotients hm) (bvaFactors_mem_iff.mpr ⟨t, ht, rfl⟩)
  rwa [Common.nat_two_mul_add_one_xor_one fv] at h
public theorem commit_bvaExtend_bin_quot {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals} {bk bump m : Nat}
    (hm : FactorBvaMatrixInv F_cur h0 vs0 (bk + 1) bump)
    (hm_lt : m <
      (vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + bk]?.getD 0#32).toNat)
    (hbin :
      (vs0.scratch_buf[
        (vs0.scratch_buf[factorStepsCap h0.scratch_cap.toNat + bk]?.getD 0#32).toNat + m
      ]?.getD 0#32) &&& 0x80000000#32 ≠ 0#32) :
    let fv := h0.cur_vars.toNat
    let fvLit := 2 * fv + 1
    let F_cur' := bvaExtendFormula F_cur fvLit (bvaFactors vs0.scratch_buf bk) (bvaQuotients hm)
    let ro := (vs0.scratch_buf[factorStepsCap h0.scratch_cap.toNat + bk]?.getD 0#32).toNat
    let e := vs0.scratch_buf[ro + m]?.getD 0#32
    (e &&& 0x7FFFFFFF#32).toNat < 2 * fv ∧
      (Ref.cnfOfClauses F_cur').EntailsClause
        (Ref.cnfClause [fvLit, (e &&& 0x7FFFFFFF#32).toNat]) := by
  intro fv fvLit F_cur' ro e
  have hrow := (bvaQuotients_spec hm hm_lt).2.2.1
  dsimp only [FactorRowEntryOk] at hrow; rw [ite_eq_left hbin] at hrow
  exact ⟨hrow.1, bvaExtendFormula_entails_quot F_cur fvLit _ _
    (hrow.2.1 ▸ bvaQuotients_getElem_mem hm hm_lt)⟩

/-! ## 2. `CommitMem` Carved Active-Array Layout & Bridging -/

@[expose] public def commitActiveArrs : List ArrayFieldTag :=
  [.values, .watch_vec, .arena, .watch_stk, .tmp_lits, .wsort, .flags, .repr, .scratch_buf]
@[expose] public def commitRestArrs : List ArrayFieldTag :=
  factorCommitArrs.filter (fun x => decide (¬x ∈ commitActiveArrs))
public noncomputable abbrev CommitMem (hp : BitVec 64) (h h_arr : FullHdr) (vs_rest vs : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h_arr.values vs.values ⋆
    array (t := i32) h_arr.watch_vec vs.watch_vec ⋆ array (t := i32) h_arr.arena vs.arena ⋆
    array (t := i32) h_arr.watch_stk vs.watch_stk ⋆ array (t := i32) h_arr.tmp_lits vs.tmp_lits ⋆
    array (t := i32) h_arr.wsort vs.wsort ⋆ array (t := i32) h_arr.flags vs.flags ⋆
    array (t := i32) h_arr.repr vs.repr ⋆ array (t := i32) h_arr.scratch_buf vs.scratch_buf ⋆
    (ArrSet h_arr commitRestArrs vs_rest ⋆ R)
private theorem ca_cm_hdr {hp : BitVec 64} {h h0 : FullHdr} {vsr vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : CommitMem hp h h0 vsr vs R m) : ∃ R', (Eq (h.At hp) ⋆ R') m :=
  ⟨_, by dsimp only [CommitMem] at hm; exact ca_cm_hdr_eq ▸ hm⟩
private theorem ca_cm_sb {hp : BitVec 64} {h h0 : FullHdr} {vsr vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : CommitMem hp h h0 vsr vs R m) :
    ∃ R', (array (t := i32) h0.scratch_buf vs.scratch_buf ⋆ R') m :=
  ⟨_, by dsimp only [CommitMem] at hm; exact ca_cm_sb_eq ▸ hm⟩
private theorem ca_cm_ar {hp : BitVec 64} {h h0 : FullHdr} {vsr vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : CommitMem hp h h0 vsr vs R m) :
    ∃ R', (array (t := i32) h0.arena vs.arena ⋆ R') m :=
  ⟨_, by dsimp only [CommitMem] at hm; exact ca_cm_ar_eq ▸ hm⟩
public theorem commitMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorCommitArrs vs ⋆ R) m) :
    CommitMem hp h h vs vs R m := by
  have hc := arrSet_carve_sep (sub := commitActiveArrs) (parent := factorCommitArrs)
    (by decide) (by decide) (by decide) hm
  dsimp only [commitActiveArrs, ArrSet, ArrSet.sepL, List.map, arrAtom] at hc
  dsimp only [CommitMem]; exact ca_sep9_eq ▸ hc
public theorem commitMem_to_arrSet {hp : BitVec 64} {h h0 : FullHdr} {vs_rest vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h)
    (hrest : ∀ a ∈ factorCommitArrs, ¬a ∈ commitActiveArrs → vs.get a = vs_rest.get a)
    (hm : CommitMem hp h h0 vs_rest vs R m) :
    (Eq (h.At hp) ⋆ ArrSet h factorCommitArrs vs ⋆ R) m := by
  have hm' :
      (Eq (h.At hp) ⋆ ArrSet h commitActiveArrs vs ⋆
        (ArrSet h0 commitRestArrs vs_rest ⋆ R)) m := by
    rw [ArrSet.congr_hdr hcfg.symm]
    dsimp only [commitActiveArrs, ArrSet, ArrSet.sepL, List.map, arrAtom]
    dsimp only [CommitMem] at hm; exact ca_sep9_eq.symm ▸ hm
  exact arrSet_uncarve_sep (sub := commitActiveArrs)
    (by decide) (by decide) (by decide) hcfg hrest hm'

/-! ## 3. Phase 1 Loop Helpers (Pass 1A, Pass 1B, Pass 2A, Pass 2B, Watch Reserve) -/

@[expose] public noncomputable def caIncWsort {rs : List Ty} (wsort_p : Val i64) (l : Val i32)
    (k : Expr Val Cont rs) : Expr Val Cont rs :=
  cwZIdx32Ptr wsort_p l fun p1 => cwZIdx32 wsort_p l fun v =>
  cwB (.add i32) (.var v) (.imm 1#32) fun v1 => .store (.var v1) (.var p1) k
@[expose] public noncomputable def caPass1BInner {rs : List Ty} (ar_p wsort_p : Val i64)
    (e flit csz : Val i32) (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[i32]]) (fun Js => .cons (fun p =>
    cwB (.cmp .ult i32) (.var p.1) (.var csz) fun c => .jnz (.var c)
      (cwU (.zext 32 64) (.var e) fun ze => cwB (.add i64) (.var ze) (.imm 3#64) fun ze3 =>
       cwU (.zext 32 64) (.var p.1) fun zp => cwB (.add i64) (.var ze3) (.var zp) fun ai =>
       cwIdx32 ar_p ai fun ld => .group (sig := [[]]) (fun _Js2 => .cons (fun _ =>
         cwB (.add i32) (.var p.1) (.imm 1#32) fun p1 => .jump Js.1 (.var p1, ())) .nil)
         (fun Js2 => cwB (.cmp .ne i32) (.var ld) (.var flit) fun cne => .jnz (.var cne)
           (caIncWsort wsort_p ld (.jump Js2.1 ())) (.jump Js2.1 ())))
      cont) .nil) fun Js => .jump Js.1 (.imm 0#32, ())
@[expose] public noncomputable def caWatAdd {rs : List Ty} (wsort_p wv_p : Val i64)
    (l cnt : Val i32) (wat : Val i64) (jOut : Cont [i64]) : Expr Val Cont rs :=
  cwB (.cmp .ugt i32) (.var cnt) (.imm 0#32) fun c => .jnz (.var c)
    (cwU (.zext 32 64) (.var l) fun zl => cwU (.sext 32 64) (.imm 1#32) fun s1 =>
     cwB (.shl i64) (.var zl) (.var s1) fun sh1 => cwB (.add i64) (.var sh1) (.imm 1#64) fun wi =>
     cwIdx32 wv_p wi fun wv => cwU (.zext 32 64) (.var wv) fun zw =>
     cwU (.zext 32 64) (.var cnt) fun zc => cwB (.add i64) (.var zw) (.var zc) fun sm =>
     cwU (.sext 32 64) (.imm 2#32) fun s2 => cwB (.shl i64) (.var sm) (.var s2) fun sh2 =>
     cwB (.add i64) (.var wat) (.var sh2) fun w1 => cwB (.add i64) (.var w1) (.imm 2#64) fun wn =>
     cwZIdx32Ptr wsort_p l fun wp1 => .store (.imm (t := i32) 0#32) (.var wp1)
       (.jump jOut (.var wn, ())))
    (.jump jOut (.var wat, ()))
@[expose] public noncomputable def caPass2BInner {rs : List Ty} (ar_p wsort_p wv_p : Val i64)
    (e flit csz : Val i32) (wat0 : Val i64) (cont : Val i64 → Expr Val Cont rs) :
    Expr Val Cont rs :=
  .group (sig := [[i64, i32]]) (fun Js => .cons (fun p =>
    cwB (.cmp .ult i32) (.var p.2.1) (.var csz) fun c => .jnz (.var c)
      (cwU (.zext 32 64) (.var e) fun ze => cwB (.add i64) (.var ze) (.imm 3#64) fun ze3 =>
       cwU (.zext 32 64) (.var p.2.1) fun zp => cwB (.add i64) (.var ze3) (.var zp) fun ai =>
       cwIdx32 ar_p ai fun lit => .group (sig := [[i64]]) (fun _Js2 => .cons (fun p8 =>
         cwB (.add i32) (.var p.2.1) (.imm 1#32) fun p9 =>
         .jump Js.1 (.var p8.1, .var p9, ())) .nil)
         (fun Js2 => cwB (.cmp .ne i32) (.var lit) (.var flit) fun cne => .jnz (.var cne)
           (cwZIdx32 wsort_p lit fun ld2 => .group (sig := [[i64]]) (fun _Js3 => .cons
             (fun p14 => .jump Js2.1 (.var p14.1, ())) .nil)
             (fun Js3 => caWatAdd wsort_p wv_p lit ld2 p.1 Js3.1))
           (.jump Js2.1 (.var p.1, ()))))
      (cont p.1)) .nil) fun Js => .jump Js.1 (.var wat0, .imm 0#32, ())
private theorem ca_inc_wsort_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {wsort_p : Val i64} {l : Val i32} {wsort : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hl : l.toNat < wsort.length)
    (hm : (array (t := i32) wsort_p wsort ⋆ R) m)
    (hk : ∀ wsort' m', wsort'.length = wsort.length →
      (array (t := i32) wsort_p wsort' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (caIncWsort wsort_p l k) m :=
  head_wp_zext (va := l) rfl (by decide) <| head_wp_mul (vb := 4#64) rfl rfl <|
    head_wp_add (va := wsort_p) rfl rfl <| ca_zidx32 hl ⟨_, hm⟩ <|
    head_wp_add (vb := 1#32) rfl rfl <|
    wp_store_array (t := i32) (by decide) (ca_addr_u32 wsort_p l) hl hm fun m' hm' =>
      hk _ m' (List.length_set ..) hm'
public theorem commitPass1A {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (sb_p wsort_p : Val i64) (mn32 : Val i32)
    (sb wsort : List (BitVec 32)) (R : Mem 64 → Prop) (cont : Expr Val Cont rs)
    (hm : (array (t := i32) sb_p sb ⋆ array (t := i32) wsort_p wsort ⋆ R) m)
    (hmn : mn32.toNat ≤ sb.length)
    (hlt : ∀ i < mn32.toNat, (sb[i]?.getD 0#32).toNat < wsort.length)
    (hcont : ∀ (wsort' : List (BitVec 32)) (m' : Mem 64),
      wsort'.length = wsort.length →
      (array (t := i32) sb_p sb ⋆ array (t := i32) wsort_p wsort' ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X
      (.group (sig := [[i32]])
        (fun Js => .cons (fun p =>
          cwB (.cmp .ult i32) (.var p.1) (.var mn32) fun c => .jnz (.var c)
            (cwZIdx32 sb_p p.1 fun ld => caIncWsort wsort_p ld
              (cwB (.add i32) (.var p.1) (.imm 1#32) fun p12 => .jump Js.1 (.var p12, ())))
            cont) .nil) (fun Js => .jump Js.1 (.imm 0#32, ()))) m := by
  refine wp_while_state1 (t := i32) (fun st : Nat × List (BitVec 32) => BitVec.ofNat 32 st.1)
    (fun st => mn32.toNat - st.1) (fun st m1 => st.1 ≤ mn32.toNat ∧ st.2.length = wsort.length ∧
      (array (t := i32) sb_p sb ⋆ array (t := i32) wsort_p st.2 ⋆ R) m1)
    (fun _ hJ => head_wp_jump rfl rfl (hJ (0, wsort) m ⟨Nat.zero_le _, rfl, hm⟩)) ?_
  intro J ⟨i, wsort1⟩ m1 ⟨hi_le, hlen1, hm1⟩ ih
  rw [Blocks.get_here]; dsimp only at hi_le hlen1 hm1 ⊢
  have himn := Common.bv32_ofNat_toNat (Nat.lt_of_le_of_lt hi_le mn32.isLt)
  refine wp_ult32_jnz _ _ _ _ (fun hi_lt => ?_) (fun _ => hcont wsort1 m1 hlen1 hm1)
  rw [himn] at hi_lt; have hi_sb := Nat.lt_of_lt_of_le hi_lt hmn
  have hlit_lt : (sb[(BitVec.ofNat 32 i).toNat]'(himn.symm ▸ hi_sb)).toNat < wsort1.length := by
    simpa only [himn] using hlen1 ▸ ca_getD_lt hi_sb (hlt i hi_lt)
  refine ca_zidx32 (himn.symm ▸ hi_sb) ⟨_, sep_assoc _ _ R ▸ hm1⟩ <|
    ca_inc_wsort_step hlit_lt (sep_assoc _ _ R ▸ ca_s2 ▸ hm1) fun wsort2 m2 hlen2 hm2 =>
    wp_add32_jump _ _ _ _ (by
      dsimp only [vals]; rw [ca_bv32_succ (Nat.lt_of_le_of_lt hi_lt mn32.isLt) himn]
      exact ih (i + 1, wsort2) m2 (ca_sub_lt hi_lt)
        ⟨hi_lt, hlen2.trans hlen1, ca_s2 ▸ (sep_assoc _ _ R).symm ▸ hm2⟩)
private theorem commitPass1BInner {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (ar_p wsort_p : Val i64) (e flit csz : Val i32)
    (ar wsort : List (BitVec 32)) (R : Mem 64 → Prop) (cont : Expr Val Cont rs)
    (hm : (array (t := i32) ar_p ar ⋆ array (t := i32) wsort_p wsort ⋆ R) m)
    (har : e.toNat + 3 + csz.toNat ≤ ar.length)
    (hlt : ∀ k < csz.toNat, (ar[e.toNat + 3 + k]?.getD 0#32).toNat < wsort.length)
    (hcont : ∀ (wsort' : List (BitVec 32)) (m' : Mem 64),
      wsort'.length = wsort.length →
      (array (t := i32) ar_p ar ⋆ array (t := i32) wsort_p wsort' ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (caPass1BInner ar_p wsort_p e flit csz cont) m := by
  unfold caPass1BInner
  refine wp_while_state1 (t := i32) (fun st : Nat × List (BitVec 32) => BitVec.ofNat 32 st.1)
    (fun st => csz.toNat - st.1) (fun st m1 => st.1 ≤ csz.toNat ∧ st.2.length = wsort.length ∧
      (array (t := i32) ar_p ar ⋆ array (t := i32) wsort_p st.2 ⋆ R) m1)
    (fun _ hJ => head_wp_jump rfl rfl (hJ (0, wsort) m ⟨Nat.zero_le _, rfl, hm⟩)) ?_
  intro J ⟨k, wsort1⟩ m1 ⟨hk_le, hlen1, hm1⟩ ih
  rw [Blocks.get_here]; dsimp only at hk_le hlen1 hm1 ⊢
  have hkmn := Common.bv32_ofNat_toNat (Nat.lt_of_le_of_lt hk_le csz.isLt)
  refine wp_ult32_jnz _ _ _ _ (fun hk_lt => ?_) (fun _ => hcont wsort1 m1 hlen1 hm1)
  rw [hkmn] at hk_lt; have hka := ca_add_lt hk_lt har
  have hka' : e.toNat + 3 + (BitVec.ofNat 32 k).toNat < ar.length := hkmn.symm ▸ hka
  have hlit_lt : (ar[e.toNat + 3 + (BitVec.ofNat 32 k).toNat]'hka').toNat < wsort1.length := by
    simpa only [hkmn] using hlen1 ▸ ca_getD_lt hka (hlt k hk_lt)
  refine ca_ld_ar_cr3_j hka' (sep_assoc _ _ R ▸ hm1) <|
    wp_join_state0 (α := List (BitVec 32)) (fun wsort2 m2 => wsort2.length = wsort.length ∧
      (array (t := i32) ar_p ar ⋆ array (t := i32) wsort_p wsort2 ⋆ R) m2)
      (fun _ wsort2 m2 h2 => by
        rw [Blocks.get_here]; refine wp_add32_jump _ _ _ _ ?_; dsimp only [vals]
        rw [ca_bv32_succ (Nat.lt_of_le_of_lt hk_lt csz.isLt) hkmn]
        exact ih (k + 1, wsort2) m2 (ca_sub_lt hk_lt) ⟨hk_lt, h2.1, h2.2⟩) fun _ hJ2 =>
    ca_cmp_ne_jnz (n := 32) (vb := flit) rfl (fun _ =>
      ca_inc_wsort_step hlit_lt (sep_assoc _ _ R ▸ ca_s2 ▸ hm1) fun wsort2 m2 hlen2 hm2 =>
        head_wp_jump rfl rfl (hJ2 wsort2 m2 ⟨hlen2.trans hlen1,
          ca_s2 ▸ (sep_assoc _ _ R).symm ▸ hm2⟩))
      (fun _ => head_wp_jump rfl rfl (hJ2 wsort1 m1 ⟨hlen1, hm1⟩))
public theorem commitPass1B {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (best_k ro_best qn_best : Val i32) (ar_p sb_p wsort_p : Val i64)
    (ar sb wsort : List (BitVec 32)) (R : Mem 64 → Prop)
    (cont : Tup Val [i64, i32] → Expr Val Cont rs)
    (hm : (array (t := i32) ar_p ar ⋆ array (t := i32) sb_p sb ⋆
      array (t := i32) wsort_p wsort ⋆ R) m)
    (hbk : best_k.toNat < sb.length) (hsb : sb.length < 2 ^ 32)
    (hro : ro_best.toNat + qn_best.toNat ≤ sb.length)
    (hlt_bin : ∀ q < qn_best.toNat,
      let e := sb[ro_best.toNat + q]?.getD 0#32
      e &&& 0x80000000#32 ≠ 0#32 → (e &&& 0x7FFFFFFF#32).toNat < wsort.length)
    (h_large : ∀ q < qn_best.toNat,
      let e := sb[ro_best.toNat + q]?.getD 0#32
      e &&& 0x80000000#32 = 0#32 → e.toNat + 3 ≤ ar.length ∧
        let csz := (ar[e.toNat + 2]?.getD 0#32).toNat
        e.toNat + 3 + csz ≤ ar.length ∧
        ∀ k < csz, (ar[e.toNat + 3 + k]?.getD 0#32).toNat < wsort.length)
    (hcont : ∀ (aw : Val i64) (wsort' : List (BitVec 32)) (m' : Mem 64),
      wsort'.length = wsort.length →
      (array (t := i32) ar_p ar ⋆ array (t := i32) sb_p sb ⋆
        array (t := i32) wsort_p wsort' ⋆ R) m' →
      wp Γ Q X (cont (aw, qn_best, ())) m') :
    wp Γ Q X
      (.group (sig := [[i64, i32]]) (fun Js => .cons (fun p =>
        cwB (.cmp .ult i32) (.var p.2.1) (.var qn_best) fun c => .jnz (.var c)
          (cwB (.add i32) (.var ro_best) (.var p.2.1) fun si => cwZIdx32 sb_p si fun ld =>
           .group (sig := [[i64]]) (fun _Js2 => .cons (fun p6 =>
             cwB (.add i32) (.var p.2.1) (.imm 1#32) fun p7 =>
             .jump Js.1 (.var p6.1, .var p7, ())) .nil)
             (fun Js2 => cwB (.and i32) (.var ld) (.imm 0x80000000#32) fun msk =>
              cwB (.cmp .ne i32) (.var msk) (.imm 0#32) fun cbin => .jnz (.var cbin)
                (cwB (.and i32) (.var ld) (.imm 0x7FFFFFFF#32) fun lit =>
                 caIncWsort wsort_p lit (.jump Js2.1 (.var p.1, ())))
                (cwU (.zext 32 64) (.var ld) fun zl =>
                 cwB (.add i64) (.var zl) (.imm 2#64) fun csi =>
                 cwIdx32 ar_p csi fun csz => cwB (.add i64) (.var p.1) (.imm 3#64) fun aw3 =>
                 cwU (.zext 32 64) (.var csz) fun zc =>
                 cwB (.add i64) (.var aw3) (.var zc) fun awn =>
                 cwZIdx32 sb_p best_k fun flit =>
                 caPass1BInner ar_p wsort_p ld flit csz (.jump Js2.1 (.var awn, ())))))
          (cont p)) .nil) (fun Js => .jump Js.1 (.imm 0x10#64, .imm 0#32, ()))) m := by
  refine wp_while_state (ts := [i64, i32])
    (fun st : BitVec 64 × Nat × List (BitVec 32) => (st.1, BitVec.ofNat 32 st.2.1, ()))
    (fun st => qn_best.toNat - st.2.1) (fun st m1 => st.2.1 ≤ qn_best.toNat ∧
      st.2.2.length = wsort.length ∧ (array (t := i32) ar_p ar ⋆ array (t := i32) sb_p sb ⋆
        array (t := i32) wsort_p st.2.2 ⋆ R) m1)
    (fun _ hJ => head_wp_jump rfl rfl (hJ (0x10#64, 0, wsort) m ⟨Nat.zero_le _, rfl, hm⟩)) ?_
  intro J ⟨aw, q, wsort1⟩ m1 ⟨hq_le, hlen1, hm1⟩ ih
  rw [Blocks.get_here]; dsimp only at hq_le hlen1 hm1 ⊢
  have hqmn := Common.bv32_ofNat_toNat (Nat.lt_of_le_of_lt hq_le qn_best.isLt)
  refine wp_ult32_jnz _ _ _ _ (fun hq_lt => ?_) (fun hnl => by
    rw [ca_bv32_eq (x := qn_best) hqmn (ca_eq_le hq_le (hqmn ▸ hnl))]
    exact hcont aw wsort1 m1 hlen1 hm1)
  rw [hqmn] at hq_lt; have hrq := ca_add_lt hq_lt hro
  refine ca_ro_zidx hqmn hsb hrq ⟨_, ca_s3_2 ▸ hm1⟩ <|
    wp_join_state1 (t := i64) (fun st : BitVec 64 × List (BitVec 32) => st.1)
      (fun st m2 => st.2.length = wsort.length ∧ (array (t := i32) ar_p ar ⋆
        array (t := i32) sb_p sb ⋆ array (t := i32) wsort_p st.2 ⋆ R) m2)
      (fun _ st m2 h2 => by
        rw [Blocks.get_here]; dsimp only; refine wp_add32_jump _ _ _ _ ?_; dsimp only [vals]
        rw [ca_bv32_succ (Nat.lt_of_le_of_lt hq_lt qn_best.isLt) hqmn]
        exact ih (st.1, q + 1, st.2) m2 (ca_sub_lt hq_lt) ⟨hq_lt, h2.1, h2.2⟩) fun J2 hJ2 =>
    wp_hi_bit_jnz _ _ _ (fun hbin_ne => by
      have hbn := hlt_bin q hq_lt; rw [List.getElem?_eq_getElem hrq, Option.getD_some] at hbn
      exact head_wp_and (vb := 0x7FFFFFFF#32) rfl rfl <|
        ca_inc_wsort_step (hlen1 ▸ hbn hbin_ne) (ca_s3_3 ▸ hm1) fun wsort2 m2 hlen2 hm2 =>
          head_wp_jump rfl rfl (hJ2 (aw, wsort2) m2 ⟨hlen2.trans hlen1, ca_s3_3.symm ▸ hm2⟩))
      (fun hbin_eq => by
        have hlg := h_large q hq_lt; rw [List.getElem?_eq_getElem hrq, Option.getD_some] at hlg
        obtain ⟨he3, he_csz, he_lits⟩ := hlg hbin_eq
        exact ca_ld_csz he3 ⟨_, ca_s3_1 ▸ hm1⟩ <| head_wp_add (vb := 3#64) rfl rfl <|
          head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| ca_zidx32 hbk ⟨_, ca_s3_2 ▸ hm1⟩ <|
          commitPass1BInner ar_p wsort_p (sb[ro_best.toNat + q]'hrq) (sb[best_k.toNat]'hbk)
            (ar[(sb[ro_best.toNat + q]'hrq).toNat + 2]'(ca_add2_lt he3)) ar wsort1
            (array (t := i32) sb_p sb ⋆ R) _ (ca_s3_d2 ▸ hm1) (ca_getD_le (ca_add2_lt he3) he_csz)
            (fun k hk => by
              rw [List.getElem?_eq_getElem (ca_add2_lt he3), Option.getD_some] at he_lits
              exact hlen1 ▸ he_lits k hk) fun wsort2 m2 hlen2 hm2 => head_wp_jump rfl rfl
              (hJ2 (_, wsort2) m2 ⟨hlen2.trans hlen1, ca_s3_d2.symm ▸ hm2⟩))
private theorem ca_watAdd_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {wsort_p wv_p : Val i64} {l cnt : Val i32} {wat : Val i64} {jOut : Cont [i64]}
    {wsort1 wv : List (BitVec 32)} {R : Mem 64 → Prop}
    (hm : (array (t := i32) wsort_p wsort1 ⋆ array (t := i32) wv_p wv ⋆ R) m)
    (hl_ws : l.toNat < wsort1.length) (hl_wv : 2 * l.toNat + 1 < wv.length)
    (hj : ∀ (wat' : Val i64) (wsort2 : List (BitVec 32)) (m2 : Mem 64),
      wsort2.length = wsort1.length →
      (array (t := i32) wsort_p wsort2 ⋆ array (t := i32) wv_p wv ⋆ R) m2 → jOut (wat', ()) m2) :
    wp Γ Q X (caWatAdd wsort_p wv_p l cnt wat jOut) m := by
  unfold caWatAdd
  have hwv_idx : (BitVec.setWidth 64 l <<< BitVec.signExtend 64 1#32 + 1#64).toNat <
      wv.length := by rw [bv64_shl1_add1_toNat]; exact hl_wv
  refine ca_cmp_ugt_jnz (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hj wat wsort1 m rfl hm))
  exact head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <| head_wp_shl rfl rfl <|
    head_wp_add rfl rfl <| ca_idx32 hwv_idx ⟨_, sep_assoc _ _ R ▸ ca_s2 ▸ hm⟩ <|
    head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_sext rfl (by decide) <| head_wp_shl rfl rfl <| head_wp_add rfl rfl <|
    head_wp_add rfl rfl <| ca_zidx32_st hl_ws (sep_assoc _ _ R ▸ hm) fun m2 hm2 =>
    head_wp_jump rfl rfl (hj _ _ m2 (List.length_set ..) ((sep_assoc _ _ R).symm ▸ hm2))
public theorem commitPass2A {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (sb_p wsort_p wv_p : Val i64) (mn32 : Val i32) (wat0 : Val i64)
    (sb wsort wv : List (BitVec 32)) (R : Mem 64 → Prop)
    (cont : Tup Val [i64, i32] → Expr Val Cont rs)
    (hm : (array (t := i32) sb_p sb ⋆ array (t := i32) wsort_p wsort ⋆
      array (t := i32) wv_p wv ⋆ R) m)
    (hmn : mn32.toNat ≤ sb.length)
    (hlt_wsort : ∀ i < mn32.toNat, (sb[i]?.getD 0#32).toNat < wsort.length)
    (hlt_wv : ∀ i < mn32.toNat, 2 * (sb[i]?.getD 0#32).toNat + 1 < wv.length)
    (hcont : ∀ (wat' : Val i64) (wsort' : List (BitVec 32)) (m' : Mem 64),
      wsort'.length = wsort.length →
      (array (t := i32) sb_p sb ⋆ array (t := i32) wsort_p wsort' ⋆
        array (t := i32) wv_p wv ⋆ R) m' →
      wp Γ Q X (cont (wat', mn32, ())) m') :
    wp Γ Q X
      (.group (sig := [[i64, i32]]) (fun Js => .cons (fun p =>
        cwB (.cmp .ult i32) (.var p.2.1) (.var mn32) fun c => .jnz (.var c)
          (cwZIdx32 sb_p p.2.1 fun ld => cwZIdx32 wsort_p ld fun ld2 =>
           .group (sig := [[i64]]) (fun _Js2 => .cons (fun p8 =>
             cwB (.add i32) (.var p.2.1) (.imm 1#32) fun p9 =>
             .jump Js.1 (.var p8.1, .var p9, ())) .nil)
             (fun Js2 => caWatAdd wsort_p wv_p ld ld2 p.1 Js2.1))
          (cont p)) .nil) (fun Js => .jump Js.1 (.var wat0, .imm 0#32, ()))) m := by
  refine wp_while_state (ts := [i64, i32])
    (fun st : BitVec 64 × Nat × List (BitVec 32) => (st.1, BitVec.ofNat 32 st.2.1, ()))
    (fun st => mn32.toNat - st.2.1) (fun st m1 => st.2.1 ≤ mn32.toNat ∧
      st.2.2.length = wsort.length ∧ (array (t := i32) sb_p sb ⋆ array (t := i32) wsort_p st.2.2 ⋆
        array (t := i32) wv_p wv ⋆ R) m1)
    (fun _ hJ => head_wp_jump rfl rfl (hJ (wat0, 0, wsort) m ⟨Nat.zero_le _, rfl, hm⟩)) ?_
  intro J ⟨wat, i, wsort1⟩ m1 ⟨hi_le, hlen1, hm1⟩ ih
  rw [Blocks.get_here]; dsimp only at hi_le hlen1 hm1 ⊢
  have himn := Common.bv32_ofNat_toNat (Nat.lt_of_le_of_lt hi_le mn32.isLt)
  refine wp_ult32_jnz _ _ _ _ (fun hi_lt => ?_) (fun hnl => by
    rw [ca_bv32_eq (x := mn32) himn (ca_eq_le hi_le (himn ▸ hnl))]
    exact hcont wat wsort1 m1 hlen1 hm1)
  rw [himn] at hi_lt; have hi_sb := Nat.lt_of_lt_of_le hi_lt hmn
  have hlit_ws : (sb[(BitVec.ofNat 32 i).toNat]'(himn.symm ▸ hi_sb)).toNat < wsort1.length := by
    simpa only [himn] using hlen1 ▸ ca_getD_lt hi_sb (hlt_wsort i hi_lt)
  have hlit_wv : 2 * (sb[(BitVec.ofNat 32 i).toNat]'(himn.symm ▸ hi_sb)).toNat + 1 < wv.length := by
    have h1 := hlt_wv i hi_lt
    rw [List.getElem?_eq_getElem hi_sb, Option.getD_some] at h1; simpa only [himn] using h1
  have hm1_rot : (array (t := i32) wsort_p wsort1 ⋆ array (t := i32) wv_p wv ⋆
      (array (t := i32) sb_p sb ⋆ R)) m1 := ca_s3_rot ▸ hm1
  refine ca_zidx32 (himn.symm ▸ hi_sb) ⟨_, ca_s3_1 ▸ hm1⟩ <|
    ca_zidx32 hlit_ws ⟨_, sep_assoc (array (t := i32) wsort_p wsort1) _ _ ▸ hm1_rot⟩ <|
    wp_join_state1 (t := i64) (fun st : BitVec 64 × List (BitVec 32) => st.1)
      (fun st m2 => st.2.length = wsort.length ∧ (array (t := i32) sb_p sb ⋆
        array (t := i32) wsort_p st.2 ⋆ array (t := i32) wv_p wv ⋆ R) m2)
      (fun _ st m2 h2 => by
        rw [Blocks.get_here]; dsimp only; refine wp_add32_jump _ _ _ _ ?_; dsimp only [vals]
        rw [ca_bv32_succ (Nat.lt_of_le_of_lt hi_lt mn32.isLt) himn]
        exact ih (st.1, i + 1, st.2) m2 (ca_sub_lt hi_lt) ⟨hi_lt, h2.1, h2.2⟩) fun _ hJ2 =>
    ca_watAdd_step hm1_rot hlit_ws hlit_wv fun wat' wsort2 m2 hlen2 hm2 =>
      hJ2 (wat', wsort2) m2 ⟨hlen2.trans hlen1, ca_s3_rot.symm ▸ hm2⟩
private theorem commitPass2BInner {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (ar_p wsort_p wv_p : Val i64) (e flit csz : Val i32) (wat0 : Val i64)
    (ar wsort wv : List (BitVec 32)) (R : Mem 64 → Prop)
    (cont : Val i64 → Expr Val Cont rs)
    (hm : (array (t := i32) ar_p ar ⋆ array (t := i32) wsort_p wsort ⋆
      array (t := i32) wv_p wv ⋆ R) m)
    (har : e.toNat + 3 + csz.toNat ≤ ar.length)
    (hlt_wsort : ∀ k < csz.toNat, (ar[e.toNat + 3 + k]?.getD 0#32).toNat < wsort.length)
    (hlt_wv : ∀ k < csz.toNat, 2 * (ar[e.toNat + 3 + k]?.getD 0#32).toNat + 1 < wv.length)
    (hcont : ∀ (wat' : Val i64) (wsort' : List (BitVec 32)) (m' : Mem 64),
      wsort'.length = wsort.length →
      (array (t := i32) ar_p ar ⋆ array (t := i32) wsort_p wsort' ⋆
        array (t := i32) wv_p wv ⋆ R) m' →
      wp Γ Q X (cont wat') m') :
    wp Γ Q X (caPass2BInner ar_p wsort_p wv_p e flit csz wat0 cont) m := by
  unfold caPass2BInner
  refine wp_while_state (ts := [i64, i32])
    (fun st : BitVec 64 × Nat × List (BitVec 32) => (st.1, BitVec.ofNat 32 st.2.1, ()))
    (fun st => csz.toNat - st.2.1) (fun st m1 => st.2.1 ≤ csz.toNat ∧
      st.2.2.length = wsort.length ∧ (array (t := i32) ar_p ar ⋆ array (t := i32) wsort_p st.2.2 ⋆
        array (t := i32) wv_p wv ⋆ R) m1)
    (fun _ hJ => head_wp_jump rfl rfl (hJ (wat0, 0, wsort) m ⟨Nat.zero_le _, rfl, hm⟩)) ?_
  intro J ⟨wat, k, wsort1⟩ m1 ⟨hk_le, hlen1, hm1⟩ ih
  rw [Blocks.get_here]; dsimp only at hk_le hlen1 hm1 ⊢
  have hkmn := Common.bv32_ofNat_toNat (Nat.lt_of_le_of_lt hk_le csz.isLt)
  refine wp_ult32_jnz _ _ _ _ (fun hk_lt => ?_) (fun _ => hcont wat wsort1 m1 hlen1 hm1)
  rw [hkmn] at hk_lt; have hka := ca_add_lt hk_lt har
  have hka' : e.toNat + 3 + (BitVec.ofNat 32 k).toNat < ar.length := hkmn.symm ▸ hka
  have hlit_ws : (ar[e.toNat + 3 + (BitVec.ofNat 32 k).toNat]'hka').toNat < wsort1.length := by
    simpa only [hkmn] using hlen1 ▸ ca_getD_lt hka (hlt_wsort k hk_lt)
  have hlit_wv : 2 * (ar[e.toNat + 3 + (BitVec.ofNat 32 k).toNat]'hka').toNat + 1 < wv.length := by
    have h1 := hlt_wv k hk_lt
    rw [List.getElem?_eq_getElem hka, Option.getD_some] at h1; simpa only [hkmn] using h1
  have hm1_rot : (array (t := i32) wsort_p wsort1 ⋆ array (t := i32) wv_p wv ⋆
      (array (t := i32) ar_p ar ⋆ R)) m1 := ca_s3_rot ▸ hm1
  refine ca_ld_ar_cr3_j hka' (ca_s3_1 ▸ hm1) <|
    wp_join_state1 (t := i64) (fun st : BitVec 64 × List (BitVec 32) => st.1)
      (fun st m2 => st.2.length = wsort.length ∧ (array (t := i32) ar_p ar ⋆
        array (t := i32) wsort_p st.2 ⋆ array (t := i32) wv_p wv ⋆ R) m2)
      (fun _ st m2 h2 => by
        rw [Blocks.get_here]; dsimp only; refine wp_add32_jump _ _ _ _ ?_; dsimp only [vals]
        rw [ca_bv32_succ (Nat.lt_of_le_of_lt hk_lt csz.isLt) hkmn]
        exact ih (st.1, k + 1, st.2) m2 (ca_sub_lt hk_lt) ⟨hk_lt, h2.1, h2.2⟩) fun _ hJ2 =>
    ca_cmp_ne_jnz (n := 32) (vb := flit) rfl (fun _ =>
      ca_zidx32 hlit_ws ⟨_, sep_assoc (array (t := i32) wsort_p wsort1) _ _ ▸ hm1_rot⟩ <|
        wp_join_state1 (t := i64) (fun st : BitVec 64 × List (BitVec 32) => st.1)
          (fun st m2 => st.2.length = wsort.length ∧ (array (t := i32) ar_p ar ⋆
            array (t := i32) wsort_p st.2 ⋆ array (t := i32) wv_p wv ⋆ R) m2)
          (fun _ st m2 h2 => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ2 st m2 h2))
          fun _ hJ3 => ca_watAdd_step hm1_rot hlit_ws hlit_wv fun wat2 wsort2 m2 hlen2 hm2 =>
            hJ3 (wat2, wsort2) m2 ⟨hlen2.trans hlen1, ca_s3_rot.symm ▸ hm2⟩)
      (fun _ => head_wp_jump rfl rfl (hJ2 (wat, wsort1) m1 ⟨hlen1, hm1⟩))
public theorem commitPass2B {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (best_k ro_best qn_best : Val i32) (ar_p sb_p wsort_p wv_p : Val i64) (wat0 : Val i64)
    (ar sb wsort wv : List (BitVec 32)) (R : Mem 64 → Prop)
    (cont : Tup Val [i64, i32] → Expr Val Cont rs)
    (hm : (array (t := i32) ar_p ar ⋆ array (t := i32) sb_p sb ⋆
      array (t := i32) wsort_p wsort ⋆ array (t := i32) wv_p wv ⋆ R) m)
    (hbk : best_k.toNat < sb.length) (hsb : sb.length < 2 ^ 32)
    (hro : ro_best.toNat + qn_best.toNat ≤ sb.length)
    (hbin : ∀ q < qn_best.toNat,
      let e := sb[ro_best.toNat + q]?.getD 0#32
      e &&& 0x80000000#32 ≠ 0#32 → let lit := (e &&& 0x7FFFFFFF#32).toNat
      lit < wsort.length ∧ 2 * lit + 1 < wv.length)
    (h_large : ∀ q < qn_best.toNat,
      let e := sb[ro_best.toNat + q]?.getD 0#32
      e &&& 0x80000000#32 = 0#32 → e.toNat + 3 ≤ ar.length ∧
        let csz := (ar[e.toNat + 2]?.getD 0#32).toNat
        e.toNat + 3 + csz ≤ ar.length ∧ ∀ k < csz,
          let lit := (ar[e.toNat + 3 + k]?.getD 0#32).toNat
          lit < wsort.length ∧ 2 * lit + 1 < wv.length)
    (hcont : ∀ (wat' : Val i64) (wsort' : List (BitVec 32)) (m' : Mem 64),
      wsort'.length = wsort.length →
      (array (t := i32) ar_p ar ⋆ array (t := i32) sb_p sb ⋆
        array (t := i32) wsort_p wsort' ⋆ array (t := i32) wv_p wv ⋆ R) m' →
      wp Γ Q X (cont (wat', qn_best, ())) m') :
    wp Γ Q X
      (.group (sig := [[i64, i32]]) (fun Js => .cons (fun p =>
        cwB (.cmp .ult i32) (.var p.2.1) (.var qn_best) fun c => .jnz (.var c)
          (cwB (.add i32) (.var ro_best) (.var p.2.1) fun si => cwZIdx32 sb_p si fun ld =>
           .group (sig := [[i64]]) (fun _Js2 => .cons (fun p6 =>
             cwB (.add i32) (.var p.2.1) (.imm 1#32) fun p7 =>
             .jump Js.1 (.var p6.1, .var p7, ())) .nil)
             (fun Js2 => cwB (.and i32) (.var ld) (.imm 0x80000000#32) fun msk =>
              cwB (.cmp .ne i32) (.var msk) (.imm 0#32) fun cbin => .jnz (.var cbin)
                (cwB (.and i32) (.var ld) (.imm 0x7FFFFFFF#32) fun lit =>
                 cwZIdx32 wsort_p lit fun ld2 => .group (sig := [[i64]]) (fun _Js3 => .cons
                   (fun p14 => .jump Js2.1 (.var p14.1, ())) .nil)
                   (fun Js3 => caWatAdd wsort_p wv_p lit ld2 p.1 Js3.1))
                (cwU (.zext 32 64) (.var ld) fun zl =>
                 cwB (.add i64) (.var zl) (.imm 2#64) fun csi =>
                 cwIdx32 ar_p csi fun csz => cwZIdx32 sb_p best_k fun flit =>
                 caPass2BInner ar_p wsort_p wv_p ld flit csz p.1
                   (fun w => .jump Js2.1 (.var w, ())))))
          (cont p)) .nil) (fun Js => .jump Js.1 (.var wat0, .imm 0#32, ()))) m := by
  refine wp_while_state (ts := [i64, i32])
    (fun st : BitVec 64 × Nat × List (BitVec 32) => (st.1, BitVec.ofNat 32 st.2.1, ()))
    (fun st => qn_best.toNat - st.2.1) (fun st m1 => st.2.1 ≤ qn_best.toNat ∧
      st.2.2.length = wsort.length ∧ (array (t := i32) ar_p ar ⋆ array (t := i32) sb_p sb ⋆
        array (t := i32) wsort_p st.2.2 ⋆ array (t := i32) wv_p wv ⋆ R) m1)
    (fun _ hJ => head_wp_jump rfl rfl (hJ (wat0, 0, wsort) m ⟨Nat.zero_le _, rfl, hm⟩)) ?_
  intro J ⟨wat, q, wsort1⟩ m1 ⟨hq_le, hlen1, hm1⟩ ih
  rw [Blocks.get_here]; dsimp only at hq_le hlen1 hm1 ⊢
  have hqmn := Common.bv32_ofNat_toNat (Nat.lt_of_le_of_lt hq_le qn_best.isLt)
  refine wp_ult32_jnz _ _ _ _ (fun hq_lt => ?_) (fun hnl => by
    rw [ca_bv32_eq (x := qn_best) hqmn (ca_eq_le hq_le (hqmn ▸ hnl))]
    exact hcont wat wsort1 m1 hlen1 hm1)
  rw [hqmn] at hq_lt; have hrq := ca_add_lt hq_lt hro
  refine ca_ro_zidx hqmn hsb hrq ⟨_, ca_s4_2 ▸ hm1⟩ <|
    wp_join_state1 (t := i64) (fun st : BitVec 64 × List (BitVec 32) => st.1)
      (fun st m2 => st.2.length = wsort.length ∧ (array (t := i32) ar_p ar ⋆
        array (t := i32) sb_p sb ⋆ array (t := i32) wsort_p st.2 ⋆
        array (t := i32) wv_p wv ⋆ R) m2)
      (fun _ st m2 h2 => by
        rw [Blocks.get_here]; dsimp only; refine wp_add32_jump _ _ _ _ ?_; dsimp only [vals]
        rw [ca_bv32_succ (Nat.lt_of_le_of_lt hq_lt qn_best.isLt) hqmn]
        exact ih (st.1, q + 1, st.2) m2 (ca_sub_lt hq_lt) ⟨hq_lt, h2.1, h2.2⟩) fun J2 hJ2 =>
    wp_hi_bit_jnz _ _ _ (fun hbin_ne => by
      have hbn := hbin q hq_lt; rw [List.getElem?_eq_getElem hrq, Option.getD_some] at hbn
      obtain ⟨hlit_ws, hlit_wv⟩ := hbn hbin_ne
      have hm1_rot : (array (t := i32) wsort_p wsort1 ⋆ array (t := i32) wv_p wv ⋆
          (array (t := i32) ar_p ar ⋆ array (t := i32) sb_p sb ⋆ R)) m1 := ca_s4_rot ▸ hm1
      exact head_wp_and (vb := 0x7FFFFFFF#32) rfl rfl <|
        ca_zidx32 (hlen1 ▸ hlit_ws)
          ⟨_, sep_assoc (array (t := i32) wsort_p wsort1) _ _ ▸ hm1_rot⟩ <|
        wp_join_state1 (t := i64) (fun st : BitVec 64 × List (BitVec 32) => st.1)
          (fun st m2 => st.2.length = wsort.length ∧ (array (t := i32) ar_p ar ⋆
            array (t := i32) sb_p sb ⋆ array (t := i32) wsort_p st.2 ⋆
            array (t := i32) wv_p wv ⋆ R) m2)
          (fun _ st m2 h2 => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ2 st m2 h2))
          fun _ hJ3 => ca_watAdd_step hm1_rot (hlen1 ▸ hlit_ws) hlit_wv
            fun wat2 wsort2 m2 hlen2 hm2 =>
              hJ3 (wat2, wsort2) m2 ⟨hlen2.trans hlen1, ca_s4_rot.symm ▸ hm2⟩)
      (fun hbin_eq => by
        have hlg := h_large q hq_lt; rw [List.getElem?_eq_getElem hrq, Option.getD_some] at hlg
        obtain ⟨he3, he_csz, he_lits⟩ := hlg hbin_eq
        exact ca_ld_csz he3 ⟨_, ca_s4_1 ▸ hm1⟩ <| ca_zidx32 hbk ⟨_, ca_s4_2 ▸ hm1⟩ <|
          commitPass2BInner ar_p wsort_p wv_p (sb[ro_best.toNat + q]'hrq) (sb[best_k.toNat]'hbk)
            (ar[(sb[ro_best.toNat + q]'hrq).toNat + 2]'(ca_add2_lt he3)) wat ar wsort1 wv
            (array (t := i32) sb_p sb ⋆ R) (fun w => .jump (ts := [i64]) J2 (.var w, ()))
            (ca_s4_d2 ▸ hm1) (ca_getD_le (ca_add2_lt he3) he_csz)
            (fun k hk => by
              rw [List.getElem?_eq_getElem (ca_add2_lt he3), Option.getD_some] at he_lits
              exact hlen1 ▸ (he_lits k hk).1)
            (fun k hk => by
              rw [List.getElem?_eq_getElem (ca_add2_lt he3), Option.getD_some] at he_lits
              exact (he_lits k hk).2)
            fun wat2 wsort2 m2 hlen2 hm2 => head_wp_jump rfl rfl
              (hJ2 (wat2, wsort2) m2 ⟨hlen2.trans hlen1, ca_s4_d2.symm ▸ hm2⟩))
public theorem commit_lt_two_pow_31_sub_1 {h : FullHdr} (hb : FactorHdrBounds h)
    {l : BitVec 32} (hl : l.toNat < 2 * h.cur_vars.toNat) : l.toNat < 2 ^ 31 - 1 :=
  Nat.lt_trans (Nat.lt_trans (Nat.lt_of_lt_of_le hl
    (Nat.mul_le_mul_left 2 hb.toDenseHdrBounds.cur_vars_le))
    (Nat.mul_lt_mul_of_pos_left hb.toDenseHdrBounds.max_vars_lt (by decide))) (by decide)

/-! ## 4. Shared Phase Packages, Flag Updates, and Epilogue Helpers -/

public structure CommitPkg (F0 : Std.Internal.Sat.CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (hp cv al rsz : Val i64) (ar sb : List (BitVec 32))
    (R : Mem 64 → Prop) (h : FullHdr) (vs : ArrVals) (m : Mem 64) : Prop where
  st : CommitState F0 F_cur h0 vs0 h vs
  hcv : h.cur_vars = cv
  hal : h.arena_len = al
  hrsz : h.res_sz = rsz
  har : vs.arena = ar
  hsb : vs.scratch_buf = sb
  mem : CommitMem hp h h vs vs R m
public structure Commit2bPkg (F0 : Std.Internal.Sat.CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (hp cv rsz : Val i64) (R : Mem 64 → Prop)
    (h : FullHdr) (vs : ArrVals) (m : Mem 64) : Prop where
  st : CommitState F0 F_cur h0 vs0 h vs
  hcv : h.cur_vars = cv
  hrsz : h.res_sz = rsz
  hpfx : ∀ i : Nat, i < h0.arena_len.toNat → vs.arena[i]? = vs0.arena[i]?
  hsb : vs.scratch_buf = vs0.scratch_buf
  mem : CommitMem hp h h vs vs R m
public structure Commit4Pkg (F0 : Std.Internal.Sat.CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (hp : Val i64) (bk bk2_nat : Nat)
    (R : Mem 64 → Prop) (h : FullHdr) (vs : ArrVals) (m : Mem 64) : Prop where
  st : CommitState F0 F_cur h0 vs0 h vs
  hcv : h.cur_vars.toNat = h0.cur_vars.toNat + 1
  comm : FactorBvaCommittedOk h vs bk
  hqn : ∀ r ≤ bk,
    (vs.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + r]?.getD 0#32).toNat = bk2_nat
  mem : CommitMem hp h h vs vs R m
private theorem ca_commitMem_upd32 {hp : BitVec 64} {h' h : FullHdr} {vs : ArrVals}
    {tag : ArrayFieldTag} {xs : List (Val tag.elemTy)} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h.CfgEq h') (htag : tag ∈ commitActiveArrs)
    (hm : CommitMem hp h' h vs (vs.set tag xs) R m) :
    CommitMem hp h' h' (vs.set tag xs) (vs.set tag xs) R m :=
  commitMem_of_arrSet (commitMem_to_arrSet (vs_rest := vs) (vs := vs.set tag xs) hcfg
    (fun a _ ha => ArrVals.get_set_ne_get vs (fun heq : a = tag => ha (heq ▸ htag)) xs) hm)
public theorem commitMem_set_hdr {hp : BitVec 64} {h' h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h.CfgEq h')
    (hm : CommitMem hp h' h vs vs R m) : CommitMem hp h' h' vs vs R m :=
  commitMem_of_arrSet (commitMem_to_arrSet hcfg (fun _ _ _ => rfl) hm)
public theorem wp_join_bpkg {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {hp cv al rsz fl : Val i64} {ar sb : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [Ty.bool, Ty.bool] → Expr Val Cont rs}
    {entry : Tup Cont [[Ty.bool, Ty.bool]] → Expr Val Cont rs}
    (hb : ∀ (d r : Val Ty.bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h'.flags = fl → CommitPkg F0 F_cur h0 vs0 hp cv al rsz ar sb R h' vs' m' →
      wp Γ Q X (k (d, r, ())) m')
    (he : ∀ (J : Cont [Ty.bool, Ty.bool]),
      (∀ d r h' vs' m', h'.flags = fl →
        CommitPkg F0 F_cur h0 vs0 hp cv al rsz ar sb R h' vs' m' → J (d, r, ()) m') →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[Ty.bool, Ty.bool]]) (fun _J => .cons k .nil) entry) m :=
  wp_join_state (ts := [Ty.bool, Ty.bool])
    (fun st : Bool × Bool × FullHdr × ArrVals => (st.1, st.2.1, ()))
    (fun st m' => st.2.2.1.flags = fl ∧
      CommitPkg F0 F_cur h0 vs0 hp cv al rsz ar sb R st.2.2.1 st.2.2.2 m')
    (fun _ st m' h => by
      rw [Blocks.get_here]; exact hb st.1 st.2.1 st.2.2.1 st.2.2.2 m' h.1 h.2)
    (fun J hJ => he J fun d r h' vs' m' hfl pkg => hJ (d, r, h', vs') m' ⟨hfl, pkg⟩)
public theorem commitMem_lwp {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : CommitMem hp h h vs vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.arena vs.arena ⋆ (array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i32) h.repr vs.repr ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h commitRestArrs vs ⋆ R)) m := by dsimp only [CommitMem] at hm; exact ca_cm_lwp_eq ▸ hm
public theorem commitMem_ltc {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : CommitMem hp h h vs vs R m) :
    (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.repr vs.repr ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h commitRestArrs vs ⋆ R)) m := by
  dsimp only [CommitMem] at hm; exact ca_cm_ltc_eq ▸ hm
public theorem commitMem_tl_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {tl' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.tmp_lits tl' ⋆
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.repr vs.repr ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h commitRestArrs vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ ArrSet h factorCommitArrs (vs.set .tmp_lits tl') ⋆ R) m :=
  commitMem_to_arrSet (vs_rest := vs) (vs := vs.set .tmp_lits tl') rfl (fun a _ ha =>
    ArrVals.get_set_ne_get vs (fun heq : a = .tmp_lits => ha (by subst heq; decide)) tl')
    (by dsimp only [CommitMem, ArrVals.set]; exact ca_cm_ltc_eq.symm ▸ hm)
public theorem commitMem_set_arena_mem {hp : BitVec 64} {h_al h : FullHdr} {vs : ArrVals}
    {ar' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h.CfgEq h_al)
    (hm : (array (t := i32) h.arena ar' ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (Eq (h_al.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.repr vs.repr ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h commitRestArrs vs ⋆ R)) m) :
    CommitMem hp h_al h_al (vs.set .arena ar') (vs.set .arena ar') R m :=
  ca_commitMem_upd32 (tag := .arena) hcfg (by decide)
    (by dsimp only [CommitMem, ArrVals.set]; exact ca_cm_ltc_eq.symm ▸ hm)
public theorem commitMem_alloc_to_lac {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar1 : List (BitVec 32)} {al' : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((h.set_arena_len al').At hp) ⋆ ArrSet (h.set_arena_len al')
      factorCommitArrs (vs.set .arena ar1) ⋆ R) m) :
    (array (t := i32) h.arena ar1 ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (Eq ((h.set_arena_len al').At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.repr vs.repr ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h commitRestArrs vs ⋆ R)) m := by
  have hm1 := commitMem_of_arrSet hm; dsimp only [CommitMem] at hm1
  rw [ArrSet.congr_hdr (h := h.set_arena_len al') (h' := h) rfl,
    ArrSet.set_of_not_mem (as := commitRestArrs) (vs := vs) (a := .arena) (by decide) ar1] at hm1
  exact ca_cm_ltc_eq ▸ hm1
private theorem ca_fill_wsort {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {hp ws_p : Val i64} {defr : Val Ty.bool} {R : Mem 64 → Prop} {j : Cont []}
    (hws : ws_p = h.wsort) (hFill : Γ.Has "kissat_fill_u64" Limits.fillU64Spec)
    (st : CommitState F0 F_cur h0 vs0 h vs) (hm : CommitMem hp h h vs vs R m)
    (hk : ∀ ws' m', ws'.length = vs.wsort.length →
      CommitMem hp h h (vs.set .wsort ws') (vs.set .wsort ws') R m' → j () m')
    (hskip : j () m) :
    wp Γ Q X (.jnz (.var defr) (cwFld hp 0x308#64 fun cv =>
      .call (as := [i64, i64, i64]) (bs := []) "kissat_fill_u64"
        (.var ws_p, .var cv, .imm 0#64, ()) fun _ => .jump j ()) (.jump j ())) m :=
  head_wp_jnz rfl (fun _ => by
    have hfb := ca_fill_bnds st.bounds (st.lens .wsort (by decide))
    rw [hws]; refine ca_ld_hdr (off := 776) (by decide) h.slice_cur_vars (ca_cm_hdr hm) <|
      head_wp_call (vs := (h.wsort, h.cur_vars, 0#64, ())) rfl
        (fillU64I32_of_spec hFill _ _ _ _ ?_)
    dsimp only [CommitMem] at hm
    exact ⟨vs.wsort, _, hfb.1, hfb.2.1, hfb.2.2, ca_cm_wsort_eq ▸ hm, fun ws' m' hlen' _ _ hm' =>
      head_wp_jump rfl rfl <| hk ws' m' hlen' (by
        dsimp only [CommitMem]
        rw [ArrSet.set_of_not_mem (as := commitRestArrs) (vs := vs) (a := .wsort) (by decide) ws']
        exact ca_cm_wsort_eq.symm ▸ hm')⟩) (fun _ => head_wp_jump rfl rfl hskip)
public theorem commitMem_set_flags_mem {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {fl' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.flags fl' ⋆
      array (t := i32) h.repr vs.repr ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (ArrSet h commitRestArrs vs ⋆ R)) m) :
    CommitMem hp h h (vs.set .flags fl') (vs.set .flags fl') R m := by
  dsimp only [CommitMem]
  rw [ArrSet.set_of_not_mem (as := commitRestArrs) (vs := vs) (a := .flags) (by decide) fl']
  exact hm
public theorem commitMem_set_sb_mem {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {sb' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.scratch_buf sb' ⋆ (Eq (h.At hp) ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.wsort vs.wsort ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.repr vs.repr ⋆
      ArrSet h commitRestArrs vs ⋆ R)) m) :
    CommitMem hp h h (vs.set .scratch_buf sb') (vs.set .scratch_buf sb') R m := by
  dsimp only [CommitMem]
  rw [ArrSet.set_of_not_mem (as := commitRestArrs) (vs := vs) (a := .scratch_buf) (by decide) sb']
  exact ca_cm_sb_eq.symm ▸ hm
public theorem commitMem_mark_garb {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((h.set_arena_garbage h.arena_garbage).At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.arena ar' ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i32) h.repr vs.repr ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (ArrSet h commitRestArrs vs ⋆ R)) m) :
    CommitMem hp (h.set_arena_garbage h.arena_garbage) (h.set_arena_garbage h.arena_garbage)
      (vs.set .arena ar') (vs.set .arena ar') R m :=
  ca_commitMem_upd32 (tag := .arena) (by cases h; rfl) (by decide) hm
private theorem ca_check_wcap {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hp wat : Val i64} {h : FullHdr} {onFail onOk : Expr Val Cont rs}
    (hm : ∃ R, (Eq (h.At hp) ⋆ R) m) (hfail : wp Γ Q X onFail m) (hok : wp Γ Q X onOk m) :
    wp Γ Q X (cwFld hp 0x28#64 fun wc => cwFld hp 0x38#64 fun wl =>
      cwB (.cmp .ult i64) (.var wc) (.var wl) fun p3 => .jnz (.var p3) onFail
        (cwFld hp 0x28#64 fun wc2 => cwFld hp 0x38#64 fun wl2 =>
         cwB (.sub i64) (.var wc2) (.var wl2) fun p6 =>
         cwB (.cmp .ult i64) (.var p6) (.var wat) fun p7 => .jnz (.var p7) onFail onOk)) m :=
  ca_ld_hdr (off := 40) (by decide) h.slice_wcap hm <|
    ca_ld_hdr (off := 56) (by decide) h.slice_wlen hm <|
    ca_cmp_ult64_jnz (fun _ => hfail) fun _ =>
      ca_ld_hdr (off := 40) (by decide) h.slice_wcap hm <|
      ca_ld_hdr (off := 56) (by decide) h.slice_wlen hm <|
      head_wp_sub rfl rfl <| ca_cmp_ult64_jnz (fun _ => hfail) (fun _ => hok)
public theorem phase1_reserve {Γ : Env} {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp wat : Val i64}
    {R : Mem 64 → Prop} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    (hFill : Γ.Has "kissat_fill_u64" Limits.fillU64Spec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hcState : CommitState F0 F_cur h0 vs0 h vs) (hm : CommitMem hp h h vs vs R m)
    (cont : Arg Val Ty.bool → Expr Val Cont [Ty.bool])
    (hcont : ∀ (a : Arg Val Ty.bool) (defr : Val Ty.bool) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64), (a = .var defr ∨ (defr = false ∧ a = .imm false)) →
      CommitState F0 F_cur h0 vs0 h' vs' → h'.cur_vars = h.cur_vars →
      h'.arena_len = h.arena_len → h'.res_sz = h.res_sz → vs'.arena = vs.arena →
      vs'.scratch_buf = vs.scratch_buf → CommitMem hp h' h' vs' vs' R m' →
      wp Γ Q X (cont a) m')
    (hQ_fail : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CommitState F0 F_cur h0 vs0 h' vs' →
      (Eq (h'.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' → Q (false, ()) m') :
    wp Γ Q X
      (.group (sig := [[]]) (fun _Js5 => .cons (fun _ => .group (sig := [[Ty.bool]])
        (fun _Js6 => .cons (fun defr => .group (sig := [[]]) (fun _Js7 => .cons (fun _ =>
          .group (sig := [[]]) (fun _Js8 => .cons (fun _ => .ret (.imm false, ())) .nil)
            (fun Js8 => .jnz (.var defr.1)
              (cwFld hp 0x308#64 fun cv =>
               .call (as := [i64, i64, i64]) (bs := []) "kissat_fill_u64"
                 (.var h.wsort, .var cv, .imm 0#64, ()) fun _ => .jump Js8.1 ())
              (.jump Js8.1 ()))) .nil) (fun Js7 =>
          cwFld hp 0x28#64 fun wc => cwFld hp 0x38#64 fun wl =>
          cwB (.cmp .ult i64) (.var wc) (.var wl) fun p3 => .jnz (.var p3) (.jump Js7.1 ())
            (cwFld hp 0x28#64 fun wc2 => cwFld hp 0x38#64 fun wl2 =>
             cwB (.sub i64) (.var wc2) (.var wl2) fun p6 =>
             cwB (.cmp .ult i64) (.var p6) (.var wat) fun p7 =>
             .jnz (.var p7) (.jump Js7.1 ()) (cont (.var defr.1))))) .nil)
        (fun Js6 => cwFld hp 0x1d0#64 fun wu =>
          cwB (.cmp .ugt i64) (.var wu) (.imm 0#64) fun p2 => .jnz (.var p2)
            (.call (as := [i64]) (bs := []) "kissat_defrag_vectors"
               (.var hp, ()) fun _ => .jump Js6.1 (.imm true, ()))
            (.jump Js6.1 (.imm false, ())))) .nil) (fun Js5 =>
        cwFld hp 0x28#64 fun wc => cwFld hp 0x38#64 fun wl =>
        cwB (.cmp .ult i64) (.var wc) (.var wl) fun p3 => .jnz (.var p3) (.jump Js5.1 ())
          (cwFld hp 0x28#64 fun wc2 => cwFld hp 0x38#64 fun wl2 =>
           cwB (.sub i64) (.var wc2) (.var wl2) fun p6 =>
           cwB (.cmp .ult i64) (.var p6) (.var wat) fun p7 =>
           .jnz (.var p7) (.jump Js5.1 ()) (cont (.imm false))))) m := by
  have hDefragArr := defragVectorsArr_of_spec factorCommitArrs hDefrag
  refine wp_join_state0 (α := Unit) (fun _ m1 => CommitMem hp h h vs vs R m1) ?_
    (fun J5 hJ5 => ca_check_wcap (ca_cm_hdr hm) (head_wp_jump rfl rfl (hJ5 () m hm))
      (hcont (.imm false) false h vs m (Or.inr ⟨rfl, rfl⟩) hcState rfl rfl rfl rfl rfl hm))
  intro _ _ m1 hm1; rw [Blocks.get_here]
  refine wp_join_state1 (t := Ty.bool) (fun st : Bool × FullHdr × ArrVals => st.1)
    (fun st m2 => st.2.1.wsort = h.wsort ∧ st.2.1.cur_vars = h.cur_vars ∧
      st.2.1.arena_len = h.arena_len ∧ st.2.1.res_sz = h.res_sz ∧ st.2.2.arena = vs.arena ∧
      st.2.2.scratch_buf = vs.scratch_buf ∧ CommitState F0 F_cur h0 vs0 st.2.1 st.2.2 ∧
      CommitMem hp st.2.1 st.2.1 st.2.2 st.2.2 R m2) ?_ fun J6 hJ6 =>
    ca_ld_hdr (off := 464) (by decide) h.slice_wusable (ca_cm_hdr hm1) <|
      ca_cmp_ugt_jnz (fun _ => head_wp_call (vs := (hp, ())) rfl (hDefragArr _ _ _ _
        ⟨h, vs, R, by decide, by decide, watchHdrBounds_of_factor hcState.bounds, hcState.lens,
          hcState.wit.watches.layout, commitMem_to_arrSet rfl (fun _ _ _ => rfl) hm1,
          fun wvec' wstk' wsort' wlen' m2 hwb hlens' hlay _ hsl hm2 =>
            head_wp_jump rfl rfl (hJ6 (true, defragHdr h wlen',
              ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort')
              m2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, commitState_defrag hcState hwb hlens' hlay hsl,
                commitMem_of_arrSet hm2⟩)⟩))
      (fun _ => head_wp_jump rfl rfl
        (hJ6 (false, h, vs) m1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcState, hm1⟩))
  intro _ ⟨defr, h1, vs1⟩ m2 ⟨hwsort1, hcv1, hal1, hrsz1, har1, hsb1, hc1, hm2⟩
  rw [Blocks.get_here]; dsimp only at hwsort1 hcv1 hal1 hrsz1 har1 hsb1 hc1 hm2 ⊢
  refine wp_join_state0 (α := Unit) (fun _ m3 => CommitMem hp h1 h1 vs1 vs1 R m3) ?_
    (fun J7 hJ7 => ca_check_wcap (ca_cm_hdr hm2) (head_wp_jump rfl rfl (hJ7 () m2 hm2))
      (hcont (.var defr) defr h1 vs1 m2 (Or.inl rfl) hc1 hcv1 hal1 hrsz1 har1 hsb1 hm2))
  intro _ _ m3 hm3; rw [Blocks.get_here]
  refine wp_join_state0 (α := ArrVals)
    (fun vs' m4 => CommitState F0 F_cur h0 vs0 h1 vs' ∧ CommitMem hp h1 h1 vs' vs' R m4)
    (fun _ vs' m4 h4 => by
      rw [Blocks.get_here]; exact head_wp_ret rfl
        (hQ_fail h1 vs' m4 h4.1 (commitMem_to_arrSet rfl (fun _ _ _ => rfl) h4.2)))
    fun _ hJ8 => ca_fill_wsort hwsort1.symm hFill hc1 hm3
      (fun ws' m4 hlen' hm4 => hJ8 (vs1.set .wsort ws') m4 ⟨commitState_set_wsort hc1 hlen', hm4⟩)
      (hJ8 vs1 m3 ⟨hc1, hm3⟩)
@[expose] public noncomputable def checkFailRetExpr {rs : List Ty} (res hp : Val i64)
    (onFail onOk : Expr Val Cont rs) : Expr Val Cont rs :=
  cwB (.cmp .eq i64) (.var res) (.imm 2#64) fun c1 => .jnz (.var c1) onFail
    (cwB (.cmp .eq i64) (.var res) (.imm 0x14#64) fun c2 => .jnz (.var c2) onFail
       (cwFld hp 0x2f8#64 fun oom => cwB (.cmp .ne i64) (.var oom) (.imm 0#64) fun c3 =>
        .jnz (.var c3) onFail onOk))
public theorem check_fail_ret_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {hp res : Val i64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {onFail onOk : Expr Val Cont rs} (hm : CommitMem hp h h vs vs R m)
    (honFail : wp Γ Q X onFail m) (honOk : wp Γ Q X onOk m) :
    wp Γ Q X (checkFailRetExpr res hp onFail onOk) m :=
  ca_cmp_eq_jnz (fun _ => honFail) fun _ => ca_cmp_eq_jnz (fun _ => honFail) fun _ =>
    ca_ld_hdr (off := 760) (by decide) h.slice_oom (ca_cm_hdr hm) <|
    ca_cmp_ne_jnz (n := 64) (vb := 0#64) rfl (fun _ => honFail) (fun _ => honOk)
public theorem phase2a_load_flit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hp : Val i64} {h : FullHdr} {vs : ArrVals} {bk1 idx : Val i32} {bk : Nat}
    {R : Mem 64 → Prop} (k : Val i32 → Expr Val Cont rs)
    (hm : CommitMem hp h h vs vs R m) (hsb_len : bk < vs.scratch_buf.length)
    (hbk1 : bk1.toNat = bk + 1) (hlt : idx.toNat < bk + 1)
    (hk : wp Γ Q X (k (vs.scratch_buf[bk - idx.toNat]?.getD 0#32)) m) :
    wp Γ Q X (cwB (.sub i32) (.var bk1) (.imm 1#32) fun bk =>
      cwB (.sub i32) (.var bk) (.var idx) fun off => cwZIdx32 h.scratch_buf off k) m := by
  have hsub1 : (bk1 - 1#32).toNat = bk := by
    rw [Common.bv32_sub_toNat (hbk1.symm ▸ Nat.succ_le_succ (Nat.zero_le bk)), hbk1]; rfl
  have hsub2 : (bk1 - 1#32 - idx).toNat = bk - idx.toNat := by
    rw [Common.bv32_sub_toNat (hsub1.symm ▸ Nat.le_of_lt_succ hlt), hsub1]
  have hlt' := Nat.lt_of_le_of_lt (Nat.sub_le bk idx.toNat) hsb_len
  rw [List.getElem?_eq_getElem hlt', Option.getD_some] at hk
  exact head_wp_sub (va := bk1) (vb := 1#32) rfl rfl <| head_wp_sub (va := bk1 - 1#32) (vb := idx)
    rfl rfl <| ca_zidx32 (hsub2.symm ▸ hlt') (ca_cm_sb hm) (by simpa only [hsub2] using hk)
public theorem phase2b_load_sb {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hp : Val i64} {h : FullHdr} {vs : ArrVals} {qoff idx : Val i32} {R : Mem 64 → Prop}
    (k : Val i32 → Expr Val Cont rs) (hm : CommitMem hp h h vs vs R m)
    (hqi : (qoff + idx).toNat = qoff.toNat + idx.toNat)
    (hlt : qoff.toNat + idx.toNat < vs.scratch_buf.length)
    (hk : wp Γ Q X (k (vs.scratch_buf[qoff.toNat + idx.toNat]?.getD 0#32)) m) :
    wp Γ Q X (cwB (.add i32) (.var qoff) (.var idx) fun qi => cwZIdx32 h.scratch_buf qi k) m := by
  rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hk
  exact head_wp_add (va := qoff) (vb := idx) rfl rfl <|
    ca_zidx32 (hqi.symm ▸ hlt) (ca_cm_sb hm) (by simpa only [hqi] using hk)
public theorem phase2b_load_large {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hp : Val i64} {h : FullHdr} {vs : ArrVals} {x mn : Val i32} {R : Mem 64 → Prop}
    (k : Val i32 → Val i32 → Expr Val Cont rs) (hm : CommitMem hp h h vs vs R m)
    (hxa : (BitVec.setWidth 64 x + 2#64).toNat = x.toNat + 2)
    (har : x.toNat + 2 < vs.arena.length) (hmn_lt : mn.toNat < vs.scratch_buf.length)
    (hk : wp Γ Q X (k (vs.arena[x.toNat + 2]?.getD 0#32)
      (vs.scratch_buf[mn.toNat]?.getD 0#32)) m) :
    wp Γ Q X (cwU (.zext 32 64) (.var x) fun c64 => cwB (.add i64) (.var c64) (.imm 2#64) fun c2 =>
      cwIdx32 h.arena c2 fun len => cwZIdx32 h.scratch_buf mn fun f_bk => k len f_bk) m := by
  rw [List.getElem?_eq_getElem har, Option.getD_some,
      List.getElem?_eq_getElem hmn_lt, Option.getD_some] at hk
  exact head_wp_zext (va := x) rfl (by decide) <|
    head_wp_add (va := BitVec.setWidth 64 x) (vb := 2#64) rfl rfl <|
    ca_idx32 (hxa.symm ▸ har) (ca_cm_ar hm) <| ca_zidx32 hmn_lt (ca_cm_sb hm)
      (by simpa only [hxa] using hk)
public theorem factorRowRefOk_large_props {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {cref : BitVec 32}
    (st : CommitState F0 F_cur h0 vs0 h vs)
    (hro : FactorRowRefOk h.cur_vars.toNat h.max_vars.toNat h.arena_len.toNat vs.arena cref)
    (hnb : (cref &&& 0x80000000#32) = 0#32) :
    let len := arenaClauseSize vs.arena cref.toNat
    cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
    cref.toNat + 3 + len ≤ vs.arena.length ∧ cref.toNat + 2 < vs.arena.length ∧
    (∀ j < len, (vs.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) := by
  unfold FactorRowRefOk at hro; rw [ite_eq_right (fun h => h hnb)] at hro
  rcases hro with ⟨href, _, hlits⟩; have hwf := st.wit.arena.refs_wf cref.toNat href
  have hbd : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length :=
    Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1
      ((st.lens .arena (by decide)).symm ▸ st.bounds.toDenseHdrBounds.arena_len_le))
  refine ⟨href, hbd, ca_add2_lt (Nat.le_trans (Nat.le_add_right _ _) hbd), fun j hj => ?_⟩
  refine hlits _ (by
    rw [List.getElem?_eq_getElem (ca_add_lt hj hbd), Option.getD_some]; dsimp only [arenaClauseLits]
    apply List.mem_map_of_mem
    have hm0 := List.getElem_mem (l := List.take (arenaClauseSize vs.arena cref.toNat)
      (List.drop (cref.toNat + 3) vs.arena)) (n := j) (by
        rw [List.length_take, List.length_drop, Nat.min_eq_left
          (Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hbd))]; exact hj)
    rwa [List.getElem_take, List.getElem_drop] at hm0)
@[expose] public noncomputable def epilogueCommonExpr {rs : List Ty} (hp ws_p : Val i64)
    (defr : Val Ty.bool) (gd id : Val i64) (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[]]) (fun _J1 => .cons (fun _ =>
    .group (sig := [[]]) (fun _J2 => .cons (fun _ =>
      .group (sig := [[]]) (fun _J3 => .cons (fun _ => cont) .nil)
        (fun J3 => .jnz (.var defr)
          (cwFld hp 0x308#64 fun cv =>
           .call (as := [i64, i64, i64]) (bs := []) "kissat_fill_u64"
             (.var ws_p, .var cv, .imm 0#64, ()) fun _ => .jump J3.1 ())
          (.jump J3.1 ()))) .nil)
      (fun J2 => cwB (.cmp .ugt i64) (.var id) (.imm 0#64) fun cid => .jnz (.var cid)
        (cwFld hp 0x1e8#64 fun v => cwB (.add i64) (.var v) (.var id) fun v1 =>
         cwSetFld hp 0x1e8#64 (.var v1) (.jump J2.1 ()))
        (.jump J2.1 ()))) .nil)
    (fun J1 => cwB (.cmp .ugt i64) (.var gd) (.imm 0#64) fun cgd => .jnz (.var cgd)
      (cwFld hp 0x1d8#64 fun v => cwB (.add i64) (.var v) (.var gd) fun v1 =>
       cwSetFld hp 0x1d8#64 (.var v1) (.jump J1.1 ()))
      (.jump J1.1 ()))
public theorem epilogue_hdr_fin {hp : BitVec 64} {h' h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {P : Prop} {m : Mem 64} (hcfg : h.CfgEq h')
    (hk : CommitMem hp h' h' vs vs R m → P) (hm : CommitMem hp h' h vs vs R m) : P :=
  hk (commitMem_set_hdr hcfg hm)
private theorem ca_ep_add_hdr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hp v0 dv : Val i64} {h h' : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {off : Nat}
    {j : Cont []} (hoff : off + 8 ≤ 1152) (hcfg : h.CfgEq h')
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 (v0 + dv).toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : CommitMem hp h h vs vs R m)
    (hSkip : j () m) (hUpd : ∀ m', CommitMem hp h' h' vs vs R m' → j () m') :
    wp Γ Q X (cwB (.cmp .ugt i64) (.var dv) (.imm 0#64) fun c => .jnz (.var c)
      (cwFld hp (BitVec.ofNat 64 off) fun v => cwB (.add i64) (.var v) (.var dv) fun v1 =>
        cwSetFld hp (BitVec.ofNat 64 off) (.var v1) (.jump j ())) (.jump j ())) m := by
  refine ca_cmp_ugt_jnz (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hSkip)
  dsimp only [CommitMem] at hm; have hmh := ca_cm_hdr_eq ▸ hm
  refine ca_ld_hdr hoff hs ⟨_, hmh⟩ <| head_wp_add (va := v0) (vb := dv) rfl rfl <|
    ca_st_hdr (h' := h') hoff hs hu hmh fun m1 hm1 => head_wp_jump rfl rfl <| hUpd m1 <|
    commitMem_set_hdr hcfg (by dsimp only [CommitMem]; exact ca_cm_hdr_eq.symm ▸ hm1)
public theorem epilogue_common_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {hp ws_p : Val i64} {defr : Val Ty.bool} {gd id : Val i64}
    {R : Mem 64 → Prop} {cont : Expr Val Cont rs}
    (hws : ws_p = h.wsort) (hFill : Γ.Has "kissat_fill_u64" Limits.fillU64Spec)
    (st : CommitState F0 F_cur h0 vs0 h vs) (hm : CommitMem hp h h vs vs R m)
    (hcont : ∀ h' vs' m', CommitState F0 F_cur h0 vs0 h' vs' →
      h'.max_vars = h.max_vars → h'.cur_vars = h.cur_vars →
      h'.arena_len = h.arena_len → h'.scratch_cap = h.scratch_cap →
      h'.res_sz = h.res_sz → h'.repr = h.repr →
      vs'.arena = vs.arena → vs'.scratch_buf = vs.scratch_buf → vs'.repr = vs.repr →
      CommitMem hp h' h' vs' vs' R m' → wp Γ Q X cont m') :
    wp Γ Q X (epilogueCommonExpr hp ws_p defr gd id cont) m := by
  unfold epilogueCommonExpr
  refine wp_join_state0 (α := FullHdr) (fun h1 m1 =>
    CommitState F0 F_cur h0 vs0 h1 vs ∧ h1.max_vars = h.max_vars ∧ h1.cur_vars = h.cur_vars ∧
    h1.arena_len = h.arena_len ∧ h1.scratch_cap = h.scratch_cap ∧ h1.res_sz = h.res_sz ∧
    h1.repr = h.repr ∧ h1.wsort = h.wsort ∧ CommitMem hp h1 h1 vs vs R m1) ?_
    (fun _ hJ1 => ca_ep_add_hdr (off := 472) (h' := h.set_arena_garbage (h.arena_garbage + gd))
      (by decide) (by cases h; rfl) h.slice_arena_garbage (h.set_arena_garbage_toBytes _) hm
      (hJ1 h m ⟨st, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩) fun m1 hm1 =>
      hJ1 (h.set_arena_garbage (h.arena_garbage + gd)) m1
        ⟨commitState_set_arena_garbage st _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm1⟩)
  intro _ h1 m1 ⟨st1, hmv1, hcv1, hal1, hsc1, hrsz1, hrep1, hws1, hm1⟩; rw [Blocks.get_here]
  refine wp_join_state0 (α := FullHdr) (fun h2 m2 =>
    CommitState F0 F_cur h0 vs0 h2 vs ∧ h2.max_vars = h.max_vars ∧ h2.cur_vars = h.cur_vars ∧
    h2.arena_len = h.arena_len ∧ h2.scratch_cap = h.scratch_cap ∧ h2.res_sz = h.res_sz ∧
    h2.repr = h.repr ∧ h2.wsort = h.wsort ∧ CommitMem hp h2 h2 vs vs R m2) ?_
    (fun _ hJ2 => ca_ep_add_hdr (off := 488) (h' := h1.set_num_irred (h1.num_irred + id))
      (by decide) (by cases h1; rfl) h1.slice_num_irred (h1.set_num_irred_toBytes _) hm1
      (hJ2 h1 m1 ⟨st1, hmv1, hcv1, hal1, hsc1, hrsz1, hrep1, hws1, hm1⟩) fun m2 hm2 =>
      hJ2 (h1.set_num_irred (h1.num_irred + id)) m2
        ⟨commitState_set_num_irred st1 _, hmv1, hcv1, hal1, hsc1, hrsz1, hrep1, hws1, hm2⟩)
  intro _ h2 m2 ⟨st2, hmv2, hcv2, hal2, hsc2, hrsz2, hrep2, hws2, hm2⟩; rw [Blocks.get_here]
  refine wp_join_state0 (α := ArrVals) (fun vs3 m3 => CommitState F0 F_cur h0 vs0 h2 vs3 ∧
    vs3.arena = vs.arena ∧ vs3.scratch_buf = vs.scratch_buf ∧ vs3.repr = vs.repr ∧
    CommitMem hp h2 h2 vs3 vs3 R m3)
    (fun _ vs3 m3 h3 => by
      rw [Blocks.get_here]
      exact hcont h2 vs3 m3 h3.1 hmv2 hcv2 hal2 hsc2 hrsz2 hrep2 h3.2.1 h3.2.2.1 h3.2.2.2.1
        h3.2.2.2.2) fun _ hJ3 => ca_fill_wsort (hws.trans hws2.symm) hFill st2 hm2
    (fun ws' m3 hlen' hm3 => hJ3 (vs.set .wsort ws') m3
      ⟨commitState_set_wsort st2 hlen', rfl, rfl, rfl, hm3⟩)
    (hJ3 vs m2 ⟨st2, rfl, rfl, rfl, hm2⟩)
public theorem epilogue_ret_true {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {m : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F1_cur : List (List Nat)} {h0 h2 : FullHdr}
    {vs0 vs2 : ArrVals} {hp : Val i64} {bk32 bk2 fvLit0 bk1 : Val i32} {bk : Nat}
    {R : Mem 64 → Prop}
    (st2 : CommitState F0 F1_cur h0 vs0 h2 vs2) (hm2 : CommitMem hp h2 h2 vs2 vs2 R m)
    (h2comm : FactorBvaCommittedOk h2 vs2 bk) (h2cv : h2.cur_vars.toNat = h0.cur_vars.toNat + 1)
    (hbk_toNat : bk32.toNat = bk) (hfv_lit : fvLit0.toNat = 2 * h0.cur_vars.toNat)
    (hQ : ∀ (ok' : Bool) (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorCommitHdr h0 cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql'
        inc' oom' bva' rsz';
      FactorHdrBounds h' → ArrLensOk h' factorCommitArrs vs' →
      (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → h'.dense_mode ≠ 0#64 →
      h0.cur_vars.toNat ≤ h'.cur_vars.toNat → h0.arena_len.toNat ≤ h'.arena_len.toNat →
      (∀ r ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      h0.trail_end.toNat ≤ h'.trail_end.toNat →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (ok' = true → h'.cur_vars.toNat = h0.cur_vars.toNat + 1 ∧
        FactorBvaCommittedOk h' vs' bk32.toNat) →
      (Eq (h'.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' → Q (ok', ()) m') :
    wp Γ Q X (cwZIdx32Ptr h2.repr fvLit0 fun v117 => .store (.var bk1) (.var v117)
      (cwB (.xor i32) (.var fvLit0) (.imm 1#32) fun v118 =>
       cwZIdx32Ptr h2.repr v118 fun v121 => .store (.var bk2) (.var v121)
       (cwFld hp 0x450#64 fun v123 => cwB (.add i64) (.var v123) (.imm 1#64) fun v124 =>
        cwSetFld hp 0x450#64 (.var v124) (.ret (.imm true, ()))))) m := by
  have h2le : 2 * h0.cur_vars.toNat + 2 ≤ vs2.repr.length :=
    (st2.lens .repr (by decide)).symm ▸ Nat.mul_succ 2 h0.cur_vars.toNat ▸
      Nat.mul_le_mul_left 2 (show h0.cur_vars.toNat + 1 ≤ h2.max_vars.toNat from
        h2cv ▸ st2.bounds.toDenseHdrBounds.cur_vars_le)
  have hfv0_lt : fvLit0.toNat < vs2.repr.length :=
    hfv_lit.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h2le
  have hfv1_lt : (fvLit0 ^^^ 1#32).toNat < vs2.repr.length :=
    (bv32_even_xor_1 hfv_lit).symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2le
  dsimp only [CommitMem] at hm2
  refine ca_zidx32_st hfv0_lt (sep_assoc (array (t := i32) h2.repr vs2.repr) (Eq (h2.At hp)) _ ▸
      ca_s2 ▸ ca_cm_hdr_repr_eq ▸ hm2) fun m1 hm1 => head_wp_xor (va := fvLit0) (vb := 1#32)
      rfl rfl <| ca_zidx32_st (by
        change (fvLit0 ^^^ 1#32).toNat < _; rw [List.length_set]; exact hfv1_lt)
      hm1 fun m2 hm2' => ?_
  have hm2_h := sep_assoc (Eq (h2.At hp)) _ _ ▸ ca_s2 ▸
    ((sep_assoc (array (t := i32) h2.repr _) (Eq (h2.At hp)) _).symm ▸ hm2')
  let rep' := (vs2.repr.set fvLit0.toNat bk1).set (fvLit0 ^^^ 1#32).toNat bk2
  refine ca_ld_hdr (off := 1104) (by decide) h2.slice_bva_cnt ⟨_, hm2_h⟩ <|
    head_wp_add (va := h2.bva_cnt) (vb := 1#64) rfl rfl <|
    ca_st_hdr (h' := h2.set_bva_cnt (h2.bva_cnt + 1#64)) (off := 1104) (by decide)
      h2.slice_bva_cnt (h2.set_bva_cnt_toBytes (h2.bva_cnt + 1#64)) hm2_h fun m3 hm3 =>
      head_wp_ret rfl <| commitState_to_Q (commitState_set_bva_cnt
        (commitState_set_repr (xs := rep') st2 (by rw [List.length_set, List.length_set]))
        (h2.bva_cnt + 1#64)) true
        (fun _ => ⟨h2cv, hbk_toNat.symm ▸
          factorBvaCommittedOk_of_pres h2comm rfl rfl rfl rfl rfl rfl rfl⟩)
        (commitMem_to_arrSet (FullHdr.CfgEq.refl _) (fun _ _ _ => rfl)
          (ca_commitMem_upd32 (tag := .repr) (xs := rep') rfl (by decide) (by
            dsimp only [CommitMem, ArrVals.set]
            exact ca_cm_hdr_repr_eq.symm ▸
              (sep_assoc (Eq ((h2.set_bva_cnt _).At hp)) _ _).symm ▸ hm3))) hQ

end LeanQbe.T.Examples.Kissat.Proofs.Factor
