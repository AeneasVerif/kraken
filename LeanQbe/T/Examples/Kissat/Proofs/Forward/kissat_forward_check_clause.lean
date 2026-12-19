/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.CheckClauseHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Forward
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_forward_check_clause`
(`Proofs.Forward.kissat_forward_check_clause`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 0. Pure `Nat`, `BitVec`, Separation & Direct-`wp` Memory Micro-Kit -/

private theorem cc_eq_of_le_nlt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm h1 (Nat.le_of_not_lt h2)
private theorem cc_sub_succ_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem cc_lit_lt_2mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) : l < 2 * mv :=
  Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)
private theorem cc_2u1_lt_4mv {u cv mv : Nat} (hu : u < 2 * cv) (hcv : cv ≤ mv) :
    2 * u + 1 < 4 * mv := by
  have h1 : 2 * (u + 1) ≤ 2 * (2 * mv) :=
    Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.succ_le_of_lt hu) (Nat.mul_le_mul_left 2 hcv))
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * u + 1)) h1
private theorem cc_2cv_lt32 {cv mv : Nat} (hcv : cv ≤ mv) (hmv : mv < 2 * dimacsBound) :
    2 * cv < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv)
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv (by decide : 0 < 2)) (by decide))
private theorem cc_add1_32 {x : BitVec 32} {n mv : Nat} (hx : x.toNat < n) (hn : n ≤ mv)
    (hmv : mv < 2 * dimacsBound) : (x + 1#32).toNat = x.toNat + 1 :=
  Common.bv32_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hx hn))
    (Nat.lt_trans (Nat.succ_lt_succ hmv) (by decide : 2 * dimacsBound + 1 < 2 ^ 32)))
private theorem cc_bv_add_sub_cancel {n : Nat} (a b : BitVec n) : a + b - b = a := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self,
    BitVec.add_zero]
private theorem cc_add1_eq {a b : BitVec 32} (h : a + 1#32 = b + 1#32) : a = b := by
  have h1 := congrArg (· - 1#32) h; rwa [cc_bv_add_sub_cancel, cc_bv_add_sub_cancel] at h1
private theorem cc_cref_k_lt {c k al cap len : Nat} (hk : k < 3) (h3 : c + 3 ≤ al)
    (hal : al ≤ cap) (hlen : len = cap) : c + k < len :=
  hlen.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk c) (Nat.le_trans h3 hal)
private theorem cc_cref3_i_lt {c sz i len : Nat} (hi : i < sz) (hbd : c + 3 + sz ≤ len) :
    c + 3 + i < len := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (c + 3)) hbd
private theorem cc_c3i_eq (c i : Nat) : c + 3 + i = c + i + 3 := Nat.add_right_comm c 3 i
private theorem cc_cref_sz_m1_lt {c sz len : Nat} (h3 : 3 ≤ sz) (hbd : c + 3 + sz ≤ len) :
    c + 3 + sz - 1 < len :=
  Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide : 0 < 3) h3)
    (Nat.le_add_left sz (c + 3))) (by decide)) hbd
private theorem cc_cref_sz_m1_ge {c sz : Nat} (h3 : 3 ≤ sz) : c + 3 + 2 ≤ c + 3 + sz - 1 :=
  Nat.le_sub_of_add_le (Nat.add_le_add_left h3 (c + 3))
private theorem cc_ge2_of_ne01 {n : Nat} (h0 : n ≠ 0) (h1 : n ≠ 1) : 2 ≤ n := by
  cases n with
  | zero => exact absurd rfl h0
  | succ k => cases k with
    | zero => exact absurd rfl h1
    | succ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
private theorem cc_ge3_of_ge2_ne2 {n : Nat} (h2 : 2 ≤ n) (hne : n ≠ 2) : 3 ≤ n :=
  Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h2 hne.symm)
private theorem cc_drop_fl_lt {d : BitVec 32} {cv mv : Nat}
    (hd : d.toNat < 2 * cv) (hcv : cv ≤ mv) : (d >>> (1 : Nat)).toNat < mv := by
  rw [Common.bv32_shr1_toNat]; exact Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hd) hcv
private theorem cc_drop_v0_lt {d : BitVec 32} {cv mv : Nat}
    (hd : d.toNat < 2 * cv) (hcv : cv ≤ mv) (hmv : mv < 2 * dimacsBound) :
    ((d >>> (1 : Nat)) <<< (1 : Nat)).toNat < 2 * mv := by
  have hfl := cc_drop_fl_lt hd hcv
  have h2lt : 2 * (d >>> (1 : Nat)).toNat < 2 ^ 32 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hfl (by decide))
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv (by decide)) (by decide))
  rw [Common.bv32_shl1_nat_toNat h2lt]; exact Nat.mul_lt_mul_of_pos_left hfl (by decide)
private theorem cc_take2_eq {α : Type _} {xs : List α} (h0 : 0 < xs.length) (h1 : 1 < xs.length) :
    xs.take 2 = [xs[0]'h0, xs[1]'h1] := by
  cases xs with
  | nil => exact absurd h0 (Nat.not_lt_zero _)
  | cons a t => cases t with | nil => exact absurd h1 (Nat.lt_irrefl 1) | cons b _ => rfl
private theorem cc_set2_ne {α : Type _} {xs : List α} {a b i : Nat} {va vb : α}
    (ha : a ≠ i) (hb : b ≠ i) : ((xs.set a va).set b vb)[i]? = xs[i]? := by
  rw [List.getElem?_set_ne hb, List.getElem?_set_ne ha]
private theorem cc_lit_at_c3i {F_cur : List (List Nat)} {cv al cref i sz : Nat}
    {ar : List (BitVec 32)} (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar)
    (href : cref ∈ arenaClauseRefs ar al) (hng : arenaClauseGarb ar cref = false)
    (hsz : arenaClauseSize ar cref = sz) (hbd : cref + 3 + sz ≤ ar.length) (hi : i < sz) :
    (arenaClauseLits ar cref)[i]'(by rw [arenaClauseLits_length (hsz.symm ▸ hbd), hsz]; exact hi)
      = (ar[cref + 3 + i]'(cc_cref3_i_lt hi hbd)).toNat ∧
    (ar[cref + 3 + i]'(cc_cref3_i_lt hi hbd)).toNat < 2 * cv := by
  obtain ⟨_, hli0, hget, _, hlt⟩ := cc_lit_at hal ha href hng hsz hi
  have heq : ar[cref + 3 + i]'(cc_cref3_i_lt hi hbd) = ar[cref + i + 3]'hli0 := by
    congr 1; exact cc_c3i_eq cref i
  exact ⟨hget.trans (congrArg BitVec.toNat heq.symm), heq.symm ▸ hlt⟩
private theorem cc_ofNat64_sw32 (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Common.bv32_setWidth64_toNat,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))])
private theorem cc_addr_mul4 (base : BitVec 64) {x : BitVec 64} {n : Nat}
    (hx : x = BitVec.ofNat 64 n) : base + x * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  congr 1; rw [hx]; change BitVec.ofNat 64 n * BitVec.ofNat 64 4 = BitVec.ofNat 64 (4 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]
private theorem cc_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  cc_addr_mul4 base (cc_ofNat64_sw32 idx).symm
private theorem cc_addr_u32_off (base : BitVec 64) (idx : BitVec 32) (k : Nat) :
    base + (idx.setWidth 64 + BitVec.ofNat 64 k) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (idx.toNat + k)) :=
  cc_addr_mul4 base (by rw [BitVec.ofNat_add, cc_ofNat64_sw32])
private theorem cc_addr_c3i (base : BitVec 64) (c i : BitVec 32) :
    base + (c.setWidth 64 + 3#64 + i.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (c.toNat + 3 + i.toNat)) :=
  cc_addr_mul4 base (by rw [BitVec.ofNat_add, BitVec.ofNat_add, cc_ofNat64_sw32, cc_ofNat64_sw32])
private theorem cc_addr_c3szm1 (base : BitVec 64) (c sz : BitVec 32) :
    base + (c.setWidth 64 + 3#64 + sz.setWidth 64 - 1#64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (c.toNat + 3 + sz.toNat - 1)) :=
  cc_addr_mul4 base (by
    have h1 : 1 ≤ c.toNat + 3 + sz.toNat :=
      Nat.le_trans (by decide) (Nat.le_trans (Nat.le_add_left 3 c.toNat) (Nat.le_add_right _ _))
    rw [← cc_ofNat64_sw32, ← cc_ofNat64_sw32, show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.sub_add_cancel h1, BitVec.ofNat_add]
    exact cc_bv_add_sub_cancel _ 1#64)
private theorem cc_addr_u8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) := by
  congr 1; rw [show i8.bytes = 1 from rfl, Nat.one_mul, cc_ofNat64_sw32]
private theorem cc_addr_wv_sz (base : BitVec 64) (u : BitVec 32) :
    base + ((u.setWidth 64 <<< (1 : Nat)) + 1#64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (2 * u.toNat + 1)) :=
  cc_addr_mul4 base (by
    have hshl : (u.setWidth 64 <<< (1 : Nat)) = BitVec.ofNat 64 (2 * u.toNat) :=
      BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_shiftLeft, Common.bv32_setWidth64_toNat, Nat.shiftLeft_eq, Nat.pow_one,
          Nat.mul_comm, BitVec.toNat_ofNat])
    rw [hshl, BitVec.ofNat_add])

section SepAndMemKit
variable {A B C D E F G H I J R : Mem 64 → Prop} {m : Mem 64}
private theorem sep_r (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rw [← sep_assoc]; exact h
private theorem sep_l (h : (A ⋆ (B ⋆ C)) m) : ((A ⋆ B) ⋆ C) m := by rw [sep_assoc]; exact h
private theorem sep_r2 (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem sep_r3 (h : (A ⋆ (B ⋆ (C ⋆ R))) m) : (C ⋆ (A ⋆ (B ⋆ R))) m :=
  sep_r2 (sep_mono_r (fun _ => sep_r2) h)
private theorem sep_u3 (h : (C ⋆ (A ⋆ (B ⋆ R))) m) : (A ⋆ (B ⋆ (C ⋆ R))) m :=
  sep_mono_r (fun _ => sep_r2) (sep_r2 h)
private theorem sep_r4 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m :=
  sep_r2 (sep_mono_r (fun _ => sep_r3) h)
private theorem sep_u4 (h : (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m :=
  sep_mono_r (fun _ => sep_u3) (sep_r2 h)
private theorem sep_r5 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m) :
    (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m := sep_r2 (sep_mono_r (fun _ => sep_r4) h)
private theorem sep_u5 (h : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m := sep_mono_r (fun _ => sep_u4) (sep_r2 h)
private theorem sep_r6 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ R)))))) m) :
    (F ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R)))))) m := sep_r2 (sep_mono_r (fun _ => sep_r5) h)
private theorem sep_r7 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ R))))))) m) :
    (G ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ R))))))) m := sep_r2 (sep_mono_r (fun _ => sep_r6) h)
private theorem sep_m2 (h : (A ⋆ (B ⋆ (C ⋆ R))) m) : (A ⋆ (C ⋆ (B ⋆ R))) m :=
  sep_mono_r (fun _ => sep_r2) h
private theorem sep_ra10 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ (I ⋆ J))))))))) m :=
  sep_r (sep_r (sep_r (sep_r (sep_r (sep_r (sep_r (sep_r h)))))))
private theorem sep_la10 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ (I ⋆ J))))))))) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J) m :=
  sep_l (sep_l (sep_l (sep_l (sep_l (sep_l (sep_l (sep_l h)))))))
private theorem sep_body_to_df (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m) :
    (C ⋆ (E ⋆ (A ⋆ (B ⋆ (D ⋆ R))))) m := sep_mono_r (fun _ => sep_r4) (sep_r3 h)
private theorem sep_body_of_df (h : (C ⋆ (E ⋆ (A ⋆ (B ⋆ (D ⋆ R))))) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m := sep_u3 (sep_mono_r (fun _ => sep_u4) h)
private theorem sep_body_to_fl (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ R))))))) m) :
    (B ⋆ (C ⋆ (G ⋆ (A ⋆ (D ⋆ (E ⋆ (F ⋆ R))))))) m :=
  sep_mono_r (fun _ h1 => sep_mono_r (fun _ => sep_r5) (sep_r2 h1)) (sep_r2 h)
private theorem sep_body_of_fl (h : (B ⋆ (C ⋆ (G ⋆ (A ⋆ (D ⋆ (E ⋆ (F ⋆ R))))))) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ R))))))) m :=
  sep_r2 (sep_mono_r (fun _ h1 => sep_r2 (sep_mono_r (fun _ => sep_u5) h1)) h)
private theorem sep_body_to_lmc (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) :
    (B ⋆ (D ⋆ (A ⋆ (C ⋆ R)))) m := sep_mono_r (fun _ => sep_r3) (sep_r2 h)
private theorem sep_body_of_lmc (h : (B ⋆ (D ⋆ (A ⋆ (C ⋆ R)))) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m := sep_r2 (sep_mono_r (fun _ => sep_u3) h)
private theorem sep_body_to_mr
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ (I ⋆ R))))))))) m) :
    (A ⋆ B ⋆ C ⋆ E ⋆ I ⋆ (D ⋆ (F ⋆ (G ⋆ (H ⋆ R))))) m :=
  sep_l (sep_l (sep_l (sep_l (sep_mono_r (fun _ h1 => sep_mono_r (fun _ h2 =>
    sep_mono_r (fun _ h3 => sep_mono_r (fun _ => sep_r5) (sep_r2 h3)) h2) h1) h))))
private theorem sep_mr_to_dec (h : (A ⋆ B ⋆ C ⋆ E ⋆ I ⋆ R) m) :
    (A ⋆ I ⋆ (B ⋆ (C ⋆ (E ⋆ R)))) m :=
  sep_l (sep_mono_r (fun _ => sep_r4) (sep_r (sep_r (sep_r (sep_r h)))))
private theorem sep_dec_to_body
    (h : (A ⋆ I ⋆ (B ⋆ (C ⋆ (E ⋆ (D ⋆ (F ⋆ (G ⋆ (H ⋆ R)))))))) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ (I ⋆ R))))))))) m :=
  sep_mono_r (fun _ h1 => sep_mono_r (fun _ h2 => sep_mono_r (fun _ h3 =>
    sep_r2 (sep_mono_r (fun _ => sep_u5) h3)) h2) (sep_u4 h1)) (sep_r h)
private theorem cc_ld_hdr {h : FullHdr} {hp val : BitVec 64} {off : Nat} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : (Eq (h.At hp) ⋆ R) m) :
    loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact loadVal_cell64 hm1
private theorem cc_st_hdr {h h' : FullHdr} {hp v0 v : BitVec 64} {off : Nat} {K : Mem 64 → Prop}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → K m') :
    storeOk m i64 (hp + BitVec.ofNat 64 off) ∧ K (storeMem m i64 (hp + BitVec.ofNat 64 off) v) := by
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  have hs := store_cell64 v hm1
  refine ⟨hs.1, hk _ ?_⟩; show (bytes hp h'.toBytes ⋆ R) _
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hs.2
private theorem cc_ld_ar {t : Ty} {base addr : BitVec 64} {xs : List (Val t)} {n : Nat}
    (hb : t.bytes ≤ 2 ^ 64) (heq : addr = base + BitVec.ofNat 64 (t.bytes * n))
    (hlt : n < xs.length) (hm : (array (t := t) base xs ⋆ R) m) :
    loadVal m t addr = some (xs[n]'hlt) := heq ▸ loadVal_array hb hlt hm
private theorem cc_st_ar {t : Ty} {base addr : BitVec 64} {xs : List (Val t)} {n : Nat}
    {v : Val t} {K : Mem 64 → Prop} (hb : t.bytes ≤ 2 ^ 64)
    (heq : addr = base + BitVec.ofNat 64 (t.bytes * n)) (hlt : n < xs.length)
    (hm : (array (t := t) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := t) base (xs.set n v) ⋆ R) m' → K m') :
    storeOk m t addr ∧ K (storeMem m t addr v) :=
  have hs := store_array v hb hlt hm; ⟨heq ▸ hs.1, hk _ (heq ▸ hs.2)⟩
private theorem cc_eq_t {n : Nat} {a b : BitVec n} (h : (a == b) = true) : a = b := beq_iff_eq.mp h
private theorem cc_eq_f {n : Nat} {a b : BitVec n} (h : (a == b) = false) : a ≠ b :=
  beq_eq_false_iff_ne.mp h
private theorem cc_ne_t {n : Nat} {a b : BitVec n} (h : (a != b) = true) : a ≠ b := bne_iff_ne.mp h
private theorem cc_ne_f {n : Nat} {a b : BitVec n} (h : (a != b) = false) : a = b :=
  bne_eq_false_iff_eq.mp h
private theorem cc_ult_t {n : Nat} {a b : BitVec n} (h : a.ult b = true) : a.toNat < b.toNat :=
  of_decide_eq_true h
private theorem cc_ult_f {n : Nat} {a b : BitVec n} (h : a.ult b = false) : ¬ a.toNat < b.toNat :=
  of_decide_eq_false h
private theorem cc_ule_t {n : Nat} {a b : BitVec n} (h : a.ule b = true) : a.toNat ≤ b.toNat :=
  of_decide_eq_true h
private theorem cc_ule_f {n : Nat} {a b : BitVec n} (h : a.ule b = false) : ¬ a.toNat ≤ b.toNat :=
  of_decide_eq_false h
private theorem cc_sgn0_eq_t {x : BitVec 8} (h : (x.signExtend 32 == 0#32) = true) : x = 0#8 :=
  Common.bv8_sext32_eq0_of_eq0 (beq_iff_eq.mp h)
private theorem cc_sgn0_eq_f {x : BitVec 8} (h : (x.signExtend 32 == 0#32) = false) : x ≠ 0#8 :=
  fun h0 => by rw [h0] at h; cases h
private theorem cc_sgn0_sgt_f {x : BitVec 8} (h : (0#32).slt (x.signExtend 32) = false) :
    x ≠ 1#8 := fun h1 => by rw [h1] at h; cases h
end SepAndMemKit

/-! ## 1. Pure, `ArrVals`, Balanced Invariants & Retire Sub-Proofs -/

private theorem cc_arrLensOk_set {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {tag : ArrayFieldTag} {xs : List (Val tag.elemTy)}
    (hlen : ArrLensOk h as vs) (hxs : xs.length = expectedArrLen h tag) :
    ArrLensOk h as (vs.set tag xs) := fun a ha => by
  by_cases heq : a = tag
  · subst heq; rw [ArrVals.get_set_self]; exact hxs
  · rw [ArrVals.get_set_ne vs heq]; exact hlen a ha
private theorem cc_set_out {vs : ArrVals} {sub : List ArrayFieldTag} (tag : ArrayFieldTag)
    (htag : tag ∈ sub) (xs : List (Val tag.elemTy)) :
    ∀ a, a ∉ sub → (vs.set tag xs) a = vs a := fun a ha =>
  ArrVals.get_set_ne vs (fun heq => ha (by subst heq; exact htag)) xs
private theorem cc_set_out2 {vs : ArrVals} {sub : List ArrayFieldTag} (t1 t2 : ArrayFieldTag)
    (h1 : t1 ∈ sub) (h2 : t2 ∈ sub) (x1 : List (Val t1.elemTy)) (x2 : List (Val t2.elemTy)) :
    ∀ a, a ∉ sub → ((vs.set t1 x1).set t2 x2) a = vs a := fun a ha =>
  (cc_set_out t2 h2 x2 a ha).trans (cc_set_out t1 h1 x1 a ha)
private theorem cc_set_out3 {vs : ArrVals} {sub : List ArrayFieldTag} (t1 t2 t3 : ArrayFieldTag)
    (h1 : t1 ∈ sub) (h2 : t2 ∈ sub) (h3 : t3 ∈ sub)
    (x1 : List (Val t1.elemTy)) (x2 : List (Val t2.elemTy)) (x3 : List (Val t3.elemTy)) :
    ∀ a, a ∉ sub → (((vs.set t1 x1).set t2 x2).set t3 x3) a = vs a := fun a ha =>
  (cc_set_out t3 h3 x3 a ha).trans (cc_set_out2 t1 t2 h1 h2 x1 x2 a ha)
private theorem set_ag_fsc_self (h : FullHdr) (ag : BitVec 64) :
    (h.set_arena_garbage ag).set_fwd_sub_cnt h.fwd_sub_cnt = h.set_arena_garbage ag := rfl
private theorem cc_filter_false_entails {F_cur : List (List Nat)} {cl : List Nat} {p : Nat → Bool}
    (hcl : (cnfOfClauses F_cur).EntailsClause (cnfClause cl))
    (hfalse : ∀ l ∈ cl, p l = false →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause (cl.filter p)) := by
  rw [CNF.entails_clause_def]; intro α hα
  have s1 := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hcl α hα)
  rw [← clauseEvalVal_iff]; simp only [clauseEvalVal, List.any_eq_true] at s1 ⊢
  obtain ⟨l, hl, hsl⟩ := s1
  by_cases hpl : p l = true
  · exact ⟨l, List.mem_filter.mpr ⟨hl, hpl⟩, hsl⟩
  · exfalso
    have sn := (clauseEvalVal_iff α _).mpr
      (CNF.entails_clause_def.mp (hfalse l hl (Bool.eq_false_iff.mpr hpl)) α hα)
    simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at sn
    have hnl : evalLitVal α (l ^^^ 1) = !(evalLitVal α l) := by
      simpa [litNeg] using evalLitVal_litNeg α l
    rw [hnl, hsl] at sn; exact Bool.noConfusion sn
private theorem cc_vals_eq0_false_sound {F_cur : List (List Nat)} {cv : Nat}
    {vals : List (BitVec 8)} {l : Nat} (hvs : Level0ValsSound F_cur cv vals) (hl_lt : l < 2 * cv)
    (hne1 : vals[l]?.getD 0#8 ≠ 1#8) (hf : (vals[l]?.getD 0#8 == 0#8) = false) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]) := by
  rcases hvs.domain l hl_lt with h0 | h1 | hff
  · rw [h0] at hf; exact Bool.noConfusion hf
  · exact absurd h1 hne1
  · exact hvs.false_sound l hl_lt hff
private theorem cc_unass_filter_comm {C : List Nat} {drop : Nat} {vals : List (BitVec 8)} :
    (C.filter (· != drop)).filter (fun l => vals[l]?.getD 0#8 == 0#8) =
    (C.filter (fun l => vals[l]?.getD 0#8 == 0#8)).filter (· != drop) := by
  rw [List.filter_filter, List.filter_filter]; congr 1; funext l; exact Bool.and_comm _ _
private theorem list_nodup_of_map {α β : Type _} (f : α → β) {l : List α}
    (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 (List.mem_map.mpr ⟨a, ha, rfl⟩), ih h.2⟩
private theorem cc_xor_pair_other {a b : Nat} {d rem : BitVec 32}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hmem : d.toNat = a ∨ d.toNat = b)
    (hrem : rem = (BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b) ^^^ d) :
    (d.toNat = a ∧ rem.toNat = b) ∨ (d.toNat = b ∧ rem.toNat = a) := by
  rcases hmem with ha_eq | hb_eq
  · refine Or.inl ⟨ha_eq, ?_⟩
    have hd : d = BitVec.ofNat 32 a := by rw [← ha_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hrem, hd, BitVec.xor_comm (BitVec.ofNat 32 a), BitVec.xor_assoc,
      BitVec.xor_self, BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  · refine Or.inr ⟨hb_eq, ?_⟩
    have hd : d = BitVec.ofNat 32 b := by rw [← hb_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hrem, hd, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
private noncomputable def mergeDenseUnit (vs_old vs_new : ArrVals) : ArrVals :=
  ArrVals.ofFn fun a => if a ∈ denseUnitArrs then vs_new a else vs_old a
private def CcPostQ (F : FwdExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (refs0 : List Nat) (gu23 : Option (BitVec 32))
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    CcStateOk F0 F_cur h0 refs0 gu23 h' vs' → (ok = false → F0.Unsat) →
    CcMem F hp h' vs' R m' → Q (ok, ()) m'
private def CcNoLmOk (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 : FullHdr) (refs0 : List Nat)
    (gu23 : Option (BitVec 32)) (h : FullHdr) (vs : ArrVals) : Prop :=
  ((ForwardDenseFrame h0 h ∧ DenseHdrBounds h) ∧ (ArrLensOk h checkClauseArrs vs ∧
    CoreWitnessInv F0 F_cur h vs)) ∧
  ((ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      arenaClauseRefs vs.arena h.arena_len.toNat = refs0) ∧
    vs.glue_used[23]? = gu23)
private def CcBodyMemR (F : FwdExtraFrame) (hp : BitVec 64) (h0 h : FullHdr)
    (ar fl wv tmp : List (BitVec 32)) (vals lm : List (BitVec 8))
    (vsR : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array (t := i32) h0.arena ar ⋆ (array (t := i8) h0.values vals ⋆
    (array (t := i8) h0.lit_mark lm ⋆ (array (t := i32) h0.flags fl ⋆
      (array (t := i32) h0.watch_vec wv ⋆ (array (t := i32) h0.tmp_lits tmp ⋆
        (ArrSet h0 ccBodyRest vsR ⋆ (F hp h ⋆ R))))))))) m
private def CcWvOccInv (F : FwdExtraFrame) (hp : BitVec 64) (hf h2 : FullHdr) (vs2 : ArrVals)
    (R : Mem 64 → Prop) (occ_x : List (BitVec 32)) (mx : Mem 64) : Prop :=
  occ_x.length = 2 * hf.max_vars.toNat ∧
  (Eq (h2.At hp) ⋆ (array (t := i32) h2.watch_vec vs2.watch_vec ⋆
    (array (t := i32) h2.work_stk2 occ_x ⋆
      (ArrSet h2 (checkClauseArrs.filter (· ∉ ccWvOccArrs)) vs2 ⋆ (F hp h2 ⋆ R))))) mx

section StateHelpers
variable {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
variable {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals}
variable {R : Mem 64 → Prop} {m : Mem 64}
private theorem cc_carve_bodyR (hcfg : h0.CfgEq h) (hm : CcMem F hp h vs R m) :
    CcBodyMemR F hp h0 h vs.arena vs.flags vs.watch_vec vs.tmp_lits vs.values vs.lit_mark
      vs R m := sep_ra10 (cc_carve_body hcfg hm)
private theorem cc_uncarve_bodyR_mod {vs' : ArrVals} (hcfg : h0.CfgEq h)
    (hout : ∀ a, a ∉ ccBodyArrs → vs' a = vs a)
    (hm : CcBodyMemR F hp h0 h vs'.arena vs'.flags vs'.watch_vec vs'.tmp_lits vs'.values
      vs'.lit_mark vs R m) : CcMem F hp h vs' R m :=
  cc_uncarve_body_mod hcfg hout (sep_la10 hm)
private theorem cc_b_ld_hdr {ar fl wv tmp : List (BitVec 32)} {vals lm : List (BitVec 8)}
    {val : BitVec 64} {off : Nat} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : CcBodyMemR F hp h0 h ar fl wv tmp vals lm vs R m) :
    loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := cc_ld_hdr hoff hslice hm
private theorem cc_b_st_hdr (hF : FwdFrameOk F) {h' : FullHdr} {ar fl wv tmp : List (BitVec 32)}
    {vals lm : List (BitVec 8)} {v0 v : BitVec 64} {off : Nat} {K : Mem 64 → Prop}
    (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hfr : DenseHdrFrame h h')
    (hm : CcBodyMemR F hp h0 h ar fl wv tmp vals lm vs R m)
    (hk : ∀ m', CcBodyMemR F hp h0 h' ar fl wv tmp vals lm vs R m' → K m') :
    storeOk m i64 (hp + BitVec.ofNat 64 off) ∧ K (storeMem m i64 (hp + BitVec.ofNat 64 off) v) :=
  cc_st_hdr hoff hslice hupd hm fun m' hm' => hk m' (by
    unfold CcBodyMemR; rw [← hF hp h h' hfr]; exact hm')
private theorem cc_b_ld_ar {ar fl wv tmp : List (BitVec 32)} {vals lm : List (BitVec 8)}
    {addr : BitVec 64} {n : Nat} (heq : addr = h0.arena + BitVec.ofNat 64 (i32.bytes * n))
    (hlt : n < ar.length) (hm : CcBodyMemR F hp h0 h ar fl wv tmp vals lm vs R m) :
    loadVal m i32 addr = some (ar[n]'hlt) := cc_ld_ar (by decide) heq hlt (sep_r2 hm)
private theorem cc_b_st_ar {ar fl wv tmp : List (BitVec 32)} {vals lm : List (BitVec 8)}
    {addr : BitVec 64} {n : Nat} {v : BitVec 32} {K : Mem 64 → Prop}
    (heq : addr = h0.arena + BitVec.ofNat 64 (i32.bytes * n)) (hlt : n < ar.length)
    (hm : CcBodyMemR F hp h0 h ar fl wv tmp vals lm vs R m)
    (hk : ∀ m', CcBodyMemR F hp h0 h (ar.set n v) fl wv tmp vals lm vs R m' → K m') :
    storeOk m i32 addr ∧ K (storeMem m i32 addr v) :=
  cc_st_ar (by decide) heq hlt (sep_r2 hm) fun m' hm' => hk m' (sep_r2 hm')
private theorem cc_b_ld_vals {ar fl wv tmp : List (BitVec 32)} {vals lm : List (BitVec 8)}
    {addr : BitVec 64} {n : Nat} (heq : addr = h0.values + BitVec.ofNat 64 (i8.bytes * n))
    (hlt : n < vals.length) (hm : CcBodyMemR F hp h0 h ar fl wv tmp vals lm vs R m) :
    loadVal m i8 addr = some (vals[n]'hlt) := cc_ld_ar (by decide) heq hlt (sep_r3 hm)
private theorem cc_b_ld_wv {ar fl wv tmp : List (BitVec 32)} {vals lm : List (BitVec 8)}
    {addr : BitVec 64} {n : Nat} (hcfg : h0.CfgEq h)
    (heq : addr = h.watch_vec + BitVec.ofNat 64 (i32.bytes * n)) (hlt : n < wv.length)
    (hm : CcBodyMemR F hp h0 h ar fl wv tmp vals lm vs R m) :
    loadVal m i32 addr = some (wv[n]'hlt) :=
  cc_ld_ar (by decide)
    (heq.trans (congrArg (· + BitVec.ofNat 64 (i32.bytes * n))
      (congrArg FullHdrCfg.watch_vec hcfg)))
    hlt (sep_r6 hm)
private theorem cc_b_ld_tmp {ar fl wv tmp : List (BitVec 32)} {vals lm : List (BitVec 8)}
    {addr : BitVec 64} {n : Nat} (heq : addr = h0.tmp_lits + BitVec.ofNat 64 (i32.bytes * n))
    (hlt : n < tmp.length) (hm : CcBodyMemR F hp h0 h ar fl wv tmp vals lm vs R m) :
    loadVal m i32 addr = some (tmp[n]'hlt) := cc_ld_ar (by decide) heq hlt (sep_r7 hm)
private theorem cc_mem_upd_hdr (hF : FwdFrameOk F) (h : FullHdr) {h' : FullHdr}
    (hfr : DenseHdrFrame h h')
    (hm : (Eq (h'.At hp) ⋆ (ArrSet h checkClauseArrs vs ⋆ (F hp h ⋆ R))) m) :
    CcMem F hp h' vs R m := by
  unfold CcMem; rw [← ArrSet.congr_hdr hfr.cfg, ← hF hp h h' hfr]; exact sep_l (sep_l hm)
private theorem cc_mem_inc_hdr {Γ : Env} {Q : Post [.bool]} {X : XPost} (hF : FwdFrameOk F)
    {h' : FullHdr} {v0 : BitVec 64} {off : Nat} {k : Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hfr : DenseHdrFrame h h') (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 (v0 + 1#64).toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : CcMem F hp h vs R m) (hk : ∀ m', CcMem F hp h' vs R m' → wp Γ Q X k m') :
    wp Γ Q X (ccQA64 (.var hp) (.imm (Int.ofNat off)) fun p => .load i64 (.var p.1) fun ld =>
      ccQA64 (.var ld) (.imm 1) fun p => ccQA64 (.var hp) (.imm (Int.ofNat off)) fun p1 =>
      .store (.var p.1) (.var p1.1) k) m :=
  ⟨v0, cc_ld_hdr hoff hslice (sep_r (sep_r hm)),
    cc_st_hdr hoff hslice hupd (sep_r (sep_r hm)) fun m' hm' =>
      hk m' (cc_mem_upd_hdr hF h hfr hm')⟩
private theorem cc_spec_to_framed {a m Q X} (hpre : forwardCheckClauseSpec a m Q X) :
    forwardCheckClauseSpecWith fwdEmpFrame a m Q X :=
  Exists.imp (fun _ => Exists.imp fun _ => Exists.imp fun _ => Exists.imp fun _ =>
    Exists.imp fun _ => And.imp_right <| And.imp_right <| And.imp_right <| And.imp_right <|
    And.imp_right <| And.imp_right <| And.imp_right <| And.imp_right <|
    And.imp (fun hm => by unfold fwdEmpFrame; rw [sep_emp]; exact hm)
      (fun hQ ok h' vs' m' hfr hb' hlen' hw' hlm' hnd' hrefs' huns hgu23' hm' =>
        hQ ok h' vs' m' hfr hb' hlen' hw' hlm' hnd' hrefs' huns hgu23'
          (by unfold fwdEmpFrame at hm'; rwa [sep_emp] at hm'))) hpre
private theorem cc_set_fl_gu_ok {fl' gu' : List (BitVec 32)}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    (hfl : fl'.length = h.max_vars.toNat) (hgu : gu'.length = 64) (hgu23' : gu'[23]? = gu23) :
    CcStateOk F0 F_cur h0 refs0 gu23 h ((vs.set .flags fl').set .glue_used gu') :=
  ⟨hok.1, hok.2.1, cc_arrLensOk_set (cc_arrLensOk_set hok.2.2.1 hfl) hgu,
    coreWitnessInv_congr hok.2.2.2.1 rfl rfl rfl rfl rfl rfl hok.2.2.2.1.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hok.2.2.2.2.1, hok.2.2.2.2.2.1, hok.2.2.2.2.2.2.1, hgu23'⟩
private theorem cc_set_fl_tmp_ok {fl' tmp' : List (BitVec 32)}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    (hfl : fl'.length = h.max_vars.toNat) (htmp : tmp'.length = h.max_vars.toNat) :
    CcStateOk F0 F_cur h0 refs0 gu23 h ((vs.set .flags fl').set .tmp_lits tmp') :=
  ⟨hok.1, hok.2.1, cc_arrLensOk_set (cc_arrLensOk_set hok.2.2.1 hfl) htmp,
    coreWitnessInv_congr hok.2.2.2.1 rfl rfl rfl rfl rfl rfl hok.2.2.2.1.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hok.2.2.2.2.1, hok.2.2.2.2.2.1, hok.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2⟩
private theorem cc_set_occ_ok' {occ' : List (BitVec 32)}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs) (hocc : occ'.length = 2 * h.max_vars.toNat) :
    CcStateOk F0 F_cur h0 refs0 gu23 h (vs.set .work_stk2 occ') :=
  ⟨hok.1, hok.2.1, cc_arrLensOk_set hok.2.2.1 hocc,
    coreWitnessInv_congr hok.2.2.2.1 rfl rfl rfl rfl rfl rfl hok.2.2.2.1.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hok.2.2.2.2.1, hok.2.2.2.2.2.1, hok.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2⟩
private theorem cc_flush_merge_ok {h' : FullHdr} {vs' : ArrVals} {m' : Mem 64}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs) (hpfr : DenseFlushFrame h h' vs vs')
    (hb' : DenseHdrBounds h') (hlen' : ArrLensOk h' denseUnitArrs vs')
    (hw' : CoreWitnessInv F0 F_cur h' vs') (hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hl0' : h'.cur_level = 0#64)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' denseUnitArrs vs' ⋆ F hp h' ⋆
      (ArrSet h (checkClauseArrs.filter (· ∉ denseUnitArrs)) vs ⋆ R)) m') :
    CcStateOk F0 F_cur h0 refs0 gu23 h' (mergeDenseUnit vs vs') ∧
    CcMem F hp h' (mergeDenseUnit vs vs') R m' := by
  let vsm := mergeDenseUnit vs vs'
  have hin : ∀ a ∈ denseUnitArrs, vsm a = vs' a := fun a ha => by
    dsimp only [vsm, mergeDenseUnit]; rw [ArrVals.coe_eq_get, ArrVals.get_ofFn_get, ite_eq_left ha]
  have hout : ∀ a, a ∉ denseUnitArrs → vsm a = vs a := fun a ha => by
    dsimp only [vsm, mergeDenseUnit]; rw [ArrVals.coe_eq_get, ArrVals.get_ofFn_get, ite_eq_right ha]
  have hwm : CoreWitnessInv F0 F_cur h' vsm :=
    coreWitnessInv_congr (h' := h') (vs' := vsm) hw' rfl rfl rfl rfl rfl rfl
      hw'.inconsistent_sound (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .arena (by decide)) (hin .watch_vec (by decide))
      (hin .watch_stk (by decide))
  have har_m : vsm.arena = vs'.arena := hin .arena (by decide)
  exact ⟨cc_flush_post hok ⟨hpfr.hdr, hpfr.arena_len, hpfr.first_reducible, hpfr.wlen, hpfr.fuel,
      hpfr.dense_mode, har_m.symm ▸ hpfr.arena_refs⟩ hb'
      (fun a ha => by rw [hin a ha]; exact hlen' a ha) hwm (har_m.symm ▸ hnd') hl0' hout,
    cc_uncarve_sub denseUnitArrs_subset_checkClauseArrs denseUnitArrs_nodup_cc
      hpfr.hdr.cfg hout ((ArrSet.congr_vals hin) ▸ hm')⟩
private theorem cc_ok_to_nolm (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs) :
    CcNoLmOk F0 F_cur h0 refs0 gu23 h vs :=
  ⟨⟨⟨hok.1, hok.2.1⟩, hok.2.2.1, hok.2.2.2.1⟩, ⟨hok.2.2.2.2.2.1, hok.2.2.2.2.2.2.1⟩,
    hok.2.2.2.2.2.2.2⟩
private theorem cc_nolm_to_ok (hok : CcNoLmOk F0 F_cur h0 refs0 gu23 h vs)
    (hlm : LitMarksClear h.max_vars.toNat vs.lit_mark) : CcStateOk F0 F_cur h0 refs0 gu23 h vs :=
  ⟨hok.1.1.1, hok.1.1.2, hok.1.2.1, hok.1.2.2, hlm, hok.2.1.1, hok.2.1.2, hok.2.2⟩
private theorem cc_nolm_set_lm {lm : List (BitVec 8)} (hok : CcNoLmOk F0 F_cur h0 refs0 gu23 h vs)
    (hlm : lm.length = 2 * h.max_vars.toNat) :
    CcNoLmOk F0 F_cur h0 refs0 gu23 h (vs.set .lit_mark lm) :=
  ⟨⟨hok.1.1, cc_arrLensOk_set hok.1.2.1 hlm,
    coreWitnessInv_congr hok.1.2.2 rfl rfl rfl rfl rfl rfl hok.1.2.2.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩, hok.2⟩
private theorem cc_nolm_with_dummy (hok : CcNoLmOk F0 F_cur h0 refs0 gu23 h vs) :
    CcStateOk F0 F_cur h0 refs0 gu23 h
      (vs.set .lit_mark (List.replicate (2 * h.max_vars.toNat) 0#8)) :=
  cc_nolm_to_ok (cc_nolm_set_lm hok List.length_replicate) fun x hx => by
    change (List.replicate (2 * h.max_vars.toNat) 0#8)[x]?.getD 0#8 = 0#8
    rw [List.getElem?_replicate, ite_eq_left hx]; rfl
private theorem cc_mark_garb_nolm_ok {cref : Nat} {hdr : BitVec 32} {ag' : BitVec 64}
    (hok : CcNoLmOk F0 F_cur h0 refs0 gu23 h vs)
    (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hhdr : hdr = arenaHdr vs.arena cref) :
    CcNoLmOk F0 F_cur h0 refs0 gu23 (h.set_arena_garbage ag')
      (vs.set .arena (vs.arena.set cref (hdr ||| 0x00080000#32))) := by
  have h1 := cc_mark_garb_ok (ag' := ag') (fsc' := h.fwd_sub_cnt) (cc_nolm_with_dummy hok) href hhdr
  rw [set_ag_fsc_self] at h1
  exact cc_nolm_set_lm (lm := vs.lit_mark) (cc_ok_to_nolm h1) (hok.1.2.1 .lit_mark (by decide))
private theorem cc_dec_count_nolm_ok (hdr : BitVec 32)
    (hok : CcNoLmOk F0 F_cur h0 refs0 gu23 h vs) :
    CcNoLmOk F0 F_cur h0 refs0 gu23 (decClauseCountHdr h hdr) vs := by
  have h1 := cc_dec_count_ok hdr (cc_nolm_with_dummy hok)
  have hmv : (decClauseCountHdr h hdr).max_vars = h.max_vars :=
    (congrArg FullHdrCfg.max_vars h1.1.hdr.cfg).trans
      (congrArg FullHdrCfg.max_vars hok.1.1.1.hdr.cfg).symm
  have h2 := cc_nolm_set_lm (lm := vs.lit_mark) (cc_ok_to_nolm h1)
    (hmv.symm ▸ hok.1.2.1 .lit_mark (by decide))
  exact h2
end StateHelpers

private noncomputable def ccRetireTailAst (hp arPtr : BitVec 64) (cref hdr sz : Val i32)
    (cont : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  ccQZ32 (.var cref) fun p => ccQM64 (.var p.1) (.imm 4) fun p =>
  ccQA64 (.var arPtr) (.var p.1) fun a => ccQO32 (.var hdr) (.imm 524288) fun v =>
  .store (.var v.1) (.var a.1)
    (ccQA64 (.var hp) (.imm 472) fun p => .load i64 (.var p.1) fun ld =>
    ccQA64 (.var ld) (.imm 3) fun p => ccQZ32 (.var sz) fun p2 =>
    ccQA64 (.var p.1) (.var p2.1) fun p => ccQA64 (.var hp) (.imm 472) fun p3 =>
    .store (.var p.1) (.var p3.1) cont)
private noncomputable def ccRetireGarbAst (hp arPtr : BitVec 64) (cref hdr sz : Val i32)
    (cont : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .call (as := [i64, i32]) (bs := []) "kissat_forward_mark_removed_clause"
    (.var hp, .var cref, ()) fun _ =>
  .call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count" (.var hp, .var hdr, ()) fun _ =>
  ccRetireTailAst hp arPtr cref hdr sz cont
private noncomputable def ccRetireUnitAst (hp arPtr : BitVec 64) (cref hdr sz lit : Val i32) :
    Expr Val Cont [.bool] :=
  ccRetireGarbAst hp arPtr cref hdr sz
    (.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit" (.var hp, .var lit, ()) fun p =>
    .jnz (.var p.1)
      (.call (as := [i64]) (bs := [.bool]) "kissat_dense_flush_units" (.var hp, ()) fun p =>
        .ret (.var p.1, ()))
      (.ret (.imm false, ())))

section CcPhases
variable {Γ : Env} {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
variable {hp : BitVec 64} {h0 : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)}
variable {R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost}
private theorem cc_retire_tail_wp (hF : FwdFrameOk F)
    {hd : FullHdr} {vs vs1 : ArrVals} {cref hdr sz : BitVec 32} {m2 : Mem 64}
    {cont : Expr Val Cont [.bool]} (hok2 : CcNoLmOk F0 F_cur h0 refs0 gu23 hd vs1)
    (hvs1 : ∀ a, a ∉ ccBodyArrs → vs1 a = vs a)
    (href2 : cref.toNat ∈ arenaClauseRefs vs1.arena hd.arena_len.toNat)
    (hhdr : hdr = arenaHdr vs1.arena cref.toNat)
    (hm2 : CcBodyMemR F hp h0 hd vs1.arena vs1.flags vs1.watch_vec vs1.tmp_lits vs1.values
      vs1.lit_mark vs R m2)
    (hK : ∀ h' vs' m', vs'.arena = vs1.arena.set cref.toNat (hdr ||| 0x00080000#32) →
      vs'.lit_mark = vs1.lit_mark → CcNoLmOk F0 F_cur h0 refs0 gu23 h' vs' →
      CcMem F hp h' vs' R m' → wp Γ Q X cont m') :
    wp Γ Q X (ccRetireTailAst hp h0.arena cref hdr sz cont) m2 := by
  have hcfg2 : h0.CfgEq hd := hok2.1.1.1.hdr.cfg
  have hcr_lt : cref.toNat < vs1.arena.length :=
    cc_cref_k_lt (k := 0) (by decide) (hok2.1.2.2.arena.refs_wf cref.toNat href2).1
      hok2.1.1.2.arena_len_le (hok2.1.2.1 .arena (by decide))
  unfold ccRetireTailAst
  refine cc_b_st_ar (cc_addr_u32 h0.arena cref) hcr_lt hm2 fun m3 hm3 =>
    ⟨hd.arena_garbage, cc_b_ld_hdr (off := 472) (by decide) (FullHdr.slice_arena_garbage hd) hm3,
      cc_b_st_hdr hF (off := 472) (by decide) (FullHdr.slice_arena_garbage hd)
        (FullHdr.set_arena_garbage_toBytes hd _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm3
        fun m4 hm4 => ?_⟩
  let h3 := hd.set_arena_garbage (hd.arena_garbage + 3#64 + sz.setWidth 64)
  let vs3 := vs1.set .arena (vs1.arena.set cref.toNat (hdr ||| 0x00080000#32))
  exact hK h3 vs3 m4 rfl rfl (cc_mark_garb_nolm_ok hok2 href2 hhdr)
    (cc_uncarve_bodyR_mod (vs := vs) (vs' := vs3) hcfg2
      (fun a ha => (cc_set_out .arena (by decide) _ a ha).trans (hvs1 a ha)) hm4)
private theorem cc_retire_garb_nolm_wp (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    {h : FullHdr} {vs : ArrVals} {cref hdr sz : BitVec 32} {m : Mem 64}
    {cont : Expr Val Cont [.bool]} (hok : CcNoLmOk F0 F_cur h0 refs0 gu23 h vs)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hhdr : hdr = arenaHdr vs.arena cref.toNat) (hm : CcMem F hp h vs R m)
    (hK : ∀ h' vs' m', vs'.arena = vs.arena.set cref.toNat (hdr ||| 0x00080000#32) →
      vs'.lit_mark = vs.lit_mark → CcNoLmOk F0 F_cur h0 refs0 gu23 h' vs' →
      CcMem F hp h' vs' R m' → wp Γ Q X cont m') :
    wp Γ Q X (ccRetireGarbAst hp h0.arena cref hdr sz cont) m := by
  have hb := hok.1.1.2; have hlen := hok.1.2.1; have hcfg := hok.1.1.1.hdr.cfg
  have hwf := hok.1.2.2.arena.refs_wf cref.toNat href
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hm_mr := sep_body_to_mr (cc_carve_bodyR hcfg hm)
  have har_p : h0.arena = h.arena := (congrArg FullHdrCfg.arena hcfg).symm
  have hval_p : h0.values = h.values := (congrArg FullHdrCfg.values hcfg).symm
  have hfl_p : h0.flags = h.flags := (congrArg FullHdrCfg.flags hcfg).symm
  unfold ccRetireGarbAst
  refine wp_call_of_spec _ _ (hMarkRem (hp, cref, ()) m _ X
    ⟨h, vs.arena, vs.values, vs.flags, _, hb.max_vars_lt, hb.arena_cap_lt, hb.cur_vars_le,
      hb.arena_len_le, har_len, hlen .values (by decide), hfl_len,
      Nat.le_trans hwf.1 (Nat.le_trans hb.arena_len_le (Nat.le_of_eq har_len.symm)),
      fun _ => Nat.le_trans hwf.2.2.1 hwf.2.2.2.1, har_p ▸ hval_p ▸ hfl_p ▸ hm_mr,
      fun fl1 m1 hfl1_len _ hm1 => ?_⟩)
  refine wp_call_of_spec _ _ (hDec (hp, hdr, ()) m1 _ X
    ⟨h, _, sep_mr_to_dec hm1, fun m2 hm2 => ?_⟩)
  let vs1 := vs.set .flags fl1
  have hok1 : CcNoLmOk F0 F_cur h0 refs0 gu23 h vs1 :=
    ⟨⟨hok.1.1, cc_arrLensOk_set hlen (hfl1_len.trans hfl_len),
      coreWitnessInv_congr hok.1.2.2 rfl rfl rfl rfl rfl rfl hok.1.2.2.inconsistent_sound
        rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩, hok.2⟩
  have hok2 := cc_dec_count_nolm_ok hdr hok1
  have href2 : cref.toNat ∈ arenaClauseRefs vs1.arena (decClauseCountHdr h hdr).arena_len.toNat :=
    hok2.2.1.2.symm ▸ hok.2.1.2 ▸ href
  exact cc_retire_tail_wp hF hok2 (cc_set_out .flags (by decide) fl1) href2 hhdr
    (by unfold CcBodyMemR; rw [har_p, hval_p, hfl_p]; exact sep_dec_to_body hm2) hK
private theorem cc_retire_garb_wp (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    {h : FullHdr} {vs : ArrVals} {cref hdr sz : BitVec 32} {m : Mem 64}
    {cont : Expr Val Cont [.bool]} (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hhdr : hdr = arenaHdr vs.arena cref.toNat) (hm : CcMem F hp h vs R m)
    (hK : ∀ h' vs' m', CcStateOk F0 F_cur h0 refs0 gu23 h' vs' → CcMem F hp h' vs' R m' →
      wp Γ Q X cont m') : wp Γ Q X (ccRetireGarbAst hp h0.arena cref hdr sz cont) m :=
  cc_retire_garb_nolm_wp hF hMarkRem hDec (cc_ok_to_nolm hok) href hhdr hm
    fun h' vs' m' _ hlm' hok' hm' =>
      have hmv : h'.max_vars = h.max_vars :=
        (congrArg FullHdrCfg.max_vars hok'.1.1.1.hdr.cfg).trans
          (congrArg FullHdrCfg.max_vars hok.1.hdr.cfg).symm
      hK h' vs' m' (cc_nolm_to_ok hok' (hmv.symm ▸ hlm'.symm ▸ hok.2.2.2.2.1)) hm'
private theorem cc_retire_unit_wp (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hFlush : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    {h : FullHdr} {vs : ArrVals} {cref hdr sz lit : BitVec 32} {m : Mem 64}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs) (hdm0 : h0.dense_mode ≠ 0#64)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hhdr : hdr = arenaHdr vs.arena cref.toNat) (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hm : CcMem F hp h vs R m) (hQ : CcPostQ F F0 F_cur hp h0 refs0 gu23 R Q) :
    wp Γ Q X (ccRetireUnitAst hp h0.arena cref hdr sz lit) m := by
  unfold ccRetireUnitAst
  refine cc_retire_garb_wp hF hMarkRem hDec hok href hhdr hm fun h1 vs1 m1 hok1 hm1 => ?_
  have hlit1 : lit.toNat < 2 * h1.cur_vars.toNat :=
    (hok1.1.hdr.cur_vars.trans hok.1.hdr.cur_vars.symm).symm ▸ hlit_lt
  refine wp_call_of_spec _ _ (hUnit (hp, lit, ()) m1 _ X
    ⟨F0, F_cur, h1, vs1, ArrSet h1 (checkClauseArrs.filter (· ∉ assignUnitArrs)) vs1 ⋆ R,
      cc_assign_unit_pre hok1, fun _ => hent,
      cc_carve_sub assignUnitArrs_sub_checkClause assignUnitArrs_nodup hm1,
      fun _ te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs2 m2 hpost hm2 => ?_⟩)
  let h2 := assignUnitHdr h1 te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
  have hok2 := cc_assign_unit_post hok1 hpost
  have hm2' := cc_uncarve_sub assignUnitArrs_sub_checkClause assignUnitArrs_nodup
    (h := h1) (h' := h2) rfl hpost.unowned_eq hm2
  refine ⟨fun _ => wp_call_of_spec _ _ (hFlush (hp, ()) m2 _ X
      ⟨h2, F0, F_cur, vs2, ArrSet h2 (checkClauseArrs.filter (· ∉ denseUnitArrs)) vs2 ⋆ R,
        hok2.2.1, arrLensOk_mono denseUnitArrs_subset_checkClauseArrs hok2.2.2.1,
        hok2.2.2.2.1, hok2.2.2.2.2.2.1, hok2.1.cur_level_zero, hok2.1.dense_mode.symm ▸ hdm0,
        cc_carve_sub denseUnitArrs_subset_checkClauseArrs denseUnitArrs_nodup_cc hm2',
        fun ok3 h3 vs3 m3 hpfr3 hb3 hlen3 hw3 hnd3 hl03 huns3 hm3 =>
          have hm3' := cc_flush_merge_ok hok2 hpfr3 hb3 hlen3 hw3 hnd3 hl03 hm3
          hQ ok3 h3 _ m3 hm3'.1 huns3 hm3'.2⟩),
    fun hf => hQ false h2 vs2 m2 hok2 (fun _ => (hpost.on_false_lt hlit1 hf).1) hm2'⟩

/-! ## 2. `nsz ≤ 2` Sub-Proof (`cc_v2_nsz2_wp`) -/

private noncomputable def ccOccBumpAst (occPtr : Val i64) (lit old_w new_w : Val i32)
    (j : Cont []) : Expr Val Cont [.bool] :=
  ccQC32 .ugt (.var new_w) (.var old_w) fun p => .jnz (.var p.1)
    (ccQZ32 (.var lit) fun p => ccQM64 (.var p.1) (.imm 4) fun p =>
    ccQA64 (.var occPtr) (.var p.1) fun a =>
    ccQZ32 (.var lit) fun p => ccQM64 (.var p.1) (.imm 4) fun p =>
    ccQA64 (.var occPtr) (.var p.1) fun a1 => .load i32 (.var a1.1) fun ov =>
    ccQL (.sub i32) (.var new_w, .var old_w, ()) fun d =>
    ccQA32 (.var ov) (.var d.1) fun s => .store (.var s.1) (.var a.1) (.jump j ()))
    (.jump j ())
private noncomputable def ccNsz2GarbAst (hp arPtr : BitVec 64) (cref hdr sz b0 b1 : Val i32) :
    Expr Val Cont [.bool] :=
  ccQZ32 (.var cref) fun p => ccQM64 (.var p.1) (.imm 4) fun p =>
  ccQA64 (.var arPtr) (.var p.1) fun p => ccQO32 (.var hdr) (.imm 524288) fun p2 =>
  ccQO32 (.var p2.1) (.imm 16777216) fun p3 => .store (.var p3.1) (.var p.1)
    (ccQZ32 (.var cref) fun p => ccQA64 (.var p.1) (.imm 3) fun p =>
    ccQM64 (.var p.1) (.imm 4) fun p => ccQA64 (.var arPtr) (.var p.1) fun p =>
    .store (.var b0) (.var p.1)
      (ccQZ32 (.var cref) fun p => ccQA64 (.var p.1) (.imm 4) fun p =>
      ccQM64 (.var p.1) (.imm 4) fun p => ccQA64 (.var arPtr) (.var p.1) fun p =>
      .store (.var b1) (.var p.1)
        (ccQA64 (.var hp) (.imm 472) fun p => .load i64 (.var p.1) fun ld =>
        ccQA64 (.var ld) (.imm 3) fun p => ccQZ32 (.var sz) fun p4 =>
        ccQA64 (.var p.1) (.var p4.1) fun p => ccQA64 (.var hp) (.imm 472) fun p5 =>
        .store (.var p.1) (.var p5.1) (.ret (.imm true, ())))))
private noncomputable def ccNsz2PostAst (hp arPtr wvPtr : BitVec 64)
    (cref hdr sz b0 b1 old0 old1 : Val i32) : Expr Val Cont [.bool] :=
  ccQA64 (.var hp) (.imm 856) fun p => .load i64 (.var p.1) fun occ_b =>
  ccQZ32 (.var b0) fun p => ccQSx (.imm 1) fun s => ccQShl (.var p.1) (.var s.1) fun p =>
  ccQA64 (.var p.1) (.imm 1) fun p => ccQM64 (.var p.1) (.imm 4) fun p =>
  ccQA64 (.var wvPtr) (.var p.1) fun p => .load i32 (.var p.1) fun new0 =>
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .group (sig := [[]]) (fun _ => .cons (fun _ =>
      .call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal" (.var hp, .var b0, ())
        fun _ =>
      .call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal" (.var hp, .var b1, ())
        fun _ =>
      .call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count" (.var hp, .var hdr, ())
        fun _ => ccNsz2GarbAst hp arPtr cref hdr sz b0 b1) .nil)
    fun J1 => ccQC32 .ne (.var b1) (.var b0) fun pne => .jnz (.var pne.1)
      (ccQZ32 (.var b1) fun p => ccQSx (.imm 1) fun s => ccQShl (.var p.1) (.var s.1) fun p =>
      ccQA64 (.var p.1) (.imm 1) fun p => ccQM64 (.var p.1) (.imm 4) fun p =>
      ccQA64 (.var wvPtr) (.var p.1) fun p => .load i32 (.var p.1) fun new1 =>
      .group (sig := [[]]) (fun _ => .cons (fun _ => .jump J1.1 ()) .nil) fun J2 =>
      ccOccBumpAst occ_b b1 old1 new1 J2.1)
      (.jump J1.1 ())) .nil)
  fun J0 => ccOccBumpAst occ_b b0 old0 new0 J0.1
private noncomputable def ccV2Nsz2Ast (hp arPtr tmpPtr : BitVec 64) (cref hdr sz : Val i32) :
    Expr Val Cont [.bool] :=
  ccQSx (.imm 0) fun p => ccQM64 (.var p.1) (.imm 4) fun p =>
  ccQA64 (.var tmpPtr) (.var p.1) fun p => .load i32 (.var p.1) fun b0 =>
  ccQSx (.imm 1) fun p => ccQM64 (.var p.1) (.imm 4) fun p =>
  ccQA64 (.var tmpPtr) (.var p.1) fun p => .load i32 (.var p.1) fun b1 =>
  ccQA64 (.var hp) (.imm 104) fun p => .load i64 (.var p.1) fun wvec_b =>
  ccQZ32 (.var b0) fun p => ccQSx (.imm 1) fun s => ccQShl (.var p.1) (.var s.1) fun p =>
  ccQA64 (.var p.1) (.imm 1) fun p => ccQM64 (.var p.1) (.imm 4) fun p =>
  ccQA64 (.var wvec_b) (.var p.1) fun p => .load i32 (.var p.1) fun old0 =>
  ccQZ32 (.var b1) fun p => ccQSx (.imm 1) fun s => ccQShl (.var p.1) (.var s.1) fun p =>
  ccQA64 (.var p.1) (.imm 1) fun p => ccQM64 (.var p.1) (.imm 4) fun p =>
  ccQA64 (.var wvec_b) (.var p.1) fun p => .load i32 (.var p.1) fun old1 =>
  .call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
    (.var hp, .var b0, .var b1, ()) fun br =>
  ccQC64 .eq (.var br.1) (.imm 20) fun p1 => .jnz (.var p1.1) (.ret (.imm false, ()))
    (ccQC64 .eq (.var br.1) (.imm 2) fun p2 => .jnz (.var p2.1) (.ret (.imm true, ()))
      (ccNsz2PostAst hp arPtr wvec_b cref hdr sz b0 b1 old0 old1))
private theorem cc_occ_bump_wp {m : Mem 64} {occPtr : BitVec 64} {lit old_w new_w : BitVec 32}
    {occ : List (BitVec 32)} {Rb : Mem 64 → Prop} {J : Cont []} (hlt : lit.toNat < occ.length)
    (hm : (array (t := i32) occPtr occ ⋆ Rb) m)
    (hJ : ∀ occ' m', occ'.length = occ.length → (array (t := i32) occPtr occ' ⋆ Rb) m' → J () m') :
    wp Γ Q X (ccOccBumpAst occPtr lit old_w new_w J) m := by
  unfold ccOccBumpAst
  refine ⟨fun _ => ⟨occ[lit.toNat]'hlt,
    cc_ld_ar (by decide) (cc_addr_u32 occPtr lit) hlt hm, ?_⟩, fun _ => hJ occ m rfl hm⟩
  exact cc_st_ar (by decide) (cc_addr_u32 occPtr lit) hlt hm fun m' hm' =>
    hJ _ m' List.length_set hm'
private theorem cc_nsz2_garb_wp (hF : FwdFrameOk F) {h : FullHdr} {vs : ArrVals}
    {cref hdr sz b0 b1 : BitVec 32} {m : Mem 64}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hhdr : hdr = arenaHdr vs.arena cref.toNat) (hm : CcMem F hp h vs R m)
    (hQ : CcPostQ F F0 F_cur hp h0 refs0 gu23 R Q) :
    wp Γ Q X (ccNsz2GarbAst hp h0.arena cref hdr sz b0 b1) m := by
  have hcfg : h0.CfgEq h := hok.1.hdr.cfg
  have hwf := hok.2.2.2.1.arena.refs_wf cref.toNat href
  have hbd : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length :=
    Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1
      ((hok.2.2.1 .arena (by decide)).symm ▸ hok.2.1.arena_len_le))
  have hcr4 : cref.toNat + 4 < vs.arena.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 1 < 3) hwf.2.1)
      (cref.toNat + 3)) hbd
  have hcr3 : cref.toNat + 3 < vs.arena.length := Nat.lt_trans (Nat.lt_succ_self _) hcr4
  have hcr0 : cref.toNat < vs.arena.length :=
    cc_cref_k_lt (k := 0) (by decide) hwf.1 hok.2.1.arena_len_le (hok.2.2.1 .arena (by decide))
  unfold ccNsz2GarbAst
  refine cc_st_ar (by decide) (cc_addr_u32 h0.arena cref) hcr0
      (sep_r2 (cc_carve_bodyR hcfg hm)) fun m1 hm1 =>
    cc_st_ar (by decide) (cc_addr_u32_off h0.arena cref 3) (List.length_set.symm ▸ hcr3) hm1
      fun m2 hm2 =>
    cc_st_ar (by decide) (cc_addr_u32_off h0.arena cref 4)
      (List.length_set.symm ▸ List.length_set.symm ▸ hcr4) hm2 fun m3 hm3 =>
    ⟨h.arena_garbage, cc_ld_hdr (off := 472) (by decide) (FullHdr.slice_arena_garbage h)
      (sep_r2 hm3),
      cc_st_hdr (off := 472) (by decide) (FullHdr.slice_arena_garbage h)
        (FullHdr.set_arena_garbage_toBytes h _) (sep_r2 hm3) fun m4 hm4 => ?_⟩
  let ag' := h.arena_garbage + 3#64 + sz.setWidth 64
  let h' := h.set_arena_garbage ag'
  let ar' := ((vs.arena.set cref.toNat ((hdr ||| 0x00080000#32) ||| 0x01000000#32)).set
    (cref.toNat + 3) b0).set (cref.toNat + 4) b1
  refine hQ true h' (vs.set .arena ar') m4
    (cc_nsz2_garb_ok (b0 := b0) (b1 := b1) (ag' := ag') hok href hhdr) Bool.noConfusion
    (cc_uncarve_bodyR_mod (vs := vs) (vs' := vs.set .arena ar') hcfg
      (cc_set_out .arena (by decide) ar') ?_)
  unfold CcBodyMemR; rw [← hF hp h h' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]; exact hm4
private theorem cc_nsz2_post_wp (hF : FwdFrameOk F)
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    {hf h2 : FullHdr} {vs2 : ArrVals} {cref hdr sz b0 b1 old0 old1 : BitVec 32} {m2 : Mem 64}
    (hcfg2 : hf.CfgEq h2) (hok2 : CcStateOk F0 F_cur h0 refs0 gu23 h2 vs2)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hhdr2 : hdr = arenaHdr vs2.arena cref.toNat)
    (hb0_lt : b0.toNat < 2 * hf.cur_vars.toNat) (hb1_lt : b1.toNat < 2 * hf.cur_vars.toNat)
    (hcv_le : hf.cur_vars.toNat ≤ hf.max_vars.toNat) (hm2 : CcMem F hp h2 vs2 R m2)
    (hQ : CcPostQ F F0 F_cur hp h0 refs0 gu23 R Q) :
    wp Γ Q X (ccNsz2PostAst hp h0.arena hf.watch_vec cref hdr sz b0 b1 old0 old1) m2 := by
  have hwv_eq : hf.watch_vec = h2.watch_vec := (congrArg FullHdrCfg.watch_vec hcfg2).symm
  have hmv2 : h2.max_vars = hf.max_vars := congrArg FullHdrCfg.max_vars hcfg2
  have hwv2_len : vs2.watch_vec.length = 4 * hf.max_vars.toNat :=
    hmv2 ▸ (hok2.2.2.1 .watch_vec (by decide) : vs2.watch_vec.length = 4 * h2.max_vars.toNat)
  have hocc2_len : vs2.work_stk2.length = 2 * hf.max_vars.toNat :=
    hmv2 ▸ (hok2.2.2.1 .work_stk2 (by decide) : vs2.work_stk2.length = 2 * h2.max_vars.toNat)
  have hb0_wv2 := hwv2_len.symm ▸ cc_2u1_lt_4mv hb0_lt hcv_le
  have hb1_wv2 := hwv2_len.symm ▸ cc_2u1_lt_4mv hb1_lt hcv_le
  have hm2R : CcWvOccInv F hp hf h2 vs2 R vs2.work_stk2 m2 :=
    ⟨hocc2_len, sep_mono_r (fun _ h1 => sep_mono_r (fun _ h2' =>
      sep_mono_r (fun _ => sep_r) h2') h1) (sep_r (sep_r (cc_carve_wv_occ hm2)))⟩
  unfold ccNsz2PostAst
  refine ⟨h2.work_stk2, cc_ld_hdr (off := 856) (by decide) (FullHdr.slice_work_stk2 h2) hm2R.2,
    vs2.watch_vec[2 * b0.toNat + 1]'hb0_wv2,
      cc_ld_ar (by decide) (hwv_eq ▸ cc_addr_wv_sz h2.watch_vec b0) hb0_wv2 (sep_r2 hm2R.2),
    wp_join_state0 (α := List (BitVec 32)) (CcWvOccInv F hp hf h2 vs2 R) ?_
      (fun _ hJ0 => cc_occ_bump_wp (hocc2_len.symm ▸ cc_lit_lt_2mv hb0_lt hcv_le) (sep_r3 hm2R.2)
        fun occ' m' hl' hm' => hJ0 occ' m' ⟨hl'.trans hocc2_len, sep_u3 hm'⟩)⟩
  intro _ occA mA hA
  refine wp_join_state0 (α := List (BitVec 32)) (CcWvOccInv F hp hf h2 vs2 R) ?_ fun _ hJ1 => by
    refine ⟨fun _ => ⟨vs2.watch_vec[2 * b1.toNat + 1]'hb1_wv2,
      cc_ld_ar (by decide) (hwv_eq ▸ cc_addr_wv_sz h2.watch_vec b1) hb1_wv2 (sep_r2 hA.2),
      wp_join_state0 (α := List (BitVec 32)) (CcWvOccInv F hp hf h2 vs2 R)
        (fun _ occB mB hB => hJ1 occB mB hB)
        fun _ hJ2 => cc_occ_bump_wp (hA.1.symm ▸ cc_lit_lt_2mv hb1_lt hcv_le) (sep_r3 hA.2)
          fun occ' m' hl' hm' => hJ2 occ' m' ⟨hl'.trans hA.1, sep_u3 hm'⟩⟩,
      fun _ => hJ1 occA mA hA⟩
  intro _ occB mB hB
  refine cc_call_mark_added hMarkAdd (cc_set_occ_ok hok2 (hmv2.symm ▸ hB.1))
      (cc_uncarve_wv_occ (sep_l (sep_l (sep_mono_r (fun _ h1 => sep_mono_r (fun _ h2' =>
        sep_mono_r (fun _ => sep_l) h2') h1) hB.2)))) fun vs3 m3 hok3 h3eq hm3 =>
    cc_call_mark_added hMarkAdd hok3 hm3 fun vs4 m4 hok4 h4eq hm4 =>
    cc_call_dec_count hF hDec hok4 hm4 fun m5 hok5 hm5 => ?_
  have har4_eq : vs4.arena = vs2.arena := by
    have h4a := h4eq .arena (by decide) (by decide); have h3a := h3eq .arena (by decide) (by decide)
    simp only [arrset_simp] at h4a h3a; exact h4a.trans h3a
  have href5 : cref.toNat ∈ arenaClauseRefs vs4.arena (decClauseCountHdr h2 hdr).arena_len.toNat :=
    (hok5.2.2.2.2.2.2.1.trans hok2.2.2.2.2.2.2.1.symm).symm ▸ href2
  exact cc_nsz2_garb_wp hF hok5 href5 (har4_eq.symm ▸ hhdr2) hm5 hQ
private theorem cc_v2_nsz2_wp (hF : FwdFrameOk F)
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    {hf : FullHdr} {vsf : ArrVals} {cref hdr sz : BitVec 32} {mf : Mem 64}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 hf vsf) (hcv2 : 2 ≤ hf.max_vars.toNat)
    (href : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat)
    (hhdr : hdr = arenaHdr vsf.arena cref.toNat)
    (htmp_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vsf.tmp_lits.take 2).map BitVec.toNat)))
    (htmp_lt : ∀ l ∈ (vsf.tmp_lits.take 2).map BitVec.toNat, l < 2 * hf.cur_vars.toNat)
    (hmf : CcMem F hp hf vsf R mf) (hQ : CcPostQ F F0 F_cur hp h0 refs0 gu23 R Q) :
    wp Γ Q X (ccV2Nsz2Ast hp h0.arena h0.tmp_lits cref hdr sz) mf := by
  have hb := hok.2.1; have hlen := hok.2.2.1; have hcfg : h0.CfgEq hf := hok.1.hdr.cfg
  have hwv_len : vsf.watch_vec.length = 4 * hf.max_vars.toNat := hlen .watch_vec (by decide)
  have h1_tmp : 1 < vsf.tmp_lits.length :=
    (hlen .tmp_lits (by decide)).symm ▸ Nat.lt_of_lt_of_le (by decide) hcv2
  have h0_tmp : 0 < vsf.tmp_lits.length := Nat.lt_trans (by decide) h1_tmp
  rw [cc_take2_eq h0_tmp h1_tmp, List.map_cons, List.map_cons, List.map_nil] at htmp_ent htmp_lt
  have hb0_lt := htmp_lt _ List.mem_cons_self
  have hb1_lt := htmp_lt _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hb0_wv := hwv_len.symm ▸ cc_2u1_lt_4mv hb0_lt hb.cur_vars_le
  have hb1_wv := hwv_len.symm ▸ cc_2u1_lt_4mv hb1_lt hb.cur_vars_le
  have hmR := cc_carve_bodyR hcfg hmf
  have hwv_ptr : hf.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfg
  unfold ccV2Nsz2Ast
  refine ⟨vsf.tmp_lits[0]'h0_tmp, cc_ld_ar (n := 0) (by decide) rfl h0_tmp (sep_r7 hmR),
    vsf.tmp_lits[1]'h1_tmp, cc_ld_ar (n := 1) (by decide) rfl h1_tmp (sep_r7 hmR),
    hf.watch_vec, cc_ld_hdr (off := 104) (by decide) (FullHdr.slice_watch_vec hf) hmR,
    vsf.watch_vec[2 * (vsf.tmp_lits[0]'h0_tmp).toNat + 1]'hb0_wv,
      cc_ld_ar (by decide) (cc_addr_wv_sz hf.watch_vec _) hb0_wv (hwv_ptr.symm ▸ sep_r6 hmR),
    vsf.watch_vec[2 * (vsf.tmp_lits[1]'h1_tmp).toNat + 1]'hb1_wv,
      cc_ld_ar (by decide) (cc_addr_wv_sz hf.watch_vec _) hb1_wv (hwv_ptr.symm ▸ sep_r6 hmR),
    wp_call_of_spec _ _ (hAddBin _ mf _ X
      ⟨F0, F_cur, hf, vsf, ArrSet hf (checkClauseArrs.filter (· ∉ addBinArrs)) vsf ⋆ R,
        cc_add_bin_pre hok, ⟨F_cur, hf.arena_len.toNat, vsf.arena, hok.2.2.2.1.watches⟩,
        fun _ _ => htmp_ent, cc_carve_sub addBinArrs_sub_checkClause addBinArrs_nodup hmf,
        fun _ te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs2 m2 hpost hm2 =>
          ?_⟩)⟩
  let h2 := addBinHdr hf te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
  have hok2 := cc_add_bin_post hok hpost
  have har2_eq : vs2.arena = vsf.arena := hpost.unowned_eq .arena (by decide)
  have hm2' := cc_uncarve_sub addBinArrs_sub_checkClause addBinArrs_nodup
    (h := hf) (h' := h2) rfl hpost.unowned_eq hm2
  refine ⟨fun h20 => hQ false h2 vs2 m2 hok2 (fun _ => (hpost.on_20 (cc_eq_t h20)).1) hm2',
    fun _ => ⟨fun _ => hQ true h2 vs2 m2 hok2 Bool.noConfusion hm2', fun _ => ?_⟩⟩
  have href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat :=
    (hok2.2.2.2.2.2.2.1.trans hok.2.2.2.2.2.2.1.symm).symm ▸ href
  exact cc_nsz2_post_wp hF hDec hMarkAdd (hcfg.symm.trans hok2.1.hdr.cfg) hok2 href2
    (har2_eq.symm ▸ hhdr) hb0_lt hb1_lt hb.cur_vars_le hm2' hQ

/-! ## 3. `nsz ≥ 3` Sub-Proof (`cc_v2_nsz3_wp`) -/

private theorem ccNsz3Arrs_sub :
    ([.arena, .flags, .glue_used, .tmp_lits] : List ArrayFieldTag) ⊆ checkClauseArrs := by decide
private theorem ccNsz3Arrs_nodup :
    ([.arena, .flags, .glue_used, .tmp_lits] : List ArrayFieldTag).Nodup := by decide
private def ccNsz3RestBox (F : FwdExtraFrame) (hp : BitVec 64) (h0 h : FullHdr) (vsR : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ArrSet h0 (checkClauseArrs.filter (· ∉ [.arena, .flags, .glue_used, .tmp_lits])) vsR ⋆
    (F hp h ⋆ R)
private def ccNsz3Mem (F : FwdExtraFrame) (hp : BitVec 64) (h0 h : FullHdr)
    (ar fl gu tmp : List (BitVec 32)) (vsR : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array (t := i32) h0.arena ar ⋆ (array (t := i32) h0.flags fl ⋆
    (array (t := i32) h0.glue_used gu ⋆ (array (t := i32) h0.tmp_lits tmp ⋆
      ccNsz3RestBox F hp h0 h vsR R))))) m
private theorem cc_carve_nsz3 {h : FullHdr} {vs : ArrVals} {m : Mem 64}
    (hcfg : h0.CfgEq h) (hm : CcMem F hp h vs R m) :
    ccNsz3Mem F hp h0 h vs.arena vs.flags vs.glue_used vs.tmp_lits vs R m := by
  unfold CcMem at hm; unfold ccNsz3Mem ccNsz3RestBox
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve [.arena, .flags, .glue_used, .tmp_lits] ccNsz3Arrs_sub
    checkClauseArrs_nodup ccNsz3Arrs_nodup] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm
  exact sep_mono_r (fun _ h1 => sep_mono_r (fun _ h2 =>
    sep_mono_r (fun _ h3 => sep_r h3) (sep_r h2)) (sep_r (sep_r h1))) (sep_r (sep_r hm))
private theorem cc_uncarve_nsz3 {h : FullHdr} {ar fl gu : List (BitVec 32)} {vs : ArrVals}
    {m : Mem 64} (hcfg : h0.CfgEq h) (hm : ccNsz3Mem F hp h0 h ar fl gu vs.tmp_lits vs R m) :
    CcMem F hp h (((vs.set .arena ar).set .flags fl).set .glue_used gu) R m := by
  let vs' := ((vs.set .arena ar).set .flags fl).set .glue_used gu
  have hrest : ArrSet h0 (checkClauseArrs.filter (· ∉ [.arena, .flags, .glue_used, .tmp_lits])) vs'
      = ArrSet h0 (checkClauseArrs.filter (· ∉ [.arena, .flags, .glue_used, .tmp_lits])) vs :=
    ArrSet.congr_vals fun a ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact cc_set_out3 .arena .flags .glue_used (by decide) (by decide) (by decide) ar fl gu a ha.2
  unfold CcMem
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve [.arena, .flags, .glue_used, .tmp_lits] ccNsz3Arrs_sub
    checkClauseArrs_nodup ccNsz3Arrs_nodup, hrest]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
  unfold ccNsz3Mem ccNsz3RestBox at hm
  exact sep_l (sep_l (sep_mono_r (fun _ h1 => sep_l (sep_l (sep_mono_r (fun _ h2 =>
    sep_l (sep_mono_r (fun _ h3 => sep_l h3) h2)) h1))) hm))
private theorem cc_nsz3_to_markAdd {hf : FullHdr} {ar fl gu tmp : List (BitVec 32)} {vs : ArrVals}
    {m : Mem 64} (hcfg : h0.CfgEq hf) (hm : ccNsz3Mem F hp h0 hf ar fl gu tmp vs R m) :
    (Eq (hf.At hp) ⋆ array (t := i32) hf.flags fl ⋆ array (t := i32) hf.glue_used gu ⋆ F hp hf ⋆
      (array (t := i32) h0.arena ar ⋆ array (t := i32) h0.tmp_lits tmp ⋆
        ArrSet h0 (checkClauseArrs.filter (· ∉ [.arena, .flags, .glue_used, .tmp_lits])) vs ⋆
          R)) m := by
  unfold ccNsz3Mem ccNsz3RestBox at hm
  have hfl : hf.flags = h0.flags := congrArg FullHdrCfg.flags hcfg
  have hgu : hf.glue_used = h0.glue_used := congrArg FullHdrCfg.glue_used hcfg
  rw [hfl, hgu]
  have h1 := sep_mono_r (fun _ h => sep_mono_r (fun _ h' =>
    sep_mono_r (fun _ => sep_r4) (sep_r2 h')) (sep_r2 h)) hm
  exact sep_l (sep_l (sep_l (sep_mono_r (fun _ h => sep_mono_r (fun _ h' =>
    sep_mono_r (fun _ h'' => sep_mono_r (fun _ h3 => sep_l (sep_l h3)) h'') h') h) h1)))
private theorem cc_nsz3_of_markAdd {hf : FullHdr} {ar fl gu tmp : List (BitVec 32)} {vs : ArrVals}
    {m : Mem 64} (hcfg : h0.CfgEq hf)
    (hm : (Eq (hf.At hp) ⋆ array (t := i32) hf.flags fl ⋆ array (t := i32) hf.glue_used gu ⋆
      F hp hf ⋆ (array (t := i32) h0.arena ar ⋆ array (t := i32) h0.tmp_lits tmp ⋆
        ArrSet h0 (checkClauseArrs.filter (· ∉ [.arena, .flags, .glue_used, .tmp_lits])) vs ⋆
          R)) m) : ccNsz3Mem F hp h0 hf ar fl gu tmp vs R m := by
  unfold ccNsz3Mem ccNsz3RestBox
  have hfl : hf.flags = h0.flags := congrArg FullHdrCfg.flags hcfg
  have hgu : hf.glue_used = h0.glue_used := congrArg FullHdrCfg.glue_used hcfg
  rw [hfl, hgu] at hm
  have h1 := sep_mono_r (fun _ h => sep_mono_r (fun _ h' =>
    sep_mono_r (fun _ h'' => sep_mono_r (fun _ h3 => sep_r (sep_r h3)) h'') h') h)
    (sep_r (sep_r (sep_r hm)))
  exact sep_mono_r (fun _ h => sep_mono_r (fun _ h' =>
    sep_mono_r (fun _ h'' => sep_mono_r (fun _ => sep_u3) h'') h') (sep_r4 h)) h1
private noncomputable def ccV2Nsz3CopyAst (hp arPtr tmpPtr : BitVec 64) (cref nsz : Val i32)
    (cont : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .group (sig := [[i32]]) (fun Js => .cons (fun p =>
    ccQC32 .ult (.var p.1) (.var nsz) fun p1 => .jnz (.var p1.1)
      (ccQZ32 (.var cref) fun p2 => ccQA64 (.var p2.1) (.imm 3) fun p3 =>
      ccQZ32 (.var p.1) fun p4 => ccQA64 (.var p3.1) (.var p4.1) fun p5 =>
      ccQM64 (.var p5.1) (.imm 4) fun p6 => ccQA64 (.var arPtr) (.var p6.1) fun p7 =>
      ccQZ32 (.var p.1) fun p8 => ccQM64 (.var p8.1) (.imm 4) fun p9 =>
      ccQA64 (.var tmpPtr) (.var p9.1) fun p10 => .load i32 (.var p10.1) fun ld =>
      .store (.var ld) (.var p7.1)
        (ccQZ32 (.var p.1) fun p11 => ccQM64 (.var p11.1) (.imm 4) fun p12 =>
        ccQA64 (.var tmpPtr) (.var p12.1) fun p13 => .load i32 (.var p13.1) fun ld2 =>
        .call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal" (.var hp, .var ld2, ())
          fun _ => ccQA32 (.var p.1) (.imm 1) fun p14 => .jump Js.1 (.var p14.1, ())))
      cont) .nil) fun Js => .jump Js.1 (.imm 0, ())
private noncomputable def ccV2Nsz3ShrinkAst (arPtr : BitVec 64) (cref hdr sz nsz : Val i32) :
    Expr Val Cont [.bool] :=
  ccQZ32 (.var cref) fun p => ccQA64 (.var p.1) (.imm 2) fun p =>
  ccQM64 (.var p.1) (.imm 4) fun p => ccQA64 (.var arPtr) (.var p.1) fun p =>
  .store (.var nsz) (.var p.1)
    (ccQZ32 (.var cref) fun p => ccQA64 (.var p.1) (.imm 1) fun p =>
    ccQM64 (.var p.1) (.imm 4) fun p => ccQA64 (.var arPtr) (.var p.1) fun p =>
    .store (t := i32) (.imm 2) (.var p.1)
      (.group (sig := [[i32]]) (fun _ => .cons (fun p =>
        ccQO32 (.var p.1) (.imm 16777216) fun v => ccQZ32 (.var cref) fun p2 =>
        ccQM64 (.var p2.1) (.imm 4) fun p3 => ccQA64 (.var arPtr) (.var p3.1) fun a =>
        .store (.var v.1) (.var a.1) (.ret (.imm true, ()))) .nil) fun Jsh =>
      ccQN32 (.var hdr) (.imm 8388608) fun p => ccQC32 .eq (.var p.1) (.imm 0) fun p =>
      .jnz (.var p.1)
        (ccQZ32 (.var cref) fun p => ccQA64 (.var p.1) (.imm 3) fun p =>
        ccQZ32 (.var sz) fun p2 => ccQA64 (.var p.1) (.var p2.1) fun p =>
        ccQS64 (.var p.1) (.imm 1) fun p => ccQM64 (.var p.1) (.imm 4) fun p =>
        ccQA64 (.var arPtr) (.var p.1) fun p => .store (t := i32) (.imm 4294967295) (.var p.1)
          (ccQO32 (.var hdr) (.imm 8388608) fun v => ccQZ32 (.var cref) fun p3 =>
          ccQM64 (.var p3.1) (.imm 4) fun p4 => ccQA64 (.var arPtr) (.var p4.1) fun a =>
          .store (.var v.1) (.var a.1) (.jump Jsh.1 (.var v.1, ()))))
        (.jump Jsh.1 (.var hdr, ()))))
private def CcShrinkCase (ar_c : List (BitVec 32)) (cref hdr sz nsz hdr_s : BitVec 32)
    (ar_s : List (BitVec 32)) : Prop :=
  let ar_w := (ar_c.set (cref.toNat + 2) nsz).set (cref.toNat + 1) 2#32
  ((hdr &&& 0x00800000#32) = 0#32 ∧ hdr_s = hdr ||| 0x00800000#32 ∧
    ar_s = (ar_w.set (cref.toNat + 3 + sz.toNat - 1) 0xFFFFFFFF#32).set cref.toNat
      (hdr ||| 0x00800000#32)) ∨
  ((hdr &&& 0x00800000#32) ≠ 0#32 ∧ hdr_s = hdr ∧ ar_s = ar_w)
private def CcCopyInv (F : FwdExtraFrame) (hp : BitVec 64) (h0 hf : FullHdr)
    (gu23 : Option (BitVec 32)) (vsf : ArrVals) (R : Mem 64 → Prop) (cref nsz ic : BitVec 32)
    (ar_c fl_c gu_c : List (BitVec 32)) (mc : Mem 64) : Prop :=
  ccNsz3Mem F hp h0 hf ar_c fl_c gu_c vsf.tmp_lits vsf R mc ∧
  ((ar_c.length = vsf.arena.length ∧ fl_c.length = hf.max_vars.toNat) ∧
   (gu_c.length = 64 ∧ gu_c[23]? = gu23)) ∧
  (ic.toNat ≤ nsz.toNat ∧
   (∀ idx, idx < cref.toNat + 3 ∨ cref.toNat + 3 + ic.toNat ≤ idx → ar_c[idx]? = vsf.arena[idx]?) ∧
   (∀ idx < ic.toNat, ar_c[cref.toNat + 3 + idx]? = vsf.tmp_lits[idx]?))
private theorem cc_mark_add_gu_pres {gu : List (BitVec 32)} {fv fbit : BitVec 32}
    (hgu : gu.length = 64) (h23 : gu[23]? = gu23) :
    let gu' := if (fv &&& fbit) = 0#32 then
      extSet64List gu 24 (extGet64Val gu 24 + 1#64) else gu
    gu'.length = 64 ∧ gu'[23]? = gu23 := by
  intro gu'; by_cases hfb : (fv &&& fbit) = 0#32
  · rw [show gu' = _ from ite_eq_left hfb]; unfold extSet64List
    exact ⟨by rw [List.length_set, List.length_set]; exact hgu,
      (cc_set2_ne (by decide) (by decide)).trans h23⟩
  · rw [show gu' = gu from ite_eq_right hfb]; exact ⟨hgu, h23⟩
private theorem cc_copy_step_inv {hf : FullHdr} {vsf : ArrVals} {cref nsz ic : BitVec 32}
    {ar_c fl_c gu_c fl' gu' : List (BitVec 32)} {mc m1 : Mem 64}
    (hinv : CcCopyInv F hp h0 hf gu23 vsf R cref nsz ic ar_c fl_c gu_c mc)
    (hic_lt : ic.toNat < nsz.toNat) (hic_tmp : ic.toNat < vsf.tmp_lits.length)
    (hic_ar : cref.toNat + 3 + ic.toNat < ar_c.length)
    (hic1 : (ic + 1#32).toNat = ic.toNat + 1) (hfl' : fl'.length = hf.max_vars.toNat)
    (hgu' : gu'.length = 64 ∧ gu'[23]? = gu23)
    (hm1 : ccNsz3Mem F hp h0 hf
      (ar_c.set (cref.toNat + 3 + ic.toNat) (vsf.tmp_lits[ic.toNat]'hic_tmp))
      fl' gu' vsf.tmp_lits vsf R m1) :
    CcCopyInv F hp h0 hf gu23 vsf R cref nsz (ic + 1#32)
      (ar_c.set (cref.toNat + 3 + ic.toNat) (vsf.tmp_lits[ic.toNat]'hic_tmp)) fl' gu' m1 := by
  obtain ⟨hl', ho', hc'⟩ := cc_copy_iter hinv.2.1.1.1 (cc_c3i_eq cref.toNat ic.toNat ▸ hic_ar)
    hic_tmp hinv.2.2.2.1 hinv.2.2.2.2
  have heq : ar_c.set (cref.toNat + 3 + ic.toNat) (vsf.tmp_lits[ic.toNat]'hic_tmp) =
      ar_c.set (cref.toNat + ic.toNat + 3) (vsf.tmp_lits[ic.toNat]'hic_tmp) := by rw [cc_c3i_eq]
  exact ⟨hm1, ⟨⟨heq ▸ hl', hfl'⟩, hgu'⟩, hic1 ▸ Nat.succ_le_of_lt hic_lt,
    hic1 ▸ heq ▸ ho', hic1 ▸ heq ▸ hc'⟩
private theorem cc_v2_nsz3_shrink_core_wp {arPtr : BitVec 64} {cref hdr sz nsz : BitVec 32}
    {ar_c : List (BitVec 32)} {R_sh : Mem 64 → Prop} {mc : Mem 64}
    (hsz3 : 3 ≤ sz.toNat) (hsz_ar : cref.toNat + 3 + sz.toNat ≤ ar_c.length)
    (hmc : (array (t := i32) arPtr ar_c ⋆ R_sh) mc)
    (hDone : ∀ (hdr_s : BitVec 32) (ar_s : List (BitVec 32)) (m_end : Mem 64),
      CcShrinkCase ar_c cref hdr sz nsz hdr_s ar_s →
      (array (t := i32) arPtr (ar_s.set cref.toNat (hdr_s ||| 0x01000000#32)) ⋆ R_sh) m_end →
      Q (true, ()) m_end) : wp Γ Q X (ccV2Nsz3ShrinkAst arPtr cref hdr sz nsz) mc := by
  have hcr3 : cref.toNat + 3 ≤ ar_c.length := Nat.le_trans (Nat.le_add_right _ _) hsz_ar
  have hcr2 : cref.toNat + 2 < ar_c.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hcr3
  have hcr1 : cref.toNat + 1 < ar_c.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hcr3
  have hcr0 : cref.toNat < ar_c.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 0 < 3) _) hcr3
  let ar_w := (ar_c.set (cref.toNat + 2) nsz).set (cref.toNat + 1) 2#32
  have har_w_len : ar_w.length = ar_c.length := by rw [List.length_set, List.length_set]
  unfold ccV2Nsz3ShrinkAst
  refine cc_st_ar (by decide) (cc_addr_u32_off arPtr cref 2) hcr2 hmc fun m1 hm1 =>
    cc_st_ar (by decide) (cc_addr_u32_off arPtr cref 1) (List.length_set.symm ▸ hcr1) hm1
      fun m2 hm2 => wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
        (fun x => (x.1, ()))
        (fun st ms' => st.2.length = ar_c.length ∧ CcShrinkCase ar_c cref hdr sz nsz st.1 st.2 ∧
          (array (t := i32) arPtr st.2 ⋆ R_sh) ms')
        (fun _ st ms' hst =>
          cc_st_ar (by decide) (cc_addr_u32 arPtr cref) (hst.1.symm ▸ hcr0) hst.2.2
            fun m_end hm_end => hDone st.1 st.2 m_end hst.2.1 hm_end)
        (fun _ hJsh => by
          refine ⟨fun hsh0 =>
            cc_st_ar (by decide) (cc_addr_c3szm1 arPtr cref sz)
              (har_w_len.symm ▸ cc_cref_sz_m1_lt hsz3 hsz_ar) hm2 fun m3 hm3 =>
            cc_st_ar (by decide) (cc_addr_u32 arPtr cref)
              (List.length_set.symm ▸ har_w_len.symm ▸ hcr0) hm3 fun m4 hm4 =>
            hJsh (hdr ||| 0x00800000#32, _) m4
              ⟨by rw [List.length_set, List.length_set, har_w_len],
                Or.inl ⟨cc_eq_t hsh0, rfl, rfl⟩, hm4⟩,
            fun hsh1 => hJsh (hdr, ar_w) m2 ⟨har_w_len, Or.inr ⟨cc_eq_f hsh1, rfl, rfl⟩, hm2⟩⟩)
private theorem cc_v2_nsz3_copy_wp
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    {hf : FullHdr} {vsf : ArrVals} {cref nsz : BitVec 32} {mf : Mem 64}
    {cont : Expr Val Cont [.bool]} (hcfg : h0.CfgEq hf) (hb : DenseHdrBounds hf)
    (hfl_len : vsf.flags.length = hf.max_vars.toNat) (hgu_len : vsf.glue_used.length = 64)
    (hgu23_0 : vsf.glue_used[23]? = gu23) (htmp_len : vsf.tmp_lits.length = hf.max_vars.toNat)
    (hnsz_ar : cref.toNat + 3 + nsz.toNat ≤ vsf.arena.length)
    (hnsz_cv : nsz.toNat ≤ hf.cur_vars.toNat)
    (hmf : ccNsz3Mem F hp h0 hf vsf.arena vsf.flags vsf.glue_used vsf.tmp_lits vsf R mf)
    (hCont : ∀ (ar_c fl_c gu_c : List (BitVec 32)) (mc : Mem 64),
      CcCopyInv F hp h0 hf gu23 vsf R cref nsz nsz ar_c fl_c gu_c mc → wp Γ Q X cont mc) :
    wp Γ Q X (ccV2Nsz3CopyAst hp h0.arena h0.tmp_lits cref nsz cont) mf := by
  have hcv_lt : hf.cur_vars.toNat < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hb.cur_vars_le hb.max_vars_lt) (by decide)
  let LpSt := BitVec 32 × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
  unfold ccV2Nsz3CopyAst
  refine wp_while_state1 (α := LpSt) (fun s => s.1) (fun s => nsz.toNat - s.1.toNat)
    (fun st mc => CcCopyInv F hp h0 hf gu23 vsf R cref nsz st.1 st.2.1 st.2.2.1 st.2.2.2 mc)
    (fun _ hLc => hLc (0#32, vsf.arena, vsf.flags, vsf.glue_used) mf
      ⟨hmf, ⟨⟨rfl, hfl_len⟩, hgu_len, hgu23_0⟩, Nat.zero_le _, fun _ _ => rfl,
        fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
    (fun _ st mc hinv hLc => ?_)
  dsimp only [Blocks.get]
  refine ⟨fun hlt_b => ?_, fun hnlt_b =>
    hCont st.2.1 st.2.2.1 st.2.2.2 mc
      ((BitVec.eq_of_toNat_eq (cc_eq_of_le_nlt hinv.2.2.1 (cc_ult_f hnlt_b))) ▸ hinv)⟩
  have hic_lt : st.1.toNat < nsz.toNat := cc_ult_t hlt_b
  have hic_tmp : st.1.toNat < vsf.tmp_lits.length :=
    htmp_len.symm ▸ Nat.lt_of_lt_of_le hic_lt (Nat.le_trans hnsz_cv hb.cur_vars_le)
  have hic_ar : cref.toNat + 3 + st.1.toNat < st.2.1.length :=
    hinv.2.1.1.1.symm ▸ cc_cref3_i_lt hic_lt hnsz_ar
  have hic1 := cc_add1_32 hic_lt (Nat.le_trans hnsz_cv hb.cur_vars_le) hb.max_vars_lt
  have hdec : nsz.toNat - (st.1 + 1#32).toNat < nsz.toNat - st.1.toNat :=
    hic1 ▸ cc_sub_succ_lt hic_lt
  let lit := vsf.tmp_lits[st.1.toNat]'hic_tmp
  let ar1 := st.2.1.set (cref.toNat + 3 + st.1.toNat) lit
  refine ⟨lit, cc_ld_ar (by decide) (cc_addr_u32 h0.tmp_lits st.1) hic_tmp (sep_r5 hinv.1),
    cc_st_ar (by decide) (cc_addr_c3i h0.arena cref st.1) hic_ar (sep_r2 hinv.1) fun m1 hm1 =>
      ⟨lit, cc_ld_ar (by decide) (cc_addr_u32 h0.tmp_lits st.1) hic_tmp (sep_r5 (sep_r2 hm1)),
        wp_call_of_spec _ _ (hMarkAdd (hp, lit, ()) m1 _ X
          ⟨hf, st.2.2.1, st.2.2.2,
            array (t := i32) h0.arena ar1 ⋆ array (t := i32) h0.tmp_lits vsf.tmp_lits ⋆
            ArrSet h0 (checkClauseArrs.filter (· ∉ [.arena, .flags, .glue_used, .tmp_lits]))
              vsf ⋆ R,
            hcv_lt, hinv.2.1.1.2.symm ▸ hb.cur_vars_le, hinv.2.1.2.1,
            cc_nsz3_to_markAdd hcfg (sep_r2 hm1), ?_⟩)⟩⟩
  by_cases hle : hf.cur_vars.toNat ≤ lit.toNat / 2
  · simp only [hle, ↓reduceIte]
    exact hLc (st.1 + 1#32, ar1, st.2.2.1, st.2.2.2) m1 hdec
      (cc_copy_step_inv hinv hic_lt hic_tmp hic_ar hic1 hinv.2.1.1.2 hinv.2.1.2 (sep_r2 hm1))
  · simp only [hle, ↓reduceIte]; intro m_ma hm_ma
    exact hLc (st.1 + 1#32, ar1, _, _) m_ma hdec
      (cc_copy_step_inv hinv hic_lt hic_tmp hic_ar hic1 (List.length_set.trans hinv.2.1.1.2)
        (cc_mark_add_gu_pres hinv.2.1.2.1 hinv.2.1.2.2) (cc_nsz3_of_markAdd hcfg hm_ma))
private theorem cc_shrink_post_case {hf : FullHdr} {vsf_fg : ArrVals}
    {ar_c ar_s : List (BitVec 32)} {cref hdr sz nsz hdr_s : BitVec 32}
    (hok_fg : CcStateOk F0 F_cur h0 refs0 gu23 hf vsf_fg)
    (href : cref.toNat ∈ arenaClauseRefs vsf_fg.arena hf.arena_len.toNat)
    (hng : arenaClauseGarb vsf_fg.arena cref.toNat = false)
    (hsz : arenaClauseSize vsf_fg.arena cref.toNat = sz.toNat)
    (hhdr : hdr = arenaHdr vsf_fg.arena cref.toNat)
    (hnsz3 : 3 ≤ nsz.toNat) (hnsz_lt : nsz.toNat < sz.toNat)
    (harc_l : ar_c.length = vsf_fg.arena.length) (hsz_ar : cref.toNat + 3 + sz.toNat ≤ ar_c.length)
    (hout_c : ∀ idx, idx < cref.toNat + 3 ∨ cref.toNat + 3 + nsz.toNat ≤ idx →
      ar_c[idx]? = vsf_fg.arena[idx]?)
    (hcopy_c : ∀ idx < nsz.toNat, ar_c[cref.toNat + 3 + idx]? = vsf_fg.tmp_lits[idx]?)
    (htmp_lt : ∀ l ∈ (vsf_fg.tmp_lits.take nsz.toNat).map BitVec.toNat, l < 2 * hf.cur_vars.toNat)
    (htmp_nd : (((vsf_fg.tmp_lits.take nsz.toNat).map BitVec.toNat).map (· / 2)).Nodup)
    (htmp_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vsf_fg.tmp_lits.take nsz.toNat).map BitVec.toNat)))
    (hcase : CcShrinkCase ar_c cref hdr sz nsz hdr_s ar_s) :
    CcStateOk F0 F_cur h0 refs0 gu23 hf (vsf_fg.set .arena ar_s) ∧
    hdr_s = arenaHdr ar_s cref.toNat ∧ arenaClauseSize ar_s cref.toNat = nsz.toNat ∧
    arenaClauseGarb ar_s cref.toNat = false := by
  let c := cref.toNat; let ar_w := (ar_c.set (c + 2) nsz).set (c + 1) 2#32
  have hsz3 : 3 ≤ sz.toNat := Nat.le_of_lt (Nat.lt_of_le_of_lt hnsz3 hnsz_lt)
  have hcr3 : c + 3 ≤ ar_c.length := Nat.le_trans (Nat.le_add_right _ _) hsz_ar
  have hc2 : c + 2 < ar_c.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hcr3
  have hc1 : c + 1 < ar_c.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hcr3
  have hc0 : c < ar_c.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 0 < 3) _) hcr3
  have har_w_l : ar_w.length = vsf_fg.arena.length := by
    rw [List.length_set, List.length_set, harc_l]
  have hw_ne : ∀ idx, idx ≠ c + 1 → idx ≠ c + 2 → ar_w[idx]? = ar_c[idx]? :=
    fun idx h1 h2 => cc_set2_ne h2.symm h1.symm
  have hw_ge3 : ∀ idx, c + 3 ≤ idx → ar_w[idx]? = ar_c[idx]? := fun idx h3 =>
    hw_ne idx (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) c) h3))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) c) h3))
  have hw_out : ∀ idx, idx < c ∨ c + 3 + sz.toNat ≤ idx → ar_w[idx]? = ar_c[idx]? := fun idx h =>
    h.elim (fun hl => hw_ne idx (Nat.ne_of_lt (Nat.lt_of_lt_of_le hl (Nat.le_add_right c 1)))
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le hl (Nat.le_add_right c 2))))
      (fun hr => hw_ge3 idx (Nat.le_trans (Nat.le_add_right _ _) hr))
  have hw_srch : ar_w[c + 1]? = some 2#32 := List.getElem?_set_self (List.length_set.symm ▸ hc1)
  have hw_sz : ar_w[c + 2]? = some (BitVec.ofNat 32 nsz.toNat) := by
    rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.add_lt_add_left (by decide) c)),
      List.getElem?_set_self hc2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hc_lt2 : c < c + 2 := Nat.lt_add_of_pos_right (by decide : 0 < 2)
  have hc_lt3 : c < c + 3 := Nat.lt_add_of_pos_right (by decide : 0 < 3)
  have hp_ge := Nat.add_assoc c 3 2 ▸ cc_cref_sz_m1_ge (c := c) hsz3
  have hp_gt0 : c < c + 3 + sz.toNat - 1 :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3 + 2)) hp_ge
  rcases hcase with ⟨hsh0, rfl, rfl⟩ | ⟨hsh1, rfl, rfl⟩
  · refine cc_shrink_post hok_fg href hng hsz hhdr hnsz3 hnsz_lt
      (by rw [List.length_set, List.length_set, har_w_l]) harc_l hout_c hcopy_c htmp_lt htmp_nd
      htmp_ent (ite_eq_left hsh0).symm
      (List.getElem?_set_self (by rw [List.length_set, har_w_l, ← harc_l]; exact hc0))
      ((cc_set2_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 5) c)
        hp_ge)) (Nat.ne_of_lt (Nat.lt_succ_self c))).trans hw_srch)
      ((cc_set2_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 5) c)
        hp_ge)) (Nat.ne_of_lt hc_lt2)).trans hw_sz)
      (fun idx hidx =>
        have hlt_pad : c + 3 + idx < c + 3 + sz.toNat - 1 :=
          Nat.add_sub_assoc (Nat.le_trans (by decide : 1 ≤ 3) hsz3) (c + 3) ▸
            Nat.add_lt_add_left (Nat.lt_of_lt_of_le hidx
              (Nat.le_sub_of_add_le (Nat.succ_le_of_lt hnsz_lt))) (c + 3)
        (cc_set2_ne (Nat.ne_of_gt hlt_pad)
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le hc_lt3 (Nat.le_add_right _ _)))).trans
            (hw_ge3 _ (Nat.le_add_right _ _)))
      (fun _ => ⟨(List.getElem?_set_ne (Nat.ne_of_lt hp_gt0)).trans
          (List.getElem?_set_self (har_w_l.symm ▸ harc_l.symm ▸ cc_cref_sz_m1_lt hsz3 hsz_ar)),
        fun idx h1 h2 => (cc_set2_ne (Nat.ne_of_gt h2)
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le hc_lt3 (Nat.le_trans (Nat.le_add_right _ _) h1)))).trans
            (hw_ge3 idx (Nat.le_trans (Nat.le_add_right _ _) h1))⟩)
      (fun hne => absurd hsh0 hne)
      (fun idx hi => (cc_set2_ne
          (hi.elim (fun hl => Nat.ne_of_gt (Nat.lt_trans hl hp_gt0))
            (fun hr => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
              (Nat.lt_of_lt_of_le (by decide : 0 < 3) hsz3) (Nat.le_add_left _ _)) (by decide))
              hr)))
          (hi.elim Nat.ne_of_gt (fun hr => Nat.ne_of_lt
            (Nat.lt_of_lt_of_le hc_lt3 (Nat.le_trans (Nat.le_add_right _ _) hr))))).trans
        (hw_out idx hi))
  · refine cc_shrink_post hok_fg href hng hsz hhdr hnsz3 hnsz_lt har_w_l harc_l hout_c hcopy_c
      htmp_lt htmp_nd htmp_ent (ite_eq_right hsh1).symm
      (by rw [hw_ne c (Nat.ne_of_lt (Nat.lt_succ_self c)) (Nat.ne_of_lt hc_lt2),
          hout_c c (Or.inl hc_lt3), hhdr]
          unfold arenaHdr; rw [List.getElem?_eq_getElem (harc_l.symm ▸ hc0), Option.getD_some])
      hw_srch hw_sz (fun idx _ => hw_ge3 _ (Nat.le_add_right _ _)) (fun h0' => absurd h0' hsh1)
      (fun _ idx h1 _ => hw_ge3 idx (Nat.le_trans (Nat.le_add_right _ _) h1)) hw_out
private theorem cc_v2_nsz3_wp
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    {hf : FullHdr} {vsf : ArrVals} {cref hdr sz nsz : BitVec 32} {mf : Mem 64}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 hf vsf) (hnsz3 : 3 ≤ nsz.toNat)
    (hnsz_lt : nsz.toNat < sz.toNat)
    (href : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat)
    (hng : arenaClauseGarb vsf.arena cref.toNat = false)
    (hsz : arenaClauseSize vsf.arena cref.toNat = sz.toNat)
    (hhdr : hdr = arenaHdr vsf.arena cref.toNat)
    (htmp_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vsf.tmp_lits.take nsz.toNat).map BitVec.toNat)))
    (htmp_nd : (((vsf.tmp_lits.take nsz.toNat).map BitVec.toNat).map (· / 2)).Nodup)
    (htmp_lt : ∀ l ∈ (vsf.tmp_lits.take nsz.toNat).map BitVec.toNat, l < 2 * hf.cur_vars.toNat)
    (hmf : CcMem F hp hf vsf R mf) (hQ : CcPostQ F F0 F_cur hp h0 refs0 gu23 R Q) :
    wp Γ Q X (ccV2Nsz3CopyAst hp h0.arena h0.tmp_lits cref nsz
      (ccV2Nsz3ShrinkAst h0.arena cref hdr sz nsz)) mf := by
  have hb := hok.2.1; have hlen := hok.2.2.1; have hw := hok.2.2.2.1
  have hcfg : h0.CfgEq hf := hok.1.hdr.cfg
  have hal : hf.arena_len.toNat ≤ vsf.arena.length :=
    (hlen .arena (by decide)).symm ▸ hb.arena_len_le
  have hwf := hw.arena.refs_wf cref.toNat href
  have hsz_ar : cref.toNat + 3 + sz.toNat ≤ vsf.arena.length :=
    Nat.le_trans (hsz ▸ hwf.2.2.1) (Nat.le_trans hwf.2.2.2.1 hal)
  have hsz_cv : sz.toNat ≤ hf.cur_vars.toNat :=
    hsz ▸ cc_clause_len_le_cv hal hw.arena hok.2.2.2.2.2.1 href hng
  refine cc_v2_nsz3_copy_wp hMarkAdd hcfg hb (hlen .flags (by decide))
    (hlen .glue_used (by decide)) hok.2.2.2.2.2.2.2 (hlen .tmp_lits (by decide))
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hnsz_lt) _) hsz_ar)
    (Nat.le_trans (Nat.le_of_lt hnsz_lt) hsz_cv) (cc_carve_nsz3 hcfg hmf)
    fun ar_c fl_c gu_c mc hinv => ?_
  have hok_fg := cc_set_fl_gu_ok hok hinv.2.1.1.2 hinv.2.1.2.1 hinv.2.1.2.2
  refine cc_v2_nsz3_shrink_core_wp (Nat.le_of_lt (Nat.lt_of_le_of_lt hnsz3 hnsz_lt))
    (hinv.2.1.1.1.symm ▸ hsz_ar) (sep_r2 hinv.1) fun hdr_s ar_s m_end hcase hm_end => ?_
  have hps := cc_shrink_post_case hok_fg href hng hsz hhdr hnsz3 hnsz_lt hinv.2.1.1.1
    (hinv.2.1.1.1.symm ▸ hsz_ar) hinv.2.2.2.1 hinv.2.2.2.2 htmp_lt htmp_nd htmp_ent hcase
  have href_s : cref.toNat ∈ arenaClauseRefs ar_s hf.arena_len.toNat := by
    have h1 := hps.1.2.2.2.2.2.2.1; change arenaClauseRefs ar_s hf.arena_len.toNat = refs0 at h1
    rw [h1, ← hok_fg.2.2.2.2.2.2.1]; exact href
  exact hQ true hf (((vsf.set .arena (ar_s.set cref.toNat (hdr_s ||| 0x01000000#32))).set
    .flags fl_c).set .glue_used gu_c) m_end
    (cc_nsz3_sub_ok hps.1 href_s hps.2.2.2 hps.2.2.1 hps.2.1).1
    Bool.noConfusion (cc_uncarve_nsz3 (vs := vsf) hcfg (sep_r2 hm_end))

/-! ## 4. Filter & Post-Scan Sub-Proofs (`cc_v2_filter_wp`, `cc_v2_post_scan_wp`) -/

private noncomputable def ccDropElimFlagAst (valsPtr flPtr : BitVec 64) (drop : Val i32)
    (cont : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ => cont) .nil) fun J =>
  ccQL (.lshr i32) (.var drop, .imm 1, ()) fun p =>
  ccQL (.shl i32) (.var p.1, .imm 1, ()) fun p =>
  ccQZ32 (.var p.1) fun p => ccQA64 (.var valsPtr) (.var p.1) fun p => .load i8 (.var p.1) fun ld =>
  ccQTr (.imm 0) fun p1 => ccQL (.sext 8 32) (.var ld, ()) fun p2 =>
  ccQL (.sext 8 32) (.var p1.1, ()) fun p3 => ccQC32 .eq (.var p2.1) (.var p3.1) fun p4 =>
  .jnz (.var p4.1)
    (ccQL (.lshr i32) (.var drop, .imm 1, ()) fun p => ccQZ32 (.var p.1) fun p =>
    ccQM64 (.var p.1) (.imm 4) fun p => ccQA64 (.var flPtr) (.var p.1) fun p5 =>
    ccQL (.lshr i32) (.var drop, .imm 1, ()) fun p => ccQZ32 (.var p.1) fun p =>
    ccQM64 (.var p.1) (.imm 4) fun p => ccQA64 (.var flPtr) (.var p.1) fun p6 =>
    .load i32 (.var p6.1) fun ld2 => ccQO32 (.var ld2) (.imm 16) fun p7 =>
    .store (.var p7.1) (.var p5.1) (.jump J.1 ()))
    (.jump J.1 ())
private noncomputable def ccV2FilterLoopAst (arPtr valsPtr tmpPtr : BitVec 64)
    (cref sz drop : Val i32) (cont : Val i32 → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .group (sig := [[i32, i32]]) (fun Lf => .cons (fun p =>
    ccQC32 .ult (.var p.1) (.var sz) fun p1 => .jnz (.var p1.1)
      (ccQZ32 (.var cref) fun p2 => ccQA64 (.var p2.1) (.imm 3) fun p3 =>
      ccQZ32 (.var p.1) fun p4 => ccQA64 (.var p3.1) (.var p4.1) fun p5 =>
      ccQM64 (.var p5.1) (.imm 4) fun p6 => ccQA64 (.var arPtr) (.var p6.1) fun p7 =>
      .load i32 (.var p7.1) fun ld =>
      .group (sig := [[i32]]) (fun _ => .cons (fun q =>
        ccQA32 (.var p.1) (.imm 1) fun p8 => .jump Lf.1 (.var p8.1, .var q.1, ())) .nil) fun J =>
      ccQC32 .ne (.var ld) (.var drop) fun p9 => .jnz (.var p9.1)
        (ccQZ32 (.var ld) fun p10 => ccQA64 (.var valsPtr) (.var p10.1) fun p11 =>
        .load i8 (.var p11.1) fun ldv => ccQTr (.imm 0) fun p12 =>
        ccQL (.sext 8 32) (.var ldv, ()) fun p13 => ccQL (.sext 8 32) (.var p12.1, ()) fun p14 =>
        ccQC32 .eq (.var p13.1) (.var p14.1) fun p15 => .jnz (.var p15.1)
          (ccQZ32 (.var p.2.1) fun p16 => ccQM64 (.var p16.1) (.imm 4) fun p17 =>
          ccQA64 (.var tmpPtr) (.var p17.1) fun p18 => .store (.var ld) (.var p18.1)
            (ccQA32 (.var p.2.1) (.imm 1) fun p19 => .jump J.1 (.var p19.1, ())))
          (.jump J.1 (.var p.2.1, ())))
        (.jump J.1 (.var p.2.1, ())))
      (cont p.2.1)) .nil) fun Lf => .jump Lf.1 (.imm 0, .imm 0, ())
private noncomputable def ccV2FilterAst (hp arPtr valsPtr flPtr tmpPtr : BitVec 64)
    (cref hdr sz drop : Val i32) : Expr Val Cont [.bool] :=
  ccDropElimFlagAst valsPtr flPtr drop
    (ccV2FilterLoopAst arPtr valsPtr tmpPtr cref sz drop fun nsz =>
      ccQC32 .ule (.var nsz) (.imm 2) fun p20 => .jnz (.var p20.1)
        (ccV2Nsz2Ast hp arPtr tmpPtr cref hdr sz)
        (ccV2Nsz3CopyAst hp arPtr tmpPtr cref nsz (ccV2Nsz3ShrinkAst arPtr cref hdr sz nsz)))
private def CcFiltLoopInv (arPtr valsPtr tmpPtr : BitVec 64) (cref sz drop_f : BitVec 32)
    (ar tmp0 : List (BitVec 32)) (vals : List (BitVec 8)) (R_fl : Mem 64 → Prop)
    (i nsz : BitVec 32) (tmp' : List (BitVec 32)) (mf : Mem 64) : Prop :=
  (array (t := i32) arPtr ar ⋆ (array (t := i8) valsPtr vals ⋆
    (array (t := i32) tmpPtr tmp' ⋆ R_fl))) mf ∧
  ((tmp'.length = tmp0.length ∧ i.toNat ≤ sz.toNat) ∧ (nsz.toNat ≤ i.toNat ∧
    (tmp'.take nsz.toNat).map BitVec.toNat =
      ((arenaClauseLits ar cref.toNat).take i.toNat).filter
        (fun l => l != drop_f.toNat && (vals[l]?.getD 0#8 == 0#8))))
private def CcFiltJoinInv (arPtr valsPtr tmpPtr : BitVec 64) (cref drop_f : BitVec 32)
    (ar tmp0 : List (BitVec 32)) (vals : List (BitVec 8)) (R_fl : Mem 64 → Prop)
    (i_n : Nat) (nsz' : BitVec 32) (tmp'' : List (BitVec 32)) (mj' : Mem 64) : Prop :=
  (array (t := i32) arPtr ar ⋆ (array (t := i8) valsPtr vals ⋆
    (array (t := i32) tmpPtr tmp'' ⋆ R_fl))) mj' ∧
  (tmp''.length = tmp0.length ∧ nsz'.toNat ≤ i_n + 1 ∧
    (tmp''.take nsz'.toNat).map BitVec.toNat =
      ((arenaClauseLits ar cref.toNat).take (i_n + 1)).filter
        (fun l => l != drop_f.toNat && (vals[l]?.getD 0#8 == 0#8)))
private theorem cc_v2_filter_post {hf : FullHdr} {vsf : ArrVals} {cref sz drop_f : BitVec 32}
    {unass : List Nat} {i nsz : BitVec 32} {tmp' : List (BitVec 32)}
    (hb : DenseHdrBounds hf) (hw : CoreWitnessInv F0 F_cur hf vsf)
    (hnd : ArenaVarsNodup hf.arena_len.toNat vsf.arena) (hfr : ForwardDenseFrame h0 hf)
    (href : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat)
    (hng : arenaClauseGarb vsf.arena cref.toNat = false)
    (hsz : arenaClauseSize vsf.arena cref.toNat = sz.toNat)
    (hal : hf.arena_len.toNat ≤ vsf.arena.length)
    (hsz_cv : arenaClauseSize vsf.arena cref.toNat ≤ hf.cur_vars.toNat)
    (hdrop_mem : drop_f.toNat ∈ unass)
    (hunass_eq : unass = (arenaClauseLits vsf.arena cref.toNat).filter
      (fun l => vsf.values[l]?.getD 0#8 == 0#8))
    (hno_pos : ∀ l ∈ arenaClauseLits vsf.arena cref.toNat, vsf.values[l]?.getD 0#8 ≠ 1#8)
    (hunass3 : 3 ≤ unass.length)
    (hent_drop : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((arenaClauseLits vsf.arena cref.toNat).filter (· != drop_f.toNat))))
    (htl' : tmp'.length = hf.max_vars.toNat) (hi_eq : i.toNat = sz.toNat)
    (hnsz_le : nsz.toNat ≤ i.toNat)
    (hfilt : (tmp'.take nsz.toNat).map BitVec.toNat =
      ((arenaClauseLits vsf.arena cref.toNat).take i.toNat).filter
        (fun l => l != drop_f.toNat && (vsf.values[l]?.getD 0#8 == 0#8))) :
    (tmp'.take nsz.toNat).map BitVec.toNat = unass.filter (· != drop_f.toNat) ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause ((tmp'.take nsz.toNat).map BitVec.toNat)) ∧
    2 ≤ nsz.toNat ∧ nsz.toNat < sz.toNat := by
  have hwf := hw.arena.refs_wf cref.toNat href
  have hcl_len : (arenaClauseLits vsf.arena cref.toNat).length = sz.toNat := by
    rw [arenaClauseLits_length (Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1 hal)), hsz]
  have htmp_eq : (tmp'.take nsz.toNat).map BitVec.toNat = unass.filter (· != drop_f.toNat) := by
    rw [hi_eq, ← hcl_len, List.take_length] at hfilt
    have heq_f : (arenaClauseLits vsf.arena cref.toNat).filter
        (fun l => l != drop_f.toNat && (vsf.values[l]?.getD 0#8 == 0#8)) =
        ((arenaClauseLits vsf.arena cref.toNat).filter (· != drop_f.toNat)).filter
          (fun l => vsf.values[l]?.getD 0#8 == 0#8) := by
      rw [← List.filter_filter]; exact cc_unass_filter_comm.symm
    rw [hfilt, heq_f, cc_unass_filter_comm, ← hunass_eq]
  have hfilt_c : ((arenaClauseLits vsf.arena cref.toNat).filter
      (· != drop_f.toNat)).filter (fun l => vsf.values[l]?.getD 0#8 == 0#8) =
      (tmp'.take nsz.toNat).map BitVec.toNat := by rw [htmp_eq, hunass_eq, ← cc_unass_filter_comm]
  have htmp_ent' : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((tmp'.take nsz.toNat).map BitVec.toNat)) := by
    rw [← hfilt_c]
    exact cc_filter_false_entails hent_drop fun l hl hf_eq =>
      cc_vals_eq0_false_sound (level0ValsSound_of_core hw hfr.cur_level_zero)
        (hw.arena.lits_lt cref.toNat href hng l (List.mem_filter.mp hl).1)
        (hno_pos l (List.mem_filter.mp hl).1) hf_eq
  have hnd_u : unass.Nodup :=
    hunass_eq ▸ (list_nodup_of_map (· / 2) (hnd cref.toNat href hng)).filter _
  have hlen_u : (unass.filter (· != drop_f.toNat)).length = unass.length - 1 := by
    rw [← hnd_u.erase_eq_filter drop_f.toNat]; exact List.length_erase_of_mem hdrop_mem
  have hnsz_le_tl : nsz.toNat ≤ tmp'.length :=
    htl'.symm ▸ Nat.le_trans (hi_eq ▸ hnsz_le) (Nat.le_trans (hsz ▸ hsz_cv) hb.cur_vars_le)
  have hlen_tmp : nsz.toNat = unass.length - 1 := by
    have h1 := congrArg List.length htmp_eq
    rwa [List.length_map, List.length_take, Nat.min_eq_left hnsz_le_tl, hlen_u] at h1
  have hunass_le : unass.length ≤ sz.toNat := by
    rw [hunass_eq, ← hcl_len]; exact List.length_filter_le _ _
  exact ⟨htmp_eq, htmp_ent', hlen_tmp.symm ▸ Nat.le_sub_of_add_le hunass3,
    hlen_tmp.symm ▸ Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hunass3)
      (by decide)) hunass_le⟩
private theorem cc_drop_elim_flag_wp {valsPtr flPtr : BitVec 64} {drop_f : BitVec 32}
    {vals : List (BitVec 8)} {fl0 : List (BitVec 32)} {R_df : Mem 64 → Prop} {mf : Mem 64}
    {cont : Expr Val Cont [.bool]}
    (hdrop_v0 : ((drop_f >>> (1 : Nat)) <<< (1 : Nat)).toNat < vals.length)
    (hdrop_fl : (drop_f >>> (1 : Nat)).toNat < fl0.length)
    (hmf : (array (t := i8) valsPtr vals ⋆ (array (t := i32) flPtr fl0 ⋆ R_df)) mf)
    (hCont : ∀ (fl1 : List (BitVec 32)) (mf1 : Mem 64), fl1.length = fl0.length →
      (array (t := i8) valsPtr vals ⋆ (array (t := i32) flPtr fl1 ⋆ R_df)) mf1 →
      wp Γ Q X cont mf1) : wp Γ Q X (ccDropElimFlagAst valsPtr flPtr drop_f cont) mf := by
  unfold ccDropElimFlagAst
  refine wp_join_state0 (α := List (BitVec 32))
    (fun fl1 mf1 => fl1.length = fl0.length ∧
      (array (t := i8) valsPtr vals ⋆ (array (t := i32) flPtr fl1 ⋆ R_df)) mf1)
    (fun _ fl1 mf1 h1 => hCont fl1 mf1 h1.1 h1.2)
    (fun _ hJf => by
      refine ⟨vals[((drop_f >>> (1 : Nat)) <<< (1 : Nat)).toNat]'hdrop_v0,
        cc_ld_ar (by decide) (cc_addr_u8 valsPtr _) hdrop_v0 hmf, ?_⟩
      refine ⟨fun _ => ⟨fl0[(drop_f >>> (1 : Nat)).toNat]'hdrop_fl,
        cc_ld_ar (by decide) (cc_addr_u32 flPtr _) hdrop_fl (sep_r2 hmf), ?_⟩,
        fun _ => hJf fl0 mf ⟨rfl, hmf⟩⟩
      exact cc_st_ar (by decide) (cc_addr_u32 flPtr _) hdrop_fl (sep_r2 hmf) fun m' hm' =>
        hJf _ m' ⟨List.length_set, sep_r2 hm'⟩)
private theorem cc_filt_step_facts {cl : List Nat} {vals : List (BitVec 8)}
    {tmp : List (BitVec 32)} {i nsz l_i drop_f : BitVec 32}
    (hi_cl : i.toNat < cl.length) (hget : cl[i.toNat]'hi_cl = l_i.toNat)
    (hli_v : l_i.toNat < vals.length) (hnsz_tmp : nsz.toNat < tmp.length)
    (hnsz1 : (nsz + 1#32).toNat = nsz.toNat + 1)
    (hfilt : (tmp.take nsz.toNat).map BitVec.toNat =
      (cl.take i.toNat).filter (fun l => l != drop_f.toNat && (vals[l]?.getD 0#8 == 0#8))) :
    (l_i = drop_f → (tmp.take nsz.toNat).map BitVec.toNat =
      (cl.take (i.toNat + 1)).filter (fun l => l != drop_f.toNat && (vals[l]?.getD 0#8 == 0#8))) ∧
    (l_i ≠ drop_f → vals[l_i.toNat]'hli_v = 0#8 →
      ((tmp.set nsz.toNat l_i).take (nsz + 1#32).toNat).map BitVec.toNat =
        (cl.take (i.toNat + 1)).filter (fun l => l != drop_f.toNat && (vals[l]?.getD 0#8 == 0#8))) ∧
    (vals[l_i.toNat]'hli_v ≠ 0#8 → (tmp.take nsz.toNat).map BitVec.toNat =
      (cl.take (i.toNat + 1)).filter
        (fun l => l != drop_f.toNat && (vals[l]?.getD 0#8 == 0#8))) := by
  refine ⟨fun heq => ?_, fun hne hz0 => ?_, fun hnz0 => ?_⟩
  · rw [List.take_succ_eq_append_getElem hi_cl, hget, List.filter_append, ← hfilt]
    simp [congrArg BitVec.toNat heq]
  · have hzt : (vals[l_i.toNat]?.getD 0#8 == 0#8) = true := by
      rw [List.getElem?_eq_getElem hli_v, Option.getD_some, hz0]; rfl
    have hlen_set : nsz.toNat + 1 ≤ (tmp.set nsz.toNat l_i).length :=
      List.length_set.symm ▸ Nat.succ_le_of_lt hnsz_tmp
    rw [hnsz1, List.take_succ_eq_append_getElem hlen_set, List.map_append, List.map_singleton,
      List.take_set_of_le (Nat.le_refl _), List.getElem_set_self (List.length_set.symm ▸ hnsz_tmp),
      hfilt, List.take_succ_eq_append_getElem hi_cl, hget, List.filter_append]
    simp [bne_iff_ne.mpr (fun h => hne (BitVec.eq_of_toNat_eq h)), hzt]
  · have hzf : (vals[l_i.toNat]?.getD 0#8 == 0#8) = false := by
      rw [List.getElem?_eq_getElem hli_v, Option.getD_some]; exact beq_false_of_ne hnz0
    rw [List.take_succ_eq_append_getElem hi_cl, hget, List.filter_append, ← hfilt]; simp [hzf]
private theorem cc_v2_filter_loop_wp {arPtr valsPtr tmpPtr : BitVec 64}
    {cref sz drop_f : BitVec 32} {ar tmp0 : List (BitVec 32)} {vals : List (BitVec 8)}
    {R_fl : Mem 64 → Prop} {mf1 : Mem 64} {cont : Val i32 → Expr Val Cont [.bool]}
    (hsz_mv : sz.toNat < 2 * dimacsBound) (hsz_ar : cref.toNat + 3 + sz.toNat ≤ ar.length)
    (hcl_len : (arenaClauseLits ar cref.toNat).length = sz.toNat) (hsz_tmp : sz.toNat ≤ tmp0.length)
    (hlit_at : ∀ idx (hidx : idx < sz.toNat),
      (arenaClauseLits ar cref.toNat)[idx]'(hcl_len.symm ▸ hidx) =
        (ar[cref.toNat + 3 + idx]'(cc_cref3_i_lt hidx hsz_ar)).toNat ∧
      (ar[cref.toNat + 3 + idx]'(cc_cref3_i_lt hidx hsz_ar)).toNat < vals.length)
    (hmf1 : (array (t := i32) arPtr ar ⋆ (array (t := i8) valsPtr vals ⋆
      (array (t := i32) tmpPtr tmp0 ⋆ R_fl))) mf1)
    (hCont : ∀ (i nsz : BitVec 32) (tmp' : List (BitVec 32)) (m_i : Mem 64),
      i.toNat = sz.toNat → CcFiltLoopInv arPtr valsPtr tmpPtr cref sz drop_f ar tmp0 vals R_fl
        i nsz tmp' m_i → wp Γ Q X (cont nsz) m_i) :
    wp Γ Q X (ccV2FilterLoopAst arPtr valsPtr tmpPtr cref sz drop_f cont) mf1 := by
  unfold ccV2FilterLoopAst
  refine wp_while_state (α := BitVec 32 × BitVec 32 × List (BitVec 32))
    (fun x => (x.1, x.2.1, ())) (fun x => sz.toNat - x.1.toNat)
    (fun st mf => CcFiltLoopInv arPtr valsPtr tmpPtr cref sz drop_f ar tmp0 vals R_fl
      st.1 st.2.1 st.2.2 mf)
    (fun _ hLf => hLf (0#32, 0#32, tmp0) mf1 ⟨hmf1, ⟨rfl, Nat.zero_le _⟩, Nat.zero_le _, by simp⟩)
    (fun _ st m_i hfi hLf => ?_)
  dsimp only [Blocks.get]
  refine ⟨fun hlt_b => ?_, fun hnlt_b =>
    hCont st.1 st.2.1 st.2.2 m_i (cc_eq_of_le_nlt hfi.2.1.2 (cc_ult_f hnlt_b)) hfi⟩
  have hi_lt : st.1.toNat < sz.toNat := cc_ult_t hlt_b
  have hcri := cc_cref3_i_lt hi_lt hsz_ar
  have hlit := hlit_at st.1.toNat hi_lt
  have hi1 := cc_add1_32 hi_lt (Nat.le_refl _) hsz_mv
  have hnsz_lt_sz : st.2.1.toNat < sz.toNat := Nat.lt_of_le_of_lt hfi.2.2.1 hi_lt
  have hnsz_tmp : st.2.1.toNat < st.2.2.length :=
    hfi.2.1.1.symm ▸ Nat.lt_of_lt_of_le hnsz_lt_sz hsz_tmp
  have hnsz1 := cc_add1_32 hnsz_lt_sz (Nat.le_refl _) hsz_mv
  let l_i := ar[cref.toNat + 3 + st.1.toNat]'hcri
  have hfs := cc_filt_step_facts (hcl_len.symm ▸ hi_lt) hlit.1 hlit.2 hnsz_tmp hnsz1 hfi.2.2.2
  exact ⟨l_i, cc_ld_ar (by decide) (cc_addr_c3i arPtr cref st.1) hcri hfi.1,
    wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32)) (fun x => (x.1, ()))
      (fun st2 mj' => CcFiltJoinInv arPtr valsPtr tmpPtr cref drop_f ar tmp0 vals R_fl
        st.1.toNat st2.1 st2.2 mj')
      (fun _ st2 mj' h2 => hLf (st.1 + 1#32, st2.1, st2.2) mj' (hi1 ▸ cc_sub_succ_lt hi_lt)
        ⟨h2.1, ⟨h2.2.1, hi1 ▸ Nat.succ_le_of_lt hi_lt⟩, hi1 ▸ h2.2.2.1, hi1 ▸ h2.2.2.2⟩)
      (fun _ hJ52 => by
        refine ⟨fun hne_b => ⟨vals[l_i.toNat]'hlit.2,
          cc_ld_ar (by decide) (cc_addr_u8 valsPtr l_i) hlit.2 (sep_r2 hfi.1), ?_⟩,
          fun heq_b => hJ52 (st.2.1, st.2.2) m_i
            ⟨hfi.1, hfi.2.1.1, Nat.le_succ_of_le hfi.2.2.1, hfs.1 (cc_ne_f heq_b)⟩⟩
        exact ⟨fun hz_b => cc_st_ar (by decide) (cc_addr_u32 tmpPtr st.2.1) hnsz_tmp
            (sep_r3 hfi.1) fun m_s hm_s => hJ52 (st.2.1 + 1#32, st.2.2.set st.2.1.toNat l_i) m_s
              ⟨sep_u3 hm_s, List.length_set.trans hfi.2.1.1, hnsz1 ▸ Nat.succ_le_succ hfi.2.2.1,
                hfs.2.1 (cc_ne_t hne_b) (cc_sgn0_eq_t hz_b)⟩,
          fun hnz_b => hJ52 (st.2.1, st.2.2) m_i
            ⟨hfi.1, hfi.2.1.1, Nat.le_succ_of_le hfi.2.2.1, hfs.2.2 (cc_sgn0_eq_f hnz_b)⟩⟩)⟩
private theorem cc_v2_filter_wp (hF : FwdFrameOk F)
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    {hf : FullHdr} {vsf : ArrVals} {cref hdr sz drop_f : BitVec 32} {unass : List Nat}
    {mf : Mem 64} (hok : CcStateOk F0 F_cur h0 refs0 gu23 hf vsf)
    (href : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat)
    (hng : arenaClauseGarb vsf.arena cref.toNat = false)
    (hsz : arenaClauseSize vsf.arena cref.toNat = sz.toNat)
    (hhdr : hdr = arenaHdr vsf.arena cref.toNat)
    (hdrop_lt : drop_f.toNat < 2 * hf.cur_vars.toNat) (hdrop_mem : drop_f.toNat ∈ unass)
    (hunass_eq : unass = (arenaClauseLits vsf.arena cref.toNat).filter
      (fun l => vsf.values[l]?.getD 0#8 == 0#8))
    (hno_pos : ∀ l ∈ arenaClauseLits vsf.arena cref.toNat, vsf.values[l]?.getD 0#8 ≠ 1#8)
    (hunass3 : 3 ≤ unass.length)
    (hent_drop : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((arenaClauseLits vsf.arena cref.toNat).filter (· != drop_f.toNat))))
    (hmf : CcMem F hp hf vsf R mf) (hQ : CcPostQ F F0 F_cur hp h0 refs0 gu23 R Q) :
    wp Γ Q X (ccV2FilterAst hp h0.arena h0.values h0.flags h0.tmp_lits cref hdr sz drop_f) mf := by
  have hb := hok.2.1; have hlen := hok.2.2.1; have hw := hok.2.2.2.1
  have hnd := hok.2.2.2.2.2.1; have hcfg : h0.CfgEq hf := hok.1.hdr.cfg
  have hvals_len : vsf.values.length = 2 * hf.max_vars.toNat := hlen .values (by decide)
  have hfl_len : vsf.flags.length = hf.max_vars.toNat := hlen .flags (by decide)
  have htmp_len : vsf.tmp_lits.length = hf.max_vars.toNat := hlen .tmp_lits (by decide)
  have hal : hf.arena_len.toNat ≤ vsf.arena.length :=
    (hlen .arena (by decide)).symm ▸ hb.arena_len_le
  have hwf := hw.arena.refs_wf cref.toNat href
  have hsz_ar : cref.toNat + 3 + sz.toNat ≤ vsf.arena.length :=
    Nat.le_trans (hsz ▸ hwf.2.2.1) (Nat.le_trans hwf.2.2.2.1 hal)
  have hsz_cv := cc_clause_len_le_cv hal hw.arena hnd href hng
  have hsz_mv : sz.toNat ≤ hf.max_vars.toNat := Nat.le_trans (hsz ▸ hsz_cv) hb.cur_vars_le
  unfold ccV2FilterAst
  refine cc_drop_elim_flag_wp
    (hvals_len.symm ▸ cc_drop_v0_lt hdrop_lt hb.cur_vars_le hb.max_vars_lt)
    (hfl_len.symm ▸ cc_drop_fl_lt hdrop_lt hb.cur_vars_le)
    (sep_body_to_df (cc_carve_bodyR hcfg hmf)) fun fl1 mf1 hfl1' hmf1 => ?_
  have hok1 := cc_set_flags_ok hok (hfl1'.trans hfl_len)
  refine cc_v2_filter_loop_wp (Nat.lt_of_le_of_lt hsz_mv hb.max_vars_lt) hsz_ar
    (by rw [arenaClauseLits_length (hsz.symm ▸ hsz_ar), hsz]) (htmp_len.symm ▸ hsz_mv)
    (fun idx hidx =>
      have hl := cc_lit_at_c3i hal hw.arena href hng hsz hsz_ar hidx
      ⟨hl.1, hvals_len.symm ▸ cc_lit_lt_2mv hl.2 hb.cur_vars_le⟩)
    (sep_body_to_fl (sep_body_of_df hmf1)) fun i nsz tmp' m_i hi_eq hfi => ?_
  have htl' : tmp'.length = hf.max_vars.toNat := hfi.2.1.1.trans htmp_len
  have hm_f' := cc_uncarve_bodyR_mod (vs := vsf) (vs' := (vsf.set .flags fl1).set .tmp_lits tmp')
    hcfg (cc_set_out2 .flags .tmp_lits (by decide) (by decide) fl1 tmp') (sep_body_of_fl hfi.1)
  have hfp := cc_v2_filter_post hb hw hnd hok.1 href hng hsz hal hsz_cv hdrop_mem hunass_eq hno_pos
    hunass3 hent_drop htl' hi_eq hfi.2.2.1 hfi.2.2.2
  have htmp_lt : ∀ l ∈ (tmp'.take nsz.toNat).map BitVec.toNat, l < 2 * hf.cur_vars.toNat :=
    fun l hl => by
      rw [hfp.1, hunass_eq] at hl
      exact hw.arena.lits_lt cref.toNat href hng l (List.mem_filter.mp (List.mem_filter.mp hl).1).1
  refine ⟨fun hle2_b => ?_, fun hgt2_b => ?_⟩
  · have hnsz_eq2 : nsz.toNat = 2 := Nat.le_antisymm (cc_ule_t hle2_b) hfp.2.2.1
    exact cc_v2_nsz2_wp hF hDec hMarkAdd hAddBin (cc_set_tmp_ok hok1 htl')
      (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_le_of_lt hfp.2.2.1 hfp.2.2.2)) hsz_mv) href hhdr
      (hnsz_eq2 ▸ hfp.2.1) (hnsz_eq2 ▸ htmp_lt) hm_f' hQ
  · have htmp_nd : (((tmp'.take nsz.toNat).map BitVec.toNat).map (· / 2)).Nodup := by
      rw [hfp.1, hunass_eq]; exact fwd_filter_nodup (fwd_filter_nodup (hnd cref.toNat href hng))
    exact cc_v2_nsz3_wp hMarkAdd (cc_set_tmp_ok hok1 htl') (Nat.lt_of_not_ge (cc_ule_f hgt2_b))
      hfp.2.2.2 href hng hsz hhdr hfp.2.1 htmp_nd htmp_lt hm_f' hQ
private noncomputable def ccV2PostScanAst (hp arPtr valsPtr flPtr tmpPtr : BitVec 64)
    (cref hdr sz non_false unit : Val i32) (subsumed : Val .bool) (drop : Val i32) :
    Expr Val Cont [.bool] :=
  .jnz (.var subsumed)
    (ccRetireGarbAst hp arPtr cref hdr sz
      (ccQA64 (.var hp) (.imm 1120) fun p => .load i64 (.var p.1) fun ld =>
      ccQA64 (.var ld) (.imm 1) fun p => ccQA64 (.var hp) (.imm 1120) fun p1 =>
      .store (.var p.1) (.var p1.1) (.ret (.imm true, ()))))
    (ccQC32 .eq (.var drop) (.imm 4294967295) fun p => .jnz (.var p.1) (.ret (.imm true, ()))
      (ccQA64 (.var hp) (.imm 1128) fun p => .load i64 (.var p.1) fun ld =>
      ccQA64 (.var ld) (.imm 1) fun p => ccQA64 (.var hp) (.imm 1128) fun p1 =>
      .store (.var p.1) (.var p1.1)
        (ccQC32 .eq (.var non_false) (.imm 2) fun p => .jnz (.var p.1)
          (ccQX32 (.var unit) (.var drop) fun rem_u => ccRetireUnitAst hp arPtr cref hdr sz rem_u.1)
          (ccV2FilterAst hp arPtr valsPtr flPtr tmpPtr cref hdr sz drop))))
private theorem cc_post_scan_unit_ent {hf : FullHdr} {vsf : ArrVals} {cref unit drop_f : BitVec 32}
    {unass : List Nat} (hok : CcStateOk F0 F_cur h0 refs0 gu23 hf vsf)
    (href : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat)
    (hng : arenaClauseGarb vsf.arena cref.toNat = false) (hdrop_mem : drop_f.toNat ∈ unass)
    (hunass_eq : unass = (arenaClauseLits vsf.arena cref.toNat).filter
      (fun l => vsf.values[l]?.getD 0#8 == 0#8))
    (hno_pos : ∀ l ∈ arenaClauseLits vsf.arena cref.toNat, vsf.values[l]?.getD 0#8 ≠ 1#8)
    (hpair : ∃ a b, unass = [a, b] ∧ unit = BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b)
    (hent_drop : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((arenaClauseLits vsf.arena cref.toNat).filter (· != drop_f.toNat)))) :
    (unit ^^^ drop_f).toNat < 2 * hf.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(unit ^^^ drop_f).toNat]) := by
  obtain ⟨a, b, hun_eq, hunit_eq⟩ := hpair; rw [hun_eq] at hdrop_mem
  have hlit_cv : ∀ l ∈ unass, l < 2 * hf.cur_vars.toNat := fun l hl => by
    rw [hunass_eq] at hl
    exact hok.2.2.2.1.arena.lits_lt cref.toNat href hng l (List.mem_filter.mp hl).1
  have h2cv := cc_2cv_lt32 hok.2.1.cur_vars_le hok.2.1.max_vars_lt
  have ha_lt : a < 2 ^ 32 := Nat.lt_trans (hlit_cv a (hun_eq.symm ▸ List.mem_cons_self)) h2cv
  have hb_lt : b < 2 ^ 32 :=
    Nat.lt_trans (hlit_cv b (hun_eq.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)) h2cv
  have hnd_u : unass.Nodup :=
    hunass_eq ▸ (list_nodup_of_map (· / 2) (hok.2.2.2.2.2.1 cref.toNat href hng)).filter _
  have hab_ne : a ≠ b := fun h =>
    (List.nodup_cons.mp (hun_eq ▸ hnd_u)).1 (List.mem_singleton.mpr h)
  have hmem_ab : drop_f.toNat = a ∨ drop_f.toNat = b := by simpa using hdrop_mem
  have hrem_facts : (unit ^^^ drop_f).toNat < 2 * hf.cur_vars.toNat ∧
      ((arenaClauseLits vsf.arena cref.toNat).filter (· != drop_f.toNat)).filter
        (fun l => vsf.values[l]?.getD 0#8 == 0#8) = [(unit ^^^ drop_f).toNat] := by
    obtain ⟨hd_a, hr_b⟩ | ⟨hd_b, hr_a⟩ := cc_xor_pair_other ha_lt hb_lt hmem_ab
      (rem := unit ^^^ drop_f) (by rw [hunit_eq])
    · refine ⟨hr_b.symm ▸ hlit_cv b (hun_eq.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
      rw [cc_unass_filter_comm, ← hunass_eq, hun_eq, hd_a, hr_b]; simp [bne_iff_ne, hab_ne.symm]
    · refine ⟨hr_a.symm ▸ hlit_cv a (hun_eq.symm ▸ List.mem_cons_self), ?_⟩
      rw [cc_unass_filter_comm, ← hunass_eq, hun_eq, hd_b, hr_a]; simp [bne_iff_ne, hab_ne]
  refine ⟨hrem_facts.1, ?_⟩
  rw [← hrem_facts.2]
  exact cc_filter_false_entails hent_drop fun l hl hfl =>
    cc_vals_eq0_false_sound (level0ValsSound_of_core hok.2.2.2.1 hok.1.cur_level_zero)
      (hok.2.2.2.1.arena.lits_lt cref.toNat href hng l (List.mem_filter.mp hl).1)
      (hno_pos l (List.mem_filter.mp hl).1) hfl
private theorem cc_v2_post_scan_wp (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hFlush : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    {hf : FullHdr} {vsf : ArrVals} {cref hdr sz non_false unit drop_f : BitVec 32} {sub_b : Bool}
    {unass : List Nat} {mf : Mem 64} (hok : CcStateOk F0 F_cur h0 refs0 gu23 hf vsf)
    (hdm0 : h0.dense_mode ≠ 0#64) (href : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat)
    (hng : arenaClauseGarb vsf.arena cref.toNat = false)
    (hsz : arenaClauseSize vsf.arena cref.toNat = sz.toNat)
    (hhdr : hdr = arenaHdr vsf.arena cref.toNat)
    (hnf2 : 2 ≤ non_false.toNat) (hunass_len : unass.length = non_false.toNat)
    (hunass_eq : unass = (arenaClauseLits vsf.arena cref.toNat).filter
      (fun l => vsf.values[l]?.getD 0#8 == 0#8))
    (hno_pos : ∀ l ∈ arenaClauseLits vsf.arena cref.toNat, vsf.values[l]?.getD 0#8 ≠ 1#8)
    (hpair : non_false = 2#32 → ∃ a b, unass = [a, b] ∧
      unit = BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b)
    (hdrop : sub_b = false → drop_f ≠ 0xFFFFFFFF#32 →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((arenaClauseLits vsf.arena cref.toNat).filter (· != drop_f.toNat))) ∧
      drop_f.toNat < 2 * hf.cur_vars.toNat ∧ drop_f.toNat ∈ unass)
    (hmf : CcMem F hp hf vsf R mf) (hQ : CcPostQ F F0 F_cur hp h0 refs0 gu23 R Q) :
    wp Γ Q X (ccV2PostScanAst hp h0.arena h0.values h0.flags h0.tmp_lits
      cref hdr sz non_false unit sub_b drop_f) mf := by
  unfold ccV2PostScanAst
  refine ⟨fun _ => cc_retire_garb_wp hF hMarkRem hDec hok href hhdr hmf fun h1 vs1 m1 hok1 hm1 =>
      ⟨h1.fwd_sub_cnt, cc_ld_hdr (off := 1120) (by decide) (FullHdr.slice_fwd_sub_cnt h1)
        (sep_r (sep_r hm1)),
        cc_st_hdr (off := 1120) (by decide) (FullHdr.slice_fwd_sub_cnt h1)
          (FullHdr.set_fwd_sub_cnt_toBytes h1 _) (sep_r (sep_r hm1)) fun m2 hm2 =>
          hQ true (h1.set_fwd_sub_cnt (h1.fwd_sub_cnt + 1#64)) vs1 m2 (cc_set_fwd_sub_ok _ hok1)
            Bool.noConfusion (cc_mem_upd_hdr hF h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm2)⟩,
    fun hsub_f => ⟨fun _ => hQ true hf vsf mf hok Bool.noConfusion hmf, fun hdrop_b => ?_⟩⟩
  have hd := hdrop hsub_f (cc_eq_f hdrop_b)
  have hok1 := cc_set_fwd_str_ok (hf.fwd_str_cnt + 1#64) hok
  refine ⟨hf.fwd_str_cnt, cc_ld_hdr (off := 1128) (by decide) (FullHdr.slice_fwd_str_cnt hf)
    (sep_r (sep_r hmf)),
    cc_st_hdr (off := 1128) (by decide) (FullHdr.slice_fwd_str_cnt hf)
      (FullHdr.set_fwd_str_cnt_toBytes hf _) (sep_r (sep_r hmf)) fun m1 hm1 => ?_⟩
  have hm1' : CcMem F hp (hf.set_fwd_str_cnt (hf.fwd_str_cnt + 1#64)) vsf R m1 :=
    cc_mem_upd_hdr hF hf ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm1
  refine ⟨fun hnf2_b => ?_, fun hnf_ne2_b => ?_⟩
  · have hu := cc_post_scan_unit_ent hok href hng hd.2.2 hunass_eq hno_pos
      (hpair (cc_eq_t hnf2_b)) hd.1
    exact cc_retire_unit_wp hF hMarkRem hDec hUnit hFlush hok1 hdm0 href hhdr hu.1 hu.2 hm1' hQ
  · exact cc_v2_filter_wp hF hDec hMarkAdd hAddBin hok1 href hng hsz hhdr hd.2.1 hd.2.2 hunass_eq
      hno_pos (hunass_len.symm ▸ cc_ge3_of_ge2_ne2 hnf2 fun h =>
        cc_eq_f hnf_ne2_b (BitVec.eq_of_toNat_eq h)) hd.1 hm1' hQ

/-! ## 5. Non-False Scan Loop, Post-Break & Main Framed / Unframed Proofs -/

private noncomputable def ccNonFalseLitStepAst (lmPtr : BitVec 64)
    (nf unit i l_i : Val i32) (ldv : Val i8) (Ln_k : Cont [i32, i32, i32]) :
    Expr Val Cont [.bool] :=
  .group (sig := [[i32, i32]]) (fun _ => .cons (fun pn =>
    ccQA32 (.var i) (.imm 1) fun p31 =>
    .jump Ln_k (.var pn.1, .var pn.2.1, .var p31.1, ())) .nil) fun Jn =>
  ccQTr (.imm 0) fun p32 => ccQL (.sext 8 32) (.var ldv, ()) fun p33 =>
  ccQL (.sext 8 32) (.var p32.1, ()) fun p34 =>
  ccQC32 .eq (.var p33.1) (.var p34.1) fun p35 => .jnz (.var p35.1)
    (ccQZ32 (.var l_i) fun p36 => ccQA64 (.var lmPtr) (.var p36.1) fun p37 =>
    ccQTr (.imm 1) fun p38 => .store (.var p38.1) (.var p37.1)
      (.group (sig := [[i32]]) (fun _ => .cons (fun pu =>
        ccQA32 (.var nf) (.imm 1) fun p39 => .jump Jn.1 (.var p39.1, .var pu.1, ())) .nil) fun Ju =>
      ccQC32 .eq (.var nf) (.imm 0) fun p40 => .jnz (.var p40.1) (.jump Ju.1 (.var l_i, ()))
        (ccQX32 (.var unit) (.var l_i) fun p41 => .jump Ju.1 (.var p41.1, ()))))
    (.jump Jn.1 (.var nf, .var unit, ()))
private noncomputable def ccNonFalseBodyAst (hp arPtr lmPtr valsPtr : BitVec 64)
    (cref hdr sz : Val i32) (Brk : Cont [.bool, i32, i32, i32]) : Expr Val Cont [.bool] :=
  .group (sig := [[i32, i32, i32]]) (fun Ln => .cons (fun p17 =>
    ccQC32 .ult (.var p17.2.2.1) (.var sz) fun p18 => .jnz (.var p18.1)
      (ccQZ32 (.var cref) fun p19 => ccQA64 (.var p19.1) (.imm 3) fun p20 =>
      ccQZ32 (.var p17.2.2.1) fun p21 => ccQA64 (.var p20.1) (.var p21.1) fun p22 =>
      ccQM64 (.var p22.1) (.imm 4) fun p23 => ccQA64 (.var arPtr) (.var p23.1) fun p24 =>
      .load i32 (.var p24.1) fun ld7 =>
      ccQZ32 (.var ld7) fun p25 => ccQA64 (.var valsPtr) (.var p25.1) fun p26 =>
      .load i8 (.var p26.1) fun ld8 => ccQTr (.imm 0) fun p27 =>
      ccQL (.sext 8 32) (.var ld8, ()) fun p28 => ccQL (.sext 8 32) (.var p27.1, ()) fun p29 =>
      ccQC32 .sgt (.var p28.1) (.var p29.1) fun p30 => .jnz (.var p30.1)
        (ccRetireGarbAst hp arPtr cref hdr sz
          (.jump Brk (.imm true, .var p17.1, .var p17.2.1, .var p17.2.2.1, ())))
        (ccNonFalseLitStepAst lmPtr p17.1 p17.2.1 p17.2.2.1 ld7 ld8 Ln.1))
      (.jump Brk (.imm false, .var p17.1, .var p17.2.1, .var p17.2.2.1, ()))) .nil)
    fun Ln => .jump Ln.1 (.imm 0, .imm 4294967295, .imm 0, ())
private def CcLmClrInv (arPtr lmPtr : BitVec 64) (mv : Nat) (ar : List (BitVec 32))
    (R_sub : Mem 64 → Prop) (cref sz iu : BitVec 32) (lmu : List (BitVec 8)) (mu : Mem 64) : Prop :=
  (array (t := i32) arPtr ar ⋆ (array (t := i8) lmPtr lmu ⋆ R_sub)) mu ∧
  (lmu.length = 2 * mv ∧ iu.toNat ≤ sz.toNat) ∧
  (∀ x < 2 * mv, lmu[x]?.getD 0#8 ≠ 0#8 →
    ∃ idx, iu.toNat ≤ idx ∧ idx < sz.toNat ∧ (ar[cref.toNat + 3 + idx]?.getD 0#32).toNat = x)
private def CcNfLoopInv (F : FwdExtraFrame) (hp : BitVec 64) (h0 : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (cref sz nf unit i : BitVec 32) (unass : List Nat) (lm : List (BitVec 8))
    (mi : Mem 64) : Prop :=
  CcBodyMemR F hp h0 h0 vs.arena vs.flags vs.watch_vec vs.tmp_lits vs.values lm vs R mi ∧
  ((i.toNat ≤ sz.toNat ∧ unass.length = nf.toNat) ∧
   (lm.length = 2 * h0.max_vars.toNat ∧
    unass = ((arenaClauseLits vs.arena cref.toNat).take i.toNat).filter
      (fun l => vs.values[l]?.getD 0#8 == 0#8))) ∧
  (((∀ l ∈ (arenaClauseLits vs.arena cref.toNat).take i.toNat, vs.values[l]?.getD 0#8 ≠ 1#8) ∧
    (∀ x < 2 * h0.max_vars.toNat, lm[x]?.getD 0#8 ≠ 0#8 → x ∈ unass)) ∧
   ((nf = 1#32 → ∃ u, unass = [u] ∧ unit = BitVec.ofNat 32 u) ∧
    (nf = 2#32 → ∃ a b, unass = [a, b] ∧ unit = BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b)))
private def ccBrkInv (F : FwdExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (refs0 : List Nat) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (cref sz0 : BitVec 32) (sat : Bool) (nf unit : BitVec 32) (unass : List Nat)
    (hb1 : FullHdr) (vsb : ArrVals) (mb : Mem 64) : Prop :=
  (CcMem F hp hb1 vsb R mb ∧ CcNoLmOk F0 F_cur h0 refs0 vs0.glue_used[23]? hb1 vsb) ∧
  ((cref.toNat + 3 + sz0.toNat ≤ vsb.arena.length ∧
    ∀ idx < sz0.toNat,
      (vsb.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat < 2 * hb1.cur_vars.toNat) ∧
   (∀ x < 2 * hb1.max_vars.toNat, vsb.lit_mark[x]?.getD 0#8 ≠ 0#8 →
     ∃ idx < sz0.toNat, (vsb.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat = x)) ∧
  (sat = false →
    ((hb1 = h0 ∧ vsb.arena = vs0.arena) ∧ (vsb.values = vs0.values ∧
      vsb.lit_mark.length = 2 * h0.max_vars.toNat)) ∧
    (((∀ x < 2 * h0.max_vars.toNat, vsb.lit_mark[x]?.getD 0#8 ≠ 0#8 → x ∈ unass) ∧
      unass.length = nf.toNat) ∧
     (unass = (arenaClauseLits vs0.arena cref.toNat).filter
        (fun l => vs0.values[l]?.getD 0#8 == 0#8) ∧
      ∀ l ∈ arenaClauseLits vs0.arena cref.toNat, vs0.values[l]?.getD 0#8 ≠ 1#8)) ∧
    ((nf = 1#32 → ∃ u, unass = [u] ∧ unit = BitVec.ofNat 32 u) ∧
     (nf = 2#32 → ∃ a b, unass = [a, b] ∧ unit = BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b)))
private def CcScanJoinInv (F : FwdExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (refs0 : List Nat) (vsc : ArrVals) (R : Mem 64 → Prop)
    (cref : BitVec 32) (sub_b : Bool) (drop_f : BitVec 32) (hf : FullHdr) (vsf : ArrVals)
    (mf : Mem 64) : Prop :=
  CcMem F hp hf vsf R mf ∧ CcScanLoopOk F0 F_cur h0 refs0 vsc cref.toNat vsc.lit_mark hf vsf ∧
  (sub_b = false → drop_f ≠ 0xFFFFFFFF#32 →
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((arenaClauseLits vsc.arena cref.toNat).filter (· != drop_f.toNat))) ∧
    drop_f.toNat < 2 * h0.cur_vars.toNat ∧ vsc.lit_mark[drop_f.toNat]?.getD 0#8 ≠ 0#8)
private def CcPostBrkJoinInv (F : FwdExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 hb1 : FullHdr) (refs0 : List Nat) (vs0 vsb : ArrVals) (R : Mem 64 → Prop)
    (sat : Bool) (nf : BitVec 32) (unass : List Nat) (vsc : ArrVals) (mc : Mem 64) : Prop :=
  (CcMem F hp hb1 vsc R mc ∧ CcNoLmOk F0 F_cur h0 refs0 vs0.glue_used[23]? hb1 vsc) ∧
  ((vsc.arena = vsb.arena ∧ vsc.values = vsb.values) ∧
   ((sat = true ∨ nf.toNat ≤ 1) → LitMarksClear hb1.max_vars.toNat vsc.lit_mark)) ∧
  (sat = false → vsc.lit_mark.length = 2 * h0.max_vars.toNat ∧
    ∀ x < 2 * h0.max_vars.toNat, vsc.lit_mark[x]?.getD 0#8 ≠ 0#8 → x ∈ unass)
private theorem cc_lm_clear_step {ar : List (BitVec 32)} {lmu : List (BitVec 8)}
    {cref sz iu : BitVec 32} {mv : Nat} {hcri : cref.toNat + 3 + iu.toNat < ar.length}
    (hli_lm : (ar[cref.toNat + 3 + iu.toNat]'hcri).toNat < lmu.length)
    (hiu1 : (iu + 1#32).toNat = iu.toNat + 1)
    (hrem : ∀ x < 2 * mv, lmu[x]?.getD 0#8 ≠ 0#8 →
      ∃ idx, iu.toNat ≤ idx ∧ idx < sz.toNat ∧ (ar[cref.toNat + 3 + idx]?.getD 0#32).toNat = x) :
    ∀ x < 2 * mv, (lmu.set (ar[cref.toNat + 3 + iu.toNat]'hcri).toNat 0#8)[x]?.getD 0#8 ≠ 0#8 →
      ∃ idx, (iu + 1#32).toNat ≤ idx ∧ idx < sz.toNat ∧
        (ar[cref.toNat + 3 + idx]?.getD 0#32).toNat = x := by
  intro x hx hnz
  by_cases heq : x = (ar[cref.toNat + 3 + iu.toNat]'hcri).toNat
  · subst heq; rw [List.getElem?_set_self hli_lm, Option.getD_some] at hnz; exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm heq)] at hnz
    obtain ⟨idx, hge, hlt, hx_eq⟩ := hrem x hx hnz
    refine ⟨idx, ?_, hlt, hx_eq⟩
    rcases Nat.eq_or_lt_of_le hge with rfl | hgt
    · rw [List.getElem?_eq_getElem hcri, Option.getD_some] at hx_eq; exact absurd hx_eq.symm heq
    · exact hiu1 ▸ Nat.succ_le_of_lt hgt
private theorem cc_lm_clear_core_wp {arPtr lmPtr : BitVec 64} {mv : Nat} {ar : List (BitVec 32)}
    {lm0 : List (BitVec 8)} {R_sub : Mem 64 → Prop} {cref sz : BitVec 32} {m : Mem 64}
    {cont : Expr Val Cont [.bool]} (hsz_mv : sz.toNat < 2 * dimacsBound)
    (hlm_len : lm0.length = 2 * mv) (hsz_lt : cref.toNat + 3 + sz.toNat ≤ ar.length)
    (hlit_lt : ∀ idx < sz.toNat, (ar[cref.toNat + 3 + idx]?.getD 0#32).toNat < 2 * mv)
    (hlm_sub : ∀ x < 2 * mv, lm0[x]?.getD 0#8 ≠ 0#8 →
      ∃ idx < sz.toNat, (ar[cref.toNat + 3 + idx]?.getD 0#32).toNat = x)
    (hm : (array (t := i32) arPtr ar ⋆ (array (t := i8) lmPtr lm0 ⋆ R_sub)) m)
    (hK : ∀ lm' m', lm'.length = 2 * mv → LitMarksClear mv lm' →
      (array (t := i32) arPtr ar ⋆ (array (t := i8) lmPtr lm' ⋆ R_sub)) m' →
      wp Γ Q X cont m') : wp Γ Q X (ccLmClearAst arPtr lmPtr cref sz cont) m := by
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 8)) (fun s => s.1)
    (fun s => sz.toNat - s.1.toNat)
    (fun st mu => CcLmClrInv arPtr lmPtr mv ar R_sub cref sz st.1 st.2 mu)
    (fun _ hLu => hLu (0#32, lm0) m ⟨hm, ⟨hlm_len, Nat.zero_le _⟩, fun x hx hnz => by
      obtain ⟨idx, hlt, heq⟩ := hlm_sub x hx hnz; exact ⟨idx, Nat.zero_le _, hlt, heq⟩⟩)
    (fun _ st mu hinv hLu => ?_)
  dsimp only [Blocks.get]
  refine ⟨fun hlt_b => ?_, fun hnlt_b => hK st.2 mu hinv.2.1.1
    (fun x hx => Classical.byContradiction fun hnz => by
      obtain ⟨idx, hge, hlt, _⟩ := hinv.2.2 x hx hnz
      exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_not_lt (cc_ult_f hnlt_b)) hge) hlt) hinv.1⟩
  have hiu_lt : st.1.toNat < sz.toNat := cc_ult_t hlt_b
  have hcri : cref.toNat + 3 + st.1.toNat < ar.length := cc_cref3_i_lt hiu_lt hsz_lt
  have hi_lt := hlit_lt st.1.toNat hiu_lt
  rw [List.getElem?_eq_getElem hcri, Option.getD_some] at hi_lt
  have hli_lm : (ar[cref.toNat + 3 + st.1.toNat]'hcri).toNat < st.2.length :=
    hinv.2.1.1.symm ▸ hi_lt
  have hiu1 := cc_add1_32 hiu_lt (Nat.le_refl _) hsz_mv
  exact ⟨ar[cref.toNat + 3 + st.1.toNat]'hcri,
    cc_ld_ar (by decide) (cc_addr_c3i arPtr cref st.1) hcri hinv.1,
    cc_st_ar (by decide) (cc_addr_u8 lmPtr _) hli_lm (sep_r2 hinv.1) fun m' hm' =>
      hLu (st.1 + 1#32, st.2.set (ar[cref.toNat + 3 + st.1.toNat]'hcri).toNat 0#8) m'
        (hiu1 ▸ cc_sub_succ_lt hiu_lt)
        ⟨sep_r2 hm', ⟨List.length_set.trans hinv.2.1.1, hiu1 ▸ Nat.succ_le_of_lt hiu_lt⟩,
          cc_lm_clear_step hli_lm hiu1 hinv.2.2⟩⟩
private theorem cc_lm_clear_garb_wp {h : FullHdr} {vs : ArrVals} {cref sz : BitVec 32} {m : Mem 64}
    {cont : Expr Val Cont [.bool]} (hok : CcNoLmOk F0 F_cur h0 refs0 gu23 h vs)
    (hsz_lt : cref.toNat + 3 + sz.toNat ≤ vs.arena.length)
    (hlit_lt : ∀ idx < sz.toNat,
      (vs.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hlm_sub : ∀ x < 2 * h.max_vars.toNat, vs.lit_mark[x]?.getD 0#8 ≠ 0#8 →
      ∃ idx < sz.toNat, (vs.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat = x)
    (hm : CcMem F hp h vs R m)
    (hK : ∀ lm' m', lm'.length = 2 * h.max_vars.toNat → LitMarksClear h.max_vars.toNat lm' →
      CcMem F hp h (vs.set .lit_mark lm') R m' → wp Γ Q X cont m') :
    wp Γ Q X (ccLmClearAst h0.arena h0.lit_mark cref sz cont) m := by
  have hfr := hok.1.1.1.hdr.cfg; have hb := hok.1.1.2; have hlen := hok.1.2.1
  have hsz_mv : sz.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hsz_lt)
      ((hlen .arena (by decide)).symm ▸ hb.arena_cap_lt)
  exact cc_lm_clear_core_wp hsz_mv (hlen .lit_mark (by decide)) hsz_lt
    (fun idx hidx => cc_lit_lt_2mv (hlit_lt idx hidx) hb.cur_vars_le) hlm_sub
    (sep_body_to_lmc (cc_carve_bodyR hfr hm)) fun lm' m' hlm' hlm_clr hm' =>
      hK lm' m' hlm' hlm_clr (cc_uncarve_bodyR_mod (vs := vs) (vs' := vs.set .lit_mark lm') hfr
        (cc_set_out .lit_mark (by decide) lm') (sep_body_of_lmc hm'))
private theorem cc_non_false_lit_step_wp {lmPtr : BitVec 64} {nf unit i l_i : BitVec 32}
    {ldv : BitVec 8} {lm : List (BitVec 8)} {R_nf : Mem 64 → Prop} {mi : Mem 64}
    {Ln_k : Cont [i32, i32, i32]} (hli_lm : l_i.toNat < lm.length)
    (hmi : (array (t := i8) lmPtr lm ⋆ R_nf) mi)
    (hZero : ldv = 0#8 → ∀ mj, (array (t := i8) lmPtr (lm.set l_i.toNat 1#8) ⋆ R_nf) mj →
      Ln_k (nf + 1#32, if nf = 0#32 then l_i else unit ^^^ l_i, i + 1#32, ()) mj)
    (hNonZero : ldv ≠ 0#8 → Ln_k (nf, unit, i + 1#32, ()) mi) :
    wp Γ Q X (ccNonFalseLitStepAst lmPtr nf unit i l_i ldv Ln_k) mi := by
  unfold ccNonFalseLitStepAst
  refine wp_join_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32) (fun s => (s.1, s.2, ()))
    (fun st mj => Ln_k (st.1, st.2, i + 1#32, ()) mj) (fun _ _ _ hpost => hpost)
    (fun _ hJn => by
      refine ⟨fun hz_b => cc_st_ar (by decide) (cc_addr_u8 lmPtr l_i) hli_lm hmi fun ms hms =>
        wp_join_state1 (t := i32) (α := Unit) (fun _ => if nf = 0#32 then l_i else unit ^^^ l_i)
          (fun _ mj => (array (t := i8) lmPtr (lm.set l_i.toNat 1#8) ⋆ R_nf) mj)
          (fun _ _ mj h1 => hJn (nf + 1#32, if nf = 0#32 then l_i else unit ^^^ l_i) mj
            (hZero (cc_sgn0_eq_t hz_b) mj h1))
          (fun _ hJu => ⟨fun h0b => by
              have h := hJu () ms hms; rwa [ite_eq_left (cc_eq_t h0b : nf = 0#32)] at h,
            fun hneb => by
              have h := hJu () ms hms; rwa [ite_eq_right (cc_eq_f hneb : nf ≠ 0#32)] at h⟩),
        fun hnz_b => hJn (nf, unit) mi (hNonZero (cc_sgn0_eq_f hnz_b))⟩)
private theorem cc_nf_inv_step {vs : ArrVals} {cref sz nf unit i l_i : BitVec 32}
    {unass : List Nat} {lm : List (BitVec 8)} {mi : Mem 64}
    (hinv : CcNfLoopInv F hp h0 vs R cref sz nf unit i unass lm mi)
    (hi_lt : i.toNat < sz.toNat) (hcl_len : (arenaClauseLits vs.arena cref.toNat).length = sz.toNat)
    (hget : (arenaClauseLits vs.arena cref.toNat)[i.toNat]'(hcl_len.symm ▸ hi_lt) = l_i.toNat)
    (hli_v : l_i.toNat < vs.values.length) (hli_ne1 : vs.values[l_i.toNat]'hli_v ≠ 1#8)
    (hi1 : (i + 1#32).toNat = i.toNat + 1) (hnf1_32 : (nf + 1#32).toNat = nf.toNat + 1) :
    (vs.values[l_i.toNat]'hli_v = 0#8 → ∀ mj,
      CcBodyMemR F hp h0 h0 vs.arena vs.flags vs.watch_vec vs.tmp_lits vs.values
        (lm.set l_i.toNat 1#8) vs R mj →
      CcNfLoopInv F hp h0 vs R cref sz (nf + 1#32) (if nf = 0#32 then l_i else unit ^^^ l_i)
        (i + 1#32) (unass ++ [l_i.toNat]) (lm.set l_i.toNat 1#8) mj) ∧
    (vs.values[l_i.toNat]'hli_v ≠ 0#8 →
      CcNfLoopInv F hp h0 vs R cref sz nf unit (i + 1#32) unass lm mi) := by
  have hi_cl : i.toNat < (arenaClauseLits vs.arena cref.toNat).length := hcl_len.symm ▸ hi_lt
  have hle' : (i + 1#32).toNat ≤ sz.toNat := hi1 ▸ Nat.succ_le_of_lt hi_lt
  have hnp' : ∀ l ∈ (arenaClauseLits vs.arena cref.toNat).take (i + 1#32).toNat,
      vs.values[l]?.getD 0#8 ≠ 1#8 := fun l hl => by
    rw [hi1, List.take_succ_eq_append_getElem hi_cl, hget] at hl
    rcases List.mem_append.mp hl with h1 | h2
    · exact hinv.2.2.1.1 l h1
    · rw [List.mem_singleton] at h2; subst h2
      rw [List.getElem?_eq_getElem hli_v, Option.getD_some]; exact hli_ne1
  refine ⟨fun hz0 mj hmj => ?_, fun hnz0 => ?_⟩
  · have hzt : (vs.values[l_i.toNat]?.getD 0#8 == 0#8) = true := by
      rw [List.getElem?_eq_getElem hli_v, Option.getD_some, hz0]; rfl
    exact ⟨hmj,
      ⟨⟨hle', by simp [hinv.2.1.1.2, hnf1_32]⟩, List.length_set.trans hinv.2.1.2.1, by
        rw [hi1, List.take_succ_eq_append_getElem hi_cl, hget, List.filter_append, hinv.2.1.2.2]
        simp [hzt]⟩,
      ⟨hnp', fun x hx hnz => by
        by_cases hxl : x = l_i.toNat
        · subst hxl; exact List.mem_append_right _ List.mem_cons_self
        · rw [List.getElem?_set_ne (Ne.symm hxl)] at hnz
          exact List.mem_append_left _ (hinv.2.2.1.2 x hx hnz)⟩,
      fun hnf1' => by
        have hnf0 : nf = 0#32 := cc_add1_eq hnf1'
        have hlen0 : unass = [] :=
          List.length_eq_zero_iff.mp (hinv.2.1.1.2.trans (by rw [hnf0]; rfl))
        exact ⟨l_i.toNat, by simp [hlen0], by simp [hnf0, BitVec.ofNat_toNat]⟩,
      fun hnf2' => by
        have hnf1_eq : nf = 1#32 := cc_add1_eq hnf2'
        obtain ⟨u, hu_eq, hunit_u⟩ := hinv.2.2.2.1 hnf1_eq
        exact ⟨u, l_i.toNat, by simp [hu_eq], by simp [hnf1_eq, hunit_u, BitVec.ofNat_toNat]⟩⟩
  · have hzf : (vs.values[l_i.toNat]?.getD 0#8 == 0#8) = false := by
      rw [List.getElem?_eq_getElem hli_v, Option.getD_some]; exact beq_false_of_ne hnz0
    exact ⟨hinv.1, ⟨⟨hle', hinv.2.1.1.2⟩, hinv.2.1.2.1, by
      rw [hi1, List.take_succ_eq_append_getElem hi_cl, hget, List.filter_append, ← hinv.2.1.2.2,
        List.filter_cons, hzf]
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]⟩,
      ⟨hnp', hinv.2.2.1.2⟩, hinv.2.2.2⟩
private theorem cc_nf_sat_brk {vs vs' : ArrVals} {h' : FullHdr} {cref hdr sz nf unit : BitVec 32}
    {unass : List Nat} {lm : List (BitVec 8)} {m' : Mem 64}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h0 vs)
    (hok' : CcNoLmOk F0 F_cur h0 refs0 gu23 h' vs')
    (hsz_ar : cref.toNat + 3 + sz.toNat ≤ vs.arena.length)
    (hlits_idx : ∀ idx < sz.toNat,
      (vs.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hlm_idx : ∀ x < 2 * h0.max_vars.toNat, lm[x]?.getD 0#8 ≠ 0#8 →
      ∃ idx < sz.toNat, (vs.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat = x)
    (har_s : vs'.arena = vs.arena.set cref.toNat (hdr ||| 0x00080000#32))
    (hlm_s : vs'.lit_mark = lm) (hm' : CcMem F hp h' vs' R m') :
    ccBrkInv F F0 F_cur hp h0 refs0 vs R cref sz true nf unit unass h' vs' m' := by
  have hcv_eq : h'.cur_vars = h0.cur_vars := hok'.1.1.1.hdr.cur_vars.trans hok.1.hdr.cur_vars.symm
  have hmv_eq : h'.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hok'.1.1.1.hdr.cfg
  have hne_c : ∀ idx, cref.toNat ≠ cref.toNat + 3 + idx := fun idx =>
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
      (Nat.le_add_right _ _))
  exact ⟨⟨hm', ⟨hok'.1, hok'.2.1, hok'.2.2.trans hok.2.2.2.2.2.2.2.symm⟩⟩,
    ⟨⟨by rw [har_s, List.length_set]; exact hsz_ar,
      fun idx hidx => by
        rw [hcv_eq, har_s, List.getElem?_set_ne (hne_c idx)]; exact hlits_idx idx hidx⟩,
     fun x hx hnz => by
       rw [hmv_eq] at hx; rw [hlm_s] at hnz; rw [har_s]
       obtain ⟨idx, hidx, heq⟩ := hlm_idx x hx hnz
       exact ⟨idx, hidx, by rw [List.getElem?_set_ne (hne_c idx)]; exact heq⟩⟩,
    Bool.noConfusion⟩
private theorem cc_non_false_wp (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    {vs : ArrVals} {cref hdr sz : BitVec 32} {m : Mem 64}
    {Brk : Cont [.bool, i32, i32, i32]} (hok : CcStateOk F0 F_cur h0 refs0 gu23 h0 vs)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h0.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hsz : arenaClauseSize vs.arena cref.toNat = sz.toNat)
    (hhdr : hdr = arenaHdr vs.arena cref.toNat)
    (hm : CcMem F hp h0 vs R m)
    (hBrk : ∀ (sat : Bool) (nf unit i_end : BitVec 32) (unass : List Nat) (h' : FullHdr)
      (vs' : ArrVals) (m' : Mem 64),
      ccBrkInv F F0 F_cur hp h0 refs0 vs R cref sz sat nf unit unass h' vs' m' →
      Brk (sat, nf, unit, i_end, ()) m') :
    wp Γ Q X (ccNonFalseBodyAst hp h0.arena h0.lit_mark h0.values cref hdr sz Brk) m := by
  have hb := hok.2.1; have hlen := hok.2.2.1; have hw := hok.2.2.2.1
  have hvals_len : vs.values.length = 2 * h0.max_vars.toNat := hlen .values (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h0.max_vars.toNat := hlen .lit_mark (by decide)
  have hal : h0.arena_len.toNat ≤ vs.arena.length :=
    (hlen .arena (by decide)).symm ▸ hb.arena_len_le
  have hwf := hw.arena.refs_wf cref.toNat href
  have hsz_ar : cref.toNat + 3 + sz.toNat ≤ vs.arena.length :=
    Nat.le_trans (hsz ▸ hwf.2.2.1) (Nat.le_trans hwf.2.2.2.1 hal)
  have hcl_len : (arenaClauseLits vs.arena cref.toNat).length = sz.toNat := by
    rw [arenaClauseLits_length (hsz.symm ▸ hsz_ar), hsz]
  have hsz_mv : sz.toNat ≤ h0.max_vars.toNat :=
    Nat.le_trans (hsz ▸ cc_clause_len_le_cv hal hw.arena hok.2.2.2.2.2.1 href hng) hb.cur_vars_le
  have hlits_idx : ∀ idx < sz.toNat,
      (vs.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat := by
    intro idx hidx
    rw [List.getElem?_eq_getElem (cc_cref3_i_lt hidx hsz_ar), Option.getD_some]
    exact (cc_lit_at_c3i hal hw.arena href hng hsz hsz_ar hidx).2
  let LpSt := BitVec 32 × BitVec 32 × BitVec 32 × List Nat × List (BitVec 8)
  unfold ccNonFalseBodyAst
  refine wp_while_state (ts := [i32, i32, i32]) (α := LpSt)
    (fun s => (s.1, s.2.1, s.2.2.1, ())) (fun s => sz.toNat - s.2.2.1.toNat)
    (fun st mi => CcNfLoopInv F hp h0 vs R cref sz st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 mi)
    (fun _ hLn => hLn (0#32, 0xFFFFFFFF#32, 0#32, [], vs.lit_mark) m
      ⟨cc_carve_bodyR rfl hm, ⟨⟨Nat.zero_le _, rfl⟩, hlm_len, by simp⟩,
        ⟨fun _ hl => by simp at hl, fun x hx hnz => absurd (hok.2.2.2.2.1 x hx) hnz⟩,
        fun h => absurd h (by decide : (0#32 : BitVec 32) ≠ 1#32),
        fun h => absurd h (by decide : (0#32 : BitVec 32) ≠ 2#32)⟩)
    (fun _ st mi hinv hLn => ?_)
  dsimp only [Blocks.get]
  have hnf_le_i : st.1.toNat ≤ st.2.2.1.toNat := by
    have h1 := List.length_filter_le (fun l => vs.values[l]?.getD 0#8 == 0#8)
      ((arenaClauseLits vs.arena cref.toNat).take st.2.2.1.toNat)
    rw [← hinv.2.1.2.2, hinv.2.1.1.2, List.length_take] at h1
    exact Nat.le_trans h1 (Nat.min_le_left _ _)
  have hlm_idx_f : ∀ x < 2 * h0.max_vars.toNat, st.2.2.2.2[x]?.getD 0#8 ≠ 0#8 →
      ∃ idx < sz.toNat, (vs.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat = x := fun x hx hnz => by
    have hx_c := List.mem_of_mem_take
      (List.mem_filter.mp (hinv.2.1.2.2 ▸ hinv.2.2.1.2 x hx hnz)).1
    rw [arenaClauseLits_mem_iff (hsz.symm ▸ hsz_ar), hsz] at hx_c; exact hx_c
  have hm_u : CcMem F hp h0 (vs.set .lit_mark st.2.2.2.2) R mi :=
    cc_uncarve_bodyR_mod (vs := vs) (vs' := vs.set .lit_mark st.2.2.2.2) rfl
      (cc_set_out .lit_mark (by decide) st.2.2.2.2) hinv.1
  refine ⟨fun hlt_b => ?_, fun hnlt_b => ?_⟩
  · have hi_lt : st.2.2.1.toNat < sz.toNat := cc_ult_t hlt_b
    have hcri := cc_cref3_i_lt hi_lt hsz_ar
    have hlit := cc_lit_at_c3i hal hw.arena href hng hsz hsz_ar hi_lt
    let l_i := vs.arena[cref.toNat + 3 + st.2.2.1.toNat]'hcri
    have hli_v : l_i.toNat < vs.values.length :=
      hvals_len.symm ▸ cc_lit_lt_2mv hlit.2 hb.cur_vars_le
    have hli_lm : l_i.toNat < st.2.2.2.2.length :=
      hinv.2.1.2.1.symm ▸ cc_lit_lt_2mv hlit.2 hb.cur_vars_le
    have hi1 := cc_add1_32 hi_lt hsz_mv hb.max_vars_lt
    have hdec : sz.toNat - (st.2.2.1 + 1#32).toNat < sz.toNat - st.2.2.1.toNat :=
      hi1 ▸ cc_sub_succ_lt hi_lt
    refine ⟨l_i, cc_ld_ar (by decide) (cc_addr_c3i h0.arena cref st.2.2.1) hcri (sep_r2 hinv.1),
      vs.values[l_i.toNat]'hli_v, cc_ld_ar (by decide) (cc_addr_u8 h0.values l_i) hli_v
        (sep_r3 hinv.1), ?_⟩
    refine ⟨fun _ => cc_retire_garb_nolm_wp hF hMarkRem hDec
        (cc_nolm_set_lm (cc_ok_to_nolm hok) hinv.2.1.2.1) href hhdr hm_u
        fun h' vs' m' har_s hlm_s hok' hm' =>
          hBrk true st.1 st.2.1 st.2.2.1 st.2.2.2.1 h' vs' m'
            (cc_nf_sat_brk hok hok' hsz_ar hlits_idx hlm_idx_f har_s hlm_s hm'),
      fun hnsgt => ?_⟩
    have hstep := cc_nf_inv_step hinv hi_lt hcl_len hlit.1 hli_v (cc_sgn0_sgt_f hnsgt) hi1
      (cc_add1_32 (Nat.lt_of_le_of_lt hnf_le_i hi_lt) hsz_mv hb.max_vars_lt)
    exact cc_non_false_lit_step_wp hli_lm (sep_r4 hinv.1)
      (fun hz0 mj hmj => hLn (st.1 + 1#32, if st.1 = 0#32 then l_i else st.2.1 ^^^ l_i,
        st.2.2.1 + 1#32, st.2.2.2.1 ++ [l_i.toNat], st.2.2.2.2.set l_i.toNat 1#8) mj hdec
        (hstep.1 hz0 mj (sep_u4 hmj)))
      (fun hnz0 => hLn (st.1, st.2.1, st.2.2.1 + 1#32, st.2.2.2.1, st.2.2.2.2) mi hdec
        (hstep.2 hnz0))
  · have hi_eq := cc_eq_of_le_nlt hinv.2.1.1.1 (cc_ult_f hnlt_b)
    have hok_f := cc_nolm_set_lm (cc_ok_to_nolm hok) hinv.2.1.2.1
    have hun_fin := hinv.2.1.2.2; have hnp_fin := hinv.2.2.1.1
    rw [hi_eq, ← hcl_len, List.take_length] at hun_fin hnp_fin
    exact hBrk false st.1 st.2.1 st.2.2.1 st.2.2.2.1 h0 (vs.set .lit_mark st.2.2.2.2) mi
      ⟨⟨hm_u, ⟨hok_f.1, hok_f.2.1, hok_f.2.2.trans hok.2.2.2.2.2.2.2.symm⟩⟩,
        ⟨⟨hsz_ar, hlits_idx⟩, hlm_idx_f⟩, fun _ =>
          ⟨⟨⟨rfl, rfl⟩, rfl, hinv.2.1.2.1⟩,
            ⟨⟨hinv.2.2.1.2, hinv.2.1.1.2⟩, hun_fin, hnp_fin⟩, hinv.2.2.2⟩⟩
private theorem cc_scan_finish_facts {hb1 hf : FullHdr} {vs0 vsb vsc vsf : ArrVals}
    {cref hdr0 sz0 : BitVec 32} {unass : List Nat}
    (hokc : CcNoLmOk F0 F_cur h0 refs0 vs0.glue_used[23]? hb1 vsc)
    (href0 : cref.toNat ∈ refs0) (hhdr0 : hdr0 = arenaHdr vs0.arena cref.toNat)
    (hsz0 : arenaClauseSize vs0.arena cref.toNat = sz0.toNat)
    (har_c : vsc.arena = vsb.arena) (hval_c : vsc.values = vsb.values)
    (har_b : vsb.arena = vs0.arena) (hvals_b : vsb.values = vs0.values)
    (hun_eq : unass = (arenaClauseLits vs0.arena cref.toNat).filter
      (fun l => vs0.values[l]?.getD 0#8 == 0#8))
    (hno_pos : ∀ l ∈ arenaClauseLits vs0.arena cref.toNat, vs0.values[l]?.getD 0#8 ≠ 1#8)
    (hlmc_u : ∀ x < 2 * h0.max_vars.toNat, vsc.lit_mark[x]?.getD 0#8 ≠ 0#8 → x ∈ unass)
    (hsl : CcScanLoopOk F0 F_cur h0 refs0 vsc cref.toNat vsc.lit_mark hf vsf) :
    CcNoLmOk F0 F_cur h0 refs0 vs0.glue_used[23]? hf vsf ∧
    (cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat ∧
      arenaClauseGarb vsf.arena cref.toNat = false ∧
      arenaClauseSize vsf.arena cref.toNat = sz0.toNat) ∧
    (cref.toNat + 3 + sz0.toNat ≤ vsf.arena.length ∧
      (∀ idx < sz0.toNat,
        (vsf.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat < 2 * hf.cur_vars.toNat) ∧
      (∀ x < 2 * hf.max_vars.toNat, vsf.lit_mark[x]?.getD 0#8 ≠ 0#8 →
        ∃ idx < sz0.toNat, (vsf.arena[cref.toNat + 3 + idx]?.getD 0#32).toNat = x)) ∧
    (unass = (arenaClauseLits vsf.arena cref.toNat).filter
      (fun l => vsf.values[l]?.getD 0#8 == 0#8) ∧
      (∀ l ∈ arenaClauseLits vsf.arena cref.toNat, vsf.values[l]?.getD 0#8 ≠ 1#8) ∧
      arenaClauseLits vsf.arena cref.toNat = arenaClauseLits vsc.arena cref.toNat ∧
      hdr0 = arenaHdr vsf.arena cref.toNat) := by
  have h4 := hsl.2.2.2.2; have h8 := h4.2.2.2.2
  have href_f : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat := h4.2.1.symm ▸ href0
  have hsz_f : arenaClauseSize vsf.arena cref.toNat = sz0.toNat := by
    rw [h8.2.2.1]; unfold arenaClauseSize; rw [har_c, har_b]; exact hsz0
  have hal_f : hf.arena_len.toNat ≤ vsf.arena.length :=
    (hsl.2.2.1 .arena (by decide)).symm ▸ hsl.2.1.arena_len_le
  have hwf_f := hsl.2.2.2.1.arena.refs_wf cref.toNat href_f
  have hsz_ar_f : cref.toNat + 3 + sz0.toNat ≤ vsf.arena.length :=
    Nat.le_trans (hsz_f ▸ hwf_f.2.2.1) (Nat.le_trans hwf_f.2.2.2.1 hal_f)
  have hmv_f : hf.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hsl.1.hdr.cfg
  have hcl_f : arenaClauseLits vsf.arena cref.toNat = arenaClauseLits vs0.arena cref.toNat := by
    rw [h8.2.2.2.1, har_c, har_b]
  have hval_f : vsf.values = vs0.values := by rw [h4.2.2.1, hval_c, hvals_b]
  exact ⟨⟨⟨⟨hsl.1, hsl.2.1⟩, hsl.2.2.1, hsl.2.2.2.1⟩, ⟨h4.1, h4.2.1⟩, h8.2.2.2.2.trans hokc.2.2⟩,
    ⟨href_f, h8.2.1, hsz_f⟩,
    ⟨hsz_ar_f, fun idx hidx => by
        rw [List.getElem?_eq_getElem (cc_cref3_i_lt hidx hsz_ar_f), Option.getD_some]
        exact (cc_lit_at_c3i hal_f hsl.2.2.2.1.arena href_f h8.2.1 hsz_f hsz_ar_f hidx).2,
      fun x hx hnz => by
        rw [h4.2.2.2.1] at hnz; rw [hmv_f] at hx
        have hx_c : x ∈ arenaClauseLits vsf.arena cref.toNat :=
          hcl_f.symm ▸ (List.mem_filter.mp (hun_eq ▸ hlmc_u x hx hnz)).1
        rw [arenaClauseLits_mem_iff (hsz_f.symm ▸ hsz_ar_f), hsz_f] at hx_c; exact hx_c⟩,
    ⟨by rw [hcl_f, hval_f]; exact hun_eq,
      fun l hl => by rw [hcl_f] at hl; rw [hval_f]; exact hno_pos l hl,
      h8.2.2.2.1, by rw [h8.1, har_c, har_b]; exact hhdr0⟩⟩
private noncomputable def ccNfGe2Ast (hp arPtr lmPtr valsPtr flPtr tmpPtr : BitVec 64)
    (cref hdr0 sz0 nf unit : Val i32) : Expr Val Cont [.bool] :=
  .group (sig := [[i32, .bool, i32]]) (fun _ =>
    .cons (fun p => ccLmClearAst arPtr lmPtr cref sz0
      (ccV2PostScanAst hp arPtr valsPtr flPtr tmpPtr cref hdr0 sz0 nf unit p.2.1 p.2.2.1)) .nil)
    (fun Js => ccScanLoopAst hp arPtr flPtr valsPtr cref sz0 Js.1)
private theorem cc_nf_ge2_wp (hF : FwdFrameOk F)
    (hScan : Γ.Has "kissat_forward_scan_literal" (forwardScanLiteralSpecWith F))
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hFlush : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    {hb1 : FullHdr} {vs0 vsb vsc : ArrVals} {cref hdr0 sz0 nf unit : BitVec 32} {unass : List Nat}
    {mc : Mem 64} (hok0 : CcStateOk F0 F_cur h0 refs0 vs0.glue_used[23]? h0 vs0)
    (hdm0 : h0.dense_mode ≠ 0#64) (href0 : cref.toNat ∈ refs0) (hsz3_0 : 3 ≤ sz0.toNat)
    (hhdr0 : hdr0 = arenaHdr vs0.arena cref.toNat)
    (hng0 : arenaClauseGarb vs0.arena cref.toNat = false)
    (hsz0 : arenaClauseSize vs0.arena cref.toNat = sz0.toNat) (hhb_eq : hb1 = h0)
    (hokc : CcNoLmOk F0 F_cur h0 refs0 vs0.glue_used[23]? hb1 vsc)
    (har_c : vsc.arena = vsb.arena) (hval_c : vsc.values = vsb.values)
    (har_b : vsb.arena = vs0.arena) (hvals_b : vsb.values = vs0.values)
    (hun_len : unass.length = nf.toNat) (hnf_gt1 : ¬ nf.toNat ≤ 1)
    (hun_eq : unass = (arenaClauseLits vs0.arena cref.toNat).filter
      (fun l => vs0.values[l]?.getD 0#8 == 0#8))
    (hno_pos : ∀ l ∈ arenaClauseLits vs0.arena cref.toNat, vs0.values[l]?.getD 0#8 ≠ 1#8)
    (hnf2 : nf = 2#32 → ∃ a b, unass = [a, b] ∧ unit = BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b)
    (hlmc_u : ∀ x < 2 * h0.max_vars.toNat, vsc.lit_mark[x]?.getD 0#8 ≠ 0#8 → x ∈ unass)
    (hmc : CcMem F hp (hb1.set_ant_sz (hb1.ant_sz + 1#64)) vsc R mc)
    (hQ' : CcPostQ F F0 F_cur hp h0 refs0 vs0.glue_used[23]? R Q) :
    wp Γ Q X (ccNfGe2Ast hp h0.arena h0.lit_mark h0.values h0.flags h0.tmp_lits
      cref hdr0 sz0 nf unit) mc := by
  let h_a := hb1.set_ant_sz (hb1.ant_sz + 1#64)
  have hfr_a : ForwardDenseFrame h0 h_a :=
    hokc.1.1.1.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
      hokc.1.1.1.cur_level_zero⟩
  have hlen_a : ArrLensOk h_a checkClauseArrs vsc := fun a ha => by
    rw [expectedArrLen_congr_hdr (h := hb1) (h' := h_a) rfl]; exact hokc.1.2.1 a ha
  have hw_a : CoreWitnessInv F0 F_cur h_a vsc :=
    coreWitnessInv_congr hokc.1.2.2 rfl rfl rfl rfl rfl rfl hokc.1.2.2.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  unfold ccNfGe2Ast
  refine wp_join_state (ts := [i32, .bool, i32])
    (α := BitVec 32 × Bool × BitVec 32 × FullHdr × ArrVals) (fun x => (x.1, x.2.1, x.2.2.1, ()))
    (fun st mf => CcScanJoinInv F F0 F_cur hp h0 refs0 vsc R cref st.2.1 st.2.2.1 st.2.2.2.1
      st.2.2.2.2 mf) ?_ ?_
  · intro _ st mf hst
    have hsf := cc_scan_finish_facts hokc href0 hhdr0 hsz0 har_c hval_c har_b hvals_b hun_eq hno_pos
      hlmc_u hst.2.1
    refine cc_lm_clear_garb_wp hsf.1 hsf.2.2.1.1 hsf.2.2.1.2.1 hsf.2.2.1.2.2 hst.1
      fun lm_clr m_clr hlm_clr_len hlm_clr hm_clr => ?_
    have hok_c := cc_scan_loop_finish hst.2.1 hlm_clr_len hlm_clr; rw [hokc.2.2] at hok_c
    exact cc_v2_post_scan_wp hF hMarkRem hDec hMarkAdd hUnit hFlush hAddBin hok_c hdm0
      hsf.2.1.1 hsf.2.1.2.1 hsf.2.1.2.2 hsf.2.2.2.2.2.2 (Nat.lt_of_not_ge hnf_gt1) hun_len
      hsf.2.2.2.1 hsf.2.2.2.2.1 hnf2
      (fun hs hd =>
        let h := hst.2.2 hs hd
        ⟨hsf.2.2.2.2.2.1.symm ▸ h.1, hst.2.1.1.hdr.cur_vars.symm ▸ h.2.1,
          hlmc_u st.2.2.1.toNat (cc_lit_lt_2mv h.2.1 hok0.2.1.cur_vars_le) h.2.2⟩)
      hm_clr hQ'
  · intro _ hJs_s
    have href_a : cref.toNat ∈ arenaClauseRefs vsc.arena h_a.arena_len.toNat := by
      change cref.toNat ∈ arenaClauseRefs vsc.arena hb1.arena_len.toNat
      rw [hokc.2.1.2]; exact href0
    exact cc_scan_loop_wp Γ F hScan hfr_a (denseHdrBounds_set_ant_sz hokc.1.1.2 _) hlen_a hw_a
      hokc.2.1.1 hokc.2.1.2 hdm0 hsz3_0 href_a
      (by unfold arenaClauseGarb arenaHdr; rw [har_c, har_b]; exact hng0)
      (by unfold arenaClauseSize; rw [har_c, har_b]; exact hsz0)
      (fun x hx hnz => by
        have hx_c := hlmc_u x
          ((show h_a.max_vars = h0.max_vars from by dsimp only [h_a]; rw [hhb_eq]; rfl) ▸ hx) hnz
        rw [hun_eq] at hx_c; rw [har_c, har_b]; exact (List.mem_filter.mp hx_c).1)
      hmc fun i_f sub_b drop_f hf vsf mf hsl hdrop hm_s =>
        hJs_s (i_f, sub_b, drop_f, hf, vsf) mf ⟨hm_s, hsl, fun hs hd =>
          let h := hdrop hs hd
          ⟨h.1, hfr_a.hdr.cur_vars ▸ h.2.1, h.2.2⟩⟩
private noncomputable def ccPostBrkAst (hp : BitVec 64) (cref : Val i32)
    (arPtr lmPtr valsPtr flPtr tmpPtr : BitVec 64) (hdr sz : Val i32)
    (sat : Val .bool) (nf unit : Val i32) : Expr Val Cont [.bool] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .jnz (.var sat) (.ret (.imm true, ()))
      (ccQC32 .eq (.var nf) (.imm 0) fun p => .jnz (.var p.1)
        (ccQA64 (.var hp) (.imm 1024) fun p => .store (t := i64) (.imm 1) (.var p.1)
          (.ret (.imm false, ())))
        (ccQC32 .eq (.var nf) (.imm 1) fun p => .jnz (.var p.1)
          (ccRetireUnitAst hp arPtr cref hdr sz unit)
          (ccQA64 (.var hp) (.imm 1136) fun p => .load i64 (.var p.1) fun ld =>
          ccQA64 (.var ld) (.imm 1) fun p => ccQA64 (.var hp) (.imm 1136) fun p1 =>
          .store (.var p.1) (.var p1.1)
            (ccNfGe2Ast hp arPtr lmPtr valsPtr flPtr tmpPtr cref hdr sz nf unit))))) .nil)
    fun Js_cl =>
    .group (sig := [[]]) (fun _ => .cons (fun _ =>
      ccLmClearAst arPtr lmPtr cref sz (.jump Js_cl.1 ())) .nil) fun Jclr =>
    .jnz (.var sat) (.jump Jclr.1 ())
      (ccQC32 .ule (.var nf) (.imm 1) fun p => .jnz (.var p.1) (.jump Jclr.1 ()) (.jump Js_cl.1 ()))
private theorem cc_post_brk_nf01 {hb1 : FullHdr} {vs0 vsb vsc : ArrVals}
    {cref nf unit : BitVec 32} {unass : List Nat}
    (hok0 : CcStateOk F0 F_cur h0 refs0 vs0.glue_used[23]? h0 vs0)
    (hokc : CcNoLmOk F0 F_cur h0 refs0 vs0.glue_used[23]? hb1 vsc)
    (href0 : cref.toNat ∈ refs0) (hng0 : arenaClauseGarb vs0.arena cref.toNat = false)
    (hhb_eq : hb1 = h0) (har_c : vsc.arena = vsb.arena) (hval_c : vsc.values = vsb.values)
    (har_b : vsb.arena = vs0.arena) (hvals_b : vsb.values = vs0.values)
    (hun_len : unass.length = nf.toNat)
    (hun_eq : unass = (arenaClauseLits vs0.arena cref.toNat).filter
      (fun l => vs0.values[l]?.getD 0#8 == 0#8))
    (hno_pos : ∀ l ∈ arenaClauseLits vs0.arena cref.toNat, vs0.values[l]?.getD 0#8 ≠ 1#8) :
    (nf = 0#32 → (cnfOfClauses F_cur).Unsat) ∧
    ((∃ u, unass = [u] ∧ unit = BitVec.ofNat 32 u) →
      unit.toNat < 2 * hb1.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [unit.toNat])) := by
  have href0' : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat :=
    hok0.2.2.2.2.2.2.1.symm ▸ href0
  have hC_ent := hokc.1.2.2.arena.entails cref.toNat (hokc.2.1.2.symm ▸ href0)
    (by unfold arenaClauseGarb arenaHdr; rw [har_c, har_b]; exact hng0)
  have hfilt_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause unass) := by
    have heq : (arenaClauseLits vsc.arena cref.toNat).filter
        (fun l => vsc.values[l]?.getD 0#8 == 0#8) = unass := by
      rw [har_c, har_b, hval_c, hvals_b, ← hun_eq]
    exact heq ▸ cc_filter_false_entails hC_ent fun l hl hf =>
      cc_vals_eq0_false_sound (level0ValsSound_of_core hok0.2.2.2.1 hok0.1.cur_level_zero)
        (hok0.2.2.2.1.arena.lits_lt cref.toNat href0' hng0 l (har_b ▸ har_c ▸ hl))
        (hno_pos l (har_b ▸ har_c ▸ hl)) (hvals_b ▸ hval_c ▸ hf)
  refine ⟨fun hnf0 => fwd_entails_empty_unsat
    ((List.length_eq_zero_iff.mp (hun_len.trans (by rw [hnf0]; rfl))) ▸ hfilt_ent), ?_⟩
  rintro ⟨u, hu_eq, hunit_eq⟩
  have hu_lt := hok0.2.2.2.1.arena.lits_lt cref.toNat href0' hng0 u
    (List.mem_filter.mp (hun_eq ▸ hu_eq.symm ▸ List.mem_cons_self)).1
  have hunit_to : unit.toNat = u := by
    rw [hunit_eq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt
      (Nat.lt_trans hu_lt (cc_2cv_lt32 hok0.2.1.cur_vars_le hok0.2.1.max_vars_lt))
  exact ⟨hhb_eq.symm ▸ hunit_to.symm ▸ hu_lt,
    (hu_eq.trans (show [u] = [unit.toNat] by rw [hunit_to])) ▸ hfilt_ent⟩
private theorem cc_post_brk_wp (hF : FwdFrameOk F)
    (hScan : Γ.Has "kissat_forward_scan_literal" (forwardScanLiteralSpecWith F))
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hFlush : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F))
    {hb1 : FullHdr} {vs0 vsb : ArrVals} {cref hdr0 sz0 nf unit : BitVec 32} {sat : Bool}
    {unass : List Nat} {mb : Mem 64}
    (hok0 : CcStateOk F0 F_cur h0 (arenaClauseRefs vs0.arena h0.arena_len.toNat)
      vs0.glue_used[23]? h0 vs0) (hdm0 : h0.dense_mode ≠ 0#64)
    (href0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) (hsz3_0 : 3 ≤ sz0.toNat)
    (hhdr0 : hdr0 = arenaHdr vs0.arena cref.toNat)
    (hng0 : arenaClauseGarb vs0.arena cref.toNat = false)
    (hsz0 : arenaClauseSize vs0.arena cref.toNat = sz0.toNat)
    (hinv_b : ccBrkInv F F0 F_cur hp h0 (arenaClauseRefs vs0.arena h0.arena_len.toNat)
      vs0 R cref sz0 sat nf unit unass hb1 vsb mb)
    (hQ' : CcPostQ F F0 F_cur hp h0 (arenaClauseRefs vs0.arena h0.arena_len.toNat)
      vs0.glue_used[23]? R Q) :
    wp Γ Q X (ccPostBrkAst hp cref h0.arena h0.lit_mark h0.values h0.flags h0.tmp_lits
      hdr0 sz0 sat nf unit) mb := by
  let refs0 := arenaClauseRefs vs0.arena h0.arena_len.toNat
  unfold ccPostBrkAst
  refine wp_join_state0 (α := ArrVals)
    (CcPostBrkJoinInv F F0 F_cur hp h0 hb1 refs0 vs0 vsb R sat nf unass) ?_ ?_
  · intro _ vsc mc hinv_c
    refine ⟨fun hsat_t => hQ' true hb1 vsc mc
      (cc_nolm_to_ok hinv_c.1.2 (hinv_c.2.1.2 (Or.inl hsat_t))) Bool.noConfusion hinv_c.1.1,
      fun hsat_f => ?_⟩
    have hns := hinv_b.2.2 hsat_f
    have h01 := cc_post_brk_nf01 (unit := unit) hok0 hinv_c.1.2 href0 hng0 hns.1.1.1 hinv_c.2.1.1.1
      hinv_c.2.1.1.2 hns.1.1.2 hns.1.2.1 hns.2.1.1.2 hns.2.1.2.1 hns.2.1.2.2
    refine ⟨fun hnf0_b => ?_, fun hnf0_ne_b => ⟨fun hnf1_b => ?_, fun hnf1_ne_b => ?_⟩⟩
    · have hnf0 : nf = 0#32 := cc_eq_t hnf0_b
      have hclr_t : nf.toNat ≤ 1 := by rw [hnf0]; decide
      have hinc := cc_set_inc_unsat_ok (cc_nolm_to_ok hinv_c.1.2 (hinv_c.2.1.2 (Or.inr hclr_t)))
        (h01.1 hnf0)
      exact cc_st_hdr (off := 1024) (by decide) (FullHdr.slice_inconsistent hb1)
        (FullHdr.set_inconsistent_toBytes hb1 1#64) (sep_r (sep_r hinv_c.1.1)) fun m2 hm2 =>
        hQ' false (hb1.set_inconsistent 1#64) vsc m2 hinc.1 (fun _ => hinc.2)
          (cc_mem_upd_hdr hF hb1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm2)
    · have hnf1 : nf = 1#32 := cc_eq_t hnf1_b
      have hclr_t : nf.toNat ≤ 1 := by rw [hnf1]; decide
      have hu := h01.2 (hns.2.2.1 hnf1)
      exact cc_retire_unit_wp hF hMarkRem hDec hUnit hFlush
        (cc_nolm_to_ok hinv_c.1.2 (hinv_c.2.1.2 (Or.inr hclr_t))) hdm0
        (hinv_c.1.2.2.1.2.symm ▸ href0)
        (by unfold arenaHdr; rw [hinv_c.2.1.1.1, hns.1.1.2]; exact hhdr0) hu.1 hu.2 hinv_c.1.1 hQ'
    · have hnf_gt1 : ¬ nf.toNat ≤ 1 := Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide)
        (cc_ge2_of_ne01 (fun h => cc_eq_f hnf0_ne_b (BitVec.eq_of_toNat_eq h))
          (fun h => cc_eq_f hnf1_ne_b (BitVec.eq_of_toNat_eq h))))
      exact ⟨hb1.ant_sz, cc_ld_hdr (off := 1136) (by decide) (FullHdr.slice_ant_sz hb1)
        (sep_r (sep_r hinv_c.1.1)),
        cc_st_hdr (off := 1136) (by decide) (FullHdr.slice_ant_sz hb1)
          (FullHdr.set_ant_sz_toBytes hb1 _) (sep_r (sep_r hinv_c.1.1)) fun m_a hm_a =>
          cc_nf_ge2_wp hF hScan hMarkRem hDec hMarkAdd hUnit hFlush hAddBin hok0 hdm0 href0
            hsz3_0 hhdr0 hng0 hsz0 hns.1.1.1 hinv_c.1.2 hinv_c.2.1.1.1 hinv_c.2.1.1.2 hns.1.1.2
            hns.1.2.1 hns.2.1.1.2 hnf_gt1 hns.2.1.2.1 hns.2.1.2.2 hns.2.2.2 (hinv_c.2.2 hsat_f).2
            (cc_mem_upd_hdr hF hb1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm_a) hQ'⟩
  · intro _ hJs_cl
    refine wp_join_state0 (α := Unit)
      (fun _ mj => (sat = true ∨ nf.toNat ≤ 1) ∧ CcMem F hp hb1 vsb R mj)
      (fun _ _ mj h1 =>
        cc_lm_clear_garb_wp hinv_b.1.2 hinv_b.2.1.1.1 hinv_b.2.1.1.2 hinv_b.2.1.2 h1.2
          fun lm' m' hlm' hclr hm' => hJs_cl (vsb.set .lit_mark lm') m'
            ⟨⟨hm', cc_nolm_set_lm hinv_b.1.2 hlm'⟩, ⟨⟨rfl, rfl⟩, fun _ => hclr⟩, fun hsf =>
              h1.1.elim (fun hst => Bool.noConfusion (hst.symm.trans hsf)) fun _ =>
                (hinv_b.2.2 hsf).1.1.1 ▸ ⟨hlm', fun x hx hnz => absurd (hclr x hx) hnz⟩⟩)
      (fun _ hJclr => ⟨fun hs => hJclr () mb ⟨Or.inl hs, hinv_b.1.1⟩,
        fun hsf => ⟨fun hle => hJclr () mb ⟨Or.inr (cc_ule_t hle), hinv_b.1.1⟩,
          fun hgt => hJs_cl vsb mb
            ⟨hinv_b.1, ⟨⟨rfl, rfl⟩, fun h => h.elim (fun hs => Bool.noConfusion (hsf.symm.trans hs))
              (fun hn => absurd hn (cc_ule_f hgt))⟩,
              fun _ => ⟨(hinv_b.2.2 hsf).1.2.2, (hinv_b.2.2 hsf).2.1.1.1⟩⟩⟩⟩)
private noncomputable def ccBodyAst (hp : BitVec 64) (cref : Val i32) : Expr Val Cont [.bool] :=
  ccQA64 (.var hp) (.imm 112) fun p => .load i64 (.var p.1) fun ar =>
  ccQA64 (.var hp) (.imm 808) fun p => .load i64 (.var p.1) fun lm =>
  ccQA64 (.var hp) (.imm 64) fun p => .load i64 (.var p.1) fun vals =>
  ccQA64 (.var hp) (.imm 800) fun p => .load i64 (.var p.1) fun fl =>
  ccQA64 (.var hp) (.imm 136) fun p => .load i64 (.var p.1) fun tmp =>
  ccQZ32 (.var cref) fun p => ccQM64 (.var p.1) (.imm 4) fun p =>
  ccQA64 (.var ar) (.var p.1) fun p => .load i32 (.var p.1) fun hdr =>
  ccQZ32 (.var cref) fun p => ccQA64 (.var p.1) (.imm 2) fun p =>
  ccQM64 (.var p.1) (.imm 4) fun p => ccQA64 (.var ar) (.var p.1) fun p =>
  .load i32 (.var p.1) fun sz =>
  ccQO32 (.imm 524288) (.imm 4194304) fun p13 => ccQN32 (.var hdr) (.var p13.1) fun p14 =>
  ccQC32 .ne (.var p14.1) (.imm 0) fun p15 => .jnz (.var p15.1) (.ret (.imm true, ()))
    (ccQC32 .ult (.var sz) (.imm 3) fun p16 => .jnz (.var p16.1) (.ret (.imm true, ()))
      (.group (sig := [[.bool, i32, i32, i32]])
        (fun _ => .cons (fun p => ccPostBrkAst hp cref ar lm vals fl tmp hdr sz p.1 p.2.1 p.2.2.1)
          .nil)
        (fun Brk => ccNonFalseBodyAst hp ar lm vals cref hdr sz Brk.1)))

end CcPhases

/-- Framed WP soundness proof for `kissat_forward_check_clause`. -/
private theorem kissat_forward_check_clause_wp_framed (Γ : Env)
    (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hScan : Γ.Has "kissat_forward_scan_literal" (forwardScanLiteralSpecWith F))
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hFlush : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith F)) :
    ∀ a m Q X, forwardCheckClauseSpecWith F a m Q X →
      Func.wp Γ kissat_forward_check_clause_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m0 Q X ⟨h0, F0, F_cur, vs0, R, hb0, hlen0, hw0, hlm0, hnd0, hl0, hdm0,
    href0, hm0, hQ⟩
  let refs0 := arenaClauseRefs vs0.arena h0.arena_len.toNat
  have hok0 : CcStateOk F0 F_cur h0 refs0 vs0.glue_used[23]? h0 vs0 :=
    ⟨ForwardDenseFrame.refl hl0, hb0, hlen0, hw0, hlm0, hnd0, rfl, rfl⟩
  have hQ' : CcPostQ F F0 F_cur hp h0 refs0 vs0.glue_used[23]? R Q :=
    fun ok h' vs' m' hok' huns' hm' =>
      hQ ok h' vs' m' hok'.1 hok'.2.1 hok'.2.2.1 hok'.2.2.2.1 hok'.2.2.2.2.1 hok'.2.2.2.2.2.1
        hok'.2.2.2.2.2.2.1 huns' hok'.2.2.2.2.2.2.2 hm'
  have hwf0 := hw0.arena.refs_wf cref.toNat href0
  have hcr2_ar : cref.toNat + 2 < vs0.arena.length :=
    cc_cref_k_lt (k := 2) (by decide) hwf0.1 hb0.arena_len_le (hlen0 .arena (by decide))
  have hcr0_ar : cref.toNat < vs0.arena.length :=
    Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) hcr2_ar
  have hm0R := cc_carve_bodyR rfl hm0
  refine func_wp_eq (e := ccBodyAst hp cref) rfl ?_
  unfold ccBodyAst
  refine ⟨h0.arena, cc_ld_hdr (off := 112) (by decide) (FullHdr.slice_arena h0) hm0R,
    h0.lit_mark, cc_ld_hdr (off := 808) (by decide) (FullHdr.slice_lit_mark h0) hm0R,
    h0.values, cc_ld_hdr (off := 64) (by decide) (FullHdr.slice_values h0) hm0R,
    h0.flags, cc_ld_hdr (off := 800) (by decide) (FullHdr.slice_flags h0) hm0R,
    h0.tmp_lits, cc_ld_hdr (off := 136) (by decide) (FullHdr.slice_tmp_lits h0) hm0R,
    vs0.arena[cref.toNat]'hcr0_ar, cc_ld_ar (by decide) (cc_addr_u32 h0.arena cref) hcr0_ar
      (sep_r2 hm0R),
    vs0.arena[cref.toNat + 2]'hcr2_ar, cc_ld_ar (by decide) (cc_addr_u32_off h0.arena cref 2)
      hcr2_ar (sep_r2 hm0R), ?_⟩
  refine ⟨fun _ => hQ' true h0 vs0 m0 hok0 Bool.noConfusion hm0, fun hgr_b => ?_⟩
  refine ⟨fun _ => hQ' true h0 vs0 m0 hok0 Bool.noConfusion hm0, fun hge3_b => ?_⟩
  let hdr0 := vs0.arena[cref.toNat]'hcr0_ar; let sz0 := vs0.arena[cref.toNat + 2]'hcr2_ar
  have hsz3_0 : 3 ≤ sz0.toNat := Nat.le_of_not_lt (cc_ult_f hge3_b)
  have hhdr0 : hdr0 = arenaHdr vs0.arena cref.toNat := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr0_ar, Option.getD_some]
  have hsz0 : arenaClauseSize vs0.arena cref.toNat = sz0.toNat := by
    unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcr2_ar, Option.getD_some]
  have hng0 : arenaClauseGarb vs0.arena cref.toNat = false := by
    have hgr0 : (hdr0 &&& (0x00080000#32 ||| 0x00400000#32)) = 0#32 := cc_ne_f hgr_b
    unfold arenaClauseGarb; rw [← hhdr0, bv32_and_garb_red_eq_zero hgr0]; rfl
  let CcBrkSt := Bool × BitVec 32 × BitVec 32 × BitVec 32 × List Nat × FullHdr × ArrVals
  exact wp_join_state (ts := [.bool, i32, i32, i32]) (α := CcBrkSt)
    (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, ()))
    (fun st mb => ccBrkInv F F0 F_cur hp h0 refs0 vs0 R cref sz0
      st.1 st.2.1 st.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2 mb)
    (fun _ st mb hinv_b => cc_post_brk_wp hF hScan hMarkRem hDec hMarkAdd hUnit hFlush hAddBin
      hok0 hdm0 href0 hsz3_0 hhdr0 hng0 hsz0 hinv_b hQ')
    (fun _ hBrk =>
      cc_non_false_wp hF hMarkRem hDec hok0 href0 hng0 hsz0 hhdr0 hm0
        fun sat nf unit i_end unass h' vs' m' hinv =>
          hBrk (sat, nf, unit, i_end, unass, h', vs') m' hinv)

/-- Unframed small-footprint WP soundness proof for `kissat_forward_check_clause`. -/
public theorem kissat_forward_check_clause_wp (Γ : Env)
    (hScan : Γ.Has "kissat_forward_scan_literal" forwardScanLiteralSpec)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hFlush : Γ.Has "kissat_dense_flush_units" denseFlushUnitsSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec) :
    ∀ a m Q X, forwardCheckClauseSpec a m Q X →
      Func.wp Γ kissat_forward_check_clause_body a m Q X :=
  fun a m Q X hpre => kissat_forward_check_clause_wp_framed Γ fwdEmpFrame fwdEmpFrame_ok
    (forwardScanLiteralSpecWith_emp_of_spec hScan)
    (forwardMarkRemovedClauseSpecWith_emp_of_spec hMarkRem)
    (decClauseCountSpecWith_emp_of_spec hDec)
    (markAddedLiteralSpecWith_emp_of_spec hMarkAdd)
    (assignUnitSpecWith_emp_of_spec hUnit)
    (denseFlushUnitsSpecWithFwd_emp_of_spec hFlush)
    (addBinTopSpecWith_emp_of_spec hAddBin)
    a m Q X (cc_spec_to_framed hpre)

end LeanQbe.T.Examples.Kissat.Proofs.Forward
