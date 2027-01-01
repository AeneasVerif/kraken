/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Shared Separation-Logic Heap Algebra & Leaf `VkBigInt` WP Proofs (`VKernelCurvedSsiWpBase`)

Provides:
1. O(1) `VkSsiWordSlots` / `VkSsiU32Slots` random-access load/store & split/join/carve algebra,
   `VkSsiNumAt` / `VkSsiArenaLimbsAt` / `VkSsiArenaAt` / `vkSsi_limbs_set_*` helpers.
2. FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP
   proofs for the two Tier-1 leaf `VkBigInt` functions (fns 1–2):
   - `brep_vkssi_bi_from_i64_wp` (exact signed `i64` encode!)
   - `brep_vkssi_bi_cmp_mag_wp` (exact unsigned limb-slice compare!)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Basic Load/Store, BitVec, & Framing Helpers -/

public theorem vkSsi_wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkSsi_wp_load32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkSsi_wp_store64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkSsi_wp_store64_imm {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.imm v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkSsi_wp_store32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : BitVec 32} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i32 a) (hk : wp Γ Q X k (storeMem m i32 a v)) :
    wp Γ Q X (Expr.store (t := i32) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkSsi_wp_store32_imm {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : BitVec 32} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i32 a) (hk : wp Γ Q X k (storeMem m i32 a v)) :
    wp Γ Q X (Expr.store (t := i32) (Arg.imm v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkSsi_sep_eq_to_pred {P R : Mem 64 → Prop} {mR m : Mem 64}
    (hRm : R mR) (hm : (P ⋆ Eq mR) m) : (P ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, h1, rfl⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, mR, hu, hdj, h1, hRm⟩

public theorem vkSsi_bv64_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public theorem vkSsi_bv64_add_ofNat (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_mod]

public theorem vkSsi_bv64_mul_const (base i : BitVec 64) (c : Nat) :
    base + i * BitVec.ofNat 64 c = base + BitVec.ofNat 64 (c * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_comm, Nat.mod_mul_mod]

public theorem vkSsi_bv64_mask32_toNat (x : BitVec 64) :
    (x &&& 0xFFFFFFFF#64).toNat = x.toNat % vkAlgLimbBase := by
  have h1 : (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
  rw [h1, BitVec.toNat_and, BitVec.toNat_ofNat]
  change x.toNat &&& (2 ^ 32 - 1) = x.toNat % 2 ^ 32
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

public theorem vkSsi_bv64_shr32_toNat (x : BitVec 64) :
    (x >>> 32#64).toNat = x.toNat / vkAlgLimbBase := by
  have h1 : (x >>> 32#64).toNat = x.toNat >>> 32 := by simp
  rw [h1]; exact Nat.shiftRight_eq_div_pow x.toNat 32

public theorem vkSsi_bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem vkSsi_bv64_sub1_toNat {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  c0_grind

public theorem vkSsi_list_getD_set_self {ls : List Nat} {idx v : Nat} (h : idx < ls.length) :
    (ls.set idx v).getD idx 0 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [h])]
  simp [List.getElem_set_self]

public theorem vkSsi_list_getD_set_ne {ls : List Nat} {idx k v : Nat} (hk : k < ls.length)
    (hne : k ≠ idx) : (ls.set idx v).getD k 0 = ls.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk]), Option.getD_some,
    List.getElem_set_ne (Ne.symm hne), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk, Option.getD_some]

/-! ## 2. `VkSsiWordSlots` & `VkSsiU32Slots` Random-Access Load/Store & Split/Join -/

public theorem vkSsiWordSlots_zero (p : BitVec 64) : VkSsiWordSlots p 0 = emp := by
  funext m; apply propext; constructor
  · rintro ⟨ws, hlen, ha⟩; cases ws with | nil => exact ha | cons _ _ => simp at hlen
  · intro hm; exact ⟨[], rfl, hm⟩

public theorem vkSsiWordSlots_split {p : BitVec 64} {a b : Nat} {m : Mem 64}
    (h : VkSsiWordSlots p (a + b) m) :
    (VkSsiWordSlots p a ⋆ VkSsiWordSlots (p + BitVec.ofNat 64 (8 * a)) b) m := by
  rcases h with ⟨ws, hlen, ha⟩
  have hsp : ws = ws.take a ++ ws.drop a := (List.take_append_drop a ws).symm
  rw [hsp, array64_append] at ha
  have hta : (ws.take a).length = a := by rw [List.length_take, hlen]; omega
  have hda : (ws.drop a).length = b := by rw [List.length_drop, hlen]; omega
  rw [hta] at ha
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp ha
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨ws.take a, hta, h1⟩, ⟨ws.drop a, hda, h2⟩⟩

public theorem vkSsiWordSlots_join {p : BitVec 64} {a b : Nat} {m : Mem 64}
    (h : (VkSsiWordSlots p a ⋆ VkSsiWordSlots (p + BitVec.ofNat 64 (8 * a)) b) m) :
    VkSsiWordSlots p (a + b) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨w1, hl1, ha1⟩, ⟨w2, hl2, ha2⟩⟩ := sep_iff.mp h
  refine ⟨w1 ++ w2, by simp [hl1, hl2], ?_⟩
  rw [array64_append, hl1]
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ha1, ha2⟩

public theorem vkSsiWordSlots_split_sep {p : BitVec 64} {a b : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (VkSsiWordSlots p (a + b) ⋆ F) m) :
    (VkSsiWordSlots p a ⋆ VkSsiWordSlots (p + BitVec.ofNat 64 (8 * a)) b ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
  have h1' := vkSsiWordSlots_split h1
  exact fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, h1', h2⟩ : ((_ ⋆ _) ⋆ F) m)

public theorem vkSsiWordSlots_join_sep {p : BitVec 64} {a b : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (VkSsiWordSlots p a ⋆ VkSsiWordSlots (p + BitVec.ofNat 64 (8 * a)) b ⋆ F) m) :
    (VkSsiWordSlots p (a + b) ⋆ F) m := by
  have h' : ((VkSsiWordSlots p a ⋆ VkSsiWordSlots (p + BitVec.ofNat 64 (8 * a)) b) ⋆ F) m :=
    fperm% h
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h'
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, vkSsiWordSlots_join h1, h2⟩

public theorem vkSsiWordSlots_carve {p : BitVec 64} {n off k : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (h : off + k ≤ n) (hm : (VkSsiWordSlots p n ⋆ F) m) :
    (VkSsiWordSlots (p + BitVec.ofNat 64 (8 * off)) k ⋆
      (VkSsiWordSlots p off ⋆
       VkSsiWordSlots (p + BitVec.ofNat 64 (8 * (off + k))) (n - (off + k)) ⋆ F)) m := by
  have h1 : n = off + (k + (n - (off + k))) := by omega
  rw [h1] at hm
  have h2 := vkSsiWordSlots_split_sep hm
  have h3 : (VkSsiWordSlots (p + BitVec.ofNat 64 (8 * off)) (k + (n - (off + k))) ⋆
      (VkSsiWordSlots p off ⋆ F)) m := fperm% h2
  have h4 := vkSsiWordSlots_split_sep h3
  rw [vkSsi_bv64_add_ofNat, show 8 * off + 8 * k = 8 * (off + k) by omega] at h4
  exact fperm% h4

public theorem vkSsiWordSlots_uncarve {p : BitVec 64} {n off k : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (h : off + k ≤ n)
    (hm : (VkSsiWordSlots (p + BitVec.ofNat 64 (8 * off)) k ⋆
      (VkSsiWordSlots p off ⋆
       VkSsiWordSlots (p + BitVec.ofNat 64 (8 * (off + k))) (n - (off + k)) ⋆ F)) m) :
    (VkSsiWordSlots p n ⋆ F) m := by
  have h1 : (VkSsiWordSlots (p + BitVec.ofNat 64 (8 * off)) k ⋆
      VkSsiWordSlots (p + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 (8 * k)) (n - (off + k)) ⋆
      (VkSsiWordSlots p off ⋆ F)) m := by
    rw [vkSsi_bv64_add_ofNat, show 8 * off + 8 * k = 8 * (off + k) by omega]; exact fperm% hm
  have h2 := vkSsiWordSlots_join_sep h1
  have h3 : (VkSsiWordSlots p off ⋆
      VkSsiWordSlots (p + BitVec.ofNat 64 (8 * off)) (k + (n - (off + k))) ⋆ F) m := fperm% h2
  have h4 := vkSsiWordSlots_join_sep h3
  rwa [show off + (k + (n - (off + k))) = n by omega] at h4

public theorem vkSsiWordSlots_load {base : BitVec 64} {n i : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hi : i < n) (hm : (VkSsiWordSlots base n ⋆ F) m) :
    ∃ v : BitVec 64, loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some v := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hlen, ha⟩, h2⟩ := sep_iff.mp hm
  have hi' : i < ws.length := by omega
  have hload := loadVal_array64 (i := i) hi' (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, h2⟩)
  exact ⟨ws[i]'hi', hload⟩

public theorem vkSsiWordSlots_store {base : BitVec 64} {n i : Nat} (v : BitVec 64)
    {F : Mem 64 → Prop} {m : Mem 64} (hi : i < n) (hm : (VkSsiWordSlots base n ⋆ F) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * i)) ∧
    (VkSsiWordSlots base n ⋆ F) (storeMem m i64 (base + BitVec.ofNat 64 (8 * i)) v) := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hlen, ha⟩, h2⟩ := sep_iff.mp hm
  have hi' : i < ws.length := by omega
  obtain ⟨hok, hm'⟩ := store_array64 v hi' (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, h2⟩)
  obtain ⟨m1', m2', hu', hdj', ha', h2'⟩ := sep_iff.mp hm'
  exact ⟨hok, sep_iff.mpr ⟨m1', m2', hu', hdj', ⟨ws.set i v, by simp [hlen], ha'⟩, h2'⟩⟩

public theorem vkSsiU32Slots_load {base : BitVec 64} {n i : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hi : i < n) (hm : (VkSsiU32Slots base n ⋆ F) m) :
    ∃ v : BitVec 32, loadVal m i32 (base + BitVec.ofNat 64 (4 * i)) = some v := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hlen, ha⟩, h2⟩ := sep_iff.mp hm
  have hi' : i < ws.length := by omega
  have hload := loadVal_array (t := i32) (i := i) (by decide) hi'
    (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, h2⟩)
  exact ⟨ws[i]'hi', hload⟩

public theorem vkSsiU32Slots_store {base : BitVec 64} {n i : Nat} (v : BitVec 32)
    {F : Mem 64 → Prop} {m : Mem 64} (hi : i < n) (hm : (VkSsiU32Slots base n ⋆ F) m) :
    storeOk m i32 (base + BitVec.ofNat 64 (4 * i)) ∧
    (VkSsiU32Slots base n ⋆ F) (storeMem m i32 (base + BitVec.ofNat 64 (4 * i)) v) := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hlen, ha⟩, h2⟩ := sep_iff.mp hm
  have hi' : i < ws.length := by omega
  obtain ⟨hok, hm'⟩ := store_array (t := i32) v (by decide) hi'
    (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, h2⟩)
  obtain ⟨m1', m2', hu', hdj', ha', h2'⟩ := sep_iff.mp hm'
  exact ⟨hok, sep_iff.mpr ⟨m1', m2', hu', hdj', ⟨ws.set i v, by simp [hlen], ha'⟩, h2'⟩⟩

public theorem vkSsi_array64_four_eq (p w0 w1 w2 w3 : BitVec 64) :
    array64 p [w0, w1, w2, w3] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) := by
  funext m; apply propext
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
    show (8 : BitVec 64) + 8 = 16#64 by decide]
  exact ⟨fun h => fperm% h, fun h => fperm% h⟩

public theorem vkSsiNumSlot_store {p : BitVec 64} (n : VkAlgNumModel) {F : Mem 64 → Prop}
    {m : Mem 64} (hn : n.off < 2 ^ 64 ∧ n.len < 2 ^ 64 ∧ n.neg < 2 ^ 64 ∧ n.pad < 2 ^ 64)
    (hm : (VkSsiNumSlot p ⋆ F) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 n.off)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 n.len)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 n.neg)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 n.pad)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    storeOk m2 i64 (p + 16#64) ∧ storeOk m3 i64 (p + 24#64) ∧
    (VkSsiNumAt p n ⋆ F) m4 := by
  obtain ⟨mA, mB, hu, hdj, ⟨ws, hlen, ha⟩, hB⟩ := sep_iff.mp hm
  match ws, hlen, ha with
  | [w0, w1, w2, w3], _, ha =>
    rw [vkSsi_array64_four_eq] at ha
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
        cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) ⋆ F) m :=
      sep_iff.mpr ⟨mA, mB, hu, hdj, ha, hB⟩
    obtain ⟨ok0, hm1⟩ := store_cell64 (BitVec.ofNat 64 n.off) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, hm2⟩ := store_cell64 (BitVec.ofNat 64 n.len)
      (fperm% hm1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨ok2, hm3⟩ := store_cell64 (BitVec.ofNat 64 n.neg)
      (fperm% hm2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, hm4⟩ := store_cell64 (BitVec.ofNat 64 n.pad)
      (fperm% hm3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ?_⟩
    have hmA : (array64 p (vkSsiNumWords n) ⋆ F)
        (storeMem (storeMem (storeMem (storeMem m i64 p (BitVec.ofNat 64 n.off))
          i64 (p + 8#64) (BitVec.ofNat 64 n.len))
          i64 (p + 16#64) (BitVec.ofNat 64 n.neg))
          i64 (p + 24#64) (BitVec.ofNat 64 n.pad)) := by
      unfold vkSsiNumWords; rw [vkSsi_array64_four_eq]; exact fperm% hm4
    obtain ⟨ma', mb', hu', hdj', hA', hB'⟩ := sep_iff.mp hmA
    exact sep_iff.mpr ⟨ma', mb', hu', hdj', ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hA'⟩, hB'⟩

public theorem vkSsiNumAt_to_slot {p : BitVec 64} {n : VkAlgNumModel} {m : Mem 64}
    (h : VkSsiNumAt p n m) : VkSsiNumSlot p m :=
  ⟨vkSsiNumWords n, rfl, h.2.2.2.2⟩

public theorem vkSsiNumAt_to_slot_sep {p : BitVec 64} {n : VkAlgNumModel} {F : Mem 64 → Prop}
    {m : Mem 64} (h : (VkSsiNumAt p n ⋆ F) m) : (VkSsiNumSlot p ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, vkSsiNumAt_to_slot h1, h2⟩

public theorem vkSsiNumAt_to_ro {p : BitVec 64} {n : VkAlgNumModel} {F : Mem 64 → Prop}
    {m : Mem 64} (h : (VkSsiNumAt p n ⋆ F) m) : VkSsiNumRoAt p n m := by
  obtain ⟨m1, m2, hu, hdj, ⟨ho, hl, hn, hp, ha⟩, h2⟩ := sep_iff.mp h
  have h1 : (array64 p (vkSsiNumWords n) ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hdj, ha, h2⟩
  have l0 := loadVal_array64 (i := 0) (by simp [vkSsiNumWords]) h1
  have l1 := loadVal_array64 (i := 1) (by simp [vkSsiNumWords]) h1
  have l2 := loadVal_array64 (i := 2) (by simp [vkSsiNumWords]) h1
  have l3 := loadVal_array64 (i := 3) (by simp [vkSsiNumWords]) h1
  simp only [vkSsiNumWords, List.getElem_cons_zero, List.getElem_cons_succ,
    Nat.mul_zero, BitVec.add_zero] at l0 l1 l2 l3
  exact ⟨ho, hl, hn, hp, l0, l1, l2, l3⟩

public theorem vkSsiNumRoAt_lift {p : BitVec 64} {n : VkAlgNumModel} {P : Mem 64 → Prop}
    {mR m : Mem 64} (hm : (P ⋆ Eq mR) m) (hR : VkSsiNumRoAt p n mR) :
    VkSsiNumRoAt p n m := by
  have hEq : (Eq mR ⋆ P) m := fperm% hm
  exact ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1,
    loadVal_frame hEq hR.2.2.2.2.1, loadVal_frame hEq hR.2.2.2.2.2.1,
    loadVal_frame hEq hR.2.2.2.2.2.2.1, loadVal_frame hEq hR.2.2.2.2.2.2.2⟩

/-! ## 3. Arena & Limb Array Helpers -/

public theorem vkSsiU64ArrayAt_load {base : BitVec 64} {xs : List Nat} {i : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length)
    (hm : (VkSsiU64ArrayAt base xs ⋆ F) m) :
    loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some (BitVec.ofNat 64 (xs[i]'hi)) := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, ha⟩, h2⟩ := sep_iff.mp hm
  have hl := loadVal_array64 (i := i) (by simp [hi]) (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, h2⟩)
  simpa using hl

public theorem vkSsiU64ArrayAt_store {base : BitVec 64} {xs : List Nat} {i v : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (hv : v < 2 ^ 64)
    (hm : (VkSsiU64ArrayAt base xs ⋆ F) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * i)) ∧
    (VkSsiU64ArrayAt base (xs.set i v) ⋆ F)
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 v)) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hb, ha⟩, h2⟩ := sep_iff.mp hm
  obtain ⟨hok, hm'⟩ := store_array64 (BitVec.ofNat 64 v) (i := i) (by simp [hi])
    (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, h2⟩)
  obtain ⟨m1', m2', hu', hdj', ha', h2'⟩ := sep_iff.mp hm'
  refine ⟨hok, sep_iff.mpr ⟨m1', m2', hu', hdj', ⟨?_, ?_⟩, h2'⟩⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    by_cases hki : k = i
    · subst hki; rw [List.getElem_set_self]; exact hv
    · rw [List.getElem_set_ne (Ne.symm hki)]; exact hb _ (List.getElem_mem ..)
  · rwa [List.map_set]

public theorem vkSsiU64ArrayAt_to_ro {base : BitVec 64} {xs : List Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hlen : xs.length < 2 ^ 60) (hm : (VkSsiU64ArrayAt base xs ⋆ F) m) :
    VkSsiU64RoArrayAt base xs m := by
  refine ⟨hlen, fun i hi => ?_⟩
  obtain ⟨m1, m2, hu, hdj, ⟨hb, _⟩, _⟩ := sep_iff.mp hm
  exact ⟨hb _ (List.getElem_mem hi), vkSsiU64ArrayAt_load hi hm⟩

public theorem vkSsiArenaLimbsAt_open {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ F) m) :
    st.Wf ∧
    (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
      VkSsiU64ArrayAt limbsPtr st.limbs ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨hwf, ha⟩, h2⟩ := sep_iff.mp hm
  exact ⟨hwf, fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, h2⟩ : ((_ ⋆ _) ⋆ F) m)⟩

public theorem vkSsiArenaLimbsAt_close {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64} (hwf : st.Wf)
    (hm : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
      VkSsiU64ArrayAt limbsPtr st.limbs ⋆ F) m) :
    (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ F) m := by
  have h1 : ((array64 arenaPtr
      [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
      VkSsiU64ArrayAt limbsPtr st.limbs) ⋆ F) m := fperm% hm
  obtain ⟨m1, m2, hu, hdj, hA, hB⟩ := sep_iff.mp h1
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨hwf, hA⟩, hB⟩

public theorem vkSsiArenaHdr_loads {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
      F) m) :
    loadVal m i64 arenaPtr = some limbsPtr ∧
    loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 st.len) ∧
    loadVal m i64 (arenaPtr + 16#64) = some (BitVec.ofNat 64 st.cap) ∧
    loadVal m i64 (arenaPtr + 24#64) = some tmpPtr := by
  have l0 := loadVal_array64 (i := 0) (by simp) hm
  have l1 := loadVal_array64 (i := 1) (by simp) hm
  have l2 := loadVal_array64 (i := 2) (by simp) hm
  have l3 := loadVal_array64 (i := 3) (by simp) hm
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero,
    BitVec.add_zero] at l0 l1 l2 l3
  exact ⟨l0, l1, l2, l3⟩

public theorem vkSsiArenaExtends_refl (st : VkAlgArenaState) : st.Extends st :=
  ⟨rfl, Nat.le_refl _, fun _ _ => rfl⟩

public theorem vkSsiArenaExtends_trans {s1 s2 s3 : VkAlgArenaState}
    (h12 : s1.Extends s2) (h23 : s2.Extends s3) : s1.Extends s3 :=
  ⟨h12.1.trans h23.1, Nat.le_trans h12.2.1 h23.2.1,
   fun i hi => (h23.2.2 i (Nat.lt_of_lt_of_le hi h12.2.1)).trans (h12.2.2 i hi)⟩

public theorem vkSsiNumInArena_extends {s1 s2 : VkAlgArenaState} {n : VkAlgNumModel}
    (h1 : s1.Wf) (h2 : s2.Wf) (hext : s1.Extends s2) (hn : VkSsiNumInArena s1 n) :
    VkSsiNumInArena s2 n := by
  rcases hn with ⟨hle, hwf⟩
  have hL1 : s1.limbs.length = s1.cap := h1.2.2.1
  have hL2 : s2.limbs.length = s2.cap := h2.2.2.1
  have hCapEq : s1.cap = s2.cap := hext.1
  have hLenLe : s1.len ≤ s2.len := hext.2.1
  have hLen2 : s2.len ≤ s2.cap := h2.1
  refine ⟨by omega, ?_⟩
  refine ⟨by omega, by omega, hwf.2.2.1, hwf.2.2.2.1, fun k hk => ?_, fun hpos => ?_⟩
  · rw [hext.2.2 (n.off + k) (by omega)]; exact hwf.2.2.2.2.1 k hk
  · rw [hext.2.2 (n.off + n.len - 1) (by omega)]; exact hwf.2.2.2.2.2 hpos

public theorem vkSsiNumInArena_zero (st : VkAlgArenaState) :
    VkSsiNumInArena st ⟨0, 0, 0, 0⟩ := by
  refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ => rfl, ?_, ?_⟩
  · intro k hk; cases hk
  · intro h; cases h

public theorem vkSsi_intSign_lt {a b : Int} (h : a < b) : vkAlgIntSign (a - b) = -1 := by
  unfold vkAlgIntSign; split <;> (try split) <;> omega

public theorem vkSsi_intSign_gt {a b : Int} (h : b < a) : vkAlgIntSign (a - b) = 1 := by
  unfold vkAlgIntSign; split <;> (try split) <;> omega

public theorem vkSsi_intSign_eq {a b : Int} (h : a = b) : vkAlgIntSign (a - b) = 0 := by
  unfold vkAlgIntSign; subst h; simp

public theorem vkSsi_slice_all_lt_base {limbs : List Nat} {n : VkAlgNumModel}
    (hwf : VkAlgNumWf limbs n) :
    ∀ w ∈ vkAlgNumSlice limbs n, w < vkAlgLimbBase := by
  intro w hw
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  have hlen := vkAlgNumSlice_length hwf.1 hwf.2.1
  have hkn : k < n.len := by rwa [hlen] at hk
  have hgd := vkAlgNumSlice_getD hwf.1 hwf.2.1 hkn
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hgd
  rw [hgd]; exact hwf.2.2.2.2.1 k hkn

public theorem vkSsiLimbsVal_lt_of_len_lt {xs ys : List Nat}
    (hbx : ∀ w ∈ xs, w < vkAlgLimbBase)
    (htopy : 0 < ys.getD (ys.length - 1) 0)
    (hlt : xs.length < ys.length) :
    vkAlgLimbsVal xs < vkAlgLimbsVal ys := by
  have hxLt : vkAlgLimbsVal xs < vkAlgLimbBase ^ xs.length := vkAlgLimbsVal_lt_pow xs hbx
  have hyPos : 0 < ys.length := by omega
  have hysplit : ys = ys.take (ys.length - 1) ++ [ys[ys.length - 1]'(by omega)] := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    have htl : (ys.take (ys.length - 1)).length = ys.length - 1 := by simp
    by_cases h1 : i < ys.length - 1
    · rw [List.getElem_append_left (by omega)]; simp
    · have hiEq : i = ys.length - 1 := by omega
      subst hiEq; rw [List.getElem_append_right (by omega)]; simp [htl]
  have hyLast : 0 < ys[ys.length - 1]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at htopy
    exact htopy
  have hyGe : vkAlgLimbBase ^ (ys.length - 1) ≤ vkAlgLimbsVal ys := by
    conv => rhs; rw [hysplit]
    rw [vkAlgLimbsVal_snoc, List.length_take, Nat.min_eq_left (by omega)]
    have h1 : vkAlgLimbBase ^ (ys.length - 1) * 1 ≤
        vkAlgLimbBase ^ (ys.length - 1) * ys[ys.length - 1]'(by omega) :=
      Nat.mul_le_mul_left _ hyLast
    omega
  have hPowLe : vkAlgLimbBase ^ xs.length ≤ vkAlgLimbBase ^ (ys.length - 1) :=
    Nat.pow_le_pow_right (by unfold vkAlgLimbBase; omega) (by omega)
  omega

/-! ## 4. Tier-1 Leaf `VkBigInt` WP Proofs (fns 1–2) -/

/-- 1. [Tier 1] `brep_vkssi_bi_from_i64` exact signed `i64` encoding WP. -/
public theorem brep_vkssi_bi_from_i64_wp (Γ : Env) :
    ∀ xs m Q X, brepVkSsiBiFromI64Spec xs m Q X →
      Func.wp Γ brep_vkssi_bi_from_i64.body xs m Q X := by
  dsimp [brep_vkssi_bi_from_i64]
  rintro ⟨arenaPtr, valBv, outPtr, ⟨⟩⟩ m Q X ⟨limbsPtr, tmpPtr, st, R, hm0, hQ⟩
  obtain ⟨hwf, hmOpen⟩ := vkSsiArenaLimbsAt_open (fperm% hm0)
  have hstLen := hwf.1; have hstCap := hwf.2.1; have hstL := hwf.2.2.1
  obtain ⟨hLdLimbs, hLdLen, hLdCap, _⟩ :=
    vkSsiArenaHdr_loads (fperm% hmOpen : (array64 arenaPtr _ ⋆ _) m)
  unfold Func.wp brep_vkssi_bi_from_i64_body
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hVal0 : valBv = 0#64 := by assumption
      obtain ⟨ok0, ok1, ok2, ok3, hmOut⟩ :=
        vkSsiNumSlot_store ⟨0, 0, 0, 0⟩ (by simp) (fperm% hm0 : (VkSsiNumSlot outPtr ⋆ _) m)
      apply vkSsi_wp_store64_imm ok0; sym => fsteps_nogrp; ftactic =>
      apply vkSsi_wp_store64_imm ok1; sym => fsteps_nogrp; ftactic =>
      apply vkSsi_wp_store64_imm ok2; sym => fsteps_nogrp; ftactic =>
      apply vkSsi_wp_store64_imm ok3
      apply hQ 1#64 st _ (Or.inl rfl) hwf (vkSsiArenaExtends_refl st)
      · intro _
        refine ⟨⟨0, 0, 0, 0⟩, vkSsiNumInArena_zero st, ?_, fperm% hmOut⟩
        subst hVal0; simp [vkAlgNumVal, vkAlgNumSlice, vkAlgLimbsVal]
      · intro hc; cases hc
    · ftactic =>
      have hValNe : valBv ≠ 0#64 := by assumption
      apply wp_join_group (ts := [i64, i64]) (P := fun (negBv, magBv, ()) ml =>
        ml = m ∧ (negBv = 0#64 ∨ negBv = 1#64) ∧
        magBv.toNat = valBv.toInt.natAbs ∧ 0 < magBv.toNat ∧
        (if negBv = 1#64 then -(magBv.toNat : Int) else (magBv.toNat : Int)) = valBv.toInt)
      · rintro _J ⟨negBv, magBv, ⟨⟩⟩ ml ⟨rfl, hNeg, hMagEq, hMagPosN, hValEq⟩
        sym => fsteps_nogrp; ftactic =>
        apply wp_join_group (ts := [i64]) (P := fun (needBv, ()) ml1 =>
          ml1 = ml ∧
          ((needBv = 1#64 ∧ magBv >>> 32#64 = 0#64) ∨
           (needBv = 2#64 ∧ magBv >>> 32#64 ≠ 0#64)))
        · rintro _J2 ⟨needBv, ⟨⟩⟩ ml1 ⟨rfl, hNeed⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
              exfalso
              have hlt : st.cap % 2 ^ 64 < st.len % 2 ^ 64 := by assumption
              unfold vkAlgMaxCount at *; omega
            · ftactic =>
              apply hQ 5#64 st ml1 (Or.inr rfl) hwf (vkSsiArenaExtends_refl st)
              · intro hc; cases hc
              · intro _; exact ⟨rfl, rfl⟩
            · ftactic =>
              have hLoVal := vkSsi_bv64_mask32_toNat magBv
              have hHiVal := vkSsi_bv64_shr32_toNat magBv
              have hCapNeed : st.len + needBv.toNat ≤ st.cap := by
                rcases hNeed with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> unfold vkAlgMaxCount at * <;> omega
              have hNeedPos : 1 ≤ needBv.toNat := by
                rcases hNeed with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
              have hLoLtB : (magBv &&& 0xFFFFFFFF#64).toNat < vkAlgLimbBase := by
                rw [hLoVal]; exact Nat.mod_lt _ (by unfold vkAlgLimbBase; omega)
              have hHiLtB : (magBv >>> 32#64).toNat < vkAlgLimbBase := by
                rw [hHiVal]; unfold vkAlgLimbBase; have := magBv.isLt; omega
              obtain ⟨okL0, hmL0⟩ := vkSsiU64ArrayAt_store (i := st.len)
                (v := (magBv &&& 0xFFFFFFFF#64).toNat) (by omega)
                (by unfold vkAlgLimbBase at hLoLtB; omega)
                (fperm% hmOpen : (VkSsiU64ArrayAt limbsPtr st.limbs ⋆ _) ml1)
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hmL0
              have hAddr0 : limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64) =
                  limbsPtr + BitVec.ofNat 64 (8 * st.len) := by
                congr 1; apply BitVec.eq_of_toNat_eq; unfold vkAlgMaxCount at *; c0_grind
              dsimp only; rw [hAddr0]
              apply vkSsi_wp_store64 okL0
              let ls1 := st.limbs.set st.len (magBv &&& 0xFFFFFFFF#64).toNat
              apply wp_join_group (ts := []) (P := fun () ml2 =>
                ∃ ls' : List Nat,
                  let st' : VkAlgArenaState := ⟨ls', st.len + needBv.toNat, st.cap⟩
                  let res : VkAlgNumModel := ⟨st.len, needBv.toNat, negBv.toNat, 0⟩
                  st'.Wf ∧ st.Extends st' ∧ VkSsiNumInArena st' res ∧
                  vkAlgNumVal st'.limbs res = valBv.toInt ∧
                  (array64 arenaPtr
                    [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
                    VkSsiU64ArrayAt limbsPtr ls' ⋆ VkSsiNumSlot outPtr ⋆ R) ml2)
              · rintro _J3 ⟨⟩ ml2 ⟨ls', hWf', hExt, hInRes, hValRes, hm2⟩
                let st' : VkAlgArenaState := ⟨ls', st.len + needBv.toNat, st.cap⟩
                let res : VkAlgNumModel := ⟨st.len, needBv.toNat, negBv.toNat, 0⟩
                obtain ⟨okAl, hmAl⟩ := store_array64
                  (BitVec.ofNat 64 st.len + needBv) (i := 1) (by simp)
                  (fperm% hm2 : (array64 arenaPtr _ ⋆ _) ml2)
                simp only [List.set_cons_succ, List.set_cons_zero] at okAl hmAl
                have hLenEq : BitVec.ofNat 64 st.len + needBv =
                    BitVec.ofNat 64 (st.len + needBv.toNat) := by
                  apply BitVec.eq_of_toNat_eq
                  have := vkSsi_bv64_ofNat_toNat (n := st.len) (by unfold vkAlgMaxCount at *; omega)
                  c0_grind
                rw [hLenEq] at hmAl
                have hmCl := vkSsiArenaLimbsAt_close hWf' (fperm% hmAl)
                obtain ⟨ok0, ok1, ok2, ok3, hmOut⟩ := vkSsiNumSlot_store res
                  ⟨by dsimp [res]; unfold vkAlgMaxCount at *; omega,
                   by dsimp [res]; rcases hNeed with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide,
                   by dsimp [res]; rcases hNeg with rfl | rfl <;> decide,
                   by dsimp [res]; omega⟩
                  (fperm% hmCl : (VkSsiNumSlot outPtr ⋆ _) _)
                clear hm2 hmAl hmCl
                sym => fsteps_nogrp; ftactic =>
                rw [hLenEq]; apply vkSsi_wp_store64 okAl; sym => fsteps_nogrp; ftactic =>
                apply vkSsi_wp_store64 ok0; sym => fsteps_nogrp; ftactic =>
                rw [show BitVec.ofNat 64 res.len = needBv by dsimp [res]; simp] at ok2 ok3 hmOut
                apply vkSsi_wp_store64 ok1; sym => fsteps_nogrp; ftactic =>
                rw [show BitVec.ofNat 64 res.neg = negBv by dsimp [res]; simp] at ok3 hmOut
                apply vkSsi_wp_store64 ok2; sym => fsteps_nogrp; ftactic =>
                apply vkSsi_wp_store64_imm ok3
                apply hQ 1#64 st' _ (Or.inl rfl) hWf' hExt
                · intro _; exact ⟨res, hInRes, hValRes, fperm% hmOut⟩
                · intro hc; cases hc
              · intro J3 hJ3
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hHiNe : magBv >>> 32#64 ≠ 0#64 := by assumption
                    have hN2 : needBv = 2#64 := by
                      rcases hNeed with ⟨_, h0⟩ | ⟨h2, _⟩
                      · exact absurd h0 hHiNe
                      · exact h2
                    subst hN2
                    have hCap2 : st.len + 2 ≤ st.cap := by simpa using hCapNeed
                    obtain ⟨okL1, hmL1⟩ := vkSsiU64ArrayAt_store (i := st.len + 1)
                      (v := (magBv >>> 32#64).toNat)
                      (by dsimp [ls1]; simp [hstL]; omega)
                      (by unfold vkAlgLimbBase at hHiLtB; omega)
                      (fperm% hmL0 : (VkSsiU64ArrayAt limbsPtr ls1 ⋆ _) _)
                    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hmL1
                    have hAddr1 : limbsPtr + (BitVec.ofNat 64 st.len + (1 : BitVec 64)) *
                        (8 : BitVec 64) = limbsPtr + BitVec.ofNat 64 (8 * (st.len + 1)) := by
                      congr 1; apply BitVec.eq_of_toNat_eq; unfold vkAlgMaxCount at *; c0_grind
                    dsimp only; rw [hAddr1]
                    apply vkSsi_wp_store64 okL1; fjump
                    let ls2 := ls1.set (st.len + 1) (magBv >>> 32#64).toNat
                    have hL1L : ls1.length = st.cap := by dsimp [ls1]; simp [hstL]
                    have hL2L : ls2.length = st.cap := by dsimp [ls2]; simp [hL1L]
                    have hWf' : ({ limbs := ls2, len := st.len + 2, cap := st.cap } :
                        VkAlgArenaState).Wf := by
                      refine ⟨hCap2, hstCap, hL2L, fun k hk => ?_⟩
                      dsimp only [ls2, ls1] at hk ⊢
                      by_cases h1 : k = st.len + 1
                      · subst h1
                        rw [vkSsi_list_getD_set_self (by simp [hstL]; omega)]; exact hHiLtB
                      · rw [vkSsi_list_getD_set_ne (by simp [hstL]; omega) h1]
                        by_cases h0 : k = st.len
                        · subst h0; rw [vkSsi_list_getD_set_self (by omega)]; exact hLoLtB
                        · rw [vkSsi_list_getD_set_ne (by omega) h0]; exact hwf.2.2.2 k (by omega)
                    have hExt : st.Extends ⟨ls2, st.len + 2, st.cap⟩ := by
                      refine ⟨rfl, by dsimp only; omega, fun k hk => ?_⟩
                      dsimp only [ls2, ls1]
                      rw [vkSsi_list_getD_set_ne (by simp [hstL]; omega) (by omega),
                        vkSsi_list_getD_set_ne (by omega) (by omega)]
                    have hHiPos : 0 < (magBv >>> 32#64).toNat :=
                      Nat.pos_of_ne_zero fun h0 => hHiNe (BitVec.eq_of_toNat_eq h0)
                    have hInRes : VkSsiNumInArena ⟨ls2, st.len + 2, st.cap⟩
                        ⟨st.len, 2, negBv.toNat, 0⟩ := by
                      unfold VkSsiNumInArena VkAlgNumWf; dsimp only
                      refine ⟨by omega, by omega, by omega,
                        (by rcases hNeg with rfl | rfl <;> simp),
                        (by intro h; cases h),
                        fun k hk => hWf'.2.2.2 (st.len + k) (by dsimp only; omega),
                        fun _ => by
                          rw [show st.len + 2 - 1 = st.len + 1 by omega]
                          dsimp only [ls2]; rw [vkSsi_list_getD_set_self (by omega)]; exact hHiPos⟩
                    have hSl : vkAlgNumSlice ls2 ⟨st.len, 2, negBv.toNat, 0⟩ =
                        [(magBv &&& 0xFFFFFFFF#64).toNat, (magBv >>> 32#64).toNat] := by
                      apply List.ext_getElem
                      · rw [vkAlgNumSlice_length hInRes.2.1 hInRes.2.2.1]; rfl
                      · intro k hk1 hk2
                        have hgd := vkAlgNumSlice_getD hInRes.2.1 hInRes.2.2.1
                          (by rw [vkAlgNumSlice_length hInRes.2.1 hInRes.2.2.1] at hk1; exact hk1)
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
                          Option.getD_some] at hgd
                        rw [hgd]; have hk01 : k = 0 ∨ k = 1 := by simp at hk2; omega
                        rcases hk01 with rfl | rfl
                        · dsimp only [ls2, ls1]
                          rw [show st.len + 0 = st.len by omega,
                            vkSsi_list_getD_set_ne (by simp [hstL]; omega) (by omega),
                            vkSsi_list_getD_set_self (by omega)]; rfl
                        · dsimp only [ls2]; rw [vkSsi_list_getD_set_self (by omega)]; rfl
                    have hValRes : vkAlgNumVal ls2 ⟨st.len, 2, negBv.toNat, 0⟩ = valBv.toInt := by
                      unfold vkAlgNumVal; rw [hSl]; dsimp only [vkAlgLimbsVal]
                      rw [hLoVal, hHiVal, Nat.mul_zero, Nat.add_zero, Nat.mod_add_div]
                      rcases hNeg with rfl | rfl <;> simpa [hMagEq] using hValEq
                    exact ⟨ls2, hWf', hExt, hInRes, hValRes, by
                      have hmem := (fperm% hmL1 : (array64 arenaPtr _ ⋆
                        VkSsiU64ArrayAt limbsPtr ls2 ⋆ VkSsiNumSlot outPtr ⋆ R) _)
                      exact hmem⟩
                  · ftactic =>
                    have hHiEq : magBv >>> 32#64 = 0#64 := by assumption
                    have hN1 : needBv = 1#64 := by
                      rcases hNeed with ⟨h1, _⟩ | ⟨_, hne⟩
                      · exact h1
                      · exact absurd hHiEq hne
                    subst hN1
                    have hCap1 : st.len + 1 ≤ st.cap := by simpa using hCapNeed
                    have hDiv0 : magBv.toNat / vkAlgLimbBase = 0 := by rw [← hHiVal, hHiEq]; rfl
                    have hLoEqMag : (magBv &&& 0xFFFFFFFF#64).toNat = magBv.toNat := by
                      have hmd := Nat.mod_add_div magBv.toNat vkAlgLimbBase
                      rw [hDiv0, Nat.mul_zero, Nat.add_zero] at hmd
                      rw [hLoVal, hmd]
                    have hL1L : ls1.length = st.cap := by dsimp [ls1]; simp [hstL]
                    have hWf' : ({ limbs := ls1, len := st.len + 1, cap := st.cap } :
                        VkAlgArenaState).Wf := by
                      refine ⟨hCap1, hstCap, hL1L, fun k hk => ?_⟩
                      dsimp only [ls1] at hk ⊢
                      by_cases h0 : k = st.len
                      · subst h0; rw [vkSsi_list_getD_set_self (by omega)]; exact hLoLtB
                      · rw [vkSsi_list_getD_set_ne (by omega) h0]; exact hwf.2.2.2 k (by omega)
                    have hExt : st.Extends ⟨ls1, st.len + 1, st.cap⟩ := by
                      refine ⟨rfl, by dsimp only; omega, fun k hk => ?_⟩
                      dsimp only [ls1]; rw [vkSsi_list_getD_set_ne (by omega) (by omega)]
                    have hInRes : VkSsiNumInArena ⟨ls1, st.len + 1, st.cap⟩
                        ⟨st.len, 1, negBv.toNat, 0⟩ := by
                      unfold VkSsiNumInArena VkAlgNumWf; dsimp only
                      refine ⟨by omega, by omega, by omega,
                        (by rcases hNeg with rfl | rfl <;> simp),
                        (by intro h; cases h),
                        fun k hk => hWf'.2.2.2 (st.len + k) (by dsimp only; omega),
                        fun _ => by
                          rw [show st.len + 1 - 1 = st.len by omega]
                          dsimp only [ls1]; rw [vkSsi_list_getD_set_self (by omega), hLoEqMag]
                          exact hMagPosN⟩
                    have hSl : vkAlgNumSlice ls1 ⟨st.len, 1, negBv.toNat, 0⟩ = [magBv.toNat] := by
                      apply List.ext_getElem
                      · rw [vkAlgNumSlice_length hInRes.2.1 hInRes.2.2.1]; rfl
                      · intro k hk1 hk2
                        have hgd := vkAlgNumSlice_getD hInRes.2.1 hInRes.2.2.1
                          (by rw [vkAlgNumSlice_length hInRes.2.1 hInRes.2.2.1] at hk1; exact hk1)
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
                          Option.getD_some] at hgd
                        rw [hgd]; have hk0 : k = 0 := by simp at hk2; omega
                        subst hk0; dsimp only [ls1]
                        rw [show st.len + 0 = st.len by omega,
                          vkSsi_list_getD_set_self (by omega), hLoEqMag]; rfl
                    have hValRes : vkAlgNumVal ls1 ⟨st.len, 1, negBv.toNat, 0⟩ = valBv.toInt := by
                      unfold vkAlgNumVal; rw [hSl]; dsimp only [vkAlgLimbsVal]
                      rw [Nat.mul_zero, Nat.add_zero]
                      rcases hNeg with rfl | rfl <;> simpa [hMagEq] using hValEq
                    exact ⟨ls1, hWf', hExt, hInRes, hValRes, fperm% hmL0⟩
        · intro J2 hJ2
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨rfl, Or.inl ⟨rfl, by assumption⟩⟩
            · ftactic => exact ⟨rfl, Or.inr ⟨rfl, by assumption⟩⟩
      · intro J hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hlt : valBv.slt 0#64 = true := by assumption
            have hm : (-(valBv + (1 : BitVec 64)) + (1 : BitVec 64)).toNat =
                valBv.toInt.natAbs := by
              c0_grind
            refine ⟨rfl, Or.inr rfl, hm, ?_, ?_⟩
            · rw [hm]; c0_grind
            · split
              · rw [hm]; c0_grind
              · exact absurd (rfl : (1 : BitVec 64) = 1#64) ‹_›
          · ftactic =>
            have hge : valBv.slt 0#64 = false := by assumption
            have hm : valBv.toNat = valBv.toInt.natAbs := by c0_grind
            refine ⟨rfl, Or.inl rfl, hm, ?_, ?_⟩
            · rw [hm]; c0_grind
            · split
              · exact absurd ‹(0 : BitVec 64) = 1#64› (by decide)
              · rw [hm]; c0_grind

/-- 2. [Tier 1] `brep_vkssi_bi_cmp_mag` exact unsigned limb-slice comparator WP. -/
public theorem brep_vkssi_bi_cmp_mag_wp (Γ : Env) :
    ∀ xs m Q X, brepVkSsiBiCmpMagSpec xs m Q X →
      Func.wp Γ brep_vkssi_bi_cmp_mag.body xs m Q X := by
  dsimp [brep_vkssi_bi_cmp_mag]
  rintro ⟨limbsPtr, offABv, lenABv, offBBv, lenBBv, ⟨⟩⟩ m Q X ⟨limbs, hArr, hWfA, hWfB, hQ⟩
  let na : VkAlgNumModel := ⟨offABv.toNat, lenABv.toNat, 0, 0⟩
  let nb : VkAlgNumModel := ⟨offBBv.toNat, lenBBv.toNat, 0, 0⟩
  have hLenLt := hArr.1
  have hSla : (vkAlgNumSlice limbs na).length = lenABv.toNat :=
    vkAlgNumSlice_length hWfA.1 hWfA.2.1
  have hSlb : (vkAlgNumSlice limbs nb).length = lenBBv.toNat :=
    vkAlgNumSlice_length hWfB.1 hWfB.2.1
  unfold Func.wp brep_vkssi_bi_cmp_mag_body
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hltLen : lenABv.toNat < lenBBv.toNat := by assumption
      have hTopB : 0 < (vkAlgNumSlice limbs nb).getD ((vkAlgNumSlice limbs nb).length - 1) 0 := by
        rw [hSlb, vkAlgNumSlice_getD hWfB.1 hWfB.2.1 (by dsimp [nb]; omega)]
        have ht := hWfB.2.2.2.2.2 (by dsimp [nb]; omega)
        rwa [show nb.off + (nb.len - 1) = nb.off + nb.len - 1 by dsimp [nb]; omega]
      have hLtVal : vkAlgLimbsVal (vkAlgNumSlice limbs na) <
          vkAlgLimbsVal (vkAlgNumSlice limbs nb) :=
        vkSsiLimbsVal_lt_of_len_lt (vkSsi_slice_all_lt_base hWfA) hTopB (by omega)
      change Q ((0 : BitVec 64) - 1#64, ()) m
      rw [show (0 : BitVec 64) - 1#64 = BitVec.ofInt 64 (-1) by decide,
        ← vkSsi_intSign_lt (Int.ofNat_lt.mpr hLtVal)]
      exact hQ
    · ftactic =>
      have hgtLen : lenBBv.toNat < lenABv.toNat := by assumption
      have hTopA : 0 < (vkAlgNumSlice limbs na).getD ((vkAlgNumSlice limbs na).length - 1) 0 := by
        rw [hSla, vkAlgNumSlice_getD hWfA.1 hWfA.2.1 (by dsimp [na]; omega)]
        have ht := hWfA.2.2.2.2.2 (by dsimp [na]; omega)
        rwa [show na.off + (na.len - 1) = na.off + na.len - 1 by dsimp [na]; omega]
      have hGtVal : vkAlgLimbsVal (vkAlgNumSlice limbs nb) <
          vkAlgLimbsVal (vkAlgNumSlice limbs na) :=
        vkSsiLimbsVal_lt_of_len_lt (vkSsi_slice_all_lt_base hWfB) hTopA (by omega)
      rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 by decide,
        ← vkSsi_intSign_gt (Int.ofNat_lt.mpr hGtVal)]
      exact hQ
    · ftactic =>
      have hEqLen : lenABv.toNat = lenBBv.toNat := by omega
      floop_inv
        (inv := fun (iBv, ()) ml =>
          ml = m ∧ iBv.toNat ≤ lenABv.toNat ∧
          (vkAlgNumSlice limbs na).drop iBv.toNat = (vkAlgNumSlice limbs nb).drop iBv.toNat)
        (μ := fun (iBv, ()) => iBv.toNat)
      · fjump
        refine ⟨rfl, Nat.le_refl _, ?_⟩
        rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
      · rename_i ih hiLe hDropEq
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hiPos : 0 < iBv.toNat := by assumption
            have hi1 : (iBv - (1 : BitVec 64)).toNat = iBv.toNat - 1 := vkSsi_bv64_sub1_toNat hiPos
            have hIdxA : offABv.toNat + (iBv.toNat - 1) < limbs.length := by
              have := hWfA.1; have := hWfA.2.1; dsimp [na] at *; omega
            have hIdxB : offBBv.toNat + (iBv.toNat - 1) < limbs.length := by
              have := hWfB.1; have := hWfB.2.1; dsimp [nb] at *; omega
            have hLdA := (hArr.2 _ hIdxA).2
            have hLdB := (hArr.2 _ hIdxB).2
            have hAddrA : limbsPtr + (offABv + (iBv - (1 : BitVec 64))) * (8 : BitVec 64) =
                limbsPtr + BitVec.ofNat 64 (8 * (offABv.toNat + (iBv.toNat - 1))) := by
              congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
            have hAddrB : limbsPtr + (offBBv + (iBv - (1 : BitVec 64))) * (8 : BitVec 64) =
                limbsPtr + BitVec.ofNat 64 (8 * (offBBv.toNat + (iBv.toNat - 1))) := by
              congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
            dsimp only
            rw [hAddrA]; apply vkSsi_wp_load64 hLdA; sym => fsteps_nogrp; ftactic =>
            dsimp only
            rw [hAddrB]; apply vkSsi_wp_load64 hLdB
            let k := iBv.toNat - 1
            have hkA : k < (vkAlgNumSlice limbs na).length := by omega
            have hkB : k < (vkAlgNumSlice limbs nb).length := by omega
            have hElemA : (vkAlgNumSlice limbs na)[k]'hkA = limbs[offABv.toNat + k]'hIdxA := by
              have hgd := vkAlgNumSlice_getD hWfA.1 hWfA.2.1 (k := k) (by dsimp [na]; omega)
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkA,
                Option.getD_some, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hIdxA, Option.getD_some] at hgd
              exact hgd
            have hElemB : (vkAlgNumSlice limbs nb)[k]'hkB = limbs[offBBv.toNat + k]'hIdxB := by
              have hgd := vkAlgNumSlice_getD hWfB.1 hWfB.2.1 (k := k) (by dsimp [nb]; omega)
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkB,
                Option.getD_some, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hIdxB, Option.getD_some] at hgd
              exact hgd
            have hSplitA : vkAlgLimbsVal (vkAlgNumSlice limbs na) =
                vkAlgLimbsVal ((vkAlgNumSlice limbs na).take k) +
                vkAlgLimbBase ^ k * limbs[offABv.toNat + k]'hIdxA +
                vkAlgLimbBase ^ (k + 1) *
                  vkAlgLimbsVal ((vkAlgNumSlice limbs na).drop (k + 1)) := by
              have h1 : vkAlgNumSlice limbs na =
                  ((vkAlgNumSlice limbs na).take k ++ [limbs[offABv.toNat + k]'hIdxA]) ++
                    (vkAlgNumSlice limbs na).drop (k + 1) := by
                rw [← hElemA, ← List.take_succ_eq_append_getElem (by omega), List.take_append_drop]
              conv => lhs; rw [h1]
              rw [vkAlgLimbsVal_append, vkAlgLimbsVal_snoc, List.length_append, List.length_take,
                Nat.min_eq_left (by omega), List.length_singleton]
            have hSplitB : vkAlgLimbsVal (vkAlgNumSlice limbs nb) =
                vkAlgLimbsVal ((vkAlgNumSlice limbs nb).take k) +
                vkAlgLimbBase ^ k * limbs[offBBv.toNat + k]'hIdxB +
                vkAlgLimbBase ^ (k + 1) *
                  vkAlgLimbsVal ((vkAlgNumSlice limbs nb).drop (k + 1)) := by
              have h1 : vkAlgNumSlice limbs nb =
                  ((vkAlgNumSlice limbs nb).take k ++ [limbs[offBBv.toNat + k]'hIdxB]) ++
                    (vkAlgNumSlice limbs nb).drop (k + 1) := by
                rw [← hElemB, ← List.take_succ_eq_append_getElem (by omega), List.take_append_drop]
              conv => lhs; rw [h1]
              rw [vkAlgLimbsVal_append, vkAlgLimbsVal_snoc, List.length_append, List.length_take,
                Nat.min_eq_left (by omega), List.length_singleton]
            have hTailEq : (vkAlgNumSlice limbs na).drop (k + 1) =
                (vkAlgNumSlice limbs nb).drop (k + 1) := by
              rwa [show k + 1 = iBv.toNat by omega]
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hwaLt : limbs[offABv.toNat + k]'hIdxA < limbs[offBBv.toNat + k]'hIdxB := by
                  have hlt : BitVec.ofNat 64 (limbs[offABv.toNat + k]'hIdxA) <
                      BitVec.ofNat 64 (limbs[offBBv.toNat + k]'hIdxB) := by assumption
                  have h1 := (hArr.2 _ hIdxA).1; have h2 := (hArr.2 _ hIdxB).1
                  c0_grind
                have hTkA :
                    vkAlgLimbsVal ((vkAlgNumSlice limbs na).take k) < vkAlgLimbBase ^ k := by
                  have := vkAlgLimbsVal_lt_pow ((vkAlgNumSlice limbs na).take k)
                    (fun w hw => vkSsi_slice_all_lt_base hWfA w (List.mem_of_mem_take hw))
                  rwa [List.length_take, Nat.min_eq_left (by omega)] at this
                have hMul : vkAlgLimbBase ^ k * (limbs[offABv.toNat + k]'hIdxA + 1) ≤
                    vkAlgLimbBase ^ k * limbs[offBBv.toNat + k]'hIdxB :=
                  Nat.mul_le_mul_left _ (by omega)
                rw [Nat.mul_add, Nat.mul_one] at hMul
                have hValLt : vkAlgLimbsVal (vkAlgNumSlice limbs na) <
                    vkAlgLimbsVal (vkAlgNumSlice limbs nb) := by
                  rw [hSplitA, hSplitB, hTailEq]; omega
                change Q ((0 : BitVec 64) - 1#64, ()) m
                rw [show (0 : BitVec 64) - 1#64 = BitVec.ofInt 64 (-1) by decide,
                  ← vkSsi_intSign_lt (Int.ofNat_lt.mpr hValLt)]
                exact hQ
              · ftactic =>
                have hwbLt : limbs[offBBv.toNat + k]'hIdxB < limbs[offABv.toNat + k]'hIdxA := by
                  have hlt : BitVec.ofNat 64 (limbs[offBBv.toNat + k]'hIdxB) <
                      BitVec.ofNat 64 (limbs[offABv.toNat + k]'hIdxA) := by assumption
                  have h1 := (hArr.2 _ hIdxA).1; have h2 := (hArr.2 _ hIdxB).1
                  c0_grind
                have hTkB :
                    vkAlgLimbsVal ((vkAlgNumSlice limbs nb).take k) < vkAlgLimbBase ^ k := by
                  have := vkAlgLimbsVal_lt_pow ((vkAlgNumSlice limbs nb).take k)
                    (fun w hw => vkSsi_slice_all_lt_base hWfB w (List.mem_of_mem_take hw))
                  rwa [List.length_take, Nat.min_eq_left (by omega)] at this
                have hMul : vkAlgLimbBase ^ k * (limbs[offBBv.toNat + k]'hIdxB + 1) ≤
                    vkAlgLimbBase ^ k * limbs[offABv.toNat + k]'hIdxA :=
                  Nat.mul_le_mul_left _ (by omega)
                rw [Nat.mul_add, Nat.mul_one] at hMul
                have hValGt : vkAlgLimbsVal (vkAlgNumSlice limbs nb) <
                    vkAlgLimbsVal (vkAlgNumSlice limbs na) := by
                  rw [hSplitA, hSplitB, hTailEq]; omega
                rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 by decide,
                  ← vkSsi_intSign_gt (Int.ofNat_lt.mpr hValGt)]
                exact hQ
              · ftactic =>
                exact (by rw [hi1]; omega : (iBv - (1 : BitVec 64)).toNat < iBv.toNat)
              · ftactic =>
                have hEqW : limbs[offABv.toNat + k]'hIdxA = limbs[offBBv.toNat + k]'hIdxB := by
                  have h1 := (hArr.2 _ hIdxA).1; have h2 := (hArr.2 _ hIdxB).1
                  have hnl1 : ¬ (BitVec.ofNat 64 (limbs[offABv.toNat + k]'hIdxA) <
                      BitVec.ofNat 64 (limbs[offBBv.toNat + k]'hIdxB)) := by assumption
                  have hnl2 : ¬ (BitVec.ofNat 64 (limbs[offBBv.toNat + k]'hIdxB) <
                      BitVec.ofNat 64 (limbs[offABv.toNat + k]'hIdxA)) := by assumption
                  c0_grind
                refine ⟨rfl, by rw [hi1]; omega, ?_⟩
                rw [hi1, List.drop_eq_getElem_cons hkA, List.drop_eq_getElem_cons hkB,
                  hElemA, hElemB, hEqW, hTailEq]
          · ftactic =>
            have hi0 : iBv.toNat = 0 := by
              have hnl : ¬ (0#64 < iBv) := by assumption
              c0_grind
            rw [hi0, List.drop_zero, List.drop_zero] at hDropEq
            rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 by decide,
              ← vkSsi_intSign_eq (congrArg (fun l => (vkAlgLimbsVal l : Int)) hDropEq)]
            exact hQ

#assert_std3 vkSsi_wp_load64
#assert_std3 vkSsi_wp_load32
#assert_std3 vkSsi_wp_store64
#assert_std3 vkSsi_wp_store64_imm
#assert_std3 vkSsi_wp_store32
#assert_std3 vkSsi_wp_store32_imm
#assert_std3 vkSsi_sep_eq_to_pred
#assert_std3 vkSsi_bv64_ofNat_toNat
#assert_std3 vkSsi_bv64_add_ofNat
#assert_std3 vkSsi_bv64_mul_const
#assert_std3 vkSsi_bv64_mask32_toNat
#assert_std3 vkSsi_bv64_shr32_toNat
#assert_std3 vkSsi_bv64_add1_toNat
#assert_std3 vkSsi_bv64_sub1_toNat
#assert_std3 vkSsi_list_getD_set_self
#assert_std3 vkSsi_list_getD_set_ne
#assert_std3 vkSsiWordSlots_zero
#assert_std3 vkSsiWordSlots_split
#assert_std3 vkSsiWordSlots_join
#assert_std3 vkSsiWordSlots_split_sep
#assert_std3 vkSsiWordSlots_join_sep
#assert_std3 vkSsiWordSlots_carve
#assert_std3 vkSsiWordSlots_uncarve
#assert_std3 vkSsiWordSlots_load
#assert_std3 vkSsiWordSlots_store
#assert_std3 vkSsiU32Slots_load
#assert_std3 vkSsiU32Slots_store
#assert_std3 vkSsi_array64_four_eq
#assert_std3 vkSsiNumSlot_store
#assert_std3 vkSsiNumAt_to_slot
#assert_std3 vkSsiNumAt_to_slot_sep
#assert_std3 vkSsiNumAt_to_ro
#assert_std3 vkSsiNumRoAt_lift
#assert_std3 vkSsiU64ArrayAt_load
#assert_std3 vkSsiU64ArrayAt_store
#assert_std3 vkSsiU64ArrayAt_to_ro
#assert_std3 vkSsiArenaLimbsAt_open
#assert_std3 vkSsiArenaLimbsAt_close
#assert_std3 vkSsiArenaHdr_loads
#assert_std3 vkSsiArenaExtends_refl
#assert_std3 vkSsiArenaExtends_trans
#assert_std3 vkSsiNumInArena_extends
#assert_std3 vkSsiNumInArena_zero
#assert_std3 vkSsi_intSign_lt
#assert_std3 vkSsi_intSign_gt
#assert_std3 vkSsi_intSign_eq
#assert_std3 vkSsi_slice_all_lt_base
#assert_std3 vkSsiLimbsVal_lt_of_len_lt
#assert_std3 brep_vkssi_bi_from_i64_wp
#assert_std3 brep_vkssi_bi_cmp_mag_wp

end LeanQbe.T.Examples.BRep.Proofs
