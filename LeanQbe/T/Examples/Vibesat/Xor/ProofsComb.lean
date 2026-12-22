/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Xor.Proofs2
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules

/-!
# `Vibesat.Xor.ProofsComb`: WP Proof for `vxg2_step_xor_comb`

Direct `FC.Head` WP proof (`<= std3`) for sparse $\mathbb{F}_2$ Gauss-Jordan linear
combination and derived-clause (`k ∈ 1..4`) materialization.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Xor

open Std Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Vibesat.Common
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Vibesat.Ref

/-! ## 0. Pure Bounds, Address, Spatial Focus & `FC.Head` Micro-Kit -/

private theorem pc_lt64 {a b : Nat} (ha : a ≤ b) (hb : b < 2 ^ 64) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt ha hb
private theorem pc_add1_64 {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := bv64_add_x a 1#64 h
private theorem pc_add1_32 {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem pc_mul8_lt {n k : Nat} (hn : n < 2048) (hk : k < 8) : 8 * n + k < 16384 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.mul_add_one 8 n ▸ Nat.mul_le_mul_left 8 hn)
private theorem pc_lt_succ_ne {a b : Nat} (h : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne
private theorem pc_eq_le_nlt {a b : Nat} (hle : a ≤ b) (hnl : ¬ a < b) : a = b :=
  Nat.le_antisymm hle (Nat.le_of_not_lt hnl)
private theorem pc_sub_lt {n i : Nat} (hlt : i < n) : n - (i + 1) < n - i :=
  Nat.sub_lt_sub_left hlt (Nat.lt_succ_self i)

private theorem pc_mkLit_lt {v nv : Nat} {pol : Bool} (hv : v < nv) : mkLit v pol < 2 * nv := by
  unfold mkLit; cases pol
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _)
      (Nat.mul_add_one 2 v ▸ Nat.mul_le_mul_left 2 hv)
  · exact Nat.mul_lt_mul_of_pos_left hv (by decide)

private theorem pc_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]

private theorem sep_pull_r {A B C : Mem 64 → Prop} : (A ⋆ B) ⋆ C = B ⋆ (A ⋆ C) := by
  rw [sep_comm A B, sep_assoc]

section CombKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
variable {w : BitVec 64} {s0 s1 s2 s3 s4 s5 s6 : List (BitVec 32)} {P R T : Mem 64 → Prop}

private theorem ws_pull2 :
    Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ T =
      array (t := i32) (w + 131072#64) s2 ⋆
        ((((array (t := i32) w s0 ⋆ array (t := i32) (w + 65536#64) s1) ⋆
          array (t := i32) (w + 196608#64) s3) ⋆ array (t := i32) (w + 262144#64) s4) ⋆
          array (t := i32) (w + 327680#64) s5 ⋆ array (t := i32) (w + 393216#64) s6 ⋆ T) := by
  dsimp only [Vxg2WorkSlices, WasmCnfWorkSlices]
  rw [sep_pull_r (B := array (t := i32) (w + 131072#64) s2),
    sep_assoc (array (t := i32) (w + 131072#64) s2),
    sep_assoc (array (t := i32) (w + 131072#64) s2),
    sep_assoc (array (t := i32) (w + 131072#64) s2),
    sep_assoc (array (t := i32) (w + 131072#64) s2)]

private theorem ws_pull3 :
    Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ T =
      array (t := i32) (w + 196608#64) s3 ⋆
        ((((array (t := i32) w s0 ⋆ array (t := i32) (w + 65536#64) s1 ⋆
          array (t := i32) (w + 131072#64) s2) ⋆ array (t := i32) (w + 262144#64) s4) ⋆
          array (t := i32) (w + 327680#64) s5) ⋆ array (t := i32) (w + 393216#64) s6 ⋆ T) := by
  dsimp only [Vxg2WorkSlices, WasmCnfWorkSlices]
  rw [sep_pull_r (B := array (t := i32) (w + 196608#64) s3),
    sep_assoc (array (t := i32) (w + 196608#64) s3),
    sep_assoc (array (t := i32) (w + 196608#64) s3),
    sep_assoc (array (t := i32) (w + 196608#64) s3)]

private theorem ws_pull4 :
    Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ T =
      array (t := i32) (w + 262144#64) s4 ⋆
        (((array (t := i32) w s0 ⋆ array (t := i32) (w + 65536#64) s1 ⋆
          array (t := i32) (w + 131072#64) s2 ⋆ array (t := i32) (w + 196608#64) s3) ⋆
          array (t := i32) (w + 327680#64) s5) ⋆ array (t := i32) (w + 393216#64) s6 ⋆ T) := by
  dsimp only [Vxg2WorkSlices, WasmCnfWorkSlices]
  rw [sep_pull_r (B := array (t := i32) (w + 262144#64) s4),
    sep_assoc (array (t := i32) (w + 262144#64) s4),
    sep_assoc (array (t := i32) (w + 262144#64) s4)]

private theorem ws_pull5 :
    Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ T =
      array (t := i32) (w + 327680#64) s5 ⋆
        ((array (t := i32) w s0 ⋆ array (t := i32) (w + 65536#64) s1 ⋆
          array (t := i32) (w + 131072#64) s2 ⋆ array (t := i32) (w + 196608#64) s3 ⋆
          array (t := i32) (w + 262144#64) s4) ⋆ array (t := i32) (w + 393216#64) s6 ⋆ T) := by
  dsimp only [Vxg2WorkSlices, WasmCnfWorkSlices]
  rw [sep_pull_r (B := array (t := i32) (w + 327680#64) s5),
    sep_assoc (array (t := i32) (w + 327680#64) s5)]

private theorem ws_pull6 :
    Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ T =
      array (t := i32) (w + 393216#64) s6 ⋆
        ((array (t := i32) w s0 ⋆ array (t := i32) (w + 65536#64) s1 ⋆
          array (t := i32) (w + 131072#64) s2 ⋆ array (t := i32) (w + 196608#64) s3 ⋆
          array (t := i32) (w + 262144#64) s4 ⋆ array (t := i32) (w + 327680#64) s5) ⋆ T) := by
  dsimp only [Vxg2WorkSlices, WasmCnfWorkSlices]; exact sep_pull_r

private theorem ws_pull45 :
    Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ T =
      array (t := i32) (w + 262144#64) s4 ⋆ array (t := i32) (w + 327680#64) s5 ⋆
        (((array (t := i32) w s0 ⋆ array (t := i32) (w + 65536#64) s1 ⋆
          array (t := i32) (w + 131072#64) s2 ⋆ array (t := i32) (w + 196608#64) s3) ⋆
          array (t := i32) (w + 393216#64) s6) ⋆ T) := by
  dsimp only [Vxg2WorkSlices, WasmCnfWorkSlices]
  rw [sep_assoc _ (array (t := i32) (w + 262144#64) s4) (array (t := i32) (w + 327680#64) s5),
    sep_pull_r (B := array (t := i32) (w + 262144#64) s4 ⋆ array (t := i32) (w + 327680#64) s5),
    sep_assoc (array (t := i32) (w + 262144#64) s4 ⋆ array (t := i32) (w + 327680#64) s5)]

private theorem ws_pull06 :
    Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ T =
      array (t := i32) w s0 ⋆ array (t := i32) (w + 393216#64) s6 ⋆
        (array (t := i32) (w + 65536#64) s1 ⋆ (array (t := i32) (w + 131072#64) s2 ⋆
          (array (t := i32) (w + 196608#64) s3 ⋆ (array (t := i32) (w + 262144#64) s4 ⋆
            (array (t := i32) (w + 327680#64) s5 ⋆ T))))) := by
  rw [ws_pull6]
  have h0 : ((array (t := i32) w s0 ⋆ array (t := i32) (w + 65536#64) s1 ⋆
      array (t := i32) (w + 131072#64) s2 ⋆ array (t := i32) (w + 196608#64) s3 ⋆
      array (t := i32) (w + 262144#64) s4 ⋆ array (t := i32) (w + 327680#64) s5) ⋆ T) =
      array (t := i32) w s0 ⋆ (array (t := i32) (w + 65536#64) s1 ⋆
        (array (t := i32) (w + 131072#64) s2 ⋆ (array (t := i32) (w + 196608#64) s3 ⋆
          (array (t := i32) (w + 262144#64) s4 ⋆ (array (t := i32) (w + 327680#64) s5 ⋆ T))))) := by
    simp only [sep_assoc]
  rw [h0, ← sep_assoc, sep_comm (array (t := i32) (w + 393216#64) s6)]

private theorem pc_ptr_off {base c off : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hc : c * 4#64 = off) (hk : wp Γ Q X (k (base + off, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm c, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl (hc ▸ hk)

private theorem pc_ld {base : BitVec 64} {idx : Arg Val i64} {xs : List (BitVec 32)} {n : Nat}
    {k : Val i32 → Expr Val Cont rs} (hn : idx.val.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (pc_addr4 hn) hlt hm hk

private theorem pc_ld_cert {base : BitVec 64} {idx : Arg Val i64} {xs : List (BitVec 32)}
    {n : Nat} {k : Val i32 → Expr Val Cont rs} (hn : idx.val.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  pc_ld hn hlt (sep_assoc (array (t := i32) base xs) _ R ▸ hm) hk

private theorem pc_st_at {base addr : BitVec 64} {v : Arg Val i32} {val : BitVec 32}
    {xs : List (BitVec 32)} {n : Nat} {k : Expr Val Cont rs} (hv : v.val = val)
    (ha : addr = base + BitVec.ofNat 64 (i32.bytes * n)) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var addr) k) m :=
  wp_store_array (t := i32) (by decide) ha hlt hm fun m' hm' => hk m' (hv ▸ hm')

private theorem pc_st {base : BitVec 64} {idx : Arg Val i64} {v : Arg Val i32} {val : BitVec 32}
    {xs : List (BitVec 32)} {n : Nat} {k : Expr Val Cont rs} (hv : v.val = val)
    (hn : idx.val.toNat = n) (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| pc_st_at hv (pc_addr4 hn) hlt hm hk

private theorem pc_ld_ws2 {idx : Arg Val i64} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.val.toNat = n) (hlt : n < s2.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m) (hk : wp Γ Q X (k (s2[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 131072#64), .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  pc_ld hn hlt (ws_pull2 ▸ sep_pull_r ▸ hm) hk

private theorem pc_st_ws2 {idx : Arg Val i64} {v : Arg Val i32} {val : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} (hv : v.val = val) (hn : idx.val.toNat = n) (hlt : n < s2.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hk : ∀ m', (P ⋆ Vxg2WorkSlices w s0 s1 (s2.set n val) s3 s4 s5 s6 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 131072#64), .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  pc_st hv hn hlt (ws_pull2 ▸ sep_pull_r ▸ hm) fun m' hm' =>
    hk m' (sep_pull_r.symm ▸ ws_pull2.symm ▸ hm')

private theorem pc_st_ws3 {idx : Arg Val i64} {v : Arg Val i32} {val : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} (hv : v.val = val) (hn : idx.val.toNat = n) (hlt : n < s3.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hk : ∀ m', (P ⋆ Vxg2WorkSlices w s0 s1 s2 (s3.set n val) s4 s5 s6 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 196608#64), .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  pc_st hv hn hlt (ws_pull3 ▸ sep_pull_r ▸ hm) fun m' hm' =>
    hk m' (sep_pull_r.symm ▸ ws_pull3.symm ▸ hm')

private theorem pc_st_ws3_at {addr : BitVec 64} {v : Arg Val i32} {val : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} (hv : v.val = val)
    (ha : addr = (w + 196608#64) + BitVec.ofNat 64 (i32.bytes * n)) (hlt : n < s3.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hk : ∀ m', (P ⋆ Vxg2WorkSlices w s0 s1 s2 (s3.set n val) s4 s5 s6 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var addr) k) m :=
  pc_st_at hv ha hlt (ws_pull3 ▸ sep_pull_r ▸ hm) fun m' hm' =>
    hk m' (sep_pull_r.symm ▸ ws_pull3.symm ▸ hm')

private theorem pc_ld_ws4 {idx : Arg Val i64} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.val.toNat = n) (hlt : n < s4.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m) (hk : wp Γ Q X (k (s4[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 262144#64), .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  pc_ld hn hlt (ws_pull4 ▸ sep_pull_r ▸ hm) hk

private theorem pc_st_ws4 {idx : Arg Val i64} {v : Arg Val i32} {val : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} (hv : v.val = val) (hn : idx.val.toNat = n) (hlt : n < s4.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hk : ∀ m', (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 (s4.set n val) s5 s6 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 262144#64), .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  pc_st hv hn hlt (ws_pull4 ▸ sep_pull_r ▸ hm) fun m' hm' =>
    hk m' (sep_pull_r.symm ▸ ws_pull4.symm ▸ hm')

private theorem pc_ld_ws5 {idx : Arg Val i64} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.val.toNat = n) (hlt : n < s5.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m) (hk : wp Γ Q X (k (s5[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 327680#64), .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  pc_ld hn hlt (ws_pull5 ▸ sep_pull_r ▸ hm) hk

private theorem pc_st_ws6 {idx : Arg Val i64} {v : Arg Val i32} {val : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} (hv : v.val = val) (hn : idx.val.toNat = n) (hlt : n < s6.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hk : ∀ m', (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 (s6.set n val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 393216#64), .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  pc_st hv hn hlt (ws_pull6 ▸ sep_pull_r ▸ hm) fun m' hm' =>
    hk m' (sep_pull_r.symm ▸ ws_pull6.symm ▸ hm')

private theorem pc_st_ws6_at {addr : BitVec 64} {v : Arg Val i32} {val : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} (hv : v.val = val)
    (ha : addr = (w + 393216#64) + BitVec.ofNat 64 (i32.bytes * n)) (hlt : n < s6.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hk : ∀ m', (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 (s6.set n val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var addr) k) m :=
  pc_st_at hv ha hlt (ws_pull6 ▸ sep_pull_r ▸ hm) fun m' hm' =>
    hk m' (sep_pull_r.symm ▸ ws_pull6.symm ▸ hm')

private theorem pc_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem pc_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem pc_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem pc_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem pc_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem pc_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem pc_clear_fail (hClear : Γ.Has "vxg2_clear_marks" vxg2ClearMarksSpec)
    {tcnt : BitVec 64} {nv : Nat} {Q : Post [i64]}
    (hmrkL : s4.length = 16384) (htqL : s5.length = 16384) (hnv : nv ≤ 8192)
    (htcnt : tcnt.toNat ≤ 16384) (htqBnd : ∀ q < tcnt.toNat, (s5.getD q 0#32).toNat < nv)
    (hcov : ∀ v < nv, s4.getD v 0#32 ≠ 0#32 → ∃ q < tcnt.toNat, (s5.getD q 0#32).toNat = v)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hQ : ∀ mrk' m', mrk'.length = 16384 → (∀ v < nv, mrk'.getD v 0#32 = 0#32) →
      (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 mrk' s5 s6 ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "vxg2_clear_marks"
      (.var (w + 262144#64), .var (w + 327680#64), .var tcnt, ()) fun _ =>
        .ret (.imm 0#64, ())) m :=
  vxg2_clear_marks_ret_wp hClear hmrkL htqL hnv htcnt htqBnd hcov
    (ws_pull45 ▸ sep_pull_r ▸ hm) fun mrk' m' hL hZ hm' =>
    hQ mrk' m' hL hZ (sep_pull_r.symm ▸ ws_pull45.symm ▸ hm')

private theorem pc_append_call (hApp : Γ.Has "vxg2_append_clause" vxg2AppendClauseSpec)
    {clen : Arg Val i64} {cn : BitVec 64} {nv : Nat} {F0 Facc : List (List Nat)}
    {k : Tup Val [i64] → Expr Val Cont rs} (hclen : clen.val = cn)
    (houtL : s0.length = 16384) (htmpL : s6.length = 16384) (hcl : cn.toNat ≤ 16384)
    (hdec : Cnf1Decoded s0 nv Facc) (hinv : Vxg2StreamInv nv F0 Facc)
    (hbnd : ∀ l ∈ (s6.take cn.toNat).map BitVec.toNat, l < 2 * nv)
    (hent : ∀ α : Nat → Bool, ClausesSat α F0 → ClauseSat α ((s6.take cn.toNat).map BitVec.toNat))
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hk : ∀ r out' m', out'.length = 16384 →
      (∃ Facc', Cnf1Decoded out' nv Facc' ∧ Vxg2StreamInv nv F0 Facc') →
      (P ⋆ Vxg2WorkSlices w out' s1 s2 s3 s4 s5 s6 ⋆ R) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "vxg2_append_clause"
      (.var w, .var (w + 393216#64), clen, ()) k) m := by
  refine head_wp_call (vs := (w, w + 393216#64, cn, ())) (by cases hclen; rfl) ?_
  refine hApp (w, w + 393216#64, cn, ()) m _ X
    ⟨s0, s6, nv, F0, Facc, _, ws_pull06 ▸ sep_pull_r ▸ hm, houtL, htmpL.symm ▸ hcl,
      htmpL.symm ▸ by decide, hdec, hinv, hbnd, hent, fun r out' m' hout'L _ hinv' hm' =>
        hk r out' m' hout'L hinv' (sep_pull_r.symm ▸ ws_pull06.symm ▸ hm')⟩

end CombKit

/-! ## 1. Shared Mark-Zero Verification & Pure Combination Helpers -/

public theorem mrk_all_zero_of_tq_checked {mrk tq : List (BitVec 32)} {nv tcnt : Nat}
    (hcov : ∀ v < nv, mrk.getD v 0#32 ≠ 0#32 → ∃ q < tcnt, (tq.getD q 0#32).toNat = v)
    (hchk : ∀ q < tcnt, mrk.getD (tq.getD q 0#32).toNat 0#32 = 0#32) :
    ∀ v < nv, mrk.getD v 0#32 = 0#32 := by
  intro v hv
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨q, hq, hqv⟩ := hcov v hv hne
  exact hne (hqv ▸ hchk q hq)

private theorem bv32_mask_bit_lit (vu m : BitVec 32) (u : BitVec 64)
    (hvu : vu.toNat < 8192) (hu : u.toNat < 6) :
    ((vu <<< (1 : Nat)) ||| ((m >>> ((u.setWidth 32).toNat % 32)) &&& 1#32)).toNat =
      mkLit vu.toNat (!((m.toNat >>> u.toNat) % 2 == 1)) := by
  have hshU : (u.setWidth 32).toNat % 32 = u.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hu (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hu (by decide))]
  have hb : ((m >>> ((u.setWidth 32).toNat % 32)) &&& 1#32).toNat = (m.toNat >>> u.toNat) % 2 := by
    rw [hshU, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      show (1#32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hle1 : ((m >>> ((u.setWidth 32).toNat % 32)) &&& 1#32).toNat ≤ 1 := by
    rw [hb]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))
  change ((vu <<< (1 : BitVec 32)) ||| ((m >>> ((u.setWidth 32).toNat % 32)) &&& 1#32)).toNat = _
  rw [bv32_lit_mkLit_neg vu _ hvu hle1]; congr 2
  by_cases h1 : (m.toNat >>> u.toNat) % 2 = 1
  · have hbv : (m >>> ((u.setWidth 32).toNat % 32)) &&& 1#32 = 1#32 :=
      BitVec.eq_of_toNat_eq (by rw [hb, h1]; rfl)
    rw [hbv, h1]; rfl
  · have h0 : (m.toNat >>> u.toNat) % 2 = 0 :=
      Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ (pc_lt_succ_ne (Nat.mod_lt _ (by decide : 0 < 2)) h1))
    have hbv : (m >>> ((u.setWidth 32).toNat % 32)) &&& 1#32 = 0#32 :=
      BitVec.eq_of_toNat_eq (by rw [hb, h0]; rfl)
    rw [hbv, h0]; rfl

private theorem xorMaskClause_prefix_snoc (vs : List Nat) (mask u : Nat) (hu : u < vs.length) :
    ((List.range (u + 1)).map fun i => mkLit (vs[i]?.getD 0) (!((mask >>> i) % 2 == 1))) =
      ((List.range u).map fun i => mkLit (vs[i]?.getD 0) (!((mask >>> i) % 2 == 1))) ++
        [mkLit (vs[u]'hu) (!((mask >>> u) % 2 == 1))] := by
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.getElem?_eq_getElem hu, Option.getD_some]

private theorem comb_j_inv_step {F0 : List (List Nat)} {certs mrkJ tq1 : List (BitVec 32)}
    {ovPos j tcnt nv : BitVec 64} {ov32 rhsBv : BitVec 32}
    (hmrkJL : mrkJ.length = 16384) (hnv8192 : nv.toNat ≤ 8192)
    (hovLtMrk : ov32.toNat < mrkJ.length) (hovFit : ovPos.toNat + j.toNat < certs.length)
    (hov32Eq : ov32 = certs.getD (ovPos.toNat + j.toNat) 0#32)
    (hovLtNv : ov32.toNat < nv.toNat) (hmrkOv1 : mrkJ.getD ov32.toNat 0#32 = 1#32)
    (hj1 : (j + 1#64).toNat = j.toNat + 1)
    (hovBndJ : ∀ i < j.toNat, (certs.getD (ovPos.toNat + i) 0#32).toNat < nv.toNat)
    (hmrkJ01 : ∀ v < nv.toNat, mrkJ.getD v 0#32 = 0#32 ∨ mrkJ.getD v 0#32 = 1#32)
    (hcovJ : ∀ v < nv.toNat, mrkJ.getD v 0#32 ≠ 0#32 →
      ∃ q < tcnt.toNat, (tq1.getD q 0#32).toNat = v)
    (hsumJ : ∀ α : Nat → Bool, ClausesSat α F0 →
      (xorMrk32Sum mrkJ α nv.toNat !=
        xorEvalVars α ((slice32 certs ovPos.toNat j.toNat).map BitVec.toNat)) =
        (rhsBv != 0#32)) :
    let pkM := mrkJ.set ov32.toNat 0#32
    (∀ i < (j + 1#64).toNat, (certs.getD (ovPos.toNat + i) 0#32).toNat < nv.toNat) ∧
    (∀ v < nv.toNat, pkM.getD v 0#32 = 0#32 ∨ pkM.getD v 0#32 = 1#32) ∧
    (∀ v < nv.toNat, pkM.getD v 0#32 ≠ 0#32 → ∃ q < tcnt.toNat, (tq1.getD q 0#32).toNat = v) ∧
    (∀ α : Nat → Bool, ClausesSat α F0 →
      (xorMrk32Sum pkM α nv.toNat !=
        xorEvalVars α ((slice32 certs ovPos.toNat (j + 1#64).toNat).map BitVec.toNat)) =
        (rhsBv != 0#32)) := by
  refine ⟨fun i hi => by
      rw [hj1] at hi
      by_cases hij : i = j.toNat
      · subst hij; rw [← hov32Eq]; exact hovLtNv
      · exact hovBndJ i (pc_lt_succ_ne hi hij),
    fun v hv => by
      by_cases hvo : v = ov32.toNat
      · subst hvo; rw [getD_set_self _ _ _ _ hovLtMrk]; exact Or.inl rfl
      · rw [getD_set_ne _ _ _ (Ne.symm hvo)]; exact hmrkJ01 v hv,
    fun v hv hne => by
      by_cases hvo : v = ov32.toNat
      · subst hvo; rw [getD_set_self _ _ _ _ hovLtMrk] at hne; exact absurd rfl hne
      · rw [getD_set_ne _ _ _ (Ne.symm hvo)] at hne; exact hcovJ v hv hne,
    fun α hα => by
      rw [xorMrk32Sum_clear_one α hovLtNv (hmrkJL.symm ▸ Nat.le_trans hnv8192 (by decide)) hmrkOv1,
        hj1, slice32_snoc certs ovPos.toNat j.toNat hovFit,
        List.map_append, List.map_cons, List.map_nil, xorEvalVars_snoc,
        getElem_eq_getD_u32 certs _ hovFit, ← hov32Eq, ← hsumJ α hα]
      cases xorMrk32Sum mrkJ α nv.toNat <;> cases xorEvalVars α _ <;> cases α ov32.toNat <;> rfl⟩

private theorem comb_outSlice_props {F0 : List (List Nat)} {certs mrkJ : List (BitVec 32)}
    {ovPos nv : Nat} {outK32 rhsBv : BitVec 32}
    (hovFit : ovPos + outK32.toNat ≤ certs.length)
    (hovBndJ : ∀ i < outK32.toNat, (certs.getD (ovPos + i) 0#32).toNat < nv)
    (hmrkZero : ∀ v < nv, mrkJ.getD v 0#32 = 0#32)
    (hsumJ : ∀ α : Nat → Bool, ClausesSat α F0 →
      (xorMrk32Sum mrkJ α nv !=
        xorEvalVars α ((slice32 certs ovPos outK32.toNat).map BitVec.toNat)) = (rhsBv != 0#32)) :
    let outSlice := slice32 certs ovPos outK32.toNat
    outSlice.length = outK32.toNat ∧
    (∀ t < outK32.toNat, outSlice.getD t 0#32 = certs.getD (ovPos + t) 0#32) ∧
    (∀ v ∈ outSlice.map BitVec.toNat, v < nv) ∧
    XorRowEntailed F0 ⟨outSlice.map BitVec.toNat, rhsBv != 0#32⟩ := by
  let outSlice := slice32 certs ovPos outK32.toNat
  have hL : outSlice.length = outK32.toNat := by
    dsimp only [outSlice, slice32]
    rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hovFit)]
  have hGet : ∀ t < outK32.toNat, outSlice.getD t 0#32 = certs.getD (ovPos + t) 0#32 := by
    intro t ht; have hltS : t < outSlice.length := hL.symm ▸ ht
    rw [← getElem_eq_getD_u32 outSlice t hltS, slice32_getElem certs ovPos outK32.toNat t hltS,
      getElem_eq_getD_u32 certs _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _) hovFit)]
  refine ⟨hL, hGet, fun v hv => ?_, fun α hα => ?_⟩
  · rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
    rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
    rw [getElem_eq_getD_u32 outSlice t ht, hGet t (hL ▸ ht)]; exact hovBndJ t (hL ▸ ht)
  · have hs := hsumJ α hα; rw [xorMrk32Sum_zero α hmrkZero, Bool.false_bne] at hs; exact hs

private theorem comb_pool_init {poolWs : List (BitVec 32)} {nXors : Nat} {outK32 rhsBv : BitVec 32}
    (hpoolL : poolWs.length = 16384) (hnxLt : nXors < 2048) :
    let pool1 := (poolWs.set (8 * nXors) outK32).set (8 * nXors + 1) rhsBv
    pool1.length = 16384 ∧ (∀ i < 8 * nXors, pool1.getD i 0#32 = poolWs.getD i 0#32) ∧
    pool1.getD (8 * nXors) 0#32 = outK32 ∧ pool1.getD (8 * nXors + 1) 0#32 = rhsBv := by
  have hst0 : 8 * nXors < poolWs.length := hpoolL.symm ▸ pc_mul8_lt hnxLt (by decide : 0 < 8)
  have hst1 : 8 * nXors + 1 < (poolWs.set (8 * nXors) outK32).length := by
    rw [List.length_set, hpoolL]; exact pc_mul8_lt hnxLt (by decide : 1 < 8)
  refine ⟨by simp only [List.length_set, hpoolL], fun i hi => ?_, ?_, getD_set_self _ _ _ _ hst1⟩
  · rw [getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hi)),
      getD_set_ne _ _ _ (Nat.ne_of_gt hi)]
  · rw [getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_succ_self _)), getD_set_self _ _ _ _ hst0]

private theorem comb_pool_w_step {poolWs poolW certs : List (BitVec 32)}
    {nXors ovPos w outK : Nat} {outK32 rhsBv valW : BitVec 32}
    (hpoolWL : poolW.length = 16384) (hnxLt : nXors < 2048) (hwLt : w < 6)
    (hpreW : ∀ i < 8 * nXors, poolW.getD i 0#32 = poolWs.getD i 0#32)
    (h0W : poolW.getD (8 * nXors) 0#32 = outK32) (h1W : poolW.getD (8 * nXors + 1) 0#32 = rhsBv)
    (hvsW : ∀ t < min w outK, poolW.getD (8 * nXors + 2 + t) 0#32 = certs.getD (ovPos + t) 0#32)
    (hval : w < outK → valW = certs.getD (ovPos + w) 0#32) :
    let pkP := poolW.set (8 * nXors + 2 + w) valW
    (∀ i < 8 * nXors, pkP.getD i 0#32 = poolWs.getD i 0#32) ∧
    pkP.getD (8 * nXors) 0#32 = outK32 ∧ pkP.getD (8 * nXors + 1) 0#32 = rhsBv ∧
    (∀ t < min (w + 1) outK, pkP.getD (8 * nXors + 2 + t) 0#32 = certs.getD (ovPos + t) 0#32) := by
  have hstW : 8 * nXors + 2 + w < poolW.length := by
    rw [hpoolWL, Nat.add_assoc]; exact pc_mul8_lt hnxLt (Nat.add_lt_add_left hwLt 2)
  refine ⟨fun i hi => by
      rw [getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi
        (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ w))))]; exact hpreW i hi,
    by rw [getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide))
        (Nat.le_add_right _ w)))]; exact h0W,
    by rw [getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (by decide : 1 < 2) _) (Nat.le_add_right _ w)))]; exact h1W,
    fun t ht => ?_⟩
  have htwLe : t < w + 1 := Nat.lt_of_lt_of_le ht (Nat.min_le_left _ _)
  have htk : t < outK := Nat.lt_of_lt_of_le ht (Nat.min_le_right _ _)
  by_cases htw : t = w
  · subst htw; rw [getD_set_self _ _ _ _ hstW]; exact hval htk
  · rw [getD_set_ne _ _ _ (fun heq => htw (Nat.add_left_cancel heq).symm)]
    exact hvsW t (Nat.lt_min.mpr ⟨pc_lt_succ_ne htwLe htw, htk⟩)

private theorem comb_k1_pure {F0 : List (List Nat)} {certs : List (BitVec 32)} {ovPos nv : Nat}
    {outK32 rhsBv : BitVec 32} (hnv8192 : nv ≤ 8192) (hrhsLe1 : rhsBv.toNat ≤ 1)
    (hk1 : outK32.toNat = 1) (hovFit : ovPos + outK32.toNat ≤ certs.length)
    (hovBndJ : ∀ i < outK32.toNat, (certs.getD (ovPos + i) 0#32).toNat < nv)
    (houtSliceL : (slice32 certs ovPos outK32.toNat).length = outK32.toNat)
    (houtSliceGet : ∀ t < outK32.toNat,
      (slice32 certs ovPos outK32.toNat).getD t 0#32 = certs.getD (ovPos + t) 0#32)
    (hrowEnt : XorRowEntailed F0
      ⟨(slice32 certs ovPos outK32.toNat).map BitVec.toNat, rhsBv != 0#32⟩) :
    ∃ hv0In : ovPos < certs.length,
      let ulitBv := ((certs[ovPos]'hv0In) <<< (1 : Nat)) ||| (rhsBv ^^^ 1#32)
      ulitBv.toNat < 2 * nv ∧ (ulitBv ^^^ 1#32).toNat < 2 * nv ∧
      ∀ α : Nat → Bool, ClausesSat α F0 → litEval α ulitBv.toNat = true := by
  have hv0In : ovPos < certs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (hk1 ▸ by decide : 0 < outK32.toNat)) hovFit
  have hv0Lt : (certs.getD ovPos 0#32).toNat < nv := by
    have h0 := hovBndJ 0 (hk1 ▸ by decide); rwa [Nat.add_zero] at h0
  have houtVars1 : (slice32 certs ovPos outK32.toNat).map BitVec.toNat =
      [(certs.getD ovPos 0#32).toNat] := by
    have hlen1 : (slice32 certs ovPos outK32.toNat).length = 1 := houtSliceL.trans hk1
    have h0 := houtSliceGet 0 (hk1 ▸ by decide); rw [Nat.add_zero] at h0
    rcases hs : slice32 certs ovPos outK32.toNat with _ | ⟨x, _ | _⟩
    · rw [hs] at hlen1; nomatch hlen1
    · rw [hs] at h0; change x = _ at h0; rw [h0]; rfl
    · rw [hs] at hlen1; nomatch hlen1
  have huEnt := unit_entailed_of_xorRow (houtVars1 ▸ hrowEnt)
  have hulitNat : (((certs[ovPos]'hv0In) <<< (1 : Nat)) ||| (rhsBv ^^^ 1#32)).toNat =
      mkLit (certs.getD ovPos 0#32).toNat (rhsBv != 0#32) := by
    rw [getElem_eq_getD_u32 certs ovPos hv0In]
    exact bv32_lit_mkLit _ rhsBv (Nat.lt_of_lt_of_le hv0Lt hnv8192) hrhsLe1
  have hulitLt : (((certs[ovPos]'hv0In) <<< (1 : Nat)) ||| (rhsBv ^^^ 1#32)).toNat < 2 * nv :=
    hulitNat ▸ pc_mkLit_lt hv0Lt
  refine ⟨hv0In, hulitLt, ?_, fun α hα => hulitNat ▸ huEnt α hα⟩
  rw [bv32_xor1_toNat]; exact xor1_lt_even hulitLt (Nat.mul_mod_right 2 nv)

private theorem comb_k2_pure {F0 : List (List Nat)} {certs tmpWs : List (BitVec 32)}
    {ovPos nv : Nat} {outK32 rhsBv : BitVec 32} (hnv8192 : nv ≤ 8192) (hrhsLe1 : rhsBv.toNat ≤ 1)
    (hk2 : outK32.toNat = 2) (hovFit : ovPos + outK32.toNat ≤ certs.length)
    (hovBndJ : ∀ i < outK32.toNat, (certs.getD (ovPos + i) 0#32).toNat < nv)
    (houtSliceL : (slice32 certs ovPos outK32.toNat).length = outK32.toNat)
    (houtSliceGet : ∀ t < outK32.toNat,
      (slice32 certs ovPos outK32.toNat).getD t 0#32 = certs.getD (ovPos + t) 0#32)
    (hrowEnt : XorRowEntailed F0
      ⟨(slice32 certs ovPos outK32.toNat).map BitVec.toNat, rhsBv != 0#32⟩)
    (htmpL : tmpWs.length = 16384) :
    ∃ (hv0In : ovPos < certs.length) (hv1In : ovPos + 1 < certs.length),
      let v0 := certs[ovPos]'hv0In; let v1 := certs[ovPos + 1]'hv1In
      let tmpB := (tmpWs.set 0 ((v0 <<< (1 : Nat)) ||| rhsBv)).set 1 ((v1 <<< (1 : Nat)) ||| 1#32)
      let tmpD := (tmpB.set 0 ((v0 <<< (1 : Nat)) ||| (rhsBv ^^^ 1#32))).set 1 (v1 <<< (1 : Nat))
      (∀ l ∈ (tmpB.take 2).map BitVec.toNat, l < 2 * nv) ∧
      (∀ α, ClausesSat α F0 → ClauseSat α ((tmpB.take 2).map BitVec.toNat)) ∧
      (∀ l ∈ (tmpD.take 2).map BitVec.toNat, l < 2 * nv) ∧
      (∀ α, ClausesSat α F0 → ClauseSat α ((tmpD.take 2).map BitVec.toNat)) := by
  have hv0In : ovPos < certs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (hk2 ▸ by decide : 0 < outK32.toNat)) hovFit
  have hv1In : ovPos + 1 < certs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hk2 ▸ by decide : 1 < outK32.toNat) _) hovFit
  let v0 := certs[ovPos]'hv0In; let v1 := certs[ovPos + 1]'hv1In
  have hv0Eq : v0 = certs.getD ovPos 0#32 := getElem_eq_getD_u32 certs _ hv0In
  have hv1Eq : v1 = certs.getD (ovPos + 1) 0#32 := getElem_eq_getD_u32 certs _ hv1In
  have hv0Lt : v0.toNat < nv := by
    rw [hv0Eq]; have h0 := hovBndJ 0 (hk2 ▸ by decide); rwa [Nat.add_zero] at h0
  have hv1Lt : v1.toNat < nv := hv1Eq ▸ hovBndJ 1 (hk2 ▸ by decide)
  have houtVars2 : (slice32 certs ovPos outK32.toNat).map BitVec.toNat = [v0.toNat, v1.toNat] := by
    have hlen2 : (slice32 certs ovPos outK32.toNat).length = 2 := houtSliceL.trans hk2
    have h0 := houtSliceGet 0 (hk2 ▸ by decide); rw [Nat.add_zero] at h0
    have h1 := houtSliceGet 1 (hk2 ▸ by decide)
    rcases hs : slice32 certs ovPos outK32.toNat with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩
    · rw [hs] at hlen2; nomatch hlen2
    · rw [hs] at hlen2; nomatch hlen2
    · rw [hs] at h0 h1; change x0 = _ at h0; change x1 = _ at h1; rw [hv0Eq, hv1Eq, h0, h1]; rfl
    · rw [hs] at hlen2; nomatch hlen2
  obtain ⟨hbin1, hbin2⟩ := bins_entailed_of_xorRow (houtVars2 ▸ hrowEnt)
  let tmpB := (tmpWs.set 0 ((v0 <<< (1 : Nat)) ||| rhsBv)).set 1 ((v1 <<< (1 : Nat)) ||| 1#32)
  let tmpD := (tmpB.set 0 ((v0 <<< (1 : Nat)) ||| (rhsBv ^^^ 1#32))).set 1 (v1 <<< (1 : Nat))
  have htkB : (tmpB.take 2).map BitVec.toNat =
      [mkLit v0.toNat (!(rhsBv != 0#32)), mkLit v1.toNat false] := by
    have htk : tmpB.take 2 = [(v0 <<< (1 : Nat)) ||| rhsBv, (v1 <<< (1 : Nat)) ||| 1#32] := by
      dsimp only [tmpB]
      rcases htw : tmpWs with _ | ⟨_, _ | ⟨_, _⟩⟩
      · rw [htw] at htmpL; nomatch htmpL
      · rw [htw] at htmpL; nomatch htmpL
      · rfl
    rw [htk]; simp only [List.map_cons, List.map_nil]
    have h0 : ((v0 <<< (1 : Nat)) ||| rhsBv).toNat = mkLit v0.toNat (!(rhsBv != 0#32)) :=
      bv32_lit_mkLit_neg v0 rhsBv (Nat.lt_of_lt_of_le hv0Lt hnv8192) hrhsLe1
    have h1 : ((v1 <<< (1 : Nat)) ||| 1#32).toNat = mkLit v1.toNat false :=
      bv32_lit_pol v1 (Nat.lt_of_lt_of_le hv1Lt hnv8192) 1#32 (by decide)
    rw [h0, h1]
  have htkD : (tmpD.take 2).map BitVec.toNat =
      [mkLit v0.toNat (rhsBv != 0#32), mkLit v1.toNat true] := by
    have htmpBL : tmpB.length = 16384 := by simp only [tmpB, List.length_set, htmpL]
    have htk : tmpD.take 2 = [(v0 <<< (1 : Nat)) ||| (rhsBv ^^^ 1#32), v1 <<< (1 : Nat)] := by
      dsimp only [tmpD]
      rcases htw : tmpB with _ | ⟨_, _ | ⟨_, _⟩⟩
      · rw [htw] at htmpBL; nomatch htmpBL
      · rw [htw] at htmpBL; nomatch htmpBL
      · rfl
    rw [htk]; simp only [List.map_cons, List.map_nil]
    have h0 : ((v0 <<< (1 : Nat)) ||| (rhsBv ^^^ 1#32)).toNat = mkLit v0.toNat (rhsBv != 0#32) :=
      bv32_lit_mkLit v0 rhsBv (Nat.lt_of_lt_of_le hv0Lt hnv8192) hrhsLe1
    have hsh1 : (v1 <<< (1 : Nat)).toNat = 2 * v1.toNat := by
      have hp := bv32_lit_pol v1 (Nat.lt_of_lt_of_le hv1Lt hnv8192) 0#32 (by decide)
      rwa [BitVec.or_zero, show (0#32).toNat = 0 from rfl, Nat.add_zero] at hp
    rw [h0, hsh1]; rfl
  refine ⟨hv0In, hv1In, ?_, fun α hα => htkB ▸ hbin1 α hα, ?_, fun α hα => htkD ▸ hbin2 α hα⟩
  · rw [htkB]; intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact pc_mkLit_lt hv0Lt
    · exact pc_mkLit_lt hv1Lt
  · rw [htkD]; intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact pc_mkLit_lt hv0Lt
    · exact pc_mkLit_lt hv1Lt

/-! ## 2. `k ∈ {3, 4}` Derived-Clause Materialization Sub-Proof -/

private theorem vxg2_comb_k34_wp {Γ : Env}
    {cert ovPos work : BitVec 64} {outK32 rhsBv : BitVec 32}
    {certs outWs offsWs valsWs poolW mrkJ tq1 tmpWs : List (BitVec 32)}
    {nv : Nat} {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {mlW : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jexit : Cont []}
    (hPop : Γ.Has "vxg2_popcnt32" vxg2Popcnt32Spec)
    (hApp : Γ.Has "vxg2_append_clause" vxg2AppendClauseSpec)
    (hnv8192 : nv ≤ 8192) (hkLe4 : outK32.toNat ≤ 4) (hrhsLe1 : rhsBv.toNat ≤ 1)
    (hcert60 : certs.length < 2 ^ 60) (hovFit : ovPos.toNat + outK32.toNat ≤ certs.length)
    (hovBndJ : ∀ i < outK32.toNat, (certs.getD (ovPos.toNat + i) 0#32).toNat < nv)
    (houtSliceL : (slice32 certs ovPos.toNat outK32.toNat).length = outK32.toNat)
    (houtSliceGet : ∀ t < outK32.toNat,
      (slice32 certs ovPos.toNat outK32.toNat).getD t 0#32 = certs.getD (ovPos.toNat + t) 0#32)
    (houtVarsBnd : ∀ v ∈ (slice32 certs ovPos.toNat outK32.toNat).map BitVec.toNat, v < nv)
    (hrowEnt : XorRowEntailed F0
      ⟨(slice32 certs ovPos.toNat outK32.toNat).map BitVec.toNat, rhsBv != 0#32⟩)
    (houtL : outWs.length = 16384) (htmpL : tmpWs.length = 16384)
    (hdecOut : Cnf1Decoded outWs nv Facc) (hinv : Vxg2StreamInv nv F0 Facc)
    (hmlW : (array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outWs offsWs valsWs poolW mrkJ tq1 tmpWs ⋆ R) mlW)
    (hJexit : ∀ (outM tmpM : List (BitVec 32)) (FaccM : List (List Nat)) (m' : Mem 64),
      outM.length = 16384 → tmpM.length = 16384 →
      Cnf1Decoded outM nv FaccM → Vxg2StreamInv nv F0 FaccM →
      (array (t := i32) cert certs ⋆
        Vxg2WorkSlices work outM offsWs valsWs poolW mrkJ tq1 tmpM ⋆ R) m' → Jexit () m') :
    wp Γ Q X
      (.let_ { sig := [i64], code := .trunc 64 32, args := (.var (outK32.setWidth 64), ()) }
        fun p =>
       .let_ { sig := [i32, i32], code := .shl i32, args := (.imm 1#32, .var p.1, ()) }
        fun p_lim =>
       .group (fun Js => Blocks.cons (fun (p_1 : Tup Val [i32]) =>
         .let_ { sig := [i32, i32], code := .cmp .ult i32 .bool rfl,
                 args := (.var p_1.1, .var p_lim.1, ()) } fun p =>
         .jnz (.var p.1)
           (.group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
              .let_ { sig := [i32, i32], code := .add i32, args := (.var p_1.1, .imm 1#32, ()) }
                fun p => .jump Js.1 (.var p.1, ())) Blocks.nil) fun Js_m =>
            .call (as := [i32]) (bs := [i32]) "vxg2_popcnt32" (.var p_1.1, ()) fun p =>
            .let_ { sig := [i32, i32], code := .and i32, args := (.var p.1, .imm 1#32, ()) }
              fun p =>
            .let_ { sig := [i32, i32], code := .xor i32, args := (.var rhsBv, .imm 1#32, ()) }
              fun p_2 =>
            .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool rfl,
                    args := (.var p.1, .var p_2.1, ()) } fun p =>
            .jnz (.var p.1)
              (.group (fun Js_1 => Blocks.cons (fun (p_u : Tup Val [i64]) =>
                 .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool rfl,
                         args := (.var p_u.1, .var (outK32.setWidth 64), ()) } fun p_3 =>
                 .jnz (.var p_3.1)
                   (.let_ { sig := [i64, i64], code := .add i64,
                            args := (.var ovPos, .var p_u.1, ()) } fun p_4 =>
                    .let_ { sig := [i64, i64], code := .mul i64,
                            args := (.var p_4.1, .imm 4#64, ()) } fun p_5 =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var cert, .var p_5.1, ()) } fun p_6 =>
                    .load i32 (.var p_6.1) fun ld =>
                    .let_ { sig := [i64, i64], code := .mul i64,
                            args := (.var p_u.1, .imm 4#64, ()) } fun p_7 =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var (work + 393216#64), .var p_7.1, ()) } fun p_8 =>
                    .let_ { sig := [i32, i32], code := .shl i32,
                            args := (.var ld, .imm 1#32, ()) } fun p_9 =>
                    .let_ { sig := [i64], code := .trunc 64 32,
                            args := (.var p_u.1, ()) } fun p_10 =>
                    .let_ { sig := [i32, i32], code := .lshr i32,
                            args := (.var p_1.1, .var p_10.1, ()) } fun p_11 =>
                    .let_ { sig := [i32, i32], code := .and i32,
                            args := (.var p_11.1, .imm 1#32, ()) } fun p_12 =>
                    .let_ { sig := [i32, i32], code := .or i32,
                            args := (.var p_9.1, .var p_12.1, ()) } fun p_13 =>
                    .store (.var p_13.1) (.var p_8.1)
                      (.let_ { sig := [i64, i64], code := .add i64,
                               args := (.var p_u.1, .imm 1#64, ()) } fun p_un =>
                       .jump Js_1.1 (.var p_un.1, ())))
                   (.call (as := [i64, i64, i64]) (bs := [i64]) "vxg2_append_clause"
                     (.var work, .var (work + 393216#64), .var (outK32.setWidth 64), ())
                     fun _ => .jump Js_m.1 ())) Blocks.nil)
               fun Js_u => .jump Js_u.1 (.imm 0#64, ()))
              (.jump Js_m.1 ()))
           (.jump Jexit ())) Blocks.nil)
       fun Js_0 => .jump Js_0.1 (.imm 0#32, ())) mlW := by
  let outKBv := outK32.setWidth 64
  have houtKBvNat : outKBv.toNat = outK32.toNat := bv_setWidth64_toNat outK32
  have htruncK : outKBv.setWidth 32 = outK32 := BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_setWidth, houtKBvNat, Nat.mod_eq_of_lt outK32.isLt]
  have h2kLe16 : 2 ^ outK32.toNat ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) hkLe4
  have hlim34 : ((1#32 : BitVec 32) <<< ((outKBv.setWidth 32).toNat % 32)).toNat =
      2 ^ outK32.toNat := by
    rw [htruncK, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hkLe4 (by decide)),
      BitVec.toNat_shiftLeft, show (1#32).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2kLe16 (by decide))]
  let outSlice := slice32 certs ovPos.toNat outK32.toNat
  refine head_wp_trunc rfl (by decide) <| head_wp_shl rfl rfl ?_
  refine wp_loop_inv (ts := [i32])
    (fun st mlM => ∃ (outM tmpM : List (BitVec 32)) (FaccM : List (List Nat)),
      outM.length = 16384 ∧ tmpM.length = 16384 ∧ st.1.toNat ≤ 2 ^ outK32.toNat ∧
      Cnf1Decoded outM nv FaccM ∧ Vxg2StreamInv nv F0 FaccM ∧
      (array (t := i32) cert certs ⋆
        Vxg2WorkSlices work outM offsWs valsWs poolW mrkJ tq1 tmpM ⋆ R) mlM)
    (fun st _ => 2 ^ outK32.toNat - st.1.toNat)
    (fun Jm hJm => head_wp_jump rfl rfl <| hJm (0#32, ()) mlW
      ⟨outWs, tmpWs, Facc, houtL, htmpL, Nat.zero_le _, hdecOut, hinv, hmlW⟩)
    (fun Jm ⟨m, ⟨⟩⟩ mlM hMinv ihM => ?_)
  rcases hMinv with ⟨outM, tmpM, FaccM, houtML, htmpML, hmLe, hdecM, hinvM, hmlM⟩
  dsimp only [Blocks.get]
  refine pc_jnz_ult rfl rfl (fun hmLt => ?_) (fun _ =>
    head_wp_jump rfl rfl <| hJexit outM tmpM FaccM mlM houtML htmpML hdecM hinvM hmlM)
  change m.toNat < ((1#32 : BitVec 32) <<< ((outKBv.setWidth 32).toNat % 32)).toNat at hmLt
  rw [hlim34] at hmLt
  have hm1 : (m + 1#32).toNat = m.toNat + 1 :=
    pc_add1_32 (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hmLt h2kLe16)) (by decide))
  have hmOf : BitVec.ofNat 32 m.toNat = m :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m.isLt])
  have hpopIff : (vxg2Popcnt32 m &&& 1#32) = (rhsBv ^^^ 1#32) ↔
      maskParity outK32.toNat m.toNat = !(rhsBv != 0#32) := by
    simpa only [hmOf] using
      popcnt_and1_eq_rhs_xor1_iff (Nat.le_trans hkLe4 (by decide)) hmLt hrhsLe1
  refine wp_join_group (ts := [])
    (fun _ mlN => ∃ (outN tmpN : List (BitVec 32)) (FaccN : List (List Nat)),
      outN.length = 16384 ∧ tmpN.length = 16384 ∧ Cnf1Decoded outN nv FaccN ∧
      Vxg2StreamInv nv F0 FaccN ∧
      (array (t := i32) cert certs ⋆
        Vxg2WorkSlices work outN offsWs valsWs poolW mrkJ tq1 tmpN ⋆ R) mlN)
    (fun _ () mlN ⟨outN, tmpN, FaccN, houtNL, htmpNL, hdecN, hinvN, hmlN⟩ => by
      dsimp only [Blocks.get]
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ihM (m + 1#32, ()) mlN (hm1 ▸ pc_sub_lt hmLt)
          ⟨outN, tmpN, FaccN, houtNL, htmpNL, hm1 ▸ hmLt, hdecN, hinvN, hmlN⟩)
    fun JmNext hJmNext => ?_
  refine head_wp_call rfl (hPop (m, ()) mlM _ X ?_)
  dsimp only [vxg2Popcnt32Spec]
  refine head_wp_and rfl rfl <| head_wp_xor rfl rfl <|
    pc_jnz_eq rfl rfl (fun hpar => ?_) (fun _ => head_wp_jump rfl rfl <|
      hJmNext () mlM ⟨outM, tmpM, FaccM, houtML, htmpML, hdecM, hinvM, hmlM⟩)
  have hmp : maskParity outK32.toNat m.toNat = !(rhsBv != 0#32) := hpopIff.mp hpar
  have hmaskEnt : ∀ α : Nat → Bool, ClausesSat α F0 →
      ClauseSat α (xorMaskClause (outSlice.map BitVec.toNat) m.toNat) :=
    maskClause_entailed_of_xorRow hrowEnt (by rw [List.length_map, houtSliceL]; exact hmp)
  refine wp_loop_inv (ts := [i64])
    (fun st mlU => ∃ tmpU : List (BitVec 32),
      tmpU.length = 16384 ∧ st.1.toNat ≤ outK32.toNat ∧
      (tmpU.take st.1.toNat).map BitVec.toNat =
        ((List.range st.1.toNat).map fun i =>
          mkLit ((outSlice.map BitVec.toNat)[i]?.getD 0) (!((m.toNat >>> i) % 2 == 1))) ∧
      (array (t := i32) cert certs ⋆
        Vxg2WorkSlices work outM offsWs valsWs poolW mrkJ tq1 tmpU ⋆ R) mlU)
    (fun st _ => outK32.toNat - st.1.toNat)
    (fun Ju hJu => head_wp_jump rfl rfl <|
      hJu (0#64, ()) mlM ⟨tmpM, htmpML, Nat.zero_le _, rfl, hmlM⟩)
    (fun Ju ⟨u, ⟨⟩⟩ mlU hUinv ihU => ?_)
  rcases hUinv with ⟨tmpU, htmpUL, huLe, htkU, hmlU⟩
  dsimp only [Blocks.get]
  refine pc_jnz_ult rfl rfl (fun huLt => ?_) (fun huGe => ?_)
  · change u.toNat < outKBv.toNat at huLt; rw [houtKBvNat] at huLt
    have hldCu : ovPos.toNat + u.toNat < certs.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left huLt _) hovFit
    have hovU : (ovPos + u).toNat = ovPos.toNat + u.toNat :=
      bv64_add_x ovPos u (pc_lt64 (Nat.le_of_lt hldCu) (Nat.lt_trans hcert60 (by decide)))
    have hstTu : u.toNat < tmpU.length :=
      htmpUL.symm ▸ Nat.lt_of_lt_of_le huLt (Nat.le_trans hkLe4 (by decide))
    have hu1 : (u + 1#64).toNat = u.toNat + 1 :=
      pc_add1_64 (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le huLt hkLe4)) (by decide))
    let vu := certs[ovPos.toNat + u.toNat]'hldCu
    let litU := (vu <<< (1 : Nat)) ||| ((m >>> ((u.setWidth 32).toNat % 32)) &&& 1#32)
    refine head_wp_add rfl rfl <| pc_ld_cert hovU hldCu hmlU <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_shl_imm rfl rfl <| head_wp_trunc rfl (by decide) <|
      head_wp_lshr rfl rfl <| head_wp_and rfl rfl <| head_wp_or rfl rfl <|
      pc_st_ws6_at (n := u.toNat) (val := litU) rfl (pc_addr4 rfl) hstTu hmlU fun mU1 hmU1 =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ihU (u + 1#64, ()) mU1 (hu1 ▸ pc_sub_lt huLt)
        ⟨_, by rw [List.length_set, htmpUL], hu1 ▸ huLt, ?_, hmU1⟩
    rw [hu1, take_set_self_snoc tmpU u.toNat _ hstTu, List.map_append, List.map_cons, List.map_nil,
      htkU]
    have huMapLt : u.toNat < (outSlice.map BitVec.toNat).length := by
      rw [List.length_map, houtSliceL]; exact huLt
    rw [xorMaskClause_prefix_snoc (outSlice.map BitVec.toNat) m.toNat u.toNat huMapLt]
    congr 1; congr 1
    have hvuEq : vu = outSlice.getD u.toNat 0#32 := by
      dsimp only [vu]; rw [getElem_eq_getD_u32 certs _ hldCu, ← houtSliceGet u.toNat huLt]
    have hvuLt : (outSlice.getD u.toNat 0#32).toNat < 8192 := by
      rw [houtSliceGet u.toNat huLt]; exact Nat.lt_of_lt_of_le (hovBndJ u.toNat huLt) hnv8192
    rw [List.getElem_map, getElem_eq_getD_u32 outSlice u.toNat (houtSliceL.symm ▸ huLt)]
    dsimp only [litU]; rw [hvuEq]
    exact bv32_mask_bit_lit _ m u hvuLt (Nat.lt_of_lt_of_le huLt (Nat.le_trans hkLe4 (by decide)))
  · change outKBv.toNat ≤ u.toNat at huGe; rw [houtKBvNat] at huGe
    have huEq : u.toNat = outK32.toNat := pc_eq_le_nlt huLe (Nat.not_lt.mpr huGe)
    have htkFull : (tmpU.take outKBv.toNat).map BitVec.toNat =
        xorMaskClause (outSlice.map BitVec.toNat) m.toNat := by
      rw [houtKBvNat, ← huEq, htkU]; unfold xorMaskClause; rw [List.length_map, houtSliceL, huEq]
    have hmaskBnd : ∀ l ∈ xorMaskClause (outSlice.map BitVec.toNat) m.toNat, l < 2 * nv := by
      intro l hl; unfold xorMaskClause at hl
      rcases List.mem_map.mp hl with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi; rw [List.getElem?_eq_getElem hi, Option.getD_some]
      exact pc_mkLit_lt (houtVarsBnd _ (List.getElem_mem hi))
    exact pc_append_call hApp rfl houtML htmpUL (houtKBvNat.symm ▸ Nat.le_trans hkLe4 (by decide))
      hdecM hinvM (htkFull ▸ hmaskBnd) (htkFull ▸ hmaskEnt) hmlU
      fun _ outM' mA houtM'L ⟨FaccM', hdecM', hinvM'⟩ hmA =>
        head_wp_jump rfl rfl <|
          hJmNext () mA ⟨outM', tmpU, FaccM', houtM'L, htmpUL, hdecM', hinvM', hmA⟩

/-! ## 3. `vxg2_step_xor_comb` WP Proof -/

public theorem vxg2_step_xor_comb_wp (Γ : Env)
    (hTog : Γ.Has "vxg2_toggle_sources" vxg2ToggleSourcesSpec)
    (hClear : Γ.Has "vxg2_clear_marks" vxg2ClearMarksSpec)
    (hPop : Γ.Has "vxg2_popcnt32" vxg2Popcnt32Spec)
    (hApp : Γ.Has "vxg2_append_clause" vxg2AppendClauseSpec) :
    ∀ xs m Q X, vxg2StepXorCombSpec xs m Q X →
      Func.wp Γ vxg2_step_xor_comb_body xs m Q X := by
  rintro ⟨cert, cpos, work, nXors, nv, ⟨⟩⟩ mem Q X
    ⟨certs, outWs, offsWs, valsWs, poolWs, mrkWs, tqWs, tmpWs, F0, Facc, R,
      hm, hlens, hnv8192, hcpos5, hcert60, hcertFit, hdecOut, hinv, hvals, hpool, hmrkZ, hQ⟩
  have hpoolL := hlens.2.2.2.1
  have hret0 : Q (0#64, ()) mem :=
    hQ 0#64 outWs valsWs poolWs mrkWs tqWs tmpWs mem hlens (Or.inl rfl) hmrkZ hvals
      ⟨Facc, hdecOut, hinv⟩ (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm
  have hld1 : cpos.toNat + 1 < certs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 5) _) hcpos5
  have hld2 : cpos.toNat + 2 < certs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 5) _) hcpos5
  have hld3 : cpos.toNat + 3 < certs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 5) _) hcpos5
  have hld4 : cpos.toNat + 4 < certs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 4 < 5) _) hcpos5
  have hc1 : (cpos + 1#64).toNat = cpos.toNat + 1 :=
    pc_add1_64 (pc_lt64 (Nat.le_of_lt hld1) (Nat.lt_trans hcert60 (by decide)))
  have hc2 : (cpos + 2#64).toNat = cpos.toNat + 2 :=
    bv64_add_x cpos 2#64 (pc_lt64 (Nat.le_of_lt hld2) (Nat.lt_trans hcert60 (by decide)))
  have hc3 : (cpos + 3#64).toNat = cpos.toNat + 3 :=
    bv64_add_x cpos 3#64 (pc_lt64 (Nat.le_of_lt hld3) (Nat.lt_trans hcert60 (by decide)))
  have hc4 : (cpos + 4#64).toNat = cpos.toNat + 4 :=
    bv64_add_x cpos 4#64 (pc_lt64 (Nat.le_of_lt hld4) (Nat.lt_trans hcert60 (by decide)))
  have hc5 : (cpos + 5#64).toNat = cpos.toNat + 5 :=
    bv64_add_x cpos 5#64 (pc_lt64 hcpos5 (Nat.lt_trans hcert60 (by decide)))
  dsimp only [Func.wp, vxg2_step_xor_comb_body, Prod.fst, Prod.snd]
  refine head_wp_add rfl rfl <| pc_ld_cert hc1 hld1 hm <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| pc_ld_cert hc2 hld2 hm <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| pc_ld_cert hc3 hld3 hm <|
    head_wp_add rfl rfl <| pc_ld_cert hc4 hld4 hm ?_
  let nSrcs32 := certs[cpos.toNat + 1]'hld1
  let outK32 := certs[cpos.toNat + 2]'hld2
  let rhsBv := certs[cpos.toNat + 3]'hld3
  let emitFBv := certs[cpos.toNat + 4]'hld4
  let nSrcsBv := nSrcs32.setWidth 64
  let outKBv := outK32.setWidth 64
  have hnSrcsNat := bv_setWidth64_toNat nSrcs32
  have houtKBvNat := bv_setWidth64_toNat outK32
  have hfitK : cpos.toNat + 5 + nSrcs32.toNat + outK32.toNat ≤ certs.length := by
    dsimp only [nSrcs32, outK32]
    rw [getElem_eq_getD_u32 certs _ hld1, getElem_eq_getD_u32 certs _ hld2]; exact hcertFit
  refine pc_jnz_eq rfl rfl (fun _ => head_wp_ret rfl hret0) fun _ =>
    pc_jnz_ugt rfl rfl (fun _ => head_wp_ret rfl hret0) fun houtK6 =>
    pc_jnz_ugt rfl rfl (fun _ => head_wp_ret rfl hret0) fun hrhsLe1 =>
    pc_jnz_uge rfl rfl (fun _ => head_wp_ret rfl hret0) fun hnxLt => ?_
  change outKBv.toNat ≤ 6 at houtK6; rw [houtKBvNat] at houtK6
  change rhsBv.toNat ≤ 1 at hrhsLe1; change nXors.toNat < 2048 at hnxLt
  refine head_wp_add rfl rfl <| head_wp_call rfl (hTog
    (cert, cpos + 5#64, nSrcsBv, work, nXors, ()) mem _ X
    ⟨certs, outWs, offsWs, valsWs, poolWs, mrkWs, tqWs, tmpWs, nv.toNat, F0, R, hm, hlens,
      hnv8192, by rw [hc5, hnSrcsNat]; exact Nat.le_trans (Nat.le_add_right _ _) hfitK,
      hcert60, hpool, hmrkZ, ?_⟩)
  intro packed mrk1 tq1 m1 hmrk1L htq1L hm1 hpackFail hpackOk
  refine pc_jnz_eq rfl rfl (fun hfailEq => head_wp_ret rfl <|
    hQ 0#64 outWs valsWs poolWs mrk1 tq1 tmpWs m1
      ⟨hlens.1, hlens.2.1, hlens.2.2.1, hlens.2.2.2.1, hmrk1L, htq1L, hlens.2.2.2.2.2.2⟩
      (Or.inl rfl) (hpackFail hfailEq) hvals ⟨Facc, hdecOut, hinv⟩
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm1) fun hokNe => ?_
  obtain ⟨htcntLe, hmrk1_01, htq1Bnd, hcov1, hsum1⟩ := hpackOk hokNe
  obtain ⟨hxorRhsBne, _⟩ := unpack_tcnt_rhs_x packed
  refine head_wp_sext rfl (by decide) <| head_wp_lshr_imm rfl rfl <|
    head_wp_and rfl rfl <| head_wp_trunc rfl (by decide) <|
    pc_ptr_off rfl <| pc_ptr_off rfl <| pc_ptr_off rfl <| pc_ptr_off rfl <| pc_ptr_off rfl <|
    pc_jnz_ne rfl rfl (fun _ => pc_clear_fail hClear hmrk1L htq1L hnv8192 htcntLe htq1Bnd hcov1 hm1
      fun mrk' m' hL hZ hm' => hQ 0#64 outWs valsWs poolWs mrk' tq1 tmpWs m'
        ⟨hlens.1, hlens.2.1, hlens.2.2.1, hlens.2.2.2.1, hL, htq1L, hlens.2.2.2.2.2.2⟩
        (Or.inl rfl) hZ hvals ⟨Facc, hdecOut, hinv⟩
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm') fun hxorEq => ?_
  change (packed &&& 1#64).setWidth 32 = rhsBv at hxorEq
  have hsumRhs : ∀ α : Nat → Bool, ClausesSat α F0 →
      xorMrk32Sum mrk1 α nv.toNat = (rhsBv != 0#32) :=
    fun α hα => by rw [hsum1 α hα, ← hxorRhsBne, hxorEq]
  let tcnt := packed >>> (1 : Nat)
  have hovPosNat : (cpos + 5#64 + nSrcsBv).toNat = cpos.toNat + 5 + nSrcs32.toNat := by
    rw [bv64_add_x _ _ (by
      rw [hc5, hnSrcsNat]
      exact pc_lt64 (Nat.le_trans (Nat.le_add_right _ _) hfitK) (Nat.lt_trans hcert60 (by decide))),
      hc5, hnSrcsNat]
  let ovPos := cpos + 5#64 + nSrcsBv
  have hovFit : ovPos.toNat + outK32.toNat ≤ certs.length := hovPosNat.symm ▸ hfitK
  refine head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
  -- Loop 1: verify & clear output marks `j < out_k`
  refine wp_loop_inv (ts := [i32, i64])
    (fun st mlJ => ∃ mrkJ : List (BitVec 32),
      mrkJ.length = 16384 ∧ st.2.1.toNat ≤ outK32.toNat ∧
      (∀ i < st.2.1.toNat, (certs.getD (ovPos.toNat + i) 0#32).toNat < nv.toNat) ∧
      (∀ v < nv.toNat, mrkJ.getD v 0#32 = 0#32 ∨ mrkJ.getD v 0#32 = 1#32) ∧
      (∀ v < nv.toNat, mrkJ.getD v 0#32 ≠ 0#32 → ∃ q < tcnt.toNat, (tq1.getD q 0#32).toNat = v) ∧
      (∀ α : Nat → Bool, ClausesSat α F0 →
        (xorMrk32Sum mrkJ α nv.toNat !=
          xorEvalVars α ((slice32 certs ovPos.toNat st.2.1.toNat).map BitVec.toNat)) =
          (rhsBv != 0#32)) ∧
      (array (t := i32) cert certs ⋆
        Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkJ tq1 tmpWs ⋆ R) mlJ)
    (fun st _ => outK32.toNat - st.2.1.toNat)
    (fun J1 hJ1 => head_wp_jump rfl rfl <| hJ1 (0#32, 0#64, ()) m1
      ⟨mrk1, hmrk1L, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), hmrk1_01, hcov1,
        fun α hα => by
          simp only [slice32, show (0#64).toNat = 0 from rfl, List.take_zero, List.map_nil,
            xorEvalVars, List.foldl_nil, Bool.bne_false]; exact hsumRhs α hα, hm1⟩)
    (fun J1 ⟨prevOv, j, ⟨⟩⟩ mlJ hJinv ih1 => ?_)
  rcases hJinv with ⟨mrkJ, hmrkJL, hjLe, hovBndJ, hmrkJ01, hcovJ, hsumJ, hmlJ⟩
  dsimp only [Blocks.get]
  refine pc_jnz_ult rfl rfl (fun hjLt => ?_) (fun hjGe => ?_)
  · change j.toNat < outKBv.toNat at hjLt; rw [houtKBvNat] at hjLt
    have hldOv : ovPos.toNat + j.toNat < certs.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt _) hovFit
    have hovJ : (ovPos + j).toNat = ovPos.toNat + j.toNat :=
      bv64_add_x ovPos j (pc_lt64 (Nat.le_of_lt hldOv) (Nat.lt_trans hcert60 (by decide)))
    have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
      pc_add1_64 (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hjLt houtK6)) (by decide))
    let ov32 := certs[ovPos.toNat + j.toNat]'hldOv
    have hov32Eq : ov32 = certs.getD (ovPos.toNat + j.toNat) 0#32 :=
      getElem_eq_getD_u32 certs _ hldOv
    refine head_wp_add rfl rfl <| pc_ld_cert hovJ hldOv hmlJ ?_
    refine wp_unroll_group fun Jfail hJfail => ?_
    have hF : Jfail () mlJ := hJfail () mlJ (by
      exact pc_clear_fail hClear hmrkJL htq1L hnv8192 htcntLe htq1Bnd hcovJ hmlJ
        fun mrk' m' hL hZ hm' => hQ 0#64 outWs valsWs poolWs mrk' tq1 tmpWs m'
          ⟨hlens.1, hlens.2.1, hlens.2.2.1, hlens.2.2.2.1, hL, htq1L, hlens.2.2.2.2.2.2⟩
          (Or.inl rfl) hZ hvals ⟨Facc, hdecOut, hinv⟩
          (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm')
    refine head_wp_zext rfl (by decide) <|
      pc_jnz_uge rfl rfl (fun _ => head_wp_jump rfl rfl hF) fun hovLtNv => ?_
    change (ov32.setWidth 64).toNat < nv.toNat at hovLtNv; rw [bv_setWidth64_toNat] at hovLtNv
    have hovLtMrk : ov32.toNat < mrkJ.length :=
      hmrkJL.symm ▸ Nat.lt_of_lt_of_le hovLtNv (Nat.le_trans hnv8192 (by decide))
    refine wp_unroll_group fun J1ok hJ1ok => ?_
    have hOk : J1ok () mlJ := hJ1ok () mlJ (by
      dsimp only [Blocks.get]
      refine head_wp_zext rfl (by decide) <| pc_ld_ws4 (bv_setWidth64_toNat ov32) hovLtMrk hmlJ <|
        pc_jnz_ne rfl rfl (fun _ => head_wp_jump rfl rfl hF) fun hmrkEq1 => ?_
      change mrkJ[ov32.toNat]'hovLtMrk = 1#32 at hmrkEq1
      have hmrkOv1 : mrkJ.getD ov32.toNat 0#32 = 1#32 :=
        (getElem_eq_getD_u32 mrkJ ov32.toNat hovLtMrk).symm.trans hmrkEq1
      refine head_wp_zext rfl (by decide) <|
        pc_st_ws4 (val := 0#32) rfl (bv_setWidth64_toNat ov32) hovLtMrk hmlJ fun mJ1 hmJ1 =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
      obtain ⟨h1, h2, h3, h4⟩ := comb_j_inv_step hmrkJL hnv8192 hovLtMrk hldOv hov32Eq hovLtNv
        hmrkOv1 hj1 hovBndJ hmrkJ01 hcovJ hsumJ
      exact ih1 (ov32, j + 1#64, ()) mJ1 (hj1 ▸ pc_sub_lt hjLt)
        ⟨_, by rw [List.length_set, hmrkJL], hj1 ▸ hjLt, h1, h2, h3, h4, hmJ1⟩)
    exact pc_jnz_ugt rfl rfl (fun _ =>
      pc_jnz_ule rfl rfl (fun _ => head_wp_jump rfl rfl hF) (fun _ => head_wp_jump rfl rfl hOk))
      (fun _ => head_wp_jump rfl rfl hOk)
  · change outKBv.toNat ≤ j.toNat at hjGe; rw [houtKBvNat] at hjGe
    have hjEq : j.toNat = outK32.toNat := pc_eq_le_nlt hjLe (Nat.not_lt.mpr hjGe)
    rw [hjEq] at hovBndJ hsumJ
    -- Loop 2: verify all touched marks are 0
    refine wp_loop_inv (ts := [i64])
      (fun st mlQ => mlJ = mlQ ∧ st.1.toNat ≤ tcnt.toNat ∧
        ∀ q' < st.1.toNat, mrkJ.getD (tq1.getD q' 0#32).toNat 0#32 = 0#32)
      (fun st _ => tcnt.toNat - st.1.toNat)
      (fun J2 hJ2 => head_wp_jump rfl rfl <| hJ2 (0#64, ()) mlJ
        ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
      (fun J2 ⟨q, ⟨⟩⟩ mlQ hQinv ih2 => ?_)
    rcases hQinv with ⟨rfl, hqLe, hqChk⟩
    dsimp only [Blocks.get]
    refine pc_jnz_ult rfl rfl (fun hqLt => ?_) (fun hqGe => ?_)
    · have hldTq : q.toNat < tq1.length := htq1L.symm ▸ Nat.lt_of_lt_of_le hqLt htcntLe
      have htqQvLt : (tq1[q.toNat]'hldTq).toNat < mrkJ.length := by
        rw [getElem_eq_getD_u32 tq1 q.toNat hldTq, hmrkJL]
        exact Nat.lt_of_lt_of_le (htq1Bnd q.toNat hqLt) (Nat.le_trans hnv8192 (by decide))
      have hq1 : (q + 1#64).toNat = q.toNat + 1 :=
        pc_add1_64 (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hqLt htcntLe)) (by decide))
      refine pc_ld_ws5 rfl hldTq hmlJ <| head_wp_zext rfl (by decide) <|
        pc_ld_ws4 (bv_setWidth64_toNat _) htqQvLt hmlJ <|
        pc_jnz_ne rfl rfl (fun _ => pc_clear_fail hClear hmrkJL htq1L hnv8192 htcntLe htq1Bnd
          hcovJ hmlJ fun mrk' m' hL hZ hm' => hQ 0#64 outWs valsWs poolWs mrk' tq1 tmpWs m'
            ⟨hlens.1, hlens.2.1, hlens.2.2.1, hlens.2.2.2.1, hL, htq1L, hlens.2.2.2.2.2.2⟩
            (Or.inl rfl) hZ hvals ⟨Facc, hdecOut, hinv⟩
            (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm') fun hmrkQ0 => ?_
      change mrkJ[(tq1[q.toNat]'hldTq).toNat]'htqQvLt = 0#32 at hmrkQ0
      simp only [getElem_eq_getD_u32] at hmrkQ0
      refine head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ih2 (q + 1#64, ()) mlJ (hq1 ▸ pc_sub_lt hqLt) ⟨rfl, hq1 ▸ hqLt, fun q' hq' => ?_⟩
      rw [hq1] at hq'
      by_cases hqq : q' = q.toNat
      · subst hqq; exact hmrkQ0
      · exact hqChk q' (pc_lt_succ_ne hq' hqq)
    · have hqEq : q.toNat = tcnt.toNat := pc_eq_le_nlt hqLe (Nat.not_lt.mpr hqGe)
      have hmrkZero : ∀ v < nv.toNat, mrkJ.getD v 0#32 = 0#32 :=
        mrk_all_zero_of_tq_checked hcovJ (hqEq ▸ hqChk)
      obtain ⟨houtSliceL, houtSliceGet, houtVarsBnd, hrowEnt⟩ :=
        comb_outSlice_props hovFit hovBndJ hmrkZero hsumJ
      have hrbaseNat : (nXors * 8#64).toNat = 8 * nXors.toNat :=
        bv64_mul8_x nXors (Nat.lt_trans (pc_mul8_lt hnxLt (by decide : 0 < 8)) (by decide))
      have hst0 : 8 * nXors.toNat < poolWs.length :=
        hpoolL.symm ▸ pc_mul8_lt hnxLt (by decide : 0 < 8)
      have hst1 : 8 * nXors.toNat + 1 < poolWs.length :=
        hpoolL.symm ▸ pc_mul8_lt hnxLt (by decide : 1 < 8)
      have hr0 : (nXors * 8#64 + 0#64).toNat = 8 * nXors.toNat := by rw [BitVec.add_zero, hrbaseNat]
      have hr1 : (nXors * 8#64 + 1#64).toNat = 8 * nXors.toNat + 1 :=
        (pc_add1_64 (by rw [hrbaseNat]; exact Nat.lt_trans hst1 (hpoolL ▸ by decide))).trans
          (congrArg (· + 1) hrbaseNat)
      have htruncK : outKBv.setWidth 32 = outK32 := BitVec.eq_of_toNat_eq <| by
        rw [BitVec.toNat_setWidth, houtKBvNat, Nat.mod_eq_of_lt outK32.isLt]
      refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
        pc_st_ws3_at (val := outK32) (by exact htruncK) (pc_addr4 hr0) hst0 hmlJ fun mP0 hmP0 =>
        head_wp_add rfl rfl <|
        pc_st_ws3 (val := rhsBv) rfl hr1 (by rw [List.length_set]; exact hst1) hmP0
          fun mP1 hmP1 => ?_
      obtain ⟨hpool1L, hpool1Pre, hpool1_0, hpool1_1⟩ :=
        comb_pool_init (outK32 := outK32) (rhsBv := rhsBv) hpoolL hnxLt
      -- Loop 3: store row variables `w < 6` into `xor_pool`
      refine wp_loop_inv (ts := [i64])
        (fun st mlW => ∃ poolW : List (BitVec 32),
          poolW.length = 16384 ∧ st.1.toNat ≤ 6 ∧
          (∀ i < 8 * nXors.toNat, poolW.getD i 0#32 = poolWs.getD i 0#32) ∧
          poolW.getD (8 * nXors.toNat) 0#32 = outK32 ∧
          poolW.getD (8 * nXors.toNat + 1) 0#32 = rhsBv ∧
          (∀ t < min st.1.toNat outK32.toNat,
            poolW.getD (8 * nXors.toNat + 2 + t) 0#32 = certs.getD (ovPos.toNat + t) 0#32) ∧
          (array (t := i32) cert certs ⋆
            Vxg2WorkSlices work outWs offsWs valsWs poolW mrkJ tq1 tmpWs ⋆ R) mlW)
        (fun st _ => 6 - st.1.toNat)
        (fun J3 hJ3 => head_wp_jump rfl rfl <| hJ3 (0#64, ()) mP1
          ⟨_, hpool1L, Nat.zero_le _, hpool1Pre, hpool1_0, hpool1_1,
            fun _ h => absurd h (Nat.not_lt_of_le (Nat.zero_le _)), hmP1⟩)
        (fun J3 ⟨w, ⟨⟩⟩ mlW hW ih3 => ?_)
      rcases hW with ⟨poolW, hpoolWL, hwLe, hpreW, h0W, h1W, hvsW, hmlW⟩
      dsimp only [Blocks.get]
      refine pc_jnz_ult rfl rfl (fun hwLt => ?_) (fun hwGe => ?_)
      · change w.toNat < 6 at hwLt
        have hstW : 8 * nXors.toNat + 2 + w.toNat < poolW.length := by
          rw [hpoolWL, Nat.add_assoc]; exact pc_mul8_lt hnxLt (Nat.add_lt_add_left hwLt 2)
        have hr2 : (nXors * 8#64 + 2#64).toNat = 8 * nXors.toNat + 2 := by
          rw [bv64_add_x _ _ (by
            rw [hrbaseNat]; exact Nat.lt_trans (pc_mul8_lt hnxLt (by decide : 2 < 8)) (by decide)),
            hrbaseNat]; rfl
        have hr2w : (nXors * 8#64 + 2#64 + w).toNat = 8 * nXors.toNat + 2 + w.toNat := by
          rw [bv64_add_x _ _ (by rw [hr2]; exact Nat.lt_trans hstW (hpoolWL ▸ by decide)), hr2]
        have hw1 : (w + 1#64).toNat = w.toNat + 1 :=
          pc_add1_64 (Nat.lt_trans (Nat.succ_lt_succ hwLt) (by decide))
        refine head_wp_add rfl rfl <| head_wp_add rfl rfl <|
          head_wp_mul rfl rfl <| head_wp_add rfl rfl ?_
        refine wp_join_group (ts := [i32])
          (fun v ml' => mlW = ml' ∧
            (w.toNat < outK32.toNat → v.1 = certs.getD (ovPos.toNat + w.toNat) 0#32))
          (fun _ ⟨valW, ⟨⟩⟩ ml' ⟨hml', hval⟩ => by
            subst hml'; dsimp only [Blocks.get]
            refine pc_st_ws3_at (val := valW) rfl (pc_addr4 hr2w) hstW hmlW fun mPw hmPw =>
              head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
            obtain ⟨hp1, hp2, hp3, hp4⟩ := comb_pool_w_step hpoolWL hnxLt hwLt hpreW h0W h1W
              hvsW hval
            exact ih3 (w + 1#64, ()) mPw (hw1 ▸ pc_sub_lt hwLt)
              ⟨_, by rw [List.length_set, hpoolWL], hw1 ▸ hwLt, hp1, hp2, hp3, hw1 ▸ hp4, hmPw⟩)
          fun Jv hJv => ?_
        refine pc_jnz_ult rfl rfl (fun hwk => ?_) (fun hwk => ?_)
        · change w.toNat < outKBv.toNat at hwk; rw [houtKBvNat] at hwk
          have hldCw : ovPos.toNat + w.toNat < certs.length :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hwk _) hovFit
          have hovW : (ovPos + w).toNat = ovPos.toNat + w.toNat :=
            bv64_add_x ovPos w (pc_lt64 (Nat.le_of_lt hldCw) (Nat.lt_trans hcert60 (by decide)))
          refine head_wp_add rfl rfl <| pc_ld_cert hovW hldCw hmlW <|
            head_wp_jump rfl rfl <| hJv (certs[ovPos.toNat + w.toNat]'hldCw, ()) mlW
              ⟨rfl, fun _ => getElem_eq_getD_u32 certs _ hldCw⟩
        · change outKBv.toNat ≤ w.toNat at hwk; rw [houtKBvNat] at hwk
          exact head_wp_jump rfl rfl <|
            hJv (0#32, ()) mlW ⟨rfl, fun h => absurd h (Nat.not_lt.mpr hwk)⟩
      · -- Post-loop 3: empty-clause conflict check + derived-clause emission
        have hwEq6 : w.toNat = 6 := pc_eq_le_nlt hwLe (Nat.not_lt.mpr hwGe)
        have hpoolOk1 : PoolRowsOk F0 nv.toNat (nXors.toNat + 1) poolW :=
          poolRowsOk_snoc hpool hnxLt houtK6 hrhsLe1 houtSliceL hpoolL hpoolWL
            hpreW (by
              rw [h0W]; exact BitVec.eq_of_toNat_eq
                (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt outK32.isLt]))
            h1W (fun t ht => by
              rw [hvsW t (Nat.lt_min.mpr ⟨hwEq6 ▸ Nat.lt_of_lt_of_le ht houtK6, ht⟩),
                houtSliceGet t ht])
            houtVarsBnd hrowEnt
        have hret1Cur : Q (1#64, ()) mlW :=
          hQ 1#64 outWs valsWs poolW mrkJ tq1 tmpWs mlW
            ⟨hlens.1, hlens.2.1, hlens.2.2.1, hpoolWL, hmrkJL, htq1L, hlens.2.2.2.2.2.2⟩
            (Or.inr (Or.inl rfl)) hmrkZero hvals ⟨Facc, hdecOut, hinv⟩
            (fun _ => hpoolOk1) (fun h => absurd h (by decide)) hmlW
        refine wp_join_group (ts := []) (fun _ m' => mlW = m') (fun _ () m' hmEq0 => ?_)
          fun J0 hJ0 => pc_jnz_eq rfl rfl (fun hk0Eq =>
            pc_jnz_eq rfl rfl (fun hr1 => head_wp_ret rfl <| by
              change outKBv = 0#64 at hk0Eq; change rhsBv = 1#32 at hr1
              have hk0 : outK32.toNat = 0 := houtKBvNat ▸ congrArg BitVec.toNat hk0Eq
              have hnil : (slice32 certs ovPos.toNat outK32.toNat).map BitVec.toNat = [] :=
                List.eq_nil_of_length_eq_zero (by rw [List.length_map, houtSliceL, hk0])
              exact hQ 2#64 outWs valsWs poolW mrkJ tq1 tmpWs mlW
                ⟨hlens.1, hlens.2.1, hlens.2.2.1, hpoolWL, hmrkJL, htq1L, hlens.2.2.2.2.2.2⟩
                (Or.inr (Or.inr rfl)) hmrkZero hvals ⟨Facc, hdecOut, hinv⟩
                (fun h => absurd h (by decide))
                (fun _ => by rw [hnil, hr1] at hrowEnt; exact unsat_of_xorRow_nil hrowEnt) hmlW)
              (fun _ => head_wp_jump rfl rfl (hJ0 () mlW rfl)))
            (fun _ => head_wp_jump rfl rfl (hJ0 () mlW rfl))
        subst hmEq0
        refine wp_join_group (ts := []) (fun _ m' => Q (1#64, ()) m')
          (fun _ () m' hq => head_wp_ret rfl hq) fun Jret hJret => ?_
        refine pc_jnz_ne rfl rfl (fun _ => ?_)
          (fun _ => head_wp_jump rfl rfl (hJret () mlW hret1Cur))
        refine pc_jnz_ugt rfl rfl (fun _ => ?_)
          (fun _ => head_wp_jump rfl rfl (hJret () mlW hret1Cur))
        refine wp_join_group (ts := []) (fun _ m' => Q (1#64, ()) m')
          (fun _ () m' hq => head_wp_jump rfl rfl (hJret () m' hq)) fun J1e hJ1e => ?_
        refine pc_jnz_eq rfl rfl (fun heq1 => ?_) fun _ => ?_
        · -- `out_k == 1`: emit unit clause & update `vals`
          change outKBv = 1#64 at heq1
          have hk1 : outK32.toNat = 1 := houtKBvNat ▸ congrArg BitVec.toNat heq1
          obtain ⟨hv0In, hulitLt, hulitNegLt, huEnt⟩ := comb_k1_pure hnv8192 hrhsLe1 hk1 hovFit
            hovBndJ houtSliceL houtSliceGet hrowEnt
          let ulitBv := ((certs[ovPos.toNat]'hv0In) <<< (1 : Nat)) ||| (rhsBv ^^^ 1#32)
          have hldNeg : (ulitBv ^^^ 1#32).toNat < valsWs.length :=
            hlens.2.2.1.symm ▸ Nat.lt_of_lt_of_le hulitNegLt (Nat.mul_le_mul_left 2 hnv8192)
          have hstUl : ulitBv.toNat < valsWs.length :=
            hlens.2.2.1.symm ▸ Nat.lt_of_lt_of_le hulitLt (Nat.mul_le_mul_left 2 hnv8192)
          have hstT0 : 0 < tmpWs.length := hlens.2.2.2.2.2.2.symm ▸ by decide
          refine pc_ld_cert rfl hv0In hmlW <| head_wp_shl_imm rfl rfl <| head_wp_xor rfl rfl <|
            head_wp_or rfl rfl <| head_wp_xor rfl rfl <| head_wp_zext rfl (by decide) <|
            pc_ld_ws2 (bv_setWidth64_toNat (ulitBv ^^^ 1#32)) hldNeg hmlW <|
            pc_jnz_ne rfl rfl (fun hnegNz => head_wp_ret rfl <| by
              rw [getElem_eq_getD_u32 valsWs _ hldNeg, bv32_xor1_toNat] at hnegNz
              exact hQ 2#64 outWs valsWs poolW mrkJ tq1 tmpWs mlW
                ⟨hlens.1, hlens.2.1, hlens.2.2.1, hpoolWL, hmrkJL, htq1L, hlens.2.2.2.2.2.2⟩
                (Or.inr (Or.inr rfl)) hmrkZero hvals ⟨Facc, hdecOut, hinv⟩
                (fun h => absurd h (by decide))
                (fun _ => unsat_of_conflicting_vals hvals hulitLt huEnt hnegNz) hmlW)
              fun _ => head_wp_zext rfl (by decide) <|
                pc_st_ws2 (val := 1#32) rfl (bv_setWidth64_toNat ulitBv) hstUl hmlW fun mU1 hmU1 =>
                pc_st_ws6 (val := ulitBv) (n := 0) rfl rfl hstT0 hmU1 fun mU2 hmU2 => ?_
          have htmp1Tk : ((tmpWs.set 0 ulitBv).take 1).map BitVec.toNat = [ulitBv.toNat] := by
            cases htw : tmpWs with
            | nil => rw [htw] at hstT0; nomatch hstT0
            | cons _ _ => rfl
          exact pc_append_call hApp (cn := 1#64) rfl hlens.1
            (by rw [List.length_set, hlens.2.2.2.2.2.2]) (by decide) hdecOut hinv
            (by rw [show (1#64).toNat = 1 from rfl, htmp1Tk]
                intro l hl; rcases List.mem_singleton.mp hl with rfl; exact hulitLt)
            (by intro α hα; rw [show (1#64).toNat = 1 from rfl, htmp1Tk]
                exact ⟨ulitBv.toNat, List.mem_singleton_self _, huEnt α hα⟩)
            hmU2 fun _ out1 mE hout1L hinvE hmE => head_wp_jump rfl rfl <| hJ1e () mE <|
              hQ 1#64 out1 (valsWs.set ulitBv.toNat 1#32) poolW mrkJ tq1 (tmpWs.set 0 ulitBv) mE
                ⟨hout1L, hlens.2.1, by rw [List.length_set, hlens.2.2.1], hpoolWL, hmrkJL, htq1L,
                  by rw [List.length_set, hlens.2.2.2.2.2.2]⟩
                (Or.inr (Or.inl rfl)) hmrkZero (valsSound_set hvals huEnt)
                hinvE (fun _ => hpoolOk1) (fun h => absurd h (by decide)) hmE
        · refine wp_join_group (ts := []) (fun _ m' => Q (1#64, ()) m')
            (fun _ () m' hq => head_wp_jump rfl rfl (hJ1e () m' hq)) fun J2e hJ2e => ?_
          refine pc_jnz_eq rfl rfl (fun heq2 => ?_) fun _ => ?_
          · -- `out_k == 2`: emit 2 binary clauses
            change outKBv = 2#64 at heq2
            have hk2 : outK32.toNat = 2 := houtKBvNat ▸ congrArg BitVec.toNat heq2
            obtain ⟨hv0In, hv1In, hBnd1, hEnt1, hBnd2, hEnt2⟩ := comb_k2_pure hnv8192 hrhsLe1 hk2
              hovFit hovBndJ houtSliceL houtSliceGet hrowEnt hlens.2.2.2.2.2.2
            have hov1 : (ovPos + 1#64).toNat = ovPos.toNat + 1 :=
              pc_add1_64 (pc_lt64 (Nat.le_of_lt hv1In) (Nat.lt_trans hcert60 (by decide)))
            let v0 := certs[ovPos.toNat]'hv0In; let v1 := certs[ovPos.toNat + 1]'hv1In
            have ht0L : 0 < tmpWs.length := hlens.2.2.2.2.2.2.symm ▸ by decide
            have ht1L : 1 < (tmpWs.set 0 ((v0 <<< (1 : Nat)) ||| rhsBv)).length := by
              rw [List.length_set, hlens.2.2.2.2.2.2]; decide
            refine pc_ld_cert rfl hv0In hmlW <| head_wp_add rfl rfl <| pc_ld_cert hov1 hv1In hmlW <|
              head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_shl_imm rfl rfl <|
              head_wp_or rfl rfl <|
              pc_st_ws6_at (val := (v0 <<< (1 : Nat)) ||| rhsBv) rfl (pc_addr4 (n := 0) rfl) ht0L
                hmlW fun mA hmA =>
              head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_shl_imm rfl rfl <|
              head_wp_or rfl rfl <|
              pc_st_ws6_at (val := (v1 <<< (1 : Nat)) ||| 1#32) rfl (pc_addr4 (n := 1) rfl) ht1L
                hmA fun mB hmB => ?_
            let tmpB := (tmpWs.set 0 ((v0 <<< (1 : Nat)) ||| rhsBv)).set 1
              ((v1 <<< (1 : Nat)) ||| 1#32)
            have htmpBL : tmpB.length = 16384 := by
              simp only [tmpB, List.length_set, hlens.2.2.2.2.2.2]
            refine pc_append_call hApp (cn := 2#64) rfl hlens.1 htmpBL (by decide) hdecOut hinv
              hBnd1 hEnt1 hmB fun _ out1 mB1 hout1L ⟨Facc1, hdec1, hinv1⟩ hmB1 => ?_
            have ht0B : 0 < tmpB.length := htmpBL.symm ▸ by decide
            have ht1B : 1 < (tmpB.set 0 ((v0 <<< (1 : Nat)) ||| (rhsBv ^^^ 1#32))).length := by
              rw [List.length_set, htmpBL]; decide
            refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_shl_imm rfl rfl <|
              head_wp_xor rfl rfl <| head_wp_or rfl rfl <|
              pc_st_ws6_at (val := (v0 <<< (1 : Nat)) ||| (rhsBv ^^^ 1#32)) rfl
                (pc_addr4 (n := 0) rfl) ht0B hmB1 fun mC hmC =>
              head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_shl_imm rfl rfl <|
              pc_st_ws6_at (val := v1 <<< (1 : Nat)) rfl (pc_addr4 (n := 1) rfl) ht1B
                hmC fun mD hmD => ?_
            let tmpD := (tmpB.set 0 ((v0 <<< (1 : Nat)) ||| (rhsBv ^^^ 1#32))).set 1
              (v1 <<< (1 : Nat))
            have htmpDL : tmpD.length = 16384 := by simp only [tmpD, List.length_set, htmpBL]
            exact pc_append_call hApp (cn := 2#64) rfl hout1L htmpDL (by decide) hdec1 hinv1 hBnd2
              hEnt2 hmD fun _ out2 mB2 hout2L hinv2 hmB2 => head_wp_jump rfl rfl <| hJ2e () mB2 <|
                hQ 1#64 out2 valsWs poolW mrkJ tq1 tmpD mB2
                  ⟨hout2L, hlens.2.1, hlens.2.2.1, hpoolWL, hmrkJL, htq1L, htmpDL⟩
                  (Or.inr (Or.inl rfl)) hmrkZero hvals hinv2 (fun _ => hpoolOk1)
                  (fun h => absurd h (by decide)) hmB2
          · refine wp_join_group (ts := []) (fun _ m' => Q (1#64, ()) m')
              (fun _ () m' hq => head_wp_jump rfl rfl (hJ2e () m' hq)) fun J3e hJ3e => ?_
            refine wp_join_group (ts := []) (fun _ m' => mlW = m' ∧ outK32.toNat ≤ 4)
              (fun _ () m' ⟨hm34, hkLe4⟩ => by
                subst hm34; dsimp only [Blocks.get]
                exact vxg2_comb_k34_wp hPop hApp hnv8192 hkLe4 hrhsLe1 hcert60 hovFit hovBndJ
                  houtSliceL houtSliceGet houtVarsBnd hrowEnt hlens.1 hlens.2.2.2.2.2.2 hdecOut hinv
                  hmlW fun outM tmpM FaccM m' houtML htmpML hdecM hinvM hmM => hJ3e () m' <|
                    hQ 1#64 outM valsWs poolW mrkJ tq1 tmpM m'
                      ⟨houtML, hlens.2.1, hlens.2.2.1, hpoolWL, hmrkJL, htq1L, htmpML⟩
                      (Or.inr (Or.inl rfl)) hmrkZero hvals ⟨FaccM, hdecM, hinvM⟩
                      (fun _ => hpoolOk1) (fun h => absurd h (by decide)) hmM)
              fun J34 hJ34 => pc_jnz_eq rfl rfl
                (fun heq3 => head_wp_jump rfl rfl <| hJ34 () mlW
                  ⟨rfl, by
                    change outKBv = 3#64 at heq3
                    have h3 : outK32.toNat = 3 := houtKBvNat ▸ congrArg BitVec.toNat heq3
                    rw [h3]; decide⟩)
                fun _ => pc_jnz_eq rfl rfl
                  (fun heq4 => head_wp_jump rfl rfl <| hJ34 () mlW
                    ⟨rfl, by
                      change outKBv = 4#64 at heq4
                      have h4 : outK32.toNat = 4 := houtKBvNat ▸ congrArg BitVec.toNat heq4
                      rw [h4]; decide⟩)
                  fun _ => head_wp_jump rfl rfl (hJ3e () mlW hret1Cur)

end LeanQbe.T.Examples.Vibesat.Xor
