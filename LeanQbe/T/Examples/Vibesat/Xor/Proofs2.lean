/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Xor.ProofsBase
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules

/-!
# `Vibesat.Xor.Proofs2`: WP Proofs for `vxg2_toggle_sources` & `vxg2_step_base_xor`

Direct `FC.Head` WP proofs (`<= std3`) for the sparse `mrk`-toggle accumulator
`vxg2_toggle_sources` and subsumption-tolerant (`k <= 6`) XOR extractor `vxg2_step_base_xor`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Xor

open Std Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Vibesat.Common
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Vibesat.Ref

/-! ## 0. Pure Bounds, Address, Spatial Focus & `FC.Head` Micro-Kit -/

private theorem p2_lt64 {a b : Nat} (ha : a ≤ b) (hb : b < 2 ^ 64) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt ha hb
private theorem p2_add1_64 {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := bv64_add_x a 1#64 h
private theorem p2_add1_32 {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem p2_mul8_le {n k : Nat} (hn : n < 2048) (hk : k ≤ 8) : 8 * n + k ≤ 16384 :=
  Nat.le_trans (Nat.add_le_add_left hk _) (Nat.mul_add_one 8 n ▸ Nat.mul_le_mul_left 8 hn)
private theorem p2_mul8_lt {n k : Nat} (hn : n < 2048) (hk : k < 8) : 8 * n + k < 16384 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.mul_add_one 8 n ▸ Nat.mul_le_mul_left 8 hn)
private theorem p2_lt_succ_ne {a b : Nat} (h : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne
private theorem p2_eq_le_nlt {a b : Nat} (hle : a ≤ b) (hnl : ¬ a < b) : a = b :=
  Nat.le_antisymm hle (Nat.le_of_not_lt hnl)
private theorem p2_sub_lt {n i : Nat} (hlt : i < n) : n - (i + 1) < n - i :=
  Nat.sub_lt_sub_left hlt (Nat.lt_succ_self i)

private theorem p2_mkLit_lt {v nv : Nat} {pol : Bool} (hv : v < nv) : mkLit v pol < 2 * nv := by
  unfold mkLit; cases pol
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _)
      (Nat.mul_add_one 2 v ▸ Nat.mul_le_mul_left 2 hv)
  · exact Nat.mul_lt_mul_of_pos_left hv (by decide)

private theorem p2_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]

private theorem p2_vptr_eq (cert cpos : BitVec 64) :
    cert + cpos * 4#64 + 12#64 = cert + BitVec.ofNat 64 (4 * (cpos.toNat + 3)) := by
  rw [BitVec.add_assoc]; congr 1
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.mul_add, BitVec.mul_comm 4#64]; rfl

private theorem p2_vptr_addr4 (cert cpos t : BitVec 64) :
    (cert + cpos * 4#64 + 12#64) + t * 4#64 =
      cert + BitVec.ofNat 64 (i32.bytes * (cpos.toNat + 3 + t.toNat)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
  change cpos * 4#64 + (12#64 + t * 4#64) = BitVec.ofNat 64 (4 * (cpos.toNat + 3 + t.toNat))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.mul_add, BitVec.mul_add,
    BitVec.mul_comm 4#64 cpos, BitVec.mul_comm 4#64 t, BitVec.add_assoc]; rfl

private theorem sep_pull_r {A B C : Mem 64 → Prop} : (A ⋆ B) ⋆ C = B ⋆ (A ⋆ C) := by
  rw [sep_comm A B, sep_assoc]

private theorem sep_cert_front {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) :
    (B ⋆ (A ⋆ C ⋆ D)) m :=
  congrArg (B ⋆ ·) (sep_assoc A C D).symm ▸ sep_pull_r (A := A) (B := B) ▸
    sep_assoc (A ⋆ B) C D ▸ h

private theorem sep_cnf_front {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) :
    (A ⋆ (B ⋆ C ⋆ D)) m :=
  congrArg (A ⋆ ·) (sep_assoc B C D).symm ▸ sep_assoc A B _ ▸ sep_assoc (A ⋆ B) C D ▸ h

private theorem sep_sub_arrange {V W C T U R : Mem 64 → Prop} {m : Mem 64}
    (h : (V ⋆ (W ⋆ ((C ⋆ (T ⋆ U)) ⋆ R))) m) : (C ⋆ V ⋆ U ⋆ (T ⋆ (R ⋆ W))) m := by
  rw [sep_comm W, sep_assoc (C ⋆ (T ⋆ U)), sep_assoc C (T ⋆ U), sep_pull_r (A := T) (B := U),
    ← sep_assoc V C, sep_comm V C, ← sep_assoc (C ⋆ V) U] at h; exact h

section WsKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
variable {w : BitVec 64} {s0 s1 s2 s3 s4 s5 s6 : List (BitVec 32)} {P R T : Mem 64 → Prop}

private theorem ws_pull0 :
    Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ T =
      array (t := i32) w s0 ⋆ (array (t := i32) (w + 65536#64) s1 ⋆
        (array (t := i32) (w + 131072#64) s2 ⋆ (array (t := i32) (w + 196608#64) s3 ⋆
          (array (t := i32) (w + 262144#64) s4 ⋆ (array (t := i32) (w + 327680#64) s5 ⋆
            (array (t := i32) (w + 393216#64) s6 ⋆ T)))))) := by
  dsimp only [Vxg2WorkSlices, WasmCnfWorkSlices]; simp only [sep_assoc]

private theorem ws_pull1 :
    Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ T =
      array (t := i32) (w + 65536#64) s1 ⋆ (array (t := i32) w s0 ⋆
        (array (t := i32) (w + 131072#64) s2 ⋆ (array (t := i32) (w + 196608#64) s3 ⋆
          (array (t := i32) (w + 262144#64) s4 ⋆ (array (t := i32) (w + 327680#64) s5 ⋆
            (array (t := i32) (w + 393216#64) s6 ⋆ T)))))) := by
  rw [ws_pull0, ← sep_assoc, sep_comm (array (t := i32) w s0), sep_assoc]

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

private theorem p2_ptr_off {base c off : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hc : c * 4#64 = off) (hk : wp Γ Q X (k (base + off, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm c, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl (hc ▸ hk)

private theorem p2_ld {base : BitVec 64} {idx : Arg Val i64} {xs : List (BitVec 32)} {n : Nat}
    {k : Val i32 → Expr Val Cont rs} (hn : idx.val.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (p2_addr4 hn) hlt hm hk

private theorem p2_ld_addr {base addr : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {k : Val i32 → Expr Val Cont rs} (ha : addr = base + BitVec.ofNat 64 (i32.bytes * n))
    (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[n]'hlt)) m) : wp Γ Q X (.load i32 (.var addr) k) m :=
  wp_load_array (t := i32) (by decide) ha hlt hm hk

private theorem p2_st_at {base addr : BitVec 64} {v : Arg Val i32} {val : BitVec 32}
    {xs : List (BitVec 32)} {n : Nat} {k : Expr Val Cont rs} (hv : v.val = val)
    (ha : addr = base + BitVec.ofNat 64 (i32.bytes * n)) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var addr) k) m :=
  wp_store_array (t := i32) (by decide) ha hlt hm fun m' hm' => hk m' (hv ▸ hm')

private theorem p2_st {base : BitVec 64} {idx : Arg Val i64} {v : Arg Val i32} {val : BitVec 32}
    {xs : List (BitVec 32)} {n : Nat} {k : Expr Val Cont rs} (hv : v.val = val)
    (hn : idx.val.toNat = n) (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| p2_st_at hv (p2_addr4 hn) hlt hm hk

private theorem p2_st_ws3_at {addr : BitVec 64} {v : Arg Val i32} {val : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} (hv : v.val = val)
    (ha : addr = (w + 196608#64) + BitVec.ofNat 64 (i32.bytes * n)) (hlt : n < s3.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hk : ∀ m', (P ⋆ Vxg2WorkSlices w s0 s1 s2 (s3.set n val) s4 s5 s6 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var addr) k) m :=
  p2_st_at hv ha hlt (ws_pull3 ▸ sep_pull_r ▸ hm) fun m' hm' =>
    hk m' (sep_pull_r.symm ▸ ws_pull3.symm ▸ hm')

private theorem p2_st_ws4_at {addr : BitVec 64} {v : Arg Val i32} {val : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} (hv : v.val = val)
    (ha : addr = (w + 262144#64) + BitVec.ofNat 64 (i32.bytes * n)) (hlt : n < s4.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hk : ∀ m', (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 (s4.set n val) s5 s6 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var addr) k) m :=
  p2_st_at hv ha hlt (ws_pull4 ▸ sep_pull_r ▸ hm) fun m' hm' =>
    hk m' (sep_pull_r.symm ▸ ws_pull4.symm ▸ hm')

private theorem p2_ld_ws1 {idx : Arg Val i64} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.val.toNat = n) (hlt : n < s1.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m) (hk : wp Γ Q X (k (s1[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 65536#64), .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  p2_ld hn hlt (ws_pull1 ▸ sep_pull_r ▸ hm) hk

private theorem p2_ld_ws2 {idx : Arg Val i64} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.val.toNat = n) (hlt : n < s2.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m) (hk : wp Γ Q X (k (s2[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 131072#64), .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  p2_ld hn hlt (ws_pull2 ▸ sep_pull_r ▸ hm) hk

private theorem p2_st_ws2 {idx : Arg Val i64} {v : Arg Val i32} {val : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} (hv : v.val = val) (hn : idx.val.toNat = n) (hlt : n < s2.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hk : ∀ m', (P ⋆ Vxg2WorkSlices w s0 s1 (s2.set n val) s3 s4 s5 s6 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 131072#64), .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  p2_st hv hn hlt (ws_pull2 ▸ sep_pull_r ▸ hm) fun m' hm' =>
    hk m' (sep_pull_r.symm ▸ ws_pull2.symm ▸ hm')

private theorem p2_ld_ws3 {idx : Arg Val i64} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.val.toNat = n) (hlt : n < s3.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m) (hk : wp Γ Q X (k (s3[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 196608#64), .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  p2_ld hn hlt (ws_pull3 ▸ sep_pull_r ▸ hm) hk

private theorem p2_st_ws3 {idx : Arg Val i64} {v : Arg Val i32} {val : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} (hv : v.val = val) (hn : idx.val.toNat = n) (hlt : n < s3.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hk : ∀ m', (P ⋆ Vxg2WorkSlices w s0 s1 s2 (s3.set n val) s4 s5 s6 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 196608#64), .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  p2_st hv hn hlt (ws_pull3 ▸ sep_pull_r ▸ hm) fun m' hm' =>
    hk m' (sep_pull_r.symm ▸ ws_pull3.symm ▸ hm')

private theorem p2_ld_ws4 {idx : Arg Val i64} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.val.toNat = n) (hlt : n < s4.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m) (hk : wp Γ Q X (k (s4[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 262144#64), .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  p2_ld hn hlt (ws_pull4 ▸ sep_pull_r ▸ hm) hk

private theorem p2_st_ws5 {idx : Arg Val i64} {v : Arg Val i32} {val : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} (hv : v.val = val) (hn : idx.val.toNat = n) (hlt : n < s5.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hk : ∀ m', (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 (s5.set n val) s6 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 327680#64), .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  p2_st hv hn hlt (ws_pull5 ▸ sep_pull_r ▸ hm) fun m' hm' =>
    hk m' (sep_pull_r.symm ▸ ws_pull5.symm ▸ hm')

private theorem p2_st_ws6 {idx : Arg Val i64} {v : Arg Val i32} {val : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} (hv : v.val = val) (hn : idx.val.toNat = n) (hlt : n < s6.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hk : ∀ m', (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 (s6.set n val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 393216#64), .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  p2_st hv hn hlt (ws_pull6 ▸ sep_pull_r ▸ hm) fun m' hm' =>
    hk m' (sep_pull_r.symm ▸ ws_pull6.symm ▸ hm')

private theorem p2_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem p2_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem p2_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem p2_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem p2_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem p2_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem p2_clear_fail (hClear : Γ.Has "vxg2_clear_marks" vxg2ClearMarksSpec)
    {tcnt retVal : BitVec 64} {nv : Nat} {Q : Post [i64]}
    (hmrkL : s4.length = 16384) (htqL : s5.length = 16384) (hnv : nv ≤ 8192)
    (htcnt : tcnt.toNat ≤ 16384) (htqBnd : ∀ q < tcnt.toNat, (s5.getD q 0#32).toNat < nv)
    (hcov : ∀ v < nv, s4.getD v 0#32 ≠ 0#32 → ∃ q < tcnt.toNat, (s5.getD q 0#32).toNat = v)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hQ : ∀ mrk' m', mrk'.length = 16384 → (∀ v < nv, mrk'.getD v 0#32 = 0#32) →
      (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 mrk' s5 s6 ⋆ R) m' → Q (retVal, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "vxg2_clear_marks"
      (.var (w + 262144#64), .var (w + 327680#64), .var tcnt, ()) fun _ =>
        .ret (.imm retVal, ())) m :=
  vxg2_clear_marks_ret_wp hClear hmrkL htqL hnv htcnt htqBnd hcov
    (ws_pull45 ▸ sep_pull_r ▸ hm) fun mrk' m' hL hZ hm' =>
    hQ mrk' m' hL hZ (sep_pull_r.symm ▸ ws_pull45.symm ▸ hm')

end WsKit

/-! ## 1. `vxg2_toggle_sources` WP Proof -/

public theorem vxg2_toggle_sources_wp (Γ : Env)
    (hClear : Γ.Has "vxg2_clear_marks" vxg2ClearMarksSpec) :
    ∀ xs m Q X, vxg2ToggleSourcesSpec xs m Q X →
      Func.wp Γ vxg2_toggle_sources_body xs m Q X := by
  rintro ⟨cert, spos, nSrcs, work, nXors, ⟨⟩⟩ mem Q X
    ⟨certs, outWs, offsWs, valsWs, poolWs, mrkWs, tqWs, tmpWs, nv, F0, R,
      hm, hlens, hnv, hsposLen, hcert60, hpool, hmrkZ, hQ⟩
  have hpoolL := hlens.2.2.2.1
  have hmrk0 : ∀ v < nv, mrkWs.getD v 0#32 = 0#32 ∨ mrkWs.getD v 0#32 = 1#32 :=
    fun v hv => Or.inl (hmrkZ v hv)
  dsimp only [Func.wp, vxg2_toggle_sources_body, Prod.fst, Prod.snd]
  refine p2_ptr_off rfl <| p2_ptr_off rfl <| p2_ptr_off rfl ?_
  refine wp_loop_inv (ts := [i32, i64, i64])
    (fun st ml =>
      ∃ mrkL tqL : List (BitVec 32),
        mrkL.length = 16384 ∧ tqL.length = 16384 ∧
        st.2.2.1.toNat ≤ nSrcs.toNat ∧ st.2.1.toNat ≤ 16384 ∧ st.1.toNat ≤ 1 ∧
        (∀ v < nv, mrkL.getD v 0#32 = 0#32 ∨ mrkL.getD v 0#32 = 1#32) ∧
        (∀ q < st.2.1.toNat, (tqL.getD q 0#32).toNat < nv) ∧
        (∀ v < nv, mrkL.getD v 0#32 ≠ 0#32 → ∃ q < st.2.1.toNat, (tqL.getD q 0#32).toNat = v) ∧
        (∀ α : Nat → Bool, ClausesSat α F0 → xorMrk32Sum mrkL α nv = (st.1 != 0#32)) ∧
        (array (t := i32) cert certs ⋆
          Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkL tqL tmpWs ⋆ R) ml)
    (fun st _ => nSrcs.toNat - st.2.2.1.toNat)
    (fun J hJ => head_wp_jump rfl rfl <| hJ (0#32, 0#64, 0#64, ()) mem
      ⟨mrkWs, tqWs, hlens.2.2.2.2.1, hlens.2.2.2.2.2.1, Nat.zero_le _, Nat.zero_le _, by decide,
        hmrk0, fun _ h => absurd h (Nat.not_lt_zero _), fun v hv hne => absurd (hmrkZ v hv) hne,
        fun α _ => xorMrk32Sum_zero α hmrkZ, hm⟩)
    (fun J ⟨xorRhs, tcnt, i, ⟨⟩⟩ ml hi ih => ?_)
  rcases hi with ⟨mrkL, tqL, hmrkL, htqL, hiLe, htcntLe, hrhs01,
    hmrk01, htqBnd, hcov, hsum, hml⟩
  dsimp only [Blocks.get]
  refine p2_jnz_ult rfl rfl (fun hiLt => ?_) (fun _ => ?_)
  · have hloadC : spos.toNat + i.toNat < certs.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiLt _) hsposLen
    have hsposI : (spos + i).toNat = spos.toNat + i.toNat :=
      bv64_add_x spos i (p2_lt64 (Nat.le_of_lt hloadC) (Nat.lt_trans hcert60 (by decide)))
    refine head_wp_add rfl rfl <|
      p2_ld hsposI hloadC (sep_assoc (array (t := i32) cert certs) _ R ▸ hml) <|
      head_wp_zext rfl (by decide) ?_
    let srcBv := (certs[spos.toNat + i.toNat]'hloadC).setWidth 64
    refine p2_jnz_uge rfl rfl (fun _ => ?_) (fun hsrcLt => ?_)
    · exact p2_clear_fail hClear hmrkL htqL hnv htcntLe htqBnd hcov hml fun mrk' m' hL hZ hm' =>
        hQ 0xFFFFFFFFFFFFFFFF#64 mrk' tqL m' hL htqL hm' (fun _ => hZ) (fun h => absurd rfl h)
    · have hrow := hpool.2 srcBv.toNat hsrcLt
      have hsrc2048 : srcBv.toNat < 2048 := Nat.lt_of_lt_of_le hsrcLt hpool.1
      have hrbase : (srcBv * 8#64).toNat = 8 * srcBv.toNat :=
        bv64_mul8_x srcBv (Nat.lt_trans (p2_mul8_lt hsrc2048 (by decide : 0 < 8)) (by decide))
      have hldP0 : 8 * srcBv.toNat < poolWs.length :=
        hpoolL.symm ▸ p2_mul8_lt hsrc2048 (by decide : 0 < 8)
      have hldP1 : 8 * srcBv.toNat + 1 < poolWs.length :=
        hpoolL.symm ▸ p2_mul8_lt hsrc2048 (by decide : 1 < 8)
      have hr0 : (srcBv * 8#64 + 0#64).toNat = 8 * srcBv.toNat := by rw [BitVec.add_zero, hrbase]
      have hr1 : (srcBv * 8#64 + 1#64).toNat = 8 * srcBv.toNat + 1 :=
        (p2_add1_64 (by rw [hrbase]; exact Nat.lt_trans hldP1 (hpoolL ▸ by decide))).trans
          (congrArg (· + 1) hrbase)
      refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| p2_ld_ws3 hr0 hldP0 hml <|
        head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| p2_ld_ws3 hr1 hldP1 hml <|
        head_wp_xor rfl rfl ?_
      let bkBv := (poolWs[8 * srcBv.toNat]'hldP0).setWidth 64
      let rhsRow := poolWs[8 * srcBv.toNat + 1]'hldP1
      have hbkEq : bkBv.toNat = (poolWs.getD (8 * srcBv.toNat) 0#32).toNat := by
        dsimp only [bkBv]; rw [bv_setWidth64_toNat, getElem_eq_getD_u32 poolWs _ hldP0]
      have hrhsRowEq : rhsRow = poolWs.getD (8 * srcBv.toNat + 1) 0#32 :=
        getElem_eq_getD_u32 poolWs _ hldP1
      have hbkLe6 : bkBv.toNat ≤ 6 := hbkEq ▸ hrow.1
      have hrhsRow01 : rhsRow.toNat ≤ 1 := hrhsRowEq ▸ hrow.2.1
      have hnewRhs01 : (xorRhs ^^^ rhsRow).toNat ≤ 1 := xor_u32_01_le1 hrhs01 hrhsRow01
      refine wp_loop_inv (ts := [i64, i64])
        (fun stT mlT =>
          ∃ mrkT tqT : List (BitVec 32),
            mrkT.length = 16384 ∧ tqT.length = 16384 ∧
            stT.2.1.toNat ≤ bkBv.toNat ∧ stT.1.toNat ≤ 16384 ∧
            (∀ v < nv, mrkT.getD v 0#32 = 0#32 ∨ mrkT.getD v 0#32 = 1#32) ∧
            (∀ q < stT.1.toNat, (tqT.getD q 0#32).toNat < nv) ∧
            (∀ v < nv, mrkT.getD v 0#32 ≠ 0#32 →
              ∃ q < stT.1.toNat, (tqT.getD q 0#32).toNat = v) ∧
            (∀ α : Nat → Bool, ClausesSat α F0 →
              xorMrk32Sum mrkT α nv =
                ((xorRhs != 0#32) !=
                  xorEvalVars α
                    ((slice32 poolWs (8 * srcBv.toNat + 2) stT.2.1.toNat).map BitVec.toNat))) ∧
            (array (t := i32) cert certs ⋆
              Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkT tqT tmpWs ⋆ R) mlT)
        (fun stT _ => bkBv.toNat - stT.2.1.toNat)
        (fun Jt hJt => head_wp_jump rfl rfl <| hJt (tcnt, 0#64, ()) ml
          ⟨mrkL, tqL, hmrkL, htqL, Nat.zero_le _, htcntLe, hmrk01, htqBnd, hcov,
            fun α hα => by
              simp only [slice32, show (0#64).toNat = 0 from rfl, List.take_zero, List.map_nil,
                xorEvalVars, List.foldl_nil, Bool.bne_false]; exact hsum α hα, hml⟩)
        (fun Jt ⟨tcntT, t, ⟨⟩⟩ mlT ht ihT => ?_)
      rcases ht with ⟨mrkT, tqT, hmrkTL, htqTL, htLe, htcntTL, hmrkT01, htqTBnd,
        hcovT, hsumT, hmlT⟩
      dsimp only [Blocks.get]
      refine p2_jnz_ult rfl rfl (fun htLt => ?_) (fun htGe => ?_)
      · have htLt6 : t.toNat < 6 := Nat.lt_of_lt_of_le htLt hbkLe6
        have hldPt : 8 * srcBv.toNat + 2 + t.toNat < poolWs.length := by
          rw [hpoolL, Nat.add_assoc]; exact p2_mul8_lt hsrc2048 (Nat.add_lt_add_left htLt6 2)
        have hr2 : (srcBv * 8#64 + 2#64).toNat = 8 * srcBv.toNat + 2 := by
          rw [bv64_add_x _ _ (by
            rw [hrbase]; exact Nat.lt_trans (p2_mul8_lt hsrc2048 (by decide : 2 < 8)) (by decide)),
            hrbase]; rfl
        have hr2t : (srcBv * 8#64 + 2#64 + t).toNat = 8 * srcBv.toNat + 2 + t.toNat := by
          rw [bv64_add_x _ _ (by rw [hr2]; exact Nat.lt_trans hldPt (hpoolL ▸ by decide)), hr2]
        have hbvLt : (poolWs[8 * srcBv.toNat + 2 + t.toNat]'hldPt).toNat < nv := by
          rw [getElem_eq_getD_u32 poolWs _ hldPt]
          have htl : t.toNat < (slice32 poolWs (8 * srcBv.toNat + 2)
              (poolWs.getD (8 * srcBv.toNat) 0#32).toNat).length := by
            rw [slice32, List.length_take, List.length_drop, hpoolL, Nat.min_eq_left]
            · exact hbkEq ▸ htLt
            · exact Nat.le_sub_of_add_le' (by
                rw [Nat.add_assoc]; exact p2_mul8_le hsrc2048 (Nat.add_le_add_left hrow.1 2))
          have hget1 := slice32_getElem poolWs (8 * srcBv.toNat + 2)
            (poolWs.getD (8 * srcBv.toNat) 0#32).toNat t.toNat htl
          rw [getElem_eq_getD_u32 poolWs _ hldPt] at hget1
          exact hrow.2.2.1 _ (by
            unfold decodePoolRow; dsimp only; rw [← hget1]
            exact List.mem_map_of_mem (List.getElem_mem htl))
        let bv32 := poolWs[8 * srcBv.toNat + 2 + t.toNat]'hldPt
        have hmrkBv01 := hmrkT01 _ hbvLt
        have hldMrk : bv32.toNat < mrkT.length :=
          hmrkTL.symm ▸ Nat.lt_of_lt_of_le hbvLt (Nat.le_trans hnv (by decide))
        refine head_wp_add rfl rfl <| head_wp_add rfl rfl <| p2_ld_ws3 hr2t hldPt hmlT ?_
        have hFail : wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "vxg2_clear_marks"
            (.var (work + 262144#64), .var (work + 327680#64), .var tcntT, ()) fun _ =>
              .ret (.imm 0xFFFFFFFFFFFFFFFF#64, ())) mlT :=
          p2_clear_fail hClear hmrkTL htqTL hnv htcntTL htqTBnd hcovT hmlT
            fun mrk' m' hL hZ hm' =>
              hQ 0xFFFFFFFFFFFFFFFF#64 mrk' tqT m' hL htqTL hm' (fun _ => hZ)
                (fun h => absurd rfl h)
        refine wp_unroll_group fun Jfail hJfail => ?_
        have hF : Jfail () mlT := hJfail () mlT (by dsimp only [Blocks.get]; exact hFail)
        refine p2_jnz_uge rfl rfl (fun _ => head_wp_jump rfl rfl hF) fun htcntLt => ?_
        refine head_wp_zext rfl (by decide) <|
          p2_ld_ws4 (bv_setWidth64_toNat bv32) hldMrk hmlT <|
          p2_jnz_ugt rfl rfl (fun _ => head_wp_jump rfl rfl hF) fun _ => ?_
        have hstTq : tcntT.toNat < tqT.length := htqTL.symm ▸ htcntLt
        refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          head_wp_zext rfl (by decide) <|
          p2_ld_ws4 (bv_setWidth64_toNat bv32) hldMrk hmlT <| head_wp_xor rfl rfl <|
          p2_st_ws4_at (val := mrkT[bv32.toNat]'hldMrk ^^^ 1#32) rfl
            (p2_addr4 (bv_setWidth64_toNat bv32)) hldMrk hmlT fun m1 hm1 =>
          p2_st_ws5 (val := bv32) (n := tcntT.toNat) rfl rfl hstTq hm1 fun m2 hm2 =>
          head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
        have ht1 : (t + 1#64).toNat = t.toNat + 1 :=
          p2_add1_64 (Nat.lt_trans (Nat.succ_lt_succ htLt6) (by decide))
        have htc1 : (tcntT + 1#64).toNat = tcntT.toNat + 1 :=
          p2_add1_64 (Nat.lt_trans (Nat.succ_lt_succ htcntLt) (by decide))
        have hsetEq : mrkT.set bv32.toNat (mrkT[bv32.toNat]'hldMrk ^^^ 1#32) =
            mrkT.set bv32.toNat (mrkT.getD bv32.toNat 0#32 ^^^ 1#32) := by
          rw [getElem_eq_getD_u32 mrkT _ hldMrk]
        refine head_wp_jump rfl rfl <| ihT (tcntT + 1#64, t + 1#64, ()) m2
          (ht1 ▸ p2_sub_lt htLt) ⟨_, _, by rw [List.length_set, hmrkTL],
            by rw [List.length_set, htqTL], ht1 ▸ htLt, htc1 ▸ htcntLt, ?_, ?_, ?_, ?_, hm2⟩
        · intro v hv; rw [hsetEq]
          by_cases hvb : v = bv32.toNat
          · subst hvb; rw [getD_set_self _ _ _ _ hldMrk]
            rcases hmrkBv01 with h0 | h1
            · rw [h0]; exact Or.inr (by decide)
            · rw [h1]; exact Or.inl (by decide)
          · rw [getD_set_ne _ _ _ (Ne.symm hvb)]; exact hmrkT01 v hv
        · intro q hq; rw [htc1] at hq
          by_cases hqt : q = tcntT.toNat
          · subst hqt; rw [getD_set_self _ _ _ _ hstTq]; exact hbvLt
          · rw [getD_set_ne _ _ _ (Ne.symm hqt)]; exact htqTBnd q (p2_lt_succ_ne hq hqt)
        · intro v hv hne; rw [hsetEq] at hne
          by_cases hvb : v = bv32.toNat
          · subst hvb
            exact ⟨tcntT.toNat, htc1 ▸ Nat.lt_succ_self _, by rw [getD_set_self _ _ _ _ hstTq]⟩
          · rw [getD_set_ne _ _ _ (Ne.symm hvb)] at hne
            obtain ⟨q, hq, hqv⟩ := hcovT v hv hne
            exact ⟨q, htc1 ▸ Nat.lt_succ_of_lt hq,
              by rw [getD_set_ne _ _ _ (Nat.ne_of_gt hq)]; exact hqv⟩
        · intro α hα
          rw [hsetEq, xorMrk32Sum_toggle α hbvLt
              (hmrkTL.symm ▸ Nat.le_trans hnv (by decide)) hmrkBv01,
            hsumT α hα, ht1, slice32_snoc poolWs (8 * srcBv.toNat + 2) t.toNat hldPt,
            List.map_append, List.map_cons, List.map_nil, xorEvalVars_snoc]
          cases (xorRhs != 0#32) <;> cases xorEvalVars α _ <;> cases α bv32.toNat <;> rfl
      · have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
          p2_add1_64 (Nat.lt_of_le_of_lt hiLt (Nat.lt_of_le_of_lt
            (Nat.le_trans (Nat.le_add_left _ _) hsposLen) (Nat.lt_trans hcert60 (by decide))))
        have htEq : t.toNat = bkBv.toNat := p2_eq_le_nlt htLe (Nat.not_lt.mpr htGe)
        refine head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          ih (xorRhs ^^^ rhsRow, tcntT, i + 1#64, ()) mlT (hi1 ▸ p2_sub_lt hiLt)
            ⟨mrkT, tqT, hmrkTL, htqTL, hi1 ▸ hiLt, htcntTL, hnewRhs01, hmrkT01, htqTBnd,
              hcovT, fun α hα => ?_, hmlT⟩
        rw [hsumT α hα, htEq, hbkEq]
        have hent := hrow.2.2.2 α hα
        unfold decodePoolRow at hent; dsimp only at hent
        rw [hent, ← hrhsRowEq, xor_u32_01_bne hrhs01 hrhsRow01]
  · refine head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl rfl <|
      head_wp_zext rfl (by decide) <| head_wp_or rfl rfl <| head_wp_ret rfl ?_
    obtain ⟨hne, hshr, hand⟩ := pack_tcnt_rhs tcnt xorRhs htcntLe hrhs01
    exact hQ ((tcnt <<< (1 : BitVec 64)) ||| BitVec.setWidth 64 xorRhs) mrkL tqL ml
      hmrkL htqL hml (fun h => absurd h hne)
      (fun _ => by dsimp only; rw [hshr, hand]; exact ⟨htcntLe, hmrk01, htqBnd, hcov, hsum⟩)

/-! ## 2. `vxg2_step_base_xor` WP Proof -/

public theorem popcnt_and1_eq_rhs_xor1_iff {k m : Nat} {rhs : BitVec 32}
    (hk : k ≤ 6) (hm : m < 2 ^ k) (hr : rhs.toNat ≤ 1) :
    (vxg2Popcnt32 (BitVec.ofNat 32 m) &&& 1#32) = (rhs ^^^ 1#32) ↔
      maskParity k m = !(rhs != 0#32) := by
  rw [← vxg2Popcnt32_and1_eq_maskParity hk hm]
  have hand : (vxg2Popcnt32 (BitVec.ofNat 32 m) &&& 1#32).toNat ≤ 1 := by
    rw [BitVec.toNat_and, show (1#32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))
  rcases bv32_eq_0_or_1_x hand with h0 | h1 <;> rcases bv32_eq_0_or_1_x hr with rfl | rfl
  · rw [h0]; decide
  · rw [h0]; decide
  · rw [h1]; decide
  · rw [h1]; decide

private theorem base_shl1_eq {m : BitVec 32} (hm : m.toNat < 64) :
    ((1#64 : BitVec 64) <<< ((m.setWidth 64).toNat % 64)) = (1#64 <<< BitVec.ofNat 64 m.toNat) := by
  apply BitVec.eq_of_toNat_eq
  change ((1#64) <<< ((m.setWidth 64).toNat % 64)).toNat =
    ((1#64) <<< (BitVec.ofNat 64 m.toNat).toNat).toNat
  rw [bv_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
    Nat.mod_eq_of_lt (Nat.lt_trans hm (by decide))]

private theorem base_pool_init {poolWs : List (BitVec 32)} {nXors : Nat} {kBv rhsBv : BitVec 32}
    (hpoolL : poolWs.length = 16384) (hnxLt : nXors < 2048) :
    let pool1 := (poolWs.set (8 * nXors) kBv).set (8 * nXors + 1) rhsBv
    pool1.length = 16384 ∧
    (∀ i < 8 * nXors, pool1.getD i 0#32 = poolWs.getD i 0#32) ∧
    pool1.getD (8 * nXors) 0#32 = kBv ∧ pool1.getD (8 * nXors + 1) 0#32 = rhsBv := by
  have hst0 : 8 * nXors < poolWs.length := hpoolL.symm ▸ p2_mul8_lt hnxLt (by decide : 0 < 8)
  have hst1 : 8 * nXors + 1 < (poolWs.set (8 * nXors) kBv).length := by
    rw [List.length_set, hpoolL]; exact p2_mul8_lt hnxLt (by decide : 1 < 8)
  refine ⟨by simp only [List.length_set, hpoolL], fun i hi => ?_, ?_, getD_set_self _ _ _ _ hst1⟩
  · rw [getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hi)),
      getD_set_ne _ _ _ (Nat.ne_of_gt hi)]
  · rw [getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_succ_self _)), getD_set_self _ _ _ _ hst0]

private theorem base_pool_w_step {poolWs poolW vws : List (BitVec 32)}
    {nXors w k : Nat} {kBv rhsBv valW : BitVec 32}
    (hpoolWL : poolW.length = 16384) (hnxLt : nXors < 2048) (hwLt : w < 6)
    (hpreW : ∀ i < 8 * nXors, poolW.getD i 0#32 = poolWs.getD i 0#32)
    (h0W : poolW.getD (8 * nXors) 0#32 = kBv) (h1W : poolW.getD (8 * nXors + 1) 0#32 = rhsBv)
    (hvsW : ∀ t < min w k, poolW.getD (8 * nXors + 2 + t) 0#32 = vws.getD t 0#32)
    (hval : w < k → valW = vws.getD w 0#32) :
    let pkP := poolW.set (8 * nXors + 2 + w) valW
    (∀ i < 8 * nXors, pkP.getD i 0#32 = poolWs.getD i 0#32) ∧
    pkP.getD (8 * nXors) 0#32 = kBv ∧ pkP.getD (8 * nXors + 1) 0#32 = rhsBv ∧
    (∀ t < min (w + 1) k, pkP.getD (8 * nXors + 2 + t) 0#32 = vws.getD t 0#32) := by
  have hstW : 8 * nXors + 2 + w < poolW.length := by
    rw [hpoolWL, Nat.add_assoc]; exact p2_mul8_lt hnxLt (Nat.add_lt_add_left hwLt 2)
  refine ⟨fun i hi => by
      rw [getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi
        (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ w))))]; exact hpreW i hi,
    by rw [getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide))
        (Nat.le_add_right _ w)))]; exact h0W,
    by rw [getD_set_ne _ _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (by decide : 1 < 2) _) (Nat.le_add_right _ w)))]; exact h1W,
    fun t ht => ?_⟩
  have htwLe : t < w + 1 := Nat.lt_of_lt_of_le ht (Nat.min_le_left _ _)
  have htk : t < k := Nat.lt_of_lt_of_le ht (Nat.min_le_right _ _)
  by_cases htw : t = w
  · subst htw; rw [getD_set_self _ _ _ _ hstW]; exact hval htk
  · rw [getD_set_ne _ _ _ (fun heq => htw (Nat.add_left_cancel heq).symm)]
    exact hvsW t (Nat.lt_min.mpr ⟨p2_lt_succ_ne htwLe htw, htk⟩)

private theorem base_pool_finish {F0 : List (List Nat)} {nv nXors : Nat} {kBv rhsBv : BitVec 32}
    {certs poolWs poolW : List (BitVec 32)} {cpos : Nat}
    (hpool : PoolRowsOk F0 nv nXors poolWs) (hnxLt : nXors < 2048) (hkBv6 : kBv.toNat ≤ 6)
    (hrhsBvNat : rhsBv.toNat ≤ 1) (hkVws : kBv.toNat ≤ (certs.drop (cpos + 3)).length)
    (hpoolL : poolWs.length = 16384) (hpoolWL : poolW.length = 16384)
    (hpreW : ∀ i < 8 * nXors, poolW.getD i 0#32 = poolWs.getD i 0#32)
    (h0W : poolW.getD (8 * nXors) 0#32 = kBv) (h1W : poolW.getD (8 * nXors + 1) 0#32 = rhsBv)
    (hvsW : ∀ t < min 6 kBv.toNat,
      poolW.getD (8 * nXors + 2 + t) 0#32 = (certs.drop (cpos + 3)).getD t 0#32)
    (hvwsGet : ∀ j < (certs.drop (cpos + 3)).length,
      (certs.drop (cpos + 3)).getD j 0#32 = certs.getD (cpos + 3 + j) 0#32)
    (hallVarLt : ∀ j < kBv.toNat, (certs.getD (cpos + 3 + j) 0#32).toNat < nv)
    (hrowEnt : XorRowEntailed F0
      ⟨((certs.drop (cpos + 3)).take kBv.toNat).map BitVec.toNat, rhsBv != 0#32⟩) :
    PoolRowsOk F0 nv (nXors + 1) poolW :=
  poolRowsOk_snoc hpool hnxLt hkBv6 hrhsBvNat (List.length_take_of_le hkVws) hpoolL hpoolWL
    hpreW (by
      rw [h0W]; exact BitVec.eq_of_toNat_eq
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt kBv.isLt]))
    h1W (fun t ht => by
      have htkLt : t < ((certs.drop (cpos + 3)).take kBv.toNat).length :=
        (List.length_take_of_le hkVws).symm ▸ ht
      have htVws : t < (certs.drop (cpos + 3)).length := Nat.lt_of_lt_of_le ht hkVws
      rw [hvsW t (Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_le ht hkBv6, ht⟩),
        ← getElem_eq_getD_u32 _ t htVws, ← getElem_eq_getD_u32 _ t htkLt, List.getElem_take])
    (fun v hv => by
      rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
      rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
      have htK : t < kBv.toNat := by rw [List.length_take, Nat.min_eq_left hkVws] at ht; exact ht
      rw [List.getElem_take, getElem_eq_getD_u32 _ t (Nat.lt_of_lt_of_le htK hkVws),
        hvwsGet t (Nat.lt_of_lt_of_le htK hkVws)]
      exact hallVarLt t htK)
    hrowEnt

public theorem vxg2_step_base_xor_wp (Γ : Env)
    (hPop : Γ.Has "vxg2_popcnt32" vxg2Popcnt32Spec)
    (hMask : Γ.Has "vxg2_expected_mask64" vxg2ExpectedMask64Spec)
    (hSub : Γ.Has "vxg2_check_subsumed_slot" vxg2CheckSubsumedSlotSpec)
    (hApp : Γ.Has "vxg2_append_clause" vxg2AppendClauseSpec) :
    ∀ xs m Q X, vxg2StepBaseXorSpec xs m Q X →
      Func.wp Γ vxg2_step_base_xor_body xs m Q X := by
  rintro ⟨cnf, cert, cpos, work, nXors, ⟨⟩⟩ mem Q X
    ⟨cs, certs, outWs, offsWs, valsWs, poolWs, mrkWs, tqWs, tmpWs, nv, F0, Facc, R,
      hm, hlens, hnvEq, hnv8192, hcs16384, hdecCs, hscan, hdecOut, hinv, hvals, hpool,
      hcpos3, hcert60, hk1, hk6, hcertFit, hQ⟩
  have hcs4 : 4 ≤ cs.length := hdecCs.1
  have hpoolL := hlens.2.2.2.1
  have hret0 : Q (0#64, ()) mem :=
    hQ 0#64 outWs valsWs poolWs tmpWs mem hlens (Or.inl rfl) hvals ⟨Facc, hdecOut, hinv⟩
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm
  have hldCs1 : 1 < cs.length := Nat.lt_of_lt_of_le (by decide) hcs4
  have hldCs2 : 2 < cs.length := Nat.lt_of_lt_of_le (by decide) hcs4
  have hldC1 : cpos.toNat + 1 < certs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) _) hcpos3
  have hldC2 : cpos.toNat + 2 < certs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hcpos3
  have hcpos1 : (cpos + 1#64).toNat = cpos.toNat + 1 :=
    p2_add1_64 (p2_lt64 (Nat.le_of_lt hldC1) (Nat.lt_trans hcert60 (by decide)))
  have hcpos2 : (cpos + 2#64).toNat = cpos.toNat + 2 :=
    bv64_add_x cpos 2#64 (p2_lt64 (Nat.le_of_lt hldC2) (Nat.lt_trans hcert60 (by decide)))
  have hcertM := sep_cert_front hm
  have hcsM := sep_cnf_front hm
  dsimp only [Func.wp, vxg2_step_base_xor_body, Prod.fst, Prod.snd]
  refine p2_ld rfl hldCs1 hcsM <| head_wp_zext rfl (by decide) <|
    p2_ld rfl hldCs2 hcsM <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| p2_ld hcpos1 hldC1 hcertM <|
    head_wp_add rfl rfl <| p2_ld hcpos2 hldC2 hcertM ?_
  let kBv := certs[cpos.toNat + 1]'hldC1
  let rhsBv := certs[cpos.toNat + 2]'hldC2
  have hkEq : kBv = certs.getD (cpos.toNat + 1) 0#32 := getElem_eq_getD_u32 certs _ hldC1
  have hrEq : rhsBv = certs.getD (cpos.toNat + 2) 0#32 := getElem_eq_getD_u32 certs _ hldC2
  have hnvBv : ((cs[1]'hldCs1).setWidth 64).toNat = nv := by
    rw [bv_setWidth64_toNat, getElem_eq_getD_u32 cs 1 hldCs1, ← hnvEq]
  have hnClsBv : ((cs[2]'hldCs2).setWidth 64).toNat = (cs.getD 2 0#32).toNat := by
    rw [bv_setWidth64_toNat, getElem_eq_getD_u32 cs 2 hldCs2]
  have hkBv1 : 1 ≤ kBv.toNat := hkEq ▸ hk1
  have hkBv6 : kBv.toNat ≤ 6 := hkEq ▸ hk6
  have hcertFitK : cpos.toNat + 3 + kBv.toNat + 2 ^ (kBv.toNat - 1) ≤ certs.length :=
    hkEq ▸ hcertFit
  refine p2_jnz_ult rfl rfl (fun _ => head_wp_ret rfl hret0) fun _ =>
    p2_jnz_ugt rfl rfl (fun _ => head_wp_ret rfl hret0) fun _ =>
    p2_jnz_ugt rfl rfl (fun _ => head_wp_ret rfl hret0) fun hrhsBvNat =>
    p2_jnz_uge rfl rfl (fun _ => head_wp_ret rfl hret0) fun hnxLt => ?_
  change rhsBv.toNat ≤ 1 at hrhsBvNat
  change nXors.toNat < 2048 at hnxLt
  let vws := certs.drop (cpos.toNat + 3)
  have hvwsL : vws.length = certs.length - (cpos.toNat + 3) := List.length_drop
  have hkVws : kBv.toNat ≤ vws.length :=
    hvwsL.symm ▸ Nat.le_sub_of_add_le' (Nat.le_trans (Nat.le_add_right _ _) hcertFitK)
  have hvwsGet : ∀ j < vws.length, vws.getD j 0#32 = certs.getD (cpos.toNat + 3 + j) 0#32 := by
    intro j hj
    have hlt : cpos.toNat + 3 + j < certs.length := Nat.add_lt_of_lt_sub' (hvwsL ▸ hj)
    rw [← getElem_eq_getD_u32 vws j hj, ← getElem_eq_getD_u32 certs _ hlt]; exact List.getElem_drop
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl ?_
  -- Loop 1: check `vptr[t] < nv`
  refine wp_loop_inv (ts := [i32, i64])
    (fun st ml1 => mem = ml1 ∧ st.2.1.toNat ≤ kBv.toNat ∧
      ∀ j < st.2.1.toNat, (certs.getD (cpos.toNat + 3 + j) 0#32).toNat < nv)
    (fun st _ => kBv.toNat - st.2.1.toNat)
    (fun J1 hJ1 => head_wp_jump rfl rfl <| hJ1 (0#32, 0#64, ()) mem
      ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun J1 ⟨prevV, t, ⟨⟩⟩ ml1 h1 ih1 => ?_)
  rcases h1 with ⟨rfl, htLe, hvarLt⟩
  dsimp only [Blocks.get]
  refine head_wp_zext rfl (by decide) <| p2_jnz_ult rfl rfl (fun htLt => ?_) (fun htGe => ?_)
  · change t.toNat < (kBv.setWidth 64).toNat at htLt; rw [bv_setWidth64_toNat] at htLt
    have hldVt : cpos.toNat + 3 + t.toNat < certs.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left htLt _)
        (Nat.le_trans (Nat.le_add_right _ _) hcertFitK)
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      p2_ld_addr (p2_vptr_addr4 cert cpos t) hldVt hcertM <|
      head_wp_zext rfl (by decide) <|
      p2_jnz_uge rfl rfl (fun _ => head_wp_ret rfl hret0) fun hvtLt => ?_
    change ((certs[cpos.toNat + 3 + t.toNat]'hldVt).setWidth 64).toNat <
      ((cs[1]'hldCs1).setWidth 64).toNat at hvtLt
    rw [bv_setWidth64_toNat, hnvBv, getElem_eq_getD_u32 certs _ hldVt] at hvtLt
    have ht1 : (t + 1#64).toNat = t.toNat + 1 :=
      p2_add1_64 (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le htLt hkBv6)) (by decide))
    refine wp_unroll_group fun Jcont hJcont => ?_
    have hC : Jcont () mem := hJcont () mem (by
      dsimp only [Blocks.get]
      refine head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ih1 (certs[cpos.toNat + 3 + t.toNat]'hldVt, t + 1#64, ()) mem
          (ht1 ▸ p2_sub_lt htLt) ⟨rfl, ht1 ▸ htLt, fun j hj => ?_⟩
      rw [ht1] at hj
      by_cases hjt : j = t.toNat
      · subst hjt; exact hvtLt
      · exact hvarLt j (p2_lt_succ_ne hj hjt))
    exact p2_jnz_ugt rfl rfl (fun _ =>
      p2_jnz_ule rfl rfl (fun _ => head_wp_ret rfl hret0) (fun _ => head_wp_jump rfl rfl hC))
      (fun _ => head_wp_jump rfl rfl hC)
  · change (kBv.setWidth 64).toNat ≤ t.toNat at htGe; rw [bv_setWidth64_toNat] at htGe
    have htEq : t.toNat = kBv.toNat := p2_eq_le_nlt htLe (Nat.not_lt.mpr htGe)
    have hallVarLt : ∀ j < kBv.toNat, (certs.getD (cpos.toNat + 3 + j) 0#32).toNat < nv :=
      htEq ▸ hvarLt
    let varList := (vws.take kBv.toNat).map BitVec.toNat
    have hvarListL : varList.length = kBv.toNat := by
      simp only [varList, List.length_map, List.length_take, Nat.min_eq_left hkVws]
    have hscanB := scanClausesRel_bounds hcs4 hscan
    have h2kLe64 : 2 ^ kBv.toNat ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) hkBv6
    have hlim2 : ((1#32 : BitVec 32) <<< (kBv.toNat % 32)).toNat = 2 ^ kBv.toNat := by
      rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hkBv6 (by decide)), BitVec.toNat_shiftLeft,
        show (1#32).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2kLe64 (by decide))]
    have hcpos3Nat : (cpos + 3#64).toNat = cpos.toNat + 3 :=
      bv64_add_x cpos 3#64 (p2_lt64 hcpos3 (Nat.lt_trans hcert60 (by decide)))
    have hevBaseNat : (cpos + 3#64 + kBv.setWidth 64).toNat = cpos.toNat + 3 + kBv.toNat := by
      rw [bv64_add_x _ _ (by
        rw [hcpos3Nat, bv_setWidth64_toNat]
        exact p2_lt64 (Nat.le_trans (Nat.le_add_right _ _) hcertFitK)
          (Nat.lt_trans hcert60 (by decide))), hcpos3Nat, bv_setWidth64_toNat]
    refine p2_ptr_off rfl <| p2_ptr_off rfl <| p2_ptr_off rfl <| p2_ptr_off rfl <|
      head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_shl rfl rfl ?_
    -- Loop 2: check `2^(k-1)` clauses for parity mask
    refine wp_loop_inv (ts := [i64, i64, i32])
      (fun st ml2 =>
        mem = ml2 ∧ st.2.2.1.toNat ≤ 2 ^ kBv.toNat ∧
        (∃ c0 : Nat, st.1.toNat + c0 =
          parityCountBefore kBv.toNat (rhsBv != 0#32) st.2.2.1.toNat) ∧
        ∀ j < 2 ^ kBv.toNat, st.2.1.getLsbD j = true →
          ∀ α : Nat → Bool, ClausesSat α F0 → ClauseSat α (xorMaskClause varList j))
      (fun st _ => 2 ^ kBv.toNat - st.2.2.1.toNat)
      (fun J2 hJ2 => head_wp_jump rfl rfl <| hJ2 (0#64, 0#64, 0#32, ()) mem
        ⟨rfl, Nat.zero_le _, ⟨parityCountBefore kBv.toNat (rhsBv != 0#32) 0, Nat.zero_add _⟩,
          fun j _ hbit => by rw [BitVec.getLsbD_zero] at hbit; nomatch hbit⟩)
      (fun J2 ⟨evIdx, gotMask, m, ⟨⟩⟩ ml2 h2 ih2 => ?_)
    rcases h2 with ⟨rfl, hmLe, hevEq, hgotOk⟩
    dsimp only [Blocks.get]
    refine p2_jnz_ult rfl rfl (fun hmLt => ?_) (fun _ => ?_)
    · change m.toNat < ((1#32 : BitVec 32) <<< (kBv.toNat % 32)).toNat at hmLt
      rw [hlim2] at hmLt
      have hmLt64 : m.toNat < 64 := Nat.lt_of_lt_of_le hmLt h2kLe64
      have hm1 : (m + 1#32).toNat = m.toNat + 1 :=
        p2_add1_32 (Nat.lt_trans (Nat.succ_lt_succ hmLt64) (by decide))
      have hmOf : BitVec.ofNat 32 m.toNat = m :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m.isLt])
      have hpopIff : (vxg2Popcnt32 m &&& 1#32) = (rhsBv ^^^ 1#32) ↔
          maskParity kBv.toNat m.toNat = !(rhsBv != 0#32) := by
        simpa only [hmOf] using popcnt_and1_eq_rhs_xor1_iff hkBv6 hmLt hrhsBvNat
      refine wp_join_group (ts := [i64, i64])
        (fun st ml' => mem = ml' ∧
          (∃ c0 : Nat, st.1.toNat + c0 =
            parityCountBefore kBv.toNat (rhsBv != 0#32) (m.toNat + 1)) ∧
          ∀ j < 2 ^ kBv.toNat, st.2.1.getLsbD j = true →
            ∀ α : Nat → Bool, ClausesSat α F0 → ClauseSat α (xorMaskClause varList j))
        (fun _ ⟨evN, gotN, ⟨⟩⟩ ml' ⟨hml', hevN, hgotN⟩ => by
          subst hml'; dsimp only [Blocks.get]
          exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            ih2 (evN, gotN, m + 1#32, ()) mem (hm1 ▸ p2_sub_lt hmLt)
              ⟨rfl, hm1 ▸ hmLt, hm1 ▸ hevN, hgotN⟩)
        fun Jm hJm => ?_
      refine head_wp_call rfl (hPop (m, ()) mem _ X ?_)
      dsimp only [vxg2Popcnt32Spec]
      refine head_wp_and rfl rfl <| head_wp_xor rfl rfl <|
        p2_jnz_eq rfl rfl (fun hpar => ?_) (fun hpar => ?_)
      · have hmp : maskParity kBv.toNat m.toNat = !(rhsBv != 0#32) := hpopIff.mp hpar
        have hevLt : evIdx.toNat < 2 ^ (kBv.toNat - 1) := by
          rcases hevEq with ⟨c0, hc0⟩
          exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ c0) (Nat.le_of_eq hc0))
            (parityCountBefore_lt hkBv1 hkBv6 hmLt hmp)
        have hldEv : cpos.toNat + 3 + kBv.toNat + evIdx.toNat < certs.length :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hevLt _) hcertFitK
        have hevIdxNat : (cpos + 3#64 + kBv.setWidth 64 + evIdx).toNat =
            cpos.toNat + 3 + kBv.toNat + evIdx.toNat := by
          rw [bv64_add_x _ _ (by
            rw [hevBaseNat]; exact p2_lt64 (Nat.le_of_lt hldEv) (Nat.lt_trans hcert60 (by decide))),
            hevBaseNat]
        refine head_wp_add rfl rfl <| p2_ld hevIdxNat hldEv hcertM <|
          head_wp_zext rfl (by decide) <|
          p2_jnz_uge rfl rfl (fun _ => head_wp_ret rfl hret0) fun hciLt => ?_
        change ((certs[cpos.toNat + 3 + kBv.toNat + evIdx.toNat]'hldEv).setWidth 64).toNat <
          ((cs[2]'hldCs2).setWidth 64).toNat at hciLt
        rw [bv_setWidth64_toNat, hnClsBv] at hciLt
        let ciRaw := certs[cpos.toNat + 3 + kBv.toNat + evIdx.toNat]'hldEv
        have hciTk : ciRaw.toNat < (offsWs.take (cs.getD 2 0#32).toNat).length :=
          (Common.cnf1_hdr_bvs hlens.2.1 hdecCs hscan).2.2.2.2.2.1.symm ▸ hciLt
        have hciOffLt : ciRaw.toNat < offsWs.length :=
          Nat.lt_of_lt_of_le hciTk (by rw [List.length_take]; exact Nat.min_le_right _ _)
        have hlk := scanClausesRel_lookup hscan hciTk
        rw [List.getElem_take] at hlk
        refine p2_ld_ws1 (bv_setWidth64_toNat ciRaw) hciOffLt hm <|
          head_wp_zext rfl (by decide) ?_
        let offBv := (offsWs[ciRaw.toNat]'hciOffLt).setWidth 64
        have hmSub : ∃ Rsub : Mem 64 → Prop,
            (array (t := i32) cnf cs ⋆ array (t := i32) (work + 131072#64) valsWs ⋆
              array (t := i32) (cert + cpos * 4#64 + 12#64) vws ⋆ Rsub) mem := by
          have h0 := ws_pull2 (T := (array (t := i32) cnf cs ⋆ array (t := i32) cert certs) ⋆ R) ▸
            sep_pull_r ▸ hm
          rw [array32_split_at cert certs (off := cpos.toNat + 3) hcpos3, ← p2_vptr_eq] at h0
          exact ⟨_, sep_sub_arrange h0⟩
        rcases hmSub with ⟨Rsub, hmSub⟩
        refine head_wp_call rfl (hSub
          (cnf, offBv, work + 131072#64, cert + cpos * 4#64 + 12#64, kBv, m, ()) mem _ X
          ⟨cs, valsWs, vws, nv, Rsub, hmSub,
            by dsimp only [offBv]; rw [bv_setWidth64_toNat]; exact hlk.2.2.1,
            by dsimp only [offBv]; rw [bv_setWidth64_toNat]; exact hlk.2.2.2.2.1,
            hscanB.2.2.2 _ hlk.2.2.2.2.2.1, hkBv6, hkVws, hmLt,
            fun t ht => by rw [hvwsGet t (Nat.lt_of_lt_of_le ht hkVws)]; exact hallVarLt t ht,
            by rw [hlens.2.2.1]; exact Nat.mul_le_mul_left 2 hnv8192,
            Nat.lt_of_le_of_lt hcs16384 (by decide), by rw [hlens.2.2.1]; decide,
            Nat.lt_of_le_of_lt (hvwsL ▸ Nat.sub_le _ _) hcert60, ?_⟩)
        intro rSub hrSub01 hsubOk
        refine p2_jnz_eq rfl rfl (fun _ => head_wp_ret rfl hret0) fun hrSubNe0 => ?_
        have hsub := hsubOk (hrSub01.elim (fun h => absurd h hrSubNe0) id)
        dsimp only [offBv] at hsub; rw [bv_setWidth64_toNat] at hsub
        have hclEnt := clauseSat_xorMask_of_subsumes hvals hlk.2.2.2.2.2.1
          (hscanB.2.2.2 _ hlk.2.2.2.2.2.1) hsub
        have hev64 : evIdx.toNat < 64 := Nat.lt_of_lt_of_le hevLt
          (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) h2kLe64)
        have hev1 : (evIdx + 1#64).toNat = evIdx.toNat + 1 :=
          p2_add1_64 (Nat.lt_trans (Nat.succ_lt_succ hev64) (by decide))
        refine head_wp_zext rfl (by decide) <| head_wp_shl rfl rfl <| head_wp_or rfl rfl <|
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hJm (evIdx + 1#64, gotMask ||| (1#64 <<< ((m.setWidth 64).toNat % 64)), ()) mem
            ⟨rfl, ?_, fun j hj hbit => ?_⟩
        · rcases hevEq with ⟨c0, hc0⟩
          refine ⟨c0, ?_⟩
          rw [hev1, parityCountBefore_succ, hmp, beq_self_eq_true, ite_eq_left rfl,
            Nat.add_right_comm, hc0]
        · rw [base_shl1_eq hmLt64,
            bit64_or_shl_getLsbD gotMask hmLt64 (Nat.lt_of_lt_of_le hj h2kLe64)] at hbit
          rcases Bool.or_eq_true_iff.mp hbit with hprev | hcur
          · exact hgotOk j hj hprev
          · exact (beq_iff_eq.mp hcur) ▸ hclEnt
      · refine head_wp_jump rfl rfl <| hJm (evIdx, gotMask, ()) mem ⟨rfl, ?_, hgotOk⟩
        rcases hevEq with ⟨c0, hc0⟩
        refine ⟨c0, ?_⟩
        rw [parityCountBefore_succ, beq_false_of_ne fun hmp => hpar (hpopIff.mpr hmp)]
        exact hc0.trans (Nat.add_zero _).symm
    · -- Post-loop 2: check `gotMask == vxg2_expected_mask64(k, rhs)`
      refine head_wp_call rfl (hMask (kBv, rhsBv, ()) mem _ X ?_)
      dsimp only [vxg2ExpectedMask64Spec]
      refine p2_jnz_ne rfl rfl (fun _ => head_wp_ret rfl hret0) fun hgotEq => ?_
      change gotMask = parityMask64 kBv.toNat (rhsBv != 0#32) at hgotEq
      have hrowEnt : XorRowEntailed F0 ⟨varList, rhsBv != 0#32⟩ :=
        xorRowEntailed_of_subsumed_parityMask64 (seen := gotMask) (hvarListL.symm ▸ hkBv1)
          (hvarListL.symm ▸ hkBv6) (by rw [hvarListL, hgotEq, BitVec.and_self])
          (by rw [hvarListL]; exact hgotOk)
      have hrbaseNat : (nXors * 8#64).toNat = 8 * nXors.toNat :=
        bv64_mul8_x nXors (Nat.lt_trans (p2_mul8_lt hnxLt (by decide : 0 < 8)) (by decide))
      have hst0 : 8 * nXors.toNat < poolWs.length :=
        hpoolL.symm ▸ p2_mul8_lt hnxLt (by decide : 0 < 8)
      have hst1 : 8 * nXors.toNat + 1 < poolWs.length :=
        hpoolL.symm ▸ p2_mul8_lt hnxLt (by decide : 1 < 8)
      have hr0 : (nXors * 8#64 + 0#64).toNat = 8 * nXors.toNat := by rw [BitVec.add_zero, hrbaseNat]
      have hr1 : (nXors * 8#64 + 1#64).toNat = 8 * nXors.toNat + 1 :=
        (p2_add1_64 (by rw [hrbaseNat]; exact Nat.lt_trans hst1 (hpoolL ▸ by decide))).trans
          (congrArg (· + 1) hrbaseNat)
      refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        p2_st_ws3 (val := kBv) rfl hr0 hst0 hm fun m0 hm0 =>
        head_wp_add rfl rfl <|
        p2_st_ws3 (val := rhsBv) rfl hr1 (by rw [List.length_set]; exact hst1) hm0 fun m1 hm1 => ?_
      obtain ⟨hpool1L, hpool1Pre, hpool1_0, hpool1_1⟩ :=
        base_pool_init (kBv := kBv) (rhsBv := rhsBv) hpoolL hnxLt
      -- Loop 3: fill `xor_pool[rbase + 2 + w]` for `w < 6`
      refine wp_loop_inv (ts := [i64])
        (fun st ml3 =>
          ∃ poolW : List (BitVec 32),
            poolW.length = 16384 ∧ st.1.toNat ≤ 6 ∧
            (∀ i < 8 * nXors.toNat, poolW.getD i 0#32 = poolWs.getD i 0#32) ∧
            poolW.getD (8 * nXors.toNat) 0#32 = kBv ∧
            poolW.getD (8 * nXors.toNat + 1) 0#32 = rhsBv ∧
            (∀ t < min st.1.toNat kBv.toNat,
              poolW.getD (8 * nXors.toNat + 2 + t) 0#32 = vws.getD t 0#32) ∧
            (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
              Vxg2WorkSlices work outWs offsWs valsWs poolW mrkWs tqWs tmpWs ⋆ R) ml3)
        (fun st _ => 6 - st.1.toNat)
        (fun J3 hJ3 => head_wp_jump rfl rfl <| hJ3 (0#64, ()) m1
          ⟨_, hpool1L, Nat.zero_le _, hpool1Pre, hpool1_0, hpool1_1,
            fun _ h => absurd h (Nat.not_lt_of_le (Nat.zero_le _)), hm1⟩)
        (fun J3 ⟨w, ⟨⟩⟩ ml3 h3 ih3 => ?_)
      rcases h3 with ⟨poolW, hpoolWL, hwLe, hpreW, h0W, h1W, hvsW, hml3⟩
      dsimp only [Blocks.get]
      refine p2_jnz_ult rfl rfl (fun hwLt => ?_) (fun hwGe => ?_)
      · change w.toNat < 6 at hwLt
        have hstW : 8 * nXors.toNat + 2 + w.toNat < poolW.length := by
          rw [hpoolWL, Nat.add_assoc]; exact p2_mul8_lt hnxLt (Nat.add_lt_add_left hwLt 2)
        have hr2 : (nXors * 8#64 + 2#64).toNat = 8 * nXors.toNat + 2 := by
          rw [bv64_add_x _ _ (by
            rw [hrbaseNat]; exact Nat.lt_trans (p2_mul8_lt hnxLt (by decide : 2 < 8)) (by decide)),
            hrbaseNat]; rfl
        have hr2w : (nXors * 8#64 + 2#64 + w).toNat = 8 * nXors.toNat + 2 + w.toNat := by
          rw [bv64_add_x _ _ (by rw [hr2]; exact Nat.lt_trans hstW (hpoolWL ▸ by decide)), hr2]
        have hw1 : (w + 1#64).toNat = w.toNat + 1 :=
          p2_add1_64 (Nat.lt_trans (Nat.succ_lt_succ hwLt) (by decide))
        refine head_wp_add rfl rfl <| head_wp_add rfl rfl <|
          head_wp_mul rfl rfl <| head_wp_add rfl rfl ?_
        refine wp_join_group (ts := [i32])
          (fun v ml' => ml' = ml3 ∧ (w.toNat < kBv.toNat → v.1 = vws.getD w.toNat 0#32))
          (fun _ ⟨valW, ⟨⟩⟩ ml' ⟨hml', hval⟩ => by
            subst hml'; dsimp only [Blocks.get]
            refine p2_st_ws3_at (val := valW) rfl (p2_addr4 hr2w) hstW hml3 fun mPw hmPw =>
              head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
            obtain ⟨hp1, hp2, hp3, hp4⟩ := base_pool_w_step hpoolWL hnxLt hwLt hpreW h0W h1W
              hvsW hval
            exact ih3 (w + 1#64, ()) mPw (hw1 ▸ p2_sub_lt hwLt)
              ⟨_, by rw [List.length_set, hpoolWL], hw1 ▸ hwLt, hp1, hp2, hp3, hw1 ▸ hp4, hmPw⟩)
          fun Jv hJv => ?_
        refine head_wp_zext rfl (by decide) <| p2_jnz_ult rfl rfl (fun hwk => ?_) (fun hwk => ?_)
        · change w.toNat < (kBv.setWidth 64).toNat at hwk; rw [bv_setWidth64_toNat] at hwk
          have hldCw : cpos.toNat + 3 + w.toNat < certs.length :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hwk _)
              (Nat.le_trans (Nat.le_add_right _ _) hcertFitK)
          refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
            p2_ld_addr (p2_vptr_addr4 cert cpos w) hldCw (sep_cert_front hml3) <|
            head_wp_jump rfl rfl <| hJv (certs[cpos.toNat + 3 + w.toNat]'hldCw, ()) ml3
              ⟨rfl, fun _ => by
                rw [getElem_eq_getD_u32 certs _ hldCw,
                  ← hvwsGet w.toNat (Nat.lt_of_lt_of_le hwk hkVws)]⟩
        · change (kBv.setWidth 64).toNat ≤ w.toNat at hwk; rw [bv_setWidth64_toNat] at hwk
          exact head_wp_jump rfl rfl <|
            hJv (0#32, ()) ml3 ⟨rfl, fun h => absurd h (Nat.not_lt.mpr hwk)⟩
      · -- Post-loop 3: unit-tail if `k == 1`
        have hwEq6 : w.toNat = 6 := p2_eq_le_nlt hwLe (Nat.not_lt.mpr hwGe)
        have hpoolOk1 := base_pool_finish hpool hnxLt hkBv6 hrhsBvNat hkVws hpoolL hpoolWL
          hpreW h0W h1W (hwEq6 ▸ hvsW) hvwsGet hallVarLt hrowEnt
        refine wp_join_group (ts := []) (fun _ m' => Q (1#64, ()) m')
          (fun _ () m' hq => head_wp_ret rfl hq) fun Jret hJret => ?_
        refine p2_jnz_eq rfl rfl (fun hkEq1 => ?_) (fun _ => head_wp_jump rfl rfl <| hJret () ml3 <|
          hQ 1#64 outWs valsWs poolW tmpWs ml3
            ⟨hlens.1, hlens.2.1, hlens.2.2.1, hpoolWL, hlens.2.2.2.2⟩
            (Or.inr (Or.inl rfl)) hvals ⟨Facc, hdecOut, hinv⟩ (fun _ => hpoolOk1)
            (fun h => absurd h (by decide)) hml3)
        change kBv = 1#32 at hkEq1
        have hk1Nat : kBv.toNat = 1 := by rw [hkEq1]; rfl
        have hv0In : 0 < vws.length := Nat.lt_of_lt_of_le (by decide : 0 < 1) (hk1Nat ▸ hkVws)
        have hv0Cert : cpos.toNat + 3 + 0 < certs.length :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 0 < 1) _)
            (Nat.le_trans (Nat.le_add_right _ _) (hk1Nat ▸ hcertFitK))
        have hv0Lt : (vws.getD 0 0#32).toNat < nv := by
          rw [hvwsGet 0 hv0In]; exact hallVarLt 0 (hk1Nat ▸ by decide)
        have hvarList1 : varList = [(vws.getD 0 0#32).toNat] := by
          dsimp only [varList]; rw [hk1Nat]
          cases hvs : vws with
          | nil => rw [hvs] at hv0In; nomatch hv0In
          | cons _ _ => rfl
        have huEnt := unit_entailed_of_xorRow (hvarList1 ▸ hrowEnt)
        refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          p2_ld_addr (p2_vptr_addr4 cert cpos 0#64) hv0Cert (sep_cert_front hml3) <|
          head_wp_shl_imm rfl rfl <| head_wp_xor rfl rfl <| head_wp_or rfl rfl <|
          head_wp_xor rfl rfl <| head_wp_zext rfl (by decide) ?_
        let v0 := certs[cpos.toNat + 3 + 0]'hv0Cert
        have hv0Eq : v0 = vws.getD 0 0#32 := by
          dsimp only [v0]; rw [getElem_eq_getD_u32 certs _ hv0Cert, hvwsGet 0 hv0In]
        let ulitBv := (v0 <<< (1 : Nat)) ||| (rhsBv ^^^ 1#32)
        have hulitNat : ulitBv.toNat = mkLit (vws.getD 0 0#32).toNat (rhsBv != 0#32) := by
          dsimp only [ulitBv]; rw [hv0Eq]
          exact bv32_lit_mkLit _ rhsBv (Nat.lt_of_lt_of_le hv0Lt hnv8192) hrhsBvNat
        have hulitLt : ulitBv.toNat < 2 * nv := hulitNat ▸ p2_mkLit_lt hv0Lt
        have hulitNegLt : (ulitBv ^^^ 1#32).toNat < 2 * nv := by
          rw [bv32_xor1_toNat]; exact xor1_lt_even hulitLt (Nat.mul_mod_right 2 nv)
        have hldNeg : (ulitBv ^^^ 1#32).toNat < valsWs.length :=
          hlens.2.2.1.symm ▸ Nat.lt_of_lt_of_le hulitNegLt (Nat.mul_le_mul_left 2 hnv8192)
        have hstUl : ulitBv.toNat < valsWs.length :=
          hlens.2.2.1.symm ▸ Nat.lt_of_lt_of_le hulitLt (Nat.mul_le_mul_left 2 hnv8192)
        have hstTmp0 : 0 < tmpWs.length := hlens.2.2.2.2.2.2.symm ▸ (by decide)
        refine p2_ld_ws2 (bv_setWidth64_toNat (ulitBv ^^^ 1#32)) hldNeg hml3 <|
          p2_jnz_ne rfl rfl (fun hnegNz => head_wp_ret rfl ?_) fun _ => ?_
        · rw [getElem_eq_getD_u32 valsWs _ hldNeg, bv32_xor1_toNat] at hnegNz
          exact hQ 2#64 outWs valsWs poolW tmpWs ml3
            ⟨hlens.1, hlens.2.1, hlens.2.2.1, hpoolWL, hlens.2.2.2.2⟩
            (Or.inr (Or.inr rfl)) hvals ⟨Facc, hdecOut, hinv⟩
            (fun h => absurd h (by decide))
            (fun _ => unsat_of_conflicting_vals hvals hulitLt (hulitNat ▸ huEnt) hnegNz) hml3
        · refine head_wp_zext rfl (by decide) <|
            p2_st_ws2 (val := 1#32) rfl (bv_setWidth64_toNat ulitBv) hstUl hml3 fun mU1 hmU1 =>
            p2_st_ws6 (val := ulitBv) (n := 0) rfl rfl hstTmp0 hmU1 fun mU2 hmU2 => ?_
          have hvals1L : (valsWs.set ulitBv.toNat 1#32).length = 16384 := by
            rw [List.length_set, hlens.2.2.1]
          have htmp1L : (tmpWs.set 0 ulitBv).length = 16384 := by
            rw [List.length_set, hlens.2.2.2.2.2.2]
          have htmp1Tk : ((tmpWs.set 0 ulitBv).take 1).map BitVec.toNat = [ulitBv.toNat] := by
            cases htw : tmpWs with
            | nil => rw [htw] at hstTmp0; nomatch hstTmp0
            | cons _ _ => rfl
          refine head_wp_call rfl (hApp (work, work + 393216#64, 1#64, ()) mU2 _ X
            ⟨outWs, tmpWs.set 0 ulitBv, nv, F0, Facc, _, ws_pull06 ▸ sep_pull_r ▸ hmU2, hlens.1,
              htmp1L.symm ▸ by decide, htmp1L.symm ▸ by decide, hdecOut, hinv,
              by rw [show (1#64).toNat = 1 from rfl, htmp1Tk]
                 intro l hl; rcases List.mem_singleton.mp hl with rfl; exact hulitLt,
              by intro α hα; rw [show (1#64).toNat = 1 from rfl, htmp1Tk]
                 exact ⟨ulitBv.toNat, List.mem_singleton_self _, hulitNat ▸ huEnt α hα⟩, ?_⟩)
          intro _ out1 mE hout1L _ hinvE hmE
          exact head_wp_jump rfl rfl <| hJret () mE <|
            hQ 1#64 out1 (valsWs.set ulitBv.toNat 1#32) poolW (tmpWs.set 0 ulitBv) mE
              ⟨hout1L, hlens.2.1, hvals1L, hpoolWL, hlens.2.2.2.2.1, hlens.2.2.2.2.2.1, htmp1L⟩
              (Or.inr (Or.inl rfl))
              (valsSound_set hvals fun α hα => hulitNat ▸ huEnt α hα) hinvE
              (fun _ => hpoolOk1) (fun h => absurd h (by decide))
              (sep_pull_r.symm ▸ ws_pull06.symm ▸ hmE)

end LeanQbe.T.Examples.Vibesat.Xor
