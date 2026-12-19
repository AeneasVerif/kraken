/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_bve_flush_units_while_connected`
(`Proofs.Eliminate.kissat_bve_flush_units_while_connected`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Limits LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 0. Pure `Nat`, `BitVec`, Separation, & Head-Step Micro-Kit -/

private theorem bfu_zext64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem bfu_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem bfu_add1_lt {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1#64).toNat = x.toNat + 1 := bfu_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)
private theorem bfu_add1_u32 {x y : BitVec 32} (h : x.toNat < y.toNat) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)]
private theorem bfu_shl1_lt63 {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx (by decide)) (by decide))]
private theorem bfu_shl1_u32 (u : BitVec 32) : (u.setWidth 64 <<< (1 : Nat)).toNat = 2 * u.toNat :=
  by rw [bfu_shl1_lt63 (bfu_zext64 u ▸ Nat.lt_trans u.isLt (by decide)), bfu_zext64]
private theorem bfu_shl1_u32_add1 (u : BitVec 32) :
    ((u.setWidth 64 <<< (1 : Nat)) + 1#64).toNat = 2 * u.toNat + 1 := by
  rw [bfu_add64 (by
    rw [bfu_shl1_u32]
    exact Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left u.isLt (by decide)) 1)
      (by decide)), bfu_shl1_u32]; rfl
private theorem bfu_u32_add2 (cr : BitVec 32) : (cr.setWidth 64 + 2#64).toNat = cr.toNat + 2 := by
  rw [bfu_add64 (bfu_zext64 cr ▸
    Nat.lt_trans (Nat.add_lt_add_right cr.isLt 2) (by decide)), bfu_zext64]; rfl
private theorem bfu_u32_add3_add (cr k : BitVec 32) :
    (cr.setWidth 64 + 3#64 + k.setWidth 64).toNat = cr.toNat + 3 + k.toNat := by
  have h1 : (cr.setWidth 64 + 3#64).toNat = cr.toNat + 3 := by
    rw [bfu_add64 (bfu_zext64 cr ▸
      Nat.lt_trans (Nat.add_lt_add_right cr.isLt 3) (by decide)), bfu_zext64]; rfl
  rw [bfu_add64 (by
    rw [h1, bfu_zext64]
    exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right cr.isLt 3) k.isLt) (by decide)),
    h1, bfu_zext64]
private theorem bfu_mul4_eq (idx : BitVec 64) : idx * 4#64 = BitVec.ofNat 64 (4 * idx.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])
private theorem bfu_sub_lt_sub {n a b : Nat} (hab : a < b) (hbn : b ≤ n) : n - b < n - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hab hbn) hab
private theorem bfu_2u1_lt {u cv mv : Nat} (hu : u < 2 * cv) (hcv : cv ≤ mv) :
    2 * u + 1 < 4 * mv := by
  have h1 : 2 * (u + 1) ≤ 2 * (2 * mv) :=
    Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.succ_le_of_lt hu) (Nat.mul_le_mul_left 2 hcv))
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * u + 1)) h1
private theorem bfu_two_mul_ne_succ (a b : Nat) : 2 * a ≠ 2 * b + 1 := fun heq => by
  have h := congrArg (· % 2) heq; rw [Nat.mul_mod_right, Nat.mul_add_mod] at h; cases h
private theorem bfu_two_mul_add1_ne {a b : Nat} (hne : a ≠ b) : 2 * a + 1 ≠ 2 * b + 1 :=
  fun heq => hne (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.succ.inj heq))
private theorem bfu_bveHeapIdx_lt {h : FullHdr} (h2 : 2048 ≤ h.scratch_cap.toNat) :
    bveHeapIdx h < h.scratch_cap.toNat := by
  unfold bveHeapIdx
  by_cases h16 : 16384 ≤ h.scratch_cap.toNat
  · rw [ite_eq_left h16]; exact Nat.lt_of_lt_of_le (by decide : 4133 < 16384) h16
  · rw [ite_eq_right h16]; exact Nat.lt_of_lt_of_le (by decide : 1059 < 2048) h2

section Sep
variable {A B C D E F G H I R : Mem 64 → Prop} {m : Mem 64}
private theorem sep_assoc_r (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h
private theorem sep_assoc_l (h : (A ⋆ (B ⋆ C)) m) : ((A ⋆ B) ⋆ C) m := (sep_assoc A B C).symm ▸ h
private theorem sep_rot2 (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem sep_rot3 (h : (A ⋆ (B ⋆ (C ⋆ R))) m) : (C ⋆ (A ⋆ (B ⋆ R))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot2) h)
private theorem sep_unrot3 (h : (C ⋆ (A ⋆ (B ⋆ R))) m) : (A ⋆ (B ⋆ (C ⋆ R))) m :=
  sep_mono_r (fun _ => sep_rot2) (sep_rot2 h)
private theorem sep_rot4 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot3) h)
private theorem sep_unrot4 (h : (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m :=
  sep_mono_r (fun _ => sep_unrot3) (sep_rot2 h)
private theorem sep_rot5 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m) :
    (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m := sep_rot2 (sep_mono_r (fun _ => sep_rot4) h)
private theorem sep_unrot5 (h : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m := sep_mono_r (fun _ => sep_unrot4) (sep_rot2 h)
private theorem sep_rot6 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ R)))))) m) :
    (F ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R)))))) m := sep_rot2 (sep_mono_r (fun _ => sep_rot5) h)
private theorem sep_unrot6 (h : (F ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R)))))) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ R)))))) m := sep_mono_r (fun _ => sep_unrot5) (sep_rot2 h)
private theorem sep_rot7 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ R))))))) m) :
    (G ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ R))))))) m := sep_rot2 (sep_mono_r (fun _ => sep_rot6) h)
private theorem sep_unrot7 (h : (G ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ R))))))) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ R))))))) m := sep_mono_r (fun _ => sep_unrot6) (sep_rot2 h)
private theorem sep_rot8 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ R)))))))) m) :
    (H ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ R)))))))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot7) h)
private theorem sep_rot9 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ (I ⋆ R))))))))) m) :
    (I ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ R))))))))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot8) h)
private theorem sep_unrot9 (h : (I ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ R))))))))) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ (I ⋆ R))))))))) m :=
  sep_mono_r (fun _ x => sep_mono_r (fun _ => sep_unrot7) (sep_rot2 x)) (sep_rot2 h)
private theorem sep_unpack4 : A ⋆ (((B ⋆ C) ⋆ D) ⋆ E) = ((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) := by
  rw [← sep_assoc A, ← sep_assoc A, ← sep_assoc A]
private theorem sep_push_r2l (h : (A ⋆ (B ⋆ (C ⋆ ((((D ⋆ E) ⋆ F) ⋆ G) ⋆ (H ⋆ R))))) m) :
    ((((((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) ⋆ F) ⋆ G) ⋆ H) ⋆ R) m := by
  rw [← sep_unpack4 (A := (A ⋆ B) ⋆ C)]
  exact sep_assoc_l (sep_assoc_l (sep_assoc_l (sep_assoc_l h)))
private theorem sep_push_l2r (h : ((((((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) ⋆ F) ⋆ G) ⋆ H) ⋆ R) m) :
    (A ⋆ (B ⋆ (C ⋆ ((((D ⋆ E) ⋆ F) ⋆ G) ⋆ (H ⋆ R))))) m := by
  rw [← sep_unpack4 (A := (A ⋆ B) ⋆ C)] at h
  exact sep_assoc_r (sep_assoc_r (sep_assoc_r (sep_assoc_r h)))
end Sep

section Cfg
variable {h h' : FullHdr}
private theorem cfg_max_vars (c : h.CfgEq h') : h'.max_vars = h.max_vars := congrArg (·.max_vars) c
private theorem cfg_arena_cap (c : h.CfgEq h') : h'.arena_cap = h.arena_cap :=
  congrArg (·.arena_cap) c
private theorem cfg_wcap (c : h.CfgEq h') : h'.wcap = h.wcap := congrArg (·.wcap) c
private theorem cfg_scratch_cap (c : h.CfgEq h') : h'.scratch_cap = h.scratch_cap :=
  congrArg (·.scratch_cap) c
private theorem cfg_watch_vec (c : h.CfgEq h') : h'.watch_vec = h.watch_vec :=
  congrArg (·.watch_vec) c
private theorem cfg_watch_stk (c : h.CfgEq h') : h'.watch_stk = h.watch_stk :=
  congrArg (·.watch_stk) c
private theorem cfg_q_stamp (c : h.CfgEq h') : h'.q_stamp = h.q_stamp := congrArg (·.q_stamp) c
private theorem cfg_score (c : h.CfgEq h') : h'.score = h.score := congrArg (·.score) c
private theorem cfg_work_stk1 (c : h.CfgEq h') : h'.work_stk1 = h.work_stk1 :=
  congrArg (·.work_stk1) c
private theorem cfg_sim_sig (c : h.CfgEq h') : h'.sim_sig = h.sim_sig := congrArg (·.sim_sig) c
private theorem cfg_work_stk2 (c : h.CfgEq h') : h'.work_stk2 = h.work_stk2 :=
  congrArg (·.work_stk2) c
end Cfg

/-! ## 0b. Noncomputable AST Shorthands, Multi-Step Head Rules, & Curried Control -/

private noncomputable abbrev eLdHdr (hp off : BitVec 64) (k : BitVec 64 → Expr Val Cont [.bool]) :
    Expr Val Cont [.bool] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm off, ())) fun p => .load i64 (.var p.fst) k

private noncomputable abbrev eStHdr (hp off : BitVec 64) (v : Arg Val i64)
    (k : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm off, ())) fun p => .store (t := i64) v (.var p.fst) k

private noncomputable abbrev eAr64 (base idx : BitVec 64)
    (k : Tup Val [i64] → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o =>
  .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) k

private noncomputable abbrev eAr32 (base : BitVec 64) (idx : BitVec 32)
    (k : Tup Val [i64] → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z => eAr64 base z.fst k

private noncomputable abbrev eShl1 (x : BitVec 64)
    (k : Tup Val [i64] → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s =>
  .let_ (Op.mk (.shl i64) (.var x, .var s.fst, ())) k

private noncomputable abbrev eShl1U32 (u : BitVec 32)
    (k : Tup Val [i64] → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.zext 32 64) (.var u, ())) fun z => eShl1 z.fst k

private noncomputable abbrev eJnzCmp (o : CmpOp) {n : Nat} (a b : Arg Val (.bits n))
    (e₁ e₂ : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.cmp o (.bits n) .bool rfl) (a, b, ())) fun c => .jnz (.var c.fst) e₁ e₂

private noncomputable abbrev eRetEq0 (hp : BitVec 64) : Expr Val Cont [.bool] :=
  eLdHdr hp 1024 fun inc =>
  .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var inc, .imm 0, ())) fun c => .ret (.var c.fst, ())

section HeadKit
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}

private theorem bfu_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (eLdHdr hp (BitVec.ofNat 64 off) k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)

private theorem bfu_st_hdr {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (eStHdr hp (BitVec.ofNat 64 off) v k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem bfu_ld_ret_eq0 {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    (hm : (Eq (h.At hp) ⋆ R) m) (hQ : Q (h.inconsistent == 0#64, ()) m) :
    wp Γ Q X (eRetEq0 hp) m :=
  bfu_ld_hdr (by decide) (FullHdr.slice_inconsistent h) hm <|
    head_wp_cmp_eq rfl rfl <| head_wp_ret rfl hQ

private theorem bfu_ld_ar {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {k : BitVec 32 → Expr Val Cont [.bool]} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (eAr64 base idx fun p => .load i32 (.var p.fst) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx * 4#64) rfl rfl <|
    wp_load_array (t := i32) (by decide)
      (show base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) by rw [bfu_mul4_eq, hn])
      hlt hm hk

private theorem bfu_ld_ar_u32 {R : Mem 64 → Prop} {base : BitVec 64} {idx : BitVec 32}
    {xs : List (BitVec 32)} {k : BitVec 32 → Expr Val Cont [.bool]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (eAr32 base idx fun p => .load i32 (.var p.fst) k) m :=
  head_wp_zext rfl (by decide) <| bfu_ld_ar (bfu_zext64 idx) hlt hm hk

private theorem bfu_ld_shl1_ar {R : Mem 64 → Prop} {base : BitVec 64} {u : BitVec 32}
    {xs : List (BitVec 32)} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hlt : 2 * u.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k ((xs[2 * u.toNat]'hlt).setWidth 64, ())) m) :
    wp Γ Q X (eShl1U32 u fun p => eAr64 base p.fst fun p2 =>
      .load i32 (.var p2.fst) fun ld => .let_ (Op.mk (.zext 32 64) (.var ld, ())) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 1) rfl (by decide) <|
    bfu_ld_ar (bfu_shl1_u32 u) hlt hm <| head_wp_zext rfl (by decide) hk

private theorem bfu_ld_shl1_add1_ar {R : Mem 64 → Prop} {base : BitVec 64} {u : BitVec 32}
    {xs : List (BitVec 32)} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hlt : 2 * u.toNat + 1 < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k ((xs[2 * u.toNat + 1]'hlt).setWidth 64, ())) m) :
    wp Γ Q X (eShl1U32 u fun p => .let_ (Op.mk (.add i64) (.var p.fst, .imm 1, ())) fun p1 =>
      eAr64 base p1.fst fun p2 => .load i32 (.var p2.fst) fun ld =>
      .let_ (Op.mk (.zext 32 64) (.var ld, ())) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 1) rfl (by decide) <| head_wp_add rfl rfl <|
    bfu_ld_ar (bfu_shl1_u32_add1 u) hlt hm <| head_wp_zext rfl (by decide) hk

private theorem bfu_st_ar {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {v : Arg Val i32} {val : BitVec 32} {k : Expr Val Cont [.bool]} (hn : idx.toNat = n)
    (hv : v.val = val) (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (eAr64 base idx fun p => .store (t := i32) v (.var p.fst) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx * 4#64) rfl rfl <|
    wp_store_array (t := i32) (by decide)
      (show base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) by rw [bfu_mul4_eq, hn])
      hlt hm (fun m' hm' => hk m' (hv ▸ hm'))

private theorem bfu_ld_ar8 {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 8)}
    {n : Nat} {k : BitVec 8 → Expr Val Cont [.bool]} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i8) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var base, .var idx, ())) fun p =>
      .load i8 (.var p.fst) k) m :=
  head_wp_add (va := base) (vb := idx) rfl rfl <|
    wp_load_array (t := i8) (by decide)
      (show base + idx = base + BitVec.ofNat 64 (1 * n) by
        congr 1; exact BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_ofNat, Nat.one_mul, ← hn, Nat.mod_eq_of_lt idx.isLt])) hlt hm hk
private theorem bfu_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (eJnzCmp .ult a b e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem bfu_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (eJnzCmp .uge a b e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem bfu_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (eJnzCmp .ne a b e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem bfu_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (eJnzCmp .eq a b e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem bfu_join0_fwd {ts : List Ty} {J0 : Cont ts} {args : Tup (Arg Val) ts}
    {entry : Tup Cont [[]] → Expr Val Cont [.bool]}
    (hentry : ∀ J : Cont [], (∀ mf, J0 (vals args) mf → J () mf) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => .jump J0 args) Blocks.nil) entry) m :=
  wp_join_group (fun _ mf => J0 (vals args) mf)
    (fun _ _ _ h => h) (fun J hJ => hentry J fun mf h => hJ () mf h)
private theorem bfu_join0_4 {b : Tup Val [] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[]] → Expr Val Cont [.bool]}
    (P : List (BitVec 32) → List (BitVec 32) → List (BitVec 64) → List (BitVec 32) → Mem 64 → Prop)
    (hb : ∀ a b0 c d m', P a b0 c d m' → wp Γ Q X (b ()) m')
    (he : ∀ J : Cont [], (∀ a b0 c d m', P a b0 c d m' → J () m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => Blocks.cons b Blocks.nil) entry) m :=
  wp_join_group (fun _ m' => ∃ a b0 c d, P a b0 c d m')
    (fun _ _ m' hx => Exists.elim hx fun a hx => Exists.elim hx fun b0 hx =>
      Exists.elim hx fun c hx => Exists.elim hx fun d h => hb a b0 c d m' h)
    (fun J hJ => he J fun a b0 c d m' h => hJ () m' ⟨a, b0, c, d, h⟩)
private theorem bfu_join_brk {b : Tup Val [i64, i64] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[i64, i64]] → Expr Val Cont [.bool]} (endv : BitVec 64)
    (P : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 32) → List (BitVec 64) → List (BitVec 32) → Mem 64 → Prop)
    (hb : ∀ qB hB flB arB wsB ws1B ssB scrB mB,
      P qB hB flB arB wsB ws1B ssB scrB mB → wp Γ Q X (b (endv, qB, ())) mB)
    (he : ∀ J : Cont [i64, i64], (∀ qB hB flB arB wsB ws1B ssB scrB mB,
      P qB hB flB arB wsB ws1B ssB scrB mB → J (endv, qB, ()) mB) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64]]) (fun _ => Blocks.cons b Blocks.nil) entry) m :=
  wp_join_group (fun xs mB => ∃ qB hB flB arB wsB ws1B ssB scrB,
      (endv, qB, ()) = xs ∧ P qB hB flB arB wsB ws1B ssB scrB mB)
    (fun _ _ mB hx => Exists.elim hx fun qB hx => Exists.elim hx fun hB hx =>
      Exists.elim hx fun flB hx => Exists.elim hx fun arB hx => Exists.elim hx fun wsB hx =>
      Exists.elim hx fun ws1B hx => Exists.elim hx fun ssB hx => Exists.elim hx fun scrB h =>
        h.1 ▸ hb qB hB flB arB wsB ws1B ssB scrB mB h.2)
    (fun J hJ => he J fun qB hB flB arB wsB ws1B ssB scrB mB h =>
      hJ (endv, qB, ()) mB ⟨qB, hB, flB, arB, wsB, ws1B, ssB, scrB, rfl, h⟩)
private theorem bfu_while_z {b : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[i64]] → Expr Val Cont [.bool]} (endN : Nat)
    (Inv : BitVec 64 → List (BitVec 32) → Mem 64 → Prop)
    (he : ∀ J : Cont [i64], (∀ z ws m', Inv z ws m' → J (z, ()) m') → wp Γ Q X (entry (J, ())) m)
    (hb : ∀ (J : Cont [i64]) z ws m', Inv z ws m' → (∀ z' ws' m'',
      endN - z'.toNat < endN - z.toNat → Inv z' ws' m'' → J (z', ()) m'') →
      wp Γ Q X (b (J, ()) (z, ())) m') :
    wp Γ Q X (.group (sig := [[i64]]) (fun Js => Blocks.cons (b Js) Blocks.nil) entry) m :=
  wp_loop_group (fun n xs m' => ∃ z ws, (z, ()) = xs ∧ endN - z.toNat = n ∧ Inv z ws m')
    (fun J _ _ m' ih hx => Exists.elim hx fun z hx => Exists.elim hx fun ws h =>
      h.1 ▸ hb J z ws m' h.2.2 fun z' ws' m'' hlt hI =>
        ih (endN - z'.toNat) (z', ()) m'' (h.2.1 ▸ hlt) ⟨z', ws', rfl, rfl, hI⟩)
    (fun J hJ => he J fun z ws m' h => hJ (endN - z.toNat) (z, ()) m' ⟨z, ws, rfl, rfl, h⟩)
private theorem bfu_while_k {b : Tup Cont [[i32]] → Tup Val [i32] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[i32]] → Expr Val Cont [.bool]} (szN : Nat)
    (Inv : BitVec 32 → List (BitVec 32) → List (BitVec 32) → List (BitVec 64) →
      List (BitVec 32) → Mem 64 → Prop)
    (he : ∀ J : Cont [i32], (∀ k fl ws1 ss scr m', Inv k fl ws1 ss scr m' → J (k, ()) m') →
      wp Γ Q X (entry (J, ())) m)
    (hb : ∀ (J : Cont [i32]) k fl ws1 ss scr m', Inv k fl ws1 ss scr m' →
      (∀ k' fl' ws1' ss' scr' m'', szN - k'.toNat < szN - k.toNat →
        Inv k' fl' ws1' ss' scr' m'' → J (k', ()) m'') → wp Γ Q X (b (J, ()) (k, ())) m') :
    wp Γ Q X (.group (sig := [[i32]]) (fun Js => Blocks.cons (b Js) Blocks.nil) entry) m :=
  wp_loop_group (fun n xs m' => ∃ k fl ws1 ss scr,
      (k, ()) = xs ∧ szN - k.toNat = n ∧ Inv k fl ws1 ss scr m')
    (fun J _ _ m' ih hx => Exists.elim hx fun k hx => Exists.elim hx fun fl hx =>
      Exists.elim hx fun ws1 hx => Exists.elim hx fun ss hx => Exists.elim hx fun scr h =>
        h.1 ▸ hb J k fl ws1 ss scr m' h.2.2 fun k' fl' ws1' ss' scr' m'' hlt hI =>
          ih (szN - k'.toNat) (k', ()) m'' (h.2.1 ▸ hlt) ⟨k', fl', ws1', ss', scr', rfl, rfl, hI⟩)
    (fun J hJ => he J fun k fl ws1 ss scr m' h =>
      hJ (szN - k.toNat) (k, ()) m' ⟨k, fl, ws1, ss, scr, rfl, rfl, h⟩)
private theorem bfu_while_mid
    {b : Tup Cont [[i64, i64]] → Tup Val [i64, i64] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[i64, i64]] → Expr Val Cont [.bool]} (endN : Nat)
    (Inv : BitVec 64 → BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 32) → List (BitVec 32) → List (BitVec 64) → List (BitVec 32) → Mem 64 → Prop)
    (he : ∀ J : Cont [i64, i64], (∀ p q hM fl ar ws ws1 ss scr m',
      Inv p q hM fl ar ws ws1 ss scr m' → J (p, q, ()) m') → wp Γ Q X (entry (J, ())) m)
    (hb : ∀ (J : Cont [i64, i64]) p q hM fl ar ws ws1 ss scr m', Inv p q hM fl ar ws ws1 ss scr m' →
      (∀ p' q' hM' fl' ar' ws' ws1' ss' scr' m'', endN - p'.toNat < endN - p.toNat →
        Inv p' q' hM' fl' ar' ws' ws1' ss' scr' m'' → J (p', q', ()) m'') →
      wp Γ Q X (b (J, ()) (p, q, ())) m') :
    wp Γ Q X (.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (b Js) Blocks.nil) entry) m :=
  wp_loop_group (fun n xs m' => ∃ p q hM fl ar ws ws1 ss scr,
      (p, q, ()) = xs ∧ endN - p.toNat = n ∧ Inv p q hM fl ar ws ws1 ss scr m')
    (fun J _ _ m' ih hx => Exists.elim hx fun p hx => Exists.elim hx fun q hx =>
      Exists.elim hx fun hM hx => Exists.elim hx fun fl hx => Exists.elim hx fun ar hx =>
      Exists.elim hx fun ws hx => Exists.elim hx fun ws1 hx => Exists.elim hx fun ss hx =>
      Exists.elim hx fun scr h => h.1 ▸ hb J p q hM fl ar ws ws1 ss scr m' h.2.2
        fun p' q' hM' fl' ar' ws' ws1' ss' scr' m'' hlt hI =>
          ih (endN - p'.toNat) (p', q', ()) m'' (h.2.1 ▸ hlt)
            ⟨p', q', hM', fl', ar', ws', ws1', ss', scr', rfl, rfl, hI⟩)
    (fun J hJ => he J fun p q hM fl ar ws ws1 ss scr m' h =>
      hJ (endN - p.toNat) (p, q, ()) m' ⟨p, q, hM, fl, ar, ws, ws1, ss, scr, rfl, rfl, h⟩)
private theorem bfu_while_outer
    {b : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[i64]] → Expr Val Cont [.bool]} (teN : Nat)
    (Inv : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → List (BitVec 64) →
      List (BitVec 32) → Mem 64 → Prop)
    (he : ∀ J : Cont [i64], (∀ ui hL fl wvec ar wstk ws1 ws2 ss scr m',
      Inv ui hL fl wvec ar wstk ws1 ws2 ss scr m' → J (ui, ()) m') → wp Γ Q X (entry (J, ())) m)
    (hb : ∀ (J : Cont [i64]) ui hL fl wvec ar wstk ws1 ws2 ss scr m',
      Inv ui hL fl wvec ar wstk ws1 ws2 ss scr m' → (∀ ui' hL' fl' wvec' ar' wstk' ws1' ws2' ss'
        scr' m'', teN - ui'.toNat < teN - ui.toNat →
        Inv ui' hL' fl' wvec' ar' wstk' ws1' ws2' ss' scr' m'' → J (ui', ()) m'') →
      wp Γ Q X (b (J, ()) (ui, ())) m') :
    wp Γ Q X (.group (sig := [[i64]]) (fun Js => Blocks.cons (b Js) Blocks.nil) entry) m :=
  wp_loop_group (fun n xs m' => ∃ ui hL fl wvec ar wstk ws1 ws2 ss scr,
      (ui, ()) = xs ∧ teN - ui.toNat = n ∧ Inv ui hL fl wvec ar wstk ws1 ws2 ss scr m')
    (fun J _ _ m' ih hx => Exists.elim hx fun ui hx => Exists.elim hx fun hL hx =>
      Exists.elim hx fun fl hx => Exists.elim hx fun wvec hx => Exists.elim hx fun ar hx =>
      Exists.elim hx fun wstk hx => Exists.elim hx fun ws1 hx => Exists.elim hx fun ws2 hx =>
      Exists.elim hx fun ss hx => Exists.elim hx fun scr h =>
        h.1 ▸ hb J ui hL fl wvec ar wstk ws1 ws2 ss scr m' h.2.2
          fun ui' hL' fl' wvec' ar' wstk' ws1' ws2' ss' scr' m'' hlt hI =>
            ih (teN - ui'.toNat) (ui', ()) m'' (h.2.1 ▸ hlt)
              ⟨ui', hL', fl', wvec', ar', wstk', ws1', ws2', ss', scr', rfl, rfl, hI⟩)
    (fun J hJ => he J fun ui hL fl wvec ar wstk ws1 ws2 ss scr m' h =>
      hJ (teN - ui.toNat) (ui, ()) m' ⟨ui, hL, fl, wvec, ar, wstk, ws1, ws2, ss, scr, rfl, rfl, h⟩)

end HeadKit

/-! ## 1. Header Frame, Contexts, Heap Layout, and Pure Invariants -/

private def FlushHdrEq (h1 hL : FullHdr) : Prop :=
  (h1.CfgEq hL ∧ hL.cur_vars = h1.cur_vars ∧ hL.arena_len = h1.arena_len ∧
   hL.wlen = h1.wlen ∧ hL.trail_end = h1.trail_end ∧ hL.propagated = h1.propagated) ∧
  (hL.cur_level = h1.cur_level ∧ hL.dense_mode = h1.dense_mode ∧
   hL.inconsistent = h1.inconsistent ∧ hL.min_clr_len = h1.min_clr_len ∧
   hL.delayed_len = h1.delayed_len ∧ hL.extend_len = h1.extend_len) ∧
  (hL.tmp_len = h1.tmp_len ∧ hL.d.cur = h1.d.cur ∧ hL.d.val = h1.d.val ∧
   hL.fuel = h1.fuel ∧ hL.first_reducible = h1.first_reducible)

private theorem flushHdrEq_refl (h1 : FullHdr) : FlushHdrEq h1 h1 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
private theorem flushHdrEq_set_arena_garbage {h1 hL : FullHdr} (heq : FlushHdrEq h1 hL)
    (v : BitVec 64) : FlushHdrEq h1 (hL.set_arena_garbage v) := heq
private theorem flushHdrEq_set_wusable {h1 hL : FullHdr} (heq : FlushHdrEq h1 hL)
    (v : BitVec 64) : FlushHdrEq h1 (hL.set_wusable v) := heq
private theorem flushHdrEq_decClauseCount {h1 hL : FullHdr} (heq : FlushHdrEq h1 hL)
    (hdr : BitVec 32) : FlushHdrEq h1 (decClauseCountHdr hL hdr) := by
  unfold decClauseCountHdr
  by_cases h1g : (hdr &&& 0x00080000#32) ≠ 0#32
  · rw [ite_eq_left h1g]; exact heq
  · rw [ite_eq_right h1g]
    by_cases h2r : (hdr &&& 0x00400000#32) ≠ 0#32
    · rw [ite_eq_left h2r]
      by_cases h3 : 0#64 < hL.num_redundant
      · rw [ite_eq_left h3]; exact heq
      · rw [ite_eq_right h3]; exact heq
    · rw [ite_eq_right h2r]
      by_cases h3 : 0#64 < hL.num_irred
      · rw [ite_eq_left h3]; exact heq
      · rw [ite_eq_right h3]; exact heq
private theorem flushHdrEq_frame {h0 h1 hL : FullHdr} {vs0 vs1 : ArrVals}
    (hfr : DensePropFrame h0 h1 vs0 vs1) (hl0 : h1.cur_level = 0#64) (heq : FlushHdrEq h1 hL) :
    BveFlushFrame h0 hL :=
  ⟨Eq.trans heq.1.1 hfr.hdr.cfg, heq.1.2.1.trans hfr.hdr.cur_vars,
   heq.1.2.2.1.trans hfr.arena_len, heq.2.1.2.2.2.1.trans hfr.hdr.min_clr_len,
   heq.2.1.2.2.2.2.1.trans hfr.hdr.delayed_len, heq.2.1.2.2.2.2.2.trans hfr.hdr.extend_len,
   heq.2.2.1.trans hfr.hdr.tmp_len, heq.2.2.2.1.trans hfr.hdr.d_cur,
   heq.2.2.2.2.1.trans hfr.hdr.d_val, heq.2.2.2.2.2.1.trans hfr.fuel,
   heq.2.1.2.1.trans hfr.dense_mode, heq.2.1.1.trans hl0,
   heq.2.2.2.2.2.2.trans hfr.first_reducible⟩
private theorem flushHdrEq_bounds {h1 hL : FullHdr} (hb : DenseHdrBounds h1)
    (heq : FlushHdrEq h1 hL) : DenseHdrBounds hL :=
  ⟨(cfg_max_vars heq.1.1).symm ▸ hb.max_vars_lt, (cfg_arena_cap heq.1.1).symm ▸ hb.arena_cap_lt,
   (cfg_wcap heq.1.1).symm ▸ hb.wcap_lt,
   heq.1.2.1.symm ▸ (cfg_max_vars heq.1.1).symm ▸ hb.cur_vars_le,
   heq.1.2.2.1.symm ▸ (cfg_arena_cap heq.1.1).symm ▸ hb.arena_len_le,
   heq.1.2.2.2.1.symm ▸ (cfg_wcap heq.1.1).symm ▸ hb.wlen_le,
   heq.1.2.2.2.2.1.symm ▸ heq.1.2.1.symm ▸ hb.trail_end_le,
   heq.1.2.2.2.2.2.symm ▸ heq.1.2.2.2.2.1.symm ▸ hb.propagated_le⟩
private theorem flushHdrEq_heapPushOk {h1 hL : FullHdr} {wvec wstk qs ws1 : List (BitVec 32)}
    {sc ss : List (BitVec 64)} (hb : DenseHdrBounds h1) (heq : FlushHdrEq h1 hL)
    (hwv : wvec.length = 4 * h1.max_vars.toNat) (hws : wstk.length = h1.wcap.toNat)
    (hqs : qs.length = h1.max_vars.toNat) (hws1 : ws1.length = 2 * h1.max_vars.toNat)
    (hsc : sc.length = h1.max_vars.toNat) (hss : ss.length = h1.max_vars.toNat) :
    BveHeapPushOk hL wvec wstk qs ws1 sc ss := by
  have hbL := flushHdrEq_bounds hb heq
  have hmv := cfg_max_vars heq.1.1; have hwc := cfg_wcap heq.1.1
  exact ⟨⟨hbL.max_vars_lt, hbL.wcap_lt, hbL.cur_vars_le, hbL.wlen_le,
    hmv.symm ▸ hwv, hwc.symm ▸ hws, hmv.symm ▸ hqs, hmv.symm ▸ hsc⟩,
   ⟨hbL.max_vars_lt, hbL.cur_vars_le, hmv.symm ▸ hws1, hmv.symm ▸ hss⟩⟩
private noncomputable abbrev flushExtraArrs : List ArrayFieldTag :=
  [.work_stk1, .work_stk2, .sim_sig, .scratch_buf]
private noncomputable abbrev bfuActiveArrs : List ArrayFieldTag :=
  [.watch_stk, .watch_vec, .arena, .flags, .values, .scratch_buf, .trail, .work_stk2,
   .q_stamp, .score, .work_stk1, .sim_sig]
private noncomputable abbrev bfuRestArrs : List ArrayFieldTag :=
  [.level, .reason, .trail_pos, .phases, .q_prev, .q_next, .heap, .pos]
private theorem bveFlushArrs_split (h : FullHdr) (vs : ArrVals) :
    ArrSet h bveFlushArrs vs = (ArrSet h densePropArrs vs ⋆ ArrSet h flushExtraArrs vs) := by
  unfold bveFlushArrs flushExtraArrs
  exact ArrSet.append h densePropArrs [.work_stk1, .work_stk2, .sim_sig, .scratch_buf] vs
private theorem bfu_arrSet_carve_R (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) :
    (ArrSet h bveFlushArrs vs ⋆ R) = (array (t := i32) h.watch_stk vs.watch_stk ⋆
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.arena vs.arena ⋆
        (array (t := i32) h.flags vs.flags ⋆ (array (t := i8) h.values vs.values ⋆
          (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ (array (t := i32) h.trail vs.trail ⋆
            (array (t := i32) h.work_stk2 vs.work_stk2 ⋆
              ((array (t := i32) h.q_stamp vs.q_stamp ⋆ array64 h.score vs.score ⋆
                array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array64 h.sim_sig vs.sim_sig) ⋆
                (ArrSet h bfuRestArrs vs ⋆ R)))))))))) := by
  have h1 := ArrSet.carve (h := h) (as := bveFlushArrs) (vs := vs) bfuActiveArrs
    (by decide) (by decide) (by decide)
  have hfilt : bveFlushArrs.filter (· ∉ bfuActiveArrs) = bfuRestArrs := by decide
  rw [hfilt] at h1; have h2 := congrArg (· ⋆ R) h1
  simpa only [bfuActiveArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h2
private def FlushMem (hp : BitVec 64) (h1 hL : FullHdr) (vs1 : ArrVals)
    (R_fix : Mem 64 → Prop) (fl wvec ar wstk ws1 ws2 scr : List (BitVec 32))
    (ss : List (BitVec 64)) : Mem 64 → Prop :=
  Eq (hL.At hp) ⋆ (array (t := i32) h1.watch_stk wstk ⋆
    (array (t := i32) h1.watch_vec wvec ⋆ (array (t := i32) h1.arena ar ⋆
      (array (t := i32) h1.flags fl ⋆ (array (t := i8) h1.values vs1.values ⋆
        (array (t := i32) h1.scratch_buf scr ⋆ (array (t := i32) h1.trail vs1.trail ⋆
          (array (t := i32) h1.work_stk2 ws2 ⋆
            ((array (t := i32) h1.q_stamp vs1.q_stamp ⋆ array64 h1.score vs1.score ⋆
              array (t := i32) h1.work_stk1 ws1 ⋆ array64 h1.sim_sig ss) ⋆ R_fix)))))))))
private def FlushPushFrame (h1 : FullHdr) (vs1 : ArrVals) (R_fix : Mem 64 → Prop)
    (fl ar scr : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i32) h1.arena ar ⋆ (array (t := i32) h1.flags fl ⋆
    (array (t := i8) h1.values vs1.values ⋆ (array (t := i32) h1.scratch_buf scr ⋆
      (array (t := i32) h1.trail vs1.trail ⋆ R_fix))))
private theorem flushMem_to_push {hp : BitVec 64} {h1 hL : FullHdr} {vs1 : ArrVals}
    {R_fix : Mem 64 → Prop} {fl wvec ar wstk ws1 ws2 scr : List (BitVec 32)}
    {ss : List (BitVec 64)} {m : Mem 64} (heq : FlushHdrEq h1 hL)
    (hm : FlushMem hp h1 hL vs1 R_fix fl wvec ar wstk ws1 ws2 scr ss m) :
    (Eq (hL.At hp) ⋆ array (t := i32) hL.watch_vec wvec ⋆
      array (t := i32) hL.watch_stk wstk ⋆ array (t := i32) hL.q_stamp vs1.q_stamp ⋆
      array64 hL.score vs1.score ⋆ array (t := i32) hL.work_stk1 ws1 ⋆
      array64 hL.sim_sig ss ⋆ bveOccFrame hL (some ws2) ⋆
      FlushPushFrame h1 vs1 R_fix fl ar scr) m := by
  dsimp only [bveOccFrame, FlushPushFrame]
  rw [cfg_watch_vec heq.1.1, cfg_watch_stk heq.1.1, cfg_q_stamp heq.1.1, cfg_score heq.1.1,
    cfg_work_stk1 heq.1.1, cfg_sim_sig heq.1.1, cfg_work_stk2 heq.1.1]
  exact sep_push_r2l (sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ h =>
    sep_rot7 (sep_rot6 h)))) (sep_mono_r (fun _ => sep_rot2) hm))
private theorem flushMem_from_push {hp : BitVec 64} {h1 hL : FullHdr} {vs1 : ArrVals}
    {R_fix : Mem 64 → Prop} {fl wvec ar wstk ws1 ws2 scr : List (BitVec 32)}
    {ss : List (BitVec 64)} {m : Mem 64} (heq : FlushHdrEq h1 hL)
    (hm : (Eq (hL.At hp) ⋆ array (t := i32) hL.watch_vec wvec ⋆
      array (t := i32) hL.watch_stk wstk ⋆ array (t := i32) hL.q_stamp vs1.q_stamp ⋆
      array64 hL.score vs1.score ⋆ array (t := i32) hL.work_stk1 ws1 ⋆
      array64 hL.sim_sig ss ⋆ bveOccFrame hL (some ws2) ⋆
      FlushPushFrame h1 vs1 R_fix fl ar scr) m) :
    FlushMem hp h1 hL vs1 R_fix fl wvec ar wstk ws1 ws2 scr ss m := by
  dsimp only [bveOccFrame, FlushPushFrame] at hm
  rw [cfg_watch_vec heq.1.1, cfg_watch_stk heq.1.1, cfg_q_stamp heq.1.1, cfg_score heq.1.1,
    cfg_work_stk1 heq.1.1, cfg_sim_sig heq.1.1, cfg_work_stk2 heq.1.1] at hm
  exact sep_mono_r (fun _ => sep_rot2) (sep_mono_r (fun _ => sep_mono_r (fun _ =>
    sep_mono_r (fun _ h => sep_unrot6 (sep_unrot7 h)))) (sep_push_l2r hm))
private def FlushScrOk (has_heap : Bool) (h : FullHdr) (scr0 scr : List (BitVec 32)) : Prop :=
  scr.length = h.scratch_cap.toNat ∧ (has_heap = false → scr = scr0) ∧
  (has_heap = true → 2048 ≤ h.scratch_cap.toNat →
    ScrFrame scr0 scr (bveHeapIdx h) (bveHeapIdx h + 1) ∧
    (scr[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
private theorem flushScrOk_init {has_heap : Bool} {h : FullHdr} {scr : List (BitVec 32)}
    (hlen : scr.length = h.scratch_cap.toNat)
    (hhi : has_heap = true → 2048 ≤ h.scratch_cap.toNat →
      (scr[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) : FlushScrOk has_heap h scr scr :=
  ⟨hlen, fun _ => rfl, fun hh h2 => ⟨⟨rfl, fun _ _ _ => rfl⟩, hhi hh h2⟩⟩
private theorem flushScrOk_set_heap {has_heap : Bool} {h : FullHdr}
    {scr0 scr : List (BitVec 32)} {hlen' : BitVec 64}
    (hok : FlushScrOk has_heap h scr0 scr) (hh : has_heap = true)
    (h2048 : 2048 ≤ h.scratch_cap.toNat) (hcv : h.cur_vars.toNat < 2 ^ 32)
    (hbd : hlen'.toNat ≤ h.cur_vars.toNat) :
    FlushScrOk has_heap h scr0 (scr.set (bveHeapIdx h) (hlen'.setWidth 32)) := by
  have hidx_lt : bveHeapIdx h < h.scratch_cap.toNat := bfu_bveHeapIdx_lt h2048
  have hscr_len : scr.length = h.scratch_cap.toNat := hok.1
  have hfr0 := (hok.2.2 hh h2048).1
  refine ⟨List.length_set.trans hscr_len, fun hf => Bool.noConfusion (hh.symm.trans hf),
    fun _ _ => ⟨⟨List.length_set.trans hfr0.1, fun i hi hor => ?_⟩, ?_⟩⟩
  · rw [List.getElem?_set_ne (hor.elim (fun h1 => Nat.ne_of_gt h1)
      (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2)))]
    exact hfr0.2 i hi hor
  · rw [List.getElem?_set_self (hscr_len.symm ▸ hidx_lt), Option.getD_some,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hbd hcv)]; exact hbd
private noncomputable def flushDpVs1 (vs1_dp vs0 : ArrVals) : ArrVals :=
  { vs1_dp with
    work_stk1 := vs0.work_stk1, work_stk2 := vs0.work_stk2, sim_sig := vs0.sim_sig,
    scratch_buf := vs0.scratch_buf, frame_trail := vs0.frame_trail }
private noncomputable def flushFinVs (vs1 : ArrVals)
    (fl wvec ar wstk ws1 ws2 : List (BitVec 32)) (ss : List (BitVec 64))
    (scr : List (BitVec 32)) : ArrVals :=
  { vs1 with
    flags := fl, watch_vec := wvec, arena := ar, watch_stk := wstk,
    work_stk1 := ws1, work_stk2 := ws2, sim_sig := ss, scratch_buf := scr }
private def FlushCoreOk (has_heap : Bool) (F_cur : List (List Nat)) (h1 : FullHdr)
    (vs1 : ArrVals) (fl ar ws1 : List (BitVec 32)) (ss : List (BitVec 64))
    (scr : List (BitVec 32)) : Prop :=
  ((fl.length = h1.max_vars.toNat ∧ ar.length = h1.arena_cap.toNat) ∧
   (ws1.length = 2 * h1.max_vars.toNat ∧ ss.length = h1.max_vars.toNat)) ∧
  ((ArenaClausesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat ar ∧
    ArenaVarsNodup h1.arena_len.toNat ar) ∧
   (Arena.arenaLargeSrchOk (arenaClauseRefs ar h1.arena_len.toNat) ar ∧
    arenaClauseRefs ar h1.arena_len.toNat = arenaClauseRefs vs1.arena h1.arena_len.toNat ∧
    FlushScrOk has_heap h1 vs1.scratch_buf scr))
private def BfuLoopCtx (Γ : Env) (h1 : FullHdr) (vs1 : ArrVals) (hidx : BitVec 32) : Prop :=
  ((Γ.Has "kissat_dec_clause_count" decClauseCountSpec ∧
    Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) ∧
   (DenseHdrBounds h1 ∧ hidx.toNat = bveHeapIdx h1)) ∧
  ((vs1.values.length = 2 * h1.max_vars.toNat ∧ vs1.trail.length = h1.max_vars.toNat) ∧
   (vs1.q_stamp.length = h1.max_vars.toNat ∧ vs1.score.length = h1.max_vars.toNat))
private def BfuPost (hp : BitVec 64) (has_heap : Bool) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    BveFlushFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' bveFlushArrs vs' →
    CoreWitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
    arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
    vs'.frame_trail = vs0.frame_trail → (has_heap = false → vs'.scratch_buf = vs0.scratch_buf) →
    (has_heap = true → 2048 ≤ h0.scratch_cap.toNat →
      ScrFrame vs0.scratch_buf vs'.scratch_buf (bveHeapIdx h0) (bveHeapIdx h0 + 1) ∧
      (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
    (ok = false → F0.Unsat) → (Eq (h'.At hp) ⋆ ArrSet h' bveFlushArrs vs' ⋆ R) m' → Q (ok, ()) m'
private def BfuExitCtx (hp : BitVec 64) (has_heap : Bool) (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 h1 : FullHdr) (vs0 vs1_dp : ArrVals) (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  let vs1 := flushDpVs1 vs1_dp vs0
  ((DensePropFrame h0 h1 vs0 vs1_dp ∧ DenseHdrBounds h1) ∧
   (ArrLensOk h1 bveFlushArrs vs1 ∧ Level0WitnessInv F0 F_cur h1 vs1)) ∧
  ((h1.dense_mode ≠ 0#64 ∧ h1.scratch_cap = h0.scratch_cap) ∧
   (bveHeapIdx h1 = bveHeapIdx h0 ∧ BfuPost hp has_heap F0 F_cur h0 vs0 R Q))

/-! ## 2. Watch-Slice Compaction, Layout, & Witness Helpers -/

private theorem flush_ent_refl (F_cur : List (List Nat)) :
    (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
  rw [CNF.entails_def]; exact fun _ h => h

private theorem flush_denseWatchesInv_shrink_slice {F_cur : List (List Nat)} {cv al wl l nsz : Nat}
    {ar ar' wvec wstk wstk' : List (BitVec 32)}
    (hw : DenseWatchesInv F_cur cv al wl ar wvec wstk)
    (hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al)
    (hl : l < 2 * cv) (h2l1 : 2 * l + 1 < wvec.length)
    (hnsz : nsz ≤ watchSize wvec l) (hnsz32 : nsz < 2 ^ 32)
    (hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstk'[idx]? = wstk[idx]?)
    (hslice : DenseWatchSliceOk F_cur cv al ar' wstk' l (watchOff wvec l) nsz) :
    DenseWatchesInv F_cur cv al wl ar'
      (wvec.set (2 * l + 1) (BitVec.ofNat 32 nsz)) wstk' := by
  let wvec' := wvec.set (2 * l + 1) (BitVec.ofNat 32 nsz)
  have hlay' : WatchStackLayout cv wl wvec' wstk' :=
    watchStackLayout_shrink_slice hw.layout hl h2l1 hnsz hnsz32 hout
      (denseWatchSliceOk_ne_sentinel hslice)
  refine ⟨hlay', fun j hj => ?_⟩
  have hoff_eq : watchOff wvec' j = watchOff wvec j := by
    unfold watchOff wvec'; rw [List.getElem?_set_ne (bfu_two_mul_ne_succ j l).symm]
  rw [hoff_eq]
  by_cases hjl : j = l
  · subst hjl
    have hsz_self : watchSize wvec' j = nsz := by
      unfold watchSize wvec'
      rw [List.getElem?_set_self h2l1, Option.getD_some, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hnsz32]
    rw [hsz_self]; exact hslice
  · have hsz_ne : watchSize wvec' j = watchSize wvec j := by
      unfold watchSize wvec'; rw [List.getElem?_set_ne (bfu_two_mul_add1_ne hjl).symm]
    rw [hsz_ne]
    refine denseWatchSliceOk_mono (flush_ent_refl F_cur) (Nat.le_refl _)
      (fun _ hr => hrefs.symm ▸ hr) (fun idx hidx => ?_) (hw.slices j hj)
    by_cases hszl : watchSize wvec l = 0
    · exact hout _ (by
        rcases Nat.lt_or_ge (watchOff wvec j + idx) (watchOff wvec l) with hlt | hge
        · exact Or.inl hlt
        · exact Or.inr (by rw [hszl, Nat.add_zero]; exact hge))
    · rcases hw.layout.disjoint j l hj hl hjl (Nat.lt_of_le_of_lt (Nat.zero_le _) hidx)
          (Nat.pos_of_ne_zero hszl) with hd | hd
      · exact hout _ (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx _) hd))
      · exact hout _ (Or.inr (Nat.le_trans hd (Nat.le_add_right _ _)))

private theorem flush_watchStackLayout_set_in_slice {cv wlen idx : Nat}
    {wvec wstk : List (BitVec 32)} {w : BitVec 32}
    (hlay : WatchStackLayout cv wlen wvec wstk) (hne : w ≠ 0xFFFFFFFF#32) :
    WatchStackLayout cv wlen wvec (wstk.set idx w) := by
  refine ⟨hlay.bounds, hlay.pos_off, hlay.disjoint, fun j hj k hk => ?_⟩
  by_cases heq : watchOff wvec j + k = idx
  · rw [heq]
    by_cases hlt : idx < wstk.length
    · rw [List.getElem?_set_self hlt]; exact fun h => hne (Option.some.inj h)
    · rw [List.getElem?_eq_none (by rw [List.length_set]; exact Nat.le_of_not_lt hlt)]
      intro h; cases h
  · rw [List.getElem?_set_ne (Ne.symm heq)]; exact hlay.no_sentinel j hj k hk

private theorem flush_arrLens_upd {h1 hL : FullHdr} {vs1 : ArrVals}
    {fl wvec ar wstk ws1 ws2 scr : List (BitVec 32)} {ss : List (BitVec 64)}
    (hcfg : h1.CfgEq hL) (hl : ArrLensOk h1 bveFlushArrs vs1)
    (hfl : fl.length = h1.max_vars.toNat) (hwv : wvec.length = 4 * h1.max_vars.toNat)
    (har : ar.length = h1.arena_cap.toNat) (hws : wstk.length = h1.wcap.toNat)
    (hws1 : ws1.length = 2 * h1.max_vars.toNat) (hws2 : ws2.length = 2 * h1.max_vars.toNat)
    (hss : ss.length = h1.max_vars.toNat) (hscr : scr.length = h1.scratch_cap.toNat) :
    ArrLensOk hL bveFlushArrs (flushFinVs vs1 fl wvec ar wstk ws1 ws2 ss scr) := fun a ha => by
  rw [expectedArrLen_congr_hdr hcfg a]
  cases a <;> first
    | exact hfl | exact hwv | exact har | exact hws
    | exact hws1 | exact hws2 | exact hss | exact hscr | exact hl _ ha

private theorem flush_coreWitness_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h1 hL : FullHdr} {vs1 : ArrVals}
    {fl wvec ar wstk ws1 ws2 scr : List (BitVec 32)} {ss : List (BitVec 64)}
    (hlw : Level0WitnessInv F0 F_cur h1 vs1) (heq : FlushHdrEq h1 hL) (hdm : h1.dense_mode ≠ 0#64)
    (ha : ArenaClausesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat ar)
    (hsrch : Arena.arenaLargeSrchOk (arenaClauseRefs ar h1.arena_len.toNat) ar)
    (hdw : DenseWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat ar wvec wstk) :
    CoreWitnessInv F0 F_cur hL (flushFinVs vs1 fl wvec ar wstk ws1 ws2 ss scr) :=
  Level0WitnessInv.toCore0
    { cur_level_zero := heq.2.1.1.trans hlw.cur_level_zero
      ext_sound := heq.1.2.1.symm ▸ hlw.ext_sound
      inconsistent_sound := heq.2.1.2.2.1.symm ▸ hlw.inconsistent_sound
      arena := heq.1.2.1.symm ▸ heq.1.2.2.1.symm ▸ ha
      watches := by
        change ModeWatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat hL.wlen.toNat
          hL.dense_mode ar wvec wstk
        rw [heq.1.2.1, heq.1.2.2.1, heq.1.2.2.2.1, heq.2.1.2.1]
        unfold ModeWatchesInv; rw [ite_eq_right hdm]; exact hdw
      trail_lits_lt := heq.1.2.1.symm ▸ heq.1.2.2.2.2.1.symm ▸ hlw.trail_lits_lt
      trail_vars_nodup := heq.1.2.2.2.2.1.symm ▸ hlw.trail_vars_nodup
      vals_domain := heq.1.2.1.symm ▸ hlw.vals_domain
      vals_neg_iff := heq.1.2.1.symm ▸ hlw.vals_neg_iff
      trail_vals_true := heq.1.2.2.2.2.1.symm ▸ hlw.trail_vals_true
      vals_lvl_zero := heq.1.2.1.symm ▸ hlw.vals_lvl_zero
      vals_level0_sound := heq.1.2.1.symm ▸ hlw.vals_level0_sound
      trail_pos_inv := heq.1.2.2.2.2.1.symm ▸ hlw.trail_pos_inv
      vals_level0_rsn_none := heq.1.2.1.symm ▸ hlw.vals_level0_rsn_none
      srch_ok := heq.1.2.2.1.symm ▸ hsrch }

private theorem flush_after_dprop {F0 : CNF Nat} {F_cur : List (List Nat)} {has_heap : Bool}
    {hp : BitVec 64} {h0 h1 : FullHdr} {vs0 vs1_dp : ArrVals} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hfr1 : DensePropFrame h0 h1 vs0 vs1_dp) (hl0_arr : ArrLensOk h0 bveFlushArrs vs0)
    (hdm0 : h0.dense_mode ≠ 0#64)
    (hhi0 : has_heap = true → 2048 ≤ h0.scratch_cap.toNat →
      (vs0.scratch_buf[bveHeapIdx h0]?.getD 0#32).toNat ≤ h0.cur_vars.toNat)
    (hdp_len1 : ArrLensOk h1 densePropArrs vs1_dp) (hlw1 : Level0WitnessInv F0 F_cur h1 vs1_dp)
    (hm1 : (Eq (h1.At hp) ⋆ ArrSet h1 densePropArrs vs1_dp ⋆
      (ArrSet h0 flushExtraArrs vs0 ⋆ R)) m1) :
    ArrLensOk h1 bveFlushArrs (flushDpVs1 vs1_dp vs0) ∧
    Level0WitnessInv F0 F_cur h1 (flushDpVs1 vs1_dp vs0) ∧
    h1.dense_mode ≠ 0#64 ∧ h1.scratch_cap = h0.scratch_cap ∧ bveHeapIdx h1 = bveHeapIdx h0 ∧
    (has_heap = true → 2048 ≤ h1.scratch_cap.toNat →
      ((flushDpVs1 vs1_dp vs0).scratch_buf[bveHeapIdx h1]?.getD 0#32).toNat ≤ h1.cur_vars.toNat) ∧
    (Eq (h1.At hp) ⋆ ArrSet h1 bveFlushArrs (flushDpVs1 vs1_dp vs0) ⋆ R) m1 := by
  have hm1_full : (Eq (h1.At hp) ⋆ ArrSet h1 bveFlushArrs (flushDpVs1 vs1_dp vs0) ⋆ R) m1 := by
    rw [bveFlushArrs_split,
      show ArrSet h1 densePropArrs (flushDpVs1 vs1_dp vs0) =
        ArrSet h1 densePropArrs vs1_dp from rfl,
      show ArrSet h1 flushExtraArrs (flushDpVs1 vs1_dp vs0) = ArrSet h0 flushExtraArrs vs0 from
        ArrSet.congr_hdr hfr1.hdr.cfg.symm]
    exact sep_assoc_l (sep_mono_r (fun _ => sep_assoc_l) (sep_assoc_r hm1))
  have hl1_arr : ArrLensOk h1 bveFlushArrs (flushDpVs1 vs1_dp vs0) := fun a ha => by
    rcases List.mem_append.mp ha with hd | hex
    · cases a <;> first | exact hdp_len1 _ hd | exact absurd hd (by decide)
    · rw [expectedArrLen_congr_hdr hfr1.hdr.cfg a]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
      rcases hex with rfl | rfl | rfl | rfl <;> exact hl0_arr _ ha
  have hsc1_eq : h1.scratch_cap = h0.scratch_cap := cfg_scratch_cap hfr1.hdr.cfg
  have hbhi_eq : bveHeapIdx h1 = bveHeapIdx h0 := by unfold bveHeapIdx; rw [hsc1_eq]
  refine ⟨hl1_arr, { hlw1 with cur_level_zero := hlw1.cur_level_zero },
    by rw [hfr1.dense_mode]; exact hdm0, hsc1_eq, hbhi_eq, fun hh h2 => ?_, hm1_full⟩
  change (vs0.scratch_buf[bveHeapIdx h1]?.getD 0#32).toNat ≤ h1.cur_vars.toNat
  rw [hbhi_eq, hfr1.hdr.cur_vars]
  exact hhi0 hh (by rw [← hsc1_eq]; exact h2)

private theorem flush_mark_garb_inv {F_cur : List (List Nat)} {cv al cr : Nat}
    {ar ar0 wstk : List (BitVec 32)} {unit p1 p2 rem1 rem2 : Nat}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar)
    (hnd : ArenaVarsNodup al ar) (hsrch : Arena.arenaLargeSrchOk (arenaClauseRefs ar al) ar)
    (hrefs : arenaClauseRefs ar al = arenaClauseRefs ar0 al)
    (hcr : cr ∈ arenaClauseRefs ar al)
    (hs1 : DenseWatchSliceOk F_cur cv al ar wstk unit p1 rem1)
    (hs2 : DenseWatchSliceOk F_cur cv al ar wstk unit p2 rem2) :
    let ar' := ar.set cr (ar[cr]?.getD 0#32 ||| 0x00080000#32)
    ar'.length = ar.length ∧ ArenaClausesInv F_cur cv al ar' ∧ ArenaVarsNodup al ar' ∧
    Arena.arenaLargeSrchOk (arenaClauseRefs ar' al) ar' ∧
    arenaClauseRefs ar' al = arenaClauseRefs ar0 al ∧
    DenseWatchSliceOk F_cur cv al ar' wstk unit p1 rem1 ∧
    DenseWatchSliceOk F_cur cv al ar' wstk unit p2 rem2 := by
  intro ar'
  obtain ⟨hrefs', ha', hnd', _, _⟩ := arenaClausesInv_markGarb hal ha hcr
  exact ⟨List.length_set, ha', hnd' hnd, arenaLargeSrchOk_markGarb hal ha hcr hsrch,
    hrefs'.trans hrefs,
    denseWatchSliceOk_mono (flush_ent_refl F_cur) (Nat.le_refl _) (fun _ h => hrefs'.symm ▸ h)
      (fun _ _ => rfl) hs1,
    denseWatchSliceOk_mono (flush_ent_refl F_cur) (Nat.le_refl _) (fun _ h => hrefs'.symm ▸ h)
      (fun _ _ => rfl) hs2⟩

private theorem flush_same_post {F_cur : List (List Nat)} {cv al wl unit off sz : Nat}
    {ar ar0 arB wvec wstk wsB : List (BitVec 32)}
    (hdwC : DenseWatchesInv F_cur cv al wl ar wvec wstk)
    (hrefsC : arenaClauseRefs ar al = arenaClauseRefs ar0 al)
    (hrefsB : arenaClauseRefs arB al = arenaClauseRefs ar0 al)
    (hunit_lt : unit < 2 * cv) (hoff : off = watchOff wvec unit) (hsz : sz = watchSize wvec unit)
    (hsz_pos : 0 < sz) (hlayB : WatchStackLayout cv wl wvec wsB)
    (houtB : ∀ idx, idx < off ∨ off + sz ≤ idx → wsB[idx]? = wstk[idx]?)
    (hprefB : DenseWatchSliceOk F_cur cv al arB wsB unit off sz) :
    DenseWatchesInv F_cur cv al wl arB wvec wsB := by
  refine ⟨hlayB, fun l hl => ?_⟩
  by_cases hlu : l = unit
  · subst hlu; rw [← hoff, ← hsz]; exact hprefB
  · refine denseWatchSliceOk_mono (flush_ent_refl F_cur) (Nat.le_refl _)
      (fun _ h => (hrefsB.trans hrefsC.symm).symm ▸ h) (fun j hj => ?_) (hdwC.slices l hl)
    rcases hdwC.layout.disjoint l unit hl hunit_lt hlu
        (Nat.lt_of_le_of_lt (Nat.zero_le _) hj) (hsz ▸ hsz_pos) with hd | hd
    · exact houtB _ (Or.inl (hoff.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hd))
    · exact houtB _ (Or.inr (hoff.symm ▸ hsz.symm ▸ Nat.le_trans hd (Nat.le_add_right _ _)))

private theorem flush_shrink_post {F_cur : List (List Nat)} {cv al wl unit : Nat}
    {offv qB endv : BitVec 64} {ar ar0 arB wvec wstk wsB wsZ : List (BitVec 32)}
    (hdwC : DenseWatchesInv F_cur cv al wl ar wvec wstk)
    (hrefsC : arenaClauseRefs ar al = arenaClauseRefs ar0 al)
    (hrefsB : arenaClauseRefs arB al = arenaClauseRefs ar0 al)
    (hunit_lt : unit < 2 * cv) (h2u1_lt : 2 * unit + 1 < wvec.length)
    (hoff_n : offv.toNat = watchOff wvec unit)
    (hend_n : endv.toNat = offv.toNat + watchSize wvec unit)
    (hq_lo : offv.toNat ≤ qB.toNat) (hq_end : qB.toNat ≤ endv.toNat) (hwc : endv.toNat < 2 ^ 32)
    (houtB : ∀ idx, idx < offv.toNat ∨ endv.toNat ≤ idx → wsB[idx]? = wstk[idx]?)
    (hpresZ : ∀ idx, idx < qB.toNat ∨ endv.toNat ≤ idx → wsZ[idx]? = wsB[idx]?)
    (hprefB : DenseWatchSliceOk F_cur cv al arB wsB unit offv.toNat (qB.toNat - offv.toNat)) :
    DenseWatchesInv F_cur cv al wl arB
      (wvec.set (2 * unit + 1) ((qB - offv).setWidth 32)) wsZ := by
  have hsub_lt : qB.toNat - offv.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hq_end hwc)
  have hnsz_eq : (qB - offv).setWidth 32 = BitVec.ofNat 32 (qB.toNat - offv.toNat) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hq_lo),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub_lt])
  have hprefZ : DenseWatchSliceOk F_cur cv al arB wsZ unit (watchOff wvec unit)
      (qB.toNat - offv.toNat) := by
    rw [← hoff_n]
    refine denseWatchSliceOk_mono (flush_ent_refl F_cur) (Nat.le_refl _) (fun _ h => h)
      (fun j hj => hpresZ _ (Or.inl ?_)) hprefB
    exact Nat.add_sub_of_le hq_lo ▸ Nat.add_lt_add_left hj offv.toNat
  have hnsz_le : qB.toNat - offv.toNat ≤ watchSize wvec unit := by
    have h1 := Nat.sub_le_sub_right (hend_n ▸ hq_end) offv.toNat
    rwa [Nat.add_sub_cancel_left] at h1
  rw [hnsz_eq]
  refine flush_denseWatchesInv_shrink_slice hdwC (hrefsB.trans hrefsC.symm) hunit_lt h2u1_lt
    hnsz_le hsub_lt (fun idx hi => ?_) hprefZ
  have hi' : idx < offv.toNat ∨ endv.toNat ≤ idx :=
    hi.imp (fun h1 => hoff_n.symm ▸ h1) (fun h2 => hend_n.symm ▸ hoff_n.symm ▸ h2)
  rw [hpresZ idx (hi'.imp (fun h1 => Nat.lt_of_lt_of_le h1 hq_lo) id), houtB idx hi']

private theorem flush_bin_step_slices {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wsM : List (BitVec 32)} {unit off q p endN : Nat} {w0 : BitVec 32}
    (hq_lo : off ≤ q) (hq_le : q ≤ p) (hq_lt : q < wsM.length)
    (houtM : ∀ idx, idx < off ∨ p ≤ idx → wsM[idx]? = wstk[idx]?)
    (hprefM : DenseWatchSliceOk F_cur cv al ar wsM unit off (q - off))
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hot_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent0 : (cnfOfClauses F_cur).EntailsClause (cnfClause [unit, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hrest : DenseWatchSliceOk F_cur cv al ar wsM unit (p + 1) (endN - (p + 1))) :
    let ws1 := wsM.set q w0
    (∀ idx, idx < off ∨ p + 1 ≤ idx → ws1[idx]? = wstk[idx]?) ∧
    DenseWatchSliceOk F_cur cv al ar ws1 unit off (q + 1 - off) ∧
    DenseWatchSliceOk F_cur cv al ar ws1 unit (p + 1) (endN - (p + 1)) := by
  intro ws1
  have hpref2 : DenseWatchSliceOk F_cur cv al ar ws1 unit off (q - off + 1) :=
    denseWatchSliceOk_append_bin
      (fun k hk => List.getElem?_set_ne
        (Nat.ne_of_gt (Nat.add_sub_of_le hq_lo ▸ Nat.add_lt_add_left hk off)))
      hprefM (by rw [Nat.add_sub_of_le hq_lo]; exact List.getElem?_set_self hq_lt)
      hbin hne hot_lt hent0
  refine ⟨fun idx hi => ?_, (Nat.succ_sub hq_lo).symm ▸ hpref2, ?_⟩
  · rw [List.getElem?_set_ne (hi.elim (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 hq_lo))
      (fun h2 => Nat.ne_of_lt (Nat.lt_of_le_of_lt hq_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self p)
        h2))))]
    exact houtM idx (hi.imp id (fun h2 => Nat.le_of_succ_le h2))
  · exact denseWatchSliceOk_mono (flush_ent_refl F_cur) (Nat.le_refl _) (fun _ h => h)
      (fun j _ => List.getElem?_set_ne (Nat.ne_of_lt
        (Nat.lt_of_le_of_lt hq_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self p)
          (Nat.le_add_right _ j))))) hrest

private theorem flush_mid_bin_inv {F_cur : List (List Nat)} {cv al unit p endN : Nat}
    {ar ws : List (BitVec 32)} (hp_lt : p < endN) (hp_ws : p < ws.length)
    (hbin : (ws[p] &&& 0x80000000#32) ≠ 0#32)
    (hsuf : DenseWatchSliceOk F_cur cv al ar ws unit p (endN - p)) :
    ws[p] ≠ 0xFFFFFFFF#32 ∧ (ws[p] &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [unit, (ws[p] &&& 0x7FFFFFFF#32).toNat]) ∧
    DenseWatchSliceOk F_cur cv al ar ws unit (p + 1) (endN - (p + 1)) := by
  generalize hrem_eq : endN - p = rem at hsuf
  cases hsuf with
  | empty => exact absurd hrem_eq (Nat.ne_of_gt (Nat.sub_pos_of_lt hp_lt))
  | @occ _ _ _ _ hp0 _ hnb _ _ _ _ =>
    rw [List.getElem?_eq_getElem hp_ws] at hp0
    have := Option.some.inj hp0; subst this; exact absurd hnb hbin
  | @bin _ rem1 w0 hp0 _ hne0 hot_lt hent0 hrest =>
    rw [List.getElem?_eq_getElem hp_ws] at hp0
    have := Option.some.inj hp0; subst this
    have hrem1 : endN - (p + 1) = rem1 := by rw [← Nat.sub_sub, hrem_eq, Nat.add_sub_cancel]
    exact ⟨hne0, hot_lt, hent0, hrem1.symm ▸ hrest⟩

private theorem flush_mid_occ_inv {F_cur : List (List Nat)} {cv al unit p endN : Nat}
    {ar ws : List (BitVec 32)} (hp_lt : p < endN) (hp_ws : p < ws.length)
    (hnb0 : (ws[p] &&& 0x80000000#32) = 0#32)
    (hsuf : DenseWatchSliceOk F_cur cv al ar ws unit p (endN - p)) :
    ∃ cr, p + 2 ≤ endN ∧ ws[p + 1]? = some cr ∧ cr.toNat ∈ arenaClauseRefs ar al ∧
      DenseWatchSliceOk F_cur cv al ar ws unit (p + 2) (endN - (p + 2)) := by
  generalize hrem_eq : endN - p = rem at hsuf
  cases hsuf with
  | empty => exact absurd hrem_eq (Nat.ne_of_gt (Nat.sub_pos_of_lt hp_lt))
  | @bin _ _ _ hp0 hbin _ _ _ _ =>
    rw [List.getElem?_eq_getElem hp_ws] at hp0
    have := Option.some.inj hp0; subst this; exact absurd hnb0 hbin
  | @occ _ rem2 _ cr _ hp1 _ _ _ href hrest =>
    have h2 : p + 2 ≤ endN := by
      have h1 : 2 ≤ endN - p := hrem_eq ▸ Nat.le_add_left 2 rem2
      have h2' := Nat.add_le_add_left h1 p
      rwa [Nat.add_sub_of_le (Nat.le_of_lt hp_lt)] at h2'
    have hrem2 : endN - (p + 2) = rem2 := by rw [← Nat.sub_sub, hrem_eq, Nat.add_sub_cancel]
    exact ⟨cr, h2, hp1, href, hrem2.symm ▸ hrest⟩

private theorem flush_finish_post {F0 : CNF Nat} {F_cur : List (List Nat)} {has_heap : Bool}
    {hp : BitVec 64} {h0 h1 hL : FullHdr} {vs0 vs1_dp : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [.bool]}
    {fl wvec ar wstk ws1 ws2 scr : List (BitVec 32)} {ss : List (BitVec 64)} {mC : Mem 64}
    (hex : BfuExitCtx hp has_heap F0 F_cur h0 h1 vs0 vs1_dp R Q) (heq : FlushHdrEq h1 hL)
    (hwv_l : wvec.length = 4 * h1.max_vars.toNat) (hws_l : wstk.length = h1.wcap.toNat)
    (hws2_l : ws2.length = 2 * h1.max_vars.toNat)
    (hcoreC : FlushCoreOk has_heap F_cur h1 (flushDpVs1 vs1_dp vs0) fl ar ws1 ss scr)
    (hdwC : DenseWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat ar wvec wstk)
    (hmC : FlushMem hp h1 hL (flushDpVs1 vs1_dp vs0)
      (ArrSet h1 bfuRestArrs (flushDpVs1 vs1_dp vs0) ⋆ R) fl wvec ar wstk ws1 ws2 scr ss mC) :
    Q (hL.inconsistent == 0#64, ()) mC := by
  let vs1 := flushDpVs1 vs1_dp vs0
  let vsF := flushFinVs vs1 fl wvec ar wstk ws1 ws2 ss scr
  have hmFin : (Eq (hL.At hp) ⋆ ArrSet hL bveFlushArrs vsF ⋆ R) mC :=
    sep_assoc_l (by
      rw [ArrSet.congr_hdr heq.1.1.symm, bfu_arrSet_carve_R,
        show ArrSet h1 bfuRestArrs vsF = ArrSet h1 bfuRestArrs vs1 from rfl]
      exact hmC)
  have hcwF : CoreWitnessInv F0 F_cur hL vsF :=
    flush_coreWitness_upd hex.1.2.2 heq hex.2.1.1 hcoreC.2.1.1 hcoreC.2.2.1 hdwC
  have hbhiL : bveHeapIdx hL = bveHeapIdx h1 := by
    unfold bveHeapIdx; rw [cfg_scratch_cap heq.1.1]
  refine hex.2.2.2 (hL.inconsistent == 0#64) hL vsF mC
    (flushHdrEq_frame hex.1.1.1 hex.1.2.2.cur_level_zero heq) (flushHdrEq_bounds hex.1.1.2 heq)
    (flush_arrLens_upd heq.1.1 hex.1.2.1 hcoreC.1.1.1 hwv_l hcoreC.1.1.2 hws_l hcoreC.1.2.1
      hws2_l hcoreC.1.2.2 hcoreC.2.2.2.2.1)
    hcwF (heq.1.2.2.1.symm ▸ hcoreC.2.1.2)
    (heq.1.2.2.1.symm ▸ (hcoreC.2.2.2.1.trans hex.1.1.1.arena_refs)) rfl
    (fun hf => hcoreC.2.2.2.2.2.1 hf)
    (fun hh h2 => by
      have hokS := hcoreC.2.2.2.2.2.2 hh (by rw [hex.2.1.2]; exact h2)
      exact ⟨by rw [← hex.2.2.1]; exact hokS.1,
        by change (scr[bveHeapIdx hL]?.getD 0#32).toNat ≤ hL.cur_vars.toNat
           rw [hbhiL, heq.1.2.1]; exact hokS.2⟩)
    (fun hf => coreWitnessInv_inconsistent_unsat hcwF fun heq0 => by rw [heq0] at hf; cases hf)
    hmFin

/-! ## 3. Bottom-Up Structured AST Shorthands & Leaf/Sub-Loop WP Lemmas -/

private noncomputable abbrev eHeapPush (hp scr_p : BitVec 64) (hidx v : BitVec 32) (J : Cont []) :
    Expr Val Cont [.bool] :=
  eAr32 scr_p hidx fun p2 => eAr32 scr_p hidx fun p5 => .load i32 (.var p5.fst) fun ld =>
  .let_ (Op.mk (.zext 32 64) (.var ld, ())) fun p6 =>
  .call (as := [i64, i64, i32]) (bs := [i64]) "kissat_elim_heap_push"
    (.var hp, .var p6.fst, .var v, ()) fun p7 =>
  .let_ (Op.mk (.trunc 64 32) (.var p7.fst, ())) fun p8 =>
  .store (t := i32) (.var p8.fst) (.var p2.fst) (.jump J ())

private noncomputable abbrev eMaybeHeapPush (hp : BitVec 64) (has_heap : Bool)
    (kPush : Expr Val Cont [.bool]) (J : Cont []) : Expr Val Cont [.bool] :=
  .jnz (.var has_heap)
    (eLdHdr hp 928 fun ld => eJnzCmp .uge (.var ld) (.imm 2048) kPush (.jump J ())) (.jump J ())

private noncomputable abbrev eCheckActive (fl_p vals_p cv : BitVec 64) (v : BitVec 32)
    (kTrue : Tup Cont [[]] → Expr Val Cont [.bool]) (J : Cont []) : Expr Val Cont [.bool] :=
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump J ()) Blocks.nil) fun Js =>
  .let_ (Op.mk (.zext 32 64) (.var v, ())) fun p0 =>
  eJnzCmp .ult (.var p0.fst) (.var cv)
    (eAr32 fl_p v fun p4 => .load i32 (.var p4.fst) fun ld1 =>
     .let_ (Op.mk (.and i32) (.var ld1, .imm 1, ())) fun p5 =>
     eJnzCmp .ne (.var p5.fst) (.imm 0)
       (eAr32 fl_p v fun p9 => .load i32 (.var p9.fst) fun ld2 =>
        .let_ (Op.mk (.and i32) (.var ld2, .imm 2, ())) fun p10 =>
        eJnzCmp .eq (.var p10.fst) (.imm 0)
          (eShl1U32 v fun p14 =>
           .let_ (Op.mk (.add i64) (.var vals_p, .var p14.fst, ())) fun p15 =>
           .load i8 (.var p15.fst) fun ld3 =>
           .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun p16 =>
           .let_ (Op.mk (.sext 8 32) (.var ld3, ())) fun p17 =>
           .let_ (Op.mk (.sext 8 32) (.var p16.fst, ())) fun p18 =>
           eJnzCmp .eq (.var p17.fst) (.var p18.fst) (kTrue Js) (.jump Js.fst ()))
          (.jump Js.fst ()))
       (.jump Js.fst ()))
    (.jump Js.fst ())

private noncomputable abbrev eBinPush (hp fl_p vals_p scr_p cv : BitVec 64) (has_heap : Bool)
    (hidx w0 : BitVec 32) (J : Cont []) : Expr Val Cont [.bool] :=
  eMaybeHeapPush hp has_heap
    (.let_ (Op.mk (.and i32) (.var w0, .imm 2147483647, ())) fun p51 =>
     .let_ (Op.mk (.lshr i32) (.var p51.fst, .imm 1, ())) fun p52 =>
     eCheckActive fl_p vals_p cv p52.fst (fun Js => eHeapPush hp scr_p hidx p52.fst Js.fst) J) J

private noncomputable abbrev eKFlagPush (hp fl_p scr_p : BitVec 64) (has_heap : Bool)
    (hidx uv hdr : BitVec 32) (JsA : Cont []) : Expr Val Cont [.bool] :=
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump JsA ()) Blocks.nil) fun JsP =>
    eMaybeHeapPush hp has_heap (eHeapPush hp scr_p hidx uv JsP.fst) JsP.fst) Blocks.nil) fun JsF =>
  .let_ (Op.mk (.and i32) (.var hdr, .imm 4194304, ())) fun p =>
  eJnzCmp .eq (.var p.fst) (.imm 0)
    (eAr32 fl_p uv fun p => eAr32 fl_p uv fun p88 => .load i32 (.var p88.fst) fun ld =>
     .let_ (Op.mk (.or i32) (.var ld, .imm 16, ())) fun p89 =>
     .store (t := i32) (.var p89.fst) (.var p.fst) (.jump JsF.fst ())) (.jump JsF.fst ())

private noncomputable abbrev eKLoop (hp ar_p fl_p vals_p scr_p cv : BitVec 64) (has_heap : Bool)
    (hidx cr sz unit hdr : BitVec 32) (J : Cont []) : Expr Val Cont [.bool] :=
  .group (sig := [[i32]]) (fun Js_2 => Blocks.cons (fun p56 =>
    eJnzCmp .ult (.var p56.fst) (.var sz)
      (.let_ (Op.mk (.zext 32 64) (.var cr, ())) fun p58 =>
       .let_ (Op.mk (.add i64) (.var p58.fst, .imm 3, ())) fun p59 =>
       .let_ (Op.mk (.zext 32 64) (.var p56.fst, ())) fun p60 =>
       .let_ (Op.mk (.add i64) (.var p59.fst, .var p60.fst, ())) fun p61 =>
       eAr64 ar_p p61.fst fun p63 => .load i32 (.var p63.fst) fun ld18 =>
       .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
         .let_ (Op.mk (.add i32) (.var p56.fst, .imm 1, ())) fun p =>
         .jump Js_2.fst (.var p.fst, ())) Blocks.nil) fun Js =>
       eJnzCmp .ne (.var ld18) (.var unit)
         (.let_ (Op.mk (.lshr i32) (.var ld18, .imm 1, ())) fun p65 =>
          eCheckActive fl_p vals_p cv p65.fst
            (fun JsA => eKFlagPush hp fl_p scr_p has_heap hidx p65.fst hdr JsA.fst) Js.fst)
         (.jump Js.fst ()))
      (.jump J ())) Blocks.nil) fun Js => .jump Js.fst (.imm 0, ())

private noncomputable abbrev eLargeGarb (hp ar_p fl_p vals_p scr_p cv : BitVec 64)
    (has_heap : Bool) (hidx cr unit hdr : BitVec 32) (p2 q : BitVec 64) (JM : Cont [i64, i64]) :
    Expr Val Cont [.bool] :=
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    .jump JM (.var p2, .var q, ())) Blocks.nil) fun J =>
  .let_ (Op.mk (.and i32) (.var hdr, .imm 524288, ())) fun p =>
  eJnzCmp .eq (.var p.fst) (.imm 0)
    (.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count" (.var hp, .var hdr, ()) fun _ =>
     .let_ (Op.mk (.zext 32 64) (.var cr, ())) fun p43 =>
     .let_ (Op.mk (.add i64) (.var p43.fst, .imm 2, ())) fun p44 =>
     eAr64 ar_p p44.fst fun p46 => .load i32 (.var p46.fst) fun ld16 =>
     eAr32 ar_p cr fun p49 =>
     .let_ (Op.mk (.or i32) (.var hdr, .imm 524288, ())) fun p50 =>
     .store (t := i32) (.var p50.fst) (.var p49.fst)
       (eLdHdr hp 472 fun ld17 =>
        .let_ (Op.mk (.add i64) (.var ld17, .imm 3, ())) fun p52 =>
        .let_ (Op.mk (.zext 32 64) (.var ld16, ())) fun p53 =>
        .let_ (Op.mk (.add i64) (.var p52.fst, .var p53.fst, ())) fun p54 =>
        eStHdr hp 472 (.var p54.fst)
          (eKLoop hp ar_p fl_p vals_p scr_p cv has_heap hidx cr ld16 unit hdr J.fst)))
    (.jump J.fst ())

private noncomputable abbrev eMidLoop (hp wstk_p ar_p fl_p vals_p scr_p cv offv endv : BitVec 64)
    (has_heap : Bool) (hidx unit : BitVec 32) (Jbrk : Cont [i64, i64]) :
    Expr Val Cont [.bool] :=
  .group (sig := [[i64, i64]]) (fun Js_1 => Blocks.cons (fun p39 =>
    eJnzCmp .ult (.var p39.fst) (.var endv)
      (eAr64 wstk_p p39.fst fun p42 => .load i32 (.var p42.fst) fun ld13 =>
       .let_ (Op.mk (.add i64) (.var p39.fst, .imm 1, ())) fun p43 =>
       .let_ (Op.mk (.and i32) (.var ld13, .imm 2147483648, ())) fun p44 =>
       eJnzCmp .ne (.var p44.fst) (.imm 0)
         (eAr64 wstk_p p39.snd.fst fun p47 => .store (t := i32) (.var ld13) (.var p47.fst)
            (.let_ (Op.mk (.add i64) (.var p39.snd.fst, .imm 1, ())) fun p48 =>
             .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
               .jump Js_1.fst (.var p43.fst, .var p48.fst, ())) Blocks.nil) fun Js =>
             eBinPush hp fl_p vals_p scr_p cv has_heap hidx ld13 Js.fst))
         (eJnzCmp .uge (.var p43.fst) (.var endv) (.jump Jbrk (.var p43.fst, .var p39.snd.fst, ()))
            (eAr64 wstk_p p43.fst fun p48 => .load i32 (.var p48.fst) fun ld14 =>
             .let_ (Op.mk (.add i64) (.var p43.fst, .imm 1, ())) fun p49 =>
             eAr32 ar_p ld14 fun p52 => .load i32 (.var p52.fst) fun ld15 =>
             eLargeGarb hp ar_p fl_p vals_p scr_p cv has_heap hidx ld14 unit ld15
               p49.fst p39.snd.fst Js_1.fst)))
      (.jump Jbrk (.var p39.fst, .var p39.snd.fst, ()))) Blocks.nil)
    fun Js => .jump Js.fst (.var offv, .var offv, ())

private noncomputable abbrev ePostMid (hp wvec_p wstk_p offv endv qB ui1 : BitVec 64)
    (unit : BitVec 32) (JO : Cont [i64]) : Expr Val Cont [.bool] :=
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump JO (.var ui1, ())) Blocks.nil) fun J =>
  eJnzCmp .ne (.var qB) (.var endv)
    (.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
      eJnzCmp .ult (.var p.fst) (.var endv)
        (eAr64 wstk_p p.fst fun p3 => .store (t := i32) (.imm 4294967295) (.var p3.fst)
           (.let_ (Op.mk (.add i64) (.var p.fst, .imm 1, ())) fun p4 =>
            .jump Js.fst (.var p4.fst, ())))
        (eShl1U32 unit fun p4 => .let_ (Op.mk (.add i64) (.var p4.fst, .imm 1, ())) fun p5 =>
         eAr64 wvec_p p5.fst fun p7 =>
         .let_ (Op.mk (.sub i64) (.var qB, .var offv, ())) fun p8 =>
         .let_ (Op.mk (.trunc 64 32) (.var p8.fst, ())) fun p9 =>
         .store (t := i32) (.var p9.fst) (.var p7.fst)
           (eLdHdr hp 464 fun ld => .let_ (Op.mk (.sub i64) (.var endv, .var qB, ())) fun p11 =>
            .let_ (Op.mk (.add i64) (.var ld, .var p11.fst, ())) fun p12 =>
            eStHdr hp 464 (.var p12.fst)
              (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump J.fst ())
                Blocks.nil) fun Js2 =>
               eLdHdr hp 1136 fun ld2 => eJnzCmp .eq (.var ld2) (.imm 1)
                 (eLdHdr hp 856 fun ld3 => eAr32 ld3 unit fun p19 =>
                  .let_ (Op.mk (.sub i64) (.var qB, .var offv, ())) fun p20 =>
                  .let_ (Op.mk (.trunc 64 32) (.var p20.fst, ())) fun p21 =>
                  .store (t := i32) (.var p21.fst) (.var p19.fst) (.jump Js2.fst ()))
                 (.jump Js2.fst ()))))) Blocks.nil) fun Js => .jump Js.fst (.var qB, ()))
    (.jump J.fst ())

private noncomputable abbrev eOuterLoop (hp trl_p wvec_p wstk_p ar_p fl_p vals_p scr_p cv prop0
    qend : BitVec 64) (has_heap : Bool) (hidx : BitVec 32) : Expr Val Cont [.bool] :=
  .group (sig := [[i64]]) (fun Js => Blocks.cons (fun p15 =>
    eJnzCmp .ult (.var p15.fst) (.var qend)
      (eAr64 trl_p p15.fst fun p18 => .load i32 (.var p18.fst) fun unit =>
       .let_ (Op.mk (.add i64) (.var p15.fst, .imm 1, ())) fun ui1 =>
       .let_ (Op.mk (.zext 32 64) (.var unit, ())) fun p20 =>
       eShl1 cv fun p22 => eJnzCmp .uge (.var p20.fst) (.var p22.fst)
         (.jump Js.fst (.var ui1.fst, ()))
         (eShl1U32 unit fun p26 => eAr64 wvec_p p26.fst fun p28 =>
          .load i32 (.var p28.fst) fun off32 =>
          .let_ (Op.mk (.zext 32 64) (.var off32, ())) fun off =>
          eShl1U32 unit fun p32 => .let_ (Op.mk (.add i64) (.var p32.fst, .imm 1, ())) fun p33 =>
          eAr64 wvec_p p33.fst fun p35 => .load i32 (.var p35.fst) fun sz32 =>
          .let_ (Op.mk (.zext 32 64) (.var sz32, ())) fun sz =>
          .let_ (Op.mk (.add i64) (.var off.fst, .var sz.fst, ())) fun endBv =>
          eJnzCmp .eq (.var off.fst) (.var endBv.fst) (.jump Js.fst (.var ui1.fst, ()))
            (.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p39 =>
              ePostMid hp wvec_p wstk_p off.fst endBv.fst p39.snd.fst ui1.fst unit Js.fst)
              Blocks.nil) fun Jb =>
             eMidLoop hp wstk_p ar_p fl_p vals_p scr_p cv off.fst endBv.fst
               has_heap hidx unit Jb.fst)))
      (eRetEq0 hp)) Blocks.nil) fun Js => .jump Js.fst (.var prop0, ())

private theorem bfu_check_active_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {fl_p vals_p cv : BitVec 64} {v : BitVec 32} {fl : List (BitVec 32)} {vals : List (BitVec 8)}
    {R : Mem 64 → Prop} {m : Mem 64} {kTrue : Tup Cont [[]] → Expr Val Cont [.bool]} {J : Cont []}
    (hcv_le : cv.toNat ≤ fl.length) (hva_l : vals.length = 2 * fl.length)
    (hm : (array (t := i32) fl_p fl ⋆ (array (t := i8) vals_p vals ⋆ R)) m) (hSkip : J () m)
    (hTrue : v.toNat < cv.toNat → ∀ Js : Cont [], (∀ mf, J () mf → Js () mf) →
      wp Γ Q X (kTrue (Js, ())) m) :
    wp Γ Q X (eCheckActive fl_p vals_p cv v kTrue J) m :=
  bfu_join0_fwd fun Js hJs =>
    head_wp_zext rfl (by decide) <| bfu_jnz_ult rfl rfl
      (fun hv_raw =>
        have hv_lt : v.toNat < cv.toNat := bfu_zext64 v ▸ hv_raw
        have hv_fl : v.toNat < fl.length := Nat.lt_of_lt_of_le hv_lt hcv_le
        have h2v_va : 2 * v.toNat < vals.length :=
          hva_l.symm ▸ Nat.mul_lt_mul_of_pos_left hv_fl (by decide)
        bfu_ld_ar_u32 hv_fl hm <| head_wp_and rfl rfl <|
          bfu_jnz_ne rfl rfl
            (fun _ => bfu_ld_ar_u32 hv_fl hm <| head_wp_and rfl rfl <|
              bfu_jnz_eq rfl rfl
                (fun _ => head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
                  head_wp_shl_imm (c := 1) rfl (by decide) <|
                  bfu_ld_ar8 (bfu_shl1_u32 v) h2v_va (sep_rot2 hm) <|
                  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
                  head_wp_sext rfl (by decide) <|
                  bfu_jnz_eq rfl rfl (fun _ => hTrue hv_lt Js hJs)
                    (fun _ => head_wp_jump rfl rfl (hJs m hSkip)))
                (fun _ => head_wp_jump rfl rfl (hJs m hSkip)))
            (fun _ => head_wp_jump rfl rfl (hJs m hSkip)))
      (fun _ => head_wp_jump rfl rfl (hJs m hSkip))

private theorem bfu_maybe_heap_push_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {has_heap : Bool} {h1 hL : FullHdr} {R : Mem 64 → Prop}
    {kPush : Expr Val Cont [.bool]} {J : Cont []}
    (heqL : FlushHdrEq h1 hL) (hm : (Eq (hL.At hp) ⋆ R) m) (hSkip : J () m)
    (hPush : has_heap = true → 2048 ≤ h1.scratch_cap.toNat → wp Γ Q X kPush m) :
    wp Γ Q X (eMaybeHeapPush hp has_heap kPush J) m :=
  head_wp_jnz (vc := has_heap) rfl
    (fun hhh => bfu_ld_hdr (by decide) (FullHdr.slice_scratch_cap hL) hm <|
      bfu_jnz_uge (va := hL.scratch_cap) (vb := 2048#64) rfl rfl
        (fun h2048 => hPush hhh (cfg_scratch_cap heqL.1.1 ▸ h2048))
        (fun _ => head_wp_jump rfl rfl hSkip))
    (fun _ => head_wp_jump rfl rfl hSkip)

section LoopPhases
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {hp : BitVec 64} {has_heap : Bool}
  {F_cur : List (List Nat)} {h1 : FullHdr} {vs1 : ArrVals} {R_fix : Mem 64 → Prop}
  {hidx : BitVec 32}

private theorem bfu_heap_push_call_wp {hL : FullHdr} {v : BitVec 32}
    {fl wvec ar ws ws1 ws2 scr : List (BitVec 32)} {ss : List (BitVec 64)} {m0 : Mem 64}
    {J : Cont []} (hc : BfuLoopCtx Γ h1 vs1 hidx) (heqL : FlushHdrEq h1 hL)
    (hhh : has_heap = true) (h2048 : 2048 ≤ h1.scratch_cap.toNat)
    (hwv_l : wvec.length = 4 * h1.max_vars.toNat) (hws : ws.length = h1.wcap.toNat)
    (hws1 : ws1.length = 2 * h1.max_vars.toNat) (hws2 : ws2.length = 2 * h1.max_vars.toNat)
    (hss : ss.length = h1.max_vars.toNat)
    (hlay : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat wvec ws)
    (hscr : FlushScrOk has_heap h1 vs1.scratch_buf scr)
    (hm0 : FlushMem hp h1 hL vs1 R_fix fl wvec ar ws ws1 ws2 scr ss m0)
    (hCont : ∀ ws1' ss' scr' m',
      ws1'.length = 2 * h1.max_vars.toNat → ss'.length = h1.max_vars.toNat →
      FlushScrOk has_heap h1 vs1.scratch_buf scr' →
      FlushMem hp h1 hL vs1 R_fix fl wvec ar ws ws1' ws2 scr' ss' m' → J () m') :
    wp Γ Q X (eHeapPush hp h1.scratch_buf hidx v J) m0 := by
  have hb1 := hc.1.2.1; have hhidx := hc.1.2.2
  have hidx_lt : hidx.toNat < scr.length := hscr.1.symm ▸ hhidx.symm ▸ bfu_bveHeapIdx_lt h2048
  have hcv32 : h1.cur_vars.toNat < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hb1.cur_vars_le hb1.max_vars_lt)
      (by decide : 2 * dimacsBound < 2 ^ 32)
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    bfu_ld_ar_u32 hidx_lt (sep_rot7 hm0) <| head_wp_zext rfl (by decide) <|
    head_wp_call rfl (hc.1.1.2 _ _ _ X ?_)
  dsimp only [elimHeapPushSpec, vals, Arg.val]
  have hmv := cfg_max_vars heqL.1.1
  refine ⟨hL, wvec, ws, vs1.q_stamp, ws1, vs1.score, ss, some ws2,
    FlushPushFrame h1 vs1 R_fix fl ar scr,
    flushHdrEq_heapPushOk hb1 heqL hwv_l hws hc.2.2.1 hws1 hc.2.2.2 hss,
    by dsimp only [BveOccOk]; rw [hmv]; exact hws2,
    heqL.1.2.1.symm ▸ heqL.1.2.2.2.1.symm ▸ hlay,
    flushMem_to_push heqL hm0, fun hlen' ws1' ss' m2 hws1' hss' hbd hm2 => ?_⟩
  have hbd' : hlen'.toNat ≤ h1.cur_vars.toNat := by
    have hbd1 : hlen'.toNat ≤ hL.cur_vars.toNat := by
      apply hbd; rw [bfu_zext64, heqL.1.2.1]
      have hok0 := (hscr.2.2 hhh h2048).2
      rw [← hhidx, List.getElem?_eq_getElem hidx_lt, Option.getD_some] at hok0
      exact hok0
    rwa [heqL.1.2.1] at hbd1
  refine head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i32) (by decide)
      (show h1.scratch_buf + hidx.setWidth 64 * 4#64 =
        h1.scratch_buf + BitVec.ofNat 64 (4 * hidx.toNat) by rw [bfu_mul4_eq, bfu_zext64])
      hidx_lt (sep_rot7 (flushMem_from_push heqL hm2)) fun m3 hm3 =>
      head_wp_jump rfl rfl (hCont ws1' ss' (scr.set hidx.toNat (hlen'.setWidth 32)) m3
        (hmv ▸ hws1') (hmv ▸ hss')
        (hhidx.symm ▸ flushScrOk_set_heap hscr hhh h2048 hcv32 hbd') (sep_unrot7 hm3))

private theorem bfu_bin_push_wp {hM : FullHdr} {w0 : BitVec 32}
    {flM wvec arM ws1_b ws1M ws2 scrM : List (BitVec 32)} {ssM : List (BitVec 64)}
    {m1 : Mem 64} {Js : Cont []} (hc : BfuLoopCtx Γ h1 vs1 hidx) (heqM : FlushHdrEq h1 hM)
    (hflM : flM.length = h1.max_vars.toNat) (hwv_l : wvec.length = 4 * h1.max_vars.toNat)
    (hws1_b : ws1_b.length = h1.wcap.toNat) (hws1M : ws1M.length = 2 * h1.max_vars.toNat)
    (hws2_l : ws2.length = 2 * h1.max_vars.toNat) (hssM : ssM.length = h1.max_vars.toNat)
    (hlay1 : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat wvec ws1_b)
    (hscrM : FlushScrOk has_heap h1 vs1.scratch_buf scrM)
    (hm1 : FlushMem hp h1 hM vs1 R_fix flM wvec arM ws1_b ws1M ws2 scrM ssM m1)
    (hCont : ∀ ws1J ssJ scrJ mJ,
      ws1J.length = 2 * h1.max_vars.toNat → ssJ.length = h1.max_vars.toNat →
      FlushScrOk has_heap h1 vs1.scratch_buf scrJ →
      FlushMem hp h1 hM vs1 R_fix flM wvec arM ws1_b ws1J ws2 scrJ ssJ mJ → Js () mJ) :
    wp Γ Q X (eBinPush hp h1.flags h1.values h1.scratch_buf h1.cur_vars has_heap hidx w0 Js) m1 :=
  bfu_maybe_heap_push_wp heqM hm1 (hCont ws1M ssM scrM m1 hws1M hssM hscrM hm1) fun hhh h2048 =>
    head_wp_and rfl rfl <| head_wp_lshr_imm (c := 1) rfl (by decide) <|
    bfu_check_active_wp (hflM.symm ▸ hc.1.2.1.cur_vars_le) (hflM.symm ▸ hc.2.1.1)
      (sep_mono_r (fun _ => sep_rot5) (sep_rot5 hm1)) (hCont ws1M ssM scrM m1 hws1M hssM hscrM hm1)
      fun _ _ hJa =>
        bfu_heap_push_call_wp hc heqM hhh h2048 hwv_l hws1_b hws1M hws2_l hssM hlay1 hscrM hm1
          fun ws1' ss' scr' m3 h1' h2' h3' h4' => hJa m3 (hCont ws1' ss' scr' m3 h1' h2' h3' h4')

private def FlushKStepInv (hp : BitVec 64) (has_heap : Bool)
    (h1 hL : FullHdr) (vs1 : ArrVals) (R_fix : Mem 64 → Prop)
    (wvec ar1 wsM ws2 flS ws1S : List (BitVec 32)) (ssS : List (BitVec 64))
    (scrS : List (BitVec 32)) (mS : Mem 64) : Prop :=
  (flS.length = h1.max_vars.toNat ∧ ws1S.length = 2 * h1.max_vars.toNat) ∧
  (ssS.length = h1.max_vars.toNat ∧ FlushScrOk has_heap h1 vs1.scratch_buf scrS ∧
   FlushMem hp h1 hL vs1 R_fix flS wvec ar1 wsM ws1S ws2 scrS ssS mS)

private theorem bfu_k_flag_push_wp {hL : FullHdr} {uv hdr : BitVec 32}
    {flK wvec ar1 wsM ws1K ws2 scrK : List (BitVec 32)} {ssK : List (BitVec 64)}
    {mK : Mem 64} {JsA : Cont []} (hc : BfuLoopCtx Γ h1 vs1 hidx) (heqL : FlushHdrEq h1 hL)
    (hwv_l : wvec.length = 4 * h1.max_vars.toNat) (hwsM : wsM.length = h1.wcap.toNat)
    (hws2M : ws2.length = 2 * h1.max_vars.toNat) (huv_lt : uv.toNat < h1.cur_vars.toNat)
    (hlayM : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat wvec wsM)
    (hS0 : FlushKStepInv hp has_heap h1 hL vs1 R_fix wvec ar1 wsM ws2 flK ws1K ssK scrK mK)
    (hJu : ∀ flS ws1S ssS scrS mS,
      FlushKStepInv hp has_heap h1 hL vs1 R_fix wvec ar1 wsM ws2 flS ws1S ssS scrS mS →
      JsA () mS) :
    wp Γ Q X (eKFlagPush hp h1.flags h1.scratch_buf has_heap hidx uv hdr JsA) mK := by
  have huv_fl : uv.toNat < flK.length :=
    hS0.1.1.symm ▸ Nat.lt_of_lt_of_le huv_lt hc.1.2.1.cur_vars_le
  refine wp_join_group (fun _ mF => ∃ flF, flF.length = h1.max_vars.toNat ∧
      FlushMem hp h1 hL vs1 R_fix flF wvec ar1 wsM ws1K ws2 scrK ssK mF) ?_ ?_
  · rintro _ _ mF ⟨flF, hflF, hmF⟩
    exact bfu_join0_fwd fun _ hJp =>
      bfu_maybe_heap_push_wp heqL hmF
        (hJp mF (hJu flF ws1K ssK scrK mF ⟨⟨hflF, hS0.1.2⟩, hS0.2.1, hS0.2.2.1, hmF⟩))
        fun hhh h2048 => bfu_heap_push_call_wp hc heqL hhh h2048 hwv_l hwsM hS0.1.2 hws2M
          hS0.2.1 hlayM hS0.2.2.1 hmF fun ws1' ss' scr' m4 h1' h2' h3' h4' =>
            hJp m4 (hJu flF ws1' ss' scr' m4 ⟨⟨hflF, h1'⟩, h2', h3', h4'⟩)
  · intro _ hJf
    refine head_wp_and rfl rfl <| bfu_jnz_eq rfl rfl (fun _ =>
      head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      bfu_ld_ar_u32 huv_fl (sep_rot5 hS0.2.2.2) <| head_wp_or rfl rfl <|
      wp_store_array (t := i32) (by decide)
        (show h1.flags + uv.setWidth 64 * 4#64 = h1.flags + BitVec.ofNat 64 (4 * uv.toNat) by
          rw [bfu_mul4_eq, bfu_zext64])
        huv_fl (sep_rot5 hS0.2.2.2) fun mF hmF =>
        head_wp_jump rfl rfl (hJf () mF ⟨_, List.length_set.trans hS0.1.1, sep_unrot5 hmF⟩))
      (fun _ => head_wp_jump rfl rfl (hJf () mK ⟨flK, hS0.1.1, hS0.2.2.2⟩))

private theorem bfu_k_loop_wp {hL : FullHdr} {cr sz unit hdr : BitVec 32}
    {flM wvec ar1 wsM ws1M ws2 scrM : List (BitVec 32)} {ssM : List (BitVec 64)}
    {m2 : Mem 64} {J : Cont []} (hc : BfuLoopCtx Γ h1 vs1 hidx) (heqL : FlushHdrEq h1 hL)
    (hflM : flM.length = h1.max_vars.toNat) (hwv_l : wvec.length = 4 * h1.max_vars.toNat)
    (hwsM : wsM.length = h1.wcap.toNat) (hws1M : ws1M.length = 2 * h1.max_vars.toNat)
    (hws2M : ws2.length = 2 * h1.max_vars.toNat) (hssM : ssM.length = h1.max_vars.toNat)
    (hsz_bd : cr.toNat + 3 + sz.toNat ≤ ar1.length)
    (hlayM : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat wvec wsM)
    (hscrM : FlushScrOk has_heap h1 vs1.scratch_buf scrM)
    (hm2 : FlushMem hp h1 hL vs1 R_fix flM wvec ar1 wsM ws1M ws2 scrM ssM m2)
    (hCont : ∀ flK ws1K ssK scrK mK,
      FlushKStepInv hp has_heap h1 hL vs1 R_fix wvec ar1 wsM ws2 flK ws1K ssK scrK mK → J () mK) :
    wp Γ Q X (eKLoop hp h1.arena h1.flags h1.values h1.scratch_buf h1.cur_vars
      has_heap hidx cr sz unit hdr J) m2 := by
  refine bfu_while_k sz.toNat (fun k flK ws1K ssK scrK mK => k.toNat ≤ sz.toNat ∧
      FlushKStepInv hp has_heap h1 hL vs1 R_fix wvec ar1 wsM ws2 flK ws1K ssK scrK mK)
    (fun _ hK => head_wp_jump rfl rfl (hK 0#32 flM ws1M ssM scrM m2
      ⟨Nat.zero_le _, ⟨hflM, hws1M⟩, hssM, hscrM, hm2⟩))
    fun _ k flK ws1K ssK scrK mK hinvK hK => ?_
  have hS0 := hinvK.2
  refine bfu_jnz_ult rfl rfl (fun hk_lt => ?_)
    (fun _ => head_wp_jump rfl rfl (hCont flK ws1K ssK scrK mK hS0))
  have hk_ar : cr.toNat + 3 + k.toNat < ar1.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt (cr.toNat + 3)) hsz_bd
  have hk1_n := bfu_add1_u32 hk_lt
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| bfu_ld_ar (bfu_u32_add3_add cr k) hk_ar (sep_rot4 hS0.2.2.2) <|
    bfu_join0_4 (FlushKStepInv hp has_heap h1 hL vs1 R_fix wvec ar1 wsM ws2)
      (fun flS ws1S ssS scrS mS hS => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hK (k + 1#32) flS ws1S ssS scrS mS
          (hk1_n ▸ bfu_sub_lt_sub (Nat.lt_succ_self k.toNat) (Nat.succ_le_of_lt hk_lt))
          ⟨hk1_n ▸ Nat.succ_le_of_lt hk_lt, hS⟩)
      fun _ hJs => bfu_jnz_ne rfl rfl
        (fun _ => head_wp_lshr_imm (c := 1) rfl (by decide) <|
          bfu_check_active_wp (hS0.1.1.symm ▸ hc.1.2.1.cur_vars_le) (hS0.1.1.symm ▸ hc.2.1.1)
            (sep_mono_r (fun _ => sep_rot5) (sep_rot5 hS0.2.2.2)) (hJs flK ws1K ssK scrK mK hS0)
            fun huv_lt _ hJu => bfu_k_flag_push_wp hc heqL hwv_l hwsM hws2M huv_lt hlayM hS0
              fun flS ws1S ssS scrS mS hS => hJu mS (hJs flS ws1S ssS scrS mS hS))
        (fun _ => head_wp_jump rfl rfl (hJs flK ws1K ssK scrK mK hS0))

private theorem bfu_large_garb_wp {hM : FullHdr} {p2 q : BitVec 64} {cr unit hdr : BitVec 32}
    {flM wvec arM wsM ws1M ws2 scrM : List (BitVec 32)} {ssM : List (BitVec 64)} {mM : Mem 64}
    {JM : Cont [i64, i64]} {off1 p2n rem1 rem2 : Nat}
    (hc : BfuLoopCtx Γ h1 vs1 hidx) (heqM : FlushHdrEq h1 hM)
    (hwv_l : wvec.length = 4 * h1.max_vars.toNat) (hwsM : wsM.length = h1.wcap.toNat)
    (hws2M : ws2.length = 2 * h1.max_vars.toNat)
    (hcoreM : FlushCoreOk has_heap F_cur h1 vs1 flM arM ws1M ssM scrM)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs arM h1.arena_len.toNat)
    (hhdr_eq : arM[cr.toNat]?.getD 0#32 = hdr)
    (hlayM : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat wvec wsM)
    (hprefM : DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat arM wsM unit.toNat
      off1 rem1)
    (hsufM : DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat arM wsM unit.toNat
      p2n rem2)
    (hmM : FlushMem hp h1 hM vs1 R_fix flM wvec arM wsM ws1M ws2 scrM ssM mM)
    (hCont : ∀ hL flL arL ws1L ssL scrL mL,
      FlushHdrEq h1 hL → FlushCoreOk has_heap F_cur h1 vs1 flL arL ws1L ssL scrL →
      DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat arL wsM unit.toNat off1 rem1 →
      DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat arL wsM unit.toNat p2n rem2 →
      FlushMem hp h1 hL vs1 R_fix flL wvec arL wsM ws1L ws2 scrL ssL mL → JM (p2, q, ()) mL) :
    wp Γ Q X (eLargeGarb hp h1.arena h1.flags h1.values h1.scratch_buf h1.cur_vars
      has_heap hidx cr unit hdr p2 q JM) mM := by
  have hal_le : h1.arena_len.toNat ≤ arM.length := hcoreM.1.1.2.symm ▸ hc.1.2.1.arena_len_le
  have hwf := hcoreM.2.1.1.refs_wf cr.toNat hcr_ref
  have hcr_ar : cr.toNat < arM.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hwf.1)
      hal_le
  have hcr2_ar : cr.toNat + 2 < arM.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) cr.toNat) hwf.1)
      hal_le
  have hsz_bd : cr.toNat + 3 + (arM[cr.toNat + 2]'hcr2_ar).toNat ≤ arM.length := by
    have hsz0 : arenaClauseSize arM cr.toNat = (arM[cr.toNat + 2]'hcr2_ar).toNat := by
      unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcr2_ar, Option.getD_some]
    exact Nat.le_trans (hsz0 ▸ Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hal_le
  refine bfu_join0_fwd fun _ hJl => head_wp_and rfl rfl <| bfu_jnz_eq rfl rfl (fun _ => ?_)
    (fun _ => head_wp_jump rfl rfl (hJl mM (hCont hM flM arM ws1M ssM scrM mM heqM hcoreM
      hprefM hsufM hmM)))
  refine head_wp_call rfl (hc.1.1.1 _ mM _ X ⟨hM, _, hmM, fun m1 hm1 => ?_⟩)
  let hD := decClauseCountHdr hM hdr
  have heqD : FlushHdrEq h1 hD := flushHdrEq_decClauseCount heqM hdr
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    bfu_ld_ar (bfu_u32_add2 cr) hcr2_ar (sep_rot4 hm1) <|
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_or rfl rfl <|
    wp_store_array (t := i32) (by decide)
      (show h1.arena + cr.setWidth 64 * 4#64 = h1.arena + BitVec.ofNat 64 (4 * cr.toNat) by
        rw [bfu_mul4_eq, bfu_zext64]) hcr_ar (sep_rot4 hm1) fun _ hm1a => ?_
  have hm1a' := sep_unrot4 hm1a
  let ar1 := arM.set cr.toNat (hdr ||| 0x00080000#32)
  refine bfu_ld_hdr (by decide) (FullHdr.slice_arena_garbage hD) hm1a' <|
    head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    bfu_st_hdr (by decide) (FullHdr.slice_arena_garbage hD)
      (FullHdr.set_arena_garbage_toBytes hD _) hm1a' fun m2 hm2 => ?_
  have har1_eq : ar1 = arM.set cr.toNat (arM[cr.toNat]?.getD 0#32 ||| 0x00080000#32) := by
    dsimp only [ar1]; rw [hhdr_eq]
  have hmg := flush_mark_garb_inv hal_le hcoreM.2.1.1 hcoreM.2.1.2 hcoreM.2.2.1 hcoreM.2.2.2.1
    hcr_ref hprefM hsufM
  rw [← har1_eq] at hmg
  let h2 := hD.set_arena_garbage
    (hD.arena_garbage + 3#64 + (arM[cr.toNat + 2]'hcr2_ar).setWidth 64)
  have heq2 : FlushHdrEq h1 h2 := flushHdrEq_set_arena_garbage heqD _
  exact bfu_k_loop_wp hc heq2 hcoreM.1.1.1 hwv_l hwsM hcoreM.1.2.1 hws2M hcoreM.1.2.2
    (hmg.1.symm ▸ hsz_bd) hlayM hcoreM.2.2.2.2 hm2 fun flK ws1K ssK scrK mK hSK =>
      hJl mK (hCont h2 flK ar1 ws1K ssK scrK mK heq2
        ⟨⟨⟨hSK.1.1, hmg.1.trans hcoreM.1.1.2⟩, hSK.1.2, hSK.2.1⟩,
          ⟨hmg.2.1, hmg.2.2.1⟩, hmg.2.2.2.1, hmg.2.2.2.2.1, hSK.2.2.1⟩
        hmg.2.2.2.2.2.1 hmg.2.2.2.2.2.2 hSK.2.2.2)

/-! ## 4. Mid Compaction Loop, Post-Mid Sentinel Loop, Outer Loop, & Prologue -/

private def FlushMidInv (hp : BitVec 64) (has_heap : Bool) (F_cur : List (List Nat))
    (h1 : FullHdr) (vs1 : ArrVals) (R_fix : Mem 64 → Prop) (offv endv : BitVec 64)
    (unit : BitVec 32) (wvec wstk ws2 : List (BitVec 32))
    (p q : BitVec 64) (hM : FullHdr) (flM arM wsM ws1M : List (BitVec 32))
    (ssM : List (BitVec 64)) (scrM : List (BitVec 32)) (mM : Mem 64) : Prop :=
  ((FlushHdrEq h1 hM ∧ offv.toNat ≤ q.toNat ∧ q.toNat ≤ p.toNat ∧ p.toNat ≤ endv.toNat) ∧
   (wsM.length = h1.wcap.toNat ∧ FlushCoreOk has_heap F_cur h1 vs1 flM arM ws1M ssM scrM ∧
    WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat wvec wsM)) ∧
  ((∀ idx, idx < offv.toNat ∨ p.toNat ≤ idx → wsM[idx]? = wstk[idx]?) ∧
   DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat
     arM wsM unit.toNat offv.toNat (q.toNat - offv.toNat) ∧
   DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat
     arM wsM unit.toNat p.toNat (endv.toNat - p.toNat) ∧
   FlushMem hp h1 hM vs1 R_fix flM wvec arM wsM ws1M ws2 scrM ssM mM)

private theorem bfu_mid_wp {h0M : FullHdr} {offv szv endv : BitVec 64} {unit : BitVec 32}
    {fl0 wvec ar0 wstk ws10 ws2 scr0 : List (BitVec 32)} {ss0 : List (BitVec 64)} {m0 : Mem 64}
    {Jbrk : Cont [i64, i64]} (hc : BfuLoopCtx Γ h1 vs1 hidx) (heq0 : FlushHdrEq h1 h0M)
    (hwv_l : wvec.length = 4 * h1.max_vars.toNat) (hws0 : wstk.length = h1.wcap.toNat)
    (hws2_l : ws2.length = 2 * h1.max_vars.toNat) (hunit_lt : unit.toNat < 2 * h1.cur_vars.toNat)
    (hoff_n : offv.toNat = watchOff wvec unit.toNat) (hsz_n : szv.toNat = watchSize wvec unit.toNat)
    (hend_n : endv.toNat = offv.toNat + szv.toNat) (hend_wl : endv.toNat ≤ h1.wlen.toNat)
    (hcore0 : FlushCoreOk has_heap F_cur h1 vs1 fl0 ar0 ws10 ss0 scr0)
    (hdw0 : DenseWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat ar0 wvec wstk)
    (hm0 : FlushMem hp h1 h0M vs1 R_fix fl0 wvec ar0 wstk ws10 ws2 scr0 ss0 m0)
    (hDone : ∀ qB hB flB arB wsB ws1B ssB scrB mB,
      FlushMidInv hp has_heap F_cur h1 vs1 R_fix offv endv unit wvec wstk ws2
        endv qB hB flB arB wsB ws1B ssB scrB mB → Jbrk (endv, qB, ()) mB) :
    wp Γ Q X (eMidLoop hp h1.watch_stk h1.arena h1.flags h1.values h1.scratch_buf h1.cur_vars
      offv endv has_heap hidx unit Jbrk) m0 := by
  have hb1 := hc.1.2.1
  refine bfu_while_mid endv.toNat
    (FlushMidInv hp has_heap F_cur h1 vs1 R_fix offv endv unit wvec wstk ws2) ?_ ?_
  · intro _ hM
    refine head_wp_jump rfl rfl (hM offv offv h0M fl0 ar0 wstk ws10 ss0 scr0 m0
      ⟨⟨⟨heq0, Nat.le_refl _, Nat.le_refl _, hend_n.symm ▸ Nat.le_add_right _ _⟩,
        hws0, hcore0, hdw0.layout⟩, fun _ _ => rfl, ?_, ?_, hm0⟩)
    · rw [Nat.sub_self]; exact .empty
    · rw [hend_n, Nat.add_sub_cancel_left, hoff_n, hsz_n]; exact hdw0.slices _ hunit_lt
  · intro _ p q hM flM arM wsM ws1M ssM scrM mM hI hM_ih
    have heqM := hI.1.1.1; have hq_lo := hI.1.1.2.1; have hq_le := hI.1.1.2.2.1
    have hp_le := hI.1.1.2.2.2; have hwsM := hI.1.2.1; have hcoreM := hI.1.2.2.1
    have hlayM := hI.1.2.2.2; have houtM := hI.2.1; have hprefM := hI.2.2.1
    have hsufM := hI.2.2.2.1; have hmM := hI.2.2.2.2
    refine bfu_jnz_ult rfl rfl (fun hp_lt => ?_) (fun hp_ge => ?_)
    · have hp_ws : p.toNat < wsM.length :=
        hwsM.symm ▸ Nat.lt_of_lt_of_le hp_lt (Nat.le_trans hend_wl hb1.wlen_le)
      have hq_ws : q.toNat < wsM.length := Nat.lt_of_le_of_lt hq_le hp_ws
      have hp1_n := bfu_add1_lt hp_lt
      refine bfu_ld_ar rfl hp_ws (sep_rot2 hmM) <| head_wp_add rfl rfl <|
        head_wp_and rfl rfl <| bfu_jnz_ne rfl rfl (fun hbin0 => ?_) (fun hnb0 => ?_)
      · have hq1_n := bfu_add1_lt (Nat.lt_of_le_of_lt hq_le hp_lt)
        refine bfu_st_ar rfl rfl hq_ws (sep_rot2 hmM) fun m1 hm1 => head_wp_add rfl rfl ?_
        have hm1' := sep_rot2 hm1
        have hmb := flush_mid_bin_inv hp_lt hp_ws hbin0 hsufM
        have hbs := flush_bin_step_slices hq_lo hq_le hq_ws houtM hprefM hbin0 hmb.1 hmb.2.1
          hmb.2.2.1 hmb.2.2.2
        let ws1_b := wsM.set q.toNat (wsM[p.toNat]'hp_ws)
        have hws1_l' : ws1_b.length = h1.wcap.toNat := List.length_set.trans hwsM
        have hlay1 : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat wvec ws1_b :=
          flush_watchStackLayout_set_in_slice hlayM hmb.1
        exact bfu_join0_fwd fun _ hJb =>
          bfu_bin_push_wp hc heqM hcoreM.1.1.1 hwv_l hws1_l' hcoreM.1.2.1 hws2_l hcoreM.1.2.2
            hlay1 hcoreM.2.2.2.2 hm1' fun ws1J ssJ scrJ mJ h1' h2' h3' h4' =>
              hJb mJ (hM_ih (p + 1#64) (q + 1#64) hM flM arM ws1_b ws1J ssJ scrJ mJ
                (hp1_n ▸ bfu_sub_lt_sub (Nat.lt_succ_self _) (Nat.succ_le_of_lt hp_lt))
                ⟨⟨⟨heqM, hq1_n ▸ Nat.le_succ_of_le hq_lo,
                    hq1_n ▸ hp1_n ▸ Nat.add_le_add_right hq_le 1, hp1_n ▸ Nat.succ_le_of_lt hp_lt⟩,
                  hws1_l', ⟨⟨hcoreM.1.1, h1', h2'⟩, hcoreM.2.1, hcoreM.2.2.1, hcoreM.2.2.2.1, h3'⟩,
                  hlay1⟩, hp1_n.symm ▸ hbs.1, hq1_n.symm ▸ hbs.2.1, hp1_n.symm ▸ hbs.2.2, h4'⟩)
      · obtain ⟨cr, hmo⟩ := flush_mid_occ_inv hp_lt hp_ws hnb0 hsufM
        have hp1_lt : (p + 1#64).toNat < endv.toNat := hp1_n.symm ▸ Nat.lt_of_succ_le hmo.1
        have hp1_ws : p.toNat + 1 < wsM.length :=
          hwsM.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hmo.1)
            (Nat.le_trans hend_wl hb1.wlen_le)
        have hcr_eq : wsM[p.toNat + 1]'hp1_ws = cr :=
          Option.some.inj ((List.getElem?_eq_getElem hp1_ws).symm.trans hmo.2.1)
        have hp2_n : (p + 1#64 + 1#64).toNat = p.toNat + 2 :=
          (bfu_add1_lt hp1_lt).trans (congrArg (· + 1) hp1_n)
        have hcr_ar : (wsM[p.toNat + 1]'hp1_ws).toNat < arM.length := hcr_eq.symm ▸
          hcoreM.1.1.2.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le
            (Nat.lt_add_of_pos_right (by decide : 0 < 3))
            (hcoreM.2.1.1.refs_wf cr.toNat hmo.2.2.1).1) hb1.arena_len_le
        refine bfu_jnz_uge rfl rfl (fun hge => absurd hge (Nat.not_le.mpr hp1_lt)) fun _ =>
          bfu_ld_ar hp1_n hp1_ws (sep_rot2 hmM) <| head_wp_add rfl rfl <|
          bfu_ld_ar_u32 hcr_ar (sep_rot4 hmM) ?_
        have hhdr_eq : arM[(wsM[p.toNat + 1]'hp1_ws).toNat]?.getD 0#32 =
            arM[(wsM[p.toNat + 1]'hp1_ws).toNat]'hcr_ar := by
          rw [List.getElem?_eq_getElem hcr_ar, Option.getD_some]
        exact bfu_large_garb_wp hc heqM hwv_l hwsM hws2_l hcoreM (hcr_eq.symm ▸ hmo.2.2.1) hhdr_eq
          hlayM hprefM hmo.2.2.2 hmM fun hL flL arL ws1L ssL scrL mL heqL hcoreL hprefL hsufL hmL =>
            hM_ih (p + 1#64 + 1#64) q hL flL arL wsM ws1L ssL scrL mL
              (hp2_n ▸ bfu_sub_lt_sub (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hmo.1)
              ⟨⟨⟨heqL, hq_lo, hp2_n ▸ Nat.le_trans hq_le (Nat.le_add_right _ 2), hp2_n ▸ hmo.1⟩,
                hwsM, hcoreL, hlayM⟩, fun idx hi => houtM idx (hi.imp id fun h2 =>
                  Nat.le_trans (Nat.le_add_right p.toNat 2) (hp2_n ▸ h2)),
                hprefL, hp2_n.symm ▸ hsufL, hmL⟩
    · have hp_eq : p = endv := BitVec.eq_of_toNat_eq (Nat.le_antisymm hp_le hp_ge)
      exact head_wp_jump rfl (congrArg (fun x => (x, q, ())) hp_eq)
        (hDone q hM flM arM wsM ws1M ssM scrM mM
          ⟨⟨⟨heqM, hq_lo, hp_eq ▸ hq_le, Nat.le_refl _⟩, hwsM, hcoreM, hlayM⟩,
            hp_eq ▸ houtM, hprefM, hp_eq ▸ hsufM, hmM⟩)

private theorem bfu_post_mid_wp {hB : FullHdr} {offv szv endv qB ui1 : BitVec 64}
    {unit : BitVec 32} {flB wvec ar arB wstk wsB ws1B ws2 scrB : List (BitVec 32)}
    {ssB : List (BitVec 64)} {mB : Mem 64} {JO : Cont [i64]}
    (hb1 : DenseHdrBounds h1) (heqB : FlushHdrEq h1 hB)
    (hwv_l : wvec.length = 4 * h1.max_vars.toNat) (hwsB : wsB.length = h1.wcap.toNat)
    (hws2_l : ws2.length = 2 * h1.max_vars.toNat) (hunit_lt : unit.toNat < 2 * h1.cur_vars.toNat)
    (hoff_n : offv.toNat = watchOff wvec unit.toNat) (hsz_n : szv.toNat = watchSize wvec unit.toNat)
    (hend_n : endv.toNat = offv.toNat + szv.toNat) (hsz_pos : 0 < szv.toNat)
    (hqB_lo : offv.toNat ≤ qB.toNat) (hqB_end : qB.toNat ≤ endv.toNat)
    (hend_wl : endv.toNat ≤ h1.wlen.toNat)
    (hdwC : DenseWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat ar wvec wstk)
    (hrefsC : arenaClauseRefs ar h1.arena_len.toNat = arenaClauseRefs vs1.arena h1.arena_len.toNat)
    (hrefsB : arenaClauseRefs arB h1.arena_len.toNat = arenaClauseRefs vs1.arena h1.arena_len.toNat)
    (hlayB : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat wvec wsB)
    (houtB : ∀ idx, idx < offv.toNat ∨ endv.toNat ≤ idx → wsB[idx]? = wstk[idx]?)
    (hprefB : DenseWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat arB wsB unit.toNat
      offv.toNat (qB.toNat - offv.toNat))
    (hmB : FlushMem hp h1 hB vs1 R_fix flB wvec arB wsB ws1B ws2 scrB ssB mB)
    (hCont : ∀ hF wvecF wsF ws2F mF,
      FlushHdrEq h1 hF → wvecF.length = 4 * h1.max_vars.toNat → wsF.length = h1.wcap.toNat →
      ws2F.length = 2 * h1.max_vars.toNat →
      DenseWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat arB wvecF wsF →
      FlushMem hp h1 hF vs1 R_fix flB wvecF arB wsF ws1B ws2F scrB ssB mF → JO (ui1, ()) mF) :
    wp Γ Q X (ePostMid hp h1.watch_vec h1.watch_stk offv endv qB ui1 unit JO) mB := by
  have h2u1_lt : 2 * unit.toNat + 1 < wvec.length :=
    hwv_l.symm ▸ bfu_2u1_lt hunit_lt hb1.cur_vars_le
  have hu_ws2 : unit.toNat < ws2.length :=
    hws2_l.symm ▸ Nat.lt_of_lt_of_le hunit_lt (Nat.mul_le_mul_left 2 hb1.cur_vars_le)
  have hend32 : endv.toNat < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hend_wl hb1.wlen_le) hb1.wcap_lt)
      (by decide : 2 * dimacsBound < 2 ^ 32)
  refine bfu_join0_fwd fun _ hJq => bfu_jnz_ne (va := qB) (vb := endv) rfl rfl (fun _ => ?_)
    (fun hq_eq => head_wp_jump rfl rfl (hJq mB (hCont hB wvec wsB ws2 mB heqB hwv_l hwsB hws2_l
      (flush_same_post hdwC hrefsC hrefsB hunit_lt hoff_n hsz_n hsz_pos hlayB (hend_n ▸ houtB)
        (by rw [hq_eq, hend_n, Nat.add_sub_cancel_left] at hprefB; exact hprefB)) hmB)))
  refine bfu_while_z endv.toNat
    (fun z wsZ mZ => qB.toNat ≤ z.toNat ∧ z.toNat ≤ endv.toNat ∧ wsZ.length = h1.wcap.toNat ∧
      (∀ idx, idx < qB.toNat ∨ endv.toNat ≤ idx → wsZ[idx]? = wsB[idx]?) ∧
      FlushMem hp h1 hB vs1 R_fix flB wvec arB wsZ ws1B ws2 scrB ssB mZ)
    (fun _ hZ => head_wp_jump rfl rfl (hZ qB wsB mB
      ⟨Nat.le_refl _, hqB_end, hwsB, fun _ _ => rfl, hmB⟩))
    fun _ z wsZ mZ hinvZ hZ => ?_
  have hz_lo := hinvZ.1; have hwsZ := hinvZ.2.2.1; have hpresZ := hinvZ.2.2.2.1
  have hmZ := hinvZ.2.2.2.2
  refine bfu_jnz_ult rfl rfl (fun hz_lt => ?_) (fun _ => ?_)
  · have hz_ws : z.toNat < wsZ.length :=
      hwsZ.symm ▸ Nat.lt_of_lt_of_le hz_lt (Nat.le_trans hend_wl hb1.wlen_le)
    have hz1_n := bfu_add1_lt hz_lt
    refine bfu_st_ar rfl rfl hz_ws (sep_rot2 hmZ) fun m1 hm1 =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      hZ (z + 1#64) (wsZ.set z.toNat 4294967295#32) m1
        (hz1_n ▸ bfu_sub_lt_sub (Nat.lt_succ_self _) (Nat.succ_le_of_lt hz_lt))
        ⟨hz1_n ▸ Nat.le_succ_of_le hz_lo, hz1_n ▸ Nat.succ_le_of_lt hz_lt,
          List.length_set.trans hwsZ, fun idx hi => ?_, sep_rot2 hm1⟩
    rw [List.getElem?_set_ne (hi.elim
      (fun h1' => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1' hz_lo))
      (fun h2' => Nat.ne_of_lt (Nat.lt_of_lt_of_le hz_lt h2')))]
    exact hpresZ idx hi
  · refine head_wp_zext (va := unit) rfl (by decide) <| head_wp_sext rfl (by decide) <|
      head_wp_shl_imm (c := 1) rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_sub (va := qB) (vb := offv) rfl rfl <|
      head_wp_trunc (va := qB - offv) rfl (by decide) <|
      wp_store_array (t := i32) (by decide)
        (show h1.watch_vec + ((unit.setWidth 64 <<< (1 : Nat)) + 1#64) * 4#64 =
          h1.watch_vec + BitVec.ofNat 64 (4 * (2 * unit.toNat + 1)) by
            rw [bfu_mul4_eq, bfu_shl1_u32_add1]) h2u1_lt (sep_rot3 hmZ) fun m1 hm1 => ?_
    have hm1' := sep_unrot3 hm1
    let wvec1 := wvec.set (2 * unit.toNat + 1) ((qB - offv).setWidth 32)
    refine bfu_ld_hdr (by decide) (FullHdr.slice_wusable hB) hm1' <|
      head_wp_sub (va := endv) (vb := qB) rfl rfl <|
      head_wp_add (va := hB.wusable) (vb := endv - qB) rfl rfl <|
      bfu_st_hdr (by decide) (FullHdr.slice_wusable hB) (FullHdr.set_wusable_toBytes hB _) hm1'
        fun m2 hm2 => ?_
    let hB' := hB.set_wusable (hB.wusable + (endv - qB))
    have heqB' : FlushHdrEq h1 hB' := flushHdrEq_set_wusable heqB _
    have hdwF := flush_shrink_post hdwC hrefsC hrefsB hunit_lt h2u1_lt hoff_n
      (hsz_n ▸ hend_n) hqB_lo hqB_end hend32 houtB hpresZ hprefB
    refine bfu_join0_fwd fun _ hJocc => bfu_ld_hdr (by decide) (FullHdr.slice_ant_sz hB') hm2 <|
      bfu_jnz_eq rfl rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJocc m2 (hJq m2 (hCont hB' wvec1 wsZ ws2 m2
          heqB' (List.length_set.trans hwv_l) hwsZ hws2_l hdwF hm2))))
    refine bfu_ld_hdr (by decide) (FullHdr.slice_work_stk2 hB') hm2 ?_
    rw [cfg_work_stk2 heqB'.1.1]
    exact head_wp_zext (va := unit) rfl (by decide) <| head_wp_mul rfl rfl <|
      head_wp_add rfl rfl <| head_wp_sub (va := qB) (vb := offv) rfl rfl <|
      head_wp_trunc (va := qB - offv) rfl (by decide) <|
      wp_store_array (t := i32) (by decide)
        (show h1.work_stk2 + unit.setWidth 64 * 4#64 =
          h1.work_stk2 + BitVec.ofNat 64 (4 * unit.toNat) by rw [bfu_mul4_eq, bfu_zext64])
        hu_ws2 (sep_rot9 hm2) fun m3 hm3 =>
        head_wp_jump rfl rfl (hJocc m3 (hJq m3 (hCont hB' wvec1 wsZ _ m3
          heqB' (List.length_set.trans hwv_l) hwsZ (List.length_set.trans hws2_l) hdwF
          (sep_unrot9 hm3))))

end LoopPhases

private def FlushOuterInv (hp : BitVec 64) (has_heap : Bool) (F_cur : List (List Nat))
    (h1 : FullHdr) (vs1 : ArrVals) (R_fix : Mem 64 → Prop)
    (ui : BitVec 64) (hL : FullHdr) (fl wvec ar wstk ws1 ws2 : List (BitVec 32))
    (ss : List (BitVec 64)) (scr : List (BitVec 32)) (mC : Mem 64) : Prop :=
  ((FlushHdrEq h1 hL ∧ ui.toNat ≤ h1.trail_end.toNat) ∧
   (wvec.length = 4 * h1.max_vars.toNat ∧ wstk.length = h1.wcap.toNat ∧
    ws2.length = 2 * h1.max_vars.toNat)) ∧
  (FlushCoreOk has_heap F_cur h1 vs1 fl ar ws1 ss scr ∧
   DenseWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat ar wvec wstk ∧
   FlushMem hp h1 hL vs1 R_fix fl wvec ar wstk ws1 ws2 scr ss mC)

private theorem bfu_outer_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp prop0 : BitVec 64} {has_heap : Bool} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h1 : FullHdr} {vs0 vs1_dp : ArrVals} {R : Mem 64 → Prop} {hidx : BitVec 32} {m1 : Mem 64}
    (hc : BfuLoopCtx Γ h1 (flushDpVs1 vs1_dp vs0) hidx)
    (hex : BfuExitCtx hp has_heap F0 F_cur h0 h1 vs0 vs1_dp R Q)
    (hinv1 : FlushOuterInv hp has_heap F_cur h1 (flushDpVs1 vs1_dp vs0)
      (ArrSet h1 bfuRestArrs (flushDpVs1 vs1_dp vs0) ⋆ R) prop0 h1
      (flushDpVs1 vs1_dp vs0).flags (flushDpVs1 vs1_dp vs0).watch_vec
      (flushDpVs1 vs1_dp vs0).arena (flushDpVs1 vs1_dp vs0).watch_stk
      (flushDpVs1 vs1_dp vs0).work_stk1 (flushDpVs1 vs1_dp vs0).work_stk2
      (flushDpVs1 vs1_dp vs0).sim_sig (flushDpVs1 vs1_dp vs0).scratch_buf m1) :
    wp Γ Q X (eOuterLoop hp h1.trail h1.watch_vec h1.watch_stk h1.arena h1.flags h1.values
      h1.scratch_buf h1.cur_vars prop0 h1.trail_end has_heap hidx) m1 := by
  let vs1 := flushDpVs1 vs1_dp vs0
  let R_fix := ArrSet h1 bfuRestArrs vs1 ⋆ R
  have hb1 := hc.1.2.1
  have hcv_shl : (h1.cur_vars <<< (1 : Nat)).toNat = 2 * h1.cur_vars.toNat :=
    bfu_shl1_lt63 (Nat.lt_trans (Nat.lt_of_le_of_lt hb1.cur_vars_le hb1.max_vars_lt)
      (by decide : 2 * dimacsBound < 2 ^ 63))
  refine bfu_while_outer h1.trail_end.toNat (FlushOuterInv hp has_heap F_cur h1 vs1 R_fix)
    (fun _ hO => head_wp_jump rfl rfl (hO prop0 h1 vs1.flags vs1.watch_vec vs1.arena vs1.watch_stk
      vs1.work_stk1 vs1.work_stk2 vs1.sim_sig vs1.scratch_buf m1 hinv1))
    fun _ ui hL fl wvec ar wstk ws1 ws2 ss scr mC hinvO hO => ?_
  have heqL := hinvO.1.1.1; have hwv_l := hinvO.1.2.1; have hws_l := hinvO.1.2.2.1
  have hws2_l := hinvO.1.2.2.2; have hcoreC := hinvO.2.1; have hdwC := hinvO.2.2.1
  have hmC := hinvO.2.2.2
  refine bfu_jnz_ult rfl rfl (fun hui => ?_)
    (fun _ => bfu_ld_ret_eq0 hmC (flush_finish_post hex heqL hwv_l hws_l hws2_l hcoreC hdwC hmC))
  have hui_tr : ui.toNat < vs1.trail.length :=
    hc.2.1.2.symm ▸ Nat.lt_of_lt_of_le hui (Nat.le_trans hb1.trail_end_le hb1.cur_vars_le)
  have hui1_n := bfu_add1_lt hui
  have hdec : h1.trail_end.toNat - (ui + 1#64).toNat < h1.trail_end.toNat - ui.toNat :=
    hui1_n ▸ bfu_sub_lt_sub (Nat.lt_succ_self _) (Nat.succ_le_of_lt hui)
  have hSkip : FlushOuterInv hp has_heap F_cur h1 vs1 R_fix (ui + 1#64) hL fl wvec ar wstk ws1
      ws2 ss scr mC :=
    ⟨⟨⟨heqL, hui1_n ▸ Nat.succ_le_of_lt hui⟩, hwv_l, hws_l, hws2_l⟩, hcoreC, hdwC, hmC⟩
  refine bfu_ld_ar rfl hui_tr (sep_rot8 hmC) <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 1) rfl (by decide) <|
    bfu_jnz_uge rfl rfl
      (fun _ => head_wp_jump rfl rfl (hO (ui + 1#64) hL fl wvec ar wstk ws1 ws2 ss scr mC hdec
        hSkip))
      fun hlt_raw => ?_
  let u := vs1.trail[ui.toNat]'hui_tr
  have hu : u.toNat < 2 * h1.cur_vars.toNat := by
    have h1' : (u.setWidth 64).toNat < (h1.cur_vars <<< (1 : Nat)).toNat := hlt_raw
    rwa [bfu_zext64, hcv_shl] at h1'
  have h2u1 : 2 * u.toNat + 1 < wvec.length := hwv_l.symm ▸ bfu_2u1_lt hu hb1.cur_vars_le
  have h2u : 2 * u.toNat < wvec.length := Nat.lt_trans (Nat.lt_succ_self _) h2u1
  refine bfu_ld_shl1_ar h2u (sep_rot3 hmC) <| bfu_ld_shl1_add1_ar h2u1 (sep_rot3 hmC) <|
    head_wp_add rfl rfl <| bfu_jnz_eq rfl rfl
      (fun _ => head_wp_jump rfl rfl (hO (ui + 1#64) hL fl wvec ar wstk ws1 ws2 ss scr mC hdec
        hSkip))
      fun hne => ?_
  let offBv := (wvec[2 * u.toNat]'h2u).setWidth 64
  let szBv := (wvec[2 * u.toNat + 1]'h2u1).setWidth 64
  have hoff : offBv.toNat = watchOff wvec u.toNat := by
    dsimp only [offBv]; unfold watchOff
    rw [bfu_zext64, List.getElem?_eq_getElem h2u, Option.getD_some]
  have hsz : szBv.toNat = watchSize wvec u.toNat := by
    dsimp only [szBv]; unfold watchSize
    rw [bfu_zext64, List.getElem?_eq_getElem h2u1, Option.getD_some]
  have hpos : 0 < szBv.toNat := hsz.symm ▸ Nat.pos_of_ne_zero fun h0 => by
    have hsz0 : szBv = 0#64 := BitVec.eq_of_toNat_eq (hsz.trans h0)
    exact hne (by change offBv = offBv + szBv; rw [hsz0, BitVec.add_zero])
  have hbd := hdwC.layout.bounds u.toNat hu
  have hend_n : (offBv + szBv).toNat = offBv.toNat + szBv.toNat := bfu_add64 (by
    rw [hoff, hsz]
    exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hbd hb1.wlen_le) hb1.wcap_lt)
      (by decide : 2 * dimacsBound < 2 ^ 64))
  have hend_wl : (offBv + szBv).toNat ≤ h1.wlen.toNat :=
    (hend_n.trans (by rw [hoff, hsz])).symm ▸ hbd
  refine bfu_join_brk (offBv + szBv)
    (FlushMidInv hp has_heap F_cur h1 vs1 R_fix offBv (offBv + szBv) u wvec wstk ws2
      (offBv + szBv))
    (fun qB hB flB arB wsB ws1B ssB scrB mB hinvB =>
      bfu_post_mid_wp hb1 hinvB.1.1.1 hwv_l hinvB.1.2.1 hws2_l hu hoff hsz hend_n hpos
        hinvB.1.1.2.1 hinvB.1.1.2.2.1 hend_wl hdwC hcoreC.2.2.2.1 hinvB.1.2.2.1.2.2.2.1
        hinvB.1.2.2.2 hinvB.2.1 hinvB.2.2.1 hinvB.2.2.2.2
        fun hF wvecF wsF ws2F mF heqF hwvF hwsF hws2F hdwF hmF =>
          hO (ui + 1#64) hF flB wvecF arB wsF ws1B ws2F ssB scrB mF hdec
            ⟨⟨⟨heqF, hui1_n ▸ Nat.succ_le_of_lt hui⟩, hwvF, hwsF, hws2F⟩,
              hinvB.1.2.2.1, hdwF, hmF⟩)
    fun _ hBrk => bfu_mid_wp hc heqL hwv_l hws_l hws2_l hu hoff hsz hend_n hend_wl hcoreC hdwC hmC
      hBrk

private theorem bfu_prologue_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {has_heap : Bool} {h0 : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {vs0 : ArrVals} {R : Mem 64 → Prop}
    (hDProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (hS : DenseHdrBounds h0 ∧ h0.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h0 bveFlushArrs vs0 ∧ CoreWitnessInv F0 F_cur h0 vs0 ∧
      ArenaVarsNodup h0.arena_len.toNat vs0.arena ∧ h0.cur_level = 0#64 ∧
      h0.dense_mode ≠ 0#64 ∧
      (has_heap = true → 2048 ≤ h0.scratch_cap.toNat →
        (vs0.scratch_buf[bveHeapIdx h0]?.getD 0#32).toNat ≤ h0.cur_vars.toNat) ∧
      (Eq (h0.At hp) ⋆ ArrSet h0 bveFlushArrs vs0 ⋆ R) m ∧
      BfuPost hp has_heap F0 F_cur h0 vs0 R Q) :
    wp Γ Q X
      (eLdHdr hp 152 fun prop0 => eLdHdr hp 144 fun te0 =>
       eJnzCmp .uge (.var prop0) (.var te0) (eRetEq0 hp)
         (.call (as := [i64]) (bs := [.bool]) "kissat_dense_propagate" (.var hp, ()) fun p4 =>
          .jnz (.var p4.fst)
            (eLdHdr hp 96 fun l2 => eLdHdr hp 104 fun l3 => eLdHdr hp 120 fun l4 =>
             eLdHdr hp 112 fun l5 => eLdHdr hp 800 fun l6 => eLdHdr hp 64 fun l7 =>
             eLdHdr hp 920 fun l8 => eLdHdr hp 776 fun l9 =>
             .group (sig := [[i32]]) (fun _ => Blocks.cons (fun p13 =>
               eLdHdr hp 144 fun l10 =>
               eOuterLoop hp l2 l3 l4 l5 l6 l7 l8 l9 prop0 l10 has_heap p13.fst) Blocks.nil)
               fun Js =>
             eLdHdr hp 928 fun sc =>
             eJnzCmp .uge (.var sc) (.imm 16384)
               (.jump Js.fst (.imm 4133, ())) (.jump Js.fst (.imm 1059, ())))
            (.ret (.imm false, ())))) m := by
  have hb0 := hS.1; have hl0_arr := hS.2.2.1; have hw0 := hS.2.2.2.1
  have hnd0 := hS.2.2.2.2.1; have hcl0 := hS.2.2.2.2.2.1; have hdm0 := hS.2.2.2.2.2.2.1
  have hhi0 := hS.2.2.2.2.2.2.2.1; have hm0 := hS.2.2.2.2.2.2.2.2.1
  have hQ := hS.2.2.2.2.2.2.2.2.2
  refine bfu_ld_hdr (by decide) (FullHdr.slice_propagated h0) (sep_assoc_r hm0) <|
    bfu_ld_hdr (by decide) (FullHdr.slice_trail_end h0) (sep_assoc_r hm0) <|
    bfu_jnz_uge rfl rfl
      (fun _ => bfu_ld_ret_eq0 (sep_assoc_r hm0) <|
          hQ (h0.inconsistent == 0#64) h0 vs0 m
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcl0, rfl⟩
            hb0 hl0_arr hw0 hnd0 rfl rfl (fun _ => rfl)
            (fun hh h2 => ⟨⟨rfl, fun _ _ _ => rfl⟩, hhi0 hh h2⟩)
            (fun hf => coreWitnessInv_inconsistent_unsat hw0
              fun heq => by rw [heq] at hf; cases hf) hm0)
      (fun _ => ?_)
  rw [bveFlushArrs_split] at hm0
  refine head_wp_call rfl (hDProp _ m _ X ?_)
  dsimp only [densePropagateSpec, vals, Arg.val]
  have hdp_len : ArrLensOk h0 densePropArrs vs0 := fun a ha =>
    hl0_arr a (by unfold bveFlushArrs; exact List.mem_append_left _ ha)
  refine ⟨h0, F0, F_cur, vs0, ArrSet h0 flushExtraArrs vs0 ⋆ R,
    hb0, hdp_len, hw0.toLevel0 hcl0, hnd0, hdm0,
    sep_assoc_l (sep_mono_r (fun _ => sep_assoc_r) (sep_assoc_r hm0)),
    fun ok1 h1 vs1_dp m1 hfr1 hb1 hdp_len1 hlw1 hnd1 hte1 _ huns1 hm1 => ?_⟩
  have hdp := flush_after_dprop hfr1 hl0_arr hdm0 hhi0 hdp_len1 hlw1 hm1
  have hl1_arr := hdp.1; have hlw1' := hdp.2.1; have hdm1 := hdp.2.2.1
  have hsc1_eq := hdp.2.2.2.1; have hbhi_eq := hdp.2.2.2.2.1
  have hhi1 := hdp.2.2.2.2.2.1; have hm1_full := hdp.2.2.2.2.2.2
  let vs1 := flushDpVs1 vs1_dp vs0
  refine head_wp_jnz rfl (fun _ => ?_)
    (fun hokf => head_wp_ret rfl (hQ false h1 vs1 m1
      ⟨hfr1.hdr.cfg, hfr1.hdr.cur_vars, hfr1.arena_len, hfr1.hdr.min_clr_len,
       hfr1.hdr.delayed_len, hfr1.hdr.extend_len, hfr1.hdr.tmp_len, hfr1.hdr.d_cur,
       hfr1.hdr.d_val, hfr1.fuel, hfr1.dense_mode, hlw1.cur_level_zero,
       hfr1.first_reducible⟩
      hb1 hl1_arr hlw1'.toCore0 hnd1 hfr1.arena_refs rfl (fun _ => rfl)
      (fun hh h2 => ⟨⟨rfl, fun _ _ _ => rfl⟩, hhi1 hh (by rw [hsc1_eq]; exact h2)⟩)
      (fun _ => (huns1 hokf).1) hm1_full))
  have hm1R := sep_assoc_r hm1_full
  refine bfu_ld_hdr (by decide) (FullHdr.slice_trail h1) hm1R <|
    bfu_ld_hdr (by decide) (FullHdr.slice_watch_vec h1) hm1R <|
    bfu_ld_hdr (by decide) (FullHdr.slice_watch_stk h1) hm1R <|
    bfu_ld_hdr (by decide) (FullHdr.slice_arena h1) hm1R <|
    bfu_ld_hdr (by decide) (FullHdr.slice_flags h1) hm1R <|
    bfu_ld_hdr (by decide) (FullHdr.slice_values h1) hm1R <|
    bfu_ld_hdr (by decide) (FullHdr.slice_scratch_buf h1) hm1R <|
    bfu_ld_hdr (by decide) (FullHdr.slice_cur_vars h1) hm1R ?_
  have hdw1 : DenseWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat
      vs1.arena vs1.watch_vec vs1.watch_stk := by
    have hmw := hlw1'.watches
    unfold ModeWatchesInv at hmw; rw [ite_eq_right hdm1] at hmw; exact hmw
  have hm1_u : FlushMem hp h1 h1 vs1 (ArrSet h1 bfuRestArrs vs1 ⋆ R) vs1.flags vs1.watch_vec
      vs1.arena vs1.watch_stk vs1.work_stk1 vs1.work_stk2 vs1.scratch_buf vs1.sim_sig m1 := by
    unfold FlushMem; rw [← bfu_arrSet_carve_R]; exact hm1R
  refine wp_join_group (fun xs m' => m1 = m' ∧ xs.fst.toNat = bveHeapIdx h1) ?_ ?_
  · rintro _ ⟨hidx, ⟨⟩⟩ _ ⟨rfl, hhidx⟩
    exact bfu_ld_hdr (by decide) (FullHdr.slice_trail_end h1) hm1R <|
      bfu_outer_loop_wp
        ⟨⟨⟨hDec, hHPush⟩, hb1, hhidx⟩, ⟨hl1_arr .values (by decide), hl1_arr .trail (by decide)⟩,
          hl1_arr .q_stamp (by decide), hl1_arr .score (by decide)⟩
        ⟨⟨⟨hfr1, hb1⟩, hl1_arr, hlw1'⟩, ⟨hdm1, hsc1_eq⟩, hbhi_eq, hQ⟩
        ⟨⟨⟨flushHdrEq_refl h1, Nat.le_trans hb0.propagated_le hte1⟩,
          hl1_arr .watch_vec (by decide), hl1_arr .watch_stk (by decide),
          hl1_arr .work_stk2 (by decide)⟩,
          ⟨⟨⟨hl1_arr .flags (by decide), hl1_arr .arena (by decide)⟩,
            hl1_arr .work_stk1 (by decide), hl1_arr .sim_sig (by decide)⟩,
            ⟨hlw1'.arena, hnd1⟩, hlw1'.srch_ok, rfl,
            flushScrOk_init (hl1_arr .scratch_buf (by decide)) hhi1⟩, hdw1, hm1_u⟩
  · intro _ hJh
    exact bfu_ld_hdr (by decide) (FullHdr.slice_scratch_cap h1) hm1R <|
      bfu_jnz_uge (va := h1.scratch_cap) (vb := 16384#64) rfl rfl
        (fun hge => head_wp_jump rfl rfl (hJh (4133#32, ()) m1 ⟨rfl, by
          unfold bveHeapIdx; rw [ite_eq_left (show 16384 ≤ h1.scratch_cap.toNat from hge)]; rfl⟩))
        (fun hlt => head_wp_jump rfl rfl (hJh (1059#32, ()) m1 ⟨rfl, by
          unfold bveHeapIdx
          rw [ite_eq_right (Nat.not_le.mpr (show h1.scratch_cap.toNat < 16384 from hlt))]; rfl⟩))

/-! ## 5. Main WP Soundness Theorem -/

/-- Canonical FrameCalc WP soundness proof for `kissat_bve_flush_units_while_connected`. -/
public theorem kissat_bve_flush_units_while_connected_wp (Γ : Env)
    (hDProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hHPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) :
    ∀ a m Q X, bveFlushUnitsWhileConnectedSpec a m Q X →
      Func.wp Γ kissat_bve_flush_units_while_connected_body a m Q X := by
  rintro ⟨hp, has_heap, ⟨⟩⟩ m Q X ⟨h0, F0, F_cur, vs0, R, hS⟩
  dsimp only [Func.wp, kissat_bve_flush_units_while_connected_body]
  exact bfu_prologue_wp hDProp hDec hHPush hS

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
