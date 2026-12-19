/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Vivify
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.ClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.RefLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules

/-!
# WP Soundness Proof for `kissat_vivify_clause`
(`Proofs.Vivify.kissat_vivify_clause`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 0. Pure `Nat`, `BitVec` & Separation Micro-Kit -/

private theorem vc_eq_of_le_nlt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm h1 (Nat.le_of_not_lt h2)
private theorem vc_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem vc_le_succ_ne {a b : Nat} (h1 : a ≤ b + 1) (h2 : a ≠ b + 1) : a ≤ b :=
  Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h1 h2)
private theorem vc_sub_succ_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem vc_lit_lt_2mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) : l < 2 * mv :=
  Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)
private theorem vc_lit_div2_lt_mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) : l / 2 < mv :=
  Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hl) hcv
private theorem vc_cref3_i_lt {c sz i len : Nat} (hi : i < sz) (hbd : c + 3 + sz ≤ len) :
    c + 3 + i < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (c + 3)) hbd

private theorem vc_add1_32 {x : BitVec 32} {n mv : Nat}
    (hx : x.toNat < n) (hn : n ≤ mv) (hmv : mv < 2 * dimacsBound) :
    (x + 1#32).toNat = x.toNat + 1 :=
  Common.bv32_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hx hn))
    (Nat.lt_trans (Nat.succ_lt_succ hmv) (by decide : 2 * dimacsBound + 1 < 2 ^ 32)))

private theorem vc_add1_64 {x : BitVec 64} {n mv : Nat}
    (hx : x.toNat ≤ n) (hn : n ≤ mv) (hmv : mv < 2 * dimacsBound) :
    (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.le_trans hx hn) hmv))
    (by decide : 2 * dimacsBound + 1 < 2 ^ 64))

private theorem vc_cref_lt {c k al cap len : Nat} (hk : k < 3) (h3 : c + 3 ≤ al)
    (hal : al ≤ cap) (hlen : len = cap) : c + k < len :=
  hlen.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk c) (Nat.le_trans h3 hal)

private theorem vc_arena_lit_mem {ar : List (BitVec 32)} {c sz i : Nat}
    (hsz : arenaClauseSize ar c = sz) (hbd : c + 3 + sz ≤ ar.length) (hi : i < sz) :
    (ar[c + 3 + i]'(vc_cref3_i_lt hi hbd)).toNat ∈ arenaClauseLits ar c := by
  unfold arenaClauseLits; rw [hsz, List.mem_iff_getElem]
  have hsub : sz ≤ ar.length - (c + 3) := Nat.le_sub_of_add_le (Nat.add_comm sz (c + 3) ▸ hbd)
  exact ⟨i, by simp only [List.length_map, List.length_take, List.length_drop,
    Nat.min_eq_left hsub]; exact hi, by rw [List.getElem_map, List.getElem_take, List.getElem_drop]⟩

private theorem vc_ofNat64_sw32 (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Common.bv32_setWidth64_toNat,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))])
private theorem vc_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  congr 1; rw [← Common.bv64_mul4_eq, Common.bv32_setWidth64_toNat]; rfl
private theorem vc_addr_u64 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  congrArg (base + ·) (Common.bv64_mul4_eq idx).symm
private theorem vc_addr_c2 (base : BitVec 64) (c : BitVec 32) :
    base + (c.setWidth 64 + 2#64) * 4#64 = base + BitVec.ofNat 64 (i32.bytes * (c.toNat + 2)) := by
  congr 1; change (c.setWidth 64 + 2#64) * 4#64 = BitVec.ofNat 64 (4 * (c.toNat + 2))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, vc_ofNat64_sw32, BitVec.mul_comm]
private theorem vc_addr_c3i (base : BitVec 64) (c i : BitVec 32) :
    base + (c.setWidth 64 + 3#64 + i.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (c.toNat + 3 + i.toNat)) := by
  congr 1
  change (c.setWidth 64 + 3#64 + i.setWidth 64) * 4#64 =
    BitVec.ofNat 64 (4 * (c.toNat + 3 + i.toNat))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_add, vc_ofNat64_sw32, vc_ofNat64_sw32,
    BitVec.mul_comm]
private theorem vc_addr_u8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) := by
  congr 1; rw [show i8.bytes = 1 from rfl, Nat.one_mul, vc_ofNat64_sw32]

section CfgSep
variable {h h' : FullHdr} {A B C D E F : Mem 64 → Prop} {m : Mem 64}
private theorem vc_cfg_mv (c : h.CfgEq h') : h'.max_vars = h.max_vars :=
  congrArg FullHdrCfg.max_vars c
private theorem vc_cfg_ar (c : h.CfgEq h') : h'.arena = h.arena := congrArg FullHdrCfg.arena c
private theorem vc_cfg_tmp (c : h.CfgEq h') : h'.tmp_lits = h.tmp_lits :=
  congrArg FullHdrCfg.tmp_lits c
private theorem vc_cfg_val (c : h.CfgEq h') : h'.values = h.values := congrArg FullHdrCfg.values c
private theorem vc_cfg_fdec (c : h.CfgEq h') : h'.frame_dec = h.frame_dec :=
  congrArg FullHdrCfg.frame_dec c
private theorem vc_cfg_ftrl (c : h.CfgEq h') : h'.frame_trail = h.frame_trail :=
  congrArg FullHdrCfg.frame_trail c
private theorem sep_f1 (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rw [sep_assoc] at h; exact h
private theorem sep_u1 (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := by rw [← sep_assoc] at h; exact h
private theorem sep_f2 (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by
  rw [sep_comm A B, sep_assoc] at h; exact h
private theorem sep_u2 (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by
  rw [← sep_assoc, sep_comm B A] at h; exact h
private theorem sep3_1 (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ (B ⋆ (C ⋆ D))) m := sep_f1 (sep_f1 h)
private theorem sep3_1u (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (A ⋆ B ⋆ C ⋆ D) m := sep_u1 (sep_u1 h)
private theorem sep4_2 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (B ⋆ (A ⋆ (C ⋆ (D ⋆ E)))) m :=
  sep_f2 (sep_f1 (sep_f1 h))
private theorem sep4_3 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (C ⋆ ((A ⋆ B) ⋆ (D ⋆ E))) m :=
  sep_f2 (sep_f1 h)
private theorem sep5_2 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (B ⋆ (A ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m :=
  sep_f2 (sep_f1 (sep_f1 (sep_f1 h)))
private theorem sep5_3 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (C ⋆ ((A ⋆ B) ⋆ (D ⋆ (E ⋆ F)))) m :=
  sep_f2 (sep_f1 (sep_f1 h))
private theorem sep5_4 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (D ⋆ ((A ⋆ B ⋆ C) ⋆ (E ⋆ F))) m :=
  sep_f2 (sep_f1 h)
end CfgSep

/-! ## 1. `O(1)` Head-Step & Memory Combinators -/

private def vcLdHdr (hp : BitVec 64) (off : Nat) (k : Val i64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
    .load i64 (.var p.fst) k
private def vcStHdr (hp : BitVec 64) (off : Nat) (v : Arg Val i64) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
    .store (t := i64) v (.var p.fst) k
private def vcLd32 (p : BitVec 64) (idx : BitVec 32) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var p, .var p2.fst, ())) fun pa => .load i32 (.var pa.fst) k
private def vcSt32 (p : BitVec 64) (idx : BitVec 32) (v : Arg Val i32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var p, .var p2.fst, ())) fun pa => .store (t := i32) v (.var pa.fst) k
private def vcLd32_64 (p idx : BitVec 64) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p, .var p1.fst, ())) fun pa => .load i32 (.var pa.fst) k
private def vcLd32C2 (p : BitVec 64) (c : BitVec 32) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var c, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p1.fst, .imm 2, ())) fun p2 =>
  .let_ (Op.mk (.mul i64) (.var p2.fst, .imm 4, ())) fun p3 =>
  .let_ (Op.mk (.add i64) (.var p, .var p3.fst, ())) fun pa => .load i32 (.var pa.fst) k
private def vcLd32C3i (p : BitVec 64) (c i : BitVec 32) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var c, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p1.fst, .imm 3, ())) fun p2 =>
  .let_ (Op.mk (.zext 32 64) (.var i, ())) fun p3 =>
  .let_ (Op.mk (.add i64) (.var p2.fst, .var p3.fst, ())) fun p4 =>
  .let_ (Op.mk (.mul i64) (.var p4.fst, .imm 4, ())) fun p5 =>
  .let_ (Op.mk (.add i64) (.var p, .var p5.fst, ())) fun pa => .load i32 (.var pa.fst) k
private def vcLd8 (p : BitVec 64) (idx : BitVec 32) (k : Val i8 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var p, .var p1.fst, ())) fun pa => .load i8 (.var pa.fst) k
private def vcClearViv (ar : BitVec 64) (cref : BitVec 32) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var cref, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var ar, .var p2.fst, ())) fun pa =>
  vcLd32 ar cref fun v =>
  .let_ (Op.mk (.not i32) (.imm 0x00100000, ())) fun nm =>
  .let_ (Op.mk (.and i32) (.var v, .var nm.fst, ())) fun nv =>
  .store (t := i32) (.var nv.fst) (.var pa.fst) k
private def vcCmpJnz {n : Nat} (op : CmpOp) (a b : Arg Val (.bits n))
    (e1 e2 : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.cmp op (.bits n) .bool rfl) (a, b, ())) fun c => .jnz (.var c.fst) e1 e2
private def vcSgn0Jnz (op : CmpOp) (x : BitVec 8) (e1 e2 : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun a =>
  .let_ (Op.mk (.sext 8 32) (.var x, ())) fun b =>
  .let_ (Op.mk (.sext 8 32) (.var a.fst, ())) fun c => vcCmpJnz op (.var b.fst) (.var c.fst) e1 e2

section StepComb
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {R : Mem 64 → Prop}
variable {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}

private theorem vc_ld_hdr {h : FullHdr} {hp val : BitVec 64} {off : Nat}
    {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) : wp Γ Q X (vcLdHdr hp off k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)

private theorem vc_st_hdr {h h' : FullHdr} {hp v0 : BitVec 64} {off : Nat}
    {v : Arg Val i64} {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X (vcStHdr hp off v k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem vc_ld32 {p : BitVec 64} {xs : List (BitVec 32)} {idx : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (vcLd32 p idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (vc_addr_u32 p idx) hlt hm hk
private theorem vc_st32 {p : BitVec 64} {xs : List (BitVec 32)} {idx : BitVec 32}
    {v : Arg Val i32} {k : Expr Val Cont [i64]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) p (xs.set idx.toNat v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (vcSt32 p idx v k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (vc_addr_u32 p idx) hlt hm hk
private theorem vc_ld32_64 {p idx : BitVec 64} {xs : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont [i64]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (vcLd32_64 p idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (vc_addr_u64 p idx) hlt hm hk
private theorem vc_ld32_c2 {p : BitVec 64} {xs : List (BitVec 32)} {c : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]} (hlt : c.toNat + 2 < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[c.toNat + 2]'hlt)) m) :
    wp Γ Q X (vcLd32C2 p c k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide) (vc_addr_c2 p c) hlt hm hk
private theorem vc_ld32_c3i {p : BitVec 64} {xs : List (BitVec 32)} {c i : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]} (hlt : c.toNat + 3 + i.toNat < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[c.toNat + 3 + i.toNat]'hlt)) m) :
    wp Γ Q X (vcLd32C3i p c i k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (vc_addr_c3i p c i) hlt hm hk
private theorem vc_ld8 {p : BitVec 64} {xs : List (BitVec 8)} {idx : BitVec 32}
    {k : Val i8 → Expr Val Cont [i64]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i8) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (vcLd8 p idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (vc_addr_u8 p idx) hlt hm hk

private theorem vc_jnz_ult (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : ¬ a.val.toNat < b.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (vcCmpJnz .ult a b e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (of_decide_eq_false hf))
private theorem vc_jnz_ugt (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (vcCmpJnz .ugt a b e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem vc_jnz_eq (hT : a.val = b.val → wp Γ Q X e₁ m)
    (hF : a.val ≠ b.val → wp Γ Q X e₂ m) : wp Γ Q X (vcCmpJnz .eq a b e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem vc_jnz_ne (hT : a.val ≠ b.val → wp Γ Q X e₁ m)
    (hF : a.val = b.val → wp Γ Q X e₂ m) : wp Γ Q X (vcCmpJnz .ne a b e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem vc_sgn0 {op : CmpOp} {x : BitVec 8}
    (hk : wp Γ Q X (vcCmpJnz op (.var (x.signExtend 32)) (.var 0#32) e₁ e₂) m) :
    wp Γ Q X (vcSgn0Jnz op x e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| hk
private theorem vc_sgn0_sgt {x : BitVec 8}
    (hT : (0#32).slt (x.signExtend 32) = true → wp Γ Q X e₁ m)
    (hF : (0#32).slt (x.signExtend 32) = false → wp Γ Q X e₂ m) :
    wp Γ Q X (vcSgn0Jnz .sgt x e₁ e₂) m :=
  vc_sgn0 <| head_wp_cmp_sgt rfl rfl <| head_wp_jnz rfl hT hF

end StepComb

/-! ## 2. Invariants & Pure Maintenance Lemmas -/

private def VcFull (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R
private def VcFalse0 (vs : ArrVals) (l : Nat) : Prop :=
  vs.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0
private def VcDecOk (cref : BitVec 32) (vs : ArrVals) (bound : Nat) : Prop :=
  ∀ L, 1 ≤ L → L ≤ bound →
    (vs.frame_dec[L]?.getD 0#32).toNat ^^^ 1 ∈ arenaClauseLits vs.arena cref.toNat
private def VcTmpFF (vs : ArrVals) (n : Nat) : Prop :=
  ∀ k < n, vs.values[(vs.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8
private def VcImpOk (h : FullHdr) (vs : ArrVals) (imp : BitVec 32) : Prop :=
  imp.toNat < 2 * h.cur_vars.toNat ∧ vs.values[imp.toNat]?.getD 0#8 = 1#8
private def VcFilterMem (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (ext0 : List (BitVec 64)) (tmp : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆ array (t := i32) h0.tmp_lits tmp ⋆
    array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.level vs0.level ⋆
    (array64 (hp - 2304#64) ext0 ⋆
      ArrSet h0 (vivFullArrs.filter (· ∉ [ArrayFieldTag.arena, .tmp_lits, .values, .level]))
        vs0 ⋆ R)
private def VcCov (vs0 : ArrVals) (cref : BitVec 32) (tmp : List (BitVec 32))
    (nsz_n i_n : Nat) : Prop :=
  ∀ j < i_n,
    (vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat ∈ (tmp.take nsz_n).map BitVec.toNat ∨
    VcFalse0 vs0 (vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat

private def VivClausePostQ (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (ext0 : List (BitVec 64)) (R : Mem 64 → Prop)
    (Q : Post [i64]) : Prop :=
  ∀ (rv : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    h0.CfgEq h' → M6Geom hp ext' → VivM6Rel ext0 ext' → DenseHdrBounds h' →
    ArrLensOk h' vivFullArrs vs' → CoreWitnessInv F0 F_cur h' vs' →
    VivFrameDecOk h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
    VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
    VivMrkZero h'.max_vars.toNat vs'.mark → h'.dense_mode = 0#64 →
    h'.cur_vars = h0.cur_vars → h'.probing = h0.probing → h'.fuel.toNat ≤ h0.fuel.toNat →
    h'.arena_len = h0.arena_len → h'.first_reducible = h0.first_reducible →
    h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
    h'.extend_len = h0.extend_len → (DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h' vs') →
    arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat →
    vs'.red_refs = vs0.red_refs → (∀ a, a ∉ vivFullArrs → vs' a = vs0 a) →
    vs'.glue_used[23]? = vs0.glue_used[23]? →
    (rv = 1#64 ∨ rv = 2#64 ∨ rv = 20#64) → (rv = 20#64 → F0.Unsat) →
    VcFull hp h' ext' vs' R m' → Q (rv, ()) m'

private def VivClauseCore (cref nsz : BitVec 32) (h : FullHdr) (vs : ArrVals) : Prop :=
  cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
  arenaClauseGarb vs.arena cref.toNat = false ∧
  nsz.toNat ≤ arenaClauseSize vs.arena cref.toNat ∧
  ((vs.tmp_lits.take nsz.toNat).map fun x => x.toNat / 2).Nodup ∧
  (∀ l ∈ (vs.tmp_lits.take nsz.toNat).map BitVec.toNat,
    l ∈ arenaClauseLits vs.arena cref.toNat) ∧
  (∀ l ∈ arenaClauseLits vs.arena cref.toNat,
    l ∈ (vs.tmp_lits.take nsz.toNat).map BitVec.toNat ∨ VcFalse0 vs l)

private def VcFilterInv (hp : BitVec 64) (cref : BitVec 32) (h0 : FullHdr) (vs0 : ArrVals)
    (ext0 : List (BitVec 64)) (R : Mem 64 → Prop) (nsz_n i_n : Nat) (mi : Mem 64) : Prop :=
  ∃ tmp : List (BitVec 32),
    tmp.length = h0.max_vars.toNat ∧ nsz_n ≤ i_n ∧
    ((tmp.take nsz_n).map fun x => x.toNat / 2).Nodup ∧
    (∀ k < nsz_n, ∃ j < i_n, tmp[k]? = vs0.arena[cref.toNat + 3 + j]?) ∧
    VcCov vs0 cref tmp nsz_n i_n ∧ VcFilterMem hp h0 vs0 ext0 tmp R mi

private def VcMainPre (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (cref nsz : BitVec 32) (h0 : FullHdr) (vs0 : ArrVals) (ext0 : List (BitVec 64))
    (R : Mem 64 → Prop) (m2 : Mem 64) : Prop :=
  ∃ (h2 : FullHdr) (vs2 : ArrVals),
    VivRel F0 F_cur hp h0 vs0 ext0 h2 vs2 ext0 ∧ h2.oom = 0#64 ∧
    nsz.toNat ≤ h2.max_vars.toNat ∧ VivClauseCore cref nsz h2 vs2 ∧ VcFull hp h2 ext0 vs2 R m2

private def VcBrkPost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (cref nsz : BitVec 32) (h0 : FullHdr) (vs0 : ArrVals) (ext0 : List (BitVec 64))
    (R : Mem 64 → Prop) (s : BitVec 32 × Bool × BitVec 32 × BitVec 64) (mb : Mem 64) : Prop :=
  ∃ (hb : FullHdr) (vsb : ArrVals) (extb : List (BitVec 64)),
    VivRel F0 F_cur hp h0 vs0 ext0 hb vsb extb ∧ hb.oom = 0#64 ∧
    VivClauseCore cref nsz hb vsb ∧
    (hb.cur_level.toNat = nsz.toNat → VcDecOk cref vsb hb.cur_level.toNat) ∧
    (s.2.2.1 ≠ 0xFFFFFFFF#32 → s.1 ≠ nsz) ∧ (s.2.1 = true → VivConflictOk F_cur hb vsb) ∧
    (s.2.1 = false → s.2.2.1 ≠ 0xFFFFFFFF#32 → VcImpOk hb vsb s.2.2.1) ∧
    (s.2.1 = false → s.2.2.1 = 0xFFFFFFFF#32 → s.1 = nsz →
      hb.confl_type = 0#64 ∧
      ∀ l ∈ arenaClauseLits vsb.arena cref.toNat, vsb.values[l]?.getD 0#8 = 0xFF#8) ∧
    VcFull hp hb extb vsb R mb

private def VcLoopInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (cref nsz : BitVec 32) (h0 : FullHdr) (vs0 : ArrVals) (ext0 : List (BitVec 64))
    (R : Mem 64 → Prop) (s : BitVec 32 × BitVec 32 × BitVec 64) (mi : Mem 64) : Prop :=
  ∃ (hb : FullHdr) (vsb : ArrVals) (extb : List (BitVec 64)),
    VivRel F0 F_cur hp h0 vs0 ext0 hb vsb extb ∧ hb.oom = 0#64 ∧
    s.1.toNat ≤ nsz.toNat ∧ s.2.1 = 0xFFFFFFFF#32 ∧ s.2.2.toNat = s.1.toNat ∧
    hb.confl_type = 0#64 ∧ VivClauseCore cref nsz hb vsb ∧
    VcDecOk cref vsb (min hb.cur_level.toNat s.2.2.toNat) ∧
    (∀ k < s.1.toNat, vsb.values[(vsb.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 ∧
      (s.2.2.toNat < hb.cur_level.toNat →
        (vsb.level[(vsb.tmp_lits[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ s.2.2.toNat)) ∧
    VcFull hp hb extb vsb R mi

private def VcReusePost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (cref nsz i lit : BitVec 32) (rlvl : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (ext0 : List (BitVec 64)) (R : Mem 64 → Prop) (s : BitVec 32 × BitVec 64) (mj : Mem 64) :
    Prop :=
  i = s.1 ∧ s.2 = rlvl + 1#64 ∧
  ∃ (hj : FullHdr) (vsj : ArrVals) (extj : List (BitVec 64)),
    VivRel F0 F_cur hp h0 vs0 ext0 hj vsj extj ∧ hj.oom = 0#64 ∧ hj.confl_type = 0#64 ∧
    hj.cur_level.toNat ≤ i.toNat ∧ VivClauseCore cref nsz hj vsj ∧
    VcDecOk cref vsj hj.cur_level.toNat ∧ VcTmpFF vsj i.toNat ∧
    vsj.tmp_lits[i.toNat]?.getD 0#32 = lit ∧ VcFull hp hj extj vsj R mj

section VivMaint
variable {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
  {cref sz nsz i lit : BitVec 32} {rlvl : BitVec 64}
  {h0 : FullHdr} {vs0 : ArrVals} {ext0 : List (BitVec 64)} {R : Mem 64 → Prop}

private theorem vc_ret_done {h : FullHdr} {vs : ArrVals} {ext : List (BitVec 64)}
    {Q : Post [i64]} {rv : BitVec 64} {m : Mem 64}
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext)
    (hret : rv = 1#64 ∨ rv = 2#64 ∨ rv = 20#64) (huns : rv = 20#64 → F0.Unsat)
    (hQ : VivClausePostQ F0 F_cur hp h0 vs0 ext0 R Q) (hm : VcFull hp h ext vs R m) :
    Q (rv, ()) m :=
  viv_rel_ret_done r hret huns Q hQ hm

private theorem vc_tmp_mem {h : FullHdr} {vs : ArrVals} {ext : List (BitVec 64)} {k : Nat}
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext) (hsz : nsz.toNat ≤ h.max_vars.toNat)
    (hcore : VivClauseCore cref nsz h vs) (hk : k < nsz.toNat) :
    (vs.tmp_lits[k]?.getD 0#32).toNat ∈ arenaClauseLits vs.arena cref.toNat :=
  hcore.2.2.2.2.1 _ (viv_clause_tmp_mem_take ((r.lens .tmp_lits (by decide)).symm ▸ hsz) hk)

private theorem vc_tmp_lt {h : FullHdr} {vs : ArrVals} {ext : List (BitVec 64)} {k : Nat}
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext) (hsz : nsz.toNat ≤ h.max_vars.toNat)
    (hcore : VivClauseCore cref nsz h vs) (hk : k < nsz.toNat) :
    (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
  r.core.arena.lits_lt cref.toNat hcore.1 hcore.2.1 _ (vc_tmp_mem r hsz hcore hk)

private theorem vc_core_of_bt {hb hbt : FullHdr} {vsb vsbt : ArrVals}
    {extb : List (BitVec 64)} {targ : BitVec 64}
    (rb : VivRel F0 F_cur hp h0 vs0 ext0 hb vsb extb)
    (rbt : VivRel F0 F_cur hp h0 vs0 ext0 hbt vsbt extb)
    (hcore : VivClauseCore cref nsz hb vsb) (hun : ∀ a, a ∉ vivUnreasonArrs → vsbt a = vsb a)
    (hpres : ∀ l < 2 * hb.cur_vars.toNat, (vsb.level[l / 2]?.getD 0#32).toNat ≤ targ.toNat →
      vsbt.values[l]?.getD 0#8 = vsb.values[l]?.getD 0#8 ∧
      (vsbt.level[l / 2]?.getD 0#32).toNat = (vsb.level[l / 2]?.getD 0#32).toNat) :
    VivClauseCore cref nsz hbt vsbt := by
  rcases hcore with ⟨hcr, hng, hsz_ar, hnd, htmp_sub, har_sub⟩
  have har : vsbt.arena = vsb.arena := hun .arena (by decide)
  have htmp : vsbt.tmp_lits = vsb.tmp_lits := hun .tmp_lits (by decide)
  refine ⟨by rw [rbt.refs, ← rb.refs]; exact hcr, by rw [har]; exact hng,
    by rw [har]; exact hsz_ar, by rw [htmp]; exact hnd, by rw [htmp, har]; exact htmp_sub,
    fun l hl => ?_⟩
  rw [har] at hl
  rcases har_sub l hl with hmem | ⟨hff, hlv0⟩
  · exact Or.inl (by rw [htmp]; exact hmem)
  · have ⟨hv, hlv⟩ := hpres l (rb.core.arena.lits_lt cref.toNat hcr hng l hl)
      (hlv0.symm ▸ Nat.zero_le _)
    exact Or.inr ⟨hv.trans hff, hlv.trans hlv0⟩

private theorem vc_reuse_hit_inv {hb : FullHdr} {vsb : ArrVals} {extb : List (BitVec 64)}
    {mi : Mem 64} (rb : VivRel F0 F_cur hp h0 vs0 ext0 hb vsb extb) (hoomb : hb.oom = 0#64)
    (hcf0 : hb.confl_type = 0#64) (hsz_le : nsz.toNat ≤ hb.max_vars.toNat)
    (hi_lt : i.toNat < nsz.toNat) (hrl_eq : rlvl.toNat = i.toNat)
    (hrl_lt : rlvl.toNat < hb.cur_level.toNat) (hcore : VivClauseCore cref nsz hb vsb)
    (hdec : VcDecOk cref vsb (min hb.cur_level.toNat rlvl.toNat))
    (hff : ∀ k < i.toNat, vsb.values[(vsb.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 ∧
      (rlvl.toNat < hb.cur_level.toNat →
        (vsb.level[(vsb.tmp_lits[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ rlvl.toNat))
    (hlit_get : vsb.tmp_lits[i.toNat]?.getD 0#32 = lit)
    (hfd_get : vsb.frame_dec[(rlvl + 1#64).toNat]?.getD 0#32 = lit ^^^ 1#32)
    (hmi : VcFull hp hb extb vsb R mi) :
    VcLoopInv F0 F_cur hp cref nsz h0 vs0 ext0 R (i + 1#32, 0xFFFFFFFF#32, rlvl + 1#64) mi := by
  have hi1 := vc_add1_32 hi_lt hsz_le rb.bounds.max_vars_lt
  have hr1 := vc_add1_64 (hrl_eq.symm ▸ Nat.le_of_lt hi_lt) hsz_le rb.bounds.max_vars_lt
  obtain ⟨hff_lit, hlvl_lit⟩ := viv_clause_fdec_reuse_ff rb.core rb.fdec
    (hr1.symm ▸ Nat.succ_le_succ (Nat.zero_le _)) (hr1.symm ▸ Nat.succ_le_of_lt hrl_lt) hfd_get
  refine ⟨hb, vsb, extb, rb, hoomb, hi1.symm ▸ Nat.succ_le_of_lt hi_lt, rfl,
    by rw [hr1, hi1, hrl_eq], hcf0, hcore, fun L h1L hL => ?_, fun k hk => ?_, hmi⟩
  · have hL' : L ≤ rlvl.toNat + 1 := hr1 ▸ Nat.le_trans hL (Nat.min_le_right _ _)
    by_cases htop : L = rlvl.toNat + 1
    · rw [htop, ← hr1, hfd_get, bv32_xor1_toNat, nat_xor1_xor1]
      exact hlit_get ▸ vc_tmp_mem rb hsz_le hcore hi_lt
    · exact hdec L h1L (Nat.le_min.mpr ⟨Nat.le_trans hL (Nat.min_le_left _ _),
        vc_le_succ_ne hL' htop⟩)
  · rw [hi1] at hk
    by_cases hki : k = i.toNat
    · subst hki; rw [hlit_get]; exact ⟨hff_lit, fun _ => Nat.le_of_eq hlvl_lit⟩
    · have ⟨hf, hlv⟩ := hff k (vc_lt_succ_ne hk hki)
      exact ⟨hf, fun _ => Nat.le_trans (hlv hrl_lt) (hr1.symm ▸ Nat.le_succ _)⟩

private theorem vc_loop_step_inv {h : FullHdr} {vs : ArrVals} {ext : List (BitVec 64)}
    {m : Mem 64} (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext) (hoom : h.oom = 0#64)
    (hcf : h.confl_type = 0#64) (hcl : h.cur_level.toNat ≤ i.toNat + 1)
    (hsz_le : nsz.toNat ≤ h.max_vars.toNat) (hi_lt : i.toNat < nsz.toNat)
    (hrl_eq : rlvl.toNat = i.toNat) (hcore : VivClauseCore cref nsz h vs)
    (hdec : VcDecOk cref vs h.cur_level.toNat) (hff : VcTmpFF vs (i.toNat + 1))
    (hm : VcFull hp h ext vs R m) :
    VcLoopInv F0 F_cur hp cref nsz h0 vs0 ext0 R (i + 1#32, 0xFFFFFFFF#32, rlvl + 1#64) m := by
  have hi1 := vc_add1_32 hi_lt hsz_le r.bounds.max_vars_lt
  have hr1 := vc_add1_64 (hrl_eq.symm ▸ Nat.le_of_lt hi_lt) hsz_le r.bounds.max_vars_lt
  exact ⟨h, vs, ext, r, hoom, hi1.symm ▸ Nat.succ_le_of_lt hi_lt, rfl, by rw [hr1, hi1, hrl_eq],
    hcf, hcore, fun Lv h1L hL => hdec Lv h1L (Nat.le_trans hL (Nat.min_le_left _ _)),
    fun k hk => ⟨hff k (hi1 ▸ hk),
      fun hlt => absurd hlt (Nat.not_lt.mpr (by rw [hr1, hrl_eq]; exact hcl))⟩,
    hm⟩

private theorem vc_brk_early {confl : Bool} {implied : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {ext : List (BitVec 64)} {mb : Mem 64}
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext) (hoom : h.oom = 0#64)
    (hi_lt : i.toNat < nsz.toNat) (hcore : VivClauseCore cref nsz h vs)
    (hdec : h.cur_level.toNat = nsz.toNat → VcDecOk cref vs h.cur_level.toNat)
    (hcok : confl = true → VivConflictOk F_cur h vs)
    (himp : confl = false → implied ≠ 0xFFFFFFFF#32 → VcImpOk h vs implied)
    (hm : VcFull hp h ext vs R mb) :
    VcBrkPost F0 F_cur hp cref nsz h0 vs0 ext0 R (i, confl, implied, rlvl) mb :=
  have hne : i ≠ nsz := fun heq => Nat.ne_of_lt hi_lt (congrArg BitVec.toNat heq)
  ⟨h, vs, ext, r, hoom, hcore, hdec, fun _ => hne, hcok, himp, fun _ _ heq => absurd heq hne, hm⟩

end VivMaint

/-! ## 3. Phase WP Proofs -/

private def vcDecidePropE (hp ftrl fdec : BitVec 64) (cref lit : BitVec 32)
    (e_brk : Expr Val Cont [i64]) (k : Val i64 → Tup Val [i64] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  vcLdHdr hp 160 fun cl =>
  .let_ (Op.mk (.add i64) (.var cl, .imm 1, ())) fun nlvl =>
  vcLdHdr hp 768 fun mv =>
  vcCmpJnz .ugt (.var nlvl.fst) (.var mv) e_brk
    (.let_ (Op.mk (.mul i64) (.var nlvl.fst, .imm 4, ())) fun p1 =>
    .let_ (Op.mk (.add i64) (.var ftrl, .var p1.fst, ())) fun pa1 =>
    vcLdHdr hp 144 fun te =>
    .let_ (Op.mk (.trunc 64 32) (.var te, ())) fun te32 =>
    .store (t := i32) (.var te32.fst) (.var pa1.fst)
      (.let_ (Op.mk (.mul i64) (.var nlvl.fst, .imm 4, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var fdec, .var p2.fst, ())) fun pa2 =>
      .let_ (Op.mk (.xor i32) (.var lit, .imm 1, ())) fun nlit1 =>
      .store (t := i32) (.var nlit1.fst) (.var pa2.fst)
        (vcStHdr hp 160 (.var nlvl.fst)
          (.let_ (Op.mk (.xor i32) (.var lit, .imm 1, ())) fun nlit2 =>
          .call "kissat_assign" (as := [i64, i32, i32]) (bs := [])
            (.var hp, .var nlit2.fst, .imm 0xFFFFFFFF, ()) fun _ =>
          vcLdHdr hp 152 fun p_start =>
          .let_ (Op.mk (.zext 32 64) (.var cref, ())) fun cr64 =>
          .call "kissat_propagate_ignore" (as := [i64, i64]) (bs := [i64])
            (.var hp, .var cr64.fst, ()) fun pr => k p_start pr))))

private def vcMiScanE (hp tmp_p val_p p_start : BitVec 64) (nsz imp : BitVec 32)
    (k_after : Tup Val [i32, i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  vcLdHdr hp 360 fun tpos =>
  .group (sig := [[i32, i32]]) (fun _ => .cons k_after .nil) fun brk =>
  .group (sig := [[i32]])
    (fun lp => .cons (fun s =>
      vcCmpJnz .ult (.var s.fst) (.var nsz)
        (vcLd32 tmp_p s.fst fun ol =>
        .group (sig := [[]])
          (fun _ => .cons (fun _ =>
            .let_ (Op.mk (.add i32) (.var s.fst, .imm 1, ())) fun mi1 =>
            .jump lp.fst (.var mi1.fst, ())) .nil)
          fun j =>
        vcLd8 val_p ol fun ov =>
        vcSgn0Jnz .sgt ov
          (.let_ (Op.mk (.lshr i32) (.var ol, .imm 1, ())) fun ov2 =>
          vcLd32 tpos ov2.fst fun tp =>
          .let_ (Op.mk (.zext 32 64) (.var tp, ())) fun tp64 =>
          vcCmpJnz .uge (.var tp64.fst) (.var p_start)
            (.jump brk.fst (.var ol, .var s.fst, ())) (.jump j.fst ()))
          (.jump j.fst ()))
        (.jump brk.fst (.var imp, .var s.fst, ()))) .nil)
    fun lp => .jump lp.fst (.imm 0, ())

section VivPhases
variable {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
  {cref sz nsz : BitVec 32} {h0 : FullHdr} {vs0 : ArrVals} {ext0 : List (BitVec 64)}
  {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}

private theorem vc_clear_viv_full {h : FullHdr} {vs : ArrVals} {ext : List (BitVec 64)}
    {m : Mem 64} {k : Expr Val Cont [i64]} (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext)
    (hcr0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hm : VcFull hp h ext vs R m)
    (hk : ∀ vs' m', VivRel F0 F_cur hp h0 vs0 ext0 h vs' ext →
      VcFull hp h ext vs' R m' → wp Γ Q X k m') :
    wp Γ Q X (vcClearViv h0.arena cref k) m := by
  have hcr : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := r.refs.symm ▸ hcr0
  have hlt := vc_cref_lt (by decide : 0 < 3) (r.core.arena.refs_wf cref.toNat hcr).1
    r.bounds.arena_len_le (r.lens .arena (by decide))
  have hmc := viv_arena_carve hm; rw [vc_cfg_ar r.cfg] at hmc
  exact head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    vc_ld32 hlt (sep_f2 hmc) <| head_wp_not_bits rfl <| head_wp_and rfl rfl <|
    wp_store_array (t := i32) (by decide) (vc_addr_u32 h0.arena cref) hlt (sep_f2 hmc)
      fun m' hm' => hk _ m' (viv_rel_clear_viv r hcr hlt)
        (viv_arena_merge ((vc_cfg_ar r.cfg).symm ▸ sep_u2 hm'))

private theorem vc_ret_12 {h : FullHdr} {vs : ArrVals} {ext : List (BitVec 64)}
    {rv : BitVec 64} {m : Mem 64} (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext)
    (hrv : rv = 1#64 ∨ rv = 2#64) (hQ : VivClausePostQ F0 F_cur hp h0 vs0 ext0 R Q)
    (hm : VcFull hp h ext vs R m) : wp Γ Q X (.ret (.imm rv, ())) m :=
  head_wp_ret rfl <| vc_ret_done r (hrv.imp id Or.inl)
    (fun h20 => hrv.elim (fun h1 => by cases h1.symm.trans h20)
      (fun h2 => by cases h2.symm.trans h20)) hQ hm

private theorem vc_after_loop_wp
    (hBest : Γ.Has "kissat_vivify_best_implied" vivBestImpliedSpec)
    (hFinish : Γ.Has "kissat_vivify_finish" vivFinishSpec)
    {i_b implied : BitVec 32} {confl : Bool} {rlvl : BitVec 64} {mb : Mem 64}
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (hcr0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hsz_le0 : nsz.toNat ≤ h0.max_vars.toNat)
    (hQ : VivClausePostQ F0 F_cur hp h0 vs0 ext0 R Q)
    (hbrk : VcBrkPost F0 F_cur hp cref nsz h0 vs0 ext0 R (i_b, confl, implied, rlvl) mb) :
    wp Γ Q X
      (.group (sig := [[i32]])
        (fun _ => .cons (fun p =>
          .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var i_b, .var nsz, ())) fun ad =>
          .call "kissat_vivify_finish" (as := [i64, i32, i32, .bool, i32, .bool]) (bs := [i64])
            (.var hp, .var cref, .var nsz, .var confl, .var p.fst, .var ad.fst, ()) fun fr =>
          .group (sig := [[]]) (fun _ => .cons (fun _ => .ret (.var fr.fst, ())) .nil) fun j =>
            vcCmpJnz .ne (.var fr.fst) (.imm 2)
              (vcCmpJnz .ne (.var fr.fst) (.imm 20)
                (vcLd32 h0.arena cref fun hv =>
                .let_ (Op.mk (.and i32) (.var hv, .imm 0x00080000, ())) fun gb =>
                vcCmpJnz .eq (.var gb.fst) (.imm 0)
                  (vcClearViv h0.arena cref (.jump j.fst ())) (.jump j.fst ()))
                (.jump j.fst ()))
              (.jump j.fst ())) .nil)
        fun j =>
          vcCmpJnz .ne (.var implied) (.imm 0xFFFFFFFF)
            (.call "kissat_vivify_best_implied" (as := [i64, i32]) (bs := [i32])
              (.var hp, .var nsz, ()) fun bi => .jump j.fst (.var bi.fst, ()))
            (.jump j.fst (.var implied, ()))) mb := by
  rcases hbrk with ⟨hb, vsb, extb, rb, hoomb, hcore, hdec_b, hne_imp_b, hcok_b, himp_b, hall_b, hmb⟩
  have hsz_le_b : nsz.toNat ≤ hb.max_vars.toNat := (vc_cfg_mv rb.cfg).symm ▸ hsz_le0
  refine wp_join_state (fun imp_f : BitVec 32 => (imp_f, ()))
    (fun imp_f m_f => m_f = mb ∧ (confl = false → imp_f ≠ 0xFFFFFFFF#32 → VcImpOk hb vsb imp_f) ∧
      (confl = false → imp_f = 0xFFFFFFFF#32 → i_b = nsz →
        hb.confl_type = 0#64 ∧
        ∀ l ∈ arenaClauseLits vsb.arena cref.toNat, vsb.values[l]?.getD 0#8 = 0xFF#8)) ?_ ?_
  · rintro _ imp_f m_f ⟨rfl, himp_f, hall_f⟩
    rw [Blocks.get_here]; dsimp only
    refine head_wp_cmp_eq rfl rfl <| viv_rel_finish_call hFinish hdw0 rb hoomb hsz_le_b
      hcore.1 hcore.2.1 hcore.2.2.1 hcore.2.2.2.1 hcore.2.2.2.2.1 hcore.2.2.2.2.2
      (fun _ hcl => viv_clause_fdec_to_trail_dec rb.core rb.fdec (hdec_b hcl)) hcok_b himp_f
      (fun hc hi heq => hall_f hc hi (beq_iff_eq.mp heq)) hmb _ fun rv extf hf vsf mf rf hretf
      hunsf hmf => ?_
    dsimp only
    refine wp_join0 (fun mend => Q (rv, ()) mend)
      (fun _ mend hm_end => by rw [Blocks.get_here]; exact head_wp_ret rfl hm_end) fun _ hJf => ?_
    have hdone : Q (rv, ()) mf := vc_ret_done rf hretf hunsf hQ hmf
    have hcr_f : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat := rf.refs.symm ▸ hcr0
    have hcref_lt := vc_cref_lt (by decide : 0 < 3) (rf.core.arena.refs_wf cref.toNat hcr_f).1
      rf.bounds.arena_len_le (rf.lens .arena (by decide))
    refine vc_jnz_ne (fun _ => vc_jnz_ne (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl (hJf mf hdone)))
      (fun _ => head_wp_jump rfl rfl (hJf mf hdone))
    have hmf_c := viv_arena_carve hmf; rw [vc_cfg_ar rf.cfg] at hmf_c
    refine vc_ld32 hcref_lt (sep_f2 hmf_c) <| head_wp_and rfl rfl <|
      vc_jnz_eq (fun _ => vc_clear_viv_full rf hcr0 hmf fun _ mf' rf' hmf' =>
          head_wp_jump rfl rfl (hJf mf' (vc_ret_done rf' hretf hunsf hQ hmf')))
        (fun _ => head_wp_jump rfl rfl (hJf mf hdone))
  · intro _ hJ
    refine vc_jnz_ne (fun hne_imp => ?_)
      (fun _ => head_wp_jump rfl rfl (hJ implied mb ⟨rfl, himp_b, hall_b⟩))
    exact viv_rel_best_call hBest rb hsz_le_b (fun k hk => vc_tmp_lt rb hsz_le_b hcore hk) hmb _
      fun bi hbi => head_wp_jump rfl rfl (hJ bi mb ⟨rfl, fun _ hne => hbi hne,
        fun _ _ heq => absurd heq (hne_imp_b hne_imp)⟩)

private theorem vc_decide_prop_step
    (hAssign : Γ.Has "kissat_assign" Backtrack.assignSpec)
    (hProp : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    {ftrl fdec : BitVec 64} {i lit : BitVec 32} {hj : FullHdr} {vsj : ArrVals}
    {extj : List (BitVec 64)} {mj : Mem 64} {e_brk : Expr Val Cont [i64]}
    {k : Val i64 → Tup Val [i64] → Expr Val Cont [i64]}
    (hdw0 : DenseWatchLargeOk h0 vs0) (rj : VivRel F0 F_cur hp h0 vs0 ext0 hj vsj extj)
    (hoomj : hj.oom = 0#64) (hcfj : hj.confl_type = 0#64) (hcl_j : hj.cur_level.toNat ≤ i.toNat)
    (hsz_le_j : nsz.toNat ≤ hj.max_vars.toNat) (hi_lt : i.toNat < nsz.toNat)
    (hcore_j : VivClauseCore cref nsz hj vsj) (hdec_j : VcDecOk cref vsj hj.cur_level.toNat)
    (hff_j : VcTmpFF vsj i.toNat) (hlit_j : vsj.tmp_lits[i.toNat]?.getD 0#32 = lit)
    (hlit_lt_j : lit.toNat < 2 * hj.cur_vars.toNat) (hbv0 : vsj.values[lit.toNat]?.getD 0#8 = 0#8)
    (hft_j : hj.frame_trail = ftrl) (hfd_j : hj.frame_dec = fdec)
    (hmj : VcFull hp hj extj vsj R mj)
    (hk : ∀ (p_start pr : BitVec 64) (ext_p : List (BitVec 64)) (hp_r : FullHdr)
      (vs_p : ArrVals) (m_p : Mem 64),
      VivRel F0 F_cur hp h0 vs0 ext0 hp_r vs_p ext_p → VivClauseCore cref nsz hp_r vs_p →
      VcDecOk cref vs_p hp_r.cur_level.toNat → VcTmpFF vs_p (i.toNat + 1) →
      hp_r.cur_level.toNat = hj.cur_level.toNat + 1 → (pr = 0#64 ∨ pr = 1#64 ∨ pr = 2#64) →
      (pr = 0#64 → hp_r.confl_type = 0#64 ∧ hp_r.oom = 0#64) →
      (pr = 1#64 → hp_r.oom = 0#64 ∧ VivConflictOk F_cur hp_r vs_p) →
      VcFull hp hp_r ext_p vs_p R m_p → wp Γ Q X (k p_start (pr, ())) m_p) :
    wp Γ Q X (vcDecidePropE hp ftrl fdec cref lit e_brk k) mj := by
  have hnl1 := vc_add1_64 (Nat.le_trans hcl_j (Nat.le_of_lt hi_lt)) hsz_le_j rj.bounds.max_vars_lt
  have hnl_le : (hj.cur_level + 1#64).toNat ≤ hj.max_vars.toNat :=
    hnl1.symm ▸ Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hcl_j hi_lt)) hsz_le_j
  have hnl_ft : (hj.cur_level + 1#64).toNat < vsj.frame_trail.length :=
    (rj.lens .frame_trail (by decide)).symm ▸ Nat.lt_succ_of_le hnl_le
  have hnl_fd : (hj.cur_level + 1#64).toNat < vsj.frame_dec.length :=
    (rj.lens .frame_dec (by decide)).symm ▸ Nat.lt_succ_of_le hnl_le
  have hmj_f := viv_frame_carve hmj; rw [hft_j, hfd_j] at hmj_f
  refine vc_ld_hdr (by decide) (FullHdr.slice_cur_level hj) (sep3_1 hmj_f) <|
    head_wp_add rfl rfl <| vc_ld_hdr (by decide) (FullHdr.slice_max_vars hj) (sep3_1 hmj_f) <|
    vc_jnz_ugt (fun hgt => absurd hgt (Nat.not_lt.mpr hnl_le)) fun _ =>
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    vc_ld_hdr (by decide) (FullHdr.slice_trail_end hj) (sep3_1 hmj_f) <|
    head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i32) (by decide) (vc_addr_u64 ftrl _) hnl_ft (sep_f2 (sep_f1 hmj_f))
      fun _ hm_ft =>
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_xor rfl rfl <|
    wp_store_array (t := i32) (by decide) (vc_addr_u64 fdec _) hnl_fd
      (sep_f2 (sep_u1 (sep_u2 hm_ft))) fun _ hm_fd =>
    vc_st_hdr (by decide) (FullHdr.slice_cur_level hj) (FullHdr.set_cur_level_toBytes hj _)
      (sep3_1 (sep_u2 hm_fd)) fun _ hm_cl => head_wp_xor rfl rfl <| ?_
  have hm_as := viv_frame_merge (rfl : hj.CfgEq (hj.set_cur_level (hj.cur_level + 1#64)))
    (hft_j.symm ▸ hfd_j.symm ▸ sep3_1u hm_cl)
  refine viv_rel_assign_call hAssign (.var (lit ^^^ 1#32)) (.imm 0xFFFFFFFF) rj rfl
    (by dsimp only [Arg.val]; rw [bv32_xor1_toNat]; exact xor1_lt_two_mul hlit_lt_j)
    (viv_clause_val0_xor1 rj.core hlit_lt_j hbv0) hm_as _ fun m_a r_a hnl1_a hm_a =>
    vc_ld_hdr (by decide) (FullHdr.slice_propagated _) (sep3_1 hm_a) <|
    head_wp_zext rfl (by decide) <|
    viv_rel_prop_call hProp (.var (BitVec.setWidth 64 cref)) r_a hdw0 hm_a _
      fun pr ext_p hp_r vs_p m_p r_p hprop _ hm_p => ?_
  dsimp only
  have ⟨hcr_j, hng_j, hsz_ar_j, hnd_j, htmp_sub_j, har_sub_j⟩ := hcore_j
  have hlit_mem : lit.toNat ∈ arenaClauseLits vsj.arena cref.toNat :=
    hlit_j ▸ vc_tmp_mem rj hsz_le_j hcore_j hi_lt
  have hvl_lt : lit.toNat < vsj.values.length :=
    (rj.lens .values (by decide)).symm ▸ vc_lit_lt_2mv hlit_lt_j rj.bounds.cur_vars_le
  obtain ⟨hdec_lit, hdec_pres, hdec_lvl0⟩ := viv_clause_decide_pres (vs := vsj) rj.core
    hlit_lt_j hvl_lt hbv0
  have htl_p : vs_p.tmp_lits = vsj.tmp_lits := hprop.unowned .tmp_lits (by decide)
  have hfd_p : vs_p.frame_dec = vsj.frame_dec.set (hj.cur_level + 1#64).toNat (lit ^^^ 1#32) :=
    hprop.unowned .frame_dec (by decide)
  have hperm := hprop.arena_perm.2 cref.toNat hcr_j
  have hcl_p : hp_r.cur_level.toNat = hj.cur_level.toNat + 1 := hprop.cur_level ▸ hnl1_a
  have hff_ne0 : (0xFF#8 : BitVec 8) ≠ 0#8 := by decide
  refine hk _ pr ext_p hp_r vs_p m_p r_p
    ⟨by rw [r_p.refs, ← rj.refs]; exact hcr_j, hperm.2.1.trans hng_j, hperm.1.symm ▸ hsz_ar_j,
      htl_p.symm ▸ hnd_j, fun l hl => hperm.2.2.mem_iff.mpr (htmp_sub_j l (htl_p ▸ hl)),
      fun l hl => ?_⟩
    (fun Lv h1L hL => ?_) (fun k hk_i => ?_) hcl_p hprop.ret
    (fun h0 => ⟨(hprop.on_0 h0).2.1 hcfj, (hprop.on_0 h0).2.2 hoomj⟩) hprop.on_1 hm_p
  · have hl_j := hperm.2.2.mem_iff.mp hl
    rcases har_sub_j l hl_j with hmem | ⟨hff, hlv0⟩
    · exact Or.inl (htl_p.symm ▸ hmem)
    · have hlt_l := rj.core.arena.lits_lt cref.toNat hcr_j hng_j l hl_j
      have hff_a := hdec_pres l hlt_l hff
      have hne0 := hff_a.symm ▸ hff_ne0
      exact Or.inr ⟨by rw [hprop.values_pres l hlt_l hne0]; exact hff_a,
        by rw [hprop.level_pres_vals l hlt_l hne0]; exact hdec_lvl0 l hlt_l hff hlv0⟩
  · rw [hfd_p]; rw [hcl_p] at hL; apply hperm.2.2.mem_iff.mpr
    by_cases htop : Lv = hj.cur_level.toNat + 1
    · rw [hnl1_a, htop, List.getElem?_set_self (hnl1_a ▸ hnl_fd), Option.getD_some,
        bv32_xor1_toNat, nat_xor1_xor1]; exact hlit_mem
    · rw [hnl1_a, List.getElem?_set_ne (Ne.symm htop)]
      exact hdec_j Lv h1L (vc_le_succ_ne hL htop)
  · rw [htl_p]
    by_cases hki : k = i.toNat
    · subst hki; rw [hlit_j, hprop.values_pres lit.toNat hlit_lt_j (hdec_lit.symm ▸ hff_ne0)]
      exact hdec_lit
    · have hk_lt := vc_lt_succ_ne hk_i hki
      have hk_lt_cv := vc_tmp_lt rj hsz_le_j hcore_j (Nat.lt_trans hk_lt hi_lt)
      have hff_a := hdec_pres _ hk_lt_cv (hff_j k hk_lt)
      rw [hprop.values_pres _ hk_lt_cv (hff_a.symm ▸ hff_ne0)]; exact hff_a

private theorem vc_mi_scan_wp {tmp_p val_p p_start : BitVec 64} {hp_r : FullHdr} {vs_p : ArrVals}
    {ext_p : List (BitVec 64)} {m_p : Mem 64}
    {k_after : Tup Val [i32, i32] → Expr Val Cont [i64]}
    (r_p : VivRel F0 F_cur hp h0 vs0 ext0 hp_r vs_p ext_p)
    (hsz_le_p : nsz.toNat ≤ hp_r.max_vars.toNat) (hcore_p : VivClauseCore cref nsz hp_r vs_p)
    (htmp_p : hp_r.tmp_lits = tmp_p) (hval_p : hp_r.values = val_p)
    (hm_p : VcFull hp hp_r ext_p vs_p R m_p)
    (hk : ∀ imp_m mi_e : BitVec 32, (imp_m ≠ 0xFFFFFFFF#32 → VcImpOk hp_r vs_p imp_m) →
      wp Γ Q X (k_after (imp_m, mi_e, ())) m_p) :
    wp Γ Q X (vcMiScanE hp tmp_p val_p p_start nsz 0xFFFFFFFF#32 k_after) m_p := by
  have htl_p : vs_p.tmp_lits.length = hp_r.max_vars.toNat := r_p.lens .tmp_lits (by decide)
  have hvl_p : vs_p.values.length = 2 * hp_r.max_vars.toNat := r_p.lens .values (by decide)
  have htp_p : vs_p.trail_pos.length = hp_r.max_vars.toNat := r_p.lens .trail_pos (by decide)
  have hm_mi := viv_mi_carve hm_p; rw [htmp_p, hval_p] at hm_mi
  refine vc_ld_hdr (by decide) (FullHdr.slice_trail_pos hp_r) (sep3_1 hm_p) <|
    wp_while_break_state (fun b : BitVec 32 × BitVec 32 => (b.1, b.2, ()))
      (fun b me => m_p = me ∧ (b.1 ≠ 0xFFFFFFFF#32 → VcImpOk hp_r vs_p b.1))
      (fun mi : BitVec 32 => (mi, ())) (fun mi => nsz.toNat - mi.toNat)
      (fun mi m_i => m_p = m_i ∧ mi.toNat ≤ nsz.toNat)
      (fun _ ⟨imp_m, mi_e⟩ me ⟨rfl, himp_m⟩ => by
        rw [Blocks.get_here]; exact hk imp_m mi_e himp_m)
      ?_ (fun _ _ _ hLm => head_wp_jump rfl rfl (hLm 0#32 m_p ⟨rfl, Nat.zero_le _⟩))
  rintro _ _ mi m_i hBm hRm ⟨rfl, _⟩
  rw [Blocks.get_here]; dsimp only at hRm ⊢
  refine vc_jnz_ult (fun hmi_lt => ?_) fun _ => head_wp_jump rfl rfl <|
    hBm (0xFFFFFFFF#32, mi) m_p ⟨rfl, fun h => absurd rfl h⟩
  have hmi_lt : mi.toNat < nsz.toNat := hmi_lt
  have hmi_tl : mi.toNat < vs_p.tmp_lits.length := htl_p.symm ▸ Nat.lt_of_lt_of_le hmi_lt hsz_le_p
  let ol := vs_p.tmp_lits[mi.toNat]'hmi_tl
  have hol_lt : ol.toNat < 2 * hp_r.cur_vars.toNat := by
    have h := vc_tmp_lt r_p hsz_le_p hcore_p hmi_lt
    rwa [List.getElem?_eq_getElem hmi_tl, Option.getD_some] at h
  have hol_vl : ol.toNat < vs_p.values.length :=
    hvl_p.symm ▸ vc_lit_lt_2mv hol_lt r_p.bounds.cur_vars_le
  have hol_tp : (ol >>> (1 : Nat)).toNat < vs_p.trail_pos.length := by
    rw [Common.bv32_shr1_toNat, htp_p]; exact vc_lit_div2_lt_mv hol_lt r_p.bounds.cur_vars_le
  refine vc_ld32 hmi_tl (sep4_2 hm_mi) <|
    wp_join0 (fun mj => mj = m_p)
      (fun _ mj hmeq => by
        subst mj; rw [Blocks.get_here]
        have hm1 := vc_add1_32 hmi_lt hsz_le_p r_p.bounds.max_vars_lt
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hRm (mi + 1#32) m_p (hm1.symm ▸ vc_sub_succ_lt hmi_lt)
            ⟨rfl, hm1.symm ▸ Nat.succ_le_of_lt hmi_lt⟩)
      fun _ hJm => vc_ld8 hol_vl (sep4_3 hm_mi) <| vc_sgn0_sgt
        (fun hsgt => head_wp_lshr_imm rfl rfl <| vc_ld32 hol_tp (sep_f2 hm_mi) <|
          head_wp_zext rfl (by decide) <| head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
            (fun _ => head_wp_jump rfl rfl <| hBm (ol, mi) m_p
              ⟨rfl, fun _ => ⟨hol_lt, viv_clause_vals_one_of_sgt0 r_p.core hol_lt hol_vl hsgt⟩⟩)
            (fun _ => head_wp_jump rfl rfl (hJm m_p rfl)))
        (fun _ => head_wp_jump rfl rfl (hJm m_p rfl))

private theorem vc_main_phase_wp
    (hSort : Γ.Has "kissat_vivify_sort_by_counts" vivSortCountsSpec)
    (hAssign : Γ.Has "kissat_assign" Backtrack.assignSpec)
    (hProp : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) {m2 : Mem 64}
    {k_brk : Tup Val [i32, .bool, i32, i64] → Expr Val Cont [i64]}
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (hcr0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hnsz_le_mv : nsz.toNat ≤ h0.max_vars.toNat)
    (hQ : VivClausePostQ F0 F_cur hp h0 vs0 ext0 R Q)
    (hpre : VcMainPre F0 F_cur hp cref nsz h0 vs0 ext0 R m2)
    (hk : ∀ (i_b : BitVec 32) (confl : Bool) (implied : BitVec 32) (rlvl : BitVec 64)
      (mb : Mem 64), VcBrkPost F0 F_cur hp cref nsz h0 vs0 ext0 R (i_b, confl, implied, rlvl) mb →
      wp Γ Q X (k_brk (i_b, confl, implied, rlvl, ())) mb) :
    wp Γ Q X
      (.call "kissat_vivify_sort_by_counts" (as := [i64, i32]) (bs := [])
        (.var hp, .var nsz, ()) fun _ =>
      vcLdHdr hp 832 fun ftrl => vcLdHdr hp 840 fun fdec =>
      vcStHdr hp 528 (.imm 0) (vcStHdr hp 176 (.imm 0xFFFFFFFF)
        (.group (sig := [[i32, .bool, i32, i64]]) (fun _ => .cons k_brk .nil) fun brk =>
        .group (sig := [[i32, i32, i64]])
          (fun lp => .cons (fun s =>
            vcCmpJnz .ult (.var s.fst) (.var nsz)
              (vcLd32 h0.tmp_lits s.fst fun lit =>
              .group (sig := [[i32, i64]])
                (fun _ => .cons (fun sj =>
                  vcLd8 h0.values lit fun lv =>
                  vcSgn0Jnz .slt lv
                    (.let_ (Op.mk (.add i32) (.var sj.fst, .imm 1, ())) fun i1 =>
                    .jump lp.fst (.var i1.fst, .var s.snd.fst, .var sj.snd.fst, ()))
                    (vcSgn0Jnz .sgt lv
                      (.jump brk.fst (.var sj.fst, .imm false, .var lit, .var sj.snd.fst, ()))
                      (vcDecidePropE hp ftrl fdec cref lit
                        (.jump brk.fst
                          (.var sj.fst, .imm false, .var s.snd.fst, .var sj.snd.fst, ()))
                        fun p_start pr =>
                        vcCmpJnz .eq (.var pr.fst) (.imm 2)
                          (.call "kissat_backtrack" (as := [i64, i64]) (bs := [])
                            (.var hp, .imm 0, ()) fun _ =>
                            vcClearViv h0.arena cref (.ret (.imm 2, ())))
                          (vcCmpJnz .eq (.var pr.fst) (.imm 1)
                            (.jump brk.fst
                              (.var sj.fst, .imm true, .var s.snd.fst, .var sj.snd.fst, ()))
                            (vcMiScanE hp h0.tmp_lits h0.values p_start nsz s.snd.fst fun bm =>
                              vcCmpJnz .ne (.var bm.fst) (.imm 0xFFFFFFFF)
                                (.jump brk.fst
                                  (.var sj.fst, .imm false, .var bm.fst, .var sj.snd.fst, ()))
                                (.let_ (Op.mk (.add i32) (.var sj.fst, .imm 1, ())) fun i1 =>
                                  .jump lp.fst
                                    (.var i1.fst, .var bm.fst, .var sj.snd.fst, ()))))))) .nil)
                fun jre =>
              vcLdHdr hp 160 fun cl0 =>
              vcCmpJnz .ult (.var s.snd.snd.fst) (.var cl0)
                (.let_ (Op.mk (.add i64) (.var s.snd.snd.fst, .imm 1, ())) fun r1 =>
                vcLd32_64 fdec r1.fst fun fdv =>
                .let_ (Op.mk (.xor i32) (.var lit, .imm 1, ())) fun lxor =>
                vcCmpJnz .eq (.var fdv) (.var lxor.fst)
                  (.let_ (Op.mk (.add i32) (.var s.fst, .imm 1, ())) fun i1 =>
                  .jump lp.fst (.var i1.fst, .var s.snd.fst, .var r1.fst, ()))
                  (.let_ (Op.mk (.sub i64) (.var r1.fst, .imm 1, ())) fun r0 =>
                  .call "kissat_backtrack" (as := [i64, i64]) (bs := [])
                    (.var hp, .var r0.fst, ()) fun _ =>
                  .jump jre.fst (.var s.fst, .var r1.fst, ())))
                (.let_ (Op.mk (.add i64) (.var s.snd.snd.fst, .imm 1, ())) fun r1 =>
                .jump jre.fst (.var s.fst, .var r1.fst, ())))
              (.jump brk.fst (.var s.fst, .imm false, .var s.snd.fst, .var s.snd.snd.fst, ())))
            .nil)
          fun lp => .jump lp.fst (.imm 0, .imm 0xFFFFFFFF, .imm 0, ())))) m2 := by
  rcases hpre with ⟨h2, vs2, r2, hoom2, hsz_le2, hcore2, hm2⟩
  refine viv_rel_sort_call hSort r2 hsz_le2
    (fun k hk => vc_lit_lt_2mv (vc_tmp_lt r2 hsz_le2 hcore2 hk) r2.bounds.cur_vars_le)
    hm2 _ fun tmp3 m3 r3 hperm3 hm3 => ?_
  obtain ⟨hnd3, hts3, has3⟩ := viv_clause_perm_pres hperm3 hcore2.2.2.2.1
    hcore2.2.2.2.2.1 hcore2.2.2.2.2.2
  obtain ⟨r4, hcfg34⟩ := viv_rel_of_confl_clear r3
  let h4 := (h2.set_confl_type 0#64).set_confl_ref 0xFFFFFFFF#64
  let vs3 := vs2.set .tmp_lits tmp3
  have hcore4 : VivClauseCore cref nsz h4 vs3 :=
    ⟨r4.refs.symm ▸ hcr0, hcore2.2.1, hcore2.2.2.1, hnd3, hts3, has3⟩
  have hm3s := sep3_1 hm3
  refine vc_ld_hdr (by decide) (FullHdr.slice_frame_trail h2) hm3s <|
    vc_ld_hdr (by decide) (FullHdr.slice_frame_dec h2) hm3s <|
    vc_st_hdr (by decide) (FullHdr.slice_confl_type h2) (FullHdr.set_confl_type_toBytes h2 _) hm3s
      fun _ hm3a =>
    vc_st_hdr (by decide) (FullHdr.slice_confl_ref _) (FullHdr.set_confl_ref_toBytes _ _) hm3a
      fun m4 hm4a => ?_
  have hm4 : VcFull hp h4 ext0 vs3 R m4 := by
    have h := sep3_1u hm4a; rwa [ArrSet.congr_hdr hcfg34] at h
  refine wp_while_break_state
    (fun b : BitVec 32 × Bool × BitVec 32 × BitVec 64 => (b.1, b.2.1, b.2.2.1, b.2.2.2, ()))
    (VcBrkPost F0 F_cur hp cref nsz h0 vs0 ext0 R)
    (fun s : BitVec 32 × BitVec 32 × BitVec 64 => (s.1, s.2.1, s.2.2, ()))
    (fun s => nsz.toNat - s.1.toNat) (VcLoopInv F0 F_cur hp cref nsz h0 vs0 ext0 R)
    (fun _ ⟨i_b, confl, implied, rlvl⟩ mb hbrk => by
      rw [Blocks.get_here]; exact hk i_b confl implied rlvl mb hbrk) ?_
    (fun _ _ _ hL => head_wp_jump rfl rfl <| hL (0#32, 0xFFFFFFFF#32, 0#64) m4
      ⟨h4, vs3, ext0, r4, hoom2, Nat.zero_le _, rfl, rfl, rfl, hcore4,
        fun _ h1L hL => absurd (Nat.le_trans h1L (Nat.min_zero _ ▸ hL)) (by decide),
        fun _ hk => absurd hk (Nat.not_lt_zero _), hm4⟩)
  rintro _ _ ⟨i, imp_l, rlvl⟩ ml hB hRec
    ⟨hb, vsb, extb, rb, hoomb, hi_le_b, himp_eq, hrl_eq, hcf0, hcore_b, hdec_b, hff_b, hml⟩
  subst himp_eq; rw [Blocks.get_here]; dsimp only at hRec ⊢
  have hsz_le_b : nsz.toNat ≤ hb.max_vars.toNat := (vc_cfg_mv rb.cfg).symm ▸ hnsz_le_mv
  have htl_b : vsb.tmp_lits.length = hb.max_vars.toNat := rb.lens .tmp_lits (by decide)
  have hfd_b : vsb.frame_dec.length = hb.max_vars.toNat + 1 := rb.lens .frame_dec (by decide)
  have hml_c := viv_loop_carve hml
  rw [vc_cfg_tmp rb.cfg, vc_cfg_val rb.cfg,
    (vc_cfg_fdec (rb.cfg.symm.trans r2.cfg)).symm] at hml_c
  refine vc_jnz_ult (fun hi_lt => ?_) fun hi_nlt => head_wp_jump rfl rfl <|
    hB (i, false, 0xFFFFFFFF#32, rlvl) ml <| by
      have hi_eq := vc_eq_of_le_nlt hi_le_b hi_nlt
      refine ⟨hb, vsb, extb, rb, hoomb, hcore_b,
        fun hcl L h1L hL => hdec_b L h1L
          (Nat.le_min.mpr ⟨hL, by rw [hrl_eq, hi_eq, ← hcl]; exact hL⟩),
        fun h => absurd rfl h, fun h => Bool.noConfusion h, fun _ h => absurd rfl h,
        fun _ _ _ => ⟨hcf0, fun l hl => ?_⟩, hml⟩
      rcases hcore_b.2.2.2.2.2 l hl with hmem | ⟨hf, _⟩
      · obtain ⟨k, hk, hkl⟩ := viv_clause_mem_take_idx (htl_b.symm ▸ hsz_le_b) hmem
        exact hkl ▸ (hff_b k (hi_eq.symm ▸ hk)).1
      · exact hf
  have hi_lt : i.toNat < nsz.toNat := hi_lt
  have hi_tl : i.toNat < vsb.tmp_lits.length := htl_b.symm ▸ Nat.lt_of_lt_of_le hi_lt hsz_le_b
  let lit := vsb.tmp_lits[i.toNat]'hi_tl
  have hlit_get : vsb.tmp_lits[i.toNat]?.getD 0#32 = lit := by
    rw [List.getElem?_eq_getElem hi_tl, Option.getD_some]
  have hr1 := vc_add1_64 (hrl_eq.symm ▸ Nat.le_of_lt hi_lt) hsz_le_b rb.bounds.max_vars_lt
  refine vc_ld32 hi_tl (sep4_2 hml_c) <|
    wp_join_state (fun s : BitVec 32 × BitVec 64 => (s.1, s.2, ()))
      (VcReusePost F0 F_cur hp cref nsz i lit rlvl h0 vs0 ext0 R) ?_ ?_
  · rintro _ ⟨i_j, rlvl_n⟩ mj ⟨rfl, rfl, hj, vsj, extj, rj, hoomj, hcfj, hcl_j,
      hcore_j, hdec_j, hff_j, hlit_j, hmj⟩
    rw [Blocks.get_here]; dsimp only
    have hsz_le_j : nsz.toNat ≤ hj.max_vars.toNat := (vc_cfg_mv rj.cfg).symm ▸ hnsz_le_mv
    have hvl_j : vsj.values.length = 2 * hj.max_vars.toNat := rj.lens .values (by decide)
    have hlit_lt_j : lit.toNat < 2 * hj.cur_vars.toNat :=
      hlit_j ▸ vc_tmp_lt rj hsz_le_j hcore_j hi_lt
    have hlit_vl_j : lit.toNat < vsj.values.length :=
      hvl_j.symm ▸ vc_lit_lt_2mv hlit_lt_j rj.bounds.cur_vars_le
    have hmj_c := viv_loop_carve hmj; rw [vc_cfg_val rj.cfg] at hmj_c
    refine vc_ld8 hlit_vl_j (sep4_3 hmj_c) <|
      vc_sgn0 <| head_wp_cmp_slt rfl rfl <| head_wp_jnz rfl (fun hslt => head_wp_add rfl rfl <|
        head_wp_jump rfl rfl <| hRec (i + 1#32, 0xFFFFFFFF#32, rlvl + 1#64) mj
          ((vc_add1_32 hi_lt hsz_le_j rj.bounds.max_vars_lt).symm ▸ vc_sub_succ_lt hi_lt)
          (vc_loop_step_inv rj hoomj hcfj (Nat.le_trans hcl_j (Nat.le_succ _)) hsz_le_j hi_lt
            hrl_eq hcore_j hdec_j (fun k hk => by
              by_cases hki : k = i.toNat
              · subst hki; rw [hlit_j]
                exact viv_clause_vals_ff_of_slt0 rj.core hlit_lt_j hlit_vl_j hslt
              · exact hff_j k (vc_lt_succ_ne hk hki)) hmj))
        fun hnlt => vc_sgn0_sgt
          (fun hsgt => head_wp_jump rfl rfl <| hB (i, false, lit, rlvl + 1#64) mj <|
            vc_brk_early rj hoomj hi_lt hcore_j
              (fun hcl => absurd (hcl.symm ▸ hcl_j) (Nat.not_le.mpr hi_lt))
              (fun h => Bool.noConfusion h)
              (fun _ _ => ⟨hlit_lt_j, viv_clause_vals_one_of_sgt0 rj.core hlit_lt_j hlit_vl_j hsgt⟩)
              hmj)
          fun hngt => ?_
    refine vc_decide_prop_step hAssign hProp hdw0 rj hoomj hcfj hcl_j hsz_le_j hi_lt
      hcore_j hdec_j hff_j hlit_j hlit_lt_j
      (viv_clause_vals_zero_of_nlt_ngt rj.core hlit_lt_j hlit_vl_j hnlt hngt)
      (vc_cfg_ftrl (rj.cfg.symm.trans r2.cfg)).symm
      (vc_cfg_fdec (rj.cfg.symm.trans r2.cfg)).symm hmj
      fun p_start pr ext_p hp_r vs_p m_p r_p hcore_p hdec_p hff_p hcl_p hret_p hon0 hon1 hm_p =>
      vc_jnz_eq (fun _ => viv_rel_bt_call hBt (.imm 0) r_p hm_p _
        fun _ _ _ rbt _ _ _ hmbt => vc_clear_viv_full rbt hcr0 hmbt fun _ _ r' hm' =>
          vc_ret_12 r' (Or.inr rfl) hQ hm')
        (fun hne2 => vc_jnz_eq (fun hpr1 => head_wp_jump rfl rfl <|
          hB (i, true, 0xFFFFFFFF#32, rlvl + 1#64) m_p <|
            vc_brk_early r_p (hon1 hpr1).1 hi_lt hcore_p (fun _ => hdec_p)
              (fun _ => (hon1 hpr1).2) (fun h => Bool.noConfusion h) hm_p)
          fun hne1 => ?_)
    obtain ⟨hcf_p, hoom_p⟩ := hon0 (hret_p.elim id fun h =>
      h.elim (fun h1 => absurd h1 hne1) (fun h2 => absurd h2 hne2))
    have hsz_le_p : nsz.toNat ≤ hp_r.max_vars.toNat := (vc_cfg_mv r_p.cfg).symm ▸ hnsz_le_mv
    refine vc_mi_scan_wp r_p hsz_le_p hcore_p (vc_cfg_tmp r_p.cfg) (vc_cfg_val r_p.cfg)
      hm_p fun imp_m _ himp_m => vc_jnz_ne
        (fun hne_m => head_wp_jump rfl rfl <| hB (i, false, imp_m, rlvl + 1#64) m_p <|
          vc_brk_early r_p hoom_p hi_lt hcore_p (fun _ => hdec_p)
            (fun h => Bool.noConfusion h) (fun _ hne => himp_m hne) hm_p)
        fun heq_m => head_wp_add rfl rfl <| head_wp_jump rfl rfl <| by
          have heq_m' : imp_m = 0xFFFFFFFF#32 := heq_m; subst heq_m'
          exact hRec (i + 1#32, 0xFFFFFFFF#32, rlvl + 1#64) m_p
            ((vc_add1_32 hi_lt hsz_le_p r_p.bounds.max_vars_lt).symm ▸ vc_sub_succ_lt hi_lt)
            (vc_loop_step_inv r_p hoom_p hcf_p (hcl_p.symm ▸ Nat.add_le_add_right hcl_j 1)
              hsz_le_p hi_lt hrl_eq hcore_p hdec_p hff_p hm_p)
  · intro _ hJre
    refine vc_ld_hdr (by decide) (FullHdr.slice_cur_level hb) (sep_f1 (sep3_1 hml_c)) <|
      vc_jnz_ult (fun hrl_lt => ?_) fun hrl_nlt =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJre (i, rlvl + 1#64) ml
        ⟨rfl, rfl, hb, vsb, extb, rb, hoomb, hcf0, hrl_eq ▸ Nat.le_of_not_lt hrl_nlt,
          hcore_b, fun Lv h1L hL => hdec_b Lv h1L (Nat.le_min.mpr ⟨hL,
            Nat.le_trans hL (Nat.le_of_not_lt hrl_nlt)⟩),
          fun k hk => (hff_b k hk).1, hlit_get, hml⟩
    have hr1_fd : (rlvl + 1#64).toNat < vsb.frame_dec.length :=
      hfd_b.symm ▸ Nat.lt_succ_of_le (hr1.symm ▸ Nat.le_trans
        (Nat.succ_le_of_lt (hrl_eq.symm ▸ hi_lt)) hsz_le_b)
    refine head_wp_add rfl rfl <| vc_ld32_64 hr1_fd (sep_f2 hml_c) <|
      head_wp_xor rfl rfl <| vc_jnz_eq
        (fun hfd_eq => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hRec (i + 1#32, 0xFFFFFFFF#32, rlvl + 1#64) ml
            ((vc_add1_32 hi_lt hsz_le_b rb.bounds.max_vars_lt).symm ▸ vc_sub_succ_lt hi_lt)
            (vc_reuse_hit_inv rb hoomb hcf0 hsz_le_b hi_lt hrl_eq hrl_lt hcore_b hdec_b
              hff_b hlit_get
              (by rw [List.getElem?_eq_getElem hr1_fd, Option.getD_some]; exact hfd_eq) hml))
        fun _ => head_wp_sub rfl rfl <|
          viv_rel_bt_pres_call hBt (.var (rlvl + 1#64 - 1#64)) rb hml _
            fun hbt vsbt mbt rbt hcl_bt hoom_bt hcf_bt hun_bt hpres_bt hmbt =>
          head_wp_jump rfl rfl <| by
            have hsub := congrArg BitVec.toNat (Common.bv64_add_sub_cancel rlvl 1#64)
            have hcl' : hbt.cur_level.toNat = rlvl.toNat := by
              dsimp only [Arg.val] at hcl_bt
              rw [hcl_bt, hsub]; exact Nat.min_eq_right (Nat.le_of_lt hrl_lt)
            have htmp_bt : vsbt.tmp_lits = vsb.tmp_lits := hun_bt .tmp_lits (by decide)
            have hfd_bt : vsbt.frame_dec = vsb.frame_dec := hun_bt .frame_dec (by decide)
            have har_bt : vsbt.arena = vsb.arena := hun_bt .arena (by decide)
            refine hJre (i, rlvl + 1#64) mbt
              ⟨rfl, rfl, hbt, vsbt, extb, rbt, hoom_bt.trans hoomb, hcf_bt.trans hcf0,
                hcl'.symm ▸ Nat.le_of_eq hrl_eq, vc_core_of_bt rb rbt hcore_b hun_bt hpres_bt,
                fun Lv h1L hL => by
                  rw [hfd_bt, har_bt]
                  exact hdec_b Lv h1L (Nat.le_min.mpr ⟨Nat.le_trans hL
                    (hcl'.symm ▸ Nat.le_of_lt hrl_lt), hcl' ▸ hL⟩),
                fun k hk => ?_, htmp_bt.symm ▸ hlit_get, hmbt⟩
            rw [htmp_bt]; have ⟨hff_k, hlv_k⟩ := hff_b k hk
            have hk_lt := vc_tmp_lt rb hsz_le_b hcore_b (Nat.lt_trans hk hi_lt)
            exact (hpres_bt _ hk_lt
              (by dsimp only [Arg.val]; rw [hsub]; exact hlv_k hrl_lt)).1.trans hff_k

private theorem vc_unit_chk_wp (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {tmp : List (BitVec 32)} {mi : Mem 64} {k_main : Expr Val Cont [i64]}
    (r1 : VivRel F0 F_cur hp h0 vs0 ext0 h0 (vs0.set .tmp_lits tmp) ext0) (hoom0 : h0.oom = 0#64)
    (hsz_eq : arenaClauseSize vs0.arena cref.toNat = sz.toNat)
    (hsz_le_mv : sz.toNat ≤ h0.max_vars.toNat) (hnsz_le_mv : nsz.toNat ≤ h0.max_vars.toNat)
    (hbd0 : cref.toNat + 3 + sz.toNat ≤ vs0.arena.length)
    (hcore1 : VivClauseCore cref nsz h0 (vs0.set .tmp_lits tmp))
    (hm1 : VcFull hp h0 ext0 (vs0.set .tmp_lits tmp) R mi)
    (hk : ∀ m2, VcMainPre F0 F_cur hp cref nsz h0 vs0 ext0 R m2 → wp Γ Q X k_main m2) :
    wp Γ Q X
      (.group (sig := [[i32, i32, .bool]])
        (fun _ => .cons (fun bu =>
          .group (sig := [[]]) (fun _ => .cons (fun _ => k_main) .nil) fun jp =>
          .jnz (.var bu.snd.snd.fst)
            (vcCmpJnz .ne (.var bu.snd.fst) (.imm 0xFFFFFFFF)
              (.let_ (Op.mk (.lshr i32) (.var bu.snd.fst, .imm 1, ())) fun uv =>
              .group (sig := [[]]) (fun _ => .cons (fun _ => .jump jp.fst ()) .nil) fun jbt =>
              vcLd32 h0.level uv.fst fun lv =>
              vcCmpJnz .ugt (.var lv) (.imm 0)
                (vcLd32 h0.reason uv.fst fun rs =>
                vcCmpJnz .eq (.var rs) (.var cref)
                  (vcLd32 h0.level uv.fst fun lv2 =>
                  .let_ (Op.mk (.zext 32 64) (.var lv2, ())) fun lv64 =>
                  .let_ (Op.mk (.sub i64) (.var lv64.fst, .imm 1, ())) fun bt_l =>
                  .call "kissat_backtrack" (as := [i64, i64]) (bs := [])
                    (.var hp, .var bt_l.fst, ()) fun _ => .jump jbt.fst ())
                  (.jump jbt.fst ()))
                (.jump jbt.fst ()))
              (.jump jp.fst ()))
            (.jump jp.fst ())) .nil)
        fun brk =>
      .group (sig := [[i32, i32]])
        (fun lp => .cons (fun su =>
          vcCmpJnz .ult (.var su.fst) (.var sz)
            (vcLd32C3i h0.arena cref su.fst fun lu =>
            vcLd8 h0.values lu fun lv =>
            vcSgn0Jnz .eq lv (.jump brk.fst (.var su.fst, .var su.snd.fst, .imm false, ()))
              (.group (sig := [[i32, .bool]])
                (fun _ => .cons (fun sn =>
                  .let_ (Op.mk (.add i32) (.var su.fst, .imm 1, ())) fun iu1 =>
                  .jump lp.fst (.var iu1.fst, .var sn.fst, ())) .nil)
                fun ju =>
              vcSgn0Jnz .sgt lv
                (vcCmpJnz .ne (.var su.snd.fst) (.imm 0xFFFFFFFF)
                  (.jump brk.fst (.var su.fst, .var su.snd.fst, .imm false, ()))
                  (.jump ju.fst (.var lu, .imm true, ())))
                (.jump ju.fst (.var su.snd.fst, .imm true, ()))))
            (.jump brk.fst (.var su.fst, .var su.snd.fst, .imm true, ()))) .nil)
        fun lp => .jump lp.fst (.imm 0, .imm 0xFFFFFFFF, ())) mi := by
  have hval_len0 : vs0.values.length = 2 * h0.max_vars.toNat := r1.lens .values (by decide)
  have hlvl_len0 : vs0.level.length = h0.max_vars.toNat := r1.lens .level (by decide)
  have hrsn_len0 : vs0.reason.length = h0.max_vars.toNat := r1.lens .reason (by decide)
  have huc := viv_unit_chk_carve hm1
  refine wp_while_break_state
    (fun b : BitVec 32 × BitVec 32 × Bool => (b.1, b.2.1, b.2.2, ()))
    (fun b m_u => mi = m_u ∧ (b.2.1 ≠ 0xFFFFFFFF#32 → b.2.1.toNat < 2 * h0.cur_vars.toNat))
    (fun s : BitVec 32 × BitVec 32 => (s.1, s.2, ())) (fun s => sz.toNat - s.1.toNat)
    (fun s m_s => mi = m_s ∧ s.1.toNat ≤ sz.toNat ∧
      (s.2 ≠ 0xFFFFFFFF#32 → s.2.toNat < 2 * h0.cur_vars.toNat)) ?_ ?_
    (fun _ _ _ hLu => head_wp_jump rfl rfl <|
      hLu (0#32, 0xFFFFFFFF#32) mi ⟨rfl, Nat.zero_le _, fun h => absurd rfl h⟩)
  · rintro _ ⟨_, unit, uok⟩ m_u ⟨rfl, hunit_lt⟩
    rw [Blocks.get_here]; dsimp only at hunit_lt ⊢
    refine wp_join0 (VcMainPre F0 F_cur hp cref nsz h0 vs0 ext0 R)
      (fun _ m2 h2 => by rw [Blocks.get_here]; exact hk m2 h2) fun _ hJp => ?_
    have hsame : VcMainPre F0 F_cur hp cref nsz h0 vs0 ext0 R mi :=
      ⟨h0, vs0.set .tmp_lits tmp, r1, hoom0, hnsz_le_mv, hcore1, hm1⟩
    refine head_wp_jnz rfl (fun _ => vc_jnz_ne (fun hne_u => ?_)
      (fun _ => head_wp_jump rfl rfl (hJp mi hsame)))
      (fun _ => head_wp_jump rfl rfl (hJp mi hsame))
    have hu_lt := hunit_lt hne_u
    have huv_lv : (unit >>> (1 : Nat)).toNat < vs0.level.length := by
      rw [Common.bv32_shr1_toNat, hlvl_len0]; exact vc_lit_div2_lt_mv hu_lt r1.bounds.cur_vars_le
    have huv_rs : (unit >>> (1 : Nat)).toNat < vs0.reason.length := by
      rw [Common.bv32_shr1_toNat, hrsn_len0]; exact vc_lit_div2_lt_mv hu_lt r1.bounds.cur_vars_le
    refine head_wp_lshr_imm rfl rfl <|
      wp_join0 (VcMainPre F0 F_cur hp cref nsz h0 vs0 ext0 R)
        (fun _ m2 h2 => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJp m2 h2))
        fun _ hJbt => vc_ld32 huv_lv (sep5_4 huc) <| vc_jnz_ugt
          (fun _ => vc_ld32 huv_rs (sep_f2 huc) <| vc_jnz_eq
            (fun _ => vc_ld32 huv_lv (sep5_4 huc) <|
              head_wp_zext rfl (by decide) <| head_wp_sub rfl rfl <|
              viv_rel_bt_pres_call hBt
                (.var (BitVec.setWidth 64 (vs0.level[(unit >>> (1 : Nat)).toNat]'huv_lv) - 1#64))
                r1 hm1 _ fun hbt vsbt mbt rbt _ hoom_bt _ hun_bt hpres_bt hmbt =>
              head_wp_jump rfl rfl <| hJbt mbt ⟨hbt, vsbt, rbt, hoom_bt.trans hoom0,
                (vc_cfg_mv rbt.cfg).symm ▸ hnsz_le_mv,
                vc_core_of_bt r1 rbt hcore1 hun_bt hpres_bt, hmbt⟩)
            (fun _ => head_wp_jump rfl rfl (hJbt mi hsame)))
          (fun _ => head_wp_jump rfl rfl (hJbt mi hsame))
  · rintro _ _ ⟨iu, unit_u⟩ m_s hBu hRu ⟨rfl, _, hunit_lt⟩
    rw [Blocks.get_here]; dsimp only at hunit_lt hRu ⊢
    refine vc_jnz_ult (fun hiu_lt => ?_) fun _ => head_wp_jump rfl rfl <|
      hBu (iu, unit_u, true) mi ⟨rfl, hunit_lt⟩
    have hcr_u := vc_cref3_i_lt hiu_lt hbd0
    let lu := vs0.arena[cref.toNat + 3 + iu.toNat]'hcr_u
    have hlu_lt : lu.toNat < 2 * h0.cur_vars.toNat :=
      r1.core.arena.lits_lt cref.toNat hcore1.1 hcore1.2.1 _ (vc_arena_lit_mem hsz_eq hbd0 hiu_lt)
    have hlu_vl : lu.toNat < vs0.values.length :=
      hval_len0.symm ▸ vc_lit_lt_2mv hlu_lt r1.bounds.cur_vars_le
    refine vc_ld32_c3i hcr_u (sep5_2 huc) <| vc_ld8 hlu_vl (sep5_3 huc) <|
      vc_sgn0 <| vc_jnz_eq
        (fun _ => head_wp_jump rfl rfl (hBu (iu, unit_u, false) mi ⟨rfl, hunit_lt⟩))
        fun _ => wp_join_state (fun s : BitVec 32 × Bool => (s.1, s.2, ()))
          (fun s mj => mj = mi ∧ (s.1 ≠ 0xFFFFFFFF#32 → s.1.toNat < 2 * h0.cur_vars.toNat))
          (fun _ ⟨unit_n, _⟩ mj ⟨hmeq, hun_n⟩ => by
            subst mj; rw [Blocks.get_here]; dsimp only at hun_n ⊢
            have hiu1 := vc_add1_32 hiu_lt hsz_le_mv r1.bounds.max_vars_lt
            exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
              hRu (iu + 1#32, unit_n) mi (hiu1.symm ▸ vc_sub_succ_lt hiu_lt)
                ⟨rfl, hiu1.symm ▸ Nat.succ_le_of_lt hiu_lt, hun_n⟩)
          fun _ hJu => vc_sgn0_sgt
            (fun _ => vc_jnz_ne
              (fun _ => head_wp_jump rfl rfl (hBu (iu, unit_u, false) mi ⟨rfl, hunit_lt⟩))
              (fun _ => head_wp_jump rfl rfl (hJu (lu, true) mi ⟨rfl, fun _ => hlu_lt⟩)))
            (fun _ => head_wp_jump rfl rfl (hJu (unit_u, true) mi ⟨rfl, hunit_lt⟩))

private theorem vc_small_clause_step
    (hMark : Γ.Has "kissat_vivify_mark_garbage" vivMarkGarbSpec)
    (hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec)
    {tmp : List (BitVec 32)} {mi : Mem 64} {k_ge3 : Expr Val Cont [i64]}
    (r1 : VivRel F0 F_cur hp h0 vs0 ext0 h0 (vs0.set .tmp_lits tmp) ext0)
    (hnsz_le_mv : nsz.toNat ≤ h0.max_vars.toNat) (htl : tmp.length = h0.max_vars.toNat)
    (hcore1 : VivClauseCore cref nsz h0 (vs0.set .tmp_lits tmp))
    (hQ : VivClausePostQ F0 F_cur hp h0 vs0 ext0 R Q)
    (hm1 : VcFull hp h0 ext0 (vs0.set .tmp_lits tmp) R mi) (hk : wp Γ Q X k_ge3 mi) :
    wp Γ Q X
      (vcCmpJnz .ult (.var nsz) (.imm 2)
        (.call "kissat_vivify_mark_garbage" (as := [i64, i32]) (bs := [])
          (.var hp, .var cref, ()) fun _ =>
        vcCmpJnz .eq (.var nsz) (.imm 0)
          (vcStHdr hp 1024 (.imm 1) (.ret (.imm 20, ())))
          (.let_ (Op.mk (.sext 32 64) (.imm 0, ())) fun p1 =>
          .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
          .let_ (Op.mk (.add i64) (.var h0.tmp_lits, .var p2.fst, ())) fun pa =>
          .load i32 (.var pa.fst) fun lit0 =>
          .call "kissat_assign_unit" (as := [i64, i32]) (bs := [.bool])
            (.var hp, .var lit0, ()) fun ok =>
          .jnz (.var ok.fst) (.ret (.imm 1, ())) (.ret (.imm 20, ()))))
        (vcCmpJnz .eq (.var nsz) (.imm 2)
          (vcClearViv h0.arena cref (.ret (.imm 1, ()))) k_ge3)) mi := by
  refine vc_jnz_ult (fun hnsz_lt2 => ?_) fun _ => vc_jnz_eq (fun _ =>
    vc_clear_viv_full r1 hcore1.1 hm1 fun _ _ r' hm' => vc_ret_12 r' (Or.inl rfl) hQ hm')
    fun _ => hk
  have hent1 := viv_clause_entails_tmp r1.core hcore1.1 hcore1.2.1 hcore1.2.2.2.2.2
  refine viv_rel_markgarb_tmp_call hMark (.var cref) r1 hcore1.1 hm1 _
    fun h_g vs_g m_g r_g htmp_g hm_g => vc_jnz_eq (fun hnsz0 => ?_) (fun hnsz_ne0 => ?_)
  · have hnil : (cnfOfClauses F_cur).EntailsClause (cnfClause []) := by
      have h0' : nsz = 0#32 := hnsz0; rw [h0'] at hent1
      simpa only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, List.map_nil] using hent1
    have huns_cur := unsat_of_entails_nil hnil
    obtain ⟨r_inc, hcfg_inc⟩ := viv_rel_of_inconsistent r_g huns_cur
    refine vc_st_hdr (by decide) (FullHdr.slice_inconsistent h_g)
      (FullHdr.set_inconsistent_toBytes h_g _) (sep3_1 hm_g) fun m' hm' =>
      head_wp_ret rfl <| vc_ret_done r_inc (Or.inr (Or.inr rfl))
        (fun _ => r_g.core.ext_sound.2 huns_cur) hQ ?_
    have hm'' := sep3_1u hm'; rwa [ArrSet.congr_hdr hcfg_inc] at hm''
  · have hnsz1 : nsz.toNat = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hnsz_lt2)
      (Nat.pos_of_ne_zero fun hz => hnsz_ne0 (BitVec.eq_of_toNat_eq hz))
    have htmp_g : vs_g.tmp_lits = tmp := htmp_g
    have h0_tmp : 0 < tmp.length :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one (htl.symm ▸ hnsz1 ▸ hnsz_le_mv)
    have h0_tl : 0 < vs_g.tmp_lits.length := htmp_g.symm ▸ h0_tmp
    have h0eq : vs_g.tmp_lits[0]'h0_tl = tmp[0]'h0_tmp := by simp only [htmp_g]
    have hlit0_lt : (vs_g.tmp_lits[0]'h0_tl).toNat < 2 * h_g.cur_vars.toNat := by
      have h := vc_tmp_lt r1 hnsz_le_mv hcore1 (hnsz1.symm ▸ Nat.zero_lt_one)
      rw [r_g.cv, h0eq]; rwa [show (vs0.set .tmp_lits tmp).tmp_lits = tmp from rfl,
        List.getElem?_eq_getElem h0_tmp, Option.getD_some] at h
    have hent_l0 : (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(vs_g.tmp_lits[0]'h0_tl).toNat]) := by
      change (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((tmp.take nsz.toNat).map BitVec.toNat)) at hent1
      have htk : tmp.take nsz.toNat = [tmp[0]'h0_tmp] := by
        rw [hnsz1]; cases tmp with | nil => cases h0_tmp | cons _ _ => rfl
      rw [htk] at hent1; simpa only [List.map_cons, List.map_nil, h0eq] using hent1
    have hm_gt := viv_tmp_carve hm_g; rw [vc_cfg_tmp r_g.cfg] at hm_gt
    exact head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      wp_load_array (t := i32) (by decide) rfl h0_tl (sep_f2 hm_gt) <|
      viv_rel_unit_call hUnit r_g hlit0_lt hent_l0 hm_g _ fun ok _ _ _ r_u huns_u hm_u =>
      head_wp_jnz rfl (fun _ => vc_ret_12 r_u (Or.inl rfl) hQ hm_u)
        (fun hof => head_wp_ret rfl <| vc_ret_done r_u (Or.inr (Or.inr rfl))
          (fun _ => huns_u hof) hQ hm_u)

private theorem vc_filter_loop_wp
    (hMark : Γ.Has "kissat_vivify_mark_garbage" vivMarkGarbSpec)
    {m : Mem 64} {k_after : Tup Val [i32, i32] → Expr Val Cont [i64]}
    (r0 : VivRel F0 F_cur hp h0 vs0 ext0 h0 vs0 ext0)
    (hcr0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hng0 : arenaClauseGarb vs0.arena cref.toNat = false)
    (hsz_eq : arenaClauseSize vs0.arena cref.toNat = sz.toNat)
    (hsz_le_mv : sz.toNat ≤ h0.max_vars.toNat)
    (hbd0 : cref.toNat + 3 + sz.toNat ≤ vs0.arena.length)
    (hnd_ar0 : ((arenaClauseLits vs0.arena cref.toNat).map (· / 2)).Nodup)
    (hQ : VivClausePostQ F0 F_cur hp h0 vs0 ext0 R Q) (hm : VcFull hp h0 ext0 vs0 R m)
    (hk : ∀ (nsz i : BitVec 32) (tmp : List (BitVec 32)) (mi : Mem 64),
      tmp.length = h0.max_vars.toNat → nsz.toNat ≤ h0.max_vars.toNat →
      VivClauseCore cref nsz h0 (vs0.set .tmp_lits tmp) →
      VivRel F0 F_cur hp h0 vs0 ext0 h0 (vs0.set .tmp_lits tmp) ext0 →
      VcFull hp h0 ext0 (vs0.set .tmp_lits tmp) R mi → wp Γ Q X (k_after (nsz, i, ())) mi) :
    wp Γ Q X
      (.group (sig := [[i32, i32]])
        (fun lp => .cons (fun s =>
          vcCmpJnz .ult (.var s.snd.fst) (.var sz)
            (vcLd32C3i h0.arena cref s.snd.fst fun l =>
            .group (sig := [[i32]])
              (fun _ => .cons (fun nsz' =>
                .let_ (Op.mk (.add i32) (.var s.snd.fst, .imm 1, ())) fun i1 =>
                .jump lp.fst (.var nsz'.fst, .var i1.fst, ())) .nil)
              fun jn =>
            .group (sig := [[]])
              (fun _ => .cons (fun _ =>
                vcSt32 h0.tmp_lits s.fst (.var l)
                  (.let_ (Op.mk (.add i32) (.var s.fst, .imm 1, ())) fun nsz1 =>
                  .jump jn.fst (.var nsz1.fst, ()))) .nil)
              fun jp =>
            .let_ (Op.mk (.lshr i32) (.var l, .imm 1, ())) fun lv =>
            vcLd32 h0.level lv.fst fun lvv =>
            vcCmpJnz .eq (.var lvv) (.imm 0)
              (vcLd8 h0.values l fun v1 =>
              vcSgn0Jnz .ne v1
                (vcLd8 h0.values l fun v2 =>
                vcSgn0Jnz .sgt v2
                  (.call "kissat_vivify_mark_garbage" (as := [i64, i32]) (bs := [])
                    (.var hp, .var cref, ()) fun _ => .ret (.imm 1, ()))
                  (.jump jn.fst (.var s.fst, ())))
                (.jump jp.fst ()))
              (.jump jp.fst ()))
            (k_after s)) .nil)
        fun lp => .jump lp.fst (.imm 0, .imm 0, ())) m := by
  have htmp_len0 : vs0.tmp_lits.length = h0.max_vars.toNat := r0.lens .tmp_lits (by decide)
  have hval_len0 : vs0.values.length = 2 * h0.max_vars.toNat := r0.lens .values (by decide)
  have hlvl_len0 : vs0.level.length = h0.max_vars.toNat := r0.lens .level (by decide)
  refine wp_while_state (fun s : BitVec 32 × BitVec 32 => (s.1, s.2, ()))
    (fun s => sz.toNat - s.2.toNat)
    (fun s mi => s.2.toNat ≤ sz.toNat ∧ VcFilterInv hp cref h0 vs0 ext0 R s.1.toNat s.2.toNat mi)
    (fun _ hL => head_wp_jump rfl rfl <| hL (0#32, 0#32) m ⟨Nat.zero_le _, vs0.tmp_lits, htmp_len0,
      Nat.zero_le _, show ((vs0.tmp_lits.take 0).map _).Nodup from List.nodup_nil,
      fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ hj => absurd hj (Nat.not_lt_zero _),
      viv_filter_carve hm⟩) ?_
  rintro _ ⟨nsz, i⟩ mi ⟨hi_le, tmp, htl, hnsz_le, hnd_t, hsrc, hcov, hmi⟩ hRec
  rw [Blocks.get_here]; dsimp only at hi_le hnsz_le hnd_t hsrc hcov hRec ⊢
  refine vc_jnz_ult (fun hi_lt => ?_) fun hi_nlt => ?_
  · have hi_lt : i.toNat < sz.toNat := hi_lt
    have hcr_i := vc_cref3_i_lt hi_lt hbd0
    let l := vs0.arena[cref.toNat + 3 + i.toNat]'hcr_i
    have hl_lt : l.toNat < 2 * h0.cur_vars.toNat :=
      r0.core.arena.lits_lt cref.toNat hcr0 hng0 _ (vc_arena_lit_mem hsz_eq hbd0 hi_lt)
    have hl_vl : l.toNat < vs0.values.length :=
      hval_len0.symm ▸ vc_lit_lt_2mv hl_lt r0.bounds.cur_vars_le
    have hl_lv : (l >>> (1 : Nat)).toNat < vs0.level.length := by
      rw [Common.bv32_shr1_toNat, hlvl_len0]; exact vc_lit_div2_lt_mv hl_lt r0.bounds.cur_vars_le
    refine vc_ld32_c3i hcr_i (sep5_2 hmi) <|
      wp_join_state (fun nsz' : BitVec 32 => (nsz', ()))
        (fun nsz' m_n => VcFilterInv hp cref h0 vs0 ext0 R nsz'.toNat (i.toNat + 1) m_n)
        (fun _ nsz' m_n hfn => by
          rw [Blocks.get_here]; dsimp only
          have hi1 := vc_add1_32 hi_lt hsz_le_mv r0.bounds.max_vars_lt
          exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            hRec (nsz', i + 1#32) m_n (hi1.symm ▸ vc_sub_succ_lt hi_lt)
              ⟨hi1.symm ▸ Nat.succ_le_of_lt hi_lt, hi1.symm ▸ hfn⟩)
        fun _ hJn => wp_join0 (fun m_p => m_p = mi)
          (fun _ m_p hmeq => by
            subst m_p; rw [Blocks.get_here]
            have hnsz_sz := Nat.lt_of_le_of_lt hnsz_le hi_lt
            have hnsz_tl : nsz.toNat < tmp.length := htl.symm ▸ Nat.lt_of_lt_of_le hnsz_sz hsz_le_mv
            have hadd := vc_add1_32 hnsz_sz hsz_le_mv r0.bounds.max_vars_lt
            refine vc_st32 hnsz_tl (sep5_3 hmi) fun m' hm' =>
              head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJn (nsz + 1#32) m'
                ⟨tmp.set nsz.toNat l, List.length_set.trans htl,
                  hadd.symm ▸ Nat.add_le_add_right hnsz_le 1,
                  hadd.symm ▸ viv_clause_filter_push_nodup hsz_eq hbd0 hnd_ar0 hi_lt hnsz_tl
                    hnd_t hsrc, fun k hk => ?_, fun j hj => ?_, sep_u1 (sep_u1 (sep_u2 hm'))⟩
            · rw [hadd] at hk
              by_cases hkn : k = nsz.toNat
              · subst hkn; exact ⟨i.toNat, Nat.lt_succ_self _, by
                  rw [List.getElem?_set_self hnsz_tl, List.getElem?_eq_getElem hcr_i]⟩
              · obtain ⟨j, hj, hkj⟩ := hsrc k (vc_lt_succ_ne hk hkn)
                exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self _),
                  by rw [List.getElem?_set_ne (Ne.symm hkn)]; exact hkj⟩
            · rw [hadd, viv_clause_take_set_succ hnsz_tl, List.map_append, List.map_singleton]
              by_cases hji : j = i.toNat
              · subst hji; left; rw [List.getElem?_eq_getElem hcr_i, Option.getD_some]
                exact List.mem_append_right _ (List.mem_singleton_self _)
              · exact (hcov j (vc_lt_succ_ne hj hji)).imp (List.mem_append_left _) id)
          fun _ hJp => head_wp_lshr_imm rfl rfl <| vc_ld32 hl_lv (sep_f2 hmi) <|
            vc_jnz_eq (fun hlv0 => vc_ld8 hl_vl (sep5_4 hmi) <|
              vc_sgn0 <| vc_jnz_ne (fun hne0 => vc_ld8 hl_vl (sep5_4 hmi) <|
                vc_sgn0_sgt
                  (fun _ => viv_rel_markgarb_tmp_call hMark (.var cref) (viv_rel_of_tmp r0 htl) hcr0
                    (viv_filter_merge hmi) _ fun _ _ _ r_g _ hm_g =>
                      vc_ret_12 r_g (Or.inl rfl) hQ hm_g)
                  (fun hnsgt => head_wp_jump rfl rfl <| hJn nsz mi
                    ⟨tmp, htl, Nat.le_trans hnsz_le (Nat.le_succ _), hnd_t,
                      fun k hk => let ⟨j, hj, hkj⟩ := hsrc k hk
                        ⟨j, Nat.lt_trans hj (Nat.lt_succ_self _), hkj⟩,
                      fun j hj => by
                        by_cases hji : j = i.toNat
                        · subst hji; right; rw [List.getElem?_eq_getElem hcr_i, Option.getD_some]
                          refine ⟨viv_clause_vals_ff_of_ne r0.core hl_lt hl_vl hne0 hnsgt, ?_⟩
                          have hlv0' : vs0.level[(l >>> (1 : Nat)).toNat]'hl_lv = 0#32 := hlv0
                          change (vs0.level[l.toNat / 2]?.getD 0#32).toNat = 0
                          rw [← Common.bv32_shr1_toNat l, List.getElem?_eq_getElem hl_lv,
                            Option.getD_some, hlv0']; rfl
                        · exact hcov j (vc_lt_succ_ne hj hji), hmi⟩))
                (fun _ => head_wp_jump rfl rfl (hJp mi rfl)))
              (fun _ => head_wp_jump rfl rfl (hJp mi rfl))
  · have hi_eq := vc_eq_of_le_nlt hi_le hi_nlt
    have hnsz_le_sz : nsz.toNat ≤ sz.toNat := hi_eq ▸ hnsz_le
    have hnsz_le_mv := Nat.le_trans hnsz_le_sz hsz_le_mv
    obtain ⟨htmp_sub1, har_sub1⟩ := viv_clause_filter_exit (tmp := tmp) (nsz := nsz.toNat)
      hsz_eq hbd0 (htl.symm ▸ hnsz_le_mv) (hi_eq ▸ hsrc) (hi_eq ▸ hcov)
    exact hk nsz i tmp mi htl hnsz_le_mv
      ⟨hcr0, hng0, hsz_eq.symm ▸ hnsz_le_sz, hnd_t, htmp_sub1, har_sub1⟩
      (viv_rel_of_tmp r0 htl) (viv_filter_merge hmi)

private theorem vc_preamble_step {m : Mem 64}
    {k : Val i64 → Val i32 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (r0 : VivRel F0 F_cur hp h0 vs0 ext0 h0 vs0 ext0)
    (hcr0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hQ : VivClausePostQ F0 F_cur hp h0 vs0 ext0 R Q) (hm : VcFull hp h0 ext0 vs0 R m)
    (hk : ∀ (sz : BitVec 32),
      arenaClauseGarb vs0.arena cref.toNat = false →
      arenaClauseSize vs0.arena cref.toNat = sz.toNat → sz.toNat ≤ h0.max_vars.toNat →
      cref.toNat + 3 + sz.toNat ≤ vs0.arena.length →
      ((arenaClauseLits vs0.arena cref.toNat).map (· / 2)).Nodup →
      wp Γ Q X (k h0.arena sz h0.tmp_lits h0.values h0.level h0.reason) m) :
    wp Γ Q X
      (vcLdHdr hp 112 fun ar => vcLd32 ar cref fun hdr =>
      .let_ (Op.mk (.and i32) (.var hdr, .imm 0x00080000, ())) fun gb =>
      vcCmpJnz .ne (.var gb.fst) (.imm 0) (.ret (.imm 1, ()))
        (vcLd32C2 ar cref fun sz =>
        .group (sig := [[]])
          (fun _ => .cons (fun _ => vcClearViv ar cref (.ret (.imm 1, ()))) .nil) fun j_clr =>
        vcCmpJnz .ult (.var sz) (.imm 3) (.jump j_clr.fst ())
          (.let_ (Op.mk (.zext 32 64) (.var sz, ())) fun sz64 =>
          vcLdHdr hp 776 fun cv =>
          vcCmpJnz .ugt (.var sz64.fst) (.var cv) (.jump j_clr.fst ())
            (vcLdHdr hp 136 fun tmp => vcLdHdr hp 64 fun vals =>
            vcLdHdr hp 80 fun lvl => vcLdHdr hp 88 fun rsns =>
            k ar sz tmp vals lvl rsns)))) m := by
  have har_len : vs0.arena.length = h0.arena_cap.toNat := r0.lens .arena (by decide)
  have hcref_wf := r0.core.arena.refs_wf cref.toNat hcr0
  have hcref_lt0 : cref.toNat < vs0.arena.length :=
    vc_cref_lt (by decide : 0 < 3) hcref_wf.1 r0.bounds.arena_len_le har_len
  have hcref_lt2 := vc_cref_lt (by decide : 2 < 3) hcref_wf.1 r0.bounds.arena_len_le har_len
  have hmc := viv_arena_carve hm
  refine vc_ld_hdr (by decide) (FullHdr.slice_arena h0) (sep_f1 hmc) <|
    vc_ld32 hcref_lt0 (sep_f2 hmc) <| head_wp_and rfl rfl <|
    vc_jnz_ne (fun _ => vc_ret_12 r0 (Or.inl rfl) hQ hm) fun hgarb0 => ?_
  have hng0 : arenaClauseGarb vs0.arena cref.toNat = false := by
    have h0' : (vs0.arena[cref.toNat]'hcref_lt0 &&& 0x00080000#32) = 0#32 := hgarb0
    unfold arenaClauseGarb arenaHdr
    rw [List.getElem?_eq_getElem hcref_lt0, Option.getD_some, h0']; decide
  refine vc_ld32_c2 hcref_lt2 (sep_f2 hmc) ?_
  let sz : BitVec 32 := vs0.arena[cref.toNat + 2]'hcref_lt2
  have hsz_eq : arenaClauseSize vs0.arena cref.toNat = sz.toNat := by
    unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcref_lt2, Option.getD_some]
  refine wp_join0 (fun m_clr => m_clr = m)
    (fun _ m_clr hmeq => by
      subst m_clr; rw [Blocks.get_here]
      exact vc_clear_viv_full r0 hcr0 hm fun _ _ r' hm' => vc_ret_12 r' (Or.inl rfl) hQ hm')
    fun _ hJ_clr => vc_jnz_ult (fun _ => head_wp_jump rfl rfl (hJ_clr m rfl)) fun _ =>
      head_wp_zext rfl (by decide) <|
      vc_ld_hdr (by decide) (FullHdr.slice_cur_vars h0) (sep_f1 hmc) <|
      vc_jnz_ugt (fun _ => head_wp_jump rfl rfl (hJ_clr m rfl)) fun hsz_le_cv => ?_
  dsimp only [Arg.val, Prod.fst] at hsz_le_cv; rw [Common.bv32_setWidth64_toNat] at hsz_le_cv
  have hbd0 : cref.toNat + 3 + sz.toNat ≤ vs0.arena.length :=
    har_len.symm ▸ Nat.le_trans (hsz_eq ▸ hcref_wf.2.2.1)
      (Nat.le_trans hcref_wf.2.2.2.1 r0.bounds.arena_len_le)
  exact vc_ld_hdr (by decide) (FullHdr.slice_tmp_lits h0) (sep_f1 hmc) <|
    vc_ld_hdr (by decide) (FullHdr.slice_values h0) (sep_f1 hmc) <|
    vc_ld_hdr (by decide) (FullHdr.slice_level h0) (sep_f1 hmc) <|
    vc_ld_hdr (by decide) (FullHdr.slice_reason h0) (sep_f1 hmc) <|
    hk sz hng0 hsz_eq (Nat.le_trans hsz_le_cv r0.bounds.cur_vars_le) hbd0
      (r0.nodup cref.toNat hcr0 hng0)

end VivPhases

/-! ## 4. Top-Level `kissat_vivify_clause_wp` -/

/-- WP soundness proof for `kissat_vivify_clause` against `vivClauseSpec`. -/
public theorem kissat_vivify_clause_wp (Γ : Env)
    (hSort : Γ.Has "kissat_vivify_sort_by_counts" vivSortCountsSpec)
    (hAssign : Γ.Has "kissat_assign" Backtrack.assignSpec)
    (hProp : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    (hBest : Γ.Has "kissat_vivify_best_implied" vivBestImpliedSpec)
    (hFinish : Γ.Has "kissat_vivify_finish" vivFinishSpec)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hMark : Γ.Has "kissat_vivify_mark_garbage" vivMarkGarbSpec)
    (hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec) :
    ∀ a m Q X, vivClauseSpec a m Q X → Func.wp Γ kissat_vivify_clause_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, ext0, h0, vs0, R, hm6, hdb, hcb, hlen, hw, hfd0, hnd, hdw0, hlm, hmrk, hdm, hoom0,
      hcr0, hm, hQ⟩
  have hQ : VivClausePostQ F0 F_cur hp h0 vs0 ext0 R Q := hQ
  have r0 : VivRel F0 F_cur hp h0 vs0 ext0 h0 vs0 ext0 :=
    VivRel.refl hm6 hdb hcb hlen hw hfd0 hnd hlm hmrk hdm
  dsimp only [Func.wp, kissat_vivify_clause_body, Prod.fst, Prod.snd]
  refine vc_preamble_step r0 hcr0 hQ hm fun sz hng0 hsz_eq hsz_le_mv hbd0 hnd_ar0 =>
    vc_filter_loop_wp hMark r0 hcr0 hng0 hsz_eq hsz_le_mv hbd0 hnd_ar0 hQ hm
      fun nsz _ tmp mi htl hnsz_le_mv hcore1 r1 hm1 =>
    vc_small_clause_step hMark hUnit r1 hnsz_le_mv htl hcore1 hQ hm1 <|
    vc_unit_chk_wp hBt r1 hoom0 hsz_eq hsz_le_mv hnsz_le_mv hbd0 hcore1 hm1 fun m2 hpre =>
    vc_main_phase_wp hSort hAssign hProp hBt hdw0 hcr0 hnsz_le_mv hQ hpre
      fun _ _ _ _ _ hbrk => vc_after_loop_wp hBest hFinish hdw0 hcr0 hnsz_le_mv hQ hbrk

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
