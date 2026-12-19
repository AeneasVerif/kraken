/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Src.Clause
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprSyntax

/-! # Phase Helpers for `kissat_new_clause` (`Proofs.Clause.NewClausePhases`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Clause

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Spec.Limits LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause LeanQbe.T.Examples.Kissat.Src.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Lib

/-! ## 0. Pure `Nat`/`BitVec`, Separation & `O(1)` Head-Step Kit -/

private theorem nc_lt_2p31_of_2d {x m : Nat} (h1 : x < 2 * m) (h2 : m < 2 * dimacsBound) :
    x < 2 ^ 31 :=
  Nat.lt_trans h1 (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h2 (by decide)) (by decide))
private theorem nc_lt_2p31m1_of_2d {x m : Nat} (h1 : x < 2 * m) (h2 : m < 2 * dimacsBound) :
    x < 2 ^ 31 - 1 :=
  Nat.lt_trans h1 (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h2 (by decide)) (by decide))
private theorem nc_sub_succ_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem nc_eq_of_le_nlt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm h1 (Nat.le_of_not_lt h2)
private theorem nc_add1_32 {i sz mv : Nat} {x : BitVec 32} (hx : x.toNat = i)
    (hi : i < sz) (hsz : sz ≤ mv) (hmv : mv < 2 * dimacsBound) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt]
  exact hx.symm ▸ Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hi hsz))
    (Nat.lt_trans (Nat.succ_lt_succ hmv) (by decide))
private theorem nc_sw64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem nc_ofNat64_sw32 (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, nc_sw64_toNat, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem nc_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  congr 1; change idx.setWidth 64 * 4#64 = BitVec.ofNat 64 (4 * idx.toNat)
  rw [BitVec.ofNat_mul, nc_ofNat64_sw32, BitVec.mul_comm]
private theorem nc_addr_c3i (base cref : BitVec 64) (i : BitVec 32) :
    base + (cref + 3#64 + i.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (cref.toNat + 3 + i.toNat)) := by
  congr 1
  change (cref + 3#64 + i.setWidth 64) * 4#64 = BitVec.ofNat 64 (4 * (cref.toNat + 3 + i.toNat))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    nc_ofNat64_sw32, BitVec.mul_comm]
private theorem nc_addr_sext0 (base : BitVec 64) :
    base + BitVec.signExtend 64 0#32 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * 0) := rfl
private theorem nc_addr_sext1 (base : BitVec 64) :
    base + BitVec.signExtend 64 1#32 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * 1) := rfl

section SepKit
variable {A B C D E F G : Mem 64 → Prop} {m : Mem 64}
private theorem sep_f1 (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rw [sep_assoc] at h; exact h
private theorem sep_u1 (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := by rw [← sep_assoc] at h; exact h
private theorem sep_f2 (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by
  rw [sep_comm A B, sep_assoc] at h; exact h
private theorem sep_u2 (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by
  rw [← sep_assoc, sep_comm B A] at h; exact h
private theorem sep4_1 (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ (B ⋆ (C ⋆ D))) m := sep_f1 (sep_f1 h)
private theorem sep4_1u (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (A ⋆ B ⋆ C ⋆ D) m := sep_u1 (sep_u1 h)
private theorem sep5_2 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (B ⋆ (A ⋆ (C ⋆ (D ⋆ E)))) m :=
  sep_f2 (sep_f1 (sep_f1 h))
private theorem sep5_2u (h : (B ⋆ (A ⋆ (C ⋆ (D ⋆ E)))) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E) m :=
  sep_u1 (sep_u1 (sep_u2 h))
private theorem sep6_1 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m :=
  sep_f1 (sep_f1 (sep_f1 (sep_f1 h)))
private theorem sep6_2 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (B ⋆ (A ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m :=
  sep_f2 (sep_f1 (sep_f1 (sep_f1 h)))
private theorem sep6_2u (h : (B ⋆ (A ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m :=
  sep_u1 (sep_u1 (sep_u1 (sep_u2 h)))
private theorem sep6_3 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (C ⋆ ((A ⋆ B) ⋆ (D ⋆ (E ⋆ F)))) m :=
  sep_f2 (sep_f1 (sep_f1 h))
private theorem sep7_1 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ G)))))) m := sep_f1 (sep_f1 (sep_f1 (sep_f1 (sep_f1 h))))
private theorem sep7_1u (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ G)))))) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G) m := sep_u1 (sep_u1 (sep_u1 (sep_u1 (sep_u1 h))))
private theorem sep7_4 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G) m) :
    (D ⋆ ((A ⋆ B ⋆ C) ⋆ (E ⋆ (F ⋆ G)))) m := sep_f2 (sep_f1 (sep_f1 h))
private theorem sep_mark_pack (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G) m) :
    (A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ F ⋆ G)) m := by
  have h1 := sep_f1 (sep_f1 (sep_f1 h))
  rw [← sep_assoc (p := D) (q := E), ← sep_assoc (p := D ⋆ E) (q := F)] at h1
  exact h1
private theorem sep_mark_unpack (h : (A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ F ⋆ G)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G) m := by
  rw [sep_assoc (p := D ⋆ E), sep_assoc (p := D)] at h
  exact sep_u1 (sep_u1 (sep_u1 h))
end SepKit

private def ncLdHdr (hp : BitVec 64) (off : Nat) (k : Val i64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
    .load i64 (.var p.fst) k
private def ncStHdr (hp : BitVec 64) (off : Nat) (v : Arg Val i64) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
    .store (t := i64) v (.var p.fst) k
private def ncIncHdr (hp : BitVec 64) (off : Nat) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  ncLdHdr hp off fun ld =>
  .let_ (Op.mk (.add i64) (.var ld, .imm 1, ())) fun p => ncStHdr hp off (.var p.fst) k
private def ncLd32Sext (p : BitVec 64) (idx : BitVec 32) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.sext 32 64) (.imm idx, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var p, .var p2.fst, ())) fun pa => .load i32 (.var pa.fst) k
private def ncLd32Zext (p : BitVec 64) (idx : BitVec 32) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var p, .var p2.fst, ())) fun pa => .load i32 (.var pa.fst) k

section StepKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {R : Mem 64 → Prop}

private theorem nc_ld_hdr {h : FullHdr} {hp val : BitVec 64} {off : Nat}
    {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) : wp Γ Q X (ncLdHdr hp off k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)

private theorem nc_st_hdr {h h' : FullHdr} {hp v0 : BitVec 64} {off : Nat}
    {v : Arg Val i64} {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X (ncStHdr hp off v k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem nc_inc_hdr {h h' : FullHdr} {hp v0 : BitVec 64} {off : Nat}
    {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 (v0 + 1#64).toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X (ncIncHdr hp off k) m :=
  nc_ld_hdr hoff hslice hm <| head_wp_add rfl rfl <| nc_st_hdr hoff hslice hupd hm hk

private theorem nc_ld32_0 {p : BitVec 64} {xs : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont [i64]} (hlt : 0 < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[0]'hlt)) m) :
    wp Γ Q X (ncLd32Sext p 0#32 k) m :=
  head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (nc_addr_sext0 p) hlt hm hk

private theorem nc_ld32_1 {p : BitVec 64} {xs : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont [i64]} (hlt : 1 < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[1]'hlt)) m) :
    wp Γ Q X (ncLd32Sext p 1#32 k) m :=
  head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (nc_addr_sext1 p) hlt hm hk

private theorem nc_ld32_zext {p : BitVec 64} {xs : List (BitVec 32)} {idx : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) p xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (ncLd32Zext p idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (nc_addr_u32 p idx) hlt hm hk
end StepKit

private theorem nc_carve_tl {hp : BitVec 64} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {R : Mem 64 → Prop} {h : FullHdr} {vs : ArrVals} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      ArrSet h (newClauseArrs.filter (· ∉ [.tmp_lits])) vs ⋆ F hp h ⋆ R) m := by
  rw [ArrSet.carve (h := h) (as := newClauseArrs) (vs := vs) [.tmp_lits]
    (by decide) newClauseArrs_nodup (by decide), ArrSet.cons, ArrSet.nil, sep_emp] at hm
  exact sep_mono (fun _ => sep_mono (fun _ => sep_u1)) hm

private theorem nc_pack_tl {hp : BitVec 64} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {R : Mem 64 → Prop} {h : FullHdr} {vs : ArrVals} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      ArrSet h (newClauseArrs.filter (· ∉ [.tmp_lits])) vs ⋆ F hp h ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m := by
  rw [ArrSet.carve (h := h) (as := newClauseArrs) (vs := vs) [.tmp_lits]
    (by decide) newClauseArrs_nodup (by decide), ArrSet.cons, ArrSet.nil, sep_emp]
  exact sep_mono (fun _ => sep_mono (fun _ => sep_f1)) hm

private theorem nc_carve_mark {hp : BitVec 64} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {R : Mem 64 → Prop} {h : FullHdr} {vs : ArrVals} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      ArrSet h [.watch_vec, .arena, .watch_stk, .wsort] vs ⋆ F hp h ⋆ R) m := by
  rw [arrSet_carve_newClause_mark h vs] at hm
  rw [← sep_assoc (p := Eq (h.At hp)), ← sep_assoc (p := Eq (h.At hp)),
    ← sep_assoc (p := Eq (h.At hp))] at hm
  exact hm

private theorem nc_pack_mark {hp : BitVec 64} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {R : Mem 64 → Prop} {h : FullHdr} {vs : ArrVals} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i32) h.glue_used vs.glue_used ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      ArrSet h [.watch_vec, .arena, .watch_stk, .wsort] vs ⋆ F hp h ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m := by
  rw [arrSet_carve_newClause_mark h vs]
  rw [sep_assoc (p := Eq (h.At hp)), sep_assoc (p := Eq (h.At hp)),
    sep_assoc (p := Eq (h.At hp))] at hm
  exact hm

private theorem nc_carve_copy {hp : BitVec 64} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {R : Mem 64 → Prop} {h : FullHdr} {vs : ArrVals} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      ArrSet h [.flags, .watch_vec, .watch_stk, .wsort, .glue_used] vs ⋆ F hp h ⋆ R) m := by
  rw [arrSet_carve_newClause_copy h vs] at hm
  rw [← sep_assoc (p := Eq (h.At hp)), ← sep_assoc (p := Eq (h.At hp))] at hm; exact hm

private theorem nc_pack_copy {hp : BitVec 64} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {R : Mem 64 → Prop} {h : FullHdr} {vs : ArrVals} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      ArrSet h [.flags, .watch_vec, .watch_stk, .wsort, .glue_used] vs ⋆ F hp h ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m := by
  rw [arrSet_carve_newClause_copy h vs]
  rw [sep_assoc (p := Eq (h.At hp)), sep_assoc (p := Eq (h.At hp))] at hm; exact hm

private theorem nc_arrLens_of_7 {h : FullHdr} {vs : ArrVals}
    (hfl : vs.flags.length = h.max_vars.toNat)
    (hwv : vs.watch_vec.length = 4 * h.max_vars.toNat)
    (har : vs.arena.length = h.arena_cap.toNat)
    (hws : vs.watch_stk.length = h.wcap.toNat)
    (hwo : vs.wsort.length = 2 * h.max_vars.toNat)
    (htl : vs.tmp_lits.length = h.max_vars.toNat)
    (hgu : vs.glue_used.length = 64) : ArrLensOk h newClauseArrs vs := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha; · exact hfl
  rcases List.mem_cons.mp ha with rfl | ha; · exact hwv
  rcases List.mem_cons.mp ha with rfl | ha; · exact har
  rcases List.mem_cons.mp ha with rfl | ha; · exact hws
  rcases List.mem_cons.mp ha with rfl | ha; · exact hwo
  rcases List.mem_cons.mp ha with rfl | ha; · exact htl
  rcases List.mem_cons.mp ha with rfl | ha; · exact hgu
  exact False.elim (List.not_mem_nil ha)

private theorem nc_rem_mark_eq (h : FullHdr) (vs : ArrVals) (fl gu : List (BitVec 32)) :
    ArrSet h [.watch_vec, .arena, .watch_stk, .wsort] { vs with flags := fl, glue_used := gu } =
      ArrSet h [.watch_vec, .arena, .watch_stk, .wsort] vs :=
  ArrSet.congr_vals fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hc; · rfl
    rcases List.mem_cons.mp hc with rfl | hc; · rfl
    rcases List.mem_cons.mp hc with rfl | hc; · rfl
    rcases List.mem_cons.mp hc with rfl | hc; · rfl
    exact False.elim (List.not_mem_nil hc)

private theorem nc_rem_copy_eq (h : FullHdr) (vs : ArrVals) (ar : List (BitVec 32)) :
    ArrSet h [.flags, .watch_vec, .watch_stk, .wsort, .glue_used] { vs with arena := ar } =
      ArrSet h [.flags, .watch_vec, .watch_stk, .wsort, .glue_used] vs :=
  ArrSet.congr_vals fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hc; · rfl
    rcases List.mem_cons.mp hc with rfl | hc; · rfl
    rcases List.mem_cons.mp hc with rfl | hc; · rfl
    rcases List.mem_cons.mp hc with rfl | hc; · rfl
    rcases List.mem_cons.mp hc with rfl | hc; · rfl
    exact False.elim (List.not_mem_nil hc)

private theorem nc_out_push {vs : ArrVals} {wvec wstk wsort : List (BitVec 32)}
    {a : ArrayFieldTag} (ha : a ∉ newClauseArrs) :
    ({ vs with watch_vec := wvec, watch_stk := wstk, wsort := wsort } : ArrVals).get a =
      vs.get a := by
  change (((vs.set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort).get a = vs.get a
  rw [ArrVals.get_set_ne_get _ (show a ≠ .wsort from fun h => ha (h ▸ by decide)) wsort,
    ArrVals.get_set_ne_get _ (show a ≠ .watch_stk from fun h => ha (h ▸ by decide)) wstk,
    ArrVals.get_set_ne_get _ (show a ≠ .watch_vec from fun h => ha (h ▸ by decide)) wvec]

private theorem nc_out_push_fg {vs : ArrVals} {fl gu wvec wstk wsort : List (BitVec 32)}
    {a : ArrayFieldTag} (ha : a ∉ newClauseArrs) :
    ({ vs with
        flags := fl, glue_used := gu, watch_vec := wvec, watch_stk := wstk,
        wsort := wsort } : ArrVals).get a = vs.get a := by
  change (((((vs.set .flags fl).set .glue_used gu).set .watch_vec wvec).set
    .watch_stk wstk).set .wsort wsort).get a = vs.get a
  rw [ArrVals.get_set_ne_get _ (show a ≠ .wsort from fun h => ha (h ▸ by decide)) wsort,
    ArrVals.get_set_ne_get _ (show a ≠ .watch_stk from fun h => ha (h ▸ by decide)) wstk,
    ArrVals.get_set_ne_get _ (show a ≠ .watch_vec from fun h => ha (h ▸ by decide)) wvec,
    ArrVals.get_set_ne_get _ (show a ≠ .glue_used from fun h => ha (h ▸ by decide)) gu,
    ArrVals.get_set_ne_get _ (show a ≠ .flags from fun h => ha (h ▸ by decide)) fl]

private theorem nc_gu_upd_props {gu : List (BitVec 32)} {c : Prop} [Decidable c]
    (hgu : gu.length = 64) :
    let gu' := if c then extSet64List gu 24 (extGet64Val gu 24 + 1#64) else gu
    gu'.length = 64 ∧ gu'[23]? = gu[23]? := by
  intro gu'; dsimp only [gu']
  by_cases hc : c
  · rw [ite_eq_left hc]; unfold extSet64List
    exact ⟨(List.length_set ..).trans ((List.length_set ..).trans hgu),
      by rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]⟩
  · rw [ite_eq_right hc]; exact ⟨hgu, rfl⟩

/-! ## 1. BitVec, `ArrLensOk`, `WatchesInv` & Header Helpers -/

public theorem bv32_tag_large_props {l : BitVec 32} (hl : l.toNat < 2 ^ 31) :
    (l &&& 0x7FFFFFFF#32) &&& 0x80000000#32 = 0#32 ∧
      (l &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
      (l &&& 0x7FFFFFFF#32).toNat = l.toNat := by
  have htn : (l &&& 0x7FFFFFFF#32).toNat = l.toNat := by
    rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hl]
  refine ⟨?_, ?_, htn⟩
  · rw [BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x80000000#32) = 0#32 from rfl, BitVec.and_zero]
  · intro heq
    exact Nat.ne_of_lt (Nat.lt_trans (htn.symm ▸ hl) (by decide : 2 ^ 31 < 0xFFFFFFFF))
      (congrArg BitVec.toNat heq)

public theorem newClauseArrs_lens_push {h h' : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h newClauseArrs vs)
    (hmv : h'.max_vars = h.max_vars) (hwc : h'.wcap = h.wcap) (hac : h'.arena_cap = h.arena_cap)
    {wvec' wstk' wsort' : List (BitVec 32)}
    (hwv : wvec'.length = 4 * h.max_vars.toNat) (hws : wstk'.length = h.wcap.toNat)
    (hwo : wsort'.length = 2 * h.max_vars.toNat) :
    ArrLensOk h' newClauseArrs
      { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } :=
  nc_arrLens_of_7 (hmv.symm ▸ hlen .flags (by decide)) (hmv.symm ▸ hwv)
    (hac.symm ▸ hlen .arena (by decide)) (hwc.symm ▸ hws) (hmv.symm ▸ hwo)
    (hmv.symm ▸ hlen .tmp_lits (by decide)) (hlen .glue_used (by decide))

public theorem newClauseArrs_lens_pop {h h' : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h newClauseArrs vs)
    (hmv : h'.max_vars = h.max_vars) (hwc : h'.wcap = h.wcap) (hac : h'.arena_cap = h.arena_cap)
    {wvec' wstk' : List (BitVec 32)}
    (hwv : wvec'.length = 4 * h.max_vars.toNat) (hws : wstk'.length = h.wcap.toNat) :
    ArrLensOk h' newClauseArrs { vs with watch_vec := wvec', watch_stk := wstk' } :=
  nc_arrLens_of_7 (hmv.symm ▸ hlen .flags (by decide)) (hmv.symm ▸ hwv)
    (hac.symm ▸ hlen .arena (by decide)) (hwc.symm ▸ hws) (hmv.symm ▸ hlen .wsort (by decide))
    (hmv.symm ▸ hlen .tmp_lits (by decide)) (hlen .glue_used (by decide))

public theorem newClauseArrs_lens_arena {h h' : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h newClauseArrs vs)
    (hmv : h'.max_vars = h.max_vars) (hwc : h'.wcap = h.wcap) (hac : h'.arena_cap = h.arena_cap)
    {ar' : List (BitVec 32)} (har : ar'.length = h.arena_cap.toNat) :
    ArrLensOk h' newClauseArrs { vs with arena := ar' } :=
  nc_arrLens_of_7 (hmv.symm ▸ hlen .flags (by decide)) (hmv.symm ▸ hlen .watch_vec (by decide))
    (hac.symm ▸ har) (hwc.symm ▸ hlen .watch_stk (by decide)) (hmv.symm ▸ hlen .wsort (by decide))
    (hmv.symm ▸ hlen .tmp_lits (by decide)) (hlen .glue_used (by decide))

public theorem newClauseArrs_lens_flags_gu {h h' : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h newClauseArrs vs)
    (hmv : h'.max_vars = h.max_vars) (hwc : h'.wcap = h.wcap) (hac : h'.arena_cap = h.arena_cap)
    {flags' glue_used' : List (BitVec 32)}
    (hfl : flags'.length = h.max_vars.toNat) (hgu : glue_used'.length = 64) :
    ArrLensOk h' newClauseArrs { vs with flags := flags', glue_used := glue_used' } :=
  nc_arrLens_of_7 (hmv.symm ▸ hfl) (hmv.symm ▸ hlen .watch_vec (by decide))
    (hac.symm ▸ hlen .arena (by decide)) (hwc.symm ▸ hlen .watch_stk (by decide))
    (hmv.symm ▸ hlen .wsort (by decide)) (hmv.symm ▸ hlen .tmp_lits (by decide)) hgu

public theorem watchesInv_of_push_fail {F_cur : List (List Nat)} {cv al : Nat}
    {h : FullHdr} {ar wvec wstk : List (BitVec 32)} {lit w0 w1 cnt : BitVec 32}
    {wlen' : BitVec 64} {wvec' wstk' wsort' : List (BitVec 32)}
    (hcv : h.cur_vars.toNat = cv)
    (hw : WatchesInv F_cur cv al h.wlen.toNat ar wvec wstk)
    (hpost : PushWatchPost h wvec wstk lit w0 w1 cnt false wlen' wvec' wstk' wsort') :
    WatchesInv F_cur cv al wlen'.toNat ar wvec' wstk' := by
  refine watchesInv_of_same_slices hw (hcv ▸ hpost.2.2.2.2.1) (fun _ hr => hr) fun l hl => ?_
  by_cases hll : l = lit.toNat
  · have hfa := hpost.2.2.2.2.2.2.2 rfl (hll ▸ (hcv ▸ hl)); subst hll; exact hfa
  · exact hpost.2.2.2.2.2.1 l (hcv ▸ hl) hll

private theorem watchesInv_of_push_bin_ok {F_cur : List (List Nat)} {cv al : Nat}
    {h : FullHdr} {ar wvec wstk : List (BitVec 32)} {lit w0 : BitVec 32}
    {wlen' : BitVec 64} {wvec' wstk' wsort' : List (BitVec 32)}
    (hcv : h.cur_vars.toNat = cv)
    (hw : WatchesInv F_cur cv al h.wlen.toNat ar wvec wstk)
    (hpost : PushWatchPost h wvec wstk lit w0 0#32 1#32 true wlen' wvec' wstk' wsort')
    (hhi : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lit.toNat, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    WatchesInv F_cur cv al wlen'.toNat ar wvec' wstk' := by
  have hok := hpost.2.2.2.2.2.2.1 rfl
  exact watchesInv_of_push_bin hw (hcv ▸ hpost.2.2.2.2.1)
    (fun l hl hne => hpost.2.2.2.2.2.1 l (hcv ▸ hl) hne)
    (by simpa only [show (1#32 : BitVec 32).toNat = 1 from rfl] using hok.2.2.1)
    hok.2.2.2.1 hok.2.2.2.2.1 hhi hne hlt hent

public theorem watchesInv_of_push_large_ok {F_cur : List (List Nat)} {cv al : Nat}
    {h : FullHdr} {ar wvec wstk : List (BitVec 32)} {lit w0 cref : BitVec 32}
    {wlen' : BitVec 64} {wvec' wstk' wsort' : List (BitVec 32)}
    (hcv : h.cur_vars.toNat = cv)
    (hw : WatchesInv F_cur cv al h.wlen.toNat ar wvec wstk)
    (hpost : PushWatchPost h wvec wstk lit w0 cref 2#32 true wlen' wvec' wstk' wsort')
    (hlo : (w0 &&& 0x80000000#32) = 0#32) (hlt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ arenaClauseRefs ar al) :
    WatchesInv F_cur cv al wlen'.toNat ar wvec' wstk' := by
  have hok := hpost.2.2.2.2.2.2.1 rfl
  exact watchesInv_of_push_large hw (hcv ▸ hpost.2.2.2.2.1)
    (fun l hl hne => hpost.2.2.2.2.2.1 l (hcv ▸ hl) hne)
    (by simpa only [show (2#32 : BitVec 32).toNat = 2 from rfl] using hok.2.2.1)
    hok.2.2.2.1 hok.2.2.2.2.1 (hok.2.2.2.2.2 rfl) hlo hlt href

private theorem newClauseBinHdr_push1 (h : FullHdr) (wlen1 wu1 : BitVec 64) :
    newClauseBinHdr h wlen1 wu1 h.num_binary = pushWatchHdr h wlen1 wu1 := rfl
private theorem newClauseBinHdr_pop (h : FullHdr) (wlen1 wu1 wlen2 wu2 wu3 : BitVec 64) :
    newClauseBinHdr h wlen2 wu3 h.num_binary =
      ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3) := rfl
private theorem newClauseBinHdr_ok (h : FullHdr) (wlen1 wu1 wlen2 wu2 nb' : BitVec 64) :
    newClauseBinHdr h wlen2 wu2 nb' =
      ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary nb') := rfl
public theorem newClauseLargeHdr_push1_fail (h : FullHdr) (alen1 wlen1 wu1 : BitVec 64) :
    newClauseLargeHdr h h.arena_len wlen1 wu1 h.first_reducible h.num_irred h.num_redundant =
      ((pushWatchHdr (h.set_arena_len alen1) wlen1 wu1).set_arena_len h.arena_len) := rfl
public theorem newClauseLargeHdr_pop_fail (h : FullHdr)
    (alen1 wlen1 wu1 wlen2 wu2 wu3 : BitVec 64) :
    newClauseLargeHdr h h.arena_len wlen2 wu3 h.first_reducible h.num_irred h.num_redundant =
      ((((pushWatchHdr (pushWatchHdr (h.set_arena_len alen1) wlen1 wu1) wlen2 wu2).set_wusable
        wu3).set_arena_len h.arena_len)) := rfl
public theorem newClauseLargeHdr_ok (h : FullHdr)
    (alen1 wlen1 wu1 wlen2 wu2 fred' ni' nr' : BitVec 64) :
    newClauseLargeHdr h alen1 wlen2 wu2 fred' ni' nr' =
      ((((pushWatchHdr (pushWatchHdr (h.set_arena_len alen1) wlen1 wu1) wlen2
        wu2).set_first_reducible fred').set_num_irred ni').set_num_redundant nr') := rfl

/-! ## 2. HOAS Sub-Expression Extractors -/

/-- Dummy `Val t` inhabitant used to skip dead continuations in HOAS step extractors. -/
@[expose] public noncomputable def ncDummyVal : (t : Ty) → Val t
  | .bool => false
  | .bits n => 0#n
  | .float f => 0#f.width
  | .pair a b => (ncDummyVal a, ncDummyVal b)

@[expose] public noncomputable def ncDummyTup : (ts : List Ty) → Tup Val ts
  | [] => ()
  | t :: ts => (ncDummyVal t, ncDummyTup ts)

@[expose] public noncomputable def eNcToStop {rs : List Ty} (e : Expr Val Cont rs) :
    Expr Val Cont rs :=
  @Expr.rec Val Cont rs (fun _ => Expr Val Cont rs) (fun _ _ => PUnit)
    (fun {ts} _ _ ih => ih (ncDummyTup ts)) (fun _ _ ih => ih 0#64) (fun _ _ ih => ih 0#64)
    (fun t _ _ ih => ih (ncDummyVal t)) (fun _ _ _ ih => ih)
    (fun f {_ _} args k hint _ => .call f args k hint)
    (fun tbl {_ _} idx args k _ => .callTable tbl idx args k)
    (fun fn {_ _} args k _ => .callInd fn args k)
    (fun sz al {_} body k _ _ => .stackalloc sz al body k)
    (fun c t e' _ _ => .jnz c t e') (fun j args => .jump j args) (fun vs => .ret vs)
    (fun f {_} args => .exit f args) .hlt (fun b k _ _ => .group b k)
    PUnit.unit (fun _ _ _ _ => PUnit.unit) e

@[expose] public noncomputable def eNcLetSkip {rs : List Ty} (e : Expr Val Cont rs) :
    Expr Val Cont rs :=
  @Expr.rec Val Cont rs (fun _ => Expr Val Cont rs) (fun _ _ => PUnit)
    (fun {ts} _ _ ih => ih (ncDummyTup ts))
    (fun sym k _ => .roAddr sym k) (fun sym k _ => .fnAddr sym k)
    (fun t a k _ => .load t a k) (fun v a k _ => .store v a k)
    (fun f {_ _} args k hint _ => .call f args k hint)
    (fun tbl {_ _} idx args k _ => .callTable tbl idx args k)
    (fun fn {_ _} args k _ => .callInd fn args k)
    (fun sz al {_} body k _ _ => .stackalloc sz al body k)
    (fun c t e' _ _ => .jnz c t e') (fun j args => .jump j args) (fun vs => .ret vs)
    (fun f {_} args => .exit f args) .hlt (fun b k _ _ => .group b k)
    PUnit.unit (fun _ _ _ _ => PUnit.unit) e

@[expose] public noncomputable def eNcLd64 {rs : List Ty} (v : BitVec 64)
    (e : Expr Val Cont rs) : Expr Val Cont rs :=
  @Expr.casesOn Val Cont rs (fun _ => Expr Val Cont rs) e
    (fun op k => .let_ op k) (fun sym k => .roAddr sym k) (fun sym k => .fnAddr sym k)
    (fun t a k =>
      @Ty.casesOn (fun t' => (Val t' → Expr Val Cont rs) → Expr Val Cont rs) t
        (fun k' => .load .bool a k')
        (fun n k' => if h : n = 64 then k' (h ▸ v) else .load (.bits n) a k')
        (fun f k' => .load (.float f) a k') (fun p q k' => .load (.pair p q) a k') k)
    (fun u a k => .store u a k) (fun f {_ _} args k hint => .call f args k hint)
    (fun tbl {_ _} idx args k => .callTable tbl idx args k)
    (fun fn {_ _} args k => .callInd fn args k)
    (fun sz al {_} body k => .stackalloc sz al body k)
    (fun c t e' => .jnz c t e') (fun j args => .jump j args) (fun vs => .ret vs)
    (fun f {_} args => .exit f args) .hlt (fun b k => .group b k)

@[expose] public noncomputable def eNcCall64 {rs : List Ty} (v : BitVec 64)
    (e : Expr Val Cont rs) : Expr Val Cont rs :=
  @Expr.casesOn Val Cont rs (fun _ => Expr Val Cont rs) e
    (fun op k => .let_ op k) (fun sym k => .roAddr sym k) (fun sym k => .fnAddr sym k)
    (fun t a k => .load t a k) (fun u a k => .store u a k)
    (fun f {_ bs} args k hint =>
      @List.casesOn Ty (fun bs' => (Tup Val bs' → Expr Val Cont rs) → Expr Val Cont rs) bs
        (fun k' => .call f args k' hint)
        (fun t ts k' =>
          @List.casesOn Ty (fun ts' => (Tup Val (t :: ts') → Expr Val Cont rs) → Expr Val Cont rs)
            ts
            (fun k'' =>
              @Ty.casesOn (fun t' => (Val t' × PUnit → Expr Val Cont rs) → Expr Val Cont rs) t
                (fun k''' => .call f (bs := [.bool]) args k''' hint)
                (fun n k''' =>
                  if h : n = 64 then k''' (h ▸ v, ())
                  else .call f (bs := [.bits n]) args k''' hint)
                (fun fl k''' => .call f (bs := [.float fl]) args k''' hint)
                (fun p q k''' => .call f (bs := [.pair p q]) args k''' hint) k'')
            (fun u us k'' => .call f (bs := t :: u :: us) args k'' hint) k') k)
    (fun tbl {_ _} idx args k => .callTable tbl idx args k)
    (fun fn {_ _} args k => .callInd fn args k)
    (fun sz al {_} body k => .stackalloc sz al body k)
    (fun c t e' => .jnz c t e') (fun j args => .jump j args) (fun vs => .ret vs)
    (fun f {_} args => .exit f args) .hlt (fun b k => .group b k)

@[expose] public noncomputable def eNcCallBool {rs : List Ty} (v : Bool)
    (e : Expr Val Cont rs) : Expr Val Cont rs :=
  @Expr.casesOn Val Cont rs (fun _ => Expr Val Cont rs) e
    (fun op k => .let_ op k) (fun sym k => .roAddr sym k) (fun sym k => .fnAddr sym k)
    (fun t a k => .load t a k) (fun u a k => .store u a k)
    (fun f {_ bs} args k hint =>
      @List.casesOn Ty (fun bs' => (Tup Val bs' → Expr Val Cont rs) → Expr Val Cont rs) bs
        (fun k' => .call f args k' hint)
        (fun t ts k' =>
          @List.casesOn Ty (fun ts' => (Tup Val (t :: ts') → Expr Val Cont rs) → Expr Val Cont rs)
            ts
            (fun k'' =>
              @Ty.casesOn (fun t' => (Val t' × PUnit → Expr Val Cont rs) → Expr Val Cont rs) t
                (fun k''' => k''' (v, ()))
                (fun n k''' => .call f (bs := [.bits n]) args k''' hint)
                (fun fl k''' => .call f (bs := [.float fl]) args k''' hint)
                (fun p q k''' => .call f (bs := [.pair p q]) args k''' hint) k'')
            (fun u us k'' => .call f (bs := t :: u :: us) args k'' hint) k') k)
    (fun tbl {_ _} idx args k => .callTable tbl idx args k)
    (fun fn {_ _} args k => .callInd fn args k)
    (fun sz al {_} body k => .stackalloc sz al body k)
    (fun c t e' => .jnz c t e') (fun j args => .jump j args) (fun vs => .ret vs)
    (fun f {_} args => .exit f args) .hlt (fun b k => .group b k)

@[expose] public noncomputable def eNcJnzT {rs : List Ty} (e : Expr Val Cont rs) :
    Expr Val Cont rs :=
  @Expr.casesOn Val Cont rs (fun _ => Expr Val Cont rs) e
    (fun op k => .let_ op k) (fun sym k => .roAddr sym k) (fun sym k => .fnAddr sym k)
    (fun t a k => .load t a k) (fun u a k => .store u a k)
    (fun f {_ _} args k hint => .call f args k hint)
    (fun tbl {_ _} idx args k => .callTable tbl idx args k)
    (fun fn {_ _} args k => .callInd fn args k)
    (fun sz al {_} body k => .stackalloc sz al body k)
    (fun _ t _ => t) (fun j args => .jump j args) (fun vs => .ret vs)
    (fun f {_} args => .exit f args) .hlt (fun b k => .group b k)

@[expose] public noncomputable def eNcJnzE {rs : List Ty} (e : Expr Val Cont rs) :
    Expr Val Cont rs :=
  @Expr.casesOn Val Cont rs (fun _ => Expr Val Cont rs) e
    (fun op k => .let_ op k) (fun sym k => .roAddr sym k) (fun sym k => .fnAddr sym k)
    (fun t a k => .load t a k) (fun u a k => .store u a k)
    (fun f {_ _} args k hint => .call f args k hint)
    (fun tbl {_ _} idx args k => .callTable tbl idx args k)
    (fun fn {_ _} args k => .callInd fn args k)
    (fun sz al {_} body k => .stackalloc sz al body k)
    (fun _ _ e' => e') (fun j args => .jump j args) (fun vs => .ret vs)
    (fun f {_} args => .exit f args) .hlt (fun b k => .group b k)

c0_subexpr! newClauseBinFalseSub from kissat_new_clause_body at
  [letSkip 1, loadSkip 1, to_jnz, jnzT]

c0_subexpr! newClauseCopySub from kissat_new_clause_body at
  [letSkip 1, loadSkip 1, to_jnz, jnzF, to_jnz, jnzF,
   to_call "kissat_allocate_clause", callSkip 1, to_jnz, jnzF, letSkip 1, loadSkip 1]

@[expose, reducible] public noncomputable def newClauseBinExpr (flagsPhase : Bool)
    (hp : BitVec 64) (_sz _glue : BitVec 32) (_red : Bool) (tmpLits : BitVec 64) :
    Expr Val Cont [i64] :=
  match flagsPhase with
  | true =>
    eNcJnzT (eNcCallBool true (eNcToStop
      (eNcJnzT (eNcCallBool true (eNcToStop (newClauseBinFalseSub hp tmpLits))))))
  | false => newClauseBinFalseSub hp tmpLits

@[expose, reducible] public noncomputable def newClauseCopyExpr (hp : BitVec 64)
    (sz glue : BitVec 32) (red : Bool) (tmpLits cref arenaPtr : BitVec 64) :
    Expr Val Cont [i64] :=
  let e0 := kissat_new_clause_body Val Cont (hp, sz, glue, red, ())
  let e1 := eNcLd64 tmpLits (eNcLetSkip e0)
  let e2 := eNcJnzE (eNcToStop (eNcJnzE (eNcToStop e1)))
  let e3 := eNcJnzE (eNcToStop (eNcCall64 cref e2))
  eNcLd64 arenaPtr (eNcLetSkip e3)

private theorem newClauseCopyExpr_eq_sub (hp : BitVec 64) (sz glue : BitVec 32) (red : Bool)
    (tmpLits cref arenaPtr : BitVec 64) :
    newClauseCopyExpr hp sz glue red tmpLits cref arenaPtr =
      newClauseCopySub hp sz red tmpLits cref arenaPtr := rfl

private def ncBinTrueExpr (hp tmp : BitVec 64) : Expr Val Cont [i64] :=
  ncLd32Sext tmp 0#32 fun l0 =>
  .call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal" (.var hp, .var l0, ()) fun _ =>
  ncLd32Sext tmp 1#32 fun l1 =>
  .call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal" (.var hp, .var l1, ()) fun _ =>
  ncIncHdr hp 504 (.ret (.imm 4294967294, ()))

private def ncPostRetExpr (hp cref : BitVec 64) (sz : BitVec 32) (red : Bool)
    (tmp : BitVec 64) : Expr Val Cont [i64] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ => .ret (.var cref, ())) .nil) fun Js =>
  .jnz (.var red)
    (ncIncHdr hp 496
      (.group (sig := [[]]) (fun _ => .cons (fun _ => .jump Js.fst ()) .nil) fun Js1 =>
       ncLdHdr hp 480 fun ld =>
       .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var ld, .imm 4294967295, ())) fun c =>
       .jnz (.var c.fst) (ncStHdr hp 480 (.var cref) (.jump Js1.fst ())) (.jump Js1.fst ())))
    (ncIncHdr hp 488
      (.group (sig := [[i32]])
        (fun Jm => .cons (fun p =>
          .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p.fst, .var sz, ())) fun c =>
          .jnz (.var c.fst)
            (ncLd32Zext tmp p.fst fun ld =>
             .call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
               (.var hp, .var ld, ()) fun _ =>
             .let_ (Op.mk (.add i32) (.var p.fst, .imm 1, ())) fun p1 =>
             .jump Jm.fst (.var p1.fst, ()))
            (.jump Js.fst ())) .nil)
        fun Jm => .jump Jm.fst (.imm 0, ())))

private def ncPushExpr (hp cref : BitVec 64) (sz : BitVec 32) (red : Bool)
    (tmp : BitVec 64) : Expr Val Cont [i64] :=
  ncLd32Sext tmp 0#32 fun l0 =>
  ncLd32Sext tmp 1#32 fun l1 =>
  .let_ (Op.mk (.and i32) (.var l1, .imm 2147483647, ())) fun w0 =>
  .let_ (Op.mk (.trunc 64 32) (.var cref, ())) fun c0 =>
  .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
    (.var hp, .var l0, .var w0.fst, .var c0.fst, .imm 2, ()) fun ok1 =>
  .jnz (.var ok1.fst)
    (ncLd32Sext tmp 1#32 fun l1' =>
     ncLd32Sext tmp 0#32 fun l0' =>
     .let_ (Op.mk (.and i32) (.var l0', .imm 2147483647, ())) fun w1 =>
     .let_ (Op.mk (.trunc 64 32) (.var cref, ())) fun c1 =>
     .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
       (.var hp, .var l1', .var w1.fst, .var c1.fst, .imm 2, ()) fun ok2 =>
     .jnz (.var ok2.fst) (ncPostRetExpr hp cref sz red tmp)
       (ncLd32Sext tmp 0#32 fun lp =>
        .call (as := [i64, i32, i32]) (bs := []) "kissat_pop_watch"
          (.var hp, .var lp, .imm 2, ()) fun _ =>
        ncStHdr hp 48 (.var cref) (.ret (.imm 4294967295, ()))))
    (ncStHdr hp 48 (.var cref) (.ret (.imm 4294967295, ())))

/-! ## 3. Binary (`size = 2`) Phase Proofs -/

private theorem newClauseBinFlagsNb_wp (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {hp : BitVec 64} {h2 : FullHdr} {vs2 : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m2 : Mem 64}
    (hmv : h2.max_vars.toNat < 2 ^ 29)
    (hflg_len : vs2.flags.length = h2.max_vars.toNat)
    (hgu_len : vs2.glue_used.length = 64)
    (h2_le_tl : 2 ≤ vs2.tmp_lits.length)
    (ha_lt : vs2.tmp_lits[0].toNat < 2 * h2.cur_vars.toNat)
    (hb_lt : vs2.tmp_lits[1].toNat < 2 * h2.cur_vars.toNat)
    (hcv_le : h2.cur_vars.toNat ≤ h2.max_vars.toNat)
    (hm2 : (Eq (h2.At hp) ⋆ ArrSet h2 newClauseArrs vs2 ⋆ F hp h2 ⋆ R) m2)
    (hDone : ∀ (flags' glue_used' : List (BitVec 32)) (m' : Mem 64),
      flags'.length = h2.max_vars.toNat → glue_used'.length = 64 →
      glue_used'[23]? = vs2.glue_used[23]? →
      (Eq ((h2.set_num_binary (h2.num_binary + 1#64)).At hp) ⋆
        ArrSet (h2.set_num_binary (h2.num_binary + 1#64)) newClauseArrs
          { vs2 with flags := flags', glue_used := glue_used' } ⋆
        F hp (h2.set_num_binary (h2.num_binary + 1#64)) ⋆ R) m' →
      Q (0xFFFFFFFE#64, ()) m') :
    wp Γ Q X (ncBinTrueExpr hp h2.tmp_lits) m2 := by
  let lit0 := vs2.tmp_lits[0]
  let lit1 := vs2.tmp_lits[1]
  have htl0 : 0 < vs2.tmp_lits.length := Nat.lt_of_lt_of_le (by decide) h2_le_tl
  have htl1 : 1 < vs2.tmp_lits.length := Nat.lt_of_lt_of_le (by decide) h2_le_tl
  have hcv_32 : h2.cur_vars.toNat < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hcv_le hmv) (by decide)
  have hm2c := nc_carve_mark hm2
  refine nc_ld32_0 htl0 (sep7_4 hm2c) <| head_wp_call (vs := (hp, lit0, ())) rfl <| hMark _ _ _ _ ?_
  refine ⟨h2, vs2.flags, vs2.glue_used, _, hcv_32, hflg_len.symm ▸ hcv_le, hgu_len,
    sep_mark_pack hm2c, ?_⟩
  rw [ite_eq_right (Nat.not_le.mpr (Nat.div_lt_of_lt_mul ha_lt))]
  intro m4; dsimp only; intro hm4
  let fl1 := vs2.flags.set (lit0.toNat / 2) ((vs2.flags[lit0.toNat / 2]?.getD 0#32) ||| 8#32 |||
    if (lit0 &&& 1#32) ≠ 0#32 then 64#32 else 32#32)
  let gu1 := if ((vs2.flags[lit0.toNat / 2]?.getD 0#32) &&&
      (if (lit0 &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
    then extSet64List vs2.glue_used 24 (extGet64Val vs2.glue_used 24 + 1#64) else vs2.glue_used
  have hfl1_len : fl1.length = h2.max_vars.toNat := (List.length_set ..).trans hflg_len
  obtain ⟨hgu1_len, hgu1_23⟩ := nc_gu_upd_props (c := ((vs2.flags[lit0.toNat / 2]?.getD 0#32) &&&
    (if (lit0 &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32) hgu_len
  refine nc_ld32_1 htl1 (sep7_4 (sep_mark_unpack hm4)) <|
    head_wp_call (vs := (hp, lit1, ())) rfl <| hMark _ _ _ _ ?_
  refine ⟨h2, fl1, gu1, _, hcv_32, hfl1_len.symm ▸ hcv_le, hgu1_len, hm4, ?_⟩
  rw [ite_eq_right (Nat.not_le.mpr (Nat.div_lt_of_lt_mul hb_lt))]
  intro m5; dsimp only; intro hm5
  let fl2 := fl1.set (lit1.toNat / 2) ((fl1[lit1.toNat / 2]?.getD 0#32) ||| 8#32 |||
    if (lit1 &&& 1#32) ≠ 0#32 then 64#32 else 32#32)
  let gu2 := if ((fl1[lit1.toNat / 2]?.getD 0#32) &&&
      (if (lit1 &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
    then extSet64List gu1 24 (extGet64Val gu1 24 + 1#64) else gu1
  have hfl2_len : fl2.length = h2.max_vars.toNat := (List.length_set ..).trans hfl1_len
  obtain ⟨hgu2_len, hgu2_23⟩ := nc_gu_upd_props (c := ((fl1[lit1.toNat / 2]?.getD 0#32) &&&
    (if (lit1 &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32) hgu1_len
  refine nc_inc_hdr (by decide) (FullHdr.slice_num_binary h2)
    (FullHdr.set_num_binary_toBytes h2 (h2.num_binary + 1#64)) (sep7_1 (sep_mark_unpack hm5))
    fun m6 hm6 => head_wp_ret rfl <| hDone fl2 gu2 m6 hfl2_len hgu2_len (hgu2_23.trans hgu1_23) ?_
  let h3 := h2.set_num_binary (h2.num_binary + 1#64)
  let vs3 : ArrVals := { vs2 with flags := fl2, glue_used := gu2 }
  have hm6u := sep7_1u hm6
  rw [← nc_rem_mark_eq h2 vs2 fl2 gu2, ArrSet.congr_hdr (show h2.CfgEq h3 from rfl),
    hF hp h2 h3 rfl] at hm6u
  exact nc_pack_mark (h := h3) (vs := vs3) hm6u

private theorem newClauseBin_wp (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2)
    (W : FullHdr → Prop := fun _ => True)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith newClauseArrs F W))
    (hPop : Γ.Has "kissat_pop_watch" (popWatchSpecWith newClauseArrs F W))
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {hp : BitVec 64} {sz glue : BitVec 32} {red : Bool}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwl_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hmv_ge2 : 2 ≤ h.max_vars.toNat)
    (hlen : ArrLensOk h newClauseArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hW : W h)
    (hW_push : ∀ h1 wlen' wu', W h1 → wlen'.toNat ≤ h1.wcap.toNat → W (pushWatchHdr h1 wlen' wu'))
    (ha_lt : (vs.tmp_lits[0]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hb_lt : (vs.tmp_lits[1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hne_ab : vs.tmp_lits[0]?.getD 0#32 ≠ vs.tmp_lits[1]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m)
    (hRet_fail1 : ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32)) (m' : Mem 64),
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        (((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
        0#32 1#32 false wlen1 wvec1 wstk1 wsort1 →
      (Eq ((pushWatchHdr h wlen1 wu1).At hp) ⋆
        ArrSet (pushWatchHdr h wlen1 wu1) newClauseArrs
          { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 } ⋆
        F hp (pushWatchHdr h wlen1 wu1) ⋆ R) m' → Q (0xFFFFFFFF#64, ()) m')
    (hRet_fail2 : ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
      (wlen2 wu2 wu3 : BitVec 64) (wvec2 wstk2 wsort2 wvec3 wstk3 : List (BitVec 32)) (m' : Mem 64),
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        (((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
        0#32 1#32 true wlen1 wvec1 wstk1 wsort1 →
      PushWatchPost (pushWatchHdr h wlen1 wu1) wvec1 wstk1 (vs.tmp_lits[1]?.getD 0#32)
        (((vs.tmp_lits[0]?.getD 0#32) &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
        0#32 1#32 false wlen2 wvec2 wstk2 wsort2 →
      PopWatchPost (pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2)
        wvec2 wstk2 (vs.tmp_lits[0]?.getD 0#32) 1#32 wvec3 wstk3 →
      (Eq (((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3).At hp) ⋆
        ArrSet ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3) newClauseArrs
          { vs with watch_vec := wvec3, watch_stk := wstk3, wsort := wsort2 } ⋆
        F hp ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3) ⋆ R) m' →
      Q (0xFFFFFFFF#64, ()) m')
    (hRet_ok : ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
      (wlen2 wu2 : BitVec 64) (wvec2 wstk2 wsort2 flags' glue_used' : List (BitVec 32))
      (m' : Mem 64),
      flags'.length = h.max_vars.toNat → glue_used'.length = 64 →
      glue_used'[23]? = vs.glue_used[23]? →
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        (((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
        0#32 1#32 true wlen1 wvec1 wstk1 wsort1 →
      PushWatchPost (pushWatchHdr h wlen1 wu1) wvec1 wstk1 (vs.tmp_lits[1]?.getD 0#32)
        (((vs.tmp_lits[0]?.getD 0#32) &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
        0#32 1#32 true wlen2 wvec2 wstk2 wsort2 →
      (Eq (((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary
          (h.num_binary + 1#64)).At hp) ⋆
        ArrSet ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary
          (h.num_binary + 1#64)) newClauseArrs
          { vs with
              watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2,
              flags := flags', glue_used := glue_used' } ⋆
        F hp ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary
          (h.num_binary + 1#64)) ⋆ R) m' → Q (0xFFFFFFFE#64, ()) m') :
    wp Γ Q X (newClauseBinExpr false hp sz glue red h.tmp_lits) m := by
  have hmv_29 : h.max_vars.toNat < 2 ^ 29 := hmv_lt
  have htl_len : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have hflg_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have h2_le_tl : 2 ≤ vs.tmp_lits.length := htl_len.symm ▸ hmv_ge2
  have htl0 : 0 < vs.tmp_lits.length := Nat.lt_of_lt_of_le (by decide) h2_le_tl
  have htl1 : 1 < vs.tmp_lits.length := Nat.lt_of_lt_of_le (by decide) h2_le_tl
  have ha_get : vs.tmp_lits[0]?.getD 0#32 = vs.tmp_lits[0]'htl0 := by
    rw [List.getElem?_eq_getElem htl0]; rfl
  have hb_get : vs.tmp_lits[1]?.getD 0#32 = vs.tmp_lits[1]'htl1 := by
    rw [List.getElem?_eq_getElem htl1]; rfl
  rw [ha_get] at ha_lt hne_ab hRet_fail1 hRet_fail2 hRet_ok
  rw [hb_get] at hb_lt hne_ab hRet_fail1 hRet_fail2 hRet_ok
  let a := vs.tmp_lits[0]'htl0; let b := vs.tmp_lits[1]'htl1
  let wb := (b &&& 0x7FFFFFFF#32) ||| 0x80000000#32
  let wa := (a &&& 0x7FFFFFFF#32) ||| 0x80000000#32
  have hcv_2d : h.cur_vars.toNat < 2 * dimacsBound := Nat.lt_of_le_of_lt hcv_le hmv_lt
  have hwb_ne : wb ≠ 0xFFFFFFFF#32 :=
    (bv32_tag_bin_props (l := b) (nc_lt_2p31m1_of_2d hb_lt hcv_2d)).1
  have hwa_ne : wa ≠ 0xFFFFFFFF#32 :=
    (bv32_tag_bin_props (l := a) (nc_lt_2p31m1_of_2d ha_lt hcv_2d)).1
  have hmc := nc_carve_tl hm
  unfold newClauseBinExpr newClauseBinFalseSub; dsimp only
  refine nc_ld32_1 htl1 (sep5_2 hmc) <| head_wp_and rfl rfl <| head_wp_or rfl rfl <|
    nc_ld32_0 htl0 (sep5_2 hmc) <| head_wp_and rfl rfl <| head_wp_or rfl rfl <|
    nc_ld32_0 htl0 (sep5_2 hmc) <| head_wp_call (vs := (hp, a, wb, 0#32, 1#32, ())) rfl <|
    hPush _ _ _ _ ?_
  refine ⟨h, vs, R, hmv_lt, hwc_lt, hcv_le, hwl_le, hlen, hlay, (fun _ => hwb_ne),
    (fun h2 => absurd h2 (by decide)), hW, hm, ?_⟩
  intro ok1 wlen1 wu1 wvec1 wstk1 wsort1 m1 hpost1 hm1
  let h1 := pushWatchHdr h wlen1 wu1
  let vs1 := { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 }
  refine head_wp_jnz rfl (fun hok1 => ?_) (fun hok1 => ?_)
  · subst hok1
    have hlen1 := newClauseArrs_lens_push hlen rfl rfl rfl hpost1.2.1 hpost1.2.2.1 hpost1.2.2.2.1
    have hm1c := nc_carve_tl hm1
    have hW1 := hW_push h wlen1 wu1 hW hpost1.1
    refine nc_ld32_1 htl1 (sep5_2 hm1c) <|
      head_wp_call (vs := (hp, b, wa, 0#32, 1#32, ())) rfl <| hPush _ _ _ _ ?_
    refine ⟨h1, vs1, R, hmv_lt, hwc_lt, hcv_le, hpost1.1, hlen1, hpost1.2.2.2.2.1,
      (fun _ => hwa_ne), (fun h2 => absurd h2 (by decide)), hW1, hm1, ?_⟩
    intro ok2 wlen2 wu2 wvec2 wstk2 wsort2 m2 hpost2 hm2
    let h2 := pushWatchHdr h1 wlen2 wu2
    let vs2 : ArrVals := { vs1 with watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2 }
    refine head_wp_jnz rfl (fun hok2 => ?_) (fun hok2 => ?_)
    · subst hok2
      exact newClauseBinFlagsNb_wp Γ F hF hMark (hp := hp) (h2 := h2) (vs2 := vs2) (Q := Q)
        (X := X) hmv_29 hflg_len hgu_len h2_le_tl ha_lt hb_lt hcv_le hm2
        fun flags' glue_used' m' hfl_eq hgu_eq hgu_23 hm' =>
        hRet_ok wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wvec2 wstk2 wsort2 flags' glue_used' m'
          hfl_eq hgu_eq hgu_23 hpost1 hpost2 hm'
    · subst hok2
      have hlen2 := newClauseArrs_lens_push hlen rfl rfl rfl hpost2.2.1 hpost2.2.2.1 hpost2.2.2.2.1
      have hm2c := nc_carve_tl hm2
      have hws_ge : 1 ≤ watchSize wvec2 a.toNat := by
        have hok1_p := hpost1.2.2.2.2.2.2.1 rfl
        have hfa2 := hpost2.2.2.2.2.2.1 a.toNat ha_lt (fun heq => hne_ab (BitVec.toNat_inj.mp heq))
        rw [hfa2.1, hok1_p.2.2.1, show (1#32 : BitVec 32).toNat = 1 from rfl]
        exact Nat.le_add_left 1 _
      refine nc_ld32_0 htl0 (sep5_2 hm2c) <|
        head_wp_call (vs := (hp, a, 1#32, ())) rfl <| hPop _ _ _ _ ?_
      refine ⟨h2, vs2, R, hmv_lt, hwc_lt, hcv_le, hpost2.1, hlen2, hpost2.2.2.2.2.1,
        ha_lt, (by decide), hws_ge, hW_push h1 wlen2 wu2 hW1 hpost2.1, hm2, ?_⟩
      intro wu3 wvec3 wstk3 m3 hpop hm3
      exact head_wp_ret rfl <| hRet_fail2 wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wu3
        wvec2 wstk2 wsort2 wvec3 wstk3 m3 hpost1 hpost2 hpop hm3
  · subst hok1
    exact head_wp_ret rfl <| hRet_fail1 wlen1 wu1 wvec1 wstk1 wsort1 m1 hpost1 hm1

/-! ## 4. Large Clause Post-Return, Watch-Push & Copy Loop Proofs -/

@[expose] public noncomputable def largeRetHdr
    (h : FullHdr) (cref : BitVec 64) (red : Bool) : FullHdr :=
  let fred' := if red then
    (if h.first_reducible == 0xFFFFFFFF#64 then cref else h.first_reducible)
    else h.first_reducible
  let ni' := if red then h.num_irred else h.num_irred + 1#64
  let nr' := if red then h.num_redundant + 1#64 else h.num_redundant
  ((h.set_first_reducible fred').set_num_irred ni').set_num_redundant nr'

private theorem largeRetHdr_cfgEq (h : FullHdr) (cref : BitVec 64) (red : Bool) :
    h.CfgEq (largeRetHdr h cref red) := by
  cases red <;> simp only [largeRetHdr, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem largeRetHdr_arrSet (h : FullHdr) (cref : BitVec 64) (red : Bool)
    (as : List ArrayFieldTag) (vs : ArrVals) :
    ArrSet (largeRetHdr h cref red) as vs = ArrSet h as vs := by
  cases red <;> simp only [largeRetHdr, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem newClausePostRet_wp
    (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hp cref : BitVec 64) (sz : BitVec 32) (red : Bool)
    (tmpLits : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (htmp_eq : tmpLits = h.tmp_lits)
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hsz_le_mv : sz.toNat ≤ h.max_vars.toNat)
    (hlen : ArrLensOk h newClauseArrs vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m)
    (hRet : ∀ (flags' glue_used' : List (BitVec 32)) (m' : Mem 64),
      flags'.length = h.max_vars.toNat → glue_used'.length = 64 →
      (red = true → flags' = vs.flags ∧ glue_used' = vs.glue_used) →
      (∀ v < h.cur_vars.toNat,
        (flags'[v]?.getD 0#32 &&& 1#32) = (vs.flags[v]?.getD 0#32 &&& 1#32)) →
      glue_used'[23]? = vs.glue_used[23]? →
      (Eq ((largeRetHdr h cref red).At hp) ⋆
        ArrSet (largeRetHdr h cref red) newClauseArrs
          { vs with flags := flags', glue_used := glue_used' } ⋆
        F hp (largeRetHdr h cref red) ⋆ R) m' → Q (cref, ()) m') :
    wp Γ Q X (ncPostRetExpr hp cref sz red tmpLits) m := by
  subst htmp_eq
  let h' := largeRetHdr h cref red
  have hcfg : h.CfgEq h' := largeRetHdr_cfgEq h cref red
  have hF_eq : F hp h = F hp h' := hF hp h h' hcfg
  have hflg_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have htl_len : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have hcv_eq : h'.cur_vars = h.cur_vars := by cases red <;> rfl
  have hcv_32 : h'.cur_vars.toNat < 2 ^ 32 :=
    hcv_eq.symm ▸ Nat.lt_trans (Nat.lt_of_le_of_lt hcv_le hmv_lt) (by decide)
  unfold ncPostRetExpr
  refine wp_join_group (ts := []) (fun _ m' =>
      ∃ fl gu, fl.length = h.max_vars.toNat ∧ gu.length = 64 ∧
        (red = true → fl = vs.flags ∧ gu = vs.glue_used) ∧
        (∀ v < h.cur_vars.toNat,
          (fl[v]?.getD 0#32 &&& 1#32) = (vs.flags[v]?.getD 0#32 &&& 1#32)) ∧
        gu[23]? = vs.glue_used[23]? ∧
        (Eq (h'.At hp) ⋆
          ArrSet h' newClauseArrs { vs with flags := fl, glue_used := gu } ⋆ F hp h' ⋆ R) m')
    (fun _ _ m' ⟨fl, gu, hfl_l, hgu_l, hred, hact, hgu23, hm'⟩ => by
      rw [Blocks.get_here]
      exact head_wp_ret rfl (hRet fl gu m' hfl_l hgu_l hred hact hgu23 hm')) ?_
  intro J hJ
  cases red
  · refine head_wp_jnz (vc := false) rfl (fun h => absurd h (by decide)) fun _ =>
      nc_inc_hdr (by decide) (FullHdr.slice_num_irred h)
        (FullHdr.set_num_irred_toBytes h (h.num_irred + 1#64)) (sep4_1 hm) fun m1 hm1 => ?_
    have heq : h.set_num_irred (h.num_irred + 1#64) = h' := rfl
    rw [heq] at hm1
    have hm1p : (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs vs ⋆ F hp h' ⋆ R) m1 := by
      rw [largeRetHdr_arrSet h cref false newClauseArrs vs, ← hF_eq]; exact sep4_1u hm1
    let Inv : Nat → Tup Val [i32] → Mem 64 → Prop := fun n s m_l =>
      ∃ (fl gu : List (BitVec 32)),
        s.1.toNat ≤ sz.toNat ∧ n = sz.toNat - s.1.toNat ∧
        fl.length = h.max_vars.toNat ∧ gu.length = 64 ∧
        (∀ v < h.cur_vars.toNat, (fl[v]?.getD 0#32 &&& 1#32) = (vs.flags[v]?.getD 0#32 &&& 1#32)) ∧
        gu[23]? = vs.glue_used[23]? ∧
        (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs { vs with flags := fl, glue_used := gu } ⋆
          F hp h' ⋆ R) m_l
    refine wp_loop_group Inv ?_
      (fun _ hJm => head_wp_jump rfl rfl (hJm sz.toNat (0#32, ()) m1
        ⟨vs.flags, vs.glue_used, Nat.zero_le _, (Nat.sub_zero _).symm, hflg_len, hgu_len,
          fun _ _ => rfl, rfl, hm1p⟩))
    rintro J_m n ⟨mi, ⟨⟩⟩ m_l hJm ⟨fl, gu, _, hn_eq, hfl_l, hgu_l, hact, hgu23, hm_l⟩
    rw [Blocks.get_here]; dsimp only at hn_eq
    refine head_wp_cmp_ult (va := mi) (vb := sz) rfl rfl <| head_wp_jnz rfl (fun hlt => ?_)
      (fun _ => head_wp_jump rfl rfl (hJ () m_l
        ⟨fl, gu, hfl_l, hgu_l, fun hr => absurd hr (by decide), hact, hgu23, hm_l⟩))
    have hmi_lt : mi.toNat < sz.toNat := of_decide_eq_true hlt
    have hmi1 : (mi + 1#32).toNat = mi.toNat + 1 := nc_add1_32 rfl hmi_lt hsz_le_mv hmv_lt
    have htl_bd : mi.toNat < vs.tmp_lits.length :=
      htl_len.symm ▸ Nat.lt_of_lt_of_le hmi_lt hsz_le_mv
    have hm_c := nc_carve_mark hm_l
    let lit := vs.tmp_lits[mi.toNat]'htl_bd
    refine nc_ld32_zext htl_bd (sep7_4 hm_c) <|
      head_wp_call (vs := (hp, lit, ())) rfl <| hMark _ _ _ _ ?_
    refine ⟨h', fl, gu, _, hcv_32, hcv_eq.symm ▸ hfl_l.symm ▸ hcv_le, hgu_l,
      sep_mark_pack hm_c, ?_⟩
    by_cases hge : h'.cur_vars.toNat ≤ lit.toNat / 2
    · rw [ite_eq_left hge]
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hJm (sz.toNat - (mi + 1#32).toNat) (mi + 1#32, ()) m_l
          (by rw [hn_eq, hmi1]; exact nc_sub_succ_lt hmi_lt)
          ⟨fl, gu, hmi1.symm ▸ hmi_lt, rfl, hfl_l, hgu_l, hact, hgu23, hm_l⟩
    · rw [ite_eq_right hge]; intro m_nxt; dsimp only; intro hm_nxt
      let v := lit.toNat / 2; let fv := fl[v]?.getD 0#32
      let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
      let fl' := fl.set v (fv ||| 8#32 ||| fbit)
      let gu' := if (fv &&& fbit) = 0#32 then extSet64List gu 24 (extGet64Val gu 24 + 1#64) else gu
      have hfl'_l : fl'.length = h.max_vars.toNat := (List.length_set ..).trans hfl_l
      obtain ⟨hgu'_l, hgu23'⟩ := nc_gu_upd_props (c := (fv &&& fbit) = 0#32) hgu_l
      have hact' : ∀ u < h.cur_vars.toNat,
          (fl'[u]?.getD 0#32 &&& 1#32) = (vs.flags[u]?.getD 0#32 &&& 1#32) := fun u hu => by
        by_cases huv : u = v
        · subst huv
          rw [show fl'[v]?.getD 0#32 = (fv ||| 8#32 ||| fbit) by
            rw [List.getElem?_set_self (hfl_l.symm ▸ Nat.lt_of_lt_of_le hu hcv_le)]; rfl]
          have hbit : ((fv ||| 8#32 ||| fbit) &&& 1#32) = (fv &&& 1#32) := by
            dsimp only [fbit]
            by_cases hlb : (lit &&& 1#32) ≠ 0#32
            · rw [ite_eq_left hlb, BitVec.and_or_distrib_right, BitVec.and_or_distrib_right,
                show (8#32 &&& 1#32) = 0#32 from rfl, show (64#32 &&& 1#32) = 0#32 from rfl,
                BitVec.or_zero, BitVec.or_zero]
            · rw [ite_eq_right hlb, BitVec.and_or_distrib_right, BitVec.and_or_distrib_right,
                show (8#32 &&& 1#32) = 0#32 from rfl, show (32#32 &&& 1#32) = 0#32 from rfl,
                BitVec.or_zero, BitVec.or_zero]
          rw [hbit]; exact hact v hu
        · rw [show fl'[u]?.getD 0#32 = fl[u]?.getD 0#32 by rw [List.getElem?_set_ne (Ne.symm huv)]]
          exact hact u hu
      have hm_pack : (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs
          { vs with flags := fl', glue_used := gu' } ⋆ F hp h' ⋆ R) m_nxt := by
        have hmu := sep_mark_unpack hm_nxt
        rw [nc_rem_mark_eq h' vs fl gu, ← nc_rem_mark_eq h' vs fl' gu'] at hmu
        exact nc_pack_mark (h := h') (vs := { vs with flags := fl', glue_used := gu' }) hmu
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hJm (sz.toNat - (mi + 1#32).toNat) (mi + 1#32, ()) m_nxt
          (by rw [hn_eq, hmi1]; exact nc_sub_succ_lt hmi_lt)
          ⟨fl', gu', hmi1.symm ▸ hmi_lt, rfl, hfl'_l, hgu'_l, hact', hgu23'.trans hgu23, hm_pack⟩
  · refine head_wp_jnz (vc := true) rfl (fun _ =>
      nc_inc_hdr (by decide) (FullHdr.slice_num_redundant h)
        (FullHdr.set_num_redundant_toBytes h (h.num_redundant + 1#64)) (sep4_1 hm) fun m1 hm1 => ?_)
      (fun h => absurd h (by decide))
    let h1 := h.set_num_redundant (h.num_redundant + 1#64)
    refine wp_join_group (ts := []) (fun _ m' =>
        (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs vs ⋆ F hp h' ⋆ R) m')
      (fun _ _ m' hm' => by
        rw [Blocks.get_here]
        exact head_wp_jump rfl rfl (hJ () m' ⟨vs.flags, vs.glue_used, hflg_len, hgu_len,
          fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, rfl, hm'⟩))
      fun _ hJ1 => nc_ld_hdr (by decide) (FullHdr.slice_first_reducible h1) hm1 <|
        head_wp_cmp_eq (va := h.first_reducible) (vb := 0xFFFFFFFF#64) rfl rfl <|
        head_wp_jnz (vc := h.first_reducible == 0xFFFFFFFF#64) rfl (fun hfeq => ?_) (fun hfne => ?_)
    · refine nc_st_hdr (by decide) (FullHdr.slice_first_reducible h1)
        (FullHdr.set_first_reducible_toBytes h1 cref) hm1 fun m2 hm2 =>
        head_wp_jump rfl rfl (hJ1 () m2 ?_)
      have heq : h1.set_first_reducible cref = h' := by
        dsimp only [h', largeRetHdr, h1]; rw [ite_eq_left rfl, ite_eq_left hfeq]; rfl
      rw [heq] at hm2
      rw [largeRetHdr_arrSet h cref true newClauseArrs vs, ← hF_eq]; exact sep4_1u hm2
    · refine head_wp_jump rfl rfl (hJ1 () m1 ?_)
      have heq : h.set_num_redundant (h.num_redundant + 1#64) = h' := by
        dsimp only [h', largeRetHdr]
        rw [ite_eq_left rfl, ite_eq_right (by rw [hfne]; decide)]; rfl
      rw [heq] at hm1
      rw [largeRetHdr_arrSet h cref true newClauseArrs vs, ← hF_eq]; exact sep4_1u hm1

private theorem newClausePush_wp
    (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2)
    (W : FullHdr → Prop := fun _ => True)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith newClauseArrs F W))
    (hPop : Γ.Has "kissat_pop_watch" (popWatchSpecWith newClauseArrs F W))
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {hp cref : BitVec 64} {sz : BitVec 32} {red : Bool}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwl_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hmv_ge2 : 2 ≤ h.max_vars.toNat)
    (hsz_le_mv : sz.toNat ≤ h.max_vars.toNat)
    (hcref_lt : cref.toNat < 2 ^ 31)
    (hlen : ArrLensOk h newClauseArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hW : W h)
    (hW_push : ∀ h1 wlen' wu', W h1 → wlen'.toNat ≤ h1.wcap.toNat → W (pushWatchHdr h1 wlen' wu'))
    (ha_lt : (vs.tmp_lits[0]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hb_lt : (vs.tmp_lits[1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hne_ab : vs.tmp_lits[0]?.getD 0#32 ≠ vs.tmp_lits[1]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m)
    (hRet_fail1 : ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32)) (m' : Mem 64),
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        ((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 false wlen1 wvec1 wstk1 wsort1 →
      (Eq (((pushWatchHdr h wlen1 wu1).set_arena_len cref).At hp) ⋆
        ArrSet ((pushWatchHdr h wlen1 wu1).set_arena_len cref) newClauseArrs
          { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 } ⋆
        F hp ((pushWatchHdr h wlen1 wu1).set_arena_len cref) ⋆ R) m' → Q (0xFFFFFFFF#64, ()) m')
    (hRet_fail2 : ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
      (wlen2 wu2 wu3 : BitVec 64) (wvec2 wstk2 wsort2 wvec3 wstk3 : List (BitVec 32)) (m' : Mem 64),
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        ((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 true wlen1 wvec1 wstk1 wsort1 →
      PushWatchPost (pushWatchHdr h wlen1 wu1) wvec1 wstk1 (vs.tmp_lits[1]?.getD 0#32)
        ((vs.tmp_lits[0]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 false wlen2 wvec2 wstk2 wsort2 →
      PopWatchPost (pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2)
        wvec2 wstk2 (vs.tmp_lits[0]?.getD 0#32) 2#32 wvec3 wstk3 →
      (Eq ((((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3).set_arena_len
          cref).At hp) ⋆
        ArrSet (((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3).set_arena_len
          cref) newClauseArrs
          { vs with watch_vec := wvec3, watch_stk := wstk3, wsort := wsort2 } ⋆
        F hp (((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3).set_arena_len
          cref) ⋆ R) m' → Q (0xFFFFFFFF#64, ()) m')
    (hRet_ok : ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
      (wlen2 wu2 : BitVec 64) (wvec2 wstk2 wsort2 flags' glue_used' : List (BitVec 32))
      (m' : Mem 64),
      let h' := largeRetHdr (pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2) cref red
      flags'.length = h.max_vars.toNat → glue_used'.length = 64 →
      (red = true → flags' = vs.flags ∧ glue_used' = vs.glue_used) →
      (∀ v < h.cur_vars.toNat,
        (flags'[v]?.getD 0#32 &&& 1#32) = (vs.flags[v]?.getD 0#32 &&& 1#32)) →
      glue_used'[23]? = vs.glue_used[23]? →
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        ((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 true wlen1 wvec1 wstk1 wsort1 →
      PushWatchPost (pushWatchHdr h wlen1 wu1) wvec1 wstk1 (vs.tmp_lits[1]?.getD 0#32)
        ((vs.tmp_lits[0]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 true wlen2 wvec2 wstk2 wsort2 →
      (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs
          { vs with
              watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2,
              flags := flags', glue_used := glue_used' } ⋆ F hp h' ⋆ R) m' → Q (cref, ()) m') :
    wp Γ Q X (ncPushExpr hp cref sz red h.tmp_lits) m := by
  have htl_len : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have h2_le_tl : 2 ≤ vs.tmp_lits.length := htl_len.symm ▸ hmv_ge2
  have htl0 : 0 < vs.tmp_lits.length := Nat.lt_of_lt_of_le (by decide) h2_le_tl
  have htl1 : 1 < vs.tmp_lits.length := Nat.lt_of_lt_of_le (by decide) h2_le_tl
  have ha_get : vs.tmp_lits[0]?.getD 0#32 = vs.tmp_lits[0]'htl0 := by
    rw [List.getElem?_eq_getElem htl0]; rfl
  have hb_get : vs.tmp_lits[1]?.getD 0#32 = vs.tmp_lits[1]'htl1 := by
    rw [List.getElem?_eq_getElem htl1]; rfl
  rw [ha_get] at ha_lt hne_ab hRet_fail1 hRet_fail2 hRet_ok
  rw [hb_get] at hb_lt hne_ab hRet_fail1 hRet_fail2 hRet_ok
  let a := vs.tmp_lits[0]'htl0; let b := vs.tmp_lits[1]'htl1
  have hcv_2d : h.cur_vars.toNat < 2 * dimacsBound := Nat.lt_of_le_of_lt hcv_le hmv_lt
  have hwb_ne : (b &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 :=
    (bv32_tag_large_props (l := b) (nc_lt_2p31_of_2d hb_lt hcv_2d)).2.1
  have hwa_ne : (a &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 :=
    (bv32_tag_large_props (l := a) (nc_lt_2p31_of_2d ha_lt hcv_2d)).2.1
  have hcr_ne : BitVec.setWidth 32 cref ≠ 0xFFFFFFFF#32 := fun heq => by
    have hsw : (BitVec.setWidth 32 cref).toNat = cref.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hcref_lt (by decide))]
    exact Nat.ne_of_lt (Nat.lt_trans (hsw.symm ▸ hcref_lt) (by decide : 2 ^ 31 < 0xFFFFFFFF))
      (congrArg BitVec.toNat heq)
  let wb := b &&& 0x7FFFFFFF#32; let wa := a &&& 0x7FFFFFFF#32
  let c32 := BitVec.setWidth 32 cref
  have hmc := nc_carve_tl hm
  unfold ncPushExpr
  refine nc_ld32_0 htl0 (sep5_2 hmc) <| nc_ld32_1 htl1 (sep5_2 hmc) <|
    head_wp_and rfl rfl <| head_wp_trunc rfl (by decide) <|
    head_wp_call (vs := (hp, a, wb, c32, 2#32, ())) rfl <| hPush _ _ _ _ ?_
  refine ⟨h, vs, R, hmv_lt, hwc_lt, hcv_le, hwl_le, hlen, hlay,
    (fun h0 => absurd h0 (by decide)), (fun _ => ⟨hwb_ne, hcr_ne⟩), hW, hm, ?_⟩
  intro ok1 wlen1 wu1 wvec1 wstk1 wsort1 m1 hpost1 hm1
  let h1 := pushWatchHdr h wlen1 wu1
  let vs1 := { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 }
  refine head_wp_jnz rfl (fun hok1 => ?_) (fun hok1 => ?_)
  · subst hok1
    have hlen1 := newClauseArrs_lens_push hlen rfl rfl rfl hpost1.2.1 hpost1.2.2.1 hpost1.2.2.2.1
    have hm1c := nc_carve_tl hm1
    have hW1 := hW_push h wlen1 wu1 hW hpost1.1
    refine nc_ld32_1 htl1 (sep5_2 hm1c) <| nc_ld32_0 htl0 (sep5_2 hm1c) <|
      head_wp_and rfl rfl <| head_wp_trunc rfl (by decide) <|
      head_wp_call (vs := (hp, b, wa, c32, 2#32, ())) rfl <| hPush _ _ _ _ ?_
    refine ⟨h1, vs1, R, hmv_lt, hwc_lt, hcv_le, hpost1.1, hlen1, hpost1.2.2.2.2.1,
      (fun h0 => absurd h0 (by decide)), (fun _ => ⟨hwa_ne, hcr_ne⟩), hW1, hm1, ?_⟩
    intro ok2 wlen2 wu2 wvec2 wstk2 wsort2 m2 hpost2 hm2
    let h2 := pushWatchHdr h1 wlen2 wu2
    let vs2 : ArrVals := { vs1 with watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2 }
    refine head_wp_jnz rfl (fun hok2 => ?_) (fun hok2 => ?_)
    · subst hok2
      have hlen2 := newClauseArrs_lens_push hlen1 rfl rfl rfl hpost2.2.1 hpost2.2.2.1 hpost2.2.2.2.1
      exact newClausePostRet_wp Γ F hF hMark hp cref sz red h.tmp_lits h2 vs2 R m2 Q X rfl
        hmv_lt hcv_le hsz_le_mv hlen2 hm2
        fun flags' glue_used' m' hfl_l hgu_l hred hact hgu23 hm' =>
        hRet_ok wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wvec2 wstk2 wsort2 flags' glue_used' m'
          hfl_l hgu_l hred hact hgu23 hpost1 hpost2 hm'
    · subst hok2
      have hlen2 := newClauseArrs_lens_push hlen rfl rfl rfl hpost2.2.1 hpost2.2.2.1 hpost2.2.2.2.1
      have hm2c := nc_carve_tl hm2
      have hws_ge : 2 ≤ watchSize wvec2 a.toNat := by
        have hok1_p := hpost1.2.2.2.2.2.2.1 rfl
        have hfa2 := hpost2.2.2.2.2.2.1 a.toNat ha_lt (fun heq => hne_ab (BitVec.toNat_inj.mp heq))
        rw [hfa2.1, hok1_p.2.2.1, show (2#32 : BitVec 32).toNat = 2 from rfl]
        exact Nat.le_add_left 2 _
      refine nc_ld32_0 htl0 (sep5_2 hm2c) <|
        head_wp_call (vs := (hp, a, 2#32, ())) rfl <| hPop _ _ _ _ ?_
      refine ⟨h2, vs2, R, hmv_lt, hwc_lt, hcv_le, hpost2.1, hlen2, hpost2.2.2.2.2.1,
        ha_lt, (by decide), hws_ge, hW_push h1 wlen2 wu2 hW1 hpost2.1, hm2, ?_⟩
      intro wu3 wvec3 wstk3 m3 hpop hm3
      let h2' := h2.set_wusable wu3
      refine nc_st_hdr (by decide) (FullHdr.slice_arena_len h2')
        (FullHdr.set_arena_len_toBytes h2' cref) (sep4_1 hm3) fun m4 hm4 =>
        head_wp_ret rfl <| hRet_fail2 wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wu3
          wvec2 wstk2 wsort2 wvec3 wstk3 m4 hpost1 hpost2 hpop ?_
      rw [← hF hp h2' (h2'.set_arena_len cref) rfl]
      exact sep4_1u hm4
  · subst hok1
    refine nc_st_hdr (by decide) (FullHdr.slice_arena_len h1)
      (FullHdr.set_arena_len_toBytes h1 cref) (sep4_1 hm1) fun m2 hm2 =>
      head_wp_ret rfl <| hRet_fail1 wlen1 wu1 wvec1 wstk1 wsort1 m2 hpost1 ?_
    rw [← hF hp h1 (h1.set_arena_len cref) rfl]
    exact sep4_1u hm2

public theorem pushFail_slices {h : FullHdr} {wvec wstk : List (BitVec 32)}
    {lit0 w0 w1 cnt : BitVec 32} {wlen1 : BitVec 64} {wvec1 wstk1 wsort1 : List (BitVec 32)}
    (hp1 : PushWatchPost h wvec wstk lit0 w0 w1 cnt false wlen1 wvec1 wstk1 wsort1) :
    ∀ l < 2 * h.cur_vars.toNat,
      watchSize wvec1 l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk1[watchOff wvec1 l + k]? = wstk[watchOff wvec l + k]? :=
  fun l hl =>
    if hle : l = lit0.toNat then hle ▸ hp1.2.2.2.2.2.2.2 rfl (hle ▸ hl)
    else hp1.2.2.2.2.2.1 l hl hle

public theorem pushFailPop_slices {cv : Nat} {h h1 h2 : FullHdr} {wvec wstk : List (BitVec 32)}
    {lit0 w0 w1 cnt lit1 w0' w1' : BitVec 32}
    {wlen1 : BitVec 64} {wvec1 wstk1 wsort1 : List (BitVec 32)}
    {wlen2 : BitVec 64} {wvec2 wstk2 wsort2 wvec3 wstk3 : List (BitVec 32)}
    (hcv : h.cur_vars.toNat = cv) (hcv1 : h1.cur_vars = h.cur_vars)
    (hcv2 : h2.cur_vars = h1.cur_vars)
    (ha_lt : lit0.toNat < 2 * cv) (hb_lt : lit1.toNat < 2 * cv) (hne : lit0.toNat ≠ lit1.toNat)
    (hp1 : PushWatchPost h wvec wstk lit0 w0 w1 cnt true wlen1 wvec1 wstk1 wsort1)
    (hp2 : PushWatchPost h1 wvec1 wstk1 lit1 w0' w1' cnt false wlen2 wvec2 wstk2 wsort2)
    (hpop : PopWatchPost h2 wvec2 wstk2 lit0 cnt wvec3 wstk3) :
    ∀ l < 2 * cv,
      watchSize wvec3 l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk3[watchOff wvec3 l + k]? = wstk[watchOff wvec l + k]? := by
  intro l hl
  by_cases hla : l = lit0.toNat
  · subst hla
    have hp1_a := hp1.2.2.2.2.2.2.1 rfl
    have hp2_a := hp2.2.2.2.2.2.1 lit0.toNat (by rw [hcv1, hcv]; exact ha_lt) hne
    have hws3 : watchSize wvec3 lit0.toNat = watchSize wvec lit0.toNat := by
      rw [hpop.2.2.2.2.2.1, hp2_a.1, hp1_a.2.2.1, Nat.add_sub_cancel]
    refine ⟨hws3, fun k hk => ?_⟩
    rw [hpop.2.2.2.2.2.2 k (by rw [hp2_a.1, hp1_a.2.2.1, Nat.add_sub_cancel]; exact hk),
      hp2_a.2 k (hp1_a.2.2.1.symm ▸ Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)),
      hp1_a.2.2.2.1 k hk]
  · have h32 := hpop.2.2.2.1 l (by rw [hcv2, hcv1, hcv]; exact hl) hla
    have h10 := hp1.2.2.2.2.2.1 l (by rw [hcv]; exact hl) hla
    by_cases hlb : l = lit1.toNat
    · subst hlb
      have hp2_b := hp2.2.2.2.2.2.2.2 rfl (by rw [hcv1, hcv]; exact hb_lt)
      refine ⟨by rw [h32.2.1, hp2_b.1, h10.1], fun k hk => ?_⟩
      rw [h32.2.2 k (by rw [hp2_b.1, h10.1]; exact hk), hp2_b.2 k (by rw [h10.1]; exact hk),
        h10.2 k hk]
    · have hp2_o := hp2.2.2.2.2.2.1 l (by rw [hcv1, hcv]; exact hl) hlb
      refine ⟨by rw [h32.2.1, hp2_o.1, h10.1], fun k hk => ?_⟩
      rw [h32.2.2 k (by rw [hp2_o.1, h10.1]; exact hk), hp2_o.2 k (by rw [h10.1]; exact hk),
        h10.2 k hk]

public theorem watchesInv_of_push_fail_pop
    {F_cur : List (List Nat)} {cv al al' : Nat}
    {h h1 h2 : FullHdr} {ar ar' wvec wstk : List (BitVec 32)}
    {lit0 w0 w1 cnt lit1 w0' w1' : BitVec 32}
    {wlen1 : BitVec 64} {wvec1 wstk1 wsort1 : List (BitVec 32)}
    {wlen2 : BitVec 64} {wvec2 wstk2 wsort2 wvec3 wstk3 : List (BitVec 32)}
    (hcv : h.cur_vars.toNat = cv) (hcv1 : h1.cur_vars = h.cur_vars)
    (hcv2 : h2.cur_vars = h1.cur_vars) (hwl2 : h2.wlen = wlen2)
    (ha_lt : lit0.toNat < 2 * cv) (hb_lt : lit1.toNat < 2 * cv) (hne : lit0.toNat ≠ lit1.toNat)
    (hrefs : ∀ r, r ∈ arenaClauseRefs ar al → r ∈ arenaClauseRefs ar' al')
    (hw : WatchesInv F_cur cv al h.wlen.toNat ar wvec wstk)
    (hp1 : PushWatchPost h wvec wstk lit0 w0 w1 cnt true wlen1 wvec1 wstk1 wsort1)
    (hp2 : PushWatchPost h1 wvec1 wstk1 lit1 w0' w1' cnt false wlen2 wvec2 wstk2 wsort2)
    (hpop : PopWatchPost h2 wvec2 wstk2 lit0 cnt wvec3 wstk3) :
    WatchesInv F_cur cv al' wlen2.toNat ar' wvec3 wstk3 :=
  watchesInv_of_same_slices hw (by simpa only [hcv, hcv1, hcv2, hwl2] using hpop.2.2.1) hrefs
    (pushFailPop_slices hcv hcv1 hcv2 ha_lt hb_lt hne hp1 hp2 hpop)

public theorem newClauseCopyLoop
    (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2)
    (W : FullHdr → Prop := fun _ => True)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith newClauseArrs F W))
    (hPop : Γ.Has "kissat_pop_watch" (popWatchSpecWith newClauseArrs F W))
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {hp cref : BitVec 64} {sz glue : BitVec 32} {red : Bool}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hac_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwl_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hmv_ge2 : 2 ≤ h.max_vars.toNat)
    (hsz_ge3 : 3 ≤ sz.toNat)
    (hsz_le_mv : sz.toNat ≤ h.max_vars.toNat)
    (hcref_bd : cref.toNat + 3 + sz.toNat ≤ h.arena_cap.toNat)
    (hlen : ArrLensOk h newClauseArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hW : W h)
    (hW_push : ∀ h1 wlen' wu', W h1 → wlen'.toNat ≤ h1.wcap.toNat → W (pushWatchHdr h1 wlen' wu'))
    (ha_lt : (vs.tmp_lits[0]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hb_lt : (vs.tmp_lits[1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hne_ab : vs.tmp_lits[0]?.getD 0#32 ≠ vs.tmp_lits[1]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m)
    (hRet_fail1 : ∀ (ar' : List (BitVec 32))
      (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32)) (m' : Mem 64),
      ar'.length = h.arena_cap.toNat →
      (∀ k < cref.toNat + 3, ar'[k]? = vs.arena[k]?) →
      (∀ k < sz.toNat, ar'[cref.toNat + 3 + k]? = vs.tmp_lits[k]?) →
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        ((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 false wlen1 wvec1 wstk1 wsort1 →
      (Eq (((pushWatchHdr h wlen1 wu1).set_arena_len cref).At hp) ⋆
        ArrSet ((pushWatchHdr h wlen1 wu1).set_arena_len cref) newClauseArrs
          { vs with arena := ar', watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 } ⋆
        F hp ((pushWatchHdr h wlen1 wu1).set_arena_len cref) ⋆ R) m' →
      Q (0xFFFFFFFF#64, ()) m')
    (hRet_fail2 : ∀ (ar' : List (BitVec 32))
      (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
      (wlen2 wu2 wu3 : BitVec 64) (wvec2 wstk2 wsort2 wvec3 wstk3 : List (BitVec 32))
      (m' : Mem 64),
      ar'.length = h.arena_cap.toNat →
      (∀ k < cref.toNat + 3, ar'[k]? = vs.arena[k]?) →
      (∀ k < sz.toNat, ar'[cref.toNat + 3 + k]? = vs.tmp_lits[k]?) →
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        ((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 true wlen1 wvec1 wstk1 wsort1 →
      PushWatchPost (pushWatchHdr h wlen1 wu1) wvec1 wstk1 (vs.tmp_lits[1]?.getD 0#32)
        ((vs.tmp_lits[0]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 false wlen2 wvec2 wstk2 wsort2 →
      PopWatchPost (pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2)
        wvec2 wstk2 (vs.tmp_lits[0]?.getD 0#32) 2#32 wvec3 wstk3 →
      (Eq ((((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3).set_arena_len
          cref).At hp) ⋆
        ArrSet (((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3).set_arena_len
          cref) newClauseArrs
          { vs with arena := ar', watch_vec := wvec3, watch_stk := wstk3, wsort := wsort2 } ⋆
        F hp (((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3).set_arena_len
          cref) ⋆ R) m' →
      Q (0xFFFFFFFF#64, ()) m')
    (hRet_ok : ∀ (ar' : List (BitVec 32))
      (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
      (wlen2 wu2 : BitVec 64) (wvec2 wstk2 wsort2 flags' glue_used' : List (BitVec 32))
      (m' : Mem 64),
      let h' := largeRetHdr (pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2) cref red
      flags'.length = h.max_vars.toNat → glue_used'.length = 64 →
      (red = true → flags' = vs.flags ∧ glue_used' = vs.glue_used) →
      (∀ v < h.cur_vars.toNat,
        (flags'[v]?.getD 0#32 &&& 1#32) = (vs.flags[v]?.getD 0#32 &&& 1#32)) →
      glue_used'[23]? = vs.glue_used[23]? →
      ar'.length = h.arena_cap.toNat →
      (∀ k < cref.toNat + 3, ar'[k]? = vs.arena[k]?) →
      (∀ k < sz.toNat, ar'[cref.toNat + 3 + k]? = vs.tmp_lits[k]?) →
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        ((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 true wlen1 wvec1 wstk1 wsort1 →
      PushWatchPost (pushWatchHdr h wlen1 wu1) wvec1 wstk1 (vs.tmp_lits[1]?.getD 0#32)
        ((vs.tmp_lits[0]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 true wlen2 wvec2 wstk2 wsort2 →
      (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs
          { vs with
              arena := ar', watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2,
              flags := flags', glue_used := glue_used' } ⋆
        F hp h' ⋆ R) m' →
      Q (cref, ()) m') :
    wp Γ Q X (newClauseCopyExpr hp sz glue red h.tmp_lits cref h.arena) m := by
  have _ := hsz_ge3
  have htl_len : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have har_len0 : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hcref_lt : cref.toNat < 2 ^ 31 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 3)
      (Nat.le_trans (Nat.le_add_right _ _) hcref_bd)) hac_lt) (by decide)
  let Inv : Nat → Tup Val [i32] → Mem 64 → Prop := fun n xs m' =>
    ∃ ar' : List (BitVec 32),
      xs.1.toNat ≤ sz.toNat ∧ n = sz.toNat - xs.1.toNat ∧ ar'.length = h.arena_cap.toNat ∧
      (∀ k < cref.toNat + 3, ar'[k]? = vs.arena[k]?) ∧
      (∀ k < xs.1.toNat, ar'[cref.toNat + 3 + k]? = vs.tmp_lits[k]?) ∧
      (Eq (h.At hp) ⋆ ArrSet h newClauseArrs { vs with arena := ar' } ⋆ F hp h ⋆ R) m'
  rw [newClauseCopyExpr_eq_sub]; unfold newClauseCopySub
  refine wp_loop_group Inv ?_
    (fun _ hJ => head_wp_jump rfl rfl (hJ sz.toNat (0#32, ()) m
      ⟨vs.arena, Nat.zero_le _, (Nat.sub_zero _).symm, har_len0, fun _ _ => rfl,
        fun _ hk => False.elim (Nat.not_lt_zero _ hk), hm⟩))
  rintro J n ⟨i, ⟨⟩⟩ m1 hJ ⟨ar', hi_le, hn_eq, har_len, hpre, hcpy, hm1⟩
  rw [Blocks.get_here]; dsimp only at hi_le hn_eq hcpy
  refine head_wp_cmp_ult (va := i) (vb := sz) rfl rfl <| head_wp_jnz rfl (fun hlt => ?_)
    (fun hge => ?_)
  · have hi_lt : i.toNat < sz.toNat := of_decide_eq_true hlt
    have hi1 : (i + 1#32).toNat = i.toNat + 1 := nc_add1_32 rfl hi_lt hsz_le_mv hmv_lt
    have htl_bd : i.toNat < vs.tmp_lits.length :=
      htl_len.symm ▸ Nat.lt_of_lt_of_le hi_lt hsz_le_mv
    have har_bd : cref.toNat + 3 + i.toNat < ar'.length :=
      har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) hcref_bd
    have hm1c := nc_carve_copy hm1
    refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      nc_ld32_zext htl_bd (sep6_3 hm1c) <|
      wp_store_array (t := i32) (by decide) (nc_addr_c3i h.arena cref i) har_bd (sep6_2 hm1c)
        fun m_nxt hm_nxt => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      hJ (sz.toNat - (i + 1#32).toNat) (i + 1#32, ()) m_nxt
        (by rw [hn_eq, hi1]; exact nc_sub_succ_lt hi_lt)
        ⟨ar'.set (cref.toNat + 3 + i.toNat) (vs.tmp_lits[i.toNat]'htl_bd), hi1.symm ▸ hi_lt, rfl,
          (List.length_set ..).trans har_len,
          fun k hk => by
            rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)))]
            exact hpre k hk,
          fun k hk => by
            rw [hi1] at hk
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk_lt | rfl
            · rw [List.getElem?_set_ne (fun e => Nat.ne_of_gt hk_lt (Nat.add_left_cancel e))]
              exact hcpy k hk_lt
            · rw [List.getElem?_set_self har_bd, List.getElem?_eq_getElem htl_bd],
          ?_⟩
    have hmu := sep6_2u hm_nxt
    rw [nc_rem_copy_eq h vs ar', ← nc_rem_copy_eq h vs _] at hmu
    exact nc_pack_copy (vs := { vs with arena := _ }) hmu
  · have hi_eq : i.toNat = sz.toNat := nc_eq_of_le_nlt hi_le (of_decide_eq_false hge)
    have hcpy_all : ∀ k < sz.toNat, ar'[cref.toNat + 3 + k]? = vs.tmp_lits[k]? := hi_eq ▸ hcpy
    exact newClausePush_wp Γ F hF W hPush hPop hMark (hp := hp) (cref := cref) (sz := sz)
      (red := red) (h := h) (vs := { vs with arena := ar' }) (R := R) (m := m1) (Q := Q) (X := X)
      hmv_lt hwc_lt hcv_le hwl_le hmv_ge2 hsz_le_mv hcref_lt
      (newClauseArrs_lens_arena hlen rfl rfl rfl har_len) hlay hW hW_push ha_lt hb_lt hne_ab hm1
      (fun wlen1 wu1 wvec1 wstk1 wsort1 m' hpost1 hm' =>
        hRet_fail1 ar' wlen1 wu1 wvec1 wstk1 wsort1 m' har_len hpre hcpy_all hpost1 hm')
      (fun wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wu3 wvec2 wstk2 wsort2 wvec3 wstk3
        m' hpost1 hpost2 hpop hm' =>
        hRet_fail2 ar' wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wu3 wvec2 wstk2 wsort2
          wvec3 wstk3 m' har_len hpre hcpy_all hpost1 hpost2 hpop hm')
      (fun wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wvec2 wstk2 wsort2 flags' glue_used'
        m' hfl_l hgu_l hred hact hgu23 hpost1 hpost2 hm' =>
        hRet_ok ar' wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wvec2 wstk2 wsort2
          flags' glue_used' m' hfl_l hgu_l hred hact hgu23 har_len hpre hcpy_all hpost1 hpost2 hm')

/-- Binary (`sz = 2#32`) branch soundness proof for `kissat_new_clause_wp_framed`. -/
public theorem newClauseBinCase
    (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2)
    (W : FullHdr → Prop := fun _ => True)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith newClauseArrs F W))
    (hPop : Γ.Has "kissat_pop_watch" (popWatchSpecWith newClauseArrs F W))
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {F_cur : List (List Nat)} {hp : BitVec 64} {sz glue : BitVec 32} {red : Bool}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hok : NewClauseOk F_cur h vs)
    (htmp : NewClauseTmpOk F_cur h vs sz)
    (hW : W h)
    (hW_push : ∀ h1 wlen' wu', W h1 → wlen'.toNat ≤ h1.wcap.toNat → W (pushWatchHdr h1 wlen' wu'))
    (hsz2 : sz = 2#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m)
    (hRet_bin : sz.toNat = 2 →
      ∀ (r wlen' wu' nb' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        NewClauseBinPost F_cur h (newClauseBinHdr h wlen' wu' nb') vs vs' r →
        (Eq ((newClauseBinHdr h wlen' wu' nb').At hp) ⋆
          ArrSet (newClauseBinHdr h wlen' wu' nb') newClauseArrs vs' ⋆
          F hp (newClauseBinHdr h wlen' wu' nb') ⋆ R) m' →
        Q (r, ()) m') :
    wp Γ Q X (newClauseBinExpr false hp sz glue red h.tmp_lits) m := by
  have htl_len : vs.tmp_lits.length = h.max_vars.toNat := hok.arr_lens .tmp_lits (by decide)
  have hsz_nat : sz.toNat = 2 := by rw [hsz2]; decide
  have hmv_ge2 : 2 ≤ h.max_vars.toNat := hsz_nat ▸ htmp.len_le
  have h2_tl : 2 ≤ vs.tmp_lits.length := htl_len.symm ▸ hmv_ge2
  obtain ⟨hlts, hnd, hent⟩ := htmp.on_ge2 (Nat.le_of_eq hsz_nat.symm)
  have ha_mem : vs.tmp_lits[0]?.getD 0#32 ∈ List.take sz.toNat vs.tmp_lits := by
    rw [hsz_nat, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) h2_tl)]
    exact List.mem_take_iff_getElem.mpr
      ⟨0, Nat.lt_min.mpr ⟨by decide, Nat.lt_of_lt_of_le (by decide) h2_tl⟩, rfl⟩
  have hb_mem : vs.tmp_lits[1]?.getD 0#32 ∈ List.take sz.toNat vs.tmp_lits := by
    rw [hsz_nat, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) h2_tl)]
    exact List.mem_take_iff_getElem.mpr
      ⟨1, Nat.lt_min.mpr ⟨by decide, Nat.lt_of_lt_of_le (by decide) h2_tl⟩, rfl⟩
  have ha_lt : (vs.tmp_lits[0]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
    hlts _ (List.mem_map_of_mem ha_mem)
  have hb_lt : (vs.tmp_lits[1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
    hlts _ (List.mem_map_of_mem hb_mem)
  have hne_ab : vs.tmp_lits[0]?.getD 0#32 ≠ vs.tmp_lits[1]?.getD 0#32 := by
    rcases htl_eq : vs.tmp_lits with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · rw [htl_eq] at h2_tl; exact absurd h2_tl (by decide)
    · rw [htl_eq] at h2_tl; exact absurd h2_tl (show ¬ 2 ≤ 1 from by decide)
    · simp only [htl_eq, hsz_nat, List.take_succ_cons, List.take_zero, List.map_cons,
        List.map_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true] at hnd
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      intro heq; exact hnd.1 (heq ▸ rfl)
  have hne_ab_nat : (vs.tmp_lits[0]?.getD 0#32).toNat ≠ (vs.tmp_lits[1]?.getD 0#32).toNat :=
    fun heq => hne_ab (BitVec.toNat_inj.mp heq)
  have hent_ab : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vs.tmp_lits[0]?.getD 0#32).toNat, (vs.tmp_lits[1]?.getD 0#32).toNat]) := by
    rcases htl_eq : vs.tmp_lits with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · rw [htl_eq] at h2_tl; exact absurd h2_tl (by decide)
    · rw [htl_eq] at h2_tl; exact absurd h2_tl (show ¬ 2 ≤ 1 from by decide)
    · simpa only [htl_eq, hsz_nat, List.take_succ_cons, List.take_zero, List.map_cons,
        List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] using hent
  have hent_ba : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vs.tmp_lits[1]?.getD 0#32).toNat, (vs.tmp_lits[0]?.getD 0#32).toNat]) :=
    Std.Internal.Sat.CNF.entails_clause_def.mpr fun τ hτ =>
      (sat_cnfClause_congr fun x => by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; exact or_comm).mp
        (Std.Internal.Sat.CNF.entails_clause_def.mp hent_ab τ hτ)
  refine newClauseBin_wp Γ F hF W hPush hPop hMark (hp := hp) (sz := sz) (glue := glue)
    (red := red) (Q := Q) (X := X) hok.max_vars_lt hok.wcap_lt hok.cur_vars_le hok.wlen_le
    hmv_ge2 hok.arr_lens hok.watches.1 hW hW_push ha_lt hb_lt hne_ab hm ?_ ?_ ?_
  · intro wlen1 wu1 wvec1 wstk1 wsort1 m' hpost1 hm'
    let vs1 : ArrVals := { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 }
    have hok1 : NewClauseOk F_cur (newClauseBinHdr h wlen1 wu1 h.num_binary) vs1 :=
      ⟨hok.max_vars_lt, hok.arena_cap_lt, hok.wcap_lt, hok.cur_vars_le, hok.arena_len_le,
        hpost1.1, hok.dense_zero,
        newClauseArrs_lens_push hok.arr_lens rfl rfl rfl hpost1.2.1 hpost1.2.2.1 hpost1.2.2.2.1,
        hok.arena, watchesInv_of_push_fail (h := h) rfl hok.watches hpost1⟩
    have hwext1 : WatchBinExtendOk F_cur h vs vs1 := fun l hl => by
      have hps := pushFail_slices hpost1 l hl
      exact ⟨Nat.le_of_eq hps.1.symm, hps.2, fun k hk1 hk2 =>
        False.elim (Nat.not_lt.mpr hk1 (hps.1 ▸ hk2))⟩
    exact hRet_bin hsz_nat 0xFFFFFFFF#64 wlen1 wu1 h.num_binary vs1 m'
      ⟨Or.inl rfl, hok1, fun _ ha => nc_out_push ha, rfl, rfl, hwext1, rfl⟩
      (newClauseBinHdr_push1 h wlen1 wu1 ▸ hm')
  · intro wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wu3 wvec2 wstk2 wsort2 wvec3 wstk3
      m' hpost1 hpost2 hpop hm'
    let vs3 : ArrVals := { vs with watch_vec := wvec3, watch_stk := wstk3, wsort := wsort2 }
    have hlen3 := newClauseArrs_lens_pop
      (newClauseArrs_lens_push hok.arr_lens rfl rfl rfl hpost2.2.1 hpost2.2.2.1 hpost2.2.2.2.1)
      rfl rfl rfl hpop.1 hpop.2.1
    have hwat3 := watchesInv_of_push_fail_pop (h := h) (h1 := pushWatchHdr h wlen1 wu1)
      (h2 := pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2) rfl rfl rfl rfl ha_lt hb_lt
      hne_ab_nat (fun _ hr => hr) hok.watches hpost1 hpost2 hpop
    have hok3 : NewClauseOk F_cur (newClauseBinHdr h wlen2 wu3 h.num_binary) vs3 :=
      ⟨hok.max_vars_lt, hok.arena_cap_lt, hok.wcap_lt, hok.cur_vars_le, hok.arena_len_le,
        hpost2.1, hok.dense_zero, hlen3, hok.arena, hwat3⟩
    have hwext3 : WatchBinExtendOk F_cur h vs vs3 := fun l hl => by
      have hps := pushFailPop_slices (h := h) (h1 := pushWatchHdr h wlen1 wu1)
        (h2 := pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2)
        rfl rfl rfl ha_lt hb_lt hne_ab_nat hpost1 hpost2 hpop l hl
      exact ⟨Nat.le_of_eq hps.1.symm, hps.2, fun k hk1 hk2 =>
        False.elim (Nat.not_lt.mpr hk1 (hps.1 ▸ hk2))⟩
    exact hRet_bin hsz_nat 0xFFFFFFFF#64 wlen2 wu3 h.num_binary vs3 m'
      ⟨Or.inl rfl, hok3, fun _ ha => nc_out_push ha, rfl, rfl, hwext3, rfl⟩
      (newClauseBinHdr_pop h wlen1 wu1 wlen2 wu2 wu3 ▸ hm')
  · intro wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wvec2 wstk2 wsort2 flags' glue_used' m'
      hfl' hgu' hgu23 hpost1 hpost2 hm'
    let vs2 : ArrVals :=
      { vs with
          flags := flags', glue_used := glue_used',
          watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2 }
    have hcv_2d : h.cur_vars.toNat < 2 * dimacsBound :=
      Nat.lt_of_le_of_lt hok.cur_vars_le hok.max_vars_lt
    have hwb := bv32_tag_bin_props (l := vs.tmp_lits[1]?.getD 0#32)
      (nc_lt_2p31m1_of_2d hb_lt hcv_2d)
    have hwa := bv32_tag_bin_props (l := vs.tmp_lits[0]?.getD 0#32)
      (nc_lt_2p31m1_of_2d ha_lt hcv_2d)
    have hwat1 := watchesInv_of_push_bin_ok rfl hok.watches hpost1 hwb.2.1 hwb.1
      (hwb.2.2.symm ▸ hb_lt) (hwb.2.2.symm ▸ hent_ab)
    have hwat2 := watchesInv_of_push_bin_ok rfl hwat1 hpost2 hwa.2.1 hwa.1
      (hwa.2.2.symm ▸ ha_lt) (hwa.2.2.symm ▸ hent_ba)
    have hlen2' := newClauseArrs_lens_push
      (newClauseArrs_lens_flags_gu hok.arr_lens rfl rfl rfl hfl' hgu') rfl rfl rfl
      hpost2.2.1 hpost2.2.2.1 hpost2.2.2.2.1
    have hok2 : NewClauseOk F_cur (newClauseBinHdr h wlen2 wu2 (h.num_binary + 1#64)) vs2 :=
      ⟨hok.max_vars_lt, hok.arena_cap_lt, hok.wcap_lt, hok.cur_vars_le, hok.arena_len_le,
        hpost2.1, hok.dense_zero, hlen2', hok.arena, hwat2⟩
    have hwext2 : WatchBinExtendOk F_cur h vs vs2 := fun l hl => by
      have hp1_ok := hpost1.2.2.2.2.2.2.1 rfl
      have hp2_ok := hpost2.2.2.2.2.2.2.1 rfl
      have h1_cnt : (1#32 : BitVec 32).toNat = 1 := rfl
      by_cases hla : l = (vs.tmp_lits[0]?.getD 0#32).toNat
      · have hp2_a := hpost2.2.2.2.2.2.1 (vs.tmp_lits[0]?.getD 0#32).toNat ha_lt hne_ab_nat
        subst hla
        have hsz : watchSize wvec2 (vs.tmp_lits[0]?.getD 0#32).toNat =
            watchSize vs.watch_vec (vs.tmp_lits[0]?.getD 0#32).toNat + 1 := by
          rw [hp2_a.1, hp1_ok.2.2.1, h1_cnt]
        refine ⟨hsz.symm ▸ Nat.le_succ _, fun k hk => ?_, fun k hk1 hk2 => ?_⟩
        · rw [hp2_a.2 k (hp1_ok.2.2.1.symm ▸ h1_cnt.symm ▸ Nat.lt_succ_of_lt hk),
            hp1_ok.2.2.2.1 k hk]
        · have hke : k = watchSize vs.watch_vec (vs.tmp_lits[0]?.getD 0#32).toNat := by
            dsimp only [vs2] at hk2; rw [hsz] at hk2
            exact Nat.le_antisymm (Nat.le_of_lt_succ hk2) hk1
          subst hke
          refine ⟨_, ?_, hwb.2.1, hwb.1, hwb.2.2.symm ▸ hb_lt, hwb.2.2.symm ▸ hent_ab⟩
          rw [hp2_a.2 _ (hp1_ok.2.2.1.symm ▸ h1_cnt.symm ▸ Nat.lt_succ_self _), hp1_ok.2.2.2.2.1]
      · by_cases hlb : l = (vs.tmp_lits[1]?.getD 0#32).toNat
        · have hp1_b := hpost1.2.2.2.2.2.1 (vs.tmp_lits[1]?.getD 0#32).toNat hb_lt hne_ab_nat.symm
          subst hlb
          have hsz : watchSize wvec2 (vs.tmp_lits[1]?.getD 0#32).toNat =
              watchSize vs.watch_vec (vs.tmp_lits[1]?.getD 0#32).toNat + 1 := by
            rw [hp2_ok.2.2.1, h1_cnt, hp1_b.1]
          refine ⟨hsz.symm ▸ Nat.le_succ _, fun k hk => ?_, fun k hk1 hk2 => ?_⟩
          · rw [hp2_ok.2.2.2.1 k (hp1_b.1.symm ▸ hk), hp1_b.2 k hk]
          · have hke : k = watchSize vs.watch_vec (vs.tmp_lits[1]?.getD 0#32).toNat := by
              dsimp only [vs2] at hk2; rw [hsz] at hk2
              exact Nat.le_antisymm (Nat.le_of_lt_succ hk2) hk1
            subst hke
            refine ⟨_, ?_, hwa.2.1, hwa.1, hwa.2.2.symm ▸ ha_lt, hwa.2.2.symm ▸ hent_ba⟩
            rw [← hp1_b.1]; exact hp2_ok.2.2.2.2.1
        · have hp1_o := hpost1.2.2.2.2.2.1 l hl hla
          have hp2_o := hpost2.2.2.2.2.2.1 l hl hlb
          refine ⟨by rw [hp2_o.1, hp1_o.1]; exact Nat.le_refl _,
            fun k hk => ?_, fun k hk1 hk2 => ?_⟩
          · rw [hp2_o.2 k (hp1_o.1.symm ▸ hk), hp1_o.2 k hk]
          · exact False.elim (Nat.not_lt.mpr hk1 (hp1_o.1 ▸ hp2_o.1 ▸ hk2))
    exact hRet_bin hsz_nat 0xFFFFFFFE#64 wlen2 wu2 (h.num_binary + 1#64) vs2 m'
      ⟨Or.inr rfl, hok2, fun _ ha => nc_out_push_fg ha, rfl, rfl, hwext2, hgu23⟩
      (newClauseBinHdr_ok h wlen1 wu1 wlen2 wu2 (h.num_binary + 1#64) ▸ hm')

end LeanQbe.T.Examples.Kissat.Proofs.Clause
