/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Deduce
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.AnalyzeReasonHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# FrameCalc WP Proof of `kissat_analyze_reason` (`Proofs.Deduce.kissat_analyze_reason`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Deduce
open LeanQbe.T.Examples.Kissat.Src.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat`, `BitVec`, Separation & `O(1)` `FC.Head` Micro-Kit -/

private theorem rsn_lt_add3 {r n : Nat} (h : r + 3 ≤ n) : r < n :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) h
private theorem rsn_add2_lt_add3 {r n : Nat} (h : r + 3 ≤ n) : r + 2 < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) r) h
private theorem rsn_add3_k_lt {a k s n : Nat} (hk : k < s) (h : a + 3 + s ≤ n) : a + 3 + k < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (a + 3)) h
private theorem rsn_sub_succ_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem rsn_lt32_dimacs {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 32 :=
  Nat.lt_trans h (by decide)
private theorem rsn_lt64_dimacs {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
private theorem rsn_bv_ofNat_add1 {w : Nat} (n : Nat) :
    BitVec.ofNat w n + 1#w = BitVec.ofNat w (n + 1) := (BitVec.ofNat_add n 1).symm
private theorem rsn_bv64_ofNat_toNat_self (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (bv64_ofNat_toNat x.isLt)
private theorem rsn_zext64_eq_ofNat (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, bv32_setWidth64_toNat,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))])
private theorem rsn_trunc32_zext64 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, bv32_setWidth64_toNat, Nat.mod_eq_of_lt x.isLt])
private theorem rsn_lshr1_eq_ofNat (x : BitVec 32) :
    x >>> (1 : Nat) = BitVec.ofNat 32 (x.toNat / 2) :=
  BitVec.eq_of_toNat_eq (by
    rw [bv32_shr1_toNat, bv32_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)])
private theorem rsn_zext32_u8_eq_zero_iff (b : BitVec 8) : b.setWidth 32 = 0#32 ↔ b = 0#8 :=
  ⟨fun h => BitVec.eq_of_toNat_eq (by
      have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))] at ht
      exact ht),
    fun h => by rw [h]; rfl⟩
private theorem rsn_addr_mul4 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  hn ▸ congrArg (base + ·) (Common.bv64_mul4_eq idx).symm
private theorem rsn_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  rsn_addr_mul4 base (idx.setWidth 64) (bv32_setWidth64_toNat idx)
private theorem rsn_addr_u32_add (base : BitVec 64) (idx : BitVec 32) (k : Nat) :
    base + (idx.setWidth 64 + BitVec.ofNat 64 k) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (idx.toNat + k)) := by
  congr 1
  change (idx.setWidth 64 + BitVec.ofNat 64 k) * 4#64 = BitVec.ofNat 64 (4 * (idx.toNat + k))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, rsn_zext64_eq_ofNat, BitVec.mul_comm]
private theorem rsn_addr_cr3_k (base : BitVec 64) (rsn k : BitVec 32) :
    base + (rsn.setWidth 64 + 3#64 + k.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (rsn.toNat + 3 + k.toNat)) := by
  congr 1
  change (rsn.setWidth 64 + 3#64 + k.setWidth 64) * 4#64 =
    BitVec.ofNat 64 (4 * (rsn.toNat + 3 + k.toNat))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_add,
    rsn_zext64_eq_ofNat rsn, rsn_zext64_eq_ofNat k, BitVec.mul_comm]
private theorem rsn_addr_u8_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) := by
  congr 1; change idx.setWidth 64 = BitVec.ofNat 64 (1 * idx.toNat)
  rw [Nat.one_mul, rsn_zext64_eq_ofNat]
private theorem sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64} (h : ((A ⋆ B) ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := by rw [← sep_assoc]; exact h
private theorem sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    ((A ⋆ B) ⋆ C) m := by rw [sep_assoc]; exact h
private theorem sep_left_comm (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by rw [← sep_assoc, sep_comm A B, sep_assoc]
private theorem sep_rot2 {A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ R)) m) :
    (B ⋆ (A ⋆ R)) m := sep_left_comm A B ▸ h
private theorem sep_rot3 {A B C R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ R))) m) :
    (C ⋆ (A ⋆ (B ⋆ R))) m := sep_rot2 (sep_mono_r (fun _ => sep_rot2) h)
private theorem sep_unrot3 {A B C R : Mem 64 → Prop} {m : Mem 64} (h : (C ⋆ (A ⋆ (B ⋆ R))) m) :
    (A ⋆ (B ⋆ (C ⋆ R))) m := sep_mono_r (fun _ => sep_rot2) (sep_rot2 h)
private theorem sep_rot4 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot3) h)
private theorem sep_unrot4 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m :=
  sep_mono_r (fun _ => sep_unrot3) (sep_rot2 h)
private theorem sep_rot5 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m) : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot4) h)
private theorem sep_unrot5 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m :=
  sep_mono_r (fun _ => sep_unrot4) (sep_rot2 h)
private theorem sep_rot6 {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ R)))))) m) :
    (F ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R)))))) m := sep_rot2 (sep_mono_r (fun _ => sep_rot5) h)
private noncomputable def rsnStore5RetAst {V : Ty → Type} {L : List Ty → Type}
    (hp ant res mcl tc tl : V i64) (ok : Bool) : Expr V L [.bool] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm 1136, ())) fun p1 => .store (.var ant) (.var p1.fst) (
  .let_ (Op.mk (.add i64) (.var hp, .imm 1144, ())) fun p2 => .store (.var res) (.var p2.fst) (
  .let_ (Op.mk (.add i64) (.var hp, .imm 272, ())) fun p3 => .store (.var mcl) (.var p3.fst) (
  .let_ (Op.mk (.add i64) (.var hp, .imm 184, ())) fun p4 => .store (.var tc) (.var p4.fst) (
  .let_ (Op.mk (.add i64) (.var hp, .imm 192, ())) fun p5 =>
    .store (.var tl) (.var p5.fst) (.ret (.imm ok, ()))))))

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
private theorem rsn_ld_hdr {h : FullHdr} {hp val : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add (va := hp) (vb := BitVec.ofNat 64 off) rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)
private theorem rsn_st_hdr {h h' : FullHdr} {hp v0 : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v : Arg Val i64} {k : Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.fst) k) m := by
  refine head_wp_add (va := hp) (vb := BitVec.ofNat 64 off) rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'
private theorem rsn_store5_ret {Q : Post [.bool]} {h : FullHdr} {hp ant res mcl tc tl : BitVec 64}
    {ok : Bool} {R : Mem 64 → Prop} (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq ((anaLitHdr h mcl tc tl ant res).At hp) ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (rsnStore5RetAst hp ant res mcl tc tl ok) m :=
  rsn_st_hdr (by decide) (FullHdr.slice_ant_sz h) (FullHdr.set_ant_sz_toBytes h ant) hm fun _ h1 =>
  rsn_st_hdr (by decide) (FullHdr.slice_res_sz _) (FullHdr.set_res_sz_toBytes _ res) h1 fun _ h2 =>
  rsn_st_hdr (by decide) (FullHdr.slice_min_clr_len _) (FullHdr.set_min_clr_len_toBytes _ mcl) h2
    fun _ h3 =>
  rsn_st_hdr (by decide) (FullHdr.slice_tmp_cnt _) (FullHdr.set_tmp_cnt_toBytes _ tc) h3 fun _ h4 =>
  rsn_st_hdr (by decide) (FullHdr.slice_tmp_len _) (FullHdr.set_tmp_len_toBytes _ tl) h4
    fun m' h5 => head_wp_ret rfl (hk m' (anaLitHdr_eq_stores h mcl tc tl ant res ▸ h5))
private theorem rsn_ld_ar64 {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {k : BitVec 32 → Expr Val Cont rs} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p => .load i32 (.var p.fst) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx * 4#64) rfl rfl <|
    wp_load_array (t := i32) (by decide) (rsn_addr_mul4 base idx hn) hlt hm hk
private theorem rsn_st_ar64 {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {v : Arg Val i32} {val : BitVec 32} {k : Expr Val Cont rs} (hn : idx.toNat = n)
    (hv : v.val = val) (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p =>
      .store (t := i32) v (.var p.fst) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx * 4#64) rfl rfl <|
    wp_store_array (t := i32) (by decide) (rsn_addr_mul4 base idx hn) hlt hm
      (fun m' hm' => hk m' (hv ▸ hm'))
private theorem rsn_ld_ar_u32 {R : Mem 64 → Prop} {base : BitVec 64} {xs : List (BitVec 32)}
    {idx : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (hlt : idx.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.fst, .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.fst, ())) fun p2 =>
      .load i32 (.var p2.fst) k) m :=
  head_wp_zext (va := idx) rfl (by decide) <|
    head_wp_mul (va := idx.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx.setWidth 64 * 4#64) rfl rfl <|
    wp_load_array (t := i32) (by decide) (rsn_addr_u32 base idx) hlt hm hk
private theorem rsn_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl (fun h => hT (beq_iff_eq.mp h))
    (fun h => hF (beq_eq_false_iff_ne.mp h))
private theorem rsn_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl (fun h => hT (bne_iff_ne.mp h))
    (fun h => hF (bne_eq_false_iff_eq.mp h))
private theorem rsn_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl (fun h => hT (of_decide_eq_true h))
    (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem rsn_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl (fun h => hT (of_decide_eq_true h))
    (fun h => hF (Nat.lt_of_not_le (of_decide_eq_false h)))
private theorem rsn_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl (fun h => hT (of_decide_eq_true h))
    (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem rsn_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl (fun h => hT (of_decide_eq_true h))
    (fun h => hF (Nat.lt_of_not_le (of_decide_eq_false h)))

end HeadKit

/-! ## 1. Right-Associated Memory Layouts & Opaque Invariants -/

private def RsnPost (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop)
    (rsn skip_var : BitVec 32) (Q : Post [.bool]) : Prop :=
  RsnPostQ F0 F_cur cut hp h ext vs R rsn skip_var Q
private def RsnMemR (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (ar lvl ftrl mclr : List (BitVec 32)) (mrk : List (BitVec 8))
    (tmp ws1 : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array64 (hp - 2304#64) ext ⋆
    (array (t := i32) h.arena ar ⋆ (array (t := i32) h.level lvl ⋆
      (array (t := i32) h.frame_trail ftrl ⋆ (array (t := i32) h.min_clr mclr ⋆
        (array (t := i8) h.mark mrk ⋆ (array (t := i32) h.tmp_lits tmp ⋆
          (array (t := i32) h.work_stk1 ws1 ⋆ R))))))))
private def RsnGlueTail (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array64 (hp - 2304#64) ext ⋆ (array (t := i8) h.mark vs.mark ⋆
    (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R))))
private def RsnGlueMem (h : FullHdr) (ar lvl ftrl mclr : List (BitVec 32))
    (T : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.arena ar ⋆ (array (t := i32) h.level lvl ⋆
    (array (t := i32) h.frame_trail ftrl ⋆ (array (t := i32) h.min_clr mclr ⋆ T)))
private def RsnLitTail (hp : BitVec 64) (h : FullHdr) (ext1 : List (BitVec 64))
    (vs : ArrVals) (mclr1 : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array64 (hp - 2304#64) ext1 ⋆
    (array (t := i32) h.frame_trail vs.frame_trail ⋆ (array (t := i32) h.min_clr mclr1 ⋆ R)))
private def RsnLitMem (h : FullHdr) (ar1 lvl : List (BitVec 32)) (mrk : List (BitVec 8))
    (tmp ws1 : List (BitVec 32)) (T : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.arena ar1 ⋆ (array (t := i32) h.level lvl ⋆
    (array (t := i8) h.mark mrk ⋆ (array (t := i32) h.tmp_lits tmp ⋆
      (array (t := i32) h.work_stk1 ws1 ⋆ T))))
private def RsnLitRetMem (hp : BitVec 64) (h h' : FullHdr) (ext1 : List (BitVec 64))
    (vs : ArrVals) (ar1 mclr1 tmpF ws1F : List (BitVec 32)) (mrkF : List (BitVec 8))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h'.At hp) ⋆ (array (t := i32) h.arena ar1 ⋆ (array (t := i32) h.level vs.level ⋆
    (array (t := i8) h.mark mrkF ⋆ (array (t := i32) h.tmp_lits tmpF ⋆
      (array (t := i32) h.work_stk1 ws1F ⋆ (array64 (hp - 2304#64) ext1 ⋆
        (array (t := i32) h.frame_trail vs.frame_trail ⋆
          (array (t := i32) h.min_clr mclr1 ⋆ R))))))))
private def RsnArenaPres (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat)
    (h : FullHdr) (vs : ArrVals) (ar1 mclr1 : List (BitVec 32)) : Prop :=
  ar1.length = h.arena_cap.toNat ∧ mclr1.length = h.max_vars.toNat ∧
  DeduceCutCoreInvW F0 F_cur cut h { vs with arena := ar1, min_clr := mclr1 } ∧
  arenaClauseRefs h ar1 = arenaClauseRefs h vs.arena ∧
  (∀ r ∈ arenaClauseRefs h vs.arena,
    arenaClauseSize ar1 r = arenaClauseSize vs.arena r ∧
    arenaClauseGarb ar1 r = arenaClauseGarb vs.arena r ∧
    arenaClauseLits ar1 r = arenaClauseLits vs.arena r)
private def RsnRedInv (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop)
    (ext1 : List (BitVec 64)) (ar1 mclr1 : List (BitVec 32)) (m1 : Mem 64) : Prop :=
  M6Geom hp ext1 ∧ M6ExtW2aRel ext ext1 ∧ RsnArenaPres F0 F_cur cut h vs ar1 mclr1 ∧
  RsnMemR hp h ext1 ar1 vs.level vs.frame_trail mclr1 vs.mark vs.tmp_lits vs.work_stk1 R m1
private def RsnGlueInv (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (rsn : BitVec 32) (R : Mem 64 → Prop)
    (ar_g mclr_g : List (BitVec 32)) (hdr_g : BitVec 32) (glue_g : BitVec 64)
    (m_g : Mem 64) : Prop :=
  hdr_g = arenaHdr ar_g rsn.toNat ∧ glue_g.toNat < 2 ^ 19 ∧
  RsnArenaPres F0 F_cur cut h vs ar_g mclr_g ∧
  RsnMemR hp h ext ar_g vs.level vs.frame_trail mclr_g vs.mark vs.tmp_lits vs.work_stk1 R m_g
private def RsnProbeInv (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    (ar_g mclr_g : List (BitVec 32)) (R : Mem 64 → Prop)
    (ext1 : List (BitVec 64)) (m_p : Mem 64) : Prop :=
  M6Geom hp ext1 ∧ M6ExtW2aRel ext ext1 ∧
  RsnMemR hp h ext1 ar_g vs.level vs.frame_trail mclr_g vs.mark vs.tmp_lits vs.work_stk1 R m_p
private def RsnGlueLpInv (h : FullHdr) (vs : ArrVals) (hp : BitVec 64) (ext : List (BitVec 64))
    (R : Mem 64 → Prop) (glue0 : BitVec 64) (szNat : Nat) (checkStrict : Bool)
    (ng : BitVec 64) (k : BitVec 32) (ftrl1 mclr1 : List (BitVec 32)) (ml : Mem 64) : Prop :=
  (if checkStrict then k.toNat ≤ szNat ∧ ng.toNat < glue0.toNat else True) ∧
  RsnGlueLoopInv h vs glue0 ng ftrl1 mclr1 ∧
  RsnGlueMem h vs.arena vs.level ftrl1 mclr1 (RsnGlueTail hp h ext vs R) ml
private def RsnUnmInv (h : FullHdr) (vs : ArrVals) (hp : BitVec 64) (ext : List (BitVec 64))
    (R : Mem 64 → Prop) (ng : BitVec 64) (mclr1 : List (BitVec 32))
    (ui : BitVec 64) (ftrl2 : List (BitVec 32)) (mu : Mem 64) : Prop :=
  RsnUnmarkInv h vs ng.toNat mclr1 ui ftrl2 ∧
  RsnGlueMem h vs.arena vs.level ftrl2 mclr1 (RsnGlueTail hp h ext vs R) mu
private def RsnLitCtx (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (hp : BitVec 64)
    (h : FullHdr) (ext ext1 : List (BitVec 64)) (vs : ArrVals) (ar1 mclr1 : List (BitVec 32))
    (R : Mem 64 → Prop) (rsn skip_var : BitVec 32) (Q : Post [.bool]) : Prop :=
  (rsn ≠ 0xFFFFFFFF#32 ∧ (rsn &&& pwBinFlag) = 0#32 ∧ M6Geom hp ext1 ∧ M6ExtW2aRel ext ext1) ∧
  (AnalyzeRsnOk h vs ∧ AnaMarksCov h vs.mark vs.work_stk1 ∧
    h.tmp_cnt.toNat + h.cur_vars.toNat + 1 < 2 ^ 64) ∧
  (RsnArenaPres F0 F_cur cut h vs ar1 mclr1 ∧ RsnPost F0 F_cur cut hp h ext vs R rsn skip_var Q)
private def RsnLitInv (h : FullHdr) (vs : ArrVals) (hp : BitVec 64) (ext1 : List (BitVec 64))
    (ar1 mclr1 : List (BitVec 32)) (R : Mem 64 → Prop) (rsn skip_var : BitVec 32) (szNat : Nat)
    (i : Nat) (mrkF : List (BitVec 8)) (tmpF ws1F : List (BitVec 32))
    (mclF tcF tlF : Nat) (antF resF : BitVec 64) (m : Mem 64) : Prop :=
  RsnLitLoopInv h vs rsn skip_var szNat i mrkF tmpF ws1F mclF tcF tlF antF resF ∧
  RsnLitMem h ar1 vs.level mrkF tmpF ws1F (RsnLitTail hp h ext1 vs mclr1 R) m

section InvHelpers
variable {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {hp : BitVec 64} {h : FullHdr}
  {ext ext1 : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {rsn skip_var : BitVec 32}
private theorem rsn_cur_level_le_mv (hok : AnalyzeRsnOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) : h.cur_level.toNat ≤ h.max_vars.toNat :=
  Nat.le_trans hw.cur_level_le (Nat.le_trans hok.trail_end_le hok.cur_vars_le)
private theorem rsn_cur_level_lt32 (hok : AnalyzeRsnOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) : h.cur_level.toNat < 2 ^ 32 :=
  rsn_lt32_dimacs (Nat.lt_of_le_of_lt (rsn_cur_level_le_mv hok hw) hok.max_vars_lt)
private theorem rsn_arena_bd (hok : AnalyzeRsnOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (href : rsn.toNat ∈ arenaClauseRefs h vs.arena) :
    rsn.toNat + 3 + arenaClauseSize vs.arena rsn.toNat ≤ vs.arena.length := by
  have hwf := hw.arena.refs_wf rsn.toNat href
  exact hok.arena_len_arr.symm ▸ Nat.le_trans (Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hok.arena_len_le
private theorem rsn_sz_lt32 (hok : AnalyzeRsnOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (href : rsn.toNat ∈ arenaClauseRefs h vs.arena) :
    arenaClauseSize vs.arena rsn.toNat < 2 ^ 32 :=
  rsn_lt32_dimacs (Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_left _ _) (hok.arena_len_arr ▸ rsn_arena_bd hok hw href))
    hok.arena_cap_lt)
private theorem rsn_kl_pos_of_full {v : Nat} (hok : AnalyzeRsnOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hv : v < h.cur_vars.toNat)
    (hv_lvl : v < vs.level.length) (hfull : h.cur_level.toNat = h.max_vars.toNat) :
    1 ≤ (vs.level[v]'hv_lvl).toNat := by
  by_cases h1 : 1 ≤ (vs.level[v]'hv_lvl).toNat
  · exact h1
  · exfalso
    have hkl0 : (vs.level[v]'hv_lvl).toNat = 0 := Nat.eq_zero_of_not_pos fun hp => h1 hp
    let f (L : Nat) : Nat :=
      if hL : L < h.max_vars.toNat then
        (vs.trail[(hw.levels_inhabited (L + 1) (Nat.succ_pos L)
          (hfull.symm ▸ Nat.succ_le_of_lt hL)).choose]?.getD 0#32).toNat / 2
      else 0
    have hinj : ∀ L1 L2, L1 < h.max_vars.toNat → L2 < h.max_vars.toNat →
        f L1 = f L2 → L1 = L2 := fun L1 L2 hL1 hL2 heq => by
      have hs1 := (hw.levels_inhabited (L1 + 1) (Nat.succ_pos L1)
        (hfull.symm ▸ Nat.succ_le_of_lt hL1)).choose_spec.2
      have hs2 := (hw.levels_inhabited (L2 + 1) (Nat.succ_pos L2)
        (hfull.symm ▸ Nat.succ_le_of_lt hL2)).choose_spec.2
      simp only [f, hL1, hL2, ↓reduceDIte] at heq; rw [heq] at hs1
      exact Nat.succ.inj (hs1.symm.trans hs2)
    have hlt : ∀ L < h.max_vars.toNat, f L < h.cur_vars.toNat := fun L hL => by
      simp only [f, hL, ↓reduceDIte]
      exact Nat.div_lt_of_lt_mul (hw.trail_lits_lt _ (hw.levels_inhabited (L + 1) (Nat.succ_pos L)
        (hfull.symm ▸ Nat.succ_le_of_lt hL)).choose_spec.1)
    have hmiss : ∀ L < h.max_vars.toNat, f L ≠ v := fun L hL heq => by
      have hs := (hw.levels_inhabited (L + 1) (Nat.succ_pos L)
        (hfull.symm ▸ Nat.succ_le_of_lt hL)).choose_spec.2
      simp only [f, hL, ↓reduceDIte] at heq
      rw [heq, List.getElem?_eq_getElem hv_lvl, Option.getD_some, hkl0] at hs
      exact Nat.succ_ne_zero L hs.symm
    exact Nat.not_lt_of_ge hok.cur_vars_le (inj_lt_of_missing f hinj hlt hv hmiss)
private theorem rsnMemR_of_arrSet {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h analyzeRsnArrs vs ⋆ R) m) :
    RsnMemR hp h ext vs.arena vs.level vs.frame_trail vs.min_clr vs.mark vs.tmp_lits
      vs.work_stk1 R m := by
  have ha := arrSet_unpack_analyzeRsn h vs; rw [ha] at hm; simpa only [RsnMemR, sep_assoc] using hm
private theorem rsnMemR_to_glue {ar ftrl mclr : List (BitVec 32)} {m : Mem 64}
    (hm : RsnMemR hp h ext ar vs.level ftrl mclr vs.mark vs.tmp_lits vs.work_stk1 R m) :
    RsnGlueMem h ar vs.level ftrl mclr (RsnGlueTail hp h ext vs R) m := by
  unfold RsnMemR at hm; unfold RsnGlueMem RsnGlueTail
  iterate 4 (rw [sep_left_comm (array64 _ _), sep_left_comm (Eq _)] at hm)
  exact hm
private theorem rsnGlue_to_memR {ar ftrl mclr : List (BitVec 32)} {m : Mem 64}
    (hm : RsnGlueMem h ar vs.level ftrl mclr (RsnGlueTail hp h ext vs R) m) :
    RsnMemR hp h ext ar vs.level ftrl mclr vs.mark vs.tmp_lits vs.work_stk1 R m := by
  unfold RsnGlueMem RsnGlueTail at hm; unfold RsnMemR
  iterate 2 (rw [sep_left_comm (array (t := i32) h.min_clr _)] at hm)
  iterate 2 (rw [sep_left_comm (array (t := i32) h.frame_trail _)] at hm)
  iterate 2 (rw [sep_left_comm (array (t := i32) h.level _)] at hm)
  iterate 2 (rw [sep_left_comm (array (t := i32) h.arena _)] at hm)
  exact hm
private theorem rsnMemR_to_lit {ar1 mclr1 : List (BitVec 32)} {m : Mem 64}
    (hm : RsnMemR hp h ext1 ar1 vs.level vs.frame_trail mclr1 vs.mark vs.tmp_lits
      vs.work_stk1 R m) :
    RsnLitMem h ar1 vs.level vs.mark vs.tmp_lits vs.work_stk1
      (RsnLitTail hp h ext1 vs mclr1 R) m := by
  unfold RsnMemR at hm; unfold RsnLitMem RsnLitTail
  iterate 3 (rw [sep_left_comm (array (t := i32) h.min_clr _),
    sep_left_comm (array (t := i32) h.frame_trail _)] at hm)
  iterate 5 (rw [sep_left_comm (array64 _ _), sep_left_comm (Eq _)] at hm)
  exact hm
private theorem rsnLitRet_to_arrSet {mcl tc tl ant res : BitVec 64} {vs' : ArrVals}
    {ar1 mclr1 tmpF ws1F : List (BitVec 32)} {mrkF : List (BitVec 8)} {m : Mem 64}
    (har : vs'.arena = ar1) (hlv : vs'.level = vs.level) (hft : vs'.frame_trail = vs.frame_trail)
    (hmc : vs'.min_clr = mclr1) (hmk : vs'.mark = mrkF) (htm : vs'.tmp_lits = tmpF)
    (hws : vs'.work_stk1 = ws1F)
    (hm : RsnLitRetMem hp h (anaLitHdr h mcl tc tl ant res) ext1 vs ar1 mclr1 tmpF ws1F mrkF R m) :
    (Eq ((anaLitHdr h mcl tc tl ant res).At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
      ArrSet (anaLitHdr h mcl tc tl ant res) analyzeRsnArrs vs' ⋆ R) m := by
  have heq : ArrSet (anaLitHdr h mcl tc tl ant res) analyzeRsnArrs vs' =
      (array (t := i32) h.arena ar1 ⋆ array (t := i32) h.level vs.level ⋆
       array (t := i32) h.frame_trail vs.frame_trail ⋆ array (t := i32) h.min_clr mclr1 ⋆
       array (t := i8) h.mark mrkF ⋆ array (t := i32) h.tmp_lits tmpF ⋆
       array (t := i32) h.work_stk1 ws1F) := by
    rw [ArrSet.congr_hdr (deduceHdrFrame_of_anaLitHdr h mcl tc tl ant res).cfg.symm,
      arrSet_unpack_analyzeRsn, har, hlv, hft, hmc, hmk, htm, hws]
  rw [heq]; simp only [sep_assoc]
  exact sep_mono_r (fun _ h1 => sep_mono_r (fun _ h3 => sep_mono_r (fun _ h4 =>
    sep_mono_r (fun _ h5 => sep_mono_r (fun _ h7 => sep_rot4 h7) (sep_rot4 h5)) h4) h3)
    (sep_rot6 h1)) hm
private theorem rsn_carve_anaLit (h : FullHdr) (vs : ArrVals) :
    ArrSet h analyzeRsnArrs vs =
      (ArrSet h anaLitArrs vs ⋆ (array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.frame_trail vs.frame_trail ⋆
        array (t := i32) h.min_clr vs.min_clr)) := by
  have hc := ArrSet.carve (h := h) (as := analyzeRsnArrs) (vs := vs) anaLitArrs
    anaLitArrs_sub_analyzeRsn analyzeRsnArrs_nodup anaLitArrs_nodup
  rw [hc, show analyzeRsnArrs.filter (· ∉ anaLitArrs) = [.arena, .frame_trail, .min_clr] from
    by decide]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
private theorem rsn_bin_mem_in {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h analyzeRsnArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h anaLitArrs vs ⋆ (array64 (hp - 2304#64) ext ⋆
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.frame_trail vs.frame_trail ⋆
        array (t := i32) h.min_clr vs.min_clr) ⋆ R)) m := by
  rw [rsn_carve_anaLit] at hm; simp only [sep_assoc] at hm ⊢
  exact sep_mono_r (fun _ h1 => sep_rot2 h1) hm
private theorem rsn_bin_mem_out {mcl' tc' tl' ant' res' : BitVec 64} {vs' : ArrVals} {m' : Mem 64}
    (har : vs'.arena = vs.arena) (hft : vs'.frame_trail = vs.frame_trail)
    (hmc : vs'.min_clr = vs.min_clr)
    (hm' : (Eq ((anaLitHdr h mcl' tc' tl' ant' res').At hp) ⋆
        ArrSet (anaLitHdr h mcl' tc' tl' ant' res') anaLitArrs vs' ⋆
        (array64 (hp - 2304#64) ext ⋆ (array (t := i32) h.arena vs.arena ⋆
          array (t := i32) h.frame_trail vs.frame_trail ⋆
          array (t := i32) h.min_clr vs.min_clr) ⋆ R)) m') :
    (Eq ((anaLitHdr h mcl' tc' tl' ant' res').At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet (anaLitHdr h mcl' tc' tl' ant' res') analyzeRsnArrs vs' ⋆ R) m' := by
  have heq : ArrSet (anaLitHdr h mcl' tc' tl' ant' res') analyzeRsnArrs vs' =
      (ArrSet (anaLitHdr h mcl' tc' tl' ant' res') anaLitArrs vs' ⋆
        (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.frame_trail vs.frame_trail ⋆
          array (t := i32) h.min_clr vs.min_clr)) := by
    have hfr := (deduceHdrFrame_of_anaLitHdr h mcl' tc' tl' ant' res').cfg
    have ha : (anaLitHdr h mcl' tc' tl' ant' res').arena = h.arena := congrArg FullHdrCfg.arena hfr
    have hf : (anaLitHdr h mcl' tc' tl' ant' res').frame_trail = h.frame_trail :=
      congrArg FullHdrCfg.frame_trail hfr
    have hm : (anaLitHdr h mcl' tc' tl' ant' res').min_clr = h.min_clr :=
      congrArg FullHdrCfg.min_clr hfr
    rw [rsn_carve_anaLit, ha, hf, hm, har, hft, hmc]
  rw [heq]; simp only [sep_assoc] at hm' ⊢; exact sep_mono_r (fun _ h1 => sep_rot2 h1) hm'
private theorem rsnArenaPres_refl (hok : AnalyzeRsnOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) :
    RsnArenaPres F0 F_cur cut h vs vs.arena vs.min_clr :=
  ⟨hok.arena_len_arr, hok.min_clr_len_arr, hw, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
private theorem rsnArenaPres_min_clr {mclr : List (BitVec 32)} (hok : AnalyzeRsnOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hmc : mclr.length = h.max_vars.toNat) :
    RsnArenaPres F0 F_cur cut h vs vs.arena mclr :=
  ⟨hok.arena_len_arr, hmc, rsn_cutCore_min_clr hw, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
private theorem rsnArenaPres_upd_glue {ng : BitVec 64} {mclr : List (BitVec 32)}
    (hok : AnalyzeRsnOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (href : rsn.toNat ∈ arenaClauseRefs h vs.arena) (hng : ng.toNat < 2 ^ 19)
    (hmc : mclr.length = h.max_vars.toNat) :
    RsnArenaPres F0 F_cur cut h vs
      (vs.arena.set rsn.toNat ((arenaHdr vs.arena rsn.toNat &&& ~~~phGlueMask) ||| ng.setWidth 32))
      mclr := by
  have hupd := rsn_arena_upd_glue hw hok.arena_len_arr hok.arena_len_le href hng
  exact ⟨hupd.1, hmc, rsn_cutCore_min_clr hupd.2.1, hupd.2.2.1, hupd.2.2.2⟩
private theorem rsnArenaPres_r0_lt {ar mclr : List (BitVec 32)} (hok : AnalyzeRsnOk h vs)
    (hp : RsnArenaPres F0 F_cur cut h vs ar mclr)
    (href : rsn.toNat ∈ arenaClauseRefs h vs.arena) : rsn.toNat < ar.length :=
  rsn_lt_add3 (hp.1.symm ▸ Nat.le_trans
    (hp.2.2.1.arena.refs_wf rsn.toNat (hp.2.2.2.1.symm ▸ href)).1 hok.arena_len_le)
private theorem rsnArenaPres_upd_usage {ar mclr : List (BitVec 32)} {hdr : BitVec 32}
    (hok : AnalyzeRsnOk h vs) (hp : RsnArenaPres F0 F_cur cut h vs ar mclr)
    (href : rsn.toNat ∈ arenaClauseRefs h vs.arena) (hhdr : hdr = arenaHdr ar rsn.toNat) :
    RsnArenaPres F0 F_cur cut h vs
      (ar.set rsn.toNat ((hdr &&& 0x07FFFFFF#32) ||| (31#32 <<< 27))) mclr := by
  rcases hp with ⟨har, hmc, hw_g, hrefs_g, hcl_g⟩
  have hupd := rsn_arena_upd_usage hw_g har hok.arena_len_le (hrefs_g.symm ▸ href)
  dsimp only at hupd; rw [← hhdr] at hupd
  refine ⟨hupd.1, hmc, rsn_cutCore_min_clr hupd.2.1, hupd.2.2.1.trans hrefs_g, fun r hr => ?_⟩
  have h1 := hupd.2.2.2 r (hrefs_g.symm ▸ hr); have h0 := hcl_g r hr
  exact ⟨h1.1.trans h0.1, h1.2.1.trans h0.2.1, h1.2.2.trans h0.2.2⟩
private theorem rsnLitCtx_cl32 {ar1 mclr1 : List (BitVec 32)} {Q : Post [.bool]}
    (hctx : RsnLitCtx F0 F_cur cut hp h ext ext1 vs ar1 mclr1 R rsn skip_var Q) :
    h.cur_level.toNat < 2 ^ 32 :=
  rsn_lt32_dimacs (Nat.lt_of_le_of_lt (Nat.le_trans hctx.2.2.1.2.2.1.cur_level_le
    (Nat.le_trans hctx.2.1.1.trail_end_le hctx.2.1.1.cur_vars_le)) hctx.2.1.1.max_vars_lt)
private theorem rsnLitCtx_lit_eq {ar1 mclr1 : List (BitVec 32)} {Q : Post [.bool]}
    (hctx : RsnLitCtx F0 F_cur cut hp h ext ext1 vs ar1 mclr1 R rsn skip_var Q)
    (href : rsn.toNat ∈ arenaClauseRefs h vs.arena)
    (har_bd0 : rsn.toNat + 3 + arenaClauseSize vs.arena rsn.toNat ≤ vs.arena.length) :
    rsn.toNat + 3 + arenaClauseSize vs.arena rsn.toNat ≤ ar1.length ∧
    ∀ k < arenaClauseSize vs.arena rsn.toNat,
      ar1[rsn.toNat + 3 + k]? = vs.arena[rsn.toNat + 3 + k]? :=
  have hbd1 : rsn.toNat + 3 + arenaClauseSize vs.arena rsn.toNat ≤ ar1.length :=
    hctx.2.2.1.1.symm ▸ hctx.2.1.1.arena_len_arr ▸ har_bd0
  have hcl := hctx.2.2.1.2.2.2.2 rsn.toNat href
  ⟨hbd1, rsn_arena_lit_eq hcl.2.2 hcl.1 rfl hbd1 har_bd0⟩
private theorem rsnLitCtx_fail_post {sz i mclF tcF tlF : Nat} {antF resF : BitVec 64}
    {ar1 mclr1 tmpF ws1F : List (BitVec 32)} {mrkF : List (BitVec 8)} {Q : Post [.bool]}
    {m' : Mem 64} (hctx : RsnLitCtx F0 F_cur cut hp h ext ext1 vs ar1 mclr1 R rsn skip_var Q)
    (hinv : RsnLitLoopInv h vs rsn skip_var sz i mrkF tmpF ws1F mclF tcF tlF antF resF)
    (hm' : RsnLitRetMem hp h (anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF)
      (BitVec.ofNat 64 tlF) antF resF) ext1 vs ar1 mclr1 tmpF ws1F mrkF R m') : Q (false, ()) m' :=
  rsn_lit_loop_fail_post hctx.1.1 hctx.1.2.1 hctx.2.1.1 hctx.2.1.2.1 hctx.1.2.2.1 hctx.1.2.2.2
    hctx.2.2.1.2.2.1 hctx.2.2.1.1 hctx.2.2.1.2.1 hctx.2.2.1.2.2.2.1 hctx.2.2.1.2.2.2.2 hinv
    (rsnLitRet_to_arrSet rfl rfl rfl rfl rfl rfl rfl hm') hctx.2.2.2
private theorem rsnLitCtx_done_post {sz i mclF tcF tlF : Nat} {antF resF : BitVec 64}
    {ar1 mclr1 tmpF ws1F : List (BitVec 32)} {mrkF : List (BitVec 8)} {Q : Post [.bool]}
    {m' : Mem 64} (hctx : RsnLitCtx F0 F_cur cut hp h ext ext1 vs ar1 mclr1 R rsn skip_var Q)
    (hinv : RsnLitLoopInv h vs rsn skip_var sz i mrkF tmpF ws1F mclF tcF tlF antF resF)
    (hi_eq : i = arenaClauseSize vs.arena rsn.toNat)
    (har_bd0 : rsn.toNat + 3 + arenaClauseSize vs.arena rsn.toNat ≤ vs.arena.length)
    (hm' : RsnLitRetMem hp h (anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF)
      (BitVec.ofNat 64 tlF) antF resF) ext1 vs ar1 mclr1 tmpF ws1F mrkF R m') : Q (true, ()) m' :=
  rsn_lit_loop_done_post hctx.1.1 hctx.1.2.1 hctx.2.1.1 hctx.2.1.2.1 hctx.1.2.2.1 hctx.1.2.2.2
    hctx.2.2.1.2.2.1 hctx.2.2.1.1 hctx.2.2.1.2.1 hctx.2.2.1.2.2.2.1 hctx.2.2.1.2.2.2.2 hinv
    hi_eq har_bd0 (rsnLitRet_to_arrSet rfl rfl rfl rfl rfl rfl rfl hm') hctx.2.2.2
private theorem rsnLitCtx_unm_fail_post {i mclF tcF tlF : Nat} {antF resF : BitVec 64}
    {ar1 mclr1 tmpF ws1F : List (BitVec 32)} {mrkF : List (BitVec 8)} {l_bv : BitVec 32}
    {Q : Post [.bool]} {m' : Mem 64}
    (hctx : RsnLitCtx F0 F_cur cut hp h ext ext1 vs ar1 mclr1 R rsn skip_var Q)
    (hinv : RsnLitLoopInv h vs rsn skip_var (arenaClauseSize vs.arena rsn.toNat) i
      mrkF tmpF ws1F mclF tcF tlF antF resF)
    (hi_lt : i < arenaClauseSize vs.arena rsn.toNat)
    (har_bd0 : rsn.toNat + 3 + arenaClauseSize vs.arena rsn.toNat ≤ vs.arena.length)
    (hl_src : vs.arena[rsn.toNat + 3 + i]? = some l_bv)
    (hcv : l_bv.toNat / 2 < h.cur_vars.toNat) (hv_sk : l_bv.toNat / 2 ≠ skip_var.toNat)
    (hmrk0 : mrkF[l_bv.toNat / 2]?.getD 0#8 = 0#8)
    (hvl_pos' : 0 < (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat)
    (hvl_lt' : (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hmcl_lt : mclF < h.cur_vars.toNat)
    (hcov2 : AnaMarksCov (anaLitHdr h (BitVec.ofNat 64 (mclF + 1)) (BitVec.ofNat 64 tcF)
      (BitVec.ofNat 64 tlF) (antF + 1#64) (resF + 1#64)) (mrkF.set (l_bv.toNat / 2) 1#8)
      (ws1F.set mclF (BitVec.ofNat 32 (l_bv.toNat / 2))))
    (hm' : RsnLitRetMem hp h (anaLitHdr h (BitVec.ofNat 64 (mclF + 1)) (BitVec.ofNat 64 tcF)
      (BitVec.ofNat 64 tlF) (antF + 1#64) (resF + 1#64)) ext1 vs ar1 mclr1 tmpF
      (ws1F.set mclF (BitVec.ofNat 32 (l_bv.toNat / 2))) (mrkF.set (l_bv.toNat / 2) 1#8) R m') :
    Q (false, ()) m' := by
  have hcv_le := hctx.2.1.1.cur_vars_le
  have hv_mrk : l_bv.toNat / 2 < mrkF.length := hinv.mrk_len.symm ▸ Nat.lt_of_lt_of_le hcv hcv_le
  have hmcl_mv : mclF + 1 ≤ h.max_vars.toNat := Nat.le_trans (Nat.succ_le_of_lt hmcl_lt) hcv_le
  have hmcl64 : mclF + 1 < 2 ^ 64 :=
    rsn_lt64_dimacs (Nat.lt_of_le_of_lt hmcl_mv hctx.2.1.1.max_vars_lt)
  have hmk_v : (mrkF.set (l_bv.toNat / 2) 1#8)[l_bv.toNat / 2]?.getD 0#8 ≠ 0#8 := by
    rw [List.getElem?_set_self hv_mrk, Option.getD_some]; decide
  have hl_mem : l_bv.toNat ∈ arenaClauseLits vs.arena rsn.toNat :=
    (mem_arenaClauseLits_iff har_bd0).mpr ⟨i, hi_lt, by rw [hl_src]; rfl⟩
  have hpre2 : RsnStepPre h vs (arenaClauseLits vs.arena rsn.toNat)
      skip_var (mrkF.set (l_bv.toNat / 2) 1#8) tmpF tcF tlF (resF + 1#64) := by
    refine rsn_comb_step hinv.tl_ge (Nat.le_refl _) (Nat.le_succ _) hinv.tc_ge hl_mem hinv.pre
      (fun w _ hnz => by
        rw [List.getElem?_set_ne fun heq => by subst heq; exact absurd hmrk0 hnz])
      (fun _ _ => rfl) (fun w _ hm1 hmnz => ?_)
      (fun _ hj1 hj2 => absurd hj2 (Nat.not_lt_of_ge hj1)) ?_ ?_
    · by_cases hvw : l_bv.toNat / 2 = w
      · subst hvw; exact ⟨rfl, hv_sk, hvl_pos', Nat.le_of_lt hvl_lt'⟩
      · rw [List.getElem?_set_ne hvw] at hmnz; exact absurd hm1 hmnz
    · rw [ite_eq_left ⟨hcv, hmrk0, hmk_v⟩]
    · rw [ite_eq_right (fun hC => absurd hC.2.2.2 (Nat.ne_of_lt hvl_lt')), Nat.add_zero]
  exact rsn_ret_post (i := 0) hctx.1.1 hctx.1.2.1 hctx.2.1.1 hctx.2.1.2.1 hctx.1.2.2.1 hctx.1.2.2.2
    hctx.2.2.1.2.2.1 hctx.2.2.1.1 hctx.2.2.1.2.1 hctx.2.2.1.2.2.2.1 hctx.2.2.1.2.2.2.2
    (by rw [List.length_set]; exact hinv.mrk_len) hinv.tmp_len
    (by rw [List.length_set]; exact hinv.ws1_len) hmcl_mv hinv.tl_ge hinv.tl_le hinv.tc_ge
    hinv.tc_lt64 hmcl64 hinv.tl_lt64 hcov2 hpre2 (fun hf => by cases hf)
    (rsnLitRet_to_arrSet rfl rfl rfl rfl rfl rfl rfl hm') hctx.2.2.2

end InvHelpers

/-! ## 2. Red-Clause Glue Recompute & Unmark Loops -/

private noncomputable def rsnGlueRmwAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (pFtrl pMclr ng glue0 kl64 : V i64) (k : V i32) (B : L [i64, i32]) (Js3 : L [i64]) :
    Expr V L rs :=
  .let_ (Op.mk (.mul i64) (.var kl64, .imm 4, ())) fun p =>
  .let_ (Op.mk (.add i64) (.var pFtrl, .var p.fst, ())) fun p =>
  .let_ (Op.mk (.mul i64) (.var kl64, .imm 4, ())) fun p47 =>
  .let_ (Op.mk (.add i64) (.var pFtrl, .var p47.fst, ())) fun p48 =>
  .load i32 (.var p48.fst) fun ld =>
  .let_ (Op.mk (.or i32) (.var ld, .imm 2147483648, ())) fun p49 =>
  .store (.var p49.fst) (.var p.fst)
    (.let_ (Op.mk (.mul i64) (.var ng, .imm 4, ())) fun p =>
    .let_ (Op.mk (.add i64) (.var pMclr, .var p.fst, ())) fun p =>
    .let_ (Op.mk (.trunc 64 32) (.var kl64, ())) fun p50 =>
    .store (.var p50.fst) (.var p.fst)
      (.let_ (Op.mk (.add i64) (.var ng, .imm 1, ())) fun p =>
      .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var p.fst, .var glue0, ())) fun p51 =>
      .jnz (.var p51.fst) (.jump B (.var p.fst, .var k, ())) (.jump Js3 (.var p.fst, ()))))
private noncomputable def rsnGlueStepAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (pLvl pFtrl pMclr pCv pClvl glue0 ng kv : V i64) (k : V i32)
    (B L_k : L [i64, i32]) : Expr V L rs :=
  .group (sig := [[i64]]) (fun _ => .cons (fun p =>
    .let_ (Op.mk (.add i32) (.var k, .imm 1, ())) fun p42 =>
    .jump L_k (.var p.fst, .var p42.fst, ())) .nil) fun Js2 =>
  .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var kv, .var pCv, ())) fun p42 =>
  .jnz (.var p42.fst)
    (.let_ (Op.mk (.mul i64) (.var kv, .imm 4, ())) fun p43 =>
    .let_ (Op.mk (.add i64) (.var pLvl, .var p43.fst, ())) fun p44 =>
    .load i32 (.var p44.fst) fun ld =>
    .let_ (Op.mk (.zext 32 64) (.var ld, ())) fun p45 =>
    .group (sig := [[i64]]) (fun _ => .cons (fun p => .jump Js2.fst (.var p.fst, ())) .nil)
      fun Js3 =>
    .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var p45.fst, .var pClvl, ())) fun p =>
    .jnz (.var p.fst)
      (.let_ (Op.mk (.mul i64) (.var p45.fst, .imm 4, ())) fun p =>
      .let_ (Op.mk (.add i64) (.var pFtrl, .var p.fst, ())) fun p =>
      .load i32 (.var p.fst) fun ld =>
      .let_ (Op.mk (.and i32) (.var ld, .imm 2147483648, ())) fun p =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p.fst, .imm 0, ())) fun p =>
      .jnz (.var p.fst)
        (rsnGlueRmwAst pFtrl pMclr ng glue0 p45.fst k B Js3.fst)
        (.jump Js3.fst (.var ng, ())))
      (.jump Js3.fst (.var ng, ())))
    (.jump Js2.fst (.var ng, ()))
private noncomputable def rsnGlueLoopsAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (pAr pLvl pFtrl pMclr pCv pClvl glue0 : V i64) (rsn hdr0 szv : V i32)
    (Js : Tup L [[i32, i64]]) : Expr V L rs :=
  .group (sig := [[i64, i32]]) (fun _ => .cons (fun p32 =>
    rsnUnmarkLoopsAst pAr pFtrl pMclr glue0 rsn hdr0 p32.fst Js) .nil) fun Js =>
  .group (sig := [[i64, i32]]) (fun Js1 => .cons (fun p32 =>
    .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p32.snd.fst, .var szv, ())) fun p33 =>
    .jnz (.var p33.fst)
      (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun p34 =>
      .let_ (Op.mk (.add i64) (.var p34.fst, .imm 3, ())) fun p35 =>
      .let_ (Op.mk (.zext 32 64) (.var p32.snd.fst, ())) fun p36 =>
      .let_ (Op.mk (.add i64) (.var p35.fst, .var p36.fst, ())) fun p37 =>
      .let_ (Op.mk (.mul i64) (.var p37.fst, .imm 4, ())) fun p38 =>
      .let_ (Op.mk (.add i64) (.var pAr, .var p38.fst, ())) fun p39 =>
      .load i32 (.var p39.fst) fun ld =>
      .let_ (Op.mk (.lshr i32) (.var ld, .imm 1, ())) fun p40 =>
      .let_ (Op.mk (.zext 32 64) (.var p40.fst, ())) fun p41 =>
      rsnGlueStepAst pLvl pFtrl pMclr pCv pClvl glue0 p32.fst p41.fst p32.snd.fst Js.fst Js1.fst)
      (.jump Js.fst (.var p32.fst, .var p32.snd.fst, ()))) .nil) fun Js =>
  .jump Js.fst (.imm 0, .imm 0, ())
private noncomputable def rsnRedUsageAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (pAr : V i64) (rsn hdr_g : V i32) (J : L []) : Expr V L rs :=
  .let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun p =>
  .let_ (Op.mk (.mul i64) (.var p.fst, .imm 4, ())) fun p =>
  .let_ (Op.mk (.add i64) (.var pAr, .var p.fst, ())) fun p =>
  .let_ (Op.mk (.and i32) (.var hdr_g, .imm 134217727, ())) fun p32 =>
  .let_ (Op.mk (.shl i32) (.imm 31, .imm 27, ())) fun p33 =>
  .let_ (Op.mk (.or i32) (.var p32.fst, .var p33.fst, ())) fun p34 =>
  .store (.var p34.fst) (.var p.fst) (.jump J ())
private noncomputable def rsnRedJoinAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (hp pAr glue0 : V i64) (rsn hdr0 szv : V i32) (Js : Tup L [[i32]]) : Expr V L rs :=
  .group (sig := [[i32, i64]]) (fun _ => .cons (fun p27 =>
    .group (sig := [[]]) (fun _ => .cons (fun _ =>
      .let_ (Op.mk (.lshr i32) (.var p27.fst, .imm 27, ())) fun p29 =>
      .let_ (Op.mk (.and i32) (.var p29.fst, .imm 31, ())) fun p30 =>
      .group (sig := [[]]) (fun _ => .cons (fun _ => .jump Js.fst (.var p27.fst, ())) .nil)
        fun Js =>
      .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.imm 31, .var p30.fst, ())) fun p31 =>
      .jnz (.var p31.fst) (rsnRedUsageAst pAr rsn p27.fst Js.fst) (.jump Js.fst ())) .nil)
      fun Js =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 520, ())) fun p28 => .load i64 (.var p28.fst) fun ld =>
    .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var ld, .imm 0, ())) fun p29 =>
    .jnz (.var p29.fst)
      (.call (as := [i64, i64]) (bs := []) "kissat_record_glue_used"
        (.var hp, .var p27.snd.fst, ()) fun _ => .jump Js.fst ())
      (.jump Js.fst ())) .nil) fun Js =>
  .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var glue0, .imm 1, ())) fun p27 =>
  .jnz (.var p27.fst)
    (.let_ (Op.mk (.add i64) (.var hp, .imm 80, ())) fun p28 => .load i64 (.var p28.fst) fun ld5 =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 832, ())) fun p29 => .load i64 (.var p29.fst) fun ld6 =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 240, ())) fun p30 => .load i64 (.var p30.fst) fun ld7 =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 776, ())) fun p31 => .load i64 (.var p31.fst) fun ld8 =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 160, ())) fun p32 => .load i64 (.var p32.fst) fun ld9 =>
    rsnGlueLoopsAst pAr ld5 ld6 ld7 ld8 ld9 glue0 rsn hdr0 szv Js)
    (.jump Js.fst (.var hdr0, .var glue0, ()))
private noncomputable def rsnRedBlockAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (hp pAr : V i64) (rsn hdr0 szv : V i32) (Js : Tup L [[i32]]) : Expr V L rs :=
  .let_ (Op.mk (.and i32) (.var hdr0, .imm 4194304, ())) fun p23 =>
  .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p23.fst, .imm 0, ())) fun p24 =>
  .jnz (.var p24.fst)
    (.let_ (Op.mk (.and i32) (.var hdr0, .imm 524287, ())) fun p25 =>
    .let_ (Op.mk (.zext 32 64) (.var p25.fst, ())) fun p26 =>
    rsnRedJoinAst hp pAr p26.fst rsn hdr0 szv Js)
    (.jump Js.fst (.var hdr0, ()))
private noncomputable def rsnLitStepContAst {V : Ty → Type} {L : List Ty → Type}
    (hp ld5 ld7 ld8 ld9 : V i64) (p30 ld p44 ld16 skip_var : V i32)
    (p38 : Tup V [i64, i64, i64, i64, i64, i32])
    (J : L [i64, i64, i64, i64, i64, i32]) : Expr V L [.bool] :=
  .group (sig := [[i64, i64, i64, i64, i64]]) (fun _ => .cons (fun p =>
    .let_ (Op.mk (.add i32) (.var p38.snd.snd.snd.snd.snd.fst, .imm 1, ())) fun p50 =>
    .jump J (.var p.fst, .var p.snd.fst, .var p.snd.snd.fst,
      .var p.snd.snd.snd.fst, .var p.snd.snd.snd.snd.fst, .var p50.fst, ())) .nil) fun Js =>
  .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var ld16, .imm 0, ())) fun p50 =>
  .jnz (.var p50.fst)
    (.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var ld16, .var p30, ())) fun p51 =>
    .jnz (.var p51.fst)
      (rsnStore5RetAst hp p38.fst p38.snd.fst p38.snd.snd.fst
        p38.snd.snd.snd.fst p38.snd.snd.snd.snd.fst false)
      (.let_ (Op.mk (.add i64) (.var p38.fst, .imm 1, ())) fun p52 =>
      .group (sig := [[i64, i64, i64, i64]]) (fun _ => .cons (fun p =>
        .jump Js.fst (.var p52.fst, .var p.fst, .var p.snd.fst,
          .var p.snd.snd.fst, .var p.snd.snd.snd.fst, ())) .nil) fun Js =>
      rsnLitCheckMarkAst hp ld5 ld7 ld8 ld9 p52.fst p38.snd.fst
        p38.snd.snd.fst p38.snd.snd.snd.fst p38.snd.snd.snd.snd.fst
        p30 ld ld16 p44 skip_var Js.fst))
    (.jump Js.fst (.var p38.fst, .var p38.snd.fst, .var p38.snd.snd.fst,
      .var p38.snd.snd.snd.fst, .var p38.snd.snd.snd.snd.fst, ()))
private noncomputable def rsnLitBodyAst {V : Ty → Type} {L : List Ty → Type}
    (hp pAr ld5 ld6 ld7 ld8 ld9 : V i64) (p30 skip_var szv : V i32)
    (ld11 ld12 ld13 ld14 ld15 p37 : V i64) : Expr V L [.bool] :=
  .group (sig := [[i64, i64, i64, i64, i64, i32]]) (fun Js => .cons (fun p38 =>
    .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p38.snd.snd.snd.snd.snd.fst, .var szv, ()))
      fun p39 =>
    .jnz (.var p39.fst)
      (.let_ (Op.mk (.zext 32 64) (.var p38.snd.snd.snd.snd.snd.fst, ())) fun p40 =>
      .let_ (Op.mk (.add i64) (.var p37, .var p40.fst, ())) fun p41 =>
      .let_ (Op.mk (.mul i64) (.var p41.fst, .imm 4, ())) fun p42 =>
      .let_ (Op.mk (.add i64) (.var pAr, .var p42.fst, ())) fun p43 =>
      .load i32 (.var p43.fst) fun ld =>
      .let_ (Op.mk (.lshr i32) (.var ld, .imm 1, ())) fun p44 =>
      .let_ (Op.mk (.zext 32 64) (.var p44.fst, ())) fun p45 =>
      .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var p45.fst, .var ld9, ())) fun p46 =>
      .jnz (.var p46.fst)
        (rsnStore5RetAst hp p38.fst p38.snd.fst p38.snd.snd.fst
          p38.snd.snd.snd.fst p38.snd.snd.snd.snd.fst false)
        (.let_ (Op.mk (.zext 32 64) (.var p44.fst, ())) fun p47 =>
        .let_ (Op.mk (.mul i64) (.var p47.fst, .imm 4, ())) fun p48 =>
        .let_ (Op.mk (.add i64) (.var ld6, .var p48.fst, ())) fun p49 =>
        .load i32 (.var p49.fst) fun ld16 =>
        rsnLitStepContAst hp ld5 ld7 ld8 ld9 p30 ld p44.fst ld16 skip_var p38 Js.fst))
      (rsnStore5RetAst hp p38.fst p38.snd.fst p38.snd.snd.fst
        p38.snd.snd.snd.fst p38.snd.snd.snd.snd.fst true)) .nil) fun Js =>
  .jump Js.fst (.var ld11, .var ld12, .var ld13, .var ld14, .var ld15, .imm 0, ())
private noncomputable def rsnLitLoopAst {V : Ty → Type} {L : List Ty → Type}
    (hp pAr : V i64) (rsn skip_var szv : V i32) : Expr V L [.bool] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm 72, ())) fun p24 => .load i64 (.var p24.fst) fun ld5 =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 80, ())) fun p25 => .load i64 (.var p25.fst) fun ld6 =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 136, ())) fun p26 => .load i64 (.var p26.fst) fun ld7 =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 848, ())) fun p27 => .load i64 (.var p27.fst) fun ld8 =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 776, ())) fun p28 => .load i64 (.var p28.fst) fun ld9 =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 160, ())) fun p29 => .load i64 (.var p29.fst) fun ld10 =>
  .let_ (Op.mk (.trunc 64 32) (.var ld10, ())) fun p30 =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 1136, ())) fun p31 => .load i64 (.var p31.fst) fun ld11 =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 1144, ())) fun p32 => .load i64 (.var p32.fst) fun ld12 =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 272, ())) fun p33 => .load i64 (.var p33.fst) fun ld13 =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 184, ())) fun p34 => .load i64 (.var p34.fst) fun ld14 =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 192, ())) fun p35 => .load i64 (.var p35.fst) fun ld15 =>
  .let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun p36 =>
  .let_ (Op.mk (.add i64) (.var p36.fst, .imm 3, ())) fun p37 =>
  rsnLitBodyAst hp pAr ld5 ld6 ld7 ld8 ld9 p30.fst skip_var szv ld11 ld12 ld13 ld14 ld15 p37.fst

section WpProofs
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
  {cut : Nat} {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
  {R : Mem 64 → Prop} {rsn : BitVec 32}
private theorem rsn_unmark_loops_wp {ng : BitVec 64} {ftrl1 mclr1 : List (BitVec 32)}
    {m : Mem 64} {J : Cont [i32, i64]}
    (hok : AnalyzeRsnOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (href : rsn.toNat ∈ arenaClauseRefs h vs.arena)
    (hgl : RsnGlueLoopInv h vs ((arenaHdr vs.arena rsn.toNat &&& phGlueMask).setWidth 64)
      ng ftrl1 mclr1)
    (hmb : RsnGlueMem h vs.arena vs.level ftrl1 mclr1 (RsnGlueTail hp h ext vs R) m)
    (hJ : ∀ ar_g mclr_g hdr_g glue_g m_g,
      RsnGlueInv F0 F_cur cut hp h ext vs rsn R ar_g mclr_g hdr_g glue_g m_g →
      J (hdr_g, glue_g, ()) m_g) :
    let hdr0 := arenaHdr vs.arena rsn.toNat
    let glue0 := (hdr0 &&& phGlueMask).setWidth 64
    wp Γ Q X (rsnUnmarkLoopsAst h.arena h.frame_trail h.min_clr glue0 rsn hdr0 ng (J, ())) m := by
  intro hdr0 glue0
  have h0_lt : rsn.toNat < vs.arena.length :=
    rsn_lt_add3 (hok.arena_len_arr.symm ▸ Nat.le_trans
      (hw.arena.refs_wf rsn.toNat href).1 hok.arena_len_le)
  have hgl_lt : glue0.toNat < 2 ^ 19 := by
    dsimp only [glue0]; rw [bv32_setWidth64_toNat]; exact bv32_and_glue19_lt hdr0
  unfold rsnUnmarkLoopsAst
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun st => st.1)
    (fun st => ng.toNat - st.1.toNat)
    (fun st mu => RsnUnmInv h vs hp ext R ng mclr1 st.1 st.2 mu)
    (fun _ hJu => head_wp_jump rfl rfl (hJu (0#64, ftrl1) m ⟨rsn_unmark_init hgl, hmb⟩)) ?_
  intro _ st m_u hst ihu
  rcases st with ⟨ui, ftrl2⟩; rcases hst with ⟨hunm, hm_u⟩
  dsimp only [Blocks.get]
  refine rsn_jnz_ult (va := ui) (vb := ng) rfl rfl (fun hui => ?_) (fun hui_ge => ?_)
  · have hstep := rsn_unmark_step hok hw hgl hunm hui
    have hml_lt : ui.toNat < mclr1.length := hgl.2.1.symm ▸ hstep.1
    have hml_eq : mclr1[ui.toNat]'hml_lt = mclr1[ui.toNat]?.getD 0#32 := by
      rw [List.getElem?_eq_getElem hml_lt, Option.getD_some]
    have hft2_lt : (mclr1[ui.toNat]'hml_lt).toNat < ftrl2.length :=
      hunm.1.symm ▸ hml_eq.symm ▸ hstep.2.1
    have hft2_eq : ftrl2[(mclr1[ui.toNat]'hml_lt).toNat]'hft2_lt =
        ftrl2[(mclr1[ui.toNat]?.getD 0#32).toNat]?.getD 0#32 := by
      rw [← hml_eq, List.getElem?_eq_getElem hft2_lt, Option.getD_some]
    have hf_set : ftrl2.set (mclr1[ui.toNat]'hml_lt).toNat
        (ftrl2[(mclr1[ui.toNat]'hml_lt).toNat]'hft2_lt &&& 2147483647#32) =
        ftrl2.set (mclr1[ui.toNat]?.getD 0#32).toNat
          (ftrl2[(mclr1[ui.toNat]?.getD 0#32).toNat]?.getD 0#32 &&& pwLitMask) := by
      rw [hft2_eq, hml_eq]; rfl
    exact rsn_ld_ar64 rfl hml_lt (sep_rot4 hm_u) <|
      head_wp_zext (va := mclr1[ui.toNat]'hml_lt) rfl (by decide) <|
      head_wp_mul (va := (mclr1[ui.toNat]'hml_lt).setWidth 64) (vb := 4#64) rfl rfl <|
      head_wp_add (va := h.frame_trail)
        (vb := (mclr1[ui.toNat]'hml_lt).setWidth 64 * 4#64) rfl rfl <|
      rsn_ld_ar_u32 hft2_lt (sep_rot3 hm_u) <|
      head_wp_and (va := ftrl2[(mclr1[ui.toNat]'hml_lt).toNat]'hft2_lt)
        (vb := 2147483647#32) rfl rfl <|
      wp_store_array (t := i32) (by decide) (rsn_addr_u32 h.frame_trail (mclr1[ui.toNat]'hml_lt))
        hft2_lt (sep_rot3 hm_u) fun m' hm' =>
      head_wp_add (va := ui) (vb := 1#64) rfl rfl <| head_wp_jump rfl rfl <|
      ihu (ui + 1#64, _) m' (by
        dsimp only; rw [bv64_add1_toNat hstep.2.2.1]; exact rsn_sub_succ_lt hui)
      ⟨hstep.2.2.2, hf_set ▸ sep_unrot3 hm'⟩
  · have hui_eq : ui = ng := BitVec.eq_of_toNat_eq (Nat.le_antisymm hunm.2.1 hui_ge)
    have hf_done := rsn_unmark_done (hui_eq ▸ hunm) hok.frame_trail_len
    subst hf_done
    have hng_19 : ng.toNat < 2 ^ 19 := Nat.lt_of_le_of_lt hgl.2.2.2.1 hgl_lt
    have hNoUpd : RsnGlueInv F0 F_cur cut hp h ext vs rsn R vs.arena mclr1 hdr0 glue0 m_u :=
      ⟨rfl, hgl_lt, rsnArenaPres_min_clr hok hw hgl.2.1, rsnGlue_to_memR hm_u⟩
    refine wp_join_state (ts := [i32, i64]) (α := List (BitVec 32) × BitVec 32 × BitVec 64)
      (fun st => (st.2.1, st.2.2, ()))
      (fun st mu => RsnGlueInv F0 F_cur cut hp h ext vs rsn R st.1 mclr1 st.2.1 st.2.2 mu)
      (fun _ st mu hst => head_wp_jump rfl rfl (hJ st.1 mclr1 st.2.1 st.2.2 mu hst))
      (fun _ hJf =>
        rsn_jnz_ugt (va := ng) (vb := 0#64) rfl rfl
          (fun _ => rsn_jnz_ult (va := ng) (vb := glue0) rfl rfl
            (fun _ =>
              head_wp_not_bits (va := phGlueMask) rfl <|
              head_wp_and (va := hdr0) (vb := ~~~phGlueMask) rfl rfl <|
              head_wp_trunc (va := ng) rfl (by decide) <|
              head_wp_or (va := hdr0 &&& ~~~phGlueMask) (vb := ng.setWidth 32) rfl rfl <|
              head_wp_zext (va := rsn) rfl (by decide) <|
              head_wp_mul (va := rsn.setWidth 64) (vb := 4#64) rfl rfl <|
              head_wp_add (va := h.arena) (vb := rsn.setWidth 64 * 4#64) rfl rfl <|
              wp_store_array (t := i32) (by decide) (rsn_addr_u32 h.arena rsn) h0_lt hm_u
                fun m' hm' => head_wp_jump rfl rfl <|
              have hhdr_u : (hdr0 &&& ~~~phGlueMask) ||| ng.setWidth 32 =
                  arenaHdr (vs.arena.set rsn.toNat ((hdr0 &&& ~~~phGlueMask) ||| ng.setWidth 32))
                    rsn.toNat := by
                unfold arenaHdr; rw [List.getElem?_set_self h0_lt, Option.getD_some]
              hJf (_, (hdr0 &&& ~~~phGlueMask) ||| ng.setWidth 32, ng) m'
                ⟨hhdr_u, hng_19, rsnArenaPres_upd_glue hok hw href hng_19 hgl.2.1,
                  rsnGlue_to_memR hm'⟩)
            (fun _ => head_wp_jump rfl rfl (hJf (vs.arena, hdr0, glue0) m_u hNoUpd)))
          (fun _ => head_wp_jump rfl rfl (hJf (vs.arena, hdr0, glue0) m_u hNoUpd)))
private theorem rsn_glue_loops_wp {m : Mem 64} {J : Cont [i32, i64]}
    (hok : AnalyzeRsnOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (href : rsn.toNat ∈ arenaClauseRefs h vs.arena)
    (hm : RsnMemR hp h ext vs.arena vs.level vs.frame_trail vs.min_clr vs.mark vs.tmp_lits
      vs.work_stk1 R m)
    (hgl_gt1 : 1 < ((arenaHdr vs.arena rsn.toNat &&& phGlueMask).setWidth 64).toNat)
    (hJ : ∀ ar_g mclr_g hdr_g glue_g m_g,
      RsnGlueInv F0 F_cur cut hp h ext vs rsn R ar_g mclr_g hdr_g glue_g m_g →
      J (hdr_g, glue_g, ()) m_g) :
    let hdr0 := arenaHdr vs.arena rsn.toNat
    let szv := BitVec.ofNat 32 (arenaClauseSize vs.arena rsn.toNat)
    let glue0 := (hdr0 &&& phGlueMask).setWidth 64
    wp Γ Q X (rsnGlueLoopsAst h.arena h.level h.frame_trail h.min_clr h.cur_vars h.cur_level
      glue0 rsn hdr0 szv (J, ())) m := by
  intro hdr0 szv glue0
  have har_bd := rsn_arena_bd hok hw href; have hcl_le_mv := rsn_cur_level_le_mv hok hw
  let szNat := arenaClauseSize vs.arena rsn.toNat
  have hsz_lt32 : szNat < 2 ^ 32 := rsn_sz_lt32 hok hw href
  have hszv_nat : szv.toNat = szNat := bv32_ofNat_toNat hsz_lt32
  let St1 := BitVec 64 × BitVec 32 × List (BitVec 32) × List (BitVec 32)
  unfold rsnGlueLoopsAst
  refine wp_while_break_state (β := St1) (α := St1)
    (fun st => (st.1, st.2.1, ()))
    (fun st mb => RsnGlueLpInv h vs hp ext R glue0 szNat false st.1 st.2.1 st.2.2.1 st.2.2.2 mb)
    (fun st => (st.1, st.2.1, ())) (fun st => szNat - st.2.1.toNat)
    (fun st ml => RsnGlueLpInv h vs hp ext R glue0 szNat true st.1 st.2.1 st.2.2.1 st.2.2.2 ml)
    ?_ ?_ ?_
  · intro _ st mb hst
    rcases st with ⟨ng, _, ftrl1, mclr1⟩; rcases hst with ⟨_, hgl, hmb⟩
    dsimp only [Blocks.get]; exact rsn_unmark_loops_wp hok hw href hgl hmb hJ
  · intro _ _ st ml hB hL hst
    rcases st with ⟨ng, k, ftrl1, mclr1⟩; rcases hst with ⟨⟨_, hng_lt⟩, hgl, hml⟩
    dsimp only [Blocks.get]
    refine rsn_jnz_ult (va := k) (vb := szv) rfl rfl (fun hk_lt_sv => ?_) (fun _ =>
      head_wp_jump rfl rfl (hB (ng, k, ftrl1, mclr1) ml ⟨trivial, hgl, hml⟩))
    have hk_lt : k.toNat < szNat := hszv_nat ▸ hk_lt_sv
    have hk_bd : rsn.toNat + 3 + k.toNat < vs.arena.length := rsn_add3_k_lt hk_lt har_bd
    have hk1_bv : (k + 1#32).toNat = k.toNat + 1 :=
      bv32_add1_bv_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hk_lt) hsz_lt32)
    let StK := BitVec 64 × List (BitVec 32) × List (BitVec 32)
    let ContK : StK → Mem 64 → Prop := fun st m' =>
      st.1.toNat < glue0.toNat ∧ RsnGlueLoopInv h vs glue0 st.1 st.2.1 st.2.2 ∧
      RsnGlueMem h vs.arena vs.level st.2.1 st.2.2 (RsnGlueTail hp h ext vs R) m'
    refine head_wp_zext (va := rsn) rfl (by decide) <|
      head_wp_add (va := rsn.setWidth 64) (vb := 3#64) rfl rfl <|
      head_wp_zext (va := k) rfl (by decide) <|
      head_wp_add (va := rsn.setWidth 64 + 3#64) (vb := k.setWidth 64) rfl rfl <|
      head_wp_mul (va := rsn.setWidth 64 + 3#64 + k.setWidth 64) (vb := 4#64) rfl rfl <|
      head_wp_add (va := h.arena) (vb := (rsn.setWidth 64 + 3#64 + k.setWidth 64) * 4#64) rfl rfl <|
      wp_load_array (t := i32) (by decide) (rsn_addr_cr3_k h.arena rsn k) hk_bd hml <|
      head_wp_lshr_imm (va := vs.arena[rsn.toNat + 3 + k.toNat]'hk_bd) (c := 1) rfl (by decide) <|
      head_wp_zext (va := vs.arena[rsn.toNat + 3 + k.toNat]'hk_bd >>> (1 : Nat)) rfl (by decide) ?_
    unfold rsnGlueStepAst
    refine wp_join_state1 (α := StK) (fun st => st.1) ContK
      (fun _ st' m' hst' => head_wp_add (va := k) (vb := 1#32) rfl rfl <| head_wp_jump rfl rfl <|
        hL (st'.1, k + 1#32, st'.2.1, st'.2.2) m' (hk1_bv.symm ▸ rsn_sub_succ_lt hk_lt)
          ⟨⟨hk1_bv.symm ▸ Nat.succ_le_of_lt hk_lt, hst'.1⟩, hst'.2.1, hst'.2.2⟩)
      fun _ hJs => ?_
    refine rsn_jnz_ult (va := (vs.arena[rsn.toNat + 3 + k.toNat]'hk_bd >>> (1 : Nat)).setWidth 64)
      (vb := h.cur_vars) rfl rfl (fun hkv_raw => ?_)
      (fun _ => head_wp_jump rfl rfl (hJs (ng, ftrl1, mclr1) ml ⟨hng_lt, hgl, hml⟩))
    have hkv_eq : ((vs.arena[rsn.toNat + 3 + k.toNat]'hk_bd >>> (1 : Nat)).setWidth 64).toNat =
        (vs.arena[rsn.toNat + 3 + k.toNat]'hk_bd).toNat / 2 := by
      rw [bv32_setWidth64_toNat, bv32_shr1_toNat]
    have hkv : (vs.arena[rsn.toNat + 3 + k.toNat]'hk_bd).toNat / 2 < h.cur_vars.toNat :=
      hkv_eq ▸ hkv_raw
    have hkv_lvl : (vs.arena[rsn.toNat + 3 + k.toNat]'hk_bd).toNat / 2 < vs.level.length :=
      hok.level_len.symm ▸ Nat.lt_of_lt_of_le hkv hok.cur_vars_le
    let kl_bv := vs.level[(vs.arena[rsn.toNat + 3 + k.toNat]'hk_bd).toNat / 2]'hkv_lvl
    refine rsn_ld_ar64 hkv_eq hkv_lvl (sep_rot2 hml) <|
      head_wp_zext (va := kl_bv) rfl (by decide) ?_
    refine wp_join_state1 (α := StK) (fun st => st.1) ContK
      (fun _ st1 m1 hst1 => head_wp_jump rfl rfl (hJs st1 m1 hst1)) fun _ hJs1 =>
      rsn_jnz_ule (va := kl_bv.setWidth 64) (vb := h.cur_level) rfl rfl (fun hkl_raw => ?_)
        (fun _ => head_wp_jump rfl rfl (hJs1 (ng, ftrl1, mclr1) ml ⟨hng_lt, hgl, hml⟩))
    have hkl_le : kl_bv.toNat ≤ h.cur_level.toNat := bv32_setWidth64_toNat kl_bv ▸ hkl_raw
    have hfl_k : kl_bv.toNat < ftrl1.length :=
      hgl.1.symm ▸ Nat.lt_succ_of_le (Nat.le_trans hkl_le hcl_le_mv)
    have hfl_eq : ftrl1[kl_bv.toNat]'hfl_k = ftrl1[kl_bv.toNat]?.getD 0#32 := by
      rw [List.getElem?_eq_getElem hfl_k, Option.getD_some]
    refine rsn_ld_ar64 (bv32_setWidth64_toNat kl_bv) hfl_k (sep_rot3 hml) <|
      head_wp_and (va := ftrl1[kl_bv.toNat]'hfl_k) (vb := 2147483648#32) rfl rfl <|
      rsn_jnz_eq (va := ftrl1[kl_bv.toNat]'hfl_k &&& 2147483648#32) (vb := 0#32) rfl rfl
        (fun hfl0_raw => ?_)
        (fun _ => head_wp_jump rfl rfl (hJs1 (ng, ftrl1, mclr1) ml ⟨hng_lt, hgl, hml⟩))
    have hfl0 : (ftrl1[kl_bv.toNat]?.getD 0#32 &&& pwBinFlag) = 0#32 := hfl_eq ▸ hfl0_raw
    have hst :=
      rsn_glue_step hok hw hgl hng_lt (rsn_kl_pos_of_full hok hw hkv hkv_lvl) hkl_le hfl0
    have hng_mclr : ng.toNat < mclr1.length := hgl.2.1.symm ▸ hst.2.2.2.1
    have hf_set : ftrl1.set kl_bv.toNat (ftrl1[kl_bv.toNat]'hfl_k ||| 2147483648#32) =
        ftrl1.set kl_bv.toNat (ftrl1[kl_bv.toNat]?.getD 0#32 ||| pwBinFlag) := by rw [hfl_eq]; rfl
    have hm_set : mclr1.set ng.toNat ((kl_bv.setWidth 64).setWidth 32) =
        mclr1.set ng.toNat kl_bv := by rw [rsn_trunc32_zext64]
    unfold rsnGlueRmwAst
    exact head_wp_mul (va := kl_bv.setWidth 64) (vb := 4#64) rfl rfl <|
      head_wp_add (va := h.frame_trail) (vb := kl_bv.setWidth 64 * 4#64) rfl rfl <|
      rsn_ld_ar64 (bv32_setWidth64_toNat kl_bv) hfl_k (sep_rot3 hml) <|
      head_wp_or (va := ftrl1[kl_bv.toNat]'hfl_k) (vb := 2147483648#32) rfl rfl <|
      wp_store_array (t := i32) (by decide) (rsn_addr_u32 h.frame_trail kl_bv) hfl_k (sep_rot3 hml)
        fun _ hm1 =>
      head_wp_mul (va := ng) (vb := 4#64) rfl rfl <|
      head_wp_add (va := h.min_clr) (vb := ng * 4#64) rfl rfl <|
      head_wp_trunc (va := kl_bv.setWidth 64) rfl (by decide) <|
      wp_store_array (t := i32) (by decide) (rsn_addr_mul4 h.min_clr ng rfl) hng_mclr
        (sep_rot4 (sep_unrot3 hm1)) fun m2 hm2 =>
      head_wp_add (va := ng) (vb := 1#64) rfl rfl <|
      have hm2' : RsnGlueMem h vs.arena vs.level
          (ftrl1.set kl_bv.toNat (ftrl1[kl_bv.toNat]?.getD 0#32 ||| pwBinFlag))
          (mclr1.set ng.toNat kl_bv) (RsnGlueTail hp h ext vs R) m2 :=
        hm_set ▸ hf_set ▸ sep_unrot4 hm2
      rsn_jnz_uge (va := ng + 1#64) (vb := glue0) rfl rfl
        (fun _ => head_wp_jump rfl rfl (hB (ng + 1#64, k, _, _) m2 ⟨trivial, hst.2.2.2.2, hm2'⟩))
        (fun hlt => head_wp_jump rfl rfl (hJs1 (ng + 1#64, _, _) m2 ⟨hlt, hst.2.2.2.2, hm2'⟩))
  · intro _ _ _ hL
    exact head_wp_jump rfl rfl <| hL (0#64, 0#32, vs.frame_trail, vs.min_clr) m
      ⟨⟨Nat.zero_le _, Nat.lt_trans Nat.zero_lt_one hgl_gt1⟩,
        rsn_glue_init h vs glue0 hok.frame_trail_len hok.min_clr_len_arr, rsnMemR_to_glue hm⟩
private theorem rsn_red_block_wp {m : Mem 64} {J : Cont [i32]}
    (hRec : Γ.Has "kissat_record_glue_used" Spec.Tiers.recordGlueUsedSpec)
    (hm6 : M6Geom hp ext) (hok : AnalyzeRsnOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (href : rsn.toNat ∈ arenaClauseRefs h vs.arena)
    (hm : RsnMemR hp h ext vs.arena vs.level vs.frame_trail vs.min_clr vs.mark vs.tmp_lits
      vs.work_stk1 R m)
    (hJ : ∀ ext1 ar1 mclr1 hdr1 m1,
      RsnRedInv F0 F_cur cut hp h ext vs R ext1 ar1 mclr1 m1 → J (hdr1, ()) m1) :
    let hdr0 := arenaHdr vs.arena rsn.toNat
    let szv := BitVec.ofNat 32 (arenaClauseSize vs.arena rsn.toNat)
    wp Γ Q X (rsnRedBlockAst hp h.arena rsn hdr0 szv (J, ())) m := by
  intro hdr0 szv
  unfold rsnRedBlockAst
  refine head_wp_and (va := hdr0) (vb := 4194304#32) rfl rfl <|
    rsn_jnz_ne (va := hdr0 &&& 4194304#32) (vb := 0#32) rfl rfl (fun _ => ?_) (fun _ =>
      head_wp_jump rfl rfl <| hJ ext vs.arena vs.min_clr hdr0 m
        ⟨hm6, M6ExtW2aRel.refl ext, rsnArenaPres_refl hok hw, hm⟩)
  refine head_wp_and (va := hdr0) (vb := 524287#32) rfl rfl <|
    head_wp_zext (va := hdr0 &&& 524287#32) rfl (by decide) ?_
  unfold rsnRedJoinAst
  refine wp_join_state (ts := [i32, i64])
    (α := List (BitVec 32) × List (BitVec 32) × BitVec 32 × BitVec 64)
    (fun st => (st.2.2.1, st.2.2.2, ()))
    (fun st m_g => RsnGlueInv F0 F_cur cut hp h ext vs rsn R st.1 st.2.1 st.2.2.1 st.2.2.2 m_g)
    ?_ ?_
  · intro _ st m_g hst
    rcases st with ⟨ar_g, mclr_g, hdr_g, glue_g⟩; rcases hst with ⟨hhdr_eq, _, hpres_g, hm_g⟩
    have hr0_g : rsn.toNat < ar_g.length := rsnArenaPres_r0_lt hok hpres_g href
    refine wp_join_state0 (α := List (BitVec 64)) (RsnProbeInv hp h ext vs ar_g mclr_g R) ?_ ?_
    · intro _ ext1 m_p hmp; rcases hmp with ⟨hm6_1, hwb1, hm_p⟩
      refine head_wp_lshr_imm (va := hdr_g) (c := 27) rfl (by decide) <|
        head_wp_and (va := hdr_g >>> 27) (vb := 31#32) rfl rfl ?_
      refine wp_join0
        (fun m_u => ∃ ar_u, RsnRedInv F0 F_cur cut hp h ext vs R ext1 ar_u mclr_g m_u) ?_ ?_
      · intro _ m_u hm_u; rcases hm_u with ⟨ar_u, hred⟩
        exact head_wp_jump rfl rfl (hJ ext1 ar_u mclr_g hdr_g m_u hred)
      · intro _ hJ3
        refine rsn_jnz_ugt (va := 31#32) (vb := (hdr_g >>> 27) &&& 31#32) rfl rfl (fun _ => ?_)
          (fun _ => head_wp_jump rfl rfl (hJ3 m_p ⟨ar_g, hm6_1, hwb1, hpres_g, hm_p⟩))
        unfold rsnRedUsageAst
        exact head_wp_zext (va := rsn) rfl (by decide) <|
          head_wp_mul (va := rsn.setWidth 64) (vb := 4#64) rfl rfl <|
          head_wp_add (va := h.arena) (vb := rsn.setWidth 64 * 4#64) rfl rfl <|
          head_wp_and (va := hdr_g) (vb := 0x07FFFFFF#32) rfl rfl <|
          head_wp_shl_imm (va := 31#32) (c := 27) rfl (by decide) <|
          head_wp_or (va := hdr_g &&& 0x07FFFFFF#32) (vb := 31#32 <<< 27) rfl rfl <|
          wp_store_array (t := i32) (by decide) (rsn_addr_u32 h.arena rsn) hr0_g (sep_rot3 hm_p)
            fun m_s hm_s => head_wp_jump rfl rfl <|
          hJ3 m_s ⟨_, hm6_1, hwb1, rsnArenaPres_upd_usage hok hpres_g href hhdr_eq, sep_unrot3 hm_s⟩
    · intro _ hJ2
      refine rsn_ld_hdr (by decide) (FullHdr.slice_probing h) hm_g <|
        rsn_jnz_eq (va := h.probing) (vb := 0#64) rfl rfl (fun _ => ?_)
          (fun _ => head_wp_jump rfl rfl (hJ2 ext m_g ⟨hm6, M6ExtW2aRel.refl ext, hm_g⟩))
      exact head_wp_call rfl (hRec _ m_g _ X ⟨h, ext, _, hm6, sep_assoc_l hm_g,
        fun ext1 m1 hm6_1 hi1 hwb1 hm1 => head_wp_jump rfl rfl <|
          hJ2 ext1 m1 ⟨hm6_1, fun h0 => ⟨hi1, hwb1 h0⟩, sep_assoc_r hm1⟩⟩)
  · intro _ hJ1
    have hgl_lt : ((hdr0 &&& phGlueMask).setWidth 64).toNat < 2 ^ 19 := by
      rw [bv32_setWidth64_toNat]; exact bv32_and_glue19_lt hdr0
    refine rsn_jnz_ugt (va := (hdr0 &&& 524287#32).setWidth 64) (vb := 1#64) rfl rfl
      (fun hgl1 =>
        rsn_ld_hdr (by decide) (FullHdr.slice_level h) hm <|
        rsn_ld_hdr (by decide) (FullHdr.slice_frame_trail h) hm <|
        rsn_ld_hdr (by decide) (FullHdr.slice_min_clr h) hm <|
        rsn_ld_hdr (by decide) (FullHdr.slice_cur_vars h) hm <|
        rsn_ld_hdr (by decide) (FullHdr.slice_cur_level h) hm <|
        rsn_glue_loops_wp hok hw href hm hgl1 fun ar_g mclr_g hdr_g glue_g m_g hg =>
          hJ1 (ar_g, mclr_g, hdr_g, glue_g) m_g hg)
      (fun _ => head_wp_jump rfl rfl <|
        hJ1 (vs.arena, vs.min_clr, hdr0, (hdr0 &&& 524287#32).setWidth 64) m
          ⟨rfl, hgl_lt, rsnArenaPres_refl hok hw, hm⟩)

/-! ## 3. Main Literal-Scan Loop & Unmarked-Literal Handler -/

private theorem rsn_lit_unmarked_wp {szNat i mclF tcF tlF : Nat} {antF resF : BitVec 64}
    {ext1 : List (BitVec 64)} {ar1 mclr1 tmpF ws1F : List (BitVec 32)} {mrkF : List (BitVec 8)}
    {skip_var l_bv vlvl pVar : BitVec 32} {J2 : Cont [i64, i64, i64, i64]} {mF : Mem 64}
    (hctx : RsnLitCtx F0 F_cur cut hp h ext ext1 vs ar1 mclr1 R rsn skip_var Q)
    (hinv : RsnLitLoopInv h vs rsn skip_var szNat i mrkF tmpF ws1F mclF tcF tlF antF resF)
    (hsz_eq : szNat = arenaClauseSize vs.arena rsn.toNat) (hi_lt : i < szNat)
    (har_bd0 : rsn.toNat + 3 + szNat ≤ vs.arena.length)
    (hl_src : vs.arena[rsn.toNat + 3 + i]? = some l_bv)
    (hcv : l_bv.toNat / 2 < h.cur_vars.toNat) (hpVar : pVar = BitVec.ofNat 32 (l_bv.toNat / 2))
    (hv_sk : l_bv.toNat / 2 ≠ skip_var.toNat) (hmrk0 : mrkF[l_bv.toNat / 2]?.getD 0#8 = 0#8)
    (hv_lvl : l_bv.toNat / 2 < vs.level.length) (hvl_eq : vs.level[l_bv.toNat / 2]'hv_lvl = vlvl)
    (hvl_pos : 0 < vlvl.toNat) (hvl_le : vlvl.toNat ≤ h.cur_level.toNat)
    (hm2 : RsnLitMem h ar1 vs.level (mrkF.set (l_bv.toNat / 2) 1#8) tmpF ws1F
      (RsnLitTail hp h ext1 vs mclr1 R) mF)
    (hJ2 : ∀ mrk' tmp' ws1' mcl' tc' tl' res' m',
      RsnLitInv h vs hp ext1 ar1 mclr1 R rsn skip_var szNat
        (i + 1) mrk' tmp' ws1' mcl' tc' tl' (antF + 1#64) res' m' →
      J2 (res', BitVec.ofNat 64 mcl', BitVec.ofNat 64 tc', BitVec.ofNat 64 tl', ()) m') :
    wp Γ Q X (rsnLitUnmarkedAst hp h.tmp_lits h.work_stk1 h.cur_vars (antF + 1#64) resF
      (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF) (BitVec.ofNat 64 tlF)
      (h.cur_level.setWidth 32) l_bv vlvl pVar J2) mF := by
  subst hsz_eq
  have hok := hctx.2.1.1; have hcl32 := rsnLitCtx_cl32 hctx
  let mrk2 := mrkF.set (l_bv.toNat / 2) 1#8
  let ws1_2 := ws1F.set mclF (BitVec.ofNat 32 (l_bv.toNat / 2))
  have hpush := anaMarksCov_push
    (h := anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF)
      (BitVec.ofNat 64 tlF) antF resF)
    hok.max_vars_lt hok.cur_vars_le hinv.mrk_len hinv.ws1_len hinv.cov hcv hmrk0
    (by decide : (1#8 : BitVec 8) ≠ 0#8)
  have hmcl_lt : mclF < h.cur_vars.toNat := by
    have h1 := hpush.1
    rw [anaLitHdr_min_clr_len, bv64_ofNat_toNat hinv.mcl_lt64, anaLitHdr_cur_vars] at h1
    exact h1
  have hws1_mcl : mclF < ws1F.length :=
    hinv.ws1_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hmcl_lt hok.cur_vars_le)
      (Nat.le_mul_of_pos_left _ (by decide))
  unfold rsnLitUnmarkedAst
  refine wp_join_state1 (t := i64) (α := Unit) (fun _ => BitVec.ofNat 64 (mclF + 1))
    (fun _ m' => RsnLitMem h ar1 vs.level mrk2 tmpF ws1_2 (RsnLitTail hp h ext1 vs mclr1 R) m')
    ?_ ?_
  · intro _ _ mk hmk
    refine head_wp_add (va := resF) (vb := 1#64) rfl rfl ?_
    refine wp_join_state (ts := [i64, i64]) (α := List (BitVec 32) × Nat × Nat)
      (fun st => (BitVec.ofNat 64 st.2.1, BitVec.ofNat 64 st.2.2, ()))
      (fun st mt => RsnLitInv h vs hp ext1 ar1 mclr1 R rsn skip_var
        (arenaClauseSize vs.arena rsn.toNat) (i + 1) mrk2 st.1 ws1_2 (mclF + 1) st.2.1 st.2.2
        (antF + 1#64) (resF + 1#64) mt)
      (fun _ st mt hst4 =>
        head_wp_jump rfl rfl (hJ2 mrk2 st.1 ws1_2 (mclF + 1) st.2.1 st.2.2 (resF + 1#64) mt hst4))
      fun _ hJ4 => ?_
    have hvl_pos' : 0 < (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat := by
      rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some, hvl_eq]; exact hvl_pos
    refine rsn_jnz_eq (va := vlvl) (vb := h.cur_level.setWidth 32) rfl rfl
      (fun hcur_eq => ?_) (fun hcur_ne => ?_)
    · have hcur : vlvl.toNat = h.cur_level.toNat := by
        have hto := congrArg BitVec.toNat hcur_eq; rwa [bv64_setWidth32_toNat hcl32] at hto
      have hvl_eq' : (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat := by
        rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some, hvl_eq]; exact hcur
      have hsc := rsn_lit_loop_step_cur_lvl hok hctx.2.1.2.2 hinv hi_lt hl_src rfl
        har_bd0 hcv hv_sk hmrk0 hvl_eq' hvl_pos'
      exact head_wp_add (va := BitVec.ofNat 64 tcF) (vb := 1#64) rfl rfl <|
        head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [rsn_bv_ofNat_add1 tcF]) <|
        hJ4 (tmpF, tcF + 1, tlF) mk ⟨hsc.2.2.2.2.2, hmk⟩
    · have hcur : vlvl.toNat ≠ h.cur_level.toNat := fun heq => hcur_ne <|
        BitVec.eq_of_toNat_eq (by rw [bv64_setWidth32_toNat hcl32]; exact heq)
      have hvl_lt' : (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat := by
        rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some, hvl_eq]
        exact Nat.lt_of_le_of_ne hvl_le hcur
      refine rsn_jnz_uge (va := BitVec.ofNat 64 tlF) (vb := h.cur_vars) rfl rfl
        (fun _ => ?_) (fun htl_raw => ?_)
      · refine rsn_store5_ret (sep_rot6 hmk) fun _ hm' => ?_
        have hhd_eq : (anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF)
            (BitVec.ofNat 64 tlF) antF resF).set_min_clr_len
            ((anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF)
              (BitVec.ofNat 64 tlF) antF resF).min_clr_len + 1#64) =
            anaLitHdr h (BitVec.ofNat 64 (mclF + 1)) (BitVec.ofNat 64 tcF)
              (BitVec.ofNat 64 tlF) antF resF := by
          rw [anaLitHdr_set_min_clr_len, anaLitHdr_min_clr_len, rsn_bv_ofNat_add1]
        have hws_eq : ws1F.set (anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF)
            (BitVec.ofNat 64 tlF) antF resF).min_clr_len.toNat
            (BitVec.ofNat 32 (l_bv.toNat / 2)) = ws1_2 := by
          rw [anaLitHdr_min_clr_len, bv64_ofNat_toNat hinv.mcl_lt64]
        exact rsnLitCtx_unm_fail_post hctx hinv hi_lt har_bd0 hl_src hcv hv_sk hmrk0
          hvl_pos' hvl_lt' hmcl_lt (anaMarksCov_anaLitHdr_frame (hws_eq ▸ hhd_eq ▸ hpush.2)) hm'
      · have htl_lt : tlF < h.cur_vars.toNat := bv64_ofNat_toNat hinv.tl_lt64 ▸ htl_raw
        have hlow := rsn_lit_loop_step_low_lvl hok hinv hi_lt hl_src rfl har_bd0
          hcv hv_sk hmrk0 hvl_pos' hvl_lt' htl_lt
        exact rsn_st_ar64 (bv64_ofNat_toNat hinv.tl_lt64) rfl hlow.2.2.2.1 (sep_rot4 hmk)
          fun m' hm' => head_wp_add (va := BitVec.ofNat 64 tlF) (vb := 1#64) rfl rfl <|
            head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [rsn_bv_ofNat_add1 tlF]) <|
            hJ4 (tmpF.set tlF l_bv, tcF, tlF + 1) m' ⟨hlow.2.2.2.2.2.2, sep_unrot4 hm'⟩
  · intro _ hJ3
    refine rsn_jnz_ult (va := BitVec.ofNat 64 mclF) (vb := h.cur_vars) rfl rfl (fun _ => ?_)
      (fun hge => absurd hmcl_lt (Nat.not_lt.mpr (bv64_ofNat_toNat hinv.mcl_lt64 ▸ hge)))
    exact rsn_st_ar64 (bv64_ofNat_toNat hinv.mcl_lt64) hpVar hws1_mcl (sep_rot5 hm2) fun m' hm' =>
      head_wp_add (va := BitVec.ofNat 64 mclF) (vb := 1#64) rfl rfl <|
      head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [rsn_bv_ofNat_add1 mclF]) <|
      hJ3 () m' (sep_unrot5 hm')
private theorem rsn_lit_skip_or_mark_wp {szNat i mclF tcF tlF : Nat} {antF resF : BitVec 64}
    {ext1 : List (BitVec 64)} {ar1 mclr1 tmpF ws1F : List (BitVec 32)} {mrkF : List (BitVec 8)}
    {skip_var l_bv vlvl pVar : BitVec 32} {J2 : Cont [i64, i64, i64, i64]} {mF : Mem 64}
    (hctx : RsnLitCtx F0 F_cur cut hp h ext ext1 vs ar1 mclr1 R rsn skip_var Q)
    (hinv : RsnLitLoopInv h vs rsn skip_var szNat i mrkF tmpF ws1F mclF tcF tlF antF resF)
    (hsz_eq : szNat = arenaClauseSize vs.arena rsn.toNat) (hi_lt : i < szNat)
    (har_bd0 : rsn.toNat + 3 + szNat ≤ vs.arena.length)
    (hl_src : vs.arena[rsn.toNat + 3 + i]? = some l_bv)
    (hfl_len : (arenaClauseLits vs.arena rsn.toNat).length = szNat)
    (hcv : l_bv.toNat / 2 < h.cur_vars.toNat) (hpVar : pVar = BitVec.ofNat 32 (l_bv.toNat / 2))
    (hv_lvl : l_bv.toNat / 2 < vs.level.length) (hvl_eq : vs.level[l_bv.toNat / 2]'hv_lvl = vlvl)
    (hvl_pos : 0 < vlvl.toNat) (hvl_le : vlvl.toNat ≤ h.cur_level.toNat)
    (hmF : RsnLitMem h ar1 vs.level mrkF tmpF ws1F (RsnLitTail hp h ext1 vs mclr1 R) mF)
    (hJ2 : ∀ mrk' tmp' ws1' mcl' tc' tl' res' m',
      RsnLitInv h vs hp ext1 ar1 mclr1 R rsn skip_var szNat
        (i + 1) mrk' tmp' ws1' mcl' tc' tl' (antF + 1#64) res' m' →
      J2 (res', BitVec.ofNat 64 mcl', BitVec.ofNat 64 tc', BitVec.ofNat 64 tl', ()) m') :
    wp Γ Q X (rsnLitCheckMarkAst hp h.mark h.tmp_lits h.work_stk1 h.cur_vars (antF + 1#64) resF
      (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF) (BitVec.ofNat 64 tlF)
      (h.cur_level.setWidth 32) l_bv vlvl pVar skip_var J2) mF := by
  have hv_eq_mrk : l_bv.toNat / 2 < mrkF.length :=
    hinv.mrk_len.symm ▸ Nat.lt_of_lt_of_le hcv hctx.2.1.1.cur_vars_le
  have hmrk_eq : mrkF[l_bv.toNat / 2]'hv_eq_mrk = mrkF[l_bv.toNat / 2]?.getD 0#8 := by
    rw [List.getElem?_eq_getElem hv_eq_mrk, Option.getD_some]
  have hvl_pos' : 0 < (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat := by
    rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some, hvl_eq]; exact hvl_pos
  have hvl_le' : (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat := by
    rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some, hvl_eq]; exact hvl_le
  have hpVar_toNat : pVar.toNat = l_bv.toNat / 2 := by
    rw [hpVar, bv32_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) l_bv.isLt)]
  unfold rsnLitCheckMarkAst
  refine rsn_jnz_ne (va := pVar) (vb := skip_var) rfl rfl (fun hne_bv => ?_) (fun heq_bv =>
    head_wp_jump rfl rfl <| hJ2 mrkF tmpF ws1F mclF tcF tlF resF mF
      ⟨rsn_lit_loop_step_skip_or_marked hinv hi_lt hl_src hfl_len har_bd0 hcv
        hvl_pos' hvl_le' (Or.inl (hpVar_toNat.symm.trans (congrArg BitVec.toNat heq_bv))), hmF⟩)
  have hv_sk : l_bv.toNat / 2 ≠ skip_var.toNat := fun heq =>
    hne_bv (BitVec.eq_of_toNat_eq (hpVar_toNat.trans heq))
  refine head_wp_zext (va := pVar) rfl (by decide) <|
    head_wp_add (va := h.mark) (vb := pVar.setWidth 64) rfl rfl <|
    wp_load_array (t := i8) (by decide) (hpVar_toNat ▸ rsn_addr_u8_u32 h.mark pVar) hv_eq_mrk
      (sep_rot3 hmF) <|
    head_wp_trunc_lit (v := 0#8) (by decide) rfl <|
    head_wp_zext (va := mrkF[l_bv.toNat / 2]'hv_eq_mrk) rfl (by decide) <|
    head_wp_zext_lit (v := 0#32) (by decide) rfl <|
    rsn_jnz_eq (va := (mrkF[l_bv.toNat / 2]'hv_eq_mrk).setWidth 32) (vb := 0#32) rfl rfl
      (fun hm0_raw => ?_) (fun hmnz_raw =>
      head_wp_jump rfl rfl <| hJ2 mrkF tmpF ws1F mclF tcF tlF resF mF
        ⟨rsn_lit_loop_step_skip_or_marked hinv hi_lt hl_src hfl_len har_bd0 hcv hvl_pos' hvl_le'
          (Or.inr (hmrk_eq ▸ mt (rsn_zext32_u8_eq_zero_iff _).mpr hmnz_raw)), hmF⟩)
  have hmrk0 : mrkF[l_bv.toNat / 2]?.getD 0#8 = 0#8 :=
    hmrk_eq ▸ (rsn_zext32_u8_eq_zero_iff _).mp hm0_raw
  exact head_wp_zext (va := pVar) rfl (by decide) <|
    head_wp_add (va := h.mark) (vb := pVar.setWidth 64) rfl rfl <|
    head_wp_trunc_lit (v := 1#8) (by decide) rfl <|
    wp_store_array (t := i8) (by decide) (hpVar_toNat ▸ rsn_addr_u8_u32 h.mark pVar) hv_eq_mrk
      (sep_rot3 hmF) fun m2 hm2 =>
    rsn_lit_unmarked_wp hctx hinv hsz_eq hi_lt har_bd0 hl_src hcv hpVar hv_sk hmrk0 hv_lvl hvl_eq
      hvl_pos hvl_le (sep_unrot3 hm2) hJ2
private theorem rsn_lit_loop_wp {ext1 : List (BitVec 64)} {ar1 mclr1 : List (BitVec 32)}
    {skip_var : BitVec 32} {m1 : Mem 64}
    (hctx : RsnLitCtx F0 F_cur cut hp h ext ext1 vs ar1 mclr1 R rsn skip_var Q)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (href : rsn.toNat ∈ arenaClauseRefs h vs.arena)
    (hm1 : RsnMemR hp h ext1 ar1 vs.level vs.frame_trail mclr1 vs.mark vs.tmp_lits
      vs.work_stk1 R m1) :
    let szv := BitVec.ofNat 32 (arenaClauseSize vs.arena rsn.toNat)
    wp Γ Q X (rsnLitLoopAst hp h.arena rsn skip_var szv) m1 := by
  intro szv
  have hok := hctx.2.1.1; have hcl32 := rsn_cur_level_lt32 hok hw
  let szNat := arenaClauseSize vs.arena rsn.toNat
  have hsz_lt32 : szNat < 2 ^ 32 := rsn_sz_lt32 hok hw href
  have hszv_nat : szv.toNat = szNat := bv32_ofNat_toNat hsz_lt32
  have har_bd0 : rsn.toNat + 3 + szNat ≤ vs.arena.length := rsn_arena_bd hok hw href
  have hlits := rsnLitCtx_lit_eq hctx href har_bd0
  have hfl_len : (arenaClauseLits vs.arena rsn.toNat).length = szNat :=
    arenaClauseLits_length har_bd0
  unfold rsnLitLoopAst
  refine rsn_ld_hdr (by decide) (FullHdr.slice_mark h) hm1 <|
    rsn_ld_hdr (by decide) (FullHdr.slice_level h) hm1 <|
    rsn_ld_hdr (by decide) (FullHdr.slice_tmp_lits h) hm1 <|
    rsn_ld_hdr (by decide) (FullHdr.slice_work_stk1 h) hm1 <|
    rsn_ld_hdr (by decide) (FullHdr.slice_cur_vars h) hm1 <|
    rsn_ld_hdr (by decide) (FullHdr.slice_cur_level h) hm1 <|
    head_wp_trunc (va := h.cur_level) rfl (by decide) <|
    rsn_ld_hdr (by decide) (FullHdr.slice_ant_sz h) hm1 <|
    rsn_ld_hdr (by decide) (FullHdr.slice_res_sz h) hm1 <|
    rsn_ld_hdr (by decide) (FullHdr.slice_min_clr_len h) hm1 <|
    rsn_ld_hdr (by decide) (FullHdr.slice_tmp_cnt h) hm1 <|
    rsn_ld_hdr (by decide) (FullHdr.slice_tmp_len h) hm1 <|
    head_wp_zext (va := rsn) rfl (by decide) <|
    head_wp_add (va := rsn.setWidth 64) (vb := 3#64) rfl rfl ?_
  unfold rsnLitBodyAst
  let LpSt := (Nat × BitVec 64 × BitVec 64) × (Nat × Nat × Nat) ×
    (List (BitVec 8) × List (BitVec 32) × List (BitVec 32))
  let C5St := (BitVec 64 × BitVec 64) × (Nat × Nat × Nat) ×
    (List (BitVec 8) × List (BitVec 32) × List (BitVec 32))
  let C4St := BitVec 64 × (Nat × Nat × Nat) ×
    (List (BitVec 8) × List (BitVec 32) × List (BitVec 32))
  refine wp_while_state (α := LpSt)
    (fun st => (st.1.2.1, st.1.2.2, BitVec.ofNat 64 st.2.1.1, BitVec.ofNat 64 st.2.1.2.1,
      BitVec.ofNat 64 st.2.1.2.2, BitVec.ofNat 32 st.1.1, ()))
    (fun st => szNat - st.1.1)
    (fun st m => RsnLitInv h vs hp ext1 ar1 mclr1 R rsn skip_var szNat
      st.1.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 st.2.1.1 st.2.1.2.1 st.2.1.2.2 st.1.2.1 st.1.2.2 m)
    ?_ ?_
  · intro _ hL
    exact head_wp_jump rfl (by
      dsimp only [vals, Arg.val]
      rw [rsn_bv64_ofNat_toNat_self, rsn_bv64_ofNat_toNat_self, rsn_bv64_ofNat_toNat_self]; rfl) <|
      hL ((0, h.ant_sz, h.res_sz), (h.min_clr_len.toNat, h.tmp_cnt.toNat, h.tmp_len.toNat),
        (vs.mark, vs.tmp_lits, vs.work_stk1)) m1
        ⟨rsn_lit_loop_init hok hctx.2.1.2.1, rsnMemR_to_lit hm1⟩
  · intro _ st mF hst ih
    have hinv := hst.1; have hmF := hst.2; dsimp only [Blocks.get]
    have hi_32 : (BitVec.ofNat 32 st.1.1).toNat = st.1.1 :=
      bv32_ofNat_toNat (Nat.lt_of_le_of_lt hinv.i_le hsz_lt32)
    refine rsn_jnz_ult (va := BitVec.ofNat 32 st.1.1) (vb := szv) rfl rfl
      (fun hi_raw => ?_) (fun hi_ge => ?_)
    · have hi_lt : st.1.1 < szNat := by rwa [hi_32, hszv_nat] at hi_raw
      have hk_bd1 : rsn.toNat + 3 + st.1.1 < ar1.length := rsn_add3_k_lt hi_lt hlits.1
      let l_bv := ar1[rsn.toNat + 3 + st.1.1]'hk_bd1
      have hl_src : vs.arena[rsn.toNat + 3 + st.1.1]? = some l_bv := by
        rw [← hlits.2 st.1.1 hi_lt, List.getElem?_eq_getElem hk_bd1]
      refine head_wp_zext (va := BitVec.ofNat 32 st.1.1) rfl (by decide) <|
        head_wp_add (va := rsn.setWidth 64 + 3#64)
          (vb := (BitVec.ofNat 32 st.1.1).setWidth 64) rfl rfl <|
        head_wp_mul (va := rsn.setWidth 64 + 3#64 + (BitVec.ofNat 32 st.1.1).setWidth 64)
          (vb := 4#64) rfl rfl <|
        head_wp_add (va := h.arena)
          (vb := (rsn.setWidth 64 + 3#64 + (BitVec.ofNat 32 st.1.1).setWidth 64) * 4#64) rfl rfl <|
        wp_load_array (t := i32) (by decide)
          ((rsn_addr_cr3_k h.arena rsn (BitVec.ofNat 32 st.1.1)).trans (by rw [hi_32]))
          hk_bd1 hmF <|
        head_wp_lshr_imm (va := l_bv) (c := 1) rfl (by decide) <|
        head_wp_zext (va := l_bv >>> (1 : Nat)) rfl (by decide) <|
        rsn_jnz_uge (va := (l_bv >>> (1 : Nat)).setWidth 64) (vb := h.cur_vars) rfl rfl
          (fun _ => rsn_store5_ret (sep_rot6 hmF) (fun _ hm' => rsnLitCtx_fail_post hctx hinv hm'))
          (fun hcv_raw => ?_)
      have hcv : l_bv.toNat / 2 < h.cur_vars.toNat := by
        rwa [bv32_setWidth64_toNat, bv32_shr1_toNat] at hcv_raw
      have hv_lvl : l_bv.toNat / 2 < vs.level.length :=
        hok.level_len.symm ▸ Nat.lt_of_lt_of_le hcv hok.cur_vars_le
      let vlvl := vs.level[(l_bv >>> (1 : Nat)).toNat]'(bv32_shr1_toNat l_bv ▸ hv_lvl)
      have hvl_eq : vs.level[l_bv.toNat / 2]'hv_lvl = vlvl := by
        dsimp only [vlvl]; simp only [bv32_shr1_toNat]
      refine rsn_ld_ar_u32 (bv32_shr1_toNat l_bv ▸ hv_lvl) (sep_rot2 hmF) ?_
      unfold rsnLitStepContAst
      refine wp_join_state (ts := [i64, i64, i64, i64, i64]) (α := C5St)
        (fun s => (s.1.1, s.1.2, BitVec.ofNat 64 s.2.1.1, BitVec.ofNat 64 s.2.1.2.1,
          BitVec.ofNat 64 s.2.1.2.2, ()))
        (fun s m' => RsnLitInv h vs hp ext1 ar1 mclr1 R rsn skip_var szNat (st.1.1 + 1)
          s.2.2.1 s.2.2.2.1 s.2.2.2.2 s.2.1.1 s.2.1.2.1 s.2.1.2.2 s.1.1 s.1.2 m')
        (fun _ s m' hst1 => head_wp_add (va := BitVec.ofNat 32 st.1.1) (vb := 1#32) rfl rfl <|
          head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [rsn_bv_ofNat_add1 st.1.1]) <|
          ih ((st.1.1 + 1, s.1.1, s.1.2), s.2.1, s.2.2) m' (rsn_sub_succ_lt hi_lt) hst1)
        fun _ hJ1 => ?_
      refine rsn_jnz_ne (va := vlvl) (vb := 0#32) rfl rfl (fun hvl_nz => ?_) (fun hvl0_bv =>
        head_wp_jump rfl rfl <| hJ1 (st.1.2, st.2.1, st.2.2) mF
          ⟨rsn_lit_loop_step_zero hinv hi_lt hl_src hfl_len har_bd0 hcv (by
            rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some, hvl_eq, hvl0_bv]; rfl), hmF⟩)
      have hvl_pos : 0 < vlvl.toNat :=
        Nat.pos_of_ne_zero fun h0 => hvl_nz (BitVec.eq_of_toNat_eq h0)
      refine rsn_jnz_ugt (va := vlvl) (vb := h.cur_level.setWidth 32) rfl rfl
        (fun _ => rsn_store5_ret (sep_rot6 hmF) (fun _ hm' => rsnLitCtx_fail_post hctx hinv hm'))
        (fun hvl_le_bv => ?_)
      have hvl_le : vlvl.toNat ≤ h.cur_level.toNat := bv64_setWidth32_toNat hcl32 ▸ hvl_le_bv
      exact head_wp_add (va := st.1.2.1) (vb := 1#64) rfl rfl <|
        wp_join_state (ts := [i64, i64, i64, i64]) (α := C4St)
          (fun s => (s.1, BitVec.ofNat 64 s.2.1.1, BitVec.ofNat 64 s.2.1.2.1,
            BitVec.ofNat 64 s.2.1.2.2, ()))
          (fun s m' => RsnLitInv h vs hp ext1 ar1 mclr1 R rsn skip_var szNat (st.1.1 + 1)
            s.2.2.1 s.2.2.2.1 s.2.2.2.2 s.2.1.1 s.2.1.2.1 s.2.1.2.2 (st.1.2.1 + 1#64) s.1 m')
          (fun _ s m' hst2 =>
            head_wp_jump rfl rfl (hJ1 ((st.1.2.1 + 1#64, s.1), s.2.1, s.2.2) m' hst2))
          fun _ hJ2 => rsn_lit_skip_or_mark_wp hctx hinv rfl hi_lt har_bd0 hl_src hfl_len
            hcv (rsn_lshr1_eq_ofNat l_bv) hv_lvl hvl_eq hvl_pos hvl_le hmF
            fun mrk' tmp' ws1' mcl' tc' tl' res' m' h' =>
              hJ2 (res', (mcl', tc', tl'), (mrk', tmp', ws1')) m' h'
    · have hi_eq : st.1.1 = szNat := Nat.le_antisymm hinv.i_le (by rwa [hi_32, hszv_nat] at hi_ge)
      exact rsn_store5_ret (sep_rot6 hmF) fun _ hm' =>
        rsnLitCtx_done_post hctx hinv hi_eq har_bd0 hm'

/-! ## 4. Large-Reason Join, Preamble & Top-Level `kissat_analyze_reason_wp` -/

private theorem rsn_large_wp {skip_var hdr0 szv : BitVec 32} {m : Mem 64}
    (hRec : Γ.Has "kissat_record_glue_used" Spec.Tiers.recordGlueUsedSpec)
    (hrsn_none : rsn ≠ 0xFFFFFFFF#32) (hbin0 : (rsn &&& pwBinFlag) = 0#32)
    (hm6 : M6Geom hp ext) (hok_ars : AnalyzeRsnOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcov0 : AnaMarksCov h vs.mark vs.work_stk1)
    (htc_fit : h.tmp_cnt.toNat + h.cur_vars.toNat + 1 < 2 ^ 64)
    (href : rsn.toNat ∈ arenaClauseRefs h vs.arena) (hhdr0 : hdr0 = arenaHdr vs.arena rsn.toNat)
    (hszv : szv = BitVec.ofNat 32 (arenaClauseSize vs.arena rsn.toNat))
    (hm : RsnMemR hp h ext vs.arena vs.level vs.frame_trail vs.min_clr vs.mark vs.tmp_lits
      vs.work_stk1 R m)
    (hQ : RsnPost F0 F_cur cut hp h ext vs R rsn skip_var Q) :
    wp Γ Q X (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun _ =>
        rsnLitLoopAst hp h.arena rsn skip_var szv) Blocks.nil) fun Js =>
      rsnRedBlockAst hp h.arena rsn hdr0 szv Js) m := by
  subst hhdr0; subst hszv
  refine wp_join_state (ts := [i32])
    (α := List (BitVec 64) × List (BitVec 32) × List (BitVec 32) × BitVec 32)
    (fun st => (st.2.2.2, ()))
    (fun st m1 => RsnRedInv F0 F_cur cut hp h ext vs R st.1 st.2.1 st.2.2.1 m1)
    (fun _ st m1 hst => rsn_lit_loop_wp
      ⟨⟨hrsn_none, hbin0, hst.1, hst.2.1⟩, ⟨hok_ars, hcov0, htc_fit⟩, ⟨hst.2.2.1, hQ⟩⟩
      hw href hst.2.2.2)
    (fun _ hJ => rsn_red_block_wp hRec hm6 hok_ars hw href hm fun ext1 ar1 mclr1 hdr1 m1 hred =>
      hJ (ext1, ar1, mclr1, hdr1) m1 hred)
private theorem rsn_preamble_wp {skip_var : BitVec 32} {m : Mem 64}
    {k : BitVec 64 → BitVec 32 → BitVec 32 → Expr Val Cont [.bool]}
    (hLit : Γ.Has "kissat_analyze_literal" analyzeLiteralSpec)
    (hm6 : M6Geom hp ext) (hok_ars : AnalyzeRsnOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcov0 : AnaMarksCov h vs.mark vs.work_stk1)
    (htc_fit : h.tmp_cnt.toNat + h.cur_vars.toNat + 1 < 2 ^ 64)
    (hrs_in : rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 →
      rsn.toNat ∈ arenaClauseRefs h vs.arena)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h analyzeRsnArrs vs ⋆ R) m)
    (hQ : RsnPost F0 F_cur cut hp h ext vs R rsn skip_var Q)
    (hk : rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 →
      rsn.toNat ∈ arenaClauseRefs h vs.arena → ∀ (hdr0 szv : BitVec 32),
      hdr0 = arenaHdr vs.arena rsn.toNat →
      szv = BitVec.ofNat 32 (arenaClauseSize vs.arena rsn.toNat) →
      RsnMemR hp h ext vs.arena vs.level vs.frame_trail vs.min_clr vs.mark vs.tmp_lits
        vs.work_stk1 R m → wp Γ Q X (k h.arena hdr0 szv) m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var rsn, .imm 4294967295, ())) fun p1 =>
      .jnz (.var p1.fst) (.ret (.imm false, ()))
        (.let_ (Op.mk (.and i32) (.var rsn, .imm 2147483648, ())) fun p2 =>
        .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p2.fst, .imm 0, ())) fun p3 =>
        .jnz (.var p3.fst)
          (.let_ (Op.mk (.and i32) (.var rsn, .imm 2147483647, ())) fun p4 =>
          .call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_analyze_literal"
            (.var hp, .var p4.fst, .var skip_var, ()) fun p => .ret (.var p.fst, ()))
          (.let_ (Op.mk (.add i64) (.var hp, .imm 112, ())) fun p4 =>
          .load i64 (.var p4.fst) fun ld =>
          .let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun p5 =>
          .let_ (Op.mk (.add i64) (.var p5.fst, .imm 3, ())) fun p6 =>
          .let_ (Op.mk (.add i64) (.var hp, .imm 48, ())) fun p7 =>
          .load i64 (.var p7.fst) fun ld1 =>
          .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var p6.fst, .var ld1, ())) fun p8 =>
          .jnz (.var p8.fst) (.ret (.imm false, ()))
            (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun p9 =>
            .let_ (Op.mk (.mul i64) (.var p9.fst, .imm 4, ())) fun p10 =>
            .let_ (Op.mk (.add i64) (.var ld, .var p10.fst, ())) fun p11 =>
            .load i32 (.var p11.fst) fun ld2 =>
            .let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun p12 =>
            .let_ (Op.mk (.add i64) (.var p12.fst, .imm 2, ())) fun p13 =>
            .let_ (Op.mk (.mul i64) (.var p13.fst, .imm 4, ())) fun p14 =>
            .let_ (Op.mk (.add i64) (.var ld, .var p14.fst, ())) fun p15 =>
            .load i32 (.var p15.fst) fun ld3 =>
            .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var ld3, .imm 3, ())) fun p16 =>
            .jnz (.var p16.fst) (.ret (.imm false, ()))
              (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun p17 =>
              .let_ (Op.mk (.add i64) (.var p17.fst, .imm 3, ())) fun p18 =>
              .let_ (Op.mk (.zext 32 64) (.var ld3, ())) fun p19 =>
              .let_ (Op.mk (.add i64) (.var p18.fst, .var p19.fst, ())) fun p20 =>
              .let_ (Op.mk (.add i64) (.var hp, .imm 48, ())) fun p21 =>
              .load i64 (.var p21.fst) fun ld4 =>
              .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var p20.fst, .var ld4, ())) fun p22 =>
              .jnz (.var p22.fst) (.ret (.imm false, ())) (k ld ld2 ld3)))))) m := by
  refine rsn_jnz_eq (va := rsn) (vb := 0xFFFFFFFF#32) rfl rfl
    (fun _ => head_wp_ret rfl (rsn_ret_false hm6 hok_ars hw hcov0 hm hQ)) fun hrsn_none => ?_
  refine head_wp_and (va := rsn) (vb := pwBinFlag) rfl rfl <|
    rsn_jnz_ne (va := rsn &&& pwBinFlag) (vb := 0#32) rfl rfl (fun hbin => ?_) (fun hbin0 => ?_)
  · have hal_ok := analyzeRsnOk_to_anaLitOk hok_ars (rsn_cur_level_lt32 hok_ars hw)
    have htc_lt1 : h.tmp_cnt.toNat + 1 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right _ _) 1) htc_fit
    exact head_wp_and (va := rsn) (vb := pwLitMask) rfl rfl <| head_wp_call_ret rfl rfl <|
      hLit _ m _ X ⟨h, vs, _, hal_ok, hcov0, htc_lt1, rsn_bin_mem_in hm, fun ok mrk' tmp' ws1'
        tc' tl' mcl' ant' res' m' hal' hcov' htl_ge htl_le1 htl_cv' htc_ge hant' hres' htc_eq
        hmpres htpres hnewm hnewt hok hm' =>
        rsn_bin_post hrsn_none hbin hm6 hok_ars hw htc_fit ok mrk' tmp' ws1' tc' tl' mcl' ant'
          res' m' hal' hcov' htl_ge htl_le1 htl_cv' htc_ge hant' hres' htc_eq hmpres htpres
          hnewm hnewt hok (rsn_bin_mem_out rfl rfl rfl hm') hQ⟩
  · have href := hrs_in hrsn_none hbin0; have hwf := hw.arena.refs_wf rsn.toNat href
    have h0_lt : rsn.toNat < vs.arena.length :=
      rsn_lt_add3 (hok_ars.arena_len_arr.symm ▸ Nat.le_trans hwf.1 hok_ars.arena_len_le)
    have h2_lt : rsn.toNat + 2 < vs.arena.length :=
      rsn_add2_lt_add3 (hok_ars.arena_len_arr.symm ▸ Nat.le_trans hwf.1 hok_ars.arena_len_le)
    have hhar0 : vs.arena[rsn.toNat]'h0_lt = arenaHdr vs.arena rsn.toNat := by
      unfold arenaHdr; rw [List.getElem?_eq_getElem h0_lt, Option.getD_some]
    have har_sz : vs.arena[rsn.toNat + 2]'h2_lt = vs.arena[rsn.toNat + 2]?.getD 0#32 := by
      rw [List.getElem?_eq_getElem h2_lt, Option.getD_some]
    have har_sz_ofNat : vs.arena[rsn.toNat + 2]'h2_lt =
        BitVec.ofNat 32 (arenaClauseSize vs.arena rsn.toNat) :=
      BitVec.eq_of_toNat_eq (by rw [bv32_ofNat_toNat (rsn_sz_lt32 hok_ars hw href), har_sz]; rfl)
    have h3_le : (rsn.setWidth 64 + 3#64).toNat ≤ h.arena_len.toNat := by
      rw [bv64_add3_toNat (by
        rw [bv32_setWidth64_toNat]
        exact Nat.lt_trans (Nat.add_lt_add_right rsn.isLt 3) (by decide)),
        bv32_setWidth64_toNat]
      exact hwf.1
    have hsz3 : 3 ≤ (vs.arena[rsn.toNat + 2]'h2_lt).toNat := by rw [har_sz]; exact hwf.2.1
    have hbd_sum : (rsn.setWidth 64 + 3#64 + (vs.arena[rsn.toNat + 2]'h2_lt).setWidth 64).toNat ≤
        h.arena_len.toNat := by
      rw [bv64_add3_zext_toNat (by
        rw [bv32_setWidth64_toNat]
        exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right rsn.isLt 3)
          (vs.arena[rsn.toNat + 2]'h2_lt).isLt) (by decide)),
        bv32_setWidth64_toNat, har_sz]
      exact Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
    have hhm := rsnMemR_of_arrSet hm
    exact rsn_ld_hdr (by decide) (FullHdr.slice_arena h) hhm <|
      head_wp_zext (va := rsn) rfl (by decide) <|
      head_wp_add (va := rsn.setWidth 64) (vb := 3#64) rfl rfl <|
      rsn_ld_hdr (by decide) (FullHdr.slice_arena_len h) hhm <|
      rsn_jnz_ugt (va := rsn.setWidth 64 + 3#64) (vb := h.arena_len) rfl rfl
        (fun hgt => absurd hgt (Nat.not_lt_of_ge h3_le)) fun _ =>
      rsn_ld_ar_u32 h0_lt (sep_rot3 hhm) <|
      head_wp_zext (va := rsn) rfl (by decide) <|
      head_wp_add (va := rsn.setWidth 64) (vb := 2#64) rfl rfl <|
      head_wp_mul (va := rsn.setWidth 64 + 2#64) (vb := 4#64) rfl rfl <|
      head_wp_add (va := h.arena) (vb := (rsn.setWidth 64 + 2#64) * 4#64) rfl rfl <|
      wp_load_array (t := i32) (by decide) (rsn_addr_u32_add h.arena rsn 2) h2_lt (sep_rot3 hhm) <|
      rsn_jnz_ult (va := vs.arena[rsn.toNat + 2]'h2_lt) (vb := 3#32) rfl rfl
        (fun hlt3 => absurd hlt3 (Nat.not_lt_of_ge hsz3)) fun _ =>
      head_wp_zext (va := rsn) rfl (by decide) <|
      head_wp_add (va := rsn.setWidth 64) (vb := 3#64) rfl rfl <|
      head_wp_zext (va := vs.arena[rsn.toNat + 2]'h2_lt) rfl (by decide) <|
      head_wp_add (va := rsn.setWidth 64 + 3#64)
        (vb := (vs.arena[rsn.toNat + 2]'h2_lt).setWidth 64) rfl rfl <|
      rsn_ld_hdr (by decide) (FullHdr.slice_arena_len h) hhm <|
      rsn_jnz_ugt (va := rsn.setWidth 64 + 3#64 + (vs.arena[rsn.toNat + 2]'h2_lt).setWidth 64)
        (vb := h.arena_len) rfl rfl (fun hgt => absurd hgt (Nat.not_lt_of_ge hbd_sum)) fun _ =>
      hk hrsn_none hbin0 href _ _ hhar0 har_sz_ofNat hhm

end WpProofs

public theorem kissat_analyze_reason_wp (Γ : Env)
    (hLit : Γ.Has "kissat_analyze_literal" analyzeLiteralSpec)
    (hRec : Γ.Has "kissat_record_glue_used" Spec.Tiers.recordGlueUsedSpec) :
    ∀ a m Q X, analyzeReasonSpec a m Q X → Func.wp Γ kissat_analyze_reason_body a m Q X :=
  fun ⟨hp, rsn, skip_var, ⟨⟩⟩ _ _ _ h =>
  h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
  h.elim fun _ h => h.elim fun _ h => h.elim fun _ hpre =>
  FC.Ext.func_wp_eq rfl (rsn_preamble_wp (k := fun pAr hdr0 szv =>
      Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun _ =>
        rsnLitLoopAst hp pAr rsn skip_var szv) Blocks.nil) fun Js =>
        rsnRedBlockAst hp pAr rsn hdr0 szv Js)
    hLit hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.2.2.2.2.1 hpre.2.2.2.2.2.1
    hpre.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2
    fun hrsn_none hbin0 href _ _ hhar0 har_sz_ofNat hhm =>
      rsn_large_wp hRec hrsn_none hbin0 hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1
        hpre.2.2.2.2.1 href hhar0 har_sz_ofNat hhm hpre.2.2.2.2.2.2.2)

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
