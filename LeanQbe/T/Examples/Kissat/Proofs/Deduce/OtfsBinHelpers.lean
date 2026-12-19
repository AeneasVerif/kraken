/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Deduce
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Helper Lemmas & Tail WP for `kissat_binary_on_the_fly_strengthen`
(`Proofs.Deduce.OtfsBinHelpers`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce
open LeanQbe.T.Examples.Kissat.Src.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat`/`BitVec`, Separation & `FC.Head` Micro-Kit -/

private theorem ob_lt_add3 {r n : Nat} (h : r + 3 ≤ n) : r < n :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) h

private theorem ob_add2_lt_add3 {r n : Nat} (h : r + 3 ≤ n) : r + 2 < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) r) h

private theorem ob_add3_k_lt {a k s n : Nat} (hk : k < s) (h : a + 3 + s ≤ n) : a + 3 + k < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (a + 3)) h

private theorem ob_2cv_lt31 {cv mv : Nat} (hcv : cv ≤ mv) (hmv : mv < 2 * dimacsBound) :
    2 * cv < 2 ^ 31 - 1 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv)
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv (by decide : 0 < 2)) (by decide))

private theorem ob_bv32_neq_ff {x : BitVec 32} (h : x.toNat < 2 ^ 31 - 1) : x ≠ 0xFFFFFFFF#32 :=
  fun heq => Nat.not_lt.mpr (by decide : 2 ^ 31 - 1 ≤ (0xFFFFFFFF#32 : BitVec 32).toNat) (heq ▸ h)

private theorem ob_bv32_zext64_eq_ofNat (x : BitVec 32) :
    BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Common.bv32_setWidth64_toNat,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))])

private theorem ob_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  congr 1; rw [← Common.bv64_mul4_eq, Common.bv32_setWidth64_toNat]; rfl

private theorem ob_addr_u32_shr1 (base : BitVec 64) (x : BitVec 32) :
    base + (x >>> (1 : Nat)).setWidth 64 * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (x.toNat / 2)) := by
  rw [ob_addr_u32, bv32_shr1_toNat]

private theorem ob_addr_u32_add (base : BitVec 64) (idx : BitVec 32) (k : Nat) :
    base + (idx.setWidth 64 + BitVec.ofNat 64 k) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (idx.toNat + k)) := by
  congr 1
  change (idx.setWidth 64 + BitVec.ofNat 64 k) * 4#64 = BitVec.ofNat 64 (4 * (idx.toNat + k))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, ob_bv32_zext64_eq_ofNat, BitVec.mul_comm]

private theorem ob_addr_cr3_j (base : BitVec 64) (cref j : BitVec 32) :
    base + (cref.setWidth 64 + 3#64 + j.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (cref.toNat + 3 + j.toNat)) := by
  congr 1
  change (cref.setWidth 64 + 3#64 + j.setWidth 64) * 4#64 =
    BitVec.ofNat 64 (4 * (cref.toNat + 3 + j.toNat))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_add,
    ob_bv32_zext64_eq_ofNat cref, ob_bv32_zext64_eq_ofNat j, BitVec.mul_comm]

private theorem ob_list_set_congr {α : Type _} {xs : List α} {i j : Nat} {a b : α}
    (hij : i = j) (hab : a = b) : xs.set i a = xs.set j b := by
  subst hij hab; rfl

private theorem ob_sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rw [sep_assoc] at h; exact h

private theorem ob_sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := by rw [← sep_assoc] at h; exact h

private theorem ob_sep_left_comm (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem ob_sep_focus2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by
  rw [sep_comm A B, sep_assoc] at h; exact h

private theorem ob_sep_unfocus2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by
  rw [← sep_assoc, sep_comm B A] at h; exact h

private theorem ob_sep_carve_defrag_in {H D A L F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (D ⋆ A ⋆ L ⋆ F ⋆ G) ⋆ R) m) : (H ⋆ D ⋆ (A ⋆ L ⋆ F ⋆ G ⋆ R)) m := by
  simp only [sep_assoc] at h ⊢; exact h

private theorem ob_sep_carve_defrag_out {H D A L F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ D ⋆ (A ⋆ L ⋆ F ⋆ G ⋆ R)) m) : (H ⋆ (D ⋆ A ⋆ L ⋆ F ⋆ G) ⋆ R) m := by
  simp only [sep_assoc] at h ⊢; exact h

private theorem ob_sep_carve_unwatch_in {H U A L F W G R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (U ⋆ A ⋆ L ⋆ F ⋆ W ⋆ G) ⋆ R) m) : (H ⋆ U ⋆ (A ⋆ (L ⋆ F ⋆ W ⋆ G ⋆ R))) m := by
  simp only [sep_assoc] at h ⊢; exact h

private theorem ob_sep_u_focus_a {H U A T : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ U ⋆ (A ⋆ T)) m) : (A ⋆ ((H ⋆ U) ⋆ T)) m := by
  rw [← sep_assoc, sep_comm (H ⋆ U) A, sep_assoc] at h; exact h

private theorem ob_sep_pack_mid {H U A L F W G R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ U ⋆ (A ⋆ (L ⋆ F ⋆ W ⋆ G ⋆ R))) m) : (H ⋆ A ⋆ F ⋆ G ⋆ (U ⋆ L ⋆ W ⋆ R)) m := by
  simp only [sep_assoc] at h ⊢
  rw [ob_sep_left_comm W G, ob_sep_left_comm L F, ob_sep_left_comm L G,
    ob_sep_left_comm U A, ob_sep_left_comm U F, ob_sep_left_comm U G] at h; exact h

private theorem ob_sep_unpack_mid {H U A L F W G R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ (F ⋆ G ⋆ (U ⋆ L ⋆ W ⋆ R))) m) : (H ⋆ (U ⋆ A ⋆ L ⋆ F ⋆ W ⋆ G) ⋆ R) m := by
  simp only [sep_assoc] at h ⊢
  rw [ob_sep_left_comm G U, ob_sep_left_comm F U, ob_sep_left_comm A U,
    ob_sep_left_comm G L, ob_sep_left_comm F L, ob_sep_left_comm G W] at h; exact h

private theorem ob_sep_4_to_f {H A F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ F ⋆ G ⋆ R) m) : (F ⋆ (H ⋆ A ⋆ G ⋆ R)) m := by
  simp only [sep_assoc] at h ⊢; rw [ob_sep_left_comm A F, ob_sep_left_comm H F] at h; exact h

private theorem ob_sep_f_to_4 {H A F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ (H ⋆ A ⋆ G ⋆ R)) m) : (H ⋆ A ⋆ F ⋆ G ⋆ R) m := by
  simp only [sep_assoc] at h ⊢; rw [ob_sep_left_comm F H, ob_sep_left_comm F A] at h; exact h

private theorem ob_sep_4_to_fg {H A F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ F ⋆ G ⋆ R) m) : (H ⋆ F ⋆ G ⋆ (A ⋆ R)) m := by
  simp only [sep_assoc] at h ⊢; rw [ob_sep_left_comm A F, ob_sep_left_comm A G] at h; exact h

private theorem ob_sep_fg_to_a {H A F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ F ⋆ G ⋆ (A ⋆ R)) m) : (H ⋆ A ⋆ (F ⋆ G ⋆ R)) m := by
  simp only [sep_assoc] at h ⊢; rw [ob_sep_left_comm G A, ob_sep_left_comm F A] at h; exact h

section HeadComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem ob_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)

private theorem ob_st_hdr {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.fst) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem ob_ld_ar_u32 {base : BitVec 64} {xs : List (BitVec 32)} {idx : BitVec 32}
    {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hlt : idx.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.fst, .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.fst, ())) fun p2 =>
      .load i32 (.var p2.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ob_addr_u32 base idx) hlt hm hk

private theorem ob_ld_ar_u32_add {base : BitVec 64} {xs : List (BitVec 32)} {idx : BitVec 32}
    {off : Nat} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hlt : idx.toNat + off < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[idx.toNat + off]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p0 =>
      .let_ (Op.mk (.add i64) (.var p0.fst, .imm (BitVec.ofNat 64 off), ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var base, .var p2.fst, ())) fun p3 =>
      .load i32 (.var p3.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ob_addr_u32_add base idx off) hlt hm hk

private theorem ob_check_wspace2_wp {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {e₁ e₂ : Expr Val Cont rs} (hm : (Eq (h.At hp) ⋆ R) m)
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm 40, ())) fun p1 =>
      .load i64 (.var p1.fst) fun ld1 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 56, ())) fun p2 =>
      .load i64 (.var p2.fst) fun ld2 =>
      .let_ (Op.mk (.sub i64) (.var ld1, .var ld2, ())) fun p3 =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p3.fst, .imm 2, ())) fun p4 =>
      .jnz (.var p4.fst) e₁ e₂) m :=
  ob_ld_hdr (by decide) (FullHdr.slice_wcap h) hm <|
    ob_ld_hdr (by decide) (FullHdr.slice_wlen h) hm <|
    head_wp_sub rfl rfl <| head_wp_cmp_ult rfl rfl <|
    head_wp_jnz rfl (fun _ => hT) (fun _ => hF)

private theorem ob_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem ob_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem ob_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem ob_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

end HeadComb

/-! ## 1. `ArrSet` Carves & Pure `BitVec` / Watch / Literal Helpers -/

public theorem otfsBin_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h otfsBinArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.wsort vs.wsort ⋆
        array (t := i32) h.glue_used vs.glue_used) :=
  arrSet_unpack_otfsBin h vs

public theorem otfsBin_carve_defrag (h : FullHdr) (vs : ArrVals) :
    ArrSet h otfsBinArrs vs =
      (ArrSet h defragArrs vs ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.glue_used vs.glue_used) := by
  have hc := ArrSet.carve (h := h) (as := otfsBinArrs) (vs := vs) defragArrs
    defragArrs_sub_otfsBin otfsBinArrs_nodup defragArrs_nodup
  rw [hc, show otfsBinArrs.filter (· ∉ defragArrs) = [.arena, .level, .flags, .glue_used] from
    by decide]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

public theorem otfsBin_carve_unwatch (h : FullHdr) (vs : ArrVals) :
    ArrSet h otfsBinArrs vs =
      (ArrSet h unwatchArrs vs ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.glue_used vs.glue_used) := by
  have hc := ArrSet.carve (h := h) (as := otfsBinArrs) (vs := vs) unwatchArrs
    unwatchArrs_sub_otfsBin otfsBinArrs_nodup unwatchArrs_nodup
  rw [hc, show otfsBinArrs.filter (· ∉ unwatchArrs) =
      [.arena, .level, .flags, .wsort, .glue_used] from by decide]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

public theorem otfsBin_carve_arena (h : FullHdr) (vs : ArrVals) :
    ArrSet h otfsBinArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
        array (t := i32) h.glue_used vs.glue_used) :=
  otfsBin_arrSet_eq h vs

public theorem otfsBin_list_idx_congr {α : Type _} {xs : List α} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst h; rfl

public theorem otfsBin_bv32_shl1_toNat (x : BitVec 64) (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1#32 : BitVec 32).signExtend 64).toNat = 2 * x.toNat := by
  rw [show (1#32 : BitVec 32).signExtend 64 = 1#64 from rfl, Common.bv64_shl1_toNat h]

public theorem otfsBin_bv32_shl1_add1_toNat (x : BitVec 64) (h : 2 * x.toNat + 1 < 2 ^ 64) :
    ((x <<< (1#32 : BitVec 32).signExtend 64) + 1#64).toNat = 2 * x.toNat + 1 := by
  rw [BitVec.toNat_add, otfsBin_bv32_shl1_toNat x (Nat.lt_of_succ_lt h),
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem otfsBin_binMask_props {l : BitVec 32} (hlt : l.toNat < 2 ^ 31 - 1) :
    let b := (l &&& pwLitMask) ||| pwBinFlag
    b ≠ 0xFFFFFFFF#32 ∧ (b &&& pwBinFlag) ≠ 0#32 ∧ (b &&& pwLitMask).toNat = l.toNat := by
  have hl31 : l.toNat < 2 ^ 31 := Nat.lt_trans hlt (by decide)
  have hl_and : l &&& pwLitMask = l := Common.bv32_and_7fffffff_of_lt hl31
  have hb_and : ((l &&& pwLitMask) ||| pwBinFlag) &&& pwLitMask = l := by
    rw [hl_and]; exact bv32_or_highbit_and_7fffffff hl31
  refine ⟨fun heq => ?_, fun heq => ?_, congrArg BitVec.toNat hb_and⟩
  · have ht := congrArg (fun x => (x &&& pwLitMask).toNat) heq
    rw [hb_and] at ht; exact Nat.ne_of_lt hlt ht
  · have h31 := congrArg (·[31]) heq
    have hpw : pwBinFlag[31] = true := by
      rw [BitVec.getElem_eq_testBit_toNat, show (pwBinFlag : BitVec 32).toNat = 2 ^ 31 from rfl,
        Nat.testBit_two_pow_self]
    rw [BitVec.getElem_and, BitVec.getElem_or, hpw, Bool.or_true, Bool.true_and,
      BitVec.getElem_zero] at h31
    cases h31

public theorem otfsBin_watchSlice_tail {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {lit p len : Nat}
    (hs : SparseWatchSliceOk F_cur h ar wstk lit p len) (hlen : 0 < len) :
    (∃ w0, wstk[p]? = some w0 ∧ (w0 &&& pwBinFlag) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
      (w0 &&& pwLitMask).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& pwLitMask).toNat]) ∧
      SparseWatchSliceOk F_cur h ar wstk lit (p + 1) (len - 1)) ∨
    (2 ≤ len ∧ ∃ w0 cr, wstk[p]? = some w0 ∧ wstk[p + 1]? = some cr ∧
      (w0 &&& pwBinFlag) = 0#32 ∧ cr.toNat < 0x80000000 ∧
      cr.toNat ∈ arenaClauseRefs h ar ∧
      SparseWatchSliceOk F_cur h ar wstk lit (p + 2) (len - 2)) := by
  cases hs with
  | empty => exact absurd hlen (Nat.not_lt_zero _)
  | bin hp hflag hne hlt hent hrest =>
    exact Or.inl ⟨_, hp, hflag, hne, hlt, hent, Nat.add_sub_cancel _ 1 ▸ hrest⟩
  | large hp hp1 hflag hlt href hrest =>
    exact Or.inr ⟨Nat.le_add_left 2 _, _, _, hp, hp1, hflag, hlt, href,
      Nat.add_sub_cancel _ 2 ▸ hrest⟩

public theorem otfsBin_sz_lits_info {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} {cref : BitVec 32}
    (hok : OtfsBinOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false) :
    let old_sz := arenaClauseSize vs.arena cref.toNat
    cref.toNat + 3 + old_sz ≤ vs.arena.length ∧
    cref.toNat + 2 < vs.arena.length ∧
    (∀ hbd2 : cref.toNat + 2 < vs.arena.length,
      vs.arena[cref.toNat + 2]'hbd2 = BitVec.ofNat 32 old_sz) ∧
    (∀ j (_hj : j < old_sz) (hbj : cref.toNat + 3 + j < vs.arena.length),
      let ot := vs.arena[cref.toNat + 3 + j]'hbj
      ot.toNat ∈ arenaClauseLits vs.arena cref.toNat ∧ ot.toNat < 2 * h.cur_vars.toNat ∧
      ot ≠ 0xFFFFFFFF#32) := by
  have hwf := hw.arena.refs_wf cref.toNat hcref
  have hfit : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length :=
    hok.arena_len_arr.symm ▸ Nat.le_trans (Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hok.arena_len_le
  have hbd2 : cref.toNat + 2 < vs.arena.length :=
    ob_add2_lt_add3 (hok.arena_len_arr.symm ▸ Nat.le_trans hwf.1 hok.arena_len_le)
  have h2cv_lt : 2 * h.cur_vars.toNat < 2 ^ 31 - 1 := ob_2cv_lt31 hok.cur_vars_le hok.max_vars_lt
  refine ⟨hfit, hbd2, fun hbd2' => ?_, fun j hj hbj => ?_⟩
  · apply BitVec.eq_of_toNat_eq
    unfold arenaClauseSize
    rw [bv32_ofNat_toNat (vs.arena[cref.toNat + 2]?.getD 0#32).isLt,
      List.getElem?_eq_getElem hbd2', Option.getD_some]
  · have hmem : (vs.arena[cref.toNat + 3 + j]'hbj).toNat ∈
        arenaClauseLits vs.arena cref.toNat := by
      unfold arenaClauseLits; rw [List.mem_map]
      refine ⟨vs.arena[cref.toNat + 3 + j]'hbj, ?_, rfl⟩
      rw [List.mem_take_iff_getElem]
      refine ⟨j, ?_, by simp only [List.getElem_drop]⟩
      rw [List.length_drop]
      exact Nat.lt_min.mpr ⟨hj, Nat.lt_sub_of_add_lt (Nat.add_comm j _ ▸ hbj)⟩
    have hlt := hw.arena.lits_lt cref.toNat hcref hng _ hmem
    exact ⟨hmem, hlt, ob_bv32_neq_ff (Nat.lt_trans hlt h2cv_lt)⟩

private theorem nodup_map_getElem_inj {α β : Type} (f : α → β) :
    ∀ {xs : List α} {j1 j2 : Nat} (h1 : j1 < xs.length) (h2 : j2 < xs.length),
      (xs.map f).Nodup → f (xs[j1]'h1) = f (xs[j2]'h2) → j1 = j2
  | [], _, _, h1, _, _, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, 0, 0, _, _, _, _ => rfl
  | _ :: xs, 0, j2 + 1, _, h2, hnd, heq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    exact absurd (List.mem_map.mpr ⟨xs[j2]'(Nat.lt_of_succ_lt_succ h2),
      List.getElem_mem .., heq.symm⟩) hnd.1
  | _ :: xs, j1 + 1, 0, h1, _, hnd, heq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    exact absurd (List.mem_map.mpr ⟨xs[j1]'(Nat.lt_of_succ_lt_succ h1),
      List.getElem_mem .., heq⟩) hnd.1
  | _ :: xs, j1 + 1, j2 + 1, h1, h2, hnd, heq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    exact congrArg Nat.succ (nodup_map_getElem_inj f (Nat.lt_of_succ_lt_succ h1)
      (Nat.lt_of_succ_lt_succ h2) hnd.2 heq)

public theorem otfsBin_lits_nodup {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} {cref : BitVec 32}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hsz_lt_ar : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length) :
    ∀ j1 j2 (h1 : j1 < arenaClauseSize vs.arena cref.toNat)
      (h2 : j2 < arenaClauseSize vs.arena cref.toNat), j1 ≠ j2 →
      vs.arena[cref.toNat + 3 + j1]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 _) hsz_lt_ar) ≠
      vs.arena[cref.toNat + 3 + j2]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 _) hsz_lt_ar) := by
  intro j1 j2 h1 h2 hne heq
  let old_sz := arenaClauseSize vs.arena cref.toNat
  let raw := (vs.arena.drop (cref.toNat + 3)).take old_sz
  have hraw_len : raw.length = old_sz := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hsz_lt_ar)]
  have hnd_raw : (raw.map fun l : BitVec 32 => l.toNat / 2).Nodup := by
    simpa [arenaClauseLits, raw, List.map_map, Function.comp_def] using
      hw.arena_nodup cref.toNat hcref hng
  have hraw_eq : ∀ j (hj : j < old_sz),
      raw[j]'(hraw_len ▸ hj) = vs.arena[cref.toNat + 3 + j]'(ob_add3_k_lt hj hsz_lt_ar) :=
    fun j hj => by simp only [raw, List.getElem_take, List.getElem_drop]
  exact hne (nodup_map_getElem_inj (fun l : BitVec 32 => l.toNat / 2)
    (hraw_len ▸ h1) (hraw_len ▸ h2) hnd_raw (by rw [hraw_eq j1 h1, hraw_eq j2 h2, heq]))

public theorem otfsBin_nonactive_on_trail {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx_u : Nat} {h : FullHdr} {vs : ArrVals} {cref uip : BitVec 32}
    (hok : OtfsBinOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hiu_cut : idx_u < cut) (hiu_te : idx_u < h.trail_end.toNat)
    (ht_u : (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat)
    (hr_u : vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref)
    (hlev_u : (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena) :
    ∀ idx < h.trail_end.toNat,
      (idx < min cut idx_u ∨
        (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat <
          h.cur_level.toNat) →
      let rsn := vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat ≠ cref.toNat := by
  have hcref_lt : cref.toNat < 2 ^ 31 - 1 :=
    Nat.lt_trans (ob_lt_add3 (hw.arena.refs_wf cref.toNat hcref).1)
      (Nat.lt_of_le_of_lt hok.arena_len_le
        (Nat.lt_trans hok.arena_cap_lt (by decide : 2 * dimacsBound < 2 ^ 31 - 1)))
  have hcref_ne : cref ≠ 0xFFFFFFFF#32 := ob_bv32_neq_ff hcref_lt
  have hcref_lg : (cref &&& pwBinFlag) = 0#32 :=
    (bv32_lt_highbit_iff cref).mp (Nat.lt_trans hcref_lt (by decide))
  have hmem_u : uip.toNat ∈ arenaClauseLits vs.arena cref.toNat := by
    have hm := hw.reason_lit_mem_cut idx_u hiu_cut
    dsimp only at hm; rw [ht_u, hr_u] at hm; exact hm hcref_ne hcref_lg
  intro idx hidx hc rsn hne hlg heq
  have hcheck : (rsn.toNat ∈ arenaClauseRefs h vs.arena ∧
      arenaClauseGarb vs.arena rsn.toNat = false ∧
      ∀ q ∈ arenaClauseLits vs.arena rsn.toNat,
        q = (vs.trail[idx]?.getD 0#32).toNat ∨
        (vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8 ∨
        ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
          (vs.level[q / 2]?.getD 0#32).toNat ≤
            (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat) → False := by
    intro ⟨_, _, hl_inv⟩
    rw [heq] at hl_inv
    rcases hl_inv uip.toNat hmem_u with h1 | ⟨_, hff⟩ | ⟨m, hm, hmeq, hle_lvl⟩
    · have hieq := hw.trail_vars_nodup idx idx_u hidx hiu_te (by rw [← h1, ht_u])
      rcases hc with hlt | hlow
      · have hiu : idx < idx_u := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
        rw [hieq] at hiu; exact Nat.lt_irrefl _ hiu
      · rw [hieq, ht_u, hlev_u] at hlow; exact Nat.lt_irrefl _ hlow
    · have htu_val := hw.trail_vals_true idx_u hiu_te
      rw [ht_u] at htu_val; rw [htu_val] at hff; cases hff
    · have hm_eq := hw.trail_vars_nodup m idx_u (Nat.lt_trans hm hidx) hiu_te
        (by rw [hmeq, nat_xor1_div2, ht_u])
      rcases hc with hlt | hlow
      · exact Nat.lt_irrefl idx_u
          (Nat.lt_trans (hm_eq ▸ hm) (Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)))
      · rw [hlev_u] at hle_lvl; exact Nat.not_lt.mpr hle_lvl hlow
  rcases hc with hlt | hlow
  · have hri := hw.reason_inv_cut idx (Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)) hne
    dsimp only at hri; rw [ite_eq_right (fun h => h hlg)] at hri; exact hcheck hri
  · have hri := hw.reason_inv_below idx hidx hlow hne
    dsimp only at hri; rw [ite_eq_right (fun h => h hlg)] at hri; exact hcheck hri

/-! ## 2. Exit, Witness-Update & Shared WP Helpers -/

public theorem otfsBin_hdrPres_upd (h : FullHdr)
    (wl wu nb ag ct cl0 cl1 cr oom oc : BitVec 64) :
    let h' := (((((((((h.set_wlen wl).set_wusable wu).set_num_binary nb).set_arena_garbage
      ag).set_confl_type ct).set_confl_lit0 cl0).set_confl_lit1 cl1).set_confl_ref
      cr).set_oom oom).set_otfs_cnt oc
    OtfsBinHdrPres h h' :=
  ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

public theorem otfsBin_ok_upd {h : FullHdr} {vs : ArrVals}
    (wl wu nb ag ct cl0 cl1 cr oom oc : BitVec 64)
    {ar' wv' ws' wso' : List (BitVec 32)}
    (hok : OtfsBinOk h vs) (hwl : wl.toNat ≤ h.wcap.toNat)
    (har : ar'.length = h.arena_cap.toNat)
    (hwv : wv'.length = 4 * h.max_vars.toNat)
    (hws : ws'.length = h.wcap.toNat)
    (hwso : wso'.length = 2 * h.max_vars.toNat) :
    let h' := (((((((((h.set_wlen wl).set_wusable wu).set_num_binary nb).set_arena_garbage
      ag).set_confl_type ct).set_confl_lit0 cl0).set_confl_lit1 cl1).set_confl_ref
      cr).set_oom oom).set_otfs_cnt oc
    let vs' := { vs with arena := ar', watch_vec := wv', watch_stk := ws', wsort := wso' }
    OtfsBinOk h' vs' :=
  ⟨⟨hok.max_vars_lt, hok.arena_cap_lt, hok.cur_vars_le, hok.arena_len_le, hok.trail_end_le,
    har⟩, hok.wcap_lt, hwl, hok.level_len, hok.flags_len, hwv, hws, hwso, hok.glue_used_len⟩

private theorem ob_ite_prop_congr {c : Prop} [Decidable c] {A A' B B' : Prop}
    (hA : A → A') (hB : B → B') (h : if c then A else B) : if c then A' else B' := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h ⊢; exact hA h
  · rw [ite_eq_right hc] at h ⊢; exact hB h

public theorem otfsBin_cut_with_watches {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h h' : FullHdr} {vs : ArrVals} {wv' ws' wso' : List (BitVec 32)}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hte : h'.trail_end = h.trail_end) (hcl : h'.cur_level = h.cur_level)
    (hdm : h'.dense_mode = h.dense_mode) (hinc : h'.inconsistent = h.inconsistent)
    (hwat : SparseWatchesInv F_cur h' vs.arena wv' ws') :
    DeduceCutCoreInvW F0 F_cur cut h'
      { vs with watch_vec := wv', watch_stk := ws', wsort := wso' } := by
  have har_refs : arenaClauseRefs h' vs.arena = arenaClauseRefs h vs.arena := by
    unfold arenaClauseRefs; rw [hal]
  exact
    { ext_sound := hcv.symm ▸ hw.ext_sound
      inconsistent_sound := fun hne => hw.inconsistent_sound (hinc ▸ hne)
      dense_zero := hdm ▸ hw.dense_zero
      arena :=
        { len_ok := hal.symm ▸ hw.arena.len_ok
          refs_wf := fun r hr => hal.symm ▸ hw.arena.refs_wf r (har_refs ▸ hr)
          shrk_term := fun r hr hsh => hal.symm ▸ hw.arena.shrk_term r (har_refs ▸ hr) hsh
          lits_lt := fun r hr hng => hcv.symm ▸ hw.arena.lits_lt r (har_refs ▸ hr) hng
          entails := fun r hr hng => hw.arena.entails r (har_refs ▸ hr) hng }
      arena_nodup := fun r hr hng => hw.arena_nodup r (har_refs ▸ hr) hng
      watches := hwat
      cur_level_le := hcl.symm ▸ hte.symm ▸ hw.cur_level_le
      trail_lits_lt := fun i hi => hcv.symm ▸ hw.trail_lits_lt i (hte ▸ hi)
      trail_vars_nodup := fun i j hi hj => hw.trail_vars_nodup i j (hte ▸ hi) (hte ▸ hj)
      vals_domain := fun l hl => hw.vals_domain l (hcv ▸ hl)
      vals_neg_iff := fun l hl => hw.vals_neg_iff l (hcv ▸ hl)
      trail_vals_true := fun i hi => hw.trail_vals_true i (hte ▸ hi)
      vals_pos_on_trail := fun l hl hpos hpl =>
        hte.symm ▸ hw.vals_pos_on_trail l (hcv ▸ hl) hpos hpl
      vals_lvl_le := fun l hl hv => hcl.symm ▸ hw.vals_lvl_le l (hcv ▸ hl) hv
      dec_earliest := fun i j hi hj => hw.dec_earliest i j (hte ▸ hi) (hte ▸ hj)
      levels_inhabited := fun L h1 hle => hte.symm ▸ hw.levels_inhabited L h1 (hcl ▸ hle)
      vals_level0_sound := fun l hl h0 hl0 => hw.vals_level0_sound l (hcv ▸ hl) h0 hl0
      trail_pos_inv := fun i hi => hw.trail_pos_inv i (hte ▸ hi)
      vals_level0_rsn_none := fun l hl h0 hl0 => hw.vals_level0_rsn_none l (hcv ▸ hl) h0 hl0
      frame_trail_lt := fun L hL => hte.symm ▸ hw.frame_trail_lt L (hcl ▸ hL)
      frame_trail_mono := fun L1 L2 h12 hL2 => hw.frame_trail_mono L1 L2 h12 (hcl ▸ hL2)
      frame_trail_before_lt := fun L h1 hL => hw.frame_trail_before_lt L h1 (hcl ▸ hL)
      reason_inv_below := fun idx hi hlt hne =>
        ob_ite_prop_congr (fun h1 => hcv.symm ▸ h1) (fun h2 => har_refs.symm ▸ h2)
          (hw.reason_inv_below idx (hte ▸ hi) (hcl ▸ hlt) hne)
      reason_lit_mem_below := fun idx hi hlt hne hlg =>
        hw.reason_lit_mem_below idx (hte ▸ hi) (hcl ▸ hlt) hne hlg
      cut_le := hte.symm ▸ hw.cut_le
      reason_inv_cut := fun idx hi hne =>
        ob_ite_prop_congr (fun h1 => hcv.symm ▸ h1) (fun h2 => har_refs.symm ▸ h2)
          (hw.reason_inv_cut idx hi hne)
      reason_lit_mem_cut := hw.reason_lit_mem_cut }

public theorem otfsBin_oom_exit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx_u : Nat} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [.bool]}
    {wl wu : BitVec 64} {wv ws wso : List (BitVec 32)} {cref : BitVec 32} {m' : Mem 64}
    (hiu : idx_u < cut) (hwl : wl.toNat ≤ h.wcap.toNat)
    (hwv : wv.length = 4 * h.max_vars.toNat) (hws : ws.length = h.wcap.toNat)
    (hwso : wso.length = 2 * h.max_vars.toNat)
    (hok : OtfsBinOk h vs)
    (hw_in : DeduceCutCoreInvW F0 F_cur cut ((h.set_wlen wl).set_wusable wu)
      { vs with watch_vec := wv, watch_stk := ws, wsort := wso })
    (hlp_in : SparseWatchLargePairs0 h vs →
      SparseWatchLargePairs0 ((h.set_wlen wl).set_wusable wu)
        { vs with watch_vec := wv, watch_stk := ws, wsort := wso })
    (hm' : (Eq ((((h.set_wlen wl).set_wusable wu).set_oom 1#64).At hp) ⋆
      ArrSet (((h.set_wlen wl).set_wusable wu).set_oom 1#64) otfsBinArrs
        { vs with watch_vec := wv, watch_stk := ws, wsort := wso } ⋆ R) m')
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (arena' wvec' wstk' wsort' : List (BitVec 32))
      (m'' : Mem 64),
      let vs' := { vs with arena := arena', watch_vec := wvec',
                            watch_stk := wstk', wsort := wsort' }
      OtfsBinHdrPres h h' → OtfsBinOk h' vs' →
      DeduceCutCoreInvW F0 F_cur idx_u h' vs' →
      (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h' vs') →
      arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
      (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
        arenaClauseGarb arena' r = arenaClauseGarb vs.arena r) →
      (ok = true → h'.confl_type = 1#64 ∧ DeduceConflictOkCut F_cur idx_u h' vs') →
      (Eq (h'.At hp) ⋆ ArrSet h' otfsBinArrs vs' ⋆ R) m'' → Q (ok, ()) m'') :
    Q (false, ()) m' := by
  let h' := ((h.set_wlen wl).set_wusable wu).set_oom 1#64
  let vs' := { vs with watch_vec := wv, watch_stk := ws, wsort := wso }
  have hok' : OtfsBinOk h' vs' :=
    ⟨⟨hok.max_vars_lt, hok.arena_cap_lt, hok.cur_vars_le, hok.arena_len_le, hok.trail_end_le,
      hok.arena_len_arr⟩, hok.wcap_lt, hwl, hok.level_len, hok.flags_len, hwv, hws, hwso,
      hok.glue_used_len⟩
  have hwat' : SparseWatchesInv F_cur h' vs.arena wv ws :=
    { hw_in.watches with
      slices := fun l hl => sparseWatchSliceOk_mono (h := (h.set_wlen wl).set_wusable wu) (h' := h')
        (Nat.le_refl _) (fun _ hr => hr) (fun _ _ _ => rfl) (hw_in.watches.slices l hl)
      large_pairs_ok := fun l hl =>
        let hp0 := hw_in.watches.large_pairs_ok l hl
        ⟨hp0.1, fun pr hmem => ⟨(hp0.2 pr hmem).1, (hp0.2 pr hmem).2.1,
          fun ho => absurd (show (1#64 : BitVec 64) = 0#64 from ho) (by decide)⟩⟩ }
  have hw' := deduceCutCoreInvW_shrink_cut
    (otfsBin_cut_with_watches (h := (h.set_wlen wl).set_wusable wu) (h' := h')
      (vs := vs') (wso' := wso) hw_in rfl rfl rfl rfl rfl rfl hwat')
    (Nat.le_of_lt hiu)
  exact hQ false h' vs.arena wv ws wso m' ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ hok' hw'
    (fun hlp => SparseWatchLargePairs0.congr rfl rfl rfl rfl rfl rfl (hlp_in hlp))
    rfl (fun _ _ _ => rfl) (fun hc => by cases hc) hm'

public theorem otfsBin_push_witness {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {h_in : FullHdr} {vs_in : ArrVals}
    {wl' wu' : BitVec 64} {wv' ws' wso' : List (BitVec 32)}
    {ok : Bool} {lit b : BitVec 32} {ol : Nat}
    (hw_in : DeduceCutCoreInvW F0 F_cur cut h_in vs_in)
    (hlit_lt : lit.toNat < 2 * h_in.cur_vars.toNat)
    (hol_lt : ol < 2 * h_in.cur_vars.toNat)
    (hb_p : b ≠ 0xFFFFFFFF#32 ∧ (b &&& pwBinFlag) ≠ 0#32 ∧ (b &&& pwLitMask).toNat = ol)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat, ol]))
    (hpost : PushWatchPost h_in vs_in.watch_vec vs_in.watch_stk lit b 0#32 1#32 ok
      wl' wv' ws' wso') :
    let h' := (h_in.set_wlen wl').set_wusable wu'
    let vs' := { vs_in with watch_vec := wv', watch_stk := ws', wsort := wso' }
    DeduceCutCoreInvW F0 F_cur cut h' vs' := by
  intro h' vs'
  rcases hpost with ⟨_, _, _, _, hlay', hother, hokt, hokf⟩
  let hlay'' : WatchStackLayout h' wv' ws' :=
    ⟨hlay'.bounds, hlay'.pos_off, hlay'.disjoint, hlay'.no_sentinel⟩
  have hwat' : SparseWatchesInv F_cur h' vs_in.arena wv' ws' := by
    by_cases hokb : ok = true
    · obtain ⟨_, _, hsz, hpref, hnew, _⟩ := hokt hokb
      exact sparseWatchesInv_push_bin hw_in.watches rfl rfl hlay'' hlit_lt
        hb_p.2.1 hb_p.1 (by rw [hb_p.2.2]; exact hol_lt) (by rw [hb_p.2.2]; exact hent)
        hother hsz hpref hnew
    · have hsame := hokf (Bool.eq_false_iff.mpr hokb) hlit_lt
      exact sparseWatchesInv_of_defrag hw_in.watches rfl rfl hlay'' fun l hl =>
        if hle : l = lit.toNat then by subst l; exact hsame else hother l hl hle
  exact otfsBin_cut_with_watches hw_in rfl rfl rfl rfl rfl rfl hwat'

public theorem otfsBin_push_large0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {h_in : FullHdr} {vs_in : ArrVals}
    {wl' wu' : BitVec 64} {wv' ws' wso' : List (BitVec 32)}
    {ok : Bool} {lit b : BitVec 32}
    (hw_in : DeduceCutCoreInvW F0 F_cur cut h_in vs_in)
    (hlit_lt : lit.toNat < 2 * h_in.cur_vars.toNat)
    (hb_bin : (b &&& pwBinFlag) ≠ 0#32)
    (hpost : PushWatchPost h_in vs_in.watch_vec vs_in.watch_stk lit b 0#32 1#32 ok
      wl' wv' ws' wso') :
    let h' := (h_in.set_wlen wl').set_wusable wu'
    let vs' := { vs_in with watch_vec := wv', watch_stk := ws', wsort := wso' }
    SparseWatchLargePairs0 h_in vs_in → SparseWatchLargePairs0 h' vs' := by
  intro h' vs' hlp
  rcases hpost with ⟨_, _, _, _, _, hother, hokt, hokf⟩
  refine sparseWatchLargePairs0_of_sublist hlp rfl rfl rfl rfl fun l hl => ?_
  by_cases hle : l = lit.toNat
  · subst hle; dsimp only [vs']
    by_cases hokb : ok = true
    · obtain ⟨_, _, hsz, hpref, hnew, _⟩ := hokt hokb
      rw [show watchSize wv' lit.toNat = watchSize vs_in.watch_vec lit.toNat + 1 from hsz]
      have hpre := sparseWatchSliceOk_reloc (Nat.le_refl _) (fun _ hr => hr) hpref
        (hw_in.watches.slices lit.toNat hlit_lt)
      rw [arenaWatchLargePairs_append_bin hpre hnew hb_bin, arenaWatchLargePairs_congr_slice hpref]
      exact List.Sublist.refl _
    · have hsame := hokf (Bool.eq_false_iff.mpr hokb) hlit_lt
      rw [hsame.1, arenaWatchLargePairs_congr_slice hsame.2]; exact List.Sublist.refl _
  · obtain ⟨hsz', hk⟩ := hother l hl hle
    dsimp only [vs']; rw [hsz', arenaWatchLargePairs_congr_slice hk]; exact List.Sublist.refl _

private theorem otfs_extSet64List_23 (gu : List (BitVec 32)) (val : BitVec 64) :
    (Spec.Limits.extSet64List gu 24 val)[23]? = gu[23]? := by
  simp only [Spec.Limits.extSet64List]
  rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]

private theorem ob_mark_gu_props {gu : List (BitVec 32)} {c : Prop} [Decidable c]
    (hgu : gu.length = 64) (val : BitVec 64) :
    let gu' := if c then extSet64List gu 24 val else gu
    gu'.length = 64 ∧ gu'[23]? = gu[23]? := by
  by_cases hc : c
  · rw [ite_eq_left hc]
    exact ⟨by simp only [extSet64List, List.length_set, hgu], otfs_extSet64List_23 gu val⟩
  · rw [ite_eq_right hc]; exact ⟨hgu, rfl⟩

public theorem otfsBin_mark_fin {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx_u : Nat} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [.bool]}
    {wl4 wu4 nb4 ni5 nr5 gsz : BitVec 64} {fl5 wv4 ws4 wso4 gu5 : List (BitVec 32)}
    {m' : Mem 64} {cref uip f0 f1 : BitVec 32}
    (hok : OtfsBinOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (_hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hiu_cut : idx_u < cut) (hiu_te : idx_u < h.trail_end.toNat)
    (ht_u : (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat)
    (hr_u : vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref)
    (hlev_u : (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hf0_m : f0.toNat ∈ arenaClauseLits vs.arena cref.toNat)
    (hf1_m : f1.toNat ∈ arenaClauseLits vs.arena cref.toNat)
    (hf0_u : f0 ≠ uip) (hf1_u : f1 ≠ uip)
    (hf0_lt : f0.toNat < 2 * h.cur_vars.toNat) (hf1_lt : f1.toNat < 2 * h.cur_vars.toNat)
    (hent_f : (cnfOfClauses F_cur).EntailsClause (cnfClause [f0.toNat, f1.toNat]))
    (hcr0_bd : (cref.setWidth 64).toNat < vs.arena.length)
    (hwl4 : wl4.toNat ≤ h.wcap.toNat)
    (hfl5 : fl5.length = h.max_vars.toNat)
    (hwv4 : wv4.length = 4 * h.max_vars.toNat)
    (hws4 : ws4.length = h.wcap.toNat)
    (hwso4 : wso4.length = 2 * h.max_vars.toNat)
    (hgu5 : gu5.length = 64) (hgu5_23 : gu5[23]? = vs.glue_used[23]?)
    (hw4 : DeduceCutCoreInvW F0 F_cur cut (((h.set_wlen wl4).set_wusable wu4).set_num_binary nb4)
      { vs with watch_vec := wv4, watch_stk := ws4, wsort := wso4 })
    (hlp4 : SparseWatchLargePairs0 h vs →
      SparseWatchLargePairs0 (((h.set_wlen wl4).set_wusable wu4).set_num_binary nb4)
        { vs with watch_vec := wv4, watch_stk := ws4, wsort := wso4 })
    (hm' :
      let h4 := ((((h.set_wlen wl4).set_wusable wu4).set_num_binary nb4).set_num_irred
        ni5).set_num_redundant nr5
      let ar5 := vs.arena.set (cref.setWidth 64).toNat
        (vs.arena[(cref.setWidth 64).toNat]'hcr0_bd ||| phGarb)
      let ag5 := h.arena_garbage + gsz
      let h5 := (((((h4.set_arena_garbage ag5).set_confl_type 1#64).set_confl_lit0
        (f0.setWidth 64)).set_confl_lit1 (f1.setWidth 64)).set_confl_ref
        0xFFFFFFFF#64).set_otfs_cnt (h.otfs_cnt + 1#64)
      let vs5 := { vs with flags := fl5, arena := ar5, watch_vec := wv4,
                            watch_stk := ws4, wsort := wso4, glue_used := gu5 }
      (Eq (h5.At hp) ⋆ ArrSet h5 otfsBinArrs vs5 ⋆ R) m')
    (hQ : ∀ (ok : Bool) (h' : FullHdr)
      (flags' arena' wvec' wstk' wsort' gu' : List (BitVec 32)) (m'' : Mem 64),
      let vs' := { vs with flags := flags', arena := arena', watch_vec := wvec',
                            watch_stk := wstk', wsort := wsort', glue_used := gu' }
      OtfsBinHdrPres h h' → OtfsBinOk h' vs' →
      DeduceCutCoreInvW F0 F_cur idx_u h' vs' →
      (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h' vs') →
      arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
      gu'[23]? = vs.glue_used[23]? →
      (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
        arenaClauseGarb arena' r = arenaClauseGarb vs.arena r) →
      (ok = true → h'.confl_type = 1#64 ∧ DeduceConflictOkCut F_cur idx_u h' vs') →
      (Eq (h'.At hp) ⋆ ArrSet h' otfsBinArrs vs' ⋆ R) m'' → Q (ok, ()) m'') :
    Q (true, ()) m' := by
  let h4 := ((h.set_wlen wl4).set_wusable wu4).set_num_binary nb4
  let vs4 := { vs with watch_vec := wv4, watch_stk := ws4, wsort := wso4 }
  have har_len := hok.arena_len_arr; have har_le := hok.arena_len_le
  have hok4 : OtfsBinOk h4 vs4 :=
    ⟨⟨hok.max_vars_lt, hok.arena_cap_lt, hok.cur_vars_le, har_le, hok.trail_end_le, har_len⟩,
      hok.wcap_lt, hwl4, hok.level_len, hok.flags_len, hwv4, hws4, hwso4, hok.glue_used_len⟩
  have hna := otfsBin_nonactive_on_trail hok4 hw4 hiu_cut hiu_te ht_u hr_u hlev_u hcref
  have hcr_z : (cref.setWidth 64).toNat = cref.toNat := bv32_setWidth64_toNat cref
  have hcr_lt_len : cref.toNat < vs.arena.length := hcr_z ▸ hcr0_bd
  have hd_c : arenaHdr vs.arena cref.toNat = vs.arena[cref.toNat]'hcr_lt_len := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_lt_len, Option.getD_some]
  let h4d := (h4.set_num_irred ni5).set_num_redundant nr5
  let h5 := (((((h4d.set_arena_garbage (h.arena_garbage + gsz)).set_confl_type
    1#64).set_confl_lit0 (f0.setWidth 64)).set_confl_lit1 (f1.setWidth 64)).set_confl_ref
    0xFFFFFFFF#64).set_otfs_cnt (h.otfs_cnt + 1#64)
  let ar5 := vs.arena.set (cref.setWidth 64).toNat
    (vs.arena[(cref.setWidth 64).toNat]'hcr0_bd ||| phGarb)
  have har5_eq : ar5 = vs.arena.set cref.toNat (arenaHdr vs.arena cref.toNat ||| phGarb) :=
    ob_list_set_congr hcr_z (congrArg (· ||| phGarb)
      ((otfsBin_list_idx_congr hcr0_bd hcr_lt_len hcr_z).trans hd_c.symm))
  have hmg5 := markGarb_preserves_cutCore (h' := h5)
    (deduceCutCoreInvW_shrink_cut hw4 (Nat.le_of_lt hiu_cut))
    (har_len.symm ▸ har_le) rfl rfl rfl rfl rfl rfl rfl hcref
    (fun idx hidx hc => hna idx hidx (hc.elim
      (fun hlt => Or.inl (Nat.lt_min.mpr ⟨Nat.lt_trans hlt hiu_cut, hlt⟩)) Or.inr))
  dsimp only [vs4] at hmg5; rw [← har5_eq] at hmg5
  obtain ⟨hw5_0, hrefs5, hpres5⟩ := hmg5
  have hcr_lt : cref.toNat < 2 ^ 31 - 1 :=
    Nat.lt_trans (ob_lt_add3 (hw.arena.refs_wf cref.toNat hcref).1)
      (Nat.lt_of_le_of_lt har_le
        (Nat.lt_trans hok.arena_cap_lt (by decide : 2 * dimacsBound < 2 ^ 31 - 1)))
  have hcref_ne : cref ≠ 0xFFFFFFFF#32 := ob_bv32_neq_ff hcr_lt
  have hcref_lg : (cref &&& pwBinFlag) = 0#32 :=
    (bv32_lt_highbit_iff cref).mp (Nat.lt_trans hcr_lt (by decide))
  have hri := hw.reason_inv_cut idx_u hiu_cut
  dsimp only at hri; rw [ht_u, hr_u] at hri
  have hri := hri hcref_ne
  rw [ite_eq_right (fun h => h hcref_lg)] at hri
  let vs5 := { vs with flags := fl5, arena := ar5, watch_vec := wv4,
                        watch_stk := ws4, wsort := wso4, glue_used := gu5 }
  have hw5 : DeduceCutCoreInvW F0 F_cur idx_u h5 vs5 :=
    { ext_sound := hw5_0.ext_sound, inconsistent_sound := hw5_0.inconsistent_sound
      dense_zero := hw5_0.dense_zero, arena := hw5_0.arena, arena_nodup := hw5_0.arena_nodup
      watches := hw5_0.watches, cur_level_le := hw5_0.cur_level_le
      trail_lits_lt := hw5_0.trail_lits_lt, trail_vars_nodup := hw5_0.trail_vars_nodup
      vals_domain := hw5_0.vals_domain, vals_neg_iff := hw5_0.vals_neg_iff
      trail_vals_true := hw5_0.trail_vals_true, vals_pos_on_trail := hw5_0.vals_pos_on_trail
      vals_lvl_le := hw5_0.vals_lvl_le, dec_earliest := hw5_0.dec_earliest
      levels_inhabited := hw5_0.levels_inhabited, vals_level0_sound := hw5_0.vals_level0_sound
      trail_pos_inv := hw5_0.trail_pos_inv, vals_level0_rsn_none := hw5_0.vals_level0_rsn_none
      frame_trail_lt := hw5_0.frame_trail_lt, frame_trail_mono := hw5_0.frame_trail_mono
      frame_trail_before_lt := hw5_0.frame_trail_before_lt
      reason_inv_below := hw5_0.reason_inv_below, reason_lit_mem_below := hw5_0.reason_lit_mem_below
      cut_le := hw5_0.cut_le, reason_inv_cut := hw5_0.reason_inv_cut
      reason_lit_mem_cut := hw5_0.reason_lit_mem_cut }
  have hconfl_ok : DeduceConflictOkCut F_cur idx_u h5 vs5 := by
    simp only [DeduceConflictOkCut, DeduceConflictOkW]
    have hm_ex (f : BitVec 32) (hfm : f.toNat ∈ arenaClauseLits vs.arena cref.toNat)
        (hfu : f ≠ uip) (hflt : f.toNat < 2 * h.cur_vars.toNat) :
        vs.values[f.toNat]?.getD 0#8 = 0xFF#8 ∧
        ((vs.level[f.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat →
          ∃ m < idx_u, (vs.trail[m]?.getD 0#32).toNat = f.toNat ^^^ 1) := by
      rcases (hri.2.2 f.toNat hfm).resolve_left (fun he => hfu (BitVec.eq_of_toNat_eq he)) with
        ⟨hf0, hfv⟩ | ⟨m0, hm0, hm0_eq, _⟩
      · have hcl_pos : 0 < h.cur_level.toNat := by
          by_cases h0 : h.cur_level.toNat = 0
          · have htu_val := hw.trail_vals_true idx_u hiu_te; rw [ht_u] at htu_val
            have htu_lt := hw.trail_lits_lt idx_u hiu_te; rw [ht_u] at htu_lt
            have hrsn := hw.vals_level0_rsn_none uip.toNat htu_lt htu_val (hlev_u.trans h0)
            rw [hr_u] at hrsn; exact False.elim (hcref_ne hrsn)
          · exact Nat.pos_of_ne_zero h0
        exact ⟨hfv, fun hcur => absurd (hf0.symm.trans hcur ▸ hcl_pos) (Nat.lt_irrefl 0)⟩
      · have hm0_val := hw.trail_vals_true m0 (Nat.lt_trans hm0 hiu_te)
        rw [hm0_eq] at hm0_val
        exact ⟨(hw.vals_neg_iff f.toNat hflt).mpr hm0_val, fun _ => ⟨m0, hm0, hm0_eq⟩⟩
    have p0 := hm_ex f0 hf0_m hf0_u hf0_lt
    have p1 := hm_ex f1 hf1_m hf1_u hf1_lt
    have hct5 : h5.confl_type = 1#64 := rfl
    have hcl0_5 : h5.confl_lit0 = f0.setWidth 64 := rfl
    have hcl1_5 : h5.confl_lit1 = f1.setWidth 64 := rfl
    have hcv5 : h5.cur_vars = h.cur_vars := rfl
    have hclv5 : h5.cur_level = h.cur_level := rfl
    rw [hct5, hcl0_5, hcl1_5, hcv5, hclv5, bv32_setWidth64_toNat f0, bv32_setWidth64_toNat f1,
      ite_eq_left rfl]
    exact ⟨Or.inl ⟨rfl, hf0_lt, hf1_lt, p0.1, p1.1, hent_f⟩, p0.2, p1.2⟩
  have hok5 : OtfsBinOk h5 vs5 :=
    ⟨⟨hok.max_vars_lt, hok.arena_cap_lt, hok.cur_vars_le, har_le, hok.trail_end_le,
      List.length_set.trans har_len⟩, hok.wcap_lt, hwl4, hok.level_len, hfl5, hwv4, hws4, hwso4,
      hgu5⟩
  have hlp5 : SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h5 vs5 := fun hlp hdm5 l hl => by
    have h4p := hlp4 hlp hdm5 l hl
    refine ⟨h4p.1, fun pr hmem => ?_⟩
    have hpr := h4p.2 pr hmem
    have hpr_ref : pr.2.toNat ∈ arenaClauseRefs h5 ar5 := hrefs5.symm ▸ hpr.2.1
    refine ⟨hpr.1, hpr_ref, fun _ hng_pr => ?_⟩
    dsimp only [vs5] at hng_pr
    have hne_c : pr.2.toNat ≠ cref.toNat := fun heq => by
      have har5_c : ar5[pr.2.toNat]?.getD 0#32 = arenaHdr vs.arena cref.toNat ||| phGarb := by
        rw [har5_eq, heq, List.getElem?_set_self hcr_lt_len, Option.getD_some]
      rw [har5_c] at hng_pr; simp only [bne_eq_false_iff_eq] at hng_pr
      exact absurd hng_pr (bv32_or_garb_bits (arenaHdr vs.arena cref.toNat)).1
    obtain ⟨hsz_pr, hlits_pr, hgb_pr⟩ := hpres5 pr.2.toNat hpr.2.1
    have hgb_vs : arenaClauseGarb vs.arena pr.2.toNat = false :=
      (hgb_pr hne_c).symm.trans hng_pr
    have hwf_pr := hw4.arena.refs_wf pr.2.toNat hpr.2.1
    have hget_lit : ∀ k < 2, (ar5[pr.2.toNat + 3 + k]?.getD 0#32).toNat =
        (vs.arena[pr.2.toNat + 3 + k]?.getD 0#32).toNat := fun k hk => by
      have hk_sz : k < arenaClauseSize vs.arena pr.2.toNat :=
        Nat.lt_of_lt_of_le (Nat.lt_trans hk (by decide : 2 < 3)) hwf_pr.2.1
      have hlen_a : pr.2.toNat + 3 + k < vs.arena.length :=
        ob_add3_k_lt hk_sz (har_len.symm ▸ Nat.le_trans
          (Nat.le_trans hwf_pr.2.2.1 hwf_pr.2.2.2.1) har_le)
      have hlen_5 : pr.2.toNat + 3 + k < ar5.length :=
        (List.length_set (a := _)).symm ▸ hlen_a
      have hcong := congrArg (·[k]?) hlits_pr
      unfold arenaClauseLits at hcong
      rw [List.getElem?_map, List.getElem?_take_of_lt (hsz_pr.symm ▸ hk_sz), List.getElem?_drop,
        List.getElem?_map, List.getElem?_take_of_lt hk_sz, List.getElem?_drop,
        List.getElem?_eq_getElem hlen_5, List.getElem?_eq_getElem hlen_a] at hcong
      simp only [Option.map_some, Option.some.injEq] at hcong
      rw [List.getElem?_eq_getElem hlen_5, List.getElem?_eq_getElem hlen_a,
        Option.getD_some, Option.getD_some]
      exact hcong
    have he0 := hget_lit 0 (by decide); simp only [Nat.add_zero] at he0
    have he1 := hget_lit 1 (by decide)
    change (ar5[pr.2.toNat + 3]?.getD 0#32).toNat = l ∨
      (ar5[pr.2.toNat + 4]?.getD 0#32).toNat = l
    rw [he0, he1]; exact hpr.2.2 rfl hgb_vs
  exact hQ true h5 fl5 ar5 wv4 ws4 wso4 gu5 m' ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ hok5 hw5
    hlp5 hrefs5 hgu5_23 (fun r hr hne => (hpres5 r hr).2.2 hne) (fun _ => ⟨rfl, hconfl_ok⟩) hm'

private theorem ob_carve_defrag_out_upd {h : FullHdr} {vs : ArrVals} {wl : BitVec 64}
    {wv ws wso : List (BitVec 32)} {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm :
      let h' := (h.set_wlen wl).set_wusable 0#64
      let vs' := { vs with watch_vec := wv, watch_stk := ws, wsort := wso }
      (Eq (h'.At hp) ⋆ ArrSet h' defragArrs vs' ⋆
        (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
          array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.glue_used vs.glue_used ⋆ R)) m) :
    let h' := (h.set_wlen wl).set_wusable 0#64
    let vs' := { vs with watch_vec := wv, watch_stk := ws, wsort := wso }
    (Eq (h'.At hp) ⋆ ArrSet h' otfsBinArrs vs' ⋆ R) m := by
  dsimp only at hm ⊢; rw [otfsBin_carve_defrag]; exact ob_sep_carve_defrag_out hm

public theorem otfsBin_wstack_ensure2_ret_false_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {Jd : Cont []}
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hok : OtfsBinOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h otfsBinArrs vs ⋆ R) m)
    (hOom : ∀ (wl_i wu_i : BitVec 64) (wv_i ws_i wso_i : List (BitVec 32)) (ml_o : Mem 64),
      let h_o := ((h.set_wlen wl_i).set_wusable wu_i).set_oom 1#64
      let vs_i := { vs with watch_vec := wv_i, watch_stk := ws_i, wsort := wso_i }
      wl_i.toNat ≤ h.wcap.toNat → wv_i.length = 4 * h.max_vars.toNat →
      ws_i.length = h.wcap.toNat → wso_i.length = 2 * h.max_vars.toNat →
      DeduceCutCoreInvW F0 F_cur cut ((h.set_wlen wl_i).set_wusable wu_i) vs_i →
      (SparseWatchLargePairs0 h vs →
        SparseWatchLargePairs0 ((h.set_wlen wl_i).set_wusable wu_i) vs_i) →
      (Eq (h_o.At hp) ⋆ ArrSet h_o otfsBinArrs vs_i ⋆ R) ml_o →
      Q (false, ()) ml_o)
    (hJd : ∀ xs ml_d,
      (∃ (wl_d wu_d : BitVec 64) (wv_d ws_d wso_d : List (BitVec 32)),
        let h_d := (h.set_wlen wl_d).set_wusable wu_d
        let vs_d := { vs with watch_vec := wv_d, watch_stk := ws_d, wsort := wso_d }
        wl_d.toNat ≤ h.wcap.toNat ∧ wv_d.length = 4 * h.max_vars.toNat ∧
        ws_d.length = h.wcap.toNat ∧ wso_d.length = 2 * h.max_vars.toNat ∧
        DeduceCutCoreInvW F0 F_cur cut h_d vs_d ∧
        (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h_d vs_d) ∧
        (Eq (h_d.At hp) ⋆ ArrSet h_d otfsBinArrs vs_d ⋆ R) ml_d) →
      Jd xs ml_d) :
    wp Γ Q X
      (Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 40, ())) fun p_19 =>
       Expr.load i64 (Arg.var p_19.fst) fun ld =>
       Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 56, ())) fun p_20 =>
       Expr.load i64 (Arg.var p_20.fst) fun ld_5 =>
       Expr.let_ (Op.mk (.sub i64) (Arg.var ld, Arg.var ld_5, ())) fun p_21 =>
       Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p_21.fst, Arg.imm 2, ())) fun p_22 =>
       Expr.jnz (Arg.var p_22.fst)
         (Expr.group (fun (_ : Tup Cont [[]]) =>
             Blocks.cons (fun (_ : Tup Val []) =>
               Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 40, ())) fun p_24 =>
               Expr.load i64 (Arg.var p_24.fst) fun ld =>
               Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 56, ())) fun p_25 =>
               Expr.load i64 (Arg.var p_25.fst) fun ld_6 =>
               Expr.let_ (Op.mk (.sub i64) (Arg.var ld, Arg.var ld_6, ())) fun p_26 =>
               Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl)
                 (Arg.var p_26.fst, Arg.imm 2, ())) fun p_27 =>
               Expr.jnz (Arg.var p_27.fst)
                 (Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 760, ())) fun p =>
                  Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst)
                    (Expr.ret (Arg.imm false, ())))
                 (Expr.jump Jd ())) Blocks.nil)
           fun Js =>
           Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 464, ())) fun p_23 =>
           Expr.load i64 (Arg.var p_23.fst) fun ld =>
           Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p_24 =>
           Expr.jnz (Arg.var p_24.fst)
             (Expr.call (rs := [.bool]) (as := [i64]) (bs := [])
               "kissat_defrag_vectors" (Arg.var hp, ()) fun (_ : Tup Val []) =>
               Expr.jump Js.fst ())
             (Expr.jump Js.fst ()))
         (Expr.jump Jd ())) m := by
  let P_join (ml_i : Mem 64) : Prop :=
    ∃ (wl_i wu_i : BitVec 64) (wv_i ws_i wso_i : List (BitVec 32)),
      let h_i := (h.set_wlen wl_i).set_wusable wu_i
      let vs_i := { vs with watch_vec := wv_i, watch_stk := ws_i, wsort := wso_i }
      wl_i.toNat ≤ h.wcap.toNat ∧ wv_i.length = 4 * h.max_vars.toNat ∧
      ws_i.length = h.wcap.toNat ∧ wso_i.length = 2 * h.max_vars.toNat ∧
      DeduceCutCoreInvW F0 F_cur cut h_i vs_i ∧
      (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h_i vs_i) ∧
      (Eq (h_i.At hp) ⋆ ArrSet h_i otfsBinArrs vs_i ⋆ R) ml_i
  have hSelf : P_join m :=
    ⟨h.wlen, h.wusable, vs.watch_vec, vs.watch_stk, vs.wsort,
      hok.wlen_le, hok.watch_vec_len, hok.watch_stk_len, hok.wsort_len, hw, id, hm⟩
  refine ob_check_wspace2_wp (ob_sep_assoc_r hm) ?_ (head_wp_jump rfl rfl (hJd () m hSelf))
  refine wp_join0 P_join ?_ ?_
  · rintro _ ml_i ⟨wl_i, wu_i, wv_i, ws_i, wso_i, hwl_i, hwv_i, hws_i, hwso_i, hw_i, hlp_i, hm_i⟩
    rw [Blocks.get_here]
    let h_i := (h.set_wlen wl_i).set_wusable wu_i
    refine ob_check_wspace2_wp (ob_sep_assoc_r hm_i) ?_
      (head_wp_jump rfl rfl (hJd () ml_i ⟨wl_i, wu_i, wv_i, ws_i, wso_i, hwl_i, hwv_i, hws_i,
        hwso_i, hw_i, hlp_i, hm_i⟩))
    exact ob_st_hdr (by decide) (FullHdr.slice_oom h_i) (FullHdr.set_oom_toBytes h_i 1#64)
      (ob_sep_assoc_r hm_i) fun m_o hm_o =>
        head_wp_ret rfl (hOom wl_i wu_i wv_i ws_i wso_i m_o hwl_i hwv_i hws_i hwso_i hw_i hlp_i
          (ob_sep_assoc_l hm_o))
  · intro Js hJs
    refine ob_ld_hdr (by decide) (FullHdr.slice_wusable h) (ob_sep_assoc_r hm) <|
      head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl ?_
        (fun _ => head_wp_jump rfl rfl (hJs m hSelf))
    intro _
    have hm_d := ob_sep_carve_defrag_in (otfsBin_carve_defrag h vs ▸ hm)
    refine wp_call_of_spec _ _ (hDefrag _ _ _ _ ⟨h, vs,
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.glue_used vs.glue_used ⋆ R),
      hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hok.wlen_le, hok.watch_vec_len,
      hok.watch_stk_len, hok.wsort_len, SparseWatchesInv.layout hw.watches, hm_d,
      fun wl_i wv_i ws_i wso_i m_i hwl_i _ hwv_i hws_i hwso_i hlay_i hslices hm_i => ?_⟩)
    dsimp only [Arg.val] at hm_i
    have hwat_i := sparseWatchesInv_of_defrag (h' := (h.set_wlen wl_i).set_wusable 0#64)
      hw.watches rfl rfl hlay_i hslices
    have hw_i := otfsBin_cut_with_watches (h := h) (h' := (h.set_wlen wl_i).set_wusable 0#64)
      (wso' := wso_i) hw rfl rfl rfl rfl rfl rfl hwat_i
    have hlp_i : SparseWatchLargePairs0 h vs →
        SparseWatchLargePairs0 ((h.set_wlen wl_i).set_wusable 0#64)
          { vs with watch_vec := wv_i, watch_stk := ws_i, wsort := wso_i } :=
      fun hlp => sparseWatchLargePairs0_of_sublist hlp rfl rfl rfl rfl fun l hl => by
        obtain ⟨hsz, hk⟩ := hslices l hl
        dsimp only; rw [hsz, arenaWatchLargePairs_congr_slice hk]; exact List.Sublist.refl _
    exact head_wp_jump rfl rfl (hJs m_i ⟨wl_i, 0#64, wv_i, ws_i, wso_i, hwl_i, hwv_i, hws_i,
      hwso_i, hw_i, hlp_i, ob_carve_defrag_out_upd hm_i⟩)

private theorem otfsBin_decClauseCountHdr_eq (h : FullHdr) (hdr_bot : BitVec 32) :
    ∃ ni nr : BitVec 64, decClauseCountHdr h hdr_bot =
      (h.set_num_irred ni).set_num_redundant nr := by
  unfold decClauseCountHdr
  by_cases h1 : (hdr_bot &&& 0x00080000#32) ≠ 0#32
  · rw [ite_eq_left h1]; exact ⟨h.num_irred, h.num_redundant, rfl⟩
  · rw [ite_eq_right h1]
    by_cases h2 : (hdr_bot &&& 0x00400000#32) ≠ 0#32
    · rw [ite_eq_left h2]
      by_cases h3 : 0#64 < h.num_redundant
      · rw [ite_eq_left h3]; exact ⟨h.num_irred, h.num_redundant - 1#64, rfl⟩
      · rw [ite_eq_right h3]; exact ⟨h.num_irred, h.num_redundant, rfl⟩
    · rw [ite_eq_right h2]
      by_cases h3 : 0#64 < h.num_irred
      · rw [ite_eq_left h3]; exact ⟨h.num_irred - 1#64, h.num_redundant, rfl⟩
      · rw [ite_eq_right h3]; exact ⟨h.num_irred, h.num_redundant, rfl⟩

private theorem ob_carve_unwatch_upd {h : FullHdr} {vs : ArrVals} {wl wu nb : BitVec 64}
    {wv ws wso : List (BitVec 32)} {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm :
      let h' := ((h.set_wlen wl).set_wusable wu).set_num_binary nb
      let vs' := { vs with watch_vec := wv, watch_stk := ws, wsort := wso }
      (Eq (h'.At hp) ⋆ ArrSet h' otfsBinArrs vs' ⋆ R) m) :
    let h' := ((h.set_wlen wl).set_wusable wu).set_num_binary nb
    let vs' := { vs with watch_vec := wv, watch_stk := ws, wsort := wso }
    (Eq (h'.At hp) ⋆ ArrSet h' unwatchArrs vs' ⋆
      (array (t := i32) h.arena vs.arena ⋆
        (array (t := i32) h.level vs.level ⋆ array (t := i32) h.flags vs.flags ⋆
          array (t := i32) h.wsort wso ⋆ array (t := i32) h.glue_used vs.glue_used ⋆ R))) m := by
  dsimp only at hm ⊢; rw [otfsBin_carve_unwatch] at hm; exact ob_sep_carve_unwatch_in hm

private theorem ob_unwatch_step_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp wl nb wu_in : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wv_in ws_in wso : List (BitVec 32)} {lit cref : BitVec 32}
    {T : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont [.bool]}
    (hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    (hok : OtfsBinOk h vs) (hwl : wl.toNat ≤ h.wcap.toNat)
    (hwv : wv_in.length = 4 * h.max_vars.toNat) (hws : ws_in.length = h.wcap.toNat)
    (hw_in : DeduceCutCoreInvW F0 F_cur cut (((h.set_wlen wl).set_wusable wu_in).set_num_binary nb)
      { vs with watch_vec := wv_in, watch_stk := ws_in, wsort := wso })
    (hlp_in : SparseWatchLargePairs0 h vs →
      SparseWatchLargePairs0 (((h.set_wlen wl).set_wusable wu_in).set_num_binary nb)
        { vs with watch_vec := wv_in, watch_stk := ws_in, wsort := wso })
    (hm :
      let h_in := ((h.set_wlen wl).set_wusable wu_in).set_num_binary nb
      let vs_in := { vs with watch_vec := wv_in, watch_stk := ws_in, wsort := wso }
      (Eq (h_in.At hp) ⋆ ArrSet h_in unwatchArrs vs_in ⋆ T) m)
    (hk : ∀ (wu' : BitVec 64) (wv' ws' : List (BitVec 32)) (m' : Mem 64),
      let h' := ((h.set_wlen wl).set_wusable wu').set_num_binary nb
      let vs' := { vs with watch_vec := wv', watch_stk := ws', wsort := wso }
      wv'.length = 4 * h.max_vars.toNat → ws'.length = h.wcap.toNat →
      DeduceCutCoreInvW F0 F_cur cut h' vs' →
      (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h' vs') →
      (Eq (h'.At hp) ⋆ ArrSet h' unwatchArrs vs' ⋆ T) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
      (Arg.var hp, Arg.var lit, Arg.var cref, ()) k) m := by
  let h_in := ((h.set_wlen wl).set_wusable wu_in).set_num_binary nb
  let vs_in := { vs with watch_vec := wv_in, watch_stk := ws_in, wsort := wso }
  have hal30 : h_in.arena_len.toNat < 2 ^ 30 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hok.arena_len_le hok.arena_cap_lt)
      (by decide : 2 * dimacsBound < 2 ^ 30)
  refine wp_call_of_spec _ _ (hUnw _ _ _ _ ⟨h_in, vs_in, T, hok.max_vars_lt, hok.wcap_lt,
    hok.cur_vars_le, hwl, hwv, hws, SparseWatchesInv.layout hw_in.watches, hw_in.dense_zero, hm,
    fun wu' wv' ws' m' hwv' hws' hlay' hsl' hsub' _ hm' => ?_⟩)
  let h' := ((h.set_wlen wl).set_wusable wu').set_num_binary nb
  let vs' := { vs with watch_vec := wv', watch_stk := ws', wsort := wso }
  have hwat' : SparseWatchesInv F_cur h' vs.arena wv' ws' :=
    sparseWatchesInv_of_sublist hw_in.watches rfl rfl rfl
      (hsl' F_cur vs.arena hw_in.watches.toSlices)
      (hsub' hw_in.dense_zero F_cur vs.arena hal30 hw_in.watches.toSlices)
  have hlp' : SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h' vs' := fun hlp =>
    sparseWatchLargePairs0_of_sublist (hlp_in hlp) rfl rfl rfl rfl
      (hsub' hw_in.dense_zero F_cur vs.arena hal30 hw_in.watches.toSlices)
  have hw' := otfsBin_cut_with_watches (h := h_in) (h' := h') (vs := vs_in) (wso' := wso)
    hw_in rfl rfl rfl rfl rfl rfl hwat'
  exact hk wu' wv' ws' m' hwv' hws' hw' hlp' hm'

private theorem ob_mark_added_step_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {fl gu : List (BitVec 32)} {lit : BitVec 32}
    {T : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont [.bool]}
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hmv : h.max_vars.toNat < 2 * dimacsBound) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hfl : fl.length = h.max_vars.toNat) (hgu : gu.length = 64)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.glue_used gu ⋆ T) m)
    (hk : ∀ (fl' gu' : List (BitVec 32)) (m' : Mem 64),
      fl'.length = h.max_vars.toNat → gu'.length = 64 → gu'[23]? = gu[23]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl' ⋆ array (t := i32) h.glue_used gu' ⋆ T) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
      (Arg.var hp, Arg.var lit, ()) k) m := by
  have hcv32 : h.cur_vars.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hcv (Nat.lt_trans hmv (by decide : 2 * dimacsBound < 2 ^ 32))
  have hnot : ¬ h.cur_vars.toNat ≤ lit.toNat / 2 :=
    Nat.not_le.mpr (Nat.div_lt_of_lt_mul hlit)
  refine wp_call_of_spec _ _ (hMark _ _ _ _ ⟨h, fl, gu, T, hcv32, hfl.symm ▸ hcv, hgu, hm, ?_⟩)
  refine (ite_eq_right (show ¬ h.cur_vars.toNat ≤ BitVec.toNat (Arg.var (t := i32) lit).val / 2
    from hnot)).mpr fun m' hm' => ?_
  dsimp only [Arg.val] at hm' ⊢
  have hgp := ob_mark_gu_props hgu (extGet64Val gu 24 + 1#64)
    (c := ((fl[lit.toNat / 2]?.getD 0#32) &&&
      (if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32)
  exact hk _ _ m' (List.length_set.trans hfl) hgp.1 hgp.2 hm'

public theorem otfsBin_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u : Nat}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {wl2 wu2 nb2 : BitVec 64} {wv2 ws2 wso2 : List (BitVec 32)}
    {cref uip f0 f1 : BitVec 32} {m2 : Mem 64}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hok : OtfsBinOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (huip_lt : uip.toNat < 2 * h.cur_vars.toNat)
    (hiu_cut : idx_u < cut) (hiu_te : idx_u < h.trail_end.toNat)
    (ht_u : (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat)
    (hr_u : vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref)
    (hlev_u : (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hf0_m : f0.toNat ∈ arenaClauseLits vs.arena cref.toNat)
    (hf1_m : f1.toNat ∈ arenaClauseLits vs.arena cref.toNat)
    (hf0_u : f0 ≠ uip) (hf1_u : f1 ≠ uip)
    (hf0_lt : f0.toNat < 2 * h.cur_vars.toNat) (hf1_lt : f1.toNat < 2 * h.cur_vars.toNat)
    (hent_f : (cnfOfClauses F_cur).EntailsClause (cnfClause [f0.toNat, f1.toNat]))
    (hwl2 : wl2.toNat ≤ h.wcap.toNat)
    (hwv2 : wv2.length = 4 * h.max_vars.toNat)
    (hws2 : ws2.length = h.wcap.toNat)
    (hwso2 : wso2.length = 2 * h.max_vars.toNat)
    (hw2 : DeduceCutCoreInvW F0 F_cur cut (((h.set_wlen wl2).set_wusable wu2).set_num_binary nb2)
      { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 })
    (hlp2 : SparseWatchLargePairs0 h vs →
      SparseWatchLargePairs0 (((h.set_wlen wl2).set_wusable wu2).set_num_binary nb2)
        { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 })
    (hm2 :
      let h2 := ((h.set_wlen wl2).set_wusable wu2).set_num_binary nb2
      let vs2 := { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 }
      (Eq (h2.At hp) ⋆ ArrSet h2 otfsBinArrs vs2 ⋆ R) m2)
    (hQ : ∀ (ok : Bool) (h' : FullHdr)
      (flags' arena' wvec' wstk' wsort' gu' : List (BitVec 32)) (m'' : Mem 64),
      let vs' := { vs with flags := flags', arena := arena', watch_vec := wvec',
                            watch_stk := wstk', wsort := wsort', glue_used := gu' }
      OtfsBinHdrPres h h' → OtfsBinOk h' vs' →
      DeduceCutCoreInvW F0 F_cur idx_u h' vs' →
      (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h' vs') →
      arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
      gu'[23]? = vs.glue_used[23]? →
      (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
        arenaClauseGarb arena' r = arenaClauseGarb vs.arena r) →
      (ok = true → h'.confl_type = 1#64 ∧ DeduceConflictOkCut F_cur idx_u h' vs') →
      (Eq (h'.At hp) ⋆ ArrSet h' otfsBinArrs vs' ⋆ R) m'' → Q (ok, ()) m'') :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (Arg.var cref, ())) fun p_h0 =>
       .let_ (Op.mk (.mul i64) (Arg.var p_h0.fst, Arg.imm 4, ())) fun p_h1 =>
       .let_ (Op.mk (.add i64) (Arg.var h.arena, Arg.var p_h1.fst, ())) fun p_h2 =>
       .load i32 (Arg.var p_h2.fst) fun ld_hdr =>
       .let_ (Op.mk (.zext 32 64) (Arg.var cref, ())) fun p_44 =>
       .let_ (Op.mk (.add i64) (Arg.var p_44.fst, Arg.imm 3, ())) fun p_45 =>
       .let_ (Op.mk (.mul i64) (Arg.var p_45.fst, Arg.imm 4, ())) fun p_46 =>
       .let_ (Op.mk (.add i64) (Arg.var h.arena, Arg.var p_46.fst, ())) fun p_47 =>
       .load i32 (Arg.var p_47.fst) fun ld_9 =>
       .call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
         (Arg.var hp, Arg.var ld_9, Arg.var cref, ()) fun _ =>
       .let_ (Op.mk (.zext 32 64) (Arg.var cref, ())) fun p_49 =>
       .let_ (Op.mk (.add i64) (Arg.var p_49.fst, Arg.imm 4, ())) fun p_50 =>
       .let_ (Op.mk (.mul i64) (Arg.var p_50.fst, Arg.imm 4, ())) fun p_51 =>
       .let_ (Op.mk (.add i64) (Arg.var h.arena, Arg.var p_51.fst, ())) fun p_52 =>
       .load i32 (Arg.var p_52.fst) fun ld_10 =>
       .call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
         (Arg.var hp, Arg.var ld_10, Arg.var cref, ()) fun _ =>
       .let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 800, ())) fun p_fl =>
       .load i64 (Arg.var p_fl.fst) fun ld_flp =>
       .group (sig := [[]])
         (fun _Js =>
           Blocks.cons
             (fun _ =>
               .call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
                 (Arg.var hp, Arg.var f0, ()) fun _ =>
               .call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
                 (Arg.var hp, Arg.var f1, ()) fun _ =>
               .call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
                 (Arg.var hp, Arg.var cref, ()) fun p_54 =>
               .let_ (Op.mk (.zext 32 64) (Arg.var p_54.fst, ())) fun p_55 =>
               .let_ (Op.mk (.zext 32 64) (Arg.var cref, ())) fun p_56 =>
               .let_ (Op.mk (.sub i64) (Arg.var p_55.fst, Arg.var p_56.fst, ())) fun p_57 =>
               .call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
                 (Arg.var hp, Arg.var ld_hdr, ()) fun _ =>
               .let_ (Op.mk (.zext 32 64) (Arg.var cref, ())) fun p_58 =>
               .let_ (Op.mk (.mul i64) (Arg.var p_58.fst, Arg.imm 4, ())) fun p_59 =>
               .let_ (Op.mk (.add i64) (Arg.var h.arena, Arg.var p_59.fst, ())) fun p_60 =>
               .let_ (Op.mk (.or i32) (Arg.var ld_hdr, Arg.imm 524288#32, ())) fun p_64 =>
               .store (Arg.var p_64.fst) (Arg.var p_60.fst)
               (.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 472, ())) fun p_65 =>
                .load i64 (Arg.var p_65.fst) fun ld =>
                .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p_57.fst, ())) fun p_66 =>
                .let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 472, ())) fun p_67 =>
                .store (Arg.var p_66.fst) (Arg.var p_67.fst)
                (.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 528, ())) fun p_68 =>
                 .store (Arg.imm (t := i64) 1#64) (Arg.var p_68.fst)
                 (.let_ (Op.mk (.zext 32 64) (Arg.var f0, ())) fun p_69 =>
                  .let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 536, ())) fun p_70 =>
                  .store (Arg.var p_69.fst) (Arg.var p_70.fst)
                  (.let_ (Op.mk (.zext 32 64) (Arg.var f1, ())) fun p_71 =>
                   .let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 544, ())) fun p_72 =>
                   .store (Arg.var p_71.fst) (Arg.var p_72.fst)
                   (.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 176, ())) fun p_73 =>
                    .store (Arg.imm (t := i64) 0xFFFFFFFF#64) (Arg.var p_73.fst)
                    (.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 960, ())) fun p_74 =>
                     .load i64 (Arg.var p_74.fst) fun ld =>
                     .let_ (Op.mk (.add i64) (Arg.var ld, Arg.imm 1#64, ())) fun p_75 =>
                     .let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 960, ())) fun p =>
                     .store (Arg.var p_75.fst) (Arg.var p.fst)
                     (.ret (Arg.imm true, ())))))))))
             Blocks.nil)
         fun Js =>
         .let_ (Op.mk (.and i32) (Arg.var ld_hdr, Arg.imm 4194304#32, ())) fun p_r0 =>
         .let_ (Op.mk (.cmp .eq i32 .bool) (Arg.var p_r0.fst, Arg.imm 0#32, ())) fun p_r1 =>
         .jnz (Arg.var p_r1.fst)
           (.let_ (Op.mk (.lshr i32) (Arg.var uip, Arg.imm 1#32, ())) fun p_u0 =>
            .let_ (Op.mk (.zext 32 64) (Arg.var p_u0.fst, ())) fun p_u1 =>
            .let_ (Op.mk (.mul i64) (Arg.var p_u1.fst, Arg.imm 4, ())) fun p_u2 =>
            .let_ (Op.mk (.add i64) (Arg.var ld_flp, Arg.var p_u2.fst, ())) fun p_dst =>
            .let_ (Op.mk (.lshr i32) (Arg.var uip, Arg.imm 1#32, ())) fun p_v0 =>
            .let_ (Op.mk (.zext 32 64) (Arg.var p_v0.fst, ())) fun p_v1 =>
            .let_ (Op.mk (.mul i64) (Arg.var p_v1.fst, Arg.imm 4, ())) fun p_v2 =>
            .let_ (Op.mk (.add i64) (Arg.var ld_flp, Arg.var p_v2.fst, ())) fun p_src =>
            .load i32 (Arg.var p_src.fst) fun ld_fl =>
            .let_ (Op.mk (.or i32) (Arg.var ld_fl, Arg.imm 16#32, ())) fun p_or =>
            .store (Arg.var p_or.fst) (Arg.var p_dst.fst)
            (.jump Js.fst ()))
           (.jump Js.fst ())) m2 := by
  have hwf := hw.arena.refs_wf cref.toNat hcref
  have hfit : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length :=
    hok.arena_len_arr.symm ▸ Nat.le_trans (Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hok.arena_len_le
  have hcr_lt : cref.toNat < vs.arena.length :=
    ob_lt_add3 (hok.arena_len_arr.symm ▸ Nat.le_trans hwf.1 hok.arena_len_le)
  have hcr3_lt : cref.toNat + 3 < vs.arena.length :=
    ob_add3_k_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hwf.2.1) hfit
  have hcr4_lt : cref.toNat + 4 < vs.arena.length :=
    ob_add3_k_lt (Nat.lt_of_lt_of_le (by decide : 1 < 3) hwf.2.1) hfit
  have huip_fl_bd : uip.toNat / 2 < vs.flags.length :=
    hok.flags_len.symm ▸ Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul huip_lt) hok.cur_vars_le
  have hm2u := ob_carve_unwatch_upd hm2
  refine ob_ld_ar_u32 hcr_lt (ob_sep_u_focus_a hm2u) <|
    ob_ld_ar_u32_add (off := 3) hcr3_lt (ob_sep_u_focus_a hm2u) <|
    ob_unwatch_step_wp hUnw hok hwl2 hwv2 hws2 hw2 hlp2 hm2u
      fun wu3 wv3 ws3 m3 hwv3 hws3 hw3 hlp3 hm3 =>
    ob_ld_ar_u32_add (off := 4) hcr4_lt (ob_sep_u_focus_a hm3) <|
    ob_unwatch_step_wp hUnw hok hwl2 hwv3 hws3 hw3 hlp3 hm3
      fun wu4 wv4 ws4 m4 hwv4 hws4 hw4 hlp4 hm4 =>
    ob_ld_hdr (by decide) (FullHdr.slice_flags _) (ob_sep_assoc_r hm4) ?_
  let h4 := ((h.set_wlen wl2).set_wusable wu4).set_num_binary nb2
  let vs4 := { vs with watch_vec := wv4, watch_stk := ws4, wsort := wso2 }
  let ld_hdr := vs.arena[cref.toNat]'hcr_lt
  let nxt := BitVec.ofNat 32 (arenaNextOff vs.arena h4.arena_len.toNat cref.toNat)
  let gsz := nxt.setWidth 64 - cref.setWidth 64
  have hFin : ∀ (ni5 nr5 : BitVec 64) (fl_c gu_c : List (BitVec 32)) (m_fin : Mem 64),
      let h5 := (((((((h4.set_num_irred ni5).set_num_redundant nr5).set_arena_garbage
        (h.arena_garbage + gsz)).set_confl_type 1#64).set_confl_lit0
        (f0.setWidth 64)).set_confl_lit1 (f1.setWidth 64)).set_confl_ref
        0xFFFFFFFF#64).set_otfs_cnt (h.otfs_cnt + 1#64)
      fl_c.length = h.max_vars.toNat → gu_c.length = 64 → gu_c[23]? = vs.glue_used[23]? →
      (Eq (h5.At hp) ⋆ array (t := i32) h.arena (vs.arena.set cref.toNat (ld_hdr ||| 524288#32)) ⋆
        (array (t := i32) h.flags fl_c ⋆ array (t := i32) h.glue_used gu_c ⋆
          (ArrSet h4 unwatchArrs vs4 ⋆ array (t := i32) h.level vs.level ⋆
            array (t := i32) h.wsort wso2 ⋆ R))) m_fin →
      Q (true, ()) m_fin := by
    intro ni5 nr5 fl_c gu_c m_fin _ hfl_c hgu_c hgu_23 hm_fin
    have hcr_z : (cref.setWidth 64).toNat = cref.toNat := bv32_setWidth64_toNat cref
    have hcr0_bd : (cref.setWidth 64).toNat < vs.arena.length := hcr_z.symm ▸ hcr_lt
    have har_eq : vs.arena.set cref.toNat (ld_hdr ||| 524288#32) =
        vs.arena.set (cref.setWidth 64).toNat
          (vs.arena[(cref.setWidth 64).toNat]'hcr0_bd ||| phGarb) :=
      ob_list_set_congr hcr_z.symm (congrArg (· ||| phGarb)
        (otfsBin_list_idx_congr hcr_lt hcr0_bd hcr_z.symm))
    refine otfsBin_mark_fin (gsz := gsz) (ni5 := ni5) (nr5 := nr5)
      hok hw hcref hng hiu_cut hiu_te ht_u hr_u hlev_u hf0_m hf1_m hf0_u hf1_u hf0_lt hf1_lt
      hent_f hcr0_bd hwl2 hfl_c hwv4 hws4 hwso2 hgu_c hgu_23 hw4 hlp4 ?_ hQ
    dsimp only; rw [otfsBin_carve_unwatch, ← har_eq]; exact ob_sep_unpack_mid hm_fin
  have hm4m := ob_sep_pack_mid hm4
  generalize (ArrSet h4 unwatchArrs vs4 ⋆ array (t := i32) h.level vs.level ⋆
    array (t := i32) h.wsort wso2 ⋆ R) = R_mid at hm4m hFin
  refine wp_join0 (fun ml_fl => ∃ fl_a : List (BitVec 32), fl_a.length = h.max_vars.toNat ∧
    (Eq (h4.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.flags fl_a ⋆
      array (t := i32) h.glue_used vs.glue_used ⋆ R_mid) ml_fl) ?_ ?_
  · rintro _ ml_fl ⟨fl_a, hfl_a, hm_fl⟩
    rw [Blocks.get_here]
    refine ob_mark_added_step_wp (h := h4) hMark hok.max_vars_lt hok.cur_vars_le hfl_a
      hok.glue_used_len hf0_lt (ob_sep_4_to_fg hm_fl) fun fl_b gu_b m_b hfl_b hgu_b hgu_b23
        hm_b => ?_
    refine ob_mark_added_step_wp (h := h4) hMark hok.max_vars_lt hok.cur_vars_le hfl_b hgu_b hf1_lt
      hm_b fun fl_c gu_c m_c hfl_c hgu_c hgu_c23 hm_c => ?_
    have hm_a := ob_sep_fg_to_a hm_c
    refine wp_call_of_spec _ _ (hNext _ _ _ _ ⟨h4, vs.arena, _,
      ⟨hok.arena_len_le, hok.arena_len_arr,
        Nat.lt_trans hok.arena_cap_lt (by decide : 2 * dimacsBound < 2 ^ 62)⟩, hm_a, ?_⟩)
    refine head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_sub rfl rfl ?_
    refine wp_call_of_spec _ _ (hDec _ _ _ _ ⟨h4, _, ob_sep_assoc_r hm_a, fun m_e hm_e => ?_⟩)
    dsimp only [Arg.val] at hm_e
    obtain ⟨ni5, nr5, hdec_rw⟩ := otfsBin_decClauseCountHdr_eq h4 ld_hdr
    rw [hdec_rw] at hm_e
    let hd0 := (h4.set_num_irred ni5).set_num_redundant nr5
    refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_or rfl rfl <|
      wp_store_array (t := i32) (by decide) (ob_addr_u32 h.arena cref) hcr_lt
        (ob_sep_focus2 (ob_sep_assoc_l hm_e)) fun m_s hm_s => ?_
    have hm_s1 : (Eq (hd0.At hp) ⋆
        (array (t := i32) h.arena (vs.arena.set cref.toNat (ld_hdr ||| 524288#32)) ⋆
          (array (t := i32) h.flags fl_c ⋆ array (t := i32) h.glue_used gu_c ⋆ R_mid))) m_s :=
      ob_sep_assoc_r (ob_sep_unfocus2 hm_s)
    have hFin1 := fun m_fin hm_fin =>
      hFin ni5 nr5 fl_c gu_c m_fin hfl_c hgu_c (hgu_c23.trans hgu_b23) (ob_sep_assoc_l hm_fin)
    generalize (array (t := i32) h.arena (vs.arena.set cref.toNat (ld_hdr ||| 524288#32)) ⋆
      (array (t := i32) h.flags fl_c ⋆ array (t := i32) h.glue_used gu_c ⋆ R_mid)) = R_ep
      at hm_s1 hFin1
    let hd1 := hd0.set_arena_garbage (h.arena_garbage + gsz)
    let hd2 := hd1.set_confl_type 1#64
    let hd3 := hd2.set_confl_lit0 (f0.setWidth 64)
    let hd4 := hd3.set_confl_lit1 (f1.setWidth 64)
    let hd5 := hd4.set_confl_ref 0xFFFFFFFF#64
    exact ob_ld_hdr (by decide) (FullHdr.slice_arena_garbage hd0) hm_s1 <|
      head_wp_add rfl rfl <|
      ob_st_hdr (by decide) (FullHdr.slice_arena_garbage hd0)
        (FullHdr.set_arena_garbage_toBytes hd0 _) hm_s1 fun _ hm1 =>
      ob_st_hdr (by decide) (FullHdr.slice_confl_type hd1)
        (FullHdr.set_confl_type_toBytes hd1 _) hm1 fun _ hm2 =>
      head_wp_zext rfl (by decide) <|
      ob_st_hdr (by decide) (FullHdr.slice_confl_lit0 hd2)
        (FullHdr.set_confl_lit0_toBytes hd2 _) hm2 fun _ hm3 =>
      head_wp_zext rfl (by decide) <|
      ob_st_hdr (by decide) (FullHdr.slice_confl_lit1 hd3)
        (FullHdr.set_confl_lit1_toBytes hd3 _) hm3 fun _ hm4 =>
      ob_st_hdr (by decide) (FullHdr.slice_confl_ref hd4)
        (FullHdr.set_confl_ref_toBytes hd4 _) hm4 fun _ hm5 =>
      ob_ld_hdr (by decide) (FullHdr.slice_otfs_cnt hd5) hm5 <|
      head_wp_add rfl rfl <|
      ob_st_hdr (by decide) (FullHdr.slice_otfs_cnt hd5)
        (FullHdr.set_otfs_cnt_toBytes hd5 _) hm5 fun m_fin hm_fin =>
      head_wp_ret rfl (hFin1 m_fin hm_fin)
  · intro Jfl hJfl
    refine head_wp_and rfl rfl <| ob_jnz_eq (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl (hJfl m4 ⟨vs.flags, hok.flags_len, hm4m⟩))
    have hm4f := ob_sep_4_to_f hm4m
    exact head_wp_lshr_imm rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
      head_wp_add rfl rfl <| head_wp_lshr_imm rfl rfl <| head_wp_zext rfl (by decide) <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      wp_load_array (t := i32) (by decide) (ob_addr_u32_shr1 h.flags uip) huip_fl_bd hm4f <|
      head_wp_or rfl rfl <|
      wp_store_array (t := i32) (by decide) (ob_addr_u32_shr1 h.flags uip) huip_fl_bd hm4f
        fun m_f hm_f => head_wp_jump rfl rfl
          (hJfl m_f ⟨_, List.length_set.trans hok.flags_len, ob_sep_f_to_4 hm_f⟩)

@[expose] public noncomputable def otfsBin_scan_expr (ar_ptr lvl_ptr : BitVec 64) (cref uip sz_v
    : BitVec 32)
    (J : Cont [i32, i32, i32]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32, i32]])
    (fun Js_1 =>
      Blocks.cons
        (fun p =>
          Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool) (Arg.var p.snd.fst, Arg.var sz_v, ()))
            fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var cref, ())) fun p_2 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_2.fst, Arg.imm 3, ())) fun p_3 =>
            Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p.snd.fst, ())) fun p_4 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_3.fst, Arg.var p_4.fst, ())) fun p_5 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_5.fst, Arg.imm 4, ())) fun p_6 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ar_ptr, Arg.var p_6.fst, ())) fun p_7 =>
            Expr.load i32 (Arg.var p_7.fst) fun ld =>
            Expr.group (sig := [[i32, i32]])
              (fun Js =>
                Blocks.cons
                  (fun p_8 =>
                    Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p.snd.fst, Arg.imm 1, ()))
                      fun p =>
                    Expr.jump Js_1.fst (Arg.var p_8.fst, Arg.var p.fst, ()))
                  Blocks.nil)
              fun Js_2 =>
              Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool) (Arg.var ld, Arg.var uip, ())) fun p_8 =>
              Expr.jnz (Arg.var p_8.fst)
                (Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var ld, Arg.imm 1, ())) fun p_9 =>
                Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_9.fst, ())) fun p_10 =>
                Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_10.fst, Arg.imm 4, ())) fun p_11 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var lvl_ptr, Arg.var p_11.fst, ()))
                  fun p_12 =>
                Expr.load i32 (Arg.var p_12.fst) fun ld_1 =>
                Expr.let_ (Op.mk (OpCode.cmp .ugt i32 .bool) (Arg.var ld_1, Arg.imm 0, ()))
                  fun p_13 =>
                Expr.jnz (Arg.var p_13.fst)
                  (Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool)
                      (Arg.var p.fst, Arg.imm 4294967295, ())) fun p_14 =>
                  Expr.jnz (Arg.var p_14.fst)
                    (Expr.jump Js_2.fst (Arg.var ld, Arg.imm 4294967295, ()))
                    (Expr.jump J (Arg.var p.fst, Arg.var ld, Arg.var p.snd.fst, ())))
                  (Expr.jump Js_2.fst (Arg.var p.fst, Arg.imm 4294967295, ())))
                (Expr.jump Js_2.fst (Arg.var p.fst, Arg.imm 4294967295, ())))
            (Expr.jump J (Arg.var p.fst, Arg.imm 4294967295, Arg.var p.snd.fst, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 4294967295, Arg.imm 0, ())

public theorem otfsBin_scan_wp {Γ : Env} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    {cref uip sz_v : BitVec 32} {old_sz : Nat}
    (hsz_v : sz_v.toNat = old_sz) (hok : OtfsBinOk h vs)
    (hm : (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆ R) m)
    (hsz_lt_ar : cref.toNat + 3 + old_sz ≤ vs.arena.length)
    (P_lit : BitVec 32 → Prop)
    (hlits_info : ∀ (j : Nat) (hj : j < old_sz),
      let ot := vs.arena[cref.toNat + 3 + j]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
        hsz_lt_ar)
      P_lit ot ∧ ot.toNat < 2 * h.cur_vars.toNat ∧ ot ≠ 0xFFFFFFFF#32)
    (hnodup_j : ∀ (j1 j2 : Nat) (h1 : j1 < old_sz) (h2 : j2 < old_sz), j1 ≠ j2 →
      vs.arena[cref.toNat + 3 + j1]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 _) hsz_lt_ar) ≠
        vs.arena[cref.toNat + 3 + j2]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 _) hsz_lt_ar))
    {J : Cont [i32, i32, i32]}
    (hJ_none : ∀ f0 iv, J (f0, 0xFFFFFFFF#32, iv, ()) m)
    (hJ_found : ∀ (i j : Nat), j < i → i < old_sz →
      let f0 := vs.arena[cref.toNat + 3 + j]?.getD 0#32
      let f1 := vs.arena[cref.toNat + 3 + i]?.getD 0#32
      P_lit f0 → P_lit f1 → f0 ≠ uip → f1 ≠ uip → f0 ≠ f1 →
      0 < (vs.level[f0.toNat / 2]?.getD 0#32).toNat →
      0 < (vs.level[f1.toNat / 2]?.getD 0#32).toNat →
      J (f0, f1, BitVec.ofNat 32 i, ()) m) :
    wp Γ Q X (otfsBin_scan_expr h.arena h.level cref uip sz_v J) m := by
  have h_old_32 : old_sz < 2 ^ 32 := hsz_v ▸ sz_v.isLt
  dsimp only [otfsBin_scan_expr]
  refine wp_while_state_pure (ts := [i32, i32]) (α := BitVec 32 × Nat)
    (fun st => (st.1, BitVec.ofNat 32 st.2, ())) (fun st => old_sz - st.2)
    (fun st => st.2 ≤ old_sz ∧
      (st.1 = 0xFFFFFFFF#32 ∨ ∃ j < st.2,
        st.1 = vs.arena[cref.toNat + 3 + j]?.getD 0#32 ∧
        st.1 ≠ uip ∧ 0 < (vs.level[st.1.toNat / 2]?.getD 0#32).toNat)) ?_ ?_
  · intro Js hJs
    exact head_wp_jump rfl rfl (hJs (0xFFFFFFFF#32, 0) ⟨Nat.zero_le _, Or.inl rfl⟩)
  · rintro Js ⟨f0, i⟩ ⟨hile, hf0⟩ ih
    dsimp only; rw [Blocks.get_here]; dsimp only
    have hi32 : (BitVec.ofNat 32 i).toNat = i := bv32_ofNat_toNat (Nat.lt_of_le_of_lt hile h_old_32)
    refine ob_jnz_ult (fun hlt => ?_) (fun _ => head_wp_jump rfl rfl (hJ_none f0 _))
    have hilt : i < old_sz := hsz_v ▸ hi32 ▸ hlt
    have hbi : cref.toNat + 3 + i < vs.arena.length := ob_add3_k_lt hilt hsz_lt_ar
    obtain ⟨hot_mem, hot_lt, _⟩ := hlits_info i hilt
    let ot := vs.arena[cref.toNat + 3 + i]'hbi
    have hot_get : ot = vs.arena[cref.toNat + 3 + i]?.getD 0#32 := by
      dsimp only [ot]; rw [List.getElem?_eq_getElem hbi, Option.getD_some]
    have hot_lvl : ot.toNat / 2 < vs.level.length :=
      hok.level_len.symm ▸ Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hot_lt) hok.cur_vars_le
    refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
      head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      wp_load_array (t := i32) (by decide)
        ((ob_addr_cr3_j h.arena cref (BitVec.ofNat 32 i)).trans (by rw [hi32])) hbi
        (ob_sep_assoc_r hm) ?_
    let P_nxt (f0' : BitVec 32) : Prop :=
      f0' = 0xFFFFFFFF#32 ∨ ∃ j < i + 1,
        f0' = vs.arena[cref.toNat + 3 + j]?.getD 0#32 ∧
        f0' ≠ uip ∧ 0 < (vs.level[f0'.toNat / 2]?.getD 0#32).toNat
    have hKeep : P_nxt f0 := hf0.imp_right fun ⟨j, hj, h⟩ => ⟨j, Nat.lt_succ_of_lt hj, h⟩
    refine wp_join_group (ts := [i32, i32]) (fun p ml => ml = m ∧ P_nxt p.1) ?_ ?_
    · rintro _ ⟨f0', _, ⟨⟩⟩ ml ⟨rfl, hf0'⟩
      rw [Blocks.get_here]
      refine head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
      dsimp only [Arg.val, vals]
      change Js (f0', BitVec.ofNat 32 i + BitVec.ofNat 32 1, ()) ml
      rw [← BitVec.ofNat_add]
      exact ih (f0', i + 1) (Nat.sub_lt_sub_left hilt (Nat.lt_succ_self i))
        ⟨Nat.succ_le_of_lt hilt, hf0'⟩
    · intro J2 hJ2
      refine ob_jnz_ne (fun hot_ne => ?_)
        (fun _ => head_wp_jump rfl rfl (hJ2 (f0, 0xFFFFFFFF#32, ()) m ⟨rfl, hKeep⟩))
      refine head_wp_lshr_imm rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
        head_wp_add rfl rfl <|
        wp_load_array (t := i32) (by decide) (ob_addr_u32_shr1 h.level ot) hot_lvl
          (ob_sep_focus2 hm) <|
        ob_jnz_ugt (fun hpos => ?_)
          (fun _ => head_wp_jump rfl rfl (hJ2 (f0, 0xFFFFFFFF#32, ()) m ⟨rfl, hKeep⟩))
      have hpos_ot : 0 < (vs.level[ot.toNat / 2]?.getD 0#32).toNat := by
        rw [List.getElem?_eq_getElem hot_lvl, Option.getD_some]; exact hpos
      refine ob_jnz_eq
        (fun _ => head_wp_jump rfl rfl (hJ2 (ot, 0xFFFFFFFF#32, ()) m
          ⟨rfl, Or.inr ⟨i, Nat.lt_succ_self i, hot_get, hot_ne, hpos_ot⟩⟩))
        (fun hf0_ne => ?_)
      rcases hf0 with rfl | ⟨j, hj, rfl, hju, hjl⟩
      · exact absurd rfl hf0_ne
      · have hjlt : j < old_sz := Nat.lt_trans hj hilt
        have hbj : cref.toNat + 3 + j < vs.arena.length := ob_add3_k_lt hjlt hsz_lt_ar
        have hj_get : vs.arena[cref.toNat + 3 + j]?.getD 0#32 = vs.arena[cref.toNat + 3 + j]'hbj :=
          by rw [List.getElem?_eq_getElem hbj, Option.getD_some]
        have hf_ne : vs.arena[cref.toNat + 3 + j]?.getD 0#32 ≠ ot := by
          rw [hj_get]; exact hnodup_j j i hjlt hilt (Nat.ne_of_lt hj)
        have hj_info := hlits_info j hjlt; rw [← hj_get] at hj_info
        refine head_wp_jump rfl rfl ?_
        dsimp only [Arg.val, vals]
        rw [show vs.arena[cref.toNat + 3 + i]'hbi = vs.arena[cref.toNat + 3 + i]?.getD 0#32 from
          hot_get]
        exact hJ_found i j hj hilt hj_info.1 (hot_get ▸ hot_mem)
          hju (hot_get ▸ hot_ne) (hot_get ▸ hf_ne) hjl (hot_get ▸ hpos_ot)

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
