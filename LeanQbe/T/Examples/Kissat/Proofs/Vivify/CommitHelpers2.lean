/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers2
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.CommitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shrink, Loops & Push-Watch Helpers for `kissat_vivify_commit` (`Proofs.Vivify.CommitHelpers2`)

Provides the `3 ≤ olen` branch WP proofs for `kissat_vivify_commit`:
1. Pure `CoreWitnessInv` / `BitVec` / `viv_commit_shrink_cw` (arbitrary `cur_level` with
   `NonActiveReason`) and `viv_commit_shrink_post`.
2. Exposed `Expr` definitions (`vivCommitCopyLoopExpr`, `vivCommitElimCIfExpr`,
   `vivCommitMarkAddedIfExpr`, `vivCommitPushTwoExpr`, `vivCommitNhdrFlagsExpr`,
   `vivCommitShrinkExpr`).
3. Copy loop, flags update loops, push-watch pair + OOM backtrack, and combined shrink entrypoint.

Zero `Proof.*` imports, zero `FullMem`, zero `public section`, pure `FC.Head` + `MemLemmas` proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open LeanQbe.T.Examples.Kissat.Proofs.Lib
open Std.Internal.Sat Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat`, `BitVec`, Separation & `FC.Head` Micro-Kit -/

private theorem vc_ne_add_pos {a k : Nat} (hk : 0 < k) : a + k ≠ a :=
  Nat.ne_of_gt (Nat.lt_add_of_pos_right hk)
private theorem vc_add_ne_add {a b c : Nat} (h : b ≠ c) : a + b ≠ a + c :=
  fun e => h (Nat.add_left_cancel e)
private theorem vc_c2_lt_c3_sub1 {c old : Nat} (ho : 1 ≤ old) : c + 2 < c + 3 + old - 1 :=
  Nat.lt_sub_of_add_lt (Nat.add_assoc c 2 1 ▸
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 1))
      (Nat.add_le_add_left ho (c + 3)))
private theorem vc_c1_lt_c3_sub1 {c old : Nat} (ho : 1 ≤ old) : c + 1 < c + 3 + old - 1 :=
  Nat.lt_trans (Nat.add_lt_add_left (by decide : 1 < 2) c) (vc_c2_lt_c3_sub1 ho)
private theorem vc_c_lt_c3_sub1 {c old : Nat} (ho : 1 ≤ old) : c < c + 3 + old - 1 :=
  Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 1)) (vc_c1_lt_c3_sub1 ho)
private theorem vc_lt_add3_sub1 {c j n old : Nat} (hj : j < n) (hn : n < old) :
    c + 3 + j < c + 3 + old - 1 :=
  Nat.lt_sub_of_add_lt (Nat.add_assoc (c + 3) j 1 ▸
    Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj) hn) (c + 3))
private theorem vc_lt_sub1 {a b c : Nat} (hb : 0 < b) (h : a + b ≤ c) : a + b - 1 < c :=
  Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le hb (Nat.le_add_left b a)) (by decide)) h
private theorem vc_add_lt_of_le {a b c d : Nat} (h1 : b < c) (h2 : a + c ≤ d) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 a) h2
private theorem vc_ite_t {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)
private theorem vc_ite_f {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)
private theorem vc_sep5_3 {A B C D E : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) :
    (C ⋆ (A ⋆ B ⋆ D ⋆ E)) m := by
  rw [sep_comm (A ⋆ B) C, sep_assoc C (A ⋆ B) D, sep_assoc C (A ⋆ B ⋆ D) E] at h; exact h
private theorem vc_ofNat64_sw32 (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, Common.bv32_setWidth64_toNat,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem vc_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  congr 1; rw [← Common.bv64_mul4_eq, Common.bv32_setWidth64_toNat]; rfl
private theorem vc_addr_ck (base : BitVec 64) (c : BitVec 32) (k : Nat) :
    base + (c.setWidth 64 + BitVec.ofNat 64 k) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (c.toNat + k)) := by
  congr 1
  change (c.setWidth 64 + BitVec.ofNat 64 k) * 4#64 = BitVec.ofNat 64 (4 * (c.toNat + k))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, vc_ofNat64_sw32, BitVec.mul_comm]
private theorem vc_addr_c3i (base : BitVec 64) (c i : BitVec 32) :
    base + (c.setWidth 64 + 3#64 + i.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (c.toNat + 3 + i.toNat)) := by
  congr 1
  change (c.setWidth 64 + 3#64 + i.setWidth 64) * 4#64 =
    BitVec.ofNat 64 (4 * (c.toNat + 3 + i.toNat))
  rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_add, vc_ofNat64_sw32, vc_ofNat64_sw32,
    BitVec.mul_comm]
private theorem vc_addr_c3sub1 (base : BitVec 64) (c s : BitVec 32) :
    base + (c.setWidth 64 + 3#64 + s.setWidth 64 - 1#64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (c.toNat + 3 + s.toNat - 1)) := by
  have h1 : 1 ≤ c.toNat + 3 + s.toNat :=
    Nat.le_trans (by decide : 1 ≤ 3)
      (Nat.le_trans (Nat.le_add_left 3 c.toNat) (Nat.le_add_right _ _))
  congr 1
  have hsub : c.setWidth 64 + 3#64 + s.setWidth 64 - 1#64 =
      BitVec.ofNat 64 (c.toNat + 3 + s.toNat - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : c.toNat + 3 + s.toNat < 2 ^ 64 :=
      Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right c.isLt 3) s.isLt) (by decide)
    have h3 : (c.setWidth 64 + 3#64).toNat = c.toNat + 3 := by
      rw [BitVec.toNat_add, Common.bv32_setWidth64_toNat,
        show (3#64 : BitVec 64).toNat = 3 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right c.isLt 3) (by decide))]
    have hsum : (c.setWidth 64 + 3#64 + s.setWidth 64).toNat = c.toNat + 3 + s.toNat := by
      rw [BitVec.toNat_add, h3, Common.bv32_setWidth64_toNat, Nat.mod_eq_of_lt hlt]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hsum.symm ▸ h1)), hsum,
      show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt)]
  change (c.setWidth 64 + 3#64 + s.setWidth 64 - 1#64) * 4#64 =
    BitVec.ofNat 64 (4 * (c.toNat + 3 + s.toNat - 1))
  rw [hsub, BitVec.ofNat_mul, BitVec.mul_comm]

section SepKit
variable {A B C D E : Mem 64 → Prop} {m : Mem 64}
private theorem vc_sep_f1 (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rw [sep_assoc] at h; exact h
private theorem vc_sep_u1 (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := by rw [← sep_assoc] at h; exact h
private theorem vc_sep4_2 (h : (A ⋆ B ⋆ C ⋆ D) m) : (B ⋆ (A ⋆ C ⋆ D)) m := by
  rw [sep_comm A B, sep_assoc B A C, sep_assoc B (A ⋆ C) D] at h; exact h
private theorem vc_sep4_2u (h : (B ⋆ (A ⋆ C ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m := by
  rw [← sep_assoc B (A ⋆ C) D, ← sep_assoc B A C, sep_comm B A] at h; exact h
private theorem vc_sep5_23 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (B ⋆ C ⋆ (A ⋆ D ⋆ E)) m := by
  rw [sep_comm A B, sep_assoc B A C, sep_comm A C, ← sep_assoc B C A,
    sep_assoc (B ⋆ C) A D, sep_assoc (B ⋆ C) (A ⋆ D) E] at h; exact h
private theorem vc_sep5_23u (h : (B ⋆ C ⋆ (A ⋆ D ⋆ E)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E) m := by
  rw [← sep_assoc (B ⋆ C) (A ⋆ D) E, ← sep_assoc (B ⋆ C) A D, sep_assoc B C A,
    sep_comm C A, ← sep_assoc B A C, sep_comm B A] at h; exact h
private theorem vc_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem vc_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem vc_ld_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ hm)
private theorem vc_hdr_ld_base {h : FullHdr} {hp val : BitVec 64} {off : Nat}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h.At hp = m) : loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m := hh; rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem vc_hdr_st_base {h0 h1 : FullHdr} {hp v0 v : BitVec 64} {off : Nat}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At hp = m) : storeOk m i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h1.At hp) (storeMem m i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := FC.bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h0.toBytes m := hh; rw [hsp] at hm1
  have hr := store_cell64 v hm1; refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hu, FC.bytes_slice_replace hp h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2
end SepKit

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
private theorem vc_jnz_ult {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult i32 .bool (by decide), (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem vc_jnz_uge {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val ≥ b.val → wp Γ Q X e₁ m) (hF : ¬(a.val ≥ b.val) → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .uge i32 .bool (by decide), (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun h => hT (BitVec.le_def.mpr (of_decide_eq_true h)))
    (fun h => hF fun hge => of_decide_eq_false h (BitVec.le_def.mp hge))
private theorem vc_jnz_eq {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq i32 .bool (by decide), (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))
private theorem vc_jnz_ne {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne i32 .bool (by decide), (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (bne_eq_false_iff_eq.mp h))
private theorem vc_wp_ld_hdr {h : FullHdr} {hp val : BitVec 64} {off : Nat} {A B : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ A ⋆ B) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl ⟨val, vc_ld_l hm fun a => vc_ld_l a (vc_hdr_ld_base hoff hs), hk⟩
private theorem vc_wp_st_hdr {h0 h1 : FullHdr} {hp v0 : BitVec 64} {v : Arg Val i64} {off : Nat}
    {A B : Mem 64 → Prop} {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h0.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++
      h0.toBytes.drop (off + 8) = h1.toBytes)
    (hm : (Eq (h0.At hp) ⋆ A ⋆ B) m) (hk : ∀ m', (Eq (h1.At hp) ⋆ A ⋆ B) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .store (t := i64) v (.var p.fst) k) m :=
  head_wp_add rfl rfl <|
    let r := vc_st_l hm fun a => vc_st_l a (vc_hdr_st_base hoff hs hu); ⟨r.1, hk _ r.2⟩
private theorem vc_wp_ld32_c3i {base : BitVec 64} {c i v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * (c.toNat + 3 + i.toNat))) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var c, ())⟩ fun p0 =>
      .let_ ⟨.add i64, (.var p0.fst, .imm 3, ())⟩ fun p1 =>
      .let_ ⟨.zext 32 64, (.var i, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var p1.fst, .var p2.fst, ())⟩ fun p3 =>
      .let_ ⟨.mul i64, (.var p3.fst, .imm 4, ())⟩ fun p4 =>
      .let_ ⟨.add i64, (.var base, .var p4.fst, ())⟩ fun p5 => .load i32 (.var p5.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl
      ⟨v, (vc_addr_c3i base c i).symm ▸ hl, hk⟩
private theorem vc_wp_st32_ck {base : BitVec 64} {c : BitVec 32} {off : Nat} {v : Arg Val i32}
    {ar : List (BitVec 32)} {Rf : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hi : c.toNat + off < ar.length) (hm : (array (t := i32) base ar ⋆ Rf) m)
    (hk : ∀ m', (array (t := i32) base (ar.set (c.toNat + off) v.val) ⋆ Rf) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var c, ())⟩ fun p0 =>
      .let_ ⟨.add i64, (.var p0.fst, .imm (BitVec.ofNat 64 off), ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.fst, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.fst, ())⟩ fun p3 => .store (t := i32) v (.var p3.fst) k)
      m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <|
      let r := store_array v.val (by decide) hi hm
      ⟨(vc_addr_ck base c off).symm ▸ r.1, hk _ ((vc_addr_ck base c off).symm ▸ r.2)⟩
end HeadKit

/-! ## 1. Pure Helpers, Arbitrary-Level Shrink Invariant & Postcondition -/

public theorem viv_commit_cw_with_watches {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hcw : CoreWitnessInv F0 F_cur h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hcl : h'.cur_level = h.cur_level) (hte : h'.trail_end = h.trail_end)
    (hinc : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (hval : vs'.values = vs.values) (hlvl : vs'.level = vs.level)
    (hrsn : vs'.reason = vs.reason) (htrl : vs'.trail = vs.trail)
    (htpos : vs'.trail_pos = vs.trail_pos) (hftrl : vs'.frame_trail = vs.frame_trail)
    (har : vs'.arena = vs.arena)
    (hmw : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk) :
    CoreWitnessInv F0 F_cur h' vs' :=
  { ext_sound := by rw [hcv]; exact hcw.ext_sound
    inconsistent_sound := hinc
    arena := by rw [hcv, hal, har]; exact hcw.arena
    watches := hmw
    cur_level_le := by rw [hcl, hte]; exact hcw.cur_level_le
    trail_lits_lt := fun i hi => by rw [htrl, hcv]; rw [hte] at hi; exact hcw.trail_lits_lt i hi
    trail_vars_nodup := fun i j hi hj hdiv => by
      rw [htrl] at hdiv; rw [hte] at hi hj; exact hcw.trail_vars_nodup i j hi hj hdiv
    vals_domain := fun l hl => by rw [hval]; rw [hcv] at hl; exact hcw.vals_domain l hl
    vals_neg_iff := fun l hl => by rw [hval]; rw [hcv] at hl; exact hcw.vals_neg_iff l hl
    trail_vals_true := fun i hi => by
      rw [hval, htrl]; rw [hte] at hi; exact hcw.trail_vals_true i hi
    vals_pos_on_trail := fun l hl hv hlv => by
      rw [hcv] at hl; rw [hval] at hv; rw [hlvl] at hlv; rw [hte, htrl]
      exact hcw.vals_pos_on_trail l hl hv hlv
    vals_lvl_le := fun l hl hv => by
      rw [hcv] at hl; rw [hval] at hv; rw [hlvl, hcl]; exact hcw.vals_lvl_le l hl hv
    dec_earliest := fun i j hi hj => by
      rw [hlvl, htrl, hrsn]; rw [hte] at hi hj; exact hcw.dec_earliest i j hi hj
    levels_inhabited := fun L h1 hL => by
      rw [hlvl, htrl, hte]; rw [hcl] at hL; exact hcw.levels_inhabited L h1 hL
    vals_level0_sound := fun l hl hv h0 => by
      rw [hcv] at hl; rw [hval] at hv; rw [hlvl] at h0; exact hcw.vals_level0_sound l hl hv h0
    trail_pos_inv := fun i hi => by rw [htpos, htrl]; rw [hte] at hi; exact hcw.trail_pos_inv i hi
    vals_level0_rsn_none := fun l hl hv h0 => by
      rw [hcv] at hl; rw [hval] at hv; rw [hlvl] at h0; rw [hrsn]
      exact hcw.vals_level0_rsn_none l hl hv h0
    frame_trail_lt := fun L hL => by
      rw [hftrl, hte]; rw [hcl] at hL; exact hcw.frame_trail_lt L hL
    frame_trail_mono := fun L1 L2 h12 h2 => by
      rw [hftrl]; rw [hcl] at h2; exact hcw.frame_trail_mono L1 L2 h12 h2
    frame_trail_before_lt := fun L h1 hL i hi => by
      rw [hlvl, htrl]; rw [hftrl] at hi; rw [hcl] at hL
      exact hcw.frame_trail_before_lt L h1 hL i hi
    reason_inv := fun idx hi => by
      rw [htrl, hrsn, hcv, hal, har, hlvl, hval]; rw [hte] at hi; exact hcw.reason_inv idx hi
    reason_lit_mem := fun idx hi => by
      rw [htrl, hrsn, har]; rw [hte] at hi; exact hcw.reason_lit_mem idx hi
    srch_ok := by rw [har, hal]; exact hcw.srch_ok }

private theorem viv_commit_pw_mask_bit31 (x : BitVec 32) :
    (x &&& 2147483647#32) &&& 2147483648#32 = 0#32 := by
  rw [BitVec.and_assoc, show (2147483647#32 &&& 2147483648#32 : BitVec 32) = 0#32 from rfl,
    BitVec.and_zero]

private theorem viv_commit_pw_mask_ne_ff (x : BitVec 32) :
    x &&& 2147483647#32 ≠ 4294967295#32 := fun h => by
  have := congrArg (· &&& 2147483648#32) h
  rw [viv_commit_pw_mask_bit31] at this; exact absurd this (by decide)

private theorem viv_commit_shrink_cw
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h2 : FullHdr} {vs2 : ArrVals}
    {cref nsz : Nat} {arL ar_final : List (BitVec 32)} {nhdr : BitVec 32}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivCommitArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2) (hnd2 : ArenaVarsNodup h2.arena_len.toNat vs2.arena)
    (hna2 : NonActiveReason h2 vs2 cref) (hdm2 : h2.dense_mode = 0#64)
    (href : cref ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hgarb : arenaClauseGarb vs2.arena cref = false)
    (hnsz3 : 3 ≤ nsz) (hnsz_lt : nsz < arenaClauseSize vs2.arena cref)
    (harL_len : arL.length = vs2.arena.length)
    (houtL : ∀ q, q < cref + 3 ∨ cref + 3 + nsz ≤ q → arL[q]? = vs2.arena[q]?)
    (harf_eq : ar_final = (if arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
      then ((arL.set (cref + 2) (BitVec.ofNat 32 nsz)).set (cref + 1) 2#32).set
        (cref + 3 + arenaClauseSize vs2.arena cref - 1) 4294967295#32
      else (arL.set (cref + 2) (BitVec.ofNat 32 nsz)).set (cref + 1) 2#32).set cref nhdr)
    (hbits : let mid := if arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
               then arenaHdr vs2.arena cref ||| 8388608#32 else arenaHdr vs2.arena cref
             nhdr &&& 524288#32 = mid &&& 524288#32 ∧
               nhdr &&& 8388608#32 = mid &&& 8388608#32 ∧
               nhdr &&& 4194304#32 = mid &&& 4194304#32 ∧
               nhdr &&& 2097152#32 = mid &&& 2097152#32 ∧
               nhdr &&& 16777216#32 = mid &&& 16777216#32)
    (hlits_lt : ∀ l ∈ arenaClauseLits ar_final cref, l < 2 * h2.cur_vars.toNat)
    (hlits_nd : (List.map (· / 2) (arenaClauseLits ar_final cref)).Nodup)
    (hlits_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar_final cref))) :
    let vs' := { vs2 with arena := ar_final }
    ArrLensOk h2 vivCommitArrs vs' ∧ CoreWitnessInv F0 F_cur h2 vs' ∧
      ArenaVarsNodup h2.arena_len.toNat ar_final ∧
      arenaClauseRefs ar_final h2.arena_len.toNat = arenaClauseRefs vs2.arena h2.arena_len.toNat ∧
      cref ∈ arenaClauseRefs ar_final h2.arena_len.toNat ∧
      arenaClauseGarb ar_final cref = false := by
  intro vs'
  have har2_cap : vs2.arena.length = h2.arena_cap.toNat := hlen2 .arena (by decide)
  have hal_len : h2.arena_len.toNat ≤ vs2.arena.length := har2_cap.symm ▸ hb2.arena_len_le
  have hal_2bd : h2.arena_len.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hb2.arena_len_le hb2.arena_cap_lt
  have hal_bd : h2.arena_len.toNat < 2 ^ 32 := Nat.lt_trans hal_2bd (by unfold dimacsBound; decide)
  have hcv_bd : h2.cur_vars.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hb2.cur_vars_le hb2.max_vars_lt
  have hcb := viv_arena_clause_bounds hcw2.arena hal_len hal_2bd hcv_bd href hgarb
  let old_sz := arenaClauseSize vs2.arena cref
  have hcref_end_le : cref + 3 + old_sz ≤ h2.arena_len.toNat := hcb.1
  have hnxt_le : cref + 3 + old_sz ≤ vs2.arena.length := Nat.le_trans hcref_end_le hal_len
  have hold1 : 1 ≤ old_sz :=
    Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_of_lt (Nat.lt_of_le_of_lt hnsz3 hnsz_lt))
  have hc2_lt : cref + 2 < vs2.arena.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) cref)
      (Nat.le_add_right _ _)) hnxt_le
  have hc1_lt : cref + 1 < vs2.arena.length :=
    Nat.lt_trans (Nat.add_lt_add_left (by decide : 1 < 2) cref) hc2_lt
  have hc_lt : cref < vs2.arena.length :=
    Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 1)) hc1_lt
  let ar_pre := if arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
    then ((arL.set (cref + 2) (BitVec.ofNat 32 nsz)).set (cref + 1) 2#32).set
      (cref + 3 + old_sz - 1) 4294967295#32
    else (arL.set (cref + 2) (BitVec.ofNat 32 nsz)).set (cref + 1) 2#32
  have hpre_len : ar_pre.length = vs2.arena.length := by
    dsimp only [ar_pre]
    by_cases h0 : arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
    · rw [vc_ite_t h0]; simp only [List.length_set, harL_len]
    · rw [vc_ite_f h0]; simp only [List.length_set, harL_len]
  have hlen' : ar_final.length = vs2.arena.length := by
    rw [harf_eq]; simp only [List.length_set]; exact hpre_len
  have harf_hdr : ar_final[cref]? = some nhdr := by
    rw [harf_eq, List.getElem?_set_self (show cref < ar_pre.length from hpre_len.symm ▸ hc_lt)]
  have hpre_at : ∀ q, q ≠ cref + 1 → q ≠ cref + 2 →
      (q ≠ cref + 3 + old_sz - 1 ∨ arenaHdr vs2.arena cref &&& 8388608#32 ≠ 0#32) →
      ar_pre[q]? = arL[q]? := by
    intro q hne1 hne2 hor; dsimp only [ar_pre]
    by_cases h0 : arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
    · rw [vc_ite_t h0]
      have hne_e : cref + 3 + old_sz - 1 ≠ q :=
        hor.elim Ne.symm fun hnz => absurd h0 hnz
      rw [List.getElem?_set_ne hne_e, List.getElem?_set_ne hne1.symm,
        List.getElem?_set_ne hne2.symm]
    · rw [vc_ite_f h0, List.getElem?_set_ne hne1.symm, List.getElem?_set_ne hne2.symm]
  have harf_sz : ar_final[cref + 2]? = some (BitVec.ofNat 32 nsz) := by
    rw [harf_eq, List.getElem?_set_ne (vc_ne_add_pos (by decide)).symm]
    show ar_pre[cref + 2]? = some (BitVec.ofNat 32 nsz); dsimp only [ar_pre]
    by_cases h0 : arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
    · rw [vc_ite_t h0, List.getElem?_set_ne (Nat.ne_of_gt (vc_c2_lt_c3_sub1 hold1)),
        List.getElem?_set_ne (vc_add_ne_add (by decide)),
        List.getElem?_set_self (harL_len.symm ▸ hc2_lt)]
    · rw [vc_ite_f h0, List.getElem?_set_ne (vc_add_ne_add (by decide)),
        List.getElem?_set_self (harL_len.symm ▸ hc2_lt)]
  have hout_fin : ∀ q, q < cref ∨ cref + 3 + old_sz ≤ q → ar_final[q]? = vs2.arena[q]? := by
    intro q hq
    have hne0 : cref ≠ q := hq.elim Nat.ne_of_gt fun h =>
      Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
        (Nat.le_trans (Nat.le_add_right _ _) h))
    have hne1 : q ≠ cref + 1 := hq.elim
      (fun h => Nat.ne_of_lt (Nat.lt_trans h (Nat.lt_succ_self _)))
      fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (by decide : 1 < 3) cref) (Nat.le_add_right _ _)) h)
    have hne2 : q ≠ cref + 2 := hq.elim (fun h => Nat.ne_of_lt (Nat.lt_trans h
        (Nat.lt_add_of_pos_right (by decide : 0 < 2))))
      fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (by decide : 2 < 3) cref) (Nat.le_add_right _ _)) h)
    have hne_e : q ≠ cref + 3 + old_sz - 1 := hq.elim
      (fun h => Nat.ne_of_lt (Nat.lt_trans h (vc_c_lt_c3_sub1 hold1)))
      fun h => Nat.ne_of_gt (vc_lt_sub1 hold1 h)
    rw [harf_eq, List.getElem?_set_ne hne0]
    show ar_pre[q]? = vs2.arena[q]?
    rw [hpre_at q hne1 hne2 (Or.inl hne_e)]
    exact houtL q (hq.imp (fun h => Nat.lt_trans h (Nat.lt_add_of_pos_right (by decide : 0 < 3)))
      (fun h => Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hnsz_lt) _) h))
  have harf_mid_ne : ∀ i, cref + 3 + nsz ≤ i → i < cref + 3 + old_sz →
      i ≠ cref + 3 + old_sz - 1 ∨ arenaHdr vs2.arena cref &&& 8388608#32 ≠ 0#32 →
      ar_final[i]?.getD 4294967295#32 ≠ 4294967295#32 := by
    intro i hi1 hi2 hor
    have hc3_le : cref + 3 ≤ i := Nat.le_trans (Nat.le_add_right _ nsz) hi1
    have hi_pre : ar_final[i]? = arL[i]? := by
      rw [harf_eq, List.getElem?_set_ne (Nat.ne_of_lt
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hc3_le))]
      exact hpre_at i
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) cref) hc3_le))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) cref) hc3_le))
        hor
    rw [hi_pre, houtL i (Or.inr hi1)]
    have hj_lt : i - (cref + 3) < old_sz := Nat.sub_lt_left_of_lt_add hc3_le hi2
    have hne := hcb.2.2.2.2.2.2.2.1 (i - (cref + 3)) hj_lt
    rw [Nat.add_sub_of_le hc3_le] at hne
    have hv : vs2.arena[i]? = some (vs2.arena[i]'(Nat.lt_of_lt_of_le hi2 hnxt_le)) :=
      List.getElem?_eq_getElem _
    rw [hv] at hne ⊢; exact hne
  have hshrk0 : arenaHdr vs2.arena cref &&& 8388608#32 = 0#32 →
      ar_final[cref + 3 + old_sz - 1]? = some 4294967295#32 ∧
      ∀ i, cref + 3 + nsz ≤ i → i < cref + 3 + old_sz - 1 →
        ar_final[i]?.getD 4294967295#32 ≠ 4294967295#32 := by
    intro h0
    refine ⟨?_, fun i hi1 hi2 => harf_mid_ne i hi1
      (Nat.lt_of_lt_of_le hi2 (Nat.sub_le _ 1)) (Or.inl (Nat.ne_of_lt hi2))⟩
    rw [harf_eq, List.getElem?_set_ne (Nat.ne_of_lt (vc_c_lt_c3_sub1 hold1)), vc_ite_t h0,
      List.getElem?_set_self (by
        simp only [List.length_set, harL_len]; exact vc_lt_sub1 hold1 hnxt_le)]
  have hshrk1 : arenaHdr vs2.arena cref &&& 8388608#32 ≠ 0#32 →
      ∀ i, cref + 3 + nsz ≤ i → i < cref + 3 + old_sz →
        ar_final[i]?.getD 4294967295#32 ≠ 4294967295#32 :=
    fun hnz i hi1 hi2 => harf_mid_ne i hi1 hi2 (Or.inr hnz)
  have hglue := viv_shrink_glue_inv hal_len hal_bd hlen' hcw2.arena hnd2 href
    hnsz3 hnsz_lt nhdr harf_hdr hbits harf_sz hshrk0 hshrk1 hout_fin
    hlits_lt hlits_nd hlits_ent
  have hout_other : ∀ r ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat, r ≠ cref →
      ∀ q, r ≤ q → q < r + 3 + arenaClauseSize vs2.arena r → ar_final[q]? = vs2.arena[q]? := by
    intro r hr hne q hq1 hq2
    have hwf_r := hcw2.arena.refs_wf r hr; have hwf_c := hcw2.arena.refs_wf cref href
    apply hout_fin
    rcases Forward.arenaRefs_disjoint hr href hne with hrc | hcr
    · exact Or.inl (Nat.lt_of_lt_of_le hq2 (Nat.le_trans hwf_r.2.2.1 hrc))
    · exact Or.inr (Nat.le_trans hwf_c.2.2.1 (Nat.le_trans hcr hq1))
  have hdisj : ∀ r ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat, r ≠ cref →
      arenaClauseLits ar_final r = arenaClauseLits vs2.arena r ∧
      arenaClauseGarb ar_final r = arenaClauseGarb vs2.arena r := by
    intro r hr hne
    have hwf_r := hcw2.arena.refs_wf r hr
    have hr3 : r + 3 ≤ r + 3 + arenaClauseSize vs2.arena r := Nat.le_add_right _ _
    have hhdr_r : arenaHdr ar_final r = arenaHdr vs2.arena r := by
      unfold arenaHdr
      rw [hout_other r hr hne r (Nat.le_refl _)
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hr3)]
    have hsz_r : arenaClauseSize ar_final r = arenaClauseSize vs2.arena r := by
      unfold arenaClauseSize
      rw [hout_other r hr hne (r + 2) (Nat.le_add_right r 2)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) r) hr3)]
    have hgarb_r : arenaClauseGarb ar_final r = arenaClauseGarb vs2.arena r := by
      unfold arenaClauseGarb; rw [hhdr_r]
    have hlits_r : arenaClauseLits ar_final r = arenaClauseLits vs2.arena r :=
      Dense.arenaClauseLits_eq_of_hold
        (Nat.le_trans hwf_r.2.2.1 (Nat.le_trans hwf_r.2.2.2.1 hal_len))
        (by rw [hlen', hsz_r]; exact Nat.le_trans hwf_r.2.2.1 (Nat.le_trans hwf_r.2.2.2.1 hal_len))
        hsz_r fun j hj => hout_other r hr hne (r + 3 + j)
          (Nat.le_trans (Nat.le_add_right r 3) (Nat.le_add_right _ j)) (Nat.add_lt_add_left hj _)
    exact ⟨hlits_r, hgarb_r⟩
  have hmw' := viv_modeWatchesInv_with_refs hcw2.watches hdm2 hglue.2.2
  have harf_srch : ar_final[cref + 1]? = some 2#32 := by
    rw [harf_eq, List.getElem?_set_ne (vc_ne_add_pos (by decide)).symm]
    show ar_pre[cref + 1]? = some 2#32; dsimp only [ar_pre]
    by_cases h0 : arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
    · rw [vc_ite_t h0, List.getElem?_set_ne (Nat.ne_of_gt (vc_c1_lt_c3_sub1 hold1)),
        List.getElem?_set_self (by simp only [List.length_set, harL_len]; exact hc1_lt)]
    · rw [vc_ite_f h0, List.getElem?_set_self (by
        simp only [List.length_set, harL_len]; exact hc1_lt)]
  have hsrch' : arenaLargeSrchOk (arenaClauseRefs ar_final h2.arena_len.toNat) ar_final := by
    intro r hr hng; rw [hglue.2.2] at hr
    by_cases hrc : r = cref
    · subst hrc
      change 2 ≤ (ar_final[r + 1]?.getD 0#32).toNat ∧
        (ar_final[r + 1]?.getD 0#32).toNat < arenaClauseSize ar_final r
      rw [harf_srch]; unfold arenaClauseSize; rw [harf_sz]
      simp only [Option.getD_some, BitVec.toNat_ofNat]
      have hnsz_lt32 : nsz < 2 ^ 32 :=
        Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hnsz_lt (Nat.le_add_left _ _))
          hcref_end_le) hal_bd
      rw [Nat.mod_eq_of_lt hnsz_lt32]
      exact ⟨by decide, Nat.lt_of_lt_of_le (by decide : 2 < 3) hnsz3⟩
    · have hr3 : r + 3 ≤ r + 3 + arenaClauseSize vs2.arena r := Nat.le_add_right _ _
      have hgb0 : ((vs2.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
        change arenaClauseGarb vs2.arena r = false; rw [← (hdisj r hr hrc).2]; exact hng
      have hs1 : ar_final[r + 1]? = vs2.arena[r + 1]? := hout_other r hr hrc (r + 1)
        (Nat.le_add_right r 1) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) r) hr3)
      have hsz_r : arenaClauseSize ar_final r = arenaClauseSize vs2.arena r := by
        unfold arenaClauseSize
        rw [hout_other r hr hrc (r + 2) (Nat.le_add_right r 2)
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) r) hr3)]
      change 2 ≤ (ar_final[r + 1]?.getD 0#32).toNat ∧
        (ar_final[r + 1]?.getD 0#32).toNat < arenaClauseSize ar_final r
      rw [hs1, hsz_r]; exact hcw2.srch_ok r hr hgb0
  have hcw' : CoreWitnessInv F0 F_cur h2 vs' := viv_cw_update_arena_watches hcw2 hna2
    rfl rfl rfl rfl (fun hinc => hcw2.inconsistent_sound hinc) rfl rfl rfl rfl rfl rfl
    hglue.2.2 hdisj hglue.1 hmw' hsrch'
  have hgarb' : arenaClauseGarb ar_final cref = false := by
    unfold arenaClauseGarb arenaHdr; rw [harf_hdr]; simp only [Option.getD_some]
    have hmid : (if arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
        then arenaHdr vs2.arena cref ||| 8388608#32 else arenaHdr vs2.arena cref) &&&
        524288#32 = arenaHdr vs2.arena cref &&& 524288#32 := by
      by_cases h0 : arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
      · rw [vc_ite_t h0, BitVec.and_or_distrib_right,
          show (8388608#32 &&& 524288#32 : BitVec 32) = 0#32 from rfl, BitVec.or_zero]
      · rw [vc_ite_f h0]
    have hg0 : arenaHdr vs2.arena cref &&& 524288#32 = 0#32 := by
      unfold arenaClauseGarb at hgarb; simpa using hgarb
    have h1 := hbits.1.trans hmid; rw [hg0] at h1; simp [h1]
  exact ⟨viv_arrLensOk_set_arena hlen2 (by rw [hlen', har2_cap]), hcw', hglue.2.1, hglue.2.2,
    hglue.2.2.symm ▸ href, hgarb'⟩

private theorem viv_commit_shrink_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h2 h_end : FullHdr} {vs0 vs2 vs_end : ArrVals} {hp : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {r : BitVec 64} {m_end : Mem 64}
    (hb_end : DenseHdrBounds h_end) (hlen_end : ArrLensOk h_end vivCommitArrs vs_end)
    (hcw_end : CoreWitnessInv F0 F_cur h_end vs_end)
    (hfd_end : VivFrameDecOk h0 vs0 → VivFrameDecOk h_end vs_end)
    (hnd_end : ArenaVarsNodup h_end.arena_len.toNat vs_end.arena)
    (hcfg02 : h0.CfgEq h2) (hcfg2e : h2.CfgEq h_end) (hdm_end : h_end.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hfr2 : h2.first_reducible = h0.first_reducible)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len)
    (hcv_e : h_end.cur_vars = h2.cur_vars) (hal_e : h_end.arena_len = h2.arena_len)
    (hfr_e : h_end.first_reducible = h2.first_reducible)
    (hpr_e : h_end.probing = h2.probing) (hfl_e : h_end.fuel = h2.fuel)
    (hcl_e : h_end.cur_level.toNat ≤ h0.cur_level.toNat)
    (htl_e : h_end.tmp_len = h2.tmp_len) (hmcl_e : h_end.min_clr_len = h2.min_clr_len)
    (hext_e : h_end.extend_len = h2.extend_len)
    (hdw_e : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h_end vs_end)
    (hrefs_eq : arenaClauseRefs vs_end.arena h_end.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun2 : ∀ a, a ∉ vivCommitArrs → vs2 a = vs0 a)
    (hun_e : ∀ a, a ∉ vivCommitArrs → vs_end a = vs2 a)
    (hgu_e : vs_end.glue_used[23]? = vs0.glue_used[23]?)
    (hr : r = 1#64 ∨ r = 2#64 ∨ r = 20#64) (hr20 : r = 20#64 → F0.Unsat)
    (hQ : ∀ ret h' vs' m', VivCommitPostCond F0 F_cur h0 vs0 hp R Q ret h' vs' m')
    (hm' : (Eq (h_end.At hp) ⋆ ArrSet h_end vivCommitArrs vs_end ⋆ R) m_end) :
    Q (r, PUnit.unit) m_end :=
  hQ r h_end vs_end m_end (hcfg02.trans hcfg2e) hb_end hlen_end hcw_end hfd_end hnd_end hdm_end
    (hcv_e.trans hcv2) (hal_e.trans hal2) (hfr_e.trans hfr2) (hpr_e.trans hpr2)
    (by rw [hfl_e, hfl2]; exact Nat.le_refl _) hcl_e
    (htl_e.trans htl2) (hmcl_e.trans hmcl2) (hext_e.trans hext2) hdw_e
    hrefs_eq (viv_unowned_trans hun2 hun_e) hgu_e hr hr20 hm'

/-! ## 2. Exposed AST Abbreviations for `3 ≤ olen` Shrink Tail -/

@[expose] public noncomputable def vivCommitCopyLoopExpr
    (ar_ptr ws2_ptr : Val i64) (cref olen : Val i32)
    (K : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]])
    (fun Js => Blocks.cons (fun p_29 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
          args := (Arg.var p_29.fst, Arg.var olen, PUnit.unit) } fun p_30 =>
      Expr.jnz (Arg.var p_30.fst)
        (Expr.let_
           { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cref, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var p.fst, Arg.imm 3, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i32], code := OpCode.zext 32 64,
             args := (Arg.var p_29.fst, PUnit.unit) } fun p_1 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var p.fst, Arg.var p_1.fst, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64,
             args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i32], code := OpCode.zext 32 64,
             args := (Arg.var p_29.fst, PUnit.unit) } fun p_2 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64,
             args := (Arg.var p_2.fst, Arg.imm 4, PUnit.unit) } fun p_3 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var ws2_ptr, Arg.var p_3.fst, PUnit.unit) } fun p_4 =>
         Expr.load i32 (Arg.var p_4.fst) fun ld =>
         Expr.store (t := i32) (Arg.var ld) (Arg.var p.fst)
           (Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var p_29.fst, Arg.imm 1, PUnit.unit) } fun p =>
            Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
        K) Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, PUnit.unit))

@[expose] public noncomputable def vivCommitElimCIfExpr
    (hp ar_ptr : Val i64) (cref hdr0 old_sz : Val i32)
    (K : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => K) Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.and i32,
        args := (Arg.var hdr0, Arg.imm 4194304, PUnit.unit) } fun p =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
        args := (Arg.var p.fst, Arg.imm 0, PUnit.unit) } fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.let_
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var hp, Arg.imm 800, PUnit.unit) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld_fl =>
       vivCommitElimCLoopExpr ld_fl ar_ptr cref old_sz Js.fst)
      (Expr.jump Js.fst PUnit.unit)

@[expose] public noncomputable def vivCommitMarkAddedIfExpr
    (hp ar_ptr : Val i64) (cref hdr0 old_sz : Val i32)
    (K : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => K) Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.and i32,
        args := (Arg.var hdr0, Arg.imm 4194304, PUnit.unit) } fun p =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
        args := (Arg.var p.fst, Arg.imm 0, PUnit.unit) } fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.group (sig := [[i32]])
        (fun Js_1 => Blocks.cons (fun p_k =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
              args := (Arg.var p_k.fst, Arg.var old_sz, PUnit.unit) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_
               { sig := [i32], code := OpCode.zext 32 64,
                 args := (Arg.var cref, PUnit.unit) } fun p =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var p.fst, Arg.imm 3, PUnit.unit) } fun p =>
             Expr.let_
               { sig := [i32], code := OpCode.zext 32 64,
                 args := (Arg.var p_k.fst, PUnit.unit) } fun p_1 =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var p.fst, Arg.var p_1.fst, PUnit.unit) } fun p =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
             Expr.load i32 (Arg.var p.fst) fun ld =>
             Expr.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
               (Arg.var hp, Arg.var ld, PUnit.unit) fun _ =>
             Expr.let_
               { sig := [i32, i32], code := OpCode.add i32,
                 args := (Arg.var p_k.fst, Arg.imm 1, PUnit.unit) } fun p =>
             Expr.jump Js_1.fst (Arg.var p.fst, PUnit.unit))
            (Expr.jump Js.fst PUnit.unit)) Blocks.nil)
        (fun Js_1 => Expr.jump Js_1.fst (Arg.imm 0, PUnit.unit)))
      (Expr.jump Js.fst PUnit.unit)

@[expose] public noncomputable def vivCommitPushTwoExpr (hp ws2_ptr : Val i64)
    (cref : Val i32) : Expr Val Cont [i64] :=
  Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, PUnit.unit) } fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var ws2_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld =>
  Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, PUnit.unit) } fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var ws2_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld_7 =>
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var hp, Arg.imm 760, PUnit.unit) } fun p =>
      Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst)
        (Expr.group (sig := [[]])
           (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.imm 2, PUnit.unit)) Blocks.nil)
           fun Js =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var hp, Arg.imm 160, PUnit.unit) } fun p =>
           Expr.load i64 (Arg.var p.fst) fun ld =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
               args := (Arg.var ld, Arg.imm 0, PUnit.unit) } fun p =>
           Expr.jnz (Arg.var p.fst)
             (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
               (Arg.var hp, Arg.imm 0, PUnit.unit) fun _ => Expr.jump Js.fst PUnit.unit)
             (Expr.jump Js.fst PUnit.unit))) Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.and i32,
        args := (Arg.var ld_7, Arg.imm 2147483647, PUnit.unit) } fun p =>
    Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool]) "kissat_push_watch"
      (Arg.var hp, Arg.var ld, Arg.var p.fst, Arg.var cref, Arg.imm 2, PUnit.unit) fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.let_
         { sig := [i32, i32], code := OpCode.and i32,
           args := (Arg.var ld, Arg.imm 2147483647, PUnit.unit) } fun p =>
       Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool]) "kissat_push_watch"
         (Arg.var hp, Arg.var ld_7, Arg.var p.fst, Arg.var cref, Arg.imm 2, PUnit.unit) fun p =>
       Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 1, PUnit.unit)) (Expr.jump Js.fst PUnit.unit))
      (Expr.jump Js.fst PUnit.unit)

@[expose] public noncomputable def vivCommitNhdrFlagsExpr (hp ar_ptr ws2_ptr : Val i64)
    (cref olen hdr0 old_sz_bv : Val i32) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]])
    (fun _ => Blocks.cons (fun p_39 =>
      Expr.group (sig := [[i32]])
        (fun _ => Blocks.cons (fun p_40 =>
          Expr.let_
            { sig := [i32], code := OpCode.zext 32 64,
              args := (Arg.var cref, PUnit.unit) } fun p_41 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_41.fst, Arg.imm 4, PUnit.unit) } fun p_42 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var ar_ptr, Arg.var p_42.fst, PUnit.unit) } fun p_43 =>
          Expr.store (t := i32) (Arg.var p_40.fst) (Arg.var p_43.fst)
            (vivCommitPushTwoExpr hp ws2_ptr cref)) Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.and i32,
            args := (Arg.var p_39.fst, Arg.imm 8388608, PUnit.unit) } fun p_40 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
            args := (Arg.var p_40.fst, Arg.imm 0, PUnit.unit) } fun p_41 =>
        Expr.jnz (Arg.var p_41.fst)
          (Expr.let_
             { sig := [i32], code := OpCode.zext 32 64,
               args := (Arg.var cref, PUnit.unit) } fun p =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var p.fst, Arg.imm 3, PUnit.unit) } fun p =>
           Expr.let_
             { sig := [i32], code := OpCode.zext 32 64,
               args := (Arg.var old_sz_bv, PUnit.unit) } fun p_42 =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var p.fst, Arg.var p_42.fst, PUnit.unit) } fun p =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.sub i64,
               args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) } fun p =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
           Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
             (Expr.let_
                { sig := [i32, i32], code := OpCode.or i32,
                  args := (Arg.var p_39.fst, Arg.imm 8388608, PUnit.unit) } fun p =>
              Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
          (Expr.jump Js.fst (Arg.var p_39.fst, PUnit.unit))) Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.and i32,
        args := (Arg.var hdr0, Arg.imm 4194304, PUnit.unit) } fun p_39 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
        args := (Arg.var p_39.fst, Arg.imm 0, PUnit.unit) } fun p_40 =>
    Expr.jnz (Arg.var p_40.fst)
      (Expr.let_
         { sig := [i32, i32], code := OpCode.and i32,
           args := (Arg.var hdr0, Arg.imm 524287, PUnit.unit) } fun p_41 =>
       Expr.group (sig := [[i32]])
         (fun _ => Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)) Blocks.nil)
         fun Js_in =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool (by decide),
             args := (Arg.var p_41.fst, Arg.var olen, PUnit.unit) } fun p_42 =>
         Expr.jnz (Arg.var p_42.fst)
           (Expr.let_
              { sig := [i32], code := OpCode.not i32,
                args := (Arg.imm 524287, PUnit.unit) } fun p_43 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var hdr0, Arg.var p_43.fst, PUnit.unit) } fun p_44 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.sub i32,
                args := (Arg.var olen, Arg.imm 1, PUnit.unit) } fun p =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var p.fst, Arg.imm 524287, PUnit.unit) } fun p =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.or i32,
                args := (Arg.var p_44.fst, Arg.var p.fst, PUnit.unit) } fun p =>
            Expr.jump Js_in.fst (Arg.var p.fst, PUnit.unit))
           (Expr.jump Js_in.fst (Arg.var hdr0, PUnit.unit)))
      (Expr.jump Js.fst (Arg.var hdr0, PUnit.unit))

@[expose] public noncomputable def vivCommitShrinkExpr (hp ar_ptr ws2_ptr : Val i64)
    (cref olen hdr0 old_sz_bv : Val i32) : Expr Val Cont [i64] :=
  vivCommitElimCIfExpr hp ar_ptr cref hdr0 old_sz_bv
    (vivCommitCopyLoopExpr ar_ptr ws2_ptr cref olen
      (vivCommitMarkAddedIfExpr hp ar_ptr cref hdr0 old_sz_bv
        (Expr.let_
           { sig := [i32], code := OpCode.zext 32 64,
             args := (Arg.var cref, PUnit.unit) } fun p_31 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var p_31.fst, Arg.imm 2, PUnit.unit) } fun p_32 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64,
             args := (Arg.var p_32.fst, Arg.imm 4, PUnit.unit) } fun p_33 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var ar_ptr, Arg.var p_33.fst, PUnit.unit) } fun p_34 =>
         Expr.store (t := i32) (Arg.var olen) (Arg.var p_34.fst)
           (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64,
                args := (Arg.var cref, PUnit.unit) } fun p_35 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_35.fst, Arg.imm 1, PUnit.unit) } fun p_36 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_36.fst, Arg.imm 4, PUnit.unit) } fun p_37 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var ar_ptr, Arg.var p_37.fst, PUnit.unit) } fun p_38 =>
            Expr.store (t := i32) (Arg.imm 2) (Arg.var p_38.fst)
              (vivCommitNhdrFlagsExpr hp ar_ptr ws2_ptr cref olen hdr0 old_sz_bv)))))

/-! ## 3. Copy Loop (`3 ≤ olen`) -/

private theorem viv_commit_copy_core_wp {Γ : Env}
    {ar_ptr ws2_ptr : BitVec 64} {cref olen : BitVec 32}
    {ar0 ws2 : List (BitVec 32)} {Rf : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {K : Expr Val Cont [i64]}
    (hcref_ar : cref.toNat + 3 + olen.toNat ≤ ar0.length)
    (holen_ws : olen.toNat ≤ ws2.length)
    (hm : (array (t := i32) ar_ptr ar0 ⋆ array (t := i32) ws2_ptr ws2 ⋆ Rf) m)
    (hK : ∀ arL mL, arL.length = ar0.length →
      (∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + olen.toNat ≤ q → arL[q]? = ar0[q]?) →
      (∀ q, q < olen.toNat → arL[cref.toNat + 3 + q]? = ws2[q]?) →
      (array (t := i32) ar_ptr arL ⋆ array (t := i32) ws2_ptr ws2 ⋆ Rf) mL → wp Γ Q X K mL) :
    wp Γ Q X (vivCommitCopyLoopExpr ar_ptr ws2_ptr cref olen K) m := by
  unfold vivCommitCopyLoopExpr
  refine wp_loop_inv
    (Inv := fun p m_c => ∃ ar_c, p.fst.toNat ≤ olen.toNat ∧ ar_c.length = ar0.length ∧
      (∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + p.fst.toNat ≤ q → ar_c[q]? = ar0[q]?) ∧
      (∀ q, q < p.fst.toNat → ar_c[cref.toNat + 3 + q]? = ws2[q]?) ∧
      (array (t := i32) ar_ptr ar_c ⋆ array (t := i32) ws2_ptr ws2 ⋆ Rf) m_c)
    (μ := fun p _ => olen.toNat - p.fst.toNat)
    (fun _ hJ => hJ (0#32, ()) m
      ⟨ar0, Nat.zero_le _, rfl, fun _ _ => rfl, fun _ h0 => absurd h0 (Nat.not_lt_zero _), hm⟩)
    (fun _ p m_c ⟨ar_c, hle, har_len, hout, hpref, hm_cur⟩ ih => ?_)
  let idx := p.fst
  refine vc_jnz_ult ?_ fun hge => ?_
  · intro hlt_n
    have hidx_ws : idx.toNat < ws2.length := Nat.lt_of_lt_of_le hlt_n holen_ws
    have hidx_ar : cref.toNat + 3 + idx.toNat < ar_c.length :=
      har_len.symm ▸ vc_add_lt_of_le hlt_n hcref_ar
    have hsucc : (idx + 1#32).toNat = idx.toNat + 1 :=
      Common.bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt_n) olen.isLt)
    have hld : loadVal m_c i32 (ws2_ptr + BitVec.ofNat 64 (i32.bytes * idx.toNat)) =
        some (ws2[idx.toNat]'hidx_ws) := vc_ld_l hm_cur (vc_ld_r (by decide) hidx_ws)
    have hst := store_array (ws2[idx.toNat]'hidx_ws) (by decide) hidx_ar (vc_sep_f1 hm_cur)
    refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
      head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
      head_wp_add rfl rfl ⟨ws2[idx.toNat]'hidx_ws, (vc_addr_u32 ws2_ptr idx).symm ▸ hld, ?_⟩
    refine ⟨(vc_addr_c3i ar_ptr cref idx).symm ▸ hst.1, head_wp_add rfl rfl <|
      ih (idx + 1#32, ()) _
        (by dsimp only; rw [hsucc]; exact Nat.sub_lt_sub_left hlt_n (Nat.lt_succ_self _))
        ⟨_, hsucc ▸ Nat.succ_le_of_lt hlt_n, (List.length_set ..).trans har_len, fun q hq => ?_,
          fun q hq => ?_, vc_sep_u1 ((vc_addr_c3i ar_ptr cref idx).symm ▸ hst.2)⟩⟩
    · rw [hsucc] at hq
      have hne : cref.toNat + 3 + idx.toNat ≠ q := hq.elim
        (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))
        (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h))
      rw [List.getElem?_set_ne hne]
      exact hout q (hq.imp id (Nat.le_trans (Nat.le_succ _)))
    · rw [hsucc] at hq
      by_cases hqe : q = idx.toNat
      · subst hqe; rw [List.getElem?_set_self hidx_ar, List.getElem?_eq_getElem hidx_ws]
      · rw [List.getElem?_set_ne (vc_add_ne_add (Ne.symm hqe))]
        exact hpref q (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hq) hqe)
  · rw [Nat.le_antisymm hle hge] at hout hpref
    exact hK ar_c m_c har_len hout hpref hm_cur

private theorem viv_commit_copy_loop_wp {Γ : Env}
    {hp ar_ptr ws2_ptr : BitVec 64} {cref olen : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {K : Expr Val Cont [i64]}
    (_hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (har_ptr : h.arena = ar_ptr) (hws2_ptr : h.work_stk2 = ws2_ptr)
    (hcref_ar : cref.toNat + 3 + olen.toNat ≤ vs.arena.length)
    (holen_mv : olen.toNat ≤ h.max_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hK : ∀ arL mL, arL.length = vs.arena.length →
      (∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + olen.toNat ≤ q → arL[q]? = vs.arena[q]?) →
      (∀ q, q < olen.toNat → arL[cref.toNat + 3 + q]? = vs.work_stk2[q]?) →
      (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs { vs with arena := arL } ⋆ R) mL → wp Γ Q X K mL) :
    wp Γ Q X (vivCommitCopyLoopExpr ar_ptr ws2_ptr cref olen K) m := by
  have hm_c := viv_commit_carve_arena_ws2 hm
  rw [har_ptr, hws2_ptr] at hm_c
  have hws2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have holen_ws : olen.toNat ≤ vs.work_stk2.length :=
    hws2_len.symm ▸ Nat.le_trans holen_mv (by rw [Nat.two_mul]; exact Nat.le_add_right _ _)
  refine viv_commit_copy_core_wp hcref_ar holen_ws
    (Rf := Eq (h.At hp) ⋆ ArrSet h vivCommitArenaWs2Rem vs ⋆ R)
    (vc_sep5_23 hm_c) fun ar_c m_c har_len hout hpref hm_cur => ?_
  rw [← har_ptr, ← hws2_ptr] at hm_cur
  have hrem : ArrSet h vivCommitArenaWs2Rem vs =
      ArrSet h vivCommitArenaWs2Rem { vs with arena := ar_c } := by
    refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .arena := fun heq => by subst heq; simp [vivCommitArenaWs2Rem] at ha
    cases a <;> first | exact False.elim (hne rfl) | rfl
  rw [hrem] at hm_cur
  exact hK ar_c m_c har_len hout hpref
    (viv_commit_merge_arena_ws2 (h := h) (vs := { vs with arena := ar_c }) (vc_sep5_23u hm_cur))

/-! ## 4. Irredundant `FL_ELIM_C` & `mark_added_literal` Loops (`3 ≤ olen`) -/

public theorem viv_commit_elim_c_if_wp {Γ : Env}
    {hp ar_ptr : BitVec 64} {cref hdr0 old_sz : BitVec 32} {K : Expr Val Cont [i64]}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (har_ptr : h.arena = ar_ptr)
    (hbd_ar : cref.toNat + 3 + old_sz.toNat ≤ vs.arena.length)
    (hbd_sz : cref.toNat + 3 + old_sz.toNat < 2 * dimacsBound)
    (hlits : ∀ k < old_sz.toNat, ∀ hk : cref.toNat + 3 + k < vs.arena.length,
      (vs.arena[cref.toNat + 3 + k]'hk).toNat < 2 * h.max_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hK : ∀ fl' m',
      fl'.length = vs.flags.length →
      (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs { vs with flags := fl' } ⋆ R) m' →
      wp Γ Q X K m') :
    wp Γ Q X (vivCommitElimCIfExpr hp ar_ptr cref hdr0 old_sz K) m := by
  unfold vivCommitElimCIfExpr; rw [← har_ptr]
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  refine wp_join0 (fun m' => ∃ fl', fl'.length = vs.flags.length ∧
      (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs { vs with flags := fl' } ⋆ R) m')
    (fun _ m' ⟨fl', hfl', hm'⟩ => hK fl' m' hfl' hm')
    (fun Js hJs => head_wp_and rfl rfl <| vc_jnz_eq ?_ ?_)
  · intro _
    refine vc_wp_ld_hdr (off := 800) (by decide) (FullHdr.slice_flags h) hm ?_
    refine viv_commit_elim_c_loop_wp hfl_len hb.max_vars_lt hbd_ar hbd_sz hlits
      (vc_sep5_23 (viv_commit_carve_arena_flags hm)) fun fl' m' hfl' hm' => ?_
    let vs' := { vs with flags := fl' }
    have hrem : ArrSet h vivCommitArenaFlagsRem vs = ArrSet h vivCommitArenaFlagsRem vs' := by
      refine ArrSet.congr_vals fun a ha => ?_
      have hne : a ≠ .flags := fun heq => by subst heq; simp [vivCommitArenaFlagsRem] at ha
      cases a <;> first | exact False.elim (hne rfl) | rfl
    rw [hrem] at hm'
    exact hJs m' ⟨fl', hfl', viv_commit_merge_arena_flags (h := h) (vs := vs') (vc_sep5_23u hm')⟩
  · intro _
    have hvs_id : { vs with flags := vs.flags } = vs := by cases vs; rfl
    exact hJs m ⟨vs.flags, rfl, hvs_id.symm ▸ hm⟩

private theorem viv_commit_mark_added_if_wp {Γ : Env}
    (hMarkAdded : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec)
    {hp ar_ptr : BitVec 64} {cref hdr0 old_sz : BitVec 32} {K : Expr Val Cont [i64]}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (har_ptr : h.arena = ar_ptr)
    (hbd_ar : cref.toNat + 3 + old_sz.toNat ≤ vs.arena.length)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hK : ∀ fl' gu' m', fl'.length = vs.flags.length → gu'.length = vs.glue_used.length →
      gu'[23]? = vs.glue_used[23]? →
      (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs { vs with flags := fl', glue_used := gu' } ⋆ R) m' →
      wp Γ Q X K m') :
    wp Γ Q X (vivCommitMarkAddedIfExpr hp ar_ptr cref hdr0 old_sz K) m := by
  unfold vivCommitMarkAddedIfExpr; rw [← har_ptr]
  have hMarkArr := vivMarkAddedLitArrSetSpec_of_spec vivCommitArrs_nodup
    vivMarkAddedLitArrs_sub_commit hMarkAdded
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have hcv_lt32 : h.cur_vars.toNat < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hb.cur_vars_le hb.max_vars_lt) (by unfold dimacsBound; decide)
  have hvs_id : { vs with flags := vs.flags, glue_used := vs.glue_used } = vs := by cases vs; rfl
  refine wp_join0 (fun m' => ∃ fl' gu', fl'.length = vs.flags.length ∧
      gu'.length = vs.glue_used.length ∧ gu'[23]? = vs.glue_used[23]? ∧
      (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs { vs with flags := fl', glue_used := gu' } ⋆ R) m')
    (fun _ m' ⟨fl', gu', hfl', hgu', hgu23', hm'⟩ => hK fl' gu' m' hfl' hgu' hgu23' hm')
    (fun Js hJs => head_wp_and rfl rfl <| vc_jnz_eq ?_ fun _ =>
      hJs m ⟨vs.flags, vs.glue_used, rfl, rfl, rfl, hvs_id.symm ▸ hm⟩)
  intro _
  refine wp_loop_inv
    (Inv := fun p mc => ∃ fl_c gu_c, p.fst.toNat ≤ old_sz.toNat ∧
      fl_c.length = vs.flags.length ∧ gu_c.length = vs.glue_used.length ∧
      gu_c[23]? = vs.glue_used[23]? ∧
      (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs { vs with flags := fl_c, glue_used := gu_c } ⋆ R) mc)
    (μ := fun p _ => old_sz.toNat - p.fst.toNat)
    (fun _ hJ => hJ (0#32, ()) m
      ⟨vs.flags, vs.glue_used, Nat.zero_le _, rfl, rfl, rfl, hvs_id.symm ▸ hm⟩)
    (fun _ p mc ⟨fl_c, gu_c, hk_le, hfl_c, hgu_c, hgu23_c, hmc⟩ ih => ?_)
  let k := p.fst
  let vs_c := { vs with flags := fl_c, glue_used := gu_c }
  refine vc_jnz_ult ?_ fun _ => hJs mc ⟨fl_c, gu_c, hfl_c, hgu_c, hgu23_c, hmc⟩
  intro hlt_n
  have hidx_ca : cref.toNat + 3 + k.toNat < vs_c.arena.length := vc_add_lt_of_le hlt_n hbd_ar
  have hsucc : (k + 1#32).toNat = k.toNat + 1 :=
    Common.bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt_n) old_sz.isLt)
  have hld : loadVal mc i32 (h.arena + BitVec.ofNat 64 (i32.bytes * (cref.toNat + 3 + k.toNat))) =
      some (vs_c.arena[cref.toNat + 3 + k.toNat]'hidx_ca) :=
    loadVal_array (by decide) hidx_ca (vc_sep4_2 (viv_commit_carve_arena (h := h) (vs := vs_c) hmc))
  let lit := vs_c.arena[cref.toNat + 3 + k.toNat]'hidx_ca
  refine vc_wp_ld32_c3i hld <| head_wp_call rfl <| hMarkArr (hp, lit, ()) mc _ X
    ⟨h, vs_c, R, hcv_lt32,
      by show h.cur_vars.toNat ≤ fl_c.length; rw [hfl_c, hfl_len]; exact hb.cur_vars_le,
      by show gu_c.length = 64; rw [hgu_c, hgu_len], hmc, ?_⟩
  dsimp only
  by_cases hlv : h.cur_vars.toNat ≤ lit.toNat / 2
  · rw [vc_ite_t hlv]
    exact head_wp_add rfl rfl <| ih (k + 1#32, ()) mc
      (by dsimp only; rw [hsucc]; exact Nat.sub_lt_sub_left hlt_n (Nat.lt_succ_self _))
      ⟨fl_c, gu_c, hsucc ▸ Nat.succ_le_of_lt hlt_n, hfl_c, hgu_c, hgu23_c, hmc⟩
  · rw [vc_ite_f hlv]; intro m' hm'
    let v := lit.toNat / 2
    let fv := vs_c.flags[v]?.getD 0#32
    let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
    let fl_n := vs_c.flags.set v (fv ||| 8#32 ||| fbit)
    let gu_n := if (fv &&& fbit) = 0#32 then
        Limits.extSet64List vs_c.glue_used 24 (Limits.extGet64Val vs_c.glue_used 24 + 1#64)
      else vs_c.glue_used
    have hgu_n : gu_n.length = vs.glue_used.length := by
      dsimp only [gu_n]
      by_cases hfb : (fv &&& fbit) = 0#32
      · rw [vc_ite_t hfb]; simp only [Limits.extSet64List, List.length_set]; exact hgu_c
      · rw [vc_ite_f hfb]; exact hgu_c
    have hgu23_n : gu_n[23]? = vs.glue_used[23]? := by
      dsimp only [gu_n]
      by_cases hfb : (fv &&& fbit) = 0#32
      · rw [vc_ite_t hfb]; simp only [Limits.extSet64List]
        rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]; exact hgu23_c
      · rw [vc_ite_f hfb]; exact hgu23_c
    have hvs_eq : { vs_c with flags := fl_n, glue_used := gu_n } =
        { vs with flags := fl_n, glue_used := gu_n } := by cases vs; rfl
    rw [hvs_eq] at hm'
    exact head_wp_add rfl rfl <| ih (k + 1#32, ()) m'
      (by dsimp only; rw [hsucc]; exact Nat.sub_lt_sub_left hlt_n (Nat.lt_succ_self _))
      ⟨fl_n, gu_n, hsucc ▸ Nat.succ_le_of_lt hlt_n, (List.length_set ..).trans hfl_c,
        hgu_n, hgu23_n, hm'⟩

/-! ## 5. Push-Watch Pair + OOM Backtrack -/

private theorem viv_commit_push_two_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {hp ws2_ptr : BitVec 64} {cref : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h3 : FullHdr} {vs0 vs3 : ArrVals}
    {R : Mem 64 → Prop} {m3 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hb3 : DenseHdrBounds h3) (hlen3 : ArrLensOk h3 vivCommitArrs vs3)
    (hcw3 : CoreWitnessInv F0 F_cur h3 vs3)
    (hfd3 : VivFrameDecOk h0 vs0 → VivFrameDecOk h3 vs3)
    (hnd3 : ArenaVarsNodup h3.arena_len.toNat vs3.arena)
    (hcfg03 : h0.CfgEq h3) (hdm3 : h3.dense_mode = 0#64)
    (hcv3 : h3.cur_vars = h0.cur_vars) (hal3 : h3.arena_len = h0.arena_len)
    (hfr3 : h3.first_reducible = h0.first_reducible)
    (hpr3 : h3.probing = h0.probing) (hfl3 : h3.fuel = h0.fuel)
    (hcl3 : h3.cur_level.toNat ≤ h0.cur_level.toNat)
    (htl3 : h3.tmp_len = h0.tmp_len) (hmcl3 : h3.min_clr_len = h0.min_clr_len)
    (hext3 : h3.extend_len = h0.extend_len) (hoom3 : h3.oom = 0#64)
    (hdw3 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h3 vs3)
    (habs3 : DenseWatchLargeOk h0 vs0 → ∀ l < 2 * h3.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs vs3.watch_stk (watchOff vs3.watch_vec l)
        (watchSize vs3.watch_vec l), pr.2 ≠ cref)
    (hl0_lt : (vs3.work_stk2[0]?.getD 0#32).toNat < 2 * h3.cur_vars.toNat)
    (hl1_lt : (vs3.work_stk2[1]?.getD 0#32).toNat < 2 * h3.cur_vars.toNat)
    (hl0_slot : (vs3.arena[cref.toNat + 3]?.getD 0#32).toNat = (vs3.work_stk2[0]?.getD 0#32).toNat)
    (hl1_slot : (vs3.arena[cref.toNat + 4]?.getD 0#32).toNat = (vs3.work_stk2[1]?.getD 0#32).toNat)
    (hne_lits : vs3.work_stk2[0]?.getD 0#32 ≠ vs3.work_stk2[1]?.getD 0#32)
    (hgarb3 : arenaClauseGarb vs3.arena cref.toNat = false)
    (hws2_ptr : h3.work_stk2 = ws2_ptr)
    (hrefs3 : arenaClauseRefs vs3.arena h3.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun3 : ∀ a, a ∉ vivCommitArrs → vs3 a = vs0 a)
    (hgu3 : vs3.glue_used[23]? = vs0.glue_used[23]?)
    (hcref_ne : cref ≠ 4294967295#32) (hcref_lt : cref.toNat < 2147483648)
    (href3 : cref.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat)
    (hmv_pos : 0 < h3.max_vars.toNat)
    (hQ : ∀ r h' vs' m', VivCommitPostCond F0 F_cur h0 vs0 hp R Q r h' vs' m')
    (hm3 : (Eq (h3.At hp) ⋆ ArrSet h3 vivCommitArrs vs3 ⋆ R) m3) :
    wp Γ Q X (vivCommitPushTwoExpr hp ws2_ptr cref) m3 := by
  unfold vivCommitPushTwoExpr; rw [← hws2_ptr]
  have hws3_len : vs3.work_stk2.length = 2 * h3.max_vars.toNat := hlen3 .work_stk2 (by decide)
  have h1_lt : 1 < vs3.work_stk2.length :=
    hws3_len.symm ▸ Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.mul_le_mul_left 2 hmv_pos)
  have h0_lt : 0 < vs3.work_stk2.length := Nat.lt_trans (by decide : 0 < 1) h1_lt
  have hm3_ws := vc_sep5_3 (viv_commit_carve_arena_ws2 hm3)
  let l0 := vs3.work_stk2[0]'h0_lt
  let l1 := vs3.work_stk2[1]'h1_lt
  have hld0 : loadVal m3 i32 (h3.work_stk2 + (0#32).signExtend 64 * 4#64) = some l0 :=
    (show (0#32 : BitVec 32).signExtend 64 * 4#64 = BitVec.ofNat 64 (i32.bytes * 0) by decide) ▸
      loadVal_array (by decide) h0_lt hm3_ws
  have hld1 : loadVal m3 i32 (h3.work_stk2 + (1#32).signExtend 64 * 4#64) = some l1 :=
    (show (1#32 : BitVec 32).signExtend 64 * 4#64 = BitVec.ofNat 64 (i32.bytes * 1) by decide) ▸
      loadVal_array (by decide) h1_lt hm3_ws
  have hw3 : WatchesInv F_cur h3.cur_vars.toNat h3.arena_len.toNat h3.wlen.toNat
      vs3.arena vs3.watch_vec vs3.watch_stk := by
    have := hcw3.watches; unfold ModeWatchesInv at this; simpa [hdm3] using this
  have hl0_lt' : l0.toNat < 2 * h3.cur_vars.toNat := by
    simpa only [l0, List.getElem?_eq_getElem h0_lt, Option.getD_some] using hl0_lt
  have hl1_lt' : l1.toNat < 2 * h3.cur_vars.toNat := by
    simpa only [l1, List.getElem?_eq_getElem h1_lt, Option.getD_some] using hl1_lt
  have hl0_slot' : (vs3.arena[cref.toNat + 3]?.getD 0#32).toNat = l0.toNat := by
    simpa only [l0, List.getElem?_eq_getElem h0_lt, Option.getD_some] using hl0_slot
  have hl1_slot' : (vs3.arena[cref.toNat + 4]?.getD 0#32).toNat = l1.toNat := by
    simpa only [l1, List.getElem?_eq_getElem h1_lt, Option.getD_some] using hl1_slot
  have hne_lits' : l0 ≠ l1 := by
    simpa only [l0, l1, List.getElem?_eq_getElem h0_lt, List.getElem?_eq_getElem h1_lt,
      Option.getD_some] using hne_lits
  refine head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl
    ⟨l0, hld0, head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl
      ⟨l1, hld1, ?_⟩⟩
  refine wp_join0 (fun m_o => ∃ h_o vs_o,
      h3.CfgEq h_o ∧ DenseHdrBounds h_o ∧ ArrLensOk h_o vivCommitArrs vs_o ∧
      CoreWitnessInv F0 F_cur h_o vs_o ∧ ArenaVarsNodup h_o.arena_len.toNat vs_o.arena ∧
      h_o.dense_mode = 0#64 ∧ h_o.cur_vars = h3.cur_vars ∧ h_o.arena_len = h3.arena_len ∧
      h_o.first_reducible = h3.first_reducible ∧ h_o.probing = h3.probing ∧ h_o.fuel = h3.fuel ∧
      h_o.tmp_len = h3.tmp_len ∧ h_o.min_clr_len = h3.min_clr_len ∧
      h_o.extend_len = h3.extend_len ∧
      (DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk (h_o.set_oom 1#64) vs_o) ∧
      arenaClauseRefs vs_o.arena h_o.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
      (∀ a, a ∉ vivCommitArrs → vs_o a = vs3 a) ∧ vs_o.glue_used = vs3.glue_used ∧
      (Eq (h_o.At hp) ⋆ ArrSet h_o vivCommitArrs vs_o ⋆ R) m_o)
    (fun _ m_o ⟨h_o, vs_o, hcfg_o, hb_o, hlen_o, hcw_o, hnd_o, hdm_o, hcv_o, hal_o, hfr_o, hpr_o,
        hfl_o, htl_o, hmcl_o, hext_o, hdw_o, hrefs_o, hun_o, hgu_o, hm_o⟩ => ?_)
    (fun Js hJs => ?_)
  · let h_oom := h_o.set_oom 1#64
    have hcfg_oom : h_o.CfgEq h_oom := by rfl
    have hb_oom : DenseHdrBounds h_oom :=
      viv_denseHdrBounds_of_same hb_o rfl rfl rfl rfl rfl rfl rfl rfl
    have hlen_oom := viv_arrLensOk_set_meta hlen_o hcfg_oom
    have hcw_oom : CoreWitnessInv F0 F_cur h_oom vs_o :=
      viv_commit_cw_with_watches hcw_o rfl rfl rfl rfl
        (fun hinc => hcw_o.inconsistent_sound hinc) rfl rfl rfl rfl rfl rfl rfl hcw_o.watches
    refine vc_wp_st_hdr (off := 760) (by decide) (FullHdr.slice_oom h_o)
      (FullHdr.set_oom_toBytes h_o 1#64) hm_o fun m_oom hm_oom => ?_
    rw [ArrSet.congr_hdr (h := h_o) (h' := h_oom) rfl] at hm_oom
    refine wp_join0 (fun m_fin => ∃ h_fin vs_fin,
        h_oom.CfgEq h_fin ∧ DenseHdrBounds h_fin ∧ ArrLensOk h_fin vivCommitArrs vs_fin ∧
        CoreWitnessInv F0 F_cur h_fin vs_fin ∧ h_fin.cur_level = 0#64 ∧
        h_fin.dense_mode = 0#64 ∧ h_fin.cur_vars = h_oom.cur_vars ∧
        h_fin.arena_len = h_oom.arena_len ∧ h_fin.first_reducible = h_oom.first_reducible ∧
        h_fin.probing = h_oom.probing ∧ h_fin.fuel = h_oom.fuel ∧
        h_fin.tmp_len = h_oom.tmp_len ∧ h_fin.min_clr_len = h_oom.min_clr_len ∧
        h_fin.extend_len = h_oom.extend_len ∧
        (DenseWatchLargeOk h_oom vs_o → DenseWatchLargeOk h_fin vs_fin) ∧
        vs_fin.arena = vs_o.arena ∧ vs_fin.glue_used = vs_o.glue_used ∧
        (∀ a, a ∉ vivCommitArrs → vs_fin a = vs_o a) ∧
        (Eq (h_fin.At hp) ⋆ ArrSet h_fin vivCommitArrs vs_fin ⋆ R) m_fin)
      (fun _ m_fin ⟨h_fin, vs_fin, hcfg_fin, hb_fin, hlen_fin, hcw_fin, hl_fin, hdm_fin, hcv_fin,
          hal_fin, hfr_fin, hpr_fin, hfl_fin, htl_fin, hmcl_fin, hext_fin, hdw_fin, har_fin,
          hgu_fin, hun_fin, hm_fin⟩ =>
        head_wp_ret rfl <| viv_commit_shrink_post hb_fin hlen_fin hcw_fin
          (fun _ => viv_frameDecOk_of_curLevel_zero hl_fin)
          (by rw [har_fin, hal_fin]; exact hnd_o) hcfg03
          (FullHdr.CfgEq.trans (FullHdr.CfgEq.trans hcfg_o hcfg_oom) hcfg_fin)
          hdm_fin hcv3 hal3 hfr3 hpr3 hfl3 htl3 hmcl3 hext3
          (hcv_fin.trans hcv_o) (hal_fin.trans hal_o) (hfr_fin.trans hfr_o) (hpr_fin.trans hpr_o)
          (hfl_fin.trans hfl_o) (by rw [hl_fin]; exact Nat.zero_le _)
          (htl_fin.trans htl_o) (hmcl_fin.trans hmcl_o) (hext_fin.trans hext_o)
          (fun hdw0 => hdw_fin (hdw_o hdw0)) (by rw [har_fin, hal_fin]; exact hrefs_o)
          hun3 (viv_unowned_trans hun_o hun_fin) (by rw [hgu_fin, hgu_o]; exact hgu3)
          (Or.inr (Or.inl rfl)) (fun h20 => False.elim (by cases h20)) hQ hm_fin)
      (fun Js_bt hJs_bt =>
        viv_commit_backtrack_zero_wp hBt (Or.inl rfl) hb_oom hlen_oom hcw_oom hm_oom
          fun h_fin vs_fin m_fin hcfg_fin hb_fin hlen_fin hcw_fin hl_fin hdm_fin hcv_fin
            hal_fin hfr_fin hpr_fin hfl_fin htl_fin hmcl_fin hext_fin _ hdw_fin _
            har_fin _ hgu_fin hun_fin hm_fin =>
          hJs_bt m_fin ⟨h_fin, vs_fin, hcfg_fin, hb_fin, hlen_fin, hcw_fin, hl_fin,
            hdm_fin.trans hdm_o, hcv_fin, hal_fin, hfr_fin, hpr_fin, hfl_fin,
            htl_fin, hmcl_fin, hext_fin, hdw_fin, har_fin, hgu_fin, hun_fin, hm_fin⟩)
  · refine head_wp_and rfl rfl <|
      viv_push_watch_one_wp hPush vivCommitArrs_nodup (by decide)
        hb3 hlen3 (viv_commit_pw_mask_ne_ff l1) (viv_commit_pw_mask_bit31 l1)
        hcref_ne hcref_lt href3 hw3 hm3 ?_
    intro ok1 wlen1 wus1 wv1 ws1 wso1 m1 hcfg34 hb4 hlen4 hw4 hpw1 hm4
    let h4 := (h3.set_wlen wlen1).set_wusable wus1
    let vs4 := { vs3 with watch_vec := wv1, watch_stk := ws1, wsort := wso1 }
    have hdm4 : h4.dense_mode = 0#64 := hdm3
    have hoom4 : h4.oom = 0#64 := hoom3
    have hmw4 : ModeWatchesInv F_cur h4.cur_vars.toNat h4.arena_len.toNat h4.wlen.toNat
        h4.dense_mode vs4.arena wv1 ws1 := by
      unfold ModeWatchesInv; rw [vc_ite_t hdm4]; exact hw4
    have hcw4 : CoreWitnessInv F0 F_cur h4 vs4 := viv_commit_cw_with_watches hcw3
      rfl rfl rfl rfl (fun hinc => hcw3.inconsistent_sound hinc) rfl rfl rfl rfl rfl rfl rfl hmw4
    have hun4 : ∀ a, a ∉ vivCommitArrs → vs4 a = vs3 a := fun a ha => by
      cases a <;> first | rfl | exact absurd (by decide) ha
    have hw0_1_lt : (l1 &&& 0x7FFFFFFF#32).toNat < 2 * h3.cur_vars.toNat :=
      Nat.lt_of_le_of_lt (by rw [BitVec.toNat_and]; exact Nat.and_le_left) hl1_lt'
    have hw0_1_f := viv_commit_pw_mask_bit31 l1
    cases ok1
    · have hpw1_f : Dense.PushWatchPost h3 vs3.watch_vec vs3.watch_stk l0
          (l1 &&& 0x7FFFFFFF#32) cref 2#32 false h4.wlen vs4.watch_vec vs4.watch_stk vs4.wsort :=
        hpw1
      refine head_wp_jnz rfl (fun hc => by cases hc) fun _ => hJs m1
        ⟨h4, vs4, hcfg34, hb4, hlen4, hcw4, hnd3, hdm4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun hdw0 => viv_denseWatchLargeOk_push_one_oom (habs3 hdw0 l0.toNat hl0_lt')
            (hdw3 hdw0) hdm3 href3 rfl hl0_lt' hw0_1_lt hw0_1_f hw3 hpw1_f rfl rfl hdm4,
          hrefs3, hun4, rfl, hm4⟩
    · have hpw1_t : Dense.PushWatchPost h3 vs3.watch_vec vs3.watch_stk l0
          (l1 &&& 0x7FFFFFFF#32) cref 2#32 true h4.wlen vs4.watch_vec vs4.watch_stk vs4.wsort :=
        hpw1
      refine head_wp_jnz rfl (fun _ => ?_) (fun hc => by cases hc)
      refine head_wp_and rfl rfl <|
        viv_push_watch_one_wp hPush vivCommitArrs_nodup (by decide)
          hb4 hlen4 (viv_commit_pw_mask_ne_ff l0) (viv_commit_pw_mask_bit31 l0)
          hcref_ne hcref_lt href3 hw4 hm4 ?_
      intro ok2 wlen2 wus2 wv2 ws2 wso2 m2 hcfg45 hb5 hlen5 hw5 hpw2 hm5
      let h5 := (h4.set_wlen wlen2).set_wusable wus2
      let vs5 := { vs4 with watch_vec := wv2, watch_stk := ws2, wsort := wso2 }
      have hdm5 : h5.dense_mode = 0#64 := hdm3
      have hoom5 : h5.oom = 0#64 := hoom4
      have hmw5 : ModeWatchesInv F_cur h5.cur_vars.toNat h5.arena_len.toNat h5.wlen.toNat
          h5.dense_mode vs5.arena wv2 ws2 := by
        unfold ModeWatchesInv; rw [vc_ite_t hdm5]; exact hw5
      have hcw5 : CoreWitnessInv F0 F_cur h5 vs5 := viv_commit_cw_with_watches hcw4
        rfl rfl rfl rfl (fun hinc => hcw4.inconsistent_sound hinc) rfl rfl rfl rfl rfl rfl rfl hmw5
      have hun5 : ∀ a, a ∉ vivCommitArrs → vs5 a = vs3 a := fun a ha =>
        (by cases a <;> first | rfl | exact absurd (by decide) ha : vs5 a = vs4 a).trans (hun4 a ha)
      have hw0_2_lt : (l0 &&& 0x7FFFFFFF#32).toNat < 2 * h4.cur_vars.toNat :=
        Nat.lt_of_le_of_lt (by rw [BitVec.toNat_and]; exact Nat.and_le_left) hl0_lt'
      have hw0_2_f := viv_commit_pw_mask_bit31 l0
      cases ok2
      · have hpw2_f : Dense.PushWatchPost h4 vs4.watch_vec vs4.watch_stk l1
            (l0 &&& 0x7FFFFFFF#32) cref 2#32 false h5.wlen vs5.watch_vec vs5.watch_stk vs5.wsort :=
          hpw2
        refine head_wp_jnz rfl (fun hc => by cases hc) fun _ => hJs m2
          ⟨h5, vs5, hcfg34.trans hcfg45, hb5, hlen5, hcw5, hnd3, hdm5,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hdw0 => ?_, hrefs3, hun5, rfl, hm5⟩
        have hdw4' : DenseWatchLargeOk h4 vs4 := viv_denseWatchLargeOk_push_one_ok
          (habs3 hdw0 l0.toNat hl0_lt') (hdw3 hdw0) hdm3 hdm4 rfl rfl hoom3 hoom4
          rfl rfl href3 hl0_lt' hw0_1_lt hw0_1_f (Or.inl hl0_slot') hw3 hpw1_t
        have habs4 : ∀ pr ∈ arenaWatchLargePairs vs4.watch_stk
            (watchOff vs4.watch_vec l1.toNat) (watchSize vs4.watch_vec l1.toNat), pr.2 ≠ cref := by
          intro pr hmem
          obtain ⟨_, _, _, _, _, hoth, _, _⟩ := hpw1_t
          obtain ⟨hsz, hpre⟩ := hoth l1.toNat hl1_lt'
            fun h => hne_lits' (BitVec.eq_of_toNat_eq h).symm
          exact habs3 hdw0 l1.toNat hl1_lt' pr
            (by rwa [hsz, arenaWatchLargePairs_congr_slice hpre] at hmem)
        exact viv_denseWatchLargeOk_push_one_oom habs4 hdw4' hdm4 href3 rfl
          hl1_lt' hw0_2_lt hw0_2_f hw4 hpw2_f rfl rfl hdm5
      · have hpw2_t : Dense.PushWatchPost h4 vs4.watch_vec vs4.watch_stk l1
            (l0 &&& 0x7FFFFFFF#32) cref 2#32 true h5.wlen vs5.watch_vec vs5.watch_stk vs5.wsort :=
          hpw2
        refine head_wp_jnz rfl (fun _ => head_wp_ret rfl ?_) (fun hc => by cases hc)
        exact viv_commit_shrink_post hb5 hlen5 hcw5
          (fun hfd => viv_frameDecOk_congr (hfd3 hfd) (Nat.le_refl _) rfl rfl rfl rfl rfl)
          hnd3 hcfg03 (FullHdr.CfgEq.trans hcfg34 hcfg45) hdm5 hcv3 hal3 hfr3 hpr3 hfl3 htl3
          hmcl3 hext3 rfl rfl rfl rfl rfl hcl3 rfl rfl rfl
          (fun hdw0 => viv_denseWatchLargeOk_push_two_ok (h0 := h3) (h1 := h4) (h2 := h5)
            (vs0 := vs3) (vs1 := vs4) (vs2 := vs5) (habs3 hdw0) (hdw3 hdw0) hdm3 hoom3 href3
            hgarb3 (fun _ _ _ => rfl) rfl rfl hl0_lt' hl1_lt' hl0_slot' hl1_slot' hne_lits'
            hw3 hpw1_t rfl rfl hdm4 hoom4 hw4 hpw2_t rfl rfl hdm5 hoom5)
          hrefs3 hun3 hun5 hgu3 (Or.inl rfl) (fun h20 => False.elim (by cases h20)) hQ hm5

/-! ## 6. Shrink Glue/Shrk/Flags Entry (`3 ≤ olen`) -/

private theorem viv_commit_nhdr_core_wp {Γ : Env}
    {hp ar_ptr ws2_ptr : BitVec 64} {cref olen hdr0 old_sz_bv : BitVec 32}
    {arL2 : List (BitVec 32)} {Rf : Mem 64 → Prop} {mL2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hcref_lt : cref.toNat < arL2.length)
    (hpre_lt : cref.toNat + 3 + old_sz_bv.toNat - 1 < arL2.length)
    (hmL2 : (array (t := i32) ar_ptr arL2 ⋆ Rf) mL2)
    (hPost : ∀ m_f,
      let nh0 := if hdr0 &&& 4194304#32 ≠ 0#32 ∧ hdr0 &&& 524287#32 ≥ olen
        then hdr0 &&& ~~~524287#32 ||| (olen - 1#32) &&& 524287#32 else hdr0
      let nh1 := if nh0 &&& 8388608#32 = 0#32 then nh0 ||| 8388608#32 else nh0
      let ar_pre := if hdr0 &&& 8388608#32 = 0#32
        then arL2.set (cref.toNat + 3 + old_sz_bv.toNat - 1) 4294967295#32 else arL2
      (array (t := i32) ar_ptr (ar_pre.set cref.toNat nh1) ⋆ Rf) m_f →
      wp Γ Q X (vivCommitPushTwoExpr hp ws2_ptr cref) m_f) :
    wp Γ Q X (vivCommitNhdrFlagsExpr hp ar_ptr ws2_ptr cref olen hdr0 old_sz_bv) mL2 := by
  unfold vivCommitNhdrFlagsExpr
  have hbits_all := viv_bv32_glue_shrk_bits hdr0 olen
  let nh0 := if hdr0 &&& 4194304#32 ≠ 0#32 ∧ hdr0 &&& 524287#32 ≥ olen
    then hdr0 &&& ~~~524287#32 ||| (olen - 1#32) &&& 524287#32 else hdr0
  let nh1 := if nh0 &&& 8388608#32 = 0#32 then nh0 ||| 8388608#32 else nh0
  let ar_pre := if hdr0 &&& 8388608#32 = 0#32
    then arL2.set (cref.toNat + 3 + old_sz_bv.toNat - 1) 4294967295#32 else arL2
  have har_pre_len : ar_pre.length = arL2.length := by
    by_cases h0 : hdr0 &&& 8388608#32 = 0#32 <;> simp [ar_pre, h0]
  refine wp_join_group (fun p m_0 => mL2 = m_0 ∧ nh0 = p.fst)
    (fun _ p m_0 h0 => ?_) (fun Js_g hJs_g => ?_)
  · rcases p with ⟨p0, ⟨⟩⟩; rcases h0 with ⟨rfl, rfl⟩
    refine wp_join_group (fun p1 m_1 => nh1 = p1.fst ∧ (array (t := i32) ar_ptr ar_pre ⋆ Rf) m_1)
      (fun _ p1 m_1 h1 => ?_) (fun Js_sh hJs_sh => ?_)
    · rcases p1 with ⟨p1v, ⟨⟩⟩; rcases h1 with ⟨rfl, hm_1⟩
      have hs := store_array nh1 (by decide) (har_pre_len.symm ▸ hcref_lt) hm_1
      exact head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl
        ⟨(vc_addr_u32 ar_ptr cref).symm ▸ hs.1, hPost _ ((vc_addr_u32 ar_ptr cref).symm ▸ hs.2)⟩
    · refine head_wp_and rfl rfl <| vc_jnz_eq ?_ ?_
      · intro h0_raw
        have h0 : nh0 &&& 8388608#32 = 0#32 := h0_raw
        have h0_ar : hdr0 &&& 8388608#32 = 0#32 := hbits_all.2.2.2.2.2.mp h0
        have hs := store_array 4294967295#32 (by decide) hpre_lt hmL2
        refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
          head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_sub rfl rfl <|
          head_wp_mul rfl rfl <| head_wp_add rfl rfl
            ⟨(vc_addr_c3sub1 ar_ptr cref old_sz_bv).symm ▸ hs.1,
              head_wp_or rfl rfl <| hJs_sh _ _ ⟨by dsimp only [nh1]; rw [vc_ite_t h0]; rfl,
                by dsimp only [ar_pre]; rw [vc_ite_t h0_ar]
                   exact (vc_addr_c3sub1 ar_ptr cref old_sz_bv).symm ▸ hs.2⟩⟩
      · intro hnz_raw
        have hnz : nh0 &&& 8388608#32 ≠ 0#32 := hnz_raw
        have hnz_ar : hdr0 &&& 8388608#32 ≠ 0#32 := fun h0 => hnz (hbits_all.2.2.2.2.2.mpr h0)
        exact hJs_sh (nh0, ()) mL2 ⟨by dsimp only [nh1]; rw [vc_ite_f hnz],
          by dsimp only [ar_pre]; rw [vc_ite_f hnz_ar]; exact hmL2⟩
  · refine head_wp_and rfl rfl <| vc_jnz_ne ?_ fun hnred =>
      hJs_g (hdr0, ()) mL2 ⟨rfl, by dsimp only [nh0]; rw [vc_ite_f fun h => h.1 hnred]⟩
    intro hred_raw
    have hred : hdr0 &&& 4194304#32 ≠ 0#32 := hred_raw
    refine head_wp_and rfl rfl <| wp_join_group (fun p m => mL2 = m ∧ nh0 = p.fst)
      (fun _ p m h => hJs_g p m h) fun Js_in hJs_in => vc_jnz_uge ?_ ?_
    · intro hge
      have hge' : hdr0 &&& 524287#32 ≥ olen := hge
      exact head_wp_not_bits rfl <| head_wp_and rfl rfl <| head_wp_sub rfl rfl <|
        head_wp_and rfl rfl <| head_wp_or rfl rfl <| hJs_in _ mL2
          ⟨rfl, by dsimp only [nh0]; rw [vc_ite_t ⟨hred, hge'⟩]; rfl⟩
    · intro hnge
      exact hJs_in (hdr0, ()) mL2 ⟨rfl, by dsimp only [nh0]; rw [vc_ite_f fun h => hnge h.2]⟩

private theorem viv_commit_nhdr_flags_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {hp ar_ptr ws2_ptr : BitVec 64} {cref olen hdr0 old_sz_bv : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {arL arL2 : List (BitVec 32)}
    {R : Mem 64 → Prop} {mL2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivCommitArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2)
    (hfd2 : VivFrameDecOk h0 vs0 → VivFrameDecOk h2 vs2)
    (hnd2 : ArenaVarsNodup h2.arena_len.toNat vs2.arena)
    (hna2 : NonActiveReason h2 vs2 cref.toNat)
    (hcfg02 : h0.CfgEq h2) (hdm2 : h2.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hfr2 : h2.first_reducible = h0.first_reducible)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (hcl2 : h2.cur_level.toNat ≤ h0.cur_level.toNat)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len) (hoom2 : h2.oom = 0#64)
    (hdw2 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs2)
    (habs2 : DenseWatchLargeOk h0 vs0 → ∀ l < 2 * h2.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l)
        (watchSize vs2.watch_vec l), pr.2 ≠ cref)
    (har_ptr : h2.arena = ar_ptr) (hws2_ptr : h2.work_stk2 = ws2_ptr)
    (hrefs2 : arenaClauseRefs vs2.arena h2.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun2 : ∀ a, a ∉ vivCommitArrs → vs2 a = vs0 a)
    (hgu2 : vs2.glue_used[23]? = vs0.glue_used[23]?)
    (hcref_lt : cref.toNat < vs2.arena.length)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hgarb2 : arenaClauseGarb vs2.arena cref.toNat = false)
    (hhdr0 : hdr0 = vs2.arena[cref.toNat]'hcref_lt)
    (hszo : old_sz_bv.toNat = arenaClauseSize vs2.arena cref.toNat)
    (holen3 : 3 ≤ olen.toNat) (holen_lt : olen.toNat < arenaClauseSize vs2.arena cref.toNat)
    (holen_mv : olen.toNat ≤ h2.max_vars.toNat)
    (harL_len : arL.length = vs2.arena.length)
    (houtL : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + olen.toNat ≤ q → arL[q]? = vs2.arena[q]?)
    (hprefL : ∀ q, q < olen.toNat → arL[cref.toNat + 3 + q]? = vs2.work_stk2[q]?)
    (harL2_eq : arL2 = (arL.set (cref.toNat + 2) olen).set (cref.toNat + 1) 2#32)
    (hlits_lt : ∀ i < olen.toNat, (vs2.work_stk2[i]?.getD 0#32).toNat < 2 * h2.cur_vars.toNat)
    (hlits_nd : ((vs2.work_stk2.take olen.toNat).map fun x => x.toNat / 2).Nodup)
    (hlits_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs2.work_stk2.take olen.toNat).map BitVec.toNat)))
    (hQ : ∀ r h' vs' m', VivCommitPostCond F0 F_cur h0 vs0 hp R Q r h' vs' m')
    (hmL2 : (array (t := i32) h2.arena arL2 ⋆
      (Eq (h2.At hp) ⋆ ArrSet h2 vivCommitArenaRem vs2 ⋆ R)) mL2) :
    wp Γ Q X (vivCommitNhdrFlagsExpr hp ar_ptr ws2_ptr cref olen hdr0 old_sz_bv) mL2 := by
  rw [← har_ptr, ← hws2_ptr]
  have hbits_all := viv_bv32_glue_shrk_bits hdr0 olen
  let nh0 := if hdr0 &&& 4194304#32 ≠ 0#32 ∧ hdr0 &&& 524287#32 ≥ olen
    then hdr0 &&& ~~~524287#32 ||| (olen - 1#32) &&& 524287#32 else hdr0
  let nh1 := if nh0 &&& 8388608#32 = 0#32 then nh0 ||| 8388608#32 else nh0
  have hhdr_eq : hdr0 = arenaHdr vs2.arena cref.toNat := by
    rw [hhdr0]; unfold arenaHdr; rw [List.getElem?_eq_getElem hcref_lt, Option.getD_some]
  let ar_pre := if arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
    then arL2.set (cref.toNat + 3 + old_sz_bv.toNat - 1) 4294967295#32 else arL2
  have harL2_len : arL2.length = vs2.arena.length := by rw [harL2_eq]; simp [harL_len]
  have har2_cap : vs2.arena.length = h2.arena_cap.toNat := hlen2 .arena (by decide)
  have hal_len : h2.arena_len.toNat ≤ vs2.arena.length := har2_cap.symm ▸ hb2.arena_len_le
  have hal_2bd : h2.arena_len.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hb2.arena_len_le hb2.arena_cap_lt
  have hcv_2bd : h2.cur_vars.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hb2.cur_vars_le hb2.max_vars_lt
  have hcb := viv_arena_clause_bounds hcw2.arena hal_len hal_2bd hcv_2bd href2 hgarb2
  have hold1 : 1 ≤ old_sz_bv.toNat :=
    hszo.symm ▸ Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_of_lt (Nat.lt_of_le_of_lt holen3 holen_lt))
  have hnxt_le : cref.toNat + 3 + old_sz_bv.toNat ≤ vs2.arena.length :=
    hszo.symm ▸ Nat.le_trans hcb.1 hal_len
  have hpre_lt : cref.toNat + 3 + old_sz_bv.toNat - 1 < arL2.length :=
    harL2_len.symm ▸ vc_lt_sub1 hold1 hnxt_le
  have har_pre_len : ar_pre.length = vs2.arena.length := by
    by_cases h0 : arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32 <;>
      simp [ar_pre, h0, harL2_len]
  have hws2_len : vs2.work_stk2.length = 2 * h2.max_vars.toNat := hlen2 .work_stk2 (by decide)
  have hws_le : olen.toNat ≤ vs2.work_stk2.length :=
    hws2_len.symm ▸ Nat.le_trans holen_mv (by rw [Nat.two_mul]; exact Nat.le_add_right _ _)
  refine viv_commit_nhdr_core_wp (harL2_len.symm ▸ hcref_lt) hpre_lt hmL2 fun m_f hm_f => ?_
  rw [hhdr_eq] at hm_f
  let ar_fin := ar_pre.set cref.toNat nh1
  let vs3 := { vs2 with arena := ar_fin }
  have harf_eq : ar_fin = (if arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
      then ((arL.set (cref.toNat + 2) (BitVec.ofNat 32 olen.toNat)).set (cref.toNat + 1) 2#32).set
        (cref.toNat + 3 + arenaClauseSize vs2.arena cref.toNat - 1) 4294967295#32
      else (arL.set (cref.toNat + 2) (BitVec.ofNat 32 olen.toNat)).set
        (cref.toNat + 1) 2#32).set cref.toNat nh1 := by
    have hb_ol : BitVec.ofNat 32 olen.toNat = olen := BitVec.eq_of_toNat_eq (by simp)
    rw [hb_ol, ← harL2_eq, ← hszo]
  have har_fin_len : ar_fin.length = vs2.arena.length := (List.length_set ..).trans har_pre_len
  have hfin_sz : arenaClauseSize ar_fin cref.toNat = olen.toNat := by
    unfold arenaClauseSize
    have hget2 : ar_fin[cref.toNat + 2]? = some olen := by
      rw [show ar_fin = ar_pre.set cref.toNat nh1 from rfl,
        List.getElem?_set_ne (vc_ne_add_pos (by decide)).symm]
      have hp2 : ar_pre[cref.toNat + 2]? = arL2[cref.toNat + 2]? := by
        by_cases h0 : arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
        · simp only [ar_pre, h0, ↓reduceIte]
          rw [List.getElem?_set_ne (Nat.ne_of_gt (vc_c2_lt_c3_sub1 hold1))]
        · simp only [ar_pre, h0, ↓reduceIte]
      have hc2_ar : cref.toNat + 2 < arL.length := harL_len.symm ▸
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) cref.toNat)
          (Nat.le_add_right _ _)) hnxt_le
      rw [hp2, harL2_eq, List.getElem?_set_ne (vc_add_ne_add (by decide)),
        List.getElem?_set_self hc2_ar]
    rw [hget2]; rfl
  have harf_lit : ∀ j, j < olen.toNat → ar_fin[cref.toNat + 3 + j]? = vs2.work_stk2[j]? := by
    intro j hj
    have hc3j_gt : cref.toNat + 2 < cref.toNat + 3 + j :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) cref.toNat) (Nat.le_add_right _ j)
    rw [show ar_fin = ar_pre.set cref.toNat nh1 from rfl, List.getElem?_set_ne
      (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hc3j_gt))]
    have hpj : ar_pre[cref.toNat + 3 + j]? = arL2[cref.toNat + 3 + j]? := by
      by_cases h0 : arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
      · simp only [ar_pre, h0, ↓reduceIte]
        rw [List.getElem?_set_ne (Nat.ne_of_gt (vc_lt_add3_sub1 hj (hszo.symm ▸ holen_lt)))]
      · simp only [ar_pre, h0, ↓reduceIte]
    rw [hpj, harL2_eq,
      List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_trans (Nat.add_lt_add_left (by decide : 1 < 2) _)
        hc3j_gt)), List.getElem?_set_ne (Nat.ne_of_lt hc3j_gt)]
    exact hprefL j hj
  have hfin_end : cref.toNat + 3 + arenaClauseSize ar_fin cref.toNat ≤ ar_fin.length := by
    rw [hfin_sz, har_fin_len]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt holen_lt) _) (Nat.le_trans hcb.1 hal_len)
  have hfin_lits : arenaClauseLits ar_fin cref.toNat =
      (vs2.work_stk2.take olen.toNat).map BitVec.toNat := by
    rw [viv_slice_eq_range_map hfin_sz (by rw [← hfin_sz]; exact hfin_end)]
    congr 1
    refine List.ext_getElem (by simp [hws_le]) fun j hj1 _ => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    have hj : j < olen.toNat := by simpa using hj1
    rw [harf_lit j hj, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj hws_le)]; rfl
  have hbits' : let mid := if arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
                 then arenaHdr vs2.arena cref.toNat ||| 8388608#32
                 else arenaHdr vs2.arena cref.toNat
               nh1 &&& 524288#32 = mid &&& 524288#32 ∧ nh1 &&& 8388608#32 = mid &&& 8388608#32 ∧
                 nh1 &&& 4194304#32 = mid &&& 4194304#32 ∧ nh1 &&& 2097152#32 = mid &&& 2097152#32 ∧
                 nh1 &&& 16777216#32 = mid &&& 16777216#32 := by
    rw [← hhdr_eq]
    exact ⟨hbits_all.1, hbits_all.2.1, hbits_all.2.2.1, hbits_all.2.2.2.1, hbits_all.2.2.2.2.1⟩
  have hcw_s := viv_commit_shrink_cw hb2 hlen2 hcw2 hnd2 hna2 hdm2 href2 hgarb2
    holen3 holen_lt harL_len houtL harf_eq hbits'
    (by rw [hfin_lits]; intro l hl
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hl; subst hjeq
        simp only [List.length_map, List.length_take] at hj
        have hj' : j < olen.toNat := (Nat.lt_min.mp hj).1
        have hlj := hlits_lt j hj'
        simp only [List.getElem_map, List.getElem_take]
        rwa [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj' hws_le), Option.getD_some] at hlj)
    (by rw [hfin_lits, List.map_map]; exact hlits_nd)
    (by rw [hfin_lits]; exact hlits_ent)
  have hrem3 : ArrSet h2 vivCommitArenaRem vs2 = ArrSet h2 vivCommitArenaRem vs3 := by
    refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .arena := fun heq => by subst heq; simp [vivCommitArenaRem] at ha
    cases a <;> first | exact False.elim (hne rfl) | rfl
  have hm3 : (Eq (h2.At hp) ⋆ ArrSet h2 vivCommitArrs vs3 ⋆ R) m_f := by
    rw [hrem3] at hm_f
    have hm_f' : (array (t := i32) h2.arena ar_fin ⋆
        (Eq (h2.At hp) ⋆ ArrSet h2 vivCommitArenaRem vs3 ⋆ R)) m_f := by
      dsimp only [ar_fin, ar_pre, nh1, nh0]; simp only [hhdr_eq]; exact hm_f
    exact viv_commit_merge_arena (h := h2) (vs := vs3) (vc_sep4_2u hm_f')
  have hdw3 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs3 := by
    intro hdw0
    refine viv_denseWatchLargeOk_of_abs_upd (hdw2 hdw0) rfl rfl
      hcw_s.2.2.2.1 (habs2 hdw0) fun r hr hne => ?_
    have hwf_r := hcw2.arena.refs_wf r hr; have hwf_c := hcw2.arena.refs_wf cref.toNat href2
    have hdisj := Forward.arenaRefs_disjoint hr href2 hne
    have hsz_r : 2 ≤ arenaClauseSize vs2.arena r := Nat.le_of_lt hwf_r.2.1
    have h5_r : r + 5 ≤ r + 3 + arenaClauseSize vs2.arena r :=
      Nat.add_assoc r 3 2 ▸ Nat.add_le_add_left hsz_r (r + 3)
    have har_r : ∀ k, r ≤ k → k < r + 5 → ar_fin[k]? = vs2.arena[k]? := fun k hk1 hk2 => by
      have hout_r : k < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs2.arena cref.toNat ≤ k :=
        hdisj.imp (fun h => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk2 h5_r)
            (Nat.le_trans hwf_r.2.2.1 h))
          (fun h => Nat.le_trans hwf_c.2.2.1 (Nat.le_trans h hk1))
      have hne0 : cref.toNat ≠ k := hout_r.elim Nat.ne_of_gt fun h =>
        Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
          (Nat.le_trans (Nat.le_add_right _ _) h))
      have hne1 : cref.toNat + 1 ≠ k := hout_r.elim
        (fun h => Nat.ne_of_gt (Nat.lt_trans h (Nat.lt_succ_self _)))
        fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) _) (Nat.le_add_right _ _)) h)
      have hne2 : cref.toNat + 2 ≠ k := hout_r.elim
        (fun h => Nat.ne_of_gt (Nat.lt_trans h (Nat.lt_add_of_pos_right (by decide : 0 < 2))))
        fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) (Nat.le_add_right _ _)) h)
      have hne_e : cref.toNat + 3 + arenaClauseSize vs2.arena cref.toNat - 1 ≠ k := hout_r.elim
        (fun h => Nat.ne_of_gt (Nat.lt_trans h (vc_c_lt_c3_sub1 (hszo ▸ hold1))))
        fun h => Nat.ne_of_lt (vc_lt_sub1 (hszo ▸ hold1) h)
      have houtL_k : arL[k]? = vs2.arena[k]? := houtL k (hout_r.imp
        (fun h => Nat.lt_trans h (Nat.lt_add_of_pos_right (by decide : 0 < 3)))
        (fun h => Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt holen_lt) _) h))
      rw [harf_eq, List.getElem?_set_ne hne0]
      by_cases h0 : arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
      · rw [vc_ite_t h0, List.getElem?_set_ne hne_e, List.getElem?_set_ne hne1,
          List.getElem?_set_ne hne2]; exact houtL_k
      · rw [vc_ite_f h0, List.getElem?_set_ne hne1, List.getElem?_set_ne hne2]; exact houtL_k
    exact ⟨by unfold arenaClauseGarb arenaHdr; dsimp only [vs3]
              exact congrArg (fun x => (x.getD 0#32 &&& 0x00080000#32) != 0#32)
                (har_r r (Nat.le_refl _) (Nat.lt_add_of_pos_right (by decide))),
      by dsimp only [vs3]; rw [har_r (r + 3) (Nat.le_add_right r 3)
          (Nat.add_lt_add_left (by decide : 3 < 5) r)],
      by dsimp only [vs3]; rw [har_r (r + 4) (Nat.le_add_right r 4)
          (Nat.add_lt_add_left (by decide : 4 < 5) r)]⟩
  have h0_ol : 0 < olen.toNat := Nat.lt_of_lt_of_le (by decide : 0 < 3) holen3
  have h1_ol : 1 < olen.toNat := Nat.lt_of_lt_of_le (by decide : 1 < 3) holen3
  have harf_slot0 : (ar_fin[cref.toNat + 3]?.getD 0#32).toNat =
      (vs2.work_stk2[0]?.getD 0#32).toNat := by rw [harf_lit 0 h0_ol]
  have harf_slot1 : (ar_fin[cref.toNat + 4]?.getD 0#32).toNat =
      (vs2.work_stk2[1]?.getD 0#32).toNat := by rw [harf_lit 1 h1_ol]
  have hne_lits2 : vs2.work_stk2[0]?.getD 0#32 ≠ vs2.work_stk2[1]?.getD 0#32 := by
    have h01 := (List.pairwise_iff_getElem.mp hlits_nd) 0 1
      (by simp only [List.length_map, List.length_take]
          exact Nat.lt_min.mpr ⟨h0_ol, Nat.lt_of_lt_of_le h0_ol hws_le⟩)
      (by simp only [List.length_map, List.length_take]
          exact Nat.lt_min.mpr ⟨h1_ol, Nat.lt_of_lt_of_le h1_ol hws_le⟩)
      (by decide)
    simp only [List.getElem_map, List.getElem_take] at h01
    intro heq; apply h01
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le h0_ol hws_le),
      List.getElem?_eq_getElem (Nat.lt_of_lt_of_le h1_ol hws_le),
      Option.getD_some, Option.getD_some] at heq
    rw [heq]
  have hun3 : ∀ a, a ∉ vivCommitArrs → vs3 a = vs0 a := fun a ha =>
    (by cases a <;> first | rfl | exact absurd (by decide) ha : vs3 a = vs2 a).trans (hun2 a ha)
  have hcref_ne : cref ≠ 4294967295#32 := fun h => by
    apply hcb.2.2.2.2.2.1; rw [h]; decide
  have hcref_lt' : cref.toNat < 2147483648 :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
      (Nat.le_trans (Nat.le_add_right _ _) hcb.1))
      (Nat.le_of_lt (Nat.lt_trans hal_2bd (by unfold dimacsBound; decide)))
  have hmv_pos : 0 < h2.max_vars.toNat := Nat.lt_of_lt_of_le h0_ol holen_mv
  exact viv_commit_push_two_wp hBt hPush hb2 hcw_s.1 hcw_s.2.1
    (fun hfd => viv_frameDecOk_congr (hfd2 hfd) (Nat.le_refl _) rfl rfl rfl rfl rfl)
    hcw_s.2.2.1 hcfg02 hdm2 hcv2 hal2 hfr2 hpr2 hfl2 hcl2 htl2 hmcl2 hext2 hoom2 hdw3 habs2
    (hlits_lt 0 h0_ol) (hlits_lt 1 h1_ol) harf_slot0 harf_slot1 hne_lits2 hcw_s.2.2.2.2.2
    rfl (hcw_s.2.2.2.1.trans hrefs2) hun3 hgu2 hcref_ne hcref_lt' hcw_s.2.2.2.2.1 hmv_pos hQ hm3

public theorem viv_commit_shrink_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hMarkAdded : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec)
    {hp ar_ptr ws2_ptr : BitVec 64} {cref olen hdr0 old_sz_bv : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivCommitArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2)
    (hfd2 : VivFrameDecOk h0 vs0 → VivFrameDecOk h2 vs2)
    (hnd2 : ArenaVarsNodup h2.arena_len.toNat vs2.arena)
    (hna2 : NonActiveReason h2 vs2 cref.toNat)
    (hcfg02 : h0.CfgEq h2) (hdm2 : h2.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hfr2 : h2.first_reducible = h0.first_reducible)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (hcl2 : h2.cur_level.toNat ≤ h0.cur_level.toNat)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len) (hoom2 : h2.oom = 0#64)
    (hdw2 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs2)
    (habs2 : DenseWatchLargeOk h0 vs0 → ∀ l < 2 * h2.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l)
        (watchSize vs2.watch_vec l), pr.2 ≠ cref)
    (har_ptr : h2.arena = ar_ptr) (hws2_ptr : h2.work_stk2 = ws2_ptr)
    (hrefs2 : arenaClauseRefs vs2.arena h2.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun2 : ∀ a, a ∉ vivCommitArrs → vs2 a = vs0 a)
    (hgu2 : vs2.glue_used[23]? = vs0.glue_used[23]?)
    (hcref_lt : cref.toNat < vs2.arena.length)
    (hcref_bd : cref.toNat + 3 + old_sz_bv.toNat < 2 * dimacsBound)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hgarb2 : arenaClauseGarb vs2.arena cref.toNat = false)
    (hhdr0 : hdr0 = vs2.arena[cref.toNat]'hcref_lt)
    (hszo : old_sz_bv.toNat = arenaClauseSize vs2.arena cref.toNat)
    (holen3 : 3 ≤ olen.toNat) (holen_lt : olen.toNat < arenaClauseSize vs2.arena cref.toNat)
    (holen_mv : olen.toNat ≤ h2.max_vars.toNat)
    (hlits_lt : ∀ i < olen.toNat, (vs2.work_stk2[i]?.getD 0#32).toNat < 2 * h2.cur_vars.toNat)
    (hlits_nd : ((vs2.work_stk2.take olen.toNat).map fun x => x.toNat / 2).Nodup)
    (hlits_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs2.work_stk2.take olen.toNat).map BitVec.toNat)))
    (hQ : ∀ r h' vs' m', VivCommitPostCond F0 F_cur h0 vs0 hp R Q r h' vs' m')
    (hm2 : (Eq (h2.At hp) ⋆ ArrSet h2 vivCommitArrs vs2 ⋆ R) m2) :
    wp Γ Q X (vivCommitShrinkExpr hp ar_ptr ws2_ptr cref olen hdr0 old_sz_bv) m2 := by
  unfold vivCommitShrinkExpr
  have har2_cap : vs2.arena.length = h2.arena_cap.toNat := hlen2 .arena (by decide)
  have hal_len : h2.arena_len.toNat ≤ vs2.arena.length := har2_cap.symm ▸ hb2.arena_len_le
  have hal_2bd : h2.arena_len.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hb2.arena_len_le hb2.arena_cap_lt
  have hcv_2bd : h2.cur_vars.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hb2.cur_vars_le hb2.max_vars_lt
  have hcb := viv_arena_clause_bounds hcw2.arena hal_len hal_2bd hcv_2bd href2 hgarb2
  have hbd_ar2 : cref.toNat + 3 + old_sz_bv.toNat ≤ vs2.arena.length :=
    hszo.symm ▸ Nat.le_trans hcb.1 hal_len
  have hlits_old : ∀ k < old_sz_bv.toNat, ∀ hk : cref.toNat + 3 + k < vs2.arena.length,
      (vs2.arena[cref.toNat + 3 + k]'hk).toNat < 2 * h2.max_vars.toNat := fun k hk_l hk_ar =>
    Nat.lt_of_lt_of_le
      (hcw2.arena.lits_lt cref.toNat href2 hgarb2 _
        ((arenaClauseLits_mem_iff (hszo ▸ hbd_ar2)).mpr
          ⟨k, hszo ▸ hk_l, by rw [List.getElem?_eq_getElem hk_ar]; rfl⟩))
      (Nat.mul_le_mul_left 2 hb2.cur_vars_le)
  refine viv_commit_elim_c_if_wp hb2 hlen2 har_ptr hbd_ar2 hcref_bd hlits_old hm2 ?_
  intro fl1 m2' hfl1 hm2'
  let vs2' := { vs2 with flags := fl1 }
  have hlen2' : ArrLensOk h2 vivCommitArrs vs2' :=
    viv_arrLensOk_with_tag hlen2 fun a _ => by cases a <;> first | rfl | exact hfl1
  have hcref_ar : cref.toNat + 3 + olen.toNat ≤ vs2'.arena.length :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt (hszo ▸ holen_lt)) _) hbd_ar2
  refine viv_commit_copy_loop_wp hb2 hlen2' har_ptr hws2_ptr hcref_ar holen_mv hm2' ?_
  intro arL mL harL_len houtL hprefL hmL
  let vsL := { vs2' with arena := arL }
  have hlenL : ArrLensOk h2 vivCommitArrs vsL :=
    viv_arrLensOk_with_tag hlen2' fun a _ => by cases a <;> first | rfl | exact harL_len
  have hbd_arL : cref.toNat + 3 + old_sz_bv.toNat ≤ vsL.arena.length :=
    show cref.toNat + 3 + old_sz_bv.toNat ≤ arL.length from harL_len.symm ▸ hbd_ar2
  refine viv_commit_mark_added_if_wp hMarkAdded hb2 hlenL har_ptr hbd_arL hmL ?_
  intro fl2 gu2 mL_ma hfl2_len hgu2_len hgu23_ma hmL_ma
  let vs_base := { vs2 with flags := fl2, glue_used := gu2 }
  have hlen_base : ArrLensOk h2 vivCommitArrs vs_base :=
    viv_arrLensOk_with_tag hlen2 fun a _ => by
      cases a <;> first | rfl | exact hfl2_len.trans hfl1 | exact hgu2_len
  have hcw_base : CoreWitnessInv F0 F_cur h2 vs_base :=
    viv_commit_cw_with_watches hcw2 rfl rfl rfl rfl
      (fun hinc => hcw2.inconsistent_sound hinc) rfl rfl rfl rfl rfl rfl rfl hcw2.watches
  have hdw_base : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs_base := fun hdw0 =>
    viv_denseWatchLargeOk_of_arenaKeep (hdw2 hdw0) rfl rfl rfl id rfl rfl rfl
      (fun _ _ => ⟨rfl, rfl, rfl⟩)
  have hun_base : ∀ a, a ∉ vivCommitArrs → vs_base a = vs0 a := fun a ha =>
    (by cases a <;> first | rfl | exact absurd (by decide) ha : vs_base a = vs2 a).trans (hun2 a ha)
  have hvsL_eq : { vsL with flags := fl2, glue_used := gu2 } = { vs_base with arena := arL } := by
    cases vs2; rfl
  rw [hvsL_eq] at hmL_ma; rw [← har_ptr]
  have hmL_c := viv_commit_carve_arena (h := h2) (vs := { vs_base with arena := arL }) hmL_ma
  have hrem_eq : ArrSet h2 vivCommitArenaRem { vs_base with arena := arL } =
      ArrSet h2 vivCommitArenaRem vs_base := by
    refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .arena := fun heq => by subst heq; simp [vivCommitArenaRem] at ha
    cases a <;> first | exact False.elim (hne rfl) | rfl
  rw [hrem_eq] at hmL_c
  have hcref2_lt : cref.toNat + 2 < arL.length :=
    harL_len.symm ▸ Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) cref.toNat)
        (Nat.le_add_right _ _)) hbd_ar2
  have hcref1_lt : cref.toNat + 1 < (arL.set (cref.toNat + 2) olen).length := by
    rw [List.length_set]
    exact Nat.lt_trans (Nat.add_lt_add_left (by decide : 1 < 2) cref.toNat) hcref2_lt
  refine vc_wp_st32_ck (off := 2) hcref2_lt (vc_sep4_2 hmL_c) fun mL1 hmL1 =>
    vc_wp_st32_ck (off := 1) hcref1_lt hmL1 fun mL2 hmL2 =>
      viv_commit_nhdr_flags_wp hBt hPush hb2 hlen_base hcw_base
        (fun hfd => viv_frameDecOk_congr (hfd2 hfd) (Nat.le_refl _) rfl rfl rfl rfl rfl)
        hnd2 hna2 hcfg02 hdm2 hcv2 hal2 hfr2 hpr2 hfl2 hcl2 htl2 hmcl2 hext2 hoom2 hdw_base habs2
        rfl hws2_ptr hrefs2 hun_base (hgu23_ma.trans hgu2) hcref_lt href2 hgarb2
        hhdr0 hszo holen3 holen_lt holen_mv harL_len houtL hprefL rfl
        hlits_lt hlits_nd hlits_ent hQ hmL2

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
