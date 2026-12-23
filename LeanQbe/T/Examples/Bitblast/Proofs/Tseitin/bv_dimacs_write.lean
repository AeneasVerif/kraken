/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin
public import LeanQbe.T.Examples.Bitblast.Src.Tseitin
public import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_dimacs_write_clauses
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes

/-!
# WP Soundness Proof for `bv_dimacs_write` (`Proofs.Tseitin.bv_dimacs_write`)

Proves `bv_dimacs_write_bytes_at_wp`, `bv_dimacs_write_at_wp`, and `bv_dimacs_write_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open Std Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src LeanQbe.T.Examples.Bitblast.Src.Tseitin

/-! ## 0. Pure `Nat`, `BitVec`, `Sep`, & `BVHdrState` Micro-Kit -/

private theorem dw_sep_r {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := by rw [sep_assoc] at h; exact h
private theorem dw_sep_l {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (A ⋆ B ⋆ C) m := by rw [← sep_assoc] at h; exact h
private theorem dw_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  Exists.elim (sep_extract_eq2 h) fun _ hex => loadVal_frame hex.2 (hl hex.1)
private theorem dw_ld_r {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  dw_ld_l (sep_comm P Q ▸ h) hl
private theorem dw_hdr_front6 {H P A M T R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ P ⋆ A ⋆ M ⋆ T ⋆ R) m) : (H ⋆ (P ⋆ A ⋆ M ⋆ T ⋆ R)) m := by
  rw [sep_assoc H P A, sep_assoc H (P ⋆ A) M, sep_assoc H (P ⋆ A ⋆ M) T,
    sep_assoc H (P ⋆ A ⋆ M ⋆ T) R] at h; exact h
private theorem dw_hdr_back6 {H P A M T R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (P ⋆ A ⋆ M ⋆ T ⋆ R)) m) : (H ⋆ P ⋆ A ⋆ M ⋆ T ⋆ R) m := by
  rw [← sep_assoc H (P ⋆ A ⋆ M ⋆ T) R, ← sep_assoc H (P ⋆ A ⋆ M) T,
    ← sep_assoc H (P ⋆ A) M, ← sep_assoc H P A] at h; exact h
private theorem dw_hdr_back7 {H P A M T B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (P ⋆ A ⋆ M ⋆ T ⋆ B ⋆ R)) m) : (H ⋆ P ⋆ A ⋆ M ⋆ T ⋆ B ⋆ R) m := by
  rw [← sep_assoc H (P ⋆ A ⋆ M ⋆ T ⋆ B) R, ← sep_assoc H (P ⋆ A ⋆ M ⋆ T) B,
    ← sep_assoc H (P ⋆ A ⋆ M) T, ← sep_assoc H (P ⋆ A) M, ← sep_assoc H P A] at h; exact h
private theorem dw_aig_front6 {H P A M T R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ P ⋆ A ⋆ M ⋆ T ⋆ R) m) : (A ⋆ (H ⋆ P ⋆ M ⋆ T ⋆ R)) m := by
  rw [sep_comm (H ⋆ P) A, sep_assoc A (H ⋆ P) M, sep_assoc A (H ⋆ P ⋆ M) T,
    sep_assoc A (H ⋆ P ⋆ M ⋆ T) R] at h; exact h
private theorem dw_tail_front6 {H P A M T R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ P ⋆ A ⋆ M ⋆ T ⋆ R) m) : (T ⋆ (H ⋆ P ⋆ A ⋆ M ⋆ R)) m := by
  rw [sep_assoc (H ⋆ P ⋆ A ⋆ M) T R, sep_comm T R, ← sep_assoc (H ⋆ P ⋆ A ⋆ M) R T,
    sep_comm _ T] at h; exact h
private theorem dw_p2_aig_front {W T H P A M R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ (T ⋆ H ⋆ P ⋆ A ⋆ M ⋆ R)) m) : (A ⋆ (W ⋆ (T ⋆ H ⋆ P ⋆ M ⋆ R))) m := by
  rw [sep_comm (T ⋆ H ⋆ P) A, sep_assoc A (T ⋆ H ⋆ P) M, sep_assoc A (T ⋆ H ⋆ P ⋆ M) R,
    ← sep_assoc W A, sep_comm W A, sep_assoc A W] at h; exact h
private theorem dw_p2_fin_perm {B T H P A M R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (T ⋆ H ⋆ P ⋆ A ⋆ M ⋆ R)) m) : (H ⋆ (P ⋆ A ⋆ M ⋆ T ⋆ B ⋆ R)) m := by
  rw [sep_comm T H, sep_assoc H T P, sep_comm T P, ← sep_assoc H P T,
    sep_assoc (H ⋆ P) T A, sep_comm T A, ← sep_assoc (H ⋆ P) A T,
    sep_assoc (H ⋆ P ⋆ A) T M, sep_comm T M, ← sep_assoc (H ⋆ P ⋆ A) M T,
    sep_comm B, sep_assoc (H ⋆ P ⋆ A ⋆ M ⋆ T) R B, sep_comm R B,
    ← sep_assoc (H ⋆ P ⋆ A ⋆ M ⋆ T) B R, sep_assoc H P A, sep_assoc H (P ⋆ A) M,
    sep_assoc H (P ⋆ A ⋆ M) T, sep_assoc H (P ⋆ A ⋆ M ⋆ T) B,
    sep_assoc H (P ⋆ A ⋆ M ⋆ T ⋆ B) R] at h; exact h
private theorem dw_root0_split {H G A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (G ⋆ (A ⋆ B)) ⋆ R) m) : (A ⋆ (B ⋆ (H ⋆ G ⋆ R))) m := by
  rw [← sep_assoc H G (A ⋆ B), sep_assoc (H ⋆ G) (A ⋆ B) R, sep_comm (H ⋆ G) ((A ⋆ B) ⋆ R),
    sep_assoc (A ⋆ B) R (H ⋆ G), sep_comm R (H ⋆ G), sep_assoc A B ((H ⋆ G) ⋆ R)] at h; exact h
private theorem dw_root0_fin {B A H G R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ (H ⋆ G ⋆ R))) m) : (H ⋆ (G ⋆ (A ⋆ B) ⋆ R)) m := by
  rw [← sep_assoc B A, sep_comm B A, sep_comm (A ⋆ B), sep_assoc H G R,
    sep_assoc H (G ⋆ R) (A ⋆ B), sep_assoc G R (A ⋆ B), sep_comm R (A ⋆ B),
    ← sep_assoc G (A ⋆ B) R] at h; exact h
private theorem dw_bytes_to_reg6 {H P P' A M T T' R : Mem 64 → Prop} {m : Mem 64}
    (hp : ∀ x, P x → P' x) (ht : ∀ x, T x → T' x) (h : (H ⋆ P ⋆ A ⋆ M ⋆ T ⋆ R) m) :
    (H ⋆ P' ⋆ A ⋆ M ⋆ T' ⋆ R) m :=
  sep_mono (fun _ => sep_mono (fun _ => sep_mono (fun _ => sep_mono (fun _ => sep_mono_r hp))))
    (sep_mono (fun _ => sep_mono_r ht) h)
private theorem dw_bytes_to_reg7 {H P P' A M T T' B R : Mem 64 → Prop} {m : Mem 64}
    (hp : ∀ x, P x → P' x) (ht : ∀ x, T x → T' x) (h : (H ⋆ P ⋆ A ⋆ M ⋆ T ⋆ B ⋆ R) m) :
    (H ⋆ P' ⋆ A ⋆ M ⋆ T' ⋆ B ⋆ R) m :=
  sep_mono (fun _ => sep_mono (fun _ => sep_mono (fun _ => sep_mono
    (fun _ => sep_mono (fun _ => sep_mono_r hp)))))
    (sep_mono (fun _ => sep_mono (fun _ => sep_mono_r ht)) h)
private theorem dw_lt_of_add_lt_l {a b c : Nat} (h : a + b < c) : b < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_left b a) h
private theorem dw_lt_64_of_28 {n : Nat} (h : n < 2 ^ 28) : n < 2 ^ 64 := Nat.lt_trans h (by decide)
private theorem dw_lt_32_of_28 {n : Nat} (h : n < 2 ^ 28) : n < 2 ^ 32 := Nat.lt_trans h (by decide)
private theorem dw_sub_lt_of_lt {a b c : Nat} (h : a < c) : a - b < c :=
  Nat.lt_of_le_of_lt (Nat.sub_le a b) h
private theorem dw_lt_of_not_ge_le {a b : Nat} (hle : a ≤ b) (h : ¬ a < b) : a = b :=
  Nat.le_antisymm hle (Nat.le_of_not_lt h)
private theorem dw_zext64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem dw_add_sub_assoc_eq {a b c : Nat} (h : b ≤ a) (hc : c ≤ a - b) :
    (a - c) - b + c = a - b := by
  have h1 : b + c ≤ a := by
    have := Nat.add_le_add_left hc b; rwa [Nat.add_sub_of_le h] at this
  rw [Nat.sub_sub, Nat.add_comm c b, ← Nat.sub_add_comm h1, Nat.add_sub_add_right]
private theorem dw_bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem dw_bv64_ult_eq {a b : BitVec 64} : a.ult b = decide (a.toNat < b.toNat) := rfl
private theorem dw_bv32_ult_eq {a b : BitVec 32} : a.ult b = decide (a.toNat < b.toNat) := rfl
private theorem dw_bv32_ule_eq {a b : BitVec 32} : a.ule b = decide (a.toNat ≤ b.toNat) := rfl
private theorem dw_bv64_ule_eq {a b : BitVec 64} : a.ule b = decide (a.toNat ≤ b.toNat) := rfl

private theorem hdr_load_u64 {h : BitVec 64} {s : BVHdrState} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < 10) (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + BitVec.ofNat 64 (8 * i)) = some (s.u64s[i]'hi) := by
  unfold bvHdrMem at hm; rw [sep_assoc] at hm
  exact loadVal_array64 hi hm
private theorem hdr_load_u32 {h : BitVec 64} {s : BVHdrState} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < 12) (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + BitVec.ofNat 64 (80 + 4 * i)) = some (s.u32s[i]'hi) := by
  unfold bvHdrMem at hm; rw [sep_comm (array64 h s.u64s), sep_assoc] at hm
  have hl := loadVal_array (t := i32) (xs := s.u32s) (i := i) (by decide) hi hm
  rw [show i32.bytes = 4 from rfl, BitVec.add_assoc, show (80 : BitVec 64) +
    BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (80 + 4 * i) from
    (BitVec.ofNat_add 80 (4 * i)).symm] at hl; exact hl
private theorem hdr_store_dimacs_start {h : BitVec 64} {s : BVHdrState} {R : Mem 64 → Prop}
    {m : Mem 64} (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 72#64) ∧
      (bvHdrMem h { s with dimacs_start := v } ⋆ R) (storeMem m i64 (h + 72#64) v) := by
  unfold bvHdrMem at hm ⊢; rw [sep_assoc] at hm ⊢
  exact store_array64 (xs := s.u64s) (i := 9) v (show 9 < s.u64s.length from Nat.lt_succ_self 9) hm
private theorem hdr_store_oom {h : BitVec 64} {s : BVHdrState} {R : Mem 64 → Prop} {m : Mem 64}
    (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 120#64) ∧
      (bvHdrMem h { s with oom := v } ⋆ R) (storeMem m i32 (h + 120#64) v) := by
  unfold bvHdrMem at hm ⊢; rw [sep_comm (array64 h s.u64s), sep_assoc] at hm
  have hs := store_array (t := i32) (xs := s.u32s) (i := 10) v (by decide)
    (show 10 < s.u32s.length from Nat.lt_succ_of_lt (Nat.lt_succ_self 10)) hm
  rw [BitVec.add_assoc] at hs; exact ⟨hs.1, by rw [sep_comm (array64 h _), sep_assoc]; exact hs.2⟩
private theorem hdr_store_dimacs_len {h : BitVec 64} {s : BVHdrState} {R : Mem 64 → Prop}
    {m : Mem 64} (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 124#64) ∧
      (bvHdrMem h { s with dimacs_len := v } ⋆ R) (storeMem m i32 (h + 124#64) v) := by
  unfold bvHdrMem at hm ⊢; rw [sep_comm (array64 h s.u64s), sep_assoc] at hm
  have hs := store_array (t := i32) (xs := s.u32s) (i := 11) v (by decide)
    (show 11 < s.u32s.length from Nat.lt_succ_self 11) hm
  rw [BitVec.add_assoc] at hs; exact ⟨hs.1, by rw [sep_comm (array64 h _), sep_assoc]; exact hs.2⟩
private theorem hdr_load_work_base {h : BitVec 64} {s : BVHdrState} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (bvHdrMem h s ⋆ R) m) : loadVal m i64 h = some s.work_base := by
  have hl := hdr_load_u64 0 (by decide) hm
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at hl; exact hl
private theorem dw_load_bytes_only {base : BitVec 64} {bs : List UInt8} {i : Nat} {m : Mem 64}
    (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : bytes base bs m) :
    loadVal m i8 (base + BitVec.ofNat 64 i) = some (BitVec.ofNat 8 (bs[i]'hi).toNat) :=
  load_bytes_at hi hlen (by rw [sep_emp]; exact hm)
private def oomRet {V L} (h : V i64) : Expr V L [Ty.bool] :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 120#64, ())⟩ fun p1 =>
  Expr.store (t := i32) (Arg.imm 1#32) (Arg.var p1.1) (
  Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 72#64, ())⟩ fun p2 =>
  Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p2.1) (
  Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 124#64, ())⟩ fun p3 =>
  Expr.store (t := i32) (Arg.imm 0#32) (Arg.var p3.1)
    (Expr.ret (Arg.imm (t := Ty.bool) false, ()))))
private theorem wp_oomRet {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (h : BitVec 64) (hdr : BVHdrState) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bvHdrMem h hdr ⋆ R) m)
    (hQ : ∀ hdr' : BVHdrState,
      hdr' = { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } →
      ∀ m', (bvHdrMem h hdr' ⋆ R) m' → Q (false, ()) m') : wp Γ Q X (oomRet h) m := by
  unfold oomRet
  exact head_wp_add rfl rfl <| head_wp_store rfl rfl (hdr_store_oom 1#32 hm) fun _ hm1 =>
    head_wp_add rfl rfl <| head_wp_store rfl rfl (hdr_store_dimacs_start 0#64 hm1) fun _ hm2 =>
      head_wp_add rfl rfl <| head_wp_store rfl rfl (hdr_store_dimacs_len 0#32 hm2) fun m3 hm3 =>
        head_wp_ret rfl (hQ _ rfl m3 hm3)
private theorem wp_maxUpdate {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Val i32) (k : Tup Val [i32] → Expr Val Cont rs)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (max a.toNat b.toNat), ())) m) :
    wp Γ Q X (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons k Blocks.nil) fun Js =>
      Expr.let_ ⟨OpCode.cmp CmpOp.ugt i32 Ty.bool rfl, (Arg.var a, Arg.var b, ())⟩ fun c =>
      Expr.jnz (Arg.var c.1)
        (Expr.jump Js.1 (Arg.var a, ())) (Expr.jump Js.1 (Arg.var b, ()))) m := by
  refine wp_join_state_pure (ts := [i32]) (α := Val i32 × Unit) (fun s => (s.1, ()))
    (fun s => s.1 = BitVec.ofNat 32 (max a.toNat b.toNat))
    (fun _ s hs => by rw [Blocks.get_here]; exact hs ▸ hk) fun J hJ => ?_
  refine head_wp_cmp_ugt rfl rfl <| wp_jnz_decide (b.toNat < a.toNat) dw_bv32_ult_eq
    (fun hlt => head_wp_jump rfl rfl (hJ (a, ()) (BitVec.eq_of_toNat_eq (by
      rw [Nat.max_eq_left (Nat.le_of_lt hlt), BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.isLt]))))
    (fun hge => head_wp_jump rfl rfl (hJ (b, ()) (BitVec.eq_of_toNat_eq (by
      rw [Nat.max_eq_right (Nat.le_of_not_lt hge), BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.isLt]))))
private theorem wp_storeHdrDimacsRet {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (h start : BitVec 64) (len32 : BitVec 32) (hdr : BVHdrState) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bvHdrMem h hdr ⋆ R) m)
    (hQ : ∀ hdr' : BVHdrState, hdr'.dimacs_start = start → hdr'.dimacs_len = len32 →
      ∀ m', (bvHdrMem h hdr' ⋆ R) m' → Q (true, ()) m') :
    wp Γ Q X (Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 72#64, ())⟩ fun p1 =>
      Expr.store (t := i64) (Arg.var start) (Arg.var p1.1) (
      Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 124#64, ())⟩ fun p2 =>
      Expr.store (t := i32) (Arg.var len32) (Arg.var p2.1)
        (Expr.ret (Arg.imm (t := Ty.bool) true, ())))) m :=
  head_wp_add rfl rfl <| head_wp_store rfl rfl (hdr_store_dimacs_start start hm) fun _ hm1 =>
    head_wp_add rfl rfl <| head_wp_store rfl rfl (hdr_store_dimacs_len len32 hm1) fun m2 hm2 =>
      head_wp_ret rfl (hQ _ rfl rfl m2 hm2)
private theorem wp_storeHdrDimacsTail {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (h start len64 : BitVec 64) (hdr : BVHdrState) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bvHdrMem h hdr ⋆ R) m)
    (hQ : ∀ hdr' : BVHdrState, hdr'.dimacs_start = start →
      hdr'.dimacs_len = len64.setWidth 32 →
      hdr' = { hdr with dimacs_start := start, dimacs_len := len64.setWidth 32 } →
      ∀ m', (bvHdrMem h hdr' ⋆ R) m' → Q (true, ()) m') :
    wp Γ Q X (Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 72#64, ())⟩ fun p1 =>
      Expr.store (t := i64) (Arg.var start) (Arg.var p1.1)
      (Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var len64, ())⟩ fun p2 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 124#64, ())⟩ fun p3 =>
       Expr.store (t := i32) (Arg.var p2.1) (Arg.var p3.1)
         (Expr.ret (Arg.imm (t := Ty.bool) true, ())))) m :=
  head_wp_add rfl rfl <| head_wp_store rfl rfl (hdr_store_dimacs_start start hm) fun _ hm1 =>
    head_wp_trunc rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_store rfl rfl (hdr_store_dimacs_len (len64.setWidth 32) hm1) fun m2 hm2 =>
        head_wp_ret rfl (hQ _ rfl rfl rfl m2 hm2)
private theorem wp_oomJoinP {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (φ : Prop) (hp : BitVec 64) (hdr : BVHdrState) (bodyFrame : Mem 64 → Prop) (m : Mem 64)
    (hfail : φ → ∀ hdr' : BVHdrState,
      hdr' = { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } →
      ∀ m', (bvHdrMem hp hdr' ⋆ bodyFrame) m' → Q (false, ()) m')
    {k : Tup Cont [[]] → Expr Val Cont [Ty.bool]}
    (hk : ∀ J : Cont [], (∀ m', φ ∧ (bvHdrMem hp hdr ⋆ bodyFrame) m' → J () m') →
      wp Γ Q X (k (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => oomRet hp) Blocks.nil) k) m :=
  wp_join0 (fun m' => φ ∧ (bvHdrMem hp hdr ⋆ bodyFrame) m') (fun _ m' ⟨hφ, hm'⟩ => by
    rw [Blocks.get_here]
    exact wp_oomRet hp hdr bodyFrame m' hm' fun hdr' hhdr' m'' hm'' =>
      hfail hφ hdr' hhdr' m'' hm'') hk

/-! ## 2. `root = 0` Fast Path (`wp_root0`) -/

private theorem wp_root0 {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hWriteHdr : Γ.Has "bv_write_dimacs_hdr" bvWriteDimacsHdrSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (workBase : BitVec 64) (avail : Nat) (hdr : BVHdrState)
    (g : Aig) (marks : Array Bool) (R : Mem 64 → Prop) (m : Mem 64)
    (hfit : workBase.toNat + avail < 2 ^ 64) (hav : 128 ≤ avail)
    (hwb : hdr.work_base = workBase) (hwe : hdr.work_end = workBase + BitVec.ofNat 64 avail)
    (hm : (bvHdrMem workBase hdr ⋆ region (workBase + 128#64) (avail - 128) ⋆ R) m)
    (hpost : let cnf := tseitin g marks (UInt32.ofBitVec 0#32)
      let dbs := encodeDimacs cnf
      ∀ (ret : Bool) (hdr' : BVHdrState) (m' : Mem 64),
        (ret = true →
          ValidDimacsCnf cnf ∧ hdr'.dimacs_start.toNat + dbs.length = workBase.toNat + avail ∧
            hdr'.dimacs_len.toNat = dbs.length ∧ workBase.toNat + 128 ≤ hdr'.dimacs_start.toNat ∧
            (bvHdrMem workBase hdr' ⋆
              region (workBase + 128) (hdr'.dimacs_start.toNat - (workBase.toNat + 128)) ⋆
              bytes hdr'.dimacs_start dbs ⋆ R) m' → Q (true, ()) m') ∧
        (ret = false →
          (bvHdrMem workBase hdr' ⋆ region (workBase + 128) (avail - 128) ⋆ R) m' →
          Q (false, ()) m')) :
    Func.wp Γ Src.Tseitin.bv_dimacs_write_body ⟨workBase, 0#32, ()⟩ m Q X := by
  have hwe_nat : hdr.work_end.toNat = workBase.toNat + avail := by
    rw [hwe]; exact bv64_add_ofNat_toNat hfit
  have hfl_nat : (workBase + 128#64).toNat = workBase.toNat + 128 :=
    bv64_add_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hav _) hfit)
  have hm_h := dw_sep_r hm
  dsimp only [Func.wp, Src.Tseitin.bv_dimacs_write_body]
  refine head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => ?_) (fun h => Bool.noConfusion h)
  refine head_wp_load (addr := workBase) rfl (hdr_load_work_base hm_h) <|
    head_wp_add (va := hdr.work_base) (vb := 128#64) rfl rfl ?_
  rw [hwb]
  refine wp_oomJoinP True workBase hdr (region (workBase + 128#64) (avail - 128) ⋆ R) _
    (fun _ hdr' _ m'' hm'' => (hpost false hdr' m'').2 rfl (dw_sep_l hm'')) fun J hJ => ?_
  have hnot_lt : ¬ hdr.work_end.toNat < (workBase + 128#64).toNat := by
    rw [hwe_nat, hfl_nat]; exact Nat.not_lt_of_ge (Nat.add_le_add_left hav _)
  have hdiff_nat : (hdr.work_end - (workBase + 128#64)).toNat = avail - 128 := by
    rw [dw_bv64_sub_toNat (Nat.le_of_not_lt hnot_lt), hwe_nat, hfl_nat, Nat.add_sub_add_left]
  refine head_wp_add (va := workBase) (vb := 8#64) rfl rfl <|
    head_wp_load (addr := workBase + 8#64) rfl (hdr_load_u64 1 (by decide) hm_h) <|
    head_wp_cmp_ult (va := hdr.work_end) (vb := workBase + 128#64) rfl rfl <|
    head_wp_jnz (vc := hdr.work_end.ult (workBase + 128#64)) rfl
      (fun h => False.elim (hnot_lt (of_decide_eq_true (dw_bv64_ult_eq ▸ h)))) fun _ =>
    head_wp_add (va := workBase) (vb := 8#64) rfl rfl <|
    head_wp_load (addr := workBase + 8#64) rfl (hdr_load_u64 1 (by decide) hm_h) <|
    head_wp_sub (va := hdr.work_end) (vb := workBase + 128#64) rfl rfl <|
    head_wp_cmp_ugt (va := 12#64) (vb := hdr.work_end - (workBase + 128#64)) rfl rfl <|
    head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ m ⟨trivial, hm_h⟩)) fun hnot_small => ?_
  have hrem : 12 ≤ avail - 128 := by
    have hlt := of_decide_eq_false (dw_bv64_ult_eq ▸ hnot_small)
    rw [hdiff_nat] at hlt; exact Nat.le_of_not_lt hlt
  refine head_wp_add (va := workBase) (vb := 8#64) rfl rfl <|
    head_wp_load (addr := workBase + 8#64) rfl (hdr_load_u64 1 (by decide) hm_h) <|
    head_wp_sub (va := hdr.work_end) (vb := 12#64) rfl rfl ?_
  let start0 := hdr.work_end - 12#64
  have h12_le_we : (12#64 : BitVec 64).toNat ≤ hdr.work_end.toNat := by
    rw [hwe_nat]; exact Nat.le_trans (Nat.le_trans (by decide : 12 ≤ 128) hav) (Nat.le_add_left _ _)
  have hstart0_eq : start0.toNat = workBase.toNat + avail - 12 := by
    rw [dw_bv64_sub_toNat h12_le_we, hwe_nat]; rfl
  have h128_le_s0 : workBase.toNat + 128 ≤ start0.toNat := by
    rw [hstart0_eq]; exact Nat.le_sub_of_add_le
      (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_of_le_sub hav hrem) _)
  have hgap_eq : avail - 128 = (start0.toNat - (workBase.toNat + 128)) + (10 + 2) := by
    rw [hstart0_eq, show 10 + 2 = 12 from rfl]
    have h1 := dw_add_sub_assoc_eq (a := workBase.toNat + avail) (b := workBase.toNat + 128)
      (c := 12) (Nat.add_le_add_left hav _) (by rw [Nat.add_sub_add_left]; exact hrem)
    rw [Nat.add_sub_add_left] at h1; exact h1.symm
  have hsp : region (workBase + 128#64) (avail - 128) =
      (region (workBase + 128#64) (start0.toNat - (workBase.toNat + 128)) ⋆
        (region start0 10 ⋆ region (start0 + 10#64) 2)) := by
    rw [hgap_eq, region_split (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans
      (hgap_eq ▸ Nat.sub_le avail 128) (Nat.le_add_left avail workBase.toNat)) hfit)),
      region_split (by decide : 10 + 2 ≤ 2 ^ 64)]
    have heq1 : (workBase + 128#64) +
        BitVec.ofNat 64 (start0.toNat - (workBase.toNat + 128)) = start0 := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_add_ofNat_toNat (by rw [hfl_nat, Nat.add_sub_of_le h128_le_s0]; exact start0.isLt),
        hfl_nat, Nat.add_sub_of_le h128_le_s0]
    rw [heq1]
  rw [hsp] at hm
  let hdrBytes := dimacsHeaderPrefix ++ natToBytes 0 ++ [asciiSpace] ++
    natToBytes 1 ++ [asciiNewline]
  have hhdr_len : hdrBytes.length = 10 := by simp [hdrBytes, dimacsHeaderPrefix, natToBytes_lt_10]
  have h12_le_wa : 12 ≤ workBase.toNat + avail := hwe_nat ▸ h12_le_we
  have hs0_10_lt : start0.toNat + 10 < 2 ^ 64 := by
    rw [hstart0_eq]; exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (by decide) _)
      (Nat.le_of_eq (Nat.sub_add_cancel h12_le_wa))) hfit
  have hs0_12_lt : (start0 + 10#64).toNat + 2 < 2 ^ 64 := by
    rw [bv64_add_ofNat_toNat hs0_10_lt, Nat.add_assoc, hstart0_eq, Nat.sub_add_cancel h12_le_wa]
    exact hfit
  refine head_wp_call (vs := (start0, 0#32, 1#32, ())) rfl <| hWriteHdr _ _ _ _ ?_
  dsimp only [bvWriteDimacsHdrSpec]
  refine ⟨region (start0 + 10#64) 2 ⋆ (bvHdrMem workBase hdr ⋆
      region (workBase + 128#64) (start0.toNat - (workBase.toNat + 128)) ⋆ R),
    by change start0.toNat + hdrBytes.length < 2 ^ 64; rw [hhdr_len]; exact hs0_10_lt,
    by change (region start0 hdrBytes.length ⋆ _) m; rw [hhdr_len]; exact dw_root0_split hm,
    fun m1 hm1 => ?_⟩
  change (bytes start0 hdrBytes ⋆ _) m1 at hm1
  refine head_wp_call (vs := (start0 + BitVec.ofNat 64 hdrBytes.length, ())) rfl <|
    hWriteEnd _ _ _ _ ?_
  dsimp only [bvWriteClauseEndSpec]
  refine ⟨bytes start0 hdrBytes ⋆ (bvHdrMem workBase hdr ⋆
      region (workBase + 128#64) (start0.toNat - (workBase.toNat + 128)) ⋆ R),
    by rw [hhdr_len]; exact hs0_12_lt,
    by rw [hhdr_len]; rw [← sep_assoc, sep_comm (bytes start0 hdrBytes), sep_assoc] at hm1
       exact hm1, fun m2 hm2 => ?_⟩
  rw [hhdr_len] at hm2; have henc0 := encodeDimacs_root0 g marks
  have hvalid0 : ValidDimacsCnf (tseitin g marks (UInt32.ofBitVec 0#32)) :=
    validDimacs_tseitin_of_counts marks (by rw [cnfMaxVar_root0]; decide)
      (by simp [tseitin, Std.Internal.Sat.CNF.add, Std.Internal.Sat.CNF.empty]; decide)
  have hlen12 : (encodeDimacs (tseitin g marks (UInt32.ofBitVec 0#32))).length = 12 := by
    rw [henc0]; simp [dimacsHeaderPrefix, natToBytes_lt_10]
  have hm2' : (bvHdrMem workBase hdr ⋆
      (region (workBase + 128#64) (start0.toNat - (workBase.toNat + 128)) ⋆
        bytes start0 (encodeDimacs (tseitin g marks (UInt32.ofBitVec 0#32))) ⋆ R)) m2 := by
    rw [show encodeDimacs (tseitin g marks (UInt32.ofBitVec 0#32)) =
        hdrBytes ++ [asciiZero, asciiNewline] from by
          rw [henc0]; simp [hdrBytes, List.append_assoc],
      bytes_append_split start0 hdrBytes [asciiZero, asciiNewline] 10 hhdr_len
        (by rw [List.length_append, hhdr_len]; decide)]
    exact dw_root0_fin hm2
  exact wp_storeHdrDimacsRet workBase start0 12#32 hdr _ m2 hm2' fun hdr' hs hl m3 hm3 =>
    (hpost true hdr' m3).1 rfl
      ⟨hvalid0, by rw [hs, hstart0_eq, hlen12, Nat.sub_add_cancel h12_le_wa],
        by rw [hl, hlen12]; rfl, by rw [hs]; exact h128_le_s0,
        by rw [hs]; exact dw_sep_l (dw_sep_l (sep_mono_r (fun _ x => dw_sep_r x) hm3))⟩

/-! ## 3. Pure Pass-1 / Post-Pass-1 / Pass-2 Arithmetic & Memory Helpers -/

private theorem bytes_tail_split_region {marksEnd dimacsStart : BitVec 64}
    {tailBs : List UInt8} {dbsLen : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hge : marksEnd.toNat ≤ dimacsStart.toNat)
    (hend : dimacsStart.toNat + dbsLen = marksEnd.toNat + tailBs.length)
    (hfit : tailBs.length ≤ 2 ^ 64)
    (hds_eq : marksEnd + BitVec.ofNat 64 (dimacsStart.toNat - marksEnd.toNat) = dimacsStart)
    (hm : (bytes marksEnd tailBs ⋆ F) m) :
    (region dimacsStart dbsLen ⋆
      (bytes marksEnd (tailBs.take (dimacsStart.toNat - marksEnd.toNat)) ⋆ F)) m := by
  let k := dimacsStart.toNat - marksEnd.toNat
  have hk_add : k + dbsLen = tailBs.length := Nat.add_left_cancel
    (by rw [← Nat.add_assoc, Nat.add_sub_of_le hge, hend] :
      marksEnd.toNat + (k + dbsLen) = marksEnd.toNat + tailBs.length)
  have hk_le : k ≤ tailBs.length := hk_add ▸ Nat.le_add_right k dbsLen
  have hd_len : (tailBs.drop k).length = dbsLen := by
    rw [List.length_drop, ← hk_add, Nat.add_sub_cancel_left]
  have h1 : bytes marksEnd tailBs =
      (bytes marksEnd (tailBs.take k) ⋆ bytes dimacsStart (tailBs.drop k)) := by
    have he := eq_append_At marksEnd (tailBs.take k) (tailBs.drop k)
      (by rw [List.length_take_of_le hk_le, hd_len, hk_add]; exact hfit)
    rw [List.take_append_drop, List.length_take_of_le hk_le, hds_eq] at he; exact he
  rw [h1, sep_comm (bytes marksEnd _), sep_assoc] at hm
  exact sep_mono (fun _ h => hd_len ▸ bytes_to_region h) hm

private theorem postPass1_split_mem {h dataBase aigPtr marksPtr : BitVec 64} {dataAvail : Nat}
    {hdr : BVHdrState} {aigUsed : List (BitVec 64)} {marks preBs tailBs : List UInt8}
    {dbsLen hdrLen restLen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : dataBase.toNat + dataAvail < 2 ^ 64)
    (hwe_nat : hdr.work_end.toNat = dataBase.toNat + dataAvail)
    (hm_ge' : marksPtr.toNat + marks.length ≤ dataBase.toNat + dataAvail)
    (htail_len : tailBs.length = dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length))
    (hroom : dbsLen ≤ dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length))
    (hdbs_lt64 : dbsLen < 2 ^ 64) (hdbs_split : dbsLen = hdrLen + restLen)
    (hm : (bvHdrMem h hdr ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆
      bytes marksPtr marks ⋆ bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs ⋆ R) m) :
    let dimacsStart := hdr.work_end - BitVec.ofNat 64 dbsLen
    marksPtr.toNat + marks.length ≤ dimacsStart.toNat ∧
    dimacsStart.toNat + dbsLen = dataBase.toNat + dataAvail ∧ dimacsStart.toNat + hdrLen < 2 ^ 64 ∧
    (region dimacsStart hdrLen ⋆ (region (dimacsStart + BitVec.ofNat 64 hdrLen) restLen ⋆
        (bytes (marksPtr + BitVec.ofNat 64 marks.length)
          (tailBs.take (dimacsStart.toNat - (marksPtr.toNat + marks.length))) ⋆
        bvHdrMem h hdr ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆
        bytes marksPtr marks ⋆ R))) m := by
  dsimp only
  have hdbs_le_tot : dbsLen ≤ dataBase.toNat + dataAvail := Nat.le_trans hroom (Nat.sub_le _ _)
  have hdbs64_n : (BitVec.ofNat 64 dbsLen).toNat = dbsLen := Nat.mod_eq_of_lt hdbs_lt64
  have hds_nat : (hdr.work_end - BitVec.ofNat 64 dbsLen).toNat =
      dataBase.toNat + dataAvail - dbsLen := by
    rw [dw_bv64_sub_toNat (by rw [hwe_nat, hdbs64_n]; exact hdbs_le_tot), hwe_nat, hdbs64_n]
  have hme_nat : (marksPtr + BitVec.ofNat 64 marks.length).toNat =
      marksPtr.toNat + marks.length := bv64_add_ofNat_toNat (Nat.lt_of_le_of_lt hm_ge' hfit)
  have hme_le_ds : marksPtr.toNat + marks.length ≤
      (hdr.work_end - BitVec.ofNat 64 dbsLen).toNat := by
    rw [hds_nat]; have := Nat.add_le_add_left hroom (marksPtr.toNat + marks.length)
    rw [Nat.add_sub_of_le hm_ge'] at this; exact Nat.le_sub_of_add_le this
  have hds_end : (hdr.work_end - BitVec.ofNat 64 dbsLen).toNat + dbsLen =
      dataBase.toNat + dataAvail := by rw [hds_nat, Nat.sub_add_cancel hdbs_le_tot]
  have hds_eq_me : (marksPtr + BitVec.ofNat 64 marks.length) + BitVec.ofNat 64
      ((hdr.work_end - BitVec.ofNat 64 dbsLen).toNat -
        (marksPtr + BitVec.ofNat 64 marks.length).toNat) =
      hdr.work_end - BitVec.ofNat 64 dbsLen := by
    apply BitVec.eq_of_toNat_eq; have hlt := (hdr.work_end - BitVec.ofNat 64 dbsLen).isLt
    rw [bv64_add_ofNat_toNat (by rw [hme_nat, Nat.add_sub_of_le hme_le_ds]; exact hlt),
      hme_nat, Nat.add_sub_of_le hme_le_ds]
  have hm_ts := bytes_tail_split_region (marksEnd := marksPtr + BitVec.ofNat 64 marks.length)
    (dimacsStart := hdr.work_end - BitVec.ofNat 64 dbsLen) (dbsLen := dbsLen)
    (F := bvHdrMem h hdr ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆ R)
    (by rw [hme_nat]; exact hme_le_ds)
    (by rw [hme_nat, hds_end, htail_len, Nat.add_sub_of_le hm_ge'])
    (Nat.le_of_lt (by rw [htail_len]; exact dw_sub_lt_of_lt hfit)) hds_eq_me (dw_tail_front6 hm)
  rw [hme_nat, hdbs_split, region_split (Nat.le_of_lt (hdbs_split ▸ hdbs_lt64)), ← hdbs_split,
    sep_assoc] at hm_ts
  exact ⟨hme_le_ds, hds_end, Nat.lt_of_le_of_lt
    (Nat.add_le_add_left (hdbs_split ▸ Nat.le_add_right hdrLen restLen) _) (hds_end ▸ hfit),
    sep_mono_r (fun _ => sep_mono_r (fun _ x => dw_hdr_back6 x)) hm_ts⟩

private theorem bv32_idx_succ (A k : Nat) :
    BitVec.ofNat 32 (A + 1 + k) + 1#32 = BitVec.ofNat 32 (A + 1 + (k + 1)) := by
  rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add, Nat.add_assoc]
private theorem pass1_inv_zero (g : Aig) (msB : Array Bool) (root : BitVec 32) {m : Mem 64}
    (hrt : (root >>> 1).toNat + 1 < 2 ^ 28) :
    0 ≤ g.nodes.size ∧ m = m ∧ pass1Mv g msB root 0 < 2 ^ 28 ∧ pass1Nc g msB 0 < 2 ^ 28 ∧
      ∀ j ≤ 0, pass1Nc g msB j < 2 ^ 28 := by
  have ⟨hmv0, hnc0, _, _⟩ := pass1_zero g msB root
  refine ⟨Nat.zero_le _, rfl, by rw [hmv0]; exact hrt, by rw [hnc0]; decide, fun j hj => ?_⟩
  have hj0 := Nat.eq_zero_of_le_zero hj; subst hj0; change pass1Nc g msB 0 < 2 ^ 28
  rw [hnc0]; decide
private theorem gate_step_bounds {g : Aig} {aigUsed : List (BitVec 64)} {marks : List UInt8}
    {aigLen : BitVec 32} {k : Nat} (hk : k < g.nodes.size)
    (hlen : aigLen.toNat = g.A + 1 + g.nodes.size) (hbd_lt : aigLen.toNat < 2 ^ 28)
    (haig_l : aigUsed.length = aigLen.toNat) (hms_l : marks.length = aigLen.toNat) :
    g.A + 1 + k < 2 ^ 28 ∧ g.A + 1 + k < marks.length ∧ marks.length ≤ 2 ^ 64 ∧
      g.A + 1 + k < aigUsed.length := by
  have hlt_aig : g.A + 1 + k < aigLen.toNat := hlen ▸ Nat.add_lt_add_left hk _
  exact ⟨Nat.lt_trans hlt_aig hbd_lt, hms_l ▸ hlt_aig,
    Nat.le_of_lt (hms_l ▸ dw_lt_64_of_28 hbd_lt), haig_l ▸ hlt_aig⟩
private theorem pass2_step_eqs {hdrLen kLen stepLen totLen dbsLen : Nat} {dimacsStart : BitVec 64}
    (hstep : kLen + stepLen ≤ totLen) (hdbs : dbsLen = hdrLen + totLen)
    (hds_lt : dimacsStart.toNat + dbsLen < 2 ^ 64) :
    totLen - kLen = stepLen + (totLen - (kLen + stepLen)) ∧ (hdrLen + kLen) + stepLen ≤ 2 ^ 64 ∧
    (dimacsStart + BitVec.ofNat 64 (hdrLen + kLen)).toNat +
      (stepLen + (totLen - (kLen + stepLen))) < 2 ^ 64 := by
  have hk_le : kLen ≤ totLen := Nat.le_trans (Nat.le_add_right kLen stepLen) hstep
  have h1 : totLen - kLen = stepLen + (totLen - (kLen + stepLen)) := by
    rw [← Nat.sub_sub, Nat.add_sub_of_le (Nat.le_sub_of_add_le' hstep)]
  have h2 : (hdrLen + kLen) + stepLen ≤ dbsLen := by
    rw [hdbs, Nat.add_assoc]; exact Nat.add_le_add_left hstep hdrLen
  have hcur := bv64_add_ofNat_toNat (a := dimacsStart) (n := hdrLen + kLen)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ stepLen) h2) _)
      hds_lt)
  have h3 : (dimacsStart + BitVec.ofNat 64 (hdrLen + kLen)).toNat + (totLen - kLen) < 2 ^ 64 := by
    rw [hcur, Nat.add_assoc, Nat.add_assoc, Nat.add_sub_of_le hk_le, ← hdbs]; exact hds_lt
  exact ⟨h1, Nat.le_of_lt (Nat.lt_of_le_of_lt h2 (dw_lt_of_add_lt_l hds_lt)), h1 ▸ h3⟩
private theorem pass2_chunk_eqs {g : Aig} {msB : Array Bool} {root : BitVec 32}
    {hdrBytes tailBytes cb : List UInt8} {dimacsStart : BitVec 64} {dbsLen k2 : Nat}
    (hk2 : k2 < g.nodes.size) (hbytes : pass1Bytes g msB (k2 + 1) = pass1Bytes g msB k2 ++ cb)
    (hdbs_split : dbsLen = hdrBytes.length + (pass1Bytes g msB g.nodes.size ++ tailBytes).length)
    (hds_lt : dimacsStart.toNat + dbsLen < 2 ^ 64) :
    let restLen := (pass1Bytes g msB g.nodes.size ++ tailBytes).length
    restLen - (pass1Bytes g msB k2).length =
      cb.length + (restLen - (pass1Bytes g msB (k2 + 1)).length) ∧
    (hdrBytes ++ pass1Bytes g msB k2).length + cb.length ≤ 2 ^ 64 ∧
    (dimacsStart + BitVec.ofNat 64 (hdrBytes ++ pass1Bytes g msB k2).length).toNat +
      (cb.length + (restLen - (pass1Bytes g msB (k2 + 1)).length)) < 2 ^ 64 ∧
    (hdrBytes ++ pass1Bytes g msB k2) ++ cb = hdrBytes ++ pass1Bytes g msB (k2 + 1) := by
  intro restLen
  have hk1_le := pass1Bytes_len_mono msB (root := root) (Nat.succ_le_of_lt hk2) (Nat.le_refl _)
  have hlen_step : (pass1Bytes g msB (k2 + 1)).length = (pass1Bytes g msB k2).length + cb.length :=
    by rw [hbytes, List.length_append]
  have hle_tot : (pass1Bytes g msB k2).length + cb.length ≤ restLen := by
    rw [← hlen_step]; exact Nat.le_trans hk1_le
      (by dsimp only [restLen]; rw [List.length_append]; exact Nat.le_add_right _ _)
  have ⟨ha, hb, hc⟩ := pass2_step_eqs hle_tot hdbs_split hds_lt; rw [← hlen_step] at ha hc
  exact ⟨ha, by rw [List.length_append]; exact hb, by rw [List.length_append]; exact hc,
    by rw [List.append_assoc, ← hbytes]⟩
private theorem pass2_root_eqs (g : Aig) (msB : Array Bool) (root : BitVec 32)
    (hdrBytes tailBytes dbs : List UInt8) (dimacsStart : BitVec 64)
    (hdbs_eq : dbs = hdrBytes ++ pass1Bytes g msB g.nodes.size ++ tailBytes)
    (htb_def : tailBytes =
      encodeDimacsClause (CNF.Clause.ofLiterals [litToDimacs { toBitVec := root }]))
    (hds_lt : dimacsStart.toNat + dbs.length < 2 ^ 64) :
    let restLen := (pass1Bytes g msB g.nodes.size ++ tailBytes).length
    let rcb := encodeDimacsLit (litToDimacs { toBitVec := root }) ++ [asciiZero, asciiNewline]
    let rcbLen := (encodeDimacsLit (litToDimacs { toBitVec := root })).length + 2
    restLen - (pass1Bytes g msB g.nodes.size).length = rcbLen + 0 ∧
    (hdrBytes ++ pass1Bytes g msB g.nodes.size).length + rcbLen ≤ 2 ^ 64 ∧
    (dimacsStart + BitVec.ofNat 64 (hdrBytes ++ pass1Bytes g msB g.nodes.size).length).toNat +
      (rcbLen + 0) < 2 ^ 64 ∧ (hdrBytes ++ pass1Bytes g msB g.nodes.size) ++ rcb = dbs := by
  dsimp only; subst htb_def
  have htb_eq : encodeDimacsClause (CNF.Clause.ofLiterals [litToDimacs { toBitVec := root }]) =
      encodeDimacsLit (litToDimacs { toBitVec := root }) ++ [asciiZero, asciiNewline] := by
    simp [encodeDimacsClause_ofLiterals]
  have htb_len : (encodeDimacsClause (CNF.Clause.ofLiterals
      [litToDimacs { toBitVec := root }])).length =
      (encodeDimacsLit (litToDimacs { toBitVec := root })).length + 2 := by
    rw [htb_eq, List.length_append]; rfl
  have hdbs_split : dbs.length = hdrBytes.length + (pass1Bytes g msB g.nodes.size ++
      encodeDimacsClause (CNF.Clause.ofLiterals [litToDimacs { toBitVec := root }])).length := by
    rw [hdbs_eq, List.append_assoc, List.length_append]
  have hle : (pass1Bytes g msB g.nodes.size).length +
      ((encodeDimacsLit (litToDimacs { toBitVec := root })).length + 2) ≤
      (pass1Bytes g msB g.nodes.size ++
        encodeDimacsClause (CNF.Clause.ofLiterals [litToDimacs { toBitVec := root }])).length := by
    rw [List.length_append, htb_len]; exact Nat.le_refl _
  have ⟨ha, hb, hc⟩ := pass2_step_eqs hle hdbs_split hds_lt
  have hsub0 : (pass1Bytes g msB g.nodes.size ++ encodeDimacsClause (CNF.Clause.ofLiterals
      [litToDimacs { toBitVec := root }])).length - ((pass1Bytes g msB g.nodes.size).length +
      ((encodeDimacsLit (litToDimacs { toBitVec := root })).length + 2)) = 0 := by
    rw [List.length_append, htb_len, Nat.sub_self]
  rw [hsub0] at ha hc
  exact ⟨ha, by rw [List.length_append]; exact hb, by rw [List.length_append]; exact hc,
    by rw [hdbs_eq, htb_eq]⟩

/-- Exact pure feasibility condition deciding whether `bv_dimacs_write(h, root)` (`root ≠ 0#32`)
returns `true` without exhausting clause count or buffer capacity. -/
@[expose] public def bvDimacsFits (g : Aig) (marks : List UInt8) (root : BitVec 32)
    (tailLen : Nat) : Prop :=
  (∀ k ≤ g.nodes.size, pass1Nc g (marksToBool marks) k < 2 ^ 28) ∧
  (encodeDimacs (Ref.Tseitin.tseitin g (marksToBool marks) (UInt32.ofBitVec root))).length ≤
    min 4294967295 tailLen

private theorem bv8_zext32_ne_zero {b : UInt8}
    (h : (BitVec.ofNat 8 b.toNat).setWidth 32 ≠ 0#32) : b.toNat ≠ 0 :=
  fun h0 => h (by rw [h0]; rfl)
private theorem bv8_zext32_eq_zero {b : UInt8}
    (h : (BitVec.ofNat 8 b.toNat).setWidth 32 = 0#32) : b.toNat = 0 := by
  have h1 := congrArg BitVec.toNat h
  have hb32 : b.toNat < 2 ^ 32 := Nat.lt_trans b.toNat_lt (by decide : 2 ^ 8 < 2 ^ 32)
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.toNat_lt,
    Nat.mod_eq_of_lt hb32] at h1; exact h1
private theorem pass1_nc_oom_not_fits {g : Aig} {marks : List UInt8} {root : BitVec 32}
    {tailLen k d : Nat} (hk : k < g.nodes.size) (hd : d ≤ 2 ^ 28)
    (hnc1 : pass1Nc g (marksToBool marks) (k + 1) = pass1Nc g (marksToBool marks) k + d)
    (hc : 2 ^ 28 - d ≤ pass1Nc g (marksToBool marks) k) : ¬ bvDimacsFits g marks root tailLen := by
  rintro ⟨hnc_all, _⟩
  have hk1 := hnc_all (k + 1) hk; rw [hnc1] at hk1
  have hge := Nat.add_le_add_right hc d; rw [Nat.sub_add_cancel hd] at hge
  exact Nat.not_lt_of_ge hge hk1
private theorem pass1_nc_ok_of_not_le {n d : Nat} (hd : d ≤ 2 ^ 28)
    (hc : ¬ 2 ^ 28 - d ≤ n) : n + d < 2 ^ 28 := by
  have h1 := Nat.add_lt_add_right (Nat.lt_of_not_ge hc) d; rwa [Nat.sub_add_cancel hd] at h1
private theorem pass1_nc_step_bv {a b d : Nat} (h : b = a + d) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 d = BitVec.ofNat 32 b := by rw [← BitVec.ofNat_add, h]
private theorem num_atoms_add1_eq {num_atoms : BitVec 32} {A : Nat}
    (hnum : num_atoms.toNat = A) (hbd : A < 2 ^ 28) :
    num_atoms + 1 = BitVec.ofNat 32 (A + 1 + 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hnum, show (1 : BitVec 32).toNat = 1 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ hbd) (by decide))]
private theorem dw_aig_addr {aigPtr : BitVec 64} {idx : Nat} (hidx : idx < 2 ^ 28) :
    aigPtr + (BitVec.ofNat 32 idx).setWidth 64 * 8#64 = aigPtr + BitVec.ofNat 64 (8 * idx) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, dw_zext64_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (dw_lt_32_of_28 hidx), show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mul_comm, BitVec.toNat_ofNat]
private theorem dw_marks_addr {marksPtr : BitVec 64} {idx : Nat} (hidx : idx < 2 ^ 28) :
    marksPtr + (BitVec.ofNat 32 idx).setWidth 64 = marksPtr + BitVec.ofNat 64 idx := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [dw_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (dw_lt_32_of_28 hidx),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (dw_lt_64_of_28 hidx)]
private theorem dw_sext_32_64 (k : Nat) (hk : k < 64) :
    ((BitVec.ofNat 32 k).signExtend 64).toNat % 64 = k := by
  have hk31 : k < 2 ^ 31 := Nat.lt_trans hk (by decide)
  have hk32 : k < 2 ^ 32 := Nat.lt_trans hk31 (by decide)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32,
        decide_eq_false (Nat.not_le_of_gt hk31)]),
    dw_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt hk]
private def p2WritePred (dimacsStart : BitVec 64) (curBs : List UInt8) (remLen : Nat) :
    Mem 64 → Prop :=
  bytes dimacsStart curBs ⋆ region (dimacsStart + BitVec.ofNat 64 curBs.length) remLen
private theorem wp_step_mark_chk {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {marksPtr : BitVec 64} {g : Aig} {marks : List UInt8} {m : Mem 64} {k : Nat}
    (hidx28 : g.A + 1 + k < 2 ^ 28) (hidx_m : g.A + 1 + k < marks.length)
    (hld_mk : loadVal m i8 (marksPtr + BitVec.ofNat 64 (g.A + 1 + k)) =
      some (BitVec.ofNat 8 (marks[g.A + 1 + k]'hidx_m).toNat))
    {kHit kSkip : Expr Val Cont rs}
    (hTrue : (marksToBool marks).getD (g.A + 1 + k) false = true → wp Γ Q X kHit m)
    (hFalse : (marksToBool marks).getD (g.A + 1 + k) false = false → wp Γ Q X kSkip m) :
    let idx := BitVec.ofNat 32 (g.A + 1 + k)
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun g64 =>
      .let_ ⟨.add i64, (.var marksPtr, .var g64.1, ())⟩ fun mp => .load i8 (.var mp.1) fun b =>
      .let_ ⟨.trunc 32 8, (.imm 0#32, ())⟩ fun z8 => .let_ ⟨.zext 8 32, (.var b, ())⟩ fun b32 =>
      .let_ ⟨.zext 8 32, (.var z8.1, ())⟩ fun z32 =>
      .let_ ⟨.cmp .ne i32 .bool rfl, (.var b32.1, .var z32.1, ())⟩ fun cm =>
      .jnz (.var cm.1) kHit kSkip) m := by
  dsimp only
  have hld_mk' : loadVal m i8 (marksPtr + (BitVec.ofNat 32 (g.A + 1 + k)).setWidth 64) =
      some (BitVec.ofNat 8 (marks[g.A + 1 + k]'hidx_m).toNat) := by
    rw [dw_marks_addr hidx28]; exact hld_mk
  refine head_wp_zext (w := 64) (va := BitVec.ofNat 32 (g.A + 1 + k)) rfl (by decide) <|
    head_wp_add (va := marksPtr) (vb := (BitVec.ofNat 32 (g.A + 1 + k)).setWidth 64) rfl rfl <|
    head_wp_load (addr := marksPtr + (BitVec.ofNat 32 (g.A + 1 + k)).setWidth 64) rfl hld_mk' <|
    head_wp_trunc (w := 8) (va := 0#32) rfl (by decide) <|
    head_wp_zext (w := 32) (va := BitVec.ofNat 8 (marks[g.A + 1 + k]'hidx_m).toNat)
      rfl (by decide) <|
    head_wp_zext (w := 32) (va := (0#32).setWidth 8) rfl (by decide) <|
    head_wp_cmp_ne (va := (BitVec.ofNat 8 (marks[g.A + 1 + k]'hidx_m).toNat).setWidth 32)
      (vb := 0#32) rfl rfl <|
    head_wp_jnz (vc := ((BitVec.ofNat 8 (marks[g.A + 1 + k]'hidx_m).toNat).setWidth 32 != 0#32))
      rfl (fun hne_b => hTrue (marksToBool_true_of_ne marks hidx_m
        (bv8_zext32_ne_zero (bne_iff_ne.mp hne_b))))
      fun heq_b => hFalse (marksToBool_false_of_eq marks hidx_m
        (bv8_zext32_eq_zero (by simpa using heq_b)))
private theorem wp_pass1_oom_chk {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {h : BitVec 64} {hdr : BVHdrState} {g : Aig} {marks : List UInt8} {root : BitVec 32}
    {tailLen k d : Nat} {oomFrame : Mem 64 → Prop} {m : Mem 64}
    (hk : k < g.nodes.size) (hd : d ≤ 2 ^ 28)
    (hmv_lt1 : pass1Mv g (marksToBool marks) root (k + 1) < 2 ^ 28)
    (hnc_lt : pass1Nc g (marksToBool marks) k < 2 ^ 28)
    (hnc1 : pass1Nc g (marksToBool marks) (k + 1) = pass1Nc g (marksToBool marks) k + d)
    (hm_h : (bvHdrMem h hdr ⋆ oomFrame) m)
    (hoom_fail : ¬ bvDimacsFits g marks root tailLen → ∀ hdr' : BVHdrState,
      hdr' = { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } →
      ∀ m'', (bvHdrMem h hdr' ⋆ oomFrame) m'' → Q (false, ()) m'')
    {kOk : Expr Val Cont [Ty.bool]}
    (hOk : pass1Nc g (marksToBool marks) (k + 1) < 2 ^ 28 → wp Γ Q X kOk m) :
    let mv := BitVec.ofNat 32 (pass1Mv g (marksToBool marks) root (k + 1))
    let nc := BitVec.ofNat 32 (pass1Nc g (marksToBool marks) k)
    wp Γ Q X (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => oomRet h) Blocks.nil) fun Jo =>
      .let_ ⟨.zext 32 64, (.var mv, ())⟩ fun mv64 =>
      .let_ ⟨.cmp .uge i64 .bool rfl, (.var mv64.1, .imm 268435456#64, ())⟩ fun c1 =>
      .jnz (.var c1.1) (.jump Jo.1 ()) (.let_ ⟨.zext 32 64, (.var nc, ())⟩ fun nc64 =>
        .let_ ⟨.sub i64, (.imm 268435456#64, .imm (BitVec.ofNat 64 d), ())⟩ fun lim =>
        .let_ ⟨.cmp .uge i64 .bool rfl, (.var nc64.1, .var lim.1, ())⟩ fun c2 =>
        .jnz (.var c2.1) (.jump Jo.1 ()) kOk)) m := by
  dsimp only
  refine wp_oomJoinP (¬ bvDimacsFits g marks root tailLen) h hdr oomFrame _ hoom_fail
    fun Joom hJoom => ?_
  have hmv1_64 : (BitVec.setWidth 64 (BitVec.ofNat 32
      (pass1Mv g (marksToBool marks) root (k + 1)))).toNat < (268435456#64 : BitVec 64).toNat := by
    rw [dw_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (dw_lt_32_of_28 hmv_lt1)]
    exact hmv_lt1
  have hnc_64 : (BitVec.setWidth 64 (BitVec.ofNat 32 (pass1Nc g (marksToBool marks) k))).toNat =
      pass1Nc g (marksToBool marks) k := by
    rw [dw_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (dw_lt_32_of_28 hnc_lt)]
  have hlim_nat : (268435456#64 - BitVec.ofNat 64 d).toNat = 2 ^ 28 - d := by
    have hd64 : d < 2 ^ 64 := Nat.lt_of_le_of_lt hd (by decide)
    rw [dw_bv64_sub_toNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]; exact hd),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
  refine head_wp_zext (w := 64)
      (va := BitVec.ofNat 32 (pass1Mv g (marksToBool marks) root (k + 1))) rfl (by decide) <|
    head_wp_cmp_uge (va := BitVec.setWidth 64 (BitVec.ofNat 32
      (pass1Mv g (marksToBool marks) root (k + 1)))) (vb := 268435456#64) rfl rfl <|
    head_wp_jnz (vc := (268435456#64).ule (BitVec.setWidth 64
      (BitVec.ofNat 32 (pass1Mv g (marksToBool marks) root (k + 1))))) rfl
      (fun ht => absurd (of_decide_eq_true (dw_bv64_ule_eq ▸ ht)) (Nat.not_le_of_gt hmv1_64))
      fun _ =>
    head_wp_zext (w := 64) (va := BitVec.ofNat 32 (pass1Nc g (marksToBool marks) k))
      rfl (by decide) <|
    head_wp_sub (va := 268435456#64) (vb := BitVec.ofNat 64 d) rfl rfl <|
    head_wp_cmp_uge (va := BitVec.setWidth 64 (BitVec.ofNat 32 (pass1Nc g (marksToBool marks) k)))
      (vb := 268435456#64 - BitVec.ofNat 64 d) rfl rfl <|
    head_wp_jnz rfl (fun hoom_b => head_wp_jump rfl rfl
      (hJoom m ⟨pass1_nc_oom_not_fits hk hd hnc1
        (by have h1 := of_decide_eq_true (dw_bv64_ule_eq ▸ hoom_b)
            rwa [hlim_nat, hnc_64] at h1), hm_h⟩))
      fun hok_b => hOk (by
        rw [hnc1]; exact pass1_nc_ok_of_not_le hd fun hle =>
          (of_decide_eq_false (dw_bv64_ule_eq ▸ hok_b)) (by rwa [hlim_nat, hnc_64]))
private theorem dw_join_fwd {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {J : Cont ts} {b : Tup Val ts → Expr Val Cont rs}
    (hb : ∀ xs m', J xs m' → wp Γ Q X (b xs) m') {k : Tup Cont [ts] → Expr Val Cont rs}
    (hk : ∀ J' : Cont ts, (∀ xs m', J xs m' → J' xs m') → wp Γ Q X (k (J', ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => Blocks.cons b Blocks.nil) k) m :=
  wp_join_state (ts := ts) (α := Tup Val ts) id (fun xs m' => J xs m')
    (fun _ xs m' h => by rw [Blocks.get_here]; exact hb xs m' h) hk

/-! ## 4. Main `bv_dimacs_write_bytes_at_wp` Proof (Direct `FC.Head`) -/

/-- Exact-bytes header-move-polymorphic `Func.wp` contract for `bv_dimacs_write(h, root)`
(`root ≠ 0#32`): preserves the concrete bytes `[dataBase, aigPtr)`, `aigUsed`, `marks`, and the
unused tail prefix `[marksPtr + marks.length, dimacs_start)`. -/
public theorem bv_dimacs_write_bytes_at_wp (Γ : Env)
    (hDecLen : Γ.Has "bv_dec_len" bvDecLenSpec)
    (hLitBytes : Γ.Has "bv_lit_bytes" bvLitBytesSpec)
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteHdr : Γ.Has "bv_write_dimacs_hdr" bvWriteDimacsHdrSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (h dataBase aigPtr marksPtr : BitVec 64) (dataAvail : Nat)
    (hdr : BVHdrState) (g : Aig) (aigUsed : List (BitVec 64))
    (marks preBs tailBs : List UInt8) (root : BitVec 32)
    (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [Ty.bool]) (X : XPost)
    (hrt0 : root ≠ 0#32)
    (hfit : dataBase.toNat + dataAvail < 2 ^ 64)
    (hwe : hdr.work_end = dataBase + BitVec.ofNat 64 dataAvail)
    (hap : hdr.aig_ptr = aigPtr) (hmp : hdr.marks_ptr = marksPtr)
    (haig_ge : dataBase.toNat ≤ aigPtr.toNat)
    (hmptr : marksPtr = aigPtr + BitVec.ofNat 64 (8 * aigUsed.length))
    (haig_end : aigPtr.toNat + 8 * aigUsed.length + marks.length ≤ dataBase.toNat + dataAvail)
    (hwf : g.Wf) (hnum : hdr.num_atoms.toNat = g.A)
    (hlen : hdr.aig_len.toNat = g.A + 1 + g.nodes.size)
    (hbd : hdr.aig_len.toNat < bvDimacsBound)
    (haig_w : AigWordsMatch g aigUsed) (haig_l : aigUsed.length = hdr.aig_len.toNat)
    (hms_l : marks.length = hdr.aig_len.toNat)
    (hroot_lt : (root >>> 1).toNat < hdr.aig_len.toNat)
    (hmptr_ne : marksPtr ≠ 0#64)
    (_hpre_len : preBs.length = aigPtr.toNat - dataBase.toNat)
    (htail_len : tailBs.length = dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length))
    (hm : (bvHdrMem h hdr ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆
      bytes marksPtr marks ⋆ bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs ⋆ R) m)
    (hpost :
      let cnf := Ref.Tseitin.tseitin g (marksToBool marks) (UInt32.ofBitVec root)
      let dbs := encodeDimacs cnf
      ∀ (ret : Bool) (hdr' : BVHdrState) (m' : Mem 64),
        (ret = true →
          bvDimacsFits g marks root tailBs.length →
          ValidDimacsCnf cnf ∧
          hdr'.dimacs_start.toNat + dbs.length = dataBase.toNat + dataAvail ∧
          hdr'.dimacs_len.toNat = dbs.length ∧
          marksPtr.toNat + marks.length ≤ hdr'.dimacs_start.toNat ∧
          dataBase.toNat ≤ hdr'.dimacs_start.toNat ∧
          hdr' = { hdr with dimacs_start := hdr'.dimacs_start, dimacs_len := hdr'.dimacs_len } ∧
          (bvHdrMem h hdr' ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆
            bytes marksPtr marks ⋆
            bytes (marksPtr + BitVec.ofNat 64 marks.length)
              (tailBs.take (hdr'.dimacs_start.toNat - (marksPtr.toNat + marks.length))) ⋆
            bytes hdr'.dimacs_start dbs ⋆ R) m' →
          Q (true, ()) m') ∧
        (ret = false →
          ¬ bvDimacsFits g marks root tailBs.length →
          hdr' = { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } →
          (bvHdrMem h hdr' ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆
            bytes marksPtr marks ⋆
            bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs ⋆ R) m' →
          Q (false, ()) m')) :
    Func.wp Γ Src.Tseitin.bv_dimacs_write_body ⟨h, root, ()⟩ m Q X := by
  have haig_end' : aigPtr.toNat + 8 * aigUsed.length ≤ dataBase.toNat + dataAvail :=
    Nat.le_trans (Nat.le_add_right _ _) haig_end
  have hmptr_nat : marksPtr.toNat = aigPtr.toNat + 8 * aigUsed.length := by
    rw [hmptr]; exact bv64_add_ofNat_toNat (Nat.lt_of_le_of_lt haig_end' hfit)
  have hm_ge' : marksPtr.toNat + marks.length ≤ dataBase.toNat + dataAvail := by
    rw [hmptr_nat]; exact haig_end
  have hbd_lt : hdr.aig_len.toNat < 2 ^ 28 :=
    Nat.lt_of_lt_of_le hbd (by decide : Src.bvDimacsBound ≤ 2 ^ 28)
  have hnum_lt : g.A < 2 ^ 28 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_right g.A 1) (Nat.le_add_right _ _)) (hlen ▸ hbd_lt)
  have hrt_add1 : (root >>> 1).toNat + 1 < 2 ^ 28 := Nat.lt_of_le_of_lt hroot_lt hbd_lt
  have hmv0_lt_b : (BitVec.setWidth 64 (root >>> (1 : Nat) + 1#32)).toNat <
      (268435456#64 : BitVec 64).toNat := by
    rw [dw_zext64_toNat, show (1#32 : BitVec 32) = 1 from rfl, bv32_lsr1_add1_toNat]; exact hrt_add1
  have hwe_nat : hdr.work_end.toNat = dataBase.toNat + dataAvail := by
    rw [hwe]; exact bv64_add_ofNat_toNat hfit
  let msB := marksToBool marks
  let oomFrame : Mem 64 → Prop := bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆
    bytes marksPtr marks ⋆ bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs ⋆ R
  have hm_h : (bvHdrMem h hdr ⋆ oomFrame) m := dw_hdr_front6 hm
  have hoom_fail : ¬ bvDimacsFits g marks root tailBs.length → ∀ hdr' : BVHdrState,
      hdr' = { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } →
      ∀ m'', (bvHdrMem h hdr' ⋆ oomFrame) m'' → Q (false, ()) m'' :=
    fun hnf hdr' hhdr' m'' hm'' => (hpost false hdr' m'').2 rfl hnf hhdr' (dw_hdr_back6 hm'')
  have hm_aig := dw_aig_front6 hm
  dsimp only [Func.wp, Src.Tseitin.bv_dimacs_write_body]
  refine head_wp_cmp_eq (va := root) (vb := 0#32) rfl rfl <|
    head_wp_jnz (vc := root == 0#32) rfl (fun ht => absurd (beq_iff_eq.mp ht) hrt0) fun _ =>
    head_wp_add (va := h) (vb := 100#64) rfl rfl <|
    head_wp_load rfl (hdr_load_u32 5 (by decide) hm_h) <|
    head_wp_add (va := h) (vb := 96#64) rfl rfl <|
    head_wp_load rfl (hdr_load_u32 4 (by decide) hm_h) ?_
  refine wp_oomJoinP (¬ bvDimacsFits g marks root tailBs.length) h hdr oomFrame _ hoom_fail
    fun _ _ => ?_
  have hnot_le_len : ¬ hdr.aig_len.toNat ≤ hdr.num_atoms.toNat := by
    rw [hlen, hnum]
    exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self g.A) (Nat.le_add_right _ _))
  refine head_wp_cmp_ule (va := hdr.aig_len) (vb := hdr.num_atoms) rfl rfl <|
    head_wp_jnz (vc := hdr.aig_len.ule hdr.num_atoms) rfl
      (fun ht => absurd (of_decide_eq_true (dw_bv32_ule_eq ▸ ht)) hnot_le_len) fun _ =>
    head_wp_add (va := h) (vb := 64#64) rfl rfl <|
    head_wp_load rfl (hdr_load_u64 8 (by decide) hm_h) <|
    head_wp_cmp_eq (va := hdr.marks_ptr) (vb := 0#64) rfl rfl <|
    head_wp_jnz (vc := hdr.marks_ptr == 0#64) rfl
      (fun ht => absurd (beq_iff_eq.mp ht) (hmp ▸ hmptr_ne)) fun _ =>
    head_wp_add (va := h) (vb := 64#64) rfl rfl <|
    head_wp_load rfl (hdr_load_u64 8 (by decide) hm_h) <|
    head_wp_add (va := h) (vb := 24#64) rfl rfl <|
    head_wp_load rfl (hdr_load_u64 3 (by decide) hm_h) ?_
  dsimp only [BVHdrState.u64s, BVHdrState.u32s, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [hmp, hap]
  refine head_wp_lshr_imm (va := root) (c := 1) rfl rfl <|
    head_wp_add (va := root >>> (1 : Nat)) (vb := 1#32) rfl rfl <|
    head_wp_zext (w := 64) (va := root >>> (1 : Nat) + 1#32) rfl (by decide) <|
    head_wp_cmp_uge (va := BitVec.setWidth 64 (root >>> (1 : Nat) + 1#32)) (vb := 268435456#64)
      rfl rfl <|
    head_wp_jnz (vc := (268435456#64).ule (BitVec.setWidth 64 (root >>> (1 : Nat) + 1#32))) rfl
      (fun ht => absurd (of_decide_eq_true (dw_bv64_ule_eq ▸ ht)) (Nat.not_le_of_gt hmv0_lt_b))
      fun _ => ?_
  refine head_wp_call (vs := (root, ())) rfl <| hLitBytes _ _ _ _ ?_; dsimp only [bvLitBytesSpec]
  refine head_wp_add rfl rfl <| head_wp_add (va := hdr.num_atoms) (vb := 1#32) rfl rfl ?_
  refine wp_while_state (ts := [i32, i32, i64, i32]) (α := Nat)
    (fun k => (BitVec.ofNat 32 (pass1Mv g msB root k), BitVec.ofNat 32 (pass1Nc g msB k),
      BitVec.ofNat 64 (pass1BodyBytes g msB root k), BitVec.ofNat 32 (g.A + 1 + k), ()))
    (fun k => g.nodes.size - k)
    (fun k m' => k ≤ g.nodes.size ∧ m = m' ∧ pass1Mv g msB root k < 2 ^ 28 ∧
      pass1Nc g msB k < 2 ^ 28 ∧ ∀ j ≤ k, pass1Nc g msB j < 2 ^ 28)
    (fun J hJ => by
      have ⟨hmv_eq, hnc_eq, hbb_eq, hidx_eq⟩ :=
        pass1_init_eqs g msB root hdr.num_atoms hnum (hlen ▸ hroot_lt) (hlen ▸ hbd_lt)
      have h0 := hJ 0 m (pass1_inv_zero g msB root hrt_add1)
      change J (root >>> (1 : Nat) + 1, 1,
        BitVec.ofNat 64 (encodeDimacsLit (litToDimacs { toBitVec := root })).length + 2,
        hdr.num_atoms + 1, ()) m
      rw [hmv_eq, hbb_eq, hidx_eq, hnc_eq]; exact h0)
    fun J k _ ⟨hk_le, rfl, hmv_lt, hnc_lt, hall_lt⟩ ih => ?_
  have hk_idx0 : (BitVec.ofNat 32 (g.A + 1 + k)).toNat = g.A + 1 + k := Nat.mod_eq_of_lt
    (dw_lt_32_of_28 (Nat.lt_of_le_of_lt (Nat.add_le_add_left hk_le _) (hlen ▸ hbd_lt)))
  refine head_wp_cmp_ult (va := BitVec.ofNat 32 (g.A + 1 + k)) (vb := hdr.aig_len) rfl rfl <|
    head_wp_jnz (vc := (BitVec.ofNat 32 (g.A + 1 + k)).ult hdr.aig_len) rfl
      (fun hlt_b => ?_) fun hnot_b => ?_
  · have hk : k < g.nodes.size := by
      have h1 := of_decide_eq_true (dw_bv32_ult_eq ▸ hlt_b)
      rw [hk_idx0, hlen] at h1; exact Nat.lt_of_add_lt_add_left h1
    refine wp_join_state (ts := [i32, i32, i64]) (α := Unit)
      (fun _ => (BitVec.ofNat 32 (pass1Mv g msB root (k + 1)),
        BitVec.ofNat 32 (pass1Nc g msB (k + 1)),
        BitVec.ofNat 64 (pass1BodyBytes g msB root (k + 1)), ()))
      (fun _ m'' => m = m'' ∧
        pass1Mv g msB root (k + 1) < 2 ^ 28 ∧ pass1Nc g msB (k + 1) < 2 ^ 28)
      (fun _ _ _ ⟨rfl, hmv', hnc'⟩ => by
        rw [Blocks.get_here]
        refine head_wp_add (va := BitVec.ofNat 32 (g.A + 1 + k)) (vb := 1#32) rfl rfl <|
          head_wp_jump rfl rfl ?_
        dsimp only [vals, Arg.val, Prod.fst, Prod.snd]; rw [bv32_idx_succ]
        exact ih (k + 1) m (Nat.sub_lt_sub_left hk (Nat.lt_succ_self k))
          ⟨hk, rfl, hmv', hnc', fun j hj => if heq : j = k + 1 then heq ▸ hnc'
            else hall_lt j (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hj heq))⟩)
      fun J1 hJ1 => ?_
    obtain ⟨hidx28, hidx_lt_m, hms_len64, haig_lt⟩ :=
      gate_step_bounds hk hlen hbd_lt haig_l hms_l
    have hld_mk := dw_ld_l hm fun h1 => dw_ld_l h1 fun h2 =>
      dw_ld_r h2 fun h3 => dw_load_bytes_only hidx_lt_m hms_len64 h3
    refine wp_step_mark_chk hidx28 hidx_lt_m hld_mk (fun hmk_g => ?_) fun hmk_g => ?_
    · have hld_aig : loadVal m i64 (aigPtr + (BitVec.ofNat 32 (g.A + 1 + k)).setWidth 64 * 8#64) =
          some (packAigGate (g.nodes[k]'hk).1 (g.nodes[k]'hk).2) := by
        rw [dw_aig_addr hidx28, ← haig_w.gate_eq k hk]; exact loadVal_array64 haig_lt hm_aig
      refine head_wp_zext (w := 64) (va := BitVec.ofNat 32 (g.A + 1 + k)) rfl (by decide) <|
        head_wp_mul (va := (BitVec.ofNat 32 (g.A + 1 + k)).setWidth 64) (vb := 8#64) rfl rfl <|
        head_wp_add (va := aigPtr) (vb := (BitVec.ofNat 32 (g.A + 1 + k)).setWidth 64 * 8#64)
          rfl rfl <| head_wp_load rfl hld_aig <|
        head_wp_and (va := packAigGate (g.nodes[k]'hk).1 (g.nodes[k]'hk).2) (vb := 0xFFFFFFFF#64)
          rfl rfl <| head_wp_trunc (w := 32) rfl (by decide) <|
        head_wp_sext (w := 64) (va := 32#32) rfl (by decide) <|
        head_wp_lshr_imm (va := packAigGate (g.nodes[k]'hk).1 (g.nodes[k]'hk).2) rfl
          (dw_sext_32_64 32 (by decide)) <| head_wp_trunc (w := 32) rfl (by decide) ?_
      dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [packAigGate_lo, packAigGate_hi]
      refine wp_detectIteExpr (rs := [Ty.bool]) Γ Q X aigPtr hdr.num_atoms g aigUsed _ m
        k hk hnum hwf haig_w (haig_l.trans hlen) hm_aig _ (fun c t f hd => ?_) fun hd => ?_
      · refine head_wp_add (va := BitVec.ofNat 32 (g.A + 1 + k)) (vb := 1#32) rfl rfl <|
          wp_maxUpdate _ _ _ <| dw_join_fwd (fun _ _ h => head_wp_jump rfl rfl h) fun J1' hJ1' =>
          head_wp_cmp_ne (va := 1#32) (vb := 0#32) rfl rfl <| head_wp_jnz (vc := true) rfl
            (fun _ => head_wp_lshr_imm (va := c.toBitVec) (c := 1) rfl rfl <|
              head_wp_add (va := c.toBitVec >>> (1 : Nat)) (vb := 1#32) rfl rfl <|
              head_wp_lshr_imm (va := t.toBitVec) (c := 1) rfl rfl <|
              head_wp_add (va := t.toBitVec >>> (1 : Nat)) (vb := 1#32) rfl rfl <|
              head_wp_lshr_imm (va := f.toBitVec) (c := 1) rfl rfl <|
              head_wp_add (va := f.toBitVec >>> (1 : Nat)) (vb := 1#32) rfl rfl <|
              wp_maxUpdate _ _ _ <| wp_maxUpdate _ _ _ <| wp_maxUpdate _ _ _ ?_)
            (fun h => Bool.noConfusion h)
        have ⟨hc_lt, ht_lt, hf_lt⟩ := detectIte_children_lt hwf hk hd
        have ⟨_, hnc1, _, _⟩ := pass1_succ_true_ite g msB root hk hmk_g hd
        have ⟨hmv_lt1, hmv_fin⟩ :=
          pass1_ite_mv_fin hk hmk_g hd hmv_lt (hlen ▸ hbd_lt) hc_lt ht_lt hf_lt
        rw [hmv_fin]
        refine wp_pass1_oom_chk (d := 4) hk (by decide) hmv_lt1 hnc_lt hnc1 hm_h hoom_fail
          fun hnc1_lt => head_wp_add rfl rfl <| head_wp_call rfl <| hDecLen _ _ _ _ <|
          head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl (dw_sext_32_64 2 (by decide)) <|
          head_wp_add rfl rfl <| head_wp_call rfl <| hDecLen _ _ _ _ <|
          head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl (dw_sext_32_64 2 (by decide)) <|
          head_wp_add rfl rfl <| head_wp_call rfl <| hDecLen _ _ _ _ <|
          head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl (dw_sext_32_64 1 (by decide)) <|
          head_wp_add rfl rfl <| head_wp_call rfl <| hDecLen _ _ _ _ <|
          head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl (dw_sext_32_64 1 (by decide)) <|
          head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
        dsimp only [vals, Arg.val, Prod.fst, Prod.snd, msB]
        rw [show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, pass1_nc_step_bv hnc1,
          show (26 : BitVec 64) = 26#64 from rfl,
          pass1_ite_bb_eq hk hmk_g hd (hlen ▸ hbd) hnc1_lt hc_lt ht_lt hf_lt]
        exact hJ1' _ m (hJ1 () m ⟨rfl, hmv_lt1, hnc1_lt⟩)
      · refine head_wp_add (va := BitVec.ofNat 32 (g.A + 1 + k)) (vb := 1#32) rfl rfl <|
          wp_maxUpdate _ _ _ <| dw_join_fwd (fun _ _ h => head_wp_jump rfl rfl h) fun J1' hJ1' =>
          head_wp_cmp_ne (va := 0#32) (vb := 0#32) rfl rfl <| head_wp_jnz (vc := false) rfl
            (fun h => Bool.noConfusion h) fun _ =>
            head_wp_lshr_imm (va := (g.nodes[k]'hk).1.toBitVec) (c := 1) rfl rfl <|
            head_wp_add (va := (g.nodes[k]'hk).1.toBitVec >>> (1 : Nat)) (vb := 1#32) rfl rfl <|
            head_wp_lshr_imm (va := (g.nodes[k]'hk).2.toBitVec) (c := 1) rfl rfl <|
            head_wp_add (va := (g.nodes[k]'hk).2.toBitVec >>> (1 : Nat)) (vb := 1#32) rfl rfl <|
            wp_maxUpdate _ _ _ <| wp_maxUpdate _ _ _ ?_
        have ⟨hl0_lt, hl1_lt⟩ := hwf k hk
        have ⟨_, hnc1, _, _⟩ := pass1_succ_true_and g msB root hk hmk_g hd
        have ⟨hmv_lt1, hmv_fin⟩ :=
          pass1_and_mv_fin hk hmk_g hd hmv_lt (hlen ▸ hbd_lt) hl0_lt hl1_lt
        rw [hmv_fin]
        refine wp_pass1_oom_chk (d := 3) hk (by decide) hmv_lt1 hnc_lt hnc1 hm_h hoom_fail
          fun hnc1_lt => head_wp_add rfl rfl <| head_wp_call rfl <| hDecLen _ _ _ _ <|
          head_wp_add rfl rfl <| head_wp_call rfl <| hLitBytes _ _ _ _ <|
          head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
          head_wp_add rfl rfl <| head_wp_call rfl <| hLitBytes _ _ _ _ <|
          head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
          head_wp_add rfl rfl <| head_wp_xor rfl rfl <| head_wp_call rfl <| hLitBytes _ _ _ _ <|
          head_wp_add rfl rfl <| head_wp_xor rfl rfl <| head_wp_call rfl <| hLitBytes _ _ _ _ <|
          head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
          head_wp_jump rfl rfl ?_
        dsimp only [vals, Arg.val, Prod.fst, Prod.snd, msB]
        rw [show (3 : BitVec 32) = BitVec.ofNat 32 3 from rfl, pass1_nc_step_bv hnc1,
          show (2 : BitVec 64) = 2#64 from rfl, show (1 : BitVec 64) = 1#64 from rfl,
          show (1 : BitVec 32) = 1#32 from rfl, pass1_and_bb_eq hk hmk_g hd (hlen ▸ hbd) hnc1_lt]
        exact hJ1' _ m (hJ1 () m ⟨rfl, hmv_lt1, hnc1_lt⟩)
    · have ⟨hmv, hnc, _, hbb⟩ := pass1_succ_false g msB root hk hmk_g
      refine head_wp_jump rfl rfl ?_
      change J1 (BitVec.ofNat 32 (pass1Mv g msB root k), BitVec.ofNat 32 (pass1Nc g msB k),
        BitVec.ofNat 64 (pass1BodyBytes g msB root k), ()) m
      rw [← hmv, ← hnc, ← hbb]; exact hJ1 () m ⟨rfl, hmv ▸ hmv_lt, hnc ▸ hnc_lt⟩
  · have hk_eq : k = g.nodes.size := by
      have h1 := of_decide_eq_false (dw_bv32_ult_eq ▸ hnot_b); rw [hk_idx0, hlen] at h1
      exact dw_lt_of_not_ge_le hk_le fun h => h1 (Nat.add_lt_add_left h _)
    subst hk_eq
    refine head_wp_call rfl <| hDecLen _ _ _ _ <| head_wp_add rfl rfl <|
      head_wp_call rfl <| hDecLen _ _ _ _ <| head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
    dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
    have ⟨hmv_end, hnc_end, _, hdbs_eq⟩ := pass1_end_eq g msB root hrt0
    have ⟨hmv_to, hnc_to, hdbs_lt64, htotal_eq⟩ :=
      postPass1_hdr_eqs g msB root hnc_lt hmv_lt (hlen ▸ hbd) hrt0
    let cnf := tseitin g msB { toBitVec := root }; let dbs := encodeDimacs cnf
    let hdrBytes := dimacsHeaderPrefix ++ natToBytes (cnfMaxVar cnf) ++
      [asciiSpace] ++ natToBytes cnf.clauses.size ++ [asciiNewline]
    let tailBytes := encodeDimacsClause (CNF.Clause.ofLiterals [litToDimacs { toBitVec := root }])
    rw [htotal_eq]
    refine head_wp_add (va := h) (vb := 64#64) rfl rfl <|
      head_wp_load (addr := h + 64#64) rfl (hdr_load_u64 8 (by decide) hm_h) <|
      head_wp_zext (w := 64) (va := hdr.aig_len) rfl (by decide) <|
      head_wp_add (va := hdr.marks_ptr) (vb := BitVec.setWidth 64 hdr.aig_len) rfl rfl ?_
    refine wp_oomJoinP (¬ bvDimacsFits g marks root tailBs.length) h hdr oomFrame _ hoom_fail
      fun Joom hJoom => ?_
    have hdbs_to64 : (BitVec.ofNat 64 dbs.length).toNat = dbs.length := Nat.mod_eq_of_lt hdbs_lt64
    refine head_wp_cmp_ugt (va := BitVec.ofNat 64 dbs.length) (vb := 4294967295#64) rfl rfl <|
      head_wp_jnz (vc := (4294967295#64).ult (BitVec.ofNat 64 dbs.length)) rfl
        (fun hbig_b => head_wp_jump rfl rfl (hJoom m ⟨fun ⟨_, hle⟩ =>
          Nat.not_lt_of_ge (Nat.le_trans hle (Nat.min_le_left _ _))
            (by have h1 := of_decide_eq_true (dw_bv64_ult_eq ▸ hbig_b); rwa [hdbs_to64] at h1),
          hm_h⟩)) fun hnot_big_b => ?_
    have hnot_big : ¬ 4294967295 < dbs.length := by
      have h1 := of_decide_eq_false (dw_bv64_ult_eq ▸ hnot_big_b); rwa [hdbs_to64] at h1
    have hfl_nat : (hdr.marks_ptr + BitVec.setWidth 64 hdr.aig_len).toNat =
        marksPtr.toNat + marks.length := by
      rw [hmp, show BitVec.setWidth 64 hdr.aig_len = BitVec.ofNat 64 marks.length from by
        apply BitVec.eq_of_toNat_eq; rw [dw_zext64_toNat, ← hms_l, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (hms_l ▸ dw_lt_64_of_28 hbd_lt)]]
      exact bv64_add_ofNat_toNat (Nat.lt_of_le_of_lt hm_ge' hfit)
    have hnot_we_lt : ¬ hdr.work_end.toNat <
        (hdr.marks_ptr + BitVec.setWidth 64 hdr.aig_len).toNat := by
      rw [hwe_nat, hfl_nat]; exact Nat.not_lt_of_ge hm_ge'
    have hrem_nat : (hdr.work_end - (hdr.marks_ptr + BitVec.setWidth 64 hdr.aig_len)).toNat =
        tailBs.length := by
      rw [dw_bv64_sub_toNat (Nat.le_of_not_lt hnot_we_lt), hwe_nat, hfl_nat, htail_len]
    refine head_wp_add (va := h) (vb := 8#64) rfl rfl <|
      head_wp_load rfl (hdr_load_u64 1 (by decide) hm_h) <|
      head_wp_cmp_ult (va := hdr.work_end) (vb := hdr.marks_ptr + BitVec.setWidth 64 hdr.aig_len)
        rfl rfl <|
      head_wp_jnz (vc := hdr.work_end.ult (hdr.marks_ptr + BitVec.setWidth 64 hdr.aig_len)) rfl
        (fun ht => absurd (of_decide_eq_true (dw_bv64_ult_eq ▸ ht)) hnot_we_lt) fun _ =>
      head_wp_add (va := h) (vb := 8#64) rfl rfl <|
      head_wp_load rfl (hdr_load_u64 1 (by decide) hm_h) <|
      head_wp_sub (va := hdr.work_end) (vb := hdr.marks_ptr + BitVec.setWidth 64 hdr.aig_len)
        rfl rfl <| head_wp_cmp_ugt (va := BitVec.ofNat 64 dbs.length)
        (vb := hdr.work_end - (hdr.marks_ptr + BitVec.setWidth 64 hdr.aig_len)) rfl rfl <|
      head_wp_jnz rfl (fun hbig_b => head_wp_jump rfl rfl (hJoom m ⟨fun ⟨_, hle⟩ =>
        Nat.not_lt_of_ge (Nat.le_trans hle (Nat.min_le_right _ _))
          (by have h1 := of_decide_eq_true (dw_bv64_ult_eq ▸ hbig_b)
              rwa [hrem_nat, hdbs_to64] at h1), hm_h⟩)) fun hnot_small_b => ?_
    have hroom : dbs.length ≤ tailBs.length := by
      have h1 := of_decide_eq_false (dw_bv64_ult_eq ▸ hnot_small_b)
      rw [hrem_nat, hdbs_to64] at h1; exact Nat.le_of_not_lt h1
    refine head_wp_add (va := h) (vb := 8#64) rfl rfl <|
      head_wp_load rfl (hdr_load_u64 1 (by decide) hm_h) <|
      head_wp_sub (va := hdr.work_end) (vb := BitVec.ofNat 64 dbs.length) rfl rfl ?_
    let dimacsStart : BitVec 64 := hdr.work_end - BitVec.ofNat 64 dbs.length
    let restLen := (pass1Bytes g msB g.nodes.size ++ tailBytes).length
    have hdbs_split : dbs.length = hdrBytes.length + restLen := by
      rw [show dbs = encodeDimacs cnf from rfl, hdbs_eq, List.append_assoc, List.length_append]
    have ⟨hds_ge_m, hds_end, hds_hdr_lt, hm_split⟩ := postPass1_split_mem hfit hwe_nat hm_ge'
      htail_len (by rw [← htail_len]; exact hroom) hdbs_lt64 hdbs_split hm
    have hds_ge_d : dataBase.toNat ≤ dimacsStart.toNat := Nat.le_trans haig_ge (Nat.le_trans
      (hmptr_nat ▸ Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hds_ge_m))
    have hhdr_bs : dimacsHeaderPrefix ++
        natToBytes (BitVec.ofNat 32 (pass1Mv g msB root g.nodes.size)).toNat ++ [asciiSpace] ++
        natToBytes (BitVec.ofNat 32 (pass1Nc g msB g.nodes.size)).toNat ++ [asciiNewline] =
        hdrBytes := by rw [hmv_to, hnc_to]
    refine head_wp_call (vs := (dimacsStart, BitVec.ofNat 32 (pass1Mv g msB root g.nodes.size),
      BitVec.ofNat 32 (pass1Nc g msB g.nodes.size), ())) rfl <| hWriteHdr _ _ _ _ ?_
    dsimp only [bvWriteDimacsHdrSpec]
    refine ⟨_, by rw [hhdr_bs]; exact hds_hdr_lt, by rw [hhdr_bs]; exact hm_split, fun m1 hm1 => ?_⟩
    rw [hhdr_bs] at hm1 ⊢
    let p2Frame : Mem 64 → Prop := bytes (marksPtr + BitVec.ofNat 64 marks.length)
        (tailBs.take (dimacsStart.toNat - (marksPtr.toNat + marks.length))) ⋆
      bvHdrMem h hdr ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆ R
    refine head_wp_add (va := hdr.num_atoms) (vb := 1#32) rfl rfl ?_
    refine wp_while_state (ts := [i32, i64]) (α := Nat)
      (fun k2 => (BitVec.ofNat 32 (g.A + 1 + k2),
        dimacsStart + BitVec.ofNat 64 (hdrBytes ++ pass1Bytes g msB k2).length, ()))
      (fun k2 => g.nodes.size - k2)
      (fun k2 m_st => k2 ≤ g.nodes.size ∧ (p2WritePred dimacsStart
        (hdrBytes ++ pass1Bytes g msB k2) (restLen - (pass1Bytes g msB k2).length) ⋆ p2Frame) m_st)
      (fun J2 hJ2 => by
        have hp0 := (pass1_zero g msB root).2.2.1
        have h0 := hJ2 0 m1 ⟨Nat.zero_le _, by
          rw [hp0, List.append_nil, List.length_nil, Nat.sub_zero]; exact dw_sep_l hm1⟩
        change J2 (hdr.num_atoms + 1, dimacsStart + BitVec.ofNat 64 hdrBytes.length, ()) m1
        rw [num_atoms_add1_eq hnum hnum_lt]; simpa only [hp0, List.append_nil] using h0)
      fun J2 k2 m_st ⟨hk2_le, hm_st⟩ ih2 => ?_
    have hk2_idx0 : (BitVec.ofNat 32 (g.A + 1 + k2)).toNat = g.A + 1 + k2 := Nat.mod_eq_of_lt
      (dw_lt_32_of_28 (Nat.lt_of_le_of_lt (Nat.add_le_add_left hk2_le _) (hlen ▸ hbd_lt)))
    refine head_wp_cmp_ult (va := BitVec.ofNat 32 (g.A + 1 + k2)) (vb := hdr.aig_len) rfl rfl <|
      head_wp_jnz (vc := (BitVec.ofNat 32 (g.A + 1 + k2)).ult hdr.aig_len) rfl
        (fun hlt2_b => ?_) fun hnot2_b => ?_
    · have hk2 : k2 < g.nodes.size := by
        have h1 := of_decide_eq_true (dw_bv32_ult_eq ▸ hlt2_b)
        rw [hk2_idx0, hlen] at h1; exact Nat.lt_of_add_lt_add_left h1
      refine wp_join_state (ts := [i64]) (α := Unit)
        (fun _ => (dimacsStart + BitVec.ofNat 64
          (hdrBytes ++ pass1Bytes g msB (k2 + 1)).length, ()))
        (fun _ m_n => (p2WritePred dimacsStart (hdrBytes ++ pass1Bytes g msB (k2 + 1))
          (restLen - (pass1Bytes g msB (k2 + 1)).length) ⋆ p2Frame) m_n)
        (fun _ _ m_j hm_j => by
          rw [Blocks.get_here]
          refine head_wp_add (va := BitVec.ofNat 32 (g.A + 1 + k2)) (vb := 1#32) rfl rfl <|
            head_wp_jump rfl rfl ?_
          dsimp only [vals, Arg.val, Prod.fst, Prod.snd]; rw [bv32_idx_succ]
          exact ih2 (k2 + 1) m_j (Nat.sub_lt_sub_left hk2 (Nat.lt_succ_self k2)) ⟨hk2, hm_j⟩)
        fun J46 hJ46 => ?_
      obtain ⟨hidx28, hidx_lt_m, hms_len64, haig_lt⟩ :=
        gate_step_bounds hk2 hlen hbd_lt haig_l hms_l
      have hld_mk := dw_ld_r hm_st fun h1 => dw_ld_l h1 fun h2 =>
        dw_ld_r h2 fun h3 => dw_load_bytes_only hidx_lt_m hms_len64 h3
      have hm_aig2 := dw_p2_aig_front hm_st
      have hv63 : litToDimacs (UInt32.ofBitVec (BitVec.ofNat 32 (g.A + 1 + k2) <<< (1 : Nat))) =
          (g.A + 1 + k2 + 1, true) := litToDimacs_pos_out (Nat.lt_trans hidx28 (by decide))
      have hv64 : litToDimacs (UInt32.ofBitVec
          (BitVec.ofNat 32 (g.A + 1 + k2) <<< (1 : Nat) ||| 1#32)) =
          (g.A + 1 + k2 + 1, false) := litToDimacs_neg_out (Nat.lt_trans hidx28 (by decide))
      refine wp_step_mark_chk hidx28 hidx_lt_m hld_mk (fun hmk_g => ?_) fun hmk_g => ?_
      · have hld_aig : loadVal m_st i64
            (aigPtr + (BitVec.ofNat 32 (g.A + 1 + k2)).setWidth 64 * 8#64) =
            some (packAigGate (g.nodes[k2]'hk2).1 (g.nodes[k2]'hk2).2) := by
          rw [dw_aig_addr hidx28, ← haig_w.gate_eq k2 hk2]; exact loadVal_array64 haig_lt hm_aig2
        refine head_wp_zext (w := 64) (va := BitVec.ofNat 32 (g.A + 1 + k2)) rfl (by decide) <|
          head_wp_mul (va := (BitVec.ofNat 32 (g.A + 1 + k2)).setWidth 64) (vb := 8#64) rfl rfl <|
          head_wp_add (va := aigPtr) (vb := (BitVec.ofNat 32 (g.A + 1 + k2)).setWidth 64 * 8#64)
            rfl rfl <| head_wp_load rfl hld_aig <|
          head_wp_and (va := packAigGate (g.nodes[k2]'hk2).1 (g.nodes[k2]'hk2).2)
            (vb := 0xFFFFFFFF#64) rfl rfl <| head_wp_trunc (w := 32) rfl (by decide) <|
          head_wp_sext (w := 64) (va := 32#32) rfl (by decide) <|
          head_wp_lshr_imm (va := packAigGate (g.nodes[k2]'hk2).1 (g.nodes[k2]'hk2).2) rfl
            (dw_sext_32_64 32 (by decide)) <| head_wp_trunc (w := 32) rfl (by decide) ?_
        dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [packAigGate_lo, packAigGate_hi]
        refine wp_detectIteExpr (rs := [Ty.bool]) Γ Q X aigPtr hdr.num_atoms g aigUsed _ m_st
          k2 hk2 hnum hwf haig_w (haig_l.trans hlen) hm_aig2 _ (fun c t f hd => ?_) fun hd => ?_
        · refine head_wp_shl_imm (va := BitVec.ofNat 32 (g.A + 1 + k2)) (c := 1) rfl rfl <|
            head_wp_or (va := BitVec.ofNat 32 (g.A + 1 + k2) <<< (1 : Nat)) (vb := 1#32) rfl rfl <|
            dw_join_fwd (fun _ _ h => head_wp_jump rfl rfl h) fun J46' hJ46' =>
            head_wp_cmp_ne (va := 1#32) (vb := 0#32) rfl rfl <|
            head_wp_jnz (vc := true) rfl (fun _ =>
              head_wp_xor (va := c.toBitVec) (vb := 1#32) rfl rfl <|
              head_wp_xor (va := t.toBitVec) (vb := 1#32) rfl rfl <|
              head_wp_xor (va := f.toBitVec) (vb := 1#32) rfl rfl ?_)
              (fun h => Bool.noConfusion h)
          have ⟨hsp, hpref_fit, hfit_ite, happ_ite⟩ := pass2_chunk_eqs (root := root) hk2
            (pass1_succ_true_ite g msB root hk2 hmk_g hd).2.2.1 hdbs_split (hds_end ▸ hfit)
          refine wp_writeIteClauses hWriteLit hWriteEnd dimacsStart _
            (hdrBytes ++ pass1Bytes g msB k2) _ _ c.toBitVec t.toBitVec f.toBitVec
            (g.A + 1 + k2) (restLen - (pass1Bytes g msB (k2 + 1)).length) p2Frame m_st
            hv63 hv64 rfl hpref_fit hfit_ite (by rw [← hsp]; exact hm_st) _
            fun m_out hm_out => head_wp_jump rfl rfl ?_
          rw [happ_ite] at hm_out ⊢; exact hJ46' _ m_out (hJ46 () m_out hm_out)
        · refine head_wp_shl_imm (va := BitVec.ofNat 32 (g.A + 1 + k2)) (c := 1) rfl rfl <|
            head_wp_or (va := BitVec.ofNat 32 (g.A + 1 + k2) <<< (1 : Nat)) (vb := 1#32) rfl rfl <|
            dw_join_fwd (fun _ _ h => head_wp_jump rfl rfl h) fun J46' hJ46' =>
            head_wp_cmp_ne (va := 0#32) (vb := 0#32) rfl rfl <|
            head_wp_jnz (vc := false) rfl (fun h => Bool.noConfusion h) fun _ => ?_
          have ⟨hsp, hpref_fit, hfit_and, happ_and⟩ := pass2_chunk_eqs (root := root) hk2
            (pass1_succ_true_and g msB root hk2 hmk_g hd).2.2.1 hdbs_split (hds_end ▸ hfit)
          refine wp_writeAndClauses hWriteLit hWriteEnd dimacsStart _
            (hdrBytes ++ pass1Bytes g msB k2) _ _ (g.nodes[k2]'hk2).1.toBitVec
            (g.nodes[k2]'hk2).2.toBitVec (g.A + 1 + k2)
            (restLen - (pass1Bytes g msB (k2 + 1)).length) p2Frame m_st
            hv63 hv64 rfl hpref_fit hfit_and (by rw [← hsp]; exact hm_st) _
            fun m_out hm_out => head_wp_jump rfl rfl ?_
          rw [happ_and] at hm_out ⊢; exact hJ46' _ m_out (hJ46 () m_out hm_out)
      · have ⟨_, _, hbytes, _⟩ := pass1_succ_false g msB root hk2 hmk_g
        refine head_wp_jump rfl rfl ?_
        change J46 (dimacsStart + BitVec.ofNat 64 (hdrBytes ++ pass1Bytes g msB k2).length, ()) m_st
        rw [← hbytes] at hm_st ⊢; exact hJ46 () m_st hm_st
    · have hk2_eq : k2 = g.nodes.size := by
        have h1 := of_decide_eq_false (dw_bv32_ult_eq ▸ hnot2_b); rw [hk2_idx0, hlen] at h1
        exact dw_lt_of_not_ge_le hk2_le fun h => h1 (Nat.add_lt_add_left h _)
      subst hk2_eq
      have ⟨htail_eq, hpref_fit, hfit_rt, hdbs_done⟩ :=
        pass2_root_eqs g msB root hdrBytes tailBytes dbs dimacsStart hdbs_eq rfl (hds_end ▸ hfit)
      refine wp_writeClause1 hWriteLit hWriteEnd dimacsStart _
        (hdrBytes ++ pass1Bytes g msB g.nodes.size) root 0 p2Frame m_st rfl
        hpref_fit hfit_rt (by rw [← htail_eq]; exact hm_st) _ fun m_end hm_end => ?_
      rw [hdbs_done, region_zero, sep_emp] at hm_end
      have hvalid : ValidDimacsCnf cnf := validDimacs_tseitin_of_counts msB
        (by rw [← hmv_end]; unfold dimacsBound; exact hmv_lt)
        (by rw [← hnc_end]; unfold dimacsBound; exact hnc_lt)
      have hdbs_lt32 : dbs.length < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.le_of_not_lt hnot_big) (by decide)
      exact wp_storeHdrDimacsTail h dimacsStart (BitVec.ofNat 64 dbs.length) hdr _ m_end
        (dw_p2_fin_perm hm_end) fun hdr' hs hl hhdr' m_fin hm_fin =>
          (hpost true hdr' m_fin).1 rfl
            ⟨hall_lt, Nat.le_min.mpr ⟨Nat.le_of_not_lt hnot_big, hroom⟩⟩
            ⟨hvalid, by rw [hs]; exact hds_end,
             by rw [hl, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hdbs_lt64, Nat.mod_eq_of_lt hdbs_lt32],
             by rw [hs]; exact hds_ge_m, by rw [hs]; exact hds_ge_d, by subst hhdr'; rfl,
             by rw [hs]; exact dw_hdr_back7 hm_fin⟩

/-! ## 5. Header-Move-Polymorphic & Top-Level `bv_dimacs_write` Contracts -/

private theorem work_end_shift128 (wb : BitVec 64) (av : Nat) (hav : 128 ≤ av) :
    wb + BitVec.ofNat 64 av = (wb + 128#64) + BitVec.ofNat 64 (av - 128) := by
  rw [BitVec.add_assoc, show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl,
    ← BitVec.ofNat_add, Nat.add_sub_of_le hav]

/-- Prove header-move-polymorphic `bv_dimacs_write_at_wp`. -/
public theorem bv_dimacs_write_at_wp (Γ : Env)
    (hDecLen : Γ.Has "bv_dec_len" bvDecLenSpec)
    (hLitBytes : Γ.Has "bv_lit_bytes" bvLitBytesSpec)
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteHdr : Γ.Has "bv_write_dimacs_hdr" bvWriteDimacsHdrSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec) :
    ∀ xs m Q X, bvDimacsWriteAtSpec xs m Q X →
      Func.wp Γ Src.Tseitin.bv_dimacs_write_body xs m Q X := by
  rintro ⟨h, root, _⟩ m Q X ⟨dataBase, aigPtr, marksPtr, dataAvail, hdr, g, aigUsed, marks, R,
    hfit, hrt0_req, hwe, hap, hmp, haig_ge, hmptr, haig_end, hwf, hnum, hlen, hbd,
    haig_w, haig_l, hms_l, hroot_lt, hmptr_ne, hm, hpost⟩
  have haig_end' : aigPtr.toNat + 8 * aigUsed.length ≤ dataBase.toNat + dataAvail :=
    Nat.le_trans (Nat.le_add_right _ _) haig_end
  have hmptr_nat : marksPtr.toNat = aigPtr.toNat + 8 * aigUsed.length := by
    rw [hmptr]; exact bv64_add_ofNat_toNat (Nat.lt_of_le_of_lt haig_end' hfit)
  have hm_ge' : marksPtr.toNat + marks.length ≤ dataBase.toNat + dataAvail := by
    rw [hmptr_nat]; exact haig_end
  by_cases hrt0 : root = 0#32
  · obtain ⟨wb, rfl, rfl, hwb_fit, hwb_hdr⟩ := hrt0_req hrt0; subst hrt0
    have h128_nat : (h + 128#64).toNat = h.toNat + 128 := bv64_add_ofNat_toNat
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_left 128 dataAvail) _) hwb_fit)
    have hwe_wb : hdr.work_end = h + BitVec.ofNat 64 (dataAvail + 128) := by
      have hs := (work_end_shift128 h (dataAvail + 128) (Nat.le_add_left 128 _)).symm
      rw [Nat.add_sub_cancel] at hs; exact hwe.trans hs
    have hm_hdr : (bvHdrMem h hdr ⋆ region (h + 128#64) ((dataAvail + 128) - 128) ⋆ R) m := by
      rw [Nat.add_sub_cancel]
      exact sep_mono (fun _ => bvCoiMemDataAt_to_hdrRegion hfit haig_ge hmptr hm_ge' haig_end') hm
    exact wp_root0 hWriteHdr hWriteEnd h (dataAvail + 128) hdr g (marksToBool marks) R m
      hwb_fit (Nat.le_add_left 128 _) hwb_hdr hwe_wb hm_hdr fun ret hdr' m' =>
        ⟨fun hok hq => by
           cases hok; have hsum : h.toNat + (dataAvail + 128) = (h + 128#64).toNat + dataAvail := by
             rw [h128_nat, Nat.add_comm dataAvail 128, Nat.add_assoc]
           exact (hpost true hdr' m').1 rfl ⟨hq.1, hsum ▸ hq.2.1, hq.2.2.1,
             h128_nat.symm ▸ hq.2.2.2.1, by rw [h128_nat]; exact hq.2.2.2.2⟩,
         fun hf hm' => by
           cases hf
           exact (hpost false hdr' m').2 rfl (by rw [Nat.add_sub_cancel] at hm'; exact hm')⟩
  · unfold bvCoiMemDataAt at hm
    have hm_pre : (region dataBase (aigPtr.toNat - dataBase.toNat) ⋆
        (bvHdrMem h hdr ⋆ array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
          region (marksPtr + BitVec.ofNat 64 marks.length)
            (dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length)) ⋆ R)) m := by
      rw [sep_comm (bvHdrMem h hdr) (region dataBase _)] at hm; exact dw_hdr_front6 hm
    obtain ⟨preBs, hpre_len, hm1⟩ := region_sep_elim hm_pre
    have hm1_tail : (region (marksPtr + BitVec.ofNat 64 marks.length)
          (dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length)) ⋆
        (bvHdrMem h hdr ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆
          bytes marksPtr marks ⋆ R)) m := by
      change (bytes dataBase preBs ⋆ _) m at hm1
      have h1 := dw_hdr_back6 hm1; rw [sep_comm (bytes dataBase preBs) (bvHdrMem h hdr)] at h1
      exact dw_tail_front6 h1
    obtain ⟨tailBs, htail_len, hm2⟩ := region_sep_elim hm1_tail
    have hm2_ord : (bvHdrMem h hdr ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆
        bytes marksPtr marks ⋆ bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs ⋆ R) m := by
      change (bytes _ tailBs ⋆ _) m at hm2
      rw [sep_comm (bytes _ tailBs), sep_assoc _ R, sep_comm R (bytes _ tailBs), ← sep_assoc] at hm2
      exact hm2
    let dbs := encodeDimacs (Ref.Tseitin.tseitin g (marksToBool marks) (UInt32.ofBitVec root))
    exact bv_dimacs_write_bytes_at_wp Γ hDecLen hLitBytes hWriteLit hWriteHdr hWriteEnd
      h dataBase aigPtr marksPtr dataAvail hdr g aigUsed marks preBs tailBs root R m Q X
      hrt0 hfit hwe hap hmp haig_ge hmptr haig_end hwf hnum hlen hbd haig_w haig_l hms_l
      hroot_lt hmptr_ne hpre_len htail_len hm2_ord fun ret hdr' m' =>
        ⟨fun hok _ ⟨hv, hds, hdl, hds_ge_m, hds_ge_d, _, hm'⟩ => by
          cases hok
          have htlen : (tailBs.take (hdr'.dimacs_start.toNat -
              (marksPtr.toNat + marks.length))).length =
              hdr'.dimacs_start.toNat - (marksPtr.toNat + marks.length) :=
            List.length_take_of_le (by
              rw [htail_len]; exact Nat.sub_le_sub_right (hds ▸ Nat.le_add_right _ _) _)
          have hm'_reg : (bvHdrMem h hdr' ⋆ region dataBase (aigPtr.toNat - dataBase.toNat) ⋆
              array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
              region (marksPtr + BitVec.ofNat 64 marks.length)
                (hdr'.dimacs_start.toNat - (marksPtr.toNat + marks.length)) ⋆
              bytes hdr'.dimacs_start dbs ⋆ R) m' := by
            rw [← hpre_len, ← htlen]
            exact dw_bytes_to_reg7 (fun _ => bytes_to_region) (fun _ => bytes_to_region) hm'
          exact (hpost true hdr' m').1 rfl ⟨hv, hds, hdl, hds_ge_d,
            bvCoiMemDataAt_to_dimacsSep hfit haig_ge hmptr haig_end' hds_ge_m hds hm'_reg⟩,
         fun hf _ _ hm' => by
          cases hf; have hm'_reg :
              (bvCoiMemDataAt h dataBase aigPtr marksPtr dataAvail hdr' aigUsed marks ⋆ R) m' := by
            unfold bvCoiMemDataAt; rw [← hpre_len, ← htail_len]
            exact dw_bytes_to_reg6 (fun _ => bytes_to_region) (fun _ => bytes_to_region) hm'
          exact (hpost false hdr' m').2 rfl
            (sep_mono (fun _ => bvCoiMemDataAt_to_hdrRegion hfit haig_ge hmptr hm_ge' haig_end')
              hm'_reg)⟩

/-- Prove `bv_dimacs_write_wp`. -/
public theorem bv_dimacs_write_wp (Γ : Env)
    (hDecLen : Γ.Has "bv_dec_len" bvDecLenSpec) (hLitBytes : Γ.Has "bv_lit_bytes" bvLitBytesSpec)
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteHdr : Γ.Has "bv_write_dimacs_hdr" bvWriteDimacsHdrSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec) :
    ∀ xs m Q X, bvDimacsWriteSpec xs m Q X →
      Func.wp Γ Src.Tseitin.bv_dimacs_write_body xs m Q X := by
  rintro ⟨h, root, u⟩ m Q X ⟨wb, ap, mp, av, hdr, g, au, ms, R, heq, hfit, hwb, hwe, hap, hmp,
    haig_ge, hmptr, haig_end, hwf, hnum, hlen, hbd, haig_w, haig_l, hms_l, hrt_lt, hmp_ne, hm,
    hpost⟩
  have hav : 128 ≤ av := Nat.le_of_add_le_add_left (Nat.le_trans haig_ge
    (Nat.le_trans (Nat.le_add_right ap.toNat (8 * au.length))
      (Nat.le_trans (Nat.le_add_right _ ms.length) haig_end)))
  have h128 : (wb + 128#64).toNat = wb.toNat + 128 :=
    bv64_add_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hav _) hfit)
  have hsum : (wb + 128#64).toNat + (av - 128) = wb.toNat + av := by
    rw [h128, Nat.add_assoc, Nat.add_sub_of_le hav]
  have hm' : (bvCoiMemDataAt h (wb + 128#64) ap mp (av - 128) hdr au ms ⋆ R) m := by
    subst h; unfold bvCoiMem at hm; unfold bvCoiMemDataAt
    rw [h128, show (wb + 128#64 : BitVec 64) = wb + 128 from rfl, Nat.add_assoc,
      Nat.add_sub_cancel' hav]; exact hm
  refine bv_dimacs_write_at_wp Γ hDecLen hLitBytes hWriteLit hWriteHdr hWriteEnd ⟨h, root, u⟩ m Q X
    ⟨wb + 128#64, ap, mp, av - 128, hdr, g, au, ms, R, by rw [hsum]; exact hfit,
     fun _ => ⟨wb, rfl, heq, by rw [Nat.sub_add_cancel hav]; exact hfit, hwb⟩,
     hwe.trans (work_end_shift128 wb av hav), hap, hmp, by rw [h128]; exact haig_ge, hmptr,
     by rw [hsum]; exact haig_end, hwf, hnum, hlen, hbd, haig_w, haig_l, hms_l, hrt_lt, hmp_ne,
     hm', fun ret hdr' m' => ⟨fun hok ⟨hv, hds, hdl, h128_le, hm1⟩ => (hpost ret hdr' m').1 hok
       ⟨hv, by rw [← hsum]; exact hds, hdl, by rw [← h128]; exact h128_le,
        by subst h; rw [h128] at hm1; exact hm1⟩,
      fun hf hm1 => (hpost ret hdr' m').2 hf (by subst h; exact hm1)⟩⟩

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
