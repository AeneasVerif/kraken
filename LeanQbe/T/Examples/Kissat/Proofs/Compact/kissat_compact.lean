/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Callees
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.CompactWitness
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Compact.BinsInv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.CompactTrail0
import LeanQbe.T.Examples.Kissat.Proofs.Compact.CompactPosGuard
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Canonical FrameCalc WP Proof for `kissat_compact` (`Proofs.Compact.kissat_compact`)

Verifies `Src.Compact.kissat_compact_body` against both framed `compactSpecWith F` (using
`CompactCallees Γ F`) and small-footprint `compactSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Lib

/-! ## 0. Pure `Nat`, `BitVec`, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem cm_eq_of_lt_succ {a b : Nat} (h1 : a < b + 1) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h2)

private theorem cm_sub_step {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem cm_s_cases {s : Nat} (hs : s < 2) : s = 0 ∨ s = 1 :=
  match s, hs with
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr rfl
  | k + 2, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 k))

private theorem cm_div2_mul2 (n : Nat) : (2 * n) / 2 = n := Nat.mul_div_right n (by decide)

private theorem cm_div2_mul2_add1 (n : Nat) : (2 * n + 1) / 2 = n := by
  have h := Nat.add_mul_div_left 1 n (by decide : 0 < 2)
  rw [Nat.add_comm, show 1 / 2 = 0 from rfl, Nat.zero_add] at h; exact h

private theorem cm_div2_lt {l n : Nat} (h : l < 2 * n) : l / 2 < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm 2 n ▸ h)

private theorem cm_2mul_lt {a b : Nat} (h : a < b) : 2 * a < 2 * b :=
  Nat.mul_lt_mul_of_pos_left h (by decide)

private theorem cm_2mul_add1_lt {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b := by
  have h1 : 2 * (a + 1) ≤ 2 * b := Nat.mul_le_mul_left 2 h
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) h1

private theorem cm_2mul_add_s_lt {n s m : Nat} (hn : n < m) (hs : s < 2) : 2 * n + s < 2 * m := by
  rcases cm_s_cases hs with rfl | rfl
  · exact cm_2mul_lt hn
  · exact cm_2mul_add1_lt hn

private theorem cm_2mul_ne {a b : Nat} (h : a ≠ b) : 2 * a ≠ 2 * b :=
  fun heq => h (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) heq)

private theorem cm_2mul_add1_ne {a b : Nat} (h : a ≠ b) : 2 * a + 1 ≠ 2 * b + 1 :=
  fun heq => cm_2mul_ne h (Nat.add_right_cancel heq)

private theorem cm_2mul_ne_add1 (a b : Nat) : 2 * a ≠ 2 * b + 1 := fun heq => by
  have h := congrArg (· % 2) heq
  rw [Nat.mul_mod_right, Nat.mul_add_mod] at h
  exact absurd h (by decide)

private theorem cm_lt_u32 {x : Nat} (h : x < 2 * dimacsBound) : x < 2 ^ 32 :=
  Nat.lt_trans h (by decide)

private theorem cm_lt_7fffffff {x : Nat} (h : x < 2 * dimacsBound) : x < 0x7FFFFFFF :=
  Nat.lt_trans h (by decide)

private theorem cm_lt_2p60 {x : Nat} (h : x < 2 * dimacsBound) : x < 2 ^ 60 :=
  Nat.lt_trans h (by decide)

private theorem cm_lt_2p62 {x : Nat} (h : x < 2 * dimacsBound) : x < 2 ^ 62 :=
  Nat.lt_trans h (by decide)

private theorem cm_mul2_lt_2p62 {x : Nat} (h : x < 2 * dimacsBound) : 2 * x < 2 ^ 62 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)

private theorem cm_lt_2p64 {x : Nat} (h : x < 2 ^ 60) : x < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem cm_bv64_add1_ofNat (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) :=
  (BitVec.ofNat_add n 1).symm

private theorem cm_bv64_eq0_of_le0 {x : BitVec 64} (h : x.toNat ≤ 0) : x = 0#64 :=
  BitVec.eq_of_toNat_eq (Nat.le_zero.mp h)

private theorem cm_addr_u64 (base : BitVec 64) {idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn; exact congrArg (base + ·) (Common.bv64_mul4_eq idx).symm

private theorem cm_addr_u8 (base : BitVec 64) {idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx = base + BitVec.ofNat 64 (i8.bytes * n) := by
  subst hn; congr 1
  exact BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt idx.isLt]

private theorem cm_shl1_toNat {n : Nat} (hn : n < 2 ^ 60) :
    (BitVec.ofNat 64 n <<< ((BitVec.signExtend 64 1#32).toNat % 64)).toNat = 2 * n := by
  have h1 : (BitVec.signExtend 64 1#32).toNat % 64 = 1 := rfl
  rw [h1, Common.bv64_shl1_lt63_toNat
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cm_lt_2p64 hn)]
        exact Nat.lt_trans hn (by decide)),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cm_lt_2p64 hn)]

private theorem cm_shl1_or1_toNat {n : Nat} (hn : n < 2 ^ 60) :
    ((BitVec.ofNat 64 n <<< ((BitVec.signExtend 64 1#32).toNat % 64)) ||| 1#64).toNat =
      2 * n + 1 := by
  have h1 : (BitVec.signExtend 64 1#32).toNat % 64 = 1 := rfl
  rw [h1, Common.bv64_shl1_or1_toNat
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cm_lt_2p64 hn)]
        exact Nat.lt_trans hn (by decide)),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cm_lt_2p64 hn)]

private theorem cm_garb_false {ar : List (BitVec 32)} {r : Nat}
    (h : (arenaHdr ar r &&& 0x00080000#32) = 0#32) : arenaClauseGarb ar r = false := by
  unfold arenaClauseGarb; rw [h]; rfl

private theorem cm_modeWatches_dm0 {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wv ws : List (BitVec 32)} (hdm : dm = 0#64) :
    ModeWatchesInv F_cur cv al wl dm ar wv ws = WatchesInv F_cur cv al wl ar wv ws := by
  unfold ModeWatchesInv; rw [ite_eq_left_iff.mpr fun hn => absurd hdm hn]

section Sep
variable {A B C D E F G H I J K R S : Mem 64 → Prop} {m : Mem 64}
private theorem sep_f1 (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h
private theorem sep_u1 (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := (sep_assoc A B C).symm ▸ h
private theorem sep_f2 (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m :=
  sep_assoc B A C ▸ sep_comm A B ▸ h
private theorem sep_u2 (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m :=
  sep_comm B A ▸ (sep_assoc B A C).symm ▸ h
private theorem sep_mono_l (hf : ∀ {y}, A y → B y) (h : (A ⋆ C) m) : (B ⋆ C) m :=
  sep_mono (fun _ hx => hf hx) h
private theorem sep_mono_r' (hf : ∀ {y}, B y → C y) (h : (A ⋆ B) m) : (A ⋆ C) m :=
  sep_mono_r (fun _ hx => hf hx) h
private theorem sep_swap12 (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := sep_f2 (sep_u1 h)

private theorem csep_upd_frame (hF : ∀ y, E y → F y)
    (hm : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ G))))) m) : (A ⋆ B ⋆ C ⋆ D ⋆ F ⋆ G) m :=
  sep_u1 <| sep_u1 <| sep_u1 <| sep_u1 <|
    sep_mono_r' (sep_mono_r' (sep_mono_r' (sep_mono_r' (sep_mono_l fun h => hF _ h)))) hm

private theorem csep_to_callee (hm : (H ⋆ E ⋆ A ⋆ S ⋆ F ⋆ R) m) :
    (H ⋆ A ⋆ F ⋆ (E ⋆ S ⋆ R)) m := by
  have h1 : (H ⋆ (E ⋆ (A ⋆ (S ⋆ (F ⋆ R))))) m := sep_f1 (sep_f1 (sep_f1 (sep_f1 hm)))
  have h2 : (H ⋆ (A ⋆ (E ⋆ (F ⋆ (S ⋆ R))))) m :=
    sep_mono_r' (fun x => sep_swap12 (sep_mono_r' (sep_mono_r' sep_swap12) x)) h1
  have h3 : (H ⋆ (A ⋆ (F ⋆ (E ⋆ (S ⋆ R))))) m := sep_mono_r' (sep_mono_r' sep_swap12) h2
  exact sep_u1 (sep_u1 (sep_mono_r' (sep_mono_r' (sep_mono_r' sep_u1)) h3))

private theorem csep_from_callee (hm : (H ⋆ A ⋆ F ⋆ (E ⋆ S ⋆ R)) m) :
    (H ⋆ E ⋆ A ⋆ S ⋆ F ⋆ R) m := by
  have h1 : (H ⋆ (A ⋆ (F ⋆ (E ⋆ (S ⋆ R))))) m :=
    sep_mono_r' (sep_mono_r' (sep_mono_r' sep_f1)) (sep_f1 (sep_f1 hm))
  have h2 : (H ⋆ (A ⋆ (E ⋆ (F ⋆ (S ⋆ R))))) m := sep_mono_r' (sep_mono_r' sep_swap12) h1
  have h3 : (H ⋆ (E ⋆ (A ⋆ (S ⋆ (F ⋆ R))))) m :=
    sep_mono_r' (fun x => sep_mono_r' (sep_mono_r' sep_swap12) (sep_swap12 x)) h2
  exact sep_u1 (sep_u1 (sep_u1 (sep_u1 h3)))

private theorem csep_to_vars (hm : (H ⋆ A ⋆ F ⋆ (E ⋆ S ⋆ R)) m) :
    (H ⋆ A ⋆ S ⋆ F ⋆ (E ⋆ R)) m := by
  have h1 : (H ⋆ (A ⋆ (F ⋆ (S ⋆ (E ⋆ R))))) m :=
    sep_mono_r' (sep_mono_r' (sep_mono_r' sep_f2)) (sep_f1 (sep_f1 hm))
  exact sep_u1 (sep_u1 (sep_u1 (sep_mono_r' (sep_mono_r' sep_swap12) h1)))

private theorem csep_from_vars (hm : (H ⋆ A ⋆ S ⋆ F ⋆ (E ⋆ R)) m) :
    (H ⋆ A ⋆ F ⋆ (E ⋆ S ⋆ R)) m := by
  have h1 : (H ⋆ (A ⋆ (F ⋆ (S ⋆ (E ⋆ R))))) m :=
    sep_mono_r' (sep_mono_r' sep_swap12) (sep_f1 (sep_f1 (sep_f1 hm)))
  exact sep_u1 (sep_u1 (sep_mono_r' (sep_mono_r' (sep_mono_r' sep_u2)) h1))

private theorem csep_to_flush (hm : (H ⋆ E ⋆ A ⋆ S ⋆ F ⋆ R) m) :
    (H ⋆ E ⋆ A ⋆ F ⋆ (S ⋆ R)) m := by
  have h1 := sep_f1 (sep_f1 (sep_f1 (sep_f1 hm)))
  exact sep_u1 (sep_u1 (sep_u1 (sep_mono_r' (sep_mono_r' (sep_mono_r' sep_swap12)) h1)))

private theorem csep_from_flush (hm : (H ⋆ E ⋆ A ⋆ F ⋆ (S ⋆ R)) m) :
    (H ⋆ E ⋆ A ⋆ S ⋆ F ⋆ R) m := by
  have h1 := sep_f1 (sep_f1 (sep_f1 hm))
  exact sep_u1 (sep_u1 (sep_u1 (sep_u1 (sep_mono_r' (sep_mono_r' (sep_mono_r' sep_swap12)) h1))))

private theorem csep_to_clr_loop (hm : (H ⋆ E ⋆ ((A ⋆ (B ⋆ C)) ⋆ D) ⋆ G ⋆ I ⋆ J) m) :
    (A ⋆ B ⋆ C ⋆ (H ⋆ (E ⋆ D ⋆ G ⋆ I ⋆ J))) m := by
  have h1 : (H ⋆ (E ⋆ ((A ⋆ (B ⋆ C)) ⋆ (D ⋆ (G ⋆ (I ⋆ J)))))) m :=
    sep_mono_r' (sep_mono_r' sep_f1) (sep_f1 (sep_f1 (sep_f1 (sep_f1 hm))))
  have h2 : ((A ⋆ (B ⋆ C)) ⋆ (H ⋆ (E ⋆ (D ⋆ (G ⋆ (I ⋆ J)))))) m :=
    sep_swap12 (sep_mono_r' sep_swap12 h1)
  have h3 : (A ⋆ (B ⋆ (C ⋆ (H ⋆ (E ⋆ D ⋆ G ⋆ I ⋆ J))))) m :=
    sep_mono_r' (sep_mono_r' (sep_mono_r' (sep_mono_r'
      (fun x => sep_u1 (sep_u1 (sep_u1 x)))))) (sep_mono_r' sep_f1 (sep_f1 h2))
  exact sep_u1 (sep_u1 h3)

private theorem csep_clr_to_hdr (hm : (A ⋆ B ⋆ C ⋆ (H ⋆ D)) m) :
    (H ⋆ (A ⋆ B ⋆ C ⋆ D)) m := by
  have h1 : (A ⋆ (B ⋆ (C ⋆ (H ⋆ D)))) m := sep_f1 (sep_f1 hm)
  have h2 : (H ⋆ (A ⋆ (B ⋆ (C ⋆ D)))) m :=
    sep_swap12 (sep_mono_r' (fun x => sep_swap12 (sep_mono_r' sep_swap12 x)) h1)
  exact sep_mono_r' (fun x => sep_u1 (sep_u1 x)) h2

private theorem csep_from_clr_hdr (hm : (H ⋆ (A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ G ⋆ I ⋆ J))) m) :
    (H ⋆ (D ⋆ (A ⋆ (B ⋆ (C ⋆ (E ⋆ (G ⋆ (I ⋆ J)))))))) m := by
  have h1 : (H ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (G ⋆ (I ⋆ J)))))))) m :=
    sep_mono_r' (fun x => sep_mono_r' (sep_mono_r' (sep_mono_r'
      (fun y => sep_f1 (sep_f1 (sep_f1 y))))) (sep_f1 (sep_f1 x))) hm
  exact sep_mono_r' (fun x =>
    sep_swap12 (sep_mono_r' (fun y => sep_swap12 (sep_mono_r' sep_swap12 y)) x)) h1

private theorem csep_emp_in (hm : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ emp ⋆ E) m := by
  have h1 := sep_f1 (sep_f1 (sep_f1 hm))
  have h2 : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (emp ⋆ E))))) m :=
    sep_mono_r' (sep_mono_r' (sep_mono_r' (sep_mono_r' fun y =>
      sep_comm E emp ▸ (sep_emp E).symm ▸ y))) h1
  exact sep_u1 (sep_u1 (sep_u1 (sep_u1 h2)))

private theorem csep_emp_out (hm : (A ⋆ B ⋆ C ⋆ D ⋆ emp ⋆ E) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E) m := by
  have h1 := sep_f1 (sep_f1 (sep_f1 (sep_f1 hm)))
  have h2 : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m :=
    sep_mono_r' (sep_mono_r' (sep_mono_r' (sep_mono_r' fun y =>
      sep_emp E ▸ sep_comm emp E ▸ y))) h1
  exact sep_u1 (sep_u1 (sep_u1 h2))
end Sep

section StepComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {R : Mem 64 → Prop}

private theorem cm_ld_hdr {h : FullHdr} {hp val : BitVec 64} {off : Nat}
    {k : Val i64 → Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <| by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp
    have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1
    exact wp_load_cell64 hm1 hk

private theorem cm_st_hdr {h h' : FullHdr} {hp v0 : BitVec 64} {off : Nat} {v : Arg Val i64}
    {k : Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem cm_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun p =>
      .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))

private theorem cm_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun p =>
      .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (bne_eq_false_iff_eq.mp h))

private theorem cm_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun p =>
      .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))

private theorem cm_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun p =>
      .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
end StepComb

/-! ## 1. Framed Top-Level Contract & Post-Compaction Phase Helpers -/

private def CompactQPost (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hp : BitVec 64) (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
    M6Geom hp ext' → M6ExtW2aRel ext ext' →
    CompactHdrFrame h h' → CompactHdrBounds h' → ArrLensOk h' compactArrs vs' →
    (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
    DenseWatchLargeOk h' vs' →
    ArenaVarsNodup h'.arena_len.toNat vs'.arena →
    LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
    FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
    FrameDecOk h' vs'.frame_dec → h'.dense_mode = 0#64 →
    h'.cur_level.toNat ≤ h.cur_level.toNat → (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
    h'.cur_vars.toNat ≤ h.cur_vars.toNat → h'.fuel.toNat ≤ h.fuel.toNat →
    (r = 20#64 → F0.Unsat) →
    ((vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
      (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) →
    (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' compactArrs vs' ⋆
      swpSchedRegion h' ⋆ F hp h' ⋆ R) m' →
    Q (r, ()) m'

/-- Framed M6 + `ArrSet` (`28` arrays + `swpSchedRegion`) contract for `kissat_compact(h)`. -/
private noncomputable def compactSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) :
    Spec [i64] [i64] :=
  fun a m Q _ =>
    let hp := a.1
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ CompactHdrBounds h ∧
      ArrLensOk h compactArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      FrameDecOk h vs.frame_dec ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h compactArrs vs ⋆
        swpSchedRegion h ⋆ F hp h ⋆ R) m ∧
      CompactQPost F hp h F0 ext vs R Q

private theorem compact_post_root_finish {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactFrameOk F)
    {hp : BitVec 64} {h h9 : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext ext1 : List (BitVec 64)} {vs vs2 vs9 : ArrVals} {R : Mem 64 → Prop}
    {old_cv ncv ast : BitVec 64} {m9 : Mem 64}
    (hmx_lt : h9.max_vars.toNat < 2 * dimacsBound)
    (hac_lt : h9.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h9.wcap.toNat < 2 * dimacsBound)
    (hext_cap : h9.extend_cap.toNat < dimacsBound)
    (hdel_cap : h9.delayed_cap.toNat < dimacsBound)
    (hcv_le_m : h9.cur_vars.toNat ≤ h9.max_vars.toNat)
    (hal_le_c : h9.arena_len.toNat ≤ h9.arena_cap.toNat)
    (hwl_le_c : h9.wlen.toNat ≤ h9.wcap.toNat)
    (hte_le : h9.trail_end.toNat ≤ h9.cur_vars.toNat)
    (hpr_le : h9.propagated.toNat ≤ h9.trail_end.toNat)
    (hinc_eq0 : h9.inconsistent = 0#64) (hdm_eq0 : h9.dense_mode = 0#64)
    (hcv_eq : h9.cur_vars = ncv) (hncv_le_old : ncv.toNat ≤ old_cv.toNat)
    (hncv_le_h : ncv.toNat ≤ h.cur_vars.toNat)
    (hcl_le_h : h9.cur_level.toNat ≤ h.cur_level.toNat)
    (hfu_le : h9.fuel.toNat ≤ h.fuel.toNat)
    (hel_le : h9.extend_len.toNat ≤ h9.extend_cap.toNat)
    (hw2a : M6ExtW2aRel ext ext1) (hm6g : M6Geom hp ext1)
    (hfr9 : CompactHdrFrame h h9) (hlen9 : ArrLensOk h9 compactArrs vs9)
    (hext_u : ExtUnsatSound F0 old_cv.toNat F_cur) (hast_2 : ast = 2#64 → F0.Unsat)
    (hbin9 : CompactUnmapBinsOk ncv.toNat vs2.work_stk2 F_cur old_cv.toNat h9.wlen.toNat
      vs9.watch_vec vs9.watch_stk)
    (har9 : CompactArenaOk ncv.toNat vs2.work_stk2 F_cur h9.arena_len.toNat vs9.arena)
    (htw9 : CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h9 vs9)
    (hll9 : LastLearnedWf h9.arena_len.toNat vs9.arena vs9.last_learned)
    (hfro9 : FirstReducibleOk h9.arena_len.toNat h9.first_reducible vs9.arena)
    (hfd9 : FrameDecOk h9 vs9.frame_dec)
    (hgu9 : (vs9.glue_used[23]?.getD 0#32).toNat ≤ h9.max_vars.toNat + 1)
    (hdom9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0#8 ∨ vs9.values[l]?.getD 0#8 = 1#8 ∨
      vs9.values[l]?.getD 0#8 = 0xFF#8)
    (hneg9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0xFF#8 ↔ vs9.values[l ^^^ 1]?.getD 0#8 = 1#8)
    (hsound9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → (vs9.level[l / 2]?.getD 0#32).toNat = 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit vs2.work_stk2 l]))
    (hm9 : (Eq (h9.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆ ArrSet h9 compactArrs vs9 ⋆
      swpSchedRegion h9 ⋆ F hp h9 ⋆ R) m9)
    (hQ : CompactQPost F hp h F0 ext vs R Q) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var ast, Arg.imm 2, ())⟩ fun p_17 =>
       Expr.jnz (Arg.var p_17.fst)
        (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 1024, ())⟩ fun p =>
         Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 20, ())))
        (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, ())⟩ fun p =>
         Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())))) m9 := by
  have hb9 : CompactHdrBounds h9 :=
    ⟨⟨hmx_lt, hac_lt, hwc_lt, hcv_le_m, hal_le_c, hwl_le_c, hte_le, hpr_le⟩,
     hext_cap, hel_le, hdel_cap⟩
  have hcv_nat : h9.cur_vars.toNat = ncv.toNat := congrArg BitVec.toNat hcv_eq
  have hnd9 : ArenaVarsNodup h9.arena_len.toNat vs9.arena := fun r hr _ => har9.nodup r hr
  have hfr_step : ∀ {h' : FullHdr}, h9.CfgEq h' →
      h'.tmp_len = h9.tmp_len → h'.min_clr_len = h9.min_clr_len →
      h'.delayed_len = h9.delayed_len → h'.d.cur = h9.d.cur → h'.d.val = h9.d.val →
      CompactHdrFrame h h' := fun {h'} hcfg htl hmc hdl hdc hdv =>
    ⟨hfr9.compat.trans (CompactCfgCompat.of_cfgEq hcfg), htl.trans hfr9.tmp_len,
     hmc.trans hfr9.min_clr_len, hdl.trans hfr9.delayed_len, hdc.trans hfr9.d_cur,
     hdv.trans hfr9.d_val⟩
  have hm9f := sep_f1 (sep_f1 (sep_f1 (sep_f1 hm9)))
  refine cm_jnz_eq (fun hast2 => ?_) (fun _ => ?_)
  · let h10 := h9.set_inconsistent 1#64
    refine cm_st_hdr (by decide) (FullHdr.slice_inconsistent h9)
      (FullHdr.set_inconsistent_toBytes h9 1#64) hm9f fun m10 hm10 => head_wp_ret rfl ?_
    have hfr10 := hfr_step (h' := h10) rfl rfl rfl rfl rfl rfl
    have hlen10 : ArrLensOk h10 compactArrs vs9 := arrLensOk_congr_hdr rfl hlen9
    have htw10 : CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h10 vs9 :=
      compactTrailWitness_congr htw9 rfl rfl rfl
    have hw10 := coreWitnessInv_compact_unsat (hast_2 hast2) (h := h10) hbin9 har9 htw10
      hcv_nat hncv_le_old hdm_eq0 hdom9 hneg9
    have hm10' : (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
        ArrSet h10 compactArrs vs9 ⋆ swpSchedRegion h10 ⋆ F hp h10 ⋆ R) m10 := by
      rw [ArrSet.congr_hdr (show h10.CfgEq h9 from rfl)]
      exact csep_upd_frame
        (fun y hy => hF hp h9 h10 y (CompactFrameRel.of_set_inconsistent h9 1#64) hy) hm10
    exact hQ 20#64 h10 ext1 vs9 m10 hm6g hw2a hfr10
      (compactHdrBounds_set_inconsistent hb9) hlen10 ⟨[[]], hw10⟩
      (denseWatchLargeOk_of_unmapBins hbin9 hcv_nat)
      hnd9 hll9 hfro9 hfd9 hdm_eq0 hcl_le_h (Or.inr (Or.inr rfl))
      (hcv_nat.symm ▸ hncv_le_h) hfu_le (fun _ => hast_2 hast2) (fun _ => hgu9) hm10'
  · let h10 := h9.set_oom 1#64
    refine cm_st_hdr (by decide) (FullHdr.slice_oom h9)
      (FullHdr.set_oom_toBytes h9 1#64) hm9f fun m10 hm10 => head_wp_ret rfl ?_
    have hfr10 := hfr_step (h' := h10) rfl rfl rfl rfl rfl rfl
    have hlen10 : ArrLensOk h10 compactArrs vs9 := arrLensOk_congr_hdr rfl hlen9
    have htw10 : CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h10 vs9 :=
      compactTrailWitness_congr htw9 rfl rfl rfl
    have hw10 := coreWitnessInv_compact_build hext_u (h := h10) hbin9 har9 htw10
      hcv_nat hncv_le_old hinc_eq0 hdm_eq0 hdom9 hneg9 hsound9
    have hm10' : (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
        ArrSet h10 compactArrs vs9 ⋆ swpSchedRegion h10 ⋆ F hp h10 ⋆ R) m10 := by
      rw [ArrSet.congr_hdr (show h10.CfgEq h9 from rfl)]
      exact csep_upd_frame
        (fun y hy => hF hp h9 h10 y (CompactFrameRel.of_set_oom h9 1#64) hy) hm10
    exact hQ 0#64 h10 ext1 vs9 m10 hm6g hw2a hfr10 (compactHdrBounds_set_oom hb9) hlen10
      ⟨stateClausesCore h10 vs9, hw10⟩ (denseWatchLargeOk_of_unmapBins hbin9 hcv_nat)
      hnd9 hll9 hfro9 hfd9 hdm_eq0 hcl_le_h (Or.inl rfl)
      (hcv_nat.symm ▸ hncv_le_h) hfu_le (fun h20 => by cases h20) (fun _ => hgu9) hm10'

private theorem compact_post_rewatch {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactFrameOk F)
    (hrw : Γ.Has "kissat_rewatch_arena" (compactRewatchSpecWith F))
    {hp : BitVec 64} {h h9 : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext ext1 : List (BitVec 64)} {vs vs2 vs9 : ArrVals} {R : Mem 64 → Prop}
    {old_cv ncv : BitVec 64} {m9 : Mem 64}
    (hmx_lt : h9.max_vars.toNat < 2 * dimacsBound)
    (hac_lt : h9.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h9.wcap.toNat < 2 * dimacsBound)
    (hext_cap : h9.extend_cap.toNat < dimacsBound)
    (hdel_cap : h9.delayed_cap.toNat < dimacsBound)
    (hcv_le_m : h9.cur_vars.toNat ≤ h9.max_vars.toNat)
    (hal_le_c : h9.arena_len.toNat ≤ h9.arena_cap.toNat)
    (hwl_le_c : h9.wlen.toNat ≤ h9.wcap.toNat)
    (hte_le : h9.trail_end.toNat ≤ h9.cur_vars.toNat)
    (hpr_le : h9.propagated.toNat ≤ h9.trail_end.toNat)
    (hinc_eq0 : h9.inconsistent = 0#64) (hdm_eq0 : h9.dense_mode = 0#64)
    (hcv_eq : h9.cur_vars = ncv) (hncv_le_old : ncv.toNat ≤ old_cv.toNat)
    (hncv_le_h : ncv.toNat ≤ h.cur_vars.toNat)
    (hcl_le_h : h9.cur_level.toNat ≤ h.cur_level.toNat)
    (hfu_le : h9.fuel.toNat ≤ h.fuel.toNat)
    (hel_le : h9.extend_len.toNat ≤ h9.extend_cap.toNat)
    (hw2a : M6ExtW2aRel ext ext1) (hm6g : M6Geom hp ext1)
    (hfr9 : CompactHdrFrame h h9) (hlen9 : ArrLensOk h9 compactArrs vs9)
    (hext_u : ExtUnsatSound F0 old_cv.toNat F_cur)
    (hbin9 : CompactUnmapBinsOk ncv.toNat vs2.work_stk2 F_cur old_cv.toNat h9.wlen.toNat
      vs9.watch_vec vs9.watch_stk)
    (har9 : CompactArenaOk ncv.toNat vs2.work_stk2 F_cur h9.arena_len.toNat vs9.arena)
    (htw9 : CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h9 vs9)
    (hll9 : LastLearnedWf h9.arena_len.toNat vs9.arena vs9.last_learned)
    (hfro9 : FirstReducibleOk h9.arena_len.toNat h9.first_reducible vs9.arena)
    (hfd9 : FrameDecOk h9 vs9.frame_dec)
    (hgu9 : (vs9.glue_used[23]?.getD 0#32).toNat ≤ h9.max_vars.toNat + 1)
    (hdom9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0#8 ∨ vs9.values[l]?.getD 0#8 = 1#8 ∨
      vs9.values[l]?.getD 0#8 = 0xFF#8)
    (hneg9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0xFF#8 ↔ vs9.values[l ^^^ 1]?.getD 0#8 = 1#8)
    (hsound9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → (vs9.level[l / 2]?.getD 0#32).toNat = 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit vs2.work_stk2 l]))
    (hm9 : (Eq (h9.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆ ArrSet h9 compactArrs vs9 ⋆
      swpSchedRegion h9 ⋆ F hp h9 ⋆ R) m9)
    (hQ : CompactQPost F hp h F0 ext vs R Q) :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [.bool]) "kissat_rewatch_arena"
         (Arg.var hp, Arg.var h9.arena_len, ()) fun p_20 =>
       Expr.jnz (Arg.var p_20.fst)
       (Expr.ret (Arg.imm 1, ()))
       (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, ())⟩ fun p =>
        Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())))) m9 := by
  have hcv_nat : h9.cur_vars.toNat = ncv.toNat := congrArg BitVec.toNat hcv_eq
  have hnd9 : ArenaVarsNodup h9.arena_len.toNat vs9.arena := fun r hr _ => har9.nodup r hr
  have hfr_step : ∀ {h' : FullHdr}, h9.CfgEq h' →
      h'.tmp_len = h9.tmp_len → h'.min_clr_len = h9.min_clr_len →
      h'.delayed_len = h9.delayed_len → h'.d.cur = h9.d.cur → h'.d.val = h9.d.val →
      CompactHdrFrame h h' := fun {h'} hcfg htl hmc hdl hdc hdv =>
    ⟨hfr9.compat.trans (CompactCfgCompat.of_cfgEq hcfg), htl.trans hfr9.tmp_len,
     hmc.trans hfr9.min_clr_len, hdl.trans hfr9.delayed_len, hdc.trans hfr9.d_cur,
     hdv.trans hfr9.d_val⟩
  have hw9 := coreWitnessInv_compact_build hext_u hbin9 har9 htw9 hcv_nat hncv_le_old
    hinc_eq0 hdm_eq0 hdom9 hneg9 hsound9
  have hm9_rw := csep_to_callee hm9
  refine wp_call_of_spec _ _ (hrw _ _ _ X ?_)
  have hwb9 : Watch.WatchArenaBounds h9 :=
    ⟨⟨hmx_lt, hwc_lt, hcv_le_m, hwl_le_c⟩, hac_lt, hal_le_c⟩
  refine ⟨h9, stateClausesCore h9 vs9, vs9,
    array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h9 ⋆ R,
    hwb9, hlen9, rfl, hdm_eq0, hnd9,
    fun r hr _ =>
      let hwf := har9.refs_wf r hr
      let h2 := har9.srch_2 r hr
      ⟨h2.symm ▸ Nat.le_refl 2, h2.symm ▸ Nat.lt_of_lt_of_le (by decide : 2 < 3) hwf.2.1⟩,
    denseWatchLargeOk_of_unmapBins hbin9 hcv_nat,
    fun l hl => Proofs.Dense.arenaWatchLargePairs_eq_nil_of_bin
      (compactUnmapBinSliceOk_no_large (hbin9.slices l (hcv_nat ▸ hl))),
    hw9.arena, cm_modeWatches_dm0 hdm_eq0 ▸ hw9.watches,
    fun r hr => ⟨cm_garb_false (har9.no_garb r hr), har9.no_shrk r hr⟩,
    hm9_rw, ?_⟩
  intro ok arena10 wvec10 wstk10 ws10 wlen10 wu10 oom10 m10 h10 vs10
    hwb10 hlen10 har10 hwat10 hperm10 _hhdr10 hsrch10 hdwl10 _hoom0 _hoom1 hm10
  have hfr10 := hfr_step (h' := h10) rfl rfl rfl rfl rfl rfl
  have hnd10 : ArenaVarsNodup h10.arena_len.toNat vs10.arena := fun r hr _ => by
    have hr0 := hperm10.1 ▸ hr
    exact ((hperm10.2 r hr0).2.2.map _).nodup_iff.mpr
      (hnd9 r hr0 (cm_garb_false (har9.no_garb r hr0)))
  have hll10 : LastLearnedWf h10.arena_len.toNat vs10.arena vs10.last_learned := fun i hi =>
    (hll9 i hi).imp id fun hmem => hperm10.1.symm ▸ hmem
  have hfro10 : FirstReducibleOk h10.arena_len.toNat h10.first_reducible vs10.arena :=
    hfro9.imp id fun hmem => hperm10.1.symm ▸ hmem
  have hm10' := csep_from_callee hm10
  have hb10 : CompactHdrBounds h10 :=
    ⟨⟨hwb10.hdr.max_vars_lt, hwb10.arena_cap_lt, hwb10.hdr.wcap_lt,
      hwb10.hdr.cur_vars_le, hwb10.arena_len_le, hwb10.hdr.wlen_le, hte_le, hpr_le⟩,
     hext_cap, hel_le, hdel_cap⟩
  have hwat10' : ModeWatchesInv (stateClausesCore h9 vs9) h10.cur_vars.toNat
      h10.arena_len.toNat h10.wlen.toNat h10.dense_mode vs10.arena
      vs10.watch_vec vs10.watch_stk :=
    (cm_modeWatches_dm0 hdm_eq0).symm ▸ hwat10
  have hw10 : CoreWitnessInv F0 (stateClausesCore h9 vs9) h10 vs10 :=
    coreWitnessInv_rewatch_arena hw9 har10 hwat10' hsrch10 hperm10
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine head_wp_jnz rfl (fun _ => head_wp_ret rfl ?_) (fun _ => ?_)
  · exact hQ 1#64 h10 ext1 vs10 m10 hm6g hw2a hfr10 hb10 hlen10
      ⟨stateClausesCore h9 vs9, hw10⟩ hdwl10 hnd10 hll10 hfro10 hfd9 hdm_eq0 hcl_le_h
      (Or.inr (Or.inl rfl)) (hcv_nat.symm ▸ hncv_le_h) hfu_le
      (fun h20 => by cases h20) (fun _ => hgu9) hm10'
  · let h11 := h10.set_oom 1#64
    refine cm_st_hdr (by decide) (FullHdr.slice_oom h10)
      (FullHdr.set_oom_toBytes h10 1#64) (sep_f1 (sep_f1 (sep_f1 (sep_f1 hm10'))))
      fun m11 hm11 => head_wp_ret rfl ?_
    have hfr11 := hfr_step (h' := h11) rfl rfl rfl rfl rfl rfl
    have hlen11 : ArrLensOk h11 compactArrs vs10 := arrLensOk_congr_hdr rfl hlen10
    have hw11 : CoreWitnessInv F0 (stateClausesCore h9 vs9) h11 vs10 :=
      { hw10 with watches := hw10.watches }
    have hm11' : (Eq (h11.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
        ArrSet h11 compactArrs vs10 ⋆ swpSchedRegion h11 ⋆ F hp h11 ⋆ R) m11 := by
      rw [ArrSet.congr_hdr (show h11.CfgEq h10 from rfl)]
      exact csep_upd_frame
        (fun y hy => hF hp h10 h11 y (CompactFrameRel.of_set_oom h10 1#64) hy) hm11
    exact hQ 0#64 h11 ext1 vs10 m11 hm6g hw2a hfr11 (compactHdrBounds_set_oom hb10)
      hlen11 ⟨stateClausesCore h9 vs9, hw11⟩
      (Proofs.Dense.denseWatchLargeOk_set_oom hdwl10)
      hnd10 hll10 hfro10 hfd9 hdm_eq0 hcl_le_h (Or.inl rfl)
      (hcv_nat.symm ▸ hncv_le_h) hfu_le (fun h20 => by cases h20) (fun _ => hgu9) hm11'

private def compactRootPost (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hp ncv al6 wl6 : BitVec 64) (F_cur : List (List Nat))
    (ext1 : List (BitVec 64)) (h9 : FullHdr) (vs2 vs9 : ArrVals)
    (R : Mem 64 → Prop) (m10 : Mem 64) : Prop :=
  ∃ (h10 : FullHdr) (vs10 : ArrVals),
    h10.CfgEq h9 ∧
    h10.tmp_len = h9.tmp_len ∧ h10.min_clr_len = h9.min_clr_len ∧
    h10.delayed_len = h9.delayed_len ∧ h10.d.cur = h9.d.cur ∧ h10.d.val = h9.d.val ∧
    h10.cur_vars = ncv ∧ h10.arena_len = al6 ∧ h10.wlen = wl6 ∧
    h10.trail_end = 0#64 ∧ h10.propagated = 0#64 ∧ h10.cur_level = 0#64 ∧
    h10.inconsistent = 0#64 ∧ h10.dense_mode = 0#64 ∧
    h10.fuel = h9.fuel ∧ h10.extend_len = h9.extend_len ∧
    h10.first_reducible = h9.first_reducible ∧
    ArrLensOk h10 compactArrs vs10 ∧
    vs10.watch_vec = vs9.watch_vec ∧ vs10.watch_stk = vs9.watch_stk ∧
    vs10.arena = vs9.arena ∧ vs10.last_learned = vs9.last_learned ∧
    vs10.frame_dec = vs9.frame_dec ∧ vs10.frame_trail = vs9.frame_trail ∧
    vs10.glue_used = vs9.glue_used ∧
    (∀ l < 2 * ncv.toNat,
      vs10.values[l]?.getD 0#8 = 0#8 ∨ vs10.values[l]?.getD 0#8 = 1#8 ∨
      vs10.values[l]?.getD 0#8 = 0xFF#8) ∧
    (∀ l < 2 * ncv.toNat,
      vs10.values[l]?.getD 0#8 = 0xFF#8 ↔ vs10.values[l ^^^ 1]?.getD 0#8 = 1#8) ∧
    (∀ l < 2 * ncv.toNat,
      vs10.values[l]?.getD 0#8 = 1#8 →
        (vs10.level[l / 2]?.getD 0#32).toNat = 0 ∧
        vs10.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [compactUnmapLit vs2.work_stk2 l])) ∧
    (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
      ArrSet h10 compactArrs vs10 ⋆ swpSchedRegion h10 ⋆ F hp h10 ⋆ R) m10

private noncomputable def compactClearExitStoresExpr (hp : Val i64) (J : Cont []) :
    Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 160, ())⟩ fun p_26 =>
  Expr.store (t := i64) (Arg.imm 0) (Arg.var p_26.fst)
    (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 144, ())⟩ fun p_27 =>
     Expr.store (t := i64) (Arg.imm 0) (Arg.var p_27.fst)
       (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 152, ())⟩ fun p =>
        Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst) (Expr.jump J ())))

private noncomputable def compactClearLoopExpr (ncv valsP lvlP rsnP : Val i64)
    (after : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js_1 =>
    Blocks.cons (fun p_24 =>
      Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
        (Arg.var p_24.fst, Arg.var ncv, ())⟩ fun p_25 =>
      Expr.jnz (Arg.var p_25.fst)
        (Expr.group (sig := [[]]) (fun _Js =>
          Blocks.cons (fun _p =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var p_24.fst, Arg.imm 1, ())⟩ fun p =>
            Expr.jump Js_1.fst (Arg.var p.fst, ()))
          Blocks.nil) fun Js =>
         Expr.let_ ⟨OpCode.mul i64, (Arg.var p_24.fst, Arg.imm 4, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var lvlP, Arg.var p.fst, ())⟩ fun p =>
         Expr.load i32 (Arg.var p.fst) fun ld_3 =>
         Expr.let_ ⟨OpCode.cmp CmpOp.ugt i32 Ty.bool rfl, (Arg.var ld_3, Arg.imm 0, ())⟩ fun p =>
         Expr.jnz (Arg.var p.fst)
           (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.shl i64, (Arg.var p_24.fst, Arg.var p.fst, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var valsP, Arg.var p.fst, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_26 =>
            Expr.store (Arg.var p_26.fst) (Arg.var p.fst)
              (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.shl i64, (Arg.var p_24.fst, Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.or i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.add i64, (Arg.var valsP, Arg.var p.fst, ())⟩ fun p =>
               Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_27 =>
               Expr.store (Arg.var p_27.fst) (Arg.var p.fst)
                 (Expr.let_ ⟨OpCode.mul i64, (Arg.var p_24.fst, Arg.imm 4, ())⟩ fun p =>
                  Expr.let_ ⟨OpCode.add i64, (Arg.var lvlP, Arg.var p.fst, ())⟩ fun p =>
                  Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
                    (Expr.let_ ⟨OpCode.mul i64, (Arg.var p_24.fst, Arg.imm 4, ())⟩ fun p =>
                     Expr.let_ ⟨OpCode.add i64, (Arg.var rsnP, Arg.var p.fst, ())⟩ fun p =>
                     Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
                       (Expr.jump Js.fst ())))))
           (Expr.jump Js.fst ()))
        after)
    Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private noncomputable def compactPostRootClearExpr (hp ncv : Val i64) (J : Cont []) :
    Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 160, ())⟩ fun p_19 =>
  Expr.load i64 (Arg.var p_19.fst) fun ld =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, (Arg.var ld, Arg.imm 0, ())⟩ fun p_20 =>
  Expr.jnz (Arg.var p_20.fst)
    (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 64, ())⟩ fun p_21 =>
     Expr.load i64 (Arg.var p_21.fst) fun ld =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 80, ())⟩ fun p_22 =>
     Expr.load i64 (Arg.var p_22.fst) fun ld_1 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 88, ())⟩ fun p_23 =>
     Expr.load i64 (Arg.var p_23.fst) fun ld_2 =>
     compactClearLoopExpr ncv ld ld_1 ld_2 (compactClearExitStoresExpr hp J))
    (Expr.jump J ())

private noncomputable def compactPostHeapExpr (hp ast ncv : Val i64) : Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool rfl, (Arg.var ast, Arg.imm 0, ())⟩ fun p_18 =>
  Expr.jnz (Arg.var p_18.fst) (Expr.group (sig := [[]]) (fun _Js =>
    Blocks.cons (fun _p_19 =>
      Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl, (Arg.var ast, Arg.imm 2, ())⟩ fun p_20 =>
      Expr.jnz (Arg.var p_20.fst)
        (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 1024, ())⟩ fun p =>
         Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 20, ())))
        (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, ())⟩ fun p =>
         Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))))
    Blocks.nil) fun Js =>
    compactPostRootClearExpr hp ncv Js.fst)
    (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 48, ())⟩ fun p_19 =>
     Expr.load i64 (Arg.var p_19.fst) fun ld =>
     Expr.call (as := [i64, i64]) (bs := [.bool]) "kissat_rewatch_arena"
       (Arg.var hp, Arg.var ld, ()) fun p_20 =>
     Expr.jnz (Arg.var p_20.fst) (Expr.ret (Arg.imm 1, ()))
       (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, ())⟩ fun p =>
        Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))))

private def CompactClearRestBox (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hp : BitVec 64) (h9 : FullHdr) (ext1 : List (BitVec 64)) (vs9 : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext1 ⋆
    ArrSet h9 (compactArrs.filter (· ∉ [.values, .level, .reason])) vs9 ⋆
    swpSchedRegion h9 ⋆ F hp h9 ⋆ R

private def CompactClearLoopInv
    (ncv valsP lvlP rsnP : BitVec 64)
    (F_cur : List (List Nat)) (inv : List (BitVec 32))
    (vals0 : List (BitVec 8)) (lvl0 rsn0 : List (BitVec 32))
    (R_clr : Mem 64 → Prop) (n : Nat) (mL : Mem 64) : Prop :=
  ∃ (valsL : List (BitVec 8)) (lvlL rsnL : List (BitVec 32)),
    valsL.length = vals0.length ∧ lvlL.length = lvl0.length ∧ rsnL.length = rsn0.length ∧
    (∀ i, n ≤ i → i < ncv.toNat →
      lvlL[i]? = lvl0[i]? ∧ rsnL[i]? = rsn0[i]? ∧
      valsL[2 * i]? = vals0[2 * i]? ∧ valsL[2 * i + 1]? = vals0[2 * i + 1]?) ∧
    (∀ i < n,
      (lvlL[i]?.getD 0#32).toNat = 0 ∧
      ∀ s < 2,
        (valsL[2 * i + s]?.getD 0#8 = 0#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 1#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 0xFF#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 0xFF#8 ↔ valsL[(2 * i + s) ^^^ 1]?.getD 0#8 = 1#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 1#8 →
          rsnL[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit inv (2 * i + s)]))) ∧
    (array (t := i8) valsP valsL ⋆ array (t := i32) lvlP lvlL ⋆
      array (t := i32) rsnP rsnL ⋆ R_clr) mL

private theorem compact_clear_step_tail
    {ncv valsP lvlP rsnP : BitVec 64}
    {F_cur : List (List Nat)} {inv : List (BitVec 32)}
    {vals0 : List (BitVec 8)} {lvl0 rsn0 : List (BitVec 32)} {R_clr : Mem 64 → Prop}
    {n : Nat} {valsL valsN : List (BitVec 8)} {lvlL rsnL lvlN rsnN : List (BitVec 32)}
    {mN : Mem 64}
    (hloL : ∀ i < n,
      (lvlL[i]?.getD 0#32).toNat = 0 ∧
      ∀ s < 2,
        (valsL[2 * i + s]?.getD 0#8 = 0#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 1#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 0xFF#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 0xFF#8 ↔ valsL[(2 * i + s) ^^^ 1]?.getD 0#8 = 1#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 1#8 →
          rsnL[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit inv (2 * i + s)])))
    (hvN : valsN.length = vals0.length) (hlN : lvlN.length = lvl0.length)
    (hrN : rsnN.length = rsn0.length)
    (hhiN : ∀ i, n + 1 ≤ i → i < ncv.toNat →
      lvlN[i]? = lvl0[i]? ∧ rsnN[i]? = rsn0[i]? ∧
      valsN[2 * i]? = vals0[2 * i]? ∧ valsN[2 * i + 1]? = vals0[2 * i + 1]?)
    (hprvN : ∀ i < n,
      lvlN[i]? = lvlL[i]? ∧ rsnN[i]? = rsnL[i]? ∧
      valsN[2 * i]? = valsL[2 * i]? ∧ valsN[2 * i + 1]? = valsL[2 * i + 1]?)
    (hcurN : (lvlN[n]?.getD 0#32).toNat = 0 ∧
      ∀ s < 2,
        (valsN[2 * n + s]?.getD 0#8 = 0#8 ∨
          valsN[2 * n + s]?.getD 0#8 = 1#8 ∨
          valsN[2 * n + s]?.getD 0#8 = 0xFF#8) ∧
        (valsN[2 * n + s]?.getD 0#8 = 0xFF#8 ↔ valsN[(2 * n + s) ^^^ 1]?.getD 0#8 = 1#8) ∧
        (valsN[2 * n + s]?.getD 0#8 = 1#8 →
          rsnN[n]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit inv (2 * n + s)])))
    (hmN : (array (t := i8) valsP valsN ⋆ array (t := i32) lvlP lvlN ⋆
      array (t := i32) rsnP rsnN ⋆ R_clr) mN) :
    CompactClearLoopInv ncv valsP lvlP rsnP F_cur inv vals0 lvl0 rsn0 R_clr (n + 1) mN := by
  refine ⟨valsN, lvlN, rsnN, hvN, hlN, hrN, hhiN, fun i hi => ?_, hmN⟩
  by_cases hlt_i : i < n
  · obtain ⟨hl_eq, hr_eq, hv0_eq, hv1_eq⟩ := hprvN i hlt_i
    have hlo_i := hloL i hlt_i
    refine ⟨by rw [hl_eq]; exact hlo_i.1, fun s hs => ?_⟩
    have hs_i := hlo_i.2 s hs
    rcases cm_s_cases hs with rfl | rfl
    · rw [Nat.add_zero, two_mul_xor1_c] at hs_i ⊢
      rw [hv0_eq, hv1_eq]
      exact ⟨hs_i.1, hs_i.2.1, fun h1v =>
        let h1_res := hs_i.2.2 h1v; ⟨by rw [hr_eq]; exact h1_res.1, h1_res.2⟩⟩
    · rw [two_mul_add1_xor1_c] at hs_i ⊢
      rw [hv0_eq, hv1_eq]
      exact ⟨hs_i.1, hs_i.2.1, fun h1v =>
        let h1_res := hs_i.2.2 h1v; ⟨by rw [hr_eq]; exact h1_res.1, h1_res.2⟩⟩
  · have hieq := cm_eq_of_lt_succ hi hlt_i; subst hieq; exact hcurN

private theorem compact_clear_step_upd
    {mx : Nat} {ncv valsP lvlP rsnP : BitVec 64}
    {F_cur : List (List Nat)} {inv : List (BitVec 32)}
    {vals0 : List (BitVec 8)} {lvl0 rsn0 : List (BitVec 32)} {R_clr : Mem 64 → Prop}
    {n : Nat} {valsL : List (BitVec 8)} {lvlL rsnL : List (BitVec 32)} {m_upd : Mem 64}
    (hvl_len : valsL.length = 2 * mx) (hll_len : lvlL.length = mx) (hst_max : n < mx)
    (hvlL : valsL.length = vals0.length) (hllL : lvlL.length = lvl0.length)
    (hrlL : rsnL.length = rsn0.length)
    (hhiL : ∀ i, n ≤ i → i < ncv.toNat →
      lvlL[i]? = lvl0[i]? ∧ rsnL[i]? = rsn0[i]? ∧
      valsL[2 * i]? = vals0[2 * i]? ∧ valsL[2 * i + 1]? = vals0[2 * i + 1]?)
    (hloL : ∀ i < n,
      (lvlL[i]?.getD 0#32).toNat = 0 ∧
      ∀ s < 2,
        (valsL[2 * i + s]?.getD 0#8 = 0#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 1#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 0xFF#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 0xFF#8 ↔ valsL[(2 * i + s) ^^^ 1]?.getD 0#8 = 1#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 1#8 →
          rsnL[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit inv (2 * i + s)])))
    (hm_upd' : (array (t := i8) valsP ((valsL.set (2 * n) 0#8).set (2 * n + 1) 0#8) ⋆
      array (t := i32) lvlP (lvlL.set n 0#32) ⋆
      array (t := i32) rsnP (rsnL.set n 0xFFFFFFFF#32) ⋆ R_clr) m_upd) :
    CompactClearLoopInv ncv valsP lvlP rsnP F_cur inv vals0 lvl0 rsn0 R_clr (n + 1) m_upd :=
  compact_clear_step_tail hloL
    (by rw [List.length_set, List.length_set, hvlL])
    (by rw [List.length_set, hllL]) (by rw [List.length_set, hrlL])
    (fun i hi1 hi2 => by
      have hne : n ≠ i := Nat.ne_of_lt hi1
      have hhi := hhiL i (Nat.le_of_lt hi1) hi2
      exact ⟨by rw [List.getElem?_set_ne hne]; exact hhi.1,
        by rw [List.getElem?_set_ne hne]; exact hhi.2.1,
        by rw [List.getElem?_set_ne (cm_2mul_ne_add1 i n).symm,
            List.getElem?_set_ne (cm_2mul_ne hne)]; exact hhi.2.2.1,
        by rw [List.getElem?_set_ne (cm_2mul_add1_ne hne),
            List.getElem?_set_ne (cm_2mul_ne_add1 n i)]; exact hhi.2.2.2⟩)
    (fun i hi =>
      let hne : n ≠ i := Nat.ne_of_gt hi
      ⟨List.getElem?_set_ne hne, List.getElem?_set_ne hne,
        (List.getElem?_set_ne (cm_2mul_ne_add1 i n).symm).trans
          (List.getElem?_set_ne (cm_2mul_ne hne)),
        (List.getElem?_set_ne (cm_2mul_add1_ne hne)).trans
          (List.getElem?_set_ne (cm_2mul_ne_add1 n i))⟩)
    ⟨by rw [List.getElem?_set_self (hll_len.symm ▸ hst_max), Option.getD_some]; rfl,
     fun s hs => by
      have hv0 : ((valsL.set (2 * n) 0#8).set (2 * n + 1) 0#8)[2 * n]? = some 0#8 := by
        rw [List.getElem?_set_ne (cm_2mul_ne_add1 n n).symm,
          List.getElem?_set_self (hvl_len.symm ▸ cm_2mul_lt hst_max)]
      have hv1 : ((valsL.set (2 * n) 0#8).set (2 * n + 1) 0#8)[2 * n + 1]? = some 0#8 := by
        rw [List.getElem?_set_self
          (by rw [List.length_set, hvl_len]; exact cm_2mul_add1_lt hst_max)]
      rcases cm_s_cases hs with rfl | rfl
      · simp only [Nat.add_zero, two_mul_xor1_c]
        rw [hv0, hv1, Option.getD_some]
        exact ⟨Or.inl rfl, ⟨(fun h => by cases h), (fun h => by cases h)⟩, (fun h => by cases h)⟩
      · simp only [two_mul_add1_xor1_c]
        rw [hv0, hv1, Option.getD_some]
        exact ⟨Or.inl rfl, ⟨(fun h => by cases h), (fun h => by cases h)⟩, (fun h => by cases h)⟩⟩
    hm_upd'

private theorem compact_clear_step_keep
    {ncv valsP lvlP rsnP : BitVec 64}
    {F_cur : List (List Nat)} {inv : List (BitVec 32)}
    {vals0 : List (BitVec 8)} {lvl0 rsn0 : List (BitVec 32)} {R_clr : Mem 64 → Prop}
    {n : Nat} {valsL : List (BitVec 8)} {lvlL rsnL : List (BitVec 32)} {mL : Mem 64}
    (hst_lt : n < ncv.toNat)
    (hdom9 : ∀ l < 2 * ncv.toNat,
      vals0[l]?.getD 0#8 = 0#8 ∨ vals0[l]?.getD 0#8 = 1#8 ∨ vals0[l]?.getD 0#8 = 0xFF#8)
    (hneg9 : ∀ l < 2 * ncv.toNat,
      vals0[l]?.getD 0#8 = 0xFF#8 ↔ vals0[l ^^^ 1]?.getD 0#8 = 1#8)
    (hrsn0_9 : ∀ l < 2 * ncv.toNat,
      vals0[l]?.getD 0#8 = 1#8 → (lvl0[l / 2]?.getD 0#32).toNat = 0 →
      rsn0[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hsound9 : ∀ l < 2 * ncv.toNat,
      vals0[l]?.getD 0#8 = 1#8 → (lvl0[l / 2]?.getD 0#32).toNat = 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit inv l]))
    (hvlL : valsL.length = vals0.length) (hllL : lvlL.length = lvl0.length)
    (hrlL : rsnL.length = rsn0.length)
    (hhiL : ∀ i, n ≤ i → i < ncv.toNat →
      lvlL[i]? = lvl0[i]? ∧ rsnL[i]? = rsn0[i]? ∧
      valsL[2 * i]? = vals0[2 * i]? ∧ valsL[2 * i + 1]? = vals0[2 * i + 1]?)
    (hloL : ∀ i < n,
      (lvlL[i]?.getD 0#32).toNat = 0 ∧
      ∀ s < 2,
        (valsL[2 * i + s]?.getD 0#8 = 0#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 1#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 0xFF#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 0xFF#8 ↔ valsL[(2 * i + s) ^^^ 1]?.getD 0#8 = 1#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 1#8 →
          rsnL[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit inv (2 * i + s)])))
    (hl0_cur : (lvlL[n]?.getD 0#32).toNat = 0)
    (hmL : (array (t := i8) valsP valsL ⋆ array (t := i32) lvlP lvlL ⋆
      array (t := i32) rsnP rsnL ⋆ R_clr) mL) :
    CompactClearLoopInv ncv valsP lvlP rsnP F_cur inv vals0 lvl0 rsn0 R_clr (n + 1) mL := by
  have hcur_eq := hhiL n (Nat.le_refl _) hst_lt
  exact compact_clear_step_tail hloL hvlL hllL hrlL
    (fun i hi1 hi2 => hhiL i (Nat.le_of_lt hi1) hi2)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩)
    ⟨hl0_cur, fun s hs => by
      have hlt_l := cm_2mul_add_s_lt hst_lt hs
      have hl_9 : (lvl0[n]?.getD 0#32).toNat = 0 := hcur_eq.1 ▸ hl0_cur
      have hdom_l := hdom9 (2 * n + s) hlt_l
      have hneg_l := hneg9 (2 * n + s) hlt_l
      rcases cm_s_cases hs with rfl | rfl
      · simp only [Nat.add_zero, two_mul_xor1_c] at hdom_l hneg_l ⊢
        rw [hcur_eq.2.2.1, hcur_eq.2.2.2]
        refine ⟨hdom_l, hneg_l, fun h1v => ?_⟩
        rw [hcur_eq.2.1]
        have hdn := cm_div2_mul2 n
        exact ⟨hdn ▸ hrsn0_9 (2 * n) (cm_2mul_lt hst_lt) h1v (hdn.symm ▸ hl_9),
          hsound9 (2 * n) (cm_2mul_lt hst_lt) h1v (hdn.symm ▸ hl_9)⟩
      · simp only [two_mul_add1_xor1_c] at hdom_l hneg_l ⊢
        rw [hcur_eq.2.2.1, hcur_eq.2.2.2]
        refine ⟨hdom_l, hneg_l, fun h1v => ?_⟩
        rw [hcur_eq.2.1]
        have hdn := cm_div2_mul2_add1 n
        exact ⟨hdn ▸ hrsn0_9 (2 * n + 1) (cm_2mul_add1_lt hst_lt) h1v (hdn.symm ▸ hl_9),
          hsound9 (2 * n + 1) (cm_2mul_add1_lt hst_lt) h1v (hdn.symm ▸ hl_9)⟩⟩
    hmL

private theorem compact_clear_exit_post
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF_clr : ∀ hp h m, F hp h m →
      F hp (((h.set_cur_level 0#64).set_trail_end 0#64).set_propagated 0#64) m)
    {hp ncv al6 wl6 : BitVec 64} {h9 : FullHdr} {F_cur : List (List Nat)}
    {ext1 : List (BitVec 64)} {vs2 vs9 : ArrVals} {R : Mem 64 → Prop}
    {n : Nat} {valsL : List (BitVec 8)} {lvlL rsnL : List (BitVec 32)} {m10 : Mem 64}
    (hst_eq : n = ncv.toNat) (hinc9 : h9.inconsistent = 0#64) (hdm9 : h9.dense_mode = 0#64)
    (h9_cv : h9.cur_vars = ncv) (h9_al : h9.arena_len = al6) (h9_wl : h9.wlen = wl6)
    (hlen9 : ArrLensOk h9 compactArrs vs9)
    (hvlL : valsL.length = vs9.values.length) (hllL : lvlL.length = vs9.level.length)
    (hrlL : rsnL.length = vs9.reason.length)
    (hloL : ∀ i < n,
      (lvlL[i]?.getD 0#32).toNat = 0 ∧
      ∀ s < 2,
        (valsL[2 * i + s]?.getD 0#8 = 0#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 1#8 ∨
          valsL[2 * i + s]?.getD 0#8 = 0xFF#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 0xFF#8 ↔ valsL[(2 * i + s) ^^^ 1]?.getD 0#8 = 1#8) ∧
        (valsL[2 * i + s]?.getD 0#8 = 1#8 →
          rsnL[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause [compactUnmapLit vs2.work_stk2 (2 * i + s)])))
    (hm10 : (Eq ((((h9.set_cur_level 0#64).set_trail_end 0#64).set_propagated 0#64).toBytes.At hp) ⋆
      (array64 (hp - 2304#64) ext1 ⋆
        (array (t := i8) h9.values valsL ⋆
          (array (t := i32) h9.level lvlL ⋆
            (array (t := i32) h9.reason rsnL ⋆
              (ArrSet h9 (compactArrs.filter (· ∉ [.values, .level, .reason])) vs9 ⋆
                (swpSchedRegion h9 ⋆ (F hp h9 ⋆ R)))))))) m10) :
    compactRootPost F hp ncv al6 wl6 F_cur ext1 h9 vs2 vs9 R m10 := by
  have hsubClr : ([.values, .level, .reason] : List ArrayFieldTag) ⊆ compactArrs := by decide
  let h10 := ((h9.set_cur_level 0#64).set_trail_end 0#64).set_propagated 0#64
  let vsL : ArrVals := { vs9 with values := valsL, level := lvlL, reason := rsnL }
  have hvsL_eq : vsL = ((vs9.set .values valsL).set .level lvlL).set .reason rsnL := rfl
  have hlenL : ArrLensOk h10 compactArrs vsL := hvsL_eq.symm ▸
    arrLensOk_congr_hdr rfl
      (arrLensOk_set (arrLensOk_set (arrLensOk_set hlen9 .values valsL
        (hvlL.trans (hlen9 .values (by decide))))
        .level lvlL (hllL.trans (hlen9 .level (by decide))))
        .reason rsnL (hrlL.trans (hlen9 .reason (by decide))))
  have hm10' : (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
      ArrSet h10 compactArrs vsL ⋆ swpSchedRegion h10 ⋆ F hp h10 ⋆ R) m10 := by
    rw [ArrSet.carve [.values, .level, .reason] hsubClr compactArrs_nodup (by decide)]
    rw [ArrSet.congr_hdr (show h10.CfgEq h9 from rfl),
      ArrSet.congr_hdr (show h10.CfgEq h9 from rfl)]
    rw [← ArrSet.congr_vals (as := compactArrs.filter (· ∉ [.values, .level, .reason]))
      (vs := vsL) (vs' := vs9) (fun a ha => by
        have hna : a ∉ ([.values, .level, .reason] : List ArrayFieldTag) :=
          of_decide_eq_true (List.mem_filter.mp ha).2
        rw [hvsL_eq]
        exact ((arrVals_get_set_ne_of_not_mem_get (b := .reason) hna (by decide) rsnL).trans <|
          (arrVals_get_set_ne_of_not_mem_get (b := .level) hna (by decide) lvlL).trans
          (arrVals_get_set_ne_of_not_mem_get (b := .values) hna (by decide) valsL)).symm)]
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
    change (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
      ((array (t := i8) h9.values valsL ⋆
          (array (t := i32) h9.level lvlL ⋆ array (t := i32) h9.reason rsnL)) ⋆
        ArrSet h9 (compactArrs.filter (· ∉ [.values, .level, .reason])) vs9) ⋆
      swpSchedRegion h9 ⋆ F hp h10 ⋆ R) m10
    have h1 : (Eq (h10.At hp) ⋆ (array64 (hp - 2304#64) ext1 ⋆
        (((array (t := i8) h9.values valsL ⋆
          (array (t := i32) h9.level lvlL ⋆ array (t := i32) h9.reason rsnL)) ⋆
          ArrSet h9 (compactArrs.filter (· ∉ [.values, .level, .reason])) vs9) ⋆
        (swpSchedRegion h9 ⋆ (F hp h9 ⋆ R))))) m10 :=
      sep_mono_r' (sep_mono_r' fun x => sep_u1 (sep_mono_l sep_f1 (sep_u1 (sep_u1 x)))) hm10
    exact csep_upd_frame (hF_clr hp h9) h1
  refine ⟨h10, vsL, rfl, rfl, rfl, rfl, rfl, rfl,
    h9_cv, h9_al, h9_wl, rfl, rfl, rfl, hinc9, hdm9,
    rfl, rfl, rfl, hlenL, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun l hl => ?_, fun l hl => ?_, fun l hl h1v => ?_, hm10'⟩
  · have h0 := ((hloL (l / 2) (hst_eq.symm ▸ cm_div2_lt hl)).2 (l % 2)
      (Nat.mod_lt l (by decide))).1
    rwa [Nat.div_add_mod] at h0
  · have h0 := ((hloL (l / 2) (hst_eq.symm ▸ cm_div2_lt hl)).2 (l % 2)
      (Nat.mod_lt l (by decide))).2.1
    rwa [Nat.div_add_mod] at h0
  · have hdm := Nat.div_add_mod l 2
    have hlv_i := (hloL (l / 2) (hst_eq.symm ▸ cm_div2_lt hl)).1
    have h0 := ((hloL (l / 2) (hst_eq.symm ▸ cm_div2_lt hl)).2 (l % 2)
      (Nat.mod_lt l (by decide))).2.2 (hdm.symm ▸ h1v)
    rw [hdm] at h0; exact ⟨hlv_i, h0.1, h0.2⟩

private theorem compact_clear_exit_stores_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h9 : FullHdr} {R_hdr : Mem 64 → Prop} {mL : Mem 64} {Js_root : Cont []}
    (hmL : (Eq (h9.At hp) ⋆ R_hdr) mL)
    (hJs : ∀ m10,
      (Eq ((((h9.set_cur_level 0#64).set_trail_end 0#64).set_propagated 0#64).toBytes.At hp) ⋆
        R_hdr) m10 → Js_root () m10) :
    wp Γ Q X (compactClearExitStoresExpr hp Js_root) mL := by
  unfold compactClearExitStoresExpr
  refine cm_st_hdr (by decide) (FullHdr.slice_cur_level h9)
      (FullHdr.set_cur_level_toBytes h9 0#64) hmL fun m1 hm1 =>
    cm_st_hdr (by decide) (FullHdr.slice_trail_end (h9.set_cur_level 0#64))
      (FullHdr.set_trail_end_toBytes (h9.set_cur_level 0#64) 0#64) hm1 fun m2 hm2 =>
    cm_st_hdr (by decide) (FullHdr.slice_propagated ((h9.set_cur_level 0#64).set_trail_end 0#64))
      (FullHdr.set_propagated_toBytes ((h9.set_cur_level 0#64).set_trail_end 0#64) 0#64) hm2
      fun m3 hm3 => head_wp_jump rfl rfl (hJs m3 hm3)

private theorem compact_clear_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mx : Nat} {ncv valsP lvlP rsnP : BitVec 64}
    {F_cur : List (List Nat)} {inv : List (BitVec 32)}
    {vals0 : List (BitVec 8)} {lvl0 rsn0 : List (BitVec 32)}
    {R_clr : Mem 64 → Prop} {m9 : Mem 64} {after : Expr Val Cont [i64]}
    (hmx : mx < 2 * dimacsBound) (hncv_max : ncv.toNat ≤ mx)
    (hv0 : vals0.length = 2 * mx) (hl0 : lvl0.length = mx) (hr0 : rsn0.length = mx)
    (hdom9 : ∀ l < 2 * ncv.toNat,
      vals0[l]?.getD 0#8 = 0#8 ∨ vals0[l]?.getD 0#8 = 1#8 ∨ vals0[l]?.getD 0#8 = 0xFF#8)
    (hneg9 : ∀ l < 2 * ncv.toNat,
      vals0[l]?.getD 0#8 = 0xFF#8 ↔ vals0[l ^^^ 1]?.getD 0#8 = 1#8)
    (hrsn0_9 : ∀ l < 2 * ncv.toNat,
      vals0[l]?.getD 0#8 = 1#8 → (lvl0[l / 2]?.getD 0#32).toNat = 0 →
      rsn0[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hsound9 : ∀ l < 2 * ncv.toNat,
      vals0[l]?.getD 0#8 = 1#8 → (lvl0[l / 2]?.getD 0#32).toNat = 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit inv l]))
    (hm9 : (array (t := i8) valsP vals0 ⋆ array (t := i32) lvlP lvl0 ⋆
      array (t := i32) rsnP rsn0 ⋆ R_clr) m9)
    (hAfter : ∀ (n : Nat) (valsL : List (BitVec 8)) (lvlL rsnL : List (BitVec 32)) (mL : Mem 64),
      n = ncv.toNat →
      valsL.length = vals0.length → lvlL.length = lvl0.length → rsnL.length = rsn0.length →
      (∀ i < n,
        (lvlL[i]?.getD 0#32).toNat = 0 ∧
        ∀ s < 2,
          (valsL[2 * i + s]?.getD 0#8 = 0#8 ∨
            valsL[2 * i + s]?.getD 0#8 = 1#8 ∨
            valsL[2 * i + s]?.getD 0#8 = 0xFF#8) ∧
          (valsL[2 * i + s]?.getD 0#8 = 0xFF#8 ↔ valsL[(2 * i + s) ^^^ 1]?.getD 0#8 = 1#8) ∧
          (valsL[2 * i + s]?.getD 0#8 = 1#8 →
            rsnL[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
            (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit inv (2 * i + s)]))) →
      (array (t := i8) valsP valsL ⋆ array (t := i32) lvlP lvlL ⋆
        array (t := i32) rsnP rsnL ⋆ R_clr) mL →
      wp Γ Q X after mL) :
    wp Γ Q X (compactClearLoopExpr ncv valsP lvlP rsnP after) m9 := by
  have hncv_60 : ncv.toNat < 2 ^ 60 := cm_lt_2p60 (Nat.lt_of_le_of_lt hncv_max hmx)
  unfold compactClearLoopExpr
  let ClearInv : { n : Nat // n ≤ ncv.toNat } → Mem 64 → Prop :=
    fun st mL => CompactClearLoopInv ncv valsP lvlP rsnP F_cur inv vals0 lvl0 rsn0 R_clr st.1 mL
  refine wp_while_state (ts := [i64])
    (fun st : { n : Nat // n ≤ ncv.toNat } => (BitVec.ofNat 64 st.1, ()))
    (fun st => ncv.toNat - st.1) ClearInv
    (fun _ hJ_lp => head_wp_jump rfl rfl (hJ_lp ⟨0, Nat.zero_le _⟩ m9
      ⟨vals0, lvl0, rsn0, rfl, rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩,
       fun _ h0 => absurd h0 (Nat.not_lt_zero _), hm9⟩)) ?_
  intro J_lp st mL ⟨valsL, lvlL, rsnL, hvlL, hllL, hrlL, hhiL, hloL, hmL⟩ ih
  dsimp only; rw [Blocks.get_here]; dsimp only
  have hst_60 : st.1 < 2 ^ 60 := Nat.lt_of_le_of_lt st.2 hncv_60
  have hst_mod : (BitVec.ofNat 64 st.1).toNat = st.1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cm_lt_2p64 hst_60)]
  refine cm_jnz_ult (fun hst_lt_bv => ?_) fun hst_ge_bv => ?_
  · have hst_lt : st.1 < ncv.toNat := hst_mod ▸ hst_lt_bv
    have hst_next_le : st.1 + 1 ≤ ncv.toNat := Nat.succ_le_of_lt hst_lt
    refine wp_join0 (fun m_next => ClearInv ⟨st.1 + 1, hst_next_le⟩ m_next)
      (fun _ m_next hm_next => by
        rw [Blocks.get_here]
        refine head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
        change J_lp (BitVec.ofNat 64 st.1 + 1#64, ()) m_next
        rw [cm_bv64_add1_ofNat st.1]
        exact ih ⟨st.1 + 1, hst_next_le⟩ m_next (cm_sub_step hst_lt) hm_next)
      (fun _ hJs_step => ?_)
    have hst_max : st.1 < mx := Nat.lt_of_lt_of_le hst_lt hncv_max
    have hvl_len : valsL.length = 2 * mx := hvlL.trans hv0
    have hll_len : lvlL.length = mx := hllL.trans hl0
    have hrl_len : rsnL.length = mx := hrlL.trans hr0
    have hst_lvl : st.1 < lvlL.length := hll_len.symm ▸ hst_max
    have hst_rsn : st.1 < rsnL.length := hrl_len.symm ▸ hst_max
    have h2n_lt : 2 * st.1 < valsL.length := hvl_len.symm ▸ cm_2mul_lt hst_max
    have h2n1_lt : 2 * st.1 + 1 < (valsL.set (2 * st.1) 0#8).length := by
      rw [List.length_set, hvl_len]; exact cm_2mul_add1_lt hst_max
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      wp_load_array (t := i32) (by decide) (cm_addr_u64 lvlP hst_mod) hst_lvl
        (sep_f2 (sep_f1 hmL)) <|
      cm_jnz_ugt (fun _ => ?_) fun hlv_le0 => ?_
    · refine head_wp_sext rfl (by decide) <| head_wp_shl rfl rfl <| head_wp_add rfl rfl <|
        head_wp_trunc rfl (by decide) <|
        wp_store_array (t := i8) (by decide) (cm_addr_u8 valsP (cm_shl1_toNat hst_60))
          h2n_lt (sep_f1 (sep_f1 hmL)) fun m1 hm1 =>
        head_wp_sext rfl (by decide) <| head_wp_shl rfl rfl <| head_wp_or rfl rfl <|
        head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
        wp_store_array (t := i8) (by decide) (cm_addr_u8 valsP (cm_shl1_or1_toNat hst_60))
          h2n1_lt hm1 fun m2 hm2 =>
        head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        wp_store_array (t := i32) (by decide) (cm_addr_u64 lvlP hst_mod) hst_lvl
          (sep_f2 (sep_u1 hm2)) fun m3 hm3 =>
        head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        wp_store_array (t := i32) (by decide) (cm_addr_u64 rsnP hst_mod) hst_rsn
          (sep_swap12 (sep_mono_r' sep_swap12 (sep_swap12 hm3))) fun m4 hm4 =>
        head_wp_jump rfl rfl <| hJs_step m4 ?_
      have hm_upd' : (array (t := i8) valsP ((valsL.set (2 * st.1) 0#8).set (2 * st.1 + 1) 0#8) ⋆
          array (t := i32) lvlP (lvlL.set st.1 0#32) ⋆
          array (t := i32) rsnP (rsnL.set st.1 0xFFFFFFFF#32) ⋆ R_clr) m4 :=
        sep_u1 (sep_u1 (sep_mono_r' sep_swap12 (sep_swap12 hm4)))
      exact compact_clear_step_upd hvl_len hll_len hst_max hvlL hllL hrlL hhiL hloL hm_upd'
    · have hl0_cur : (lvlL[st.1]?.getD 0#32).toNat = 0 := by
        rw [List.getElem?_eq_getElem hst_lvl, Option.getD_some]
        exact Nat.le_zero.mp hlv_le0
      exact head_wp_jump rfl rfl <| hJs_step mL
        (compact_clear_step_keep hst_lt hdom9 hneg9 hrsn0_9 hsound9
          hvlL hllL hrlL hhiL hloL hl0_cur hmL)
  · have hst_eq : st.1 = ncv.toNat := Nat.le_antisymm st.2 (hst_mod ▸ hst_ge_bv)
    exact hAfter st.1 valsL lvlL rsnL mL hst_eq hvlL hllL hrlL hloL hmL

private theorem compact_post_heap_clear_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF_clr : ∀ hp h m, F hp h m →
      F hp (((h.set_cur_level 0#64).set_trail_end 0#64).set_propagated 0#64) m)
    {hp ncv al6 wl6 : BitVec 64} {h9 : FullHdr} {F_cur : List (List Nat)}
    {ext1 : List (BitVec 64)} {vs2 vs9 : ArrVals} {R : Mem 64 → Prop} {m9 : Mem 64}
    {Js_root : Cont []}
    (hmx_9 : h9.max_vars.toNat < 2 * dimacsBound)
    (hncv_max9 : h9.cur_vars.toNat ≤ h9.max_vars.toNat)
    (hinc9 : h9.inconsistent = 0#64) (hdm9 : h9.dense_mode = 0#64)
    (h9_cv : h9.cur_vars = ncv) (h9_al : h9.arena_len = al6) (h9_wl : h9.wlen = wl6)
    (hlen9 : ArrLensOk h9 compactArrs vs9)
    (hdom9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0#8 ∨ vs9.values[l]?.getD 0#8 = 1#8 ∨
      vs9.values[l]?.getD 0#8 = 0xFF#8)
    (hneg9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0xFF#8 ↔ vs9.values[l ^^^ 1]?.getD 0#8 = 1#8)
    (hlvl_le9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → (vs9.level[l / 2]?.getD 0#32).toNat ≤ h9.cur_level.toNat)
    (hrsn0_9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → (vs9.level[l / 2]?.getD 0#32).toNat = 0 →
      vs9.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hsound9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → (vs9.level[l / 2]?.getD 0#32).toNat = 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit vs2.work_stk2 l]))
    (h9_cl0 : h9.cur_level = 0#64 → h9.trail_end = 0#64 ∧ h9.propagated = 0#64)
    (hm9' : (Eq (h9.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆ ArrSet h9 compactArrs vs9 ⋆
      swpSchedRegion h9 ⋆ F hp h9 ⋆ R) m9)
    (hJs_root : ∀ m10, compactRootPost F hp ncv al6 wl6 F_cur ext1 h9 vs2 vs9 R m10 →
      Js_root () m10) :
    wp Γ Q X (compactPostRootClearExpr hp ncv Js_root) m9 := by
  have hsubClr : ([.values, .level, .reason] : List ArrayFieldTag) ⊆ compactArrs := by decide
  have hm9f := sep_f1 (sep_f1 (sep_f1 (sep_f1 hm9')))
  unfold compactPostRootClearExpr
  refine cm_ld_hdr (by decide) (FullHdr.slice_cur_level h9) hm9f <|
    cm_jnz_ugt (fun _ => ?_) fun hcl_le0 => ?_
  · refine cm_ld_hdr (by decide) (FullHdr.slice_values h9) hm9f <|
      cm_ld_hdr (by decide) (FullHdr.slice_level h9) hm9f <|
      cm_ld_hdr (by decide) (FullHdr.slice_reason h9) hm9f ?_
    have hm9_clr : (array (t := i8) h9.values vs9.values ⋆
        array (t := i32) h9.level vs9.level ⋆ array (t := i32) h9.reason vs9.reason ⋆
        (Eq (h9.At hp) ⋆ CompactClearRestBox F hp h9 ext1 vs9 R)) m9 := by
      have hm9c := hm9'
      rw [ArrSet.carve [.values, .level, .reason] hsubClr compactArrs_nodup (by decide)] at hm9c
      simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm9c
      unfold CompactClearRestBox
      exact csep_to_clr_loop hm9c
    refine compact_clear_loop_wp hmx_9 (h9_cv ▸ hncv_max9)
      (hlen9 .values (by decide)) (hlen9 .level (by decide)) (hlen9 .reason (by decide))
      hdom9 hneg9 hrsn0_9 hsound9 hm9_clr
      fun n valsL lvlL rsnL mL hst_eq hvlL hllL hrlL hloL hmL => ?_
    refine compact_clear_exit_stores_wp (csep_clr_to_hdr hmL) fun m10 hm10 => ?_
    unfold CompactClearRestBox at hm10
    exact hJs_root m10 (compact_clear_exit_post hF_clr hst_eq hinc9 hdm9 h9_cv h9_al h9_wl
      hlen9 hvlL hllL hrlL hloL (csep_from_clr_hdr hm10))
  · have hcl0_9 : h9.cur_level = 0#64 := cm_bv64_eq0_of_le0 hcl_le0
    have ⟨hte0, hpr0⟩ := h9_cl0 hcl0_9
    refine head_wp_jump rfl rfl (hJs_root m9 ⟨h9, vs9, rfl, rfl, rfl, rfl, rfl, rfl,
      h9_cv, h9_al, h9_wl, hte0, hpr0, hcl0_9, hinc9,
      hdm9, rfl, rfl, rfl, hlen9, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdom9, hneg9, ?_, hm9'⟩)
    intro l hl h1v
    have hlv0 : (vs9.level[l / 2]?.getD 0#32).toNat = 0 :=
      Nat.le_zero.mp (by have h := hlvl_le9 l hl h1v; rw [hcl0_9] at h; exact h)
    exact ⟨hlv0, hrsn0_9 l hl h1v hlv0, hsound9 l hl h1v hlv0⟩

private theorem compact_post_heap {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hcal : CompactCallees Γ F)
    {hp ast ncv old_cv al6 wl6 : BitVec 64} {h h9 : FullHdr}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext ext1 : List (BitVec 64)} {vs vs2 vs9 : ArrVals} {R : Mem 64 → Prop} {m9 : Mem 64}
    (hmx_9 : h9.max_vars.toNat < 2 * dimacsBound)
    (hac_9 : h9.arena_cap.toNat < 2 * dimacsBound)
    (hwc_9 : h9.wcap.toNat < 2 * dimacsBound)
    (hext_cap9 : h9.extend_cap.toNat < dimacsBound)
    (hdel_cap9 : h9.delayed_cap.toNat < dimacsBound)
    (hncv_max9 : h9.cur_vars.toNat ≤ h9.max_vars.toNat)
    (hal_le9 : h9.arena_len.toNat ≤ h9.arena_cap.toNat)
    (hwl_le9 : h9.wlen.toNat ≤ h9.wcap.toNat)
    (hte9_le : h9.trail_end.toNat ≤ h9.cur_vars.toNat)
    (hpr9_le : h9.propagated.toNat ≤ h9.trail_end.toNat)
    (hinc9 : h9.inconsistent = 0#64) (hdm9 : h9.dense_mode = 0#64)
    (h9_cv : h9.cur_vars = ncv) (h9_al : h9.arena_len = al6) (h9_wl : h9.wlen = wl6)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (hncv_h : ncv.toNat ≤ h.cur_vars.toNat)
    (hcl9_le : h9.cur_level.toNat ≤ h.cur_level.toNat)
    (hfu9 : h9.fuel.toNat ≤ h.fuel.toNat)
    (hel9 : h9.extend_len.toNat ≤ h9.extend_cap.toNat)
    (hw2a_1 : M6ExtW2aRel ext ext1) (hm6_1 : M6Geom hp ext1)
    (hfr9 : CompactHdrFrame h h9) (hlen9 : ArrLensOk h9 compactArrs vs9)
    (hext_sound : ExtUnsatSound F0 old_cv.toNat F_cur)
    (hunsat2 : ast = 2#64 → F0.Unsat)
    (hbin9 : CompactUnmapBinsOk ncv.toNat vs2.work_stk2 F_cur old_cv.toNat h9.wlen.toNat
      vs9.watch_vec vs9.watch_stk)
    (har9 : CompactArenaOk ncv.toNat vs2.work_stk2 F_cur h9.arena_len.toNat vs9.arena)
    (hast0_9 : ast = 0#64 → CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h9 vs9)
    (hll9 : LastLearnedWf h9.arena_len.toNat vs9.arena vs9.last_learned)
    (hfro9 : FirstReducibleOk h9.arena_len.toNat h9.first_reducible vs9.arena)
    (hfd9 : FrameDecOk h9 vs9.frame_dec)
    (hgu9 : (vs9.glue_used[23]?.getD 0#32).toNat ≤ h9.max_vars.toNat + 1)
    (hdom9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0#8 ∨ vs9.values[l]?.getD 0#8 = 1#8 ∨
      vs9.values[l]?.getD 0#8 = 0xFF#8)
    (hneg9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 0xFF#8 ↔ vs9.values[l ^^^ 1]?.getD 0#8 = 1#8)
    (hlvl_le9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → (vs9.level[l / 2]?.getD 0#32).toNat ≤ h9.cur_level.toNat)
    (hrsn0_9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → (vs9.level[l / 2]?.getD 0#32).toNat = 0 →
      vs9.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hsound9 : ∀ l < 2 * ncv.toNat,
      vs9.values[l]?.getD 0#8 = 1#8 → (vs9.level[l / 2]?.getD 0#32).toNat = 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit vs2.work_stk2 l]))
    (hft9_0 : (vs9.frame_trail[0]?.getD 0#32).toNat = 0)
    (h9_cl0 : h9.cur_level = 0#64 → h9.trail_end = 0#64 ∧ h9.propagated = 0#64)
    (hm9' : (Eq (h9.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆ ArrSet h9 compactArrs vs9 ⋆
      swpSchedRegion h9 ⋆ F hp h9 ⋆ R) m9)
    (hQ : CompactQPost F hp h F0 ext vs R Q) :
    wp Γ Q X (compactPostHeapExpr hp ast ncv) m9 := by
  unfold compactPostHeapExpr
  refine cm_jnz_ne (fun _ => ?_) fun hast0 => ?_
  · refine wp_join0 (compactRootPost F hp ncv al6 wl6 F_cur ext1 h9 vs2 vs9 R) ?_ ?_
    · rintro _ m10 ⟨h10, vs10, h10_cfg, h10_tl, h10_mc, h10_dl, h10_dc, h10_dv,
        h10_cv, h10_al, h10_wl, h10_te, h10_pr, h10_cl, h10_inc, h10_dm,
        h10_fu, h10_el, h10_fr, hlen10, hwv10, hws10, har10, hll10, hfd10, hft10, hgu10,
        hdom10, hneg10, hroot10, hm10⟩
      rw [Blocks.get_here]
      have hcmp910 : CompactCfgCompat h9 h10 := CompactCfgCompat.of_cfgEq h10_cfg.symm
      have hfr10 : CompactHdrFrame h h10 :=
        hfr9.trans ⟨hcmp910, h10_tl, h10_mc, h10_dl, h10_dc, h10_dv⟩
      have htw10 : CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h10 vs10 :=
        compactTrailWitness_of_root h10_te h10_cl (hft10 ▸ hft9_0)
          (fun l hl h1v => (hroot10 l hl h1v).1) (fun l hl h1v => (hroot10 l hl h1v).2.1)
      exact compact_post_root_finish hcal.frame (h := h) (h9 := h10)
        (vs := vs) (vs2 := vs2) (vs9 := vs10)
        (hcmp910.max_vars_eq ▸ hmx_9) (hcmp910.arena_cap_eq ▸ hac_9)
        (hcmp910.wcap_eq ▸ hwc_9) (hcmp910.extend_cap_eq ▸ hext_cap9)
        (hcmp910.delayed_cap_eq ▸ hdel_cap9)
        (by rw [h10_cv, hcmp910.max_vars_eq, ← h9_cv]; exact hncv_max9)
        (by rw [h10_al, hcmp910.arena_cap_eq, ← h9_al]; exact hal_le9)
        (by rw [h10_wl, hcmp910.wcap_eq, ← h9_wl]; exact hwl_le9)
        (by rw [h10_te]; exact Nat.zero_le _)
        (by rw [h10_te, h10_pr]; exact Nat.le_refl _)
        h10_inc h10_dm h10_cv hncv_le hncv_h (by rw [h10_cl]; exact Nat.zero_le _)
        (h10_fu ▸ hfu9) (by rw [h10_el, hcmp910.extend_cap_eq]; exact hel9)
        hw2a_1 hm6_1 hfr10 hlen10 hext_sound hunsat2
        (by rw [hwv10, hws10, h10_wl, ← h9_wl]; exact hbin9)
        (by rw [har10, h10_al, ← h9_al]; exact har9)
        htw10 (by rw [har10, hll10, h10_al, ← h9_al]; exact hll9)
        (by rw [har10, h10_fr, h10_al, ← h9_al]; exact hfro9)
        (fun L h1L hL => absurd (Nat.le_trans h1L (h10_cl ▸ hL)) (by decide))
        (by rw [hgu10, hcmp910.max_vars_eq]; exact hgu9)
        hdom10 hneg10 (fun l hl h1v _ => (hroot10 l hl h1v).2.2) hm10 hQ
    · intro Js_root hJs_root
      exact compact_post_heap_clear_wp hcal.frame_clr hmx_9 hncv_max9 hinc9 hdm9
        h9_cv h9_al h9_wl hlen9 hdom9 hneg9 hlvl_le9 hrsn0_9 hsound9 h9_cl0 hm9' hJs_root
  · refine cm_ld_hdr (by decide) (FullHdr.slice_arena_len h9)
      (sep_f1 (sep_f1 (sep_f1 (sep_f1 hm9')))) ?_
    exact compact_post_rewatch hcal.frame hcal.rewatch
      (h := h) (h9 := h9) (vs := vs) (vs2 := vs2) (vs9 := vs9)
      hmx_9 hac_9 hwc_9 hext_cap9 hdel_cap9 hncv_max9 hal_le9 hwl_le9
      hte9_le hpr9_le hinc9 hdm9 h9_cv hncv_le hncv_h hcl9_le hfu9 hel9
      hw2a_1 hm6_1 hfr9 hlen9 hext_sound hbin9 har9 (hast0_9 hast0)
      hll9 hfro9 hfd9 hgu9 hdom9 hneg9 hsound9 hm9' hQ

private noncomputable def compactPostQueueExpr (hp ast ncv : Val i64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64]) (bs := []) "kissat_compact_queue"
    (Arg.var hp, Arg.var ncv, ()) fun _p_16 =>
  Expr.call (as := [i64, i64]) (bs := []) "kissat_compact_heap"
    (Arg.var hp, Arg.var ncv, ()) fun _p_17 =>
  compactPostHeapExpr hp ast ncv

private noncomputable def compactPostVarsExpr (hp old_cv ast ncv : Val i64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64]) (bs := []) "kissat_compact_variables"
    (Arg.var hp, Arg.var old_cv, Arg.var ncv, ()) fun _p_15 =>
  compactPostQueueExpr hp ast ncv

private theorem compact_post_queue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hcal : CompactCallees Γ F)
    {hp ast ncv old_cv al6 wl6 : BitVec 64} {h h7 : FullHdr}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext ext1 : List (BitVec 64)} {vs vs2 vs7 : ArrVals} {R : Mem 64 → Prop} {m7 : Mem 64}
    (hmx_7 : h7.max_vars.toNat < 2 * dimacsBound)
    (hac_7 : h7.arena_cap.toNat < 2 * dimacsBound)
    (hwc_7 : h7.wcap.toNat < 2 * dimacsBound)
    (hext_cap7 : h7.extend_cap.toNat < dimacsBound)
    (hdel_cap7 : h7.delayed_cap.toNat < dimacsBound)
    (hncv_max7 : ncv.toNat ≤ h7.max_vars.toNat)
    (hal_le7 : al6.toNat ≤ h7.arena_cap.toNat) (hwl_le7 : wl6.toNat ≤ h7.wcap.toNat)
    (hte7_le : h7.trail_end.toNat ≤ h7.cur_vars.toNat)
    (hpr7_le : h7.propagated.toNat ≤ h7.trail_end.toNat)
    (hinc7 : h7.inconsistent = 0#64) (hdm7 : h7.dense_mode = 0#64)
    (h7_cv : h7.cur_vars = ncv) (h7_al : h7.arena_len = al6) (h7_wl : h7.wlen = wl6)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (hncv_h : ncv.toNat ≤ h.cur_vars.toNat)
    (hcl7_le : h7.cur_level.toNat ≤ h.cur_level.toNat)
    (hfu7 : h7.fuel.toNat ≤ h.fuel.toNat) (hel7 : h7.extend_len.toNat ≤ h7.extend_cap.toNat)
    (hw2a_1 : M6ExtW2aRel ext ext1) (hm6_1 : M6Geom hp ext1)
    (hfr7 : CompactHdrFrame h h7) (hlen7 : ArrLensOk h7 compactArrs vs7)
    (hext_sound : ExtUnsatSound F0 old_cv.toNat F_cur)
    (hunsat2 : ast = 2#64 → F0.Unsat)
    (hbin7 : CompactUnmapBinsOk ncv.toNat vs2.work_stk2 F_cur old_cv.toNat wl6.toNat
      vs7.watch_vec vs7.watch_stk)
    (har7 : CompactArenaOk ncv.toNat vs2.work_stk2 F_cur al6.toNat vs7.arena)
    (hast0_7 : ast = 0#64 → CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h7 vs7)
    (hll7 : LastLearnedWf al6.toNat vs7.arena vs7.last_learned)
    (hfro7 : FirstReducibleOk al6.toNat h7.first_reducible vs7.arena)
    (hfd7_new : FrameDecOk h7 vs7.frame_dec)
    (hgu7 : (vs7.glue_used[23]?.getD 0#32).toNat ≤ h7.max_vars.toNat + 1)
    (hdom7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 0#8 ∨ vs7.values[l]?.getD 0#8 = 1#8 ∨
      vs7.values[l]?.getD 0#8 = 0xFF#8)
    (hneg7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 0xFF#8 ↔ vs7.values[l ^^^ 1]?.getD 0#8 = 1#8)
    (hlvl_le7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 1#8 → (vs7.level[l / 2]?.getD 0#32).toNat ≤ h7.cur_level.toNat)
    (hrsn0_7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 1#8 → (vs7.level[l / 2]?.getD 0#32).toNat = 0 →
      vs7.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hsound7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 1#8 → (vs7.level[l / 2]?.getD 0#32).toNat = 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [compactUnmapLit vs2.work_stk2 l]))
    (hft7_0 : (vs7.frame_trail[0]?.getD 0#32).toNat = 0)
    (h7_cl0 : h7.cur_level = 0#64 → h7.trail_end = 0#64 ∧ h7.propagated = 0#64)
    (hm7' : (Eq (h7.At hp) ⋆ ArrSet h7 compactArrs vs7 ⋆ F hp h7 ⋆
      (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h7 ⋆ R)) m7)
    (hQ : CompactQPost F hp h F0 ext vs R Q) :
    wp Γ Q X (compactPostQueueExpr hp ast ncv) m7 := by
  unfold compactPostQueueExpr
  have hq_ok7 : CompactQueueOk ncv vs7.q_stamp vs7.q_prev vs7.q_next vs7.wsort vs7.flags :=
    ⟨cm_lt_u32 (Nat.lt_of_le_of_lt hncv_max7 hmx_7),
     (hlen7 .q_stamp (by decide)).symm ▸ hncv_max7,
     (hlen7 .q_prev (by decide)).symm ▸ hncv_max7,
     (hlen7 .q_next (by decide)).symm ▸ hncv_max7,
     (hlen7 .wsort (by decide)).symm ▸
       Nat.le_trans hncv_max7 (Nat.le_mul_of_pos_left _ (by decide)),
     (hlen7 .flags (by decide)).symm ▸ hncv_max7⟩
  have hncv_le_q : ncv.toNat ≤ h7.cur_vars.toNat := h7_cv ▸ Nat.le_refl _
  refine wp_call_of_spec _ _ (hcal.queue _ _ _ X ?_)
  refine ⟨h7, vs7, array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h7 ⋆ R,
    hncv_le_q, hq_ok7, hlen7, hm7',
    fun qf8 ql8 qsi8 qss8 qcs8 qs8 qp8 qn8 ws8 m8 hqs8 hqp8 hqn8 hws8 hm8 => ?_⟩
  dsimp only [Arg.val] at hm8
  let h8 := compactQueueUpdHdr h7 qf8 ql8 qsi8 qss8 qcs8
  let vs8 : ArrVals :=
    { vs7 with q_stamp := qs8, q_prev := qp8, q_next := qn8, wsort := ws8 }
  have hvs8_eq : vs8 =
      (((vs7.set .q_stamp qs8).set .q_prev qp8).set .q_next qn8).set .wsort ws8 := rfl
  have hlen8 : ArrLensOk h8 compactArrs vs8 := hvs8_eq.symm ▸
    arrLensOk_congr_hdr rfl
      (arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set hlen7
        .q_stamp qs8 (hqs8.trans (hlen7 .q_stamp (by decide))))
        .q_prev qp8 (hqp8.trans (hlen7 .q_prev (by decide))))
        .q_next qn8 (hqn8.trans (hlen7 .q_next (by decide))))
        .wsort ws8 (hws8.trans (hlen7 .wsort (by decide))))
  have hhp_ok8 : CompactHeapOk h8 ncv vs8.score vs8.heap vs8.pos vs8.flags vs8.work_stk1 :=
    ⟨hmx_7, by dsimp only [h8, compactQueueUpdHdr]; rw [h7_cv]; exact hncv_max7, hncv_max7,
     hlen8 .score (by decide), hlen8 .heap (by decide), hlen8 .pos (by decide),
     hlen8 .flags (by decide), hlen8 .work_stk1 (by decide)⟩
  refine wp_call_of_spec _ _ (hcal.heap _ _ _ X ?_)
  refine ⟨h8, vs8, array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h7 ⋆ R,
    hncv_le_q, hhp_ok8, hlen8, hm8, fun hlen9 hparr9 ps9 m9 hhp9 hps9 hm9 => ?_⟩
  dsimp only [Arg.val] at hm9
  let h9 := h8.set_heap_len hlen9
  let vs9 : ArrVals := { vs8 with heap := hparr9, pos := ps9 }
  have hvs9_eq : vs9 = (vs8.set .heap hparr9).set .pos ps9 := rfl
  have hlen9 : ArrLensOk h9 compactArrs vs9 := hvs9_eq.symm ▸
    arrLensOk_congr_hdr rfl
      (arrLensOk_set (arrLensOk_set hlen8 .heap hparr9 (hhp9.trans (hlen8 .heap (by decide))))
        .pos ps9 (hps9.trans (hlen8 .pos (by decide))))
  have hswp9 : swpSchedRegion h9 = swpSchedRegion h7 := rfl
  have hm9' : (Eq (h9.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
      ArrSet h9 compactArrs vs9 ⋆ swpSchedRegion h9 ⋆ F hp h9 ⋆ R) m9 := by
    rw [hswp9]; exact csep_from_callee hm9
  have hfr9 : CompactHdrFrame h h9 :=
    hfr7.trans (CompactHdrFrame.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have h9_cv : h9.cur_vars = ncv := by dsimp only [h9, h8, compactQueueUpdHdr]; exact h7_cv
  have h9_al : h9.arena_len = al6 := by dsimp only [h9, h8, compactQueueUpdHdr]; exact h7_al
  have h9_wl : h9.wlen = wl6 := by dsimp only [h9, h8, compactQueueUpdHdr]; exact h7_wl
  have h9_fr : h9.first_reducible = h7.first_reducible := by
    dsimp only [h9, h8, compactQueueUpdHdr]; rfl
  have hcmp79 : CompactCfgCompat h7 h9 := by
    dsimp only [h9, h8, compactQueueUpdHdr]; exact CompactCfgCompat.of_cfgEq rfl
  exact compact_post_heap (h9 := h9) (vs9 := vs9) hcal
    (hcmp79.max_vars_eq ▸ hmx_7) (hcmp79.arena_cap_eq ▸ hac_7) (hcmp79.wcap_eq ▸ hwc_7)
    (hcmp79.extend_cap_eq ▸ hext_cap7) (hcmp79.delayed_cap_eq ▸ hdel_cap7)
    (by rw [h9_cv, hcmp79.max_vars_eq]; exact hncv_max7)
    (by rw [h9_al, hcmp79.arena_cap_eq]; exact hal_le7)
    (by rw [h9_wl, hcmp79.wcap_eq]; exact hwl_le7)
    (by rw [h9_cv, ← h7_cv]; exact hte7_le) hpr7_le hinc7 hdm7
    h9_cv h9_al h9_wl hncv_le hncv_h hcl7_le hfu7 hel7
    hw2a_1 hm6_1 hfr9 hlen9 hext_sound hunsat2
    (by rw [h9_wl]; exact hbin7) (by rw [h9_al]; exact har7)
    (fun hast0 => { hast0_7 hast0 with })
    (by rw [h9_al]; exact hll7) (by rw [h9_al, h9_fr]; exact hfro7) hfd7_new
    (by rw [hcmp79.max_vars_eq]; exact hgu7)
    hdom7 hneg7 hlvl_le7 hrsn0_7 hsound7 hft7_0 h7_cl0 hm9' hQ

private theorem cvu_fields (h : FullHdr) (ncv tgt bst nu qsi : BitVec 64) :
    let h7 := compactVarsUpdHdr h ncv tgt bst nu qsi
    h7.tmp_len = h.tmp_len ∧ h7.min_clr_len = h.min_clr_len ∧
    h7.delayed_len = h.delayed_len ∧ h7.d.cur = h.d.cur ∧ h7.d.val = h.d.val ∧
    h7.cur_vars = ncv ∧ h7.cur_level = h.cur_level ∧
    h7.arena_len = h.arena_len ∧ h7.wlen = h.wlen ∧
    h7.first_reducible = h.first_reducible ∧
    h7.inconsistent = h.inconsistent ∧ h7.dense_mode = h.dense_mode ∧
    h7.fuel = h.fuel ∧ h7.extend_len = h.extend_len ∧
    h7.trail_end = (if h.cur_level = 0#64 then 0#64 else h.trail_end) ∧
    h7.propagated = (if h.cur_level = 0#64 then 0#64 else h.propagated) ∧
    swpSchedRegion h7 = swpSchedRegion h := by
  unfold compactVarsUpdHdr
  by_cases hc : ncv.toNat < h.d.mv.toNat
  · rw [ite_eq_left_iff.mpr fun hn => absurd hc hn]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right_iff.mpr fun hp => absurd hp hc]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem compact_vars_hdr7_props
    {ncv al6 fred6 ni6 nr6 wl6 wu6 nb6 oom6 tgt7 bst7 n_unass7 qsi7 : BitVec 64}
    {h h1 h3 h5 : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs1 vs2 : ArrVals}
    (hfr3 : CompactHdrFrame h h3) (hb1_c : CompactHdrBounds h1)
    (hw1c : CoreWitnessInv F0 F_cur h1 vs1)
    (hbij2 : CompactBijOk h1.cur_vars.toNat ncv.toNat vs1.values vs2.work_stk1 vs2.work_stk2)
    (hguard : 0 < h1.cur_level.toNat → PosLevelGuardOk h1 ncv vs2)
    (hvs2_def : vs2 = { vs1 with work_stk1 := vs2.work_stk1, work_stk2 := vs2.work_stk2 })
    (hinc_eq0 : h1.inconsistent = 0#64) (hdm1 : h1.dense_mode = 0#64)
    (hcl1 : h1.cur_level.toNat ≤ h.cur_level.toNat) (hfu1 : h1.fuel.toNat ≤ h.fuel.toNat)
    (hf35 : CompactHdrFrame h3 h5) (h5_mv : h5.max_vars = h1.max_vars)
    (h5_el : h5.extend_len = h3.extend_len) (hel3 : h3.extend_len.toNat ≤ h3.extend_cap.toNat)
    (h5_cl : h5.cur_level = h1.cur_level) (h5_te : h5.trail_end = h1.trail_end)
    (h5_pr : h5.propagated = h1.propagated) (h5_inc : h5.inconsistent = h1.inconsistent)
    (h5_dm : h5.dense_mode = h1.dense_mode) (h5_fu : h5.fuel = h1.fuel)
    (h5_exeq : h5.extend_cap = h3.extend_cap) (hncv_le : ncv.toNat ≤ h1.cur_vars.toNat) :
    let h6 := compactArenaUpdHdr h5 al6 fred6 ni6 nr6 wl6 wu6 nb6 oom6
    let h7 := compactVarsUpdHdr h6 ncv tgt7 bst7 n_unass7 qsi7
    CompactCfgCompat h6 h7 ∧ CompactHdrFrame h h7 ∧
    h7.cur_vars = ncv ∧ h7.arena_len = al6 ∧ h7.wlen = wl6 ∧ h7.first_reducible = fred6 ∧
    h7.trail_end.toNat ≤ h7.cur_vars.toNat ∧ h7.propagated.toNat ≤ h7.trail_end.toNat ∧
    h7.cur_level.toNat ≤ h.cur_level.toNat ∧ h7.inconsistent = 0#64 ∧ h7.dense_mode = 0#64 ∧
    h7.fuel.toNat ≤ h.fuel.toNat ∧ h7.extend_len.toNat ≤ h7.extend_cap.toNat ∧
    h7.cur_level = h1.cur_level ∧
    (h7.cur_level = 0#64 → h7.trail_end = 0#64 ∧ h7.propagated = 0#64) := by
  intro h6 h7
  have hcv1_le := hb1_c.dense.cur_vars_le
  have h2_vals : vs2.values = vs1.values := hvs2_def ▸ rfl
  have hncv_max : ncv.toNat ≤ h6.max_vars.toNat := h5_mv ▸ Nat.le_trans hncv_le hcv1_le
  have hcmp67 : CompactCfgCompat h6 h7 := compactVarsUpdHdr_compat hncv_max
  obtain ⟨htl, hmc, hdl, hdc, hdv, hcv, hcl, hal, hwl, hfr, hinc, hdm, hfu, hel, hte, hpr, _⟩ :=
    cvu_fields h6 ncv tgt7 bst7 n_unass7 qsi7
  have hf36 : CompactHdrFrame h3 h6 :=
    hf35.trans ⟨CompactCfgCompat.of_cfgEq rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hfr67 : CompactHdrFrame h6 h7 := ⟨hcmp67, htl, hmc, hdl, hdc, hdv⟩
  have h7_cl_eq : h7.cur_level = h1.cur_level := hcl.trans h5_cl
  have h7_cl0 : h7.cur_level = 0#64 → h7.trail_end = 0#64 ∧ h7.propagated = 0#64 := fun hcl0_7 =>
    have hcl0_6 : h6.cur_level = 0#64 := hcl.symm.trans hcl0_7
    ⟨hte.trans (ite_eq_left_iff.mpr fun hn => absurd hcl0_6 hn),
     hpr.trans (ite_eq_left_iff.mpr fun hn => absurd hcl0_6 hn)⟩
  refine ⟨hcmp67, (hfr3.trans hf36).trans hfr67, hcv, hal, hwl, hfr,
    ?_, ?_, h7_cl_eq ▸ hcl1, hinc.trans (h5_inc.trans hinc_eq0), hdm.trans (h5_dm.trans hdm1),
    hfu ▸ h5_fu ▸ hfu1, ?_, h7_cl_eq, h7_cl0⟩
  · rw [hcv]
    by_cases hcl0_6 : h6.cur_level = 0#64
    · rw [(h7_cl0 (hcl.trans hcl0_6)).1]; exact Nat.zero_le _
    · have hcl_pos : 0 < h1.cur_level.toNat :=
        Nat.zero_lt_of_ne_zero fun h0 => hcl0_6 (BitVec.eq_of_toNat_eq (h5_cl.symm ▸ h0))
      have hte_eq : h7.trail_end = h1.trail_end :=
        (hte.trans (ite_eq_right_iff.mpr fun hp => absurd hp hcl0_6)).trans h5_te
      rw [hte_eq]
      exact compactTrailEnd_le_ncv (hvs2_def ▸ coreWitnessInv_of_work_ext hw1c)
        (h2_vals ▸ hbij2) (hguard hcl_pos)
  · by_cases hcl0_6 : h6.cur_level = 0#64
    · obtain ⟨hte0, hpr0⟩ := h7_cl0 (hcl.trans hcl0_6)
      rw [hte0, hpr0]; exact Nat.le_refl _
    · have hte_eq : h7.trail_end = h1.trail_end :=
        (hte.trans (ite_eq_right_iff.mpr fun hp => absurd hp hcl0_6)).trans h5_te
      have hpr_eq : h7.propagated = h1.propagated :=
        (hpr.trans (ite_eq_right_iff.mpr fun hp => absurd hp hcl0_6)).trans h5_pr
      rw [hte_eq, hpr_eq]; exact hb1_c.dense.propagated_le
  · rw [hel, hcmp67.extend_cap_eq]; exact h5_el.symm ▸ h5_exeq.symm ▸ hel3

private noncomputable def compactBinsDefragArenaExpr
    (hp old_cv ncv : Val i64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64]) (bs := []) "kissat_compact_binaries"
    (Arg.var hp, Arg.var old_cv, Arg.var ncv, ()) fun _p_12 =>
  Expr.call (as := [i64]) (bs := []) "kissat_defrag_vectors" (Arg.var hp, ()) fun _p_13 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "kissat_compact_arena"
    (Arg.var hp, Arg.var old_cv, ()) fun p_14 =>
  compactPostVarsExpr hp old_cv p_14.fst ncv

private noncomputable def compactMarkReasonsJoinExpr
    (hp : Val i64) (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _p_11 => cont) Blocks.nil) fun Js =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 160, ())⟩ fun p_11 =>
  Expr.load i64 (Arg.var p_11.fst) fun ld =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, (Arg.var ld, Arg.imm 0, ())⟩ fun p_12 =>
  Expr.jnz (Arg.var p_12.fst)
    (Expr.call (as := [i64, .bool]) (bs := []) "kissat_mark_reason_clauses_impl"
      (Arg.var hp, Arg.imm true, ()) fun _p => Expr.jump Js.fst ())
    (Expr.jump Js.fst ())

private noncomputable def compactMidExpr (hp old_cv ncv : Val i64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64]) (bs := [.bool]) "kissat_compact_record_extend"
    (Arg.var hp, Arg.var old_cv, Arg.var ncv, ()) fun p_10 =>
  Expr.jnz (Arg.var p_10.fst)
    (compactMarkReasonsJoinExpr hp (compactBinsDefragArenaExpr hp old_cv ncv))
    (Expr.ret (Arg.imm 1, ()))

private theorem compact_after_arena_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hcal : CompactCallees Γ F)
    {hp ast ncv : BitVec 64} {h h1 h3 h5 : FullHdr}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext ext1 : List (BitVec 64)} {vs vs1 vs2 vs3 vs5 : ArrVals}
    {ar3m : List (BitVec 32)} {R : Mem 64 → Prop}
    {al6 fred6 ni6 nr6 wl6 wu6 nb6 oom6 : BitVec 64}
    {ar6 rsns6 wvec6 wstk6 ll6 ws6 : List (BitVec 32)} {m6 : Mem 64}
    (hm6_1 : M6Geom hp ext1) (hw2a_1 : M6ExtW2aRel ext ext1)
    (hfr3 : CompactHdrFrame h h3) (hb1_c : CompactHdrBounds h1)
    (hw1c : CoreWitnessInv F0 F_cur h1 vs1)
    (hw3m : CoreWitnessInv F0 F_cur h3 { vs3 with arena := ar3m })
    (hbij2 : CompactBijOk h1.cur_vars.toNat ncv.toNat vs1.values vs2.work_stk1 vs2.work_stk2)
    (hguard : 0 < h1.cur_level.toNat → PosLevelGuardOk h1 ncv vs2)
    (hinc_eq0 : h1.inconsistent = 0#64) (hdm1 : h1.dense_mode = 0#64)
    (hcl1 : h1.cur_level.toNat ≤ h.cur_level.toNat)
    (hcv1_eq : h1.cur_vars = h.cur_vars) (hfu1 : h1.fuel.toNat ≤ h.fuel.toNat)
    (hfold_cv : h5.cur_vars = h1.cur_vars) (hf35 : CompactHdrFrame h3 h5)
    (h5_mv : h5.max_vars = h1.max_vars) (h5_ac : h5.arena_cap = h1.arena_cap)
    (h5_wc : h5.wcap = h1.wcap) (h5_ec : h5.extend_cap = h1.extend_cap)
    (h5_dc : h5.delayed_cap = h1.delayed_cap) (h5_el : h5.extend_len = h3.extend_len)
    (h3_te : h3.trail_end = h1.trail_end) (hel3 : h3.extend_len.toNat ≤ h3.extend_cap.toNat)
    (h5_cl : h5.cur_level = h1.cur_level) (h5_te : h5.trail_end = h1.trail_end)
    (h5_pr : h5.propagated = h1.propagated) (h5_inc : h5.inconsistent = h1.inconsistent)
    (h5_dm : h5.dense_mode = h1.dense_mode) (h5_fu : h5.fuel = h1.fuel)
    (hvs5_eq : vs5.values = vs1.values ∧ vs5.level = vs1.level ∧
      vs5.trail = vs1.trail ∧ vs5.work_stk1 = vs2.work_stk1 ∧
      vs5.work_stk2 = vs2.work_stk2 ∧ vs5.frame_trail = vs1.frame_trail ∧
      vs5.frame_dec = vs2.frame_dec ∧ vs5.arena = ar3m ∧ vs5.reason = vs1.reason)
    (hvs3_eq : vs3.trail = vs1.trail ∧ vs3.level = vs1.level ∧ vs3.reason = vs1.reason)
    (hvs2_def : vs2 = { vs1 with work_stk1 := vs2.work_stk1, work_stk2 := vs2.work_stk2 })
    (hsw5 : swpSchedRegion h5 = swpSchedRegion h1)
    (h5_exeq : h5.extend_cap = h3.extend_cap)
    (hlen5 : ArrLensOk h5 compactArrs vs5) (hncv_le : ncv.toNat ≤ h1.cur_vars.toNat)
    (hpost6 : CompactArenaPost F0 F_cur ncv.toNat vs2.work_stk2 h5 h1.cur_vars
      ast al6 fred6 wl6 oom6 vs5.arena ar6 vs5.values vs5.level vs5.reason rsns6 vs5.work_stk1
      vs5.watch_vec wvec6 vs5.watch_stk wstk6 ll6 vs5.wsort ws6)
    (hm6 : (Eq ((compactArenaUpdHdr h5 al6 fred6 ni6 nr6 wl6 wu6 nb6 oom6).toBytes.At hp) ⋆
      ArrSet (compactArenaUpdHdr h5 al6 fred6 ni6 nr6 wl6 wu6 nb6 oom6) compactArrs
        { vs5 with
          arena := ar6, reason := rsns6, watch_vec := wvec6,
          watch_stk := wstk6, last_learned := ll6, wsort := ws6 } ⋆
      F hp (compactArenaUpdHdr h5 al6 fred6 ni6 nr6 wl6 wu6 nb6 oom6) ⋆
      (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R)) m6)
    (hQ : CompactQPost F hp h F0 ext vs R Q) :
    wp Γ Q X (compactPostVarsExpr hp h1.cur_vars ast ncv) m6 := by
  have hmx_1 := hb1_c.dense.max_vars_lt
  have hac_1 := hb1_c.dense.arena_cap_lt
  have hwc_1 := hb1_c.dense.wcap_lt
  have hcv1_le := hb1_c.dense.cur_vars_le
  let h6 := compactArenaUpdHdr h5 al6 fred6 ni6 nr6 wl6 wu6 nb6 oom6
  let vs6 : ArrVals :=
    { vs5 with
      arena := ar6, reason := rsns6, watch_vec := wvec6,
      watch_stk := wstk6, last_learned := ll6, wsort := ws6 }
  have hvs6_eq : vs6 =
      (((((vs5.set .arena ar6).set .reason rsns6).set .watch_vec wvec6).set .watch_stk wstk6).set
        .last_learned ll6).set .wsort ws6 := rfl
  have hlen6 : ArrLensOk h6 compactArrs vs6 := hvs6_eq.symm ▸
    arrLensOk_congr_hdr rfl
      (arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set
        (arrLensOk_set hlen5 .arena ar6 (hpost6.ar_len.trans (hlen5 .arena (by decide))))
        .reason rsns6 (hpost6.rsns_len.trans (hlen5 .reason (by decide))))
        .watch_vec wvec6 (hpost6.wvec_len.trans (hlen5 .watch_vec (by decide))))
        .watch_stk wstk6 (hpost6.wstk_len.trans (hlen5 .watch_stk (by decide))))
        .last_learned ll6 hpost6.ll_len)
        .wsort ws6 (hpost6.ws_len.trans (hlen5 .wsort (by decide))))
  have hinv_b : ∀ nv < ncv.toNat,
      nv ≤ (vs6.work_stk2[nv]?.getD 0#32).toNat ∧
      (vs6.work_stk2[nv]?.getD 0#32).toNat < h1.cur_vars.toNat := by
    intro nv hnv
    obtain ⟨ov, hov, hnv_le, hinv_ov, _⟩ := hbij2.inv_ok nv hnv
    change nv ≤ (vs5.work_stk2[nv]?.getD 0#32).toNat ∧
      (vs5.work_stk2[nv]?.getD 0#32).toNat < h1.cur_vars.toNat
    rw [hvs5_eq.2.2.2.2.1, hinv_ov, Option.getD_some,
      bv32_ofNat_toNat
        (cm_lt_u32 (Nat.lt_of_lt_of_le hov (Nat.le_trans hcv1_le (Nat.le_of_lt hmx_1))))]
    exact ⟨hnv_le, hov⟩
  have hm6' : (Eq (h6.At hp) ⋆ ArrSet h6 compactArrs vs6 ⋆ swpSchedRegion h6 ⋆
      F hp h6 ⋆ (array64 (hp - 2304#64) ext1 ⋆ R)) m6 := by
    have hsw : swpSchedRegion h6 = swpSchedRegion h1 := hsw5
    rw [hsw]; exact csep_to_vars hm6
  have h2_trl : vs2.trail = vs1.trail := hvs2_def ▸ rfl
  have h2_lvl : vs2.level = vs1.level := hvs2_def ▸ rfl
  have h2_rsn : vs2.reason = vs1.reason := hvs2_def ▸ rfl
  have h2_vals : vs2.values = vs1.values := hvs2_def ▸ rfl
  have h5_vals : vs5.values = vs1.values := hvs5_eq.1
  have h5_lvl : vs5.level = vs1.level := hvs5_eq.2.1
  have h5_ws1 : vs5.work_stk1 = vs2.work_stk1 := hvs5_eq.2.2.2.1
  have h6_vals : vs6.values = vs1.values := h5_vals
  have h6_lvl : vs6.level = vs1.level := h5_lvl
  have h6_trl : vs6.trail = vs1.trail := hvs5_eq.2.2.1
  have h6_ws1 : vs6.work_stk1 = vs2.work_stk1 := h5_ws1
  have h6_ws2 : vs6.work_stk2 = vs2.work_stk2 := hvs5_eq.2.2.2.2.1
  have h6_ftrl : vs6.frame_trail = vs1.frame_trail := hvs5_eq.2.2.2.2.2.1
  have h6_fd : vs6.frame_dec = vs2.frame_dec := hvs5_eq.2.2.2.2.2.2.1
  have hvs5_ar : vs5.arena = ar3m := hvs5_eq.2.2.2.2.2.2.2.1
  have hvs5_rsn : vs5.reason = vs1.reason := hvs5_eq.2.2.2.2.2.2.2.2
  have h6_ar : vs6.get ArrayFieldTag.arena = ar6 := rfl
  have h6_rsn : vs6.reason = rsns6 := rfl
  have h6_mx : h6.max_vars.toNat < 2 * dimacsBound := h5_mv ▸ hmx_1
  have h6_cv : h6.cur_vars = h1.cur_vars := hfold_cv
  have h6_cl : h6.cur_level = h1.cur_level := h5_cl
  have h6_te : h6.trail_end = h1.trail_end := h5_te
  have h6_cv_le : h1.cur_vars.toNat ≤ h6.max_vars.toNat := h5_mv ▸ hcv1_le
  have h6_te_le : h6.trail_end.toNat ≤ h6.max_vars.toNat :=
    h5_mv ▸ h6_te ▸ Nat.le_trans hb1_c.dense.trail_end_le hcv1_le
  have h6_cl_le : h6.cur_level.toNat ≤ h6.max_vars.toNat :=
    h5_mv ▸ h6_cl ▸
      Nat.le_trans hw1c.cur_level_le (Nat.le_trans hb1_c.dense.trail_end_le hcv1_le)
  unfold compactPostVarsExpr
  refine wp_call_of_spec _ _ (hcal.vars _ _ _ X ?_)
  refine ⟨h6, vs6, array64 (hp - 2304#64) ext1 ⋆ R,
    h6_mx, h6_cv, h6_cv_le, hncv_le, h6_te_le, h6_cl_le, hlen6, hinv_b,
    fun hpos =>
      ⟨fun i hi => by
         have htr := (hguard (h6_cl ▸ hpos)).trail_ok i (h6_te ▸ hi)
         rw [h2_trl] at htr; rw [h6_trl, h6_ws1]; exact ⟨htr.1, htr.2.2.1⟩,
       fun L h1L hL => by
         have hf := (hguard (h6_cl ▸ hpos)).fdec_ok L h1L (h6_cl ▸ hL)
         rw [h6_fd, h6_ws1]; exact hf⟩,
    hm6', fun tgt7 bst7 n_unass7 qsi7 vs7 m7 hlen7 hpres7 hft7 _ hfd7_new
      hlvl7 hrsn7 htrl7 _ _ hgu7 hm7 => ?_⟩
  dsimp only [Arg.val] at hm7 hgu7
  let h7 := compactVarsUpdHdr h6 ncv tgt7 bst7 n_unass7 qsi7
  have hncv_max : ncv.toNat ≤ h6.max_vars.toNat := h5_mv ▸ Nat.le_trans hncv_le hcv1_le
  obtain ⟨hcmp67, hfr7, h7_cv, h7_al, h7_wl, h7_fr, hte7_le, hpr7_le, hcl7_le,
    hinc7, hdm7, hfu7, hel7, h7_cl_eq, h7_cl0⟩ :=
    compact_vars_hdr7_props (al6 := al6) (fred6 := fred6) (ni6 := ni6) (nr6 := nr6)
      (wl6 := wl6) (wu6 := wu6) (nb6 := nb6) (oom6 := oom6) (tgt7 := tgt7) (bst7 := bst7)
      (n_unass7 := n_unass7) (qsi7 := qsi7) hfr3 hb1_c hw1c hbij2 hguard hvs2_def
      hinc_eq0 hdm1 hcl1 hfu1 hf35 h5_mv h5_el hel3 h5_cl h5_te h5_pr h5_inc h5_dm
      h5_fu h5_exeq hncv_le
  have hft_len : 0 < vs6.frame_trail.length :=
    (hlen6 .frame_trail (by decide)).symm ▸ Nat.succ_pos _
  have hcvu := cvu_fields h6 ncv tgt7 bst7 n_unass7 qsi7
  have hm7' : (Eq (h7.At hp) ⋆ ArrSet h7 compactArrs vs7 ⋆ F hp h7 ⋆
      (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h7 ⋆ R)) m7 := by
    have hsw7 : swpSchedRegion h7 = swpSchedRegion h6 := hcvu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hm7_0 : (Eq (h7.At hp) ⋆ ArrSet h7 compactArrs vs7 ⋆ swpSchedRegion h7 ⋆
        F hp h7 ⋆ (array64 (hp - 2304#64) ext1 ⋆ R)) m7 := hm7
    rw [hsw7] at hm7_0 ⊢; exact csep_from_vars hm7_0
  obtain ⟨hdom7, hneg7, hlvl_le7, hrsn0_7, hsound7⟩ :=
    compactVars_witness_vals hw1c (vs5 := vs6) rfl h6_vals h6_lvl
      (fun nv hnv => (hinv_b nv hnv).2)
      (fun nv hnv => by simpa only [h6_ws2] using hlvl7 nv hnv)
      (fun nv hnv hc => by
        have h := hrsn7 nv hnv; dsimp only at h
        rw [ite_eq_left_iff.mpr fun hn => absurd hc hn] at h; exact h)
  have hast0_7 : ast = 0#64 → CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h7 vs7 := by
    intro hast0
    by_cases hcl0_6 : h6.cur_level = 0#64
    · have hcl0_7 : h7.cur_level = 0#64 := h7_cl_eq.trans (h5_cl.symm.trans hcl0_6)
      have hlvl0_7 : ∀ l < 2 * ncv.toNat,
          vs7.values[l]?.getD 0#8 = 1#8 → (vs7.level[l / 2]?.getD 0#32).toNat = 0 :=
        fun l hl h1v => Nat.le_zero.mp
          (by have h := hlvl_le7 l hl h1v; rw [h5_cl.symm.trans hcl0_6] at h; exact h)
      exact compactTrailWitness_of_root (h7_cl0 hcl0_7).1 hcl0_7
        (by rw [hft7, List.getElem?_set_self hft_len, Option.getD_some]; rfl)
        hlvl0_7 (fun l hl h1v => hrsn0_7 l hl h1v (hlvl0_7 l hl h1v))
    · have hcl_pos : 0 < h1.cur_level.toNat :=
        Nat.zero_lt_of_ne_zero fun h0 => hcl0_6 (BitVec.eq_of_toNat_eq (h6_cl.symm ▸ h0))
      have hte_eq : h7.trail_end = h1.trail_end :=
        (hcvu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
          (ite_eq_right_iff.mpr fun hp => absurd hp hcl0_6)).trans h5_te
      exact compactTrailWitness_of_ast0 (vs6 := vs6) (vs7 := vs7)
        hw1c hw3m (h2_vals ▸ hbij2) (hguard hcl_pos)
        (by
          simpa only [hfold_cv, h5_vals, h5_lvl, h5_ws1, h6_ar, h6_rsn, hvs5_rsn, hvs5_ar]
            using hpost6.reasons_post hast0)
        hmx_1 hcv1_le h3_te h2_trl h2_lvl h2_rsn hvs3_eq.1 hvs3_eq.2.1 hvs3_eq.2.2
        hte_eq h7_cl_eq h7_al h6_lvl h6_vals rfl h6_trl h6_ws1 h6_ws2 h6_ftrl
        (hpres7 .arena (by decide) (by decide)) hft7
        (fun nv hnv => hlvl7 nv hnv)
        (fun nv hnv => hrsn7 nv hnv)
        (fun i hi => by
          simpa only [h6_te, h6_trl, h6_ws1] using
            (htrl7 (h6_cl.symm ▸ hcl_pos)).1 i (h6_te.symm ▸ hi))
        hlvl_le7 hrsn0_7
  have hwv7 : vs7.watch_vec = vs6.watch_vec := hpres7 .watch_vec (by decide) (by decide)
  have hws7 : vs7.watch_stk = vs6.watch_stk := hpres7 .watch_stk (by decide) (by decide)
  have har7 : vs7.arena = vs6.arena := hpres7 .arena (by decide) (by decide)
  have hll7 : vs7.last_learned = vs6.last_learned := hpres7 .last_learned (by decide) (by decide)
  exact compact_post_queue_wp hcal
    (hcmp67.max_vars_eq ▸ h5_mv ▸ hmx_1) (hcmp67.arena_cap_eq ▸ h5_ac ▸ hac_1)
    (hcmp67.wcap_eq ▸ h5_wc ▸ hwc_1) (hcmp67.extend_cap_eq ▸ h5_ec ▸ hb1_c.extend_cap_lt)
    (hcmp67.delayed_cap_eq ▸ h5_dc ▸ hb1_c.delayed_cap_lt)
    (hcmp67.max_vars_eq ▸ hncv_max) (hcmp67.arena_cap_eq ▸ hpost6.al_le)
    (hcmp67.wcap_eq ▸ hpost6.wl_le)
    hte7_le hpr7_le hinc7 hdm7 h7_cv h7_al h7_wl
    hncv_le (hcv1_eq ▸ hncv_le) hcl7_le hfu7 hel7
    hw2a_1 hm6_1 hfr7 hlen7 hw1c.ext_sound hpost6.unsat_of_2
    (by rw [hwv7, hws7]; exact hfold_cv ▸ hpost6.bins_ok)
    (by rw [har7]; exact hpost6.arena_ok) hast0_7
    (by rw [har7, hll7]; exact hpost6.last_learned_wf)
    (by rw [har7, h7_fr]; exact hpost6.first_red_ok)
    hfd7_new hgu7 hdom7 hneg7 (fun l hl h1v => h7_cl_eq ▸ hlvl_le7 l hl h1v)
    hrsn0_7 (fun l hl h1v hl0 => h6_ws2 ▸ hsound7 l hl h1v hl0)
    (by rw [hft7, List.getElem?_set_self hft_len, Option.getD_some]; rfl)
    h7_cl0 hm7' hQ

private theorem compact_mark_reasons_join_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hcal : CompactCallees Γ F)
    {hp : BitVec 64} {h1 h3 : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext1 : List (BitVec 64)} {vs1 vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64}
    {cont : Expr Val Cont [i64]}
    (hb1_c : CompactHdrBounds h1) (hw1c : CoreWitnessInv F0 F_cur h1 vs1)
    (hw3 : CoreWitnessInv F0 F_cur h3 vs3) (hlen3 : ArrLensOk h3 compactArrs vs3)
    (h3_eq : h3.max_vars = h1.max_vars ∧ h3.arena_cap = h1.arena_cap ∧
      h3.cur_vars = h1.cur_vars ∧ h3.arena_len = h1.arena_len ∧
      h3.trail_end = h1.trail_end ∧ h3.cur_level = h1.cur_level)
    (hm3 : (Eq (h3.At hp) ⋆ ArrSet h3 compactArrs vs3 ⋆ F hp h3 ⋆
      (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R)) m3)
    (hcont : ∀ mJ,
      (Eq (h3.At hp) ⋆
        ArrSet h3 compactArrs
          { vs3 with
            arena := Spec.Collect.markReasonsEff true h3 vs3.trail vs3.level vs3.reason
              vs3.frame_trail vs3.arena } ⋆
        F hp h3 ⋆ (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R)) mJ →
      wp Γ Q X cont mJ) :
    wp Γ Q X (compactMarkReasonsJoinExpr hp cont) m3 := by
  have hmx_1 := hb1_c.dense.max_vars_lt
  have hac_1 := hb1_c.dense.arena_cap_lt
  have hcv1_le := hb1_c.dense.cur_vars_le
  have hal1_le := hb1_c.dense.arena_len_le
  rcases h3_eq with ⟨h3_mv, h3_ac, h3_cv, h3_al, h3_te, h3_cl⟩
  let ar3m := Spec.Collect.markReasonsEff true h3 vs3.trail vs3.level vs3.reason
    vs3.frame_trail vs3.arena
  let vs3m := { vs3 with arena := ar3m }
  unfold compactMarkReasonsJoinExpr
  refine wp_join0
    (fun mJ => (Eq (h3.At hp) ⋆ ArrSet h3 compactArrs vs3m ⋆ F hp h3 ⋆
      (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R)) mJ)
    (fun _ mJ hmJ => by rw [Blocks.get_here]; exact hcont mJ hmJ)
    fun J hJ => cm_ld_hdr (by decide) (FullHdr.slice_cur_level h3) (sep_f1 (sep_f1 hm3)) <|
      cm_jnz_ugt (fun h0c => ?_) fun hcl_le0 => ?_
  · refine wp_call_of_spec _ _ (hcal.markReasons _ _ _ X ?_)
    have hmr_pre : Spec.Collect.MarkReasonsPre h3 vs3.trail vs3.level
        vs3.reason vs3.frame_trail vs3.arena := fun _ => by
      have hft_l : vs3.frame_trail.length = h1.max_vars.toNat + 1 :=
        h3_mv ▸ hlen3 .frame_trail (by decide)
      have htr_l : vs3.trail.length = h1.max_vars.toNat := h3_mv ▸ hlen3 .trail (by decide)
      have hlv_l : vs3.level.length = h1.max_vars.toNat := h3_mv ▸ hlen3 .level (by decide)
      have hrs_l : vs3.reason.length = h1.max_vars.toNat := h3_mv ▸ hlen3 .reason (by decide)
      have har_l : vs3.arena.length = h1.arena_cap.toNat := h3_ac ▸ hlen3 .arena (by decide)
      have hcl_pos1 : 1 ≤ h1.cur_level.toNat := h3_cl ▸ h0c
      have hte_le_mv : h1.trail_end.toNat ≤ h1.max_vars.toNat :=
        Nat.le_trans hb1_c.dense.trail_end_le hcv1_le
      have h1_lt_ft : 1 < vs3.frame_trail.length :=
        hft_l.symm ▸ Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide : 0 < 1)
          (Nat.le_trans hcl_pos1 hw1c.cur_level_le)) hte_le_mv)
      exact ⟨h1_lt_ft, hft_l.symm ▸ Nat.succ_le_of_lt hmx_1,
        hw3.frame_trail_lt 1 h0c,
        h3_te.symm ▸ htr_l.symm ▸ hte_le_mv, htr_l.symm ▸ hmx_1,
        h3_cv.symm ▸ hlv_l.symm ▸ hcv1_le, hlv_l.symm ▸ hmx_1,
        h3_cv.symm ▸ hrs_l.symm ▸ hcv1_le, hrs_l.symm ▸ hmx_1,
        h3_al.symm ▸ har_l.symm ▸ hal1_le, har_l.symm ▸ hac_1⟩
    exact ⟨h3, vs3, array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R,
      hmr_pre, hlen3, hm3, fun m3' hm3' => head_wp_jump rfl rfl (hJ m3' hm3')⟩
  · have hcl0_3 : h3.cur_level = 0#64 := cm_bv64_eq0_of_le0 hcl_le0
    have har_eq : ar3m = vs3.arena := by
      dsimp only [ar3m]; unfold Spec.Collect.markReasonsEff
      rw [beq_iff_eq.mpr hcl0_3]; rfl
    have hvs_eq : vs3m = vs3 := by dsimp only [vs3m]; rw [har_eq]
    exact head_wp_jump rfl rfl (hJ m3 (hvs_eq.symm ▸ hm3))

private theorem compact_bins_defrag_arena_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hcal : CompactCallees Γ F)
    {hp ncv elen3 : BitVec 64} {h h1 : FullHdr}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext ext1 : List (BitVec 64)} {vs vs1 : ArrVals}
    {ws1_2 ws2_2 extStk3 ar3m : List (BitVec 32)} {R : Mem 64 → Prop} {mJ : Mem 64}
    (hm6_1 : M6Geom hp ext1) (hw2a_1 : M6ExtW2aRel ext ext1)
    (hfr3 : CompactHdrFrame h (h1.set_extend_len elen3))
    (hb1_c : CompactHdrBounds h1) (hel3 : elen3.toNat ≤ h1.extend_cap.toNat)
    (hw1c : CoreWitnessInv F0 F_cur h1 vs1)
    (hw3m : CoreWitnessInv F0 F_cur (h1.set_extend_len elen3)
      { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2, extend_stk := extStk3, arena := ar3m })
    (hnd3m : ArenaVarsNodup h1.arena_len.toNat ar3m)
    (hrpre5 : CompactReasonPre h1.cur_vars.toNat h1.arena_len.toNat
      ar3m vs1.values vs1.level vs1.reason ws1_2)
    (hinc_eq0 : h1.inconsistent = 0#64) (hdm1 : h1.dense_mode = 0#64)
    (hcl1 : h1.cur_level.toNat ≤ h.cur_level.toNat)
    (hcv1_eq : h1.cur_vars = h.cur_vars) (hfu1 : h1.fuel.toNat ≤ h.fuel.toNat)
    (hbij2 : CompactBijOk h1.cur_vars.toNat ncv.toNat vs1.values ws1_2 ws2_2)
    (hlen3m : ArrLensOk (h1.set_extend_len elen3) compactArrs
      { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2, extend_stk := extStk3, arena := ar3m })
    (hwat3m_w : WatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat
      h1.wlen.toNat ar3m vs1.watch_vec vs1.watch_stk)
    (hguard : 0 < h1.cur_level.toNat →
      PosLevelGuardOk h1 ncv { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2 })
    (hmJ : (Eq ((h1.set_extend_len elen3).At hp) ⋆
      ArrSet (h1.set_extend_len elen3) compactArrs
        { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2, extend_stk := extStk3, arena := ar3m } ⋆
      F hp (h1.set_extend_len elen3) ⋆
      (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R)) mJ)
    (hQ : CompactQPost F hp h F0 ext vs R Q) :
    wp Γ Q X (compactBinsDefragArenaExpr hp h1.cur_vars ncv) mJ := by
  let vs2 : ArrVals := { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2 }
  let h3 := h1.set_extend_len elen3
  let vs3 : ArrVals := { vs2 with extend_stk := extStk3 }
  let vs3m : ArrVals := { vs3 with arena := ar3m }
  have hmx_1 := hb1_c.dense.max_vars_lt
  have hac_1 := hb1_c.dense.arena_cap_lt
  have hwc_1 := hb1_c.dense.wcap_lt
  have hcv1_le := hb1_c.dense.cur_vars_le
  have hal1_le := hb1_c.dense.arena_len_le
  have hwl1_le := hb1_c.dense.wlen_le
  have hncv_le : ncv.toNat ≤ h1.cur_vars.toNat := hbij2.ncv_le
  unfold compactBinsDefragArenaExpr
  refine wp_call_of_spec _ _ (hcal.bins _ _ _ X ?_)
  have hbn_ok : CompactBinsOk h3 h1.cur_vars ncv vs3m.values vs3m.level
      vs3m.work_stk1 vs3m.watch_vec vs3m.watch_stk :=
    ⟨hmx_1, hwc_1, rfl, hcv1_le, hncv_le, hwl1_le,
     hlen3m .values (by decide), hlen3m .level (by decide),
     hlen3m .work_stk1 (by decide), hlen3m .watch_vec (by decide),
     hlen3m .watch_stk (by decide)⟩
  refine ⟨h3, F_cur, vs2.work_stk2, vs3m,
    array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R,
    hbn_ok, hbij2, hwat3m_w, hlen3m, hmJ,
    fun wu4 nb4 wvec4 wstk4 m4 hwv4 hws4 hbin4 hm4 => ?_⟩
  dsimp only [Arg.val] at hbin4 hm4
  let h4 := (h3.set_wusable wu4).set_num_binary nb4
  let vs4 := { vs3m with watch_vec := wvec4, watch_stk := wstk4 }
  have hvs4_eq : vs4 = (vs3m.set .watch_vec wvec4).set .watch_stk wstk4 := rfl
  have hlen4 : ArrLensOk h4 compactArrs vs4 := hvs4_eq.symm ▸
    arrLensOk_congr_hdr rfl
      (arrLensOk_set
        (arrLensOk_set hlen3m .watch_vec wvec4 (hwv4.trans (hlen3m .watch_vec (by decide))))
        .watch_stk wstk4 (hws4.trans (hlen3m .watch_stk (by decide))))
  refine wp_call_of_spec _ _ (hcal.defrag _ _ _ X ?_)
  have hws_ok4 : Learn.WatchSortLengthsOk h4 vs4 :=
    ⟨hmx_1, hwc_1, hcv1_le, hwl1_le,
     hlen4 .watch_vec (by decide), hlen4 .watch_stk (by decide), hlen4 .wsort (by decide)⟩
  have hlay4 : Learn.WatchStackLayout h4 vs4.watch_vec vs4.watch_stk :=
    ⟨hbin4.layout.bounds, hbin4.layout.pos_off, hbin4.layout.disjoint, hbin4.layout.no_sentinel⟩
  refine ⟨h4, vs4, array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R,
    hws_ok4, hlay4, hlen4, hm4,
    fun wvec5 wstk5 wsort5 wlen5 m5 hws_ok5 hlay5 _ hpres5 hm5 => ?_⟩
  dsimp only [Arg.val] at hm5
  let h5 := Learn.defragHdr h4 wlen5
  let vs5 : ArrVals := { vs4 with watch_vec := wvec5, watch_stk := wstk5, wsort := wsort5 }
  have hvs5_eq : vs5 = ((vs4.set .watch_vec wvec5).set .watch_stk wstk5).set .wsort wsort5 := rfl
  have hlen5 : ArrLensOk h5 compactArrs vs5 := hvs5_eq.symm ▸
    arrLensOk_congr_hdr rfl
      (arrLensOk_set (arrLensOk_set (arrLensOk_set hlen4 .watch_vec wvec5 hws_ok5.watch_vec_len)
        .watch_stk wstk5 hws_ok5.watch_stk_len) .wsort wsort5 hws_ok5.wsort_len)
  have hbin5 : CompactUnmapBinsOk ncv.toNat vs2.work_stk2 F_cur
      h1.cur_vars.toNat wlen5.toNat wvec5 wstk5 :=
    ⟨⟨hlay5.bounds, hlay5.pos_off, hlay5.disjoint, hlay5.no_sentinel⟩,
     fun l hl1 hl2 => (hpres5 l hl2).1.trans (hbin4.empty_hi l hl1 hl2),
     fun l hl => by
       have hlt4 : l < 2 * h4.cur_vars.toNat :=
         Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hncv_le)
       rw [(hpres5 l hlt4).1]
       exact compactUnmapBinSliceOk_relocate (hpres5 l hlt4).2 (hbin4.slices l hl)⟩
  have har5_pre : CompactArenaPre F0 F_cur ncv.toNat vs2.work_stk2 h5
      h1.cur_vars vs5.arena vs5.values vs5.level vs5.reason vs5.work_stk1
      vs5.watch_vec vs5.watch_stk vs5.last_learned vs5.wsort :=
    ⟨hmx_1, hac_1, hwc_1, rfl, hcv1_le, hal1_le, hws_ok5.wlen_le,
     hlen5 .arena (by decide), hlen5 .values (by decide),
     hlen5 .level (by decide), hlen5 .reason (by decide),
     hlen5 .work_stk1 (by decide), hlen5 .watch_vec (by decide),
     hlen5 .watch_stk (by decide), hlen5 .last_learned (by decide),
     hlen5 .wsort (by decide), hw3m.ext_sound, hw3m.arena, hnd3m, hdm1,
     hncv_le, hbij2, hw3m.vals_domain,
     fun l hl hl0 hf => coreWitnessInv_vals_false_entails hw3m hl hf hl0,
     hbin5, hrpre5⟩
  refine wp_call_of_spec _ _ (hcal.arena _ _ _ X ?_)
  refine ⟨h5, F0, F_cur, ncv.toNat, vs2.work_stk2, vs5,
    array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R,
    har5_pre, hlen5, hm5,
    fun ast al6 fred6 ni6 nr6 wl6 wu6 nb6 oom6 ar6 rsns6 wvec6 wstk6 ll6
      ws6 m6 hpost6 hm6 => ?_⟩
  dsimp only [Arg.val] at hm6
  exact compact_after_arena_wp (h3 := h3) (h5 := h5) (vs2 := vs2) (vs3 := vs3)
    (vs5 := vs5) hcal hm6_1 hw2a_1 hfr3 hb1_c hw1c hw3m hbij2 hguard
    hinc_eq0 hdm1 hcl1 hcv1_eq hfu1 rfl
    ⟨CompactCfgCompat.of_cfgEq rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl rfl rfl rfl rfl rfl hel3 rfl rfl rfl rfl
    rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl⟩ rfl rfl rfl hlen5 hncv_le hpost6 hm6 hQ

private theorem compact_after_guard_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hcal : CompactCallees Γ F)
    {hp ncv : BitVec 64} {h h1 : FullHdr}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext ext1 : List (BitVec 64)} {vs vs1 : ArrVals}
    {ws1_2 ws2_2 : List (BitVec 32)} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hm6_1 : M6Geom hp ext1) (hw2a_1 : M6ExtW2aRel ext ext1)
    (hfr_c1 : CompactHdrFrame h h1) (hb1_c : CompactHdrBounds h1)
    (hw1c : CoreWitnessInv F0 F_cur h1 vs1)
    (hwat1 : DenseWatchLargeOk h1 vs1)
    (hnd1 : ArenaVarsNodup h1.arena_len.toNat vs1.arena)
    (hll1 : LastLearnedWf h1.arena_len.toNat vs1.arena vs1.last_learned)
    (hfro1 : FirstReducibleOk h1.arena_len.toNat h1.first_reducible vs1.arena)
    (hfd1 : FrameDecOk h1 vs1.frame_dec)
    (hinc_eq0 : h1.inconsistent = 0#64) (hdm1 : h1.dense_mode = 0#64)
    (hcl1 : h1.cur_level.toNat ≤ h.cur_level.toNat)
    (hcv1_eq : h1.cur_vars = h.cur_vars) (hfu1 : h1.fuel.toNat ≤ h.fuel.toNat)
    (hgu_1 : (vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
      (vs1.glue_used[23]?.getD 0#32).toNat ≤ h1.max_vars.toNat + 1)
    (hbij2 : CompactBijOk h1.cur_vars.toNat ncv.toNat vs1.values ws1_2 ws2_2)
    (hlen2 : ArrLensOk h1 compactArrs { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2 })
    (hguard : 0 < h1.cur_level.toNat →
      PosLevelGuardOk h1 ncv { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2 })
    (hm2 :
      (Eq (h1.At hp) ⋆ ArrSet h1 compactArrs { vs1 with
          work_stk1 := ws1_2, work_stk2 := ws2_2 } ⋆ F hp h1 ⋆
        (array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R)) m2)
    (hQ : CompactQPost F hp h F0 ext vs R Q) :
    wp Γ Q X (compactMidExpr hp h1.cur_vars ncv) m2 := by
  let vs2 : ArrVals := { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2 }
  have hmx_1 := hb1_c.dense.max_vars_lt
  have hac_1 := hb1_c.dense.arena_cap_lt
  have hwc_1 := hb1_c.dense.wcap_lt
  have hcv1_le := hb1_c.dense.cur_vars_le
  have hal1_le := hb1_c.dense.arena_len_le
  have hwl1_le := hb1_c.dense.wlen_le
  have hncv_le : ncv.toNat ≤ h1.cur_vars.toNat := hbij2.ncv_le
  unfold compactMidExpr
  refine wp_call_of_spec _ _ (hcal.ext _ _ _ X ?_)
  have hvl2 : vs2.values.length = 2 * h1.max_vars.toNat := hlen2 .values (by decide)
  have hlv2 : vs2.level.length = h1.max_vars.toNat := hlen2 .level (by decide)
  have hw2_2 : vs2.work_stk2.length = 2 * h1.max_vars.toNat := hlen2 .work_stk2 (by decide)
  have hre_ok : CompactRecordExtOk h1 h1.cur_vars ncv vs2.values vs2.level
      vs2.work_stk2 vs2.extend_stk :=
    ⟨Nat.lt_of_le_of_lt hcv1_le hmx_1, hb1_c.extend_cap_lt, rfl, hncv_le, hb1_c.extend_len_le,
     hvl2.symm ▸ Nat.mul_le_mul_left 2 hcv1_le, hvl2.symm ▸ cm_mul2_lt_2p62 hmx_1,
     hlv2.symm ▸ hcv1_le, hlv2.symm ▸ cm_lt_2p62 hmx_1,
     hw2_2.symm ▸ Nat.le_trans (Nat.le_trans hncv_le hcv1_le)
       (Nat.le_mul_of_pos_left _ (by decide)),
     hw2_2.symm ▸ cm_mul2_lt_2p62 hmx_1, hlen2 .extend_stk (by decide)⟩
  refine ⟨h1, vs2, array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R,
    hre_ok, hlen2, hm2, fun ok3 elen3 extStk3 m3 hext3 hel3 _ hm3 => ?_⟩
  dsimp only [Arg.val] at hm3
  let h3 := h1.set_extend_len elen3
  let vs3 := { vs2 with extend_stk := extStk3 }
  have hvs3_eq : vs3 = vs2.set .extend_stk extStk3 := rfl
  have hlen3 : ArrLensOk h3 compactArrs vs3 := hvs3_eq.symm ▸
    arrLensOk_congr_hdr rfl
      (arrLensOk_set hlen2 .extend_stk extStk3 (hext3.trans (hlen2 .extend_stk (by decide))))
  have hfr3 : CompactHdrFrame h h3 :=
    hfr_c1.trans ⟨CompactCfgCompat.of_cfgEq rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hb3 : CompactHdrBounds h3 :=
    ⟨⟨hmx_1, hac_1, hwc_1, hcv1_le, hal1_le, hwl1_le,
      hb1_c.dense.trail_end_le, hb1_c.dense.propagated_le⟩,
     hb1_c.extend_cap_lt, hel3, hb1_c.delayed_cap_lt⟩
  let ar3m := Spec.Collect.markReasonsEff true h3 vs3.trail vs3.level vs3.reason
    vs3.frame_trail vs3.arena
  let vs3m := { vs3 with arena := ar3m }
  have hvs3m_eq : vs3m = vs3.set .arena ar3m := rfl
  have hw3 : CoreWitnessInv F0 F_cur h3 vs3 := coreWitnessInv_of_work_ext hw1c
  obtain ⟨har3m_len, hperm3m, hw3m, hnd3m, hll3m, hmk3m⟩ :=
    markReasonsEff_preserves_compact hw3 hdm1 (hlen3 .arena (by decide) ▸ hal1_le) hnd1 hll1
  have hlen3m : ArrLensOk h3 compactArrs vs3m := hvs3m_eq.symm ▸
    arrLensOk_set hlen3 .arena ar3m (har3m_len.trans (hlen3 .arena (by decide)))
  have hwat3m_w : WatchesInv F_cur h3.cur_vars.toNat h3.arena_len.toNat
      h3.wlen.toNat vs3m.arena vs3m.watch_vec vs3m.watch_stk :=
    cm_modeWatches_dm0 hdm1 ▸ hw3m.watches
  refine head_wp_jnz rfl (fun _ => ?_) fun _ => head_wp_ret rfl ?_
  · refine compact_mark_reasons_join_wp hcal hb1_c hw1c hw3 hlen3
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hm3 fun mJ hmJ => ?_
    have hrpre5 : CompactReasonPre h1.cur_vars.toNat h1.arena_len.toNat
        ar3m vs1.values vs1.level vs1.reason ws1_2 :=
      compactReasonPre_of_guard hw3 hw3m hbij2 hmx_1 hcv1_le
        (hlen3 .arena (by decide) ▸ hal1_le) hperm3m hmk3m
        (fun hpos => ⟨(hguard hpos).1, (hguard hpos).2⟩)
    exact compact_bins_defrag_arena_wp hcal hm6_1 hw2a_1 hfr3 hb1_c hel3 hw1c hw3m
      hnd3m hrpre5 hinc_eq0 hdm1 hcl1 hcv1_eq hfu1 hbij2 hlen3m hwat3m_w
      hguard hmJ hQ
  · exact hQ 1#64 h3 ext1 vs3 m3 hm6_1 hw2a_1 hfr3 hb3 hlen3
      ⟨F_cur, coreWitnessInv_of_work_ext hw1c⟩
      (Proofs.Dense.denseWatchLargeOk_congr hwat1 rfl rfl rfl rfl rfl rfl rfl)
      hnd1 hll1 hfro1 hfd1 hdm1 hcl1 (Or.inr (Or.inl rfl))
      (hcv1_eq ▸ Nat.le_refl _) hfu1 (fun h20 => by cases h20) hgu_1 (csep_from_callee hm3)

/-! ## 2. Framed & Unframed Top-Level WP Theorems -/

/-- Framed canonical FrameCalc WP proof for `kissat_compact` (`compactSpecWith F`). -/
private theorem kissat_compact_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (hcal : CompactCallees Γ F) :
    ∀ a m Q X, compactSpecWith F a m Q X → Func.wp Γ kissat_compact_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6, hb, hlen, hw, hwat, hnd, hll, hfro, hfd, hdm, hm, hQ⟩
  dsimp only [Func.wp, kissat_compact_body, Prod.fst, Prod.snd]
  refine cm_ld_hdr (by decide) (FullHdr.slice_dense_mode h)
      (sep_f1 (sep_f1 (sep_f1 (sep_f1 hm)))) <|
    cm_jnz_ne (fun hne => absurd hdm hne) fun _ => ?_
  refine wp_call_of_spec _ _ (hcal.flush _ _ _ X ?_)
  refine ⟨h, F0, ext, vs, swpSchedRegion h ⋆ R, hm6, hb.dense, hb.delayed_cap_lt, hlen, hw,
    hwat, hnd, hll, hfro, hdm, csep_to_flush hm, ?_⟩
  intro r1 h1 ext1 vs1 m1 hm6_1 hw2a_1 hfr_1 hb1 hlen1 hpres1 hw1 hwat1 hnd1 hll1 hfro1 hdm1
    hcl1 hr1 hfu1 h20_1 h1_1 hgu1 hm1
  dsimp only [Arg.val] at hm1 hm6_1
  have hcmp_h1 : CompactCfgCompat h h1 := CompactCfgCompat.of_cfgEq hfr_1.cfg
  have hfr_c1 : CompactHdrFrame h h1 := CompactHdrFrame.of_dense hfr_1
  have hcv1_eq : h1.cur_vars = h.cur_vars := hfr_1.cur_vars
  have hel1_le : h1.extend_len.toNat ≤ h1.extend_cap.toNat :=
    hfr_1.extend_len.symm ▸ hcmp_h1.extend_cap_eq.symm ▸ hb.extend_len_le
  have hb1_c : CompactHdrBounds h1 :=
    ⟨hb1, hcmp_h1.extend_cap_eq ▸ hb.extend_cap_lt, hel1_le,
      hcmp_h1.delayed_cap_eq ▸ hb.delayed_cap_lt⟩
  have hfd1_eq : vs1.frame_dec = vs.frame_dec := hpres1 .frame_dec (by decide) (by decide)
  have hfd1 : FrameDecOk h1 vs1.frame_dec := fun L h1L hle => by
    rw [hfd1_eq, hcv1_eq]; exact hfd L h1L (Nat.le_trans hle hcl1)
  have hgu_1 : (vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
      (vs1.glue_used[23]?.getD 0#32).toNat ≤ h1.max_vars.toNat + 1 := fun hgin => by
    rw [hgu1, hcmp_h1.max_vars_eq]; exact hgin
  have hm1' : (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
      ArrSet h1 compactArrs vs1 ⋆ swpSchedRegion h1 ⋆ F hp h1 ⋆ R) m1 := by
    rw [hcmp_h1.swpSchedRegion_eq]; exact csep_from_flush hm1
  refine cm_jnz_ne (fun hne1 => head_wp_ret rfl ?_) fun hr1_eq1 => ?_
  · rcases hr1 with rfl | rfl | rfl
    · exact hQ 0#64 h1 ext1 vs1 m1 hm6_1 hw2a_1 hfr_c1 hb1_c hlen1 hw1 hwat1 hnd1 hll1
        hfro1 hfd1 hdm1 hcl1 (Or.inl rfl) (hcv1_eq ▸ Nat.le_refl _) hfu1
        (fun h20 => by cases h20) hgu_1 hm1'
    · exact absurd rfl hne1
    · exact hQ 20#64 h1 ext1 vs1 m1 hm6_1 hw2a_1 hfr_c1 hb1_c hlen1 hw1 hwat1 hnd1 hll1
        hfro1 hfd1 hdm1 hcl1 (Or.inr (Or.inr rfl)) (hcv1_eq ▸ Nat.le_refl _) hfu1 h20_1
        hgu_1 hm1'
  refine cm_ld_hdr (by decide) (FullHdr.slice_cur_vars h1)
      (sep_f1 (sep_f1 (sep_f1 (sep_f1 hm1')))) <|
    cm_jnz_eq (fun _ => head_wp_ret rfl ?_) fun _ => ?_
  · exact hQ 1#64 h1 ext1 vs1 m1 hm6_1 hw2a_1 hfr_c1 hb1_c hlen1 hw1 hwat1 hnd1 hll1
      hfro1 hfd1 hdm1 hcl1 (Or.inr (Or.inl rfl)) (hcv1_eq ▸ Nat.le_refl _) hfu1
      (fun h20 => by cases h20) hgu_1 hm1'
  obtain ⟨_, _, hinc_eq0, _⟩ := h1_1 hr1_eq1
  obtain ⟨F_cur, hw1c⟩ := hw1
  have hmx_1 := hb1_c.dense.max_vars_lt
  have hcv1_le := hb1_c.dense.cur_vars_le
  have hvl1 : vs1.values.length = 2 * h1.max_vars.toNat := hlen1 .values (by decide)
  have hfl1 : vs1.flags.length = h1.max_vars.toNat := hlen1 .flags (by decide)
  have hlv1 : vs1.level.length = h1.max_vars.toNat := hlen1 .level (by decide)
  have hw1_1 : vs1.work_stk1.length = 2 * h1.max_vars.toNat := hlen1 .work_stk1 (by decide)
  have hw2_1 : vs1.work_stk2.length = 2 * h1.max_vars.toNat := hlen1 .work_stk2 (by decide)
  have hcv_2mv : h1.cur_vars.toNat ≤ 2 * h1.max_vars.toNat :=
    Nat.le_trans hcv1_le (Nat.le_mul_of_pos_left _ (by decide))
  have hmp_ok : CompactAssignMapOk h1 vs1.values vs1.flags vs1.level vs1.work_stk1 vs1.work_stk2 :=
    ⟨cm_lt_7fffffff (Nat.lt_of_le_of_lt hcv1_le hmx_1),
     hvl1.symm ▸ Nat.mul_le_mul_left 2 hcv1_le, hvl1.symm ▸ cm_mul2_lt_2p62 hmx_1,
     hfl1.symm ▸ hcv1_le, hfl1.symm ▸ cm_lt_2p62 hmx_1,
     hlv1.symm ▸ hcv1_le, hlv1.symm ▸ cm_lt_2p62 hmx_1,
     hw1_1.symm ▸ hcv_2mv, hw1_1.symm ▸ cm_mul2_lt_2p62 hmx_1,
     hw2_1.symm ▸ hcv_2mv, hw2_1.symm ▸ cm_mul2_lt_2p62 hmx_1⟩
  refine wp_call_of_spec _ _ (hcal.map _ _ _ X ?_)
  refine ⟨h1, vs1, array64 (hp - 2304#64) ext1 ⋆ swpSchedRegion h1 ⋆ R, hmp_ok, hlen1,
    csep_to_callee hm1', fun ncv ws1_2 ws2_2 m2 hws1_2 hws2_2 hbij2 _ hm2 => ?_⟩
  dsimp only [Arg.val] at hbij2 hm2
  let vs2 := { vs1 with work_stk1 := ws1_2, work_stk2 := ws2_2 }
  have hvs2_eq : vs2 = (vs1.set .work_stk1 ws1_2).set .work_stk2 ws2_2 := rfl
  have hlen2 : ArrLensOk h1 compactArrs vs2 := hvs2_eq.symm ▸
    arrLensOk_set (arrLensOk_set hlen1 .work_stk1 ws1_2
      (hws1_2.trans (hlen1 .work_stk1 (by decide))))
      .work_stk2 ws2_2 (hws2_2.trans (hlen1 .work_stk2 (by decide)))
  have hncv_le : ncv.toNat ≤ h1.cur_vars.toNat := hbij2.ncv_le
  have hret1 : Q (1#64, ()) m2 :=
    hQ 1#64 h1 ext1 vs2 m2 hm6_1 hw2a_1 hfr_c1 hb1_c hlen2
      ⟨F_cur, coreWitnessInv_of_work_ext hw1c⟩
      (Proofs.Dense.denseWatchLargeOk_congr hwat1 rfl rfl rfl rfl rfl rfl rfl)
      hnd1 hll1 hfro1 hfd1 hdm1 hcl1 (Or.inr (Or.inl rfl))
      (hcv1_eq ▸ Nat.le_refl _) hfu1 (fun h20 => by cases h20) hgu_1 (csep_from_callee hm2)
  refine cm_jnz_eq (fun _ => head_wp_ret rfl hret1) fun _ => ?_
  refine wp_join0 (fun m2' => m2' = m2 ∧ (0 < h1.cur_level.toNat → PosLevelGuardOk h1 ncv vs2))
    (fun _ m2' ⟨hEq, hguard⟩ => by
      subst hEq; rw [Blocks.get_here]
      exact compact_after_guard_wp hcal hm6_1 hw2a_1 hfr_c1 hb1_c
        hw1c hwat1 hnd1 hll1 hfro1 hfd1 hinc_eq0 hdm1 hcl1 hcv1_eq hfu1 hgu_1
        hbij2 hlen2 hguard hm2 hQ)
    (fun _ hJs => compact_pos_guard_wp hb1_c hlen2 hw1c.cur_level_le hncv_le hm2 hJs hret1)

/-- Canonical FrameCalc WP proof for `kissat_compact` (`compactSpec`). -/
public theorem kissat_compact_wp (Γ : Env)
    (hfl : Γ.Has "kissat_compact_flush_trail" compactFlushSpec)
    (hmp : Γ.Has "kissat_compact_assign_map" compactAssignMapSpec)
    (hre : Γ.Has "kissat_compact_record_extend" compactRecordExtSpec)
    (hmr : Γ.Has "kissat_mark_reason_clauses_impl" Spec.Collect.markReasonsSpec)
    (hbn : Γ.Has "kissat_compact_binaries" compactBinsSpec)
    (hdf : Γ.Has "kissat_defrag_vectors" Learn.defragVectorsSpec)
    (har : Γ.Has "kissat_compact_arena" compactArenaSpec)
    (hvr : Γ.Has "kissat_compact_variables" compactVarsSpec)
    (hqu : Γ.Has "kissat_compact_queue" compactQueueSpec)
    (hhp : Γ.Has "kissat_compact_heap" compactHeapSpec)
    (hrw : Γ.Has "kissat_rewatch_arena" Spec.Collect.rewatchArenaSpec) :
    ∀ a m Q X, compactSpec a m Q X → Func.wp Γ kissat_compact_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6, hb, hlen, hw, hwat, hnd, hll, hfro, hfd, hdm, hm, hQ⟩
  refine kissat_compact_wp_framed Γ compactEmpFrame
    (compactCallees_emp hfl hmp hre hmr hbn hdf har hvr hqu hhp hrw)
    (hp, ()) m Q X
    ⟨h, F0, ext, vs, R, hm6, hb, hlen, hw, hwat, hnd, hll, hfro, hfd, hdm, csep_emp_in hm, ?_⟩
  intro r h' ext' vs' m' hm6' hw2a hfr hb' hlen' hw' hwat' hnd' hll' hfro' hfd' hdm' hcl hr hcv
    hfu h20 hgu hm'
  exact hQ r h' ext' vs' m' hm6' hw2a hfr hb' hlen' hw' hwat' hnd' hll' hfro' hfd' hdm' hcl hr
    hcv hfu h20 hgu (csep_emp_out hm')

end LeanQbe.T.Examples.Kissat.Proofs.Compact
