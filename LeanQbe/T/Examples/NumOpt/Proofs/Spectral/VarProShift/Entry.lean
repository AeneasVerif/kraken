/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.EntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.EntrySlices
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Weights
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.ApplyVec
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Interval.Iv64
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics

/-!
# `NumOpt.Proofs.Spectral.VarProShift.Entry`: `bwen_varpro_shift_apply_bytes` & `ModuleOk`

Verifies the top-level exported `SHF1` applier (`bwen_varpro_shift_apply_bytes`) via `8` compact
`c0_subexpr_slice!` proofs and packages the closed `21`-function module correctness theorem
`bwenVarProShiftModule_ok` (`18` `iv64.h` + `3` `bwen_varpro_shift_apply.h` functions, `<= std3`,
zero `sorry`, zero `maxHeartbeats` overrides).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Entry

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.VarProShift
open LeanQbe.T.Examples.NumOpt.Src.Spectral.VarProShift
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.EntryHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.EntrySlices
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Weights
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.ApplyVec
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem vpSplit_eq (p0 p1 p2 p3 p4 p5 : Val i64) :
    bwen_varpro_shift_apply_bytes_body Val Cont (p0, p1, p2, p3, p4, p5, ()) =
      vpEntrySlice p0 p1 p2 p3 p4 p5 (vpErrBuf p4 p5)
        (vpS1Slice p0 (vpErrProb1 p4 p5) (fun n p ng =>
          vpS2Slice p0 p1 n p ng (vpErrProb2 p4 p5) (fun np =>
            vpS3Slice p2 (vpErrShf p4 p5) (fun mode dHat =>
              vpS4Slice p0 p4 np (vpErrProbX p4 p5) (fun outBwn1 =>
                vpS5Slice p0 n p np (vpErrProbReg p4 p5) (fun offLp =>
                  vpS6Slice p0 p ng offLp (vpErrProbG0 p4 p5) (vpErrProbG1 p4 p5)
                    (vpS7Slice p0 p1 outBwn1 offLp
                      (vpS8 p0 p1 p4 p5 n p np mode dHat outBwn1)))))))) :=
  rfl

/-! ## 1. Direct WP & Pure Arithmetic Micro-Kit + Error-Exit Block Lemmas -/

private theorem bv64_addr_idx8 (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

private theorem bv64_addr_idx4 (base j : BitVec 64) :
    base + j * 4#64 = base + BitVec.ofNat 64 (4 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

private theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem nat_lt_pow64_of_lt56 {a : Nat} (h : a < 2 ^ 56) : a < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem bv64_add_toNat_lt {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_mul_toNat_lt {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

private theorem bv64_add1_lt56 {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 56) :
    (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_trans (Nat.lt_of_le_of_lt hx hn) (by decide))

private theorem bv64_add1_max {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n ≤ bwenMaxDim) :
    (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt (Nat.le_trans hx hn) (by decide))

private theorem np_mul_le_max {n p : Nat} (hn : n ≤ bwenMaxDim) (hp : p ≤ bwenMaxDim) :
    n * p ≤ 1048576 * 1048576 :=
  Nat.mul_le_mul hn hp

private theorem np_mul_lt56 {n p : Nat} (hn : n ≤ bwenMaxDim) (hp : p ≤ bwenMaxDim) :
    n * p < 2 ^ 56 :=
  Nat.lt_of_le_of_lt (np_mul_le_max hn hp) (by decide)

private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨ht, he⟩

private theorem wp_group_unit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [] → Expr Val Cont rs}
    {body : Tup Cont [[]] → Expr Val Cont rs}
    (h : ∀ J : Cont [], (∀ m', wp Γ Q X (cont ()) m' → J () m') → wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) body) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun m' hm' => hJ () m' hm')

private theorem bv64_off0 (p off : BitVec 64) : p + off + 0#64 * 8#64 = p + off := by simp

private theorem bv64_off0_zero (p : BitVec 64) :
    p + 0#64 + 0#64 * 8#64 = p + BitVec.ofNat 64 (8 * 0) := by simp

private theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry

private theorem wp_ld_arr64_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} (i : Nat)
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.load i64 a k) m :=
  ⟨xs[i]'hi, ha ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_ld_arr64_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} (i : Nat)
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.load f64 a k) m :=
  ⟨xs[i]'hi, ha ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_ld_arr32_i32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} (i : Nat)
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (array (t := i32) base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (4 * i))
    (hi : i < xs.length) (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.load i32 a k) m :=
  ⟨xs[i]'hi, ha ▸ loadVal_array (t := i32) (by decide) hi hm, hk⟩

private theorem wp_st_arr64_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} (i : Nat)
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩

private theorem wp_st_arr64_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} (i : Nat)
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩

private theorem list_set8_eq {α : Type} (xs : List α) (h8 : xs.length = 8)
    (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    (((((((xs.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6 v6).set 7 v7 =
      [v0, v1, v2, v3, v4, v5, v6, v7] := by
  match xs, h8 with
  | [_, _, _, _, _, _, _, _], _ => rfl

private theorem list_len_lt8 {α : Type} {xs : List α} (h8 : xs.length = 8) {i : Nat} (hi : i < 8) :
    i < xs.length := h8 ▸ hi

private theorem ret0_of_hdr_body {probPtr shfPtr workPtr : BitVec 64}
    {pb sb wb : List UInt8} {hdrWs' outWs' : List (BitVec 64)} {R : Mem 64 → Prop} {m' : Mem 64}
    {Q : Post [i64]}
    (hfit : 64 + pb.length ≤ wb.length) (hhdrL : hdrWs'.length = 8)
    (houtL : outWs'.length * 8 = pb.length) (hwb60 : wb.length < 2 ^ 60)
    (hm' : (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ array64 workPtr hdrWs' ⋆
      array64 (workPtr + 64#64) outWs' ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenVarProShiftWitness pb sb wb') → Q (rc, ()) m') :
    Q (0#64, ()) m' := by
  obtain ⟨hlen', _, _, hjoin⟩ :=
    work_rejoin_hdr_body (workPtr := workPtr) (wb := wb) hfit hhdrL houtL hwb60
  refine hQ 0#64 _ m' hlen' (Or.inl rfl) ?_ (fun h => absurd h (by decide))
  rw [← hjoin]; exact fperm% hm'

private theorem wp_err_buf {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr shfPtr workPtr wlen : BitVec 64}
    {pb sb wb : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hwl : wlen.toNat = wb.length) (hwb60 : wb.length < 2 ^ 60)
    (hm : (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ bytes workPtr wb ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenVarProShiftWitness pb sb wb') → Q (rc, ()) m') :
    wp Γ Q X (vpErrBuf workPtr wlen) m := by
  unfold vpErrBuf; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  have hRet0 : Q (0#64, ()) m :=
    hQ 0#64 wb m rfl (Or.inl rfl) hm (fun h => absurd h (by decide))
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hRet0); fsteps_straight
  refine wp_jnz_split (fun hw64B => ?_) (fun _ => by fsteps_straight; exact hRet0); fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hRet0)
  have hw64 : 64 ≤ wb.length := hwl ▸ decide_eq_true_iff.mp hw64B
  obtain ⟨hdrWs, hhdrL, _, hsp⟩ := work_split_hdr_only hw64 hwb60 (workPtr := workPtr)
  rw [hsp] at hm
  have hm0 : (array64 workPtr hdrWs ⋆
      (bytes probPtr pb ⋆ bytes shfPtr sb ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R)) m := fperm% hm
  fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 0 hm0 (bv64_off0_zero _) (list_len_lt8 hhdrL (by decide)) fun m1 hm1 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 1 hm1 (bv64_off0 _ _) (by simp [hhdrL]) fun m2 hm2 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 2 hm2 (bv64_off0 _ _) (by simp [hhdrL]) fun m3 hm3 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 3 hm3 (bv64_off0 _ _) (by simp [hhdrL]) fun m4 hm4 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 4 hm4 (bv64_off0 _ _) (by simp [hhdrL]) fun m5 hm5 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 5 hm5 (bv64_off0 _ _) (by simp [hhdrL]) fun m6 hm6 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 6 hm6 (bv64_off0 _ _) (by simp [hhdrL]) fun m7 hm7 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 7 hm7 (bv64_off0 _ _) (by simp [hhdrL]) fun m8 hm8 => ?_
  fsteps_straight; dsimp only [Arg.val] at hm8; rw [list_set8_eq hdrWs hhdrL] at hm8
  obtain ⟨hlen', hjoin⟩ := work_rejoin_hdr_only hw64
    (hdrWs' := [0#64, 0x7FF0000000000000#64, 0x7FF0000000000000#64, 0x7FF0000000000000#64,
      1#64, 0#64, 0#64, 0#64]) rfl hwb60 (workPtr := workPtr)
  refine hQ 0#64 _ m8 hlen' (Or.inl rfl) ?_ (fun h => absurd h (by decide))
  rw [← hjoin]; exact fperm% hm8

private theorem wp_err_prob {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr shfPtr workPtr wlen : BitVec 64}
    {pb sb wb : List UInt8} {hdrWs outWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (_hworkNe : workPtr ≠ 0#64) (_hworkAl : (workPtr &&& 7#64) = 0#64)
    (_hwl : wlen.toNat = wb.length) (hfit : 64 + pb.length ≤ wb.length)
    (hhdrL : hdrWs.length = 8) (houtL : outWs.length * 8 = pb.length)
    (hwb60 : wb.length < 2 ^ 60)
    (hm : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenVarProShiftWitness pb sb wb') → Q (rc, ()) m') :
    wp Γ Q X (vpErrProb1 workPtr wlen) m := by
  have hm0 : (array64 workPtr hdrWs ⋆ (bytes probPtr pb ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R)) m :=
    fperm% hm
  unfold vpErrProb1; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  have hRet0 : Q (0#64, ()) m := ret0_of_hdr_body hfit hhdrL houtL hwb60 (fperm% hm) hQ
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hRet0); fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hRet0); fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hRet0); fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 0 hm0 (bv64_off0_zero _) (list_len_lt8 hhdrL (by decide)) fun m1 hm1 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 1 hm1 (bv64_off0 _ _) (by simp [hhdrL]) fun m2 hm2 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 2 hm2 (bv64_off0 _ _) (by simp [hhdrL]) fun m3 hm3 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 3 hm3 (bv64_off0 _ _) (by simp [hhdrL]) fun m4 hm4 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 4 hm4 (bv64_off0 _ _) (by simp [hhdrL]) fun m5 hm5 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 5 hm5 (bv64_off0 _ _) (by simp [hhdrL]) fun m6 hm6 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 6 hm6 (bv64_off0 _ _) (by simp [hhdrL]) fun m7 hm7 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 7 hm7 (bv64_off0 _ _) (by simp [hhdrL]) fun m8 hm8 => ?_
  fsteps_straight; dsimp only [Arg.val] at hm8; rw [list_set8_eq hdrWs hhdrL] at hm8
  exact ret0_of_hdr_body hfit rfl houtL hwb60 (fperm% hm8) hQ

private theorem wp_err_shf {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr shfPtr workPtr wlen : BitVec 64}
    {pb sb wb : List UInt8} {hdrWs outWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (_hworkNe : workPtr ≠ 0#64) (_hworkAl : (workPtr &&& 7#64) = 0#64)
    (_hwl : wlen.toNat = wb.length) (hfit : 64 + pb.length ≤ wb.length)
    (hhdrL : hdrWs.length = 8) (houtL : outWs.length * 8 = pb.length)
    (hwb60 : wb.length < 2 ^ 60)
    (hm : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenVarProShiftWitness pb sb wb') → Q (rc, ()) m') :
    wp Γ Q X (vpErrShf workPtr wlen) m := by
  have hm0 : (array64 workPtr hdrWs ⋆ (bytes probPtr pb ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R)) m :=
    fperm% hm
  unfold vpErrShf; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  have hRet0 : Q (0#64, ()) m := ret0_of_hdr_body hfit hhdrL houtL hwb60 (fperm% hm) hQ
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hRet0); fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hRet0); fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hRet0); fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 0 hm0 (bv64_off0_zero _) (list_len_lt8 hhdrL (by decide)) fun m1 hm1 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 1 hm1 (bv64_off0 _ _) (by simp [hhdrL]) fun m2 hm2 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 2 hm2 (bv64_off0 _ _) (by simp [hhdrL]) fun m3 hm3 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 3 hm3 (bv64_off0 _ _) (by simp [hhdrL]) fun m4 hm4 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 4 hm4 (bv64_off0 _ _) (by simp [hhdrL]) fun m5 hm5 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 5 hm5 (bv64_off0 _ _) (by simp [hhdrL]) fun m6 hm6 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 6 hm6 (bv64_off0 _ _) (by simp [hhdrL]) fun m7 hm7 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 7 hm7 (bv64_off0 _ _) (by simp [hhdrL]) fun m8 hm8 => ?_
  fsteps_straight; dsimp only [Arg.val] at hm8; rw [list_set8_eq hdrWs hhdrL] at hm8
  exact ret0_of_hdr_body hfit rfl houtL hwb60 (fperm% hm8) hQ

private theorem wp_err_nonfin {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr shfPtr workPtr wlen : BitVec 64}
    {pb sb wb : List UInt8} {hdrWs outWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (_hworkNe : workPtr ≠ 0#64) (_hworkAl : (workPtr &&& 7#64) = 0#64)
    (_hwl : wlen.toNat = wb.length) (hfit : 64 + pb.length ≤ wb.length)
    (hhdrL : hdrWs.length = 8) (houtL : outWs.length * 8 = pb.length)
    (hwb60 : wb.length < 2 ^ 60)
    (hm : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenVarProShiftWitness pb sb wb') → Q (rc, ()) m') :
    wp Γ Q X (vpErrNonfin workPtr wlen) m := by
  have hm0 : (array64 workPtr hdrWs ⋆ (bytes probPtr pb ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R)) m :=
    fperm% hm
  unfold vpErrNonfin; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  have hRet0 : Q (0#64, ()) m := ret0_of_hdr_body hfit hhdrL houtL hwb60 (fperm% hm) hQ
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hRet0); fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hRet0); fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => by fsteps_straight; exact hRet0); fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 0 hm0 (bv64_off0_zero _) (list_len_lt8 hhdrL (by decide)) fun m1 hm1 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 1 hm1 (bv64_off0 _ _) (by simp [hhdrL]) fun m2 hm2 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 2 hm2 (bv64_off0 _ _) (by simp [hhdrL]) fun m3 hm3 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 3 hm3 (bv64_off0 _ _) (by simp [hhdrL]) fun m4 hm4 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 4 hm4 (bv64_off0 _ _) (by simp [hhdrL]) fun m5 hm5 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 5 hm5 (bv64_off0 _ _) (by simp [hhdrL]) fun m6 hm6 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 6 hm6 (bv64_off0 _ _) (by simp [hhdrL]) fun m7 hm7 => ?_
  fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
  refine wp_st_arr64_i64 7 hm7 (bv64_off0 _ _) (by simp [hhdrL]) fun m8 hm8 => ?_
  fsteps_straight; dsimp only [Arg.val] at hm8; rw [list_set8_eq hdrWs hhdrL] at hm8
  exact ret0_of_hdr_body hfit rfl houtL hwb60 (fperm% hm8) hQ

/-! ## 2. Slice WP Proofs (`vpEntrySlice` .. `vpS7Slice` + `vpS8`) -/

private theorem vp_entry_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen shfPtr slen workPtr wlen : BitVec 64}
    {pb sb wb : List UInt8} {m : Mem 64} {kErr kNext : Expr Val Cont [i64]}
    (hpl : plen.toNat = pb.length) (hsl : slen.toNat = sb.length) (hwl : wlen.toNat = wb.length)
    (hErr : wp Γ Q X kErr m)
    (hNext : workPtr ≠ 0#64 → (workPtr &&& 7#64) = 0#64 →
      pb.length % 8 = 0 → 64 ≤ pb.length → sb.length = 32 → 64 + pb.length ≤ wb.length →
      wp Γ Q X kNext m) :
    wp Γ Q X (vpEntrySlice probPtr plen shfPtr slen workPtr wlen kErr kNext) m := by
  unfold vpEntrySlice; fsteps_straight
  refine wp_group_unit fun Jerr hJerr => ?_; fsteps_straight
  have hJe : Jerr () m := hJerr m hErr; clear hJerr
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun _ => ?_); fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun _ => ?_); fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hwNeB => ?_); fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hallAlB => ?_); fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hplAlB => ?_); fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hpl64B => ?_); fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hsl32B => ?_); fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hwl64B => ?_); fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hfitB => ?_); fsteps_straight
  have hworkNe : workPtr ≠ 0#64 := fun h => Bool.false_ne_true (hwNeB.symm.trans (beq_iff_eq.mpr h))
  have hallAl : (((probPtr ||| shfPtr) ||| workPtr) &&& 7#64) = 0#64 := by simpa [bne] using hallAlB
  have hworkAl : (workPtr &&& 7#64) = 0#64 := bv64_or_and7_zero_right hallAl
  have hplenMod : pb.length % 8 = 0 :=
    hpl ▸ mod8_of_and7_eq_zero (by simpa [bne] using hplAlB)
  have hpb64 : 64 ≤ pb.length := hpl ▸ Nat.le_of_not_lt (decide_eq_false_iff_not.mp hpl64B)
  have hsb32 : sb.length = 32 := by
    have h : slen = 32#64 := by simpa [bne] using hsl32B
    rw [← hsl, h]; rfl
  have hwb64 : 64 ≤ wb.length := hwl ▸ Nat.le_of_not_lt (decide_eq_false_iff_not.mp hwl64B)
  have hfit : 64 + pb.length ≤ wb.length := by
    have hsub : (wlen - 64#64).toNat = wlen.toNat - 64 :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hwl.symm ▸ hwb64))
    have hle : plen.toNat ≤ (wlen - 64#64).toNat :=
      Nat.le_of_not_lt (decide_eq_false_iff_not.mp hfitB)
    rw [hsub, hpl, hwl] at hle
    exact Nat.add_comm pb.length 64 ▸ Nat.add_le_of_le_sub hwb64 hle
  exact hNext hworkNe hworkAl hplenMod hpb64 hsb32 hfit

private theorem vp_s1_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr : BitVec 64} {pws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {kErr : Expr Val Cont [i64]}
    {kNext : Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hp8 : 8 ≤ pws.length) (hm : (array64 probPtr pws ⋆ R) m)
    (hErr : wp Γ Q X kErr m)
    (hNext : ∀ (nBV pBV ngBV : BitVec 64),
      2 ≤ nBV.toNat → nBV.toNat ≤ bwenMaxDim →
      1 ≤ pBV.toNat → pBV.toNat ≤ bwenMaxDim → ngBV.toNat ≤ pBV.toNat →
      pws.getD 0 0#64 = bwenWireMagic → pws.getD 1 0#64 = bwenWireVersion →
      pws.getD 2 0#64 = nBV → pws.getD 3 0#64 = pBV → pws.getD 4 0#64 = ngBV →
      pws.getD 5 0#64 = 0#64 →
      wp Γ Q X (kNext nBV pBV ngBV) m) :
    wp Γ Q X (vpS1Slice probPtr kErr kNext) m := by
  have hlt : ∀ i, i < 8 → i < pws.length := fun _ hi => Nat.lt_of_lt_of_le hi hp8
  unfold vpS1Slice; fsteps_straight
  refine wp_ld_arr64_i64 2 hm (bv64_off0 _ _) (hlt 2 (by decide)) ?_; fsteps_straight
  refine wp_ld_arr64_i64 3 hm (bv64_off0 _ _) (hlt 3 (by decide)) ?_; fsteps_straight
  refine wp_ld_arr64_i64 4 hm (bv64_off0 _ _) (hlt 4 (by decide)) ?_; fsteps_straight
  refine wp_group_unit fun Jerr hJerr => ?_; fsteps_straight
  have hJe : Jerr () m := hJerr m hErr; clear hJerr
  refine wp_ld_arr64_i64 0 hm (bv64_off0_zero _) (hlt 0 (by decide)) ?_; fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hmagB => ?_); fsteps_straight
  refine wp_ld_arr64_i64 1 hm (bv64_off0 _ _) (hlt 1 (by decide)) ?_; fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hverB => ?_); fsteps_straight
  refine wp_ld_arr64_i64 5 hm (bv64_off0 _ _) (hlt 5 (by decide)) ?_; fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hflB => ?_); fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hn2B => ?_); fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hnMB => ?_); fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hp0B => ?_); fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hpMB => ?_); fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hngB => ?_); fsteps_straight
  have g0 := getElem_eq_getD pws 0#64 (hlt 0 (by decide)) rfl
  have g1 := getElem_eq_getD pws 0#64 (hlt 1 (by decide)) rfl
  have g2 := getElem_eq_getD pws 0#64 (hlt 2 (by decide)) rfl
  have g3 := getElem_eq_getD pws 0#64 (hlt 3 (by decide)) rfl
  have g4 := getElem_eq_getD pws 0#64 (hlt 4 (by decide)) rfl
  have g5 := getElem_eq_getD pws 0#64 (hlt 5 (by decide)) rfl
  have hmag : pws.getD 0 0#64 = bwenWireMagic := g0 ▸ (by simpa [bne, bwenWireMagic] using hmagB)
  have hver : pws.getD 1 0#64 = bwenWireVersion :=
    g1 ▸ (by simpa [bne, bwenWireVersion] using hverB)
  have hfl : pws.getD 5 0#64 = 0#64 := g5 ▸ (by simpa [bne] using hflB)
  have hn2 : 2 ≤ (pws[2]'(hlt 2 (by decide))).toNat :=
    Nat.le_of_not_lt (decide_eq_false_iff_not.mp hn2B)
  have hnM : (pws[2]'(hlt 2 (by decide))).toNat ≤ bwenMaxDim :=
    Nat.le_of_not_lt (decide_eq_false_iff_not.mp hnMB)
  have hp1 : 1 ≤ (pws[3]'(hlt 3 (by decide))).toNat :=
    Nat.pos_of_ne_zero fun hz =>
      Bool.false_ne_true (hp0B.symm.trans (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq hz)))
  have hpM : (pws[3]'(hlt 3 (by decide))).toNat ≤ bwenMaxDim :=
    Nat.le_of_not_lt (decide_eq_false_iff_not.mp hpMB)
  have hng : (pws[4]'(hlt 4 (by decide))).toNat ≤ (pws[3]'(hlt 3 (by decide))).toNat :=
    Nat.le_of_not_lt (decide_eq_false_iff_not.mp hngB)
  exact hNext _ _ _ hn2 hnM hp1 hpM hng hmag hver g2.symm g3.symm g4.symm hfl

private theorem vp_s2_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen nBV pBV ngBV : BitVec 64} {pws : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} {kErr : Expr Val Cont [i64]} {kNext : Val i64 → Expr Val Cont [i64]}
    (hn2 : 2 ≤ nBV.toNat) (hnM : nBV.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ bwenMaxDim) (hng : ngBV.toNat ≤ pBV.toNat)
    (hp8 : 8 ≤ pws.length) (hplen : plen.toNat = pws.length * 8)
    (hm : (array64 probPtr pws ⋆ R) m)
    (hErr : wp Γ Q X kErr m)
    (hNext : ∀ (npBV : BitVec 64),
      npBV.toNat = nBV.toNat * pBV.toNat →
      pws.length * 8 = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat →
      (pws.getD 7 0#64).toNat = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat →
      wp Γ Q X (kNext npBV) m) :
    wp Γ Q X (vpS2Slice probPtr plen nBV pBV ngBV kErr kNext) m := by
  have hmul : nBV.toNat * pBV.toNat ≤ 1048576 * 1048576 := np_mul_le_max hnM hpM
  have hnp : (nBV * pBV).toNat = nBV.toNat * pBV.toNat :=
    bv64_mul_toNat_lt (Nat.lt_of_le_of_lt hmul (by decide))
  have hszEq := bwenProbBytesSize_eq_of_valid (Nat.le_trans (by decide) hn2) hnM hp1 hpM hng
  have hbase : ((64 : BitVec 64) + nBV * pBV * 8 + nBV * 8 + pBV * 40).toNat =
      64 + nBV.toNat * pBV.toNat * 8 + nBV.toNat * 8 + pBV.toNat * 40 := by
    have hnp8 : (nBV * pBV * (8 : BitVec 64)).toNat = nBV.toNat * pBV.toNat * 8 := by
      rw [BitVec.toNat_mul, hnp, show (8 : BitVec 64).toNat = 8 from rfl]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hmul) (by decide))
    have hn8 : (nBV * (8 : BitVec 64)).toNat = nBV.toNat * 8 := by
      rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hnM) (by decide))
    have hp40 : (pBV * (40 : BitVec 64)).toNat = pBV.toNat * 40 := by
      rw [BitVec.toNat_mul, show (40 : BitVec 64).toNat = 40 from rfl]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 40 hpM) (by decide))
    have h1 : ((64 : BitVec 64) + nBV * pBV * 8).toNat = 64 + nBV.toNat * pBV.toNat * 8 := by
      rw [BitVec.toNat_add, show (64 : BitVec 64).toNat = 64 from rfl, hnp8]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hmul) 64) (by decide))
    have h2 : ((64 : BitVec 64) + nBV * pBV * 8 + nBV * 8).toNat =
        64 + nBV.toNat * pBV.toNat * 8 + nBV.toNat * 8 := by
      rw [BitVec.toNat_add, h1, hn8]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hmul) 64)
        (Nat.mul_le_mul_right 8 hnM)) (by decide))
    rw [BitVec.toNat_add, h2, hp40]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hmul) 64)
      (Nat.mul_le_mul_right 8 hnM)) (Nat.mul_le_mul_right 40 hpM)) (by decide))
  unfold vpS2Slice; fsteps_straight
  refine wp_join_same_eb (ts := [i64])
    (fun (pexp, ()) => pexp.toNat = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat)
    (fun Jp hJp => ?_) (fun _ (pexp, ()) hpexpEq => ?_)
  · fsteps_straight
    refine wp_jnz_split (fun hngPosB => ?_) (fun hng0B => ?_)
    · fsteps_straight
      have hngPos : 0 < ngBV.toNat := decide_eq_true_iff.mp hngPosB
      have hngM : ngBV.toNat ≤ bwenMaxDim := Nat.le_trans hng hpM
      have hng1 : (ngBV + (1 : BitVec 64)).toNat = ngBV.toNat + 1 :=
        bv64_add1_toNat ngBV
          (Nat.lt_of_le_of_lt (Nat.add_le_add_right hngM 1) (by decide : bwenMaxDim + 1 < 2 ^ 64))
      have hng1_4 : ((ngBV + (1 : BitVec 64)) * 4).toNat = (ngBV.toNat + 1) * 4 := by
        rw [BitVec.toNat_mul, hng1, show (4 : BitVec 64).toNat = 4 from rfl]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
          (Nat.mul_le_mul_right 4 (Nat.add_le_add_right hngM 1)) (by decide))
      have hng_4 : (ngBV * (4 : BitVec 64)).toNat = ngBV.toNat * 4 := by
        rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 4 hngM) (by decide))
      have ha1 : (((ngBV + (1 : BitVec 64)) * 4 + 7) &&& ~~~(7 : BitVec 64)).toNat =
          bwenAlign8 ((ngBV.toNat + 1) * 4) := by
        have h := bwenAlign8_bv_eq ((ngBV + (1 : BitVec 64)) * 4) (by
          rw [hng1_4]
          exact Nat.lt_of_le_of_lt (Nat.add_le_add_right
            (Nat.mul_le_mul_right 4 (Nat.add_le_add_right hngM 1)) 7)
            (by decide : (bwenMaxDim + 1) * 4 + 7 < 2 ^ 64))
        rwa [hng1_4] at h
      have ha2 : ((ngBV * (4 : BitVec 64) + 7) &&& ~~~(7 : BitVec 64)).toNat =
          bwenAlign8 (ngBV.toNat * 4) := by
        have h := bwenAlign8_bv_eq (ngBV * (4 : BitVec 64)) (by
          rw [hng_4]
          exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hngM) 7)
            (by decide : bwenMaxDim * 4 + 7 < 2 ^ 64))
        rwa [hng_4] at h
      have hng8 : (ngBV * (8 : BitVec 64)).toNat = ngBV.toNat * 8 := by
        rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hngM) (by decide))
      have ha1Le : bwenAlign8 ((ngBV.toNat + 1) * 4) ≤ (bwenMaxDim + 1) * 4 + 7 := by
        unfold bwenAlign8
        exact Nat.le_trans (Nat.div_mul_le_self _ 8)
          (Nat.add_le_add_right (Nat.mul_le_mul_right 4 (Nat.add_le_add_right hngM 1)) 7)
      have ha2Le : bwenAlign8 (ngBV.toNat * 4) ≤ bwenMaxDim * 4 + 7 := by
        unfold bwenAlign8
        exact Nat.le_trans (Nat.div_mul_le_self _ 8)
          (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hngM) 7)
      have hbaseLe : 64 + nBV.toNat * pBV.toNat * 8 + nBV.toNat * 8 + pBV.toNat * 40 ≤
          64 + 1048576 * 1048576 * 8 + 1048576 * 8 + 1048576 * 40 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hmul) 64)
          (Nat.mul_le_mul_right 8 hnM)) (Nat.mul_le_mul_right 40 hpM)
      refine hJp _ ?_; dsimp only
      rw [hszEq, ite_eq_left hngPos]; unfold bwenWireHdrBytes
      have hs1 : (((64 : BitVec 64) + nBV * pBV * 8 + nBV * 8 + pBV * 40) +
          (((ngBV + 1) * 4 + 7) &&& ~~~(7 : BitVec 64))).toNat =
          64 + nBV.toNat * pBV.toNat * 8 + nBV.toNat * 8 + pBV.toNat * 40 +
            bwenAlign8 ((ngBV.toNat + 1) * 4) := by
        rw [BitVec.toNat_add, hbase, ha1]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hbaseLe ha1Le) (by decide))
      have hs2 : (((64 : BitVec 64) + nBV * pBV * 8 + nBV * 8 + pBV * 40) +
          (((ngBV + 1) * 4 + 7) &&& ~~~(7 : BitVec 64)) +
          ((ngBV * 4 + 7) &&& ~~~(7 : BitVec 64))).toNat =
          64 + nBV.toNat * pBV.toNat * 8 + nBV.toNat * 8 + pBV.toNat * 40 +
            bwenAlign8 ((ngBV.toNat + 1) * 4) + bwenAlign8 (ngBV.toNat * 4) := by
        rw [BitVec.toNat_add, hs1, ha2]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
          (Nat.add_le_add (Nat.add_le_add hbaseLe ha1Le) ha2Le) (by decide))
      rw [BitVec.toNat_add, hs2, hng8]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hbaseLe ha1Le) ha2Le)
          (Nat.mul_le_mul_right 8 hngM)) (by decide))
    · fsteps_straight
      have hng0 : ¬(0 < ngBV.toNat) := decide_eq_false_iff_not.mp hng0B
      refine hJp _ ?_; dsimp only; rw [hszEq, ite_eq_right hng0]; exact hbase
  · dsimp only [Blocks.get] at *; fsteps_straight
    refine wp_group_unit fun Jerr hJerr => ?_; fsteps_straight
    have hJe : Jerr () m := hJerr m hErr; clear hJerr
    have h7lt : 7 < pws.length := Nat.lt_of_lt_of_le (by decide) hp8
    refine wp_ld_arr64_i64 7 hm (bv64_off0 _ _) h7lt ?_; fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun htotB => ?_); fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hplB => ?_); fsteps_straight
    have htot : pws[7]'h7lt = pexp := by simpa [bne] using htotB
    have hplEq : plen = pexp := by simpa [bne] using hplB
    have g7 := getElem_eq_getD pws 0#64 h7lt rfl
    exact hNext (nBV * pBV) hnp (by rw [← hplen, hplEq, hpexpEq])
      (by rw [← g7, htot, hpexpEq])

private theorem vp_s3_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {shfPtr : BitVec 64} {sws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {kErr : Expr Val Cont [i64]} {kNext : Val i64 → Val f64 → Expr Val Cont [i64]}
    (hswL : sws.length = 4) (hm : (array64 shfPtr sws ⋆ R) m)
    (hErr : wp Γ Q X kErr m)
    (hNext : ∀ (modeBV deltaHatBit deltaMaxBit : BitVec 64) (mode : ShiftMode),
      sws.getD 0 0#64 = shf1WireMagic →
      (sws.getD 1 0#64 &&& 0xFFFFFFFF#64) = shf1WireVersion →
      sws.getD 1 0#64 >>> 32#64 = modeBV →
      decodeShiftMode modeBV.toNat = some mode →
      modeBV = BitVec.ofNat 64 (shiftModeToNat mode) →
      sws.getD 2 0#64 = deltaHatBit →
      sws.getD 3 0#64 = deltaMaxBit →
      f64IsFinite deltaHatBit = true → f64IsFinite deltaMaxBit = true →
      0 ≤ f64ValRat deltaMaxBit → f64ValRat deltaMaxBit ≤ shf1MaxDelta →
      (f64ValRat deltaHatBit).abs ≤ f64ValRat deltaMaxBit →
      wp Γ Q X (kNext modeBV deltaHatBit) m) :
    wp Γ Q X (vpS3Slice shfPtr kErr kNext) m := by
  have hlt : ∀ i, i < 4 → i < sws.length := fun _ hi => hswL.symm ▸ hi
  unfold vpS3Slice; fsteps_straight
  refine wp_ld_arr64_i64 1 hm (bv64_off0 _ _) (hlt 1 (by decide)) ?_; fsteps_straight
  refine wp_ld_arr64_i64 2 hm (bv64_off0 _ _) (hlt 2 (by decide)) ?_; fsteps_straight
  refine wp_ld_arr64_i64 3 hm (bv64_off0 _ _) (hlt 3 (by decide)) ?_; fsteps_straight
  refine wp_group_unit fun Jerr hJerr => ?_; fsteps_straight
  have hJe : Jerr () m := hJerr m hErr; clear hJerr
  refine wp_ld_arr64_i64 0 hm (bv64_off0_zero _) (hlt 0 (by decide)) ?_; fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hmagB => ?_); fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hverB => ?_); fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hmLeB => ?_); fsteps_straight
  refine wp_jnz_split (fun hdHatFB => ?_) (fun _ => by fsteps_straight; exact hJe); fsteps_straight
  refine wp_jnz_split (fun hdMaxFB => ?_) (fun _ => by fsteps_straight; exact hJe); fsteps_straight
  refine wp_jnz_split (fun hdMax0B => ?_) (fun _ => by fsteps_straight; exact hJe); fsteps_straight
  refine wp_jnz_split (fun hdMax4B => ?_) (fun _ => by fsteps_straight; exact hJe); fsteps_straight
  refine wp_jnz_split (fun hdAbsB => ?_) (fun _ => by fsteps_straight; exact hJe); fsteps_straight
  have g0 := getElem_eq_getD sws 0#64 (hlt 0 (by decide)) rfl
  have g1 := getElem_eq_getD sws 0#64 (hlt 1 (by decide)) rfl
  have g2 := getElem_eq_getD sws 0#64 (hlt 2 (by decide)) rfl
  have g3 := getElem_eq_getD sws 0#64 (hlt 3 (by decide)) rfl
  have hmag : sws.getD 0 0#64 = shf1WireMagic := g0 ▸ (by simpa [bne, shf1WireMagic] using hmagB)
  have hver : (sws.getD 1 0#64 &&& 0xFFFFFFFF#64) = shf1WireVersion :=
    g1 ▸ (by simpa [bne, shf1WireVersion] using hverB)
  have hmLe : (sws[1]'(hlt 1 (by decide)) >>> 32#64).toNat ≤ 1 :=
    Nat.le_of_not_lt (decide_eq_false_iff_not.mp hmLeB)
  obtain ⟨mode, hdecM, hnatM⟩ := decodeShiftMode_of_le_one hmLe
  have hmBV : (sws[1]'(hlt 1 (by decide)) >>> 32#64) = BitVec.ofNat 64 (shiftModeToNat mode) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hnatM,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hmLe (by decide : 1 < 2 ^ 64))]
  have hdHatF : f64IsFinite (sws[2]'(hlt 2 (by decide))) = true :=
    (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp hdHatFB)
  have hdMaxF : f64IsFinite (sws[3]'(hlt 3 (by decide))) = true :=
    (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp hdMaxFB)
  have hdMax0 : 0 ≤ f64ValRat (sws[3]'(hlt 3 (by decide))) := by
    have h := (fcmpLeaf_eq_rat_ge hdMaxF f64IsFinite_zero).mp hdMax0B
    rwa [f64ValRat_zero] at h
  have hdMax4 : f64ValRat (sws[3]'(hlt 3 (by decide))) ≤ shf1MaxDelta := by
    have h := (fcmpLeaf_eq_rat_le hdMaxF f64IsFinite_four).mp hdMax4B
    rwa [f64ValRat_four] at h
  have hdAbs : (f64ValRat (sws[2]'(hlt 2 (by decide)))).abs ≤
      f64ValRat (sws[3]'(hlt 3 (by decide))) := by
    have habsF : f64IsFinite (sws[2]'(hlt 2 (by decide)) &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
      rw [f64IsFinite_fabs]; exact hdHatF
    have h := (fcmpLeaf_eq_rat_le habsF hdMaxF).mp hdAbsB
    rwa [f64ValRat_fabs] at h
  exact hNext _ _ _ mode hmag hver (g1 ▸ rfl) hdecM hmBV g2.symm g3.symm
    hdHatF hdMaxF hdMax0 hdMax4 hdAbs

private theorem bv64_addr_64_idx8 (base xk : BitVec 64) (hxk : xk.toNat < 2 ^ 56) :
    base + 64#64 + xk * 8#64 = base + BitVec.ofNat 64 (8 * (8 + xk.toNat)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  have h8 : (xk * 8#64).toNat = xk.toNat * 8 :=
    bv64_mul_toNat_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.le_of_lt hxk)) (by decide))
  rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, h8, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_right 8 (Nat.le_of_lt hxk)) 64) (by decide)),
    Nat.mul_add, Nat.mul_comm 8 xk.toNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_right 8 (Nat.le_of_lt hxk)) 64) (by decide))]

private theorem vp_s4_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr workPtr npBV : BitVec 64} {pws outWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {kErr : Expr Val Cont [i64]} {kNext : Val i64 → Expr Val Cont [i64]}
    (hnpLt : npBV.toNat < 2 ^ 56) (hplen : 8 + npBV.toNat ≤ pws.length)
    (houtL : outWs.length = pws.length)
    (hm : (array64 probPtr pws ⋆ array64 (workPtr + 64#64) outWs ⋆ R) m)
    (hErr : ∀ (outWs' : List (BitVec 64)) (m' : Mem 64),
      outWs'.length = pws.length →
      (array64 probPtr pws ⋆ array64 (workPtr + 64#64) outWs' ⋆ R) m' → wp Γ Q X kErr m')
    (hNext : ∀ (outWs' : List (BitVec 64)) (m' : Mem 64),
      outWs'.length = pws.length →
      (array64 probPtr pws ⋆ array64 (workPtr + 64#64) outWs' ⋆ R) m' →
      (∀ k < npBV.toNat,
        f64IsFinite (pws.getD (8 + k) 0#64) = true ∧
        outWs'.getD (8 + k) 0#64 = pws.getD (8 + k) 0#64) →
      wp Γ Q X (kNext (workPtr + 64#64)) m') :
    wp Γ Q X (vpS4Slice probPtr workPtr npBV kErr kNext) m := by
  unfold vpS4Slice; fsteps_straight
  refine wp_loop_inv (ts := [i64])
    (fun (xk, ()) mL =>
      ∃ outCur : List (BitVec 64),
        outCur.length = pws.length ∧
        (array64 probPtr pws ⋆ array64 (workPtr + 64#64) outCur ⋆ R) mL ∧
        xk.toNat ≤ npBV.toNat ∧
        ∀ k < xk.toNat,
          f64IsFinite (pws.getD (8 + k) 0#64) = true ∧
          outCur.getD (8 + k) 0#64 = pws.getD (8 + k) 0#64)
    (fun (xk, ()) _ => npBV.toNat - xk.toNat)
    (fun J4 hJ4 => by
      fsteps_straight
      exact hJ4 (0#64, ()) m
        ⟨outWs, houtL, hm, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun J4 (xk, ()) mL ⟨outCur, houtCurL, hmL, hxkLe, hxkPrev⟩ ih => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hltB => ?_) (fun hgeB => ?_)
  · have hlt : xk.toNat < npBV.toNat := decide_eq_true_iff.mp hltB
    have hxk56 : xk.toNat < 2 ^ 56 := Nat.lt_trans hlt hnpLt
    have h8xkP : 8 + xk.toNat < pws.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt 8) hplen
    have h8xkO : 8 + xk.toNat < outCur.length := houtCurL.symm ▸ h8xkP
    have hmP : (array64 probPtr pws ⋆ (array64 (workPtr + 64#64) outCur ⋆ R)) mL := fperm% hmL
    fsteps_straight
    refine wp_ld_arr64_f64 (8 + xk.toNat) hmP (bv64_addr_64_idx8 probPtr xk hxk56) h8xkP ?_
    fsteps_straight
    refine wp_jnz_split (fun hfinB => ?_)
      (fun _ => by fsteps_straight; exact hErr outCur mL houtCurL hmL)
    fsteps_straight
    have hmOut : (array64 (workPtr + 64#64) outCur ⋆ (array64 probPtr pws ⋆ R)) mL := fperm% hmL
    refine wp_st_arr64_f64 (8 + xk.toNat) hmOut
      (bv64_addr_64_idx8 (workPtr + 64#64) xk hxk56) h8xkO fun m' hm' => ?_
    dsimp only [Arg.val] at hm'; fsteps_straight
    have hx1 : (xk + 1#64).toNat = xk.toNat + 1 := bv64_add1_lt56 hlt hnpLt
    have hg := getElem_eq_getD pws 0#64 h8xkP rfl
    have hfin : f64IsFinite (pws.getD (8 + xk.toNat) 0#64) = true :=
      hg ▸ (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp hfinB)
    refine ih (xk + 1#64, ()) m' (by dsimp only; rw [hx1]; exact nat_sub_succ_lt hlt)
      ⟨outCur.set (8 + xk.toNat) (pws[8 + xk.toNat]'h8xkP), by rw [List.length_set, houtCurL],
        fperm% hm', hx1 ▸ hlt, fun k hk => ?_⟩
    rw [hx1] at hk
    by_cases hkeq : k = xk.toNat
    · subst hkeq
      rw [getD_set_self outCur (8 + xk.toNat) _ 0#64 h8xkO, hg]
      exact ⟨hfin, rfl⟩
    · have hne : 8 + k ≠ 8 + xk.toNat := fun h => hkeq (Nat.add_left_cancel h)
      rw [GrindCheckers.Common.getD_set_ne outCur (8 + xk.toNat) (8 + k) _ 0#64 hne]
      exact hxkPrev k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkeq)
  · fsteps_straight
    have hxkEq : xk.toNat = npBV.toNat :=
      Nat.le_antisymm hxkLe (Nat.not_lt.mp (decide_eq_false_iff_not.mp hgeB))
    exact hNext outCur mL houtCurL hmL (hxkEq ▸ hxkPrev)

private theorem vp_s5_addr {probPtr offLpBV pBV j : BitVec 64} {offLp k : Nat}
    (hoffLpEq : offLpBV.toNat = 8 * offLp) (hbound : offLp + 5 * pBV.toNat < 2 ^ 56)
    (hk : k ≤ 4) (hj : j.toNat < pBV.toNat) :
    probPtr + (offLpBV + BitVec.ofNat 64 k * pBV * 8#64) + j * 8#64 =
      probPtr + BitVec.ofNat 64 (8 * (offLp + k * pBV.toNat + j.toNat)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  have h5p : 5 * pBV.toNat < 2 ^ 56 := Nat.lt_of_le_of_lt (Nat.le_add_left _ offLp) hbound
  have hkpLe : k * pBV.toNat ≤ 4 * pBV.toNat := Nat.mul_le_mul_right _ hk
  have hkpLt : k * pBV.toNat < 2 ^ 56 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hkpLe (Nat.mul_le_mul_right _ (by decide : 4 ≤ 5))) h5p
  have hjLt : j.toNat < 2 ^ 56 :=
    Nat.lt_of_lt_of_le hj
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 5)) (Nat.le_of_lt h5p))
  have hsumLt : offLp + k * pBV.toNat + j.toNat < 2 ^ 56 := by
    have h1 : k * pBV.toNat + j.toNat < 5 * pBV.toNat := by
      rw [show 5 * pBV.toNat = 4 * pBV.toNat + pBV.toNat from Nat.succ_mul 4 _]
      exact Nat.add_lt_add_of_le_of_lt hkpLe hj
    exact Nat.lt_trans
      (Nat.add_assoc offLp (k * pBV.toNat) j.toNat ▸ Nat.add_lt_add_left h1 offLp) hbound
  have hkMod : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk (by decide))
  have hkp : (BitVec.ofNat 64 k * pBV).toNat = k * pBV.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hkMod]
    exact Nat.mod_eq_of_lt (nat_lt_pow64_of_lt56 hkpLt)
  have hkp8 : (BitVec.ofNat 64 k * pBV * 8#64).toNat = 8 * (k * pBV.toNat) := by
    rw [BitVec.toNat_mul, hkp, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm _ 8]
    exact Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_of_lt hkpLt)) (by decide))
  have hj8 : (j * 8#64).toNat = 8 * j.toNat := by
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm _ 8]
    exact Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_of_lt hjLt)) (by decide))
  have h8sum : 8 * (offLp + k * pBV.toNat + j.toNat) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_of_lt hsumLt)) (by decide)
  have h8kj : 8 * (k * pBV.toNat) + 8 * j.toNat < 2 ^ 64 := by
    have h := h8sum
    rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc] at h
    exact Nat.lt_of_le_of_lt (Nat.le_add_left _ (8 * offLp)) h
  have hkj8 : (BitVec.ofNat 64 k * pBV * 8#64 + j * 8#64).toNat =
      8 * (k * pBV.toNat) + 8 * j.toNat := by
    rw [BitVec.toNat_add, hkp8, hj8, Nat.mod_eq_of_lt h8kj]
  rw [BitVec.toNat_add, hoffLpEq, hkj8, BitVec.toNat_ofNat,
    show 8 * offLp + (8 * (k * pBV.toNat) + 8 * j.toNat) = 8 * (offLp + k * pBV.toNat + j.toNat) by
      rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc],
    Nat.mod_eq_of_lt h8sum]

private theorem vp_s5_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr nBV pBV npBV : BitVec 64} {pws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {kErr : Expr Val Cont [i64]} {kNext : Val i64 → Expr Val Cont [i64]}
    (_hn2 : 2 ≤ nBV.toNat) (hnM : nBV.toNat ≤ bwenMaxDim)
    (_hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ bwenMaxDim)
    (hnp : npBV.toNat = nBV.toNat * pBV.toNat)
    (hlen : 8 + npBV.toNat + nBV.toNat + 5 * pBV.toNat ≤ pws.length)
    (hm : (array64 probPtr pws ⋆ R) m)
    (hErr : wp Γ Q X kErr m)
    (hNext : ∀ (offLpBV : BitVec 64),
      offLpBV.toNat = 8 * (8 + npBV.toNat + nBV.toNat) →
      probNonnegVecOk pws pBV.toNat (8 + npBV.toNat + nBV.toNat) = true →
      probNonnegVecOk pws pBV.toNat (8 + npBV.toNat + nBV.toNat + pBV.toNat) = true →
      probNonnegVecOk pws pBV.toNat (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat) = true →
      probBoxOk pws pBV.toNat (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat)
        (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat) = true →
      wp Γ Q X (kNext offLpBV) m) :
    wp Γ Q X (vpS5Slice probPtr nBV pBV npBV kErr kNext) m := by
  let offLp : Nat := 8 + npBV.toNat + nBV.toNat
  have hmul : npBV.toNat ≤ 1048576 * 1048576 := hnp ▸ np_mul_le_max hnM hpM
  have hoffBound : offLp + 5 * pBV.toNat < 2 ^ 56 := by
    dsimp only [offLp]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add_left hmul 8) hnM) (Nat.mul_le_mul_left 5 hpM)) (by decide)
  have hoffLt56 : offLp < 2 ^ 56 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hoffBound
  let offLpBV : BitVec 64 := 64#64 + npBV * 8#64 + nBV * 8#64
  have hoffLpEq : offLpBV.toNat = 8 * offLp := by
    dsimp only [offLpBV, offLp]
    have hnp8 : (npBV * 8#64).toNat = npBV.toNat * 8 :=
      bv64_mul_toNat_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hmul) (by decide))
    have hn8 : (nBV * 8#64).toNat = nBV.toNat * 8 :=
      bv64_mul_toNat_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hnM) (by decide))
    have h1 : (64#64 + npBV * 8#64).toNat = 64 + npBV.toNat * 8 := by
      rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, hnp8]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hmul) 64) (by decide))
    rw [BitVec.toNat_add, h1, hn8,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hmul) 64) (Nat.mul_le_mul_right 8 hnM))
        (by decide)),
      Nat.mul_add, Nat.mul_add, Nat.mul_comm 8 npBV.toNat, Nat.mul_comm 8 nBV.toNat]
  unfold vpS5Slice; fsteps_straight
  refine wp_loop_inv_same (ts := [i64])
    (fun (j, ()) => j.toNat ≤ pBV.toNat ∧
      ∀ k < j.toNat,
        (f64IsFinite (pws.getD (offLp + k) 0#64) = true ∧
          0 ≤ f64ValRat (pws.getD (offLp + k) 0#64)) ∧
        (f64IsFinite (pws.getD (offLp + pBV.toNat + k) 0#64) = true ∧
          0 ≤ f64ValRat (pws.getD (offLp + pBV.toNat + k) 0#64)) ∧
        (f64IsFinite (pws.getD (offLp + 2 * pBV.toNat + k) 0#64) = true ∧
          0 ≤ f64ValRat (pws.getD (offLp + 2 * pBV.toNat + k) 0#64)) ∧
        ∃ loO hiO,
          decodeLoBound (pws.getD (offLp + 3 * pBV.toNat + k) 0#64) = some loO ∧
          decodeHiBound (pws.getD (offLp + 4 * pBV.toNat + k) 0#64) = some hiO ∧
          optBoundLe loO hiO = true)
    (fun (j, ()) => pBV.toNat - j.toNat)
    (fun J5 hJ5 => by
      fsteps_straight
      exact hJ5 (0#64, ()) ⟨Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun J5 (j, ()) ⟨hjLe, hjPrev⟩ ih => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
  · have hjLt : j.toNat < pBV.toNat := decide_eq_true_iff.mp hjLtB
    have hidxLt : ∀ k, k ≤ 4 → offLp + k * pBV.toNat + j.toNat < pws.length := fun k hk => by
      have h1 : k * pBV.toNat + j.toNat < 5 * pBV.toNat := by
        rw [show 5 * pBV.toNat = 4 * pBV.toNat + pBV.toNat from Nat.succ_mul 4 _]
        exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hk) hjLt
      exact Nat.lt_of_lt_of_le (Nat.add_assoc offLp _ _ ▸ Nat.add_lt_add_left h1 offLp) hlen
    have h0Lt := hidxLt 0 (by decide)
    have h1Lt := hidxLt 1 (by decide)
    have h2Lt := hidxLt 2 (by decide)
    have h3Lt := hidxLt 3 (by decide)
    have h4Lt := hidxLt 4 (by decide)
    have ha0 : probPtr + offLpBV + j * 8#64 =
        probPtr + BitVec.ofNat 64 (8 * (offLp + 0 * pBV.toNat + j.toNat)) := by
      have h := vp_s5_addr (probPtr := probPtr) (k := 0) hoffLpEq hoffBound (by decide) hjLt
      simpa using h
    have ha1 : probPtr + offLpBV + pBV * 8#64 + j * 8#64 =
        probPtr + BitVec.ofNat 64 (8 * (offLp + 1 * pBV.toNat + j.toNat)) := by
      have h := vp_s5_addr (probPtr := probPtr) (k := 1) hoffLpEq hoffBound (by decide) hjLt
      rw [BitVec.add_assoc probPtr offLpBV (pBV * 8#64)]; simpa using h
    have ha2 : probPtr + offLpBV + 2#64 * pBV * 8#64 + j * 8#64 =
        probPtr + BitVec.ofNat 64 (8 * (offLp + 2 * pBV.toNat + j.toNat)) := by
      have h := vp_s5_addr (probPtr := probPtr) (k := 2) hoffLpEq hoffBound (by decide) hjLt
      rw [BitVec.add_assoc probPtr offLpBV (2#64 * pBV * 8#64)]; exact h
    have ha3 : probPtr + offLpBV + 3#64 * pBV * 8#64 + j * 8#64 =
        probPtr + BitVec.ofNat 64 (8 * (offLp + 3 * pBV.toNat + j.toNat)) := by
      have h := vp_s5_addr (probPtr := probPtr) (k := 3) hoffLpEq hoffBound (by decide) hjLt
      rw [BitVec.add_assoc probPtr offLpBV (3#64 * pBV * 8#64)]; exact h
    have ha4 : probPtr + offLpBV + 4#64 * pBV * 8#64 + j * 8#64 =
        probPtr + BitVec.ofNat 64 (8 * (offLp + 4 * pBV.toNat + j.toNat)) := by
      have h := vp_s5_addr (probPtr := probPtr) (k := 4) hoffLpEq hoffBound (by decide) hjLt
      rw [BitVec.add_assoc probPtr offLpBV (4#64 * pBV * 8#64)]; exact h
    fsteps_straight
    refine wp_ld_arr64_f64 (offLp + 0 * pBV.toNat + j.toNat) hm ha0 h0Lt ?_; fsteps_straight
    refine wp_ld_arr64_f64 (offLp + 1 * pBV.toNat + j.toNat) hm ha1 h1Lt ?_; fsteps_straight
    refine wp_ld_arr64_f64 (offLp + 2 * pBV.toNat + j.toNat) hm ha2 h2Lt ?_; fsteps_straight
    refine wp_ld_arr64_f64 (offLp + 3 * pBV.toNat + j.toNat) hm ha3 h3Lt ?_; fsteps_straight
    refine wp_ld_arr64_f64 (offLp + 4 * pBV.toNat + j.toNat) hm ha4 h4Lt ?_; fsteps_straight
    refine wp_group_unit fun Jerr hJerr => ?_; fsteps_straight
    have hJe : Jerr () m := hJerr m hErr; clear hJerr
    refine wp_jnz_split (fun hlpFB => ?_) (fun _ => by fsteps_straight; exact hJe); fsteps_straight
    refine wp_jnz_split (fun hlp0B => ?_) (fun _ => by fsteps_straight; exact hJe); fsteps_straight
    refine wp_jnz_split (fun hlnFB => ?_) (fun _ => by fsteps_straight; exact hJe); fsteps_straight
    refine wp_jnz_split (fun hln0B => ?_) (fun _ => by fsteps_straight; exact hJe); fsteps_straight
    refine wp_jnz_split (fun hrhFB => ?_) (fun _ => by fsteps_straight; exact hJe); fsteps_straight
    refine wp_jnz_split (fun hrh0B => ?_) (fun _ => by fsteps_straight; exact hJe); fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hloNanB => ?_)
    fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hhiNanB => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hleB => ?_) (fun _ => by fsteps_straight; exact hJe); fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hloInfB => ?_)
    fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe) (fun hhiInfB => ?_)
    fsteps_straight
    have g0 := getElem_eq_getD pws 0#64 (j := offLp + j.toNat) h0Lt (by simp)
    have g1 := getElem_eq_getD pws 0#64 (j := offLp + pBV.toNat + j.toNat) h1Lt (by simp)
    have g2 := getElem_eq_getD pws 0#64 h2Lt rfl
    have g3 := getElem_eq_getD pws 0#64 h3Lt rfl
    have g4 := getElem_eq_getD pws 0#64 h4Lt rfl
    have hlpF : f64IsFinite (pws.getD (offLp + j.toNat) 0#64) = true :=
      g0 ▸ (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp hlpFB)
    have hlp0 : 0 ≤ f64ValRat (pws.getD (offLp + j.toNat) 0#64) := by
      have h := (fcmpLeaf_eq_rat_ge hlpF f64IsFinite_zero).mp (g0 ▸ hlp0B)
      rwa [f64ValRat_zero] at h
    have hlnF : f64IsFinite (pws.getD (offLp + pBV.toNat + j.toNat) 0#64) = true :=
      g1 ▸ (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp hlnFB)
    have hln0 : 0 ≤ f64ValRat (pws.getD (offLp + pBV.toNat + j.toNat) 0#64) := by
      have h := (fcmpLeaf_eq_rat_ge hlnF f64IsFinite_zero).mp (g1 ▸ hln0B)
      rwa [f64ValRat_zero] at h
    have hrhF : f64IsFinite (pws.getD (offLp + 2 * pBV.toNat + j.toNat) 0#64) = true :=
      g2 ▸ (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp hrhFB)
    have hrh0 : 0 ≤ f64ValRat (pws.getD (offLp + 2 * pBV.toNat + j.toNat) 0#64) := by
      have h := (fcmpLeaf_eq_rat_ge hrhF f64IsFinite_zero).mp (g2 ▸ hrh0B)
      rwa [f64ValRat_zero] at h
    have hbox := lo_hi_decoded_of_checks
      (lj := pws.getD (offLp + 3 * pBV.toNat + j.toNat) 0#64)
      (hj := pws.getD (offLp + 4 * pBV.toNat + j.toNat) 0#64)
      (g3 ▸ Nat.not_lt.mpr (Nat.le_of_not_lt (decide_eq_false_iff_not.mp hloNanB)))
      (g4 ▸ Nat.not_lt.mpr (Nat.le_of_not_lt (decide_eq_false_iff_not.mp hhiNanB)))
      (g3 ▸ g4 ▸ hleB) (g3 ▸ hloInfB) (g4 ▸ hhiInfB)
    have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_max hjLt hpM
    refine ih (j + 1#64, ()) (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
      ⟨hj1 ▸ hjLt, fun k hk => ?_⟩
    rw [hj1] at hk
    by_cases hkj : k = j.toNat
    · subst hkj; exact ⟨⟨hlpF, hlp0⟩, ⟨hlnF, hln0⟩, ⟨hrhF, hrh0⟩, hbox⟩
    · exact hjPrev k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkj)
  · fsteps_straight
    have hjP : j.toNat = pBV.toNat :=
      Nat.le_antisymm hjLe (Nat.not_lt.mp (decide_eq_false_iff_not.mp hjGeB))
    have h2p : ∀ a b : Nat, a + b + b = a + 2 * b := fun a b => by
      rw [Nat.two_mul, Nat.add_assoc]
    have h3p : ∀ a b : Nat, a + b + b + b = a + 3 * b := fun a b => by
      rw [show 3 * b = 2 * b + b from Nat.succ_mul 2 b, ← Nat.add_assoc a (2 * b) b, ← h2p a b]
    have h4p : ∀ a b : Nat, a + b + b + b + b = a + 4 * b := fun a b => by
      rw [show 4 * b = 3 * b + b from Nat.succ_mul 3 b, ← Nat.add_assoc a (3 * b) b, ← h3p a b]
    refine hNext offLpBV hoffLpEq
      (probNonnegVecOk_of_all fun k => (hjPrev k.val (hjP.symm ▸ k.isLt)).1)
      (probNonnegVecOk_of_all fun k => (hjPrev k.val (hjP.symm ▸ k.isLt)).2.1)
      (probNonnegVecOk_of_all fun k => by
        rw [h2p offLp pBV.toNat]; exact (hjPrev k.val (hjP.symm ▸ k.isLt)).2.2.1)
      (probBoxOk_of_all fun k => by
        rw [h4p offLp pBV.toNat, h3p offLp pBV.toNat]
        exact (hjPrev k.val (hjP.symm ▸ k.isLt)).2.2.2)

private theorem le_two_mul_align8_div8 (x : Nat) : x ≤ 2 * (bwenAlign8 (x * 4) / 8) := by
  have h1 := bwenAlign8_div8_mul8 (x * 4)
  have h2 : x * 4 ≤ bwenAlign8 (x * 4) := by
    unfold bwenAlign8
    have hmod := Nat.div_add_mod (x * 4 + 7) 8
    have hlt := Nat.mod_lt (x * 4 + 7) (by decide : 0 < 8)
    rw [Nat.mul_comm 8] at hmod
    have hle : x * 4 + 7 ≤ ((x * 4 + 7) / 8) * 8 + 7 :=
      Nat.le_trans (Nat.le_of_eq hmod.symm) (Nat.add_le_add_left (Nat.le_of_lt_succ hlt) _)
    exact Nat.le_of_add_le_add_right hle
  have h3 : x * 4 ≤ (2 * (bwenAlign8 (x * 4) / 8)) * 4 := by
    rw [Nat.mul_comm 2, Nat.mul_assoc, show 2 * 4 = 8 from rfl, h1]; exact h2
  exact Nat.le_of_mul_le_mul_right h3 (by decide)

private theorem vp_s6_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr pBV ngBV offLpBV : BitVec 64} {pws : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} {offLp : Nat} {kErr0 kErr1 kNext : Expr Val Cont [i64]}
    (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ bwenMaxDim) (hngLe : ngBV.toNat ≤ pBV.toNat)
    (hoffLpEq : offLpBV.toNat = 8 * offLp) (hplen60 : pws.length * 8 < 2 ^ 60)
    (hLenPos : 0 < ngBV.toNat →
      offLp + 5 * pBV.toNat + bwenAlign8 ((ngBV.toNat + 1) * 4) / 8 +
        bwenAlign8 (ngBV.toNat * 4) / 8 + ngBV.toNat ≤ pws.length)
    (hm : (array64 probPtr pws ⋆ R) m)
    (hErr0 : wp Γ Q X kErr0 m) (hErr1 : wp Γ Q X kErr1 m)
    (hNext :
      probGrpOk pws pBV.toNat ngBV.toNat
        (offLp + 5 * pBV.toNat)
        (offLp + 5 * pBV.toNat + bwenAlign8 ((ngBV.toNat + 1) * 4) / 8)
        (offLp + 5 * pBV.toNat + bwenAlign8 ((ngBV.toNat + 1) * 4) / 8 +
          bwenAlign8 (ngBV.toNat * 4) / 8) = true →
      wp Γ Q X kNext m) :
    wp Γ Q X (vpS6Slice probPtr pBV ngBV offLpBV kErr0 kErr1 kNext) m := by
  let offGp := offLp + 5 * pBV.toNat
  let wGp := bwenAlign8 ((ngBV.toNat + 1) * 4) / 8
  let wGk := bwenAlign8 (ngBV.toNat * 4) / 8
  let offGk := offGp + wGp
  let offGw := offGk + wGk
  unfold vpS6Slice
  refine wp_join0_same (probGrpOk pws pBV.toNat ngBV.toNat offGp offGk offGw = true)
    (fun _ hGrpOk => hNext hGrpOk) (fun J6 hJ6 => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hngPosB => ?_) (fun hng0B => ?_)
  · have hngPos : 0 < ngBV.toNat := decide_eq_true_iff.mp hngPosB
    have hngM : ngBV.toNat ≤ bwenMaxDim := Nat.le_trans hngLe hpM
    have hpLen := hLenPos hngPos
    have hng1 : (ngBV + 1#64).toNat = ngBV.toNat + 1 :=
      bv64_add1_toNat ngBV
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right hngM 1) (by decide : bwenMaxDim + 1 < 2 ^ 64))
    have hng1_4 : ((ngBV + 1#64) * 4#64).toNat = (ngBV.toNat + 1) * 4 := by
      rw [BitVec.toNat_mul, hng1, show (4#64 : BitVec 64).toNat = 4 from rfl]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_right 4 (Nat.add_le_add_right hngM 1)) (by decide))
    have hng_4 : (ngBV * 4#64).toNat = ngBV.toNat * 4 := by
      rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 4 hngM) (by decide))
    have haGp : (((ngBV + 1#64) * 4#64 + 7#64) &&& ~~~7#64).toNat = 8 * wGp := by
      have h1 := bwenAlign8_bv_eq ((ngBV + 1#64) * 4#64) (by
        rw [hng1_4]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_right
          (Nat.mul_le_mul_right 4 (Nat.add_le_add_right hngM 1)) 7)
          (by decide : (bwenMaxDim + 1) * 4 + 7 < 2 ^ 64))
      rw [hng1_4] at h1
      have h2 := bwenAlign8_div8_mul8 ((ngBV.toNat + 1) * 4)
      rw [Nat.mul_comm] at h2; exact h1.trans h2.symm
    have haGk : ((ngBV * 4#64 + 7#64) &&& ~~~7#64).toNat = 8 * wGk := by
      have h1 := bwenAlign8_bv_eq (ngBV * 4#64) (by
        rw [hng_4]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hngM) 7)
          (by decide : bwenMaxDim * 4 + 7 < 2 ^ 64))
      rw [hng_4] at h1
      have h2 := bwenAlign8_div8_mul8 (ngBV.toNat * 4)
      rw [Nat.mul_comm] at h2; exact h1.trans h2.symm
    have h5p8 : (5#64 * pBV * 8#64).toNat = 8 * (5 * pBV.toNat) := by
      have h5p : (5#64 * pBV).toNat = 5 * pBV.toNat := by
        rw [BitVec.toNat_mul, show (5#64 : BitVec 64).toNat = 5 from rfl]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 5 hpM) (by decide))
      rw [BitVec.toNat_mul, h5p, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm _ 8]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 5 hpM))
        (by decide))
    have hoffGwLe : offGw ≤ pws.length := Nat.le_trans (Nat.le_add_right _ ngBV.toNat) hpLen
    have hoffGkLe : offGk ≤ pws.length := Nat.le_trans (Nat.le_add_right _ wGk) hoffGwLe
    have hoffGpLe : offGp ≤ pws.length := Nat.le_trans (Nat.le_add_right _ wGp) hoffGkLe
    have h8lt64 : ∀ x, x ≤ pws.length → 8 * x < 2 ^ 64 := fun x hx =>
      Nat.lt_trans (Nat.mul_comm 8 x ▸ Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hx) hplen60)
        (by decide)
    have hoffGpBV : offLpBV + 5#64 * pBV * 8#64 = BitVec.ofNat 64 (8 * offGp) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hoffLpEq, h5p8, BitVec.toNat_ofNat, ← Nat.mul_add,
        Nat.mod_eq_of_lt (h8lt64 offGp hoffGpLe)]
    have hoffGkBV : (offLpBV + 5#64 * pBV * 8#64) +
        (((ngBV + 1#64) * 4#64 + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (8 * offGk) := by
      rw [hoffGpBV]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, haGp,
        Nat.mod_eq_of_lt (h8lt64 offGp hoffGpLe), ← Nat.mul_add,
        Nat.mod_eq_of_lt (h8lt64 offGk hoffGkLe)]
    have hoffGwBV : ((offLpBV + 5#64 * pBV * 8#64) +
        (((ngBV + 1#64) * 4#64 + 7#64) &&& ~~~7#64)) +
        ((ngBV * 4#64 + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (8 * offGw) := by
      rw [hoffGkBV]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, haGk,
        Nat.mod_eq_of_lt (h8lt64 offGk hoffGkLe), ← Nat.mul_add,
        Nat.mod_eq_of_lt (h8lt64 offGw hoffGwLe)]
    have hgpBound : ngBV.toNat + 1 ≤ 2 * wGp := le_two_mul_align8_div8 (ngBV.toNat + 1)
    have hgkBound : ngBV.toNat ≤ 2 * wGk := le_two_mul_align8_div8 ngBV.toNat
    let gpWs := unpackU64ToU32 ((pws.drop offGp).take wGp)
    let gkWs := unpackU64ToU32 ((pws.drop offGk).take wGk)
    let gwWs := (pws.drop offGw).take ngBV.toNat
    have hgpL : gpWs.length = 2 * wGp := by
      dsimp only [gpWs]; rw [unpackU64ToU32_length, List.length_take, List.length_drop,
        Nat.min_eq_left (Nat.le_sub_of_add_le' hoffGkLe)]
    have hgkL : gkWs.length = 2 * wGk := by
      dsimp only [gkWs]; rw [unpackU64ToU32_length, List.length_take, List.length_drop,
        Nat.min_eq_left (Nat.le_sub_of_add_le' hoffGwLe)]
    have hgwL : gwWs.length = ngBV.toNat := by
      dsimp only [gwWs]; rw [List.length_take, List.length_drop,
        Nat.min_eq_left (Nat.le_sub_of_add_le' hpLen)]
    let ptrGp := probPtr + (offLpBV + 5#64 * pBV * 8#64)
    let ptrGk := probPtr + (offLpBV + 5#64 * pBV * 8#64 +
      (((ngBV + 1#64) * 4#64 + 7#64) &&& ~~~7#64))
    let ptrGw := probPtr + (offLpBV + 5#64 * pBV * 8#64 +
      (((ngBV + 1#64) * 4#64 + 7#64) &&& ~~~7#64) +
      ((ngBV * 4#64 + 7#64) &&& ~~~7#64))
    have hmGrp : (array (t := i32) ptrGp gpWs ⋆ array (t := i32) ptrGk gkWs ⋆
        array64 ptrGw gwWs ⋆
        (array64 probPtr (pws.take offGp) ⋆
         array64 (probPtr + BitVec.ofNat 64 (8 * (offGw + ngBV.toNat)))
           (pws.drop (offGw + ngBV.toNat)) ⋆ R)) m := by
      dsimp only [ptrGp, ptrGk, ptrGw]
      rw [hoffGwBV, hoffGkBV, hoffGpBV]
      rw [prob_grp_split_mem probPtr pws offGp wGp wGk ngBV.toNat hpLen] at hm
      exact fperm% hm
    clear hm
    have hmGp : (array (t := i32) ptrGp gpWs ⋆ _) m := fperm% hmGrp
    have hmGk : (array (t := i32) ptrGk gkWs ⋆ _) m := fperm% hmGrp
    have hmGw : (array64 ptrGw gwWs ⋆ _) m := fperm% hmGrp
    fsteps_straight
    refine wp_group_unit fun Jerr0 hJerr0 => ?_; fsteps_straight
    have hJe0 : Jerr0 () m := hJerr0 m hErr0; clear hJerr0
    have h0gp : 0 < gpWs.length := hgpL.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hgpBound
    have hngGp : ngBV.toNat < gpWs.length := hgpL.symm ▸ Nat.lt_of_succ_le hgpBound
    refine wp_ld_arr32_i32 0 hmGp (by simp [ptrGp]) h0gp ?_; fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe0) (fun hg0B => ?_); fsteps_straight
    refine wp_ld_arr32_i32 ngBV.toNat hmGp (bv64_addr_idx4 ptrGp ngBV) hngGp ?_; fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe0) (fun hgLastB => ?_)
    fsteps_straight
    have hg0Eq : (gpWs.getD 0 0#32).toNat = 0 := by
      have h0 : BitVec.setWidth 64 (gpWs[0]'h0gp) = 0#64 := by simpa [bne] using hg0B
      have h0n := congrArg BitVec.toNat h0
      rwa [setWidth64_toNat_32, getElem_eq_getD gpWs 0#32 h0gp rfl] at h0n
    have hgLast : (gpWs.getD ngBV.toNat 0#32).toNat = pBV.toNat := by
      have hL : BitVec.setWidth 64 (gpWs[ngBV.toNat]'hngGp) = pBV := by simpa [bne] using hgLastB
      have hLn := congrArg BitVec.toNat hL
      rwa [setWidth64_toNat_32, getElem_eq_getD gpWs 0#32 hngGp rfl] at hLn
    refine wp_loop_inv_same (ts := [i64])
      (fun (g, ()) => g.toNat ≤ ngBV.toNat ∧
        ∀ k < g.toNat,
          (gpWs.getD k 0#32).toNat < (gpWs.getD (k + 1) 0#32).toNat ∧
          (gkWs.getD k 0#32).toNat ≤ 2 ∧
          f64IsFinite (gwWs.getD k 0#64) = true ∧
          0 ≤ f64ValRat (gwWs.getD k 0#64))
      (fun (g, ()) => ngBV.toNat - g.toNat)
      (fun Jg hJg => by
        fsteps_straight
        exact hJg (0#64, ()) ⟨Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
      (fun Jg (g, ()) ⟨hgLe, hgPrev⟩ ih => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hgLtB => ?_) (fun hgGeB => ?_)
    · have hgLt : g.toNat < ngBV.toNat := decide_eq_true_iff.mp hgLtB
      have hg1 : (g + 1#64).toNat = g.toNat + 1 := bv64_add1_max hgLt hngM
      have hgGp0 : g.toNat < gpWs.length := Nat.lt_trans hgLt hngGp
      have hgGp1 : g.toNat + 1 < gpWs.length :=
        hgpL.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_right hgLt 1) hgpBound
      have hgGk : g.toNat < gkWs.length := hgkL.symm ▸ Nat.lt_of_lt_of_le hgLt hgkBound
      have hgGw : g.toNat < gwWs.length := hgwL.symm ▸ hgLt
      fsteps_straight
      refine wp_ld_arr32_i32 g.toNat hmGp (bv64_addr_idx4 ptrGp g) hgGp0 ?_; fsteps_straight
      refine wp_ld_arr32_i32 (g.toNat + 1) hmGp
        (by rw [← hg1]; exact bv64_addr_idx4 ptrGp (g + 1#64)) hgGp1 ?_; fsteps_straight
      refine wp_ld_arr64_f64 g.toNat hmGw (bv64_addr_idx8 ptrGw g) hgGw ?_; fsteps_straight
      refine wp_group_unit fun Jerr1 hJerr1 => ?_; fsteps_straight
      have hJe1 : Jerr1 () m := hJerr1 m hErr1; clear hJerr1
      refine wp_jnz_split (fun hltGB => ?_) (fun _ => by fsteps_straight; exact hJe1)
      fsteps_straight
      refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe1) (fun _ => ?_); fsteps_straight
      refine wp_ld_arr32_i32 g.toNat hmGk (bv64_addr_idx4 ptrGk g) hgGk ?_; fsteps_straight
      refine wp_jnz_split (fun _ => by fsteps_straight; exact hJe1) (fun hkd2B => ?_)
      fsteps_straight
      refine wp_jnz_split (fun hwfB => ?_) (fun _ => by fsteps_straight; exact hJe1)
      fsteps_straight
      refine wp_jnz_split (fun hwnnB => ?_) (fun _ => by fsteps_straight; exact hJe1)
      fsteps_straight
      have hltG : (gpWs.getD g.toNat 0#32).toNat < (gpWs.getD (g.toNat + 1) 0#32).toNat := by
        have hlt := decide_eq_true_iff.mp hltGB
        rwa [setWidth64_toNat_32, setWidth64_toNat_32,
          getElem_eq_getD gpWs 0#32 hgGp0 rfl, getElem_eq_getD gpWs 0#32 hgGp1 rfl] at hlt
      have hkd2 : (gkWs.getD g.toNat 0#32).toNat ≤ 2 := by
        have h := Nat.le_of_not_lt (decide_eq_false_iff_not.mp hkd2B)
        rwa [getElem_eq_getD gkWs 0#32 hgGk rfl] at h
      have gGw := getElem_eq_getD gwWs 0#64 hgGw rfl
      have hwf : f64IsFinite (gwWs.getD g.toNat 0#64) = true :=
        gGw ▸ (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp hwfB)
      have hwnn : 0 ≤ f64ValRat (gwWs.getD g.toNat 0#64) := by
        have h := (fcmpLeaf_eq_rat_ge hwf f64IsFinite_zero).mp (gGw ▸ hwnnB)
        rwa [f64ValRat_zero] at h
      refine ih (g + 1#64, ()) (by dsimp only; rw [hg1]; exact nat_sub_succ_lt hgLt)
        ⟨hg1 ▸ hgLt, fun k hk => ?_⟩
      rw [hg1] at hk
      by_cases hkg : k = g.toNat
      · subst hkg; exact ⟨hltG, hkd2, hwf, hwnn⟩
      · exact hgPrev k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkg)
    · fsteps_straight
      have hgEq : g.toNat = ngBV.toNat :=
        Nat.le_antisymm hgLe (Nat.not_lt.mp (decide_eq_false_iff_not.mp hgGeB))
      refine hJ6 (probGrpOk_pos hngPos ?_ ?_ fun k => ?_)
      · rw [← unpackU64ToU32_getD_eq_getU32Word pws offGp wGp 0
          (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hgpBound) hoffGkLe]
        exact hg0Eq
      · rw [← unpackU64ToU32_getD_eq_getU32Word pws offGp wGp ngBV.toNat
          (Nat.lt_of_succ_le hgpBound) hoffGkLe]
        exact hgLast
      · obtain ⟨hlt, hk2, hwf, hwnn⟩ := hgPrev k.val (hgEq.symm ▸ k.isLt)
        have hgwEq : gwWs.getD k.val 0#64 = pws.getD (offGw + k.val) 0#64 := by
          have hkGw : k.val < gwWs.length := hgwL.symm ▸ k.isLt
          have hkP : offGw + k.val < pws.length :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt offGw) hpLen
          rw [← getElem_eq_getD gwWs 0#64 hkGw rfl]
          dsimp only [gwWs]
          rw [List.getElem_take, List.getElem_drop, getElem_eq_getD pws 0#64 hkP rfl]
        rw [hgwEq] at hwf hwnn
        refine ⟨?_, ?_, hwf, hwnn⟩
        · rw [← unpackU64ToU32_getD_eq_getU32Word pws offGp wGp k.val
              (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt k.isLt) hgpBound) hoffGkLe,
            ← unpackU64ToU32_getD_eq_getU32Word pws offGp wGp (k.val + 1)
              (Nat.lt_of_lt_of_le (Nat.add_lt_add_right k.isLt 1) hgpBound) hoffGkLe]
          exact hlt
        · rw [← unpackU64ToU32_getD_eq_getU32Word pws offGk wGk k.val
              (Nat.lt_of_lt_of_le k.isLt hgkBound) hoffGwLe]
          exact hk2
  · fsteps_straight
    have hng0 : ngBV.toNat = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (decide_eq_false_iff_not.mp hng0B))
    refine hJ6 ?_; rw [hng0]; exact probGrpOk_zero pws hp1

private theorem vp_s7_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen outBwn1 offLpBV : BitVec 64} {pws outWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {offLp : Nat} {kNext : Expr Val Cont [i64]}
    (hoffLpEq : offLpBV.toNat = 8 * offLp) (hplen : plen.toNat = pws.length * 8)
    (hplen60 : plen.toNat < 2 ^ 60) (hoffLe : offLp ≤ pws.length)
    (houtL : outWs.length = pws.length)
    (hm : (array64 probPtr pws ⋆ array64 outBwn1 outWs ⋆ R) m)
    (hNext : ∀ (outWs' : List (BitVec 64)) (m' : Mem 64),
      outWs'.length = pws.length →
      (array64 probPtr pws ⋆ array64 outBwn1 outWs' ⋆ R) m' →
      outWs'.take offLp = outWs.take offLp →
      outWs'.drop offLp = pws.drop offLp →
      wp Γ Q X kNext m') :
    wp Γ Q X (vpS7Slice probPtr plen outBwn1 offLpBV kNext) m := by
  unfold vpS7Slice
  refine wp_loop_inv (ts := [i64])
    (fun (off, ()) mL =>
      ∃ outCur : List (BitVec 64),
        outCur.length = pws.length ∧
        (array64 probPtr pws ⋆ array64 outBwn1 outCur ⋆ R) mL ∧
        off.toNat % 8 = 0 ∧ 8 * offLp ≤ off.toNat ∧ off.toNat ≤ pws.length * 8 ∧
        outCur.take offLp = outWs.take offLp ∧
        ∀ k : Nat, offLp ≤ k → k < off.toNat / 8 → outCur.getD k 0#64 = pws.getD k 0#64)
    (fun (off, ()) _ => pws.length * 8 - off.toNat)
    (fun J7 hJ7 => by
      fsteps_straight
      refine hJ7 (offLpBV, ()) m ⟨outWs, houtL, hm,
        hoffLpEq ▸ Nat.mul_mod_right 8 offLp, hoffLpEq ▸ Nat.le_refl _,
        hoffLpEq ▸ Nat.mul_comm pws.length 8 ▸ Nat.mul_le_mul_left 8 hoffLe, rfl,
        fun k hk1 hk2 => by
          rw [hoffLpEq, Nat.mul_div_cancel_left offLp (by decide)] at hk2
          exact absurd hk2 (Nat.not_lt.mpr hk1)⟩)
    (fun J7 (off, ()) mL ⟨outCur, houtCurL, hmL, hmod8, hoffGe, hoffLeB, htkEq, hPrev⟩ ih => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hltB => ?_) (fun hgeB => ?_)
  · have hlt : off.toNat < plen.toNat := decide_eq_true_iff.mp hltB
    have hlt8 : off.toNat < pws.length * 8 := hplen ▸ hlt
    let idx := off.toNat / 8
    have hmulIdx : 8 * idx = off.toNat := by
      have h := Nat.div_add_mod off.toNat 8; rw [hmod8, Nat.add_zero] at h; exact h
    have hidxLt : idx < pws.length := by
      apply Nat.lt_of_mul_lt_mul_left (a := 8)
      rw [hmulIdx, Nat.mul_comm 8 pws.length]; exact hlt8
    have hidxO : idx < outCur.length := houtCurL.symm ▸ hidxLt
    have h8idx : off = BitVec.ofNat 64 (8 * idx) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, hmulIdx, Nat.mod_eq_of_lt off.isLt]
    have haddrP : probPtr + off + 0#64 * 8#64 = probPtr + BitVec.ofNat 64 (8 * idx) := by
      rw [bv64_off0]; exact congrArg (probPtr + ·) h8idx
    have haddrO : outBwn1 + off + 0#64 * 8#64 = outBwn1 + BitVec.ofNat 64 (8 * idx) := by
      rw [bv64_off0]; exact congrArg (outBwn1 + ·) h8idx
    have hmP : (array64 probPtr pws ⋆ (array64 outBwn1 outCur ⋆ R)) mL := fperm% hmL
    fsteps_straight
    refine wp_ld_arr64_i64 idx hmP haddrP hidxLt ?_; fsteps_straight
    refine wp_group_unit fun _ _ => ?_; fsteps_straight
    have hmOut : (array64 outBwn1 outCur ⋆ (array64 probPtr pws ⋆ R)) mL := fperm% hmL
    refine wp_st_arr64_i64 idx hmOut haddrO hidxO fun m' hm' => ?_
    dsimp only [Arg.val] at hm'; fsteps_straight
    have ho8 : (off + 8#64).toNat = off.toNat + 8 :=
      bv64_add_toNat_lt
        (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_trans hlt hplen60) 8) (by decide))
    have hle8 : off.toNat + 8 ≤ pws.length * 8 := by
      rw [← hmulIdx, Nat.mul_comm pws.length 8, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left 8 hidxLt
    have hoffLeIdx : offLp ≤ idx :=
      Nat.le_of_mul_le_mul_left (hmulIdx.symm ▸ hoffGe) (by decide : 0 < 8)
    have hdiv : (off.toNat + 8) / 8 = idx + 1 := by
      rw [← hmulIdx, ← Nat.mul_succ, Nat.mul_div_cancel_left (idx + 1) (by decide)]
    refine ih (off + 8#64, ()) m'
      (by
        dsimp only; rw [ho8]
        exact Nat.sub_lt_sub_left hlt8 (Nat.lt_add_of_pos_right (by decide)))
      ⟨outCur.set idx (pws[idx]'hidxLt), by rw [List.length_set, houtCurL], fperm% hm',
        by rw [ho8, Nat.add_mod_right, hmod8],
        by rw [ho8]; exact Nat.le_trans hoffGe (Nat.le_add_right _ 8),
        ho8 ▸ hle8,
        by rw [List.take_set_of_le hoffLeIdx, htkEq], fun k hk1 hk2 => ?_⟩
    rw [ho8, hdiv] at hk2
    by_cases hki : k = idx
    · subst hki
      rw [getD_set_self outCur idx _ 0#64 hidxO, getElem_eq_getD pws 0#64 hidxLt rfl]
    · rw [GrindCheckers.Common.getD_set_ne outCur idx k _ 0#64 hki]
      exact hPrev k hk1 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk2) hki)
  · fsteps_straight
    have hoffEnd : off.toNat = pws.length * 8 :=
      Nat.le_antisymm hoffLeB (Nat.not_lt.mp (hplen ▸ decide_eq_false_iff_not.mp hgeB))
    refine hNext outCur mL houtCurL hmL htkEq ?_
    refine List.ext_getElem (by simp [houtCurL]) fun k hk1 hk2 => ?_
    simp only [List.length_drop, houtCurL] at hk1
    have hokLt : offLp + k < pws.length := Nat.add_lt_of_lt_sub' hk1
    rw [List.getElem_drop, List.getElem_drop,
      getElem_eq_getD outCur 0#64 (houtCurL.symm ▸ hokLt) rfl,
      getElem_eq_getD pws 0#64 hokLt rfl]
    refine hPrev (offLp + k) (Nat.le_add_right offLp k) ?_
    rw [hoffEnd, Nat.mul_div_cancel pws.length (by decide)]; exact hokLt

private theorem vp_s8_hdr_emit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen workPtr nBV pBV modeBV deltaHatBit : BitVec 64}
    {pws hdrWs' outWs' : List (BitVec 64)} {R : Mem 64 → Prop} {m' : Mem 64}
    (hp8 : 8 ≤ pws.length) (hhdr'L : hdrWs'.length = 8) (hout'L : outWs'.length = pws.length)
    (hm' : (array64 workPtr hdrWs' ⋆ array64 probPtr pws ⋆
      array64 (workPtr + 64#64) outWs' ⋆ R) m')
    (hDone : ∀ (outCur : List (BitVec 64)) (mEnd : Mem 64),
      outCur.length = pws.length →
      outCur.take 8 = pws.take 8 →
      outCur.drop 8 = outWs'.drop 8 →
      (array64 workPtr
          [1#64, hdrWs'.getD 0 0#64, hdrWs'.getD 1 0#64, deltaHatBit, modeBV, nBV, pBV, plen] ⋆
        array64 probPtr pws ⋆ array64 (workPtr + 64#64) outCur ⋆ R) mEnd →
      Q (1#64, ()) mEnd) :
    wp Γ Q X (vpHdrEmit probPtr plen workPtr nBV pBV modeBV deltaHatBit (workPtr + 64#64)) m' := by
  have h0hdr := list_len_lt8 hhdr'L (by decide : 0 < 8)
  have h1hdr := list_len_lt8 hhdr'L (by decide : 1 < 8)
  have hm'0 : (array64 workPtr hdrWs' ⋆ (array64 probPtr pws ⋆
      array64 (workPtr + 64#64) outWs' ⋆ R)) m' := fperm% hm'
  unfold vpHdrEmit; fsteps_straight
  refine wp_ld_arr64_f64 0 hm'0 (by simp) h0hdr ?_; fsteps_straight
  refine wp_ld_arr64_f64 1 hm'0 (by simp) h1hdr ?_; fsteps_straight
  refine wp_loop_inv (ts := [i64])
    (fun (hw, ()) mL =>
      ∃ outCur : List (BitVec 64),
        outCur.length = pws.length ∧
        (array64 workPtr hdrWs' ⋆ array64 probPtr pws ⋆
          array64 (workPtr + 64#64) outCur ⋆ R) mL ∧
        hw.toNat ≤ 8 ∧
        outCur.drop 8 = outWs'.drop 8 ∧
        ∀ k < hw.toNat, outCur.getD k 0#64 = pws.getD k 0#64)
    (fun (hw, ()) _ => 8 - hw.toNat)
    (fun J8 hJ8 => by
      fsteps_straight
      exact hJ8 (0#64, ()) m' ⟨outWs', hout'L, hm', Nat.zero_le _, rfl,
        fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun J8 (hw, ()) mL ⟨outCur, houtCurL, hmL, hhwLe, hdrop8, hhwPrev⟩ ih => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hltB => ?_) (fun hgeB => ?_)
  · have hlt : hw.toNat < 8 := decide_eq_true_iff.mp hltB
    have hltP : hw.toNat < pws.length := Nat.lt_of_lt_of_le hlt hp8
    have hltO : hw.toNat < outCur.length := houtCurL.symm ▸ hltP
    have hmP : (array64 probPtr pws ⋆ (array64 workPtr hdrWs' ⋆
        array64 (workPtr + 64#64) outCur ⋆ R)) mL := fperm% hmL
    fsteps_straight
    refine wp_ld_arr64_i64 hw.toNat hmP
      (by
        dsimp only [Arg.val]; rw [show (0 : BitVec 64) * 8 = 0#64 from rfl, BitVec.add_zero]
        exact bv64_addr_idx8 probPtr hw) hltP ?_; fsteps_straight
    refine wp_group_unit fun _ _ => ?_; fsteps_straight
    have hmO : (array64 (workPtr + 64#64) outCur ⋆ (array64 workPtr hdrWs' ⋆
        array64 probPtr pws ⋆ R)) mL := fperm% hmL
    refine wp_st_arr64_i64 hw.toNat hmO
      (by
        dsimp only [Arg.val]; rw [show (0 : BitVec 64) * 8 = 0#64 from rfl, BitVec.add_zero]
        exact bv64_addr_idx8 (workPtr + 64#64) hw) hltO fun mS hmS => ?_
    dsimp only [Arg.val] at hmS; fsteps_straight
    have hh1 : (hw + 1#64).toNat = hw.toNat + 1 :=
      bv64_add1_toNat hw (Nat.lt_of_le_of_lt hlt (by decide : 8 < 2 ^ 64))
    refine ih (hw + 1#64, ()) mS (by dsimp only; rw [hh1]; exact nat_sub_succ_lt hlt)
      ⟨outCur.set hw.toNat (pws[hw.toNat]'hltP), by rw [List.length_set, houtCurL], fperm% hmS,
        hh1 ▸ hlt, by rw [List.drop_set_of_lt hlt, hdrop8], fun k hk => ?_⟩
    rw [hh1] at hk
    by_cases hkw : k = hw.toNat
    · subst hkw
      rw [getD_set_self outCur hw.toNat _ 0#64 hltO, getElem_eq_getD pws 0#64 hltP rfl]
    · rw [GrindCheckers.Common.getD_set_ne outCur hw.toNat k _ 0#64 hkw]
      exact hhwPrev k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkw)
  · fsteps_straight
    have hhw8 : hw.toNat = 8 :=
      Nat.le_antisymm hhwLe (Nat.not_lt.mp (decide_eq_false_iff_not.mp hgeB))
    have hmL0 : (array64 workPtr hdrWs' ⋆ (array64 probPtr pws ⋆
        array64 (workPtr + 64#64) outCur ⋆ R)) mL := fperm% hmL
    clear hm' hm'0
    refine wp_group_unit fun _ _ => ?_; fsteps_straight
    refine wp_st_arr64_i64 0 hmL0 (bv64_off0_zero _) (list_len_lt8 hhdr'L (by decide))
      fun m1 hm1 => ?_
    fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
    refine wp_group_unit fun _ _ => ?_; fsteps_straight
    refine wp_st_arr64_i64 1 hm1 (bv64_off0 _ _) (by simp [hhdr'L]) fun m2 hm2 => ?_
    fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
    refine wp_group_unit fun _ _ => ?_; fsteps_straight
    refine wp_st_arr64_i64 2 hm2 (bv64_off0 _ _) (by simp [hhdr'L]) fun m3 hm3 => ?_
    fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
    refine wp_group_unit fun _ _ => ?_; fsteps_straight
    refine wp_st_arr64_i64 3 hm3 (bv64_off0 _ _) (by simp [hhdr'L]) fun m4 hm4 => ?_
    fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
    refine wp_st_arr64_i64 4 hm4 (bv64_off0 _ _) (by simp [hhdr'L]) fun m5 hm5 => ?_
    fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
    refine wp_st_arr64_i64 5 hm5 (bv64_off0 _ _) (by simp [hhdr'L]) fun m6 hm6 => ?_
    fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
    refine wp_st_arr64_i64 6 hm6 (bv64_off0 _ _) (by simp [hhdr'L]) fun m7 hm7 => ?_
    fsteps_straight; refine wp_group_unit fun _ _ => ?_; fsteps_straight
    refine wp_st_arr64_i64 7 hm7 (bv64_off0 _ _) (by simp [hhdr'L]) fun mEnd hmEnd => ?_
    fsteps_straight; dsimp only [Arg.val] at hmEnd
    rw [list_set8_eq hdrWs' hhdr'L, getElem_eq_getD hdrWs' 0#64 h0hdr rfl,
      getElem_eq_getD hdrWs' 0#64 h1hdr rfl] at hmEnd
    have hhdrCopy : outCur.take 8 = pws.take 8 := by
      refine List.ext_getElem (by simp [houtCurL]) fun k hk1 _ => ?_
      simp only [List.length_take, houtCurL] at hk1
      have hk8 : k < 8 := Nat.lt_of_lt_of_le hk1 (Nat.min_le_left _ _)
      have hkP : k < pws.length := Nat.lt_of_lt_of_le hk8 hp8
      rw [List.getElem_take, List.getElem_take,
        getElem_eq_getD outCur 0#64 (houtCurL.symm ▸ hkP) rfl,
        getElem_eq_getD pws 0#64 hkP rfl]
      exact hhwPrev k (hhw8.symm ▸ hk8)
    exact hDone outCur mEnd houtCurL hhdrCopy hdrop8 (fperm% hmEnd)

private theorem vp_shift_err_cast {n1 n2 : Nat} (h : n1 = n2) (mode : ShiftMode) (δ e2 em : Rat)
    (yIn1 yOut1 : RVec n1) (yIn2 yOut2 : RVec n2)
    (hIn : ∀ i : Fin n2, yIn1 ⟨i.val, h.symm ▸ i.isLt⟩ = yIn2 i)
    (hOut : ∀ i : Fin n2, yOut1 ⟨i.val, h.symm ▸ i.isLt⟩ = yOut2 i)
    (h2 : normSq (vecSub yOut2 (shiftOpVec mode n2 δ yIn2)) ≤ e2)
    (hInf : ∀ i : Fin n2, (yOut2 i - shiftOpVec mode n2 δ yIn2 i).abs ≤ em) :
    normSq (vecSub yOut1 (shiftOpVec mode n1 δ yIn1)) ≤ e2 ∧
    ∀ i : Fin n1, (yOut1 i - shiftOpVec mode n1 δ yIn1 i).abs ≤ em := by
  subst h
  have heqIn : yIn1 = yIn2 := funext hIn
  have heqOut : yOut1 = yOut2 := funext hOut
  rw [heqIn, heqOut]; exact ⟨h2, hInf⟩

private theorem probBytes_len_ge5 {n p ng len : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hng : ng ≤ p)
    (hL : len * 8 = bwenProbBytesSize n p ng) :
    8 + n * p + n + 5 * p ≤ len := by
  have hszEq := bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hng
  rw [hszEq] at hL; unfold bwenWireHdrBytes at hL
  have hbase : 64 + n * p * 8 + n * 8 + p * 40 ≤ len * 8 := by
    by_cases hpos : 0 < ng
    · rw [ite_eq_left hpos] at hL
      exact hL ▸ Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    · rw [ite_eq_right hpos] at hL; exact Nat.le_of_eq hL.symm
  have h8 : (8 + n * p + n + 5 * p) * 8 = 64 + n * p * 8 + n * 8 + p * 40 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_comm 5 p, Nat.mul_assoc p 5 8]
  exact Nat.le_of_mul_le_mul_right (h8.symm ▸ hbase) (by decide)

private theorem vp_s8_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hApplyVec : Γ.Has "bwen_shf_apply_vec" bwenShfApplyVecSpec)
    {probPtr plen shfPtr workPtr wlen nBV pBV ngBV npBV modeBV deltaHatBit deltaMaxBit : BitVec 64}
    {mode : ShiftMode} {pb sb wb : List UInt8}
    {pws sws hdrWs outWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hworkNe : workPtr ≠ 0#64) (hworkAl : (workPtr &&& 7#64) = 0#64)
    (hpl : plen.toNat = pb.length) (hwl : wlen.toNat = wb.length)
    (hfit : 64 + pb.length ≤ wb.length) (hwb60 : wb.length < 2 ^ 60)
    (hpwsB : bytes64 pws = pb) (hswsB : bytes64 sws = sb)
    (hn2 : 2 ≤ nBV.toNat) (hnM : nBV.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ bwenMaxDim) (hng : ngBV.toNat ≤ pBV.toNat)
    (hnp : npBV.toNat = nBV.toNat * pBV.toNat)
    (hpwsL : pws.length * 8 = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat)
    (hpLenEq : pb.length = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat)
    (hhdrL : hdrWs.length = 8) (houtL : outWs.length = pws.length)
    (hmagP : pws.getD 0 0#64 = bwenWireMagic) (hverP : pws.getD 1 0#64 = bwenWireVersion)
    (hnP : pws.getD 2 0#64 = nBV) (hpP : pws.getD 3 0#64 = pBV) (hngP : pws.getD 4 0#64 = ngBV)
    (hflP : pws.getD 5 0#64 = 0#64)
    (htotP : (pws.getD 7 0#64).toNat = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat)
    (hswL : sws.length = 4) (hs0 : sws.getD 0 0#64 = shf1WireMagic)
    (hs1v : (sws.getD 1 0#64 &&& 0xFFFFFFFF#64) = shf1WireVersion)
    (hs1m : sws.getD 1 0#64 >>> 32#64 = modeBV)
    (hdecM : decodeShiftMode modeBV.toNat = some mode)
    (hmBV : modeBV = BitVec.ofNat 64 (shiftModeToNat mode))
    (hs2 : sws.getD 2 0#64 = deltaHatBit) (hs3 : sws.getD 3 0#64 = deltaMaxBit)
    (hdHatF : f64IsFinite deltaHatBit = true) (hdMaxF : f64IsFinite deltaMaxBit = true)
    (hdMax0 : 0 ≤ f64ValRat deltaMaxBit) (hdMax4 : f64ValRat deltaMaxBit ≤ shf1MaxDelta)
    (hdAbs : (f64ValRat deltaHatBit).abs ≤ f64ValRat deltaMaxBit)
    (hxCopy : ∀ k < npBV.toNat,
      f64IsFinite (pws.getD (8 + k) 0#64) = true ∧
      outWs.getD (8 + k) 0#64 = pws.getD (8 + k) 0#64)
    (htailLp : probNonnegVecOk pws pBV.toNat (8 + npBV.toNat + nBV.toNat) = true)
    (htailLn : probNonnegVecOk pws pBV.toNat (8 + npBV.toNat + nBV.toNat + pBV.toNat) = true)
    (htailRho : probNonnegVecOk pws pBV.toNat
      (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat) = true)
    (htailBox : probBoxOk pws pBV.toNat
      (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat)
      (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat) = true)
    (htailGrp : probGrpOk pws pBV.toNat ngBV.toNat
      (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat)
      (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat +
        bwenAlign8 ((ngBV.toNat + 1) * 4) / 8)
      (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat +
        bwenAlign8 ((ngBV.toNat + 1) * 4) / 8 + bwenAlign8 (ngBV.toNat * 4) / 8) = true)
    (htailCopy : outWs.drop (8 + npBV.toNat + nBV.toNat) = pws.drop (8 + npBV.toNat + nBV.toNat))
    (hm : (array64 workPtr hdrWs ⋆ array64 probPtr pws ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenVarProShiftWitness pb sb wb') → Q (rc, ()) m') :
    wp Γ Q X
      (vpS8 probPtr plen workPtr wlen nBV pBV npBV modeBV deltaHatBit (workPtr + 64#64)) m := by
  have hpLenGe5 : 8 + npBV.toNat + nBV.toNat + 5 * pBV.toNat ≤ pws.length :=
    hnp.symm ▸ probBytes_len_ge5 (Nat.le_trans (by decide) hn2) hnM hp1 hpM hng hpwsL
  have hpLenGe : 8 + npBV.toNat + nBV.toNat ≤ pws.length :=
    Nat.le_trans (Nat.le_add_right _ (5 * pBV.toNat)) hpLenGe5
  have h8npLe : 8 + npBV.toNat ≤ pws.length := Nat.le_trans (Nat.le_add_right _ nBV.toNat) hpLenGe
  have hp8 : 8 ≤ pws.length := Nat.le_trans (Nat.le_add_right 8 npBV.toNat) h8npLe
  have hpwsL8 : pws.length * 8 = pb.length := hpwsL.trans hpLenEq.symm
  have hpb60 : pb.length < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ 64) hfit) hwb60
  have hnpLt : npBV.toNat + nBV.toNat < 2 ^ 56 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (hnp ▸ np_mul_le_max hnM hpM) hnM) (by decide)
  have hnpLt56 : npBV.toNat < 2 ^ 56 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hnpLt
  have hPbMem : array64 probPtr pws = bytes probPtr pb := by
    have h8le : 8 * pws.length ≤ 2 ^ 64 :=
      Nat.le_of_lt (Nat.lt_trans (Nat.mul_comm 8 pws.length ▸ hpwsL8.symm ▸ hpb60) (by decide))
    rw [array64_eq_bytes probPtr pws h8le, hpwsB]
  have hnp8 : (npBV * 8#64).toNat = npBV.toNat * 8 :=
    bv64_mul_toNat_lt
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.le_of_lt hnpLt56)) (by decide))
  have h64np : (64#64 + npBV * 8#64).toNat = 64 + npBV.toNat * 8 := by
    rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, hnp8]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_right 8 (Nat.le_of_lt hnpLt56)) 64) (by decide))
  have hyInAddr : probPtr + 64#64 + npBV * 8#64 =
      probPtr + BitVec.ofNat 64 (8 * (8 + npBV.toNat)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [h64np, BitVec.toNat_ofNat, Nat.mul_add, Nat.mul_comm 8 npBV.toNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.mul_le_mul_right 8 (Nat.le_of_lt hnpLt56)) 64) (by decide))]
  have hyOutAddr : workPtr + 64#64 + 64#64 + npBV * 8#64 =
      workPtr + BitVec.ofNat 64 (128 + 8 * npBV.toNat) := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hlt64 : 128 + 8 * npBV.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.le_of_lt hnpLt56)) 128)
        (by decide)
    rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, h64np, BitVec.toNat_ofNat,
      ← Nat.add_assoc 64 64, show 64 + 64 = 128 from rfl, Nat.mul_comm npBV.toNat 8,
      Nat.mod_eq_of_lt hlt64]
  unfold vpS8; fsteps_straight
  refine head_wp_call (vs := (probPtr + 64#64 + npBV * 8#64,
    workPtr + 64#64 + 64#64 + npBV * 8#64, nBV, deltaHatBit, modeBV, workPtr, ())) rfl
    (hApplyVec _ _ _ _ ⟨fun _ => by
      fsteps_straight; refine wp_jnz_f rfl ?_; fsteps_straight
      rw [hPbMem] at hm
      exact wp_err_nonfin hworkNe hworkAl hwl hfit hhdrL (houtL.symm ▸ hpwsL8) hwb60 hm hQ,
    fun _ _ _ _ _ _ => ?_⟩)
  rw [hyInAddr, hyOutAddr]
  have hPsp1 := array64_split_at' probPtr pws (8 + npBV.toNat) h8npLe
  have hPsp2 := array64_split_at' (probPtr + BitVec.ofNat 64 (8 * (8 + npBV.toNat)))
    (pws.drop (8 + npBV.toNat)) nBV.toNat
    (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hpLenGe)
  have hWsp := work_split_for_apply_vec workPtr hdrWs outWs npBV.toNat nBV.toNat hhdrL
    (houtL.symm ▸ hpLenGe) hnpLt
  let yIn := (pws.drop (8 + npBV.toNat)).take nBV.toNat
  let yOut0 := (outWs.drop (8 + npBV.toNat)).take nBV.toNat
  let err10 := hdrWs ++ outWs.take 2
  let outMid6 := (outWs.drop 2).take 6
  let outX := (outWs.drop 8).take npBV.toNat
  let outTail := outWs.drop (8 + npBV.toNat + nBV.toNat)
  have hmCall : (array64 (workPtr + BitVec.ofNat 64 (128 + 8 * npBV.toNat)) yOut0 ⋆
      array64 workPtr err10 ⋆
      array64 (probPtr + BitVec.ofNat 64 (8 * (8 + npBV.toNat))) yIn ⋆
      (array64 (workPtr + 80#64) outMid6 ⋆ array64 (workPtr + 128#64) outX ⋆
       array64 (workPtr + BitVec.ofNat 64 (128 + 8 * (npBV.toNat + nBV.toNat))) outTail ⋆
       array64 probPtr (pws.take (8 + npBV.toNat)) ⋆
       array64 (probPtr + BitVec.ofNat 64 (8 * (8 + npBV.toNat)) +
         BitVec.ofNat 64 (8 * nBV.toNat)) (pws.drop (8 + npBV.toNat + nBV.toNat)) ⋆
       bytes shfPtr sb ⋆
       bytes (workPtr + BitVec.ofNat 64 (64 + pb.length))
         (wb.drop (64 + pb.length)) ⋆ R)) m := by
    have hm2 : ((array64 workPtr hdrWs ⋆ array64 (workPtr + 64#64) outWs) ⋆
        array64 probPtr pws ⋆ bytes shfPtr sb ⋆
        bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m :=
      fperm% hm
    rw [hWsp, hPsp1, hPsp2, List.drop_drop] at hm2
    exact fperm% hm2
  have hyInL : yIn.length = nBV.toNat := by
    dsimp only [yIn]; rw [List.length_take, List.length_drop,
      Nat.min_eq_left (Nat.le_sub_of_add_le' hpLenGe)]
  have hyOut0L : yOut0.length = nBV.toNat := by
    dsimp only [yOut0]; rw [List.length_take, List.length_drop, houtL,
      Nat.min_eq_left (Nat.le_sub_of_add_le' hpLenGe)]
  have herr10L : err10.length = 10 := by
    dsimp only [err10]; rw [List.length_append, hhdrL, List.length_take, houtL,
      Nat.min_eq_left (Nat.le_trans (by decide) hp8)]
  refine ⟨yIn, yOut0, err10, _, hmCall, hyInL, hyOut0L, herr10L,
    fun ok yOut' err10' m' hyO'L herr10'L hm' hAppOk => ?_⟩
  have houtXL : outX.length = npBV.toNat := by
    dsimp only [outX]; rw [List.length_take, List.length_drop, houtL,
      Nat.min_eq_left (Nat.le_sub_of_add_le' h8npLe)]
  have houtMidL : outMid6.length = 6 := by
    dsimp only [outMid6]; rw [List.length_take, List.length_drop, houtL,
      Nat.min_eq_left (Nat.le_sub_of_add_le' hp8)]
  obtain ⟨hhdr'L, hout'L0, hrejoinW⟩ :=
    work_rejoin_from_apply_vec workPtr err10' outMid6 outX yOut'
    outTail herr10'L houtMidL (by rw [houtXL, hyO'L]; exact hnpLt)
  let hdrWs' := err10'.take 8
  let outWs' := err10'.drop 8 ++ outMid6 ++ outX ++ yOut' ++ outTail
  have hout'L : outWs'.length = pws.length := by
    dsimp only [outWs']; rw [hout'L0, houtXL, hyO'L]
    dsimp only [outTail]; rw [List.length_drop, houtL, Nat.add_sub_cancel' hpLenGe]
  have hmRejoined : (array64 workPtr hdrWs' ⋆ array64 probPtr pws ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs' ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length))
      (wb.drop (64 + pb.length)) ⋆ R) m' := by
    have hPback : (array64 probPtr (pws.take (8 + npBV.toNat)) ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * (8 + npBV.toNat))) yIn ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * (8 + npBV.toNat)) +
          BitVec.ofNat 64 (8 * nBV.toNat)) (pws.drop (8 + npBV.toNat + nBV.toNat))) =
        array64 probPtr pws := by
      rw [hPsp1, hPsp2, List.drop_drop, sep_assoc]
    rw [← hPback]
    have hm'' : ((array64 workPtr err10' ⋆ array64 (workPtr + 80#64) outMid6 ⋆
        array64 (workPtr + 128#64) outX ⋆
        array64 (workPtr + BitVec.ofNat 64 (128 + 8 * outX.length)) yOut' ⋆
        array64 (workPtr + BitVec.ofNat 64 (128 + 8 * (outX.length + yOut'.length))) outTail) ⋆
        (array64 probPtr (pws.take (8 + npBV.toNat)) ⋆
         array64 (probPtr + BitVec.ofNat 64 (8 * (8 + npBV.toNat))) yIn ⋆
         array64 (probPtr + BitVec.ofNat 64 (8 * (8 + npBV.toNat)) +
           BitVec.ofNat 64 (8 * nBV.toNat)) (pws.drop (8 + npBV.toNat + nBV.toNat))) ⋆
        bytes shfPtr sb ⋆
        bytes (workPtr + BitVec.ofNat 64 (64 + pb.length))
      (wb.drop (64 + pb.length)) ⋆ R) m' := by
      rw [houtXL, hyO'L]; exact fperm% hm'
    rw [hrejoinW] at hm''; exact fperm% hm''
  cases ok with
  | false =>
    fsteps_straight; refine wp_jnz_f rfl ?_; fsteps_straight
    rw [hPbMem] at hmRejoined
    exact wp_err_nonfin hworkNe hworkAl hwl hfit hhdr'L (hout'L.symm ▸ hpwsL8) hwb60 hmRejoined hQ
  | true =>
    obtain ⟨_, _, mode', hmode', hyFins, herr2F, herr2NN, hmaxF, hmaxNN, hnsq, hlinf⟩ :=
      hAppOk rfl
    have hmeq : mode' = mode := by rw [hdecM] at hmode'; cases hmode'; rfl
    subst hmeq
    have he0Eq : hdrWs'.getD 0 0#64 = err10'.getD 0 0#64 := by
      dsimp only [hdrWs']; rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by decide),
        ← List.getD_eq_getElem?_getD]
    have he1Eq : hdrWs'.getD 1 0#64 = err10'.getD 1 0#64 := by
      dsimp only [hdrWs']; rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by decide),
        ← List.getD_eq_getElem?_getD]
    clear hm'
    have hstepT : wp Γ Q X
        (vpHdrEmit probPtr plen workPtr nBV pBV modeBV deltaHatBit (workPtr + 64#64)) m' := by
      refine vp_s8_hdr_emit_wp hp8 hhdr'L hout'L (fperm% hmRejoined) ?_
      intro outCur mEnd houtCurL hhdrCopy hdrop8 hmEnd
      let owsFinal : List (BitVec 64) :=
        [1#64, hdrWs'.getD 0 0#64, hdrWs'.getD 1 0#64, deltaHatBit, modeBV, nBV, pBV, plen]
      obtain ⟨hlenEnd, htkEnd, hdtEnd, hjoinEnd⟩ :=
        work_rejoin_hdr_body (workPtr := workPtr) (wb := wb)
          (hdrWs' := owsFinal) (outWs' := outCur) hfit rfl (houtCurL.symm ▸ hpwsL8) hwb60
      refine hQ 1#64 _ mEnd hlenEnd (Or.inr rfl) ?_ ?_
      · rw [← hjoinEnd, ← hPbMem]; exact fperm% hmEnd
      · intro _
        have hgetDrop8 : ∀ idx : Nat, 8 ≤ idx →
            outCur.getD idx 0#64 = outWs'.getD idx 0#64 := fun idx hge => by
          have h1 := congrArg (fun l => l.getD (idx - 8) 0#64) hdrop8
          simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at h1
          rwa [Nat.add_sub_cancel' hge] at h1
        have h8mid : (err10'.drop 8 ++ outMid6).length = 8 := by
          rw [List.length_append, List.length_drop, herr10'L, houtMidL]
        have hXcopy' : ∀ k < nBV.toNat * pBV.toNat,
            outCur.getD (8 + k) 0#64 = pws.getD (8 + k) 0#64 := fun k hk => by
          have hknp : k < npBV.toNat := hnp.symm ▸ hk
          rw [hgetDrop8 (8 + k) (Nat.le_add_right 8 k)]
          have hrew : outWs' = (err10'.drop 8 ++ outMid6) ++ (outX ++ (yOut' ++ outTail)) := by
            dsimp only [outWs']; simp only [List.append_assoc]
          rw [hrew, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (h8mid.symm ▸ Nat.le_add_right 8 k), h8mid,
            Nat.add_sub_cancel_left,
            List.getElem?_append_left (houtXL.symm ▸ hknp), ← List.getD_eq_getElem?_getD]
          have hxG : outX.getD k 0#64 = outWs.getD (8 + k) 0#64 := by
            rw [← getElem_eq_getD outX 0#64 (houtXL.symm ▸ hknp) rfl]
            dsimp only [outX]
            rw [List.getElem_take, List.getElem_drop,
              getElem_eq_getD outWs 0#64
                (houtL.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hknp 8) h8npLe) rfl]
          rw [hxG]; exact (hxCopy k hknp).2
        have hyOutGet : ∀ i : Fin nBV.toNat,
            outCur.getD (8 + nBV.toNat * pBV.toNat + i.val) 0#64 =
              yOut'.getD i.val 0#64 := fun i => by
          rw [hgetDrop8 _ (Nat.le_trans (Nat.le_add_right 8 _) (Nat.le_add_right _ _))]
          have h8x : (err10'.drop 8 ++ outMid6 ++ outX).length = 8 + nBV.toNat * pBV.toNat := by
            rw [List.length_append, h8mid, houtXL, hnp]
          have hrew : outWs' = (err10'.drop 8 ++ outMid6 ++ outX) ++ (yOut' ++ outTail) := by
            dsimp only [outWs']; simp only [List.append_assoc]
          rw [hrew, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (h8x.symm ▸ Nat.le_add_right _ i.val), h8x,
            Nat.add_sub_cancel_left,
            List.getElem?_append_left (hyO'L.symm ▸ i.isLt), ← List.getD_eq_getElem?_getD]
        have hyInGet : ∀ i : Fin nBV.toNat,
            yIn.getD i.val 0#64 =
              pws.getD (8 + nBV.toNat * pBV.toNat + i.val) 0#64 := fun i => by
          rw [← getElem_eq_getD yIn 0#64 (hyInL.symm ▸ i.isLt) rfl]
          dsimp only [yIn]
          rw [List.getElem_take, List.getElem_drop,
            getElem_eq_getD pws 0#64
              (Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt (8 + npBV.toNat)) hpLenGe) rfl, hnp]
        have htailCopy' : outCur.drop (8 + nBV.toNat * pBV.toNat + nBV.toNat) =
            pws.drop (8 + nBV.toNat * pBV.toNat + nBV.toNat) := by
          have h1 : outCur.drop (8 + nBV.toNat * pBV.toNat + nBV.toNat) =
              (outCur.drop 8).drop (nBV.toNat * pBV.toNat + nBV.toNat) := by
            rw [List.drop_drop, Nat.add_assoc]
          rw [h1, hdrop8, List.drop_drop, ← Nat.add_assoc, ← hnp]
          have h8xy : (err10'.drop 8 ++ outMid6 ++ outX ++ yOut').length =
              8 + npBV.toNat + nBV.toNat := by
            rw [List.length_append, List.length_append, h8mid, houtXL, hyO'L]
          dsimp only [outWs']
          rw [List.drop_left' h8xy]
          exact htailCopy
        have hxInFin : ∀ (i : Fin nBV.toNat) (j : Fin pBV.toNat),
            f64IsFinite (pws.getD (8 + j.val * nBV.toNat + i.val) 0#64) = true := fun i j => by
          have hlt : j.val * nBV.toNat + i.val < npBV.toNat := by
            have h1 : j.val * nBV.toNat + nBV.toNat ≤ pBV.toNat * nBV.toNat := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right nBV.toNat j.isLt
            rw [Nat.mul_comm pBV.toNat nBV.toNat, ← hnp] at h1
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) h1
          rw [Nat.add_assoc 8 (j.val * nBV.toNat) i.val]; exact (hxCopy _ hlt).1
        have hyInFin : ∀ i : Fin nBV.toNat,
            f64IsFinite (pws.getD (8 + nBV.toNat * pBV.toNat + i.val) 0#64) = true :=
          fun i => by rw [← hyInGet i]; exact (hyFins i).1
        have hyOutFin : ∀ i : Fin nBV.toNat,
            f64IsFinite (outCur.getD (8 + nBV.toNat * pBV.toNat + i.val) 0#64) = true :=
          fun i => by rw [hyOutGet i]; exact (hyFins i).2
        rw [hnp] at htailLp htailLn htailRho htailBox htailGrp
        obtain ⟨P, Psh, hPn, hPp, _, hN, hsame, hdecP, hdecPsh, hXeq, hYeq⟩ :=
          decodeProbWords_of_varpro_copy hpwsL houtCurL ⟨Nat.le_trans (by decide) hn2, hnM⟩
            ⟨hp1, hpM⟩ hng hmagP hverP (congrArg BitVec.toNat hnP) (congrArg BitVec.toNat hpP)
            (congrArg BitVec.toNat hngP) hflP htotP
            hxInFin hyInFin hXcopy' hyOutFin
            htailLp htailLn htailRho htailBox htailGrp hhdrCopy htailCopy'
        have hnBVeq : nBV = BitVec.ofNat 64 P.n := by
          apply BitVec.eq_of_toNat_eq; rw [hPn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nBV.isLt]
        have hpBVeq : pBV = BitVec.ofNat 64 P.p := by
          apply BitVec.eq_of_toNat_eq; rw [hPp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt pBV.isLt]
        have hplBVeq : plen = BitVec.ofNat 64 pb.length := by
          apply BitVec.eq_of_toNat_eq
          rw [hpl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hpl ▸ plen.isLt)]
        have herrCast := vp_shift_err_cast hPn mode' (-f64ValRat deltaHatBit)
          (f64ValRat (err10'.getD 0 0#64)) (f64ValRat (err10'.getD 1 0#64))
          P.y (fun i : Fin P.n => Psh.y ⟨i.val, hN.symm ▸ i.isLt⟩)
          (fun i : Fin nBV.toNat => f64ValRat (yIn.getD i.val 0#64))
          (fun i : Fin nBV.toNat => f64ValRat (yOut'.getD i.val 0#64))
          (fun i => by rw [(hYeq i).1, hyInGet i])
          (fun i => by rw [(hYeq i).2, hyOutGet i])
          hnsq hlinf
        exact ⟨pws, sws, owsFinal, outCur, P, Psh, hN, hsame, mode',
          deltaHatBit, deltaMaxBit, err10'.getD 0 0#64, err10'.getD 1 0#64,
          hpwsB, hswsB, htkEnd.symm, hdtEnd.symm, hlenEnd.symm ▸ hfit, hdecP, hdecPsh,
          hPn.symm ▸ hn2, hXeq, hswL, hs0, hs1v, hs1m ▸ hdecM, hs2, hs3,
          hdHatF, hdMaxF, hdMax0, hdMax4, hdAbs,
          rfl, rfl, by dsimp only [owsFinal]; exact he0Eq,
          by dsimp only [owsFinal]; exact he1Eq,
          rfl, by dsimp only [owsFinal]; exact hmBV, by dsimp only [owsFinal]; exact hnBVeq,
          by dsimp only [owsFinal]; exact hpBVeq, by dsimp only [owsFinal]; exact hplBVeq,
          herr2F, herr2NN, hmaxF, hmaxNN, herrCast.1, herrCast.2⟩
    exact head_wp_jnz (vc := true) rfl (fun _ => hstepT) (fun h => nomatch h)

/-! ## 3. Exported Entry WP & Closed `21`-Function `Module.ok` (`<= std3`) -/

/-- **EXPORT (`bwen_varpro_shift_apply_bytes`) WP Soundness (`<= std3`, `0` sorry):**
Certifies that on return code `1#64`, `work[0..64+pb.length)` carries the 64-byte certified `SHF1`
header + `P_shifted` `BWN1` payload satisfying `BwenVarProShiftWitness pb sb wb'`. -/
public theorem bwen_varpro_shift_apply_bytes_wp {Γ : Env}
    (hApplyVec : Γ.Has "bwen_shf_apply_vec" bwenShfApplyVecSpec) :
    ∀ xs m Q X, bwenVarProShiftApplyBytesSpec xs m Q X →
      Func.wp Γ bwen_varpro_shift_apply_bytes_body xs m Q X := by
  intro (probPtr, plen, shfPtr, slen, workPtr, wlen, ()) m Q X hspec
  obtain ⟨pb, sb, wb, R, hm, hpl, hsl, hwl, hpb60, hsb60, hwb60, hQ⟩ := hspec
  unfold Func.wp
  rw [vpSplit_eq]
  refine vp_entry_slice_wp hpl hsl hwl (wp_err_buf hwl hwb60 hm hQ) ?_
  intro hworkNe hworkAl hplenMod hpb64 hsb32 hfit
  obtain ⟨pws, hpwsB, hpwsL8, hpwsArr⟩ := bytes_mod8_to_array64 (p := probPtr) hplenMod hpb60
  obtain ⟨sws, hswsB, hswsL8, hswsArr⟩ :=
    bytes_mod8_to_array64 (p := shfPtr) (by rw [hsb32]) hsb60
  obtain ⟨hdrWs, outWs, hhdrL, houtL8, _, _, hWorkSp⟩ :=
    work_split_hdr_body hfit hplenMod hwb60 (workPtr := workPtr)
  have hp8 : 8 ≤ pws.length :=
    Nat.le_of_mul_le_mul_right (hpwsL8.symm ▸ hpb64) (by decide : 0 < 8)
  have hsw4 : sws.length = 4 :=
    Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) (hswsL8.trans hsb32)
  have houtL : outWs.length = pws.length :=
    Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) (houtL8.trans hpwsL8.symm)
  have hm0 : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m := by
    rw [hWorkSp] at hm; exact fperm% hm
  have hmP : (array64 probPtr pws ⋆ (array64 workPtr hdrWs ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R)) m := by
    rw [← hpwsArr] at hm0; exact fperm% hm0
  refine vp_s1_slice_wp hp8 hmP (wp_err_prob hworkNe hworkAl hwl hfit hhdrL houtL8 hwb60 hm0 hQ) ?_
  intro nBV pBV ngBV hn2 hnM hp1 hpM hng hmagP hverP hnP hpP hngP hflP
  refine vp_s2_slice_wp hn2 hnM hp1 hpM hng hp8 (hpl.trans hpwsL8.symm) hmP
    (wp_err_prob hworkNe hworkAl hwl hfit hhdrL houtL8 hwb60 hm0 hQ) ?_
  intro npBV hnp hpwsL htotP
  have hpLenEq : pb.length = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat :=
    hpwsL8.symm.trans hpwsL
  have hmS : (array64 shfPtr sws ⋆ (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R)) m := by
    rw [← hswsArr] at hm0; exact fperm% hm0
  refine vp_s3_slice_wp hsw4 hmS (wp_err_shf hworkNe hworkAl hwl hfit hhdrL houtL8 hwb60 hm0 hQ) ?_
  intro modeBV deltaHatBit deltaMaxBit mode hs0 hs1v hs1m hdecM hmBV hs2 hs3
    hdHatF hdMaxF hdMax0 hdMax4 hdAbs
  have hnpLt : npBV.toNat < 2 ^ 56 := hnp.symm ▸ np_mul_lt56 hnM hpM
  have hpLenGe5 : 8 + npBV.toNat + nBV.toNat + 5 * pBV.toNat ≤ pws.length :=
    hnp.symm ▸ probBytes_len_ge5 (Nat.le_trans (by decide) hn2) hnM hp1 hpM hng hpwsL
  have h8npLe : 8 + npBV.toNat ≤ pws.length :=
    Nat.le_trans (Nat.le_add_right _ nBV.toNat)
      (Nat.le_trans (Nat.le_add_right _ (5 * pBV.toNat)) hpLenGe5)
  have hmPO : (array64 probPtr pws ⋆ array64 (workPtr + 64#64) outWs ⋆
      (array64 workPtr hdrWs ⋆ bytes shfPtr sb ⋆
       bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R)) m :=
    fperm% hmP
  refine vp_s4_slice_wp hnpLt h8npLe houtL hmPO
    (fun outWs' m' hout'L hm' => by
      have hm'0 : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes shfPtr sb ⋆
          array64 (workPtr + 64#64) outWs' ⋆
          bytes (workPtr + BitVec.ofNat 64 (64 + pb.length))
          (wb.drop (64 + pb.length)) ⋆ R) m' := by
        rw [← hpwsArr]; exact fperm% hm'
      exact wp_err_prob hworkNe hworkAl hwl hfit hhdrL (hout'L.symm ▸ hpwsL8) hwb60 hm'0 hQ) ?_
  intro outWs1 m1 hout1L hm1 hxCopy
  have hm1Err : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs1 ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m1 := by
    rw [← hpwsArr]; exact fperm% hm1
  have hm1P : (array64 probPtr pws ⋆ (array64 (workPtr + 64#64) outWs1 ⋆
      (array64 workPtr hdrWs ⋆ bytes shfPtr sb ⋆
       bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R))) m1 :=
    fperm% hm1
  refine vp_s5_slice_wp hn2 hnM hp1 hpM hnp hpLenGe5 hm1P
    (wp_err_prob hworkNe hworkAl hwl hfit hhdrL (hout1L.symm ▸ hpwsL8) hwb60 hm1Err hQ) ?_
  intro offLpBV hoffLpEq htailLp htailLn htailRho htailBox
  have hLenPos : 0 < ngBV.toNat →
      (8 + npBV.toNat + nBV.toNat) + 5 * pBV.toNat + bwenAlign8 ((ngBV.toNat + 1) * 4) / 8 +
        bwenAlign8 (ngBV.toNat * 4) / 8 + ngBV.toNat ≤ pws.length := fun hpos => by
    have hszEq := bwenProbBytesSize_eq_of_valid (Nat.le_trans (by decide) hn2) hnM hp1 hpM hng
    rw [hszEq, ite_eq_left hpos] at hpwsL
    unfold bwenWireHdrBytes at hpwsL
    have h1 := bwenAlign8_div8_mul8 ((ngBV.toNat + 1) * 4)
    have h2 := bwenAlign8_div8_mul8 (ngBV.toNat * 4)
    have hmul8 : ((8 + npBV.toNat + nBV.toNat) + 5 * pBV.toNat +
        bwenAlign8 ((ngBV.toNat + 1) * 4) / 8 + bwenAlign8 (ngBV.toNat * 4) / 8 + ngBV.toNat) * 8 =
        pws.length * 8 := by
      rw [hpwsL, hnp, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        h1, h2, Nat.mul_assoc 5 pBV.toNat 8, Nat.mul_comm 5 (pBV.toNat * 8),
        Nat.mul_assoc pBV.toNat 8 5]
    exact Nat.le_of_eq (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) hmul8)
  refine vp_s6_slice_wp hp1 hpM hng hoffLpEq (hpwsL8.symm ▸ hpb60) hLenPos hm1P
    (wp_err_prob hworkNe hworkAl hwl hfit hhdrL (hout1L.symm ▸ hpwsL8) hwb60 hm1Err hQ)
    (wp_err_prob hworkNe hworkAl hwl hfit hhdrL (hout1L.symm ▸ hpwsL8) hwb60 hm1Err hQ) ?_
  intro htailGrp
  have hoffLe : 8 + npBV.toNat + nBV.toNat ≤ pws.length :=
    Nat.le_trans (Nat.le_add_right _ (5 * pBV.toNat)) hpLenGe5
  refine vp_s7_slice_wp (plen := plen) hoffLpEq (by rw [hpl, hpLenEq, ← hpwsL]) (hpl.symm ▸ hpb60)
    hoffLe hout1L hm1 ?_
  intro outWs2 m2 hout2L hm2 htk2 htailCopy
  have hxCopy2 : ∀ k < npBV.toNat,
      f64IsFinite (pws.getD (8 + k) 0#64) = true ∧
      outWs2.getD (8 + k) 0#64 = pws.getD (8 + k) 0#64 := fun k hk => by
    have h1 := congrArg (fun l => l.getD (8 + k) 0#64) htk2
    have hlt8k : 8 + k < 8 + npBV.toNat + nBV.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk 8) (Nat.le_add_right _ nBV.toNat)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt8k] at h1
    have h2 : outWs2.getD (8 + k) 0#64 = outWs1.getD (8 + k) 0#64 := by
      simpa only [List.getD_eq_getElem?_getD] using h1
    rw [h2]; exact hxCopy k hk
  have h5pEq : 8 + npBV.toNat + nBV.toNat +
      pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat =
      8 + npBV.toNat + nBV.toNat + 5 * pBV.toNat := by
    have h2 : ∀ a b, a + b + b = a + 2 * b := fun a b => by rw [Nat.two_mul, Nat.add_assoc]
    have h3 : ∀ a b, a + b + b + b = a + 3 * b := fun a b => by
      rw [show 3 * b = 2 * b + b from Nat.succ_mul 2 b, ← Nat.add_assoc a (2 * b) b, ← h2 a b]
    have h4 : ∀ a b, a + b + b + b + b = a + 4 * b := fun a b => by
      rw [show 4 * b = 3 * b + b from Nat.succ_mul 3 b, ← Nat.add_assoc a (3 * b) b, ← h3 a b]
    rw [show 5 * pBV.toNat = 4 * pBV.toNat + pBV.toNat from Nat.succ_mul 4 _,
      ← Nat.add_assoc (8 + npBV.toNat + nBV.toNat) (4 * pBV.toNat) pBV.toNat,
      ← h4 (8 + npBV.toNat + nBV.toNat) pBV.toNat]
  exact vp_s8_wp hApplyVec hworkNe hworkAl hpl hwl hfit hwb60 hpwsB hswsB
    hn2 hnM hp1 hpM hng hnp hpwsL hpLenEq hhdrL hout2L
    hmagP hverP hnP hpP hngP hflP htotP hsw4 hs0 hs1v hs1m hdecM hmBV hs2 hs3
    hdHatF hdMaxF hdMax0 hdMax4 hdAbs hxCopy2
    htailLp htailLn htailRho htailBox (h5pEq.symm ▸ htailGrp) htailCopy (fperm% hm2) hQ

/-- Segment certificate for all `3` functions of `bwen_varpro_shift_apply.h`. -/
public theorem varProShiftCert : SegCert iv64Specs varProShiftFns varProShiftSpecs := by
  intro Γ hIv hSat
  has_spec hAddLo : "f64_add_lo", f64AddLoSpec from hIv in iv64Specs
  has_spec hAddHi : "f64_add_hi", f64AddHiSpec from hIv in iv64Specs
  has_spec hSubLo : "f64_sub_lo", f64SubLoSpec from hIv in iv64Specs
  has_spec hSubHi : "f64_sub_hi", f64SubHiSpec from hIv in iv64Specs
  has_spec hMulLo : "f64_mul_lo", f64MulLoSpec from hIv in iv64Specs
  has_spec hMulHi : "f64_mul_hi", f64MulHiSpec from hIv in iv64Specs
  has_spec hWts : "bwen_shf_weights", bwenShfWeightsSpec from hSat in varProShiftSpecs
  has_spec hApp : "bwen_shf_apply_vec", bwenShfApplyVecSpec from hSat in varProShiftSpecs
  exact
    ⟨SpecEntry.Impl.of (bwen_shf_weights_wp (Γ := Γ) hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi),
     SpecEntry.Impl.of (bwen_shf_apply_vec_wp (Γ := Γ) hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi
       hWts),
     SpecEntry.Impl.of (bwen_varpro_shift_apply_bytes_wp (Γ := Γ) hApp),
     trivial⟩

/-- Complete `21`-function `TableImpl` for `Src.Spectral.VarProShift.bwenVarProShiftMod`. -/
public theorem bwenVarProShiftTableImpl (Γ : Env) (hSat : Γ.Sat bwenVarProShiftSpecs) :
    TableImpl Γ bwenVarProShiftMod.fns bwenVarProShiftSpecs := by
  have h1 := iv64Cert Γ (Env.Sat.nil Γ) hSat.left
  have h2 := varProShiftCert Γ hSat.left hSat.right
  rw [bwenVarProShiftFns_eq]
  exact TableImpl.append_sigs h1 iv64Specs_sigs h2

/-- **Closed `21`-Function Module Correctness (`<= std3`, `0` sorry):**
Every function in `bwenVarProShiftMod` (`18` `iv64.h` + `3` `bwen_varpro_shift_apply.h` fns)
satisfies its canonical contract in `bwenVarProShiftEnv`. -/
public theorem bwenVarProShiftModule_ok :
    ModuleOk bwenVarProShiftEnv Src.Spectral.VarProShift.bwenVarProShiftMod :=
  ModuleOk.ofCanonicalTrie bwenVarProShiftMod_checkAcyclicTrie bwenVarProShiftMod_allWf
    bwenVarProShiftSpecs_names bwenVarProShiftTableImpl

#assert_std3 bwen_varpro_shift_apply_bytes_wp
#assert_std3 bwenVarProShiftTableImpl
#assert_std3 bwenVarProShiftModule_ok

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Entry
