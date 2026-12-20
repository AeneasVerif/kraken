/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.FramedDeps
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.RoundHelpers
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas

/-! # WP Soundness Proof for `kissat_backbone_round` (`Proofs.Backbone.kissat_backbone_round`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Backbone

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Src.Backbone LeanQbe.T.Examples.Kissat.Proofs.Lib

/-! ## 0. Pure `Nat` / `BitVec` & Separation Micro-Kit -/

private theorem br_lit_lt_2mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) : l < 2 * mv :=
  Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)

private theorem br_lit_div2_lt {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) : l / 2 < mv :=
  Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hl) hcv

private theorem br_xor1_lt {l n : Nat} (hl : l < 2 * n) : l ^^^ 1 < 2 * n := by
  have hdiv : (l ^^^ 1) / 2 = l / 2 := by
    rw [show (2 : Nat) = 2 ^ 1 from rfl, ← Nat.shiftRight_eq_div_pow,
      ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]
    exact Nat.xor_zero _
  have hlt : (l ^^^ 1) / 2 < n := hdiv ▸ Nat.div_lt_of_lt_mul hl
  have hmod : (l ^^^ 1) % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [← Nat.div_add_mod (l ^^^ 1) 2]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmod _)
    (Nat.mul_succ 2 _ ▸ Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hlt))

private theorem br_add1_lt {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hx

private theorem br_add1_64 {x : BitVec 64} {b mv : Nat} (hx : x.toNat < b) (hb : b ≤ 2 * mv)
    (hmv : mv < 2 * dimacsBound) : (x + 1#64).toNat = x.toNat + 1 :=
  br_add1_lt (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hx hb))
    (Nat.lt_trans (Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left hmv (by decide)))
      (by decide : 2 * (2 * dimacsBound) + 1 < 2 ^ 64)))

private theorem br_add1_64_le {x : BitVec 64} {mv : Nat} (hx : x.toNat ≤ mv)
    (hmv : mv < 2 * dimacsBound) : (x + 1#64).toNat = x.toNat + 1 :=
  br_add1_lt (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt hx hmv))
    (by decide : 2 * dimacsBound + 1 < 2 ^ 64))

private theorem br_lt_2p62 {x mv : Nat} (hx : x ≤ 2 * mv) (hmv : mv < 2 * dimacsBound) :
    x < 2 ^ 62 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt hx (Nat.mul_lt_mul_of_pos_left hmv (by decide)))
    (by decide : 2 * (2 * dimacsBound) < 2 ^ 62)

private theorem br_shl1_64 {x : BitVec 64} (hx : x.toNat < 2 * dimacsBound) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hx (by decide)) (by decide))]

private theorem br_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)

private theorem br_sw64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem br_ofNat64_sw32 (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, br_sw64, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem br_mul4_eq (x : BitVec 64) : BitVec.ofNat 64 (4 * x.toNat) = x * 4#64 := by
  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.mul_comm]

private theorem br_addr_u32 (base : BitVec 64) {idx : BitVec 32} {n : Nat} (hn : idx.toNat = n) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn; congr 1; rw [← br_mul4_eq, br_sw64]; rfl

private theorem br_addr_u64 (base : BitVec 64) {idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn; exact congrArg (base + ·) (br_mul4_eq idx).symm

private theorem br_addr_u8 (base : BitVec 64) {idx : BitVec 32} {n : Nat} (hn : idx.toNat = n) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * n) := by
  subst hn; congr 1; rw [show i8.bytes = 1 from rfl, Nat.one_mul, br_ofNat64_sw32]

private theorem br_shr1_toNat (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem br_xor1_toNat (x : BitVec 32) : (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  rw [BitVec.toNat_xor]; rfl

private theorem bb_int8_eq_zero_of_not_pos_neg {v : BitVec 8}
    (h1 : (0#32).slt (BitVec.signExtend 32 v) = false)
    (h2 : (BitVec.signExtend 32 v).slt 0#32 = false) : v = 0#8 := by
  revert v h1 h2; decide

private theorem bb_int8_eq_zero_of_sext_eq_zero {v : BitVec 8}
    (h : v.signExtend 32 = (0#8).signExtend 32) : v = 0#8 := by
  revert v h; decide

section Sep
variable {A B C D : Mem 64 → Prop} {m : Mem 64}
private theorem sep_f1 (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rw [sep_assoc] at h; exact h
private theorem sep_u1 (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := by rw [← sep_assoc] at h; exact h
private theorem sep_f2 (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by
  rw [sep_comm A B, sep_assoc] at h; exact h
private theorem sep_u2 (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by
  rw [← sep_assoc, sep_comm B A] at h; exact h
end Sep

private def BbMem (h : FullHdr) (vs : ArrVals) (hp : BitVec 64) (R : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ ArrSet h bbRoundArrs vs ⋆ R) m

section BbMemAccess
variable {h : FullHdr} {vs : ArrVals} {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}

private theorem bbm_vals (hm : BbMem h vs hp R m) :
    (array (t := i8) h.values vs.values ⋆ (Eq (h.At hp) ⋆ (array (t := i32) h.flags vs.flags ⋆
      (array (t := i8) h.mark vs.mark ⋆ (array (t := i32) h.level vs.level ⋆
      (array (t := i32) h.reason vs.reason ⋆ (array (t := i32) h.trail vs.trail ⋆
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R))))))))))) m := by
  unfold BbMem at hm; rw [arrSet_bbRound] at hm; simp only [sep_assoc] at hm
  rw [← sep_assoc, sep_comm (Eq (h.At hp)), sep_assoc] at hm; exact hm

private theorem bbm_vals_u {vl : List (BitVec 8)}
    (hm : (array (t := i8) h.values vl ⋆ (Eq (h.At hp) ⋆ (array (t := i32) h.flags vs.flags ⋆
      (array (t := i8) h.mark vs.mark ⋆ (array (t := i32) h.level vs.level ⋆
      (array (t := i32) h.reason vs.reason ⋆ (array (t := i32) h.trail vs.trail ⋆
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R))))))))))) m) :
    BbMem h { vs with values := vl } hp R m := by
  unfold BbMem; rw [arrSet_bbRound]; simp only [sep_assoc]
  rw [← sep_assoc, sep_comm (Eq (h.At hp)), sep_assoc]; exact hm

private theorem bbm_fl (hm : BbMem h vs hp R m) :
    (array (t := i32) h.flags vs.flags ⋆ ((Eq (h.At hp) ⋆ array (t := i8) h.values vs.values) ⋆
      (array (t := i8) h.mark vs.mark ⋆ (array (t := i32) h.level vs.level ⋆
      (array (t := i32) h.reason vs.reason ⋆ (array (t := i32) h.trail vs.trail ⋆
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R)))))))))) m := by
  unfold BbMem at hm; rw [arrSet_bbRound] at hm; simp only [sep_assoc] at hm
  rw [← sep_assoc (Eq (h.At hp)), ← sep_assoc (Eq (h.At hp) ⋆ _),
    sep_comm (Eq (h.At hp) ⋆ _), sep_assoc] at hm; exact hm

private theorem bbm_fl_u {fl : List (BitVec 32)}
    (hm : (array (t := i32) h.flags fl ⋆ ((Eq (h.At hp) ⋆ array (t := i8) h.values vs.values) ⋆
      (array (t := i8) h.mark vs.mark ⋆ (array (t := i32) h.level vs.level ⋆
      (array (t := i32) h.reason vs.reason ⋆ (array (t := i32) h.trail vs.trail ⋆
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R)))))))))) m) :
    BbMem h { vs with flags := fl } hp R m := by
  unfold BbMem; rw [arrSet_bbRound]; simp only [sep_assoc]
  rw [← sep_assoc (Eq (h.At hp)), ← sep_assoc (Eq (h.At hp) ⋆ _),
    sep_comm (Eq (h.At hp) ⋆ _), sep_assoc]; exact hm

private theorem bbm_lvl (hm : BbMem h vs hp R m) :
    (array (t := i32) h.level vs.level ⋆ (((array (t := i8) h.values vs.values ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.mark vs.mark) ⋆
      (array (t := i32) h.reason vs.reason ⋆ (array (t := i32) h.trail vs.trail ⋆
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ (Eq (h.At hp) ⋆ R)))))))))) m := by
  unfold BbMem at hm; rw [arrSet_bbRound] at hm
  exact sep_f2 (sep_f1 (sep_f1 (sep_f1 (sep_f1 (sep_f1 (sep_f1 (sep_f2 hm)))))))

private theorem bbm_lvl_u {lv : List (BitVec 32)}
    (hm : (array (t := i32) h.level lv ⋆ (((array (t := i8) h.values vs.values ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.mark vs.mark) ⋆
      (array (t := i32) h.reason vs.reason ⋆ (array (t := i32) h.trail vs.trail ⋆
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ (Eq (h.At hp) ⋆ R)))))))))) m) :
    BbMem h { vs with level := lv } hp R m := by
  unfold BbMem; rw [arrSet_bbRound]
  exact sep_u2 (sep_u1 (sep_u1 (sep_u1 (sep_u1 (sep_u1 (sep_u1 (sep_u2 hm)))))))

private theorem bbm_rsn (hm : BbMem h vs hp R m) :
    (array (t := i32) h.reason vs.reason ⋆ (((array (t := i8) h.values vs.values ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.mark vs.mark ⋆
      array (t := i32) h.level vs.level) ⋆
      (array (t := i32) h.trail vs.trail ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆
      (array (t := i32) h.watch_stk vs.watch_stk ⋆ (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ (Eq (h.At hp) ⋆ R))))))))) m := by
  unfold BbMem at hm; rw [arrSet_bbRound] at hm
  exact sep_f2 (sep_f1 (sep_f1 (sep_f1 (sep_f1 (sep_f1 (sep_f2 hm))))))

private theorem bbm_rsn_u {rs : List (BitVec 32)}
    (hm : (array (t := i32) h.reason rs ⋆ (((array (t := i8) h.values vs.values ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.mark vs.mark ⋆
      array (t := i32) h.level vs.level) ⋆
      (array (t := i32) h.trail vs.trail ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆
      (array (t := i32) h.watch_stk vs.watch_stk ⋆ (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ (Eq (h.At hp) ⋆ R))))))))) m) :
    BbMem h { vs with reason := rs } hp R m := by
  unfold BbMem; rw [arrSet_bbRound]
  exact sep_u2 (sep_u1 (sep_u1 (sep_u1 (sep_u1 (sep_u1 (sep_u2 hm))))))

private theorem bbm_trl (hm : BbMem h vs hp R m) :
    (array (t := i32) h.trail vs.trail ⋆ (((array (t := i8) h.values vs.values ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.mark vs.mark ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason) ⋆
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ (Eq (h.At hp) ⋆ R)))))))) m := by
  unfold BbMem at hm; rw [arrSet_bbRound] at hm
  exact sep_f2 (sep_f1 (sep_f1 (sep_f1 (sep_f1 (sep_f2 hm)))))

private theorem bbm_trl_u {tr : List (BitVec 32)}
    (hm : (array (t := i32) h.trail tr ⋆ (((array (t := i8) h.values vs.values ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.mark vs.mark ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason) ⋆
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ (Eq (h.At hp) ⋆ R)))))))) m) :
    BbMem h { vs with trail := tr } hp R m := by
  unfold BbMem; rw [arrSet_bbRound]
  exact sep_u2 (sep_u1 (sep_u1 (sep_u1 (sep_u1 (sep_u2 hm)))))

private theorem bbm_ws1 (hm : BbMem h vs hp R m) :
    (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ (((array (t := i8) h.values vs.values ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.mark vs.mark ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
      array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk) ⋆
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ (Eq (h.At hp) ⋆ R))))) m := by
  unfold BbMem at hm; rw [arrSet_bbRound] at hm; exact sep_f2 (sep_f1 (sep_f2 hm))

private theorem bbm_ws1_u {w1 : List (BitVec 32)}
    (hm : (array (t := i32) h.work_stk1 w1 ⋆ (((array (t := i8) h.values vs.values ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.mark vs.mark ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
      array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk) ⋆
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ (Eq (h.At hp) ⋆ R))))) m) :
    BbMem h { vs with work_stk1 := w1 } hp R m := by
  unfold BbMem; rw [arrSet_bbRound]; exact sep_u2 (sep_u1 (sep_u2 hm))

private theorem bbm_ws2 (hm : BbMem h vs hp R m) :
    (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ ((array (t := i8) h.values vs.values ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.mark vs.mark ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
      array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.work_stk1 vs.work_stk1) ⋆
      (Eq (h.At hp) ⋆ R))) m := by
  unfold BbMem at hm; rw [arrSet_bbRound] at hm; exact sep_f2 (sep_f2 hm)

private theorem bbm_ws2_u {w2 : List (BitVec 32)}
    (hm : (array (t := i32) h.work_stk2 w2 ⋆ ((array (t := i8) h.values vs.values ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.mark vs.mark ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
      array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.work_stk1 vs.work_stk1) ⋆
      (Eq (h.At hp) ⋆ R))) m) :
    BbMem h { vs with work_stk2 := w2 } hp R m := by
  unfold BbMem; rw [arrSet_bbRound]; exact sep_u2 (sep_u2 hm)
end BbMemAccess

/-! ## 1. `O(1)` `FC.Head` Step & Memory Combinators -/

private def brLdHdr (hp : BitVec 64) (off : Nat) (k : Val i64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p => .load i64 (.var p.1) k

private def brStHdr (hp : BitVec 64) (off : Nat) (v : Arg Val i64) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
    .store (t := i64) v (.var p.1) k

private def brSt32_64 (base idx : BitVec 64) (v : Arg Val i32) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun pa => .store (t := i32) v (.var pa.1) k

private def brLd32_64 (base idx : BitVec 64) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun pa => .load i32 (.var pa.1) k

private def brLd8 (base : BitVec 64) (idx : BitVec 32) (k : Val i8 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun pa => .load i8 (.var pa.1) k

private def brSt8Lit (base : BitVec 64) (idx : BitVec 32) (v : Arg Val i32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun pa =>
  .let_ (Op.mk (.trunc 32 8) (v, ())) fun pv => .store (t := i8) (.var pv.1) (.var pa.1) k

private def brSt8Neg1 (base : BitVec 64) (idx : BitVec 32) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun pa =>
  .let_ (Op.mk (.neg i32) (.imm 1, ())) fun pn =>
  .let_ (Op.mk (.trunc 32 8) (.var pn.1, ())) fun pv => .store (t := i8) (.var pv.1) (.var pa.1) k

private def brLd32Shr1 (base : BitVec 64) (x : BitVec 32) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.lshr i32) (.var x, .imm 1, ())) fun p0 =>
  .let_ (Op.mk (.zext 32 64) (.var p0.1, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var base, .var p2.1, ())) fun pa => .load i32 (.var pa.1) k

private def brSt32Shr1 (base : BitVec 64) (x : BitVec 32) (v : Arg Val i32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.lshr i32) (.var x, .imm 1, ())) fun p0 =>
  .let_ (Op.mk (.zext 32 64) (.var p0.1, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var base, .var p2.1, ())) fun pa => .store (t := i32) v (.var pa.1) k

private def brSt32Shr1Trunc (base : BitVec 64) (x : BitVec 32) (v : BitVec 64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.lshr i32) (.var x, .imm 1, ())) fun p0 =>
  .let_ (Op.mk (.zext 32 64) (.var p0.1, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var base, .var p2.1, ())) fun pa =>
  .let_ (Op.mk (.trunc 64 32) (.var v, ())) fun pv => .store (t := i32) (.var pv.1) (.var pa.1) k

private def brCmpJnz {n : Nat} (o : CmpOp) (a b : Arg Val (.bits n))
    (e1 e2 : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.cmp o (.bits n) .bool rfl) (a, b, ())) fun c => .jnz (.var c.1) e1 e2

private def brCmp0I8Jnz (o : CmpOp) (x : BitVec 8) (e1 e2 : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun a =>
  .let_ (Op.mk (.sext 8 32) (.var x, ())) fun b =>
  .let_ (Op.mk (.sext 8 32) (.var a.1, ())) fun c => brCmpJnz o (.var b.1) (.var c.1) e1 e2

section StepComb
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {R : Mem 64 → Prop}
variable {h h' : FullHdr} {vs : ArrVals} {hp : BitVec 64}
variable {n : Nat} {a b : Arg Val (.bits n)} {e1 e2 : Expr Val Cont [i64]}

private theorem br_ld_hdr {val : BitVec 64} {off : Nat} {k : Val i64 → Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152) (hsl : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : BbMem h vs hp R m) (hk : wp Γ Q X (k val) m) : wp Γ Q X (brLdHdr hp off k) m :=
  head_wp_add rfl rfl <| by
    have hl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hl.symm ▸ hoff) (hl.symm ▸ (by decide))
    rw [hsl] at hsp
    have hm1 : (bytes hp h.toBytes ⋆ (ArrSet h bbRoundArrs vs ⋆ R)) m := sep_f1 hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk

private theorem br_st_hdr {v0 : BitVec 64} {off : Nat} {v : Arg Val i64} {k : Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152) (hsl : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (has : ArrSet h' bbRoundArrs vs = ArrSet h bbRoundArrs vs)
    (hm : BbMem h vs hp R m) (hk : ∀ m', BbMem h' vs hp R m' → wp Γ Q X k m') :
    wp Γ Q X (brStHdr hp off v k) m := head_wp_add rfl rfl <| by
  have hl := FullHdr.toBytes_length h
  have hlen : off + 8 ≤ h.toBytes.length := hl.symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := hl.symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hsl] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ (ArrSet h bbRoundArrs vs ⋆ R)) m := sep_f1 hm
  rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  have hm2 : (bytes hp h'.toBytes ⋆ (ArrSet h bbRoundArrs vs ⋆ R)) m' := by
    rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
      (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'
  exact sep_u1 (has.symm ▸ hm2)

private theorem br_ld_ws1 {base idx : BitVec 64} {k : Val i32 → Expr Val Cont [i64]}
    (hb : h.work_stk1 = base) (hlt : idx.toNat < vs.work_stk1.length) (hm : BbMem h vs hp R m)
    (hk : wp Γ Q X (k (vs.work_stk1[idx.toNat]'hlt)) m) : wp Γ Q X (brLd32_64 base idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide)
    (br_addr_u64 base rfl) hlt (hb ▸ bbm_ws1 hm) hk

private theorem br_st_ws1 {base idx : BitVec 64} {v : Arg Val i32} {k : Expr Val Cont [i64]}
    (hb : h.work_stk1 = base) (hlt : idx.toNat < vs.work_stk1.length) (hm : BbMem h vs hp R m)
    (hk : ∀ m', BbMem h { vs with work_stk1 := vs.work_stk1.set idx.toNat v.val } hp R m' →
      wp Γ Q X k m') : wp Γ Q X (brSt32_64 base idx v k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_store_array (t := i32) (by decide)
    (br_addr_u64 base rfl) hlt (hb ▸ bbm_ws1 hm) fun m' hm' => hk m' (bbm_ws1_u (hb.symm ▸ hm'))

private theorem br_st_ws2 {base idx : BitVec 64} {v : Arg Val i32} {k : Expr Val Cont [i64]}
    (hb : h.work_stk2 = base) (hlt : idx.toNat < vs.work_stk2.length) (hm : BbMem h vs hp R m)
    (hk : ∀ m', BbMem h { vs with work_stk2 := vs.work_stk2.set idx.toNat v.val } hp R m' →
      wp Γ Q X k m') : wp Γ Q X (brSt32_64 base idx v k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_store_array (t := i32) (by decide)
    (br_addr_u64 base rfl) hlt (hb ▸ bbm_ws2 hm) fun m' hm' => hk m' (bbm_ws2_u (hb.symm ▸ hm'))

private theorem br_ld_vals {base : BitVec 64} {idx : BitVec 32} {k : Val i8 → Expr Val Cont [i64]}
    (hb : h.values = base) (hlt : idx.toNat < vs.values.length) (hm : BbMem h vs hp R m)
    (hk : wp Γ Q X (k (vs.values[idx.toNat]'hlt)) m) : wp Γ Q X (brLd8 base idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| wp_load_array (t := i8) (by decide)
    (br_addr_u8 base rfl) hlt (hb ▸ bbm_vals hm) hk

private theorem br_st_vals1 {base : BitVec 64} {idx : BitVec 32} {k : Expr Val Cont [i64]}
    (hb : h.values = base) (hlt : idx.toNat < vs.values.length) (hm : BbMem h vs hp R m)
    (hk : ∀ m', BbMem h { vs with values := vs.values.set idx.toNat 1#8 } hp R m' → wp Γ Q X k m') :
    wp Γ Q X (brSt8Lit base idx (.imm 1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i8) (by decide) (br_addr_u8 base rfl) hlt (hb ▸ bbm_vals hm)
      fun m' hm' => hk m' (bbm_vals_u (hb.symm ▸ hm'))

private theorem br_st_vals_neg1 {base : BitVec 64} {idx : BitVec 32} {k : Expr Val Cont [i64]}
    (hb : h.values = base) (hlt : idx.toNat < vs.values.length) (hm : BbMem h vs hp R m)
    (hk : ∀ m', BbMem h { vs with values := vs.values.set idx.toNat 255#8 } hp R m' →
      wp Γ Q X k m') : wp Γ Q X (brSt8Neg1 base idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_neg rfl <|
    head_wp_trunc rfl (by decide) <| wp_store_array (t := i8) (by decide) (br_addr_u8 base rfl)
      hlt (hb ▸ bbm_vals hm) fun m' hm' => hk m' (bbm_vals_u (hb.symm ▸ hm'))

private theorem br_ld_lvl_shr1 {base : BitVec 64} {x : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]} (hb : h.level = base) (hlt : x.toNat / 2 < vs.level.length)
    (hm : BbMem h vs hp R m) (hk : wp Γ Q X (k (vs.level[x.toNat / 2]'hlt)) m) :
    wp Γ Q X (brLd32Shr1 base x k) m :=
  head_wp_lshr_imm (c := 1) rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl
    <| head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide)
      (br_addr_u32 base (br_shr1_toNat x)) hlt (hb ▸ bbm_lvl hm) hk

private theorem br_st_lvl_shr1 {base : BitVec 64} {x : BitVec 32} {v : BitVec 64}
    {k : Expr Val Cont [i64]} (hb : h.level = base) (hlt : x.toNat / 2 < vs.level.length)
    (hm : BbMem h vs hp R m)
    (hk : ∀ m', BbMem h { vs with level := vs.level.set (x.toNat / 2) (v.truncate 32) } hp R m' →
      wp Γ Q X k m') : wp Γ Q X (brSt32Shr1Trunc base x v k) m :=
  head_wp_lshr_imm (c := 1) rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl
    <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <| wp_store_array (t := i32)
      (by decide) (br_addr_u32 base (br_shr1_toNat x)) hlt (hb ▸ bbm_lvl hm)
      fun m' hm' => hk m' (bbm_lvl_u (hb.symm ▸ hm'))

private theorem br_st_rsn_shr1 {base : BitVec 64} {x : BitVec 32} {k : Expr Val Cont [i64]}
    (hb : h.reason = base) (hlt : x.toNat / 2 < vs.reason.length) (hm : BbMem h vs hp R m)
    (hk : ∀ m', BbMem h { vs with reason := vs.reason.set (x.toNat / 2) 4294967295#32 } hp R m' →
      wp Γ Q X k m') : wp Γ Q X (brSt32Shr1 base x (.imm 4294967295) k) m :=
  head_wp_lshr_imm (c := 1) rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl
    <| head_wp_add rfl rfl <| wp_store_array (t := i32) (by decide)
      (br_addr_u32 base (br_shr1_toNat x)) hlt (hb ▸ bbm_rsn hm)
      fun m' hm' => hk m' (bbm_rsn_u (hb.symm ▸ hm'))

private theorem br_st_trl {base idx : BitVec 64} {v : Arg Val i32} {k : Expr Val Cont [i64]}
    (hb : h.trail = base) (hlt : idx.toNat < vs.trail.length) (hm : BbMem h vs hp R m)
    (hk : ∀ m', BbMem h { vs with trail := vs.trail.set idx.toNat v.val } hp R m' →
      wp Γ Q X k m') : wp Γ Q X (brSt32_64 base idx v k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_store_array (t := i32) (by decide)
    (br_addr_u64 base rfl) hlt (hb ▸ bbm_trl hm) fun m' hm' => hk m' (bbm_trl_u (hb.symm ▸ hm'))

private theorem br_jnz_eq (hT : a.val = b.val → wp Γ Q X e1 m)
    (hF : a.val ≠ b.val → wp Γ Q X e2 m) : wp Γ Q X (brCmpJnz .eq a b e1 e2) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem br_jnz_ne (hT : a.val ≠ b.val → wp Γ Q X e1 m)
    (hF : a.val = b.val → wp Γ Q X e2 m) : wp Γ Q X (brCmpJnz .ne a b e1 e2) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem br_jnz_ult (hT : a.val.toNat < b.val.toNat → wp Γ Q X e1 m)
    (hF : ¬ a.val.toNat < b.val.toNat → wp Γ Q X e2 m) : wp Γ Q X (brCmpJnz .ult a b e1 e2) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (of_decide_eq_false hf))

private theorem br_jnz_ugt (hT : b.val.toNat < a.val.toNat → wp Γ Q X e1 m)
    (hF : ¬ b.val.toNat < a.val.toNat → wp Γ Q X e2 m) : wp Γ Q X (brCmpJnz .ugt a b e1 e2) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (of_decide_eq_false hf))

private theorem br_sgt0_jnz {x : BitVec 8}
    (hT : (0#32).slt (x.signExtend 32) = true → wp Γ Q X e1 m)
    (hF : (0#32).slt (x.signExtend 32) = false → wp Γ Q X e2 m) :
    wp Γ Q X (brCmp0I8Jnz .sgt x e1 e2) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_cmp_sgt rfl rfl <| head_wp_jnz rfl hT hF

private theorem br_slt0_jnz {x : BitVec 8}
    (hT : (x.signExtend 32).slt 0#32 = true → wp Γ Q X e1 m)
    (hF : (x.signExtend 32).slt 0#32 = false → wp Γ Q X e2 m) :
    wp Γ Q X (brCmp0I8Jnz .slt x e1 e2) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_cmp_slt rfl rfl <| head_wp_jnz rfl hT hF

private theorem br_seq0_jnz {x : BitVec 8} (hT : x = 0#8 → wp Γ Q X e1 m)
    (hF : x ≠ 0#8 → wp Γ Q X e2 m) : wp Γ Q X (brCmp0I8Jnz .eq x e1 e2) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
      (fun ht => hT (bb_int8_eq_zero_of_sext_eq_zero (beq_iff_eq.mp ht)))
      (fun hf => hF fun hx => by subst hx; exact absurd rfl (beq_eq_false_iff_ne.mp hf))
end StepComb

/-! ## 2. Factored Probe, UIP Propagation & UIP Step Theorems -/

private theorem br_rel_fields {h0 h1 : FullHdr} (hr : BbRoundLoopHdrRel h0 h1) :
    h1.max_vars = h0.max_vars ∧ h1.cur_vars = h0.cur_vars ∧ h1.values = h0.values ∧
    h1.flags = h0.flags ∧ h1.mark = h0.mark ∧ h1.level = h0.level ∧ h1.reason = h0.reason ∧
    h1.trail = h0.trail ∧ h1.work_stk1 = h0.work_stk1 ∧ h1.work_stk2 = h0.work_stk2 := by
  rcases hr with ⟨_, _, _, _, _, _, _, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem kissat_backbone_round_probe_step
    {Γ : Env} (F : BackboneExtraFrame) {RCtx : BbRoundCtx}
    {ABnd : FullHdr → FullHdr → Prop} {UBnd : FullHdr → BitVec 64 → Prop}
    (hF : ∀ {hp h1 h2}, BbHdrFrame h1 h2 → F hp h1 = F hp h2)
    (hProp : Γ.Has "kissat_backbone_propagate" (bbPropRoundSpecWith F RCtx))
    (hAnalyze : Γ.Has "kissat_backbone_analyze" (bbAnalyzeRoundSpecWith F RCtx ABnd))
    (hUnwind : Γ.Has "kissat_backbone_backtrack" (bbUnwindRoundSpecWith F RCtx UBnd))
    (hABnd : ∀ {h0 h_a : FullHdr}, h_a.res_sz = h0.trail_end → ABnd h0 h_a)
    (hUBnd : ∀ {h : FullHdr} {tl : BitVec 64}, tl.toNat ≤ h.max_vars.toNat → UBnd h tl)
    {hp cand_n : BitVec 64} {stop_early : Bool} {Q : Post [i64]} {X : XPost}
    {J_loop : Cont [i64, i64, i64]}
    {F_cur : List (List Nat)} {h0 h_cur : FullHdr} {vs0 vs_cur : ArrVals}
    {R : Mem 64 → Prop} {ucnt keep ci : BitVec 64} {probe : BitVec 32}
    {m1 m_pre : Mem 64} {e_uip : Tup Val [i32] → Expr Val Cont [i64]}
    (hctx : RCtx F_cur h0 vs0) (hpre0 : BbRoundPre F_cur h0 vs0 cand_n.toNat)
    (hinv_copy : BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
      (ucnt, keep, ci, h_cur, vs_cur) m1)
    (hci_lt : ci.toNat < cand_n.toNat) (hpr_nat : probe.toNat < 2 * h0.cur_vars.toNat)
    (hpr_val : vs_cur.values[probe.toNat]?.getD 0#8 = 0#8)
    (hnlvl_le : (h_cur.cur_level + 1#64).toNat ≤ h0.max_vars.toNat)
    (hm_pre :
      let nlvl := h_cur.cur_level + 1#64
      let saved := h_cur.trail_end
      let h_pre := (h_cur.set_cur_level nlvl).set_trail_end (saved + 1#64)
      let vs_p : ArrVals :=
        { vs_cur with
          values := (vs_cur.values.set probe.toNat 1#8).set (probe.toNat ^^^ 1) 255#8
          level := vs_cur.level.set (probe.toNat / 2) (BitVec.truncate 32 nlvl)
          reason := vs_cur.reason.set (probe.toNat / 2) 4294967295#32
          trail := vs_cur.trail.set saved.toNat probe }
      BbMem h_pre vs_p hp (F hp h0 ⋆ R) m_pre)
    (hLoop : ∀ (st' : BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals) (m'' : Mem 64),
      cand_n.toNat - st'.2.2.1.toNat < cand_n.toNat - ci.toNat →
      BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R) st' m'' →
      J_loop (st'.1, st'.2.1, st'.2.2.1, ()) m'')
    (he_uip : ∀ {uip : BitVec 32} {h_a h_u : FullHdr} {mrk_a : List (BitVec 8)}
      {vs_u : ArrVals} {m_u' : Mem 64},
      uip ≠ 4294967295#32 → h_cur.trail_end.toNat < h0.cur_vars.toNat →
      BbRoundLoopHdrRel h0 h_a → BbAnalyzePost F_cur h_a uip mrk_a →
      BbRoundLoopHdrRel h0 h_u → BbRoundHdrOk h_u vs_u →
      h_u.cur_level.toNat ≤ h0.max_vars.toNat →
      BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_u.cur_level.toNat
        vs0.values vs0.level vs0.reason vs0.trail h_u.trail_end.toNat h_u.cur_level.toNat
        vs_u.values vs_u.level vs_u.reason vs_u.trail →
      (∀ v < h0.max_vars.toNat, vs_u.mark[v]?.getD 0#8 = 0#8) →
      vs_u.watch_vec = vs_cur.watch_vec → vs_u.watch_stk = vs_cur.watch_stk →
      vs_u.work_stk1 = vs_cur.work_stk1 → vs_u.work_stk2 = vs_cur.work_stk2 →
      h_u.cur_level = h_cur.cur_level → BbMem h_u vs_u hp (F hp h_u ⋆ R) m_u' →
      wp Γ Q X (e_uip (uip, ())) m_u') :
    wp Γ Q X
      (.call "kissat_backbone_propagate" (as := [i64, i64, .bool]) (bs := [.bool])
        (.var hp, .var h_cur.trail_end, .var stop_early, ()) fun p =>
      .jnz (.var p.1)
        (brSt32_64 h0.work_stk1 keep (.var probe) (.let_ (Op.mk (.add i64) (.var keep, .imm 1, ()))
          fun pk => .jump J_loop (.var ucnt, .var pk.1, .var (ci + 1#64, ()).1, ())))
        (brLdHdr hp 536 fun ld0 => .let_ (Op.mk (.trunc 64 32) (.var ld0, ())) fun p0 =>
          brLdHdr hp 544 fun ld1 => .let_ (Op.mk (.trunc 64 32) (.var ld1, ())) fun p1 =>
          brStHdr hp 1144 (.var h0.trail_end)
            (.call "kissat_backbone_analyze" (as := [i64, i32, i32, i64]) (bs := [i32])
              (.var hp, .var p0.1, .var p1.1, .var h_cur.trail_end, ()) fun pu =>
            .call "kissat_backbone_backtrack" (as := [i64, i64, i64]) (bs := [])
              (.var hp, .var h_cur.trail_end, .var h_cur.cur_level, ()) fun _ =>
            brCmpJnz .eq (.var pu.1) (.imm 4294967295)
              (brSt32_64 h0.work_stk1 keep (.var probe) (.let_ (Op.mk (.add i64)
                (.var keep, .imm 1, ())) fun pk => .jump J_loop (.var ucnt, .var pk.1,
                .var (ci + 1#64, ()).1, ())))
              (e_uip pu)))) m_pre := by
  have hinv_c := hinv_copy
  rcases hinv_c with ⟨hrel, hok_copy, hcl_le, hbt, hmrk, hwv_eq, hws_eq, hkp_le, _,
    huc_le, hkp_lt, hrem_lt, huc_ok, _⟩
  obtain ⟨hmv_eq, hcv_eq, _, _, _, _, _, _, hws1_eq, _⟩ := br_rel_fields hrel
  have hpa := bb_round_probe_assign_ok hpre0 hrel hok_copy hcl_le hbt
    hwv_eq hws_eq hpr_nat hpr_val hnlvl_le
  rcases hpa with ⟨hsav_cv, hsav1, hnl1, _, hrel_pre, hok_pre, hpre_p, hseg, hrsn_sav, hpref⟩
  have hmv_bnd0 : h0.max_vars.toNat < 2 * dimacsBound := hmv_eq ▸ hok_copy.max_vars_lt
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hcv_eq ▸ hmv_eq ▸ hok_copy.cur_vars_le
  have hcand_2mv : cand_n.toNat ≤ 2 * h0.max_vars.toNat :=
    Nat.le_trans hpre0.cand_le (Nat.mul_le_mul_left 2 hcv_le0)
  have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := br_add1_64 hci_lt hcand_2mv hmv_bnd0
  have hkp_lt_c : keep.toNat < cand_n.toNat := Nat.lt_of_le_of_lt hkp_le hci_lt
  have hkp1 : (keep + 1#64).toNat = keep.toNat + 1 := br_add1_64 hkp_lt_c hcand_2mv hmv_bnd0
  let nlvl := h_cur.cur_level + 1#64
  let saved := h_cur.trail_end
  let h_pre := (h_cur.set_cur_level nlvl).set_trail_end (saved + 1#64)
  let vs_p : ArrVals :=
    { vs_cur with
      values := (vs_cur.values.set probe.toNat 1#8).set (probe.toNat ^^^ 1) 255#8
      level := vs_cur.level.set (probe.toNat / 2) (BitVec.truncate 32 nlvl)
      reason := vs_cur.reason.set (probe.toNat / 2) 4294967295#32
      trail := vs_cur.trail.set saved.toNat probe }
  have hm_pre' : (Eq (h_pre.At hp) ⋆ ArrSet h_pre bbRoundArrs vs_p ⋆ F hp h_pre ⋆ R) m_pre := by
    rw [← hF hrel_pre.to_hdrFrame]; exact sep_u1 hm_pre
  refine head_wp_call rfl (hProp _ _ _ _ ⟨F_cur, h0, h_pre, vs0, vs_p, h0.trail_end.toNat,
    nlvl.toNat, vs0.values, vs0.level, vs0.reason, vs0.trail, R, hpre_p, hok_pre.arrs_ok,
    ⟨hctx, hpre0.hdr_ok, hpre0.cur_level_zero, hpre0.mrk_zero, hrel_pre,
      (by have h : h_pre.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel_pre.to_cfgEq
          rw [h]; exact hmrk), hwv_eq, hws_eq⟩,
    rfl, rfl, rfl, rfl, rfl, hm_pre', ?_⟩)
  intro ok h_p vs_p' m_p' hpost_p hm_p'
  have hrel_p : BbRoundLoopHdrRel h0 h_p := hrel_pre.of_prop hpost_p.hdr_eq
  obtain ⟨hp_mv, hp_cv, _, _, _, _, _, _, hp_ws1, _⟩ := br_rel_fields hrel_p
  rcases hpost_p.hdr_eq with ⟨_, _, _, _, _, hhp_eq⟩
  have hm_p_bb : BbMem h_p vs_p' hp (F hp h_p ⋆ R) m_p' := sep_f1 hm_p'
  cases ok
  · refine head_wp_jnz rfl (fun h => absurd h (by decide)) fun _ => ?_
    have hcl_pre : h_pre.cur_level = nlvl := rfl
    have hte_pre : h_pre.trail_end = saved + 1#64 := rfl
    have ha_pa := bb_round_pre_analyze hrel_pre hok_pre rfl hmrk
      (by rw [hte_pre, hsav1]; exact hseg) hrsn_sav hbt.saved0_le
      (by rw [hte_pre, hsav1]; exact Nat.le_succ _)
      (by rw [hcl_pre, hnl1]; exact Nat.succ_pos _) hpost_p
    rcases ha_pa with ⟨hrel_a, ha_pre⟩
    let h_a := h_p.set_res_sz h0.trail_end
    have hfr_pa : BbHdrFrame h_p h_a := by
      dsimp only [h_a]; cases h_p; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hmv_pa : h_p.max_vars = h_a.max_vars := by dsimp only [h_a]; cases h_p; rfl
    have hwc_pa : h_p.wcap = h_a.wcap := by dsimp only [h_a]; cases h_p; rfl
    have hmv_pp : h_p.max_vars = h_pre.max_vars := by rw [hhp_eq]; cases h_pre; rfl
    have hlen_a : ArrLensOk h_a bbRoundArrs vs_p' := fun t ht => by
      rcases hpost_p.arrs_eq with ⟨_, _, _, _, hvp⟩
      have hop := hpost_p.hdr_ok.arrs_ok; have hopre := hok_pre.arrs_ok
      simp only [bbRoundArrs, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change vs_p'.values.length = 2 * h_a.max_vars.toNat
        rw [← hmv_pa]; exact hop .values (by decide)
      · change vs_p'.flags.length = h_a.max_vars.toNat
        rw [hvp, ← hmv_pa, hmv_pp]; exact hopre .flags (by decide)
      · change vs_p'.mark.length = h_a.max_vars.toNat
        rw [hvp, ← hmv_pa, hmv_pp]; exact hopre .mark (by decide)
      · change vs_p'.level.length = h_a.max_vars.toNat
        rw [← hmv_pa]; exact hop .level (by decide)
      · change vs_p'.reason.length = h_a.max_vars.toNat
        rw [← hmv_pa]; exact hop .reason (by decide)
      · change vs_p'.trail.length = h_a.max_vars.toNat
        rw [← hmv_pa]; exact hop .trail (by decide)
      · change vs_p'.watch_vec.length = 4 * h_a.max_vars.toNat
        rw [← hmv_pa]; exact hop .watch_vec (by decide)
      · change vs_p'.watch_stk.length = h_a.wcap.toNat
        rw [← hwc_pa]; exact hop .watch_stk (by decide)
      · change vs_p'.work_stk1.length = 2 * h_a.max_vars.toNat
        rw [hvp, ← hmv_pa, hmv_pp]; exact hopre .work_stk1 (by decide)
      · change vs_p'.work_stk2.length = 2 * h_a.max_vars.toNat
        rw [hvp, ← hmv_pa, hmv_pp]; exact hopre .work_stk2 (by decide)
    refine br_ld_hdr (by decide) h_p.slice_confl_lit0 hm_p_bb <| head_wp_trunc rfl (by decide) <|
      br_ld_hdr (by decide) h_p.slice_confl_lit1 hm_p_bb <| head_wp_trunc rfl (by decide) <|
      br_st_hdr (h' := h_a) (by decide) h_p.slice_res_sz (h_p.set_res_sz_toBytes h0.trail_end)
        rfl hm_p_bb fun m_res hm_res => ?_
    have ha_mv : h_a.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel_a.to_cfgEq
    have hbt_a : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat nlvl.toNat
        vs0.values vs0.level vs0.reason vs0.trail h_a.trail_end.toNat h_a.cur_level.toNat
        vs_p'.values vs_p'.level vs_p'.reason vs_p'.trail := by
      have ha_cl : h_a.cur_level = h_pre.cur_level := by
        dsimp only [h_a]; rw [hhp_eq]; cases h_pre; rfl
      rw [ha_cl, show h_a.trail_end = h_p.trail_end from rfl, ← hrel_pre.cur_vars]
      exact hpost_p.trail_inv
    have hmrk_p' : ∀ v < h_a.max_vars.toNat, vs_p'.mark[v]?.getD 0#8 = 0#8 := by
      rcases hpost_p.arrs_eq with ⟨_, _, _, _, hvp⟩; rw [ha_mv, hvp]; exact hmrk
    have hwv_p' : vs_p'.watch_vec = vs0.watch_vec := by
      rcases hpost_p.arrs_eq with ⟨_, _, _, _, hvp⟩; rw [hvp]; exact hwv_eq
    have hws_p' : vs_p'.watch_stk = vs0.watch_stk := by
      rcases hpost_p.arrs_eq with ⟨_, _, _, _, hvp⟩; rw [hvp]; exact hws_eq
    have hm_a_in : (Eq (h_a.At hp) ⋆ ArrSet h_a bbRoundArrs vs_p' ⋆ F hp h_a ⋆ R) m_res := by
      rw [← hF hfr_pa]; exact sep_u1 hm_res
    refine head_wp_call rfl (hAnalyze _ _ _ _ ⟨F_cur, h0, h_a, vs0, vs_p', nlvl.toNat, R, ha_pre,
      hlen_a, ⟨hctx, hpre0.hdr_ok, hpre0.cur_level_zero, hpre0.mrk_zero, hrel_a, hmrk_p', hwv_p',
        hws_p'⟩, hABnd rfl, hbt_a, hm_a_in, ?_⟩)
    intro uip mrk_a m_a' hpost_a hm_a'
    let vs_a := { vs_p' with mark := mrk_a }
    have hlen_ua : ArrLensOk h_a bbRoundArrs vs_a := fun t ht => by
      by_cases hm_eq : t = .mark
      · subst hm_eq; exact hpost_a.mrk_len
      · simp only [bbRoundArrs, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hlen_a .values (by decide)
        · exact hlen_a .flags (by decide)
        · exact absurd rfl hm_eq
        · exact hlen_a .level (by decide)
        · exact hlen_a .reason (by decide)
        · exact hlen_a .trail (by decide)
        · exact hlen_a .watch_vec (by decide)
        · exact hlen_a .watch_stk (by decide)
        · exact hlen_a .work_stk1 (by decide)
        · exact hlen_a .work_stk2 (by decide)
    refine head_wp_call rfl (hUnwind _ _ _ _ ⟨F_cur, h0, h_a, vs0, vs_a, nlvl.toNat, R, ?_,
      hlen_ua, ⟨hctx, hpre0.hdr_ok, hpre0.cur_level_zero, hpre0.mrk_zero, hrel_a, hpost_a.mrk_zero,
        hwv_p', hws_p'⟩, hbt_a, hbt.saved0_le,
      (by dsimp only [nlvl, Arg.val]; rw [hnl1]; exact Nat.le_succ _),
      hUBnd (by rw [ha_mv]; dsimp only [Arg.val]; have h1 := hnlvl_le; rw [hnl1] at h1
                exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1)),
      fun i hi => by
        dsimp only [Arg.val] at hi
        have hlt_pre : i < h_pre.trail_end.toNat := hte_pre.symm ▸ hsav1.symm ▸ Nat.lt_succ_of_lt hi
        have hti : vs_a.trail[i]? = vs_cur.trail[i]? :=
          (hpost_p.trl_prefix i hlt_pre).trans (hpref i hi).1
        have hli : vs_a.level[(vs_a.trail[i]?.getD 0#32).toNat / 2]? =
            vs_cur.level[(vs_cur.trail[i]?.getD 0#32).toNat / 2]? := by
          rw [hti]; have h1 := (hpost_p.lvl_rsn_prefix i hlt_pre).1
          rw [(hpref i hi).1] at h1; exact h1.trans (hpref i hi).2
        rw [hli]; exact hbt.lvl_le_max i hi, hm_a', ?_⟩)
    · have hpok := hpost_p.hdr_ok
      have htrl_len' : vs_p'.trail.length = h_p.max_vars.toNat := hpok.arrs_ok .trail (by decide)
      have hvals_len' : vs_p'.values.length = 2 * h_p.max_vars.toNat :=
        hpok.arrs_ok .values (by decide)
      have hte_mono' := hpost_p.te_mono
      rw [hte_pre, hsav1] at hte_mono'
      refine ⟨Nat.le_trans (Nat.le_succ _) hte_mono', htrl_len'.symm ▸ hpok.trail_end_le,
        htrl_len'.symm ▸ br_lt_2p62 (Nat.le_mul_of_pos_left _ (by decide)) hpok.max_vars_lt,
        hvals_len'.symm ▸ br_lt_2p62 (Nat.le_refl _) hpok.max_vars_lt, fun i _ hi => ?_⟩
      have hlt : (vs_a.trail[i]?.getD 0#32).toNat < 2 * h_p.cur_vars.toNat := by
        have hcv_p : h_cur.cur_vars = h_p.cur_vars := by rw [hhp_eq]; rfl
        rw [← hcv_p]; exact hpost_p.trail_inv.trl_lits_lt i hi
      exact ⟨hvals_len'.symm ▸ br_lit_lt_2mv hlt hpok.cur_vars_le,
        hvals_len'.symm ▸ br_lit_lt_2mv (br_xor1_lt hlt) hpok.cur_vars_le⟩
    intro vals_u m_u' _ huv hm_u'
    let h_u := (h_a.set_trail_end saved).set_cur_level h_cur.cur_level
    let vs_u : ArrVals := { vs_a with values := vals_u }
    have hm_u_bb : BbMem h_u vs_u hp (F hp h_u ⋆ R) m_u' := sep_f1 hm_u'
    have huw_res := bb_round_after_analyze_unwind hpre0 hrel_a hrel hok_copy hcl_le hok_pre hbt
      hpref (hte_pre.symm ▸ hsav1.symm ▸ Nat.le_succ _) hnl1 hcv_eq rfl rfl rfl rfl rfl
      hpost_p hpost_a rfl huv
    rcases huw_res with ⟨hrel_u, hok_u, hcl_u, hbt_u, hmrk_u, hwv_u, hws_u, _, hws1_u, hws2_u⟩
    obtain ⟨humv, _, _, _, _, _, _, _, huws1, _⟩ := br_rel_fields hrel_u
    refine br_jnz_eq (fun huip => ?_) (fun huip => he_uip huip hsav_cv hrel_a hpost_a hrel_u hok_u
      hcl_u hbt_u hmrk_u hwv_u hws_u hws1_u hws2_u rfl hm_u_bb)
    subst huip
    have hkp_w : keep.toNat < vs_u.work_stk1.length := by
      have hwl : vs_u.work_stk1.length = 2 * h_u.max_vars.toNat :=
        hok_u.arrs_ok .work_stk1 (by decide)
      rw [hwl, humv]; exact Nat.lt_of_lt_of_le hkp_lt_c hcand_2mv
    refine br_st_ws1 huws1 hkp_w hm_u_bb fun m_ff hm_ff_u => head_wp_add rfl rfl <|
      head_wp_jump rfl rfl ?_
    let ws1_ff := vs_u.work_stk1.set keep.toNat probe
    have hm_ff : (Eq (h_u.At hp) ⋆ ArrSet h_u bbRoundArrs
        { vs_u with work_stk1 := ws1_ff } ⋆ (F hp h0 ⋆ R)) m_ff := by
      rw [hF hrel_u.to_hdrFrame]; exact hm_ff_u
    exact hLoop (ucnt, keep + 1#64, ci + 1#64, h_u, { vs_u with work_stk1 := ws1_ff }) m_ff
      (hci1 ▸ br_sub_succ hci_lt)
      (bb_round_uip_ff_inv hpre0 hrel_u hok_u hcl_u hbt_u hmrk_u (hwv_u.trans hwv_eq)
        (hws_u.trans hws_eq) hkp_le hci_lt huc_le (fun i hi => hws1_u.symm ▸ hkp_lt i hi)
        (fun i hi1 hi2 => hws1_u.symm ▸ hrem_lt i hi1 hi2)
        (fun i hi => hws2_u.symm ▸ huc_ok i hi) hpr_nat hm_ff)
  · refine head_wp_jnz rfl (fun _ => ?_) (fun h => absurd h (by decide))
    have hm_p0 : BbMem h_p vs_p' hp (F hp h0 ⋆ R) m_p' := by
      rw [hF hrel_p.to_hdrFrame]; exact hm_p_bb
    have hinv_p' := bb_round_prop_true_inv (hp := hp) (R := F hp h0 ⋆ R) hpre0 hinv_copy hci_lt
      hrel_pre hok_pre hnl1 hnlvl_le rfl rfl rfl rfl rfl rfl hpost_p hm_p0
    rcases hinv_p' with ⟨_, hok_p, hcl_p, hbt_p, hmrk_p, hwv_p, hws_p, _, _, huc_le_p,
      hkp_lt_p, _, huc_ok_p, _⟩
    have hws1_len_p : vs_p'.work_stk1.length = 2 * h_p.max_vars.toNat :=
      hok_p.arrs_ok .work_stk1 (by decide)
    have hkp_w : keep.toNat < vs_p'.work_stk1.length :=
      hws1_len_p.symm ▸ hp_mv.symm ▸ Nat.lt_of_lt_of_le hkp_lt_c hcand_2mv
    refine br_st_ws1 hp_ws1 hkp_w hm_p0 fun m_pk hm_pk => head_wp_add rfl rfl <|
      head_wp_jump rfl rfl ?_
    obtain ⟨hk1, hk2⟩ := bb_round_ws1_keep hkp_w hkp_le hpr_nat hkp_lt_p fun i hi1 hi2 => by
      rcases hpost_p.arrs_eq with ⟨_, _, _, _, hvp⟩; rw [hvp]; exact hrem_lt i hi1 hi2
    exact hLoop (ucnt, keep + 1#64, ci + 1#64, h_p,
        { vs_p' with work_stk1 := vs_p'.work_stk1.set keep.toNat probe }) m_pk
      (hci1 ▸ br_sub_succ hci_lt)
      ⟨hrel_p, bb_round_arr_set_ws1 _ (List.length_set.trans hws1_len_p) hok_p, hcl_p, hbt_p,
        hmrk_p, hwv_p, hws_p, hkp1.symm ▸ hci1.symm ▸ Nat.succ_le_succ hkp_le,
        hci1.symm ▸ Nat.succ_le_of_lt hci_lt, huc_le_p, hkp1.symm ▸ hk1, hci1.symm ▸ hk2,
        huc_ok_p, hm_pk⟩

private theorem kissat_backbone_round_uip_prop_step {Γ : Env} (F : BackboneExtraFrame)
    {RCtx : BbRoundCtx} (hF : ∀ {hp h1 h2}, BbHdrFrame h1 h2 → F hp h1 = F hp h2)
    (hProp : Γ.Has "kissat_backbone_propagate" (bbPropRoundSpecWith F RCtx))
    {hp cand_n : BitVec 64} {stop_early : Bool} {Q : Post [i64]} {X : XPost}
    {J : Cont [i64, i64, i64, Ty.bool]} {J_in : Cont [Ty.bool]}
    {F_cur : List (List Nat)} {h0 h_u : FullHdr} {vs0 vs_u : ArrVals}
    {R : Mem 64 → Prop} {ucnt' keep ci : BitVec 64} {uip : BitVec 32} {ws2' : List (BitVec 32)}
    {m_p' : Mem 64} (hctx : RCtx F_cur h0 vs0) (hpre0 : BbRoundPre F_cur h0 vs0 cand_n.toNat)
    (hrel_u : BbRoundLoopHdrRel h0 h_u) (hcl_u : h_u.cur_level.toNat ≤ h0.max_vars.toNat)
    (hmrk_u : ∀ v < h0.max_vars.toNat, vs_u.mark[v]?.getD 0#8 = 0#8)
    (hwv_eq : vs_u.watch_vec = vs0.watch_vec) (hws_eq : vs_u.watch_stk = vs0.watch_stk)
    (hkp_le : keep.toNat ≤ ci.toNat) (hci_lt : ci.toNat < cand_n.toNat)
    (huc'_le : ucnt'.toNat ≤ 2 * h0.cur_vars.toNat)
    (hkp_lt : ∀ i, i < keep.toNat → (vs_u.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hrem_lt : ∀ i, ci.toNat ≤ i → i < cand_n.toNat →
      (vs_u.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (huc'_ok : ∀ i, i < ucnt'.toNat →
      (ws2'[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause [(ws2'[i]?.getD 0#32).toNat]))
    (hrel_p2 : BbRoundLoopHdrRel h0 (h_u.set_trail_end (h_u.trail_end + 1#64)))
    (hok_p2 : BbRoundHdrOk (h_u.set_trail_end (h_u.trail_end + 1#64))
      { vs_u with
        work_stk2 := ws2'
        values := (vs_u.values.set (uip ^^^ 1#32).toNat 1#8).set ((uip ^^^ 1#32).toNat ^^^ 1) 255#8
        level := vs_u.level.set ((uip ^^^ 1#32).toNat / 2) (BitVec.truncate 32 h_u.cur_level)
        reason := vs_u.reason.set ((uip ^^^ 1#32).toNat / 2) 4294967295#32
        trail := vs_u.trail.set h_u.trail_end.toNat (uip ^^^ 1#32) })
    (hprop_pre : BbPropPre F_cur (h_u.set_trail_end (h_u.trail_end + 1#64))
      { vs_u with
        work_stk2 := ws2'
        values := (vs_u.values.set (uip ^^^ 1#32).toNat 1#8).set ((uip ^^^ 1#32).toNat ^^^ 1) 255#8
        level := vs_u.level.set ((uip ^^^ 1#32).toNat / 2) (BitVec.truncate 32 h_u.cur_level)
        reason := vs_u.reason.set ((uip ^^^ 1#32).toNat / 2) 4294967295#32
        trail := vs_u.trail.set h_u.trail_end.toNat (uip ^^^ 1#32) }
      h_u.trail_end.toNat h0.trail_end.toNat h_u.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail)
    (hm_p' : BbMem (h_u.set_trail_end (h_u.trail_end + 1#64))
      { vs_u with
        work_stk2 := ws2'
        values := (vs_u.values.set (uip ^^^ 1#32).toNat 1#8).set ((uip ^^^ 1#32).toNat ^^^ 1) 255#8
        level := vs_u.level.set ((uip ^^^ 1#32).toNat / 2) (BitVec.truncate 32 h_u.cur_level)
        reason := vs_u.reason.set ((uip ^^^ 1#32).toNat / 2) 4294967295#32
        trail := vs_u.trail.set h_u.trail_end.toNat (uip ^^^ 1#32) } hp (F hp h_u ⋆ R) m_p')
    (hJ : ∀ (st : BitVec 64 × BitVec 64 × BitVec 64 × Bool × FullHdr × ArrVals) (m' : Mem 64),
      BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
        (st.1, st.2.1, st.2.2.1, st.2.2.2.2) m' → J (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()) m')
    (hJ_in : ∀ (st : Bool × FullHdr × ArrVals) (m' : Mem 64),
      BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
        (ucnt', keep, ci + 1#64, st.2.1, st.2.2) m' → J_in (st.1, ()) m') :
    wp Γ Q X (.call "kissat_backbone_propagate" (as := [i64, i64, .bool]) (bs := [.bool])
      (.var hp, .var h_u.trail_end, .var stop_early, ()) fun p =>
      .jnz (.var p.1) (.jump J_in (.imm false, ()))
        (.jump J (.var ucnt', .var keep, .var (ci + 1#64, ()).1, .imm true, ()))) m_p' := by
  let not_uip := uip ^^^ 1#32
  let vs_u2 : ArrVals := { vs_u with work_stk2 := ws2' }
  let h_pre2 := h_u.set_trail_end (h_u.trail_end + 1#64)
  let vs_p2 : ArrVals :=
    { vs_u2 with
      values := (vs_u.values.set not_uip.toNat 1#8).set (not_uip.toNat ^^^ 1) 255#8
      level := vs_u.level.set (not_uip.toNat / 2) (BitVec.truncate 32 h_u.cur_level)
      reason := vs_u.reason.set (not_uip.toNat / 2) 4294967295#32
      trail := vs_u.trail.set h_u.trail_end.toNat not_uip }
  have hfr_up2 : BbHdrFrame h_u h_pre2 := by
    dsimp only [h_pre2]; cases h_u; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hm_prop : (Eq (h_pre2.At hp) ⋆ ArrSet h_pre2 bbRoundArrs vs_p2 ⋆ F hp h_pre2 ⋆ R) m_p' := by
    rw [← hF hfr_up2]; exact sep_u1 hm_p'
  refine head_wp_call rfl (hProp _ _ _ _ ⟨F_cur, h0, h_pre2, vs0, vs_p2, h0.trail_end.toNat,
    h_u.cur_level.toNat, vs0.values, vs0.level, vs0.reason, vs0.trail, R, hprop_pre, hok_p2.arrs_ok,
    ⟨hctx, hpre0.hdr_ok, hpre0.cur_level_zero, hpre0.mrk_zero, hrel_p2,
      (by have h : h_pre2.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel_p2.to_cfgEq
          rw [h]; exact hmrk_u), hwv_eq, hws_eq⟩,
    rfl, rfl, rfl, rfl, rfl, hm_prop, ?_⟩)
  intro ok h_p2 vs_p2' m_p2' hpost_p2 hm_p2'
  have hrel_p2_end : BbRoundLoopHdrRel h0 h_p2 := hrel_p2.of_prop hpost_p2.hdr_eq
  have hpost_t : BbPropPost F_cur h_pre2 h_p2 vs_p2 vs_p2' h_u.trail_end.toNat h0.trail_end.toNat
      h_u.cur_level.toNat vs0.values vs0.level vs0.reason vs0.trail true :=
    ⟨hpost_p2.hdr_eq, hpost_p2.arrs_eq, hpost_p2.hdr_ok, hpost_p2.trail_inv, hpost_p2.te_mono,
      hpost_p2.trl_prefix, hpost_p2.lvl_rsn_prefix, hpost_p2.probe_seg_pres, fun h => by cases h⟩
  have hm_p2'' : (Eq (h_p2.At hp) ⋆ ArrSet h_p2 bbRoundArrs vs_p2' ⋆ (F hp h0 ⋆ R)) m_p2' := by
    rw [hF hrel_p2_end.to_hdrFrame]; exact sep_f1 hm_p2'
  have hinv_p2 := bb_round_uip_prop_true_inv (hp := hp) (vs_u := vs_u2) (R := F hp h0 ⋆ R)
    hpre0 hrel_p2 hok_p2 hcl_u rfl hmrk_u hwv_eq hws_eq hkp_le hci_lt huc'_le hkp_lt hrem_lt huc'_ok
    rfl rfl rfl rfl rfl rfl hpost_t hm_p2''
  cases ok
  · exact head_wp_jnz rfl (fun h => absurd h (by decide)) fun _ =>
      head_wp_jump rfl rfl (hJ (ucnt', keep, ci + 1#64, true, h_p2, vs_p2') m_p2' hinv_p2)
  · exact head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl
      (hJ_in (false, h_p2, vs_p2') m_p2' hinv_p2)) fun h => absurd h (by decide)

private theorem kissat_backbone_round_uip_step
    {Γ : Env} (F : BackboneExtraFrame) {RCtx : BbRoundCtx}
    (hF : ∀ {hp h1 h2}, BbHdrFrame h1 h2 → F hp h1 = F hp h2)
    (hProp : Γ.Has "kissat_backbone_propagate" (bbPropRoundSpecWith F RCtx))
    {hp cand_n : BitVec 64} {stop_early : Bool} {Q : Post [i64]} {X : XPost}
    {J : Cont [i64, i64, i64, Ty.bool]} {J_loop : Cont [i64, i64, i64]}
    {F_cur : List (List Nat)} {h0 h_cur h_a h_u : FullHdr} {vs0 vs_cur vs_u : ArrVals}
    {mrk_a : List (BitVec 8)} {R : Mem 64 → Prop} {ucnt keep ci : BitVec 64} {uip : BitVec 32}
    {m1 m_u' : Mem 64} (hctx : RCtx F_cur h0 vs0) (hpre0 : BbRoundPre F_cur h0 vs0 cand_n.toNat)
    (hinv_copy : BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
      (ucnt, keep, ci, h_cur, vs_cur) m1)
    (hci_lt : ci.toNat < cand_n.toNat) (huip : uip ≠ 4294967295#32)
    (hrel_a : BbRoundLoopHdrRel h0 h_a) (hpost_a : BbAnalyzePost F_cur h_a uip mrk_a)
    (hrel_u : BbRoundLoopHdrRel h0 h_u) (hok_u : BbRoundHdrOk h_u vs_u)
    (hcl_u : h_u.cur_level.toNat ≤ h0.max_vars.toNat)
    (hbt_u : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_u.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail h_u.trail_end.toNat h_u.cur_level.toNat
      vs_u.values vs_u.level vs_u.reason vs_u.trail)
    (hmrk_u : ∀ v < h0.max_vars.toNat, vs_u.mark[v]?.getD 0#8 = 0#8)
    (hwv_u : vs_u.watch_vec = vs_cur.watch_vec) (hws_u : vs_u.watch_stk = vs_cur.watch_stk)
    (hws1_u : vs_u.work_stk1 = vs_cur.work_stk1) (hws2_u : vs_u.work_stk2 = vs_cur.work_stk2)
    (hcl_eq : h_u.cur_level = h_cur.cur_level) (hm_u'' : BbMem h_u vs_u hp (F hp h_u ⋆ R) m_u')
    (hJ : ∀ (st : BitVec 64 × BitVec 64 × BitVec 64 × Bool × FullHdr × ArrVals) (m' : Mem 64),
      BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
        (st.1, st.2.1, st.2.2.1, st.2.2.2.2) m' → J (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()) m')
    (hLoop : ∀ (st' : BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals) (m'' : Mem 64),
      cand_n.toNat - st'.2.2.1.toNat < cand_n.toNat - ci.toNat →
      BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R) st' m'' →
      J_loop (st'.1, st'.2.1, st'.2.2.1, ()) m'') :
    wp Γ Q X (.let_ (Op.mk (.xor i32) (.var uip, .imm 1, ())) fun p =>
      .group (fun _ => Blocks.cons (fun (p1 : Tup Val [i64]) => brLd8 h0.values p.1 fun ld =>
        brCmp0I8Jnz .slt ld (.jump J (.var p1.1, .var keep, .var (ci + 1#64, ()).1, .imm true, ()))
          (.group (fun _ => Blocks.cons (fun (_ : Tup Val [.bool]) =>
            .jump J_loop (.var p1.1, .var keep, .var (ci + 1#64, ()).1, ())) Blocks.nil) fun Js =>
            brCmp0I8Jnz .eq ld (brLdHdr hp 144 fun ld_te => brLdHdr hp 768 fun ld_mv =>
              brCmpJnz .ult (.var ld_te) (.var ld_mv)
                (brLdHdr hp 144 fun ld_u => brSt8Lit h0.values p.1 (.imm 1) <|
                  brSt8Neg1 h0.values uip <| brSt32Shr1Trunc h0.level p.1 h_cur.cur_level <|
                  brSt32Shr1 h0.reason p.1 (.imm 4294967295) <| brSt32_64 h0.trail ld_u (.var p.1)
                  <| .let_ (Op.mk (.add i64) (.var ld_u, .imm 1, ())) fun pte =>
                  brStHdr hp 144 (.var pte.1) <| .call "kissat_backbone_propagate"
                    (as := [i64, i64, .bool]) (bs := [.bool])
                    (.var hp, .var ld_u, .var stop_early, ()) fun pok => .jnz (.var pok.1)
                      (.jump Js.1 (.imm false, ()))
                      (.jump J (.var p1.1, .var keep, .var (ci + 1#64, ()).1, .imm true, ())))
                (.jump Js.1 (.imm false, ())))
              (.jump Js.1 (.imm false, ())))) Blocks.nil) fun Js =>
        brCmpJnz .ult (.var ucnt) (.var (h0.cur_vars <<< (1 : Nat)))
          (brSt32_64 h0.work_stk2 ucnt (.var p.1) (.let_ (Op.mk (.add i64) (.var ucnt, .imm 1, ()))
            fun pu => .jump Js.1 (.var pu.1, ())))
          (.jump Js.1 (.var ucnt, ()))) m_u' := by
  have hinv_c := hinv_copy
  rcases hinv_c with ⟨hrel, hok_copy, _, _, _, hwv_eq, hws_eq, hkp_le, _, huc_le, hkp_lt,
    hrem_lt, huc_ok, _⟩
  obtain ⟨hmv_eq, hcv_eq, _, _, _, _, _, _, _, _⟩ := br_rel_fields hrel
  have h0_mv_lt : h0.max_vars.toNat < 2 * dimacsBound := hmv_eq ▸ hok_copy.max_vars_lt
  have h0_cv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hcv_eq ▸ hmv_eq ▸ hok_copy.cur_vars_le
  have hcand_2mv : cand_n.toNat ≤ 2 * h0.max_vars.toNat :=
    Nat.le_trans hpre0.cand_le (Nat.mul_le_mul_left 2 h0_cv_le)
  have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := br_add1_64 hci_lt hcand_2mv h0_mv_lt
  obtain ⟨humv, _, hu_vals, _, _, hu_lvl, hu_rsn, hu_trl, _, huws2⟩ := br_rel_fields hrel_u
  refine head_wp_xor rfl rfl ?_
  let not_uip := uip ^^^ 1#32
  have ⟨huip_lt, huip_ent⟩ := hpost_a.uip_sound huip
  have huip_lt0 : uip.toNat < 2 * h0.cur_vars.toNat := hrel_a.cur_vars ▸ huip_lt
  have hnu_lt : not_uip.toNat < 2 * h0.cur_vars.toNat :=
    br_xor1_toNat uip ▸ br_xor1_lt huip_lt0
  have hnu_ent : (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause [not_uip.toNat]) := by
    simpa only [not_uip, BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl]
      using huip_ent
  let InvU (st : BitVec 64 × List (BitVec 32)) (m_j : Mem 64) : Prop :=
    st.1.toNat ≤ 2 * h0.cur_vars.toNat ∧ BbRoundHdrOk h_u { vs_u with work_stk2 := st.2 } ∧
    (∀ i, i < st.1.toNat → (st.2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause [(st.2[i]?.getD 0#32).toNat])) ∧
    BbMem h_u { vs_u with work_stk2 := st.2 } hp (F hp h_u ⋆ R) m_j
  refine wp_join_state (fun st : BitVec 64 × List (BitVec 32) => (st.1, PUnit.unit)) InvU ?_ ?_
  · rintro _ ⟨ucnt', ws2'⟩ m_j ⟨huc'_le, hok_u2, huc'_ok, hm_j⟩
    dsimp only; rw [Blocks.get_here]; dsimp only
    let vs_u2 : ArrVals := { vs_u with work_stk2 := ws2' }
    have huip_len : not_uip.toNat < vs_u2.values.length := by
      have hwl : vs_u2.values.length = 2 * h_u.max_vars.toNat := hok_u2.arrs_ok .values (by decide)
      rw [hwl, humv]; exact br_lit_lt_2mv hnu_lt h0_cv_le
    have hinv_u2 : BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
        (ucnt', keep, ci + 1#64, h_u, vs_u2) m_j :=
      ⟨hrel_u, hok_u2, hcl_u, hbt_u, hmrk_u, hwv_u.trans hwv_eq, hws_u.trans hws_eq,
        hci1.symm ▸ Nat.le_succ_of_le hkp_le, hci1.symm ▸ Nat.succ_le_of_lt hci_lt, huc'_le,
        (fun i hi => hws1_u.symm ▸ hkp_lt i hi),
        (fun i hi1 hi2 => hws1_u.symm ▸ hrem_lt i
          (Nat.le_of_succ_le (hci1 ▸ hi1 : ci.toNat + 1 ≤ i)) hi2), huc'_ok,
        by rw [hF hrel_u.to_hdrFrame]; exact hm_j⟩
    refine br_ld_vals hu_vals huip_len hm_j <| br_slt0_jnz
      (fun _ => head_wp_jump rfl rfl (hJ (ucnt', keep, ci + 1#64, true, h_u, vs_u2) m_j hinv_u2))
      fun _ => wp_join_state (fun st : Bool × FullHdr × ArrVals => (st.1, ()))
        (fun st m_in => BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
          (ucnt', keep, ci + 1#64, st.2.1, st.2.2) m_in)
        (fun _ ⟨_, h_in, vs_in⟩ m_in hinv_in => by
          rw [Blocks.get_here]
          exact head_wp_jump rfl rfl (hLoop (ucnt', keep, ci + 1#64, h_in, vs_in) m_in
            (hci1 ▸ br_sub_succ hci_lt) hinv_in))
        fun J_in hJ_in => br_seq0_jnz (fun hzero => ?_)
          fun _ => head_wp_jump rfl rfl (hJ_in (false, h_u, vs_u2) m_j hinv_u2)
    refine br_ld_hdr (by decide) h_u.slice_trail_end hm_j <|
      br_ld_hdr (by decide) h_u.slice_max_vars hm_j <| br_jnz_ult (fun _ => ?_)
        fun _ => head_wp_jump rfl rfl (hJ_in (false, h_u, vs_u2) m_j hinv_u2)
    have hnu_val : vs_u.values[not_uip.toNat]?.getD 0#8 = 0#8 := by
      rw [List.getElem?_eq_getElem huip_len, Option.getD_some]; exact hzero
    obtain ⟨_, _, _, hte_trl, hrel_p2, hok_p2, hprop_pre⟩ := bb_round_uip_assign_ok hpre0 hrel_u
      hok_u2 hcl_u hbt_u (hwv_u.trans hwv_eq) (hws_u.trans hws_eq) hnu_lt hnu_val hnu_ent
    have huip_vlen : uip.toNat < (vs_u2.values.set not_uip.toNat 1#8).length := by
      have hwl : vs_u2.values.length = 2 * h_u.max_vars.toNat := hok_u2.arrs_ok .values (by decide)
      rw [List.length_set, hwl, humv]; exact br_lit_lt_2mv huip_lt0 h0_cv_le
    have hlv_len : not_uip.toNat / 2 < vs_u2.level.length := by
      have hwl : vs_u2.level.length = h_u.max_vars.toNat := hok_u2.arrs_ok .level (by decide)
      rw [hwl, humv]; exact br_lit_div2_lt hnu_lt h0_cv_le
    have hrs_len : not_uip.toNat / 2 < vs_u2.reason.length := by
      have hwl : vs_u2.reason.length = h_u.max_vars.toNat := hok_u2.arrs_ok .reason (by decide)
      rw [hwl, humv]; exact br_lit_div2_lt hnu_lt h0_cv_le
    have hnxor1 : not_uip.toNat ^^^ 1 = uip.toNat := by
      show (uip ^^^ 1#32).toNat ^^^ (1#32).toNat = uip.toNat
      rw [← BitVec.toNat_xor]; simp [BitVec.xor_assoc]
    refine br_ld_hdr (by decide) h_u.slice_trail_end hm_j <| br_st_vals1 hu_vals huip_len hm_j
      fun _ hm1 => br_st_vals_neg1 hu_vals (by exact huip_vlen) hm1 fun _ hm2 =>
        br_st_lvl_shr1 hu_lvl (by exact hlv_len) hm2 fun _ hm3 =>
        br_st_rsn_shr1 hu_rsn (by exact hrs_len) hm3 fun _ hm4 =>
        br_st_trl hu_trl (by exact hte_trl) hm4 fun _ hm5 => head_wp_add rfl rfl <|
        br_st_hdr (h' := h_u.set_trail_end (h_u.trail_end + 1#64)) (by decide)
          h_u.slice_trail_end (h_u.set_trail_end_toBytes _) rfl hm5 fun m_p' hm_p' => ?_
    rw [← hnxor1, ← hcl_eq] at hm_p'
    exact kissat_backbone_round_uip_prop_step F hF hProp hctx hpre0 hrel_u hcl_u hmrk_u
      (hwv_u.trans hwv_eq) (hws_u.trans hws_eq) hkp_le hci_lt huc'_le
      (fun i hi => hws1_u.symm ▸ hkp_lt i hi) (fun i hi1 hi2 => hws1_u.symm ▸ hrem_lt i hi1 hi2)
      huc'_ok hrel_p2 hok_p2 hprop_pre hm_p' hJ hJ_in
  · intro J_u hJ_u
    have h2cv_bv : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat :=
      br_shl1_64 (Nat.lt_of_le_of_lt h0_cv_le h0_mv_lt)
    refine br_jnz_ult (fun huc_bv => ?_) fun _ => head_wp_jump rfl rfl (hJ_u (ucnt, vs_u.work_stk2)
      m_u' ⟨huc_le, hok_u, fun i hi => hws2_u.symm ▸ huc_ok i hi, hm_u''⟩)
    have huc : ucnt.toNat < 2 * h0.cur_vars.toNat := h2cv_bv ▸ huc_bv
    have huc_len : ucnt.toNat < vs_u.work_stk2.length := by
      have hwl : vs_u.work_stk2.length = 2 * h_u.max_vars.toNat :=
        hok_u.arrs_ok .work_stk2 (by decide)
      rw [hwl, humv]; exact br_lit_lt_2mv huc h0_cv_le
    refine br_st_ws2 huws2 huc_len hm_u'' fun m_j' hm_j => head_wp_add rfl rfl <|
      head_wp_jump rfl rfl ?_
    let ws2' := vs_u.work_stk2.set ucnt.toNat not_uip
    have hok_u2 : BbRoundHdrOk h_u { vs_u with work_stk2 := ws2' } := by
      refine ⟨hok_u.1, hok_u.2, hok_u.3, hok_u.4, hok_u.5, fun t ht => ?_⟩
      cases t <;> try exact hok_u.arrs_ok _ ht
      exact List.length_set.trans (hok_u.arrs_ok .work_stk2 ht)
    have huc1 : (ucnt + 1#64).toNat = ucnt.toNat + 1 :=
      br_add1_64 huc (Nat.mul_le_mul_left 2 h0_cv_le) h0_mv_lt
    have huc_ok' : ∀ i, i < (ucnt + 1#64).toNat →
        (ws2'[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
        (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause [(ws2'[i]?.getD 0#32).toNat]) := by
      intro i hi; rw [huc1] at hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · rw [List.getElem?_set_ne (Nat.ne_of_gt hlt), hws2_u]; exact huc_ok i hlt
      · rw [List.getElem?_set_self huc_len]; exact ⟨hnu_lt, hnu_ent⟩
    exact hJ_u (ucnt + 1#64, ws2') m_j' ⟨huc1.symm ▸ Nat.succ_le_of_lt huc, hok_u2, huc_ok', hm_j⟩

private theorem bb_round_max_lvl_break_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F_cur : List (List Nat)} {h0 h_cur : FullHdr} {vs0 vs_cur : ArrVals}
    {hp cand_n ucnt keep ci : BitVec 64} {probe : BitVec 32} {R : Mem 64 → Prop} {m1 : Mem 64}
    {J : Cont [i64, i64, i64, Ty.bool]} (hpre0 : BbRoundPre F_cur h0 vs0 cand_n.toNat)
    (hinv : BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat R (ucnt, keep, ci, h_cur, vs_cur) m1)
    (hci_lt : ci.toNat < cand_n.toNat) (hpr_nat : probe.toNat < 2 * h0.cur_vars.toNat)
    (hJ : ∀ (st : BitVec 64 × BitVec 64 × BitVec 64 × Bool × FullHdr × ArrVals) (m' : Mem 64),
      BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat R (st.1, st.2.1, st.2.2.1, st.2.2.2.2) m' →
      J (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()) m') :
    wp Γ Q X (brSt32_64 h0.work_stk1 keep (.var probe) (.let_ (Op.mk (.add i64)
      (.var keep, .imm 1, ())) fun pk => .jump J (.var ucnt, .var pk.1, .var (ci + 1#64, ()).1,
        .imm false, ()))) m1 := by
  rcases hinv with ⟨hrel, hok, hcl_le, hbt, hmrk, hwv_eq, hws_eq, hkp_le, hci_le, huc_le,
    hkp_lt, hrem_lt, huc_ok, hm1⟩
  have hmax := bb_round_loop_max_lvl_break hpre0 ⟨hrel, hok, hcl_le, hbt, hmrk, hwv_eq, hws_eq,
    hkp_le, hci_le, huc_le, hkp_lt, hrem_lt, huc_ok, hm1⟩ hci_lt hpr_nat
  obtain ⟨_, _, _, _, _, _, _, _, hws1_eq, _⟩ := br_rel_fields hrel
  exact br_st_ws1 hws1_eq hmax.1 hm1 fun m_n hm_n => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
    hJ (ucnt, keep + 1#64, ci + 1#64, false, h_cur,
      { vs_cur with work_stk1 := vs_cur.work_stk1.set keep.toNat probe }) m_n
      ⟨hrel, hmax.2.1, hcl_le, hbt, hmrk, hwv_eq, hws_eq, hmax.2.2.1, hmax.2.2.2.1, huc_le,
        hmax.2.2.2.2.1, hmax.2.2.2.2.2, huc_ok, hm_n⟩

/-! ## 3. Main WP Soundness Theorems -/

/-- Frame-parameterized FrameCalc WP soundness proof for `kissat_backbone_round`. -/
public theorem kissat_backbone_round_wp_framed (Γ : Env) (F : BackboneExtraFrame)
    {RCtx : BbRoundCtx} {ABnd : FullHdr → FullHdr → Prop}
    {UBnd : FullHdr → BitVec 64 → Prop}
    (hF : ∀ {hp h1 h2}, BbHdrFrame h1 h2 → F hp h1 = F hp h2)
    (hProp : Γ.Has "kissat_backbone_propagate" (bbPropRoundSpecWith F RCtx))
    (hAnalyze : Γ.Has "kissat_backbone_analyze" (bbAnalyzeRoundSpecWith F RCtx ABnd))
    (hUnwind : Γ.Has "kissat_backbone_backtrack" (bbUnwindRoundSpecWith F RCtx UBnd))
    (hABnd : ∀ {h0 h_a : FullHdr}, h_a.res_sz = h0.trail_end → ABnd h0 h_a)
    (hUBnd : ∀ {h : FullHdr} {tl : BitVec 64}, tl.toNat ≤ h.max_vars.toNat → UBnd h tl) :
    ∀ a m Q X, backboneRoundSpecWith F RCtx a m Q X →
      Func.wp Γ kissat_backbone_round_body a m Q X := by
  rintro ⟨hp, cand_n, stop_early, ⟨⟩⟩ m Q X ⟨F_cur, h0, vs0, R, hpre0, hctx, hm, hQ⟩
  have hm0 : BbMem h0 vs0 hp (F hp h0 ⋆ R) m := sep_f1 hm
  have hinit := bb_round_loop_init (hp := hp) (R := F hp h0 ⋆ R) hpre0 hm0
  let TailSt := BitVec 64 × BitVec 64 × BitVec 64 × Bool × FullHdr × ArrVals
  let projT : TailSt → Tup Val [i64, i64, i64, Ty.bool] :=
    fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ())
  let InvT : TailSt → Mem 64 → Prop := fun st m1 =>
    BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
      (st.1, st.2.1, st.2.2.1, st.2.2.2.2) m1
  let LoopSt := BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals
  let projL : LoopSt → Tup Val [i64, i64, i64] := fun st => (st.1, st.2.1, st.2.2.1, ())
  dsimp only [Func.wp, kissat_backbone_round_body, Prod.fst, Prod.snd]
  refine br_ld_hdr (by decide) h0.slice_trail_end hm0 <|
    br_ld_hdr (by decide) h0.slice_cur_vars hm0 <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 1) rfl (by decide) <| br_ld_hdr (by decide) h0.slice_values hm0 <|
    br_ld_hdr (by decide) h0.slice_level hm0 <| br_ld_hdr (by decide) h0.slice_reason hm0 <|
    br_ld_hdr (by decide) h0.slice_trail hm0 <| br_ld_hdr (by decide) h0.slice_flags hm0 <|
    br_ld_hdr (by decide) h0.slice_work_stk1 hm0 <| br_ld_hdr (by decide) h0.slice_work_stk2 hm0 <|
    wp_join_state projT InvT ?_ ?_
  · rintro _ ⟨ucnt, keep, ci, incons, h_cur, vs_cur⟩ m1 hinvT
    dsimp only [InvT, projT] at hinvT ⊢; rw [Blocks.get_here]; dsimp only
    rcases hinvT with ⟨hrel, hok, _, hbt, hmrk, hwv_eq, hws_eq, hkp_le, hci_le, huc_le,
      hkp_lt, hrem_lt, huc_ok, hm1⟩
    obtain ⟨_, _, hvals_eq, hfl_eq, _, _, _, _, hws1_eq, _⟩ := br_rel_fields hrel
    rw [← hvals_eq, ← hfl_eq, ← hws1_eq]
    rw [hF hrel.to_hdrFrame] at hm1
    exact bb_round_tail_wp (F := F) (R := R) hF hUnwind hUBnd hctx hpre0 hrel hok hbt hmrk
      hwv_eq hws_eq hkp_le hci_le huc_le hkp_lt hrem_lt huc_ok (sep_u1 hm1) hQ
  · intro J hJ
    refine wp_while_state projL (fun st => cand_n.toNat - st.2.2.1.toNat)
      (BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R))
      (fun _ hLoop => head_wp_jump rfl rfl (hLoop (0#64, 0#64, 0#64, h0, vs0) m hinit)) ?_
    rintro J_loop ⟨ucnt, keep, ci, h_cur, vs_cur⟩ m1 hinv hLoop
    dsimp only [projL]; rw [Blocks.get_here]; dsimp only
    have hinv_copy := hinv
    rcases hinv with ⟨hrel, hok, hcl_le, hbt, hmrk, hwv_eq, hws_eq, hkp_le, _, huc_le,
      hkp_lt, hrem_lt, huc_ok, hm1⟩
    have hExit : wp Γ Q X (.jump J (.var ucnt, .var keep, .var ci, .imm false, ())) m1 :=
      head_wp_jump rfl rfl (hJ (ucnt, keep, ci, false, h_cur, vs_cur) m1 hinv_copy)
    refine br_jnz_ult (fun hci_lt => br_ld_hdr (by decide) h_cur.slice_trail_end hm1 <|
      br_ld_hdr (by decide) h_cur.slice_max_vars hm1 <| br_jnz_ult (fun hte_lt => ?_)
        fun _ => hExit) fun _ => hExit
    obtain ⟨hmv_eq, hcv_eq, hvals_eq, hfl_eq, _, hlvl_eq, hrsn_eq, htrl_eq, hws1_eq, _⟩ :=
      br_rel_fields hrel
    have hmv_bnd : h_cur.max_vars.toNat < 2 * dimacsBound := hok.max_vars_lt
    have hcand_2mv : cand_n.toNat ≤ 2 * h_cur.max_vars.toNat :=
      Nat.le_trans (hcv_eq.symm ▸ hpre0.cand_le) (Nat.mul_le_mul_left 2 hok.cur_vars_le)
    have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := br_add1_64 hci_lt hcand_2mv hmv_bnd
    have hcands_len : vs_cur.work_stk1.length = 2 * h_cur.max_vars.toNat :=
      hok.arrs_ok .work_stk1 (by decide)
    have hfl_len : vs_cur.flags.length = h_cur.max_vars.toNat := hok.arrs_ok .flags (by decide)
    have htrl_len : vs_cur.trail.length = h_cur.max_vars.toNat := hok.arrs_ok .trail (by decide)
    have hci_wlen : ci.toNat < vs_cur.work_stk1.length :=
      hcands_len.symm ▸ Nat.lt_of_lt_of_le hci_lt hcand_2mv
    let probe := vs_cur.work_stk1[ci.toNat]'hci_wlen
    have hpr_nat : probe.toNat < 2 * h0.cur_vars.toNat := by
      have h1 := hrem_lt ci.toNat (Nat.le_refl _) hci_lt
      rwa [List.getElem?_eq_getElem hci_wlen, Option.getD_some] at h1
    have hbnds := bb_round_lit_bnds hok (hcv_eq.symm ▸ hpr_nat)
    refine br_ld_ws1 hws1_eq hci_wlen hm1 <| head_wp_add rfl rfl <|
      br_ld_vals hvals_eq hbnds.2.2.2.1 hm1 <| br_sgt0_jnz (fun _ => ?_) fun hnot_pos => ?_
    · refine head_wp_lshr_imm (c := 1) rfl (by decide) <| head_wp_zext rfl (by decide) <|
        head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
        head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide)
          (br_addr_u32 h0.flags (br_shr1_toNat probe)) hbnds.2.2.2.2.2.2.2 (hfl_eq ▸ bbm_fl hm1) <|
        wp_join_state1 (fun x : BitVec 32 => x) (fun _ m' => m' = m1) ?_
          fun _ hJp => head_wp_and rfl rfl <| br_jnz_ne
            (fun _ => head_wp_jump rfl rfl (hJp 256#32 m1 rfl))
            fun _ => head_wp_jump rfl rfl (hJp 128#32 m1 rfl)
      intro _ x m' hmeq; subst hmeq; dsimp only; rw [Blocks.get_here]; dsimp only
      refine head_wp_not_bits rfl <| head_wp_and rfl rfl <| wp_store_array (t := i32) (by decide)
        (br_addr_u32 h0.flags (br_shr1_toNat probe)) hbnds.2.2.2.2.2.2.2 (hfl_eq ▸ bbm_fl hm1)
        fun m_n hm_n => head_wp_jump rfl rfl <| hLoop (ucnt, keep, ci + 1#64, h_cur,
          { vs_cur with flags := vs_cur.flags.set (probe.toNat / 2) _ }) m_n
          (hci1 ▸ br_sub_succ hci_lt) (bb_round_loop_pv_pos hpre0 hinv_copy hci_lt
            (List.length_set.trans hfl_len) (bbm_fl_u (hfl_eq.symm ▸ hm_n)))
    · refine br_slt0_jnz (fun _ => ?_) fun hnot_neg => ?_
      · let InvN (st : BitVec 64 × List (BitVec 32)) (m' : Mem 64) : Prop :=
          BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
            (ucnt, st.1, ci + 1#64, h_cur, { vs_cur with work_stk1 := st.2 }) m'
        refine wp_join_state1 (fun st : BitVec 64 × List (BitVec 32) => st.1) InvN
          (fun _ ⟨keep', ws1'⟩ m' hinvN => by
            dsimp only [InvN] at hinvN ⊢; rw [Blocks.get_here]; dsimp only
            exact head_wp_jump rfl rfl (hLoop (ucnt, keep', ci + 1#64, h_cur,
              { vs_cur with work_stk1 := ws1' }) m' (hci1 ▸ br_sub_succ hci_lt) hinvN))
          fun _ hJn => br_ld_lvl_shr1 hlvl_eq hbnds.2.2.2.2.2.1 hm1 <| br_jnz_ugt (fun _ => ?_)
            fun _ => head_wp_jump rfl rfl (hJn (keep, vs_cur.work_stk1) m1
              (bb_round_loop_pv_neg_skip hpre0 hinv_copy hci_lt))
        have hkp_w : keep.toNat < vs_cur.work_stk1.length :=
          hcands_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hkp_le hci_lt) hcand_2mv
        exact br_st_ws1 hws1_eq hkp_w hm1 fun m_n hm_n => head_wp_add rfl rfl <|
          head_wp_jump rfl rfl (hJn (keep + 1#64, vs_cur.work_stk1.set keep.toNat probe) m_n
            (bb_round_loop_pv_neg_keep hpre0 hinv_copy hci_lt hpr_nat hm_n))
      · refine br_ld_hdr (by decide) h_cur.slice_ant_sz hm1 <| br_jnz_eq
          (fun _ => bb_round_max_lvl_break_step hpre0 hinv_copy hci_lt hpr_nat hJ) fun _ =>
          br_ld_hdr (by decide) h_cur.slice_trail_end hm1 <|
          br_ld_hdr (by decide) h_cur.slice_cur_level hm1 <| head_wp_add rfl rfl <|
          br_ld_hdr (by decide) h_cur.slice_max_vars hm1 <| br_jnz_ugt
            (fun _ => bb_round_max_lvl_break_step hpre0 hinv_copy hci_lt hpr_nat hJ)
            fun hnot_gt => ?_
        have hnlvl_le : (h_cur.cur_level + 1#64).toNat ≤ h0.max_vars.toNat :=
          hmv_eq ▸ Nat.le_of_not_lt hnot_gt
        have hpr_val : vs_cur.values[probe.toNat]?.getD 0#8 = 0#8 := by
          rw [List.getElem?_eq_getElem hbnds.2.2.2.1, Option.getD_some]
          exact bb_int8_eq_zero_of_not_pos_neg hnot_pos hnot_neg
        let nlvl := h_cur.cur_level + 1#64
        let saved := h_cur.trail_end
        let h_cl := h_cur.set_cur_level nlvl
        let h_pre := h_cl.set_trail_end (saved + 1#64)
        have hpr_vlen2 : (probe ^^^ 1#32).toNat < (vs_cur.values.set probe.toNat 1#8).length :=
          List.length_set.symm ▸ br_xor1_toNat probe ▸ hbnds.2.2.2.2.1
        refine br_st_hdr (h' := h_cl) (by decide) h_cur.slice_cur_level
          (h_cur.set_cur_level_toBytes nlvl) rfl hm1 fun _ hm2 =>
          br_st_vals1 (h := h_cl) (by exact hvals_eq) hbnds.2.2.2.1 hm2 fun _ hm3 =>
          head_wp_xor rfl rfl <|
          br_st_vals_neg1 (h := h_cl) (by exact hvals_eq) (by exact hpr_vlen2) hm3 fun _ hm4 =>
          br_st_lvl_shr1 (h := h_cl) (by exact hlvl_eq) (by exact hbnds.2.2.2.2.2.1) hm4
            fun _ hm5 =>
          br_st_rsn_shr1 (h := h_cl) (by exact hrsn_eq) (by exact hbnds.2.2.2.2.2.2.1) hm5
            fun _ hm6 => br_st_trl (h := h_cl) (by exact htrl_eq) (by exact htrl_len.symm ▸ hte_lt)
              hm6 fun _ hm7 => head_wp_add rfl rfl <|
          br_st_hdr (h' := h_pre) (by decide) h_cl.slice_trail_end
            (h_cl.set_trail_end_toBytes (saved + 1#64)) rfl hm7 fun m_pre hm_pre => ?_
        dsimp only [Arg.val] at hm_pre
        rw [BitVec.toNat_xor, show (1 : BitVec 32).toNat = 1 from rfl] at hm_pre
        exact kissat_backbone_round_probe_step F hF hProp hAnalyze hUnwind hABnd hUBnd hctx hpre0
          hinv_copy hci_lt hpr_nat hpr_val hnlvl_le hm_pre hLoop
          fun huip _ hrel_a hpost_a hrel_u hok_u hcl_u hbt_u hmrk_u hwv_u hws_u hws1_u hws2_u
            hcl_eq hm_u'' => kissat_backbone_round_uip_step F hF hProp hctx hpre0 hinv_copy hci_lt
              huip hrel_a hpost_a hrel_u hok_u hcl_u hbt_u hmrk_u hwv_u hws_u hws1_u hws2_u
              hcl_eq hm_u'' hJ hLoop

/-- Canonical small-footprint WP soundness proof for `kissat_backbone_round`. -/
public theorem kissat_backbone_round_wp (Γ : Env)
    (hProp : Γ.Has "kissat_backbone_propagate" backbonePropagateSpec)
    (hAnalyze : Γ.Has "kissat_backbone_analyze" backboneAnalyzeSpec)
    (hUnwind : Γ.Has "kissat_backbone_backtrack" backboneBacktrackSpec) :
    ∀ a m Q X, backboneRoundSpec a m Q X →
      Func.wp Γ kissat_backbone_round_body a m Q X := by
  rintro ⟨hp, cand_n, stop_early, ⟨⟩⟩ m Q X ⟨F_cur, h, ext0, vs, R, hm6, hpre, hm, hQ⟩
  refine kissat_backbone_round_wp_framed Γ (bbExtFrame ext0) (fun _ => rfl)
    (hProp.of_le (bbPropRoundSpecWith_le_ext ext0))
    (hAnalyze.of_le (bbAnalyzeRoundSpecWith_le (bbExtFrame ext0)))
    (hUnwind.of_le (bbUnwindRoundSpecWith_le (bbExtFrame ext0) (fun _ => rfl)))
    (fun _ => trivial) (fun _ => trivial) (hp, cand_n, stop_early, ()) m Q X
    ⟨F_cur, h, vs, R, hpre, trivial, ?_, fun kp' h' vs' m' hpost hm' => ?_⟩
  · have h1 : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
        (ArrSet h bbRoundArrs vs ⋆ R)) m := by
      simp only [sep_assoc] at hm ⊢; exact hm
    have h2 := sep_bbExtInv_intro hm6 (m6ExtW2aRel_refl ext0) h1
    dsimp only [bbExtFrame]; simp only [sep_assoc] at h2 ⊢
    rw [← sep_assoc (bbExtInv hp ext0), sep_comm (bbExtInv hp ext0), sep_assoc] at h2; exact h2
  · have hm1 : ((Eq (h'.At hp) ⋆ ArrSet h' bbRoundArrs vs') ⋆ bbExtInv hp ext0 ⋆ R) m' := by
      dsimp only [bbExtFrame] at hm'; simp only [sep_assoc] at hm' ⊢; exact hm'
    obtain ⟨ext', hm6', hrel', hm''⟩ := sep_bbExtInv_elim hm1
    exact hQ kp' h' ext' vs' m' hm6' hrel' hpost (by
      simp only [sep_assoc] at hm'' ⊢
      rw [← sep_assoc (ArrSet h' bbRoundArrs vs'), sep_comm (ArrSet h' bbRoundArrs vs'),
        sep_assoc] at hm''; exact hm'')

end LeanQbe.T.Examples.Kissat.Proofs.Backbone
