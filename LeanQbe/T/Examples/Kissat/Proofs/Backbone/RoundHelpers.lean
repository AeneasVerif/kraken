/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.FramedDeps
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas

/-!
# Shared Invariants & Factored Tail Helper for `kissat_backbone_round`
(`Proofs.Backbone.RoundHelpers`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Backbone

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Lib

/-! ## 0. Pure `Nat`, `BitVec`, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem rh_lit_lt_2mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) : l < 2 * mv :=
  Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)
private theorem rh_lit_div2_lt {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) : l / 2 < mv :=
  Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hl) hcv
private theorem rh_lt_succ_cases {i k : Nat} (h : i < k + 1) : i < k ∨ i = k :=
  Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)
private theorem rh_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem rh_add1_64 {x : BitVec 64} {b mv : Nat} (hx : x.toNat < b) (hb : b ≤ 2 * mv)
    (hmv : mv < 2 * dimacsBound) : (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hx hb))
    (Nat.lt_trans (Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left hmv (by decide)))
      (by decide : 2 * (2 * dimacsBound) + 1 < 2 ^ 64)))
private theorem rh_add1_64_le {x : BitVec 64} {mv : Nat} (hx : x.toNat ≤ mv)
    (hmv : mv < 2 * dimacsBound) : (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt hx hmv))
    (by decide : 2 * dimacsBound + 1 < 2 ^ 64))
private theorem rh_trunc32 {x : BitVec 64} {mv : Nat} (hx : x.toNat ≤ 2 * mv)
    (hmv : mv < 2 * dimacsBound) : (x.truncate 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans
    (Nat.lt_of_le_of_lt hx (Nat.mul_lt_mul_of_pos_left hmv (by decide)))
    (by decide : 2 * (2 * dimacsBound) < 2 ^ 32))]
private theorem rh_lt_2pow63 {x mv : Nat} (hx : x ≤ 2 * mv) (hmv : mv < 2 * dimacsBound) :
    x < 2 ^ 63 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt hx (Nat.mul_lt_mul_of_pos_left hmv (by decide)))
    (by decide : 2 * (2 * dimacsBound) < 2 ^ 63)
private theorem rh_ofNat64_sw32 (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, Common.bv32_setWidth64_toNat,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem rh_addr_u32 (base : BitVec 64) {idx : BitVec 32} {n : Nat} (hn : idx.toNat = n) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn; congr 1; rw [← Common.bv64_mul4_eq, Common.bv32_setWidth64_toNat]; rfl
private theorem rh_addr_u64 (base : BitVec 64) {idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn; exact congrArg (base + ·) (Common.bv64_mul4_eq idx).symm
private theorem rh_addr_u8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) := by
  congr 1; rw [show i8.bytes = 1 from rfl, Nat.one_mul, rh_ofNat64_sw32]
private theorem rh_getElem_getD {α : Type} {xs : List α} {i : Nat} {d : α} (hi : i < xs.length) :
    xs[i]'hi = xs[i]?.getD d := by rw [List.getElem?_eq_getElem hi, Option.getD_some]

section Sep
variable {A B C D : Mem 64 → Prop} {m : Mem 64}
private theorem sep_f1 (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rw [sep_assoc] at h; exact h
private theorem sep_u1 (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := by rw [← sep_assoc] at h; exact h
private theorem sep_f2 (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by
  rw [sep_comm A B, sep_assoc] at h; exact h
private theorem sep_u2 (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by
  rw [← sep_assoc, sep_comm B A] at h; exact h
private theorem sep_fr (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ B ⋆ (C ⋆ D)) m := sep_f1 h
private theorem sep_ur (h : (A ⋆ B ⋆ (C ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m := sep_u1 h
end Sep

/-! ## 1. Pure Array, Header & Trail Invariant Helpers -/

public theorem arrSet_bbRound (h : FullHdr) (vs : ArrVals) :
    ArrSet h bbRoundArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i8) h.mark vs.mark ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.reason vs.reason ⋆ array (t := i32) h.trail vs.trail ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.work_stk2 vs.work_stk2) := by
  simp only [bbRoundArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

private def RhRestFl (h : FullHdr) (vs : ArrVals) (ws1 : List (BitVec 32)) (hp : BitVec 64)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values) ⋆
    (array (t := i8) h.mark vs.mark ⋆ (array (t := i32) h.level vs.level ⋆
      (array (t := i32) h.reason vs.reason ⋆ (array (t := i32) h.trail vs.trail ⋆
        (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
          (array (t := i32) h.work_stk1 ws1 ⋆ (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R))))))))

private theorem rh_mem_vals {h : FullHdr} {vs : ArrVals} {fl ws1 : List (BitVec 32)}
    {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h bbRoundArrs { vs with flags := fl, work_stk1 := ws1 } ⋆ R) m) :
    (array (t := i8) h.values vs.values ⋆ (Eq (h.At hp) ⋆ (array (t := i32) h.flags fl ⋆
      (array (t := i8) h.mark vs.mark ⋆ (array (t := i32) h.level vs.level ⋆
        (array (t := i32) h.reason vs.reason ⋆ (array (t := i32) h.trail vs.trail ⋆
          (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
            (array (t := i32) h.work_stk1 ws1 ⋆
              (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R))))))))))) m := by
  rw [arrSet_bbRound] at hm; simp only [sep_assoc] at hm
  rw [← sep_assoc, sep_comm (Eq (h.At hp)), sep_assoc] at hm; exact hm

private theorem rh_mem_fl {h : FullHdr} {vs : ArrVals} {fl ws1 : List (BitVec 32)}
    {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h bbRoundArrs { vs with flags := fl, work_stk1 := ws1 } ⋆ R) m) :
    (array (t := i32) h.flags fl ⋆ RhRestFl h vs ws1 hp R) m := by
  rw [arrSet_bbRound] at hm; simp only [sep_assoc] at hm
  rw [← sep_assoc (Eq (h.At hp)), ← sep_assoc (Eq (h.At hp) ⋆ _),
    sep_comm (Eq (h.At hp) ⋆ _), sep_assoc] at hm
  exact hm

private theorem rh_mem_fl_inv {h : FullHdr} {vs : ArrVals} {fl ws1 : List (BitVec 32)}
    {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.flags fl ⋆ RhRestFl h vs ws1 hp R) m) :
    (Eq (h.At hp) ⋆ ArrSet h bbRoundArrs { vs with flags := fl, work_stk1 := ws1 } ⋆ R) m := by
  rw [arrSet_bbRound]; simp only [sep_assoc]
  rw [← sep_assoc (Eq (h.At hp)), ← sep_assoc (Eq (h.At hp) ⋆ _),
    sep_comm (Eq (h.At hp) ⋆ _), sep_assoc]
  exact hm

private def RhRestW1 (h : FullHdr) (vs : ArrVals) (fl : List (BitVec 32)) (hp : BitVec 64)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags fl ⋆
    array (t := i8) h.mark vs.mark ⋆ array (t := i32) h.level vs.level ⋆
    array (t := i32) h.reason vs.reason ⋆ array (t := i32) h.trail vs.trail ⋆
    array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk) ⋆
    (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ (Eq (h.At hp) ⋆ R))

private theorem rh_mem_ws1 {h : FullHdr} {vs : ArrVals} {fl ws1 : List (BitVec 32)}
    {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h bbRoundArrs { vs with flags := fl, work_stk1 := ws1 } ⋆ R) m) :
    (array (t := i32) h.work_stk1 ws1 ⋆ RhRestW1 h vs fl hp R) m := by
  rw [arrSet_bbRound] at hm; exact sep_f2 (sep_f1 (sep_f2 hm))

private theorem rh_mem_ws1_inv {h : FullHdr} {vs : ArrVals} {fl ws1 : List (BitVec 32)}
    {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.work_stk1 ws1 ⋆ RhRestW1 h vs fl hp R) m) :
    (Eq (h.At hp) ⋆ ArrSet h bbRoundArrs { vs with flags := fl, work_stk1 := ws1 } ⋆ R) m := by
  rw [arrSet_bbRound]; exact sep_u2 (sep_u1 (sep_u2 hm))

section StepComb
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {R : Mem 64 → Prop}
variable {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}

private theorem rh_op1_zext {m1 n1 : Nat} {x : Arg Val (.bits m1)} {vx : BitVec m1}
    {k : Tup Val [.bits n1] → Expr Val Cont [i64]} (hx : x.val = vx) (hle : m1 ≤ n1)
    (hk : wp Γ Q X (k (vx.setWidth n1, ())) m) : wp Γ Q X (.let_ (op1 (.zext m1 n1) x) k) m := by
  rw [op1_eq_mk]; exact head_wp_zext hx hle hk
private theorem rh_op1_sext {m1 n1 : Nat} {x : Arg Val (.bits m1)} {vx : BitVec m1}
    {k : Tup Val [.bits n1] → Expr Val Cont [i64]} (hx : x.val = vx) (hle : m1 ≤ n1)
    (hk : wp Γ Q X (k (vx.signExtend n1, ())) m) :
    wp Γ Q X (.let_ (op1 (.sext m1 n1) x) k) m := by
  rw [op1_eq_mk]; exact head_wp_sext hx hle hk
private theorem rh_op1_trunc {m1 n1 : Nat} {x : Arg Val (.bits m1)} {vx : BitVec m1}
    {k : Tup Val [.bits n1] → Expr Val Cont [i64]} (hx : x.val = vx) (hle : n1 ≤ m1)
    (hk : wp Γ Q X (k (vx.setWidth n1, ())) m) :
    wp Γ Q X (.let_ (op1 (.trunc m1 n1) x) k) m := by
  rw [op1_eq_mk]; exact head_wp_trunc hx hle hk
private theorem rh_op1_not {x : Arg Val (.bits n)} {vx : BitVec n}
    {k : Tup Val [.bits n] → Expr Val Cont [i64]} (hx : x.val = vx)
    (hk : wp Γ Q X (k (~~~vx, ())) m) : wp Γ Q X (.let_ (op1 (.not (.bits n)) x) k) m := by
  rw [op1_eq_mk]; exact head_wp_not_bits hx hk
private theorem rh_jnz_ult (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : ¬ a.val.toNat < b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (op2 (.cmp .ult (.bits n) .bool rfl) a b) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (of_decide_eq_false hf))
private theorem rh_jnz_ne (hT : a.val ≠ b.val → wp Γ Q X e₁ m)
    (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (op2 (.cmp .ne (.bits n) .bool rfl) a b) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem rh_sgt0_jnz {x : BitVec 8}
    (hT : (0#32).slt (x.signExtend 32) = true → wp Γ Q X e₁ m)
    (hF : (0#32).slt (x.signExtend 32) = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (op1 (.trunc 32 8) (.imm 0)) fun a =>
      .let_ (op1 (.sext 8 32) (.var x)) fun b =>
      .let_ (op1 (.sext 8 32) (.var a.1)) fun c =>
      .let_ (op2 (.cmp .sgt i32 .bool (by decide)) (.var b.1) (.var c.1)) fun d =>
      .jnz (.var d.1) e₁ e₂) m :=
  rh_op1_trunc rfl (by decide) <| rh_op1_sext rfl (by decide) <| rh_op1_sext rfl (by decide) <|
    head_wp_cmp_sgt rfl rfl <| head_wp_jnz rfl hT hF

private theorem rh_st_hdr {h h' : FullHdr} {hp v0 : BitVec 64} {off : Nat} {v : Arg Val i64}
    {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (op2 (.add i64) (.var hp) (.imm (BitVec.ofNat 64 off))) fun p =>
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

end StepComb

/-- Header modification envelope maintained inside the `kissat_backbone_round` loop. -/
@[expose] public def BbRoundLoopHdrRel (h0 h_cur : FullHdr) : Prop :=
  ∃ te' cl' asz' c0' c1' rsz' st',
    h_cur = ((((((h0.set_trail_end te').set_cur_level cl').set_ant_sz asz').set_confl_lit0
      c0').set_confl_lit1 c1').set_res_sz rsz').set_search_ticks st'

public theorem BbRoundLoopHdrRel.refl (h0 : FullHdr) : BbRoundLoopHdrRel h0 h0 :=
  ⟨h0.trail_end, h0.cur_level, h0.ant_sz, h0.confl_lit0, h0.confl_lit1, h0.res_sz,
    h0.search_ticks, rfl⟩

public theorem BbRoundLoopHdrRel.to_cfgEq {h0 h_cur : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur) : h0.CfgEq h_cur := by
  rcases hr with ⟨_, _, _, _, _, _, _, rfl⟩; rfl

public theorem BbRoundLoopHdrRel.cur_vars {h0 h_cur : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur) : h_cur.cur_vars = h0.cur_vars := by
  rcases hr with ⟨_, _, _, _, _, _, _, rfl⟩; rfl

public theorem BbRoundLoopHdrRel.wlen {h0 h_cur : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur) : h_cur.wlen = h0.wlen := by
  rcases hr with ⟨_, _, _, _, _, _, _, rfl⟩; rfl

public theorem BbRoundLoopHdrRel.set_trail_end_cur_level {h0 h_cur : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur) (te' cl' : BitVec 64) :
    BbRoundLoopHdrRel h0 ((h_cur.set_trail_end te').set_cur_level cl') := by
  rcases hr with ⟨_, _, a, c0, c1, r, st, rfl⟩
  exact ⟨te', cl', a, c0, c1, r, st, rfl⟩

public theorem BbRoundLoopHdrRel.set_trail_end {h0 h_cur : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur) (te' : BitVec 64) :
    BbRoundLoopHdrRel h0 (h_cur.set_trail_end te') := by
  rcases hr with ⟨_, l, a, c0, c1, r, st, rfl⟩
  exact ⟨te', l, a, c0, c1, r, st, rfl⟩

public theorem BbRoundLoopHdrRel.set_res_sz {h0 h_cur : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur) (rsz' : BitVec 64) :
    BbRoundLoopHdrRel h0 (h_cur.set_res_sz rsz') := by
  rcases hr with ⟨t, l, a, c0, c1, _, st, rfl⟩
  exact ⟨t, l, a, c0, c1, rsz', st, rfl⟩

public theorem BbRoundLoopHdrRel.of_prop {h0 h_cur h' : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur)
    (hp : ∃ te' c0' c1' asz' st',
      h' = ((((h_cur.set_trail_end te').set_confl_lit0 c0').set_confl_lit1 c1').set_ant_sz
        asz').set_search_ticks st') :
    BbRoundLoopHdrRel h0 h' := by
  rcases hr with ⟨_, l, _, _, _, r, _, rfl⟩
  rcases hp with ⟨te', c0', c1', asz', st', rfl⟩
  exact ⟨te', l, asz', c0', c1', r, st', rfl⟩

public theorem BbRoundLoopHdrRel.to_roundHdrRel {h0 h_cur : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur)
    (hte : h_cur.trail_end = h0.trail_end) (hcl : h_cur.cur_level = h0.cur_level) :
    BbRoundHdrRel h0 h_cur := by
  rcases hr with ⟨t, l, a, c0, c1, r, st, rfl⟩
  change t = h0.trail_end at hte; change l = h0.cur_level at hcl
  subst hte; subst hcl; exact ⟨a, c0, c1, r, st, rfl⟩

public theorem BbRoundLoopHdrRel.hdrOk {h0 h_cur : FullHdr} {vs : ArrVals}
    (hok0 : BbRoundHdrOk h0 vs) (hr : BbRoundLoopHdrRel h0 h_cur)
    (hte : h_cur.trail_end.toNat ≤ h_cur.cur_vars.toNat) : BbRoundHdrOk h_cur vs :=
  bbRoundHdrOk_congr hr.to_cfgEq hr.cur_vars hr.wlen hte hok0

public theorem BbRoundLoopHdrRel.to_hdrFrame {h0 h_cur : FullHdr}
    (hr : BbRoundLoopHdrRel h0 h_cur) : BbHdrFrame h0 h_cur := by
  rcases hr with ⟨_, _, _, _, _, _, _, rfl⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem BbTrailInv.tighten_max {F_cur : List (List Nat)}
    {cur_vars saved0 max_lvl new_max : Nat}
    {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)} {te clvl : Nat}
    {vals : List (BitVec 8)} {lvl rsns trl : List (BitVec 32)}
    (hbt : BbTrailInv F_cur cur_vars saved0 max_lvl vals0 lvl0 rsns0 trl0
      te clvl vals lvl rsns trl)
    (hcl : clvl ≤ new_max)
    (hlvl : ∀ i < te, (lvl[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ new_max) :
    BbTrailInv F_cur cur_vars saved0 new_max vals0 lvl0 rsns0 trl0
      te clvl vals lvl rsns trl :=
  { hbt with cur_le_max := hcl, lvl_le_max := hlvl }

public theorem bb_round_ws1_keep {ws1 : List (BitVec 32)} {k ci lim bnd : Nat} {x : BitVec 32}
    (hlen : k < ws1.length) (hkle : k ≤ ci) (hx : x.toNat < bnd)
    (hprev : ∀ i < k, (ws1[i]?.getD 0#32).toNat < bnd)
    (hrem : ∀ i, ci ≤ i → i < lim → (ws1[i]?.getD 0#32).toNat < bnd) :
    (∀ i < k + 1, ((ws1.set k x)[i]?.getD 0#32).toNat < bnd) ∧
    (∀ i, ci + 1 ≤ i → i < lim → ((ws1.set k x)[i]?.getD 0#32).toNat < bnd) :=
  ⟨fun i hi => by
     rcases rh_lt_succ_cases hi with hlt | rfl
     · rw [List.getElem?_set_ne (Nat.ne_of_lt hlt).symm]; exact hprev i hlt
     · rw [List.getElem?_set_self hlen, Option.getD_some]; exact hx,
   fun i hi1 hi2 => by
     rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt hkle hi1))]
     exact hrem i (Nat.le_of_succ_le hi1) hi2⟩

private theorem bb_round_ws1_skip {ws1 : List (BitVec 32)} {ci lim bnd : Nat}
    (hrem : ∀ i, ci ≤ i → i < lim → (ws1[i]?.getD 0#32).toNat < bnd) :
    ∀ i, ci + 1 ≤ i → i < lim → (ws1[i]?.getD 0#32).toNat < bnd :=
  fun i hi1 hi2 => hrem i (Nat.le_of_succ_le hi1) hi2

private theorem bb_round_ucnt_mask (ucnt mask : BitVec 64)
    (huc : ucnt.toNat < 2 ^ 63) (hm : mask = 0#64 ∨ mask = 0x8000000000000000#64) :
    (ucnt ||| mask) &&& 0x7FFFFFFFFFFFFFFF#64 = ucnt := by
  have h1 : (ucnt &&& 0x7FFFFFFFFFFFFFFF#64) = ucnt := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt huc]
  rcases hm with rfl | rfl
  · rw [BitVec.or_zero]; exact h1
  · rw [BitVec.and_or_distrib_right,
      show (0x8000000000000000#64 &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 from rfl, BitVec.or_zero]
    exact h1

public theorem bb_round_arr_set_ws1 {h : FullHdr} {vs : ArrVals} (ws1' : List (BitVec 32))
    (hws1 : ws1'.length = 2 * h.max_vars.toNat) (hok : BbRoundHdrOk h vs) :
    BbRoundHdrOk h { vs with work_stk1 := ws1' } := by
  have h1 : BbRoundHdrOk h (vs.set .work_stk1 ws1') :=
    { hok with arrs_ok := arrLensOk_set hok.arrs_ok (a := .work_stk1) ws1' hws1 }
  exact h1

private theorem bb_round_arr_set_fl {h : FullHdr} {vs : ArrVals} (fl' : List (BitVec 32))
    (hfl : fl'.length = h.max_vars.toNat) (hok : BbRoundHdrOk h vs) :
    BbRoundHdrOk h { vs with flags := fl' } := by
  have h1 : BbRoundHdrOk h (vs.set .flags fl') :=
    { hok with arrs_ok := arrLensOk_set hok.arrs_ok (a := .flags) fl' hfl }
  exact h1

/-- Shared loop state invariant for `kissat_backbone_round`. -/
@[expose] public def BbRoundLoopInv (F_cur : List (List Nat)) (h0 : FullHdr) (vs0 : ArrVals)
    (hp : BitVec 64) (cand_n : Nat) (R : Mem 64 → Prop)
    (st : BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals) (m : Mem 64) : Prop :=
  let (ucnt, keep, ci, h_cur, vs_cur) := st
  BbRoundLoopHdrRel h0 h_cur ∧
  BbRoundHdrOk h_cur vs_cur ∧
  h_cur.cur_level.toNat ≤ h0.max_vars.toNat ∧
  BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_cur.cur_level.toNat
    vs0.values vs0.level vs0.reason vs0.trail
    h_cur.trail_end.toNat h_cur.cur_level.toNat vs_cur.values vs_cur.level vs_cur.reason
    vs_cur.trail ∧
  (∀ v < h0.max_vars.toNat, vs_cur.mark[v]?.getD 0#8 = 0#8) ∧
  vs_cur.watch_vec = vs0.watch_vec ∧
  vs_cur.watch_stk = vs0.watch_stk ∧
  keep.toNat ≤ ci.toNat ∧
  ci.toNat ≤ cand_n ∧
  ucnt.toNat ≤ 2 * h0.cur_vars.toNat ∧
  (∀ i < keep.toNat, (vs_cur.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
  (∀ i, ci.toNat ≤ i → i < cand_n →
    (vs_cur.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
  (∀ i < ucnt.toNat,
    (vs_cur.work_stk2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vs_cur.work_stk2[i]?.getD 0#32).toNat])) ∧
  (Eq (h_cur.At hp) ⋆ ArrSet h_cur bbRoundArrs vs_cur ⋆ R) m

public theorem bb_round_loop_init {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {hp : BitVec 64} {cand_n : Nat} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n)
    (hm0 : (Eq (h0.At hp) ⋆ ArrSet h0 bbRoundArrs vs0 ⋆ R) m0) :
    BbRoundLoopInv F_cur h0 vs0 hp cand_n R (0#64, 0#64, 0#64, h0, vs0) m0 := by
  rcases hpre0 with ⟨hok0, hcl0, htrl0, _, hmrk0, _, hclits0⟩
  have hbt0 : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h0.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h0.trail_end.toNat h0.cur_level.toNat vs0.values vs0.level vs0.reason vs0.trail := by
    rw [hcl0]; exact BbRoundTrailOk.to_bbTrailInv (rsns := vs0.reason) htrl0
  refine ⟨BbRoundLoopHdrRel.refl h0, hok0, hcl0 ▸ Nat.zero_le _, hbt0, hmrk0, rfl, rfl,
    Nat.le_refl _, Nat.zero_le _, Nat.zero_le _, (fun _ hi => absurd hi (Nat.not_lt_zero _)),
    (fun i _ hi => hclits0 i hi), (fun _ hi => absurd hi (Nat.not_lt_zero _)), hm0⟩

public theorem bb_round_lit_bnds {h : FullHdr} {vs : ArrVals} {lit : BitVec 32}
    (hok : BbRoundHdrOk h vs) (hlit : lit.toNat < 2 * h.cur_vars.toNat) :
    (lit.setWidth 64).toNat = lit.toNat ∧
    ((lit ^^^ 1#32).setWidth 64).toNat = lit.toNat ^^^ 1 ∧
    ((lit >>> 1#32).setWidth 64).toNat = lit.toNat / 2 ∧
    lit.toNat < vs.values.length ∧
    lit.toNat ^^^ 1 < vs.values.length ∧
    lit.toNat / 2 < vs.level.length ∧
    lit.toNat / 2 < vs.reason.length ∧
    lit.toNat / 2 < vs.flags.length := by
  have hcv := hok.cur_vars_le
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hok.arrs_ok .values (by decide)
  have hll : vs.level.length = h.max_vars.toNat := hok.arrs_ok .level (by decide)
  have hrs : vs.reason.length = h.max_vars.toNat := hok.arrs_ok .reason (by decide)
  have hfl : vs.flags.length = h.max_vars.toNat := hok.arrs_ok .flags (by decide)
  exact ⟨bv32_setWidth64_toNat lit, by rw [bv32_setWidth64_toNat, bv32_xor1_toNat],
    by rw [bv32_setWidth64_toNat, bv32_lshr1_toNat],
    hvl.symm ▸ rh_lit_lt_2mv hlit hcv, hvl.symm ▸ rh_lit_lt_2mv (litNeg_lt_two_mul hlit) hcv,
    hll.symm ▸ rh_lit_div2_lt hlit hcv, hrs.symm ▸ rh_lit_div2_lt hlit hcv,
    hfl.symm ▸ rh_lit_div2_lt hlit hcv⟩

private theorem bb_round_te_lt_of_unassigned {F_cur : List (List Nat)}
    {cur_vars saved0 max_lvl : Nat} {vals0 : List (BitVec 8)} {lvl0 rsns0 trl0 : List (BitVec 32)}
    {te clvl : Nat} {vals : List (BitVec 8)} {lvl rsns trl : List (BitVec 32)} {lit : BitVec 32}
    (hbt : BbTrailInv F_cur cur_vars saved0 max_lvl vals0 lvl0 rsns0 trl0
      te clvl vals lvl rsns trl)
    (hlit : lit.toNat < 2 * cur_vars) (hval0 : vals[lit.toNat]?.getD 0#8 = 0#8) :
    te < cur_vars := by
  have hmiss := BbTrailInv.var_unassigned hbt hval0
  have hu_lt : lit.toNat / 2 < cur_vars := Nat.div_lt_of_lt_mul hlit
  have hcv_pos : 0 < cur_vars := Nat.lt_of_le_of_lt (Nat.zero_le _) hu_lt
  let f : Nat → Nat := fun i =>
    let v := (trl[i]?.getD 0#32).toNat / 2
    if v < lit.toNat / 2 then v else v - 1
  have hle := pigeonhole_le (cur_vars - 1) te f
    (fun i hi => by
      have hvi_lt : (trl[i]?.getD 0#32).toNat / 2 < cur_vars :=
        Nat.div_lt_of_lt_mul (hbt.trl_lits_lt i hi)
      have hne := hmiss i hi
      dsimp only [f]
      by_cases hlt : (trl[i]?.getD 0#32).toNat / 2 < lit.toNat / 2
      · rw [ite_eq_left hlt]; exact Nat.lt_of_lt_of_le hlt (Nat.le_sub_one_of_lt hu_lt)
      · rw [ite_eq_right hlt]
        have hgt : lit.toNat / 2 < (trl[i]?.getD 0#32).toNat / 2 :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
        exact Nat.sub_lt_sub_right
          (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt)) hvi_lt)
    (fun i j hi hj heq => by
      have hni := hmiss i hi; have hnj := hmiss j hj
      dsimp only [f] at heq
      have hv : (trl[i]?.getD 0#32).toNat / 2 = (trl[j]?.getD 0#32).toNat / 2 := by
        by_cases hvi : (trl[i]?.getD 0#32).toNat / 2 < lit.toNat / 2
        · rw [ite_eq_left hvi] at heq
          by_cases hvj : (trl[j]?.getD 0#32).toNat / 2 < lit.toNat / 2
          · rw [ite_eq_left hvj] at heq; exact heq
          · rw [ite_eq_right hvj] at heq
            have hgt : lit.toNat / 2 < (trl[j]?.getD 0#32).toNat / 2 :=
              Nat.lt_of_le_of_ne (Nat.le_of_not_lt hvj) (Ne.symm hnj)
            exact absurd (heq ▸ hvi) (Nat.not_lt_of_ge (Nat.le_sub_one_of_lt hgt))
        · rw [ite_eq_right hvi] at heq
          have hgti : lit.toNat / 2 < (trl[i]?.getD 0#32).toNat / 2 :=
            Nat.lt_of_le_of_ne (Nat.le_of_not_lt hvi) (Ne.symm hni)
          by_cases hvj : (trl[j]?.getD 0#32).toNat / 2 < lit.toNat / 2
          · rw [ite_eq_left hvj] at heq
            exact absurd (heq ▸ hvj) (Nat.not_lt_of_ge (Nat.le_sub_one_of_lt hgti))
          · rw [ite_eq_right hvj] at heq
            have hgtj : lit.toNat / 2 < (trl[j]?.getD 0#32).toNat / 2 :=
              Nat.lt_of_le_of_ne (Nat.le_of_not_lt hvj) (Ne.symm hnj)
            have hi1 := Nat.sub_add_cancel
              (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgti))
            have hj1 := Nat.sub_add_cancel
              (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgtj))
            rw [← hi1, ← hj1, heq]
      exact hbt.trl_vars_nodup i j hi hj hv)
  exact Nat.lt_of_le_of_lt hle (Nat.sub_lt hcv_pos Nat.zero_lt_one)

public theorem bb_round_loop_pv_pos {F_cur : List (List Nat)} {h0 h_cur : FullHdr}
    {vs0 vs : ArrVals} {hp : BitVec 64} {cand_n : Nat} {R : Mem 64 → Prop} {m' : Mem 64}
    {ucnt keep ci : BitVec 64} {fl' : List (BitVec 32)}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n)
    (hinv : BbRoundLoopInv F_cur h0 vs0 hp cand_n R (ucnt, keep, ci, h_cur, vs) m')
    (hci_lt : ci.toNat < cand_n) (hfl_len : fl'.length = h_cur.max_vars.toNat)
    {m'' : Mem 64} (hm'' : (Eq (h_cur.At hp) ⋆
      ArrSet h_cur bbRoundArrs { vs with flags := fl' } ⋆ R) m'') :
    BbRoundLoopInv F_cur h0 vs0 hp cand_n R
      (ucnt, keep, ci + 1#64, h_cur, { vs with flags := fl' }) m'' := by
  rcases hinv with ⟨hrel, hok, hcl_le, hbt, hmrk, hwv, hws, hkp_le, _, huc_le,
    hkp_lt, hrem_lt, huc_ok, _⟩
  have hci1 : (ci + 1#64).toNat = ci.toNat + 1 :=
    rh_add1_64 hci_lt (Nat.le_trans hpre0.cand_le (Nat.mul_le_mul_left 2 hpre0.hdr_ok.cur_vars_le))
      hpre0.hdr_ok.max_vars_lt
  exact ⟨hrel, bb_round_arr_set_fl fl' hfl_len hok, hcl_le, hbt, hmrk, hwv, hws,
    hci1 ▸ Nat.le_succ_of_le hkp_le, hci1 ▸ Nat.succ_le_of_lt hci_lt, huc_le, hkp_lt,
    hci1 ▸ bb_round_ws1_skip hrem_lt, huc_ok, hm''⟩

public theorem bb_round_loop_pv_neg_keep {F_cur : List (List Nat)} {h0 h_cur : FullHdr}
    {vs0 vs : ArrVals} {hp : BitVec 64} {cand_n : Nat} {R : Mem 64 → Prop} {m' : Mem 64}
    {ucnt keep ci : BitVec 64} {probe : BitVec 32}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n)
    (hinv : BbRoundLoopInv F_cur h0 vs0 hp cand_n R (ucnt, keep, ci, h_cur, vs) m')
    (hci_lt : ci.toNat < cand_n) (hpr : probe.toNat < 2 * h0.cur_vars.toNat)
    {m'' : Mem 64} (hm'' : (Eq (h_cur.At hp) ⋆
      ArrSet h_cur bbRoundArrs { vs with work_stk1 := vs.work_stk1.set keep.toNat probe } ⋆
      R) m'') :
    BbRoundLoopInv F_cur h0 vs0 hp cand_n R
      (ucnt, keep + 1#64, ci + 1#64, h_cur,
        { vs with work_stk1 := vs.work_stk1.set keep.toNat probe }) m'' := by
  rcases hinv with ⟨hrel, hok, hcl_le, hbt, hmrk, hwv, hws, hkp_le, _, huc_le,
    hkp_lt, hrem_lt, huc_ok, _⟩
  have hcn_mv : cand_n ≤ 2 * h0.max_vars.toNat :=
    Nat.le_trans hpre0.cand_le (Nat.mul_le_mul_left 2 hpre0.hdr_ok.cur_vars_le)
  have hws1_len : vs.work_stk1.length = 2 * h_cur.max_vars.toNat :=
    hok.arrs_ok .work_stk1 (by decide)
  have hmv_eq : h_cur.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel.to_cfgEq
  have hkp_lt_cn : keep.toNat < cand_n := Nat.lt_of_le_of_lt hkp_le hci_lt
  have hkp1 : (keep + 1#64).toNat = keep.toNat + 1 :=
    rh_add1_64 hkp_lt_cn hcn_mv hpre0.hdr_ok.max_vars_lt
  have hci1 : (ci + 1#64).toNat = ci.toNat + 1 :=
    rh_add1_64 hci_lt hcn_mv hpre0.hdr_ok.max_vars_lt
  have hkp_ws1 : keep.toNat < vs.work_stk1.length := by
    rw [hws1_len, hmv_eq]; exact Nat.lt_of_lt_of_le hkp_lt_cn hcn_mv
  obtain ⟨hk1, hk2⟩ := bb_round_ws1_keep hkp_ws1 hkp_le hpr hkp_lt hrem_lt
  exact ⟨hrel, bb_round_arr_set_ws1 _ (by rw [List.length_set, hws1_len]) hok, hcl_le, hbt, hmrk,
    hwv, hws, hkp1 ▸ hci1 ▸ Nat.succ_le_succ hkp_le, hci1 ▸ Nat.succ_le_of_lt hci_lt, huc_le,
    hkp1 ▸ hk1, hci1 ▸ hk2, huc_ok, hm''⟩

public theorem bb_round_loop_pv_neg_skip {F_cur : List (List Nat)} {h0 h_cur : FullHdr}
    {vs0 vs : ArrVals} {hp : BitVec 64} {cand_n : Nat} {R : Mem 64 → Prop} {m' : Mem 64}
    {ucnt keep ci : BitVec 64}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n)
    (hinv : BbRoundLoopInv F_cur h0 vs0 hp cand_n R (ucnt, keep, ci, h_cur, vs) m')
    (hci_lt : ci.toNat < cand_n) :
    BbRoundLoopInv F_cur h0 vs0 hp cand_n R (ucnt, keep, ci + 1#64, h_cur, vs) m' := by
  rcases hinv with ⟨hrel, hok, hcl_le, hbt, hmrk, hwv, hws, hkp_le, _, huc_le,
    hkp_lt, hrem_lt, huc_ok, hm'⟩
  have hci1 : (ci + 1#64).toNat = ci.toNat + 1 :=
    rh_add1_64 hci_lt (Nat.le_trans hpre0.cand_le (Nat.mul_le_mul_left 2 hpre0.hdr_ok.cur_vars_le))
      hpre0.hdr_ok.max_vars_lt
  exact ⟨hrel, hok, hcl_le, hbt, hmrk, hwv, hws, hci1 ▸ Nat.le_succ_of_le hkp_le,
    hci1 ▸ Nat.succ_le_of_lt hci_lt, huc_le, hkp_lt, hci1 ▸ bb_round_ws1_skip hrem_lt, huc_ok, hm'⟩

public theorem bb_round_loop_max_lvl_break {F_cur : List (List Nat)} {h0 h_cur : FullHdr}
    {vs0 vs : ArrVals} {hp : BitVec 64} {cand_n : Nat} {R : Mem 64 → Prop} {m' : Mem 64}
    {ucnt keep ci : BitVec 64} {probe : BitVec 32}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n)
    (hinv : BbRoundLoopInv F_cur h0 vs0 hp cand_n R (ucnt, keep, ci, h_cur, vs) m')
    (hci_lt : ci.toNat < cand_n) (hpr : probe.toNat < 2 * h0.cur_vars.toNat) :
    let vs' := { vs with work_stk1 := vs.work_stk1.set keep.toNat probe }
    keep.toNat < vs.work_stk1.length ∧
    BbRoundHdrOk h_cur vs' ∧
    (keep + 1#64).toNat ≤ (ci + 1#64).toNat ∧
    (ci + 1#64).toNat ≤ cand_n ∧
    (∀ i < (keep + 1#64).toNat, (vs'.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
    (∀ i, (ci + 1#64).toNat ≤ i → i < cand_n →
      (vs'.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) := by
  rcases hinv with ⟨hrel, hok, _, _, _, _, _, hkp_le, _, _, hkp_lt, hrem_lt, _, _⟩
  have hcn_mv : cand_n ≤ 2 * h0.max_vars.toNat :=
    Nat.le_trans hpre0.cand_le (Nat.mul_le_mul_left 2 hpre0.hdr_ok.cur_vars_le)
  have hws1_len : vs.work_stk1.length = 2 * h_cur.max_vars.toNat :=
    hok.arrs_ok .work_stk1 (by decide)
  have hmv_eq : h_cur.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel.to_cfgEq
  have hkp_lt_cn : keep.toNat < cand_n := Nat.lt_of_le_of_lt hkp_le hci_lt
  have hkp1 : (keep + 1#64).toNat = keep.toNat + 1 :=
    rh_add1_64 hkp_lt_cn hcn_mv hpre0.hdr_ok.max_vars_lt
  have hci1 : (ci + 1#64).toNat = ci.toNat + 1 :=
    rh_add1_64 hci_lt hcn_mv hpre0.hdr_ok.max_vars_lt
  have hkp_ws1 : keep.toNat < vs.work_stk1.length := by
    rw [hws1_len, hmv_eq]; exact Nat.lt_of_lt_of_le hkp_lt_cn hcn_mv
  obtain ⟨hk1, hk2⟩ := bb_round_ws1_keep hkp_ws1 hkp_le hpr hkp_lt hrem_lt
  exact ⟨hkp_ws1, bb_round_arr_set_ws1 _ (by rw [List.length_set, hws1_len]) hok,
    hkp1 ▸ hci1 ▸ Nat.succ_le_succ hkp_le, hci1 ▸ Nat.succ_le_of_lt hci_lt, hkp1 ▸ hk1, hci1 ▸ hk2⟩

public theorem bb_round_probe_assign_ok {F_cur : List (List Nat)} {h0 h_cur : FullHdr}
    {vs0 vs : ArrVals} {cand_n : Nat} (hpre0 : BbRoundPre F_cur h0 vs0 cand_n)
    (hrel : BbRoundLoopHdrRel h0 h_cur) (hok : BbRoundHdrOk h_cur vs)
    (hcl_le : h_cur.cur_level.toNat ≤ h0.max_vars.toNat)
    (hbt : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_cur.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_cur.trail_end.toNat h_cur.cur_level.toNat vs.values vs.level vs.reason vs.trail)
    (hwv_eq : vs.watch_vec = vs0.watch_vec) (hws_eq : vs.watch_stk = vs0.watch_stk)
    {probe : BitVec 32} (hpr_lt : probe.toNat < 2 * h0.cur_vars.toNat)
    (hpr_val : vs.values[probe.toNat]?.getD 0#8 = 0#8)
    (hnlvl_le : (h_cur.cur_level + 1#64).toNat ≤ h0.max_vars.toNat) :
    let nlvl := h_cur.cur_level + 1#64
    let saved := h_cur.trail_end
    let h_pre := (h_cur.set_cur_level nlvl).set_trail_end (saved + 1#64)
    let vals_p := (vs.values.set probe.toNat 1#8).set (probe.toNat ^^^ 1) 0xFF#8
    let lvl_p := vs.level.set (probe.toNat / 2) (nlvl.truncate 32)
    let rsns_p := vs.reason.set (probe.toNat / 2) 0xFFFFFFFF#32
    let trl_p := vs.trail.set saved.toNat probe
    let vs_p := { vs with values := vals_p, level := lvl_p, reason := rsns_p, trail := trl_p }
    saved.toNat < h0.cur_vars.toNat ∧
    (saved + 1#64).toNat = saved.toNat + 1 ∧
    nlvl.toNat = h_cur.cur_level.toNat + 1 ∧
    saved.toNat < vs.trail.length ∧
    BbRoundLoopHdrRel h0 h_pre ∧
    BbRoundHdrOk h_pre vs_p ∧
    BbPropPre F_cur h_pre vs_p saved.toNat h0.trail_end.toNat nlvl.toNat
      vs0.values vs0.level vs0.reason vs0.trail ∧
    BackboneProbeSeg F_cur h0.cur_vars.toNat (saved.toNat + 1) lvl_p rsns_p trl_p
      saved.toNat nlvl.toNat ∧
    rsns_p[(trl_p[saved.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
    (∀ i < saved.toNat, trl_p[i]? = vs.trail[i]? ∧
      lvl_p[(vs.trail[i]?.getD 0#32).toNat / 2]? =
        vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?) := by
  intro nlvl saved h_pre vals_p lvl_p rsns_p trl_p vs_p
  have hmx := hpre0.hdr_ok.max_vars_lt; have hcv := hpre0.hdr_ok.cur_vars_le
  have hcv_eq := hrel.cur_vars
  have hmv_eq : h_cur.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel.to_cfgEq
  have hte_lt : h_cur.trail_end.toNat < h0.cur_vars.toNat :=
    bb_round_te_lt_of_unassigned hbt hpr_lt hpr_val
  have hmiss := BbTrailInv.var_unassigned hbt hpr_val
  have hte1 : (saved + 1#64).toNat = saved.toNat + 1 :=
    rh_add1_64_le (Nat.le_of_lt (Nat.lt_of_lt_of_le hte_lt hcv)) hmx
  have hnl1 : nlvl.toNat = h_cur.cur_level.toNat + 1 := rh_add1_64_le hcl_le hmx
  have hnl32 : (nlvl.truncate 32).toNat = nlvl.toNat :=
    rh_trunc32 (Nat.le_trans hnlvl_le (Nat.le_mul_of_pos_left _ (by decide))) hmx
  have hvals_len : vs.values.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hok.arrs_ok .values (by decide)
  have hlvl_len : vs.level.length = h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hok.arrs_ok .level (by decide)
  have hrsns_len : vs.reason.length = h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hok.arrs_ok .reason (by decide)
  have htrl_len : vs.trail.length = h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hok.arrs_ok .trail (by decide)
  have hsav_lt_trl : saved.toNat < vs.trail.length := htrl_len.symm ▸ Nat.lt_of_lt_of_le hte_lt hcv
  have hprv_mv : probe.toNat / 2 < h0.max_vars.toNat := rh_lit_div2_lt hpr_lt hcv
  have hbt' : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat nlvl.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      (saved.toNat + 1) nlvl.toNat vals_p lvl_p rsns_p trl_p :=
    BbTrailInv.push hbt (hnl1 ▸ Nat.le_succ _) hpr_lt hpr_val
      (hvals_len.symm ▸ Nat.mul_le_mul_left 2 hcv) (hlvl_len.symm ▸ hcv) hsav_lt_trl
      (hnl32 ▸ Nat.le_refl _) (Nat.le_refl _)
      (fun h => absurd (hnl32.symm.trans h) (hnl1 ▸ Nat.succ_ne_zero _))
  have hcfg_pre : h_cur.CfgEq h_pre := rfl
  have hpre_cv : h_pre.cur_vars = h0.cur_vars := hcv_eq
  have hpre_mv : h_pre.max_vars = h0.max_vars :=
    congrArg FullHdrCfg.max_vars (hrel.to_cfgEq.trans hcfg_pre)
  have hok_pre : BbRoundHdrOk h_pre vs_p := by
    have h1 := bbRoundHdrOk_congr hcfg_pre rfl rfl (by
      change (saved + 1#64).toNat ≤ h_cur.cur_vars.toNat
      rw [hte1, hcv_eq]; exact Nat.succ_le_of_lt hte_lt) hok
    have hok1 := arrLensOk_set h1.arrs_ok (a := .values) vals_p
      (by change vals_p.length = 2 * h_pre.max_vars.toNat
          rw [List.length_set, List.length_set, hvals_len, hpre_mv])
    have hok2 := arrLensOk_set hok1 (a := .level) lvl_p
      (by change lvl_p.length = h_pre.max_vars.toNat; rw [List.length_set, hlvl_len, hpre_mv])
    have hok3 := arrLensOk_set hok2 (a := .reason) rsns_p
      (by change rsns_p.length = h_pre.max_vars.toNat; rw [List.length_set, hrsns_len, hpre_mv])
    have hok4 := arrLensOk_set hok3 (a := .trail) trl_p
      (by change trl_p.length = h_pre.max_vars.toNat; rw [List.length_set, htrl_len, hpre_mv])
    exact { h1 with arrs_ok := hok4 }
  have hwat_pre : BbWatchesOk F_cur h_pre.cur_vars.toNat h_pre.wlen.toNat
      vs_p.watch_vec vs_p.watch_stk := by
    have hw_p : h_pre.wlen = h0.wlen := hrel.wlen
    rw [hpre_cv, hw_p]; exact hwv_eq ▸ hws_eq ▸ hpre0.watches_ok
  have hseg : BackboneProbeSeg F_cur h0.cur_vars.toNat (saved.toNat + 1) lvl_p rsns_p trl_p
      saved.toNat nlvl.toNat := by
    refine ⟨Nat.lt_succ_self _, fun i hi => ?_, fun i hi1 hi2 => ?_⟩
    · have hi' : i < h_cur.trail_end.toNat := hi
      rw [List.getElem?_set_ne (Nat.ne_of_lt hi').symm]
      dsimp only [lvl_p]; rw [List.getElem?_set_ne (hmiss i hi').symm]
      exact hnl1 ▸ Nat.lt_succ_of_le (hbt.lvl_le_max i hi')
    · obtain rfl : i = saved.toNat := Nat.le_antisymm (Nat.le_of_lt_succ hi2) hi1
      dsimp only [trl_p, lvl_p]
      rw [List.getElem?_set_self hsav_lt_trl, Option.getD_some,
        List.getElem?_set_self (hlvl_len.symm ▸ hprv_mv), Option.getD_some, hnl32]
      exact ⟨rfl, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
  have h_pre_cv : h_pre.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hpre_cv
  have h_pre_te : h_pre.trail_end.toNat = saved.toNat + 1 := hte1
  have h_pre_cl : h_pre.cur_level.toNat = nlvl.toNat := rfl
  have hprop_pre : BbPropPre F_cur h_pre vs_p saved.toNat h0.trail_end.toNat nlvl.toNat
      vs0.values vs0.level vs0.reason vs0.trail :=
    ⟨bbRoundHdrOk_to_prop hok_pre, by rw [h_pre_cv, h_pre_te, h_pre_cl]; exact hbt', hwat_pre,
     hbt.saved0_le, h_pre_te.symm ▸ Nat.le_succ _,
     Or.inr ⟨hnl1 ▸ Nat.succ_pos _, by rw [h_pre_cl, hpre_mv]; exact hnlvl_le⟩⟩
  have hrsn_sav : rsns_p[(trl_p[saved.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
      0xFFFFFFFF#32 := by
    dsimp only [trl_p, rsns_p]
    rw [List.getElem?_set_self hsav_lt_trl, Option.getD_some,
      List.getElem?_set_self (hrsns_len.symm ▸ hprv_mv), Option.getD_some]
  exact ⟨hte_lt, hte1, hnl1, hsav_lt_trl, hrel.set_trail_end_cur_level (saved + 1#64) nlvl,
    hok_pre, hprop_pre, hseg, hrsn_sav, fun i hi =>
      ⟨List.getElem?_set_ne (Nat.ne_of_lt hi).symm, List.getElem?_set_ne (hmiss i hi).symm⟩⟩

private theorem bb_round_hdrOk_of_prop {F_cur : List (List Nat)}
    {h_pre h_p h_x : FullHdr} {vs_p vs_p' : ArrVals}
    {ps saved0 ml : Nat} {va0 : List (BitVec 8)} {lv0 rs0 tr0 : List (BitVec 32)} {ok : Bool}
    (hok_pre : BbRoundHdrOk h_pre vs_p)
    (hpost : BbPropPost F_cur h_pre h_p vs_p vs_p' ps saved0 ml va0 lv0 rs0 tr0 ok)
    (hcfg : h_p.CfgEq h_x) (hcv_eq : h_x.cur_vars = h_p.cur_vars)
    (hw_eq : h_x.wlen = h_p.wlen) (hte : h_x.trail_end.toNat ≤ h_x.cur_vars.toNat) :
    BbRoundHdrOk h_x vs_p' := by
  have hp_cfg : h_pre.CfgEq h_p := by rcases hpost.hdr_eq with ⟨_, _, _, _, _, rfl⟩; rfl
  have hp_cv : h_p.cur_vars = h_pre.cur_vars := by
    rcases hpost.hdr_eq with ⟨_, _, _, _, _, rfl⟩; rfl
  have hp_wl : h_p.wlen = h_pre.wlen := by
    rcases hpost.hdr_eq with ⟨_, _, _, _, _, rfl⟩; rfl
  have h1 := bbRoundHdrOk_congr (hp_cfg.trans hcfg) (hcv_eq.trans hp_cv) (hw_eq.trans hp_wl)
    hte hok_pre
  rcases hpost.arrs_eq with ⟨va', lv', rs', tr', hvs_eq⟩
  have hp_mv : h_p.max_vars = h_x.max_vars := congrArg FullHdrCfg.max_vars hcfg.symm
  have hok1 := arrLensOk_set h1.arrs_ok (a := .values) va' (by
    have h := hpost.hdr_ok.arrs_ok .values (by decide)
    change vs_p'.values.length = 2 * h_p.max_vars.toNat at h
    change va'.length = 2 * h_x.max_vars.toNat; rw [hvs_eq] at h; rw [← hp_mv]; exact h)
  have hok2 := arrLensOk_set hok1 (a := .level) lv' (by
    have h := hpost.hdr_ok.arrs_ok .level (by decide)
    change vs_p'.level.length = h_p.max_vars.toNat at h
    change lv'.length = h_x.max_vars.toNat; rw [hvs_eq] at h; rw [← hp_mv]; exact h)
  have hok3 := arrLensOk_set hok2 (a := .reason) rs' (by
    have h := hpost.hdr_ok.arrs_ok .reason (by decide)
    change vs_p'.reason.length = h_p.max_vars.toNat at h
    change rs'.length = h_x.max_vars.toNat; rw [hvs_eq] at h; rw [← hp_mv]; exact h)
  have hok4 := arrLensOk_set hok3 (a := .trail) tr' (by
    have h := hpost.hdr_ok.arrs_ok .trail (by decide)
    change vs_p'.trail.length = h_p.max_vars.toNat at h
    change tr'.length = h_x.max_vars.toNat; rw [hvs_eq] at h; rw [← hp_mv]; exact h)
  rw [hvs_eq]; exact { h1 with arrs_ok := hok4 }

public theorem bb_round_prop_true_inv {F_cur : List (List Nat)} {h0 h_cur h_pre h_p : FullHdr}
    {vs0 vs vs_p vs_p' : ArrVals} {hp : BitVec 64} {cand_n : Nat} {R : Mem 64 → Prop}
    {m' : Mem 64} {ucnt keep ci : BitVec 64}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n)
    (hinv : BbRoundLoopInv F_cur h0 vs0 hp cand_n R (ucnt, keep, ci, h_cur, vs) m')
    (hci_lt : ci.toNat < cand_n) (hrel_pre : BbRoundLoopHdrRel h0 h_pre)
    (hok_pre : BbRoundHdrOk h_pre vs_p)
    (hnl_eq : h_pre.cur_level.toNat = h_cur.cur_level.toNat + 1)
    (hnl_le : h_pre.cur_level.toNat ≤ h0.max_vars.toNat)
    (_hvs_p_fl : vs_p.flags = vs.flags) (hvs_p_mrk : vs_p.mark = vs.mark)
    (hvs_p_wv : vs_p.watch_vec = vs.watch_vec) (hvs_p_ws : vs_p.watch_stk = vs.watch_stk)
    (hvs_p_ws1 : vs_p.work_stk1 = vs.work_stk1) (hvs_p_ws2 : vs_p.work_stk2 = vs.work_stk2)
    (hpost : BbPropPost F_cur h_pre h_p vs_p vs_p' h_cur.trail_end.toNat
      h0.trail_end.toNat h_pre.cur_level.toNat vs0.values vs0.level vs0.reason vs0.trail true)
    {m'' : Mem 64} (hm'' : (Eq (h_p.At hp) ⋆ ArrSet h_p bbRoundArrs vs_p' ⋆ R) m'') :
    BbRoundLoopInv F_cur h0 vs0 hp cand_n R (ucnt, keep, ci + 1#64, h_p, vs_p') m'' := by
  have _ := hnl_eq
  rcases hinv with ⟨_, _, _, _, hmrk, hwv, hws, hkp_le, _, huc_le, hkp_lt, hrem_lt, huc_ok, _⟩
  have hci1 : (ci + 1#64).toNat = ci.toNat + 1 :=
    rh_add1_64 hci_lt (Nat.le_trans hpre0.cand_le (Nat.mul_le_mul_left 2 hpre0.hdr_ok.cur_vars_le))
      hpre0.hdr_ok.max_vars_lt
  have hrel_p : BbRoundLoopHdrRel h0 h_p := hrel_pre.of_prop hpost.hdr_eq
  have h_p_cl : h_p.cur_level = h_pre.cur_level := by
    rcases hpost.hdr_eq with ⟨_, _, _, _, _, rfl⟩; rfl
  have hp_cv : h_p.cur_vars = h_pre.cur_vars := by
    rcases hpost.hdr_eq with ⟨_, _, _, _, _, rfl⟩; rfl
  rcases hpost.arrs_eq with ⟨_, _, _, _, hvs_eq⟩
  have hok_p := bb_round_hdrOk_of_prop hok_pre hpost rfl rfl rfl
    (by rw [hp_cv]; exact BbTrailInv.te_le_cur_vars hpost.trail_inv)
  have hbt_p : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_p.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_p.trail_end.toNat h_p.cur_level.toNat vs_p'.values vs_p'.level vs_p'.reason
      vs_p'.trail := by rw [h_p_cl, ← hrel_pre.cur_vars]; exact hpost.trail_inv
  exact ⟨hrel_p, hok_p, h_p_cl ▸ hnl_le, hbt_p,
    by rw [hvs_eq]; exact hvs_p_mrk ▸ hmrk, by rw [hvs_eq]; exact hvs_p_wv.trans hwv,
    by rw [hvs_eq]; exact hvs_p_ws.trans hws, hci1 ▸ Nat.le_succ_of_le hkp_le,
    hci1 ▸ Nat.succ_le_of_lt hci_lt, huc_le, by rw [hvs_eq]; exact hvs_p_ws1 ▸ hkp_lt,
    by rw [hvs_eq, hci1]; exact hvs_p_ws1 ▸ bb_round_ws1_skip hrem_lt,
    by rw [hvs_eq]; exact hvs_p_ws2 ▸ huc_ok, hm''⟩

public theorem bb_round_pre_analyze {F_cur : List (List Nat)} {h0 h_cur h_pre h_p : FullHdr}
    {vs0 vs vs_p vs_p' : ArrVals}
    (hrel_pre : BbRoundLoopHdrRel h0 h_pre)
    (hok_pre : BbRoundHdrOk h_pre vs_p) (hvs_p_mrk : vs_p.mark = vs.mark)
    (hmrk : ∀ v < h0.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8)
    (hseg_pre : BackboneProbeSeg F_cur h0.cur_vars.toNat h_pre.trail_end.toNat vs_p.level
      vs_p.reason vs_p.trail h_cur.trail_end.toNat h_pre.cur_level.toNat)
    (hsav_rsn : vs_p.reason[(vs_p.trail[h_cur.trail_end.toNat]?.getD 0#32).toNat / 2]?.getD
      0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hsav0_le : h0.trail_end.toNat ≤ h_cur.trail_end.toNat)
    (hsav_le_pre : h_cur.trail_end.toNat ≤ h_pre.trail_end.toNat)
    (hnl_pos : 0 < h_pre.cur_level.toNat)
    (hpost : BbPropPost F_cur h_pre h_p vs_p vs_p' h_cur.trail_end.toNat
      h0.trail_end.toNat h_pre.cur_level.toNat vs0.values vs0.level vs0.reason vs0.trail false) :
    let h_a := h_p.set_res_sz h0.trail_end
    let c0 := h_p.confl_lit0.truncate 32
    let c1 := h_p.confl_lit1.truncate 32
    BbRoundLoopHdrRel h0 h_a ∧
    BbAnalyzePre F_cur h_a vs_p' c0 c1 h_cur.trail_end.toNat := by
  intro h_a c0 c1
  have _ := hsav_le_pre
  have hrel_a := (hrel_pre.of_prop hpost.hdr_eq).set_res_sz h0.trail_end
  have hp_cv : h_pre.cur_vars = h0.cur_vars := hrel_pre.cur_vars
  have ha_cv : h_a.cur_vars = h_pre.cur_vars := by
    rcases hpost.hdr_eq with ⟨_, _, _, _, _, rfl⟩; rfl
  have ha_cl : h_a.cur_level = h_pre.cur_level := by
    rcases hpost.hdr_eq with ⟨_, _, _, _, _, rfl⟩; rfl
  have ha_te : h_a.trail_end = h_p.trail_end := rfl
  rcases hpost.arrs_eq with ⟨_, _, _, _, hvs_eq⟩
  have hok_a := bb_round_hdrOk_of_prop (h_x := h_a) hok_pre hpost rfl rfl rfl (by
    have hp_cv' : h_p.cur_vars = h_pre.cur_vars := by
      rcases hpost.hdr_eq with ⟨_, _, _, _, _, rfl⟩; rfl
    change h_p.trail_end.toNat ≤ h_p.cur_vars.toNat
    rw [hp_cv']; exact BbTrailInv.te_le_cur_vars hpost.trail_inv)
  have hmrk_p' : ∀ v < h_a.max_vars.toNat, vs_p'.mark[v]?.getD 0#8 = 0#8 := by
    have hamv : h_a.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel_a.to_cfgEq
    rw [hamv, hvs_eq, hvs_p_mrk]; exact hmrk
  have hbt_a : BbTrailInv F_cur h_a.cur_vars.toNat h0.trail_end.toNat h_pre.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_a.trail_end.toNat h_a.cur_level.toNat vs_p'.values vs_p'.level vs_p'.reason
      vs_p'.trail := by rw [ha_cv, ha_te, ha_cl]; exact hpost.trail_inv
  have htrl_ok := BbTrailInv.to_analyzeTrailOk hbt_a hmrk_p' rfl
  have hseg_p := hpost.probe_seg_pres h_cur.trail_end.toNat hsav0_le (Nat.le_refl _) hnl_pos
    (hp_cv.symm ▸ hseg_pre)
  have hrsn_p : vs_p'.reason[(vs_p'.trail[h_cur.trail_end.toNat]?.getD 0#32).toNat / 2]?.getD
      0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    have ht := hpost.trl_prefix h_cur.trail_end.toNat hseg_pre.1
    have hl := hpost.lvl_rsn_prefix h_cur.trail_end.toNat hseg_pre.1
    rw [ht, hl.2]; exact hsav_rsn
  obtain ⟨hc0_lt, hc1_lt, _, hc1_ff, hent_c, idx0, hi0_ge, hi0_lt, hi0_eq⟩ := hpost.on_confl rfl
  have hc0_32 : c0.toNat = h_p.confl_lit0.toNat :=
    rh_trunc32 (Nat.le_of_lt (rh_lit_lt_2mv hc0_lt hok_pre.cur_vars_le)) hok_pre.max_vars_lt
  have hc1_32 : c1.toNat = h_p.confl_lit1.toNat :=
    rh_trunc32 (Nat.le_of_lt (rh_lit_lt_2mv hc1_lt hok_pre.cur_vars_le)) hok_pre.max_vars_lt
  have hc1_not_val : vs_p'.values[h_p.confl_lit1.toNat ^^^ 1]?.getD 0#8 = 1#8 :=
    (hpost.trail_inv.vals_neg_iff h_p.confl_lit1.toNat hc1_lt).mp hc1_ff
  have hidx1_ex :
      ((vs_p'.level[c1.toNat / 2]?.getD 0#32).toNat = 0 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [c1.toNat ^^^ 1])) ∨
      ∃ idx1 < h_a.trail_end.toNat,
        (vs_p'.trail[idx1]?.getD 0#32).toNat = c1.toNat ^^^ 1 := by
    have hnot_lt : h_p.confl_lit1.toNat ^^^ 1 < 2 * h_pre.cur_vars.toNat :=
      litNeg_lt_two_mul hc1_lt
    by_cases hv0 : vs0.values[h_p.confl_lit1.toNat ^^^ 1]?.getD 0#8 = 0#8
    · obtain ⟨idx1, _, hi1_lt, hi1_eq⟩ :=
        hpost.trail_inv.vals_true_new _ hnot_lt hv0 hc1_not_val
      exact Or.inr ⟨idx1, ha_te.symm ▸ hi1_lt, hc1_32.symm ▸ hi1_eq⟩
    · have hv1 : vs0.values[h_p.confl_lit1.toNat ^^^ 1]?.getD 0#8 = 1#8 := by
        rcases hpost.trail_inv.vals0_dom _ hnot_lt with h0d | h1d | hffd
        · exact absurd h0d hv0
        · exact h1d
        · have hpre_eq := hpost.trail_inv.vals_prefix _ hnot_lt hv0
          rw [hffd, hc1_not_val] at hpre_eq; cases hpre_eq
      have hlv0 := hpost.trail_inv.lvl_vals0_prefix _ hnot_lt hv1
      have hlv_z := hpost.trail_inv.vals0_lvl_zero _ hnot_lt hv1
      have hent1 := hpost.trail_inv.vals0_l0_entails _ hnot_lt hv1
      rw [nat_xor1_div2] at hlv0 hlv_z
      exact Or.inl ⟨by rw [hc1_32, hlv0.1]; exact hlv_z, by rw [hc1_32]; exact hent1⟩
  exact ⟨hrel_a,
    ⟨bbRoundHdrOk_to_analyze hok_a, htrl_ok, hsav0_le, ha_cl ▸ hnl_pos,
     by rw [ha_cv, ha_te, ha_cl]; exact hseg_p, hrsn_p, by rw [hc0_32, ha_cv]; exact hc0_lt,
     by rw [hc1_32, ha_cv]; exact hc1_lt, by rw [hc0_32, hc1_32]; exact hent_c,
     ⟨idx0, hi0_ge, ha_te.symm ▸ hi0_lt, hc0_32.symm ▸ hi0_eq⟩, hidx1_ex⟩⟩

public theorem bb_round_after_analyze_unwind {F_cur : List (List Nat)}
    {h0 h_cur h_pre h_p h_a : FullHdr} {vs0 vs vs_p vs_p' : ArrVals}
    {mrk_a : List (BitVec 8)} {vals_u : List (BitVec 8)} {uip : BitVec 32} {cand_n : Nat}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n) (hrel_a : BbRoundLoopHdrRel h0 h_a)
    (hrel_before : BbRoundLoopHdrRel h0 h_cur)
    (hok_before : BbRoundHdrOk h_cur vs) (hcl_le : h_cur.cur_level.toNat ≤ h0.max_vars.toNat)
    (hok_pre : BbRoundHdrOk h_pre vs_p)
    (hbt_before : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_cur.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_cur.trail_end.toNat h_cur.cur_level.toNat vs.values vs.level vs.reason vs.trail)
    (h_pre_eq : ∀ i < h_cur.trail_end.toNat, vs_p.trail[i]? = vs.trail[i]? ∧
      vs_p.level[(vs.trail[i]?.getD 0#32).toNat / 2]? =
        vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?)
    (hsav_lt_pre : h_cur.trail_end.toNat ≤ h_pre.trail_end.toNat)
    (hcl_pre : h_pre.cur_level.toNat = h_cur.cur_level.toNat + 1)
    (hp_cv_eq : h_pre.cur_vars = h0.cur_vars)
    (hvs_p_fl : vs_p.flags = vs.flags) (hvs_p_wv : vs_p.watch_vec = vs.watch_vec)
    (hvs_p_ws : vs_p.watch_stk = vs.watch_stk) (hvs_p_ws1 : vs_p.work_stk1 = vs.work_stk1)
    (hvs_p_ws2 : vs_p.work_stk2 = vs.work_stk2)
    (hpost_p : BbPropPost F_cur h_pre h_p vs_p vs_p' h_cur.trail_end.toNat
      h0.trail_end.toNat h_pre.cur_level.toNat vs0.values vs0.level vs0.reason vs0.trail false)
    (hpost_a : BbAnalyzePost F_cur h_a uip mrk_a)
    (ha_eq : h_a = h_p.set_res_sz h0.trail_end)
    (hu : BbUnwindValsEq h_cur.trail_end.toNat h_a.trail_end.toNat vs_p'.trail vs_p'.values
      vals_u) :
    let h_u := (h_a.set_trail_end h_cur.trail_end).set_cur_level h_cur.cur_level
    let vs_u := { vs_p' with mark := mrk_a, values := vals_u }
    BbRoundLoopHdrRel h0 h_u ∧ BbRoundHdrOk h_u vs_u ∧
    h_u.cur_level.toNat ≤ h0.max_vars.toNat ∧
    BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_u.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_u.trail_end.toNat h_u.cur_level.toNat vs_u.values vs_u.level vs_u.reason vs_u.trail ∧
    (∀ v < h0.max_vars.toNat, vs_u.mark[v]?.getD 0#8 = 0#8) ∧
    vs_u.watch_vec = vs.watch_vec ∧ vs_u.watch_stk = vs.watch_stk ∧
    vs_u.flags = vs.flags ∧ vs_u.work_stk1 = vs.work_stk1 ∧ vs_u.work_stk2 = vs.work_stk2 := by
  intro h_u vs_u
  have _ := hpre0.hdr_ok
  have hrel_u := hrel_a.set_trail_end_cur_level h_cur.trail_end h_cur.cur_level
  have hcfg_pu : h_p.CfgEq h_u := by dsimp only [h_u]; rw [ha_eq]; rfl
  have hm_a : h_a.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel_a.to_cfgEq
  have hu_mv : h_u.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel_u.to_cfgEq
  have hu_cv : h_u.cur_vars = h0.cur_vars := hrel_u.cur_vars
  have hu_te : h_u.trail_end.toNat ≤ h_u.cur_vars.toNat := by
    change h_cur.trail_end.toNat ≤ h_u.cur_vars.toNat
    rw [hu_cv, ← hrel_before.cur_vars]; exact hok_before.trail_end_le
  have hp_cv : h_p.cur_vars = h_pre.cur_vars := by
    rcases hpost_p.hdr_eq with ⟨_, _, _, _, _, rfl⟩; rfl
  have h_u_base := bb_round_hdrOk_of_prop hok_pre hpost_p hcfg_pu (by rw [hu_cv, hp_cv, hp_cv_eq])
    (by have ha_wl : h_a.wlen = h_p.wlen := by rw [ha_eq]; rfl
        rw [hrel_u.wlen, ← hrel_a.wlen, ha_wl]) hu_te
  rcases hpost_p.arrs_eq with ⟨_, _, _, _, hvs_eq⟩
  have hvals_p := hpost_p.hdr_ok.arrs_ok .values (by decide)
  have hp_mv : h_p.max_vars = h0.max_vars :=
    (show h_p.max_vars = h_a.max_vars by rw [ha_eq]; rfl).trans hm_a
  have hok_u : BbRoundHdrOk h_u vs_u := by
    have h1 := arrLensOk_set h_u_base.arrs_ok (a := .mark) mrk_a
      (by change mrk_a.length = h_u.max_vars.toNat; rw [hpost_a.mrk_len, hm_a, hu_mv])
    have h2 := arrLensOk_set h1 (a := .values) vals_u (by
      change vals_u.length = 2 * h_u.max_vars.toNat
      rw [hu.1]; change vs_p'.values.length = 2 * h_p.max_vars.toNat at hvals_p
      rw [hvals_p, hp_mv, hu_mv])
    exact { h_u_base with arrs_ok := h2 }
  have ha_te : h_a.trail_end.toNat = h_p.trail_end.toNat := by rw [ha_eq]; rfl
  have hbt_unw : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_pre.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_u.trail_end.toNat h_u.cur_level.toNat vs_u.values vs_u.level vs_u.reason vs_u.trail := by
    have hu' : BbUnwindValsEq h_cur.trail_end.toNat h_p.trail_end.toNat vs_p'.trail vs_p'.values
        vals_u := ha_te ▸ hu
    have hbt_p : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_pre.cur_level.toNat
        vs0.values vs0.level vs0.reason vs0.trail
        h_p.trail_end.toNat h_pre.cur_level.toNat vs_p'.values vs_p'.level vs_p'.reason
        vs_p'.trail := hp_cv_eq ▸ hpost_p.trail_inv
    exact BbTrailInv.unwind_valsEq hbt_p hbt_before.saved0_le
      (Nat.le_trans hsav_lt_pre hpost_p.te_mono) (hcl_pre.symm ▸ Nat.le_succ _) hu'
  have hbt_u := BbTrailInv.tighten_max hbt_unw (Nat.le_refl _) (fun i hi => by
    change i < h_cur.trail_end.toNat at hi
    have hlt_pre : i < h_pre.trail_end.toNat := Nat.lt_of_lt_of_le hi hsav_lt_pre
    have hti : vs_u.trail[i]? = vs.trail[i]? := by
      change vs_p'.trail[i]? = vs.trail[i]?
      rw [hpost_p.trl_prefix i hlt_pre, (h_pre_eq i hi).1]
    have hli : vs_u.level[(vs_u.trail[i]?.getD 0#32).toNat / 2]? =
        vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]? := by
      rw [hti]; change vs_p'.level[(vs.trail[i]?.getD 0#32).toNat / 2]? = _
      have hl_p := (hpost_p.lvl_rsn_prefix i hlt_pre).1
      rw [(h_pre_eq i hi).1] at hl_p; exact hl_p.trans (h_pre_eq i hi).2
    rw [hli]; exact hbt_before.lvl_le_max i hi)
  exact ⟨hrel_u, hok_u, hcl_le, hbt_u, fun v hv => hpost_a.mrk_zero v (hm_a.symm ▸ hv),
    by change vs_p'.watch_vec = vs.watch_vec; rw [hvs_eq, hvs_p_wv],
    by change vs_p'.watch_stk = vs.watch_stk; rw [hvs_eq, hvs_p_ws],
    by change vs_p'.flags = vs.flags; rw [hvs_eq, hvs_p_fl],
    by change vs_p'.work_stk1 = vs.work_stk1; rw [hvs_eq, hvs_p_ws1],
    by change vs_p'.work_stk2 = vs.work_stk2; rw [hvs_eq, hvs_p_ws2]⟩

public theorem bb_round_uip_ff_inv {F_cur : List (List Nat)} {h0 h_u : FullHdr}
    {vs0 vs_u : ArrVals} {hp : BitVec 64} {cand_n : Nat} {R : Mem 64 → Prop} {m' : Mem 64}
    {ucnt keep ci : BitVec 64} {probe : BitVec 32}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n) (hrel_u : BbRoundLoopHdrRel h0 h_u)
    (hok_u : BbRoundHdrOk h_u vs_u) (hcl_le : h_u.cur_level.toNat ≤ h0.max_vars.toNat)
    (hbt_u : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_u.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_u.trail_end.toNat h_u.cur_level.toNat vs_u.values vs_u.level vs_u.reason vs_u.trail)
    (hmrk_u : ∀ v < h0.max_vars.toNat, vs_u.mark[v]?.getD 0#8 = 0#8)
    (hwv : vs_u.watch_vec = vs0.watch_vec) (hws : vs_u.watch_stk = vs0.watch_stk)
    (hkp_le : keep.toNat ≤ ci.toNat) (hci_lt : ci.toNat < cand_n)
    (huc_le : ucnt.toNat ≤ 2 * h0.cur_vars.toNat)
    (hkp_lt : ∀ i < keep.toNat, (vs_u.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hrem_lt : ∀ i, ci.toNat ≤ i → i < cand_n →
      (vs_u.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (huc_ok : ∀ i < ucnt.toNat,
      (vs_u.work_stk2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs_u.work_stk2[i]?.getD 0#32).toNat]))
    (hpr : probe.toNat < 2 * h0.cur_vars.toNat)
    (hm'' : (Eq (h_u.At hp) ⋆
      ArrSet h_u bbRoundArrs { vs_u with work_stk1 := vs_u.work_stk1.set keep.toNat probe } ⋆
      R) m') :
    BbRoundLoopInv F_cur h0 vs0 hp cand_n R
      (ucnt, keep + 1#64, ci + 1#64, h_u,
        { vs_u with work_stk1 := vs_u.work_stk1.set keep.toNat probe }) m' := by
  have hcn_mv : cand_n ≤ 2 * h0.max_vars.toNat :=
    Nat.le_trans hpre0.cand_le (Nat.mul_le_mul_left 2 hpre0.hdr_ok.cur_vars_le)
  have hws1_len : vs_u.work_stk1.length = 2 * h_u.max_vars.toNat :=
    hok_u.arrs_ok .work_stk1 (by decide)
  have hmv_eq : h_u.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel_u.to_cfgEq
  have hkp_lt_cn : keep.toNat < cand_n := Nat.lt_of_le_of_lt hkp_le hci_lt
  have hkp1 : (keep + 1#64).toNat = keep.toNat + 1 :=
    rh_add1_64 hkp_lt_cn hcn_mv hpre0.hdr_ok.max_vars_lt
  have hci1 : (ci + 1#64).toNat = ci.toNat + 1 :=
    rh_add1_64 hci_lt hcn_mv hpre0.hdr_ok.max_vars_lt
  have hkp_ws1 : keep.toNat < vs_u.work_stk1.length := by
    rw [hws1_len, hmv_eq]; exact Nat.lt_of_lt_of_le hkp_lt_cn hcn_mv
  obtain ⟨hk1, hk2⟩ := bb_round_ws1_keep hkp_ws1 hkp_le hpr hkp_lt hrem_lt
  exact ⟨hrel_u, bb_round_arr_set_ws1 _ (by rw [List.length_set, hws1_len]) hok_u, hcl_le, hbt_u,
    hmrk_u, hwv, hws, hkp1 ▸ hci1 ▸ Nat.succ_le_succ hkp_le, hci1 ▸ Nat.succ_le_of_lt hci_lt,
    huc_le, hkp1 ▸ hk1, hci1 ▸ hk2, huc_ok, hm''⟩

public theorem bb_round_uip_assign_ok {F_cur : List (List Nat)} {h0 h_u : FullHdr}
    {vs0 vs_u : ArrVals} {cand_n : Nat} (hpre0 : BbRoundPre F_cur h0 vs0 cand_n)
    (hrel_u : BbRoundLoopHdrRel h0 h_u) (hok_u : BbRoundHdrOk h_u vs_u)
    (hcl_le : h_u.cur_level.toNat ≤ h0.max_vars.toNat)
    (hbt_u : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_u.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_u.trail_end.toNat h_u.cur_level.toNat vs_u.values vs_u.level vs_u.reason vs_u.trail)
    (hwv_eq : vs_u.watch_vec = vs0.watch_vec) (hws_eq : vs_u.watch_stk = vs0.watch_stk)
    {not_uip : BitVec 32} (hnui_lt : not_uip.toNat < 2 * h0.cur_vars.toNat)
    (hnui_val : vs_u.values[not_uip.toNat]?.getD 0#8 = 0#8)
    (hnui_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [not_uip.toNat])) :
    let te := h_u.trail_end
    let h_pre2 := h_u.set_trail_end (te + 1#64)
    let vals_p2 := (vs_u.values.set not_uip.toNat 1#8).set (not_uip.toNat ^^^ 1) 0xFF#8
    let lvl_p2 := vs_u.level.set (not_uip.toNat / 2) (h_u.cur_level.truncate 32)
    let rsns_p2 := vs_u.reason.set (not_uip.toNat / 2) 0xFFFFFFFF#32
    let trl_p2 := vs_u.trail.set te.toNat not_uip
    let vs_p2 :=
      { vs_u with values := vals_p2, level := lvl_p2, reason := rsns_p2, trail := trl_p2 }
    te.toNat < h0.cur_vars.toNat ∧ te.toNat < h_u.max_vars.toNat ∧
    (te + 1#64).toNat = te.toNat + 1 ∧ te.toNat < vs_u.trail.length ∧
    BbRoundLoopHdrRel h0 h_pre2 ∧ BbRoundHdrOk h_pre2 vs_p2 ∧
    BbPropPre F_cur h_pre2 vs_p2 te.toNat h0.trail_end.toNat h_u.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail := by
  intro te h_pre2 vals_p2 lvl_p2 rsns_p2 trl_p2 vs_p2
  have hmx := hpre0.hdr_ok.max_vars_lt; have hcv := hpre0.hdr_ok.cur_vars_le
  have hcv_eq := hrel_u.cur_vars
  have hmv_eq : h_u.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel_u.to_cfgEq
  have hte_lt : h_u.trail_end.toNat < h0.cur_vars.toNat :=
    bb_round_te_lt_of_unassigned hbt_u hnui_lt hnui_val
  have hte_mv : te.toNat < h0.max_vars.toNat := Nat.lt_of_lt_of_le hte_lt hcv
  have hte1 : (te + 1#64).toNat = te.toNat + 1 := rh_add1_64_le (Nat.le_of_lt hte_mv) hmx
  have hcl32 : (h_u.cur_level.truncate 32).toNat = h_u.cur_level.toNat :=
    rh_trunc32 (Nat.le_trans hcl_le (Nat.le_mul_of_pos_left _ (by decide))) hmx
  have hvals_len : vs_u.values.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hok_u.arrs_ok .values (by decide)
  have hlvl_len : vs_u.level.length = h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hok_u.arrs_ok .level (by decide)
  have hrsns_len : vs_u.reason.length = h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hok_u.arrs_ok .reason (by decide)
  have htrl_len : vs_u.trail.length = h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hok_u.arrs_ok .trail (by decide)
  have hte_lt_trl : te.toNat < vs_u.trail.length := htrl_len.symm ▸ hte_mv
  have hbt2 : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_u.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      (te.toNat + 1) h_u.cur_level.toNat vals_p2 lvl_p2 rsns_p2 trl_p2 :=
    BbTrailInv.push hbt_u (Nat.le_refl _) hnui_lt hnui_val
      (hvals_len.symm ▸ Nat.mul_le_mul_left 2 hcv) (hlvl_len.symm ▸ hcv) hte_lt_trl
      (hcl32 ▸ Nat.le_refl _) (Nat.le_refl _) (fun _ => hnui_ent)
  have hcfg_p2 : h_u.CfgEq h_pre2 := rfl
  have hp2_mv : h_pre2.max_vars = h0.max_vars :=
    congrArg FullHdrCfg.max_vars (hrel_u.to_cfgEq.trans hcfg_p2)
  have hok_p2 : BbRoundHdrOk h_pre2 vs_p2 := by
    have h1 := bbRoundHdrOk_congr hcfg_p2 rfl rfl (by
      change (te + 1#64).toNat ≤ h_u.cur_vars.toNat
      rw [hte1, hcv_eq]; exact Nat.succ_le_of_lt hte_lt) hok_u
    have hok1 := arrLensOk_set h1.arrs_ok (a := .values) vals_p2
      (by change vals_p2.length = 2 * h_pre2.max_vars.toNat
          rw [List.length_set, List.length_set, hvals_len, hp2_mv])
    have hok2 := arrLensOk_set hok1 (a := .level) lvl_p2
      (by change lvl_p2.length = h_pre2.max_vars.toNat; rw [List.length_set, hlvl_len, hp2_mv])
    have hok3 := arrLensOk_set hok2 (a := .reason) rsns_p2
      (by change rsns_p2.length = h_pre2.max_vars.toNat; rw [List.length_set, hrsns_len, hp2_mv])
    have hok4 := arrLensOk_set hok3 (a := .trail) trl_p2
      (by change trl_p2.length = h_pre2.max_vars.toNat; rw [List.length_set, htrl_len, hp2_mv])
    exact { h1 with arrs_ok := hok4 }
  have hwat_p2 : BbWatchesOk F_cur h_pre2.cur_vars.toNat h_pre2.wlen.toNat
      vs_p2.watch_vec vs_p2.watch_stk := by
    have hcv2 : h_pre2.cur_vars = h0.cur_vars := hcv_eq
    have hw2 : h_pre2.wlen = h0.wlen := hrel_u.wlen
    rw [hcv2, hw2]; exact hwv_eq ▸ hws_eq ▸ hpre0.watches_ok
  have hp2_cv : h_pre2.cur_vars = h0.cur_vars := hcv_eq
  have hp2_te : h_pre2.trail_end.toNat = te.toNat + 1 := hte1
  have hp2_cl : h_pre2.cur_level.toNat = h_u.cur_level.toNat := rfl
  have hprop_pre2 : BbPropPre F_cur h_pre2 vs_p2 te.toNat h0.trail_end.toNat h_u.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail := by
    refine ⟨bbRoundHdrOk_to_prop hok_p2,
      by rw [hp2_cv, hp2_te, hp2_cl]; exact hbt2,
      hwat_p2, hbt_u.saved0_le, hp2_te.symm ▸ Nat.le_succ _, ?_⟩
    by_cases h0_cl : h_u.cur_level.toNat = 0
    · left
      refine ⟨hp2_cl.trans h0_cl, fun i hi1 hi2 => ?_⟩
      rw [hp2_te] at hi2
      obtain rfl : i = te.toNat := Nat.le_antisymm (Nat.le_of_lt_succ hi2) hi1
      change (lvl_p2[(trl_p2[te.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0
      dsimp only [trl_p2, lvl_p2]
      rw [List.getElem?_set_self hte_lt_trl, Option.getD_some,
        List.getElem?_set_self (hlvl_len.symm ▸ rh_lit_div2_lt hnui_lt hcv),
        Option.getD_some, hcl32, h0_cl]
    · right
      exact ⟨hp2_cl.symm ▸ Nat.pos_of_ne_zero h0_cl, by rw [hp2_cl, hp2_mv]; exact hcl_le⟩
  exact ⟨hte_lt, hmv_eq.symm ▸ hte_mv, hte1, hte_lt_trl, hrel_u.set_trail_end (te + 1#64),
    hok_p2, hprop_pre2⟩

public theorem bb_round_uip_prop_true_inv {F_cur : List (List Nat)} {h0 h_u h_pre2 h_p2 : FullHdr}
    {vs0 vs_u vs_p2 vs_p2' : ArrVals} {hp : BitVec 64} {cand_n : Nat} {R : Mem 64 → Prop}
    {m' : Mem 64} {ucnt' keep ci : BitVec 64}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n) (hrel_pre2 : BbRoundLoopHdrRel h0 h_pre2)
    (hok_pre2 : BbRoundHdrOk h_pre2 vs_p2) (hcl_le : h_u.cur_level.toNat ≤ h0.max_vars.toNat)
    (hcl_p2 : h_pre2.cur_level = h_u.cur_level)
    (hmrk : ∀ v < h0.max_vars.toNat, vs_u.mark[v]?.getD 0#8 = 0#8)
    (hwv : vs_u.watch_vec = vs0.watch_vec) (hws : vs_u.watch_stk = vs0.watch_stk)
    (hkp_le : keep.toNat ≤ ci.toNat) (hci_lt : ci.toNat < cand_n)
    (huc_le : ucnt'.toNat ≤ 2 * h0.cur_vars.toNat)
    (hkp_lt : ∀ i < keep.toNat, (vs_u.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hrem_lt : ∀ i, ci.toNat ≤ i → i < cand_n →
      (vs_u.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (huc_ok : ∀ i < ucnt'.toNat,
      (vs_u.work_stk2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs_u.work_stk2[i]?.getD 0#32).toNat]))
    (_hvs_fl : vs_p2.flags = vs_u.flags) (hvs_mrk : vs_p2.mark = vs_u.mark)
    (hvs_wv : vs_p2.watch_vec = vs_u.watch_vec) (hvs_ws : vs_p2.watch_stk = vs_u.watch_stk)
    (hvs_ws1 : vs_p2.work_stk1 = vs_u.work_stk1) (hvs_ws2 : vs_p2.work_stk2 = vs_u.work_stk2)
    (hpost2 : BbPropPost F_cur h_pre2 h_p2 vs_p2 vs_p2' h_u.trail_end.toNat
      h0.trail_end.toNat h_u.cur_level.toNat vs0.values vs0.level vs0.reason vs0.trail true)
    (hm'' : (Eq (h_p2.At hp) ⋆ ArrSet h_p2 bbRoundArrs vs_p2' ⋆ R) m') :
    BbRoundLoopInv F_cur h0 vs0 hp cand_n R (ucnt', keep, ci + 1#64, h_p2, vs_p2') m' := by
  have hci1 : (ci + 1#64).toNat = ci.toNat + 1 :=
    rh_add1_64 hci_lt (Nat.le_trans hpre0.cand_le (Nat.mul_le_mul_left 2 hpre0.hdr_ok.cur_vars_le))
      hpre0.hdr_ok.max_vars_lt
  have hrel_p2 := hrel_pre2.of_prop hpost2.hdr_eq
  have hp2_cl : h_p2.cur_level = h_u.cur_level := by
    rw [← hcl_p2]; rcases hpost2.hdr_eq with ⟨_, _, _, _, _, rfl⟩; rfl
  have hp2_cv : h_p2.cur_vars = h_pre2.cur_vars := by
    rcases hpost2.hdr_eq with ⟨_, _, _, _, _, rfl⟩; rfl
  rcases hpost2.arrs_eq with ⟨_, _, _, _, hvs_eq⟩
  have hok_p2 := bb_round_hdrOk_of_prop hok_pre2 hpost2 rfl rfl rfl (by
    rw [hp2_cv]; exact BbTrailInv.te_le_cur_vars (hcl_p2 ▸ hpost2.trail_inv))
  have hbt_p2 : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_p2.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_p2.trail_end.toNat h_p2.cur_level.toNat vs_p2'.values vs_p2'.level vs_p2'.reason
      vs_p2'.trail := by
    have hbt2 := hpost2.trail_inv; rw [hrel_pre2.cur_vars, hcl_p2, ← hp2_cl] at hbt2; exact hbt2
  exact ⟨hrel_p2, hok_p2, hp2_cl ▸ hcl_le, hbt_p2,
    by rw [hvs_eq]; exact hvs_mrk ▸ hmrk, by rw [hvs_eq]; exact hvs_wv.trans hwv,
    by rw [hvs_eq]; exact hvs_ws.trans hws, hci1 ▸ Nat.le_succ_of_le hkp_le,
    hci1 ▸ Nat.succ_le_of_lt hci_lt, huc_le, by rw [hvs_eq]; exact hvs_ws1 ▸ hkp_lt,
    by rw [hvs_eq, hci1]; exact hvs_ws1 ▸ bb_round_ws1_skip hrem_lt,
    by rw [hvs_eq]; exact hvs_ws2 ▸ huc_ok, hm''⟩

/-! ## 2. Factored Filter & Tail Sub-Expressions (`bbRoundFilterExpr`, `bbRoundTailExpr`) -/

@[expose] public noncomputable def bbRoundFilterExpr {V : Ty → Type} {L : List Ty → Type}
    (vals fl cands keep : V i64) (Jout : L [i64]) : Expr V L [i64] :=
  Expr.group (sig := [[i64, i64]])
    (fun Js_1 => Blocks.cons (fun pf =>
      Expr.let_ (op2 (.cmp .ult i64 .bool (by decide)) (Arg.var pf.1) (Arg.var keep))
        fun p_16 =>
      Expr.jnz (Arg.var p_16.1)
        (Expr.let_ (op2 (.mul i64) (Arg.var pf.1) (Arg.imm 4)) fun p_17 =>
         Expr.let_ (op2 (.add i64) (Arg.var cands) (Arg.var p_17.1)) fun p_18 =>
         Expr.load i32 (Arg.var p_18.1) fun ld =>
         Expr.let_ (op2 (.add i64) (Arg.var pf.1) (Arg.imm 1)) fun p_19 =>
         Expr.group (sig := [[i64]])
           (fun _ => Blocks.cons (fun p =>
             Expr.jump Js_1.1 (Arg.var p_19.1, Arg.var p.1, ())) Blocks.nil)
           fun Js =>
         Expr.let_ (op1 (.zext 32 64) (Arg.var ld)) fun p_20 =>
         Expr.let_ (op2 (.add i64) (Arg.var vals) (Arg.var p_20.1)) fun p_21 =>
         Expr.load i8 (Arg.var p_21.1) fun ld_9 =>
         Expr.let_ (op1 (.trunc 32 8) (Arg.imm 0)) fun p_22 =>
         Expr.let_ (op1 (.sext 8 32) (Arg.var ld_9)) fun p_23 =>
         Expr.let_ (op1 (.sext 8 32) (Arg.var p_22.1)) fun p_24 =>
         Expr.let_ (op2 (.cmp .sgt i32 .bool (by decide)) (Arg.var p_23.1) (Arg.var p_24.1))
           fun p_25 =>
         Expr.jnz (Arg.var p_25.1)
           (Expr.let_ (op2 (.lshr i32) (Arg.var ld) (Arg.imm 1)) fun p_26 =>
            Expr.let_ (op1 (.zext 32 64) (Arg.var p_26.1)) fun p_27 =>
            Expr.let_ (op2 (.mul i64) (Arg.var p_27.1) (Arg.imm 4)) fun p_28 =>
            Expr.let_ (op2 (.add i64) (Arg.var fl) (Arg.var p_28.1)) fun p_29 =>
            Expr.let_ (op1 (.zext 32 64) (Arg.var p_26.1)) fun p_30 =>
            Expr.let_ (op2 (.mul i64) (Arg.var p_30.1) (Arg.imm 4)) fun p_31 =>
            Expr.let_ (op2 (.add i64) (Arg.var fl) (Arg.var p_31.1)) fun p_32 =>
            Expr.load i32 (Arg.var p_32.1) fun ld_10 =>
            Expr.group (sig := [[i32]])
              (fun _ => Blocks.cons (fun p_33 =>
                Expr.let_ (op1 (.not i32) (Arg.var p_33.1)) fun p_34 =>
                Expr.let_ (op2 (.and i32) (Arg.var ld_10) (Arg.var p_34.1)) fun p_35 =>
                Expr.store (Arg.var p_35.1) (Arg.var p_29.1)
                  (Expr.jump Js.1 (Arg.var pf.2.1, ()))) Blocks.nil)
              fun Js_2 =>
            Expr.let_ (op2 (.and i32) (Arg.var ld) (Arg.imm 1)) fun p1 =>
            Expr.let_ (op2 (.cmp .ne i32 .bool (by decide)) (Arg.var p1.1) (Arg.imm 0)) fun p2 =>
            Expr.jnz (Arg.var p2.1) (Expr.jump Js_2.1 (Arg.imm 256, ()))
              (Expr.jump Js_2.1 (Arg.imm 128, ())))
           (Expr.let_ (op2 (.mul i64) (Arg.var pf.2.1) (Arg.imm 4)) fun p_26 =>
            Expr.let_ (op2 (.add i64) (Arg.var cands) (Arg.var p_26.1)) fun p_27 =>
            Expr.store (Arg.var ld) (Arg.var p_27.1)
              (Expr.let_ (op2 (.add i64) (Arg.var pf.2.1) (Arg.imm 1)) fun p3 =>
               Expr.jump Js.1 (Arg.var p3.1, ()))))
        (Expr.jump Jout (Arg.var pf.2.1, ()))) Blocks.nil)
    fun Js => Expr.jump Js.1 (Arg.imm 0, Arg.imm 0, ())

private def BbRoundFilterInv (h_f : FullHdr) (vs_f : ArrVals) (cur_vars : Nat) (kt : BitVec 64)
    (hp : BitVec 64) (R : Mem 64 → Prop)
    (st : BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32)) (mk : Mem 64) : Prop :=
  st.1.toNat ≤ kt.toNat ∧ st.2.1.toNat ≤ st.1.toNat ∧
  st.2.2.1.length = h_f.max_vars.toNat ∧ st.2.2.2.length = 2 * h_f.max_vars.toNat ∧
  (∀ i < st.2.1.toNat, (st.2.2.2[i]?.getD 0#32).toNat < 2 * cur_vars) ∧
  (∀ i, st.1.toNat ≤ i → i < kt.toNat → (st.2.2.2[i]?.getD 0#32).toNat < 2 * cur_vars) ∧
  (Eq (h_f.At hp) ⋆ ArrSet h_f bbRoundArrs { vs_f with flags := st.2.2.1, work_stk1 := st.2.2.2 } ⋆
    R) mk

private theorem bb_round_filter_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h_f : FullHdr} {vs_f : ArrVals} {cur_vars : Nat} {kt hp : BitVec 64} {R : Mem 64 → Prop}
    {mf : Mem 64} (hmx : h_f.max_vars.toNat < 2 * dimacsBound)
    (hcv : h_f.cur_vars.toNat ≤ h_f.max_vars.toNat) (hcv_eq : h_f.cur_vars.toNat = cur_vars)
    (hvals_len : vs_f.values.length = 2 * h_f.max_vars.toNat)
    (hfl_len : vs_f.flags.length = h_f.max_vars.toNat)
    (hws1_len : vs_f.work_stk1.length = 2 * h_f.max_vars.toNat)
    (hkt_le : kt.toNat ≤ 2 * cur_vars)
    (hkt_lt : ∀ i < kt.toNat, (vs_f.work_stk1[i]?.getD 0#32).toNat < 2 * cur_vars)
    (hmf : (Eq (h_f.At hp) ⋆ ArrSet h_f bbRoundArrs vs_f ⋆ R) mf)
    (Jout : Cont [i64])
    (hJout : ∀ (kp' : BitVec 64) (fl' ws1' : List (BitVec 32)) (mk' : Mem 64),
      fl'.length = h_f.max_vars.toNat → ws1'.length = 2 * h_f.max_vars.toNat →
      kp'.toNat ≤ 2 * cur_vars →
      (∀ i < kp'.toNat, (ws1'[i]?.getD 0#32).toNat < 2 * cur_vars) →
      (Eq (h_f.At hp) ⋆ ArrSet h_f bbRoundArrs { vs_f with flags := fl', work_stk1 := ws1' } ⋆
        R) mk' → Jout (kp', ()) mk') :
    wp Γ Q X (bbRoundFilterExpr h_f.values h_f.flags h_f.work_stk1 kt Jout) mf := by
  have hcv' : cur_vars ≤ h_f.max_vars.toNat := hcv_eq ▸ hcv
  have hkt_mv : kt.toNat ≤ 2 * h_f.max_vars.toNat :=
    Nat.le_trans hkt_le (Nat.mul_le_mul_left 2 hcv')
  unfold bbRoundFilterExpr
  refine wp_while_state (fun st : BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32) =>
      (st.1, st.2.1, ())) (fun st => kt.toNat - st.1.toNat)
    (BbRoundFilterInv h_f vs_f cur_vars kt hp R)
    (fun _ hJf => head_wp_jump rfl rfl <| hJf (0#64, 0#64, vs_f.flags, vs_f.work_stk1) mf
      ⟨Nat.zero_le _, Nat.le_refl _, hfl_len, hws1_len, fun _ h => absurd h (Nat.not_lt_zero _),
       fun i _ hi => hkt_lt i hi, hmf⟩) ?_
  rintro Jf ⟨fk, fo, fl', ws1'⟩ mk ⟨hfk_le, hfo_le, hfl', hws1', hfo_lt, hfk_rem, hmk⟩ ihf
  rw [Blocks.get_here]
  refine rh_jnz_ult (fun hfk_lt => ?_) fun hnf =>
    head_wp_jump rfl rfl <| hJout fo fl' ws1' mk hfl' hws1'
      (Nat.le_trans hfo_le (Nat.le_trans hfk_le hkt_le)) hfo_lt hmk
  have hfo_lt_kt : fo.toNat < kt.toNat := Nat.lt_of_le_of_lt hfo_le hfk_lt
  have hfk1 : (fk + 1#64).toNat = fk.toNat + 1 := rh_add1_64 hfk_lt hkt_mv hmx
  have hfo1 : (fo + 1#64).toNat = fo.toNat + 1 := rh_add1_64 hfo_lt_kt hkt_mv hmx
  have hfk_ws1 : fk.toNat < ws1'.length := hws1'.symm ▸ Nat.lt_of_lt_of_le hfk_lt hkt_mv
  have hfo_ws1 : fo.toNat < ws1'.length := hws1'.symm ▸ Nat.lt_of_lt_of_le hfo_lt_kt hkt_mv
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (rh_addr_u64 h_f.work_stk1 rfl) hfk_ws1 (rh_mem_ws1 hmk) <|
    head_wp_add rfl rfl ?_
  let rem := ws1'[fk.toNat]'hfk_ws1
  have hrem_b : rem.toNat < 2 * cur_vars := by
    dsimp only [rem]; rw [rh_getElem_getD (d := 0#32) hfk_ws1]
    exact hfk_rem fk.toNat (Nat.le_refl _) hfk_lt
  have hrem_val : rem.toNat < vs_f.values.length := hvals_len.symm ▸ rh_lit_lt_2mv hrem_b hcv'
  have hrem_fl : rem.toNat / 2 < fl'.length := hfl'.symm ▸ rh_lit_div2_lt hrem_b hcv'
  refine wp_join_state1 (fun st : BitVec 64 => st) (fun fo' mn =>
      ∃ fl'' ws1'' : List (BitVec 32),
        (Eq (h_f.At hp) ⋆
          ArrSet h_f bbRoundArrs { vs_f with flags := fl'', work_stk1 := ws1'' } ⋆ R) mn ∧
        fl''.length = h_f.max_vars.toNat ∧ ws1''.length = 2 * h_f.max_vars.toNat ∧
        fo'.toNat ≤ fk.toNat + 1 ∧
        (∀ i < fo'.toNat, (ws1''[i]?.getD 0#32).toNat < 2 * cur_vars) ∧
        (∀ i, fk.toNat + 1 ≤ i → i < kt.toNat → (ws1''[i]?.getD 0#32).toNat < 2 * cur_vars))
    (fun _ fo' mn ⟨fl'', ws1'', hmn, hfl'', hws1'', hfo', hfo_lt', hrem'⟩ => by
      rw [Blocks.get_here]
      exact head_wp_jump rfl rfl <| ihf (fk + 1#64, fo', fl'', ws1'') mn
        (hfk1 ▸ rh_sub_succ hfk_lt)
        ⟨hfk1 ▸ Nat.succ_le_of_lt hfk_lt, hfk1 ▸ hfo', hfl'', hws1'', hfo_lt', hfk1 ▸ hrem', hmn⟩)
    ?_
  intro Jn hJn
  refine rh_op1_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (rh_addr_u8 h_f.values rem) hrem_val (rh_mem_vals hmk) <|
    rh_sgt0_jnz (fun _ => ?_) fun _ => ?_
  · refine head_wp_lshr_imm rfl (by decide) <| rh_op1_zext rfl (by decide) <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <| rh_op1_zext rfl (by decide) <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      wp_load_array (t := i32) (by decide) (rh_addr_u32 h_f.flags (bv32_shr1_toNat rem)) hrem_fl
        (rh_mem_fl hmk) ?_
    refine wp_join_state_pure (fun b : BitVec 32 => (b, ())) (fun b => b = 128#32 ∨ b = 256#32)
      (fun _ mask _ => by
        rw [Blocks.get_here]
        exact rh_op1_not rfl <| head_wp_and rfl rfl <|
          wp_store_array (t := i32) (by decide) (rh_addr_u32 h_f.flags (bv32_shr1_toNat rem))
            hrem_fl (rh_mem_fl hmk) fun m1 hm1 => head_wp_jump rfl rfl <| hJn fo m1
            ⟨_, ws1', rh_mem_fl_inv hm1, by rw [List.length_set, hfl'], hws1',
             Nat.le_succ_of_le hfo_le, hfo_lt, bb_round_ws1_skip hfk_rem⟩)
      (fun _ hJm => head_wp_and rfl rfl <|
        rh_jnz_ne (fun _ => head_wp_jump rfl rfl (hJm 256#32 (Or.inr rfl)))
          (fun _ => head_wp_jump rfl rfl (hJm 128#32 (Or.inl rfl))))
  · obtain ⟨h1, h2⟩ := bb_round_ws1_keep hfo_ws1 hfo_le hrem_b hfo_lt hfk_rem
    exact head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      wp_store_array (t := i32) (by decide) (rh_addr_u64 h_f.work_stk1 rfl) hfo_ws1
        (rh_mem_ws1 hmk) fun m1 hm1 => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hJn (fo + 1#64) m1 ⟨fl', ws1'.set fo.toNat rem, rh_mem_ws1_inv hm1, hfl',
          by rw [List.length_set, hws1'], hfo1 ▸ Nat.succ_le_succ hfo_le, hfo1 ▸ h1, h2⟩

@[expose] public noncomputable def bbRoundTailExpr {V : Ty → Type} {L : List Ty → Type}
    (hp cand_n saved0 vals fl cands : V i64)
    (ucnt keep ci : V i64) (incons : V Ty.bool) : Expr V L [i64] :=
  Expr.group (sig := [[i64, i64]])
    (fun Js => Blocks.cons (fun p_8 =>
      Expr.let_ (op2 (.cmp .ult i64 .bool (by decide)) (Arg.var p_8.2.1) (Arg.var cand_n))
        fun p_9 =>
      Expr.jnz (Arg.var p_9.1)
        (Expr.let_ (op2 (.mul i64) (Arg.var p_8.1) (Arg.imm 4)) fun p =>
         Expr.let_ (op2 (.add i64) (Arg.var cands) (Arg.var p.1)) fun p =>
         Expr.let_ (op2 (.mul i64) (Arg.var p_8.2.1) (Arg.imm 4)) fun p_10 =>
         Expr.let_ (op2 (.add i64) (Arg.var cands) (Arg.var p_10.1)) fun p_11 =>
         Expr.load i32 (Arg.var p_11.1) fun ld =>
         Expr.store (Arg.var ld) (Arg.var p.1)
           (Expr.let_ (op2 (.add i64) (Arg.var p_8.1) (Arg.imm 1)) fun p =>
            Expr.let_ (op2 (.add i64) (Arg.var p_8.2.1) (Arg.imm 1)) fun p_12 =>
            Expr.jump Js.1 (Arg.var p.1, Arg.var p_12.1, ())))
        (Expr.group (sig := [[i64]])
          (fun _ => Blocks.cons (fun p_11 =>
            Expr.call (as := [i64, i64, i64]) (bs := []) "kissat_backbone_backtrack"
              (Arg.var hp, Arg.var saved0, Arg.imm 0, ()) fun _ =>
            Expr.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun p_12 =>
                Expr.let_ (op2 (.or i64) (Arg.var ucnt) (Arg.var p_12.1)) fun p =>
                Expr.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 1144)) fun p_13 =>
                Expr.store (Arg.var p.1) (Arg.var p_13.1)
                  (Expr.ret (Arg.var p_11.1, ()))) Blocks.nil)
              fun Js => Expr.jnz (Arg.var incons)
                (Expr.jump Js.1 (Arg.imm 9223372036854775808, ()))
                (Expr.jump Js.1 (Arg.imm 0, ()))) Blocks.nil)
          fun Js => Expr.jnz (Arg.var incons) (Expr.jump Js.1 (Arg.var p_8.1, ()))
            (bbRoundFilterExpr vals fl cands p_8.1 Js.1))) Blocks.nil)
    fun Js => Expr.jump Js.1 (Arg.var keep, Arg.var ci, ())

private def BbRoundTailInv (h0 h_cur : FullHdr) (vs : ArrVals) (F : BackboneExtraFrame)
    (hp cand_n : BitVec 64) (R : Mem 64 → Prop)
    (st : BitVec 64 × BitVec 64 × List (BitVec 32)) (mt : Mem 64) : Prop :=
  st.1.toNat ≤ st.2.1.toNat ∧ st.2.1.toNat ≤ cand_n.toNat ∧
  st.2.2.length = 2 * h_cur.max_vars.toNat ∧
  (∀ i < st.1.toNat, (st.2.2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
  (∀ i, st.2.1.toNat ≤ i → i < cand_n.toNat →
    (st.2.2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
  (Eq (h_cur.At hp) ⋆ ArrSet h_cur bbRoundArrs { vs with work_stk1 := st.2.2 } ⋆
    F hp h_cur ⋆ R) mt

public theorem bb_round_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BackboneExtraFrame} {RCtx : BbRoundCtx} {UBnd : FullHdr → BitVec 64 → Prop}
    (hF : ∀ {hp h1 h2}, BbHdrFrame h1 h2 → F hp h1 = F hp h2)
    (hUnwind : Γ.Has "kissat_backbone_backtrack" (bbUnwindRoundSpecWith F RCtx UBnd))
    (hUBnd : ∀ {h : FullHdr} {tl : BitVec 64}, tl.toNat ≤ h.max_vars.toNat → UBnd h tl)
    {F_cur : List (List Nat)} {h0 h_cur : FullHdr} {vs0 vs : ArrVals}
    {hp cand_n ucnt keep ci : BitVec 64} {incons : Bool} {R : Mem 64 → Prop} {mb : Mem 64}
    (hctx : RCtx F_cur h0 vs0)
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n.toNat)
    (hrel : BbRoundLoopHdrRel h0 h_cur)
    (hok : BbRoundHdrOk h_cur vs)
    (hbt : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_cur.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail
      h_cur.trail_end.toNat h_cur.cur_level.toNat vs.values vs.level vs.reason vs.trail)
    (hmrk : ∀ v < h0.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8)
    (hwv_eq : vs.watch_vec = vs0.watch_vec) (hws_eq : vs.watch_stk = vs0.watch_stk)
    (hkp_le : keep.toNat ≤ ci.toNat) (hci_le : ci.toNat ≤ cand_n.toNat)
    (huc_le : ucnt.toNat ≤ 2 * h0.cur_vars.toNat)
    (hkp_lt : ∀ i < keep.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hrem_lt : ∀ i, ci.toNat ≤ i → i < cand_n.toNat →
      (vs.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (huc_ok : ∀ i < ucnt.toNat,
      (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs.work_stk2[i]?.getD 0#32).toNat]))
    (hmb : (Eq (h_cur.At hp) ⋆ ArrSet h_cur bbRoundArrs vs ⋆ F hp h_cur ⋆ R) mb)
    (hQ : ∀ (keep' : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      BbRoundPost F_cur h0 h' vs0 vs' keep'.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' bbRoundArrs vs' ⋆ F hp h' ⋆ R) m' →
      Q (keep', ()) m') :
    wp Γ Q X
      (bbRoundTailExpr hp cand_n h0.trail_end h_cur.values h_cur.flags h_cur.work_stk1
        ucnt keep ci incons) mb := by
  have hmx := hok.max_vars_lt
  have hcv_eq : h_cur.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hrel.cur_vars
  have hmv_eq : h_cur.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel.to_cfgEq
  have hcn_mv : cand_n.toNat ≤ 2 * h_cur.max_vars.toNat :=
    Nat.le_trans hpre0.cand_le (hcv_eq ▸ Nat.mul_le_mul_left 2 hok.cur_vars_le)
  unfold bbRoundTailExpr
  refine wp_while_state (fun st : BitVec 64 × BitVec 64 × List (BitVec 32) =>
      (st.1, st.2.1, ())) (fun st => cand_n.toNat - st.2.1.toNat)
    (BbRoundTailInv h0 h_cur vs F hp cand_n R)
    (fun _ hJt => head_wp_jump rfl rfl <| hJt (keep, ci, vs.work_stk1) mb
      ⟨hkp_le, hci_le, hok.arrs_ok .work_stk1 (by decide), hkp_lt, hrem_lt, hmb⟩) ?_
  rintro Jt ⟨kt, ct, ws1⟩ mt ⟨hkt_le, hct_le, hws1, hkt_lt, hct_rem, hmt⟩ iht
  rw [Blocks.get_here]
  refine rh_jnz_ult (fun hct_lt => ?_) fun hnc => ?_
  · have hkt_lt_cn : kt.toNat < cand_n.toNat := Nat.lt_of_le_of_lt hkt_le hct_lt
    have hct1 : (ct + 1#64).toNat = ct.toNat + 1 := rh_add1_64 hct_lt hcn_mv hmx
    have hkt1 : (kt + 1#64).toNat = kt.toNat + 1 := rh_add1_64 hkt_lt_cn hcn_mv hmx
    have hct_ws1 : ct.toNat < ws1.length := hws1.symm ▸ Nat.lt_of_lt_of_le hct_lt hcn_mv
    have hkt_ws1 : kt.toNat < ws1.length := hws1.symm ▸ Nat.lt_of_lt_of_le hkt_lt_cn hcn_mv
    have hmt_w := rh_mem_ws1 (fl := vs.flags) (sep_fr hmt)
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
      head_wp_add rfl rfl <|
      wp_load_array (t := i32) (by decide) (rh_addr_u64 h_cur.work_stk1 rfl) hct_ws1 hmt_w <|
      wp_store_array (t := i32) (by decide) (rh_addr_u64 h_cur.work_stk1 rfl) hkt_ws1 hmt_w
        fun m1 hm1 => head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
    let rem := ws1[ct.toNat]'hct_ws1
    have hrem_b : rem.toNat < 2 * h0.cur_vars.toNat := by
      dsimp only [rem]; rw [rh_getElem_getD (d := 0#32) hct_ws1]
      exact hct_rem ct.toNat (Nat.le_refl _) hct_lt
    obtain ⟨h1, h2⟩ := bb_round_ws1_keep hkt_ws1 hkt_le hrem_b hkt_lt hct_rem
    exact iht (kt + 1#64, ct + 1#64, ws1.set kt.toNat rem) m1 (hct1 ▸ rh_sub_succ hct_lt)
      ⟨hkt1 ▸ hct1 ▸ Nat.succ_le_succ hkt_le, hct1 ▸ Nat.succ_le_of_lt hct_lt,
       by rw [List.length_set, hws1], hkt1 ▸ h1, hct1 ▸ h2, sep_ur (rh_mem_ws1_inv hm1)⟩
  · let vs_w : ArrVals := { vs with work_stk1 := ws1 }
    have hok_w : BbRoundHdrOk h_cur vs_w := bb_round_arr_set_ws1 ws1 hws1 hok
    have hkt_b : kt.toNat ≤ 2 * h0.cur_vars.toNat :=
      Nat.le_trans hkt_le (Nat.le_trans hct_le hpre0.cand_le)
    refine wp_join_state1 (fun st : BitVec 64 × List (BitVec 32) × List (BitVec 32) => st.1)
      (fun st mk' =>
        st.2.1.length = h_cur.max_vars.toNat ∧ st.2.2.length = 2 * h_cur.max_vars.toNat ∧
        st.1.toNat ≤ 2 * h0.cur_vars.toNat ∧
        (∀ i < st.1.toNat, (st.2.2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
        (Eq (h_cur.At hp) ⋆
          ArrSet h_cur bbRoundArrs { vs_w with flags := st.2.1, work_stk1 := st.2.2 } ⋆
          F hp h_cur ⋆ R) mk') ?_ ?_
    · rintro _ ⟨kp', fl', ws1'⟩ mk' ⟨hfl', hws1', hkp', hkp_lt', hmk'⟩
      rw [Blocks.get_here]
      let vs_w' : ArrVals := { vs_w with flags := fl', work_stk1 := ws1' }
      have hok_w' : BbRoundHdrOk h_cur vs_w' :=
        bb_round_arr_set_ws1 ws1' hws1' (bb_round_arr_set_fl fl' hfl' hok_w)
      have hlits_unw : ∀ i, h0.trail_end.toNat ≤ i → i < h_cur.trail_end.toNat →
          (vs_w'.trail[i]?.getD 0#32).toNat < 2 * h_cur.cur_vars.toNat := fun i _ hi =>
        hcv_eq.symm ▸ hbt.trl_lits_lt i hi
      refine wp_call_of_spec _ _ (hUnwind _ _ _ X ?_)
      refine ⟨F_cur, h0, h_cur, vs0, vs_w', h_cur.cur_level.toNat, R,
        bbRoundHdrOk_to_unwind hok_w' hbt.saved0_le hlits_unw, hok_w'.arrs_ok,
        ⟨hctx, hpre0.hdr_ok, hpre0.cur_level_zero, hpre0.mrk_zero, hrel, hmv_eq.symm ▸ hmrk,
          hwv_eq, hws_eq⟩,
        hbt, Nat.le_refl _, Nat.zero_le _, hUBnd (Nat.zero_le _), fun i hi => by
          have h0_lt : i < h0.trail_end.toNat := hi
          change (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ 0
          rw [hbt.trl_prefix i h0_lt, (hbt.lvl_prefix i h0_lt).1, hbt.lvl0_zero i h0_lt]
          exact Nat.le_refl 0,
        hmk', fun vals_f mf hu hm_f => ?_⟩
      let h_f := (h_cur.set_trail_end h0.trail_end).set_cur_level 0#64
      let vs_f : ArrVals := { vs_w' with values := vals_f }
      have hm_f' : (Eq (h_f.At hp) ⋆ ArrSet h_f bbRoundArrs vs_f ⋆ F hp h_f ⋆ R) mf := hm_f
      have hrel_f : BbRoundLoopHdrRel h0 h_f := hrel.set_trail_end_cur_level h0.trail_end 0#64
      have hbt_f := BbTrailInv.with_max_zero
        (BbTrailInv.unwind_valsEq hbt (Nat.le_refl _) hbt.saved0_le (Nat.zero_le _) hu)
      have hok_f : BbRoundHdrOk h_f vs_f := by
        have hte_f : h_f.trail_end.toNat ≤ h_f.cur_vars.toNat := by
          change h0.trail_end.toNat ≤ h_f.cur_vars.toNat
          rw [hrel_f.cur_vars]; exact hpre0.hdr_ok.trail_end_le
        have h1 := bbRoundHdrOk_congr (h := h_cur) (h' := h_f) rfl rfl rfl hte_f hok_w'
        have hvals_len : vals_f.length = 2 * h_f.max_vars.toNat := by
          rw [hu.1]; exact hok_w'.arrs_ok .values (by decide)
        exact { h1 with arrs_ok := arrLensOk_set h1.arrs_ok (a := .values) vals_f hvals_len }
      refine wp_join_state_pure (fun b : BitVec 64 => (b, ()))
        (fun mask => mask = 0#64 ∨ mask = 0x8000000000000000#64) ?_
        (fun _ hJm => head_wp_jnz rfl
          (fun _ => head_wp_jump rfl rfl (hJm 0x8000000000000000#64 (Or.inr rfl)))
          (fun _ => head_wp_jump rfl rfl (hJm 0#64 (Or.inl rfl))))
      intro _ mask hm_eq
      rw [Blocks.get_here]
      have hr_rel : BbRoundLoopHdrRel h0 (h_f.set_res_sz (ucnt ||| mask)) :=
        hrel_f.set_res_sz (ucnt ||| mask)
      have huc_msk : ((h_f.set_res_sz (ucnt ||| mask)).res_sz &&& 0x7FFFFFFFFFFFFFFF#64) = ucnt :=
        bb_round_ucnt_mask ucnt mask
          (rh_lt_2pow63 (Nat.le_trans huc_le (Nat.mul_le_mul_left 2 hpre0.hdr_ok.cur_vars_le))
            hpre0.hdr_ok.max_vars_lt) hm_eq
      have hcfg_fin : h_f.CfgEq (h_f.set_res_sz (ucnt ||| mask)) := rfl
      have hfr_fin : BbHdrFrame h_f (h_f.set_res_sz (ucnt ||| mask)) :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hok_fin := bbRoundHdrOk_congr hcfg_fin rfl rfl hok_f.trail_end_le hok_f
      refine head_wp_or rfl rfl <|
        rh_st_hdr (by decide) (FullHdr.slice_res_sz h_f)
          (FullHdr.set_res_sz_toBytes h_f (ucnt ||| mask)) (sep_f1 (sep_f1 hm_f'))
          fun m_fin hm_fin => head_wp_ret rfl <|
        hQ kp' (h_f.set_res_sz (ucnt ||| mask)) vs_f m_fin
          ⟨hr_rel.to_roundHdrRel rfl hpre0.cur_level_zero.symm, hok_fin, hbt_f, hmrk, hwv_eq,
           hws_eq, hkp', hkp_lt', huc_msk.symm ▸ huc_le, huc_msk.symm ▸ huc_ok⟩ ?_
      rw [← ArrSet.congr_hdr hcfg_fin, ← hF hfr_fin]; exact sep_u1 (sep_u1 hm_fin)
    · intro Jk hJk
      refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl <| hJk (kt, vs_w.flags, ws1) mt
          ⟨hok_w.arrs_ok .flags (by decide), hok_w.arrs_ok .work_stk1 (by decide),
           hkt_b, hkt_lt, hmt⟩) fun _ =>
        bb_round_filter_wp (Γ := Γ) (Q := Q) (X := X) (R := F hp h_cur ⋆ R)
          hok_w.max_vars_lt hok_w.cur_vars_le hcv_eq (hok_w.arrs_ok .values (by decide))
          (hok_w.arrs_ok .flags (by decide)) (hok_w.arrs_ok .work_stk1 (by decide))
          hkt_b hkt_lt (sep_fr hmt) Jk fun kp' fl' ws1' mk' h1 h2 h3 h4 h5 =>
          hJk (kp', fl', ws1') mk' ⟨h1, h2, h3, h4, sep_ur h5⟩

end LeanQbe.T.Examples.Kissat.Proofs.Backbone
