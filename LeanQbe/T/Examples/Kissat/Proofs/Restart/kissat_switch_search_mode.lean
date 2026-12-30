/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Restart
public import LeanQbe.T.Examples.Kissat.Spec.Restart
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Proofs.Restart.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Restart.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-! # WP Proof of `kissat_switch_search_mode` (`Proofs.Restart.kissat_switch_search_mode`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Restart

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Src.Restart LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64 LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Limits LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Restart LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat` / `BitVec`, Context & `SwMem` Separation Micro-Kit -/

private theorem sw_sw64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem sw_ofNat64_sw32 (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, sw_sw64, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem sw_addr_u32 (b : BitVec 64) (x : BitVec 32) :
    b + x.setWidth 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * x.toNat) := by
  congr 1; change x.setWidth 64 * 4#64 = BitVec.ofNat 64 (4 * x.toNat)
  rw [BitVec.ofNat_mul, sw_ofNat64_sw32, BitVec.mul_comm]

private theorem sw_addr_u64 (b x : BitVec 64) :
    b + x * 4#64 = b + BitVec.ofNat 64 (i32.bytes * x.toNat) := by
  congr 1; exact (Common.bv64_mul4_eq x).symm

private theorem sw_addr8_u64 (b x : BitVec 64) :
    b + x * 8#64 = b + BitVec.ofNat 64 (8 * x.toNat) := by
  congr 1; change x * 8#64 = BitVec.ofNat 64 (8 * x.toNat)
  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.mul_comm]

private theorem sw_add1_32 {v : BitVec 64} {cv : Nat} (hv : v.toNat < cv) (hcv : cv < 2 ^ 32) :
    (v + 1#64).toNat = v.toNat + 1 :=
  bv64_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ hv) (Nat.lt_trans (Nat.succ_lt_succ hcv)
    (by decide)))

private theorem sw_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)

private theorem heapOk_of_switch {h h1 : FullHdr} {vs : ArrVals} {hp1 ps1 : List (BitVec 32)}
    (hok : SwitchModeOk h vs) (hcv : h1.cur_vars = h.cur_vars)
    (hhp : hp1.length = vs.heap.length) (hps : ps1.length = vs.pos.length) :
    HeapOk h1 hp1 ps1 vs.score :=
  { cur_vars_lt := hcv ▸ hok.cur_vars_lt
    hp_len := by rw [hcv, hhp]; exact hok.heap_le
    ps_len := by rw [hcv, hps]; exact hok.pos_le
    sc_len := by rw [hcv]; exact hok.score_le }

private def SwCtx (PSw : FullHdr → FullHdr → Prop) (PVs : ArrVals → ArrVals → Prop)
    (POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop) : Prop :=
  (∀ {hp : BitVec 64} {h h' : FullHdr} {vs vs' : ArrVals} {F : Mem 64 → Prop},
    SwitchModeHdrMod h h' → vs'.flags = vs.flags → vs'.heap.length = vs.heap.length →
    vs'.pos.length = vs.pos.length → vs'.score.length = vs.score.length →
    vs'.q_stamp.length = vs.q_stamp.length → vs'.glue_used.length = 64 →
    (∀ a, a ∉ switchModeArrs → vs' a = vs a) → HInv hp h vs F → HInv hp h' vs' F) ∧
  (∀ h, PSw h h) ∧ (∀ {a b c}, PSw a b → PSw b c → PSw a c) ∧
  (∀ {h h'}, SwitchModeHdrMod h h' → PSw h h') ∧
  (∀ vs, vs.glue_used.length = 64 → PVs vs vs) ∧
  (∀ {a b c}, PVs a b → PVs b c → PVs a c) ∧
  (∀ {vs gu}, vs.glue_used.length = 64 → gu.length = 64 → GuPrefixPres vs.glue_used gu →
    PVs vs { vs with glue_used := gu }) ∧
  (∀ {vs hp ps}, vs.glue_used.length = 64 → hp.length = vs.heap.length →
    ps.length = vs.pos.length → PVs vs { vs with heap := hp, pos := ps }) ∧
  (∀ {h h' vs vs'}, PSw h h' → PVs vs vs' → POut h vs h' vs')

private theorem sw_trans_mod {PSw PVs POut HInv} (ctx : SwCtx PSw PVs POut HInv)
    {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals} {F : Mem 64 → Prop}
    (hm : SwitchModeHdrMod h h') (hgl : vs.glue_used.length = 64) (hInv : HInv hp h vs F) :
    HInv hp h' vs F := ctx.1 hm rfl rfl rfl rfl rfl hgl (fun _ _ => rfl) hInv

private theorem sw_other_hp_ps {vs : ArrVals} {hp' ps' : List (BitVec 32)} {a : ArrayFieldTag}
    (ha : a ∉ switchModeArrs) : ({ vs with heap := hp', pos := ps' } : ArrVals) a = vs a := by
  cases a <;> first | exact absurd ha (by decide) | rfl

private theorem sw_other_gu {vs : ArrVals} {gu : List (BitVec 32)} {a : ArrayFieldTag}
    (ha : a ∉ switchModeArrs) : ({ vs with glue_used := gu } : ArrVals) a = vs a := by
  cases a <;> first | exact absurd ha (by decide) | rfl

private theorem sw_trans_hp_ps {PSw PVs POut HInv} (ctx : SwCtx PSw PVs POut HInv)
    {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals} {hp' ps' : List (BitVec 32)}
    {F : Mem 64 → Prop} (hm : SwitchModeHdrMod h h') (hhp : hp'.length = vs.heap.length)
    (hps : ps'.length = vs.pos.length) (hgl : vs.glue_used.length = 64) (hInv : HInv hp h vs F) :
    HInv hp h' { vs with heap := hp', pos := ps' } F :=
  ctx.1 (vs := vs) (vs' := { vs with heap := hp', pos := ps' }) hm rfl hhp hps rfl rfl hgl
    (fun _ ha => sw_other_hp_ps ha) hInv

private theorem switchModeHdrMod_stable1 {h : FullHdr} (dt rp : BitVec 64) :
    SwitchModeHdrMod h (((((((h.set_stable 1#64).set_mode_tick_lim
      (h.search_ticks + dt)).set_mode_saved_ticks h.search_ticks).set_rel_wait
        rp).set_rel_u 1#64).set_rel_v 1#64).set_rel_trigger 0#64) :=
  ⟨1#64, h.search_ticks + dt, h.mode_confl_lim, h.search_ticks, rp, 1#64, 1#64, 0#64, h.heap_len,
    h.q_search_idx, h.q_search_stamp, h.switched, h.mode_count, h.restart_limit, h.ema_fast_biased,
    h.ema_fast_exp, h.ema_slow_biased, h.ema_slow_exp, h.tier1, h.tier2, by cases h; rfl⟩

private theorem switchModeHdrMod_qsi {h : FullHdr} (scaled qss : BitVec 64) :
    SwitchModeHdrMod h (((((h.set_stable 0#64).set_mode_confl_lim
      (h.conflicts + scaled)).set_mode_saved_ticks h.search_ticks).set_q_search_idx
        h.q_last).set_q_search_stamp qss) :=
  ⟨0#64, h.mode_tick_lim, h.conflicts + scaled, h.search_ticks, h.rel_wait, h.rel_u, h.rel_v,
    h.rel_trigger, h.heap_len, h.q_last, qss, h.switched, h.mode_count, h.restart_limit,
    h.ema_fast_biased, h.ema_fast_exp, h.ema_slow_biased, h.ema_slow_exp, h.tier1, h.tier2,
    by cases h; rfl⟩

private theorem switchMode_mem_unfold (h : FullHdr) (vs : ArrVals) :
    ArrSet h switchModeArrs vs =
      (array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.heap vs.heap ⋆
        array (t := i32) h.pos vs.pos ⋆ array64 h.score vs.score ⋆
        array (t := i32) h.q_stamp vs.q_stamp ⋆ array (t := i32) h.glue_used vs.glue_used) := by
  dsimp only [switchModeArrs, ArrSet, ArrSet.sepL, List.map, arrAtom]
  simp only [sep_emp, sep_assoc]

private theorem set_heap_len_idem (h : FullHdr) (a b : BitVec 64) :
    (h.set_heap_len a).set_heap_len b = h.set_heap_len b := by cases h; rfl

private theorem set_heap_len_self (h : FullHdr) : h.set_heap_len h.heap_len = h := by cases h; rfl

private theorem cfgEq_set_heap_len {h h1 : FullHdr} (hc : h.CfgEq h1) (hl' : BitVec 64) :
    h.CfgEq (h1.set_heap_len hl') := hc

private def SwMem (h : FullHdr) (hp : BitVec 64) (ext : List (BitVec 64)) (vs : ArrVals)
    (F R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ R) m

section SepAccess
variable {h : FullHdr} {hp : BitVec 64} {ext : List (BitVec 64)} {vs : ArrVals}
variable {F R : Mem 64 → Prop} {m : Mem 64}

private theorem swm_to_noext (hm : SwMem h hp ext vs F R m) :
    (Eq (h.At hp) ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m := by
  unfold SwMem at hm; simp only [sep_assoc] at hm ⊢
  rw [← sep_assoc (array64 (hp - 2304#64) ext), sep_comm (array64 (hp - 2304#64) ext),
    sep_assoc, ← sep_assoc (array64 (hp - 2304#64) ext), sep_comm (array64 (hp - 2304#64) ext),
    sep_assoc] at hm; exact hm

private theorem swm_of_noext
    (hm : (Eq (h.At hp) ⋆ ArrSet h switchModeArrs vs ⋆ F ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m) :
    SwMem h hp ext vs F R m := by
  unfold SwMem; simp only [sep_assoc] at hm ⊢
  rw [← sep_assoc (array64 (hp - 2304#64) ext), sep_comm (array64 (hp - 2304#64) ext),
    sep_assoc, ← sep_assoc (array64 (hp - 2304#64) ext), sep_comm (array64 (hp - 2304#64) ext),
    sep_assoc]; exact hm

private theorem swm_ext (hm : SwMem h hp ext vs F R m) :
    (array64 (hp - 2304#64) ext ⋆ (Eq (h.At hp) ⋆ (ArrSet h switchModeArrs vs ⋆ (F ⋆ R)))) m := by
  unfold SwMem at hm; simp only [sep_assoc] at hm
  rw [← sep_assoc (Eq (h.At hp)), sep_comm (Eq (h.At hp)), sep_assoc] at hm; exact hm

private theorem swm_ext_u {ext' : List (BitVec 64)}
    (hm : (array64 (hp - 2304#64) ext' ⋆
      (Eq (h.At hp) ⋆ (ArrSet h switchModeArrs vs ⋆ (F ⋆ R)))) m) :
    SwMem h hp ext' vs F R m := by
  unfold SwMem; simp only [sep_assoc]
  rw [← sep_assoc (Eq (h.At hp)), sep_comm (Eq (h.At hp)), sep_assoc]; exact hm

private theorem swm_fl (hm : SwMem h hp ext vs F R m) :
    (array (t := i32) h.flags vs.flags ⋆ ((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext) ⋆
      (array (t := i32) h.heap vs.heap ⋆ (array (t := i32) h.pos vs.pos ⋆
        (array64 h.score vs.score ⋆ (array (t := i32) h.q_stamp vs.q_stamp ⋆
          (array (t := i32) h.glue_used vs.glue_used ⋆ (F ⋆ R)))))))) m := by
  unfold SwMem at hm; rw [switchMode_mem_unfold] at hm; simp only [sep_assoc] at hm
  rw [← sep_assoc (Eq (h.At hp)), ← sep_assoc (Eq (h.At hp) ⋆ _),
    sep_comm (Eq (h.At hp) ⋆ _), sep_assoc] at hm; exact hm

private theorem swm_hp (hm : SwMem h hp ext vs F R m) :
    (array (t := i32) h.heap vs.heap ⋆ (((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext) ⋆
      array (t := i32) h.flags vs.flags) ⋆ (array (t := i32) h.pos vs.pos ⋆
        (array64 h.score vs.score ⋆ (array (t := i32) h.q_stamp vs.q_stamp ⋆
          (array (t := i32) h.glue_used vs.glue_used ⋆ (F ⋆ R))))))) m := by
  have h1 := swm_fl hm
  rw [← sep_assoc (array (t := i32) h.flags _), sep_comm (array (t := i32) h.flags _),
    ← sep_assoc ((Eq (h.At hp) ⋆ _) ⋆ _), sep_comm ((Eq (h.At hp) ⋆ _) ⋆ _), sep_assoc] at h1
  exact h1

private theorem swm_hp_u {hp' : List (BitVec 32)}
    (hm : (array (t := i32) h.heap hp' ⋆ (((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext) ⋆
      array (t := i32) h.flags vs.flags) ⋆ (array (t := i32) h.pos vs.pos ⋆
        (array64 h.score vs.score ⋆ (array (t := i32) h.q_stamp vs.q_stamp ⋆
          (array (t := i32) h.glue_used vs.glue_used ⋆ (F ⋆ R))))))) m) :
    SwMem h hp ext { vs with heap := hp' } F R m := by
  unfold SwMem; rw [switchMode_mem_unfold]; simp only [sep_assoc]
  rw [← sep_assoc (Eq (h.At hp)), ← sep_assoc (Eq (h.At hp) ⋆ _),
    ← sep_assoc ((Eq (h.At hp) ⋆ _) ⋆ _), sep_comm ((Eq (h.At hp) ⋆ _) ⋆ _), sep_assoc]; exact hm

private theorem swm_ps (hm : SwMem h hp ext vs F R m) :
    (array (t := i32) h.pos vs.pos ⋆ ((((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext) ⋆
      array (t := i32) h.flags vs.flags) ⋆ array (t := i32) h.heap vs.heap) ⋆
        (array64 h.score vs.score ⋆ (array (t := i32) h.q_stamp vs.q_stamp ⋆
          (array (t := i32) h.glue_used vs.glue_used ⋆ (F ⋆ R)))))) m := by
  have h1 := swm_hp hm
  rw [← sep_assoc (array (t := i32) h.heap _), sep_comm (array (t := i32) h.heap _),
    ← sep_assoc (((Eq (h.At hp) ⋆ _) ⋆ _) ⋆ _), sep_comm (((Eq (h.At hp) ⋆ _) ⋆ _) ⋆ _),
    sep_assoc] at h1; exact h1

private theorem swm_ps_u {ps' : List (BitVec 32)}
    (hm : (array (t := i32) h.pos ps' ⋆ ((((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext) ⋆
      array (t := i32) h.flags vs.flags) ⋆ array (t := i32) h.heap vs.heap) ⋆
        (array64 h.score vs.score ⋆ (array (t := i32) h.q_stamp vs.q_stamp ⋆
          (array (t := i32) h.glue_used vs.glue_used ⋆ (F ⋆ R)))))) m) :
    SwMem h hp ext { vs with pos := ps' } F R m := by
  unfold SwMem; rw [switchMode_mem_unfold]; simp only [sep_assoc]
  rw [← sep_assoc (Eq (h.At hp)), ← sep_assoc (Eq (h.At hp) ⋆ _),
    ← sep_assoc ((Eq (h.At hp) ⋆ _) ⋆ _), ← sep_assoc (((Eq (h.At hp) ⋆ _) ⋆ _) ⋆ _),
    sep_comm (((Eq (h.At hp) ⋆ _) ⋆ _) ⋆ _), sep_assoc]; exact hm

private theorem swm_qs (hm : SwMem h hp ext vs F R m) :
    (array (t := i32) h.q_stamp vs.q_stamp ⋆ ((((((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext) ⋆
      array (t := i32) h.flags vs.flags) ⋆ array (t := i32) h.heap vs.heap) ⋆
        array (t := i32) h.pos vs.pos) ⋆ array64 h.score vs.score) ⋆
          (array (t := i32) h.glue_used vs.glue_used ⋆ (F ⋆ R)))) m := by
  have h1 := swm_ps hm
  rw [← sep_assoc (array (t := i32) h.pos _), sep_comm (array (t := i32) h.pos _),
    ← sep_assoc ((((Eq (h.At hp) ⋆ _) ⋆ _) ⋆ _) ⋆ _),
    ← sep_assoc (((((Eq (h.At hp) ⋆ _) ⋆ _) ⋆ _) ⋆ _) ⋆ _),
    sep_comm (((((Eq (h.At hp) ⋆ _) ⋆ _) ⋆ _) ⋆ _) ⋆ _), sep_assoc] at h1; exact h1
end SepAccess

/-! ## 1. `O(1)` `FC.Head` Step Combinators -/

section StepComb
variable {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64} {F R : Mem 64 → Prop}
variable {h h' : FullHdr} {hp : BitVec 64} {ext : List (BitVec 64)} {vs : ArrVals}
variable {n : Nat} {a b : Arg Val (.bits n)} {e1 e2 : Expr Val Cont []}

private theorem sw_jnz {o : CmpOp}
    (hT : o.evalBits a.val b.val = true → wp Γ Q X e1 m)
    (hF : o.evalBits a.val b.val = false → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp o (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl hT hF

private theorem sw_hdr_off_le {val : BitVec 64} {off : Nat}
    (hsl : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) : off + 8 ≤ h.toBytes.length := by
  have h8 : 8 ≤ h.toBytes.length - off := by
    have h0 := congrArg List.length hsl
    rw [List.length_take, List.length_drop, Int.toBytes_length] at h0
    exact h0 ▸ Nat.min_le_right _ _
  exact Nat.add_sub_of_le (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp (Nat.lt_of_lt_of_le (by decide)
    h8))) ▸ Nat.add_le_add_left h8 off

private theorem sw_ld_hdr {val : BitVec 64} {off : Nat} {k : Val i64 → Expr Val Cont []}
    (hsl : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : SwMem h hp ext vs F R m)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ()))
      fun q => .load i64 (.var q.1) k) m := head_wp_add rfl rfl <| by
  have hl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (sw_hdr_off_le hsl) (hl.symm ▸ (by decide))
  rw [hsl] at hsp; unfold SwMem at hm; simp only [sep_assoc] at hm
  change (bytes hp h.toBytes ⋆ _) m at hm; rw [hsp, sep_assoc] at hm; exact wp_load_cell64 hm hk

private theorem sw_st_hdr {v0 : BitVec 64} {off : Nat} {v : Arg Val i64} {k : Expr Val Cont []}
    (hsl : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (has : ArrSet h' switchModeArrs vs = ArrSet h switchModeArrs vs)
    (hm : SwMem h hp ext vs F R m) (hk : ∀ m', SwMem h' hp ext vs F R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ()))
      fun q => .store (t := i64) v (.var q.1) k) m := head_wp_add rfl rfl <| by
  have hl := FullHdr.toBytes_length h
  have hlen : off + 8 ≤ h.toBytes.length := sw_hdr_off_le hsl
  have hfit : h.toBytes.length ≤ 2 ^ 64 := hl.symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hsl] at hsp
  unfold SwMem at hm; simp only [sep_assoc] at hm
  change (bytes hp h.toBytes ⋆ _) m at hm; rw [hsp, sep_assoc] at hm
  refine wp_store_cell64 hm fun m' hm' => hk m' ?_
  unfold SwMem; simp only [sep_assoc]; rw [has]
  change (bytes hp h'.toBytes ⋆ _) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem sw_ld_fl {base idx : BitVec 64} {k : Val i32 → Expr Val Cont []}
    (hb : h.flags = base) (hlt : idx.toNat < vs.flags.length) (hm : SwMem h hp ext vs F R m)
    (hk : wp Γ Q X (k (vs.flags[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun pa => .load i32 (.var pa.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide)
    (sw_addr_u64 base idx) hlt (hb ▸ swm_fl hm) hk

private theorem sw_ld_hp64 {base idx : BitVec 64} {k : Val i32 → Expr Val Cont []}
    (hb : h.heap = base) (hlt : idx.toNat < vs.heap.length) (hm : SwMem h hp ext vs F R m)
    (hk : wp Γ Q X (k (vs.heap[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun pa => .load i32 (.var pa.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide)
    (sw_addr_u64 base idx) hlt (hb ▸ swm_hp hm) hk

private theorem sw_ld_hp32 {base : BitVec 64} {idx : BitVec 32} {k : Val i32 → Expr Val Cont []}
    (hb : h.heap = base) (hlt : idx.toNat < vs.heap.length) (hm : SwMem h hp ext vs F R m)
    (hk : wp Γ Q X (k (vs.heap[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun pa => .load i32 (.var pa.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (sw_addr_u32 base idx) hlt (hb ▸ swm_hp hm) hk

private theorem sw_st_hp32 {base : BitVec 64} {idx : BitVec 32} {v : Arg Val i32}
    {k : Expr Val Cont []} (hb : h.heap = base) (hlt : idx.toNat < vs.heap.length)
    (hm : SwMem h hp ext vs F R m)
    (hk : ∀ m', SwMem h hp ext { vs with heap := vs.heap.set idx.toNat v.val } F R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun pa =>
      .store (t := i32) v (.var pa.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (sw_addr_u32 base idx) hlt (hb ▸ swm_hp hm)
      fun m' hm' => hk m' (swm_hp_u (hb.symm ▸ hm'))

private theorem sw_ld_ps64 {base idx : BitVec 64} {k : Val i32 → Expr Val Cont []}
    (hb : h.pos = base) (hlt : idx.toNat < vs.pos.length) (hm : SwMem h hp ext vs F R m)
    (hk : wp Γ Q X (k (vs.pos[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun pa => .load i32 (.var pa.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide)
    (sw_addr_u64 base idx) hlt (hb ▸ swm_ps hm) hk

private theorem sw_st_ps64 {base idx : BitVec 64} {v : Arg Val i32} {k : Expr Val Cont []}
    (hb : h.pos = base) (hlt : idx.toNat < vs.pos.length) (hm : SwMem h hp ext vs F R m)
    (hk : ∀ m', SwMem h hp ext { vs with pos := vs.pos.set idx.toNat v.val } F R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun pa =>
      .store (t := i32) v (.var pa.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_store_array (t := i32) (by decide)
    (sw_addr_u64 base idx) hlt (hb ▸ swm_ps hm) fun m' hm' => hk m' (swm_ps_u (hb.symm ▸ hm'))

private theorem sw_st_ps32 {base : BitVec 64} {idx : BitVec 32} {v : Arg Val i32}
    {k : Expr Val Cont []} (hb : h.pos = base) (hlt : idx.toNat < vs.pos.length)
    (hm : SwMem h hp ext vs F R m)
    (hk : ∀ m', SwMem h hp ext { vs with pos := vs.pos.set idx.toNat v.val } F R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun pa =>
      .store (t := i32) v (.var pa.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (sw_addr_u32 base idx) hlt (hb ▸ swm_ps hm)
      fun m' hm' => hk m' (swm_ps_u (hb.symm ▸ hm'))

private theorem sw_ld_qs64 {idx : BitVec 64} {k : Val i32 → Expr Val Cont []}
    (hlt : idx.toNat < vs.q_stamp.length) (hm : SwMem h hp ext vs F R m)
    (hk : wp Γ Q X (k (vs.q_stamp[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var h.q_stamp, .var p1.1, ())) fun pa =>
      .load i32 (.var pa.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide)
    (sw_addr_u64 h.q_stamp idx) hlt (swm_qs hm) hk
end StepComb

/-! ## 2. Factored Tail, Focused, Stable-Remove & Stable Proofs -/

private def swJmTarget (old_m new_m : BitVec 64) (Jm : Cont [i64, i64]) :
    Expr Val Cont [] → Expr Val Cont []
  | .group (sig := sig) bodies _ =>
    if h : sig = [[i64, i64]] then (h ▸ bodies <| (Jm, ())).get .here (old_m, new_m, ())
    else .ret ()
  | _ => .ret ()

private theorem switchMode_after_jm
    {PSw : FullHdr → FullHdr → Prop} {PVs : ArrVals → ArrVals → Prop}
    {POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop}
    {W2a : List (BitVec 64) → List (BitVec 64) → Prop} {WSt : FullHdr → BitVec 64 → Prop}
    {HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    (ctx : SwCtx PSw PVs POut HInv) (Γ : Env)
    (hTo : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hSync : Γ.Has "kissat_sync_tier_limits" (swSyncTierSpecWith PSw HInv))
    (hEmaSwap : Γ.Has "kissat_swap_averages" (swEmaSwapSpecGen WSt PSw PVs HInv))
    (hDrInit : Γ.Has "kissat_decision_rate_init" (swDrInitSpecGen W2a HInv))
    (hIlog : Γ.Has "kissat_ilog10" ilog10Spec)
    (hGet64 : Γ.Has "kissat_ext_get64" (swGet64SpecWith HInv))
    (hSet64 : Γ.Has "kissat_ext_set64" (swSet64SpecWith HInv))
    (hLog : Γ.Has "f64u_log10_u64" f64uLog10U64Spec) (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    {hp old_m new_m : BitVec 64} {m1 : Mem 64} {Q : Post []} {X : XPost} {h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} (Jm : Cont [i64, i64])
    (h1 : FullHdr) (ext1 : List (BitVec 64)) (vs1 : ArrVals) (F1 : Mem 64 → Prop)
    (h01_core : CoreHdrEq h h1) (hSw01 : PSw h h1) (hm6_1 : M6Geom hp ext1)
    (hfl1 : vs1.flags = vs.flags) (hgl1 : vs1.glue_used.length = 64)
    (hVs01 : PVs vs vs1) (hInv1 : HInv hp h1 vs1 F1) (hm1 : SwMem h1 hp ext1 vs1 F1 R m1)
    (hQ : ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (F' : Mem 64 → Prop) (m' : Mem 64),
      SwitchModePostFlex hp h h' ext' vs vs' → POut h vs h' vs' → HInv hp h' vs' F' →
      SwMem h' hp ext' vs' F' R m' → Q () m') :
    wp Γ Q X (swJmTarget old_m new_m Jm (kissat_switch_search_mode_body Val Cont (hp, ()))) m1 := by
  dsimp only [kissat_switch_search_mode_body, swJmTarget]
  rw [dite_eq_left rfl, Blocks.get_here]; dsimp only
  let h1a := h1.set_switched (h1.switched + 1#64)
  let h2 := h1a.set_mode_count (h1.mode_count + 1#64)
  have hmod12 : SwitchModeHdrMod h1 h2 :=
    switchModeHdrMod_set_mode_count (switchModeHdrMod_set_switched (switchModeHdrMod_refl h1) _) _
  have hSw02 : PSw h h2 := ctx.2.2.1 hSw01 (ctx.2.2.2.1 hmod12)
  have hInv2 : HInv hp h2 vs1 F1 := sw_trans_mod ctx hmod12 hgl1 hInv1
  refine sw_ld_hdr h1.slice_switched hm1 <| head_wp_add rfl rfl <|
    sw_st_hdr (h' := h1a) h1.slice_switched (h1.set_switched_toBytes _) rfl hm1 fun _ hm1a =>
    sw_ld_hdr h1a.slice_mode_count hm1a <| head_wp_add rfl rfl <|
    sw_st_hdr (h' := h2) h1a.slice_mode_count (h1a.set_mode_count_toBytes _) rfl hm1a
      fun m1b hm1b =>
    head_wp_call rfl (hSync _ _ _ _ ⟨h2, ext1, vs1, F1, R, hm6_1, hInv2, hm1b, ?_⟩)
  intro h2a ext1a m1a h22a_core hSw22a hm6_1a hInv2a hm1a
  have h02a_core : CoreHdrEq h h2a :=
    h01_core.trans ((CoreHdrEq.of_switchModeHdrMod hmod12).trans h22a_core)
  have hSw02a : PSw h h2a := ctx.2.2.1 hSw02 hSw22a
  refine head_wp_call rfl (hEmaSwap _ _ _ _ ⟨h2a, vs1, F1, array64 (hp - 2304#64) ext1a ⋆ R, hgl1,
    hInv2a, swm_to_noext hm1a, ?_⟩)
  intro h3 vs3 F3 m2 h2a3_core hSw2a3 hfl3 hVs13 _ hinit3 _ hInv3 hm2
  have h03_core : CoreHdrEq h h3 := h02a_core.trans h2a3_core
  have hSw03 : PSw h h3 := ctx.2.2.1 hSw02a hSw2a3
  have hfl03 : vs3.flags = vs.flags := hfl3.trans hfl1
  have hVs03 : PVs vs vs3 := ctx.2.2.2.2.2.1 hVs01 hVs13
  have hgl3 : vs3.glue_used.length = 64 := hinit3.1
  refine head_wp_call rfl (hDrInit _ _ _ _ ⟨h3, ext1a, vs3, F3, R, hm6_1a, hInv3, swm_of_noext hm2,
    ?_⟩)
  intro ext2 m3 hm6_2 _ _ hInv3' hm3
  have h1_lt : 1 < ext2.length := hm6_2.len.symm ▸ (by decide)
  refine head_wp_sub rfl rfl <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 56) rfl (by decide) <| head_wp_sub rfl rfl <|
    head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array64 (sw_addr8_u64 (hp - 2304#64) 1#64) h1_lt (swm_ext hm3) <|
    head_wp_and rfl rfl <| head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 63) rfl (by decide) <| sw_ld_hdr h3.slice_switched hm3 <|
    head_wp_and rfl rfl <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 56) rfl (by decide) <| head_wp_or rfl rfl <| head_wp_or rfl rfl <|
    wp_store_array64 (sw_addr8_u64 (hp - 2304#64) 1#64) h1_lt (swm_ext hm3) fun m3a hm3a => ?_
  let ext2a := ext2.set 1 ((1#64 <<< (63 : Nat)) ||| ((h3.switched &&& 127#64) <<< (56 : Nat)) |||
    (ext2[1]'h1_lt &&& ((1#64 <<< (56 : Nat)) - 1#64)))
  have hm3a' : SwMem h3 hp ext2a vs3 F3 R m3a := swm_ext_u hm3a
  have hm6_2a : M6Geom hp ext2a := ⟨hm6_2.cfg, List.length_set.trans hm6_2.len⟩
  let StIdxInv (idx : BitVec 64) (m' : Mem 64) : Prop :=
    (idx = 0#64 ∨ idx = 1#64) ∧ SwMem h3 hp ext2a vs3 F3 R m'
  refine wp_join_state (ts := [i64]) (fun x : BitVec 64 => (x, ())) StIdxInv ?_
    fun _ hJsi => sw_ld_hdr h3.slice_stable hm3a' <| sw_jnz
      (fun _ => head_wp_jump rfl rfl (hJsi 1#64 m3a ⟨Or.inr rfl, hm3a'⟩))
      fun _ => head_wp_jump rfl rfl (hJsi 0#64 m3a ⟨Or.inl rfl, hm3a'⟩)
  intro _ idx m3' ⟨hidx, hm3_a⟩; dsimp only; rw [Blocks.get_here]; dsimp only
  have hidx_lt : (2#64 + idx).toNat < ext2a.length := by
    rw [hm6_2a.len]; rcases hidx with rfl | rfl <;> decide
  refine head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array64 (sw_addr8_u64 (hp - 2304#64) (2#64 + idx)) hidx_lt (swm_ext hm3_a)
      fun m3b hm3b => ?_
  let ext2b := ext2a.set (2#64 + idx).toNat (ext2[1]'h1_lt &&& ((1#64 <<< (56 : Nat)) - 1#64))
  have hm3b' : SwMem h3 hp ext2b vs3 F3 R m3b := swm_ext_u hm3b
  have hm6_2b : M6Geom hp ext2b := ⟨hm6_2a.cfg, List.length_set.trans hm6_2a.len⟩
  refine wp_join0 (fun m' => Q () m')
    (fun _ m_e hm_e => by rw [Blocks.get_here]; exact head_wp_ret rfl hm_e)
    fun _ hJst => sw_ld_hdr h3.slice_stable hm3b' <| sw_jnz (fun _ => ?_)
      fun _ => head_wp_jump rfl rfl (hJst m3b (hQ h3 ext2b vs3 F3 m3b
        ⟨hm6_2b, h03_core, hfl03, hgl3⟩ (ctx.2.2.2.2.2.2.2.2 hSw03 hVs03) hInv3' hm3b'))
  refine sw_ld_hdr h3.slice_restarts hm3b' <|
    wp_join_state (ts := [i64]) (fun d : BitVec 64 => (d, ()))
      (fun _ m' => SwMem h3 hp ext2b vs3 F3 R m') ?_
      fun _ hJd => sw_jnz (fun _ => wp_join_state (ts := [i64]) (fun q : BitVec 64 => (q, ()))
        (fun _ m' => SwMem h3 hp ext2b vs3 F3 R m')
        (fun _ rc m3c hm3c => by
          dsimp only; rw [Blocks.get_here]; dsimp only
          refine head_wp_add rfl rfl <| head_wp_call rfl (hIlog _ _ _ _ fun d10 _ _ =>
            wp_join_state (ts := [i64]) (fun q : BitVec 64 => (q, ()))
              (fun _ m' => SwMem h3 hp ext2b vs3 F3 R m')
              (fun _ q m' hm' => by
                rw [Blocks.get_here]; dsimp only
                exact head_wp_jump rfl rfl (hJd q m' hm'))
              fun _ hJd2 => sw_jnz (fun _ => head_wp_jump rfl rfl (hJd2 d10 m3c hm3c))
                fun _ => head_wp_jump rfl rfl (hJd2 1#64 m3c hm3c)))
        fun _ hJrc => sw_jnz (fun _ => head_wp_jump rfl rfl (hJrc h3.restarts m3b hm3b'))
          fun _ => head_wp_jump rfl rfl (hJrc 1000000000000#64 m3b hm3b'))
        fun _ => head_wp_jump rfl rfl (hJd 1#64 m3b hm3b')
  intro _ delta m4 hm4; dsimp only; rw [Blocks.get_here]; dsimp only
  let h4 := h3.set_restart_limit (h3.conflicts + delta)
  have hmod34 : SwitchModeHdrMod h3 h4 :=
    switchModeHdrMod_set_restart_limit (switchModeHdrMod_refl h3) _
  have h04_core : CoreHdrEq h h4 := h03_core.trans (CoreHdrEq.of_switchModeHdrMod hmod34)
  have hSw04 : PSw h h4 := ctx.2.2.1 hSw03 (ctx.2.2.2.1 hmod34)
  have hInv4 : HInv hp h4 vs3 F3 := sw_trans_mod ctx hmod34 hgl3 hInv3'
  refine sw_ld_hdr h3.slice_conflicts hm4 <| head_wp_add rfl rfl <|
    sw_st_hdr (h' := h4) h3.slice_restart_limit (h3.set_restart_limit_toBytes _) rfl hm4
      fun m4a hm4a => head_wp_call rfl (hGet64 _ _ _ _ ⟨h4, vs3, F3,
        array64 (hp - 2304#64) ext2b ⋆ R, hgl3, hInv4, swm_to_noext hm4a, ?_⟩)
  refine wp_join0 (fun m' => Q () m') (fun _ m_e hm_e => by
    rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJst m_e hm_e)) fun _ hJs =>
      sw_jnz (fun _ => ?_) fun _ => head_wp_jump rfl rfl (hJs m4a (hQ h4 ext2b vs3 F3 m4a
        ⟨hm6_2b, h04_core, hfl03, hgl3⟩ (ctx.2.2.2.2.2.2.2.2 hSw04 hVs03) hInv4 hm4a))
  refine head_wp_call rfl (hGet64 _ _ _ _ ⟨h4, vs3, F3, array64 (hp - 2304#64) ext2b ⋆ R, hgl3,
    hInv4, swm_to_noext hm4a, ?_⟩)
  let rseq0 := if (60#64 : BitVec 64).toNat < 63 then extGet64Val vs3.glue_used 60 else 0#64
  refine head_wp_add rfl rfl <| head_wp_call rfl (hSet64 _ _ _ _ ⟨h4, vs3, F3,
    array64 (hp - 2304#64) ext2b ⋆ R, hgl3, hInv4, swm_to_noext hm4a, ?_⟩)
  intro m7; dsimp only; intro hInv6 hm7
  have ⟨hgu6_len, hgu6_pre⟩ := gu_set64_upd hgl3 (idx := 60#64) (val := rseq0 + 1#64)
    (by decide) (by decide)
  let gu6 := if (60#64 : BitVec 64).toNat < 63 then extSet64List vs3.glue_used 60 (rseq0 + 1#64)
    else vs3.glue_used
  let vs6 := { vs3 with glue_used := gu6 }
  have hVs06 : PVs vs vs6 := ctx.2.2.2.2.2.1 hVs03 (ctx.2.2.2.2.2.2.1 hgl3 hgu6_len hgu6_pre)
  refine wp_join_state (ts := [i64]) (fun q => (q, ())) (fun _ m' => m' = m7) ?_
    fun _ hJq => head_wp_not_bits rfl <| head_wp_sub rfl rfl <| sw_jnz
      (fun _ => head_wp_not_bits rfl <| head_wp_jump rfl rfl (hJq _ m7 rfl))
      fun _ => head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJq _ m7 rfl)
  intro _ _ m7' hm7'; subst m7'; rw [Blocks.get_here]; dsimp only
  refine head_wp_call rfl (hLog _ _ _ _ fun lg => head_wp_call rfl (hMul _ _ _ _ fun _ =>
    head_wp_call rfl (hTo _ _ _ _ fun rlen => wp_join_state (ts := [i64]) (fun r => (r, ()))
      (fun _ m' => m' = m7) ?_ fun _ hJrl => sw_jnz
        (fun _ => head_wp_jump rfl rfl (hJrl 10#64 m7 rfl))
        fun _ => head_wp_jump rfl rfl (hJrl rlen m7 rfl))))
  intro _ rlen1 m8 hm8; subst m8; rw [Blocks.get_here]; dsimp only
  refine head_wp_call rfl (hMul _ _ _ _ fun _ => head_wp_call rfl (hTo _ _ _ _ fun rdelta =>
    head_wp_call rfl (hSet64 _ _ _ _ ⟨h4, vs6, F3, array64 (hp - 2304#64) ext2b ⋆ R, hgu6_len,
      hInv6, hm7, ?_⟩)))
  intro m9; dsimp only; intro hInv7 hm9
  have ⟨hgu7_len, hgu7_pre⟩ := gu_set64_upd hgu6_len (idx := 56#64) (val := rlen1)
    (by decide) (by decide)
  let gu7 := if (56#64 : BitVec 64).toNat < 63 then extSet64List gu6 56 rlen1 else gu6
  let vs7 := { vs6 with glue_used := gu7 }
  have hVs07 : PVs vs vs7 := ctx.2.2.2.2.2.1 hVs06 (ctx.2.2.2.2.2.2.1 hgu6_len hgu7_len hgu7_pre)
  refine sw_ld_hdr h4.slice_conflicts (swm_of_noext hm9) <| head_wp_add rfl rfl <|
    head_wp_call rfl (hSet64 _ _ _ _ ⟨h4, vs7, F3, array64 (hp - 2304#64) ext2b ⋆ R, hgu7_len,
      hInv7, hm9, ?_⟩)
  intro m10; dsimp only; intro hInv8 hm10
  have ⟨hgu8_len, hgu8_pre⟩ := gu_set64_upd hgu7_len (idx := 58#64) (val := h4.conflicts + rdelta)
    (by decide) (by decide)
  let gu8 := if (58#64 : BitVec 64).toNat < 63 then extSet64List gu7 58 (h4.conflicts + rdelta)
    else gu7
  let vs8 := { vs7 with glue_used := gu8 }
  have hVs08 : PVs vs vs8 := ctx.2.2.2.2.2.1 hVs07 (ctx.2.2.2.2.2.2.1 hgu7_len hgu8_len hgu8_pre)
  exact head_wp_jump rfl rfl (hJs m10 (hQ h4 ext2b vs8 F3 m10 ⟨hm6_2b, h04_core, hfl03, hgu8_len⟩
    (ctx.2.2.2.2.2.2.2.2 hSw04 hVs08) hInv8 (swm_of_noext hm10)))

private theorem kissat_switch_search_mode_to_focused
    {PSw : FullHdr → FullHdr → Prop} {PVs : ArrVals → ArrVals → Prop}
    {POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop}
    {W2a : List (BitVec 64) → List (BitVec 64) → Prop} {WSt : FullHdr → BitVec 64 → Prop}
    {HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    (ctx : SwCtx PSw PVs POut HInv) (Γ : Env)
    (hNlog : Γ.Has "kissat_nlogpown" kissatNlogpownSpec) (hTo : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hSync : Γ.Has "kissat_sync_tier_limits" (swSyncTierSpecWith PSw HInv))
    (hEmaSwap : Γ.Has "kissat_swap_averages" (swEmaSwapSpecGen WSt PSw PVs HInv))
    (hDrInit : Γ.Has "kissat_decision_rate_init" (swDrInitSpecGen W2a HInv))
    (hIlog : Γ.Has "kissat_ilog10" ilog10Spec)
    (hGet64 : Γ.Has "kissat_ext_get64" (swGet64SpecWith HInv))
    (hSet64 : Γ.Has "kissat_ext_set64" (swSet64SpecWith HInv))
    (hLog : Γ.Has "f64u_log10_u64" f64uLog10U64Spec) (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    {hp : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {F R : Mem 64 → Prop} (hst : h.stable ≠ 0#64)
    (hm6 : M6Geom hp ext) (hok : SwitchModeOk h vs) (hInv : HInv hp h vs F)
    (hm : SwMem h hp ext vs F R m)
    (hQ : ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (F' : Mem 64 → Prop) (m' : Mem 64),
      SwitchModePostFlex hp h h' ext' vs vs' → POut h vs h' vs' → HInv hp h' vs' F' →
      SwMem h' hp ext' vs' F' R m' → Q () m') :
    Func.wp Γ kissat_switch_search_mode_body (hp, ()) m Q X := by
  dsimp only [Func.wp, kissat_switch_search_mode_body, Prod.fst, Prod.snd]
  let ModeJoinInv (p : BitVec 64 × BitVec 64) (m1 : Mem 64) : Prop :=
    p.2 = 0#64 ∧ ∃ (h1 : FullHdr) (ext1 : List (BitVec 64)) (vs1 : ArrVals) (F1 : Mem 64 → Prop),
      CoreHdrEq h h1 ∧ PSw h h1 ∧ M6Geom hp ext1 ∧ vs1.flags = vs.flags ∧
      vs1.glue_used.length = 64 ∧ PVs vs vs1 ∧ HInv hp h1 vs1 F1 ∧ SwMem h1 hp ext1 vs1 F1 R m1
  refine wp_join_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
    ModeJoinInv ?_ ?_
  · intro Jm ⟨old_m, new_m⟩ m1 ⟨_, h1, ext1, vs1, F1, h01_core, hSw01, hm6_1,
      hfl1, hgl1, hVs01, hInv1, hm1⟩
    exact switchMode_after_jm ctx Γ hTo hSync hEmaSwap hDrInit hIlog hGet64 hSet64 hLog hMul Jm
      h1 ext1 vs1 F1 h01_core hSw01 hm6_1 hfl1 hgl1 hVs01 hInv1 hm1 hQ
  · intro _ hJm
    refine sw_ld_hdr h.slice_stable hm <| sw_jnz (fun h0 => absurd (beq_iff_eq.mp h0) hst)
      fun _ => sw_ld_hdr h.slice_search_ticks hm <| sw_ld_hdr h.slice_mode_tick_lim hm <|
      sw_jnz (fun _ => head_wp_ret rfl (hQ h ext vs F m ⟨hm6, CoreHdrEq.refl h, rfl,
        hok.glue_used_len⟩ (ctx.2.2.2.2.2.2.2.2 (ctx.2.1 h) (ctx.2.2.2.2.1 vs hok.glue_used_len))
        hInv hm)) fun _ => ?_
    let h1 := h.set_stable 0#64
    refine sw_st_hdr (h' := h1) h.slice_stable (h.set_stable_toBytes 0#64) rfl hm fun _ hm1 =>
      sw_ld_hdr h1.slice_switched hm1 <| head_wp_sext rfl (by decide) <|
      head_wp_lshr_imm (c := 1) rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_call rfl (hNlog _ _ _ _ fun _ => head_wp_call rfl (hMul _ _ _ _ fun _ =>
        head_wp_call rfl (hTo _ _ _ _ fun scaled => ?_)))
    let h1b := h1.set_mode_confl_lim (h.conflicts + scaled)
    let h1c := h1b.set_mode_saved_ticks h.search_ticks
    let h2 := h1c.set_q_search_idx h.q_last
    let QsiInv (m' : Mem 64) : Prop := ∃ qss : BitVec 64,
      SwitchModeHdrMod h (h2.set_q_search_stamp qss) ∧
      SwMem (h2.set_q_search_stamp qss) hp ext vs F R m'
    refine sw_ld_hdr h1.slice_conflicts hm1 <| head_wp_add rfl rfl <|
      sw_st_hdr (h' := h1b) h1.slice_mode_confl_lim (h1.set_mode_confl_lim_toBytes _) rfl hm1
        fun _ hm1b => sw_ld_hdr h1b.slice_search_ticks hm1b <|
      sw_st_hdr (h' := h1c) h1b.slice_mode_saved_ticks (h1b.set_mode_saved_ticks_toBytes _) rfl hm1b
        fun _ hm1c => sw_ld_hdr h1c.slice_q_last hm1c <|
      sw_st_hdr (h' := h2) h1c.slice_q_search_idx (h1c.set_q_search_idx_toBytes _) rfl hm1c
        fun m2 hm2 => wp_join0 QsiInv ?_ ?_
    · intro _ m_qs ⟨qss, hmod_qss, hm_qs⟩; rw [Blocks.get_here]
      exact head_wp_jump rfl rfl (hJm (1#64, 0#64) m_qs ⟨rfl, h2.set_q_search_stamp qss, ext, vs, F,
        CoreHdrEq.of_switchModeHdrMod hmod_qss, ctx.2.2.2.1 hmod_qss, hm6, rfl, hok.glue_used_len,
        ctx.2.2.2.2.1 vs hok.glue_used_len, sw_trans_mod ctx hmod_qss hok.glue_used_len hInv,
        hm_qs⟩)
    · intro _ hJqs
      refine sw_ld_hdr h2.slice_q_search_idx hm2 <| sw_ld_hdr h2.slice_cur_vars hm2 <|
        sw_jnz (fun hql => ?_) fun _ => head_wp_jump rfl rfl (hJqs m2 ⟨h.q_search_stamp,
          switchModeHdrMod_qsi scaled h.q_search_stamp, by
            have hh : h2.set_q_search_stamp h.q_search_stamp = h2 := by cases h; rfl
            rw [hh]; exact hm2⟩)
      have hql_qs : h.q_last.toNat < vs.q_stamp.length :=
        Nat.lt_of_lt_of_le (of_decide_eq_true hql) hok.q_stamp_le
      refine sw_ld_hdr h2.slice_q_stamp hm2 <| sw_ld_hdr h2.slice_q_search_idx hm2 <|
        sw_ld_qs64 hql_qs hm2 <| head_wp_zext rfl (by decide) <|
        sw_st_hdr (h' := h2.set_q_search_stamp _) h2.slice_q_search_stamp
          (h2.set_q_search_stamp_toBytes _) rfl hm2 fun m3 hm3 =>
          head_wp_jump rfl rfl (hJqs m3 ⟨_, switchModeHdrMod_qsi scaled _, hm3⟩)

private def SwModeJoinInv (PSw : FullHdr → FullHdr → Prop) (PVs : ArrVals → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop)
    (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop)
    (p : BitVec 64 × BitVec 64) (m1 : Mem 64) : Prop :=
  p.2 = 1#64 ∧ ∃ (h1 : FullHdr) (ext1 : List (BitVec 64)) (vs1 : ArrVals) (F1 : Mem 64 → Prop),
    CoreHdrEq h h1 ∧ PSw h h1 ∧ M6Geom hp ext1 ∧ vs1.flags = vs.flags ∧
    vs1.glue_used.length = 64 ∧ PVs vs vs1 ∧ HInv hp h1 vs1 F1 ∧ SwMem h1 hp ext1 vs1 F1 R m1

private def SwWmInv (PSw : FullHdr → FullHdr → Prop) (PVs : ArrVals → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop)
    (h1 : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop)
    (_ : BitVec 64) (m' : Mem 64) : Prop :=
  ∃ (hl : BitVec 64) (ext1 : List (BitVec 64)) (h_w : FullHdr) (vs_w : ArrVals)
    (F_w : Mem 64 → Prop),
    CoreHdrEq h1 h_w ∧ PSw h1 h_w ∧ M6Geom hp ext1 ∧ vs_w.flags = vs.flags ∧
    vs_w.heap.length = vs.heap.length ∧ vs_w.pos.length = vs.pos.length ∧
    vs_w.score.length = vs.score.length ∧ vs_w.glue_used.length = 64 ∧ PVs vs vs_w ∧
    HInv hp h_w vs_w F_w ∧ SwMem (h_w.set_heap_len hl) hp ext1 vs_w F_w R m'

private def SwLoopInv (h_w : FullHdr) (hp : BitVec 64) (ext1 : List (BitVec 64))
    (vs_w : ArrVals) (F_w R : Mem 64 → Prop)
    (st : BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32)) (m' : Mem 64) : Prop :=
  st.1.toNat ≤ h_w.cur_vars.toNat ∧ st.2.2.1.length = vs_w.heap.length ∧
  st.2.2.2.length = vs_w.pos.length ∧
  SwMem (h_w.set_heap_len st.2.1) hp ext1 { vs_w with heap := st.2.2.1, pos := st.2.2.2 } F_w R m'

private def SwPsInv (h h1 : FullHdr) (hp : BitVec 64) (ext : List (BitVec 64))
    (vs : ArrVals) (F R : Mem 64 → Prop) (st : BitVec 64 × List (BitVec 32)) (m' : Mem 64) :
    Prop :=
  st.1.toNat ≤ h.cur_vars.toNat ∧ st.2.length = vs.pos.length ∧
  SwMem h1 hp ext { vs with pos := st.2 } F R m'

private def SwJoinVMem (h1 : FullHdr) (hp : BitVec 64) (ext : List (BitVec 64))
    (vs : ArrVals) (F R : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  ∃ (hl' : BitVec 64) (hp' ps' : List (BitVec 32)),
    hp'.length = vs.heap.length ∧ ps'.length = vs.pos.length ∧
    SwMem (h1.set_heap_len hl') hp ext { vs with heap := hp', pos := ps' } F R m'

private def swDummyVal : (t : Ty) → Val t
  | .bool => false | .bits n => 0#n | .float f => 0#f.width
  | .pair a b => (swDummyVal a, swDummyVal b)
private def swDummyTup : (ts : List Ty) → Tup Val ts
  | [] => () | t :: ts => (swDummyVal t, swDummyTup ts)
private def swCallRet : (bs : List Ty) → Tup Val bs
  | [Ty.bits 64] => (1#64, ()) | bs => swDummyTup bs
private def swSkipToJnz (takeTrue : Bool) : Expr Val Cont [] → Expr Val Cont []
  | .let_ (ts := ts) _ k => swSkipToJnz takeTrue (k (swDummyTup ts))
  | .load t _ k => swSkipToJnz takeTrue (k (swDummyVal t))
  | .store _ _ k => swSkipToJnz takeTrue k
  | .jnz _ t e => if takeTrue then t else e
  | e => e
private def swAfterJm : Expr Val Cont [] → Expr Val Cont []
  | @Expr.group _ _ _ [ [Ty.bits 64, Ty.bits 64] ] _ k => k ((fun _ _ => False), ())
  | _ => .ret ()
private def swAfterGroup1 (J : Cont [i64]) : Expr Val Cont [] → Expr Val Cont []
  | .let_ (ts := ts) _ k => swAfterGroup1 J (k (swDummyTup ts))
  | .load t _ k => swAfterGroup1 J (k (swDummyVal t))
  | .store _ _ k => swAfterGroup1 J k
  | @Expr.group _ _ _ [ [Ty.bits 64] ] bodies _ => (bodies (J, ())).get .here (0#64, ())
  | e => e
private def swFeed4 (v0 v1 v2 v3 : BitVec 64) (Jwm : Cont [i64]) :
    Expr Val Cont [] → Expr Val Cont []
  | .let_ (ts := ts) _ k => swFeed4 v0 v1 v2 v3 Jwm (k (swDummyTup ts))
  | .store _ _ k => swFeed4 v0 v1 v2 v3 Jwm k
  | .load (.bits 64) _ k => swFeed4 v1 v2 v3 0#64 Jwm (k v0)
  | .load t _ k => swFeed4 v0 v1 v2 v3 Jwm (k (swDummyVal t))
  | .call _ (bs := bs) _ k => swFeed4 v0 v1 v2 v3 Jwm (k (swCallRet bs))
  | @Expr.group _ _ _ [ [Ty.bits 64] ] _ k => k (Jwm, ())
  | e => e
private def swRmTarget (hp cv fl ptr_hp ptr_ps : BitVec 64) (Jwm : Cont [i64]) :
    Expr Val Cont [] :=
  swSkipToJnz false (swFeed4 cv fl ptr_hp ptr_ps Jwm (swAfterGroup1 (fun _ _ => False)
    (swAfterGroup1 (fun _ _ => False) (swSkipToJnz false (swSkipToJnz true
      (swAfterJm (kissat_switch_search_mode_body Val Cont (hp, ()))))))))

private def swRmSwapExpr (hp hpos hheap cv v : BitVec 64) (last_v p_v : BitVec 32)
    (Js : Cont []) : Expr Val Cont [] :=
  .group (fun _ => Blocks.cons (ts := []) (fun _ => .jump Js ()) Blocks.nil) fun Js_1 =>
    .let_ (Op.mk (.trunc 64 32) (.var v, ())) fun p =>
    .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var last_v, .var p.1, ())) fun p =>
    .jnz (.var p.1)
      (.let_ (Op.mk (.mul i64) (.var v, .imm 4, ())) fun p =>
       .let_ (Op.mk (.add i64) (.var hpos, .var p.1, ())) fun p =>
       .store (t := i32) (.imm 4294967295) (.var p.1)
         (.group (fun _ => Blocks.cons (ts := []) (fun _ => .jump Js_1.1 ()) Blocks.nil) fun Js_2 =>
           .let_ (Op.mk (.zext 32 64) (.var last_v, ())) fun p =>
           .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.1, .var cv, ())) fun p =>
           .jnz (.var p.1)
             (.let_ (Op.mk (.zext 32 64) (.var p_v, ())) fun p =>
              .let_ (Op.mk (.mul i64) (.var p.1, .imm 4, ())) fun p =>
              .let_ (Op.mk (.add i64) (.var hheap, .var p.1, ())) fun p =>
              .store (t := i32) (.var last_v) (.var p.1)
                (.let_ (Op.mk (.zext 32 64) (.var last_v, ())) fun p =>
                 .let_ (Op.mk (.mul i64) (.var p.1, .imm 4, ())) fun p =>
                 .let_ (Op.mk (.add i64) (.var hpos, .var p.1, ())) fun p =>
                 .store (t := i32) (.var p_v) (.var p.1)
                   (.call "kissat_bubble_up" (as := [i64, i32]) (bs := [])
                     (.var hp, .var last_v, ()) fun _ =>
                    .call "kissat_bubble_down" (as := [i64, i32]) (bs := [])
                     (.var hp, .var last_v, ()) fun _ => .jump Js_2.1 ())))
             (.jump Js_2.1 ())))
      (.jump Js_1.1 ())

private theorem switchMode_rm_swap
    {PSw : FullHdr → FullHdr → Prop} {PVs : ArrVals → ArrVals → Prop}
    {POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop}
    {HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    (ctx : SwCtx PSw PVs POut HInv) (Γ : Env)
    (hHeapUp : Γ.Has "kissat_bubble_up" (swHeapStepSpecWith HInv))
    (hHeapDown : Γ.Has "kissat_bubble_down" (swHeapStepSpecWith HInv))
    {hp : BitVec 64} {Q : Post []} {X : XPost} {h h1 : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {F R : Mem 64 → Prop} {Js : Cont []}
    {v hl' : BitVec 64} {hp_l ps1 : List (BitVec 32)} {last_v p_v : BitVec 32} {m_j1 : Mem 64}
    (hok : SwitchModeOk h vs) (hc1 : h.CfgEq h1) (h1_cv : h1.cur_vars = h.cur_vars)
    (hInv1 : HInv hp h1 vs F) (hJs : ∀ m' : Mem 64, SwJoinVMem h1 hp ext vs F R m' → Js () m')
    (hhp_l : hp_l.length = vs.heap.length) (hps1 : ps1.length = vs.pos.length)
    (hv_pos : v.toNat < vs.pos.length) (hpv_hp : p_v.toNat < hp_l.length)
    (hm_j1 : SwMem (h1.set_heap_len hl') hp ext { vs with heap := hp_l, pos := ps1 } F R m_j1) :
    wp Γ Q X (swRmSwapExpr hp h.pos h.heap h.cur_vars v last_v p_v Js) m_j1 := by
  dsimp only [swRmSwapExpr]
  let h_dec := h1.set_heap_len hl'
  have hhp_eq : h_dec.heap = h.heap := congrArg FullHdrCfg.heap hc1
  have hps_eq : h_dec.pos = h.pos := congrArg FullHdrCfg.pos hc1
  refine wp_join0 (SwJoinVMem h1 hp ext vs F R)
    (fun _ m_j2 h_j2 => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs m_j2 h_j2))
    fun _ hJs_2 => head_wp_trunc rfl (by decide) <| sw_jnz (fun _ => ?_)
      fun _ => head_wp_jump rfl rfl (hJs_2 m_j1 ⟨hl', hp_l, ps1, hhp_l, hps1, hm_j1⟩)
  refine sw_st_ps64 hps_eq (hps1.symm ▸ hv_pos) hm_j1 fun m_p2 hm_p2 => ?_
  let ps2 := ps1.set v.toNat 4294967295#32
  have hps2 : ps2.length = vs.pos.length := List.length_set.trans hps1
  refine wp_join0 (SwJoinVMem h1 hp ext vs F R)
    (fun _ m_j2 h_j2 => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs_2 m_j2 h_j2))
    fun _ hJs2 => head_wp_zext rfl (by decide) <| sw_jnz (fun hlast_u => ?_)
      fun _ => head_wp_jump rfl rfl (hJs2 m_p2 ⟨hl', hp_l, ps2, hhp_l, hps2, hm_p2⟩)
  have hlast_lt : last_v.toNat < h.cur_vars.toNat := sw_sw64 last_v ▸ of_decide_eq_true hlast_u
  refine sw_st_hp32 hhp_eq (by exact hpv_hp) hm_p2 fun _ hm_h2 =>
    sw_st_ps32 hps_eq (by exact hps2.symm ▸ Nat.lt_of_lt_of_le hlast_lt hok.pos_le) hm_h2
      fun m_p3 hm_p3 => ?_
  let hp_2 := hp_l.set p_v.toNat last_v; let ps_3 := ps2.set last_v.toNat p_v
  have hhp_2 : hp_2.length = vs.heap.length := List.length_set.trans hhp_l
  have hps_3 : ps_3.length = vs.pos.length := List.length_set.trans hps2
  let vs_23 : ArrVals := { vs with heap := hp_2, pos := ps_3 }
  have hInv_23 : HInv hp h_dec vs_23 F := sw_trans_hp_ps ctx
    (switchModeHdrMod_set_heap_len (switchModeHdrMod_refl h1) hl') hhp_2 hps_3 hok.glue_used_len
    hInv1
  refine head_wp_call rfl (hHeapUp _ _ _ _ ⟨h_dec, vs_23, F, array64 (hp - 2304#64) ext ⋆ R,
    heapOk_of_switch (vs := vs) hok h1_cv hhp_2 hps_3, hInv_23, swm_to_noext hm_p3, ?_⟩)
  intro hp_u ps_u m_u hhp_u hps_u; dsimp only; intro hInv_u hm_u
  refine head_wp_call rfl (hHeapDown _ _ _ _ ⟨h_dec, { vs_23 with heap := hp_u, pos := ps_u }, F,
    array64 (hp - 2304#64) ext ⋆ R,
    heapOk_of_switch (vs := vs) hok h1_cv (hhp_u.trans hhp_2) (hps_u.trans hps_3), hInv_u, hm_u,
    ?_⟩)
  intro hp_d ps_d m_d hhp_d hps_d; dsimp only; intro _ hm_d
  exact head_wp_jump rfl rfl (hJs2 m_d ⟨hl', hp_d, ps_d, hhp_d.trans (hhp_u.trans hhp_2),
    hps_d.trans (hps_u.trans hps_3), swm_of_noext hm_d⟩)

private def SwRmLoopInv (h h1 : FullHdr) (hp : BitVec 64) (ext1 : List (BitVec 64))
    (vs : ArrVals) (F R : Mem 64 → Prop)
    (st : BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32)) (m' : Mem 64) : Prop :=
  st.1.toNat ≤ h.cur_vars.toNat ∧ st.2.2.1.length = vs.heap.length ∧
  st.2.2.2.length = vs.pos.length ∧
  SwMem (h1.set_heap_len st.2.1) hp ext1 { vs with heap := st.2.2.1, pos := st.2.2.2 } F R m'

private theorem switchMode_stable_rm
    {PSw : FullHdr → FullHdr → Prop} {PVs : ArrVals → ArrVals → Prop}
    {POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop}
    {HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    (ctx : SwCtx PSw PVs POut HInv) (Γ : Env)
    (hHeapUp : Γ.Has "kissat_bubble_up" (swHeapStepSpecWith HInv))
    (hHeapDown : Γ.Has "kissat_bubble_down" (swHeapStepSpecWith HInv))
    {hp : BitVec 64} {Q : Post []} {X : XPost} {h h1 : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {F R : Mem 64 → Prop} {m_wm4 : Mem 64}
    {Jwm : Cont [i64]} (hm6 : M6Geom hp ext) (hok : SwitchModeOk h vs)
    (hc1 : h.CfgEq h1) (h1_cv : h1.cur_vars = h.cur_vars) (hInv1 : HInv hp h1 vs F)
    (hJwm : ∀ (st : BitVec 64) (m' : Mem 64),
      SwWmInv PSw PVs HInv h1 hp vs R st m' → Jwm (st, ()) m')
    (hm_wm4 : SwMem h1 hp ext vs F R m_wm4) :
    wp Γ Q X (swRmTarget hp h.cur_vars h.flags h.heap h.pos Jwm) m_wm4 := by
  dsimp only [swRmTarget, swAfterJm, swSkipToJnz, swAfterGroup1, swFeed4,
    kissat_switch_search_mode_body]
  refine wp_while_state (ts := [i64]) (fun st : BitVec 64 × BitVec 64 × List (BitVec 32) ×
    List (BitVec 32) => (st.1, ())) (fun st => h.cur_vars.toNat - st.1.toNat)
    (SwRmLoopInv h h1 hp ext vs F R) ?_ ?_
  · intro _ hLr
    exact head_wp_jump rfl rfl (hLr (0#64, h1.heap_len, vs.heap, vs.pos) m_wm4
      ⟨Nat.zero_le _, rfl, rfl, (set_heap_len_self h1).symm ▸ hm_wm4⟩)
  · intro _ ⟨v, hl, hp_l, ps_l⟩ m_r ⟨hv_le, hhp_l, hps_l, hm_r⟩ ih
    dsimp only [SwRmLoopInv] at hv_le hhp_l hps_l hm_r ⊢; rw [Blocks.get_here]; dsimp only
    let h_cur := h1.set_heap_len hl
    have hfl_eq : h_cur.flags = h.flags := congrArg FullHdrCfg.flags hc1
    have hhp_eq : h_cur.heap = h.heap := congrArg FullHdrCfg.heap hc1
    have hps_eq : h_cur.pos = h.pos := congrArg FullHdrCfg.pos hc1
    refine sw_jnz (fun hv_u => ?_) fun _ => head_wp_jump rfl rfl (hJwm v m_r ⟨hl, ext, h1,
      { vs with heap := hp_l, pos := ps_l }, F, CoreHdrEq.refl h1, ctx.2.1 h1, hm6, rfl, hhp_l,
      hps_l, rfl, hok.glue_used_len, ctx.2.2.2.2.2.2.2.1 hok.glue_used_len hhp_l hps_l,
      sw_trans_hp_ps ctx (switchModeHdrMod_refl h1) hhp_l hps_l hok.glue_used_len hInv1, hm_r⟩)
    have hv_lt : v.toNat < h.cur_vars.toNat := of_decide_eq_true hv_u
    have hv1_eq : (v + 1#64).toNat = v.toNat + 1 := sw_add1_32 hv_lt hok.cur_vars_lt
    have hv_pos : v.toNat < vs.pos.length := Nat.lt_of_lt_of_le hv_lt hok.pos_le
    refine wp_join0 (SwJoinVMem h1 hp ext vs F R)
      (fun _ m_nx ⟨hl', hp', ps', hhp', hps', hm_nx⟩ => by
        rw [Blocks.get_here]
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl (ih (v + 1#64, hl', hp', ps') m_nx
          (hv1_eq ▸ sw_sub_succ hv_lt) ⟨hv1_eq.symm ▸ Nat.succ_le_of_lt hv_lt, hhp', hps', hm_nx⟩))
      fun _ hJnx => sw_ld_fl (vs := { vs with heap := hp_l, pos := ps_l }) hfl_eq
        (Nat.lt_of_lt_of_le hv_lt hok.flags_le) hm_r <|
        head_wp_and rfl rfl <| sw_jnz (fun _ => ?_)
          fun _ => head_wp_jump rfl rfl (hJnx m_r ⟨hl, hp_l, ps_l, hhp_l, hps_l, hm_r⟩)
    refine sw_ld_hdr h_cur.slice_heap_len hm_r <| sw_ld_ps64 hps_eq (hps_l.symm ▸ hv_pos) hm_r <|
      wp_join0 (SwJoinVMem h1 hp ext vs F R)
        (fun _ m_j h_j => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJnx m_j h_j))
        fun Js hJs => wp_join0 (SwJoinVMem h1 hp ext vs F R)
          (fun _ m_el ⟨hl', hp', ps', hhp', hps', hm_el⟩ => by
            rw [Blocks.get_here]
            exact sw_st_ps64 (h := h1.set_heap_len hl') (congrArg FullHdrCfg.pos hc1)
              (hps'.symm ▸ hv_pos) hm_el fun m_e hm_e => head_wp_jump rfl rfl
                (hJs m_e ⟨hl', hp', ps'.set v.toNat 4294967295#32, hhp',
                  List.length_set.trans hps', hm_e⟩))
          fun _ hJs1 => ?_
    have hNoop : SwJoinVMem h1 hp ext vs F R m_r := ⟨hl, hp_l, ps_l, hhp_l, hps_l, hm_r⟩
    refine sw_jnz (fun hhl_u => sw_jnz (fun hhl_cv => head_wp_zext rfl (by decide) <|
      sw_jnz (fun hpv_u => ?_) (fun _ => head_wp_jump rfl rfl (hJs1 m_r hNoop)))
      (fun _ => head_wp_jump rfl rfl (hJs1 m_r hNoop)))
      fun _ => head_wp_jump rfl rfl (hJs1 m_r hNoop)
    have hhl_pos : 0 < hl.toNat := of_decide_eq_true hhl_u
    have hhl_le : hl.toNat ≤ h.cur_vars.toNat := of_decide_eq_true hhl_cv
    let p_v := ps_l[v.toNat]'(hps_l.symm ▸ hv_pos)
    have hpv_lt : p_v.toNat < hl.toNat := sw_sw64 p_v ▸ of_decide_eq_true hpv_u
    have hpv_hp : p_v.toNat < hp_l.length :=
      hhp_l.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpv_lt hhl_le) hok.heap_le
    refine sw_ld_hp32 hhp_eq hpv_hp hm_r <| head_wp_trunc rfl (by decide) <|
      sw_jnz (fun _ => ?_) fun _ => head_wp_jump rfl rfl (hJs1 m_r hNoop)
    have hhl1_lt : (hl - 1#64).toNat < h.cur_vars.toNat := by
      rw [Common.bv64_sub1_toNat hhl_pos]
      exact Nat.lt_of_lt_of_le (Nat.sub_lt hhl_pos (by decide)) hhl_le
    have hhl1_hp : (hl - 1#64).toNat < hp_l.length :=
      hhp_l.symm ▸ Nat.lt_of_lt_of_le hhl1_lt hok.heap_le
    let hl' := hl - 1#64
    let last_v := hp_l[hl'.toNat]'hhl1_hp
    let h_dec := h1.set_heap_len hl'
    refine head_wp_sub rfl rfl <|
      sw_ld_hp64 (vs := { vs with heap := hp_l, pos := ps_l }) hhp_eq (by exact hhl1_hp) hm_r <|
      head_wp_sub rfl rfl <|
      sw_st_hdr (h' := h_dec) h_cur.slice_heap_len (by
        rw [show h_dec = h_cur.set_heap_len hl' from (set_heap_len_idem h1 hl hl').symm]
        exact h_cur.set_heap_len_toBytes hl') rfl hm_r fun m_dec hm_dec => ?_
    refine wp_join0 (fun m' => ∃ ps1, ps1.length = vs.pos.length ∧
        SwMem h_dec hp ext { vs with heap := hp_l, pos := ps1 } F R m')
      (fun _ m_j1 ⟨ps1, hps1, hm_j1⟩ => by
        rw [Blocks.get_here]
        exact switchMode_rm_swap ctx Γ hHeapUp hHeapDown hok hc1 h1_cv hInv1 hJs
          hhp_l hps1 hv_pos hpv_hp hm_j1)
      fun _ hJs_1 => head_wp_zext rfl (by decide) <| sw_jnz (fun hlast_u => ?_)
        fun _ => head_wp_jump rfl rfl (hJs_1 m_dec ⟨ps_l, hps_l, hm_dec⟩)
    have hlast_lt : last_v.toNat < h.cur_vars.toNat := sw_sw64 last_v ▸ of_decide_eq_true hlast_u
    exact sw_st_ps32 (h := h_dec) (congrArg FullHdrCfg.pos hc1)
      (hps_l.symm ▸ Nat.lt_of_lt_of_le hlast_lt hok.pos_le) hm_dec fun m_s hm_s =>
        head_wp_jump rfl rfl (hJs_1 m_s ⟨ps_l.set last_v.toNat 4294967295#32,
          List.length_set.trans hps_l, hm_s⟩)

private theorem kissat_switch_search_mode_to_stable
    {PSw : FullHdr → FullHdr → Prop} {PVs : ArrVals → ArrVals → Prop}
    {POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop}
    {W2a : List (BitVec 64) → List (BitVec 64) → Prop} {WSt : FullHdr → BitVec 64 → Prop}
    {WWm : List (BitVec 64) → BitVec 64 → Prop}
    {HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop}
    (ctx : SwCtx PSw PVs POut HInv) (Γ : Env)
    (hWm4Get : Γ.Has "kissat_get_watermark4" (swWm4GetSpecGen WWm HInv))
    (hWm4Set : Γ.Has "kissat_set_watermark4" (swWm4SetSpecWith PSw PVs HInv))
    (hHeapUp : Γ.Has "kissat_bubble_up" (swHeapStepSpecWith HInv))
    (hHeapDown : Γ.Has "kissat_bubble_down" (swHeapStepSpecWith HInv))
    (hHeapPush : Γ.Has "kissat_push_heap" (swPushHeapSpecWith HInv))
    (hTo : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hSync : Γ.Has "kissat_sync_tier_limits" (swSyncTierSpecWith PSw HInv))
    (hEmaSwap : Γ.Has "kissat_swap_averages" (swEmaSwapSpecGen WSt PSw PVs HInv))
    (hDrInit : Γ.Has "kissat_decision_rate_init" (swDrInitSpecGen W2a HInv))
    (hIlog : Γ.Has "kissat_ilog10" ilog10Spec)
    (hGet64 : Γ.Has "kissat_ext_get64" (swGet64SpecWith HInv))
    (hSet64 : Γ.Has "kissat_ext_set64" (swSet64SpecWith HInv))
    (hLog : Γ.Has "f64u_log10_u64" f64uLog10U64Spec) (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    {hp : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {F R : Mem 64 → Prop} (hst : h.stable = 0#64)
    (hm6 : M6Geom hp ext) (hok : SwitchModeOk h vs) (hInv : HInv hp h vs F)
    (hm : SwMem h hp ext vs F R m)
    (hQ : ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (F' : Mem 64 → Prop) (m' : Mem 64),
      SwitchModePostFlex hp h h' ext' vs vs' → POut h vs h' vs' → HInv hp h' vs' F' →
      SwMem h' hp ext' vs' F' R m' → Q () m') :
    Func.wp Γ kissat_switch_search_mode_body (hp, ()) m Q X := by
  dsimp only [Func.wp, kissat_switch_search_mode_body, Prod.fst, Prod.snd]
  refine wp_join_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
    (SwModeJoinInv PSw PVs HInv h hp vs R) ?_ ?_
  · intro Jm ⟨old_m, new_m⟩ m1 ⟨_, h1, ext1, vs1, F1, h01_core, hSw01, hm6_1,
      hfl1, hgl1, hVs01, hInv1, hm1⟩
    exact switchMode_after_jm ctx Γ hTo hSync hEmaSwap hDrInit hIlog hGet64 hSet64 hLog hMul Jm
      h1 ext1 vs1 F1 h01_core hSw01 hm6_1 hfl1 hgl1 hVs01 hInv1 hm1 hQ
  · intro _ hJm
    refine sw_ld_hdr h.slice_stable hm <| sw_jnz (fun _ => ?_)
      fun h0 => absurd hst (beq_eq_false_iff_ne.mp h0)
    refine sw_ld_hdr h.slice_conflicts hm <| sw_ld_hdr h.slice_mode_confl_lim hm <|
      sw_jnz (fun _ => head_wp_ret rfl (hQ h ext vs F m ⟨hm6, CoreHdrEq.refl h, rfl,
        hok.glue_used_len⟩ (ctx.2.2.2.2.2.2.2.2 (ctx.2.1 h) (ctx.2.2.2.2.1 vs hok.glue_used_len))
        hInv hm)) fun _ => ?_
    let h_s1 := h.set_stable 1#64
    refine sw_st_hdr (h' := h_s1) h.slice_stable (h.set_stable_toBytes 1#64) rfl hm
      fun m_s1 hm_s1 => wp_join_state (ts := [i64]) (fun d : BitVec 64 => (d, ()))
        (fun _ m' => SwMem h_s1 hp ext vs F R m') ?_
        fun _ hJdt => sw_ld_hdr h_s1.slice_search_ticks hm_s1 <|
          sw_ld_hdr h_s1.slice_mode_saved_ticks hm_s1 <| sw_jnz
            (fun _ => sw_ld_hdr h_s1.slice_search_ticks hm_s1 <|
              sw_ld_hdr h_s1.slice_mode_saved_ticks hm_s1 <| head_wp_sub rfl rfl <|
              head_wp_jump rfl rfl (hJdt _ m_s1 hm_s1))
            fun _ => head_wp_jump rfl rfl (hJdt 0#64 m_s1 hm_s1)
    intro _ dt m_dt hm_dt; dsimp only; rw [Blocks.get_here]; dsimp only
    let h_dt1 := h_s1.set_mode_tick_lim (h.search_ticks + dt)
    let h_dt2 := h_dt1.set_mode_saved_ticks h.search_ticks
    refine sw_ld_hdr h_s1.slice_search_ticks hm_dt <| head_wp_add rfl rfl <|
      sw_st_hdr (h' := h_dt1) h_s1.slice_mode_tick_lim (h_s1.set_mode_tick_lim_toBytes _) rfl hm_dt
        fun _ hm_dt1 => sw_ld_hdr h_dt1.slice_search_ticks hm_dt1 <|
      sw_st_hdr (h' := h_dt2) h_dt1.slice_mode_saved_ticks (h_dt1.set_mode_saved_ticks_toBytes _)
        rfl hm_dt1 fun m_dt2 hm_dt2 => sw_ld_hdr h_dt2.slice_rel_period hm_dt2 <|
      wp_join_state (ts := [i64]) (fun rp : BitVec 64 => (rp, ()))
        (fun _ m' => SwMem h_dt2 hp ext vs F R m') ?_
        fun _ hJrp => sw_ld_hdr h_dt2.slice_rel_limit hm_dt2 <| sw_jnz (fun _ =>
          sw_ld_hdr h_dt2.slice_rel_limit hm_dt2 <| sw_jnz
            (fun _ => sw_ld_hdr h_dt2.slice_rel_limit hm_dt2 <|
              head_wp_jump rfl rfl (hJrp _ m_dt2 hm_dt2))
            fun _ => head_wp_jump rfl rfl (hJrp _ m_dt2 hm_dt2))
          fun _ => head_wp_jump rfl rfl (hJrp _ m_dt2 hm_dt2)
    intro _ rp m_rp hm_rp; rw [Blocks.get_here]; dsimp only
    let h_r1 := h_dt2.set_rel_wait rp; let h_r2 := h_r1.set_rel_u 1#64
    let h_r3 := h_r2.set_rel_v 1#64; let h1 := h_r3.set_rel_trigger 0#64
    have hmod1 : SwitchModeHdrMod h h1 := switchModeHdrMod_stable1 dt rp
    have h01_core : CoreHdrEq h h1 := CoreHdrEq.of_switchModeHdrMod hmod1
    have hc1 : h.CfgEq h1 := h01_core.cfg
    have h1_cv : h1.cur_vars = h.cur_vars := h01_core.cur_vars
    have hInv1 : HInv hp h1 vs F := sw_trans_mod ctx hmod1 hok.glue_used_len hInv
    refine sw_st_hdr (h' := h_r1) h_dt2.slice_rel_wait (h_dt2.set_rel_wait_toBytes rp) rfl hm_rp
      fun _ hm_r1 => sw_st_hdr (h' := h_r2) h_r1.slice_rel_u (h_r1.set_rel_u_toBytes 1#64) rfl hm_r1
      fun _ hm_r2 => sw_st_hdr (h' := h_r3) h_r2.slice_rel_v (h_r2.set_rel_v_toBytes 1#64) rfl hm_r2
      fun _ hm_r3 => sw_st_hdr (h' := h1) h_r3.slice_rel_trigger (h_r3.set_rel_trigger_toBytes 0#64)
        rfl hm_r3 fun m_r4 hm_r4 => sw_ld_hdr h1.slice_cur_vars hm_r4 <|
        sw_ld_hdr h1.slice_flags hm_r4 <| sw_ld_hdr h1.slice_heap hm_r4 <|
        sw_ld_hdr h1.slice_pos hm_r4 <|
        head_wp_call rfl (hWm4Get _ _ _ _ ⟨h1, ext, vs, F, R, hm6, hInv1, hm_r4, ?_⟩)
    intro wm4 _ hm_wm4
    refine wp_join_state (ts := [i64]) (fun v => (v, ()))
      (SwWmInv PSw PVs HInv h1 hp vs R) ?_ ?_
    · intro _ _ m_wm ⟨hl_w, ext1, h_w, vs_w, F_w, h1w_core, hSw1w, hm6_w, hfl_w, hhp_w, hps_w,
        hsc_w, hgl_w, hVs_w, hInv_w, hm_w⟩
      have h0w_core : CoreHdrEq h h_w := h01_core.trans h1w_core
      have hSw0w : PSw h h_w := ctx.2.2.1 (ctx.2.2.2.1 hmod1) hSw1w
      have hw_cv : h_w.cur_vars = h.cur_vars := h0w_core.cur_vars
      rw [Blocks.get_here]
      refine wp_while_state (ts := [i64]) (fun st : BitVec 64 × BitVec 64 × List (BitVec 32) ×
        List (BitVec 32) => (st.1, ())) (fun st => h.cur_vars.toNat - st.1.toNat)
        (SwLoopInv h_w hp ext1 vs_w F_w R)
        (fun _ hLp => head_wp_jump rfl rfl (hLp (0#64, hl_w, vs_w.heap, vs_w.pos) m_wm
          ⟨Nat.zero_le _, rfl, rfl, hm_w⟩)) ?_
      intro _ ⟨v, hl, hp_l, ps_l⟩ m_lp ⟨hv_le, hhp_l, hps_l, hm_lp⟩ ih
      dsimp only; rw [Blocks.get_here]; dsimp only
      let h_cur := h_w.set_heap_len hl
      have hcur_cv : h_cur.cur_vars = h.cur_vars := hw_cv
      have hfl_eq : h_cur.flags = h.flags := congrArg FullHdrCfg.flags h0w_core.cfg
      refine sw_jnz (fun hv_u => ?_) fun _ => head_wp_jump rfl rfl (hJm (0#64, 1#64) m_lp ⟨rfl,
        h_cur, ext1, { vs_w with heap := hp_l, pos := ps_l }, F_w,
        h0w_core.trans (CoreHdrEq.set_heap_len h_w hl),
        ctx.2.2.1 hSw0w (ctx.2.2.2.1 (switchModeHdrMod_set_heap_len (switchModeHdrMod_refl h_w)
          hl)), hm6_w, hfl_w, hgl_w,
        ctx.2.2.2.2.2.1 hVs_w (ctx.2.2.2.2.2.2.2.1 hgl_w hhp_l hps_l),
        sw_trans_hp_ps ctx (switchModeHdrMod_set_heap_len (switchModeHdrMod_refl h_w) hl) hhp_l
          hps_l hgl_w hInv_w, hm_lp⟩)
      have hv_lt : v.toNat < h.cur_vars.toNat := of_decide_eq_true hv_u
      have hv1_eq : (v + 1#64).toNat = v.toNat + 1 := sw_add1_32 hv_lt hok.cur_vars_lt
      let vs_cur := { vs_w with heap := hp_l, pos := ps_l }
      refine wp_join0 (SwJoinVMem h_w hp ext1 vs_w F_w R)
        (fun _ m_nx ⟨hl', hp', ps', hhp', hps', hm_nx⟩ => by
          rw [Blocks.get_here]
          exact head_wp_add rfl rfl <| head_wp_jump rfl rfl (ih (v + 1#64, hl', hp', ps') m_nx
            (hv1_eq ▸ sw_sub_succ hv_lt) ⟨hw_cv.symm ▸ hv1_eq.symm ▸ Nat.succ_le_of_lt hv_lt, hhp',
              hps', hm_nx⟩))
        fun _ hJs => sw_ld_fl hfl_eq (hfl_w.symm ▸ Nat.lt_of_lt_of_le hv_lt hok.flags_le) hm_lp <|
          head_wp_and rfl rfl <| sw_jnz (fun _ => ?_)
            fun _ => head_wp_jump rfl rfl (hJs m_lp ⟨hl, hp_l, ps_l, hhp_l, hps_l, hm_lp⟩)
      have hok_p : HeapOk h_cur hp_l ps_l vs_w.score :=
        { cur_vars_lt := hcur_cv ▸ hok.cur_vars_lt
          hp_len := by rw [hcur_cv, hhp_l, hhp_w]; exact hok.heap_le
          ps_len := by rw [hcur_cv, hps_l, hps_w]; exact hok.pos_le
          sc_len := by rw [hcur_cv, hsc_w]; exact hok.score_le }
      have hInv_cur : HInv hp h_cur vs_cur F_w := sw_trans_hp_ps ctx
        (switchModeHdrMod_set_heap_len (switchModeHdrMod_refl h_w) hl) hhp_l hps_l hgl_w hInv_w
      refine head_wp_trunc rfl (by decide) <| head_wp_call rfl (hHeapPush _ _ _ _ ⟨h_cur, vs_cur,
        F_w, array64 (hp - 2304#64) ext1 ⋆ R, hok_p, hInv_cur, swm_to_noext hm_lp, ?_⟩)
      intro hl' hp' ps' m_hp hhp' hps'; dsimp only; intro _ hm_hp
      dsimp only [h_cur] at hm_hp; rw [set_heap_len_idem] at hm_hp
      exact head_wp_jump rfl rfl (hJs m_hp ⟨hl', hp', ps', hhp'.trans hhp_l, hps'.trans hps_l,
        swm_of_noext hm_hp⟩)
    · intro Jwm hJwm
      refine head_wp_and rfl rfl <| sw_jnz (fun _ => ?_) fun _ =>
        switchMode_stable_rm (h := h) ctx Γ hHeapUp hHeapDown hm6 hok hc1 h1_cv hInv1 hJwm hm_wm4
      refine wp_while_state (ts := [i64]) (fun st : BitVec 64 × List (BitVec 32) => (st.1, ()))
        (fun st => h.cur_vars.toNat - st.1.toNat) (SwPsInv h h1 hp ext vs F R)
        (fun _ hLz => head_wp_jump rfl rfl (hLz (0#64, vs.pos) m_r4 ⟨Nat.zero_le _, rfl, hm_wm4⟩))
        ?_
      intro _ ⟨v, ps_l⟩ m_z ⟨hv_le, hps_l, hm_z⟩ ih
      dsimp only; rw [Blocks.get_here]; dsimp only
      refine sw_jnz (fun hv_u => ?_) fun _ => ?_
      · have hv_lt : v.toNat < h.cur_vars.toNat := of_decide_eq_true hv_u
        have hv1_eq : (v + 1#64).toNat = v.toNat + 1 := sw_add1_32 hv_lt hok.cur_vars_lt
        exact sw_st_ps64 (h := h1) (congrArg FullHdrCfg.pos hc1)
          (hps_l.symm ▸ Nat.lt_of_lt_of_le hv_lt hok.pos_le) hm_z fun m_z' hm_z' =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl (ih (v + 1#64, ps_l.set v.toNat 4294967295#32)
            m_z' (hv1_eq ▸ sw_sub_succ hv_lt) ⟨hv1_eq.symm ▸ Nat.succ_le_of_lt hv_lt,
              List.length_set.trans hps_l, hm_z'⟩)
      · let h1_0 := h1.set_heap_len 0#64; let vs_ps := { vs with pos := ps_l }
        have hInv_ps : HInv hp h1_0 vs_ps F := sw_trans_hp_ps ctx
          (switchModeHdrMod_set_heap_len (switchModeHdrMod_refl h1) 0#64) rfl hps_l
          hok.glue_used_len hInv1
        have hSw10 : PSw h1 h1_0 := ctx.2.2.2.1
          (switchModeHdrMod_set_heap_len (switchModeHdrMod_refl h1) 0#64)
        refine sw_st_hdr (h' := h1_0) h1.slice_heap_len (h1.set_heap_len_toBytes 0#64) rfl hm_z
          fun _ hm_z0 => head_wp_or rfl rfl <| head_wp_call rfl (hWm4Set _ _ _ _ ⟨h1_0, ext, vs_ps,
            F, R, hm6, hok.glue_used_len, hInv_ps, hm_z0, ?_⟩)
        intro h_w ext' vs_w F_w m_s h_w_core hSw_w hm6_w _ hgl_w hhp_w hps_w hsc_w _ hfl_w hVs_w
          hInv_w hm_s
        exact head_wp_jump rfl rfl (hJwm v m_s ⟨h_w.heap_len, ext', h_w, vs_w, F_w,
          (CoreHdrEq.set_heap_len h1 0#64).trans h_w_core, ctx.2.2.1 hSw10 hSw_w, hm6_w, hfl_w,
          hhp_w, hps_w.trans hps_l, hsc_w, hgl_w,
          ctx.2.2.2.2.2.1 (ctx.2.2.2.2.2.2.2.1 hok.glue_used_len rfl hps_l) hVs_w, hInv_w,
          (set_heap_len_self h_w).symm ▸ hm_s⟩)

/-! ## 3. Public WP Soundness Theorems -/

/-- Framed soundness proof of `kissat_switch_search_mode` parameterized over `WWm`/`W2a`/`WSt`. -/
public theorem kissat_switch_search_mode_wp_framedGen
    (WWm : List (BitVec 64) → BitVec 64 → Prop)
    (W2a : List (BitVec 64) → List (BitVec 64) → Prop) (WSt : FullHdr → BitVec 64 → Prop)
    (PSw : FullHdr → FullHdr → Prop) (PVs : ArrVals → ArrVals → Prop)
    (POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop)
    (hTrans : ∀ {hp : BitVec 64} {h h' : FullHdr} {vs vs' : ArrVals} {F : Mem 64 → Prop},
      SwitchModeHdrMod h h' → vs'.flags = vs.flags →
      vs'.heap.length = vs.heap.length → vs'.pos.length = vs.pos.length →
      vs'.score.length = vs.score.length → vs'.q_stamp.length = vs.q_stamp.length →
      vs'.glue_used.length = 64 → (∀ a, a ∉ switchModeArrs → vs' a = vs a) →
      HInv hp h vs F → HInv hp h' vs' F)
    (hSwRefl : ∀ h, PSw h h) (hSwTrans : ∀ {a b c}, PSw a b → PSw b c → PSw a c)
    (hSwMod : ∀ {h h'}, SwitchModeHdrMod h h' → PSw h h')
    (hVsRefl : ∀ vs, vs.glue_used.length = 64 → PVs vs vs)
    (hVsTrans : ∀ {a b c}, PVs a b → PVs b c → PVs a c)
    (hVsGu : ∀ {vs gu}, vs.glue_used.length = 64 → gu.length = 64 →
      GuPrefixPres vs.glue_used gu → PVs vs { vs with glue_used := gu })
    (hVsHeap : ∀ {vs hp ps}, vs.glue_used.length = 64 → hp.length = vs.heap.length →
      ps.length = vs.pos.length → PVs vs { vs with heap := hp, pos := ps })
    (hOut : ∀ {h h' vs vs'}, PSw h h' → PVs vs vs' → POut h vs h' vs')
    (Γ : Env)
    (hWm4Get : Γ.Has "kissat_get_watermark4" (swWm4GetSpecGen WWm HInv))
    (hWm4Set : Γ.Has "kissat_set_watermark4" (swWm4SetSpecWith PSw PVs HInv))
    (hHeapUp : Γ.Has "kissat_bubble_up" (swHeapStepSpecWith HInv))
    (hHeapDown : Γ.Has "kissat_bubble_down" (swHeapStepSpecWith HInv))
    (hHeapPush : Γ.Has "kissat_push_heap" (swPushHeapSpecWith HInv))
    (hNlog : Γ.Has "kissat_nlogpown" kissatNlogpownSpec)
    (hTo : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hSync : Γ.Has "kissat_sync_tier_limits" (swSyncTierSpecWith PSw HInv))
    (hEmaSwap : Γ.Has "kissat_swap_averages" (swEmaSwapSpecGen WSt PSw PVs HInv))
    (hDrInit : Γ.Has "kissat_decision_rate_init" (swDrInitSpecGen W2a HInv))
    (hIlog : Γ.Has "kissat_ilog10" ilog10Spec)
    (hGet64 : Γ.Has "kissat_ext_get64" (swGet64SpecWith HInv))
    (hSet64 : Γ.Has "kissat_ext_set64" (swSet64SpecWith HInv))
    (hLog : Γ.Has "f64u_log10_u64" f64uLog10U64Spec) (hMul : Γ.Has "f64u_mul" f64uMulSpec) :
    ∀ xs m Q X, switchModeSpecWith POut HInv xs m Q X →
      Func.wp Γ kissat_switch_search_mode_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, F, R, hm6, hok, hInv, hm, hQ⟩
  let ctx : SwCtx PSw PVs POut HInv :=
    ⟨@hTrans, hSwRefl, @hSwTrans, @hSwMod, hVsRefl, @hVsTrans, @hVsGu, @hVsHeap, @hOut⟩
  by_cases hst : h.stable = 0#64
  · exact kissat_switch_search_mode_to_stable ctx Γ hWm4Get hWm4Set hHeapUp hHeapDown hHeapPush
      hTo hSync hEmaSwap hDrInit hIlog hGet64 hSet64 hLog hMul hst hm6 hok hInv hm hQ
  · exact kissat_switch_search_mode_to_focused ctx Γ hNlog hTo hSync hEmaSwap hDrInit hIlog hGet64
      hSet64 hLog hMul hst hm6 hok hInv hm hQ

/-- Framed soundness proof of `kissat_switch_search_mode` against `switchModeSpecWith`. -/
public theorem kissat_switch_search_mode_wp_framed
    (PSw : FullHdr → FullHdr → Prop) (PVs : ArrVals → ArrVals → Prop)
    (POut : FullHdr → ArrVals → FullHdr → ArrVals → Prop)
    (HInv : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop)
    (hTrans : ∀ {hp : BitVec 64} {h h' : FullHdr} {vs vs' : ArrVals} {F : Mem 64 → Prop},
      SwitchModeHdrMod h h' → vs'.flags = vs.flags →
      vs'.heap.length = vs.heap.length → vs'.pos.length = vs.pos.length →
      vs'.score.length = vs.score.length → vs'.q_stamp.length = vs.q_stamp.length →
      vs'.glue_used.length = 64 → (∀ a, a ∉ switchModeArrs → vs' a = vs a) →
      HInv hp h vs F → HInv hp h' vs' F)
    (hSwRefl : ∀ h, PSw h h) (hSwTrans : ∀ {a b c}, PSw a b → PSw b c → PSw a c)
    (hSwMod : ∀ {h h'}, SwitchModeHdrMod h h' → PSw h h')
    (hVsRefl : ∀ vs, vs.glue_used.length = 64 → PVs vs vs)
    (hVsTrans : ∀ {a b c}, PVs a b → PVs b c → PVs a c)
    (hVsGu : ∀ {vs gu}, vs.glue_used.length = 64 → gu.length = 64 →
      GuPrefixPres vs.glue_used gu → PVs vs { vs with glue_used := gu })
    (hVsHeap : ∀ {vs hp ps}, vs.glue_used.length = 64 → hp.length = vs.heap.length →
      ps.length = vs.pos.length → PVs vs { vs with heap := hp, pos := ps })
    (hOut : ∀ {h h' vs vs'}, PSw h h' → PVs vs vs' → POut h vs h' vs')
    (Γ : Env)
    (hWm4Get : Γ.Has "kissat_get_watermark4" (swWm4GetSpecWith HInv))
    (hWm4Set : Γ.Has "kissat_set_watermark4" (swWm4SetSpecWith PSw PVs HInv))
    (hHeapUp : Γ.Has "kissat_bubble_up" (swHeapStepSpecWith HInv))
    (hHeapDown : Γ.Has "kissat_bubble_down" (swHeapStepSpecWith HInv))
    (hHeapPush : Γ.Has "kissat_push_heap" (swPushHeapSpecWith HInv))
    (hNlog : Γ.Has "kissat_nlogpown" kissatNlogpownSpec)
    (hTo : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hSync : Γ.Has "kissat_sync_tier_limits" (swSyncTierSpecWith PSw HInv))
    (hEmaSwap : Γ.Has "kissat_swap_averages" (swEmaSwapSpecWith PSw PVs HInv))
    (hDrInit : Γ.Has "kissat_decision_rate_init" (swDrInitSpecWith HInv))
    (hIlog : Γ.Has "kissat_ilog10" ilog10Spec)
    (hGet64 : Γ.Has "kissat_ext_get64" (swGet64SpecWith HInv))
    (hSet64 : Γ.Has "kissat_ext_set64" (swSet64SpecWith HInv))
    (hLog : Γ.Has "f64u_log10_u64" f64uLog10U64Spec) (hMul : Γ.Has "f64u_mul" f64uMulSpec) :
    ∀ xs m Q X, switchModeSpecWith POut HInv xs m Q X →
      Func.wp Γ kissat_switch_search_mode_body xs m Q X :=
  kissat_switch_search_mode_wp_framedGen (fun ext r => r = wm4Read ext) M6ExtW2aPres
    (fun h' nm => h'.stable = if nm ≠ 0#64 then 1#64 else 0#64) PSw PVs POut HInv @hTrans
    hSwRefl @hSwTrans @hSwMod hVsRefl @hVsTrans @hVsGu @hVsHeap @hOut Γ
    hWm4Get hWm4Set hHeapUp hHeapDown hHeapPush hNlog hTo hSync hEmaSwap hDrInit
    hIlog hGet64 hSet64 hLog hMul

/-- Soundness proof of `kissat_switch_search_mode` against `switchModeSpec`. -/
public theorem kissat_switch_search_mode_wp (Γ : Env)
    (hWm4Get : Γ.Has "kissat_get_watermark4" getWatermark4Spec)
    (hWm4Set : Γ.Has "kissat_set_watermark4" setWatermark4Spec)
    (hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    (hHeapDown : Γ.Has "kissat_bubble_down" bubbleDownSpec)
    (hHeapPush : Γ.Has "kissat_push_heap" pushHeapSpec)
    (hNlog : Γ.Has "kissat_nlogpown" kissatNlogpownSpec)
    (hTo : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hSync : Γ.Has "kissat_sync_tier_limits" syncTierLimitsSpec)
    (hEmaSwap : Γ.Has "kissat_swap_averages" swapAveragesSpec)
    (hDrInit : Γ.Has "kissat_decision_rate_init" decisionRateInitSpec)
    (hIlog : Γ.Has "kissat_ilog10" ilog10Spec)
    (hGet64 : Γ.Has "kissat_ext_get64" extGet64Spec)
    (hSet64 : Γ.Has "kissat_ext_set64" extSet64Spec)
    (hLog : Γ.Has "f64u_log10_u64" f64uLog10U64Spec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec) :
    ∀ xs m Q X, switchModeSpec xs m Q X →
      Func.wp Γ kissat_switch_search_mode_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hok, hm, hQ⟩
  refine kissat_switch_search_mode_wp_framed
    SwitchModeHdrMod SwitchVsEq (fun h vs h' vs' => SwitchModeHdrMod h h' ∧ SwitchVsEq vs vs')
    (fun _ _ _ F => F = emp) (fun _ _ _ _ _ _ _ _ rfl => rfl)
    switchModeHdrMod_refl (fun a b => SwitchModeHdrMod.trans a b) id
    (fun _ hgl => SwitchVsEq.refl hgl) (fun a b => SwitchVsEq.trans a b)
    (fun hgl hlen hpre => ⟨rfl, rfl, rfl, rfl, rfl, hlen, hpre, fun _ ha => sw_other_gu ha⟩)
    (fun hgl hhp hps => ⟨hhp, hps, rfl, rfl, rfl, hgl, guPres_refl _,
      fun _ ha => sw_other_hp_ps ha⟩)
    (fun a b => ⟨a, b⟩)
    Γ (swWm4Get_of_small hWm4Get) (swWm4Set_of_small hWm4Set) (swHeapUp_of_small hHeapUp)
    (swHeapDown_of_small hHeapDown) (swPushHeap_of_small hHeapPush) hNlog hTo
    (swSyncTier_of_small hSync) (swEmaSwap_of_small hEmaSwap) (swDrInit_of_small hDrInit) hIlog
    (swGet64_of_small hGet64) (swSet64_of_small hSet64) hLog hMul
    (hp, ()) m Q X ⟨h, ext, vs, emp, R, hm6, hok, rfl, by simp only [sep_emp]; exact hm, ?_⟩
  intro h' ext' vs' F' m' hflex ⟨hmod, hvs⟩ rfl hm'
  exact hQ h' ext' vs' m' ⟨hflex.m6, switchModeHdrMod_to_post hmod, hvs.2.2.2.2.2.2.1,
    hvs.2.2.2.2.2.1, hvs.1, hvs.2.1, ⟨hvs.2.2.1, hvs.2.2.2.1, hvs.2.2.2.2.1⟩,
    hvs.2.2.2.2.2.2.2⟩ (by simp only [sep_emp] at hm'; exact hm')

end LeanQbe.T.Examples.Kissat.Proofs.Restart
