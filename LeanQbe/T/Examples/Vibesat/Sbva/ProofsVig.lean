/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Vibesat.Sbva.Src
public import LeanQbe.T.Examples.Vibesat.Sbva.Spec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.ListSimp

/-!
# FrameCalc WP Proofs for SBVA 3-Hop VIG Helpers (`Vibesat.Sbva.ProofsVig`)

Verifies (`<= std3`, `0` sorry):
- `vibesat_sbva_vig3_build_wp`: `5`-array 2-hop VIG score table builder in `work_stk2`.
- `vibesat_sbva_vig3_eval_wp`: strictly read-only `4`-array 3-hop VIG score evaluator.
- `vibesat_sbva_scan_candidates_wp`: 3-hop VIG tie-breaking wrapper preserving
  `Kissat.Spec.Factor.factorScanCandidatesSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Vibesat.Sbva.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Vibesat.Sbva.Src LeanQbe.T.Examples.Vibesat.Sbva.Spec

/-! ## 1. Pure BitVec, Zero-Grind `i32` Array Load/Store, & Footprint Helpers -/

private structure Hide (P : Prop) : Prop where val : P
private theorem bv64_mul4_eq (idx : BitVec 64) :
    idx * 4#64 = BitVec.ofNat 64 (4 * idx.toNat) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]
private theorem cell_i32_eq_bytes (a : BitVec 64) (v : BitVec 32) :
    cell (t := i32) a v = bytes a (Int.toBytes 4 v.toInt) := by
  unfold cell bytes toBits; simp only [Ty.bytes, Ty.size, BitVec.setWidth_eq]
private theorem wp_load_i32_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b idx : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (array (t := i32) b xs ⋆ R) m) (hidx : idx.toNat < xs.length)
    (hcont : ∀ v : BitVec 32, v = xs[idx.toNat]'hidx → wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 (.var (b + idx * 4#64)) k) m := by
  have hsp := (array_isArray i32 4 rfl).split_mul_at b (b + idx * 4#64) xs idx.toNat
    (by rw [bv64_mul4_eq]) hidx
  rw [hsp, cell_i32_eq_bytes] at hm
  have hcell : (bytes (b + idx * 4#64) (Int.toBytes 4 (xs[idx.toNat]'hidx).toInt) ⋆
      (array (t := i32) b (xs.take idx.toNat) ⋆ array (t := i32)
        (b + BitVec.ofNat 64 (4 * idx.toNat + 4)) (xs.drop (idx.toNat + 1)) ⋆ R)) m := by fperm hm
  exact FC.C0Stepper.wp_load_of Γ Q X i32 (.var (b + idx * 4#64)) k m (xs[idx.toNat]'hidx)
    (FC.C0Stepper.loadVal_toBytes_bv_of_bytes hcell FC.C0Stepper.ty_bytes_le_u64_4) (hcont _ rfl)
private theorem wp_load_i32_any {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b idx : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (array (t := i32) b xs ⋆ R) m) (hidx : idx.toNat < xs.length)
    (hcont : ∀ v : BitVec 32, wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 (.var (b + idx * 4#64)) k) m := wp_load_i32_eq hm hidx fun v _ => hcont v
private theorem wp_load_i32_sep {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b idx : BitVec 64} {xs : List (BitVec 32)} {k : Val i32 → Expr Val Cont rs}
    (hm : ∃ R, (array (t := i32) b xs ⋆ R) m) (hidx : idx.toNat < xs.length)
    (hcont : ∀ v : BitVec 32, wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 (.var (b + idx * 4#64)) k) m :=
  let ⟨_, hR⟩ := hm; wp_load_i32_any hR hidx hcont
private theorem wp_load_i32_sep_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b idx : BitVec 64} {xs : List (BitVec 32)} {k : Val i32 → Expr Val Cont rs}
    (hm : ∃ R, (array (t := i32) b xs ⋆ R) m) (hidx : idx.toNat < xs.length)
    (hcont : ∀ v : BitVec 32, v = xs[idx.toNat]'hidx → wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 (.var (b + idx * 4#64)) k) m :=
  let ⟨_, hR⟩ := hm; wp_load_i32_eq hR hidx hcont
private theorem wp_store_i32_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b idx : BitVec 64} {v : Arg Val i32} {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hm : (array (t := i32) b xs ⋆ R) m) (hidx : idx.toNat < xs.length)
    (hcont : ∀ m' : Mem 64, (array (t := i32) b (xs.set idx.toNat v.val) ⋆ R) m' →
      wp Γ Q X k m') : wp Γ Q X (.store v (.var (b + idx * 4#64)) k) m := by
  have haddr : b + idx * 4#64 = b + BitVec.ofNat 64 (4 * idx.toNat) := by rw [bv64_mul4_eq]
  have hsp := (array_isArray i32 4 rfl).split_mul_at b (b + idx * 4#64) xs idx.toNat haddr hidx
  have hsr := (array_isArray i32 4 rfl).split_replace_mul_at b (b + idx * 4#64) xs v.val
    idx.toNat haddr hidx
  rw [hsp, cell_i32_eq_bytes] at hm
  have hcell : (bytes (b + idx * 4#64) (Int.toBytes 4 (xs[idx.toNat]'hidx).toInt) ⋆
      (array (t := i32) b (xs.take idx.toNat) ⋆ array (t := i32)
        (b + BitVec.ofNat 64 (4 * idx.toNat + 4)) (xs.drop (idx.toNat + 1)) ⋆ R)) m := by fperm hm
  refine FC.C0Stepper.wp_store_i32_sep Γ Q X v (.var (b + idx * 4#64)) k m
    (Int.toBytes 4 (xs[idx.toNat]'hidx).toInt) _ hcell (Int.toBytes_length 4 _) fun hst => ?_
  apply hcont; rw [hsr, cell_i32_eq_bytes]; fperm hst
private theorem wp_store_i32_any {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b idx : BitVec 64} {v : Arg Val i32} {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hm : (array (t := i32) b xs ⋆ R) m) (hidx : idx.toNat < xs.length)
    (hcont : ∀ (xs' : List (BitVec 32)) (m' : Mem 64), xs'.length = xs.length →
      (array (t := i32) b xs' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v (.var (b + idx * 4#64)) k) m :=
  wp_store_i32_eq hm hidx fun m' hm' => hcont _ m' (List.length_set ..) hm'
private theorem bv64_dv_mul_csz_ne_zero (d0 d1 csz : BitVec 32)
    (hlo : 2 ≤ csz.toNat) (hhi : csz.toNat ≤ 8) :
    (BitVec.setWidth 64 d0 + BitVec.setWidth 64 d1 + 1#64) * BitVec.setWidth 64 csz ≠ 0#64 := by
  have hdv : (BitVec.setWidth 64 d0 + BitVec.setWidth 64 d1 + 1#64).toNat =
      d0.toNat + d1.toNat + 1 := by have := d0.isLt; have := d1.isLt; wnf_omega
  have hcsz : (BitVec.setWidth 64 csz).toNat = csz.toNat := by have := csz.isLt; wnf_omega
  intro h0; have hz := congrArg BitVec.toNat h0; have := d0.isLt; have := d1.isLt
  have hlt : (d0.toNat + d1.toNat + 1) * csz.toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul_left (d0.toNat + d1.toNat + 1) hhi; omega
  rw [BitVec.toNat_mul, hdv, hcsz, Nat.mod_eq_of_lt hlt] at hz
  exact absurd hz (Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega)))
private theorem vig3_ar_j_lt {w0 csz j : BitVec 32} {alen acap : Nat}
    (hle : alen ≤ acap) (h1 : (BitVec.setWidth 64 w0 + 3#64 + BitVec.setWidth 64 csz).toNat ≤ alen)
    (h2 : j.toNat < csz.toNat) (h3 : csz.toNat ≤ 8) :
    (BitVec.setWidth 64 w0 + 3#64 + BitVec.setWidth 64 j).toNat < acap := by
  have := w0.isLt; have := csz.isLt; have := j.isLt; wnf_omega
private theorem vig3_u_lt_mx {u : BitVec 32} {cv mx : Nat}
    (hu : (BitVec.setWidth 64 u).toNat < cv) (hcv : cv ≤ mx) : u.toNat < mx := by
  have : u.toNat < cv := by
    rwa [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans u.isLt (by decide : 2 ^ 32 < 2 ^ 64))] at hu
  exact Nat.lt_of_lt_of_le this hcv
private theorem vig3_hdr_bounds {h : FullHdr} (hb : FactorHdrBounds h) :
    h.max_vars.toNat < 2 * 268435456 ∧ h.arena_len.toNat ≤ h.arena_cap.toNat ∧
    h.wlen.toNat ≤ h.wcap.toNat ∧ h.arena_cap.toNat < 2 * 268435456 ∧
    h.wcap.toNat < 2 * 268435456 ∧ h.cur_vars.toNat ≤ h.max_vars.toNat :=
  ⟨hb.max_vars_lt, hb.arena_len_le, hb.wlen_le, hb.arena_cap_lt, hb.wcap_lt, hb.cur_vars_le⟩
private theorem vig3_build_lens {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h sbvaVig3BuildArrs vs) :
    vs.watch_vec.length = 4 * h.max_vars.toNat ∧ vs.repr.length = 2 * h.max_vars.toNat ∧
    vs.arena.length = h.arena_cap.toNat ∧ vs.watch_stk.length = h.wcap.toNat ∧
    vs.work_stk2.length = 2 * h.max_vars.toNat :=
  ⟨hlen .watch_vec (by decide), hlen .repr (by decide), hlen .arena (by decide),
   hlen .watch_stk (by decide), hlen .work_stk2 (by decide)⟩
private abbrev Vig3BuildRest (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.repr vs.repr ⋆
    array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆ R
private abbrev Vig3EvalMem (hp : BitVec 64) (h : FullHdr)
    (wvec ar wstk w2 : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.arena ar ⋆
    array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.work_stk2 w2
fc_unfold Vig3EvalMem
local fc_simp_set! sbvaArrSimp := [
  sbvaVig3BuildArrs, sbvaVig3EvalArrs, ArrSet.cons, ArrSet.nil, sep_emp
]
private theorem vig3BuildMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs vs ⋆ R) m) :
    (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ Vig3BuildRest hp h vs R) m := by
  fsimp [sbvaArrSimp] at hm; simp only [arrset_simp] at hm; fperm hm
private theorem vig3BuildMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {w2' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.work_stk2 w2' ⋆ Vig3BuildRest hp h vs R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs (vs.set .work_stk2 w2') ⋆ R) m := by
  fsimp [sbvaArrSimp]; simp only [arrset_simp]; fperm hm
private theorem vig3EvalMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h sbvaVig3EvalArrs vs ⋆ R) m) :
    (Vig3EvalMem hp h vs.watch_vec vs.arena vs.watch_stk vs.work_stk2 ⋆ R) m := by
  fsimp [sbvaArrSimp] at hm; simp only [arrset_simp] at hm; fperm [Vig3EvalMem] hm
private theorem vig3_build_hdr_only {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {w2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.work_stk2 w2 ⋆ Vig3BuildRest hp h vs R) m) :
    ∃ R', (Eq (h.At hp) ⋆ R') m := ⟨_, by fperm hm⟩
private theorem vig3_eval_parts {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Vig3EvalMem hp h vs.watch_vec vs.arena vs.watch_stk vs.work_stk2 ⋆ R) m) :
    (∃ R', (Eq (h.At hp) ⋆ R') m) ∧ (∃ R', (array (t := i32) h.watch_vec vs.watch_vec ⋆ R') m) ∧
    (∃ R', (array (t := i32) h.arena vs.arena ⋆ R') m) ∧
    (∃ R', (array (t := i32) h.watch_stk vs.watch_stk ⋆ R') m) ∧
    (∃ R', (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R') m) :=
  ⟨⟨_, by fperm [Vig3EvalMem] hm⟩, ⟨_, by fperm [Vig3EvalMem] hm⟩,
   ⟨_, by fperm [Vig3EvalMem] hm⟩, ⟨_, by fperm [Vig3EvalMem] hm⟩,
   ⟨_, by fperm [Vig3EvalMem] hm⟩⟩
private theorem wp_load_wv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {hp idx : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {w2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i32 → Expr Val Cont rs}
    (hm : (array (t := i32) h.work_stk2 w2 ⋆ Vig3BuildRest hp h vs R) m)
    (hidx : idx.toNat < vs.watch_vec.length) (hc : ∀ v : BitVec 32, wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 (.var (h.watch_vec + idx * 4#64)) k) m :=
  wp_load_i32_any (by fperm hm) hidx hc
private theorem wp_load_deg {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {hp idx : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {w2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i32 → Expr Val Cont rs}
    (hm : (array (t := i32) h.work_stk2 w2 ⋆ Vig3BuildRest hp h vs R) m)
    (hidx : idx.toNat < vs.repr.length) (hc : ∀ v : BitVec 32, wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 (.var (h.repr + idx * 4#64)) k) m := wp_load_i32_any (by fperm hm) hidx hc
private theorem wp_load_ar {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {hp idx : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {w2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i32 → Expr Val Cont rs}
    (hm : (array (t := i32) h.work_stk2 w2 ⋆ Vig3BuildRest hp h vs R) m)
    (hidx : idx.toNat < vs.arena.length) (hc : ∀ v : BitVec 32, wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 (.var (h.arena + idx * 4#64)) k) m := wp_load_i32_any (by fperm hm) hidx hc
private theorem wp_load_ws {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {hp idx : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {w2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i32 → Expr Val Cont rs}
    (hm : (array (t := i32) h.work_stk2 w2 ⋆ Vig3BuildRest hp h vs R) m)
    (hidx : idx.toNat < vs.watch_stk.length) (hc : ∀ v : BitVec 32, wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 (.var (h.watch_stk + idx * 4#64)) k) m :=
  wp_load_i32_any (by fperm hm) hidx hc
private abbrev Vig3Inv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ w2 : List (BitVec 32), w2.length = vs.work_stk2.length ∧
    (array (t := i32) h.work_stk2 w2 ⋆ Vig3BuildRest hp h vs R) m
local fc_recipe! sat_join := "
  fsteps_straight
  refine wp_join_same_uncond (fun _ ⟨_, ()⟩ => ?_)
    (fun _ h => by fguard <;> (fsteps_straight; exact h _))
  try dsimp only [Blocks.get]; fsteps_straight"
local fc_recipe! clamp_join (k lim hlimW hlimK) := "
  fsteps_straight
  refine wp_join_same (fun (l, ()) => l.toNat ≤ wsz.toNat ∧ l.toNat ≤ $k)
    (fun _ ⟨$lim, ()⟩ ⟨$hlimW, $hlimK⟩ => ?_)
    (fun _ h => by fguard <;> (fsteps_straight; exact h _ ⟨by wnf_omega, by wnf_omega⟩))
  dsimp only [Blocks.get]; fsteps_straight"
local fc_recipe! hop1_store (hm hw hJ) := "
  fsteps_straight
  refine wp_join_group (fun _ m2 => Vig3Inv hp h vs R m2)
    (fun _ ⟨n1d, ()⟩ m2 ⟨w2b, hw2b, hm2⟩ => by
      dsimp only [Blocks.get]; fsteps_straight
      refine wp_load_i32_any hm2 (by wnf_omega) fun _ => ?_
      frecipe sat_join; refine wp_store_i32_any hm2 (by wnf_omega) fun w2c m3 hw2c hm3 => ?_
      fsteps_straight; exact $hJ (n1d, ()) m3 ⟨w2c, hw2c.trans hw2b, hm3⟩)
    (fun Ji hJi => ?_)
  fsteps_straight; refine wp_load_i32_any $hm (by wnf_omega) fun _ => ?_
  fguard
  · fguard => hn1_16 _
    · fguard => hn1_cv _
      · fsteps_straight; refine wp_store_i32_any $hm (by wnf_omega) fun w2x m2 hw2x hm2 => ?_
        fsteps_straight; exact hJi _ m2 ⟨w2x, hw2x.trans $hw, hm2⟩
      all_goals (fsteps_straight; exact hJi _ _ ⟨_, $hw, $hm⟩)
    all_goals (fsteps_straight; exact hJi _ _ ⟨_, $hw, $hm⟩)
  all_goals (fsteps_straight; exact hJi _ _ ⟨_, $hw, $hm⟩)"
local fc_recipe! hop2_store (hm hw hJ) := "
  fsteps_straight; refine wp_load_i32_any $hm (by wnf_omega) fun _ => ?_
  frecipe sat_join; refine wp_store_i32_any $hm (by wnf_omega) fun w2x m2 hw2x hm2 => ?_
  fsteps_straight; exact $hJ m2 ⟨w2x, hw2x.trans $hw, hm2⟩"
local fc_recipe! jinv1 (hOuter hJ) := "
  fsteps_straight; refine wp_join_group (fun _ m2 => Vig3Inv hp h vs R m2)
    (fun _ ⟨v, ()⟩ m2 hv => by
      dsimp only [Blocks.get]; fsteps_straight; exact $hOuter (v, ()) m2 hv) (fun $hJ _ => ?_)"
local fc_recipe! jinv0 (hOuter hJ) := "
  fsteps_straight; refine wp_join0 (Vig3Inv hp h vs R)
    (fun _ m2 hi => by dsimp only [Blocks.get]; fsteps_straight; exact $hOuter m2 hi)
    (fun $hJ _ => ?_)"
local fc_recipe! jro1 (hOuter hJ) := "
  fsteps_straight; refine wp_join_same_uncond
    (fun _ ⟨v, ()⟩ => by dsimp only [Blocks.get]; fsteps_straight; exact $hOuter (v, ()))
    (fun $hJ _ => ?_)"

/-! ## 2. `vibesat_sbva_vig3_hop1_lit`, `hop2_lit`, and `build` WP Proofs -/

public theorem vibesat_sbva_vig3_hop1_lit_wp (Γ : Env) :
    ∀ a m Q X, sbvaVig3Hop1Spec a m Q X → Func.wp Γ vibesat_sbva_vig3_hop1_lit_body a m Q X := by
  rintro ⟨hp, sl, v0, n1_0, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm_raw, hQ⟩
  have hm := vig3BuildMem_of_arrSet hm_raw; clear hm_raw
  obtain ⟨hwvec_len, hdeg_len, har_len, hwstk_len, hw2_len⟩ := vig3_build_lens hlen
  obtain ⟨hmx_lt, hal_le, hwl_le, hac_lt, hwc_lt, hcv_le⟩ := vig3_hdr_bounds hb
  obtain ⟨Rh, hm_hdr⟩ := vig3_build_hdr_only hm
  have hret0 : Q (n1_0, ()) m := hQ n1_0 vs.work_stk2 m rfl (vig3BuildMem_to_arrSet hm)
  clear hb hlen; unfold Func.wp vibesat_sbva_vig3_hop1_lit_body
  have hmBox : Hide _ := ⟨hm⟩; clear hm
  sym =>
    fsteps_nogrp
    all_goals try (tactic => exact hret0)
    · tactic =>
        have hm := hmBox.val; clear hmBox hm_hdr Rh
        have hsl_lt : sl.toNat < 2 * h.cur_vars.toNat := by wnf_omega
        fsteps_straight; refine wp_load_wv hm (by wnf_omega) fun off => ?_
        fsteps_straight; refine wp_load_wv hm (by wnf_omega) fun wsz => ?_
        fguard_ok hret0 => hoffLe; fguard_ok hret0 => hwszLe; frecipe clamp_join 16 lim hlimW hlim16
        refine wp_loop_inv_mu
          (fun (_n1, wi, ()) m1 => wi.toNat ≤ lim.toNat ∧ Vig3Inv hp h vs R m1)
          (fun (_n1, wi, ()) => lim.toNat - wi.toNat)
          (fun _ hJw => by
            fsteps_straight; exact hJw (n1_0, 0#64, ()) m ⟨Nat.zero_le _, vs.work_stk2, rfl, hm⟩)
          (fun _ ⟨n1a, wi, ()⟩ m1 ⟨hwiLe, w2a, hw2a, hm1⟩ hRec => ?_)
        dsimp only [Blocks.get]; fguard => hwiLt _
        · fsteps_straight; refine wp_load_ws hm1 (by wnf_omega) fun w0 => ?_
          fsteps_straight; refine wp_join_group (fun _ m2 => Vig3Inv hp h vs R m2)
            (fun _ ⟨n1b, ()⟩ m2 hi => by
              dsimp only [Blocks.get]; fsteps_straight
              exact hRec (n1b, wi + 1#64, ()) m2 (by wnf_omega) ⟨by wnf_omega, hi⟩)
            (fun _ hJb => ?_)
          fguard
          · frecipe jinv1 hJb _; rename_i hJ1; fguard => huLt _
            · fguard
              · fsteps_straight; have _ := vig3_u_lt_mx huLt hcv_le
                refine wp_load_deg hm1 (by wnf_omega) fun _ => ?_
                fsteps_straight; refine wp_load_deg hm1 (by wnf_omega) fun _ => ?_
                frecipe hop1_store hm1 hw2a hJ1
              all_goals (fsteps_straight; exact hJ1 _ m1 ⟨w2a, hw2a, hm1⟩)
            all_goals (fsteps_straight; exact hJ1 _ m1 ⟨w2a, hw2a, hm1⟩)
          · frecipe jinv1 hJb _; rename_i hJc; fguard => hw03 _
            · fsteps_straight; refine wp_load_ar hm1 (by wnf_omega) fun _ => ?_
              fsteps_straight; refine wp_load_ar hm1 (by wnf_omega) fun csz => ?_
              frecipe jinv1 hJc _; rename_i hJd; fguard
              · fguard => hcszLo _
                · fguard => hcszHi _
                  · fguard => hw0Csz _
                    · fsteps_straight
                      refine wp_loop_inv_mu (fun (_n1e, _j, ()) m2 => Vig3Inv hp h vs R m2)
                        (fun (_n1e, j, ()) => 8 - j.toNat)
                        (fun _ hJl2 => by
                          fsteps_straight; exact hJl2 (n1a, 0#32, ()) m1 ⟨w2a, hw2a, hm1⟩)
                        (fun _ ⟨n1e, j, ()⟩ m2 ⟨w2b, hw2b, hm2⟩ hRec2 => ?_)
                      dsimp only [Blocks.get]; fguard => hjLt _
                      · fsteps_straight
                        refine wp_load_ar hm2 (har_len ▸ vig3_ar_j_lt hal_le hw0Csz hjLt hcszHi)
                          fun _ => ?_
                        fsteps_straight; refine wp_join_group (fun _ m3 => Vig3Inv hp h vs R m3)
                          (fun _ ⟨n1f, ()⟩ m3 hi => by
                            dsimp only [Blocks.get]; fsteps_straight
                            exact hRec2 (n1f, j + 1#32, ()) m3 (by wnf_omega) hi)
                          (fun _ hJe => ?_)
                        fguard => huLt2 _
                        · fguard
                          · fsteps_straight; have _ := vig3_u_lt_mx huLt2 hcv_le
                            refine wp_load_deg hm2 (by wnf_omega) fun d0 => ?_
                            fsteps_straight; refine wp_load_deg hm2 (by wnf_omega) fun d1 => ?_
                            fsteps_straight
                            · exact bv64_dv_mul_csz_ne_zero d0 d1 csz hcszLo hcszHi
                            frecipe sat_join; frecipe hop1_store hm2 hw2b hJe
                          all_goals (fsteps_straight; exact hJe _ m2 ⟨w2b, hw2b, hm2⟩)
                        all_goals (fsteps_straight; exact hJe _ m2 ⟨w2b, hw2b, hm2⟩)
                      · fsteps_straight; exact hJd (n1e, ()) m2 ⟨w2b, hw2b, hm2⟩
                    all_goals (fsteps_straight; exact hJd _ m1 ⟨w2a, hw2a, hm1⟩)
                  all_goals (fsteps_straight; exact hJd _ m1 ⟨w2a, hw2a, hm1⟩)
                all_goals (fsteps_straight; exact hJd _ m1 ⟨w2a, hw2a, hm1⟩)
              all_goals (fsteps_straight; exact hJd _ m1 ⟨w2a, hw2a, hm1⟩)
            · fsteps_straight; exact hJc _ m1 ⟨w2a, hw2a, hm1⟩
        · fsteps_straight; exact hQ n1a w2a m1 hw2a (vig3BuildMem_to_arrSet hm1)

public theorem vibesat_sbva_vig3_hop2_lit_wp (Γ : Env) :
    ∀ a m Q X, sbvaVig3Hop2Spec a m Q X → Func.wp Γ vibesat_sbva_vig3_hop2_lit_body a m Q X := by
  rintro ⟨hp, l1, v0, v1, w1, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm_raw, hQ⟩
  have hm := vig3BuildMem_of_arrSet hm_raw; clear hm_raw
  obtain ⟨hwvec_len, hdeg_len, har_len, hwstk_len, hw2_len⟩ := vig3_build_lens hlen
  obtain ⟨hmx_lt, hal_le, hwl_le, hac_lt, hwc_lt, hcv_le⟩ := vig3_hdr_bounds hb
  obtain ⟨Rh, hm_hdr⟩ := vig3_build_hdr_only hm
  have hret0 : Q () m := hQ vs.work_stk2 m rfl (vig3BuildMem_to_arrSet hm)
  clear hb hlen; unfold Func.wp vibesat_sbva_vig3_hop2_lit_body
  have hmBox : Hide _ := ⟨hm⟩; clear hm
  sym =>
    fsteps_nogrp
    all_goals try (tactic => exact hret0)
    · tactic =>
        have hm := hmBox.val; clear hmBox hm_hdr Rh
        have hl1_lt : l1.toNat < 2 * h.cur_vars.toNat := by wnf_omega
        fsteps_straight; refine wp_load_wv hm (by wnf_omega) fun off => ?_
        fsteps_straight; refine wp_load_wv hm (by wnf_omega) fun wsz => ?_
        fguard_ok hret0 => hoffLe; fguard_ok hret0 => hwszLe; frecipe clamp_join 8 lim hlimW hlim8
        refine wp_loop_inv_mu (fun (wi, ()) m1 => wi.toNat ≤ lim.toNat ∧ Vig3Inv hp h vs R m1)
          (fun (wi, ()) => lim.toNat - wi.toNat)
          (fun _ hJw => by
            fsteps_straight; exact hJw (0#64, ()) m ⟨Nat.zero_le _, vs.work_stk2, rfl, hm⟩)
          (fun _ ⟨wi, ()⟩ m1 ⟨hwiLe, w2a, hw2a, hm1⟩ hRec => ?_)
        dsimp only [Blocks.get]; fguard => hwiLt _
        · fsteps_straight; refine wp_load_ws hm1 (by wnf_omega) fun w0 => ?_
          fsteps_straight; refine wp_join0 (Vig3Inv hp h vs R)
            (fun _ m2 hi => by
              dsimp only [Blocks.get]; fsteps_straight
              exact hRec (wi + 1#64, ()) m2 (by wnf_omega) ⟨by wnf_omega, hi⟩) (fun _ hJb => ?_)
          fguard
          · frecipe jinv0 hJb _; rename_i hJ1; fguard => huLt _
            · fguard
              · fguard
                · fsteps_straight; have _ := vig3_u_lt_mx huLt hcv_le
                  refine wp_load_deg hm1 (by wnf_omega) fun _ => ?_
                  fsteps_straight; refine wp_load_deg hm1 (by wnf_omega) fun _ => ?_
                  frecipe hop2_store hm1 hw2a hJ1
                all_goals (fsteps_straight; exact hJ1 m1 ⟨w2a, hw2a, hm1⟩)
              all_goals (fsteps_straight; exact hJ1 m1 ⟨w2a, hw2a, hm1⟩)
            all_goals (fsteps_straight; exact hJ1 m1 ⟨w2a, hw2a, hm1⟩)
          · frecipe jinv0 hJb _; rename_i hJc; fguard => hw03 _
            · fsteps_straight; refine wp_load_ar hm1 (by wnf_omega) fun _ => ?_
              fsteps_straight; refine wp_load_ar hm1 (by wnf_omega) fun csz => ?_
              frecipe jinv0 hJc _; rename_i hJd; fguard
              · fguard => hcszLo _
                · fguard => hcszHi _
                  · fguard => hw0Csz _
                    · fsteps_straight
                      refine wp_loop_inv_mu (fun (_j, ()) m2 => Vig3Inv hp h vs R m2)
                        (fun (j, ()) => 8 - j.toNat)
                        (fun _ hJl2 => by
                          fsteps_straight; exact hJl2 (0#32, ()) m1 ⟨w2a, hw2a, hm1⟩)
                        (fun _ ⟨j, ()⟩ m2 ⟨w2b, hw2b, hm2⟩ hRec2 => ?_)
                      dsimp only [Blocks.get]; fguard => hjLt _
                      · fsteps_straight
                        refine wp_load_ar hm2 (har_len ▸ vig3_ar_j_lt hal_le hw0Csz hjLt hcszHi)
                          fun _ => ?_
                        fsteps_straight; refine wp_join0 (Vig3Inv hp h vs R)
                          (fun _ m3 hi => by
                            dsimp only [Blocks.get]; fsteps_straight
                            exact hRec2 (j + 1#32, ()) m3 (by wnf_omega) hi) (fun _ hJe => ?_)
                        fguard => huLt2 _
                        · fguard
                          · fguard
                            · fsteps_straight; have _ := vig3_u_lt_mx huLt2 hcv_le
                              refine wp_load_deg hm2 (by wnf_omega) fun d0 => ?_
                              fsteps_straight; refine wp_load_deg hm2 (by wnf_omega) fun d1 => ?_
                              fsteps_straight
                              · exact bv64_dv_mul_csz_ne_zero d0 d1 csz hcszLo hcszHi
                              frecipe hop2_store hm2 hw2b hJe
                            all_goals (fsteps_straight; exact hJe m2 ⟨w2b, hw2b, hm2⟩)
                          all_goals (fsteps_straight; exact hJe m2 ⟨w2b, hw2b, hm2⟩)
                        all_goals (fsteps_straight; exact hJe m2 ⟨w2b, hw2b, hm2⟩)
                      · fsteps_straight; exact hJd m2 ⟨w2b, hw2b, hm2⟩
                    all_goals (fsteps_straight; exact hJd m1 ⟨w2a, hw2a, hm1⟩)
                  all_goals (fsteps_straight; exact hJd m1 ⟨w2a, hw2a, hm1⟩)
                all_goals (fsteps_straight; exact hJd m1 ⟨w2a, hw2a, hm1⟩)
              all_goals (fsteps_straight; exact hJd m1 ⟨w2a, hw2a, hm1⟩)
            · fsteps_straight; exact hJc m1 ⟨w2a, hw2a, hm1⟩
        · fsteps_straight; exact hQ w2a m1 hw2a (vig3BuildMem_to_arrSet hm1)

public theorem vibesat_sbva_vig3_build_wp (Γ : Env)
    (hHop1 : Γ.Has "vibesat_sbva_vig3_hop1_lit" sbvaVig3Hop1Spec)
    (hHop2 : Γ.Has "vibesat_sbva_vig3_hop2_lit" sbvaVig3Hop2Spec) :
    ∀ a m Q X, sbvaVig3BuildSpec a m Q X → Func.wp Γ vibesat_sbva_vig3_build_body a m Q X := by
  rintro ⟨hp, f0, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm_raw, hQ⟩
  have hm := vig3BuildMem_of_arrSet hm_raw; clear hm_raw
  have hw2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  obtain ⟨hmx_lt, _, _, _, _, hcv_le⟩ := vig3_hdr_bounds hb
  obtain ⟨Rh, hm_hdr⟩ := vig3_build_hdr_only hm
  have hret0 : Q (0#32, ()) m := hQ 0#32 vs.work_stk2 m rfl (vig3BuildMem_to_arrSet hm)
  have hlen_w2 : ∀ {w2 : List (BitVec 32)}, w2.length = vs.work_stk2.length →
      ArrLensOk h sbvaVig3BuildArrs (vs.set .work_stk2 w2) :=
    fun hw2 => arrLensOk_set hlen .work_stk2 _ (hw2.trans hw2_len)
  have hset_idem : ∀ w2 w2', (vs.set .work_stk2 w2).set .work_stk2 w2' = vs.set .work_stk2 w2' :=
    fun _ _ => by cases vs; rfl
  have call_hop1 : ∀ {sl v0 n1 : BitVec 32} {w2 : List (BitVec 32)} {mc : Mem 64}
      {args : Tup (Arg Val) [i64, i32, i32, i32]} {k : Tup Val [i32] → Expr Val Cont [i32]},
      vals args = (hp, sl, v0, n1, ()) → w2.length = vs.work_stk2.length →
      (array (t := i32) h.work_stk2 w2 ⋆ Vig3BuildRest hp h vs R) mc →
      (∀ n1' w2' mc', w2'.length = vs.work_stk2.length →
        (array (t := i32) h.work_stk2 w2' ⋆ Vig3BuildRest hp h vs R) mc' →
        wp Γ Q X (k (n1', ())) mc') →
      wp Γ Q X (Expr.call "vibesat_sbva_vig3_hop1_lit" args k) mc := by
    intro _ _ _ w2 mc _ _ ha hw2 hmc hk
    exact wp_call_of_spec _ _ (ha ▸ hHop1 _ mc _ X
      ⟨h, vs.set .work_stk2 w2, R, hb, hlen_w2 hw2, vig3BuildMem_to_arrSet hmc,
        fun n1' w2' mc' hw2' hmc' =>
          hk n1' w2' mc' (hw2'.trans hw2) (vig3BuildMem_of_arrSet (hset_idem w2 w2' ▸ hmc'))⟩)
  have call_hop2 : ∀ {l1 v0 v1 w1 : BitVec 32} {w2 : List (BitVec 32)} {mc : Mem 64}
      {args : Tup (Arg Val) [i64, i32, i32, i32, i32]} {k : Tup Val [] → Expr Val Cont [i32]},
      vals args = (hp, l1, v0, v1, w1, ()) → w2.length = vs.work_stk2.length →
      (array (t := i32) h.work_stk2 w2 ⋆ Vig3BuildRest hp h vs R) mc →
      (∀ w2' mc', w2'.length = vs.work_stk2.length →
        (array (t := i32) h.work_stk2 w2' ⋆ Vig3BuildRest hp h vs R) mc' →
        wp Γ Q X (k ()) mc') →
      wp Γ Q X (Expr.call "vibesat_sbva_vig3_hop2_lit" args k) mc := by
    intro _ _ _ _ w2 mc _ _ ha hw2 hmc hk
    exact wp_call_of_spec _ _ (ha ▸ hHop2 _ mc _ X
      ⟨h, vs.set .work_stk2 w2, R, hb, hlen_w2 hw2, vig3BuildMem_to_arrSet hmc,
        fun w2' mc' hw2' hmc' =>
          hk w2' mc' (hw2'.trans hw2) (vig3BuildMem_of_arrSet (hset_idem w2 w2' ▸ hmc'))⟩)
  unfold Func.wp vibesat_sbva_vig3_build_body; have hmBox : Hide _ := ⟨hm⟩; clear hm
  sym =>
    fsteps_nogrp
    all_goals try (tactic => exact hret0)
    · tactic =>
        have hm := hmBox.val; clear hmBox hm_hdr Rh; fsteps_straight
        refine wp_loop_inv_mu
          (fun (vi, ()) m1 => vi.toNat ≤ h.cur_vars.toNat ∧ Vig3Inv hp h vs R m1)
          (fun (vi, ()) => h.cur_vars.toNat - vi.toNat)
          (fun _ hJv => by
            fsteps_straight; exact hJv (0#64, ()) m ⟨Nat.zero_le _, vs.work_stk2, rfl, hm⟩)
          (fun _ ⟨vi, ()⟩ m1 ⟨hviLe, w2a, hw2a, hm1⟩ hRec => ?_)
        dsimp only [Blocks.get]; fguard => hviLt _
        · fsteps_straight; refine wp_store_i32_any hm1 (by wnf_omega) fun w2b m2 hw2b hm2 => ?_
          fsteps_straight
          exact hRec (vi + 1#64, ()) m2 (by wnf_omega) ⟨by wnf_omega, w2b, hw2b.trans hw2a, hm2⟩
        · fsteps_straight; refine call_hop1 rfl hw2a hm1 fun _ w2_1 m2 hw2_1 hm2 => ?_
          fsteps_straight; refine call_hop1 rfl hw2_1 hm2 fun _ w2_2 m3 hw2_2 hm3 => ?_
          fsteps_straight; refine wp_join_same (fun (n1c, ()) => n1c.toNat ≤ 16)
            (fun _ ⟨n1c, ()⟩ hn1c => ?_)
            (fun _ hJ1 => by fguard <;> (fsteps_straight; exact hJ1 _ (by wnf_omega)))
          fsteps_straight; refine wp_join_same (fun (n1d, ()) => n1d.toNat ≤ h.cur_vars.toNat)
            (fun _ ⟨n1d, ()⟩ hn1d => ?_)
            (fun _ hJ2 => by fguard <;> (fsteps_straight; exact hJ2 _ (by wnf_omega)))
          dsimp only [Blocks.get]; fsteps_straight
          refine wp_loop_inv_mu (fun (hi, ()) m4 => hi.toNat ≤ n1d.toNat ∧ Vig3Inv hp h vs R m4)
            (fun (hi, ()) => n1d.toNat - hi.toNat)
            (fun _ hJh => by
              fsteps_straight; exact hJh (0#32, ()) m3 ⟨Nat.zero_le _, w2_2, hw2_2, hm3⟩)
            (fun _ ⟨hi, ()⟩ m4 ⟨hhiLe, w2_3, hw2_3, hm4⟩ hRec2 => ?_)
          dsimp only [Blocks.get]; fguard => hhiLt _
          · fsteps_straight; refine wp_load_i32_any hm4 (by wnf_omega) fun v1 => ?_
            fsteps_straight
            refine wp_join0 (Vig3Inv hp h vs R)
              (fun _ m5 hInv5 => by
                dsimp only [Blocks.get]; fsteps_straight
                exact hRec2 (hi + 1#32, ()) m5 (by wnf_omega) ⟨by wnf_omega, hInv5⟩)
              (fun _ hJc => ?_)
            fguard => hv1Lt _
            · fsteps_straight; have _ := vig3_u_lt_mx hv1Lt hcv_le
              refine wp_load_i32_any hm4 (by wnf_omega) fun _ => ?_
              frecipe jinv0 hJc _; rename_i hJd; fguard
              · fsteps_straight; refine call_hop2 rfl hw2_3 hm4 fun w2_4 m5 hw2_4 hm5 => ?_
                fsteps_straight; refine call_hop2 rfl hw2_4 hm5 fun w2_5 m6 hw2_5 hm6 => ?_
                fsteps_straight; exact hJd m6 ⟨w2_5, hw2_5, hm6⟩
              · fsteps_straight; exact hJd m4 ⟨w2_3, hw2_3, hm4⟩
            · fsteps_straight; exact hJc m4 ⟨w2_3, hw2_3, hm4⟩
          · fsteps_straight; exact hQ n1d w2_3 m4 hw2_3 (vig3BuildMem_to_arrSet hm4)

/-! ## 3. `vibesat_sbva_vig3_eval` WP Proof -/

public theorem vibesat_sbva_vig3_eval_wp (Γ : Env) :
    ∀ a m Q X, sbvaVig3EvalSpec a m Q X → Func.wp Γ vibesat_sbva_vig3_eval_body a m Q X := by
  rintro ⟨hp, cand, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm_raw, hQ⟩
  have hm := vig3EvalMem_of_arrSet hm_raw; clear hm_raw
  have hwvec_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hwstk_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hw2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  obtain ⟨hmx_lt, hal_le, hwl_le, hac_lt, hwc_lt, hcv_le⟩ := vig3_hdr_bounds hb
  obtain ⟨⟨Rh, hm_hdr⟩, hm_wv, hm_ar, hm_ws, hm_w2⟩ := vig3_eval_parts hm
  clear hm hb hlen; unfold Func.wp vibesat_sbva_vig3_eval_body
  sym =>
    fsteps_nogrp
    all_goals try (tactic => exact hQ _)
    · tactic =>
        have hcand_lt : cand.toNat < 2 * h.cur_vars.toNat := by wnf_omega
        clear hm_hdr Rh
        fsteps_straight; refine wp_load_i32_sep hm_w2 (by wnf_omega) fun _ => ?_
        frecipe sat_join
        refine wp_load_i32_sep hm_wv (by wnf_omega) fun off => ?_
        fsteps_straight; refine wp_load_i32_sep hm_wv (by wnf_omega) fun wsz => ?_
        fsteps_straight
        refine wp_join_same_uncond
          (fun _ ⟨accF, ()⟩ => by fsteps_straight; exact hQ accF) (fun _ hJ2 => ?_)
        fguard => hoffLe _
        · fguard => hwszLe _
          · frecipe clamp_join 16 lim hlimW hlim16
            refine wp_loop_inv_mu (fun (_a, wi, ()) m' => m' = m ∧ wi.toNat ≤ lim.toNat)
              (fun (_a, wi, ()) => lim.toNat - wi.toNat)
              (fun _ hJw => by fsteps_straight; exact hJw (_, 0#64, ()) m ⟨rfl, Nat.zero_le _⟩)
              (fun _ ⟨accL, wi, ()⟩ m' ⟨hm', hwiLe⟩ hRec => ?_)
            subst m'; dsimp only [Blocks.get]; fguard => hwiLt _
            · fsteps_straight; refine wp_load_i32_sep hm_ws (by wnf_omega) fun w0 => ?_
              fsteps_straight
              refine wp_join_same_uncond
                (fun _ ⟨accN, ()⟩ => by
                  dsimp only [Blocks.get]; fsteps_straight
                  exact hRec (accN, wi + 1#64, ()) m (by wnf_omega) ⟨rfl, by wnf_omega⟩)
                (fun _ hJ4 => ?_)
              fguard
              · frecipe jro1 hJ4 _; rename_i hJ5; fguard => huLt _
                · fguard
                  · fsteps_straight; have _ := vig3_u_lt_mx huLt hcv_le
                    refine wp_load_i32_sep hm_w2 (by wnf_omega) fun _ => ?_
                    frecipe sat_join; exact hJ5 _
                  all_goals (fsteps_straight; exact hJ5 _)
                all_goals (fsteps_straight; exact hJ5 _)
              · frecipe jro1 hJ4 _; rename_i hJ7; fguard => hw03 _
                · fsteps_straight; refine wp_load_i32_sep hm_ar (by wnf_omega) fun _ => ?_
                  fsteps_straight; refine wp_load_i32_sep hm_ar (by wnf_omega) fun csz => ?_
                  frecipe jro1 hJ7 _; rename_i hJ8; fguard
                  · fguard => hcszLo _
                    · fguard => hcszHi _
                      · fguard => hw0Csz _
                        · fsteps_straight
                          refine wp_loop_inv_mu (fun (_a2, _j, ()) m' => m' = m)
                            (fun (_a2, j, ()) => 8 - j.toNat)
                            (fun _ hJi => by fsteps_straight; exact hJi (accL, 0#32, ()) m rfl)
                            (fun _ ⟨acc2, j, ()⟩ m2 hm2 hRec2 => ?_)
                          subst m2; dsimp only [Blocks.get]; fguard => hjLt _
                          · fsteps_straight
                            refine wp_load_i32_sep hm_ar
                              (har_len ▸ vig3_ar_j_lt hal_le hw0Csz hjLt hcszHi) fun _ => ?_
                            fsteps_straight; refine wp_join_same_uncond
                              (fun _ ⟨a9, ()⟩ => by
                                dsimp only [Blocks.get]; fsteps_straight
                                exact hRec2 (a9, j + 1#32, ()) m (by wnf_omega) rfl)
                              (fun _ hJ9 => ?_)
                            fguard => huLt2 _
                            · fguard
                              · fsteps_straight; have _ := vig3_u_lt_mx huLt2 hcv_le
                                refine wp_load_i32_sep hm_w2 (by wnf_omega) fun _ => ?_
                                frecipe sat_join; exact hJ9 _
                              all_goals (fsteps_straight; exact hJ9 _)
                            all_goals (fsteps_straight; exact hJ9 _)
                          · fsteps_straight; exact hJ8 (acc2, ())
                        all_goals (fsteps_straight; exact hJ8 _)
                      all_goals (fsteps_straight; exact hJ8 _)
                    all_goals (fsteps_straight; exact hJ8 _)
                  all_goals (fsteps_straight; exact hJ8 _)
                · fsteps_straight; exact hJ7 _
            · fsteps_straight; exact hJ2 (accL, ())
          all_goals (fsteps_straight; exact hJ2 _)
        all_goals (fsteps_straight; exact hJ2 _)

/-! ## 4. `vibesat_sbva_scan_candidates` WP Proof -/

private abbrev ScanTieArrs : List ArrayFieldTag := [.repr, .wsort, .work_stk1, .scratch_buf]
private abbrev ScanTieMem (hp : BitVec 64) (h : FullHdr)
    (deg cnt cntd scr : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.repr deg ⋆ array (t := i32) h.wsort cnt ⋆
    array (t := i32) h.work_stk1 cntd ⋆ array (t := i32) h.scratch_buf scr
fc_unfold ScanTieMem
local fc_simp_set! scanTieArrSimp := [ScanTieMem, ScanTieArrs, ArrSet.cons, ArrSet.nil, sep_emp]
private theorem scanTie_carve {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h factorScanArrs vs ⋆ R) m) :
    (ScanTieMem hp h vs.repr vs.wsort vs.work_stk1 vs.scratch_buf ⋆
      (ArrSet h (factorScanArrs.filter (· ∉ ScanTieArrs)) vs ⋆ R)) m := by
  fcarve for ScanTieArrs at hm
  fsimp [scanTieArrSimp] at hm ⊢; simp only [arrset_simp] at hm ⊢; fperm hm
private theorem scanTie_parts {hp : BitVec 64} {h : FullHdr} {deg cnt cntd scr : List (BitVec 32)}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (ScanTieMem hp h deg cnt cntd scr ⋆ F) m) :
    (∃ R', (Eq (h.At hp) ⋆ R') m) ∧ (∃ R', (array (t := i32) h.repr deg ⋆ R') m) ∧
    (∃ R', (array (t := i32) h.wsort cnt ⋆ R') m) ∧
    (∃ R', (array (t := i32) h.work_stk1 cntd ⋆ R') m) ∧
    (∃ R', (array (t := i32) h.scratch_buf scr ⋆ R') m) :=
  ⟨⟨_, by fperm [ScanTieMem] hm⟩, ⟨_, by fperm [ScanTieMem] hm⟩,
   ⟨_, by fperm [ScanTieMem] hm⟩, ⟨_, by fperm [ScanTieMem] hm⟩, ⟨_, by fperm [ScanTieMem] hm⟩⟩
private theorem arrVals_scan_projs (v : ArrVals) (ar ws wk1 wk2 : List (BitVec 32)) :
    let v' := (((v.set .arena ar).set .wsort ws).set .work_stk1 wk1).set .work_stk2 wk2
    v'.repr = v.repr ∧ v'.wsort = ws ∧ v'.work_stk1 = wk1 ∧ v'.scratch_buf = v.scratch_buf := by
  cases v; exact ⟨rfl, rfl, rfl, rfl⟩
private theorem arrVals_set_w2_projs (v : ArrVals) (wk2 : List (BitVec 32)) :
    (v.set .work_stk2 wk2).repr = v.repr ∧ (v.set .work_stk2 wk2).wsort = v.wsort ∧
    (v.set .work_stk2 wk2).work_stk1 = v.work_stk1 ∧
    (v.set .work_stk2 wk2).scratch_buf = v.scratch_buf := by cases v; exact ⟨rfl, rfl, rfl, rfl⟩
private theorem scanTie_merge {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {deg cnt' cntd' scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ScanTieMem hp h deg cnt' cntd' scr ⋆
      (ArrSet h (factorScanArrs.filter (· ∉ ScanTieArrs)) vs ⋆ R)) m)
    (hd : deg = vs.repr) (hs : scr = vs.scratch_buf) :
    (Eq (h.At hp) ⋆ ArrSet h factorScanArrs ((vs.set .wsort cnt').set .work_stk1 cntd') ⋆ R) m := by
  subst hd hs; fcarve for ScanTieArrs
  rw [show ArrSet h (factorScanArrs.filter (· ∉ ScanTieArrs))
      ((vs.set .wsort cnt').set .work_stk1 cntd') =
      ArrSet h (factorScanArrs.filter (· ∉ ScanTieArrs)) vs by arr_congr]
  fsimp [scanTieArrSimp] at hm ⊢; simp only [arrset_simp] at hm ⊢; fperm hm
private theorem scanTie_uncarve {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {deg cnt cntd scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ScanTieMem hp h deg cnt cntd scr ⋆
      (ArrSet h (factorScanArrs.filter (· ∉ ScanTieArrs)) vs ⋆ R)) m)
    (hd : deg = vs.repr) (hc : cnt = vs.wsort) (hcd : cntd = vs.work_stk1)
    (hs : scr = vs.scratch_buf) : (Eq (h.At hp) ⋆ ArrSet h factorScanArrs vs ⋆ R) m := by
  subst hc hcd; have h0 := scanTie_merge hm hd hs
  rwa [show (vs.set .wsort vs.wsort).set .work_stk1 vs.work_stk1 = vs by cases vs; rfl] at h0
private theorem scan_carve_build {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h factorScanArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs vs ⋆
      (ArrSet h (factorScanArrs.filter (· ∉ sbvaVig3BuildArrs)) vs ⋆ R)) m := by
  fcarve for sbvaVig3BuildArrs at hm; fperm hm
private theorem scan_carve_eval {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h factorScanArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sbvaVig3EvalArrs vs ⋆
      (ArrSet h (factorScanArrs.filter (· ∉ sbvaVig3EvalArrs)) vs ⋆ R)) m := by
  fcarve for sbvaVig3EvalArrs at hm; fperm hm
private theorem scan_merge_build {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {w2' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs (vs.set .work_stk2 w2') ⋆
      (ArrSet h (factorScanArrs.filter (· ∉ sbvaVig3BuildArrs)) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ ArrSet h factorScanArrs (vs.set .work_stk2 w2') ⋆ R) m := by
  fcarve for sbvaVig3BuildArrs
  rw [show ArrSet h (factorScanArrs.filter (· ∉ sbvaVig3BuildArrs)) (vs.set .work_stk2 w2') =
      ArrSet h (factorScanArrs.filter (· ∉ sbvaVig3BuildArrs)) vs by arr_congr]; fperm hm
private theorem ws1_elem_ok {xs : List (BitVec 32)} {n i lim1 lim2 : Nat} {v : BitVec 32}
    (hall : ∀ k < n, (xs[k]?.getD 0#32).toNat ≤ lim1 ∧ (xs[k]?.getD 0#32).toNat < lim2)
    (hi : i < n) (hlt : i < xs.length) (hv : v = xs[i]'hlt) :
    v.toNat ≤ lim1 ∧ v.toNat < lim2 := by
  have h := hall i hi; rw [List.getElem?_eq_getElem hlt, Option.getD_some] at h; rwa [hv]

public theorem vibesat_sbva_scan_candidates_wp (Γ : Env)
    (hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec)
    (hBuild : Γ.Has "vibesat_sbva_vig3_build" sbvaVig3BuildSpec)
    (hEval : Γ.Has "vibesat_sbva_vig3_eval" sbvaVig3EvalSpec) :
    ∀ a m Q X, factorScanCandidatesSpec a m Q X →
      Func.wp Γ vibesat_sbva_scan_candidates_body a m Q X := by
  rintro ⟨hp, row_off, cur_qn, init_lits, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, hb, hlen, har_inv, hfw, hcl0, hdm, hlm_ok, hrow_le, hrow_ok, hm, hQ⟩
  unfold Func.wp vibesat_sbva_scan_candidates_body; fsteps_straight
  refine wp_call_of_spec _ _ (hScan (hp, row_off, cur_qn, init_lits, ()) m _ X
    ⟨F_cur, h, vs, R, hb, hlen, har_inv, hfw, hcl0, hdm, hlm_ok, hrow_le, hrow_ok, hm, ?_⟩)
  intro ncntd ar1 ws1 ws1_1 ws2_1 ant1 m1 h1 vs1 hlen1 har_rel hnc_le hws1_ok hm1
  have hb1 : FactorHdrBounds h1 := ⟨{ hb.toDenseHdrBounds with }, hb.scratch_cap_lt⟩
  have hret_m1 : Q (ncntd, ()) m1 :=
    hQ ncntd ar1 ws1 ws1_1 ws2_1 ant1 m1 hlen1 har_rel hnc_le hws1_ok hm1
  obtain ⟨hrp1, hws1_p, hwk1_p, hsc1⟩ := arrVals_scan_projs vs ar1 ws1 ws1_1 ws2_1
  have hdeg1_len : vs.repr.length = 2 * h1.max_vars.toNat := hrp1 ▸ hlen1 .repr (by decide)
  have hcnt1_len : ws1.length = 2 * h1.max_vars.toNat := hws1_p ▸ hlen1 .wsort (by decide)
  have hcntd1_len : ws1_1.length = 2 * h1.max_vars.toNat := hwk1_p ▸ hlen1 .work_stk1 (by decide)
  have hscr1_len : vs.scratch_buf.length = h1.scratch_cap.toNat :=
    hsc1 ▸ hlen1 .scratch_buf (by decide)
  have hcv_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat := hb1.cur_vars_le
  have hnc_le1 : ncntd.toNat ≤ 2 * h1.max_vars.toNat := hnc_le
  have hmx_lt : h1.max_vars.toNat < 2 * 268435456 := hb1.max_vars_lt
  have hws1_lt : ∀ i < ncntd.toNat,
      (ws1_1[i]?.getD 0#32).toNat ≤ init_lits.toNat ∧
      (ws1_1[i]?.getD 0#32).toNat < 2 * h1.cur_vars.toNat := by
    intro i hi; simpa [h1, FullHdr.set_ant_sz] using hws1_ok i hi
  have hm1_tie := scanTie_carve hm1; rw [hrp1, hws1_p, hwk1_p, hsc1] at hm1_tie
  obtain ⟨⟨Rh1, hm1_hdr⟩, hm1_deg, hm1_cnt, hm1_cntd, hm1_scr⟩ := scanTie_parts hm1_tie
  clear hm1 hb hlen har_inv hfw hcl0 hdm hlm_ok hrow_le hrow_ok hm
  have hmBox : Hide _ := ⟨hm1_tie⟩; clear hm1_tie
  sym =>
    fsteps_nogrp
    all_goals try (tactic => exact hret_m1)
    · tactic =>
        have hm1_tie := hmBox.val; clear hmBox
        have hnc_gt1 : 1 < ncntd.toNat := by wnf_omega
        have hscr_pos : 0 < vs.scratch_buf.length := by wnf_omega
        fsteps_straight
        refine wp_loop_inv_mu (fun (_bc, _ti, ci, ()) m' => m' = m1 ∧ ci.toNat ≤ ncntd.toNat)
          (fun (_bc, _ti, ci, ()) => ncntd.toNat - ci.toNat)
          (fun _ hJ1 => by
            fsteps_straight; exact hJ1 (0#32, 0#32, 0#32, ()) m1 ⟨rfl, Nat.zero_le _⟩)
          (fun _ ⟨bc, ti, ci, ()⟩ m' ⟨hm', hciLe⟩ hRec1 => ?_)
        subst m'; dsimp only [Blocks.get]; fguard => hciLt _
        · fsteps_straight; refine wp_load_i32_sep_eq hm1_cntd (by wnf_omega) fun clit hclit => ?_
          have hcl_lt := (ws1_elem_ok hws1_lt hciLt (by omega) hclit).2
          fsteps_straight; refine wp_load_i32_sep hm1_cnt (by wnf_omega) fun _ => ?_
          fsteps_straight; refine wp_join_same_uncond
            (fun _ ⟨bc', ti', ()⟩ => by
              dsimp only [Blocks.get]; fsteps_straight
              exact hRec1 (bc', ti', ci + 1#32, ()) m1 (by wnf_omega) ⟨rfl, by wnf_omega⟩)
            (fun _ hJm => by
              fguard
              · fsteps_straight; exact hJm _
              · fsteps_straight; refine wp_join_same_uncond
                  (fun _ ⟨_, ()⟩ => by dsimp only [Blocks.get]; fsteps_straight; exact hJm _)
                  (fun _ hJn => by
                    fguard
                    · fguard <;> (fsteps_straight; exact hJn _)
                    · fsteps_straight; exact hJn _))
        · fguard_ok hret_m1; fguard_ok hret_m1; fsteps_straight
          refine wp_load_i32_sep hm1_scr (by wnf_omega) fun f0 => ?_
          have hmBox2 : Hide _ := ⟨hm1_tie⟩; clear hm1_tie
          sym =>
            fsteps_nogrp
            · tactic => exact hret_m1
            · tactic =>
                have hm1_tie := hmBox2.val; clear hmBox2 hm1_hdr Rh1; fsteps_straight
                have hm1_u := scanTie_uncarve hm1_tie hrp1.symm hws1_p.symm hwk1_p.symm hsc1.symm
                clear hm1_tie hm1_deg hm1_cnt hm1_cntd hm1_scr
                refine wp_call_of_spec _ _ (hBuild (hp, f0, ()) m1 _ X
                  ⟨h1, vs1, _, hb1, fun t ht => hlen1 t (by revert ht; cases t <;> decide),
                    scan_carve_build hm1_u, ?_⟩)
                intro _ w2_2 m2 hw2_2 hm2_b; have hm2_raw := scan_merge_build hm2_b
                clear hm1_u hm2_b
                have hvs_eq : ∀ w2', vs1.set .work_stk2 w2' =
                    (((vs.set .arena ar1).set .wsort ws1).set .work_stk1 ws1_1).set
                      .work_stk2 w2' := fun _ => by cases vs; rfl
                have hlen2 : ArrLensOk h1 factorScanArrs (vs1.set .work_stk2 w2_2) :=
                  arrLensOk_set hlen1 .work_stk2 w2_2 (hw2_2.trans (hlen1 .work_stk2 (by decide)))
                have hret2 : Q (ncntd, ()) m2 := hQ ncntd ar1 ws1 ws1_1 w2_2 ant1 m2
                  (hvs_eq w2_2 ▸ hlen2) har_rel hnc_le hws1_ok (hvs_eq w2_2 ▸ hm2_raw)
                obtain ⟨hrp2, hws2_p, hwk2_p, hsc2⟩ := arrVals_set_w2_projs vs1 w2_2
                have hm2_tie := scanTie_carve hm2_raw
                rw [hrp2, hrp1, hws2_p, hws1_p, hwk2_p, hwk1_p, hsc2, hsc1] at hm2_tie
                obtain ⟨_, hm2_deg, hm2_cnt, hm2_cntd, _⟩ := scanTie_parts hm2_tie
                let BlOk (b : BitVec 32) : Prop :=
                  b = 0xFFFFFFFF#32 ∨ (b.toNat ≤ init_lits.toNat ∧ b.toNat < 2 * h1.cur_vars.toNat)
                fsteps_straight; refine wp_loop_inv_mu
                  (fun (ci2, bl, _bv, _bd, ()) m' => m' = m2 ∧ ci2.toNat ≤ ncntd.toNat ∧ BlOk bl)
                  (fun (ci2, _bl, _bv, _bd, ()) => ncntd.toNat - ci2.toNat)
                  (fun _ hJ2 => by
                    fsteps_straight; exact hJ2 (0#32, 0xFFFFFFFF#32, 0#32, 0#32, ()) m2
                      ⟨rfl, Nat.zero_le _, Or.inl rfl⟩)
                  (fun _ ⟨ci2, bl, bv, bd, ()⟩ m' ⟨hm', hci2Le, hblInv⟩ hRec2 => ?_)
                subst m'; dsimp only [Blocks.get]; fguard => hci2Lt _
                · fsteps_straight; refine wp_load_i32_sep_eq hm2_cntd (by wnf_omega)
                    fun clit hclit => ?_
                  have hcl2_ok := ws1_elem_ok hws1_lt hci2Lt (by omega) hclit
                  fsteps_straight; refine wp_join_same (fun (bl', _bv', _bd', ()) => BlOk bl')
                    (fun _ ⟨bl', bv', bd', ()⟩ hbl' => by
                      dsimp only [Blocks.get]; fsteps_straight
                      exact hRec2 (ci2 + 1#32, bl', bv', bd', ()) m2 (by wnf_omega)
                        ⟨rfl, by wnf_omega, hbl'⟩) (fun _ hJe => ?_)
                  fsteps_straight; refine wp_load_i32_sep hm2_cnt (by wnf_omega) fun _ => ?_
                  fguard
                  · fsteps_straight; refine wp_call_of_spec _ _ (hEval (hp, clit, ()) m2 _ X
                      ⟨h1, vs1.set .work_stk2 w2_2, _, hb1,
                        fun t ht => hlen2 t (by revert ht; cases t <;> decide),
                        scan_carve_eval hm2_raw, fun _ => ?_⟩)
                    fsteps_straight; refine wp_load_i32_sep hm2_deg (by wnf_omega) fun _ => ?_
                    fsteps_straight; refine wp_join_same (fun (bl'', _bv'', _bd'', ()) => BlOk bl'')
                      (fun _ ⟨bl'', bv'', bd'', ()⟩ hbl'' => by
                        dsimp only [Blocks.get]; fsteps_straight; exact hJe _ hbl'')
                      (fun _ hJt => by
                        fguard
                        · fsteps_straight; exact hJt _ (Or.inr hcl2_ok)
                        · fguard
                          · fsteps_straight; exact hJt _ (Or.inr hcl2_ok)
                          · fguard
                            · fguard
                              · fsteps_straight; exact hJt _ (Or.inr hcl2_ok)
                              · fsteps_straight; exact hJt _ hblInv
                            · fsteps_straight; exact hJt _ hblInv)
                  · fsteps_straight; exact hJe _ hblInv
                · fguard_ok hret2 => hblNe; have hbl_ok := hblInv.resolve_left hblNe
                  clear hm2_raw hm2_deg hm2_cnt hm2_cntd
                  let FR3 := Eq (h1.At hp) ⋆ array (t := i32) h1.repr vs.repr ⋆
                    array (t := i32) h1.work_stk1 ws1_1 ⋆
                    array (t := i32) h1.scratch_buf vs.scratch_buf ⋆
                    (ArrSet h1 (factorScanArrs.filter (· ∉ ScanTieArrs))
                      (vs1.set .work_stk2 w2_2) ⋆ R)
                  have hm2_w : (array (t := i32) h1.wsort ws1 ⋆ FR3) m2 := by
                    dsimp only [FR3]; fperm [ScanTieMem] hm2_tie
                  clear hm2_tie; fsteps_straight; refine wp_loop_inv_mu
                    (fun (ci3, ()) m3 => ci3.toNat ≤ ncntd.toNat ∧
                      ∃ cnt3 : List (BitVec 32), cnt3.length = ws1.length ∧
                        (array (t := i32) h1.wsort cnt3 ⋆ FR3) m3)
                    (fun (ci3, ()) => ncntd.toNat - ci3.toNat)
                    (fun _ hJ3 => by
                      fsteps_straight; exact hJ3 (0#32, ()) m2 ⟨Nat.zero_le _, ws1, rfl, hm2_w⟩)
                    (fun _ ⟨ci3, ()⟩ m3 ⟨hci3Le, cnt3, hcnt3L, hm3⟩ hRec3 => ?_)
                  dsimp only [Blocks.get]; fguard => hci3Lt _
                  · fsteps_straight
                    have hm3_cntd : ∃ R', (array (t := i32) h1.work_stk1 ws1_1 ⋆ R') m3 :=
                      ⟨_, by dsimp only [FR3] at hm3; fperm hm3⟩
                    refine wp_load_i32_sep_eq hm3_cntd (by wnf_omega) fun cl3 hcl3 => ?_
                    have hcl3_lt := (ws1_elem_ok hws1_lt hci3Lt (by omega) hcl3).2
                    fsteps_straight
                    refine wp_store_i32_any hm3 (by wnf_omega) fun cnt3' m4 hcnt3'L hm4 => ?_
                    fsteps_straight; exact hRec3 (ci3 + 1#32, ()) m4 (by wnf_omega)
                      ⟨by wnf_omega, cnt3', hcnt3'L.trans hcnt3L, hm4⟩
                  · fsteps_straight
                    refine wp_store_i32_any hm3 (by wnf_omega) fun ws' m4 hws'L hm4 => ?_
                    fsteps_straight
                    have hm4_wk1 : (array (t := i32) h1.work_stk1 ws1_1 ⋆
                        (Eq (h1.At hp) ⋆ array (t := i32) h1.repr vs.repr ⋆
                          array (t := i32) h1.wsort ws' ⋆
                          array (t := i32) h1.scratch_buf vs.scratch_buf ⋆
                          (ArrSet h1 (factorScanArrs.filter (· ∉ ScanTieArrs))
                            (vs1.set .work_stk2 w2_2) ⋆ R))) m4 := by
                      dsimp only [FR3] at hm4; fperm hm4
                    refine wp_store_i32_eq hm4_wk1 (by wnf_omega) fun mf hmf => ?_
                    fsteps_straight
                    have hvs_fin :
                        ((vs1.set .work_stk2 w2_2).set .wsort ws').set .work_stk1
                          (ws1_1.set 0 bl) =
                        (((vs.set .arena ar1).set .wsort ws').set .work_stk1 (ws1_1.set 0 bl)).set
                          .work_stk2 w2_2 := by cases vs; rfl
                    have hmf_tie : (ScanTieMem hp h1 vs.repr ws' (ws1_1.set 0 bl) vs.scratch_buf ⋆
                        (ArrSet h1 (factorScanArrs.filter (· ∉ ScanTieArrs))
                          (vs1.set .work_stk2 w2_2) ⋆ R)) mf := by fperm [ScanTieMem] hmf
                    refine hQ 1#32 ar1 ws' (ws1_1.set 0 bl) w2_2 ant1 mf ?_ har_rel
                      (by wnf_omega) ?_ ?_
                    · exact hvs_fin ▸ arrLensOk_set
                        (arrLensOk_set hlen2 .wsort ws' ((hws'L.trans hcnt3L).trans hcnt1_len))
                        .work_stk1 (ws1_1.set 0 bl) ((List.length_set ..).trans hcntd1_len)
                    · intro i hi; have hi0 : i = 0 := (by wnf_omega); subst hi0; flist; exact hbl_ok
                    · exact hvs_fin ▸ scanTie_merge hmf_tie
                        (hrp2.trans hrp1).symm (hsc2.trans hsc1).symm

end LeanQbe.T.Examples.Vibesat.Sbva.Proofs
