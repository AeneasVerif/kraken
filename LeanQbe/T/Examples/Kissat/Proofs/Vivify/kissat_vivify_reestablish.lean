/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Vivify
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_vivify_reestablish`
(`Proofs.Vivify.kissat_vivify_reestablish`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Separation & `FC.Head` Micro-Kit -/

private def ReHeap (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array (t := i32) h.arena vs.arena ⋆ (array (t := i8) h.values vs.values ⋆
    (array (t := i32) h.level vs.level ⋆
      (ArrSet h (vivReestablishArrs.filter (· ∉ [.arena, .values, .level])) vs ⋆ R))))

private theorem re_carve {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h vivReestablishArrs vs ⋆ R) m) :
    ReHeap hp h vs R m := by
  have hc := ArrSet.carve (h := h) (as := vivReestablishArrs) (vs := vs)
    [.arena, .values, .level] (by decide) vivReestablishArrs_nodup (by decide)
  rw [hc] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm
  exact hm

private theorem re_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)

private theorem re_ld_r {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  re_ld_l (sep_comm P Q ▸ hm) hl

private theorem re_hdr_ld {h : FullHdr} {hp val : BitVec 64} {off : Nat} {P : Mem 64 → Prop}
    {m : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ P) m) : loadVal m i64 (hp + BitVec.ofNat 64 off) = some val :=
  re_ld_l hm fun hh => by
    have hbl := FullHdr.toBytes_length h
    have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hs] at hsp; have hm1 : bytes hp h.toBytes _ := hh; rw [hsp] at hm1
    exact loadVal_cell64 hm1

private theorem re_addr4 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn; exact congrArg (base + ·) (Common.bv64_mul4_eq idx).symm

private theorem re_addr1 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx.setWidth 64).toNat = (BitVec.ofNat 64 (1 * idx.toNat)).toNat
    rw [Common.bv32_setWidth64_toNat, Nat.one_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]

section HeadKit
variable {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}

private theorem re_wp_hdr {h : FullHdr} {hp val : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {off : Nat} {a : Arg Val i64} {k : Val i64 → Expr Val Cont []} (ha : a.val = hp)
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : ReHeap hp h vs R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (a, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add ha rfl <| head_wp_load rfl (re_hdr_ld hoff hs hm) hk

private theorem re_wp_ld32 {base idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont []} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl (re_addr4 base idx hn ▸ hl) hk

private theorem re_wp_ld32_off {base off : BitVec 64} {ac : Arg Val i32} {c : BitVec 32}
    {n : Nat} {v : BitVec 32} {k : Val i32 → Expr Val Cont []} (hc : ac.val = c)
    (hn : (c.setWidth 64 + off).toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (ac, ())⟩ fun p0 =>
      .let_ ⟨.add i64, (.var p0.fst, .imm off, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.fst, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.fst, ())⟩ fun p3 => .load i32 (.var p3.fst) k) m :=
  head_wp_zext hc (by decide) <| head_wp_add rfl rfl <| re_wp_ld32 hn hl hk

private theorem re_wp_ld8_z {base : BitVec 64} {idx : BitVec 32} {v : BitVec 8}
    {k : Val i8 → Expr Val Cont []}
    (hl : loadVal m i8 (base + BitVec.ofNat 64 (i8.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.add i64, (.var base, .var p0.fst, ())⟩ fun p1 => .load i8 (.var p1.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_load rfl (re_addr1 base idx ▸ hl) hk

private theorem re_sgn_jnz {op : CmpOp} {v : BitVec 8} {e₁ e₂ : Expr Val Cont []}
    (h1 : wp Γ Q X e₁ m) (h2 : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p0 =>
      .let_ ⟨.sext 8 32, (.var v, ())⟩ fun p1 =>
      .let_ ⟨.sext 8 32, (.var p0.fst, ())⟩ fun p2 =>
      .let_ ⟨.cmp op i32 .bool rfl, (.var p1.fst, .var p2.fst, ())⟩ fun pc =>
      .jnz (.var pc.fst) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl (fun _ => h1) (fun _ => h2)

private theorem re_ult_jnz {a b : BitVec 64} {e₁ e₂ : Expr Val Cont []}
    (h1 : wp Γ Q X e₁ m) (h2 : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult i64 .bool rfl, (.var a, .var b, ())⟩ fun pc =>
      .jnz (.var pc.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun _ => h1) (fun _ => h2)

private theorem re_fwd_i64 {J : Cont [i64]} {entry : Tup Cont [[i64]] → Expr Val Cont []}
    (hJ : ∀ v : BitVec 64, J (v, ()) m)
    (hent : ∀ J' : Cont [i64], (∀ v : BitVec 64, J' (v, ()) m) → wp Γ Q X (entry (J', ())) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .jump J (.var p.fst, ())) .nil) entry) m :=
  wp_join_group (ts := [i64]) (fun _ m' => m' = m)
    (fun _ p _ hm' => hm' ▸ by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ p.fst))
    (fun J' hJ' => hent J' fun v => hJ' (v, ()) m rfl)

private theorem re_lvl_group {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {l : BitVec 32} {v : BitVec 8} {body : Tup Val [i64] → Expr Val Cont []}
    (hl : l.toNat / 2 < vs.level.length) (hm : ReHeap hp h vs R m)
    (hbody : ∀ p : BitVec 64, wp Γ Q X (body (p, ())) m) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons body .nil) fun Js =>
      .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p0 =>
      .let_ ⟨.sext 8 32, (.var v, ())⟩ fun p1 =>
      .let_ ⟨.sext 8 32, (.var p0.fst, ())⟩ fun p2 =>
      .let_ ⟨.cmp .ne i32 .bool rfl, (.var p1.fst, .var p2.fst, ())⟩ fun pc =>
      .jnz (.var pc.fst)
        (.let_ ⟨.lshr i32, (.var l, .imm 1, ())⟩ fun ls =>
         .let_ ⟨.zext 32 64, (.var ls.fst, ())⟩ fun lz =>
         .let_ ⟨.mul i64, (.var lz.fst, .imm 4, ())⟩ fun lo =>
         .let_ ⟨.add i64, (.var h.level, .var lo.fst, ())⟩ fun lp =>
         .load i32 (.var lp.fst) fun ld =>
         .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun l64 => .jump Js.fst (.var l64.fst, ()))
        (.jump Js.fst (.imm 0, ()))) m := by
  refine wp_join_group (ts := [i64]) (fun _ m' => m' = m)
    (fun _ p _ hm' => hm' ▸ by rw [Blocks.get_here]; exact hbody p.fst) fun J hJ => ?_
  have hsh : ((l >>> ((1#32).toNat % 32)).setWidth 64).toNat = l.toNat / 2 := by
    rw [Common.bv32_setWidth64_toNat, show (1#32 : BitVec 32).toNat % 32 = 1 from rfl,
      Common.bv32_shr1_toNat]
  have hld : loadVal m i32 (h.level + BitVec.ofNat 64 (i32.bytes * (l.toNat / 2))) =
      some (vs.level[l.toNat / 2]'hl) :=
    re_ld_r hm fun h1 => re_ld_r h1 fun h2 => re_ld_r h2 (loadVal_array (by decide) hl)
  exact re_sgn_jnz
    (head_wp_lshr rfl rfl <| head_wp_zext rfl (by decide) <| re_wp_ld32 hsh hld <|
      head_wp_zext rfl (by decide) <| head_wp_jump rfl rfl (hJ _ m rfl))
    (head_wp_jump rfl rfl (hJ _ m rfl))
end HeadKit

/-! ## 2. Pure Backtrack Bridges & Tail Helper -/

private theorem reest_backtrackOk {h : FullHdr} {vs : ArrVals} {tlvl : BitVec 64}
    (hmv : h.max_vars.toNat < 2 * 2 ^ 28) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hte : h.trail_end.toNat ≤ h.cur_vars.toNat) (hcl : h.cur_level.toNat ≤ h.trail_end.toNat)
    (hlen : ArrLensOk h vivReestablishArrs vs) :
    BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags vs.level vs.reason
      vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score tlvl :=
  { cur_vars_le := hcv
    max_vars_lt := Nat.lt_trans hmv (by decide)
    trail_end_le := hte
    target_lvl_lt := fun hlt => Nat.lt_of_lt_of_le hlt (Nat.le_trans hcl (Nat.le_trans hte hcv))
    vals_len := (hlen .values (by decide)).symm ▸ Nat.mul_le_mul_left 2 hcv
    ptgt_len := (hlen .phases_target (by decide)).symm ▸ hcv
    pbst_len := (hlen .phases_best (by decide)).symm ▸ hcv
    fl_len := (hlen .flags (by decide)).symm ▸ hcv
    lvl_len := (hlen .level (by decide)).symm ▸ hcv
    rsns_len := (hlen .reason (by decide)).symm ▸ hcv
    trl_len := (hlen .trail (by decide)).symm ▸ hcv
    tpos_len := (hlen .trail_pos (by decide)).symm ▸ hcv
    qs_len := (hlen .q_stamp (by decide)).symm ▸ hcv
    ftrl_len := (hlen .frame_trail (by decide)).symm ▸ Nat.le_refl _
    hp_len := (hlen .heap (by decide)).symm ▸ hcv
    ps_len := (hlen .pos (by decide)).symm ▸ hcv
    sc_len := (hlen .score (by decide)).symm ▸ hcv }

private theorem reest_bt_hdr_props (h : FullHdr)
    (ta' ba' hl' unass' qsi' qss' te' prop' cl' : BitVec 64) :
    let h' := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' cl'
    VivMetaPres h h' ∧ h.CfgEq h' ∧ h'.cur_level = cl' ∧
      h' = backtrackHdrSet h h'.target_assigned h'.best_assigned h'.heap_len h'.unassigned
        h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated cl' :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl⟩

private theorem reest_arrLensOk_bt {h : FullHdr} {vs : ArrVals}
    (ta' ba' hl' unass' qsi' qss' te' prop' cl' : BitVec 64)
    {vals' ptgt' pbst' : List (BitVec 8)} {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (hlen : ArrLensOk h vivReestablishArrs vs)
    (hv : vals'.length = vs.values.length) (hpt : ptgt'.length = vs.phases_target.length)
    (hpb : pbst'.length = vs.phases_best.length) (hlv : lvl'.length = vs.level.length)
    (hr : rsns'.length = vs.reason.length) (htr : trl'.length = vs.trail.length)
    (htp : tpos'.length = vs.trail_pos.length) (hhp : hp'.length = vs.heap.length)
    (hps : ps'.length = vs.pos.length) :
    let h' := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' cl'
    let vs' : ArrVals :=
      { vs with
        values := vals', phases_target := ptgt', phases_best := pbst',
        level := lvl', reason := rsns', trail := trl', trail_pos := tpos',
        heap := hp', pos := ps' }
    ArrLensOk h' vivReestablishArrs vs' ∧ (∀ a, a ∉ vivReestablishArrs → vs' a = vs a) := by
  intro h' vs'
  refine ⟨viv_arrLensOk_of_cfgEq rfl (viv_arrLensOk_with_tag hlen fun a ha => ?_),
    fun a ha => ?_⟩
  · cases a <;> first
      | exact hv | exact hpt | exact hpb | exact hlv | exact hr | exact htr | exact htp
      | exact hhp | exact hps | rfl | exact absurd ha (by decide)
  · cases a <;> first | rfl | exact absurd (by decide) ha

private def ReestQ (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (Q : Post []) : Prop :=
  ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    VivMetaPres h h' → ArrLensOk h' vivReestablishArrs vs' →
    vs'.arena = vs.arena → vs'.flags = vs.flags → vs'.frame_trail = vs.frame_trail →
    (∀ a, a ∉ vivReestablishArrs → vs' a = vs a) → h'.cur_level.toNat ≤ h.cur_level.toNat →
    ((h' = h ∧ vs' = vs) ∨ ∃ tlvl : BitVec 64, tlvl.toNat < h.cur_level.toNat ∧
      BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason vs.trail
        vs.trail_pos vs.frame_trail vs.heap vs.pos tlvl h'.heap_len h'.unassigned
        h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated vs'.values vs'.phases_target
        vs'.phases_best vs'.level vs'.reason vs'.trail vs'.trail_pos vs'.heap vs'.pos ∧
      h' = backtrackHdrSet h h'.target_assigned h'.best_assigned h'.heap_len h'.unassigned
        h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated tlvl) →
    (Eq (h'.At hp) ⋆ ArrSet h' vivReestablishArrs vs' ⋆ R) m' → Q () m'

private theorem reest_bt_tail_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hBtArr : Γ.Has "kissat_backtrack" (backtrackArrSetSpec vivReestablishArrs))
    {hp p2 : BitVec 64} {a_hp : Arg Val i64} (ha : a_hp.val = hp)
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hmv : h.max_vars.toNat < 2 * 2 ^ 28) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hte : h.trail_end.toNat ≤ h.cur_vars.toNat) (hcl : h.cur_level.toNat ≤ h.trail_end.toNat)
    (hlen : ArrLensOk h vivReestablishArrs vs)
    (hm0 : (Eq (h.At hp) ⋆ ArrSet h vivReestablishArrs vs ⋆ R) m) (hm : ReHeap hp h vs R m)
    (hsame : Q () m) (hQ : ReestQ hp h vs R Q) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => .ret ()) .nil) fun Js =>
      .let_ ⟨.cmp .ugt i64 .bool rfl, (.var p2, .imm 0, ())⟩ fun c0 =>
      .jnz (.var c0.fst)
        (.let_ ⟨.sub i64, (.var p2, .imm 1, ())⟩ fun s0 =>
         .let_ ⟨.add i64, (a_hp, .imm 160, ())⟩ fun pa =>
         .load i64 (.var pa.fst) fun ld =>
         .let_ ⟨.cmp .ult i64 .bool rfl, (.var s0.fst, .var ld, ())⟩ fun c1 =>
         .jnz (.var c1.fst)
           (.let_ ⟨.sub i64, (.var p2, .imm 1, ())⟩ fun s1 =>
            .call (as := [i64, i64]) (bs := []) "kissat_backtrack" (a_hp, .var s1.fst, ())
              fun _ => .jump Js.fst ())
           (.jump Js.fst ()))
        (.jump Js.fst ())) m := by
  refine wp_join0 (fun m4 => Q () m4)
    (fun _ _ hq => by rw [Blocks.get_here]; exact head_wp_ret rfl hq)
    fun _ hJ4 => head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl ?_
      (fun _ => head_wp_jump rfl rfl (hJ4 m hsame))
  intro _
  refine head_wp_sub rfl rfl <| re_wp_hdr ha (by decide) h.slice_cur_level hm <|
    head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl ?_ (fun _ => head_wp_jump rfl rfl (hJ4 m hsame))
  intro hlt_b
  have hlt_lvl : (p2 - 1#64).toNat < h.cur_level.toNat := of_decide_eq_true hlt_b
  refine head_wp_sub rfl rfl <|
    head_wp_call (vs := (hp, p2 - 1#64, ())) (by dsimp only [vals]; rw [ha]; rfl) <|
    hBtArr (hp, p2 - 1#64, ()) m _ X ?_
  dsimp only [backtrackArrSetSpec]
  refine ⟨h, vs, R, reest_backtrackOk hmv hcv hte hcl hlen, hm0, ?_⟩
  simp only [Nat.not_le_of_gt hlt_lvl, ↓reduceIte]
  intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst'
    lvl' rsns' trl' tpos' hp' ps' m' hpost hm'
  let h' := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' (p2 - 1#64)
  let vs' : ArrVals :=
    { vs with
      values := vals', phases_target := ptgt', phases_best := pbst',
      level := lvl', reason := rsns', trail := trl',
      trail_pos := tpos', heap := hp', pos := ps' }
  have ⟨hpt', hpb', hvl', hll', hr', htr', htp', hhp', hps', _⟩ := hpost
  have ⟨hmp, _, hcl', hheq⟩ :=
    reest_bt_hdr_props h ta' ba' hl' unass' qsi' qss' te' prop' (p2 - 1#64)
  have ⟨hlen', hun'⟩ := reest_arrLensOk_bt ta' ba' hl' unass' qsi' qss' te' prop' (p2 - 1#64)
    hlen hvl' hpt' hpb' hll' hr' htr' htp' hhp' hps'
  exact head_wp_jump rfl rfl <| hJ4 m' (hQ h' vs' m' hmp hlen' rfl rfl rfl hun'
    (hcl'.symm ▸ Nat.le_of_lt hlt_lvl) (Or.inr ⟨p2 - 1#64, hlt_lvl, hpost, hheq⟩) hm')

/-! ## 3. Main WP Proof -/

/-- WP soundness proof for `kissat_vivify_reestablish` against `vivReestablishSpec`. -/
public theorem kissat_vivify_reestablish_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) :
    ∀ a m Q X, vivReestablishSpec a m Q X →
      Func.wp Γ kissat_vivify_reestablish_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, hmv, hac, hcv, hal, hte, hcl, hlen, ha, _hbti, href, hm0, hQ⟩
  have hBtArr := backtrackArrSetSpec_of_spec vivReestablishArrs_nodup
    (by decide : vivUnreasonArrs ⊆ vivReestablishArrs) hBt
  unfold dimacsBound at hmv hac
  have hsame : Q () m :=
    hQ h vs m (VivMetaPres.refl h) hlen rfl rfl rfl (fun _ _ => rfl) (Nat.le_refl _)
      (Or.inl ⟨rfl, rfl⟩) hm0
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hvl_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hll_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hwf := ha.refs_wf cref.toNat href
  have hbd_ar : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length :=
    har_len.symm ▸ Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1 hal)
  have hcr_len : cref.toNat < vs.arena.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
      (har_len.symm ▸ Nat.le_trans hwf.1 hal)
  have hm := re_carve hm0
  dsimp only [Func.wp, kissat_vivify_reestablish_body]
  refine re_wp_hdr rfl (by decide) h.slice_cur_level hm <| head_wp_cmp_eq rfl rfl <|
    head_wp_jnz rfl (fun _ => head_wp_ret rfl hsame) fun _ =>
    re_wp_hdr rfl (by decide) h.slice_arena hm <| head_wp_zext rfl (by decide) <|
    re_wp_ld32 (Common.bv32_setWidth64_toNat cref)
      (re_ld_r hm (loadVal_array (t := i32) (by decide) hcr_len)) <|
    head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <|
    head_wp_jnz rfl (fun _ => head_wp_ret rfl hsame) fun hgf => ?_
  have hng : arenaClauseGarb vs.arena cref.toNat = false := by
    dsimp only [Arg.val] at hgf; unfold arenaClauseGarb arenaHdr
    rw [List.getElem?_eq_getElem hcr_len, Option.getD_some]; exact hgf
  have hcr4_u64 : cref.toNat + 4 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right cref.isLt 4) (by decide)
  have hcr3_n : (cref.setWidth 64 + 3#64).toNat = cref.toNat + 3 := by
    rw [Common.bv64_add3_toNat (Common.bv32_setWidth64_toNat cref ▸ Nat.lt_of_succ_lt hcr4_u64),
      Common.bv32_setWidth64_toNat]
  have hcr4_n : (cref.setWidth 64 + 4#64).toNat = cref.toNat + 4 := by
    rw [Common.bv64_add4_toNat (Common.bv32_setWidth64_toNat cref ▸ hcr4_u64),
      Common.bv32_setWidth64_toNat]
  have hcr3_lt : cref.toNat + 3 < vs.arena.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 0 < 3) hwf.2.1) _)
      hbd_ar
  have hcr4_lt : cref.toNat + 4 < vs.arena.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 1 < 3) hwf.2.1) _)
      hbd_ar
  let l0 := vs.arena[cref.toNat + 3]'hcr3_lt; let l1 := vs.arena[cref.toNat + 4]'hcr4_lt
  have hl0_lt : l0.toNat < 2 * h.cur_vars.toNat :=
    ha.lits_lt cref.toNat href hng _ <| (Dense.arenaClauseLits_mem_iff hbd_ar).mpr
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) hwf.2.1,
        by rw [Nat.add_zero, List.getElem?_eq_getElem hcr3_lt, Option.getD_some]⟩
  have hl1_lt : l1.toNat < 2 * h.cur_vars.toNat :=
    ha.lits_lt cref.toNat href hng _ <| (Dense.arenaClauseLits_mem_iff hbd_ar).mpr
      ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hwf.2.1,
        by rw [List.getElem?_eq_getElem hcr4_lt, Option.getD_some]⟩
  have hl0_v : l0.toNat < vs.values.length :=
    hvl_len.symm ▸ Nat.lt_of_lt_of_le hl0_lt (Nat.mul_le_mul_left 2 hcv)
  have hl1_v : l1.toNat < vs.values.length :=
    hvl_len.symm ▸ Nat.lt_of_lt_of_le hl1_lt (Nat.mul_le_mul_left 2 hcv)
  have hl0_lv : l0.toNat / 2 < vs.level.length :=
    hll_len.symm ▸ Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hl0_lt (Nat.mul_le_mul_left 2 hcv))
  have hl1_lv : l1.toNat / 2 < vs.level.length :=
    hll_len.symm ▸ Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hl1_lt (Nat.mul_le_mul_left 2 hcv))
  have hld_v : ∀ {i : Nat} (hi : i < vs.values.length),
      loadVal m i8 (h.values + BitVec.ofNat 64 (i8.bytes * i)) = some (vs.values[i]'hi) :=
    fun hi => re_ld_r hm fun h1 => re_ld_r h1 (loadVal_array (by decide) hi)
  refine re_wp_hdr rfl (by decide) h.slice_values hm <|
    re_wp_hdr rfl (by decide) h.slice_level hm <|
    re_wp_ld32_off rfl hcr3_n (re_ld_r hm (loadVal_array (t := i32) (by decide) hcr3_lt)) <|
    re_wp_ld32_off rfl hcr4_n (re_ld_r hm (loadVal_array (t := i32) (by decide) hcr4_lt)) <|
    re_wp_ld8_z (hld_v hl0_v) <| re_wp_ld8_z (hld_v hl1_v) <|
    re_lvl_group hl0_lv hm fun _p0 => re_lvl_group hl1_lv hm fun _p1 =>
    wp_join_group (ts := [i64]) (fun _ m' => m = m') ?_ fun J3 hJ3 => ?_
  · rintro _ ⟨p2, ⟨⟩⟩ _ rfl; rw [Blocks.get_here]
    exact reest_bt_tail_wp hBtArr rfl hmv hcv hte hcl hlen hm0 hm hsame hQ
  · have hJ3' : ∀ v : BitVec 64, J3 (v, ()) m := fun v => hJ3 (v, ()) m rfl
    exact re_sgn_jnz
      (re_fwd_i64 hJ3' fun _ h4 => re_sgn_jnz
        (re_fwd_i64 h4 fun _ h5 => re_ult_jnz (head_wp_jump rfl rfl (h5 _))
          (head_wp_jump rfl rfl (h5 _)))
        (re_fwd_i64 h4 fun _ h5 => re_sgn_jnz (head_wp_jump rfl rfl (h5 _))
          (re_fwd_i64 h5 fun _ h6 => re_ult_jnz (head_wp_jump rfl rfl (h6 _))
            (head_wp_jump rfl rfl (h6 _)))))
      (re_fwd_i64 hJ3' fun _ h4 => re_sgn_jnz
        (re_fwd_i64 h4 fun _ h5 => re_sgn_jnz (head_wp_jump rfl rfl (h5 _))
          (re_fwd_i64 h5 fun _ h6 => re_ult_jnz (head_wp_jump rfl rfl (h6 _))
            (head_wp_jump rfl rfl (h6 _))))
        (head_wp_jump rfl rfl (h4 _)))

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
