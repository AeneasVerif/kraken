/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_bve_elim_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_push
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_dec_clause_count
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FrameCalc WP Soundness Proof for `kissat_bve_elim_clause`
(`Proofs.Gates.kissat_bve_elim_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Gates

private theorem bv8_eq_zero_of_sext32 {x : BitVec 8} (h : x.signExtend 32 = 0#32) : x = 0#8 :=
  BitVec.eq_of_toInt_eq (by rw [← BitVec.toInt_signExtend_of_le (by decide : 8 ≤ 32), h]; rfl)

private theorem bv32_zext64_eq (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem bv64_shl1_eq (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< 1#64).toNat = 2 * x.toNat := by
  have hx : x.toNat * 2 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right x.isLt (by decide : 0 < 2)) (by decide)
  change (BitVec.setWidth 64 x <<< (1 : Nat)).toNat = 2 * x.toNat
  rw [BitVec.toNat_shiftLeft, bv32_zext64_eq, Nat.shiftLeft_eq, Nat.pow_one,
    Nat.mod_eq_of_lt hx, Nat.mul_comm]

private theorem decClauseCountHdr_rel (h : FullHdr) (hdr : BitVec 32) :
    GatesBveHdrRel h (decClauseCountHdr h hdr) := by
  unfold decClauseCountHdr
  split
  · exact ⟨h.arena_garbage, h.num_irred, h.num_redundant, by cases h; rfl⟩
  · split
    · split
      · exact ⟨h.arena_garbage, h.num_irred, h.num_redundant - 1#64, rfl⟩
      · exact ⟨h.arena_garbage, h.num_irred, h.num_redundant, by cases h; rfl⟩
    · split
      · exact ⟨h.arena_garbage, h.num_irred - 1#64, h.num_redundant, rfl⟩
      · exact ⟨h.arena_garbage, h.num_irred, h.num_redundant, by cases h; rfl⟩

private theorem gatesBveHdrRel_cfgEq {h h' : FullHdr} (hr : GatesBveHdrRel h h') :
    h.CfgEq h' := by
  rcases hr with ⟨_, _, _, rfl⟩; rfl

private theorem set_arena_garbage_of_hdrRel {h h1 : FullHdr} (hr : GatesBveHdrRel h h1)
    (ag : BitVec 64) : GatesBveHdrRel h (h1.set_arena_garbage ag) := by
  rcases hr with ⟨_, ni1, nr1, rfl⟩
  exact ⟨ag, ni1, nr1, rfl⟩

private theorem bveFlagsRel_set {vals : List (BitVec 8)} {fl0 fl : List (BitVec 32)}
    {uv : BitVec 32} (hrel : BveFlagsRel vals fl0 fl) (huv : uv.toNat < fl0.length)
    (hval' : vals[2 * uv.toNat]?.getD 0#8 = 0#8) :
    BveFlagsRel vals fl0 (fl.set uv.toNat ((fl[uv.toNat]'(hrel.1.symm ▸ huv)) ||| 16#32)) := by
  refine ⟨by rw [List.length_set, hrel.1], fun j hj => ?_⟩
  by_cases hjv : j = uv.toNat
  · subst hjv
    have hfl_j : (fl.set uv.toNat ((fl[uv.toNat]'(hrel.1.symm ▸ huv)) ||| 16#32))[uv.toNat]? =
        some ((fl[uv.toNat]'(hrel.1.symm ▸ huv)) ||| 16#32) := by
      rw [List.getElem?_set_self (hrel.1.symm ▸ huv)]
    have hfl_eq : fl[uv.toNat]'(hrel.1.symm ▸ huv) = fl[uv.toNat]?.getD 0#32 := by
      rw [List.getElem?_eq_getElem (hrel.1.symm ▸ huv), Option.getD_some]
    rcases hrel.2 uv.toNat huv with heq | ⟨_, hset⟩
    · right; refine ⟨hval', ?_⟩; rw [hfl_j, hfl_eq, heq]
    · right; refine ⟨hval', ?_⟩
      rw [hfl_j, hfl_eq, hset, Option.getD_some, BitVec.or_assoc,
        show (16#32 ||| 16#32) = 16#32 from rfl]
  · rw [List.getElem?_set_ne (Ne.symm hjv)]; exact hrel.2 j hj

private theorem bve_elim_scr_upd {scr0 scri : List (BitVec 32)} {hidx : Nat}
    {hidxv : BitVec 32} {hlen' cv : BitVec 64}
    (hhidxv_eq : hidxv.toNat = hidx)
    (hidx_lt_scr : hidxv.toNat < scri.length)
    (hscr_fr : ScrFrame scr0 scri hidx (hidx + 1))
    (hhidx_le : (scri[hidx]?.getD 0#32).toNat ≤ cv.toNat)
    (hhlen' : (BitVec.setWidth 64 (scri[hidxv.toNat]'hidx_lt_scr)).toNat ≤ cv.toNat →
      hlen'.toNat ≤ cv.toNat) :
    ScrFrame scr0 (scri.set hidxv.toNat (hlen'.setWidth 32)) hidx (hidx + 1) ∧
    ((scri.set hidxv.toNat (hlen'.setWidth 32))[hidx]?.getD 0#32).toNat ≤ cv.toNat := by
  have hhidx_in : (BitVec.setWidth 64 (scri[hidxv.toNat]'hidx_lt_scr)).toNat ≤ cv.toNat := by
    rw [bv32_zext64_eq]
    rw [← hhidxv_eq, List.getElem?_eq_getElem hidx_lt_scr, Option.getD_some] at hhidx_le
    exact hhidx_le
  have hhlen_lt := hhlen' hhidx_in
  refine ⟨?_, ?_⟩
  · rw [← hhidxv_eq] at hscr_fr ⊢
    exact scrFrame_trans_sub hscr_fr
      ⟨List.length_set, fun k _ hne => List.getElem?_set_ne
        (fun he => by
          rcases hne with hlt | hge
          · exact Nat.ne_of_gt hlt he
          · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hge) he)⟩
      (Nat.le_refl _) (Nat.le_refl _)
  · rw [← hhidxv_eq, List.getElem?_set_self hidx_lt_scr, Option.getD_some]
    exact Nat.le_trans (by rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _) hhlen_lt

/-! ## Boxed Spatial Footprint & Abstract Permutations (Zero `FullHdr.At` Expansion!) -/

private def BveTailBox (hp : BitVec 64) (h h2 : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h2.At hp) ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆
    (array (t := i32) h.watch_stk vs.watch_stk ⋆
      (array (t := i32) h.q_stamp vs.q_stamp ⋆ (array64 h.score vs.score ⋆ R))))

private def bveClauseMem (hp : BitVec 64) (h h2 : FullHdr) (vs : ArrVals)
    (ar1 fl scr ws1 : List (BitVec 32)) (ss : List (BitVec 64)) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  array (t := i32) h.flags fl ⋆
    (array (t := i8) h.values vs.values ⋆
      (array (t := i32) h.arena ar1 ⋆
        (array (t := i32) h.scratch_buf scr ⋆
          (array (t := i32) h.work_stk1 ws1 ⋆
            (array64 h.sim_sig ss ⋆ BveTailBox hp h h2 vs R)))))

private def bveLoopInv (hp : BitVec 64) (h h2 : FullHdr) (vs : ArrVals)
    (ar1 : List (BitVec 32)) (R : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  ∃ (fl' scr' ws1' : List (BitVec 32)) (ss' : List (BitVec 64)),
    BveFlagsRel vs.values vs.flags fl' ∧
    ScrFrame vs.scratch_buf scr' (bveHeapIdx h) (bveHeapIdx h + 1) ∧
    (scr'[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
    ws1'.length = 2 * h.max_vars.toNat ∧ ss'.length = h.max_vars.toNat ∧
    bveClauseMem hp h h2 vs ar1 fl' scr' ws1' ss' R m'

private theorem bve_perm2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by framecalc

private theorem bve_perm3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ (B ⋆ D))) m := by framecalc

private theorem bve_perm4 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ E)))) m := by framecalc

private theorem bve_perm4_un {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (hm : (D ⋆ (A ⋆ (B ⋆ (C ⋆ E)))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m := by framecalc

private theorem bve_perm_hdr_front {Fl Vl Ar Sc W1 Ss Hd Tail : Mem 64 → Prop} {m : Mem 64}
    (hm : (Fl ⋆ (Vl ⋆ (Ar ⋆ (Sc ⋆ (W1 ⋆ (Ss ⋆ (Hd ⋆ Tail))))))) m) :
    (Hd ⋆ (Fl ⋆ (Vl ⋆ (Ar ⋆ (Sc ⋆ (W1 ⋆ (Ss ⋆ Tail))))))) m := by framecalc

private theorem bve_perm_hdr_back {Fl Vl Ar Sc W1 Ss Hd Tail : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ (Fl ⋆ (Vl ⋆ (Ar ⋆ (Sc ⋆ (W1 ⋆ (Ss ⋆ Tail))))))) m) :
    (Fl ⋆ (Vl ⋆ (Ar ⋆ (Sc ⋆ (W1 ⋆ (Ss ⋆ (Hd ⋆ Tail))))))) m := by framecalc

private theorem bve_perm_in {Hd Vl Fl Ar Wv Ws Qs Sc W1 Ss Sb R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((Hd ⋆ (Vl ⋆ (Fl ⋆ (Ar ⋆ (Wv ⋆ (Ws ⋆ (Qs ⋆ (Sc ⋆ (W1 ⋆ (Ss ⋆ Sb)))))))))) ⋆ R) m) :
    (Hd ⋆ (Fl ⋆ (Vl ⋆ (Ar ⋆ (Sb ⋆ (W1 ⋆ (Ss ⋆ (Wv ⋆ (Ws ⋆ (Qs ⋆ (Sc ⋆ R))))))))))) m := by
  framecalc

private theorem bve_perm_out {Hd Vl Fl Ar Wv Ws Qs Sc W1 Ss Sb R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Fl ⋆ (Vl ⋆ (Ar ⋆ (Sb ⋆ (W1 ⋆ (Ss ⋆ (Hd ⋆ (Wv ⋆ (Ws ⋆ (Qs ⋆ (Sc ⋆ R))))))))))) m) :
    ((Hd ⋆ (Vl ⋆ (Fl ⋆ (Ar ⋆ (Wv ⋆ (Ws ⋆ (Qs ⋆ (Sc ⋆ (W1 ⋆ (Ss ⋆ Sb)))))))))) ⋆ R) m := by
  framecalc

private theorem bve_perm_push_in {Fl Vl Ar Sb W1 Ss Hd Wv Ws Qs Sc R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Fl ⋆ (Vl ⋆ (Ar ⋆ (Sb ⋆ (W1 ⋆ (Ss ⋆ (Hd ⋆ (Wv ⋆ (Ws ⋆ (Qs ⋆ (Sc ⋆ R))))))))))) m) :
    ((((((((Hd ⋆ Wv) ⋆ Ws) ⋆ Qs) ⋆ Sc) ⋆ W1) ⋆ Ss) ⋆ Std.ExtHashMap.emp) ⋆
      ((((Vl ⋆ Fl) ⋆ Ar) ⋆ Sb) ⋆ R)) m := by framecalc

private theorem bve_perm_push_out {Fl Vl Ar Sb W1 Ss Hd Wv Ws Qs Sc R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((((((((Hd ⋆ Wv) ⋆ Ws) ⋆ Qs) ⋆ Sc) ⋆ W1) ⋆ Ss) ⋆ Std.ExtHashMap.emp) ⋆
      ((((Vl ⋆ Fl) ⋆ Ar) ⋆ Sb) ⋆ R)) m) :
    (Sb ⋆ (Fl ⋆ (Vl ⋆ (Ar ⋆ (W1 ⋆ (Ss ⋆ (Hd ⋆ (Wv ⋆ (Ws ⋆ (Qs ⋆ (Sc ⋆ R))))))))))) m := by
  framecalc

private theorem bve_elim_exit_finish {hp : BitVec 64} {cr : BitVec 32}
    {h h2 : FullHdr} {vs : ArrVals} {ar1 fli scri ws1i : List (BitVec 32)}
    {ssi : List (BitVec 64)} {R : Mem 64 → Prop} {Q : Post []} {mOut : Mem 64}
    (hrel02 : GatesBveHdrRel (h.set_ant_sz 0#64) h2)
    (hlen : ArrLensOk h bveElimClauseArrs vs)
    (har1_len : ar1.length = h.arena_cap.toNat)
    (hfl_len : vs.flags.length = h.max_vars.toNat)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hfl_rel : BveFlagsRel vs.values vs.flags fli)
    (hgarb : GateClausesMarkedGarb (fun i => i = cr.toNat) vs.arena ar1)
    (hscr_fr : ScrFrame vs.scratch_buf scri (bveHeapIdx h) (bveHeapIdx h + 1))
    (hhidx_le : (scri[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hws1i : ws1i.length = 2 * h.max_vars.toNat)
    (hssi : ssi.length = h.max_vars.toNat)
    (hQ : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      GatesBveHdrRel h h' →
      ArrLensOk h' bveElimClauseArrs vs' →
      vs'.values = vs.values → vs'.watch_vec = vs.watch_vec →
      vs'.watch_stk = vs.watch_stk → vs'.q_stamp = vs.q_stamp → vs'.score = vs.score →
      BveFlagsRel vs.values vs.flags vs'.flags →
      GateClausesMarkedGarb (fun i => i = cr.toNat) vs.arena vs'.arena →
      ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) →
      (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' bveElimClauseArrs vs' ⋆ R) m' →
      Q () m')
    (hmOut : bveClauseMem hp h (h2.set_ant_sz h.ant_sz) vs ar1 fli scri ws1i ssi R mOut) :
    Q () mOut := by
  let vsf := ((((vs.set .arena ar1).set .flags fli).set .scratch_buf scri).set
    .work_stk1 ws1i).set .sim_sig ssi
  have hrel02_rest : GatesBveHdrRel h (h2.set_ant_sz h.ant_sz) := by
    rcases hrel02 with ⟨ag2, ni2, nr2, e⟩
    exact ⟨ag2, ni2, nr2, by rw [e]; cases h; rfl⟩
  have hcfg : h.CfgEq (h2.set_ant_sz h.ant_sz) := gatesBveHdrRel_cfgEq hrel02_rest
  rcases hrel02_rest with ⟨ag2, ni2, nr2, h2f_eq⟩
  have hlenf : ArrLensOk (h2.set_ant_sz h.ant_sz) bveElimClauseArrs vsf :=
    arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set
      (arrLensOk_subset_congr_hdr hcfg (fun _ hx => hx) hlen)
      .arena ar1 (by change ar1.length = (h2.set_ant_sz h.ant_sz).arena_cap.toNat
                     rw [h2f_eq]; exact har1_len))
      .flags fli (by change fli.length = (h2.set_ant_sz h.ant_sz).max_vars.toNat
                     rw [h2f_eq]; exact hfl_rel.1.trans hfl_len))
      .scratch_buf scri (by change scri.length = (h2.set_ant_sz h.ant_sz).scratch_cap.toNat
                            rw [h2f_eq]; exact hscr_fr.1.trans hscr_len))
      .work_stk1 ws1i (by change ws1i.length = 2 * (h2.set_ant_sz h.ant_sz).max_vars.toNat
                          rw [h2f_eq]; exact hws1i))
      .sim_sig ssi (by change ssi.length = (h2.set_ant_sz h.ant_sz).max_vars.toNat
                       rw [h2f_eq]; exact hssi)
  refine hQ (h2.set_ant_sz h.ant_sz) vsf mOut ⟨ag2, ni2, nr2, h2f_eq⟩ hlenf rfl rfl rfl rfl rfl
    hfl_rel hgarb hscr_fr hhidx_le ?_
  rw [← ArrSet.congr_hdr hcfg (as := bveElimClauseArrs), bveElimClauseArrs]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, Std.ExtHashMap.sep_emp]
  exact bve_perm_out hmOut

private theorem bve_elim_push_pre {hp hlen_in : BitVec 64} {uv : BitVec 32}
    {h h2 : FullHdr} {vs : ArrVals} {fl' ar1 ws1i scri : List (BitVec 32)}
    {ssi : List (BitVec 64)} {R : Mem 64 → Prop} {Q0 : Post [i64]} {X : XPost} {m3 : Mem 64}
    (hb : GatesBveBounds h) (hrel02 : GatesBveHdrRel (h.set_ant_sz 0#64) h2)
    (hlen : ArrLensOk h bveElimClauseArrs vs)
    (hws1i : ws1i.length = 2 * h.max_vars.toNat)
    (hssi : ssi.length = h.max_vars.toNat)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hm3 : bveClauseMem hp h h2 vs ar1 fl' scri ws1i ssi R m3)
    (hPost : ∀ (hlen' : BitVec 64) (ws1' : List (BitVec 32)) (ss' : List (BitVec 64))
        (m4 : Mem 64),
      ws1'.length = 2 * h.max_vars.toNat →
      ss'.length = h.max_vars.toNat →
      (hlen_in.toNat ≤ h.cur_vars.toNat → hlen'.toNat ≤ h.cur_vars.toNat) →
      (array (t := i32) h.scratch_buf scri ⋆
        (array (t := i32) h.flags fl' ⋆
          (array (t := i8) h.values vs.values ⋆
            (array (t := i32) h.arena ar1 ⋆
              (array (t := i32) h.work_stk1 ws1' ⋆
                (array64 h.sim_sig ss' ⋆ BveTailBox hp h h2 vs R)))))) m4 →
      Q0 (hlen', ()) m4) :
    elimHeapPushSpec (hp, hlen_in, uv, ()) m3 Q0 X := by
  have hb0 : GatesBveBounds (h.set_ant_sz 0#64) :=
    ⟨hb.1, hb.2, hb.3, hb.4, hb.5, hb.6, hb.7, hb.8⟩
  have hb2 : GatesBveBounds h2 := gatesBveHdrRel_bounds hb0 hrel02
  rcases hrel02 with ⟨_, _, _, he⟩
  have h2_mv : h2.max_vars = h.max_vars := by rw [he]; rfl
  have h2_wc : h2.wcap = h.wcap := by rw [he]; rfl
  have h2_cv : h2.cur_vars = h.cur_vars := by rw [he]; rfl
  have h2_wl : h2.wlen = h.wlen := by rw [he]; rfl
  have h2_wv : h2.watch_vec = h.watch_vec := by rw [he]; rfl
  have h2_ws : h2.watch_stk = h.watch_stk := by rw [he]; rfl
  have h2_qs : h2.q_stamp = h.q_stamp := by rw [he]; rfl
  have h2_sc : h2.score = h.score := by rw [he]; rfl
  have h2_ws1 : h2.work_stk1 = h.work_stk1 := by rw [he]; rfl
  have h2_ss : h2.sim_sig = h.sim_sig := by rw [he]; rfl
  refine ⟨h2, vs.watch_vec, vs.watch_stk, vs.q_stamp, ws1i, vs.score, ssi, none,
    array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags fl' ⋆
      array (t := i32) h.arena ar1 ⋆ array (t := i32) h.scratch_buf scri ⋆ R,
    ⟨⟨hb2.max_vars_lt, hb2.wcap_lt, hb2.cur_vars_le, hb2.wlen_le,
      by rw [h2_mv]; exact hlen .watch_vec (by decide),
      by rw [h2_wc]; exact hlen .watch_stk (by decide),
      by rw [h2_mv]; exact hlen .q_stamp (by decide),
      by rw [h2_mv]; exact hlen .score (by decide)⟩,
     ⟨hb2.max_vars_lt, hb2.cur_vars_le,
      by rw [h2_mv]; exact hws1i, by rw [h2_mv]; exact hssi⟩⟩,
    by dsimp only [BveOccOk]; rw [show h2.ant_sz = 0#64 by rw [he]; rfl]; decide,
    by rw [h2_cv, h2_wl]; exact hlay,
    by dsimp only [bveOccFrame]
       rw [h2_wv, h2_ws, h2_qs, h2_sc, h2_ws1, h2_ss]
       exact bve_perm_push_in hm3,
    fun hlen' ws1' ss' m4 hws1' hss' hhlen' hm4 => ?_⟩
  rw [h2_mv] at hws1' hss'; rw [h2_cv] at hhlen'
  dsimp only [bveOccFrame] at hm4
  rw [h2_wv, h2_ws, h2_qs, h2_sc, h2_ws1, h2_ss] at hm4
  exact hPost hlen' ws1' ss' m4 hws1' hss' hhlen' (bve_perm_push_out hm4)

/-! ## Subexpression Slices & 2-Atom Building-Block Lemmas -/

private c0_subexpr_slice! bveEntryHdr from kissat_bve_elim_clause_body at []
  cut [kAr at [to_load, loadSkip]]
private c0_subexpr bveAfterHdr from kissat_bve_elim_clause_body at [to_load, loadSkip]
private c0_subexpr_slice! bveEntryAr from bveAfterHdr at []
  cut [kZero at [to_jnz, jnzF]]
private c0_subexpr bveNotGarb from bveAfterHdr at [to_jnz, jnzF]
private c0_subexpr_slice! bveZeroAnt from bveNotGarb at []
  cut [kDec at [to_call]]
private c0_subexpr bveDecAndRest from bveNotGarb at [to_call]
private c0_subexpr_slice! bveDecCall from bveDecAndRest at []
  cut [kPost at [callSkip]]
private c0_subexpr bvePostDec from bveDecAndRest at [callSkip]
private c0_subexpr_slice! bveMarkGarb from bvePostDec at []
  cut [kHdr2 at [to_store, storeSkip]]
private c0_subexpr bvePostGarb from bvePostDec at [to_store, storeSkip]
private c0_subexpr_slice! bveSetupHdr from bvePostGarb at []
  cut [kWhile at [to_group, body 0]]
private c0_subexpr bveWhile from bvePostGarb at [to_group, body 0]
private c0_subexpr! bveLoop from bveWhile at [to_group, body 0]
private c0_subexpr_slice! bveLoopHead from bveLoop at []
  cut [kIn at [to_jnz, jnzT], kOut at [to_jnz, jnzF]]
private c0_subexpr bveExit from bveLoop at [to_jnz, jnzF]
private c0_subexpr bveInLoop from bveLoop at [to_jnz, jnzT]
private c0_subexpr_slice! bveLoadLit from bveInLoop at []
  cut [kLit at [to_group]]
private c0_subexpr bveLitJoin from bveInLoop at [to_group]
private c0_subexpr_slice! bveLitNe from bveLitJoin at [entry]
  cut [kUv at [to_jnz, jnzT, to_group]]
private c0_subexpr bveUvJoin from bveLitJoin at [entry, to_jnz, jnzT, to_group]
private c0_subexpr_slice! bveCheckUvFl from bveUvJoin at [entry]
  cut [kVal at [to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr_slice! bveCheckUvVal from bveUvJoin
  at [entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]
  cut [kAct at [to_jnz, jnzT]]
private c0_subexpr bveActJoin from bveUvJoin
  at [entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]
private c0_subexpr bveFlagOr from bveActJoin at [entry]
private c0_subexpr bvePushBody from bveActJoin at [body 0]
private c0_subexpr_slice! bveLoadHlen from bvePushBody at []
  cut [kPush at [to_call]]
private c0_subexpr bvePushCall from bvePushBody at [to_call]
private c0_subexpr bveStoreHlen from bvePushCall at [callSkip]

private theorem bveEntryHdr_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h : FullHdr} {R_hdr : Mem 64 → Prop}
    {kAr : BitVec 64 → Expr Val Cont []}
    (hm : (Eq (h.At hp) ⋆ R_hdr) m) (hk : wp Γ Q X (kAr h.arena) m) :
    wp Γ Q X (bveEntryHdr hp kAr) m := by
  unfold bveEntryHdr
  sym =>
    fsteps_nogrp
    · ftactic => exact hk

private theorem bveEntryAr_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {arPtr : BitVec 64} {cr : BitVec 32} {ar : List (BitVec 32)} {R_ar : Mem 64 → Prop}
    {kZero : BitVec 32 → Expr Val Cont []}
    (har_lt61 : ar.length < 2 ^ 61) (hcr_bd : cr.toNat < ar.length)
    (hm : (array (t := i32) arPtr ar ⋆ R_ar) m)
    (hRet : Q () m)
    (hk : wp Γ Q X (kZero (ar[cr.toNat]'hcr_bd)) m) :
    wp Γ Q X (bveEntryAr cr arPtr kZero) m := by
  have hz : (BitVec.setWidth 64 cr).toNat = cr.toNat := bv32_zext64_eq cr
  have hz_bd : (BitVec.setWidth 64 cr).toNat < ar.length := hz.symm ▸ hcr_bd
  have _ := har_lt61; have _ := hz_bd
  unfold bveEntryAr
  sym =>
    fsteps_nogrp
    · ftactic => exact hk

private theorem bveZeroAnt_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h : FullHdr} {R_hdr : Mem 64 → Prop}
    {kDec : BitVec 64 → Expr Val Cont []}
    (hm : (Eq (h.At hp) ⋆ R_hdr) m)
    (hk : ∀ m' : Mem 64, (Eq ((h.set_ant_sz 0#64).At hp) ⋆ R_hdr) m' →
      wp Γ Q X (kDec h.ant_sz) m') :
    wp Γ Q X (bveZeroAnt hp kDec) m := by
  unfold bveZeroAnt
  sym =>
    fsteps_nogrp
    · ftactic => exact hk _ (by assumption)

private theorem bveMarkGarb_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {arPtr : BitVec 64} {cr hdr : BitVec 32} {ar : List (BitVec 32)} {R_ar : Mem 64 → Prop}
    {kHdr2 : BitVec 32 → Expr Val Cont []}
    (har_lt61 : ar.length < 2 ^ 61)
    (hcr_bd : cr.toNat < ar.length) (hcr2_lt : cr.toNat + 2 < ar.length)
    (hm : (array (t := i32) arPtr ar ⋆ R_ar) m)
    (hk : ∀ m' : Mem 64,
      (array (t := i32) arPtr (ar.set cr.toNat (hdr ||| 0x00080000#32)) ⋆ R_ar) m' →
      wp Γ Q X (kHdr2 (ar[cr.toNat + 2]'hcr2_lt)) m') :
    wp Γ Q X (bveMarkGarb cr arPtr hdr kHdr2) m := by
  have hz : (BitVec.setWidth 64 cr).toNat = cr.toNat := bv32_zext64_eq cr
  have hz2 : (BitVec.setWidth 64 cr + 2#64).toNat = cr.toNat + 2 := by
    rw [BitVec.toNat_add, hz]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hcr2_lt (Nat.lt_trans har_lt61 (by decide)))
  have hz_bd : (BitVec.setWidth 64 cr).toNat < ar.length := hz.symm ▸ hcr_bd
  have hz2_bd : (BitVec.setWidth 64 cr + 2#64).toNat < ar.length := hz2.symm ▸ hcr2_lt
  have _ := har_lt61; have _ := hz_bd; have _ := hz2_bd
  unfold bveMarkGarb
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i pk hpk _ hm'
        exact hk _ (hpk ▸ hm')

private theorem bveSetupHdr_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {sz : BitVec 32} {h h1 : FullHdr} {R_hdr : Mem 64 → Prop}
    {kWhile : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → Expr Val Cont []}
    (hcfg : h.CfgEq h1)
    (hcv_eq : h1.cur_vars = h.cur_vars)
    (hm : (Eq (h1.At hp) ⋆ R_hdr) m)
    (hk : ∀ (hidxv : BitVec 32) (m2 : Mem 64),
      let h2 := h1.set_arena_garbage (h1.arena_garbage + 3#64 + sz.setWidth 64)
      hidxv.toNat = bveHeapIdx h →
      (Eq (h2.At hp) ⋆ R_hdr) m2 →
      wp Γ Q X (kWhile h.flags h.values h.scratch_buf h.cur_vars hidxv) m2) :
    wp Γ Q X (bveSetupHdr hp sz kWhile) m := by
  have hfl : h1.flags = h.flags := congrArg FullHdrCfg.flags hcfg
  have hvl : h1.values = h.values := congrArg FullHdrCfg.values hcfg
  have hsb : h1.scratch_buf = h.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg
  have hsc : h1.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  unfold bveSetupHdr
  sym =>
    fsteps_nogrp
    · ftactic =>
        rw [hfl, hvl, hsb, hcv_eq]
        refine wp_join_state1 (t := i32) (α := BitVec 32) (fun x => x)
          (fun hidxv m2 =>
            hidxv.toNat = bveHeapIdx h ∧
            (Eq ((h1.set_arena_garbage
              (h1.arena_garbage + 3#64 + sz.setWidth 64)).At hp) ⋆ R_hdr) m2)
          (fun _ hidxv m2 ⟨hhidxv, hm2⟩ => by
            rw [Blocks.get_here]; exact hk hidxv m2 hhidxv hm2) ?_
        intro _ _
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i hc
              have h16 : 16384 ≤ h.scratch_cap.toNat := hsc ▸ hc
              exact ⟨by dsimp only [bveHeapIdx]; rw [ite_eq_left h16]; rfl, by assumption⟩
          · ftactic =>
              rename_i hc
              have h16 : ¬16384 ≤ h.scratch_cap.toNat := hsc ▸ hc
              exact ⟨by dsimp only [bveHeapIdx]; rw [ite_eq_right h16]; rfl, by assumption⟩

private theorem bveExit_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {hp ant_sz : BitVec 64} {h2 : FullHdr} {R_hdr : Mem 64 → Prop}
    (hm : (Eq (h2.At hp) ⋆ R_hdr) m)
    (hk : ∀ mOut : Mem 64, (Eq ((h2.set_ant_sz ant_sz).At hp) ⋆ R_hdr) mOut → Q () mOut) :
    wp Γ Q X (bveExit hp ant_sz) m := by
  unfold bveExit
  sym =>
    fsteps_nogrp
    · ftactic => assumption

private theorem bveLoopHead_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {sz ii : BitVec 32} {kIn kOut : Expr Val Cont []}
    (hIn : ii.toNat < sz.toNat → wp Γ Q X kIn m)
    (hOut : wp Γ Q X kOut m) :
    wp Γ Q X (bveLoopHead sz ii kIn kOut) m := by
  unfold bveLoopHead
  sym =>
    fsteps_nogrp
    · ftactic => exact hIn (by assumption)
    · ftactic => exact hOut

private theorem bveLoadLit_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {arPtr : BitVec 64} {cr ii : BitVec 32} {ar1 : List (BitVec 32)} {R_ar : Mem 64 → Prop}
    {kLit : BitVec 32 → Expr Val Cont []}
    (har_lt61 : ar1.length < 2 ^ 61)
    (hidx_lt : cr.toNat + ii.toNat + 3 < ar1.length)
    (hm : (array (t := i32) arPtr ar1 ⋆ R_ar) m)
    (hk : wp Γ Q X (kLit (ar1[cr.toNat + ii.toNat + 3]'hidx_lt)) m) :
    wp Γ Q X (bveLoadLit cr arPtr ii kLit) m := by
  have hz_cr := bv32_zext64_eq cr
  have hz_ii := bv32_zext64_eq ii
  have hcomm : cr.toNat + 3 + ii.toNat = cr.toNat + ii.toNat + 3 := Nat.add_right_comm _ 3 _
  have hz_cr3 : (BitVec.setWidth 64 cr + 3#64).toNat = cr.toNat + 3 := by
    rw [BitVec.toNat_add, hz_cr]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ ii.toNat)
      (Nat.lt_trans (hcomm.symm ▸ hidx_lt) (Nat.lt_trans har_lt61 (by decide))))
  have hz_all : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 ii).toNat =
      cr.toNat + ii.toNat + 3 := by
    rw [BitVec.toNat_add, hz_cr3, hz_ii, hcomm]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hidx_lt (Nat.lt_trans har_lt61 (by decide)))
  have hz_bd : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 ii).toNat < ar1.length :=
    hz_all.symm ▸ hidx_lt
  have _ := har_lt61; have _ := hz_bd
  unfold bveLoadLit
  sym =>
    fsteps_nogrp
    · ftactic => exact hk

private theorem bveLitNe_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {except_lit l : BitVec 32} {kFail : Cont []} {kUv : BitVec 32 → Expr Val Cont []}
    (hOk : wp Γ Q X (kUv (l >>> 1#32)) m)
    (hFail : kFail () m) :
    wp Γ Q X (bveLitNe except_lit l (kFail, ()) kUv) m := by
  unfold bveLitNe
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hsh : l >>> (1 : Nat) = l >>> 1#32 := rfl
        rw [hsh]; exact hOk

private theorem bveCheckUvFl_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {flPtr cv : BitVec 64} {uv : BitVec 32} {fli : List (BitVec 32)} {R_fl : Mem 64 → Prop}
    {kFail : Cont []} {kVal : Expr Val Cont []}
    (hfl_lt61 : fli.length < 2 ^ 61) (hcv_fl : cv.toNat ≤ fli.length)
    (hm : (array (t := i32) flPtr fli ⋆ R_fl) m)
    (hOk : uv.toNat < cv.toNat → (huv_fl : uv.toNat < fli.length) → wp Γ Q X kVal m)
    (hFail : kFail () m) :
    wp Γ Q X (bveCheckUvFl flPtr cv uv (kFail, ()) kVal) m := by
  have hz := bv32_zext64_eq uv
  have _ := hfl_lt61; have _ := hcv_fl; have _ := hz
  unfold bveCheckUvFl
  sym =>
    fsteps_nogrp
    · ftactic =>
        have huv_cv : uv.toNat < cv.toNat :=
          Nat.mod_eq_of_lt (Nat.lt_trans uv.isLt (by decide : 2 ^ 32 < 2 ^ 64)) ▸
            (by assumption : uv.toNat % 2 ^ 64 < cv.toNat)
        exact hOk huv_cv (Nat.lt_of_lt_of_le huv_cv hcv_fl)

private theorem bveCheckUvVal_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {valPtr : BitVec 64} {uv : BitVec 32} {vals : List (BitVec 8)} {R_val : Mem 64 → Prop}
    {kFail : Cont []} {kAct : Expr Val Cont []}
    (hval_lt64 : vals.length < 2 ^ 64) (huv2_lt : 2 * uv.toNat < vals.length)
    (hm : (array (t := i8) valPtr vals ⋆ R_val) m)
    (hOk : vals[2 * uv.toNat]?.getD 0#8 = 0#8 → wp Γ Q X kAct m)
    (hFail : kFail () m) :
    wp Γ Q X (bveCheckUvVal valPtr uv (kFail, ()) kAct) m := by
  have hsh := bv64_shl1_eq uv
  have hsh_n : (BitVec.setWidth 64 uv <<< (1 : Nat)).toNat = 2 * uv.toNat := hsh
  have hbd : (BitVec.setWidth 64 uv <<< 1#64).toNat < vals.length := hsh.symm ▸ huv2_lt
  have _ := hval_lt64; have _ := hsh; have _ := hsh_n; have _ := hbd
  unfold bveCheckUvVal
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hv0 : vals[2 * uv.toNat]?.getD 0#8 = 0#8 := by
          rw [List.getElem?_eq_getElem huv2_lt, Option.getD_some]
          exact bv8_eq_zero_of_sext32 (by assumption)
        exact hOk hv0

private theorem bveFlagOr_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {flPtr : BitVec 64} {hdr uv : BitVec 32} {fl0 fli : List (BitVec 32)}
    {vals : List (BitVec 8)} {R_fl : Mem 64 → Prop} {kJ2 : Cont []}
    (hfl_lt61 : fli.length < 2 ^ 61)
    (huv_fl0 : uv.toNat < fl0.length) (huv_fli : uv.toNat < fli.length)
    (hfl_rel : BveFlagsRel vals fl0 fli)
    (hval0 : vals[2 * uv.toNat]?.getD 0#8 = 0#8)
    (hm : (array (t := i32) flPtr fli ⋆ R_fl) m)
    (hk : ∀ (fl' : List (BitVec 32)) (m' : Mem 64),
      BveFlagsRel vals fl0 fl' →
      (array (t := i32) flPtr fl' ⋆ R_fl) m' →
      kJ2 () m') :
    wp Γ Q X (bveFlagOr hdr flPtr uv (kJ2, ())) m := by
  have hz := bv32_zext64_eq uv
  have hz_bd : (BitVec.setWidth 64 uv).toNat < fli.length := hz.symm ▸ huv_fli
  have _ := hfl_lt61; have _ := hz_bd
  unfold bveFlagOr
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m' pk hpk _ hm'
        exact hk _ m' (bveFlagsRel_set hfl_rel huv_fl0 hval0) (hpk ▸ hm')
    · ftactic => exact hk fli m hfl_rel hm

private theorem bveLoadHlen_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {scrPtr : BitVec 64} {hidxv : BitVec 32} {scri : List (BitVec 32)} {R_scr : Mem 64 → Prop}
    {kPush : BitVec 64 → BitVec 64 → Expr Val Cont []}
    (hscr_lt61 : scri.length < 2 ^ 61) (hidx_lt : hidxv.toNat < scri.length)
    (hm : (array (t := i32) scrPtr scri ⋆ R_scr) m)
    (hk : wp Γ Q X (kPush (scrPtr + BitVec.setWidth 64 hidxv * 4#64)
      (BitVec.setWidth 64 (scri[hidxv.toNat]'hidx_lt))) m) :
    wp Γ Q X (bveLoadHlen scrPtr hidxv kPush) m := by
  have hz := bv32_zext64_eq hidxv
  have hz_bd : (BitVec.setWidth 64 hidxv).toNat < scri.length := hz.symm ▸ hidx_lt
  have _ := hscr_lt61; have _ := hz_bd
  unfold bveLoadHlen
  sym =>
    fsteps_nogrp
    · ftactic => exact hk

private theorem bveStoreHlen_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {scrPtr hlen' : BitVec 64} {hidxv : BitVec 32} {scri : List (BitVec 32)}
    {R_scr : Mem 64 → Prop} {kDone : Cont []}
    (hscr_lt61 : scri.length < 2 ^ 61) (hidx_lt : hidxv.toNat < scri.length)
    (hm : (array (t := i32) scrPtr scri ⋆ R_scr) m)
    (hk : ∀ m' : Mem 64,
      (array (t := i32) scrPtr (scri.set hidxv.toNat (hlen'.setWidth 32)) ⋆ R_scr) m' →
      kDone () m') :
    wp Γ Q X (bveStoreHlen (kDone, ()) (scrPtr + BitVec.setWidth 64 hidxv * 4#64) hlen') m := by
  have hz := bv32_zext64_eq hidxv
  have hz_bd : (BitVec.setWidth 64 hidxv).toNat < scri.length := hz.symm ▸ hidx_lt
  have _ := hscr_lt61; have _ := hz_bd
  unfold bveStoreHlen
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i pk hpk _ _
        rw [hpk] at *
        assumption

/-! ## Loop Step & Main WP Soundness Proof -/

private theorem bveInLoop_wp {Γ : Env} {Q : Post []} {X : XPost} {mi : Mem 64}
    {hp : BitVec 64} {cr except_lit hdr sz hidxv ii : BitVec 32}
    {h h2 : FullHdr} {vs : ArrVals} {ar1 fli scri ws1i : List (BitVec 32)}
    {ssi : List (BitVec 64)} {R : Mem 64 → Prop} {kLoop : Cont [i32]}
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (hb : GatesBveBounds h) (hrel02 : GatesBveHdrRel (h.set_ant_sz 0#64) h2)
    (hlen : ArrLensOk h bveElimClauseArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (har1_len : ar1.length = h.arena_cap.toNat)
    (hfl_len : vs.flags.length = h.max_vars.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hcr_sz_le : cr.toNat + 3 + sz.toNat ≤ h.arena_cap.toNat)
    (hhidx_scr : bveHeapIdx h < vs.scratch_buf.length)
    (hhidxv_eq : hidxv.toNat = bveHeapIdx h)
    (hii_lt : ii.toNat < sz.toNat)
    (hfl_rel : BveFlagsRel vs.values vs.flags fli)
    (hscr_fr : ScrFrame vs.scratch_buf scri (bveHeapIdx h) (bveHeapIdx h + 1))
    (hhidx_le : (scri[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hws1i : ws1i.length = 2 * h.max_vars.toNat)
    (hssi : ssi.length = h.max_vars.toNat)
    (hmi : bveClauseMem hp h h2 vs ar1 fli scri ws1i ssi R mi)
    (hNext : ∀ m_end : Mem 64, bveLoopInv hp h h2 vs ar1 R m_end → kLoop (ii + 1#32, ()) m_end) :
    wp Γ Q X (bveInLoop hp cr except_lit h.arena hdr h.flags h.values h.scratch_buf
      h.cur_vars hidxv (kLoop, ()) ii) mi := by
  have hmx : h.max_vars.toNat < 2 ^ 31 :=
    Nat.lt_trans hb.max_vars_lt (by unfold dimacsBound; decide)
  have hac : h.arena_cap.toNat < 2 ^ 31 :=
    Nat.lt_trans hb.arena_cap_lt (by unfold dimacsBound; decide)
  have hsc : h.scratch_cap.toNat < 2 ^ 31 :=
    Nat.lt_trans hb.scratch_cap_lt (by unfold dimacsBound; decide)
  have har1_lt61 : ar1.length < 2 ^ 61 :=
    Nat.lt_trans (har1_len ▸ hac) (by decide)
  have hfl_lt61 : fli.length < 2 ^ 61 :=
    Nat.lt_trans ((hfl_rel.1.trans hfl_len) ▸ hmx) (by decide)
  have hval_lt64 : vs.values.length < 2 ^ 64 :=
    Nat.lt_trans (hvals_len ▸ Nat.mul_lt_mul_of_pos_left hmx (by decide : 0 < 2)) (by decide)
  have hscr_lt61 : scri.length < 2 ^ 61 :=
    Nat.lt_trans ((hscr_fr.1.trans hscr_len) ▸ hsc) (by decide)
  have har_idx : cr.toNat + ii.toNat + 3 < ar1.length :=
    har1_len.symm ▸ (Nat.add_right_comm cr.toNat 3 ii.toNat ▸
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hii_lt _) hcr_sz_le)
  have hcv_fl : h.cur_vars.toNat ≤ fli.length :=
    (hfl_rel.1.trans hfl_len).symm ▸ hb.cur_vars_le
  have hidx_lt_scr : hidxv.toNat < scri.length :=
    hscr_fr.1.symm ▸ hhidxv_eq.symm ▸ hhidx_scr
  have hinv_skip : bveLoopInv hp h h2 vs ar1 R mi :=
    ⟨fli, scri, ws1i, ssi, hfl_rel, hscr_fr, hhidx_le, hws1i, hssi, hmi⟩
  refine bveLoadLit_wp
    (kLit := bveLitJoin hp except_lit hdr h.flags h.values h.scratch_buf h.cur_vars
      hidxv (kLoop, ()) ii)
    har1_lt61 har_idx (bve_perm3 hmi) ?_
  let l := ar1[cr.toNat + ii.toNat + 3]'har_idx
  unfold bveLitJoin
  refine wp_join0 (bveLoopInv hp h h2 vs ar1 R)
    (fun _ m_end hm_end => by rw [Blocks.get_here]; exact hNext m_end hm_end) ?_
  intro J0 hJ0
  refine bveLitNe_wp
    (kUv := bveUvJoin hp hdr h.flags h.values h.scratch_buf h.cur_vars hidxv (J0, ()))
    ?_ (hJ0 mi hinv_skip)
  let uv := l >>> 1#32
  unfold bveUvJoin
  refine wp_join0 (bveLoopInv hp h h2 vs ar1 R)
    (fun _ m' hm' => by rw [Blocks.get_here]; exact hJ0 m' hm') ?_
  intro J1 hJ1
  refine bveCheckUvFl_wp
    (kVal := bveCheckUvVal h.values uv (J1, ())
      (bveActJoin hp hdr h.flags h.scratch_buf hidxv uv (J1, ())))
    hfl_lt61 hcv_fl hmi ?_ (hJ1 mi hinv_skip)
  intro huv_cv huv_fli
  have huv_fl0 : uv.toNat < vs.flags.length := hfl_rel.1 ▸ huv_fli
  have huv2_val : 2 * uv.toNat < vs.values.length :=
    hvals_len.symm ▸ Nat.mul_lt_mul_of_pos_left
      (Nat.lt_of_lt_of_le huv_cv hb.cur_vars_le) (by decide : 0 < 2)
  refine bveCheckUvVal_wp
    (kAct := bveActJoin hp hdr h.flags h.scratch_buf hidxv uv (J1, ()))
    hval_lt64 huv2_val (bve_perm2 hmi) ?_ (hJ1 mi hinv_skip)
  intro hval0
  unfold bveActJoin
  refine wp_join0
    (fun m' => ∃ fl' : List (BitVec 32),
      BveFlagsRel vs.values vs.flags fl' ∧
      bveClauseMem hp h h2 vs ar1 fl' scri ws1i ssi R m')
    ?_ ?_
  · rintro _ m3 ⟨fl', hfl', hm3⟩
    rw [Blocks.get_here]
    refine bveLoadHlen_wp (kPush := bvePushCall hp uv (J1, ()))
      hscr_lt61 hidx_lt_scr (bve_perm4 hm3) ?_
    unfold bvePushCall
    c0_hcall hPush
    refine bve_elim_push_pre hb hrel02 hlen hws1i hssi hlay hm3
      fun hlen' ws1' ss' m4 hws1' hss' hhlen' hm4 => ?_
    have hsu := bve_elim_scr_upd hhidxv_eq hidx_lt_scr hscr_fr hhidx_le hhlen'
    exact bveStoreHlen_wp hscr_lt61 hidx_lt_scr hm4 fun mOut hmOut =>
      hJ1 mOut ⟨fl', scri.set hidxv.toNat (hlen'.setWidth 32), ws1', ss',
        hfl', hsu.1, hsu.2, hws1', hss', bve_perm4_un hmOut⟩
  · intro J2 hJ2
    exact bveFlagOr_wp hfl_lt61 huv_fl0 huv_fli hfl_rel hval0 hmi fun fl' m' hfl' hm' =>
      hJ2 m' ⟨fl', hfl', hm'⟩

/-- Canonical FrameCalc WP proof for `kissat_bve_elim_clause`. -/
public theorem kissat_bve_elim_clause_wp (Γ : Env)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec) :
    ∀ a m Q X, bveElimClauseSpec a m Q X →
      Func.wp Γ kissat_bve_elim_clause_body a m Q X := by
  rintro ⟨hp, cr, except_lit, ⟨⟩⟩ m0 Q X ⟨h, vs, R, hb, hlen, hcr, hlay, hhidx, hm0, hQ⟩
  have hac : h.arena_cap.toNat < 2 ^ 31 :=
    Nat.lt_trans hb.arena_cap_lt (by unfold dimacsBound; decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hws1_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have hss_len : vs.sim_sig.length = h.max_vars.toNat := hlen .sim_sig (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have har_lt61 : vs.arena.length < 2 ^ 61 := Nat.lt_trans (har_len ▸ hac) (by decide)
  have hcr2_lt : cr.toNat + 2 < vs.arena.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) hcr.1
  let sz := vs.arena[cr.toNat + 2]'hcr2_lt
  have hsz_eq : (vs.arena[cr.toNat + 2]?.getD 0#32).toNat = sz.toNat := by
    rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some]
  have hcr_sz_le : cr.toNat + 3 + sz.toNat ≤ h.arena_cap.toNat :=
    har_len ▸ hsz_eq ▸ hcr.1
  have hcr_bd : cr.toNat < vs.arena.length :=
    Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hcr2_lt
  have hsz_lt31 : sz.toNat < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hcr_sz_le) hac
  have hm_all := hm0
  rw [bveElimClauseArrs] at hm_all
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, Std.ExtHashMap.sep_emp] at hm_all
  have hm_in := bve_perm_in hm_all
  refine wp_congr_expr (bveEntryHdr_eq hp cr except_lit) ?_
  refine bveEntryHdr_wp (kAr := bveAfterHdr hp cr except_lit) hm_in ?_
  refine bveEntryAr_wp (kZero := bveNotGarb hp cr except_lit h.arena)
    har_lt61 hcr_bd (bve_perm4 hm_in)
    (hQ h vs m0 (gatesBveHdrRel_refl h) hlen rfl rfl rfl rfl rfl
      (bveFlagsRel_refl vs.values vs.flags) (gateClausesMarkedGarb_refl _ vs.arena)
      ⟨rfl, fun _ _ _ => rfl⟩ hhidx hm0) ?_
  let hdr := vs.arena[cr.toNat]'hcr_bd
  let h0 := h.set_ant_sz 0#64
  refine bveZeroAnt_wp (kDec := bveDecAndRest hp cr except_lit h.arena hdr) hm_in fun m0z hmz => ?_
  unfold bveDecAndRest
  c0_hcall hDec
  refine ⟨h0, _, hmz, fun m1 hm1 => ?_⟩
  let h1 := decClauseCountHdr h0 hdr
  let ar1 := vs.arena.set cr.toNat (hdr ||| 0x00080000#32)
  have har1_len : ar1.length = h.arena_cap.toNat := List.length_set.trans har_len
  have hgarb : GateClausesMarkedGarb (fun i => i = cr.toNat) vs.arena ar1 := by
    refine ⟨List.length_set, fun i _ => ?_⟩
    by_cases hicr : i = cr.toNat
    · subst hicr; right; refine ⟨rfl, ?_⟩
      rw [List.getElem?_set_self hcr_bd, List.getElem?_eq_getElem hcr_bd, Option.getD_some]
    · left; exact List.getElem?_set_ne (Ne.symm hicr)
  have hhidx_scr : bveHeapIdx h < vs.scratch_buf.length := by
    rw [hscr_len]; unfold bveHeapIdx
    have hmin := hb.scr_min
    by_cases h16 : 16384 ≤ h.scratch_cap.toNat
    · rw [ite_eq_left h16]; exact Nat.lt_of_lt_of_le (by decide) h16
    · rw [ite_eq_right h16]; exact Nat.lt_of_lt_of_le (by decide) hmin
  refine bveMarkGarb_wp (kHdr2 := bvePostGarb hp cr except_lit h.arena hdr h.ant_sz)
    har_lt61 hcr_bd hcr2_lt (bve_perm4 hm1) fun m1g hm1g => ?_
  have hrel01 := decClauseCountHdr_rel h0 hdr
  have hcfg01 : h.CfgEq h1 := (gatesBveHdrRel_cfgEq hrel01).trans rfl
  have hcv01 : h1.cur_vars = h.cur_vars := by
    rcases hrel01 with ⟨_, _, _, e⟩; dsimp only [h1]; rw [e]; rfl
  refine bveSetupHdr_wp
    (kWhile := bveWhile hp cr except_lit h.arena hdr h.ant_sz sz)
    hcfg01 hcv01 (bve_perm4_un hm1g) fun hidxv m2 hhidxv_eq hm2 => ?_
  let h2 := h1.set_arena_garbage (h1.arena_garbage + 3#64 + sz.setWidth 64)
  have hrel02 : GatesBveHdrRel h0 h2 := set_arena_garbage_of_hdrRel hrel01 _
  have hm2_cl : bveClauseMem hp h h2 vs ar1 vs.flags vs.scratch_buf vs.work_stk1 vs.sim_sig R m2 :=
    bve_perm_hdr_back hm2
  unfold bveWhile
  refine wp_while_state (ts := [i32]) (α := BitVec 32)
    (fun ii => (ii, ())) (fun ii => sz.toNat - ii.toNat)
    (fun ii mi => ii.toNat ≤ sz.toNat ∧ bveLoopInv hp h h2 vs ar1 R mi) ?_ ?_
  · intro J hJ
    exact hJ 0#32 m2 ⟨Nat.zero_le _, vs.flags, vs.scratch_buf, vs.work_stk1, vs.sim_sig,
      bveFlagsRel_refl vs.values vs.flags, ⟨rfl, fun _ _ _ => rfl⟩, hhidx,
      hws1_len, hss_len, hm2_cl⟩
  · intro J ii mi ⟨hii_le, fli, scri, ws1i, ssi, hfl_rel, hscr_fr, hhidx_le, hws1i, hssi, hmi⟩ hRec
    fsplit_wp (bveLoopHead_wp
      (kIn := bveInLoop hp cr except_lit h.arena hdr h.flags h.values h.scratch_buf
        h.cur_vars hidxv (J, ()) ii)
      (kOut := bveExit hp h.ant_sz) ?_ ?_)
    · intro hii_lt
      have hii1 : (ii + 1#32).toNat = ii.toNat + 1 :=
        bv32_add1_toNat
          (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hii_lt) (Nat.lt_trans hsz_lt31 (by decide)))
      exact bveInLoop_wp hPush hb hrel02 hlen hlay har1_len hfl_len hvals_len hscr_len
        hcr_sz_le hhidx_scr hhidxv_eq hii_lt hfl_rel hscr_fr hhidx_le hws1i hssi hmi
        fun m_end hm_end =>
          hRec (ii + 1#32) m_end
            (by rw [hii1]; exact Nat.sub_lt_sub_left hii_lt (Nat.lt_succ_self _))
            ⟨by rw [hii1]; exact Nat.succ_le_of_lt hii_lt, hm_end⟩
    · exact bveExit_wp (bve_perm_hdr_front hmi) fun mOut hmOut =>
        bve_elim_exit_finish hrel02 hlen har1_len hfl_len hscr_len hfl_rel hgarb hscr_fr
          hhidx_le hws1i hssi hQ (bve_perm_hdr_back hmOut)

end LeanQbe.T.Examples.Kissat.Proofs.Gates
