/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Parse.BodySteps
public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_parse_dimacs_body_impl
public import LeanQbe.T.Examples.Kissat.Src.Parse
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_parse_dimacs_body_impl`
(`Proofs.Parse.kissat_parse_dimacs_body_impl`)

Verifies `Src.Parse.kissat_parse_dimacs_body_impl_body` against `Spec.Parse.parseDimacsBodyImplSpec`
(`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Parse

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Parse
open LeanQbe.T.Examples.Kissat.Src.Parse
open Kraken.Bedrock2.Test

private theorem parseM6Mem_recover {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {F : ParseExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes cnf_ptr cnfBytes ⋆ Eq (h.d.At hp) ⋆
      (bytes (hp + 32#64) (List.drop 32 h.toBytes) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h parseArrs vs ⋆ F hp h ⋆ R)) m) :
    (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h ext vs ⋆ F hp h ⋆ R) m := by
  have hsplit := fullHdr_set_d_sep h h.d hp
  change Eq (h.d.At hp) ⋆ bytes (hp + 32#64) (List.drop 32 h.toBytes) = Eq (h.At hp) at hsplit
  dsimp only [ParseM6Mem]
  rw [← hsplit]
  exact sep_cast hm (by ac_rfl)

private theorem tumbleFinish_elen_le {h : FullHdr} {elen' : BitVec 64}
    (hb : ParseHdrBounds h)
    (hlt : h.d.mv.toNat < h.extend_cap.toNat → elen' = h.d.mv + 1#64)
    (hge : ¬ h.d.mv.toNat < h.extend_cap.toNat → elen' = h.extend_len) :
    elen'.toNat ≤ h.extend_cap.toNat := by
  by_cases htm : h.d.mv.toNat < h.extend_cap.toNat
  · have := hlt htm; subst this
    have := hb.extend_cap_lt; unfold dimacsBound at this; bv_omega
  · rw [hge htm]; exact hb.extend_len_le

private theorem parseM6Mem_congr_hdr {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {h h' : FullHdr} (hc : h.CfgEq h') (hmcl : h'.min_clr_len = h.min_clr_len)
    {ext : List (BitVec 64)} {vs : ArrVals}
    {F : ParseExtraFrame} (hF : ParseExtraFrameOk F) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes cnf_ptr cnfBytes ⋆ Eq (h'.toBytes.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h parseArrs vs ⋆ F hp h ⋆ R) m) :
    (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext vs ⋆ F hp h' ⋆ R) m := by
  dsimp only [ParseM6Mem, FullHdr.At]
  rw [← ArrSet.congr_hdr hc, ← hF hp h h' hc hmcl]
  exact sep_cast hm (by ac_rfl)

private theorem pb_parse_r1_step_hascl {strict : Bool} {hp cnf_ptr : BitVec 64}
    {cnfBytes : List UInt8} {origI0 : Nat} {h_init : FullHdr} {vs_init : ArrVals}
    {has_cl : Bool} {i : BitVec 64} {h h' : FullHdr} {ext : List (BitVec 64)}
    {vs vs_post : ArrVals} {accCnf : CNF Nat} {F_cur F_cur' : List (List Nat)} {j : Nat}
    {origVals : List (BitVec 8)}
    (hb_init : ParseHdrBounds h_init)
    (st : ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init false false has_cl i
      h ext vs accCnf F_cur j origVals)
    (hi_lt : i.toNat < h.d.nc.toNat)
    {cl : CNF.Clause Nat} {rest : List UInt8} {j' : Nat}
    (hpc : parseClause h.d.mv.toNat (List.drop j cnfBytes) = some (cl, rest))
    (hj'_le : j' ≤ cnfBytes.length) (hdrop' : List.drop j' cnfBytes = rest)
    (hcl_pos : ∀ lit : Literal Nat, lit ∈ cl.literals → 1 ≤ lit.fst)
    (hpres : ParseClauseMinPres true h h') (hb' : ParseHdrBounds h')
    (hl' : ArrLensOk h' parseArrs vs_post)
    (hcv' : h'.cur_vars.toNat =
      if h.d.mv.toNat < h.extend_cap.toNat then h'.extend_len.toNat else h.d.mv.toNat)
    (hdcur' : h'.d.cur = cnf_ptr + BitVec.ofNat 64 j')
    (hti' : TumbleInv (parseBodyTum h) h.d.mv.toNat h'.extend_len.toNat vs_post.frame_dec)
    (htc' : TumbleCovers (parseBodyTum h) vs_post.frame_dec (shiftDownCnf (accCnf.add cl)))
    (hvb' : CnfVarsLt h.d.mv.toNat (shiftDownCnf (accCnf.add cl)))
    (hsp' : ParseSparseInvW (CNF.relabel (tumblePi (parseBodyTum h) vs_post.frame_dec)
      (shiftDownCnf (accCnf.add cl))) F_cur' h' vs_post)
    (hent' : (CNF.relabel (tumblePi (parseBodyTum h) vs_post.frame_dec)
      (shiftDownCnf (accCnf.add cl))).Entails (cnfOfClauses F_cur'))
    (hno_ut : UnitUnsatTrace h_init.d.mv.toNat (parseOrigVals h_init vs_init)
      (List.drop origI0 cnfBytes) h_init.d.nc.toNat → False) :
    ParseBodyLoopInv strict hp cnf_ptr cnfBytes origI0 h_init vs_init false false true (i + 1#64)
      h' ext vs_post := by
  have hnc_eq : h.d.nc = h_init.d.nc := cfgEq_nc st.cfg
  have hmv_eq : h.d.mv = h_init.d.mv := cfgEq_mv st.cfg
  have hec_eq : h.extend_cap = h_init.extend_cap := cfgEq_extend_cap st.cfg
  have htum_eq : parseBodyTum h = parseBodyTum h_init := parseBodyTum_congr_hdr st.cfg
  have hi_lt0 : i.toNat < h_init.d.nc.toNat := by rw [← hnc_eq]; exact hi_lt
  obtain ⟨_, hi_le', hdiff⟩ := pb_i_add1 hb_init hi_lt0
  have hpc0 : parseClause h_init.d.mv.toNat (List.drop j cnfBytes) = some (cl, rest) := by
    rw [← hmv_eq]; exact hpc
  have hpref : parseClauses h_init.d.mv.toNat h_init.d.nc.toNat CNF.empty
      (List.drop origI0 cnfBytes) =
      parseClauses h_init.d.mv.toNat (h_init.d.nc.toNat - (i + 1#64).toNat)
        (accCnf.add cl) (List.drop j' cnfBytes) := by
    have h1 := st.parse_prefix rfl
    rw [hdiff, parseClauses_step hpc0, ← hdrop'] at h1
    exact h1
  have hpos' : CnfVarsPos (accCnf.add cl) := cnfVarsPos_add (st.vars_pos rfl rfl) hcl_pos
  refine ⟨accCnf.add cl, F_cur', j', origVals,
    { m6 := st.m6
      cfg := st.cfg.trans hpres.cfg
      bounds := parseHdrBounds_to_soft true hb'
      lens := hl'
      fuel := hpres.fuel.trans st.fuel
      probing := hpres.probing.trans st.probing
      cur_level := (hpres.cur_level rfl).trans st.cur_level
      dense_mode := fun _ _ => hsp'.dense_zero
      i_le := hi_le'
      cur_vars_eq := by rw [← hmv_eq, ← hec_eq]; exact hcv'
      oom_false := fun _ => (hpres.oom rfl).trans (st.oom_false rfl)
      unsat_no_oom := fun hu => absurd hu Bool.false_ne_true
      j_le := hj'_le
      d_cur := hdcur'
      parse_prefix := fun _ => hpref
      vars_pos := fun _ _ => hpos'
      tumble_inv := fun _ _ => by rw [← hmv_eq, ← htum_eq]; exact hti'
      tumble_covers := fun _ _ => by rw [← htum_eq]; exact htc'
      vars_lt := fun _ _ => by rw [← hmv_eq]; exact hvb'
      sparse := fun _ _ => by rw [← htum_eq]; exact hsp'
      entails := fun _ _ => by rw [← htum_eq]; exact hent'
      unsat_sound := fun hu => absurd hu Bool.false_ne_true
      unit_inv := fun hut => absurd hut hno_ut }⟩

private theorem body_prop_wp {F : ParseExtraFrame} (hF : ParseExtraFrameOk F) {strict : Bool}
    {Γ : Env} (hprop : Γ.Has "kissat_search_propagate" (searchPropagateParseSpecWith F))
    {Q : Post [i64]} {X : XPost} {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {origI0 : Nat} {h_init h h' : FullHdr} {vs_init vs vs_post : ArrVals}
    {ext : List (BitVec 64)} {has_cl : Bool} {i : BitVec 64} {accCnf : CNF Nat}
    {F_cur F_cur' : List (List Nat)} {j : Nat} {origVals : List (BitVec 8)}
    {R : Mem 64 → Prop} {m_hc : Mem 64} {J4 : Cont [.bool, .bool]}
    (hJ4 : ∀ xs m_pr,
      (match xs with
      | (u', o', ()) =>
        ∃ h_s ext_s vs_s,
          ParseBodyLoopInv strict hp cnf_ptr cnfBytes origI0 h_init vs_init
            u' o' true (i + 1#64) h_s ext_s vs_s ∧
          (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h_s ext_s vs_s ⋆ F hp h_s ⋆ R) m_pr) →
      J4 xs m_pr)
    (hb_init : ParseHdrBounds h_init)
    (st : ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init false false has_cl i
      h ext vs accCnf F_cur j origVals)
    (hc_lt : i.toNat < h.d.nc.toNat) {cl : CNF.Clause Nat} {rest : List UInt8} {j' : Nat}
    (hpc : parseClause h.d.mv.toNat (List.drop j cnfBytes) = some (cl, rest))
    (hj'_le : j' ≤ cnfBytes.length) (hdrop' : List.drop j' cnfBytes = rest)
    (hcl_pos : ∀ lit : Literal Nat, lit ∈ cl.literals → 1 ≤ lit.fst)
    (hpres : ParseClauseMinPres true h h')
    (hcv' : h'.cur_vars.toNat =
      if h.d.mv.toNat < h.extend_cap.toNat then h'.extend_len.toNat else h.d.mv.toNat)
    (hdcur' : h'.d.cur = cnf_ptr + BitVec.ofNat 64 j')
    (hti' : TumbleInv (parseBodyTum h) h.d.mv.toNat h'.extend_len.toNat vs_post.frame_dec)
    (htc' : TumbleCovers (parseBodyTum h) vs_post.frame_dec (shiftDownCnf (accCnf.add cl)))
    (hvb' : CnfVarsLt h.d.mv.toNat (shiftDownCnf (accCnf.add cl)))
    (hsp' : ParseSparseInvW (CNF.relabel (tumblePi (parseBodyTum h) vs_post.frame_dec)
      (shiftDownCnf (accCnf.add cl))) F_cur' h' vs_post)
    (hent' : (CNF.relabel (tumblePi (parseBodyTum h) vs_post.frame_dec)
      (shiftDownCnf (accCnf.add cl))).Entails (cnfOfClauses F_cur'))
    (hno_ut : UnitUnsatTrace h_init.d.mv.toNat (parseOrigVals h_init vs_init)
      (List.drop origI0 cnfBytes) h_init.d.nc.toNat → False)
    (hm6 : M6Geom hp ext) (hb' : ParseHdrBounds h')
    (hl_m : ArrLensOk h' parseArrs vs_post)
    (hm_hc : (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext vs_post ⋆ F hp h' ⋆ R) m_hc) :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := [i64]) "kissat_search_propagate" (Arg.var hp, ()) fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var hp, Arg.imm 168, ()) } fun p_1 =>
        Expr.store (t := i64) (Arg.var h'.fuel) (Arg.var p_1.fst)
          (Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var hp, Arg.imm 600, ()) } fun p_2 =>
          Expr.store (t := i64) (Arg.var h'.search_ticks) (Arg.var p_2.fst)
            (Expr.group
              (fun _Js => Blocks.cons (fun (p : Tup Val [.bool, .bool]) =>
                Expr.jump J4 (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil)
              fun Js =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                  args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_3 =>
              Expr.jnz (Arg.var p_3.fst)
                (Expr.jump Js.fst (Arg.imm true, Arg.var false, ()))
                (Expr.group
                  (fun _Js_1 => Blocks.cons (fun (p : Tup Val [.bool]) =>
                    Expr.jump Js.fst (Arg.var false, Arg.var p.fst, ())) Blocks.nil)
                  fun Js =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var p.fst, Arg.imm 2, ()) } fun p =>
                  Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, ()))
                    (Expr.jump Js.fst (Arg.var false, ())))))) m_hc := by
  have hm_in : (ParseM6Mem hp h' ext vs_post ⋆ F hp h' ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m_hc :=
    sep_cast hm_hc (by ac_rfl)
  refine wp_call_of_spec _ _ (hprop _ m_hc _ _ ?_)
  dsimp only [LeanQbe.T.vals, LeanQbe.T.Arg.val, searchPropagateParseSpecWith]
  refine ⟨_, F_cur', h', ext, vs_post, bytes cnf_ptr cnfBytes ⋆ R, hm6, hb', hl_m, hsp'.witness,
    (hpres.cur_level rfl).trans st.cur_level, hsp'.dense_zero,
    hpres.probing.trans st.probing, hm_in, ?_⟩
  intro r_pr ext' unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom_bv' te' prop' st'
    vals' phases' flags' lvl' rsns' trl' tp' wvec' arena' wstk' wsort' delayed' m_pr
    hm6'_pr hb_pr hl_pr hcw_pr hperm hr_pr hpr0 hpr1 hpr2 hm_pr
  clear hm_hc hm_in
  dsimp only [ParseM6Mem, FullHdr.At] at hm_pr
  let h_pr := propSearchHdr h' unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom_bv' te'
    prop' st'
  let h_f := (h_pr.set_fuel h'.fuel).set_search_ticks h'.search_ticks
  let vs_pr := propSearchVs vs_post vals' phases' flags' lvl' rsns' trl' tp' wvec' arena' wstk'
    wsort' delayed'
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [.bool, .bool])
        (fun (u', o', ()) m_r =>
          ∃ h_s ext_s vs_s,
            ParseBodyLoopInv strict hp cnf_ptr cnfBytes origI0 h_init vs_init
              u' o' true (i + 1#64) h_s ext_s vs_s ∧
            (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h_s ext_s vs_s ⋆ F hp h_s ⋆ R) m_r) ?_ ?_
      · rintro _ ⟨u', o', ⟨⟩⟩ m_r h_ex
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic => exact h_ex
      · intro J5 hJ5
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hr1p : r_pr = 1#64 := ‹_›
              refine ⟨h_f, ext', vs_pr,
                pb_prop_step_common hb_init st hc_lt hpc hj'_le hdrop' hcl_pos hpres hcv' hdcur'
                  hm6'_pr hb_pr hl_pr hcw_pr hperm hsp' hent' hti' htc' hvb' hno_ut
                  true false (fun _ => (hpr1 hr1p).1) (fun _ => rfl) (fun _ => (hpr1 hr1p).2),
                ?_⟩
              refine parseM6Mem_congr_hdr (h := h_pr) (h' := h_f) rfl rfl hF ?_
              dsimp only [h_f, h_pr, vs_pr, FullHdr.At]
              framecalc
          · ftactic =>
              have hr1ne : r_pr ≠ 1#64 := ‹_›
              refine wp_join_group (ts := [.bool])
                (fun (o', ()) m_r =>
                  ∃ h_s ext_s vs_s,
                    ParseBodyLoopInv strict hp cnf_ptr cnfBytes origI0 h_init vs_init
                      false o' true (i + 1#64) h_s ext_s vs_s ∧
                    (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h_s ext_s vs_s ⋆
                      F hp h_s ⋆ R) m_r) ?_ ?_
              · rintro _ ⟨o', ⟨⟩⟩ m_r h_ex
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic => exact h_ex
              · intro J6 hJ6
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine ⟨h_f, ext', vs_pr,
                        pb_prop_step_common hb_init st hc_lt hpc hj'_le hdrop' hcl_pos hpres hcv'
                          hdcur' hm6'_pr hb_pr hl_pr hcw_pr hperm hsp' hent' hti' htc'
                          hvb' hno_ut false true (fun hne => absurd hne Bool.false_ne_true.symm)
                          (fun hu => absurd hu Bool.false_ne_true)
                          (fun hu => absurd hu Bool.false_ne_true),
                        ?_⟩
                      refine parseM6Mem_congr_hdr (h := h_pr) (h' := h_f) rfl rfl hF ?_
                      dsimp only [h_f, h_pr, vs_pr, FullHdr.At]
                      framecalc
                  · ftactic =>
                      have hr2ne : r_pr ≠ 2#64 := ‹_›
                      have hr0p : r_pr = 0#64 := by
                        rcases hr_pr with rfl | rfl | rfl
                        · rfl
                        · exact absurd rfl hr1ne
                        · exact absurd rfl hr2ne
                      refine ⟨h_f, ext', vs_pr,
                        pb_prop_step_common hb_init st hc_lt hpc hj'_le hdrop' hcl_pos hpres hcv'
                          hdcur' hm6'_pr hb_pr hl_pr hcw_pr hperm hsp' hent' hti' htc'
                          hvb' hno_ut false false
                          (fun _ => (hpr0 hr0p).2 ((hpres.oom rfl).trans (st.oom_false rfl)))
                          (fun hu => absurd hu Bool.false_ne_true)
                          (fun hu => absurd hu Bool.false_ne_true),
                        ?_⟩
                      refine parseM6Mem_congr_hdr (h := h_pr) (h' := h_f) rfl rfl hF ?_
                      dsimp only [h_f, h_pr, vs_pr, FullHdr.At]
                      framecalc

private theorem body_r1_wp {F : ParseExtraFrame} (hF : ParseExtraFrameOk F) {strict : Bool}
    {Γ : Env} (hprop : Γ.Has "kissat_search_propagate" (searchPropagateParseSpecWith F))
    {Q : Post [i64]} {X : XPost} {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {origI0 : Nat} {h_init h h' : FullHdr} {vs_init vs vs_post : ArrVals}
    {ext : List (BitVec 64)} {has_cl : Bool} {i : BitVec 64} {accCnf : CNF Nat}
    {F_cur F_cur' : List (List Nat)} {j : Nat} {origVals : List (BitVec 8)}
    {R : Mem 64 → Prop} {m_pc : Mem 64} {J3 : Cont [.bool, .bool, .bool]}
    (hJ3 : ∀ xs m_st,
      (match xs with
      | (u', o', hc', ()) =>
        ∃ h_s ext_s vs_s,
          ParseBodyLoopInv strict hp cnf_ptr cnfBytes origI0 h_init vs_init
            u' o' hc' (i + 1#64) h_s ext_s vs_s ∧
          (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h_s ext_s vs_s ⋆ F hp h_s ⋆ R) m_st) →
      J3 xs m_st)
    (hb_init : ParseHdrBounds h_init)
    (st : ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init false false has_cl i
      h ext vs accCnf F_cur j origVals)
    (hc_lt : i.toNat < h.d.nc.toNat) {cl : CNF.Clause Nat} {rest : List UInt8} {j' : Nat}
    (hpc : parseClause h.d.mv.toNat (List.drop j cnfBytes) = some (cl, rest))
    (hj'_le : j' ≤ cnfBytes.length) (hdrop' : List.drop j' cnfBytes = rest)
    (hcl_pos : ∀ lit : Literal Nat, lit ∈ cl.literals → 1 ≤ lit.fst)
    (hpres : ParseClauseMinPres true h h') (hb' : ParseHdrBounds h')
    (hl' : ArrLensOk h' parseArrs vs_post)
    (hcv' : h'.cur_vars.toNat =
      if h.d.mv.toNat < h.extend_cap.toNat then h'.extend_len.toNat else h.d.mv.toNat)
    (hdcur' : h'.d.cur = cnf_ptr + BitVec.ofNat 64 j')
    (hti' : TumbleInv (parseBodyTum h) h.d.mv.toNat h'.extend_len.toNat vs_post.frame_dec)
    (htc' : TumbleCovers (parseBodyTum h) vs_post.frame_dec (shiftDownCnf (accCnf.add cl)))
    (hvb' : CnfVarsLt h.d.mv.toNat (shiftDownCnf (accCnf.add cl)))
    (hsp' : ParseSparseInvW (CNF.relabel (tumblePi (parseBodyTum h) vs_post.frame_dec)
      (shiftDownCnf (accCnf.add cl))) F_cur' h' vs_post)
    (hent' : (CNF.relabel (tumblePi (parseBodyTum h) vs_post.frame_dec)
      (shiftDownCnf (accCnf.add cl))).Entails (cnfOfClauses F_cur'))
    (hunit0 : ∀ (vext : List (BitVec 8)) (l : Nat),
      2 * h.d.mv.toNat ≤ vext.length → l < 2 * h.d.mv.toNat →
      TumbleValsRel (parseBodyTum h) h.d.mv.toNat vs.frame_dec vext vs.values →
      TumbleUnusedZero (parseBodyTum h) h.d.mv.toNat h.extend_len.toNat vs.values →
      cl = CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l] → vext[l]?.getD 0#8 = 0#8 →
      1#64 = 1#64 ∧
      TumbleValsRel (parseBodyTum h) h.d.mv.toNat vs_post.frame_dec
        ((vext.set l 1#8).set (l ^^^ 1) 255#8) vs_post.values ∧
      TumbleUnusedZero (parseBodyTum h) h.d.mv.toNat h'.extend_len.toNat vs_post.values ∧
      h'.trail_end.toNat = h.trail_end.toNat + 1)
    (hunitff : ∀ (vext : List (BitVec 8)) (l : Nat),
      2 * h.d.mv.toNat ≤ vext.length → l < 2 * h.d.mv.toNat →
      TumbleValsRel (parseBodyTum h) h.d.mv.toNat vs.frame_dec vext vs.values →
      cl = CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l] → vext[l]?.getD 0#8 = 255#8 →
      False)
    (hm_m6 : (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext vs_post ⋆ F hp h' ⋆ R) m_pc) :
    wp Γ Q X
      (Expr.group
        (fun _Js_1 => Blocks.cons (fun (p : Tup Val [.bool]) =>
          Expr.group (fun _Js_2 => Blocks.cons (fun (p_1 : Tup Val [.bool, .bool]) =>
            Expr.jump J3
              (Arg.var p_1.fst, Arg.var p_1.snd.fst, Arg.var p.fst, ())) Blocks.nil)
          fun Js =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 152, ()) } fun p =>
             Expr.load i64 (Arg.var p.fst) fun ld =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var hp, Arg.imm 144, ()) } fun p =>
             Expr.load i64 (Arg.var p.fst) fun ld_1 =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                 args := (Arg.var ld, Arg.var ld_1, ()) } fun p =>
             Expr.jnz (Arg.var p.fst)
               (Expr.let_
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var hp, Arg.imm 168, ()) } fun p =>
                Expr.load i64 (Arg.var p.fst) fun ld =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var hp, Arg.imm 600, ()) } fun p =>
                Expr.load i64 (Arg.var p.fst) fun ld_2 =>
                Expr.call (as := [i64]) (bs := [i64]) "kissat_search_propagate"
                  (Arg.var hp, ()) fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var hp, Arg.imm 168, ()) } fun p_1 =>
                  Expr.store (Arg.var ld) (Arg.var p_1.fst)
                    (Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var hp, Arg.imm 600, ()) } fun p_2 =>
                    Expr.store (Arg.var ld_2) (Arg.var p_2.fst)
                      (Expr.group (fun _Js => Blocks.cons (fun (p : Tup Val [.bool, .bool]) =>
                        Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil)
                      fun Js =>
                      Expr.let_
                        { sig := [i64, i64],
                          code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_3 =>
                      Expr.jnz (Arg.var p_3.fst)
                        (Expr.jump Js.fst (Arg.imm true, Arg.var false, ()))
                        (Expr.group (fun _Js => Blocks.cons (fun (p : Tup Val [.bool]) =>
                          Expr.jump Js.fst (Arg.var false, Arg.var p.fst, ())) Blocks.nil)
                        fun Js =>
                        Expr.let_
                          { sig := [i64, i64],
                            code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                            args := (Arg.var p.fst, Arg.imm 2, ()) } fun p =>
                        Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, ()))
                          (Expr.jump Js.fst (Arg.var false, ()))))))
               (Expr.jump Js.fst (Arg.var false, Arg.var false, ())))
            (Expr.jump Js.fst (Arg.var false, Arg.var false, ()))) Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var hp, Arg.imm 144, ()) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
            args := (Arg.var ld, Arg.var h.trail_end, ()) } fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, ()))
          (Expr.jump Js.fst (Arg.var has_cl, ()))) m_pc := by
  refine wp_join_group (ts := [.bool])
    (fun (hc', ()) m_hc =>
      hc' = (has_cl || decide (h'.trail_end = h.trail_end)) ∧
      (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext vs_post ⋆ F hp h' ⋆ R) m_hc)
    ?_ ?_
  · rintro _ ⟨hc', ⟨⟩⟩ m_hc ⟨hc_eq, hm_hc⟩
    rw [Blocks.get_here]
    refine wp_join_group (ts := [.bool, .bool])
      (fun (u', o', ()) m_pr =>
        ∃ h_s ext_s vs_s,
          ParseBodyLoopInv strict hp cnf_ptr cnfBytes origI0 h_init vs_init
            u' o' hc' (i + 1#64) h_s ext_s vs_s ∧
          (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h_s ext_s vs_s ⋆ F hp h_s ⋆ R) m_pr) ?_ ?_
    · rintro _ ⟨u', o', ⟨⟩⟩ m_pr h_ex
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        ftactic => exact h_ex
    · intro J4 hJ4
      cases hc'
      · have hcl_f : has_cl = false := by
          cases has_cl
          · rfl
          · simp at hc_eq
        subst hcl_f
        sym =>
          fsteps_nogrp
          ftactic =>
            exact ⟨h', ext, _,
              pb_parse_r1_step_noprop hb_init st hc_lt hpc hj'_le hdrop' hcl_pos hpres hb' hl'
                hcv' hdcur' hti' htc' hvb' hsp' hent'
                (fun vext l hv hl0 hvr huz hcl hv0 =>
                  ⟨(hunit0 vext l hv hl0 hvr huz hcl hv0).2.1,
                   (hunit0 vext l hv hl0 hvr huz hcl hv0).2.2.1⟩)
                hunitff,
              hm_hc⟩
      · have hcond : has_cl = true ∨ h'.trail_end = h.trail_end := by
          cases has_cl
          · right; simpa using hc_eq.symm
          · exact Or.inl rfl
        have hno_ut := pb_parse_r1_no_unit_trace hb_init st hc_lt hpc hcond
          (fun vext l hv hl0 hvr huz hcl hv0 => (hunit0 vext l hv hl0 hvr huz hcl hv0).2.2.2)
          hunitff
        dsimp only [ParseM6Mem, FullHdr.At] at hm_hc
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact body_prop_wp hF hprop hJ4 hb_init st hc_lt hpc hj'_le hdrop' hcl_pos hpres
                hcv' hdcur' hti' htc' hvb' hsp' hent' hno_ut st.m6 hb' hl' hm_hc
          · ftactic =>
              exact ⟨h', ext, _,
                pb_parse_r1_step_hascl hb_init st hc_lt hpc hj'_le hdrop' hcl_pos hpres hb' hl'
                  hcv' hdcur' hti' htc' hvb' hsp' hent' hno_ut,
                hm_hc⟩
  · intro J4 hJ4
    dsimp only [ParseM6Mem, FullHdr.At] at hm_m6
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hte_eq : h'.trail_end = h.trail_end := ‹_›
          refine ⟨?_, hm_m6⟩
          cases has_cl <;> simp [hte_eq]
      · ftactic =>
          have hte_ne : h'.trail_end ≠ h.trail_end := ‹_›
          refine ⟨?_, hm_m6⟩
          cases has_cl <;> simp [hte_ne]

private theorem body_skip_wp {F : ParseExtraFrame} (hF : ParseExtraFrameOk F) {strict : Bool}
    {Γ : Env} (hskip : Γ.Has "kissat_skip_clause" Spec.Dimacs.kissatSkipClauseSpec)
    {Q : Post [i64]} {X : XPost} {hp cend cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {origI0 : Nat} {h_init h : FullHdr} {vs_init vs : ArrVals} {ext : List (BitVec 64)}
    {has_cl : Bool} {i : BitVec 64} {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {j : Nat} {origVals : List (BitVec 8)} {R : Mem 64 → Prop} {m_w : Mem 64}
    {J1 : Cont [.bool, .bool, .bool]}
    (hJ1 : ∀ xs m_st,
      (match xs with
      | (u', o', hc', ()) =>
        ∃ h_s ext_s vs_s,
          ParseBodyLoopInv strict hp cnf_ptr cnfBytes origI0 h_init vs_init
            u' o' hc' (i + 1#64) h_s ext_s vs_s ∧
          (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h_s ext_s vs_s ⋆ F hp h_s ⋆ R) m_st) →
      J1 xs m_st)
    (hb_init : ParseHdrBounds h_init) (hcend : cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length)
    (hfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hQ : ∀ r h' ext' vs' m',
      ParseBodyRes strict hp cnfBytes origI0 h_init vs_init r h' ext' vs' →
      (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (st : ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init true false has_cl i
      h ext vs accCnf F_cur j origVals)
    (hc_lt : i.toNat < h.d.nc.toNat)
    (hm_d : (bytes cnf_ptr cnfBytes ⋆ Eq (h.d.toBytes.At hp) ⋆
      (bytes (hp + 32#64) (List.drop 32 h.toBytes) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h parseArrs vs ⋆ F hp h ⋆ R)) m_w) :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [.bool]) "kissat_skip_clause"
        (Arg.var cend, Arg.var hp, ()) fun p_3 =>
        Expr.jnz (Arg.var p_3.fst)
          (Expr.jump J1 (Arg.var true, Arg.var false, Arg.var has_cl, ()))
          (Expr.ret (Arg.imm 0, ()))) m_w := by
  refine wp_call_of_spec _ _ (hskip _ m_w _ _ ?_)
  dsimp only [LeanQbe.T.vals, LeanQbe.T.Arg.val, Spec.Dimacs.kissatSkipClauseSpec]
  refine ⟨h.d, cnf_ptr, cnfBytes, j,
    (bytes (hp + 32#64) (List.drop 32 h.toBytes) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h parseArrs vs ⋆ F hp h ⋆ R),
    st.d_cur, hcend, hfit, st.j_le,
    (by dsimp only [KissatDimacs.At]; exact sep_cast hm_d (by ac_rfl)), ?_⟩
  cases hpc : parseClause h.d.mv.toNat (List.drop j cnfBytes) with
  | none =>
    intro cur' val' m_sc hm_sc
    let h1_d := h.set_d { mv := h.d.mv, nc := h.d.nc, cur := cur', val := val' }
    sym =>
      fsteps_nogrp
      ftactic =>
        have hm1 : (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h1_d ext vs ⋆ F hp h1_d ⋆ R) m_sc :=
          parseM6Mem_from_skipClause (h := h) cur' val' hF
            (by dsimp only [KissatDimacs.At]; exact sep_cast hm_sc (by ac_rfl))
        exact hQ _ _ _ _ _ (pb_skip_fail_exit hb_init st hc_lt hpc cur' val') hm1
  | some p =>
    intro j' m_sc _ _ hj'_le hdrop' hm_sc
    let h1_d := h.set_d
      { mv := h.d.mv, nc := h.d.nc, cur := cnf_ptr + BitVec.ofNat 64 j', val := 0#64 }
    sym =>
      fsteps_nogrp
      ftactic =>
        have hm1 : (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h1_d ext vs ⋆ F hp h1_d ⋆ R) m_sc :=
          parseM6Mem_from_skipClause (h := h) (cnf_ptr + BitVec.ofNat 64 j') 0#64 hF
            (by dsimp only [KissatDimacs.At]; exact sep_cast hm_sc (by ac_rfl))
        exact ⟨h1_d, ext, vs, pb_skip_step hb_init st hc_lt hpc hj'_le hdrop', hm1⟩

private theorem body_eof_tumble_wp {F : ParseExtraFrame} (_hF : ParseExtraFrameOk F) {strict : Bool}
    {Γ : Env} (htumble : Γ.Has "kissat_tumble_finish" (tumbleFinishBodySpecWith F))
    (hdefrag : Γ.Has "kissat_defrag_vectors" (defragVectorsSpecWith F))
    {Q : Post [i64]} {X : XPost} {hp cend cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {origI0 : Nat} {h_init h : FullHdr} {vs_init vs : ArrVals}
    {ext ext_init : List (BitVec 64)}
    {unsat has_cl : Bool} {i : BitVec 64} {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {j j' : Nat} {origVals : List (BitVec 8)} {R : Mem 64 → Prop} {m_ok : Mem 64}
    (hpre : ParseBodyPre hp cend cnf_ptr cnfBytes origI0 h_init ext_init vs_init)
    (hQ : ∀ r h' ext' vs' m',
      ParseBodyRes strict hp cnfBytes origI0 h_init vs_init r h' ext' vs' →
      (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (st : ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init unsat false has_cl i
      h ext vs accCnf F_cur j origVals)
    (hc_ge : ¬ i.toNat < h.d.nc.toNat) (hj' : j' ≤ cnfBytes.length)
    (hdrop' : List.drop j' cnfBytes = skipWsComments (List.drop j cnfBytes))
    (heqc : cnf_ptr + BitVec.ofNat 64 j' = cend)
    (hm1 : (bytes cnf_ptr cnfBytes ⋆
      ParseM6Mem hp (h.set_d
        { mv := h.d.mv, nc := h.d.nc, cur := cnf_ptr + BitVec.ofNat 64 j', val := h.d.val })
        ext vs ⋆
      F hp (h.set_d
        { mv := h.d.mv, nc := h.d.nc, cur := cnf_ptr + BitVec.ofNat 64 j', val := h.d.val }) ⋆
      R) m_ok) :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := []) "kissat_tumble_finish" (Arg.var hp, ()) fun _ =>
        Expr.jnz (Arg.var unsat) (Expr.ret (Arg.imm 20, ()))
          (Expr.call (as := [i64]) (bs := []) "kissat_defrag_vectors" (Arg.var hp, ()) fun _ =>
            Expr.ret (Arg.imm 1, ()))) m_ok := by
  let h1_d := h.set_d
    { mv := h.d.mv, nc := h.d.nc, cur := cnf_ptr + BitVec.ofNat 64 j', val := h.d.val }
  obtain ⟨htfb, _, hdim, hsp1_fn, hno_ut⟩ := pb_eof_tumble_pre hpre st hc_ge hj' hdrop' heqc
  refine wp_call_of_spec _ _ (htumble _ m_ok _ _ ?_)
  dsimp only [LeanQbe.T.vals, LeanQbe.T.Arg.val, tumbleFinishBodySpecWith]
  refine ⟨h1_d, ext, vs, bytes cnf_ptr cnfBytes ⋆ R, htfb, st.cur_level,
    arrLensOk_congr_hdr (h := h) (h' := h1_d) rfl st.lens, sep_cast hm1 (by ac_rfl), ?_⟩
  intro elen' vs_tf m_tf hl_tf hntf hlt_e hge_e hm_tf
  clear hm1
  cases unsat
  · have hb_h : ParseHdrBounds h := parseHdrSoftBounds_to_bounds st.bounds
    have helen' : elen'.toNat ≤ h.extend_cap.toNat :=
      tumbleFinish_elen_le (parseHdrBounds_set_d_cur_val hb_h _ _) hlt_e (fun hge => (hge_e hge).1)
    sym =>
      fsteps_nogrp
      ftactic =>
        have hsp1 := hsp1_fn rfl
        have hsp2 := parseSparseInvW_with_tumble_finish hsp1
          (fd' := vs_tf.frame_dec) (ext' := vs_tf.extend_stk) helen'
        have hsp2' : ParseSparseInvW (shiftDownCnf accCnf) F_cur (h1_d.set_extend_len elen')
            vs_tf :=
          parseSparseInvW_congr_not_tf hsp2 hntf
        have hlay := parseSparseInvW_watchStackLayout hsp2'
        have hb1 := parseHdrBounds_set_d_cur_val hb_h (cnf_ptr + BitVec.ofNat 64 j') h.d.val
        have hb2 := parseHdrBounds_set_extend_len hb1 helen'
        let h2 := h1_d.set_extend_len elen'
        refine wp_call_of_spec _ _ (hdefrag _ m_tf _ _ ?_)
        dsimp only [LeanQbe.T.vals, LeanQbe.T.Arg.val, defragVectorsSpecWith]
        refine ⟨h2, ext, vs_tf, bytes cnf_ptr cnfBytes ⋆ R, st.m6, hb2, hl_tf, hlay,
          sep_cast hm_tf (by ac_rfl), ?_⟩
        intro wlen' wvec' wstk' wsort' m_df hwl' hwv' hws' hwso' hlay' _ hpres_w hm_df
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hQ _ _ _ _ _
              (pb_eof_sat_exit st _ hdim helen' hl_tf hntf hwl' hwv' hws' hwso' hlay'
                hpres_w (hno_ut rfl))
              (sep_cast hm_df (by ac_rfl))
  · have helen' : strict = true → elen'.toNat ≤ h.extend_cap.toNat := by
      intro hs
      by_cases hlt : h1_d.d.mv.toNat < h1_d.extend_cap.toNat
      · have hlt' : h.d.mv.toNat < h.extend_cap.toNat := hlt
        have hmv_lt := st.bounds.mv_lt; have hec_lt := st.bounds.extend_cap_lt
        rw [hlt_e hlt]; change (h.d.mv + 1#64).toNat ≤ _
        unfold dimacsBound at hmv_lt hec_lt; bv_omega
      · rw [(hge_e hlt).1]; exact st.bounds.extend_len_le hs
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hQ _ _ _ _ _ (pb_eof_unsat_exit st _ hdim helen' hl_tf) (sep_cast hm_tf (by ac_rfl))

public theorem kissat_parse_dimacs_body_impl_framed {F : ParseExtraFrame}
    (hF : ParseExtraFrameOk F) {strict : Bool} {Γ : Env}
    (hskip : Γ.Has "kissat_skip_clause" Spec.Dimacs.kissatSkipClauseSpec)
    (hws : Γ.Has "kissat_skip_ws_comments" Spec.Dimacs.kissatSkipWsCommentsSpec)
    (hclause : Γ.Has "kissat_parse_clause" (parseClauseBodySpecWith F strict))
    (htumble : Γ.Has "kissat_tumble_finish" (tumbleFinishBodySpecWith F))
    (hprop : Γ.Has "kissat_search_propagate" (searchPropagateParseSpecWith F))
    (hdefrag : Γ.Has "kissat_defrag_vectors" (defragVectorsSpecWith F)) :
    ∀ a m Q X, parseDimacsBodyResSpecWith F strict a m Q X →
      Func.wp Γ kissat_parse_dimacs_body_impl_body a m Q X := by
  intro ⟨hp, cend, _⟩ m0 Q X hPreSpec
  dsimp only [parseDimacsBodyResSpecWith] at hPreSpec
  rcases hPreSpec with ⟨cnf_ptr, cnfBytes, i0, h_init, ext_init, vs_init, R, hpre, hm0, hQ⟩
  have hgu_len : vs_init.glue_used.length = 64 := hpre.lens .glue_used (by decide)
  have hm1 := parseM6Mem_to_gu hm0
  unfold Func.wp kissat_parse_dimacs_body_impl_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_group (ts := []) (fun _ m1 =>
          ∃ h1 vs1,
            ParseBodyLoopInv strict hp cnf_ptr cnfBytes i0 h_init vs_init false false false 0#64
              h1 ext_init vs1 ∧
            (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h1 ext_init vs1 ⋆ F hp h1 ⋆ R) m1) ?_ ?_
        · rintro _ ⟨⟩ m1 ⟨h1, vs1, hinv1, hm_inv⟩
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_loop_inv (ts := [.bool, .bool, .bool, i64])
                (fun (unsat, oom, has_cl, i, ()) m_w =>
                  ∃ h ext vs,
                    ParseBodyLoopInv strict hp cnf_ptr cnfBytes i0 h_init vs_init
                      unsat oom has_cl i h ext vs ∧
                    (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h ext vs ⋆ F hp h ⋆ R) m_w)
                (fun (_, _, _, i, ()) _ => h_init.d.nc.toNat - i.toNat)
                (by
                  intro _ _
                  sym =>
                    fsteps_nogrp
                    ftactic => exact ⟨h1, ext_init, vs1, hinv1, hm_inv⟩)
                (by
                  rintro _ ⟨unsat, oom, has_cl, i, ⟨⟩⟩ m_w ⟨h, ext, vs, hinv, hm_w⟩ ih
                  rw [Blocks.get_here]
                  have hm_d := parseM6Mem_to_skipClause hm_w
                  clear hm_w
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hc_lt : i.toNat < h.d.nc.toNat := ‹_›
                        refine wp_join_group (ts := [.bool, .bool, .bool])
                          (fun (unsat', oom', has_cl', ()) m_next =>
                            ∃ h' ext' vs',
                              ParseBodyLoopInv strict hp cnf_ptr cnfBytes i0 h_init vs_init
                                unsat' oom' has_cl' (i + 1#64) h' ext' vs' ∧
                              (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext' vs' ⋆
                                F hp h' ⋆ R) m_next) ?_ ?_
                        · rintro _ ⟨unsat', oom', has_cl', ⟨⟩⟩ m_next
                            ⟨h', ext', vs', hinv', hm_next⟩
                          rw [Blocks.get_here]
                          clear hm_d
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                obtain ⟨_, _, _, _, st_w⟩ := hinv
                                have hnc_eq : h.d.nc = h_init.d.nc := cfgEq_nc st_w.cfg
                                have hi_lt0 : i.toNat < h_init.d.nc.toNat := by
                                  rw [← hnc_eq]; exact hc_lt
                                have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                                change h_init.d.nc.toNat - (i + 1).toNat <
                                  h_init.d.nc.toNat - i.toNat
                                rw [hi1]; omega
                            · ftactic => exact ⟨h', ext', vs', hinv', hm_next⟩
                        · intro J1 hJ1
                          cases unsat
                          · cases oom
                            · obtain ⟨accCnf, F_cur, j, origVals, st⟩ := hinv
                              have hm_w' : (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h ext vs ⋆
                                  F hp h ⋆ R) m_w :=
                                parseM6Mem_recover
                                  (by dsimp only [KissatDimacs.At]; exact sep_cast hm_d (by ac_rfl))
                              clear hm_d
                              have hm_w_hdr := hm_w'
                              dsimp only [ParseM6Mem, FullHdr.At] at hm_w_hdr
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  clear hm_w_hdr
                                  refine wp_call_of_spec _ _ (hclause _ m_w _ _ ?_)
                                  dsimp only [LeanQbe.T.vals, LeanQbe.T.Arg.val,
                                    parseClauseBodySpecWith]
                                  have htum_eq := parseBodyTum_congr_hdr st.cfg
                                  have hmv_eq := cfgEq_mv st.cfg
                                  have hec_eq := cfgEq_extend_cap st.cfg
                                  refine ⟨accCnf, F_cur, h, ext, vs, cnf_ptr, cnfBytes, j, R,
                                    parseHdrSoftBounds_to_bounds st.bounds, st.lens,
                                    hpre.cend_eq, hpre.cnf_fit, st.j_le,
                                    (by rw [hmv_eq, hec_eq]; exact st.cur_vars_eq),
                                    st.d_cur, st.cur_level,
                                    (by
                                      change TumbleInv (parseBodyTum h) _ _ _
                                      rw [htum_eq, hmv_eq]; exact st.tumble_inv rfl rfl),
                                    (by
                                      change TumbleCovers (parseBodyTum h) _ _
                                      rw [htum_eq]; exact st.tumble_covers rfl rfl),
                                    (by rw [hmv_eq]; exact st.vars_lt rfl rfl),
                                    (by
                                      change ParseSparseInvW (CNF.relabel (tumblePi (parseBodyTum h)
                                        vs.frame_dec) (shiftDownCnf accCnf)) F_cur h vs
                                      rw [htum_eq]; exact st.sparse rfl rfl),
                                    (by
                                      change (CNF.relabel (tumblePi (parseBodyTum h) vs.frame_dec)
                                        (shiftDownCnf accCnf)).Entails (cnfOfClauses F_cur)
                                      rw [htum_eq]; exact st.entails rfl rfl),
                                    hm_w', ?_⟩
                                  cases hpc : parseClause h.d.mv.toNat (List.drop j cnfBytes) with
                                  | none =>
                                    intro h' vs_post m_pc hpres _ hb' hl' hm_m6
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hQ _ _ _ _ _
                                          (pb_parse_r0_exit hpre.bounds st hc_lt hpc hpres hb' hl')
                                          hm_m6
                                  | some p =>
                                    rcases p with ⟨cl, rest⟩
                                    intro r_cl h' vs_post j' m_pc hcl_pos _ hj'_le hdrop' hpres _
                                      hb' hl' hcv' hdcur' hti' htc' hvb' hr_cases hr1 hr2 hunit0
                                      hunitff hm_m6
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                          refine wp_join_group (ts := [.bool, .bool, .bool])
                                            (fun (u', o', hc', ()) m_st =>
                                              ∃ h_s ext_s vs_s,
                                                ParseBodyLoopInv strict hp cnf_ptr cnfBytes i0
                                                  h_init vs_init u' o' hc' (i + 1#64)
                                                  h_s ext_s vs_s ∧
                                                (bytes cnf_ptr cnfBytes ⋆
                                                  ParseM6Mem hp h_s ext_s vs_s ⋆ F hp h_s ⋆ R) m_st)
                                            ?_ ?_
                                          · rintro _ ⟨u', o', hc', ⟨⟩⟩ m_st h_ex
                                            rw [Blocks.get_here]
                                            sym =>
                                              fsteps_nogrp
                                              ftactic => exact h_ex
                                          · intro J2 hJ2
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have h2eq : r_cl = 2#64 := ‹_›
                                                  subst h2eq
                                                  exact ⟨h', ext, vs_post,
                                                    pb_parse_r2_step hpre.bounds st hc_lt hpc
                                                      hj'_le hdrop' hcl_pos hpres hb' hl' hcv'
                                                      hdcur' (hr2 rfl)
                                                      (fun vext l hv hl0 hvr huz hcl hv0 =>
                                                        absurd (hunit0 vext l hv hl0 hvr huz hcl
                                                          hv0).1 (by decide)),
                                                    hm_m6⟩
                                              · ftactic =>
                                                  refine wp_join_group
                                                    (ts := [.bool, .bool, .bool])
                                                    (fun (u', o', hc', ()) m_st =>
                                                      ∃ h_s ext_s vs_s,
                                                        ParseBodyLoopInv strict hp cnf_ptr cnfBytes
                                                          i0 h_init vs_init u' o' hc' (i + 1#64)
                                                          h_s ext_s vs_s ∧
                                                        (bytes cnf_ptr cnfBytes ⋆
                                                          ParseM6Mem hp h_s ext_s vs_s ⋆
                                                          F hp h_s ⋆ R) m_st) ?_ ?_
                                                  · rintro _ ⟨u', o', hc', ⟨⟩⟩ m_st h_ex
                                                    rw [Blocks.get_here]
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic => exact h_ex
                                                  · intro J3 hJ3
                                                    have hr2_ne : r_cl ≠ 2#64 := ‹_›
                                                    dsimp only [ParseM6Mem, FullHdr.At] at hm_m6
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          have h3eq : r_cl = 3#64 := ‹_›
                                                          subst h3eq
                                                          refine ⟨h'.set_oom 1#64, ext, vs_post,
                                                            pb_parse_r3_step hpre.bounds st hc_lt
                                                              hpc hj'_le hpres hb' hl' hcv' hdcur'
                                                              (fun vext l hv hl0 hvr huz hcl hv0 =>
                                                                absurd (hunit0 vext l hv hl0 hvr huz
                                                                  hcl hv0).1 (by decide))
                                                              (fun vext l hv hl0 hvr hcl hvff =>
                                                                absurd (hunitff vext l hv hl0 hvr
                                                                  hcl hvff) (by decide)),
                                                            ?_⟩
                                                          refine parseM6Mem_congr_hdr (h := h')
                                                            (h' := h'.set_oom 1#64) rfl rfl hF ?_
                                                          framecalc
                                                      · ftactic =>
                                                          have h3ne : r_cl ≠ 3#64 := ‹_›
                                                          have hr1_eq : r_cl = 1#64 := by
                                                            rcases hr_cases with rfl | rfl | rfl
                                                            · rfl
                                                            · exact absurd rfl hr2_ne
                                                            · exact absurd rfl h3ne
                                                          obtain ⟨F_cur', hsp', hent'⟩ := hr1 hr1_eq
                                                          have hb1' : ParseHdrBounds h' :=
                                                            parseHdrSoftBounds_to_bounds
                                                              (by simpa [hr1_eq] using hb')
                                                          exact body_r1_wp hF hprop hJ3 hpre.bounds
                                                            st hc_lt hpc hj'_le hdrop' hcl_pos
                                                            hpres hb1' hl' hcv' hdcur' hti' htc'
                                                            hvb' hsp' hent'
                                                            (fun vext l hv hl0 hvr huz hcl hv0 =>
                                                              ⟨rfl,
                                                               (hunit0 vext l hv hl0 hvr huz hcl
                                                                 hv0).2.1,
                                                               (hunit0 vext l hv hl0 hvr huz hcl
                                                                 hv0).2.2.1,
                                                               (hunit0 vext l hv hl0 hvr huz hcl
                                                                 hv0).2.2.2⟩)
                                                            (fun vext l hv hl0 hvr hcl hvff =>
                                                              absurd (hunitff vext l hv hl0 hvr
                                                                hcl hvff) (by rw [hr1_eq]; decide))
                                                            hm_m6
                            · obtain ⟨accCnf, F_cur, j, origVals, st⟩ := hinv
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact hQ _ _ _ _ _
                                    (pb_oom_exit ⟨accCnf, F_cur, j, origVals, st⟩)
                                    (parseM6Mem_recover
                                      (by
                                        dsimp only [KissatDimacs.At]
                                        exact sep_cast hm_d (by ac_rfl)))
                          · obtain ⟨accCnf, F_cur, j, origVals, st⟩ := hinv
                            have hoom_f : oom = false := st.unsat_no_oom rfl
                            subst hoom_f
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact body_skip_wp hF hskip hJ1 hpre.bounds
                                  hpre.cend_eq hpre.cnf_fit hQ st hc_lt hm_d
                    · ftactic =>
                        have hoom : oom = true := ‹_›
                        subst hoom
                        obtain ⟨accCnf, F_cur, j, origVals, st⟩ := hinv
                        cases unsat
                        · exact hQ _ _ _ _ _
                            (pb_oom_exit ⟨accCnf, F_cur, j, origVals, st⟩)
                            (parseM6Mem_recover
                              (by dsimp only [KissatDimacs.At]; exact sep_cast hm_d (by ac_rfl)))
                        · exact absurd (st.unsat_no_oom rfl) Bool.false_ne_true.symm
                    · ftactic =>
                        have hc_ge : ¬ i.toNat < h.d.nc.toNat := ‹_›
                        have hoom : oom = false := ‹_›
                        subst hoom
                        obtain ⟨accCnf, F_cur, j, origVals, st⟩ := hinv
                        refine wp_call_of_spec _ _ (hws _ m_w _ _ ?_)
                        dsimp only [LeanQbe.T.vals, LeanQbe.T.Arg.val,
                          Spec.Dimacs.kissatSkipWsCommentsSpec]
                        refine ⟨cnf_ptr, cnfBytes, j,
                          (Eq (h.d.At hp) ⋆ bytes (hp + 32#64) (List.drop 32 h.toBytes) ⋆
                            array64 (hp - 2304#64) ext ⋆ ArrSet h parseArrs vs ⋆ F hp h ⋆ R),
                          st.d_cur, hpre.cend_eq, hpre.cnf_fit, st.j_le,
                          (by dsimp only [KissatDimacs.At]; exact sep_cast hm_d (by ac_rfl)), ?_⟩
                        intro j' _ hj' hdrop'
                        let h1_d := h.set_d
                          { mv := h.d.mv, nc := h.d.nc, cur := cnf_ptr + BitVec.ofNat 64 j',
                            val := h.d.val }
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hne : cnf_ptr + BitVec.ofNat 64 j' ≠ cend := ‹_›
                              rename_i m_err hm_err
                              have hm1 : (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h1_d ext vs ⋆
                                  F hp h1_d ⋆ R) m_err :=
                                parseM6Mem_from_skipClause (h := h) (cnf_ptr + BitVec.ofNat 64 j')
                                  h.d.val hF
                                  (by
                                    dsimp only [KissatDimacs.At]; exact sep_cast hm_err (by ac_rfl))
                              exact hQ _ _ _ _ _
                                (pb_eof_ws_err_exit st hc_ge hpre.cend_eq hj' hdrop' hne) hm1
                          · ftactic =>
                              have heqc : cnf_ptr + BitVec.ofNat 64 j' = cend := ‹_›
                              rename_i m_ok hm_ok
                              have hm1 : (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h1_d ext vs ⋆
                                  F hp h1_d ⋆ R) m_ok :=
                                parseM6Mem_from_skipClause (h := h) (cnf_ptr + BitVec.ofNat 64 j')
                                  h.d.val hF
                                  (by
                                    dsimp only [KissatDimacs.At]; exact sep_cast hm_ok (by ac_rfl))
                              clear hm_d hm_ok
                              exact body_eof_tumble_wp hF htumble hdefrag hpre hQ st hc_ge hj'
                                hdrop' heqc hm1)
        · rename_i m_gu pk hpk hlen_pk hm_gu
          have hidx : 124 / 4 = 31 := rfl
          have hgu' : pk.length = 64 := hlen_pk.trans hgu_len
          intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
                have htum : h_init.d.mv.toNat < h_init.extend_cap.toNat := by bv_omega
                have hmv_lt := hpre.bounds.mv_lt
                have hmv_max := hpre.bounds.mv_le_max
                have hmx_lt := hpre.bounds.dense.max_vars_lt
                unfold dimacsBound at hmv_lt hmx_lt
                have hfdl0 : ({ vs_init with glue_used := pk } : ArrVals).frame_dec.length =
                    h_init.max_vars.toNat + 1 := hpre.lens .frame_dec (by decide)
                have hm2 : (bytes cnf_ptr cnfBytes ⋆
                    ParseM6Mem hp h_init ext_init { vs_init with glue_used := pk } ⋆
                    F hp h_init ⋆ R) m_gu := by
                  rw [hidx] at hpk; subst hpk
                  exact parseM6Mem_from_gu (sep_cast hm_gu (by ac_rfl))
                have hm3 := parseM6Mem_to_fd hm2
                clear hm_gu hm2
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_loop_inv (ts := [i64])
                      (fun (e, ()) m_fd => ∃ fd : List (BitVec 32),
                        e.toNat ≤ h_init.d.mv.toNat ∧
                        fd.length = h_init.max_vars.toNat + 1 ∧
                        (∀ k < e.toNat, fd[k]? = some 0xFFFFFFFF#32) ∧
                        (Eq (h_init.At hp) ⋆ array (t := i32) h_init.frame_dec fd ⋆
                          (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext_init ⋆
                            ArrSet h_init
                              (parseArrs.filter (fun x => decide (¬ x ∈ [.frame_dec])))
                              { vs_init with glue_used := pk } ⋆ F hp h_init ⋆ R)) m_fd)
                      (fun (e, ()) _ => h_init.d.mv.toNat - e.toNat)
                      (by
                        intro _ _
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ⟨vs_init.frame_dec, Nat.zero_le _, hfdl0,
                              fun _ hk => by change _ < 0 at hk; omega, hm3⟩)
                      (by
                        rintro _ ⟨e, ⟨⟩⟩ m_fd ⟨fd, he_le, hfdl, hfd_pre, hm_fd⟩ ih
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have he_lt : e.toNat < h_init.d.mv.toNat := by bv_omega
                              have he1_eq : (e + 1).toNat = e.toNat + 1 := by bv_omega
                              change h_init.d.mv.toNat - (e + 1).toNat <
                                h_init.d.mv.toNat - e.toNat
                              rw [he1_eq]; omega
                          · ftactic =>
                              rename_i m_fd' pk_fd hpk_fd hlen_fd hm_fd'
                              have he_lt : e.toNat < h_init.d.mv.toNat := by bv_omega
                              have he_fd : e.toNat < fd.length := by rw [hfdl]; omega
                              have he1_eq : (e + 1).toNat = e.toNat + 1 := by bv_omega
                              have he_d4 : (e * 4#64).toNat / 4 = e.toNat := by bv_omega
                              refine ⟨pk_fd, by rw [he1_eq]; omega, by rw [hlen_fd]; exact hfdl,
                                fun k hk => ?_, sep_cast hm_fd' (by ac_rfl)⟩
                              rw [he1_eq] at hk
                              rw [hpk_fd, he_d4]
                              by_cases hke : k = e.toNat
                              · subst hke; simp [List.getElem?_set_self he_fd]
                              · rw [List.getElem?_set_ne (Ne.symm hke)]
                                exact hfd_pre k (by omega)
                          · ftactic =>
                              have he_eq : e.toNat = h_init.d.mv.toNat := by bv_omega
                              have hfd_all : ∀ k < h_init.d.mv.toNat,
                                  fd[k]? = some 0xFFFFFFFF#32 := fun k hk =>
                                hfd_pre k (by rw [he_eq]; exact hk)
                              rename_i m_fin hm_fin
                              let h' := (h_init.set_extend_len 0#64).set_cur_vars 0#64
                              let vs' :=
                                { { vs_init with glue_used := pk } with frame_dec := fd }
                              have hm4 : (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext_init vs' ⋆
                                  F hp h' ⋆ R) m_fin :=
                                parseM6Mem_from_fd (h := h_init) (h' := h') rfl rfl hF
                                  (vs := { vs_init with glue_used := pk }) (fd' := fd)
                                  (by dsimp only [FullHdr.At]; exact sep_cast hm_fin (by ac_rfl))
                              exact ⟨h', vs', pb_tumble_init_true hpre hgu' hfdl htum hfd_all, hm4⟩)
            · ftactic =>
                have hno : ¬ h_init.d.mv.toNat < h_init.extend_cap.toNat := by bv_omega
                have hm2 : (bytes cnf_ptr cnfBytes ⋆
                    ParseM6Mem hp h_init ext_init { vs_init with glue_used := pk } ⋆
                    F hp h_init ⋆ R) m_gu := by
                  rw [hidx] at hpk; subst hpk
                  exact parseM6Mem_from_gu (sep_cast hm_gu (by ac_rfl))
                exact ⟨h_init, { vs_init with glue_used := pk },
                  pb_tumble_init_false hpre hgu' hno, hm2⟩

public theorem kissat_parse_dimacs_body_impl_wp {Γ : Env}
    (hskip : Γ.Has "kissat_skip_clause" Spec.Dimacs.kissatSkipClauseSpec)
    (hws : Γ.Has "kissat_skip_ws_comments" Spec.Dimacs.kissatSkipWsCommentsSpec)
    (hclause : Γ.Has "kissat_parse_clause" parseClauseSpec)
    (htumble : Γ.Has "kissat_tumble_finish" tumbleFinishSpec)
    (hprop : Γ.Has "kissat_search_propagate" searchPropagateParseSpec)
    (hdefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec) :
    ∀ a m Q X, parseDimacsBodyImplSpec a m Q X →
      Func.wp Γ kissat_parse_dimacs_body_impl_body a m Q X :=
  fun a m Q X h =>
    kissat_parse_dimacs_body_impl_framed parseEmpFrame_ok hskip hws
      (fun a m Q X hc => hclause a m Q X
        (parseClauseBodySpec_of_unframed parseEmpFrame_ok true a m Q X hc))
      (fun a m Q X ht => htumble a m Q X
        (tumbleFinishBodySpec_of_unframed parseEmpFrame_ok a m Q X ht))
      hprop hdefrag a m Q X
      (parseDimacsBodySpecWith_of_res a m Q X (parseDimacsBodySpec_to_emp a m Q X h))

end LeanQbe.T.Examples.Kissat.Proofs.Parse
