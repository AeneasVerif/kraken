/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Parse.BodyHelpers

/-!
# Step & Exit Transition Lemmas for `kissat_parse_dimacs_body_impl` (`Proofs.Parse.BodySteps`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Parse

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Parse
open Kraken.Bedrock2.Test

public theorem pb_skip_step {strict : Bool} {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {origI0 : Nat} {h_init : FullHdr} {vs_init : ArrVals}
    {oom has_cl : Bool} {i : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {accCnf : CNF Nat} {F_cur : List (List Nat)} {j : Nat} {origVals : List (BitVec 8)}
    (hb_init : ParseHdrBounds h_init)
    (st : ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init true oom has_cl i h
      ext vs accCnf F_cur j origVals)
    (hi_lt : i.toNat < h.d.nc.toNat)
    {cl : CNF.Clause Nat} {rest : List UInt8}
    (hpc : parseClause h.d.mv.toNat (List.drop j cnfBytes) = some (cl, rest))
    {j' : Nat} (hj'_le : j' ≤ cnfBytes.length) (hdrop' : List.drop j' cnfBytes = rest) :
    let h' := h.set_d
      { mv := h.d.mv, nc := h.d.nc, cur := cnf_ptr + BitVec.ofNat 64 j', val := 0#64 }
    ParseBodyLoopInv strict hp cnf_ptr cnfBytes origI0 h_init vs_init true false has_cl (i + 1#64)
      h' ext vs := by
  intro h'
  have hnc_eq : h.d.nc = h_init.d.nc := cfgEq_nc st.cfg
  have hmv_eq : h.d.mv = h_init.d.mv := cfgEq_mv st.cfg
  have hi_lt0 : i.toNat < h_init.d.nc.toNat := by rw [← hnc_eq]; exact hi_lt
  obtain ⟨_, hi_le', hdiff⟩ := pb_i_add1 hb_init hi_lt0
  have hpc0 : parseClause h_init.d.mv.toNat (List.drop j cnfBytes) = some (cl, rest) := by
    rw [← hmv_eq]; exact hpc
  have hoom_f : oom = false := st.unsat_no_oom rfl
  have hpref : parseClauses h_init.d.mv.toNat h_init.d.nc.toNat CNF.empty
      (List.drop origI0 cnfBytes) =
      parseClauses h_init.d.mv.toNat (h_init.d.nc.toNat - (i + 1#64).toNat)
        (accCnf.add cl) (List.drop j' cnfBytes) := by
    have h1 := st.parse_prefix hoom_f
    rw [hdiff, parseClauses_step hpc0, ← hdrop'] at h1
    exact h1
  refine ⟨accCnf.add cl, F_cur, j', origVals,
    { m6 := st.m6
      cfg := st.cfg
      bounds := parseHdrSoftBounds_set_d_cur_val st.bounds _ _
      lens := arrLensOk_congr_hdr (h := h) (h' := h') rfl st.lens
      fuel := st.fuel
      probing := st.probing
      min_clr_len := st.min_clr_len
      cur_level := st.cur_level
      dense_mode := fun hu => absurd hu Bool.false_ne_true.symm
      i_le := hi_le'
      cur_vars_eq := st.cur_vars_eq
      oom_false := fun _ => st.oom_false hoom_f
      unsat_no_oom := fun _ => rfl
      j_le := hj'_le
      d_cur := rfl
      parse_prefix := fun _ => hpref
      vars_pos := fun hne => absurd hne Bool.false_ne_true.symm
      tumble_inv := fun hne => absurd hne Bool.false_ne_true.symm
      tumble_covers := fun hne => absurd hne Bool.false_ne_true.symm
      vars_lt := fun hne => absurd hne Bool.false_ne_true.symm
      sparse := fun hne => absurd hne Bool.false_ne_true.symm
      entails := fun hne => absurd hne Bool.false_ne_true.symm
      unsat_sound := fun _ => cnf_unsat_add (st.unsat_sound rfl)
      unit_inv := fun hut => by
        rcases st.unit_inv hut with hbad | ⟨_, _, cnf_t, htail⟩
        · exact absurd hbad.1 Bool.false_ne_true.symm
        · rw [hdiff] at htail
          obtain ⟨cl1, r1, hpc1, ht1⟩ := parseClauses_succ_unfold ⟨cnf_t, htail⟩
          rw [hpc0] at hpc1
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hpc1)
          rw [← hdrop'] at ht1
          exact Or.inr ⟨rfl, rfl, ht1⟩
      gu23 := st.gu23 }⟩

public theorem pb_skip_fail_exit {strict : Bool} {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {origI0 : Nat} {h_init : FullHdr} {vs_init : ArrVals}
    {oom has_cl : Bool} {i : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {accCnf : CNF Nat} {F_cur : List (List Nat)} {j : Nat} {origVals : List (BitVec 8)}
    (hb_init : ParseHdrBounds h_init)
    (st : ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init true oom has_cl i h
      ext vs accCnf F_cur j origVals)
    (hi_lt : i.toNat < h.d.nc.toNat)
    (hpc : parseClause h.d.mv.toNat (List.drop j cnfBytes) = none) (cur' val' : BitVec 64) :
    let h' := h.set_d { mv := h.d.mv, nc := h.d.nc, cur := cur', val := val' }
    ParseBodyRes strict hp cnfBytes origI0 h_init vs_init 0#64 h' ext vs := by
  intro h'
  have hnc_eq : h.d.nc = h_init.d.nc := cfgEq_nc st.cfg
  have hmv_eq : h.d.mv = h_init.d.mv := cfgEq_mv st.cfg
  have hi_lt0 : i.toNat < h_init.d.nc.toNat := by rw [← hnc_eq]; exact hi_lt
  obtain ⟨_, _, hdiff⟩ := pb_i_add1 hb_init hi_lt0
  refine pb_mk_post_zero st.m6 st.cfg (parseHdrSoftBounds_set_d_cur_val st.bounds _ _)
    (arrLensOk_congr_hdr (h := h) (h' := h') rfl st.lens) st.fuel st.probing st.min_clr_len
    (fun hut => ?_) st.gu23
  rcases st.unit_inv hut with hbad | ⟨_, _, cnf_t, htail⟩
  · exact absurd hbad.1 Bool.false_ne_true.symm
  · rw [hdiff] at htail
    obtain ⟨cl1, r1, hpc1, _⟩ := parseClauses_succ_unfold ⟨cnf_t, htail⟩
    rw [hmv_eq] at hpc; rw [hpc] at hpc1; cases hpc1

public theorem pb_oom_exit {strict : Bool} {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {origI0 : Nat} {h_init : FullHdr} {vs_init : ArrVals}
    {has_cl : Bool} {i : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : ParseBodyLoopInv strict hp cnf_ptr cnfBytes origI0 h_init vs_init false true
      has_cl i h ext vs) :
    ParseBodyRes strict hp cnfBytes origI0 h_init vs_init 0#64 h ext vs := by
  obtain ⟨accCnf, F_cur, j, origVals, st⟩ := hinv
  refine pb_mk_post_zero st.m6 st.cfg (by simpa using st.bounds) st.lens st.fuel st.probing
    st.min_clr_len (fun hut => ?_) st.gu23
  rcases st.unit_inv hut with ⟨_, hoom, _⟩ | ⟨hu, _⟩
  · exact absurd hoom Bool.false_ne_true.symm
  · exact absurd hu Bool.false_ne_true

public theorem pb_parse_r0_exit {strict : Bool} {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {origI0 : Nat} {h_init : FullHdr} {vs_init : ArrVals}
    {has_cl : Bool} {i : BitVec 64} {h h' : FullHdr} {ext : List (BitVec 64)}
    {vs vs_post : ArrVals}
    {accCnf : CNF Nat} {F_cur : List (List Nat)} {j : Nat} {origVals : List (BitVec 8)}
    (hb_init : ParseHdrBounds h_init)
    (st : ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init false false has_cl i h
      ext vs accCnf F_cur j origVals)
    (hi_lt : i.toNat < h.d.nc.toNat)
    (hpc : parseClause h.d.mv.toNat (List.drop j cnfBytes) = none)
    (hpres : ParseClauseMinPres false h h')
    (hmcl : strict = true → h'.min_clr_len = h.min_clr_len)
    (hb' : ParseHdrSoftBounds strict h')
    (hl' : ArrLensOk h' parseArrs vs_post)
    (hgu23 : vs_post.glue_used[23]? = vs.glue_used[23]?) :
    ParseBodyRes strict hp cnfBytes origI0 h_init vs_init 0#64 h' ext vs_post := by
  have hnc_eq : h.d.nc = h_init.d.nc := cfgEq_nc st.cfg
  have hmv_eq : h.d.mv = h_init.d.mv := cfgEq_mv st.cfg
  have hi_lt0 : i.toNat < h_init.d.nc.toNat := by rw [← hnc_eq]; exact hi_lt
  obtain ⟨_, _, hdiff⟩ := pb_i_add1 hb_init hi_lt0
  refine pb_mk_post_zero st.m6 (st.cfg.trans hpres.cfg) hb'
    hl' (hpres.fuel.trans st.fuel) (hpres.probing.trans st.probing)
    (fun hs => (hmcl hs).trans (st.min_clr_len hs)) (fun hut => ?_) (hgu23.trans st.gu23)
  rcases st.unit_inv hut with ⟨_, _, _, _, _, _, hut'⟩ | ⟨hu, _⟩
  · rw [hdiff] at hut'
    cases hut' with
    | conflict _ hpc1 _ _ => rw [← hmv_eq, hpc] at hpc1; cases hpc1
    | step _ hpc1 _ _ => rw [← hmv_eq, hpc] at hpc1; cases hpc1
  · exact absurd hu Bool.false_ne_true

public theorem pb_parse_r2_step {strict : Bool} {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {origI0 : Nat} {h_init : FullHdr} {vs_init : ArrVals}
    {has_cl : Bool} {i : BitVec 64} {h h' : FullHdr} {ext : List (BitVec 64)}
    {vs vs_post : ArrVals}
    {accCnf : CNF Nat} {F_cur : List (List Nat)} {j : Nat} {origVals : List (BitVec 8)}
    (hb_init : ParseHdrBounds h_init)
    (st : ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init false false has_cl i h
      ext vs accCnf F_cur j origVals)
    (hi_lt : i.toNat < h.d.nc.toNat)
    {cl : CNF.Clause Nat} {rest : List UInt8} {j' : Nat}
    (hpc : parseClause h.d.mv.toNat (List.drop j cnfBytes) = some (cl, rest))
    (hj'_le : j' ≤ cnfBytes.length) (hdrop' : List.drop j' cnfBytes = rest)
    (hcl_pos : ∀ lit : Literal Nat, lit ∈ cl.literals → 1 ≤ lit.fst)
    (hpres : ParseClauseMinPres true h h')
    (hmcl : strict = true → h'.min_clr_len = h.min_clr_len)
    (hb' : ParseHdrSoftBounds strict h')
    (hl' : ArrLensOk h' parseArrs vs_post)
    (hcv' : h'.cur_vars.toNat =
      if h.d.mv.toNat < h.extend_cap.toNat then h'.extend_len.toNat else h.d.mv.toNat)
    (hdcur' : h'.d.cur = cnf_ptr + BitVec.ofNat 64 j')
    (huns_sd : (shiftDownCnf (accCnf.add cl)).Unsat)
    (hunit0 : ∀ (vext : List (BitVec 8)) (l : Nat),
      2 * h.d.mv.toNat ≤ vext.length → l < 2 * h.d.mv.toNat →
      TumbleValsRel (parseBodyTum h) h.d.mv.toNat vs.frame_dec vext vs.values →
      TumbleUnusedZero (parseBodyTum h) h.d.mv.toNat h.extend_len.toNat vs.values →
      cl = CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l] → vext[l]?.getD 0#8 = 0#8 →
      False)
    (hgu23 : vs_post.glue_used[23]? = vs.glue_used[23]?) :
    ParseBodyLoopInv strict hp cnf_ptr cnfBytes origI0 h_init vs_init true false has_cl (i + 1#64)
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
  have huns' : (accCnf.add cl).Unsat := shiftDownCnf_unsat hpos' huns_sd
  refine ⟨accCnf.add cl, F_cur, j', origVals,
    { m6 := st.m6
      cfg := st.cfg.trans hpres.cfg
      bounds := hb'
      lens := hl'
      fuel := hpres.fuel.trans st.fuel
      probing := hpres.probing.trans st.probing
      min_clr_len := fun hs => (hmcl hs).trans (st.min_clr_len hs)
      cur_level := (hpres.cur_level rfl).trans st.cur_level
      dense_mode := fun hu => absurd hu Bool.false_ne_true.symm
      i_le := hi_le'
      cur_vars_eq := by rw [← hmv_eq, ← hec_eq]; exact hcv'
      oom_false := fun _ => (hpres.oom rfl).trans (st.oom_false rfl)
      unsat_no_oom := fun _ => rfl
      j_le := hj'_le
      d_cur := hdcur'
      parse_prefix := fun _ => hpref
      vars_pos := fun hne => absurd hne Bool.false_ne_true.symm
      tumble_inv := fun hne => absurd hne Bool.false_ne_true.symm
      tumble_covers := fun hne => absurd hne Bool.false_ne_true.symm
      vars_lt := fun hne => absurd hne Bool.false_ne_true.symm
      sparse := fun hne => absurd hne Bool.false_ne_true.symm
      entails := fun hne => absurd hne Bool.false_ne_true.symm
      unsat_sound := fun _ => huns'
      unit_inv := fun hut => by
        rcases st.unit_inv hut with ⟨_, _, _, hov_l, hrel, hunz, hut'⟩ | ⟨hu, _⟩
        · rw [hdiff] at hut'
          cases hut' with
          | @conflict _ _ l rest1 k1 hl_lt hpc1 _ htail =>
            rw [hpc0] at hpc1
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hpc1)
            rw [← hdrop'] at htail
            exact Or.inr ⟨rfl, rfl, htail⟩
          | @step _ _ l rest1 k1 hl_lt hpc1 h0 _ =>
            rw [hpc0] at hpc1
            obtain ⟨hcl_eq, _⟩ := Prod.mk.inj (Option.some.inj hpc1)
            exact False.elim (hunit0 origVals l (by rw [hmv_eq, hov_l]; exact Nat.le_refl _)
              (by rw [hmv_eq]; exact hl_lt) (by rw [hmv_eq, htum_eq]; exact hrel)
              (by rw [hmv_eq, htum_eq]; exact hunz) hcl_eq h0)
        · exact absurd hu Bool.false_ne_true
      gu23 := hgu23.trans st.gu23 }⟩

public theorem pb_parse_r3_step {strict : Bool} {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {origI0 : Nat} {h_init : FullHdr} {vs_init : ArrVals}
    {has_cl : Bool} {i : BitVec 64} {h h' : FullHdr} {ext : List (BitVec 64)}
    {vs vs_post : ArrVals}
    {accCnf : CNF Nat} {F_cur : List (List Nat)} {j : Nat} {origVals : List (BitVec 8)}
    (hb_init : ParseHdrBounds h_init)
    (st : ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init false false has_cl i h
      ext vs accCnf F_cur j origVals)
    (hi_lt : i.toNat < h.d.nc.toNat)
    {cl : CNF.Clause Nat} {rest : List UInt8} {j' : Nat}
    (hpc : parseClause h.d.mv.toNat (List.drop j cnfBytes) = some (cl, rest))
    (hj'_le : j' ≤ cnfBytes.length)
    (hpres : ParseClauseMinPres true h h')
    (hmcl : strict = true → h'.min_clr_len = h.min_clr_len)
    (hb' : ParseHdrSoftBounds strict h')
    (hl' : ArrLensOk h' parseArrs vs_post)
    (hcv' : h'.cur_vars.toNat =
      if h.d.mv.toNat < h.extend_cap.toNat then h'.extend_len.toNat else h.d.mv.toNat)
    (hdcur' : h'.d.cur = cnf_ptr + BitVec.ofNat 64 j')
    (hunit0 : ∀ (vext : List (BitVec 8)) (l : Nat),
      2 * h.d.mv.toNat ≤ vext.length → l < 2 * h.d.mv.toNat →
      TumbleValsRel (parseBodyTum h) h.d.mv.toNat vs.frame_dec vext vs.values →
      TumbleUnusedZero (parseBodyTum h) h.d.mv.toNat h.extend_len.toNat vs.values →
      cl = CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l] → vext[l]?.getD 0#8 = 0#8 →
      False)
    (hunitff : ∀ (vext : List (BitVec 8)) (l : Nat),
      2 * h.d.mv.toNat ≤ vext.length → l < 2 * h.d.mv.toNat →
      TumbleValsRel (parseBodyTum h) h.d.mv.toNat vs.frame_dec vext vs.values →
      cl = CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l] → vext[l]?.getD 0#8 = 255#8 →
      False)
    (hgu23 : vs_post.glue_used[23]? = vs.glue_used[23]?) :
    ParseBodyLoopInv strict hp cnf_ptr cnfBytes origI0 h_init vs_init false true has_cl (i + 1#64)
      (h'.set_oom 1#64) ext vs_post := by
  have hnc_eq : h.d.nc = h_init.d.nc := cfgEq_nc st.cfg
  have hmv_eq : h.d.mv = h_init.d.mv := cfgEq_mv st.cfg
  have hec_eq : h.extend_cap = h_init.extend_cap := cfgEq_extend_cap st.cfg
  have htum_eq : parseBodyTum h = parseBodyTum h_init := parseBodyTum_congr_hdr st.cfg
  have hi_lt0 : i.toNat < h_init.d.nc.toNat := by rw [← hnc_eq]; exact hi_lt
  obtain ⟨_, hi_le', hdiff⟩ := pb_i_add1 hb_init hi_lt0
  have hpc0 : parseClause h_init.d.mv.toNat (List.drop j cnfBytes) = some (cl, rest) := by
    rw [← hmv_eq]; exact hpc
  refine ⟨accCnf.add cl, F_cur, j', origVals,
    { m6 := st.m6
      cfg := st.cfg.trans hpres.cfg
      bounds := parseHdrSoftBounds_set_oom hb' 1#64
      lens := arrLensOk_congr_hdr (h := h') (h' := h'.set_oom 1#64) rfl hl'
      fuel := hpres.fuel.trans st.fuel
      probing := hpres.probing.trans st.probing
      min_clr_len := fun hs => (hmcl hs).trans (st.min_clr_len hs)
      cur_level := (hpres.cur_level rfl).trans st.cur_level
      dense_mode := fun _ ho => absurd ho Bool.false_ne_true.symm
      i_le := hi_le'
      cur_vars_eq := by rw [← hmv_eq, ← hec_eq]; exact hcv'
      oom_false := fun hne => absurd hne Bool.false_ne_true.symm
      unsat_no_oom := fun hu => absurd hu Bool.false_ne_true
      j_le := hj'_le
      d_cur := hdcur'
      parse_prefix := fun hne => absurd hne Bool.false_ne_true.symm
      vars_pos := fun _ hne => absurd hne Bool.false_ne_true.symm
      tumble_inv := fun _ hne => absurd hne Bool.false_ne_true.symm
      tumble_covers := fun _ hne => absurd hne Bool.false_ne_true.symm
      vars_lt := fun _ hne => absurd hne Bool.false_ne_true.symm
      sparse := fun _ hne => absurd hne Bool.false_ne_true.symm
      entails := fun _ hne => absurd hne Bool.false_ne_true.symm
      unsat_sound := fun hu => absurd hu Bool.false_ne_true
      unit_inv := fun hut => by
        rcases st.unit_inv hut with ⟨_, _, _, hov_l, hrel, hunz, hut'⟩ | ⟨hu, _⟩
        · rw [hdiff] at hut'
          cases hut' with
          | @conflict _ _ l rest1 k1 hl_lt hpc1 hff _ =>
            rw [hpc0] at hpc1
            obtain ⟨hcl_eq, _⟩ := Prod.mk.inj (Option.some.inj hpc1)
            exact False.elim (hunitff origVals l (by rw [hmv_eq, hov_l]; exact Nat.le_refl _)
              (by rw [hmv_eq]; exact hl_lt) (by rw [hmv_eq, htum_eq]; exact hrel) hcl_eq hff)
          | @step _ _ l rest1 k1 hl_lt hpc1 h0 _ =>
            rw [hpc0] at hpc1
            obtain ⟨hcl_eq, _⟩ := Prod.mk.inj (Option.some.inj hpc1)
            exact False.elim (hunit0 origVals l (by rw [hmv_eq, hov_l]; exact Nat.le_refl _)
              (by rw [hmv_eq]; exact hl_lt) (by rw [hmv_eq, htum_eq]; exact hrel)
              (by rw [hmv_eq, htum_eq]; exact hunz) hcl_eq h0)
        · exact absurd hu Bool.false_ne_true
      gu23 := hgu23.trans st.gu23 }⟩

public theorem pb_parse_r1_step_noprop {strict : Bool} {hp cnf_ptr : BitVec 64}
    {cnfBytes : List UInt8} {origI0 : Nat} {h_init : FullHdr} {vs_init : ArrVals}
    {i : BitVec 64} {h h' : FullHdr} {ext : List (BitVec 64)} {vs vs_post : ArrVals}
    {accCnf : CNF Nat} {F_cur F_cur' : List (List Nat)} {j : Nat} {origVals : List (BitVec 8)}
    (hb_init : ParseHdrBounds h_init)
    (st : ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init false false false i
      h ext vs accCnf F_cur j origVals)
    (hi_lt : i.toNat < h.d.nc.toNat)
    {cl : CNF.Clause Nat} {rest : List UInt8} {j' : Nat}
    (hpc : parseClause h.d.mv.toNat (List.drop j cnfBytes) = some (cl, rest))
    (hj'_le : j' ≤ cnfBytes.length) (hdrop' : List.drop j' cnfBytes = rest)
    (hcl_pos : ∀ lit : Literal Nat, lit ∈ cl.literals → 1 ≤ lit.fst)
    (hpres : ParseClauseMinPres true h h')
    (hmcl : strict = true → h'.min_clr_len = h.min_clr_len)
    (hb' : ParseHdrBounds h')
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
      TumbleValsRel (parseBodyTum h) h.d.mv.toNat vs_post.frame_dec
        ((vext.set l 1#8).set (l ^^^ 1) 255#8) vs_post.values ∧
      TumbleUnusedZero (parseBodyTum h) h.d.mv.toNat h'.extend_len.toNat vs_post.values)
    (hunitff : ∀ (vext : List (BitVec 8)) (l : Nat),
      2 * h.d.mv.toNat ≤ vext.length → l < 2 * h.d.mv.toNat →
      TumbleValsRel (parseBodyTum h) h.d.mv.toNat vs.frame_dec vext vs.values →
      cl = CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l] → vext[l]?.getD 0#8 = 255#8 →
      False)
    (hgu23 : vs_post.glue_used[23]? = vs.glue_used[23]?) :
    ParseBodyLoopInv strict hp cnf_ptr cnfBytes origI0 h_init vs_init false false false (i + 1#64)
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
  have hti_m : TumbleInv (parseBodyTum h_init) h_init.d.mv.toNat h'.extend_len.toNat
      vs_post.frame_dec := by
    rw [← hmv_eq, ← htum_eq]; exact hti'
  have htc_m : TumbleCovers (parseBodyTum h_init) vs_post.frame_dec
      (shiftDownCnf (accCnf.add cl)) := by
    rw [← htum_eq]; exact htc'
  have hvb_m : CnfVarsLt h_init.d.mv.toNat (shiftDownCnf (accCnf.add cl)) := by
    rw [← hmv_eq]; exact hvb'
  have hsp_final : ParseSparseInvW (CNF.relabel (tumblePi (parseBodyTum h_init)
      vs_post.frame_dec) (shiftDownCnf (accCnf.add cl)))
      F_cur' h' vs_post := by
    rw [← htum_eq]; exact hsp'
  by_cases hut0 : UnitUnsatTrace h_init.d.mv.toNat (parseOrigVals h_init vs_init)
      (List.drop origI0 cnfBytes) h_init.d.nc.toNat
  · rcases st.unit_inv hut0 with ⟨_, _, _, hov_l, hrel, hunz, hut'⟩ | ⟨hu, _⟩
    · rw [hdiff] at hut'
      cases hut' with
      | @conflict _ _ l rest1 k1 hl_lt hpc1 hff _ =>
        rw [hpc0] at hpc1
        obtain ⟨hcl_eq, _⟩ := Prod.mk.inj (Option.some.inj hpc1)
        exact False.elim (hunitff origVals l
          (by rw [hmv_eq, hov_l]; exact Nat.le_refl _) (by rw [hmv_eq]; exact hl_lt)
          (by rw [hmv_eq, htum_eq]; exact hrel) hcl_eq hff)
      | @step _ _ l rest1 k1 hl_lt hpc1 h0 hut_next =>
        rw [hpc0] at hpc1
        obtain ⟨hcl_eq, hrest_eq⟩ := Prod.mk.inj (Option.some.inj hpc1)
        obtain ⟨hrel', hunz'⟩ := hunit0 origVals l (by rw [hmv_eq, hov_l]; exact Nat.le_refl _)
          (by rw [hmv_eq]; exact hl_lt) (by rw [hmv_eq, htum_eq]; exact hrel)
          (by rw [hmv_eq, htum_eq]; exact hunz) hcl_eq h0
        have hov'_l : ((origVals.set l 1#8).set (l ^^^ 1) 255#8).length =
            2 * h_init.d.mv.toNat := by simp [hov_l]
        refine ⟨accCnf.add cl, F_cur', j', (origVals.set l 1#8).set (l ^^^ 1) 255#8,
          { m6 := st.m6
            cfg := st.cfg.trans hpres.cfg
            bounds := parseHdrBounds_to_soft true hb'
            lens := hl'
            fuel := hpres.fuel.trans st.fuel
            probing := hpres.probing.trans st.probing
            min_clr_len := fun hs => (hmcl hs).trans (st.min_clr_len hs)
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
            tumble_inv := fun _ _ => hti_m
            tumble_covers := fun _ _ => htc_m
            vars_lt := fun _ _ => hvb_m
            sparse := fun _ _ => hsp_final
            entails := fun _ _ => by rw [← htum_eq]; exact hent'
            unsat_sound := fun hu => absurd hu Bool.false_ne_true
            unit_inv := fun _ => Or.inl ⟨rfl, rfl, rfl, hov'_l, by
              rw [← hmv_eq, ← htum_eq]; exact hrel', by
              rw [← hmv_eq, ← htum_eq]; exact hunz', by
              rw [hdrop', hrest_eq]; exact hut_next⟩
            gu23 := hgu23.trans st.gu23 }⟩
    · exact absurd hu Bool.false_ne_true
  · refine ⟨accCnf.add cl, F_cur', j', origVals,
      { m6 := st.m6
        cfg := st.cfg.trans hpres.cfg
        bounds := parseHdrBounds_to_soft true hb'
        lens := hl'
        fuel := hpres.fuel.trans st.fuel
        probing := hpres.probing.trans st.probing
        min_clr_len := fun hs => (hmcl hs).trans (st.min_clr_len hs)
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
        tumble_inv := fun _ _ => hti_m
        tumble_covers := fun _ _ => htc_m
        vars_lt := fun _ _ => hvb_m
        sparse := fun _ _ => hsp_final
        entails := fun _ _ => by rw [← htum_eq]; exact hent'
        unsat_sound := fun hu => absurd hu Bool.false_ne_true
        unit_inv := fun hut => absurd hut hut0
        gu23 := hgu23.trans st.gu23 }⟩

public theorem pb_parse_r1_no_unit_trace {strict : Bool} {hp cnf_ptr : BitVec 64}
    {cnfBytes : List UInt8} {origI0 : Nat} {h_init : FullHdr} {vs_init : ArrVals}
    {has_cl : Bool} {i : BitVec 64} {h h' : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {accCnf : CNF Nat} {F_cur : List (List Nat)} {j : Nat}
    {origVals : List (BitVec 8)}
    (hb_init : ParseHdrBounds h_init)
    (st : ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init false false has_cl i
      h ext vs accCnf F_cur j origVals)
    (hi_lt : i.toNat < h.d.nc.toNat)
    {cl : CNF.Clause Nat} {rest : List UInt8}
    (hpc : parseClause h.d.mv.toNat (List.drop j cnfBytes) = some (cl, rest))
    (hcond : has_cl = true ∨ h'.trail_end = h.trail_end)
    (hunit0 : ∀ (vext : List (BitVec 8)) (l : Nat),
      2 * h.d.mv.toNat ≤ vext.length → l < 2 * h.d.mv.toNat →
      TumbleValsRel (parseBodyTum h) h.d.mv.toNat vs.frame_dec vext vs.values →
      TumbleUnusedZero (parseBodyTum h) h.d.mv.toNat h.extend_len.toNat vs.values →
      cl = CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l] → vext[l]?.getD 0#8 = 0#8 →
      h'.trail_end.toNat = h.trail_end.toNat + 1)
    (hunitff : ∀ (vext : List (BitVec 8)) (l : Nat),
      2 * h.d.mv.toNat ≤ vext.length → l < 2 * h.d.mv.toNat →
      TumbleValsRel (parseBodyTum h) h.d.mv.toNat vs.frame_dec vext vs.values →
      cl = CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l] → vext[l]?.getD 0#8 = 255#8 →
      False) :
    UnitUnsatTrace h_init.d.mv.toNat (parseOrigVals h_init vs_init)
      (List.drop origI0 cnfBytes) h_init.d.nc.toNat → False := by
  intro hut0
  have hnc_eq : h.d.nc = h_init.d.nc := cfgEq_nc st.cfg
  have hmv_eq : h.d.mv = h_init.d.mv := cfgEq_mv st.cfg
  have htum_eq : parseBodyTum h = parseBodyTum h_init := parseBodyTum_congr_hdr st.cfg
  have hi_lt0 : i.toNat < h_init.d.nc.toNat := by rw [← hnc_eq]; exact hi_lt
  obtain ⟨_, _, hdiff⟩ := pb_i_add1 hb_init hi_lt0
  have hpc0 : parseClause h_init.d.mv.toNat (List.drop j cnfBytes) = some (cl, rest) := by
    rw [← hmv_eq]; exact hpc
  rcases st.unit_inv hut0 with ⟨_, _, hhc_f, hov_l, hrel, hunz, hut'⟩ | ⟨hu, _⟩
  · rw [hdiff] at hut'
    cases hut' with
    | @conflict _ _ l rest1 k1 hl_lt hpc1 hff _ =>
      rw [hpc0] at hpc1
      obtain ⟨hcl_eq, _⟩ := Prod.mk.inj (Option.some.inj hpc1)
      exact hunitff origVals l
        (by rw [hmv_eq, hov_l]; exact Nat.le_refl _) (by rw [hmv_eq]; exact hl_lt)
        (by rw [hmv_eq, htum_eq]; exact hrel) hcl_eq hff
    | @step _ _ l rest1 k1 hl_lt hpc1 h0 _ =>
      rw [hpc0] at hpc1
      obtain ⟨hcl_eq, _⟩ := Prod.mk.inj (Option.some.inj hpc1)
      have hte := hunit0 origVals l
        (by rw [hmv_eq, hov_l]; exact Nat.le_refl _) (by rw [hmv_eq]; exact hl_lt)
        (by rw [hmv_eq, htum_eq]; exact hrel) (by rw [hmv_eq, htum_eq]; exact hunz) hcl_eq h0
      rcases hcond with hhc_t | hte_eq
      · rw [hhc_f] at hhc_t; exact absurd hhc_t Bool.false_ne_true
      · rw [hte_eq] at hte; omega
  · exact absurd hu Bool.false_ne_true

public theorem pb_prop_step_common {strict : Bool} {hp cnf_ptr : BitVec 64}
    {cnfBytes : List UInt8} {origI0 : Nat} {h_init h h_pre : FullHdr} {vs_init vs vs_post : ArrVals}
    {has_cl : Bool} {i : BitVec 64} {ext ext' : List (BitVec 64)}
    {accCnf : CNF Nat} {F_cur F_cur' : List (List Nat)} {j : Nat} {origVals : List (BitVec 8)}
    (hb_init : ParseHdrBounds h_init)
    (st : ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init false false
      has_cl i h ext vs accCnf F_cur j origVals)
    (hi_lt : i.toNat < h.d.nc.toNat)
    {cl : CNF.Clause Nat} {rest : List UInt8} {j' : Nat}
    (hpc : parseClause h.d.mv.toNat (List.drop j cnfBytes) = some (cl, rest))
    (hj'_le : j' ≤ cnfBytes.length) (hdrop' : List.drop j' cnfBytes = rest)
    (hcl_pos : ∀ lit : Literal Nat, lit ∈ cl.literals → 1 ≤ lit.fst)
    (hpres : ParseClauseMinPres true h h_pre)
    (hmcl : strict = true → h_pre.min_clr_len = h.min_clr_len)
    (hcv_pre : h_pre.cur_vars.toNat =
      if h.d.mv.toNat < h.extend_cap.toNat then h_pre.extend_len.toNat else h.d.mv.toNat)
    (hdcur_pre : h_pre.d.cur = cnf_ptr + BitVec.ofNat 64 j')
    (hm6' : M6Geom hp ext')
    {unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom_bv' te' prop' st'
      qsi' qss' qf' ql' hl' : BitVec 64}
    {vals' phases' : List (BitVec 8)}
    {flags' lvl' rsns' trl' tp' wvec' arena' wstk' wsort' delayed'
      qp' qn' qs' hp' ps' gu' : List (BitVec 32)}
    {sc' : List (BitVec 64)}
    (hb_pr : ParseHdrBounds
      (propSearchHdr h_pre unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom_bv' te' prop' st'
        qsi' qss' qf' ql' hl'))
    (hl_pr : ArrLensOk
      (propSearchHdr h_pre unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom_bv' te' prop' st'
        qsi' qss' qf' ql' hl')
      parseArrs
      (propSearchVs vs_post vals' phases' flags' lvl' rsns'
        trl' tp' wvec' arena' wstk' wsort' delayed' qp' qn' qs' hp' ps' gu' sc'))
    (hcw_pr : CoreWitnessInv
      (CNF.relabel (tumblePi (parseBodyTum h) vs_post.frame_dec) (shiftDownCnf (accCnf.add cl)))
      F_cur'
      (propSearchHdr h_pre unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom_bv' te' prop' st'
        qsi' qss' qf' ql' hl')
      (propSearchVs vs_post vals' phases' flags' lvl' rsns'
        trl' tp' wvec' arena' wstk' wsort' delayed' qp' qn' qs' hp' ps' gu' sc'))
    (hwat_pr : DenseWatchLargeOk
      (propSearchHdr h_pre unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom_bv' te' prop' st'
        qsi' qss' qf' ql' hl')
      (propSearchVs vs_post vals' phases' flags' lvl' rsns'
        trl' tp' wvec' arena' wstk' wsort' delayed' qp' qn' qs' hp' ps' gu' sc'))
    (hperm : ArenaPermEq h_pre.arena_len.toNat vs_post.arena arena')
    (hsp_pre : ParseSparseInvW
      (CNF.relabel (tumblePi (parseBodyTum h) vs_post.frame_dec) (shiftDownCnf (accCnf.add cl)))
      F_cur' h_pre vs_post)
    (hent_pre : (CNF.relabel (tumblePi (parseBodyTum h) vs_post.frame_dec)
      (shiftDownCnf (accCnf.add cl))).Entails (cnfOfClauses F_cur'))
    (hti_pre : TumbleInv (parseBodyTum h) h.d.mv.toNat h_pre.extend_len.toNat vs_post.frame_dec)
    (htc_pre : TumbleCovers (parseBodyTum h) vs_post.frame_dec (shiftDownCnf (accCnf.add cl)))
    (hvb_pre : CnfVarsLt h.d.mv.toNat (shiftDownCnf (accCnf.add cl)))
    (hno_ut : UnitUnsatTrace h_init.d.mv.toNat (parseOrigVals h_init vs_init)
      (List.drop origI0 cnfBytes) h_init.d.nc.toNat → False)
    (unsat' oom_b' : Bool)
    (hoom_f : oom_b' = false → oom_bv' = 0#64)
    (huns_no_oom : unsat' = true → oom_b' = false)
    (huns_sat : unsat' = true →
      (CNF.relabel (tumblePi (parseBodyTum h) vs_post.frame_dec)
        (shiftDownCnf (accCnf.add cl))).Unsat)
    (hgu23 : gu'[23]? = vs.glue_used[23]?) :
    let h_pr :=
      propSearchHdr h_pre unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom_bv' te' prop' st'
        qsi' qss' qf' ql' hl'
    let h_f := h_pr.set_fuel h_pre.fuel
    let vs_pr := propSearchVs vs_post vals' phases' flags'
      lvl' rsns' trl' tp' wvec' arena' wstk' wsort' delayed' qp' qn' qs' hp' ps' gu' sc'
    ParseBodyLoopInv strict hp cnf_ptr cnfBytes origI0 h_init vs_init unsat' oom_b' true (i + 1#64)
      h_f ext' vs_pr := by
  intro h_pr h_f vs_pr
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
  have hsp_pr := parseSparseInvW_of_propSearch hsp_pre hcw_pr hwat_pr hperm
  have hsp_f := parseSparseInvW_set_fuel hsp_pr h_pre.fuel
  have hfd_eq : vs_pr.frame_dec = vs_post.frame_dec := rfl
  have hcfg_f : h_init.CfgEq h_f := st.cfg.trans hpres.cfg
  refine ⟨accCnf.add cl, F_cur', j', origVals,
    { m6 := hm6'
      cfg := hcfg_f
      bounds := parseHdrBounds_to_soft _ (parseHdrBounds_set_fuel hb_pr _)
      lens := arrLensOk_congr_hdr (h := h_pr) (h' := h_f) rfl hl_pr
      fuel := by change h_pre.fuel = h_init.fuel; exact hpres.fuel.trans st.fuel
      probing := hpres.probing.trans st.probing
      min_clr_len := fun hs => by
        change h_pre.min_clr_len = h_init.min_clr_len
        exact (hmcl hs).trans (st.min_clr_len hs)
      cur_level := (hpres.cur_level rfl).trans st.cur_level
      dense_mode := fun _ _ => hsp_pre.dense_zero
      i_le := hi_le'
      cur_vars_eq := by
        change h_pre.cur_vars.toNat =
          if h_init.d.mv.toNat < h_init.extend_cap.toNat then h_pre.extend_len.toNat
          else h_init.d.mv.toNat
        rw [← hmv_eq, ← hec_eq]; exact hcv_pre
      oom_false := fun hof => by change oom_bv' = 0#64; exact hoom_f hof
      unsat_no_oom := huns_no_oom
      j_le := hj'_le
      d_cur := hdcur_pre
      parse_prefix := fun _ => hpref
      vars_pos := fun _ _ => hpos'
      tumble_inv := fun _ _ => by rw [hfd_eq, ← hmv_eq, ← htum_eq]; exact hti_pre
      tumble_covers := fun _ _ => by rw [hfd_eq, ← htum_eq]; exact htc_pre
      vars_lt := fun _ _ => by rw [← hmv_eq]; exact hvb_pre
      sparse := fun _ _ => by rw [hfd_eq, ← htum_eq]; exact hsp_f
      entails := fun _ _ => by rw [hfd_eq, ← htum_eq]; exact hent_pre
      unsat_sound := fun hu =>
        shiftDownCnf_unsat hpos' (cnf_unsat_of_relabel_tumble hti_pre htc_pre hvb_pre (huns_sat hu))
      unit_inv := fun hut => absurd hut hno_ut
      gu23 := hgu23.trans st.gu23 }⟩

public theorem pb_eof_oom_exit {strict : Bool} {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {origI0 : Nat} {h_init : FullHdr} {vs_init : ArrVals}
    {unsat has_cl : Bool} {i : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : ParseBodyLoopInv strict hp cnf_ptr cnfBytes origI0 h_init vs_init unsat true
      has_cl i h ext vs) :
    ParseBodyRes strict hp cnfBytes origI0 h_init vs_init 0#64 h ext vs := by
  obtain ⟨accCnf, F_cur, j, origVals, st⟩ := hinv
  refine pb_mk_post_zero st.m6 st.cfg (by simpa using st.bounds) st.lens st.fuel st.probing
    st.min_clr_len (fun hut => ?_) st.gu23
  rcases st.unit_inv hut with ⟨_, hoom, _⟩ | ⟨_, hoom, _⟩
  · exact absurd hoom Bool.false_ne_true.symm
  · exact absurd hoom Bool.false_ne_true.symm

public theorem pb_eof_ws_err_exit {strict : Bool} {hp cend cnf_ptr : BitVec 64}
    {cnfBytes : List UInt8} {origI0 : Nat} {h_init : FullHdr} {vs_init : ArrVals}
    {unsat has_cl : Bool} {i : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {accCnf : CNF Nat} {F_cur : List (List Nat)} {j : Nat} {origVals : List (BitVec 8)}
    (st : ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init unsat false has_cl i
      h ext vs accCnf F_cur j origVals)
    (hi_ge : ¬ i.toNat < h.d.nc.toNat)
    (hcend : cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length)
    {j' : Nat} (hj' : j' ≤ cnfBytes.length)
    (hdrop' : List.drop j' cnfBytes = skipWsComments (List.drop j cnfBytes))
    (hne : cnf_ptr + BitVec.ofNat 64 j' ≠ cend) :
    let h' := h.set_d
      { mv := h.d.mv, nc := h.d.nc, cur := cnf_ptr + BitVec.ofNat 64 j', val := h.d.val }
    ParseBodyRes strict hp cnfBytes origI0 h_init vs_init 0#64 h' ext vs := by
  intro h'
  have hnc_eq : h.d.nc = h_init.d.nc := cfgEq_nc st.cfg
  have hdiff : h_init.d.nc.toNat - i.toNat = 0 := by
    have := st.i_le; rw [← hnc_eq] at this ⊢; omega
  refine pb_mk_post_zero st.m6 st.cfg
    (parseHdrSoftBounds_weaken (fun hs => by simp [hs])
      (parseHdrSoftBounds_set_d_cur_val st.bounds _ _))
    (arrLensOk_congr_hdr (h := h) (h' := h') rfl st.lens) st.fuel st.probing st.min_clr_len
    (fun hut => ?_) st.gu23
  rcases st.unit_inv hut with ⟨_, _, _, _, _, _, hut'⟩ | ⟨_, _, cnf_t, htail⟩
  · rw [hdiff] at hut'; cases hut'
  · rw [hdiff] at htail
    have hemp := parseClauses_zero_skipEmpty ⟨cnf_t, htail⟩
    have hj_len := skipWsComments_drop_eq_len hj' hdrop' hemp
    apply hne
    rw [hj_len, ← hcend]

public theorem pb_eof_tumble_pre {strict : Bool} {hp cend cnf_ptr : BitVec 64}
    {cnfBytes : List UInt8} {origI0 : Nat} {h_init : FullHdr} {ext_init : List (BitVec 64)}
    {vs_init : ArrVals}
    {unsat has_cl : Bool} {i : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {accCnf : CNF Nat} {F_cur : List (List Nat)} {j : Nat} {origVals : List (BitVec 8)}
    (hpre : ParseBodyPre hp cend cnf_ptr cnfBytes origI0 h_init ext_init vs_init)
    (st : ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init unsat false has_cl i
      h ext vs accCnf F_cur j origVals)
    (hi_ge : ¬ i.toNat < h.d.nc.toNat)
    {j' : Nat} (hj' : j' ≤ cnfBytes.length)
    (hdrop' : List.drop j' cnfBytes = skipWsComments (List.drop j cnfBytes))
    (heq_cend : cnf_ptr + BitVec.ofNat 64 j' = cend) :
    let h1 := h.set_d
      { mv := h.d.mv, nc := h.d.nc, cur := cnf_ptr + BitVec.ofNat 64 j', val := h.d.val }
    ParseHdrSoftBounds false h1 ∧ ArrLensOk h1 tumbleFinishArrs vs ∧
    parseDimacs cnfBytes = some accCnf ∧
    (unsat = false → ParseSparseInvW (shiftDownCnf accCnf) F_cur h1 vs) ∧
    (unsat = false → UnitUnsatTrace h_init.d.mv.toNat (parseOrigVals h_init vs_init)
      (List.drop origI0 cnfBytes) h_init.d.nc.toNat → False) := by
  intro h1
  have hnc_eq : h.d.nc = h_init.d.nc := cfgEq_nc st.cfg
  have hmv_eq : h.d.mv = h_init.d.mv := cfgEq_mv st.cfg
  have hdiff : h_init.d.nc.toNat - i.toNat = 0 := by
    have := st.i_le; rw [← hnc_eq] at this ⊢; omega
  have hj_len : j' = cnfBytes.length :=
    (bv64_add_ofNat_eq_iff hj' (Nat.le_refl _) hpre.cnf_fit).mp (heq_cend.trans hpre.cend_eq)
  have hemp : (skipWsComments (List.drop j cnfBytes)).isEmpty = true := by
    rw [← hdrop', hj_len, List.drop_length, List.isEmpty_nil]
  have hdim : parseDimacs cnfBytes = some accCnf := by
    unfold parseDimacs
    rw [hpre.header_ok]
    dsimp only [bind, Option.bind]
    rw [st.parse_prefix rfl, hdiff]
    exact parseClauses_zero_of_skipEmpty hemp
  have hb1 : ParseHdrSoftBounds false h1 :=
    parseHdrSoftBounds_weaken (fun h => absurd h Bool.false_ne_true)
      (parseHdrSoftBounds_set_d_cur_val st.bounds _ _)
  have hl1 : ArrLensOk h1 tumbleFinishArrs vs := fun a ha =>
    arrLensOk_congr_hdr (h := h) (h' := h1) rfl st.lens a (tumbleFinishArrs_sub_parse ha)
  refine ⟨hb1, hl1, hdim, ?_, ?_⟩
  · intro hf
    have hsp1 : ParseSparseInvW (CNF.relabel (tumblePi (parseBodyTum h_init) vs.frame_dec)
        (shiftDownCnf accCnf)) F_cur h1 vs := by
      simpa only [h1] using parseSparseInvW_with_d_cur_val (st.sparse hf rfl) _ _
    have hti1 : TumbleInv (parseBodyTum h_init) h1.d.mv.toNat h1.extend_len.toNat vs.frame_dec := by
      change TumbleInv (parseBodyTum h_init) h.d.mv.toNat h.extend_len.toNat vs.frame_dec
      rw [hmv_eq]; exact st.tumble_inv hf rfl
    have htc1 : TumbleCovers (parseBodyTum h_init) vs.frame_dec (shiftDownCnf accCnf) :=
      st.tumble_covers hf rfl
    have hvb1 : CnfVarsLt h1.d.mv.toNat (shiftDownCnf accCnf) := by
      change CnfVarsLt h.d.mv.toNat (shiftDownCnf accCnf)
      rw [hmv_eq]; exact st.vars_lt hf rfl
    have htum_eq : parseBodyTum h1 = parseBodyTum h_init := parseBodyTum_congr_hdr st.cfg
    rw [← htum_eq] at hsp1 hti1 htc1
    exact parseSparseInvW_relabel_back hti1 htc1 hvb1 hsp1
  · intro hf hut
    rcases st.unit_inv hut with ⟨_, _, _, _, _, _, hut'⟩ | ⟨hu, _⟩
    · rw [hdiff] at hut'; cases hut'
    · rw [hf] at hu; exact absurd hu Bool.false_ne_true

public theorem pb_eof_unsat_exit {strict : Bool} {hp cnf_ptr : BitVec 64}
    {cnfBytes : List UInt8}
    {origI0 : Nat} {h_init h : FullHdr} {vs_init vs1 : ArrVals}
    {has_cl : Bool} {i : BitVec 64} {ext : List (BitVec 64)}
    {accCnf : CNF Nat} {F_cur : List (List Nat)} {j : Nat} {origVals : List (BitVec 8)}
    (st : ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init true false has_cl i h
      ext vs1 accCnf F_cur j origVals)
    (cur' : BitVec 64)
    (hdim : parseDimacs cnfBytes = some accCnf)
    {elen' : BitVec 64} (helen' : strict = true → elen'.toNat ≤ h.extend_cap.toNat)
    {vs_tf : ArrVals}
    (hl_tf : ArrLensOk
      ((h.set_d { mv := h.d.mv, nc := h.d.nc, cur := cur', val := h.d.val }).set_extend_len elen')
      parseArrs vs_tf)
    (hntf : ∀ a, a ∈ parseArrs → a ∉ tumbleFinishArrs → vs_tf a = vs1 a) :
    let h1 := h.set_d { mv := h.d.mv, nc := h.d.nc, cur := cur', val := h.d.val }
    ParseBodyRes strict hp cnfBytes origI0 h_init vs_init 20#64 (h1.set_extend_len elen') ext
      vs_tf := by
  intro h1
  have hb1 : ParseHdrSoftBounds strict h1 := parseHdrSoftBounds_set_d_cur_val st.bounds _ _
  have helen1 : strict = true → elen'.toNat ≤ h1.extend_cap.toNat := helen'
  exact
    { m6 := st.m6
      cfg := st.cfg
      bounds := parseHdrSoftBounds_set_extend_len hb1 helen1
      lens := hl_tf
      fuel := st.fuel
      probing := st.probing
      min_clr_len := st.min_clr_len
      ret_cases := Or.inr (Or.inr rfl)
      oom_ok := fun _ => st.oom_false rfl
      r20_unsat := fun _ => ⟨accCnf, hdim, st.unsat_sound rfl⟩
      r1_inv := fun hne => absurd hne (by decide)
      unit_trace := fun _ => rfl
      glue_used23_eq := by
        have hgu := hntf .glue_used (by decide) (by decide)
        change vs_tf.glue_used = vs1.glue_used at hgu
        rw [hgu]; exact st.gu23 }

public theorem pb_eof_sat_exit {strict : Bool} {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {origI0 : Nat} {h_init h : FullHdr} {vs_init vs1 : ArrVals}
    {has_cl : Bool} {i : BitVec 64} {ext : List (BitVec 64)}
    {accCnf : CNF Nat} {F_cur : List (List Nat)} {j : Nat} {origVals : List (BitVec 8)}
    (st : ParseBodyLoopState strict hp cnf_ptr cnfBytes origI0 h_init vs_init false false
      has_cl i h ext vs1 accCnf F_cur j origVals)
    (cur' : BitVec 64)
    (hdim : parseDimacs cnfBytes = some accCnf)
    {elen' : BitVec 64} (helen' : elen'.toNat ≤ h.extend_cap.toNat)
    {vs_tf : ArrVals}
    (hl_tf : ArrLensOk
      ((h.set_d { mv := h.d.mv, nc := h.d.nc, cur := cur', val := h.d.val }).set_extend_len elen')
      parseArrs vs_tf)
    (hntf : ∀ a, a ∈ parseArrs → a ∉ tumbleFinishArrs → vs_tf a = vs1 a)
    {wlen' : BitVec 64} {wvec' wstk' wsort' : List (BitVec 32)}
    (hwl' : wlen'.toNat ≤
      ((h.set_d { mv := h.d.mv, nc := h.d.nc, cur := cur', val := h.d.val }).set_extend_len
        elen').wcap.toNat)
    (hwv' : wvec'.length = 4 *
      ((h.set_d { mv := h.d.mv, nc := h.d.nc, cur := cur', val := h.d.val }).set_extend_len
        elen').max_vars.toNat)
    (hws' : wstk'.length =
      ((h.set_d { mv := h.d.mv, nc := h.d.nc, cur := cur', val := h.d.val }).set_extend_len
        elen').wcap.toNat)
    (hwso' : wsort'.length = 2 *
      ((h.set_d { mv := h.d.mv, nc := h.d.nc, cur := cur', val := h.d.val }).set_extend_len
        elen').max_vars.toNat)
    (hlay' : WatchStackLayout
      ((h.set_d { mv := h.d.mv, nc := h.d.nc, cur := cur', val := h.d.val }).set_extend_len
        elen').cur_vars.toNat wlen'.toNat wvec' wstk')
    (hpres_w : ∀ l < 2 *
      ((h.set_d { mv := h.d.mv, nc := h.d.nc, cur := cur', val := h.d.val }).set_extend_len
        elen').cur_vars.toNat,
      watchSize wvec' l = watchSize vs_tf.watch_vec l ∧
      ∀ k < watchSize vs_tf.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs_tf.watch_stk[watchOff vs_tf.watch_vec l + k]?)
    (hno_ut : UnitUnsatTrace h_init.d.mv.toNat (parseOrigVals h_init vs_init)
      (List.drop origI0 cnfBytes) h_init.d.nc.toNat → False) :
    let h1 := h.set_d { mv := h.d.mv, nc := h.d.nc, cur := cur', val := h.d.val }
    let h2 := h1.set_extend_len elen'
    let h3 := (h2.set_wlen wlen').set_wusable 0#64
    let vs3 := { vs_tf with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
    ParseBodyRes strict hp cnfBytes origI0 h_init vs_init 1#64 h3 ext vs3 := by
  intro h1 h2 h3 vs3
  have hb1 : ParseHdrBounds h1 :=
    parseHdrBounds_set_d_cur_val (parseHdrSoftBounds_to_bounds st.bounds) _ _
  have helen1 : elen'.toNat ≤ h1.extend_cap.toNat := helen'
  have hb2 : ParseHdrBounds h2 := parseHdrBounds_set_extend_len hb1 helen1
  have hmv_eq : h.d.mv = h_init.d.mv := cfgEq_mv st.cfg
  have hsp1_raw : ParseSparseInvW (CNF.relabel (tumblePi (parseBodyTum h_init) vs1.frame_dec)
      (shiftDownCnf accCnf)) F_cur h1 vs1 := by
    simpa only [h1] using parseSparseInvW_with_d_cur_val (st.sparse rfl rfl) _ _
  have hti1 : TumbleInv (parseBodyTum h_init) h1.d.mv.toNat h1.extend_len.toNat vs1.frame_dec := by
    change TumbleInv (parseBodyTum h_init) h.d.mv.toNat h.extend_len.toNat vs1.frame_dec
    rw [hmv_eq]; exact st.tumble_inv rfl rfl
  have htc1 : TumbleCovers (parseBodyTum h_init) vs1.frame_dec (shiftDownCnf accCnf) :=
    st.tumble_covers rfl rfl
  have hvb1 : CnfVarsLt h1.d.mv.toNat (shiftDownCnf accCnf) := by
    change CnfVarsLt h.d.mv.toNat (shiftDownCnf accCnf)
    rw [hmv_eq]; exact st.vars_lt rfl rfl
  have htum_eq : parseBodyTum h1 = parseBodyTum h_init := parseBodyTum_congr_hdr st.cfg
  have hsp1 : ParseSparseInvW (shiftDownCnf accCnf) F_cur h1 vs1 := by
    rw [← htum_eq] at hsp1_raw hti1 htc1
    exact parseSparseInvW_relabel_back hti1 htc1 hvb1 hsp1_raw
  have hsp2 : ParseSparseInvW (shiftDownCnf accCnf) F_cur h2
      { vs1 with frame_dec := vs_tf.frame_dec, extend_stk := vs_tf.extend_stk } :=
    parseSparseInvW_with_tumble_finish hsp1 helen1
  have hsp2' : ParseSparseInvW (shiftDownCnf accCnf) F_cur h2 vs_tf :=
    parseSparseInvW_congr_not_tf hsp2 hntf
  obtain ⟨hb3, hl3, hsp3⟩ :=
    parseSparseInvW_defrag hb2 hl_tf hsp2' hwl' hwv' hws' hwso' hlay' hpres_w
  exact
    { m6 := st.m6
      cfg := st.cfg
      bounds := parseHdrBounds_to_soft _ hb3
      lens := hl3
      fuel := st.fuel
      probing := st.probing
      min_clr_len := st.min_clr_len
      ret_cases := Or.inr (Or.inl rfl)
      oom_ok := fun _ => st.oom_false rfl
      r20_unsat := fun h20 => absurd h20 (by decide)
      r1_inv := fun _ => ⟨accCnf, hdim, ⟨F_cur, hsp3⟩, st.cur_level⟩
      unit_trace := fun hut => False.elim (hno_ut hut)
      glue_used23_eq := by
        have hgu := hntf .glue_used (by decide) (by decide)
        change vs_tf.glue_used = vs1.glue_used at hgu
        change vs_tf.glue_used[23]? = vs_init.glue_used[23]?
        rw [hgu]; exact st.gu23 }

end LeanQbe.T.Examples.Kissat.Proofs.Parse
