/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_definition_dir
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_gates_dir
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Proof of `kissat_find_gates_dir` (`Proofs.Definition.kissat_find_gates_dir`)

Proves `kissat_find_gates_dir_wp` against `Spec.Definition.findGatesDirSpec` using the V2 M8 BVE
callee contracts (`findEquivGateDirM8SpecWith`, `findAndGateM8BveSpecWith`,
`findIteGateSideM8SpecWith`) and `findDefinitionDirSpec`.

Zero `Proof.*` imports, zero `FullMem`, zero `public section`, `set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private structure FgdInv (Fg : List (List Nat)) (hp : BitVec 64) (v np nn : BitVec 32)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (h : FullHdr) (vs : ArrVals) (m : Mem 64) : Prop where
  ext : DefGatesM8Ext Fg np.toNat nn.toNat vs0.scratch_buf (h0, vs0) (h, vs)
  bounds : DefGatesM8Bounds h
  lens : DefArrLensOk h defGatesM8Arrs vs
  vals : DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vs.values
  lm : LitMarkClear vs.lit_mark
  tmk : TmkZeroArr vs.tarjan_mark h0.cur_vars.toNat
  lay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk
  heap : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat
  pres : ∀ i < m8PosMask, vs.scratch_buf[i]? = vs0.scratch_buf[i]?
  pos : ∀ i < np.toNat, DefEntryOk Fg vs.arena h.cur_vars.toNat (2 * v.toNat)
    (vs.scratch_buf[i]?.getD 0#32)
  neg : ∀ j < nn.toNat, DefEntryOk Fg vs.arena h.cur_vars.toNat (2 * v.toNat + 1)
    (vs.scratch_buf[m8NegOff + j]?.getD 0#32)
  disj : DefNonBinDisjoint vs.scratch_buf vs.arena np.toNat nn.toNat
  cv_eq : h.cur_vars = h0.cur_vars
  mem : (Eq (h.At hp) ⋆ ArrSet h defGatesM8Arrs vs ⋆ R) m

private theorem fgd_exit {Fg : List (List Nat)} {hp : BitVec 64} {v np nn : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hnp : np.toNat ≤ m8NegOff) (hnn : nn.toNat ≤ m8NegOff)
    (inv : FgdInv Fg hp v np nn h0 vs0 R h vs m)
    (hQ : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DefGatesM8Ext Fg np.toNat nn.toNat vs0.scratch_buf (h0, vs0) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs0.scratch_buf[m8NegOff + j]?) →
      (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' defGatesM8Arrs vs' ⋆ R) m' → Q () m') :
    Q () m :=
  hQ h vs m inv.ext inv.tmk
    (fun i hi => inv.pres i (by unfold m8PosMask m8NegOff at *; omega))
    (fun j hj => inv.pres (m8NegOff + j) (by unfold m8PosMask m8NegOff at *; omega))
    inv.heap inv.mem

private theorem defUnitStep_pres_gatesM8NonUnit {F : List (List Nat)}
    {st1 st2 : FullHdr × ArrVals} (hstep : DefUnitStep F false st1 st2) :
    ∀ a ∈ gatesM8NonUnitArrs, st2.2 a = st1.2 a := by
  intro a ha
  cases hstep with
  | assignL0 =>
    dsimp only
    cases a <;> first | rfl | exact absurd ha (by decide)
  | setInconsistent => rfl
  | workScr =>
    dsimp only
    cases a <;> first | rfl | exact absurd ha (by decide)
  | litMarkScr _ _ hallow => exact Bool.noConfusion hallow

private theorem defUnitExt_pres_gatesM8NonUnit {F : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} (hext : DefUnitExt F false (h, vs) (h', vs')) :
    ArrSet h' gatesM8NonUnitArrs vs' = ArrSet h gatesM8NonUnitArrs vs := by
  have hc := (defUnitExt_pres_core hext).1
  have hvals : ∀ a ∈ gatesM8NonUnitArrs, vs' a = vs a := by
    suffices ∀ st1 st2, DefUnitExt F false st1 st2 →
        ∀ a ∈ gatesM8NonUnitArrs, st2.2 a = st1.2 a from this (h, vs) (h', vs') hext
    intro st1 st2 hrel
    induction hrel with
    | refl => exact fun _ _ => rfl
    | tail _ hstep ih =>
      intro a ha
      exact (defUnitStep_pres_gatesM8NonUnit hstep a ha).trans (ih a ha)
  exact (ArrSet.congr_hdr (h := h) (h' := h') hc).symm ▸ ArrSet.congr_vals hvals

private theorem defGateClausesMarkedGarb_mono {P Q : Nat → Prop} {ar ar' : List (BitVec 32)}
    (h : GateClausesMarkedGarb P ar ar') (hPQ : ∀ i, P i → Q i) :
    GateClausesMarkedGarb Q ar ar' :=
  ⟨h.1, fun i hi => match h.2 i hi with
    | Or.inl heq => Or.inl heq
    | Or.inr ⟨hP, heq⟩ => Or.inr ⟨hPQ i hP, heq⟩⟩

private theorem fgd_pres_disj_scr {scr0 scr1 ar : List (BitVec 32)} {np nn : Nat}
    (hnp : np ≤ m8NegOff) (hnn : nn ≤ m8NegOff)
    (hpres : ∀ i < m8PosMask, scr1[i]? = scr0[i]?)
    (hdisj : DefNonBinDisjoint scr0 ar np nn) :
    DefNonBinDisjoint scr1 ar np nn := by
  intro cr hcr
  have hcr0 : ScrMaskNonBinBoth scr0 np nn cr :=
    scrMaskNonBinBoth_of_pres hpres hnp hnn hcr
  obtain ⟨h2, hk⟩ := hdisj cr hcr0
  refine ⟨fun hm => h2 (scrMaskNonBinBoth_of_pres hpres hnp hnn hm),
    fun k hk_lt hm => hk k hk_lt (scrMaskNonBinBoth_of_pres hpres hnp hnn hm)⟩

private theorem fgd_step_bveAnd_wp {Γ : Env} {Q : Post []} {X : XPost}
    {Fg : List (List Nat)} {hp : BitVec 64} {v np nn lit ln on_ : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont []}
    (hAnd : Γ.Has "kissat_find_and_gate" (findAndGateM8BveSpecWith defGatesEmpFrame))
    (hnp : np.toNat ≤ m8NegOff) (hnn : nn.toNat ≤ m8NegOff)
    (inv : FgdInv Fg hp v np nn h0 vs0 R h vs m)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hln : ln.toNat ≤ gatesM8.half) (hon : on_.toNat ≤ gatesM8.half)
    (hlit_off : let lo := if (lit &&& 1#32) ≠ 0#32 then gatesM8.half else 0
      (lo = 0 ∧ ln.toNat ≤ np.toNat ∧ np.toNat ≤ m8NegOff) ∨
      (lo = m8NegOff ∧ ln.toNat ≤ nn.toNat ∧ nn.toNat ≤ m8NegOff))
    (hl_ok : let lo := if (lit &&& 1#32) ≠ 0#32 then gatesM8.half else 0
      ∀ i < ln.toNat, GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[lo + i]?.getD 0#32))
    (ho_ok : let oo := if (lit &&& 1#32) ≠ 0#32 then 0 else gatesM8.half
      ∀ j < on_.toNat, GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[oo + j]?.getD 0#32))
    (hCont : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      FgdInv Fg hp v np nn h0 vs0 R h' vs' m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32]) (bs := [.bool])
      "kissat_find_and_gate" (Arg.var hp, Arg.var lit, Arg.var ln, Arg.var on_, ()) k) m := by
  refine wp_call_of_spec _ _ (hAnd _ _ _ X ?_)
  dsimp only [findAndGateM8BveSpecWith, vals, Arg.val]
  have hmem0 := inv.mem
  rw [arrSet_carve_gatesM8_bveAnd] at hmem0
  refine ⟨h, vs, ArrSet h gatesM8NonBveAndArrs vs ⋆ R, inv.bounds,
    defArrLensOk_sub bveGateM8Arrs_sub_gatesM8 inv.lens, inv.lm, inv.lay,
    hlit, hln, hon, hl_ok, ho_ok, inv.heap,
    by unfold defGatesEmpFrame; framecalc using hmem0, ?_⟩
  intro ok h' vs' m' hrel_h hlen' hv' hwv' hws' hqs' hsc' hlm' hfl' hgarb'
    hscr_len' hscr_fr' hhi' hm'
  rcases hrel_h with ⟨ag, ni, nr, rfl⟩
  let h' := (((h.set_arena_garbage ag).set_num_irred ni).set_num_redundant nr)
  let vs_n : ArrVals :=
    { vs with
      lit_mark := vs'.lit_mark
      flags := vs'.flags
      arena := vs'.arena
      work_stk1 := vs'.work_stk1
      sim_sig := vs'.sim_sig
      scratch_buf := vs'.scratch_buf }
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := inv.lens .scratch_buf (by decide)
  have hhidx_eq : bveHeapIdx h = 4133 := bveHeapIdx_m8_eq inv.bounds.m8_cap
  have hpres_n_lo : ∀ i < m8PosMask, vs'.scratch_buf[i]? = vs.scratch_buf[i]? := fun i hi =>
    hscr_fr' i (by rw [hscr_len]; have := inv.bounds.m8_cap
                   change m8MinCap ≤ h.scratch_cap.toNat at this
                   have hm8 : 16384 ≤ h.scratch_cap.toNat := this
                   have hm8p : m8PosMask = 4002 := rfl; omega)
      (Or.inl (by have hwin : gatesM8.winLo = 4002 := rfl
                  have hm8p : m8PosMask = 4002 := rfl; omega))
  have hpres_n0 : ∀ i < m8PosMask, vs_n.scratch_buf[i]? = vs0.scratch_buf[i]? := fun i hi =>
    (hpres_n_lo i hi).trans (inv.pres i hi)
  have hgarb_m : GateClausesMarkedGarb (ScrMaskNonBinBoth vs.scratch_buf np.toNat nn.toNat)
      vs.arena vs'.arena :=
    defGateClausesMarkedGarb_mono hgarb' (fun _ hcr => scrMaskNonBinAt_of_pres hlit_off
      (fun _ _ => rfl) hcr)
  have hgarb_0 : GateClausesMarkedGarb (ScrMaskNonBinBoth vs0.scratch_buf np.toNat nn.toNat)
      vs.arena vs'.arena :=
    defGateClausesMarkedGarb_mono hgarb_m (fun _ hcr =>
      scrMaskNonBinBoth_of_pres inv.pres hnp hnn hcr)
  have hlen_n : DefArrLensOk h' defGatesM8Arrs vs_n := by
    intro a ha
    cases a with
    | lit_mark => exact hlen' .lit_mark (by decide)
    | flags => exact hlen' .flags (by decide)
    | arena => exact hlen' .arena (by decide)
    | work_stk1 => exact hlen' .work_stk1 (by decide)
    | sim_sig => exact hlen' .sim_sig (by decide)
    | scratch_buf => exact hlen' .scratch_buf (by decide)
    | _ => exact inv.lens _ ha
  have hstep : DefGatesM8Step Fg np.toNat nn.toNat vs0.scratch_buf (h, vs) (h', vs_n) := by
    refine DefGatesM8Step.bveElim ⟨ag, ni, nr, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl ?_ hlm' hfl' hgarb_0 ?_ ?_ hscr_len' ?_ ?_ ?_
    · exact (hlen' .lit_mark (by decide)).trans (inv.lens .lit_mark (by decide)).symm
    · exact hlen' .work_stk1 (by decide)
    · exact hlen' .sim_sig (by decide)
    · intro i hi
      exact hpres_n0 i (by unfold m8PosMask m8NegOff at *; omega)
    · intro j hj
      exact hpres_n0 (m8NegOff + j) (by unfold m8PosMask m8NegOff at *; omega)
    · exact hhi'
  have hpos_n : ∀ i < np.toNat, DefEntryOk Fg vs_n.arena h'.cur_vars.toNat (2 * v.toNat)
      (vs_n.scratch_buf[i]?.getD 0#32) := fun i hi => by
    have hpeq : vs_n.scratch_buf[i]? = vs.scratch_buf[i]? :=
      hpres_n_lo i (by unfold m8PosMask m8NegOff at *; omega)
    change DefEntryOk Fg vs'.arena h.cur_vars.toNat (2 * v.toNat) (vs'.scratch_buf[i]?.getD 0#32)
    rw [hpeq]
    refine defEntryOk_of_garb inv.disj hgarb_m ?_ (inv.pos i hi)
    intro hnb; exact Or.inl ⟨i, hi, by simpa using hnb, by simp⟩
  have hneg_n : ∀ j < nn.toNat, DefEntryOk Fg vs_n.arena h'.cur_vars.toNat (2 * v.toNat + 1)
      (vs_n.scratch_buf[m8NegOff + j]?.getD 0#32) := fun j hj => by
    have hneq : vs_n.scratch_buf[m8NegOff + j]? = vs.scratch_buf[m8NegOff + j]? :=
      hpres_n_lo (m8NegOff + j) (by unfold m8PosMask m8NegOff at *; omega)
    change DefEntryOk Fg vs'.arena h.cur_vars.toNat (2 * v.toNat + 1)
      (vs'.scratch_buf[m8NegOff + j]?.getD 0#32)
    rw [hneq]
    refine defEntryOk_of_garb inv.disj hgarb_m ?_ (inv.neg j hj)
    intro hnb
    exact Or.inr ⟨j, hj, by simpa [gatesM8, m8NegOff] using hnb, by simp [gatesM8, m8NegOff]⟩
  have hdisj_n : DefNonBinDisjoint vs_n.scratch_buf vs_n.arena np.toNat nn.toNat :=
    fgd_pres_disj_scr hnp hnn hpres_n_lo (defNonBinDisjoint_of_garb inv.disj hgarb_m)
  have hm_n : (Eq (h'.At hp) ⋆ ArrSet h' defGatesM8Arrs vs_n ⋆ R) m' := by
    have ha1 : ArrSet h' bveGateM8Arrs vs_n = ArrSet h' bveGateM8Arrs vs' :=
      ArrSet.congr_vals fun a ha => by
        cases a <;> first | rfl | exact hv'.symm | exact hwv'.symm | exact hws'.symm |
          exact hqs'.symm | exact hsc'.symm | exact absurd ha (by decide)
    have ha2 : ArrSet h' gatesM8NonBveAndArrs vs_n = ArrSet h gatesM8NonBveAndArrs vs := by
      rw [← ArrSet.congr_hdr (h := h) (h' := h') rfl]
      exact ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
    rw [arrSet_carve_gatesM8_bveAnd, ha1, ha2]
    unfold defGatesEmpFrame at hm'
    framecalc using hm'
  refine hCont ok h' vs_n m'
    ⟨DefGatesM8Ext.tail inv.ext hstep, defGatesM8Bounds_of_bveRel inv.bounds ⟨ag, ni, nr, rfl⟩,
      hlen_n, inv.vals, hlm', inv.tmk, inv.lay, hhi',
      hpres_n0, hpos_n, hneg_n, hdisj_n, inv.cv_eq, hm_n⟩

private theorem fgd_step_bveIte_wp {Γ : Env} {Q : Post []} {X : XPost}
    {Fg : List (List Nat)} {hp : BitVec 64} {v np nn : BitVec 32} (neg_arg : Bool)
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont []}
    (hIte : Γ.Has "kissat_find_ite_gate_side" (findIteGateSideM8SpecWith defGatesEmpFrame))
    (hnp : np.toNat ≤ m8NegOff) (hnn : nn.toNat ≤ m8NegOff)
    (inv : FgdInv Fg hp v np nn h0 vs0 R h vs m)
    (hv : v.toNat < h.cur_vars.toNat)
    (hCont : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      FgdInv Fg hp v np nn h0 vs0 R h' vs' m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32, .bool]) (bs := [.bool])
      "kissat_find_ite_gate_side"
      (Arg.var hp, Arg.var v, Arg.var np, Arg.var nn, Arg.imm neg_arg, ()) k) m := by
  refine wp_call_of_spec _ _ (hIte _ _ _ X ?_)
  dsimp only [findIteGateSideM8SpecWith, vals, Arg.val]
  have hmem0 := inv.mem
  rw [arrSet_carve_gatesM8_bveIte] at hmem0
  refine ⟨h, vs, ArrSet h gatesM8NonBveIteArrs vs ⋆ R, inv.bounds,
    defArrLensOk_sub bveElimClauseArrs_sub_gatesM8 inv.lens, inv.lay,
    hv, hnp, hnn, fun i hi => (inv.pos i hi).1, fun j hj => (inv.neg j hj).1, inv.heap,
    by unfold defGatesEmpFrame; framecalc using hmem0, ?_⟩
  intro ok h' vs' m' hrel_h hlen' hv' hwv' hws' hqs' hsc' hfl' hgarb' hscr_fr' hhi' hm'
  rcases hrel_h with ⟨ag, ni, nr, rfl⟩
  let h' := (((h.set_arena_garbage ag).set_num_irred ni).set_num_redundant nr)
  let vs_n : ArrVals :=
    { vs with
      flags := vs'.flags
      arena := vs'.arena
      work_stk1 := vs'.work_stk1
      sim_sig := vs'.sim_sig
      scratch_buf := vs'.scratch_buf }
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := inv.lens .scratch_buf (by decide)
  have hpres_n_lo : ∀ i < m8PosMask, vs'.scratch_buf[i]? = vs.scratch_buf[i]? := fun i hi =>
    hscr_fr'.2 i (by rw [hscr_len]; have := inv.bounds.m8_cap
                     change m8MinCap ≤ h.scratch_cap.toNat at this
                     have hm8 : 16384 ≤ h.scratch_cap.toNat := this
                     have hm8p : m8PosMask = 4002 := rfl; omega)
      (Or.inl (by have hwin : gatesM8Ite.winLo = 4002 := rfl
                  have hm8p : m8PosMask = 4002 := rfl; omega))
  have hpres_n0 : ∀ i < m8PosMask, vs_n.scratch_buf[i]? = vs0.scratch_buf[i]? := fun i hi =>
    (hpres_n_lo i hi).trans (inv.pres i hi)
  have hgarb_0 : GateClausesMarkedGarb (ScrMaskNonBinBoth vs0.scratch_buf np.toNat nn.toNat)
      vs.arena vs'.arena :=
    defGateClausesMarkedGarb_mono hgarb' (fun _ hcr =>
      scrMaskNonBinBoth_of_pres inv.pres hnp hnn hcr)
  have hlen_n : DefArrLensOk h' defGatesM8Arrs vs_n := by
    intro a ha
    cases a with
    | flags => exact hlen' .flags (by decide)
    | arena => exact hlen' .arena (by decide)
    | work_stk1 => exact hlen' .work_stk1 (by decide)
    | sim_sig => exact hlen' .sim_sig (by decide)
    | scratch_buf => exact hlen' .scratch_buf (by decide)
    | _ => exact inv.lens _ ha
  have hstep : DefGatesM8Step Fg np.toNat nn.toNat vs0.scratch_buf (h, vs) (h', vs_n) := by
    refine DefGatesM8Step.bveElim ⟨ag, ni, nr, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl inv.lm hfl' hgarb_0 ?_ ?_ hscr_fr'.1 ?_ ?_ ?_
    · exact hlen' .work_stk1 (by decide)
    · exact hlen' .sim_sig (by decide)
    · intro i hi
      exact hpres_n0 i (by unfold m8PosMask m8NegOff at *; omega)
    · intro j hj
      exact hpres_n0 (m8NegOff + j) (by unfold m8PosMask m8NegOff at *; omega)
    · exact hhi'
  have hpos_n : ∀ i < np.toNat, DefEntryOk Fg vs_n.arena h'.cur_vars.toNat (2 * v.toNat)
      (vs_n.scratch_buf[i]?.getD 0#32) := fun i hi => by
    have hpeq : vs_n.scratch_buf[i]? = vs.scratch_buf[i]? :=
      hpres_n_lo i (by unfold m8PosMask m8NegOff at *; omega)
    change DefEntryOk Fg vs'.arena h.cur_vars.toNat (2 * v.toNat) (vs'.scratch_buf[i]?.getD 0#32)
    rw [hpeq]
    refine defEntryOk_of_garb inv.disj hgarb' ?_ (inv.pos i hi)
    intro hnb; exact Or.inl ⟨i, hi, by simpa using hnb, by simp⟩
  have hneg_n : ∀ j < nn.toNat, DefEntryOk Fg vs_n.arena h'.cur_vars.toNat (2 * v.toNat + 1)
      (vs_n.scratch_buf[m8NegOff + j]?.getD 0#32) := fun j hj => by
    have hneq : vs_n.scratch_buf[m8NegOff + j]? = vs.scratch_buf[m8NegOff + j]? :=
      hpres_n_lo (m8NegOff + j) (by unfold m8PosMask m8NegOff at *; omega)
    change DefEntryOk Fg vs'.arena h.cur_vars.toNat (2 * v.toNat + 1)
      (vs'.scratch_buf[m8NegOff + j]?.getD 0#32)
    rw [hneq]
    refine defEntryOk_of_garb inv.disj hgarb' ?_ (inv.neg j hj)
    intro hnb
    exact Or.inr ⟨j, hj, by simpa [gatesM8, m8NegOff] using hnb, by simp [gatesM8, m8NegOff]⟩
  have hdisj_n : DefNonBinDisjoint vs_n.scratch_buf vs_n.arena np.toNat nn.toNat :=
    fgd_pres_disj_scr hnp hnn hpres_n_lo (defNonBinDisjoint_of_garb inv.disj hgarb')
  have hm_n : (Eq (h'.At hp) ⋆ ArrSet h' defGatesM8Arrs vs_n ⋆ R) m' := by
    have ha1 : ArrSet h' bveElimClauseArrs vs_n = ArrSet h' bveElimClauseArrs vs' :=
      ArrSet.congr_vals fun a ha => by
        cases a <;> first | rfl | exact hv'.symm | exact hwv'.symm | exact hws'.symm |
          exact hqs'.symm | exact hsc'.symm | exact absurd ha (by decide)
    have ha2 : ArrSet h' gatesM8NonBveIteArrs vs_n = ArrSet h gatesM8NonBveIteArrs vs := by
      rw [← ArrSet.congr_hdr (h := h) (h' := h') rfl]
      exact ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
    rw [arrSet_carve_gatesM8_bveIte, ha1, ha2]
    unfold defGatesEmpFrame at hm'
    framecalc using hm'
  refine hCont ok h' vs_n m'
    ⟨DefGatesM8Ext.tail inv.ext hstep, defGatesM8Bounds_of_bveRel inv.bounds ⟨ag, ni, nr, rfl⟩,
      hlen_n, inv.vals, inv.lm, inv.tmk, inv.lay, hhi',
      hpres_n0, hpos_n, hneg_n, hdisj_n, inv.cv_eq, hm_n⟩

private theorem fgd_tail4_wp {Γ : Env} {Q : Post []} {X : XPost}
    {Fg : List (List Nat)} {hp : BitVec 64} {v np nn : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Js : Cont []}
    (hAnd : Γ.Has "kissat_find_and_gate" (findAndGateM8BveSpecWith defGatesEmpFrame))
    (hIte : Γ.Has "kissat_find_ite_gate_side" (findIteGateSideM8SpecWith defGatesEmpFrame))
    (hnp : np.toNat ≤ m8NegOff) (hnn : nn.toNat ≤ m8NegOff)
    (hv : v.toNat < h0.cur_vars.toNat)
    (inv : FgdInv Fg hp v np nn h0 vs0 R h vs m)
    {l1 l2 : BitVec 32} {ln1 on1 ln2 on2 : BitVec 32} (n1 n2 : Bool)
    (hl1 : l1.toNat < 2 * h0.cur_vars.toNat) (hl2 : l2.toNat < 2 * h0.cur_vars.toNat)
    (hln1 : ln1.toNat ≤ gatesM8.half) (hon1 : on1.toNat ≤ gatesM8.half)
    (hln2 : ln2.toNat ≤ gatesM8.half) (hon2 : on2.toNat ≤ gatesM8.half)
    (h1_off : let lo := if (l1 &&& 1#32) ≠ 0#32 then gatesM8.half else 0
      (lo = 0 ∧ ln1.toNat ≤ np.toNat) ∨ (lo = m8NegOff ∧ ln1.toNat ≤ nn.toNat))
    (ho1_off : let oo := if (l1 &&& 1#32) ≠ 0#32 then 0 else gatesM8.half
      (oo = 0 ∧ on1.toNat ≤ np.toNat) ∨ (oo = m8NegOff ∧ on1.toNat ≤ nn.toNat))
    (h2_off : let lo := if (l2 &&& 1#32) ≠ 0#32 then gatesM8.half else 0
      (lo = 0 ∧ ln2.toNat ≤ np.toNat) ∨ (lo = m8NegOff ∧ ln2.toNat ≤ nn.toNat))
    (ho2_off : let oo := if (l2 &&& 1#32) ≠ 0#32 then 0 else gatesM8.half
      (oo = 0 ∧ on2.toNat ≤ np.toNat) ∨ (oo = m8NegOff ∧ on2.toNat ≤ nn.toNat))
    (hQ : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DefGatesM8Ext Fg np.toNat nn.toNat vs0.scratch_buf (h0, vs0) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs0.scratch_buf[m8NegOff + j]?) →
      (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' defGatesM8Arrs vs' ⋆ R) m' → Q () m')
    (hJs : ∀ m_j, (∃ h_j vs_j, FgdInv Fg hp v np nn h0 vs0 R h_j vs_j m_j) → Js () m_j) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32, i32]) (bs := [.bool])
         "kissat_find_and_gate" (Arg.var hp, Arg.var l1, Arg.var ln1, Arg.var on1, ())
         fun p_9 =>
         Expr.jnz (Arg.var p_9.fst) (Expr.ret ())
           (Expr.call (as := [i64, i32, i32, i32]) (bs := [.bool])
              "kissat_find_and_gate" (Arg.var hp, Arg.var l2, Arg.var ln2, Arg.var on2, ())
              fun p_10 =>
              Expr.jnz (Arg.var p_10.fst) (Expr.ret ())
                (Expr.call (as := [i64, i32, i32, i32, .bool]) (bs := [.bool])
                   "kissat_find_ite_gate_side"
                   (Arg.var hp, Arg.var v, Arg.var np, Arg.var nn, Arg.imm n1, ())
                   fun p_11 =>
                   Expr.jnz (Arg.var p_11.fst) (Expr.ret ())
                     (Expr.call (as := [i64, i32, i32, i32, .bool]) (bs := [.bool])
                        "kissat_find_ite_gate_side"
                        (Arg.var hp, Arg.var v, Arg.var np, Arg.var nn, Arg.imm n2, ())
                        fun p => Expr.jnz (Arg.var p.fst) (Expr.ret ()) (Expr.jump Js ())))))
      m := by
  have mkEnt : ∀ (h_c : FullHdr) (vs_c : ArrVals)
      (_ : ∀ i < np.toNat,
        DefEntryOk Fg vs_c.arena h_c.cur_vars.toNat (2 * v.toNat)
          (vs_c.scratch_buf[i]?.getD 0#32))
      (_ : ∀ j < nn.toNat,
        DefEntryOk Fg vs_c.arena h_c.cur_vars.toNat (2 * v.toNat + 1)
          (vs_c.scratch_buf[m8NegOff + j]?.getD 0#32))
      (off len : Nat),
      ((off = 0 ∧ len ≤ np.toNat) ∨ (off = m8NegOff ∧ len ≤ nn.toNat)) →
      ∀ k < len, GateEntryOk vs_c.arena h_c.cur_vars.toNat
        (vs_c.scratch_buf[off + k]?.getD 0#32) := by
    intro h_c vs_c hp_c hn_c off len hoff k hk
    rcases hoff with ⟨rfl, hle⟩ | ⟨rfl, hle⟩
    · simpa using (hp_c k (by omega)).1
    · exact (hn_c k (by omega)).1
  have h1_off' : let lo := if (l1 &&& 1#32) ≠ 0#32 then gatesM8.half else 0
      (lo = 0 ∧ ln1.toNat ≤ np.toNat ∧ np.toNat ≤ m8NegOff) ∨
      (lo = m8NegOff ∧ ln1.toNat ≤ nn.toNat ∧ nn.toNat ≤ m8NegOff) := by
    rcases h1_off with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2, hnp⟩
    · exact Or.inr ⟨h1, h2, hnn⟩
  have h2_off' : let lo := if (l2 &&& 1#32) ≠ 0#32 then gatesM8.half else 0
      (lo = 0 ∧ ln2.toNat ≤ np.toNat ∧ np.toNat ≤ m8NegOff) ∨
      (lo = m8NegOff ∧ ln2.toNat ≤ nn.toNat ∧ nn.toNat ≤ m8NegOff) := by
    rcases h2_off with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2, hnp⟩
    · exact Or.inr ⟨h1, h2, hnn⟩
  refine fgd_step_bveAnd_wp hAnd hnp hnn inv (by rw [inv.cv_eq]; exact hl1) hln1 hon1 h1_off'
    (mkEnt h vs inv.pos inv.neg _ ln1.toNat h1_off)
    (mkEnt h vs inv.pos inv.neg _ on1.toNat ho1_off) ?_
  intro ok1 h1 vs1 m1 inv1
  sym =>
    fsteps_nogrp
    · ftactic => exact fgd_exit hnp hnn inv1 hQ
    · ftactic =>
        refine fgd_step_bveAnd_wp hAnd hnp hnn inv1 (by rw [inv1.cv_eq]; exact hl2)
          hln2 hon2 h2_off'
          (mkEnt h1 vs1 inv1.pos inv1.neg _ ln2.toNat h2_off)
          (mkEnt h1 vs1 inv1.pos inv1.neg _ on2.toNat ho2_off) ?_
        intro ok2 h2 vs2 m2 inv2
        sym =>
          fsteps_nogrp
          · ftactic => exact fgd_exit hnp hnn inv2 hQ
          · ftactic =>
              refine fgd_step_bveIte_wp n1 hIte hnp hnn inv2 (by rw [inv2.cv_eq]; exact hv) ?_
              intro ok3 h3 vs3 m3 inv3
              sym =>
                fsteps_nogrp
                · ftactic => exact fgd_exit hnp hnn inv3 hQ
                · ftactic =>
                    refine fgd_step_bveIte_wp n2 hIte hnp hnn inv3
                      (by rw [inv3.cv_eq]; exact hv) ?_
                    intro ok4 h4 vs4 m4 inv4
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact fgd_exit hnp hnn inv4 hQ
                      · ftactic => exact ⟨h4, vs4, inv4⟩

private theorem fgd_mk_inv1 {Fg : List (List Nat)} {hp : BitVec 64} {v np nn : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {scr : List (BitVec 32)}
    (hb : DefGatesM8Bounds h) (hlen : DefArrLensOk h defGatesM8Arrs vs)
    (hvals : DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vs.values)
    (hclr : LitMarkClear vs.lit_mark) (htmk : TmkZeroArr vs.tarjan_mark h.cur_vars.toNat)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hnp : np.toNat ≤ m8NegOff) (hnn : nn.toNat ≤ m8NegOff)
    (hpos : ∀ i < np.toNat, DefEntryOk Fg vs.arena h.cur_vars.toNat (2 * v.toNat)
      (vs.scratch_buf[i]?.getD 0#32))
    (hneg : ∀ j < nn.toNat, DefEntryOk Fg vs.arena h.cur_vars.toNat (2 * v.toNat + 1)
      (vs.scratch_buf[m8NegOff + j]?.getD 0#32))
    (hhidx : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hdisj : DefNonBinDisjoint vs.scratch_buf vs.arena np.toNat nn.toNat)
    (hscr_len : scr.length = h.scratch_cap.toNat)
    (hpres : ∀ i < m8PosMask, scr[i]? = vs.scratch_buf[i]?)
    (hh_pres : scr[bveHeapIdx h]? = vs.scratch_buf[bveHeapIdx h]?)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆
      ArrSet h gatesM8NonScrArrs vs ⋆ R) m) :
    FgdInv Fg hp v np nn h vs R h { vs with scratch_buf := scr } m :=
  let vs1 : ArrVals := { vs with scratch_buf := scr }
  have hlen1 : DefArrLensOk h defGatesM8Arrs vs1 := defArrLensOk_set_scr hlen hscr_len
  have hrel1 : DefGatesM8Ext Fg np.toNat nn.toNat vs.scratch_buf (h, vs) (h, vs1) :=
    defGatesM8Ext_single (DefGatesM8Step.unit (defUnitStep_mono_lm
      (defUnitStep_scr_only (defArrLensOk_sub defUnitArrs_sub_gatesM8 hlen) hscr_len)))
  have hrest1 : ArrSet h gatesM8NonScrArrs vs1 = ArrSet h gatesM8NonScrArrs vs :=
    ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hm1 : (Eq (h.At hp) ⋆ ArrSet h defGatesM8Arrs vs1 ⋆ R) m := by
    rw [arrSet_carve_gatesM8_scr, hrest1]; framecalc using hm
  have hhi1 : (vs1.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat := by
    change (scr[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat
    rw [hh_pres]; exact hhidx
  have hpos1 : ∀ i < np.toNat, DefEntryOk Fg vs1.arena h.cur_vars.toNat (2 * v.toNat)
      (vs1.scratch_buf[i]?.getD 0#32) := fun i hi => by
    change DefEntryOk Fg vs.arena h.cur_vars.toNat (2 * v.toNat) (scr[i]?.getD 0#32)
    rw [hpres i (by unfold m8PosMask m8NegOff at *; omega)]; exact hpos i hi
  have hneg1 : ∀ j < nn.toNat, DefEntryOk Fg vs1.arena h.cur_vars.toNat (2 * v.toNat + 1)
      (vs1.scratch_buf[m8NegOff + j]?.getD 0#32) := fun j hj => by
    change DefEntryOk Fg vs.arena h.cur_vars.toNat (2 * v.toNat + 1) (scr[m8NegOff + j]?.getD 0#32)
    rw [hpres (m8NegOff + j) (by unfold m8PosMask m8NegOff at *; omega)]; exact hneg j hj
  ⟨hrel1, hb, hlen1, hvals, hclr, htmk, hlay, hhi1, hpres, hpos1, hneg1,
    fgd_pres_disj_scr hnp hnn hpres hdisj, rfl, hm1⟩

/-- Canonical unframed WP soundness proof for `kissat_find_gates_dir`. -/
public theorem kissat_find_gates_dir_wp (Γ : Env)
    (hEquiv : Γ.Has "kissat_find_equivalence_gate_dir"
      (findEquivGateDirM8SpecWith defGatesEmpFrame))
    (hAnd : Γ.Has "kissat_find_and_gate" (findAndGateM8BveSpecWith defGatesEmpFrame))
    (hIte : Γ.Has "kissat_find_ite_gate_side" (findIteGateSideM8SpecWith defGatesEmpFrame))
    (hDef : Γ.Has "kissat_find_definition_dir" findDefinitionDirSpec) :
    ∀ a m Q X, findGatesDirSpec a m Q X →
      Func.wp Γ kissat_find_gates_dir_body a m Q X := by
  rintro ⟨hp, v, np, nn, swap, ⟨⟩⟩ m0 Q X
    ⟨h, Fg, vs, R, hb, hlen, hvals, hclr, htmk, hlay, hv, hnp, hnn, hpos, hneg, hhidx,
     hdisj, hm0, hQ⟩
  have hscr_len0 : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hscr_lt : h.scratch_cap.toNat < dimacsBound := hb.hdr.scratch_cap_lt
  have h16k : m8MinCap ≤ h.scratch_cap.toNat := hb.m8_cap
  have hcv_lt : 2 * h.cur_vars.toNat + 1 < 2 ^ 30 := by
    have := hb.hdr.cur_vars_le; have := hb.hdr.max_vars_lt
    have hdb : dimacsBound = 2 ^ 28 := rfl; omega
  have hsh := fc_shl1_add1_lt hv hcv_lt
  have hand1 := fc_shl1_and_1 v
  rw [arrSet_carve_gatesM8_scr] at hm0
  unfold Func.wp kissat_find_gates_dir_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv
        (fun (p : Tup Val [i32]) m => ∃ scr : List (BitVec 32),
          p.1.toNat ≤ 130 ∧ scr.length = h.scratch_cap.toNat ∧
          (∀ i < m8PosMask, scr[i]? = vs.scratch_buf[i]?) ∧
          scr[bveHeapIdx h]? = vs.scratch_buf[bveHeapIdx h]? ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆
            ArrSet h gatesM8NonScrArrs vs ⋆ R) m)
        (fun p _ => 130 - p.1.toNat) ?_ ?_
      · intro _ hJ
        sym =>
          fsteps_nogrp
          ftactic => exact ⟨vs.scratch_buf, Nat.zero_le _, hscr_len0,
            fun _ _ => rfl, rfl, by framecalc⟩
      · rintro _ ⟨k, ⟨⟩⟩ m ⟨scr, hk_le, hscr_len, hpres, hh_pres, hm⟩ hrec
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hk_lt : k.toNat < 130 := by assumption
              have hk1 : (k + 1#32).toNat = k.toNat + 1 := fc_add1_toNat hk_lt (by decide)
              have h4002 : (4002#32 + k).toNat = 4002 + k.toNat := by bv_omega
              have hidx : ((BitVec.setWidth 64 (4002#32 + k)) * 4#64).toNat / 4 =
                  4002 + k.toNat := by
                rw [fc_mul4_div4 _ (by rw [fc_zext32_toNat, h4002]; omega),
                  fc_zext32_toNat, h4002]
              have hlt_scr : 4002 + k.toNat < scr.length := by
                have : 16384 ≤ h.scratch_cap.toNat := h16k; omega
              sym =>
                fsteps_nogrp
                · ftactic => change 130 - (k + 1#32).toNat < 130 - k.toNat; rw [hk1]; omega
                · ftactic =>
                    let scr' := scr.set (4002 + k.toNat) 0#32
                    have hh_eq : bveHeapIdx h = 4133 := bveHeapIdx_m8_eq h16k
                    refine ⟨scr', by change (k + 1#32).toNat ≤ 130; rw [hk1]; omega,
                      by simp [scr', hscr_len],
                      fun i hi => by
                        dsimp only [scr']
                        rw [List.getElem?_set_ne (by unfold m8PosMask at hi; omega)]
                        exact hpres i hi,
                      by
                        dsimp only [scr']
                        rw [hh_eq, List.getElem?_set_ne (by omega)]
                        rw [← hh_eq]; exact hh_pres, ?_⟩
                    dsimp only [scr']
                    rw [← hidx]
                    framecalc
          · ftactic =>
              exact fgd_exit hnp hnn
                (fgd_mk_inv1 hb hlen hvals hclr htmk hlay hnp hnn hpos hneg hhidx hdisj
                  hscr_len hpres hh_pres hm) hQ
          · ftactic =>
              exact fgd_exit hnp hnn
                (fgd_mk_inv1 hb hlen hvals hclr htmk hlay hnp hnn hpos hneg hhidx hdisj
                  hscr_len hpres hh_pres hm) hQ
          · ftactic =>
              let vs1 : ArrVals := { vs with scratch_buf := scr }
              let inv1 := fgd_mk_inv1 hb hlen hvals hclr htmk hlay hnp hnn hpos hneg hhidx hdisj
                hscr_len hpres hh_pres hm
              have hm1 := inv1.mem
              refine wp_call_of_spec _ _ (hEquiv _ _ _ X ?_)
              dsimp only [findEquivGateDirM8SpecWith, vals, Arg.val]
              rw [arrSet_carve_gatesM8_call] at hm1
              refine ⟨h, vs1, ArrSet h gatesM8NonCallArrs vs1 ⋆ R, hb.hdr,
                defArrLensOk_sub defGateCallArrs_sub_gatesM8 inv1.lens, hclr, h16k, hnp, hnn,
                fun i hi => defEntryOk_gateBinEntryOk (inv1.pos i hi),
                fun j hj => defEntryOk_gateBinEntryOk (inv1.neg j hj),
                by unfold defGatesEmpFrame; framecalc using hm1, ?_⟩
              intro ok1 lm1 scr1 m1 hlm1 hclr1 hfr1 hm_e
              let vs_e : ArrVals := { vs1 with lit_mark := lm1, scratch_buf := scr1 }
              have hscr1_len : scr1.length = h.scratch_cap.toNat := hfr1.1.trans hscr_len
              have hlen_e : DefArrLensOk h defGatesM8Arrs vs_e :=
                defArrLensOk_set_lm_scr inv1.lens hlm1 hscr1_len
              have hrel_e : DefGatesM8Ext Fg np.toNat nn.toNat vs.scratch_buf (h, vs) (h, vs_e) :=
                DefGatesM8Ext.tail inv1.ext (DefGatesM8Step.unit
                  (DefUnitStep.litMarkScr _ _ rfl hlm1 hclr1 hscr1_len))
              have hpres_e_lo : ∀ i < m8PosMask, scr1[i]? = vs.scratch_buf[i]? := fun i hi =>
                (hfr1.2 i (by rw [hscr_len]; unfold m8PosMask m8MinCap at *; omega)
                  (Or.inl hi)).trans (hpres i hi)
              have hh_e : scr1[bveHeapIdx h]? = scr[bveHeapIdx h]? := by
                rw [bveHeapIdx_m8_eq h16k]
                exact hfr1.2 4133 (by rw [hscr_len]; unfold m8MinCap at h16k; omega)
                  (Or.inr (by decide))
              have hhi_e : (vs_e.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤
                  h.cur_vars.toNat := by
                change (scr1[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat
                rw [hh_e]; exact inv1.heap
              have hpos_e : ∀ i < np.toNat, DefEntryOk Fg vs_e.arena h.cur_vars.toNat
                  (2 * v.toNat) (vs_e.scratch_buf[i]?.getD 0#32) := fun i hi => by
                change DefEntryOk Fg vs.arena h.cur_vars.toNat (2 * v.toNat) (scr1[i]?.getD 0#32)
                rw [hpres_e_lo i (by unfold m8PosMask m8NegOff at *; omega)]; exact hpos i hi
              have hneg_e : ∀ j < nn.toNat, DefEntryOk Fg vs_e.arena h.cur_vars.toNat
                  (2 * v.toNat + 1) (vs_e.scratch_buf[m8NegOff + j]?.getD 0#32) := fun j hj => by
                change DefEntryOk Fg vs.arena h.cur_vars.toNat (2 * v.toNat + 1)
                  (scr1[m8NegOff + j]?.getD 0#32)
                rw [hpres_e_lo (m8NegOff + j) (by unfold m8PosMask m8NegOff at *; omega)]
                exact hneg j hj
              have hm_e' : (Eq (h.At hp) ⋆ ArrSet h defGatesM8Arrs vs_e ⋆ R) m1 := by
                have hrest_e : ArrSet h gatesM8NonCallArrs vs_e =
                    ArrSet h gatesM8NonCallArrs vs1 :=
                  ArrSet.congr_vals fun a ha => by
                    cases a <;> first | rfl | exact absurd ha (by decide)
                rw [arrSet_carve_gatesM8_call, hrest_e]
                unfold defGatesEmpFrame at hm_e; framecalc using hm_e
              let inv_e : FgdInv Fg hp v np nn h vs R h vs_e m1 :=
                ⟨hrel_e, hb, hlen_e, hvals, hclr1, htmk, hlay, hhi_e, hpres_e_lo,
                  hpos_e, hneg_e, fgd_pres_disj_scr hnp hnn hpres_e_lo hdisj, rfl, hm_e'⟩
              sym =>
                fsteps_nogrp
                · ftactic => exact fgd_exit hnp hnn inv_e hQ
                · ftactic =>
                    refine wp_join_group (ts := [])
                      (fun _ m_j => ∃ h_j vs_j, FgdInv Fg hp v np nn h vs R h_j vs_j m_j)
                      (fun _ _ m_j ⟨h_j, vs_j, inv_j⟩ => by
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_call_of_spec _ _ (hDef _ _ _ X ?_)
                            dsimp only [findDefinitionDirSpec, vals, Arg.val]
                            have hm_jm := inv_j.mem
                            rw [arrSet_carve_gatesM8_unit] at hm_jm
                            have hm_ju : (Eq (h_j.At hp) ⋆ ArrSet h_j defUnitArrs vs_j ⋆
                                (ArrSet h_j gatesM8NonUnitArrs vs_j ⋆ R)) m_j := by
                              framecalc using hm_jm
                            refine ⟨h_j, Fg, vs_j, ArrSet h_j gatesM8NonUnitArrs vs_j ⋆ R,
                              inv_j.bounds.hdr, defArrLensOk_sub defUnitArrs_sub_gatesM8 inv_j.lens,
                              inv_j.vals, by rw [inv_j.cv_eq]; exact inv_j.tmk,
                              inv_j.bounds.m8_cap, by rw [inv_j.cv_eq]; exact hv, hnp, hnn,
                              inv_j.pos, inv_j.neg, hm_ju, ?_⟩
                            intro h' vs' m' hext htmk' hsp hsn hhi hm'
                            have hrel_d := defGatesM8Ext_trans inv_j.ext
                              (defGatesM8Ext_of_defUnitExt hext)
                            have hcfg' := (defUnitExt_pres_core hext).1
                            have hsc_eq' : h'.scratch_cap = h_j.scratch_cap :=
                              congrArg FullHdrCfg.scratch_cap hcfg'
                            have hh_idx_eq' : bveHeapIdx h' = bveHeapIdx h_j := by
                              rw [bveHeapIdx_m8_eq (by rw [hsc_eq']; exact inv_j.bounds.m8_cap),
                                bveHeapIdx_m8_eq inv_j.bounds.m8_cap]
                            have h4133_eq : vs'.scratch_buf[bveHeapIdx h']? =
                                vs_j.scratch_buf[bveHeapIdx h_j]? := by
                              rw [hh_idx_eq', bveHeapIdx_m8_eq inv_j.bounds.m8_cap]
                              exact hhi 4133 (by omega) (by unfold fkhInitCnt; omega)
                            have hhi_d : (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤
                                h'.cur_vars.toNat := by
                              rw [h4133_eq, (defUnitExt_pres_core hext).2.1]
                              exact inv_j.heap
                            have hm_d : (Eq (h'.At hp) ⋆ ArrSet h' defGatesM8Arrs vs' ⋆ R) m' := by
                              rw [arrSet_carve_gatesM8_unit, defUnitExt_pres_gatesM8NonUnit hext]
                              framecalc using hm'
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact hQ h' vs' m' hrel_d
                                  (by rw [← inv_j.cv_eq]; exact htmk')
                                  (fun i hi => (hsp i hi).trans
                                    (inv_j.pres i (by unfold m8PosMask m8NegOff at *; omega)))
                                  (fun j hj => (hsn j hj).trans
                                    (inv_j.pres (m8NegOff + j)
                                      (by unfold m8PosMask m8NegOff at *; omega)))
                                  hhi_d hm_d)
                      (fun _ hJs => by
                        have hnp_h : np.toNat ≤ gatesM8.half := by
                          unfold gatesM8 m8NegOff at *; omega
                        have hnn_h : nn.toNat ≤ gatesM8.half := by
                          unfold gatesM8 m8NegOff at *; omega
                        have hev : (v <<< 1#32).toNat < 2 * h.cur_vars.toNat := by
                          rw [hsh.1]; omega
                        have hod : (v <<< 1#32 ||| 1#32).toNat < 2 * h.cur_vars.toNat := by
                          rw [hsh.2]; omega
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine fgd_tail4_wp hAnd hIte hnp hnn hv inv_e true false
                                (by dsimp only; exact hev) (by dsimp only; exact hod)
                                hnp_h hnn_h hnn_h hnp_h
                                (by dsimp only; rw [ite_eq_right (fun h => h hand1.1)]
                                    exact Or.inl ⟨rfl, Nat.le_refl _⟩)
                                (by dsimp only; rw [ite_eq_right (fun h => h hand1.1)]
                                    exact Or.inr ⟨rfl, Nat.le_refl _⟩)
                                (by dsimp only; rw [ite_eq_left (by
                                      change (v <<< 1#32 ||| 1#32) &&& 1#32 ≠ 0#32
                                      rw [hand1.2]; decide)]
                                    exact Or.inr ⟨rfl, Nat.le_refl _⟩)
                                (by dsimp only; rw [ite_eq_left (by
                                      change (v <<< 1#32 ||| 1#32) &&& 1#32 ≠ 0#32
                                      rw [hand1.2]; decide)]
                                    exact Or.inl ⟨rfl, Nat.le_refl _⟩)
                                hQ (fun m_j hex => hJs () m_j hex)
                          · ftactic =>
                              refine fgd_tail4_wp hAnd hIte hnp hnn hv inv_e false true
                                (by dsimp only; exact hod) (by dsimp only; exact hev)
                                hnn_h hnp_h hnp_h hnn_h
                                (by dsimp only; rw [ite_eq_left (by
                                      change (v <<< 1#32 ||| 1#32) &&& 1#32 ≠ 0#32
                                      rw [hand1.2]; decide)]
                                    exact Or.inr ⟨rfl, Nat.le_refl _⟩)
                                (by dsimp only; rw [ite_eq_left (by
                                      change (v <<< 1#32 ||| 1#32) &&& 1#32 ≠ 0#32
                                      rw [hand1.2]; decide)]
                                    exact Or.inl ⟨rfl, Nat.le_refl _⟩)
                                (by dsimp only; rw [ite_eq_right (fun h => h hand1.1)]
                                    exact Or.inl ⟨rfl, Nat.le_refl _⟩)
                                (by dsimp only; rw [ite_eq_right (fun h => h hand1.1)]
                                    exact Or.inr ⟨rfl, Nat.le_refl _⟩)
                                hQ (fun m_j hex => hJs () m_j hex))

end LeanQbe.T.Examples.Kissat.Proofs.Definition
