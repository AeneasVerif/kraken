/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_extract_and_solve
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_certify_unit
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_definition
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcCallees
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Proof of `kissat_find_definition` (`Proofs.Definition.kissat_find_definition`)

Proves:
- `kissat_find_definition_wp_framed`: parameterized over abstract `(Entry, Rel, F)` for both
  canonical `Spec.Definition.findDefinitionSpec` and legacy `Proof.Definition.ShimFc`.
- `kissat_find_definition_wp`: canonical unframed soundness proof against
  `Spec.Definition.findDefinitionSpec`.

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
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private theorem fd_exit {Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    {hp : BitVec 64} {h h' : FullHdr} {vs vs' : ArrVals} {np nn : BitVec 32}
    {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post []}
    (hnp : np.toNat ≤ m8NegOff) (hnn : nn.toNat ≤ m8NegOff)
    (hrel : Rel (h, vs) (h', vs')) (htmk : TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat)
    (hpres : ∀ i < m8PosMask, vs'.scratch_buf[i]? = vs.scratch_buf[i]?)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m')
    (hQ : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      Rel (h, vs) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs.scratch_buf[m8NegOff + j]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m' → Q () m') :
    Q () m' :=
  hQ h' vs' m' hrel htmk
    (fun i hi => hpres i (by unfold m8PosMask m8NegOff at *; omega))
    (fun j hj => hpres (m8NegOff + j) (by unfold m8PosMask m8NegOff at *; omega))
    hm'

/-- Close a `scr[4130] = 0; scr[4131] = 0` update back into `Rel`, `F`, and `ArrSet defUnitArrs`. -/
private theorem fd_clear4130_close
    {Entry : FullHdr → ArrVals → Nat → BitVec 32 → Prop}
    {Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hOps : DefUnitCallOps Entry Rel F)
    {hp : BitVec 64} {h0 h1 : FullHdr} {vs0 vs1 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hlen1 : DefArrLensOk h1 defUnitArrs vs1)
    (hrel1 : Rel (h0, vs0) (h1, vs1))
    (hpres1 : ∀ i < m8PosMask, vs1.scratch_buf[i]? = vs0.scratch_buf[i]?)
    (hm2 : (Eq (h1.At hp) ⋆
      array (t := i32) h1.scratch_buf ((vs1.scratch_buf.set 4130 0#32).set 4131 0#32) ⋆
      ArrSet h1 unitNonScrArrs vs1 ⋆ F hp h1 vs1 ⋆ R) m2) :
    let vs2 : ArrVals :=
      { vs1 with scratch_buf := (vs1.scratch_buf.set 4130 0#32).set 4131 0#32 }
    Rel (h0, vs0) (h1, vs2) ∧
    (∀ i < m8PosMask, vs2.scratch_buf[i]? = vs0.scratch_buf[i]?) ∧
    (Eq (h1.At hp) ⋆ ArrSet h1 defUnitArrs vs2 ⋆ F hp h1 vs2 ⋆ R) m2 := by
  let scr2 := (vs1.scratch_buf.set 4130 0#32).set 4131 0#32
  let vs2 : ArrVals := { vs1 with scratch_buf := scr2 }
  have hscr1_len : vs1.scratch_buf.length = h1.scratch_cap.toNat := hlen1 .scratch_buf (by decide)
  have hscr2_len : scr2.length = h1.scratch_cap.toNat := by simp [scr2, hscr1_len]
  have hpres12 : ∀ i < m8PosMask, scr2[i]? = vs1.scratch_buf[i]? := fun i hi => by
    dsimp only [scr2]
    rw [List.getElem?_set_ne (by unfold m8PosMask at hi; omega),
      List.getElem?_set_ne (by unfold m8PosMask at hi; omega)]
  have hrel12 : Rel (h1, vs1) (h1, vs2) :=
    (hOps.step_scr (hp := hp) (m := m2) hlen1 hscr2_len hpres12).1
  have hrest2 : ArrSet h1 unitNonScrArrs vs2 = ArrSet h1 unitNonScrArrs vs1 :=
    ArrSet.congr_vals fun a ha => by
      cases a <;> first | rfl | exact absurd ha (by decide)
  refine ⟨hOps.trans hrel1 hrel12, fun i hi => (hpres12 i hi).trans (hpres1 i hi), ?_⟩
  rw [arrSet_carve_unit_scr, hrest2]
  have hm2_a : ((Eq (h1.At hp) ⋆ array (t := i32) h1.scratch_buf scr2 ⋆
      ArrSet h1 unitNonScrArrs vs1) ⋆ (F hp h1 vs1 ⋆ R)) m2 := by
    simpa only [sep_assoc] using hm2
  have hm2_b := sep_mono_r (fun _ => sep_mono (fun m3 hm3 =>
    (hOps.step_scr (hp := hp) (m := m3) hlen1 hscr2_len hpres12).2 hm3)) hm2_a
  simpa only [sep_assoc] using hm2_b

private theorem fd_clear4130_join
    {Entry : FullHdr → ArrVals → Nat → BitVec 32 → Prop}
    {Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hOps : DefUnitCallOps Entry Rel F)
    {hp : BitVec 64} {h0 h1 : FullHdr} {vs0 vs1 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hlen1 : DefArrLensOk h1 defUnitArrs vs1)
    (hrel1 : Rel (h0, vs0) (h1, vs1))
    (htmk1 : TmkZeroArr vs1.tarjan_mark h0.cur_vars.toNat)
    (hpres1 : ∀ i < m8PosMask, vs1.scratch_buf[i]? = vs0.scratch_buf[i]?)
    (hm2 : (Eq (h1.At hp) ⋆
      array (t := i32) h1.scratch_buf ((vs1.scratch_buf.set 4130 0#32).set 4131 0#32) ⋆
      ArrSet h1 unitNonScrArrs vs1 ⋆ F hp h1 vs1 ⋆ R) m2) :
    ∃ h_i vs_i,
      Rel (h0, vs0) (h_i, vs_i) ∧
      TmkZeroArr vs_i.tarjan_mark h0.cur_vars.toNat ∧
      (∀ i < m8PosMask, vs_i.scratch_buf[i]? = vs0.scratch_buf[i]?) ∧
      (Eq (h_i.At hp) ⋆ ArrSet h_i defUnitArrs vs_i ⋆ F hp h_i vs_i ⋆ R) m2 := by
  obtain ⟨hr2, hp2, hm2'⟩ := fd_clear4130_close hOps hlen1 hrel1 hpres1 hm2
  exact ⟨h1, _, hr2, htmk1, hp2, hm2'⟩

private theorem fd_clear4130_exit
    {Entry : FullHdr → ArrVals → Nat → BitVec 32 → Prop}
    {Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hOps : DefUnitCallOps Entry Rel F)
    {hp : BitVec 64} {h0 h1 : FullHdr} {vs0 vs1 : ArrVals} {np nn : BitVec 32}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post []}
    (hnp : np.toNat ≤ m8NegOff) (hnn : nn.toNat ≤ m8NegOff)
    (hlen1 : DefArrLensOk h1 defUnitArrs vs1)
    (hrel1 : Rel (h0, vs0) (h1, vs1))
    (htmk1 : TmkZeroArr vs1.tarjan_mark h0.cur_vars.toNat)
    (hpres1 : ∀ i < m8PosMask, vs1.scratch_buf[i]? = vs0.scratch_buf[i]?)
    (hm2 : (Eq (h1.At hp) ⋆
      array (t := i32) h1.scratch_buf ((vs1.scratch_buf.set 4130 0#32).set 4131 0#32) ⋆
      ArrSet h1 unitNonScrArrs vs1 ⋆ F hp h1 vs1 ⋆ R) m2)
    (hQ : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      Rel (h0, vs0) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs0.scratch_buf[m8NegOff + j]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m' → Q () m') :
    Q () m2 := by
  obtain ⟨hr2, hp2, hm2'⟩ := fd_clear4130_close hOps hlen1 hrel1 hpres1 hm2
  exact fd_exit hnp hnn hr2 htmk1 hp2 hm2' hQ

private theorem fd_certify_branch_wp {Γ : Env} {Q : Post []} {X : XPost}
    {Fg : List (List Nat)}
    {Entry : FullHdr → ArrVals → Nat → BitVec 32 → Prop}
    {Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hOps : DefUnitCallOps Entry Rel F)
    (hCertify : Γ.Has "kissat_def_certify_unit"
      (defCertifyUnitCallSpecWith Fg Entry Rel F))
    {hp scrPtr : BitVec 64} {h h2 : FullHdr} {vs vs2 : ArrVals}
    {v unit soff scnt smask : BitVec 32} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Jout : Cont []}
    (h16k : m8MinCap ≤ h.scratch_cap.toNat)
    (hsp2 : h2.scratch_buf = scrPtr) (hcv2 : h2.cur_vars = h.cur_vars)
    (hb2 : DefHdrBounds h2) (hlen2 : DefArrLensOk h2 defUnitArrs vs2)
    (hvals2 : DefValsOk Fg h2.cur_vars.toNat h2.trail_end.toNat vs2.values)
    (htmk2 : TmkZeroArr vs2.tarjan_mark h2.cur_vars.toNat)
    (hrel2 : Rel (h, vs) (h2, vs2))
    (hpres2 : ∀ i < m8PosMask, vs2.scratch_buf[i]? = vs.scratch_buf[i]?)
    (h16k2 : m8MinCap ≤ h2.scratch_cap.toNat)
    (hunit : unit.toNat < 2 * h2.cur_vars.toNat)
    (hscnt : scnt.toNat ≤ m8NegOff) (hsoff : soff.toNat + scnt.toNat ≤ m8PosMask)
    (hsm : smask = 4002#32 ∨ smask = 4066#32)
    (hent : ∀ i < scnt.toNat,
      Entry h2 vs2 unit.toNat (vs2.scratch_buf[soff.toNat + i]?.getD 0#32))
    (hm2 : (Eq (h2.At hp) ⋆ ArrSet h2 defUnitArrs vs2 ⋆ F hp h2 vs2 ⋆ R) m2)
    (hJout : ∀ m_o, (∃ h_o vs_o,
      Rel (h, vs) (h_o, vs_o) ∧
      TmkZeroArr vs_o.tarjan_mark h.cur_vars.toNat ∧
      (∀ i < m8PosMask, vs_o.scratch_buf[i]? = vs.scratch_buf[i]?) ∧
      (Eq (h_o.At hp) ⋆ ArrSet h_o defUnitArrs vs_o ⋆ F hp h_o vs_o ⋆ R) m_o) →
      Jout () m_o) :
    wp Γ Q X
      (Expr.group (fun _ : Tup Cont [[]] =>
         Blocks.cons (fun _ : Tup Val [] => Expr.jump Jout ()) Blocks.nil)
       fun Js_in =>
       Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [Ty.bool])
         "kissat_def_certify_unit"
         (Arg.var hp, Arg.var v, Arg.var unit, Arg.imm soff, Arg.var scnt, Arg.imm smask, ())
         fun ok =>
         Expr.jnz (Arg.var ok.fst)
           (Expr.jump Js_in.fst ())
           (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm (t := i32) 4130, ())) fun p =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p.fst, ())) fun p =>
            Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
              (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm (t := i32) 4131, ())) fun p =>
               Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
               Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p.fst, ())) fun p =>
               Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst) (Expr.jump Js_in.fst ()))))
      m2 := by
  refine wp_join_group (ts := [])
    (fun _ m_i => ∃ h_i vs_i,
      Rel (h, vs) (h_i, vs_i) ∧ TmkZeroArr vs_i.tarjan_mark h.cur_vars.toNat ∧
      (∀ i < m8PosMask, vs_i.scratch_buf[i]? = vs.scratch_buf[i]?) ∧
      (Eq (h_i.At hp) ⋆ ArrSet h_i defUnitArrs vs_i ⋆ F hp h_i vs_i ⋆ R) m_i)
    (fun _ _ m_i hpost => by
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        ftactic => exact hpost)
    (fun _ hIn => by
      refine wp_call_of_spec _ _ (hCertify _ _ _ X ?_)
      dsimp only [defCertifyUnitCallSpecWith, vals, Arg.val]
      refine ⟨h2, vs2, R, hb2, hlen2, hvals2, htmk2,
        by unfold m7DefMinCap m8MinCap at *; omega, hunit, hscnt, hsoff,
        Or.inr (Or.inr hsm),
        (fun hm => by rcases hsm with rfl | rfl <;> rcases hm with h | h <;> cases h),
        hent, hm2, ?_⟩
      intro ok h3 vs3 m3 hrel23 hlen3 htmk3 hpr3 hm3
      have hrel3 := hOps.trans hrel2 hrel23
      have hcfg3 := (hOps.pres_core hrel3).1
      have hsc3_eq : h3.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg3
      have hsc3 : m8MinCap ≤ h3.scratch_cap.toNat := by rw [hsc3_eq]; exact h16k
      have hsp3 : h3.scratch_buf = scrPtr :=
        (congrArg FullHdrCfg.scratch_buf (hOps.pres_core hrel23).1).trans hsp2
      have htmk3_0 : TmkZeroArr vs3.tarjan_mark h.cur_vars.toNat := by rw [← hcv2]; exact htmk3
      have hpr3_0 : ∀ i < m8PosMask, vs3.scratch_buf[i]? = vs.scratch_buf[i]? :=
        fun i hi => (hpr3 i (by unfold m8PosMask fidK6Base at *; omega)).trans (hpres2 i hi)
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨h3, vs3, hrel3, htmk3_0, hpr3_0, hm3⟩
        · ftactic =>
            have hscr3_len : vs3.scratch_buf.length = h3.scratch_cap.toNat :=
              hlen3 .scratch_buf (by decide)
            have hlt0 : 4130 < vs3.scratch_buf.length := by unfold m8MinCap at hsc3; omega
            have hlt1 : 4131 < vs3.scratch_buf.length := by unfold m8MinCap at hsc3; omega
            have h4130 : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 4130) * 4#64).toNat / 4 =
                4130 := by decide
            have h4131 : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 4131) * 4#64).toNat / 4 =
                4131 := by decide
            rw [arrSet_carve_unit_scr, hsp3] at hm3
            sym =>
              fsteps_nogrp
              ftactic =>
                refine fd_clear4130_join hOps hlen3 hrel3 htmk3_0 hpr3_0 ?_
                rw [hsp3, ← h4130, ← h4131]
                framecalc)

/-- Framed WP soundness proof for `kissat_find_definition`. -/
public theorem kissat_find_definition_wp_framed (Γ : Env)
    (Fg : List (List Nat))
    (Entry : FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop)
    (hOps : DefUnitCallOps Entry Rel F)
    (hMv : Γ.Has "kissat_def_kitten_max_vars" defKittenMaxVarsSpec)
    (hExtract : Γ.Has "kissat_def_kitten_extract_and_solve"
      (defKittenExtractAndSolveUnitSpecWith Fg Entry Rel F))
    (hCertify : Γ.Has "kissat_def_certify_unit"
      (defCertifyUnitCallSpecWith Fg Entry Rel F)) :
    ∀ a m Q X, findDefinitionSpecWith Fg Entry Rel F a m Q X →
      Func.wp Γ kissat_find_definition_body a m Q X := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m0 Q X
    ⟨h, vs, R, hb, hlen, hvals, htmk, h16k, hv, hnp, hnn, hpos, hneg, hm0, hQ⟩
  have hcv_lt : 2 * h.cur_vars.toNat + 1 < 2 ^ 30 := by
    have := hb.cur_vars_le; have := hb.max_vars_lt
    have hdb : dimacsBound = 2 ^ 28 := rfl; omega
  have hsh := fc_shl1_add1_lt hv hcv_lt
  unfold Func.wp kissat_find_definition_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMv _ _ _ X ?_)
      dsimp only [defKittenMaxVarsSpec, vals, Arg.val]
      sym =>
        fsteps_nogrp
        · ftactic => exact fd_exit hnp hnn (hOps.refl _) htmk (fun _ _ => rfl) hm0 hQ
        · ftactic => exact fd_exit hnp hnn (hOps.refl _) htmk (fun _ _ => rfl) hm0 hQ
        · ftactic => exact fd_exit hnp hnn (hOps.refl _) htmk (fun _ _ => rfl) hm0 hQ
        · ftactic => exact fd_exit hnp hnn (hOps.refl _) htmk (fun _ _ => rfl) hm0 hQ
        · ftactic =>
            refine wp_call_of_spec _ _ (hExtract _ _ _ X ?_)
            dsimp only [defKittenExtractAndSolveUnitSpecWith, vals, Arg.val]
            refine ⟨h, vs, R, hb, hlen, hvals, htmk, h16k, hv, hnp, hnn, hpos, hneg, hm0, ?_⟩
            intro ok1 h1 vs1 m1 hrel1 hb1 hlen1 hvals1 htmk1 hpres1_lo _ hm1
            obtain ⟨hcfg1, hcv1, _, _, _⟩ := hOps.pres_core hrel1
            have hsc1 : h1.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg1
            have h16k1 : m8MinCap ≤ h1.scratch_cap.toNat := by rw [hsc1]; exact h16k
            have hv1 : v.toNat < h1.cur_vars.toNat := by rw [hcv1]; exact hv
            have htmk1' : TmkZeroArr vs1.tarjan_mark h1.cur_vars.toNat := by
              rw [hcv1]; exact htmk1
            have hpos1 : ∀ i < np.toNat,
                Entry h1 vs1 (2 * v.toNat) (vs1.scratch_buf[i]?.getD 0#32) := fun i hi => by
              rw [hpres1_lo i (by unfold m8PosMask m8NegOff at *; omega)]
              exact hOps.pres_entry hrel1 (hpos i hi)
            have hneg1 : ∀ j < nn.toNat,
                Entry h1 vs1 (2 * v.toNat + 1)
                  (vs1.scratch_buf[m8NegOff + j]?.getD 0#32) := fun j hj => by
              rw [hpres1_lo (m8NegOff + j) (by unfold m8PosMask m8NegOff at *; omega)]
              exact hOps.pres_entry hrel1 (hneg j hj)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_call_of_spec _ _ (hExtract _ _ _ X ?_)
                  dsimp only [defKittenExtractAndSolveUnitSpecWith, vals, Arg.val]
                  refine ⟨h1, vs1, R, hb1, hlen1, hvals1, htmk1', h16k1, hv1, hnp, hnn,
                    hpos1, hneg1, hm1, ?_⟩
                  intro ok2 h2 vs2 m2 hrel12 hb2 hlen2 hvals2 htmk2 hpres12_lo _ hm2
                  have hrel2 : Rel (h, vs) (h2, vs2) := hOps.trans hrel1 hrel12
                  obtain ⟨hcfg2, hcv2, _, _, _⟩ := hOps.pres_core hrel2
                  have hsc2 : h2.scratch_cap = h.scratch_cap :=
                    congrArg FullHdrCfg.scratch_cap hcfg2
                  have hsp2 : h2.scratch_buf = h1.scratch_buf :=
                    congrArg FullHdrCfg.scratch_buf (hOps.pres_core hrel12).1
                  have h16k2 : m8MinCap ≤ h2.scratch_cap.toNat := by rw [hsc2]; exact h16k
                  have htmk2_0 : TmkZeroArr vs2.tarjan_mark h.cur_vars.toNat := by
                    rw [← hcv1]; exact htmk2
                  have htmk2_2 : TmkZeroArr vs2.tarjan_mark h2.cur_vars.toNat := by
                    rw [hcv2]; exact htmk2_0
                  have hpres2 : ∀ i < m8PosMask, vs2.scratch_buf[i]? = vs.scratch_buf[i]? :=
                    fun i hi => (hpres12_lo i hi).trans (hpres1_lo i hi)
                  have hpos2 : ∀ i < np.toNat,
                      Entry h2 vs2 (2 * v.toNat) (vs2.scratch_buf[i]?.getD 0#32) :=
                    fun i hi => by
                      rw [hpres2 i (by unfold m8PosMask m8NegOff at *; omega)]
                      exact hOps.pres_entry hrel2 (hpos i hi)
                  have hneg2 : ∀ j < nn.toNat,
                      Entry h2 vs2 (2 * v.toNat + 1)
                        (vs2.scratch_buf[m8NegOff + j]?.getD 0#32) := fun j hj => by
                    rw [hpres2 (m8NegOff + j) (by unfold m8PosMask m8NegOff at *; omega)]
                    exact hOps.pres_entry hrel2 (hneg j hj)
                  have hscr2_len : vs2.scratch_buf.length = h2.scratch_cap.toNat :=
                    hlen2 .scratch_buf (by decide)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rw [arrSet_carve_unit_scr, hsp2] at hm2
                        refine wp_loop_inv (ts := [Ty.bool, Ty.bool, i32])
                          (fun p m_l => p.2.2.1.toNat ≤ 64 ∧
                            (Eq (h2.At hp) ⋆ array (t := i32) h1.scratch_buf vs2.scratch_buf ⋆
                              ArrSet h2 unitNonScrArrs vs2 ⋆ F hp h2 vs2 ⋆ R) m_l)
                          (fun p _ => 64 - p.2.2.1.toNat) ?_ ?_
                        · intro _ hJ
                          sym =>
                            fsteps_nogrp
                            ftactic => framecalc
                        · rintro _ ⟨bpos, bneg, mi, ⟨⟩⟩ ml ⟨hmi_le, hml⟩ hrec
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hmi_lt : mi.toNat < 64 := by assumption
                                have hmi1 : (mi + 1#32).toNat = mi.toNat + 1 :=
                                  fc_add1_toNat hmi_lt (by decide)
                                have hp_bv : ((4002 : BitVec 32) + mi).toNat =
                                    4002 + mi.toNat := by bv_omega
                                have hn_bv : ((4066 : BitVec 32) + mi).toNat =
                                    4066 + mi.toNat := by bv_omega
                                have hidx_p :
                                    ((BitVec.setWidth 64 ((4002 : BitVec 32) + mi)) *
                                      4#64).toNat / 4 = 4002 + mi.toNat := by
                                  rw [fc_mul4_div4 _ (by rw [fc_zext32_toNat, hp_bv]; omega),
                                    fc_zext32_toNat, hp_bv]
                                have hidx_n :
                                    ((BitVec.setWidth 64 ((4066 : BitVec 32) + mi)) *
                                      4#64).toNat / 4 = 4066 + mi.toNat := by
                                  rw [fc_mul4_div4 _ (by rw [fc_zext32_toNat, hn_bv]; omega),
                                    fc_zext32_toNat, hn_bv]
                                have hlt_p : 4002 + mi.toNat < vs2.scratch_buf.length := by
                                  unfold m8MinCap at h16k2; omega
                                have hlt_n : 4066 + mi.toNat < vs2.scratch_buf.length := by
                                  unfold m8MinCap at h16k2; omega
                                let scM := Eq (h2.At hp) ⋆
                                  array (t := i32) h1.scratch_buf vs2.scratch_buf ⋆
                                  ArrSet h2 unitNonScrArrs vs2 ⋆ F hp h2 vs2 ⋆ R
                                refine wp_join_group (ts := [Ty.bool]) (fun _ => scM)
                                  (fun _ bp' m_p hm_p => by
                                    rw [Blocks.get_here]
                                    refine wp_join_group (ts := [Ty.bool]) (fun _ => scM)
                                      (fun _ bn' m_n hm_n => by
                                        rw [Blocks.get_here]
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              change 64 - (mi + 1#32).toNat < 64 - mi.toNat
                                              rw [hmi1]; omega
                                          · ftactic =>
                                              exact ⟨by
                                                change (mi + 1#32).toNat ≤ 64
                                                rw [hmi1]; omega, hm_n⟩)
                                      (fun _ hJn => by
                                        dsimp only [scM] at hm_p
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => exact hm_p
                                          · ftactic => exact hm_p))
                                  (fun _ hJp => by
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact hml
                                      · ftactic => exact hml)
                            · ftactic =>
                                have hm2_u :
                                    (Eq (h2.At hp) ⋆ ArrSet h2 defUnitArrs vs2 ⋆
                                      F hp h2 vs2 ⋆ R) ml := by
                                  rw [arrSet_carve_unit_scr, hsp2]
                                  simpa only [sep_assoc] using hml
                                clear hml
                                let RetInv : Mem 64 → Prop := fun m_r => ∃ h_r vs_r,
                                  Rel (h, vs) (h_r, vs_r) ∧
                                  TmkZeroArr vs_r.tarjan_mark h.cur_vars.toNat ∧
                                  (∀ i < m8PosMask, vs_r.scratch_buf[i]? = vs.scratch_buf[i]?) ∧
                                  (Eq (h_r.At hp) ⋆ ArrSet h_r defUnitArrs vs_r ⋆
                                    F hp h_r vs_r ⋆ R) m_r
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_join_group (ts := []) (fun _ => RetInv)
                                      (fun _ _ m_r ⟨h_r, vs_r, hr, ht, hpr, hm_r⟩ => by
                                        rw [Blocks.get_here]
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => exact fd_exit hnp hnn hr ht hpr hm_r hQ)
                                      (fun _ hRet => by
                                        refine wp_join_group (ts := [])
                                          (fun _ m_a =>
                                            (Eq (h2.At hp) ⋆ ArrSet h2 defUnitArrs vs2 ⋆
                                              F hp h2 vs2 ⋆ R) m_a)
                                          (fun _ _ m_a hm_a => by
                                            rw [Blocks.get_here]
                                            refine wp_join_group (ts := []) (fun _ => RetInv)
                                              (fun _ _ m_o ho => by
                                                rw [Blocks.get_here]
                                                sym => fsteps_nogrp)
                                              (fun _ hOut => by
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact ⟨h2, vs2, hrel2, htmk2_0, hpres2, hm_a⟩
                                                  · ftactic =>
                                                      exact fd_certify_branch_wp hOps hCertify h16k
                                                        hsp2 hcv2 hb2 hlen2 hvals2 htmk2_2 hrel2
                                                        hpres2 h16k2
                                                        (by
                                                          change (v <<< 1#32).toNat <
                                                            2 * h2.cur_vars.toNat
                                                          rw [hsh.1, hcv2]; omega)
                                                        hnp
                                                        (by
                                                          have h0 : (0 : BitVec 32).toNat = 0 := rfl
                                                          rw [h0]
                                                          unfold m8PosMask m8NegOff at *; omega)
                                                        (Or.inl rfl)
                                                        (fun i hi => by
                                                          have h0 : (0 : BitVec 32).toNat = 0 := rfl
                                                          rw [h0, Nat.zero_add]
                                                          change Entry h2 vs2 (v <<< 1#32).toNat _
                                                          rw [hsh.1]; exact hpos2 i hi)
                                                        hm_a (fun m_o ho => hOut () m_o ho)
                                                  · ftactic =>
                                                      exact ⟨h2, vs2, hrel2, htmk2_0, hpres2,
                                                        hm_a⟩))
                                          (fun _ hAfter => by
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic => exact hm2_u
                                              · ftactic =>
                                                  exact fd_certify_branch_wp hOps hCertify h16k
                                                    hsp2 hcv2 hb2 hlen2 hvals2 htmk2_2 hrel2
                                                    hpres2 h16k2
                                                    (by
                                                      change ((v <<< 1#32) ||| 1#32).toNat <
                                                        2 * h2.cur_vars.toNat
                                                      rw [hsh.2, hcv2]; omega)
                                                    hnn
                                                    (by
                                                      have h2k :
                                                          (2001 : BitVec 32).toNat = 2001 := rfl
                                                      rw [h2k]
                                                      unfold m8PosMask m8NegOff at *; omega)
                                                    (Or.inr rfl)
                                                    (fun j hj => by
                                                      have h2k :
                                                          (2001 : BitVec 32).toNat = 2001 := rfl
                                                      rw [h2k]
                                                      change Entry h2 vs2
                                                        ((v <<< 1#32) ||| 1#32).toNat _
                                                      rw [hsh.2]; exact hneg2 j hj)
                                                    hm2_u (fun m_o ho => hRet () m_o ho)
                                              · ftactic => exact hm2_u))
                    · ftactic =>
                        have hlt0 : 4130 < vs2.scratch_buf.length := by
                          unfold m8MinCap at h16k2; omega
                        have hlt1 : 4131 < vs2.scratch_buf.length := by
                          unfold m8MinCap at h16k2; omega
                        have h4130 : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 4130) *
                            4#64).toNat / 4 = 4130 := by decide
                        have h4131 : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 4131) *
                            4#64).toNat / 4 = 4131 := by decide
                        rw [arrSet_carve_unit_scr, hsp2] at hm2
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine fd_clear4130_exit hOps hnp hnn hlen2 hrel2 htmk2_0 hpres2 ?_ hQ
                            rw [hsp2, ← h4130, ← h4131]
                            framecalc
              · ftactic => exact fd_exit hnp hnn hrel1 htmk1 hpres1_lo hm1 hQ

/-- Canonical unframed WP soundness proof for `kissat_find_definition`. -/
public theorem kissat_find_definition_wp (Γ : Env)
    (hMv : Γ.Has "kissat_def_kitten_max_vars" defKittenMaxVarsSpec)
    (hExtract : Γ.Has "kissat_def_kitten_extract_and_solve" defKittenExtractAndSolveSpec)
    (hCertify : Γ.Has "kissat_def_certify_unit" defCertifyUnitSpec) :
    ∀ a m Q X, findDefinitionSpec a m Q X →
      Func.wp Γ kissat_find_definition_body a m Q X := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨h, Fg, vs, R, hb, hlen, hvals, htmk, h16k, hv, hnp, hnn, hpos, hneg, hm, hQ⟩
  refine kissat_find_definition_wp_framed Γ Fg
    (fun h vs lit w => DefEntryOk Fg vs.arena h.cur_vars.toNat lit w)
    (DefUnitExt Fg false) defGatesEmpFrame (defUnitCallOps_canon Fg)
    hMv (adapt_extract_canon Fg hExtract) (adapt_certify_canon Fg hCertify)
    (hp, v, np, nn, ()) m Q X
    ⟨h, vs, R, hb, hlen, hvals, htmk, h16k, hv, hnp, hnn, hpos, hneg, ?_, ?_⟩
  · unfold defGatesEmpFrame; simpa only [emp_sep, sep_assoc] using hm
  · intro h' vs' m' hext htmk' hsp hsn hm'
    refine hQ h' vs' m' hext htmk' hsp hsn ?_
    unfold defGatesEmpFrame at hm'; simpa only [emp_sep, sep_assoc] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Definition
