/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_definition
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_gates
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
# FrameCalc WP Proof of `kissat_find_gates` (`Proofs.Definition.kissat_find_gates`)

Proves:
- `kissat_find_gates_wp_framed`: parameterized over abstract `(Entry, Rel, F)` for both canonical
  `Spec.Definition.findGatesSpec` and legacy `Proof.Definition.ShimFc`.
- `kissat_find_gates_wp`: canonical unframed soundness proof against
  `Spec.Definition.findGatesSpec` and `Deps.find{Equiv,And,Ite}GateM8SpecWith defGatesEmpFrame`.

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

private theorem fg_post_call_mem {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs' : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs' ⋆ gatesCallFrame F hp h vs' ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h defGatesArrs vs' ⋆ F hp h vs' ⋆ R) m := by
  rw [arrSet_carve_gates_call]
  unfold gatesCallFrame at hm
  simpa only [sep_assoc] using hm

private theorem fg_pre_call_mem {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h defGatesArrs vs ⋆ F hp h vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs ⋆ gatesCallFrame F hp h vs ⋆ R) m := by
  rw [arrSet_carve_gates_call] at hm
  unfold gatesCallFrame
  simpa only [sep_assoc] using hm

private theorem fg_close_loop {Entry : FullHdr → ArrVals → Nat → BitVec 32 → Prop}
    {Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hOps : DefGatesCallOps Entry Rel F)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {scr : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : DefArrLensOk h defGatesArrs vs) (hscr_len : scr.length = h.scratch_cap.toNat)
    (hpres : ∀ i < m8PosMask, scr[i]? = vs.scratch_buf[i]?)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆
      ArrSet h gatesNonScrArrs vs ⋆ F hp h vs ⋆ R) m) :
    let vs1 : ArrVals := { vs with scratch_buf := scr }
    Rel (h, vs) (h, vs1) ∧ DefArrLensOk h defGatesArrs vs1 ∧
    (Eq (h.At hp) ⋆ ArrSet h defGatesArrs vs1 ⋆ F hp h vs1 ⋆ R) m := by
  let vs1 : ArrVals := { vs with scratch_buf := scr }
  have hrel1 : Rel (h, vs) (h, vs1) :=
    (hOps.step_scr (hp := hp) (m := m) hlen hscr_len hpres).1
  have hlen1 : DefArrLensOk h defGatesArrs vs1 := defArrLensOk_set_scr hlen hscr_len
  have hrest1 : ArrSet h gatesNonScrArrs vs1 = ArrSet h gatesNonScrArrs vs :=
    ArrSet.congr_vals fun a ha => by
      cases a <;> first | rfl | exact absurd ha (by decide)
  have hm1 : (Eq (h.At hp) ⋆ ArrSet h defGatesArrs vs1 ⋆ F hp h vs1 ⋆ R) m := by
    rw [arrSet_carve_gates_scr, hrest1]
    have hm' : ((Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆
        ArrSet h gatesNonScrArrs vs) ⋆ (F hp h vs ⋆ R)) m := by
      simpa only [sep_assoc] using hm
    have hm'' : ((Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆
        ArrSet h gatesNonScrArrs vs) ⋆ (F hp h vs1 ⋆ R)) m :=
      sep_mono_r (fun _ => sep_mono (fun m3 hm3 =>
        (hOps.step_scr (hp := hp) (m := m3) hlen hscr_len hpres).2 hm3)) hm'
    simpa only [sep_assoc] using hm''
  exact ⟨hrel1, hlen1, hm1⟩

private theorem fg_step_gate {Entry : FullHdr → ArrVals → Nat → BitVec 32 → Prop}
    {Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hOps : DefGatesCallOps Entry Rel F)
    {h : FullHdr} {vs vs_cur : ArrVals} {v np nn : BitVec 32}
    {lm' : List (BitVec 8)} {scr' : List (BitVec 32)} {hi_w : Nat}
    (h16k : m8MinCap ≤ h.scratch_cap.toNat)
    (hnp : np.toNat ≤ m8NegOff) (hnn : nn.toNat ≤ m8NegOff)
    (hlen : DefArrLensOk h defGatesArrs vs_cur)
    (hrel : Rel (h, vs) (h, vs_cur))
    (hpres : ∀ i < m8PosMask, vs_cur.scratch_buf[i]? = vs.scratch_buf[i]?)
    (hpos : ∀ i < np.toNat, Entry h vs_cur (2 * v.toNat) (vs_cur.scratch_buf[i]?.getD 0#32))
    (hneg : ∀ j < nn.toNat,
      Entry h vs_cur (2 * v.toNat + 1) (vs_cur.scratch_buf[m8NegOff + j]?.getD 0#32))
    (hlm' : lm'.length = 2 * h.max_vars.toNat) (hclr' : LitMarkClear lm')
    (hfr : ScrFrame vs_cur.scratch_buf scr' m8PosMask hi_w) :
    let vs' : ArrVals := { vs_cur with lit_mark := lm', scratch_buf := scr' }
    DefArrLensOk h defGatesArrs vs' ∧
    Rel (h, vs) (h, vs') ∧
    (∀ i < m8PosMask, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) ∧
    (∀ i < np.toNat, Entry h vs' (2 * v.toNat) (vs'.scratch_buf[i]?.getD 0#32)) ∧
    (∀ j < nn.toNat, Entry h vs' (2 * v.toNat + 1) (vs'.scratch_buf[m8NegOff + j]?.getD 0#32)) := by
  have hcur_len : vs_cur.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hscr'_len : scr'.length = h.scratch_cap.toNat := hfr.1.trans hcur_len
  refine ⟨defArrLensOk_set_lm_scr hlen hlm' hscr'_len,
    hOps.trans hrel (hOps.step_lm_scr hlm' hclr' hscr'_len),
    fun i hi => (hfr.2 i (by unfold m8PosMask m8MinCap at *; omega) (Or.inl hi)).trans (hpres i hi),
    fun i hi => ?_, fun j hj => ?_⟩
  · change Entry h _ (2 * v.toNat) (scr'[i]?.getD 0#32)
    rw [hfr.2 i (by unfold m8PosMask m8NegOff m8MinCap at *; omega)
      (Or.inl (by unfold m8PosMask m8NegOff at *; omega))]
    exact hOps.entry_pres_lm_scr (hpos i hi)
  · change Entry h _ (2 * v.toNat + 1) (scr'[m8NegOff + j]?.getD 0#32)
    rw [hfr.2 (m8NegOff + j) (by unfold m8PosMask m8NegOff m8MinCap at *; omega)
      (Or.inl (by unfold m8PosMask m8NegOff at *; omega))]
    exact hOps.entry_pres_lm_scr (hneg j hj)

private theorem fg_exit {Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs vs1 : ArrVals} {np nn : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hnp : np.toNat ≤ m8NegOff) (hnn : nn.toNat ≤ m8NegOff)
    (hrel : Rel (h, vs) (h, vs1)) (htmk : TmkZeroArr vs1.tarjan_mark h.cur_vars.toNat)
    (hpres : ∀ i < m8PosMask, vs1.scratch_buf[i]? = vs.scratch_buf[i]?)
    (hm : (Eq (h.At hp) ⋆ ArrSet h defGatesArrs vs1 ⋆ F hp h vs1 ⋆ R) m)
    (hQ : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      Rel (h, vs) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs.scratch_buf[m8NegOff + j]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defGatesArrs vs' ⋆ F hp h' vs' ⋆ R) m' → Q () m') :
    Q () m :=
  hQ h vs1 m hrel htmk
    (fun i hi => hpres i (by unfold m8PosMask m8NegOff at *; omega))
    (fun j hj => hpres (m8NegOff + j) (by unfold m8PosMask m8NegOff at *; omega))
    hm

/-- Framed WP soundness proof for `kissat_find_gates`. -/
public theorem kissat_find_gates_wp_framed (Γ : Env)
    (Fg : List (List Nat))
    (Entry : FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop)
    (hOps : DefGatesCallOps Entry Rel F)
    (hEquiv : Γ.Has "kissat_find_equivalence_gate"
      (findEquivGateM8SpecWith (gatesCallFrame F)))
    (hAnd : Γ.Has "kissat_find_and_gate"
      (findAndGateM8CallSpecWith Entry (gatesCallFrame F)))
    (hIte : Γ.Has "kissat_find_if_then_else_gate"
      (findIteGateM8CallSpecWith Entry (gatesCallFrame F)))
    (hDef : Γ.Has "kissat_find_definition"
      (findDefinitionSpecWith Fg Entry Rel (gatesDefFrame F))) :
    ∀ a m Q X, findGatesSpecWith Fg Entry Rel F a m Q X →
      Func.wp Γ kissat_find_gates_body a m Q X := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m0 Q X
    ⟨h, vs, R, hb, hlen, hvals, hclr, htmk, h16k, hv, hnp, hnn, hpos, hneg, hm0, hQ⟩
  have hscr_len0 : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hscr_lt : h.scratch_cap.toNat < dimacsBound := hb.scratch_cap_lt
  have hcv_lt : 2 * h.cur_vars.toNat + 1 < 2 ^ 30 := by
    have := hb.cur_vars_le; have := hb.max_vars_lt
    have hdb : dimacsBound = 2 ^ 28 := rfl; omega
  have hsh := fc_shl1_add1_lt hv hcv_lt
  have hxor := fc_shl1_xor1 hv hcv_lt
  have hand1 := fc_shl1_and_1 v
  rw [arrSet_carve_gates_scr] at hm0
  unfold Func.wp kissat_find_gates_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv
        (fun (p : Tup Val [i32]) m => ∃ scr : List (BitVec 32),
          p.1.toNat ≤ 130 ∧ scr.length = h.scratch_cap.toNat ∧
          (∀ i < m8PosMask, scr[i]? = vs.scratch_buf[i]?) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆
            ArrSet h gatesNonScrArrs vs ⋆ F hp h vs ⋆ R) m)
        (fun p _ => 130 - p.1.toNat) ?_ ?_
      · intro _ hJ
        sym =>
          fsteps_nogrp
          ftactic =>
            exact ⟨vs.scratch_buf, Nat.zero_le _, hscr_len0, fun _ _ => rfl, by framecalc⟩
      · rintro _ ⟨k, ⟨⟩⟩ m ⟨scr, hk_le, hscr_len, hpres, hm⟩ hrec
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
              have hlt_scr : 4002 + k.toNat < scr.length := by unfold m8MinCap at h16k; omega
              sym =>
                fsteps_nogrp
                · ftactic =>
                    change 130 - (k + 1#32).toNat < 130 - k.toNat
                    rw [hk1]; omega
                · ftactic =>
                    let scr' := scr.set (4002 + k.toNat) 0#32
                    refine ⟨scr', by change (k + 1#32).toNat ≤ 130; rw [hk1]; omega,
                      by simp [scr', hscr_len],
                      fun i hi => by
                        dsimp only [scr']
                        rw [List.getElem?_set_ne (by unfold m8PosMask at hi; omega)]
                        exact hpres i hi, ?_⟩
                    dsimp only [scr']
                    rw [← hidx]
                    framecalc
          · ftactic =>
              obtain ⟨hrel1, _, hm1⟩ := fg_close_loop hOps hlen hscr_len hpres hm
              exact fg_exit hnp hnn hrel1 htmk hpres hm1 hQ
          · ftactic =>
              obtain ⟨hrel1, _, hm1⟩ := fg_close_loop hOps hlen hscr_len hpres hm
              exact fg_exit hnp hnn hrel1 htmk hpres hm1 hQ
          · ftactic =>
              obtain ⟨hrel1, hlen1, hm1⟩ := fg_close_loop hOps hlen hscr_len hpres hm
              let vs1 : ArrVals := { vs with scratch_buf := scr }
              have hpos1 : ∀ i < np.toNat,
                  Entry h vs1 (2 * v.toNat) (vs1.scratch_buf[i]?.getD 0#32) := fun i hi => by
                dsimp only [vs1]; rw [hpres i (by unfold m8PosMask m8NegOff at *; omega)]
                exact hOps.entry_pres_lm_scr (hpos i hi)
              have hneg1 : ∀ j < nn.toNat,
                  Entry h vs1 (2 * v.toNat + 1)
                    (vs1.scratch_buf[m8NegOff + j]?.getD 0#32) := fun j hj => by
                dsimp only [vs1]
                rw [hpres (m8NegOff + j) (by unfold m8PosMask m8NegOff at *; omega)]
                exact hOps.entry_pres_lm_scr (hneg j hj)
              refine wp_call_of_spec _ _ (hEquiv _ _ _ X ?_)
              dsimp only [findEquivGateM8SpecWith, findEquivGateSpecWith, vals, Arg.val]
              refine ⟨h, vs1, R, hb, defArrLensOk_sub defGateCallArrs_sub_gates hlen1,
                hclr, h16k, hnp, hnn,
                fun i hi => hOps.entry_bin (hpos1 i hi),
                fun j hj => hOps.entry_bin (hneg1 j hj),
                fg_pre_call_mem hm1, ?_⟩
              intro ok1 lm1 scr1 m1 hlm1 hclr1 hfr1 hm_e
              let vs_e : ArrVals := { vs1 with lit_mark := lm1, scratch_buf := scr1 }
              obtain ⟨hlen_e, hrel_e, hpres_e, hpos_e, hneg_e⟩ :=
                fg_step_gate hOps h16k hnp hnn hlen1 hrel1 hpres hpos1 hneg1 hlm1 hclr1 hfr1
              have hm_e' := fg_post_call_mem hm_e
              sym =>
                fsteps_nogrp
                · ftactic => exact fg_exit hnp hnn hrel_e htmk hpres_e hm_e' hQ
                · ftactic =>
                    refine wp_call_of_spec _ _ (hAnd _ _ _ X ?_)
                    dsimp only [findAndGateM8CallSpecWith, vals, Arg.val]
                    refine ⟨h, vs_e, R, hb,
                      defArrLensOk_sub defGateCallArrs_sub_gates hlen_e, hclr1, h16k,
                      by change (v <<< 1#32).toNat < 2 * h.cur_vars.toNat; rw [hsh.1]; omega,
                      hnp, hnn,
                      fun i hi => by
                        rw [ite_eq_right (fun hn => hn hand1.1), Nat.zero_add]
                        change Entry h vs_e (v <<< 1#32).toNat _
                        rw [hsh.1]; exact hpos_e i hi,
                      fun j hj => by
                        rw [ite_eq_right (fun hn => hn hand1.1)]
                        change Entry h vs_e ((v <<< 1#32) ^^^ 1#32).toNat _
                        rw [hxor.1]; exact hneg_e j hj,
                      fg_pre_call_mem hm_e', ?_⟩
                    intro ok2 lm2 scr2 m2 hlm2 hclr2 hfr2 hm_a1
                    let vs_a1 : ArrVals := { vs_e with lit_mark := lm2, scratch_buf := scr2 }
                    obtain ⟨hlen_a1, hrel_a1, hpres_a1, hpos_a1, hneg_a1⟩ :=
                      fg_step_gate hOps h16k hnp hnn hlen_e hrel_e hpres_e hpos_e hneg_e
                        hlm2 hclr2 hfr2
                    have hm_a1' := fg_post_call_mem hm_a1
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact fg_exit hnp hnn hrel_a1 htmk hpres_a1 hm_a1' hQ
                      · ftactic =>
                          refine wp_call_of_spec _ _ (hAnd _ _ _ X ?_)
                          dsimp only [findAndGateM8CallSpecWith, vals, Arg.val]
                          refine ⟨h, vs_a1, R, hb,
                            defArrLensOk_sub defGateCallArrs_sub_gates hlen_a1, hclr2, h16k,
                            by
                              change ((v <<< 1#32) ||| 1#32).toNat < 2 * h.cur_vars.toNat
                              rw [hsh.2]; omega,
                            hnn, hnp,
                            fun j hj => by
                              rw [ite_eq_left (by
                                change ((v <<< 1#32) ||| 1#32) &&& 1#32 ≠ 0#32
                                rw [hand1.2]; decide)]
                              change Entry h vs_a1 ((v <<< 1#32) ||| 1#32).toNat _
                              rw [hsh.2]; exact hneg_a1 j hj,
                            fun i hi => by
                              rw [ite_eq_left (by
                                change ((v <<< 1#32) ||| 1#32) &&& 1#32 ≠ 0#32
                                rw [hand1.2]; decide), Nat.zero_add]
                              change Entry h vs_a1 (((v <<< 1#32) ||| 1#32) ^^^ 1#32).toNat _
                              rw [hxor.2]; exact hpos_a1 i hi,
                            fg_pre_call_mem hm_a1', ?_⟩
                          intro ok3 lm3 scr3 m3 hlm3 hclr3 hfr3 hm_a2
                          let vs_a2 : ArrVals :=
                            { vs_a1 with lit_mark := lm3, scratch_buf := scr3 }
                          obtain ⟨hlen_a2, hrel_a2, hpres_a2, hpos_a2, hneg_a2⟩ :=
                            fg_step_gate hOps h16k hnp hnn hlen_a1 hrel_a1 hpres_a1
                              hpos_a1 hneg_a1 hlm3 hclr3 hfr3
                          have hm_a2' := fg_post_call_mem hm_a2
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact fg_exit hnp hnn hrel_a2 htmk hpres_a2 hm_a2' hQ
                            · ftactic =>
                                refine wp_call_of_spec _ _ (hIte _ _ _ X ?_)
                                dsimp only [findIteGateM8CallSpecWith, vals, Arg.val]
                                refine ⟨h, vs_a2, R, hb,
                                  defArrLensOk_sub defGateCallArrs_sub_gates hlen_a2,
                                  hclr3, h16k, hv, hnp, hnn, hpos_a2, hneg_a2,
                                  fg_pre_call_mem hm_a2', ?_⟩
                                intro ok4 scr4 m4 hfr4 hm_i
                                let vs_i : ArrVals := { vs_a2 with scratch_buf := scr4 }
                                obtain ⟨hlen_i, hrel_i, hpres_i, hpos_i, hneg_i⟩ :=
                                  fg_step_gate hOps h16k hnp hnn hlen_a2 hrel_a2 hpres_a2
                                    hpos_a2 hneg_a2 hlm3 hclr3 hfr4
                                have hm_i' := fg_post_call_mem hm_i
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact fg_exit hnp hnn hrel_i htmk hpres_i hm_i' hQ
                                  · ftactic =>
                                      refine wp_call_of_spec _ _ (hDef _ _ _ X ?_)
                                      dsimp only [findDefinitionSpecWith, vals, Arg.val]
                                      refine ⟨h, vs_i, R, hb,
                                        defArrLensOk_sub defUnitArrs_sub_gates hlen_i,
                                        hvals, htmk, h16k, hv, hnp, hnn, hpos_i, hneg_i,
                                        ?_, ?_⟩
                                      · have hm_i'' : (Eq (h.At hp) ⋆
                                            (array (t := i8) h.lit_mark vs_i.lit_mark ⋆
                                              ArrSet h defUnitArrs vs_i) ⋆
                                            F hp h vs_i ⋆ R) m4 := by
                                          rwa [arrSet_carve_gates_unit] at hm_i'
                                        unfold gatesDefFrame
                                        clear hm_i hm_i'
                                        framecalc
                                      · intro h' vs' m' hrel_d htmk' hsp hsn hm_d
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            refine hQ h' vs' m'
                                              (hOps.trans hrel_i hrel_d) htmk'
                                              (fun i hi => (hsp i hi).trans
                                                (hpres_i i
                                                  (by unfold m8PosMask m8NegOff at *; omega)))
                                              (fun j hj => (hsn j hj).trans
                                                (hpres_i (m8NegOff + j)
                                                  (by unfold m8PosMask m8NegOff at *; omega)))
                                              ?_
                                            rw [arrSet_carve_gates_unit]
                                            unfold gatesDefFrame at hm_d
                                            framecalc

/-- Canonical unframed WP soundness proof for `kissat_find_gates`. -/
public theorem kissat_find_gates_wp (Γ : Env)
    (hEquiv : Γ.Has "kissat_find_equivalence_gate" (findEquivGateM8SpecWith defGatesEmpFrame))
    (hAnd : Γ.Has "kissat_find_and_gate" (findAndGateM8SpecWith defGatesEmpFrame))
    (hIte : Γ.Has "kissat_find_if_then_else_gate" (findIteGateM8SpecWith defGatesEmpFrame))
    (hDef : Γ.Has "kissat_find_definition" findDefinitionSpec) :
    ∀ a m Q X, findGatesSpec a m Q X →
      Func.wp Γ kissat_find_gates_body a m Q X := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨h, Fg, vs, R, hb, hlen, hvals, hclr, htmk, h16k, hv, hnp, hnn, hpos, hneg, hm, hQ⟩
  refine kissat_find_gates_wp_framed Γ Fg
    (fun h vs lit w => DefEntryOk Fg vs.arena h.cur_vars.toNat lit w)
    (DefUnitExt Fg true) defGatesEmpFrame (defGatesCallOps_canon Fg)
    (adapt_equiv_m8_canon hEquiv) (adapt_and_m8_canon Fg hAnd)
    (adapt_ite_m8_canon Fg hIte) (adapt_find_def_canon Fg hDef)
    (hp, v, np, nn, ()) m Q X
    ⟨h, vs, R, hb, hlen, hvals, hclr, htmk, h16k, hv, hnp, hnn, hpos, hneg, ?_, ?_⟩
  · unfold defGatesEmpFrame; simpa only [emp_sep, sep_assoc] using hm
  · intro h' vs' m' hext htmk' hsp hsn hm'
    refine hQ h' vs' m' hext htmk' hsp hsn ?_
    unfold defGatesEmpFrame at hm'; simpa only [emp_sep, sep_assoc] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Definition
