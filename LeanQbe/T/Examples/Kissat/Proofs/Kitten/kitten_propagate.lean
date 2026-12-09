/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_propagate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1PropHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1PropNonbin
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc `Func.wp` Proof for `kitten_propagate` (`Proofs.Kitten.kitten_propagate`)

Certifies `kitten_propagate_wp` (`kittenPropagateSpec`) against `Src.Kitten.kitten_propagate_body`
with `set_option framecalc.check true` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

private structure K1L0St where
  prop : BitVec 32
  te : BitVec 32
  ticks : BitVec 64
  hdrTe : BitVec 32
  ks : KittenState

private structure K1L1St where
  chains : List (List Nat)
  wslot : Nat → Nat
  done : List Nat
  todo : List Nat
  te1 : BitVec 32
  tk1 : BitVec 64
  vis1 : BitVec 64
  prev1 : BitVec 32
  w1 : BitVec 32
  hdrTe : BitVec 32
  ks1 : KittenState

private theorem k1_prop_bin_confl_hyps {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks0 ks1 : KittenState} {prop te1 nl w1 : BitVec 32} {w0 ws : Nat}
    (hE : E.Valid) (hsi1 : K1PropStateInv E P ks0 prop te1 ks1)
    (hw0_nc : w0 < 2 * ks1.nc.toNat) (hws_lt : ws < 2)
    (hw0_div2 : (w1 >>> (1 : BitVec 32)).toNat = w0 / 2)
    (hprop_lt : prop.toNat < te1.toNat)
    (har_slot : (ks1.arena[kittenClauseOff ks1 (w0 / 2) + ws]?.getD 0#32).toNat = nl.toNat)
    (hbin_iff : ¬ks1.wblit[w0]?.getD 0#32 &&& 0x80000000#32 = 0#32 ↔
      kittenClauseSize ks1 (w0 / 2) = 2)
    (hbin_eq : kittenClauseSize ks1 (w0 / 2) = 2 →
      (ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat =
      (ks1.arena[kittenClauseOff ks1 (w0 / 2) + (ws ^^^ 1)]?.getD 0#32).toNat)
    (hnl_f1 : ks1.vals[nl.toNat]? = some 2#8)
    (hblit_nb : ¬ks1.wblit[w0]?.getD 0#32 &&& 0x80000000#32 = 0#32)
    (hbv_f : ks1.vals[(ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat]? = some 2#8) :
    (prop + 1#32).toNat ≤ ks1.trl_end.toNat ∧
    w1 >>> (1 : BitVec 32) ≠ 0xFFFFFFFF#32 ∧
    (w1 >>> (1 : BitVec 32)).toNat < ks1.nc.toNat ∧
    ∀ l ∈ kittenClauseLits ks1 (w1 >>> (1 : BitVec 32)).toNat, ks1.vals[l]? = some 2#8 := by
  have hcid_eq : (w1 >>> (1 : BitVec 32)).toNat = w0 / 2 := hw0_div2
  have hsz_eq : kittenClauseSize ks1 (w1 >>> (1 : BitVec 32)).toNat = 2 := by
    rw [hcid_eq, ← hbin_iff]; exact hblit_nb
  have hcid_nc : (w1 >>> (1 : BitVec 32)).toNat < ks1.nc.toNat := by rw [hcid_eq]; omega
  have hcid_ne : w1 >>> (1 : BitVec 32) ≠ 0xFFFFFFFF#32 := by
    have := (kittenInv_clauses_at hE hsi1.inv hsi1.mv_eq).nc_le
    have := kittenSub_maxCl_bounds hE; grind
  have hprop1_le : (prop + 1#32).toNat ≤ ks1.trl_end.toNat := by
    have := hsi1.inv.assign.trl_end_le; rw [hsi1.te_eq] at *; grind
  have hconfl := k1_prop_bin_confl hE hsi1.inv hsi1.mv_eq (by omega) hws_lt
    (by rw [← hcid_eq]; exact hsz_eq) har_slot hbin_eq hnl_f1 hbv_f
  rw [← hcid_eq] at hconfl
  exact ⟨hprop1_le, hcid_ne, hcid_nc, hconfl⟩

private theorem k1_prop_bin0_setup {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks0 ks1 : KittenState} {prop te1 nl w1 bv : BitVec 32} {w0 ws : Nat}
    {hbv_vals : bv.toNat < ks1.vals.length}
    (hE : E.Valid) (hsi1 : K1PropStateInv E P ks0 prop te1 ks1)
    (hw0_nc : w0 < 2 * ks1.nc.toNat) (hws_lt : ws < 2)
    (hw0_div2 : (w1 >>> (1 : BitVec 32)).toNat = w0 / 2)
    (har_slot : (ks1.arena[kittenClauseOff ks1 (w0 / 2) + ws]?.getD 0#32).toNat = nl.toNat)
    (hbv_eq : bv = ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32)
    (hbv_nv : (ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat < 2 * ks1.nv.toNat)
    (hbv_mem : (ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat ∈ kittenClauseLits ks1 (w0 / 2))
    (hbin_iff : ¬ks1.wblit[w0]?.getD 0#32 &&& 0x80000000#32 = 0#32 ↔
      kittenClauseSize ks1 (w0 / 2) = 2)
    (hbin_eq : kittenClauseSize ks1 (w0 / 2) = 2 →
      (ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat =
      (ks1.arena[kittenClauseOff ks1 (w0 / 2) + (ws ^^^ 1)]?.getD 0#32).toNat)
    (hnl_lt1 : nl.toNat < 2 * ks1.nv.toNat) (hnl_f1 : ks1.vals[nl.toNat]? = some 2#8)
    (hblit_nb : ¬ks1.wblit[w0]?.getD 0#32 &&& 0x80000000#32 = 0#32)
    (hbv_ne1 : BitVec.setWidth 32 (ks1.vals[bv.toNat]'hbv_vals) ≠ BitVec.ofNat 32 1)
    (hbv_ne2 : BitVec.setWidth 32 (ks1.vals[bv.toNat]'hbv_vals) ≠ BitVec.ofNat 32 2) :
    bv.toNat < 2 * ks1.nv.toNat ∧
    ks1.vals[bv.toNat]? = some 0#8 ∧
    (ks1.lvl = 0#32 → kittenSemEntails P [bv.toNat]) ∧
    (w1 >>> (1 : BitVec 32) ≠ 0xFFFFFFFF#32) ∧
    ((w1 >>> (1 : BitVec 32)).toNat < ks1.nc.toNat ∧
      bv.toNat ∈ kittenClauseLits ks1 (w1 >>> (1 : BitVec 32)).toNat ∧
      (∀ x ∈ kittenClauseLits ks1 (w1 >>> (1 : BitVec 32)).toNat,
        x = bv.toNat ∨ ks1.vals[x]? = some 2#8) ∧
      ∀ x ∈ kittenClauseLits ks1 (w1 >>> (1 : BitVec 32)).toNat, x ≠ bv.toNat →
        ∃ j < ks1.trl_end.toNat, (ks1.trl[j]?.getD 0#32).toNat = x ^^^ 1) := by
  have hbv_ne1' : ks1.vals[bv.toNat]'hbv_vals ≠ 1#8 := fun h => by apply hbv_ne1; rw [h]; decide
  have hbv_ne2' : ks1.vals[bv.toNat]'hbv_vals ≠ 2#8 := fun h => by apply hbv_ne2; rw [h]; decide
  have hbv_nv' : bv.toNat < 2 * ks1.nv.toNat := by rw [hbv_eq]; exact hbv_nv
  have hbv_0 : ks1.vals[bv.toNat]? = some 0#8 := by
    rw [List.getElem?_eq_getElem hbv_vals]
    rcases hsi1.inv.assign.vals_dom bv.toNat hbv_nv' with h0 | h1 | h2
    · rw [List.getElem?_eq_getElem hbv_vals, Option.getD_some] at h0; rw [h0]
    · rw [List.getElem?_eq_getElem hbv_vals, Option.getD_some] at h1; exact absurd h1 hbv_ne1'
    · rw [List.getElem?_eq_getElem hbv_vals, Option.getD_some] at h2; exact absurd h2 hbv_ne2'
  have hcid_eq : (w1 >>> (1 : BitVec 32)).toNat = w0 / 2 := hw0_div2
  have hsz_eq : kittenClauseSize ks1 (w1 >>> (1 : BitVec 32)).toNat = 2 := by
    rw [hcid_eq, ← hbin_iff]; exact hblit_nb
  have hcid_nc : (w1 >>> (1 : BitVec 32)).toNat < ks1.nc.toNat := by rw [hcid_eq]; omega
  have hcid_ne : w1 >>> (1 : BitVec 32) ≠ 0xFFFFFFFF#32 := by
    intro h; rw [h] at hcid_nc
    have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
    omega
  obtain ⟨hl0, hcid_ok⟩ := k1_prop_bin_assign_hyps hE hsi1.inv hsi1.mv_eq hsi1.sync
    (by omega) hws_lt (by rw [← hcid_eq]; exact hsz_eq) har_slot hbin_eq hbv_nv hbv_mem
    hnl_lt1 hnl_f1 (by rw [← hbv_eq]; exact hbv_0)
  rw [← hbv_eq] at hl0 hcid_ok
  rw [← hcid_eq] at hcid_ok
  exact ⟨hbv_nv', hbv_0, hl0, hcid_ne, hcid_ok⟩

private theorem k1_prop_l1_exit_hyps {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks0 ksW ks1 : KittenState} {prop te te1 : BitVec 32}
    (hsiW : K1PropStateInv E P ks0 prop te ksW)
    (hsi1 : K1PropStateInv E P ks0 prop te1 ks1) (hprop_lt : prop.toNat < te1.toNat) :
    (prop + 1#32).toNat ≤ ks1.trl_end.toNat ∧
    ks1.nv.toNat - (prop + 1#32).toNat < ksW.nv.toNat - prop.toNat := by
  have hte_nv := hsi1.inv.assign.trl_end_le
  have hnv_eq : ks1.nv = ksW.nv := hsi1.pres.nv.trans hsiW.pres.nv.symm
  rw [hsi1.te_eq] at hte_nv
  rw [hnv_eq] at hte_nv
  have hadd : (prop + 1#32).toNat = prop.toNat + 1 := by grind
  refine ⟨by rw [hsi1.te_eq, hadd]; omega, ?_⟩
  rw [hnv_eq, hadd]; omega

private theorem k1_prop_nl_setup {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks0 ksW : KittenState} {prop te : BitVec 32}
    (hE : E.Valid) (hsiW : K1PropStateInv E P ks0 prop te ksW)
    (hprop_lt : prop.toNat < te.toNat) :
    ∃ hprop_trl : prop.toNat < ksW.trl.length,
      let nl := ksW.trl[prop.toNat]'hprop_trl ^^^ 1#32
      nl.toNat < 2 * ksW.nv.toNat ∧ nl.toNat < ksW.whead.length ∧
      ksW.vals[nl.toNat]? = some 2#8 := by
  have hshW := kittenInv_shapes_at hE hsiW.inv hsiW.mv_eq
  have hclW := kittenInv_clauses_at hE hsiW.inv hsiW.mv_eq
  have hnvW := hclW.nv_le
  have hprop_lt_te : prop.toNat < ksW.trl_end.toNat := by rw [hsiW.te_eq]; exact hprop_lt
  have htrl_le : ksW.trl_end.toNat ≤ ksW.trl.length := by
    rw [hshW.trl_len]; have := hsiW.inv.assign.trl_end_le; omega
  have hprop_trl : prop.toNat < ksW.trl.length := Nat.lt_of_lt_of_le hprop_lt_te htrl_le
  let lit := ksW.trl[prop.toNat]'hprop_trl
  have hlit_mem : lit.toNat ∈ kittenTrailLits ksW := by
    have hm := kitten_mem_trailLits_of_lt hprop_lt_te htrl_le
    rwa [List.getElem?_eq_getElem hprop_trl, Option.getD_some] at hm
  have hlit_nv : lit.toNat < 2 * ksW.nv.toNat := hsiW.inv.assign.trl_lt _ hlit_mem
  let nl := lit ^^^ 1#32
  have hnl_eq : nl.toNat = lit.toNat ^^^ 1 := (k1_bv32_xor1_lt hlit_nv).1
  have hnl_nv : nl.toNat < 2 * ksW.nv.toNat := by rw [hnl_eq]; exact (k1_bv32_xor1_lt hlit_nv).2
  have hnl_wh : nl.toNat < ksW.whead.length := by rw [hshW.whead_len]; omega
  have hnl_f : ksW.vals[nl.toNat]? = some 2#8 := by
    have hs := (hsiW.sync prop.toNat hprop_lt_te).2
    rwa [List.getElem?_eq_getElem hprop_trl, Option.getD_some, ← hnl_eq] at hs
  exact ⟨hprop_trl, hnl_nv, hnl_wh, hnl_f⟩

private theorem k1_prop_wl_idx {E : KittenSub} {ks1 : KittenState} {w1 : BitVec 32} {w0 : Nat}
    (hE : E.Valid) (hsh1 : KittenState.ShapesOk E ks1) (hw0_nat : w1.toNat = w0)
    (hw0_len : w0 < ks1.wnext.length) :
    ks1.wnext.length = ks1.wblit.length ∧
    (w1 <<< (1 : Nat)).toNat = 2 * w1.toNat ∧
    ((w1 <<< (1 : Nat)) + 1#32).toNat = 2 * w1.toNat + 1 ∧
    (w1 <<< (1 : Nat)).toNat < (kittenInterleave ks1.wnext ks1.wblit).length ∧
    ((w1 <<< (1 : Nat)) + 1#32).toNat < (kittenInterleave ks1.wnext ks1.wblit).length := by
  have := kittenSub_maxCl_bounds hE
  have := hsh1.wnext_len
  have hwl_eq : ks1.wnext.length = ks1.wblit.length := hsh1.wnext_len.trans hsh1.wblit_len.symm
  have hshl_w : (w1 <<< (1 : Nat)).toNat = 2 * w1.toNat := by grind
  have hshl_w1 : ((w1 <<< (1 : Nat)) + 1#32).toNat = 2 * w1.toNat + 1 := by grind
  have hw_wl_ev : (w1 <<< (1 : Nat)).toNat < (kittenInterleave ks1.wnext ks1.wblit).length := by
    rw [kittenInterleave_length hwl_eq, hshl_w, hw0_nat]; omega
  have hw_wl_od :
      ((w1 <<< (1 : Nat)) + 1#32).toNat < (kittenInterleave ks1.wnext ks1.wblit).length := by
    rw [kittenInterleave_length hwl_eq, hshl_w1, hw0_nat]; omega
  exact ⟨hwl_eq, hshl_w, hshl_w1, hw_wl_ev, hw_wl_od⟩

private theorem k1_prop_wl_get {E : KittenSub} {ks1 : KittenState} {w1 : BitVec 32} {w0 : Nat}
    {wl0 : List (BitVec 32)} {hw_wl_ev : (w1 <<< (1 : Nat)).toNat < wl0.length}
    {hw_wl_od : ((w1 <<< (1 : Nat)) + 1#32).toNat < wl0.length}
    (hsh1 : KittenState.ShapesOk E ks1) (hwl_eq : ks1.wnext.length = ks1.wblit.length)
    (hshl_w : (w1 <<< (1 : Nat)).toNat = 2 * w1.toNat)
    (hshl_w1 : ((w1 <<< (1 : Nat)) + 1#32).toNat = 2 * w1.toNat + 1)
    (hw0_nat : w1.toNat = w0) (hw0_len : w0 < ks1.wnext.length) (hw0_mc : w0 < 2 * E.maxCl)
    (hwl0 : wl0 = kittenInterleave ks1.wnext ks1.wblit)
    (hbv_nv : (ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat < 2 * ks1.nv.toNat)
    (hnv1 : ks1.nv.toNat ≤ E.effV) :
    wl0[((w1 <<< (1 : Nat)) + 1#32).toNat]'hw_wl_od = ks1.wblit[w0]?.getD 0#32 ∧
    ks1.wnext[w0]?.getD 0#32 = wl0[(w1 <<< (1 : Nat)).toNat]'hw_wl_ev ∧
    ((wl0[((w1 <<< (1 : Nat)) + 1#32).toNat]'hw_wl_od) &&& 0x7FFFFFFF#32).toNat <
      ks1.vals.length := by
  have hwl_od_eq : wl0[((w1 <<< (1 : Nat)) + 1#32).toNat]'hw_wl_od =
      ks1.wblit[w0]'(by rw [hsh1.wblit_len]; exact hw0_mc) := by
    simp only [hwl0, hshl_w1, hw0_nat]; exact kittenInterleave_getElem_odd hwl_eq hw0_len
  have hwl_ev_eq : wl0[(w1 <<< (1 : Nat)).toNat]'hw_wl_ev = ks1.wnext[w0]'hw0_len := by
    simp only [hwl0, hshl_w, hw0_nat]; exact kittenInterleave_getElem_even hwl_eq hw0_len
  have hwb_eq : wl0[((w1 <<< (1 : Nat)) + 1#32).toNat]'hw_wl_od = ks1.wblit[w0]?.getD 0#32 := by
    rw [hwl_od_eq, List.getElem?_eq_getElem (by rw [hsh1.wblit_len]; exact hw0_mc),
      Option.getD_some]
  have hnxt_eq : ks1.wnext[w0]?.getD 0#32 = wl0[(w1 <<< (1 : Nat)).toNat]'hw_wl_ev := by
    rw [hwl_ev_eq, List.getElem?_eq_getElem hw0_len, Option.getD_some]
  have hbv_vals : ((wl0[((w1 <<< (1 : Nat)) + 1#32).toNat]'hw_wl_od) &&& 0x7FFFFFFF#32).toNat <
      ks1.vals.length := by rw [hwb_eq, hsh1.vals_len]; omega
  exact ⟨hwb_eq, hnxt_eq, hbv_vals⟩

private theorem k1_prop_predrain_loop {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {R : Mem 64 → Prop} {m : Mem 64}
    (Jbrk : Cont [i32, i64]) (hE : E.Valid)
    (hsi0 : K1PropStateInv E P ks ks.prop ks.trl_end ks)
    (hm : K1PropMem E kPtr (k1PropHdrState ks.prop ks.trl_end ks) ks R m)
    (hJbrk : ∀ pt m', m' = m ∧ K1PropStateInv E P ks pt.1 ks.trl_end ks → Jbrk pt m') :
    wp Γ Q X
      (Expr.group (sig := [[i32, i64]])
        (fun Js_1 => Blocks.cons (fun p =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
              args := (Arg.var p.fst, Arg.var ks.trl_end, ()) } fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
              fun p_2 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_2.fst, Arg.imm 4#64, ()) } fun p_3 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oTrl)), Arg.var p_3.fst, ()) }
              fun p_4 =>
            Expr.load i32 (Arg.var p_4.fst) fun ld =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.xor i32,
                args := (Arg.var ld, Arg.imm 1#32, ()) } fun p_5 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_5.fst, ()) }
              fun p_6 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_6.fst, Arg.imm 4#64, ()) } fun p_7 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)), Arg.var p_7.fst, ()) }
              fun p_8 =>
            Expr.load i32 (Arg.var p_8.fst) fun ld =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                args := (Arg.var ld, Arg.imm 4294967295#32, ()) } fun p_9 =>
            Expr.jnz (Arg.var p_9.fst)
              (Expr.jump Jbrk (Arg.var p.fst, Arg.var p.snd.fst, ()))
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var p.fst, Arg.imm 1#32, ()) } fun p_10 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p.snd.fst, Arg.imm 1#64, ()) } fun p =>
              Expr.jump Js_1.fst (Arg.var p_10.fst, Arg.var p.fst, ())))
            (Expr.jump Jbrk (Arg.var p.fst, Arg.var p.snd.fst, ()))) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var ks.prop, Arg.imm 0#64, ())) m := by
  have _hev := kittenSub_effV_bounds hE
  have _hsh := kittenInv_shapes_at hE hsi0.inv hsi0.mv_eq
  refine wp_while_state (ts := [i32, i64]) (α := BitVec 32 × BitVec 64)
    (fun st => (st.1, st.2, ()))
    (fun st => ks.trl_end.toNat - st.1.toNat)
    (fun st mW => mW = m ∧ K1PropStateInv E P ks st.1 ks.trl_end ks ∧
      K1PropMem E kPtr (k1PropHdrState ks.prop ks.trl_end ks) ks R mW) ?_ ?_
  · intro Lpre hLpre
    exact wp_jump_state (proj := fun st : BitVec 32 × BitVec 64 => (st.1, st.2, ()))
      (ks.prop, 0#64) rfl (hLpre _ m ⟨rfl, hsi0, hm⟩)
  · rintro Lpre ⟨prop0, ticks0⟩ mW ⟨hmEq, hsiPre, hmT⟩ hLpre
    dsimp only at hsiPre hmT ⊢
    rw [Blocks.get_here]
    sym =>
      fstep
      fstep
      · ftactic =>
          have hprop_lt : prop0.toNat < ks.trl_end.toNat := by assumption
          obtain ⟨hprop_trl, _, hnl_wh, _⟩ := k1_prop_nl_setup hE hsiPre hprop_lt
          let _nl := ks.trl[prop0.toNat]'hprop_trl ^^^ 1#32
          rw [k1p_pull3] at hmT
          generalize hRt :
            (array (t := i32) kPtr (kittenHdrWords (k1PropHdrState ks.prop ks.trl_end ks)) ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
              (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                (kittenInterleave ks.wnext ks.wblit) ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
              (kittenPropRest E kPtr ks ⋆ R))))))))))))) = R_t at hmT
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [← hRt, ← k1p_pull3, k1p_pull6] at hmT
              generalize hRwh :
                (array (t := i32) kPtr (kittenHdrWords (k1PropHdrState ks.prop ks.trl_end ks)) ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                  (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                    (kittenInterleave ks.wnext ks.wblit) ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                  (kittenPropRest E kPtr ks ⋆ R))))))))))))) = R_wh at hmT
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨hmEq, hsiPre⟩
                · ftactic =>
                    rw [← hRwh, ← k1p_pull6] at hmT
                    have hadd : (prop0 + 1#32).toNat = prop0.toNat + 1 := by
                      have := hsiPre.inv.assign.trl_end_le
                      have := (kittenInv_clauses_at hE hsiPre.inv hsiPre.mv_eq).nv_le
                      have := kittenSub_effV_bounds hE; grind
                    exact hLpre (prop0 + 1#32, ticks0 + 1#64) mW (by dsimp only; omega)
                      ⟨hmEq, { hsiPre with prop_le := by dsimp only; omega }, hmT⟩
      · ftactic =>
          exact hJbrk (prop0, ticks0, ()) mW ⟨hmEq, hsiPre⟩

c0_subexpr! k1PropMainLoopSub from kitten_propagate_body at
  [to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group]

private theorem k1_prop_main_loop {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {prop0 : BitVec 32} {ticks0 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hE : E.Valid)
    (hsiPre : K1PropStateInv E P ks prop0 ks.trl_end ks)
    (hm : K1PropMem E kPtr (k1PropHdrState ks.prop ks.trl_end ks) ks R m)
    (hQ : ∀ (confl : BitVec 32) (ks' : KittenState) (m' : Mem 64),
      KittenPropagatePost E P ks ks' confl → (kittenMem E kPtr ks' ⋆ R) m' → Q (confl, ()) m') :
    wp Γ Q X
      (k1PropMainLoopSub kPtr ks.trl_end
        (kPtr + BitVec.ofNat 64 (4 * E.oTrl))
        (kPtr + BitVec.ofNat 64 (4 * E.oVals))
        (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
        prop0 ticks0
        (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
        (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
        (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
        (kPtr + BitVec.ofNat 64 (4 * E.oArena))) m := by
  refine wp_while_state (ts := [i32, i32, i64]) (α := K1L0St)
    (fun st => (st.prop, st.te, st.ticks, ()))
    (fun st => st.ks.nv.toNat - st.prop.toNat)
    (fun st mW => K1PropStateInv E P ks st.prop st.te st.ks ∧
      st.ks.lvl = ks.lvl ∧
      K1PropMem E kPtr (k1PropHdrState ks.prop st.hdrTe st.ks) st.ks R mW) ?_ ?_
  · intro L0 hL0
    exact wp_jump_state (proj := fun st : K1L0St => (st.prop, st.te, st.ticks, ()))
      ⟨prop0, ks.trl_end, ticks0, ks.trl_end, ks⟩ rfl
      (hL0 _ m ⟨hsiPre, rfl, hm⟩)
  · rintro L0 ⟨prop, te, ticks, hdrTe, ksW⟩ mW ⟨hsiW, hklW, hmW⟩ hL0
    dsimp only at hsiW hklW hmW ⊢
    rw [Blocks.get_here]
    have hshW := kittenInv_shapes_at hE hsiW.inv hsiW.mv_eq
    have hclW := kittenInv_clauses_at hE hsiW.inv hsiW.mv_eq
    have hnvW := hclW.nv_le
    sym =>
      fstep
      fstep
      · ftactic =>
          have hprop_lt : prop.toNat < te.toNat := by assumption
          obtain ⟨hprop_trl, hnl_nv, hnl_wh, hnl_f⟩ := k1_prop_nl_setup hE hsiW hprop_lt
          let nl := ksW.trl[prop.toNat]'hprop_trl ^^^ 1#32
          rw [k1p_pull3] at hmW
          generalize hRt :
            (array (t := i32) kPtr (kittenHdrWords (k1PropHdrState ks.prop hdrTe ksW)) ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ksW.lvlArr ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ksW.rsn ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ksW.flags ⋆
              (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ksW.vals ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ksW.whead ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                (kittenInterleave ksW.wnext ksW.wblit) ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ksW.clOff ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ksW.clSz ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ksW.wtail ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ksW.units ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ksW.arena ⋆
              (kittenPropRest E kPtr ksW ⋆ R))))))))))))) = R_t at hmW
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [← hRt, ← k1p_pull3, k1p_pull6] at hmW
              generalize hRwh :
                (array (t := i32) kPtr
                  (kittenHdrWords (k1PropHdrState ks.prop hdrTe ksW)) ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ksW.lvlArr ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ksW.rsn ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ksW.trl ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ksW.flags ⋆
                  (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ksW.vals ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                    (kittenInterleave ksW.wnext ksW.wblit) ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ksW.clOff ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ksW.clSz ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ksW.wtail ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ksW.units ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ksW.arena ⋆
                  (kittenPropRest E kPtr ksW ⋆ R))))))))))))) = R_wh at hmW
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [← hRwh, ← k1p_pull6] at hmW
                  obtain ⟨chains0, wslot0, hwc0⟩ :=
                    K1WChainCursor.init hE hshW hnvW hsiW.inv.watches hnl_nv
                  refine wp_while_state (ts := [i32, i64, i64, i32, i32])
                    (α := K1L1St)
                    (fun st => (st.te1, st.tk1, st.vis1, st.prev1, st.w1, ()))
                    (fun st => st.todo.length)
                    (fun st m1 => K1PropStateInv E P ks prop st.te1 st.ks1 ∧
                      st.ks1.lvl = ks.lvl ∧ te.toNat ≤ st.te1.toNat ∧
                      st.ks1.vals[nl.toNat]? = some 2#8 ∧
                      K1WChainCursor st.ks1 nl.toNat st.chains st.wslot st.done st.todo
                        st.prev1 st.w1 ∧
                      K1PropMem E kPtr (k1PropHdrState ks.prop st.hdrTe st.ks1)
                        st.ks1 R m1) ?_ ?_
                  · intro L1 hL1
                    exact wp_jump_state
                      (proj := fun st : K1L1St =>
                        (st.te1, st.tk1, st.vis1, st.prev1, st.w1, ()))
                      ⟨chains0, wslot0, [], chains0[nl.toNat]?.getD [], te, ticks,
                        0#64, 0xFFFFFFFF#32, ksW.whead[nl.toNat]'hnl_wh, hdrTe, ksW⟩
                      rfl
                      (hL1 _ mW ⟨hsiW, hklW, Nat.le_refl _, hnl_f, by
                        rwa [List.getElem?_eq_getElem hnl_wh, Option.getD_some] at hwc0, hmW⟩)
                  · rintro L1 ⟨chains, wslot, done, todo, te1, tk1, vis1, prev1, w1,
                        hdrTe1, ks1⟩ m1 ⟨hsi1, hkl1, hte_le, hnl_f1, hwc1, hm1⟩ hL1
                    dsimp only at hsi1 hkl1 hte_le hnl_f1 hwc1 hm1 ⊢
                    rw [Blocks.get_here]
                    have hsh1 := kittenInv_shapes_at hE hsi1.inv hsi1.mv_eq
                    have hcl1 := kittenInv_clauses_at hE hsi1.inv hsi1.mv_eq
                    have hnv1 := hcl1.nv_le
                    have hnc1 := hcl1.nc_le
                    have hnl_lt1 : nl.toNat < 2 * ks1.nv.toNat := by
                      rw [hsi1.pres.nv, ← hsiW.pres.nv]; exact hnl_nv
                    sym =>
                      fstep
                      fstep
                      · ftactic =>
                          have hw_ne : w1 ≠ 0xFFFFFFFF#32 := by assumption
                          obtain ⟨w0, todo', hw0_len, rfl, hw_bn, hw0_nc, hw0_mc, hw0_nat,
                            hw0_div2, hws_lt, _hws_xor, hsz_ge, har_slot, hbv_nv, hbv_mem,
                            hbin_iff, hbin_eq, htail_wc⟩ :=
                            hwc1.step_unfold hE hnc1 hnl_lt1 hw_ne
                          have hwc_bn : K1WChainCursor ks1 nl.toNat chains wslot done
                              (w0 :: todo') prev1 (BitVec.ofNat 32 w0) := by
                            simpa [← hw_bn] using hwc1
                          obtain ⟨hwl_eq, hshl_w, hshl_w1, hw_wl_ev, hw_wl_od⟩ :=
                            k1_prop_wl_idx hE hsh1 hw0_nat hw0_len
                          obtain ⟨wl0, hwl0⟩ : ∃ wl0,
                              wl0 = kittenInterleave ks1.wnext ks1.wblit := ⟨_, rfl⟩
                          rw [k1p_pull7, ← hwl0] at hm1
                          rw [← hwl0] at hw_wl_ev hw_wl_od
                          generalize hRwl :
                            (array (t := i32) kPtr
                              (kittenHdrWords (k1PropHdrState ks.prop hdrTe1 ks1)) ⋆
                              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl))
                                ks1.lvlArr ⋆
                              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
                                ks1.rsn ⋆
                              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl))
                                ks1.trl ⋆
                              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags))
                                ks1.flags ⋆
                              (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals))
                                ks1.vals ⋆
                              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
                                ks1.whead ⋆
                              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
                                ks1.clOff ⋆
                              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
                                ks1.clSz ⋆
                              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
                                ks1.wtail ⋆
                              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits))
                                ks1.units ⋆
                              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena))
                                ks1.arena ⋆
                              (kittenPropRest E kPtr ks1 ⋆ R))))))))))))) = R_wl at hm1
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rw [← hRwl, ← k1p_pull7, hwl0, k1p_pull5] at hm1
                              generalize hRv :
                                (array (t := i32) kPtr
                                  (kittenHdrWords
                                    (k1PropHdrState ks.prop hdrTe1 ks1)) ⋆
                                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl))
                                    ks1.lvlArr ⋆
                                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
                                    ks1.rsn ⋆
                                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl))
                                    ks1.trl ⋆
                                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags))
                                    ks1.flags ⋆
                                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
                                    ks1.whead ⋆
                                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                                    (kittenInterleave ks1.wnext ks1.wblit) ⋆
                                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
                                    ks1.clOff ⋆
                                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
                                    ks1.clSz ⋆
                                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
                                    ks1.wtail ⋆
                                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits))
                                    ks1.units ⋆
                                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena))
                                    ks1.arena ⋆
                                  (kittenPropRest E kPtr ks1 ⋆ R))))))))))))) = R_v at hm1
                              obtain ⟨hwb_eq, hnxt_eq, hbv_vals⟩ := k1_prop_wl_get
                                hsh1 hwl_eq hshl_w hshl_w1 hw0_nat hw0_len hw0_mc hwl0
                                hbv_nv hnv1
                              have hbv_vals' :
                                  (wl0[((w1 <<< (1 : Nat)) + 1#32).toNat]'hw_wl_od
                                  &&& 2147483647#32).toNat < ks1.vals.length := hbv_vals
                              have hwc1' : K1WChainCursor ks1 nl.toNat chains wslot
                                  (done ++ [w0]) todo' w1
                                  (wl0[(w1 <<< (1 : Nat)).toNat]'hw_wl_ev) := by
                                have hwc' := k1WatchSkip_cursor hE hsh1 hwc_bn hw0_len
                                rw [← hnxt_eq, hw_bn]; exact hwc'
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    rw [← hRv, ← k1p_pull5] at hm1
                                    exact hL1 ⟨chains, wslot, done ++ [w0], todo', te1,
                                      tk1, vis1 + 1#64, w1,
                                      wl0[(w1 <<< (1 : Nat)).toNat]'hw_wl_ev,
                                      hdrTe1, ks1⟩ m1 (Nat.lt_succ_self _)
                                      ⟨hsi1, hkl1, hte_le, hnl_f1, hwc1', hm1⟩
                                · ftactic =>
                                    rw [← hRv, ← k1p_pull5] at hm1
                                    have hc_nb0 :
                                        ¬wl0[((w1 <<< (1 : Nat)) + 1#32).toNat]'hw_wl_od &&&
                                          0x80000000#32 = 0#32 := by assumption
                                    have hblit_nb :
                                        ¬ks1.wblit[w0]?.getD 0#32 &&& 0x80000000#32 =
                                          0#32 := by
                                      rwa [← hwb_eq]
                                    have hbv_eq :
                                        (wl0[((w1 <<< (1 : Nat)) + 1#32).toNat]'hw_wl_od &&&
                                          0x7FFFFFFF#32) =
                                          (ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32) := by
                                      rw [hwb_eq]
                                    have hc2 : BitVec.setWidth 32
                                        (ks1.vals[((wl0[((w1 <<< (1 : Nat)) +
                                          1#32).toNat]'hw_wl_od)
                                          &&& 0x7FFFFFFF#32).toNat]'hbv_vals) =
                                        BitVec.ofNat 32 2 := by assumption
                                    have hbv_f : ks1.vals[(ks1.wblit[w0]?.getD 0#32 &&&
                                        0x7FFFFFFF#32).toNat]? = some 2#8 := by
                                      have hu2 := k1_u8_of_sw32 (by decide) hc2
                                      rw [← hbv_eq, List.getElem?_eq_getElem hbv_vals, hu2]
                                    obtain ⟨hprop1_le, hcid_ne, hcid_nc, hconfl⟩ :=
                                      k1_prop_bin_confl_hyps hE hsi1 hw0_nc hws_lt hw0_div2
                                        (by omega) har_slot hbin_iff hbin_eq hnl_f1
                                        hblit_nb hbv_f
                                    exact k1_prop_tail_commit (tk := tk1)
                                      (vis := vis1 + 1#64) hE
                                      { hsi1 with prop_le := hprop1_le }
                                      (by
                                        change KittenWChain ks1.wnext
                                          (wl0[(w1 <<< (1 : Nat)).toNat]'hw_wl_ev) todo'
                                        rw [← hnxt_eq]; exact htail_wc)
                                      (fun h => absurd h hcid_ne)
                                      (fun _ => ⟨hcid_nc, hconfl⟩) hm1 hQ
                                · ftactic =>
                                    rw [← hRv, ← k1p_pull5] at hm1
                                    obtain ⟨bv, hbv_def⟩ : ∃ bv, bv =
                                        wl0[((w1 <<< (1 : Nat)) + 1#32).toNat]'hw_wl_od &&&
                                          0x7FFFFFFF#32 := ⟨_, rfl⟩
                                    have hbv_vals_bv : bv.toNat < ks1.vals.length := by
                                      rw [hbv_def]; exact hbv_vals
                                    have hc_nb0 :
                                        ¬wl0[((w1 <<< (1 : Nat)) + 1#32).toNat]'hw_wl_od &&&
                                          0x80000000#32 = 0#32 := by assumption
                                    have hblit_nb :
                                        ¬ks1.wblit[w0]?.getD 0#32 &&& 0x80000000#32 =
                                          0#32 := by
                                      rwa [← hwb_eq]
                                    have hbv_eq : bv =
                                        (ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32) := by
                                      rw [hbv_def, hwb_eq]
                                    have hc1 : BitVec.setWidth 32
                                        (ks1.vals[bv.toNat]'hbv_vals_bv) ≠
                                        BitVec.ofNat 32 1 := by
                                      have hraw : BitVec.setWidth 32
                                          (ks1.vals[(wl0[((w1 <<< (1 : Nat)) +
                                            1#32).toNat]'hw_wl_od
                                            &&& 0x7FFFFFFF#32).toNat]'hbv_vals) ≠
                                          BitVec.ofNat 32 1 := by assumption
                                      simpa only [hbv_def] using hraw
                                    have hc2 : BitVec.setWidth 32
                                        (ks1.vals[bv.toNat]'hbv_vals_bv) ≠
                                        BitVec.ofNat 32 2 := by
                                      have hraw : BitVec.setWidth 32
                                          (ks1.vals[(wl0[((w1 <<< (1 : Nat)) +
                                            1#32).toNat]'hw_wl_od
                                            &&& 0x7FFFFFFF#32).toNat]'hbv_vals) ≠
                                          BitVec.ofNat 32 2 := by assumption
                                      simpa only [hbv_def] using hraw
                                    obtain ⟨hbv_nv', hbv_0, hl0, hcid_ne, hcid_ok'⟩ :=
                                      k1_prop_bin0_setup hE hsi1 hw0_nc hws_lt hw0_div2
                                        har_slot hbv_eq hbv_nv hbv_mem hbin_iff hbin_eq
                                        hnl_lt1 hnl_f1 hblit_nb hc1 hc2
                                    refine wp_join_group (ts := [i32])
                                      (fun arg m2 => ∃ (ks' : KittenState)
                                        (hdrTe' : BitVec 32) (wslot' : Nat → Nat),
                                        arg.1 = ks'.trl_end ∧
                                        K1PropStateInv E P ks prop ks'.trl_end ks' ∧
                                        te1.toNat ≤ ks'.trl_end.toNat ∧
                                        ks'.vals[nl.toNat]? = some 2#8 ∧
                                        K1WChainCursor ks' nl.toNat chains wslot'
                                          (done ++ [w0]) todo' w1
                                          (wl0[(w1 <<< (1 : Nat)).toNat]'hw_wl_ev) ∧
                                        K1PropMem E kPtr
                                          (k1PropHdrState ks.prop hdrTe' ks')
                                          ks' R m2) ?_ ?_
                                    · rintro _ ⟨te2, ⟨⟩⟩ m2
                                        ⟨ks', hdrTe', wslot', rfl, hsi', hte',
                                         hnl', hwc'', hm'⟩
                                      rw [Blocks.get_here]
                                      exact hL1 ⟨chains, wslot', done ++ [w0], todo',
                                        ks'.trl_end, tk1, vis1 + 1#64, w1,
                                        wl0[(w1 <<< (1 : Nat)).toNat]'hw_wl_ev,
                                        hdrTe', ks'⟩ m2 (Nat.lt_succ_self _)
                                        ⟨hsi', hsi'.pres.lvl, Nat.le_trans hte_le hte',
                                         hnl', hwc'', hm'⟩
                                    · intro Js hJs
                                      sym =>
                                        fstep; fstep; fstep; fstep; fstep
                                        · ftactic =>
                                            have hbv_g : ∀ h,
                                                (wl0[((w1 <<< (1 : Nat)) + 1#32).toNat]'h &&&
                                                  (2147483647 : BitVec 32)) = bv :=
                                              fun _ => hbv_def.symm
                                            rw [hbv_g _]; repeat rw [hbv_g _]
                                            exact k1_prop_assign_or_call (ks0 := ks)
                                              (ks := ks1) Js hAssign hE hsi1 hnl_lt1 hnl_f1
                                              hwc1' hbv_nv' hbv_0 hl0 hcid_ne hcid_ok' hm1
                                              fun ks' hdrTe' wslot' m' hsi' hte'
                                                hnl' hwc'' hm' =>
                                                hJs _ m' ⟨ks', hdrTe', wslot',
                                                  rfl, hsi', hte', hnl', hwc'', hm'⟩
                                        · ftactic =>
                                            have hbv_ne0 :
                                                ks1.vals[bv.toNat]'hbv_vals_bv ≠ 0#8 :=
                                              fun h => by
                                                have hraw : BitVec.setWidth 32
                                                    (ks1.vals[(wl0[((w1 <<< (1 : Nat)) +
                                                      1#32).toNat]'hw_wl_od &&&
                                                      0x7FFFFFFF#32).toNat]'hbv_vals) ≠
                                                    BitVec.ofNat 32 0 := by assumption
                                                have hc0 : BitVec.setWidth 32
                                                    (ks1.vals[bv.toNat]'hbv_vals_bv) ≠
                                                    BitVec.ofNat 32 0 := by
                                                  simpa only [hbv_def] using hraw
                                                apply hc0; rw [h]; decide
                                            rw [List.getElem?_eq_getElem hbv_vals_bv] at hbv_0
                                            exact absurd (Option.some.inj hbv_0) hbv_ne0
                                · ftactic =>
                                    rw [← hRv, ← k1p_pull5] at hm1
                                    have hc_b0 :
                                        wl0[((w1 <<< (1 : Nat)) + 1#32).toNat]'hw_wl_od &&&
                                          0x80000000#32 = 0#32 := by assumption
                                    have hsz_ne2 :
                                        kittenClauseSize ks1 (w1.toNat / 2) ≠ 2 := by
                                      rw [hw0_nat]; intro h; rw [← hbin_iff, ← hwb_eq] at h
                                      exact h hc_b0
                                    dsimp only
                                    exact k1_prop_nonbin_load L1 hAssign hE hsi1
                                      (by omega) hnl_lt1 hnl_f1 hw_ne
                                      (by rw [hw0_nat]; exact hwc1)
                                      (by rw [hw0_nat]; exact hw0_len)
                                      (by rw [hw0_nat]; omega)
                                      (by rw [hw0_nat]; exact hw0_mc)
                                      (by rw [hw0_nat]; exact hws_lt) rfl
                                      (by
                                        change wl0[(w1 <<< (1 : Nat)).toNat]'hw_wl_ev =
                                            ks1.wnext[w1.toNat]?.getD 0#32
                                        rw [hw0_nat]; exact hnxt_eq.symm)
                                      (by
                                        change KittenWChain ks1.wnext
                                          (wl0[(w1 <<< (1 : Nat)).toNat]'hw_wl_ev) todo'
                                        rw [← hnxt_eq]; exact htail_wc)
                                      (by rw [hw0_nat]; exact hsz_ge) hsz_ne2
                                      (by rw [hw0_nat]; exact har_slot) hm1 hQ
                                      (fun chains' wslot' done' prev' ks' hdrTe' m'
                                        hsi' hte' hnl' hwc' hm' =>
                                        hL1 ⟨chains', wslot', done', todo',
                                          ks'.trl_end, tk1 + 1#64, vis1 + 1#64,
                                          prev', wl0[(w1 <<< (1 : Nat)).toNat]'hw_wl_ev,
                                          hdrTe', ks'⟩ m' (Nat.lt_succ_self _)
                                          ⟨hsi', hsi'.pres.lvl, Nat.le_trans hte_le hte',
                                           hnl', hwc', hm'⟩)
                      · ftactic =>
                          have hw_eq : w1 = 0xFFFFFFFF#32 := by assumption
                          obtain ⟨hprop1_le, hdec⟩ :=
                            k1_prop_l1_exit_hyps hsiW hsi1 (by omega)
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact hL0 ⟨prop + 1#32, te1,
                                tk1 + (vis1 >>> (4#64 : BitVec 64)) + 1#64,
                                hdrTe1, ks1⟩ m1
                                hdec ⟨{ hsi1 with prop_le := hprop1_le }, hkl1, hm1⟩
      · ftactic =>
          have hpe_ge : ¬ prop.toNat < te.toNat := by assumption
          have hprop_eq_te : prop = te := BitVec.eq_of_toNat_eq (by
            have := hsiW.prop_le; rw [hsiW.te_eq] at this; omega)
          dsimp only
          generalize hRh :
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ksW.lvlArr ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ksW.rsn ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ksW.trl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ksW.flags ⋆
              (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ksW.vals ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ksW.whead ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                (kittenInterleave ksW.wnext ksW.wblit) ⋆ (array (t := i32)
                (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ksW.clOff ⋆ (array (t := i32)
                (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ksW.clSz ⋆ (array (t := i32)
                (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ksW.wtail ⋆ (array (t := i32)
                (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ksW.units ⋆ (array (t := i32)
                (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ksW.arena ⋆
                (kittenPropRest E kPtr ksW ⋆ R))))))))))))) = R_h at hmW
          exact k1_prop_commit hE hsiW hprop_eq_te hmW
            fun tk' m' hpost hm' => by
              rw [← hRh] at hm'
              change K1PropMem E kPtr { ksW with prop := prop, ticks := tk' }
                { ksW with prop := prop, ticks := tk' } R m' at hm'
              rw [← kittenMem_eq_prop_fr] at hm'
              exact hQ _ _ _ hpost hm'

public theorem kitten_propagate_wp (Γ : Env)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (_hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec) :
    ∀ args m Q X, kittenPropagateSpec args m Q X →
      Func.wp Γ kitten_propagate_body args m Q X := by
  rintro ⟨kPtr, ⟨⟩⟩ m Q X ⟨E, P, ks, R, ⟨hE, hinv, hmv, hsync⟩, hm, hQ⟩
  have hev := kittenSub_effV_bounds hE
  have hmc := kittenSub_maxCl_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have hsi0 := K1PropStateInv.init hinv hmv hsync
  have hm_orig := hm
  rw [kittenMem_eq_prop_fr] at hm
  unfold Func.wp kitten_propagate_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hc : ((kittenHdrWords ks)[16 / 4]'(by rw [hkh]; decide)).toNat ≤
            ((kittenHdrWords ks)[12 / 4]'(by rw [hkh]; decide)).toNat := by assumption
        have hpe : ks.trl_end.toNat ≤ ks.prop.toNat := by
          dsimp only [kittenHdrWords] at hc; exact hc
        have hpe_le := hinv.assign.prop_le
        have hpost := k1_prop_post_of (tk' := ks.ticks) hE hsi0
          (fun _ => BitVec.eq_of_toNat_eq (by omega)) (fun h => absurd rfl h)
        exact hQ 0xFFFFFFFF#32 ks m hpost hm_orig
    · ftactic =>
        rw [show (kittenHdrWords ks)[12 / 4]'(by rw [hkh]; decide) = ks.prop from rfl,
          show (kittenHdrWords ks)[16 / 4]'(by rw [hkh]; decide) = ks.trl_end from rfl,
          show (kittenHdrWords ks)[84 / 4]'(by rw [hkh]; decide) = E.mv32 from hmv,
          k1_ptr_trl kPtr hE, k1_ptr_vals_of_trl kPtr hE, k1_ptr_whead_step kPtr hE]
        refine wp_join_group (ts := [i32, i64])
          (fun pt mPre => mPre = m ∧ K1PropStateInv E P ks pt.1 ks.trl_end ks)
          (?_) (fun Jbrk hJbrk => k1_prop_predrain_loop Jbrk hE hsi0 hm hJbrk)
        rintro _ ⟨prop0, ticks0, ⟨⟩⟩ _ ⟨rfl, hsiPre⟩
        dsimp only at hsiPre ⊢
        rw [Blocks.get_here]
        sym =>
          fstep
          fstep
          · ftactic =>
              have hge : ks.trl_end.toNat ≤ prop0.toNat := by assumption
              have hprop_eq : prop0 = ks.trl_end :=
                BitVec.eq_of_toNat_eq (by have := hsiPre.prop_le; omega)
              dsimp only
              have hmC : K1PropMem E kPtr ks ks R _ := hm
              unfold K1PropMem at hmC
              generalize hRh :
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                  (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                    (kittenInterleave ks.wnext ks.wblit) ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                  (kittenPropRest E kPtr ks ⋆ R))))))))))))) = R_h at hmC
              exact k1_prop_predrain_commit hE hsiPre hprop_eq hmC
                fun tk' m' hpost hm' => by
                  rw [← hRh] at hm'
                  change K1PropMem E kPtr { ks with prop := prop0, ticks := tk' }
                    { ks with prop := prop0, ticks := tk' } R m' at hm'
                  rw [← kittenMem_eq_prop_fr] at hm'
                  exact hQ _ _ _ hpost hm'
          · ftactic =>
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [show (kittenHdrWords ks)[92 / 4]'(by rw [hkh]; decide) = E.mc32 from
                      hcl.max_cl_eq,
                    k1_ptr_wlink_step kPtr hE, k1_ptr_cloff_step kPtr hE,
                    k1_ptr_clsz_step kPtr hE, k1_ptr_wtail_step kPtr hE,
                    k1_ptr_arena_of_wtail kPtr hE]
                  exact k1_prop_main_loop hAssign hE hsiPre hm hQ
end LeanQbe.T.Examples.Kissat.Proofs.Kitten
