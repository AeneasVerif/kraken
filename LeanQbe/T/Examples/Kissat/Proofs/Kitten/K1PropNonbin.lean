/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_propagate
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1PropHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc Non-Binary Watch Helper for `kitten_propagate` (`Proofs.Kitten.K1PropNonbin`)

Contains `k1PropRelocExpr`/`k1_prop_reloc`, `k1PropNonbinTailExpr`/`k1_prop_nonbin_tail`, and
`k1PropNonbinExpr`/`k1_prop_nonbin` (`0` `Proof.*` imports, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T LeanQbe.T.C0HeadStep
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Watch Relocation Sub-Block (`k1_prop_reloc`) -/

@[expose, reducible] public def k1PropRelocExpr
    (L1 : Cont [i32, i32, i64, i64, i32, i32]) (E : KittenSub) (kPtr cl : BitVec 64)
    (te1 un1 : BitVec 32) (tk1 vis1 : BitVec 64)
    (prev1 w1 nl slot ri repl other nxt : BitVec 32) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var slot, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var cl, Arg.var p.fst, ()) } fun p =>
  Expr.store (Arg.var (t := i32) repl) (Arg.var p.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ri, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
      fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var cl, Arg.var p.fst, ()) }
      fun p =>
    Expr.store (Arg.var (t := i32) nl) (Arg.var p.fst)
      (Expr.group (sig := [[]])
        (fun _Js_1 => Blocks.cons (fun _p =>
          Expr.let_
            { sig := [i32], code := OpCode.zext 32 64,
              args := (Arg.var (w1 <<< (1 : BitVec 32)), ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) }
            fun p =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var repl, ()) }
            fun p_109 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_109.fst, Arg.imm 4, ()) } fun p_110 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)), Arg.var p_110.fst, ()) }
            fun p_111 =>
          Expr.load i32 (Arg.var p_111.fst) fun ld_12 =>
          Expr.store (Arg.var ld_12) (Arg.var p.fst)
            (Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var (w1 <<< (1 : BitVec 32)), Arg.imm 1, ()) } fun p =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) }
              fun p =>
            Expr.store (Arg.var (t := i32) other) (Arg.var p.fst)
              (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var repl, ()) }
                fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)), Arg.var p.fst, ()) }
                fun p =>
              Expr.store (Arg.var (t := i32) w1) (Arg.var p.fst)
                (Expr.jump L1 (Arg.var te1, Arg.var un1, Arg.var tk1,
                  Arg.var (vis1 + 1#64), Arg.var prev1, Arg.var (t := i32) nxt, ()))))) Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
            args := (Arg.var prev1, Arg.imm 4294967295, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nl, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)), Arg.var p.fst, ()) }
            fun p =>
          Expr.store (Arg.var (t := i32) nxt) (Arg.var p.fst) (Expr.jump Js.fst ()))
          (Expr.let_
            { sig := [i32, i32], code := OpCode.shl i32,
              args := (Arg.var prev1, Arg.imm 1, ()) } fun p =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) }
            fun p =>
          Expr.store (Arg.var (t := i32) nxt) (Arg.var p.fst) (Expr.jump Js.fst ()))))

public theorem k1_prop_reloc {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr cl : BitVec 64} {ks0 ks1 : KittenState}
    {prop te1 un1 prev1 w1 nl slot off ri repl other nxt : BitVec 32} {tk1 vis1 : BitVec 64}
    {chains : List (List Nat)} {done todo' : List Nat}
    {Rfr : Mem 64 → Prop} {m : Mem 64}
    (L1 : Cont [i32, i32, i64, i64, i32, i32])
    (hE : E.Valid) (hsi : K1PropStateInv E P ks0 prop te1 un1 ks1)
    (hnl_lt : nl.toNat < 2 * ks1.nv.toNat) (hnl_f : ks1.vals[nl.toNat]? = some 2#8)
    (_hw_ne : w1 ≠ 0xFFFFFFFF#32)
    (hwc : K1WChainCursor ks1 nl.toNat chains done (w1.toNat :: todo') prev1 w1)
    (hw0_len : w1.toNat < ks1.wnext.length)
    (hw0_nc : w1.toNat / 2 < ks1.nc.toNat) (hw0_mc : w1.toNat < 2 * E.maxCl)
    (hslot_eq : slot = (w1 &&& 1#32))
    (hoff_eq : off = ks1.clOff[w1.toNat / 2]?.getD 0#32)
    (hcl_eq : cl = kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.setWidth 64 off * 4)
    (hnxt_eq : nxt = ks1.wnext[w1.toNat]?.getD 0#32)
    (hother_eq : other =
      ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + (w1.toNat % 2 ^^^ 1)]?.getD 0#32)
    (hri_ge : 2 ≤ ri.toNat) (hri_lt : ri.toNat < kittenClauseSize ks1 (w1.toNat / 2))
    (hrepl_eq : repl = ks1.arena[off.toNat + ri.toNat]?.getD 0#32)
    (hrepl_nv : ks1.vals[repl.toNat]? ≠ some 2#8)
    (hm : K1PropMem E kPtr ks0 ks1 Rfr m)
    (hL1 : ∀ (chains' : List (List Nat)) (ks' : KittenState) (m' : Mem 64),
      K1PropStateInv E P ks0 prop te1 un1 ks' →
      ks'.vals[nl.toNat]? = some 2#8 →
      K1WChainCursor ks' nl.toNat chains' done todo' prev1 nxt →
      K1PropMem E kPtr ks0 ks' Rfr m' →
      L1 (te1, un1, tk1, vis1 + 1#64, prev1, nxt, ()) m') :
    wp Γ Q X (k1PropRelocExpr L1 E kPtr cl te1 un1 tk1 vis1 prev1 w1 nl slot ri repl other
      nxt) m := by
  have hev := kittenSub_effV_bounds hE
  have hmc := kittenSub_maxCl_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hsh := kittenInv_shapes_at hE hsi.inv hsi.mv_eq
  have hcl := kittenInv_clauses_at hE hsi.inv hsi.mv_eq
  have hwf_c := hcl.cl_wf _ hw0_nc
  have hal := hcl.alen_le
  have hnv := hcl.nv_le
  have hnc := hcl.nc_le
  have hoff_nat : off.toNat = kittenClauseOff ks1 (w1.toNat / 2) := by rw [hoff_eq]; rfl
  have hsz_ge : 2 ≤ kittenClauseSize ks1 (w1.toNat / 2) := by omega
  have hslot_lt : w1.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  have hslot_nat : slot.toNat = w1.toNat % 2 := by
    rw [hslot_eq, BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hcap_s : off.toNat + slot.toNat < E.acap := by rw [hoff_nat, hslot_nat]; omega
  have hcap_r : off.toNat + ri.toNat < E.acap := by rw [hoff_nat]; omega
  have har_len : ks1.arena.length = E.acap := hsh.arena_len
  have hrepl_ar : off.toNat + ri.toNat < ks1.arena.length := by rw [har_len]; exact hcap_r
  have hrepl_mem : repl.toNat ∈ kittenClauseLits ks1 (w1.toNat / 2) := by
    rw [hrepl_eq, hoff_nat, kitten_mem_clauseLits_iff (by rw [har_len]; omega)]
    exact ⟨ri.toNat, hri_lt, rfl⟩
  have hrepl_nv_lt := hwf_c.2.2.1 _ hrepl_mem
  have hrepl_ne : repl.toNat ≠ nl.toNat := fun h => by
    rw [h] at hrepl_nv; exact hrepl_nv hnl_f
  have hw_bn : BitVec.ofNat 32 w1.toNat = w1 := by simp
  have hwc_bn : K1WChainCursor ks1 nl.toNat chains done (w1.toNat :: todo') prev1
      (BitVec.ofNat 32 w1.toNat) := by simpa [hw_bn] using hwc
  obtain ⟨hinv', chains', hwc'⟩ :=
    k1WatchReloc_preserves hsi.inv hnl_lt hwc_bn hri_ge hri_lt hE.1 hrepl_ne hother_eq
      (by rw [← hoff_nat]; exact hrepl_eq)
  have hnl_bn : BitVec.ofNat 32 nl.toNat = nl := by simp
  have hsi' := hsi.reloc hinv' hsi.mv_eq hsi.sync
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by
      have htl := k1_reloc_tailEq (kittenTailEq_refl E.cap ks1) hnl_lt hrepl_nv_lt
        (arOff := off.toNat) (slot := w1.toNat % 2) (ri := ri.toNat) (prev := prev1)
        (w := BitVec.ofNat 32 w1.toNat) (repl := repl) (other := other) (nxt := nxt)
      simpa [hw_bn, hnxt_eq, hnl_bn, hoff_nat] using htl)
    rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl
  let ar' := (ks1.arena.set (off.toNat + w1.toNat % 2) repl).set
    (off.toNat + ri.toNat) (BitVec.ofNat 32 nl.toNat)
  let wh1 := if prev1 = 0xFFFFFFFF#32 then ks1.whead.set nl.toNat nxt else ks1.whead
  let wn1 := if prev1 = 0xFFFFFFFF#32 then ks1.wnext else ks1.wnext.set prev1.toNat nxt
  let ks1r : KittenState := { ks1 with arena := ar', whead := wh1, wnext := wn1 }
  have har'_eq : (ks1.arena.set (off.toNat + slot.toNat) repl).set (off.toNat + ri.toNat) nl =
      ar' := by
    dsimp only [ar']; rw [hslot_nat, hnl_bn]
  have ha_s_len : (off.toNat + slot.toNat) < ks1.arena.length := by rw [har_len]; exact hcap_s
  have ha_r_len : (off.toNat + ri.toNat) <
      (ks1.arena.set (off.toNat + slot.toNat) repl).length := by
    rw [List.length_set, har_len]; exact hcap_r
  dsimp only [k1PropRelocExpr]; rw [hcl_eq]
  dsimp only [K1PropMem] at hm
  rw [k1p_pull10] at hm
  generalize hRa :
    (array (t := i32) kPtr (kittenHdrWords ks0) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks1.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks1.rsn ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks1.trl ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks1.flags ⋆
      (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks1.vals ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks1.whead ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        (kittenInterleave ks1.wnext ks1.wblit) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks1.clOff ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks1.clSz ⋆
      (kittenPropRest E kPtr ks1 ⋆ Rfr))))))))))) = R_a at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i hpk0 _ _ _ _ pk_h _ hm_ar
      have h4s : (4 * off.toNat + 4 * slot.toNat) / 4 = off.toNat + slot.toNat := by omega
      have h4r : (4 * off.toNat + 4 * ri.toNat) / 4 = off.toNat + ri.toNat := by omega
      rw [pk_h, hpk0, h4s, h4r, har'_eq, ← hRa, ← k1p_pull10] at hm_ar
      have hwh_len : nl.toNat < ks1.whead.length := by rw [hsh.whead_len]; omega
      have hprv_lt : prev1 ≠ 0xFFFFFFFF#32 → prev1.toNat < ks1.wnext.length := fun hp => by
        rcases hwc.prev_rel with ⟨_, hpf, _⟩ | ⟨_, u, _, hp_eq, hu_len, _⟩
        · exact absurd hpf hp
        · rw [hsh.wnext_len] at hu_len ⊢
          have hu32 : u < 2 ^ 32 := by omega
          rw [hp_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32]; exact hu_len
      have hshl_w : (w1 <<< 1#32).toNat = 2 * w1.toNat := by
        rw [show (w1 <<< 1#32) = w1 <<< (1 : Nat) from rfl, BitVec.toNat_shiftLeft,
          Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
        omega
      have hshl_w1 : (w1 <<< 1#32 + 1#32).toNat = 2 * w1.toNat + 1 := by
        rw [BitVec.toNat_add, hshl_w, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hwl_eq : ks1.wnext.length = ks1.wblit.length := hsh.wnext_len.trans hsh.wblit_len.symm
      rw [k1p_pull7, k1p_pull7] at hm_ar
      generalize hRw :
        (array (t := i32) kPtr (kittenHdrWords ks0) ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks1.lvlArr ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks1.rsn ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks1.trl ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks1.flags ⋆
          (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks1.vals ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks1.clOff ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks1.clSz ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar' ⋆
          (kittenPropRest E kPtr ks1 ⋆ Rfr)))))))))) = R_w at hm_ar
      refine wp_join0 (fun m1 =>
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) wh1 ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
            (kittenInterleave wn1 ks1.wblit) ⋆ R_w)) m1) ?_ ?_
      · intro _Js m1 hm1
        rw [Blocks.get_here]
        have hwl1_len : ks1r.wnext.length = ks1r.wblit.length := by
          dsimp only [ks1r, wn1]; split <;> simp [hsh.wnext_len, hsh.wblit_len]
        have hrepl_wh1 : repl.toNat < wh1.length := by
          dsimp only [wh1]; split <;> simp [hsh.whead_len] <;> omega
        have hw_wn1 : w1.toNat < wn1.length := by
          dsimp only [wn1]; split <;> simp [hw0_len]
        have hw_wl1_even : (w1 <<< 1#32).toNat <
            (kittenInterleave wn1 ks1.wblit).length := by
          rw [kittenInterleave_length hwl1_len, hshl_w]
          change _ < 2 * wn1.length
          dsimp only [wn1]; split <;> simp [hsh.wnext_len] <;> omega
        have hw_wl1_odd : (w1 <<< 1#32 + 1#32).toNat <
            (kittenInterleave wn1 ks1.wblit).length := by
          rw [kittenInterleave_length hwl1_len, hshl_w1]
          change _ < 2 * wn1.length
          dsimp only [wn1]; split <;> simp [hsh.wnext_len] <;> omega
        obtain ⟨wl1, hwl1⟩ : ∃ wl1, wl1 = kittenInterleave wn1 ks1.wblit := ⟨_, rfl⟩
        rw [← hwl1] at hm1 hw_wl1_even hw_wl1_odd
        rw [k1p_pull1] at hm1
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i hpk1 _ _ _ _ hpk2 _ _ m_f _ hpk3 _ hm_f
            rw [hpk3, hpk2, hpk1, hwl1, ← k1p_pull1] at hm_f
            have hev_wl : (kittenInterleave wn1 ks1.wblit).set (w1 <<< 1#32).toNat
                (wh1[repl.toNat]'hrepl_wh1) =
                kittenInterleave (wn1.set w1.toNat (wh1[repl.toNat]'hrepl_wh1)) ks1.wblit := by
              rw [hshl_w]; exact kittenInterleave_set_even _ hwl1_len hw_wn1
            have hodd_wl : (kittenInterleave (wn1.set w1.toNat (wh1[repl.toNat]'hrepl_wh1))
                ks1.wblit).set (w1 <<< 1#32 + 1#32).toNat other =
                kittenInterleave (wn1.set w1.toNat (wh1[repl.toNat]'hrepl_wh1))
                  (ks1.wblit.set w1.toNat other) := by
              rw [hshl_w1]
              exact kittenInterleave_set_odd _ (by dsimp only [ks1r] at hwl1_len; simp [hwl1_len])
                (by simp [hw_wn1])
            have hwh_get : wh1[repl.toNat]'hrepl_wh1 = wh1[repl.toNat]?.getD 0#32 := by
              rw [List.getElem?_eq_getElem hrepl_wh1, Option.getD_some]
            rw [← hRw, ← k1p_pull7, ← k1p_pull7] at hm_f
            have hhm' : K1PropMem E kPtr ks0 (kittenWatchStep0 ks1r w1 repl other) Rfr m_f := by
              rw [hev_wl, hodd_wl, hwh_get] at hm_f
              exact hm_f
            have hks_base_eq : ({ ks1 with
                whead := if prev1 = 0xFFFFFFFF#32 then ks1.whead.set nl.toNat
                    (ks1.wnext[w1.toNat]?.getD 0#32)
                  else ks1.whead,
                wnext := if prev1 = 0xFFFFFFFF#32 then ks1.wnext
                  else ks1.wnext.set prev1.toNat (ks1.wnext[w1.toNat]?.getD 0#32),
                arena := (ks1.arena.set (kittenClauseOff ks1 (w1.toNat / 2) + w1.toNat % 2)
                  repl).set
                  (kittenClauseOff ks1 (w1.toNat / 2) + ri.toNat) (BitVec.ofNat 32 nl.toNat) } :
                KittenState) = ks1r := by
              dsimp only [ks1r, wh1, wn1, ar']; rw [← hnxt_eq, ← hoff_nat]
            have hks_eq : kittenWatchStep0 { ks1 with
                whead := if prev1 = 0xFFFFFFFF#32 then ks1.whead.set nl.toNat
                    (ks1.wnext[w1.toNat]?.getD 0#32)
                  else ks1.whead,
                wnext := if prev1 = 0xFFFFFFFF#32 then ks1.wnext
                  else ks1.wnext.set prev1.toNat (ks1.wnext[w1.toNat]?.getD 0#32),
                arena := (ks1.arena.set (kittenClauseOff ks1 (w1.toNat / 2) + w1.toNat % 2)
                  repl).set
                  (kittenClauseOff ks1 (w1.toNat / 2) + ri.toNat) (BitVec.ofNat 32 nl.toNat) }
                (BitVec.ofNat 32 w1.toNat) repl other =
                kittenWatchStep0 ks1r w1 repl other := by
              rw [hks_base_eq, hw_bn]
            exact hL1 chains' (kittenWatchStep0 ks1r w1 repl other) m_f
              (hks_eq ▸ hsi') (by dsimp only [kittenWatchStep0, ks1r]; exact hnl_f)
              (hks_eq ▸ (hnxt_eq ▸ hwc')) hhm'
      · intro _Js hJs
        obtain ⟨wl0, hwl0⟩ : ∃ wl0, wl0 = kittenInterleave ks1.wnext ks1.wblit := ⟨_, rfl⟩
        rw [← hwl0] at hm_ar
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hp_eq : prev1 = 0xFFFFFFFF#32 := by assumption
              rename_i _ _ hpk_p _ hm_p
              rw [hpk_p, hwl0] at hm_p
              have hwh1 : ks1.whead.set nl.toNat nxt = wh1 := by simp [wh1, hp_eq]
              have hwn1 : ks1.wnext = wn1 := by simp [wn1, hp_eq]
              rw [hwh1, hwn1] at hm_p
              exact hm_p
          · ftactic =>
              have hp_ne : prev1 ≠ 0xFFFFFFFF#32 := by assumption
              have hp_wn : prev1.toNat < ks1.wnext.length := hprv_lt hp_ne
              have hp_shl1 : (prev1 <<< (1 : Nat)).toNat = 2 * prev1.toNat := by
                rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
                rw [hsh.wnext_len] at hp_wn
                rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
              have hp_wl : (prev1 <<< (1 : Nat)).toNat < wl0.length := by
                rw [hwl0, kittenInterleave_length hwl_eq, hp_shl1]; omega
              rw [k1p_pull1] at hm_ar
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i _ _ hpk_p _ hm_p
                  rw [hpk_p, hwl0, hp_shl1, kittenInterleave_set_even _ hwl_eq hp_wn,
                    ← k1p_pull1] at hm_p
                  have hwh1 : ks1.whead = wh1 := by simp [wh1, hp_ne]
                  have hwn1 : ks1.wnext.set prev1.toNat nxt = wn1 := by simp [wn1, hp_ne]
                  rw [hwh1, hwn1] at hm_p
                  exact hm_p

/-! ## 2. Non-Binary Exhausted-Scan Conflict/Propagate Tail (`k1_prop_nonbin_tail`) -/

@[expose, reducible] public def k1PropCommitDtExpr (kPtr : BitVec 64)
    (prop te unass : BitVec 32) (tk vis : BitVec 64) (retVal : BitVec 32) :
    Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 3, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
    fun p =>
  Expr.store (Arg.var (t := i32) prop) (Arg.var p.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 4, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
      fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
      fun p =>
    Expr.store (Arg.var (t := i32) te) (Arg.var p.fst)
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 5, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
        fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
        fun p =>
      Expr.store (Arg.var (t := i32) unass) (Arg.var p.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 11, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
          fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
          fun p =>
        Expr.load i32 (Arg.var p.fst) fun ld =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
        Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 4, ()) } fun p_d =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.lshr i64,
            args := (Arg.var vis, Arg.var p_d.fst, ()) } fun p_d0 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var tk, Arg.var p_d0.fst, ()) }
          fun p_d1 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_d1.fst, Arg.imm 1, ()) }
          fun p_dt =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.sub i64,
            args := (Arg.imm 4294967295, Arg.var p.fst, ()) } fun p_1 =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 11, ()) } fun p_2 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_2.fst, Arg.imm 4, ()) }
          fun p_3 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var kPtr, Arg.var p_3.fst, ()) } fun p_4 =>
        Expr.group (sig := [[i32]])
          (fun _Js => Blocks.cons (fun p =>
            Expr.store (Arg.var (t := i32) p.fst) (Arg.var p_4.fst)
              (Expr.ret (Arg.var retVal, ()))) Blocks.nil)
          fun Js =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
              args := (Arg.var p_dt.fst, Arg.var p_1.fst, ()) } fun p_5 =>
          Expr.jnz (Arg.var p_5.fst)
            (Expr.jump Js.fst (Arg.imm 4294967295, ()))
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p.fst, Arg.var p_dt.fst, ()) } fun p =>
            Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p.fst, ()) }
              fun p =>
            Expr.jump Js.fst (Arg.var p.fst, ())))))

public theorem k1_prop_commit_dt {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks0 ksW : KittenState} {prop te unass retVal : BitVec 32} {tk vis : BitVec 64}
    {Rtail : Mem 64 → Prop} {m : Mem 64}
    (hE : E.Valid) (hsi : K1PropStateInv E P ks0 prop te unass ksW)
    (hno : retVal = 0xFFFFFFFF#32 → prop = te)
    (hco : retVal ≠ 0xFFFFFFFF#32 →
      retVal.toNat < ksW.nc.toNat ∧
      ∀ l ∈ kittenClauseLits ksW retVal.toNat, ksW.vals[l]? = some 2#8)
    (hm : (array (t := i32) kPtr (kittenHdrWords ks0) ⋆ Rtail) m)
    (hdone : ∀ tk' m',
      KittenPropagatePost E P ks0 { ksW with prop := prop, ticks := tk' } retVal →
      (array (t := i32) kPtr
        (kittenHdrWords { ksW with prop := prop, ticks := tk' }) ⋆ Rtail) m' →
      Q (retVal, ()) m') :
    wp Γ Q X (k1PropCommitDtExpr kPtr prop te unass tk vis retVal) m := by
  have hkh : (kittenHdrWords ks0).length = 32 := hsi.kh0
  dsimp only [k1PropCommitDtExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 pk1 pk1_h _ hm1 m2 pk2 pk2_h _ hm2 m3 pk3 pk3_h _ hm3
      refine wp_join_group (ts := [i32]) (fun _ m' => m' = m3) ?_ ?_
      · rintro Jtk ⟨arg, ⟨⟩⟩ m' rfl
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pk4 pk4_h _ hm4
            have hpk4 : pk4 = pk3.set (44 / 4) arg := by rw [pk4_h]
            rw [hpk4, pk3_h, pk2_h, pk1_h,
              k1_prop_hdr_commit hsi.pres hsi.hdr_tail hsi.hdr_misc prop te unass arg
                hsi.te_eq hsi.un_eq] at hm4
            exact hdone arg _ (k1_prop_post_of hE hsi hno hco) hm4
      · intro Jtk hJtk
        sym =>
          fsteps_nogrp
          · ftactic => rfl
          · ftactic => rfl

@[expose, reducible] public def k1PropNonbinTailExpr
    (L1 : Cont [i32, i32, i64, i64, i32, i32]) (E : KittenSub) (kPtr : BitVec 64)
    (prop klvl te1 un1 : BitVec 32) (tk1 vis1 : BitVec 64)
    (w1 nxt cid other : BitVec 32) (ov : BitVec 8) : Expr Val Cont [i32] :=
  Expr.let_
    { sig := [i32, i32], code := OpCode.add i32,
      args := (Arg.var (w1 <<< (1 : BitVec 32)), Arg.imm 1, ()) } fun p_109 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_109.fst, ()) }
    fun p_110 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_110.fst, Arg.imm 4, ()) }
    fun p_111 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p_111.fst, ()) }
    fun p_112 =>
  Expr.store (Arg.var (t := i32) other) (Arg.var p_112.fst)
    (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 2, ()) } fun p_113 =>
    Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ov, ()) } fun p_114 =>
    Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_113.fst, ()) }
      fun p_115 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
        args := (Arg.var p_114.fst, Arg.var p_115.fst, ()) } fun p_116 =>
    Expr.jnz (Arg.var p_116.fst)
      (k1PropCommitDtExpr kPtr (prop + 1#32) te1 un1 tk1 (vis1 + 1#64) cid)
      (Expr.group (sig := [[i32, i32]])
        (fun _Js => Blocks.cons (fun p =>
          Expr.jump L1 (Arg.var p.fst, Arg.var p.snd.fst, Arg.var tk1,
            Arg.var (vis1 + 1#64), Arg.var w1, Arg.var nxt, ())) Blocks.nil)
        fun Js =>
        Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p =>
        Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ov, ()) } fun p_117 =>
        Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p.fst, ()) } fun p =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
            args := (Arg.var p_117.fst, Arg.var p.fst, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (k1PropAssignExpr Js.fst E kPtr klvl te1 un1 cid other)
          (Expr.jump Js.fst (Arg.var te1, Arg.var un1, ()))))

public theorem k1_prop_nonbin_tail {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ks0 ks1 : KittenState}
    {prop klvl te1 un1 prev1 w1 nl nxt cid other : BitVec 32} {tk1 vis1 : BitVec 64}
    {ov : BitVec 8} {chains : List (List Nat)} {done todo' : List Nat}
    {Rfr : Mem 64 → Prop} {m : Mem 64}
    (L1 : Cont [i32, i32, i64, i64, i32, i32])
    (hE : E.Valid) (hsi : K1PropStateInv E P ks0 prop te1 un1 ks1)
    (hkl_eq : klvl = ks1.lvl) (hprop_lt : prop.toNat < te1.toNat)
    (hnl_lt : nl.toNat < 2 * ks1.nv.toNat) (hnl_f : ks1.vals[nl.toNat]? = some 2#8)
    (hwc : K1WChainCursor ks1 nl.toNat chains done (w1.toNat :: todo') prev1 w1)
    (hw0_len : w1.toNat < ks1.wnext.length)
    (hw0_nc : w1.toNat / 2 < ks1.nc.toNat) (hw0_mc : w1.toNat < 2 * E.maxCl)
    (hcid_eq : cid = (w1 >>> (1 : BitVec 32))) (hnxt_eq : nxt = ks1.wnext[w1.toNat]?.getD 0#32)
    (hsz_ge : 2 ≤ kittenClauseSize ks1 (w1.toNat / 2))
    (hsz_ne2 : kittenClauseSize ks1 (w1.toNat / 2) ≠ 2)
    (har_slot : (ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + w1.toNat % 2]?.getD 0#32).toNat =
      nl.toNat)
    (hother_eq : other =
      ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + (w1.toNat % 2 ^^^ 1)]?.getD 0#32)
    (hother_nv : other.toNat < 2 * ks1.nv.toNat)
    (hother_mem : other.toNat ∈ kittenClauseLits ks1 (w1.toNat / 2))
    (hov_eq : ks1.vals[other.toNat]? = some ov) (hov_ne1 : ov ≠ 1#8)
    (hr_nv : ∀ q, 2 ≤ q → q < kittenClauseSize ks1 (w1.toNat / 2) →
      (ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + q]?.getD 0#32).toNat < 2 * ks1.nv.toNat)
    (hr_f : ∀ q, 2 ≤ q → q < kittenClauseSize ks1 (w1.toNat / 2) →
      ks1.vals[(ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + q]?.getD 0#32).toNat]? = some 2#8)
    (hm : K1PropMem E kPtr ks0 ks1 Rfr m)
    (hQ : ∀ (confl : BitVec 32) (ks' : KittenState) (m' : Mem 64),
      KittenPropagatePost E P ks0 ks' confl → (kittenMem E kPtr ks' ⋆ Rfr) m' → Q (confl, ()) m')
    (hL1 : ∀ (ks' : KittenState) (m' : Mem 64),
      K1PropStateInv E P ks0 prop ks'.trl_end ks'.unass ks' →
      te1.toNat ≤ ks'.trl_end.toNat →
      ks'.vals[nl.toNat]? = some 2#8 →
      K1WChainCursor ks' nl.toNat chains (done ++ [w1.toNat]) todo' w1 nxt →
      K1PropMem E kPtr ks0 ks' Rfr m' →
      L1 (ks'.trl_end, ks'.unass, tk1, vis1 + 1#64, w1, nxt, ()) m') :
    wp Γ Q X (k1PropNonbinTailExpr L1 E kPtr prop klvl te1 un1 tk1 vis1 w1 nxt cid other ov) m := by
  have hev := kittenSub_effV_bounds hE
  have hmc := kittenSub_maxCl_bounds hE
  have hsh := kittenInv_shapes_at hE hsi.inv hsi.mv_eq
  have hcl := kittenInv_clauses_at hE hsi.inv hsi.mv_eq
  have hnv := hcl.nv_le
  have hw_bn : BitVec.ofNat 32 w1.toNat = w1 := by simp
  have hwc_bn : K1WChainCursor ks1 nl.toNat chains done (w1.toNat :: todo') prev1
      (BitVec.ofNat 32 w1.toNat) := by simpa [hw_bn] using hwc
  obtain ⟨hinvW, hwcW⟩ :=
    k1WatchKeep_preserves hsi.inv hnl_lt hwc_bn hE.1 hother_nv hother_mem hsz_ne2
  let ksW : KittenState := { ks1 with wblit := ks1.wblit.set w1.toNat other }
  have hwcW' : K1WChainCursor ksW nl.toNat chains (done ++ [w1.toNat]) todo' w1 nxt := by
    simpa [ksW, hw_bn, hnxt_eq] using hwcW
  have hsiW : K1PropStateInv E P ks0 prop te1 un1 ksW :=
    { inv := hinvW, mv_eq := hsi.mv_eq, kh0 := hsi.kh0, hdr_tail := hsi.hdr_tail,
      hdr_misc := hsi.hdr_misc, sync := hsi.sync,
      pres := kittenPropPreserved_trans hsi.pres
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      tail := kittenTailEq_trans hsi.tail ⟨rfl, rfl, fun _ _ _ =>
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
      prop_le := hsi.prop_le, te_eq := hsi.te_eq, un_eq := hsi.un_eq,
      te_ge := hsi.te_ge, old_trl := hsi.old_trl, new_trl := hsi.new_trl }
  have hwl_eq : ks1.wnext.length = ks1.wblit.length := hsh.wnext_len.trans hsh.wblit_len.symm
  have hshl_w : (w1 <<< 1#32).toNat = 2 * w1.toNat := by
    rw [show (w1 <<< 1#32) = w1 <<< (1 : Nat) from rfl, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
    omega
  have hshl_w1 : (w1 <<< 1#32 + 1#32).toNat = 2 * w1.toNat + 1 := by
    rw [BitVec.toNat_add, hshl_w, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hw_wl_odd : (w1 <<< 1#32 + 1#32).toNat <
      (kittenInterleave ks1.wnext ks1.wblit).length := by
    rw [kittenInterleave_length hwl_eq, hshl_w1, hsh.wnext_len]; omega
  dsimp only [k1PropNonbinTailExpr]
  dsimp only [K1PropMem] at hm
  rw [k1p_pull7] at hm
  obtain ⟨wl0, hwl0⟩ : ∃ wl0, wl0 = kittenInterleave ks1.wnext ks1.wblit := ⟨_, rfl⟩
  rw [← hwl0] at hm hw_wl_odd
  generalize hRw :
    (array (t := i32) kPtr (kittenHdrWords ks0) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks1.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks1.rsn ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks1.trl ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks1.flags ⋆
      (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks1.vals ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks1.whead ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks1.clOff ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks1.clSz ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks1.arena ⋆
      (kittenPropRest E kPtr ks1 ⋆ Rfr))))))))))) = R_wl at hm
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    · ftactic =>
        have hov_2 : ov = 2#8 := by
          have hc2 : BitVec.setWidth 32 ov = BitVec.ofNat 32 2 := by assumption
          exact k1_u8_of_sw32 (by decide) hc2
        rename_i m1 pk_w hpk_w _ hm_w
        rw [hpk_w, hwl0, hshl_w1, kittenInterleave_set_odd _ hwl_eq hw0_len,
          ← hRw, ← k1p_pull7] at hm_w
        have hmW : K1PropMem E kPtr ks0 ksW Rfr m1 := hm_w
        have hprop1_le : (prop + 1#32).toNat ≤ te1.toNat := by
          have hte_nv := hsi.inv.assign.trl_end_le
          rw [hsi.te_eq] at hte_nv
          have hte32 : prop.toNat + 1 < 2 ^ 32 := by omega
          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt hte32]
          omega
        have hsiW1 : K1PropStateInv E P ks0 (prop + 1#32) te1 un1 ksW :=
          { hsiW with prop_le := by rw [hsiW.te_eq]; exact hprop1_le }
        have hcid_div : cid.toNat = w1.toNat / 2 := by
          rw [hcid_eq, show (w1 >>> (1 : BitVec 32)) = w1 >>> (1 : Nat) from rfl,
            BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
        have hcid_nc : cid.toNat < ksW.nc.toNat := by rw [hcid_div]; exact hw0_nc
        have hcid_ne : cid ≠ 0xFFFFFFFF#32 := by
          intro h
          have hnc_w := hcl.nc_le
          rw [h] at hcid_nc
          have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
          omega
        dsimp only [K1PropMem] at hmW
        refine k1_prop_commit_dt hE hsiW1 (fun h => absurd h hcid_ne) (fun _ => ⟨hcid_nc, ?_⟩)
          hmW (fun tk' m' hpost hm' => ?_)
        · rw [hcid_div]
          have hov_f : ksW.vals[other.toNat]? = some 2#8 := by
            dsimp only [ksW]; rw [hov_eq, hov_2]
          have hoth_w : ksW.arena[kittenClauseOff ksW (w1.toNat / 2) +
              (w1.toNat % 2 ^^^ 1)]?.getD 0#32 = other := hother_eq.symm
          exact k1_prop_nonbin_confl hE hinvW hsi.mv_eq (by omega)
            hsz_ge har_slot hnl_f (by rw [hoth_w]; exact hov_f) hr_f
        · exact hQ _ _ _ hpost (by rw [kittenMem_eq_prop_fr]; exact hm')
    · ftactic =>
        have hov_ne2 : ov ≠ 2#8 := fun h => by
          have hc2 : BitVec.setWidth 32 ov ≠ BitVec.ofNat 32 2 := by assumption
          exact hc2 (by subst h; decide)
        rename_i m1 pk_w hpk_w _ hm_w
        rw [hpk_w, hwl0, hshl_w1, kittenInterleave_set_odd _ hwl_eq hw0_len,
          ← hRw, ← k1p_pull7] at hm_w
        have hmW : K1PropMem E kPtr ks0 ksW Rfr m1 := hm_w
        refine wp_join_group (ts := [i32, i32])
          (fun arg m2 => ∃ ks' : KittenState,
            arg.1 = ks'.trl_end ∧ arg.2.1 = ks'.unass ∧
            K1PropStateInv E P ks0 prop ks'.trl_end ks'.unass ks' ∧
            te1.toNat ≤ ks'.trl_end.toNat ∧
            ks'.vals[nl.toNat]? = some 2#8 ∧
            K1WChainCursor ks' nl.toNat chains (done ++ [w1.toNat]) todo' w1 nxt ∧
            K1PropMem E kPtr ks0 ks' Rfr m2) ?_ ?_
        · rintro _ ⟨te2, un2, ⟨⟩⟩ m2 ⟨ks', rfl, rfl, hsi', hte', hnl', hwc', hm'⟩
          rw [Blocks.get_here]
          exact hL1 ks' m2 hsi' hte' hnl' hwc' hm'
        · intro Js hJs
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hov_0 : ov = 0#8 := by
                  have hc0 : BitVec.setWidth 32 ov = BitVec.ofNat 32 0 := by assumption
                  exact k1_u8_of_sw32 (by decide) hc0
                have hcid_div : cid.toNat = w1.toNat / 2 := by
                  rw [hcid_eq, show (w1 >>> (1 : BitVec 32)) = w1 >>> (1 : Nat) from rfl,
                    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
                have hcid_ne : cid ≠ 0xFFFFFFFF#32 := by
                  intro h
                  have hnc_w := hcl.nc_le
                  rw [h] at hcid_div
                  have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
                  omega
                have hother_0 : ks1.vals[other.toNat]? = some 0#8 := by rw [hov_eq, hov_0]
                have hother_0W : ksW.vals[other.toNat]? = some 0#8 := hother_0
                have hw0_2nc : w1.toNat < 2 * ks1.nc.toNat := by omega
                obtain ⟨hl0, hcid_ok⟩ := k1_prop_nonbin_assign_hyps hE hsi.inv hsi.mv_eq hsi.sync
                  (by omega) hsz_ge har_slot (by rw [← hother_eq]; exact hother_mem)
                  (by omega) hnl_f (by rw [← hother_eq]; exact hother_0) hr_nv hr_f
                have hcid_ok' : cid.toNat < ksW.nc.toNat ∧
                    other.toNat ∈ kittenClauseLits ksW cid.toNat ∧
                    ∀ x ∈ kittenClauseLits ksW cid.toNat, x ≠ other.toNat →
                      ∃ j < ksW.trl_end.toNat, (ksW.trl[j]?.getD 0#32).toNat = x ^^^ 1 := by
                  change cid.toNat < ks1.nc.toNat ∧
                    other.toNat ∈ kittenClauseLits ks1 cid.toNat ∧
                    ∀ x ∈ kittenClauseLits ks1 cid.toNat, x ≠ other.toNat →
                      ∃ j < ks1.trl_end.toNat, (ks1.trl[j]?.getD 0#32).toNat = x ^^^ 1
                  rw [hcid_div, hother_eq]; exact hcid_ok
                have hl0' : ksW.lvl = 0#32 → kittenSemEntails P [other.toNat] := by
                  change ks1.lvl = 0#32 → kittenSemEntails P [other.toNat]
                  rw [hother_eq]; exact hl0
                rw [hkl_eq, hsi.pres.lvl]
                exact k1_prop_assign Js hE hsiW hother_nv hother_0W hl0'
                  (fun _ h => absurd h hcid_ne) hcid_ne hcid_ok' hmW
                  fun m2 hsi2 hm2 => hJs _ m2 ⟨_, rfl, rfl, hsi2, by
                    have hte2 : (kittenAssignStep ksW other cid).trl_end.toNat =
                        ksW.trl_end.toNat + 1 := by
                      have := kitten_trl_end_lt_of_unassigned
                        (kittenInv_shapes_at hE hsiW.inv hsiW.mv_eq)
                        (kittenInv_clauses_at hE hsiW.inv hsiW.mv_eq).nv_le hsiW.inv.assign
                        hother_nv (by simp [hother_0W])
                      dsimp only [kittenAssignStep]
                      rw [hsiW.te_eq] at *; bv_omega
                    rw [hte2, hsiW.te_eq]; omega, by
                    have hshW := kittenInv_shapes_at hE hsiW.inv hsiW.mv_eq
                    have hnvW := (kittenInv_clauses_at hE hsiW.inv hsiW.mv_eq).nv_le
                    have hnl_len : nl.toNat < ksW.vals.length := by rw [hshW.vals_len]; omega
                    dsimp only [kittenAssignStep]
                    by_cases h1 : (other ^^^ 1#32).toNat = nl.toNat
                    · rw [h1, List.getElem?_set_self (by simp [hnl_len])]
                    · have hne0 : other.toNat ≠ nl.toNat := fun h => by
                        rw [h, hnl_f] at hother_0W; cases hother_0W
                      rw [List.getElem?_set_ne h1, List.getElem?_set_ne hne0]
                      exact hnl_f,
                    k1_prop_cursor_of_assign hwcW', hm2⟩
            · ftactic =>
                have hov_ne0 : ov ≠ 0#8 := fun h => by
                  have hc0 : BitVec.setWidth 32 ov ≠ BitVec.ofNat 32 0 := by assumption
                  exact hc0 (by subst h; decide)
                rcases hsi.inv.assign.vals_dom other.toNat hother_nv with h0 | h1 | h2
                · rw [hov_eq] at h0; exact absurd h0 hov_ne0
                · rw [hov_eq] at h1; exact absurd h1 hov_ne1
                · rw [hov_eq] at h2; exact absurd h2 hov_ne2

/-! ## 3. Non-Binary Watch Dispatcher (`k1_prop_nonbin`) -/

@[expose, reducible] public def k1PropNonbinLoadExpr
    (L1 : Cont [i32, i32, i64, i64, i32, i32]) (E : KittenSub) (kPtr : BitVec 64)
    (prop klvl te1 un1 : BitVec 32) (tk1 vis1 : BitVec 64)
    (prev1 w1 nl nxt cid : BitVec 32) : Expr Val Cont [i32] :=
  Expr.load i32 (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff) + BitVec.setWidth 64 cid * 4))
    fun ld =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cid, ()) } fun p_8 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_8.fst, Arg.imm 4, ()) }
    fun p_9 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p_9.fst, ()) } fun p_10 =>
  Expr.load i32 (Arg.var p_10.fst) fun ld_1 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p_11 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_11.fst, Arg.imm 4, ()) }
    fun p_12 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_12.fst, ()) }
    fun p_13 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var (w1 &&& 1), Arg.imm 1, ()) }
    fun p_14 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_14.fst, ()) } fun p_15 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_15.fst, Arg.imm 4, ()) }
    fun p_16 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_13.fst, Arg.var p_16.fst, ()) }
    fun p_17 =>
  Expr.load i32 (Arg.var p_17.fst) fun ld_10 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var tk1, Arg.imm 1, ()) }
    fun p_18 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_10, ()) } fun p_19 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), Arg.var p_19.fst, ()) }
    fun p_20 =>
  Expr.load i8 (Arg.var p_20.fst) fun ld_11 =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) } fun p_21 =>
  Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_11, ()) } fun p_22 =>
  Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_21.fst, ()) } fun p_23 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
      args := (Arg.var p_22.fst, Arg.var p_23.fst, ()) } fun p_24 =>
  Expr.jnz (Arg.var p_24.fst)
    (Expr.let_
      { sig := [i32, i32], code := OpCode.add i32,
        args := (Arg.var (w1 <<< (1 : BitVec 32)), Arg.imm 1, ()) } fun p =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
      fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) } fun p =>
    Expr.store (Arg.var (t := i32) ld_10) (Arg.var p.fst)
      (Expr.jump L1 (Arg.var te1, Arg.var un1, Arg.var p_18.fst, Arg.var (vis1 + 1#64),
        Arg.var w1, Arg.var nxt, ())))
    (Expr.group (sig := [[i32, i32, i32]])
      (fun _B2 => Blocks.cons (fun p_25 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
            args := (Arg.var p_25.snd.fst, Arg.imm 4294967295, ()) } fun p_26 =>
        Expr.jnz (Arg.var p_26.fst)
          (k1PropRelocExpr L1 E kPtr p_13.fst te1 un1 p_18.fst vis1 prev1 w1 nl (w1 &&& 1)
            p_25.snd.fst p_25.snd.snd.fst ld_10 nxt)
          (k1PropNonbinTailExpr L1 E kPtr prop klvl te1 un1 p_18.fst vis1 w1 nxt cid ld_10 ld_11))
        Blocks.nil)
      (fun B2 => k1PropScanExpr B2.fst E kPtr p_13.fst ld_1))

@[expose, reducible] public def k1PropNonbinExpr
    (L1 : Cont [i32, i32, i64, i64, i32, i32]) (E : KittenSub) (kPtr : BitVec 64)
    (prop klvl te1 un1 : BitVec 32) (tk1 vis1 : BitVec 64)
    (prev1 w1 nl nxt cid : BitVec 32) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var w1, Arg.imm 1, ()) }
    fun p_4 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cid, ()) } fun p_5 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_5.fst, Arg.imm 4, ()) }
    fun p_6 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff)), Arg.var p_6.fst, ()) } fun p_7 =>
  Expr.load i32 (Arg.var p_7.fst) fun ld =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cid, ()) } fun p_8 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_8.fst, Arg.imm 4, ()) }
    fun p_9 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p_9.fst, ()) } fun p_10 =>
  Expr.load i32 (Arg.var p_10.fst) fun ld_1 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p_11 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_11.fst, Arg.imm 4, ()) }
    fun p_12 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_12.fst, ()) }
    fun p_13 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var p_4.fst, Arg.imm 1, ()) }
    fun p_14 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_14.fst, ()) } fun p_15 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_15.fst, Arg.imm 4, ()) }
    fun p_16 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_13.fst, Arg.var p_16.fst, ()) }
    fun p_17 =>
  Expr.load i32 (Arg.var p_17.fst) fun ld_10 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var tk1, Arg.imm 1, ()) }
    fun p_18 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_10, ()) } fun p_19 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), Arg.var p_19.fst, ()) }
    fun p_20 =>
  Expr.load i8 (Arg.var p_20.fst) fun ld_11 =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) } fun p_21 =>
  Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_11, ()) } fun p_22 =>
  Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_21.fst, ()) } fun p_23 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
      args := (Arg.var p_22.fst, Arg.var p_23.fst, ()) } fun p_24 =>
  Expr.jnz (Arg.var p_24.fst)
    (Expr.let_
      { sig := [i32, i32], code := OpCode.add i32,
        args := (Arg.var (w1 <<< (1 : BitVec 32)), Arg.imm 1, ()) } fun p =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
      fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) } fun p =>
    Expr.store (Arg.var (t := i32) ld_10) (Arg.var p.fst)
      (Expr.jump L1 (Arg.var te1, Arg.var un1, Arg.var p_18.fst, Arg.var (vis1 + 1#64),
        Arg.var w1, Arg.var nxt, ())))
    (Expr.group (sig := [[i32, i32, i32]])
      (fun _B2 => Blocks.cons (fun p_25 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
            args := (Arg.var p_25.snd.fst, Arg.imm 4294967295, ()) } fun p_26 =>
        Expr.jnz (Arg.var p_26.fst)
          (k1PropRelocExpr L1 E kPtr p_13.fst te1 un1 p_18.fst vis1 prev1 w1 nl p_4.fst
            p_25.snd.fst p_25.snd.snd.fst ld_10 nxt)
          (k1PropNonbinTailExpr L1 E kPtr prop klvl te1 un1 p_18.fst vis1 w1 nxt cid ld_10 ld_11))
        Blocks.nil)
      (fun B2 => k1PropScanExpr B2.fst E kPtr p_13.fst ld_1))

public theorem k1_prop_nonbin_load {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ks0 ks1 : KittenState}
    {prop klvl te1 un1 prev1 w1 nl nxt cid : BitVec 32} {tk1 vis1 : BitVec 64}
    {chains : List (List Nat)} {done todo' : List Nat}
    {Rfr : Mem 64 → Prop} {m : Mem 64}
    (L1 : Cont [i32, i32, i64, i64, i32, i32])
    (hE : E.Valid) (hsi : K1PropStateInv E P ks0 prop te1 un1 ks1)
    (hkl_eq : klvl = ks1.lvl) (hprop_lt : prop.toNat < te1.toNat)
    (hnl_lt : nl.toNat < 2 * ks1.nv.toNat) (hnl_f : ks1.vals[nl.toNat]? = some 2#8)
    (hw_ne : w1 ≠ 0xFFFFFFFF#32)
    (hwc : K1WChainCursor ks1 nl.toNat chains done (w1.toNat :: todo') prev1 w1)
    (hw0_len : w1.toNat < ks1.wnext.length)
    (hw0_nc : w1.toNat / 2 < ks1.nc.toNat) (hw0_mc : w1.toNat < 2 * E.maxCl)
    (hcid_eq : cid = (w1 >>> (1 : BitVec 32))) (hnxt_eq : nxt = ks1.wnext[w1.toNat]?.getD 0#32)
    (hsz_ge : 2 ≤ kittenClauseSize ks1 (w1.toNat / 2))
    (hsz_ne2 : kittenClauseSize ks1 (w1.toNat / 2) ≠ 2)
    (har_slot : (ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + w1.toNat % 2]?.getD 0#32).toNat =
      nl.toNat)
    (hm : K1PropMem E kPtr ks0 ks1 Rfr m)
    (hQ : ∀ (confl : BitVec 32) (ks' : KittenState) (m' : Mem 64),
      KittenPropagatePost E P ks0 ks' confl → (kittenMem E kPtr ks' ⋆ Rfr) m' → Q (confl, ()) m')
    (hL1 : ∀ (chains' : List (List Nat)) (done' : List Nat) (prev' : BitVec 32)
      (ks' : KittenState) (m' : Mem 64),
      K1PropStateInv E P ks0 prop ks'.trl_end ks'.unass ks' →
      te1.toNat ≤ ks'.trl_end.toNat →
      ks'.vals[nl.toNat]? = some 2#8 →
      K1WChainCursor ks' nl.toNat chains' done' todo' prev' nxt →
      K1PropMem E kPtr ks0 ks' Rfr m' →
      L1 (ks'.trl_end, ks'.unass, tk1 + 1#64, vis1 + 1#64, prev', nxt, ()) m') :
    wp Γ Q X (k1PropNonbinLoadExpr L1 E kPtr prop klvl te1 un1 tk1 vis1 prev1 w1 nl nxt cid) m := by
  have hev := kittenSub_effV_bounds hE
  have hmc := kittenSub_maxCl_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hsh := kittenInv_shapes_at hE hsi.inv hsi.mv_eq
  have hcl := kittenInv_clauses_at hE hsi.inv hsi.mv_eq
  have hwf_c := hcl.cl_wf _ hw0_nc
  have hal := hcl.alen_le; have hnv := hcl.nv_le; have hnc := hcl.nc_le
  have hw_bn : BitVec.ofNat 32 w1.toNat = w1 := by simp
  have hdiv2 : (BitVec.ofNat 32 w1.toNat >>> (1 : Nat)).toNat = w1.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hmod2 : (BitVec.ofNat 32 w1.toNat &&& 1#32).toNat = w1.toNat % 2 := by
    rw [hw_bn, BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨har_ok, hother_nv, hother_mem, _, hslot_other_bv, _, _, _, har_other_eq⟩ :=
    k1_nonbin_setup hE hsi.inv hsi.mv_eq hw0_nc hdiv2 hmod2
  have hcid_div : cid.toNat = w1.toNat / 2 := by
    rw [hcid_eq, show (w1 >>> (1 : BitVec 32)) = w1 >>> (1 : Nat) from rfl,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hcid_co : cid.toNat < ks1.clOff.length := by rw [hsh.clOff_len, hcid_div]; omega
  have hcid_cs : cid.toNat < ks1.clSz.length := by rw [hsh.clSz_len, hcid_div]; omega
  let off := ks1.clOff[w1.toNat / 2]?.getD 0#32
  let sz := ks1.clSz[w1.toNat / 2]?.getD 0#32
  let other := ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + (w1.toNat % 2 ^^^ 1)]?.getD 0#32
  have hco_eq : off.toNat = kittenClauseOff ks1 (w1.toNat / 2) := rfl
  have hcs_eq : sz.toNat = kittenClauseSize ks1 (w1.toNat / 2) := rfl
  have hother_slot_lt : w1.toNat % 2 ^^^ 1 < 2 := by
    rcases Nat.mod_two_eq_zero_or_one w1.toNat with h | h <;> simp [h]
  have hother_ar_cap : off.toNat + (w1.toNat % 2 ^^^ 1) < E.acap := (har_ok _ (by omega)).1
  have hother_ar_len : (off.toNat + (w1.toNat % 2 ^^^ 1)) < ks1.arena.length := by
    rw [hsh.arena_len]; exact hother_ar_cap
  have hother_bv_lt : (off.toNat + (w1.toNat % 2 ^^^ 1)) < 2 ^ 32 := by omega
  have hother_vals : other.toNat < ks1.vals.length := by rw [hsh.vals_len]; omega
  dsimp only [k1PropNonbinLoadExpr]
  dsimp only [K1PropMem] at hm
  rw [k1p_pull10, k1p_pull10, k1p_pull10] at hm
  generalize hRa :
    (array (t := i32) kPtr (kittenHdrWords ks0) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks1.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks1.rsn ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks1.trl ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks1.flags ⋆
      (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks1.vals ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks1.whead ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        (kittenInterleave ks1.wnext ks1.wblit) ⋆
      (kittenPropRest E kPtr ks1 ⋆ Rfr))))))))) = R_a at hm
  have har_idx_eq : (4 * (ks1.clOff[cid.toNat]'hcid_co).toNat +
      4 * ((w1 &&& 1#32) ^^^ 1#32).toNat) / 4 = off.toNat + (w1.toNat % 2 ^^^ 1) := by
    have h1 : ks1.clOff[cid.toNat]'hcid_co = off := by
      dsimp only [off]; rw [← hcid_div, List.getElem?_eq_getElem hcid_co, Option.getD_some]
    have h2 : ((w1 &&& 1#32) ^^^ 1#32) = BitVec.ofNat 32 (w1.toNat % 2 ^^^ 1) := by
      simpa [hw_bn] using hslot_other_bv
    have h3 : (BitVec.ofNat 32 (w1.toNat % 2 ^^^ 1)).toNat = w1.toNat % 2 ^^^ 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, h3]; omega
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [← hRa, ← k1p_pull10, ← k1p_pull10, ← k1p_pull10] at hm
      rw [k1p_pull5] at hm
      generalize hRv :
        (array (t := i32) kPtr (kittenHdrWords ks0) ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks1.lvlArr ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks1.rsn ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks1.trl ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks1.flags ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks1.whead ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
            (kittenInterleave ks1.wnext ks1.wblit) ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks1.clOff ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks1.clSz ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks1.arena ⋆
          (kittenPropRest E kPtr ks1 ⋆ Rfr))))))))))) = R_v at hm
      have hot_get : ks1.arena[(4 * (ks1.clOff[cid.toNat]'hcid_co).toNat +
          4 * ((w1 &&& 1#32) ^^^ 1#32).toNat) / 4]'(by rw [har_idx_eq]; exact hother_ar_len) =
          other := by
        dsimp only [other]; simp only [har_idx_eq, hco_eq]
        rw [List.getElem?_eq_getElem (by rw [← hco_eq]; exact hother_ar_len), Option.getD_some]
      have hov_len : (ks1.arena[(4 * (ks1.clOff[cid.toNat]'hcid_co).toNat +
          4 * ((w1 &&& 1#32) ^^^ 1#32).toNat) / 4]'(by
            rw [har_idx_eq]; exact hother_ar_len)).toNat < ks1.vals.length := by
        rw [hot_get]; exact hother_vals
      have hld_co : ks1.clOff[cid.toNat]'hcid_co = off := by
        dsimp only [off]; rw [← hcid_div, List.getElem?_eq_getElem hcid_co, Option.getD_some]
      have hld_cs : ks1.clSz[cid.toNat]'hcid_cs = sz := by
        dsimp only [sz]; rw [← hcid_div, List.getElem?_eq_getElem hcid_cs, Option.getD_some]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hc1 : BitVec.setWidth 32 (ks1.vals[other.toNat]'hother_vals) =
                BitVec.ofNat 32 1 := by
              simpa only [hot_get] using hc
            have hov_1 : ks1.vals[other.toNat]? = some 1#8 := by
              rw [List.getElem?_eq_getElem hother_vals]
              exact congrArg some (k1_u8_of_sw32 (by decide) hc1)
            have hwl_eq : ks1.wnext.length = ks1.wblit.length :=
              hsh.wnext_len.trans hsh.wblit_len.symm
            have hshl_w : (w1 <<< 1#32).toNat = 2 * w1.toNat := by
              rw [show (w1 <<< 1#32) = w1 <<< (1 : Nat) from rfl,
                BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
                Nat.mod_eq_of_lt (by omega)]
              omega
            have hshl_w1 : (w1 <<< 1#32 + 1#32).toNat = 2 * w1.toNat + 1 := by
              rw [BitVec.toNat_add, hshl_w, show (1#32 : BitVec 32).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hw_wl_odd : (w1 <<< 1#32 + 1#32).toNat <
                (kittenInterleave ks1.wnext ks1.wblit).length := by
              rw [kittenInterleave_length hwl_eq, hshl_w1, hsh.wnext_len]; omega
            rw [← hRv, ← k1p_pull5, k1p_pull7] at hm
            obtain ⟨wl0, hwl0⟩ : ∃ wl0, wl0 = kittenInterleave ks1.wnext ks1.wblit := ⟨_, rfl⟩
            rw [← hwl0] at hm hw_wl_odd
            generalize hRw :
              (array (t := i32) kPtr (kittenHdrWords ks0) ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks1.lvlArr ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks1.rsn ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks1.trl ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks1.flags ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks1.vals ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks1.whead ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks1.clOff ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks1.clSz ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks1.arena ⋆
                (kittenPropRest E kPtr ks1 ⋆ Rfr))))))))))) = R_wl at hm
            have hwc_bn : K1WChainCursor ks1 nl.toNat chains done (w1.toNat :: todo') prev1
                (BitVec.ofNat 32 w1.toNat) := by simpa [hw_bn] using hwc
            obtain ⟨hinvW, hwcW⟩ := k1WatchKeep_preserves hsi.inv hnl_lt hwc_bn hE.1
              hother_nv hother_mem hsz_ne2
            let ksW : KittenState := { ks1 with wblit := ks1.wblit.set w1.toNat other }
            have hsiW : K1PropStateInv E P ks0 prop te1 un1 ksW :=
              { inv := hinvW, mv_eq := hsi.mv_eq, kh0 := hsi.kh0, hdr_tail := hsi.hdr_tail,
                hdr_misc := hsi.hdr_misc, sync := hsi.sync,
                pres := kittenPropPreserved_trans hsi.pres
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
                tail := kittenTailEq_trans hsi.tail ⟨rfl, rfl, fun _ _ _ =>
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
                prop_le := hsi.prop_le, te_eq := hsi.te_eq, un_eq := hsi.un_eq,
                te_ge := hsi.te_ge, old_trl := hsi.old_trl, new_trl := hsi.new_trl }
            have hwcW' : K1WChainCursor ksW nl.toNat chains (done ++ [w1.toNat]) todo' w1 nxt := by
              simpa [ksW, hw_bn, hnxt_eq] using hwcW
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i m1 pk_w hpk_w _ hm_w
                rw [hpk_w, hwl0, hshl_w1, kittenInterleave_set_odd _ hwl_eq hw0_len, hot_get,
                  ← hRw, ← k1p_pull7] at hm_w
                have hmW : K1PropMem E kPtr ks0 ksW Rfr m1 := hm_w
                have hsiW' : K1PropStateInv E P ks0 prop ksW.trl_end ksW.unass ksW := by
                  rw [hsiW.te_eq, hsiW.un_eq]; exact hsiW
                rw [← hsiW.te_eq, ← hsiW.un_eq]
                exact hL1 chains (done ++ [w1.toNat]) w1 ksW m1 hsiW'
                  (by rw [hsiW.te_eq]; exact Nat.le_refl _) hnl_f hwcW' hmW
        · ftactic =>
            have hc_ne : BitVec.setWidth 32 (ks1.vals[other.toNat]'hother_vals) ≠
                BitVec.ofNat 32 1 := by
              simpa only [hot_get] using hc
            have hov_ne1 : ks1.vals[other.toNat]'hother_vals ≠ 1#8 := fun h =>
              hc_ne (by rw [h]; decide)
            let ov := ks1.vals[other.toNat]'hother_vals
            have hov_eq : ks1.vals[other.toNat]? = some ov := List.getElem?_eq_getElem hother_vals
            have hot_get_off : ks1.arena[(4 * off.toNat + 4 * ((w1 &&& 1#32) ^^^ 1#32).toNat) /
                4]'(by simpa only [← hld_co, har_idx_eq] using hother_ar_len) = other := by
              simpa only [hld_co] using hot_get
            rw [← hRv, ← k1p_pull5] at hm
            rw [k1p_pull10, k1p_pull6] at hm
            generalize hRsc :
              (array (t := i32) kPtr (kittenHdrWords ks0) ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks1.lvlArr ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks1.rsn ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks1.trl ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks1.flags ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks1.whead ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                  (kittenInterleave ks1.wnext ks1.wblit) ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks1.clOff ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks1.clSz ⋆
                (kittenPropRest E kPtr ks1 ⋆ Rfr)))))))))) = R_sc at hm
            refine wp_join_group (ts := [i32, i32, i32])
              (fun b m2 => m2 = m ∧
                ((b.2.1 = 0xFFFFFFFF#32 ∧ ∀ q, 2 ≤ q → q < sz.toNat →
                  ks1.vals[(ks1.arena[off.toNat + q]?.getD 0#32).toNat]? = some 2#8) ∨
                 (2 ≤ b.2.1.toNat ∧ b.2.1.toNat < sz.toNat ∧
                  b.2.2.1 = ks1.arena[off.toNat + b.2.1.toNat]?.getD 0#32 ∧
                  ks1.vals[b.2.2.1.toNat]? ≠ some 2#8))) ?_ ?_
            · rintro _ ⟨r0, ri, repl, ⟨⟩⟩ m2 ⟨rfl, hres⟩
              dsimp only at hres ⊢
              rw [Blocks.get_here]
              rw [← hRsc, ← k1p_pull6, ← k1p_pull10] at hm
              sym =>
                fstep
                fstep
                · ftactic =>
                    rcases hres with ⟨hff, _⟩ | ⟨hri2, hri_lt, hrepl_eq, hrepl_nv⟩
                    · have hne : ri ≠ 0xFFFFFFFF#32 := by assumption
                      exact absurd hff hne
                    · have hld_co_g : ks1.clOff[cid.toNat]'hcid_co = off := hld_co
                      simp only [hld_co_g, hot_get_off]
                      exact k1_prop_reloc L1 hE hsi hnl_lt hnl_f hw_ne hwc hw0_len hw0_nc
                        hw0_mc rfl rfl rfl hnxt_eq rfl hri2 hri_lt hrepl_eq hrepl_nv hm
                        fun chains' ks' m' hsi' hnl' hwc' hm' => by
                          have hsi'' : K1PropStateInv E P ks0 prop ks'.trl_end ks'.unass ks' := by
                            rw [hsi'.te_eq, hsi'.un_eq]; exact hsi'
                          rw [← hsi'.te_eq, ← hsi'.un_eq]
                          exact hL1 chains' done prev1 ks' m' hsi''
                            (by rw [hsi'.te_eq]; exact Nat.le_refl _) hnl' hwc' hm'
                · ftactic =>
                    rcases hres with ⟨_, hq2⟩ | ⟨_, hri_lt, _, _⟩
                    · have hq_nv : ∀ q, 2 ≤ q → q < kittenClauseSize ks1 (w1.toNat / 2) →
                          (ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + q]?.getD 0#32).toNat <
                            2 * ks1.nv.toNat :=
                        fun q _ hq => (har_ok q hq).2
                      have hq_f : ∀ q, 2 ≤ q → q < kittenClauseSize ks1 (w1.toNat / 2) →
                          ks1.vals[(ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) +
                            q]?.getD 0#32).toNat]? = some 2#8 :=
                        fun q hq1 hq2' => hq2 q hq1 hq2'
                      simp only [hot_get]
                      exact k1_prop_nonbin_tail L1 hE hsi hkl_eq hprop_lt hnl_lt hnl_f hwc hw0_len
                        hw0_nc hw0_mc hcid_eq hnxt_eq hsz_ge hsz_ne2 har_slot rfl hother_nv
                        hother_mem hov_eq hov_ne1 hq_nv hq_f hm hQ
                        (fun ks' m' hsi' hte' hnl' hwc' hm' => hL1 chains (done ++ [w1.toNat]) w1
                          ks' m' hsi' hte' hnl' hwc' hm')
                    · exfalso
                      have hc_eq : ri = 0xFFFFFFFF#32 := by assumption
                      rw [hc_eq] at hri_lt
                      have := hwf_c.2.1
                      have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
                      change _ < (ks1.clSz[w1.toNat / 2]?.getD 0#32).toNat at hri_lt
                      omega
            · intro B2 hB2
              rw [hld_co, hld_cs]
              exact k1_prop_scan B2 hE hsi.inv hsi.mv_eq hw0_nc rfl rfl rfl hsz_ge har_ok hm hB2

public theorem k1_prop_nonbin {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ks0 ks1 : KittenState}
    {prop klvl te1 un1 prev1 w1 nl nxt cid : BitVec 32} {tk1 vis1 : BitVec 64}
    {chains : List (List Nat)} {done todo' : List Nat}
    {Rfr : Mem 64 → Prop} {m : Mem 64}
    (L1 : Cont [i32, i32, i64, i64, i32, i32])
    (hE : E.Valid) (hsi : K1PropStateInv E P ks0 prop te1 un1 ks1)
    (hkl_eq : klvl = ks1.lvl) (hprop_lt : prop.toNat < te1.toNat)
    (hnl_lt : nl.toNat < 2 * ks1.nv.toNat) (hnl_f : ks1.vals[nl.toNat]? = some 2#8)
    (hw_ne : w1 ≠ 0xFFFFFFFF#32)
    (hwc : K1WChainCursor ks1 nl.toNat chains done (w1.toNat :: todo') prev1 w1)
    (hw0_len : w1.toNat < ks1.wnext.length)
    (hw0_nc : w1.toNat / 2 < ks1.nc.toNat) (hw0_mc : w1.toNat < 2 * E.maxCl)
    (hcid_eq : cid = (w1 >>> (1 : BitVec 32))) (hnxt_eq : nxt = ks1.wnext[w1.toNat]?.getD 0#32)
    (hsz_ge : 2 ≤ kittenClauseSize ks1 (w1.toNat / 2))
    (hsz_ne2 : kittenClauseSize ks1 (w1.toNat / 2) ≠ 2)
    (har_slot : (ks1.arena[kittenClauseOff ks1 (w1.toNat / 2) + w1.toNat % 2]?.getD 0#32).toNat =
      nl.toNat)
    (hm : K1PropMem E kPtr ks0 ks1 Rfr m)
    (hQ : ∀ (confl : BitVec 32) (ks' : KittenState) (m' : Mem 64),
      KittenPropagatePost E P ks0 ks' confl → (kittenMem E kPtr ks' ⋆ Rfr) m' → Q (confl, ()) m')
    (hL1 : ∀ (chains' : List (List Nat)) (done' : List Nat) (prev' : BitVec 32)
      (ks' : KittenState) (m' : Mem 64),
      K1PropStateInv E P ks0 prop ks'.trl_end ks'.unass ks' →
      te1.toNat ≤ ks'.trl_end.toNat →
      ks'.vals[nl.toNat]? = some 2#8 →
      K1WChainCursor ks' nl.toNat chains' done' todo' prev' nxt →
      K1PropMem E kPtr ks0 ks' Rfr m' →
      L1 (ks'.trl_end, ks'.unass, tk1 + 1#64, vis1 + 1#64, prev', nxt, ()) m') :
    wp Γ Q X (k1PropNonbinExpr L1 E kPtr prop klvl te1 un1 tk1 vis1 prev1 w1 nl nxt cid) m := by
  dsimp only [k1PropNonbinExpr]
  sym =>
    fstep; fstep; fstep; fstep
    ftactic =>
      dsimp only
      exact k1_prop_nonbin_load L1 hE hsi hkl_eq hprop_lt hnl_lt hnl_f hw_ne hwc hw0_len
        hw0_nc hw0_mc hcid_eq hnxt_eq hsz_ge hsz_ne2 har_slot hm hQ hL1

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
