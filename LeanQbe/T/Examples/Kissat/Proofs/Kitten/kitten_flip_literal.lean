/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_flip_literal
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_ticks
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1FlipHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Watch
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `kitten_flip_literal` (`Proofs.Kitten.kitten_flip_literal`)

Proves `Func.wp Γ kitten_flip_literal_body` against `kittenFlipLiteralSpec` under
`framecalc.check true` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T LeanQbe.T.C0HeadStep
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

private def k1FlipNonbinExpr
    (L1 : Cont [i32, i32, i64, i64]) (B : Cont [i32, i32, i64, i64, Ty.bool])
    (E : KittenSub) (kPtr : BitVec 64) (lit prev w nxt bv : BitVec 32)
    (visits ticks : BitVec 64) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[]])
    (fun _Js => Blocks.cons
      (fun _ => k1FlipRelocExpr L1 B E kPtr lit prev w nxt visits ticks)
      Blocks.nil)
    (fun Js =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
          args := (Arg.var bv, Arg.var lit, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var bv, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), Arg.var p.fst, ()) } fun p =>
        Expr.load i8 (Arg.var p.fst) fun ld =>
        Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) } fun p =>
        Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld, ()) } fun p_1 =>
        Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p.fst, ()) } fun p =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
            args := (Arg.var p_1.fst, Arg.var p.fst, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.jump L1 (Arg.var nxt, Arg.var w, Arg.var (visits + 1#64), Arg.var ticks, ()))
          (Expr.jump Js.fst ()))
        (Expr.jump Js.fst ()))

private theorem k1_flip_nonbin_guard {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ks ksW : KittenState}
    {lit prev w nxt bv : BitVec 32} {visits ticks : BitVec 64}
    {chains : List (List Nat)} {done todo' : List Nat}
    {Rfr : Mem 64 → Prop} {m : Mem 64}
    (L1 : Cont [i32, i32, i64, i64])
    (B : Cont [i32, i32, i64, i64, Ty.bool])
    (hE : E.Valid) (hinvW : KittenInv E.cap P ksW) (w_mv : ksW.max_v = E.mv32)
    (w_nv : ksW.nv = ks.nv) (w_tl : kittenTailEq E.cap ks ksW)
    (w_na : ksW.nassump = ks.nassump) (w_as : ksW.assump = ks.assump)
    (w_va : ksW.vals = ks.vals) (w_la : ksW.lvlArr = ks.lvlArr) (w_nq : ksW.neq = ks.neq)
    (hlit_ltW : lit.toNat < 2 * ksW.nv.toNat)
    (hw_ne : w ≠ 0xFFFFFFFF#32) (hw_len : w.toNat < ksW.wnext.length)
    (hnxt : nxt = ksW.wnext[w.toNat]?.getD 0#32)
    (hbv_lt : bv.toNat < ksW.vals.length)
    (hwc : K1WChainCursor ksW lit.toNat chains done (w.toNat :: todo') prev w)
    (hwc_unfold : w.toNat < 2 * ksW.nc.toNat ∧ w.toNat < 2 * E.maxCl ∧
      (w >>> (1 : Nat)).toNat = w.toNat / 2 ∧ (w &&& 1#32).toNat = w.toNat % 2 ∧
      2 ≤ kittenClauseSize ksW (w.toNat / 2))
    (hnonbin : kittenClauseSize ksW (w.toNat / 2) ≠ 2)
    (hm : K1FlipMem E kPtr ksW Rfr m)
    (hB : ∀ (bst : BitVec 32 × BitVec 32 × BitVec 64 × BitVec 64 × Bool × KittenState) m',
      (KittenInv E.cap P bst.2.2.2.2.2 ∧
      bst.2.2.2.2.2.nv = ks.nv ∧ kittenTailEq E.cap ks bst.2.2.2.2.2 ∧
      bst.2.2.2.2.2.nassump = ks.nassump ∧ bst.2.2.2.2.2.assump = ks.assump ∧
      bst.2.2.2.2.2.vals = ks.vals ∧ bst.2.2.2.2.2.lvlArr = ks.lvlArr ∧
      bst.2.2.2.2.2.neq = ks.neq ∧ bst.2.2.2.2.2.max_v = E.mv32 ∧
      K1FlipMem E kPtr bst.2.2.2.2.2 Rfr m') →
      B (bst.2.1, bst.1, bst.2.2.1, bst.2.2.2.1, bst.2.2.2.2.1, ()) m')
    (hL1 : ∀ (st' : BitVec 32 × BitVec 32 × BitVec 64 × BitVec 64 ×
      List Nat × List Nat × KittenState × List (List Nat)) m',
      st'.2.2.2.2.2.1.length < (w.toNat :: todo').length →
      (K1WChainCursor st'.2.2.2.2.2.2.1 lit.toNat st'.2.2.2.2.2.2.2
          st'.2.2.2.2.1 st'.2.2.2.2.2.1 st'.1 st'.2.1 ∧
        KittenInv E.cap P st'.2.2.2.2.2.2.1 ∧ st'.2.2.2.2.2.2.1.nv = ks.nv ∧
        kittenTailEq E.cap ks st'.2.2.2.2.2.2.1 ∧
        st'.snd.2.2.2.2.2.1.nassump = ks.nassump ∧ st'.2.2.2.2.2.2.1.assump = ks.assump ∧
        st'.2.2.2.2.2.2.1.vals = ks.vals ∧ st'.2.2.2.2.2.2.1.lvlArr = ks.lvlArr ∧
        st'.2.2.2.2.2.2.1.neq = ks.neq ∧ st'.2.2.2.2.2.2.1.max_v = E.mv32 ∧
        K1FlipMem E kPtr st'.2.2.2.2.2.2.1 Rfr m') →
      L1 (st'.2.1, st'.1, st'.2.2.1, st'.2.2.2.1, ()) m') :
    wp Γ Q X (k1FlipNonbinExpr L1 B E kPtr lit prev w nxt bv visits ticks) m := by
  have hshW := kittenInv_shapes_at hE hinvW w_mv
  dsimp only [k1FlipNonbinExpr]
  refine wp_join0 (fun m1 => m1 = m) ?_ ?_
  · intro _Js0 m1 hm1
    rw [hm1, Blocks.get_here]
    exact k1_flip_reloc (w := w) L1 B hE hinvW w_mv w_nv w_tl w_na w_as w_va w_la w_nq
      hlit_ltW hw_ne hw_len hnxt hwc hwc_unfold hnonbin hm hB hL1
  · intro _Js0 hJs0
    dsimp only [K1FlipMem] at hm
    rw [k1f_pull2] at hm
    generalize hRt : (array (t := i32) kPtr (kittenHdrWords ksW) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ksW.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ksW.whead ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        (kittenInterleave ksW.wnext ksW.wblit) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ksW.clOff ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ksW.clSz ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ksW.arena ⋆
        (kittenFlipRest E kPtr ksW ⋆ Rfr)))))))) = Rtail at hm
    sym =>
      fsteps_nogrp
      · ftactic =>
          subst hRt
          rw [← k1f_pull2] at hm
          have hw_bn : BitVec.ofNat 32 w.toNat = w := by simp
          have hsk : K1WChainCursor ksW lit.toNat chains (done ++ [w.toNat]) todo' w
              (ksW.wnext[w.toNat]?.getD 0#32) := by
            simpa only [hw_bn] using k1WatchSkip_cursor hE hshW
              (by simpa only [hw_bn] using hwc) hw_len
          rw [hnxt]
          exact hL1 (w, ksW.wnext[w.toNat]?.getD 0#32, visits + 1#64, ticks,
            done ++ [w.toNat], todo', ksW, chains) m (by simp)
            ⟨hsk, hinvW, w_nv, w_tl, w_na, w_as, w_va, w_la, w_nq, w_mv, hm⟩
      · ftactic => exact rfl
      · ftactic => exact rfl

/-- FrameCalc `Func.wp` proof for `kitten_flip_literal`. -/
public theorem kitten_flip_literal_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec) :
    ∀ args m Q X, kittenFlipLiteralSpec args m Q X →
      Func.wp Γ kitten_flip_literal_body args m Q X := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨P, h, avail, maxV, scr, R, ⟨hhdr, hscr_len, hinv, hlit_lt⟩, hm, hQ⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks := kittenStateOfScratch L scr
  let E := kittenSubOf L ks.max_v.toNat
  have hL : L.Valid := kittenLayoutOfCap_valid hhdr.scr_ge hhdr.scratch_cap_lt
  have hE : E.Valid := kittenSubOf_valid hL ks.max_v.toNat
  have hev := kittenSub_effV_bounds hE; have hmc_b := kittenSub_maxCl_bounds hE
  have hac_b := kittenSub_acap_bounds hE
  have hsh : ks.ShapesOk E := hinv.shapes
  have hcl : KittenClausesOk E P ks := hinv.clauses
  have hnv := hcl.nv_le; have hnc := hcl.nc_le
  have hmv_ks : ks.max_v = E.mv32 := hcl.max_v_eq
  have hmc_ks : ks.max_cl = E.mc32 := hcl.max_cl_eq
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hhdr.scr_ge
  have hscr_len' : scr.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hkb_le : L.k6Base ≤ scr.length := by rw [hscr_len']; unfold KittenLayout.scrLen; omega
  let kPtr := L.kPtr h.scratch_buf
  let Rfr := array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R)
  have hmkFlip : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m →
      K1FlipMem E kPtr ks Rfr m := fun hm0 => by
    have h_scr : array (t := i32) h.scratch_buf scr =
        (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ kittenMem E kPtr ks) :=
      array_scratch_eq_kitten hL hscr_len'
    rw [h_scr] at hm0
    have hm0' : (kittenMem E kPtr ks ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆
        (Eq (h.At hp) ⋆ R))) m := by
      rw [k1_flip_post_sep_in (Eq (h.At hp))
        (array (t := i32) h.scratch_buf (scr.take L.k6Base)) (kittenMem E kPtr ks) R] at hm0
      exact hm0
    exact Eq.mp (congrFun (kittenMem_eq_flip_fr E kPtr ks Rfr) m) hm0'
  have hfinish : ∀ (ok : Bool) (ks' : KittenState) (m' : Mem 64),
      KittenInv L P ks' → ks'.max_v = E.mv32 → ks'.nv = ks.nv →
      kittenTailEq L ks ks' → ks'.nassump = ks.nassump → ks'.assump = ks.assump →
      ks'.neq = ks.neq → K1FlipMem E kPtr ks' Rfr m' → Q (ok, ()) m' :=
    fun ok ks' m' => k1_flip_post hhdr hscr_len hQ ok ks' m'
  unfold Func.wp kitten_flip_literal_body
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hMaxV
      dsimp only [kittenMaxVarsSpec]
      have hmv_eq : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, kittenLayout_mv32_toNat hL]
        have := (kittenMaxVars_bounds hhdr.scr_ge).2.1
        change (kittenMaxVars h.scratch_cap.toNat % 2 ^ 64) % 2 ^ 32 = L.maxV
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rfl
      sym =>
        fsteps_nogrp
        · ftactic =>
            exfalso
            have hmv0 : BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)) =
                0#32 := by assumption
            rw [hmv_eq] at hmv0
            have h0 := congrArg BitVec.toNat hmv0
            rw [kittenLayout_mv32_toNat hL, show (0#32 : BitVec 32).toNat = 0 from rfl] at h0
            have := hL.1; omega
        · ftactic =>
            rw [hmv_eq]; dsimp only
            rw [k1_flip_kPtr_eq_c0 L hL h.scratch_buf]
            have hmF0 : K1FlipMem E kPtr ks Rfr m := hmkFlip hm
            have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
            have hfinE : ∀ (ok : Bool) (ks' : KittenState) (m' : Mem 64),
                KittenInv E.cap P ks' → ks'.max_v = E.mv32 → ks'.nv = ks.nv →
                kittenTailEq E.cap ks ks' → ks'.nassump = ks.nassump →
                ks'.assump = ks.assump → ks'.neq = ks.neq →
                K1FlipMem E kPtr ks' Rfr m' → Q (ok, ()) m' :=
              fun ok ks' m' hi' =>
                hfinish ok ks' m' (by rwa [← kittenSubOf_cap L ks.max_v.toNat])
            clear hm
            have hinvE : KittenInv E.cap P ks := by
              rwa [kittenSubOf_cap L ks.max_v.toNat]
            have hret_f : K1FlipMem E kPtr ks Rfr m → Q (false, ()) m :=
              hfinE false ks m hinvE hmv_ks rfl (kittenTailEq_refl E.cap ks) rfl rfl rfl
            have hlit_2nv : lit.toNat < 2 * ks.nv.toNat := hlit_lt
            rw [show L.kPtr h.scratch_buf = kPtr from rfl]
            clear hfinish hmkFlip hmv_eq hkb_le hscr_len' hL_scr
              hscr_len hhdr hinv hlit_lt
            revert hmF0 hret_f hfinE hinvE hsh hcl hnv hnc hmv_ks hmc_ks hlit_2nv
              hev hmc_b hac_b hE hkh
            generalize E = _E
            generalize ks = _ks
            generalize kPtr = _kPtr
            generalize Rfr = _Rfr
            clear Rfr kPtr E ks
            revert _Rfr _kPtr _ks _E
            intro E ks kPtr Rfr hE hev hmc_b hac_b hsh hcl hnv hnc hmv_ks hmc_ks
              hmF0 hkh hfinish hinv hret_f hlit_2nv
            sym =>
              fsteps_nogrp
              · ftactic => exact hret_f hmF0
              · ftactic => exact hret_f hmF0
              · ftactic =>
                  have hlit_mv2 : lit.toNat < ks.vals.length := by
                    rw [hsh.vals_len]; omega
                  have hlit_v : (lit >>> (1 : Nat)).toNat < ks.lvlArr.length := by
                    rw [hsh.lvlArr_len]; have := (k1_bv32_div2_lt hlit_2nv).1; omega
                  rw [show (kittenHdrWords ks)[84 / 4] = E.mv32 from hmv_ks,
                    show (kittenHdrWords ks)[92 / 4] = E.mc32 from hmc_ks,
                    show BitVec.ofNat 64 32 * 4 = BitVec.ofNat 64 (4 * E.oLvl) from rfl,
                    k1_ptr_vals kPtr hE]
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hret_f hmF0
                    · ftactic => exact hret_f hmF0
                    · ftactic =>
                              rw [k1_ptr_whead kPtr hE, k1_ptr_wlink_step kPtr hE,
                                k1_ptr_cloff_step kPtr hE, k1_ptr_clsz_step kPtr hE,
                                k1_ptr_arena_step kPtr hE]
                              have hval1 : ks.vals[lit.toNat]? = some 1#8 := by
                                refine k1_flip_vals_some hsh (by omega) ?_
                                rw [List.getElem?_eq_getElem hlit_mv2, Option.getD_some]
                                refine k1_flip_u8_of_sw32 (by decide) ?_
                                exact (by assumption :
                                  BitVec.setWidth 32 (ks.vals[lit.toNat]'hlit_mv2) =
                                    BitVec.ofNat 32 1)
                              have hlvl_nz : ks.lvlArr[(lit >>> (1 : Nat)).toNat]?.getD 0#32 ≠
                                  0#32 := by
                                rw [List.getElem?_eq_getElem hlit_v, Option.getD_some]
                                exact (by assumption :
                                  ¬ ks.lvlArr[(lit >>> (1 : Nat)).toNat]'hlit_v = 0#32)
                              have hlit_wh : lit.toNat < ks.whead.length := by
                                rw [hsh.whead_len]; omega
                              obtain ⟨ch0, hwc0⟩ := K1WChainCursor.init hE hsh hnv hinv.watches
                                hlit_2nv
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_while_break_state
                                    (projBrk := fun bst : BitVec 32 × BitVec 32 × BitVec 64 ×
                                      BitVec 64 × Bool × KittenState =>
                                      (bst.2.1, bst.1, bst.2.2.1, bst.2.2.2.1, bst.2.2.2.2.1, ()))
                                    (fun bst m' => KittenInv E.cap P bst.2.2.2.2.2 ∧
                                      bst.2.2.2.2.2.nv = ks.nv ∧
                                      kittenTailEq E.cap ks bst.2.2.2.2.2 ∧
                                      bst.2.2.2.2.2.nassump = ks.nassump ∧
                                      bst.2.2.2.2.2.assump = ks.assump ∧
                                      bst.2.2.2.2.2.vals = ks.vals ∧
                                      bst.2.2.2.2.2.lvlArr = ks.lvlArr ∧
                                      bst.2.2.2.2.2.neq = ks.neq ∧
                                      bst.2.2.2.2.2.max_v = E.mv32 ∧
                                      K1FlipMem E kPtr bst.2.2.2.2.2 Rfr m')
                                    (α := BitVec 32 × BitVec 32 × BitVec 64 × BitVec 64 ×
                                      List Nat × List Nat × KittenState × List (List Nat))
                                    (fun st => (st.2.1, st.1, st.2.2.1, st.2.2.2.1, ()))
                                    (fun st => st.2.2.2.2.2.1.length)
                                    (fun st m' => K1WChainCursor st.2.2.2.2.2.2.1 lit.toNat
                                        st.2.2.2.2.2.2.2 st.2.2.2.2.1 st.2.2.2.2.2.1 st.1 st.2.1 ∧
                                      KittenInv E.cap P st.2.2.2.2.2.2.1 ∧
                                      st.2.2.2.2.2.2.1.nv = ks.nv ∧
                                      kittenTailEq E.cap ks st.2.2.2.2.2.2.1 ∧
                                      st.2.2.2.2.2.2.1.nassump = ks.nassump ∧
                                      st.2.2.2.2.2.2.1.assump = ks.assump ∧
                                      st.2.2.2.2.2.2.1.vals = ks.vals ∧
                                      st.2.2.2.2.2.2.1.lvlArr = ks.lvlArr ∧
                                      st.2.2.2.2.2.2.1.neq = ks.neq ∧
                                      st.2.2.2.2.2.2.1.max_v = E.mv32 ∧
                                      K1FlipMem E kPtr st.2.2.2.2.2.2.1 Rfr m') ?_ ?_ ?_
                                  · rintro B ⟨_, _, visits, ticks, ok, ksB⟩ m'
                                      ⟨hinvB, b_nv, b_tl, b_na, b_as, b_va, b_la, b_nq, b_mv, hmB⟩
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact k1_flip_break hAddTicks hE hinvB b_mv b_nv b_tl b_na
                                          b_as b_nq hlit_2nv (b_va.symm ▸ hval1)
                                          (b_la.symm ▸ hlvl_nz) hmB hfinish
                                  · rintro B L1 ⟨prev, w, visits, ticks, done, todo, ksW, chW⟩ m'
                                      hB ih ⟨hwc, hinvW, w_nv, w_tl, w_na, w_as, w_va, w_la, w_nq,
                                        w_mv, hmW⟩
                                    dsimp only at hwc hinvW w_nv w_tl w_na w_as w_va w_la
                                    dsimp only at w_nq w_mv hmW
                                    rw [Blocks.get_here]
                                    have hshW := kittenInv_shapes_at hE hinvW w_mv
                                    have hclW := kittenInv_clauses_at hE hinvW w_mv
                                    have hnvW := hclW.nv_le; have hncW := hclW.nc_le
                                    have hlit_ltW : lit.toNat < 2 * ksW.nv.toNat := w_nv ▸ hlit_2nv
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hw_ne : w ≠ 0xFFFFFFFF#32 := by assumption
                                          obtain ⟨w0, todo', hw0_len, rfl, rfl, hw0_nc, hw0_mc2,
                                              hw_tn, hw_div2, hw_mod2, hsz_ge, har_slot, hbv_nv,
                                              hbv_mem, hbin_iff, hbin_eq, _⟩ :=
                                            hwc.step_unfold hE hncW hlit_ltW hw_ne
                                          try dsimp only at hw0_len hw0_nc hw0_mc2 hw_tn hw_div2
                                          let w0b := BitVec.ofNat 32 w0
                                          have hwl_eq : ksW.wnext.length = ksW.wblit.length :=
                                            hshW.wnext_len.trans hshW.wblit_len.symm
                                          have hshl0 : (w0b <<< (1 : BitVec 32)).toNat =
                                              2 * w0 := by
                                            rw [show (w0b <<< (1 : BitVec 32)) = w0b <<< (1 : Nat)
                                              from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                                              Nat.pow_one, hw_tn, Nat.mod_eq_of_lt (by omega)]
                                            omega
                                          have hshl1 : ((w0b <<< (1 : BitVec 32)) + 1#32).toNat =
                                              2 * w0 + 1 := by
                                            rw [BitVec.toNat_add, hshl0,
                                              show (1#32 : BitVec 32).toNat = 1 from rfl,
                                              Nat.mod_eq_of_lt (by omega)]
                                          have hw_wl_ev : (w0b <<< (1 : BitVec 32)).toNat <
                                              (kittenInterleave ksW.wnext ksW.wblit).length := by
                                            rw [kittenInterleave_length hwl_eq, hshl0]; omega
                                          have hw_wl_od : ((w0b <<< (1 : BitVec 32)) + 1#32).toNat <
                                              (kittenInterleave ksW.wnext ksW.wblit).length := by
                                            rw [kittenInterleave_length hwl_eq, hshl1]; omega
                                          have hw0_wb : w0 < ksW.wblit.length := hwl_eq ▸ hw0_len
                                          have hbv_lt : ((ksW.wblit[w0]'hw0_wb) &&&
                                              0x7FFFFFFF#32).toNat < ksW.vals.length := by
                                            rw [hshW.vals_len]
                                            have hwb_get : (ksW.wblit[w0]'hw0_wb) =
                                                ksW.wblit[w0]?.getD 0#32 := by
                                              rw [List.getElem?_eq_getElem hw0_wb, Option.getD_some]
                                            rw [hwb_get]; omega
                                          have hbv_lt_wl : (((kittenInterleave ksW.wnext ksW.wblit)[
                                              (w0b <<< (1 : BitVec 32) +
                                                1#32).toNat]'hw_wl_od) &&&
                                              0x7FFFFFFF#32).toNat < ksW.vals.length := by
                                            have h1 : (kittenInterleave ksW.wnext ksW.wblit)[
                                                (w0b <<< (1 : BitVec 32) +
                                                  1#32).toNat]'hw_wl_od =
                                                ksW.wblit[w0]'hw0_wb := by
                                              simp only [hshl1]
                                              exact kittenInterleave_getElem_odd hwl_eq hw0_len
                                            simpa only [h1] using hbv_lt
                                          clear hbv_lt
                                          dsimp only
                                          dsimp only [K1FlipMem] at hmW
                                          rw [k1f_pull4, k1f_pull3, k1f_pull1] at hmW
                                          generalize hwl_def :
                                            kittenInterleave ksW.wnext ksW.wblit = wl
                                            at hmW hw_wl_ev hw_wl_od hbv_lt_wl
                                          generalize hRt_def :
                                            (array (t := i32) kPtr (kittenHdrWords ksW) ⋆
                                              (array (t := i32)
                                                (kPtr + BitVec.ofNat 64 (4 * E.oLvl))
                                                ksW.lvlArr ⋆
                                              (array (t := i32)
                                                (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
                                                ksW.whead ⋆
                                              (array (t := i32)
                                                (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
                                                ksW.clOff ⋆
                                              (array (t := i32)
                                                (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
                                                ksW.clSz ⋆
                                              (array (t := i32)
                                                (kPtr + BitVec.ofNat 64 (4 * E.oArena))
                                                ksW.arena ⋆
                                                (kittenFlipRest E kPtr ksW ⋆ Rfr))))))) =
                                              Rtail at hmW
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                subst hRt_def hwl_def
                                                rw [← k1f_pull1, ← k1f_pull3, ← k1f_pull4] at hmW
                                                exact hB (prev, w0b, visits + 1#64, ticks,
                                                  false, ksW) m' ⟨hinvW, w_nv, w_tl, w_na,
                                                  w_as, w_va, w_la, w_nq, w_mv, hmW⟩
                                            · ftactic =>
                                                subst hRt_def hwl_def
                                                rw [← k1f_pull1, ← k1f_pull3, ← k1f_pull4] at hmW
                                                exact hB (prev, w0b, visits + 1#64, ticks,
                                                  false, ksW) m' ⟨hinvW, w_nv, w_tl, w_na,
                                                  w_as, w_va, w_la, w_nq, w_mv, hmW⟩
                                            · ftactic =>
                                                subst hRt_def hwl_def
                                                rw [← k1f_pull1, ← k1f_pull3, ← k1f_pull4] at hmW
                                                have hsk := k1WatchSkip_cursor hE hshW hwc hw0_len
                                                have hnxt_eq : (kittenInterleave ksW.wnext
                                                    ksW.wblit)[(BitVec.ofNat 32 w0 <<< 1).toNat]'(
                                                    by exact hw_wl_ev) =
                                                    ksW.wnext[w0]?.getD 0#32 := by
                                                  simp only [show (BitVec.ofNat 32 w0 <<< 1) =
                                                      w0b <<< (1 : BitVec 32) from rfl, hshl0,
                                                    kittenInterleave_getElem_even hwl_eq hw0_len,
                                                    List.getElem?_eq_getElem hw0_len,
                                                    Option.getD_some]
                                                change L1 ((kittenInterleave ksW.wnext ksW.wblit)[
                                                  (BitVec.ofNat 32 w0 <<< 1).toNat]'_, w0b,
                                                  visits + 1#64, ticks, ()) m'
                                                rw [hnxt_eq]
                                                exact ih (w0b, ksW.wnext[w0]?.getD 0#32,
                                                  visits + 1#64, ticks, done ++ [w0], todo',
                                                  ksW, chW) m' (by simp)
                                                  ⟨hsk, hinvW, w_nv, w_tl, w_na, w_as, w_va,
                                                    w_la, w_nq, w_mv, hmW⟩
                                            · ftactic =>
                                                subst hRt_def hwl_def
                                                rw [← k1f_pull1, ← k1f_pull3, ← k1f_pull4] at hmW
                                                have hnonbin_w : (ksW.wblit[w0]?.getD 0#32 &&&
                                                    0x80000000#32) = 0#32 := by
                                                  have h1_lt : ((BitVec.ofNat 32 w0 <<< 1).toNat +
                                                      1) % 2 ^ 32 <
                                                      (kittenInterleave ksW.wnext
                                                        ksW.wblit).length := by
                                                    have hs : (BitVec.ofNat 32 w0 <<< 1) =
                                                        w0b <<< (1 : BitVec 32) := rfl
                                                    rw [hs, hshl0, Nat.mod_eq_of_lt (by omega),
                                                      kittenInterleave_length hwl_eq]
                                                    omega
                                                  have h1 : (kittenInterleave ksW.wnext
                                                      ksW.wblit)[((BitVec.ofNat 32 w0 <<< 1).toNat
                                                      + 1) % 2 ^ 32]'h1_lt &&&
                                                      0x80000000#32 = 0#32 := by
                                                    assumption
                                                  have hm2 : ((BitVec.ofNat 32 w0 <<< 1).toNat +
                                                      1) % 2 ^ 32 = 2 * w0 + 1 := by
                                                    have hs : (BitVec.ofNat 32 w0 <<< 1) =
                                                        w0b <<< (1 : BitVec 32) := rfl
                                                    rw [hs, hshl0, Nat.mod_eq_of_lt (by omega)]
                                                  have h_el : (kittenInterleave ksW.wnext
                                                      ksW.wblit)[((BitVec.ofNat 32 w0 <<< 1).toNat
                                                      + 1) % 2 ^ 32]'h1_lt =
                                                      ksW.wblit[w0]?.getD 0#32 := by
                                                    simp only [hm2,
                                                      kittenInterleave_getElem_odd hwl_eq hw0_len,
                                                      List.getElem?_eq_getElem hw0_wb,
                                                      Option.getD_some]
                                                  rwa [h_el] at h1
                                                have hsz_ne2 : kittenClauseSize ksW (w0 / 2) ≠
                                                    2 := fun h2 => by
                                                  have := hbin_iff.mpr h2
                                                  rw [hnonbin_w] at this; exact this rfl
                                                have hwc_u : w0b.toNat < 2 * ksW.nc.toNat ∧
                                                    w0b.toNat < 2 * E.maxCl ∧
                                                    (w0b >>> (1 : Nat)).toNat = w0b.toNat / 2 ∧
                                                    (w0b &&& 1#32).toNat = w0b.toNat % 2 ∧
                                                    2 ≤ kittenClauseSize ksW (w0b.toNat / 2) :=
                                                  ⟨hw_tn ▸ hw0_nc, hw_tn ▸ hw0_mc2,
                                                    by rw [hw_tn]; exact hw_div2,
                                                    by rw [hw_tn]; exact hw_mod2,
                                                    by rw [hw_tn]; exact hsz_ge⟩
                                                have hw_len' : w0b.toNat < ksW.wnext.length := by
                                                  rw [hw_tn]; exact hw0_len
                                                have hwc' : K1WChainCursor ksW lit.toNat chW done
                                                    (w0b.toNat :: todo') prev w0b := by
                                                  rw [hw_tn]; exact hwc
                                                have hsz_ne2' : kittenClauseSize ksW
                                                    (w0b.toNat / 2) ≠ 2 := by
                                                  rw [hw_tn]; exact hsz_ne2
                                                have hnxt_eq : (kittenInterleave ksW.wnext
                                                    ksW.wblit)[(BitVec.ofNat 32 w0 <<< 1).toNat]'(
                                                    by exact hw_wl_ev) =
                                                    ksW.wnext[w0b.toNat]?.getD 0#32 := by
                                                  have h_ev : (BitVec.ofNat 32 w0 <<< 1).toNat =
                                                      2 * w0 := hshl0
                                                  simp only [h_ev,
                                                    kittenInterleave_getElem_even hwl_eq hw0_len]
                                                  dsimp only [w0b]
                                                  rw [hw_tn, List.getElem?_eq_getElem hw0_len,
                                                    Option.getD_some]
                                                exact k1_flip_nonbin_guard (w := w0b) L1 B hE hinvW
                                                  w_mv w_nv w_tl w_na w_as w_va w_la w_nq hlit_ltW
                                                  hw_ne hw_len' hnxt_eq hbv_lt_wl hwc' hwc_u
                                                  hsz_ne2' hmW hB (fun st' m'' hlt => ih st' m''
                                                    (by dsimp only; rw [hw_tn] at hlt; exact hlt))
                                      · ftactic =>
                                          exact hB (prev, w, visits, ticks, true, ksW) m'
                                            ⟨hinvW, w_nv, w_tl, w_na, w_as, w_va, w_la, w_nq,
                                              w_mv, hmW⟩
                                  · intro B L1 hB hL1
                                    have hwh0 : ks.whead[lit.toNat]?.getD 0#32 =
                                        ks.whead[lit.toNat]'hlit_wh := by
                                      rw [List.getElem?_eq_getElem hlit_wh, Option.getD_some]
                                    rw [← hwh0]
                                    exact wp_jump_state (proj := fun st : BitVec 32 × BitVec 32 ×
                                        BitVec 64 × BitVec 64 × List Nat × List Nat ×
                                        KittenState × List (List Nat) =>
                                        (st.2.1, st.1, st.2.2.1, st.2.2.2.1, ()))
                                      (0xFFFFFFFF#32, ks.whead[lit.toNat]?.getD 0#32, 0#64, 1#64,
                                        [], ch0[lit.toNat]?.getD [], ks, ch0) rfl
                                      (hL1 _ m ⟨hwc0, hinv, rfl,
                                        kittenTailEq_refl E.cap ks, rfl, rfl,
                                        rfl, rfl, rfl, hmv_ks, hmF0⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
