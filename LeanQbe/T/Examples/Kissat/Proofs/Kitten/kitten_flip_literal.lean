/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_flip_literal
public import LeanQbe.T.Examples.Kissat.Spec.Lib.KittenFull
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

private theorem k1_flip_bv_skip {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {vals : List (BitVec 8)}
    {bv lit1 nxt w0b : BitVec 32} {visits1 ticks : BitVec 64}
    {Rtail : Mem 64 → Prop} {m : Mem 64}
    (L1 : Cont [i32, i32, i64, i64]) (Js : Cont [])
    (hbv_lt : bv.toNat < vals.length)
    (hm : (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals ⋆ Rtail) m)
    (hskip : L1 (nxt, w0b, visits1, ticks, ()) m)
    (hnext : Js () m) :
    wp Γ Q X
      (Expr.let_
         { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
           args := (Arg.var bv, Arg.var lit1, ()) } fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var bv, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), Arg.var p.fst, ()) }
            fun p =>
          Expr.load i8 (Arg.var p.fst) fun ld =>
          Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) } fun p =>
          Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld, ()) } fun p1 =>
          Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p.fst, ()) } fun p =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
              args := (Arg.var p1.fst, Arg.var p.fst, ()) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.jump L1 (Arg.var nxt, Arg.var w0b, Arg.var visits1, Arg.var ticks, ()))
            (Expr.jump Js ()))
         (Expr.jump Js ())) m := by
  sym =>
    fsteps_nogrp

private theorem k1_flip_lit_norm {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ks : KittenState}
    {lit : BitVec 32} {Rfr : Mem 64 → Prop} {m : Mem 64}
    (Jlit : Cont [i32])
    (hsh : ks.ShapesOk E) (hinv : KittenInv E.cap P ks) (hnv : ks.nv.toNat ≤ E.effV)
    (hlit_2nv : lit.toNat < 2 * ks.nv.toNat) (hlit_mv2 : lit.toNat < ks.vals.length)
    (hval_ne0 : ks.vals[lit.toNat]? ≠ some 0#8)
    (hlvl_nz0 : ks.lvlArr[(lit >>> (1 : Nat)).toNat]?.getD 0#32 ≠ 0#32)
    (hm : (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆ Rfr) m)
    (hJlit : ∀ (l : BitVec 32) m1,
      (m1 = m ∧ l.toNat < 2 * ks.nv.toNat ∧ ks.vals[l.toNat]? = some 1#8 ∧
        ks.lvlArr[(l >>> (1 : Nat)).toNat]?.getD 0#32 ≠ 0#32) → Jlit (l, ()) m1) :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) } fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), Arg.var p.fst, ()) } fun p =>
       Expr.load i8 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 2, ()) } fun p =>
       Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld, ()) } fun p1 =>
       Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p.fst, ()) } fun p =>
       Expr.let_
         { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
           args := (Arg.var p1.fst, Arg.var p.fst, ()) } fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.let_
            { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var lit, Arg.imm 1, ()) }
            fun p => Expr.jump Jlit (Arg.var p.fst, ()))
         (Expr.jump Jlit (Arg.var lit, ()))) m := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hc2 : BitVec.setWidth 32 (ks.vals[lit.toNat]'hlit_mv2) = BitVec.ofNat 32 2 := by
          assumption
        have hv2 : ks.vals[lit.toNat]? = some 2#8 := by
          rw [List.getElem?_eq_getElem hlit_mv2, k1_flip_u8_of_sw32 (by decide) hc2]
        obtain ⟨hn_eq, hn_lt⟩ := k1_bv32_xor1_lt hlit_2nv
        have hnl_len : (lit ^^^ 1#32).toNat < ks.vals.length := by
          rw [hsh.vals_len]; omega
        have hn_xor : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := hn_eq
        have hv1_d : ks.vals[(lit ^^^ 1#32).toNat]?.getD 0#8 = 1#8 := by
          rw [hn_xor]
          have hneg := hinv.assign.vals_neg_iff (lit.toNat ^^^ 1) (by rwa [← hn_xor])
          have hxx : (lit.toNat ^^^ 1) ^^^ 1 = lit.toNat := by
            rcases k1_nat_xor1_cases lit.toNat with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h2]; rcases k1_nat_xor1_cases (lit.toNat + 1) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            · rw [h2]; rcases k1_nat_xor1_cases (lit.toNat - 1) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          rw [hxx] at hneg
          exact hneg.mpr (by rw [hv2]; rfl)
        have hv1 : ks.vals[(lit ^^^ 1#32).toNat]? = some 1#8 := by
          rw [List.getElem?_eq_getElem hnl_len] at hv1_d ⊢
          exact congrArg some hv1_d
        have hdiv : ((lit ^^^ 1#32) >>> (1 : Nat)).toNat = (lit >>> (1 : Nat)).toNat := by
          simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one, hn_xor]
          rcases k1_nat_xor1_cases lit.toNat with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        exact ⟨rfl, hn_lt, hv1,
          by simpa only [show (lit ^^^ 1 : BitVec 32) = lit ^^^ 1#32 from rfl, hdiv] using hlvl_nz0⟩
    · ftactic =>
        have hc2 : BitVec.setWidth 32 (ks.vals[lit.toNat]'hlit_mv2) ≠ BitVec.ofNat 32 2 := by
          assumption
        have hv_ne2 : ks.vals[lit.toNat]?.getD 0#8 ≠ 2#8 := fun h2 => by
          rw [List.getElem?_eq_getElem hlit_mv2, Option.getD_some] at h2
          exact hc2 (by rw [h2]; decide)
        have hv_ne0 : ks.vals[lit.toNat]?.getD 0#8 ≠ 0#8 := fun h0 => by
          rw [List.getElem?_eq_getElem hlit_mv2, Option.getD_some] at h0
          exact hval_ne0 (by rw [List.getElem?_eq_getElem hlit_mv2, h0])
        have hv1_d : ks.vals[lit.toNat]?.getD 0#8 = 1#8 := by
          rcases hinv.assign.vals_dom lit.toNat hlit_2nv with h0 | h1 | h2
          · exact absurd h0 hv_ne0
          · exact h1
          · exact absurd h2 hv_ne2
        have hv1 : ks.vals[lit.toNat]? = some 1#8 := by
          rw [List.getElem?_eq_getElem hlit_mv2] at hv1_d ⊢
          exact congrArg some hv1_d
        exact ⟨rfl, hlit_2nv, hv1, hlvl_nz0⟩

/-- FrameCalc `Func.wp` proof for `kitten_flip_literal` against `kittenFlipLiteralFullSpec`. -/
public theorem kitten_flip_literal_full_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec) :
    ∀ args m Q X, kittenFlipLiteralFullSpec args m Q X →
      Func.wp Γ kitten_flip_literal_body args m Q X := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨P, h, scr, R, ⟨hscr_ge, hscr_lt, hscr_len, hinv, hlit_lt⟩, hm, hQ⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks := kittenStateOfScratch L scr
  let E := kittenSubOf L ks.max_v.toNat
  have hL : L.Valid := kittenLayoutOfCap_valid hscr_ge hscr_lt
  have hE : E.Valid := kittenSubOf_valid hL ks.max_v.toNat
  have hev := kittenSub_effV_bounds hE; have hmc_b := kittenSub_maxCl_bounds hE
  have hac_b := kittenSub_acap_bounds hE
  have hsh : ks.ShapesOk E := hinv.shapes
  have hcl : KittenClausesOk E P ks := hinv.clauses
  have hnv := hcl.nv_le; have hnc := hcl.nc_le
  have hmv_ks : ks.max_v = E.mv32 := hcl.max_v_eq
  have hmc_ks : ks.max_cl = E.mc32 := hcl.max_cl_eq
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hscr_ge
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
    fun ok ks' m' => k1_flip_post hscr_ge hscr_lt hscr_len hQ ok ks' m'
  unfold Func.wp kitten_flip_literal_body
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hMaxV
      dsimp only [kittenMaxVarsSpec]
      have hmv_eq : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 := by
        have := kittenLayout_mv32_toNat hL; have := (kittenMaxVars_bounds hscr_ge).2.1
        have : L.maxV = kittenMaxVars h.scratch_cap.toNat := rfl; grind
      sym =>
        fsteps_nogrp
        · ftactic =>
            exfalso
            have hmv0 : BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)) =
                0#32 := by assumption
            rw [hmv_eq] at hmv0
            have := kittenLayout_mv32_toNat hL; have := hL.1; grind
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
              hscr_len hscr_ge hscr_lt hinv hlit_lt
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
                  have hlit_mv2 : lit.toNat < ks.vals.length := by rw [hsh.vals_len]; omega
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
                        have hval_ne0 : ks.vals[lit.toNat]? ≠ some 0#8 := fun h0 => by
                          have hc0 : BitVec.setWidth 32 (ks.vals[lit.toNat]'hlit_mv2) ≠
                              BitVec.ofNat 32 0 := by assumption
                          rw [List.getElem?_eq_getElem hlit_mv2] at h0
                          exact hc0 (by rw [Option.some.inj h0]; decide)
                        have hlvl_nz0 : ks.lvlArr[(lit >>> (1 : Nat)).toNat]?.getD 0#32 ≠
                            0#32 := by
                          rw [List.getElem?_eq_getElem hlit_v, Option.getD_some]
                          exact (by assumption :
                            ¬ ks.lvlArr[(lit >>> (1 : Nat)).toNat]'hlit_v = 0#32)
                        refine wp_join_state (ts := [i32]) (α := BitVec 32)
                          (fun l => (l, ()))
                          (fun l m1 => m1 = m ∧ l.toNat < 2 * ks.nv.toNat ∧
                            ks.vals[l.toNat]? = some 1#8 ∧
                            ks.lvlArr[(l >>> (1 : Nat)).toNat]?.getD 0#32 ≠ 0#32) ?_ ?_
                        · rintro Jlit lit1 m1 ⟨rfl, hlit1_2nv, hval1, hlvl_nz⟩
                          rw [Blocks.get_here]
                          have hlit1_wh : lit1.toNat < ks.whead.length := by
                            rw [hsh.whead_len]; omega
                          obtain ⟨ch0, ws0, hwc0⟩ := K1WChainCursor.init hE hsh hnv hinv.watches
                            hlit1_2nv
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rw [k1_ptr_whead kPtr hE, k1_ptr_wlink_step kPtr hE,
                                k1_ptr_cloff_step kPtr hE, k1_ptr_clsz_step kPtr hE,
                                k1_ptr_arena_step kPtr hE, k1_ptr_wtail_step kPtr hE]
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
                                    (α := K1FlipL1St)
                                    (fun st => (st.w, st.prev, st.visits, st.ticks, ()))
                                    (fun st => st.todo.length)
                                    (fun st m' => K1WChainCursor st.ks lit1.toNat
                                        st.chains st.wslot st.done st.todo st.prev st.w ∧
                                      KittenInv E.cap P st.ks ∧
                                      st.ks.nv = ks.nv ∧
                                      kittenTailEq E.cap ks st.ks ∧
                                      st.ks.nassump = ks.nassump ∧
                                      st.ks.assump = ks.assump ∧
                                      st.ks.vals = ks.vals ∧
                                      st.ks.lvlArr = ks.lvlArr ∧
                                      st.ks.neq = ks.neq ∧
                                      st.ks.max_v = E.mv32 ∧
                                      K1FlipMem E kPtr st.ks Rfr m') ?_ ?_ ?_
                                  · rintro B ⟨_, _, visits, ticks, ok, ksB⟩ m'
                                      ⟨hinvB, b_nv, b_tl, b_na, b_as, b_va, b_la, b_nq, b_mv, hmB⟩
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact k1_flip_break hAddTicks hE hinvB b_mv b_nv b_tl b_na
                                          b_as b_nq hlit1_2nv (b_va.symm ▸ hval1)
                                          (b_la.symm ▸ hlvl_nz) hmB hfinish
                                  · rintro B L1 ⟨prev, w, visits, ticks, done, todo, ksW, chW, wsW⟩
                                      m' hB ih ⟨hwc, hinvW, w_nv, w_tl, w_na, w_as, w_va, w_la,
                                        w_nq, w_mv, hmW⟩
                                    dsimp only at hwc hinvW w_nv w_tl w_na w_as w_va w_la
                                    dsimp only at w_nq w_mv hmW
                                    rw [Blocks.get_here]
                                    have hshW := kittenInv_shapes_at hE hinvW w_mv
                                    have hclW := kittenInv_clauses_at hE hinvW w_mv
                                    have hnvW := hclW.nv_le; have hncW := hclW.nc_le
                                    have hlit_ltW : lit1.toNat < 2 * ksW.nv.toNat :=
                                      w_nv ▸ hlit1_2nv
                                    sym =>
                                      fstep; fstep
                                      · ftactic =>
                                          have hw_ne : w ≠ 0xFFFFFFFF#32 := by assumption
                                          obtain ⟨w0, todo', hw0_len, rfl, rfl, hw0_nc, hw0_mc2,
                                              hw_tn, hw_div2, hws_lt, _, hsz_ge, har_slot, hbv_nv,
                                              _, _, _, htail_wc⟩ :=
                                            hwc.step_unfold hE hncW hlit_ltW hw_ne
                                          let w0b := BitVec.ofNat 32 w0
                                          have hwl_eq : ksW.wnext.length = ksW.wblit.length :=
                                            hshW.wnext_len.trans hshW.wblit_len.symm
                                          have hshl0 : (w0b <<< (1 : Nat)).toNat =
                                              2 * w0 := by grind
                                          have hshl1 : ((w0b <<< (1 : Nat)) + 1#32).toNat =
                                              2 * w0 + 1 := by grind
                                          have hw_wl_ev : (w0b <<< (1 : Nat)).toNat <
                                              (kittenInterleave ksW.wnext ksW.wblit).length := by
                                            rw [kittenInterleave_length hwl_eq, hshl0]; omega
                                          have hw_wl_od : ((w0b <<< (1 : Nat)) + 1#32).toNat <
                                              (kittenInterleave ksW.wnext ksW.wblit).length := by
                                            rw [kittenInterleave_length hwl_eq, hshl1]; omega
                                          have hw0_wb : w0 < ksW.wblit.length := hwl_eq ▸ hw0_len
                                          have hnxt_eq : (kittenInterleave ksW.wnext ksW.wblit)[
                                              (w0b <<< (1 : Nat)).toNat]'hw_wl_ev =
                                              ksW.wnext[w0]?.getD 0#32 := by
                                            simp only [hshl0,
                                              kittenInterleave_getElem_even hwl_eq hw0_len,
                                              List.getElem?_eq_getElem hw0_len, Option.getD_some]
                                          have hwb_eq : (kittenInterleave ksW.wnext ksW.wblit)[
                                              ((w0b <<< (1 : Nat)) + 1#32).toNat]'hw_wl_od =
                                              ksW.wblit[w0]?.getD 0#32 := by
                                            simp only [hshl1,
                                              kittenInterleave_getElem_odd hwl_eq hw0_len,
                                              List.getElem?_eq_getElem hw0_wb, Option.getD_some]
                                          have hbv_lt : ((ksW.wblit[w0]?.getD 0#32) &&&
                                              0x7FFFFFFF#32).toNat < ksW.vals.length := by
                                            rw [hshW.vals_len]; omega
                                          dsimp only [K1FlipMem] at hmW
                                          rw [k1f_pull4] at hmW
                                          generalize hwl_def :
                                            kittenInterleave ksW.wnext ksW.wblit = wl
                                            at hmW hw_wl_ev hw_wl_od hnxt_eq hwb_eq
                                          generalize hRt1 :
                                            (array (t := i32) kPtr (kittenHdrWords ksW) ⋆
                                              (array (t := i32)
                                                (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ksW.lvlArr ⋆
                                              (array (t := i8)
                                                (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ksW.vals ⋆
                                              (array (t := i32)
                                                (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ksW.whead ⋆
                                              (array (t := i32)
                                                (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ksW.clOff ⋆
                                              (array (t := i32)
                                                (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ksW.clSz ⋆
                                              (array (t := i32)
                                                (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ksW.wtail ⋆
                                              (array (t := i32)
                                                (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ksW.arena ⋆
                                                (kittenFlipRest E kPtr ksW ⋆ Rfr))))))))) =
                                              Rtail1 at hmW
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              subst hRt1 hwl_def
                                              rw [← k1f_pull4] at hmW
                                              rw [hnxt_eq, hwb_eq]
                                              refine wp_join0 (fun m2 => m2 = m') ?_ ?_
                                              · intro _Js2 m2 hm2
                                                rw [hm2, Blocks.get_here]
                                                sym =>
                                                  fstep; fstep; fstep; fstep
                                                  · ftactic =>
                                                      exact k1_flip_tail_walk B hE hshW htail_wc
                                                        hmW fun vis' =>
                                                        hB (prev, w0b, vis', ticks + 1#64, false,
                                                          ksW) m' ⟨hinvW, w_nv, w_tl, w_na, w_as,
                                                            w_va, w_la, w_nq, w_mv, hmW⟩
                                                  · ftactic =>
                                                      have hwc_u : w0b.toNat < 2 * ksW.nc.toNat ∧
                                                          w0b.toNat < 2 * E.maxCl ∧
                                                          (w0b >>> (1 : Nat)).toNat =
                                                            w0b.toNat / 2 ∧
                                                          wsW w0b.toNat < 2 ∧
                                                          2 ≤ kittenClauseSize ksW
                                                            (w0b.toNat / 2) ∧
                                                          (ksW.arena[kittenClauseOff ksW
                                                            (w0b.toNat / 2) +
                                                            wsW w0b.toNat]?.getD 0#32).toNat =
                                                            lit1.toNat :=
                                                        ⟨hw_tn ▸ hw0_nc, hw_tn ▸ hw0_mc2,
                                                          by rw [hw_tn]; exact hw_div2,
                                                          by rw [hw_tn]; exact hws_lt,
                                                          by rw [hw_tn]; exact hsz_ge,
                                                          by rw [hw_tn]; exact har_slot⟩
                                                      have hw_len' : w0b.toNat < ksW.wnext.length :=
                                                        by rw [hw_tn]; exact hw0_len
                                                      have hwc' : K1WChainCursor ksW lit1.toNat chW
                                                          wsW done (w0b.toNat :: todo') prev w0b :=
                                                        by rw [hw_tn]; exact hwc
                                                      have hnxt' : ksW.wnext[w0]?.getD 0#32 =
                                                          ksW.wnext[w0b.toNat]?.getD 0#32 := by
                                                        rw [hw_tn]
                                                      exact k1_flip_reloc (w := w0b) L1 B hE hinvW
                                                        w_mv w_nv w_tl w_na w_as w_va w_la w_nq
                                                        hlit_ltW hw_ne hw_len' hnxt' htail_wc hwc'
                                                        hwc_u hmW hB (fun st' m'' hlt => ih st' m''
                                                          (by dsimp only; rw [hw_tn] at hlt;
                                                              exact hlt))
                                              · intro _Js2 hJs2
                                                have hmW_v := hmW
                                                rw [k1f_pull2] at hmW_v
                                                exact k1_flip_bv_skip L1 _Js2 hbv_lt hmW_v
                                                  (ih ⟨w0b, ksW.wnext[w0]?.getD 0#32,
                                                    visits + 1#64, ticks, done ++ [w0], todo',
                                                    ksW, chW, wsW⟩ m' (Nat.lt_succ_self _)
                                                    ⟨k1WatchSkip_cursor hE hshW hwc hw0_len,
                                                      hinvW, w_nv, w_tl, w_na, w_as, w_va,
                                                      w_la, w_nq, w_mv, hmW⟩)
                                                  (hJs2 m' rfl)
                                      · ftactic =>
                                          exact hB (prev, w, visits, ticks, true, ksW) m'
                                            ⟨hinvW, w_nv, w_tl, w_na, w_as, w_va, w_la, w_nq,
                                              w_mv, hmW⟩
                                  · intro B L1 hB hL1
                                    have hwh0 : ks.whead[lit1.toNat]?.getD 0#32 =
                                        ks.whead[lit1.toNat]'hlit1_wh := by
                                      rw [List.getElem?_eq_getElem hlit1_wh, Option.getD_some]
                                    rw [← hwh0]
                                    exact wp_jump_state (proj := fun st : K1FlipL1St =>
                                        (st.w, st.prev, st.visits, st.ticks, ()))
                                      ⟨0xFFFFFFFF#32, ks.whead[lit1.toNat]?.getD 0#32, 0#64, 1#64,
                                        [], ch0[lit1.toNat]?.getD [], ks, ch0, ws0⟩ rfl
                                      (hL1 _ m1 ⟨hwc0, hinv, rfl,
                                        kittenTailEq_refl E.cap ks, rfl, rfl,
                                        rfl, rfl, rfl, hmv_ks, hmF0⟩)
                        · intro Jlit hJlit
                          have hmF_v := hmF0
                          rw [k1f_pull2] at hmF_v
                          exact k1_flip_lit_norm Jlit hsh hinv hnv hlit_2nv hlit_mv2
                            hval_ne0 hlvl_nz0 hmF_v hJlit

/-- FrameCalc `Func.wp` proof for `kitten_flip_literal` against `kittenFlipLiteralSpec`. -/
public theorem kitten_flip_literal_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec) :
    ∀ args m Q X, kittenFlipLiteralSpec args m Q X →
      Func.wp Γ kitten_flip_literal_body args m Q X := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨P, h, _, _, scr, R, ⟨hhdr, hlen, hinv, hlit⟩, hm, hQ⟩
  exact kitten_flip_literal_full_wp Γ hMaxV hAddTicks (hp, lit, ()) m Q X
    ⟨P, h, scr, R, ⟨hhdr.scr_ge, hhdr.scratch_cap_lt, hlen, hinv, hlit⟩, hm, hQ⟩

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
