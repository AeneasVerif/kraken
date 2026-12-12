/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_watch_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof for `kitten_watch_clause` (`Proofs.Kitten.kitten_watch_clause`)

Zero `Proof.*` imports, zero `public section`, `set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

private theorem k1_wc_ptr_clsz {E : KittenSub} (hE : E.Valid) (kPtr : BitVec 64) :
    ((kPtr + BitVec.ofNat 64 (4 * E.oWLink)) +
        BitVec.setWidth 64 (E.mc32 <<< (2 : Nat)) * 4) +
      BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClSz) := by
  rw [k1_ptr_cloff_step kPtr hE, k1_ptr_clsz_step kPtr hE]

private theorem k1_wc_w0_shl1 {nc : Nat} {cid : BitVec 32} (h : cid.toNat < nc) (hnc : nc ≤ 32768) :
    ((cid <<< 1) <<< 1).toNat = 2 * (cid <<< 1).toNat ∧
    ((cid <<< 1) <<< 1 + 1#32).toNat = 2 * (cid <<< 1).toNat + 1 ∧
    ((cid <<< 1) <<< 1 + 1#32).toNat < 4 * nc := by
  have := k1_bv32_cid_w0 h hnc; grind

private theorem k1_wc_w1_shl1 {nc : Nat} {cid : BitVec 32} (h : cid.toNat < nc) (hnc : nc ≤ 32768) :
    (((cid <<< 1) ||| 1#32) <<< 1).toNat = 2 * ((cid <<< 1) ||| 1#32).toNat ∧
    (((cid <<< 1) ||| 1#32) <<< 1 + 1#32).toNat = 2 * ((cid <<< 1) ||| 1#32).toNat + 1 ∧
    (((cid <<< 1) ||| 1#32) <<< 1 + 1#32).toNat < 4 * nc := by
  have := k1_bv32_cid_w1 h hnc; grind

private theorem k1_wc_ptr_wtail {E : KittenSub} (hE : E.Valid) (kPtr : BitVec 64) :
    (((kPtr + BitVec.ofNat 64 (4 * E.oWLink)) +
        BitVec.setWidth 64 (E.mc32 <<< (2 : Nat)) * 4) +
      BitVec.setWidth 64 E.mc32 * 4) +
      BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWTail) := by
  rw [k1_wc_ptr_clsz hE kPtr, k1_ptr_wtail_step kPtr hE]

private theorem k1_wc_step0_shl {w : BitVec 32} {mc : Nat}
    (hw : w.toNat < 2 * mc) (hmc : mc ≤ 32768) :
    (w <<< 1).toNat = 2 * w.toNat ∧
    (w <<< 1 + 1#32).toNat = 2 * w.toNat + 1 ∧
    (w <<< 1 + 1#32).toNat < 4 * mc := by
  grind

private theorem k1_wc_w0_ne_w1 (cid : BitVec 32) (hcid : cid.toNat < 32768) :
    cid <<< 1 ≠ (cid <<< 1) ||| 1#32 := by
  have h0 := (k1_bv32_cid_w0 hcid (by omega)).1
  have h1 := (k1_bv32_cid_w1 hcid (by omega)).1
  intro h; rw [h] at h0; omega

private theorem k1_wc_step0_wl_even_odd {wn wb : List (BitVec 32)} {w vo : BitVec 32} {mc : Nat}
    (hwn_eq : wn.length = wb.length) (hwn_mc : wn.length = 2 * mc)
    (hw : w.toNat < 2 * mc) (hmc : mc ≤ 32768)
    {tl : BitVec 32} (_htl_ne : tl ≠ 0xFFFFFFFF#32)
    (htl_bd : tl.toNat < 2 * mc) (hne : w.toNat ≠ tl.toNat) :
    (((kittenInterleave wn wb).set (w <<< 1).toNat 0xFFFFFFFF#32).set
      (w <<< 1 + 1#32).toNat vo).set (tl <<< 1).toNat w =
      kittenInterleave ((wn.set tl.toNat w).set w.toNat 0xFFFFFFFF#32)
        (wb.set w.toNat vo) := by
  have hw_len : w.toNat < wn.length := by omega
  have htl_wn : tl.toNat < wn.length := by omega
  have hwp : (w <<< 1).toNat = 2 * w.toNat ∧ (w <<< 1 + 1#32).toNat = 2 * w.toNat + 1 := by grind
  have htp : (tl <<< 1).toNat = 2 * tl.toNat := by grind
  have hev1 : (kittenInterleave wn wb).set (w <<< 1).toNat 0xFFFFFFFF#32 =
      kittenInterleave (wn.set w.toNat 0xFFFFFFFF#32) wb := by
    rw [hwp.1]; exact kittenInterleave_set_even _ hwn_eq hw_len
  have hodd1 : (kittenInterleave (wn.set w.toNat 0xFFFFFFFF#32) wb).set
      (w <<< 1 + 1#32).toNat vo =
      kittenInterleave (wn.set w.toNat 0xFFFFFFFF#32) (wb.set w.toNat vo) := by
    rw [hwp.2]; exact kittenInterleave_set_odd _ (by simp [hwn_eq]) (by simp [hw_len])
  have hev2 : (kittenInterleave (wn.set w.toNat 0xFFFFFFFF#32)
      (wb.set w.toNat vo)).set (tl <<< 1).toNat w =
      kittenInterleave ((wn.set w.toNat 0xFFFFFFFF#32).set tl.toNat w)
        (wb.set w.toNat vo) := by
    rw [htp]; exact kittenInterleave_set_even _ (by simp [hwn_eq]) (by simp [htl_wn])
  rw [hev1, hodd1, hev2, List.set_comm 0xFFFFFFFF#32 w hne]

private theorem k1_wc_step0_wl_nil {wn wb : List (BitVec 32)} {w vo : BitVec 32} {mc : Nat}
    (hwn_eq : wn.length = wb.length) (hwn_mc : wn.length = 2 * mc)
    (hw : w.toNat < 2 * mc) (hmc : mc ≤ 32768) :
    ((kittenInterleave wn wb).set (w <<< 1).toNat 0xFFFFFFFF#32).set
      (w <<< 1 + 1#32).toNat vo =
      kittenInterleave (wn.set w.toNat 0xFFFFFFFF#32) (wb.set w.toNat vo) := by
  have hw_len : w.toNat < wn.length := by omega
  have hwp : (w <<< 1).toNat = 2 * w.toNat ∧ (w <<< 1 + 1#32).toNat = 2 * w.toNat + 1 := by grind
  rw [hwp.1, kittenInterleave_set_even _ hwn_eq hw_len, hwp.2,
    kittenInterleave_set_odd _ (by simp [hwn_eq]) (by simp [hw_len])]

private theorem k1_wc_tail_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {l w : BitVec 32}
    {hdr csz : List (BitVec 32)} {wh wn wb wt : List (BitVec 32)}
    {vo : BitVec 32} (hmc : E.maxCl ≤ 32768) (hev : l.toNat < 2 * E.effV)
    (hwn_eq : wn.length = wb.length) (hw : w.toNat < 2 * E.maxCl)
    (hwh_len : wh.length = 2 * E.effV) (hwt_len : wt.length = 2 * E.effV)
    (htl_bd : wt[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      ((wt[l.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
        wt[l.toNat]?.getD 0xFFFFFFFF#32 ≠ w))
    (hwn_mc : wn.length = 2 * E.maxCl)
    {pwl : List (BitVec 32)}
    (hpwl_eq : pwl = ((kittenInterleave wn wb).set (w <<< 1).toNat 0xFFFFFFFF#32).set
      (w <<< 1 + 1#32).toNat vo)
    {rest : Mem 64 → Prop} {m : Mem 64} (J : Cont [])
    (hm : (array (t := i32) kPtr hdr ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) wh ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) pwl ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) csz ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) wt ⋆ rest))))) m)
    (hJ : ∀ m',
      (array (t := i32) kPtr hdr ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
          (if wt[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then wh.set l.toNat w else wh) ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
            (kittenInterleave
              ((if wt[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then wn
                else wn.set (wt[l.toNat]?.getD 0xFFFFFFFF#32).toNat w).set w.toNat 0xFFFFFFFF#32)
              (wb.set w.toNat vo)) ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) csz ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) wt ⋆ rest))))) m' →
      J () m') :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var l, ()) } fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
         fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)), Arg.var p.fst, ()) } fun p =>
       Expr.load i32 (Arg.var p.fst) fun ld =>
       Expr.let_
         { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
           args := (Arg.var ld, Arg.imm 0xFFFFFFFF#32, ()) } fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var l, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)), Arg.var p.fst, ()) }
            fun p =>
          Expr.store (Arg.var (t := i32) w) (Arg.var p.fst) (Expr.jump J ()))
         (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var l, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)), Arg.var p.fst, ()) }
            fun p =>
          Expr.load i32 (Arg.var p.fst) fun ld =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.shl i32,
              args := (Arg.var ld, Arg.imm 1, ()) } fun p =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) }
            fun p =>
          Expr.store (Arg.var (t := i32) w) (Arg.var p.fst) (Expr.jump J ()))) m := by
  have htl_get : wt[l.toNat]'(by omega) = wt[l.toNat]?.getD 0xFFFFFFFF#32 := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hpwl_len : pwl.length = 4 * E.maxCl := by
    rw [hpwl_eq]; simp [kittenInterleave_length hwn_eq, hwn_mc]; omega
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i pwh pwh_h _ hm1
        have htl_eq : wt[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
          rw [← htl_get]; assumption
        have hpwl_nil :
            pwl = kittenInterleave (wn.set w.toNat 0xFFFFFFFF#32) (wb.set w.toNat vo) := by
          rw [hpwl_eq]
          exact k1_wc_step0_wl_nil hwn_eq hwn_mc hw hmc
        simp only [htl_eq, ↓reduceIte, ← pwh_h, ← hpwl_nil]
        exact hm1
    · ftactic =>
        have htl_ne : wt[l.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
          rw [← htl_get]; assumption
        have htl_b := htl_bd.resolve_left htl_ne
        have htl_lt : (wt[l.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl := htl_b.1
        have htl_shl : ((wt[l.toNat]'(by omega)) <<< 1).toNat < 4 * E.maxCl := by
          rw [htl_get]; have := (k1_wc_step0_shl htl_lt hmc).1; omega
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i pwl2 pwl2_h _ hm1
            have hne_w : w.toNat ≠ (wt[l.toNat]?.getD 0xFFFFFFFF#32).toNat :=
              fun h => htl_b.2 (BitVec.eq_of_toNat_eq h.symm)
            have hpwl_ev : pwl2 = kittenInterleave
                ((wn.set (wt[l.toNat]?.getD 0xFFFFFFFF#32).toNat w).set w.toNat 0xFFFFFFFF#32)
                (wb.set w.toNat vo) := by
              rw [pwl2_h, hpwl_eq, htl_get]
              exact k1_wc_step0_wl_even_odd hwn_eq hwn_mc hw hmc htl_ne htl_lt hne_w
            simp only [htl_ne, ↓reduceIte, ← hpwl_ev]
            exact hm1

set_option framecalc.foldPk false in
/-- FrameCalc `Func.wp` proof for `kitten_watch_clause`. -/
public theorem kitten_watch_clause_wp (Γ : Env) :
    ∀ args m Q X, kittenWatchClauseSpec args m Q X →
      Func.wp Γ kitten_watch_clause_body args m Q X := by
  rintro ⟨kPtr, cid, l0, l1, ⟨⟩⟩ m Q X
    ⟨E, ks, R, hE, hsh, hmv, hmc, hcid, hl0, hl1, htl0, htl1, hm, hQ⟩
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h21 : (kittenHdrWords ks)[84 / 4]'(by omega) = E.mv32 := by rw [← hmv]; rfl
  have h23 : (kittenHdrWords ks)[92 / 4]'(by omega) = E.mc32 := by rw [← hmc]; rfl
  have hwl_eq : ks.wnext.length = ks.wblit.length := hsh.wnext_len.trans hsh.wblit_len.symm
  have hwl_len : (kittenInterleave ks.wnext ks.wblit).length = 4 * E.maxCl := by
    rw [kittenInterleave_length hwl_eq, hsh.wnext_len]; omega
  have hw0 := k1_bv32_cid_w0 hcid hmc_b.2
  have hw1 := k1_bv32_cid_w1 hcid hmc_b.2
  have hw0p := k1_wc_w0_shl1 hcid hmc_b.2
  have hw1p := k1_wc_w1_shl1 hcid hmc_b.2
  have hcsz_len := hsh.clSz_len
  have hwh_len := hsh.whead_len
  have hwt_len := hsh.wtail_len
  have hptr_wh := k1_ptr_whead kPtr hE
  have hptr_wl := k1_ptr_wlink_step kPtr hE
  have hptr_csz := k1_wc_ptr_clsz hE kPtr
  have hptr_wt := k1_wc_ptr_wtail hE kPtr
  let bf : BitVec 32 :=
    if ((ks.clSz[cid.toNat]?.getD 0#32) &&& 0x3FFF#32) = 2#32 then 0x80000000#32 else 0#32
  let w0 : BitVec 32 := cid <<< 1
  let w1 : BitVec 32 := w0 ||| 1#32
  let ks1 := kittenWatchStep0 ks w0 l0 (l1 ||| bf)
  have hbf_eq : (if ((ks.clSz[cid.toNat]?.getD 0#32) &&& 0x3FFF#32).toNat = 2 then 0x80000000#32
      else 0#32) = bf := by
    dsimp only [bf]
    by_cases h1 : ((ks.clSz[cid.toNat]?.getD 0#32) &&& 0x3FFF#32).toNat = 2
    · have h2 : (ks.clSz[cid.toNat]?.getD 0#32) &&& 0x3FFF#32 = 2#32 :=
        BitVec.eq_of_toNat_eq (by simpa using h1)
      simp [h2]
    · have h2 : (ks.clSz[cid.toNat]?.getD 0#32) &&& 0x3FFF#32 ≠ 2#32 := fun h =>
        h1 (by rw [h]; rfl)
      simp [h2]; simpa [BitVec.toNat_and] using h1
  let ks2 := kittenWatchStep ks cid l0 l1
  have hks2_def : ks2 = kittenWatchStep ks cid l0 l1 := rfl
  clear_value ks2
  have hstep_eq : ks2 = kittenWatchStep0 ks1 w1 l1 (l0 ||| bf) := by
    rw [hks2_def]; dsimp only [kittenWatchStep, kittenClauseSize, ks1]; rw [hbf_eq]
  have hsh1 : ks1.ShapesOk E :=
    { hsh with
      whead_len := by dsimp only [ks1, kittenWatchStep0]; split <;> simp [hsh.whead_len]
      wnext_len := by dsimp only [ks1, kittenWatchStep0]; split <;> simp [hsh.wnext_len]
      wblit_len := by simp [ks1, kittenWatchStep0, hsh.wblit_len]
      wtail_len := by simp [ks1, kittenWatchStep0, hsh.wtail_len] }
  have hwl_eq1 : ks1.wnext.length = ks1.wblit.length := hsh1.wnext_len.trans hsh1.wblit_len.symm
  have hwl_len1 : (kittenInterleave ks1.wnext ks1.wblit).length = 4 * E.maxCl := by
    rw [kittenInterleave_length hwl_eq1, hsh1.wnext_len]; omega
  have hks1_def : ks1 = kittenWatchStep0 ks w0 l0 (l1 ||| bf) := rfl
  clear_value ks1
  unfold Func.wp kitten_watch_clause_body
  rw [kittenMem_eq_watch, sep_assoc] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [h21, h23, hptr_wh, hptr_wl, hptr_csz]
      refine k1_wp_val_group (bf, ()) ?_ ?_
      · intro J
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [k1_ptr_wtail_step kPtr hE]
            refine wp_join0 (fun m1 =>
              (array (t := i32) kPtr (kittenHdrWords ks) ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks1.whead ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                    (kittenInterleave ks1.wnext ks1.wblit) ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
                        (kittenWatchRest E kPtr ks ⋆ R)))))) m1) ?_ ?_
            · intro _J1 m1 hm1
              rw [Blocks.get_here]
              have htl1_bd : ks1.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
                  ((ks1.wtail[l1.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
                    ks1.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 ≠ w1) := by
                rw [hks1_def]; dsimp only [kittenWatchStep0]
                by_cases hl01 : l0.toNat = l1.toNat
                · rw [← hl01, List.getElem?_set_self (by rw [hsh.wtail_len]; exact hl0),
                    Option.getD_some]
                  right
                  refine ⟨hw0.2, ?_⟩
                  exact k1_wc_w0_ne_w1 cid (Nat.lt_of_lt_of_le hcid hmc_b.2)
                · rw [List.getElem?_set_ne hl01]; exact htl1
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i pwt0 pwt0_h _ _ _ pwl0 pwl0_h _ _ _ pwl1 pwl1_h _ hm1'
                  have hpwt0_eq : pwt0 = ks1.wtail := by rw [pwt0_h, hks1_def]; rfl
                  rw [hpwt0_eq] at hm1'
                  refine wp_join0 (fun m2 =>
                    (array (t := i32) kPtr (kittenHdrWords ks) ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks2.whead ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                          (kittenInterleave ks2.wnext ks2.wblit) ⋆
                          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks1.wtail ⋆
                              (kittenWatchRest E kPtr ks ⋆ R)))))) m2) ?_ ?_
                  · intro _J2 m2 hm2
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i _ pwt pwt_h _ hm3
                        have hwt_eq : pwt = ks2.wtail := by
                          rw [pwt_h, hstep_eq]; rfl
                        have hhdr_eq : kittenHdrWords ks2 = kittenHdrWords ks := by
                          rw [hks2_def]; rfl
                        have hcsz_eq : ks2.clSz = ks.clSz := by rw [hks2_def]; rfl
                        have hrest_eq : kittenWatchRest E kPtr ks2 =
                            kittenWatchRest E kPtr ks := by
                          rw [hks2_def]; rfl
                        simp only [kittenMem_eq_watch, sep_assoc, ← hks2_def, hhdr_eq, ← hwt_eq,
                          hcsz_eq, hrest_eq]
                        exact hm3
                  · intro _J2 hJ2
                    refine k1_wc_tail_wp hmc_b.2 hl1 hwl_eq1 hw1.2 hsh1.whead_len hsh1.wtail_len
                      htl1_bd hsh1.wnext_len (by rw [pwl1_h, pwl0_h]) _J2 hm1' ?_
                    intro m2 hm2
                    have hw2 : ks2.whead =
                        (if ks1.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
                        then ks1.whead.set l1.toNat (cid <<< 1 ||| 1#32) else ks1.whead) := by
                      rw [hstep_eq]; rfl
                    have hn2 : ks2.wnext =
                        ((if ks1.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
                        then ks1.wnext
                        else ks1.wnext.set (ks1.wtail[l1.toNat]?.getD 0xFFFFFFFF#32).toNat
                          (cid <<< 1 ||| 1#32)).set (cid <<< 1 ||| 1#32).toNat 0xFFFFFFFF#32) := by
                      rw [hstep_eq]; rfl
                    have hb2 :
                        ks2.wblit = ks1.wblit.set (cid <<< 1 ||| 1#32).toNat (l0 ||| bf) := by
                      rw [hstep_eq]; rfl
                    rw [← hw2, ← hn2, ← hb2] at hm2
                    exact hJ2 m2 hm2
            · intro _J1 hJ1
              rename_i pwl0 pwl0_h _ _ _ pwl1 pwl1_h _ hm1
              refine k1_wc_tail_wp hmc_b.2 hl0 hwl_eq hw0.2 hsh.whead_len hsh.wtail_len
                htl0 hsh.wnext_len (by rw [pwl1_h, pwl0_h]) _J1 hm1 ?_
              intro m1 hm1'
              have hw1' : ks1.whead = (if ks.wtail[l0.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
                  then ks.whead.set l0.toNat (cid <<< 1) else ks.whead) := by rw [hks1_def]; rfl
              have hn1' : ks1.wnext = ((if ks.wtail[l0.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
                  then ks.wnext else ks.wnext.set (ks.wtail[l0.toNat]?.getD 0xFFFFFFFF#32).toNat
                    (cid <<< 1)).set (cid <<< 1).toNat 0xFFFFFFFF#32) := by rw [hks1_def]; rfl
              have hb1' : ks1.wblit = ks.wblit.set (cid <<< 1).toNat (l1 ||| bf) := by
                rw [hks1_def]; rfl
              rw [← hw1', ← hn1', ← hb1'] at hm1'
              exact hJ1 m1 hm1'
      · intro J hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hsz2 : ((ks.clSz[cid.toNat]?.getD 0#32) &&& 0x3FFF#32) = 2#32 := by
                rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; assumption
              have hbf : (2147483648 : BitVec 32) = bf := by
                dsimp only [bf]; simp only [hsz2, ↓reduceIte]; rfl
              rw [hbf]; exact hJ
          · ftactic =>
              have hsz2 : ((ks.clSz[cid.toNat]?.getD 0#32) &&& 0x3FFF#32) ≠ 2#32 := by
                rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; assumption
              have hbf : (0 : BitVec 32) = bf := by
                dsimp only [bf]; simp only [eq_false hsz2, ↓reduceIte]; rfl
              rw [hbf]; exact hJ

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
