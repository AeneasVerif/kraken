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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kitten_flip_literal` (`Proofs.Kitten.kitten_flip_literal`)

Proves `Func.wp Γ kitten_flip_literal_body` against `kittenFlipLiteralSpec` under
`framecalc.check true` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T LeanQbe.T.FC.Ext FC.HeadCore
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

private theorem k1f_wp_load_i32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 32)} {i : Nat} {a : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Val i32 → Expr Val Cont rs}
    (haddr : a.val = base + BitVec.ofNat 64 (4 * i)) (hi : i < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k xs[i]) m) :
    wp Γ Q X (Expr.load i32 a k) m :=
  ⟨xs[i], haddr ▸ loadVal_array (t := i32) (by decide) hi hm, hk⟩

private theorem k1f_wp_load_i8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 8)} {i : Nat} {a : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Val i8 → Expr Val Cont rs}
    (haddr : a.val = base + BitVec.ofNat 64 (1 * i)) (hi : i < xs.length)
    (hm : (array (t := i8) base xs ⋆ R) m) (hk : wp Γ Q X (k xs[i]) m) :
    wp Γ Q X (Expr.load i8 a k) m :=
  ⟨xs[i], haddr ▸ loadVal_array (t := i8) (by decide) hi hm, hk⟩

private theorem k1f_addr_i32 (base : BitVec 64) (idx : BitVec 32) :
    base + BitVec.setWidth 64 idx * 4#64 = base + BitVec.ofNat 64 (4 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have := idx.isLt; simp [BitVec.toNat_mul, BitVec.toNat_setWidth]; omega

private theorem k1f_addr_i8 (base : BitVec 64) (idx : BitVec 32) :
    base + BitVec.setWidth 64 idx = base + BitVec.ofNat 64 (1 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have := idx.isLt; simp [BitVec.toNat_setWidth]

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
  c0_hstraight; c0_hstep_np
  · c0_hstraight
    refine k1f_wp_load_i8 (k1f_addr_i8 _ bv) hbv_lt hm ?_
    c0_hstraight; c0_hstep_np
    · c0_hstraight; exact hskip
    · c0_hstraight; exact hnext
  · c0_hstraight; exact hnext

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
  c0_hstraight
  refine k1f_wp_load_i8 (k1f_addr_i8 _ lit) hlit_mv2 hm ?_
  c0_hstraight; c0_hstep_np
  · have hc2 : BitVec.setWidth 32 (ks.vals[lit.toNat]'hlit_mv2) = BitVec.ofNat 32 2 := by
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
    c0_hstraight
    exact hJlit _ m ⟨rfl, hn_lt, hv1,
      by simpa only [show (lit ^^^ 1 : BitVec 32) = lit ^^^ 1#32 from rfl, hdiv] using hlvl_nz0⟩
  · have hc2 : BitVec.setWidth 32 (ks.vals[lit.toNat]'hlit_mv2) ≠ BitVec.ofNat 32 2 := by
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
    c0_hstraight
    exact hJlit lit m ⟨rfl, hlit_2nv, hv1, hlvl_nz0⟩

private theorem k1fMaxvSub_eq : True := trivial
private c0_subexpr_slice! k1fMaxvSub from kitten_flip_literal_body at []
  cut [cont at [to_jnz, jnzF, to_load 1, loadSkip 1, letSkip 5]]

private theorem k1fGuardsSub_eq : True := trivial
private c0_subexpr_slice! k1fGuardsSub from kitten_flip_literal_body at
  [to_jnz, jnzF, to_load 1, loadSkip 1, letSkip 5]
  cut [cont at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0]]

private theorem k1fPtrsSub_eq : True := trivial
private c0_subexpr_slice! k1fPtrsSub from kitten_flip_literal_body at
  [to_jnz, jnzF, to_load 1, loadSkip 1, letSkip 5,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0]
  cut [cont at [to_group]]

private theorem k1fLoopSub_eq : True := trivial
private c0_subexpr! k1fLoopSub from kitten_flip_literal_body at
  [to_jnz, jnzF, to_load 1, loadSkip 1, letSkip 5,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_group]

set_option maxRecDepth 8192 in
private theorem k1f_body_eq (hp : Val i64) (lit : Val i32) :
    kitten_flip_literal_body Val Cont (hp, lit, ()) =
      k1fMaxvSub hp (fun kPtr =>
        k1fGuardsSub lit kPtr (fun mv mc pVals lit1 =>
          k1fPtrsSub kPtr mv mc lit1 (fun pWHead pWLink pClOff pClSz pWTail pArena wh0 =>
            k1fLoopSub kPtr pVals lit1 pWHead pWLink pClOff pClSz pWTail pArena wh0))) := rfl

private theorem k1f_maxv_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {h : FullHdr} {hp : BitVec 64} {R0 : Mem 64 → Prop} {m : Mem 64}
    {cont : Val i64 → Expr Val Cont [.bool]}
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat)
    (hscr_lt : h.scratch_cap.toNat < dimacsBound)
    (hm : (Eq (h.At hp) ⋆ R0) m)
    (hCont : (kittenLayoutOfCap h.scratch_cap.toNat).Valid →
      wp Γ Q X (cont ((kittenLayoutOfCap h.scratch_cap.toNat).kPtr h.scratch_buf)) m) :
    wp Γ Q X (k1fMaxvSub hp cont) m := by
  have hL : (kittenLayoutOfCap h.scratch_cap.toNat).Valid :=
    kittenLayoutOfCap_valid hscr_ge hscr_lt
  have hmv_eq : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 =
      (kittenLayoutOfCap h.scratch_cap.toNat).mv32 := by
    have := kittenLayout_mv32_toNat hL; have := (kittenMaxVars_bounds hscr_ge).2.1
    have : (kittenLayoutOfCap h.scratch_cap.toNat).maxV = kittenMaxVars h.scratch_cap.toNat := rfl
    grind
  unfold k1fMaxvSub
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hMaxV
      dsimp only [kittenMaxVarsSpec]
      c0_hstraight; c0_hstep_np
      · exfalso
        have hmv0 : BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)) =
            0#32 := by assumption
        rw [hmv_eq] at hmv0
        have := kittenLayout_mv32_toNat hL; have := hL.1; grind
      · sym =>
          fsteps_nogrp
          ftactic =>
            rw [hmv_eq, k1_flip_kPtr_eq_c0 _ hL h.scratch_buf]
            exact hCont hL

private theorem k1f_guards_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ks : KittenState}
    {lit : BitVec 32} {Rfr : Mem 64 → Prop} {m : Mem 64}
    {cont : Val i32 → Val i32 → Val i64 → Val i32 → Expr Val Cont [.bool]}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv_ks : ks.max_v = E.mv32)
    (hlit_2nv : lit.toNat < 2 * ks.nv.toNat)
    (hmF0 : K1FlipMem E kPtr ks Rfr m)
    (hret_f : K1FlipMem E kPtr ks Rfr m → Q (false, ()) m)
    (hCont : ∀ (lit1 : BitVec 32),
      lit1.toNat < 2 * ks.nv.toNat →
      ks.vals[lit1.toNat]? = some 1#8 →
      ks.lvlArr[(lit1 >>> (1 : Nat)).toNat]?.getD 0#32 ≠ 0#32 →
      wp Γ Q X (cont E.mv32 E.mc32 (kPtr + BitVec.ofNat 64 (4 * E.oVals)) lit1) m) :
    wp Γ Q X (k1fGuardsSub lit kPtr cont) m := by
  have hsh := kittenInv_shapes_at hE hinv hmv_ks
  have hcl := kittenInv_clauses_at hE hinv hmv_ks
  have hnv := hcl.nv_le
  have hmc_ks : ks.max_cl = E.mc32 := hcl.max_cl_eq
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h21 : (kittenHdrWords ks)[21]'(by rw [hkh]; decide) = E.mv32 := hmv_ks
  have h23 : (kittenHdrWords ks)[23]'(by rw [hkh]; decide) = E.mc32 := hmc_ks
  have hlit_mv2 : lit.toNat < ks.vals.length := by rw [hsh.vals_len]; omega
  have hlit_v : (lit >>> (1 : BitVec 32)).toNat < ks.lvlArr.length := by
    rw [hsh.lvlArr_len]
    change (lit >>> (1 : Nat)).toNat < E.effV
    have := (k1_bv32_div2_lt hlit_2nv).1; omega
  unfold k1fGuardsSub
  dsimp only [K1FlipMem] at hmF0
  c0_hstraight; refine k1f_wp_load_i32 (i := 21) rfl (by rw [hkh]; decide) hmF0 ?_
  c0_hstraight; refine k1f_wp_load_i32 (i := 23) rfl (by rw [hkh]; decide) hmF0 ?_
  c0_hstraight; refine k1f_wp_load_i32 (i := 18) rfl (by rw [hkh]; decide) hmF0 ?_
  c0_hstraight; c0_hstep_np
  · c0_hstraight; exact hret_f hmF0
  · c0_hstraight; refine k1f_wp_load_i32 (i := 0) rfl (by rw [hkh]; decide) hmF0 ?_
    c0_hstraight; c0_hstep_np
    · c0_hstraight; exact hret_f hmF0
    · rw [h21, h23, k1_ptr_vals kPtr hE]
      have hm_v := sep_cast hmF0 (k1f_pull2 (A0 := array (t := i32) kPtr (kittenHdrWords ks)))
      c0_hstraight
      refine k1f_wp_load_i8 (k1f_addr_i8 _ lit) hlit_mv2 hm_v ?_
      c0_hstraight; c0_hstep_np
      · c0_hstraight; exact hret_f hmF0
      · have hval_ne0 : ks.vals[lit.toNat]? ≠ some 0#8 := fun h0 => by
          have hc0 : BitVec.setWidth 32 (ks.vals[lit.toNat]'hlit_mv2) ≠ BitVec.ofNat 32 0 :=
            by assumption
          rw [List.getElem?_eq_getElem hlit_mv2] at h0
          exact hc0 (by rw [Option.some.inj h0]; decide)
        have hm_l := sep_cast hmF0 (k1f_pull1 (A0 := array (t := i32) kPtr (kittenHdrWords ks)))
        c0_hstraight
        refine k1f_wp_load_i32 (k1f_addr_i32 _ (lit >>> (1 : BitVec 32))) hlit_v hm_l ?_
        c0_hstraight; c0_hstep_np
        · c0_hstraight; exact hret_f hmF0
        · have hlvl_nz0 : ks.lvlArr[(lit >>> (1 : Nat)).toNat]?.getD 0#32 ≠ 0#32 := by
            have hc_l : ks.lvlArr[(lit >>> (1 : BitVec 32)).toNat]'hlit_v ≠ 0#32 := by assumption
            have hlit_v' : (lit >>> (1 : Nat)).toNat < ks.lvlArr.length := hlit_v
            rw [List.getElem?_eq_getElem hlit_v', Option.getD_some]
            exact hc_l
          refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun l => (l, ()))
            (fun l m1 => m1 = m ∧ l.toNat < 2 * ks.nv.toNat ∧
              ks.vals[l.toNat]? = some 1#8 ∧
              ks.lvlArr[(l >>> (1 : Nat)).toNat]?.getD 0#32 ≠ 0#32) ?_ ?_
          · rintro _ lit1 _ ⟨rfl, hlit1_2nv, hval1, hlvl_nz⟩
            rw [Blocks.get_here]; dsimp only
            exact hCont lit1 hlit1_2nv hval1 hlvl_nz
          · intro Jlit hJlit
            exact k1_flip_lit_norm Jlit hsh hinv hnv hlit_2nv hlit_mv2
              hval_ne0 hlvl_nz0 hm_v hJlit

private theorem k1f_ptrs_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState} {lit1 : BitVec 32}
    {Rfr : Mem 64 → Prop} {m : Mem 64}
    {cont : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i32 →
      Expr Val Cont [.bool]}
    (hE : E.Valid) (hsh : ks.ShapesOk E) (hnv : ks.nv.toNat ≤ E.effV)
    (hlit1_2nv : lit1.toNat < 2 * ks.nv.toNat)
    (hmF0 : K1FlipMem E kPtr ks Rfr m)
    (hCont : ∀ (hlit1_wh : lit1.toNat < ks.whead.length),
      wp Γ Q X (cont
        (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
        (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
        (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
        (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
        (kPtr + BitVec.ofNat 64 (4 * E.oArena))
        (ks.whead[lit1.toNat]'hlit1_wh)) m) :
    wp Γ Q X (k1fPtrsSub kPtr E.mv32 E.mc32 lit1 cont) m := by
  have hlit1_wh : lit1.toNat < ks.whead.length := by rw [hsh.whead_len]; omega
  unfold k1fPtrsSub
  dsimp only [K1FlipMem] at hmF0
  have hm_wh := sep_cast hmF0 (k1f_pull3 (A0 := array (t := i32) kPtr (kittenHdrWords ks)))
  c0_hstraight
  rw [k1_ptr_whead kPtr hE, k1_ptr_wlink_step kPtr hE, k1_ptr_cloff_step kPtr hE,
    k1_ptr_clsz_step kPtr hE, k1_ptr_arena_step kPtr hE, k1_ptr_wtail_step kPtr hE]
  refine k1f_wp_load_i32 (k1f_addr_i32 _ lit1) hlit1_wh hm_wh ?_
  exact hCont hlit1_wh

private c0_subexpr_slice! k1fLoopShellSub from k1fLoopSub at []
  cut [kBrk at [body 0, letSkip 3],
       kTail at [entry, to_group, body 0, to_jnz, jnzT, to_group, body 0, to_jnz, jnzT],
       kReloc at [entry, to_group, body 0, to_jnz, jnzT, to_group, body 0, to_jnz, jnzF]]

private theorem k1f_loop_shell_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ks : KittenState}
    {lit1 : BitVec 32} {Rfr : Mem 64 → Prop} {m : Mem 64}
    {kBrk : Val .bool → Val i64 → Expr Val Cont [.bool]}
    {kTail : Tup Cont [[i32, i32, i64, i64, .bool]] →
      Val i32 → Val i32 → Val i32 → Val i64 → Val i64 → Expr Val Cont [.bool]}
    {kReloc : Tup Cont [[i32, i32, i64, i64, .bool]] → Tup Cont [[i32, i32, i64, i64]] →
      Val i32 → Val i32 → Val i32 → Val i32 → Val i64 → Val i64 → Expr Val Cont [.bool]}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv_ks : ks.max_v = E.mv32)
    (hlit1_2nv : lit1.toNat < 2 * ks.nv.toNat)
    (hlit1_wh : lit1.toNat < ks.whead.length)
    (hmF0 : K1FlipMem E kPtr ks Rfr m)
    (hBrk : ∀ (ok : Bool) (delta : BitVec 64) (ksB : KittenState) (m' : Mem 64),
      KittenInv E.cap P ksB → ksB.max_v = E.mv32 → ksB.nv = ks.nv →
      kittenTailEq E.cap ks ksB → ksB.nassump = ks.nassump →
      ksB.assump = ks.assump → ksB.vals = ks.vals → ksB.lvlArr = ks.lvlArr →
      ksB.neq = ks.neq → K1FlipMem E kPtr ksB Rfr m' →
      wp Γ Q X (kBrk ok delta) m')
    (hTail : ∀ (B : Cont [i32, i32, i64, i64, .bool]) (w0b prev nxt : BitVec 32)
        (vis1 ticks1 : BitVec 64) (todo' : List Nat) (ksW : KittenState) (m' : Mem 64),
      ksW.ShapesOk E → KittenWChain ksW.wnext nxt todo' →
      K1FlipMem E kPtr ksW Rfr m' →
      (∀ vis' : BitVec 64, B (w0b, prev, vis', ticks1, false, ()) m') →
      wp Γ Q X (kTail (B, ()) w0b prev nxt vis1 ticks1) m')
    (hReloc : ∀ (B : Cont [i32, i32, i64, i64, .bool]) (L1 : Cont [i32, i32, i64, i64])
        (w0b prev : BitVec 32) (vis1 ticks1 : BitVec 64) (done todo' : List Nat)
        (ksW : KittenState) (chW : List (List Nat)) (wsW : Nat → Nat) (m' : Mem 64),
      KittenInv E.cap P ksW → ksW.max_v = E.mv32 → ksW.nv = ks.nv →
      kittenTailEq E.cap ks ksW → ksW.nassump = ks.nassump →
      ksW.assump = ks.assump → ksW.vals = ks.vals → ksW.lvlArr = ks.lvlArr →
      ksW.neq = ks.neq → w0b ≠ 0xFFFFFFFF#32 → w0b.toNat < ksW.wnext.length →
      KittenWChain ksW.wnext (ksW.wnext[w0b.toNat]?.getD 0#32) todo' →
      K1WChainCursor ksW lit1.toNat chW wsW done (w0b.toNat :: todo') prev w0b →
      (w0b.toNat < 2 * ksW.nc.toNat ∧ w0b.toNat < 2 * E.maxCl ∧
        (w0b >>> (1 : Nat)).toNat = w0b.toNat / 2 ∧ wsW w0b.toNat < 2 ∧
        2 ≤ kittenClauseSize ksW (w0b.toNat / 2) ∧
        (ksW.arena[kittenClauseOff ksW (w0b.toNat / 2) + wsW w0b.toNat]?.getD 0#32).toNat =
          lit1.toNat) →
      K1FlipMem E kPtr ksW Rfr m' →
      (∀ (bst : BitVec 32 × BitVec 32 × BitVec 64 × BitVec 64 × Bool × KittenState) (m'' : Mem 64),
        (KittenInv E.cap P bst.2.2.2.2.2 ∧ bst.2.2.2.2.2.nv = ks.nv ∧
          kittenTailEq E.cap ks bst.2.2.2.2.2 ∧ bst.2.2.2.2.2.nassump = ks.nassump ∧
          bst.2.2.2.2.2.assump = ks.assump ∧ bst.2.2.2.2.2.vals = ks.vals ∧
          bst.2.2.2.2.2.lvlArr = ks.lvlArr ∧ bst.2.2.2.2.2.neq = ks.neq ∧
          bst.2.2.2.2.2.max_v = E.mv32 ∧ K1FlipMem E kPtr bst.2.2.2.2.2 Rfr m'') →
        B (bst.2.1, bst.1, bst.2.2.1, bst.2.2.2.1, bst.2.2.2.2.1, ()) m'') →
      (∀ (st' : K1FlipL1St) (m'' : Mem 64), st'.todo.length < (w0b.toNat :: todo').length →
        (K1WChainCursor st'.ks lit1.toNat st'.chains st'.wslot st'.done st'.todo st'.prev st'.w ∧
          KittenInv E.cap P st'.ks ∧ st'.ks.nv = ks.nv ∧ kittenTailEq E.cap ks st'.ks ∧
          st'.ks.nassump = ks.nassump ∧ st'.ks.assump = ks.assump ∧ st'.ks.vals = ks.vals ∧
          st'.ks.lvlArr = ks.lvlArr ∧ st'.ks.neq = ks.neq ∧ st'.ks.max_v = E.mv32 ∧
          K1FlipMem E kPtr st'.ks Rfr m'') →
        L1 (st'.w, st'.prev, st'.visits, st'.ticks, ()) m'') →
      wp Γ Q X (kReloc (B, ()) (L1, ()) w0b prev (w0b <<< (1 : BitVec 32))
        (ksW.wnext[w0b.toNat]?.getD 0#32) vis1 ticks1) m') :
    wp Γ Q X (k1fLoopShellSub
      (kPtr + BitVec.ofNat 64 (4 * E.oVals)) lit1
      (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
      (ks.whead[lit1.toNat]'hlit1_wh) kBrk kTail kReloc) m := by
  have hsh := kittenInv_shapes_at hE hinv hmv_ks
  have hcl := kittenInv_clauses_at hE hinv hmv_ks
  obtain ⟨ch0, ws0, hwc0⟩ := K1WChainCursor.init hE hsh hcl.nv_le hinv.watches hlit1_2nv
  unfold k1fLoopShellSub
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
  · rintro _ ⟨_, _, _, _, ok, ksB⟩ m'
      ⟨hinvB, b_nv, b_tl, b_na, b_as, b_va, b_la, b_nq, b_mv, hmB⟩
    rw [Blocks.get_here]; c0_hstraight
    exact hBrk ok _ ksB m' hinvB b_mv b_nv b_tl b_na b_as b_va b_la b_nq hmB
  · rintro B L1 ⟨prev, w, visits, ticks, done, todo, ksW, chW, wsW⟩
      m' hB ih ⟨hwc, hinvW, w_nv, w_tl, w_na, w_as, w_va, w_la, w_nq, w_mv, hmW⟩
    dsimp only at hwc hinvW w_nv w_tl w_na w_as w_va w_la w_nq w_mv hmW
    rw [Blocks.get_here]
    have hshW := kittenInv_shapes_at hE hinvW w_mv
    have hclW := kittenInv_clauses_at hE hinvW w_mv
    have hncW := hclW.nc_le
    have hlit_ltW : lit1.toNat < 2 * ksW.nv.toNat := w_nv ▸ hlit1_2nv
    c0_hstraight; c0_hstep_np
    · have hw_ne : w ≠ 0xFFFFFFFF#32 := by assumption
      obtain ⟨w0, todo', hw0_len, rfl, rfl, hw0_nc, hw0_mc2, hw_tn, hw_div2, hws_lt, _,
          hsz_ge, har_slot, hbv_nv, _, _, _, htail_wc⟩ :=
        hwc.step_unfold hE hncW hlit_ltW hw_ne
      let w0b := BitVec.ofNat 32 w0
      have hwl_eq : ksW.wnext.length = ksW.wblit.length :=
        hshW.wnext_len.trans hshW.wblit_len.symm
      have _ := kittenSub_maxCl_bounds hE
      have hshl0 : (w0b <<< (1 : BitVec 32)).toNat = 2 * w0 := by
        change (w0b <<< (1 : Nat)).toNat = 2 * w0; grind
      have hshl1 : ((w0b <<< (1 : BitVec 32)) + 1#32).toNat = 2 * w0 + 1 := by
        change ((w0b <<< (1 : Nat)) + 1#32).toNat = 2 * w0 + 1; grind
      have hw_wl_ev : (w0b <<< (1 : BitVec 32)).toNat <
          (kittenInterleave ksW.wnext ksW.wblit).length := by
        rw [kittenInterleave_length hwl_eq, hshl0]; omega
      have hw_wl_od : ((w0b <<< (1 : BitVec 32)) + 1#32).toNat <
          (kittenInterleave ksW.wnext ksW.wblit).length := by
        rw [kittenInterleave_length hwl_eq, hshl1]; omega
      have hw0_wb : w0 < ksW.wblit.length := hwl_eq ▸ hw0_len
      have hnxt_eq : (kittenInterleave ksW.wnext ksW.wblit)[
          (w0b <<< (1 : BitVec 32)).toNat]'hw_wl_ev = ksW.wnext[w0]?.getD 0#32 := by
        simp only [hshl0, kittenInterleave_getElem_even hwl_eq hw0_len,
          List.getElem?_eq_getElem hw0_len, Option.getD_some]
      have hwb_eq : (kittenInterleave ksW.wnext ksW.wblit)[
          ((w0b <<< (1 : BitVec 32)) + 1#32).toNat]'hw_wl_od = ksW.wblit[w0]?.getD 0#32 := by
        simp only [hshl1, kittenInterleave_getElem_odd hwl_eq hw0_len,
          List.getElem?_eq_getElem hw0_wb, Option.getD_some]
      have _ := kittenSub_effV_bounds hE; have _ := hclW.nv_le
      have hbv_lt : ((ksW.wblit[w0]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat < ksW.vals.length := by
        rw [hshW.vals_len]; omega
      have hmW_wl := hmW; dsimp only [K1FlipMem] at hmW_wl; rw [k1f_pull4] at hmW_wl
      c0_hstraight
      refine k1f_wp_load_i32 (k1f_addr_i32 _ (w0b <<< (1 : BitVec 32))) hw_wl_ev hmW_wl ?_
      c0_hstraight
      refine k1f_wp_load_i32 (k1f_addr_i32 _ ((w0b <<< (1 : BitVec 32)) + 1#32)) hw_wl_od hmW_wl ?_
      clear hmW_wl
      c0_hstraight
      rw [hnxt_eq, hwb_eq]
      refine wp_join0 (fun m2 => m2 = m') ?_ ?_
      · intro _ m2 hm2
        rw [hm2, Blocks.get_here]
        c0_hstraight; c0_hstep_np
        · exact hTail B w0b prev (ksW.wnext[w0]?.getD 0#32) (visits + 1#64) (ticks + 1#64)
            todo' ksW m' hshW htail_wc hmW fun vis' =>
            hB (prev, w0b, vis', ticks + 1#64, false, ksW) m'
              ⟨hinvW, w_nv, w_tl, w_na, w_as, w_va, w_la, w_nq, w_mv, hmW⟩
        · have hwc_u : w0b.toNat < 2 * ksW.nc.toNat ∧ w0b.toNat < 2 * E.maxCl ∧
              (w0b >>> (1 : Nat)).toNat = w0b.toNat / 2 ∧ wsW w0b.toNat < 2 ∧
              2 ≤ kittenClauseSize ksW (w0b.toNat / 2) ∧
              (ksW.arena[kittenClauseOff ksW (w0b.toNat / 2) + wsW w0b.toNat]?.getD 0#32).toNat =
                lit1.toNat :=
            ⟨hw_tn ▸ hw0_nc, hw_tn ▸ hw0_mc2, by rw [hw_tn]; exact hw_div2,
              by rw [hw_tn]; exact hws_lt, by rw [hw_tn]; exact hsz_ge,
              by rw [hw_tn]; exact har_slot⟩
          have hw_len' : w0b.toNat < ksW.wnext.length := by rw [hw_tn]; exact hw0_len
          have hwc' : K1WChainCursor ksW lit1.toNat chW wsW done (w0b.toNat :: todo') prev w0b := by
            rw [hw_tn]; exact hwc
          have htail_wc' : KittenWChain ksW.wnext (ksW.wnext[w0b.toNat]?.getD 0#32) todo' := by
            rwa [hw_tn]
          rw [show ksW.wnext[w0]?.getD 0#32 = ksW.wnext[w0b.toNat]?.getD 0#32 from by rw [hw_tn]]
          exact hReloc B L1 w0b prev (visits + 1#64) (ticks + 1#64) done todo' ksW chW wsW m'
            hinvW w_mv w_nv w_tl w_na w_as w_va w_la w_nq hw_ne hw_len' htail_wc' hwc' hwc_u hmW hB
            (fun st' m'' hlt => ih st' m'' (by dsimp only; rw [hw_tn] at hlt; exact hlt))
      · intro Js2 hJs2
        have hmW_v := hmW; dsimp only [K1FlipMem] at hmW_v; rw [k1f_pull2] at hmW_v
        exact k1_flip_bv_skip L1 Js2 hbv_lt hmW_v
          (ih ⟨w0b, ksW.wnext[w0]?.getD 0#32, visits + 1#64, ticks, done ++ [w0], todo',
            ksW, chW, wsW⟩ m' (Nat.lt_succ_self _)
            ⟨k1WatchSkip_cursor hE hshW hwc hw0_len, hinvW, w_nv, w_tl, w_na, w_as, w_va,
              w_la, w_nq, w_mv, hmW⟩)
          (hJs2 m' rfl)
    · c0_hstraight
      exact hB (prev, w, visits, ticks, true, ksW) m'
        ⟨hinvW, w_nv, w_tl, w_na, w_as, w_va, w_la, w_nq, w_mv, hmW⟩
  · intro _ L1 _ hL1
    have hwh0 : ks.whead[lit1.toNat]?.getD 0#32 = ks.whead[lit1.toNat]'hlit1_wh := by
      rw [List.getElem?_eq_getElem hlit1_wh, Option.getD_some]
    rw [← hwh0]
    exact wp_jump_state (proj := fun st : K1FlipL1St =>
        (st.w, st.prev, st.visits, st.ticks, ()))
      ⟨0xFFFFFFFF#32, ks.whead[lit1.toNat]?.getD 0#32, 0#64, 1#64,
        [], ch0[lit1.toNat]?.getD [], ks, ch0, ws0⟩ rfl
      (hL1 _ m ⟨hwc0, hinv, rfl, kittenTailEq_refl E.cap ks, rfl, rfl,
        rfl, rfl, rfl, hmv_ks, hmF0⟩)

private theorem k1f_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ks : KittenState}
    {lit1 : BitVec 32} {Rfr : Mem 64 → Prop} {m : Mem 64}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv_ks : ks.max_v = E.mv32)
    (hlit1_2nv : lit1.toNat < 2 * ks.nv.toNat)
    (hlit1_wh : lit1.toNat < ks.whead.length)
    (hval1 : ks.vals[lit1.toNat]? = some 1#8)
    (hlvl_nz : ks.lvlArr[(lit1 >>> (1 : Nat)).toNat]?.getD 0#32 ≠ 0#32)
    (hmF0 : K1FlipMem E kPtr ks Rfr m)
    (hfinish : ∀ (ok : Bool) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → ks'.nv = ks.nv →
      kittenTailEq E.cap ks ks' → ks'.nassump = ks.nassump →
      ks'.assump = ks.assump → ks'.neq = ks.neq →
      K1FlipMem E kPtr ks' Rfr m' → Q (ok, ()) m') :
    wp Γ Q X (k1fLoopSub kPtr
      (kPtr + BitVec.ofNat 64 (4 * E.oVals)) lit1
      (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
      (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
      (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
      (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
      (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
      (kPtr + BitVec.ofNat 64 (4 * E.oArena))
      (ks.whead[lit1.toNat]'hlit1_wh)) m := by
  rw [k1fLoopShellSub_eq]
  refine k1f_loop_shell_wp hE hinv hmv_ks hlit1_2nv hlit1_wh hmF0 ?_ ?_ ?_
  · intro ok delta ksB m' hinvB b_mv b_nv b_tl b_na b_as b_va b_la b_nq hmB
    exact k1_flip_break hAddTicks hE hinvB b_mv b_nv b_tl b_na b_as b_nq hlit1_2nv
      (b_va.symm ▸ hval1) (b_la.symm ▸ hlvl_nz) hmB hfinish
  · intro B _ _ nxt _ _ todo' ksW m' hshW htail_wc hmW hBk
    exact k1_flip_tail_walk B hE hshW htail_wc hmW hBk
  · intro B L1 w0b prev _ _ done todo' ksW chW wsW m' hinvW w_mv w_nv w_tl w_na w_as w_va w_la
      w_nq hw_ne hw_len' htail_wc' hwc' hwc_u hmW hB ih'
    have hlit_ltW : lit1.toNat < 2 * ksW.nv.toNat := w_nv ▸ hlit1_2nv
    exact k1_flip_reloc (w := w0b) L1 B hE hinvW w_mv w_nv w_tl w_na w_as w_va w_la w_nq
      hlit_ltW hw_ne hw_len' rfl htail_wc' hwc' hwc_u hmW hB ih'

/-- FrameCalc `Func.wp` proof for `kitten_flip_literal` against `kittenFlipLiteralFullSpec`. -/
public theorem kitten_flip_literal_full_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec) :
    ∀ args m Q X, kittenFlipLiteralFullSpec args m Q X →
      Func.wp Γ kitten_flip_literal_body args m Q X := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨P, h, scr, R, ⟨hscr_ge, hscr_lt, hscr_len, hinv, hlit_lt⟩, hm, hQ⟩
  rw [Func.wp, k1f_body_eq]
  refine k1f_maxv_wp hMaxV hscr_ge hscr_lt (by simpa only [sep_assoc] using hm) fun hL => ?_
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks := kittenStateOfScratch L scr
  let E := kittenSubOf L ks.max_v.toNat
  have hL' : L.Valid := hL
  have hE : E.Valid := kittenSubOf_valid hL' ks.max_v.toNat
  have hmv_ks : ks.max_v = E.mv32 := hinv.clauses.max_v_eq
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hscr_ge
  have hscr_len' : scr.length = L.scrLen := hscr_len.trans hL_scr.symm
  let kPtr := L.kPtr h.scratch_buf
  let Rfr := array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R)
  have hmF0 : K1FlipMem E kPtr ks Rfr m := by
    have h_scr : array (t := i32) h.scratch_buf scr =
        (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ kittenMem E kPtr ks) :=
      array_scratch_eq_kitten hL' hscr_len'
    rw [h_scr] at hm
    rw [k1_flip_post_sep_in (Eq (h.At hp))
      (array (t := i32) h.scratch_buf (scr.take L.k6Base)) (kittenMem E kPtr ks) R] at hm
    exact Eq.mp (congrFun (kittenMem_eq_flip_fr E kPtr ks Rfr) m) hm
  clear hm
  have hinvE : KittenInv E.cap P ks := by
    rw [kittenSubOf_cap L ks.max_v.toNat]; exact hinv
  have hfinE : ∀ (ok : Bool) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → ks'.nv = ks.nv →
      kittenTailEq E.cap ks ks' → ks'.nassump = ks.nassump →
      ks'.assump = ks.assump → ks'.neq = ks.neq →
      K1FlipMem E kPtr ks' Rfr m' → Q (ok, ()) m' :=
    fun ok ks' m' hi' => k1_flip_post hscr_ge hscr_lt hscr_len hQ ok ks' m'
      (by rw [kittenSubOf_cap L ks.max_v.toNat] at hi'; exact hi')
  have hret_f : K1FlipMem E kPtr ks Rfr m → Q (false, ()) m :=
    hfinE false ks m hinvE hmv_ks rfl (kittenTailEq_refl E.cap ks) rfl rfl rfl
  refine k1f_guards_wp hE hinvE hmv_ks hlit_lt hmF0 hret_f
    fun lit1 hlit1_2nv hval1 hlvl_nz => ?_
  refine k1f_ptrs_wp hE hinv.shapes hinv.clauses.nv_le hlit1_2nv hmF0 fun hlit1_wh => ?_
  exact k1f_loop_wp hAddTicks hE hinvE hmv_ks hlit1_2nv hlit1_wh hval1 hlvl_nz hmF0 hfinE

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
