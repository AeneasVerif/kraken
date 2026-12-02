/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_large_on_the_fly_strengthen
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.OtfsLargeHelpers
public import LeanQbe.T.Examples.Kissat.Src.Deduce
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
/-!
# FrameCalc WP Proof of `kissat_large_on_the_fly_strengthen`
(`Proofs.Deduce.kissat_large_on_the_fly_strengthen`)
Small-footprint `6`-array WP proof of `kissat_large_on_the_fly_strengthen_body` against
`Spec.Deduce.largeOtfsSpec`.
-/
set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce
open Std.Sat LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce LeanQbe.T.Examples.Kissat.Src.Deduce
local macro "fs" ppSpace "{" t:tacticSeq "}" : tactic =>
  `(tactic| sym => (fsteps_nogrp; ftactic => $t))
local macro "fsa" ppSpace "{" t:tacticSeq "}" : tactic =>
  `(tactic| sym => (fsteps_nogrp; all_goals ftactic =>
    (first | (exfalso; first | omega | (simp_all; done)) | ($t))))
/-! ## 1. Framing Helper -/
private theorem otfs_arrSet_lift {h1 h2 : FullHdr} {hp : BitVec 64} {vs1 vs2 : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {sub : List ArrayFieldTag}
    (hsub : sub ⊆ otfsLargeArrs) (hnd : sub.Nodup) (hcfg : h1.CfgEq h2)
    (hagree : ∀ a ∈ otfsLargeArrs, a ∉ sub → vs2.get a = vs1.get a)
    (hm : (Eq (h2.At hp) ⋆ ArrSet h2 sub vs2 ⋆
      ArrSet h1 (otfsLargeArrs.filter (· ∉ sub)) vs1 ⋆ R) m) :
    (Eq (h2.At hp) ⋆ ArrSet h2 otfsLargeArrs vs2 ⋆ R) m := by
  have heq : ArrSet h1 (otfsLargeArrs.filter (· ∉ sub)) vs1 =
      ArrSet h2 (otfsLargeArrs.filter (· ∉ sub)) vs2 := by
    rw [ArrSet.congr_hdr hcfg]
    exact (arrSet_congr_filter (h := h2) (as := sub) (bs := otfsLargeArrs) hagree).symm
  rw [arrSet_carve_sub otfsLargeArrs_nodup hsub hnd, ← heq]; framecalc
private theorem otfs_bv64_add_nat (a b : Nat) (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]
private theorem otfs_zext64_ofNat {w : BitVec 32} {n : Nat} (h : w.toNat = n) :
    w.setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (h ▸ w.isLt) (by decide)), h]
private theorem otfs_lvl_ushr1_get {lv : List (BitVec 32)} {a b : BitVec 32}
    {ha : (a >>> (1 : BitVec 32)).toNat < lv.length} (hab : a = b) :
    (lv[(a >>> (1 : BitVec 32)).toNat]'ha).toNat = (lv[b.toNat / 2]?.getD 0#32).toNat := by
  subst hab; rw [← Option.some_inj]; simp only [otfs_bv32_ushr1_toNat] at ha ⊢
  rw [List.getElem?_eq_getElem ha, Option.getD_some]

/-! ## 2. QBE AST Shorthands & Loop 1 / MaxLvl / WstackEnsure2 WPs -/

private abbrev e32 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (op : OpCode [i32, i32] [i32]) (a b : Arg V i32) (k : V i32 → Expr V L rs) : Expr V L rs :=
  Expr.let_ { sig := [i32, i32], code := op, args := (a, b, ()) } fun p => k p.fst
private abbrev e64 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (op : OpCode [i64, i64] [i64]) (a b : Arg V i64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  Expr.let_ { sig := [i64, i64], code := op, args := (a, b, ()) } fun p => k p.fst
private abbrev eCmp32 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (c : CmpOp)
    (a b : Arg V i32) (k : V .bool → Expr V L rs) : Expr V L rs :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp c i32 Ty.bool rfl, args := (a, b, ()) }
    fun p => k p.fst
private abbrev eCmp64 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (c : CmpOp)
    (a b : Arg V i64) (k : V .bool → Expr V L rs) : Expr V L rs :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp c i64 Ty.bool rfl, args := (a, b, ()) }
    fun p => k p.fst
private abbrev eZext {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (x : Arg V i32)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (x, ()) } fun p => k p.fst
private abbrev eArr4 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (pArr idx64 : V i64)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  e64 (OpCode.mul i64) (Arg.var idx64) (Arg.imm 4) fun p1 =>
  e64 (OpCode.add i64) (Arg.var pArr) (Arg.var p1) k
private abbrev eIdxBase {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (pArr base64 : V i64)
    (idx : V i32) (k : V i64 → Expr V L rs) : Expr V L rs :=
  eZext (Arg.var idx) fun p0 => e64 (OpCode.add i64) (Arg.var base64) (Arg.var p0) fun p1 =>
  eArr4 pArr p1 k
private abbrev eLitArr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (pArr : V i64)
    (lit : V i32) (k : V i64 → Expr V L rs) : Expr V L rs :=
  e32 (OpCode.lshr i32) (Arg.var lit) (Arg.imm 1) fun p0 => eZext (Arg.var p0) fun p1 =>
  eArr4 pArr p1 k
private abbrev eFld {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (hp : V i64)
    (off : BitVec 64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  e64 (OpCode.add i64) (Arg.var hp) (Arg.imm off) fun p => Expr.load i64 (Arg.var p) k
private def otfsLoop1Ast {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (pArena pLevel cr3 : V i64) (old_sz : V i32) (cont : Tup V [i32, i32] → Expr V L rs) :
    Expr V L rs :=
  Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun p_15 => cont p_15) Blocks.nil)
  fun Js => Expr.group (sig := [[i32, i32]]) (fun Js_1 => Blocks.cons (fun p =>
    eCmp32 .ult (Arg.var p.snd.fst) (Arg.var old_sz) fun p_15 => Expr.jnz (Arg.var p_15)
      (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p_16 => e32 (OpCode.add i32)
        (Arg.var p.snd.fst) (Arg.imm 1) fun p_n => Expr.jump Js_1.fst (Arg.var p_16.fst,
        Arg.var p_n, ())) Blocks.nil) fun Js_2 => eIdxBase pArena cr3 p.snd.fst fun p_19 =>
        Expr.load i32 (Arg.var p_19) fun ld_lit => eLitArr pLevel ld_lit fun p_23 =>
        Expr.load i32 (Arg.var p_23) fun ld_lv => eCmp32 .ugt (Arg.var ld_lv) (Arg.imm 0)
        fun p_24 => Expr.jnz (Arg.var p_24) (e32 (OpCode.add i32) (Arg.var p.fst) (Arg.imm 1)
          fun p_25 => eCmp32 .uge (Arg.var p_25) (Arg.imm 3) fun p_26 => Expr.jnz (Arg.var p_26)
            (Expr.jump Js.fst (Arg.var p_25, Arg.var p.snd.fst, ()))
            (Expr.jump Js_2.fst (Arg.var p_25, ()))) (Expr.jump Js_2.fst (Arg.var p.fst, ())))
      (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ()))) Blocks.nil)
  fun Js_1 => Expr.jump Js_1.fst (Arg.imm 1, Arg.imm 2, ())
private theorem otfs_loop1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {cref : BitVec 32} {old_sz : Nat}
    (hok : OtfsLargeOk h vs) (h3o : cref.toNat + 3 + old_sz ≤ h.arena_cap.toNat)
    (h3_old : 3 ≤ old_sz)
    (hlits : ∀ j < old_sz, (vs.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆ R) m)
    (cont : Tup Val [i32, i32] → Expr Val Cont [.bool])
    (hcont : ∀ (nsz i_ext : BitVec 32),
      (3 ≤ nsz.toNat → 3 ≤ 1 + otfsActCnt vs.level vs.arena cref.toNat old_sz) →
      wp Γ Q X (cont (nsz, i_ext, ())) m) :
    wp Γ Q X (otfsLoop1Ast h.arena h.level (cref.setWidth 64 + 3#64)
      (BitVec.ofNat 32 old_sz) cont) m := by
  have hac := hok.arena_cap_lt; have har_len := hok.arena_len_arr; have hlvl_len := hok.level_len
  have hcv_le := hok.cur_vars_le; have hmv := hok.max_vars_lt; unfold dimacsBound at hac hmv
  have hold_32 : (BitVec.ofNat 32 old_sz).toNat = old_sz := bv32_ofNat_toNat (by omega)
  let Inv : Nat → Prop := fun i_nat =>
    2 ≤ i_nat ∧ i_nat ≤ old_sz ∧ 1 + otfsActCnt vs.level vs.arena cref.toNat i_nat < 3
  let proj : Nat → Tup Val [i32, i32] := fun i_nat =>
    (BitVec.ofNat 32 (1 + otfsActCnt vs.level vs.arena cref.toNat i_nat), BitVec.ofNat 32 i_nat, ())
  let Brk : (BitVec 32 × BitVec 32) → Prop := fun p =>
    3 ≤ p.1.toNat → 3 ≤ 1 + otfsActCnt vs.level vs.arena cref.toNat old_sz
  unfold otfsLoop1Ast
  refine wp_while_break_state (fun p => (p.1, p.2, ())) (fun p m' => Brk p ∧ m' = m)
    proj (fun i_nat => old_sz - i_nat) (fun i_nat m' => Inv i_nat ∧ m' = m) ?_ ?_ ?_
  · intro _ bst m' ⟨hbrk, hm'⟩; subst hm'; rw [Blocks.get_here]; fs { exact hcont bst.1 bst.2 hbrk }
  · intro B L i_nat m' hB ihL ⟨⟨hi2, hile, hlt3⟩, hm'⟩; subst hm'
    have hi_32 : (BitVec.ofNat 32 i_nat).toNat = i_nat := bv32_ofNat_toNat (by omega)
    have hi1_32 : BitVec.ofNat 32 i_nat + 1#32 = BitVec.ofNat 32 (i_nat + 1) :=
      otfs_bv32_ofNat_add1 i_nat
    rw [Blocks.get_here]
    by_cases hilt : i_nat < old_sz
    · have hidx_64 := otfs_bv_idx3_64 cref i_nat (by omega) (by omega)
      have har_lt : (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 i_nat).setWidth 64).toNat <
          vs.arena.length := by rw [hidx_64, har_len]; omega
      have hlt_eq : vs.arena[(cref.setWidth 64 + 3#64 +
          (BitVec.ofNat 32 i_nat).setWidth 64).toNat]'har_lt =
          vs.arena[cref.toNat + 3 + i_nat]?.getD 0#32 := by
        rw [getElem_eq_of_idx hidx_64 (hj := (by rw [har_len]; omega : _)),
          List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some]
      have hlvl_lt : (((vs.arena[(cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 i_nat).setWidth
          64).toNat]'har_lt) >>> (1 : BitVec 32)).setWidth 64).toNat < vs.level.length := by
        rw [bv32_setWidth64_toNat, otfs_bv32_ushr1_toNat, hlt_eq, hlvl_len]
        have := hlits i_nat hilt; omega
      have hact_s := otfsActCnt_succ (lvl := vs.level) (arena := vs.arena) (cref := cref.toNat) hi2
      have hi_m : i_nat % 2 ^ 32 = i_nat := Nat.mod_eq_of_lt (by omega)
      have hid : cref.toNat + i_nat % 2 ^ 32 + 3 =
          (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 i_nat).setWidth 64).toNat := by
        rw [hi_m, hidx_64]; omega
      have hidx_e : (vs.arena[cref.toNat + i_nat % 2 ^ 32 + 3]'(by rw [har_len, hi_m]; omega) >>>
          (1 : BitVec 32)).toNat = (((vs.arena[(cref.setWidth 64 + 3#64 +
            (BitVec.ofNat 32 i_nat).setWidth 64).toNat]'har_lt) >>>
            (1 : BitVec 32)).setWidth 64).toNat := by
        rw [bv32_setWidth64_toNat, getElem_eq_of_idx hid (hj := har_lt)]
      have hc_lvl : (vs.level[(vs.arena[cref.toNat + i_nat % 2 ^ 32 + 3]'(by
          rw [har_len, hi_m]; omega) >>> (1 : BitVec 32)).toNat]'(hidx_e ▸ hlvl_lt)).toNat =
          (vs.level[(vs.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
        otfs_lvl_ushr1_get (by rw [getElem_eq_of_idx hid (hj := har_lt), hlt_eq])
      fsa
        { refine wp_join_state1 (fun n : Nat => BitVec.ofNat 32 n) (fun n m2 =>
            n = 1 + otfsActCnt vs.level vs.arena cref.toNat (i_nat + 1) ∧ n < 3 ∧ m2 = m') ?_ ?_
          · intro _ n m2 ⟨hn, hn3, hm2⟩; subst hm2; rw [Blocks.get_here]
            fs { have hstep := ihL (i_nat + 1) m2 (by omega) ⟨⟨by omega, hilt, hn ▸ hn3⟩, rfl⟩
                 simpa only [proj, show (1 : BitVec 32) = 1#32 from rfl, hi1_32, hn] using hstep }
          · intro J2 hJ2
            have hact_bd : 1 + otfsActCnt vs.level vs.arena cref.toNat i_nat < 2 ^ 32 := by omega
            by_cases hpos : 0 < (vs.level[(vs.arena[cref.toNat + 3 + i_nat]?.getD
                0#32).toNat / 2]?.getD 0#32).toNat
            · have hact1 : 1 + otfsActCnt vs.level vs.arena cref.toNat (i_nat + 1) =
                  (1 + otfsActCnt vs.level vs.arena cref.toNat i_nat) + 1 := by
                rw [hact_s]; simp only [hpos, ↓reduceIte]; omega
              by_cases hge3 : 3 ≤ 1 + otfsActCnt vs.level vs.arena cref.toNat (i_nat + 1)
              · sym =>
                  fsteps_nogrp
                  all_goals ftactic => (first
                    | (exfalso; try rw [hc_lvl] at *
                       simp only [proj, bv32_ofNat_toNat hact_bd,
                         show BitVec.toNat (0 : BitVec 32) = 0 from rfl,
                         show BitVec.toNat (1 : BitVec 32) = 1 from rfl,
                         show BitVec.toNat (3 : BitVec 32) = 3 from rfl] at *; omega)
                    | exact hB (_, _) m' ⟨fun _ => Nat.le_trans hge3
                        (Nat.add_le_add_left (otfsActCnt_mono (by omega) hilt) 1), rfl⟩)
              · sym =>
                  fsteps_nogrp
                  all_goals ftactic => (first
                    | (exfalso; try rw [hc_lvl] at *
                       simp only [proj, bv32_ofNat_toNat hact_bd,
                         show BitVec.toNat (0 : BitVec 32) = 0 from rfl,
                         show BitVec.toNat (1 : BitVec 32) = 1 from rfl,
                         show BitVec.toNat (3 : BitVec 32) = 3 from rfl] at *; omega)
                    | (simp only [bv32_ofNat_toNat hact_bd,
                         show BitVec.toNat (1 : BitVec 32) = 1 from rfl]
                       exact ⟨hact1.symm, by omega, trivial⟩))
            · sym =>
                fsteps_nogrp
                all_goals ftactic => (first
                  | (exfalso; try rw [hc_lvl] at *
                     simp only [show BitVec.toNat (0 : BitVec 32) = 0 from rfl] at *; omega)
                  | exact ⟨by rw [hact_s]; simp [hpos], by omega, rfl⟩) }
    · have hi_eq : i_nat = old_sz := by omega
      fsa
        { rw [hi_eq] at hlt3; exact hB (_, _) m' ⟨fun h3 => by
            have := otfsActCnt_le vs.level vs.arena cref.toNat i_nat
            rw [bv32_ofNat_toNat (by omega), hi_eq] at h3; exact absurd h3 (by omega), rfl⟩ }
  · intro B L hB hL; have hact2 := otfsActCnt_two vs.level vs.arena cref.toNat
    fs { have hm' := hL 2 m ⟨⟨Nat.le_refl _, by omega, by rw [hact2]; omega⟩, rfl⟩
         simpa only [proj, hact2, Nat.add_zero, show (2#32 : BitVec 32) = 2 from rfl,
           show (1#32 : BitVec 32) = 1 from rfl] using hm' }
private def otfsMaxlvlAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (pArena pLevel cr3 : V i64) (old_sz uip : V i32)
    (cont : Tup V [i32, i32, i32] → Expr V L rs) : Expr V L rs :=
  Expr.group (sig := [[i32, i32, i32]]) (fun Js => Blocks.cons (fun p_17 =>
    eCmp32 .ult (Arg.var p_17.fst) (Arg.var old_sz) fun p_18 => Expr.jnz (Arg.var p_18)
      (eIdxBase pArena cr3 p_17.fst fun p3 => Expr.load i32 (Arg.var p3) fun ld_lit =>
       eLitArr pLevel ld_lit fun p7 => Expr.load i32 (Arg.var p7) fun ld_lv =>
       Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun p =>
         e32 (OpCode.add i32) (Arg.var p_17.fst) (Arg.imm 1) fun p_19 =>
         Expr.jump Js.fst (Arg.var p_19, Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil)
       fun Js_1 => eCmp32 .ugt (Arg.var ld_lv) (Arg.var p_17.snd.fst) fun p_b =>
         Expr.jnz (Arg.var p_b) (Expr.jump Js_1.fst (Arg.var ld_lv, Arg.var ld_lit, ()))
           (Expr.jump Js_1.fst (Arg.var p_17.snd.fst, Arg.var p_17.snd.snd.fst, ())))
      (cont p_17)) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 2, Arg.imm 0, Arg.var uip, ())
private theorem otfs_maxlvl_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {cref uip : BitVec 32}
    {old_sz : Nat} (hok : OtfsLargeOk h vs) (h3o : cref.toNat + 3 + old_sz ≤ h.arena_cap.toNat)
    (h3_old : 3 ≤ old_sz) (huip_lt : uip.toNat < 2 * h.cur_vars.toNat)
    (huip_ne : uip ≠ 0xFFFFFFFF#32)
    (hlits : ∀ j < old_sz, (vs.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      vs.arena[cref.toNat + 3 + j]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (hm : (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆ R) m)
    (cont : Tup Val [i32, i32, i32] → Expr Val Cont [.bool])
    (hcont : ∀ (i_ext bl_ext l1 : BitVec 32), l1.toNat < 2 * h.cur_vars.toNat →
      l1 ≠ 0xFFFFFFFF#32 → wp Γ Q X (cont (i_ext, bl_ext, l1, ())) m) :
    wp Γ Q X (otfsMaxlvlAst h.arena h.level (cref.setWidth 64 + 3#64)
      (BitVec.ofNat 32 old_sz) uip cont) m := by
  have hac := hok.arena_cap_lt; have har_len := hok.arena_len_arr; have hlvl_len := hok.level_len
  have hcv_le := hok.cur_vars_le; have hmv := hok.max_vars_lt; unfold dimacsBound at hac hmv
  have hold_32 : (BitVec.ofNat 32 old_sz).toNat = old_sz := bv32_ofNat_toNat (by omega)
  let St := Nat × BitVec 32 × BitVec 32; let Inv : St → Prop := fun st =>
    2 ≤ st.1 ∧ st.1 ≤ old_sz ∧ st.2.2.toNat < 2 * h.cur_vars.toNat ∧ st.2.2 ≠ 0xFFFFFFFF#32
  let proj : St → Tup Val [i32, i32, i32] := fun st => (BitVec.ofNat 32 st.1, st.2.1, st.2.2, ())
  unfold otfsMaxlvlAst; refine wp_while_state_pure proj (fun st => old_sz - st.1) Inv ?_ ?_
  · intro J hJ; fs { exact hJ (2, 0#32, uip) ⟨Nat.le_refl _, by omega, huip_lt, huip_ne⟩ }
  · intro J ⟨i_nat, bl_v, l1_v⟩ ⟨hi2, hile, hl1_lt, hl1_ne⟩ ih
    have hi_32 : (BitVec.ofNat 32 i_nat).toNat = i_nat := bv32_ofNat_toNat (by omega)
    have hi1_32 : BitVec.ofNat 32 i_nat + 1#32 = BitVec.ofNat 32 (i_nat + 1) :=
      otfs_bv32_ofNat_add1 i_nat
    rw [Blocks.get_here]
    by_cases hilt : i_nat < old_sz
    · have hidx_64 := otfs_bv_idx3_64 cref i_nat (by omega) (by omega)
      have har_lt : (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 i_nat).setWidth 64).toNat <
          vs.arena.length := by rw [hidx_64, har_len]; omega
      have hlt_new : (vs.arena[(cref.setWidth 64 + 3#64 +
          (BitVec.ofNat 32 i_nat).setWidth 64).toNat]'har_lt).toNat < 2 * h.cur_vars.toNat ∧
          vs.arena[(cref.setWidth 64 + 3#64 +
            (BitVec.ofNat 32 i_nat).setWidth 64).toNat]'har_lt ≠ 0xFFFFFFFF#32 := by
        rw [getElem_eq_of_idx hidx_64 (hj := (by rw [har_len]; omega : _))]
        have h1 := hlits i_nat hilt
        rwa [List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some] at h1
      have hlvl_lt : (((vs.arena[(cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 i_nat).setWidth
          64).toNat]'har_lt) >>> (1 : BitVec 32)).setWidth 64).toNat < vs.level.length := by
        rw [bv32_setWidth64_toNat, otfs_bv32_ushr1_toNat, hlvl_len]; have := hlt_new.1; omega
      fsa
        { refine wp_join_state_pure (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
            (fun p => p.2.toNat < 2 * h.cur_vars.toNat ∧ p.2 ≠ 0xFFFFFFFF#32) ?_ ?_
          · intro _ p ⟨hp_lt, hp_ne⟩; rw [Blocks.get_here]
            fs { have hstep := ih (i_nat + 1, p.1, p.2) (by omega) ⟨by omega, hilt, hp_lt, hp_ne⟩
                 simpa only [proj, show (1 : BitVec 32) = 1#32 from rfl, hi1_32] using hstep }
          · intro J1 hJ1; sym =>
              fsteps_nogrp
              · ftactic => exact hJ1 (_, _) (by simpa only [hidx_64, hi_32,
                  show cref.toNat + i_nat + 3 = cref.toNat + 3 + i_nat by omega] using hlt_new)
              · ftactic => exact hJ1 (bl_v, l1_v) ⟨hl1_lt, hl1_ne⟩ }
    · fsa { exact hcont _ _ l1_v hl1_lt hl1_ne }
private def otfsWstackEnsure2Ast {V : Ty → Type} {L : List Ty → Type}
    (hp : V i64) (cont : Expr V L [.bool]) : Expr V L [.bool] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cont) Blocks.nil) fun Js =>
  eFld hp 40 fun ld => eFld hp 56 fun ld_5 => e64 (OpCode.sub i64) (Arg.var ld) (Arg.var ld_5)
    fun p_21 => eCmp64 .ult (Arg.var p_21) (Arg.imm 2) fun p_22 => Expr.jnz (Arg.var p_22)
    (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
       eFld hp 40 fun ld => eFld hp 56 fun ld_6 => e64 (OpCode.sub i64) (Arg.var ld) (Arg.var ld_6)
         fun p_26 => eCmp64 .ult (Arg.var p_26) (Arg.imm 2) fun p_27 => Expr.jnz (Arg.var p_27)
         (e64 (OpCode.add i64) (Arg.var hp) (Arg.imm 760) fun p =>
          Expr.store (t := i64) (Arg.imm 1) (Arg.var p) (Expr.ret (Arg.imm false, ())))
         (Expr.jump Js.fst ())) Blocks.nil)
     fun Js_1 => eFld hp 464 fun ld => eCmp64 .ugt (Arg.var ld) (Arg.imm 0) fun p_24 =>
       Expr.jnz (Arg.var p_24) (Expr.call (as := [i64]) (bs := []) "kissat_defrag_vectors"
         (Arg.var hp, ()) fun _ => Expr.jump Js_1.fst ()) (Expr.jump Js_1.fst ()))
    (Expr.jump Js.fst ())
private def OtfsWstackPostInv (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat)
    (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (st : FullHdr × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)) (m1 : Mem 64) : Prop :=
  let vs1 := { vs with watch_vec := st.2.1, watch_stk := st.2.2.1, wsort := st.2.2.2 }
  OtfsLargeHdrPres h st.1 ∧ OtfsLargeOk st.1 vs1 ∧ DeduceCutCoreInvW F0 F_cur cut st.1 vs1 ∧
  (Eq (st.1.At hp) ⋆ ArrSet st.1 otfsLargeArrs vs1 ⋆ R) m1
private theorem otfs_defrag_step_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {hp : BitVec 64} {h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {J1 : Cont []}
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec) (hok : OtfsLargeOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h otfsLargeArrs vs ⋆ R) m)
    (hJ1 : ∀ st m1, OtfsWstackPostInv F0 F_cur cut hp h vs R st m1 → J1 () m1) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := []) "kissat_defrag_vectors" (Arg.var hp, ())
      fun _ => Expr.jump J1 ()) m := by
  rw [arrSet_carve_sub otfsLargeArrs_nodup defragArrs_sub_otfsLarge defragArrs_nodup] at hm
  c0_hcall hDefrag
  refine ⟨h, vs, ArrSet h (otfsLargeArrs.filter (· ∉ defragArrs)) vs ⋆ R, hok.max_vars_lt,
    hok.wcap_lt, hok.cur_vars_le, hok.wlen_le, hok.watch_vec_len, hok.watch_stk_len,
    hok.wsort_len, toWatchStackLayout hw.watches, by framecalc, ?_⟩
  intro wlen' wvec' wstk' wsort' m1 h1 vs1 hwl1 _ hwv1 hws1 hwso1 hlay1 hslices hm1
  have hpr1 := otfsLargeHdr_set_wlen_wusable h wlen' 0#64
  have hm1' : (Eq (h1.At hp) ⋆ ArrSet h1 otfsLargeArrs vs1 ⋆ R) m1 := otfs_arrSet_lift
    (h1 := h) (h2 := h1) (vs1 := vs) (vs2 := vs1) defragArrs_sub_otfsLarge defragArrs_nodup hpr1.cfg
    (fun a _ ha => by rcases a with _ | _ | _ | _ <;> first | rfl | exact absurd (by decide) ha)
    (by framecalc)
  have hok1 := otfsLargeOk_with (vs' := vs1) hok hpr1 hwl1 hok.arena_len_arr hok.level_len
    hok.flags_len hwv1 hws1 hwso1
  have hw1 := otfs_cutCore_watches (wso' := wsort') hw hpr1 (sparseWatchesInv_of_defrag hw.watches
    (h' := h1) (congrArg DeduceStaticHdr.cur_vars hpr1.static)
    (congrArg DeduceStaticHdr.arena_len hpr1.static) hlay1 hslices)
  exact hJ1 (h1, wvec', wstk', wsort') m1 ⟨hpr1, hok1, hw1, hm1'⟩
private theorem otfs_wstack_recheck_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u : Nat} {hp : BitVec 64} {h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {cref : BitVec 32} {J : Cont []}
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec) (hok : OtfsLargeOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hiu : idx_u < cut)
    (hm : (Eq (h.At hp) ⋆ ArrSet h otfsLargeArrs vs ⋆ R) m)
    (hJ : ∀ st m1, OtfsWstackPostInv F0 F_cur cut hp h vs R st m1 → J () m1)
    (hPost : OtfsPostH F0 F_cur idx_u hp h vs R cref Q) :
    wp Γ Q X (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      eFld hp 40 fun ld => eFld hp 56 fun ld_6 => e64 (OpCode.sub i64) (Arg.var ld) (Arg.var ld_6)
        fun p_26 => eCmp64 .ult (Arg.var p_26) (Arg.imm 2) fun p_27 => Expr.jnz (Arg.var p_27)
        (e64 (OpCode.add i64) (Arg.var hp) (Arg.imm 760) fun p =>
         Expr.store (t := i64) (Arg.imm 1) (Arg.var p) (Expr.ret (Arg.imm false, ())))
        (Expr.jump J ())) Blocks.nil)
      fun Js_1 => eFld hp 464 fun ld => eCmp64 .ugt (Arg.var ld) (Arg.imm 0) fun p_24 =>
        Expr.jnz (Arg.var p_24) (Expr.call (as := [i64]) (bs := []) "kissat_defrag_vectors"
          (Arg.var hp, ()) fun _ => Expr.jump Js_1.fst ()) (Expr.jump Js_1.fst ())) m := by
  refine wp_join_state0 (OtfsWstackPostInv F0 F_cur cut hp h vs R) ?_ ?_
  · intro _ ⟨h1, wv1, ws1, wso1⟩ m1 ⟨hpr1, hok1, hw1, hm1⟩
    have hmv1 := otfs_hmv hpr1; have hwc1 := otfs_hwc hpr1
    have hset_arr := (ArrSet.congr_hdr (otfsLargeHdr_set_oom h1 1#64).cfg (as := otfsLargeArrs)
      (vs := { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 })).symm
    rw [Blocks.get_here]; sym =>
      fsteps_nogrp
      · ftactic =>
          refine otfs_oom_post hok hw hiu hpr1 hok1.wlen_le (hmv1 ▸ hok1.watch_vec_len)
            (hwc1 ▸ hok1.watch_stk_len) (hmv1 ▸ hok1.wsort_len) hw1.watches ?_ hPost
          rw [hset_arr]; framecalc
      · ftactic => exact hJ (h1, wv1, ws1, wso1) m1 ⟨hpr1, hok1, hw1, hm1⟩
  · intro J1 hJ1; sym =>
      fsteps_nogrp
      · ftactic => exact otfs_defrag_step_wp hDefrag hok hw hm hJ1
      · ftactic => exact hJ1 (h, vs.watch_vec, vs.watch_stk, vs.wsort) m ⟨otfsLargeHdrPres_refl h,
          hok, hw, hm⟩
private theorem otfs_wstack_ensure2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u : Nat} {hp : BitVec 64} {h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {cref : BitVec 32}
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec) (hok : OtfsLargeOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hiu : idx_u < cut)
    (hm : (Eq (h.At hp) ⋆ ArrSet h otfsLargeArrs vs ⋆ R) m)
    (hPost : OtfsPostH F0 F_cur idx_u hp h vs R cref Q) (cont : Expr Val Cont [.bool])
    (hcont : ∀ (h1 : FullHdr) (wv1 ws1 wso1 : List (BitVec 32)) (m1 : Mem 64),
      let vs1 := { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 }
      OtfsLargeHdrPres h h1 → OtfsLargeOk h1 vs1 → DeduceCutCoreInvW F0 F_cur cut h1 vs1 →
      (Eq (h1.At hp) ⋆ ArrSet h1 otfsLargeArrs vs1 ⋆ R) m1 → wp Γ Q X cont m1) :
    wp Γ Q X (otfsWstackEnsure2Ast hp cont) m := by
  unfold otfsWstackEnsure2Ast
  refine wp_join_state0 (OtfsWstackPostInv F0 F_cur cut hp h vs R) ?_ ?_
  · intro _ ⟨h1, wv1, ws1, wso1⟩ m1 ⟨hpr1, hok1, hw1, hm1⟩
    rw [Blocks.get_here]; exact hcont h1 wv1 ws1 wso1 m1 hpr1 hok1 hw1 hm1
  · intro J hJ; sym =>
      fsteps_nogrp
      · ftactic => exact otfs_wstack_recheck_wp hDefrag hok hw hiu hm hJ hPost
      · ftactic => exact hJ (h, vs.watch_vec, vs.watch_stk, vs.wsort) m ⟨otfsLargeHdrPres_refl h,
          hok, hw, hm⟩

/-! ## 3. Loop 2 (In-Place Compaction & Best Position) -/

private def otfsLoop2Ast {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (pArena pLevel cr3 : V i64) (old_sz : V i32)
    (cont : Tup V [i32, i32, i32, i32] → Expr V L rs) : Expr V L rs :=
  Expr.group (sig := [[i32, i32, i32, i32]]) (fun Js => Blocks.cons (fun p_28 =>
    eCmp32 .ult (Arg.var p_28.fst) (Arg.var old_sz) fun p_29 => Expr.jnz (Arg.var p_29)
      (eIdxBase pArena cr3 p_28.fst fun p3 => Expr.load i32 (Arg.var p3) fun ld_5 =>
       eLitArr pLevel ld_5 fun p7 => Expr.load i32 (Arg.var p7) fun ld_6 =>
       Expr.group (sig := [[i32, i32, i32]]) (fun _ => Blocks.cons (fun p =>
         e32 (OpCode.add i32) (Arg.var p_28.fst) (Arg.imm 1) fun p_30 =>
         Expr.jump Js.fst (Arg.var p_30, Arg.var p.fst, Arg.var p.snd.fst,
           Arg.var p.snd.snd.fst, ())) Blocks.nil)
       fun Js_1 => eCmp32 .ugt (Arg.var ld_6) (Arg.imm 0) fun p_b => Expr.jnz (Arg.var p_b)
         (eIdxBase pArena cr3 p_28.snd.fst fun p_q3 => Expr.store (Arg.var ld_5) (Arg.var p_q3)
            (Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun p =>
               e32 (OpCode.add i32) (Arg.var p_28.snd.fst) (Arg.imm 1) fun p_30 =>
               Expr.jump Js_1.fst (Arg.var p_30, Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil)
             fun Js_2 => eCmp32 .ugt (Arg.var ld_6) (Arg.var p_28.snd.snd.snd.fst) fun p_b2 =>
               Expr.jnz (Arg.var p_b2) (Expr.jump Js_2.fst (Arg.var p_28.snd.fst, Arg.var ld_6, ()))
                 (Expr.jump Js_2.fst (Arg.var p_28.snd.snd.fst, Arg.var p_28.snd.snd.snd.fst, ()))))
         (Expr.jump Js_1.fst (Arg.var p_28.snd.fst, Arg.var p_28.snd.snd.fst,
           Arg.var p_28.snd.snd.snd.fst, ())))
      (cont p_28)) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 2, Arg.imm 1, Arg.imm 1, Arg.imm 0, ())
private theorem otfs_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {h h2 : FullHdr} {pArena pLevel : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {cref l0 uip : BitVec 32} {ar1 : List (BitVec 32)} {old_sz : Nat} (hok : OtfsLargeOk h vs)
    (h3o : cref.toNat + 3 + old_sz ≤ h.arena_cap.toNat) (h4_old : 4 ≤ old_sz)
    (hs01 : (l0 = vs.arena[cref.toNat + 3]?.getD 0#32 ∧ vs.arena[cref.toNat + 4]?.getD 0#32 = uip) ∨
      (l0 = vs.arena[cref.toNat + 4]?.getD 0#32 ∧ vs.arena[cref.toNat + 3]?.getD 0#32 = uip))
    (har1_eq : ar1 = (vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip)
    (hlits : ∀ j < old_sz, (vs.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : (array (t := i32) h2.arena ar1 ⋆ array (t := i32) h2.level vs.level ⋆ R) m)
    (har_p : pArena = h2.arena) (hlv_p : pLevel = h2.level)
    (cont : Tup Val [i32, i32, i32, i32] → Expr Val Cont [.bool])
    (hcont : ∀ (i_ext : BitVec 32) (nsz bp : Nat) (bl_ext : BitVec 32)
        (ar_cur : List (BitVec 32)) (origMap : List Nat) (m' : Mem 64),
      OtfsShrinkInv h vs ar1 cref l0 uip old_sz 0 old_sz nsz ar_cur origMap →
      nsz < old_sz → (nsz = 1 → bp = 1) → (2 ≤ nsz → 1 ≤ bp ∧ bp < nsz) →
      (array (t := i32) h2.arena ar_cur ⋆ array (t := i32) h2.level vs.level ⋆ R) m' →
      wp Γ Q X (cont (i_ext, BitVec.ofNat 32 nsz, BitVec.ofNat 32 bp, bl_ext, ())) m') :
    wp Γ Q X (otfsLoop2Ast pArena pLevel (cref.setWidth 64 + 3#64)
      (BitVec.ofNat 32 old_sz) cont) m := by
  subst har_p; subst hlv_p; have hac := hok.arena_cap_lt; have har_len := hok.arena_len_arr
  have hlvl_len := hok.level_len; have hcv_le := hok.cur_vars_le; have hmv := hok.max_vars_lt
  unfold dimacsBound at hac hmv
  have hold_32 : (BitVec.ofNat 32 old_sz).toNat = old_sz := bv32_ofNat_toNat (by omega)
  let LpSt := Nat × Nat × Nat × BitVec 32 × List (BitVec 32) × List Nat
  let proj : LpSt → Tup Val [i32, i32, i32, i32] := fun st =>
    (BitVec.ofNat 32 st.1, BitVec.ofNat 32 st.2.1, BitVec.ofNat 32 st.2.2.1, st.2.2.2.1, ())
  let Inv : LpSt → Mem 64 → Prop := fun st m' =>
    let (i_nat, nsz, bp, bl_v, ar_cur, origMap) := st
    (nsz = 1 → bp = 1 ∧ bl_v = 0#32) ∧ (2 ≤ nsz → 1 ≤ bp ∧ bp < nsz) ∧
    OtfsShrinkInv h vs ar1 cref l0 uip old_sz (old_sz - i_nat) i_nat nsz ar_cur origMap ∧
    (array (t := i32) h2.arena ar_cur ⋆ array (t := i32) h2.level vs.level ⋆ R) m'
  subst har1_eq; have hinv0 := otfs_loop2_init har_len h3o h4_old hs01; unfold otfsLoop2Ast
  refine wp_while_state proj (fun st => old_sz - st.1) Inv ?_ ?_
  · intro J hJ; have hm0 := hJ (2, 1, 1, 0#32, _, _) m ⟨fun _ => ⟨rfl, rfl⟩,
      fun h0 => absurd h0 (by omega), hinv0, hm⟩
    dsimp only [proj] at hm0; rw [show (BitVec.ofNat 32 2 : BitVec 32) = 2 from rfl,
      show (BitVec.ofNat 32 1 : BitVec 32) = 1 from rfl, show (0#32 : BitVec 32) = 0 from rfl]
      at hm0; fs { exact hm0 }
  · intro J ⟨i_nat, nsz, bp, bl_v, ar_cur, origMap⟩ m1 ⟨hbp1, hbp2, hinv, hm1⟩ ih
    have hi2 := hinv.hi2; have hile := hinv.hile; have hns1 := hinv.hns1; have hact := hinv.hact
    have har_c := hinv.ar_len; have hout := hinv.hout
    have hnsz_lt_i : nsz < i_nat ∨ (i_nat = 2 ∧ nsz = 1) := by
      have := otfsActCnt_le vs.level vs.arena cref.toNat i_nat; omega
    have hi_32 : (BitVec.ofNat 32 i_nat).toNat = i_nat := bv32_ofNat_toNat (by omega)
    have hns_32 : (BitVec.ofNat 32 nsz).toNat = nsz := bv32_ofNat_toNat (by omega)
    have hbp_ge1 : 1 ≤ bp := (Nat.eq_or_lt_of_le hns1).elim
      (fun e => (hbp1 e.symm).1 ▸ Nat.le_refl 1) (fun g => (hbp2 g).1)
    have hbp_le : bp ≤ nsz := (Nat.eq_or_lt_of_le hns1).elim
      (fun e => e.symm ▸ (hbp1 e.symm).1 ▸ Nat.le_refl 1) (fun g => Nat.le_of_lt (hbp2 g).2)
    have hbp_32 : (BitVec.ofNat 32 bp).toNat = bp := bv32_ofNat_toNat (by omega)
    rw [Blocks.get_here]; by_cases hilt : i_nat < old_sz
    · have hnsz_lt_i' : nsz < i_nat := by omega
      have hidx_64 := otfs_bv_idx3_64 cref i_nat (by omega) (by omega)
      have har_lt : (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 i_nat).setWidth 64).toNat <
          ar_cur.length := by rw [hidx_64, har_c]; omega
      have har_bd : cref.toNat + 3 + i_nat < vs.arena.length := by rw [har_len]; omega
      have hot_c : ar_cur[(cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 i_nat).setWidth
          64).toNat]'har_lt = vs.arena[cref.toNat + 3 + i_nat]'har_bd := by
        rw [← Option.some_inj, ← List.getElem?_eq_getElem har_lt, ← List.getElem?_eq_getElem har_bd,
          hidx_64, hout _ (Or.inr (by omega)), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]
      have hlvl_lt : (((ar_cur[(cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 i_nat).setWidth
          64).toNat]'har_lt) >>> (1 : BitVec 32)).setWidth 64).toNat < vs.level.length := by
        rw [bv32_setWidth64_toNat, otfs_bv32_ushr1_toNat, hot_c, hlvl_len]
        have h1 := hlits i_nat hilt; rw [List.getElem?_eq_getElem har_bd, Option.getD_some] at h1
        omega
      have hi1_32 : BitVec.ofNat 32 i_nat + 1#32 = BitVec.ofNat 32 (i_nat + 1) :=
        otfs_bv32_ofNat_add1 i_nat
      have hi_m : i_nat % 2 ^ 32 = i_nat := Nat.mod_eq_of_lt (by omega)
      have hid : cref.toNat + i_nat % 2 ^ 32 + 3 =
          (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 i_nat).setWidth 64).toNat := by
        rw [hi_m, hidx_64]; omega
      have hidx_e : (ar_cur[cref.toNat + i_nat % 2 ^ 32 + 3]'(by rw [har_c, hi_m]; omega) >>>
          (1 : BitVec 32)).toNat = (((ar_cur[(cref.setWidth 64 + 3#64 + (BitVec.ofNat 32
          i_nat).setWidth 64).toNat]'har_lt) >>> (1 : BitVec 32)).setWidth 64).toNat := by
        rw [bv32_setWidth64_toNat, getElem_eq_of_idx hid (hj := har_lt)]
      have hlv_eq : (vs.level[(ar_cur[cref.toNat + i_nat % 2 ^ 32 + 3]'(by
          rw [har_c, hi_m]; omega) >>> (1 : BitVec 32)).toNat]'(hidx_e ▸ hlvl_lt)).toNat =
          (vs.level[(vs.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
        otfs_lvl_ushr1_get (by rw [getElem_eq_of_idx hid (hj := har_lt), hot_c,
          List.getElem?_eq_getElem har_bd, Option.getD_some])
      fsa
        { let JSt := Nat × Nat × BitVec 32 × List (BitVec 32) × List Nat
          refine wp_join_state (fun p : JSt => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2.1,
              p.2.2.1, ())) (fun p m2 => (p.1 = 1 → p.2.1 = 1 ∧ p.2.2.1 = 0#32) ∧
              (2 ≤ p.1 → 1 ≤ p.2.1 ∧ p.2.1 < p.1) ∧ OtfsShrinkInv h vs ((vs.arena.set
                (cref.toNat + 3) l0).set (cref.toNat + 4) uip) cref l0 uip old_sz
                (old_sz - (i_nat + 1)) (i_nat + 1) p.1 p.2.2.2.1 p.2.2.2.2 ∧
              (array (t := i32) h2.arena p.2.2.2.1 ⋆ array (t := i32) h2.level vs.level ⋆ R) m2)
            ?_ ?_
          · intro _ ⟨nsz', bp', bl', ar', origMap'⟩ m2 ⟨h1', h2', hinv', hm2⟩; rw [Blocks.get_here]
            fs { have hs := ih (i_nat + 1, nsz', bp', bl', ar', origMap') m2 (by omega)
                   ⟨h1', h2', hinv', hm2⟩
                 simpa only [proj, show (1 : BitVec 32) = 1#32 from rfl, hi1_32] using hs }
          · intro J1 hJ1; by_cases hpos : 0 < (vs.level[(vs.arena[cref.toNat + 3 + i_nat]?.getD
                0#32).toNat / 2]?.getD 0#32).toNat
            · have hns_64 := otfs_bv_idx3_64 cref nsz (by omega) (by omega)
              have har_set_mod : ∀ hbd, ar_cur.set (cref.toNat + (BitVec.ofNat 32 nsz).toNat + 3)
                  (ar_cur[cref.toNat + (BitVec.ofNat 32 i_nat).toNat + 3]'hbd) = ar_cur.set
                  (cref.toNat + 3 + nsz) (vs.arena[cref.toNat + 3 + i_nat]?.getD 0#32) := by
                intro hbd; rw [hns_32, show cref.toNat + nsz + 3 = cref.toNat + 3 + nsz by omega]
                exact congrArg (ar_cur.set (cref.toNat + 3 + nsz)) (by
                  rw [getElem_eq_of_idx (by rw [hi_32, hidx_64]; omega) (hj := har_lt), hot_c,
                    List.getElem?_eq_getElem har_bd, Option.getD_some])
              have hstep := otfs_shrink_step har_len hinv hilt h3o hpos
              have hns1_32 : BitVec.ofNat 32 nsz + 1#32 = BitVec.ofNat 32 (nsz + 1) :=
                otfs_bv32_ofNat_add1 nsz
              let ar_s := ar_cur.set (cref.toNat + 3 + nsz)
                (vs.arena[cref.toNat + 3 + i_nat]?.getD 0#32)
              let castMem : ∀ {x : List (BitVec 32)} {m3 : Mem 64}, x = ar_s →
                  (array (t := i32) h2.arena x ⋆ array (t := i32) h2.level vs.level ⋆ R) m3 →
                  (array (t := i32) h2.arena ar_s ⋆ array (t := i32) h2.level vs.level ⋆ R) m3 :=
                fun {_ _} hx hm3 => hx ▸ hm3
              sym => fsteps_nogrp; all_goals ftactic => (first
                | (exfalso; try rw [hlv_eq] at *
                   simp only [show BitVec.toNat (0 : BitVec 32) = 0 from rfl] at *; omega)
                | (refine wp_join_state (ts := [i32, i32])
                     (fun p : Nat × BitVec 32 => (BitVec.ofNat 32 p.1, p.2, ()))
                     (fun p m3 => 1 ≤ p.1 ∧ p.1 < nsz + 1 ∧ (array (t := i32) h2.arena ar_s ⋆
                       array (t := i32) h2.level vs.level ⋆ R) m3) ?_ ?_
                   · intro _ ⟨bp', bl'⟩ m3 ⟨hg1, hlt', hm3⟩; rw [Blocks.get_here]
                     fs { have hs := hJ1 (nsz + 1, bp', bl', _, origMap ++ [i_nat]) m3
                            ⟨fun h0 => absurd h0 (by omega), fun _ => ⟨hg1, hlt'⟩, hstep, hm3⟩
                          simpa only [proj, show (1 : BitVec 32) = 1#32 from rfl, hns1_32]
                            using hs }
                   · intro J2 hJ2; sym =>
                       fsteps_nogrp
                       · ftactic => exact hJ2 (nsz, _) _ ⟨hns1, Nat.lt_succ_self _,
                           castMem (by simp only [har_set_mod] at *; assumption) (by framecalc)⟩
                       · ftactic =>
                           rcases Nat.eq_or_lt_of_le hns1 with rfl | hgt
                           · exfalso; obtain ⟨_, rfl⟩ := hbp1 rfl
                             simp only [proj, hid, show (0#32 : BitVec 32).toNat = 0 from rfl]
                               at *; omega
                           · exact hJ2 (bp, bl_v) _ ⟨(hbp2 hgt).1,
                               Nat.lt_succ_of_lt (hbp2 hgt).2, castMem
                                 (by simp only [har_set_mod] at *; assumption) (by framecalc)⟩))
            · sym => fsteps_nogrp; all_goals ftactic => (first
                | (exfalso; try rw [hlv_eq] at *
                   simp only [show BitVec.toNat (0 : BitVec 32) = 0 from rfl] at *; omega)
                | exact ⟨hbp1, hbp2, otfs_shrink_skip hinv hilt hpos, hm1⟩) }
    · have hi_eq : i_nat = old_sz := by omega
      fsa { rw [hi_eq, Nat.sub_self] at hinv; have hnsz_lt : nsz < old_sz := by
              have := otfsActCnt_le vs.level vs.arena cref.toNat old_sz; omega
            exact hcont _ nsz bp _ ar_cur origMap m1 hinv hnsz_lt (fun h0 => (hbp1 h0).1) hbp2
              hm1 }

/-! ## 4. Header, Glue Tightening, Flags Marking & Shrink Sentinel -/

private def otfsFlagsLoopAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (ld_6 pArena cr3 : V i64) (nsz hdr0 : V i32) (J_out : L [i32]) : Expr V L rs :=
  Expr.group (sig := [[i32]]) (fun Js_1 => Blocks.cons (fun p =>
    eCmp32 .ult (Arg.var p.fst) (Arg.var nsz) fun p_48 => Expr.jnz (Arg.var p_48)
      (eIdxBase pArena cr3 p.fst fun p_52 => Expr.load i32 (Arg.var p_52) fun ld_a =>
       eLitArr ld_6 ld_a fun p_56 => eLitArr ld_6 ld_a fun p_60 =>
       Expr.load i32 (Arg.var p_60) fun ld_f => e32 (OpCode.or i32) (Arg.var ld_f) (Arg.imm 24)
         fun p_61 => Expr.store (Arg.var p_61) (Arg.var p_56) (e32 (OpCode.add i32)
           (Arg.var p.fst) (Arg.imm 1) fun p_n => Expr.jump Js_1.fst (Arg.var p_n, ())))
      (Expr.jump J_out (Arg.var hdr0, ()))) Blocks.nil)
  fun Js_1 => Expr.jump Js_1.fst (Arg.imm 0, ())
private def otfsFlagsAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (hdr pArena cr3 : V i64) (uip nsz hdr0 : V i32) (J_out : L [i32]) : Expr V L rs :=
  eFld hdr 800 fun ld_6 => eLitArr ld_6 uip fun p_47 => eLitArr ld_6 uip fun p3 =>
  Expr.load i32 (Arg.var p3) fun ld_7 => e32 (OpCode.or i32) (Arg.var ld_7) (Arg.imm 24) fun p_or =>
  Expr.store (Arg.var p_or) (Arg.var p_47) (otfsFlagsLoopAst ld_6 pArena cr3 nsz hdr0 J_out)
private theorem otfs_flags_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop} {m : Mem 64} {cref hdr0 : BitVec 32}
    {ar_a fl0 : List (BitVec 32)} {old_sz nsz : Nat} {J_out : Cont [i32]}
    (hac : h.arena_cap.toNat < 2 * 2 ^ 28) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (har_len : ar_a.length = h.arena_cap.toNat) (h3o : cref.toNat + 3 + old_sz ≤ h.arena_cap.toNat)
    (hnsz_lt : nsz < old_sz)
    (hlits_a : ∀ k < nsz, (ar_a[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar_a ⋆ array (t := i32) h.flags fl0 ⋆ R) m)
    (hfl0 : fl0.length = h.max_vars.toNat)
    (hJ_out : ∀ (fl3 : List (BitVec 32)) (m' : Mem 64), fl3.length = h.max_vars.toNat →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar_a ⋆ array (t := i32) h.flags fl3 ⋆ R) m' →
      J_out (hdr0, ()) m') :
    wp Γ Q X (otfsFlagsLoopAst h.flags h.arena (cref.setWidth 64 + 3#64)
      (BitVec.ofNat 32 nsz) hdr0 J_out) m := by
  have hns_32 : (BitVec.ofNat 32 nsz).toNat = nsz := bv32_ofNat_toNat (by omega)
  unfold otfsFlagsLoopAst
  refine wp_while_state1 (t := i32) (fun p : Nat × List (BitVec 32) => BitVec.ofNat 32 p.1)
    (fun p => nsz - p.1) (fun p m1 => p.1 ≤ nsz ∧ p.2.length = h.max_vars.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar_a ⋆ array (t := i32) h.flags p.2 ⋆ R) m1) ?_ ?_
  · intro J hJ; fs { refine hJ (0, fl0) m ⟨Nat.zero_le _, hfl0, hm⟩ }
  · intro J ⟨k_nat, fl⟩ ml ⟨hk_le, hfl_l, hml⟩ ih
    have hk_32 : (BitVec.ofNat 32 k_nat).toNat = k_nat := bv32_ofNat_toNat (by omega)
    have hk1_32 : BitVec.ofNat 32 k_nat + 1#32 = BitVec.ofNat 32 (k_nat + 1) :=
      otfs_bv32_ofNat_add1 k_nat
    rw [Blocks.get_here]
    by_cases hk_lt : k_nat < nsz
    · have hidx_64 := otfs_bv_idx3_64 cref k_nat (by omega) (by omega)
      have har_lt : (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 k_nat).setWidth 64).toNat <
          ar_a.length := by rw [hidx_64, har_len]; omega
      have hfl_k : (((ar_a[(cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 k_nat).setWidth 64).toNat]'
          har_lt) >>> (1 : BitVec 32)).setWidth 64).toNat < fl.length := by
        have har_k : cref.toNat + 3 + k_nat < ar_a.length := by rw [har_len]; omega
        rw [bv32_setWidth64_toNat, otfs_bv32_ushr1_toNat, getElem_eq_of_idx hidx_64 (hj := har_k),
          hfl_l]
        have h1 := hlits_a k_nat hk_lt; rw [List.getElem?_eq_getElem har_k, Option.getD_some] at h1
        omega
      fsa
        { rw [show BitVec.ofNat 32 k_nat + (1 : BitVec 32) = BitVec.ofNat 32 (k_nat + 1) from by
            rw [show (1 : BitVec 32) = 1#32 from rfl, hk1_32]]
          refine ih (k_nat + 1, _) _ (by omega) ⟨by omega, ?_, by framecalc⟩; simp_all }
    · fsa { exact hJ_out fl ml hfl_l hml }
private def otfsHdrShrinkAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (hdr pArena cr3 : V i64) (cref old_sz nsz uip : V i32) (cont : Expr V L rs) : Expr V L rs :=
  eZext (Arg.var cref) fun p_30 => eArr4 pArena p_30 fun p_32 => Expr.load i32 (Arg.var p_32)
    fun ld_5 => eZext (Arg.var cref) fun p_33 => e64 (OpCode.add i64) (Arg.var p_33) (Arg.imm 2)
    fun p_34 => eArr4 pArena p_34 fun p_36 => Expr.store (Arg.var nsz) (Arg.var p_36)
    (eZext (Arg.var cref) fun p_37 => e64 (OpCode.add i64) (Arg.var p_37) (Arg.imm 1) fun p_38 =>
     eArr4 pArena p_38 fun p_40 => Expr.store (t := i32) (Arg.imm 2) (Arg.var p_40)
       (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p_41 =>
         Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cont) Blocks.nil)
         fun Js_s => e32 (OpCode.and i32) (Arg.var p_41.fst) (Arg.imm 8388608) fun p_42 =>
           eCmp32 .eq (Arg.var p_42) (Arg.imm 0) fun p_43 => Expr.jnz (Arg.var p_43)
             (eZext (Arg.var cref) fun pa0 => eArr4 pArena pa0 fun pa2 =>
              e32 (OpCode.or i32) (Arg.var p_41.fst) (Arg.imm 8388608) fun p_44 =>
              Expr.store (Arg.var p_44) (Arg.var pa2) (eZext (Arg.var old_sz) fun pb0 =>
                e64 (OpCode.add i64) (Arg.var cr3) (Arg.var pb0) fun pb1 =>
                e64 (OpCode.sub i64) (Arg.var pb1) (Arg.imm 1) fun pb2 => eArr4 pArena pb2
                  fun pb4 => Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var pb4)
                    (Expr.jump Js_s.fst ()))) (Expr.jump Js_s.fst ())) Blocks.nil)
        fun Js => e32 (OpCode.and i32) (Arg.var ld_5) (Arg.imm 4194304) fun p_41 =>
          eCmp32 .ne (Arg.var p_41) (Arg.imm 0) fun p_42 => Expr.jnz (Arg.var p_42)
            (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p =>
               Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
             fun Js_g => e32 (OpCode.and i32) (Arg.var ld_5) (Arg.imm 524287) fun p_43 =>
               eCmp32 .uge (Arg.var p_43) (Arg.var nsz) fun p_44 => Expr.jnz (Arg.var p_44)
                 (Expr.let_ { sig := [i32], code := OpCode.not i32, args := (Arg.imm 524287, ()) }
                    fun p_45 => e32 (OpCode.and i32) (Arg.var ld_5) (Arg.var p_45.fst) fun p_46 =>
                  e32 (OpCode.sub i32) (Arg.var nsz) (Arg.imm 1) fun p_47 =>
                  e32 (OpCode.or i32) (Arg.var p_46) (Arg.var p_47) fun p_48 =>
                  eZext (Arg.var cref) fun pc0 => eArr4 pArena pc0 fun pc2 =>
                  Expr.store (Arg.var p_48) (Arg.var pc2) (Expr.jump Js_g.fst (Arg.var p_48, ())))
                 (Expr.jump Js_g.fst (Arg.var ld_5, ())))
            (otfsFlagsAst hdr pArena cr3 uip nsz ld_5 Js.fst)))
private theorem otfs_shrk_bit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {h2 : FullHdr} {vs2 vs : ArrVals} {R : Mem 64 → Prop} {m_g : Mem 64}
    {cref l0 uip hdr0 hdr_g : BitVec 32} {ar_a ar_g fl_g : List (BitVec 32)}
    {old_sz nsz : Nat} {origMap : List Nat}
    (hac_lt : h2.arena_cap.toNat < 2 ^ 62) (_hc_eq : h2.arena_cap = FullHdr.arena_cap h2)
    (hcap_eq : h2.arena_cap.toNat = ar_g.length)
    (_hvs2_ar : vs2.arena = (vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip)
    (h3o : cref.toNat + 3 + old_sz ≤ h2.arena_cap.toNat) (hold_lt32 : old_sz < 2 ^ 32)
    (hnsz_lt : nsz < old_sz) (h4_old : 4 ≤ old_sz) (hgb_eq : (hdr_g &&& phGarb) = (hdr0 &&& phGarb))
    (hsh_eq : (hdr_g &&& phShrk) = (hdr0 &&& phShrk)) (har0_eq : ar_g[cref.toNat]? = some hdr_g)
    (har_oth : ∀ q, q ≠ cref.toNat → ar_g[q]? = ar_a[q]?)
    (har_a_sz : ar_a[cref.toNat + 2]? = some (BitVec.ofNat 32 nsz))
    (har_a_pad : ∀ j, nsz ≤ j → j < old_sz - 1 →
      ar_a[cref.toNat + 3 + j]? = vs2.arena[cref.toNat + 3 + j]?)
    (hout_ar_a : ∀ q, q < cref.toNat ∨ cref.toNat + 3 + old_sz ≤ q → ar_a[q]? = vs2.arena[q]?)
    (hlast_old : ar_a[cref.toNat + 3 + old_sz - 1]? = vs2.arena[cref.toNat + 3 + old_sz - 1]?)
    (hmap_a : ∀ k < nsz,
      ar_a[cref.toNat + 3 + k]? = vs.arena[cref.toNat + 3 + origMap[k]?.getD 0]?)
    (hm_g : (Eq (h2.At hp) ⋆ array (t := i32) h2.arena ar_g ⋆ array (t := i32) h2.flags fl_g ⋆ R)
      m_g)
    (cont : Expr Val Cont [.bool])
    (hcont : ∀ (ar3 : List (BitVec 32)) (m3 : Mem 64), ar3.length = h2.arena_cap.toNat →
      OtfsShrkArrPost vs2 vs cref hdr0 old_sz nsz origMap ar3 →
      (Eq (h2.At hp) ⋆ array (t := i32) h2.arena ar3 ⋆ array (t := i32) h2.flags fl_g ⋆ R) m3 →
      wp Γ Q X cont m3) :
    wp Γ Q X (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cont) Blocks.nil)
      fun Js_s => e32 (OpCode.and i32) (Arg.var hdr_g) (Arg.imm 8388608) fun p_42 =>
        eCmp32 .eq (Arg.var p_42) (Arg.imm 0) fun p_43 => Expr.jnz (Arg.var p_43)
          (eZext (Arg.var cref) fun pa0 => eArr4 h2.arena pa0 fun pa2 =>
           e32 (OpCode.or i32) (Arg.var hdr_g) (Arg.imm 8388608) fun p_44 =>
           Expr.store (Arg.var p_44) (Arg.var pa2)
             (eZext (Arg.var (BitVec.ofNat 32 old_sz)) fun pb0 =>
              e64 (OpCode.add i64) (Arg.var (cref.setWidth 64 + 3#64)) (Arg.var pb0) fun pb1 =>
              e64 (OpCode.sub i64) (Arg.var pb1) (Arg.imm 1) fun pb2 =>
              eArr4 h2.arena pb2 fun pb4 => Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var pb4)
                (Expr.jump Js_s.fst ())))
          (Expr.jump Js_s.fst ())) m_g := by
  have hout_g : ∀ q, q < cref.toNat ∨ cref.toNat + 3 + old_sz ≤ q → ar_g[q]? = vs2.arena[q]? :=
    fun q hq => (har_oth q (by rcases hq with h1 | h1 <;> omega)).trans (hout_ar_a q hq)
  have hsh_iff : (hdr_g &&& phShrk) = 0#32 ↔ (hdr0 &&& phShrk) = 0#32 := by rw [hsh_eq]
  refine wp_join_state0 (fun ar3 m3 => ar3.length = h2.arena_cap.toNat ∧
    OtfsShrkArrPost vs2 vs cref hdr0 old_sz nsz origMap ar3 ∧
    (Eq (h2.At hp) ⋆ array (t := i32) h2.arena ar3 ⋆ array (t := i32) h2.flags fl_g ⋆ R) m3) ?_ ?_
  · intro _ ar3 m3 ⟨har3_l, hrest, hm3⟩; rw [Blocks.get_here]; exact hcont ar3 m3 har3_l hrest hm3
  · intro Js_s hJs_s; by_cases hsh0 : (hdr_g &&& 0x00800000#32) = 0#32
    · have hsh0' : (hdr0 &&& phShrk) = 0#32 := hsh_iff.mp hsh0
      have hcr0_g : (cref.setWidth 64).toNat < ar_g.length := by
        rw [bv32_setWidth64_toNat, ← hcap_eq]; omega
      have ho_sub : (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 old_sz).setWidth 64 - 1#64).toNat =
          cref.toNat + 3 + old_sz - 1 := by
        have ho := otfs_bv_idx3_64 cref old_sz (by omega) (by omega)
        rw [show (1#64 : BitVec 64) = 1 from rfl, otfs_bv64_sub1_toNat (by rw [ho]; omega), ho]
      have hlast_g : (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 old_sz).setWidth 64 - 1#64).toNat <
          (ar_g.set (cref.setWidth 64).toNat (hdr_g ||| 0x00800000#32)).length := by
        rw [List.length_set, ho_sub, ← hcap_eq]; omega
      let ar3 := (ar_g.set cref.toNat (hdr_g ||| phShrk)).set (cref.toNat + 3 + old_sz - 1)
        0xFFFFFFFF#32
      fsa
        { simp only [bv32_setWidth64_toNat, ho_sub, show (8388608#32 : BitVec 32) = phShrk from rfl]
            at *
          refine hJs_s ar3 _ ⟨by simp [ar3, ← hcap_eq], ⟨hdr_g ||| phShrk,
            by rw [(bv32_or_shrk_bits hdr_g).1, hgb_eq],
            by simp only [hsh0', ↓reduceIte, bv32_or_shrk_eq],
            by dsimp only [ar3]; rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_self (by rw [← hcap_eq]; omega)],
            by dsimp only [ar3]; rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), har_oth _ (by omega)]; exact har_a_sz,
            fun j hj1 hj2 => by dsimp only [ar3]; rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), har_oth _ (by omega)]; exact har_a_pad j hj1 hj2,
            fun _ => by dsimp only [ar3]; rw [List.getElem?_set_self (by simp [← hcap_eq]; omega)],
            fun hk => absurd hsh0' hk,
            fun q hq => by dsimp only [ar3]; rw [List.getElem?_set_ne (by rcases hq with h1 | h1 <;>
              omega), List.getElem?_set_ne (by rcases hq with h1 | h1 <;> omega), hout_g q hq],
            fun k hk => by dsimp only [ar3]; rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), har_oth _ (by omega)]; exact hmap_a k hk⟩,
            by framecalc⟩ }
    · have hsh0' : (hdr0 &&& phShrk) ≠ 0#32 := fun hc => hsh0 (hsh_iff.mpr hc)
      fsa { exact hJs_s ar_g _ ⟨hcap_eq.symm, ⟨hdr_g, hgb_eq,
              by simp only [hsh0', ↓reduceIte, hsh_eq], har0_eq,
              by rw [har_oth _ (by omega)]; exact har_a_sz,
              fun j hj1 hj2 => by rw [har_oth _ (by omega)]; exact har_a_pad j hj1 hj2,
              fun hs => absurd hs hsh0', fun _ => (har_oth _ (by omega)).trans hlast_old,
              hout_g, fun k hk => by rw [har_oth _ (by omega)]; exact hmap_a k hk⟩, hm_g⟩ }
private theorem otfs_glue_tighten_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {h2 : FullHdr} {vs2 : ArrVals} {R : Mem 64 → Prop} {m_a : Mem 64}
    {cref hdr0 : BitVec 32} {ar_a : List (BitVec 32)} {nsz : Nat} {Js : Cont [i32]}
    (_hcap_lt : h2.arena_cap.toNat < 2 ^ 62) (har_a_len : ar_a.length = h2.arena_cap.toNat)
    (hcr0_lt : cref.toNat < h2.arena_cap.toNat) (har_a_hdr : ar_a[cref.toNat]? = some hdr0)
    (hnsz3 : 3 ≤ nsz) (hnsz_lt32 : nsz < 2 ^ 32)
    (hm_a : (Eq (h2.At hp) ⋆ array (t := i32) h2.arena ar_a ⋆ array (t := i32) h2.flags vs2.flags ⋆
      R) m_a)
    (hJs : ∀ p : BitVec 32 × List (BitVec 32), ∀ m_g, p.2.length = h2.arena_cap.toNat ∧
      (p.1 &&& phGarb) = (hdr0 &&& phGarb) ∧ (p.1 &&& phShrk) = (hdr0 &&& phShrk) ∧
      p.2[cref.toNat]? = some p.1 ∧ (∀ q, q ≠ cref.toNat → p.2[q]? = ar_a[q]?) ∧
      (Eq (h2.At hp) ⋆ array (t := i32) h2.arena p.2 ⋆ array (t := i32) h2.flags vs2.flags ⋆ R)
        m_g → Js (p.1, ()) m_g) :
    wp Γ Q X (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p =>
      Expr.jump Js (Arg.var p.fst, ())) Blocks.nil)
      fun Js_g => e32 (OpCode.and i32) (Arg.var hdr0) (Arg.imm 524287) fun p_43 =>
        eCmp32 .uge (Arg.var p_43) (Arg.var (BitVec.ofNat 32 nsz)) fun p_44 =>
        Expr.jnz (Arg.var p_44)
          (Expr.let_ { sig := [i32], code := OpCode.not i32, args := (Arg.imm 524287, ()) }
             fun p_45 => e32 (OpCode.and i32) (Arg.var hdr0) (Arg.var p_45.fst) fun p_46 =>
           e32 (OpCode.sub i32) (Arg.var (BitVec.ofNat 32 nsz)) (Arg.imm 1) fun p_47 =>
           e32 (OpCode.or i32) (Arg.var p_46) (Arg.var p_47) fun p_48 =>
           eZext (Arg.var cref) fun pc0 => eArr4 h2.arena pc0 fun pc2 =>
           Expr.store (Arg.var p_48) (Arg.var pc2) (Expr.jump Js_g.fst (Arg.var p_48, ())))
          (Expr.jump Js_g.fst (Arg.var hdr0, ()))) m_a := by
  have hcr0_64 : (cref.setWidth 64).toNat < ar_a.length := by
    rw [bv32_setWidth64_toNat, har_a_len]; exact hcr0_lt
  refine wp_join_state1 (t := i32) (fun p : BitVec 32 × List (BitVec 32) => p.1)
    (fun ⟨hdr_g, ar_g⟩ m_g => ar_g.length = h2.arena_cap.toNat ∧
      (hdr_g &&& phGarb) = (hdr0 &&& phGarb) ∧ (hdr_g &&& phShrk) = (hdr0 &&& phShrk) ∧
      ar_g[cref.toNat]? = some hdr_g ∧ (∀ q, q ≠ cref.toNat → ar_g[q]? = ar_a[q]?) ∧
      (Eq (h2.At hp) ⋆ array (t := i32) h2.arena ar_g ⋆ array (t := i32) h2.flags vs2.flags ⋆ R)
        m_g) ?_ ?_
  · intro _ ⟨hdr_g, ar_g⟩ m_g h; rw [Blocks.get_here]; exact hJs (hdr_g, ar_g) m_g h
  · intro J_g hJ_g; by_cases hgl : nsz ≤ (hdr0 &&& 524287#32).toNat
    · have hgl_32 : (BitVec.ofNat 32 nsz).toNat ≤ (hdr0 &&& 524287#32).toNat := by
        rw [bv32_ofNat_toNat hnsz_lt32]; exact hgl
      have htb := otfs_glue_tighten_bits hdr0 nsz hnsz3 hgl
      let hg := (hdr0 &&& ~~~524287#32) ||| (BitVec.ofNat 32 nsz - 1#32)
      fsa { try simp only [bv32_setWidth64_toNat, show (1 : BitVec 32) = 1#32 from rfl] at *
            refine hJ_g (hg, ar_a.set cref.toNat hg) _ ⟨by simp [har_a_len], htb.1, htb.2,
              by rw [List.getElem?_set_self (by rw [har_a_len]; exact hcr0_lt)],
              fun q hq => by rw [List.getElem?_set_ne (Ne.symm hq)], by framecalc⟩ }
    · have hgl_32 : ¬ (BitVec.ofNat 32 nsz).toNat ≤ (hdr0 &&& 524287#32).toNat := by
        rw [bv32_ofNat_toNat hnsz_lt32]; exact hgl
      fsa { exact hJ_g (hdr0, ar_a) _ ⟨har_a_len, rfl, rfl, har_a_hdr, fun _ _ => rfl, hm_a⟩ }
private theorem otfs_hdr_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u nsz old_sz : Nat}
    {hp pArena : BitVec 64} {h h2 : FullHdr} {vs vs2 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {cref l0 uip : BitVec 32} {ar_cur : List (BitVec 32)} {origMap : List Nat}
    (ctx : OtfsTailCtx F0 F_cur cut idx_u old_sz h h2 vs vs2 cref l0 uip)
    (hnsz3 : 3 ≤ nsz) (hnsz_lt : nsz < old_sz)
    (hinv : OtfsShrinkInv h vs vs2.arena cref l0 uip old_sz 0 old_sz nsz ar_cur origMap)
    (hm : (Eq (h2.At hp) ⋆ array (t := i32) h2.arena ar_cur ⋆ array (t := i32) h2.flags vs2.flags ⋆
      R) m)
    (har_p : pArena = h2.arena) (cont : Expr Val Cont [.bool])
    (hcont : ∀ (fl3 ar3 : List (BitVec 32)) (m3 : Mem 64),
      let vs3 := { vs2 with flags := fl3, arena := ar3 }
      OtfsLargeOk h2 vs3 → DeduceCutCoreInvW F0 F_cur idx_u h2 vs3 →
      arenaClauseRefs h2 ar3 = arenaClauseRefs h2 vs2.arena → cref.toNat ∈ arenaClauseRefs h2 ar3 →
      arenaClauseSize ar3 cref.toNat = nsz → arenaClauseGarb ar3 cref.toNat = false →
      ar3[cref.toNat + 3]? = some l0 →
      (∀ l ∈ arenaClauseLits ar3 cref.toNat,
        l ≠ uip.toNat ∧ l ∈ arenaClauseLits vs.arena cref.toNat) →
      (ar3[cref.toNat + 4]?.getD 0#32).toNat < 2 * h2.cur_vars.toNat →
      (Eq (h2.At hp) ⋆ array (t := i32) h2.arena ar3 ⋆ array (t := i32) h2.flags fl3 ⋆ R) m3 →
      wp Γ Q X cont m3) :
    wp Γ Q X (otfsHdrShrinkAst hp pArena (cref.setWidth 64 + 3#64) cref
      (BitVec.ofNat 32 old_sz) (BitVec.ofNat 32 nsz) uip cont) m := by
  subst har_p; have hmv2 := otfs_hmv ctx.hpr2; have hac2 := otfs_hac ctx.hpr2
  have h2ac : h2.arena_cap.toNat = h.arena_cap.toNat := congrArg BitVec.toNat hac2
  have h2mv : h2.max_vars.toNat = h.max_vars.toNat := congrArg BitVec.toNat hmv2
  have hcv2 := otfs_hcv ctx.hpr2; have hac := ctx.hok.arena_cap_lt
  have har2_len := ctx.hok2.arena_len_arr; have hmv := ctx.hok.max_vars_lt
  unfold dimacsBound at hac hmv; have h3o := ctx.h3o; have h4_old := ctx.h4_old
  have huip_idx : ((uip >>> (1 : BitVec 32)).setWidth 64).toNat < vs2.flags.length := by
    rw [bv32_setWidth64_toNat, otfs_bv32_ushr1_toNat, ctx.hok2.flags_len, h2mv]
    have := ctx.hok.cur_vars_le; have := ctx.huip_bd; omega
  have hcr0_lt : (cref.setWidth 64).toNat < ar_cur.length := by
    rw [bv32_setWidth64_toNat, hinv.ar_len]; omega
  have hcr2_lt : (cref.setWidth 64 + 2#64).toNat < ar_cur.length := by
    rw [BitVec.toNat_add, bv32_setWidth64_toNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), hinv.ar_len]; omega
  have hcr1_lt : (cref.setWidth 64 + 1#64).toNat < ar_cur.length := by
    rw [BitVec.toNat_add, bv32_setWidth64_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), hinv.ar_len]; omega
  have hhdr_eq0 : ar_cur[(cref.setWidth 64).toNat]'hcr0_lt = arenaHdr vs2.arena cref.toNat := by
    unfold arenaHdr; rw [← Option.some_inj, ← List.getElem?_eq_getElem hcr0_lt,
      bv32_setWidth64_toNat, hinv.hout _ (Or.inl (by omega)),
      List.getElem?_eq_getElem (by rw [har2_len, hac2]; omega), Option.getD_some]
  have hhdr_eq0' : ar_cur[cref.toNat]'(by rw [hinv.ar_len]; omega) =
      arenaHdr vs2.arena cref.toNat := by simpa only [bv32_setWidth64_toNat] using hhdr_eq0
  let hdr0 := arenaHdr vs2.arena cref.toNat
  let ar_a := (ar_cur.set (cref.toNat + 2) (BitVec.ofNat 32 nsz)).set (cref.toNat + 1) 2#32
  have har_a_len : ar_a.length = h.arena_cap.toNat := by simp [ar_a, hinv.ar_len]
  have hmap_a : ∀ k < nsz,
      ar_a[cref.toNat + 3 + k]? = vs.arena[cref.toNat + 3 + origMap[k]?.getD 0]? := fun k hk => by
    dsimp only [ar_a]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hinv.hmap_eq k hk
  have hlits_a : ∀ k < nsz,
      (ar_a[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h2.cur_vars.toNat := by
    intro k hk; rw [hmap_a k hk, hcv2]
    have hkl : k < origMap.length := by rw [hinv.hlen_map]; exact hk
    rw [List.getElem?_eq_getElem hkl, Option.getD_some]
    exact ctx.hlits _ (hinv.hlt_map _ (List.getElem_mem hkl))
  have har_a_hdr : ar_a[cref.toNat]? = some hdr0 := by
    dsimp only [ar_a, hdr0]; unfold arenaHdr; rw [List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), hinv.hout _ (Or.inl (by omega)),
      List.getElem?_eq_getElem (by rw [har2_len, hac2]; omega), Option.getD_some]
  have har_a_sz : ar_a[cref.toNat + 2]? = some (BitVec.ofNat 32 nsz) := by
    dsimp only [ar_a]; rw [List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by rw [hinv.ar_len]; omega)]
  have har_a_pad : ∀ j, nsz ≤ j → j < old_sz - 1 →
      ar_a[cref.toNat + 3 + j]? = vs2.arena[cref.toNat + 3 + j]? := fun j _ _ => by
    dsimp only [ar_a]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      hinv.hout _ (Or.inr (by omega)), ctx.hvs2_ar, List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
  have hout_ar_a : ∀ q, q < cref.toNat ∨ cref.toNat + 3 + old_sz ≤ q → ar_a[q]? = vs2.arena[q]? :=
    fun q hq => by
      dsimp only [ar_a]; rw [List.getElem?_set_ne (by rcases hq with h1 | h1 <;> omega),
        List.getElem?_set_ne (by rcases hq with h1 | h1 <;> omega), hinv.hout q (hq.elim (fun h1 =>
        Or.inl (by omega)) (fun h1 => Or.inr (by omega))), ctx.hvs2_ar, List.getElem?_set_ne
        (by rcases hq with h1 | h1 <;> omega),
        List.getElem?_set_ne (by rcases hq with h1 | h1 <;> omega)]
  have hlast_old : ar_a[cref.toNat + 3 + old_sz - 1]? = vs2.arena[cref.toNat + 3 + old_sz - 1]? :=
    by dsimp only [ar_a]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      hinv.hout _ (Or.inr (by omega)), ctx.hvs2_ar, List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
  let JSt := BitVec 32 × List (BitVec 32) × List (BitVec 32); unfold otfsHdrShrinkAst otfsFlagsAst
  fs
    { try rw [hhdr_eq0] at *; try rw [hhdr_eq0'] at *
      have har_a_eq : ((ar_cur.set (cref.setWidth 64 + 2#64).toNat (BitVec.ofNat 32 nsz)).set
          (cref.setWidth 64 + 1#64).toNat 2#32) = ar_a := by
        dsimp only [ar_a]; rw [BitVec.toNat_add, BitVec.toNat_add, bv32_setWidth64_toNat,
          show (2#64 : BitVec 64).toNat = 2 from rfl, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [har_a_eq] at *
      refine wp_join_state (ts := [i32]) (fun p : JSt => (p.1, ())) (fun ⟨hdr_g, fl_g, ar_g⟩ m_g =>
        fl_g.length = h2.max_vars.toNat ∧ ar_g.length = h.arena_cap.toNat ∧
        (hdr_g &&& phGarb) = (hdr0 &&& phGarb) ∧ (hdr_g &&& phShrk) = (hdr0 &&& phShrk) ∧
        ar_g[cref.toNat]? = some hdr_g ∧ (∀ q, q ≠ cref.toNat → ar_g[q]? = ar_a[q]?) ∧
        (Eq (h2.At hp) ⋆ array (t := i32) h2.arena ar_g ⋆ array (t := i32) h2.flags fl_g ⋆ R) m_g)
        ?_ ?_
      · intro _ ⟨hdr_g, fl_g, ar_g⟩ m_g ⟨hfl_l, har_g_l, hgb_eq, hsh_eq, har0_eq, har_oth, hm_g⟩
        rw [Blocks.get_here]; exact otfs_shrk_bit_wp (by omega) rfl (hac2 ▸ har_g_l.symm)
          ctx.hvs2_ar (hac2 ▸ h3o) (by omega) hnsz_lt h4_old hgb_eq hsh_eq har0_eq har_oth
          har_a_sz har_a_pad hout_ar_a hlast_old hmap_a hm_g cont fun ar3 m3 har3_l ⟨_, hgb_f,
            hsh_f, hhdr3, hsz3, hpad3, hs3, hk3, hout3, hmap3⟩ hm3 =>
            let P := otfs_hdr_post ctx hnsz3 hnsz_lt hinv hfl_l (hac2 ▸ har3_l) hgb_f hsh_f hhdr3
              hsz3 hpad3 hs3 hk3 hout3 hmap3
            hcont fl_g ar3 m3 P.1 P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2.1
              P.2.2.2.2.2.2.2.1 P.2.2.2.2.2.2.2.2 hm3
      · intro Js hJs; by_cases hred : (hdr0 &&& 4194304#32) ≠ 0#32
        · fsa { exact otfs_glue_tighten_wp (hdr0 := hdr0) (by omega) (hac2 ▸ har_a_len)
                  (hac2 ▸ by omega) har_a_hdr hnsz3 (by omega) (by framecalc)
                  fun ⟨hdr_g, ar_g⟩ m_g ⟨har_l, hgb, hsh, h0, ho, hm_g⟩ =>
                  hJs (hdr_g, vs2.flags, ar_g) m_g
                    ⟨ctx.hok2.flags_len, hac2 ▸ har_l, hgb, hsh, h0, ho, hm_g⟩ }
        · fsa { exact otfs_flags_loop_wp (h := h2) (hdr0 := hdr0) (by rw [h2ac]; exact hac)
                  ctx.hok2.cur_vars_le (by rw [hac2]; exact har_a_len) (by rw [hac2]; exact h3o)
                  hnsz_lt hlits_a (by framecalc) (by simp_all [ctx.hok2.flags_len])
                  fun fl3 m' hfl3 hm' => hJs (hdr0, fl3, ar_a) m'
                    ⟨hfl3, har_a_len, rfl, rfl, har_a_hdr, fun _ _ => rfl, hm'⟩ } }

/-! ## 5. Swap `best_pos`, Watch-Stack Loop 4 & `otfs_cnt++` -/

private def otfsSwapBpAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (pArena cr3 : V i64) (best_pos : V i32) (cont : Expr V L rs) : Expr V L rs :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cont) Blocks.nil) fun Js =>
  eCmp32 .ne (Arg.var best_pos) (Arg.imm 1) fun p => Expr.jnz (Arg.var p)
    (e64 (OpCode.add i64) (Arg.var cr3) (Arg.imm 1) fun p0 => eArr4 pArena p0 fun p2 =>
     Expr.load i32 (Arg.var p2) fun ld_6 => e64 (OpCode.add i64) (Arg.var cr3) (Arg.imm 1) fun q0 =>
     eArr4 pArena q0 fun q2 => eIdxBase pArena cr3 best_pos fun p_46 =>
     Expr.load i32 (Arg.var p_46) fun ld_7 => Expr.store (Arg.var ld_7) (Arg.var q2)
       (eIdxBase pArena cr3 best_pos fun r3 => Expr.store (Arg.var ld_6) (Arg.var r3)
         (Expr.jump Js.fst ())))
    (Expr.jump Js.fst ())
private theorem otfs_swap_bp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {h : FullHdr} {pArena : BitVec 64}
    {vs3 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {cref : BitVec 32} {bp : Nat}
    (hok3 : OtfsLargeOk h vs3) (hw3 : DeduceCutCoreInvW F0 F_cur cut h vs3)
    (hcref3 : cref.toNat ∈ arenaClauseRefs h vs3.arena)
    (hng3 : arenaClauseGarb vs3.arena cref.toNat = false) (hbp_ge1 : 1 ≤ bp)
    (hbp_lt : bp < arenaClauseSize vs3.arena cref.toNat)
    (hm : (array (t := i32) h.arena vs3.arena ⋆ R) m) (har_p : pArena = h.arena)
    (cont : Expr Val Cont [.bool])
    (hcont : ∀ (ar4 : List (BitVec 32)) (m' : Mem 64), let vs4 := { vs3 with arena := ar4 }
      OtfsLargeOk h vs4 → DeduceCutCoreInvW F0 F_cur cut h vs4 →
      arenaClauseRefs h ar4 = arenaClauseRefs h vs3.arena →
      arenaClauseGarb ar4 cref.toNat = false →
      (arenaClauseLits ar4 cref.toNat).Perm (arenaClauseLits vs3.arena cref.toNat) →
      (array (t := i32) h.arena ar4 ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (otfsSwapBpAst pArena (cref.setWidth 64 + 3#64) (BitVec.ofNat 32 bp) cont) m := by
  subst har_p; have hac := hok3.arena_cap_lt; have har_len := hok3.arena_len_arr
  have hal := hok3.arena_len_le; have hmv := hok3.max_vars_lt; unfold dimacsBound at hac hmv
  have hwf := hw3.arena.refs_wf cref.toNat hcref3
  have h3_lt_cap : cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ h.arena_cap.toNat := by
    omega
  have hbp_32 : (BitVec.ofNat 32 bp).toNat = bp := bv32_ofNat_toNat (by omega)
  unfold otfsSwapBpAst; refine wp_join_state0 (fun ar4 m' => let vs4 := { vs3 with arena := ar4 }
      OtfsLargeOk h vs4 ∧ DeduceCutCoreInvW F0 F_cur cut h vs4 ∧
      arenaClauseRefs h ar4 = arenaClauseRefs h vs3.arena ∧ arenaClauseGarb ar4 cref.toNat = false ∧
      (arenaClauseLits ar4 cref.toNat).Perm (arenaClauseLits vs3.arena cref.toNat) ∧
      (array (t := i32) h.arena ar4 ⋆ R) m') ?_ ?_
  · intro _ ar4 m' ⟨hok4, hw4, hr4, hg4, hp4, hm'⟩
    rw [Blocks.get_here]; fs { exact hcont ar4 m' hok4 hw4 hr4 hg4 hp4 hm' }
  · intro J hJ; by_cases hbp_ne1 : bp ≠ 1
    · have hbp_gt : 1 < bp := by omega
      have hcr4_64 := otfs_bv_idx3_64 cref 1 (by omega) (by decide)
      have hcr4_bd : (cref.setWidth 64 + 3#64 + (1#32 : BitVec 32).setWidth 64).toNat <
          vs3.arena.length := by rw [hcr4_64, har_len]; omega
      have hcr4_64' : (cref.setWidth 64 + 3#64 + 1#64).toNat = cref.toNat + 4 := by
        rw [show (1#64 : BitVec 64) = (1#32 : BitVec 32).setWidth 64 from rfl]; exact hcr4_64
      have hcr4_bd' : (cref.setWidth 64 + 3#64 + 1#64).toNat < vs3.arena.length := by
        rw [hcr4_64', har_len]; omega
      have hbp_64 := otfs_bv_idx3_64 cref bp (by omega) (by omega)
      have hbp_bd : (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 bp).setWidth 64).toNat <
          vs3.arena.length := by rw [hbp_64, har_len]; omega
      obtain ⟨hw4, hok4, hr4, _, hg4, hp4, _⟩ := otfs_cut_swap1 hok3 hw3 hcref3 hng3 hbp_gt hbp_lt
      let ar4 := (vs3.arena.set (cref.toNat + 4) (vs3.arena[cref.toNat + 3 + bp]?.getD 0#32)).set
        (cref.toNat + 3 + bp) (vs3.arena[cref.toNat + 4]?.getD 0#32)
      have hbp_val : vs3.arena[(cref.setWidth 64 + 3#64 +
          (BitVec.ofNat 32 bp).setWidth 64).toNat]'hbp_bd =
          vs3.arena[cref.toNat + 3 + bp]?.getD 0#32 := by
        rw [← Option.some_inj, ← List.getElem?_eq_getElem hbp_bd, hbp_64,
          List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some]
      have h1_val : vs3.arena[(cref.setWidth 64 + 3#64 + 1#64).toNat]'hcr4_bd' =
          vs3.arena[cref.toNat + 4]?.getD 0#32 := by
        rw [← Option.some_inj, ← List.getElem?_eq_getElem hcr4_bd', hcr4_64',
          List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some]
      fsa
        { simp only [hcr4_64', hbp_64] at *
          exact hJ ar4 _ ⟨hok4, hw4, hr4, hg4, hp4, by framecalc⟩ }
    · fsa { exact hJ vs3.arena m ⟨hok3, hw3, rfl, hng3, List.Perm.refl _, hm⟩ }
private def otfsLoop4Ast {V : Ty → Type} {L : List Ty → Type}
    (hdr pArena cr3 : V i64) (l0 cref : V i32) : Expr V L [.bool] :=
  e64 (OpCode.add i64) (Arg.var cr3) (Arg.imm 1) fun p_44 => eArr4 pArena p_44 fun p_46 =>
  Expr.load i32 (Arg.var p_46) fun ld_l1 => eFld hdr 104 fun ld_6 => eFld hdr 120 fun ld_7 =>
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => eFld hdr 960 fun ld_cnt =>
    e64 (OpCode.add i64) (Arg.var ld_cnt) (Arg.imm 1) fun p_51 => e64 (OpCode.add i64)
      (Arg.var hdr) (Arg.imm 960) fun p_c => Expr.store (Arg.var p_51) (Arg.var p_c)
        (Expr.ret (Arg.imm true, ()))) Blocks.nil) fun Js_cnt =>
  e32 (OpCode.and i32) (Arg.var cref) (Arg.imm 2147483648) fun p_49 => eCmp32 .eq (Arg.var p_49)
    (Arg.imm 0) fun p_50 => Expr.jnz (Arg.var p_50)
      (eZext (Arg.var l0) fun p_51 =>
       Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_52 =>
       e64 (OpCode.shl i64) (Arg.var p_51) (Arg.var p_52.fst) fun p_53 => eArr4 ld_6 p_53
       fun p_55 => Expr.load i32 (Arg.var p_55) fun ld_8 => eZext (Arg.var ld_8) fun p_56 =>
       eZext (Arg.var l0) fun p_57 =>
       Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_58 =>
       e64 (OpCode.shl i64) (Arg.var p_57) (Arg.var p_58.fst) fun p_59 => e64 (OpCode.add i64)
         (Arg.var p_59) (Arg.imm 1) fun p_60 => eArr4 ld_6 p_60 fun p_62 => Expr.load i32
         (Arg.var p_62) fun ld_9 => eZext (Arg.var ld_9) fun p_63 => Expr.group (sig := [[]])
         (fun _ => Blocks.cons (fun _ => Expr.jump Js_cnt.fst ()) Blocks.nil) fun Js_out =>
       eCmp64 .uge (Arg.var p_63) (Arg.imm 2) fun p_64 => Expr.jnz (Arg.var p_64)
         (e64 (OpCode.add i64) (Arg.var p_56) (Arg.var p_63) fun p_65 => e64 (OpCode.add i64)
            (Arg.var p_56) (Arg.imm 2) fun p_66 => Expr.group (sig := [[i64]])
            (fun _ => Blocks.cons (fun _ => Expr.jump Js_out.fst ()) Blocks.nil) fun Js_done =>
          Expr.group (sig := [[i64]]) (fun Js_1 => Blocks.cons (fun p_67 =>
            eCmp64 .uge (Arg.var p_67.fst) (Arg.var p_66) fun p_68 => Expr.jnz (Arg.var p_68)
              (e64 (OpCode.sub i64) (Arg.var p_67.fst) (Arg.imm 1) fun p_69 => eArr4 ld_7 p_69
               fun p_71 => Expr.load i32 (Arg.var p_71) fun ld_10 => eCmp32 .eq (Arg.var ld_10)
                 (Arg.var cref) fun p_eq => Expr.jnz (Arg.var p_eq)
                 (e64 (OpCode.sub i64) (Arg.var p_67.fst) (Arg.imm 2) fun px => eArr4 ld_7 px
                    fun pz => e32 (OpCode.and i32) (Arg.var ld_l1) (Arg.imm 2147483647) fun p_72 =>
                  Expr.store (Arg.var p_72) (Arg.var pz) (Expr.jump Js_done.fst (Arg.var p_67.fst,
                    ()))) (e64 (OpCode.sub i64) (Arg.var p_67.fst) (Arg.imm 2) fun pn =>
                    e32 (OpCode.lshr i32) (Arg.var ld_10) (Arg.imm 31) fun p_72 =>
                    eZext (Arg.var p_72) fun p_73 => e64 (OpCode.add i64) (Arg.var pn)
                      (Arg.var p_73) fun p_nxt => Expr.jump Js_1.fst (Arg.var p_nxt, ())))
              (Expr.jump Js_done.fst (Arg.var p_67.fst, ()))) Blocks.nil)
          fun Js_1 => Expr.jump Js_1.fst (Arg.var p_65, ())) (Expr.jump Js_out.fst ()))
      (Expr.jump Js_cnt.fst ())
private theorem otfs_cnt_step_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {hp : BitVec 64} {h4 : FullHdr}
    {vs4 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {wstk' : List (BitVec 32)}
    (hok4 : OtfsLargeOk h4 vs4) (hw4 : DeduceCutCoreInvW F0 F_cur cut h4 vs4)
    (hwsl : wstk'.length = h4.wcap.toNat)
    (hmw' : SparseWatchesInv F_cur h4 vs4.arena vs4.watch_vec wstk')
    (hm' : (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs { vs4 with watch_stk := wstk' } ⋆ R) m)
    (hPost : ∀ (h5 : FullHdr) (wstk1 : List (BitVec 32)) (m' : Mem 64),
      let vs5 := { vs4 with watch_stk := wstk1 }
      OtfsLargeHdrPres h4 h5 → OtfsLargeOk h5 vs5 → DeduceCutCoreInvW F0 F_cur cut h5 vs5 →
      (Eq (h5.At hp) ⋆ ArrSet h5 otfsLargeArrs vs5 ⋆ R) m' → Q (true, ()) m') :
    wp Γ Q X (eFld hp 960 fun ld_cnt => e64 (OpCode.add i64) (Arg.var ld_cnt) (Arg.imm 1)
      fun p_51 => e64 (OpCode.add i64) (Arg.var hp) (Arg.imm 960) fun p_c =>
      Expr.store (Arg.var p_51) (Arg.var p_c) (Expr.ret (Arg.imm true, ()))) m := by
  let h5 := h4.set_otfs_cnt (h4.otfs_cnt + 1#64)
  have hpr5 := otfsLargeHdr_set_otfs_cnt h4 (h4.otfs_cnt + 1#64)
  have hok5 := otfsLargeOk_with (vs' := { vs4 with watch_stk := wstk' }) hok4 hpr5 hok4.wlen_le
    hok4.arena_len_arr hok4.level_len hok4.flags_len hok4.watch_vec_len
    (by rw [show h5.wcap = h4.wcap by cases h4; rfl]; exact hwsl) hok4.wsort_len
  have hcv5 := otfs_hcv hpr5; have hal5 := otfs_hal hpr5
  have hmw5 : SparseWatchesInv F_cur h5 vs4.arena vs4.watch_vec wstk' :=
    ⟨fun l hl => hmw'.bounds l (hcv5 ▸ hl), fun l hl => hmw'.pos_off l (hcv5 ▸ hl),
     fun l1 l2 h1 h2 => hmw'.disjoint l1 l2 (hcv5 ▸ h1) (hcv5 ▸ h2),
     fun l hl => hmw'.no_sentinel l (hcv5 ▸ hl), fun l hl => sparseWatchSliceOk_mono
       (hcv5 ▸ Nat.le_refl _) (fun r hr => by unfold arenaClauseRefs at hr ⊢; rwa [hal5])
       (fun _ _ _ => rfl) (hmw'.slices l (hcv5 ▸ hl))⟩
  have hw5 := otfs_cutCore_watches (wso' := vs4.wsort) hw4 hpr5 hmw5
  rw [arrSet_unpack_otfsLarge] at hm'
  fs { refine hPost h5 wstk' _ hpr5 hok5 hw5 ?_; dsimp only [h5]
       rw [← ArrSet.congr_hdr hpr5.cfg (as := otfsLargeArrs)
         (vs := { vs4 with watch_stk := wstk' }), arrSet_unpack_otfsLarge]; framecalc }
private theorem otfs_watch_loop4_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut off0 sz0 : Nat} {hp : BitVec 64} {h4 : FullHdr}
    {vs4 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {cref l0 ld_l1 : BitVec 32} {J_out : Cont []}
    (hok4 : OtfsLargeOk h4 vs4) (hw4 : DeduceCutCoreInvW F0 F_cur cut h4 vs4)
    (hcref4 : cref.toNat ∈ arenaClauseRefs h4 vs4.arena) (hl0 : l0.toNat < 2 * h4.cur_vars.toNat)
    (hoff0 : off0 = watchOff vs4.watch_vec l0.toNat) (hsz0 : sz0 = watchSize vs4.watch_vec l0.toNat)
    (hsz2 : 2 ≤ sz0) (hm : (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs vs4 ⋆ R) m)
    (hJ_out : ∀ (wstk' : List (BitVec 32)) (m' : Mem 64), wstk'.length = h4.wcap.toNat →
      SparseWatchesInv F_cur h4 vs4.arena vs4.watch_vec wstk' →
      (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs { vs4 with watch_stk := wstk' } ⋆ R) m' →
      J_out () m') :
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun _ => Expr.jump J_out ())
        Blocks.nil) fun Js_done => Expr.group (sig := [[i64]]) (fun Js_1 => Blocks.cons (fun p_67 =>
        eCmp64 .uge (Arg.var p_67.fst) (Arg.var (BitVec.ofNat 64 (off0 + 2))) fun p_68 =>
        Expr.jnz (Arg.var p_68) (e64 (OpCode.sub i64) (Arg.var p_67.fst) (Arg.imm 1) fun p_69 =>
          eArr4 h4.watch_stk p_69 fun p_71 => Expr.load i32 (Arg.var p_71) fun ld_10 =>
          eCmp32 .eq (Arg.var ld_10) (Arg.var cref) fun p_eq => Expr.jnz (Arg.var p_eq)
            (e64 (OpCode.sub i64) (Arg.var p_67.fst) (Arg.imm 2) fun px => eArr4 h4.watch_stk px
               fun pz => e32 (OpCode.and i32) (Arg.var ld_l1) (Arg.imm 2147483647) fun p_72 =>
             Expr.store (Arg.var p_72) (Arg.var pz) (Expr.jump Js_done.fst (Arg.var p_67.fst, ())))
            (e64 (OpCode.sub i64) (Arg.var p_67.fst) (Arg.imm 2) fun pn => e32 (OpCode.lshr i32)
               (Arg.var ld_10) (Arg.imm 31) fun p_72 => eZext (Arg.var p_72) fun p_73 =>
             e64 (OpCode.add i64) (Arg.var pn) (Arg.var p_73) fun p_nxt =>
             Expr.jump Js_1.fst (Arg.var p_nxt, ())))
          (Expr.jump Js_done.fst (Arg.var p_67.fst, ()))) Blocks.nil)
      fun Js_1 => Expr.jump Js_1.fst (Arg.var (BitVec.ofNat 64 (off0 + sz0)), ())) m := by
  subst hoff0; subst hsz0; have hws_len := hok4.watch_stk_len; have hwl_le := hok4.wlen_le
  have hwc := hok4.wcap_lt; have hac := hok4.arena_cap_lt; unfold dimacsBound at hwc hac
  have hwf := hw4.arena.refs_wf cref.toNat hcref4; have hal := hok4.arena_len_le
  have hbd_end := hw4.watches.bounds l0.toNat hl0
  let off0 := watchOff vs4.watch_vec l0.toNat; let sz0 := watchSize vs4.watch_vec l0.toNat
  have hend64 : (BitVec.ofNat 64 (off0 + sz0)).toNat = off0 + sz0 :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  have hoff2_64 : (BitVec.ofNat 64 (off0 + 2)).toNat = off0 + 2 :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  let Inv4 : Nat → Mem 64 → Prop := fun p_nat ml => ml = m ∧ off0 ≤ p_nat ∧ p_nat ≤ off0 + sz0 ∧
    SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat off0 (p_nat - off0) ∧
    SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat p_nat (off0 + sz0 - p_nat)
  refine wp_while_break_state (fun p : BitVec 64 => (p, ())) (fun (_ : BitVec 64) m' => ∃ wstk',
      wstk'.length = h4.wcap.toNat ∧ SparseWatchesInv F_cur h4 vs4.arena vs4.watch_vec wstk' ∧
      (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs { vs4 with watch_stk := wstk' } ⋆ R) m')
    (fun p_nat => (BitVec.ofNat 64 p_nat, ())) (fun p_nat => p_nat - off0) Inv4 ?_ ?_ ?_
  · intro _ _ m' ⟨wstk', h1, h2, h3⟩; rw [Blocks.get_here]; fs { exact hJ_out wstk' m' h1 h2 h3 }
  · intro B L p_nat ml hB ihL ⟨hm1, hp_lo, hp_hi, hpre, hsuf⟩; subst ml
    have hp_64 : (BitVec.ofNat 64 p_nat).toNat = p_nat := Nat.mod_eq_of_lt (by omega)
    rw [Blocks.get_here]; by_cases hp_ge2 : off0 + 2 ≤ p_nat
    · rw [arrSet_unpack_otfsLarge] at hm
      have hp1_eq : (BitVec.ofNat 64 p_nat - (1 : BitVec 64)).toNat = p_nat - 1 := by
        rw [otfs_bv64_sub1_toNat (p := BitVec.ofNat 64 p_nat) (by omega), hp_64]
      have hp1_lt : (BitVec.ofNat 64 p_nat - (1 : BitVec 64)).toNat < vs4.watch_stk.length := by
        rw [hp1_eq, hws_len]; omega
      have hm_p1 : vs4.watch_stk[(BitVec.ofNat 64 p_nat - (1 : BitVec 64)).toNat]'hp1_lt =
          vs4.watch_stk[p_nat - 1]?.getD 0#32 := by
        rw [getElem_eq_of_idx hp1_eq (hj := (by rw [hws_len]; omega)),
          List.getElem?_eq_getElem (by rw [hws_len]; omega), Option.getD_some]
      have hp_off1 : off0 + (p_nat - off0) - 1 = p_nat - 1 := by omega
      have hp_off2 : off0 + (p_nat - off0) - 2 = p_nat - 2 := by omega
      by_cases hw_hit : vs4.watch_stk[(BitVec.ofNat 64 p_nat - (1 : BitVec 64)).toNat]'hp1_lt = cref
      · have hcr_ws : vs4.watch_stk[p_nat - 1]? = some cref := by
          rw [List.getElem?_eq_getElem (by rw [hws_len]; omega), ← hw_hit, hm_p1,
            List.getElem?_eq_getElem (by rw [hws_len]; omega), Option.getD_some]
        rcases otfs_watchSlice_split_last hpre (by omega) with
          ⟨w0, hw0, hflag, _, _, _, _⟩ | ⟨_, _, cr', _, hcr', _, _, _, _⟩
        · rw [hp_off1, hcr_ws] at hw0; rw [← Option.some.inj hw0] at hflag
          exact absurd ((bv32_lt_highbit_iff cref).mp (by omega)) hflag
        · rw [hp_off1, hcr_ws] at hcr'; cases Option.some.inj hcr'
          have hp2_64 : (BitVec.ofNat 64 p_nat - (2 : BitVec 64)).toNat = p_nat - 2 := by
            rw [otfs_bv64_sub2_toNat (p := BitVec.ofNat 64 p_nat) (by omega), hp_64]
          obtain ⟨hws', hmw'⟩ := otfs_loop4_hit_watches hwl_le hws_len hw4.watches hl0 hp_ge2 hp_hi
            (by rwa [show p_nat - 2 - off0 = p_nat - off0 - 2 by omega]) hsuf hcr_ws
            (bv32_and_litmask_pwBin ld_l1) (by omega) hcref4
          fsa { have hws'' : (vs4.watch_stk.set (BitVec.ofNat 64 p_nat - (2 : BitVec 64)).toNat
                    (ld_l1 &&& 2147483647#32)).length = h4.wcap.toNat := by simp [hws_len]
                refine ⟨_, hws'', hp2_64 ▸ hmw', ?_⟩; rw [arrSet_unpack_otfsLarge]; framecalc }
      · have hw_ne : vs4.watch_stk[p_nat - 1]?.getD 0#32 ≠ cref := by rwa [← hm_p1]
        let w' := vs4.watch_stk[p_nat - 1]'(by rw [hws_len]; omega)
        have hw_eq' : w' = vs4.watch_stk[(BitVec.ofNat 64 p_nat - (1 : BitVec 64)).toNat]'hp1_lt :=
          (getElem_eq_of_idx hp1_eq).symm
        have hsh_cases := otfs_bv32_lshr31_nat_cases w'
        have hstep_nat : (BitVec.ofNat 64 p_nat - (2 : BitVec 64)).toNat +
            ((w' >>> (31 : BitVec 32)).setWidth 64).toNat =
            p_nat - 2 + (w' >>> (31 : BitVec 32)).toNat := by
          rw [otfs_bv64_sub2_toNat (p := BitVec.ofNat 64 p_nat) (by omega), hp_64,
            bv32_setWidth64_toNat]
        rcases otfs_watchSlice_split_last hpre (by omega) with
          ⟨w0, hw0, hflag, hne, hl_lt, hent, hpre1⟩ |
          ⟨_, w0, cr', hw0, hcr', hflag, hcr'_lt, hcr'_ref, hpre2⟩
        · rw [hp_off1] at hw0; have hw_eq : w' = w0 := by rw [hw_eq', hm_p1, hw0, Option.getD_some]
          have hpn : p_nat - 2 + (w' >>> (31 : BitVec 32)).toNat = p_nat - 1 := by
            rw [hsh_cases.2 (hw_eq ▸ hflag)]; omega
          have hsuf1 : SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat (p_nat - 1)
              (off0 + sz0 - (p_nat - 1)) := by
            rw [show off0 + sz0 - (p_nat - 1) = (off0 + sz0 - p_nat) + 1 by omega]
            refine .bin hw0 hflag hne hl_lt hent (by rwa [show p_nat - 1 + 1 = p_nat by omega])
          sym => fsteps_nogrp; all_goals ftactic => (first
            | (exfalso; first | omega | (simp_all; done))
            | (dsimp only [w'] at hstep_nat hpn; erw [hstep_nat, hpn]; omega)
            | (dsimp only [w'] at hstep_nat hpn; erw [hstep_nat, hpn]; exact ⟨rfl, by omega,
                 by omega, by rwa [show p_nat - 1 - off0 = p_nat - off0 - 1 by omega], hsuf1⟩))
        · rw [hp_off1] at hcr'; rw [hp_off2] at hw0
          have hw_eq : w' = cr' := by rw [hw_eq', hm_p1, hcr', Option.getD_some]
          have hpn : p_nat - 2 + (w' >>> (31 : BitVec 32)).toNat = p_nat - 2 := by
            rw [hsh_cases.1 ((bv32_lt_highbit_iff w').mp (hw_eq ▸ hcr'_lt))]; omega
          have hsuf2 : SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat (p_nat - 2)
              (off0 + sz0 - (p_nat - 2)) := by
            rw [show off0 + sz0 - (p_nat - 2) = (off0 + sz0 - p_nat) + 2 by omega]
            refine .large hw0 (by rwa [show p_nat - 2 + 1 = p_nat - 1 by omega]) hflag
              hcr'_lt hcr'_ref (by rwa [show p_nat - 2 + 2 = p_nat by omega])
          sym => fsteps_nogrp; all_goals ftactic => (first
            | (exfalso; first | omega | (simp_all; done))
            | (dsimp only [w'] at hstep_nat hpn; erw [hstep_nat, hpn]; omega)
            | (dsimp only [w'] at hstep_nat hpn; erw [hstep_nat, hpn]; exact ⟨rfl, by omega,
                 by omega, by rwa [show p_nat - 2 - off0 = p_nat - off0 - 2 by omega], hsuf2⟩))
    · fsa { exact ⟨vs4.watch_stk, hws_len, hw4.watches, hm⟩ }
  · intro B L hB hL; have hpre0 : SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat off0
        (off0 + sz0 - off0) := Nat.add_sub_cancel_left _ _ ▸ hw4.watches.slices l0.toNat hl0
    have hsuf0 : SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat (off0 + sz0)
        (off0 + sz0 - (off0 + sz0)) := by rw [Nat.sub_self]; exact .empty
    fs { exact ⟨rfl, by omega, Nat.le_refl _, hpre0, hsuf0⟩ }
private theorem otfs_loop4_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {hp pArena : BitVec 64} {h4 : FullHdr}
    {vs4 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {cref l0 : BitVec 32}
    (hok4 : OtfsLargeOk h4 vs4) (hw4 : DeduceCutCoreInvW F0 F_cur cut h4 vs4)
    (hcref4 : cref.toNat ∈ arenaClauseRefs h4 vs4.arena)
    (_hng4 : arenaClauseGarb vs4.arena cref.toNat = false) (hl0 : l0.toNat < 2 * h4.cur_vars.toNat)
    (hm : (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs vs4 ⋆ R) m) (har_p : pArena = h4.arena)
    (hPost : ∀ (h5 : FullHdr) (wstk' : List (BitVec 32)) (m' : Mem 64),
      let vs5 := { vs4 with watch_stk := wstk' }
      OtfsLargeHdrPres h4 h5 → OtfsLargeOk h5 vs5 → DeduceCutCoreInvW F0 F_cur cut h5 vs5 →
      (Eq (h5.At hp) ⋆ ArrSet h5 otfsLargeArrs vs5 ⋆ R) m' → Q (true, ()) m') :
    wp Γ Q X (otfsLoop4Ast hp pArena (cref.setWidth 64 + 3#64) l0 cref) m := by
  subst har_p; have hac := hok4.arena_cap_lt; have har_len := hok4.arena_len_arr
  have hal := hok4.arena_len_le; have hwv_len := hok4.watch_vec_len
  have hws_len := hok4.watch_stk_len; have hcv_le := hok4.cur_vars_le; have hwc := hok4.wcap_lt
  have hmv := hok4.max_vars_lt; unfold dimacsBound at hac hmv hwc
  have hwf := hw4.arena.refs_wf cref.toNat hcref4
  have hcr4_64 := otfs_bv_idx3_64 cref 1 (by omega) (by decide)
  have hcr4_bd : (cref.setWidth 64 + 3#64 + 1#64).toNat < vs4.arena.length := by
    rw [show (1#64 : BitVec 64) = (1#32 : BitVec 32).setWidth 64 from rfl, hcr4_64, har_len]; omega
  rw [arrSet_unpack_otfsLarge] at hm; unfold otfsLoop4Ast
  fs
    { refine wp_join_state0 (α := List (BitVec 32)) (fun wstk' m' => wstk'.length = h4.wcap.toNat ∧
        SparseWatchesInv F_cur h4 vs4.arena vs4.watch_vec wstk' ∧
        (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs { vs4 with watch_stk := wstk' } ⋆ R) m') ?_ ?_
      · intro _ wstk' m' ⟨hwsl, hmw', hm'⟩
        rw [Blocks.get_here]; exact otfs_cnt_step_wp hok4 hw4 hwsl hmw' hm' hPost
      · intro J_cnt hJ_cnt
        have hm_pack : (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs vs4 ⋆ R) m := by
          rw [arrSet_unpack_otfsLarge]; exact hm
        by_cases hcr_msb : (cref &&& 2147483648#32) = 0#32
        · have h2l_lt : (l0.setWidth 64 <<< (1 : BitVec 64)).toNat < vs4.watch_vec.length := by
            rw [otfs_bv64_zext_shl1 (by omega), hwv_len]; omega
          have h2l1_lt : (l0.setWidth 64 <<< (1 : BitVec 64) + 1#64).toNat <
              vs4.watch_vec.length := by
            rw [show (1#64 : BitVec 64) = 1 from rfl, otfs_bv64_zext_shl1_add1 (by omega), hwv_len]
            omega
          let off0 := watchOff vs4.watch_vec l0.toNat; let sz0 := watchSize vs4.watch_vec l0.toNat
          have h2l_bd : 2 * l0.toNat < vs4.watch_vec.length := by rw [hwv_len]; omega
          have h2l1_bd : 2 * l0.toNat + 1 < vs4.watch_vec.length := by rw [hwv_len]; omega
          have hoff_eq : vs4.watch_vec[2 * l0.toNat]?.getD 0#32 = vs4.watch_vec[2 * l0.toNat]'h2l_bd
            := by rw [List.getElem?_eq_getElem h2l_bd, Option.getD_some]
          have hsz_eq : vs4.watch_vec[2 * l0.toNat + 1]?.getD 0#32 =
              vs4.watch_vec[2 * l0.toNat + 1]'h2l1_bd := by
            rw [List.getElem?_eq_getElem h2l1_bd, Option.getD_some]
          have hbd_end := hw4.watches.bounds l0.toNat hl0; have hwl_le := hok4.wlen_le
          have hoff64 : (vs4.watch_vec[2 * l0.toNat]'h2l_bd).setWidth 64 = BitVec.ofNat 64 off0 :=
            otfs_zext64_ofNat (by unfold off0 watchOff; rw [hoff_eq])
          have hsz64 : (vs4.watch_vec[2 * l0.toNat + 1]'h2l1_bd).setWidth 64 =
              BitVec.ofNat 64 sz0 := otfs_zext64_ofNat (by unfold sz0 watchSize; rw [hsz_eq])
          have hsz_mod : (vs4.watch_vec[2 * l0.toNat + 1]'h2l1_bd).toNat % 2 ^ 64 = sz0 := by
            rw [Nat.mod_eq_of_lt (Nat.lt_trans (vs4.watch_vec[2 * l0.toNat + 1]'h2l1_bd).isLt
              (by decide))]; unfold sz0 watchSize; rw [hsz_eq]
          fsa
            { refine wp_join_state0 (α := List (BitVec 32)) (fun wstk' m' => wstk'.length =
                h4.wcap.toNat ∧ SparseWatchesInv F_cur h4 vs4.arena vs4.watch_vec wstk' ∧
                (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs { vs4 with watch_stk := wstk' } ⋆ R) m')
                ?_ ?_
              · intro _ wstk' m' h; rw [Blocks.get_here]; exact hJ_cnt wstk' m' h
              · intro J_out hJ_out; by_cases hsz2 : 2 ≤ sz0
                · have hend64 := otfs_bv64_add_nat off0 sz0 (by omega)
                  have hoff2_64 : BitVec.ofNat 64 off0 + (2 : BitVec 64) =
                      BitVec.ofNat 64 (off0 + 2) := otfs_bv64_add_nat off0 2 (by omega)
                  sym => fsteps_nogrp; all_goals ftactic => (first
                    | (exfalso; simp only [hsz_mod, show (2 : BitVec 64).toNat = 2 from rfl] at *
                       omega)
                    | (rw [hoff64, hsz64, hend64, hoff2_64]
                       exact otfs_watch_loop4_wp hok4 hw4 hcref4 hl0 rfl rfl hsz2 hm_pack
                         fun wstk' m' h1 h2 h3 => hJ_out wstk' m' ⟨h1, h2, h3⟩))
                · sym => fsteps_nogrp; all_goals ftactic => (first
                    | (exfalso; simp only [hsz_mod, show (2 : BitVec 64).toNat = 2 from rfl] at *
                       omega)
                    | exact hJ_out vs4.watch_stk m ⟨hws_len, hw4.watches, hm_pack⟩) }
        · fsa { exact hJ_cnt vs4.watch_stk m ⟨hws_len, hw4.watches, hm_pack⟩ } }
/-! ## 6. Tail Composition & Full `kissat_large_on_the_fly_strengthen_wp` -/
private def otfsShrinkTailAst (hp pArena pLevel : BitVec 64) (cref l0 uip : BitVec 32)
    (old_sz : Nat) : Expr Val Cont [.bool] :=
  otfsLoop2Ast pArena pLevel (cref.setWidth 64 + 3#64) (BitVec.ofNat 32 old_sz) fun p =>
    otfsHdrShrinkAst hp pArena (cref.setWidth 64 + 3#64) cref (BitVec.ofNat 32 old_sz) p.snd.fst uip
      (otfsSwapBpAst pArena (cref.setWidth 64 + 3#64) p.snd.snd.fst
        (otfsLoop4Ast hp pArena (cref.setWidth 64 + 3#64) l0 cref))
private theorem otfs_shrink_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u old_sz : Nat} {hp pArena pLevel : BitVec 64}
    {h h2 : FullHdr} {vs vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64} {cref l0 uip : BitVec 32}
    (ctx : OtfsTailCtx F0 F_cur cut idx_u old_sz h h2 vs vs2 cref l0 uip)
    (hact_ge : 3 ≤ 1 + otfsActCnt vs.level vs.arena cref.toNat old_sz)
    (hs01 : (l0 = vs.arena[cref.toNat + 3]?.getD 0#32 ∧ vs.arena[cref.toNat + 4]?.getD 0#32 = uip) ∨
      (l0 = vs.arena[cref.toNat + 4]?.getD 0#32 ∧ vs.arena[cref.toNat + 3]?.getD 0#32 = uip))
    (hl0_lt : l0.toNat < 2 * h.cur_vars.toNat) (har_p : pArena = h2.arena)
    (hlv_p : pLevel = h2.level) (hm2 : (Eq (h2.At hp) ⋆ ArrSet h2 otfsLargeArrs vs2 ⋆ R) m2)
    (hPost : ∀ (h5 : FullHdr) (fl3 ar4 wstk5 : List (BitVec 32)) (m5 : Mem 64),
      let vs5 := { vs2 with flags := fl3, arena := ar4, watch_stk := wstk5 }
      OtfsLargeHdrPres h2 h5 → OtfsLargeOk h5 vs5 → DeduceCutCoreInvW F0 F_cur idx_u h5 vs5 →
      arenaClauseRefs h5 ar4 = arenaClauseRefs h vs.arena → cref.toNat ∈ arenaClauseRefs h5 ar4 →
      arenaClauseGarb ar4 cref.toNat = false → (∀ l ∈ arenaClauseLits ar4 cref.toNat,
        l ≠ uip.toNat ∧ l ∈ arenaClauseLits vs.arena cref.toNat) →
      (Eq (h5.At hp) ⋆ ArrSet h5 otfsLargeArrs vs5 ⋆ R) m5 → Q (true, ()) m5) :
    wp Γ Q X (otfsShrinkTailAst hp pArena pLevel cref l0 uip old_sz) m2 := by
  subst har_p; subst hlv_p; rw [arrSet_unpack_otfsLarge] at hm2; unfold otfsShrinkTailAst
  refine otfs_loop2_wp (h2 := h2) (pArena := h2.arena) (pLevel := h2.level) (m := m2)
    ctx.hok ctx.h3o ctx.h4_old hs01 ctx.hvs2_ar ctx.hlits (by rw [← ctx.hvs2_lvl]; framecalc)
    rfl rfl _ fun _ nsz bp _ ar_cur origMap m3 hinv hnsz_lt _ hbp2 hm3 => by
    have hnsz3 : 3 ≤ nsz := hinv.hact ▸ hact_ge
    refine otfs_hdr_wp ctx (m := m3) hnsz3 hnsz_lt hinv (by framecalc) rfl _
      fun fl3 ar3 m3' hok3 hw3 hrefs3 hcref3 hsz3 hng3 _ hlits3 _ hm3' => by
        have hbp_ge1 : 1 ≤ bp := (hbp2 (by omega)).1
        have hbp_lt : bp < arenaClauseSize ar3 cref.toNat := by rw [hsz3]; exact (hbp2 (by omega)).2
        refine otfs_swap_bp_wp (pArena := h2.arena) (m := m3') hok3 hw3 hcref3 hng3 hbp_ge1 hbp_lt
          (by framecalc) rfl _ fun ar4 m4 hok4 hw4 hrefs4 hng4 hperm4 hm4 => by
            have hcv2 := otfs_hcv ctx.hpr2; let vs3 := { vs2 with flags := fl3, arena := ar3 }
            refine otfs_loop4_wp (hp := hp) (pArena := h2.arena) (vs4 := { vs3 with arena := ar4 })
              hok4 hw4 (hrefs4 ▸ hcref3) hng4 (by rw [hcv2]; exact hl0_lt)
              (by rw [arrSet_unpack_otfsLarge, ctx.hvs2_lvl]; dsimp only [vs3]; framecalc) rfl
              fun h5 wstk5 m5 hpr5 hok5 hw5 hm5 => by
                let vs5 := { vs2 with flags := fl3, arena := ar4, watch_stk := wstk5 }
                have hrefs5 : arenaClauseRefs h5 ar4 = arenaClauseRefs h vs.arena := by
                  have ha5 := otfs_hal hpr5
                  exact (show arenaClauseRefs h5 ar4 = arenaClauseRefs h2 ar4 by
                    unfold arenaClauseRefs; rw [ha5]).trans ((hrefs4.trans hrefs3).trans
                    ctx.hrefs_v12)
                have hcref5 : cref.toNat ∈ arenaClauseRefs h5 ar4 :=
                  hrefs5 ▸ ctx.hrefs_v12 ▸ hrefs3 ▸ hcref3
                have hsub4 : ∀ l ∈ arenaClauseLits ar4 cref.toNat,
                    l ≠ uip.toNat ∧ l ∈ arenaClauseLits vs.arena cref.toNat :=
                  fun l hl => hlits3 l (hperm4.mem_iff.mp hl)
                have hok5' := otfsLargeOk_with (vs' := vs5) hok5 (otfsLargeHdrPres_refl h5)
                  hok5.wlen_le hok5.arena_len_arr hok5.level_len hok5.flags_len hok5.watch_vec_len
                  hok5.watch_stk_len hok5.wsort_len
                rw [arrSet_unpack_otfsLarge] at hm5
                exact hPost h5 fl3 ar4 wstk5 m5 hpr5 hok5' hw5 hrefs5 hcref5 hng4 hsub4
                  (by rw [arrSet_unpack_otfsLarge]; framecalc)
public theorem kissat_large_on_the_fly_strengthen_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec) :
    ∀ a m Q X, largeOtfsSpec a m Q X → Func.wp Γ kissat_large_on_the_fly_strengthen_body a m Q X
    := by
  rintro ⟨hp, cref, uip, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, idx_u, h, vs, R, hok, hw, hcref, hng, huip_lt,
    hiu_cut, ht_u, hr_u, hlu_eq, hent_orig, hm, hPost⟩
  have hiu_te := Nat.lt_of_lt_of_le hiu_cut hw.cut_le
  have hret_false_id := otfs_ret_false_id hok hw hiu_cut hm hPost
  let old_sz := arenaClauseSize vs.arena cref.toNat
  obtain ⟨h3o, hlits_all⟩ := otfs_lits_all_ok hok hw hcref hng
  have hwf := hw.arena.refs_wf cref.toNat hcref; have h3_old : 3 ≤ old_sz := hwf.2.1
  have hac := hok.arena_cap_lt; have har_len := hok.arena_len_arr; have hmv := hok.max_vars_lt
  unfold dimacsBound at hac hmv
  have hcr2_64 : (cref.setWidth 64 + 2#64).toNat = cref.toNat + 2 := by rw [BitVec.toNat_add,
    bv32_setWidth64_toNat, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hcr3_64 : (cref.setWidth 64 + 3#64).toNat = cref.toNat + 3 := by rw [BitVec.toNat_add,
    bv32_setWidth64_toNat, show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hcr4_64 : (cref.setWidth 64 + 3#64 + 1#64).toNat = cref.toNat + 4 := by rw [BitVec.toNat_add,
    hcr3_64, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hcr2_bd : (cref.setWidth 64 + 2#64).toNat < vs.arena.length := by
    rw [hcr2_64, har_len]; omega
  have hcr3_bd : (cref.setWidth 64 + 3#64).toNat < vs.arena.length := by
    rw [hcr3_64, har_len]; omega
  have hcr4_bd : (cref.setWidth 64 + 3#64 + 1#64).toNat < vs.arena.length := by
    rw [hcr4_64, har_len]; omega
  have hsz_eq : old_sz = (vs.arena[cref.toNat + 2]?.getD 0#32).toNat := rfl
  have huip_ne : uip ≠ 0xFFFFFFFF#32 := by
    intro h0; rw [h0] at huip_lt; have := hok.cur_vars_le
    rw [show (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 from rfl] at huip_lt; omega
  rw [arrSet_unpack_otfsLarge] at hm; unfold Func.wp kissat_large_on_the_fly_strengthen_body
  fs
    { refine wp_join_state1 (t := i32) (fun l0 : BitVec 32 => l0) (fun l0 m1 => m1 = m ∧
        ((l0 = vs.arena[cref.toNat + 3]?.getD 0#32 ∧ vs.arena[cref.toNat + 4]?.getD 0#32 = uip) ∨
         (l0 = vs.arena[cref.toNat + 4]?.getD 0#32 ∧ vs.arena[cref.toNat + 3]?.getD 0#32 = uip)))
        ?_ ?_
      · intro _ l0 m1 ⟨hm1, hs01⟩; subst hm1
        have hl0_bd := hs01.elim (fun h0 => h0.1 ▸ hlits_all 0 (by omega))
          (fun h0 => h0.1 ▸ hlits_all 1 (by omega))
        have hold_eq : vs.arena[cref.toNat + 2]'(by rw [har_len]; omega) = BitVec.ofNat 32 old_sz
          := by rw [show vs.arena[cref.toNat + 2]'(by rw [har_len]; omega) =
            vs.arena[cref.toNat + 2]?.getD 0#32 by rw [List.getElem?_eq_getElem
              (by rw [har_len]; omega), Option.getD_some], hsz_eq, BitVec.ofNat_toNat,
            BitVec.setWidth_eq]
        rw [Blocks.get_here]
        fs
          { rw [hold_eq]; refine otfs_loop1_wp hok h3o h3_old (fun j hj => (hlits_all j hj).1)
              (by framecalc) _ fun nsz_p1 _ h3_p1 => by
              sym =>
                fsteps_nogrp
                · ftactic => exact hret_false_id
                · ftactic =>
                    have hact_ge : 3 ≤ 1 + otfsActCnt vs.level vs.arena cref.toNat old_sz :=
                      h3_p1 (by simp only [show (3 : BitVec 32).toNat = 3 from rfl] at *; omega)
                    have h4_old : 4 ≤ old_sz := by
                      have := otfsActCnt_le vs.level vs.arena cref.toNat old_sz; omega
                    refine otfs_maxlvl_wp (m := m1) hok h3o h3_old huip_lt huip_ne hlits_all
                      (by framecalc) _ fun _ _ l1 hl1_lt hl1_ne => by
                        have hm_p1 : (Eq (h.At hp) ⋆ ArrSet h otfsLargeArrs vs ⋆ R) m1 := by
                          rw [arrSet_unpack_otfsLarge]; exact hm
                        refine otfs_wstack_ensure2_wp hDefrag hok hw hiu_cut hm_p1 hPost _
                          fun h1 wv1 ws1 wso1 m1 hpr1 hok1 hw1 hm1 => by
                          let vs1 := { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 }
                          have hal1 := otfs_hal hpr1; have hmv1 := otfs_hmv hpr1
                          have hcref1 : cref.toNat ∈ arenaClauseRefs h1 vs1.arena := by
                            unfold arenaClauseRefs; rw [hal1]; exact hcref
                          rw [arrSet_carve_sub otfsLargeArrs_nodup defragArrs_sub_otfsLarge
                            defragArrs_nodup] at hm1
                          have hcref_ne : cref ≠ 0xFFFFFFFF#32 := by
                            intro hc; rw [hc, show (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295
                              from rfl] at hwf; have := hok.arena_len_le; omega
                          fs
                            { c0_hcall hPush; refine ⟨h1, vs1, ArrSet h1 (otfsLargeArrs.filter
                                 (· ∉ defragArrs)) vs1 ⋆ R, hok1.max_vars_lt, hok1.wcap_lt,
                                 hok1.cur_vars_le, hok1.wlen_le, hok1.watch_vec_len,
                                 hok1.watch_stk_len, hok1.wsort_len, toWatchStackLayout hw1.watches,
                                 fun hc => absurd hc (by decide), fun _ => ⟨fun hc => by
                                   have := congrArg (fun v : BitVec 32 => v.getLsbD 31) hc
                                   simp at this, fun hc => absurd hc hcref_ne⟩, by framecalc, ?_⟩
                              intro ok_p wlen2 wus2 wv2 ws2 wso2 m_p h_p vs_p hpost_p hm_p
                              obtain ⟨hwl2, hwv2, hws2, hwso2, hlay2, hoth_p, hokT_p, hokF_p⟩ :=
                                hpost_p
                              have hpr_p := otfsLargeHdr_set_wlen_wusable h1 wlen2 wus2
                              have hpr_hp := otfsLargeHdrPres_trans hpr1 hpr_p
                              have hlay2_p : WatchStackLayout h_p wv2 ws2 := by
                                dsimp only [h_p]; cases h1
                                exact ⟨hlay2.bounds, hlay2.pos_off, hlay2.disjoint,
                                  hlay2.no_sentinel⟩
                              have hm_p' :
                                  (Eq (h_p.At hp) ⋆ ArrSet h_p otfsLargeArrs vs_p ⋆ R) m_p :=
                                otfs_arrSet_lift (h1 := h1) (h2 := h_p) (vs1 := vs1) (vs2 := vs_p)
                                  defragArrs_sub_otfsLarge defragArrs_nodup hpr_p.cfg
                                  (fun a _ ha => by rcases a with _ | _ | _ | _ <;>
                                    first | rfl | exact absurd (by decide) ha) (by framecalc)
                              by_cases hokp : ok_p = true
                              · subst hokp
                                obtain ⟨hl1_p, _, hsz_p, hpref_p, hw0_p, hw1_p⟩ := hokT_p rfl
                                have hmw_p := sparseWatchesInv_push_large hw1.watches (h' := h_p)
                                  (congrArg DeduceStaticHdr.cur_vars hpr_p.static)
                                  (congrArg DeduceStaticHdr.arena_len hpr_p.static) hlay2_p hl1_p
                                  (bv32_and_litmask_pwBin l0) (by omega) hcref1 hoth_p hsz_p
                                  hpref_p hw0_p (hw1_p rfl)
                                have hok_p := otfsLargeOk_with (vs' := vs_p) hok1 hpr_p hwl2
                                  hok1.arena_len_arr hok1.level_len hok1.flags_len hwv2 hws2 hwso2
                                have hw_p := otfs_cutCore_watches (wso' := wso2) hw1 hpr_p hmw_p
                                obtain ⟨hw_sw, hok_sw, hrefs_sw, _, hng_sw, _, _, _⟩ :=
                                  otfs_large_swap01 hok_p hw_p hcref1 hng hs01
                                let ar1 := (vs.arena.set (cref.toNat + 3) l0).set
                                  (cref.toNat + 4) uip
                                let vs_sw := { vs_p with arena := ar1 }
                                have har_p_ptr := otfs_har hpr_hp
                                rw [arrSet_unpack_otfsLarge, har_p_ptr] at hm_p'
                                have hcr3_bd_p : (cref.setWidth 64 + 3#64).toNat < vs_p.arena.length
                                  := by dsimp only [vs_p, vs1]; exact hcr3_bd
                                have hcr4_set : (cref.setWidth 64 + 3#64 + 1#64).toNat <
                                    (vs_p.arena.set (cref.setWidth 64 + 3#64).toNat l0).length := by
                                  dsimp only [vs_p, vs1]; simp [har_len, hcr4_64]; omega
                                fs
                                  { let ar_swap := (vs_p.arena.set (cref.setWidth 64 + 3#64).toNat
                                      l0).set (cref.setWidth 64 + 3#64 + 1#64).toNat uip
                                    have hsw_eq : ar_swap = ar1 := by
                                      dsimp only [ar_swap, ar1]; rw [hcr3_64, hcr4_64]
                                    c0_hcall hUnw
                                    refine ⟨h_p, vs_sw, ArrSet h_p (otfsLargeArrs.filter
                                      (· ∉ unwatchArrs)) vs_sw ⋆ R, hok_sw.max_vars_lt,
                                      hok_sw.wcap_lt, hok_sw.cur_vars_le, hok_sw.wlen_le,
                                      hok_sw.watch_vec_len, hok_sw.watch_stk_len,
                                      toWatchStackLayout hw_sw.watches, ?_, ?_⟩
                                    · rw [Std.ExtHashMap.sep_assoc (Eq (h_p.At hp)),
                                        ← Std.ExtHashMap.sep_assoc (ArrSet h_p unwatchArrs vs_sw),
                                        ← arrSet_carve_sub otfsLargeArrs_nodup
                                          unwatchArrs_sub_otfsLarge unwatchArrs_nodup,
                                        ← Std.ExtHashMap.sep_assoc (Eq (h_p.At hp)),
                                        arrSet_unpack_otfsLarge, har_p_ptr]
                                      dsimp only [vs_sw]; rw [← hsw_eq]; framecalc
                                    intro wus2' wv2' ws2' m2 h2 vs2 hwv2' hws2' hlay2' hmw_u hm2
                                    have hpr_u := otfsLargeHdr_set_wusable h_p wus2'
                                    have hpr2 := otfsLargeHdrPres_trans hpr_hp hpr_u
                                    have hm2' : (Eq (h2.At hp) ⋆ ArrSet h2 otfsLargeArrs vs2 ⋆ R) m2
                                      := otfs_arrSet_lift (h1 := h_p) (h2 := h2) (vs1 := vs_sw)
                                        (vs2 := vs2) unwatchArrs_sub_otfsLarge unwatchArrs_nodup
                                        hpr_u.cfg (fun a _ ha => by rcases a with _ | _ | _ | _ <;>
                                          first | rfl | exact absurd (by decide) ha) (by framecalc)
                                    have hok2 := otfsLargeOk_with (vs' := vs2) hok_sw hpr_u
                                      hok_sw.wlen_le hok_sw.arena_len_arr hok_sw.level_len
                                      hok_sw.flags_len hwv2' hws2' hok_sw.wsort_len
                                    have hw2 := otfs_cutCore_watches (wso' := wso2) hw_sw hpr_u
                                      (hmw_u F_cur vs2.arena hw_sw.watches)
                                    have hal2 := otfs_hal hpr_u; have hal_p := otfs_hal hpr_p
                                    have hrefs_v12 : arenaClauseRefs h2 vs2.arena =
                                        arenaClauseRefs h vs.arena := by
                                      unfold arenaClauseRefs; rw [hal2, hal_p]
                                      dsimp only [vs2, vs_sw, ar1, vs_p, vs1]
                                      exact hrefs_sw.trans (by
                                        unfold arenaClauseRefs; dsimp only [vs_p, vs1]
                                        rw [hal_p, hal1])
                                    have hcref2 : cref.toNat ∈ arenaClauseRefs h2 vs2.arena :=
                                      hrefs_v12 ▸ hcref
                                    have hsz2 : arenaClauseSize vs2.arena cref.toNat = old_sz := by
                                      unfold arenaClauseSize; dsimp only [vs2, vs_sw, ar1]
                                      rw [List.getElem?_set_ne (by omega),
                                        List.getElem?_set_ne (by omega)]; rfl
                                    have har2_ptr := otfs_har hpr2; have hlvl2_ptr := otfs_hlv hpr2
                                    let ctx : OtfsTailCtx F0 F_cur cut idx_u old_sz h h2 vs vs2
                                        cref l0 uip := ⟨hok, hw, hok2, hw2, hpr2, hrefs_v12, rfl,
                                      rfl, rfl, rfl, hcref, hng, hcref2, hng_sw, hsz2, hiu_cut,
                                      hiu_te, ht_u, hr_u, hlu_eq, hent_orig, h3o, h4_old,
                                      huip_lt, fun j hj => (hlits_all j hj).1⟩
                                    dsimp only []
                                    refine otfs_shrink_tail_wp ctx hact_ge hs01 hl0_bd.1
                                      har2_ptr.symm hlvl2_ptr.symm hm2' fun h5 fl3 ar4 wstk5 m5
                                      hpr5 hok5 hw5 hrefs5 hcref5 hng5 hsub4 hm5 => by
                                        have hpr_fin := otfsLargeHdrPres_trans hpr2 hpr5
                                        let vs5 : ArrVals := { vs2 with
                                          flags := fl3, arena := ar4, watch_stk := wstk5 }
                                        have hfin := otfs_large_fin (vs' := vs5) hok hw hcref hng
                                          hiu_cut hiu_te ht_u hr_u rfl rfl rfl (congrArg
                                          DeduceStaticHdr.cur_level hpr_fin.static) hsub4
                                        exact hPost true h5 fl3 ar4 wv2' wstk5 wso2 m5 hpr_fin
                                          hok5 hw5 hrefs5 (fun _ => ⟨hcref5, hng5, hfin⟩) hm5 }
                              · have hokf : ok_p = false := Bool.eq_false_iff.mpr hokp; subst hokf
                                have hcv1 := otfs_hcv hpr1; have hwc1 := otfs_hwc hpr1
                                have hpr_oom := otfsLargeHdr_set_oom h_p 1#64
                                have hpr_po := otfsLargeHdrPres_trans hpr_p hpr_oom
                                have hlay2_o : WatchStackLayout (h_p.set_oom 1#64) wv2 ws2 := by
                                  dsimp only [h_p]; cases h1; exact ⟨hlay2.bounds, hlay2.pos_off,
                                    hlay2.disjoint, hlay2.no_sentinel⟩
                                have hmw_f := sparseWatchesInv_of_defrag hw1.watches
                                  (h' := h_p.set_oom 1#64) (congrArg DeduceStaticHdr.cur_vars
                                    hpr_po.static) (congrArg DeduceStaticHdr.arena_len
                                    hpr_po.static) hlay2_o (fun l hl => by
                                      by_cases hll : l = l1.toNat
                                      · subst hll; exact hokF_p rfl (by rw [hcv1]; exact hl1_lt)
                                      · exact hoth_p l hl hll)
                                rw [ArrSet.congr_hdr hpr_oom.cfg] at hm_p'
                                fs { exact otfs_oom_post hok hw hiu_cut (otfsLargeHdrPres_trans
                                       hpr_hp hpr_oom) hwl2 (hmv1 ▸ hwv2) (hwc1 ▸ hws2)
                                       (hmv1 ▸ hwso2) hmw_f (by framecalc) hPost } } }
      · intro _ hJs
        have hm_d : vs.arena[cref.toNat + 3]?.getD 0#32 = vs.arena[cref.toNat + 3]'(by
            rw [har_len]; omega) := by
          rw [List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some]
        have hm_d4 : vs.arena[cref.toNat + 4]?.getD 0#32 = vs.arena[cref.toNat + 3 + 1]'(by
            rw [har_len]; omega) := by
          rw [List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some]
        sym => fsteps_nogrp; all_goals ftactic => (first
          | exact hret_false_id | exact ⟨rfl, Or.inr ⟨hm_d4.symm, hm_d.trans (by assumption)⟩⟩
          | exact ⟨rfl, Or.inl ⟨hm_d.symm, hm_d4.trans (by assumption)⟩⟩) }
end LeanQbe.T.Examples.Kissat.Proofs.Deduce
