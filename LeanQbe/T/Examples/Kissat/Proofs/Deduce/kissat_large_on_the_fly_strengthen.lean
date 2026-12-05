/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_large_on_the_fly_strengthen
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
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
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Reduce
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
private theorem otfs_cutCore_with_gu {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} (gu' : List (BitVec 32))
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) :
    DeduceCutCoreInvW F0 F_cur cut h { vs with glue_used := gu' } :=
  { hw.toDeduceOtfsCoreInvW with
    cut_le := hw.cut_le, reason_inv_cut := hw.reason_inv_cut,
    reason_lit_mem_cut := hw.reason_lit_mem_cut }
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
private abbrev OtfsMaxLvlInv (ar lvl : List (BitVec 32)) (cref i_nat : Nat)
    (bl_v l1_v : BitVec 32) : Prop :=
  (bl_v = 0#32 → ∀ k, 2 ≤ k → k < i_nat →
    (lvl[(ar[cref + 3 + k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) ∧
  (0 < bl_v.toNat → ∃ j_max, 2 ≤ j_max ∧ j_max < i_nat ∧
    l1_v = ar[cref + 3 + j_max]?.getD 0#32 ∧ bl_v = lvl[l1_v.toNat / 2]?.getD 0#32 ∧
    (∀ k, 2 ≤ k → k < j_max →
      (lvl[(ar[cref + 3 + k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < bl_v.toNat) ∧
    (∀ k, j_max ≤ k → k < i_nat →
      (lvl[(ar[cref + 3 + k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ bl_v.toNat))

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
      l1 ≠ 0xFFFFFFFF#32 → OtfsMaxLvlInv vs.arena vs.level cref.toNat old_sz bl_ext l1 →
      wp Γ Q X (cont (i_ext, bl_ext, l1, ())) m) :
    wp Γ Q X (otfsMaxlvlAst h.arena h.level (cref.setWidth 64 + 3#64)
      (BitVec.ofNat 32 old_sz) uip cont) m := by
  have hac := hok.arena_cap_lt; have har_len := hok.arena_len_arr; have hlvl_len := hok.level_len
  have hcv_le := hok.cur_vars_le; have hmv := hok.max_vars_lt; unfold dimacsBound at hac hmv
  have hold_32 : (BitVec.ofNat 32 old_sz).toNat = old_sz := bv32_ofNat_toNat (by omega)
  let St := Nat × BitVec 32 × BitVec 32; let Inv : St → Prop := fun st =>
    2 ≤ st.1 ∧ st.1 ≤ old_sz ∧ st.2.2.toNat < 2 * h.cur_vars.toNat ∧ st.2.2 ≠ 0xFFFFFFFF#32 ∧
    OtfsMaxLvlInv vs.arena vs.level cref.toNat st.1 st.2.1 st.2.2
  let proj : St → Tup Val [i32, i32, i32] := fun st => (BitVec.ofNat 32 st.1, st.2.1, st.2.2, ())
  unfold otfsMaxlvlAst; refine wp_while_state_pure proj (fun st => old_sz - st.1) Inv ?_ ?_
  · intro J hJ; fs { exact hJ (2, 0#32, uip) ⟨Nat.le_refl _, by omega, huip_lt, huip_ne,
      ⟨fun _ _ hk1 hk2 => absurd hk1 (by omega), fun h0 => by simp at h0⟩⟩ }
  · intro J ⟨i_nat, bl_v, l1_v⟩ ⟨hi2, hile, hl1_lt, hl1_ne, hmaxinv⟩ ih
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
      have h_i_sum : cref.toNat + i_nat + 3 =
          (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 i_nat).setWidth 64).toNat := by
        rw [hidx_64]; omega
      have hlit_i_eq : vs.arena[cref.toNat + i_nat + 3]'(by rw [har_len]; omega) =
          vs.arena[cref.toNat + 3 + i_nat]?.getD 0#32 := by
        rw [getElem_eq_of_idx h_i_sum (hj := har_lt),
          getElem_eq_of_idx hidx_64 (hj := (by rw [har_len]; omega : _)),
          List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some]
      have hlvl_bd : (vs.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2 < vs.level.length := by
        rw [hlvl_len]; have := (hlits i_nat hilt).1; omega
      have hlvl_lt : (vs.arena[cref.toNat + i_nat + 3]'(by rw [har_len]; omega)).toNat / 2 <
          vs.level.length := by rw [hlit_i_eq]; exact hlvl_bd
      have hlvl_i_eq : vs.level[(vs.arena[cref.toNat + i_nat + 3]'(by
          rw [har_len]; omega)).toNat / 2]'hlvl_lt =
          vs.level[(vs.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2]?.getD 0#32 := by
        rw [List.getElem?_eq_getElem hlvl_bd, Option.getD_some]; congr 1; rw [hlit_i_eq]
      fsa
        { refine wp_join_state_pure (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
            (fun p => p.2.toNat < 2 * h.cur_vars.toNat ∧ p.2 ≠ 0xFFFFFFFF#32 ∧
              OtfsMaxLvlInv vs.arena vs.level cref.toNat (i_nat + 1) p.1 p.2) ?_ ?_
          · intro _ p ⟨hp_lt, hp_ne, hp_inv⟩; rw [Blocks.get_here]
            fs { have hstep := ih (i_nat + 1, p.1, p.2) (by omega)
                   ⟨by omega, hilt, hp_lt, hp_ne, hp_inv⟩
                 simpa only [proj, show (1 : BitVec 32) = 1#32 from rfl, hi1_32] using hstep }
          · intro J1 hJ1; sym =>
              fsteps_nogrp
              · ftactic =>
                  have hgt : bl_v < vs.level[(vs.arena[cref.toNat + i_nat + 3]'(by
                      rw [har_len]; omega)).toNat / 2]'hlvl_lt := by assumption
                  rw [hlvl_i_eq] at hgt
                  have hgt' : bl_v.toNat < (vs.level[(vs.arena[cref.toNat + 3 + i_nat]?.getD
                      0#32).toNat / 2]?.getD 0#32).toNat := BitVec.lt_def.mp hgt
                  have hbd3_i : cref.toNat + i_nat + 3 < vs.arena.length := by rw [har_len]; omega
                  refine hJ1 (vs.level[(vs.arena[cref.toNat + i_nat + 3]'hbd3_i).toNat / 2]'hlvl_lt,
                              vs.arena[cref.toNat + i_nat + 3]'hbd3_i)
                    ⟨by dsimp only; rw [hlit_i_eq]; exact (hlits i_nat hilt).1,
                     by dsimp only; rw [hlit_i_eq]; exact (hlits i_nat hilt).2, ⟨fun hz => (by
                      dsimp only at hz
                      have hz' :
                          (vs.level[(vs.arena[cref.toNat + 3 + i_nat]?.getD
                            0#32).toNat / 2]?.getD 0#32) = 0#32 := by
                        rw [← hlvl_i_eq]; exact hz
                      rw [hz'] at hgt'; cases hgt'),
                    fun _ => ⟨i_nat, hi2, Nat.lt_succ_self _,
                      by dsimp only; exact hlit_i_eq,
                      by dsimp only; rw [hlvl_i_eq]
                         exact congrArg (fun x : BitVec 32 => vs.level[x.toNat / 2]?.getD 0#32)
                           hlit_i_eq.symm,
                      fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩⟩⟩
                  · dsimp only; rw [hlvl_i_eq]
                    by_cases hzb : bl_v = 0#32
                    · rw [hmaxinv.1 hzb k hk1 hk2]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hgt'
                    · have hbpos : 0 < bl_v.toNat :=
                        Nat.pos_of_ne_zero (fun h0 => hzb (BitVec.eq_of_toNat_eq h0))
                      obtain ⟨jp, _, _, _, _, hltp, hlep⟩ := hmaxinv.2 hbpos
                      rcases Nat.lt_or_ge k jp with hkp | hpk
                      · exact Nat.lt_trans (hltp k hk1 hkp) hgt'
                      · exact Nat.lt_of_le_of_lt (hlep k hpk hk2) hgt'
                  · obtain rfl : k = i_nat := by omega
                    dsimp only; rw [hlvl_i_eq]; exact Nat.le_refl _
              · ftactic =>
                  have hng : ¬ bl_v < vs.level[(vs.arena[cref.toNat + i_nat + 3]'(by
                      rw [har_len]; omega)).toNat / 2]'hlvl_lt := by assumption
                  rw [hlvl_i_eq] at hng
                  have hle' : (vs.level[(vs.arena[cref.toNat + 3 + i_nat]?.getD
                      0#32).toNat / 2]?.getD 0#32).toNat ≤ bl_v.toNat :=
                    Nat.le_of_not_lt (fun h => hng (BitVec.lt_def.mpr h))
                  refine hJ1 (bl_v, l1_v) ⟨hl1_lt, hl1_ne, ⟨fun hz k hk1 hk2 => ?_, fun hbp => ?_⟩⟩
                  · dsimp only at hz
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hk' | rfl
                    · exact hmaxinv.1 hz k hk1 hk'
                    · have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
                      rw [hz, h0] at hle'; omega
                  · obtain ⟨jp, hjp2, hjpi, hl1e, hbl_e, hltp, hlep⟩ := hmaxinv.2 hbp
                    refine ⟨jp, hjp2, Nat.lt_succ_of_lt hjpi, hl1e,
                      hbl_e, hltp, fun k hk1 hk2 => ?_⟩
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hk' | rfl
                    · exact hlep k hk1 hk'
                    · exact hle' }
    · have hi_eq : i_nat = old_sz := by omega
      fsa { rw [hi_eq] at hmaxinv; exact hcont _ _ l1_v hl1_lt hl1_ne hmaxinv }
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
  (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 st.1 vs1) ∧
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
  have hcv1 : h1.cur_vars = h.cur_vars := congrArg DeduceStaticHdr.cur_vars hpr1.static
  have hal1 : h1.arena_len = h.arena_len := congrArg DeduceStaticHdr.arena_len hpr1.static
  have hdm1 : h1.dense_mode = h.dense_mode := congrArg DeduceStaticHdr.dense_mode hpr1.static
  have hw1 := otfs_cutCore_watches (wso' := wsort') hw hpr1 (sparseWatchesInv_of_defrag hw.watches
    (h' := h1) hcv1 hal1 hlay1 hslices)
  have hlp1 : SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h1 vs1 := fun hlp hdm l hl => by
    have hp := hlp (hdm1 ▸ hdm) l (hcv1.symm ▸ hl)
    have hcongr := arenaWatchLargePairs_congr_slice (w1 := wstk') (w2 := vs.watch_stk)
      (p1 := watchOff wvec' l) (p2 := watchOff vs.watch_vec l) (rem := watchSize vs.watch_vec l)
      (hslices l (hcv1.symm ▸ hl)).2
    dsimp only [vs1]; rw [(hslices l (hcv1.symm ▸ hl)).1, hcongr]
    exact ⟨hp.1, fun pr hmem => ⟨hcv1 ▸ (hp.2 pr hmem).1,
      by have hr := (hp.2 pr hmem).2.1; unfold arenaClauseRefs at hr ⊢; rwa [hal1],
      (hp.2 pr hmem).2.2⟩⟩
  exact hJ1 (h1, wvec', wstk', wsort') m1 ⟨hpr1, hok1, hw1, hlp1, hm1'⟩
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
  · intro _ ⟨h1, wv1, ws1, wso1⟩ m1 ⟨hpr1, hok1, hw1, hlp1, hm1⟩
    have hmv1 := otfs_hmv hpr1; have hwc1 := otfs_hwc hpr1
    have hset_arr := (ArrSet.congr_hdr (otfsLargeHdr_set_oom h1 1#64).cfg (as := otfsLargeArrs)
      (vs := { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 })).symm
    rw [Blocks.get_here]; sym =>
      fsteps_nogrp
      · ftactic =>
          refine otfs_oom_post hok hw hiu hpr1 hok1.wlen_le (hmv1 ▸ hok1.watch_vec_len)
            (hwc1 ▸ hok1.watch_stk_len) (hmv1 ▸ hok1.wsort_len) hw1.watches hlp1 ?_ hPost
          rw [hset_arr]; framecalc
      · ftactic => exact hJ (h1, wv1, ws1, wso1) m1 ⟨hpr1, hok1, hw1, hlp1, hm1⟩
  · intro J1 hJ1; sym =>
      fsteps_nogrp
      · ftactic => exact otfs_defrag_step_wp hDefrag hok hw hm hJ1
      · ftactic => exact hJ1 (h, vs.watch_vec, vs.watch_stk, vs.wsort) m ⟨otfsLargeHdrPres_refl h,
          hok, hw, fun hlp => hlp, hm⟩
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
      (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h1 vs1) →
      (Eq (h1.At hp) ⋆ ArrSet h1 otfsLargeArrs vs1 ⋆ R) m1 → wp Γ Q X cont m1) :
    wp Γ Q X (otfsWstackEnsure2Ast hp cont) m := by
  unfold otfsWstackEnsure2Ast
  refine wp_join_state0 (OtfsWstackPostInv F0 F_cur cut hp h vs R) ?_ ?_
  · intro _ ⟨h1, wv1, ws1, wso1⟩ m1 ⟨hpr1, hok1, hw1, hlp1, hm1⟩
    rw [Blocks.get_here]; exact hcont h1 wv1 ws1 wso1 m1 hpr1 hok1 hw1 hlp1 hm1
  · intro J hJ; sym =>
      fsteps_nogrp
      · ftactic => exact otfs_wstack_recheck_wp hDefrag hok hw hiu hm hJ hPost
      · ftactic => exact hJ (h, vs.watch_vec, vs.watch_stk, vs.wsort) m ⟨otfsLargeHdrPres_refl h,
          hok, hw, fun hlp => hlp, hm⟩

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
private abbrev OtfsBestPosInv (vs : ArrVals) (cref : BitVec 32) (nsz bp : Nat)
    (bl_v : BitVec 32) (origMap : List Nat) : Prop :=
  2 ≤ nsz → ∃ jb, 2 ≤ jb ∧ origMap[bp]? = some jb ∧
    bl_v = vs.level[(vs.arena[cref.toNat + 3 + jb]?.getD 0#32).toNat / 2]?.getD 0#32 ∧
    0 < bl_v.toNat ∧
    (∀ p ∈ origMap, 2 ≤ p →
      (p < jb → (vs.level[(vs.arena[cref.toNat + 3 + p]?.getD 0#32).toNat / 2]?.getD 0#32).toNat <
        bl_v.toNat) ∧
      (jb ≤ p → (vs.level[(vs.arena[cref.toNat + 3 + p]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
        bl_v.toNat))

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
      OtfsBestPosInv vs cref nsz bp bl_ext origMap →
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
    OtfsBestPosInv vs cref nsz bp bl_v origMap ∧
    OtfsShrinkInv h vs ar1 cref l0 uip old_sz (old_sz - i_nat) i_nat nsz ar_cur origMap ∧
    (array (t := i32) h2.arena ar_cur ⋆ array (t := i32) h2.level vs.level ⋆ R) m'
  subst har1_eq; have hinv0 := otfs_loop2_init har_len h3o h4_old hs01; unfold otfsLoop2Ast
  refine wp_while_state proj (fun st => old_sz - st.1) Inv ?_ ?_
  · intro J hJ; have hm0 := hJ (2, 1, 1, 0#32, _, _) m ⟨fun _ => ⟨rfl, rfl⟩,
      fun h0 => absurd h0 (by omega), fun h0 => absurd h0 (by omega), hinv0, hm⟩
    dsimp only [proj] at hm0; rw [show (BitVec.ofNat 32 2 : BitVec 32) = 2 from rfl,
      show (BitVec.ofNat 32 1 : BitVec 32) = 1 from rfl, show (0#32 : BitVec 32) = 0 from rfl]
      at hm0; fs { exact hm0 }
  · intro J ⟨i_nat, nsz, bp, bl_v, ar_cur, origMap⟩ m1 ⟨hbp1, hbp2, hbp_inv, hinv, hm1⟩ ih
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
      have h_i_sum : cref.toNat + i_nat + 3 =
          (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 i_nat).setWidth 64).toNat := by
        rw [hidx_64]; omega
      have hot_c2 : ar_cur[cref.toNat + i_nat + 3]'(by rw [har_c]; omega) =
          vs.arena[cref.toNat + 3 + i_nat]?.getD 0#32 := by
        rw [getElem_eq_of_idx h_i_sum (hj := har_lt), hot_c,
          List.getElem?_eq_getElem har_bd, Option.getD_some]
      have hlvl_bd : (vs.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2 < vs.level.length := by
        rw [hlvl_len]; have h1 := hlits i_nat hilt; omega
      have hlvl_lt : (ar_cur[cref.toNat + i_nat + 3]'(by rw [har_c]; omega)).toNat / 2 <
          vs.level.length := by rw [hot_c2]; exact hlvl_bd
      have hi1_32 : BitVec.ofNat 32 i_nat + 1#32 = BitVec.ofNat 32 (i_nat + 1) :=
        otfs_bv32_ofNat_add1 i_nat
      have hlv_val : vs.level[(ar_cur[cref.toNat + i_nat + 3]'(by
          rw [har_c]; omega)).toNat / 2]'hlvl_lt =
          vs.level[(vs.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2]?.getD 0#32 := by
        rw [List.getElem?_eq_getElem hlvl_bd, Option.getD_some]; congr 1; rw [hot_c2]
      have hlv_eq : (vs.level[(ar_cur[cref.toNat + i_nat + 3]'(by
          rw [har_c]; omega)).toNat / 2]'hlvl_lt).toNat =
          (vs.level[(vs.arena[cref.toNat + 3 + i_nat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
        congrArg BitVec.toNat hlv_val
      fsa
        { let JSt := Nat × Nat × BitVec 32 × List (BitVec 32) × List Nat
          refine wp_join_state (fun p : JSt => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2.1,
              p.2.2.1, ())) (fun p m2 => (p.1 = 1 → p.2.1 = 1 ∧ p.2.2.1 = 0#32) ∧
              (2 ≤ p.1 → 1 ≤ p.2.1 ∧ p.2.1 < p.1) ∧
              OtfsBestPosInv vs cref p.1 p.2.1 p.2.2.1 p.2.2.2.2 ∧
              OtfsShrinkInv h vs ((vs.arena.set
                (cref.toNat + 3) l0).set (cref.toNat + 4) uip) cref l0 uip old_sz
                (old_sz - (i_nat + 1)) (i_nat + 1) p.1 p.2.2.2.1 p.2.2.2.2 ∧
              (array (t := i32) h2.arena p.2.2.2.1 ⋆ array (t := i32) h2.level vs.level ⋆ R) m2)
            ?_ ?_
          · intro _ ⟨nsz', bp', bl', ar', origMap'⟩ m2 ⟨h1', h2', hbp', hinv', hm2⟩
            rw [Blocks.get_here]
            fs { have hs := ih (i_nat + 1, nsz', bp', bl', ar', origMap') m2 (by omega)
                   ⟨h1', h2', hbp', hinv', hm2⟩
                 simpa only [proj, show (1 : BitVec 32) = 1#32 from rfl, hi1_32] using hs }
          · intro J1 hJ1; by_cases hpos : 0 < (vs.level[(vs.arena[cref.toNat + 3 + i_nat]?.getD
                0#32).toNat / 2]?.getD 0#32).toNat
            · have hns_64 := otfs_bv_idx3_64 cref nsz (by omega) (by omega)
              have har_set_mod : ∀ hbd, ar_cur.set (cref.toNat + nsz + 3)
                  (ar_cur[cref.toNat + i_nat + 3]'hbd) = ar_cur.set
                  (cref.toNat + 3 + nsz) (vs.arena[cref.toNat + 3 + i_nat]?.getD 0#32) := by
                intro hbd; rw [show cref.toNat + nsz + 3 = cref.toNat + 3 + nsz by omega]
                exact congrArg (ar_cur.set (cref.toNat + 3 + nsz)) (by
                  rw [getElem_eq_of_idx (by rw [hidx_64]; omega) (hj := har_lt), hot_c,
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
                     (fun p m3 => 1 ≤ p.1 ∧ p.1 < nsz + 1 ∧
                       OtfsBestPosInv vs cref (nsz + 1) p.1 p.2 (origMap ++ [i_nat]) ∧
                       (array (t := i32) h2.arena ar_s ⋆
                         array (t := i32) h2.level vs.level ⋆ R) m3) ?_ ?_
                   · intro _ ⟨bp', bl'⟩ m3 ⟨hg1, hlt', hbp', hm3⟩; rw [Blocks.get_here]
                     fs { have hs := hJ1 (nsz + 1, bp', bl', _, origMap ++ [i_nat]) m3
                            ⟨fun h0 => absurd h0 (by omega), fun _ => ⟨hg1, hlt'⟩, hbp', hstep, hm3⟩
                          simpa only [proj, show (1 : BitVec 32) = 1#32 from rfl, hns1_32]
                            using hs }
                   · intro J2 hJ2; sym =>
                       fsteps_nogrp
                       · ftactic =>
                           have hgt_lv : bl_v < vs.level[(ar_cur[cref.toNat + i_nat + 3]'(by
                               rw [har_c]; omega)).toNat / 2]'hlvl_lt := by assumption
                           rw [hlv_val] at hgt_lv
                           have hgt_nat : bl_v.toNat <
                               (vs.level[(vs.arena[cref.toNat + 3 + i_nat]?.getD
                               0#32).toNat / 2]?.getD 0#32).toNat := BitVec.lt_def.mp hgt_lv
                           refine hJ2 (nsz, vs.level[(ar_cur[cref.toNat + i_nat + 3]'(by
                                 rw [har_c]; omega)).toNat / 2]'hlvl_lt)
                             _ ⟨hns1, Nat.lt_succ_self _, fun _ => ⟨i_nat, hi2, ?_,
                                 by dsimp only; exact hlv_val,
                                 by dsimp only; rw [hlv_val]; exact hpos, fun p hp hp2 => ?_⟩,
                               castMem (by simp only [har_set_mod] at *; assumption) (by framecalc)⟩
                           · rw [List.getElem?_append_right (Nat.le_of_eq hinv.hlen_map),
                               hinv.hlen_map, Nat.sub_self]; rfl
                           · rw [List.mem_append, List.mem_singleton] at hp
                             rcases hp with hp_old | rfl
                             · have hp_lt_i : p < i_nat := hinv.hlt_map p hp_old
                               refine ⟨fun _ => ?_, fun hle => absurd hle (by omega)⟩
                               dsimp only; rw [hlv_val]
                               rcases Nat.eq_or_lt_of_le hns1 with rfl | hns2
                               · exfalso
                                 have h1 : origMap.length = 1 := hinv.hlen_map
                                 obtain ⟨z, hz⟩ : ∃ z, origMap = [z] := by
                                   cases origMap with | nil => cases h1 | cons a t =>
                                   cases t with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at h1
                                 subst hz
                                 simp only [List.mem_singleton] at hp_old; subst hp_old
                                 rcases hinv.h01 with ⟨_, _, h0, _⟩ | ⟨_, _, h1', _⟩
                                 · simp at h0; omega
                                 · simp at h1'; omega
                               · obtain ⟨jp, _, _, _, _, hjp_inv⟩ := hbp_inv hns2
                                 rcases Nat.lt_or_ge p jp with hpj | hjp
                                 · exact Nat.lt_trans ((hjp_inv p hp_old hp2).1 hpj) hgt_nat
                                 · exact Nat.lt_of_le_of_lt ((hjp_inv p hp_old hp2).2 hjp) hgt_nat
                             · refine ⟨fun hlt => absurd hlt (Nat.lt_irrefl _), fun _ => ?_⟩
                               dsimp only; rw [hlv_val]; exact Nat.le_refl _
                       · ftactic =>
                           rcases Nat.eq_or_lt_of_le hns1 with rfl | hgt
                           · exfalso; obtain ⟨_, rfl⟩ := hbp1 rfl
                             simp only [proj, h_i_sum,
                               show (0#32 : BitVec 32).toNat = 0 from rfl] at *; omega
                           · have hng_lv : ¬ bl_v < vs.level[(ar_cur[cref.toNat + i_nat + 3]'(by
                                 rw [har_c]; omega)).toNat / 2]'hlvl_lt := by assumption
                             rw [hlv_val] at hng_lv
                             have hle_nat : (vs.level[(vs.arena[cref.toNat + 3 + i_nat]?.getD
                                 0#32).toNat / 2]?.getD 0#32).toNat ≤ bl_v.toNat :=
                               Nat.le_of_not_lt (fun h => hng_lv (BitVec.lt_def.mpr h))
                             obtain ⟨jp, hjp2, hjp_map, hbl_eq, hbl_pos, hjp_inv⟩ := hbp_inv hgt
                             have hjp_in : jp ∈ origMap := List.mem_of_getElem? hjp_map
                             have hjp_lt : jp < i_nat := hinv.hlt_map jp hjp_in
                             refine hJ2 (bp, bl_v) _ ⟨(hbp2 hgt).1, Nat.lt_succ_of_lt (hbp2 hgt).2,
                               fun _ => ⟨jp, hjp2, ?_, hbl_eq, hbl_pos, fun p hp hp2 => ?_⟩,
                               castMem (by simp only [har_set_mod] at *; assumption) (by framecalc)⟩
                             · rw [List.getElem?_append_left
                                 (by rw [hinv.hlen_map]; exact (hbp2 hgt).2)]
                               exact hjp_map
                             · rw [List.mem_append, List.mem_singleton] at hp
                               rcases hp with hp_old | hp_eq
                               · exact hjp_inv p hp_old hp2
                               · subst hp_eq
                                 exact ⟨fun hlt => absurd hlt (by omega), fun _ => hle_nat⟩))
            · sym => fsteps_nogrp; all_goals ftactic => (first
                | (exfalso; try rw [hlv_eq] at *
                   simp only [show BitVec.toNat (0 : BitVec 32) = 0 from rfl] at *; omega)
                | exact ⟨hbp1, hbp2, hbp_inv, otfs_shrink_skip hinv hilt hpos, hm1⟩) }
    · have hi_eq : i_nat = old_sz := by omega
      fsa { rw [hi_eq, Nat.sub_self] at hinv; have hnsz_lt : nsz < old_sz := by
              have := otfsActCnt_le vs.level vs.arena cref.toNat old_sz; omega
            exact hcont _ nsz bp _ ar_cur origMap m1 hinv hnsz_lt (fun h0 => (hbp1 h0).1) hbp2
              hbp_inv hm1 }

/-! ## 4. Header, Glue Tightening, Flags Marking & Shrink Sentinel -/

private def otfsFlagsLoopAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (hdr pArena cr3 : V i64) (nsz hdr0 : V i32) (J_out : L [i32]) : Expr V L rs :=
  Expr.group (sig := [[i32]]) (fun Js_1 => Blocks.cons (fun p =>
    eCmp32 .ult (Arg.var p.fst) (Arg.var nsz) fun p_48 => Expr.jnz (Arg.var p_48)
      (eIdxBase pArena cr3 p.fst fun p_52 => Expr.load i32 (Arg.var p_52) fun ld_a =>
       Expr.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
         (Arg.var hdr, Arg.var ld_a, ()) fun _ =>
       e32 (OpCode.add i32) (Arg.var p.fst) (Arg.imm 1) fun p_n =>
       Expr.jump Js_1.fst (Arg.var p_n, ()))
      (Expr.jump J_out (Arg.var hdr0, ()))) Blocks.nil)
  fun Js_1 => Expr.jump Js_1.fst (Arg.imm 1, ())
private def otfsFlagsAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (hdr pArena cr3 : V i64) (uip nsz hdr0 : V i32) (J_out : L [i32]) : Expr V L rs :=
  eFld hdr 800 fun ld_6 => eLitArr ld_6 uip fun p_47 => eLitArr ld_6 uip fun p3 =>
  Expr.load i32 (Arg.var p3) fun ld_7 => e32 (OpCode.or i32) (Arg.var ld_7) (Arg.imm 16) fun p_or =>
  Expr.store (Arg.var p_or) (Arg.var p_47) (otfsFlagsLoopAst hdr pArena cr3 nsz hdr0 J_out)
private theorem otfs_flags_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop} {m : Mem 64} {cref hdr0 : BitVec 32}
    {ar_a fl0 gu0 : List (BitVec 32)} {old_sz nsz : Nat} {J_out : Cont [i32]}
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hac : h.arena_cap.toNat < 2 * 2 ^ 28) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hcv_32 : h.cur_vars.toNat < 2 ^ 32)
    (har_len : ar_a.length = h.arena_cap.toNat) (h3o : cref.toNat + 3 + old_sz ≤ h.arena_cap.toNat)
    (hnsz1 : 1 ≤ nsz) (hnsz_lt : nsz < old_sz)
    (hlits_a : ∀ k < nsz, (ar_a[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar_a ⋆ array (t := i32) h.flags fl0 ⋆
      array (t := i32) h.glue_used gu0 ⋆ R) m)
    (hfl0 : fl0.length = h.max_vars.toNat) (hgu0 : gu0.length = 64)
    (hJ_out : ∀ (fl3 gu3 : List (BitVec 32)) (m' : Mem 64), fl3.length = h.max_vars.toNat →
      gu3.length = 64 → gu3[23]? = gu0[23]? → (Eq (h.At hp) ⋆ array (t := i32) h.arena ar_a ⋆
        array (t := i32) h.flags fl3 ⋆ array (t := i32) h.glue_used gu3 ⋆ R) m' →
      J_out (hdr0, ()) m') :
    wp Γ Q X (otfsFlagsLoopAst hp h.arena (cref.setWidth 64 + 3#64)
      (BitVec.ofNat 32 nsz) hdr0 J_out) m := by
  have hns_32 : (BitVec.ofNat 32 nsz).toNat = nsz := bv32_ofNat_toNat (by omega)
  unfold otfsFlagsLoopAst
  refine wp_while_state1 (t := i32)
    (fun p : Nat × List (BitVec 32) × List (BitVec 32) => BitVec.ofNat 32 p.1)
    (fun p => nsz - p.1) (fun p m1 => 1 ≤ p.1 ∧ p.1 ≤ nsz ∧
      p.2.1.length = h.max_vars.toNat ∧ p.2.2.length = 64 ∧ p.2.2[23]? = gu0[23]? ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar_a ⋆ array (t := i32) h.flags p.2.1 ⋆
        array (t := i32) h.glue_used p.2.2 ⋆ R) m1) ?_ ?_
  · intro J hJ; fs { refine hJ (1, fl0, gu0) m ⟨Nat.le_refl _, hnsz1, hfl0, hgu0, rfl, hm⟩ }
  · intro J ⟨k_nat, fl, gu⟩ ml ⟨hk1, hk_le, hfl_l, hgu_l, hgu_23, hml⟩ ih
    have hk_32 : (BitVec.ofNat 32 k_nat).toNat = k_nat := bv32_ofNat_toNat (by omega)
    have hk1_32 : BitVec.ofNat 32 k_nat + 1#32 = BitVec.ofNat 32 (k_nat + 1) :=
      otfs_bv32_ofNat_add1 k_nat
    rw [Blocks.get_here]
    by_cases hk_lt : k_nat < nsz
    · have har_k : cref.toNat + k_nat + 3 < ar_a.length := by rw [har_len]; omega
      let lit := ar_a[cref.toNat + k_nat + 3]'har_k
      have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
        dsimp only [lit]
        have h1 := hlits_a k_nat hk_lt
        rw [show cref.toNat + 3 + k_nat = cref.toNat + k_nat + 3 by omega,
          List.getElem?_eq_getElem har_k, Option.getD_some] at h1
        exact h1
      have hlit_not : ¬ h.cur_vars.toNat ≤ lit.toNat / 2 := by omega
      dsimp only [lit] at hlit_not
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_call_of_spec _ _ (hMark _ _ _ _ ⟨h, fl, gu,
            (array (t := i32) h.arena ar_a ⋆ R), hcv_32, (by rw [hfl_l]; exact hcv_le), hgu_l,
            (by dsimp only [Arg.val]; framecalc), ?_⟩)
          simp only [Arg.val, hlit_not, ↓reduceIte]
          intro m_n hm_n
          let v := lit.toNat / 2
          let fv := fl[v]?.getD 0#32
          let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
          let fl' := fl.set v (fv ||| 8#32 ||| fbit)
          let gu' := if (fv &&& fbit) = 0#32 then
            extSet64List gu 24 (extGet64Val gu 24 + 1#64) else gu
          have hfl' : fl'.length = h.max_vars.toNat := by
            dsimp only [fl']; rw [List.length_set]; exact hfl_l
          have hgu' : gu'.length = 64 := by
            dsimp only [gu']; split
            · simp only [extSet64List, List.length_set, hgu_l]
            · exact hgu_l
          have hgu'_23 : gu'[23]? = gu0[23]? := by
            refine Eq.trans ?_ hgu_23
            dsimp only [gu']; split
            · simp only [Spec.Limits.extSet64List]
              rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
            · rfl
          fsa
            { rw [show BitVec.ofNat 32 k_nat + (1 : BitVec 32) = BitVec.ofNat 32 (k_nat + 1) from by
                rw [show (1 : BitVec 32) = 1#32 from rfl, hk1_32]]
              exact ih (k_nat + 1, fl', gu') _ (by omega)
                ⟨by omega, by omega, hfl', hgu', hgu'_23, by framecalc⟩ }
    · fsa { exact hJ_out fl gu ml hfl_l hgu_l hgu_23 hml }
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
    (har_a_srch : ar_a[cref.toNat + 1]? = some 2#32)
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
              List.getElem?_set_ne (by omega), har_oth _ (by omega)]; exact har_a_srch,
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
              by rw [har_oth _ (by omega)]; exact har_a_srch,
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
    {hp pArena : BitVec 64} {h h2 h2_real : FullHdr} {vs vs2 : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {cref l0 uip : BitVec 32} {ar_cur : List (BitVec 32)} {origMap : List Nat}
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (ctx : OtfsTailCtx F0 F_cur cut idx_u old_sz h h2 vs vs2 cref l0 uip)
    (hoom2_eq : h2 = h2_real.set_oom 1#64)
    (hnsz3 : 3 ≤ nsz) (hnsz_lt : nsz < old_sz)
    (hinv : OtfsShrinkInv h vs vs2.arena cref l0 uip old_sz 0 old_sz nsz ar_cur origMap)
    (hm : (Eq (h2_real.At hp) ⋆ array (t := i32) h2_real.arena ar_cur ⋆
      array (t := i32) h2_real.flags vs2.flags ⋆
      array (t := i32) h2_real.glue_used vs2.glue_used ⋆ R) m)
    (har_p : pArena = h2_real.arena) (cont : Expr Val Cont [.bool])
    (hcont : ∀ (fl3 ar3 gu3 : List (BitVec 32)) (m3 : Mem 64),
      let vs3 := { vs2 with flags := fl3, arena := ar3, glue_used := gu3 }
      OtfsLargeOk h2 vs3 → DeduceCutCoreInvW F0 F_cur idx_u h2 vs3 →
      arenaClauseRefs h2 ar3 = arenaClauseRefs h2 vs2.arena → gu3[23]? = vs2.glue_used[23]? →
      cref.toNat ∈ arenaClauseRefs h2 ar3 →
      arenaClauseSize ar3 cref.toNat = nsz → arenaClauseGarb ar3 cref.toNat = false →
      ar3[cref.toNat + 3]? = some l0 →
      (∀ l ∈ arenaClauseLits ar3 cref.toNat,
        l ≠ uip.toNat ∧ l ∈ arenaClauseLits vs.arena cref.toNat) →
      (ar3[cref.toNat + 4]?.getD 0#32).toNat < 2 * h2.cur_vars.toNat →
      (∀ q, q < cref.toNat ∨ cref.toNat + 3 + old_sz ≤ q → ar3[q]? = vs2.arena[q]?) →
      (∀ k < nsz, ar3[cref.toNat + 3 + k]? = vs.arena[cref.toNat + 3 + origMap[k]?.getD 0]?) →
      (Eq (h2_real.At hp) ⋆ array (t := i32) h2_real.arena ar3 ⋆
        array (t := i32) h2_real.flags fl3 ⋆
        array (t := i32) h2_real.glue_used gu3 ⋆ R) m3 →
      wp Γ Q X cont m3) :
    wp Γ Q X (otfsHdrShrinkAst hp pArena (cref.setWidth 64 + 3#64) cref
      (BitVec.ofNat 32 old_sz) (BitVec.ofNat 32 nsz) uip cont) m := by
  have h2r_ac : h2_real.arena_cap = h2.arena_cap := by rw [hoom2_eq]; cases h2_real; rfl
  have h2r_mv : h2_real.max_vars = h2.max_vars := by rw [hoom2_eq]; cases h2_real; rfl
  have h2r_cv : h2_real.cur_vars = h2.cur_vars := by rw [hoom2_eq]; cases h2_real; rfl
  have h2r_ar : h2_real.arena = h2.arena := by rw [hoom2_eq]; cases h2_real; rfl
  have h2r_fl : h2_real.flags = h2.flags := by rw [hoom2_eq]; cases h2_real; rfl
  subst har_p; have hmv2 := otfs_hmv ctx.hpr2; have hac2 := otfs_hac ctx.hpr2
  have h2ac : h2_real.arena_cap.toNat = h.arena_cap.toNat := by
    rw [h2r_ac]; exact congrArg BitVec.toNat hac2
  have h2mv : h2_real.max_vars.toNat = h.max_vars.toNat := by
    rw [h2r_mv]; exact congrArg BitVec.toNat hmv2
  have hcv2 := otfs_hcv ctx.hpr2; have hac := ctx.hok.arena_cap_lt
  have har2_len := ctx.hok2.arena_len_arr; have hmv := ctx.hok.max_vars_lt
  unfold dimacsBound at hac hmv; have h3o := ctx.h3o; have h4_old := ctx.h4_old
  have huip_idx : ((uip >>> (1 : BitVec 32)).setWidth 64).toNat < vs2.flags.length := by
    rw [bv32_setWidth64_toNat, otfs_bv32_ushr1_toNat, ctx.hok2.flags_len,
      congrArg BitVec.toNat hmv2]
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
      (ar_a[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h2_real.cur_vars.toNat := by
    intro k hk; rw [hmap_a k hk, h2r_cv, hcv2]
    have hkl : k < origMap.length := by rw [hinv.hlen_map]; exact hk
    rw [List.getElem?_eq_getElem hkl, Option.getD_some]
    exact ctx.hlits _ (hinv.hlt_map _ (List.getElem_mem hkl))
  have har_a_hdr : ar_a[cref.toNat]? = some hdr0 := by
    dsimp only [ar_a, hdr0]; unfold arenaHdr; rw [List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), hinv.hout _ (Or.inl (by omega)),
      List.getElem?_eq_getElem (by rw [har2_len, hac2]; omega), Option.getD_some]
  have har_a_srch : ar_a[cref.toNat + 1]? = some 2#32 := by
    dsimp only [ar_a]; rw [List.getElem?_set_self (by simp [List.length_set, hinv.ar_len]; omega)]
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
  let JSt := BitVec 32 × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
  unfold otfsHdrShrinkAst otfsFlagsAst
  fs
    { try rw [hhdr_eq0] at *; try rw [hhdr_eq0'] at *
      have har_a_eq : ((ar_cur.set (cref.setWidth 64 + 2#64).toNat (BitVec.ofNat 32 nsz)).set
          (cref.setWidth 64 + 1#64).toNat 2#32) = ar_a := by
        dsimp only [ar_a]; rw [BitVec.toNat_add, BitVec.toNat_add, bv32_setWidth64_toNat,
          show (2#64 : BitVec 64).toNat = 2 from rfl, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [har_a_eq] at *
      refine wp_join_state (ts := [i32]) (fun p : JSt => (p.1, ()))
        (fun ⟨hdr_g, fl_g, ar_g, gu_g⟩ m_g =>
          fl_g.length = h2_real.max_vars.toNat ∧ ar_g.length = h.arena_cap.toNat ∧
          gu_g.length = 64 ∧ gu_g[23]? = vs2.glue_used[23]? ∧
          (hdr_g &&& phGarb) = (hdr0 &&& phGarb) ∧
          (hdr_g &&& phShrk) = (hdr0 &&& phShrk) ∧ ar_g[cref.toNat]? = some hdr_g ∧
          (∀ q, q ≠ cref.toNat → ar_g[q]? = ar_a[q]?) ∧
          (Eq (h2_real.At hp) ⋆ array (t := i32) h2_real.arena ar_g ⋆
            array (t := i32) h2_real.flags fl_g ⋆
            array (t := i32) h2_real.glue_used gu_g ⋆ R) m_g)
        ?_ ?_
      · intro _ ⟨hdr_g, fl_g, ar_g, gu_g⟩ m_g
          ⟨hfl_l, har_g_l, hgu_l, hgu_23, hgb_eq, hsh_eq, har0_eq, har_oth, hm_g⟩
        rw [Blocks.get_here]; exact otfs_shrk_bit_wp (h2 := h2_real) (by omega) rfl
          (h2ac ▸ har_g_l.symm) ctx.hvs2_ar (h2ac ▸ h3o) (by omega) hnsz_lt h4_old hgb_eq hsh_eq
          har0_eq har_oth har_a_srch har_a_sz har_a_pad hout_ar_a hlast_old hmap_a
          (by framecalc) cont
          fun ar3 m3 har3_l ⟨_, hgb_f, hsh_f, hhdr3, hsrch3, hsz3, hpad3, hs3, hk3, hout3, hmap3⟩
            hm3 =>
            let P := otfs_hdr_post ctx hnsz3 hnsz_lt hinv (h2r_mv ▸ hfl_l) (h2ac ▸ har3_l) hgb_f
              hsh_f hhdr3 hsrch3 hsz3 hpad3 hs3 hk3 hout3 hmap3
            let vs3 := { vs2 with flags := fl_g, arena := ar3, glue_used := gu_g }
            have hok3 : OtfsLargeOk h2 vs3 :=
              otfsLargeOk_with P.1 (otfsLargeHdrPres_refl h2) P.1.wlen_le P.1.arena_len_arr
                P.1.level_len P.1.flags_len P.1.watch_vec_len P.1.watch_stk_len P.1.wsort_len
                hgu_l
            hcont fl_g ar3 gu_g m3 hok3 (otfs_cutCore_with_gu gu_g P.2.1)
              P.2.2.1 hgu_23 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2.1
              P.2.2.2.2.2.2.2.1 P.2.2.2.2.2.2.2.2 hout3 hmap3 (by framecalc)
      · intro Js hJs; by_cases hred : (hdr0 &&& 4194304#32) ≠ 0#32
        · fsa { exact otfs_glue_tighten_wp (hp := hp) (h2 := h2_real) (vs2 := vs2) (hdr0 := hdr0)
                  (R := array (t := i32) h2_real.glue_used vs2.glue_used ⋆ R) (by omega)
                  (h2ac ▸ har_a_len) (h2ac ▸ by omega) har_a_hdr hnsz3 (by omega) (by framecalc)
                  fun ⟨hdr_g, ar_g⟩ m_g ⟨har_l, hgb, hsh, h0, ho, hm_g⟩ =>
                  hJs (hdr_g, vs2.flags, ar_g, vs2.glue_used) m_g
                    ⟨h2r_mv ▸ ctx.hok2.flags_len, h2ac ▸ har_l, ctx.hok2.glue_used_len, rfl,
                      hgb, hsh, h0, ho, by framecalc⟩ }
        · fsa { have hcv_le2r : h2_real.cur_vars.toNat ≤ h2_real.max_vars.toNat := by
                  rw [h2r_cv, h2r_mv]; exact ctx.hok2.cur_vars_le
                have hcv_32 : h2_real.cur_vars.toNat < 2 ^ 32 := by
                  have := h2mv ▸ hmv; omega
                exact otfs_flags_loop_wp hMark (h := h2_real) (hdr0 := hdr0)
                  (by rw [h2ac]; exact hac) hcv_le2r hcv_32 (by rw [h2ac]; exact har_a_len)
                  (by rw [h2ac]; exact h3o) (by omega) hnsz_lt hlits_a (by framecalc)
                  (by simp_all [ctx.hok2.flags_len]) ctx.hok2.glue_used_len
                  fun fl3 gu3 m' hfl3 hgu3 hgu3_23 hm' =>
                  hJs (hdr0, fl3, ar_a, gu3) m'
                    ⟨hfl3, har_a_len, hgu3, hgu3_23, rfl, rfl, har_a_hdr,
                      fun _ _ => rfl, hm'⟩ } }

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
    (hok3 : OtfsLargeOk h vs3) (hw3 : DeduceCutCoreInvW F0 F_cur cut h vs3) (hoom : h.oom ≠ 0#64)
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
      ar4[cref.toNat + 3]? = vs3.arena[cref.toNat + 3]? →
      ar4[cref.toNat + 4]? = vs3.arena[cref.toNat + 3 + bp]? →
      (∀ q, q < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ q →
        ar4[q]? = vs3.arena[q]?) →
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
      ar4[cref.toNat + 3]? = vs3.arena[cref.toNat + 3]? ∧
      ar4[cref.toNat + 4]? = vs3.arena[cref.toNat + 3 + bp]? ∧
      (∀ q, q < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ q →
        ar4[q]? = vs3.arena[q]?) ∧
      (array (t := i32) h.arena ar4 ⋆ R) m') ?_ ?_
  · intro _ ar4 m' ⟨hok4, hw4, hr4, hg4, hp4, h3, h4, hout, hm'⟩
    rw [Blocks.get_here]; fs { exact hcont ar4 m' hok4 hw4 hr4 hg4 hp4 h3 h4 hout hm' }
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
      obtain ⟨hw4, hok4, hr4, _, hg4, hp4, _⟩ :=
        otfs_cut_swap1 hok3 hw3 hoom hcref3 hng3 hbp_gt hbp_lt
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
      have har4_3 : ar4[cref.toNat + 3]? = vs3.arena[cref.toNat + 3]? := by
        dsimp only [ar4]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      have har4_4 : ar4[cref.toNat + 4]? = vs3.arena[cref.toNat + 3 + bp]? := by
        dsimp only [ar4]; rw [List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by rw [har_len]; omega),
          List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some]
      have hout4 : ∀ q, q < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ q →
          ar4[q]? = vs3.arena[q]? := fun q hq => by
        dsimp only [ar4]; rw [List.getElem?_set_ne (by rcases hq with h1 | h1 <;> omega),
          List.getElem?_set_ne (by rcases hq with h1 | h1 <;> omega)]
      fsa
        { simp only [hcr4_64', hbp_64] at hbp_val h1_val
          exact hJ ar4 _ ⟨hok4, hw4, hr4, hg4, hp4, har4_3, har4_4, hout4, by framecalc⟩ }
    · obtain rfl : bp = 1 := by omega
      fs { exact hJ vs3.arena m ⟨hok3, hw3, rfl, hng3, List.Perm.refl _, rfl, rfl, fun _ _ => rfl,
             hm⟩ }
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
    (hlp' : SparseWatchLargePairs0 h4 { vs4 with watch_stk := wstk' })
    (hm' : (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs { vs4 with watch_stk := wstk' } ⋆ R) m)
    (hPost : ∀ (h5 : FullHdr) (wstk1 : List (BitVec 32)) (m' : Mem 64),
      let vs5 := { vs4 with watch_stk := wstk1 }
      OtfsLargeHdrPres h4 h5 → OtfsLargeOk h5 vs5 → DeduceCutCoreInvW F0 F_cur cut h5 vs5 →
      SparseWatchLargePairs0 h5 vs5 →
      (Eq (h5.At hp) ⋆ ArrSet h5 otfsLargeArrs vs5 ⋆ R) m' → Q (true, ()) m') :
    wp Γ Q X (eFld hp 960 fun ld_cnt => e64 (OpCode.add i64) (Arg.var ld_cnt) (Arg.imm 1)
      fun p_51 => e64 (OpCode.add i64) (Arg.var hp) (Arg.imm 960) fun p_c =>
      Expr.store (Arg.var p_51) (Arg.var p_c) (Expr.ret (Arg.imm true, ()))) m := by
  let h5 := h4.set_otfs_cnt (h4.otfs_cnt + 1#64)
  have hpr5 := otfsLargeHdr_set_otfs_cnt h4 (h4.otfs_cnt + 1#64)
  have hok5 := otfsLargeOk_with (vs' := { vs4 with watch_stk := wstk' }) hok4 hpr5 hok4.wlen_le
    hok4.arena_len_arr hok4.level_len hok4.flags_len hok4.watch_vec_len
    (by rw [show h5.wcap = h4.wcap by cases h4; rfl]; exact hwsl) hok4.wsort_len
    hok4.glue_used_len
  have hcv5 := otfs_hcv hpr5; have hal5 := otfs_hal hpr5
  have hdm5 : h5.dense_mode = h4.dense_mode := congrArg DeduceStaticHdr.dense_mode hpr5.static
  have hmw5 : SparseWatchesInv F_cur h5 vs4.arena vs4.watch_vec wstk' :=
    ⟨fun l hl => hmw'.bounds l (hcv5 ▸ hl), fun l hl => hmw'.pos_off l (hcv5 ▸ hl),
     fun l1 l2 h1 h2 => hmw'.disjoint l1 l2 (hcv5 ▸ h1) (hcv5 ▸ h2),
     fun l hl => hmw'.no_sentinel l (hcv5 ▸ hl), fun l hl => sparseWatchSliceOk_mono
       (hcv5 ▸ Nat.le_refl _) (fun r hr => by unfold arenaClauseRefs at hr ⊢; rwa [hal5])
       (fun _ _ _ => rfl) (hmw'.slices l (hcv5 ▸ hl)),
     by unfold arenaClauseRefs; rw [hal5]; exact hmw'.srch_ok,
     fun l hl => by
       have hp := hmw'.large_pairs_ok l (hcv5 ▸ hl)
       refine ⟨hp.1, fun pr hmem => ⟨hcv5 ▸ (hp.2 pr hmem).1,
         by have hr := (hp.2 pr hmem).2.1; unfold arenaClauseRefs at hr ⊢; rwa [hal5],
         fun ho hng => (hp.2 pr hmem).2.2 (by rw [← ho]; cases h4; rfl) hng⟩⟩⟩
  have hlp5 : SparseWatchLargePairs0 h5 { vs4 with watch_stk := wstk' } := by
    intro hdm0 l hl
    have hp := hlp' (hdm5 ▸ hdm0) l (hcv5.symm ▸ hl)
    exact ⟨hp.1, fun pr hmem => ⟨hcv5 ▸ (hp.2 pr hmem).1,
      by have hr := (hp.2 pr hmem).2.1; unfold arenaClauseRefs at hr ⊢; rwa [hal5],
      fun h0 hng => (hp.2 pr hmem).2.2 h0 hng⟩⟩
  have hw5 := otfs_cutCore_watches (wso' := vs4.wsort) hw4 hpr5 hmw5
  rw [arrSet_unpack_otfsLarge] at hm'
  fs { refine hPost h5 wstk' _ hpr5 hok5 hw5 hlp5 ?_; dsimp only [h5]
       rw [← ArrSet.congr_hdr hpr5.cfg (as := otfsLargeArrs)
         (vs := { vs4 with watch_stk := wstk' }), arrSet_unpack_otfsLarge]; framecalc }
private theorem otfs_watch_loop4_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut off0 sz0 : Nat} {hp : BitVec 64} {h4 : FullHdr}
    {vs4 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {cref l0 ld_l1 : BitVec 32} {J_out : Cont []}
    (hok4 : OtfsLargeOk h4 vs4) (hw4 : DeduceCutCoreInvW F0 F_cur cut h4 vs4)
    (hlp4 : SparseWatchLargePairs0 h4 vs4)
    (hcref4 : cref.toNat ∈ arenaClauseRefs h4 vs4.arena) (hl0 : l0.toNat < 2 * h4.cur_vars.toNat)
    (hld_lt : (ld_l1 &&& 2147483647#32).toNat < 2 * h4.cur_vars.toNat)
    (hslot : ((vs4.arena[cref.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      (vs4.arena[cref.toNat + 3]?.getD 0#32).toNat = l0.toNat ∨
      (vs4.arena[cref.toNat + 4]?.getD 0#32).toNat = l0.toNat)
    (hoff0 : off0 = watchOff vs4.watch_vec l0.toNat) (hsz0 : sz0 = watchSize vs4.watch_vec l0.toNat)
    (hsz2 : 2 ≤ sz0) (hm : (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs vs4 ⋆ R) m)
    (hJ_out : ∀ (wstk' : List (BitVec 32)) (m' : Mem 64), wstk'.length = h4.wcap.toNat →
      SparseWatchesInv F_cur h4 vs4.arena vs4.watch_vec wstk' →
      SparseWatchLargePairs0 h4 { vs4 with watch_stk := wstk' } →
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
      SparseWatchLargePairs0 h4 { vs4 with watch_stk := wstk' } ∧
      (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs { vs4 with watch_stk := wstk' } ⋆ R) m')
    (fun p_nat => (BitVec.ofNat 64 p_nat, ())) (fun p_nat => p_nat - off0) Inv4 ?_ ?_ ?_
  · intro _ _ m' ⟨wstk', h1, h2, h3, h4'⟩; rw [Blocks.get_here]
    fs { exact hJ_out wstk' m' h1 h2 h3 h4' }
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
          ⟨w0, hw0, hflag, _, _, _, _⟩ | ⟨_, w0, cr', hw0, hcr', hflag, _, _, hpre2⟩
        · rw [hp_off1, hcr_ws] at hw0; rw [← Option.some.inj hw0] at hflag
          exact absurd ((bv32_lt_highbit_iff cref).mp (by omega)) hflag
        · rw [hp_off1, hcr_ws] at hcr'; cases Option.some.inj hcr'
          rw [hp_off2] at hw0
          have hp2_64 : (BitVec.ofNat 64 p_nat - (2 : BitVec 64)).toNat = p_nat - 2 := by
            rw [otfs_bv64_sub2_toNat (p := BitVec.ofNat 64 p_nat) (by omega), hp_64]
          have hpre_p : SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat
              (watchOff vs4.watch_vec l0.toNat)
              (p_nat - 2 - watchOff vs4.watch_vec l0.toNat) := by
            rwa [show p_nat - 2 - watchOff vs4.watch_vec l0.toNat = p_nat - off0 - 2 by omega]
          have hflag0 : (w0 &&& 0x80000000#32) = 0#32 := by simpa [pwBinFlag] using hflag
          have hw0'_bin : ((ld_l1 &&& 2147483647#32) &&& pwBinFlag) = 0#32 :=
            bv32_and_litmask_pwBin ld_l1
          obtain ⟨hws', hmw'⟩ := otfs_loop4_hit_watches hwl_le hws_len hw4.watches hl0 hp_ge2
            hp_hi hpre_p hsuf hw0 hflag0 hcr_ws hw0'_bin hld_lt (by omega) hcref4 (fun _ => hslot)
          have hlp' := otfs_loop4_hit_lp hw4.watches hlp4 hl0 hp_ge2 hp_hi hpre_p hsuf hw0 hflag0
            hcr_ws (by simpa [pwBinFlag] using hw0'_bin) hld_lt hcref4 hslot
          fsa { have hws'' : (vs4.watch_stk.set (BitVec.ofNat 64 p_nat - (2 : BitVec 64)).toNat
                    (ld_l1 &&& 2147483647#32)).length = h4.wcap.toNat := by simp [hws_len]
                refine ⟨_, hws'', hp2_64 ▸ hmw', hp2_64 ▸ hlp', ?_⟩
                rw [arrSet_unpack_otfsLarge]; framecalc }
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
    · fsa { exact ⟨vs4.watch_stk, hws_len, hw4.watches, hlp4, hm⟩ }
  · intro B L hB hL; have hpre0 : SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat off0
        (off0 + sz0 - off0) := Nat.add_sub_cancel_left _ _ ▸ hw4.watches.slices l0.toNat hl0
    have hsuf0 : SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat (off0 + sz0)
        (off0 + sz0 - (off0 + sz0)) := by rw [Nat.sub_self]; exact .empty
    fs { exact ⟨rfl, by omega, Nat.le_refl _, hpre0, hsuf0⟩ }
private theorem otfs_loop4_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {hp pArena : BitVec 64} {h4 : FullHdr}
    {vs4 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {cref l0 : BitVec 32}
    (hok4 : OtfsLargeOk h4 vs4) (hw4 : DeduceCutCoreInvW F0 F_cur cut h4 vs4)
    (hlp4 : SparseWatchLargePairs0 h4 vs4)
    (hcref4 : cref.toNat ∈ arenaClauseRefs h4 vs4.arena)
    (_hng4 : arenaClauseGarb vs4.arena cref.toNat = false) (hl0 : l0.toNat < 2 * h4.cur_vars.toNat)
    (hl1_bd : (vs4.arena[cref.toNat + 4]?.getD 0#32).toNat < 2 * h4.cur_vars.toNat)
    (hslot : ((vs4.arena[cref.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      (vs4.arena[cref.toNat + 3]?.getD 0#32).toNat = l0.toNat ∨
      (vs4.arena[cref.toNat + 4]?.getD 0#32).toNat = l0.toNat)
    (hm : (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs vs4 ⋆ R) m) (har_p : pArena = h4.arena)
    (hPost : ∀ (h5 : FullHdr) (wstk' : List (BitVec 32)) (m' : Mem 64),
      let vs5 := { vs4 with watch_stk := wstk' }
      OtfsLargeHdrPres h4 h5 → OtfsLargeOk h5 vs5 → DeduceCutCoreInvW F0 F_cur cut h5 vs5 →
      SparseWatchLargePairs0 h5 vs5 →
      (Eq (h5.At hp) ⋆ ArrSet h5 otfsLargeArrs vs5 ⋆ R) m' → Q (true, ()) m') :
    wp Γ Q X (otfsLoop4Ast hp pArena (cref.setWidth 64 + 3#64) l0 cref) m := by
  subst har_p; have hac := hok4.arena_cap_lt; have har_len := hok4.arena_len_arr
  have hal := hok4.arena_len_le; have hwv_len := hok4.watch_vec_len
  have hws_len := hok4.watch_stk_len; have hcv_le := hok4.cur_vars_le; have hwc := hok4.wcap_lt
  have hmv := hok4.max_vars_lt; unfold dimacsBound at hac hmv hwc
  have hwf := hw4.arena.refs_wf cref.toNat hcref4
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf22 := hwf.2.2.1; have hwf3 := hwf.2.2.2.1
  have hcr4_64 := otfs_bv_idx3_64 cref 1 (by omega) (by decide)
  have hcr4_bd : (cref.setWidth 64 + 3#64 + 1#64).toNat < vs4.arena.length := by
    rw [show (1#64 : BitVec 64) = (1#32 : BitVec 32).setWidth 64 from rfl, hcr4_64, har_len]; omega
  have hld_lt : (vs4.arena[cref.toNat + 4]'(by rw [har_len]; omega) &&&
      2147483647#32).toNat < 2 * h4.cur_vars.toNat := by
    have hld_eq : vs4.arena[cref.toNat + 4]'(by rw [har_len]; omega) =
        vs4.arena[cref.toNat + 4]?.getD 0#32 := by
      rw [List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some]
    have hle : (vs4.arena[cref.toNat + 4]?.getD 0#32 &&& 2147483647#32).toNat ≤
        (vs4.arena[cref.toNat + 4]?.getD 0#32).toNat := by
      rw [BitVec.toNat_and, show (2147483647#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_le _ _
    rw [hld_eq]; exact Nat.lt_of_le_of_lt hle hl1_bd
  have hcr4_64' : (cref.setWidth 64 + 3#64 + 1#64).toNat = cref.toNat + 4 := by
    rw [show (1#64 : BitVec 64) = (1#32 : BitVec 32).setWidth 64 from rfl, hcr4_64]
  rw [arrSet_unpack_otfsLarge] at hm; unfold otfsLoop4Ast
  fs
    { refine wp_join_state0 (α := List (BitVec 32)) (fun wstk' m' => wstk'.length = h4.wcap.toNat ∧
        SparseWatchesInv F_cur h4 vs4.arena vs4.watch_vec wstk' ∧
        SparseWatchLargePairs0 h4 { vs4 with watch_stk := wstk' } ∧
        (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs { vs4 with watch_stk := wstk' } ⋆ R) m') ?_ ?_
      · intro _ wstk' m' ⟨hwsl, hmw', hlp', hm'⟩
        rw [Blocks.get_here]; exact otfs_cnt_step_wp hok4 hw4 hwsl hmw' hlp' hm' hPost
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
                SparseWatchLargePairs0 h4 { vs4 with watch_stk := wstk' } ∧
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
                       exact otfs_watch_loop4_wp hok4 hw4 hlp4 hcref4 hl0 hld_lt hslot rfl rfl
                         hsz2 hm_pack fun wstk' m' h1 h2 h3 h4' =>
                           hJ_out wstk' m' ⟨h1, h2, h3, h4'⟩))
                · sym => fsteps_nogrp; all_goals ftactic => (first
                    | (exfalso; simp only [hsz_mod, show (2 : BitVec 64).toNat = 2 from rfl] at *
                       omega)
                    | exact hJ_out vs4.watch_stk m ⟨hws_len, hw4.watches, hlp4, hm_pack⟩) }
        · fsa { exact hJ_cnt vs4.watch_stk m ⟨hws_len, hw4.watches, hlp4, hm_pack⟩ } }
/-! ## 6. Tail Composition & Full `kissat_large_on_the_fly_strengthen_wp` -/
private theorem otfsActCnt_eq_zero_add (lvl ar : List (BitVec 32)) (cref : Nat) :
    ∀ m, (∀ k, 2 ≤ k → k < 2 + m →
      (lvl[(ar[cref + 3 + k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) →
      otfsActCnt lvl ar cref (2 + m) = 0
  | 0, _ => otfsActCnt_two lvl ar cref
  | m + 1, h => by
    have hs := otfsActCnt_succ (lvl := lvl) (arena := ar) (cref := cref) (j := 2 + m) (by omega)
    have hz := h (2 + m) (by omega) (by omega)
    have ih := otfsActCnt_eq_zero_add lvl ar cref m (fun k hk1 hk2 => h k hk1 (by omega))
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, hs, ih, Nat.zero_add, ite_eq_right (by omega)]

private def otfsShrinkTailAst (hp pArena pLevel : BitVec 64) (cref l0 uip : BitVec 32)
    (old_sz : Nat) : Expr Val Cont [.bool] :=
  otfsLoop2Ast pArena pLevel (cref.setWidth 64 + 3#64) (BitVec.ofNat 32 old_sz) fun p =>
    otfsHdrShrinkAst hp pArena (cref.setWidth 64 + 3#64) cref (BitVec.ofNat 32 old_sz) p.snd.fst uip
      (otfsSwapBpAst pArena (cref.setWidth 64 + 3#64) p.snd.snd.fst
        (otfsLoop4Ast hp pArena (cref.setWidth 64 + 3#64) l0 cref))
private theorem otfs_shrink_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u old_sz : Nat} {hp pArena pLevel : BitVec 64}
    {h h2 h2_real : FullHdr} {vs vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {cref l0 uip bl_max l1 : BitVec 32}
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (ctx : OtfsTailCtx F0 F_cur cut idx_u old_sz h h2 vs vs2 cref l0 uip)
    (hoom2_eq : h2 = h2_real.set_oom 1#64)
    (hact_ge : 3 ≤ 1 + otfsActCnt vs.level vs.arena cref.toNat old_sz)
    (hs01 : (l0 = vs.arena[cref.toNat + 3]?.getD 0#32 ∧ vs.arena[cref.toNat + 4]?.getD 0#32 = uip) ∨
      (l0 = vs.arena[cref.toNat + 4]?.getD 0#32 ∧ vs.arena[cref.toNat + 3]?.getD 0#32 = uip))
    (hl0_lt : l0.toNat < 2 * h.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat)
    (hmax_inv : OtfsMaxLvlInv vs.arena vs.level cref.toNat old_sz bl_max l1)
    (hex2 : SparseWatchLargePairs0Except h2_real vs2 cref.toNat
      (fun l => l = l0.toNat ∨ l = l1.toNat))
    (har_p : pArena = h2_real.arena) (hlv_p : pLevel = h2_real.level)
    (hm2 : (Eq (h2_real.At hp) ⋆ ArrSet h2_real otfsLargeArrs vs2 ⋆ R) m2)
    (hPost : ∀ (h5 : FullHdr) (fl3 ar4 wstk5 gu3 : List (BitVec 32)) (m5 : Mem 64),
      let vs5 := { vs2 with flags := fl3, arena := ar4, watch_stk := wstk5, glue_used := gu3 }
      OtfsLargeHdrPres h2_real h5 → OtfsLargeOk h5 vs5 → DeduceCutCoreInvW F0 F_cur idx_u h5 vs5 →
      SparseWatchLargePairs0 h5 vs5 →
      arenaClauseRefs h5 ar4 = arenaClauseRefs h vs.arena → gu3[23]? = vs2.glue_used[23]? →
      (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
        arenaClauseGarb ar4 r = arenaClauseGarb vs.arena r) →
      cref.toNat ∈ arenaClauseRefs h5 ar4 →
      arenaClauseGarb ar4 cref.toNat = false → (∀ l ∈ arenaClauseLits ar4 cref.toNat,
        l ≠ uip.toNat ∧ l ∈ arenaClauseLits vs.arena cref.toNat) →
      (Eq (h5.At hp) ⋆ ArrSet h5 otfsLargeArrs vs5 ⋆ R) m5 → Q (true, ()) m5) :
    wp Γ Q X (otfsShrinkTailAst hp pArena pLevel cref l0 uip old_sz) m2 := by
  have h2r_ar : h2_real.arena = h2.arena := by rw [hoom2_eq]; cases h2_real; rfl
  have h2r_lv : h2_real.level = h2.level := by rw [hoom2_eq]; cases h2_real; rfl
  have h2r_cv : h2_real.cur_vars = h2.cur_vars := by rw [hoom2_eq]; cases h2_real; rfl
  have h2r_al : h2_real.arena_len = h2.arena_len := by rw [hoom2_eq]; cases h2_real; rfl
  have h2r_dm : h2_real.dense_mode = h2.dense_mode := by rw [hoom2_eq]; cases h2_real; rfl
  have hbl_pos : 0 < bl_max.toNat := by
    rcases Nat.eq_zero_or_pos bl_max.toNat with h0 | hpos
    · have hzb : bl_max = 0#32 := BitVec.eq_of_toNat_eq h0
      have h4_old := ctx.h4_old
      have hz_cnt := otfsActCnt_eq_zero_add vs.level vs.arena cref.toNat (old_sz - 2)
        (fun k hk1 hk2 => hmax_inv.1 hzb k hk1 (by omega))
      rw [show 2 + (old_sz - 2) = old_sz by omega] at hz_cnt; omega
    · exact hpos
  obtain ⟨j_max, hj2, hj_lt, hl1_eq, hbl_eq, hmax_lt, hmax_le⟩ := hmax_inv.2 hbl_pos
  subst har_p; subst hlv_p; rw [arrSet_unpack_otfsLarge] at hm2; unfold otfsShrinkTailAst
  refine otfs_loop2_wp (h2 := h2_real) (pArena := h2_real.arena) (pLevel := h2_real.level)
    (m := m2) ctx.hok ctx.h3o ctx.h4_old hs01 ctx.hvs2_ar ctx.hlits
    (by rw [← ctx.hvs2_lvl]; framecalc) rfl rfl
    _ fun _ nsz bp bl_v ar_cur origMap m3 hinv hnsz_lt _ hbp2 hbp_inv hm3 => by
    have hnsz3 : 3 ≤ nsz := hinv.hact ▸ hact_ge
    refine otfs_hdr_wp hMark ctx hoom2_eq (m := m3) hnsz3 hnsz_lt hinv (by framecalc) rfl _
      fun fl3 ar3 gu3 m3' hok3 hw3 hrefs3 hgu3_23 hcref3 hsz3 hng3 har3_l0 hlits3 _ hout3
        hmap3 hm3' => by
        have hbp_ge1 : 1 ≤ bp := (hbp2 (by omega)).1
        have hbp_lt : bp < arenaClauseSize ar3 cref.toNat := by rw [hsz3]; exact (hbp2 (by omega)).2
        dsimp only
        refine otfs_swap_bp_wp (pArena := h2_real.arena) (m := m3') hok3 hw3 ctx.hoom2 hcref3 hng3
          hbp_ge1 hbp_lt (by rw [← h2r_ar]; framecalc) h2r_ar _
          fun ar4 m4 hok4 hw4 hrefs4 hng4 hperm4 har4_3_s har4_bp_s hout4 hm4 => by
            have hcv2 := otfs_hcv ctx.hpr2
            let vs3 := { vs2 with flags := fl3, arena := ar3, glue_used := gu3 }
            obtain ⟨jb, hjb2, hjb_map, hjb_lv, _, hjb_all⟩ := hbp_inv (by omega)
            have hjb_in : jb ∈ origMap := List.mem_of_getElem? hjb_map
            have hjb_lt : jb < old_sz := hinv.hlt_map jb hjb_in
            have hj_in : j_max ∈ origMap :=
              hinv.hcov j_max hj2 hj_lt (by rw [← hl1_eq, ← hbl_eq]; exact hbl_pos)
            have hbl_eq' : bl_max =
                vs.level[(vs.arena[cref.toNat + 3 + j_max]?.getD 0#32).toNat / 2]?.getD 0#32 := by
              rw [← hl1_eq]; exact hbl_eq
            have hjb_eq_jmax : jb = j_max := by
              rcases Nat.lt_trichotomy jb j_max with hlt | heq | hgt
              · have h1 := hmax_lt jb hjb2 hlt
                have h2 := (hjb_all j_max hj_in hj2).2 (Nat.le_of_lt hlt)
                rw [← hjb_lv] at h1; rw [← hbl_eq'] at h2; omega
              · exact heq
              · have h1 := (hjb_all j_max hj_in hj2).1 hgt
                have h2 := hmax_le jb (Nat.le_of_lt hgt) hjb_lt
                rw [← hbl_eq'] at h1; rw [← hjb_lv] at h2; omega
            rw [hjb_eq_jmax] at hjb_map
            have har3_bp : ar3[cref.toNat + 3 + bp]? = some l1 := by
              rw [hmap3 bp (hbp2 (by omega)).2, hjb_map, Option.getD_some, hl1_eq,
                List.getElem?_eq_getElem (by rw [ctx.hok.arena_len_arr]; have := ctx.h3o; omega),
                Option.getD_some]
            have har4_3 : ar4[cref.toNat + 3]? = some l0 := har4_3_s.trans har3_l0
            have har4_4 : ar4[cref.toNat + 4]? = some l1 := har4_bp_s.trans har3_bp
            have hex2_mid : SparseWatchLargePairs0Except h2 vs2 cref.toNat
                (fun l => l = l0.toNat ∨ l = l1.toNat) := fun hdm l hl => by
              have hp := hex2 (h2r_dm ▸ hdm) l (h2r_cv.symm ▸ hl)
              exact ⟨hp.1, fun pr hmem => ⟨h2r_cv ▸ (hp.2 pr hmem).1,
                by have hr := (hp.2 pr hmem).2.1; unfold arenaClauseRefs at hr ⊢; rwa [← h2r_al],
                (hp.2 pr hmem).2.2⟩⟩
            have hex4_mid := otfs_except_arena_upd ctx.hw2 rfl rfl rfl (hrefs4.trans hrefs3)
              ctx.hcref2 ctx.hng2 (fun q hq => by
                rw [ctx.hsz2] at hq
                have hq3 : q < cref.toNat ∨
                    cref.toNat + 3 + arenaClauseSize ar3 cref.toNat ≤ q := by
                  rw [hsz3]; exact hq.elim Or.inl (fun h1 => Or.inr (by omega))
                exact (hout4 q hq3).trans (hout3 q hq)) hex2_mid
            have hex4 : SparseWatchLargePairs0Except h2_real { vs2 with arena := ar4 } cref.toNat
                (fun l => l = l0.toNat ∨ l = l1.toNat) := fun hdm l hl => by
              have hp := hex4_mid (h2r_dm.symm ▸ hdm) l (h2r_cv ▸ hl)
              exact ⟨hp.1, fun pr hmem => ⟨h2r_cv.symm ▸ (hp.2 pr hmem).1,
                by have hr := (hp.2 pr hmem).2.1; unfold arenaClauseRefs at hr ⊢; rwa [h2r_al],
                (hp.2 pr hmem).2.2⟩⟩
            have hex4_v4 : SparseWatchLargePairs0Except h2_real { vs3 with arena := ar4 }
                cref.toNat (fun l => l = l0.toNat ∨ l = l1.toNat) :=
              fun hdm l hl => hex4 hdm l hl
            obtain ⟨hw4_real, hlp4⟩ :=
              otfs_restore_after_swap_bp hoom2_eq hw4 hex4_v4 har4_3 har4_4
            have hok4_real : OtfsLargeOk h2_real { vs3 with arena := ar4 } := by
              have hal2r : h2_real.arena_len = h2.arena_len := h2r_al
              have hac2r : h2_real.arena_cap = h2.arena_cap := by
                rw [hoom2_eq]; cases h2_real; rfl
              have hmv2r : h2_real.max_vars = h2.max_vars := by
                rw [hoom2_eq]; cases h2_real; rfl
              have hwc2r : h2_real.wcap = h2.wcap := by rw [hoom2_eq]; cases h2_real; rfl
              have hwl2r : h2_real.wlen = h2.wlen := by rw [hoom2_eq]; cases h2_real; rfl
              have hcv_le2r : h2_real.cur_vars.toNat ≤ h2_real.max_vars.toNat := by
                rw [h2r_cv, hmv2r]; exact hok4.cur_vars_le
              have hte2r : h2_real.trail_end = h2.trail_end := by
                rw [hoom2_eq]; cases h2_real; rfl
              exact {
                max_vars_lt := hmv2r ▸ hok4.max_vars_lt
                arena_cap_lt := hac2r ▸ hok4.arena_cap_lt
                wcap_lt := hwc2r ▸ hok4.wcap_lt
                cur_vars_le := hcv_le2r
                trail_end_le := by rw [hte2r, h2r_cv]; exact hok4.trail_end_le
                arena_len_le := hac2r ▸ hal2r ▸ hok4.arena_len_le
                wlen_le := hwl2r ▸ hwc2r ▸ hok4.wlen_le
                arena_len_arr := hac2r ▸ hok4.arena_len_arr
                level_len := hmv2r ▸ hok4.level_len
                flags_len := hmv2r ▸ hok4.flags_len
                watch_vec_len := hmv2r ▸ hok4.watch_vec_len
                watch_stk_len := hwc2r ▸ hok4.watch_stk_len
                wsort_len := hmv2r ▸ hok4.wsort_len
                glue_used_len := hok4.glue_used_len }
            have hcref4_real : cref.toNat ∈ arenaClauseRefs h2_real ar4 := by
              have hr := hrefs4 ▸ hcref3; unfold arenaClauseRefs at hr ⊢; rwa [h2r_al]
            have hl1_bd : (ar4[cref.toNat + 4]?.getD 0#32).toNat < 2 * h2_real.cur_vars.toNat := by
              rw [har4_4, Option.getD_some, h2r_cv, hcv2]; exact hl1_lt
            have hslot : ((ar4[cref.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
                (ar4[cref.toNat + 3]?.getD 0#32).toNat = l0.toNat ∨
                (ar4[cref.toNat + 4]?.getD 0#32).toNat = l0.toNat := fun _ =>
              Or.inl (by rw [har4_3, Option.getD_some])
            refine otfs_loop4_wp (hp := hp) (pArena := h2_real.arena)
              (vs4 := { vs3 with arena := ar4 }) hok4_real hw4_real hlp4 hcref4_real hng4
              (by rw [h2r_cv, hcv2]; exact hl0_lt) hl1_bd hslot
              (by rw [arrSet_unpack_otfsLarge, ctx.hvs2_lvl, h2r_ar, h2r_lv]
                  dsimp only [vs3]; framecalc) rfl
              fun h5 wstk5 m5 hpr5 hok5 hw5 hlp5 hm5 => by
                let vs5 := { vs2 with flags := fl3, arena := ar4, watch_stk := wstk5,
                                      glue_used := gu3 }
                have hrefs5 : arenaClauseRefs h5 ar4 = arenaClauseRefs h vs.arena := by
                  have ha5 := otfs_hal hpr5
                  exact (show arenaClauseRefs h5 ar4 = arenaClauseRefs h2 ar4 by
                    unfold arenaClauseRefs; rw [ha5, h2r_al]).trans ((hrefs4.trans hrefs3).trans
                    ctx.hrefs_v12)
                have hcref5 : cref.toNat ∈ arenaClauseRefs h5 ar4 :=
                  hrefs5 ▸ ctx.hrefs_v12 ▸ hrefs3 ▸ hcref3
                have hsub4 : ∀ l ∈ arenaClauseLits ar4 cref.toNat,
                    l ≠ uip.toNat ∧ l ∈ arenaClauseLits vs.arena cref.toNat :=
                  fun l hl => hlits3 l (hperm4.mem_iff.mp hl)
                have hng_oth : ∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
                    arenaClauseGarb ar4 r = arenaClauseGarb vs.arena r :=
                  otfs_garb_pres_of_out ctx.hw ctx.hcref (fun q hq => by
                    have h3o := ctx.h3o
                    have hsz0 : arenaClauseSize vs.arena cref.toNat = old_sz := by
                      rw [← ctx.hsz2]; unfold arenaClauseSize; rw [ctx.hvs2_ar]
                      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                    rw [hsz0] at hq
                    have hq3 :
                        q < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize ar3 cref.toNat ≤ q := by
                      rw [hsz3]; exact hq.elim Or.inl (fun h1 => Or.inr (by omega))
                    refine (hout4 q hq3).trans ((hout3 q hq).trans ?_)
                    rw [ctx.hvs2_ar, List.getElem?_set_ne (by omega),
                      List.getElem?_set_ne (by omega)])
                have hok5' := otfsLargeOk_with (vs' := vs5) hok5 (otfsLargeHdrPres_refl h5)
                  hok5.wlen_le hok5.arena_len_arr hok5.level_len hok5.flags_len hok5.watch_vec_len
                  hok5.watch_stk_len hok5.wsort_len hok5.glue_used_len
                rw [arrSet_unpack_otfsLarge] at hm5
                exact hPost h5 fl3 ar4 wstk5 gu3 m5 hpr5 hok5' hw5 hlp5 hrefs5 hgu3_23
                  hng_oth hcref5 hng4 hsub4 (by rw [arrSet_unpack_otfsLarge]; framecalc)
private theorem otfs_cref_mask_30 {cref : BitVec 32} (hlt30 : cref.toNat < 2 ^ 30) :
    (cref &&& 0xC0000000#32) = 0#32 := by
  ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases h30 : 30 ≤ i
  · rw [BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt30
        (Nat.pow_le_pow_right (by decide) h30))]
    simp
  · have hm : (0xC0000000#32 : BitVec 32)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit,
        Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod,
        show (0xC0000000#32 : BitVec 32).toNat = 2 ^ 30 * 3 from rfl,
        show (2 ^ 30 * 3 : Nat) = 2 ^ i * (2 * (2 ^ (29 - i) * 3)) by
          have hi30 : i + 1 + (29 - i) = 30 := by omega
          rw [← hi30, Nat.pow_add, Nat.pow_add, Nat.pow_one]; ac_rfl,
        Nat.mul_div_right _ (Nat.two_pow_pos i), Nat.mul_mod_right]
      rfl
    simp [hm]

private theorem otfs_oom_fail_witness {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx_u : Nat} {hp : BitVec 64} {h h1 h_p : FullHdr} {vs vs1 : ArrVals}
    {R : Mem 64 → Prop} {cref l1 : BitVec 32} {wv2 ws2 wso2 : List (BitVec 32)}
    {Q : Post [.bool]} {m_p' : Mem 64}
    (hok : OtfsLargeOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hiu_cut : idx_u < cut)
    (hpr_hp : OtfsLargeHdrPres h h_p) (hpr1 : OtfsLargeHdrPres h h1)
    (hpr_p : OtfsLargeHdrPres h1 h_p) (hoom_p : h_p.oom = h1.oom)
    (hw1 : DeduceCutCoreInvW F0 F_cur cut h1 vs1)
    (hlp1 : SparseWatchLargePairs0 h1 vs1)
    (hwl2 : h_p.wlen.toNat ≤ h_p.wcap.toNat) (hmv1 : h1.max_vars = h.max_vars)
    (hwc1 : h1.wcap = h.wcap) (hwv2 : wv2.length = 4 * h1.max_vars.toNat)
    (hws2 : ws2.length = h1.wcap.toNat) (hwso2 : wso2.length = 2 * h1.max_vars.toNat)
    (hl1_lt : l1.toNat < 2 * h.cur_vars.toNat) (hvs1_ar : vs1.arena = vs.arena)
    (hlay2_p : WatchStackLayout h_p wv2 ws2)
    (hokF_p : false = false → l1.toNat < 2 * h1.cur_vars.toNat →
      watchSize wv2 l1.toNat = watchSize vs1.watch_vec l1.toNat ∧
      ∀ k < watchSize vs1.watch_vec l1.toNat,
        ws2[watchOff wv2 l1.toNat + k]? = vs1.watch_stk[watchOff vs1.watch_vec l1.toNat + k]?)
    (hoth_p : ∀ l < 2 * h1.cur_vars.toNat, l ≠ l1.toNat →
      watchSize wv2 l = watchSize vs1.watch_vec l ∧
      ∀ k < watchSize vs1.watch_vec l,
        ws2[watchOff wv2 l + k]? = vs1.watch_stk[watchOff vs1.watch_vec l + k]?)
    (hm_p' : (Eq ((h_p.set_oom 1#64).At hp) ⋆ ArrSet (h_p.set_oom 1#64) otfsLargeArrs
      { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 } ⋆ R) m_p')
    (hPost_h : OtfsPostH F0 F_cur idx_u hp h vs R cref Q) : Q (false, ()) m_p' := by
  have hcv1 := otfs_hcv hpr1
  have hslices_f : ∀ l < 2 * h1.cur_vars.toNat,
      watchSize wv2 l = watchSize vs1.watch_vec l ∧
      ∀ k < watchSize vs1.watch_vec l,
        ws2[watchOff wv2 l + k]? = vs1.watch_stk[watchOff vs1.watch_vec l + k]? :=
    fun l hl => by
      by_cases hll : l = l1.toNat
      · subst hll; exact hokF_p rfl (by rw [hcv1]; exact hl1_lt)
      · exact hoth_p l hl hll
  have hw1_ar : SparseWatchesInv F_cur h1 vs.arena vs1.watch_vec vs1.watch_stk :=
    hvs1_ar ▸ hw1.watches
  have hmw_f := sparseWatchesInv_of_defrag hw1_ar (h' := h_p)
    (congrArg DeduceStaticHdr.cur_vars hpr_p.static)
    (congrArg DeduceStaticHdr.arena_len hpr_p.static) hlay2_p hslices_f hoom_p
  have hlp_f : SparseWatchLargePairs0 h vs →
      SparseWatchLargePairs0 h_p
        { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 } :=
    fun _ hdm l hl => by
      have hcv_p : h_p.cur_vars = h1.cur_vars := congrArg DeduceStaticHdr.cur_vars hpr_p.static
      have hal_p : h_p.arena_len = h1.arena_len := congrArg DeduceStaticHdr.arena_len hpr_p.static
      have hdm_p : h_p.dense_mode = h1.dense_mode :=
        congrArg DeduceStaticHdr.dense_mode hpr_p.static
      have hp_ := hlp1 (hdm_p ▸ hdm) l (hcv_p ▸ hl)
      have hcongr := arenaWatchLargePairs_congr_slice
        (w1 := ws2) (w2 := vs1.watch_stk) (p1 := watchOff wv2 l)
        (p2 := watchOff vs1.watch_vec l) (rem := watchSize vs1.watch_vec l)
        (hslices_f l (hcv_p ▸ hl)).2
      rw [(hslices_f l (hcv_p ▸ hl)).1, hcongr]
      exact ⟨hp_.1, fun pr hmem => ⟨hcv_p ▸ (hp_.2 pr hmem).1,
        by have hr := (hp_.2 pr hmem).2.1
           unfold arenaClauseRefs at hr ⊢; dsimp only
           rw [← hal_p, hvs1_ar] at hr; exact hr,
        fun hoom hng => hvs1_ar ▸ (hp_.2 pr hmem).2.2 hoom (hvs1_ar ▸ hng)⟩⟩
  exact otfs_oom_post hok hw hiu_cut hpr_hp hwl2 (hmv1 ▸ hwv2)
    (hwc1 ▸ hws2) (hmv1 ▸ hwso2) hmw_f hlp_f hm_p' hPost_h

public theorem kissat_large_on_the_fly_strengthen_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec) :
    ∀ a m Q X, largeOtfsSpec a m Q X → Func.wp Γ kissat_large_on_the_fly_strengthen_body a m Q X
    := by
  rintro ⟨hp, cref, uip, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, idx_u, h, vs, R, hok, hw, hlp, hcref, hng,
    huip_lt, hiu_cut, ht_u, hr_u, hlu_eq, hent_orig, hm, hPost⟩
  have hiu_te := Nat.lt_of_lt_of_le hiu_cut hw.cut_le
  let hPost_h : OtfsPostH F0 F_cur idx_u hp h vs R cref Q :=
    fun ok h' fl' ar' wv' ws' wso' m' h1 h2 h3 hlp' h4 hng_oth h5 hm' =>
      hPost ok h' fl' ar' wv' ws' wso' vs.glue_used m' h1 h2 h3 h4 rfl (hlp' hlp) hng_oth h5 hm'
  have hret_false_id := otfs_ret_false_id hok hw hiu_cut hm hPost_h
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
                      (by framecalc) _ fun _ bl_max l1 hl1_lt _ hmax_inv => by
                        have hbl_pos : 0 < bl_max.toNat := by
                          rcases Nat.eq_zero_or_pos bl_max.toNat with h0 | hpos
                          · have hzb : bl_max = 0#32 := BitVec.eq_of_toNat_eq h0
                            have hz_cnt := otfsActCnt_eq_zero_add vs.level vs.arena cref.toNat
                              (old_sz - 2) (fun k hk1 hk2 => hmax_inv.1 hzb k hk1 (by omega))
                            rw [show 2 + (old_sz - 2) = old_sz by omega] at hz_cnt; omega
                          · exact hpos
                        obtain ⟨j_max, hj2, hj_lt, hl1_eq, _, _, _⟩ := hmax_inv.2 hbl_pos
                        have hm_p1 : (Eq (h.At hp) ⋆ ArrSet h otfsLargeArrs vs ⋆ R) m1 := by
                          rw [arrSet_unpack_otfsLarge]; exact hm
                        refine otfs_wstack_ensure2_wp hDefrag hok hw hiu_cut hm_p1 hPost_h _
                          fun h1 wv1 ws1 wso1 m1 hpr1 hok1 hw1 hlp1_imp hm1 => by
                          have hlp1 := hlp1_imp hlp
                          let vs1 := { vs with watch_vec := wv1, watch_stk := ws1, wsort := wso1 }
                          have hal1 := otfs_hal hpr1; have hmv1 := otfs_hmv hpr1
                          have hcv1 := otfs_hcv hpr1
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
                                have hl0_mask_lt : (l0 &&& pwLitMask).toNat < 2 * h1.cur_vars.toNat
                                  := by
                                  have hle : (l0 &&& pwLitMask).toNat ≤ l0.toNat := by
                                    rw [pwLitMask, BitVec.toNat_and,
                                      show (2147483647#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
                                      Nat.and_two_pow_sub_one_eq_mod]
                                    exact Nat.mod_le _ _
                                  rw [hcv1]; omega
                                have hcr_lt1 : cref.toNat < 0x80000000 := by
                                  have := hwf.2.2.1; have := hok.arena_len_le; omega
                                obtain ⟨_, _, hnot_in⟩ :=
                                  otfs_l1_not_watched hok1 hw1 hlp1 hcref1 hng
                                  hj2 hj_lt hl1_eq (by rw [hcv1]; exact hl1_lt) hs01
                                have hok_p := otfsLargeOk_with (vs' := vs_p) hok1 hpr_p hwl2
                                  hok1.arena_len_arr hok1.level_len hok1.flags_len hwv2 hws2 hwso2
                                have hcr_bin0 : (cref &&& pwBinFlag) = 0#32 :=
                                  (bv32_lt_highbit_iff cref).mp
                                    (by have := hok.arena_len_le; omega)
                                have hpairs_p := otfs_except_of_push_large (wso' := wso2)
                                  hw1.watches hlp1
                                  (congrArg DeduceStaticHdr.cur_vars hpr_p.static)
                                  (congrArg DeduceStaticHdr.arena_len hpr_p.static)
                                  (congrArg DeduceStaticHdr.dense_mode hpr_p.static)
                                  (by rw [hcv1]; exact hl1_lt) hcref1 hl0_mask_lt hcr_bin0 hs01
                                  hnot_in hoth_p hsz_p hpref_p hw0_p (hw1_p rfl)
                                let h_p_mid := h_p.set_oom 1#64
                                have hpr_pmid := otfsLargeHdr_set_oom h_p 1#64
                                have hoom_pmid : h_p_mid.oom = 1#64 := by cases h1; rfl
                                have hcv_pm : h_p_mid.cur_vars = h_p.cur_vars := by cases h1; rfl
                                have hal_pm : h_p_mid.arena_len = h_p.arena_len := by cases h1; rfl
                                have hdm_pm : h_p_mid.dense_mode = h_p.dense_mode := by
                                  cases h1; rfl
                                have hwl_pm : h_p_mid.wlen = h_p.wlen := by cases h1; rfl
                                have hcv_p1 : h_p_mid.cur_vars = h1.cur_vars :=
                                  hcv_pm.trans (congrArg DeduceStaticHdr.cur_vars hpr_p.static)
                                have hal_p1 : h_p_mid.arena_len = h1.arena_len :=
                                  hal_pm.trans (congrArg DeduceStaticHdr.arena_len hpr_p.static)
                                have hmw_pmid : SparseWatchesInv F_cur h_p_mid vs_p.arena
                                    vs_p.watch_vec vs_p.watch_stk :=
                                  { bounds := fun l hl => hwl_pm ▸ hlay2_p.bounds l (hcv_pm ▸ hl)
                                    pos_off := fun l hl => hlay2_p.pos_off l (hcv_pm ▸ hl)
                                    disjoint := fun l1 l2 a1 a2 =>
                                      hlay2_p.disjoint l1 l2 (hcv_pm ▸ a1) (hcv_pm ▸ a2)
                                    no_sentinel := fun l hl =>
                                      hlay2_p.no_sentinel l (hcv_pm ▸ hl)
                                    slices := fun l hl => by
                                      rw [hcv_p1] at hl
                                      have hrefs_p1 : ∀ r ∈ arenaClauseRefs h1 vs_p.arena,
                                          r ∈ arenaClauseRefs h_p_mid vs_p.arena := fun r hr => by
                                        unfold arenaClauseRefs at hr ⊢; rwa [hal_p1]
                                      by_cases hle : l = l1.toNat
                                      · subst hle; rw [hsz_p]
                                        have hpre_p := sparseWatchSliceOk_reloc
                                          (by rw [hcv_p1]; exact Nat.le_refl _) hrefs_p1 hpref_p
                                          (hw1.watches.slices l1.toNat hl)
                                        exact sparseWatchSliceOk_append_large hpre_p hw0_p
                                          (hw1_p rfl)
                                          (by simpa [pwBinFlag] using bv32_and_litmask_pwBin l0)
                                          hcr_lt1 (hrefs_p1 _ hcref1)
                                      · obtain ⟨hsz', hk'⟩ := hoth_p l hl hle
                                        rw [hsz']
                                        exact sparseWatchSliceOk_reloc
                                          (by rw [hcv_p1]; exact Nat.le_refl _) hrefs_p1 hk'
                                          (hw1.watches.slices l hl)
                                    srch_ok := by
                                      unfold arenaClauseRefs; rw [hal_p1]
                                      exact hw1.watches.srch_ok
                                    large_pairs_ok := fun l hl => by
                                      rw [hcv_p1] at hl
                                      by_cases hle : l = l1.toNat
                                      · subst hle
                                        have hpre_s := sparseWatchSliceOk_reloc (Nat.le_refl _)
                                          (fun _ h0 => h0) hpref_p (hw1.watches.slices l1.toNat hl)
                                        have hb0 : (l0 &&& pwLitMask &&& 0x80000000#32) = 0#32 := by
                                          simpa [pwLitMask, pwBinFlag] using
                                            bv32_and_litmask_pwBin l0
                                        dsimp only [vs_p]
                                        rw [hsz_p, show (2 : BitVec 32).toNat = 2 from rfl,
                                          arenaWatchLargePairs_append_large hpre_s hw0_p
                                            (hw1_p rfl) hb0,
                                          arenaWatchLargePairs_congr_slice hpref_p]
                                        have hprev := hw1.watches.large_pairs_ok l1.toNat hl
                                        refine ⟨?_, fun pr hmem => ?_⟩
                                        · rw [List.map_append, List.map_singleton,
                                            List.nodup_append]
                                          refine ⟨hprev.1, by simp, fun x hx y hy heq => ?_⟩
                                          simp only [List.mem_singleton] at hy
                                          obtain ⟨pr, hpr_mem, hpr_eq⟩ := List.mem_map.mp hx
                                          exact hnot_in pr hpr_mem (hpr_eq.trans (heq.trans hy))
                                        · rw [List.mem_append, List.mem_singleton] at hmem
                                          rcases hmem with hmem | rfl
                                          · have hp := hprev.2 pr hmem
                                            refine ⟨hcv_p1 ▸ hp.1, ?_,
                                              fun ho => absurd (hoom_pmid ▸ ho) (by decide)⟩
                                            unfold arenaClauseRefs; rw [hal_p1]; exact hp.2.1
                                          · exact ⟨hcv_p1 ▸ hl0_mask_lt,
                                              by unfold arenaClauseRefs; rw [hal_p1]; exact hcref1,
                                              fun ho => absurd (hoom_pmid ▸ ho) (by decide)⟩
                                      · obtain ⟨hsz', hk'⟩ := hoth_p l hl hle
                                        dsimp only [vs_p]
                                        rw [hsz', arenaWatchLargePairs_congr_slice hk']
                                        have hprev := hw1.watches.large_pairs_ok l hl
                                        refine ⟨hprev.1, fun pr hmem => ?_⟩
                                        have hp := hprev.2 pr hmem
                                        exact ⟨hcv_p1 ▸ hp.1,
                                          by unfold arenaClauseRefs; rw [hal_p1]; exact hp.2.1,
                                          fun ho => absurd (hoom_pmid ▸ ho) (by decide)⟩ }
                                have hok_p_mid := otfsLargeOk_with (vs' := vs_p) hok_p hpr_pmid
                                  (by cases h1; exact hok_p.wlen_le) hok_p.arena_len_arr
                                  hok_p.level_len hok_p.flags_len hok_p.watch_vec_len
                                  hok_p.watch_stk_len hok_p.wsort_len
                                have hw_p_mid := otfs_cutCore_watches (wso' := wso2) hw1
                                  (otfsLargeHdrPres_trans hpr_p hpr_pmid) hmw_pmid
                                have hcref_pm : cref.toNat ∈ arenaClauseRefs h_p_mid vs_p.arena :=
                                  by
                                  unfold arenaClauseRefs; rw [hal_p1]; exact hcref1
                                obtain ⟨hw_sw_mid, _, hrefs_sw, _, hng_sw, _, _, _⟩ :=
                                  otfs_large_swap01 hok_p_mid hw_p_mid
                                    (by rw [hoom_pmid]; decide) hcref_pm hng hs01
                                let ar1 := (vs.arena.set (cref.toNat + 3) l0).set
                                  (cref.toNat + 4) uip
                                let vs_sw := { vs_p with arena := ar1 }
                                have hok_sw : OtfsLargeOk h_p vs_sw := otfsLargeOk_with
                                  (vs' := vs_sw) hok_p (otfsLargeHdrPres_refl h_p) hok_p.wlen_le
                                  (by dsimp only [vs_sw, ar1]; simp only [List.length_set]
                                      exact hok_p.arena_len_arr)
                                  hok_p.level_len hok_p.flags_len hok_p.watch_vec_len
                                  hok_p.watch_stk_len hok_p.wsort_len
                                have hrefs_sw_p : arenaClauseRefs h_p vs_sw.arena =
                                    arenaClauseRefs h_p vs_p.arena := by
                                  unfold arenaClauseRefs; rw [← hal_pm]; exact hrefs_sw
                                have hcref_sw_p : cref.toNat ∈ arenaClauseRefs h_p vs_p.arena := by
                                  unfold arenaClauseRefs; rw [otfs_hal hpr_p]; exact hcref1
                                have hpairs_sw := otfs_except_arena_upd hw_p_mid hcv_pm.symm
                                  hal_pm.symm hdm_pm.symm hrefs_sw_p hcref_sw_p hng
                                  (fun q hq => by
                                    dsimp only [vs_sw, ar1, vs_p, vs1] at hq ⊢
                                    have hsz3_le : 3 ≤ arenaClauseSize vs.arena cref.toNat := h3_old
                                    rcases hq with hq | hq <;>
                                      rw [List.getElem?_set_ne (by omega),
                                        List.getElem?_set_ne (by omega)])
                                  hpairs_p
                                have hdm_p0 : h_p.dense_mode = 0#64 := by
                                  have := hw_p_mid.dense_zero; rwa [hdm_pm] at this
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
                                      hlay2_p, hdm_p0, ?_, ?_⟩
                                    · rw [Std.ExtHashMap.sep_assoc (Eq (h_p.At hp)),
                                        ← Std.ExtHashMap.sep_assoc (ArrSet h_p unwatchArrs vs_sw),
                                        ← arrSet_carve_sub otfsLargeArrs_nodup
                                          unwatchArrs_sub_otfsLarge unwatchArrs_nodup,
                                        ← Std.ExtHashMap.sep_assoc (Eq (h_p.At hp)),
                                        arrSet_unpack_otfsLarge, har_p_ptr]
                                      dsimp only [vs_sw]; rw [← hsw_eq]; framecalc
                                    intro wus2' wv2' ws2' m2 h2_real vs2 hwv2' hws2' hlay2'
                                      hmw_u hsub_u hne_u hm2
                                    have hpr_u := otfsLargeHdr_set_wusable h_p wus2'
                                    have hpr2_real := otfsLargeHdrPres_trans hpr_hp hpr_u
                                    have hm2' :
                                        (Eq (h2_real.At hp) ⋆ ArrSet h2_real otfsLargeArrs vs2 ⋆
                                          R) m2 :=
                                      otfs_arrSet_lift (h1 := h_p) (h2 := h2_real) (vs1 := vs_sw)
                                        (vs2 := vs2) unwatchArrs_sub_otfsLarge unwatchArrs_nodup
                                        hpr_u.cfg (fun a _ ha => by rcases a with _ | _ | _ | _ <;>
                                          first | rfl | exact absurd (by decide) ha) (by framecalc)
                                    let h2_mid := h2_real.set_oom 1#64
                                    have hoom2_eq : h2_mid = h2_real.set_oom 1#64 := rfl
                                    have hpr_mid_u : OtfsLargeHdrPres h_p_mid h2_mid := by
                                      have hp0 := otfsLargeHdr_set_wusable h_p_mid wus2'
                                      have heq : h2_mid = h_p_mid.set_wusable wus2' := by
                                        cases h_p; rfl
                                      rwa [heq]
                                    have hpr2 := otfsLargeHdrPres_trans
                                      (otfsLargeHdrPres_trans hpr_hp hpr_pmid) hpr_mid_u
                                    have hok2_mid := otfsLargeOk_with (vs' := vs2) hok_p_mid
                                      hpr_mid_u hok_p_mid.wlen_le
                                      (by dsimp only [vs2, vs_sw, ar1, vs_p, vs1]
                                          simp only [List.length_set]
                                          exact hok_p_mid.arena_len_arr)
                                      hok_p_mid.level_len hok_p_mid.flags_len
                                      (by cases h1; exact hwv2') (by cases h1; exact hws2')
                                      hok_p_mid.wsort_len
                                    have hsw_slices : SparseWatchSlicesInv F_cur h_p vs_sw.arena
                                        vs_sw.watch_vec vs_sw.watch_stk :=
                                      { bounds := hlay2_p.bounds
                                        pos_off := hlay2_p.pos_off
                                        disjoint := hlay2_p.disjoint
                                        no_sentinel := hlay2_p.no_sentinel
                                        slices := fun l hl => sparseWatchSliceOk_mono
                                          (hcv_pm ▸ Nat.le_refl _)
                                          (fun r hr => by
                                            unfold arenaClauseRefs at hr ⊢; rwa [← hal_pm])
                                          (fun _ _ _ => rfl)
                                          (hw_sw_mid.watches.slices l (hcv_pm.symm ▸ hl)) }
                                    have hmw_u_real := hmw_u F_cur vs_sw.arena hsw_slices
                                    have hoom_m2 : h2_mid.oom = 1#64 := by cases h1; rfl
                                    have hcv_m2 : h2_mid.cur_vars = h2_real.cur_vars := by
                                      cases h1; rfl
                                    have hal_m2 : h2_mid.arena_len = h2_real.arena_len := by
                                      cases h1; rfl
                                    have hwl_m2 : h2_mid.wlen = h2_real.wlen := by
                                      cases h1; rfl
                                    have hmw2_mid : SparseWatchesInv F_cur h2_mid vs2.arena
                                        vs2.watch_vec vs2.watch_stk :=
                                      { bounds := fun l hl => hwl_m2 ▸
                                          hmw_u_real.bounds l (hcv_m2 ▸ hl)
                                        pos_off := fun l hl => hmw_u_real.pos_off l (hcv_m2 ▸ hl)
                                        disjoint := fun l1 l2 a1 a2 =>
                                          hmw_u_real.disjoint l1 l2 (hcv_m2 ▸ a1) (hcv_m2 ▸ a2)
                                        no_sentinel := fun l hl =>
                                          hmw_u_real.no_sentinel l (hcv_m2 ▸ hl)
                                        slices := fun l hl => sparseWatchSliceOk_mono
                                          (hcv_m2 ▸ Nat.le_refl _) (fun r hr => by
                                            unfold arenaClauseRefs at hr ⊢; rwa [hal_m2])
                                          (fun _ _ _ => rfl) (hmw_u_real.slices l (hcv_m2 ▸ hl))
                                        srch_ok := by
                                          have hs := hw_sw_mid.watches.srch_ok
                                          unfold arenaClauseRefs at hs ⊢
                                          rw [hal_m2, otfs_hal hpr_u, ← hal_pm]; exact hs
                                        large_pairs_ok := fun l hl => ⟨by
                                          have hl_p : l < 2 * h_p.cur_vars.toNat := by
                                            rw [hcv_m2, otfs_hcv hpr_u] at hl; exact hl
                                          have hsub_l := hsub_u hdm_p0 F_cur vs_sw.arena
                                            (by rw [otfs_hal hpr_hp]; have := hok.arena_len_le
                                                omega)
                                            hsw_slices l hl_p
                                          have hnd_sw := (hpairs_sw hdm_p0 l hl_p).1
                                          exact List.Sublist.nodup (hsub_l.map _) hnd_sw,
                                          fun pr hmem => by
                                            have hl_p : l < 2 * h_p.cur_vars.toNat := by
                                              rw [hcv_m2, otfs_hcv hpr_u] at hl; exact hl
                                            have hsub_l := hsub_u hdm_p0 F_cur vs_sw.arena
                                              (by rw [otfs_hal hpr_hp]; have := hok.arena_len_le
                                                  omega)
                                              hsw_slices l hl_p
                                            have hp_sw := (hpairs_sw hdm_p0 l hl_p).2
                                              pr (hsub_l.subset hmem)
                                            refine ⟨hcv_m2 ▸ otfs_hcv hpr_u ▸ hp_sw.1, ?_, fun ho =>
                                              absurd (hoom_m2 ▸ ho) (by decide)⟩
                                            have hr := hp_sw.2.1
                                            unfold arenaClauseRefs at hr ⊢
                                            rw [hal_m2, otfs_hal hpr_u]; exact hr⟩ }
                                    have hw2_mid := otfs_cutCore_watches (wso' := wso2) hw_sw_mid
                                      hpr_mid_u hmw2_mid
                                    have hsub_u_r := hsub_u hdm_p0 F_cur vs_sw.arena
                                      (by rw [otfs_hal hpr_hp]; have := hok.arena_len_le; omega)
                                      hsw_slices
                                    have hcr_30 : (cref &&& 0xC0000000#32) = 0#32 :=
                                      otfs_cref_mask_30
                                        (by have := hwf.2.2.1; have := hok.arena_len_le; omega)
                                    have hnd_u_sw := (hpairs_sw hdm_p0 uip.toNat
                                      (by rw [otfs_hcv hpr_hp]; exact huip_lt)).1
                                    have hne_u_r := hne_u (by rw [otfs_hcv hpr_hp]; exact huip_lt)
                                      hcr_30 hdm_p0 F_cur vs_sw.arena
                                      (by rw [otfs_hal hpr_hp]; have := hok.arena_len_le; omega)
                                      hsw_slices hnd_u_sw
                                    have hex2 := otfs_except_unwatch_uip (wso' := wso2) hpairs_sw
                                      (otfs_hcv hpr_u) (otfs_hal hpr_u) (by cases h1; rfl)
                                      hsub_u_r hne_u_r
                                    have hal2 := otfs_hal hpr_mid_u; have hal_p := otfs_hal hpr_p
                                    have hrefs_v12 : arenaClauseRefs h2_mid vs2.arena =
                                        arenaClauseRefs h vs.arena := by
                                      have ht := hrefs_sw
                                      unfold arenaClauseRefs at ht ⊢
                                      dsimp only [vs2, vs_sw, ar1, vs_p, vs1] at ht ⊢
                                      rw [hal2]; rw [hal_pm, hal_p, hal1] at ht ⊢; exact ht
                                    have hcref2 : cref.toNat ∈ arenaClauseRefs h2_mid vs2.arena :=
                                      hrefs_v12 ▸ hcref
                                    have hsz2 : arenaClauseSize vs2.arena cref.toNat = old_sz := by
                                      unfold arenaClauseSize; dsimp only [vs2, vs_sw, ar1]
                                      rw [List.getElem?_set_ne (by omega),
                                        List.getElem?_set_ne (by omega)]; rfl
                                    have har2_ptr := otfs_har hpr2_real
                                    have hlvl2_ptr := otfs_hlv hpr2_real
                                    let ctx : OtfsTailCtx F0 F_cur cut idx_u old_sz h h2_mid vs vs2
                                        cref l0 uip := ⟨hok, hw, hok2_mid, hw2_mid,
                                      by rw [hoom_m2]; decide, hpr2, hrefs_v12, rfl, rfl, rfl, rfl,
                                      hcref, hng, hcref2, hng_sw, hsz2, hiu_cut, hiu_te, ht_u, hr_u,
                                      hlu_eq, hent_orig, h3o, h4_old, huip_lt,
                                      fun j hj => (hlits_all j hj).1⟩
                                    dsimp only []
                                    refine otfs_shrink_tail_wp hMark ctx hoom2_eq hact_ge hs01
                                      hl0_bd.1 hl1_lt hmax_inv hex2 har2_ptr.symm hlvl2_ptr.symm
                                      hm2'
                                      fun h5 fl3 ar4 wstk5 gu3 m5 hpr5 hok5 hw5 hlp5 hrefs5 hgu5_23
                                        hng_oth hcref5 hng5 hsub4 hm5 => by
                                        have hpr_fin := otfsLargeHdrPres_trans hpr2_real hpr5
                                        let vs5 : ArrVals := { vs2 with
                                          flags := fl3, arena := ar4, watch_stk := wstk5,
                                          glue_used := gu3 }
                                        have hfin := otfs_large_fin (vs' := vs5) hok hw hcref hng
                                          hiu_cut hiu_te ht_u hr_u rfl rfl rfl (congrArg
                                          DeduceStaticHdr.cur_level hpr_fin.static) hsub4
                                        exact hPost true h5 fl3 ar4 wv2' wstk5 wso2 gu3 m5 hpr_fin
                                          hok5 hw5 hrefs5 hgu5_23 hlp5 hng_oth
                                          (fun _ => ⟨hcref5, hng5, hfin⟩) hm5 }
                              · have hokf : ok_p = false := Bool.eq_false_iff.mpr hokp; subst hokf
                                have hpr_oom := otfsLargeHdr_set_oom h_p 1#64
                                rw [ArrSet.congr_hdr hpr_oom.cfg] at hm_p'
                                fs {
                                  exact otfs_oom_fail_witness hok hw hiu_cut hpr_hp hpr1 hpr_p
                                    (by cases h1; rfl) hw1 hlp1 hwl2 (otfs_hmv hpr1)
                                    (otfs_hwc hpr1) hwv2 hws2 hwso2 hl1_lt rfl hlay2_p hokF_p
                                    hoth_p (by framecalc) hPost_h } } }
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
