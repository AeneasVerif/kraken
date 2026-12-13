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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
/-!
# FrameCalc WP Proof of `kissat_large_on_the_fly_strengthen`
(`Proofs.Deduce.OtfsLargeLoops1`)
Small-footprint `6`-array WP proof of `kissat_large_on_the_fly_strengthen_body` against
`Spec.Deduce.largeOtfsSpec`.
-/
set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce
open Std.Internal.Sat LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce LeanQbe.T.Examples.Kissat.Src.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common hiding bv32_setWidth64_toNat
local macro "fs" ppSpace "{" t:tacticSeq "}" : tactic =>
  `(tactic| sym => (fsteps_nogrp; ftactic => $t))
local macro "fsa" ppSpace "{" t:tacticSeq "}" : tactic =>
  `(tactic| sym => (fsteps_nogrp; all_goals ftactic =>
    (first | (exfalso; first | omega | (simp_all; done)) | ($t))))
/-! ## 1. Framing Helper -/
public theorem otfs_arrSet_lift {h1 h2 : FullHdr} {hp : BitVec 64} {vs1 vs2 : ArrVals}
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
public theorem otfs_cutCore_with_gu {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} (gu' : List (BitVec 32))
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) :
    DeduceCutCoreInvW F0 F_cur cut h { vs with glue_used := gu' } :=
  { hw.toDeduceOtfsCoreInvW with
    cut_le := hw.cut_le, reason_inv_cut := hw.reason_inv_cut,
    reason_lit_mem_cut := hw.reason_lit_mem_cut }
public theorem otfs_bv64_add_nat (a b : Nat) (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]
public theorem otfs_zext64_ofNat {w : BitVec 32} {n : Nat} (h : w.toNat = n) :
    w.setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (h ▸ w.isLt) (by decide)), h]
public theorem otfs_lvl_ushr1_get {lv : List (BitVec 32)} {a b : BitVec 32}
    {ha : (a >>> (1 : BitVec 32)).toNat < lv.length} (hab : a = b) :
    (lv[(a >>> (1 : BitVec 32)).toNat]'ha).toNat = (lv[b.toNat / 2]?.getD 0#32).toNat := by
  subst hab; rw [← Option.some_inj]; simp only [otfs_bv32_ushr1_toNat] at ha ⊢
  rw [List.getElem?_eq_getElem ha, Option.getD_some]

/-! ## 2. QBE AST Shorthands & Loop 1 / MaxLvl / WstackEnsure2 WPs -/

public noncomputable abbrev e32 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (op : OpCode [i32, i32] [i32]) (a b : Arg V i32) (k : V i32 → Expr V L rs) : Expr V L rs :=
  Expr.let_ { sig := [i32, i32], code := op, args := (a, b, ()) } fun p => k p.fst
public noncomputable abbrev e64 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (op : OpCode [i64, i64] [i64]) (a b : Arg V i64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  Expr.let_ { sig := [i64, i64], code := op, args := (a, b, ()) } fun p => k p.fst
public noncomputable abbrev eCmp32 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (c : CmpOp)
    (a b : Arg V i32) (k : V .bool → Expr V L rs) : Expr V L rs :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp c i32 Ty.bool rfl, args := (a, b, ()) }
    fun p => k p.fst
public noncomputable abbrev eCmp64 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (c : CmpOp)
    (a b : Arg V i64) (k : V .bool → Expr V L rs) : Expr V L rs :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp c i64 Ty.bool rfl, args := (a, b, ()) }
    fun p => k p.fst
public noncomputable abbrev eZext {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (x
    : Arg V i32)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (x, ()) } fun p => k p.fst
public noncomputable abbrev eArr4 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (pArr idx64
    : V i64)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  e64 (OpCode.mul i64) (Arg.var idx64) (Arg.imm 4) fun p1 =>
  e64 (OpCode.add i64) (Arg.var pArr) (Arg.var p1) k
public noncomputable abbrev eIdxBase {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (pArr base64 : V i64)
    (idx : V i32) (k : V i64 → Expr V L rs) : Expr V L rs :=
  eZext (Arg.var idx) fun p0 => e64 (OpCode.add i64) (Arg.var base64) (Arg.var p0) fun p1 =>
  eArr4 pArr p1 k
public noncomputable abbrev eLitArr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (pArr
    : V i64)
    (lit : V i32) (k : V i64 → Expr V L rs) : Expr V L rs :=
  e32 (OpCode.lshr i32) (Arg.var lit) (Arg.imm 1) fun p0 => eZext (Arg.var p0) fun p1 =>
  eArr4 pArr p1 k
public noncomputable abbrev eFld {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (hp : V i64)
    (off : BitVec 64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  e64 (OpCode.add i64) (Arg.var hp) (Arg.imm off) fun p => Expr.load i64 (Arg.var p) k
@[expose] public noncomputable def otfsLoop1Ast {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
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
public theorem otfs_loop1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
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
@[expose] public noncomputable def otfsMaxlvlAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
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
public abbrev OtfsMaxLvlInv (ar lvl : List (BitVec 32)) (cref i_nat : Nat)
    (bl_v l1_v : BitVec 32) : Prop :=
  (bl_v = 0#32 → ∀ k, 2 ≤ k → k < i_nat →
    (lvl[(ar[cref + 3 + k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) ∧
  (0 < bl_v.toNat → ∃ j_max, 2 ≤ j_max ∧ j_max < i_nat ∧
    l1_v = ar[cref + 3 + j_max]?.getD 0#32 ∧ bl_v = lvl[l1_v.toNat / 2]?.getD 0#32 ∧
    (∀ k, 2 ≤ k → k < j_max →
      (lvl[(ar[cref + 3 + k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < bl_v.toNat) ∧
    (∀ k, j_max ≤ k → k < i_nat →
      (lvl[(ar[cref + 3 + k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ bl_v.toNat))

public theorem otfs_maxlvl_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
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
@[expose] public noncomputable def otfsWstackEnsure2Ast {V : Ty → Type} {L : List Ty → Type}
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
@[expose] public def OtfsWstackPostInv (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat)
    (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (st : FullHdr × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)) (m1 : Mem 64) : Prop :=
  let vs1 := { vs with watch_vec := st.2.1, watch_stk := st.2.2.1, wsort := st.2.2.2 }
  OtfsLargeHdrPres h st.1 ∧ OtfsLargeOk st.1 vs1 ∧ DeduceCutCoreInvW F0 F_cur cut st.1 vs1 ∧
  (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 st.1 vs1) ∧
  (Eq (st.1.At hp) ⋆ ArrSet st.1 otfsLargeArrs vs1 ⋆ R) m1
public theorem otfs_defrag_step_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {hp : BitVec 64} {h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {J1 : Cont []}
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec) (hok : OtfsLargeOk h vs)
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h otfsLargeArrs vs ⋆ R) m)
    (hJ1 : ∀ st m1, OtfsWstackPostInv F0 F_cur cut hp h vs R st m1 → J1 () m1) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := []) "kissat_defrag_vectors" (Arg.var hp, ())
      fun _ => Expr.jump J1 ()) m := by
  rw [arrSet_carve_sub otfsLargeArrs_nodup defragArrs_sub_otfsLarge defragArrs_nodup] at hm
  apply wp_call_of_spec
  dsimp only [LeanQbe.T.vals, Arg.val]
  apply hDefrag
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
public theorem otfs_wstack_recheck_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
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
public theorem otfs_wstack_ensure2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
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

@[expose] public noncomputable def otfsLoop2Ast {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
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
public abbrev OtfsBestPosInv (vs : ArrVals) (cref : BitVec 32) (nsz bp : Nat)
    (bl_v : BitVec 32) (origMap : List Nat) : Prop :=
  2 ≤ nsz → ∃ jb, 2 ≤ jb ∧ origMap[bp]? = some jb ∧
    bl_v = vs.level[(vs.arena[cref.toNat + 3 + jb]?.getD 0#32).toNat / 2]?.getD 0#32 ∧
    0 < bl_v.toNat ∧
    (∀ p ∈ origMap, 2 ≤ p →
      (p < jb → (vs.level[(vs.arena[cref.toNat + 3 + p]?.getD 0#32).toNat / 2]?.getD 0#32).toNat <
        bl_v.toNat) ∧
      (jb ≤ p → (vs.level[(vs.arena[cref.toNat + 3 + p]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
        bl_v.toNat))

public theorem otfs_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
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


end LeanQbe.T.Examples.Kissat.Proofs.Deduce
