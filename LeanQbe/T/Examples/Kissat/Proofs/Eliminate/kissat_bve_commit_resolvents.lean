/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas

/-!
# WP Soundness Proof for `kissat_bve_commit_resolvents`
(`Proofs.Eliminate.kissat_bve_commit_resolvents`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Gates LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Eliminate LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 0. Pure `Nat`, `BitVec`, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem cr_zext64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem cr_trunc32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

private theorem cr_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem cr_add1_64_lt {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1#64).toNat = x.toNat + 1 :=
  cr_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)
private theorem cr_add1_32_le {x : BitVec 32} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) hn)]
private theorem cr_shr1_32 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
private theorem cr_mul4_eq (idx : BitVec 64) : idx * 4#64 = BitVec.ofNat 64 (4 * idx.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])
private theorem cr_shl1_u32_add1 (u : BitVec 32) :
    ((u.setWidth 64 <<< (1 : Nat)) + 1#64).toNat = 2 * u.toNat + 1 := by
  have h1 : (u.setWidth 64 <<< (1 : Nat)).toNat = 2 * u.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, cr_zext64,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left u.isLt (by decide)) (by decide))]
  rw [cr_add64 (by
    rw [h1]
    exact Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left u.isLt (by decide)) 1)
      (by decide)), h1]
  rfl
private theorem cr_add3_zext {p : BitVec 64} {k : BitVec 32} (h : p.toNat + 3 + k.toNat < 2 ^ 64) :
    (p + 3#64 + k.setWidth 64).toNat = p.toNat + 3 + k.toNat := by
  have h3 : (p + 3#64).toNat = p.toNat + 3 :=
    cr_add64 (Nat.lt_of_le_of_lt (Nat.le_add_right _ k.toNat) h)
  rw [cr_add64 (by rw [h3, cr_zext64]; exact h), h3, cr_zext64]
private theorem cr_add_zext {p : BitVec 64} {k : BitVec 32} (h : p.toNat + k.toNat < 2 ^ 64) :
    (p + k.setWidth 64).toNat = p.toNat + k.toNat := by
  rw [cr_add64 (by rw [cr_zext64]; exact h), cr_zext64]
private theorem cr_sub_succ_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem cr_2l1_lt {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) :
    2 * l + 1 < 4 * mv := by
  have h1 : 2 * (l + 1) ≤ 2 * (2 * mv) :=
    Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.succ_le_of_lt hl) (Nat.mul_le_mul_left 2 hcv))
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * l + 1)) h1
private theorem cr_ge3_of_ne012 {x : BitVec 32} (h0 : x ≠ 0#32) (h1 : x ≠ 1#32)
    (h2 : x ≠ 2#32) : 3 ≤ x.toNat := by
  cases hx : x.toNat with
  | zero => exact absurd (BitVec.eq_of_toNat_eq hx) h0
  | succ n =>
    cases n with
    | zero => exact absurd (BitVec.eq_of_toNat_eq hx) h1
    | succ m =>
      cases m with
      | zero => exact absurd (BitVec.eq_of_toNat_eq hx) h2
      | succ k => exact Nat.le_add_left 3 k
private theorem cr_arrLensOk_congr_hdr {h h' : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hc : h.CfgEq h') (hl : ArrLensOk h as vs) : ArrLensOk h' as vs := fun a ha => by
  rw [expectedArrLen_congr_hdr hc a]; exact hl a ha
private theorem cr_set_self (vs : ArrVals) (a : ArrayFieldTag) : vs.set a (vs a) = vs :=
  ArrVals.ext fun b => by
    by_cases h : b = a
    · subst h; exact ArrVals.get_set_self_get vs b _
    · exact ArrVals.get_set_ne_get vs h _
private theorem cr_set_same (vs : ArrVals) (a : ArrayFieldTag) (x y : List (Val a.elemTy)) :
    (vs.set a x).set a y = vs.set a y :=
  ArrVals.ext fun b => by
    by_cases h : b = a
    · subst h; rw [ArrVals.get_set_self_get, ArrVals.get_set_self_get]
    · rw [ArrVals.get_set_ne_get _ h, ArrVals.get_set_ne_get _ h, ArrVals.get_set_ne_get _ h]
private theorem cr_set_ar_fl_gu (vs : ArrVals) (ar ar' fl gu : List (BitVec 32)) :
    (((vs.set .arena ar).set .flags fl).set .glue_used gu).set .arena ar' =
      ((vs.set .arena ar').set .flags fl).set .glue_used gu :=
  ArrVals.ext fun a => by
    by_cases h1 : a = .arena
    · subst h1; rfl
    · by_cases h2 : a = .glue_used
      · subst h2; rfl
      · by_cases h3 : a = .flags
        · subst h3; rfl
        · exact (ArrVals.get_set_ne _ h1 _).trans <| (ArrVals.get_set_ne _ h2 _).trans <|
            (ArrVals.get_set_ne _ h3 _).trans <| (ArrVals.get_set_ne _ h1 _).trans <|
            (ArrVals.get_set_ne _ h1 _).symm.trans <| (ArrVals.get_set_ne _ h3 _).symm.trans <|
            (ArrVals.get_set_ne _ h2 _).symm
private theorem sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64} (h : ((A ⋆ B) ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := by rw [← sep_assoc]; exact h
private theorem sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    ((A ⋆ B) ⋆ C) m := by rw [sep_assoc]; exact h
private theorem sep_rot2 {A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ R)) m) :
    (B ⋆ (A ⋆ R)) m := by rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem sep_rot3 {A B C R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ R))) m) :
    (C ⋆ (A ⋆ (B ⋆ R))) m := sep_rot2 (sep_mono_r (fun _ => sep_rot2) h)
private def CommitMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ ArrSet h bveCommitArrs vs ⋆ R
private theorem cm_carve_eq (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (sub : List ArrayFieldTag) (hsub : sub ⊆ bveCommitArrs) (hnd : sub.Nodup) :
    CommitMem hp h vs R =
      (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆ (ArrSet h (bveCommitArrs.filter (· ∉ sub)) vs ⋆ R)) := by
  unfold CommitMem
  rw [ArrSet.carve sub hsub bveCommitArrs_nodup hnd, ← sep_assoc (Eq (h.At hp)), sep_assoc]
private theorem arrSet_rem_set {h : FullHdr} {sub : List ArrayFieldTag} {vs : ArrVals}
    (a : ArrayFieldTag) (ha : a ∈ sub) (xs : List (Val a.elemTy)) :
    ArrSet h (bveCommitArrs.filter (· ∉ sub)) vs =
      ArrSet h (bveCommitArrs.filter (· ∉ sub)) (vs.set a xs) :=
  (ArrSet.set_of_not_mem
    (fun hm => absurd ha (of_decide_eq_true (List.mem_filter.mp hm).2)) xs).symm
private theorem cm_carve_sub {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {P : Mem 64 → Prop} {sub : List ArrayFieldTag}
    (hsub : sub ⊆ bveCommitArrs) (hnd : sub.Nodup) (hP : (Eq (h.At hp) ⋆ ArrSet h sub vs) = P)
    (hm : CommitMem hp h vs R m) : (P ⋆ (ArrSet h (bveCommitArrs.filter (· ∉ sub)) vs ⋆ R)) m := by
  rw [cm_carve_eq hp h vs R sub hsub hnd, hP] at hm; exact hm
private theorem cm_repack_sub {hp : BitVec 64} {h h' : FullHdr} {vs vs' : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {P : Mem 64 → Prop} {sub : List ArrayFieldTag}
    (hsub : sub ⊆ bveCommitArrs) (hnd : sub.Nodup)
    (hP : (Eq (h'.At hp) ⋆ ArrSet h' sub vs') = P)
    (hrem : ArrSet h (bveCommitArrs.filter (· ∉ sub)) vs =
      ArrSet h' (bveCommitArrs.filter (· ∉ sub)) vs')
    (hm : (P ⋆ (ArrSet h (bveCommitArrs.filter (· ∉ sub)) vs ⋆ R)) m) :
    CommitMem hp h' vs' R m := by
  rw [← hP, hrem, ← cm_carve_eq hp h' vs' R sub hsub hnd] at hm; exact hm
private theorem cm_focus1_at {hp base : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (a : ArrayFieldTag) (ha : a ∈ bveCommitArrs)
    (hp_eq : ArrayFieldTag.ptr h a = base) (hm : CommitMem hp h vs R m) :
    (array (t := a.elemTy) base (vs a) ⋆
      (Eq (h.At hp) ⋆ (ArrSet h (bveCommitArrs.filter (· ≠ a)) vs ⋆ R))) m := by
  have h1 := sep_assoc_r hm
  rw [ArrSet.extract_filter ha bveCommitArrs_nodup, arrAtom_eq_array, hp_eq] at h1
  exact sep_rot2 (sep_mono_r (fun _ => sep_assoc_r) h1)
private theorem cm_unfocus1_at {hp base : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (a : ArrayFieldTag) (ha : a ∈ bveCommitArrs)
    (xs : List (Val a.elemTy)) (hp_eq : ArrayFieldTag.ptr h a = base)
    (hm : (array (t := a.elemTy) base xs ⋆
      (Eq (h.At hp) ⋆ (ArrSet h (bveCommitArrs.filter (· ≠ a)) vs ⋆ R))) m) :
    CommitMem hp h (vs.set a xs) R m := by
  have hnin : a ∉ bveCommitArrs.filter (· ≠ a) := fun hmem =>
    (of_decide_eq_true (List.mem_filter.mp hmem).2) rfl
  have h0 : (arrAtom h a (vs.set a xs) ⋆
      (Eq (h.At hp) ⋆ (ArrSet h (bveCommitArrs.filter (· ≠ a)) vs ⋆ R))) m := by
    rw [arrAtom_eq_array, hp_eq, ArrVals.get_set_self]; exact hm
  rw [← ArrSet.set_of_not_mem hnin xs] at h0
  have h1 := sep_mono_r (fun _ => sep_assoc_l) (sep_rot2 h0)
  rw [← ArrSet.extract_filter ha bveCommitArrs_nodup] at h1
  exact sep_assoc_l h1
private noncomputable abbrev fltArrs : List ArrayFieldTag := [.scratch_buf, .tmp_lits, .values]
private noncomputable abbrev heapUpdArrs : List ArrayFieldTag :=
  [.watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .work_stk2, .sim_sig]
private noncomputable abbrev markArrs : List ArrayFieldTag := [.flags, .glue_used]
private noncomputable abbrev pushArrs : List ArrayFieldTag := [.watch_vec, .watch_stk, .wsort]
private noncomputable abbrev allocArrs : List ArrayFieldTag := [.arena]
private theorem arrSet_heapUpd_eq (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) :
    (Eq (h.At hp) ⋆ ArrSet h heapUpdArrs vs) =
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.q_stamp vs.q_stamp ⋆
        array64 h.score vs.score ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array64 h.sim_sig vs.sim_sig) := by
  simp only [heapUpdArrs, ArrSet.cons, ArrSet.nil, sep_emp, sep_assoc]; rfl
private theorem arrSet_mark_eq (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) :
    (Eq (h.At hp) ⋆ ArrSet h markArrs vs) =
      (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.glue_used vs.glue_used) := by
  simp only [markArrs, ArrSet.cons, ArrSet.nil, sep_emp, sep_assoc]; rfl
private theorem arrSet_push_eq (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) :
    (Eq (h.At hp) ⋆ ArrSet h pushArrs vs) =
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort) := by
  simp only [pushArrs, ArrSet.cons, ArrSet.nil, sep_emp, sep_assoc]; rfl
private theorem arrSet_alloc_eq (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) :
    (Eq (h.At hp) ⋆ ArrSet h allocArrs vs) =
      (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena) := by
  simp only [allocArrs, ArrSet.cons, ArrSet.nil, sep_emp]; rfl
private theorem cm_carve_flt {hp : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq hL) (hscr : vsL.scratch_buf = vs0.scratch_buf)
    (hm : CommitMem hp hL vsL R m) :
    ∃ R_flt, (array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
        (array (t := i32) h0.tmp_lits vsL.tmp_lits ⋆
          (array (t := i8) h0.values vsL.values ⋆ R_flt))) m ∧
      ∀ tmpF m', (array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
          (array (t := i32) h0.tmp_lits tmpF ⋆ (array (t := i8) h0.values vsL.values ⋆ R_flt))) m' →
        CommitMem hp hL (vsL.set .tmp_lits tmpF) R m' := by
  have heq : ∀ vs : ArrVals, (Eq (hL.At hp) ⋆ ArrSet h0 fltArrs vs ⋆
        (ArrSet hL (bveCommitArrs.filter (· ∉ fltArrs)) vsL ⋆ R)) =
      (array (t := i32) h0.scratch_buf vs.scratch_buf ⋆
        (array (t := i32) h0.tmp_lits vs.tmp_lits ⋆ (array (t := i8) h0.values vs.values ⋆
          (Eq (hL.At hp) ⋆
            (ArrSet hL (bveCommitArrs.filter (· ∉ fltArrs)) vsL ⋆ R))))) := fun vs => by
    simp only [fltArrs, ArrSet.cons, ArrSet.nil, sep_emp]
    funext m'
    exact propext
      ⟨fun h => sep_mono_r (fun _ => sep_assoc_r) (sep_assoc_r (sep_rot2 (sep_assoc_r h))),
       fun h => sep_assoc_l (sep_rot2 (sep_assoc_l (sep_mono_r (fun _ => sep_assoc_l) h)))⟩
  rw [cm_carve_eq hp hL vsL R fltArrs (by decide) (by decide), ← ArrSet.congr_hdr hcfg,
    heq vsL, hscr] at hm
  refine ⟨_, hm, fun tmpF m' hm' => ?_⟩
  rw [← hscr] at hm'
  change (array (t := i32) h0.scratch_buf (vsL.set .tmp_lits tmpF).scratch_buf ⋆
    (array (t := i32) h0.tmp_lits (vsL.set .tmp_lits tmpF).tmp_lits ⋆
      (array (t := i8) h0.values (vsL.set .tmp_lits tmpF).values ⋆ _))) m' at hm'
  rw [← heq (vsL.set .tmp_lits tmpF), ArrSet.congr_hdr hcfg,
    arrSet_rem_set .tmp_lits (by decide) tmpF,
    ← cm_carve_eq hp hL (vsL.set .tmp_lits tmpF) R fltArrs (by decide) (by decide)] at hm'
  exact hm'

/-! ### Compact IR AST Builders & `O(1)` Head-Step Rules -/

private noncomputable abbrev E64 := Expr Val Cont [i64]
private noncomputable def eLdHdr (hp : BitVec 64) (off : Nat) (k : Val i64 → E64) : E64 :=
  .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
    .load i64 (.var p.fst) k
private noncomputable def eStHdr (hp : BitVec 64) (off : Nat) (v : Arg Val i64) (k : E64) : E64 :=
  .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
    .store (t := i64) v (.var p.fst) k
private noncomputable def eLd64 (base idx : BitVec 64) (k : BitVec 32 → E64) : E64 :=
  .let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
  .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p => .load i32 (.var p.fst) k
private noncomputable def eLd32 (base : BitVec 64) (idx : BitVec 32)
    (k : BitVec 32 → E64) : E64 :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z => eLd64 base z.fst k
private noncomputable def eSt32 (base : BitVec 64) (idx : BitVec 32) (v : Arg Val i32)
    (k : E64) : E64 :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
  .let_ (Op.mk (.mul i64) (.var z.fst, .imm 4#64, ())) fun o =>
  .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p => .store (t := i32) v (.var p.fst) k
private noncomputable def eLdC (base : BitVec 64) (c : BitVec 32) (k : BitVec 32 → E64) :
    E64 :=
  .let_ (Op.mk (.sext 32 64) (.imm c, ())) fun z => eLd64 base z.fst k
private noncomputable def eLdAdd3 (base cr : BitVec 64) (idx : BitVec 32)
    (k : BitVec 32 → E64) : E64 :=
  .let_ (Op.mk (.add i64) (.var cr, .imm 3#64, ())) fun c3 =>
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
  .let_ (Op.mk (.add i64) (.var c3.fst, .var z.fst, ())) fun s => eLd64 base s.fst k
private noncomputable def eStAdd3 (base cr : BitVec 64) (idx : BitVec 32) (v : Arg Val i32)
    (k : E64) : E64 :=
  .let_ (Op.mk (.add i64) (.var cr, .imm 3#64, ())) fun c3 =>
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
  .let_ (Op.mk (.add i64) (.var c3.fst, .var z.fst, ())) fun s =>
  .let_ (Op.mk (.mul i64) (.var s.fst, .imm 4#64, ())) fun o =>
  .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p => .store (t := i32) v (.var p.fst) k
private noncomputable def eLdWvSz (wv : BitVec 64) (l : BitVec 32) (k : BitVec 32 → E64) :
    E64 :=
  .let_ (Op.mk (.zext 32 64) (.var l, ())) fun z =>
  .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s1 =>
  .let_ (Op.mk (.shl i64) (.var z.fst, .var s1.fst, ())) fun sh =>
  .let_ (Op.mk (.add i64) (.var sh.fst, .imm 1#64, ())) fun a1 => eLd64 wv a1.fst k
private noncomputable def eOr64 (base idx : BitVec 64) (mask : BitVec 32) (k : E64) : E64 :=
  .let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o1 =>
  .let_ (Op.mk (.add i64) (.var base, .var o1.fst, ())) fun p1 =>
  eLd64 base idx fun v =>
  .let_ (Op.mk (.or i32) (.var v, .imm mask, ())) fun w =>
  .store (t := i32) (.var w.fst) (.var p1.fst) k
private noncomputable def eOccAdd1 (occ : BitVec 64) (idx : BitVec 32) (k : E64) : E64 :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z1 =>
  .let_ (Op.mk (.mul i64) (.var z1.fst, .imm 4#64, ())) fun o1 =>
  .let_ (Op.mk (.add i64) (.var occ, .var o1.fst, ())) fun p1 =>
  eLd32 occ idx fun v =>
  .let_ (Op.mk (.add i32) (.var v, .imm 1#32, ())) fun w =>
  .store (t := i32) (.var w.fst) (.var p1.fst) k
private noncomputable def eOccAddDiff (occ : BitVec 64) (idx nv ov : BitVec 32) (k : E64) :
    E64 :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z1 =>
  .let_ (Op.mk (.mul i64) (.var z1.fst, .imm 4#64, ())) fun o1 =>
  .let_ (Op.mk (.add i64) (.var occ, .var o1.fst, ())) fun p1 =>
  eLd32 occ idx fun v =>
  .let_ (Op.mk (.sub i32) (.var nv, .var ov, ())) fun d =>
  .let_ (Op.mk (.add i32) (.var v, .var d.fst, ())) fun w =>
  .store (t := i32) (.var w.fst) (.var p1.fst) k
private noncomputable def eJnzCmp (op : CmpOp) {n : Nat} (a b : Arg Val (.bits n))
    (e₁ e₂ : E64) : E64 :=
  .let_ (Op.mk (.cmp op (.bits n) .bool rfl) (a, b, ())) fun c => .jnz (.var c.fst) e₁ e₂
private noncomputable def eLdVal8 (base : BitVec 64) (idx : BitVec 32) (k : BitVec 8 → E64) :
    E64 :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
  .let_ (Op.mk (.add i64) (.var base, .var z.fst, ())) fun p => .load i8 (.var p.fst) k
private noncomputable def eJnzI8Cmp0 (op : CmpOp) (v : BitVec 8) (e₁ e₂ : E64) : E64 :=
  .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z8 =>
  .let_ (Op.mk (.sext 8 32) (.var v, ())) fun v32 =>
  .let_ (Op.mk (.sext 8 32) (.var z8.fst, ())) fun z32 =>
  .let_ (Op.mk (.cmp op i32 .bool rfl) (.var v32.fst, .var z32.fst, ())) fun c =>
  .jnz (.var c.fst) e₁ e₂
private noncomputable def eOccDiffJoin (occ : BitVec 64) (l nv ov : BitVec 32)
    (kAfter : E64) : E64 :=
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => kAfter) Blocks.nil) fun J =>
  eJnzCmp .ugt (.var nv) (.var ov) (eOccAddDiff occ l nv ov (.jump J.fst ())) (.jump J.fst ())
private noncomputable def eUpLoop (hp scr ar cr : BitVec 64) (hidx nsz : BitVec 32)
    (Js : Cont [i32]) : E64 :=
  .group (sig := [[i32]]) (fun Js_4 => Blocks.cons (fun p_32 =>
    eJnzCmp .ult (.var p_32.fst) (.var nsz)
      (eLd32 scr hidx fun hlen =>
       .let_ (Op.mk (.zext 32 64) (.var hlen, ())) fun p_37 =>
       eLdAdd3 ar cr p_32.fst fun lk =>
       .let_ (Op.mk (.lshr i32) (.var lk, .imm 1#32, ())) fun p_43 =>
       .call (as := [i64, i64, i32]) (bs := []) "kissat_elim_heap_update"
         (.var hp, .var p_37.fst, .var p_43.fst, ()) fun _ =>
       .let_ (Op.mk (.add i32) (.var p_32.fst, .imm 1#32, ())) fun p_n =>
       .jump Js_4.fst (.var p_n.fst, ()))
      (.jump Js (.var p_32.fst, ()))) Blocks.nil)
    fun Js_4 => .jump Js_4.fst (.imm 0#32, ())
private noncomputable def ePsLoop (hp scr ar cr : BitVec 64) (hidx nsz : BitVec 32)
    (Js : Cont [i32]) : E64 :=
  .group (sig := [[i32]]) (fun Js_3 => Blocks.cons (fun p_27 =>
    eJnzCmp .ult (.var p_27.fst) (.var nsz)
      (eLdAdd3 ar cr p_27.fst fun lk =>
       .let_ (Op.mk (.and i32) (.var nsz, .imm 0x7FFFFFFF#32, ())) fun p_34 =>
       .let_ (Op.mk (.trunc 64 32) (.var cr, ())) fun p_35 =>
       .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
         (.var hp, .var lk, .var p_34.fst, .var p_35.fst, .imm 2#32, ()) fun p_36 =>
       .jnz (.var p_36.fst)
         (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            .let_ (Op.mk (.add i32) (.var p_27.fst, .imm 1#32, ())) fun p_n =>
            .jump Js_3.fst (.var p_n.fst, ())) Blocks.nil) fun Js_o =>
          eLdHdr hp 1136 fun ant => eJnzCmp .eq (.var ant) (.imm 1#64)
            (eLdHdr hp 856 fun occ => eOccAdd1 occ lk (.jump Js_o.fst ())) (.jump Js_o.fst ()))
         (eOr64 ar cr 0x00080000#32 (eLdHdr hp 472 fun ag =>
            .let_ (Op.mk (.add i64) (.var ag, .imm 3#64, ())) fun p_43 =>
            .let_ (Op.mk (.zext 32 64) (.var nsz, ())) fun p_44 =>
            .let_ (Op.mk (.add i64) (.var p_43.fst, .var p_44.fst, ())) fun p_45 =>
            eStHdr hp 472 (.var p_45.fst) (eStHdr hp 760 (.imm 1#64) (.ret (.imm 2#64, ()))))))
      (eLdHdr hp 488 fun ni =>
       .let_ (Op.mk (.add i64) (.var ni, .imm 1#64, ())) fun p_30 =>
       eStHdr hp 488 (.var p_30.fst) (eUpLoop hp scr ar cr hidx nsz Js))) Blocks.nil)
    fun Js_3 => .jump Js_3.fst (.imm 0#32, ())
private noncomputable def eCpLoop (hp scr tmp cv ar cr : BitVec 64) (hidx nsz : BitVec 32)
    (Js : Cont [i32]) : E64 :=
  .group (sig := [[i32]]) (fun Js_2 => Blocks.cons (fun p_25 =>
    eJnzCmp .ult (.var p_25.fst) (.var nsz)
      (eLd32 tmp p_25.fst fun lk => eStAdd3 ar cr p_25.fst (.var lk)
         (.let_ (Op.mk (.lshr i32) (.var lk, .imm 1#32, ())) fun p_35 =>
          .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            .let_ (Op.mk (.add i32) (.var p_25.fst, .imm 1#32, ())) fun p_n =>
            .jump Js_2.fst (.var p_n.fst, ())) Blocks.nil) fun Js_m =>
          .let_ (Op.mk (.zext 32 64) (.var p_35.fst, ())) fun p_36 =>
          eJnzCmp .ult (.var p_36.fst) (.var cv)
            (.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
              (.var hp, .var lk, ()) fun _ => .jump Js_m.fst ()) (.jump Js_m.fst ())))
      (ePsLoop hp scr ar cr hidx nsz Js)) Blocks.nil)
    fun Js_2 => .jump Js_2.fst (.imm 0#32, ())
private noncomputable def eLarge (hp scr tmp cv : BitVec 64) (hidx nsz : BitVec 32)
    (Js : Cont [i32]) : E64 :=
  .call (as := [i64, i32, i32, .bool]) (bs := [i64]) "kissat_allocate_clause"
    (.var hp, .var nsz, .imm 0#32, .imm false, ()) fun p_17 =>
  eJnzCmp .eq (.var p_17.fst) (.imm 0xFFFFFFFF#64)
    (eStHdr hp 760 (.imm 1#64) (.ret (.imm 2#64, ())))
    (eLdHdr hp 112 fun ar =>
     eOr64 ar p_17.fst 0x01000000#32 (eCpLoop hp scr tmp cv ar p_17.fst hidx nsz Js))
private noncomputable def eBinOcc (hp wv : BitVec 64) (l0 l1 old0 old1 : BitVec 32)
    (Js : Cont []) : E64 :=
  eLdHdr hp 1136 fun ant => eJnzCmp .eq (.var ant) (.imm 1#64)
    (eLdHdr hp 856 fun occ => eLdWvSz wv l0 fun new0 =>
     eOccDiffJoin occ l0 new0 old0
       (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump Js ()) Blocks.nil) fun Jb =>
        eJnzCmp .ne (.var l1) (.var l0)
          (eLdWvSz wv l1 fun new1 => eOccDiffJoin occ l1 new1 old1 (.jump Jb.fst ()))
          (.jump Jb.fst ())))
    (.jump Js ())
private noncomputable def eBinUpd (hp scr : BitVec 64) (hidx kB l0 l1 : BitVec 32)
    (Js : Cont [i32]) : E64 :=
  .let_ (Op.mk (.lshr i32) (.var l0, .imm 1#32, ())) fun p_40 =>
  .let_ (Op.mk (.lshr i32) (.var l1, .imm 1#32, ())) fun p_41 =>
  eLd32 scr hidx fun ld10 => .let_ (Op.mk (.zext 32 64) (.var ld10, ())) fun p_45 =>
  .call (as := [i64, i64, i32]) (bs := []) "kissat_elim_heap_update"
    (.var hp, .var p_45.fst, .var p_40.fst, ()) fun _ =>
  eLd32 scr hidx fun ld11 => .let_ (Op.mk (.zext 32 64) (.var ld11, ())) fun p_50 =>
  .call (as := [i64, i64, i32]) (bs := []) "kissat_elim_heap_update"
    (.var hp, .var p_50.fst, .var p_41.fst, ()) fun _ => .jump Js (.var kB, ())
private noncomputable def eBin (hp scr tmp : BitVec 64) (hidx kB : BitVec 32)
    (Js : Cont [i32]) : E64 :=
  eLdC tmp 0#32 fun l0 => eLdC tmp 1#32 fun l1 =>
  eLdHdr hp 104 fun wv => eLdWvSz wv l0 fun old0 => eLdWvSz wv l1 fun old1 =>
  .call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
    (.var hp, .var l0, .var l1, ()) fun p_36 =>
  eJnzCmp .eq (.var p_36.fst) (.imm 20#64) (.ret (.imm 20#64, ()))
    (eJnzCmp .eq (.var p_36.fst) (.imm 2#64) (.ret (.imm 2#64, ()))
      (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => eBinUpd hp scr hidx kB l0 l1 Js)
        Blocks.nil) fun Jo => eBinOcc hp wv l0 l1 old0 old1 Jo.fst))
private noncomputable def eUnit (hp tmp : BitVec 64) (kB : BitVec 32) (Js : Cont [i32]) :
    E64 :=
  eLdC tmp 0#32 fun l0 =>
  .call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit" (.var hp, .var l0, ()) fun p =>
  .jnz (.var p.fst) (.jump Js (.var kB, ())) (.ret (.imm 20#64, ()))
private noncomputable def ePostFlt (hp scr tmp cv p1 : BitVec 64) (hidx szv : BitVec 32)
    (J_lp : Cont [i64])
    (sat : Bool) (nsz kB : BitVec 32) : E64 :=
  .let_ (Op.mk (.zext 32 64) (.var szv, ())) fun p_12 =>
  .let_ (Op.mk (.add i64) (.var p1, .var p_12.fst, ())) fun p_13 =>
  .jnz (.var sat) (.jump J_lp (.var p_13.fst, ()))
    (eJnzCmp .eq (.var nsz) (.imm 0#32)
      (eStHdr hp 1024 (.imm 1#64) (.ret (.imm 20#64, ())))
      (.group (sig := [[i32]]) (fun _ => Blocks.cons (fun _ =>
         .jump J_lp (.var p_13.fst, ())) Blocks.nil) fun Js1 =>
       eJnzCmp .eq (.var nsz) (.imm 1#32) (eUnit hp tmp kB Js1.fst)
         (.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p_s =>
            .jump Js1.fst (.var p_s.fst, ())) Blocks.nil) fun Js2 =>
          eJnzCmp .eq (.var nsz) (.imm 2#32)
            (eBin hp scr tmp hidx kB Js2.fst) (eLarge hp scr tmp cv hidx nsz Js2.fst))))
private noncomputable def eFltLoop (hp scr tmp vals cv p1 : BitVec 64)
    (hidx szv : BitVec 32)
    (J_lp : Cont [i64]) : E64 :=
  .group (sig := [[.bool, i32, i32]]) (fun _ => Blocks.cons (fun p_11 =>
    ePostFlt hp scr tmp cv p1 hidx szv J_lp p_11.fst p_11.snd.fst p_11.snd.snd.fst) Blocks.nil)
    fun JsB => .group (sig := [[i32, i32]]) (fun JsL => Blocks.cons (fun p_fl =>
      eJnzCmp .ult (.var p_fl.snd.fst) (.var szv)
        (.let_ (Op.mk (.zext 32 64) (.var p_fl.snd.fst, ())) fun p_12 =>
         .let_ (Op.mk (.add i64) (.var p1, .var p_12.fst, ())) fun p_13 =>
         eLd64 scr p_13.fst fun lk => eLdVal8 vals lk fun lv =>
         eJnzI8Cmp0 .sgt lv (.jump JsB.fst (.imm true, .var p_fl.fst, .var p_fl.snd.fst, ()))
           (.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p_22 =>
              .let_ (Op.mk (.add i32) (.var p_fl.snd.fst, .imm 1#32, ())) fun p_k1 =>
              .jump JsL.fst (.var p_22.fst, .var p_k1.fst, ())) Blocks.nil) fun Js_f =>
            eJnzI8Cmp0 .eq lv
              (eSt32 tmp p_fl.fst (.var lk)
                (.let_ (Op.mk (.add i32) (.var p_fl.fst, .imm 1#32, ())) fun p_n1 =>
                 .jump Js_f.fst (.var p_n1.fst, ())))
              (.jump Js_f.fst (.var p_fl.fst, ()))))
        (.jump JsB.fst (.imm false, .var p_fl.fst, .var p_fl.snd.fst, ()))) Blocks.nil)
    fun JsL => .jump JsL.fst (.imm 0#32, .imm 0#32, ())
private noncomputable def eOuter (hp r_off r_end : BitVec 64) : E64 :=
  eLdHdr hp 920 fun scr => eLdHdr hp 136 fun tmp => eLdHdr hp 64 fun vals =>
  eLdHdr hp 776 fun cv =>
  .group (sig := [[i32]]) (fun _ => Blocks.cons (fun p_5 =>
    .group (sig := [[i64]]) (fun Js => Blocks.cons (fun p_6 =>
      eJnzCmp .ult (.var p_6.fst) (.var r_end)
        (eLd64 scr p_6.fst fun szv =>
         .let_ (Op.mk (.add i64) (.var p_6.fst, .imm 1#64, ())) fun p_10 =>
         eFltLoop hp scr tmp vals cv p_10.fst p_5.fst szv Js.fst)
        (.ret (.imm 1#64, ()))) Blocks.nil)
    fun Js => .jump Js.fst (.var r_off, ())) Blocks.nil)
  fun Js_h => eLdHdr hp 928 fun sc =>
    eJnzCmp .uge (.var sc) (.imm 16384#64)
      (.jump Js_h.fst (.imm 4133#32, ())) (.jump Js_h.fst (.imm 1059#32, ()))

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem cr_ld_hdr_cm {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {off : Nat} {val : BitVec 64} {k : Val i64 → E64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : CommitMem hp h vs R m) (hk : wp Γ Q X (k val) m) : wp Γ Q X (eLdHdr hp off k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp
    have hm1 : (bytes hp h.toBytes ⋆ (ArrSet h bveCommitArrs vs ⋆ R)) m := sep_assoc_r hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)
private theorem cr_st_hdr_cm {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {off : Nat} {v0 : BitVec 64} {v : Arg Val i64} {k : E64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hcfg : h.CfgEq h') (hm : CommitMem hp h vs R m)
    (hk : ∀ m', CommitMem hp h' vs R m' → wp Γ Q X k m') : wp Γ Q X (eStHdr hp off v k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ (ArrSet h bveCommitArrs vs ⋆ R)) m := sep_assoc_r hm
  rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  have hm2 : (bytes hp h'.toBytes ⋆ (ArrSet h bveCommitArrs vs ⋆ R)) m' := by
    rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
      (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'
  rw [ArrSet.congr_hdr hcfg] at hm2; exact sep_assoc_l hm2
private theorem cr_ld_ar64 {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {k : BitVec 32 → E64} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (eLd64 base idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide)
    (show base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) by rw [cr_mul4_eq, hn]) hlt hm hk
private theorem cr_ld_ar32 {R : Mem 64 → Prop} {base : BitVec 64} {idx : BitVec 32}
    {xs : List (BitVec 32)} {k : BitVec 32 → E64} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (eLd32 base idx k) m :=
  head_wp_zext rfl (by decide) <| cr_ld_ar64 (cr_zext64 idx) hlt hm hk
private theorem cr_ld_ar_const {R : Mem 64 → Prop} {base : BitVec 64} {c : BitVec 32} {n : Nat}
    {xs : List (BitVec 32)} {k : BitVec 32 → E64} (hn : (c.signExtend 64).toNat = n)
    (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[n]'hlt)) m) : wp Γ Q X (eLdC base c k) m :=
  head_wp_sext rfl (by decide) <| cr_ld_ar64 hn hlt hm hk
private theorem cr_ld_ar_add3 {R : Mem 64 → Prop} {base cr : BitVec 64} {k_i : BitVec 32}
    {xs : List (BitVec 32)} {k : BitVec 32 → E64} (hfit : cr.toNat + 3 + k_i.toNat < 2 ^ 64)
    (hlt : cr.toNat + 3 + k_i.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[cr.toNat + 3 + k_i.toNat]'hlt)) m) :
    wp Γ Q X (eLdAdd3 base cr k_i k) m :=
  head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    cr_ld_ar64 (cr_add3_zext hfit) hlt hm hk
private theorem cr_ld_wv_sz {R : Mem 64 → Prop} {base : BitVec 64} {l : BitVec 32}
    {wv : List (BitVec 32)} {k : BitVec 32 → E64} (hlt : 2 * l.toNat + 1 < wv.length)
    (hm : (array (t := i32) base wv ⋆ R) m) (hk : wp Γ Q X (k (wv[2 * l.toNat + 1]'hlt)) m) :
    wp Γ Q X (eLdWvSz base l k) m :=
  head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 1) rfl (by decide) <| head_wp_add rfl rfl <|
    cr_ld_ar64 (cr_shl1_u32_add1 l) hlt hm hk
private theorem cr_or_ar64 {R : Mem 64 → Prop} {base idx : BitVec 64} {mask : BitVec 32}
    {xs : List (BitVec 32)} {k : E64} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set idx.toNat (xs[idx.toNat]'hlt ||| mask)) ⋆ R) m' →
      wp Γ Q X k m') : wp Γ Q X (eOr64 base idx mask k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| cr_ld_ar64 rfl hlt hm <| head_wp_or rfl rfl <|
    wp_store_array (t := i32) (by decide)
      (show base + idx * 4#64 = base + BitVec.ofNat 64 (4 * idx.toNat) by rw [cr_mul4_eq]) hlt hm hk
private theorem cr_jnz_ult {n : Nat} {va vb : BitVec n} {e₁ e₂ : E64}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (eJnzCmp .ult (.var va) (.var vb) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem cr_jnz_eq_vi {n : Nat} {va vb : BitVec n} {e₁ e₂ : E64}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (eJnzCmp .eq (.var va) (.imm vb) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem cr_join0_1 {b : Tup Val [] → E64} {entry : Tup Cont [[]] → E64}
    (P : List (BitVec 32) → Mem 64 → Prop) (hbody : ∀ xs m', P xs m' → wp Γ Q X (b ()) m')
    (hentry : ∀ J : Cont [], (∀ xs m', P xs m' → J () m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => Blocks.cons b Blocks.nil) entry) m :=
  wp_join_group (fun _ m' => ∃ xs, P xs m')
    (fun _ _ m' hx => Exists.elim hx fun xs hp => hbody xs m' hp)
    (fun J hJ => hentry J fun xs m' hp => hJ () m' ⟨xs, hp⟩)
private theorem cr_join_i32_hv {b : Tup Val [i32] → E64} {entry : Tup Cont [[i32]] → E64}
    (P : FullHdr → ArrVals → Mem 64 → Prop)
    (hbody : ∀ v hS vsS mS, P hS vsS mS → wp Γ Q X (b (v, ())) mS)
    (hentry : ∀ J : Cont [i32], (∀ v hS vsS mS, P hS vsS mS → J (v, ()) mS) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => Blocks.cons b Blocks.nil) entry) m :=
  wp_join_group (fun _ mS => ∃ hS vsS, P hS vsS mS)
    (fun _ xs mS hx => Exists.elim hx fun hS hx => Exists.elim hx fun vsS hp =>
      hbody xs.fst hS vsS mS hp)
    (fun J hJ => hentry J fun v hS vsS mS hp => hJ (v, ()) mS ⟨hS, vsS, hp⟩)

end HeadKit

/-! ## 1. State Package & Pure Filter / Transition Helpers -/

private def CommitStateOk (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (h : FullHdr) (vs : ArrVals) : Prop :=
  ((BveCommitFrame h0 h ∧ DenseHdrBounds h) ∧
   (ArrLensOk h bveCommitArrs vs ∧ CoreWitnessInv F0 F_cur h vs)) ∧
  ((ArenaVarsNodup h.arena_len.toNat vs.arena ∧
    (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
      cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat)) ∧
   (vs.scratch_buf = vs0.scratch_buf ∧ vs.glue_used[23]? = vs0.glue_used[23]?))

section StateProj
variable {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
private theorem CommitStateOk.frame (s : CommitStateOk F0 F_cur h0 vs0 h vs) :
    BveCommitFrame h0 h := s.1.1.1
private theorem CommitStateOk.bounds (s : CommitStateOk F0 F_cur h0 vs0 h vs) :
    DenseHdrBounds h := s.1.1.2
private theorem CommitStateOk.arr_lens (s : CommitStateOk F0 F_cur h0 vs0 h vs) :
    ArrLensOk h bveCommitArrs vs := s.1.2.1
private theorem CommitStateOk.witness (s : CommitStateOk F0 F_cur h0 vs0 h vs) :
    CoreWitnessInv F0 F_cur h vs := s.1.2.2
private theorem CommitStateOk.nodup (s : CommitStateOk F0 F_cur h0 vs0 h vs) :
    ArenaVarsNodup h.arena_len.toNat vs.arena := s.2.1.1
private theorem CommitStateOk.refs_mono (s : CommitStateOk F0 F_cur h0 vs0 h vs) :
    ∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
      cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat := s.2.1.2
private theorem CommitStateOk.scr_eq (s : CommitStateOk F0 F_cur h0 vs0 h vs) :
    vs.scratch_buf = vs0.scratch_buf := s.2.2.1
private theorem CommitStateOk.gu23 (s : CommitStateOk F0 F_cur h0 vs0 h vs) :
    vs.glue_used[23]? = vs0.glue_used[23]? := s.2.2.2
end StateProj

private theorem commit_nodup_len_le {xs : List Nat} {B : Nat}
    (hnd : xs.Nodup) (hlt : ∀ x ∈ xs, x < B) : xs.length ≤ B := by
  induction B generalizing xs with
  | zero =>
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ => exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
  | succ n ih =>
    by_cases hmem : n ∈ xs
    · have hne_er : n ∉ xs.erase n := List.Nodup.not_mem_erase hnd
      have hlen := ih (hnd.erase n) fun x hx =>
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hlt x (List.mem_of_mem_erase hx)))
          (fun h => hne_er (h ▸ hx))
      exact Nat.le_trans (Nat.le_of_eq (Nat.sub_add_cancel (List.length_pos_of_mem hmem)).symm)
        (Nat.add_le_add_right ((List.length_erase_of_mem hmem) ▸ hlen) 1)
    · exact Nat.le_trans (ih hnd fun x hx =>
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hlt x hx)) (fun h => hmem (h ▸ hx)))
        (Nat.le_succ _)

private theorem commit_bveHeapIdx_lt {h : FullHdr} (hmin : 1060 ≤ h.scratch_cap.toNat) :
    bveHeapIdx h < h.scratch_cap.toNat := by
  unfold bveHeapIdx; by_cases hc : 16384 ≤ h.scratch_cap.toNat
  · rw [ite_eq_left hc]; exact Nat.lt_of_lt_of_le (by decide) hc
  · rw [ite_eq_right hc]; exact Nat.lt_of_lt_of_le (by decide) hmin

section Transitions
variable {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 hL : FullHdr} {vs0 vsL : ArrVals}

private theorem commit_filter_entails {orig : List Nat}
    (hw : CoreWitnessInv F0 F_cur hL vsL) (hl0 : hL.cur_level = 0#64)
    (hlt : ∀ l ∈ orig, l < 2 * hL.cur_vars.toNat)
    (hnsat : ∀ l ∈ orig, vsL.values[l]?.getD 0#8 ≠ 1#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause orig)) :
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause (orig.filter fun l => vsL.values[l]?.getD 0#8 == 0#8)) := by
  rw [CNF.entails_clause_def]; intro α hα
  have hsat := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hent α hα)
  rw [← clauseEvalVal_iff]; simp only [clauseEvalVal, List.any_eq_true] at hsat ⊢
  refine Exists.elim hsat fun l hl => ?_
  have hl_lt := hlt l hl.1
  rcases hw.vals_domain l hl_lt with hv0 | hv1 | hvf
  · exact ⟨l, List.mem_filter.mpr ⟨hl.1, beq_iff_eq.mpr hv0⟩, hl.2⟩
  · exact absurd hv1 (hnsat l hl.1)
  · exfalso
    have hneg_lt : l ^^^ 1 < 2 * hL.cur_vars.toNat := elim_nat_xor1_lt_two_mul hl_lt
    have hneg1 : vsL.values[l ^^^ 1]?.getD 0#8 = 1#8 := (hw.vals_neg_iff l hl_lt).mp hvf
    have hlvl0 : (vsL.level[(l ^^^ 1) / 2]?.getD 0#32).toNat = 0 :=
      Nat.le_zero.mp (by
        have hle := hw.vals_lvl_le (l ^^^ 1) hneg_lt hneg1
        rwa [show hL.cur_level.toNat = 0 by rw [hl0]; rfl] at hle)
    have sn := (clauseEvalVal_iff α _).mpr
      (CNF.entails_clause_def.mp (hw.vals_level0_sound (l ^^^ 1) hneg_lt hneg1 hlvl0) α hα)
    simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at sn
    rw [show evalLitVal α (l ^^^ 1) = !(evalLitVal α l) from evalLitVal_litNeg α l, hl.2] at sn
    cases sn

private theorem commit_after_empty (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [])) :
    CommitStateOk F0 F_cur h0 vs0 (hL.set_inconsistent 1#64) vsL ∧ F0.Unsat := by
  have hunsF : (cnfOfClauses F_cur).Unsat := fwd_entails_empty_unsat hent
  exact ⟨⟨⟨⟨hst.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      hst.frame.cur_level_zero, Nat.le_refl _, rfl⟩,
    denseHdrBounds_set_inconsistent hst.bounds 1#64⟩,
   ⟨hst.arr_lens, coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl (fun _ => hunsF)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩⟩, hst.2⟩, hst.witness.ext_sound.2 hunsF⟩

private theorem commit_after_oom (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL) :
    CommitStateOk F0 F_cur h0 vs0 (hL.set_oom 1#64) vsL :=
  ⟨⟨⟨hst.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      hst.frame.cur_level_zero, Nat.le_refl _, rfl⟩,
    { hst.bounds with max_vars_lt := hst.bounds.max_vars_lt }⟩,
   ⟨hst.arr_lens, coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl
      hst.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩⟩, hst.2⟩
private theorem commit_after_num_irred (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (ni : BitVec 64) : CommitStateOk F0 F_cur h0 vs0 (hL.set_num_irred ni) vsL :=
  ⟨⟨⟨hst.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      hst.frame.cur_level_zero, Nat.le_refl _, rfl⟩,
    { hst.bounds with max_vars_lt := hst.bounds.max_vars_lt }⟩,
   ⟨hst.arr_lens, coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl
      hst.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩⟩, hst.2⟩
private theorem commit_after_tmp {tmp' : List (BitVec 32)}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL) (htmp' : tmp'.length = hL.max_vars.toNat) :
    CommitStateOk F0 F_cur h0 vs0 hL (vsL.set .tmp_lits tmp') :=
  ⟨⟨hst.1.1, ⟨elim_arrLensOk_set hst.arr_lens .tmp_lits tmp' htmp',
    coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl hst.witness.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩⟩, hst.2⟩
private theorem commit_after_ws2 {ws2' : List (BitVec 32)}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL) (hws2' : ws2'.length = 2 * hL.max_vars.toNat) :
    CommitStateOk F0 F_cur h0 vs0 hL (vsL.set .work_stk2 ws2') :=
  ⟨⟨hst.1.1, ⟨elim_arrLensOk_set hst.arr_lens .work_stk2 ws2' hws2',
    coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl hst.witness.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩⟩, hst.2⟩
private theorem commit_after_heap_upd {ws1' : List (BitVec 32)} {ss' : List (BitVec 64)}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hws1' : ws1'.length = 2 * hL.max_vars.toNat) (hss' : ss'.length = hL.max_vars.toNat) :
    CommitStateOk F0 F_cur h0 vs0 hL ((vsL.set .work_stk1 ws1').set .sim_sig ss') :=
  ⟨⟨hst.1.1, ⟨elim_arrLensOk_set (elim_arrLensOk_set hst.arr_lens .work_stk1 ws1' hws1')
    .sim_sig ss' hss', coreWitnessInv_congr hst.witness rfl rfl rfl rfl rfl rfl
      hst.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩⟩, hst.2⟩

private theorem commit_after_assignUnit {vs' : ArrVals}
    {te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' : BitVec 64}
    {lit : BitVec 32} {ok : Bool} (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hpost : AssignUnitPost F0 F_cur hL
      (assignUnitHdr hL te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql')
      vsL vs' lit ok) :
    let h' := assignUnitHdr hL te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
    CommitStateOk F0 F_cur h0 vs0 h' vs' := by
  intro h'
  have har' : vs'.arena = vsL.arena := hpost.unowned_eq .arena (by decide)
  have hwv' : vs'.watch_vec = vsL.watch_vec := hpost.unowned_eq .watch_vec (by decide)
  have hws' : vs'.watch_stk = vsL.watch_stk := hpost.unowned_eq .watch_stk (by decide)
  have hscr' : vs'.scratch_buf = vsL.scratch_buf := hpost.unowned_eq .scratch_buf (by decide)
  have hgu' : vs'.glue_used = vsL.glue_used := hpost.unowned_eq .glue_used (by decide)
  exact ⟨⟨⟨hst.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      hpost.cur_level_zero, Nat.le_refl _, rfl⟩,
    ⟨hst.bounds.max_vars_lt, hst.bounds.arena_cap_lt, hst.bounds.wcap_lt, hst.bounds.cur_vars_le,
     hst.bounds.arena_len_le, hst.bounds.wlen_le, hpost.ok_post.trail_end_le,
     hpost.ok_post.propagated_le⟩⟩,
   ⟨fun a ha => by
      by_cases hmem : a ∈ assignUnitArrs
      · exact hpost.ok_post.arr_lens a hmem
      · rw [expectedArrLen_congr_hdr (h := hL) (h' := h') rfl, ← hst.arr_lens a ha,
          hpost.unowned_eq a hmem],
    coreWitnessInv_of_clauseTrailOk_lvl0 hpost.ok_post.trail_ok hpost.cur_level_zero
      (har' ▸ hst.witness.arena) (by rw [har', hwv', hws']; exact hst.witness.watches)
      (har' ▸ hst.witness.srch_ok)⟩⟩,
   ⟨⟨har' ▸ hst.nodup, fun cr hcr => har' ▸ hst.refs_mono cr hcr⟩,
    ⟨hscr'.trans hst.scr_eq, hgu' ▸ hst.gu23⟩⟩⟩

private theorem commit_after_addBin {vs' : ArrVals}
    {r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' : BitVec 64}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hpost : AddBinPost F0 F_cur hL
      (addBinHdr hL te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl') vsL vs' r) :
    let h' := addBinHdr hL te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
    CommitStateOk F0 F_cur h0 vs0 h' vs' := by
  intro h'
  have har' : vs'.arena = vsL.arena := hpost.unowned_eq .arena (by decide)
  have hscr' : vs'.scratch_buf = vsL.scratch_buf := hpost.unowned_eq .scratch_buf (by decide)
  have hmw' := modeWatchesInv_of_bin_extend hst.witness.watches hpost.ok.layout hpost.watch_ext
  exact ⟨⟨⟨hst.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      hst.frame.cur_level_zero, Nat.le_refl _, rfl⟩,
    ⟨hst.bounds.max_vars_lt, hst.bounds.arena_cap_lt, hst.bounds.wcap_lt, hst.bounds.cur_vars_le,
     hst.bounds.arena_len_le, hpost.ok.wlen_le, hpost.ok.trail_end_le, hpost.ok.propagated_le⟩⟩,
   ⟨fun a ha => by
      by_cases hmem : a ∈ addBinArrs
      · exact hpost.ok.arr_lens a hmem
      · rw [expectedArrLen_congr_hdr (h := hL) (h' := h') rfl, ← hst.arr_lens a ha,
          hpost.unowned_eq a hmem],
    coreWitnessInv_of_clauseTrailOk_lvl0 hpost.ok.trail_ok hst.frame.cur_level_zero
      (har' ▸ hst.witness.arena) (har' ▸ hmw') (har' ▸ hst.witness.srch_ok)⟩⟩,
   ⟨⟨har' ▸ hst.nodup, fun cr hcr => har' ▸ hst.refs_mono cr hcr⟩,
    ⟨hscr'.trans hst.scr_eq, hpost.glue_used_23_eq.trans hst.gu23⟩⟩⟩

private theorem commit_after_copy {arK flK guK tmp : List (BitVec 32)} {nsz : Nat}
    {nsz_bv : BitVec 32} (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (hdm : h0.dense_mode ≠ 0#64) (hsz_eq : nsz_bv.toNat = nsz) (hge3 : 3 ≤ nsz)
    (hcap_ok : hL.arena_len.toNat + 3 + nsz ≤ hL.arena_cap.toNat) (htmp_le : nsz ≤ tmp.length)
    (hlits_lt : ∀ k < nsz, (tmp[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hnd_lits : ((List.range nsz).map fun k => (tmp[k]?.getD 0#32).toNat / 2).Nodup)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range nsz).map fun k => (tmp[k]?.getD 0#32).toNat)))
    (harK_len : arK.length = hL.arena_cap.toNat) (hflK_len : flK.length = hL.max_vars.toNat)
    (hguK_len : guK.length = 64) (hgu23 : guK[23]? = vsL.glue_used[23]?)
    (hhold : ∀ i < hL.arena_len.toNat, arK[i]? = vsL.arena[i]?)
    (hhdr : arK[hL.arena_len.toNat]? = some (arenaHdrWord 0#32 false ||| 0x01000000#32))
    (hsrch_slot : arK[hL.arena_len.toNat + 1]? = some 2#32)
    (hsz_slot : arK[hL.arena_len.toNat + 2]? = some nsz_bv)
    (hlits_eq : ∀ i < nsz, arK[hL.arena_len.toNat + 3 + i]? = tmp[i]?) :
    let hA := hL.set_arena_len (hL.arena_len + 3#64 + nsz_bv.setWidth 64)
    let vsA := ((vsL.set .arena arK).set .flags flK).set .glue_used guK
    CommitStateOk F0 F_cur h0 vs0 hA vsA ∧
    hL.arena_len.toNat ∈ arenaClauseRefs arK hA.arena_len.toNat := by
  intro hA vsA
  have hcv_eq : hL.cur_vars = h0.cur_vars := hst.frame.hdr.cur_vars
  have halA_n : hA.arena_len.toNat = hL.arena_len.toNat + 3 + nsz := by
    change (hL.arena_len + 3#64 + nsz_bv.setWidth 64).toNat = _; rw [← hsz_eq]
    exact cr_add3_zext (Nat.lt_of_le_of_lt (hsz_eq.symm ▸ hcap_ok)
      (Nat.lt_trans hst.bounds.arena_cap_lt (by decide)))
  have hbits := elim_arenaHdrWord_bits 0#32 false
  have hsz_get : (arK[hL.arena_len.toNat + 2]?.getD 0#32).toNat = nsz := by
    rw [hsz_slot, Option.getD_some, hsz_eq]
  have harL_len : vsL.arena.length = hL.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have hap := arenaClausesInv_append_slice (p := 0) (scr := tmp)
    (hcv_eq ▸ hst.witness.arena) (harL_len.symm ▸ hst.bounds.arena_len_le) hge3
    (harK_len.symm ▸ hcap_ok) (by rw [Nat.zero_add]; exact htmp_le)
    (fun k hk => by rw [Nat.zero_add]; exact hlits_lt k hk)
    (by simpa only [Nat.zero_add] using hnd_lits) (by simpa only [Nat.zero_add] using hent)
    hhold (by rw [hhdr, Option.getD_some]; exact hbits.1)
    (by rw [hhdr, Option.getD_some]; exact hbits.2) hsz_get
    (fun i hi => by rw [Nat.zero_add]; exact hlits_eq i hi)
  have hhrefs : arenaClauseRefs arK hA.arena_len.toNat =
      arenaClauseRefs vsL.arena hL.arena_len.toNat ++ [hL.arena_len.toNat] := halA_n ▸ hap.1
  have hmonoStep : ∀ r ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat,
      r ∈ arenaClauseRefs arK hA.arena_len.toNat := fun r hr =>
    hhrefs.symm ▸ List.mem_append.mpr (Or.inl hr)
  have hdmL : hL.dense_mode ≠ 0#64 := hst.frame.dense_mode ▸ hdm
  have hmwL := hst.witness.watches; unfold ModeWatchesInv at hmwL; rw [ite_eq_right hdmL] at hmwL
  have hentId : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ h => h
  have hmwA : ModeWatchesInv F_cur hA.cur_vars.toNat hA.arena_len.toNat hA.wlen.toNat
      hA.dense_mode vsA.arena vsA.watch_vec vsA.watch_stk := by
    unfold ModeWatchesInv; rw [ite_eq_right (show hA.dense_mode ≠ 0#64 from hdmL)]
    exact ⟨hmwL.layout, fun l hl => denseWatchSliceOk_mono hentId
      (Nat.le_refl _) hmonoStep (fun _ _ => rfl) (hmwL.slices l hl)⟩
  refine ⟨⟨⟨⟨hst.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      hst.frame.cur_level_zero,
      halA_n ▸ Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_add_right _ nsz), rfl⟩,
    ⟨hst.bounds.max_vars_lt, hst.bounds.arena_cap_lt, hst.bounds.wcap_lt, hst.bounds.cur_vars_le,
     halA_n ▸ hcap_ok, hst.bounds.wlen_le, hst.bounds.trail_end_le, hst.bounds.propagated_le⟩⟩,
   ⟨cr_arrLensOk_congr_hdr (rfl : hL.CfgEq hA)
      (elim_arrLensOk_set (elim_arrLensOk_set (elim_arrLensOk_set hst.arr_lens .arena arK harK_len)
        .flags flK hflK_len) .glue_used guK hguK_len),
    coreWitnessInv_update_arena_watches_lvl0 hst.witness hst.frame.cur_level_zero rfl
      hst.frame.cur_level_zero rfl hst.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl
      (by change ArenaClausesInv F_cur hL.cur_vars.toNat hA.arena_len.toNat arK
          rw [halA_n, hcv_eq]; exact hap.2.1) hmwA
      (by change Spec.Arena.arenaLargeSrchOk (arenaClauseRefs arK hA.arena_len.toNat) arK
          rw [halA_n]
          exact arenaLargeSrchOk_append hst.witness.srch_ok
            (fun r hr => (hst.witness.arena.refs_wf r hr).1) hap.1 hhold
            (by rw [hsrch_slot, Option.getD_some]; rfl) (by rw [hsz_get]; exact hge3))⟩⟩,
   ⟨⟨halA_n ▸ hap.2.2 hst.nodup, fun cr hcr => hmonoStep cr (hst.refs_mono cr hcr)⟩,
    ⟨hst.scr_eq, hgu23.trans hst.gu23⟩⟩⟩,
   hhrefs.symm ▸ List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))⟩

private theorem commit_after_push {wlen' wusable' : BitVec 64}
    {wvec' wstk' wsort' : List (BitVec 32)} {lit sz_bv cref : BitVec 32} {ok : Bool}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL) (hdm : h0.dense_mode ≠ 0#64)
    (hsz3 : 3 ≤ sz_bv.toNat) (hsz_lt : sz_bv.toNat < 2 ^ 31) (hcr_lt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hpost : PushWatchPost hL vsL.watch_vec vsL.watch_stk lit (sz_bv &&& 0x7FFFFFFF#32)
      cref 2#32 ok wlen' wvec' wstk' wsort') :
    let h' := (hL.set_wlen wlen').set_wusable wusable'
    let vs' := ((vsL.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    CommitStateOk F0 F_cur h0 vs0 h' vs' := by
  intro h' vs'
  have hdmP : hL.dense_mode ≠ 0#64 := hst.frame.dense_mode ▸ hdm
  have hmwP := hst.witness.watches; unfold ModeWatchesInv at hmwP; rw [ite_eq_right hdmP] at hmwP
  have hnb : ((sz_bv &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 := by
    rw [BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x80000000#32) = 0#32 by decide, BitVec.and_zero]
  have hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    unfold ModeWatchesInv; rw [ite_eq_right (show h'.dense_mode ≠ 0#64 from hdmP)]
    exact denseWatchesInv_of_push_occ hmwP hpost.2.2.2.2.1 hpost.2.2.2.2.2.1
      (fun ht =>
        let h := hpost.2.2.2.2.2.2.1 ht
        ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2 (by decide)⟩)
      hpost.2.2.2.2.2.2.2 hnb ((fwd_bv32_mask_7fffffff_eq hsz_lt).symm ▸ hsz3) hcr_lt href
  exact ⟨⟨⟨hst.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      hst.frame.cur_level_zero, Nat.le_refl _, rfl⟩,
    ⟨hst.bounds.max_vars_lt, hst.bounds.arena_cap_lt, hst.bounds.wcap_lt, hst.bounds.cur_vars_le,
     hst.bounds.arena_len_le, hpost.1, hst.bounds.trail_end_le, hst.bounds.propagated_le⟩⟩,
   ⟨cr_arrLensOk_congr_hdr (rfl : hL.CfgEq h')
      (elim_arrLensOk_set (elim_arrLensOk_set (elim_arrLensOk_set hst.arr_lens .watch_vec wvec'
        hpost.2.1) .watch_stk wstk' hpost.2.2.1) .wsort wsort' hpost.2.2.2.1),
    coreWitnessInv_update_arena_watches_lvl0 hst.witness hst.frame.cur_level_zero rfl
      hst.frame.cur_level_zero rfl hst.witness.inconsistent_sound
      rfl rfl rfl rfl rfl rfl hst.witness.arena hmw' hst.witness.srch_ok⟩⟩, hst.2⟩

private theorem commit_after_push_oom {cr : Nat} {ag : BitVec 64}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL)
    (href : cr ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat) (hcr_lt : cr < vsL.arena.length) :
    let arG := vsL.arena.set cr (vsL.arena[cr] ||| 0x00080000#32)
    let hG := (hL.set_arena_garbage ag).set_oom 1#64
    CommitStateOk F0 F_cur h0 vs0 hG (vsL.set .arena arG) := by
  intro arG hG
  have harL : vsL.arena.length = hL.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have hal_le : hL.arena_len.toNat ≤ vsL.arena.length := harL.symm ▸ hst.bounds.arena_len_le
  have hhdr_eq : vsL.arena[cr] = arenaHdr vsL.arena cr := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_lt, Option.getD_some]
  have hmg := arenaClausesInv_markGarb hal_le hst.witness.arena href
  have harG_eq : arG = vsL.arena.set cr (arenaHdr vsL.arena cr ||| 0x00080000#32) := by
    dsimp only [arG]; rw [hhdr_eq]
  have hrefsG : arenaClauseRefs arG hL.arena_len.toNat =
      arenaClauseRefs vsL.arena hL.arena_len.toNat := harG_eq ▸ hmg.1
  exact ⟨⟨⟨hst.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      hst.frame.cur_level_zero, Nat.le_refl _, rfl⟩,
    { denseHdrBounds_set_arena_garbage hst.bounds ag with max_vars_lt := hst.bounds.max_vars_lt }⟩,
   ⟨cr_arrLensOk_congr_hdr (rfl : hL.CfgEq hG)
      (elim_arrLensOk_set hst.arr_lens .arena arG (List.length_set.trans harL)),
    coreWitnessInv_update_arena_watches_lvl0 hst.witness hst.frame.cur_level_zero rfl
      hst.frame.cur_level_zero rfl hst.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl
      (harG_eq ▸ hmg.2.1) (modeWatchesInv_with_refs hst.witness.watches fun r hr => hrefsG ▸ hr)
      (by change arenaLargeSrchOk (arenaClauseRefs arG hL.arena_len.toNat) arG; rw [harG_eq]
          exact arenaLargeSrchOk_markGarb hal_le hst.witness.arena href hst.witness.srch_ok)⟩⟩,
   ⟨⟨harG_eq ▸ hmg.2.2.1 hst.nodup, fun r hr => hrefsG ▸ hst.refs_mono r hr⟩, hst.2.2⟩⟩

private noncomputable def commitOrigLits (vs0 : ArrVals) (p_nat k : Nat) : List Nat :=
  (List.range k).map fun j => (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat
private noncomputable def commitFltLits (vs0 vsL : ArrVals) (p_nat k : Nat) : List Nat :=
  (commitOrigLits vs0 p_nat k).filter fun l => vsL.values[l]?.getD 0#8 == 0#8

private theorem commitOrigLits_succ {p_nat k : Nat} (hlt : p_nat + 1 + k < vs0.scratch_buf.length) :
    commitOrigLits vs0 p_nat (k + 1) =
      commitOrigLits vs0 p_nat k ++ [(vs0.scratch_buf[p_nat + 1 + k]'hlt).toNat] := by
  simp only [commitOrigLits, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.getElem?_eq_getElem hlt, Option.getD_some]

private theorem commitFltLits_succ_eq0 {p_nat k : Nat}
    (hlt : p_nat + 1 + k < vs0.scratch_buf.length)
    (hv0 : vsL.values[(vs0.scratch_buf[p_nat + 1 + k]'hlt).toNat]?.getD 0#8 = 0#8) :
    commitFltLits vs0 vsL p_nat (k + 1) =
      commitFltLits vs0 vsL p_nat k ++ [(vs0.scratch_buf[p_nat + 1 + k]'hlt).toNat] := by
  simp only [commitFltLits, commitOrigLits_succ hlt, List.filter_append, List.filter_cons, hv0,
    beq_self_eq_true, ↓reduceIte, List.filter_nil]

private theorem commitFltLits_succ_ne0 {p_nat k : Nat}
    (hlt : p_nat + 1 + k < vs0.scratch_buf.length)
    (hvne : vsL.values[(vs0.scratch_buf[p_nat + 1 + k]'hlt).toNat]?.getD 0#8 ≠ 0#8) :
    commitFltLits vs0 vsL p_nat (k + 1) = commitFltLits vs0 vsL p_nat k := by
  simp only [commitFltLits, commitOrigLits_succ hlt, List.filter_append, List.filter_cons,
    beq_iff_eq, hvne, ↓reduceIte, List.filter_nil, List.append_nil]

private theorem cr_flt_set_getElem {tmpK : List (BitVec 32)} {flt : List Nat} {n : Nat}
    {lk : BitVec 32} (hnl : n = flt.length) (hlt : n < tmpK.length)
    (hold : ∀ j < n, (tmpK[j]?.getD 0#32).toNat = flt[j]?.getD 0) {j : Nat} (hj : j < n + 1) :
    ((tmpK.set n lk)[j]?.getD 0#32).toNat = (flt ++ [lk.toNat])[j]?.getD 0 := by
  by_cases hjn : j = n
  · subst hjn
    rw [List.getElem?_set_self hlt, Option.getD_some,
      List.getElem?_append_right (Nat.le_of_eq hnl.symm), Nat.sub_eq_zero_of_le (Nat.le_of_eq hnl)]
    rfl
  · have hjlt : j < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjn
    rw [List.getElem?_set_ne (Ne.symm hjn), List.getElem?_append_left (hnl ▸ hjlt)]
    exact hold j hjlt

private theorem cr_entails_1 {tmpF : List (BitVec 32)} {n : Nat} (h1 : n = 1)
    (h0 : 0 < tmpF.length)
    (h : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range n).map fun j => (tmpF[j]?.getD 0#32).toNat))) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(tmpF[0]'h0).toNat]) := by
  rw [h1] at h
  simpa only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.getElem?_eq_getElem h0, Option.getD_some] using h

private theorem cr_entails_2 {tmpF : List (BitVec 32)} {n : Nat} (h2 : n = 2)
    (h0 : 0 < tmpF.length) (h1 : 1 < tmpF.length)
    (h : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range n).map fun j => (tmpF[j]?.getD 0#32).toNat))) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(tmpF[0]'h0).toNat, (tmpF[1]'h1).toNat]) := by
  rw [h2] at h
  simpa only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.cons_append, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
    Option.getD_some] using h

private theorem commit_flt_facts {p_nat sz nsz_nat : Nat} {tmpF : List (BitVec 32)}
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL) (hcvL : hL.cur_vars = h0.cur_vars)
    (hcur_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat) (htmp_len : tmpF.length = h0.max_vars.toNat)
    (hsz_le_cv : sz ≤ h0.cur_vars.toNat)
    (hlits_lt : ∀ j < sz, (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hnd_lits : ((List.range sz).map fun j =>
      (vs0.scratch_buf[p_nat + 1 + j]?.getD 0#32).toNat / 2).Nodup)
    (hent_lits : (cnfOfClauses F_cur).EntailsClause (cnfClause (commitOrigLits vs0 p_nat sz)))
    (hnsz_len : nsz_nat = (commitFltLits vs0 vsL p_nat sz).length)
    (htmp_flt : ∀ j < nsz_nat,
      (tmpF[j]?.getD 0#32).toNat = (commitFltLits vs0 vsL p_nat sz)[j]?.getD 0)
    (horig_nsat : ∀ l ∈ commitOrigLits vs0 p_nat sz, vsL.values[l]?.getD 0#8 ≠ 1#8) :
    nsz_nat ≤ sz ∧ nsz_nat ≤ tmpF.length ∧
    (∀ j < nsz_nat, (tmpF[j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
    ((List.range nsz_nat).map fun j => (tmpF[j]?.getD 0#32).toNat / 2).Nodup ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range nsz_nat).map fun j => (tmpF[j]?.getD 0#32).toNat)) := by
  have hcvL_n : hL.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hcvL
  have hflt_sub : List.Sublist (commitFltLits vs0 vsL p_nat sz) (commitOrigLits vs0 p_nat sz) :=
    List.filter_sublist
  have hnsz_le_sz : nsz_nat ≤ sz := hnsz_len ▸ Nat.le_trans hflt_sub.length_le
    (by simp only [commitOrigLits, List.length_map, List.length_range]; exact Nat.le_refl _)
  have horig_lt : ∀ l ∈ commitOrigLits vs0 p_nat sz, l < 2 * hL.cur_vars.toNat := fun l hl =>
    Exists.elim (List.mem_map.mp hl) fun j hj =>
      hj.2 ▸ hcvL_n.symm ▸ hlits_lt j (List.mem_range.mp hj.1)
  have hflt_eq_range : ((List.range nsz_nat).map fun j => (tmpF[j]?.getD 0#32).toNat) =
      commitFltLits vs0 vsL p_nat sz := by
    apply List.ext_getElem (by rw [List.length_map, List.length_range, hnsz_len])
    intro j hj1 hj2; rw [List.getElem_map, List.getElem_range]
    have h1 := htmp_flt j (by rw [List.length_map, List.length_range] at hj1; exact hj1)
    rwa [List.getElem?_eq_getElem hj2, Option.getD_some] at h1
  refine ⟨hnsz_le_sz, Nat.le_trans hnsz_le_sz (Nat.le_trans hsz_le_cv (htmp_len.symm ▸ hcur_le)),
    fun j hj => hcvL_n ▸ horig_lt _ (hflt_sub.subset
      (hflt_eq_range ▸ List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)),
    ?_, hflt_eq_range.symm ▸
      commit_filter_entails hst.witness hst.frame.cur_level_zero horig_lt horig_nsat hent_lits⟩
  rw [show ((List.range nsz_nat).map fun j => (tmpF[j]?.getD 0#32).toNat / 2) =
    (commitFltLits vs0 vsL p_nat sz).map (· / 2) by rw [← hflt_eq_range, List.map_map]; rfl]
  exact (hflt_sub.map _).nodup (by unfold commitOrigLits; rw [List.map_map]; exact hnd_lits)

end Transitions

/-! ## 2. Compact Callee Call Wrappers -/

section CallWrappers
variable {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
variable {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}

private theorem commit_call_assignUnit {lit : BitVec 32} {mL : Mem 64}
    {k : Tup Val [Ty.bool] → E64} (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL) (hmL : CommitMem hp hL vsL R mL)
    (hlit_lt : lit.toNat < 2 * hL.cur_vars.toNat)
    (hlit_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hk : ∀ ok h1 vs1 m1, CommitStateOk F0 F_cur h0 vs0 h1 vs1 →
      (ok = false → F0.Unsat) → CommitMem hp h1 vs1 R m1 → wp Γ Q X (k (ok, ())) m1) :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
      (.var hp, .var lit, ()) k) mL := by
  refine head_wp_call rfl (hUnit _ mL _ X ?_)
  dsimp only [Clause.assignUnitSpec, vals, Arg.val]
  refine ⟨F0, F_cur, hL, vsL, ArrSet hL (bveCommitArrs.filter (· ∉ assignUnitArrs)) vsL ⋆ R,
    ⟨hst.bounds.max_vars_lt, hst.bounds.cur_vars_le, hst.bounds.trail_end_le,
     hst.bounds.propagated_le, hL.cur_level.isLt,
     fun a ha => hst.arr_lens a ((by decide : assignUnitArrs ⊆ bveCommitArrs) ha),
     coreWitnessInv_to_clauseTrailOk hst.witness⟩, fun _ => hlit_ent,
    cm_carve_eq hp hL vsL R assignUnitArrs (by decide) (by decide) ▸ hmL,
    fun ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs1 m1 hpost hm1 => ?_⟩
  let h1 := assignUnitHdr hL te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
  have hrem : ArrSet hL (bveCommitArrs.filter (· ∉ assignUnitArrs)) vsL =
      ArrSet h1 (bveCommitArrs.filter (· ∉ assignUnitArrs)) vs1 :=
    (ArrSet.congr_hdr (h := hL) (h' := h1) rfl).trans
      (ArrSet.congr_vals fun a ha =>
        hpost.unowned_eq a (of_decide_eq_true (List.mem_filter.mp ha).2)).symm
  exact hk ok h1 vs1 m1 (commit_after_assignUnit hst hpost)
    (fun hf => (hpost.on_false_lt hlit_lt hf).1)
    (cm_repack_sub (by decide) (by decide) rfl hrem hm1)

private theorem commit_call_addBin {l0 l1 : BitVec 32} {mL : Mem 64} {k : Tup Val [i64] → E64}
    (hBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL) (hmL : CommitMem hp hL vsL R mL)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]))
    (hk : ∀ br h1 vs1 m1, CommitStateOk F0 F_cur h0 vs0 h1 vs1 →
      (br = 20#64 → F0.Unsat) → CommitMem hp h1 vs1 R m1 → wp Γ Q X (k (br, ())) m1) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
      (.var hp, .var l0, .var l1, ()) k) mL := by
  refine head_wp_call rfl (hBin _ mL _ X ?_)
  dsimp only [addBinTopSpec, addBinSpec, vals, Arg.val]
  refine ⟨F0, F_cur, hL, vsL, ArrSet hL (bveCommitArrs.filter (· ∉ addBinArrs)) vsL ⋆ R,
    ⟨hst.bounds.max_vars_lt, hst.bounds.wcap_lt, hst.bounds.cur_vars_le, hst.bounds.wlen_le,
     hst.bounds.trail_end_le, hst.bounds.propagated_le, hst.frame.cur_level_zero,
     fun a ha => hst.arr_lens a ((by decide : addBinArrs ⊆ bveCommitArrs) ha),
     coreWitnessInv_to_clauseTrailOk hst.witness, modeWatchesInv_layout hst.witness.watches⟩,
    ⟨F_cur, hL.arena_len.toNat, vsL.arena, hst.witness.watches⟩, fun _ _ => hent,
    cm_carve_eq hp hL vsL R addBinArrs (by decide) (by decide) ▸ hmL,
    fun br te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs1 m1 hpost hm1 => ?_⟩
  let h1 := addBinHdr hL te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
  have hrem : ArrSet hL (bveCommitArrs.filter (· ∉ addBinArrs)) vsL =
      ArrSet h1 (bveCommitArrs.filter (· ∉ addBinArrs)) vs1 :=
    (ArrSet.congr_hdr (h := hL) (h' := h1) rfl).trans
      (ArrSet.congr_vals fun a ha =>
        hpost.unowned_eq a (of_decide_eq_true (List.mem_filter.mp ha).2)).symm
  exact hk br h1 vs1 m1 (commit_after_addBin hst hpost) (fun h20 => (hpost.on_20 h20).1)
    (cm_repack_sub (by decide) (by decide) rfl hrem hm1)

private theorem commit_call_heapUpd {hlen : BitVec 64} {v : BitVec 32} {mL : Mem 64}
    {k : Tup Val [] → E64} (hUpd : Γ.Has "kissat_elim_heap_update" elimHeapUpdateSpec)
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL) (hmL : CommitMem hp hL vsL R mL)
    (hk : ∀ vs1 m1, vs1.arena = vsL.arena →
      CommitStateOk F0 F_cur h0 vs0 hL vs1 → CommitMem hp hL vs1 R m1 → wp Γ Q X (k ()) m1) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := []) "kissat_elim_heap_update"
      (.var hp, .var hlen, .var v, ()) k) mL := by
  refine head_wp_call rfl (hUpd _ mL _ X ?_)
  dsimp only [elimHeapUpdateSpec, vals, Arg.val]
  refine ⟨hL, vsL.watch_vec, vsL.watch_stk, vsL.q_stamp, vsL.work_stk1, vsL.work_stk2,
    vsL.score, vsL.sim_sig, ArrSet hL (bveCommitArrs.filter (· ∉ heapUpdArrs)) vsL ⋆ R,
    ⟨⟨hst.bounds.max_vars_lt, hst.bounds.wcap_lt, hst.bounds.cur_vars_le, hst.bounds.wlen_le,
      hst.arr_lens .watch_vec (by decide), hst.arr_lens .watch_stk (by decide),
      hst.arr_lens .q_stamp (by decide), hst.arr_lens .score (by decide)⟩,
     ⟨hst.bounds.max_vars_lt, hst.bounds.cur_vars_le,
      hst.arr_lens .work_stk1 (by decide), hst.arr_lens .sim_sig (by decide)⟩⟩,
    hst.arr_lens .work_stk2 (by decide), modeWatchesInv_layout hst.witness.watches,
    cm_carve_sub (by decide) (by decide) (arrSet_heapUpd_eq hp hL vsL) hmL,
    fun ws1' ss' m1 hws1' hss' hm1 => ?_⟩
  let vs1 := (vsL.set .work_stk1 ws1').set .sim_sig ss'
  exact hk vs1 m1 rfl (commit_after_heap_upd hst hws1' hss')
    (cm_repack_sub (by decide) (by decide) (arrSet_heapUpd_eq hp hL vs1)
      ((arrSet_rem_set .work_stk1 (by decide) ws1').trans
        (arrSet_rem_set .sim_sig (by decide) ss')) hm1)

private theorem commit_call_mark {lk : BitVec 32} {hA : FullHdr} {vsF : ArrVals}
    {arK flK guK : List (BitVec 32)} {mK : Mem 64} {k : Tup Val [] → E64}
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hcv_lt : hA.cur_vars.toNat < 2 ^ 32) (hcv_le : hA.cur_vars.toNat ≤ flK.length)
    (hgu_len : guK.length = 64) (hvk_lt : lk.toNat / 2 < hA.cur_vars.toNat)
    (hmK : CommitMem hp hA (((vsF.set .arena arK).set .flags flK).set .glue_used guK) R mK)
    (hk : ∀ fl' gu' m', fl'.length = flK.length → gu'.length = 64 → gu'[23]? = guK[23]? →
      CommitMem hp hA (((vsF.set .arena arK).set .flags fl').set .glue_used gu') R m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
      (.var hp, .var lk, ()) k) mK := by
  let vsK := ((vsF.set .arena arK).set .flags flK).set .glue_used guK
  refine head_wp_call rfl (hMark _ mK _ X ?_)
  dsimp only [markAddedLiteralSpec, vals, Arg.val]
  refine ⟨hA, flK, guK, ArrSet hA (bveCommitArrs.filter (· ∉ markArrs)) vsK ⋆ R,
    hcv_lt, hcv_le, hgu_len, cm_carve_sub (by decide) (by decide) (arrSet_mark_eq hp hA vsK) hmK,
    ?_⟩
  rw [ite_eq_right (Nat.not_le.mpr hvk_lt)]; intro m' hm'
  let v := lk.toNat / 2; let fv := flK[v]?.getD 0#32
  let fbit := if (lk &&& 1#32) ≠ 0#32 then 64#32 else 32#32
  let fl' := flK.set v (fv ||| 8#32 ||| fbit)
  let gu' := if (fv &&& fbit) = 0#32
    then extSet64List guK 24 (extGet64Val guK 24 + 1#64) else guK
  let vs' := ((vsF.set .arena arK).set .flags fl').set .glue_used gu'
  have hguP : gu'.length = 64 ∧ gu'[23]? = guK[23]? := by
    dsimp only [gu']; by_cases h0 : (fv &&& fbit) = 0#32
    · rw [ite_eq_left h0]; unfold extSet64List
      exact ⟨List.length_set.trans (List.length_set.trans hgu_len),
        by rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]⟩
    · rw [ite_eq_right h0]; exact ⟨hgu_len, rfl⟩
  have hrem : ArrSet hA (bveCommitArrs.filter (· ∉ markArrs)) vsK =
      ArrSet hA (bveCommitArrs.filter (· ∉ markArrs)) vs' :=
    ((arrSet_rem_set .glue_used (by decide) guK).symm.trans
      (arrSet_rem_set .flags (by decide) flK).symm).trans
      ((arrSet_rem_set .flags (by decide) fl').trans (arrSet_rem_set .glue_used (by decide) gu'))
  exact hk fl' gu' m' List.length_set hguP.1 hguP.2
    (cm_repack_sub (by decide) (by decide) (arrSet_mark_eq hp hA vs') hrem hm')

private theorem commit_call_pushWatch {lk nsz cr32 : BitVec 32} {mP : Mem 64}
    {k : Tup Val [.bool] → E64} (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hdm0 : h0.dense_mode ≠ 0#64) (hnsz_ge3 : 3 ≤ nsz.toNat) (hsz_lt31 : nsz.toNat < 2 ^ 31)
    (hcr_lt31 : cr32.toNat < 2 ^ 31)
    (href : cr32.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hstP : CommitStateOk F0 F_cur h0 vs0 hL vsL) (hmP : CommitMem hp hL vsL R mP)
    (hk : ∀ ok wlen' wusable' wvec' wstk' wsort' mP1,
      let hP1 := (hL.set_wlen wlen').set_wusable wusable'
      let vsP1 := ((vsL.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
      CommitStateOk F0 F_cur h0 vs0 hP1 vsP1 → CommitMem hp hP1 vsP1 R mP1 →
      wp Γ Q X (k (ok, ())) mP1) :
    wp Γ Q X (.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
      (.var hp, .var lk, .var (nsz &&& 0x7FFFFFFF#32), .var cr32, .imm 2#32, ()) k) mP := by
  refine head_wp_call rfl (hPush _ mP _ X ?_)
  dsimp only [pushWatchSpec, pushWatchSpecWith, elimEmpFrame, vals, Arg.val]
  refine ⟨hL, vsL.watch_vec, vsL.watch_stk, vsL.wsort,
    ArrSet hL (bveCommitArrs.filter (· ∉ pushArrs)) vsL ⋆ R,
    ⟨hstP.bounds.max_vars_lt, hstP.bounds.wcap_lt, hstP.bounds.cur_vars_le, hstP.bounds.wlen_le,
     hstP.arr_lens .watch_vec (by decide), hstP.arr_lens .watch_stk (by decide),
     hstP.arr_lens .wsort (by decide)⟩,
    modeWatchesInv_layout hstP.witness.watches, (fun h => by cases h),
    fun _ => ⟨by rw [fwd_bv32_mask_7fffffff_eq hsz_lt31]; exact fwd_bv32_ne_sent_of_lt hsz_lt31,
      fwd_bv32_ne_sent_of_lt hcr_lt31⟩,
    by rw [sep_emp]; exact cm_carve_sub (by decide) (by decide) (arrSet_push_eq hp hL vsL) hmP,
    fun ok wlen' wusable' wvec' wstk' wsort' mP1 hpost hmP1 => ?_⟩
  let hP1 := (hL.set_wlen wlen').set_wusable wusable'
  let vsP1 := ((vsL.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  rw [sep_emp] at hmP1
  have hrem : ArrSet hL (bveCommitArrs.filter (· ∉ pushArrs)) vsL =
      ArrSet hP1 (bveCommitArrs.filter (· ∉ pushArrs)) vsP1 :=
    (ArrSet.congr_hdr (h := hL) (h' := hP1) rfl).trans
      ((arrSet_rem_set .watch_vec (by decide) wvec').trans
        ((arrSet_rem_set .watch_stk (by decide) wstk').trans
          (arrSet_rem_set .wsort (by decide) wsort')))
  exact hk ok wlen' wusable' wvec' wstk' wsort' mP1
    (commit_after_push (wusable' := wusable') hstP hdm0 hnsz_ge3 hsz_lt31 hcr_lt31 href hpost)
    (cm_repack_sub (by decide) (by decide) (arrSet_push_eq hp hP1 vsP1) hrem hmP1)

private theorem commit_call_alloc {nsz : BitVec 32} {mF : Mem 64} {k : Tup Val [i64] → E64}
    (hAlloc : Γ.Has "kissat_allocate_clause" allocClauseSpec)
    (hstF : CommitStateOk F0 F_cur h0 vs0 hL vsL) (hmF : CommitMem hp hL vsL R mF)
    (hOom : hL.arena_cap.toNat - hL.arena_len.toNat < 3 + nsz.toNat →
      wp Γ Q X (k (0xFFFFFFFF#64, ())) mF)
    (hOk : ∀ mA, hL.arena_len.toNat + 3 + nsz.toNat ≤ hL.arena_cap.toNat →
      let a := hL.arena_len.toNat
      let hA := hL.set_arena_len (hL.arena_len + 3#64 + nsz.setWidth 64)
      let arA := (((vsL.arena.set a (arenaHdrWord 0#32 false)).set (a + 1) 2#32).set (a + 2) nsz)
      CommitMem hp hA (vsL.set .arena arA) R mA → wp Γ Q X (k (hL.arena_len, ())) mA) :
    wp Γ Q X (.call (as := [i64, i32, i32, .bool]) (bs := [i64]) "kissat_allocate_clause"
      (.var hp, .var nsz, .imm 0#32, .imm false, ()) k) mF := by
  refine head_wp_call rfl (hAlloc _ mF _ X ?_)
  dsimp only [allocClauseSpec, vals, Arg.val]
  refine ⟨hL, vsL.arena, ArrSet hL (bveCommitArrs.filter (· ∉ allocArrs)) vsL ⋆ R,
    ⟨hstF.bounds.arena_len_le, hstF.arr_lens .arena (by decide),
     Nat.lt_trans hstF.bounds.arena_cap_lt (by decide)⟩,
    cm_carve_sub (by decide) (by decide) (arrSet_alloc_eq hp hL vsL) hmF, ?_⟩
  by_cases hlt : hL.arena_cap.toNat - hL.arena_len.toNat < 3 + nsz.toNat
  · rw [ite_eq_left hlt]; exact hOom hlt
  · rw [ite_eq_right hlt]; intro mA hmA
    have hcap : hL.arena_len.toNat + 3 + nsz.toNat ≤ hL.arena_cap.toNat := by
      have h1 := Nat.add_le_of_le_sub hstF.bounds.arena_len_le (Nat.le_of_not_lt hlt)
      rw [Nat.add_comm, ← Nat.add_assoc] at h1; exact h1
    let a := hL.arena_len.toNat
    let hA := hL.set_arena_len (hL.arena_len + 3#64 + nsz.setWidth 64)
    let arA := (((vsL.arena.set a (arenaHdrWord 0#32 false)).set (a + 1) 2#32).set (a + 2) nsz)
    have hrem : ArrSet hL (bveCommitArrs.filter (· ∉ allocArrs)) vsL =
        ArrSet hA (bveCommitArrs.filter (· ∉ allocArrs)) (vsL.set .arena arA) :=
      (ArrSet.congr_hdr (h := hL) (h' := hA) rfl).trans (arrSet_rem_set .arena (by decide) arA)
    exact hOk mA hcap
      (cm_repack_sub (by decide) (by decide) (arrSet_alloc_eq hp hA (vsL.set .arena arA)) hrem hmA)

end CallWrappers

/-! ## 3. Compact Phase Proofs -/

private def CommitCtx (Γ : Env) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp r_end : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (Q : Post [i64]) : Prop :=
  (Γ.Has "kissat_assign_unit" Clause.assignUnitSpec ∧
   Γ.Has "kissat_new_binary_clause" addBinTopSpec ∧
   Γ.Has "kissat_allocate_clause" allocClauseSpec) ∧
  (Γ.Has "kissat_push_watch" pushWatchSpec ∧
   Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec ∧
   Γ.Has "kissat_elim_heap_update" elimHeapUpdateSpec) ∧
  (DenseHdrBounds h0 ∧ 1060 ≤ h0.scratch_cap.toNat ∧ h0.scratch_cap.toNat < dimacsBound ∧
   h0.dense_mode ≠ 0#64 ∧ r_end.toNat ≤ h0.scratch_cap.toNat ∧
   vs0.scratch_buf.length = h0.scratch_cap.toNat) ∧
  (∀ r h' vs' m', CommitStateOk F0 F_cur h0 vs0 h' vs' →
    (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
    CommitMem hp h' vs' R m' → Q (r, ()) m')

section CtxProj
variable {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)} {hp r_end : BitVec 64}
variable {h0 : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]}
private theorem CommitCtx.hUnit (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q) :
    Γ.Has "kissat_assign_unit" Clause.assignUnitSpec := c.1.1
private theorem CommitCtx.hBin (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q) :
    Γ.Has "kissat_new_binary_clause" addBinTopSpec := c.1.2.1
private theorem CommitCtx.hAlloc (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q) :
    Γ.Has "kissat_allocate_clause" allocClauseSpec := c.1.2.2
private theorem CommitCtx.hPush (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q) :
    Γ.Has "kissat_push_watch" pushWatchSpec := c.2.1.1
private theorem CommitCtx.hMark (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q) :
    Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec := c.2.1.2.1
private theorem CommitCtx.hUpd (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q) :
    Γ.Has "kissat_elim_heap_update" elimHeapUpdateSpec := c.2.1.2.2
private theorem CommitCtx.hb0 (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q) :
    DenseHdrBounds h0 := c.2.2.1.1
private theorem CommitCtx.hsc_min (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q) :
    1060 ≤ h0.scratch_cap.toNat := c.2.2.1.2.1
private theorem CommitCtx.hsc0 (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q) :
    h0.scratch_cap.toNat < dimacsBound := c.2.2.1.2.2.1
private theorem CommitCtx.hdm0 (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q) :
    h0.dense_mode ≠ 0#64 := c.2.2.1.2.2.2.1
private theorem CommitCtx.hre0 (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q) :
    r_end.toNat ≤ h0.scratch_cap.toNat := c.2.2.1.2.2.2.2.1
private theorem CommitCtx.hscr0 (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q) :
    vs0.scratch_buf.length = h0.scratch_cap.toNat := c.2.2.1.2.2.2.2.2
private theorem CommitCtx.hRet (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q) :
    ∀ r h' vs' m', CommitStateOk F0 F_cur h0 vs0 h' vs' →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      CommitMem hp h' vs' R m' → Q (r, ()) m' := c.2.2.2
end CtxProj

private def ResSliceOk (F_cur : List (List Nat)) (h0 : FullHdr) (vs0 : ArrVals)
    (r_end p0 : BitVec 64) (szv : BitVec 32) (sz : Nat) : Prop :=
  (p0.toNat + 1 + sz ≤ r_end.toNat ∧ szv.toNat = sz ∧ sz ≤ h0.cur_vars.toNat) ∧
  ((∀ j < sz, (vs0.scratch_buf[p0.toNat + 1 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
   ((List.range sz).map fun k => (vs0.scratch_buf[p0.toNat + 1 + k]?.getD 0#32).toNat / 2).Nodup ∧
   (cnfOfClauses F_cur).EntailsClause
     (cnfClause ((List.range sz).map fun k =>
       (vs0.scratch_buf[p0.toNat + 1 + k]?.getD 0#32).toNat))) ∧
  ((p0 + 1#64 + szv.setWidth 64).toNat ≤ r_end.toNat ∧
   r_end.toNat - (p0 + 1#64 + szv.setWidth 64).toNat < r_end.toNat - p0.toNat ∧
   ResBufOk F_cur h0.cur_vars.toNat vs0.scratch_buf r_end.toNat (p0 + 1#64 + szv.setWidth 64).toNat)
private def FltClauseOk (F_cur : List (List Nat)) (h0 : FullHdr) (nsz : BitVec 32)
    (tmpF : List (BitVec 32)) : Prop :=
  (nsz.toNat ≤ tmpF.length ∧ tmpF.length = h0.max_vars.toNat) ∧
  (∀ j < nsz.toNat, (tmpF[j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
  ((List.range nsz.toNat).map fun j => (tmpF[j]?.getD 0#32).toNat / 2).Nodup ∧
  (cnfOfClauses F_cur).EntailsClause
    (cnfClause ((List.range nsz.toNat).map fun j => (tmpF[j]?.getD 0#32).toNat))
private def CommitFltPost (h0 : FullHdr) (vs0 vsL : ArrVals) (p_nat sz : Nat)
    (R_flt : Mem 64 → Prop) (sat : Bool) (nsz : BitVec 32) (tmpF : List (BitVec 32))
    (mF : Mem 64) : Prop :=
  tmpF.length = h0.max_vars.toNat ∧
  (sat = false →
    nsz.toNat = (commitFltLits vs0 vsL p_nat sz).length ∧
    (∀ j < nsz.toNat, (tmpF[j]?.getD 0#32).toNat = (commitFltLits vs0 vsL p_nat sz)[j]?.getD 0) ∧
    (∀ l ∈ commitOrigLits vs0 p_nat sz, vsL.values[l]?.getD 0#8 ≠ 1#8)) ∧
  (array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
    (array (t := i32) h0.tmp_lits tmpF ⋆ (array (t := i8) h0.values vsL.values ⋆ R_flt))) mF
private def CommitFltInv (h0 : FullHdr) (vs0 vsL : ArrVals) (p_nat sz : Nat)
    (R_flt : Mem 64 → Prop) (nsz k : BitVec 32) (tmpK : List (BitVec 32)) (mK : Mem 64) : Prop :=
  k.toNat ≤ sz ∧ tmpK.length = h0.max_vars.toNat ∧
  nsz.toNat = (commitFltLits vs0 vsL p_nat k.toNat).length ∧
  (∀ j < nsz.toNat, (tmpK[j]?.getD 0#32).toNat =
    (commitFltLits vs0 vsL p_nat k.toNat)[j]?.getD 0) ∧
  (∀ l ∈ commitOrigLits vs0 p_nat k.toNat, vsL.values[l]?.getD 0#8 ≠ 1#8) ∧
  (array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
    (array (t := i32) h0.tmp_lits tmpK ⋆ (array (t := i8) h0.values vsL.values ⋆ R_flt))) mK
private def CommitOuterInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp r_end : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (p : BitVec 64) (hL : FullHdr)
    (vsL : ArrVals) (mL : Mem 64) : Prop :=
  p.toNat ≤ r_end.toNat ∧ ResBufOk F_cur h0.cur_vars.toNat vs0.scratch_buf r_end.toNat p.toNat ∧
  CommitStateOk F0 F_cur h0 vs0 hL vsL ∧ CommitMem hp hL vsL R mL
private def CommitCpInv (hp : BitVec 64) (h0 hL hA : FullHdr) (vsL vsF : ArrVals)
    (nsz : BitVec 32) (arS0 tmpF : List (BitVec 32)) (R : Mem 64 → Prop) (k : BitVec 32)
    (arK flK guK : List (BitVec 32)) (mK : Mem 64) : Prop :=
  (k.toNat ≤ nsz.toNat ∧ arK.length = h0.arena_cap.toNat ∧
   flK.length = h0.max_vars.toNat ∧ guK.length = 64 ∧ guK[23]? = vsL.glue_used[23]?) ∧
  ((∀ i < hL.arena_len.toNat + 3, arK[i]? = arS0[i]?) ∧
   (∀ j < k.toNat, arK[hL.arena_len.toNat + 3 + j]? = tmpF[j]?)) ∧
  CommitMem hp hA (((vsF.set .arena arK).set .flags flK).set .glue_used guK) R mK
private def CommitPsInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 hA : FullHdr) (vs0 : ArrVals) (nsz : BitVec 32) (arK : List (BitVec 32))
    (R : Mem 64 → Prop) (kP : BitVec 32) (hP : FullHdr) (vsP : ArrVals) (mP : Mem 64) : Prop :=
  (kP.toNat ≤ nsz.toNat ∧ hP.arena_len = hA.arena_len ∧ vsP.arena = arK) ∧
  CommitStateOk F0 F_cur h0 vs0 hP vsP ∧ CommitMem hp hP vsP R mP
private def CommitUpInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 hN : FullHdr) (vs0 : ArrVals) (nsz : BitVec 32) (arK : List (BitVec 32))
    (R : Mem 64 → Prop) (kU : BitVec 32) (vsU : ArrVals) (mU : Mem 64) : Prop :=
  kU.toNat ≤ nsz.toNat ∧ vsU.arena = arK ∧
  CommitStateOk F0 F_cur h0 vs0 hN vsU ∧ CommitMem hp hN vsU R mU

section Phases
variable {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)} {hp r_end : BitVec 64}
variable {h0 : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}

private theorem cr_up_loop_wp {hL hN : FullHdr} {vsP : ArrVals} {mN : Mem 64}
    {nsz hidx : BitVec 32} {arK : List (BitVec 32)} {Js : Cont [i32]}
    (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hcap_ok : hL.arena_len.toNat + 3 + nsz.toNat ≤ h0.arena_cap.toNat)
    (harK_len : arK.length = h0.arena_cap.toNat) (har0_eq : hL.arena = h0.arena)
    (harP_eq : vsP.arena = arK) (hstN : CommitStateOk F0 F_cur h0 vs0 hN vsP)
    (hmN : CommitMem hp hN vsP R mN)
    (hJs : ∀ kB hS vsS mS, CommitStateOk F0 F_cur h0 vs0 hS vsS →
      CommitMem hp hS vsS R mS → Js (kB, ()) mS) :
    wp Γ Q X (eUpLoop hp h0.scratch_buf hL.arena hL.arena_len hidx nsz Js) mN := by
  have hac64 : h0.arena_cap.toNat < 2 ^ 64 := Nat.lt_trans c.hb0.arena_cap_lt (by decide)
  refine wp_loop_group (fun n xs m' => ∃ vsU, nsz.toNat - xs.fst.toNat = n ∧
      CommitUpInv F0 F_cur hp h0 hN vs0 nsz arK R xs.fst vsU m')
    (fun _ _ xs mU hUp hx => Exists.elim hx fun vsU hX => ?_)
    (fun _ hUp => head_wp_jump rfl rfl
      (hUp (nsz.toNat - (0#32).toNat) (0#32, ()) mN ⟨vsP, rfl, Nat.zero_le _, harP_eq, hstN, hmN⟩))
  let kU := xs.fst; have hI := hX.2; have hstU := hI.2.2.1; have hmU := hI.2.2.2
  refine cr_jnz_ult (fun hkU_lt => ?_) (fun _ => head_wp_jump rfl rfl (hJs kU hN vsU mU hstU hmU))
  have hscr_ptr : hN.scratch_buf = h0.scratch_buf :=
    congrArg FullHdrCfg.scratch_buf hstU.frame.hdr.cfg
  have har_ptr : hN.arena = hL.arena :=
    (congrArg FullHdrCfg.arena hstU.frame.hdr.cfg).trans har0_eq.symm
  have hscr_lt : hidx.toNat < vsU.scratch_buf.length := hstU.scr_eq.symm ▸ hhidx_lt
  have har_idx : hL.arena_len.toNat + 3 + kU.toNat < vsU.arena.length :=
    hI.2.1.symm ▸ harK_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkU_lt _) hcap_ok
  have hfit : hL.arena_len.toNat + 3 + kU.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkU_lt _) hcap_ok) hac64
  have hkU1_n : (kU + 1#32).toNat = kU.toNat + 1 := cr_add1_32_le hkU_lt nsz.isLt
  refine cr_ld_ar32 hscr_lt (cm_focus1_at .scratch_buf (by decide) hscr_ptr hmU) <|
    head_wp_zext rfl (by decide) <|
    cr_ld_ar_add3 hfit har_idx (cm_focus1_at .arena (by decide) har_ptr hmU) <|
    head_wp_lshr_imm (c := 1) rfl (by decide) <|
    commit_call_heapUpd c.hUpd hstU hmU fun vsU1 mU1 harU1 hstU1 hmU1 =>
    head_wp_add rfl rfl <| head_wp_jump rfl rfl
      (hUp (nsz.toNat - (kU + 1#32).toNat) (kU + 1#32, ()) mU1
        (hX.1 ▸ hkU1_n.symm ▸ cr_sub_succ_lt hkU_lt)
        ⟨vsU1, rfl, hkU1_n.symm ▸ Nat.succ_le_of_lt hkU_lt, harU1.trans hI.2.1, hstU1, hmU1⟩)

private theorem cr_ps_loop_wp {hL hA : FullHdr} {vsA : ArrVals} {mK : Mem 64}
    {nsz hidx : BitVec 32} {arK : List (BitVec 32)} {Js : Cont [i32]}
    (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hcap_ok : hL.arena_len.toNat + 3 + nsz.toNat ≤ h0.arena_cap.toNat)
    (hnsz_ge3 : 3 ≤ nsz.toNat) (hsz_lt31 : nsz.toNat < 2 ^ 31)
    (hcr_lt31 : hL.arena_len.toNat < 2 ^ 31) (harK_len : arK.length = h0.arena_cap.toNat)
    (hcr_lt_ar : hL.arena_len.toNat < arK.length) (har0_eq : hL.arena = h0.arena)
    (hvsA_ar : vsA.arena = arK)
    (harK_lits : ∀ j < nsz.toNat,
      (arK[hL.arena_len.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (href_al : hL.arena_len.toNat ∈ arenaClauseRefs arK hA.arena_len.toNat)
    (hstA : CommitStateOk F0 F_cur h0 vs0 hA vsA) (hmA : CommitMem hp hA vsA R mK)
    (hJs : ∀ kB hS vsS mS, CommitStateOk F0 F_cur h0 vs0 hS vsS →
      CommitMem hp hS vsS R mS → Js (kB, ()) mS) :
    wp Γ Q X (ePsLoop hp h0.scratch_buf hL.arena hL.arena_len hidx nsz Js) mK := by
  have hac64 : h0.arena_cap.toNat < 2 ^ 64 := Nat.lt_trans c.hb0.arena_cap_lt (by decide)
  have hcr32_n : (hL.arena_len.setWidth 32).toNat = hL.arena_len.toNat :=
    cr_trunc32 (Nat.lt_trans hcr_lt31 (by decide))
  refine wp_loop_group (fun n xs m' => ∃ hP vsP, nsz.toNat - xs.fst.toNat = n ∧
      CommitPsInv F0 F_cur hp h0 hA vs0 nsz arK R xs.fst hP vsP m')
    (fun _ _ xs mP hPs hx => Exists.elim hx fun hP hx => Exists.elim hx fun vsP hX => ?_)
    (fun _ hPs => head_wp_jump rfl rfl (hPs (nsz.toNat - (0#32).toNat) (0#32, ()) mK
      ⟨hA, vsA, rfl, ⟨Nat.zero_le _, rfl, hvsA_ar⟩, hstA, hmA⟩))
  let kP := xs.fst; have hI := hX.2
  have hstP := hI.2.1; have hmP := hI.2.2; have harP := hI.1.2.2; have halP := hI.1.2.1
  refine cr_jnz_ult (fun hkP_lt => ?_) (fun _ =>
    cr_ld_hdr_cm (by decide) (FullHdr.slice_num_irred hP) hmP <| head_wp_add rfl rfl <|
      cr_st_hdr_cm (by decide) (FullHdr.slice_num_irred hP)
        (FullHdr.set_num_irred_toBytes hP _) rfl hmP fun mN hmN =>
        cr_up_loop_wp c hhidx_lt hcap_ok harK_len har0_eq harP
          (commit_after_num_irred hstP _) hmN hJs)
  have harP_ptr : hP.arena = hL.arena :=
    (congrArg FullHdrCfg.arena hstP.frame.hdr.cfg).trans har0_eq.symm
  have harP_idx : hL.arena_len.toNat + 3 + kP.toNat < vsP.arena.length :=
    harP.symm ▸ harK_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkP_lt _) hcap_ok
  have hfit : hL.arena_len.toNat + 3 + kP.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkP_lt _) hcap_ok) hac64
  have hkP1_n : (kP + 1#32).toNat = kP.toNat + 1 := cr_add1_32_le hkP_lt nsz.isLt
  refine cr_ld_ar_add3 hfit harP_idx (cm_focus1_at .arena (by decide) harP_ptr hmP) <|
    head_wp_and rfl rfl <| head_wp_trunc rfl (by decide) <|
    commit_call_pushWatch c.hPush c.hdm0 hnsz_ge3 hsz_lt31 (hcr32_n ▸ hcr_lt31)
      (by dsimp only [Arg.val]; rw [hcr32_n, harP, halP]; exact href_al) hstP hmP
      fun ok wlen' wusable' wvec' wstk' wsort' mP1 hstP1 hmP1 => ?_
  let hP1 := (hP.set_wlen wlen').set_wusable wusable'
  let vsP1 := ((vsP.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  refine head_wp_jnz rfl (fun _ => ?_) (fun _ => ?_)
  · refine cr_join0_1
      (fun ws2' m2 => CommitPsInv F0 F_cur hp h0 hA vs0 nsz arK R (kP + 1#32) hP1
        (vsP1.set .work_stk2 ws2') m2)
      (fun ws2' m2 hJ2 => head_wp_add rfl rfl <| head_wp_jump rfl rfl
        (hPs (nsz.toNat - (kP + 1#32).toNat) (kP + 1#32, ()) m2
          (hX.1 ▸ hkP1_n.symm ▸ cr_sub_succ_lt hkP_lt) ⟨hP1, vsP1.set .work_stk2 ws2', rfl, hJ2⟩))
      (fun _ hJo => cr_ld_hdr_cm (by decide) (FullHdr.slice_ant_sz hP1) hmP1 <|
        cr_jnz_eq_vi (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJo vsP1.work_stk2 mP1
          ⟨⟨hkP1_n.symm ▸ Nat.succ_le_of_lt hkP_lt, halP, harP⟩,
           commit_after_ws2 hstP1 (hstP1.arr_lens .work_stk2 (by decide)),
           cr_set_self vsP1 .work_stk2 ▸ hmP1⟩)))
    have hlk_lt : (vsP.arena[hL.arena_len.toNat + 3 + kP.toNat]'harP_idx).toNat <
        vsP1.work_stk2.length := by
      have h1 := harK_lits kP.toNat hkP_lt
      rw [← harP, List.getElem?_eq_getElem harP_idx, Option.getD_some] at h1
      have hws2_l : vsP1.work_stk2.length = 2 * hP1.max_vars.toNat :=
        hstP1.arr_lens .work_stk2 (by decide)
      rw [hws2_l, ← hstP1.frame.hdr.cur_vars] at *
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 2 hstP1.bounds.cur_vars_le)
    have hmW := cm_focus1_at .work_stk2 (by decide) rfl hmP1
    exact cr_ld_hdr_cm (by decide) (FullHdr.slice_work_stk2 hP1) hmP1 <|
      head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      cr_ld_ar32 hlk_lt hmW <| head_wp_add rfl rfl <| wp_store_array (t := i32) (by decide)
        (show hP1.work_stk2 + _ * 4#64 = hP1.work_stk2 + BitVec.ofNat 64 (4 * _) by
          dsimp only [Arg.val]; rw [cr_mul4_eq, cr_zext64]) hlk_lt hmW fun m2 hm2 =>
      head_wp_jump rfl rfl (hJo _ m2
        ⟨⟨hkP1_n.symm ▸ Nat.succ_le_of_lt hkP_lt, halP, harP⟩,
         commit_after_ws2 hstP1 (List.length_set.trans (hstP1.arr_lens .work_stk2 (by decide))),
         cm_unfocus1_at .work_stk2 (by decide) _ rfl hm2⟩)
  · have hcr_lt_vsP1 : hL.arena_len.toNat < vsP1.arena.length := harP.symm ▸ hcr_lt_ar
    have harP1_ptr : ArrayFieldTag.ptr hP1 .arena = hL.arena := harP_ptr
    have hmF1 := cm_focus1_at (h := hP1) (vs := vsP1) .arena (by decide) harP1_ptr hmP1
    refine cr_or_ar64 hcr_lt_vsP1 hmF1 fun mG0 hmG0 => ?_
    let arG := vsP1.arena.set hL.arena_len.toNat
      (vsP1.arena[hL.arena_len.toNat]'hcr_lt_vsP1 ||| 0x00080000#32)
    have hmG0' : CommitMem hp hP1 (vsP1.set .arena arG) R mG0 :=
      cm_unfocus1_at (h := hP1) (vs := vsP1) .arena (by decide) arG harP1_ptr hmG0
    refine cr_ld_hdr_cm (by decide) (FullHdr.slice_arena_garbage hP1) hmG0' <|
      head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      cr_st_hdr_cm (by decide) (FullHdr.slice_arena_garbage hP1)
        (FullHdr.set_arena_garbage_toBytes hP1 _) rfl hmG0' fun mG1 hmG1 => ?_
    let ag := hP1.arena_garbage + 3#64 + nsz.setWidth 64
    let hG1 := hP1.set_arena_garbage ag
    refine cr_st_hdr_cm (by decide) (FullHdr.slice_oom hG1)
      (FullHdr.set_oom_toBytes hG1 1#64) rfl hmG1 fun mG2 hmG2 =>
      head_wp_ret rfl (c.hRet 2#64 (hG1.set_oom 1#64) (vsP1.set .arena arG) mG2
        (commit_after_push_oom (cr := hL.arena_len.toNat) (ag := ag) hstP1
          (by change hL.arena_len.toNat ∈ arenaClauseRefs vsP.arena hP.arena_len.toNat
              rw [harP, halP]; exact href_al) hcr_lt_vsP1)
        (Or.inr (Or.inl rfl)) (fun h => by cases h) hmG2)

private theorem cr_cp_loop_wp {hL : FullHdr} {vsL : ArrVals} {mS0 : Mem 64}
    {nsz hidx : BitVec 32} {tmpF arS0 : List (BitVec 32)} {Js : Cont [i32]}
    (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hnsz_ge3 : 3 ≤ nsz.toNat) (hcap_ok : hL.arena_len.toNat + 3 + nsz.toNat ≤ hL.arena_cap.toNat)
    (hfc : FltClauseOk F_cur h0 nsz tmpF) (harS0_len : arS0.length = h0.arena_cap.toNat)
    (h0s : arS0[hL.arena_len.toNat]? = some (arenaHdrWord 0#32 false ||| 0x01000000#32))
    (h1s : arS0[hL.arena_len.toNat + 1]? = some 2#32)
    (h2s : arS0[hL.arena_len.toNat + 2]? = some nsz)
    (hpref : ∀ i < hL.arena_len.toNat, arS0[i]? = vsL.arena[i]?)
    (hstF : CommitStateOk F0 F_cur h0 vs0 hL (vsL.set .tmp_lits tmpF))
    (hmS0 : CommitMem hp (hL.set_arena_len (hL.arena_len + 3#64 + nsz.setWidth 64))
      ((((vsL.set .tmp_lits tmpF).set .arena arS0).set .flags vsL.flags).set .glue_used
        vsL.glue_used) R mS0)
    (hJs : ∀ kB hS vsS mS, CommitStateOk F0 F_cur h0 vs0 hS vsS →
      CommitMem hp hS vsS R mS → Js (kB, ()) mS) :
    wp Γ Q X (eCpLoop hp h0.scratch_buf h0.tmp_lits h0.cur_vars hL.arena hL.arena_len hidx nsz
      Js) mS0 := by
  let hA := hL.set_arena_len (hL.arena_len + 3#64 + nsz.setWidth 64)
  let vsF := vsL.set .tmp_lits tmpF
  have hcfgL : h0.CfgEq hL := hstF.frame.hdr.cfg
  have hcvL : hL.cur_vars = h0.cur_vars := hstF.frame.hdr.cur_vars
  have hmvL : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcfgL
  have hacL : hL.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hcfgL
  have har0_eq : hL.arena = h0.arena := congrArg FullHdrCfg.arena hcfgL
  have hflL_len : vsL.flags.length = h0.max_vars.toNat := hmvL ▸ hstF.arr_lens .flags (by decide)
  have hguL_len : vsL.glue_used.length = 64 := hstF.arr_lens .glue_used (by decide)
  have hac64 : h0.arena_cap.toNat < 2 ^ 64 := Nat.lt_trans c.hb0.arena_cap_lt (by decide)
  have hcap0 : hL.arena_len.toNat + 3 + nsz.toNat ≤ h0.arena_cap.toNat := hacL ▸ hcap_ok
  have htmp_ptr : hA.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hcfgL
  refine wp_loop_group (fun n xs m' => ∃ arK flK guK, nsz.toNat - xs.fst.toNat = n ∧
      CommitCpInv hp h0 hL hA vsL vsF nsz arS0 tmpF R xs.fst arK flK guK m')
    (fun _ _ xs mK hCp hx => Exists.elim hx fun arK hx => Exists.elim hx fun flK hx =>
      Exists.elim hx fun guK hX => ?_)
    (fun _ hCp => head_wp_jump rfl rfl (hCp (nsz.toNat - (0#32).toNat) (0#32, ()) mS0
      ⟨arS0, vsL.flags, vsL.glue_used, rfl, ⟨Nat.zero_le _, harS0_len, hflL_len, hguL_len, rfl⟩,
       ⟨fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩, hmS0⟩))
  let k := xs.fst; have hI := hX.2
  have harK := hI.1.2.1; have hflK := hI.1.2.2.1; have hguK := hI.1.2.2.2.1
  have hgu23 := hI.1.2.2.2.2; have hhold := hI.2.1.1; have hmK := hI.2.2
  refine cr_jnz_ult (fun hk_lt => ?_) fun hge => ?_
  · have hk_tmp : k.toNat < tmpF.length := Nat.lt_of_lt_of_le hk_lt hfc.1.1
    have har_idx : hL.arena_len.toNat + 3 + k.toNat < arK.length :=
      harK.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hcap0
    have hfit : hL.arena_len.toNat + 3 + k.toNat < 2 ^ 64 :=
      Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hcap0) hac64
    have hk1_n : (k + 1#32).toNat = k.toNat + 1 := cr_add1_32_le hk_lt nsz.isLt
    refine cr_ld_ar32 hk_tmp (cm_focus1_at .tmp_lits (by decide) htmp_ptr hmK) <|
      head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <| wp_store_array (t := i32) (by decide)
        (show hL.arena + (hL.arena_len + 3#64 + k.setWidth 64) * 4#64 =
          hL.arena + BitVec.ofNat 64 (4 * (hL.arena_len.toNat + 3 + k.toNat)) by
            rw [cr_mul4_eq, cr_add3_zext hfit])
        har_idx (cm_focus1_at .arena (by decide) rfl hmK) fun mK1 hmK1 => ?_
    let lk := tmpF[k.toNat]'hk_tmp
    let arK1 := arK.set (hL.arena_len.toNat + 3 + k.toNat) lk
    have hmK1' : CommitMem hp hA (((vsF.set .arena arK1).set .flags flK).set .glue_used guK)
        R mK1 :=
      cr_set_ar_fl_gu vsF arK arK1 flK guK ▸ cm_unfocus1_at .arena (by decide) arK1 rfl hmK1
    have hhold1 : ∀ i < hL.arena_len.toNat + 3, arK1[i]? = arS0[i]? := fun i hi => by
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)))]
      exact hhold i hi
    have hlits1 : ∀ j < (k + 1#32).toNat, arK1[hL.arena_len.toNat + 3 + j]? = tmpF[j]? := by
      intro j hj; rw [hk1_n] at hj
      by_cases hjk : j = k.toNat
      · subst hjk; rw [List.getElem?_set_self har_idx, List.getElem?_eq_getElem hk_tmp]
      · have hlt_j : j < k.toNat := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjk
        rw [List.getElem?_set_ne fun heq => hjk (Nat.add_left_cancel heq).symm]
        exact hI.2.1.2 j hlt_j
    refine head_wp_lshr_imm (c := 1) rfl (by decide) <|
      wp_join_group (fun _ m2 => ∃ fl2 gu2,
          CommitCpInv hp h0 hL hA vsL vsF nsz arS0 tmpF R (k + 1#32) arK1 fl2 gu2 m2)
        (fun _ _ m2 hx => Exists.elim hx fun fl2 hx => Exists.elim hx fun gu2 hJ =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl (hCp (nsz.toNat - (k + 1#32).toNat)
            (k + 1#32, ()) m2 (hX.1 ▸ hk1_n.symm ▸ cr_sub_succ_lt hk_lt) ⟨arK1, fl2, gu2, rfl, hJ⟩))
        (fun _ hMk => head_wp_zext rfl (by decide) <| cr_jnz_ult (fun hvk_raw => ?_)
          (fun _ => head_wp_jump rfl rfl (hMk () mK1 ⟨flK, guK,
            ⟨hk1_n.symm ▸ Nat.succ_le_of_lt hk_lt, List.length_set.trans harK,
              hflK, hguK, hgu23⟩, ⟨hhold1, hlits1⟩, hmK1'⟩)))
    have hvk_lt : lk.toNat / 2 < hA.cur_vars.toNat := by
      change _ < hL.cur_vars.toNat; rw [hcvL]
      dsimp only [Arg.val] at hvk_raw; rwa [cr_zext64, cr_shr1_32] at hvk_raw
    have hcv32 : hA.cur_vars.toNat < 2 ^ 32 := by
      change hL.cur_vars.toNat < 2 ^ 32; rw [hcvL]
      exact Nat.lt_trans (Nat.lt_of_le_of_lt c.hb0.cur_vars_le c.hb0.max_vars_lt) (by decide)
    have hcv_fl : hA.cur_vars.toNat ≤ flK.length := by
      change hL.cur_vars.toNat ≤ flK.length; rw [hcvL, hflK]; exact c.hb0.cur_vars_le
    exact commit_call_mark c.hMark hcv32 hcv_fl hguK hvk_lt hmK1'
      fun fl2 gu2 m2 hfl2 hgu2 hgu23' hm2 => head_wp_jump rfl rfl (hMk () m2 ⟨fl2, gu2,
        ⟨hk1_n.symm ▸ Nat.succ_le_of_lt hk_lt, List.length_set.trans harK,
          hfl2.trans hflK, hgu2, hgu23'.trans hgu23⟩, ⟨hhold1, hlits1⟩, hm2⟩)
  · have hlits := Nat.le_antisymm hI.1.1 hge ▸ hI.2.1.2
    have hhold' : ∀ i < hL.arena_len.toNat, arK[i]? = vsL.arena[i]? := fun i hi =>
      (hhold i (Nat.lt_trans hi (Nat.lt_add_of_pos_right (by decide)))).trans (hpref i hi)
    have hcp := commit_after_copy hstF c.hdm0 rfl hnsz_ge3 hcap_ok hfc.1.1 hfc.2.1 hfc.2.2.1
      hfc.2.2.2 (hacL.symm ▸ harK) (hmvL.symm ▸ hflK) hguK hgu23 hhold'
      ((hhold hL.arena_len.toNat (Nat.lt_add_of_pos_right (by decide))).trans h0s)
      ((hhold (hL.arena_len.toNat + 1) (Nat.add_lt_add_left (by decide) _)).trans h1s)
      ((hhold (hL.arena_len.toNat + 2) (Nat.add_lt_add_left (by decide) _)).trans h2s) hlits
    have hcr_lt31 : hL.arena_len.toNat < 2 ^ 31 :=
      Nat.lt_of_le_of_lt hstF.bounds.arena_len_le
        (Nat.lt_trans hstF.bounds.arena_cap_lt (by decide))
    have hsz_lt31 : nsz.toNat < 2 ^ 31 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt hfc.1.1 (hfc.1.2.symm ▸ c.hb0.max_vars_lt)) (by decide)
    have hcr_lt_ar : hL.arena_len.toNat < arK.length :=
      harK.symm ▸ Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
          (Nat.le_add_right _ _)) hcap0
    exact cr_ps_loop_wp c hhidx_lt hcap0 hnsz_ge3 hsz_lt31 hcr_lt31 harK hcr_lt_ar har0_eq rfl
      (fun j hj => hlits j hj ▸ hfc.2.1 j hj) hcp.2 hcp.1 hmK hJs

private theorem cr_large_wp {hL : FullHdr} {vsL : ArrVals} {mF : Mem 64}
    {nsz hidx : BitVec 32} {tmpF : List (BitVec 32)} {Js : Cont [i32]}
    (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hnsz_ge3 : 3 ≤ nsz.toNat) (hfc : FltClauseOk F_cur h0 nsz tmpF)
    (hstF : CommitStateOk F0 F_cur h0 vs0 hL (vsL.set .tmp_lits tmpF))
    (hmF : CommitMem hp hL (vsL.set .tmp_lits tmpF) R mF)
    (hJs : ∀ kB hS vsS mS, CommitStateOk F0 F_cur h0 vs0 hS vsS →
      CommitMem hp hS vsS R mS → Js (kB, ()) mS) :
    wp Γ Q X (eLarge hp h0.scratch_buf h0.tmp_lits h0.cur_vars hidx nsz Js) mF := by
  let vsF := vsL.set .tmp_lits tmpF
  have hacL : hL.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hstF.frame.hdr.cfg
  have harL_len : vsL.arena.length = h0.arena_cap.toNat := hacL ▸ hstF.arr_lens .arena (by decide)
  refine commit_call_alloc c.hAlloc hstF hmF
    (fun _ => cr_jnz_eq_vi
      (fun _ => cr_st_hdr_cm (by decide) (FullHdr.slice_oom hL)
        (FullHdr.set_oom_toBytes hL 1#64) rfl hmF fun mO hmO =>
        head_wp_ret rfl (c.hRet 2#64 (hL.set_oom 1#64) vsF mO (commit_after_oom hstF)
          (Or.inr (Or.inl rfl)) (fun h => by cases h) hmO))
      (fun hne => absurd rfl hne))
    (fun mA hcap_ok hmA => ?_)
  have hal_ne : hL.arena_len ≠ 0xFFFFFFFF#64 := fun heq => by
    have hlt := Nat.lt_of_le_of_lt hstF.bounds.arena_len_le
      (Nat.lt_trans hstF.bounds.arena_cap_lt (by decide : 2 * dimacsBound < 0xFFFFFFFF))
    rw [heq] at hlt; exact absurd hlt (by decide)
  let a := hL.arena_len.toNat
  let hA := hL.set_arena_len (hL.arena_len + 3#64 + nsz.setWidth 64)
  let arA := ((vsF.arena.set a (arenaHdrWord 0#32 false)).set (a + 1) 2#32).set (a + 2) nsz
  have hcap0 : a + 3 + nsz.toNat ≤ h0.arena_cap.toNat := hacL ▸ hcap_ok
  have harA_len : arA.length = h0.arena_cap.toNat :=
    List.length_set.trans (List.length_set.trans (List.length_set.trans harL_len))
  have ha_lt_ar : a < arA.length :=
    harA_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (by decide : 0 < 3)) (Nat.le_add_right _ _)) hcap0
  have ha1_lt : a + 1 < h0.arena_cap.toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (by decide : 1 < 3) a) (Nat.le_add_right _ _)) hcap0
  have ha2_lt : a + 2 < h0.arena_cap.toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (by decide : 2 < 3) a) (Nat.le_add_right _ _)) hcap0
  refine cr_jnz_eq_vi (fun heq => absurd heq hal_ne) fun _ =>
    cr_ld_hdr_cm (by decide) (FullHdr.slice_arena hA) hmA <|
    cr_or_ar64 ha_lt_ar (cm_focus1_at (vs := vsF.set .arena arA) .arena (by decide) rfl hmA)
      fun mS0 hmS0 => ?_
  let arS0 := arA.set a (arA[a]'ha_lt_ar ||| 0x01000000#32)
  have hmS0' : CommitMem hp hA
      ((((vsF.set .arena arS0).set .flags vsL.flags).set .glue_used vsL.glue_used)) R mS0 := by
    have h1 : CommitMem hp hA (vsF.set .arena arS0) R mS0 :=
      cr_set_same vsF .arena arA arS0 ▸
        cm_unfocus1_at (vs := vsF.set .arena arA) .arena (by decide) arS0 rfl hmS0
    change CommitMem hp hA
      (((vsF.set .arena arS0).set .flags ((vsF.set .arena arS0) .flags)).set .glue_used
        (((vsF.set .arena arS0).set .flags ((vsF.set .arena arS0) .flags)) .glue_used)) R mS0
    rw [cr_set_self, cr_set_self]; exact h1
  have harA0 : arA[a]'ha_lt_ar = arenaHdrWord 0#32 false := by
    dsimp only [arA]
    rw [List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide : 0 < 2))),
        List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_succ_self a)), List.getElem_set_self]
  have h0_slot : arS0[a]? = some (arenaHdrWord 0#32 false ||| 0x01000000#32) := by
    dsimp only [arS0]; rw [List.getElem?_set_self ha_lt_ar, harA0]
  have h1_slot : arS0[a + 1]? = some 2#32 := by
    dsimp only [arS0, arA]
    rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_succ_self a)),
        List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self (a + 1))),
        List.getElem?_set_self (List.length_set.symm ▸ harL_len.symm ▸ ha1_lt)]
  have h2_slot : arS0[a + 2]? = some nsz := by
    dsimp only [arS0, arA]
    rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2))),
        List.getElem?_set_self
          (List.length_set.symm ▸ List.length_set.symm ▸ harL_len.symm ▸ ha2_lt)]
  have hpref : ∀ i < a, arS0[i]? = vsL.arena[i]? := fun i hi => by
    dsimp only [arS0, arA]
    rw [List.getElem?_set_ne (Nat.ne_of_gt hi),
        List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_trans hi (Nat.lt_add_of_pos_right (by decide)))),
        List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt hi)),
        List.getElem?_set_ne (Nat.ne_of_gt hi)]; rfl
  exact cr_cp_loop_wp c hhidx_lt hnsz_ge3 hcap_ok hfc (List.length_set.trans harA_len)
    h0_slot h1_slot h2_slot hpref hstF hmS0' hJs

private theorem cr_occ_diff_join_wp {h1 : FullHdr} {vs1 : ArrVals} {ws2 : List (BitVec 32)}
    {m0 : Mem 64} {l newV oldV : BitVec 32} {kAfter : E64}
    (hl_lt : l.toNat < ws2.length) (hws2_l : ws2.length = 2 * h1.max_vars.toNat)
    (hm0 : CommitMem hp h1 (vs1.set .work_stk2 ws2) R m0)
    (hkAfter : ∀ ws2' m', ws2'.length = 2 * h1.max_vars.toNat →
      CommitMem hp h1 (vs1.set .work_stk2 ws2') R m' → wp Γ Q X kAfter m') :
    wp Γ Q X (eOccDiffJoin h1.work_stk2 l newV oldV kAfter) m0 :=
  cr_join0_1 (fun ws2' m' => ws2'.length = 2 * h1.max_vars.toNat ∧
      CommitMem hp h1 (vs1.set .work_stk2 ws2') R m')
    (fun ws2' m' hJ => hkAfter ws2' m' hJ.1 hJ.2)
    (fun _ hJ => head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun _ =>
      have hmW := cm_focus1_at .work_stk2 (by decide) rfl hm0
      head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      cr_ld_ar32 hl_lt hmW <| head_wp_sub rfl rfl <| head_wp_add rfl rfl <|
      wp_store_array (t := i32) (by decide)
        (show h1.work_stk2 + l.setWidth 64 * 4#64 = h1.work_stk2 + BitVec.ofNat 64 (4 * l.toNat) by
          rw [cr_mul4_eq, cr_zext64]) hl_lt hmW fun m1 hm1 =>
      head_wp_jump rfl rfl (hJ _ m1 ⟨List.length_set.trans hws2_l,
        cr_set_same vs1 .work_stk2 ws2 _ ▸ cm_unfocus1_at .work_stk2 (by decide) _ rfl hm1⟩))
      (fun _ => head_wp_jump rfl rfl (hJ ws2 m0 ⟨hws2_l, hm0⟩)))

private theorem cr_bin_occ_wp {h1 : FullHdr} {vs1 : ArrVals} {m1 : Mem 64}
    {wv_p : BitVec 64} {l0 l1 old0 old1 : BitVec 32} {Js : Cont []}
    (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q)
    (hpwv1 : h1.watch_vec = wv_p) (hmv1 : h1.max_vars = h0.max_vars)
    (hl0_lt : l0.toNat < 2 * h0.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h0.cur_vars.toNat)
    (hwv_l : vs1.watch_vec.length = 4 * h0.max_vars.toNat)
    (hws2_l : vs1.work_stk2.length = 2 * h1.max_vars.toNat) (hm1 : CommitMem hp h1 vs1 R m1)
    (hJs : ∀ ws2' m', ws2'.length = 2 * h1.max_vars.toNat →
      CommitMem hp h1 (vs1.set .work_stk2 ws2') R m' → Js () m') :
    wp Γ Q X (eBinOcc hp wv_p l0 l1 old0 old1 Js) m1 := by
  have hcv0 := c.hb0.cur_vars_le
  have h0wv : 2 * l0.toNat + 1 < vs1.watch_vec.length := hwv_l.symm ▸ cr_2l1_lt hl0_lt hcv0
  have h1wv : 2 * l1.toNat + 1 < vs1.watch_vec.length := hwv_l.symm ▸ cr_2l1_lt hl1_lt hcv0
  have hl0_o : l0.toNat < vs1.work_stk2.length :=
    hws2_l.symm ▸ hmv1.symm ▸ Nat.lt_of_lt_of_le hl0_lt (Nat.mul_le_mul_left 2 hcv0)
  refine cr_ld_hdr_cm (by decide) (FullHdr.slice_ant_sz h1) hm1 <|
    cr_jnz_eq_vi (fun _ => ?_) (fun _ => head_wp_jump rfl rfl
      (hJs vs1.work_stk2 m1 hws2_l (cr_set_self vs1 .work_stk2 ▸ hm1)))
  refine cr_ld_hdr_cm (by decide) (FullHdr.slice_work_stk2 h1) hm1 <|
    cr_ld_wv_sz h0wv (cm_focus1_at .watch_vec (by decide) hpwv1 hm1) <|
    cr_occ_diff_join_wp hl0_o hws2_l (cr_set_self vs1 .work_stk2 ▸ hm1) fun ws2a mA hwa hmA => ?_
  refine cr_join0_1 (fun ws2b mB => ws2b.length = 2 * h1.max_vars.toNat ∧
      CommitMem hp h1 (vs1.set .work_stk2 ws2b) R mB)
    (fun ws2b mB hJb => head_wp_jump rfl rfl (hJs ws2b mB hJb.1 hJb.2))
    (fun _ hJb => head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl (hJb ws2a mA ⟨hwa, hmA⟩)))
  have hl1_o : l1.toNat < ws2a.length :=
    hwa.symm ▸ hmv1.symm ▸ Nat.lt_of_lt_of_le hl1_lt (Nat.mul_le_mul_left 2 hcv0)
  have hmA_wv := cm_focus1_at (vs := vs1.set .work_stk2 ws2a) .watch_vec (by decide) hpwv1 hmA
  exact cr_ld_wv_sz h1wv hmA_wv <|
    cr_occ_diff_join_wp hl1_o hwa hmA fun ws2c mC hwc hmC =>
      head_wp_jump rfl rfl (hJb ws2c mC ⟨hwc, hmC⟩)

private theorem cr_bin_upd_wp {h1 : FullHdr} {vs1' : ArrVals} {m1' : Mem 64}
    {hidx kB l0 l1 : BitVec 32} {Js2 : Cont [i32]}
    (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hst1' : CommitStateOk F0 F_cur h0 vs0 h1 vs1') (hm1' : CommitMem hp h1 vs1' R m1')
    (hJs2 : ∀ k hS vsS mS, CommitStateOk F0 F_cur h0 vs0 hS vsS →
      CommitMem hp hS vsS R mS → Js2 (k, ()) mS) :
    wp Γ Q X (eBinUpd hp h0.scratch_buf hidx kB l0 l1 Js2) m1' := by
  have hscr1 : h1.scratch_buf = h0.scratch_buf :=
    congrArg FullHdrCfg.scratch_buf hst1'.frame.hdr.cfg
  have hlt1 : hidx.toNat < vs1'.scratch_buf.length := hst1'.scr_eq.symm ▸ hhidx_lt
  exact head_wp_lshr_imm (c := 1) rfl (by decide) <| head_wp_lshr_imm (c := 1) rfl (by decide) <|
    cr_ld_ar32 hlt1 (cm_focus1_at .scratch_buf (by decide) hscr1 hm1') <|
    head_wp_zext rfl (by decide) <|
    commit_call_heapUpd c.hUpd hst1' hm1' fun vs2 m2 _ hst2 hm2 =>
    have hlt2 : hidx.toNat < vs2.scratch_buf.length := hst2.scr_eq.symm ▸ hhidx_lt
    cr_ld_ar32 hlt2 (cm_focus1_at .scratch_buf (by decide) hscr1 hm2) <|
    head_wp_zext rfl (by decide) <|
    commit_call_heapUpd c.hUpd hst2 hm2 fun vs3 m3 _ hst3 hm3 =>
    head_wp_jump rfl rfl (hJs2 kB h1 vs3 m3 hst3 hm3)

private theorem cr_bin_wp {hL : FullHdr} {vsL : ArrVals} {mF : Mem 64}
    {nsz hidx kB : BitVec 32} {tmpF : List (BitVec 32)} {Js : Cont [i32]}
    (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hnsz2 : nsz.toNat = 2) (hfc : FltClauseOk F_cur h0 nsz tmpF)
    (hstF : CommitStateOk F0 F_cur h0 vs0 hL (vsL.set .tmp_lits tmpF))
    (hmF : CommitMem hp hL (vsL.set .tmp_lits tmpF) R mF)
    (hJs : ∀ k hS vsS mS, CommitStateOk F0 F_cur h0 vs0 hS vsS →
      CommitMem hp hS vsS R mS → Js (k, ()) mS) :
    wp Γ Q X (eBin hp h0.scratch_buf h0.tmp_lits hidx kB Js) mF := by
  have hcfgL : h0.CfgEq hL := hstF.frame.hdr.cfg
  have hmvL : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcfgL
  have h0_lt : 0 < tmpF.length := Nat.lt_of_lt_of_le (by decide) (hnsz2 ▸ hfc.1.1)
  have h1_lt : 1 < tmpF.length := Nat.lt_of_lt_of_le (by decide) (hnsz2 ▸ hfc.1.1)
  have htmp_ptr : hL.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hcfgL
  have hl0_lt : (tmpF[0]'h0_lt).toNat < 2 * h0.cur_vars.toNat := by
    have h := hfc.2.1 0 (hnsz2 ▸ (by decide)); rwa [List.getElem?_eq_getElem h0_lt] at h
  have hl1_lt : (tmpF[1]'h1_lt).toNat < 2 * h0.cur_vars.toNat := by
    have h := hfc.2.1 1 (hnsz2 ▸ (by decide)); rwa [List.getElem?_eq_getElem h1_lt] at h
  have hwvL_l : vsL.watch_vec.length = 4 * h0.max_vars.toNat :=
    hmvL ▸ hstF.arr_lens .watch_vec (by decide)
  have h0wv : 2 * (tmpF[0]'h0_lt).toNat + 1 < vsL.watch_vec.length :=
    hwvL_l.symm ▸ cr_2l1_lt hl0_lt c.hb0.cur_vars_le
  have h1wv : 2 * (tmpF[1]'h1_lt).toNat + 1 < vsL.watch_vec.length :=
    hwvL_l.symm ▸ cr_2l1_lt hl1_lt c.hb0.cur_vars_le
  have hbin_ent := cr_entails_2 hnsz2 h0_lt h1_lt hfc.2.2.2
  have hmF_wv := cm_focus1_at (vs := vsL.set .tmp_lits tmpF) .watch_vec (by decide) rfl hmF
  refine cr_ld_ar_const rfl h0_lt (cm_focus1_at .tmp_lits (by decide) htmp_ptr hmF) <|
    cr_ld_ar_const rfl h1_lt (cm_focus1_at .tmp_lits (by decide) htmp_ptr hmF) <|
    cr_ld_hdr_cm (by decide) (FullHdr.slice_watch_vec hL) hmF <|
    cr_ld_wv_sz h0wv hmF_wv <| cr_ld_wv_sz h1wv hmF_wv <|
    commit_call_addBin c.hBin hstF hmF hbin_ent fun br h1 vs1 m1 hst1 huns1 hm1 =>
    cr_jnz_eq_vi (fun h20 => head_wp_ret rfl
      (c.hRet 20#64 h1 vs1 m1 hst1 (Or.inr (Or.inr rfl)) (fun _ => huns1 h20) hm1)) fun _ =>
    cr_jnz_eq_vi (fun _ => head_wp_ret rfl
      (c.hRet 2#64 h1 vs1 m1 hst1 (Or.inr (Or.inl rfl)) (fun h => by cases h) hm1)) fun _ => ?_
  have hmv1 : h1.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hst1.frame.hdr.cfg
  have hpwv1 : h1.watch_vec = hL.watch_vec :=
    (congrArg FullHdrCfg.watch_vec hst1.frame.hdr.cfg).trans
      (congrArg FullHdrCfg.watch_vec hcfgL).symm
  exact cr_join0_1
    (fun ws2' m' => ws2'.length = 2 * h1.max_vars.toNat ∧
      CommitMem hp h1 (vs1.set .work_stk2 ws2') R m')
    (fun ws2' m' hJ => cr_bin_upd_wp c hhidx_lt (commit_after_ws2 hst1 hJ.1) hJ.2 hJs)
    (fun _ hJo => cr_bin_occ_wp c hpwv1 hmv1 hl0_lt hl1_lt
      (hmv1 ▸ hst1.arr_lens .watch_vec (by decide)) (hst1.arr_lens .work_stk2 (by decide)) hm1
      fun ws2' m' hwl hm' => hJo ws2' m' ⟨hwl, hm'⟩)

private theorem cr_unit_wp {hL : FullHdr} {vsL : ArrVals} {mF : Mem 64}
    {nsz kB : BitVec 32} {tmpF : List (BitVec 32)} {Js1 : Cont [i32]}
    (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q)
    (hnsz1 : nsz.toNat = 1) (hfc : FltClauseOk F_cur h0 nsz tmpF)
    (hstF : CommitStateOk F0 F_cur h0 vs0 hL (vsL.set .tmp_lits tmpF))
    (hmF : CommitMem hp hL (vsL.set .tmp_lits tmpF) R mF)
    (hJs1 : ∀ k hS vsS mS, CommitStateOk F0 F_cur h0 vs0 hS vsS →
      CommitMem hp hS vsS R mS → Js1 (k, ()) mS) :
    wp Γ Q X (eUnit hp h0.tmp_lits kB Js1) mF := by
  have h0_lt : 0 < tmpF.length := Nat.lt_of_lt_of_le (by decide) (hnsz1 ▸ hfc.1.1)
  have htmp_ptr : hL.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hstF.frame.hdr.cfg
  have hl0_lt : (tmpF[0]'h0_lt).toNat < 2 * hL.cur_vars.toNat := by
    have h := hfc.2.1 0 (hnsz1 ▸ (by decide))
    rw [List.getElem?_eq_getElem h0_lt, Option.getD_some] at h
    rw [hstF.frame.hdr.cur_vars]; exact h
  have hl0_ent := cr_entails_1 hnsz1 h0_lt hfc.2.2.2
  exact cr_ld_ar_const rfl h0_lt (cm_focus1_at .tmp_lits (by decide) htmp_ptr hmF) <|
    commit_call_assignUnit c.hUnit hstF hmF hl0_lt hl0_ent fun _ h1 vs1 m1 hst1 huns1 hm1 =>
    head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJs1 kB h1 vs1 m1 hst1 hm1))
      (fun hf => head_wp_ret rfl
        (c.hRet 20#64 h1 vs1 m1 hst1 (Or.inr (Or.inr rfl)) (fun _ => huns1 hf) hm1))

private theorem cr_post_flt_wp {p0 : BitVec 64} {hidx szv nsz kB : BitVec 32} {sat : Bool}
    {hL : FullHdr} {vsL : ArrVals} {tmpF : List (BitVec 32)} {mF : Mem 64} {J_lp : Cont [i64]}
    {sz : Nat} (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hsl : ResSliceOk F_cur h0 vs0 r_end p0 szv sz)
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL) (htmpF_len : tmpF.length = h0.max_vars.toNat)
    (hsatF : sat = false →
      nsz.toNat = (commitFltLits vs0 vsL p0.toNat sz).length ∧
      (∀ j < nsz.toNat, (tmpF[j]?.getD 0#32).toNat =
        (commitFltLits vs0 vsL p0.toNat sz)[j]?.getD 0) ∧
      (∀ l ∈ commitOrigLits vs0 p0.toNat sz, vsL.values[l]?.getD 0#8 ≠ 1#8))
    (hmF : CommitMem hp hL (vsL.set .tmp_lits tmpF) R mF)
    (hLoop : ∀ p' h' vs' m', r_end.toNat - p'.toNat < r_end.toNat - p0.toNat →
      CommitOuterInv F0 F_cur hp r_end h0 vs0 R p' h' vs' m' → J_lp (p', ()) m') :
    wp Γ Q X (ePostFlt hp h0.scratch_buf h0.tmp_lits h0.cur_vars (p0 + 1#64) hidx szv J_lp
      sat nsz kB) mF := by
  have hmvL : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hst.frame.hdr.cfg
  have hstF := commit_after_tmp hst (hmvL.symm ▸ htmpF_len)
  have hnx := hsl.2.2
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hLoop (p0 + 1#64 + szv.setWidth 64) hL
      (vsL.set .tmp_lits tmpF) mF hnx.2.1 ⟨hnx.1, hnx.2.2, hstF, hmF⟩))
    fun hsat_f => ?_
  have hs := hsatF hsat_f
  have hf := commit_flt_facts hst hst.frame.hdr.cur_vars c.hb0.cur_vars_le htmpF_len hsl.1.2.2
    hsl.2.1.1 hsl.2.1.2.1 hsl.2.1.2.2 hs.1 hs.2.1 hs.2.2
  have hfc : FltClauseOk F_cur h0 nsz tmpF :=
    ⟨⟨hf.2.1, htmpF_len⟩, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩
  refine cr_jnz_eq_vi (fun h0v => ?_) fun hne0 => ?_
  · have hent0 : (cnfOfClauses F_cur).EntailsClause (cnfClause []) := by
      have h := hf.2.2.2.2; rw [show nsz.toNat = 0 by rw [h0v]; rfl] at h; exact h
    have he := commit_after_empty hstF hent0
    exact cr_st_hdr_cm (by decide) (FullHdr.slice_inconsistent hL)
      (FullHdr.set_inconsistent_toBytes hL 1#64) rfl hmF fun m1 hm1 =>
      head_wp_ret rfl (c.hRet 20#64 (hL.set_inconsistent 1#64) (vsL.set .tmp_lits tmpF) m1
        he.1 (Or.inr (Or.inr rfl)) (fun _ => he.2) hm1)
  · refine cr_join_i32_hv (fun hS vsS mS => CommitStateOk F0 F_cur h0 vs0 hS vsS ∧
        CommitMem hp hS vsS R mS)
      (fun _ hS vsS mS hJ => head_wp_jump rfl rfl
        (hLoop (p0 + 1#64 + szv.setWidth 64) hS vsS mS hnx.2.1 ⟨hnx.1, hnx.2.2, hJ.1, hJ.2⟩))
      fun _ hJs1 => cr_jnz_eq_vi
        (fun h1v => cr_unit_wp c (by rw [h1v]; rfl) hfc hstF hmF
          fun k hS vsS mS hstS hmS => hJs1 k hS vsS mS ⟨hstS, hmS⟩)
        fun hne1 => cr_join_i32_hv (fun hS vsS mS => CommitStateOk F0 F_cur h0 vs0 hS vsS ∧
            CommitMem hp hS vsS R mS)
          (fun k hS vsS mS hJ => head_wp_jump rfl rfl (hJs1 k hS vsS mS hJ))
          fun _ hJs2 => cr_jnz_eq_vi
            (fun h2v => cr_bin_wp c hhidx_lt (by rw [h2v]; rfl) hfc hstF hmF
              fun k hS vsS mS hstS hmS => hJs2 k hS vsS mS ⟨hstS, hmS⟩)
            fun hne2 => cr_large_wp c hhidx_lt (cr_ge3_of_ne012 hne0 hne1 hne2) hfc hstF hmF
              fun k hS vsS mS hstS hmS => hJs2 k hS vsS mS ⟨hstS, hmS⟩

private theorem cr_flt_loop_wp {p0 : BitVec 64} {hidx szv : BitVec 32} {sz : Nat}
    {hL : FullHdr} {vsL : ArrVals} {mL : Mem 64} {J_lp : Cont [i64]}
    (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q)
    (hhidx_lt : hidx.toNat < vs0.scratch_buf.length)
    (hsl : ResSliceOk F_cur h0 vs0 r_end p0 szv sz)
    (hst : CommitStateOk F0 F_cur h0 vs0 hL vsL) (hmL : CommitMem hp hL vsL R mL)
    (hLoop : ∀ p' h' vs' m', r_end.toNat - p'.toNat < r_end.toNat - p0.toNat →
      CommitOuterInv F0 F_cur hp r_end h0 vs0 R p' h' vs' m' → J_lp (p', ()) m') :
    wp Γ Q X (eFltLoop hp h0.scratch_buf h0.tmp_lits h0.values h0.cur_vars (p0 + 1#64) hidx szv
      J_lp) mL := by
  have hcfgL : h0.CfgEq hL := hst.frame.hdr.cfg
  have hmvL : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcfgL
  have htmpL_len : vsL.tmp_lits.length = h0.max_vars.toNat :=
    hmvL ▸ hst.arr_lens .tmp_lits (by decide)
  have hvaL_len : vsL.values.length = 2 * h0.max_vars.toNat :=
    hmvL ▸ hst.arr_lens .values (by decide)
  have hsc64 : h0.scratch_cap.toNat < 2 ^ 64 := Nat.lt_trans c.hsc0 (by decide)
  have hsz_le := hsl.1.1; have hsz_eq := hsl.1.2.1; have hsz_cv := hsl.1.2.2
  have hp1_n : (p0 + 1#64).toNat = p0.toNat + 1 :=
    cr_add1_64_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_add_right _ _)) hsz_le)
  refine Exists.elim (cm_carve_flt hcfgL hst.scr_eq hmL) fun R_flt hfltC => ?_
  refine wp_loop_break_group
    (fun xs mF => ∃ tmpF, CommitFltPost h0 vs0 vsL p0.toNat sz R_flt xs.fst xs.snd.fst tmpF mF)
    (fun n xs mK => ∃ tmpK, sz - xs.snd.fst.toNat = n ∧
      CommitFltInv h0 vs0 vsL p0.toNat sz R_flt xs.fst xs.snd.fst tmpK mK)
    (fun _ xs mF hx => Exists.elim hx fun tmpF hPost =>
      cr_post_flt_wp c hhidx_lt hsl hst hPost.1 hPost.2.1 (hfltC.2 tmpF mF hPost.2.2) hLoop)
    (fun _ _ _ xs mK hB hFL hx => Exists.elim hx fun tmpK hX => ?_)
    (fun _ _ _ hFL => head_wp_jump rfl rfl (hFL (sz - (0#32).toNat) (0#32, 0#32, ()) mL
      ⟨vsL.tmp_lits, rfl, Nat.zero_le _, htmpL_len, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _),
       (fun _ hl => by cases hl), hfltC.1⟩))
  let nsz := xs.fst; let k := xs.snd.fst; have hI := hX.2
  have htmpK := hI.2.1; have hnszL := hI.2.2.1; have hfltE := hI.2.2.2.1
  have hnsat := hI.2.2.2.2.1; have hmK := hI.2.2.2.2.2
  refine cr_jnz_ult (fun hk_raw => ?_) (fun hge =>
    have hk_eq : k.toNat = sz := Nat.le_antisymm hI.1 (hsz_eq ▸ hge)
    head_wp_jump rfl rfl (hB (false, nsz, k, ()) mK
      ⟨tmpK, htmpK, fun _ => ⟨hk_eq ▸ hnszL, hk_eq ▸ hfltE, hk_eq ▸ hnsat⟩, hmK⟩))
  have hk_lt : k.toNat < sz := hsz_eq ▸ hk_raw
  have hpk_scr : p0.toNat + 1 + k.toNat < vs0.scratch_buf.length :=
    c.hscr0.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hsz_le)
      c.hre0
  have hpk_64 : (p0 + 1#64).toNat + k.toNat < 2 ^ 64 :=
    hp1_n.symm ▸ Nat.lt_trans (c.hscr0 ▸ hpk_scr) hsc64
  have hlk_lt : (vs0.scratch_buf[p0.toNat + 1 + k.toNat]'hpk_scr).toNat <
      2 * h0.cur_vars.toNat := by
    have h1 := hsl.2.1.1 k.toNat hk_lt
    rwa [List.getElem?_eq_getElem hpk_scr, Option.getD_some] at h1
  have hlk_va : (vs0.scratch_buf[p0.toNat + 1 + k.toNat]'hpk_scr).toNat < vsL.values.length :=
    hvaL_len.symm ▸ Nat.lt_of_lt_of_le hlk_lt (Nat.mul_le_mul_left 2 c.hb0.cur_vars_le)
  have hk1_n : (k + 1#32).toNat = k.toNat + 1 := cr_add1_32_le hk_lt (hsz_eq ▸ szv.isLt)
  have hnsz_le_k : nsz.toNat ≤ k.toNat :=
    hnszL ▸ Nat.le_trans List.filter_sublist.length_le
      (by simp only [commitOrigLits, List.length_map, List.length_range]; exact Nat.le_refl _)
  have hnsz_lt_tmp : nsz.toNat < tmpK.length :=
    htmpK.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hnsz_le_k hk_lt)
      (Nat.le_trans hsz_cv c.hb0.cur_vars_le)
  have hnsz1_n : (nsz + 1#32).toNat = nsz.toNat + 1 :=
    cr_add1_32_le (Nat.lt_of_le_of_lt hnsz_le_k hk_lt) (hsz_eq ▸ szv.isLt)
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    cr_ld_ar64 (hp1_n ▸ cr_add_zext hpk_64) hpk_scr hmK <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| wp_load_array (t := i8) (by decide)
      (congrArg (h0.values + ·) <| BitVec.eq_of_toNat_eq <| by
        dsimp only [Arg.val]; rw [cr_zext64, show i8.bytes = 1 from rfl, Nat.one_mul,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))])
      hlk_va (sep_rot3 hmK) <|
    head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_sgt rfl rfl <| head_wp_jnz rfl
      (fun _ => head_wp_jump rfl rfl (hB (true, nsz, k, ()) mK
        ⟨tmpK, htmpK, fun h => Bool.noConfusion h, hmK⟩)) fun hf_sgt => ?_
  have hlv_ne1 : vsL.values[(vs0.scratch_buf[p0.toNat + 1 + k.toNat]'hpk_scr).toNat]'hlk_va ≠ 1#8 :=
    fun h1 => by rw [h1] at hf_sgt; exact absurd hf_sgt (by decide)
  let lk := vs0.scratch_buf[p0.toNat + 1 + k.toNat]'hpk_scr
  let lv := vsL.values[lk.toNat]'hlk_va
  have hnsat1 : ∀ l ∈ commitOrigLits vs0 p0.toNat (k + 1#32).toNat,
      vsL.values[l]?.getD 0#8 ≠ 1#8 := fun l hl => by
    rw [hk1_n, commitOrigLits_succ hpk_scr, List.mem_append] at hl
    exact hl.elim (hnsat l) fun h2 => by
      rw [List.mem_singleton.mp h2, List.getElem?_eq_getElem hlk_va, Option.getD_some]
      exact hlv_ne1
  have hdom : lv = 0#8 ∨ lv = 1#8 ∨ lv = 0xFF#8 := by
    have hd := hst.witness.vals_domain lk.toNat (hst.frame.hdr.cur_vars.symm ▸ hlk_lt)
    rwa [List.getElem?_eq_getElem hlk_va, Option.getD_some] at hd
  refine wp_join_group
    (fun xs m' => ∃ tmp', CommitFltInv h0 vs0 vsL p0.toNat sz R_flt xs.fst (k + 1#32) tmp' m')
    (fun _ xs m' hx => Exists.elim hx fun tmp' hJ => head_wp_add rfl rfl <| head_wp_jump rfl rfl
      (hFL (sz - (k + 1#32).toNat) (xs.fst, k + 1#32, ()) m'
        (hX.1 ▸ hk1_n.symm ▸ cr_sub_succ_lt hk_lt) ⟨tmp', rfl, hJ⟩))
    fun _ hJF => head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
      head_wp_sext rfl (by decide) <| head_wp_cmp_eq rfl rfl <|
      head_wp_jnz rfl (fun ht => ?_) (fun hf => ?_)
  · have ht' : (lv.signExtend 32 == (BitVec.setWidth 8 0#32).signExtend 32) = true := ht
    have hlv0 : lv = 0#8 := hdom.elim id fun h =>
      h.elim (fun h1 => absurd (h1 ▸ ht') (by decide)) (fun hf => absurd (hf ▸ ht') (by decide))
    have hflt_s : commitFltLits vs0 vsL p0.toNat (k + 1#32).toNat =
        commitFltLits vs0 vsL p0.toNat k.toNat ++ [lk.toNat] :=
      hk1_n.symm ▸ commitFltLits_succ_eq0 hpk_scr
        (by rw [List.getElem?_eq_getElem hlk_va, Option.getD_some]; exact hlv0)
    refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      wp_store_array (t := i32) (by decide)
        (show h0.tmp_lits + nsz.setWidth 64 * 4#64 =
          h0.tmp_lits + BitVec.ofNat 64 (4 * nsz.toNat) by rw [cr_mul4_eq, cr_zext64])
        hnsz_lt_tmp (sep_rot2 hmK) fun mK1 hmK1 =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJF (nsz + 1#32, ()) mK1
        ⟨tmpK.set nsz.toNat lk, hk1_n.symm ▸ Nat.succ_le_of_lt hk_lt, List.length_set.trans htmpK,
         by rw [hnsz1_n, hflt_s, List.length_append, List.length_singleton, hnszL],
         fun j hj => hflt_s.symm ▸ cr_flt_set_getElem hnszL hnsz_lt_tmp hfltE (hnsz1_n ▸ hj),
         hnsat1, sep_rot2 hmK1⟩)
  · have hf' : (lv.signExtend 32 == (BitVec.setWidth 8 0#32).signExtend 32) = false := hf
    have hlv_ne0 : lv ≠ 0#8 := fun h0 => by rw [h0] at hf'; exact absurd hf' (by decide)
    have hflt_s : commitFltLits vs0 vsL p0.toNat (k + 1#32).toNat =
        commitFltLits vs0 vsL p0.toNat k.toNat :=
      hk1_n.symm ▸ commitFltLits_succ_ne0 hpk_scr
        (by rw [List.getElem?_eq_getElem hlk_va, Option.getD_some]; exact hlv_ne0)
    exact head_wp_jump rfl rfl (hJF (nsz, ()) mK ⟨tmpK, hk1_n.symm ▸ Nat.succ_le_of_lt hk_lt,
      htmpK, hflt_s.symm ▸ hnszL, hflt_s.symm ▸ hfltE, hnsat1, hmK⟩)

private theorem cr_outer_wp {r_off : BitVec 64} {m : Mem 64}
    (c : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q) (hle0 : r_off.toNat ≤ r_end.toNat)
    (hbuf0 : ResBufOk F_cur h0.cur_vars.toNat vs0.scratch_buf r_end.toNat r_off.toNat)
    (hst0 : CommitStateOk F0 F_cur h0 vs0 h0 vs0) (hm0 : CommitMem hp h0 vs0 R m) :
    wp Γ Q X (eOuter hp r_off r_end) m := by
  have hsc64 : h0.scratch_cap.toNat < 2 ^ 64 := Nat.lt_trans c.hsc0 (by decide)
  refine cr_ld_hdr_cm (by decide) (FullHdr.slice_scratch_buf h0) hm0 <|
    cr_ld_hdr_cm (by decide) (FullHdr.slice_tmp_lits h0) hm0 <|
    cr_ld_hdr_cm (by decide) (FullHdr.slice_values h0) hm0 <|
    cr_ld_hdr_cm (by decide) (FullHdr.slice_cur_vars h0) hm0 <|
    wp_join_group (fun xs m' => m' = m ∧ xs.fst.toNat = bveHeapIdx h0)
      (fun _ xs _ hx => hx.1 ▸ ?_)
      (fun _ hJ => cr_ld_hdr_cm (by decide) (FullHdr.slice_scratch_cap h0) hm0 <|
        head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
          (fun ht => head_wp_jump rfl rfl (hJ (4133#32, ()) m ⟨rfl, by
            have hge : 16384 ≤ h0.scratch_cap.toNat := of_decide_eq_true ht
            unfold bveHeapIdx; rw [ite_eq_left hge]; rfl⟩))
          (fun hf => head_wp_jump rfl rfl (hJ (1059#32, ()) m ⟨rfl, by
            have hlt : h0.scratch_cap.toNat < 16384 := Nat.lt_of_not_le (of_decide_eq_false hf)
            unfold bveHeapIdx; rw [ite_eq_right (Nat.not_le.mpr hlt)]; rfl⟩)))
  let hidx := xs.fst
  have hhidx_lt : hidx.toNat < vs0.scratch_buf.length :=
    c.hscr0.symm ▸ hx.2.symm ▸ commit_bveHeapIdx_lt c.hsc_min
  refine wp_loop_group (fun n xs m' => ∃ hL vsL, r_end.toNat - xs.fst.toNat = n ∧
      CommitOuterInv F0 F_cur hp r_end h0 vs0 R xs.fst hL vsL m')
    (fun _ _ xp mL hLoop hx => Exists.elim hx fun hL hx => Exists.elim hx fun vsL hX => ?_)
    (fun _ hLoop => head_wp_jump rfl rfl (hLoop (r_end.toNat - r_off.toNat) (r_off, ()) m
      ⟨h0, vs0, rfl, hle0, hbuf0, hst0, hm0⟩))
  let p := xp.fst; have hI := hX.2; have hst := hI.2.2.1; have hmL := hI.2.2.2
  refine cr_jnz_ult (fun hp_lt => ?_) (fun _ => head_wp_ret rfl
    (c.hRet 1#64 hL vsL mL hst (Or.inl rfl) (fun h => by cases h) hmL))
  have hbuf := hI.2.1
  generalize hp_eq : p.toNat = pn at hbuf
  cases hbuf with
  | nil => exact absurd (hp_eq ▸ hp_lt) (Nat.lt_irrefl _)
  | @cons _ sz hsz_le hsz_get hlits_lt hnd_lits hent_lits hbuf_next =>
    subst hp_eq
    have hp_scr : p.toNat < vsL.scratch_buf.length :=
      hst.scr_eq.symm ▸ c.hscr0.symm ▸ Nat.lt_of_lt_of_le hp_lt c.hre0
    have hscr_ptr : hL.scratch_buf = h0.scratch_buf :=
      congrArg FullHdrCfg.scratch_buf hst.frame.hdr.cfg
    have hsz_eq : (vsL.scratch_buf[p.toNat]'hp_scr).toNat = sz := by
      rw [← Option.getD_some (a := vsL.scratch_buf[p.toNat]'hp_scr) (b := 0#32),
        ← List.getElem?_eq_getElem hp_scr, hst.scr_eq]; exact hsz_get
    have hsz_le_cv : sz ≤ h0.cur_vars.toNat := by
      have h := commit_nodup_len_le hnd_lits fun x hx =>
        Exists.elim (List.mem_map.mp hx) fun k hk =>
          hk.2 ▸ Nat.div_lt_of_lt_mul (hlits_lt k (List.mem_range.mp hk.1))
      rwa [List.length_map, List.length_range] at h
    have hp1_n : (p + 1#64).toNat = p.toNat + 1 := cr_add1_64_lt hp_lt
    have hp_next_n : (p + 1#64 + (vsL.scratch_buf[p.toNat]'hp_scr).setWidth 64).toNat =
        p.toNat + 1 + sz := by
      rw [cr_add_zext (by
        rw [hp1_n, hsz_eq]
        exact Nat.lt_of_le_of_lt (Nat.le_trans hsz_le c.hre0) hsc64), hp1_n, hsz_eq]
    have hp_next_lt : r_end.toNat - (p + 1#64 +
        (vsL.scratch_buf[p.toNat]'hp_scr).setWidth 64).toNat < r_end.toNat - p.toNat := by
      rw [hp_next_n]
      exact Nat.sub_lt_sub_left hp_lt
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))
    exact cr_ld_ar64 rfl hp_scr (cm_focus1_at .scratch_buf (by decide) hscr_ptr hmL) <|
      head_wp_add rfl rfl <|
      cr_flt_loop_wp c hhidx_lt
        ⟨⟨hsz_le, hsz_eq, hsz_le_cv⟩, ⟨hlits_lt, hnd_lits, hent_lits⟩,
         ⟨hp_next_n ▸ hsz_le, hp_next_lt, hp_next_n ▸ hbuf_next⟩⟩ hst hmL
        fun p' h' vs' m' hlt hi' => hLoop (r_end.toNat - p'.toNat) (p', ()) m' (hX.1 ▸ hlt)
          ⟨h', vs', rfl, hi'⟩

end Phases

/-! ## 4. Main WP Soundness Theorem (`kissat_bve_commit_resolvents_wp`) -/

/-- Canonical `Spec.Eliminate` WP soundness proof for `kissat_bve_commit_resolvents`. -/
public theorem kissat_bve_commit_resolvents_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hAlloc : Γ.Has "kissat_allocate_clause" allocClauseSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hUpd : Γ.Has "kissat_elim_heap_update" elimHeapUpdateSpec) :
    ∀ a m Q X, bveCommitResolventsSpec a m Q X →
      Func.wp Γ kissat_bve_commit_resolvents_body a m Q X := by
  rintro ⟨hp, r_off, r_end, ⟨⟩⟩ m Q X ⟨h0, F0, F_cur, vs0, R, hS⟩
  have hA := hS.2.2.2; have hB := hA.2.2.2; have hC := hB.2.2.2; have hD := hC.2.2.2
  have hst0 : CommitStateOk F0 F_cur h0 vs0 h0 vs0 :=
    ⟨⟨⟨BveCommitFrame.refl hB.1, hS.1⟩, ⟨hA.1, hA.2.1⟩⟩, ⟨⟨hA.2.2.1, fun _ h => h⟩, ⟨rfl, rfl⟩⟩⟩
  have hc : CommitCtx Γ F0 F_cur hp r_end h0 vs0 R Q :=
    ⟨⟨hUnit, hBin, hAlloc⟩, ⟨hPush, hMark, hUpd⟩,
     ⟨hS.1, hS.2.1, hS.2.2.1, hB.2.1, hC.1, hA.1 .scratch_buf (by decide)⟩,
     fun r h' vs' m' hst hr huns hm =>
       hD.2 r h' vs' m' hst.frame hst.bounds hst.arr_lens hst.witness hst.nodup hst.scr_eq
         hst.refs_mono hr huns hst.gu23 hm⟩
  exact cr_outer_wp hc hB.2.2.1 hC.2.2.1 hst0 hD.1

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate