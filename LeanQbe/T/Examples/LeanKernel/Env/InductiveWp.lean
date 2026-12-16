/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
public import LeanQbe.T.Examples.LeanKernel.Core.Cert
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
public import LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
public import LeanQbe.T.Examples.LeanKernel.Env.Inductive
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
public import LeanQbe.T.Examples.LeanKernel.Spec.Inductive
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Expanded FrameCalc WP Proofs for `Env/Inductive` — Part 1 (`Env/InductiveWp.lean`)

Architecture-isolated (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0`
`sorry`) Part 1 FrameCalc WP verification suite for `20` closed-module `Env/Inductive.lean` base
and state helpers + Core-compatible `lk_env_erase_core_wp` (assembled into the `199`-function
closed `ModuleOk` certificate & combined with the `7` high-level validators in `InductiveWp2.lean`):
- `lk_ind_objvec_destroy`, `lk_ind_objvec_push_owned`, `lk_ind_objvec_push_borrowed`,
  `lk_ind_vec_to_list`,
- All `7` ASCII name/string builders (`lk_ind_mk_nested_name`, `lk_ind_mk_ind_fresh_name`,
  `lk_ind_mk_nested_fresh_name`, `lk_ind_mk_u_name`, `lk_ind_mk_t_name`,
  `lk_ind_mk_motive_name`, `lk_ind_mk_ih_str`),
- `lk_ind_get_app_args`, `lk_ind_mk_app_n`, `lk_ind_mk_app_borrowed`,
- `ind_name_in_vec`, `lk_ind_is_ind_occ`, `lk_ind_get_rec_levels`, `lk_ind_get_rec_lparams`,
  `lk_ind_collect_cs_minors`, `lk_ind_all_names_list`,
- `lk_env_erase_core_wp` (Core `lkNameEqSpec`-compatible erasure proof for `lkIndWpCertMod`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.InductiveWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Env.Decl LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.Inductive LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open scoped LeanQbe.T.FC

-- Architecture & Accel isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.InductiveWp leaked forbidden imports: {bad.toList}"

/-! ## 1. Spatial Layouts, Array & Arithmetic Lemmas, & `SpecMono` Helpers -/

public section

/-- Contiguous array of 64-bit words starting at `base`. -/
@[expose] def lkU64Array (base : BitVec 64) : List (BitVec 64) → Mem 64 → Prop
  | [] => emp
  | x :: xs => cell64 base x ⋆ lkU64Array (base + 8#64) xs

/-- Pure model of one `64`-byte `LkIndRecInfo` struct. -/
structure LkIndRecInfoVal where
  mC      : BitVec 64
  mMajor  : BitVec 64
  idxData : BitVec 64
  idxSz   : BitVec 64
  idxCap  : BitVec 64
  minData : BitVec 64
  minSz   : BitVec 64
  minCap  : BitVec 64
  deriving DecidableEq, Repr

/-- Exact `64`-byte spatial layout of `LkIndRecInfo`. -/
@[expose] def LkIndRecInfoVal.atPtr (p : BitVec 64) (r : LkIndRecInfoVal) : Mem 64 → Prop :=
  cell64 p r.mC ⋆ cell64 (p + 8#64) r.mMajor ⋆
  lkIndObjVecMem (p + 16#64) r.idxData r.idxSz r.idxCap ⋆
  lkIndObjVecMem (p + 40#64) r.minData r.minSz r.minCap

/-- Contiguous array of `LkIndRecInfo` structs (stride `64` B). -/
@[expose] def lkIndRecInfoArray (base : BitVec 64) : List LkIndRecInfoVal → Mem 64 → Prop
  | [] => emp
  | r :: rs => r.atPtr base ⋆ lkIndRecInfoArray (base + 64#64) rs

/-- Pure reversal of sub-slice `[lo, hi)` of `xs` mirroring `lk_ind_get_app_args`. -/
@[expose] def lkSwapRange (xs : List (BitVec 64)) (lo hi : Nat) : List (BitVec 64) :=
  if h : lo + 1 < hi then
    let hi' := hi - 1
    let a := xs.getD lo 0#64
    let b := xs.getD hi' 0#64
    lkSwapRange ((xs.set lo b).set hi' a) (lo + 1) hi'
  else xs
termination_by hi - lo

/-- Read-only spine view of an `App`-nested `Expr` ending in non-`App` head `hd`. -/
@[expose] def lkAppSpineMemAt (m : Mem 64) : List (BitVec 64) → BitVec 64 → BitVec 64 → Prop
  | [], hd, cur =>
    ∃ (tag : BitVec 32), tag ≠ 5#32 ∧ lkObjTagSpec (cur, ()) m (fun (t, ()) m' =>
      t = tag ∧ m' = m) (fun _ _ _ _ => False) ∧ cur = hd
  | a :: rest, hd, cur =>
    isTaggedScalar cur = false ∧
    ∃ (hdr : LeanObjHdr) (fn : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 5#8 ∧
      (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ cell64 (cur + 8#64) fn ⋆
       cell64 (cur + 16#64) a ⋆ R) m ∧
      lkAppSpineMemAt m rest hd fn

theorem bv64_add_off0_w (p : BitVec 64) :
    p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
  change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]

theorem bv64_add_off1_w (p : BitVec 64) :
    p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl

theorem bv64_add_off2_w (p : BitVec 64) :
    p + 8#64 + ((2 : BitVec 32).setWidth 64 <<< 3) = p + 24#64 := by
  rw [BitVec.add_assoc]; rfl

theorem bv64_mul8_ofNat (i : BitVec 64) (hi : i.toNat * 8 < 2 ^ 64) :
    i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi]

theorem bv64_mul64_ofNat (i : BitVec 64) (hi : i.toNat * 64 < 2 ^ 64) :
    i * 64#64 = BitVec.ofNat 64 (i.toNat * 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (64#64 : BitVec 64).toNat = 64 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi]

theorem lkU64Array_append (base : BitVec 64) (xs ys : List (BitVec 64)) :
    lkU64Array base (xs ++ ys) =
      (lkU64Array base xs ⋆ lkU64Array (base + BitVec.ofNat 64 (xs.length * 8)) ys) := by
  induction xs generalizing base with
  | nil => simp [lkU64Array, emp_sep]
  | cons x xs' ih =>
    simp only [List.cons_append, lkU64Array, List.length_cons]
    rw [ih (base + 8#64), BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add, show 8 + xs'.length * 8 = (xs'.length + 1) * 8 by omega]
    ac_rfl

theorem lkU64Array_split (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat)
    (hi : i < xs.length) :
    lkU64Array base xs =
      (cell64 (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆
       lkU64Array base (xs.take i) ⋆
       lkU64Array (base + BitVec.ofNat 64 ((i + 1) * 8)) (xs.drop (i + 1))) := by
  have heq : xs = xs.take i ++ ((xs[i]'hi) :: xs.drop (i + 1)) := by
    have h1 := (List.take_append_drop i xs).symm
    rw [List.drop_eq_getElem_cons hi] at h1; exact h1
  conv => lhs; rw [heq]
  rw [lkU64Array_append, List.length_take_of_le (by omega)]
  simp only [lkU64Array]
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_add, show i * 8 + 8 = (i + 1) * 8 by omega]
  ac_rfl

theorem lkU64Array_set (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat)
    (hi : i < xs.length) (v : BitVec 64) :
    lkU64Array base (xs.set i v) =
      (cell64 (base + BitVec.ofNat 64 (i * 8)) v ⋆
       lkU64Array base (xs.take i) ⋆
       lkU64Array (base + BitVec.ofNat 64 ((i + 1) * 8)) (xs.drop (i + 1))) := by
  have hlen : (xs.set i v).length = xs.length := List.length_set
  rw [lkU64Array_split base (xs.set i v) i (by omega), List.getElem_set_self]
  have ht : (xs.set i v).take i = xs.take i := by
    apply List.ext_getElem (by simp); intro j hj1 _
    simp only [List.getElem_take, List.getElem_set_ne (by simp at hj1; omega : i ≠ j)]
  have hd : (xs.set i v).drop (i + 1) = xs.drop (i + 1) := by
    apply List.ext_getElem (by simp); intro j _ _
    simp only [List.getElem_drop, List.getElem_set_ne (by omega : i ≠ i + 1 + j)]
  rw [ht, hd]

theorem lkU64Array_to_region (base : BitVec 64) (xs : List (BitVec 64))
    (hfit : xs.length * 8 ≤ 2 ^ 64) {m : Mem 64} (h : lkU64Array base xs m) :
    region base (xs.length * 8) m := by
  induction xs generalizing base m with
  | nil => simpa [lkU64Array, region_zero] using h
  | cons x xs' ih =>
    simp only [lkU64Array, List.length_cons] at h hfit ⊢
    rw [region_split_at' (a := 8) (by omega) hfit,
      show (xs'.length + 1) * 8 - 8 = xs'.length * 8 by omega]
    exact sep_mono2 (fun _ hx => cell64_to_region hx)
      (fun _ hxs => ih (base + 8#64) (by omega) hxs) m h

theorem lkIndRecInfoArray_append (base : BitVec 64) (xs ys : List LkIndRecInfoVal) :
    lkIndRecInfoArray base (xs ++ ys) =
      (lkIndRecInfoArray base xs ⋆
       lkIndRecInfoArray (base + BitVec.ofNat 64 (xs.length * 64)) ys) := by
  induction xs generalizing base with
  | nil => simp [lkIndRecInfoArray, emp_sep]
  | cons x xs' ih =>
    simp only [List.cons_append, lkIndRecInfoArray, List.length_cons]
    rw [ih (base + 64#64), BitVec.add_assoc, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
      ← BitVec.ofNat_add, show 64 + xs'.length * 64 = (xs'.length + 1) * 64 by omega]
    ac_rfl

theorem lkIndRecInfoArray_split (base : BitVec 64) (xs : List LkIndRecInfoVal) (i : Nat)
    (hi : i < xs.length) :
    lkIndRecInfoArray base xs =
      ((xs[i]'hi).atPtr (base + BitVec.ofNat 64 (i * 64)) ⋆
       lkIndRecInfoArray base (xs.take i) ⋆
       lkIndRecInfoArray (base + BitVec.ofNat 64 ((i + 1) * 64)) (xs.drop (i + 1))) := by
  have heq : xs = xs.take i ++ ((xs[i]'hi) :: xs.drop (i + 1)) := by
    have h1 := (List.take_append_drop i xs).symm
    rw [List.drop_eq_getElem_cons hi] at h1; exact h1
  conv => lhs; rw [heq]
  rw [lkIndRecInfoArray_append, List.length_take_of_le (by omega)]
  simp only [lkIndRecInfoArray]
  rw [BitVec.add_assoc, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
    ← BitVec.ofNat_add, show i * 64 + 64 = (i + 1) * 64 by omega]
  ac_rfl

theorem lkObjTagSpec_mono : SpecMono lkObjTagSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkObjTagSpec] at h ⊢
  by_cases hs : isTaggedScalar o = true
  · rw [ite_eq_left hs] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hs] at h ⊢; rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, himp _ _ hq⟩

theorem lkCtorGetSpec_mono : SpecMono lkCtorGetSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ himp => ⟨v, R, hm, himp _ _ hq⟩

theorem lkIsScalarSpec_mono : SpecMono lkIsScalarSpec :=
  fun _ _ _ _ _ _ h himp => himp _ _ h

theorem lkNameEqSpec_mono : SpecMono lkNameEqSpec :=
  fun _ _ _ _ _ _ ⟨NatAt, na, nb, hc, hd, ha, hb, hq⟩ himp =>
    ⟨NatAt, na, nb, hc, hd, ha, hb, himp _ _ hq⟩

theorem lkListLenSpec_mono : SpecMono lkListLenSpec :=
  fun _ _ _ _ _ _ ⟨α, Elem, xs, hf, hm, hq⟩ himp => ⟨α, Elem, xs, hf, hm, himp _ _ hq⟩

theorem lkListConsSpec_mono' : SpecMono lkListConsSpec := by
  rintro ⟨rt, hd, tl, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, rm, R, hm, hOom, hOk⟩ himp
  refine ⟨regs, live, rm, R, hm, fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hOom m1 ho hm1)
    fun _ _ h2 => lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ _ h3 => himp _ _ h3,
    fun p m' hp => himp _ _ (hOk p m' hp)⟩

theorem lkExprMkAppSpec_mono' : SpecMono lkExprMkAppSpec := by
  rintro ⟨rt, fn, arg, ⟨⟩⟩ m Q1 Q2 _ _ ⟨fh, ah, fd, ad, regs, live, rm, R, h1, h2, hm, hOom, hOk⟩
    himp
  refine ⟨fh, ah, fd, ad, regs, live, rm, R, h1, h2, hm, fun m1 ho hm1 =>
    lkDecCoreSpec_mono _ _ _ _ _ _ (hOom m1 ho hm1) fun _ _ h2' =>
      lkDecCoreSpec_mono _ _ _ _ _ _ h2' fun _ _ h3 => himp _ _ h3,
    fun p m' hp => himp _ _ (hOk p m' hp)⟩

theorem c0MheapMallocSpec_mono : SpecMono c0MheapMallocSpec := by
  rintro ⟨mh, sz, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hm, hk⟩ himp
  exact ⟨regs, live, R, hm, fun p m' hbr => himp _ _ (hk p m' hbr)⟩

theorem c0MheapFreeSpec_mono : SpecMono c0MheapFreeSpec := by
  rintro ⟨mh, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hbr⟩ himp
  refine ⟨regs, live, R, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => himp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hp] at hbr ⊢
    rcases hbr with ⟨cap, hl, hm, hk⟩
    exact ⟨cap, hl, hm, fun regs' m' hg hm' => himp _ _ (hk regs' m' hg hm')⟩

theorem c0MheapReallocSpec_mono : SpecMono c0MheapReallocSpec := by
  rintro ⟨mh, p, nsz, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [c0MheapReallocSpec] at h ⊢
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h ⊢; exact c0MheapMallocSpec_mono _ _ _ _ _ _ h himp
  · rw [ite_eq_right hp] at h ⊢
    rcases h with ⟨regs, live, R, oc, bs, hl, hbl, hm, hbr⟩
    refine ⟨regs, live, R, oc, bs, hl, hbl, hm, ?_⟩
    by_cases hz : nsz = 0#64
    · rw [ite_eq_left hz] at hbr ⊢; exact fun r' m' hg hm' => himp _ _ (hbr r' m' hg hm')
    · rw [ite_eq_right hz] at hbr ⊢; exact fun p' m' hres => himp _ _ (hbr p' m' hres)

theorem sep_extract_eq {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B) m) :
    ∃ mB : Mem 64, B mB ∧ (A ⋆ Eq mB) m := by
  have h1 : ((fun m' => ∃ mB, B mB ∧ Eq mB m') ⋆ A) m :=
    sep_mono (fun m' hb => ⟨m', hb, rfl⟩) (by fperm h)
  obtain ⟨mB, h2⟩ := sep_ex_l.mp h1
  obtain ⟨hb, h3⟩ := sep_pure_l.mp h2
  exact ⟨mB, hb, by fperm h3⟩

end

private theorem region_split_byte_w {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hpos : 1 ≤ n) (hfit : n ≤ 2 ^ 64) (hm : (region p n ⋆ F) m) :
    ∃ old : BitVec 8, (cell (t := i8) p old ⋆ region (p + 1#64) (n - 1) ⋆ F) m := by
  rw [region_split_at' (a := 1) hpos hfit] at hm
  obtain ⟨old, h1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx)
    (by fperm hm : (region p 1 ⋆ (region (p + 1#64) (n - 1) ⋆ F)) m))
  exact ⟨old, by fperm h1⟩

private theorem lkObjTagSpec_same {o : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkObjTagSpec (o, ()) m Q X) :
    ∃ t : BitVec 32, lkObjTagSpec (o, ()) m (fun (t', ()) m' => t' = t ∧ m' = m) X ∧
      Q (t, ()) m := by
  dsimp only [lkObjTagSpec] at h ⊢
  by_cases hs : isTaggedScalar o = true
  · rw [ite_eq_left hs] at h
    exact ⟨(lkUnbox o).setWidth 32, by rw [ite_eq_left hs]; exact ⟨rfl, rfl⟩, h⟩
  · rw [ite_eq_right hs] at h
    rcases h with ⟨hdr, R, hm, hq⟩
    exact ⟨hdr.tag.setWidth 32, by rw [ite_eq_right hs]; exact ⟨hdr, R, hm, ⟨rfl, rfl⟩⟩, hq⟩

/-! ## 2. Base & State Helper WP Proofs (`20` Closed-Module `Env/Inductive` Functions) -/

public section

/-- CPS chain of `lk_dec(rt, x)` over `xs`, preserving a frame invariant `Keep` across calls. -/
@[expose] def lkIndDecListKeep (rt : BitVec 64) (Keep : Mem 64 → Prop) :
    List (BitVec 64) → Mem 64 → (Mem 64 → Prop) → Prop
  | [], m, Q => Keep m ∧ Q m
  | x :: rest, m, Q =>
    Keep m ∧
    lkCps lkDecCoreSpec (rt, x, ()) (fun _ m1 => lkIndDecListKeep rt Keep rest m1 Q) m

@[expose] def lkIndObjVecDestroySpec : Spec [i64, i64] [] :=
  fun (rt, v, ()) m Q _ =>
    if v = 0#64 then Q () m
    else
      ∃ (data sz cap : BitVec 64),
        if data = 0#64 then
          ∃ R : Mem 64 → Prop,
            (lkIndObjVecMem v 0#64 sz cap ⋆ R) m ∧
            ∀ m1, (lkIndObjVecMem v 0#64 0#64 0#64 ⋆ R) m1 → Q () m1
        else
          ∃ (xs : List (BitVec 64)) (allocCap : Nat),
            xs.length = sz.toNat ∧ sz.toNat * 8 ≤ allocCap ∧ allocCap ≤ 2 ^ 64 ∧
            lkIndDecListKeep rt
              (fun m' => ∃ Rk, (lkIndObjVecMem v data sz cap ⋆ lkU64Array data xs ⋆
                region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8) ⋆ Rk) m')
              xs m fun m1 =>
                ∃ (regs : List RegionEntry) (live : AllocMap) (R1 : Mem 64 → Prop),
                  live data = some allocCap ∧
                  (MultiHeapInv rt regs live ⋆ lkIndObjVecMem v data sz cap ⋆
                   lkU64Array data xs ⋆
                   region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8) ⋆
                   R1) m1 ∧
                  ∀ regs' m2, SameRegionsGeom regs regs' →
                    (MultiHeapInv rt regs' (live.erase data) ⋆
                     lkIndObjVecMem v 0#64 0#64 0#64 ⋆ R1) m2 → Q () m2

@[expose] def lkIndObjVecPushOwnedSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, v, o, ()) m Q _ =>
    ∃ (data sz cap : BitVec 64) (R : Mem 64 → Prop),
      (lkIndObjVecMem v data sz cap ⋆ R) m ∧
      if sz = cap then
        let ncap := if cap = 0#64 then 8#64 else cap <<< (1 : BitVec 64)
        if ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true then
          lkCps lkDecCoreSpec (rt, o, ()) (fun _ m1 => Q (0#32, ()) m1) m
        else
          let afterAlloc : Post [i64] := fun (raw, ()) m1 =>
            if raw = 0#64 then
              lkCps lkDecCoreSpec (rt, o, ()) (fun _ m2 => Q (0#32, ()) m2) m1
            else
              ∃ (old : BitVec 64) (R1 : Mem 64 → Prop),
                (lkIndObjVecMem v data sz cap ⋆ cell64 (raw + sz * 8#64) old ⋆ R1) m1 ∧
                ∀ m2, (lkIndObjVecMem v raw (sz + 1#64) ncap ⋆
                  cell64 (raw + sz * 8#64) o ⋆ R1) m2 → Q (1#32, ()) m2
          if data = 0#64 then
            lkCps c0MheapMallocSpec (rt, ncap <<< (3 : BitVec 64), ()) afterAlloc m
          else
            lkCps c0MheapReallocSpec (rt, data, ncap <<< (3 : BitVec 64), ()) afterAlloc m
      else
        ∃ (old : BitVec 64) (R1 : Mem 64 → Prop),
          (lkIndObjVecMem v data sz cap ⋆ cell64 (data + sz * 8#64) old ⋆ R1) m ∧
          ∀ m1, (lkIndObjVecMem v data (sz + 1#64) cap ⋆
            cell64 (data + sz * 8#64) o ⋆ R1) m1 → Q (1#32, ()) m1

@[expose] def lkIndObjVecPushBorrowedSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, v, o, ()) m Q _ =>
    lkCps lkIncSpec (o, ()) (fun () => lkCps lkIndObjVecPushOwnedSpec (rt, v, o, ()) Q) m

/-- Reverse-order CPS cons chain matching `lk_ind_vec_to_list`. -/
@[expose] def lkIndVecToListChain (rt : BitVec 64) (Keep : Mem 64 → Prop) :
    List (BitVec 64) → BitVec 64 → Mem 64 → Post [i64] → Prop
  | [], acc, m, Q => Q (acc, ()) m
  | x :: rest, acc, m, Q =>
    Keep m ∧
    lkCps lkIncSpec (x, ()) (fun () =>
      lkCps lkListConsSpec (rt, x, acc, ()) (fun (node, ()) m1 =>
        if node = 0#64 then Q (0#64, ()) m1
        else lkIndVecToListChain rt Keep rest node m1 Q)) m

@[expose] def lkIndVecToListSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, items, len, ()) m Q _ =>
    ∃ (xs : List (BitVec 64)),
      xs.length = len.toNat ∧ len.toNat * 8 < 2 ^ 64 ∧
      lkIndVecToListChain rt (fun m' => ∃ R, (lkU64Array items xs ⋆ R) m') xs.reverse 1#64 m Q

/-- Uniform exact spec for constant ASCII `Name` builders (`lk_ind_mk_*_name`). -/
@[expose] def lkIndMkAsciiNameSpec (bs : List UInt8) : Spec [i64] [i64] :=
  fun (rt, ()) m Q _ =>
    let sz := BitVec.ofNat 64 (bs.length + 1)
    let ulen := BitVec.ofNat 64 bs.length
    let total := 32 + (bs.length + 1)
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs total →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 → Q (0#64, ()) m1) ∧
      (∀ s m1,
        (∃ (regs1 : List RegionEntry) (cap1 : Nat),
          SameRegionsGeom regs regs1 ∧ s ≠ 0#64 ∧ s.toNat % 16 = 0 ∧
          isTaggedScalar s = false ∧ total ≤ cap1 ∧ cap1 = allocCap total ∧ live s = none ∧
          (MultiHeapInv rt regs1 (live.insert s cap1) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
           cell64 (s + 8#64) sz ⋆ cell64 (s + 16#64) sz ⋆ cell64 (s + 24#64) ulen ⋆
           bytes (s + 32#64) (bs ++ [0]) ⋆
           region (s + BitVec.ofNat 64 total) (cap1 - total) ⋆ R) m1) →
        lkCps lkNameMkStrSpec (rt, 1#64, s, ()) Q m1)

/-- Exact spec for `lk_ind_mk_ih_str` (`"_ih"`). -/
@[expose] def lkIndMkAsciiStrSpec (bs : List UInt8) : Spec [i64] [i64] :=
  fun (rt, ()) m Q _ =>
    let sz := BitVec.ofNat 64 (bs.length + 1)
    let ulen := BitVec.ofNat 64 bs.length
    let total := 32 + (bs.length + 1)
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs total →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 → Q (0#64, ()) m1) ∧
      (∀ s m1,
        (∃ (regs1 : List RegionEntry) (cap1 : Nat),
          SameRegionsGeom regs regs1 ∧ s ≠ 0#64 ∧ s.toNat % 16 = 0 ∧
          isTaggedScalar s = false ∧ total ≤ cap1 ∧ cap1 = allocCap total ∧ live s = none ∧
          (MultiHeapInv rt regs1 (live.insert s cap1) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
           cell64 (s + 8#64) sz ⋆ cell64 (s + 16#64) sz ⋆ cell64 (s + 24#64) ulen ⋆
           bytes (s + 32#64) (bs ++ [0]) ⋆
           region (s + BitVec.ofNat 64 total) (cap1 - total) ⋆ R) m1) →
        Q (s, ()) m1)

@[expose] def lkNestedBytes : List UInt8 := [0x5F, 0x6E, 0x65, 0x73, 0x74, 0x65, 0x64]
@[expose] def lkIndFreshBytes : List UInt8 :=
  [0x5F, 0x69, 0x6E, 0x64, 0x5F, 0x66, 0x72, 0x65, 0x73, 0x68]
@[expose] def lkNestedFreshBytes : List UInt8 :=
  [0x5F, 0x6E, 0x65, 0x73, 0x74, 0x65, 0x64, 0x5F, 0x66, 0x72, 0x65, 0x73, 0x68]
@[expose] def lkUBytes : List UInt8 := [0x75]
@[expose] def lkTBytes : List UInt8 := [0x74]
@[expose] def lkMotiveBytes : List UInt8 := [0x6D, 0x6F, 0x74, 0x69, 0x76, 0x65]
@[expose] def lkIhBytes : List UInt8 := [0x5F, 0x69, 0x68]

/-- CPS push chain over spine arguments for `lk_ind_get_app_args`. -/
@[expose] def lkIndPushSpineChain (rt out : BitVec 64) :
    List (BitVec 64) → BitVec 64 → BitVec 64 → Mem 64 → (Mem 64 → Prop) → (Mem 64 → Prop) → Prop
  | [], hd, cur, m, _, Qok =>
    lkAppSpineMemAt m [] hd cur ∧ Qok m
  | a :: rest, hd, cur, m, Qoom, Qok =>
    lkAppSpineMemAt m (a :: rest) hd cur ∧
    lkCps lkIndObjVecPushBorrowedSpec (rt, out, a, ()) (fun (ok, ()) m1 =>
      if ok = 0#32 then Qoom m1
      else ∃ fn, (∃ hdr R, (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ cell64 (cur + 8#64) fn ⋆ R) m1) ∧
        lkIndPushSpineChain rt out rest hd fn m1 Qoom Qok) m

@[expose] def lkIndGetAppArgsSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, e, out, ()) m Q _ =>
    ∃ (base : BitVec 64) (R0 : Mem 64 → Prop) (revArgs : List (BitVec 64)) (hd : BitVec 64),
      (cell64 (out + 8#64) base ⋆ R0) m ∧
      lkIndPushSpineChain rt out revArgs hd e m
        (fun m1 => Q (0#64, ()) m1)
        (fun m1 =>
          ∃ (data sz cap : BitVec 64) (xs : List (BitVec 64)) (R1 : Mem 64 → Prop),
            xs.length = sz.toNat ∧ base.toNat ≤ sz.toNat ∧ sz.toNat * 8 < 2 ^ 64 ∧
            (lkIndObjVecMem out data sz cap ⋆ lkU64Array data xs ⋆ R1) m1 ∧
            ∀ m2, (lkIndObjVecMem out data sz cap ⋆
              lkU64Array data (lkSwapRange xs base.toNat sz.toNat) ⋆ R1) m2 → Q (hd, ()) m2)

/-- CPS chain of `lk_inc` + `lk_expr_mk_app` matching `lk_ind_mk_app_n`. -/
@[expose] def lkIndMkAppChain (rt : BitVec 64) (Keep : Mem 64 → Prop) :
    List (BitVec 64) → BitVec 64 → Mem 64 → Post [i64] → Prop
  | [], acc, m, Q => Q (acc, ()) m
  | a :: rest, acc, m, Q =>
    Keep m ∧
    lkCps lkIncSpec (a, ()) (fun () =>
      lkCps lkExprMkAppSpec (rt, acc, a, ()) (fun (acc1, ()) m1 =>
        if acc1 = 0#64 then Q (0#64, ()) m1
        else lkIndMkAppChain rt Keep rest acc1 m1 Q)) m

@[expose] def lkIndMkAppNSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, fnOwned, n, args, ()) m Q _ =>
    if fnOwned = 0#64 then Q (0#64, ()) m
    else
      ∃ (xs : List (BitVec 64)),
        xs.length = n.toNat ∧ n.toNat * 8 < 2 ^ 64 ∧
        lkIndMkAppChain rt (fun m' => ∃ R, (lkU64Array args xs ⋆ R) m') xs fnOwned m Q

@[expose] def lkIndMkAppBorrowedSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, fnB, n, args, ()) m Q _ =>
    lkCps lkIncSpec (fnB, ()) (fun () => lkCps lkIndMkAppNSpec (rt, fnB, n, args, ()) Q) m

@[expose] def lkIndNameInVecSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, vec, target, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (data sz cap : BitVec 64)
      (ptrs : List (BitVec 64)) (nms : List LkName) (tgt : LkName) (R : Mem 64 → Prop),
      ptrs.length = sz.toNat ∧ nms.length = sz.toNat ∧ sz.toNat * 8 < 2 ^ 64 ∧
      (lkIndObjVecMem vec data sz cap ⋆ lkU64Array data ptrs ⋆ R) m ∧
      LkNatPairCompat NatAt m ∧ LkNameMemDet NatAt m ∧
      lkNameMemAt NatAt m tgt target ∧
      (∀ i, i < sz.toNat → lkNameMemAt NatAt m (nms.getD i .anonymous) (ptrs.getD i 0#64)) ∧
      Q (if nms.contains tgt then 1#32 else 0#32, ()) m

@[expose] def lkIndIsIndOccSpec : Spec [i64, i64] [i32] :=
  fun (st, e, ()) m Q _ =>
    lkCps lkObjTagSpec (e, ()) (fun (tag, ()) m1 =>
      if tag ≠ 4#32 then Q (0#32, ()) m1
      else
        ∃ (NatAt : BitVec 64 → Nat → Prop) (pool data sz cap nmPtr : BitVec 64)
          (cPtrs nmPtrs : List (BitVec 64)) (nms : List LkName) (nm : LkName)
          (R0 R1 : Mem 64 → Prop),
          cPtrs.length = sz.toNat ∧ nmPtrs.length = sz.toNat ∧ nms.length = sz.toNat ∧
          sz.toNat * 8 < 2 ^ 64 ∧
          (cell64 (e + 8#64) nmPtr ⋆ R0) m1 ∧
          (cell64 (st + 8#64) pool ⋆ lkIndObjVecMem (st + 216#64) data sz cap ⋆
           lkU64Array data cPtrs ⋆ R1) m1 ∧
          LkNatPairCompat NatAt m1 ∧ LkNameMemDet NatAt m1 ∧
          lkNameMemAt NatAt m1 nm nmPtr ∧
          (∀ i, i < sz.toNat →
            ∃ Ri, (cell64 (cPtrs.getD i 0#64 + 8#64) (nmPtrs.getD i 0#64) ⋆ Ri) m1 ∧
              lkNameMemAt NatAt m1 (nms.getD i .anonymous) (nmPtrs.getD i 0#64)) ∧
          Q (if nms.contains nm then 1#32 else 0#32, ()) m1) m

@[expose] def lkIndGetRecLevelsSpec : Spec [i64] [i64] :=
  fun (st, ()) m Q _ =>
    ∃ (rt lvls elim : BitVec 64) (R : Mem 64 → Prop),
      (cell64 st rt ⋆ cell64 (st + 104#64) lvls ⋆ cell64 (st + 128#64) elim ⋆ R) m ∧
      let fallback (m0 : Mem 64) : Prop :=
        lkCps lkIncSpec (lvls, ()) (fun () m1 =>
          (∃ R1, (cell64 (st + 104#64) lvls ⋆ R1) m1) ∧ Q (lvls, ()) m1) m0
      if isTaggedScalar elim = false then
        lkCps lkObjTagSpec (elim, ()) (fun (tag, ()) m1 =>
          if tag = 4#32 then
            lkCps lkIncSpec (elim, ()) (fun () m2 =>
              (∃ R2, (cell64 (st + 104#64) lvls ⋆ R2) m2) ∧
              lkCps lkIncSpec (lvls, ()) (fun () m3 =>
                (∃ R3, (cell64 st rt ⋆ cell64 (st + 104#64) lvls ⋆
                  cell64 (st + 128#64) elim ⋆ R3) m3) ∧
                lkCps lkListConsSpec (rt, elim, lvls, ()) Q m3) m2) m1
          else fallback m1) m
      else fallback m

@[expose] def lkIndGetRecLParamsSpec : Spec [i64] [i64] :=
  fun (st, ()) m Q _ =>
    ∃ (rt lps elim : BitVec 64) (R : Mem 64 → Prop),
      (cell64 st rt ⋆ cell64 (st + 72#64) lps ⋆ cell64 (st + 128#64) elim ⋆ R) m ∧
      let fallback (m0 : Mem 64) : Prop :=
        lkCps lkIncSpec (lps, ()) (fun () m1 =>
          (∃ R1, (cell64 (st + 72#64) lps ⋆ R1) m1) ∧ Q (lps, ()) m1) m0
      if isTaggedScalar elim = false then
        lkCps lkObjTagSpec (elim, ()) (fun (tag, ()) m1 =>
          if tag = 4#32 then
            lkCps lkCtorGetSpec (elim, 0#32, ()) (fun (pid, ()) m2 =>
              lkCps lkIncSpec (pid, ()) (fun () m3 =>
                (∃ R3, (cell64 (st + 72#64) lps ⋆ R3) m3) ∧
                lkCps lkIncSpec (lps, ()) (fun () m4 =>
                  (∃ R4, (cell64 st rt ⋆ cell64 (st + 72#64) lps ⋆ R4) m4) ∧
                  lkCps lkListConsSpec (rt, pid, lps, ()) Q m4) m3) m2) m1
          else fallback m1) m
      else fallback m

/-- CPS chain of `lk_ind_objvec_push_borrowed` over a slice of elements. -/
@[expose] def lkIndPushBorrowedList (rt dst : BitVec 64) (Keep : Mem 64 → Prop) :
    List (BitVec 64) → Mem 64 → Post [i32] → Prop
  | [], m, Q => Keep m ∧ Q (0#32, ()) m
  | x :: rest, m, Q =>
    Keep m ∧
    lkCps lkIndObjVecPushBorrowedSpec (rt, dst, x, ()) (fun (ok, ()) m1 =>
      if ok = 0#32 then Q (1#32, ()) m1
      else lkIndPushBorrowedList rt dst Keep rest m1 Q) m

/-- Nested CPS chain over `rec_infos` matching `lk_ind_collect_cs_minors`. -/
@[expose] def lkIndCollectRecInfos (rt csDst minDst : BitVec 64) (Keep : Mem 64 → Prop) :
    List (BitVec 64 × List (BitVec 64)) → Mem 64 → Post [i32] → Prop
  | [], m, Q => Keep m ∧ Q (0#32, ()) m
  | (mC, ms) :: rest, m, Q =>
    Keep m ∧
    lkCps lkIndObjVecPushBorrowedSpec (rt, csDst, mC, ()) (fun (ok, ()) m1 =>
      if ok = 0#32 then Q (1#32, ()) m1
      else lkIndPushBorrowedList rt minDst Keep ms m1 fun (rc, ()) m2 =>
        if rc ≠ 0#32 then Q (rc, ()) m2
        else lkIndCollectRecInfos rt csDst minDst Keep rest m2 Q) m

@[expose] def lkIndCollectCsMinorsSpec : Spec [i64, i64, i64] [i32] :=
  fun (st, csDst, minDst, ()) m Q _ =>
    ∃ (rt recPtr recLen : BitVec 64) (infos : List LkIndRecInfoVal)
      (minorLists : List (List (BitVec 64))),
      infos.length = recLen.toNat ∧ minorLists.length = recLen.toNat ∧
      recLen.toNat * 64 < 2 ^ 64 ∧
      (∀ i, i < recLen.toNat →
        let info := infos.getD i ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
        (minorLists.getD i []).length = info.minSz.toNat ∧ info.minSz.toNat * 8 < 2 ^ 64) ∧
      lkIndCollectRecInfos rt csDst minDst
        (fun m' => ∃ R, (cell64 st rt ⋆ cell64 (st + 152#64) recPtr ⋆
          cell64 (st + 160#64) recLen ⋆ lkIndRecInfoArray recPtr infos ⋆ R) m' ∧
          ∀ i, i < recLen.toNat →
            let info := infos.getD i ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
            ∃ Ri, (lkU64Array info.minData (minorLists.getD i []) ⋆ Ri) m')
        (infos.zipWith (fun r ms => (r.mC, ms)) minorLists) m Q

/-- Reverse-order CPS cons chain of `lk_indtype_name` matching `lk_ind_all_names_list`. -/
@[expose] def lkIndAllNamesChain (rt : BitVec 64) (Keep : Mem 64 → Prop) :
    List (BitVec 64) → BitVec 64 → Mem 64 → Post [i64] → Prop
  | [], acc, m, Q => Keep m ∧ Q (acc, ()) m
  | it :: rest, acc, m, Q =>
    Keep m ∧
    lkCps (lkFieldGetSpec 0) (it, ()) (fun (nm, ()) =>
      lkCps lkIncSpec (nm, ()) (fun () m1 =>
        Keep m1 ∧
        lkCps lkListConsSpec (rt, nm, acc, ()) (fun (node, ()) m2 =>
          if node = 0#64 then Q (0#64, ()) m2
          else lkIndAllNamesChain rt Keep rest node m2 Q) m1)) m

@[expose] def lkIndAllNamesListSpec : Spec [i64] [i64] :=
  fun (st, ()) m Q _ =>
    ∃ (rt data sz cap : BitVec 64) (its : List (BitVec 64)),
      its.length = sz.toNat ∧ sz.toNat * 8 < 2 ^ 64 ∧
      lkIndAllNamesChain rt
        (fun m' => ∃ R, (cell64 st rt ⋆ lkIndObjVecMem (st + 168#64) data sz cap ⋆
          lkU64Array data its ⋆ R) m')
        its.reverse 1#64 m Q

end

/-! ### Proofs for Section 2 (`20` Closed-Module Base & State Helpers) -/

private theorem lkIndObjVecPushOwnedSpec_mono : SpecMono lkIndObjVecPushOwnedSpec := by
  rintro ⟨rt, v, o, ⟨⟩⟩ m Q1 Q2 _ _ ⟨data, sz, cap, R, hm, hbr⟩ himp
  refine ⟨data, sz, cap, R, hm, ?_⟩
  by_cases hsc : sz = cap
  · rw [ite_eq_left hsc] at hbr ⊢
    dsimp only at hbr ⊢
    let ncap := if cap = 0#64 then 8#64 else cap <<< (1 : BitVec 64)
    by_cases hov : ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true
    · rw [ite_eq_left hov] at hbr ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr fun _ _ hq => himp _ _ hq
    · rw [ite_eq_right hov] at hbr ⊢
      have hPost : ∀ raw m1,
          (if raw = 0#64 then lkCps lkDecCoreSpec (rt, o, ()) (fun _ m2 => Q1 (0#32, ()) m2) m1
           else ∃ old R1, (lkIndObjVecMem v data sz cap ⋆ cell64 (raw + sz * 8#64) old ⋆ R1) m1 ∧
             ∀ m2, (lkIndObjVecMem v raw (sz + 1#64) ncap ⋆ cell64 (raw + sz * 8#64) o ⋆ R1) m2 →
               Q1 (1#32, ()) m2) →
          (if raw = 0#64 then lkCps lkDecCoreSpec (rt, o, ()) (fun _ m2 => Q2 (0#32, ()) m2) m1
           else ∃ old R1, (lkIndObjVecMem v data sz cap ⋆ cell64 (raw + sz * 8#64) old ⋆ R1) m1 ∧
             ∀ m2, (lkIndObjVecMem v raw (sz + 1#64) ncap ⋆ cell64 (raw + sz * 8#64) o ⋆ R1) m2 →
               Q2 (1#32, ()) m2) := by
        intro raw m1 h1; by_cases hr0 : raw = 0#64
        · rw [ite_eq_left hr0] at h1 ⊢
          exact lkCps_mono lkDecCoreSpec_mono h1 fun _ _ hq => himp _ _ hq
        · rw [ite_eq_right hr0] at h1 ⊢
          rcases h1 with ⟨old, R1, hm1, hk1⟩
          exact ⟨old, R1, hm1, fun m2 hm2 => himp _ _ (hk1 m2 hm2)⟩
      by_cases hd0 : data = 0#64
      · rw [ite_eq_left hd0] at hbr ⊢
        exact lkCps_mono c0MheapMallocSpec_mono hbr fun ⟨raw, ⟨⟩⟩ m1 h1 => hPost raw m1 h1
      · rw [ite_eq_right hd0] at hbr ⊢
        exact lkCps_mono c0MheapReallocSpec_mono hbr fun ⟨raw, ⟨⟩⟩ m1 h1 => hPost raw m1 h1
  · rw [ite_eq_right hsc] at hbr ⊢
    rcases hbr with ⟨old, R1, hm1, hk1⟩
    exact ⟨old, R1, hm1, fun m1 hm1' => himp _ _ (hk1 m1 hm1')⟩

private theorem lkIndObjVecPushBorrowedSpec_mono : SpecMono lkIndObjVecPushBorrowedSpec :=
  fun _ _ _ _ _ _ h himp =>
    lkCps_mono lkIncSpec_mono h fun () _ h1 => lkCps_mono lkIndObjVecPushOwnedSpec_mono h1 himp

private theorem lkIndMkAppNSpec_mono : SpecMono lkIndMkAppNSpec := by
  have hCh : ∀ rt K xs acc m (Q1 Q2 : Post [i64]),
      lkIndMkAppChain rt K xs acc m Q1 → (∀ r m', Q1 r m' → Q2 r m') →
      lkIndMkAppChain rt K xs acc m Q2 := by
    intro rt K xs; induction xs with
    | nil => intro acc m Q1 Q2 h himp; exact himp _ _ h
    | cons a rest ih =>
      intro acc m Q1 Q2 ⟨hk, hstep⟩ himp
      refine ⟨hk, lkCps_mono lkIncSpec_mono hstep fun () _ h1 =>
        lkCps_mono lkExprMkAppSpec_mono' h1 ?_⟩
      rintro ⟨acc1, ⟨⟩⟩ m1 h2; dsimp only at h2 ⊢
      by_cases h0 : acc1 = 0#64
      · rw [ite_eq_left h0] at h2 ⊢; exact himp _ _ h2
      · rw [ite_eq_right h0] at h2 ⊢; exact ih acc1 m1 Q1 Q2 h2 himp
  rintro ⟨rt, fn, n, args, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkIndMkAppNSpec] at h ⊢
  by_cases hf : fn = 0#64
  · rw [ite_eq_left hf] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hf] at h ⊢; rcases h with ⟨xs, h1, h2, h3⟩
    exact ⟨xs, h1, h2, hCh _ _ _ _ _ _ _ h3 himp⟩

private theorem bytes_cons_w {p : BitVec 64} {b : BitVec 8} {bs : List UInt8}
    (hfit : 1 + bs.length ≤ 2 ^ 64) :
    (cell (t := i8) p b ⋆ bytes (p + 1#64) bs) = bytes p (b.toNat.toUInt8 :: bs) := by
  have hb1 : cell (t := i8) p b = bytes p [b.toNat.toUInt8] := by
    unfold cell bytes
    have htb : Int.toBytes 1 b.toInt = [b.toNat.toUInt8] := by revert b; decide
    change Eq ((Int.toBytes 1 b.toInt).At _) = _; rw [htb]
  rw [hb1]; unfold bytes
  simpa using (eq_append_At p [b.toNat.toUInt8] bs (by simpa using hfit)).symm

public section

theorem lk_ind_objvec_destroy_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkIndObjVecDestroySpec xs m Q X →
      Func.wp Γ lk_ind_objvec_destroy.body xs m Q X := by
  dsimp [lk_ind_objvec_destroy]; rintro ⟨rt, v, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ind_objvec_destroy_body; dsimp only [lkIndObjVecDestroySpec] at hspec
  by_cases hv0 : v = 0#64
  · rw [ite_eq_left hv0] at hspec; subst hv0; sym => fsteps
  rw [ite_eq_right hv0] at hspec
  rcases hspec with ⟨data, sz, cap, hbr⟩
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_state0 (α := Unit)
      (fun _ m' => ∃ R, (lkIndObjVecMem v data sz cap ⋆ R) m' ∧
        ∀ m2, (lkIndObjVecMem v 0#64 0#64 0#64 ⋆ R) m2 → Q () m2)
      (fun _J _ m' ⟨R, hm', hQ'⟩ => by
        unfold lkIndObjVecMem at hm' hQ'
        sym => fsteps; tactic => rename_i m2 hm2; framecalc using hm2)
      (fun J hJ => ?_)
    by_cases hd0 : data = 0#64
    · subst hd0; rw [ite_eq_left rfl] at hbr; rcases hbr with ⟨R, hm, hQ⟩
      have hJ' : J () m := hJ () m ⟨R, hm, hQ⟩
      unfold lkIndObjVecMem at hm; clear hJ; sym => fsteps
    · rw [ite_eq_right hd0] at hbr
      rcases hbr with ⟨xs, allocCap, hlen, hle, hfit, hChain⟩
      have hK0 : ∃ Rk, (lkIndObjVecMem v data sz cap ⋆ lkU64Array data xs ⋆
          region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8) ⋆ Rk) m := by
        cases xs with | nil => exact hChain.1 | cons _ _ => exact hChain.1
      rcases hK0 with ⟨Rk0, hm0⟩; unfold lkIndObjVecMem at hm0
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun i => (i, ())) (fun i => sz.toNat - i.toNat)
          (fun i => i.toNat ≤ sz.toNat)
          (fun i m1 =>
            lkIndDecListKeep rt
              (fun m' => ∃ Rk, (lkIndObjVecMem v data sz cap ⋆ lkU64Array data xs ⋆
                region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8) ⋆ Rk) m')
              (xs.drop i.toNat) m1 fun m2 =>
                ∃ regs live R1, live data = some allocCap ∧
                  (MultiHeapInv rt regs live ⋆ lkIndObjVecMem v data sz cap ⋆
                   lkU64Array data xs ⋆
                   region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8) ⋆
                   R1) m2 ∧
                  ∀ regs' m3, SameRegionsGeom regs regs' →
                    (MultiHeapInv rt regs' (live.erase data) ⋆
                     lkIndObjVecMem v 0#64 0#64 0#64 ⋆ R1) m3 → Q () m3)
          emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp] using hChain))
          fun _L i m1 hile hInv ih => ?_
        rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
        by_cases hilt : i.toNat < sz.toNat
        · have hult : i.ult sz = true := by simp [BitVec.ult, hilt]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hdrop : xs.drop i.toNat = (xs[i.toNat]'(by omega)) :: xs.drop (i.toNat + 1) :=
            List.drop_eq_getElem_cons (by omega)
          rw [hdrop] at hInv; unfold lkIndDecListKeep at hInv
          rcases hInv with ⟨⟨Rk, hmK⟩, hStep⟩
          have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := bv64_mul8_ofNat i (by omega)
          have hsp := lkU64Array_split data xs i.toNat (by omega)
          have hmEl : (lkIndObjVecMem v data sz cap ⋆
              cell64 (data + i * 8#64) (xs[i.toNat]'(by omega)) ⋆
              (lkU64Array data (xs.take i.toNat) ⋆
               lkU64Array (data + BitVec.ofNat 64 ((i.toNat + 1) * 8)) (xs.drop (i.toNat + 1)) ⋆
               region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8) ⋆ Rk))
              m1 := by
            rw [hm8]; rw [hsp] at hmK; framecalc using hmK
          unfold lkIndObjVecMem at hmEl
          sym => fsteps; ftactic =>
            refine wp_call_m hDec lkDecCoreSpec_mono hStep fun _ m2 hNext => ?_
            have hgo := ih (i + 1#64) m2 (by rw [hi1]; omega) (by rw [hi1]; omega)
              (by rw [sep_emp, hi1]; exact hNext)
            clear ih; sym => fsteps
        · have hult : i.ult sz = false := by simp [BitVec.ult, hilt]
          have hdnil : xs.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
          rw [hdnil] at hInv; unfold lkIndDecListKeep at hInv
          rcases hInv with ⟨_, regs, live, R1, hlive, hm1, hPost⟩
          have hreg1 : (region data (xs.length * 8) ⋆
              (region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8) ⋆
               MultiHeapInv rt regs live ⋆ lkIndObjVecMem v data sz cap ⋆ R1)) m1 :=
            sep_mono (P := lkU64Array data xs)
              (fun _ h => lkU64Array_to_region data xs (by omega) h) (by framecalc using hm1)
          rw [hlen] at hreg1
          have hmerge : (region data (sz.toNat * 8) ⋆
              region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8)) =
              region data allocCap :=
            (region_split_at' (p := data) (a := sz.toNat * 8) (b := allocCap) hle hfit).symm
          have hreg : (MultiHeapInv rt regs live ⋆ region data allocCap ⋆
              (lkIndObjVecMem v data sz cap ⋆ R1)) m1 := by
            have h2 : ((region data (sz.toNat * 8) ⋆
                region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8)) ⋆
                (MultiHeapInv rt regs live ⋆ lkIndObjVecMem v data sz cap ⋆ R1)) m1 := by
              framecalc using hreg1
            rw [hmerge] at h2; framecalc using h2
          unfold lkIndObjVecMem at hm1; clear ih
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
            refine ⟨regs, live, lkIndObjVecMem v data sz cap ⋆ R1, ?_⟩
            rw [ite_eq_right hd0]
            refine ⟨allocCap, hlive, hreg, fun regs' m2 hg hm2 => ?_⟩
            exact hJ () m2 ⟨MultiHeapInv rt regs' (AllocMap.erase live data) ⋆ R1,
              by framecalc using hm2, fun m3 hm3 => hPost regs' m3 hg (by framecalc using hm3)⟩

theorem lk_ind_objvec_push_owned_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) :
    ∀ xs m Q X, lkIndObjVecPushOwnedSpec xs m Q X →
      Func.wp Γ lk_ind_objvec_push_owned.body xs m Q X := by
  dsimp [lk_ind_objvec_push_owned]; rintro ⟨rt, v, o, ⟨⟩⟩ m Q X ⟨data, sz, cap, R, hm, hbr⟩
  unfold Func.wp lk_ind_objvec_push_owned_body
  refine wp_join_state0 (α := Unit)
    (fun _ m' => ∃ (d' c' old : BitVec 64) (R1 : Mem 64 → Prop),
      (lkIndObjVecMem v d' sz c' ⋆ cell64 (d' + sz * 8#64) old ⋆ R1) m' ∧
      ∀ m2, (lkIndObjVecMem v d' (sz + 1#64) c' ⋆ cell64 (d' + sz * 8#64) o ⋆ R1) m2 →
        Q (1#32, ()) m2)
    (fun _J _ m' ⟨d', c', old, R1, hm', hQ'⟩ => by
      unfold lkIndObjVecMem at hm' hQ'
      sym => fsteps; tactic => rename_i m2 hm2; framecalc using hm2)
    (fun J hJ => ?_)
  have hmU := hm; unfold lkIndObjVecMem at hmU
  by_cases hsc : sz = cap
  · rw [ite_eq_left hsc] at hbr; dsimp only at hbr
    sym => fsteps_nogrp; ftactic =>
      let ncap := if cap = 0#64 then 8#64 else cap <<< (1 : BitVec 64)
      refine wp_join_state1 (α := BitVec 64) (t := i64) (fun x => x)
        (fun x m' => x = ncap ∧ m' = m)
        (fun _J1 x m' ⟨hx, hm'⟩ => ?_) (fun J1 hJ1 => ?_)
      · subst hx; subst hm'
        refine wp_join_state0 (α := Unit)
          (fun _ m1 => lkCps lkDecCoreSpec (rt, o, ()) (fun _ m2 => Q (0#32, ()) m2) m1)
          (fun _J2 _ m1 hDecPre => by
            exact wp_call_m hDec lkDecCoreSpec_mono hDecPre fun _ _ hq => by sym => fsteps)
          (fun J2 hJ2 => ?_)
        by_cases hule : ncap.ule cap = true
        · rw [ite_eq_left (Or.inl hule)] at hbr
          sym => fsteps; tactic => exact hJ2 () m' hbr
        · have huleF : ncap.ule cap = false := Bool.eq_false_iff.mpr hule
          by_cases hgt : (0x01000000#64 : BitVec 64).ult ncap = true
          · rw [ite_eq_left (Or.inr hgt)] at hbr
            sym => fsteps; tactic => exact hJ2 () m' hbr
          · have hgtF : (0x01000000#64 : BitVec 64).ult ncap = false := Bool.eq_false_iff.mpr hgt
            have hovF : ¬ (ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true) := by
              rintro (h | h) <;> contradiction
            rw [ite_eq_right hovF] at hbr; clear hJ2
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_state1 (α := BitVec 64) (t := i64) (fun x => x)
                (fun raw m1 =>
                  if raw = 0#64 then
                    lkCps lkDecCoreSpec (rt, o, ()) (fun _ m2 => Q (0#32, ()) m2) m1
                  else
                    ∃ old R1,
                      (lkIndObjVecMem v data sz cap ⋆ cell64 (raw + sz * 8#64) old ⋆ R1) m1 ∧
                      ∀ m2, (lkIndObjVecMem v raw (sz + 1#64) ncap ⋆
                        cell64 (raw + sz * 8#64) o ⋆ R1) m2 → Q (1#32, ()) m2)
                (fun _J3 raw m1 h1 => ?_) (fun J3 hJ3 => ?_)
              · by_cases hr0 : raw = 0#64
                · rw [ite_eq_left hr0] at h1; subst hr0
                  sym => fsteps; ftactic =>
                    exact wp_call_m hDec lkDecCoreSpec_mono h1 fun _ _ hq => by sym => fsteps
                · rw [ite_eq_right hr0] at h1; rcases h1 with ⟨old, R1, hm1, hk1⟩
                  unfold lkIndObjVecMem at hm1
                  sym => fsteps; tactic =>
                    rename_i m2 hm2
                    exact hJ () m2 ⟨raw, ncap, old, R1,
                      by unfold lkIndObjVecMem; framecalc using hm2, hk1⟩
              · by_cases hd0 : data = 0#64
                · rw [ite_eq_left hd0] at hbr; subst hd0
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hMalloc c0MheapMallocSpec_mono hbr ?_
                    rintro ⟨raw, ⟨⟩⟩ m1 h1; dsimp only at h1; exact hJ3 raw m1 h1
                · rw [ite_eq_right hd0] at hbr
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hRealloc c0MheapReallocSpec_mono hbr ?_
                    rintro ⟨raw, ⟨⟩⟩ m1 h1; dsimp only at h1; exact hJ3 raw m1 h1
      · by_cases hc0 : cap = 0#64
        · have hnc : ncap = 8#64 := by simp [ncap, hc0]
          subst hc0; sym => fsteps; tactic => exact ⟨hnc.symm, rfl⟩
        · have hnc : ncap = cap <<< (1 : BitVec 64) := by simp [ncap, hc0]
          sym => fsteps; tactic => exact ⟨hnc.symm, rfl⟩
  · rw [ite_eq_right hsc] at hbr; rcases hbr with ⟨old, R1, hm1, hk1⟩
    have hJ' : J () m := hJ () m ⟨data, cap, old, R1, hm1, hk1⟩
    clear hJ; sym => fsteps

theorem lk_ind_objvec_push_borrowed_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hPush : Γ.Has "lk_ind_objvec_push_owned" lkIndObjVecPushOwnedSpec) :
    ∀ xs m Q X, lkIndObjVecPushBorrowedSpec xs m Q X →
      Func.wp Γ lk_ind_objvec_push_borrowed.body xs m Q X := by
  dsimp [lk_ind_objvec_push_borrowed]; rintro ⟨rt, v, o, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ind_objvec_push_borrowed_body; dsimp only [lkIndObjVecPushBorrowedSpec] at hspec
  refine wp_call_m hInc lkIncSpec_mono hspec fun () _ h1 => ?_
  apply wp_call_of_spec; apply hPush; exact h1

theorem lk_ind_vec_to_list_wp (Γ : Env)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsSpec) :
    ∀ xs m Q X, lkIndVecToListSpec xs m Q X → Func.wp Γ lk_ind_vec_to_list.body xs m Q X := by
  dsimp [lk_ind_vec_to_list]; rintro ⟨rt, items, len, ⟨⟩⟩ m Q X ⟨xs, hlen, hfit, hCh0⟩
  unfold Func.wp lk_ind_vec_to_list_body
  apply wp_call_of_spec; apply hNil; dsimp only [vals, Arg.val, lkListNilSpec]
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun s => (s.1, s.2, ())) (fun s => s.2.toNat)
    (fun s => s.2.toNat ≤ len.toNat)
    (fun s m1 =>
      lkIndVecToListChain rt (fun m' => ∃ R, (lkU64Array items xs ⋆ R) m')
        ((xs.take s.2.toNat).reverse) s.1 m1 Q)
    emp (fun _L hL => hL (1#64, len) m (Nat.le_refl _) (by
      rw [sep_emp, ← hlen, List.take_length]; exact hCh0))
    fun _L ⟨acc, i⟩ m1 hile hInv ih => ?_
  rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
  by_cases hpos : 0 < i.toNat
  · have hgt : (0#64 : BitVec 64).ult i = true := by simp [BitVec.ult, hpos]
    have hiSub : (i - 1#64).toNat = i.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
        show (1#64 : BitVec 64).toNat = 1 from rfl]
    have htk : (xs.take i.toNat).reverse =
        (xs[i.toNat - 1]'(by omega)) :: (xs.take (i.toNat - 1)).reverse := by
      have h1 : i.toNat = (i.toNat - 1) + 1 := by omega
      conv => lhs; rw [h1, List.take_add_one, List.getElem?_eq_getElem (by omega)]
      simp
    rw [htk] at hInv; unfold lkIndVecToListChain at hInv
    rcases hInv with ⟨⟨R, hmK⟩, hStep⟩
    have hm8 : (i - 1#64) * 8#64 = BitVec.ofNat 64 ((i.toNat - 1) * 8) := by
      rw [bv64_mul8_ofNat (i - 1#64) (by rw [hiSub]; omega), hiSub]
    have hsp := lkU64Array_split items xs (i.toNat - 1) (by omega)
    have hmEl : (cell64 (items + (i - 1#64) * 8#64) (xs[i.toNat - 1]'(by omega)) ⋆
        (lkU64Array items (xs.take (i.toNat - 1)) ⋆
         lkU64Array (items + BitVec.ofNat 64 (((i.toNat - 1) + 1) * 8))
           (xs.drop ((i.toNat - 1) + 1)) ⋆ R)) m1 := by
      rw [hm8]; rw [hsp] at hmK; framecalc using hmK
    sym => fsteps; ftactic =>
      refine wp_call_m hInc lkIncSpec_mono hStep fun () _ h1 => ?_
      refine wp_call_m hCons lkListConsSpec_mono' h1 ?_
      rintro ⟨node, ⟨⟩⟩ m2 h2; dsimp only at h2
      by_cases hn0 : node = 0#64
      · rw [ite_eq_left hn0] at h2; subst hn0; clear ih; sym => fsteps
      · rw [ite_eq_right hn0] at h2
        have hgo := ih (node, i - 1#64) m2 (by dsimp only; rw [hiSub]; omega)
          (by rw [hiSub]; omega) (by rw [sep_emp, hiSub]; exact h2)
        clear ih; sym => fsteps
  · have hgt : (0#64 : BitVec 64).ult i = false := by simp [BitVec.ult, hpos]
    have hi0 : i.toNat = 0 := by omega
    rw [hi0, List.take_zero, List.reverse_nil] at hInv
    dsimp only [lkIndVecToListChain] at hInv; clear ih; sym => fsteps

end

private theorem lk_ind_mk_ascii_prep {rt : BitVec 64} {bs : List UInt8}
    (hlen : 0 < bs.length) (hsm : bs.length + 1 ≤ 0x10000000)
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m)
    {Q' : Post [i64]} {X : XPost}
    (hOom : ∀ m1, MultiMayOom regs (32 + (bs.length + 1)) →
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 → Q' (0#64, ()) m1)
    (hOk : ∀ s m1,
      (∃ (regs1 : List RegionEntry) (cap1 : Nat),
        SameRegionsGeom regs regs1 ∧ s ≠ 0#64 ∧ s.toNat % 16 = 0 ∧
        isTaggedScalar s = false ∧ 32 + (bs.length + 1) ≤ cap1 ∧
        cap1 = allocCap (32 + (bs.length + 1)) ∧ live s = none ∧
        (MultiHeapInv rt regs1 (live.insert s cap1) ⋆
         lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
         LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
         cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
         cell64 (s + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
         cell64 (s + 24#64) (BitVec.ofNat 64 bs.length) ⋆
         region (s + 32#64) bs.length ⋆
         cell (t := i8) (s + 32#64 + BitVec.ofNat 64 bs.length) 0#8 ⋆
         region (s + BitVec.ofNat 64 (32 + (bs.length + 1)))
           (cap1 - (32 + (bs.length + 1))) ⋆ R) m1) →
      Q' (s, ()) m1) :
    lkAllocStringSpec
      (rt, BitVec.ofNat 64 (bs.length + 1), BitVec.ofNat 64 (bs.length + 1),
       BitVec.ofNat 64 bs.length, ()) m Q' X := by
  dsimp only [lkAllocStringSpec]
  have hszN : (BitVec.ofNat 64 (bs.length + 1)).toNat = bs.length + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcond : ¬ ((BitVec.ofNat 64 (bs.length + 1)).toNat = 0 ∨
      (BitVec.ofNat 64 (bs.length + 1)).toNat < (BitVec.ofNat 64 (bs.length + 1)).toNat ∨
      0x10000000 < (BitVec.ofNat 64 (bs.length + 1)).toNat) := by rw [hszN]; omega
  rw [ite_eq_right hcond]
  refine ⟨regs, live, rm, R, hm, fun s m1 hres => ?_⟩
  rcases hres with ⟨rfl, ho, hm1⟩ |
      ⟨regs1, cap1, hg, hsNe, hsAl, hsNs, htot, hcapAc, _, _, _, hnone, hm1⟩
  · rw [hszN] at ho; exact hOom m1 ho hm1
  · rw [hszN] at htot hcapAc hm1
    rw [show bs.length + 1 - 1 = bs.length by omega] at hm1
    exact hOk s m1 ⟨regs1, cap1, hg, hsNe, hsAl, hsNs, htot, hcapAc, hnone, hm1⟩

private theorem split_b (p : BitVec 64) (k n : Nat) {F : Mem 64 → Prop} (m : Mem 64)
    (hm : (region (p + BitVec.ofNat 64 k) n ⋆ F) m)
    (hpos : 1 ≤ n) (hfit : n ≤ 2 ^ 64) :
    ∃ b : BitVec 8,
      (cell (t := i8) (p + BitVec.ofNat 64 k) b ⋆
       region (p + BitVec.ofNat 64 (k + 1)) (n - 1) ⋆ F) m := by
  obtain ⟨b, hm1⟩ := region_split_byte_w hpos hfit hm
  have haddr : p + BitVec.ofNat 64 k + 1#64 = p + BitVec.ofNat 64 (k + 1) := by
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  rw [haddr] at hm1; exact ⟨b, hm1⟩

private theorem fold_bytes_rw (p : BitVec 64) (k : Nat) (b : UInt8) (tl : List UInt8)
    (hfit : 1 + tl.length ≤ 2 ^ 64) :
    bytes (p + BitVec.ofNat 64 k) (b :: tl) =
      (cell (t := i8) (p + BitVec.ofNat 64 k) b.toBitVec ⋆
       bytes (p + BitVec.ofNat 64 (k + 1)) tl) := by
  have haddr : p + BitVec.ofNat 64 k + 1#64 = p + BitVec.ofNat 64 (k + 1) := by
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have hb : b.toBitVec.toNat.toUInt8 = b := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp [UInt8.toNat_toBitVec]
  rw [← haddr, bytes_cons_w hfit, hb]

private def bytesAtCells (p : BitVec 64) (k : Nat) : List UInt8 → Mem 64 → Prop
  | [] => emp
  | b :: bs => cell (t := i8) (p + BitVec.ofNat 64 k) b.toBitVec ⋆ bytesAtCells p (k + 1) bs

private theorem bytes_eq_bytesAtCells (p : BitVec 64) :
    ∀ (k : Nat) (bs : List UInt8), bs.length ≤ 2 ^ 64 →
      bytes (p + BitVec.ofNat 64 k) bs = bytesAtCells p k bs
  | _, [], _ => by simp [bytes_nil, bytesAtCells]
  | k, b :: bs, hfit => by
    rw [fold_bytes_rw p k b bs (by simp at hfit; omega),
      bytes_eq_bytesAtCells p (k + 1) bs (by simp at hfit; omega)]
    rfl

private theorem add_ofNat_0 (p : BitVec 64) : p + 0#64 = p := BitVec.add_zero p

public section

theorem lk_ind_mk_u_name_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_string" lkAllocStringSpec)
    (hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec)
    (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec) :
    ∀ xs m Q X, lkIndMkAsciiNameSpec lkUBytes xs m Q X →
      Func.wp Γ lk_ind_mk_u_name.body xs m Q X := by
  dsimp [lk_ind_mk_u_name]; rintro ⟨rt, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hCont⟩
  unfold Func.wp lk_ind_mk_u_name_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine lk_ind_mk_ascii_prep (bs := lkUBytes) (by decide) (by decide) hm
    (fun m1 ho hm1 => by have hq := hOom m1 ho hm1; clear hOom hCont; sym => fsteps)
    fun s m1 h1 => ?_
  rcases h1 with ⟨regs1, cap1, hg, hsNe, hsAl, hsNs, htot, hcapAc, hnone, hm1⟩
  dsimp only [lkUBytes, List.length_cons, List.length_nil] at hm1
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 0 1 m1
    (by rw [add_ofNat_0]; framecalc using hm1) (by decide) (by decide)
  rw [region_zero] at hm1
  sym => fsteps; ftactic =>
    rename_i hm2'
    apply wp_call_of_spec; apply hAnon; dsimp only [vals, Arg.val, lkNameAnonSpec]
    apply wp_call_of_spec; apply hMkStr
    exact hCont s _ ⟨regs1, cap1, hg, hsNe, hsAl, hsNs, htot, hcapAc, hnone, by
      rw [← add_ofNat_0 (s + 32#64), bytes_eq_bytesAtCells (s + 32#64) 0 _ (by decide)]
      dsimp only [lkUBytes, List.cons_append, List.nil_append, bytesAtCells]
      framecalc using hm2'⟩

theorem lk_ind_mk_t_name_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_string" lkAllocStringSpec)
    (hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec)
    (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec) :
    ∀ xs m Q X, lkIndMkAsciiNameSpec lkTBytes xs m Q X →
      Func.wp Γ lk_ind_mk_t_name.body xs m Q X := by
  dsimp [lk_ind_mk_t_name]; rintro ⟨rt, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hCont⟩
  unfold Func.wp lk_ind_mk_t_name_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine lk_ind_mk_ascii_prep (bs := lkTBytes) (by decide) (by decide) hm
    (fun m1 ho hm1 => by have hq := hOom m1 ho hm1; clear hOom hCont; sym => fsteps)
    fun s m1 h1 => ?_
  rcases h1 with ⟨regs1, cap1, hg, hsNe, hsAl, hsNs, htot, hcapAc, hnone, hm1⟩
  dsimp only [lkTBytes, List.length_cons, List.length_nil] at hm1
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 0 1 m1
    (by rw [add_ofNat_0]; framecalc using hm1) (by decide) (by decide)
  rw [region_zero] at hm1
  sym => fsteps; ftactic =>
    rename_i hm2'
    apply wp_call_of_spec; apply hAnon; dsimp only [vals, Arg.val, lkNameAnonSpec]
    apply wp_call_of_spec; apply hMkStr
    exact hCont s _ ⟨regs1, cap1, hg, hsNe, hsAl, hsNs, htot, hcapAc, hnone, by
      rw [← add_ofNat_0 (s + 32#64), bytes_eq_bytesAtCells (s + 32#64) 0 _ (by decide)]
      dsimp only [lkTBytes, List.cons_append, List.nil_append, bytesAtCells]
      framecalc using hm2'⟩

theorem lk_ind_mk_ih_str_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_string" lkAllocStringSpec) :
    ∀ xs m Q X, lkIndMkAsciiStrSpec lkIhBytes xs m Q X →
      Func.wp Γ lk_ind_mk_ih_str.body xs m Q X := by
  dsimp [lk_ind_mk_ih_str]; rintro ⟨rt, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hCont⟩
  unfold Func.wp lk_ind_mk_ih_str_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine lk_ind_mk_ascii_prep (bs := lkIhBytes) (by decide) (by decide) hm
    (fun m1 ho hm1 => by have hq := hOom m1 ho hm1; clear hOom hCont; sym => fsteps)
    fun s m1 h1 => ?_
  rcases h1 with ⟨regs1, cap1, hg, hsNe, hsAl, hsNs, htot, hcapAc, hnone, hm1⟩
  dsimp only [lkIhBytes, List.length_cons, List.length_nil] at hm1
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 0 3 m1
    (by rw [add_ofNat_0]; framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 1 2 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 2 1 m1 (by framecalc using hm1) (by decide) (by decide)
  rw [region_zero] at hm1
  sym => fsteps; tactic =>
    rename_i hm2'
    exact hCont s _ ⟨regs1, cap1, hg, hsNe, hsAl, hsNs, htot, hcapAc, hnone, by
      rw [← add_ofNat_0 (s + 32#64), bytes_eq_bytesAtCells (s + 32#64) 0 _ (by decide)]
      dsimp only [lkIhBytes, List.cons_append, List.nil_append, bytesAtCells]
      framecalc using hm2'⟩

theorem lk_ind_mk_motive_name_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_string" lkAllocStringSpec)
    (hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec)
    (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec) :
    ∀ xs m Q X, lkIndMkAsciiNameSpec lkMotiveBytes xs m Q X →
      Func.wp Γ lk_ind_mk_motive_name.body xs m Q X := by
  dsimp [lk_ind_mk_motive_name]; rintro ⟨rt, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hCont⟩
  unfold Func.wp lk_ind_mk_motive_name_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine lk_ind_mk_ascii_prep (bs := lkMotiveBytes) (by decide) (by decide) hm
    (fun m1 ho hm1 => by have hq := hOom m1 ho hm1; clear hOom hCont; sym => fsteps)
    fun s m1 h1 => ?_
  rcases h1 with ⟨regs1, cap1, hg, hsNe, hsAl, hsNs, htot, hcapAc, hnone, hm1⟩
  dsimp only [lkMotiveBytes, List.length_cons, List.length_nil] at hm1
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 0 6 m1
    (by rw [add_ofNat_0]; framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 1 5 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 2 4 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 3 3 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 4 2 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 5 1 m1 (by framecalc using hm1) (by decide) (by decide)
  rw [region_zero] at hm1
  sym => fsteps; ftactic =>
    rename_i hm2'
    apply wp_call_of_spec; apply hAnon; dsimp only [vals, Arg.val, lkNameAnonSpec]
    apply wp_call_of_spec; apply hMkStr
    exact hCont s _ ⟨regs1, cap1, hg, hsNe, hsAl, hsNs, htot, hcapAc, hnone, by
      rw [← add_ofNat_0 (s + 32#64), bytes_eq_bytesAtCells (s + 32#64) 0 _ (by decide)]
      dsimp only [lkMotiveBytes, List.cons_append, List.nil_append, bytesAtCells]
      framecalc using hm2'⟩

theorem lk_ind_mk_nested_name_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_string" lkAllocStringSpec)
    (hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec)
    (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec) :
    ∀ xs m Q X, lkIndMkAsciiNameSpec lkNestedBytes xs m Q X →
      Func.wp Γ lk_ind_mk_nested_name.body xs m Q X := by
  dsimp [lk_ind_mk_nested_name]; rintro ⟨rt, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hCont⟩
  unfold Func.wp lk_ind_mk_nested_name_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine lk_ind_mk_ascii_prep (bs := lkNestedBytes) (by decide) (by decide) hm
    (fun m1 ho hm1 => by have hq := hOom m1 ho hm1; clear hOom hCont; sym => fsteps)
    fun s m1 h1 => ?_
  rcases h1 with ⟨regs1, cap1, hg, hsNe, hsAl, hsNs, htot, hcapAc, hnone, hm1⟩
  dsimp only [lkNestedBytes, List.length_cons, List.length_nil] at hm1
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 0 7 m1
    (by rw [add_ofNat_0]; framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 1 6 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 2 5 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 3 4 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 4 3 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 5 2 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 6 1 m1 (by framecalc using hm1) (by decide) (by decide)
  rw [region_zero] at hm1
  sym => fsteps; ftactic =>
    rename_i hm2'
    apply wp_call_of_spec; apply hAnon; dsimp only [vals, Arg.val, lkNameAnonSpec]
    apply wp_call_of_spec; apply hMkStr
    exact hCont s _ ⟨regs1, cap1, hg, hsNe, hsAl, hsNs, htot, hcapAc, hnone, by
      rw [← add_ofNat_0 (s + 32#64), bytes_eq_bytesAtCells (s + 32#64) 0 _ (by decide)]
      dsimp only [lkNestedBytes, List.cons_append, List.nil_append, bytesAtCells]
      framecalc using hm2'⟩

theorem lk_ind_mk_ind_fresh_name_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_string" lkAllocStringSpec)
    (hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec)
    (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec) :
    ∀ xs m Q X, lkIndMkAsciiNameSpec lkIndFreshBytes xs m Q X →
      Func.wp Γ lk_ind_mk_ind_fresh_name.body xs m Q X := by
  dsimp [lk_ind_mk_ind_fresh_name]; rintro ⟨rt, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hCont⟩
  unfold Func.wp lk_ind_mk_ind_fresh_name_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine lk_ind_mk_ascii_prep (bs := lkIndFreshBytes) (by decide) (by decide) hm
    (fun m1 ho hm1 => by have hq := hOom m1 ho hm1; clear hOom hCont; sym => fsteps)
    fun s m1 h1 => ?_
  rcases h1 with ⟨regs1, cap1, hg, hsNe, hsAl, hsNs, htot, hcapAc, hnone, hm1⟩
  dsimp only [lkIndFreshBytes, List.length_cons, List.length_nil] at hm1
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 0 10 m1
    (by rw [add_ofNat_0]; framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 1 9 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 2 8 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 3 7 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 4 6 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 5 5 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 6 4 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 7 3 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 8 2 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 9 1 m1 (by framecalc using hm1) (by decide) (by decide)
  rw [region_zero] at hm1
  sym => fsteps; ftactic =>
    rename_i hm2'
    apply wp_call_of_spec; apply hAnon; dsimp only [vals, Arg.val, lkNameAnonSpec]
    apply wp_call_of_spec; apply hMkStr
    exact hCont s _ ⟨regs1, cap1, hg, hsNe, hsAl, hsNs, htot, hcapAc, hnone, by
      rw [← add_ofNat_0 (s + 32#64), bytes_eq_bytesAtCells (s + 32#64) 0 _ (by decide)]
      dsimp only [lkIndFreshBytes, List.cons_append, List.nil_append, bytesAtCells]
      framecalc using hm2'⟩

theorem lk_ind_mk_nested_fresh_name_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_string" lkAllocStringSpec)
    (hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec)
    (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec) :
    ∀ xs m Q X, lkIndMkAsciiNameSpec lkNestedFreshBytes xs m Q X →
      Func.wp Γ lk_ind_mk_nested_fresh_name.body xs m Q X := by
  dsimp [lk_ind_mk_nested_fresh_name]; rintro ⟨rt, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hCont⟩
  unfold Func.wp lk_ind_mk_nested_fresh_name_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine lk_ind_mk_ascii_prep (bs := lkNestedFreshBytes) (by decide) (by decide) hm
    (fun m1 ho hm1 => by have hq := hOom m1 ho hm1; clear hOom hCont; sym => fsteps)
    fun s m1 h1 => ?_
  rcases h1 with ⟨regs1, cap1, hg, hsNe, hsAl, hsNs, htot, hcapAc, hnone, hm1⟩
  dsimp only [lkNestedFreshBytes, List.length_cons, List.length_nil] at hm1
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 0 13 m1
    (by rw [add_ofNat_0]; framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 1 12 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 2 11 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 3 10 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 4 9 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 5 8 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 6 7 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 7 6 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 8 5 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 9 4 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 10 3 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 11 2 m1 (by framecalc using hm1) (by decide) (by decide)
  obtain ⟨_, hm1⟩ := split_b (s + 32#64) 12 1 m1 (by framecalc using hm1) (by decide) (by decide)
  rw [region_zero] at hm1
  sym => fsteps; ftactic =>
    rename_i hm2'
    apply wp_call_of_spec; apply hAnon; dsimp only [vals, Arg.val, lkNameAnonSpec]
    apply wp_call_of_spec; apply hMkStr
    exact hCont s _ ⟨regs1, cap1, hg, hsNe, hsAl, hsNs, htot, hcapAc, hnone, by
      rw [← add_ofNat_0 (s + 32#64), bytes_eq_bytesAtCells (s + 32#64) 0 _ (by decide)]
      dsimp only [lkNestedFreshBytes, List.cons_append, List.nil_append, bytesAtCells]
      framecalc using hm2'⟩

theorem lk_ind_get_app_args_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hPushB : Γ.Has "lk_ind_objvec_push_borrowed" lkIndObjVecPushBorrowedSpec) :
    ∀ xs m Q X, lkIndGetAppArgsSpec xs m Q X → Func.wp Γ lk_ind_get_app_args.body xs m Q X := by
  dsimp [lk_ind_get_app_args]; rintro ⟨rt, e0, out, ⟨⟩⟩ m Q X ⟨base, R0, revArgs0, hd, hm0, hCh0⟩
  unfold Func.wp lk_ind_get_app_args_body
  let Qok : Mem 64 → Prop := fun m2 =>
    ∃ data sz cap xs R1,
      xs.length = sz.toNat ∧ base.toNat ≤ sz.toNat ∧ sz.toNat * 8 < 2 ^ 64 ∧
      (lkIndObjVecMem out data sz cap ⋆ lkU64Array data xs ⋆ R1) m2 ∧
      ∀ m3, (lkIndObjVecMem out data sz cap ⋆
        lkU64Array data (lkSwapRange xs base.toNat sz.toNat) ⋆ R1) m3 → Q (hd, ()) m3
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64]) (α := BitVec 64 × List (BitVec 64))
      (fun s => (s.1, ())) (fun s => s.2.length) (fun _ => True)
      (fun s m1 => lkIndPushSpineChain rt out s.2 hd s.1 m1 (fun m2 => Q (0#64, ()) m2) Qok)
      emp (fun _L hL => hL (e0, revArgs0) m trivial (by rw [sep_emp]; exact hCh0))
      fun _L ⟨cur, rem⟩ m1 _ hInv ih => ?_
    rw [sep_emp] at hInv; dsimp only [Blocks.get] at hInv ⊢
    cases rem with
    | nil =>
      rcases hInv with ⟨⟨tag, hne5, hTagS, rfl⟩, hPost⟩
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hTag lkObjTagSpec_mono hTagS ?_
        rintro ⟨t, ⟨⟩⟩ m1' ⟨ht, hm1'⟩; subst ht; subst hm1'
        rcases hPost with ⟨data, sz, cap, xs, R1, hlen, hble, hfit, hm1, hQ1⟩
        have hm1U := hm1; unfold lkIndObjVecMem at hm1U; clear ih
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record (ts := [i64, i64])
            (α := BitVec 64 × BitVec 64 × List (BitVec 64))
            (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat - s.1.toNat)
            (fun s => s.2.2.length = sz.toNat ∧ s.1.toNat ≤ s.2.1.toNat ∧
              s.2.1.toNat ≤ sz.toNat ∧
              lkSwapRange s.2.2 s.1.toNat s.2.1.toNat = lkSwapRange xs base.toNat sz.toNat)
            (fun s => lkIndObjVecMem out data sz cap ⋆ lkU64Array data s.2.2 ⋆ R1) emp
            (fun _L2 hL2 => hL2 (base, sz, xs) m1' ⟨hlen, hble, Nat.le_refl _, rfl⟩
              (by rw [sep_emp]; exact hm1))
            fun _L2 ⟨lo, hi, curXs⟩ m2 ⟨hclen, hle, hhiLe, hsw⟩ hm2 ih2 => ?_
          rw [sep_emp] at hm2; dsimp only [Blocks.get] at hclen hle hhiLe hsw hm2 ⊢
          by_cases hlt : lo.toNat + 1 < hi.toNat
          · have hlo1 : (lo + 1#64).toNat = lo.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hult : (lo + 1#64).ult hi = true := by simp [BitVec.ult, hlo1, hlt]
            have hhiSub : (hi - 1#64).toNat = hi.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                show (1#64 : BitVec 64).toNat = 1 from rfl]
            have hloLt : lo.toNat < curXs.length := by omega
            have hhiLt : hi.toNat - 1 < curXs.length := by omega
            let a := curXs[lo.toNat]'hloLt
            let b := curXs[hi.toNat - 1]'hhiLt
            have hmLo := lkU64Array_split data curXs lo.toNat hloLt
            have hdropHi : (hi.toNat - 1) - (lo.toNat + 1) <
                (curXs.drop (lo.toNat + 1)).length := by simp; omega
            have hmHi := lkU64Array_split (data + BitVec.ofNat 64 ((lo.toNat + 1) * 8))
              (curXs.drop (lo.toNat + 1)) ((hi.toNat - 1) - (lo.toNat + 1)) hdropHi
            have haddrLo : data + lo * 8#64 = data + BitVec.ofNat 64 (lo.toNat * 8) := by
              rw [bv64_mul8_ofNat lo (by omega)]
            have haddrHi : data + (hi - 1#64) * 8#64 =
                data + BitVec.ofNat 64 ((lo.toNat + 1) * 8) +
                  BitVec.ofNat 64 (((hi.toNat - 1) - (lo.toNat + 1)) * 8) := by
              rw [bv64_mul8_ofNat (hi - 1#64) (by rw [hhiSub]; omega), hhiSub,
                BitVec.add_assoc, ← BitVec.ofNat_add]
              congr 2; omega
            have hbEq : (curXs.drop (lo.toNat + 1))[(hi.toNat - 1) - (lo.toNat + 1)]'hdropHi =
                b := by
              simp [b, List.getElem_drop,
                show lo.toNat + 1 + (hi.toNat - 1 - (lo.toNat + 1)) = hi.toNat - 1 by omega]
            rw [hbEq] at hmHi
            have hmSplit : (lkIndObjVecMem out data sz cap ⋆
                cell64 (data + lo * 8#64) a ⋆ cell64 (data + (hi - 1#64) * 8#64) b ⋆
                (lkU64Array data (curXs.take lo.toNat) ⋆
                 lkU64Array (data + BitVec.ofNat 64 ((lo.toNat + 1) * 8))
                   ((curXs.drop (lo.toNat + 1)).take ((hi.toNat - 1) - (lo.toNat + 1))) ⋆
                 lkU64Array (data + BitVec.ofNat 64 ((lo.toNat + 1) * 8) +
                   BitVec.ofNat 64 ((((hi.toNat - 1) - (lo.toNat + 1)) + 1) * 8))
                   ((curXs.drop (lo.toNat + 1)).drop (((hi.toNat - 1) - (lo.toNat + 1)) + 1)) ⋆
                 R1)) m2 := by
              rw [hmLo, hmHi] at hm2; rw [haddrLo, haddrHi]; framecalc using hm2
            unfold lkIndObjVecMem at hmSplit
            sym => fsteps; tactic =>
              rename_i m3 hm3
              have hswStep : lkSwapRange ((curXs.set lo.toNat b).set (hi.toNat - 1) a)
                  (lo.toNat + 1) (hi.toNat - 1) = lkSwapRange xs base.toNat sz.toNat := by
                rw [← hsw]; conv => rhs; unfold lkSwapRange
                rw [dite_eq_left hlt]
                simp only [a, b, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hloLt, List.getElem?_eq_getElem hhiLt, Option.getD_some]
              have hReas : lkU64Array data ((curXs.set lo.toNat b).set (hi.toNat - 1) a) =
                  (cell64 (data + lo * 8#64) b ⋆ cell64 (data + (hi - 1#64) * 8#64) a ⋆
                   lkU64Array data (curXs.take lo.toNat) ⋆
                   lkU64Array (data + BitVec.ofNat 64 ((lo.toNat + 1) * 8))
                     ((curXs.drop (lo.toNat + 1)).take ((hi.toNat - 1) - (lo.toNat + 1))) ⋆
                   lkU64Array (data + BitVec.ofNat 64 ((lo.toNat + 1) * 8) +
                     BitVec.ofNat 64 ((((hi.toNat - 1) - (lo.toNat + 1)) + 1) * 8))
                     ((curXs.drop (lo.toNat + 1)).drop
                       (((hi.toNat - 1) - (lo.toNat + 1)) + 1))) := by
                let mid := curXs.set lo.toNat b
                have h1 := lkU64Array_split data (mid.set (hi.toNat - 1) a) lo.toNat
                  (by simp [mid]; omega)
                have hgetLo : (mid.set (hi.toNat - 1) a)[lo.toNat]'(by simp [mid]; omega) = b := by
                  rw [List.getElem_set_ne (by omega : hi.toNat - 1 ≠ lo.toNat)]; simp [mid]
                have htkLo : (mid.set (hi.toNat - 1) a).take lo.toNat = curXs.take lo.toNat := by
                  apply List.ext_getElem (by simp [mid]); intro j hj _
                  simp only [List.getElem_take, mid,
                    List.getElem_set_ne (by simp at hj; omega : hi.toNat - 1 ≠ j),
                    List.getElem_set_ne (by simp at hj; omega : lo.toNat ≠ j)]
                have hdpLo : (mid.set (hi.toNat - 1) a).drop (lo.toNat + 1) =
                    (curXs.drop (lo.toNat + 1)).set ((hi.toNat - 1) - (lo.toNat + 1)) a := by
                  apply List.ext_getElem (by simp [mid]); intro j hj _
                  simp only [List.getElem_drop, mid]
                  by_cases hjh : j = (hi.toNat - 1) - (lo.toNat + 1)
                  · subst hjh
                    simp only [List.getElem_set_self,
                      show lo.toNat + 1 + (hi.toNat - 1 - (lo.toNat + 1)) = hi.toNat - 1 by omega]
                  · rw [List.getElem_set_ne (by omega : hi.toNat - 1 - (lo.toNat + 1) ≠ j),
                      List.getElem_set_ne (by omega : hi.toNat - 1 ≠ lo.toNat + 1 + j),
                      List.getElem_set_ne (by omega : lo.toNat ≠ lo.toNat + 1 + j),
                      List.getElem_drop]
                rw [h1, hgetLo, htkLo, hdpLo, lkU64Array_set _ _ _ hdropHi a, haddrLo, haddrHi]
                ac_rfl
              exact ih2 (lo + 1#64, hi - 1#64, (curXs.set lo.toNat b).set (hi.toNat - 1) a) m3
                (by dsimp only; rw [hlo1, hhiSub]; omega)
                ⟨by simp [hclen], by rw [hlo1, hhiSub]; omega, by rw [hhiSub]; omega,
                  by rw [hlo1, hhiSub]; exact hswStep⟩
                (by rw [sep_emp, hReas]; unfold lkIndObjVecMem; framecalc using hm3)
          · have hlo1 : (lo + 1#64).toNat = lo.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hult : (lo + 1#64).ult hi = false := by simp [BitVec.ult, hlo1, hlt]
            have hswDone : lkSwapRange curXs lo.toNat hi.toNat = curXs := by
              unfold lkSwapRange; rw [dite_eq_right hlt]
            rw [hswDone] at hsw; rw [← hsw] at hQ1; clear ih2
            sym => fsteps; tactic => exact hm2
    | cons a rest =>
      rcases hInv with ⟨⟨hns, hdr, fn0, Rsp, htag5, hmSp, hRestSp⟩, hPushStep⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
        rw [ite_eq_right (by rw [hns]; decide)]
        refine ⟨hdr, cell64 (cur + 8#64) fn0 ⋆ cell64 (cur + 16#64) a ⋆ Rsp,
          by framecalc using hmSp, ?_⟩
        rw [htag5]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
          refine ⟨a, LeanObjHdr.bytesRep.atPtr cur hdr ⋆ cell64 (cur + 8#64) fn0 ⋆ Rsp,
            by rw [bv64_add_off1_w]; framecalc using hmSp, ?_⟩
          refine wp_call_m hPushB lkIndObjVecPushBorrowedSpec_mono hPushStep ?_
          rintro ⟨ok, ⟨⟩⟩ m2 h2; dsimp only at h2
          by_cases hok0 : ok = 0#32
          · rw [ite_eq_left hok0] at h2; subst hok0; clear ih; sym => fsteps
          · rw [ite_eq_right hok0] at h2; rcases h2 with ⟨fn1, ⟨hdr1, Rf1, hmF1⟩, hNext⟩
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨fn1, LeanObjHdr.bytesRep.atPtr cur hdr1 ⋆ Rf1,
                by rw [bv64_add_off0_w]; framecalc using hmF1, ?_⟩
              exact ih (fn1, rest) m2 (by simp) trivial (by rw [sep_emp]; exact hNext)

theorem lk_ind_mk_app_n_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec) :
    ∀ xs m Q X, lkIndMkAppNSpec xs m Q X → Func.wp Γ lk_ind_mk_app_n.body xs m Q X := by
  dsimp [lk_ind_mk_app_n]; rintro ⟨rt, fn0, n, args, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ind_mk_app_n_body; dsimp only [lkIndMkAppNSpec] at hspec
  by_cases hf0 : fn0 = 0#64
  · rw [ite_eq_left hf0] at hspec; subst hf0; sym => fsteps
  rw [ite_eq_right hf0] at hspec; rcases hspec with ⟨xs, hlen, hfit, hCh0⟩
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
      (fun s => (s.1, s.2, ())) (fun s => n.toNat - s.2.toNat)
      (fun s => s.2.toNat ≤ n.toNat)
      (fun s m1 =>
        lkIndMkAppChain rt (fun m' => ∃ R, (lkU64Array args xs ⋆ R) m')
          (xs.drop s.2.toNat) s.1 m1 Q)
      emp (fun _L hL => hL (fn0, 0#64) m (Nat.zero_le _) (by simpa [sep_emp] using hCh0))
      fun _L ⟨acc, i⟩ m1 hile hInv ih => ?_
    rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
    by_cases hilt : i.toNat < n.toNat
    · have hult : i.ult n = true := by simp [BitVec.ult, hilt]
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hdp : xs.drop i.toNat = (xs[i.toNat]'(by omega)) :: xs.drop (i.toNat + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdp] at hInv; unfold lkIndMkAppChain at hInv
      rcases hInv with ⟨⟨R, hmK⟩, hStep⟩
      have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := bv64_mul8_ofNat i (by omega)
      have hsp := lkU64Array_split args xs i.toNat (by omega)
      have hmEl : (cell64 (args + i * 8#64) (xs[i.toNat]'(by omega)) ⋆
          (lkU64Array args (xs.take i.toNat) ⋆
           lkU64Array (args + BitVec.ofNat 64 ((i.toNat + 1) * 8)) (xs.drop (i.toNat + 1)) ⋆ R))
          m1 := by
        rw [hm8]; rw [hsp] at hmK; framecalc using hmK
      sym => fsteps; ftactic =>
        refine wp_call_m hInc lkIncSpec_mono hStep fun () _ h1 => ?_
        refine wp_call_m hApp lkExprMkAppSpec_mono' h1 ?_
        rintro ⟨acc1, ⟨⟩⟩ m2 h2; dsimp only at h2
        by_cases ha0 : acc1 = 0#64
        · rw [ite_eq_left ha0] at h2; subst ha0; clear ih; sym => fsteps
        · rw [ite_eq_right ha0] at h2
          have hgo := ih (acc1, i + 1#64) m2 (by dsimp only; rw [hi1]; omega)
            (by rw [hi1]; omega) (by rw [sep_emp, hi1]; exact h2)
          clear ih; sym => fsteps
    · have hult : i.ult n = false := by simp [BitVec.ult, hilt]
      have hdnil : xs.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdnil] at hInv; dsimp only [lkIndMkAppChain] at hInv; clear ih; sym => fsteps

theorem lk_ind_mk_app_borrowed_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMkN : Γ.Has "lk_ind_mk_app_n" lkIndMkAppNSpec) :
    ∀ xs m Q X, lkIndMkAppBorrowedSpec xs m Q X →
      Func.wp Γ lk_ind_mk_app_borrowed.body xs m Q X := by
  dsimp [lk_ind_mk_app_borrowed]; rintro ⟨rt, fnB, n, args, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ind_mk_app_borrowed_body; dsimp only [lkIndMkAppBorrowedSpec] at hspec
  refine wp_call_m hInc lkIncSpec_mono hspec fun () _ h1 => ?_
  apply wp_call_of_spec; apply hMkN; exact h1

theorem ind_name_in_vec_wp (Γ : Env) (hEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkIndNameInVecSpec xs m Q X → Func.wp Γ ind_name_in_vec.body xs m Q X := by
  dsimp [ind_name_in_vec]
  rintro ⟨pool, vec, target, ⟨⟩⟩ m Q X
    ⟨NatAt, data, sz, cap, ptrs, nms, tgt, R, hlp, hln, hfit, hm, hC, hD, hTgt, hNms, hQ⟩
  unfold Func.wp ind_name_in_vec_body
  refine wp_while_record (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => sz.toNat - i.toNat)
    (fun i => i.toNat ≤ sz.toNat ∧ (nms.drop i.toNat).contains tgt = nms.contains tgt)
    (fun _ => Eq m) emp
    (fun _L hL => hL 0#64 m ⟨Nat.zero_le _, rfl⟩ (by rw [sep_emp]))
    fun _L i m1 ⟨hile, hcont⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hile hcont ⊢
  have hmU := hm; unfold lkIndObjVecMem at hmU
  by_cases hilt : i.toNat < sz.toNat
  · have hult : i.ult sz = true := by simp [BitVec.ult, hilt]
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := bv64_mul8_ofNat i (by omega)
    have hsp := lkU64Array_split data ptrs i.toNat (by omega)
    have hmEl : (lkIndObjVecMem vec data sz cap ⋆
        cell64 (data + i * 8#64) (ptrs[i.toNat]'(by omega)) ⋆
        (lkU64Array data (ptrs.take i.toNat) ⋆
         lkU64Array (data + BitVec.ofNat 64 ((i.toNat + 1) * 8)) (ptrs.drop (i.toNat + 1)) ⋆ R))
        m := by
      rw [hm8]; rw [hsp] at hm; framecalc using hm
    unfold lkIndObjVecMem at hmEl; clear hm hmU
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkNameEqSpec]
      have hNmI : lkNameMemAt NatAt m (nms[i.toNat]'(by omega)) (ptrs[i.toNat]'(by omega)) := by
        have h0 := hNms i.toNat hilt
        simpa [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : i.toNat < nms.length),
          List.getElem?_eq_getElem (by omega : i.toNat < ptrs.length)] using h0
      refine ⟨NatAt, nms[i.toNat]'(by omega), tgt, hC, hD, hNmI, hTgt, ?_⟩
      have hdp : nms.drop i.toNat = (nms[i.toNat]'(by omega)) :: nms.drop (i.toNat + 1) :=
        List.drop_eq_getElem_cons (by omega)
      by_cases hmeq : ((nms[i.toNat]'(by omega)) == tgt) = true
      · rw [ite_eq_left hmeq]
        have htr : nms.contains tgt = true := by
          have h1 : (nms.drop i.toNat).contains tgt = true := by
            rw [hdp, List.contains_cons,
              show (tgt == nms[i.toNat]'(by omega)) = true by rw [eq_of_beq hmeq]; simp]; rfl
          exact hcont.symm.trans h1
        simp only [htr, ↓reduceIte] at hQ; clear ih; sym => fsteps
      · rw [ite_eq_right hmeq]
        have hfb : (tgt == nms[i.toNat]'(by omega)) = false :=
          beq_false_of_ne fun h => hmeq (by subst h; simp)
        have hnext : (nms.drop (i.toNat + 1)).contains tgt = nms.contains tgt := by
          have h1 : (nms.drop i.toNat).contains tgt = (nms.drop (i.toNat + 1)).contains tgt := by
            rw [hdp, List.contains_cons, hfb]; simp
          exact h1.symm.trans hcont
        have hgo := ih (i + 1#64) m (by rw [hi1]; omega)
          ⟨by rw [hi1]; omega, by rw [hi1]; exact hnext⟩ (by rw [sep_emp])
        clear ih; sym => fsteps
  · have hult : i.ult sz = false := by simp [BitVec.ult, hilt]
    have hdnil : nms.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdnil] at hcont; have hfl : nms.contains tgt = false := hcont.symm
    simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hQ; clear hm ih; sym => fsteps

theorem lk_ind_is_ind_occ_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkIndIsIndOccSpec xs m Q X → Func.wp Γ lk_ind_is_ind_occ.body xs m Q X := by
  dsimp [lk_ind_is_ind_occ]; rintro ⟨st, e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ind_is_ind_occ_body; dsimp only [lkIndIsIndOccSpec] at hspec
  refine wp_call_m hTag lkObjTagSpec_mono hspec ?_
  rintro ⟨tag, ⟨⟩⟩ m1 h1; dsimp only at h1
  by_cases ht4 : tag ≠ 4#32
  · rw [ite_eq_left ht4] at h1; sym => fsteps
  rw [ite_eq_right ht4] at h1; have ht4' : tag = 4#32 := Decidable.of_not_not ht4; subst ht4'
  rcases h1 with ⟨NatAt, pool, data, sz, cap, nmPtr, cPtrs, nmPtrs, nms, nm, R0, R1,
    hlc, hlnp, hln, hfit, hm0, hm1, hC, hD, hNm, hElem, hQ⟩
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    refine ⟨nmPtr, R0, by rw [bv64_add_off0_w]; exact hm0, ?_⟩
    refine wp_while_record (ts := [i64]) (α := BitVec 64)
      (fun i => (i, ())) (fun i => sz.toNat - i.toNat)
      (fun i => i.toNat ≤ sz.toNat ∧ (nms.drop i.toNat).contains nm = nms.contains nm)
      (fun _ => Eq m1) emp
      (fun _L hL => hL 0#64 m1 ⟨Nat.zero_le _, rfl⟩ (by rw [sep_emp]))
      fun _L i m2 ⟨hile, hcont⟩ hm2 ih => ?_
    rw [sep_emp] at hm2; subst hm2; dsimp only [Blocks.get] at hile hcont ⊢
    have hm1U := hm1; unfold lkIndObjVecMem at hm1U
    by_cases hilt : i.toNat < sz.toNat
    · have hult : i.ult sz = true := by simp [BitVec.ult, hilt]
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := bv64_mul8_ofNat i (by omega)
      have hsp := lkU64Array_split data cPtrs i.toNat (by omega)
      have hmEl : (cell64 (st + 8#64) pool ⋆ lkIndObjVecMem (st + 216#64) data sz cap ⋆
          cell64 (data + i * 8#64) (cPtrs[i.toNat]'(by omega)) ⋆
          (lkU64Array data (cPtrs.take i.toNat) ⋆
           lkU64Array (data + BitVec.ofNat 64 ((i.toNat + 1) * 8)) (cPtrs.drop (i.toNat + 1)) ⋆
           R1)) m1 := by
        rw [hm8]; rw [hsp] at hm1; framecalc using hm1
      unfold lkIndObjVecMem at hmEl
      rw [show st + 216#64 + 8#64 = st + 224#64 by rw [BitVec.add_assoc]; rfl] at hmEl
      obtain ⟨Ri, hci, hnmi⟩ := hElem i.toNat hilt
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : i.toNat < cPtrs.length),
        List.getElem?_eq_getElem (by omega : i.toNat < nmPtrs.length), Option.getD_some] at hci
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : i.toNat < nms.length),
        List.getElem?_eq_getElem (by omega : i.toNat < nmPtrs.length), Option.getD_some] at hnmi
      clear hm1 hm1U
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨nmPtrs[i.toNat]'(by omega), Ri, by rw [bv64_add_off0_w]; exact hci, ?_⟩
        apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkNameEqSpec]
        refine ⟨NatAt, nm, nms[i.toNat]'(by omega), hC, hD, hNm, hnmi, ?_⟩
        have hdp : nms.drop i.toNat = (nms[i.toNat]'(by omega)) :: nms.drop (i.toNat + 1) :=
          List.drop_eq_getElem_cons (by omega)
        by_cases hmeq : (nm == nms[i.toNat]'(by omega)) = true
        · rw [ite_eq_left hmeq]
          have htr : nms.contains nm = true := by
            have h1 : (nms.drop i.toNat).contains nm = true := by
              rw [hdp, List.contains_cons, hmeq]; rfl
            exact hcont.symm.trans h1
          simp only [htr, ↓reduceIte] at hQ; clear ih; sym => fsteps
        · rw [ite_eq_right hmeq]
          have hfb : (nm == nms[i.toNat]'(by omega)) = false := Bool.eq_false_iff.mpr hmeq
          have hnext : (nms.drop (i.toNat + 1)).contains nm = nms.contains nm := by
            have h1 : (nms.drop i.toNat).contains nm = (nms.drop (i.toNat + 1)).contains nm := by
              rw [hdp, List.contains_cons, hfb]; simp
            exact h1.symm.trans hcont
          have hgo := ih (i + 1#64) m1 (by rw [hi1]; omega)
            ⟨by rw [hi1]; omega, by rw [hi1]; exact hnext⟩ (by rw [sep_emp])
          clear ih; sym => fsteps
    · have hult : i.ult sz = false := by simp [BitVec.ult, hilt]
      have hdnil : nms.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdnil] at hcont; have hfl : nms.contains nm = false := hcont.symm
      simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hQ
      rw [show st + 216#64 + 8#64 = st + 224#64 by rw [BitVec.add_assoc]; rfl] at hm1U
      clear hm1 ih; sym => fsteps

theorem lk_ind_get_rec_levels_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsSpec) :
    ∀ xs m Q X, lkIndGetRecLevelsSpec xs m Q X → Func.wp Γ lk_ind_get_rec_levels.body xs m Q X := by
  dsimp [lk_ind_get_rec_levels]; rintro ⟨st, ⟨⟩⟩ m Q X ⟨rt, lvls, elim, R, hm, hbr⟩
  unfold Func.wp lk_ind_get_rec_levels_body
  refine wp_join_state0 (α := Unit)
    (fun _ m' => (∃ R', (cell64 (st + 104#64) lvls ⋆ R') m') ∧
      lkCps lkIncSpec (lvls, ()) (fun () m1 =>
        (∃ R1, (cell64 (st + 104#64) lvls ⋆ R1) m1) ∧ Q (lvls, ()) m1) m')
    (fun _J _ m' ⟨⟨R', hm'⟩, hIncPre⟩ => by
      sym => fsteps; ftactic =>
        refine wp_call_m hInc lkIncSpec_mono hIncPre fun () m1 ⟨⟨R1, hm1⟩, hQ1⟩ => ?_
        sym => fsteps)
    (fun J hJ => ?_)
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hIsSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    cases hsc : isTaggedScalar elim with
    | false =>
      rw [ite_eq_left hsc] at hbr
      obtain ⟨tag, hTagS, h1⟩ := lkObjTagSpec_same hbr
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hTag lkObjTagSpec_mono hTagS ?_
        rintro ⟨t, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; dsimp only at h1
        by_cases ht4 : t = 4#32
        · rw [ite_eq_left ht4] at h1; subst ht4
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hInc lkIncSpec_mono h1 fun () m2 ⟨⟨R2, hm2⟩, h2⟩ => ?_
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hInc lkIncSpec_mono h2 fun () m3 ⟨⟨R3, hm3⟩, h3⟩ => ?_
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hCons; exact h3
        · rw [ite_eq_right ht4] at h1
          have hJ' : J () m1 := hJ () m1 ⟨⟨cell64 st rt ⋆ cell64 (st + 128#64) elim ⋆ R,
            by framecalc using hm⟩, h1⟩
          clear hJ; sym => fsteps
    | true =>
      rw [ite_eq_right (by rw [hsc]; decide)] at hbr
      have hJ' : J () m := hJ () m ⟨⟨cell64 st rt ⋆ cell64 (st + 128#64) elim ⋆ R,
        by framecalc using hm⟩, hbr⟩
      clear hJ; sym => fsteps

theorem lk_ind_get_rec_lparams_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsSpec) :
    ∀ xs m Q X, lkIndGetRecLParamsSpec xs m Q X →
      Func.wp Γ lk_ind_get_rec_lparams.body xs m Q X := by
  dsimp [lk_ind_get_rec_lparams]; rintro ⟨st, ⟨⟩⟩ m Q X ⟨rt, lps, elim, R, hm, hbr⟩
  unfold Func.wp lk_ind_get_rec_lparams_body
  refine wp_join_state0 (α := Unit)
    (fun _ m' => (∃ R', (cell64 (st + 72#64) lps ⋆ R') m') ∧
      lkCps lkIncSpec (lps, ()) (fun () m1 =>
        (∃ R1, (cell64 (st + 72#64) lps ⋆ R1) m1) ∧ Q (lps, ()) m1) m')
    (fun _J _ m' ⟨⟨R', hm'⟩, hIncPre⟩ => by
      sym => fsteps; ftactic =>
        refine wp_call_m hInc lkIncSpec_mono hIncPre fun () m1 ⟨⟨R1, hm1⟩, hQ1⟩ => ?_
        sym => fsteps)
    (fun J hJ => ?_)
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hIsSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    cases hsc : isTaggedScalar elim with
    | false =>
      rw [ite_eq_left hsc] at hbr
      obtain ⟨tag, hTagS, h1⟩ := lkObjTagSpec_same hbr
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hTag lkObjTagSpec_mono hTagS ?_
        rintro ⟨t, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; dsimp only at h1
        by_cases ht4 : t = 4#32
        · rw [ite_eq_left ht4] at h1; subst ht4
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hGet lkCtorGetSpec_mono h1 ?_
            rintro ⟨pid, ⟨⟩⟩ m2 h2; dsimp only at h2
            refine wp_call_m hInc lkIncSpec_mono h2 fun () m3 ⟨⟨R3, hm3⟩, h3⟩ => ?_
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hInc lkIncSpec_mono h3 fun () m4 ⟨⟨R4, hm4⟩, h4⟩ => ?_
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hCons; exact h4
        · rw [ite_eq_right ht4] at h1
          have hJ' : J () m1 := hJ () m1 ⟨⟨cell64 st rt ⋆ cell64 (st + 128#64) elim ⋆ R,
            by framecalc using hm⟩, h1⟩
          clear hJ; sym => fsteps
    | true =>
      rw [ite_eq_right (by rw [hsc]; decide)] at hbr
      have hJ' : J () m := hJ () m ⟨⟨cell64 st rt ⋆ cell64 (st + 128#64) elim ⋆ R,
        by framecalc using hm⟩, hbr⟩
      clear hJ; sym => fsteps

theorem lk_ind_collect_cs_minors_wp (Γ : Env)
    (hPushB : Γ.Has "lk_ind_objvec_push_borrowed" lkIndObjVecPushBorrowedSpec) :
    ∀ xs m Q X, lkIndCollectCsMinorsSpec xs m Q X →
      Func.wp Γ lk_ind_collect_cs_minors.body xs m Q X := by
  dsimp [lk_ind_collect_cs_minors]
  rintro ⟨st, csDst, minDst, ⟨⟩⟩ m Q X
    ⟨rt, recPtr, recLen, infos, minLists, hli, hlm, hfit, hMinOk, hCh0⟩
  unfold Func.wp lk_ind_collect_cs_minors_body
  let Keep : Mem 64 → Prop := fun m' =>
    ∃ R, (cell64 st rt ⋆ cell64 (st + 152#64) recPtr ⋆
      cell64 (st + 160#64) recLen ⋆ lkIndRecInfoArray recPtr infos ⋆ R) m' ∧
    ∀ i, i < recLen.toNat →
      let info := infos.getD i ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
      ∃ Ri, (lkU64Array info.minData (minLists.getD i []) ⋆ Ri) m'
  let pairs := infos.zipWith (fun r ms => (r.mC, ms)) minLists
  have hplen : pairs.length = recLen.toNat := by simp [pairs, hli, hlm]
  refine wp_while_record (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => recLen.toNat - i.toNat)
    (fun i => i.toNat ≤ recLen.toNat)
    (fun i m1 => lkIndCollectRecInfos rt csDst minDst Keep (pairs.drop i.toNat) m1 Q)
    emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp, Keep, pairs] using hCh0))
    fun _L i m1 hile hInv ih => ?_
  rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
  have hK1 : Keep m1 := by
    cases hdp : pairs.drop i.toNat with
    | nil => rw [hdp] at hInv; exact hInv.1
    | cons _ _ => rw [hdp] at hInv; exact hInv.1
  rcases hK1 with ⟨R1, hm1, _⟩
  by_cases hilt : i.toNat < recLen.toNat
  · have hult : i.ult recLen = true := by simp [BitVec.ult, hilt]
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hdp : pairs.drop i.toNat =
        ((infos[i.toNat]'(by omega)).mC, minLists[i.toNat]'(by omega)) ::
          pairs.drop (i.toNat + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]; congr 1
      simp [pairs, List.getElem_zipWith]
    rw [hdp] at hInv; unfold lkIndCollectRecInfos at hInv
    rcases hInv with ⟨⟨Rk, hmK, _⟩, hPushC⟩
    have hm64 : i * 64#64 = BitVec.ofNat 64 (i.toNat * 64) := bv64_mul64_ofNat i (by omega)
    have hsp := lkIndRecInfoArray_split recPtr infos i.toNat (by omega)
    have hmRec : (cell64 st rt ⋆ cell64 (st + 152#64) recPtr ⋆ cell64 (st + 160#64) recLen ⋆
        (infos[i.toNat]'(by omega)).atPtr (recPtr + i * 64#64) ⋆
        (lkIndRecInfoArray recPtr (infos.take i.toNat) ⋆
         lkIndRecInfoArray (recPtr + BitVec.ofNat 64 ((i.toNat + 1) * 64))
           (infos.drop (i.toNat + 1)) ⋆ Rk)) m1 := by
      rw [hm64]; rw [hsp] at hmK; framecalc using hmK
    unfold LkIndRecInfoVal.atPtr at hmRec; clear hm1 hmK
    sym => fsteps; ftactic =>
      refine wp_call_m hPushB lkIndObjVecPushBorrowedSpec_mono hPushC ?_
      rintro ⟨okC, ⟨⟩⟩ m2 h2; dsimp only at h2
      by_cases hok0 : okC = 0#32
      · rw [ite_eq_left hok0] at h2; subst hok0; clear ih; sym => fsteps
      · rw [ite_eq_right hok0] at h2
        let curInfo := infos[i.toNat]'(by omega)
        let curMs := minLists[i.toNat]'(by omega)
        have hMinI := hMinOk i.toNat hilt
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : i.toNat < infos.length),
          List.getElem?_eq_getElem (by omega : i.toNat < minLists.length),
          Option.getD_some] at hMinI
        have hmLen : curMs.length = curInfo.minSz.toNat := hMinI.1
        have hmFit : curInfo.minSz.toNat * 8 < 2 ^ 64 := hMinI.2
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record (ts := [i64]) (α := BitVec 64)
            (fun j => (j, ())) (fun j => curInfo.minSz.toNat - j.toNat)
            (fun j => j.toNat ≤ curInfo.minSz.toNat)
            (fun j m3 =>
              lkIndPushBorrowedList rt minDst Keep (curMs.drop j.toNat) m3 fun (rc, ()) m4 =>
                if rc ≠ 0#32 then Q (rc, ()) m4
                else lkIndCollectRecInfos rt csDst minDst Keep (pairs.drop (i.toNat + 1)) m4 Q)
            emp (fun _L2 hL2 => hL2 0#64 m2 (Nat.zero_le _) (by simpa [sep_emp] using h2))
            fun _L2 j m3 hjle hInv2 ih2 => ?_
          rw [sep_emp] at hInv2; dsimp only [Blocks.get] at hjle hInv2 ⊢
          have hK3 : Keep m3 := by
            cases hd2 : curMs.drop j.toNat with
            | nil => rw [hd2] at hInv2; exact hInv2.1
            | cons _ _ => rw [hd2] at hInv2; exact hInv2.1
          rcases hK3 with ⟨R3, hm3, hMin3⟩
          have hmRec3 : (cell64 st rt ⋆ cell64 (st + 152#64) recPtr ⋆ cell64 (st + 160#64) recLen ⋆
              curInfo.atPtr (recPtr + i * 64#64) ⋆
              (lkIndRecInfoArray recPtr (infos.take i.toNat) ⋆
               lkIndRecInfoArray (recPtr + BitVec.ofNat 64 ((i.toNat + 1) * 64))
                 (infos.drop (i.toNat + 1)) ⋆ R3)) m3 := by
            rw [hm64]; rw [hsp] at hm3; framecalc using hm3
          unfold LkIndRecInfoVal.atPtr lkIndObjVecMem at hmRec3
          rw [show recPtr + i * 64#64 + 40#64 + 8#64 = recPtr + i * 64#64 + 48#64 by
            rw [BitVec.add_assoc]; rfl] at hmRec3
          by_cases hjlt : j.toNat < curInfo.minSz.toNat
          · have hultJ : j.ult curInfo.minSz = true := by simp [BitVec.ult, hjlt]
            have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hdp2 : curMs.drop j.toNat =
                (curMs[j.toNat]'(by omega)) :: curMs.drop (j.toNat + 1) :=
              List.drop_eq_getElem_cons (by omega)
            rw [hdp2] at hInv2; unfold lkIndPushBorrowedList at hInv2
            rcases hInv2 with ⟨_, hPushM⟩
            have hMin3I := hMin3 i.toNat hilt
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : i.toNat < infos.length),
              List.getElem?_eq_getElem (by omega : i.toNat < minLists.length),
              Option.getD_some] at hMin3I
            obtain ⟨Rm, hmArr⟩ := hMin3I
            have hm8 : j * 8#64 = BitVec.ofNat 64 (j.toNat * 8) := bv64_mul8_ofNat j (by omega)
            have hspM := lkU64Array_split curInfo.minData curMs j.toNat (by omega)
            have hmMEl : (cell64 (curInfo.minData + j * 8#64) (curMs[j.toNat]'(by omega)) ⋆
                (lkU64Array curInfo.minData (curMs.take j.toNat) ⋆
                 lkU64Array (curInfo.minData + BitVec.ofNat 64 ((j.toNat + 1) * 8))
                   (curMs.drop (j.toNat + 1)) ⋆ Rm)) m3 := by
              rw [hm8]; rw [hspM] at hmArr; framecalc using hmArr
            clear hm3 hmArr
            sym => fsteps; ftactic =>
              refine wp_call_m hPushB lkIndObjVecPushBorrowedSpec_mono hPushM ?_
              rintro ⟨okM, ⟨⟩⟩ m4 h4; dsimp only at h4
              by_cases hokM0 : okM = 0#32
              · rw [ite_eq_left hokM0] at h4; subst hokM0
                rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at h4
                clear ih ih2; sym => fsteps
              · rw [ite_eq_right hokM0] at h4
                have hgo2 := ih2 (j + 1#64) m4 (by rw [hj1]; omega) (by rw [hj1]; omega)
                  (by rw [sep_emp, hj1]; exact h4)
                clear ih2; sym => fsteps
          · have hultJ : j.ult curInfo.minSz = false := by simp [BitVec.ult, hjlt]
            have hdnil2 : curMs.drop j.toNat = [] := List.drop_eq_nil_of_le (by omega)
            rw [hdnil2] at hInv2; unfold lkIndPushBorrowedList at hInv2
            have hNextI := hInv2.2; dsimp only at hNextI
            rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)] at hNextI
            have hgoI := ih (i + 1#64) m3 (by rw [hi1]; omega) (by rw [hi1]; omega)
              (by rw [sep_emp, hi1]; exact hNextI)
            clear hm3 ih ih2; sym => fsteps
  · have hult : i.ult recLen = false := by simp [BitVec.ult, hilt]
    have hdnil : pairs.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdnil] at hInv; unfold lkIndCollectRecInfos at hInv
    have hQ0 := hInv.2; clear ih; sym => fsteps

theorem lk_ind_all_names_list_wp (Γ : Env)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hNm : Γ.Has "lk_indtype_name" (lkFieldGetSpec 0))
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsSpec) :
    ∀ xs m Q X, lkIndAllNamesListSpec xs m Q X → Func.wp Γ lk_ind_all_names_list.body xs m Q X := by
  dsimp [lk_ind_all_names_list]; rintro ⟨st, ⟨⟩⟩ m Q X ⟨rt, data, sz, cap, its, hlen, hfit, hCh0⟩
  unfold Func.wp lk_ind_all_names_list_body
  let Keep : Mem 64 → Prop := fun m' =>
    ∃ R, (cell64 st rt ⋆ lkIndObjVecMem (st + 168#64) data sz cap ⋆ lkU64Array data its ⋆ R) m'
  have hK0 : Keep m := by
    cases hr : its.reverse with
    | nil => rw [hr] at hCh0; exact hCh0.1
    | cons _ _ => rw [hr] at hCh0; exact hCh0.1
  rcases hK0 with ⟨R0, hm0⟩; unfold lkIndObjVecMem at hm0
  apply wp_call_of_spec; apply hNil; dsimp only [vals, Arg.val, lkListNilSpec]
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
      (fun s => (s.1, s.2, ())) (fun s => s.2.toNat)
      (fun s => s.2.toNat ≤ sz.toNat)
      (fun s m1 => lkIndAllNamesChain rt Keep ((its.take s.2.toNat).reverse) s.1 m1 Q)
      emp (fun _L hL => hL (1#64, sz) m (Nat.le_refl _) (by
        rw [sep_emp, ← hlen, List.take_length]; exact hCh0))
      fun _L ⟨acc, i⟩ m1 hile hInv ih => ?_
    rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
    by_cases hpos : 0 < i.toNat
    · have hgt : (0#64 : BitVec 64).ult i = true := by simp [BitVec.ult, hpos]
      have hiSub : (i - 1#64).toNat = i.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
          show (1#64 : BitVec 64).toNat = 1 from rfl]
      have htk : (its.take i.toNat).reverse =
          (its[i.toNat - 1]'(by omega)) :: (its.take (i.toNat - 1)).reverse := by
        have h1 : i.toNat = (i.toNat - 1) + 1 := by omega
        conv => lhs; rw [h1, List.take_add_one, List.getElem?_eq_getElem (by omega)]
        simp
      rw [htk] at hInv; unfold lkIndAllNamesChain at hInv
      rcases hInv with ⟨⟨Rk, hmK⟩, hStep⟩
      have hm8 : (i - 1#64) * 8#64 = BitVec.ofNat 64 ((i.toNat - 1) * 8) := by
        rw [bv64_mul8_ofNat (i - 1#64) (by rw [hiSub]; omega), hiSub]
      have hsp := lkU64Array_split data its (i.toNat - 1) (by omega)
      have hmEl : (cell64 st rt ⋆ lkIndObjVecMem (st + 168#64) data sz cap ⋆
          cell64 (data + (i - 1#64) * 8#64) (its[i.toNat - 1]'(by omega)) ⋆
          (lkU64Array data (its.take (i.toNat - 1)) ⋆
           lkU64Array (data + BitVec.ofNat 64 (((i.toNat - 1) + 1) * 8))
             (its.drop ((i.toNat - 1) + 1)) ⋆ Rk)) m1 := by
        rw [hm8]; rw [hsp] at hmK; framecalc using hmK
      unfold lkIndObjVecMem at hmEl
      sym => fsteps; ftactic =>
        refine wp_call_m hNm (lkFieldGetSpec_mono 0) hStep ?_
        rintro ⟨nm, ⟨⟩⟩ _ h1; dsimp only at h1
        refine wp_call_m hInc lkIncSpec_mono h1 fun () m2 ⟨⟨R2, hm2⟩, h2⟩ => ?_
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hCons lkListConsSpec_mono' h2 ?_
          rintro ⟨node, ⟨⟩⟩ m3 h3; dsimp only at h3
          by_cases hn0 : node = 0#64
          · rw [ite_eq_left hn0] at h3; subst hn0; clear ih; sym => fsteps
          · rw [ite_eq_right hn0] at h3
            have hgo := ih (node, i - 1#64) m3 (by dsimp only; rw [hiSub]; omega)
              (by rw [hiSub]; omega) (by rw [sep_emp, hiSub]; exact h3)
            clear ih; sym => fsteps
    · have hgt : (0#64 : BitVec 64).ult i = false := by simp [BitVec.ult, hpos]
      have hi0 : i.toNat = 0 := by omega
      rw [hi0, List.take_zero, List.reverse_nil] at hInv
      have hQ0 := hInv.2; clear ih; sym => fsteps

theorem lkIndObjVecDestroySpec_mono : SpecMono lkIndObjVecDestroySpec := by
  have hDecCh : ∀ rt K xs m (Q1 Q2 : Mem 64 → Prop),
      lkIndDecListKeep rt K xs m Q1 → (∀ m', Q1 m' → Q2 m') → lkIndDecListKeep rt K xs m Q2 := by
    intro rt K xs; induction xs with
    | nil => intro m Q1 Q2 ⟨hk, hq⟩ himp; exact ⟨hk, himp _ hq⟩
    | cons x rest ih =>
      intro m Q1 Q2 ⟨hk, hs⟩ himp
      exact ⟨hk, lkCps_mono lkDecCoreSpec_mono hs fun _ m1 h1 => ih m1 Q1 Q2 h1 himp⟩
  rintro ⟨rt, v, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkIndObjVecDestroySpec] at h ⊢
  by_cases hv : v = 0#64; · rw [ite_eq_left hv] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hv] at h ⊢; rcases h with ⟨data, sz, cap, hbr⟩; refine ⟨data, sz, cap, ?_⟩
  by_cases hd : data = 0#64
  · rw [ite_eq_left hd] at hbr ⊢; rcases hbr with ⟨R, hm, hk⟩
    exact ⟨R, hm, fun m1 hm1 => himp _ _ (hk m1 hm1)⟩
  · rw [ite_eq_right hd] at hbr ⊢; rcases hbr with ⟨xs, ac, h1, h2, h3, hch⟩
    refine ⟨xs, ac, h1, h2, h3, hDecCh _ _ _ _ _ _ hch fun m1 ⟨regs, live, R1, hl, hm1, hk⟩ =>
      ⟨regs, live, R1, hl, hm1, fun r' m2 hg hm2 => himp _ _ (hk r' m2 hg hm2)⟩⟩

private theorem lkNameMemAt_hash_w {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    {nm : LkName} {p : BitVec 64} (h : lkNameMemAt NatAt m nm p)
    {Q : Post [i64]} {X : XPost} (hQ : Q (nm.hash, ()) m) :
    lkNameHashSpec (p, ()) m Q X := by
  dsimp only [lkNameHashSpec]
  cases nm with
  | anonymous => rw [h, ite_eq_left (by decide)]; exact hQ
  | str _ _ =>
    rcases h with ⟨hns, _, _, _, R, _, hm, _, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]; exact ⟨_, _, by framecalc using hm, hQ⟩
  | num _ _ =>
    rcases h with ⟨hns, _, _, _, R, _, hm, _, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]; exact ⟨_, _, by framecalc using hm, hQ⟩

/-- Core-compatible `lk_env_erase` spec using `Core.ProofsCoreAlgName.lkNameEqSpec`. -/
@[expose] def LkEnvSlotsMetaCore (NatAt : BitVec 64 → Nat → Prop) (m : Mem 64)
    (slots : List LkEnvSlot) (kns : Nat → Option LkName) : Prop :=
  ∀ i (hi : i < slots.length),
    (slots[i].state &&& 3#64) = 1#64 →
      ∃ nm : LkName, kns i = some nm ∧ slots[i].name ≠ 0#64 ∧ lkNameMemAt NatAt m nm slots[i].name

@[expose] def lkEnvEraseCoreSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, env, name, ()) m Q _ =>
    if env = 0#64 ∨ name = 0#64 then Q (0#32, ()) m
    else
      ∃ (es cap len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64)
        (R : Mem 64 → Prop),
        if cap = 0#64 ∨ es = 0#64 then
          (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R) m ∧ Q (0#32, ()) m
        else
          ∃ (NatAt : BitVec 64 → Nat → Prop) (slots : List LkEnvSlot)
            (kns : Nat → Option LkName) (qnm : LkName),
            (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧ slots.length = cap.toNat ∧
            (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆
             lkEnvSlots es slots ⋆ R) m ∧
            LkNatPairCompat NatAt m ∧ LkNameMemDet NatAt m ∧
            lkNameMemAt NatAt m qnm name ∧ LkEnvSlotsMetaCore NatAt m slots kns ∧
            match lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
                (qnm.hash &&& (cap - 1#64)) cap.toNat with
            | none => Q (0#32, ()) m
            | some j =>
              let qi' :=
                if ((slots[j]!).state &&& 0x0000000100000000#64) ≠ 0#64 then qi &&& 1#32
                else qi &&& 0x101#32
              ∀ m1,
                (lkEnvFullMem env es cap (len - 1#64) (tombs + 1#64) qi' tl (ver + 1#64)
                  upEnv upGen ⋆ lkEnvSlots es (slots.set j LkEnvSlot.tomb) ⋆ R) m1 →
                lkCps lkDecCoreSpec (rt, (slots[j]!).name, ()) (fun _ =>
                  lkCps lkDecCoreSpec (rt, (slots[j]!).cinfo, ()) (fun _ m3 => Q (1#32, ()) m3)) m1

theorem lkEnvEraseCoreSpec_mono : SpecMono lkEnvEraseCoreSpec := by
  rintro ⟨rt, p, env, nm, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkEnvEraseCoreSpec] at h ⊢
  by_cases hbad : env = 0#64 ∨ nm = 0#64; · rw [ite_eq_left hbad] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hbad] at h ⊢; rcases h with ⟨es, cap, len, tombs, qi, tl, ver, up, gen, R, hbr⟩
  refine ⟨es, cap, len, tombs, qi, tl, ver, up, gen, R, ?_⟩
  by_cases he : cap = 0#64 ∨ es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact ⟨hbr.1, himp _ _ hbr.2⟩
  · rw [ite_eq_right he] at hbr ⊢
    rcases hbr with ⟨NatAt, sl, kns, qnm, h1, h2, h3, h4, h5, h6, h7, h8, hres⟩
    refine ⟨NatAt, sl, kns, qnm, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
    cases hfs : lkEnvFindSlot sl kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64))
        cap.toNat with
    | none => rw [hfs] at hres; exact himp _ _ hres
    | some j => rw [hfs] at hres; intro m1 hm1
                exact lkCps_mono lkDecCoreSpec_mono (hres m1 hm1) fun _ _ h2' =>
                  lkCps_mono lkDecCoreSpec_mono h2' fun _ _ => himp _ _

theorem lk_env_erase_core_wp (Γ : Env)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkEnvEraseCoreSpec xs m Q X → Func.wp Γ lk_env_erase.body xs m Q X := by
  dsimp [lk_env_erase]; rintro ⟨rt, pool, env, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_env_erase_body; dsimp only [lkEnvEraseCoreSpec] at hspec
  by_cases hbad : env = 0#64 ∨ name = 0#64
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | rfl
    · sym => fsteps
    · by_cases he0 : env = 0#64; · subst he0; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hbad] at hspec; have ⟨he0, hn0⟩ := not_or.mp hbad; clear hbad
  rcases hspec with ⟨es, cap, len, tombs, qi, tl, ver, up, gen, R, hbr⟩
  by_cases hemp : cap = 0#64 ∨ es = 0#64
  · rw [ite_eq_left hemp] at hbr; rcases hbr with ⟨hm, hQ⟩
    unfold lkEnvFullMem lkEnvStructMem at hm
    rcases hemp with rfl | rfl
    · sym => fsteps
    · by_cases hc0 : cap = 0#64; · subst hc0; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hemp] at hbr; have ⟨hcap0, hes0⟩ := not_or.mp hemp; clear hemp
  rcases hbr with ⟨NatAt, slots, kns, qnm, hpow, hclt, hslen, hm, hC, hD, hQnm, hMeta, hRes⟩
  have hmUnf := hm; unfold lkEnvFullMem lkEnvStructMem at hmUnf
  sym => fsteps_nogrp; ftactic =>
    clear hmUnf he0 hn0
    apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
    refine lkNameMemAt_hash_w hQnm ?_
    let mask := cap - 1#64; let h0 := qnm.hash
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
        (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
        (fun s => s.1.toNat < cap.toNat ∧ s.2.toNat ≤ cap.toNat ∧
          lkEnvFindSlot slots kns h0 qnm mask s.1 (cap.toNat - s.2.toNat) =
            lkEnvFindSlot slots kns h0 qnm mask (h0 &&& mask) cap.toNat)
        (fun _ => Eq m) emp
        (fun _L hL => hL (h0 &&& mask, 0#64) m ⟨bv64_and_mask_lt hcap0 hpow, Nat.zero_le _, by simp⟩
          (by rw [sep_emp]))
        fun _L ⟨idx, step⟩ m1 ⟨hilt, hsle, hpr⟩ hm1 ih => ?_
      rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hilt hsle hpr ⊢
      by_cases hslt : step.toNat < cap.toNat
      · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
        have hrem : cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 := by omega
        have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hm32 : idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) := bv64_mul32_eq idx (by omega)
        have hsp := lkEnvSlots_split es slots idx.toNat (by omega)
        have hmSlot : ((slots[idx.toNat]'(by omega)).atPtr (es + idx * 32#64) ⋆
            lkEnvFullMem env es cap len tombs qi tl ver up gen ⋆
            (lkEnvSlots es (slots.take idx.toNat) ⋆
             lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
               (slots.drop (idx.toNat + 1)) ⋆ R)) m := by
          rw [hm32]; rw [hsp] at hm; framecalc using hm
        unfold LkEnvSlot.atPtr lkEnvFullMem lkEnvStructMem at hmSlot; clear hm hsp
        let curS := slots[idx.toNat]'(by omega)
        rw [hrem] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
        rw [List.getElem?_eq_getElem (by omega)] at hpr; dsimp only at hpr
        by_cases hst0 : (curS.state &&& 3#64) = 0#64
        · rw [ite_eq_left hst0] at hpr; rw [← hpr] at hRes; dsimp only at hRes
          clear ih; sym => fsteps
        rw [ite_eq_right hst0] at hpr
        by_cases hst1 : (curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0
        · rcases hst1 with ⟨hs1eq, hheq⟩
          obtain ⟨knm, hknSome, _, hKnAt⟩ := hMeta idx.toNat (by omega) hs1eq
          by_cases hptrEq : curS.name = name
          · have hnmEq : knm = qnm := hD knm qnm name (hptrEq ▸ hKnAt) hQnm
            subst hnmEq; rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
            simp only [List.getElem!_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
              Option.getD_some] at hRes
            by_cases hcl : (curS.state &&& 0x0000000100000000#64) ≠ 0#64
            · rw [ite_eq_left hcl] at hRes
              sym => fsteps; ftactic =>
                rename_i m2 hm2
                have hdec1 := hRes m2 (by
                  rw [lkEnvSlots_set es slots idx.toNat (by omega) LkEnvSlot.tomb]
                  unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr LkEnvSlot.tomb
                  rw [← hm32]; framecalc using hm2)
                refine wp_call_m hDec lkDecCoreSpec_mono hdec1 fun _ _ hdec2 => ?_
                refine wp_call_m hDec lkDecCoreSpec_mono hdec2 fun _ _ hq => ?_
                clear ih; sym => fsteps
            · rw [ite_eq_right hcl] at hRes
              have hcl0 : (curS.state &&& 0x0000000100000000#64) = 0#64 := Classical.not_not.mp hcl
              sym => fsteps; ftactic =>
                rename_i m2 hm2
                have hdec1 := hRes m2 (by
                  rw [lkEnvSlots_set es slots idx.toNat (by omega) LkEnvSlot.tomb]
                  unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr LkEnvSlot.tomb
                  rw [← hm32]; framecalc using hm2)
                refine wp_call_m hDec lkDecCoreSpec_mono hdec1 fun _ _ hdec2 => ?_
                refine wp_call_m hDec lkDecCoreSpec_mono hdec2 fun _ _ hq => ?_
                clear ih; sym => fsteps
          · sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkNameEqSpec]
              refine ⟨NatAt, knm, qnm, hC, hD, hKnAt, hQnm, ?_⟩
              by_cases hnmEq : (knm == qnm) = true
              · have hkeq := eq_of_beq hnmEq; subst hkeq; rw [ite_eq_left hnmEq]
                rw [ite_eq_left ⟨hs1eq, hheq, hknSome⟩] at hpr; rw [← hpr] at hRes
                simp only [List.getElem!_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by omega : idx.toNat < slots.length),
                  Option.getD_some] at hRes
                by_cases hcl : (curS.state &&& 0x0000000100000000#64) ≠ 0#64
                · rw [ite_eq_left hcl] at hRes
                  sym => fsteps; ftactic =>
                    rename_i m2 hm2
                    have hdec1 := hRes m2 (by
                      rw [lkEnvSlots_set es slots idx.toNat (by omega) LkEnvSlot.tomb]
                      unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr LkEnvSlot.tomb
                      rw [← hm32]; framecalc using hm2)
                    refine wp_call_m hDec lkDecCoreSpec_mono hdec1 fun _ _ hdec2 => ?_
                    refine wp_call_m hDec lkDecCoreSpec_mono hdec2 fun _ _ hq => ?_
                    clear ih; sym => fsteps
                · rw [ite_eq_right hcl] at hRes
                  have hcl0 : (curS.state &&& 0x0000000100000000#64) = 0#64 :=
                    Classical.not_not.mp hcl
                  sym => fsteps; ftactic =>
                    rename_i m2 hm2
                    have hdec1 := hRes m2 (by
                      rw [lkEnvSlots_set es slots idx.toNat (by omega) LkEnvSlot.tomb]
                      unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr LkEnvSlot.tomb
                      rw [← hm32]; framecalc using hm2)
                    refine wp_call_m hDec lkDecCoreSpec_mono hdec1 fun _ _ hdec2 => ?_
                    refine wp_call_m hDec lkDecCoreSpec_mono hdec2 fun _ _ hq => ?_
                    clear ih; sym => fsteps
              · rw [ite_eq_right hnmEq]
                have hneS : ¬ ((curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0 ∧
                    kns idx.toNat = some qnm) := by
                  rintro ⟨_, _, hs⟩; rw [hknSome] at hs
                  exact hnmEq (by rw [Option.some.inj hs]; simp)
                rw [ite_eq_right hneS] at hpr
                have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m
                  (by dsimp only; rw [hs1]; omega)
                  ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
                   by dsimp only; rw [hs1]; exact hpr⟩ (by rw [sep_emp])
                clear ih; sym => fsteps
        · have hneS : ¬ ((curS.state &&& 3#64) = 1#64 ∧ curS.hash = h0 ∧
              kns idx.toNat = some qnm) := fun ⟨a, b, _⟩ => hst1 ⟨a, b⟩
          rw [ite_eq_right hneS] at hpr
          have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m
            (by dsimp only; rw [hs1]; omega)
            ⟨bv64_and_mask_lt hcap0 hpow, by dsimp only; rw [hs1]; omega,
             by dsimp only; rw [hs1]; exact hpr⟩ (by rw [sep_emp])
          clear ih
          by_cases hs1eq : (curS.state &&& 3#64) = 1#64
          · have hhn : curS.hash ≠ h0 := fun hh => hst1 ⟨hs1eq, hh⟩; sym => fsteps
          · sym => fsteps
      · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
        have hz : cap.toNat - step.toNat = 0 := by omega
        rw [hz] at hpr; conv at hpr => lhs; unfold lkEnvFindSlot
        rw [← hpr] at hRes; dsimp only at hRes; clear ih; sym => fsteps

end

private theorem lkIndWpPart1_std3_bundle : True := by
  let _ := @lk_ind_objvec_destroy_wp
  let _ := @lk_ind_objvec_push_owned_wp
  let _ := @lk_ind_objvec_push_borrowed_wp
  let _ := @lk_ind_vec_to_list_wp
  let _ := @lk_ind_mk_nested_name_wp
  let _ := @lk_ind_mk_ind_fresh_name_wp
  let _ := @lk_ind_mk_nested_fresh_name_wp
  let _ := @lk_ind_mk_u_name_wp
  let _ := @lk_ind_mk_t_name_wp
  let _ := @lk_ind_mk_motive_name_wp
  let _ := @lk_ind_mk_ih_str_wp
  let _ := @lk_ind_get_app_args_wp
  let _ := @lk_ind_mk_app_n_wp
  let _ := @lk_ind_mk_app_borrowed_wp
  let _ := @ind_name_in_vec_wp
  let _ := @lk_ind_is_ind_occ_wp
  let _ := @lk_ind_get_rec_levels_wp
  let _ := @lk_ind_get_rec_lparams_wp
  let _ := @lk_ind_collect_cs_minors_wp
  let _ := @lk_ind_all_names_list_wp
  let _ := @lk_env_erase_core_wp
  trivial

#assert_std3 lkIndWpPart1_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
