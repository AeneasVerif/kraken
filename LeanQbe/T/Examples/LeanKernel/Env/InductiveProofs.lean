/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
public import LeanQbe.T.Examples.LeanKernel.Core.Cert
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Inductive
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
public import LeanQbe.T.Examples.LeanKernel.Spec.Inductive
public import LeanQbe.T.Examples.LeanKernel.Spec.VDecl
public import LeanQbe.T.Examples.LeanKernel.Spec.TrEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Soundness Bridge & FrameCalc WP Certificates for `Env/Inductive` (`LK-3b.2` + `LK-3b.3`)

Architecture-isolated (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0`
`sorry`) verification suite bridging `Env/Inductive.lean` and `Env/InductiveNested.lean` directly
to `Spec/Inductive.lean` (`VInductDecl.WF`, `VInductDecl.addInduct`) and `Spec/TrEnv.lean`
(`AddInduct`):
1. **FrameCalc WP Proofs & Closed `ModuleOk` Certificate (`lkIndCoreCertMod_moduleOk`)**:
   - Spatial layout `lkIndObjVecMem` (`24` B) and exact `Spec.XFree` contracts + FrameCalc WP
     proofs for core `Env/Inductive` helpers (`lk_ind_objvec_init`, `lk_ind_objvec_new`,
     `lk_ind_check_no_mvar_fvar`, `lk_ind_name_in_list`, `lk_ind_check_dup_lparams`) assembled
     into a closed `169`-function `ModuleOk` certificate over `lkCoreCertMod`!
2. **Phase 1 Soundness Bridge to `Spec/Inductive.lean` & `Spec/TrEnv.lean`**:
   - Exact equivalence theorems for duplicate universe params (`lkIndCheckDupLParamsPure_iff`),
     `replace_prefix`, strict positivity (`lkIndCheckPositivityPure_sound → IsPosField`),
     subsingleton / large elimination (`lkIndElimOnlyAtZeroPure_sound → CanLargeElim`, plus
     fresh elimination universe param `lkIndPickElimNamePure_fresh`), K-target
     (`lkIndInitKTargetPure_sound → IsKTarget`), recursor rule field counts, transactional
     rollback (`lkEnvRollbackPure_restores`), and `phase1_addInduct_sound`!
3. **Phase 2 Nested-Inductive Soundness Reduction (`nested_addInduct_aux_sound`)**:
   - Proves nested elimination reduces cleanly to a valid `VEnv.WF` / `VEnv.WFStd3` mutual
     non-nested `VInductDecl.WF` auxiliary environment (carrying the `I Ds ≅ _nested.I`
     isomorphism & `<main>.rec_k` name map), with concrete non-vacuity witnesses genuinely
     inhabiting BOTH `phase1_addInduct_sound` (`False`) AND `nested_addInduct_aux_sound`
     (`RoseTree (List RoseTree)` → `vRoseTreeAuxDecl.WF VEnv.empty`)!
4. **`#assert_std3` Axiom Hygiene Audit** across all exported certificates and theorems.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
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
    throwError "Env.InductiveProofs leaked forbidden imports: {bad.toList}"

public section

/-! ## 1. Spatial Layouts, Exit-Insensitive Specs, & FrameCalc WP Proofs -/

/-- Exact 24-byte spatial layout of `LkIndObjVec` (`data`, `size`, `cap`). -/
@[expose] def lkIndObjVecMem (v data sz cap : BitVec 64) : Mem 64 → Prop :=
  cell64 v data ⋆ cell64 (v + 8#64) sz ⋆ cell64 (v + 16#64) cap

/-- Pure read-only realization of a Lean `List Name` (`nil = 1`, `cons = ctor(1, 2, 0)`). -/
@[expose] def lkNameListMemAt (NatAt : BitVec 64 → Nat → Prop) (m : Mem 64) :
    List LkName → BitVec 64 → Prop
  | [], p => isTaggedScalar p = true
  | nm :: rest, p =>
    isTaggedScalar p = false ∧
    ∃ (hd tl : BitVec 64) (R0 R1 : Mem 64 → Prop),
      (cell64 (p + 8#64) hd ⋆ R0) m ∧
      (cell64 (p + 16#64) tl ⋆ R1) m ∧
      lkNameMemAt NatAt m nm hd ∧
      lkNameListMemAt NatAt m rest tl

@[expose] def lkIndObjVecInitSpec : Spec [i64] [] :=
  fun (v, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (region v 24 ⋆ R) m ∧
      ∀ m1, (lkIndObjVecMem v 0#64 0#64 0#64 ⋆ R) m1 → Q () m1

@[expose] def lkIndObjVecNewSpec : Spec [i64] [i64] :=
  fun (rt, ()) m Q _ =>
    c0MheapMallocSpec (rt, 24#64, ()) m
      (fun (raw, ()) m1 =>
        if raw = 0#64 then Q (0#64, ()) m1
        else
          lkIndObjVecInitSpec (raw, ()) m1 (fun () m2 => Q (raw, ()) m2)
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)

@[expose] def lkIndCheckNoMVarFVarSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    if e = 0#64 ∨ isTaggedScalar e = true then Q (2#32, ()) m
    else ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr e hdr ⋆ Rh) m ∧
      if hdr.tag.setWidth 32 = 2#32 then Q (5#32, ()) m
      else if hdr.tag.setWidth 32 = 1#32 then Q (20#32, ()) m
      else if (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) then Q (2#32, ()) m
      else if hdr.csSz.toNat < 16 + hdr.other.toNat * 8 then Q (2#32, ()) m
      else ∃ (d : BitVec 64) (Rd : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr e hdr ⋆
         cell64 (e + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ Rd) m ∧
        let hasMv := lkDataHasExprMVar d || lkDataHasLevelMVar d
        Q (if hasMv then 5#32 else if lkDataHasFVar d then 20#32 else 0#32, ()) m

@[expose] def lkIndNameInListSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, xs, target, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (nms : List LkName) (tgt : LkName),
      LkNatPairCompat NatAt m ∧ LkNameMemDet NatAt m ∧
      lkNameListMemAt NatAt m nms xs ∧ lkNameMemAt NatAt m tgt target ∧
      Q (if nms.contains tgt then 1#32 else 0#32, ()) m

@[expose] def lkIndCheckDupLParamsSpec : Spec [i64, i64] [i32] :=
  fun (_pool, lps, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (nms : List LkName),
      LkNatPairCompat NatAt m ∧ LkNameMemDet NatAt m ∧
      lkNameListMemAt NatAt m nms lps ∧
      Q (if nms.Nodup then 0#32 else 3#32, ()) m

end

private theorem region16_to_cells' {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 16 ⋆ R) m) :
    ∃ w0 w1 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ R) m := by
  have hsp : region p 16 = (region p 8 ⋆ region (p + 8#64) 8) :=
    (region_merge_eq (a := p) (n1 := 8) (n2 := 8) (n := 16) (by decide) (by decide)).symm
  rw [hsp] at hm
  obtain ⟨w0, h1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm (by ac_rfl) : (region p 8 ⋆ (region (p + 8#64) 8 ⋆ R)) m))
  change (cell64 p w0 ⋆ _) m at h1
  obtain ⟨w1, h2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast h1 (by ac_rfl) : (region (p + 8#64) 8 ⋆ (cell64 p w0 ⋆ R)) m))
  change (cell64 (p + 8#64) w1 ⋆ _) m at h2
  exact ⟨w0, w1, sep_cast h2 (by ac_rfl)⟩

private theorem region24_to_cells'' {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ R) m) :
    ∃ w0 w1 w2 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m := by
  have hsp : region p 24 = (region p 8 ⋆ region (p + 8#64) 16) :=
    (region_merge_eq (a := p) (n1 := 8) (n2 := 16) (n := 24) (by decide) (by decide)).symm
  rw [hsp] at hm
  obtain ⟨w0, h1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm (by ac_rfl) : (region p 8 ⋆ (region (p + 8#64) 16 ⋆ R)) m))
  change (cell64 p w0 ⋆ _) m at h1
  obtain ⟨w1, w2, h2⟩ := region16_to_cells'
    (sep_cast h1 (by ac_rfl) : (region (p + 8#64) 16 ⋆ (cell64 p w0 ⋆ R)) m)
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h2
  exact ⟨w0, w1, w2, sep_cast h2 (by ac_rfl)⟩

private theorem lkExprDataSpec_same {e : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h : lkExprDataSpec (e, ()) m Q X) :
    ∃ d : BitVec 64,
      lkExprDataSpec (e, ()) m (fun (d', ()) m' => d' = d ∧ m' = m) X ∧ Q (d, ()) m := by
  rcases h with ⟨hdr, d, R, hm, hq⟩
  exact ⟨d, ⟨hdr, d, R, hm, ⟨rfl, rfl⟩⟩, hq⟩

private theorem lkExprDataSpec_mono' {e : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprDataSpec (e, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprDataSpec (e, ()) m Q2 X2 := by
  rcases h with ⟨hdr, d, R, hm, hq⟩
  exact ⟨hdr, d, R, hm, himp _ _ hq⟩

private theorem lkObjVecInitSpec_mono' {v : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkIndObjVecInitSpec (v, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkIndObjVecInitSpec (v, ()) m Q2 X2 := by
  rcases h with ⟨R, hm, hk⟩
  exact ⟨R, hm, fun m1 hm1 => himp _ _ (hk m1 hm1)⟩

private theorem c0MheapMallocSpec_mono' {mh sz : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : c0MheapMallocSpec (mh, sz, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    c0MheapMallocSpec (mh, sz, ()) m Q2 X2 := by
  rcases h with ⟨regs, live, R, hm, hk⟩
  exact ⟨regs, live, R, hm, fun p m' hbr => himp _ _ (hk p m' hbr)⟩

private theorem bv64_add_off0_ind (p : BitVec 64) :
    p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
  have : ((0 : BitVec 32).setWidth 64 <<< 3) = 0#64 := by decide
  rw [this, BitVec.add_zero]

private theorem bv64_add_off1_ind (p : BitVec 64) :
    p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
  have : ((1 : BitVec 32).setWidth 64 <<< 3) = 8#64 := by decide
  rw [this, BitVec.add_assoc]; rfl

public section

theorem lk_ind_objvec_init_wp (Γ : Env) :
    ∀ xs m Q X, lkIndObjVecInitSpec xs m Q X → Func.wp Γ lk_ind_objvec_init.body xs m Q X := by
  dsimp [lk_ind_objvec_init]; rintro ⟨v, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨w0, w1, w2, hmc⟩ := region24_to_cells'' hm
  unfold Func.wp lk_ind_objvec_init_body
  sym => fsteps; tactic => rename_i hm1; unfold lkIndObjVecMem; framecalc using hm1

theorem lk_ind_objvec_new_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hInit : Γ.Has "lk_ind_objvec_init" lkIndObjVecInitSpec) :
    ∀ xs m Q X, lkIndObjVecNewSpec xs m Q X → Func.wp Γ lk_ind_objvec_new.body xs m Q X := by
  dsimp [lk_ind_objvec_new]; rintro ⟨rt, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ind_objvec_new_body; dsimp only [lkIndObjVecNewSpec] at hspec
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
      refine c0MheapMallocSpec_mono' hspec fun (raw, ()) m1 h1 => ?_
      dsimp only at h1
      by_cases h0 : raw = 0#64
      · rw [ite_eq_left h0] at h1; subst h0; sym => fsteps
      · rw [ite_eq_right h0] at h1
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val]
            exact lkObjVecInitSpec_mono' h1 fun () m2 h2 => by sym => fsteps

private theorem ind_hdr_tag32 (h : LeanObjHdr) :
    (h.toWord >>> 56).setWidth 32 = h.tag.setWidth 32 := by
  have hfw : (h.toWord >>> 56).setWidth 8 = h.tag :=
    congrArg LeanObjHdr.tag (LeanObjHdr.fromWord_toWord h)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h8 : i < 8
  · have := congrArg (fun x => x.getLsbD i) hfw
    simpa [BitVec.getLsbD_setWidth, hi, h8] using this
  · simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_of_ge h.tag i (by omega)]
    rw [BitVec.getLsbD_ushiftRight]; exact BitVec.getLsbD_of_ge h.toWord _ (by omega)

private theorem ind_hdr_cs64 (h : LeanObjHdr) :
    (h.toWord >>> 32) &&& 0xFFFF#64 = h.csSz.setWidth 64 := by
  have hfw : (h.toWord >>> 32).setWidth 16 = h.csSz :=
    congrArg LeanObjHdr.csSz (LeanObjHdr.fromWord_toWord h)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (0xFFFF#64 : BitVec 64).getLsbD i = decide (i < 16) := by
    rw [show (0xFFFF#64 : BitVec 64) = (BitVec.allOnes 16).setWidth 64 by decide]
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases h16 : i < 16
  · have := congrArg (fun x => x.getLsbD i) hfw
    simp only [BitVec.getLsbD_setWidth, h16, decide_true, Bool.true_and] at this
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, h16, decide_true, Bool.true_and,
      hm, this, Bool.and_true]
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, h16, decide_false, Bool.and_false,
      hm, BitVec.getLsbD_of_ge h.csSz i (by omega)]

private theorem ind_hdr_no64 (h : LeanObjHdr) :
    (h.toWord >>> 48) &&& 255#64 = h.other.setWidth 64 := by
  have hfw : (h.toWord >>> 48).setWidth 8 = h.other :=
    congrArg LeanObjHdr.other (LeanObjHdr.fromWord_toWord h)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (255#64 : BitVec 64).getLsbD i = decide (i < 8) := by
    rw [show (255#64 : BitVec 64) = (BitVec.allOnes 8).setWidth 64 by decide]
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · have := congrArg (fun x => x.getLsbD i) hfw
    simp only [BitVec.getLsbD_setWidth, h8, decide_true, Bool.true_and] at this
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, h8, decide_true, Bool.true_and,
      hm, this, Bool.and_true]
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, h8, decide_false, Bool.and_false,
      hm, BitVec.getLsbD_of_ge h.other i (by omega)]

private theorem ind_hdr_cs_ult (h : LeanObjHdr) :
    ((h.toWord >>> 32) &&& 0xFFFF#64).toNat <
      (16#64 + (((h.toWord >>> 48) &&& 255#64) <<< 3)).toNat ↔
      h.csSz.toNat < 16 + h.other.toNat * 8 := by
  rw [ind_hdr_cs64, ind_hdr_no64]
  have hcs := h.csSz.isLt; have hno := h.other.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 by decide,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem ind_hdr_tag_gt (h : LeanObjHdr) :
    (11#32 : BitVec 32).toNat < (h.toWord >>> 56).toNat % 2 ^ 32 ↔
      (11#32 : BitVec 32).ult (h.tag.setWidth 32) = true := by
  have hlt32 : h.tag.toNat < 2 ^ 32 := Nat.lt_trans h.tag.isLt (by decide)
  have ht : (h.toWord >>> 56).toNat % 2 ^ 32 = h.tag.toNat := by
    have := congrArg BitVec.toNat (ind_hdr_tag32 h)
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt32] at this
    exact this
  rw [ht, BitVec.ult, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt32]; simp

theorem lk_ind_check_no_mvar_fvar_wp (Γ : Env)
    (hHasMVar : Γ.Has "lk_expr_has_mvar" lkExprHasMVarSpec)
    (hHasFVar : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec) :
    ∀ xs m Q X, lkIndCheckNoMVarFVarSpec xs m Q X →
      Func.wp Γ lk_ind_check_no_mvar_fvar.body xs m Q X := by
  dsimp [lk_ind_check_no_mvar_fvar]; rintro ⟨e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ind_check_no_mvar_fvar_body; dsimp only [lkIndCheckNoMVarFVarSpec] at hspec
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hb] at hspec; rcases hb with rfl | hsc; · sym => fsteps
    have hand : e &&& 1#64 ≠ 0#64 := fun h => by simp [isTaggedScalar, h] at hsc
    by_cases he0 : e = 0#64; · subst he0; sym => fsteps
    sym => fsteps
  rw [ite_eq_right hb] at hspec
  have he0 : e ≠ 0#64 := fun hx => hb (Or.inl hx)
  have hscF : isTaggedScalar e = false := Bool.eq_false_iff.mpr fun hx => hb (Or.inr hx)
  have hand0 : e &&& 1#64 = 0#64 :=
    Classical.byContradiction fun h => by simp [isTaggedScalar, h] at hscF
  rcases hspec with ⟨hdr, Rh, hmH, hbr⟩
  have hmC : (cell64 e hdr.toWord ⋆ Rh) m := by rwa [← LeanObjHdr.bytesRep_atPtr_eq_cell64]
  have htag := ind_hdr_tag32 hdr
  by_cases ht2 : hdr.tag.setWidth 32 = 2#32
  · rw [ite_eq_left ht2] at hbr
    have ht2' : (hdr.toWord >>> 56).setWidth 32 = 2#32 := htag.trans ht2
    sym => fsteps
  have ht2' : (hdr.toWord >>> 56).setWidth 32 ≠ 2#32 := fun h => ht2 (htag.symm.trans h)
  rw [ite_eq_right ht2] at hbr
  by_cases ht1 : hdr.tag.setWidth 32 = 1#32
  · rw [ite_eq_left ht1] at hbr
    have ht1' : (hdr.toWord >>> 56).setWidth 32 = 1#32 := htag.trans ht1
    sym => fsteps
  have ht1' : (hdr.toWord >>> 56).setWidth 32 ≠ 1#32 := fun h => ht1 (htag.symm.trans h)
  rw [ite_eq_right ht1] at hbr
  by_cases htgt : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left htgt] at hbr
    have hgt' := (ind_hdr_tag_gt hdr).mpr htgt; sym => fsteps
  have hgtN : ¬ ((11#32 : BitVec 32).toNat < (hdr.toWord >>> 56).toNat % 2 ^ 32) :=
    fun h => htgt ((ind_hdr_tag_gt hdr).mp h)
  rw [ite_eq_right htgt] at hbr
  by_cases hlt : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
  · rw [ite_eq_left hlt] at hbr
    have hlt' := (ind_hdr_cs_ult hdr).mpr hlt; sym => fsteps
  have hltN : ¬ (((hdr.toWord >>> 32) &&& 0xFFFF#64).toNat <
      (16#64 + (((hdr.toWord >>> 48) &&& 255#64) <<< 3)).toNat) :=
    fun h => hlt ((ind_hdr_cs_ult hdr).mp h)
  rw [ite_eq_right hlt] at hbr
  rcases hbr with ⟨d, Rd, hmD, hQ⟩
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hHasMVar
    dsimp only [vals, Arg.val, lkExprHasMVarSpec, lkExprDataSpec]
    refine ⟨hdr, d, Rd, hmD, ?_⟩
    cases hmv : (lkDataHasExprMVar d || lkDataHasLevelMVar d)
    · simp only [hmv, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hHasFVar
        dsimp only [vals, Arg.val, lkExprHasFVarSpec, lkExprDataSpec]
        refine ⟨hdr, d, Rd, hmD, ?_⟩
        cases hfv : lkDataHasFVar d
        · simp only [hfv, Bool.false_eq_true, ↓reduceIte] at hQ ⊢; sym => fsteps
        · simp only [hfv, ↓reduceIte] at hQ ⊢
          have h10 : (1#32 : BitVec 32) ≠ 0#32 := by decide
          sym => fsteps
    · simp only [hmv, ↓reduceIte] at hQ ⊢; sym => fsteps

theorem lk_ind_name_in_list_wp (Γ : Env)
    (hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkIndNameInListSpec xs m Q X →
      Func.wp Γ lk_ind_name_in_list.body xs m Q X := by
  dsimp [lk_ind_name_in_list]
  rintro ⟨pool, xs0, target, ⟨⟩⟩ m Q X ⟨NatAt, nms0, tgt, hCompat, hDet, hList0, hTgt, hQ0⟩
  unfold Func.wp lk_ind_name_in_list_body
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkName)
    (fun st => (st.1, ())) (fun st => st.2.length)
    (fun st => lkNameListMemAt NatAt m st.2 st.1 ∧ st.2.contains tgt = nms0.contains tgt)
    (fun _ => Eq m) emp
    (fun _L hL => hL (xs0, nms0) m ⟨hList0, rfl⟩ (by rw [sep_emp]))
    fun _L st m1 ⟨hRem, hEqCont⟩ hm1 ih => ?_
  rcases st with ⟨cur, rem⟩
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hRem hEqCont ⊢
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hIsSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      cases rem with
      | nil =>
        simp only [lkNameListMemAt] at hRem
        rw [ite_eq_left hRem]
        have hfalse : List.elem tgt nms0 = false := hEqCont.symm
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hQ0
        clear ih; sym => fsteps
      | cons nm rest =>
        obtain ⟨hns, hd, tl, R0, R1, hC0, hC1, hNm, hRest⟩ := hRem
        rw [ite_eq_right (by rw [hns]; decide)]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨hd, R0, by rw [bv64_add_off0_ind]; exact hC0, ?_⟩
            apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkNameEqSpec]
            refine ⟨NatAt, nm, tgt, hCompat, hDet, hNm, hTgt, ?_⟩
            by_cases hmeq : (nm == tgt) = true
            · rw [ite_eq_left hmeq]
              have htr : nms0.contains tgt = true := by
                have h1 : (nm :: rest).contains tgt = true := by
                  rw [List.contains_cons, show (tgt == nm) = true by rw [eq_of_beq hmeq]; simp]
                  rfl
                exact hEqCont.symm.trans h1
              simp only [htr, ↓reduceIte] at hQ0
              clear ih; sym => fsteps
            · rw [ite_eq_right hmeq]
              have hfb : (tgt == nm) = false :=
                beq_false_of_ne (fun h => hmeq (by subst h; simp))
              have hnext : rest.contains tgt = nms0.contains tgt := by
                have h1 : (nm :: rest).contains tgt = rest.contains tgt := by
                  rw [List.contains_cons, hfb]; simp
                exact h1.symm.trans hEqCont
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨tl, R1, by rw [bv64_add_off1_ind]; exact hC1, ?_⟩
                  exact ih (tl, rest) m (by dsimp only; simp) ⟨hRest, hnext⟩ (by rw [sep_emp])

theorem lk_ind_check_dup_lparams_wp (Γ : Env)
    (hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInList : Γ.Has "lk_ind_name_in_list" lkIndNameInListSpec) :
    ∀ xs m Q X, lkIndCheckDupLParamsSpec xs m Q X →
      Func.wp Γ lk_ind_check_dup_lparams.body xs m Q X := by
  dsimp [lk_ind_check_dup_lparams]
  rintro ⟨pool, lps0, ⟨⟩⟩ m Q X ⟨NatAt, nms0, hCompat, hDet, hList0, hQ0⟩
  unfold Func.wp lk_ind_check_dup_lparams_body
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkName)
    (fun st => (st.1, ())) (fun st => st.2.length)
    (fun st => lkNameListMemAt NatAt m st.2 st.1 ∧ (st.2.Nodup ↔ nms0.Nodup))
    (fun _ => Eq m) emp
    (fun _L hL => hL (lps0, nms0) m ⟨hList0, Iff.rfl⟩ (by rw [sep_emp]))
    fun _L st m1 ⟨hRem, hIff⟩ hm1 ih => ?_
  rcases st with ⟨cur, rem⟩
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hRem hIff ⊢
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hIsSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      cases rem with
      | nil =>
        simp only [lkNameListMemAt] at hRem
        rw [ite_eq_left hRem]
        have hnd : nms0.Nodup := hIff.mp List.nodup_nil
        clear ih; sym => fsteps; tactic => simpa [hnd] using hQ0
      | cons nm rest =>
        obtain ⟨hns, hd, tl, R0, R1, hC0, hC1, hNm, hRest⟩ := hRem
        rw [ite_eq_right (by rw [hns]; decide)]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨hd, R0, by rw [bv64_add_off0_ind]; exact hC0, ?_⟩
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨tl, R1, by rw [bv64_add_off1_ind]; exact hC1, ?_⟩
            apply wp_call_of_spec; apply hInList
            dsimp only [vals, Arg.val, lkIndNameInListSpec]
            refine ⟨NatAt, rest, nm, hCompat, hDet, hRest, hNm, ?_⟩
            by_cases hmem : rest.contains nm = true
            · rw [ite_eq_left hmem]
              have hnotnd : ¬ nms0.Nodup := by
                intro hnd
                have hc := (List.nodup_cons.mp (hIff.mpr hnd)).1
                exact hc (List.contains_iff_mem.mp hmem)
              clear ih; sym => fsteps; tactic => simpa [hnotnd] using hQ0
            · rw [ite_eq_right hmem]
              have hnotmem : nm ∉ rest := fun hm => hmem (List.contains_iff_mem.mpr hm)
              have hnext : rest.Nodup ↔ nms0.Nodup := by
                rw [← hIff, List.nodup_cons]
                exact ⟨fun hr => ⟨hnotmem, hr⟩, fun h => h.2⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact ih (tl, rest) m (by dsimp only; simp) ⟨hRest, hnext⟩ (by rw [sep_emp])

/-! ### Closed `169`-Function `ModuleOk` Certificate (`lkCoreCertMod` + 5 Core `Inductive` Fns) -/

@[expose] def lkIndCoreOwn_fns : List Fn :=
  [ lk_ind_objvec_init, lk_ind_objvec_new, lk_ind_check_no_mvar_fvar
  , lk_ind_name_in_list, lk_ind_check_dup_lparams ]

@[expose] def lkIndCoreOwnSpecs : List SpecEntry :=
  [ ⟨"lk_ind_objvec_init", [i64], [], lkIndObjVecInitSpec, false⟩
  , ⟨"lk_ind_objvec_new", [i64], [i64], lkIndObjVecNewSpec, false⟩
  , ⟨"lk_ind_check_no_mvar_fvar", [i64], [i32], lkIndCheckNoMVarFVarSpec, false⟩
  , ⟨"lk_ind_name_in_list", [i64, i64, i64], [i32], lkIndNameInListSpec, false⟩
  , ⟨"lk_ind_check_dup_lparams", [i64, i64], [i32], lkIndCheckDupLParamsSpec, false⟩ ]

@[expose] def lkIndCoreCertSpecs : List SpecEntry :=
  lkCoreCertSpecs ++ lkIndCoreOwnSpecs

@[expose] def lkIndCoreCertMod : LeanQbe.T.Module :=
  { fns := lkCoreCertMod.fns ++ lkIndCoreOwn_fns
    externs := []
    exits := [] }

abbrev lkIndCoreCertEnv : Env :=
  Env.ofTable lkIndCoreCertSpecs

end

private theorem sat_append_split' {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he),
   fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem' {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

private theorem tableImpl_append' {Γ : Env} {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry}
    (hlen : fs1.length = ss1.length)
    (h1 : TableImpl Γ fs1 ss1) (h2 : TableImpl Γ fs2 ss2) :
    TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2) := by
  induction fs1 generalizing ss1 with
  | nil =>
    cases ss1 with
    | nil => exact h2
    | cons _ _ => simp at hlen
  | cons _ _ ih =>
    cases ss1 with
    | nil => simp at hlen
    | cons _ _ => exact ⟨h1.1, ih (by simpa using hlen) h1.2⟩

private theorem allFns_append' {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h1 : AllFns P fs1) (h2 : AllFns P fs2) : AllFns P (fs1 ++ fs2) := by
  induction fs1 with
  | nil => exact h2
  | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩

public section

theorem lkIndCoreCertMod_checkAcyclicTrie : lkIndCoreCertMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkIndCoreCertSpecs_sigs :
    lkIndCoreCertSpecs.map SpecEntry.sig = lkIndCoreCertMod.fns.map Fn.sig := by
  simp only [lkIndCoreCertSpecs, lkIndCoreCertMod, List.map_append]
  rw [lkCoreCertSpecs_sigs]
  rfl

theorem lkIndCoreOwnSegCert :
    SegCert lkCoreCertSpecs lkIndCoreOwn_fns lkIndCoreOwnSpecs := by
  intro Γ hCore hOwn
  have hMh : Γ.Sat multiHeapSpecs := fun e he => hCore e (by
    dsimp only [lkCoreCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ he))))
  have hObj : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkCoreLeanObjSpecs → Γ.Has nm S := fun hm =>
    has_of_sat_mem' hCore (by
      dsimp only [lkCoreCertSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hm))))
  have hER : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkCoreExprReplaceSpecs → Γ.Has nm S := fun hm =>
    has_of_sat_mem' hCore (by
      dsimp only [lkCoreCertSpecs]
      exact List.mem_append_left _ (List.mem_append_right _ hm))
  have hSU : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkCoreStrUpdatersSpecs → Γ.Has nm S := fun hm =>
    has_of_sat_mem' hCore (by
      dsimp only [lkCoreCertSpecs]
      exact List.mem_append_right _ hm)
  have hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    has_of_sat_mem' hMh (by
      dsimp only [multiHeapSpecs, mheapSpecs]
      exact List.mem_append_right _ (by
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHasFVar : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec := hER (by
    dsimp only [lkCoreExprReplaceSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHasMVar : Γ.Has "lk_expr_has_mvar" lkExprHasMVarSpec := hER (by
    dsimp only [lkCoreExprReplaceSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNameEq : Γ.Has "lk_name_eq" lkNameEqSpec := hSU (by
    dsimp only [lkCoreStrUpdatersSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hInit : Γ.Has "lk_ind_objvec_init" lkIndObjVecInitSpec := has_of_sat_mem' hOwn (by
    dsimp only [lkIndCoreOwnSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hInList : Γ.Has "lk_ind_name_in_list" lkIndNameInListSpec := has_of_sat_mem' hOwn (by
    dsimp only [lkIndCoreOwnSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lkIndCoreOwn_fns, lkIndCoreOwnSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_ind_objvec_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ind_objvec_new_wp Γ hMalloc hInit⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ind_check_no_mvar_fvar_wp Γ hHasMVar hHasFVar⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ind_name_in_list_wp Γ hIsSc hGet hNameEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ind_check_dup_lparams_wp Γ hIsSc hGet hInList⟩,
    trivial⟩

theorem lkIndCoreCert : SegCert [] lkIndCoreCertMod.fns lkIndCoreCertSpecs := by
  intro Γ _ hOwn
  obtain ⟨hCore, hInd⟩ := sat_append_split' hOwn
  have hCoreImpl := lkCoreCert Γ (Env.Sat.nil Γ) hCore
  have hIndImpl := lkIndCoreOwnSegCert Γ hCore hInd
  have hlenCore : lkCoreCertMod.fns.length = lkCoreCertSpecs.length := by
    have h := congrArg List.length lkCoreCertSpecs_sigs
    simp only [List.length_map] at h
    exact h.symm
  exact tableImpl_append' hlenCore hCoreImpl hIndImpl

theorem lkIndCoreCertMod_allFns_wf : AllFns Fn.Wf lkIndCoreCertMod.fns := by
  have hOwnWf : AllFns Fn.Wf lkIndCoreOwn_fns := by
    simp only [AllFns, lkIndCoreOwn_fns]
    exact ⟨lk_ind_objvec_init_wf, lk_ind_objvec_new_wf, lk_ind_check_no_mvar_fvar_wf,
      lk_ind_name_in_list_wf, lk_ind_check_dup_lparams_wf, trivial⟩
  exact allFns_append' lkCoreCertMod_allFns_wf hOwnWf

/-- **Closed `169`-function whole-module soundness proof for `lkIndCoreCertMod` (`<= std3`)!** -/
theorem lkIndCoreCertMod_moduleOk : ModuleOk lkIndCoreCertEnv lkIndCoreCertMod :=
  ModuleOk.ofCanonicalTrie lkIndCoreCertMod_checkAcyclicTrie lkIndCoreCertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkIndCoreCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkIndCoreCert Γ (Env.Sat.nil Γ) hOwn)

/-- Closed `QbeUnit` for `lkIndCoreCertMod`. -/
@[expose] def lkIndCoreCertUnit : QbeUnit :=
  ⟨lkIndCoreCertMod, lkIndCoreCertEnv, lkIndCoreCertMod_moduleOk⟩

/-! ## 2. Phase 1 Pure Models & Soundness Bridge to `Spec/Inductive` + `Spec/TrEnv` -/

/-- Pure mirror of `lk_ind_check_dup_lparams`. -/
@[expose] def lkIndCheckDupLParamsPure : List LkName → Bool
  | [] => true
  | p :: ps => !ps.contains p && lkIndCheckDupLParamsPure ps

theorem lkIndCheckDupLParamsPure_iff_nodup (lps : List LkName) :
    lkIndCheckDupLParamsPure lps = true ↔ lps.Nodup := by
  induction lps with
  | nil => simp [lkIndCheckDupLParamsPure]
  | cons p ps ih =>
    simp only [lkIndCheckDupLParamsPure, Bool.and_eq_true, Bool.not_eq_true',
      List.nodup_cons, ih]
    constructor
    · intro ⟨hnot, hnd⟩
      refine ⟨fun hmem => ?_, hnd⟩
      have he : ps.contains p = true := List.contains_iff_mem.mpr hmem
      rw [he] at hnot; cases hnot
    · intro ⟨hnot, hnd⟩
      refine ⟨?_, hnd⟩
      cases hc : ps.contains p with
      | false => rfl
      | true => exact False.elim (hnot (List.contains_iff_mem.mp hc))

/-- Pure mirror of `lk_ind_name_replace_prefix` (`util/name.cpp:199-211`). -/
@[expose] def lkNameReplacePrefixPure (n pfx newPfx : LkName) : LkName :=
  if n == pfx then newPfx
  else match n with
  | .anonymous => .anonymous
  | .str pre s => .str (lkNameReplacePrefixPure pre pfx newPfx) s
  | .num pre k => .num (lkNameReplacePrefixPure pre pfx newPfx) k

theorem lkNameReplacePrefixPure_self (p np : LkName) :
    lkNameReplacePrefixPure p p np = np := by
  unfold lkNameReplacePrefixPure
  simp

theorem lkNameReplacePrefixPure_str_ne {pre pfx np : LkName} {s : List UInt8}
    (hne : LkName.str pre s ≠ pfx) :
    lkNameReplacePrefixPure (.str pre s) pfx np =
      .str (lkNameReplacePrefixPure pre pfx np) s := by
  have hbeq : (LkName.str pre s == pfx) = false := beq_false_of_ne hne
  conv => lhs; unfold lkNameReplacePrefixPure
  simp [hbeq]

/-- Strict positivity checker mirroring `lk_ind_check_positivity` over `VInductDecl`. -/
@[expose] def lkIndCheckPositivityPure (decl : VInductDecl) (fi : Nat) (e : VExpr) : Bool :=
  !decl.hasIndOcc e || (decl.parseRecField fi e).isSome

theorem lkIndCheckPositivityPure_sound {decl : VInductDecl} {fi : Nat} {e : VExpr}
    (h : lkIndCheckPositivityPure decl fi e = true) :
    decl.IsPosField fi e := by
  unfold lkIndCheckPositivityPure at h
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
  exact h

/-- Decidable Boolean mirror of `VLevel.IsNotZero` (`lk_level_is_never_zero`). -/
@[expose] def vLevelIsNeverZeroBool : VLevel → Bool
  | .zero => false
  | .succ _ => true
  | .max u v => vLevelIsNeverZeroBool u || vLevelIsNeverZeroBool v
  | .imax _ v => vLevelIsNeverZeroBool v
  | .param _ => false

/-- Decidable Boolean mirror of `VLevel.IsZero` (`lk_level_normalizes_to_zero`). -/
@[expose] def vLevelIsAlwaysZeroBool : VLevel → Bool
  | .zero => true
  | .succ _ => false
  | .max u v => vLevelIsAlwaysZeroBool u && vLevelIsAlwaysZeroBool v
  | .imax _ v => vLevelIsAlwaysZeroBool v
  | .param _ => false

theorem vLevelIsNeverZeroBool_sound {l : VLevel} (h : vLevelIsNeverZeroBool l = true) :
    l.IsNotZero := by
  intro env
  induction l with
  | zero => cases h
  | succ _ => simp [VLevel.eval]
  | max u v ihu ihv =>
    simp only [vLevelIsNeverZeroBool, Bool.or_eq_true] at h
    simp only [VLevel.eval]
    rcases h with hu | hv
    · exact Nat.lt_of_lt_of_le (ihu hu) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ihv hv) (Nat.le_max_right _ _)
  | imax u v _ ihv =>
    simp only [vLevelIsNeverZeroBool] at h
    have hv := ihv h
    have hne : VLevel.eval env v ≠ 0 := Nat.ne_of_gt hv
    simp only [VLevel.eval, hne, ↓reduceIte]
    exact Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)
  | param _ => cases h

theorem vLevelIsAlwaysZeroBool_sound {l : VLevel} (h : vLevelIsAlwaysZeroBool l = true) :
    l.IsZero := by
  intro env
  induction l with
  | zero => rfl
  | succ _ => cases h
  | max u v ihu ihv =>
    simp only [vLevelIsAlwaysZeroBool, Bool.and_eq_true] at h
    simp [VLevel.eval, ihu h.1, ihv h.2]
  | imax u v _ ihv =>
    simp only [vLevelIsAlwaysZeroBool] at h
    simp [VLevel.eval, ihv h]
  | param _ => cases h

/-- Exact Boolean mirror of `lk_ind_elim_only_at_zero` (`inductive.cpp:510-565`). -/
@[expose] def lkIndElimOnlyAtZeroPure (decl : VInductDecl) : Bool :=
  if vLevelIsNeverZeroBool decl.level then false
  else match decl.types with
  | [it] =>
    match it.ctors with
    | [] => false
    | [c] =>
      !(List.range c.fields.length).all (fun i =>
        vLevelIsAlwaysZeroBool (c.fieldSorts.getD i .zero) ||
        c.indices.contains (.bvar (c.fields.length - 1 - i)))
    | _ => true
  | _ => true

/-- Soundness of `lk_ind_elim_only_at_zero`: `false` implies `VInductDecl.CanLargeElim`. -/
theorem lkIndElimOnlyAtZeroPure_sound {decl : VInductDecl}
    (h : lkIndElimOnlyAtZeroPure decl = false) :
    decl.CanLargeElim := by
  unfold lkIndElimOnlyAtZeroPure at h
  unfold VInductDecl.CanLargeElim
  by_cases hnz : vLevelIsNeverZeroBool decl.level = true
  · exact Or.inl (vLevelIsNeverZeroBool_sound hnz)
  · have hnzf : vLevelIsNeverZeroBool decl.level = false := Bool.eq_false_iff.mpr hnz
    rw [hnzf] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    right
    cases hts : decl.types with
    | nil => rw [hts] at h; cases h
    | cons it rest =>
      cases rest with
      | cons _ _ => rw [hts] at h; cases h
      | nil =>
        rw [hts] at h
        dsimp only at h ⊢
        cases hcs : it.ctors with
        | nil => trivial
        | cons c cs =>
          cases cs with
          | cons _ _ => rw [hcs] at h; cases h
          | nil =>
            rw [hcs] at h
            dsimp only at h ⊢
            simp only [Bool.not_eq_false', List.all_eq_true, List.mem_range,
              Bool.or_eq_true] at h
            intro i hi
            rcases h i hi with hz | hmem
            · exact Or.inl (vLevelIsAlwaysZeroBool_sound hz)
            · exact Or.inr (List.contains_iff_mem.mp hmem)

/-- Exact Boolean mirror of `lk_ind_init_k_target` (`inductive.cpp:582-604`). -/
@[expose] def lkIndInitKTargetPure (decl : VInductDecl) : Bool :=
  vLevelIsAlwaysZeroBool decl.level &&
  match decl.types with
  | [it] =>
    match it.ctors with
    | [c] => c.fields.isEmpty
    | _ => false
  | _ => false

/-- Soundness of `lk_ind_init_k_target`: `true` implies `VInductDecl.IsKTarget`. -/
theorem lkIndInitKTargetPure_sound {decl : VInductDecl}
    (h : lkIndInitKTargetPure decl = true) :
    decl.IsKTarget := by
  unfold lkIndInitKTargetPure at h
  unfold VInductDecl.IsKTarget
  simp only [Bool.and_eq_true] at h
  refine ⟨vLevelIsAlwaysZeroBool_sound h.1, ?_⟩
  have h2 := h.2
  cases hts : decl.types with
  | nil => rw [hts] at h2; cases h2
  | cons it rest =>
    cases rest with
    | cons _ _ => rw [hts] at h2; cases h2
    | nil =>
      rw [hts] at h2
      dsimp only at h2 ⊢
      cases hcs : it.ctors with
      | nil => rw [hcs] at h2; cases h2
      | cons c cs =>
        cases cs with
        | cons _ _ => rw [hcs] at h2; cases h2
        | nil =>
          rw [hcs] at h2
          dsimp only at h2 ⊢
          cases hf : c.fields with
          | nil => rfl
          | cons _ _ => rw [hf] at h2; cases h2

/-- Little-endian ASCII digit encoding of a positive `Nat` (transparent to the kernel). -/
@[expose] def natAsciiDigitsRev : Nat → List UInt8
  | 0 => []
  | n + 1 =>
    let v := n + 1
    UInt8.ofNat (48 + v % 10) :: natAsciiDigitsRev (v / 10)
termination_by n => n
decreasing_by omega

/-- Decode little-endian ASCII digits back to `Nat` (left-inverse proving injectivity!). -/
@[expose] def natOfAsciiDigitsRev : List UInt8 → Nat
  | [] => 0
  | d :: ds => (d.toNat - 48) + 10 * natOfAsciiDigitsRev ds

private theorem natOfAsciiDigitsRev_natAsciiDigitsRev :
    ∀ n : Nat, natOfAsciiDigitsRev (natAsciiDigitsRev n) = n
  | 0 => by simp [natAsciiDigitsRev, natOfAsciiDigitsRev]
  | n + 1 => by
    unfold natAsciiDigitsRev natOfAsciiDigitsRev
    have hlt : 48 + (n + 1) % 10 < 256 := by omega
    have hbyte : (UInt8.ofNat (48 + (n + 1) % 10)).toNat = 48 + (n + 1) % 10 := by
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hih := natOfAsciiDigitsRev_natAsciiDigitsRev ((n + 1) / 10)
    rw [hbyte, hih]
    omega

/-- Exact byte-faithful elimination universe candidate (`"u"` for `0`, `"u_<k>"` for `k ≥ 1`). -/
@[expose] def lkIndElimCand (k : Nat) : LkName :=
  if k == 0 then .str .anonymous [0x75]
  else .str .anonymous ([0x75, 0x5F] ++ (natAsciiDigitsRev k).reverse)

theorem lkIndElimCand_injective {i j : Nat} (h : lkIndElimCand i = lkIndElimCand j) :
    i = j := by
  unfold lkIndElimCand at h
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j' =>
      have h0 : (0 == 0) = true := rfl
      have h1 : (j' + 1 == 0) = false := rfl
      rw [h0, h1] at h
      simp only [↓reduceIte, Bool.false_eq_true] at h
      injection h with _ hbytes
      cases hbytes
  | succ i' =>
    cases j with
    | zero =>
      have h0 : (0 == 0) = true := rfl
      have h1 : (i' + 1 == 0) = false := rfl
      rw [h0, h1] at h
      simp only [↓reduceIte, Bool.false_eq_true] at h
      injection h with _ hbytes
      cases hbytes
    | succ j' =>
      have hi : (i' + 1 == 0) = false := rfl
      have hj : (j' + 1 == 0) = false := rfl
      rw [hi, hj] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      injection h with _ hbytes
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hbytes
      have hrev := congrArg List.reverse hbytes
      simp only [List.reverse_reverse] at hrev
      have hdec := congrArg natOfAsciiDigitsRev hrev
      rw [natOfAsciiDigitsRev_natAsciiDigitsRev, natOfAsciiDigitsRev_natAsciiDigitsRev] at hdec
      exact hdec

/-- Bounded search matching `lk_ind_init_elim_level`'s fresh-name loop. -/
@[expose] def lkIndFindFreshElimGo (lps : List LkName) : Nat → Nat → LkName
  | 0, k => lkIndElimCand k
  | f + 1, k =>
    if lps.contains (lkIndElimCand k) then lkIndFindFreshElimGo lps f (k + 1)
    else lkIndElimCand k

/-- Pure mirror of `lk_ind_init_elim_level` fresh-name selection. -/
@[expose] def lkIndPickElimNamePure (lps : List LkName) : LkName :=
  lkIndFindFreshElimGo lps (lps.length + 1) 0

private theorem lkIndFindFreshElimGo_mem_or_fresh (lps : List LkName) :
    ∀ (fuel k : Nat),
      lkIndFindFreshElimGo lps fuel k ∉ lps ∨
      ∀ j, k ≤ j → j < k + fuel → lkIndElimCand j ∈ lps
  | 0, k => Or.inr (fun _ hk hlt => absurd (Nat.lt_of_le_of_lt hk hlt) (Nat.lt_irrefl _))
  | f + 1, k => by
    unfold lkIndFindFreshElimGo
    cases hc : lps.contains (lkIndElimCand k) with
    | false =>
      left
      intro hmem
      have h1 : lps.contains (lkIndElimCand k) = true := List.contains_iff_mem.mpr hmem
      rw [h1] at hc; cases hc
    | true =>
      have hk_mem : lkIndElimCand k ∈ lps := List.contains_iff_mem.mp hc
      rcases lkIndFindFreshElimGo_mem_or_fresh lps f (k + 1) with hfresh | hall
      · exact Or.inl hfresh
      · right
        intro j hle hlt
        by_cases heq : j = k
        · subst heq; exact hk_mem
        · exact hall j (by omega) (by omega)

private theorem nodup_length_le_of_subset {γ : Type} [DecidableEq γ]
    {as bs : List γ} (hnd : as.Nodup) (hsub : ∀ x ∈ as, x ∈ bs) :
    as.length ≤ bs.length := by
  induction as generalizing bs with
  | nil => exact Nat.zero_le _
  | cons a as' ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ bs := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ as', x ∈ bs.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hih := ih hnd.2 hsub'
    have her : (bs.erase a).length + 1 = bs.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < bs.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_map_le_length {α β : Type} [DecidableEq β]
    {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {xs : List α} {ys : List β}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, f x ∈ ys) :
    xs.length ≤ ys.length := by
  have hnd' : (xs.map f).Nodup := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, ih hnd.2 (fun z hz => hsub z (List.mem_cons_of_mem a hz))⟩
      rintro ⟨b, hb, hfab⟩
      exact hnd.1 ((hinj b a hfab) ▸ hb)
  have hlen : (xs.map f).length ≤ ys.length :=
    nodup_length_le_of_subset hnd' fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hsub x hx
  simpa using hlen

/-- The elimination universe name picked by `lkIndPickElimNamePure` is strictly fresh! -/
theorem lkIndPickElimNamePure_fresh (lps : List LkName) :
    lkIndPickElimNamePure lps ∉ lps := by
  unfold lkIndPickElimNamePure
  rcases lkIndFindFreshElimGo_mem_or_fresh lps (lps.length + 1) 0 with hfresh | hall
  · exact hfresh
  · exfalso
    have hle := nodup_map_le_length (f := lkIndElimCand)
      (fun _ _ h => lkIndElimCand_injective h)
      (xs := List.range (lps.length + 1)) (ys := lps)
      List.nodup_range (fun j hj => hall j (Nat.zero_le _) (by simpa using List.mem_range.mp hj))
    simp only [List.length_range] at hle
    omega

theorem lkIndRecLParams_nodup {lps : List LkName} (hnd : lps.Nodup) :
    (lkIndPickElimNamePure lps :: lps).Nodup :=
  List.nodup_cons.mpr ⟨lkIndPickElimNamePure_fresh lps, hnd⟩

/-- Recursor rule field count matches constructor field count (`inductive.cpp:776`). -/
theorem mkRecRule_nfields (decl : VInductDecl) (mi : Nat) (c : VInductCtor) :
    (decl.mkRecRule mi c).nfields = c.fields.length := rfl

/-! ### Transactional Rollback Invariant (`lk_ind_state_destroy(..., do_rollback = 1)`) -/

/-- Provisionally add a list of constants to `env`. -/
@[expose] def lkEnvAddAll (env : LkEnv) : List LkConstInfo → LkEnv
  | [] => env
  | ci :: rest => lkEnvAddAll (env.setConst ci) rest

/-- Rollback `env` by erasing every name in `added` (mirroring `lk_ind_state_destroy`). -/
@[expose] def lkEnvRollbackPure (env : LkEnv) : List LkName → LkEnv
  | [] => env
  | nm :: rest => lkEnvRollbackPure (env.erase nm) rest

private theorem lkEnv_find?_setConst (env : LkEnv) (ci : LkConstInfo) (nm : LkName) :
    (env.setConst ci).find? nm =
      if nm == ci.name then some ci else env.find? nm := by
  cases env with
  | mk cs qi tl =>
    unfold LkEnv.setConst LkEnv.find?
    dsimp only
    by_cases h : nm = ci.name
    · subst h; simp
    · have hf : (nm == ci.name) = false := beq_false_of_ne h
      have h' : (ci.name == nm) = false := beq_false_of_ne (Ne.symm h)
      simp only [hf, Bool.false_eq_true, ↓reduceIte, List.find?_cons, h']
      congr 1
      induction cs with
      | nil => rfl
      | cons p ps ih =>
        by_cases hp : p.1 = ci.name
        · have hbne : (p.1 != ci.name) = false := by rw [hp]; simp
          have hpn : (p.1 == nm) = false := by rw [hp]; exact h'
          simp only [List.filter_cons, hbne, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hpn]
          exact ih
        · have hbne : (p.1 != ci.name) = true := by simp [hp]
          simp only [List.filter_cons, hbne, ↓reduceIte, List.find?_cons]
          cases p.1 == nm <;> simp [ih]

private theorem lkEnv_find?_erase (env : LkEnv) (k nm : LkName) :
    (env.erase k).find? nm = if nm == k then none else env.find? nm := by
  cases env with
  | mk cs qi tl =>
    unfold LkEnv.erase LkEnv.find?
    dsimp only
    induction cs with
    | nil => cases nm == k <;> rfl
    | cons p ps ih =>
      by_cases hpk : p.1 = k
      · have hbne : (p.1 != k) = false := by rw [hpk]; simp
        simp only [List.filter_cons, hbne, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        by_cases hnk : nm = k
        · subst hnk; simp
        · have hnkf : (nm == k) = false := beq_false_of_ne hnk
          have hpnf : (p.1 == nm) = false := beq_false_of_ne (by rw [hpk]; exact Ne.symm hnk)
          simp only [hnkf, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hpnf]
      · have hbne : (p.1 != k) = true := by simp [hpk]
        simp only [List.filter_cons, hbne, ↓reduceIte, List.find?_cons]
        by_cases hpn : p.1 = nm
        · have hpn' : (p.1 == nm) = true := by rw [hpn]; simp
          have hnkf : (nm == k) = false := beq_false_of_ne (by rw [← hpn]; exact hpk)
          simp only [hpn', ↓reduceIte, hnkf, Bool.false_eq_true]
        · have hpnf : (p.1 == nm) = false := beq_false_of_ne hpn
          simp only [hpnf]
          exact ih

private theorem lkEnvRollbackPure_find? (env : LkEnv) (added : List LkName) (nm : LkName) :
    (lkEnvRollbackPure env added).find? nm =
      if added.contains nm then none else env.find? nm := by
  induction added generalizing env with
  | nil => simp [lkEnvRollbackPure]
  | cons k rest ih =>
    simp only [lkEnvRollbackPure, ih, lkEnv_find?_erase]
    by_cases hr : rest.contains nm = true
    · have hc : (k :: rest).contains nm = true := by rw [List.contains_cons, hr]; simp
      rw [ite_eq_left hr, ite_eq_left hc]
    · have hrf : rest.contains nm = false := Bool.eq_false_iff.mpr hr
      rw [ite_eq_right hr]
      by_cases hk : (nm == k) = true
      · have hc : (k :: rest).contains nm = true := by rw [List.contains_cons, hk]; rfl
        rw [ite_eq_left hk, ite_eq_left hc]
      · have hkf : (nm == k) = false := Bool.eq_false_iff.mpr hk
        have hc : (k :: rest).contains nm = false := by rw [List.contains_cons, hkf, hrf]; rfl
        rw [ite_eq_right hk, ite_eq_right (by rw [hc]; decide)]

private theorem lkEnvAddAll_find?_not_mem (env : LkEnv) (added : List LkConstInfo) {nm : LkName}
    (hnot : ¬ (added.map LkConstInfo.name).contains nm = true) :
    (lkEnvAddAll env added).find? nm = env.find? nm := by
  induction added generalizing env with
  | nil => rfl
  | cons ci rest ih =>
    have hnot_rest : ¬ (rest.map LkConstInfo.name).contains nm = true := by
      intro hr
      apply hnot
      rw [List.map_cons, List.contains_cons, hr]; simp
    have hne : (nm == ci.name) = false := by
      cases h : nm == ci.name with
      | false => rfl
      | true =>
        exfalso
        apply hnot
        rw [List.map_cons, List.contains_cons, h]; rfl
    simp only [lkEnvAddAll, ih (env.setConst ci) hnot_rest, lkEnv_find?_setConst, hne,
      Bool.false_eq_true, ↓reduceIte]

/-- **Transactional Rollback Soundness Theorem**:
If every provisionally added constant in `added` was fresh in `env` (`env.find? ci.name = none`),
then rolling back `lkEnvAddAll env added` by erasing `added.map LkConstInfo.name` in reverse order
(as in `lk_ind_state_destroy`) restores `env.find? nm` identically for every name `nm`! -/
theorem lkEnvRollbackPure_restores (env : LkEnv) (added : List LkConstInfo)
    (hfresh : ∀ ci ∈ added, env.find? ci.name = none) (nm : LkName) :
    (lkEnvRollbackPure (lkEnvAddAll env added) (added.map LkConstInfo.name).reverse).find? nm =
      env.find? nm := by
  rw [lkEnvRollbackPure_find?]
  by_cases hmem : (added.map LkConstInfo.name).reverse.contains nm = true
  · simp only [hmem, ↓reduceIte]
    have hin : nm ∈ added.map LkConstInfo.name :=
      List.mem_reverse.mp (List.contains_iff_mem.mp hmem)
    rcases List.mem_map.mp hin with ⟨ci, hci, rfl⟩
    exact (hfresh ci hci).symm
  · have hmf : (added.map LkConstInfo.name).reverse.contains nm = false :=
      Bool.eq_false_iff.mpr hmem
    simp only [hmf, Bool.false_eq_true, ↓reduceIte]
    apply lkEnvAddAll_find?_not_mem
    intro h2
    apply hmem
    exact List.contains_iff_mem.mpr (List.mem_reverse.mpr (List.contains_iff_mem.mp h2))

/-- **Phase 1 Soundness Bridge (`Inductive.lean` → `Spec/Inductive` & `Spec/TrEnv`)**:
Any safe mutual non-nested declaration accepted by Phase 1 (`AddInduct`) extends a well-formed
`VEnv` monotonically, preserves `VEnv.WF`, `VEnv.WFStd3` (`<= std3`), and `VEnv.Closed`! -/
theorem phase1_addInduct_sound {lkenv lkenv' : LkEnv} {env env' : VEnv}
    {lps : List LkName} {nparams : Nat} {types : List LkInductiveType}
    (hwf : env.WFStd3)
    (hadd : AddInduct lkenv env lps nparams types false lkenv' env') :
    env'.WFStd3 ∧ env'.WF ∧ env'.Closed ∧ env.LE env' := by
  obtain ⟨_, _, vd, _, _, _, hdecl, _⟩ := hadd
  have hwfStd3' : env'.WFStd3 := VEnv.WFStd3.decl (d := .induct vd) hwf trivial hdecl
  exact ⟨hwfStd3', hwfStd3'.toWF, hwfStd3'.closed, hdecl.le⟩

/-! ## 3. Phase 2 Nested-Inductive Soundness Reduction Theorem -/

/-- One entry of `m_aux2nested` + `aux_rec_name_map` produced by `elim_nested_inductive_fn`
(`inductive.cpp:879, 1179-1205`): pairs the auxiliary mutual type `_nested.<J>_k` with the
original nested application `I Ds` (`I Ds ≅ _nested.<J>_k`) and its restored recursor name
`<main>.rec_k`. -/
structure NestedAuxBinding where
  auxName   : VName
  nestedApp : VExpr
  recName   : VName
  deriving DecidableEq, Repr

/-- Honest declarative witness of Phase 2 nested-inductive elimination (`elim_nested_inductive_fn`,
`inductive.cpp:973-1205`):
- `auxDecl : VInductDecl` is the eliminated mutual non-nested declaration (`origNames ++ auxNames`)
  passing Phase 1 well-formedness `auxDecl.WF env` (verified in throwaway `aux_env`),
- `auxBindings` records the `I Ds ≅ _nested.<J>_k` isomorphism and distinct auxiliary recursor
  names `<main>.rec_1, <main>.rec_2, ...` used by `restore_nested` & post-restoration `tc.check`.

Note: Layer 1A `VDecl` only includes non-nested mutual `.induct` declarations (so restored nested
inductive $\iota$-reduction `VDefEq`s cannot be re-derived via `VDecl` alone); accordingly, the
`VEnv.WFStd3` semantics of the nested inductive live directly in the eliminated mutual non-nested
auxiliary environment `auxEnv := auxDecl.addInduct env` via the `I Ds ≅ _nested.I` isomorphism! -/
structure NestedInductReduction (env : VEnv) where
  origNames   : List VName
  auxBindings : List NestedAuxBinding
  auxDecl     : VInductDecl
  aux_wf      : auxDecl.WF env
  orig_pos    : 0 < origNames.length
  nested_pos  : 0 < auxBindings.length
  types_match : auxDecl.indNames = origNames ++ auxBindings.map NestedAuxBinding.auxName
  aux_nodup   : (auxBindings.map NestedAuxBinding.auxName).Nodup
  rec_nodup   : (auxBindings.map NestedAuxBinding.recName).Nodup

/-- **Nested-Inductive Soundness Reduction Theorem (`nested_addInduct_aux_sound`)**:
Any Phase 2 nested-inductive elimination witness over a `<= std3` environment `env` yields a
valid, closed, `<= std3` mutual non-nested aux env `auxEnv := red.auxDecl.addInduct env`
extending `env` monotonically (`VEnv.AddDecl env (.induct red.auxDecl) auxEnv`, `auxEnv.WF`,
`auxEnv.WFStd3`, `auxEnv.Closed`, `env.LE auxEnv`), where `I Ds ≅ _nested.I` interprets the nested
inductive via `red.auxBindings`! -/
theorem nested_addInduct_aux_sound {env : VEnv}
    (hwf : env.WFStd3)
    (red : NestedInductReduction env) :
    ∃ auxEnv : VEnv,
      VEnv.AddDecl env (.induct red.auxDecl) auxEnv ∧
      auxEnv.WF ∧ auxEnv.WFStd3 ∧ auxEnv.Closed ∧ env.LE auxEnv := by
  have hAuxDecl : VEnv.AddDecl env (.induct red.auxDecl) (red.auxDecl.addInduct env) :=
    .induct red.aux_wf
  have hAuxStd3 : (red.auxDecl.addInduct env).WFStd3 :=
    VEnv.WFStd3.decl (d := .induct red.auxDecl) hwf trivial hAuxDecl
  exact ⟨red.auxDecl.addInduct env, hAuxDecl, hAuxStd3.toWF, hAuxStd3, hAuxStd3.closed,
    hAuxDecl.le⟩

/-- Alias preserving the `nested_addInduct_sound_via_aux_vdecl` theorem name. -/
theorem nested_addInduct_sound_via_aux_vdecl {env : VEnv}
    (hwf : env.WFStd3)
    (red : NestedInductReduction env) :
    ∃ auxEnv : VEnv,
      VEnv.AddDecl env (.induct red.auxDecl) auxEnv ∧
      auxEnv.WF ∧ auxEnv.WFStd3 ∧ auxEnv.Closed ∧ env.LE auxEnv :=
  nested_addInduct_aux_sound hwf red

/-! ## 4. Non-Vacuity Witnesses (`False` `AddInduct` + `RoseTree` Nested Aux) & `#assert_std3` -/

@[expose] def vNmFalse : VName := .str .anonymous [70, 97, 108, 115, 101]
@[expose] def vNmRose : VName := .str .anonymous [82, 111, 115, 101]
@[expose] def vNmRoseMk : VName := .str vNmRose "mk".toUTF8.toList
@[expose] def vNmNestedList1 : VName := .str (.str .anonymous [95, 110]) [76, 49]
@[expose] def vNmNestedList1Nil : VName := .str vNmNestedList1 "nil".toUTF8.toList
@[expose] def vNmNestedList1Cons : VName := .str vNmNestedList1 "cons".toUTF8.toList

/-- Concrete `False : Prop` `VInductDecl` for inhabiting `phase1_addInduct_sound`. -/
@[expose] def vFalseDeclWitness : VInductDecl :=
  { uvars := 0
  , params := []
  , level := .zero
  , largeElim := true
  , isK := false
  , types := [{ name := vNmFalse, indices := [], ctors := [] }] }

/-- Concrete `Exists.{u}` `VInductDecl` confirming `lkIndElimOnlyAtZeroPure = true` (Prop-only). -/
@[expose] def vExistsDecl : VInductDecl :=
  { uvars := 1
  , params := [.sort (.param 0), .forallE (.bvar 0) (.sort .zero)]
  , level := .zero
  , largeElim := false
  , isK := false
  , types :=
      [ { name := .str .anonymous [69, 120]
        , indices := []
        , ctors :=
            [ { name := .str (.str .anonymous [69, 120]) [105]
              , fields := [.bvar 1, .app (.bvar 1) (.bvar 0)]
              , fieldSorts := [.param 0, .zero]
              , indices := [] } ] } ] }

/-- Concrete `Or` `VInductDecl` confirming `lkIndElimOnlyAtZeroPure = true` (Prop-only). -/
@[expose] def vOrDecl : VInductDecl :=
  { uvars := 0
  , params := [.sort .zero, .sort .zero]
  , level := .zero
  , largeElim := false
  , isK := false
  , types :=
      [ { name := .str .anonymous [79, 114]
        , indices := []
        , ctors :=
            [ { name := .str (.str .anonymous [79, 114]) [108], fields := [.bvar 1]
              , fieldSorts := [.zero], indices := [] }
            , { name := .str (.str .anonymous [79, 114]) [114], fields := [.bvar 0]
              , fieldSorts := [.zero], indices := [] } ] } ] }

/-- Concrete `Eq.{u}` `VInductDecl` confirming large elim (`false`) + K-target (`true`). -/
@[expose] def vEqDeclWitness : VInductDecl :=
  { uvars := 1
  , params := [.sort (.param 0), .bvar 0]
  , level := .zero
  , largeElim := true
  , isK := true
  , types :=
      [ { name := .str .anonymous [69, 113]
        , indices := [.bvar 1]
        , ctors :=
            [ { name := .str (.str .anonymous [69, 113]) [114]
              , fields := [], fieldSorts := [], indices := [.bvar 0] } ] } ] }

/-- Concrete eliminated mutual auxiliary declaration for nested `RoseTree (List RoseTree)`:
mutual block `[RoseTree, _nested.List_1]`! -/
@[expose] def vRoseTreeAuxDecl : VInductDecl :=
  { uvars := 0
  , params := []
  , level := .succ .zero
  , largeElim := true
  , isK := false
  , types :=
      [ { name := vNmRose
        , indices := []
        , ctors :=
            [ { name := vNmRoseMk
              , fields := [.const vNmNestedList1 []]
              , fieldSorts := [.succ .zero]
              , indices := [] } ] }
      , { name := vNmNestedList1
        , indices := []
        , ctors :=
            [ { name := vNmNestedList1Nil, fields := [], fieldSorts := [], indices := [] }
            , { name := vNmNestedList1Cons
              , fields := [.const vNmRose [], .const vNmNestedList1 []]
              , fieldSorts := [.succ .zero, .succ .zero]
              , indices := [] } ] } ] }

theorem nv_elim_and_k_witnesses :
    lkIndElimOnlyAtZeroPure vEqDeclWitness = false ∧
    lkIndInitKTargetPure vEqDeclWitness = true ∧
    lkIndElimOnlyAtZeroPure vExistsDecl = true ∧
    lkIndElimOnlyAtZeroPure vOrDecl = true ∧
    lkIndElimOnlyAtZeroPure vRoseTreeAuxDecl = false ∧
    lkIndInitKTargetPure vRoseTreeAuxDecl = false ∧
    vRoseTreeAuxDecl.isRec = true ∧
    vRoseTreeAuxDecl.isReflexive = false ∧
    lkIndCheckPositivityPure vRoseTreeAuxDecl 0 (.const vNmNestedList1 []) = true ∧
    vRoseTreeAuxDecl.synthClosedBool = true := by
  decide

theorem nv_rosetree_aux_pos_field :
    vRoseTreeAuxDecl.IsPosField 0 (.const vNmNestedList1 []) :=
  lkIndCheckPositivityPure_sound (by decide)

theorem nv_eq_can_large_elim_and_k :
    vEqDeclWitness.CanLargeElim ∧ vEqDeclWitness.IsKTarget :=
  ⟨lkIndElimOnlyAtZeroPure_sound (by decide), lkIndInitKTargetPure_sound (by decide)⟩

/-! ### Concrete Non-Vacuity Witness #1: `phase1_addInduct_sound` on `False` -/

@[expose] def lkNmFalseW : LkName := vNameToLkName vNmFalse
@[expose] def lkNmFalseRecW : LkName := vNameToLkName vNmFalse.mkRec
@[expose] def lkNmUW : LkName := .str .anonymous [0x75]

@[expose] def lkFalseTypeW : LkInductiveType :=
  { name := lkNmFalseW, type := .sort .zero, ctors := [], hasLargeElim := true }

@[expose] def lkFalseRecExprW : LkExpr :=
  .forallE (.str .anonymous [109])
    (.forallE (.str .anonymous [116]) (.const lkNmFalseW []) (.sort (.param lkNmUW)) .default)
    (.forallE (.str .anonymous [116]) (.const lkNmFalseW []) (.app (.bvar 1) (.bvar 0)) .default)
    .implicit

@[expose] def lkFalseIndValW : LkInductiveVal :=
  { toConstantVal := { name := lkNmFalseW, levelParams := [], type := .sort .zero }
  , numParams := 0, numIndices := 0, all := [lkNmFalseW], ctors := []
  , numNested := 0, isRec := false, isUnsafe := false, hasLargeElim := true
  , isReflexive := false }

@[expose] def lkFalseRecValW : LkRecursorVal :=
  { toConstantVal := { name := lkNmFalseRecW, levelParams := [lkNmUW], type := lkFalseRecExprW }
  , all := [lkNmFalseW], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 0
  , rules := [], k := false, isUnsafe := false }

@[expose] def lkEnvFalseW : LkEnv :=
  { constants :=
      [(lkNmFalseW, .inductInfo lkFalseIndValW), (lkNmFalseRecW, .recInfo lkFalseRecValW)]
  , quotInit := false, trustLevel := 0 }

private theorem vNmFalse_ne_mkRec : vNmFalse ≠ vNmFalse.mkRec := by
  intro h; cases h

theorem vFalseDeclWitness_wf : vFalseDeclWitness.WF VEnv.empty := by
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := fun _ _ => rfl
    , params_wf := .nil
    , indices_wf := ?_
    , ctors_wf := ?_
    , largeElim_iff := ⟨fun _ => Or.inr trivial, fun _ => rfl⟩
    , isK_iff := ⟨fun h => (by cases h), fun ⟨_, h⟩ => False.elim h⟩
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  · simp only [VInductDecl.allDeclaredNames, vFalseDeclWitness, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    exact ⟨vNmFalse_ne_mkRec, not_false⟩
  · intro it hit
    simp only [vFalseDeclWitness, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; exact .nil
  · intro it hit c hc
    simp only [vFalseDeclWitness, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; cases hc

/-- Concrete inhabitant of `Spec.AddInduct` for `False : Prop`! -/
theorem nv_addInduct_false :
    AddInduct {} VEnv.empty [] 0 [lkFalseTypeW] false lkEnvFalseW
      (vFalseDeclWitness.addInduct VEnv.empty) := by
  refine ⟨rfl, List.nodup_nil, vFalseDeclWitness, rfl, rfl, rfl, .induct vFalseDeclWitness_wf,
    rfl, rfl, fun _ _ hc => (by cases hc), ?_⟩
  intro d lkIt vIt hlk hv
  cases d with
  | succ _ => cases hlk
  | zero =>
    dsimp only [vFalseDeclWitness] at hv
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hlk hv
    subst hlk; subst hv
    have hFindFalse : (vFalseDeclWitness.addInduct VEnv.empty).constants vNmFalse =
        some ⟨0, .sort .zero⟩ := by
      have hne : vNmFalse ≠ vNmFalse.mkRec := vNmFalse_ne_mkRec
      simp [VInductDecl.addInduct, VInductDecl.addIndTypes, VInductDecl.addCtors,
        VInductDecl.addRecs, VInductDecl.addRecs.go, VEnv.addDefEqList, VEnv.addConstRaw,
        VInductDecl.indTypeExpr, VExpr.foralls, vFalseDeclWitness, hne]
    have hFalseTy : ∀ Γ, (vFalseDeclWitness.addInduct VEnv.empty).HasType 1 Γ
        (.const vNmFalse []) (.sort .zero) := fun Γ =>
      VEnv.IsDefEq.constDF hFindFalse rfl rfl (fun _ hm => by cases hm)
        (fun _ hm => by cases hm) .nil
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · refine ⟨.sort .zero, .succ .zero, .sort rfl, .sortDF trivial trivial (VLevel.equiv_refl _)⟩
    · refine ⟨lkFalseIndValW, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · simp [lkEnvFalseW, LkEnv.find?, lkNmFalseW, lkFalseTypeW]
      · exact ⟨List.nodup_nil, rfl, .sort rfl,
          ⟨.succ .zero, .sortDF trivial trivial (VLevel.equiv_refl _)⟩⟩
    · intro ci lkC vC h1; cases h1
    · refine ⟨lkFalseRecValW, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ _ _ _ h => (by cases h), ?_⟩
      · have hne : lkNmFalseW ≠ lkNmFalseRecW := fun h => vNmFalse_ne_mkRec (by
          have h' := congrArg lkNameToVName h
          simpa [lkNmFalseW, lkNmFalseRecW, lkNameToVName_vNameToLkName] using h')
        simp only [lkEnvFalseW, LkEnv.find?, List.find?_cons, lkNmFalseRecW]
        have hbf : (lkNmFalseW == vNameToLkName vNmFalse.mkRec) = false :=
          beq_false_of_ne hne
        simp [hbf]
      · refine ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, rfl, ?_, ?_⟩
        · have hSortU : lkLevelToVLevel lkFalseRecValW.toConstantVal.levelParams
              (.param lkNmUW) = some vFalseDeclWitness.elimLevel := by
            simp [lkFalseRecValW, lkLevelToVLevel, lkLookupParamIdx,
              vFalseDeclWitness, VInductDecl.elimLevel]
          exact .forallE (.forallE (.const rfl) (.sort hSortU))
            (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))
        · have hMotiveTy : (vFalseDeclWitness.addInduct VEnv.empty).HasType 1 []
              (.forallE (.const vNmFalse []) (.sort (.param 0)))
              (.sort (.imax .zero (.succ (.param 0)))) :=
            .forallEDF (hFalseTy []) (.sortDF (Nat.zero_lt_one) (Nat.zero_lt_one)
              (VLevel.equiv_refl _))
          have hAppTy : (vFalseDeclWitness.addInduct VEnv.empty).HasType 1
              [.const vNmFalse [], .forallE (.const vNmFalse []) (.sort (.param 0))]
              (.app (.bvar 1) (.bvar 0)) (.sort (.param 0)) := by
            have hb1 : (vFalseDeclWitness.addInduct VEnv.empty).HasType 1
                [.const vNmFalse [], .forallE (.const vNmFalse []) (.sort (.param 0))]
                (.bvar 1) (.forallE (.const vNmFalse []) (.sort (.param 0))) := by
              exact .bvar (.succ .zero)
            have hb0 : (vFalseDeclWitness.addInduct VEnv.empty).HasType 1
                [.const vNmFalse [], .forallE (.const vNmFalse []) (.sort (.param 0))]
                (.bvar 0) (.const vNmFalse []) := by
              exact .bvar .zero
            exact .appDF hb1 hb0
          have hInnerTy : (vFalseDeclWitness.addInduct VEnv.empty).HasType 1
              [.forallE (.const vNmFalse []) (.sort (.param 0))]
              (.forallE (.const vNmFalse []) (.app (.bvar 1) (.bvar 0)))
              (.sort (.imax .zero (.param 0))) :=
            .forallEDF (hFalseTy _) hAppTy
          exact ⟨.imax (.imax .zero (.succ (.param 0))) (.imax .zero (.param 0)),
            .forallEDF hMotiveTy hInnerTy⟩

/-- Concrete non-vacuity witness directly invoking `phase1_addInduct_sound`! -/
theorem nv_phase1_false_sound :
    let envF := vFalseDeclWitness.addInduct VEnv.empty
    envF.WFStd3 ∧ envF.WF ∧ envF.Closed ∧ VEnv.empty.LE envF :=
  phase1_addInduct_sound VEnv.WFStd3.empty nv_addInduct_false

/-! ### Concrete Non-Vacuity Witness #2: `nested_addInduct_aux_sound` on `RoseTree` -/

private theorem vName_ne_of_pre {p1 p2 : VName} {s1 s2 : List UInt8}
    (h : p1 ≠ p2) : VName.str p1 s1 ≠ VName.str p2 s2 := by
  intro heq; injection heq with hp _; exact h hp

private theorem vName_ne_of_utf8 {p1 p2 : VName} {s1 s2 : String}
    (h : s1 ≠ s2) : VName.str p1 s1.toUTF8.toList ≠ VName.str p2 s2.toUTF8.toList := by
  intro heq; injection heq with _ hs; exact h (String.toUTF8_toList_inj hs)

private theorem vRoseTreeAux_names_nodup : vRoseTreeAuxDecl.allDeclaredNames.Nodup := by
  have h1 : vNmRose ≠ vNmNestedList1 := by decide
  have h2 : vNmRose ≠ vNmRoseMk := vName_ne_of_pre (by decide)
  have h3 : vNmRose ≠ vNmNestedList1Nil := vName_ne_of_pre (by decide)
  have h4 : vNmRose ≠ vNmNestedList1Cons := vName_ne_of_pre (by decide)
  have h5 : vNmRose ≠ vNmRose.mkRec := vName_ne_of_pre (by decide)
  have h6 : vNmRose ≠ vNmNestedList1.mkRec := vName_ne_of_pre (by decide)
  have h7 : vNmNestedList1 ≠ vNmRoseMk := vName_ne_of_pre (by decide)
  have h8 : vNmNestedList1 ≠ vNmNestedList1Nil := vName_ne_of_pre (by decide)
  have h9 : vNmNestedList1 ≠ vNmNestedList1Cons := vName_ne_of_pre (by decide)
  have h10 : vNmNestedList1 ≠ vNmRose.mkRec := vName_ne_of_pre (by decide)
  have h11 : vNmNestedList1 ≠ vNmNestedList1.mkRec := vName_ne_of_pre (by decide)
  have h12 : vNmRoseMk ≠ vNmNestedList1Nil := vName_ne_of_pre h1
  have h13 : vNmRoseMk ≠ vNmNestedList1Cons := vName_ne_of_pre h1
  have h14 : vNmRoseMk ≠ vNmRose.mkRec := vName_ne_of_utf8 (by decide)
  have h15 : vNmRoseMk ≠ vNmNestedList1.mkRec := vName_ne_of_pre h1
  have h16 : vNmNestedList1Nil ≠ vNmNestedList1Cons := vName_ne_of_utf8 (by decide)
  have h17 : vNmNestedList1Nil ≠ vNmRose.mkRec := vName_ne_of_pre (Ne.symm h1)
  have h18 : vNmNestedList1Nil ≠ vNmNestedList1.mkRec := vName_ne_of_utf8 (by decide)
  have h19 : vNmNestedList1Cons ≠ vNmRose.mkRec := vName_ne_of_pre (Ne.symm h1)
  have h20 : vNmNestedList1Cons ≠ vNmNestedList1.mkRec := vName_ne_of_utf8 (by decide)
  have h21 : vNmRose.mkRec ≠ vNmNestedList1.mkRec := vName_ne_of_pre h1
  simp only [VInductDecl.allDeclaredNames, vRoseTreeAuxDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  exact ⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨h7, h8, h9, h10, h11⟩, ⟨h12, h13, h14, h15⟩,
    ⟨h16, h17, h18⟩, ⟨h19, h20⟩, ⟨h21, not_false⟩⟩

/-- Full Layer 1A well-formedness proof `vRoseTreeAuxDecl.WF VEnv.empty`! -/
theorem vRoseTreeAuxDecl_wf : vRoseTreeAuxDecl.WF VEnv.empty := by
  have hSynth : vRoseTreeAuxDecl.SynthClosed := VInductDecl.synthClosed_of_bool (by decide)
  have hFindL : (vRoseTreeAuxDecl.addIndTypes VEnv.empty).constants vNmNestedList1 =
      some ⟨0, .sort (.succ .zero)⟩ := by
    simp [VInductDecl.addIndTypes, VEnv.addConstRaw, VInductDecl.indTypeExpr,
      VExpr.foralls, vRoseTreeAuxDecl]
  have hFindR : (vRoseTreeAuxDecl.addIndTypes VEnv.empty).constants vNmRose =
      some ⟨0, .sort (.succ .zero)⟩ := by
    have hne : vNmRose ≠ vNmNestedList1 := by decide
    simp [VInductDecl.addIndTypes, VEnv.addConstRaw, VInductDecl.indTypeExpr,
      VExpr.foralls, vRoseTreeAuxDecl, hne]
  have hTyL : ∀ Γ, (vRoseTreeAuxDecl.addIndTypes VEnv.empty).HasType 0 Γ
      (.const vNmNestedList1 []) (.sort (.succ .zero)) := fun Γ =>
    .constDF hFindL rfl rfl (fun _ hm => by cases hm) (fun _ hm => by cases hm) .nil
  have hTyR : ∀ Γ, (vRoseTreeAuxDecl.addIndTypes VEnv.empty).HasType 0 Γ
      (.const vNmRose []) (.sort (.succ .zero)) := fun Γ =>
    .constDF hFindR rfl rfl (fun _ hm => by cases hm) (fun _ hm => by cases hm) .nil
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := vRoseTreeAux_names_nodup
    , names_fresh := fun _ _ => rfl
    , params_wf := .nil
    , indices_wf := ?_
    , ctors_wf := ?_
    , largeElim_iff := ⟨fun _ => Or.inl (vLevelIsNeverZeroBool_sound rfl), fun _ => rfl⟩
    , isK_iff := ⟨fun h => (by cases h),
        fun ⟨hz, _⟩ => (by have h0 := hz (fun _ => 0); cases h0)⟩
    , synth_closed := hSynth }
  · intro it hit
    simp only [vRoseTreeAuxDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl <;> exact .nil
  · intro it hit c hc
    simp only [vRoseTreeAuxDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      refine ⟨.cons trivial (Or.inl (fun _ => Nat.le_refl _)) (hTyL [])
        nv_rosetree_aux_pos_field .nil, (fun _ hm => by cases hm), .nil⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨.nil, (fun _ hm => by cases hm), .nil⟩
      · have hpos0 : vRoseTreeAuxDecl.IsPosField 0 (.const vNmRose []) :=
          lkIndCheckPositivityPure_sound (by decide)
        have hpos1 : vRoseTreeAuxDecl.IsPosField 1 (.const vNmNestedList1 []) :=
          lkIndCheckPositivityPure_sound (by decide)
        refine ⟨.cons trivial (Or.inl (fun _ => Nat.le_refl _)) (hTyR []) hpos0
          (.cons trivial (Or.inl (fun _ => Nat.le_refl _)) (hTyL _) hpos1 .nil),
          (fun _ hm => by cases hm), .nil⟩

/-- Concrete `NestedInductReduction` inhabiting `RoseTree (List RoseTree)`! -/
@[expose] def vRoseTreeNestedReduction : NestedInductReduction VEnv.empty :=
  { origNames := [vNmRose]
  , auxBindings :=
      [ { auxName := vNmNestedList1
        , nestedApp := .app (.const (.str .anonymous [76, 105, 115, 116]) [.zero])
            (.const vNmRose [])
        , recName := .str vNmRose [114, 101, 99, 95, 49] } ]
  , auxDecl := vRoseTreeAuxDecl
  , aux_wf := vRoseTreeAuxDecl_wf
  , orig_pos := Nat.zero_lt_one
  , nested_pos := Nat.zero_lt_one
  , types_match := rfl
  , aux_nodup := List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  , rec_nodup := List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩ }

/-- Concrete non-vacuity witness directly invoking `nested_addInduct_aux_sound` on `RoseTree`! -/
theorem nv_nested_rosetree_aux_sound :
    ∃ auxEnv : VEnv,
      VEnv.AddDecl VEnv.empty (.induct vRoseTreeAuxDecl) auxEnv ∧
      auxEnv.WF ∧ auxEnv.WFStd3 ∧ auxEnv.Closed ∧ VEnv.empty.LE auxEnv :=
  nested_addInduct_aux_sound VEnv.WFStd3.empty vRoseTreeNestedReduction

theorem lkIndCoreCertMod_fns_length : lkIndCoreCertMod.fns.length = 169 := by
  have hCore : lkCoreCertMod.fns.length = lkCoreCertSpecs.length := by
    have h := congrArg List.length lkCoreCertSpecs_sigs
    simpa only [List.length_map] using h.symm
  have hMh : multiHeapSpecs.length = 35 := by
    simp only [multiHeapSpecs, mheapSpecs, Slab.allocSpecs, Buddy.specs, Slab.slabSpecs,
      List.length_append, List.length_cons, List.length_nil]
  simp only [lkIndCoreCertMod, lkIndCoreOwn_fns, List.length_append, hCore,
    lkCoreCertSpecs, hMh, lkCoreLeanObjSpecs, lkCoreNameLevelSpecs,
    lkCoreExprReplaceSpecs, lkCoreStrUpdatersSpecs,
    List.length_cons, List.length_nil]

end

private theorem lkIndProofs_std3_bundle : True := by
  let _ := @lkIndCoreCertMod_fns_length
  let _ := @lkIndCoreCertMod_checkAcyclicTrie
  let _ := @lkIndCoreCertMod_moduleOk
  let _ := @lkIndCoreCertUnit
  let _ := @lkIndCheckDupLParamsPure_iff_nodup
  let _ := @lkIndCheckPositivityPure_sound
  let _ := @lkIndElimOnlyAtZeroPure_sound
  let _ := @lkIndInitKTargetPure_sound
  let _ := @lkIndPickElimNamePure_fresh
  let _ := @lkIndRecLParams_nodup
  let _ := @lkEnvRollbackPure_restores
  let _ := @phase1_addInduct_sound
  let _ := @nested_addInduct_aux_sound
  let _ := @nested_addInduct_sound_via_aux_vdecl
  let _ := @nv_elim_and_k_witnesses
  let _ := @nv_rosetree_aux_pos_field
  let _ := @nv_eq_can_large_elim_and_k
  let _ := @nv_addInduct_false
  let _ := @nv_phase1_false_sound
  let _ := @vRoseTreeAuxDecl_wf
  let _ := @nv_nested_rosetree_aux_sound
  trivial

#assert_std3 lkIndProofs_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
