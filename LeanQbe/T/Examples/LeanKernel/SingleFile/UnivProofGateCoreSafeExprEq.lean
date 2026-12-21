/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeBase
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Proof-Gate Core Total Safety — `< 2^31` Read-Only Leaf Equality WPs
(`SingleFile/UnivProofGateCoreSafeExprEq`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) `< 2^31` total-safety WPs
and `sfCanonΓL1 lkSfRtLiveMod ro` lifters (`0` mocks, `0` `Env.override`) for `lk_lit_eq`,
`lk_level_eq` (ALL 6 ctors including `max`/`imax`), `lk_level_list_eq`, `lk_substring_raw_eq`,
and `lk_preresolved_list_eq`.
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeExprEq

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.HashMap Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsMpzBridge Runtime.ProofsContainers Runtime.ProofsHashMap
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Abstract Core.Spec Core.ProofsTwoZone
open Core.ProofsData Core.ProofsNameLevel Core.ProofsNameLevelCtors
open Core.ProofsCoreAlgCommon Core.ProofsCoreAlgLevel Core.ProofsCoreAlgLevel2
open Core.ProofsCoreAlgExprEq Core.ProofsCoreAlgExprEq2Base
open Env.Spec Env.ProofsUpstreamBase
open Kernel FullWpCanon FullWpEmbed FullWpBadHdr FullWpL1Env FullWpL1Env2 FullWpL1Check
open UnivArenaDriverWpBase UnivArenaDriverWpModeV
open UnivLeafQuotSafeBase UnivLeafQuotSafeEqv
open UnivProofGateCoreSafeBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivProofGateCoreSafeExprEq leaked arch imports: {arch.toList}"

private theorem list_sub_filt {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : xs.filter p = ys) : List.Sublist ys xs := by
  rw [← h]; exact List.filter_sublist

private theorem lkCore_sub_of_parts8_eq {m o mp nm lv ex hm eq : List Fn}
    (hM : List.Sublist m c0MultiHeapMod.fns)
    (hO : List.Sublist o lkObj_fns)
    (hMp : List.Sublist mp lkMpz_fns)
    (hN : List.Sublist nm lkName_fns)
    (hL : List.Sublist lv lkLevel_fns)
    (hE : List.Sublist ex lkExpr_fns)
    (hH : List.Sublist hm lkHashMap_fns)
    (hQ : List.Sublist eq lkExprEq_fns) :
    List.Sublist (m ++ o ++ mp ++ nm ++ lv ++ ex ++ hm ++ eq) lkCoreFullMod.fns := by
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
  have h1 := ((hM.trans (List.sublist_append_left _ lkMpzLimbPrims)).append hO).append hMp
  exact ((((((h1.append hN).append hL).append hE).append hH).append hQ).trans
    (List.sublist_append_left _ _)).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))

public section

attribute [local irreducible] sfCanonΓL1

/-! ## 1. Read-Only Memory Lifting Helpers (`(F ⋆ Eq mR) m`) -/

/-- Lift `UpNatAt` across `(F ⋆ Eq mR) m`. -/
theorem upNatAt_lift_m_pg {F : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64} {n : Nat}
    (hF : (F ⋆ Eq mR) m) (h : UpNatAt mR p n) : UpNatAt m p n := by
  unfold UpNatAt at h ⊢
  by_cases hs : n ≤ lkMaxSmallNat
  · rw [ite_eq_left hs] at h ⊢; exact h
  · rw [ite_eq_right hs] at h ⊢
    rcases h with ⟨h0, hns, limbs, mpD, hpos, hlt, htop, hval,
      ⟨Fs, hs'⟩, ⟨Fd, hd⟩, hls⟩
    exact ⟨h0, hns, limbs, mpD, hpos, hlt, htop, hval,
      ⟨Fs ⋆ F, sep_eq_lift hs' hF⟩, ⟨Fd ⋆ F, sep_eq_lift hd hF⟩,
      fun i hi => let ⟨Fl, hl⟩ := hls i hi; ⟨Fl ⋆ F, sep_eq_lift hl hF⟩⟩

/-- Lift `lkStringMemAt` across `(F ⋆ Eq mR) m`. -/
theorem lkStringMemAt_lift_m_pg {F : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} (hF : (F ⋆ Eq mR) m) (h : lkStringMemAt p bs mR) :
    lkStringMemAt p bs m :=
  let ⟨hl, R, hm⟩ := h; ⟨hl, R ⋆ F, sep_eq_lift hm hF⟩

/-- Lift `UpNameAt` across `(F ⋆ Eq mR) m`. -/
theorem upNameAt_lift_m_pg {F : Mem 64 → Prop} {mR m : Mem 64} (hF : (F ⋆ Eq mR) m) :
    ∀ {p : BitVec 64} {nm : LkName}, UpNameAt mR p nm → UpNameAt m p nm
  | _, .anonymous, h => h
  | _, .str _ _, ⟨h0, hns, ⟨hdr, ht, Fh, hh⟩, pp, sp, ⟨Fp, hp⟩, ⟨Fs, hs⟩, ⟨Fd, hd⟩, hpre, hstr⟩ =>
    ⟨h0, hns, ⟨hdr, ht, Fh ⋆ F, sep_eq_lift hh hF⟩, pp, sp,
      ⟨Fp ⋆ F, sep_eq_lift hp hF⟩, ⟨Fs ⋆ F, sep_eq_lift hs hF⟩, ⟨Fd ⋆ F, sep_eq_lift hd hF⟩,
      upNameAt_lift_m_pg hF hpre, lkStringMemAt_lift_m_pg hF hstr⟩
  | _, .num _ _, ⟨h0, hns, ⟨hdr, ht, Fh, hh⟩, pp, np, ⟨Fp, hp⟩, ⟨Fn, hn⟩, ⟨Fd, hd⟩, hpre, hnat⟩ =>
    ⟨h0, hns, ⟨hdr, ht, Fh ⋆ F, sep_eq_lift hh hF⟩, pp, np,
      ⟨Fp ⋆ F, sep_eq_lift hp hF⟩, ⟨Fn ⋆ F, sep_eq_lift hn hF⟩, ⟨Fd ⋆ F, sep_eq_lift hd hF⟩,
      upNameAt_lift_m_pg hF hpre, upNatAt_lift_m_pg hF hnat⟩

/-- Lift `UpLitAt` across `(F ⋆ Eq mR) m`. -/
theorem upLitAt_lift_m_pg {F : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64} {l : LkLiteral}
    (hF : (F ⋆ Eq mR) m) (h : UpLitAt mR p l) : UpLitAt m p l := by
  cases l with
  | natVal _ =>
    rcases h with ⟨hdr, np, R, hns, ht, hm, hn⟩
    exact ⟨hdr, np, R ⋆ F, hns, ht, sep_eq_lift hm hF, upNatAt_lift_m_pg hF hn⟩
  | strVal _ =>
    rcases h with ⟨hdr, sp, R, hns, ht, hm, hs⟩
    exact ⟨hdr, sp, R ⋆ F, hns, ht, sep_eq_lift hm hF, lkStringMemAt_lift_m_pg hF hs⟩

/-- Lift `UpIntAt` across `(F ⋆ Eq mR) m`. -/
theorem upIntAt_lift_m_pg {F : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64} {z : Int}
    (hF : (F ⋆ Eq mR) m) (h : UpIntAt mR p z) : UpIntAt m p z := by
  rcases h with hsc | ⟨ms, ls, h1, h2, md, R, hm⟩
  · exact Or.inl hsc
  · exact Or.inr ⟨ms, ls, h1, h2, md, R ⋆ F, sep_eq_lift hm hF⟩

/-- Lift `UpSubstringRawAt` across `(F ⋆ Eq mR) m`. -/
theorem upSubstringRawAt_lift_m_pg {F : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {ss : LkSubstringRaw} (hF : (F ⋆ Eq mR) m) (h : UpSubstringRawAt mR p ss) :
    UpSubstringRawAt m p ss :=
  let ⟨sp, bp, ep, R, hm, hs⟩ := h
  ⟨sp, bp, ep, R ⋆ F, sep_eq_lift hm hF, lkStringMemAt_lift_m_pg hF hs⟩

/-- Lift `lkListMemAt` across `(F ⋆ Eq mR) m`. -/
theorem lkListMemAt_lift_m_pg {α : Type} {E1 E2 : BitVec 64 → α → Prop}
    {F : Mem 64 → Prop} {mR m : Mem 64} (hF : (F ⋆ Eq mR) m)
    (hE : ∀ q x, E1 q x → E2 q x) :
    ∀ {xs : List α} {p : BitVec 64}, lkListMemAt E1 mR xs p → lkListMemAt E2 m xs p
  | [], _, h => h
  | _ :: _, _, ⟨hns, hdr, hp, tp, R, ht, hm, hx, hxs⟩ =>
    ⟨hns, hdr, hp, tp, R ⋆ F, ht, sep_eq_lift hm hF, hE hp _ hx, lkListMemAt_lift_m_pg hF hE hxs⟩

/-- Lift `UpPreresolvedAt` across `(F ⋆ Eq mR) m`. -/
theorem upPreresolvedAt_lift_m_pg {F : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {pr : LkSyntaxPreresolved} (hF : (F ⋆ Eq mR) m) (h : UpPreresolvedAt mR p pr) :
    UpPreresolvedAt m p pr := by
  cases pr with
  | «namespace» _ =>
    rcases h with ⟨hdr, np, R, hns, ht, hm, hn⟩
    exact ⟨hdr, np, R ⋆ F, hns, ht, sep_eq_lift hm hF, upNameAt_lift_m_pg hF hn⟩
  | decl _ _ =>
    rcases h with ⟨hdr, np, fp, R, hns, ht, hm, hn, hfs⟩
    exact ⟨hdr, np, fp, R ⋆ F, hns, ht, sep_eq_lift hm hF, upNameAt_lift_m_pg hF hn,
      lkListMemAt_lift_m_pg hF (fun _ _ hs => lkStringMemAt_lift_m_pg hF hs) hfs⟩

/-! ## 2. `< 2^31` Total-Safety `lk_lit_eq` -/

/-- `< 2^31` read-only total-safety spec for `lk_lit_eq`. -/
@[expose] def lkLitEqRoSafeSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ la lb : LkLiteral, UpLitAt m a la ∧ UpLitAt m b lb ∧ ∀ r : BitVec 32, Q (r, ()) m

/-- Total-safety WP for compiled `lk_lit_eq` over `< 2^31` `UpLitAt`. -/
theorem lk_lit_eq_roSafe_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStrEq : Γ.Has "lk_string_eq" lkStringEqSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqRoSpec) :
    ∀ xs m Q X, lkLitEqRoSafeSpec xs m Q X → Func.wp Γ lk_lit_eq.body xs m Q X := by
  dsimp [lk_lit_eq]; rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨la, lb, ha, hb, hQ⟩
  unfold Func.wp lk_lit_eq_body
  by_cases hab : a = b
  · subst hab; have hq := hQ 1#32; sym => fsteps; tactic => exact hq
  · have hadd0 : ∀ o : BitVec 64, o + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = o + 8#64 :=
      fun o => by change o + 8#64 + 0#64 = o + 8#64; rw [BitVec.add_zero]
    cases la with
    | natVal na =>
      rcases ha with ⟨hdrA, npA, RA, hnsA, htA, hmA, hna⟩
      cases lb with
      | natVal nb =>
        rcases hb with ⟨hdrB, npB, RB, hnsB, htB, hmB, hnb⟩
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by simp [hnsA])]
          refine ⟨hdrA, cell64 (a + 8#64) npA ⋆ RA, by framecalc using hmA, ?_⟩; rw [htA]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
            rw [ite_eq_right (by simp [hnsB])]
            refine ⟨hdrB, cell64 (b + 8#64) npB ⋆ RB, by framecalc using hmB, ?_⟩; rw [htB]
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                (fun v m' => m' = m) (fun _ _ _ hm' => hm' ▸ hQ _) fun J hJ => ?_
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨npA, LeanObjHdr.bytesRep.atPtr a hdrA ⋆ RA,
                by rw [hadd0]; framecalc using hmA, ?_⟩
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨npB, LeanObjHdr.bytesRep.atPtr b hdrB ⋆ RB,
                by rw [hadd0]; framecalc using hmB, ?_⟩
              apply wp_call_of_spec; apply hNatBeq; dsimp only [vals, Arg.val, lkNatBeqRoSpec]
              by_cases hnp : npA = npB
              · rw [ite_eq_left hnp]; have hj := hJ 1#32 m rfl; sym => fsteps; tactic => exact hj
              · rw [ite_eq_right hnp]; refine ⟨na, nb, hna, hnb, ?_⟩
                by_cases hne : na = nb
                · rw [ite_eq_left hne]; have hj := hJ 1#32 m rfl; sym => fsteps; tactic => exact hj
                · rw [ite_eq_right hne]; have hj := hJ 0#32 m rfl; sym => fsteps; tactic => exact hj
      | strVal _ =>
        rcases hb with ⟨hdrB, spB, RB, hnsB, htB, hmB, _⟩
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by simp [hnsA])]
          refine ⟨hdrA, cell64 (a + 8#64) npA ⋆ RA, by framecalc using hmA, ?_⟩; rw [htA]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
            rw [ite_eq_right (by simp [hnsB])]
            refine ⟨hdrB, cell64 (b + 8#64) spB ⋆ RB, by framecalc using hmB, ?_⟩; rw [htB]
            have hq := hQ 0#32; sym => fsteps; tactic => exact hq
    | strVal sa =>
      rcases ha with ⟨hdrA, spA, RA, hnsA, htA, hmA, hsa⟩
      cases lb with
      | natVal _ =>
        rcases hb with ⟨hdrB, npB, RB, hnsB, htB, hmB, _⟩
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by simp [hnsA])]
          refine ⟨hdrA, cell64 (a + 8#64) spA ⋆ RA, by framecalc using hmA, ?_⟩; rw [htA]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
            rw [ite_eq_right (by simp [hnsB])]
            refine ⟨hdrB, cell64 (b + 8#64) npB ⋆ RB, by framecalc using hmB, ?_⟩; rw [htB]
            have hq := hQ 0#32; sym => fsteps; tactic => exact hq
      | strVal sb =>
        rcases hb with ⟨hdrB, spB, RB, hnsB, htB, hmB, hsb⟩
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by simp [hnsA])]
          refine ⟨hdrA, cell64 (a + 8#64) spA ⋆ RA, by framecalc using hmA, ?_⟩; rw [htA]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
            rw [ite_eq_right (by simp [hnsB])]
            refine ⟨hdrB, cell64 (b + 8#64) spB ⋆ RB, by framecalc using hmB, ?_⟩; rw [htB]
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨spA, LeanObjHdr.bytesRep.atPtr a hdrA ⋆ RA,
                by rw [hadd0]; framecalc using hmA, ?_⟩
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨spB, LeanObjHdr.bytesRep.atPtr b hdrB ⋆ RB,
                by rw [hadd0]; framecalc using hmB, ?_⟩
              apply wp_call_of_spec; apply hStrEq; dsimp only [vals, Arg.val, lkStringEqSpec]
              by_cases hsp : spA = spB
              · rw [ite_eq_left hsp]; exact hQ 1#32
              · rw [ite_eq_right hsp]; exact ⟨sa, sb, hsa, hsb, hQ _⟩

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkLitEqRoSafeSpec` for compiled `lk_lit_eq`. -/
theorem sfCanonΓL1_has_lit_eq_roSafe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lit_eq" lkLitEqRoSafeSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hMp : List.Sublist [lk_nat_beq] lkMpz_fns := list_sub_filt (·.name == "lk_nat_beq") rfl
  have hN : List.Sublist [lk_string_eq] lkName_fns := list_sub_filt (·.name == "lk_string_eq") rfl
  have hE : List.Sublist [lk_lit_eq] lkExpr_fns := list_sub_filt (·.name == "lk_lit_eq") rfl
  have hCore : List.Sublist ([lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_string_eq] ++ [lk_lit_eq])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts8_eq (List.nil_sublist _) hO hMp hN (List.nil_sublist _) hE
      (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_string_eq])
    (f := lk_lit_eq) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_lit_eq_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_lit_eq_roSafe_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (sfCanonΓL1_has_string_eq ro hnd)
      (sfCanonΓL1_has_nat_beq_ro ro hnd) xs m Q _ hs)

/-! ## 3. `< 2^31` Total-Safety `lk_substring_raw_eq` & `lk_preresolved_list_eq` -/

/-- `< 2^31` read-only total-safety spec for `lk_substring_raw_eq` (supports both scalar and
non-scalar positions `bp`/`ep`). -/
@[expose] def lkSubstringRawEqRoSafeSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    ∃ sa sb : LkSubstringRaw,
      UpSubstringRawAt m a sa ∧ UpSubstringRawAt m b sb ∧ ∀ r : BitVec 32, Q (r, ()) m

/-- Total-safety WP for compiled `lk_substring_raw_eq` over `UpSubstringRawAt`. -/
theorem lk_substring_raw_eq_roSafe_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hRep : Γ.Has "lk_substring_repair_pos" lkSubstringRepairPosSpec)
    (hAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec) :
    ∀ xs m Q X, lkSubstringRawEqRoSafeSpec xs m Q X →
      Func.wp Γ lk_substring_raw_eq.body xs m Q X := by
  dsimp [lk_substring_raw_eq]; rintro ⟨a, b, ⟨⟩⟩ m Q X ⟨sa, sb, ha, hb, hQ⟩
  unfold Func.wp lk_substring_raw_eq_body
  by_cases hab : a = b
  · subst hab; have hq := hQ 1#32; sym => fsteps; tactic => exact hq
  · rcases ha with ⟨spa, bpa, epa, Fa, hmA, hSa⟩
    rcases hb with ⟨spb, bpb, epb, Fb, hmB, hSb⟩
    have ha0 : ∀ o : BitVec 64, o + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = o + 8#64 :=
      fun o => by change o + 8#64 + 0#64 = o + 8#64; rw [BitVec.add_zero]
    have ha1 : ∀ o : BitVec 64, o + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = o + 16#64 :=
      fun o => by rw [BitVec.add_assoc]; rfl
    have ha2 : ∀ o : BitVec 64, o + 8#64 + ((2 : BitVec 32).setWidth 64 <<< 3) = o + 24#64 :=
      fun o => by rw [BitVec.add_assoc]; rfl
    have hrepLe : ∀ (bs : List UInt8) (pos : Nat), lkSubstringRepairPos bs pos ≤ bs.length := by
      intro bs pos; unfold lkSubstringRepairPos; split <;> (try split) <;> omega
    generalize hbaDef : (if isTaggedScalar bpa then lkSubstringRepairPos sa.str (lkUnbox bpa).toNat
      else sa.str.length) = baN
    generalize heaDef : (if isTaggedScalar epa then lkSubstringRepairPos sa.str (lkUnbox epa).toNat
      else sa.str.length) = eaN
    generalize hbbDef : (if isTaggedScalar bpb then lkSubstringRepairPos sb.str (lkUnbox bpb).toNat
      else sb.str.length) = bbN
    generalize hebDef : (if isTaggedScalar epb then lkSubstringRepairPos sb.str (lkUnbox epb).toNat
      else sb.str.length) = ebN
    have hbaLe : baN ≤ sa.str.length := by
      rw [← hbaDef]; split <;> first | exact hrepLe _ _ | exact Nat.le_refl _
    have heaLe : eaN ≤ sa.str.length := by
      rw [← heaDef]; split <;> first | exact hrepLe _ _ | exact Nat.le_refl _
    have hbbLe : bbN ≤ sb.str.length := by
      rw [← hbbDef]; split <;> first | exact hrepLe _ _ | exact Nat.le_refl _
    have hebLe : ebN ≤ sb.str.length := by
      rw [← hebDef]; split <;> first | exact hrepLe _ _ | exact Nat.le_refl _
    have hlaLt : sa.str.length < 2 ^ 64 := by have := hSa.1; omega
    have hlbLt : sb.str.length < 2 ^ 64 := by have := hSb.1; omega
    have hbaBv : (BitVec.ofNat 64 baN).toNat = baN := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have heaBv : (BitVec.ofNat 64 eaN).toNat = eaN := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hbbBv : (BitVec.ofNat 64 bbN).toNat = bbN := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hebBv : (BitVec.ofNat 64 ebN).toNat = ebN := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have repStep : ∀ {sp bp : BitVec 64} {bs : List UInt8} {n : Nat}
        {k : Tup Val [i64] → Expr Val Cont [i32]},
        (if isTaggedScalar bp then lkSubstringRepairPos bs (lkUnbox bp).toNat else bs.length) = n →
        lkStringMemAt sp bs m →
        wp Γ Q X (k (BitVec.ofNat 64 n, ())) m →
        wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "lk_substring_repair_pos"
          (Arg.var sp, Arg.var bp, ()) k) m := by
      intro sp bp bs n k hdef hS hk
      apply wp_call_of_spec; apply hRep; dsimp only [vals, Arg.val, lkSubstringRepairPosSpec]
      refine ⟨bs, hS, fun hns => by simp [hns] at hdef; rw [hdef]; exact hk,
        fun hsc => by simp [hsc] at hdef; rw [hdef]; exact hk⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨spa, _, by rw [ha0]; framecalc using hmA, ?_⟩
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨bpa, _, by rw [ha1]; framecalc using hmA, ?_⟩
      refine repStep hbaDef hSa ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨epa, _, by rw [ha2]; framecalc using hmA, ?_⟩
      refine repStep heaDef hSa ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨spb, _, by rw [ha0]; framecalc using hmB, ?_⟩
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨bpb, _, by rw [ha1]; framecalc using hmB, ?_⟩
      refine repStep hbbDef hSb ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨epb, _, by rw [ha2]; framecalc using hmB, ?_⟩
      refine repStep hebDef hSb ?_
      refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
        (fun v m1 => m = m1 ∧ v = BitVec.ofNat 64 (eaN - baN)) ?_ ?_
      · rintro _J1 la _ ⟨rfl, rfl⟩
        refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
          (fun v m1 => m = m1 ∧ v = BitVec.ofNat 64 (ebN - bbN)) ?_ ?_
        · rintro _J2 lb _ ⟨rfl, rfl⟩
          by_cases hlen : eaN - baN = ebN - bbN
          · rw [hlen]
            sym => fsteps_nogrp; ftactic =>
              refine wp_while_record (ts := [i64]) (α := Nat)
                (fun k => (BitVec.ofNat 64 k, ())) (fun k => (ebN - bbN) - k)
                (fun k => k ≤ ebN - bbN) (fun _ => Eq m) emp
                (fun _L hL => hL 0 m (Nat.zero_le _) (by rw [sep_emp]))
                fun _L k m1 hk hm1 ih => ?_
              rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get]
              have hkLt : k < 2 ^ 64 := by omega
              have hult : (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 (ebN - bbN)) =
                  decide (k < ebN - bbN) := by
                unfold BitVec.ult
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt,
                  Nat.mod_eq_of_lt (by omega : ebN - bbN < 2 ^ 64)]
              by_cases hlt : k < ebN - bbN
              · have hltT : (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 (ebN - bbN)) = true := by
                  rw [hult]; exact decide_eq_true hlt
                have haddA : BitVec.ofNat 64 baN + BitVec.ofNat 64 k =
                    BitVec.ofNat 64 (baN + k) := by
                  apply BitVec.eq_of_toNat_eq
                  simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : baN < 2 ^ 64),
                    Nat.mod_eq_of_lt hkLt, Nat.mod_eq_of_lt (by omega : baN + k < 2 ^ 64)]
                have haddB : BitVec.ofNat 64 bbN + BitVec.ofNat 64 k =
                    BitVec.ofNat 64 (bbN + k) := by
                  apply BitVec.eq_of_toNat_eq
                  simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : bbN < 2 ^ 64),
                    Nat.mod_eq_of_lt hkLt, Nat.mod_eq_of_lt (by omega : bbN + k < 2 ^ 64)]
                have hinc : BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) := by
                  apply BitVec.eq_of_toNat_eq
                  simp [BitVec.toNat_add, Nat.mod_eq_of_lt hkLt,
                    Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]
                have hbaK : baN + k < sa.str.length := by omega
                have hbbK : bbN + k < sb.str.length := by omega
                rcases hSa with ⟨_, Ra, hma⟩; rcases hSb with ⟨_, Rb, hmb⟩
                obtain ⟨Ra', hca⟩ := bytes_get_cell hbaK (by omega) (m := m)
                  (F := cell64 (spa + 8#64) (BitVec.ofNat 64 (sa.str.length + 1)) ⋆ Ra)
                  (by framecalc using hma)
                obtain ⟨Rb', hcb⟩ := bytes_get_cell hbbK (by omega) (m := m)
                  (F := cell64 (spb + 8#64) (BitVec.ofNat 64 (sb.str.length + 1)) ⋆ Rb)
                  (by framecalc using hmb)
                refine FC.Head.head_wp_cmp_ult rfl rfl (eq2_cmp_t hltT ?_)
                refine FC.Head.head_wp_add rfl rfl ?_; dsimp only [Arg.val]; rw [haddA]
                apply wp_call_of_spec; apply hAt; dsimp only [vals, Arg.val, lkStringByteAtSpec]
                refine ⟨sa.str[baN + k].toBitVec, Ra', hca, ?_⟩
                refine FC.Head.head_wp_add rfl rfl ?_; dsimp only [Arg.val]; rw [haddB]
                apply wp_call_of_spec; apply hAt; dsimp only [vals, Arg.val, lkStringByteAtSpec]
                refine ⟨sb.str[bbN + k].toBitVec, Rb', hcb, ?_⟩
                by_cases hbe : sa.str[baN + k].toBitVec.setWidth 32 =
                    sb.str[bbN + k].toBitVec.setWidth 32
                · rw [hbe]
                  refine FC.Head.head_wp_cmp_ne rfl rfl (eq2_cmp_f (by simp) ?_)
                  refine FC.Head.head_wp_add rfl rfl ?_; dsimp only [Arg.val]; rw [hinc]
                  exact ih (k + 1) m (by omega) (by omega) (by rw [sep_emp])
                · exact FC.Head.head_wp_cmp_ne rfl rfl (eq2_cmp_t (bne_iff_ne.mpr hbe) (hQ 0#32))
              · have hltF : (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 (ebN - bbN)) = false := by
                  rw [hult]; exact decide_eq_false hlt
                exact FC.Head.head_wp_cmp_ult rfl rfl (eq2_cmp_f hltF (hQ 1#32))
          · have hne : BitVec.ofNat 64 (eaN - baN) ≠ BitVec.ofNat 64 (ebN - bbN) := fun h => by
              have ht := congrArg BitVec.toNat h
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
              exact hlen ht
            have hq := hQ 0#32; sym => fsteps; tactic => exact hq
        · intro J2 hJ2
          by_cases hgt : bbN < ebN
          · have hult : (BitVec.ofNat 64 bbN).ult (BitVec.ofNat 64 ebN) = true := by
              unfold BitVec.ult; rw [hbbBv, hebBv]; exact decide_eq_true hgt
            have hsub : BitVec.ofNat 64 ebN - BitVec.ofNat 64 bbN =
                BitVec.ofNat 64 (ebN - bbN) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hbbBv, hebBv]; omega),
                hbbBv, hebBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact FC.Head.head_wp_cmp_ugt rfl rfl (eq2_cmp_t hult
              (FC.Head.head_wp_sub rfl rfl
                (by dsimp only [Arg.val]; rw [hsub]; exact hJ2 _ m ⟨rfl, rfl⟩)))
          · have hult : (BitVec.ofNat 64 bbN).ult (BitVec.ofNat 64 ebN) = false := by
              unfold BitVec.ult; rw [hbbBv, hebBv]; exact decide_eq_false hgt
            have hz : ebN - bbN = 0 := by omega
            exact FC.Head.head_wp_cmp_ugt rfl rfl (eq2_cmp_f hult
              (hJ2 0#64 m ⟨rfl, by rw [hz]⟩))
      · intro J1 hJ1
        by_cases hgt : baN < eaN
        · have hult : (BitVec.ofNat 64 baN).ult (BitVec.ofNat 64 eaN) = true := by
            unfold BitVec.ult; rw [hbaBv, heaBv]; exact decide_eq_true hgt
          have hsub : BitVec.ofNat 64 eaN - BitVec.ofNat 64 baN =
              BitVec.ofNat 64 (eaN - baN) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hbaBv, heaBv]; omega),
              hbaBv, heaBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          exact FC.Head.head_wp_cmp_ugt rfl rfl (eq2_cmp_t hult
            (FC.Head.head_wp_sub rfl rfl
              (by dsimp only [Arg.val]; rw [hsub]; exact hJ1 _ m ⟨rfl, rfl⟩)))
        · have hult : (BitVec.ofNat 64 baN).ult (BitVec.ofNat 64 eaN) = false := by
            unfold BitVec.ult; rw [hbaBv, heaBv]; exact decide_eq_false hgt
          have hz : eaN - baN = 0 := by omega
          exact FC.Head.head_wp_cmp_ugt rfl rfl (eq2_cmp_f hult
            (hJ1 0#64 m ⟨rfl, by rw [hz]⟩))

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkSubstringRawEqRoSafeSpec` for compiled
`lk_substring_raw_eq`. -/
theorem sfCanonΓL1_has_substring_raw_eq_roSafe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_substring_raw_eq" lkSubstringRawEqRoSafeSpec := by
  have hO : List.Sublist [lk_ctor_get, lk_string_byte_at] lkObj_fns :=
    list_sub_filt (fun f => f.name == "lk_ctor_get" || f.name == "lk_string_byte_at") rfl
  have hQ : List.Sublist [lk_substring_repair_pos, lk_substring_raw_eq] lkExprEq_fns :=
    list_sub_filt (fun f =>
      f.name == "lk_substring_repair_pos" || f.name == "lk_substring_raw_eq") rfl
  have hCore : List.Sublist
      ([lk_ctor_get, lk_string_byte_at, lk_substring_repair_pos] ++ [lk_substring_raw_eq])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_ctor_get, lk_string_byte_at, lk_substring_repair_pos])
    (f := lk_substring_raw_eq) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl)
    lk_substring_raw_eq_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_substring_raw_eq_roSafe_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
      (sfCanonΓL1_has_substring_repair_pos ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_string_byte_at ro hnd) xs m Q _ hs)

/-- `< 2^31` read-only total-safety spec for `lk_preresolved_list_eq`. -/
@[expose] def lkPreresolvedListEqRoSafeSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ la lb : List LkSyntaxPreresolved,
      lkListMemAt (fun q pr => UpPreresolvedAt m q pr) m la a ∧
      lkListMemAt (fun q pr => UpPreresolvedAt m q pr) m lb b ∧
      ∀ r : BitVec 32, Q (r, ()) m

/-- Total-safety WP for compiled `lk_preresolved_list_eq` over `< 2^31` `UpPreresolvedAt`. -/
theorem lk_preresolved_list_eq_roSafe_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hSLEq : Γ.Has "lk_string_list_eq" lkStringListEqSpec) :
    ∀ xs m Q X, lkPreresolvedListEqRoSafeSpec xs m Q X →
      Func.wp Γ lk_preresolved_list_eq.body xs m Q X := by
  dsimp [lk_preresolved_list_eq]; rintro ⟨pool, a0, b0, ⟨⟩⟩ m Q X ⟨la0, lb0, ha0, hb0, hQ0⟩
  unfold Func.wp lk_preresolved_list_eq_body
  have ha0' : ∀ o : BitVec 64, o + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = o + 8#64 :=
    fun o => by change o + 8#64 + 0#64 = o + 8#64; rw [BitVec.add_zero]
  have ha1' : ∀ o : BitVec 64, o + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = o + 16#64 :=
    fun o => by rw [BitVec.add_assoc]; rfl
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List LkSyntaxPreresolved × List LkSyntaxPreresolved)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.1.length)
    (fun s => lkListMemAt (fun q pr => UpPreresolvedAt m q pr) m s.2.2.1 s.1 ∧
      lkListMemAt (fun q pr => UpPreresolvedAt m q pr) m s.2.2.2 s.2.1) (fun _ => Eq m) emp
    (fun _L hL => hL (a0, b0, la0, lb0) m ⟨ha0, hb0⟩ (by rw [sep_emp]))
    fun _L ⟨a, b, la, lb⟩ m1 ⟨ha, hb⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at ha hb ⊢
  simp only [Blocks.get_here, wp_let_cmp_eq, wp_jnz, wp_ret, liftCmp, cast_eq,
    evalBits_eq_beq, beq_iff_eq, beq_eq_false_iff_ne, vals, Arg.val]
  refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
  by_cases hptr : a = b
  · subst hptr; clear ih; exact ⟨fun _ => hQ0 1#32, fun h => absurd rfl h⟩
  · refine ⟨fun h => absurd h hptr, fun _ => ?_⟩
    refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
      (fun v m' => m = m' ∧ v = if la.isEmpty then 1#32 else 0#32) ?_ ?_
    · rintro _J1 sa _ ⟨rfl, rfl⟩
      refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
        (fun v m' => m = m' ∧ v = if lb.isEmpty then 1#32 else 0#32) ?_ ?_
      · rintro _J2 sb _ ⟨rfl, rfl⟩
        cases la with
        | nil => cases lb with
          | nil => exact absurd (ha.trans hb.symm) hptr
          | cons _ _ =>
            have hq := hQ0 0#32; simp only [List.isEmpty_nil, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte]; sym => fsteps; tactic => exact hq
        | cons x xs => cases lb with
          | nil =>
            have hq := hQ0 0#32; simp only [List.isEmpty_nil, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte]; sym => fsteps; tactic => exact hq
          | cons y ys =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            rcases ha with ⟨_, hdrA, hpa, tpa, RA, _, hmA, hx, hxs⟩
            rcases hb with ⟨_, hdrB, hpb, tpb, RB, _, hmB, hy, hys⟩
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨hpa, _, by rw [ha0']; framecalc using hmA, ?_⟩
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨hpb, _, by rw [ha0']; framecalc using hmB, ?_⟩
              refine wp_join_state0 (α := Unit) (fun _ m' => m = m') ?_ ?_
              · rintro _Jm _ _ rfl
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨tpa, _, by rw [ha1']; framecalc using hmA, ?_⟩
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨tpb, _, by rw [ha1']; framecalc using hmB, ?_⟩
                exact ih (tpa, tpb, xs, ys) m (by simp) ⟨hxs, hys⟩ (by rw [sep_emp])
              · intro Jm hJm; clear ih
                by_cases hhp : hpa = hpb
                · subst hhp; have hj := hJm () m rfl; sym => fsteps; tactic => exact hj
                · sym => fsteps_nogrp; ftactic =>
                    cases x with
                    | «namespace» nsa =>
                      rcases hx with ⟨hdrX, npX, RX, hnsX, htX, hmX, hna⟩
                      cases y with
                      | «namespace» nsb =>
                        rcases hy with ⟨hdrY, npY, RY, hnsY, htY, hmY, hnb⟩
                        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                        rw [ite_eq_right (by simp [hnsX])]
                        refine ⟨hdrX, _, by framecalc using hmX, ?_⟩; rw [htX]
                        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                        rw [ite_eq_right (by simp [hnsY])]
                        refine ⟨hdrY, _, by framecalc using hmY, ?_⟩; rw [htY]
                        refine FC.Head.head_wp_cmp_ne rfl rfl (eq2_cmp_f (by simp) ?_)
                        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                        refine ⟨npX, _, by rw [ha0']; framecalc using hmX, ?_⟩
                        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                        refine ⟨npY, _, by rw [ha0']; framecalc using hmY, ?_⟩
                        apply wp_call_of_spec; apply hNEq
                        dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
                        refine ⟨nsa, nsb, hna, hnb, ?_⟩
                        by_cases hne : nsa = nsb
                        · rw [ite_eq_left hne]; have hj := hJm () m rfl
                          sym => fsteps; tactic => exact hj
                        · rw [ite_eq_right hne]; have hq := hQ0 0#32
                          sym => fsteps; tactic => exact hq
                      | decl _ _ =>
                        rcases hy with ⟨hdrY, npY, fpY, RY, hnsY, htY, hmY, _, _⟩
                        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                        rw [ite_eq_right (by simp [hnsX])]
                        refine ⟨hdrX, _, by framecalc using hmX, ?_⟩; rw [htX]
                        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                        rw [ite_eq_right (by simp [hnsY])]
                        refine ⟨hdrY, _, by framecalc using hmY, ?_⟩; rw [htY]
                        have hq := hQ0 0#32; sym => fsteps; tactic => exact hq
                    | decl nma fsa =>
                      rcases hx with ⟨hdrX, npX, fpX, RX, hnsX, htX, hmX, hna, hfa⟩
                      cases y with
                      | «namespace» _ =>
                        rcases hy with ⟨hdrY, npY, RY, hnsY, htY, hmY, _⟩
                        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                        rw [ite_eq_right (by simp [hnsX])]
                        refine ⟨hdrX, _, by framecalc using hmX, ?_⟩; rw [htX]
                        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                        rw [ite_eq_right (by simp [hnsY])]
                        refine ⟨hdrY, _, by framecalc using hmY, ?_⟩; rw [htY]
                        have hq := hQ0 0#32; sym => fsteps; tactic => exact hq
                      | decl nmb fsb =>
                        rcases hy with ⟨hdrY, npY, fpY, RY, hnsY, htY, hmY, hnb, hfb⟩
                        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                        rw [ite_eq_right (by simp [hnsX])]
                        refine ⟨hdrX, _, by framecalc using hmX, ?_⟩; rw [htX]
                        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                        rw [ite_eq_right (by simp [hnsY])]
                        refine ⟨hdrY, _, by framecalc using hmY, ?_⟩; rw [htY]
                        refine FC.Head.head_wp_cmp_ne rfl rfl (eq2_cmp_f (by simp) ?_)
                        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                        refine ⟨npX, _, by rw [ha0']; framecalc using hmX, ?_⟩
                        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                        refine ⟨npY, _, by rw [ha0']; framecalc using hmY, ?_⟩
                        apply wp_call_of_spec; apply hNEq
                        dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
                        refine ⟨nma, nmb, hna, hnb, ?_⟩
                        by_cases hne : nma = nmb
                        · rw [ite_eq_left hne]
                          sym => fsteps; ftactic =>
                            apply wp_call_of_spec; apply hGet
                            dsimp only [vals, Arg.val, lkCtorGetSpec]
                            refine ⟨fpX, _, by rw [ha1']; framecalc using hmX, ?_⟩
                            apply wp_call_of_spec; apply hGet
                            dsimp only [vals, Arg.val, lkCtorGetSpec]
                            refine ⟨fpY, _, by rw [ha1']; framecalc using hmY, ?_⟩
                            apply wp_call_of_spec; apply hSLEq
                            dsimp only [vals, Arg.val, lkStringListEqSpec]
                            refine ⟨fsa, fsb, hfa, hfb, ?_⟩
                            cases (fsa == fsb)
                            · simp only [Bool.false_eq_true, ↓reduceIte]
                              exact FC.Head.head_wp_cmp_eq rfl rfl (eq2_cmp_t rfl (hQ0 0#32))
                            · simp only [↓reduceIte]
                              refine FC.Head.head_wp_cmp_eq rfl rfl (eq2_cmp_f (by simp) ?_)
                              have hj := hJm () m rfl; sym => fsteps; tactic => exact hj
                        · rw [ite_eq_right hne]
                          exact FC.Head.head_wp_cmp_eq rfl rfl (eq2_cmp_t rfl (hQ0 0#32))
      · intro J2 hJ2; cases lb with
        | nil => subst hb; have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
                 have hj := hJ2 1#32 m ⟨rfl, rfl⟩; sym => fsteps; tactic => exact hj
        | cons _ _ => have hand := (isTaggedScalar_false_iff_and1_eq b).mp hb.1
                      have hj := hJ2 0#32 m ⟨rfl, rfl⟩; sym => fsteps; tactic => exact hj
    · intro J1 hJ1; cases la with
      | nil => subst ha; have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
               have hj := hJ1 1#32 m ⟨rfl, rfl⟩; sym => fsteps; tactic => exact hj
      | cons _ _ => have hand := (isTaggedScalar_false_iff_and1_eq a).mp ha.1
                    have hj := hJ1 0#32 m ⟨rfl, rfl⟩; sym => fsteps; tactic => exact hj

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkPreresolvedListEqRoSafeSpec` for compiled
`lk_preresolved_list_eq`. -/
theorem sfCanonΓL1_has_preresolved_list_eq_roSafe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_preresolved_list_eq" lkPreresolvedListEqRoSafeSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns := list_sub_filt (·.name == "lk_name_eq") rfl
  have hQ : List.Sublist [lk_string_list_eq, lk_preresolved_list_eq] lkExprEq_fns :=
    list_sub_filt (fun f =>
      f.name == "lk_string_list_eq" || f.name == "lk_preresolved_list_eq") rfl
  have hCore : List.Sublist
      ([lk_obj_tag, lk_ctor_get, lk_name_eq, lk_string_list_eq] ++ [lk_preresolved_list_eq])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_name_eq, lk_string_list_eq])
    (f := lk_preresolved_list_eq) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl)
    lk_preresolved_list_eq_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_preresolved_list_eq_roSafe_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (sfCanonΓL1_has_name_eq_ro ro hnd)
      (sfCanonΓL1_has_string_list_eq ro hnd) xs m Q _ hs)

/-! ## 4. `< 2^31` Total-Safety `lk_level_eq` (ALL 6 Ctors!) & `lk_level_list_eq` -/

/-- Full `< 2^31` total-safety spec for `lk_level_eq` across ALL 6 `LkLevel` constructors
(including `max` and `imax`, preserving `MultiHeapInv rt regs' live ⋆ Eq mR`). -/
@[expose] def lkLevelEqRoSafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (la lb : LkLevel) (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      UpLevelAtFull mR a la ∧ UpLevelAtFull mR b lb ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        Q (res, ()) m'

/-- Full `< 2^31` total-safety spec for `lk_level_list_eq` across ALL `List LkLevel`. -/
@[expose] def lkLevelListEqRoSafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, us, vs, ()) m Q _ =>
    ∃ (lu lv : List LkLevel) (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      UpLevelListAtFull mR us lu ∧ UpLevelListAtFull mR vs lv ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        Q (res, ()) m'

end

private theorem upLevelFull_data_lift {F : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {u : LkLevel} (hF : (F ⋆ Eq mR) m) (h : UpLevelAtFull mR p u)
    {Q : Post [i64]} {X : XPost} (hQ : Q (u.data, ()) m) : lkLevelDataSpec (p, ()) m Q X := by
  dsimp only [lkLevelDataSpec]
  have ha1 : p + 8#64 + ((1#8 : BitVec 8).setWidth 64 <<< 3) = p + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha2 : p + 8#64 + ((2#8 : BitVec 8).setWidth 64 <<< 3) = p + 24#64 := by
    rw [BitVec.add_assoc]; rfl
  cases u with
  | zero => subst h; rw [ite_eq_left (by decide)]; exact hQ
  | succ _ =>
    rcases h with ⟨hdr, up, R, hns, _, hoth, hm, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    have hmL := sep_eq_lift hm hF
    exact ⟨hdr, _, cell64 (p + 8#64) up ⋆ (R ⋆ F), by rw [hoth, ha1]; framecalc using hmL, hQ⟩
  | max _ _ =>
    rcases h with ⟨hdr, up, vp, R, hns, _, hoth, hm, _, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    have hmL := sep_eq_lift hm hF
    exact ⟨hdr, _, cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ (R ⋆ F),
      by rw [hoth, ha2]; framecalc using hmL, hQ⟩
  | imax _ _ =>
    rcases h with ⟨hdr, up, vp, R, hns, _, hoth, hm, _, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    have hmL := sep_eq_lift hm hF
    exact ⟨hdr, _, cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ (R ⋆ F),
      by rw [hoth, ha2]; framecalc using hmL, hQ⟩
  | param _ =>
    rcases h with ⟨hdr, np, R, hns, _, hoth, hm, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    have hmL := sep_eq_lift hm hF
    exact ⟨hdr, _, cell64 (p + 8#64) np ⋆ (R ⋆ F), by rw [hoth, ha1]; framecalc using hmL, hQ⟩
  | mvar _ =>
    rcases h with ⟨hdr, np, R, hns, _, hoth, hm, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    have hmL := sep_eq_lift hm hF
    exact ⟨hdr, _, cell64 (p + 8#64) np ⋆ (R ⋆ F), by rw [hoth, ha1]; framecalc using hmL, hQ⟩

private theorem upLevelFull_tag_lift {F : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {u : LkLevel} (hF : (F ⋆ Eq mR) m) (h : UpLevelAtFull mR p u)
    {Q : Post [i32]} {X : XPost} (hQ : Q (lkLevelTag u, ()) m) : lkObjTagSpec (p, ()) m Q X := by
  dsimp only [lkObjTagSpec]
  cases u with
  | zero => subst h; rw [ite_eq_left (by decide)]; exact hQ
  | succ _ =>
    rcases h with ⟨hdr, _, R, hns, ht, _, hm, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    refine ⟨hdr, _, sep_eq_lift (by framecalc using hm) hF, ?_⟩; rw [ht]; exact hQ
  | max _ _ =>
    rcases h with ⟨hdr, _, _, R, hns, ht, _, hm, _, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    refine ⟨hdr, _, sep_eq_lift (by framecalc using hm) hF, ?_⟩; rw [ht]; exact hQ
  | imax _ _ =>
    rcases h with ⟨hdr, _, _, R, hns, ht, _, hm, _, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    refine ⟨hdr, _, sep_eq_lift (by framecalc using hm) hF, ?_⟩; rw [ht]; exact hQ
  | param _ =>
    rcases h with ⟨hdr, _, R, hns, ht, _, hm, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    refine ⟨hdr, _, sep_eq_lift (by framecalc using hm) hF, ?_⟩; rw [ht]; exact hQ
  | mvar _ =>
    rcases h with ⟨hdr, _, R, hns, ht, _, hm, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    refine ⟨hdr, _, sep_eq_lift (by framecalc using hm) hF, ?_⟩; rw [ht]; exact hQ

private theorem upLevelFull_get0_lift {F : Mem 64 → Prop} {mR m : Mem 64} {p v : BitVec 64}
    {R : Mem 64 → Prop} (hF : (F ⋆ Eq mR) m) (hm : (cell64 (p + 8#64) v ⋆ R) mR)
    {Q : Post [i64]} {X : XPost} (hQ : Q (v, ()) m) : lkCtorGetSpec (p, 0#32, ()) m Q X := by
  dsimp only [lkCtorGetSpec]
  have ha0 : p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
    change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
  exact ⟨v, R ⋆ F, by rw [ha0]; exact sep_eq_lift hm hF, hQ⟩

private theorem upLevelFull_get1_lift {F : Mem 64 → Prop} {mR m : Mem 64} {p v : BitVec 64}
    {R : Mem 64 → Prop} (hF : (F ⋆ Eq mR) m) (hm : (cell64 (p + 16#64) v ⋆ R) mR)
    {Q : Post [i64]} {X : XPost} (hQ : Q (v, ()) m) : lkCtorGetSpec (p, 1#32, ()) m Q X := by
  dsimp only [lkCtorGetSpec]
  have ha1 : p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  exact ⟨v, R ⋆ F, by rw [ha1]; exact sep_eq_lift hm hF, hQ⟩

private theorem lvlTag_cases (u : LkLevel) :
    lkLevelTag u = 0#32 ∨ lkLevelTag u = 1#32 ∨ lkLevelTag u = 2#32 ∨
    lkLevelTag u = 3#32 ∨ lkLevelTag u = 4#32 ∨ lkLevelTag u = 5#32 := by
  cases u <;> simp [lkLevelTag]

private theorem lvlTag_zero_eq {mR : Mem 64} {ca cb : BitVec 64} {la lb : LkLevel}
    (h1 : lkLevelTag la = 0#32) (h2 : lkLevelTag lb = 0#32)
    (ha : UpLevelAtFull mR ca la) (hb : UpLevelAtFull mR cb lb) : ca = cb := by
  cases la <;> cases lb <;> simp [lkLevelTag] at h1 h2
  exact ha.trans hb.symm

private theorem lvl_cap_ult_iff (cap : BitVec 64) :
    ((0x01000000#64 : BitVec 64).ult (cap <<< (1 : BitVec 64)) = true ↔
      0x01000000 < (cap <<< (1 : BitVec 64)).toNat) ∧
    ((0x01000000#64 : BitVec 64).ult (cap <<< (1 : BitVec 64)) = false ↔
      ¬ 0x01000000 < (cap <<< (1 : BitVec 64)).toNat) := by
  have hc : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
  constructor
  · unfold BitVec.ult; rw [hc]; exact decide_eq_true_iff
  · unfold BitVec.ult; rw [hc]; exact decide_eq_false_iff_not

private theorem lvl_pop_reassoc {stk pa pb : BitVec 64} {n : Nat} {Q1 : Mem 64 → Prop}
    {m : Mem 64}
    (h : (cell64 (stk + BitVec.ofNat 64 (16 * n)) pa ⋆
          cell64 (stk + BitVec.ofNat 64 (16 * n + 8)) pb ⋆ Q1) m) :
    (cell64 (stk + BitVec.ofNat 64 (16 * n)) pa ⋆
      (cell64 (stk + BitVec.ofNat 64 (16 * n + 8)) pb ⋆ Q1)) m ∧
    (cell64 (stk + BitVec.ofNat 64 (16 * n + 8)) pb ⋆
      (cell64 (stk + BitVec.ofNat 64 (16 * n)) pa ⋆ Q1)) m :=
  ⟨by framecalc using h, by framecalc using h⟩

private theorem lvl_push_reassoc1 {a0 a1 v0 v1 : BitVec 64} {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a0 v0 ⋆ (cell64 a1 v1 ⋆ A ⋆ B ⋆ (C ⋆ D))) m) :
    (cell64 a1 v1 ⋆ (cell64 a0 v0 ⋆ A ⋆ B ⋆ (C ⋆ D))) m ∧
    ((cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ A ⋆ B ⋆ C) ⋆ D) m :=
  ⟨by framecalc using h, by framecalc using h⟩

private theorem lvl_name_unpack {mR : Mem 64} {ca cb : BitVec 64} {la lb : LkLevel}
    (hteq : lkLevelTag la = lkLevelTag lb) (hnm : lkLevelTag la = 4#32 ∨ lkLevelTag la = 5#32)
    (hla : UpLevelAtFull mR ca la) (hlb : UpLevelAtFull mR cb lb) :
    ∃ (na nb : LkName) (npa npb : BitVec 64) (RA RB : Mem 64 → Prop),
      (cell64 (ca + 8#64) npa ⋆ RA) mR ∧ (cell64 (cb + 8#64) npb ⋆ RB) mR ∧
      UpNameAt mR npa na ∧ UpNameAt mR npb nb := by
  cases la <;> cases lb <;> simp [lkLevelTag] at hteq hnm
  · rcases hla with ⟨_, npa, _, _, _, _, hmA, hna⟩; rcases hlb with ⟨_, npb, _, _, _, _, hmB, hnb⟩
    exact ⟨_, _, npa, npb, _, _, by framecalc using hmA, by framecalc using hmB, hna, hnb⟩
  · rcases hla with ⟨_, npa, _, _, _, _, hmA, hna⟩; rcases hlb with ⟨_, npb, _, _, _, _, hmB, hnb⟩
    exact ⟨_, _, npa, npb, _, _, by framecalc using hmA, by framecalc using hmB, hna, hnb⟩

private theorem lvl_bin_unpack {mR : Mem 64} {ca cb : BitVec 64} {la lb : LkLevel}
    (hteq : lkLevelTag la = lkLevelTag lb) (hbin : lkLevelTag la = 2#32 ∨ lkLevelTag la = 3#32)
    (hla : UpLevelAtFull mR ca la) (hlb : UpLevelAtFull mR cb lb) :
    ∃ (a1 a2 b1 b2 : LkLevel) (ap1 ap2 bp1 bp2 : BitVec 64) (RA RB : Mem 64 → Prop),
      (cell64 (ca + 8#64) ap1 ⋆ cell64 (ca + 16#64) ap2 ⋆ RA) mR ∧
      (cell64 (cb + 8#64) bp1 ⋆ cell64 (cb + 16#64) bp2 ⋆ RB) mR ∧
      UpLevelAtFull mR ap1 a1 ∧ UpLevelAtFull mR ap2 a2 ∧
      UpLevelAtFull mR bp1 b1 ∧ UpLevelAtFull mR bp2 b2 ∧
      lkLevelSize a1 + lkLevelSize a2 < lkLevelSize la ∧
      lkLevelSize b1 + lkLevelSize b2 < lkLevelSize lb := by
  cases la <;> cases lb <;> simp [lkLevelTag] at hteq hbin
  · rcases hla with ⟨_, ap1, ap2, _, _, _, _, hmA, ha1, ha2⟩
    rcases hlb with ⟨_, bp1, bp2, _, _, _, _, hmB, hb1, hb2⟩
    exact ⟨_, _, _, _, ap1, ap2, bp1, bp2, _, _, by framecalc using hmA, by framecalc using hmB,
      ha1, ha2, hb1, hb2, by simp [lkLevelSize], by simp [lkLevelSize]⟩
  · rcases hla with ⟨_, ap1, ap2, _, _, _, _, hmA, ha1, ha2⟩
    rcases hlb with ⟨_, bp1, bp2, _, _, _, _, hmB, hb1, hb2⟩
    exact ⟨_, _, _, _, ap1, ap2, bp1, bp2, _, _, by framecalc using hmA, by framecalc using hmB,
      ha1, ha2, hb1, hb2, by simp [lkLevelSize], by simp [lkLevelSize]⟩

public section

attribute [local irreducible] sfCanonΓL1

/-- Total-safety WP for compiled `lk_level_eq` across ALL 6 `LkLevel` constructors (`< 2^31`). -/
theorem lk_level_eq_roSafe_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec) :
    ∀ xs m Q X, lkLevelEqRoSafeSpec xs m Q X → Func.wp Γ lk_level_eq.body xs m Q X := by
  dsimp [lk_level_eq]
  rintro ⟨rt, pool, a0, b0, ⟨⟩⟩ m0 Q X ⟨la0, lb0, regs0, live0, mR, hm0, ha0, hb0, hQ0⟩
  unfold Func.wp lk_level_eq_body
  have hQ0_same : ∀ res, Q (res, ()) m0 := fun res =>
    hQ0 res regs0 m0 (SameRegionsGeom.refl regs0) hm0
  refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkLevel × LkLevel)
    (fun s => (s.1, s.2.1, ()))
    (fun s m' => m0 = m' ∧ UpLevelAtFull mR s.1 s.2.2.1 ∧ UpLevelAtFull mR s.2.1 s.2.2.2) ?_ ?_
  · rintro _Jb ⟨ca0, cb0, la1, lb1⟩ m' ⟨rfl, hla1, hlb1⟩
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
      refine ⟨regs0, live0, Eq mR, hm0, ?_⟩
      rintro raw m1 (⟨rfl, _, hm1⟩ | ⟨regs1, ac1, hgeom1, hraw0, _, hac1, _, _, _, hfit1,
        hlive1, hm1⟩)
      · have hq := hQ0 2#32 regs0 m1 (SameRegionsGeom.refl regs0) hm1
        sym => fsteps; tactic => exact hq
      · obtain ⟨bs1, hbs1Len, hm1r⟩ := region_sep_unpack
          (show (region raw ac1 ⋆
            (MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1) ⋆ Eq mR)) m1 by fperm hm1)
        have hcap1_le : 256 ≤ ac1 := by
          simpa [show ((16 : BitVec 64) * (16 : BitVec 64)).toNat = 256 by decide] using hac1
        have hm1' : (MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1) ⋆
            bytes raw (bytes64 (lkPairWords ([] : List (BitVec 64 × BitVec 64 ×
              LkLevel × LkLevel))) ++ bs1) ⋆ Eq mR) m1 := by fperm hm1r
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record (ts := [i64, i64, i64, i64, i64])
            (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
              LkLevel × LkLevel × List (BitVec 64 × BitVec 64 × LkLevel × LkLevel) ×
              List RegionEntry × Nat × List UInt8)
            (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
            (fun s => lkLevelSize s.2.2.2.2.2.1 + lkLevelSize s.2.2.2.2.2.2.1 +
              lkPairSizeSum s.2.2.2.2.2.2.2.1)
            (fun s =>
              let (ca, cb, cap, stk, top, la, lb, st, regs, rawCap, tail) := s
              SameRegionsGeom regs0 regs ∧ stk ≠ 0#64 ∧ live0 stk = none ∧
              st.length = top.toNat ∧ top.toNat ≤ cap.toNat ∧ 0 < cap.toNat ∧
              cap.toNat ≤ 0x02000000 ∧ 16 * cap.toNat ≤ rawCap ∧
              16 * st.length + tail.length = rawCap ∧ stk.toNat + rawCap < 2 ^ 64 ∧
              UpLevelAtFull mR ca la ∧ UpLevelAtFull mR cb lb ∧
              (∀ e ∈ st, UpLevelAtFull mR e.1 e.2.2.1 ∧ UpLevelAtFull mR e.2.1 e.2.2.2))
            (fun s =>
              let (_, _, _, stk, _, _, _, st, regs, rawCap, tail) := s
              MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
                bytes stk (bytes64 (lkPairWords st) ++ tail) ⋆ Eq mR) emp
            (fun _L2 hL2 => hL2 (ca0, cb0, 16#64, raw, 0#64, la1, lb1, [], regs1, ac1, bs1) m1
              ⟨hgeom1, hraw0, hlive1, rfl, by decide, by decide, by decide, hcap1_le,
                by simp [hbs1Len], hfit1, hla1, hlb1, fun _ h => by simp at h⟩
              (by rw [sep_emp]; exact hm1'))
            fun _L2 ⟨ca, cb, cap, stk, top, la, lb, st, regs, rawCap, tail⟩ m2
              ⟨hgeom, hstk0, hlive, hstlen, htopLe, hcapPos, hcapLe, hrawCap, htotLen, hfit,
               hla, hlb, hstMem⟩ hm2 ih => ?_
          rw [sep_emp] at hm2; simp only [Blocks.get]
          have hlenBs : (bytes64 (lkPairWords st) ++ tail).length = rawCap := by
            rw [List.length_append, bytes64_length, lkPairWords_length]; omega
          have hm2_R : ((MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
              bytes stk (bytes64 (lkPairWords st) ++ tail)) ⋆ Eq mR) m2 := by fperm hm2
          simp only [wp_let_cmp_eq, wp_jnz, liftCmp, cast_eq, Arg.val]
          refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          refine wp_join_state (ts := [i64, i64, i64, i64, i64]) (α := Unit)
            (fun _ => (ca, cb, cap, stk, top, ())) (fun _ m' => m2 = m')
            (fun _Jp _ m' hm' => ?_) (fun Jp hJp => ?_)
          · subst hm'
            by_cases htopZ : top = 0#64
            · subst htopZ; clear ih
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hFree
                refine lkStackFreeSpec hstk0 hlive hlenBs hm2 fun regs' m3 hgeom' hm3 => ?_
                have hq := hQ0 1#32 regs' m3 (SameRegionsGeom.trans hgeom hgeom') hm3
                sym => fsteps; tactic => exact hq
            · obtain ⟨stInit, pa, pb, ⟨la', lb'⟩, hstEq, htopSub, haddr0, haddr1, htailLen',
                  hm2_pop, hpopMem'⟩ :=
                lkPairStackPopPrep htopZ hstlen (by omega) htotLen hfit hm2
              subst hstEq
              obtain ⟨hm2_pop0, hm2_pop1⟩ := lvl_pop_reassoc hm2_pop
              have hmeas : lkLevelSize la' + lkLevelSize lb' + lkPairSizeSum stInit <
                  lkLevelSize la + lkLevelSize lb +
                    lkPairSizeSum (stInit ++ [(pa, pb, la', lb')]) := by
                rw [lkPairSizeSum_append]; simp only [lkPairSizeSum]
                have := lkLevelSize_pos la; have := lkLevelSize_pos lb; omega
              have hih := ih (pa, pb, cap, stk, top - 1#64, la', lb', stInit, regs, rawCap,
                  Int.toBytes 8 pa.toInt ++ Int.toBytes 8 pb.toInt ++ tail) m2 hmeas
                ⟨hgeom, hstk0, hlive, htopSub.symm,
                  by rw [htopSub]; simp only [List.length_append, List.length_singleton]
                       at hstlen; omega,
                  hcapPos, hcapLe, hrawCap, htailLen', hfit,
                  (hstMem (pa, pb, la', lb') (by simp)).1,
                  (hstMem (pa, pb, la', lb') (by simp)).2,
                  fun e he => hstMem e (List.mem_append_left _ he)⟩
                (by rw [sep_emp]; exact hpopMem')
              clear ih hm2 hm2_R hpopMem' hm2_pop
              simp only [Blocks.get_here, wp_let_cmp_eq, wp_jnz, wp_let_sub_eq, lift2, liftCmp,
                cast_eq, evalBits_eq_beq, beq_iff_eq, beq_eq_false_iff_ne, Arg.val]
              refine ⟨fun h => absurd h htopZ, fun _ => ?_⟩
              refine load_cell64_step _ hm2_pop0 haddr0 ?_
              exact load_cell64_step _ hm2_pop1 haddr1 hih
          · by_cases hptr : ca = cb
            · subst hptr; have hjp := hJp () m2 rfl; clear ih; sym => fsteps; tactic => exact hjp
            · sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
                refine upLevelFull_data_lift hm2_R hla ?_
                apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
                refine upLevelFull_data_lift hm2_R hlb ?_
                by_cases hdeq : la.data = lb.data
                · rw [hdeq]; sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                    refine upLevelFull_tag_lift hm2_R hla ?_
                    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                    refine upLevelFull_tag_lift hm2_R hlb ?_
                    by_cases hteq : lkLevelTag la = lkLevelTag lb
                    · rw [← hteq]
                      by_cases ht1 : lkLevelTag la = 1#32
                      · cases la with
                        | zero | max _ _ | imax _ _ | param _ | mvar _ => simp [lkLevelTag] at ht1
                        | succ a' =>
                          cases lb with
                          | zero | max _ _ | imax _ _ | param _ | mvar _ =>
                            simp [lkLevelTag] at hteq
                          | succ b' =>
                            rcases hla with ⟨_, pa, _, _, _, _, hmA, ha'⟩
                            rcases hlb with ⟨_, pb, _, _, _, _, hmB, hb'⟩
                            simp only [lkLevelTag]
                            sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hGet
                              refine upLevelFull_get0_lift hm2_R (by framecalc using hmA) ?_
                              apply wp_call_of_spec; apply hGet
                              refine upLevelFull_get0_lift hm2_R (by framecalc using hmB) ?_
                              exact ih (pa, pb, cap, stk, top, a', b', st, regs, rawCap, tail)
                                m2 (by dsimp only [lkLevelSize]; omega)
                                ⟨hgeom, hstk0, hlive, hstlen, htopLe, hcapPos, hcapLe,
                                  hrawCap, htotLen, hfit, ha', hb', hstMem⟩
                                (by rw [sep_emp]; exact hm2)
                      · sym => fsteps_nogrp; ftactic =>
                          refine wp_join_state (ts := [i64, i64, i64, i64, i64])
                            (α := Unit) (fun _ => (ca, cb, cap, stk, top, ()))
                            (fun _ m' => m2 = m') (fun _ _ m' h => hJp () m' h)
                            (fun Jp2 hJp2 => ?_)
                          refine wp_join_state0 (α := Unit)
                            (fun _ m' => m2 = m' ∧
                              (lkLevelTag la = 4#32 ∨ lkLevelTag la = 5#32)) ?_ ?_
                          · rintro _Jn _ _ ⟨rfl, hnm⟩
                            obtain ⟨na, nb, npa, npb, RA, RB, hmA, hmB, hna, hnb⟩ :=
                              lvl_name_unpack hteq hnm hla hlb
                            apply wp_call_of_spec; apply hGet
                            refine upLevelFull_get0_lift hm2_R hmA ?_
                            apply wp_call_of_spec; apply hGet
                            refine upLevelFull_get0_lift hm2_R hmB ?_
                            apply wp_call_of_spec; apply hNEq
                            dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
                            refine ⟨na, nb, upNameAt_lift_m_pg hm2_R hna,
                              upNameAt_lift_m_pg hm2_R hnb, ?_⟩
                            by_cases hne : na = nb
                            · rw [ite_eq_left hne]; have hj := hJp2 () m2 rfl
                              clear ih; sym => fsteps; tactic => exact hj
                            · rw [ite_eq_right hne]; clear ih
                              sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; apply hFree
                                refine lkStackFreeSpec hstk0 hlive hlenBs hm2
                                  fun regs' m3 hgeom' hm3 => ?_
                                have hq := hQ0 0#32 regs' m3
                                  (SameRegionsGeom.trans hgeom hgeom') hm3
                                sym => fsteps; tactic => exact hq
                          · intro Jn hJn
                            by_cases hbin0 : lkLevelTag la = 2#32 ∨ lkLevelTag la = 3#32
                            · have hne4 : lkLevelTag la ≠ 4#32 := by
                                rcases hbin0 with h | h <;> rw [h] <;> decide
                              have hne5 : lkLevelTag la ≠ 5#32 := by
                                rcases hbin0 with h | h <;> rw [h] <;> decide
                              dsimp only [lkLevelTag] at hne4 hne5
                              sym => fsteps_nogrp; ftactic =>
                                refine wp_join_state0 (α := Unit)
                                  (fun _ m' => m2 = m' ∧
                                    (lkLevelTag la = 2#32 ∨ lkLevelTag la = 3#32)) ?_ ?_
                                · rintro _Jb2 _ _ ⟨rfl, hbin⟩
                                  obtain ⟨a1, a2, b1, b2, ap1, ap2, bp1, bp2, RA, RB,
                                      hmA, hmB, ha1, ha2, hb1, hb2, hltA, hltB⟩ :=
                                    lvl_bin_unpack hteq hbin hla hlb
                                  refine wp_join_state (ts := [i64, i64])
                                    (α := BitVec 64 × BitVec 64 × List RegionEntry ×
                                      Nat × List UInt8)
                                    (fun s => (s.1, s.2.1, ()))
                                    (fun s m3 =>
                                      let (cap', stk', regs', rawCap', tail') := s
                                      SameRegionsGeom regs0 regs' ∧
                                      stk' ≠ 0#64 ∧ live0 stk' = none ∧
                                      top.toNat < cap'.toNat ∧ 0 < cap'.toNat ∧
                                      cap'.toNat ≤ 0x02000000 ∧ 16 * cap'.toNat ≤ rawCap' ∧
                                      16 * st.length + tail'.length = rawCap' ∧
                                      stk'.toNat + rawCap' < 2 ^ 64 ∧
                                      (MultiHeapInv rt regs'
                                        (AllocMap.insert live0 stk' rawCap') ⋆
                                        bytes stk' (bytes64 (lkPairWords st) ++ tail') ⋆
                                        Eq mR) m3) ?_ ?_
                                  · rintro _Jg ⟨cap', stk', regs', rawCap', tail'⟩ m3
                                      ⟨hgeom', hstk0', hlive', htopLt', hcapPos', hcapLe',
                                        hrawCap', htotLen', hfit', hm3⟩
                                    dsimp only [Blocks.get]
                                    have hm3_R : ((MultiHeapInv rt regs'
                                        (AllocMap.insert live0 stk' rawCap') ⋆
                                        bytes stk' (bytes64 (lkPairWords st) ++ tail')) ⋆
                                        Eq mR) m3 := by fperm hm3
                                    have htail16 : 16 ≤ tail'.length := by omega
                                    obtain ⟨v0, v1, haddr0, haddr1, hm3_sp⟩ :=
                                      lkPairStackPushPrep hstlen (by omega) htail16
                                        htotLen' hfit' hm3
                                    have hm3_sp0 : (cell64 (stk' + BitVec.ofNat 64
                                        (16 * st.length)) v0 ⋆
                                        (cell64 (stk' + BitVec.ofNat 64 (16 * st.length + 8))
                                          v1 ⋆ bytes stk' (bytes64 (lkPairWords st)) ⋆
                                         bytes (stk' + BitVec.ofNat 64 (16 * (st.length + 1)))
                                           (tail'.drop 16) ⋆
                                         (MultiHeapInv rt regs'
                                           (AllocMap.insert live0 stk' rawCap') ⋆ Eq mR))) m3 := by
                                      fperm hm3_sp
                                    clear hm3 hm3_sp
                                    sym => fsteps_nogrp; ftactic =>
                                      apply wp_call_of_spec; apply hGet
                                      refine upLevelFull_get1_lift hm3_R (by framecalc using hmA) ?_
                                      dsimp only [vals, Arg.val]
                                      refine store_cell64_step _ ap2 hm3_sp0 haddr0
                                        fun m4 hm4 => ?_
                                      obtain ⟨hm4_1, hm4_R⟩ := lvl_push_reassoc1 hm4
                                      clear hm3_R hm4
                                      sym => fsteps_nogrp; ftactic =>
                                        apply wp_call_of_spec; apply hGet
                                        refine upLevelFull_get1_lift hm4_R
                                          (by framecalc using hmB) ?_
                                        dsimp only [vals, Arg.val]
                                        refine store_cell64_step _ bp2 hm4_1 haddr1
                                          fun m5 hm5 => ?_
                                        have hm5' := lkPairStackPushFinish (x := (a2, b2))
                                          htail16 htotLen' hfit' (by fperm hm5)
                                        have hm5_R : ((MultiHeapInv rt regs'
                                            (AllocMap.insert live0 stk' rawCap') ⋆
                                            bytes stk' (bytes64 (lkPairWords (st ++
                                              [(ap2, bp2, a2, b2)])) ++ tail'.drop 16)) ⋆
                                            Eq mR) m5 := by fperm hm5'
                                        clear hm4_1 hm4_R hm5
                                        sym => fsteps_nogrp; ftactic =>
                                          apply wp_call_of_spec; apply hGet
                                          refine upLevelFull_get0_lift hm5_R
                                            (by framecalc using hmA) ?_
                                          apply wp_call_of_spec; apply hGet
                                          refine upLevelFull_get0_lift hm5_R
                                            (by framecalc using hmB) ?_
                                          have htop1 : (top + 1#64).toNat = top.toNat + 1 := by
                                            rw [BitVec.toNat_add,
                                              show (1#64 : BitVec 64).toNat = 1 from rfl,
                                              Nat.mod_eq_of_lt (by omega)]
                                          have hmeas : lkLevelSize a1 + lkLevelSize b1 +
                                              lkPairSizeSum (st ++ [(ap2, bp2, a2, b2)]) <
                                              lkLevelSize la + lkLevelSize lb +
                                                lkPairSizeSum st := by
                                            rw [lkPairSizeSum_append]; simp only [lkPairSizeSum]
                                            omega
                                          exact ih (ap1, bp1, cap', stk', top + 1#64, a1, b1,
                                              st ++ [(ap2, bp2, a2, b2)], regs', rawCap',
                                              tail'.drop 16) m5 hmeas
                                            ⟨hgeom', hstk0', hlive', by simp [htop1, hstlen],
                                              by rw [htop1]; omega, hcapPos', hcapLe', hrawCap',
                                              by simp [List.length_drop]; omega, hfit',
                                              ha1, hb1,
                                              fun e he => by
                                                rcases List.mem_append.mp he with h1 | h2
                                                · exact hstMem e h1
                                                · simp at h2; subst h2; exact ⟨ha2, hb2⟩⟩
                                            (by rw [sep_emp]; exact hm5')
                                  · intro Jg hJg
                                    by_cases hfull : cap = top
                                    · subst hfull
                                      obtain ⟨hncap, hncapUleF, hnewSz, hnewSzNe⟩ :=
                                        lkPairStackReallocArith hcapPos hcapLe
                                      sym => fsteps_nogrp; ftactic =>
                                        refine wp_join_state0 (α := Unit) (fun _ m' => m2 = m')
                                          (fun _Jo _ m' hm' => by
                                            subst hm'
                                            apply wp_call_of_spec; apply hFree
                                            refine lkStackFreeSpec hstk0 hlive hlenBs hm2
                                              fun regs' m3 hgeom' hm3 => ?_
                                            have hq := hQ0 2#32 regs' m3
                                              (SameRegionsGeom.trans hgeom hgeom') hm3
                                            sym => fsteps; tactic => exact hq)
                                          (fun Jo hJo => ?_)
                                        by_cases htooBig :
                                            0x01000000 < (cap <<< (1 : BitVec 64)).toNat
                                        · have hbig := (lvl_cap_ult_iff cap).1.mpr htooBig
                                          have hJo' := hJo () m2 rfl
                                          sym => fsteps; tactic => exact hJo'
                                        · have hbig := (lvl_cap_ult_iff cap).2.mpr htooBig
                                          sym => fsteps_nogrp; ftactic =>
                                            apply wp_call_of_spec; apply hRealloc
                                            dsimp only [vals, Arg.val, c0MheapReallocSpec]
                                            rw [ite_eq_right hstk0]
                                            refine ⟨regs, AllocMap.insert live0 stk rawCap,
                                              Eq mR, rawCap, bytes64 (lkPairWords st) ++ tail,
                                              by simp [AllocMap.insert], hlenBs, hm2, ?_⟩
                                            split
                                            · rename_i hz; exact absurd hz hnewSzNe
                                            rintro np m3 (⟨rfl, _, hm3⟩ | ⟨regs', newCap, bs',
                                              hgeom', hnp0, _, hnewLe, _, _, _, hfit', hlive',
                                              hbsLen', hpre', hm3⟩)
                                            · sym => fsteps_nogrp; ftactic =>
                                                apply wp_call_of_spec; apply hFree
                                                refine lkStackFreeSpec hstk0 hlive hlenBs hm3
                                                  fun regs' m4 hgeom' hm4 => ?_
                                                have hq := hQ0 2#32 regs' m4
                                                  (SameRegionsGeom.trans hgeom hgeom') hm4
                                                sym => fsteps; tactic => exact hq
                                            · obtain ⟨hlive0', hnewLe', htotLen', hm3'⟩ :=
                                                lkPairStackReallocFinish hlive (by omega)
                                                  hnewSz (by omega) hnewLe hbsLen' hlive'
                                                  hpre' hm3
                                              have hJg' := hJg (cap <<< (1 : BitVec 64), np,
                                                  regs', newCap, bs'.drop (16 * st.length)) m3
                                                ⟨SameRegionsGeom.trans hgeom hgeom', hnp0,
                                                  hlive0', by rw [hncap]; omega,
                                                  by rw [hncap]; omega, by rw [hncap]; omega,
                                                  by rw [hncap]; omega, htotLen', hfit', hm3'⟩
                                              sym => fsteps; tactic => exact hJg'
                                    · have htopLt : top.toNat < cap.toNat := by
                                        have : top.toNat ≠ cap.toNat :=
                                          fun h => hfull (BitVec.eq_of_toNat_eq h.symm)
                                        omega
                                      have hJg' := hJg (cap, stk, regs, rawCap, tail) m2
                                        ⟨hgeom, hstk0, hlive, htopLt, hcapPos, hcapLe,
                                          hrawCap, htotLen, hfit, hm2⟩
                                      sym => fsteps; tactic => exact hJg'
                                · intro Jb2 hJb2
                                  have hJb2' := hJb2 () m2 ⟨rfl, hbin0⟩
                                  rcases hbin0 with ht2 | ht3
                                  · rw [ht2]; sym => fsteps; tactic => exact hJb2'
                                  · rw [ht3]; sym => fsteps; tactic => exact hJb2'
                            · rcases lvlTag_cases la with ht0 | ht1' | ht2 | ht3 | ht4 | ht5
                              · exact absurd (lvlTag_zero_eq ht0 (hteq.symm.trans ht0) hla hlb) hptr
                              · exact absurd ht1' ht1
                              · exact absurd (Or.inl ht2) hbin0
                              · exact absurd (Or.inr ht3) hbin0
                              · have h4 := ht4; dsimp only [lkLevelTag] at h4; rw [h4]
                                have hJn' := hJn () m2 ⟨rfl, Or.inl ht4⟩
                                sym => fsteps; tactic => exact hJn'
                              · have h5 := ht5; dsimp only [lkLevelTag] at h5; rw [h5]
                                have hJn' := hJn () m2 ⟨rfl, Or.inr ht5⟩
                                sym => fsteps; tactic => exact hJn'
                    · clear ih; sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hFree
                        refine lkStackFreeSpec hstk0 hlive hlenBs hm2 fun regs' m3 hgeom' hm3 => ?_
                        have hq := hQ0 0#32 regs' m3 (SameRegionsGeom.trans hgeom hgeom') hm3
                        sym => fsteps; tactic => exact hq
                · clear ih; sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hFree
                    refine lkStackFreeSpec hstk0 hlive hlenBs hm2 fun regs' m3 hgeom' hm3 => ?_
                    have hq := hQ0 0#32 regs' m3 (SameRegionsGeom.trans hgeom hgeom') hm3
                    sym => fsteps; tactic => exact hq
  · intro Jb hJb
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkLevel × LkLevel)
      (fun s => (s.1, s.2.1, ())) (fun s => lkLevelSize s.2.2.1 + lkLevelSize s.2.2.2)
      (fun s => UpLevelAtFull mR s.1 s.2.2.1 ∧ UpLevelAtFull mR s.2.1 s.2.2.2)
      (fun _ => Eq m0) emp
      (fun _L hL => hL (a0, b0, la0, lb0) m0 ⟨ha0, hb0⟩ (by rw [sep_emp]))
      fun _L ⟨ca, cb, la, lb⟩ m1 ⟨hla, hlb⟩ hm1 ih0 => ?_
    rw [sep_emp] at hm1; subst hm1; simp only [Blocks.get]
    simp only [wp_let_cmp_eq, wp_jnz, wp_ret, liftCmp, cast_eq,
      evalBits_eq_beq, beq_iff_eq, beq_eq_false_iff_ne, Arg.val]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    by_cases hptr : ca = cb
    · subst hptr; clear ih0; exact ⟨fun _ => hQ0_same 1#32, fun h => absurd rfl h⟩
    · refine ⟨fun h => absurd h hptr, fun _ => ?_⟩
      apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
      refine upLevelFull_data_lift hm0 hla ?_
      apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
      refine upLevelFull_data_lift hm0 hlb ?_
      by_cases hdeq : la.data = lb.data
      · rw [hdeq]; sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine upLevelFull_tag_lift hm0 hla ?_
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine upLevelFull_tag_lift hm0 hlb ?_
          by_cases hteq : lkLevelTag la = lkLevelTag lb
          · rw [← hteq]
            by_cases ht1 : lkLevelTag la = 1#32
            · cases la with
              | zero | max _ _ | imax _ _ | param _ | mvar _ => simp [lkLevelTag] at ht1
              | succ a' =>
                cases lb with
                | zero | max _ _ | imax _ _ | param _ | mvar _ => simp [lkLevelTag] at hteq
                | succ b' =>
                  rcases hla with ⟨_, pa, _, _, _, _, hmA, ha'⟩
                  rcases hlb with ⟨_, pb, _, _, _, _, hmB, hb'⟩
                  simp only [lkLevelTag]; sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hGet
                    refine upLevelFull_get0_lift hm0 (by framecalc using hmA) ?_
                    apply wp_call_of_spec; apply hGet
                    refine upLevelFull_get0_lift hm0 (by framecalc using hmB) ?_
                    exact ih0 (pa, pb, a', b') m0 (by dsimp only [lkLevelSize]; omega)
                      ⟨ha', hb'⟩ (by rw [sep_emp])
            · sym => fsteps_nogrp; ftactic =>
                refine wp_join_state0 (α := Unit)
                  (fun _ m' => m0 = m' ∧ (lkLevelTag la = 4#32 ∨ lkLevelTag la = 5#32)) ?_ ?_
                · rintro _Jn _ _ ⟨rfl, hnm⟩
                  obtain ⟨na, nb, npa, npb, RA, RB, hmA, hmB, hna, hnb⟩ :=
                    lvl_name_unpack hteq hnm hla hlb
                  apply wp_call_of_spec; apply hGet; refine upLevelFull_get0_lift hm0 hmA ?_
                  apply wp_call_of_spec; apply hGet; refine upLevelFull_get0_lift hm0 hmB ?_
                  apply wp_call_of_spec; apply hNEq
                  dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
                  exact ⟨na, nb, upNameAt_lift_m_pg hm0 hna, upNameAt_lift_m_pg hm0 hnb,
                    hQ0_same _⟩
                · intro Jn hJn
                  rcases lvlTag_cases la with ht0 | ht1' | ht2 | ht3 | ht4 | ht5
                  · exact absurd (lvlTag_zero_eq ht0 (hteq.symm.trans ht0) hla hlb) hptr
                  · exact absurd ht1' ht1
                  · have h2 := ht2; dsimp only [lkLevelTag] at h2; rw [h2]
                    have hJb' := hJb (ca, cb, la, lb) m0 ⟨rfl, hla, hlb⟩
                    clear ih0; sym => fsteps; tactic => exact hJb'
                  · have h3 := ht3; dsimp only [lkLevelTag] at h3; rw [h3]
                    have hJb' := hJb (ca, cb, la, lb) m0 ⟨rfl, hla, hlb⟩
                    clear ih0; sym => fsteps; tactic => exact hJb'
                  · have h4 := ht4; dsimp only [lkLevelTag] at h4; rw [h4]
                    have hJn' := hJn () m0 ⟨rfl, Or.inl ht4⟩
                    clear ih0; sym => fsteps; tactic => exact hJn'
                  · have h5 := ht5; dsimp only [lkLevelTag] at h5; rw [h5]
                    have hJn' := hJn () m0 ⟨rfl, Or.inr ht5⟩
                    clear ih0; sym => fsteps; tactic => exact hJn'
          · have hq := hQ0_same 0#32; clear ih0; sym => fsteps; tactic => exact hq
      · have hq := hQ0_same 0#32; clear ih0; sym => fsteps; tactic => exact hq

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkLevelEqRoSafeSpec` for compiled `lk_level_eq`. -/
theorem sfCanonΓL1_has_level_eq_roSafe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_eq" lkLevelEqRoSafeSpec := by
  have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sub_filt (fun f =>
      f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" || f.name == "c0_mheap_realloc") rfl
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns := list_sub_filt (·.name == "lk_name_eq") rfl
  have hL : List.Sublist [lk_level_data, lk_level_eq] lkLevel_fns :=
    list_sub_filt (fun f => f.name == "lk_level_data" || f.name == "lk_level_eq") rfl
  have hCore : List.Sublist ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag,
      lk_ctor_get, lk_name_eq, lk_level_data] ++ [lk_level_eq]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts hMh hO hN hL (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
      lk_name_eq, lk_level_data]) (f := lk_level_eq) (lkCore_sub_rtCoreEnv_d2 hCore)
    (by t_kernel_rfl) lk_level_eq_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_level_eq_roSafe_wp _ (sfCanonΓL1_has_mheap_malloc ro hnd)
      (sfCanonΓL1_has_mheap_free ro hnd) (sfCanonΓL1_has_mheap_realloc ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
      (sfCanonΓL1_has_level_data ro hnd) (sfCanonΓL1_has_name_eq_ro ro hnd) xs m Q _ hs)

/-- Total-safety WP for compiled `lk_level_list_eq` across ALL `List LkLevel` (`< 2^31`). -/
theorem lk_level_list_eq_roSafe_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hLevEq : Γ.Has "lk_level_eq" lkLevelEqRoSafeSpec) :
    ∀ xs m Q X, lkLevelListEqRoSafeSpec xs m Q X → Func.wp Γ lk_level_list_eq.body xs m Q X := by
  dsimp [lk_level_list_eq]
  rintro ⟨rt, pool, us0, vs0, ⟨⟩⟩ m0 Q X ⟨lu0, lv0, regs0, live0, mR, hm0, hu0, hv0, hQ0⟩
  unfold Func.wp lk_level_list_eq_body
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List LkLevel × List LkLevel × List RegionEntry)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.1.length)
    (fun s => let (us, vs, lu, lv, regs) := s
      SameRegionsGeom regs0 regs ∧ UpLevelListAtFull mR us lu ∧ UpLevelListAtFull mR vs lv)
    (fun s => MultiHeapInv rt s.2.2.2.2 live0 ⋆ Eq mR) emp
    (fun _L hL => hL (us0, vs0, lu0, lv0, regs0) m0
      ⟨SameRegionsGeom.refl regs0, hu0, hv0⟩ (by rw [sep_emp]; exact hm0))
    fun _L ⟨us, vs, lu, lv, regs⟩ m1 ⟨hgeom, hu, hv⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only [Blocks.get] at hgeom hu hv ⊢
  simp only [Blocks.get_here, wp_let_cmp_eq, wp_jnz, wp_ret, liftCmp, cast_eq,
    evalBits_eq_beq, beq_iff_eq, beq_eq_false_iff_ne, Arg.val]
  refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
  by_cases hptr : us = vs
  · subst hptr; clear ih; exact ⟨fun _ => hQ0 1#32 regs m1 hgeom hm1, fun h => absurd rfl h⟩
  · refine ⟨fun h => absurd h hptr, fun _ => ?_⟩
    refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
      (fun v m' => m1 = m' ∧ v = if lu.isEmpty then 1#32 else 0#32) ?_ ?_
    · rintro _J1 su _ ⟨rfl, rfl⟩
      refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
        (fun v m' => m1 = m' ∧ v = if lv.isEmpty then 1#32 else 0#32) ?_ ?_
      · rintro _J2 sv _ ⟨rfl, rfl⟩
        cases lu with
        | nil => cases lv with
          | nil => exact absurd (hu.trans hv.symm) hptr
          | cons _ _ =>
            have hq := hQ0 0#32 regs m1 hgeom hm1
            simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            sym => fsteps; tactic => exact hq
        | cons u us' => cases lv with
          | nil =>
            have hq := hQ0 0#32 regs m1 hgeom hm1
            simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            sym => fsteps; tactic => exact hq
          | cons v vs' =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            rcases hu with ⟨_, hpu, tpu, _, _, hmU, hhu, htu⟩
            rcases hv with ⟨_, hpv, tpv, _, _, hmV, hhv, htv⟩
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet
              refine upLevelFull_get0_lift hm1 (by framecalc using hmU) ?_
              apply wp_call_of_spec; apply hGet
              refine upLevelFull_get0_lift hm1 (by framecalc using hmV) ?_
              apply wp_call_of_spec; apply hLevEq; dsimp only [vals, Arg.val, lkLevelEqRoSafeSpec]
              refine ⟨u, v, regs, live0, mR, hm1, hhu, hhv, fun r regs' m2 hg' hm2 => ?_⟩
              by_cases hr1 : r = 1#32
              · subst hr1; refine FC.Head.head_wp_cmp_ne rfl rfl (eq2_cmp_f (by simp) ?_)
                apply wp_call_of_spec; apply hGet
                refine upLevelFull_get1_lift hm2 (by framecalc using hmU) ?_
                apply wp_call_of_spec; apply hGet
                refine upLevelFull_get1_lift hm2 (by framecalc using hmV) ?_
                exact ih (tpu, tpv, us', vs', regs') m2 (by simp)
                  ⟨SameRegionsGeom.trans hgeom hg', htu, htv⟩ (by rw [sep_emp]; exact hm2)
              · exact FC.Head.head_wp_cmp_ne rfl rfl (eq2_cmp_t (bne_iff_ne.mpr hr1)
                  (hQ0 r regs' m2 (SameRegionsGeom.trans hgeom hg') hm2))
      · intro J2 hJ2; cases lv with
        | nil => subst hv; have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
                 have hj := hJ2 1#32 m1 ⟨rfl, rfl⟩; sym => fsteps; tactic => exact hj
        | cons _ _ =>
          rcases hv with ⟨_, _, _, _, hnsV, _⟩
          have hand := (isTaggedScalar_false_iff_and1_eq vs).mp hnsV
          have hj := hJ2 0#32 m1 ⟨rfl, rfl⟩; sym => fsteps; tactic => exact hj
    · intro J1 hJ1; cases lu with
      | nil => subst hu; have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
               have hj := hJ1 1#32 m1 ⟨rfl, rfl⟩; sym => fsteps; tactic => exact hj
      | cons _ _ =>
        rcases hu with ⟨_, _, _, _, hnsU, _⟩
        have hand := (isTaggedScalar_false_iff_and1_eq us).mp hnsU
        have hj := hJ1 0#32 m1 ⟨rfl, rfl⟩; sym => fsteps; tactic => exact hj

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkLevelListEqRoSafeSpec` for compiled
`lk_level_list_eq`. -/
theorem sfCanonΓL1_has_level_list_eq_roSafe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_list_eq" lkLevelListEqRoSafeSpec := by
  have hO : List.Sublist [lk_ctor_get] lkObj_fns := list_sub_filt (·.name == "lk_ctor_get") rfl
  have hL : List.Sublist [lk_level_eq, lk_level_list_eq] lkLevel_fns :=
    list_sub_filt (fun f => f.name == "lk_level_eq" || f.name == "lk_level_list_eq") rfl
  have hCore : List.Sublist ([lk_ctor_get, lk_level_eq] ++ [lk_level_list_eq])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) hL
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get, lk_level_eq]) (f := lk_level_list_eq)
    (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_level_list_eq_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_level_list_eq_roSafe_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
      (sfCanonΓL1_has_level_eq_roSafe ro hnd) xs m Q _ hs)

end

/-! ## 5. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 upNatAt_lift_m_pg
#assert_std3 lkStringMemAt_lift_m_pg
#assert_std3 upNameAt_lift_m_pg
#assert_std3 upLitAt_lift_m_pg
#assert_std3 upIntAt_lift_m_pg
#assert_std3 upSubstringRawAt_lift_m_pg
#assert_std3 lkListMemAt_lift_m_pg
#assert_std3 upPreresolvedAt_lift_m_pg
#assert_std3 lkLitEqRoSafeSpec
#assert_std3 lk_lit_eq_roSafe_wp
#assert_std3 sfCanonΓL1_has_lit_eq_roSafe
#assert_std3 lkSubstringRawEqRoSafeSpec
#assert_std3 lk_substring_raw_eq_roSafe_wp
#assert_std3 sfCanonΓL1_has_substring_raw_eq_roSafe
#assert_std3 lkPreresolvedListEqRoSafeSpec
#assert_std3 lk_preresolved_list_eq_roSafe_wp
#assert_std3 sfCanonΓL1_has_preresolved_list_eq_roSafe
#assert_std3 lkLevelEqRoSafeSpec
#assert_std3 lkLevelListEqRoSafeSpec
#assert_std3 lk_level_eq_roSafe_wp
#assert_std3 sfCanonΓL1_has_level_eq_roSafe
#assert_std3 lk_level_list_eq_roSafe_wp
#assert_std3 sfCanonΓL1_has_level_list_eq_roSafe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeExprEq
