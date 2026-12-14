/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgWorldWitness
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import Kraken.Separation

/-!
# Concrete Finite-`Mem 64` Inhabitant of `LkExprWorldOps` (`ProofsCoreAlgWorldWitnessExpr.lean`)

Completes the finite-`Mem 64` non-vacuity witness suite by constructing
`lkPersistExprWorldOps : LkExprWorldOps (lkPersistBaseWorld ...)` with `0` `sorry`, `<= std3`,
and `C191`-clean separation proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgWorldWitnessExpr

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgWorldWitness

public section

private theorem lkPersListAt_depthBounded {mP : Mem 64} :
    ∀ {us : List LkLevel} {p : BitVec 64},
      lkPersListAt (lkPersExpLevelAt mP) mP us p → ∀ u ∈ us, u.DepthBounded
  | [], _, _, _, h => nomatch h
  | _ :: _, _, ⟨_, _, _, _, _, _, _, _, hu, htl⟩, _, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact lkPersExpLevelAt_depthBounded hu
    · exact lkPersListAt_depthBounded htl _ hmem'

private theorem lkPersExprAt_bvrBounded {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {mP : Mem 64} :
    ∀ {e : LkExpr} {p : BitVec 64}, lkPersExprAt NatAt IntAt mP e p → e.BVarRangeBounded
  | .bvar _, _, ⟨_, _, hlt, _⟩ => hlt
  | .fvar _, _, _ | .mvar _, _, _ | .lit _, _, _ => trivial
  | .sort _, _, ⟨_, _, _, _, _, _, _, _, _, hu⟩ => lkPersExpLevelAt_depthBounded hu
  | .const _ _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, hus⟩ => lkPersListAt_depthBounded hus
  | .app _ _, _, ⟨_, _, _, _, _, _, _, _, _, _, hf, ha⟩ =>
    ⟨lkPersExprAt_bvrBounded hf, lkPersExprAt_bvrBounded ha⟩
  | .lam _ _ _ _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, ht, hb⟩ =>
    ⟨lkPersExprAt_bvrBounded ht, lkPersExprAt_bvrBounded hb⟩
  | .forallE _ _ _ _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, ht, hb⟩ =>
    ⟨lkPersExprAt_bvrBounded ht, lkPersExprAt_bvrBounded hb⟩
  | .letE _ _ _ _ _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ht, hv, hb⟩ =>
    ⟨lkPersExprAt_bvrBounded ht, lkPersExprAt_bvrBounded hv, lkPersExprAt_bvrBounded hb⟩

private theorem lkRepProbeInsert_some_mem :
    ∀ (slots : List LkRepEntryVal) (mask : Nat) (key : BitVec 64) (off : BitVec 32)
      (idx fuel : Nat) {j : Nat} {ov : BitVec 64},
      lkRepProbeInsert slots mask key off idx fuel = some (j, some ov) →
      ∃ ent ∈ slots, ent.key = key ∧ ent.offset = off ∧ ent.val = ov
  | _, _, _, _, _, 0, _, _, h => by simp [lkRepProbeInsert] at h
  | slots, mask, key, off, idx, fuel + 1, j, ov, h => by
    unfold lkRepProbeInsert at h
    cases hget : slots[idx]? with
    | none => rw [hget] at h; cases h
    | some ent =>
      rw [hget] at h; dsimp only at h
      by_cases h0 : ent.key = 0#64
      · rw [ite_eq_left h0] at h; cases h
      · rw [ite_eq_right h0] at h
        by_cases hm : ent.key = key ∧ ent.offset = off
        · rw [ite_eq_left hm] at h
          cases h
          exact ⟨ent, List.mem_of_getElem? hget, hm.1, hm.2, rfl⟩
        · rw [ite_eq_right hm] at h
          exact lkRepProbeInsert_some_mem slots mask key off ((idx + 1) &&& mask) fuel h

private theorem list_mem_of_mem_set_w {α : Type} {xs : List α} {idx : Nat} {v x : α}
    (hx : x ∈ xs.set idx v) : x ∈ xs ∨ x = v := by
  induction xs generalizing idx with
  | nil => simp at hx
  | cons a as ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem a h)
    | succ k =>
      simp only [List.set_cons_succ, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact Or.inl List.mem_cons_self
      · rcases ih h with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem a h1)
        · exact Or.inr h2

private theorem lkRepEntry_to_region24_w {p : BitVec 64} {e : LkRepEntryVal}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (e.atPtr p ⋆ F) m) :
    (region p 24 ⋆ F) m := by
  unfold LkRepEntryVal.atPtr at hm
  have h1 : (region p 8 ⋆ (cell (t := i32) (p + 8#64) e.offset ⋆
      cell (t := i32) (p + 12#64) e.pad ⋆ cell64 (p + 16#64) e.val ⋆ F)) m :=
    sep_mono (P' := region p 8) (fun _ hx => cell_to_region hx)
      (by fperm hm : (cell64 p e.key ⋆ (cell (t := i32) (p + 8#64) e.offset ⋆
        cell (t := i32) (p + 12#64) e.pad ⋆ cell64 (p + 16#64) e.val ⋆ F)) m)
  have h2 : (region (p + 8#64) 4 ⋆ (region p 8 ⋆
      cell (t := i32) (p + 12#64) e.pad ⋆ cell64 (p + 16#64) e.val ⋆ F)) m :=
    sep_mono (P' := region (p + 8#64) 4) (fun _ hx => cell_to_region hx)
      (by fperm h1 : (cell (t := i32) (p + 8#64) e.offset ⋆ (region p 8 ⋆
        cell (t := i32) (p + 12#64) e.pad ⋆ cell64 (p + 16#64) e.val ⋆ F)) m)
  have h3 : (region (p + 12#64) 4 ⋆ (region p 8 ⋆ region (p + 8#64) 4 ⋆
      cell64 (p + 16#64) e.val ⋆ F)) m :=
    sep_mono (P' := region (p + 12#64) 4) (fun _ hx => cell_to_region hx)
      (by fperm h2 : (cell (t := i32) (p + 12#64) e.pad ⋆ (region p 8 ⋆ region (p + 8#64) 4 ⋆
        cell64 (p + 16#64) e.val ⋆ F)) m)
  have h4 : (region (p + 16#64) 8 ⋆ (region p 8 ⋆ region (p + 8#64) 4 ⋆
      region (p + 12#64) 4 ⋆ F)) m :=
    sep_mono (P' := region (p + 16#64) 8) (fun _ hx => cell_to_region hx)
      (by fperm h3 : (cell64 (p + 16#64) e.val ⋆ (region p 8 ⋆ region (p + 8#64) 4 ⋆
        region (p + 12#64) 4 ⋆ F)) m)
  have hsp1 : region p 24 = (region p 8 ⋆ region (p + 8#64) 16) :=
    region_split_at (a := 8) (by decide) (by decide)
  have hsp2 : region (p + 8#64) 16 = (region (p + 8#64) 4 ⋆ region (p + 12#64) 12) := by
    rw [region_split_at (a := 4) (by decide) (by decide), BitVec.add_assoc]; rfl
  have hsp3 : region (p + 12#64) 12 = (region (p + 12#64) 4 ⋆ region (p + 16#64) 8) := by
    rw [region_split_at (a := 4) (by decide) (by decide), BitVec.add_assoc]; rfl
  rw [hsp1, hsp2, hsp3]; fperm h4

private theorem lkRepEntriesMem_to_region_w {base : BitVec 64} {xs : List LkRepEntryVal}
    {F : Mem 64 → Prop} {m : Mem 64} (hfit : xs.length * 24 < 2 ^ 64)
    (hm : (lkRepEntriesMem base xs ⋆ F) m) : (region base (xs.length * 24) ⋆ F) m := by
  induction xs generalizing base F with
  | nil => simp only [lkRepEntriesMem, List.length_nil, Nat.zero_mul, region_zero] at hm ⊢; exact hm
  | cons x xs ih =>
    simp only [lkRepEntriesMem, List.length_cons] at hm hfit ⊢
    have h1 := lkRepEntry_to_region24_w (F := lkRepEntriesMem (base + 24#64) xs ⋆ F) (by sep_ac hm)
    have h2 := ih (base := base + 24#64) (F := region base 24 ⋆ F) (by omega) (by sep_ac h1)
    have hsp : region base ((xs.length + 1) * 24) =
        (region base 24 ⋆ region (base + 24#64) (xs.length * 24)) := by
      rw [region_split_at (a := 24) (by omega) (by omega)]
      have hsub : (xs.length + 1) * 24 - 24 = xs.length * 24 := by omega
      rw [hsub]
    rw [hsp]; sep_ac h2

private theorem lkRepInline_to_region408 {craw a b c : BitVec 64} {slots : List LkRepEntryVal}
    {F : Mem 64 → Prop} {m : Mem 64} (hlen : slots.length = 16)
    (hm : (lkRepEntriesMem craw slots ⋆ cell64 (craw + 384#64) a ⋆
      cell64 (craw + 392#64) b ⋆ cell64 (craw + 400#64) c ⋆ F) m) :
    (region craw 408 ⋆ F) m := by
  have h1 : (region craw 384 ⋆ (cell64 (craw + 384#64) a ⋆ cell64 (craw + 392#64) b ⋆
      cell64 (craw + 400#64) c ⋆ F)) m := by
    have h := lkRepEntriesMem_to_region_w (by rw [hlen]; decide) (F := cell64 (craw + 384#64) a ⋆
      cell64 (craw + 392#64) b ⋆ cell64 (craw + 400#64) c ⋆ F) (by fperm hm)
    rwa [hlen] at h
  have h2 : (region (craw + 384#64) 8 ⋆ (region craw 384 ⋆ cell64 (craw + 392#64) b ⋆
      cell64 (craw + 400#64) c ⋆ F)) m :=
    sep_mono (P' := region (craw + 384#64) 8) (fun _ hx => cell_to_region hx)
      (by fperm h1 : (cell64 (craw + 384#64) a ⋆ (region craw 384 ⋆
        cell64 (craw + 392#64) b ⋆ cell64 (craw + 400#64) c ⋆ F)) m)
  have h3 : (region (craw + 392#64) 8 ⋆ (region craw 384 ⋆ region (craw + 384#64) 8 ⋆
      cell64 (craw + 400#64) c ⋆ F)) m :=
    sep_mono (P' := region (craw + 392#64) 8) (fun _ hx => cell_to_region hx)
      (by fperm h2 : (cell64 (craw + 392#64) b ⋆ (region craw 384 ⋆ region (craw + 384#64) 8 ⋆
        cell64 (craw + 400#64) c ⋆ F)) m)
  have h4 : (region (craw + 400#64) 8 ⋆ (region craw 384 ⋆ region (craw + 384#64) 8 ⋆
      region (craw + 392#64) 8 ⋆ F)) m :=
    sep_mono (P' := region (craw + 400#64) 8) (fun _ hx => cell_to_region hx)
      (by fperm h3 : (cell64 (craw + 400#64) c ⋆ (region craw 384 ⋆ region (craw + 384#64) 8 ⋆
        region (craw + 392#64) 8 ⋆ F)) m)
  have hsp1 : region craw 408 = (region craw 384 ⋆ region (craw + 384#64) 24) :=
    region_split_at (a := 384) (by decide) (by decide)
  have hsp2 : region (craw + 384#64) 24 =
      (region (craw + 384#64) 8 ⋆ region (craw + 392#64) 16) := by
    rw [region_split_at (a := 8) (by decide) (by decide), BitVec.add_assoc]; rfl
  have hsp3 : region (craw + 392#64) 16 =
      (region (craw + 392#64) 8 ⋆ region (craw + 400#64) 8) := by
    rw [region_split_at (a := 8) (by decide) (by decide), BitVec.add_assoc]; rfl
  rw [hsp1, hsp2, hsp3]; fperm h4

private theorem lkRepDestroySlots_persist {rt es : BitVec 64} {rm : LkRtMeta} {mP : Mem 64}
    {Fc F : Mem 64 → Prop} (rest : List LkRepEntryVal) :
    ∀ (pref : List LkRepEntryVal) (m : Mem 64),
      (∀ ent ∈ rest, ent.key ≠ 0#64 → lkPersObjAt mP ent.val) →
      (lkRepEntriesMem es (pref ++ rest) ⋆ Fc ⋆
        (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F)) m →
      lkRepDestroySlotsSpec rt es Fc pref rest m (fun m1 =>
        ∃ slots', slots'.length = pref.length + rest.length ∧
          (lkRepEntriesMem es slots' ⋆ Fc ⋆
            (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F)) m1) := by
  induction rest with
  | nil =>
    intro pref m _ hm
    exact ⟨pref, by simp, by simpa using hm⟩
  | cons ent tl ih =>
    intro pref m hall hm
    unfold lkRepDestroySlotsSpec
    by_cases hk0 : ent.key = 0#64
    · rw [ite_eq_left hk0]
      have hsub := ih (pref ++ [ent]) m (fun e he => hall e (List.mem_cons_of_mem _ he))
        (by simpa [List.append_assoc] using hm)
      exact by
        simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsub
    · rw [ite_eq_right hk0]
      have hv : lkPersObjAt mP ent.val := hall ent List.mem_cons_self hk0
      refine pers_dec_mheap (F := lkRepEntriesMem es (pref ++ ent :: tl) ⋆ Fc ⋆ F) hv
        (by sep_ac hm) fun _ m1 hm1 => ?_
      refine ⟨MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F,
        by sep_ac hm1, fun m2 hm2 => ?_⟩
      have hsub := ih (pref ++ [⟨0#64, ent.offset, ent.pad, 1#64⟩]) m2
        (fun e he => hall e (List.mem_cons_of_mem _ he))
        (by simpa [List.append_assoc] using hm2)
      exact by
        simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsub

private theorem persist_upd_app_ok {rt pool : BitVec 64}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop} {mP : Mem 64}
    {hExprDet : LkExprMemDet NatAt IntAt mP}
    {s : Unit} {ext : AllocMap} {f a f' a' : LkExpr} {orig nfn narg : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64} {Q X}
    (horig : (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s (.app f a) orig)
    (hf' : (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s f' nfn)
    (ha' : (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s a' narg)
    (hm : ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv s ext ⋆ F) m)
    (hQ : ∀ r s' m', (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Step s s' →
      ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧
        (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s' (.app f' a') r)) →
      Q (r, ()) m') :
    lkExprUpdateAppSpec (rt, orig, nfn, narg, ()) m Q X := by
  obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
  rcases horig with ⟨hne0, hns, hdr, ofn, oarg, R, ht, ho, hrc, hmP, hof, hoa⟩
  have hm1 : ((cell64 (orig + 8#64) ofn ⋆ cell64 (orig + 16#64) oarg) ⋆
      (LeanObjHdr.bytesRep.atPtr orig hdr ⋆ cell64 (orig + 24#64) (LkExpr.app f a).data ⋆
       R)) mP := by sep_ac hmP
  have hm2 := sep_eq_lift hm1 hF
  dsimp only [lkExprUpdateAppSpec]
  refine ⟨ofn, oarg, LeanObjHdr.bytesRep.atPtr orig hdr ⋆
    cell64 (orig + 24#64) (LkExpr.app f a).data ⋆
    R ⋆ (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F), by fperm hm2, ?_⟩
  by_cases hsame : nfn = ofn ∧ narg = oarg
  · rw [ite_eq_left hsame]
    have hfeq : f' = f := hExprDet _ _ _ (lkPersExprAt_to_memAt hf')
      (hsame.1 ▸ lkPersExprAt_to_memAt hof)
    have haeq : a' = a := hExprDet _ _ _ (lkPersExprAt_to_memAt ha')
      (hsame.2 ▸ lkPersExprAt_to_memAt hoa)
    rcases hfeq with rfl; rcases haeq with rfl
    have hpersOrig : lkPersObjAt mP orig := Or.inr (Or.inr ⟨hdr, cell64 (orig + 8#64) ofn ⋆
      cell64 (orig + 16#64) oarg ⋆ cell64 (orig + 24#64) _ ⋆ R, hrc, by sep_ac hmP⟩)
    exact pers_dec_mheap (lkPersExprAt_pers hf') (by sep_ac hF) fun _ m1 hm1' =>
      pers_dec_mheap (lkPersExprAt_pers ha') hm1' fun _ m2 hm2' =>
        pers_inc_mheap hpersOrig hm2' fun m3 hm3' =>
          hQ orig () m3 trivial (inv_repack_eq hm3')
            (Or.inr ⟨hne0, ⟨hne0, hns, hdr, ofn, oarg, R, ht, ho, hrc, hmP, hof, hoa⟩⟩)
  · rw [ite_eq_right hsame]
    obtain ⟨fHdr, hfD⟩ := lkPersExpr_objData hF hf'
    obtain ⟨aHdr, haD⟩ := lkPersExpr_objData hF ha'
    dsimp only [lkExprMkAppSpec]
    refine ⟨fHdr, aHdr, f'.data, a'.data, [], AllocMap.empty, rm, Eq mP ⋆ F, hfD, haD,
      by sep_ac hF,
      fun m1 _ hm1' => pers_dec_mheap (lkPersExprAt_pers hf') (by sep_ac hm1') fun _ m2 hm2' =>
        pers_dec_mheap (lkPersExprAt_pers ha') hm2' fun _ m3 hm3' =>
          hQ 0#64 () m3 trivial (inv_repack_eq hm3') (Or.inl rfl),
      fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, _, hm'⟩ =>
        False.elim (mh_nil_false_8 hgeom hm')⟩

private theorem persist_upd_lam_ok {rt pool : BitVec 64}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop} {mP : Mem 64}
    {hExprDet : LkExprMemDet NatAt IntAt mP}
    {s : Unit} {ext : AllocMap} {nm : LkName} {ty b ty' b' : LkExpr} {bi : LkBinderInfo}
    {orig nty nb : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64} {Q X}
    (horig : (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s (.lam nm ty b bi) orig)
    (ht' : (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s ty' nty)
    (hb' : (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s b' nb)
    (hm : ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv s ext ⋆ F) m)
    (hQ : ∀ r s' m', (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Step s s' →
      ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧
        (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s' (.lam nm ty' b' bi) r)) →
      Q (r, ()) m') :
    lkExprUpdateBinderSpec 6 29#32 (rt, orig, nty, nb, ()) m Q X := by
  obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
  rcases horig with ⟨hne0, hns, hdr, np, oty, ob, R, ht, ho, hrc, hmP, hnm, hot, hob⟩
  have hm1 : ((cell64 (orig + 8#64) np ⋆ cell64 (orig + 16#64) oty ⋆
      cell64 (orig + 24#64) ob) ⋆ (LeanObjHdr.bytesRep.atPtr orig hdr ⋆
      cell64 (orig + 32#64) (LkExpr.lam nm ty b bi).data ⋆
      cell (t := i8) (orig + 40#64) bi.toU8 ⋆ R)) mP := by sep_ac hmP
  have hm2 := sep_eq_lift hm1 hF
  dsimp only [lkExprUpdateBinderSpec]
  refine ⟨np, oty, ob, LeanObjHdr.bytesRep.atPtr orig hdr ⋆
    cell64 (orig + 32#64) (LkExpr.lam nm ty b bi).data ⋆
    cell (t := i8) (orig + 40#64) bi.toU8 ⋆ R ⋆
    (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F), by fperm hm2, ?_⟩
  by_cases hsame : nty = oty ∧ nb = ob
  · rw [ite_eq_left hsame]
    have hteq : ty' = ty := hExprDet _ _ _ (lkPersExprAt_to_memAt ht')
      (hsame.1 ▸ lkPersExprAt_to_memAt hot)
    have hbeq : b' = b := hExprDet _ _ _ (lkPersExprAt_to_memAt hb')
      (hsame.2 ▸ lkPersExprAt_to_memAt hob)
    rcases hteq with rfl; rcases hbeq with rfl
    have hpersOrig : lkPersObjAt mP orig := lkPersExprAt_pers
      (e := .lam nm ty' b' bi) ⟨hne0, hns, hdr, np, oty, ob, R, ht, ho, hrc, hmP, hnm, hot, hob⟩
    exact pers_dec_mheap (lkPersExprAt_pers ht') (by sep_ac hF) fun _ m1 hm1' =>
      pers_dec_mheap (lkPersExprAt_pers hb') hm1' fun _ m2 hm2' =>
        pers_inc_mheap hpersOrig hm2' fun m3 hm3' =>
          hQ orig () m3 trivial (inv_repack_eq hm3')
            (Or.inr ⟨hne0, ⟨hne0, hns, hdr, np, oty, ob, R, ht, ho, hrc, hmP, hnm, hot, hob⟩⟩)
  · rw [ite_eq_right hsame]
    refine pers_inc_mheap (F := F) (lkPersNameAt_pers hnm) (by sep_ac hF) fun m1 hm1' => ?_
    have hF1 : ((MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F) ⋆ Eq mP) m1 := by
      fperm hm1'
    have hm_bi : ((LeanObjHdr.bytesRep.atPtr orig hdr ⋆ cell (t := i8) (orig + 40#64) bi.toU8) ⋆
        (cell64 (orig + 8#64) np ⋆ cell64 (orig + 16#64) oty ⋆ cell64 (orig + 24#64) ob ⋆
         cell64 (orig + 32#64) (LkExpr.lam nm ty b bi).data ⋆ R)) mP := by sep_ac hmP
    have hm_bi2 := sep_eq_lift hm_bi hF1
    refine ⟨hns, hdr, cell64 (orig + 8#64) np ⋆ cell64 (orig + 16#64) oty ⋆
      cell64 (orig + 24#64) ob ⋆ cell64 (orig + 32#64) (LkExpr.lam nm ty b bi).data ⋆ R ⋆
      (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F), ?_⟩
    rw [ite_eq_left (Or.inl ht)]
    refine ⟨bi.toU8, by fperm hm_bi2, ?_⟩
    obtain ⟨tHdr, htD⟩ := lkPersExpr_objData hF1 ht'
    obtain ⟨bHdr, hbD⟩ := lkPersExpr_objData hF1 hb'
    dsimp only [lkExprMkBinderSpec]
    refine ⟨tHdr, bHdr, ty'.data, b'.data, [], AllocMap.empty, rm, Eq mP ⋆ F, htD, hbD,
      by fperm hm1',
      fun m2 _ hm2' => pers_dec_mheap (lkPersNameAt_pers hnm) (by sep_ac hm2') fun _ m3 hm3' =>
        pers_dec_mheap (lkPersExprAt_pers ht') hm3' fun _ m4 hm4' =>
          pers_dec_mheap (lkPersExprAt_pers hb') hm4' fun _ m5 hm5' =>
            hQ 0#64 () m5 trivial (inv_repack_eq hm5') (Or.inl rfl),
      fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, _, hm'⟩ =>
        False.elim (mh_nil_false_10 hgeom hm')⟩

private theorem persist_upd_forall_ok {rt pool : BitVec 64}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop} {mP : Mem 64}
    {hExprDet : LkExprMemDet NatAt IntAt mP}
    {s : Unit} {ext : AllocMap} {nm : LkName} {ty b ty' b' : LkExpr} {bi : LkBinderInfo}
    {orig nty nb : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64} {Q X}
    (horig :
      (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s (.forallE nm ty b bi) orig)
    (ht' : (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s ty' nty)
    (hb' : (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s b' nb)
    (hm : ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv s ext ⋆ F) m)
    (hQ : ∀ r s' m', (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Step s s' →
      ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧
        (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s'
          (.forallE nm ty' b' bi) r)) →
      Q (r, ()) m') :
    lkExprUpdateBinderSpec 7 31#32 (rt, orig, nty, nb, ()) m Q X := by
  obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
  rcases horig with ⟨hne0, hns, hdr, np, oty, ob, R, ht, ho, hrc, hmP, hnm, hot, hob⟩
  have hm1 : ((cell64 (orig + 8#64) np ⋆ cell64 (orig + 16#64) oty ⋆
      cell64 (orig + 24#64) ob) ⋆ (LeanObjHdr.bytesRep.atPtr orig hdr ⋆
      cell64 (orig + 32#64) (LkExpr.forallE nm ty b bi).data ⋆
      cell (t := i8) (orig + 40#64) bi.toU8 ⋆ R)) mP := by sep_ac hmP
  have hm2 := sep_eq_lift hm1 hF
  dsimp only [lkExprUpdateBinderSpec]
  refine ⟨np, oty, ob, LeanObjHdr.bytesRep.atPtr orig hdr ⋆
    cell64 (orig + 32#64) (LkExpr.forallE nm ty b bi).data ⋆
    cell (t := i8) (orig + 40#64) bi.toU8 ⋆ R ⋆
    (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F), by fperm hm2, ?_⟩
  by_cases hsame : nty = oty ∧ nb = ob
  · rw [ite_eq_left hsame]
    have hteq : ty' = ty := hExprDet _ _ _ (lkPersExprAt_to_memAt ht')
      (hsame.1 ▸ lkPersExprAt_to_memAt hot)
    have hbeq : b' = b := hExprDet _ _ _ (lkPersExprAt_to_memAt hb')
      (hsame.2 ▸ lkPersExprAt_to_memAt hob)
    rcases hteq with rfl; rcases hbeq with rfl
    have hpersOrig : lkPersObjAt mP orig := lkPersExprAt_pers
      (e := .forallE nm ty' b' bi) ⟨hne0, hns, hdr, np, oty, ob, R, ht, ho, hrc, hmP, hnm, hot, hob⟩
    exact pers_dec_mheap (lkPersExprAt_pers ht') (by sep_ac hF) fun _ m1 hm1' =>
      pers_dec_mheap (lkPersExprAt_pers hb') hm1' fun _ m2 hm2' =>
        pers_inc_mheap hpersOrig hm2' fun m3 hm3' =>
          hQ orig () m3 trivial (inv_repack_eq hm3')
            (Or.inr ⟨hne0, ⟨hne0, hns, hdr, np, oty, ob, R, ht, ho, hrc, hmP, hnm, hot, hob⟩⟩)
  · rw [ite_eq_right hsame]
    refine pers_inc_mheap (F := F) (lkPersNameAt_pers hnm) (by sep_ac hF) fun m1 hm1' => ?_
    have hF1 : ((MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F) ⋆ Eq mP) m1 := by
      fperm hm1'
    have hm_bi : ((LeanObjHdr.bytesRep.atPtr orig hdr ⋆ cell (t := i8) (orig + 40#64) bi.toU8) ⋆
        (cell64 (orig + 8#64) np ⋆ cell64 (orig + 16#64) oty ⋆ cell64 (orig + 24#64) ob ⋆
         cell64 (orig + 32#64) (LkExpr.forallE nm ty b bi).data ⋆ R)) mP := by sep_ac hmP
    have hm_bi2 := sep_eq_lift hm_bi hF1
    refine ⟨hns, hdr, cell64 (orig + 8#64) np ⋆ cell64 (orig + 16#64) oty ⋆
      cell64 (orig + 24#64) ob ⋆ cell64 (orig + 32#64) (LkExpr.forallE nm ty b bi).data ⋆ R ⋆
      (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F), ?_⟩
    rw [ite_eq_left (Or.inr ht)]
    refine ⟨bi.toU8, by fperm hm_bi2, ?_⟩
    obtain ⟨tHdr, htD⟩ := lkPersExpr_objData hF1 ht'
    obtain ⟨bHdr, hbD⟩ := lkPersExpr_objData hF1 hb'
    dsimp only [lkExprMkBinderSpec]
    refine ⟨tHdr, bHdr, ty'.data, b'.data, [], AllocMap.empty, rm, Eq mP ⋆ F, htD, hbD,
      by fperm hm1',
      fun m2 _ hm2' => pers_dec_mheap (lkPersNameAt_pers hnm) (by sep_ac hm2') fun _ m3 hm3' =>
        pers_dec_mheap (lkPersExprAt_pers ht') hm3' fun _ m4 hm4' =>
          pers_dec_mheap (lkPersExprAt_pers hb') hm4' fun _ m5 hm5' =>
            hQ 0#64 () m5 trivial (inv_repack_eq hm5') (Or.inl rfl),
      fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, _, hm'⟩ =>
        False.elim (mh_nil_false_10 hgeom hm')⟩

private theorem persist_upd_let_ok {rt pool : BitVec 64}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop} {mP : Mem 64}
    {hExprDet : LkExprMemDet NatAt IntAt mP}
    {s : Unit} {ext : AllocMap} {nm : LkName} {ty val b ty' val' b' : LkExpr} {nd : Bool}
    {orig nty nval nb : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64} {Q X}
    (horig :
      (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s (.letE nm ty val b nd) orig)
    (ht' : (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s ty' nty)
    (hv' : (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s val' nval)
    (hb' : (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s b' nb)
    (hm : ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv s ext ⋆ F) m)
    (hQ : ∀ r s' m', (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Step s s' →
      ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧
        (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s'
          (.letE nm ty' val' b' nd) r)) →
      Q (r, ()) m') :
    lkExprUpdateLetSpec (rt, orig, nty, nval, nb, ()) m Q X := by
  obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
  rcases horig with ⟨hne0, hns, hdr, np, oty, oval, ob, R, ht, ho, hrc, hmP, hnm, hot, hov, hob⟩
  have hm1 : ((cell64 (orig + 8#64) np ⋆ cell64 (orig + 16#64) oty ⋆
      cell64 (orig + 24#64) oval ⋆ cell64 (orig + 32#64) ob) ⋆
      (LeanObjHdr.bytesRep.atPtr orig hdr ⋆
      cell64 (orig + 40#64) (LkExpr.letE nm ty val b nd).data ⋆
      cell (t := i8) (orig + 48#64) (if nd then 1#8 else 0#8) ⋆ R)) mP := by sep_ac hmP
  have hm2 := sep_eq_lift hm1 hF
  dsimp only [lkExprUpdateLetSpec]
  refine ⟨np, oty, oval, ob, LeanObjHdr.bytesRep.atPtr orig hdr ⋆
    cell64 (orig + 40#64) (LkExpr.letE nm ty val b nd).data ⋆
    cell (t := i8) (orig + 48#64) (if nd then 1#8 else 0#8) ⋆ R ⋆
    (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F), by fperm hm2, ?_⟩
  by_cases hsame : nty = oty ∧ nval = oval ∧ nb = ob
  · rw [ite_eq_left hsame]
    have hteq : ty' = ty := hExprDet _ _ _ (lkPersExprAt_to_memAt ht')
      (hsame.1 ▸ lkPersExprAt_to_memAt hot)
    have hveq : val' = val := hExprDet _ _ _ (lkPersExprAt_to_memAt hv')
      (hsame.2.1 ▸ lkPersExprAt_to_memAt hov)
    have hbeq : b' = b := hExprDet _ _ _ (lkPersExprAt_to_memAt hb')
      (hsame.2.2 ▸ lkPersExprAt_to_memAt hob)
    rcases hteq with rfl; rcases hveq with rfl; rcases hbeq with rfl
    have hpersOrig : lkPersObjAt mP orig := lkPersExprAt_pers
      (e := .letE nm ty' val' b' nd) ⟨hne0, hns, hdr, np, oty, oval, ob, R, ht, ho, hrc, hmP, hnm,
        hot, hov, hob⟩
    exact pers_dec_mheap (lkPersExprAt_pers ht') (by sep_ac hF) fun _ m1 hm1' =>
      pers_dec_mheap (lkPersExprAt_pers hv') hm1' fun _ m2 hm2' =>
        pers_dec_mheap (lkPersExprAt_pers hb') hm2' fun _ m3 hm3' =>
          pers_inc_mheap hpersOrig hm3' fun m4 hm4' =>
            hQ orig () m4 trivial (inv_repack_eq hm4')
              (Or.inr ⟨hne0, ⟨hne0, hns, hdr, np, oty, oval, ob, R, ht, ho, hrc, hmP, hnm,
                hot, hov, hob⟩⟩)
  · rw [ite_eq_right hsame]
    refine pers_inc_mheap (F := F) (lkPersNameAt_pers hnm) (by sep_ac hF) fun m1 hm1' => ?_
    have hF1 : ((MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F) ⋆ Eq mP) m1 := by
      fperm hm1'
    have hm_nd : ((LeanObjHdr.bytesRep.atPtr orig hdr ⋆
        cell (t := i8) (orig + 48#64) (if nd then 1#8 else 0#8)) ⋆
        (cell64 (orig + 8#64) np ⋆ cell64 (orig + 16#64) oty ⋆
         cell64 (orig + 24#64) oval ⋆ cell64 (orig + 32#64) ob ⋆
         cell64 (orig + 40#64) (LkExpr.letE nm ty val b nd).data ⋆ R)) mP := by sep_ac hmP
    have hm_nd2 := sep_eq_lift hm_nd hF1
    refine ⟨hns, hdr, cell64 (orig + 8#64) np ⋆ cell64 (orig + 16#64) oty ⋆
      cell64 (orig + 24#64) oval ⋆ cell64 (orig + 32#64) ob ⋆
      cell64 (orig + 40#64) (LkExpr.letE nm ty val b nd).data ⋆ R ⋆
      (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F), ?_⟩
    rw [ite_eq_left ht]
    refine ⟨if nd then 1#8 else 0#8, by fperm hm_nd2, ?_⟩
    obtain ⟨tHdr, htD⟩ := lkPersExpr_objData hF1 ht'
    obtain ⟨vHdr, hvD⟩ := lkPersExpr_objData hF1 hv'
    obtain ⟨bHdr, hbD⟩ := lkPersExpr_objData hF1 hb'
    dsimp only [lkExprMkLetSpec]
    refine ⟨tHdr, vHdr, bHdr, ty'.data, val'.data, b'.data, [], AllocMap.empty, rm, Eq mP ⋆ F,
      htD, hvD, hbD, by fperm hm1',
      fun m2 _ hm2' => pers_dec_mheap (lkPersNameAt_pers hnm) (by sep_ac hm2') fun _ m3 hm3' =>
        pers_dec_mheap (lkPersExprAt_pers ht') hm3' fun _ m4 hm4' =>
          pers_dec_mheap (lkPersExprAt_pers hv') hm4' fun _ m5 hm5' =>
            pers_dec_mheap (lkPersExprAt_pers hb') hm5' fun _ m6 hm6' =>
              hQ 0#64 () m6 trivial (inv_repack_eq hm6') (Or.inl rfl),
      fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, _, hm'⟩ =>
        False.elim (mh_nil_false_11 hgeom hm')⟩

private theorem persist_upd_binding_bi_ok {rt pool : BitVec 64}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop} {mP : Mem 64}
    {hExprDet : LkExprMemDet NatAt IntAt mP}
    {s : Unit} {ext : AllocMap} {nm : LkName} {ty b ty' b' : LkExpr} {bi nbi : LkBinderInfo}
    {orig nty nb : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64} {Q X}
    (horig :
      (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s (.forallE nm ty b bi) orig)
    (ht' : (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s ty' nty)
    (hb' : (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s b' nb)
    (hm : ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv s ext ⋆ F) m)
    (hQ : ∀ r s' m', (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Step s s' →
      ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧
        (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s'
          (.forallE nm ty' b' nbi) r)) →
      Q (r, ()) m') :
    lkExprUpdateBindingBiSpec (rt, orig, nty, nb, nbi.toU8.setWidth 32, ()) m Q X := by
  obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
  rcases horig with ⟨hne0, hns, hdr, np, oty, ob, R, ht, ho, hrc, hmP, hnm, hot, hob⟩
  have hm1 : ((LeanObjHdr.bytesRep.atPtr orig hdr ⋆ cell (t := i8) (orig + 40#64) bi.toU8 ⋆
      cell64 (orig + 8#64) np ⋆ cell64 (orig + 16#64) oty ⋆ cell64 (orig + 24#64) ob) ⋆
      (cell64 (orig + 32#64) (LkExpr.forallE nm ty b bi).data ⋆ R)) mP := by sep_ac hmP
  have hm2 := sep_eq_lift hm1 hF
  dsimp only [lkExprUpdateBindingBiSpec]
  refine ⟨hns, hdr, bi.toU8, np, oty, ob,
    cell64 (orig + 32#64) (LkExpr.forallE nm ty b bi).data ⋆ R ⋆
    (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F), Or.inr ht, by fperm hm2, ?_⟩
  have hnbi_eq : (nbi.toU8.setWidth 32 &&& 3#32) = nbi.toU8.setWidth 32 := by
    cases nbi <;> decide
  by_cases hsame : nty = oty ∧ nb = ob ∧ (nbi.toU8.setWidth 32 &&& 3#32) = bi.toU8.setWidth 32
  · rw [ite_eq_left hsame]
    have hteq : ty' = ty := hExprDet _ _ _ (lkPersExprAt_to_memAt ht')
      (hsame.1 ▸ lkPersExprAt_to_memAt hot)
    have hbeq : b' = b := hExprDet _ _ _ (lkPersExprAt_to_memAt hb')
      (hsame.2.1 ▸ lkPersExprAt_to_memAt hob)
    have hbieq : nbi = bi := by
      have h := hsame.2.2; rw [hnbi_eq] at h
      cases nbi <;> cases bi <;> first | rfl | exact absurd h (by decide)
    rcases hteq with rfl; rcases hbeq with rfl; rcases hbieq with rfl
    have hpersOrig : lkPersObjAt mP orig := lkPersExprAt_pers
      (e := .forallE nm ty' b' nbi) ⟨hne0, hns, hdr, np, oty, ob, R, ht, ho, hrc, hmP, hnm,
        hot, hob⟩
    exact pers_dec_mheap (lkPersExprAt_pers ht') (by sep_ac hF) fun _ m1 hm1' =>
      pers_dec_mheap (lkPersExprAt_pers hb') hm1' fun _ m2 hm2' =>
        pers_inc_mheap hpersOrig hm2' fun m3 hm3' =>
          hQ orig () m3 trivial (inv_repack_eq hm3')
            (Or.inr ⟨hne0, ⟨hne0, hns, hdr, np, oty, ob, R, ht, ho, hrc, hmP, hnm, hot, hob⟩⟩)
  · rw [ite_eq_right hsame]
    refine pers_inc_mheap (F := F) (lkPersNameAt_pers hnm) (by sep_ac hF) fun m1 hm1' => ?_
    have hF1 : ((MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F) ⋆ Eq mP) m1 := by
      fperm hm1'
    refine lkExprMemAt_tag_lift (e := .forallE nm ty b bi) hF1
      (lkPersExprAt_to_memAt ⟨hne0, hns, hdr, np, oty, ob, R, ht, ho, hrc, hmP, hnm, hot, hob⟩) ?_
    dsimp only [lkExprTag]
    rw [ite_eq_left rfl]
    obtain ⟨tHdr, htD⟩ := lkPersExpr_objData hF1 ht'
    obtain ⟨bHdr, hbD⟩ := lkPersExpr_objData hF1 hb'
    dsimp only [lkExprMkBinderSpec]
    refine ⟨tHdr, bHdr, ty'.data, b'.data, [], AllocMap.empty, rm, Eq mP ⋆ F, htD, hbD,
      by fperm hm1',
      fun m2 _ hm2' => pers_dec_mheap (lkPersNameAt_pers hnm) (by sep_ac hm2') fun _ m3 hm3' =>
        pers_dec_mheap (lkPersExprAt_pers ht') hm3' fun _ m4 hm4' =>
          pers_dec_mheap (lkPersExprAt_pers hb') hm4' fun _ m5 hm5' =>
            hQ 0#64 () m5 trivial (inv_repack_eq hm5') (Or.inl rfl),
      fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, _, hm'⟩ =>
        False.elim (mh_nil_false_10 hgeom hm')⟩

private theorem persist_rep_cache_insert_ok {rt pool : BitVec 64}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop} {mP : Mem 64}
    {hExprDet : LkExprMemDet NatAt IntAt mP}
    {s : Unit} {ext : AllocMap} {craw key val : BitVec 64} {off : BitVec 32}
    {f : Nat → LkExpr → LkExpr} {cb : LkRepCacheBuf craw} {e : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64} {Q X}
    (hwf : cb.Wf ext ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s) f)
    (he : (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s e key)
    (hval : (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s (f off.toNat e) val)
    (hm : ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv s ext ⋆ cb.mem ⋆ F) m)
    (hQ : ∀ r s' ext' (cb' : LkRepCacheBuf craw) m',
      (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Step s s' →
      ((cb'.es = cb.es ∧ ext' = ext) ∨
       (cb'.es ≠ craw ∧ ext cb'.es = none ∧
        ext' = AllocMap.insert
          (if cb.es = craw then ext else AllocMap.erase ext cb.es)
          cb'.es cb'.spilledCap)) →
      cb'.Wf ext' ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s') f →
      ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv s' ext' ⋆ cb'.mem ⋆ F) m' →
      Q (r, ()) m') :
    lkRepCacheInsertSpec (rt, craw, key, off, val, ()) m Q X := by
  obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq (F := cb.mem ⋆ F) (by sep_ac hm)
  have hinline : cb.es = craw := by
    by_cases h : cb.es = craw
    · exact h
    · have hne := hwf.2.2.2.2.2.2.1 h
      simp [AllocMap.empty] at hne
  have hmCb : (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆
      lkRepEntriesMem craw cb.slots ⋆ cell64 (craw + 384#64) craw ⋆
      cell64 (craw + 392#64) cb.mask ⋆ cell64 (craw + 400#64) cb.len ⋆ F) m := by
    unfold LkRepCacheBuf.mem at hF; rw [ite_eq_left hinline, hinline] at hF; sep_ac hF
  dsimp only [lkRepCacheInsertSpec]
  by_cases hk0 : key = 0#64
  · rw [ite_eq_left hk0]
    exact hQ 0#64 () AllocMap.empty cb m trivial (Or.inl ⟨rfl, rfl⟩) hwf hm
  · rw [ite_eq_right hk0]
    refine ⟨cb.mask, cb.len, MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆
      lkRepEntriesMem craw cb.slots ⋆ cell64 (craw + 384#64) craw ⋆ F, by sep_ac hmCb, ?_⟩
    by_cases hgrow : (cb.mask + 1#64).ult ((cb.len + 1#64) * 2#64) = true
    · rw [ite_eq_left hgrow]
      dsimp only [lkRepCacheGrowSpec]
      rcases hwf with ⟨hcap, hpow, hge16, hleMax, hesNe, hlen16, _, hinv⟩
      refine ⟨craw, cb.mask, cb.slots, [], AllocMap.empty,
        lkRtMetaMem rt rm ⋆ Eq mP ⋆ cell64 (craw + 400#64) cb.len ⋆ F,
        hcap, hpow, by omega, hleMax, by fperm hmCb, ?_⟩
      by_cases hbig : 0x04000000 < cb.slots.length * 2
      · rw [ite_eq_left hbig]
        exact hQ 0#64 () AllocMap.empty cb m trivial (Or.inl ⟨rfl, rfl⟩)
          ⟨hcap, hpow, hge16, hleMax, hesNe, hlen16, fun h => absurd hinline h, hinv⟩ hm
      · rw [ite_eq_right hbig]
        refine ⟨Or.inl rfl, fun m1 _ hm1 => ?_,
          fun ne neSlots regs' live' ncap m' _ _ _ _ hgeom hbr => ?_⟩
        · have hm1' : ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv ()
              AllocMap.empty ⋆ cb.mem ⋆ F) m1 := by
            have hinv1 : ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv ()
                AllocMap.empty ⋆ (cb.mem ⋆ F)) m1 :=
              inv_repack_eq (by
                unfold LkRepCacheBuf.mem; rw [ite_eq_left hinline, hinline]; fperm hm1)
            fperm hinv1
          exact hQ 0#64 () AllocMap.empty cb m1 trivial (Or.inl ⟨rfl, rfl⟩)
            ⟨hcap, hpow, hge16, hleMax, hesNe, hlen16, fun h => absurd hinline h, hinv⟩ hm1'
        · rw [ite_eq_left rfl] at hbr
          rcases hbr with ⟨rfl, hm'⟩
          exact False.elim (multiHeapInv_nil_insert_false
            (F := cell64 (craw + 384#64) ne ⋆
              cell64 (craw + 392#64) (BitVec.ofNat 64 (cb.slots.length * 2 - 1)) ⋆
              lkRepEntriesMem ne neSlots ⋆
              region (ne + BitVec.ofNat 64 (cb.slots.length * 2 * 24))
                (ncap - cb.slots.length * 2 * 24) ⋆
              lkRepEntriesMem craw cb.slots ⋆
              (lkRtMetaMem rt rm ⋆ Eq mP ⋆ cell64 (craw + 400#64) cb.len ⋆ F))
            hgeom (by fperm hm'))
    · rw [ite_eq_right hgrow]
      dsimp only [lkRepInsertAfterGrowSpec]
      rcases hwf with ⟨hcap, hpow, hge16, hleMax, hesNe, hlen16, _, hinv⟩
      refine ⟨craw, cb.mask, cb.len, cb.slots,
        MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F,
        hcap, by omega, by sep_ac hmCb, ?_⟩
      generalize hp : lkRepProbeInsert cb.slots cb.mask.toNat key off
        ((lkRepHash key off &&& cb.mask).toNat) cb.slots.length = pr
      cases pr with
      | none =>
        exact hQ 0#64 () AllocMap.empty cb m trivial (Or.inl ⟨rfl, rfl⟩)
          ⟨hcap, hpow, hge16, hleMax, hesNe, hlen16, fun h => absurd hinline h, hinv⟩ hm
      | some pr' =>
        rcases pr' with ⟨idx, oval⟩
        cases oval with
        | none =>
          refine pers_inc_mheap (F := lkRepEntriesMem craw cb.slots ⋆
              cell64 (craw + 384#64) craw ⋆ cell64 (craw + 392#64) cb.mask ⋆
              cell64 (craw + 400#64) cb.len ⋆ F)
            (lkPersExprAt_pers hval) (by sep_ac hmCb) fun m1 hm1 => ?_
          refine ⟨MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F,
            by sep_ac hm1, fun m2 hm2 => ?_⟩
          let cb' : LkRepCacheBuf craw :=
            ⟨craw, cb.mask, cb.len + 1#64, cb.slots.set idx ⟨key, off, 0#32, val⟩, 0⟩
          have hwf' : cb'.Wf AllocMap.empty (lkPersExprAt NatAt IntAt mP) f := by
            refine ⟨by simp [cb', hcap], by simpa [cb'] using hpow, by simp [cb', hge16],
              by simp [cb', hleMax], show craw ≠ 0#64 from hinline ▸ hesNe,
              fun _ => by simp [cb', hlen16 hinline],
              fun h => absurd rfl h, fun ent hmem hne => ?_⟩
            rcases list_mem_of_mem_set_w hmem with hold | rfl
            · exact hinv ent hold hne
            · exact ⟨e, he, hval⟩
          have hm2' : ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv ()
              AllocMap.empty ⋆ cb'.mem ⋆ F) m2 := by
            have hinv2 : ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv ()
                AllocMap.empty ⋆ (cb'.mem ⋆ F)) m2 :=
              inv_repack_eq (by
                unfold LkRepCacheBuf.mem; dsimp only [cb']; rw [ite_eq_left rfl]; fperm hm2)
            fperm hinv2
          exact hQ 1#64 () AllocMap.empty cb' m2 trivial (Or.inl ⟨hinline.symm, rfl⟩) hwf' hm2'
        | some oldVal =>
          obtain ⟨ent0, hent0, hkeq, _, hv0⟩ := lkRepProbeInsert_some_mem _ _ _ _ _ _ hp
          have hpersOld : lkPersObjAt mP oldVal := by
            obtain ⟨_, _, hv1⟩ := hinv ent0 hent0 (hkeq.symm ▸ hk0)
            rw [hv0] at hv1; exact lkPersExprAt_pers hv1
          refine pers_inc_mheap (F := lkRepEntriesMem craw cb.slots ⋆
              cell64 (craw + 384#64) craw ⋆ cell64 (craw + 392#64) cb.mask ⋆
              cell64 (craw + 400#64) cb.len ⋆ F)
            (lkPersExprAt_pers hval) (by sep_ac hmCb) fun m1 hm1 => ?_
          refine ⟨MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F,
            by sep_ac hm1, fun m2 hm2 => ?_⟩
          let pad0 := (cb.slots[idx]?.map (·.pad)).getD 0#32
          let cb' : LkRepCacheBuf craw :=
            ⟨craw, cb.mask, cb.len, cb.slots.set idx ⟨key, off, pad0, val⟩, 0⟩
          refine pers_dec_mheap (F := lkRepEntriesMem craw cb'.slots ⋆
              cell64 (craw + 384#64) craw ⋆ cell64 (craw + 392#64) cb.mask ⋆
              cell64 (craw + 400#64) cb.len ⋆ F) hpersOld (by sep_ac hm2) fun _ m3 hm3 => ?_
          have hwf' : cb'.Wf AllocMap.empty (lkPersExprAt NatAt IntAt mP) f := by
            refine ⟨by simp [cb', hcap], by simpa [cb'] using hpow, by simp [cb', hge16],
              by simp [cb', hleMax], show craw ≠ 0#64 from hinline ▸ hesNe,
              fun _ => by simp [cb', hlen16 hinline],
              fun h => absurd rfl h, fun ent hmem hne => ?_⟩
            rcases list_mem_of_mem_set_w hmem with hold | rfl
            · exact hinv ent hold hne
            · exact ⟨e, he, hval⟩
          have hm3' : ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv ()
              AllocMap.empty ⋆ cb'.mem ⋆ F) m3 := by
            have hinv3 : ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv ()
                AllocMap.empty ⋆ (cb'.mem ⋆ F)) m3 :=
              inv_repack_eq (by
                unfold LkRepCacheBuf.mem; dsimp only [cb']; rw [ite_eq_left rfl]; fperm hm3)
            fperm hinv3
          exact hQ 1#64 () AllocMap.empty cb' m3 trivial (Or.inl ⟨hinline.symm, rfl⟩) hwf' hm3'

private theorem persist_rep_cache_destroy_ok {rt pool : BitVec 64}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop} {mP : Mem 64}
    {hExprDet : LkExprMemDet NatAt IntAt mP}
    {s : Unit} {ext : AllocMap} {craw : BitVec 64}
    {f : Nat → LkExpr → LkExpr} {cb : LkRepCacheBuf craw}
    {F : Mem 64 → Prop} {m : Mem 64} {Q X}
    (hwf : cb.Wf ext ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealE s) f)
    (hm : ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv s ext ⋆ cb.mem ⋆ F) m)
    (hQ : ∀ s' m', (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Step s s' →
      ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv s'
          (if cb.es = craw then ext else AllocMap.erase ext cb.es) ⋆
        region craw 408 ⋆ F) m' → Q () m') :
    lkRepCacheDestroySpec (rt, craw, ()) m Q X := by
  obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq (F := cb.mem ⋆ F) (by sep_ac hm)
  have hinline : cb.es = craw := by
    by_cases h : cb.es = craw
    · exact h
    · have hne := hwf.2.2.2.2.2.2.1 h
      simp [AllocMap.empty] at hne
  rcases hwf with ⟨hcap, _, _, hleMax, hesNe, hlen16, _, hinv⟩
  have hmCb : (lkRepEntriesMem craw cb.slots ⋆
      (cell64 (craw + 384#64) craw ⋆ cell64 (craw + 392#64) cb.mask ⋆
       cell64 (craw + 400#64) cb.len) ⋆
      (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F)) m := by
    unfold LkRepCacheBuf.mem at hF; rw [ite_eq_left hinline, hinline] at hF; sep_ac hF
  dsimp only [lkRepCacheDestroySpec]
  refine ⟨craw, cb.mask, cb.len,
    MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F, ?_⟩
  rw [ite_eq_right (hinline ▸ hesNe)]
  refine ⟨cb.slots, hcap, by omega, hmCb, ?_⟩
  have hpersAll : ∀ ent ∈ cb.slots, ent.key ≠ 0#64 → lkPersObjAt mP ent.val :=
    fun ent hmE hne => let ⟨_, _, hv⟩ := hinv ent hmE hne; lkPersExprAt_pers hv
  have hloop := lkRepDestroySlots_persist (rt := rt) (es := craw) (rm := rm) (mP := mP)
    (Fc := cell64 (craw + 384#64) craw ⋆ cell64 (craw + 392#64) cb.mask ⋆
           cell64 (craw + 400#64) cb.len) (F := F) cb.slots [] m hpersAll hmCb
  have hmono : ∀ (pref rest : List LkRepEntryVal) (m0 : Mem 64)
      (Q1 Q2 : Mem 64 → Prop),
      lkRepDestroySlotsSpec rt craw
        (cell64 (craw + 384#64) craw ⋆ cell64 (craw + 392#64) cb.mask ⋆
         cell64 (craw + 400#64) cb.len) pref rest m0 Q1 →
      (∀ m', Q1 m' → Q2 m') →
      lkRepDestroySlotsSpec rt craw
        (cell64 (craw + 384#64) craw ⋆ cell64 (craw + 392#64) cb.mask ⋆
         cell64 (craw + 400#64) cb.len) pref rest m0 Q2 := by
    intro pref rest
    induction rest generalizing pref with
    | nil => intro _ _ _ h himp; exact himp _ h
    | cons ent tl ih =>
      intro m0 Q1 Q2 h himp
      unfold lkRepDestroySlotsSpec at h ⊢
      by_cases hk0 : ent.key = 0#64
      · rw [ite_eq_left hk0] at h ⊢; exact ih _ _ _ _ h himp
      · rw [ite_eq_right hk0] at h ⊢
        exact lkDecCoreSpec_mono h fun _ m1 ⟨F1, hm1, hcont⟩ =>
          ⟨F1, hm1, fun m2 hm2 => ih _ _ _ _ (hcont m2 hm2) himp⟩
  refine hmono [] cb.slots m _ _ hloop fun m1 ⟨slots', hlen', hm1⟩ => ?_
  rw [ite_eq_left rfl]
  refine ⟨lkRepEntriesMem craw slots' ⋆
    MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F,
    by sep_ac hm1, fun m2 hm2 => ?_⟩
  have hreg : (region craw 408 ⋆
      (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F)) m2 :=
    lkRepInline_to_region408 (by rw [hlen', List.length_nil, Nat.zero_add]; exact hlen16 hinline)
      (by sep_ac hm2)
  have hinv2 : ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv () AllocMap.empty ⋆
      (region craw 408 ⋆ F)) m2 := inv_repack_eq (by fperm hreg)
  rw [ite_eq_left hinline] at hQ
  exact hQ () m2 trivial (by fperm hinv2)

/-- Concrete finite-`Mem 64` inhabitant of `LkExprWorldOps` over `lkPersistBaseWorld`. -/
theorem lkPersistExprWorldOps (rt pool : BitVec 64)
    (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop) (mP : Mem 64)
    (hNatCompat : LkNatPairCompat NatAt mP)
    (hExprDet : LkExprMemDet NatAt IntAt mP) :
    LkExprWorldOps (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet) where
  expr_tag_ok := by
    intro s ext e p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    exact lkExprMemAt_tag_lift (F := MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F)
      hF (lkPersExprAt_to_memAt he) hQ
  expr_has_fvar_ok := by
    intro s ext e p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    dsimp only [lkExprHasFVarSpec]
    refine lkExprMemAt_data_lift (F := MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F)
      hF (lkPersExprAt_to_memAt he) ?_
    rw [(lkExpr_data_invariant e (lkPersExprAt_bvrBounded he)).2.1]; exact hQ
  expr_has_expr_mvar_ok := by
    intro s ext e p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    dsimp only [lkExprHasExprMVarSpec]
    refine lkExprMemAt_data_lift (F := MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F)
      hF (lkPersExprAt_to_memAt he) ?_
    rw [(lkExpr_data_invariant e (lkPersExprAt_bvrBounded he)).2.2.1]; exact hQ
  expr_has_level_param_ok := by
    intro s ext e p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    dsimp only [lkExprHasLevelParamSpec]
    refine lkExprMemAt_data_lift (F := MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F)
      hF (lkPersExprAt_to_memAt he) ?_
    rw [(lkExpr_data_invariant e (lkPersExprAt_bvrBounded he)).2.2.2.2.1]; exact hQ
  expr_loose_bvar_range_ok := by
    intro s ext e p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    exact lkExprMemAt_looseBVarRange_lift
      (F := MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F)
      hF (lkPersExprAt_to_memAt he) hQ
  expr_has_loose_bvars_ok := by
    intro s ext e p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    refine lkExprMemAt_hasLooseBVars_lift
      (F := MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F)
      hF (lkPersExprAt_to_memAt he) ?_
    by_cases hz : lkDataLooseBVarRange e.data = 0
    · rw [ite_eq_left hz] at hQ; rw [ite_eq_right (fun h => h hz)]; exact hQ
    · rw [ite_eq_right hz] at hQ; rw [ite_eq_left hz]; exact hQ
  expr_binder_info_ok := by
    intro s ext nm ty b bi p F m Q X hbi hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    dsimp only [lkExprBinderInfoSpec]
    rcases hbi with hlam | hfor
    · rcases hlam with ⟨_, hns, hdr, np, tp, bp, R, ht, _, _, hmP, _⟩
      refine ⟨hns, hdr, cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) bp ⋆
        cell64 (p + 32#64) (LkExpr.lam nm ty b bi).data ⋆ R ⋆
        (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F), ?_⟩
      rw [ite_eq_left (Or.inl ht)]
      have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell (t := i8) (p + 40#64) bi.toU8) ⋆
          (cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) bp ⋆
           cell64 (p + 32#64) (LkExpr.lam nm ty b bi).data ⋆ R)) mP := by sep_ac hmP
      have hm2 := sep_eq_lift hm1 hF
      exact ⟨bi.toU8, by fperm hm2, hQ⟩
    · rcases hfor with ⟨_, hns, hdr, np, tp, bp, R, ht, _, _, hmP, _⟩
      refine ⟨hns, hdr, cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) bp ⋆
        cell64 (p + 32#64) (LkExpr.forallE nm ty b bi).data ⋆ R ⋆
        (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F), ?_⟩
      rw [ite_eq_left (Or.inr ht)]
      have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell (t := i8) (p + 40#64) bi.toU8) ⋆
          (cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) bp ⋆
           cell64 (p + 32#64) (LkExpr.forallE nm ty b bi).data ⋆ R)) mP := by sep_ac hmP
      have hm2 := sep_eq_lift hm1 hF
      exact ⟨bi.toU8, by fperm hm2, hQ⟩
  expr_is_unshared_ok := by
    intro s ext e p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    exact lkExprMemAt_isLikelyUnshared_lift
      (F := MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F)
      hF (lkPersExprAt_to_memAt he) hQ
  expr_bvar_idx_ok := by
    intro s ext i p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases he with ⟨_, _, hlt, hdr, ip, R, _, _, _, hmP, _, hsc, hub⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 8#64) ip ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 16#64) (LkExpr.bvar i).data ⋆ R)) mP := by sep_ac hmP
    exact ⟨ip, _, by rw [add_off0]; exact sep_eq_lift hm1 hF, hQ ip hsc hub hlt⟩
  expr_fvar_name_ok := by
    intro s ext nm p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases he with ⟨_, _, hdr, np, R, _, _, _, hmP, hnm⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 8#64) np ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 16#64) (LkExpr.fvar nm).data ⋆ R)) mP := by sep_ac hmP
    exact ⟨np, _, by rw [add_off0]; exact sep_eq_lift hm1 hF, hQ np hnm⟩
  expr_mvar_name_ok := by
    intro s ext nm p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases he with ⟨_, _, hdr, np, R, _, _, _, hmP, hnm⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 8#64) np ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 16#64) (LkExpr.mvar nm).data ⋆ R)) mP := by sep_ac hmP
    exact ⟨np, _, by rw [add_off0]; exact sep_eq_lift hm1 hF, hQ np hnm⟩
  expr_sort_level_ok := by
    intro s ext u p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases he with ⟨_, _, hdr, up, R, _, _, _, hmP, hu⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 8#64) up ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 16#64) (LkExpr.sort u).data ⋆ R)) mP := by sep_ac hmP
    exact ⟨up, _, by rw [add_off0]; exact sep_eq_lift hm1 hF, hQ up hu⟩
  expr_const_name_ok := by
    intro s ext nm us p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases he with ⟨_, _, hdr, np, usp, R, _, _, _, hmP, hnm, _⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 8#64) np ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 16#64) usp ⋆ cell64 (p + 24#64) (LkExpr.const nm us).data ⋆ R)) mP := by
      sep_ac hmP
    exact ⟨np, _, by rw [add_off0]; exact sep_eq_lift hm1 hF, hQ np hnm⟩
  expr_const_levels_ok := by
    intro s ext nm us p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases he with ⟨_, _, hdr, np, usp, R, _, _, _, hmP, _, hus⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 16#64) usp ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 8#64) np ⋆ cell64 (p + 24#64) (LkExpr.const nm us).data ⋆ R)) mP := by
      sep_ac hmP
    exact ⟨usp, _, by rw [add_off1]; exact sep_eq_lift hm1 hF, hQ usp hus⟩
  expr_app_fn_ok := by
    intro s ext f a p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases he with ⟨_, _, hdr, fp, ap, R, _, _, _, hmP, hf, _⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 8#64) fp ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 16#64) ap ⋆ cell64 (p + 24#64) (LkExpr.app f a).data ⋆ R)) mP := by sep_ac hmP
    exact ⟨fp, _, by rw [add_off0]; exact sep_eq_lift hm1 hF, hQ fp hf⟩
  expr_app_arg_ok := by
    intro s ext f a p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases he with ⟨_, _, hdr, fp, ap, R, _, _, _, hmP, _, ha⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 16#64) ap ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 8#64) fp ⋆ cell64 (p + 24#64) (LkExpr.app f a).data ⋆ R)) mP := by sep_ac hmP
    exact ⟨ap, _, by rw [add_off1]; exact sep_eq_lift hm1 hF, hQ ap ha⟩
  expr_lam_dom_ok := by
    intro s ext nm ty b bi p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases he with ⟨_, _, hdr, np, tp, bp, R, _, _, _, hmP, _, ht, _⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 16#64) tp ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 8#64) np ⋆ cell64 (p + 24#64) bp ⋆
        cell64 (p + 32#64) (LkExpr.lam nm ty b bi).data ⋆
        cell (t := i8) (p + 40#64) bi.toU8 ⋆ R)) mP := by sep_ac hmP
    exact ⟨tp, _, by rw [add_off1]; exact sep_eq_lift hm1 hF, hQ tp ht⟩
  expr_lam_body_ok := by
    intro s ext nm ty b bi p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases he with ⟨_, _, hdr, np, tp, bp, R, _, _, _, hmP, _, _, hb⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 24#64) bp ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆
        cell64 (p + 32#64) (LkExpr.lam nm ty b bi).data ⋆
        cell (t := i8) (p + 40#64) bi.toU8 ⋆ R)) mP := by sep_ac hmP
    exact ⟨bp, _, by rw [add_off2]; exact sep_eq_lift hm1 hF, hQ bp hb⟩
  expr_forall_dom_ok := by
    intro s ext nm ty b bi p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases he with ⟨_, _, hdr, np, tp, bp, R, _, _, _, hmP, _, ht, _⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 16#64) tp ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 8#64) np ⋆ cell64 (p + 24#64) bp ⋆
        cell64 (p + 32#64) (LkExpr.forallE nm ty b bi).data ⋆
        cell (t := i8) (p + 40#64) bi.toU8 ⋆ R)) mP := by sep_ac hmP
    exact ⟨tp, _, by rw [add_off1]; exact sep_eq_lift hm1 hF, hQ tp ht⟩
  expr_forall_body_ok := by
    intro s ext nm ty b bi p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases he with ⟨_, _, hdr, np, tp, bp, R, _, _, _, hmP, _, _, hb⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 24#64) bp ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆
        cell64 (p + 32#64) (LkExpr.forallE nm ty b bi).data ⋆
        cell (t := i8) (p + 40#64) bi.toU8 ⋆ R)) mP := by sep_ac hmP
    exact ⟨bp, _, by rw [add_off2]; exact sep_eq_lift hm1 hF, hQ bp hb⟩
  expr_let_ty_ok := by
    intro s ext nm ty val b nd p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases he with ⟨_, _, hdr, np, tp, vp, bp, R, _, _, _, hmP, _, ht, _, _⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 16#64) tp ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 8#64) np ⋆ cell64 (p + 24#64) vp ⋆ cell64 (p + 32#64) bp ⋆
        cell64 (p + 40#64) (LkExpr.letE nm ty val b nd).data ⋆
        cell (t := i8) (p + 48#64) (if nd then 1#8 else 0#8) ⋆ R)) mP := by sep_ac hmP
    exact ⟨tp, _, by rw [add_off1]; exact sep_eq_lift hm1 hF, hQ tp ht⟩
  expr_let_val_ok := by
    intro s ext nm ty val b nd p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases he with ⟨_, _, hdr, np, tp, vp, bp, R, _, _, _, hmP, _, _, hv, _⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 24#64) vp ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆ cell64 (p + 32#64) bp ⋆
        cell64 (p + 40#64) (LkExpr.letE nm ty val b nd).data ⋆
        cell (t := i8) (p + 48#64) (if nd then 1#8 else 0#8) ⋆ R)) mP := by sep_ac hmP
    exact ⟨vp, _, by rw [add_off2]; exact sep_eq_lift hm1 hF, hQ vp hv⟩
  expr_let_body_ok := by
    intro s ext nm ty val b nd p F m Q X he hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases he with ⟨_, _, hdr, np, tp, vp, bp, R, _, _, _, hmP, _, _, _, hb⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 32#64) bp ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) vp ⋆
        cell64 (p + 40#64) (LkExpr.letE nm ty val b nd).data ⋆
        cell (t := i8) (p + 48#64) (if nd then 1#8 else 0#8) ⋆ R)) mP := by sep_ac hmP
    exact ⟨bp, _, by rw [add_off3]; exact sep_eq_lift hm1 hF, hQ bp hb⟩
  expr_mdata_expr_ok h := h.elim
  expr_proj_expr_ok h := h.elim
  name_eq_ok := by
    intro s ext na nb pa pb F m Q X ha hb hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    have hNC := lkNatPairCompat_lift_m hF hNatCompat
    exact ⟨NatAt, na, nb, hNC, lkNameMemDet_of_nat_det hNC.2,
      lkNameMemAt_lift_m hF (lkPersNameAt_to_memAt ha),
      lkNameMemAt_lift_m hF (lkPersNameAt_to_memAt hb), hQ⟩
  mk_bvar_ok := by
    intro s ext i F m Q X hilt hm hQ
    obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
    dsimp only [lkExprMkBVarSpec]
    have hsc : isTaggedScalar (lkBox (BitVec.ofNat 64 i)) = true := by
      unfold isTaggedScalar lkBox
      have h1 : (((BitVec.ofNat 64 i <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        cases k with
        | zero => simp
        | succ j =>
          have hj : (1#64 : BitVec 64).getLsbD (j + 1) = false :=
            (by decide : ∀ k : Fin 63, (1#64 : BitVec 64).getLsbD (k.val + 1) = false) ⟨j, by omega⟩
          simp [BitVec.getLsbD_and, hj]
      rw [h1]; rfl
    have hub : (lkUnbox (lkBox (BitVec.ofNat 64 i))).toNat = i := by
      have hlt63 : i < 2 ^ 63 := by unfold lkExprMaxBvr at hilt; omega
      have hEq : lkUnbox (lkBox (BitVec.ofNat 64 i)) = BitVec.ofNat 64 i := by
        unfold lkUnbox lkBox
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [BitVec.getLsbD_ushiftRight]
        by_cases hk63 : k < 63
        · have hj : (1#64 : BitVec 64).getLsbD (1 + k) = false := by
            rw [show 1 + k = k + 1 by omega]
            exact (by decide : ∀ j : Fin 63, (1#64 : BitVec 64).getLsbD (j.val + 1) = false)
              ⟨k, hk63⟩
          rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hj, Bool.or_false]
          have h1k : 1 + k < 64 := by omega
          have hsub : 1 + k - 1 = k := by omega
          have hnot : ¬ (1 + k < 1) := by omega
          simp [h1k, hsub, hnot]
        · have hkEq : k = 63 := by omega
          subst hkEq
          rw [BitVec.getLsbD_of_ge _ _ (by omega)]
          have htb : i.testBit 63 = false := by
            unfold Nat.testBit; rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt63]; rfl
          rw [BitVec.getLsbD_ofNat, htb]; rfl
      rw [hEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_right (by rw [hsc]; decide), hub, ite_eq_right (by omega)]
    refine ⟨[], AllocMap.empty, rm, Eq mP ⋆ F, by sep_ac hF, fun p m' hres => ?_⟩
    rcases hres with ⟨rfl, _, hm'⟩ | ⟨regs', cap, hgeom, _, _, _, _, _, _, hm'⟩
    · exact hQ 0#64 () m' trivial (inv_repack_eq (by sep_ac hm')) (Or.inl rfl)
    · exact False.elim (mh_nil_false_7 hgeom hm')
  mk_app_ok := by
    intro s ext f a fp ap F m Q X hf ha hm hQ
    obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
    obtain ⟨fHdr, hfD⟩ := lkPersExpr_objData hF hf
    obtain ⟨aHdr, haD⟩ := lkPersExpr_objData hF ha
    dsimp only [lkExprMkAppSpec]
    refine ⟨fHdr, aHdr, f.data, a.data, [], AllocMap.empty, rm, Eq mP ⋆ F, hfD, haD, by sep_ac hF,
      fun m1 _ hm1 => pers_dec_mheap (lkPersExprAt_pers hf) (by sep_ac hm1) fun _ m2 hm2 =>
        pers_dec_mheap (lkPersExprAt_pers ha) hm2 fun _ m3 hm3 =>
          hQ 0#64 () m3 trivial (inv_repack_eq hm3) (Or.inl rfl),
      fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, _, hm'⟩ =>
        False.elim (mh_nil_false_8 hgeom hm')⟩
  mk_sort_ok := by
    intro s ext u up F m Q X hu hm hQ
    obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
    dsimp only [lkExprMkSortSpec]
    refine ⟨u.data, [], AllocMap.empty, rm, Eq mP ⋆ F, lkPersExpLevelAt_data hF hu, by sep_ac hF,
      fun m1 _ hm1 => pers_dec_mheap (lkPersExpLevelAt_pers hu) (by sep_ac hm1) fun _ m2 hm2 =>
        hQ 0#64 () m2 trivial (inv_repack_eq hm2) (Or.inl rfl),
      fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, _, hm'⟩ =>
        False.elim (mh_nil_false_7 hgeom hm')⟩
  mk_const_ok := by
    intro s ext nm us np usp F m Q X hnm hus hm hQ
    obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
    dsimp only [lkExprMkConstSpec]
    refine ⟨nm.hash, us.map LkLevel.data, [], AllocMap.empty, rm, Eq mP ⋆ F,
      lkPersNameAt_hash hF hnm, lkPersLevelList_data hF hus, by sep_ac hF,
      fun m1 _ hm1 => pers_dec_mheap (lkPersNameAt_pers hnm) (by sep_ac hm1) fun _ m2 hm2 =>
        pers_dec_mheap (lkPersListAt_pers hus) hm2 fun _ m3 hm3 =>
          hQ 0#64 () m3 trivial (inv_repack_eq hm3) (Or.inl rfl),
      fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, _, hm'⟩ =>
        False.elim (mh_nil_false_8 hgeom hm')⟩
  upd_app_ok := persist_upd_app_ok
  upd_lam_ok := persist_upd_lam_ok
  upd_forall_ok := persist_upd_forall_ok
  upd_let_ok := persist_upd_let_ok
  upd_mdata_ok h := h.elim
  upd_proj_ok h := h.elim
  upd_binding_bi_ok := persist_upd_binding_bi_ok
  rep_cache_insert_ok := persist_rep_cache_insert_ok
  rep_cache_destroy_ok := persist_rep_cache_destroy_ok

/-! ## 2. `LkExprMemDet` on Any `.mdata`-Free Finite Byte Region -/

private theorem w_c64_eq {p v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p v1 ⋆ R1) m) (h2 : (cell64 p v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem w_c8_eq {p : BitVec 64} {v1 v2 : BitVec 8} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell (t := i8) p v1 ⋆ R1) m) (h2 : (cell (t := i8) p v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell (by decide) h1).symm.trans (loadVal_cell (by decide) h2))

private theorem w_c64_l2 {p v1 v2 : BitVec 64} {B1 B2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p v1 ⋆ B1 ⋆ R1) m) (h2 : (cell64 p v2 ⋆ B2 ⋆ R2) m) : v1 = v2 :=
  w_c64_eq (by sep_ac h1 : (cell64 p v1 ⋆ (B1 ⋆ R1)) m)
    (by sep_ac h2 : (cell64 p v2 ⋆ (B2 ⋆ R2)) m)

private theorem w_c64_2 {p v1 v2 : BitVec 64} {A1 A2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (A1 ⋆ cell64 p v1 ⋆ R1) m) (h2 : (A2 ⋆ cell64 p v2 ⋆ R2) m) : v1 = v2 :=
  w_c64_eq (by sep_ac h1 : (cell64 p v1 ⋆ (A1 ⋆ R1)) m)
    (by sep_ac h2 : (cell64 p v2 ⋆ (A2 ⋆ R2)) m)

private theorem w_c64_2of3 {p v1 v2 : BitVec 64} {A1 B1 A2 B2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (A1 ⋆ cell64 p v1 ⋆ B1 ⋆ R1) m) (h2 : (A2 ⋆ cell64 p v2 ⋆ B2 ⋆ R2) m) : v1 = v2 :=
  w_c64_eq (by sep_ac h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ R1)) m)
    (by sep_ac h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ R2)) m)

private theorem w_c64_3of3 {p v1 v2 : BitVec 64} {A1 B1 A2 B2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (A1 ⋆ B1 ⋆ cell64 p v1 ⋆ R1) m) (h2 : (A2 ⋆ B2 ⋆ cell64 p v2 ⋆ R2) m) : v1 = v2 :=
  w_c64_eq (by sep_ac h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ R1)) m)
    (by sep_ac h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ R2)) m)

private theorem w_c64_2of4 {p v1 v2 : BitVec 64} {A1 B1 C1 A2 B2 C2 R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (A1 ⋆ cell64 p v1 ⋆ B1 ⋆ C1 ⋆ R1) m)
    (h2 : (A2 ⋆ cell64 p v2 ⋆ B2 ⋆ C2 ⋆ R2) m) : v1 = v2 :=
  w_c64_eq (by sep_ac h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ C1 ⋆ R1)) m)
    (by sep_ac h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ C2 ⋆ R2)) m)

private theorem w_c64_3of4 {p v1 v2 : BitVec 64} {A1 B1 C1 A2 B2 C2 R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (A1 ⋆ B1 ⋆ cell64 p v1 ⋆ C1 ⋆ R1) m)
    (h2 : (A2 ⋆ B2 ⋆ cell64 p v2 ⋆ C2 ⋆ R2) m) : v1 = v2 :=
  w_c64_eq (by sep_ac h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ C1 ⋆ R1)) m)
    (by sep_ac h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ C2 ⋆ R2)) m)

private theorem w_c64_2of5 {p v1 v2 : BitVec 64} {A1 B1 C1 D1 A2 B2 C2 D2 R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (A1 ⋆ cell64 p v1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ R1) m)
    (h2 : (A2 ⋆ cell64 p v2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ R2) m) : v1 = v2 :=
  w_c64_eq (by sep_ac h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ R1)) m)
    (by sep_ac h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ R2)) m)

private theorem w_c64_3of5 {p v1 v2 : BitVec 64} {A1 B1 C1 D1 A2 B2 C2 D2 R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (A1 ⋆ B1 ⋆ cell64 p v1 ⋆ C1 ⋆ D1 ⋆ R1) m)
    (h2 : (A2 ⋆ B2 ⋆ cell64 p v2 ⋆ C2 ⋆ D2 ⋆ R2) m) : v1 = v2 :=
  w_c64_eq (by sep_ac h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ R1)) m)
    (by sep_ac h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ R2)) m)

private theorem w_c64_4of5 {p v1 v2 : BitVec 64} {A1 B1 C1 D1 A2 B2 C2 D2 R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (A1 ⋆ B1 ⋆ C1 ⋆ cell64 p v1 ⋆ D1 ⋆ R1) m)
    (h2 : (A2 ⋆ B2 ⋆ C2 ⋆ cell64 p v2 ⋆ D2 ⋆ R2) m) : v1 = v2 :=
  w_c64_eq (by sep_ac h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ R1)) m)
    (by sep_ac h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ R2)) m)

private theorem w_c64_2of6 {p v1 v2 : BitVec 64}
    {A1 B1 C1 D1 E1 A2 B2 C2 D2 E2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (A1 ⋆ cell64 p v1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ R1) m)
    (h2 : (A2 ⋆ cell64 p v2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ E2 ⋆ R2) m) : v1 = v2 :=
  w_c64_eq (by sep_ac h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ R1)) m)
    (by sep_ac h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ E2 ⋆ R2)) m)

private theorem w_c64_3of6 {p v1 v2 : BitVec 64}
    {A1 B1 C1 D1 E1 A2 B2 C2 D2 E2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (A1 ⋆ B1 ⋆ cell64 p v1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ R1) m)
    (h2 : (A2 ⋆ B2 ⋆ cell64 p v2 ⋆ C2 ⋆ D2 ⋆ E2 ⋆ R2) m) : v1 = v2 :=
  w_c64_eq (by sep_ac h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ R1)) m)
    (by sep_ac h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ E2 ⋆ R2)) m)

private theorem w_c64_4of6 {p v1 v2 : BitVec 64}
    {A1 B1 C1 D1 E1 A2 B2 C2 D2 E2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (A1 ⋆ B1 ⋆ C1 ⋆ cell64 p v1 ⋆ D1 ⋆ E1 ⋆ R1) m)
    (h2 : (A2 ⋆ B2 ⋆ C2 ⋆ cell64 p v2 ⋆ D2 ⋆ E2 ⋆ R2) m) : v1 = v2 :=
  w_c64_eq (by sep_ac h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ R1)) m)
    (by sep_ac h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ E2 ⋆ R2)) m)

private theorem w_c8_6of6 {p : BitVec 64} {v1 v2 : BitVec 8}
    {A1 B1 C1 D1 E1 A2 B2 C2 D2 E2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (A1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ cell (t := i8) p v1 ⋆ R1) m)
    (h2 : (A2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ E2 ⋆ cell (t := i8) p v2 ⋆ R2) m) : v1 = v2 :=
  w_c8_eq (by sep_ac h1 : (cell (t := i8) p v1 ⋆ (A1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ R1)) m)
    (by sep_ac h2 : (cell (t := i8) p v2 ⋆ (A2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ E2 ⋆ R2)) m)

private theorem w_c64_2of7 {p v1 v2 : BitVec 64}
    {A1 B1 C1 D1 E1 F1 A2 B2 C2 D2 E2 F2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (A1 ⋆ cell64 p v1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ F1 ⋆ R1) m)
    (h2 : (A2 ⋆ cell64 p v2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ E2 ⋆ F2 ⋆ R2) m) : v1 = v2 :=
  w_c64_eq (by sep_ac h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ F1 ⋆ R1)) m)
    (by sep_ac h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ E2 ⋆ F2 ⋆ R2)) m)

private theorem w_c64_3of7 {p v1 v2 : BitVec 64}
    {A1 B1 C1 D1 E1 F1 A2 B2 C2 D2 E2 F2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (A1 ⋆ B1 ⋆ cell64 p v1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ F1 ⋆ R1) m)
    (h2 : (A2 ⋆ B2 ⋆ cell64 p v2 ⋆ C2 ⋆ D2 ⋆ E2 ⋆ F2 ⋆ R2) m) : v1 = v2 :=
  w_c64_eq (by sep_ac h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ F1 ⋆ R1)) m)
    (by sep_ac h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ E2 ⋆ F2 ⋆ R2)) m)

private theorem w_c64_4of7 {p v1 v2 : BitVec 64}
    {A1 B1 C1 D1 E1 F1 A2 B2 C2 D2 E2 F2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (A1 ⋆ B1 ⋆ C1 ⋆ cell64 p v1 ⋆ D1 ⋆ E1 ⋆ F1 ⋆ R1) m)
    (h2 : (A2 ⋆ B2 ⋆ C2 ⋆ cell64 p v2 ⋆ D2 ⋆ E2 ⋆ F2 ⋆ R2) m) : v1 = v2 :=
  w_c64_eq (by sep_ac h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ F1 ⋆ R1)) m)
    (by sep_ac h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ E2 ⋆ F2 ⋆ R2)) m)

private theorem w_c64_5of7 {p v1 v2 : BitVec 64}
    {A1 B1 C1 D1 E1 F1 A2 B2 C2 D2 E2 F2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (A1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ cell64 p v1 ⋆ E1 ⋆ F1 ⋆ R1) m)
    (h2 : (A2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ cell64 p v2 ⋆ E2 ⋆ F2 ⋆ R2) m) : v1 = v2 :=
  w_c64_eq (by sep_ac h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ F1 ⋆ R1)) m)
    (by sep_ac h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ E2 ⋆ F2 ⋆ R2)) m)

private theorem w_c8_7of7 {p : BitVec 64} {v1 v2 : BitVec 8}
    {A1 B1 C1 D1 E1 F1 A2 B2 C2 D2 E2 F2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (A1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ F1 ⋆ cell (t := i8) p v1 ⋆ R1) m)
    (h2 : (A2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ E2 ⋆ F2 ⋆ cell (t := i8) p v2 ⋆ R2) m) : v1 = v2 :=
  w_c8_eq (by sep_ac h1 : (cell (t := i8) p v1 ⋆ (A1 ⋆ B1 ⋆ C1 ⋆ D1 ⋆ E1 ⋆ F1 ⋆ R1)) m)
    (by sep_ac h2 : (cell (t := i8) p v2 ⋆ (A2 ⋆ B2 ⋆ C2 ⋆ D2 ⋆ E2 ⋆ F2 ⋆ R2)) m)

private theorem w_hdr_tag_eq {p : BitVec 64} {h1 h2 : LeanObjHdr} {F1 F2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ F1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ F2) m) : h1.tag = h2.tag := by
  have hw : h1.toWord = h2.toWord := w_c64_eq hm1 hm2
  have ht1 := leanObjHdr_toWord_tag h1; have ht2 := leanObjHdr_toWord_tag h2
  rw [hw] at ht1
  have h64 : h1.tag.setWidth 64 = h2.tag.setWidth 64 := ht1.symm.trans ht2
  apply BitVec.eq_of_toNat_eq; have hn := congrArg BitVec.toNat h64
  have h1lt : h1.tag.toNat < 2 ^ 64 := Nat.lt_trans h1.tag.isLt (by decide)
  have h2lt : h2.tag.toNat < 2 ^ 64 := Nat.lt_trans h2.tag.isLt (by decide)
  simpa only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] using hn

private theorem w_str_det {p : BitVec 64} {sa sb : List UInt8} {m : Mem 64}
    (hsa : lkStringMemAt p sa m) (hsb : lkStringMemAt p sb m) : sa = sb := by
  rcases hsa with ⟨hla, F1, hm1⟩; rcases hsb with ⟨hlb, F2, hm2⟩
  have hsz := w_c64_l2 hm1 hm2
  have hlen : sa.length = sb.length := by
    have ht := congrArg BitVec.toNat hsz
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hla, Nat.mod_eq_of_lt hlb] at ht
    omega
  exact List.ext_getElem hlen fun _ hk1 hk2 => by
    obtain ⟨_, hc1⟩ := bytes_get_cell hk1 (by omega)
      (F := cell64 (p + 8#64) (BitVec.ofNat 64 (sa.length + 1)) ⋆ F1) (by sep_ac hm1)
    obtain ⟨_, hc2⟩ := bytes_get_cell hk2 (by omega)
      (F := cell64 (p + 8#64) (BitVec.ofNat 64 (sb.length + 1)) ⋆ F2) (by sep_ac hm2)
    exact UInt8.eq_of_toBitVec_eq (w_c8_eq hc1 hc2)

private theorem w_list_det {α : Type} {Elem : BitVec 64 → α → Prop} {m : Mem 64}
    (hDet : ∀ p a b, Elem p a → Elem p b → a = b) :
    ∀ {xs ys : List α} {p : BitVec 64},
      lkListMemAt Elem m xs p → lkListMemAt Elem m ys p → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h1, ⟨hns, _⟩ => by subst h1; exact absurd hns (by decide)
  | _ :: _, [], _, ⟨hns, _⟩, h2 => by subst h2; exact absurd hns (by decide)
  | x :: xs, y :: ys, p, ⟨_, _, hp1, tp1, _, _, hm1, hx, hxs⟩,
      ⟨_, _, hp2, tp2, _, _, hm2, hy, hys⟩ => by
    have hhp : hp1 = hp2 := w_c64_2of3 hm1 hm2
    have htp : tp1 = tp2 := w_c64_3of3 hm1 hm2
    subst hhp; subst htp
    rw [hDet _ _ _ hx hy, w_list_det hDet hxs hys]

private theorem w_lit_det {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    (hNatDet : ∀ p k1 k2, NatAt p k1 → NatAt p k2 → k1 = k2)
    {l1 l2 : LkLiteral} {p : BitVec 64}
    (h1 : lkLiteralMemAt NatAt m l1 p) (h2 : lkLiteralMemAt NatAt m l2 p) : l1 = l2 := by
  cases l1 with
  | natVal n1 =>
    rcases h1 with ⟨_, h1', np1, R1, ht1, hm1, hn1⟩
    cases l2 with
    | natVal n2 =>
      rcases h2 with ⟨_, _, np2, _, _, hm2, hn2⟩
      have hnp : np1 = np2 := w_c64_2 hm1 hm2
      subst hnp; rw [hNatDet _ _ _ hn1 hn2]
    | strVal _ =>
      rcases h2 with ⟨_, h2', sp2, R2, ht2, hm2, _⟩
      have heq := w_hdr_tag_eq (F1 := cell64 (p + 8#64) np1 ⋆ R1)
        (F2 := cell64 (p + 8#64) sp2 ⋆ R2) (by sep_ac hm1) (by sep_ac hm2)
      rw [ht1, ht2] at heq; exact absurd heq (by decide)
  | strVal s1 =>
    rcases h1 with ⟨_, h1', sp1, R1, ht1, hm1, hs1⟩
    cases l2 with
    | natVal _ =>
      rcases h2 with ⟨_, h2', np2, R2, ht2, hm2, _⟩
      have heq := w_hdr_tag_eq (F1 := cell64 (p + 8#64) sp1 ⋆ R1)
        (F2 := cell64 (p + 8#64) np2 ⋆ R2) (by sep_ac hm1) (by sep_ac hm2)
      rw [ht1, ht2] at heq; exact absurd heq (by decide)
    | strVal s2 =>
      rcases h2 with ⟨_, _, sp2, _, _, hm2, hs2⟩
      have hsp : sp1 = sp2 := w_c64_2 hm1 hm2
      subst hsp; rw [w_str_det hs1 hs2]

private theorem w_expr_hdr {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop}
    {m : Mem 64} {e : LkExpr} {p : BitVec 64} (he : lkExprMemAt NatAt IntAt m e p) :
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag.setWidth 32 = lkExprTag e ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m := by
  cases e with
  | bvar _ =>
    rcases he with ⟨_, _, hdr, ip, R, ht, _, hm, _⟩
    exact ⟨hdr, cell64 (p + 8#64) ip ⋆ cell64 (p + 16#64) _ ⋆ R, by rw [ht]; rfl, by sep_ac hm⟩
  | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hdr, x, R, ht, _, hm, _⟩
    exact ⟨hdr, cell64 (p + 8#64) x ⋆ cell64 (p + 16#64) _ ⋆ R, by rw [ht]; rfl, by sep_ac hm⟩
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, hdr, x, y, R, ht, _, hm, _⟩
    exact ⟨hdr, cell64 (p + 8#64) x ⋆ cell64 (p + 16#64) y ⋆ cell64 (p + 24#64) _ ⋆ R,
      by rw [ht]; rfl, by sep_ac hm⟩
  | lam _ _ _ bi | forallE _ _ _ bi =>
    rcases he with ⟨_, hdr, x, y, z, R, ht, _, hm, _⟩
    exact ⟨hdr, cell64 (p + 8#64) x ⋆ cell64 (p + 16#64) y ⋆ cell64 (p + 24#64) z ⋆
      cell64 (p + 32#64) _ ⋆ cell (t := i8) (p + 40#64) bi.toU8 ⋆ R,
      by rw [ht]; rfl, by sep_ac hm⟩
  | proj _ _ _ =>
    rcases he with ⟨_, hdr, x, y, z, R, ht, _, hm, _⟩
    exact ⟨hdr, cell64 (p + 8#64) x ⋆ cell64 (p + 16#64) y ⋆ cell64 (p + 24#64) z ⋆
      cell64 (p + 32#64) _ ⋆ R, by rw [ht]; rfl, by sep_ac hm⟩
  | letE _ _ _ _ nd =>
    rcases he with ⟨_, hdr, x, y, z, w, R, ht, _, hm, _⟩
    exact ⟨hdr, cell64 (p + 8#64) x ⋆ cell64 (p + 16#64) y ⋆ cell64 (p + 24#64) z ⋆
      cell64 (p + 32#64) w ⋆ cell64 (p + 40#64) _ ⋆
      cell (t := i8) (p + 48#64) (if nd then 1#8 else 0#8) ⋆ R, by rw [ht]; rfl, by sep_ac hm⟩

/-- Any memory `m` with deterministic `NatAt` and no `tag = 10` (`Expr.mdata`) header satisfies
`LkExprMemDet NatAt IntAt m`. -/
theorem lkExprMemDet_of_no_mdata {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {m : Mem 64}
    (hNatDet : ∀ p k1 k2, NatAt p k1 → NatAt p k2 → k1 = k2)
    (hNoMdata : ∀ p (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag = 10#8 → ¬ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m) :
    LkExprMemDet NatAt IntAt m := by
  have hNmDet := lkNameMemDet_of_nat_det (m := m) hNatDet
  have hLvDet := lkLevelMemDet_of_nat_det (m := m) hNatDet
  intro p e1 e2 h1 h2
  induction e1 generalizing e2 p with
  | bvar i1 =>
    obtain ⟨_, _, ht1, hm1'⟩ := w_expr_hdr h1; obtain ⟨_, _, ht2, hm2'⟩ := w_expr_hdr h2
    have htag : lkExprTag (.bvar i1) = lkExprTag e2 := by
      rw [← ht1, ← ht2, w_hdr_tag_eq hm1' hm2']
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, _, ip1, _, _, _, hm1, hn1, _⟩
    rcases h2 with ⟨_, _, _, ip2, _, _, _, hm2, hn2, _⟩
    have hip : ip1 = ip2 := w_c64_2of3 hm1 hm2
    subst hip; rw [hNatDet _ _ _ hn1 hn2]
  | fvar n1 =>
    obtain ⟨_, _, ht1, hm1'⟩ := w_expr_hdr h1; obtain ⟨_, _, ht2, hm2'⟩ := w_expr_hdr h2
    have htag : lkExprTag (.fvar n1) = lkExprTag e2 := by
      rw [← ht1, ← ht2, w_hdr_tag_eq hm1' hm2']
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, np1, _, _, _, hm1, hn1⟩
    rcases h2 with ⟨_, _, np2, _, _, _, hm2, hn2⟩
    have hnp : np1 = np2 := w_c64_2of3 hm1 hm2
    subst hnp; rw [hNmDet _ _ _ hn1 hn2]
  | mvar n1 =>
    obtain ⟨_, _, ht1, hm1'⟩ := w_expr_hdr h1; obtain ⟨_, _, ht2, hm2'⟩ := w_expr_hdr h2
    have htag : lkExprTag (.mvar n1) = lkExprTag e2 := by
      rw [← ht1, ← ht2, w_hdr_tag_eq hm1' hm2']
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, np1, _, _, _, hm1, hn1⟩
    rcases h2 with ⟨_, _, np2, _, _, _, hm2, hn2⟩
    have hnp : np1 = np2 := w_c64_2of3 hm1 hm2
    subst hnp; rw [hNmDet _ _ _ hn1 hn2]
  | sort u1 =>
    obtain ⟨_, _, ht1, hm1'⟩ := w_expr_hdr h1; obtain ⟨_, _, ht2, hm2'⟩ := w_expr_hdr h2
    have htag : lkExprTag (.sort u1) = lkExprTag e2 := by
      rw [← ht1, ← ht2, w_hdr_tag_eq hm1' hm2']
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, up1, _, _, _, hm1, hu1⟩
    rcases h2 with ⟨_, _, up2, _, _, _, hm2, hu2⟩
    have hup : up1 = up2 := w_c64_2of3 hm1 hm2
    subst hup; rw [hLvDet _ _ _ hu1 hu2]
  | const n1 us1 =>
    obtain ⟨_, _, ht1, hm1'⟩ := w_expr_hdr h1; obtain ⟨_, _, ht2, hm2'⟩ := w_expr_hdr h2
    have htag : lkExprTag (.const n1 us1) = lkExprTag e2 := by
      rw [← ht1, ← ht2, w_hdr_tag_eq hm1' hm2']
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, np1, usp1, _, _, _, hm1, hn1, hus1⟩
    rcases h2 with ⟨_, _, np2, usp2, _, _, _, hm2, hn2, hus2⟩
    have hnp : np1 = np2 := w_c64_2of4 hm1 hm2
    have husp : usp1 = usp2 := w_c64_3of4 hm1 hm2
    subst hnp; subst husp
    rw [hNmDet _ _ _ hn1 hn2, w_list_det hLvDet hus1 hus2]
  | app f1 a1 ihf iha =>
    obtain ⟨_, _, ht1, hm1'⟩ := w_expr_hdr h1; obtain ⟨_, _, ht2, hm2'⟩ := w_expr_hdr h2
    have htag : lkExprTag (.app f1 a1) = lkExprTag e2 := by
      rw [← ht1, ← ht2, w_hdr_tag_eq hm1' hm2']
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, fp1, ap1, _, _, _, hm1, hf1, ha1⟩
    rcases h2 with ⟨_, _, fp2, ap2, _, _, _, hm2, hf2, ha2⟩
    have hfp : fp1 = fp2 := w_c64_2of4 hm1 hm2
    have hap : ap1 = ap2 := w_c64_3of4 hm1 hm2
    subst hfp; subst hap
    rw [ihf fp1 _ hf1 hf2, iha ap1 _ ha1 ha2]
  | lam n1 t1 b1 bi1 iht ihb =>
    obtain ⟨_, _, ht1, hm1'⟩ := w_expr_hdr h1; obtain ⟨_, _, ht2, hm2'⟩ := w_expr_hdr h2
    have htag : lkExprTag (.lam n1 t1 b1 bi1) = lkExprTag e2 := by
      rw [← ht1, ← ht2, w_hdr_tag_eq hm1' hm2']
    cases e2 with
    | lam n2 t2 b2 bi2 =>
      rcases h1 with ⟨_, _, np1, tp1, bp1, _, _, _, hm1, hn1, ht1', hb1⟩
      rcases h2 with ⟨_, _, np2, tp2, bp2, _, _, _, hm2, hn2, ht2', hb2⟩
      have hnp : np1 = np2 := w_c64_2of6 hm1 hm2
      have htp : tp1 = tp2 := w_c64_3of6 hm1 hm2
      have hbp : bp1 = bp2 := w_c64_4of6 hm1 hm2
      have hbi : bi1.toU8 = bi2.toU8 := w_c8_6of6 hm1 hm2
      have hbieq : bi1 = bi2 := by
        cases bi1 <;> cases bi2 <;> first | rfl | exact absurd hbi (by decide)
      subst hnp; subst htp; subst hbp; subst hbieq
      rw [hNmDet _ _ _ hn1 hn2, iht tp1 _ ht1' ht2', ihb bp1 _ hb1 hb2]
    | _ => simp [lkExprTag] at htag
  | forallE n1 t1 b1 bi1 iht ihb =>
    obtain ⟨_, _, ht1, hm1'⟩ := w_expr_hdr h1; obtain ⟨_, _, ht2, hm2'⟩ := w_expr_hdr h2
    have htag : lkExprTag (.forallE n1 t1 b1 bi1) = lkExprTag e2 := by
      rw [← ht1, ← ht2, w_hdr_tag_eq hm1' hm2']
    cases e2 with
    | forallE n2 t2 b2 bi2 =>
      rcases h1 with ⟨_, _, np1, tp1, bp1, _, _, _, hm1, hn1, ht1', hb1⟩
      rcases h2 with ⟨_, _, np2, tp2, bp2, _, _, _, hm2, hn2, ht2', hb2⟩
      have hnp : np1 = np2 := w_c64_2of6 hm1 hm2
      have htp : tp1 = tp2 := w_c64_3of6 hm1 hm2
      have hbp : bp1 = bp2 := w_c64_4of6 hm1 hm2
      have hbi : bi1.toU8 = bi2.toU8 := w_c8_6of6 hm1 hm2
      have hbieq : bi1 = bi2 := by
        cases bi1 <;> cases bi2 <;> first | rfl | exact absurd hbi (by decide)
      subst hnp; subst htp; subst hbp; subst hbieq
      rw [hNmDet _ _ _ hn1 hn2, iht tp1 _ ht1' ht2', ihb bp1 _ hb1 hb2]
    | _ => simp [lkExprTag] at htag
  | letE n1 t1 v1 b1 nd1 iht ihv ihb =>
    obtain ⟨_, _, ht1, hm1'⟩ := w_expr_hdr h1; obtain ⟨_, _, ht2, hm2'⟩ := w_expr_hdr h2
    have htag : lkExprTag (.letE n1 t1 v1 b1 nd1) = lkExprTag e2 := by
      rw [← ht1, ← ht2, w_hdr_tag_eq hm1' hm2']
    cases e2 with
    | letE n2 t2 v2 b2 nd2 =>
      rcases h1 with ⟨_, _, np1, tp1, vp1, bp1, _, _, _, hm1, hn1, ht1', hv1, hb1⟩
      rcases h2 with ⟨_, _, np2, tp2, vp2, bp2, _, _, _, hm2, hn2, ht2', hv2, hb2⟩
      have hnp : np1 = np2 := w_c64_2of7 hm1 hm2
      have htp : tp1 = tp2 := w_c64_3of7 hm1 hm2
      have hvp : vp1 = vp2 := w_c64_4of7 hm1 hm2
      have hbp : bp1 = bp2 := w_c64_5of7 hm1 hm2
      have hnd : (if nd1 then 1#8 else 0#8) = (if nd2 then 1#8 else 0#8) := w_c8_7of7 hm1 hm2
      have hndeq : nd1 = nd2 := by
        cases nd1 <;> cases nd2 <;> first | rfl | exact absurd hnd (by decide)
      subst hnp; subst htp; subst hvp; subst hbp; subst hndeq
      rw [hNmDet _ _ _ hn1 hn2, iht tp1 _ ht1' ht2', ihv vp1 _ hv1 hv2, ihb bp1 _ hb1 hb2]
    | _ => simp [lkExprTag] at htag
  | lit l1 =>
    obtain ⟨_, _, ht1, hm1'⟩ := w_expr_hdr h1; obtain ⟨_, _, ht2, hm2'⟩ := w_expr_hdr h2
    have htag : lkExprTag (.lit l1) = lkExprTag e2 := by
      rw [← ht1, ← ht2, w_hdr_tag_eq hm1' hm2']
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, lp1, _, _, _, hm1, hl1⟩
    rcases h2 with ⟨_, _, lp2, _, _, _, hm2, hl2⟩
    have hlp : lp1 = lp2 := w_c64_2of3 hm1 hm2
    subst hlp; rw [w_lit_det hNatDet hl1 hl2]
  | mdata _ _ _ =>
    rcases h1 with ⟨_, hdr, mp1, ep1, R1, ht, _, hm1, _⟩
    exact False.elim (hNoMdata p hdr (cell64 (p + 8#64) mp1 ⋆ cell64 (p + 16#64) ep1 ⋆
      cell64 (p + 24#64) _ ⋆ R1) ht (by sep_ac hm1))
  | proj sn1 idx1 e1' ihe =>
    obtain ⟨_, _, ht1, hm1'⟩ := w_expr_hdr h1; obtain ⟨_, _, ht2, hm2'⟩ := w_expr_hdr h2
    have htag : lkExprTag (.proj sn1 idx1 e1') = lkExprTag e2 := by
      rw [← ht1, ← ht2, w_hdr_tag_eq hm1' hm2']
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, sp1, ip1, ep1, _, _, _, hm1, hs1, hi1, he1⟩
    rcases h2 with ⟨_, _, sp2, ip2, ep2, _, _, _, hm2, hs2, hi2, he2⟩
    have hsp : sp1 = sp2 := w_c64_2of5 hm1 hm2
    have hip : ip1 = ip2 := w_c64_3of5 hm1 hm2
    have hep : ep1 = ep2 := w_c64_4of5 hm1 hm2
    subst hsp; subst hip; subst hep
    rw [hNmDet _ _ _ hs1 hs2, hNatDet _ _ _ hi1 hi2, ihe ep1 _ he1 he2]

private theorem toBytes8_get7_hdr_tag (hdr : LeanObjHdr) :
    (Int.toBytes 8 hdr.toWord.toInt)[7]'(by rw [Int.toBytes_length]; decide) =
      UInt8.ofNat hdr.tag.toNat := by
  have hlt : hdr.toWord.toNat < 2 ^ 64 := hdr.toWord.isLt
  have hmod : hdr.toWord.toInt % ((2 : Int) ^ 64) = (hdr.toWord.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    by_cases h : 2 * hdr.toWord.toNat < 2 ^ 64
    · rw [ite_eq_left h]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
    · rw [ite_eq_right h]
      have h1 : ((hdr.toWord.toNat : Int) - ((2 ^ 64 : Nat) : Int)) =
          (hdr.toWord.toNat : Int) + (-1 : Int) * (2 : Int) ^ 64 := by omega
      rw [h1, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  have hbt : Int.toBytes 8 hdr.toWord.toInt = Int.toBytes 8 (hdr.toWord.toNat : Int) := by
    have aux : ∀ (n : Nat) (x y : Int),
        x % ((2 : Int) ^ (8 * n)) = y % ((2 : Int) ^ (8 * n)) →
        Int.toBytes n x = Int.toBytes n y := by
      intro n; induction n with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro x y hxy
        simp only [Int.toBytes, Int.take]
        have hp : (2 : Int) ^ (8 * (k + 1)) = ((2 : Int) ^ 8) * (2 : Int) ^ (8 * k) := by
          rw [show 8 * (k + 1) = 8 + 8 * k by omega, Int.pow_add]
        have h256 : x % ((2 : Int) ^ 8) = y % ((2 : Int) ^ 8) := by
          have hdvd : ((2 : Int) ^ 8) ∣ (2 : Int) ^ (8 * (k + 1)) := ⟨(2 : Int) ^ (8 * k), hp⟩
          have hx := Int.emod_emod_of_dvd x hdvd
          have hy := Int.emod_emod_of_dvd y hdvd
          rw [← hx, ← hy, hxy]
        have hdiv : (x / 256) % ((2 : Int) ^ (8 * k)) = (y / 256) % ((2 : Int) ^ (8 * k)) := by
          rw [hp] at hxy
          have hsub : (x - y) % ((256 : Int) * (2 : Int) ^ (8 * k)) = 0 := by
            rw [Int.sub_emod, show (256 : Int) = (2 : Int) ^ 8 from rfl, hxy,
              Int.sub_self, Int.zero_emod]
          obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hsub
          rw [Int.mul_assoc] at hq
          have hx256 : x = 256 * (x / 256) + x % 256 := by omega
          have hy256 : y = 256 * (y / 256) + y % 256 := by omega
          have hrem : x % 256 = y % 256 := h256
          have hq' : x / 256 = y / 256 + (2 : Int) ^ (8 * k) * q := by omega
          rw [hq', Int.add_mul_emod_self_left]
        rw [h256, ih _ _ hdiv]
    exact aux 8 _ _ (by
      rw [show 8 * 8 = 64 from rfl, hmod,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)])
  have htag := congrArg BitVec.toNat (leanObjHdr_toWord_tag hdr)
  have htlt : hdr.tag.toNat < 256 := hdr.tag.isLt
  have hshr : (hdr.toWord.toNat / 2 ^ 56) % 256 = hdr.tag.toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
      show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : hdr.tag.toNat < 2 ^ 64)] at htag
    exact htag
  have h7 : (Int.toBytes 8 (hdr.toWord.toNat : Int))[7]'(by rw [Int.toBytes_length]; decide) =
      UInt8.ofNat ((hdr.toWord.toNat / 2 ^ 56) % 256) := by
    simp only [Int.toBytes, Int.take, List.getElem_cons_succ, List.getElem_cons_zero]
    congr 1; omega
  rw [← hshr, ← h7]
  congr 1

private theorem mapM_id_getElem {α : Type} :
    ∀ {fs : List (Option α)} {xs : List α}, fs.mapM id = some xs →
      ∀ (i : Nat) (h1 : i < fs.length) (h2 : i < xs.length), fs[i]'h1 = some (xs[i]'h2)
  | [], _, _, _, h1, _ => nomatch h1
  | oa :: fs, xs, h, i, h1, h2 => by
    cases oa with
    | none => simp at h
    | some a =>
      cases hm : fs.mapM id with
      | none => simp [hm] at h
      | some ys =>
        simp [hm] at h; subst h
        cases i with
        | zero => rfl
        | succ j => exact mapM_id_getElem hm j (by simpa using h1) (by simpa using h2)

/-- If a byte `b` does not occur in `bs`, then no `LeanObjHdr` with `hdr.tag = b.toBitVec` can
reside inside the concrete finite memory `bs.At base`. -/
theorem lkHdrNoTag_of_not_mem {base : BitVec 64} {bs : List UInt8}
    (hlen : bs.length ≤ 2 ^ 64) {tag : BitVec 8}
    (hnot : UInt8.ofNat tag.toNat ∉ bs) :
    ∀ p (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag = tag → ¬ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) (bs.At base) := by
  intro p hdr R ht hm
  let m0 : Mem 64 := bs.At base
  have hm' : (Eq ((Int.toBytes 8 hdr.toWord.toInt).At p) ⋆ R) m0 := hm
  have hlb := loadBytes_sep_At (m := m0) (by rw [Int.toBytes_length]; decide) hm'
  rw [Int.toBytes_length, mem_loadBytes_def] at hlb
  have hg := mapM_id_getElem hlb 7 (by simp) (by rw [Int.toBytes_length]; decide)
  simp only [List.getElem_map, List.getElem_range] at hg
  rw [toBytes8_get7_hdr_tag hdr, ht] at hg
  change (bs.At base).get? (p + BitVec.ofNat 64 7) = some (UInt8.ofNat tag.toNat) at hg
  have hmem : p + BitVec.ofNat 64 7 ∈ bs.At base :=
    Classical.byContradiction fun hnm => by
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_none hnm] at hg
      cases hg
  obtain ⟨i, hi, ha⟩ := (mem_At_iff bs base _).mp hmem
  rw [ha, get?_At_idx bs base i (Nat.lt_of_lt_of_le hi hlen) hlen,
    List.getElem?_eq_getElem hi] at hg
  have hbi : bs[i] = UInt8.ofNat tag.toNat := Option.some.inj hg
  exact hnot (hbi ▸ List.getElem_mem hi)

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgWorldWitnessExpr
