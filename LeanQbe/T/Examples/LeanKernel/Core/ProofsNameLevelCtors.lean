/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# FrameCalc WP Proofs for `Name`, `List`, `Level` Ctors & `ExprEq` Primitives

`Γ`-parametric, `XPost := False`, `<= std3` FrameCalc WP soundness proofs for:
1. `List` & `Name` constructors (`lk_list_cons`, `lk_name_mk_num`, `lk_string_eq`).
2. All 5 remaining `Level` constructors (`lk_level_mk_succ`, `lk_level_mk_max_raw`,
   `lk_level_mk_imax_raw`, `lk_level_mk_param`, `lk_level_mk_mvar`) and `lk_level_ctor_rank` —
   completing **6/6 `Level` constructors** with shared-subexpression support (`lkLevelDataAt`) and
   full depth-overflow + OOM handling!
3. `ExprEq` structural primitives (`lk_int_eq`, `lk_substring_repair_pos`, `lk_substring_raw_eq`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open scoped LeanQbe.T.FC

public section

/-! ## 1. Reusable Separation, Spec-Monotonicity, & Bit-Packing Helpers -/

theorem lkDecNonFreeSpec_mono {rt o : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Tup Val [i32] → Mem 64 → Prop} {X1 X2}
    (h : lkDecNonFreeSpec (rt, o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkDecNonFreeSpec (rt, o, ()) m Q2 X2 := by
  dsimp only [lkDecNonFreeSpec] at h ⊢
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hskip] at h ⊢
    rcases h with ⟨hdr, R, hne1, hm, hQ⟩
    exact ⟨hdr, R, hne1, hm, fun m' hm' => himp _ _ (hQ m' hm')⟩

theorem lkIncSpec_mono {o : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Tup Val [] → Mem 64 → Prop} {X1 X2}
    (h : lkIncSpec (o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkIncSpec (o, ()) m Q2 X2 := by
  dsimp only [lkIncSpec] at h ⊢
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hskip] at h ⊢
    rcases h with ⟨hdr, R, hm, hQ⟩
    exact ⟨hdr, R, hm, fun m' hm' => himp _ _ (hQ m' hm')⟩

theorem lkCtorRegion_split8 {p : BitVec 64} {off cap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hle : off + 8 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (region (p + BitVec.ofNat 64 off) (cap - off) ⋆ F) m) :
    ∃ wd : BitVec 64,
      (cell64 (p + BitVec.ofNat 64 off) wd ⋆
       region (p + BitVec.ofNat 64 (off + 8)) (cap - (off + 8)) ⋆ F) m := by
  have hsp : region (p + BitVec.ofNat 64 off) (cap - off) =
      (region (p + BitVec.ofNat 64 off) 8 ⋆
       region (p + BitVec.ofNat 64 (off + 8)) (cap - (off + 8))) := by
    rw [region_split_at (a := 8) (by omega) (by omega), addr_off_add]
    have hsub : cap - off - 8 = cap - (off + 8) := by omega
    rw [hsub]
  rw [hsp] at hm
  obtain ⟨wd, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm (by ac_rfl) : (region (p + BitVec.ofNat 64 off) 8 ⋆
      (region (p + BitVec.ofNat 64 (off + 8)) (cap - (off + 8)) ⋆ F)) m))
  change (cell64 (p + BitVec.ofNat 64 off) wd ⋆
    (region (p + BitVec.ofNat 64 (off + 8)) (cap - (off + 8)) ⋆ F)) m at hm1
  exact ⟨wd, sep_cast hm1 (by ac_rfl)⟩

theorem lkCtorRegion_split9 {p : BitVec 64} {off cap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hle : off + 9 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (region (p + BitVec.ofNat 64 off) (cap - off) ⋆ F) m) :
    ∃ (wd : BitVec 64) (wb : BitVec 8),
      (cell64 (p + BitVec.ofNat 64 off) wd ⋆
       cell (t := i8) (p + BitVec.ofNat 64 (off + 8)) wb ⋆
       region (p + BitVec.ofNat 64 (off + 9)) (cap - (off + 9)) ⋆ F) m := by
  obtain ⟨wd, hm1⟩ := lkCtorRegion_split8 (by omega) hfit hm
  have hsp : region (p + BitVec.ofNat 64 (off + 8)) (cap - (off + 8)) =
      (region (p + BitVec.ofNat 64 (off + 8)) 1 ⋆
       region (p + BitVec.ofNat 64 (off + 9)) (cap - (off + 9))) := by
    rw [region_split_at (a := 1) (by omega) (by omega), addr_off_add]
    have h1 : off + 8 + 1 = off + 9 := by omega
    have h2 : cap - (off + 8) - 1 = cap - (off + 9) := by omega
    rw [h1, h2]
  rw [hsp] at hm1
  obtain ⟨wb, hm2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx)
    (sep_cast hm1 (by ac_rfl) : (region (p + BitVec.ofNat 64 (off + 8)) 1 ⋆
      (cell64 (p + BitVec.ofNat 64 off) wd ⋆
       region (p + BitVec.ofNat 64 (off + 9)) (cap - (off + 9)) ⋆ F)) m))
  exact ⟨wd, wb, sep_cast hm2 (by ac_rfl)⟩

theorem lkLevelDataSpec_of_at {u d : BitVec 64} {m : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hat : lkLevelDataAt u d m) (hQ : Q (d, ()) m) :
    lkLevelDataSpec (u, ()) m Q X := by
  dsimp only [lkLevelDataSpec, lkLevelDataAt] at hat ⊢
  by_cases hsc : isTaggedScalar u = true
  · rw [ite_eq_left hsc] at hat ⊢; exact hat ▸ hQ
  · rw [ite_eq_right hsc] at hat ⊢
    rcases hat with ⟨hdr, F, hm⟩; exact ⟨hdr, d, F, hm, hQ⟩

theorem lkNameHashSpec_of_at {n h : BitVec 64} {m : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hat : lkNameHashAt n h m) (hQ : Q (h, ()) m) :
    lkNameHashSpec (n, ()) m Q X := by
  dsimp only [lkNameHashSpec, lkNameHashAt] at hat ⊢
  by_cases hsc : isTaggedScalar n = true
  · rw [ite_eq_left hsc] at hat ⊢; exact hat ▸ hQ
  · rw [ite_eq_right hsc] at hat ⊢
    rcases hat with ⟨F, hm⟩; exact ⟨h, F, hm, hQ⟩

/-- Read-only view of a `Nat`'s `lk_name_num_hash_part` inside memory `m` without separating it. -/
@[expose] def lkNameNumHashPartAt (o h : BitVec 64) (m : Mem 64) : Prop :=
  if isTaggedScalar o = true then h = lkUnbox o
  else ∃ (mpSize : BitVec 32) (mpD : BitVec 64) (F : Mem 64 → Prop),
    if mpSize = 1#32 then
      (cell (t := i32) (o + 12#64) mpSize ⋆ cell64 (o + 16#64) mpD ⋆ cell64 mpD h ⋆ F) m
    else
      (cell (t := i32) (o + 12#64) mpSize ⋆ F) m ∧ h = 17#64

theorem lkNameNumHashPartSpec_of_at {o h : BitVec 64} {m : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hat : lkNameNumHashPartAt o h m) (hQ : Q (h, ()) m) :
    lkNameNumHashPartSpec (o, ()) m Q X := by
  dsimp only [lkNameNumHashPartSpec, lkNameNumHashPartAt] at hat ⊢
  by_cases hsc : isTaggedScalar o = true
  · rw [ite_eq_left hsc] at hat ⊢; exact hat ▸ hQ
  · rw [ite_eq_right hsc] at hat ⊢
    rcases hat with ⟨mpSize, mpD, F, hbr⟩
    refine ⟨mpSize, mpD, F, ?_⟩
    by_cases h1 : mpSize = 1#32
    · rw [ite_eq_left h1] at hbr ⊢; exact ⟨h, hbr, hQ⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact ⟨hbr.1, hbr.2 ▸ hQ⟩

/-- Read-only view of an `LkString` (`m_size = bs.length + 1`, `m_data = bs`) inside `m`. -/
@[expose] def lkStringMemAt (o : BitVec 64) (bs : List UInt8) (m : Mem 64) : Prop :=
  bs.length + 1 < 2 ^ 64 ∧
  ∃ F : Mem 64 → Prop,
    (cell64 (o + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ bytes (o + 32#64) bs ⋆ F) m

theorem bytes_get_cell {base : BitVec 64} {bs : List UInt8} {i : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hi : i < bs.length) (hfit : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ F) m) :
    ∃ R : Mem 64 → Prop, (cell (t := i8) (base + BitVec.ofNat 64 i) bs[i].toBitVec ⋆ R) m := by
  rw [bytes_slice base bs i 1 (by omega) hfit] at hm
  have h1 : (bs.drop i).take 1 = [bs[i]] := by
    rw [List.drop_eq_getElem_cons hi]; rfl
  rw [h1] at hm
  have hcell : bytes (base + BitVec.ofNat 64 i) [bs[i]] =
      cell (t := i8) (base + BitVec.ofNat 64 i) bs[i].toBitVec := by
    funext m'; unfold bytes cell; dsimp only [Ty.size, Ty.bytes, toBits, scalarToBytes]
    have hto : Int.toBytes 1 (BitVec.setWidth 8 bs[i].toBitVec).toInt = [bs[i]] :=
      (by decide : ∀ x : UInt8, Int.toBytes 1 (BitVec.setWidth 8 x.toBitVec).toInt = [x]) bs[i]
    rw [hto]
  rw [hcell] at hm
  exact ⟨(bytes base (bs.take i) ⋆ bytes (base + BitVec.ofNat 64 (i + 1)) (bs.drop (i + 1))) ⋆ F,
    sep_cast hm (by ac_rfl)⟩

/-- Pure 64-bit `Level.Data` computed from child `Level.Data` words (exact match to
`lk_level_mk_succ` / `lk_level_mk_max_raw` / `lk_level_mk_imax_raw`). -/
@[expose] def lkLevelSuccData (ud : BitVec 64) : BitVec 64 :=
  lkLevelMkData (lkMixHash 2243#64 (lkLvlDataHash ud)) (lkLvlDataDepth ud + 1)
    (lkLvlDataHasMVar ud) (lkLvlDataHasParam ud)

@[expose] def lkLevelBinData (seed ud vd : BitVec 64) : BitVec 64 :=
  lkLevelMkData (lkMixHash seed (lkMixHash (lkLvlDataHash ud) (lkLvlDataHash vd)))
    (Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1)
    (lkLvlDataHasMVar ud || lkLvlDataHasMVar vd)
    (lkLvlDataHasParam ud || lkLvlDataHasParam vd)

/-! ## 2. `List`, `Name`, & `String` WP Contracts & Proofs -/

@[expose] def lkListConsSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, hd, tl, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 24 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecNonFreeSpec (rt, hd, ()) m1
          (fun _ m2 =>
            lkDecNonFreeSpec (rt, tl, ()) m2 (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          24 ≤ cap ∧ cap = allocCap 24 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆
           cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) tl ⋆
           region (p + 24#64) (cap - 24) ⋆ R) m') →
        Q (p, ()) m')

theorem lk_list_cons_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorSpec)
    (hDec : Γ.Has "lk_dec" lkDecNonFreeSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkListConsSpec xs m Q X → Func.wp Γ lk_list_cons.body xs m Q X := by
  dsimp [lk_list_cons]; rintro ⟨rt, hd, tl, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_list_cons_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorSpec]
      rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
      refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
      rcases hres with ⟨rfl, hoom, hm1⟩ |
          ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hcap16, hcap_al,
           hp_fit, hnone, hm1⟩
      · sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecNonFreeSpec_mono (hOom m1 hoom hm1) (fun _ m2 hdec2 => ?_)
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine lkDecNonFreeSpec_mono hdec2 (fun _ m3 hQ3 => ?_)
                clear hQ; sym => fsteps
      · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
        change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
          region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
        simp only [array64, sep_emp] at hm1
        have h16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
        rw [h16] at hm1
        let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆ region (p + 24#64) (cap - 24) ⋆ R
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            have ha0 : p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
              change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
            refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ FKeep,
              by rw [ha0]; dsimp only [FKeep]; sep_ac hm1, fun m2 hm2 => ?_⟩
            rw [ha0] at hm2
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                have ha1 : p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
                  rw [BitVec.add_assoc]; rfl
                refine ⟨1#64, cell64 (p + 8#64) hd ⋆ FKeep,
                  by rw [ha1]; sep_ac hm2, fun m3 hm3 => ?_⟩
                rw [ha1] at hm3
                sym =>
                  fsteps
                  tactic =>
                    refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                    dsimp only [FKeep] at hm3; sep_ac hm3

@[expose] def lkNameMkNumSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, pre, num, ()) m Q _ =>
    ∃ (preH numH : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkNameHashAt pre preH m ∧
      lkNameNumHashPartAt num numH m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 32 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecNonFreeSpec (rt, pre, ()) m1
          (fun _ m2 =>
            lkDecNonFreeSpec (rt, num, ()) m2 (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          32 ≤ cap ∧ cap = allocCap 32 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆
           cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) num ⋆
           cell64 (p + 24#64) (lkMixHash preH numH) ⋆
           region (p + 32#64) (cap - 32) ⋆ R) m') →
        Q (p, ()) m')

theorem lk_name_mk_num_wp (Γ : Env)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hNumH : Γ.Has "lk_name_num_hash_part" lkNameNumHashPartSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorSpec)
    (hDec : Γ.Has "lk_dec" lkDecNonFreeSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkNameMkNumSpec xs m Q X → Func.wp Γ lk_name_mk_num.body xs m Q X := by
  dsimp [lk_name_mk_num]; rintro ⟨rt, pre, num, ⟨⟩⟩ m Q X
    ⟨preH, numH, regs, live, rm, R, hPre, hNum, hm, hOom, hQ⟩
  unfold Func.wp lk_name_mk_num_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
      refine lkNameHashSpec_of_at hPre ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hNumH; dsimp only [vals, Arg.val]
          refine lkNameNumHashPartSpec_of_at hNum ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorSpec]
                  rw [ite_eq_right
                    (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
                  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                  rcases hres with ⟨rfl, hoom, hm1⟩ |
                      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hcap16, hcap_al,
                       hp_fit, hnone, hm1⟩
                  · sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        refine lkDecNonFreeSpec_mono (hOom m1 hoom hm1) (fun _ m2 hdec2 => ?_)
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                            refine lkDecNonFreeSpec_mono hdec2 (fun _ m3 hQ3 => ?_)
                            clear hQ; sym => fsteps
                  · have hcap_ge : 32 ≤ cap := hal_le
                    let rm' : LkRtMeta :=
                      { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                      lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆
                      array64 (p + 8#64) [1#64, 1#64] ⋆ region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
                    let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                      lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆
                      region (p + 32#64) (cap - 32) ⋆ R
                    obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24)
                      (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                        lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆
                        array64 (p + 8#64) [1#64, 1#64] ⋆ R)
                      (by omega) (by omega) (sep_cast hm1 (by ac_rfl))
                    simp only [array64, sep_emp] at hm2
                    have h16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
                    rw [h16] at hm2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                        have ha0 : p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
                          change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
                        refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) wd ⋆ FKeep,
                          by rw [ha0]; dsimp only [FKeep]; sep_ac hm2, fun m2 hm3 => ?_⟩
                        rw [ha0] at hm3
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hSet
                            dsimp only [vals, Arg.val, lkCtorSetSpec]
                            have ha1 :
                                p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
                              rw [BitVec.add_assoc]; rfl
                            refine ⟨1#64, cell64 (p + 8#64) pre ⋆ cell64 (p + 24#64) wd ⋆ FKeep,
                              by rw [ha1]; sep_ac hm3, fun m3 hm4 => ?_⟩
                            rw [ha1] at hm4
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; apply hSetU64
                                dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                                have ha2 :
                                    p + 8#64 + ((16 : BitVec 32).setWidth 64) = p + 24#64 := by
                                  rw [BitVec.add_assoc]; rfl
                                refine ⟨wd, cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) num ⋆ FKeep,
                                  by rw [ha2]; sep_ac hm4, fun m4 hm5 => ?_⟩
                                rw [ha2] at hm5
                                sym =>
                                  fsteps
                                  tactic =>
                                    refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                                      hnone, ?_⟩
                                    dsimp only [FKeep] at hm5; sep_ac hm5

@[expose] def lkStringEqSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    if a = b then Q (1#32, ()) m
    else
      ∃ (bsA bsB : List UInt8),
        lkStringMemAt a bsA m ∧ lkStringMemAt b bsB m ∧
        Q (if bsA == bsB then 1#32 else 0#32, ()) m

private theorem u8_setWidth32_eq_iff (a b : UInt8) :
    a.toBitVec.setWidth 32 = b.toBitVec.setWidth 32 ↔ a = b :=
  ⟨fun h => by
    have ht := congrArg BitVec.toNat h
    have ha := a.toBitVec.isLt; have hb := b.toBitVec.isLt
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : a.toBitVec.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 32)] at ht
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ht),
   fun h => by subst h; rfl⟩

private theorem bv64_ofNat_sub1 {n : Nat} (hlt : n + 1 < 2 ^ 64) :
    (0#64 : BitVec 64).ult (BitVec.ofNat 64 (n + 1)) = true ∧
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  have htn : (BitVec.ofNat 64 (n + 1)).toNat = n + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have htn0 : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by unfold BitVec.ult; rw [htn]; simp, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htn]; change 1 ≤ _; omega), htn, htn0]
  change n + 1 - 1 = n; omega

theorem lk_string_eq_wp (Γ : Env)
    (hSz : Γ.Has "lk_string_size" lkStringSizeSpec)
    (hAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec) :
    ∀ xs m Q X, lkStringEqSpec xs m Q X → Func.wp Γ lk_string_eq.body xs m Q X := by
  dsimp [lk_string_eq]; rintro ⟨a, b, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_string_eq_body; dsimp only [lkStringEqSpec] at hspec
  by_cases hab : a = b
  · rw [ite_eq_left hab] at hspec; subst hab; sym => fsteps
  · rw [ite_eq_right hab] at hspec
    rcases hspec with ⟨bsA, bsB, ⟨hla, Fa, hma⟩, ⟨hlb, Fb, hmb⟩, hQ⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
        refine ⟨BitVec.ofNat 64 (bsA.length + 1), bytes (a + 32#64) bsA ⋆ Fa,
          sep_cast hma (by ac_rfl), ?_⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
            refine ⟨BitVec.ofNat 64 (bsB.length + 1), bytes (b + 32#64) bsB ⋆ Fb,
              sep_cast hmb (by ac_rfl), ?_⟩
            by_cases hlen : bsA.length = bsB.length
            · have hszEq : BitVec.ofNat 64 (bsA.length + 1) = BitVec.ofNat 64 (bsB.length + 1) := by
                rw [hlen]
              obtain ⟨hszPos, hblen⟩ := bv64_ofNat_sub1 hla
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                    (fun v m1 => v = BitVec.ofNat 64 bsA.length ∧ m = m1) ?_ ?_
                  · rintro _J v _ ⟨hv, rfl⟩; subst hv
                    have hbl_tn : (BitVec.ofNat 64 bsA.length).toNat = bsA.length := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_while_record (ts := [i64]) (α := BitVec 64)
                          (fun i => (i, ())) (fun i => bsA.length - i.toNat)
                          (fun i => i.toNat ≤ bsA.length ∧
                            ∀ k (hk1 : k < i.toNat) (hk2 : k < bsA.length),
                              bsA[k] = bsB[k]'(by omega))
                          (fun _ => Eq m) emp
                          (fun _L hL => hL 0#64 m ⟨Nat.zero_le _, fun _ hk _ => by simp at hk⟩
                            (by rw [sep_emp]))
                          fun _L i m2 ⟨hi_le, hpre⟩ hm2 ih => ?_
                        rw [sep_emp] at hm2; subst hm2
                        dsimp only [Blocks.get] at hi_le hpre ⊢
                        by_cases hilt : i.toNat < bsA.length
                        · have hult : i.ult (BitVec.ofNat 64 bsA.length) = true := by
                            unfold BitVec.ult; rw [hbl_tn]; simp [hilt]
                          have hiBv : BitVec.ofNat 64 i.toNat = i :=
                            BitVec.eq_of_toNat_eq
                              (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt])
                          obtain ⟨Ra, hca⟩ := bytes_get_cell hilt (by omega)
                            (F := cell64 (a + 8#64) (BitVec.ofNat 64 (bsA.length + 1)) ⋆ Fa)
                            (sep_cast hma (by ac_rfl))
                          obtain ⟨Rb, hcb⟩ := bytes_get_cell (by omega : i.toNat < bsB.length)
                            (by omega)
                            (F := cell64 (b + 8#64) (BitVec.ofNat 64 (bsB.length + 1)) ⋆ Fb)
                            (sep_cast hmb (by ac_rfl))
                          rw [hiBv] at hca hcb
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hAt
                              dsimp only [vals, Arg.val, lkStringByteAtSpec]
                              refine ⟨bsA[i.toNat].toBitVec, Ra, hca, ?_⟩
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec; apply hAt
                                  dsimp only [vals, Arg.val, lkStringByteAtSpec]
                                  refine ⟨bsB[i.toNat].toBitVec, Rb, hcb, ?_⟩
                                  by_cases hbeq : bsA[i.toNat] = bsB[i.toNat]
                                  · have h32 : bsA[i.toNat].toBitVec.setWidth 32 =
                                        bsB[i.toNat].toBitVec.setWidth 32 :=
                                      (u8_setWidth32_eq_iff _ _).mpr hbeq
                                    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                                      rw [BitVec.toNat_add,
                                        show (1#64 : BitVec 64).toNat = 1 from rfl,
                                        Nat.mod_eq_of_lt (by omega)]
                                    have hih : _L (i + 1#64, ()) m :=
                                      ih (i + 1#64) m (by rw [hi1]; omega)
                                        ⟨by rw [hi1]; omega, fun k hk1 hk2 => by
                                          rw [hi1] at hk1
                                          by_cases hki : k = i.toNat
                                          · subst hki; exact hbeq
                                          · exact hpre k (by omega) hk2⟩
                                        (by rw [sep_emp])
                                    clear ih
                                    sym => fsteps
                                  · have h32 : bsA[i.toNat].toBitVec.setWidth 32 ≠
                                        bsB[i.toNat].toBitVec.setWidth 32 := fun he =>
                                      hbeq ((u8_setWidth32_eq_iff _ _).mp he)
                                    have hne : bsA ≠ bsB := fun he => by subst he; exact hbeq rfl
                                    rw [show (bsA == bsB) = false from beq_false_of_ne hne] at hQ
                                    sym => fsteps
                        · have hult : i.ult (BitVec.ofNat 64 bsA.length) = false := by
                            unfold BitVec.ult; rw [hbl_tn]; simp [hilt]
                          have hEq : bsA = bsB := List.ext_getElem hlen (fun k hk1 _ =>
                            hpre k (by omega) hk1)
                          rw [show (bsA == bsB) = true by simp [hEq]] at hQ
                          sym => fsteps
                  · intro J hJ
                    exact FC.Head.head_wp_cmp_ugt rfl rfl
                      ⟨fun _ => FC.Head.head_wp_sub rfl rfl (hJ _ m ⟨hblen, rfl⟩),
                       fun hf => absurd (hszPos.symm.trans hf) (by decide)⟩
            · have hszNe : BitVec.ofNat 64 (bsA.length + 1) ≠ BitVec.ofNat 64 (bsB.length + 1) :=
                fun he => by
                  have := congrArg BitVec.toNat he
                  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hla,
                    Nat.mod_eq_of_lt hlb] at this
                  omega
              have hne : bsA ≠ bsB := fun he => hlen (congrArg List.length he)
              rw [show (bsA == bsB) = false by exact beq_false_of_ne hne] at hQ
              sym => fsteps

/-! ## 3. All 5 Remaining `Level` Constructors & `lk_level_ctor_rank` -/

@[expose] def lkLevelMkSuccSpec : Spec [i64, i64] [i64] :=
  fun (rt, u, ()) m Q _ =>
    ∃ (ud : BitVec 64),
      lkLevelDataAt u ud m ∧
      if lkLevelMaxDepth < lkLvlDataDepth ud + 1 then
        lkDecNonFreeSpec (rt, u, ()) m (fun _ m1 => Q (0#64, ()) m1) (fun _ _ _ _ => False)
      else
        ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
          (∀ m1, MultiMayOom regs 24 →
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
            lkDecNonFreeSpec (rt, u, ()) m1 (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)) ∧
          (∀ p m',
            (∃ (regs' : List RegionEntry) (cap : Nat),
              SameRegionsGeom regs regs' ∧
              p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
              24 ≤ cap ∧ cap = allocCap 24 ∧ live p = none ∧
              (MultiHeapInv rt regs' (live.insert p cap) ⋆
               lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
               LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 8) ⋆
               cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) (lkLevelSuccData ud) ⋆
               region (p + 24#64) (cap - 24) ⋆ R) m') →
            Q (p, ()) m')

private theorem bv64_shift40_lt (d : BitVec 64) : (d >>> (40 : Nat)).toNat < 2 ^ 24 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := d.isLt; omega

private theorem bv64_bit_and1_eq (d : BitVec 64) (s : Nat) :
    ((((d >>> s) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) = (((d >>> s) &&& 1#64) == 1#64) := by
  rw [bv64_bit_to_u32 d s]
  cases ((d >>> s) &&& 1#64) == 1#64 <;> rfl

private theorem bv64_or_bit_and1_eq (u v : BitVec 64) (s : Nat) (_hs : s < 64) :
    (((((u ||| v) >>> s) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) =
      ((((u >>> s) &&& 1#64) == 1#64) || (((v >>> s) &&& 1#64) == 1#64)) := by
  rw [bv64_bit_and1_eq]
  have hbit : ∀ (x : BitVec 64), (((x >>> s) &&& 1#64) == 1#64) = x.getLsbD s := fun x => by
    have heq : (x >>> s) &&& 1#64 = if x.getLsbD s then 1#64 else 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      cases j with
      | zero => cases hx : x.getLsbD s <;> simp [hx]
      | succ k =>
        have h0 : (1#64 : BitVec 64).getLsbD (k + 1) = false :=
          (by decide : ∀ t : Fin 63, (1#64 : BitVec 64).getLsbD (t.val + 1) = false) ⟨k, by omega⟩
        cases x.getLsbD s <;> simp [BitVec.getLsbD_and, h0]
    rw [heq]; cases x.getLsbD s <;> rfl
  rw [hbit (u ||| v), hbit u, hbit v, BitVec.getLsbD_or]

theorem lk_level_mk_succ_wp (Γ : Env)
    (hLD : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hDec : Γ.Has "lk_dec" lkDecNonFreeSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkLevelMkSuccSpec xs m Q X → Func.wp Γ lk_level_mk_succ.body xs m Q X := by
  dsimp [lk_level_mk_succ]; rintro ⟨rt, u, ⟨⟩⟩ m Q X ⟨ud, hAt, hbr⟩
  unfold Func.wp lk_level_mk_succ_body
  have hlt24 := bv64_shift40_lt ud
  have hdp_tn : ((ud >>> (40 : BitVec 64)) + 1#64).toNat = lkLvlDataDepth ud + 1 := by
    unfold lkLvlDataDepth
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by change (ud >>> (40 : Nat)).toNat + 1 < 2 ^ 64; omega)]
    rfl
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
      refine lkLevelDataSpec_of_at hAt ?_
      by_cases hgt : lkLevelMaxDepth < lkLvlDataDepth ud + 1
      · rw [ite_eq_left hgt] at hbr
        have hgt_nat : 16777215 < ((ud >>> (40 : BitVec 64)) + 1#64).toNat := by
          rw [hdp_tn]; unfold lkLevelMaxDepth at hgt; omega
        have hult : (0xFFFFFF#64 : BitVec 64).ult ((ud >>> (40 : BitVec 64)) + 1#64) = true := by
          unfold BitVec.ult
          change decide (16777215 < ((ud >>> (40 : BitVec 64)) + 1#64).toNat) = true
          exact decide_eq_true hgt_nat
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecNonFreeSpec_mono hbr (fun _ m1 hQ1 => ?_)
            sym => fsteps
      · rw [ite_eq_right hgt] at hbr
        rcases hbr with ⟨regs, live, rm, R, hm, hOom, hQ⟩
        have hle_nat : ¬ (16777215 < ((ud >>> (40 : BitVec 64)) + 1#64).toNat) := by
          rw [hdp_tn]; unfold lkLevelMaxDepth at hgt; omega
        have hult : (0xFFFFFF#64 : BitVec 64).ult ((ud >>> (40 : BitVec 64)) + 1#64) = false := by
          unfold BitVec.ult
          change decide (16777215 < ((ud >>> (40 : BitVec 64)) + 1#64).toNat) = false
          exact decide_eq_false hle_nat
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkLevelMkDataSpec]
                have hdata_eq :
                    lkLevelMkData (lkMixHash 2243#64 (ud &&& 0xFFFFFFFF#64))
                      ((ud >>> (40 : BitVec 64)) + 1#64).toNat
                      ((((ud >>> (32 : BitVec 64)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32)
                      ((((ud >>> (33 : BitVec 64)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) =
                    lkLevelSuccData ud := by
                  unfold lkLevelSuccData lkLvlDataHash lkLvlDataHasMVar lkLvlDataHasParam
                  rw [hdp_tn]
                  change lkLevelMkData _ _
                    ((((ud >>> (32 : Nat)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32)
                    ((((ud >>> (33 : Nat)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) = _
                  rw [bv64_bit_and1_eq ud 32, bv64_bit_and1_eq ud 33]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorSpec]
                    rw [ite_eq_right
                      (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
                    refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                    rcases hres with ⟨rfl, hoom, hm1⟩ |
                        ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hcap16, hcap_al,
                         hp_fit, hnone, hm1⟩
                    · sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          refine lkDecNonFreeSpec_mono (hOom m1 hoom hm1) (fun _ m2 hQ2 => ?_)
                          clear hQ; sym => fsteps
                    · have hcap_ge : 24 ≤ cap := hal_le
                      let rm' : LkRtMeta :=
                        { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                      change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                        lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 8) ⋆
                        array64 (p + 8#64) [1#64] ⋆ region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
                      obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16)
                        (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                          lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 8) ⋆
                          array64 (p + 8#64) [1#64] ⋆ R)
                        (by omega) (by omega) (sep_cast hm1 (by ac_rfl))
                      simp only [array64, sep_emp] at hm2
                      let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                        lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 8) ⋆
                        region (p + 24#64) (cap - 24) ⋆ R
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hSet
                          dsimp only [vals, Arg.val, lkCtorSetSpec]
                          have ha0 : p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) =
                              p + 8#64 := by
                            change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
                          refine ⟨1#64, cell64 (p + 16#64) wd ⋆ FKeep,
                            by rw [ha0]; dsimp only [FKeep]; sep_ac hm2, fun m2 hm3 => ?_⟩
                          rw [ha0] at hm3
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hSetU64
                              dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                              have ha8 : p + 8#64 + ((8 : BitVec 32).setWidth 64) = p + 16#64 := by
                                rw [BitVec.add_assoc]; rfl
                              refine ⟨wd, cell64 (p + 8#64) u ⋆ FKeep,
                                by rw [ha8]; sep_ac hm3, fun m3 hm4 => ?_⟩
                              rw [ha8] at hm4
                              sym =>
                                fsteps
                                tactic =>
                                  refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                                    hnone, ?_⟩
                                  rw [← hdata_eq]; dsimp only [FKeep] at hm4; sep_ac hm4

@[expose] def lkLevelMkBinSpec (tag : Nat) (seed : BitVec 64) : Spec [i64, i64, i64] [i64] :=
  fun (rt, u, v, ()) m Q _ =>
    ∃ (ud vd : BitVec 64),
      lkLevelDataAt u ud m ∧
      lkLevelDataAt v vd m ∧
      if lkLevelMaxDepth < Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1 then
        lkDecNonFreeSpec (rt, u, ()) m
          (fun _ m1 =>
            lkDecNonFreeSpec (rt, v, ()) m1 (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)
      else
        ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
          (∀ m1, MultiMayOom regs 32 →
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
            lkDecNonFreeSpec (rt, u, ()) m1
              (fun _ m2 =>
                lkDecNonFreeSpec (rt, v, ()) m2
                  (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False))
              (fun _ _ _ _ => False)) ∧
          (∀ p m',
            (∃ (regs' : List RegionEntry) (cap : Nat),
              SameRegionsGeom regs regs' ∧
              p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
              32 ≤ cap ∧ cap = allocCap 32 ∧ live p = none ∧
              (MultiHeapInv rt regs' (live.insert p cap) ⋆
               lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
               LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 2 8) ⋆
               cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) v ⋆
               cell64 (p + 24#64) (lkLevelBinData seed ud vd) ⋆
               region (p + 32#64) (cap - 32) ⋆ R) m') →
            Q (p, ()) m')

@[expose] def lkLevelMkMaxRawSpec : Spec [i64, i64, i64] [i64] := lkLevelMkBinSpec 2 2251#64
@[expose] def lkLevelMkIMaxRawSpec : Spec [i64, i64, i64] [i64] := lkLevelMkBinSpec 3 2267#64

private theorem bv64_max_shift40 (ud vd : BitVec 64) :
    let du := ud >>> (40 : BitVec 64)
    let dv := vd >>> (40 : BitVec 64)
    let md := if du.toNat > dv.toNat then du else dv
    (md + 1#64).toNat = Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1 := by
  dsimp only
  have hu := bv64_shift40_lt ud; have hv := bv64_shift40_lt vd
  unfold lkLvlDataDepth Nat.max
  change ((if (ud >>> (40 : Nat)).toNat > (vd >>> (40 : Nat)).toNat
      then ud >>> (40 : Nat) else vd >>> (40 : Nat)) + 1#64).toNat = _
  by_cases h : (ud >>> (40 : Nat)).toNat > (vd >>> (40 : Nat)).toNat
  · simp only [h, ↓reduceIte]
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [h, ↓reduceIte]
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega

theorem lk_level_mk_max_raw_wp (Γ : Env)
    (hLD : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hDec : Γ.Has "lk_dec" lkDecNonFreeSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkLevelMkMaxRawSpec xs m Q X → Func.wp Γ lk_level_mk_max_raw.body xs m Q X := by
  dsimp [lk_level_mk_max_raw]; rintro ⟨rt, u, v, ⟨⟩⟩ m Q X hspec
  dsimp only [lkLevelMkMaxRawSpec, lkLevelMkBinSpec] at hspec
  rcases hspec with ⟨ud, vd, hAtU, hAtV, hbr⟩
  unfold Func.wp lk_level_mk_max_raw_body
  let du := ud >>> (40 : BitVec 64)
  let dv := vd >>> (40 : BitVec 64)
  let md := if du.toNat > dv.toNat then du else dv
  have hdp_tn : (md + 1#64).toNat = Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1 :=
    bv64_max_shift40 ud vd
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
      refine lkLevelDataSpec_of_at hAtU ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
          refine lkLevelDataSpec_of_at hAtV ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state1 (α := BitVec 64) (t := i64) (fun x => x)
                (fun x m0 => x = md ∧ m = m0) ?_ ?_
              · rintro _J x _ ⟨hx, rfl⟩
                have hx_tn : (x + 1#64).toNat =
                    Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1 := by
                  rw [hx]; exact hdp_tn
                by_cases hgt : lkLevelMaxDepth < Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1
                · rw [ite_eq_left hgt] at hbr
                  have hgt_nat : 16777215 < (x + 1#64).toNat := by
                    rw [hx_tn]; unfold lkLevelMaxDepth at hgt; omega
                  have hult : (0xFFFFFF#64 : BitVec 64).ult (x + 1#64) = true := by
                    unfold BitVec.ult; change decide (16777215 < (x + 1#64).toNat) = true
                    exact decide_eq_true hgt_nat
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkDecNonFreeSpec_mono hbr (fun _ m1 hdec2 => ?_)
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          refine lkDecNonFreeSpec_mono hdec2 (fun _ m2 hQ2 => ?_)
                          sym => fsteps
                · rw [ite_eq_right hgt] at hbr
                  rcases hbr with ⟨regs, live, rm, R, hm, hOom, hQ⟩
                  have hle_nat : ¬ (16777215 < (x + 1#64).toNat) := by
                    rw [hx_tn]; unfold lkLevelMaxDepth at hgt; omega
                  have hult : (0xFFFFFF#64 : BitVec 64).ult (x + 1#64) = false := by
                    unfold BitVec.ult; change decide (16777215 < (x + 1#64).toNat) = false
                    exact decide_eq_false hle_nat
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hMix
                          dsimp only [vals, Arg.val, lkMixHashSpec]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hMkData
                              dsimp only [vals, Arg.val, lkLevelMkDataSpec]
                              have hdata_eq :
                                  lkLevelMkData
                                    (lkMixHash 2251#64
                                      (lkMixHash (ud &&& 0xFFFFFFFF#64) (vd &&& 0xFFFFFFFF#64)))
                                    (x + 1#64).toNat
                                    (((((ud ||| vd) >>> (32 : BitVec 64)) &&& 1#64).setWidth 32
                                      &&& 1#32) == 1#32)
                                    (((((ud ||| vd) >>> (33 : BitVec 64)) &&& 1#64).setWidth 32
                                      &&& 1#32) == 1#32) =
                                  lkLevelBinData 2251#64 ud vd := by
                                unfold lkLevelBinData lkLvlDataHash
                                  lkLvlDataHasMVar lkLvlDataHasParam
                                rw [hx_tn]
                                change lkLevelMkData _ _
                                  (((((ud ||| vd) >>> (32 : Nat)) &&& 1#64).setWidth 32
                                    &&& 1#32) == 1#32)
                                  (((((ud ||| vd) >>> (33 : Nat)) &&& 1#64).setWidth 32
                                    &&& 1#32) == 1#32) = _
                                rw [bv64_or_bit_and1_eq ud vd 32 (by decide),
                                  bv64_or_bit_and1_eq ud vd 33 (by decide)]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec; apply hAlloc
                                  dsimp only [vals, Arg.val, lkAllocCtorSpec]
                                  rw [ite_eq_right (by
                                    unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize
                                    decide)]
                                  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                                  rcases hres with ⟨rfl, hoom, hm1⟩ |
                                      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                                       hcap16, hcap_al, hp_fit, hnone, hm1⟩
                                  · sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        apply wp_call_of_spec; apply hDec
                                        dsimp only [vals, Arg.val]
                                        refine lkDecNonFreeSpec_mono (hOom m1 hoom hm1)
                                          (fun _ m2 hdec2 => ?_)
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            apply wp_call_of_spec; apply hDec
                                            dsimp only [vals, Arg.val]
                                            refine lkDecNonFreeSpec_mono hdec2
                                              (fun _ m3 hQ3 => ?_)
                                            clear hQ; sym => fsteps
                                  · have hcap_ge : 32 ≤ cap := hal_le
                                    let rm' : LkRtMeta :=
                                      { rm with liveObjs :=
                                          (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                                    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                      lkRtMetaMem rt rm' ⋆
                                      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆
                                      array64 (p + 8#64) [1#64, 1#64] ⋆
                                      region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
                                    obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24)
                                      (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                        lkRtMetaMem rt rm' ⋆
                                        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆
                                        array64 (p + 8#64) [1#64, 1#64] ⋆ R)
                                      (by omega) (by omega) (sep_cast hm1 (by ac_rfl))
                                    simp only [array64, sep_emp] at hm2
                                    have h16 : p + 8#64 + 8 = p + 16#64 := by
                                      rw [BitVec.add_assoc]; rfl
                                    rw [h16] at hm2
                                    let FKeep :=
                                      MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                      lkRtMetaMem rt rm' ⋆
                                      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆
                                      region (p + 32#64) (cap - 32) ⋆ R
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        apply wp_call_of_spec; apply hSet
                                        dsimp only [vals, Arg.val, lkCtorSetSpec]
                                        have ha0 : p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) =
                                            p + 8#64 := by
                                          change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
                                        refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆
                                          cell64 (p + 24#64) wd ⋆ FKeep,
                                          by rw [ha0]; dsimp only [FKeep]; sep_ac hm2,
                                          fun m2 hm3 => ?_⟩
                                        rw [ha0] at hm3
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            apply wp_call_of_spec; apply hSet
                                            dsimp only [vals, Arg.val, lkCtorSetSpec]
                                            have ha1 : p + 8#64 +
                                                ((1 : BitVec 32).setWidth 64 <<< 3) =
                                                p + 16#64 := by rw [BitVec.add_assoc]; rfl
                                            refine ⟨1#64, cell64 (p + 8#64) u ⋆
                                              cell64 (p + 24#64) wd ⋆ FKeep,
                                              by rw [ha1]; sep_ac hm3, fun m3 hm4 => ?_⟩
                                            rw [ha1] at hm4
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                apply wp_call_of_spec; apply hSetU64
                                                dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                                                have ha2 : p + 8#64 +
                                                    ((16 : BitVec 32).setWidth 64) =
                                                    p + 24#64 := by rw [BitVec.add_assoc]; rfl
                                                refine ⟨wd, cell64 (p + 8#64) u ⋆
                                                  cell64 (p + 16#64) v ⋆ FKeep,
                                                  by rw [ha2]; sep_ac hm4, fun m4 hm5 => ?_⟩
                                                rw [ha2] at hm5
                                                sym =>
                                                  fsteps
                                                  tactic =>
                                                    refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns,
                                                      hal_le, hcap_ac, hnone, ?_⟩
                                                    rw [← hdata_eq]
                                                    dsimp only [FKeep] at hm5; sep_ac hm5
              · intro J hJ
                by_cases hgt : du.toNat > dv.toNat
                · have hult : dv.ult du = true := by unfold BitVec.ult; simp [hgt]
                  have hmv : du = md := by simp [md, hgt]
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun _ => hJ du m ⟨hmv, rfl⟩, fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                · have hult : dv.ult du = false := by unfold BitVec.ult; simp [hgt]
                  have hmv : dv = md := by simp [md, hgt]
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun ht => absurd (ht.symm.trans hult) (by decide), fun _ => hJ dv m ⟨hmv, rfl⟩⟩

theorem lk_level_mk_imax_raw_wp (Γ : Env)
    (hLD : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hDec : Γ.Has "lk_dec" lkDecNonFreeSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkLevelMkIMaxRawSpec xs m Q X → Func.wp Γ lk_level_mk_imax_raw.body xs m Q X := by
  dsimp [lk_level_mk_imax_raw]; rintro ⟨rt, u, v, ⟨⟩⟩ m Q X hspec
  dsimp only [lkLevelMkIMaxRawSpec, lkLevelMkBinSpec] at hspec
  rcases hspec with ⟨ud, vd, hAtU, hAtV, hbr⟩
  unfold Func.wp lk_level_mk_imax_raw_body
  let du := ud >>> (40 : BitVec 64)
  let dv := vd >>> (40 : BitVec 64)
  let md := if du.toNat > dv.toNat then du else dv
  have hdp_tn : (md + 1#64).toNat = Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1 :=
    bv64_max_shift40 ud vd
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
      refine lkLevelDataSpec_of_at hAtU ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
          refine lkLevelDataSpec_of_at hAtV ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state1 (α := BitVec 64) (t := i64) (fun x => x)
                (fun x m0 => x = md ∧ m = m0) ?_ ?_
              · rintro _J x _ ⟨hx, rfl⟩
                have hx_tn : (x + 1#64).toNat =
                    Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1 := by
                  rw [hx]; exact hdp_tn
                by_cases hgt : lkLevelMaxDepth < Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1
                · rw [ite_eq_left hgt] at hbr
                  have hgt_nat : 16777215 < (x + 1#64).toNat := by
                    rw [hx_tn]; unfold lkLevelMaxDepth at hgt; omega
                  have hult : (0xFFFFFF#64 : BitVec 64).ult (x + 1#64) = true := by
                    unfold BitVec.ult; change decide (16777215 < (x + 1#64).toNat) = true
                    exact decide_eq_true hgt_nat
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkDecNonFreeSpec_mono hbr (fun _ m1 hdec2 => ?_)
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          refine lkDecNonFreeSpec_mono hdec2 (fun _ m2 hQ2 => ?_)
                          sym => fsteps
                · rw [ite_eq_right hgt] at hbr
                  rcases hbr with ⟨regs, live, rm, R, hm, hOom, hQ⟩
                  have hle_nat : ¬ (16777215 < (x + 1#64).toNat) := by
                    rw [hx_tn]; unfold lkLevelMaxDepth at hgt; omega
                  have hult : (0xFFFFFF#64 : BitVec 64).ult (x + 1#64) = false := by
                    unfold BitVec.ult; change decide (16777215 < (x + 1#64).toNat) = false
                    exact decide_eq_false hle_nat
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hMix
                          dsimp only [vals, Arg.val, lkMixHashSpec]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hMkData
                              dsimp only [vals, Arg.val, lkLevelMkDataSpec]
                              have hdata_eq :
                                  lkLevelMkData
                                    (lkMixHash 2267#64
                                      (lkMixHash (ud &&& 0xFFFFFFFF#64) (vd &&& 0xFFFFFFFF#64)))
                                    (x + 1#64).toNat
                                    (((((ud ||| vd) >>> (32 : BitVec 64)) &&& 1#64).setWidth 32
                                      &&& 1#32) == 1#32)
                                    (((((ud ||| vd) >>> (33 : BitVec 64)) &&& 1#64).setWidth 32
                                      &&& 1#32) == 1#32) =
                                  lkLevelBinData 2267#64 ud vd := by
                                unfold lkLevelBinData lkLvlDataHash
                                  lkLvlDataHasMVar lkLvlDataHasParam
                                rw [hx_tn]
                                change lkLevelMkData _ _
                                  (((((ud ||| vd) >>> (32 : Nat)) &&& 1#64).setWidth 32
                                    &&& 1#32) == 1#32)
                                  (((((ud ||| vd) >>> (33 : Nat)) &&& 1#64).setWidth 32
                                    &&& 1#32) == 1#32) = _
                                rw [bv64_or_bit_and1_eq ud vd 32 (by decide),
                                  bv64_or_bit_and1_eq ud vd 33 (by decide)]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec; apply hAlloc
                                  dsimp only [vals, Arg.val, lkAllocCtorSpec]
                                  rw [ite_eq_right (by
                                    unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize
                                    decide)]
                                  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                                  rcases hres with ⟨rfl, hoom, hm1⟩ |
                                      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                                       hcap16, hcap_al, hp_fit, hnone, hm1⟩
                                  · sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        apply wp_call_of_spec; apply hDec
                                        dsimp only [vals, Arg.val]
                                        refine lkDecNonFreeSpec_mono (hOom m1 hoom hm1)
                                          (fun _ m2 hdec2 => ?_)
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            apply wp_call_of_spec; apply hDec
                                            dsimp only [vals, Arg.val]
                                            refine lkDecNonFreeSpec_mono hdec2
                                              (fun _ m3 hQ3 => ?_)
                                            clear hQ; sym => fsteps
                                  · have hcap_ge : 32 ≤ cap := hal_le
                                    let rm' : LkRtMeta :=
                                      { rm with liveObjs :=
                                          (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                                    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                      lkRtMetaMem rt rm' ⋆
                                      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 2 8) ⋆
                                      array64 (p + 8#64) [1#64, 1#64] ⋆
                                      region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
                                    obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24)
                                      (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                        lkRtMetaMem rt rm' ⋆
                                        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 2 8) ⋆
                                        array64 (p + 8#64) [1#64, 1#64] ⋆ R)
                                      (by omega) (by omega) (sep_cast hm1 (by ac_rfl))
                                    simp only [array64, sep_emp] at hm2
                                    have h16 : p + 8#64 + 8 = p + 16#64 := by
                                      rw [BitVec.add_assoc]; rfl
                                    rw [h16] at hm2
                                    let FKeep :=
                                      MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                      lkRtMetaMem rt rm' ⋆
                                      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 2 8) ⋆
                                      region (p + 32#64) (cap - 32) ⋆ R
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        apply wp_call_of_spec; apply hSet
                                        dsimp only [vals, Arg.val, lkCtorSetSpec]
                                        have ha0 : p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) =
                                            p + 8#64 := by
                                          change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
                                        refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆
                                          cell64 (p + 24#64) wd ⋆ FKeep,
                                          by rw [ha0]; dsimp only [FKeep]; sep_ac hm2,
                                          fun m2 hm3 => ?_⟩
                                        rw [ha0] at hm3
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            apply wp_call_of_spec; apply hSet
                                            dsimp only [vals, Arg.val, lkCtorSetSpec]
                                            have ha1 : p + 8#64 +
                                                ((1 : BitVec 32).setWidth 64 <<< 3) =
                                                p + 16#64 := by rw [BitVec.add_assoc]; rfl
                                            refine ⟨1#64, cell64 (p + 8#64) u ⋆
                                              cell64 (p + 24#64) wd ⋆ FKeep,
                                              by rw [ha1]; sep_ac hm3, fun m3 hm4 => ?_⟩
                                            rw [ha1] at hm4
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                apply wp_call_of_spec; apply hSetU64
                                                dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                                                have ha2 : p + 8#64 +
                                                    ((16 : BitVec 32).setWidth 64) =
                                                    p + 24#64 := by rw [BitVec.add_assoc]; rfl
                                                refine ⟨wd, cell64 (p + 8#64) u ⋆
                                                  cell64 (p + 16#64) v ⋆ FKeep,
                                                  by rw [ha2]; sep_ac hm4, fun m4 hm5 => ?_⟩
                                                rw [ha2] at hm5
                                                sym =>
                                                  fsteps
                                                  tactic =>
                                                    refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns,
                                                      hal_le, hcap_ac, hnone, ?_⟩
                                                    rw [← hdata_eq]
                                                    dsimp only [FKeep] at hm5; sep_ac hm5
              · intro J hJ
                by_cases hgt : du.toNat > dv.toNat
                · have hult : dv.ult du = true := by unfold BitVec.ult; simp [hgt]
                  have hmv : du = md := by simp [md, hgt]
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun _ => hJ du m ⟨hmv, rfl⟩, fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                · have hult : dv.ult du = false := by unfold BitVec.ult; simp [hgt]
                  have hmv : dv = md := by simp [md, hgt]
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun ht => absurd (ht.symm.trans hult) (by decide), fun _ => hJ dv m ⟨hmv, rfl⟩⟩

@[expose] def lkLevelMkNameLeafSpec (tag : Nat) (mkData : BitVec 64 → BitVec 64) :
    Spec [i64, i64] [i64] :=
  fun (rt, nm, ()) m Q _ =>
    ∃ (nh : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkNameHashAt nm nh m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 24 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecNonFreeSpec (rt, nm, ()) m1 (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          24 ≤ cap ∧ cap = allocCap 24 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 1 8) ⋆
           cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) (mkData nh) ⋆
           region (p + 24#64) (cap - 24) ⋆ R) m') →
        Q (p, ()) m')

@[expose] def lkLevelMkParamSpec : Spec [i64, i64] [i64] :=
  lkLevelMkNameLeafSpec 4 (fun nh => lkLevelMkData (lkMixHash 2239#64 nh) 0 false true)

@[expose] def lkLevelMkMVarSpec : Spec [i64, i64] [i64] :=
  lkLevelMkNameLeafSpec 5
    (fun nh => lkLevelMkData (lkMixHash 2237#64 (lkMixHash 0#64 nh)) 0 true false)

theorem lk_level_mk_param_wp (Γ : Env)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorSpec)
    (hDec : Γ.Has "lk_dec" lkDecNonFreeSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkLevelMkParamSpec xs m Q X → Func.wp Γ lk_level_mk_param.body xs m Q X := by
  dsimp [lk_level_mk_param]; rintro ⟨rt, nm, ⟨⟩⟩ m Q X ⟨nh, regs, live, rm, R, hAt, hm, hOom, hQ⟩
  unfold Func.wp lk_level_mk_param_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
      refine lkNameHashSpec_of_at hAt ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkLevelMkDataSpec]
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorSpec]
                  rw [ite_eq_right
                    (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
                  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                  rcases hres with ⟨rfl, hoom, hm1⟩ |
                      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hcap16, hcap_al,
                       hp_fit, hnone, hm1⟩
                  · sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        refine lkDecNonFreeSpec_mono (hOom m1 hoom hm1) (fun _ m2 hQ2 => ?_)
                        clear hQ; sym => fsteps
                  · have hcap_ge : 24 ≤ cap := hal_le
                    let rm' : LkRtMeta :=
                      { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                      lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆
                      array64 (p + 8#64) [1#64] ⋆ region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
                    obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16)
                      (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                        lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆
                        array64 (p + 8#64) [1#64] ⋆ R)
                      (by omega) (by omega) (sep_cast hm1 (by ac_rfl))
                    simp only [array64, sep_emp] at hm2
                    let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                      lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆
                      region (p + 24#64) (cap - 24) ⋆ R
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                        have ha0 : p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
                          change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
                        refine ⟨1#64, cell64 (p + 16#64) wd ⋆ FKeep,
                          by rw [ha0]; dsimp only [FKeep]; sep_ac hm2, fun m2 hm3 => ?_⟩
                        rw [ha0] at hm3
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hSetU64
                            dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                            have ha8 : p + 8#64 + ((8 : BitVec 32).setWidth 64) = p + 16#64 := by
                              rw [BitVec.add_assoc]; rfl
                            refine ⟨wd, cell64 (p + 8#64) nm ⋆ FKeep,
                              by rw [ha8]; sep_ac hm3, fun m3 hm4 => ?_⟩
                            rw [ha8] at hm4
                            sym =>
                              fsteps
                              tactic =>
                                refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                                  hnone, ?_⟩
                                dsimp only [FKeep] at hm4; sep_ac hm4

theorem lk_level_mk_mvar_wp (Γ : Env)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorSpec)
    (hDec : Γ.Has "lk_dec" lkDecNonFreeSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkLevelMkMVarSpec xs m Q X → Func.wp Γ lk_level_mk_mvar.body xs m Q X := by
  dsimp [lk_level_mk_mvar]; rintro ⟨rt, nm, ⟨⟩⟩ m Q X ⟨nh, regs, live, rm, R, hAt, hm, hOom, hQ⟩
  unfold Func.wp lk_level_mk_mvar_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
      refine lkNameHashSpec_of_at hAt ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hMkData
                  dsimp only [vals, Arg.val, lkLevelMkDataSpec]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hAlloc
                      dsimp only [vals, Arg.val, lkAllocCtorSpec]
                      rw [ite_eq_right
                        (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
                      refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                      rcases hres with ⟨rfl, hoom, hm1⟩ |
                          ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hcap16, hcap_al,
                           hp_fit, hnone, hm1⟩
                      · sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                            refine lkDecNonFreeSpec_mono (hOom m1 hoom hm1) (fun _ m2 hQ2 => ?_)
                            clear hQ; sym => fsteps
                      · have hcap_ge : 24 ≤ cap := hal_le
                        let rm' : LkRtMeta :=
                          { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                        change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                          lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 1 8) ⋆
                          array64 (p + 8#64) [1#64] ⋆ region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
                        obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16)
                          (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                            lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 1 8) ⋆
                            array64 (p + 8#64) [1#64] ⋆ R)
                          (by omega) (by omega) (sep_cast hm1 (by ac_rfl))
                        simp only [array64, sep_emp] at hm2
                        let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                          lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 1 8) ⋆
                          region (p + 24#64) (cap - 24) ⋆ R
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hSet
                            dsimp only [vals, Arg.val, lkCtorSetSpec]
                            have ha0 : p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) =
                                p + 8#64 := by
                              change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
                            refine ⟨1#64, cell64 (p + 16#64) wd ⋆ FKeep,
                              by rw [ha0]; dsimp only [FKeep]; sep_ac hm2, fun m2 hm3 => ?_⟩
                            rw [ha0] at hm3
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; apply hSetU64
                                dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                                have ha8 : p + 8#64 + ((8 : BitVec 32).setWidth 64) =
                                    p + 16#64 := by
                                  rw [BitVec.add_assoc]; rfl
                                refine ⟨wd, cell64 (p + 8#64) nm ⋆ FKeep,
                                  by rw [ha8]; sep_ac hm3, fun m3 hm4 => ?_⟩
                                rw [ha8] at hm4
                                sym =>
                                  fsteps
                                  tactic =>
                                    refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                                      hnone, ?_⟩
                                    dsimp only [FKeep] at hm4; sep_ac hm4

@[expose] def lkLevelTagRank (tag : BitVec 8) : BitVec 32 :=
  if tag == 4#8 then 1#32
  else if tag == 5#8 then 2#32
  else if tag == 1#8 then 3#32
  else if tag == 2#8 then 4#32
  else 5#32

@[expose] def lkLevelCtorRankSpec : Spec [i64] [i32] :=
  fun (u, ()) m Q _ =>
    if isTaggedScalar u = true then Q (0#32, ()) m
    else ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr u hdr ⋆ R) m ∧ Q (lkLevelTagRank hdr.tag, ()) m

private theorem bv8_sw32_eq (a b : BitVec 8) : a.setWidth 32 = b.setWidth 32 ↔ a = b :=
  ⟨fun h => BitVec.eq_of_toNat_eq (by
    have ht := congrArg BitVec.toNat h; have ha := a.isLt; have hb := b.isLt
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)] at ht; exact ht),
   fun h => by subst h; rfl⟩

theorem lk_level_ctor_rank_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkLevelCtorRankSpec xs m Q X → Func.wp Γ lk_level_ctor_rank.body xs m Q X := by
  dsimp [lk_level_ctor_rank]; rintro ⟨u, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_level_ctor_rank_body; dsimp only [lkLevelCtorRankSpec] at hspec
  by_cases hsc : isTaggedScalar u = true
  · rw [ite_eq_left hsc] at hspec
    have hand := (isTaggedScalar_iff_and1_ne u).mp hsc; sym => fsteps
  · rw [ite_eq_right hsc] at hspec
    have hand0 := (isTaggedScalar_false_iff_and1_eq u).mp (Bool.eq_false_iff.mpr hsc)
    rcases hspec with ⟨hdr, R, hm, hQ⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
        rw [ite_eq_right hsc]; refine ⟨hdr, R, hm, ?_⟩
        unfold lkLevelTagRank at hQ
        by_cases h4 : hdr.tag = 4#8
        · have ht : hdr.tag.setWidth 32 = 4#32 := by rw [h4]; rfl
          simp [h4] at hQ; sym => fsteps
        · have ht4 : hdr.tag.setWidth 32 ≠ 4#32 := fun h => h4 ((bv8_sw32_eq _ 4#8).mp h)
          by_cases h5 : hdr.tag = 5#8
          · have ht : hdr.tag.setWidth 32 = 5#32 := by rw [h5]; rfl
            simp [h5] at hQ; sym => fsteps
          · have ht5 : hdr.tag.setWidth 32 ≠ 5#32 := fun h => h5 ((bv8_sw32_eq _ 5#8).mp h)
            by_cases h1 : hdr.tag = 1#8
            · have ht : hdr.tag.setWidth 32 = 1#32 := by rw [h1]; rfl
              simp [h1] at hQ; sym => fsteps
            · have ht1 : hdr.tag.setWidth 32 ≠ 1#32 := fun h => h1 ((bv8_sw32_eq _ 1#8).mp h)
              by_cases h2 : hdr.tag = 2#8
              · have ht : hdr.tag.setWidth 32 = 2#32 := by rw [h2]; rfl
                simp [h2] at hQ; sym => fsteps
              · have ht2 : hdr.tag.setWidth 32 ≠ 2#32 := fun h => h2 ((bv8_sw32_eq _ 2#8).mp h)
                simp [h4, h5, h1, h2] at hQ; sym => fsteps

/-! ## 4. `ExprEq` Primitives (`lk_int_eq`, `lk_substring_repair_pos`, `lk_substring_raw_eq`) -/

/-- Read-only view of a signed `LkMpz` (`mp_size`, `mp_d`, `limbs`) inside memory `m`. -/
@[expose] def lkSignedMpzAt (o : BitVec 64) (mpSize : BitVec 32) (limbs : List (BitVec 64))
    (m : Mem 64) : Prop :=
  mpSize.toInt.natAbs = limbs.length ∧ limbs.length < 2 ^ 31 ∧
  ∃ (mpD : BitVec 64) (F : Mem 64 → Prop),
    (cell (t := i32) (o + 12#64) mpSize ⋆ cell64 (o + 16#64) mpD ⋆ array64 mpD limbs ⋆ F) m

@[expose] def lkIntEqSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    if a = b then Q (1#32, ()) m
    else if isTaggedScalar a = true ∨ isTaggedScalar b = true then Q (0#32, ()) m
    else
      ∃ (sa sb : BitVec 32) (la lb : List (BitVec 64)),
        lkSignedMpzAt a sa la m ∧ lkSignedMpzAt b sb lb m ∧
        Q (if sa == sb && la == lb then 1#32 else 0#32, ()) m

private theorem array64_get_cell {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (hm : (array64 base xs ⋆ F) m) :
    ∃ R : Mem 64 → Prop, (cell64 (base + BitVec.ofNat 64 i * 8#64) xs[i] ⋆ R) m := by
  have hcat : xs = xs.take i ++ xs[i] :: xs.drop (i + 1) := by
    have h1 := (List.take_append_drop i xs).symm
    rw [List.drop_eq_getElem_cons hi] at h1; exact h1
  have hm1 : (array64 base (xs.take i ++ xs[i] :: xs.drop (i + 1)) ⋆ F) m := hcat ▸ hm
  rw [array64_append, List.length_take_of_le (by omega), array64] at hm1
  have hoff : BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 i * 8#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm 8 i]
    simp [Nat.mul_mod]
  rw [hoff] at hm1
  refine ⟨array64 base (xs.take i) ⋆
    array64 (base + BitVec.ofNat 64 i * 8#64 + 8#64) (xs.drop (i + 1)) ⋆ F, ?_⟩
  sep_ac hm1

private theorem i32_abs_toNat (sz : BitVec 32) (hlim : sz.toInt.natAbs < 2 ^ 31) :
    ((if sz.slt 0#32 then -(sz.signExtend 64) else sz.setWidth 64)).toNat = sz.toInt.natAbs := by
  by_cases hneg : sz.toInt < 0
  · have hslt : sz.slt 0#32 = true := by
      unfold BitVec.slt; change decide (sz.toInt < 0) = true; exact decide_eq_true hneg
    rw [ite_eq_left hslt]
    have hse : (sz.signExtend 64).toInt = sz.toInt := by
      rw [BitVec.toInt_signExtend, show min 64 32 = 32 from rfl]
      exact Int.bmod_eq_of_le (by have := sz.le_toInt; omega) (by have := sz.toInt_lt; omega)
    have hneg_se : (-(sz.signExtend 64)).toInt = -sz.toInt := by
      rw [BitVec.toInt_neg_of_ne_intMin (by
        intro hmin; have hti := congrArg BitVec.toInt hmin
        rw [hse] at hti; change sz.toInt = -(2 ^ 63 : Int) at hti; omega), hse]
    have hpos : 0 ≤ (-(sz.signExtend 64)).toInt := by omega
    have hmsb : (-(sz.signExtend 64)).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]
      by_cases hm : 2 * (-(sz.signExtend 64)).toNat < 2 ^ 64
      · exact hm
      · exfalso; rw [BitVec.toInt_eq_toNat_cond, ite_eq_right hm] at hpos; omega
    have hnat : ((-(sz.signExtend 64)).toNat : Int) = (-(sz.signExtend 64)).toInt := by
      rw [BitVec.toInt_eq_toNat_of_msb hmsb]
    omega
  · have hslt : sz.slt 0#32 = false := by
      unfold BitVec.slt; change decide (sz.toInt < 0) = false; exact decide_eq_false hneg
    rw [ite_eq_right (by rw [hslt]; decide)]
    have htn := ProofsNameLevel.bv32_setWidth64_toNat sz
    have hmsb : sz.msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]
      by_cases hm : 2 * sz.toNat < 2 ^ 32
      · exact hm
      · exfalso; rw [BitVec.toInt_eq_toNat_cond, ite_eq_right hm] at hneg; omega
    have hnat : (sz.toNat : Int) = sz.toInt := by rw [BitVec.toInt_eq_toNat_of_msb hmsb]
    omega

theorem lk_int_eq_wp (Γ : Env) :
    ∀ xs m Q X, lkIntEqSpec xs m Q X → Func.wp Γ lk_int_eq.body xs m Q X := by
  dsimp [lk_int_eq]; rintro ⟨a, b, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_int_eq_body; dsimp only [lkIntEqSpec] at hspec
  by_cases hab : a = b
  · rw [ite_eq_left hab] at hspec; subst hab; sym => fsteps
  · rw [ite_eq_right hab] at hspec
    by_cases hsc : isTaggedScalar a = true ∨ isTaggedScalar b = true
    · rw [ite_eq_left hsc] at hspec
      rcases hsc with hsa | hsb
      · have ha1 := (isTaggedScalar_iff_and1_ne a).mp hsa; sym => fsteps
      · have hb1 := (isTaggedScalar_iff_and1_ne b).mp hsb
        by_cases hsa : isTaggedScalar a = true
        · have ha1 := (isTaggedScalar_iff_and1_ne a).mp hsa; sym => fsteps
        · have ha0 := (isTaggedScalar_false_iff_and1_eq a).mp (Bool.eq_false_iff.mpr hsa)
          sym => fsteps
    · rw [ite_eq_right hsc] at hspec
      have ⟨hsa, hsb⟩ := not_or.mp hsc
      have ha0 := (isTaggedScalar_false_iff_and1_eq a).mp (Bool.eq_false_iff.mpr hsa)
      have hb0 := (isTaggedScalar_false_iff_and1_eq b).mp (Bool.eq_false_iff.mpr hsb)
      rcases hspec with ⟨sa, sb, la, lb, ⟨hsa_l, hla_lt, mda, Fa, hma⟩,
        ⟨hsb_l, hlb_lt, mdb, Fb, hmb⟩, hQ⟩
      by_cases hsz : sa = sb
      · subst hsz
        have hlen : la.length = lb.length := hsa_l.symm.trans hsb_l
        let nBv : BitVec 64 := if sa.slt 0#32 then -(sa.signExtend 64) else sa.setWidth 64
        have hn_tn : nBv.toNat = la.length := by
          dsimp only [nBv]; rw [i32_abs_toNat sa (by omega), hsa_l]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
              (fun v m1 => v = nBv ∧ m = m1) ?_ ?_
            · rintro _J v _ ⟨hv, rfl⟩; subst hv
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_while_record (ts := [i64]) (α := BitVec 64)
                    (fun i => (i, ())) (fun i => la.length - i.toNat)
                    (fun i => i.toNat ≤ la.length ∧
                      ∀ k (hk1 : k < i.toNat) (hk2 : k < la.length),
                        la[k] = lb[k]'(by omega))
                    (fun _ => Eq m) emp
                    (fun _L hL => hL 0#64 m ⟨Nat.zero_le _, fun _ hk _ => by simp at hk⟩
                      (by rw [sep_emp]))
                    fun _L i m2 ⟨hi_le, hpre⟩ hm2 ih => ?_
                  rw [sep_emp] at hm2; subst hm2
                  dsimp only [Blocks.get] at hi_le hpre ⊢
                  by_cases hilt : i.toNat < la.length
                  · have hult : i.ult nBv = true := by unfold BitVec.ult; rw [hn_tn]; simp [hilt]
                    have hiBv : BitVec.ofNat 64 i.toNat = i :=
                      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt])
                    obtain ⟨Ra, hca⟩ := array64_get_cell hilt
                      (F := cell (t := i32) (a + 12#64) sa ⋆ cell64 (a + 16#64) mda ⋆ Fa)
                      (sep_cast hma (by ac_rfl))
                    obtain ⟨Rb, hcb⟩ := array64_get_cell (by omega : i.toNat < lb.length)
                      (F := cell (t := i32) (b + 12#64) sa ⋆ cell64 (b + 16#64) mdb ⋆ Fb)
                      (sep_cast hmb (by ac_rfl))
                    rw [hiBv] at hca hcb
                    generalize hxa : la[i.toNat] = xa at hca
                    generalize hxb : lb[i.toNat] = xb at hcb
                    by_cases hleq : xa = xb
                    · have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      have hih : _L (i + 1#64, ()) m :=
                        ih (i + 1#64) m (by rw [hi1]; omega)
                          ⟨by rw [hi1]; omega, fun k hk1 hk2 => by
                            rw [hi1] at hk1
                            by_cases hki : k = i.toNat
                            · subst hki; rw [hxa, hxb, hleq]
                            · exact hpre k (by omega) hk2⟩
                          (by rw [sep_emp])
                      clear ih
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_load_cell (by decide) hca ?_
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_load_cell (by decide) hcb ?_
                              sym => fsteps
                    · have hne : la ≠ lb := fun he => by
                        subst he; exact hleq (hxa.symm.trans hxb)
                      rw [show (sa == sa && la == lb) = false by simp [beq_false_of_ne hne]] at hQ
                      clear ih
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_load_cell (by decide) hca ?_
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_load_cell (by decide) hcb ?_
                              sym => fsteps
                  · have hult : i.ult nBv = false := by unfold BitVec.ult; rw [hn_tn]; simp [hilt]
                    have hEq : la = lb := List.ext_getElem hlen (fun k hk1 _ =>
                      hpre k (by omega) hk1)
                    rw [show (sa == sa && la == lb) = true by simp [hEq]] at hQ
                    sym => fsteps
            · intro J hJ
              by_cases hneg : sa.toInt < 0
              · have hslt : sa.slt 0#32 = true := by
                  unfold BitVec.slt; change decide (sa.toInt < 0) = true; exact decide_eq_true hneg
                have hbv : -(sa.signExtend 64) = nBv := by simp [nBv, hslt]
                sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩
              · have hslt : sa.slt 0#32 = false := by
                  unfold BitVec.slt; change decide (sa.toInt < 0) = false
                  exact decide_eq_false hneg
                have hbv : sa.setWidth 64 = nBv := by simp [nBv, hslt]
                sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩
      · rw [show (sa == sb && la == lb) = false by simp [beq_false_of_ne hsz]] at hQ
        sym => fsteps

@[expose] def lkSubstringRepairPosSpec : Spec [i64, i64] [i64] :=
  fun (s, posNat, ()) m Q _ =>
    ∃ bs : List UInt8,
      lkStringMemAt s bs m ∧
      (isTaggedScalar posNat = false → Q (BitVec.ofNat 64 bs.length, ()) m) ∧
      (isTaggedScalar posNat = true →
        Q (BitVec.ofNat 64 (lkSubstringRepairPos bs (lkUnbox posNat).toNat), ()) m)

theorem lk_substring_repair_pos_wp (Γ : Env)
    (hSz : Γ.Has "lk_string_size" lkStringSizeSpec)
    (hAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec) :
    ∀ xs m Q X, lkSubstringRepairPosSpec xs m Q X →
      Func.wp Γ lk_substring_repair_pos.body xs m Q X := by
  dsimp [lk_substring_repair_pos]; rintro ⟨s, posNat, ⟨⟩⟩ m Q X ⟨bs, ⟨hl, F, hm⟩, hNs, hSc⟩
  unfold Func.wp lk_substring_repair_pos_body
  obtain ⟨hszPos, hblen⟩ := bv64_ofNat_sub1 hl
  have hbl_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
      refine ⟨BitVec.ofNat 64 (bs.length + 1), bytes (s + 32#64) bs ⋆ F,
        sep_cast hm (by ac_rfl), ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
            (fun v m1 => v = BitVec.ofNat 64 bs.length ∧ m = m1) ?_ ?_
          · rintro _J v _ ⟨hv, rfl⟩; subst hv
            by_cases hsc : isTaggedScalar posNat = true
            · have hand := (isTaggedScalar_iff_and1_ne posNat).mp hsc
              have hQ := hSc hsc
              unfold lkSubstringRepairPos lkUnbox at hQ
              by_cases hlt : (posNat >>> (1 : Nat)).toNat < bs.length
              · rw [ite_eq_left hlt] at hQ
                have hult : (posNat >>> (1 : BitVec 64)).ult (BitVec.ofNat 64 bs.length) =
                    true := by
                  unfold BitVec.ult; rw [hbl_tn]
                  change decide ((posNat >>> (1 : Nat)).toNat < bs.length) = true
                  exact decide_eq_true hlt
                have hpBv :
                    BitVec.ofNat 64 (posNat >>> (1 : Nat)).toNat = posNat >>> (1 : BitVec 64) :=
                  BitVec.eq_of_toNat_eq
                    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]; rfl)
                obtain ⟨R, hcb⟩ := bytes_get_cell hlt (by omega)
                  (F := cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ F)
                  (sep_cast hm (by ac_rfl))
                rw [hpBv] at hcb
                have hgetD :
                    bs.getD (posNat >>> (1 : Nat)).toNat 0 = bs[(posNat >>> (1 : Nat)).toNat] := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
                rw [hgetD] at hQ
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hAt; dsimp only [vals, Arg.val, lkStringByteAtSpec]
                    refine ⟨bs[(posNat >>> (1 : Nat)).toNat].toBitVec, R, hcb, ?_⟩
                    have hmask :
                        ((bs[(posNat >>> (1 : Nat)).toNat].toBitVec.setWidth 32 &&& 0xC0#32) !=
                          0x80#32) =
                        ((bs[(posNat >>> (1 : Nat)).toNat] &&& 0xC0) != 0x80) := by
                      have : ∀ x : UInt8,
                          ((x.toBitVec.setWidth 32 &&& 0xC0#32) != 0x80#32) =
                          ((x &&& 0xC0) != 0x80) := by decide
                      exact this _
                    by_cases hfirst : ((bs[(posNat >>> (1 : Nat)).toNat] &&& 0xC0) != 0x80) = true
                    · rw [ite_eq_left hfirst] at hQ
                      have hne :
                          (bs[(posNat >>> (1 : Nat)).toNat].toBitVec.setWidth 32 &&& 0xC0#32) ≠
                            0x80#32 := by
                        rw [← hmask] at hfirst; exact bne_iff_ne.mp hfirst
                      rw [hpBv] at hQ; clear hNs hSc; sym => fsteps
                    · rw [ite_eq_right hfirst] at hQ
                      have heq :
                          (bs[(posNat >>> (1 : Nat)).toNat].toBitVec.setWidth 32 &&& 0xC0#32) =
                            0x80#32 := by
                        rw [← hmask] at hfirst
                        exact bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hfirst)
                      clear hNs hSc; sym => fsteps
              · rw [ite_eq_right hlt] at hQ
                have hult : (posNat >>> (1 : BitVec 64)).ult (BitVec.ofNat 64 bs.length) =
                    false := by
                  unfold BitVec.ult; rw [hbl_tn]
                  change decide ((posNat >>> (1 : Nat)).toNat < bs.length) = false
                  exact decide_eq_false hlt
                clear hNs hSc; sym => fsteps
            · have hns : isTaggedScalar posNat = false := Bool.eq_false_iff.mpr hsc
              have hand0 := (isTaggedScalar_false_iff_and1_eq posNat).mp hns
              have hQ := hNs hns
              sym => fsteps; tactic => exact hQ
          · intro J hJ
            exact FC.Head.head_wp_cmp_ugt rfl rfl
              ⟨fun _ => FC.Head.head_wp_sub rfl rfl (hJ _ m ⟨hblen, rfl⟩),
               fun hf => absurd (hszPos.symm.trans hf) (by decide)⟩

/-- Read-only view of a `Substring.Raw` constructor `ctor(0, 3, 0)` with scalar positions in `m`. -/
@[expose] def lkSubstringRawAt (o : BitVec 64) (ss : LkSubstringRaw) (m : Mem 64) : Prop :=
  ∃ (sp bp ep : BitVec 64) (F : Mem 64 → Prop),
    (cell64 (o + 8#64) sp ⋆ cell64 (o + 16#64) bp ⋆ cell64 (o + 24#64) ep ⋆ F) m ∧
    lkStringMemAt sp ss.str m ∧
    isTaggedScalar bp = true ∧ (lkUnbox bp).toNat = ss.startPos ∧
    isTaggedScalar ep = true ∧ (lkUnbox ep).toNat = ss.stopPos

@[expose] def lkSubstringRawEqSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    if a = b then Q (1#32, ()) m
    else
      ∃ (sa sb : LkSubstringRaw),
        lkSubstringRawAt a sa m ∧ lkSubstringRawAt b sb m ∧
        Q (if sa.beq sb then 1#32 else 0#32, ()) m

private theorem repairPos_le (bs : List UInt8) (pos : Nat) :
    lkSubstringRepairPos bs pos ≤ bs.length := by
  unfold lkSubstringRepairPos; split <;> (try split) <;> omega

private theorem slice_length_eq (ss : LkSubstringRaw) :
    ss.slice.length =
      lkSubstringRepairPos ss.str ss.stopPos - lkSubstringRepairPos ss.str ss.startPos := by
  unfold LkSubstringRaw.slice
  have hb := repairPos_le ss.str ss.startPos
  have he := repairPos_le ss.str ss.stopPos
  simp only [List.length_take, List.length_drop]; omega

private theorem slice_getElem_eq (ss : LkSubstringRaw) {k : Nat}
    (hk : k < lkSubstringRepairPos ss.str ss.stopPos - lkSubstringRepairPos ss.str ss.startPos) :
    ss.slice[k]'(by rw [slice_length_eq]; exact hk) =
      ss.str[lkSubstringRepairPos ss.str ss.startPos + k]'(by
        have he := repairPos_le ss.str ss.stopPos; omega) := by
  unfold LkSubstringRaw.slice
  simp only [List.getElem_take, List.getElem_drop]

theorem lk_substring_raw_eq_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hRep : Γ.Has "lk_substring_repair_pos" lkSubstringRepairPosSpec)
    (hAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec) :
    ∀ xs m Q X, lkSubstringRawEqSpec xs m Q X → Func.wp Γ lk_substring_raw_eq.body xs m Q X := by
  dsimp [lk_substring_raw_eq]; rintro ⟨a, b, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_substring_raw_eq_body; dsimp only [lkSubstringRawEqSpec] at hspec
  by_cases hab : a = b
  · rw [ite_eq_left hab] at hspec; subst hab; sym => fsteps
  · rw [ite_eq_right hab] at hspec
    rcases hspec with ⟨sa, sb,
      ⟨spa, bpa, epa, Fa, hma, hSa, hsbpa, hba, hsepa, hea⟩,
      ⟨spb, bpb, epb, Fb, hmb, hSb, hsbpb, hbb, hsepb, heb⟩, hQ⟩
    generalize hbaDef : lkSubstringRepairPos sa.str sa.startPos = baN
    generalize heaDef : lkSubstringRepairPos sa.str sa.stopPos = eaN
    generalize hbbDef : lkSubstringRepairPos sb.str sb.startPos = bbN
    generalize hebDef : lkSubstringRepairPos sb.str sb.stopPos = ebN
    have hba_le : baN ≤ sa.str.length := hbaDef ▸ repairPos_le sa.str sa.startPos
    have hea_le : eaN ≤ sa.str.length := heaDef ▸ repairPos_le sa.str sa.stopPos
    have hbb_le : bbN ≤ sb.str.length := hbbDef ▸ repairPos_le sb.str sb.startPos
    have heb_le : ebN ≤ sb.str.length := hebDef ▸ repairPos_le sb.str sb.stopPos
    have hla_lt : sa.str.length < 2 ^ 64 := by have := hSa.1; omega
    have hlb_lt : sb.str.length < 2 ^ 64 := by have := hSb.1; omega
    have hba_bv : (BitVec.ofNat 64 baN).toNat = baN := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hea_bv : (BitVec.ofNat 64 eaN).toNat = eaN := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hbb_bv : (BitVec.ofNat 64 bbN).toNat = bbN := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have heb_bv : (BitVec.ofNat 64 ebN).toNat = ebN := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have ha0 : ∀ o : BitVec 64, o + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = o + 8#64 :=
      fun o => by change o + 8#64 + 0#64 = o + 8#64; rw [BitVec.add_zero]
    have ha1 : ∀ o : BitVec 64, o + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = o + 16#64 :=
      fun o => by rw [BitVec.add_assoc]; rfl
    have ha2 : ∀ o : BitVec 64, o + 8#64 + ((2 : BitVec 32).setWidth 64 <<< 3) = o + 24#64 :=
      fun o => by rw [BitVec.add_assoc]; rfl
    have hma0 : (cell64 (a + 8#64) spa ⋆
        (cell64 (a + 16#64) bpa ⋆ cell64 (a + 24#64) epa ⋆ Fa)) m := by framecalc using hma
    have hma1 : (cell64 (a + 16#64) bpa ⋆
        (cell64 (a + 8#64) spa ⋆ cell64 (a + 24#64) epa ⋆ Fa)) m := by framecalc using hma
    have hma2 : (cell64 (a + 24#64) epa ⋆
        (cell64 (a + 8#64) spa ⋆ cell64 (a + 16#64) bpa ⋆ Fa)) m := by framecalc using hma
    have hmb0 : (cell64 (b + 8#64) spb ⋆
        (cell64 (b + 16#64) bpb ⋆ cell64 (b + 24#64) epb ⋆ Fb)) m := by framecalc using hmb
    have hmb1 : (cell64 (b + 16#64) bpb ⋆
        (cell64 (b + 8#64) spb ⋆ cell64 (b + 24#64) epb ⋆ Fb)) m := by framecalc using hmb
    have hmb2 : (cell64 (b + 24#64) epb ⋆
        (cell64 (b + 8#64) spb ⋆ cell64 (b + 16#64) bpb ⋆ Fb)) m := by framecalc using hmb
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨spa, cell64 (a + 16#64) bpa ⋆ cell64 (a + 24#64) epa ⋆ Fa,
          by rw [ha0]; exact hma0, ?_⟩
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨bpa, cell64 (a + 8#64) spa ⋆ cell64 (a + 24#64) epa ⋆ Fa,
          by rw [ha1]; exact hma1, ?_⟩
        apply wp_call_of_spec; apply hRep; dsimp only [vals, Arg.val, lkSubstringRepairPosSpec]
        refine ⟨sa.str, hSa, fun hf => False.elim (by rw [hsbpa] at hf; cases hf), fun _ => ?_⟩
        rw [hba, hbaDef]
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨epa, cell64 (a + 8#64) spa ⋆ cell64 (a + 16#64) bpa ⋆ Fa,
          by rw [ha2]; exact hma2, ?_⟩
        apply wp_call_of_spec; apply hRep; dsimp only [vals, Arg.val, lkSubstringRepairPosSpec]
        refine ⟨sa.str, hSa, fun hf => False.elim (by rw [hsepa] at hf; cases hf), fun _ => ?_⟩
        rw [hea, heaDef]
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨spb, cell64 (b + 16#64) bpb ⋆ cell64 (b + 24#64) epb ⋆ Fb,
          by rw [ha0]; exact hmb0, ?_⟩
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨bpb, cell64 (b + 8#64) spb ⋆ cell64 (b + 24#64) epb ⋆ Fb,
          by rw [ha1]; exact hmb1, ?_⟩
        apply wp_call_of_spec; apply hRep; dsimp only [vals, Arg.val, lkSubstringRepairPosSpec]
        refine ⟨sb.str, hSb, fun hf => False.elim (by rw [hsbpb] at hf; cases hf), fun _ => ?_⟩
        rw [hbb, hbbDef]
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨epb, cell64 (b + 8#64) spb ⋆ cell64 (b + 16#64) bpb ⋆ Fb,
          by rw [ha2]; exact hmb2, ?_⟩
        apply wp_call_of_spec; apply hRep; dsimp only [vals, Arg.val, lkSubstringRepairPosSpec]
        refine ⟨sb.str, hSb, fun hf => False.elim (by rw [hsepb] at hf; cases hf), fun _ => ?_⟩
        rw [heb, hebDef]
        refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
          (fun v m1 => v = BitVec.ofNat 64 (eaN - baN) ∧ m = m1) ?_ ?_
        · rintro _J1 v1 _ ⟨hv1, rfl⟩
          refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
            (fun v m2 => v = BitVec.ofNat 64 (ebN - bbN) ∧ m = m2) ?_ ?_
          · rintro _J2 v2 _ ⟨hv2, rfl⟩
            by_cases hlen : eaN - baN = ebN - bbN
            · have hbvEq : v1 = v2 := by rw [hv1, hv2, hlen]
              have hlen_tn : v1.toNat = eaN - baN := by
                rw [hv1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              obtain ⟨_, Fsa, hmsa⟩ := hSa
              obtain ⟨_, Fsb, hmsb⟩ := hSb
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_while_record (ts := [i64]) (α := BitVec 64)
                    (fun i => (i, ())) (fun i => (eaN - baN) - i.toNat)
                    (fun i => i.toNat ≤ eaN - baN ∧
                      ∀ k (hk1 : k < i.toNat) (hk2 : k < eaN - baN),
                        sa.str[baN + k]'(by omega) = sb.str[bbN + k]'(by omega))
                    (fun _ => Eq m) emp
                    (fun _L hL => hL 0#64 m
                      ⟨Nat.zero_le _, fun _ hk _ => by simp at hk⟩ (by rw [sep_emp]))
                    fun _L i m3 ⟨hi_le, hpre⟩ hm3 ih => ?_
                  rw [sep_emp] at hm3; subst hm3
                  dsimp only [Blocks.get] at hi_le hpre ⊢
                  by_cases hilt : i.toNat < eaN - baN
                  · have hult : i.ult v1 = true := by
                      unfold BitVec.ult; rw [hlen_tn]; simp [hilt]
                    have hba_i :
                        BitVec.ofNat 64 baN + i = BitVec.ofNat 64 (baN + i.toNat) := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_add, hba_bv, BitVec.toNat_ofNat]
                    have hbb_i :
                        BitVec.ofNat 64 bbN + i = BitVec.ofNat 64 (bbN + i.toNat) := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_add, hbb_bv, BitVec.toNat_ofNat]
                    obtain ⟨Ra, hca⟩ := bytes_get_cell (bs := sa.str)
                      (i := baN + i.toNat) (by omega) (by omega)
                      (F := cell64 (spa + 8#64) (BitVec.ofNat 64 (sa.str.length + 1)) ⋆ Fsa)
                      (sep_cast hmsa (by ac_rfl))
                    obtain ⟨Rb, hcb⟩ := bytes_get_cell (bs := sb.str)
                      (i := bbN + i.toNat) (by omega) (by omega)
                      (F := cell64 (spb + 8#64) (BitVec.ofNat 64 (sb.str.length + 1)) ⋆ Fsb)
                      (sep_cast hmsb (by ac_rfl))
                    rw [← hba_i] at hca; rw [← hbb_i] at hcb
                    generalize hxa : sa.str[baN + i.toNat]'(by omega) = xa at hca
                    generalize hxb : sb.str[bbN + i.toNat]'(by omega) = xb at hcb
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hAt
                        dsimp only [vals, Arg.val, lkStringByteAtSpec]
                        refine ⟨xa.toBitVec, Ra, hca, ?_⟩
                        exact FC.Head.head_wp_add rfl rfl (by
                          apply wp_call_of_spec; apply hAt
                          dsimp only [vals, Arg.val, lkStringByteAtSpec]
                          refine ⟨xb.toBitVec, Rb, hcb, ?_⟩
                          by_cases hbeq : xa = xb
                          · have h32 := (u8_setWidth32_eq_iff xa xb).mpr hbeq
                            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                              rw [BitVec.toNat_add,
                                show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            have hih : _L (i + 1#64, ()) m :=
                              ih (i + 1#64) m (by rw [hi1]; omega)
                                ⟨by rw [hi1]; omega, fun k hk1 hk2 => by
                                  rw [hi1] at hk1
                                  by_cases hki : k = i.toNat
                                  · subst hki; rw [hxa, hxb, hbeq]
                                  · exact hpre k (by omega) hk2⟩
                                (by rw [sep_emp])
                            clear ih; sym => fsteps
                          · have h32 : xa.toBitVec.setWidth 32 ≠ xb.toBitVec.setWidth 32 :=
                              fun he => hbeq ((u8_setWidth32_eq_iff xa xb).mp he)
                            have hne : sa.slice ≠ sb.slice := fun he => by
                              have hlenA : sa.slice.length = eaN - baN := by
                                rw [slice_length_eq, hbaDef, heaDef]
                              have hlenB : sb.slice.length = ebN - bbN := by
                                rw [slice_length_eq, hbbDef, hebDef]
                              have hg : sa.slice[i.toNat]'(by omega) =
                                  sb.slice[i.toNat]'(by omega) := by congr 1
                              have hga := slice_getElem_eq sa (k := i.toNat)
                                (by rw [hbaDef, heaDef]; exact hilt)
                              have hgb := slice_getElem_eq sb (k := i.toNat)
                                (by rw [hbbDef, hebDef]; omega)
                              simp only [hbaDef, hbbDef] at hga hgb
                              rw [hga, hgb, hxa, hxb] at hg
                              exact hbeq hg
                            have hbf : sa.beq sb = false := by
                              unfold LkSubstringRaw.beq; exact beq_false_of_ne hne
                            rw [hbf] at hQ; clear ih; sym => fsteps)
                  · have hult : i.ult v1 = false := by
                      unfold BitVec.ult; rw [hlen_tn]; simp [hilt]
                    have hEq : sa.slice = sb.slice := by
                      have hlenA : sa.slice.length = eaN - baN := by
                        rw [slice_length_eq, hbaDef, heaDef]
                      have hlenB : sb.slice.length = ebN - bbN := by
                        rw [slice_length_eq, hbbDef, hebDef]
                      apply List.ext_getElem
                      · omega
                      · intro k hk1 hk2
                        have hga := slice_getElem_eq sa (k := k) (by rw [hbaDef, heaDef]; omega)
                        have hgb := slice_getElem_eq sb (k := k) (by rw [hbbDef, hebDef]; omega)
                        simp only [hbaDef, hbbDef] at hga hgb
                        rw [hga, hgb]; exact hpre k (by omega) (by omega)
                    have hbt : sa.beq sb = true := by
                      unfold LkSubstringRaw.beq; simp [hEq]
                    rw [hbt] at hQ; clear ih; sym => fsteps
            · have hbvNe : v1 ≠ v2 := fun he => by
                rw [hv1, hv2] at he
                have := congrArg BitVec.toNat he
                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
                omega
              have hne : sa.slice ≠ sb.slice := fun he => by
                have := congrArg List.length he
                rw [slice_length_eq, slice_length_eq, hbaDef, heaDef, hbbDef, hebDef] at this
                exact hlen this
              have hbf : sa.beq sb = false := by
                unfold LkSubstringRaw.beq; exact beq_false_of_ne hne
              rw [hbf] at hQ; sym => fsteps
          · intro J2 hJ2
            by_cases hgt : bbN < ebN
            · have hult : (BitVec.ofNat 64 bbN).ult (BitVec.ofNat 64 ebN) = true := by
                unfold BitVec.ult; rw [hbb_bv, heb_bv]; simp [hgt]
              have hsub : BitVec.ofNat 64 ebN - BitVec.ofNat 64 bbN =
                  BitVec.ofNat 64 (ebN - bbN) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hbb_bv, heb_bv]; omega),
                  hbb_bv, heb_bv, BitVec.toNat_ofNat]
                exact (Nat.mod_eq_of_lt (by omega)).symm
              exact FC.Head.head_wp_cmp_ugt rfl rfl
                ⟨fun _ => FC.Head.head_wp_sub rfl rfl (hJ2 _ m ⟨hsub, rfl⟩),
                 fun hf => absurd (hult.symm.trans hf) (by decide)⟩
            · have hult : (BitVec.ofNat 64 bbN).ult (BitVec.ofNat 64 ebN) = false := by
                unfold BitVec.ult; rw [hbb_bv, heb_bv]; simp [hgt]
              have hz : (0#64 : BitVec 64) = BitVec.ofNat 64 (ebN - bbN) := by
                rw [show ebN - bbN = 0 by omega]
              exact FC.Head.head_wp_cmp_ugt rfl rfl
                ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                 fun _ => hJ2 _ m ⟨hz, rfl⟩⟩
        · intro J1 hJ1
          by_cases hgt : baN < eaN
          · have hult : (BitVec.ofNat 64 baN).ult (BitVec.ofNat 64 eaN) = true := by
              unfold BitVec.ult; rw [hba_bv, hea_bv]; simp [hgt]
            have hsub : BitVec.ofNat 64 eaN - BitVec.ofNat 64 baN =
                BitVec.ofNat 64 (eaN - baN) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hba_bv, hea_bv]; omega),
                hba_bv, hea_bv, BitVec.toNat_ofNat]
              exact (Nat.mod_eq_of_lt (by omega)).symm
            exact FC.Head.head_wp_cmp_ugt rfl rfl
              ⟨fun _ => FC.Head.head_wp_sub rfl rfl (hJ1 _ m ⟨hsub, rfl⟩),
               fun hf => absurd (hult.symm.trans hf) (by decide)⟩
          · have hult : (BitVec.ofNat 64 baN).ult (BitVec.ofNat 64 eaN) = false := by
              unfold BitVec.ult; rw [hba_bv, hea_bv]; simp [hgt]
            have hz : (0#64 : BitVec 64) = BitVec.ofNat 64 (eaN - baN) := by
              rw [show eaN - baN = 0 by omega]
            exact FC.Head.head_wp_cmp_ugt rfl rfl
              ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
               fun _ => hJ1 _ m ⟨hz, rfl⟩⟩

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
