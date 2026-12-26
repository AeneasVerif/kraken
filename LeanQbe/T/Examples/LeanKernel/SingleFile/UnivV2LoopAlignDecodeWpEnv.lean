/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `Env/Decl` Ctor & Linear Finisher WPs on `(lkDecodeModelV2NoMdGeom G)`
(`UnivV2LoopAlignDecodeWpEnv`)

Architecture-free (`0` ISA imports, `set_option framecalc.check true`, `XPost := False`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`, `#assert_std3` on 100% of
public declarations) verification of ALL `22` `Env/Decl.lean` constructors
and finishers called by `SingleFile/Decode.lean` directly on their compiled C0 `.body`s over
`(lkDecodeModelV2NoMdGeom G)`:
- Declaration constructors (base `lk_sf_decode_file`): `lk_cval_mk`, `lk_ax_val_mk`,
  `lk_defn_val_mk`, `lk_thm_val_mk`, `lk_ctor_decl_mk`, `lk_indtype_mk`, `lk_decl_mk_wrap`,
  `lk_decl_mk_{ax,defn,thm}`, `lk_decl_mk_induct`.
- Mode-V `ConstantInfo` constructors & linear finishers (`lk_sf_dec_pin_one`):
  `lk_quot_val_mk`, `lk_induct_val_mk` (linear `LkInductValPartialLive`),
  `lk_induct_val_finish` (linear consume → `.inductVal`),
  `lk_ctor_val_mk` (linear `LkCtorValPartialLive`),
  `lk_ctor_val_set_unsafe` (linear consume → `.ctorVal`),
  `lk_cinfo_mk_tag`, `lk_cinfo_mk_{defn,thm,quot,induct,ctor}`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpEnv

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpDec
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDecodeWpEnv leaked arch imports: {arch.toList}"

/-! ## 1. Pure Layout & Scalar-Byte Helpers -/

private theorem bv_add_assoc_eq (o a b c : BitVec 64) (h : a + b = c) :
    o + a + b = o + c := by rw [BitVec.add_assoc, h]

private theorem ctor_slot_addr (p : BitVec 64) (i : BitVec 32) (off : BitVec 64)
    (h : 8#64 + (i.setWidth 64 <<< 3) = off) :
    p + 8#64 + (i.setWidth 64 <<< 3) = p + off := by rw [BitVec.add_assoc, h]

private theorem ctor_u8_addr (p : BitVec 64) (off : BitVec 32) (tot : BitVec 64)
    (h : 8#64 + off.setWidth 64 = tot) :
    p + 8#64 + off.setWidth 64 = p + tot := by rw [BitVec.add_assoc, h]

private theorem region_split_byte {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hpos : 1 ≤ n) (hfit : n ≤ 2 ^ 64) (hm : (region p n ⋆ F) m) :
    ∃ old : BitVec 8, (cell (t := i8) p old ⋆ region (p + 1#64) (n - 1) ⋆ F) m := by
  rw [(region_merge_eq (a := p) (n1 := 1) (n2 := n - 1) (n := n) (by omega) hfit).symm] at hm
  obtain ⟨old, h1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx)
    (by framecalc using hm : (region p 1 ⋆ (region (p + 1#64) (n - 1) ⋆ F)) m))
  have h1' : (cell (t := i8) p old ⋆ (region (p + 1#64) (n - 1) ⋆ F)) m :=
    sep_mono (fun _ h => h) h1
  exact ⟨old, by framecalc using h1'⟩

private theorem den_mono {H H' : LkHeapMap} {raw : RawMap} {p : BitVec 64} {v : LkDecVal}
    (hmono : H ⊆_heap H') (h : lkDecodeDenNz (H, raw) p v) : lkDecodeDen (H', raw) p v :=
  (lkDecodeDenNz_mono (st' := (H', raw)) hmono h).2

private theorem finish_alloc_ctor {G : List RegionEntry →
    Prop} {rt p : BitVec 64} {H H' : LkHeapMap} {raw : RawMap}
    {rest : Bag} {outV : LkDecVal} {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [i64]}
    (hok : ∀ (res : BitVec 64) (st' : DecodeSt) (m'' : Mem 64),
      res ≠ 0#64 → (lkDecodeModelV2NoMdGeom G).PreservesRoots (H, raw) st' rest →
      (lkDecodeModelV2NoMdGeom G).den st' res outV →
      ((lkDecodeModelV2NoMdGeom G).inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m'' → Q (res,
        ()) m'')
    (hp_ne : p ≠ 0#64) (hmono : H ⊆_heap H')
    (hden : lkDecodeDenNz (H', raw) p outV)
    (hinv : (lkV2NoMdGeomInv G rt (H', raw) (bagAdd (bagSingle p) rest) ⋆ R) m') :
    Q (p, ()) m' :=
  hok p (H', raw) m' hp_ne ⟨fun _ _ _ h => lkDecodeDenNz_mono hmono h, fun _ _ _ h => h⟩
    hden hinv

private theorem array64_u2 (p a0 a1 : BitVec 64) :
    array64 (p + 8#64) [a0, a1] = (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1) := by
  simp only [array64, sep_emp, bv_add_assoc_eq p 8#64 8 16#64 (by decide)]

private theorem array64_u3 (p a0 a1 a2 : BitVec 64) :
    array64 (p + 8#64) [a0, a1, a2] =
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆ cell64 (p + 24#64) a2) := by
  simp only [array64, sep_emp, bv_add_assoc_eq p 8#64 8 16#64 (by decide),
    bv_add_assoc_eq p 16#64 8 24#64 (by decide)]; ac_rfl

private theorem array64_u4 (p a0 a1 a2 a3 : BitVec 64) :
    array64 (p + 8#64) [a0, a1, a2, a3] =
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆ cell64 (p + 24#64) a2 ⋆
       cell64 (p + 32#64) a3) := by
  simp only [array64, sep_emp, bv_add_assoc_eq p 8#64 8 16#64 (by decide),
    bv_add_assoc_eq p 16#64 8 24#64 (by decide), bv_add_assoc_eq p 24#64 8 32#64 (by decide)]
  ac_rfl

private theorem array64_u5 (p a0 a1 a2 a3 a4 : BitVec 64) :
    array64 (p + 8#64) [a0, a1, a2, a3, a4] =
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆ cell64 (p + 24#64) a2 ⋆
       cell64 (p + 32#64) a3 ⋆ cell64 (p + 40#64) a4) := by
  simp only [array64, sep_emp, bv_add_assoc_eq p 8#64 8 16#64 (by decide),
    bv_add_assoc_eq p 16#64 8 24#64 (by decide), bv_add_assoc_eq p 24#64 8 32#64 (by decide),
    bv_add_assoc_eq p 32#64 8 40#64 (by decide)]; ac_rfl

private theorem array64_u6 (p a0 a1 a2 a3 a4 a5 : BitVec 64) :
    array64 (p + 8#64) [a0, a1, a2, a3, a4, a5] =
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆ cell64 (p + 24#64) a2 ⋆
       cell64 (p + 32#64) a3 ⋆ cell64 (p + 40#64) a4 ⋆ cell64 (p + 48#64) a5) := by
  simp only [array64, sep_emp, bv_add_assoc_eq p 8#64 8 16#64 (by decide),
    bv_add_assoc_eq p 16#64 8 24#64 (by decide), bv_add_assoc_eq p 24#64 8 32#64 (by decide),
    bv_add_assoc_eq p 32#64 8 40#64 (by decide), bv_add_assoc_eq p 40#64 8 48#64 (by decide)]
  ac_rfl

private theorem bytes_u5_zero (p : BitVec 64) :
    bytes (p + 32#64) [0, 0, 0, 0, 0] =
      (cell (t := i8) (p + 32#64) 0#8 ⋆ cell (t := i8) (p + 33#64) 0#8 ⋆
       cell (t := i8) (p + 34#64) 0#8 ⋆ cell (t := i8) (p + 35#64) 0#8 ⋆
       cell (t := i8) (p + 36#64) 0#8) := by
  have h := array_i8_eq_bytes (p + 32#64) [0#8, 0#8, 0#8, 0#8, 0#8] (by decide)
  change array (t := i8) (p + 32#64) [0#8, 0#8, 0#8, 0#8, 0#8] =
    bytes (p + 32#64) [0, 0, 0, 0, 0] at h
  rw [← h]; simp only [array, sep_emp, show BitVec.ofNat 64 i8.bytes = 1#64 from rfl,
    bv_add_assoc_eq p 32#64 1#64 33#64 (by decide), bv_add_assoc_eq p 33#64 1#64 34#64 (by decide),
    bv_add_assoc_eq p 34#64 1#64 35#64 (by decide), bv_add_assoc_eq p 35#64 1#64 36#64 (by decide)]
  ac_rfl

private theorem bytes_u7_zero (p : BitVec 64) :
    bytes (p + 56#64) [0, 0, 0, 0, 0, 0, 0] =
      (cell (t := i8) (p + 56#64) 0#8 ⋆ cell (t := i8) (p + 57#64) 0#8 ⋆
       cell (t := i8) (p + 58#64) 0#8 ⋆ cell (t := i8) (p + 59#64) 0#8 ⋆
       cell (t := i8) (p + 60#64) 0#8 ⋆ cell (t := i8) (p + 61#64) 0#8 ⋆
       cell (t := i8) (p + 62#64) 0#8) := by
  have h := array_i8_eq_bytes (p + 56#64) [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] (by decide)
  change array (t := i8) (p + 56#64) [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] =
    bytes (p + 56#64) [0, 0, 0, 0, 0, 0, 0] at h
  rw [← h]; simp only [array, sep_emp, show BitVec.ofNat 64 i8.bytes = 1#64 from rfl,
    bv_add_assoc_eq p 56#64 1#64 57#64 (by decide), bv_add_assoc_eq p 57#64 1#64 58#64 (by decide),
    bv_add_assoc_eq p 58#64 1#64 59#64 (by decide), bv_add_assoc_eq p 59#64 1#64 60#64 (by decide),
    bv_add_assoc_eq p 60#64 1#64 61#64 (by decide), bv_add_assoc_eq p 61#64 1#64 62#64 (by decide)]
  ac_rfl

private theorem safety_clamp_u8 (s : BitVec 32) :
    (univDecSafetyClamp s.toNat).toU8.toNat.toUInt8 =
      UInt8.ofBitVec (if s.toNat ≤ 2 then s.setWidth 8 else 0#8) := by
  by_cases h0 : s.toNat = 0
  · have : s = 0#32 := BitVec.eq_of_toNat_eq h0; subst this; rfl
  · by_cases h1 : s.toNat = 1
    · have : s = 1#32 := BitVec.eq_of_toNat_eq h1; subst this; rfl
    · by_cases h2 : s.toNat = 2
      · have : s = 2#32 := BitVec.eq_of_toNat_eq h2; subst this; rfl
      · have hgt : ¬ s.toNat ≤ 2 := by omega
        rw [ite_eq_right hgt]
        cases hn : s.toNat with
        | zero => omega
        | succ k =>
          cases k with
          | zero => omega
          | succ k2 =>
            cases k2 with
            | zero => omega
            | succ _ => rfl

private theorem quotKind_clamp_u8 (k : BitVec 32) :
    (univDecQuotKindClamp k.toNat).toU8.toNat.toUInt8 =
      UInt8.ofBitVec (if k.toNat ≤ 3 then k.setWidth 8 else 0#8) := by
  by_cases h0 : k.toNat = 0
  · have : k = 0#32 := BitVec.eq_of_toNat_eq h0; subst this; rfl
  · by_cases h1 : k.toNat = 1
    · have : k = 1#32 := BitVec.eq_of_toNat_eq h1; subst this; rfl
    · by_cases h2 : k.toNat = 2
      · have : k = 2#32 := BitVec.eq_of_toNat_eq h2; subst this; rfl
      · by_cases h3 : k.toNat = 3
        · have : k = 3#32 := BitVec.eq_of_toNat_eq h3; subst this; rfl
        · have hgt : ¬ k.toNat ≤ 3 := by omega
          rw [ite_eq_right hgt]
          cases hn : k.toNat with
          | zero => omega
          | succ m1 =>
            cases m1 with
            | zero => omega
            | succ m2 =>
              cases m2 with
              | zero => omega
              | succ m3 =>
                cases m3 with
                | zero => omega
                | succ _ => rfl

private theorem bagOfPtrList_eq1 (a rest : Bag) (p : BitVec 64) (h : a = bagSingle p) :
    bagAdd (bagOfPtrList [p]) rest = bagAdd a rest := by
  subst h; simp only [bagOfPtrList, bagAdd_empty_right]

private theorem bagOfPtrList_eq2 (a b : BitVec 64) (rest : Bag) :
    bagAdd (bagOfPtrList [a, b]) rest = bagAdd (bagSingle a) (bagAdd (bagSingle b) rest) := by
  funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega

private theorem bagOfPtrList_eq3 (a b c : BitVec 64) (rest : Bag) :
    bagAdd (bagOfPtrList [a, b, c]) rest =
      bagAdd (bagSingle a) (bagAdd (bagSingle b) (bagAdd (bagSingle c) rest)) := by
  funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega

private theorem bagOfPtrList_eq4 (a b c d : BitVec 64) (rest : Bag) :
    bagAdd (bagOfPtrList [a, b, c, d]) rest =
      bagAdd (bagSingle a) (bagAdd (bagSingle b) (bagAdd (bagSingle c)
        (bagAdd (bagSingle d) rest))) := by
  funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega

private theorem bagOfPtrList_eq5 (a b c d e : BitVec 64) (rest : Bag) :
    bagAdd (bagOfPtrList [a, b, c, d, e]) rest =
      bagAdd (bagSingle a) (bagAdd (bagSingle b) (bagAdd (bagSingle c)
        (bagAdd (bagSingle d) (bagAdd (bagSingle e) rest)))) := by
  funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega

public section

/-! ## 2. Base Declaration Constructor WPs on `(lkDecodeModelV2NoMdGeom G)` (`11` Functions) -/

theorem lk_cval_mk_v2NoMd_wp {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X,
      lkCtor3ObjSpec (lkDecodeModelV2NoMdGeom G) (fun a b c out =>
        ∃ nm lps ty, a = .name nm ∧ b = .nameList lps ∧ c = .expr ty ∧
          out = .cval ⟨nm, lps, ty⟩) xs m Q X →
      Func.wp Γ lk_cval_mk.body xs m Q X := by
  dsimp [lk_cval_mk]; rintro ⟨rt, nm, lps, ty, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, _, R, ⟨nmM, lpsM, tyM, rfl, rfl, rfl, rfl⟩,
     hnm, hlps, hty, hm, hoom, hok⟩
  dsimp only [lkDecodeModelV2NoMdGeom] at hnm hlps hty hm
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩,
    hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnoMd : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  unfold Func.wp lk_cval_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have h0 : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at h0; framecalc using h0,
    fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, hGeom, hp_ne, hp_al, hp_ns, hal_le, _, _, _, _, hnone, hm1⟩
  · have hinv1 : (lkV2NoMdGeomInv G rt (H, raw) (bagAdd (bagSingle nm) (bagAdd (bagSingle lps)
        (bagAdd (bagSingle ty) rest))) ⋆ R) m1 :=
      lkV2NoMdGeomInv_pack w hGw hrl hnd hrc
        (by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1) hnoMd
    sym => fsteps_nogrp; ftactic => exact lkDecObjNoMd_3_wp hDec hinv1 hoom
  · let rm' : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
    change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 0) ⋆ array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
      region (p + 32#64) (cap - 32) ⋆ _) m1 at hm1
    rw [array64_u3] at hm1
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          have hrlC : ∀ q, 0 < bagAdd (bagOfPtrList [nm, lps, ty]) rest q → LkDecodeLiveAt H q := by
            rw [bagOfPtrList_eq3]; exact hrl
          have hrcC : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList [nm, lps, ty]) rest) := by
            rw [bagOfPtrList_eq3]; exact hrc
          have hchL : ∀ c ∈ [nm, lps, ty], LkDecodeLiveAt H c := by
            intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · exact lkDecodeDen_liveAt hnm.2
            · exact lkDecodeDen_liveAt hlps.2
            · exact lkDecodeDen_liveAt hty.2
          have hres := lkV2NoMdInv_alloc_ctor hG (consumed := [nm, lps, ty]) (objs := [nm, lps, ty])
            (sc := []) (tag := 0) (cap := cap) w (hG _ _ hGeom hGw) hnoMd (by decide) hrlC hnd hrcC
            (by decide) (by simp [lkMaxCtorNumObjs]) (by simp [lkMaxCtorScalarsSize])
            hp_ne hp_ns hp_al hal_le hnone (fun _ _ _ => rfl) hchL (by
              have hm4' : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
                lkRtMetaMem rt rm' ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 0) ⋆
                array64 (p + 8#64) [nm, lps, ty] ⋆ bytes (p + 32#64) [] ⋆
                region (p + 32#64) (cap - 32) ⋆ lkHeapObjsMem H w.addrs ⋆
                lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m4 := by
                rw [array64_u3, bytes_nil]; framecalc using hm4
              exact hm4')
          have hq := finish_alloc_ctor hok hp_ne hres.2.1
            ⟨hp_ne, nm, lps, ty, hres.2.2.1, den_mono hres.2.1 hnm,
              den_mono hres.2.1 hlps, den_mono hres.2.1 hty⟩
            hres.2.2.2
          clear hok hoom; sym => fsteps

theorem lk_ax_val_mk_v2NoMd_wp {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X,
      lkCtor1U32ObjSpec (lkDecodeModelV2NoMdGeom G) (fun a iu out =>
        ∃ cv, a = .cval cv ∧ out = .axVal ⟨cv, iu ≠ 0#32⟩) xs m Q X →
      Func.wp Γ lk_ax_val_mk.body xs m Q X := by
  dsimp [lk_ax_val_mk]; rintro ⟨rt, cv, isu, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, R, ⟨cvM, rfl, rfl⟩, hcv, hm, hoom, hok⟩
  dsimp only [lkDecodeModelV2NoMdGeom] at hcv hm
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩,
    hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnoMd : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  unfold Func.wp lk_ax_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have h0 : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at h0; framecalc using h0,
    fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, hGeom, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
  · have hinv1 : (lkV2NoMdGeomInv G rt (H, raw) (bagAdd (bagSingle cv) rest) ⋆ R) m1 :=
      lkV2NoMdGeomInv_pack w hGw hrl hnd hrc
        (by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1) hnoMd
    sym => fsteps_nogrp; ftactic => exact lkDecObjNoMd_1_wp hDec hinv1 hoom
  · let rm' : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
    have hcap24 : 24 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ array64 (p + 8#64) [1#64] ⋆
      region (p + 16#64) (cap - 16) ⋆ _) m1 at hm1
    simp only [array64, sep_emp] at hm1
    obtain ⟨old0, hm1b⟩ := region_split_byte (m := m1) (p := p + 16#64) (n := cap - 16)
      (by omega) (by omega) (by framecalc using hm1)
    rw [bv_add_assoc_eq p 16#64 1#64 17#64 (by decide),
      show cap - 16 - 1 = cap - 17 by omega] at hm1b
    have hfin : ∀ (m3 : Mem 64),
        (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ cell64 (p + 8#64) cv ⋆
          cell (t := i8) (p + 16#64) (if isu ≠ 0#32 then 1#8 else 0#8) ⋆
          region (p + 17#64) (cap - 17) ⋆ lkHeapObjsMem H w.addrs ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m3 → Q (p, ()) m3 := by
      intro m3 hm3
      have hrlC : ∀ q, 0 < bagAdd (bagOfPtrList [cv]) rest q → LkDecodeLiveAt H q := by
        rw [bagOfPtrList_eq1 _ _ cv rfl]; exact hrl
      have hrcC : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList [cv]) rest) := by
        rw [bagOfPtrList_eq1 _ _ cv rfl]; exact hrc
      let biu : UInt8 := if decide (isu ≠ 0#32) then 1 else 0
      have hbEq : cell (t := i8) (p + 16#64) (if isu ≠ 0#32 then 1#8 else 0#8) =
          bytes (p + 16#64) [biu] := by
        rw [univ_bytes_singleton_eq_cell]; congr 1
        by_cases h : isu = 0#32 <;> simp [biu, h] <;> rfl
      have hres := lkV2NoMdInv_alloc_ctor hG (consumed := [cv]) (objs := [cv]) (sc := [biu])
        (tag := 0) (cap := cap) w (hG _ _ hGeom hGw) hnoMd (by decide) hrlC hnd hrcC
        (by decide) (by simp [lkMaxCtorNumObjs]) (by simp [lkMaxCtorScalarsSize])
        hp_ne hp_ns hp_al hal_le hnone (fun _ _ _ => rfl)
        (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hcv.2) (by
          have hm3' : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
            lkRtMetaMem rt rm' ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
            LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ array64 (p + 8#64) [cv] ⋆
            bytes (p + 16#64) [biu] ⋆ region (p + 17#64) (cap - 17) ⋆
            lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m3 := by
            simp only [array64, sep_emp]; rw [← hbEq]; framecalc using hm3
          exact hm3')
      exact finish_alloc_ctor hok hp_ne hres.2.1
        ⟨hp_ne, cv, hres.2.2.1, den_mono hres.2.1 hcv⟩ hres.2.2.2
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1b,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      by_cases hisu : isu = 0#32
      · subst hisu; simp only [not_true_eq_false, ↓reduceIte] at hfin
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨old0, _, by rw [ctor_u8_addr p 8 16#64 (by decide)]; framecalc using hm2,
            fun m3 hm3 => ?_⟩
          rw [ctor_u8_addr p 8 16#64 (by decide)] at hm3
          have hq := hfin m3 (by framecalc using hm3); clear hfin hok hoom; sym => fsteps
      · rw [ite_eq_left hisu] at hfin
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨old0, _, by rw [ctor_u8_addr p 8 16#64 (by decide)]; framecalc using hm2,
            fun m3 hm3 => ?_⟩
          rw [ctor_u8_addr p 8 16#64 (by decide)] at hm3
          have hq := hfin m3 (by framecalc using hm3); clear hfin hok hoom; sym => fsteps

theorem lk_defn_val_mk_v2NoMd_wp {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkDefnValMkObjSpec (lkDecodeModelV2NoMdGeom G) xs m Q X →
      Func.wp Γ lk_defn_val_mk.body xs m Q X := by
  dsimp [lk_defn_val_mk]; rintro ⟨rt, cv, val, hints, safety, all, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, cvM, valM, hM, allM, R, hcv, hval, hhi, hall, hm, hoom, hok⟩
  dsimp only [lkDecodeModelV2NoMdGeom] at hcv hval hhi hall hm
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩,
    hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnoMd : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  unfold Func.wp lk_defn_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have h0 : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at h0; framecalc using h0,
    fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, hGeom, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
  · have hinv1 : (lkV2NoMdGeomInv G rt (H, raw) (bagAdd (bagSingle cv) (bagAdd (bagSingle val)
        (bagAdd (bagSingle hints) (bagAdd (bagSingle all) rest)))) ⋆ R) m1 :=
      lkV2NoMdGeomInv_pack w hGw hrl hnd hrc
        (by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1) hnoMd
    sym => fsteps_nogrp; ftactic => exact lkDecObjNoMd_4_wp hDec hinv1 hoom
  · let rm' : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
    have hcap48 : 48 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 4 1) ⋆
      array64 (p + 8#64) [1#64, 1#64, 1#64, 1#64] ⋆ region (p + 40#64) (cap - 40) ⋆ _) m1 at hm1
    rw [array64_u4] at hm1
    obtain ⟨old0, hm1b⟩ := region_split_byte (m := m1) (p := p + 40#64) (n := cap - 40)
      (by omega) (by omega) (by framecalc using hm1)
    rw [bv_add_assoc_eq p 40#64 1#64 41#64 (by decide),
      show cap - 40 - 1 = cap - 41 by omega] at hm1b
    let sb : BitVec 8 := if safety.toNat ≤ 2 then safety.setWidth 8 else 0#8
    have hfin : ∀ (m6 : Mem 64),
        (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 4 1) ⋆
          cell64 (p + 8#64) cv ⋆ cell64 (p + 16#64) val ⋆ cell64 (p + 24#64) hints ⋆
          cell64 (p + 32#64) all ⋆ cell (t := i8) (p + 40#64) sb ⋆
          region (p + 41#64) (cap - 41) ⋆ lkHeapObjsMem H w.addrs ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m6 → Q (p, ()) m6 := by
      intro m6 hm6
      have hrlC : ∀ q, 0 < bagAdd (bagOfPtrList [cv, val, hints, all]) rest q →
          LkDecodeLiveAt H q := by rw [bagOfPtrList_eq4]; exact hrl
      have hrcC : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList [cv, val, hints, all]) rest) := by
        rw [bagOfPtrList_eq4]; exact hrc
      have hchL : ∀ c ∈ [cv, val, hints, all], LkDecodeLiveAt H c := by
        intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact lkDecodeDen_liveAt hcv.2
        · exact lkDecodeDen_liveAt hval.2
        · exact lkDecodeDen_liveAt hhi.2
        · exact lkDecodeDen_liveAt hall.2
      let b0 : UInt8 := (univDecSafetyClamp safety.toNat).toU8.toNat.toUInt8
      have hbEq : cell (t := i8) (p + 40#64) sb = bytes (p + 40#64) [b0] := by
        rw [univ_bytes_singleton_eq_cell]; congr 1
        dsimp only [b0, sb]; rw [safety_clamp_u8]
      have hres := lkV2NoMdInv_alloc_ctor hG (consumed := [cv, val, hints, all])
        (objs := [cv, val, hints, all]) (sc := [b0]) (tag := 0) (cap := cap)
        w (hG _ _ hGeom hGw) hnoMd (by decide)
        hrlC hnd hrcC (by decide) (by simp [lkMaxCtorNumObjs]) (by simp [lkMaxCtorScalarsSize])
        hp_ne hp_ns hp_al hal_le hnone (fun _ _ _ => rfl) hchL (by
          have hm6' : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
            lkRtMetaMem rt rm' ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
            LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 4 1) ⋆
            array64 (p + 8#64) [cv, val, hints, all] ⋆ bytes (p + 40#64) [b0] ⋆
            region (p + 41#64) (cap - 41) ⋆ lkHeapObjsMem H w.addrs ⋆
            lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m6 := by
            rw [array64_u4, ← hbEq]; framecalc using hm6
          exact hm6')
      exact finish_alloc_ctor hok hp_ne hres.2.1
        ⟨hp_ne, cv, val, hints, all, hres.2.2.1, den_mono hres.2.1 hcv,
          den_mono hres.2.1 hval, den_mono hres.2.1 hhi,
          den_mono hres.2.1 hall⟩ hres.2.2.2
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1b,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [ctor_slot_addr p 3 32#64 (by decide)]; framecalc using hm4,
              fun m5 hm5 => ?_⟩
            rw [ctor_slot_addr p 3 32#64 (by decide)] at hm5
            by_cases hs : safety.toNat ≤ 2
            · have hule : safety.ule 2#32 = true := by simp [BitVec.ule, hs]
              dsimp only [sb] at hfin; rw [ite_eq_left hs] at hfin
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                refine ⟨old0, _, by rw [ctor_u8_addr p 32 40#64 (by decide)]; framecalc using hm5,
                  fun m6 hm6 => ?_⟩
                rw [ctor_u8_addr p 32 40#64 (by decide)] at hm6
                have hq := hfin m6 (by framecalc using hm6); clear hfin hok hoom; sym => fsteps
            · have hule : safety.ule 2#32 = false := by simp [BitVec.ule, hs]
              dsimp only [sb] at hfin; rw [ite_eq_right hs] at hfin
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                refine ⟨old0, _, by rw [ctor_u8_addr p 32 40#64 (by decide)]; framecalc using hm5,
                  fun m6 hm6 => ?_⟩
                rw [ctor_u8_addr p 32 40#64 (by decide)] at hm6
                have hq := hfin m6 (by framecalc using hm6); clear hfin hok hoom; sym => fsteps

theorem lk_thm_val_mk_v2NoMd_wp {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X,
      lkCtor3ObjSpec (lkDecodeModelV2NoMdGeom G) (fun a b c out =>
        ∃ cv val all, a = .cval cv ∧ b = .expr val ∧ c = .nameList all ∧
          out = .thmVal ⟨cv, val, all⟩) xs m Q X →
      Func.wp Γ lk_thm_val_mk.body xs m Q X := by
  dsimp [lk_thm_val_mk]; rintro ⟨rt, cv, val, all, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, _, R, ⟨cvM, valM, allM, rfl, rfl, rfl, rfl⟩,
     hcv, hval, hall, hm, hoom, hok⟩
  dsimp only [lkDecodeModelV2NoMdGeom] at hcv hval hall hm
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩,
    hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnoMd : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  unfold Func.wp lk_thm_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have h0 : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at h0; framecalc using h0,
    fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, hGeom, hp_ne, hp_al, hp_ns, hal_le, _, _, _, _, hnone, hm1⟩
  · have hinv1 : (lkV2NoMdGeomInv G rt (H, raw) (bagAdd (bagSingle cv) (bagAdd (bagSingle val)
        (bagAdd (bagSingle all) rest))) ⋆ R) m1 :=
      lkV2NoMdGeomInv_pack w hGw hrl hnd hrc
        (by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1) hnoMd
    sym => fsteps_nogrp; ftactic => exact lkDecObjNoMd_3_wp hDec hinv1 hoom
  · let rm' : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
    change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 0) ⋆ array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
      region (p + 32#64) (cap - 32) ⋆ _) m1 at hm1
    rw [array64_u3] at hm1
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          have hrlC :
              ∀ q, 0 < bagAdd (bagOfPtrList [cv, val, all]) rest q → LkDecodeLiveAt H q := by
            rw [bagOfPtrList_eq3]; exact hrl
          have hrcC : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList [cv, val, all]) rest) := by
            rw [bagOfPtrList_eq3]; exact hrc
          have hchL : ∀ c ∈ [cv, val, all], LkDecodeLiveAt H c := by
            intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · exact lkDecodeDen_liveAt hcv.2
            · exact lkDecodeDen_liveAt hval.2
            · exact lkDecodeDen_liveAt hall.2
          have hres := lkV2NoMdInv_alloc_ctor hG (consumed := [cv, val, all]) (objs := [cv, val,
            all])
            (sc := []) (tag := 0) (cap := cap) w (hG _ _ hGeom hGw) hnoMd (by decide) hrlC hnd hrcC
            (by decide) (by simp [lkMaxCtorNumObjs]) (by simp [lkMaxCtorScalarsSize])
            hp_ne hp_ns hp_al hal_le hnone (fun _ _ _ => rfl) hchL (by
              have hm4' : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
                lkRtMetaMem rt rm' ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 0) ⋆
                array64 (p + 8#64) [cv, val, all] ⋆ bytes (p + 32#64) [] ⋆
                region (p + 32#64) (cap - 32) ⋆ lkHeapObjsMem H w.addrs ⋆
                lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m4 := by
                rw [array64_u3, bytes_nil]; framecalc using hm4
              exact hm4')
          have hq := finish_alloc_ctor hok hp_ne hres.2.1
            ⟨hp_ne, cv, val, all, hres.2.2.1, den_mono hres.2.1 hcv,
              den_mono hres.2.1 hval, den_mono hres.2.1 hall⟩
            hres.2.2.2
          clear hok hoom; sym => fsteps

theorem lk_ctor_decl_mk_v2NoMd_wp {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X,
      lkCtor2ObjSpec (lkDecodeModelV2NoMdGeom G) (fun a b out =>
        ∃ nm ty, a = .name nm ∧ b = .expr ty ∧ out = .ctorDecl ⟨nm, ty⟩) xs m Q X →
      Func.wp Γ lk_ctor_decl_mk.body xs m Q X := by
  dsimp [lk_ctor_decl_mk]; rintro ⟨rt, nm, ty, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, R, ⟨nmM, tyM, rfl, rfl, rfl⟩, hnm, hty, hm, hoom, hok⟩
  dsimp only [lkDecodeModelV2NoMdGeom] at hnm hty hm
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩,
    hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnoMd : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  unfold Func.wp lk_ctor_decl_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have h0 : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at h0; framecalc using h0,
    fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, hGeom, hp_ne, hp_al, hp_ns, hal_le, _, _, _, _, hnone, hm1⟩
  · have hinv1 : (lkV2NoMdGeomInv G rt (H,
      raw) (bagAdd (bagSingle nm) (bagAdd (bagSingle ty) rest)) ⋆
        R) m1 := lkV2NoMdGeomInv_pack w hGw hrl hnd hrc
        (by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1) hnoMd
    sym => fsteps_nogrp; ftactic => exact lkDecObjNoMd_2_wp hDec hinv1 hoom
  · let rm' : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
    change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 2 0) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
      region (p + 24#64) (cap - 24) ⋆ _) m1 at hm1
    rw [array64_u2] at hm1
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        have hrlC : ∀ q, 0 < bagAdd (bagOfPtrList [nm, ty]) rest q → LkDecodeLiveAt H q := by
          rw [bagOfPtrList_eq2]; exact hrl
        have hrcC : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList [nm, ty]) rest) := by
          rw [bagOfPtrList_eq2]; exact hrc
        have hchL : ∀ c ∈ [nm, ty], LkDecodeLiveAt H c := by
          intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact lkDecodeDen_liveAt hnm.2
          · exact lkDecodeDen_liveAt hty.2
        have hres := lkV2NoMdInv_alloc_ctor hG (consumed := [nm, ty]) (objs := [nm, ty]) (sc := [])
          (tag := 0) (cap := cap) w (hG _ _ hGeom hGw) hnoMd (by decide) hrlC hnd hrcC
          (by decide) (by simp [lkMaxCtorNumObjs]) (by simp [lkMaxCtorScalarsSize])
          hp_ne hp_ns hp_al hal_le hnone (fun _ _ _ => rfl) hchL (by
            have hm3' : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
              lkRtMetaMem rt rm' ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 2 0) ⋆ array64 (p + 8#64) [nm, ty] ⋆
              bytes (p + 24#64) [] ⋆ region (p + 24#64) (cap - 24) ⋆
              lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m3 := by
              rw [array64_u2, bytes_nil]; framecalc using hm3
            exact hm3')
        have hq := finish_alloc_ctor hok hp_ne hres.2.1
          ⟨hp_ne, nm, ty, hres.2.2.1, den_mono hres.2.1 hnm, den_mono hres.2.1 hty⟩ hres.2.2.2
        clear hok hoom; sym => fsteps

theorem lk_indtype_mk_v2NoMd_wp {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X,
      lkCtor3ObjSpec (lkDecodeModelV2NoMdGeom G) (fun a b c out =>
        ∃ nm ty cs, a = .name nm ∧ b = .expr ty ∧ c = .ctorList cs ∧
          out = .indType { name := nm, type := ty, ctors := cs }) xs m Q X →
      Func.wp Γ lk_indtype_mk.body xs m Q X := by
  dsimp [lk_indtype_mk]; rintro ⟨rt, nm, ty, cs, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, _, R, ⟨nmM, tyM, csM, rfl, rfl, rfl, rfl⟩,
     hnm, hty, hcs, hm, hoom, hok⟩
  dsimp only [lkDecodeModelV2NoMdGeom] at hnm hty hcs hm
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩,
    hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnoMd : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  unfold Func.wp lk_indtype_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have h0 : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at h0; framecalc using h0,
    fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, hGeom, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
  · have hinv1 : (lkV2NoMdGeomInv G rt (H, raw) (bagAdd (bagSingle nm) (bagAdd (bagSingle ty)
        (bagAdd (bagSingle cs) rest))) ⋆ R) m1 :=
      lkV2NoMdGeomInv_pack w hGw hrl hnd hrc
        (by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1) hnoMd
    sym => fsteps_nogrp; ftactic => exact lkDecObjNoMd_3_wp hDec hinv1 hoom
  · let rm' : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
    have hcap40 : 40 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 5) ⋆ array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
      region (p + 32#64) (cap - 32) ⋆ _) m1 at hm1
    rw [array64_u3] at hm1
    obtain ⟨o0, hb0⟩ := region_split_byte (m := m1) (p := p + 32#64) (n := cap - 32)
      (by omega) (by omega) (by framecalc using hm1)
    rw [bv_add_assoc_eq p 32#64 1#64 33#64 (by decide),
      show cap - 32 - 1 = cap - 33 by omega] at hb0
    obtain ⟨o1, hb1⟩ := region_split_byte (m := m1) (p := p + 33#64) (n := cap - 33)
      (by omega) (by omega) (by framecalc using hb0)
    rw [bv_add_assoc_eq p 33#64 1#64 34#64 (by decide),
      show cap - 33 - 1 = cap - 34 by omega] at hb1
    obtain ⟨o2, hb2⟩ := region_split_byte (m := m1) (p := p + 34#64) (n := cap - 34)
      (by omega) (by omega) (by framecalc using hb1)
    rw [bv_add_assoc_eq p 34#64 1#64 35#64 (by decide),
      show cap - 34 - 1 = cap - 35 by omega] at hb2
    obtain ⟨o3, hb3⟩ := region_split_byte (m := m1) (p := p + 35#64) (n := cap - 35)
      (by omega) (by omega) (by framecalc using hb2)
    rw [bv_add_assoc_eq p 35#64 1#64 36#64 (by decide),
      show cap - 35 - 1 = cap - 36 by omega] at hb3
    obtain ⟨o4, hb4⟩ := region_split_byte (m := m1) (p := p + 36#64) (n := cap - 36)
      (by omega) (by omega) (by framecalc using hb3)
    rw [bv_add_assoc_eq p 36#64 1#64 37#64 (by decide),
      show cap - 36 - 1 = cap - 37 by omega] at hb4
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hb4,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
            refine ⟨o0, _, by rw [ctor_u8_addr p 24 32#64 (by decide)]; framecalc using hm4,
              fun m5 hm5 => ?_⟩
            rw [ctor_u8_addr p 24 32#64 (by decide)] at hm5
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
              refine ⟨o1, _, by rw [ctor_u8_addr p 25 33#64 (by decide)]; framecalc using hm5,
                fun m6 hm6 => ?_⟩
              rw [ctor_u8_addr p 25 33#64 (by decide)] at hm6
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                refine ⟨o2, _, by rw [ctor_u8_addr p 26 34#64 (by decide)]; framecalc using hm6,
                  fun m7 hm7 => ?_⟩
                rw [ctor_u8_addr p 26 34#64 (by decide)] at hm7
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                  refine ⟨o3, _, by rw [ctor_u8_addr p 27 35#64 (by decide)]; framecalc using hm7,
                    fun m8 hm8 => ?_⟩
                  rw [ctor_u8_addr p 27 35#64 (by decide)] at hm8
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                    refine ⟨o4, _, by rw [ctor_u8_addr p 28 36#64 (by decide)]; framecalc using hm8,
                      fun m9 hm9 => ?_⟩
                    rw [ctor_u8_addr p 28 36#64 (by decide)] at hm9
                    have hrlC : ∀ q, 0 < bagAdd (bagOfPtrList [nm, ty, cs]) rest q →
                        LkDecodeLiveAt H q := by rw [bagOfPtrList_eq3]; exact hrl
                    have hrcC :
                        LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList [nm, ty, cs]) rest) := by
                      rw [bagOfPtrList_eq3]; exact hrc
                    have hchL : ∀ c ∈ [nm, ty, cs], LkDecodeLiveAt H c := by
                      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                      rcases hc with rfl | rfl | rfl
                      · exact lkDecodeDen_liveAt hnm.2
                      · exact lkDecodeDen_liveAt hty.2
                      · exact lkDecodeDen_liveAt hcs.2
                    have hres := lkV2NoMdInv_alloc_ctor hG (consumed := [nm, ty, cs])
                      (objs := [nm, ty, cs]) (sc := [0, 0, 0, 0, 0]) (tag := 0) (cap := cap)
                      w (hG _ _ hGeom hGw) hnoMd (by decide) hrlC hnd hrcC (by decide)
                      (by simp [lkMaxCtorNumObjs]) (by simp [lkMaxCtorScalarsSize])
                      hp_ne hp_ns hp_al hal_le hnone (fun _ _ _ => rfl) hchL (by
                        have hm9' : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
                          lkRtMetaMem rt rm' ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
                          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 5) ⋆
                          array64 (p + 8#64) [nm, ty, cs] ⋆ bytes (p + 32#64) [0, 0, 0, 0, 0] ⋆
                          region (p + 37#64) (cap - 37) ⋆ lkHeapObjsMem H w.addrs ⋆
                          lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m9 := by
                          rw [array64_u3, bytes_u5_zero]; framecalc using hm9
                        exact hm9')
                    have hq := finish_alloc_ctor hok hp_ne hres.2.1
                      ⟨hp_ne, nm, ty, cs, hres.2.2.1, den_mono hres.2.1 hnm,
                        den_mono hres.2.1 hty, den_mono hres.2.1 hcs⟩
                      hres.2.2.2
                    clear hok hoom; sym => fsteps

/-- Unified tag-indexed relation for `lk_decl_mk_wrap` (`tag ∈ {0, 1, 2}`). -/
@[expose] def LkDeclWrapRel : BitVec 32 → LkDecVal → LkDecVal → Prop
  | 0#32, .axVal v, .decl (.axDecl v') => v = v'
  | 1#32, .defnVal v, .decl (.defnDecl v') => v = v'
  | 2#32, .thmVal v, .decl (.thmDecl v') => v = v'
  | _, _, _ => False

/-- Unified `(lkDecodeModelV2NoMdGeom G)` spec for `lk_decl_mk_wrap(rt, tag, payload)`
(tags `0, 1, 2`). -/
@[expose] def lkDeclMkWrapNoMdSpec (G : List RegionEntry → Prop) : Spec [i64, i32, i64] [i64] :=
  fun (rt, tag, payload, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (v1 outV : LkDecVal) (R : Mem 64 → Prop),
      LkDeclWrapRel tag v1 outV ∧ lkDecodeDenNz st payload v1 ∧
      (lkV2NoMdGeomInv G rt st (bagAdd (bagSingle payload) rest) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
        (lkDecodeModelV2NoMdGeom G).PreservesRoots st st' rest →
        (lkV2NoMdGeomInv G rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → (lkDecodeModelV2NoMdGeom G).PreservesRoots st st' rest →
        lkDecodeDenNz st' res outV →
        (lkV2NoMdGeomInv G rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

theorem lk_decl_mk_wrap_v2NoMd_wp {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, (lkDeclMkWrapNoMdSpec G) xs m Q X → Func.wp Γ lk_decl_mk_wrap.body xs m Q X := by
  dsimp [lk_decl_mk_wrap]
  rintro ⟨rt, tag, payload, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, v1, outV, R, hrel, hpay, hm, hoom, hok⟩
  have htagOk : (tag = 0#32 ∨ tag = 1#32 ∨ tag = 2#32) := by
    by_cases h0 : tag = 0#32; · exact Or.inl h0
    by_cases h1 : tag = 1#32; · exact Or.inr (Or.inl h1)
    by_cases h2 : tag = 2#32; · exact Or.inr (Or.inr h2)
    unfold LkDeclWrapRel at hrel
    split at hrel <;>
      first | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h2 | cases hrel
  have hngt : ¬ 5 < tag.toNat := by rcases htagOk with rfl | rfl | rfl <;> decide
  have hne4 : tag ≠ 4#32 := by rcases htagOk with rfl | rfl | rfl <;> decide
  have hult : (5#32 : BitVec 32).ult tag = false := by simp [BitVec.ult, hngt]
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩,
    hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnoMd : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  unfold Func.wp lk_decl_mk_wrap_body
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
    rw [ite_eq_right (show ¬ (lkMaxCtorTag < tag.toNat ∨
        lkMaxCtorNumObjs < BitVec.toNat (1 : BitVec 32) ∨
        lkMaxCtorScalarsSize < BitVec.toNat (0 : BitVec 32)) by
      rcases htagOk with rfl | rfl | rfl <;>
        unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize <;> decide)]
    refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
      by have h0 : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
         dsimp only [LkDecodeZoneData.mem] at h0; framecalc using h0,
      fun p m1 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
        ⟨regs', cap, hGeom, hp_ne, hp_al, hp_ns, hal_le, _, _, _, _, hnone, hm1⟩
    · have hinv1 : (lkV2NoMdGeomInv G rt (H, raw) (bagAdd (bagSingle payload) rest) ⋆ R) m1 :=
        lkV2NoMdGeomInv_pack w hGw hrl hnd hrc
        (by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1) hnoMd
      sym => fsteps_nogrp; ftactic => exact lkDecObjNoMd_1_wp hDec hinv1 hoom
    · let rm' : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
      change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat 1 0) ⋆ array64 (p + 8#64) [1#64] ⋆
        region (p + 16#64) (cap - 16) ⋆ _) m1 at hm1
      simp only [array64, sep_emp] at hm1
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1,
          fun m2 hm2 => ?_⟩
        rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
        have hrlC : ∀ q, 0 < bagAdd (bagOfPtrList [payload]) rest q → LkDecodeLiveAt H q := by
          rw [bagOfPtrList_eq1 _ _ payload rfl]; exact hrl
        have hrcC : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList [payload]) rest) := by
          rw [bagOfPtrList_eq1 _ _ payload rfl]; exact hrc
        have hres := lkV2NoMdInv_alloc_ctor hG (consumed := [payload]) (objs := [payload]) (sc :=
          [])
          (tag := tag.toNat) (cap := cap) w (hG _ _ hGeom hGw) hnoMd
          (by rcases htagOk with rfl | rfl | rfl <;> decide) hrlC hnd hrcC
          (by rcases htagOk with rfl | rfl | rfl <;> unfold lkMaxCtorTag <;> decide)
          (by simp [lkMaxCtorNumObjs]) (by simp [lkMaxCtorScalarsSize])
          hp_ne hp_ns hp_al hal_le hnone (fun _ _ _ => rfl)
          (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hpay.2) (by
            have hm2' : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
              lkRtMetaMem rt rm' ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat 1 0) ⋆
              array64 (p + 8#64) [payload] ⋆ bytes (p + 16#64) [] ⋆
              region (p + 16#64) (cap - 16) ⋆ lkHeapObjsMem H w.addrs ⋆
              lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m2 := by
              simp only [array64, sep_emp, bytes_nil]; framecalc using hm2
            exact hm2')
        have hq := finish_alloc_ctor hok hp_ne hres.2.1 (by
          rcases htagOk with rfl | rfl | rfl
          · cases v1 <;> cases outV <;> try cases hrel
            rename_i d; cases d <;> try cases hrel
            exact ⟨hp_ne, payload, hres.2.2.1, den_mono hres.2.1 hpay⟩
          · cases v1 <;> cases outV <;> try cases hrel
            rename_i d; cases d <;> try cases hrel
            exact ⟨hp_ne, payload, hres.2.2.1, den_mono hres.2.1 hpay⟩
          · cases v1 <;> cases outV <;> try cases hrel
            rename_i d; cases d <;> try cases hrel
            exact ⟨hp_ne, payload, hres.2.2.1, den_mono hres.2.1 hpay⟩)
          hres.2.2.2
        clear hok hoom; sym => fsteps

theorem lk_decl_mk_ax_v2NoMd_wp {G : List RegionEntry →
    Prop} (Γ : Env) (hW : Γ.Has "lk_decl_mk_wrap" (lkDeclMkWrapNoMdSpec G)) :
    ∀ xs m Q X,
      lkCtor1ObjSpec (lkDecodeModelV2NoMdGeom G) (fun a out => ∃ v, a = .axVal v ∧
        out = .decl (.axDecl v))
        xs m Q X → Func.wp Γ lk_decl_mk_ax.body xs m Q X := by
  dsimp [lk_decl_mk_ax]; rintro ⟨rt, v, ⟨⟩⟩ m Q X
    ⟨st, rest, _, _, R, ⟨av, rfl, rfl⟩, hv, hm, hoom, hok⟩
  unfold Func.wp lk_decl_mk_ax_body
  apply wp_call_of_spec; apply hW; dsimp only [vals, Arg.val, lkDeclMkWrapNoMdSpec]
  exact ⟨st, rest, .axVal av, .decl (.axDecl av), R, rfl, hv, hm, hoom, hok⟩

theorem lk_decl_mk_defn_v2NoMd_wp {G : List RegionEntry →
    Prop} (Γ : Env) (hW : Γ.Has "lk_decl_mk_wrap" (lkDeclMkWrapNoMdSpec G)) :
    ∀ xs m Q X,
      lkCtor1ObjSpec (lkDecodeModelV2NoMdGeom G)
        (fun a out => ∃ v, a = .defnVal v ∧ out = .decl (.defnDecl v))
        xs m Q X → Func.wp Γ lk_decl_mk_defn.body xs m Q X := by
  dsimp [lk_decl_mk_defn]; rintro ⟨rt, v, ⟨⟩⟩ m Q X
    ⟨st, rest, _, _, R, ⟨dv, rfl, rfl⟩, hv, hm, hoom, hok⟩
  unfold Func.wp lk_decl_mk_defn_body
  apply wp_call_of_spec; apply hW; dsimp only [vals, Arg.val, lkDeclMkWrapNoMdSpec]
  exact ⟨st, rest, .defnVal dv, .decl (.defnDecl dv), R, rfl, hv, hm, hoom, hok⟩

theorem lk_decl_mk_thm_v2NoMd_wp {G : List RegionEntry →
    Prop} (Γ : Env) (hW : Γ.Has "lk_decl_mk_wrap" (lkDeclMkWrapNoMdSpec G)) :
    ∀ xs m Q X,
      lkCtor1ObjSpec (lkDecodeModelV2NoMdGeom G)
        (fun a out => ∃ v, a = .thmVal v ∧ out = .decl (.thmDecl v))
        xs m Q X → Func.wp Γ lk_decl_mk_thm.body xs m Q X := by
  dsimp [lk_decl_mk_thm]; rintro ⟨rt, v, ⟨⟩⟩ m Q X
    ⟨st, rest, _, _, R, ⟨tv, rfl, rfl⟩, hv, hm, hoom, hok⟩
  unfold Func.wp lk_decl_mk_thm_body
  apply wp_call_of_spec; apply hW; dsimp only [vals, Arg.val, lkDeclMkWrapNoMdSpec]
  exact ⟨st, rest, .thmVal tv, .decl (.thmDecl tv), R, rfl, hv, hm, hoom, hok⟩

theorem lk_decl_mk_induct_v2NoMd_wp {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X,
      lkCtor3U32ObjSpec (lkDecodeModelV2NoMdGeom G) (fun a b c iu out =>
        ∃ lps np tys, a = .nameList lps ∧ b = .nat np ∧ c = .indTypeList tys ∧
          out = .decl (.inductDecl lps np tys (iu ≠ 0#32))) xs m Q X →
      Func.wp Γ lk_decl_mk_induct.body xs m Q X := by
  dsimp [lk_decl_mk_induct]; rintro ⟨rt, lps, np, tys, isu, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, _, R, ⟨lpsM, npM, tysM, rfl, rfl, rfl, rfl⟩,
     hlps, hnp, htys, hm, hoom, hok⟩
  dsimp only [lkDecodeModelV2NoMdGeom] at hlps hnp htys hm
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩,
    hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnoMd : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  unfold Func.wp lk_decl_mk_induct_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have h0 : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at h0; framecalc using h0,
    fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, hGeom, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
  · have hinv1 : (lkV2NoMdGeomInv G rt (H, raw) (bagAdd (bagSingle lps) (bagAdd (bagSingle np)
        (bagAdd (bagSingle tys) rest))) ⋆ R) m1 :=
      lkV2NoMdGeomInv_pack w hGw hrl hnd hrc
        (by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1) hnoMd
    sym => fsteps_nogrp; ftactic => exact lkDecObjNoMd_3_wp hDec hinv1 hoom
  · let rm' : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
    have hcap40 : 40 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 6 3 1) ⋆ array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
      region (p + 32#64) (cap - 32) ⋆ _) m1 at hm1
    rw [array64_u3] at hm1
    obtain ⟨old0, hm1b⟩ := region_split_byte (m := m1) (p := p + 32#64) (n := cap - 32)
      (by omega) (by omega) (by framecalc using hm1)
    rw [bv_add_assoc_eq p 32#64 1#64 33#64 (by decide),
      show cap - 32 - 1 = cap - 33 by omega] at hm1b
    have hfin : ∀ (m5 : Mem 64),
        (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 6 3 1) ⋆
          cell64 (p + 8#64) lps ⋆ cell64 (p + 16#64) np ⋆ cell64 (p + 24#64) tys ⋆
          cell (t := i8) (p + 32#64) (if isu ≠ 0#32 then 1#8 else 0#8) ⋆
          region (p + 33#64) (cap - 33) ⋆ lkHeapObjsMem H w.addrs ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m5 → Q (p, ()) m5 := by
      intro m5 hm5
      have hrlC : ∀ q, 0 < bagAdd (bagOfPtrList [lps, np, tys]) rest q → LkDecodeLiveAt H q := by
        rw [bagOfPtrList_eq3]; exact hrl
      have hrcC : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList [lps, np, tys]) rest) := by
        rw [bagOfPtrList_eq3]; exact hrc
      have hchL : ∀ c ∈ [lps, np, tys], LkDecodeLiveAt H c := by
        intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact lkDecodeDen_liveAt hlps.2
        · exact lkDecodeDen_liveAt hnp.2
        · exact lkDecodeDen_liveAt htys.2
      let biu : UInt8 := if decide (isu ≠ 0#32) then 1 else 0
      have hbEq : cell (t := i8) (p + 32#64) (if isu ≠ 0#32 then 1#8 else 0#8) =
          bytes (p + 32#64) [biu] := by
        rw [univ_bytes_singleton_eq_cell]; congr 1
        by_cases h : isu = 0#32 <;> simp [biu, h] <;> rfl
      have hres := lkV2NoMdInv_alloc_ctor hG (consumed := [lps, np, tys]) (objs := [lps, np, tys])
        (sc := [biu]) (tag := 6) (cap := cap) w (hG _ _ hGeom hGw) hnoMd (by decide) hrlC hnd hrcC
        (by decide) (by simp [lkMaxCtorNumObjs]) (by simp [lkMaxCtorScalarsSize])
        hp_ne hp_ns hp_al hal_le hnone (fun _ _ _ => rfl) hchL (by
          have hm5' : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
            lkRtMetaMem rt rm' ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
            LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 6 3 1) ⋆
            array64 (p + 8#64) [lps, np, tys] ⋆ bytes (p + 32#64) [biu] ⋆
            region (p + 33#64) (cap - 33) ⋆ lkHeapObjsMem H w.addrs ⋆
            lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m5 := by
            rw [array64_u3, ← hbEq]; framecalc using hm5
          exact hm5')
      exact finish_alloc_ctor hok hp_ne hres.2.1
        ⟨hp_ne, lps, np, tys, hres.2.2.1, den_mono hres.2.1 hlps,
          den_mono hres.2.1 hnp, den_mono hres.2.1 htys⟩
        hres.2.2.2
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1b,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          by_cases hisu : isu = 0#32
          · subst hisu; simp only [not_true_eq_false, ↓reduceIte] at hfin
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
              refine ⟨old0, _, by rw [ctor_u8_addr p 24 32#64 (by decide)]; framecalc using hm4,
                fun m5 hm5 => ?_⟩
              rw [ctor_u8_addr p 24 32#64 (by decide)] at hm5
              have hq := hfin m5 (by framecalc using hm5); clear hfin hok hoom; sym => fsteps
          · rw [ite_eq_left hisu] at hfin
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
              refine ⟨old0, _, by rw [ctor_u8_addr p 24 32#64 (by decide)]; framecalc using hm4,
                fun m5 hm5 => ?_⟩
              rw [ctor_u8_addr p 24 32#64 (by decide)] at hm5
              have hq := hfin m5 (by framecalc using hm5); clear hfin hok hoom; sym => fsteps

/-! ## 3. Mode-V `ConstantInfo` Constructor & Linear Finisher WPs (`11` Functions) -/

theorem lk_quot_val_mk_v2NoMd_wp {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X,
      lkCtor1U32ObjSpec (lkDecodeModelV2NoMdGeom G) (fun a qk out =>
        ∃ cv, a = .cval cv ∧ out = .quotVal ⟨cv, univDecQuotKindClamp qk.toNat⟩) xs m Q X →
      Func.wp Γ lk_quot_val_mk.body xs m Q X := by
  dsimp [lk_quot_val_mk]; rintro ⟨rt, cv, kind, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, R, ⟨cvM, rfl, rfl⟩, hcv, hm, hoom, hok⟩
  dsimp only [lkDecodeModelV2NoMdGeom] at hcv hm
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩,
    hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnoMd : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  unfold Func.wp lk_quot_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have h0 : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at h0; framecalc using h0,
    fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, hGeom, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
  · have hinv1 : (lkV2NoMdGeomInv G rt (H, raw) (bagAdd (bagSingle cv) rest) ⋆ R) m1 :=
      lkV2NoMdGeomInv_pack w hGw hrl hnd hrc
        (by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1) hnoMd
    sym => fsteps_nogrp; ftactic => exact lkDecObjNoMd_1_wp hDec hinv1 hoom
  · let rm' : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
    have hcap24 : 24 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ array64 (p + 8#64) [1#64] ⋆
      region (p + 16#64) (cap - 16) ⋆ _) m1 at hm1
    simp only [array64, sep_emp] at hm1
    obtain ⟨old0, hm1b⟩ := region_split_byte (m := m1) (p := p + 16#64) (n := cap - 16)
      (by omega) (by omega) (by framecalc using hm1)
    rw [bv_add_assoc_eq p 16#64 1#64 17#64 (by decide),
      show cap - 16 - 1 = cap - 17 by omega] at hm1b
    let kb : BitVec 8 := if kind.toNat ≤ 3 then kind.setWidth 8 else 0#8
    have hfin : ∀ (m3 : Mem 64),
        (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ cell64 (p + 8#64) cv ⋆
          cell (t := i8) (p + 16#64) kb ⋆ region (p + 17#64) (cap - 17) ⋆
          lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m3 → Q (p, ()) m3 := by
      intro m3 hm3
      have hrlC : ∀ q, 0 < bagAdd (bagOfPtrList [cv]) rest q → LkDecodeLiveAt H q := by
        rw [bagOfPtrList_eq1 _ _ cv rfl]; exact hrl
      have hrcC : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList [cv]) rest) := by
        rw [bagOfPtrList_eq1 _ _ cv rfl]; exact hrc
      let b0 : UInt8 := (univDecQuotKindClamp kind.toNat).toU8.toNat.toUInt8
      have hbEq : cell (t := i8) (p + 16#64) kb = bytes (p + 16#64) [b0] := by
        rw [univ_bytes_singleton_eq_cell]; congr 1
        dsimp only [b0, kb]; rw [quotKind_clamp_u8]
      have hres := lkV2NoMdInv_alloc_ctor hG (consumed := [cv]) (objs := [cv]) (sc := [b0])
        (tag := 0) (cap := cap) w (hG _ _ hGeom hGw) hnoMd (by decide) hrlC hnd hrcC
        (by decide) (by simp [lkMaxCtorNumObjs]) (by simp [lkMaxCtorScalarsSize])
        hp_ne hp_ns hp_al hal_le hnone (fun _ _ _ => rfl)
        (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hcv.2) (by
          have hm3' : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
            lkRtMetaMem rt rm' ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
            LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ array64 (p + 8#64) [cv] ⋆
            bytes (p + 16#64) [b0] ⋆ region (p + 17#64) (cap - 17) ⋆
            lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m3 := by
            simp only [array64, sep_emp]; rw [← hbEq]; framecalc using hm3
          exact hm3')
      exact finish_alloc_ctor hok hp_ne hres.2.1
        ⟨hp_ne, cv, hres.2.2.1, den_mono hres.2.1 hcv⟩ hres.2.2.2
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1b,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      by_cases hk : kind.toNat ≤ 3
      · have hule : kind.ule 3#32 = true := by simp [BitVec.ule, hk]
        dsimp only [kb] at hfin; rw [ite_eq_left hk] at hfin
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨old0, _, by rw [ctor_u8_addr p 8 16#64 (by decide)]; framecalc using hm2,
            fun m3 hm3 => ?_⟩
          rw [ctor_u8_addr p 8 16#64 (by decide)] at hm3
          have hq := hfin m3 (by framecalc using hm3); clear hfin hok hoom; sym => fsteps
      · have hule : kind.ule 3#32 = false := by simp [BitVec.ule, hk]
        dsimp only [kb] at hfin; rw [ite_eq_right hk] at hfin
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨old0, _, by rw [ctor_u8_addr p 8 16#64 (by decide)]; framecalc using hm2,
            fun m3 hm3 => ?_⟩
          rw [ctor_u8_addr p 8 16#64 (by decide)] at hm3
          have hq := hfin m3 (by framecalc using hm3); clear hfin hok hoom; sym => fsteps

/-- Linear spec for `lk_induct_val_mk`: returns a freshly allocated `LkInductiveVal` partial object
(`LkInductValPartialLive`, `o.hdr.rc = 1#32`) or `0#64` on OOM (dropping all 5 owned args). -/
@[expose] def lkInductValMkLiveNoMdSpec (G : List RegionEntry → Prop) : Spec [i64, i64, i64, i64,
    i64, i64] [i64] :=
  fun (rt, cv, np, ni, all, cts, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (cvM : LkConstantVal) (npM niM : Nat)
      (allM ctsM : List LkName) (R : Mem 64 → Prop),
      lkDecodeDenNz st cv (.cval cvM) ∧ lkDecodeDenNz st np (.nat npM) ∧
      lkDecodeDenNz st ni (.nat niM) ∧ lkDecodeDenNz st all (.nameList allM) ∧
      lkDecodeDenNz st cts (.nameList ctsM) ∧
      (lkV2NoMdGeomInv G rt st (bagAdd (bagSingle cv) (bagAdd (bagSingle np) (bagAdd (bagSingle ni)
        (bagAdd (bagSingle all) (bagAdd (bagSingle cts) rest))))) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
        (lkDecodeModelV2NoMdGeom G).PreservesRoots st st' rest →
        (lkV2NoMdGeomInv G rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → (lkDecodeModelV2NoMdGeom G).PreservesRoots st st' rest →
        LkInductValPartialLive st'.1 res cvM npM niM allM ctsM →
        (lkV2NoMdGeomInv G rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

theorem lk_induct_val_mk_v2NoMd_wp {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, (lkInductValMkLiveNoMdSpec G) xs m Q X →
      Func.wp Γ lk_induct_val_mk.body xs m Q X := by
  dsimp [lk_induct_val_mk]; rintro ⟨rt, cv, np, ni, all, cts, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, cvM, npM, niM, allM, ctsM, R, hcv, hnp, hni, hall, hcts, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩,
    hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnoMd : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  unfold Func.wp lk_induct_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have h0 : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at h0; framecalc using h0,
    fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, hGeom, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
  · have hinv1 : (lkV2NoMdGeomInv G rt (H, raw) (bagAdd (bagSingle cv) (bagAdd (bagSingle np)
        (bagAdd (bagSingle ni) (bagAdd (bagSingle all) (bagAdd (bagSingle cts) rest))))) ⋆ R) m1 :=
      lkV2NoMdGeomInv_pack w hGw hrl hnd hrc
        (by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1) hnoMd
    sym => fsteps_nogrp; ftactic => exact lkDecObjNoMd_5_wp hDec hinv1 hoom
  · let rm' : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
    have hcap64 : 64 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 6 7) ⋆
      array64 (p + 8#64) [1#64, 1#64, 1#64, 1#64, 1#64, 1#64] ⋆
      region (p + 56#64) (cap - 56) ⋆ _) m1 at hm1
    rw [array64_u6] at hm1
    obtain ⟨o0, hb0⟩ := region_split_byte (m := m1) (p := p + 56#64) (n := cap - 56)
      (by omega) (by omega) (by framecalc using hm1)
    rw [bv_add_assoc_eq p 56#64 1#64 57#64 (by decide),
      show cap - 56 - 1 = cap - 57 by omega] at hb0
    obtain ⟨o1, hb1⟩ := region_split_byte (m := m1) (p := p + 57#64) (n := cap - 57)
      (by omega) (by omega) (by framecalc using hb0)
    rw [bv_add_assoc_eq p 57#64 1#64 58#64 (by decide),
      show cap - 57 - 1 = cap - 58 by omega] at hb1
    obtain ⟨o2, hb2⟩ := region_split_byte (m := m1) (p := p + 58#64) (n := cap - 58)
      (by omega) (by omega) (by framecalc using hb1)
    rw [bv_add_assoc_eq p 58#64 1#64 59#64 (by decide),
      show cap - 58 - 1 = cap - 59 by omega] at hb2
    obtain ⟨o3, hb3⟩ := region_split_byte (m := m1) (p := p + 59#64) (n := cap - 59)
      (by omega) (by omega) (by framecalc using hb2)
    rw [bv_add_assoc_eq p 59#64 1#64 60#64 (by decide),
      show cap - 59 - 1 = cap - 60 by omega] at hb3
    obtain ⟨o4, hb4⟩ := region_split_byte (m := m1) (p := p + 60#64) (n := cap - 60)
      (by omega) (by omega) (by framecalc using hb3)
    rw [bv_add_assoc_eq p 60#64 1#64 61#64 (by decide),
      show cap - 60 - 1 = cap - 61 by omega] at hb4
    obtain ⟨o5, hb5⟩ := region_split_byte (m := m1) (p := p + 61#64) (n := cap - 61)
      (by omega) (by omega) (by framecalc using hb4)
    rw [bv_add_assoc_eq p 61#64 1#64 62#64 (by decide),
      show cap - 61 - 1 = cap - 62 by omega] at hb5
    obtain ⟨o6, hb6⟩ := region_split_byte (m := m1) (p := p + 62#64) (n := cap - 62)
      (by omega) (by omega) (by framecalc using hb5)
    rw [bv_add_assoc_eq p 62#64 1#64 63#64 (by decide),
      show cap - 62 - 1 = cap - 63 by omega] at hb6
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hb6,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [ctor_slot_addr p 3 32#64 (by decide)]; framecalc using hm4,
              fun m5 hm5 => ?_⟩
            rw [ctor_slot_addr p 3 32#64 (by decide)] at hm5
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
              refine ⟨1#64, _, by rw [ctor_slot_addr p 4 40#64 (by decide)]; framecalc using hm5,
                fun m6 hm6 => ?_⟩
              rw [ctor_slot_addr p 4 40#64 (by decide)] at hm6
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                refine ⟨1#64, _, by rw [ctor_slot_addr p 5 48#64 (by decide)]; framecalc using hm6,
                  fun m7 hm7 => ?_⟩
                rw [ctor_slot_addr p 5 48#64 (by decide)] at hm7
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                  refine ⟨o0, _, by rw [ctor_u8_addr p 48 56#64 (by decide)]; framecalc using hm7,
                    fun m8 hm8 => ?_⟩
                  rw [ctor_u8_addr p 48 56#64 (by decide)] at hm8
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                    refine ⟨o1, _, by rw [ctor_u8_addr p 49 57#64 (by decide)]; framecalc using hm8,
                      fun m9 hm9 => ?_⟩
                    rw [ctor_u8_addr p 49 57#64 (by decide)] at hm9
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hSetU8
                      dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                      refine ⟨o2, _,
                        by rw [ctor_u8_addr p 50 58#64 (by decide)]; framecalc using hm9,
                        fun m10 hm10 => ?_⟩
                      rw [ctor_u8_addr p 50 58#64 (by decide)] at hm10
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hSetU8
                        dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                        refine ⟨o3, _,
                          by rw [ctor_u8_addr p 51 59#64 (by decide)]; framecalc using hm10,
                          fun m11 hm11 => ?_⟩
                        rw [ctor_u8_addr p 51 59#64 (by decide)] at hm11
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hSetU8
                          dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                          refine ⟨o4, _,
                            by rw [ctor_u8_addr p 52 60#64 (by decide)]; framecalc using hm11,
                            fun m12 hm12 => ?_⟩
                          rw [ctor_u8_addr p 52 60#64 (by decide)] at hm12
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hSetU8
                            dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                            refine ⟨o5, _,
                              by rw [ctor_u8_addr p 53 61#64 (by decide)]; framecalc using hm12,
                              fun m13 hm13 => ?_⟩
                            rw [ctor_u8_addr p 53 61#64 (by decide)] at hm13
                            sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hSetU8
                              dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                              refine ⟨o6, _,
                                by rw [ctor_u8_addr p 54 62#64 (by decide)]; framecalc using hm13,
                                fun m14 hm14 => ?_⟩
                              rw [ctor_u8_addr p 54 62#64 (by decide)] at hm14
                              have hrlC : ∀ q,
                                  0 < bagAdd (bagOfPtrList [cv, np, ni, all, cts]) rest q →
                                  LkDecodeLiveAt H q := by rw [bagOfPtrList_eq5]; exact hrl
                              have hrcC : LkDecodeRcCons H w.addrs
                                  (bagAdd (bagOfPtrList [cv, np, ni, all, cts]) rest) := by
                                rw [bagOfPtrList_eq5]; exact hrc
                              have hchEq : ∀ q, q ≠ 0#64 → isTaggedScalar q = false →
                                  countPtr q [cv, np, ni, all, cts, 1#64] =
                                    countPtr q [cv, np, ni, all, cts] := by
                                intro q _ hsc
                                have h1ne : (1#64 : BitVec 64) ≠ q := fun heq => by
                                  rw [← heq] at hsc; cases hsc
                                simp only [countPtr, ite_eq_right h1ne, Nat.zero_add]
                              have hchL :
                                  ∀ c ∈ [cv, np, ni, all, cts, 1#64], LkDecodeLiveAt H c := by
                                intro c hc
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                                rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
                                · exact lkDecodeDen_liveAt hcv.2
                                · exact lkDecodeDen_liveAt hnp.2
                                · exact lkDecodeDen_liveAt hni.2
                                · exact lkDecodeDen_liveAt hall.2
                                · exact lkDecodeDen_liveAt hcts.2
                                · exact Or.inr (Or.inl (by decide))
                              have hres := lkV2NoMdInv_alloc_ctor hG
                                (consumed := [cv, np, ni, all, cts])
                                (objs := [cv, np, ni, all, cts, 1#64])
                                (sc := [0, 0, 0, 0, 0, 0, 0]) (tag := 0) (cap := cap)
                                w (hG _ _ hGeom hGw) hnoMd (by decide)
                                hrlC hnd hrcC (by decide)
                                (by simp only [List.length_cons, List.length_nil]; decide)
                                (by decide)
                                hp_ne hp_ns hp_al hal_le hnone hchEq hchL (by
                                  have hm14' :
                                      (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
                                      lkRtMetaMem rt rm' ⋆
                                      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
                                    LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 6 7) ⋆
                                    array64 (p + 8#64) [cv, np, ni, all, cts, 1#64] ⋆
                                    bytes (p + 56#64) [0, 0, 0, 0, 0, 0, 0] ⋆
                                    region (p + 63#64) (cap - 63) ⋆ lkHeapObjsMem H w.addrs ⋆
                                    lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m14 := by
                                    rw [array64_u6, bytes_u7_zero]; framecalc using hm14
                                  exact hm14')
                              let eoIv : LkHeapObj :=
                                { hdr := lkMkCtorHdr 0 6 7, cap := cap
                                , pay := .ctor [cv, np, ni, all, cts, 1#64] [0, 0, 0, 0, 0, 0, 0] }
                              have hpart : LkInductValPartialLive (LkHeapMap.insert H p eoIv) p
                                  cvM npM niM allM ctsM :=
                                ⟨eoIv, cv, np, ni, all, cts, hp_ne, hp_ns,
                                  lkHeapMap_insert_self _ _ _, rfl, rfl, rfl, rfl,
                                  den_mono hres.2.1 hcv, den_mono hres.2.1 hnp,
                                  den_mono hres.2.1 hni, den_mono hres.2.1 hall,
                                  den_mono hres.2.1 hcts⟩
                              have hq := hok p (LkHeapMap.insert H p eoIv, raw) m14 hp_ne
                                ⟨fun q v _ hd => lkDecodeDenNz_mono hres.2.1 hd, fun _ _ _ h => h⟩
                                hpart hres.2.2.2
                              clear hok hoom; sym => fsteps

/-- Linear spec for `lk_induct_val_finish`: either `o = 0#64` (drops `nn` and returns `0#64`),
or `o ≠ 0#64` with `LkInductValPartialLive` (`rc = 1#32`, in-place completes to `.inductVal iv`). -/
@[expose] def lkInductValFinishLiveNoMdSpec (G : List RegionEntry → Prop) : Spec [i64, i64, i64,
    i32] [i64] :=
  fun (rt, o, nn, fl, ()) m Q _ =>
    if o = 0#64 then
      ∃ (st : DecodeSt) (rest : Bag) (R : Mem 64 → Prop),
        (lkV2NoMdGeomInv G rt st (bagAdd (bagSingle nn) rest) ⋆ R) m ∧
        ∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
          (lkDecodeModelV2NoMdGeom G).PreservesRoots st st' rest →
          (lkV2NoMdGeomInv G rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m'
    else
      ∃ (st : DecodeSt) (rest : Bag) (cv : LkConstantVal) (np ni nnM : Nat)
        (all cts : List LkName) (R : Mem 64 → Prop),
        LkInductValPartialLive st.1 o cv np ni all cts ∧
        lkDecodeDenNz st nn (.nat nnM) ∧
        (lkV2NoMdGeomInv G rt st (bagAdd (bagSingle o) (bagAdd (bagSingle nn) rest)) ⋆ R) m ∧
        ∀ (st' : DecodeSt) (m' : Mem 64),
          (lkDecodeModelV2NoMdGeom G).PreservesRoots st st' rest →
          let f := fl.toNat
          let iv : LkInductiveVal :=
            { toConstantVal := cv, numParams := np, numIndices := ni, all := all, ctors := cts
            , numNested := nnM
            , isRec := (f &&& 1) != 0, isUnsafe := (f &&& 2) != 0
            , isImpredicative := (f &&& 4) != 0, isK := (f &&& 8) != 0
            , hasProjections := (f &&& 16) != 0, hasEta := (f &&& 32) != 0
            , hasLargeElim := (f &&& 64) != 0, isReflexive := false }
          lkDecodeDenNz st' o (.inductVal iv) →
          (lkV2NoMdGeomInv G rt st' (bagAdd (bagSingle o) rest) ⋆ R) m' → Q (o, ()) m'

theorem lk_induct_val_finish_v2NoMd_wp {G : List RegionEntry → Prop} (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, (lkInductValFinishLiveNoMdSpec G) xs m Q X →
      Func.wp Γ lk_induct_val_finish.body xs m Q X := by
  dsimp [lk_induct_val_finish]; rintro ⟨rt, o, nn, fl, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_induct_val_finish_body; dsimp only [lkInductValFinishLiveNoMdSpec] at hspec
  by_cases ho : o = 0#64
  · rw [ite_eq_left ho] at hspec; subst ho
    rcases hspec with ⟨st, rest, R, hm, hk⟩
    sym => fsteps_nogrp; ftactic => exact lkDecObjNoMd_1_wp hDec hm hk
  · rw [ite_eq_right ho] at hspec
    rcases hspec with ⟨⟨H, raw⟩, rest, cv, np, ni, nnM, all, cts, R, hpart, hnn, hm, hk⟩
    have hfin := lkV2NoMdInv_induct_val_finish_live (rt := rt) (fl := fl) (X := X)
      ho hpart hnn hm (fun H' m' hp hd hm' => hk (H', raw) m' hp hd hm')
    dsimp only [lkInductValFinishSpec] at hfin; rw [ite_eq_right ho] at hfin
    rcases hfin with ⟨oldN, b0, b1, b2, b3, b4, b5, b6, Rf, hmf, hQf⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨oldN, _, by rw [ctor_slot_addr o 5 48#64 (by decide)]; framecalc using hmf,
        fun m1 hm1 => ?_⟩
      rw [ctor_slot_addr o 5 48#64 (by decide)] at hm1
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
        refine ⟨b0, _, by rw [ctor_u8_addr o 48 56#64 (by decide)]; framecalc using hm1,
          fun m2 hm2 => ?_⟩
        rw [ctor_u8_addr o 48 56#64 (by decide)] at hm2
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨b1, _, by rw [ctor_u8_addr o 49 57#64 (by decide)]; framecalc using hm2,
            fun m3 hm3 => ?_⟩
          rw [ctor_u8_addr o 49 57#64 (by decide)] at hm3
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
            refine ⟨b2, _, by rw [ctor_u8_addr o 50 58#64 (by decide)]; framecalc using hm3,
              fun m4 hm4 => ?_⟩
            rw [ctor_u8_addr o 50 58#64 (by decide)] at hm4
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
              refine ⟨b3, _, by rw [ctor_u8_addr o 51 59#64 (by decide)]; framecalc using hm4,
                fun m5 hm5 => ?_⟩
              rw [ctor_u8_addr o 51 59#64 (by decide)] at hm5
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                refine ⟨b4, _, by rw [ctor_u8_addr o 52 60#64 (by decide)]; framecalc using hm5,
                  fun m6 hm6 => ?_⟩
                rw [ctor_u8_addr o 52 60#64 (by decide)] at hm6
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                  refine ⟨b5, _, by rw [ctor_u8_addr o 53 61#64 (by decide)]; framecalc using hm6,
                    fun m7 hm7 => ?_⟩
                  rw [ctor_u8_addr o 53 61#64 (by decide)] at hm7
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                    refine ⟨b6, _, by rw [ctor_u8_addr o 54 62#64 (by decide)]; framecalc using hm7,
                      fun m8 hm8 => ?_⟩
                    rw [ctor_u8_addr o 54 62#64 (by decide)] at hm8
                    sym => fsteps; tactic => exact hQf m8 (by framecalc using hm8)

/-- Linear spec for `lk_ctor_val_mk`: returns a freshly allocated `LkConstructorVal` partial object
(`LkCtorValPartialLive`, `o.hdr.rc = 1#32`) or `0#64` on OOM (dropping all 5 owned args). -/
@[expose] def lkCtorValMkLiveNoMdSpec (G : List RegionEntry → Prop) : Spec [i64, i64, i64, i64, i64,
    i64] [i64] :=
  fun (rt, cv, ind, cidx, np, nf, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (cvM : LkConstantVal) (indM : LkName)
      (cidxM npM nfM : Nat) (R : Mem 64 → Prop),
      lkDecodeDenNz st cv (.cval cvM) ∧ lkDecodeDenNz st ind (.name indM) ∧
      lkDecodeDenNz st cidx (.nat cidxM) ∧ lkDecodeDenNz st np (.nat npM) ∧
      lkDecodeDenNz st nf (.nat nfM) ∧
      (lkV2NoMdGeomInv G rt st (bagAdd (bagSingle cv) (bagAdd (bagSingle ind) (bagAdd
        (bagSingle cidx)
        (bagAdd (bagSingle np) (bagAdd (bagSingle nf) rest))))) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
        (lkDecodeModelV2NoMdGeom G).PreservesRoots st st' rest →
        (lkV2NoMdGeomInv G rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → (lkDecodeModelV2NoMdGeom G).PreservesRoots st st' rest →
        LkCtorValPartialLive st'.1 res cvM indM cidxM npM nfM →
        (lkV2NoMdGeomInv G rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

theorem lk_ctor_val_mk_v2NoMd_wp {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, (lkCtorValMkLiveNoMdSpec G) xs m Q X → Func.wp Γ lk_ctor_val_mk.body xs m Q X := by
  dsimp [lk_ctor_val_mk]; rintro ⟨rt, cv, ind, cidx, np, nf, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, cvM, indM, cidxM, npM, nfM, R, hcv, hind, hcidx, hnp, hnf, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩,
    hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnoMd : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  unfold Func.wp lk_ctor_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have h0 : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at h0; framecalc using h0,
    fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, hGeom, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
  · have hinv1 : (lkV2NoMdGeomInv G rt (H, raw) (bagAdd (bagSingle cv) (bagAdd (bagSingle ind)
        (bagAdd (bagSingle cidx) (bagAdd (bagSingle np) (bagAdd (bagSingle nf) rest))))) ⋆ R) m1 :=
      lkV2NoMdGeomInv_pack w hGw hrl hnd hrc
        (by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1) hnoMd
    sym => fsteps_nogrp; ftactic => exact lkDecObjNoMd_5_wp hDec hinv1 hoom
  · let rm' : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
    have hcap56 : 56 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 5 1) ⋆
      array64 (p + 8#64) [1#64, 1#64, 1#64, 1#64, 1#64] ⋆
      region (p + 48#64) (cap - 48) ⋆ _) m1 at hm1
    rw [array64_u5] at hm1
    obtain ⟨old0, hm1b⟩ := region_split_byte (m := m1) (p := p + 48#64) (n := cap - 48)
      (by omega) (by omega) (by framecalc using hm1)
    rw [bv_add_assoc_eq p 48#64 1#64 49#64 (by decide),
      show cap - 48 - 1 = cap - 49 by omega] at hm1b
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1b,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [ctor_slot_addr p 3 32#64 (by decide)]; framecalc using hm4,
              fun m5 hm5 => ?_⟩
            rw [ctor_slot_addr p 3 32#64 (by decide)] at hm5
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
              refine ⟨1#64, _, by rw [ctor_slot_addr p 4 40#64 (by decide)]; framecalc using hm5,
                fun m6 hm6 => ?_⟩
              rw [ctor_slot_addr p 4 40#64 (by decide)] at hm6
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                refine ⟨old0, _, by rw [ctor_u8_addr p 40 48#64 (by decide)]; framecalc using hm6,
                  fun m7 hm7 => ?_⟩
                rw [ctor_u8_addr p 40 48#64 (by decide)] at hm7
                have hrlC : ∀ q, 0 < bagAdd (bagOfPtrList [cv, ind, cidx, np, nf]) rest q →
                    LkDecodeLiveAt H q := by rw [bagOfPtrList_eq5]; exact hrl
                have hrcC : LkDecodeRcCons H w.addrs
                    (bagAdd (bagOfPtrList [cv, ind, cidx, np, nf]) rest) := by
                  rw [bagOfPtrList_eq5]; exact hrc
                have hchL : ∀ c ∈ [cv, ind, cidx, np, nf], LkDecodeLiveAt H c := by
                  intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                  rcases hc with rfl | rfl | rfl | rfl | rfl
                  · exact lkDecodeDen_liveAt hcv.2
                  · exact lkDecodeDen_liveAt hind.2
                  · exact lkDecodeDen_liveAt hcidx.2
                  · exact lkDecodeDen_liveAt hnp.2
                  · exact lkDecodeDen_liveAt hnf.2
                have hres := lkV2NoMdInv_alloc_ctor hG (consumed := [cv, ind, cidx, np, nf])
                  (objs := [cv, ind, cidx, np, nf]) (sc := [0]) (tag := 0) (cap := cap)
                  w (hG _ _ hGeom hGw) hnoMd (by decide) hrlC hnd hrcC (by decide)
                    (by simp [lkMaxCtorNumObjs])
                  (by simp [lkMaxCtorScalarsSize])
                  hp_ne hp_ns hp_al hal_le hnone (fun _ _ _ => rfl) hchL (by
                    have hm7' : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
                      lkRtMetaMem rt rm' ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
                      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 5 1) ⋆
                      array64 (p + 8#64) [cv, ind, cidx, np, nf] ⋆ bytes (p + 48#64) [0] ⋆
                      region (p + 49#64) (cap - 49) ⋆ lkHeapObjsMem H w.addrs ⋆
                      lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m7 := by
                      rw [array64_u5, univ_bytes_singleton_eq_cell (p + 48#64) 0]
                      framecalc using hm7
                    exact hm7')
                let eoCt : LkHeapObj :=
                  { hdr := lkMkCtorHdr 0 5 1, cap := cap
                  , pay := .ctor [cv, ind, cidx, np, nf] [0] }
                have hpart : LkCtorValPartialLive (LkHeapMap.insert H p eoCt) p
                    cvM indM cidxM npM nfM :=
                  ⟨eoCt, cv, ind, cidx, np, nf, hp_ne, hp_ns, lkHeapMap_insert_self _ _ _,
                    rfl, rfl, rfl, rfl,
                    den_mono hres.2.1 hcv, den_mono hres.2.1 hind,
                    den_mono hres.2.1 hcidx, den_mono hres.2.1 hnp,
                    den_mono hres.2.1 hnf⟩
                have hq := hok p (LkHeapMap.insert H p eoCt, raw) m7 hp_ne
                  ⟨fun q v _ hd => lkDecodeDenNz_mono hres.2.1 hd, fun _ _ _ h => h⟩
                  hpart hres.2.2.2
                clear hok hoom; sym => fsteps

/-- Linear spec for `lk_ctor_val_set_unsafe`: `0#64` returns `0#64`, or `o ≠ 0#64` with
`LkCtorValPartialLive` (`rc = 1#32`) completes in-place to `.ctorVal`. -/
@[expose] def lkCtorValSetUnsafeLiveNoMdSpec (G : List RegionEntry → Prop) : Spec [i64,
    i32] [i64] :=
  fun (o, iu, ()) m Q _ =>
    if o = 0#64 then Q (0#64, ()) m
    else
      ∃ (rt : BitVec 64) (st : DecodeSt) (rest : Bag) (cv : LkConstantVal) (ind : LkName)
        (cidx np nf : Nat) (R : Mem 64 → Prop),
        LkCtorValPartialLive st.1 o cv ind cidx np nf ∧
        (lkV2NoMdGeomInv G rt st (bagAdd (bagSingle o) rest) ⋆ R) m ∧
        ∀ (st' : DecodeSt) (m' : Mem 64),
          (lkDecodeModelV2NoMdGeom G).PreservesRoots st st' rest →
          lkDecodeDenNz st' o (.ctorVal ⟨cv, ind, cidx, np, nf, iu ≠ 0#32⟩) →
          (lkV2NoMdGeomInv G rt st' (bagAdd (bagSingle o) rest) ⋆ R) m' → Q (o, ()) m'

theorem lk_ctor_val_set_unsafe_v2NoMd_wp {G : List RegionEntry → Prop} (Γ : Env)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, (lkCtorValSetUnsafeLiveNoMdSpec G) xs m Q X →
      Func.wp Γ lk_ctor_val_set_unsafe.body xs m Q X := by
  rintro ⟨o, iu, ⟨⟩⟩ m Q X hspec
  apply lk_ctor_val_set_unsafe_wp Γ hSetU8 (o, iu, ()) m Q X
  dsimp only [lkCtorValSetUnsafeLiveNoMdSpec] at hspec
  by_cases ho : o = 0#64
  · rw [ite_eq_left ho] at hspec; dsimp only [lkCtorValSetUnsafeSpec]; rwa [ite_eq_left ho]
  · rw [ite_eq_right ho] at hspec
    rcases hspec with ⟨rt, ⟨H, raw⟩, rest, cv, ind, cidx, np, nf, R, hpart, hm, hk⟩
    exact lkV2NoMdInv_ctor_val_set_unsafe_live (rt := rt) (iu := iu) ho hpart hm
      (fun H' m' hp hd hm' => hk (H', raw) m' hp hd hm')

/-- Unified tag-indexed relation for `lk_cinfo_mk_tag` (`tag ∈ {1, 2, 4, 5, 6}`). -/
@[expose] def LkCinfoTagRel : BitVec 32 → LkDecVal → LkDecVal → Prop
  | 1#32, .defnVal v, .cinfo (.defnInfo v') => v = v'
  | 2#32, .thmVal v, .cinfo (.thmInfo v') => v = v'
  | 4#32, .quotVal v, .cinfo (.quotInfo v') => v = v'
  | 5#32, .inductVal v, .cinfo (.inductInfo v') => v = v'
  | 6#32, .ctorVal v, .cinfo (.ctorInfo v') => v = v'
  | _, _, _ => False

/-- Unified `(lkDecodeModelV2NoMdGeom G)` spec for `lk_cinfo_mk_tag(rt, tag, val)`
(tags `1, 2, 4, 5, 6`). -/
@[expose] def lkCinfoMkTagNoMdSpec (G : List RegionEntry → Prop) : Spec [i64, i32, i64] [i64] :=
  fun (rt, tag, val, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (v1 outV : LkDecVal) (R : Mem 64 → Prop),
      LkCinfoTagRel tag v1 outV ∧ lkDecodeDenNz st val v1 ∧
      (lkV2NoMdGeomInv G rt st (bagAdd (bagSingle val) rest) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
        (lkDecodeModelV2NoMdGeom G).PreservesRoots st st' rest →
        (lkV2NoMdGeomInv G rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → (lkDecodeModelV2NoMdGeom G).PreservesRoots st st' rest →
        lkDecodeDenNz st' res outV →
        (lkV2NoMdGeomInv G rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

theorem lk_cinfo_mk_tag_v2NoMd_wp {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, (lkCinfoMkTagNoMdSpec G) xs m Q X → Func.wp Γ lk_cinfo_mk_tag.body xs m Q X := by
  dsimp [lk_cinfo_mk_tag]
  rintro ⟨rt, tag, val, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, v1, outV, R, hrel, hval, hm, hoom, hok⟩
  have htagOk : (tag = 1#32 ∨ tag = 2#32 ∨ tag = 4#32 ∨ tag = 5#32 ∨ tag = 6#32) := by
    by_cases h1 : tag = 1#32; · exact Or.inl h1
    by_cases h2 : tag = 2#32; · exact Or.inr (Or.inl h2)
    by_cases h4 : tag = 4#32; · exact Or.inr (Or.inr (Or.inl h4))
    by_cases h5 : tag = 5#32; · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
    by_cases h6 : tag = 6#32; · exact Or.inr (Or.inr (Or.inr (Or.inr h6)))
    unfold LkCinfoTagRel at hrel
    split at hrel <;> first
      | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h4
      | exact absurd rfl h5 | exact absurd rfl h6 | cases hrel
  have hngt : ¬ 7 < tag.toNat := by
    rcases htagOk with rfl | rfl | rfl | rfl | rfl <;> decide
  have hult : (7#32 : BitVec 32).ult tag = false := by simp [BitVec.ult, hngt]
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩,
    hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnoMd : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  unfold Func.wp lk_cinfo_mk_tag_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
    rw [ite_eq_right (show ¬ (lkMaxCtorTag < tag.toNat ∨
        lkMaxCtorNumObjs < BitVec.toNat (1 : BitVec 32) ∨
        lkMaxCtorScalarsSize < BitVec.toNat (0 : BitVec 32)) by
      rcases htagOk with rfl | rfl | rfl | rfl | rfl <;>
        unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize <;> decide)]
    refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
      by have h0 : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
         dsimp only [LkDecodeZoneData.mem] at h0; framecalc using h0,
      fun p m1 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
        ⟨regs', cap, hGeom, hp_ne, hp_al, hp_ns, hal_le, _, _, _, _, hnone, hm1⟩
    · have hinv1 : (lkV2NoMdGeomInv G rt (H, raw) (bagAdd (bagSingle val) rest) ⋆ R) m1 :=
        lkV2NoMdGeomInv_pack w hGw hrl hnd hrc
        (by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1) hnoMd
      sym => fsteps_nogrp; ftactic => exact lkDecObjNoMd_1_wp hDec hinv1 hoom
    · let rm' : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
      change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat 1 0) ⋆ array64 (p + 8#64) [1#64] ⋆
        region (p + 16#64) (cap - 16) ⋆ _) m1 at hm1
      simp only [array64, sep_emp] at hm1
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1,
          fun m2 hm2 => ?_⟩
        rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
        have hrlC : ∀ q, 0 < bagAdd (bagOfPtrList [val]) rest q → LkDecodeLiveAt H q := by
          rw [bagOfPtrList_eq1 _ _ val rfl]; exact hrl
        have hrcC : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList [val]) rest) := by
          rw [bagOfPtrList_eq1 _ _ val rfl]; exact hrc
        have hres := lkV2NoMdInv_alloc_ctor hG (consumed := [val]) (objs := [val]) (sc := [])
          (tag := tag.toNat) (cap := cap) w (hG _ _ hGeom hGw) hnoMd
          (by rcases htagOk with rfl | rfl | rfl | rfl | rfl <;> decide) hrlC hnd hrcC
          (by rcases htagOk with rfl | rfl | rfl | rfl | rfl <;> unfold lkMaxCtorTag <;> decide)
          (by simp [lkMaxCtorNumObjs]) (by simp [lkMaxCtorScalarsSize])
          hp_ne hp_ns hp_al hal_le hnone (fun _ _ _ => rfl)
          (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hval.2) (by
            have hm2' : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
              lkRtMetaMem rt rm' ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat 1 0) ⋆
              array64 (p + 8#64) [val] ⋆ bytes (p + 16#64) [] ⋆
              region (p + 16#64) (cap - 16) ⋆ lkHeapObjsMem H w.addrs ⋆
              lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m2 := by
              simp only [array64, sep_emp, bytes_nil]; framecalc using hm2
            exact hm2')
        have hq := finish_alloc_ctor hok hp_ne hres.2.1 (by
          rcases htagOk with rfl | rfl | rfl | rfl | rfl
          · cases v1 <;> cases outV <;> try cases hrel
            rename_i ci; cases ci <;> try cases hrel
            exact ⟨hp_ne, val, hres.2.2.1, den_mono hres.2.1 hval⟩
          · cases v1 <;> cases outV <;> try cases hrel
            rename_i ci; cases ci <;> try cases hrel
            exact ⟨hp_ne, val, hres.2.2.1, den_mono hres.2.1 hval⟩
          · cases v1 <;> cases outV <;> try cases hrel
            rename_i ci; cases ci <;> try cases hrel
            exact ⟨hp_ne, val, hres.2.2.1, den_mono hres.2.1 hval⟩
          · cases v1 <;> cases outV <;> try cases hrel
            rename_i ci; cases ci <;> try cases hrel
            exact ⟨hp_ne, val, hres.2.2.1, den_mono hres.2.1 hval⟩
          · cases v1 <;> cases outV <;> try cases hrel
            rename_i ci; cases ci <;> try cases hrel
            exact ⟨hp_ne, val, hres.2.2.1, den_mono hres.2.1 hval⟩)
          hres.2.2.2
        clear hok hoom; sym => fsteps

theorem lk_cinfo_mk_defn_v2NoMd_wp {G : List RegionEntry →
    Prop} (Γ : Env) (hT : Γ.Has "lk_cinfo_mk_tag" (lkCinfoMkTagNoMdSpec G)) :
    ∀ xs m Q X,
      lkCtor1ObjSpec (lkDecodeModelV2NoMdGeom G)
        (fun a out => ∃ v, a = .defnVal v ∧ out = .cinfo (.defnInfo v))
        xs m Q X → Func.wp Γ lk_cinfo_mk_defn.body xs m Q X := by
  dsimp [lk_cinfo_mk_defn]; rintro ⟨rt, v, ⟨⟩⟩ m Q X
    ⟨st, rest, _, _, R, ⟨dv, rfl, rfl⟩, hv, hm, hoom, hok⟩
  unfold Func.wp lk_cinfo_mk_defn_body
  apply wp_call_of_spec; apply hT; dsimp only [vals, Arg.val, lkCinfoMkTagNoMdSpec]
  exact ⟨st, rest, .defnVal dv, .cinfo (.defnInfo dv), R, rfl, hv, hm, hoom, hok⟩

theorem lk_cinfo_mk_thm_v2NoMd_wp {G : List RegionEntry →
    Prop} (Γ : Env) (hT : Γ.Has "lk_cinfo_mk_tag" (lkCinfoMkTagNoMdSpec G)) :
    ∀ xs m Q X,
      lkCtor1ObjSpec (lkDecodeModelV2NoMdGeom G)
        (fun a out => ∃ v, a = .thmVal v ∧ out = .cinfo (.thmInfo v))
        xs m Q X → Func.wp Γ lk_cinfo_mk_thm.body xs m Q X := by
  dsimp [lk_cinfo_mk_thm]; rintro ⟨rt, v, ⟨⟩⟩ m Q X
    ⟨st, rest, _, _, R, ⟨tv, rfl, rfl⟩, hv, hm, hoom, hok⟩
  unfold Func.wp lk_cinfo_mk_thm_body
  apply wp_call_of_spec; apply hT; dsimp only [vals, Arg.val, lkCinfoMkTagNoMdSpec]
  exact ⟨st, rest, .thmVal tv, .cinfo (.thmInfo tv), R, rfl, hv, hm, hoom, hok⟩

theorem lk_cinfo_mk_quot_v2NoMd_wp {G : List RegionEntry →
    Prop} (Γ : Env) (hT : Γ.Has "lk_cinfo_mk_tag" (lkCinfoMkTagNoMdSpec G)) :
    ∀ xs m Q X,
      lkCtor1ObjSpec (lkDecodeModelV2NoMdGeom G)
        (fun a out => ∃ v, a = .quotVal v ∧ out = .cinfo (.quotInfo v))
        xs m Q X → Func.wp Γ lk_cinfo_mk_quot.body xs m Q X := by
  dsimp [lk_cinfo_mk_quot]; rintro ⟨rt, v, ⟨⟩⟩ m Q X
    ⟨st, rest, _, _, R, ⟨qv, rfl, rfl⟩, hv, hm, hoom, hok⟩
  unfold Func.wp lk_cinfo_mk_quot_body
  apply wp_call_of_spec; apply hT; dsimp only [vals, Arg.val, lkCinfoMkTagNoMdSpec]
  exact ⟨st, rest, .quotVal qv, .cinfo (.quotInfo qv), R, rfl, hv, hm, hoom, hok⟩

theorem lk_cinfo_mk_induct_v2NoMd_wp {G : List RegionEntry →
    Prop} (Γ : Env) (hT : Γ.Has "lk_cinfo_mk_tag" (lkCinfoMkTagNoMdSpec G)) :
    ∀ xs m Q X,
      lkCtor1ObjSpec (lkDecodeModelV2NoMdGeom G)
        (fun a out => ∃ v, a = .inductVal v ∧ out = .cinfo (.inductInfo v)) xs m Q X →
      Func.wp Γ lk_cinfo_mk_induct.body xs m Q X := by
  dsimp [lk_cinfo_mk_induct]; rintro ⟨rt, v, ⟨⟩⟩ m Q X
    ⟨st, rest, _, _, R, ⟨iv, rfl, rfl⟩, hv, hm, hoom, hok⟩
  unfold Func.wp lk_cinfo_mk_induct_body
  apply wp_call_of_spec; apply hT; dsimp only [vals, Arg.val, lkCinfoMkTagNoMdSpec]
  exact ⟨st, rest, .inductVal iv, .cinfo (.inductInfo iv), R, rfl, hv, hm, hoom, hok⟩

theorem lk_cinfo_mk_ctor_v2NoMd_wp {G : List RegionEntry →
    Prop} (Γ : Env) (hT : Γ.Has "lk_cinfo_mk_tag" (lkCinfoMkTagNoMdSpec G)) :
    ∀ xs m Q X,
      lkCtor1ObjSpec (lkDecodeModelV2NoMdGeom G)
        (fun a out => ∃ v, a = .ctorVal v ∧ out = .cinfo (.ctorInfo v))
        xs m Q X → Func.wp Γ lk_cinfo_mk_ctor.body xs m Q X := by
  dsimp [lk_cinfo_mk_ctor]; rintro ⟨rt, v, ⟨⟩⟩ m Q X
    ⟨st, rest, _, _, R, ⟨cv, rfl, rfl⟩, hv, hm, hoom, hok⟩
  unfold Func.wp lk_cinfo_mk_ctor_body
  apply wp_call_of_spec; apply hT; dsimp only [vals, Arg.val, lkCinfoMkTagNoMdSpec]
  exact ⟨st, rest, .ctorVal cv, .cinfo (.ctorInfo cv), R, rfl, hv, hm, hoom, hok⟩

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lk_cval_mk_v2NoMd_wp
#assert_std3 lk_ax_val_mk_v2NoMd_wp
#assert_std3 lk_defn_val_mk_v2NoMd_wp
#assert_std3 lk_thm_val_mk_v2NoMd_wp
#assert_std3 lk_ctor_decl_mk_v2NoMd_wp
#assert_std3 lk_indtype_mk_v2NoMd_wp
#assert_std3 LkDeclWrapRel
#assert_std3 lkDeclMkWrapNoMdSpec
#assert_std3 lk_decl_mk_wrap_v2NoMd_wp
#assert_std3 lk_decl_mk_ax_v2NoMd_wp
#assert_std3 lk_decl_mk_defn_v2NoMd_wp
#assert_std3 lk_decl_mk_thm_v2NoMd_wp
#assert_std3 lk_decl_mk_induct_v2NoMd_wp
#assert_std3 lk_quot_val_mk_v2NoMd_wp
#assert_std3 lkInductValMkLiveNoMdSpec
#assert_std3 lk_induct_val_mk_v2NoMd_wp
#assert_std3 lkInductValFinishLiveNoMdSpec
#assert_std3 lk_induct_val_finish_v2NoMd_wp
#assert_std3 lkCtorValMkLiveNoMdSpec
#assert_std3 lk_ctor_val_mk_v2NoMd_wp
#assert_std3 lkCtorValSetUnsafeLiveNoMdSpec
#assert_std3 lk_ctor_val_set_unsafe_v2NoMd_wp
#assert_std3 LkCinfoTagRel
#assert_std3 lkCinfoMkTagNoMdSpec
#assert_std3 lk_cinfo_mk_tag_v2NoMd_wp
#assert_std3 lk_cinfo_mk_defn_v2NoMd_wp
#assert_std3 lk_cinfo_mk_thm_v2NoMd_wp
#assert_std3 lk_cinfo_mk_quot_v2NoMd_wp
#assert_std3 lk_cinfo_mk_induct_v2NoMd_wp
#assert_std3 lk_cinfo_mk_ctor_v2NoMd_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpEnv
