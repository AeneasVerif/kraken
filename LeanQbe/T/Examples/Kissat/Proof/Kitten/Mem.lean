/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Kitten.Layout
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics

/-!
# Balanced `SepTree` Memory Ownership & Access Tactics for `K6State` (`Kissat.Proof.Kitten.Mem`)

Uses a 17-leaf `SepTree` parameterized by active compact sub-layout `K6Sub`:
- Leaf 11 stores `ks.vals : List (BitVec 8)` as an `i8` byte array (4× denser than `u32`).
- Leaf 13 stores `k6Interleave ks.wnext ks.wblit` as a contiguous `wlink` `i32` array, while
  exposing separate `wnext` (even) and `wblit` (odd) accessors.

Zero legacy `Full*` imports; zero `@[expose]` on theorems/lemmas (`@[expose]` on defs only).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Kitten

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec

/-! ## 1. `i32`↔`i8` Array Bridge & Balanced 17-Leaf `SepTree` (`K6Tree`, `K6Mem`) -/

private theorem int_toBytes_mod_eq {b : Nat} {x y : Int}
    (h : x % (2 : Int) ^ (8 * b) = y % (2 : Int) ^ (8 * b)) :
    Int.toBytes b x = Int.toBytes b y := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := y)]
  congr 1

private theorem int_toBytes_bv_toInt_eq {n b : Nat} (hn : n = 8 * b) (v : BitVec n) :
    Int.toBytes b v.toInt = Int.toBytes b (v.toNat : Int) := by
  apply int_toBytes_mod_eq
  rw [BitVec.toInt_eq_msb_cond]
  have hlt : (v.toNat : Int) < (2 : Int) ^ (8 * b) := by
    rw [← hn]; exact_mod_cast v.isLt
  have hnn : 0 ≤ (v.toNat : Int) := Int.natCast_nonneg _
  cases v.msb
  · rfl
  · simp only [↓reduceIte, hn]
    rw [show ((2 ^ (8 * b) : Nat) : Int) = (2 : Int) ^ (8 * b) by push_cast; rfl,
      Int.sub_emod_right]

private theorem uint8_ofNat_toNat_bv8 (b : BitVec 8) : (UInt8.ofNat b.toNat).toNat = b.toNat := by
  have hb := b.isLt
  simp only [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hb

private theorem int_toBytes_1_bv8 (b : BitVec 8) :
    Int.toBytes 1 b.toInt = [UInt8.ofNat b.toNat] := by
  rw [int_toBytes_bv_toInt_eq (n := 8) (b := 1) rfl b]
  have hnil : Int.ofBytes [] = 0 := by decide
  have hof : Int.ofBytes [UInt8.ofNat b.toNat] = (b.toNat : Int) := by
    rw [Int.ofBytes_cons, hnil, uint8_ofNat_toNat_bv8]; omega
  rw [← hof]
  exact Int.toBytes_ofBytes_all [UInt8.ofNat b.toNat]

private theorem bytesOf_packWord (b0 b1 b2 b3 : BitVec 8) :
    Int.toBytes 4 (k6PackWord b0 b1 b2 b3).toInt = bytesOf (t := i8) [b0, b1, b2, b3] := by
  rw [int_toBytes_bv_toInt_eq (n := 32) (b := 4) rfl (k6PackWord b0 b1 b2 b3), k6PackWord_toNat]
  have hnil : Int.ofBytes [] = 0 := by decide
  have hb : ∀ x : BitVec 8,
      Int.toBytes (i8 : Ty).bytes ((toBits i8 x).setWidth (8 * (i8 : Ty).bytes)).toInt =
        [UInt8.ofNat x.toNat] := fun x => by
    change Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [UInt8.ofNat x.toNat]
    rw [BitVec.setWidth_eq]; exact int_toBytes_1_bv8 x
  let bs : List UInt8 :=
    [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat, UInt8.ofNat b2.toNat, UInt8.ofNat b3.toNat]
  have hrhs : bytesOf (t := i8) [b0, b1, b2, b3] = bs := by
    unfold bytesOf
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hb]
    rfl
  have hof : Int.ofBytes bs =
      ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat : Nat) : Int) := by
    simp only [bs, Int.ofBytes_cons, hnil, uint8_ofNat_toNat_bv8]
    omega
  rw [hrhs, ← hof]
  exact Int.toBytes_ofBytes_all bs

private theorem bytesOf_packU8x4 : ∀ (bs : List (BitVec 8)), bs.length % 4 = 0 →
    bytesOf (t := i32) (k6PackU8x4 bs) = bytesOf (t := i8) bs
  | [], _ => rfl
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | b0 :: b1 :: b2 :: b3 :: rest, h => by
    have hrest := bytesOf_packU8x4 rest (by simp at h; omega)
    have hw : Int.toBytes 4 ((toBits i32 (k6PackWord b0 b1 b2 b3)).setWidth 32).toInt =
        bytesOf (t := i8) [b0, b1, b2, b3] := by
      simpa [toBits] using bytesOf_packWord b0 b1 b2 b3
    change Int.toBytes 4 ((toBits i32 (k6PackWord b0 b1 b2 b3)).setWidth 32).toInt ++
        bytesOf (t := i32) (k6PackU8x4 rest) =
      bytesOf (t := i8) [b0, b1, b2, b3] ++ bytesOf (t := i8) rest
    rw [hw, hrest]

theorem array_i32_packU8x4_eq_array_i8 (a : BitVec 64) (bs : List (BitVec 8))
    (h4 : bs.length % 4 = 0) (hb : bs.length ≤ 2 ^ 64) :
    array (t := i32) a (k6PackU8x4 bs) = array (t := i8) a bs := by
  have hlen32 : (i32 : Ty).bytes * (k6PackU8x4 bs).length ≤ 2 ^ 64 := by
    rw [k6PackU8x4_length, show (i32 : Ty).bytes = 4 from rfl]; omega
  have hlen8 : (i8 : Ty).bytes * bs.length ≤ 2 ^ 64 := by
    rw [show (i8 : Ty).bytes = 1 from rfl]; omega
  have hbytes := bytesOf_packU8x4 bs h4
  funext m; apply propext; constructor
  · intro hm
    have heq := array_eq_bytesOf (t := i32) a (k6PackU8x4 bs) hlen32 hm
    rw [heq, hbytes]; exact array_bytes (t := i8) a bs hlen8
  · intro hm
    have heq := array_eq_bytesOf (t := i8) a bs hlen8 hm
    rw [heq, ← hbytes]; exact array_bytes (t := i32) a (k6PackU8x4 bs) hlen32

@[expose] def k6Path : Nat → List Bool
  | 0  => [false, false, false, false]
  | 1  => [false, false, false, true]
  | 2  => [false, false, true, false]
  | 3  => [false, false, true, true]
  | 4  => [false, true, false, false]
  | 5  => [false, true, false, true]
  | 6  => [false, true, true, false]
  | 7  => [false, true, true, true, false]
  | 8  => [false, true, true, true, true]
  | 9  => [true, false, false, false]
  | 10 => [true, false, false, true]
  | 11 => [true, false, true, false]
  | 12 => [true, false, true, true]
  | 13 => [true, true, false, false]
  | 14 => [true, true, false, true]
  | 15 => [true, true, true, false]
  | _  => [true, true, true, true]

@[expose] def K6Tree (E : K6Sub) (kPtr : BitVec 64) (ks : K6State) : SepTree :=
  let a (off : Nat) (xs : List (BitVec 32)) : SepTree :=
    .leaf (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * off)) xs)
  let a8 (off : Nat) (xs : List (BitVec 8)) : SepTree :=
    .leaf (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * off)) xs)
  let tL :=
    .node
      (.node (.node (.leaf (array (t := i32) kPtr (k6HdrWords ks))) (a E.oLvl ks.lvlArr))
             (.node (a E.oRsn ks.rsn) (a E.oQPrev ks.qprev)))
      (.node (.node (a E.oQNext ks.qnext) (a E.oQStamp ks.qstampArr))
             (.node (a E.oTrl ks.trl) (.node (a E.oFlags ks.flags) (a E.oAna ks.ana))))
  let tR :=
    .node
      (.node (.node (a E.oKl ks.kl) (a E.oAssump ks.assump))
             (.node (a8 E.oVals ks.vals) (a E.oWHead ks.whead)))
      (.node (.node (a E.oWLink (k6Interleave ks.wnext ks.wblit)) (a E.oClOff ks.clOff))
             (.node (a E.oClSz ks.clSz) (a E.oArena ks.arena)))
  .node tL tR

@[expose] def K6Mem (E : K6Sub) (kPtr : BitVec 64) (ks : K6State) : Mem 64 → Prop :=
  (K6Tree E kPtr ks).eval

private theorem k6_arr32_append (a : BitVec 64) (xs ys : List (BitVec 32)) (k0 : Nat)
    (hk0 : k0 = xs.length) :
    array (t := i32) a (xs ++ ys) =
      (array (t := i32) a xs ⋆ array (t := i32) (a + BitVec.ofNat 64 (4 * k0)) ys) := by
  rw [array_append, show (i32 : Ty).bytes = 4 from rfl, hk0]

private theorem array_toSlab_eq_k6Mem {E : K6Sub} {kPtr : BitVec 64} {ks : K6State}
    (hsh : ks.ShapesOk E) :
    array (t := i32) kPtr ks.toSlab = K6Mem E kPtr ks := by
  have hkh := k6HdrWords_length hsh
  have hev := E.effV_bounds
  have hvp : (k6PackU8x4 ks.vals).length = E.effV / 2 := by
    rw [k6PackU8x4_length, hsh.vals_len]; omega
  have hwl : (k6Interleave ks.wnext ks.wblit).length = 4 * E.maxCl := by
    rw [k6Interleave_length (hsh.wnext_len.trans hsh.wblit_len.symm), hsh.wnext_len]; omega
  have hv8 : array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) (k6PackU8x4 ks.vals) =
      array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals :=
    array_i32_packU8x4_eq_array_i8 _ ks.vals (by rw [hsh.vals_len]; omega)
      (by rw [hsh.vals_len]; omega)
  rcases hsh with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, h12, _, _, h15, h16, _⟩
  unfold K6State.toSlab K6Mem K6Tree
  dsimp only [SepTree.eval]
  rw [k6_arr32_append _ _ _ E.oLvl hkh.symm]
  rw [k6_arr32_append _ _ _ E.effV h1.symm, k6_ptr_add_off,
    show E.oLvl + E.effV = E.oRsn from rfl]
  rw [k6_arr32_append _ _ _ E.effV h2.symm, k6_ptr_add_off,
    show E.oRsn + E.effV = E.oQPrev by unfold K6Sub.oRsn K6Sub.oQPrev; omega]
  rw [k6_arr32_append _ _ _ E.effV h3.symm, k6_ptr_add_off,
    show E.oQPrev + E.effV = E.oQNext by unfold K6Sub.oQPrev K6Sub.oQNext; omega]
  rw [k6_arr32_append _ _ _ E.effV h4.symm, k6_ptr_add_off,
    show E.oQNext + E.effV = E.oQStamp by unfold K6Sub.oQNext K6Sub.oQStamp; omega]
  rw [k6_arr32_append _ _ _ E.effV h5.symm, k6_ptr_add_off,
    show E.oQStamp + E.effV = E.oTrl by unfold K6Sub.oQStamp K6Sub.oTrl; omega]
  rw [k6_arr32_append _ _ _ E.effV h6.symm, k6_ptr_add_off,
    show E.oTrl + E.effV = E.oFlags by unfold K6Sub.oTrl K6Sub.oFlags; omega]
  rw [k6_arr32_append _ _ _ E.effV h7.symm, k6_ptr_add_off,
    show E.oFlags + E.effV = E.oAna by unfold K6Sub.oFlags K6Sub.oAna; omega]
  rw [k6_arr32_append _ _ _ E.effV h8.symm, k6_ptr_add_off,
    show E.oAna + E.effV = E.oKl by unfold K6Sub.oAna K6Sub.oKl; omega]
  rw [k6_arr32_append _ _ _ E.effV h9.symm, k6_ptr_add_off,
    show E.oKl + E.effV = E.oAssump by unfold K6Sub.oKl K6Sub.oAssump; omega]
  rw [k6_arr32_append _ _ _ E.effV h10.symm, k6_ptr_add_off,
    show E.oAssump + E.effV = E.oVals by unfold K6Sub.oAssump K6Sub.oVals; omega]
  rw [k6_arr32_append _ _ _ (E.effV / 2) hvp.symm, k6_ptr_add_off,
    show E.oVals + E.effV / 2 = E.oWHead by unfold K6Sub.oVals K6Sub.oWHead; omega, hv8]
  rw [k6_arr32_append _ _ _ (2 * E.effV) h12.symm, k6_ptr_add_off,
    show E.oWHead + 2 * E.effV = E.oWLink by unfold K6Sub.oWHead K6Sub.oWLink; omega]
  rw [k6_arr32_append _ _ _ (4 * E.maxCl) hwl.symm, k6_ptr_add_off,
    show E.oWLink + 4 * E.maxCl = E.oClOff from rfl]
  rw [k6_arr32_append _ _ _ E.maxCl h15.symm, k6_ptr_add_off,
    show E.oClOff + E.maxCl = E.oClSz from rfl]
  rw [k6_arr32_append _ _ _ E.maxCl h16.symm, k6_ptr_add_off,
    show E.oClSz + E.maxCl = E.oArena from rfl]
  ac_rfl

theorem array_scratch_eq_k6At {E : K6Sub} {p : BitVec 64} {scr : List (BitVec 32)}
    (hlen : scr.length = E.cap.scrLen) :
    array (t := i32) p scr =
      (array (t := i32) p (scr.take E.cap.k6Base) ⋆
        K6Mem E (E.cap.kPtr p) (K6State.ofSlabAt E (scr.drop E.cap.k6Base))) := by
  have hkb : E.cap.k6Base ≤ scr.length := by rw [hlen]; unfold K6Layout.scrLen; omega
  have hdrop : (scr.drop E.cap.k6Base).length = E.cap.slabLen := by
    rw [List.length_drop, hlen]; unfold K6Layout.scrLen K6Layout.slabLen; omega
  have hsh : (K6State.ofSlabAt E (scr.drop E.cap.k6Base)).ShapesOk E :=
    K6State.shapesOk_ofSlabAt_eq hdrop
  have htk_len : (scr.take E.cap.k6Base).length = E.cap.k6Base := List.length_take_of_le hkb
  have hge : E.effFixed ≤ (scr.drop E.cap.k6Base).length := by
    rw [hdrop, ← E.slabLen_eq]; omega
  conv => lhs; rw [← List.take_append_drop E.cap.k6Base scr]
  rw [k6_arr32_append p (scr.take E.cap.k6Base) (scr.drop E.cap.k6Base) E.cap.k6Base htk_len.symm,
    k6_ptr_base_k6Base, ← K6State.toSlab_ofSlabAt (E := E) hge, array_toSlab_eq_k6Mem hsh,
    K6State.ofSlabAt_toSlab hsh]

theorem array_scratch_eq_k6 {L : K6Layout} {p : BitVec 64} {scr : List (BitVec 32)}
    (hlen : scr.length = L.scrLen) :
    array (t := i32) p scr =
      (array (t := i32) p (scr.take L.k6Base) ⋆
        K6Mem (k6SubOfSlab L (scr.drop L.k6Base)) (L.kPtr p)
          (K6State.ofSlab L (scr.drop L.k6Base))) := by
  have hcap : (k6SubOfSlab L (scr.drop L.k6Base)).cap = L := k6SubOf_cap L _
  have h := array_scratch_eq_k6At (E := k6SubOfSlab L (scr.drop L.k6Base)) (p := p) (scr := scr)
    (by rw [hcap]; exact hlen)
  simpa only [hcap, K6State.ofSlab] using h

theorem k6_append_eq_array_scratch {E : K6Sub} {p : BitVec 64} {scrHead : List (BitVec 32)}
    {ks : K6State} (htk : scrHead.length = E.cap.k6Base) (hsh : ks.ShapesOk E) :
    (array (t := i32) p scrHead ⋆ K6Mem E (E.cap.kPtr p) ks) =
      array (t := i32) p (scrHead ++ ks.toSlab) := by
  rw [k6_arr32_append p scrHead ks.toSlab E.cap.k6Base htk.symm, k6_ptr_base_k6Base,
    array_toSlab_eq_k6Mem hsh]

/-! ## 2. `FullK6Frame`, `FullMem` Join, & Frame Header Accessors -/

@[expose] def FullK6Frame (c : FullCfg) (L : K6Layout) (s : FullState) : Mem 64 → Prop :=
  dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.core.d_cur s.core.d_val ⋆
  array64 (c.hdr + 32) (hdrTailWords c s) ⋆ FullCoreArrays c s.core ⋆
  FullScrByteArrs c s.scratch ⋆ FullScrU32A c s.scratch ⋆ FullScrWksArrs c s.scratch ⋆
  FullScrMetaArrs c s.scratch ⋆ array (t := i32) c.pDelayed s.scratch.delayed ⋆
  array (t := i32) c.pRedRefs s.scratch.red_refs ⋆
  array (t := i32) c.pExtendStk s.scratch.extend_stk ⋆
  array (t := i32) c.pScratchBuf (s.scratch.scratch_buf.take L.k6Base) ⋆ c.pad

theorem fullMem_eq_k6FrameAt {c : FullCfg} {E : K6Sub} {s : FullState}
    (hlen : s.scratch.scratch_buf.length = E.cap.scrLen) :
    FullMem c s =
      (FullK6Frame c E.cap s ⋆
        K6Mem E (E.cap.kPtr c.pScratchBuf)
          (K6State.ofSlabAt E (s.scratch.scratch_buf.drop E.cap.k6Base))) := by
  unfold FullMem FullScratchArrays FullScrDynArrs FullK6Frame
  rw [array_scratch_eq_k6At hlen]; ac_rfl

theorem fullMem_eq_k6Frame {c : FullCfg} {L : K6Layout} {s : FullState}
    (hlen : s.scratch.scratch_buf.length = L.scrLen) :
    FullMem c s =
      (FullK6Frame c L s ⋆
        K6Mem (k6SubOfSlab L (s.scratch.scratch_buf.drop L.k6Base)) (L.kPtr c.pScratchBuf)
          (K6State.ofSlab L (s.scratch.scratch_buf.drop L.k6Base))) := by
  unfold FullMem FullScratchArrays FullScrDynArrs FullK6Frame
  rw [array_scratch_eq_k6 hlen]; ac_rfl

theorem fullMem_join_k6 {c : FullCfg} {E : K6Sub} {s : FullState} {ks' : K6State}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hkbase : E.cap.k6Base ≤ s.scratch.scratch_buf.length) (hsh : ks'.ShapesOk E)
    (hm : (FullK6Frame c E.cap s ⋆ K6Mem E (E.cap.kPtr c.pScratchBuf) ks' ⋆ R) m') :
    (FullMem c
      { s with scratch :=
        { s.scratch with scratch_buf := s.scratch.scratch_buf.take E.cap.k6Base ++ ks'.toSlab } } ⋆
      R) m' := by
  have htk : (s.scratch.scratch_buf.take E.cap.k6Base).length = E.cap.k6Base :=
    List.length_take_of_le hkbase
  have hm1 : (dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.core.d_cur
        s.core.d_val ⋆
      array64 (c.hdr + 32) (hdrTailWords c s) ⋆ FullCoreArrays c s.core ⋆
      FullScrByteArrs c s.scratch ⋆ FullScrU32A c s.scratch ⋆ FullScrWksArrs c s.scratch ⋆
      FullScrMetaArrs c s.scratch ⋆ array (t := i32) c.pDelayed s.scratch.delayed ⋆
      array (t := i32) c.pRedRefs s.scratch.red_refs ⋆
      array (t := i32) c.pExtendStk s.scratch.extend_stk ⋆
      (array (t := i32) c.pScratchBuf (s.scratch.scratch_buf.take E.cap.k6Base) ⋆
        K6Mem E (E.cap.kPtr c.pScratchBuf) ks') ⋆
      c.pad ⋆ R) m' := by
    unfold FullK6Frame at hm; exact sep_ac hm
  rw [k6_append_eq_array_scratch htk hsh] at hm1
  unfold FullMem FullScratchArrays FullScrDynArrs
  exact sep_ac hm1

theorem fullK6Frame_hdrGet {c : FullCfg} {L : K6Layout} {s : FullState} {R : Mem 64 → Prop}
    {m : Mem 64} (i : Nat) (hi : i < 140) (hm : (FullK6Frame c L s ⋆ R) m) :
    loadVal m i64 (c.hdr + BitVec.ofNat 64 (32 + 8 * i)) =
      some ((hdrTailWords c s)[i]'(by simpa using hi)) := by
  have h1 : (array64 (c.hdr + 32) (hdrTailWords c s) ⋆
      (dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.core.d_cur
        s.core.d_val ⋆
       FullCoreArrays c s.core ⋆ FullScrByteArrs c s.scratch ⋆ FullScrU32A c s.scratch ⋆
       FullScrWksArrs c s.scratch ⋆ FullScrMetaArrs c s.scratch ⋆
       array (t := i32) c.pDelayed s.scratch.delayed ⋆
       array (t := i32) c.pRedRefs s.scratch.red_refs ⋆
       array (t := i32) c.pExtendStk s.scratch.extend_stk ⋆
       array (t := i32) c.pScratchBuf (s.scratch.scratch_buf.take L.k6Base) ⋆ c.pad ⋆ R)) m := by
    unfold FullK6Frame at hm; exact sep_ac hm
  have hl := loadVal_array64 (i := i) (by rw [hdrTailWords_length]; exact hi) h1
  rwa [show c.hdr + (32 : BitVec 64) + BitVec.ofNat 64 (8 * i) =
    c.hdr + BitVec.ofNat 64 (32 + 8 * i) from ptr_add_ofNat c.hdr 32 (8 * i)] at hl

theorem fullK6Frame_fuel_store {c : FullCfg} {L : K6Layout} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} (v : BitVec 64) (hm : (FullK6Frame c L s ⋆ R) m) :
    storeOk m i64 (c.hdr + 168) ∧
      (FullK6Frame c L { s with core := { s.core with fuel := v } } ⋆ R)
        (storeMem m i64 (c.hdr + 168) v) := by
  have h1 : (array64 (c.hdr + 32) (hdrTailWords c s) ⋆
      (dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.core.d_cur
        s.core.d_val ⋆
       FullCoreArrays c s.core ⋆ FullScrByteArrs c s.scratch ⋆ FullScrU32A c s.scratch ⋆
       FullScrWksArrs c s.scratch ⋆ FullScrMetaArrs c s.scratch ⋆
       array (t := i32) c.pDelayed s.scratch.delayed ⋆
       array (t := i32) c.pRedRefs s.scratch.red_refs ⋆
       array (t := i32) c.pExtendStk s.scratch.extend_stk ⋆
       array (t := i32) c.pScratchBuf (s.scratch.scratch_buf.take L.k6Base) ⋆ c.pad ⋆ R)) m := by
    unfold FullK6Frame at hm; exact sep_ac hm
  obtain ⟨hok, hst⟩ := store_array64 (i := 17) v (by rw [hdrTailWords_length]; decide) h1
  rw [show c.hdr + 32 + BitVec.ofNat 64 (8 * 17) = c.hdr + 168 from
    ptr_add_ofNat c.hdr 32 136] at hok hst
  have hset : (hdrTailWords c s).set 17 v =
      hdrTailWords c { s with core := { s.core with fuel := v } } := by
    have hs := (HdrWordField.hdrTailWords_set .fuel rfl c s v).symm
    simpa [HdrWordField.wordIdx, HdrWordField.set] using hs
  rw [hset] at hst; unfold FullK6Frame; exact ⟨hok, sep_ac hst⟩

/-! ## 3. Non-Expanding `putHdr`/`putArr`/`putVal`, `K6MemA`, & Scoped Tactics -/

inductive K6HdrField where
  | nv | nc | lvl | prop | trl_end | unass | incons | qfirst | qlast | qsearch | qstamp
  | ticks | tick_lim | alen | acap | nassump | nkl | nana | status | phase
  | openCnt | max_v | max_orig | max_cl | neq
  deriving DecidableEq

inductive K6ArrField where
  | lvlArr | rsn | qprev | qnext | qstampArr | trl | flags | ana | kl | assump
  | whead | wnext | wblit | clOff | clSz | arena
  deriving DecidableEq

@[expose] def K6State.putHdr (ks : K6State) (f : K6HdrField) (v : BitVec 32) : K6State :=
  K6HdrField.casesOn (motive := fun _ => K6State) f
    { ks with nv := v } { ks with nc := v } { ks with lvl := v }
    { ks with prop := v } { ks with trl_end := v } { ks with unass := v }
    { ks with incons := v } { ks with qfirst := v } { ks with qlast := v }
    { ks with qsearch := v } { ks with qstamp := v } { ks with ticks := v }
    { ks with tick_lim := v } { ks with alen := v } { ks with acap := v }
    { ks with nassump := v } { ks with nkl := v } { ks with nana := v }
    { ks with status := v } { ks with phase := v } { ks with openCnt := v }
    { ks with max_v := v } { ks with max_orig := v } { ks with max_cl := v }
    { ks with neq := v }

@[expose] def K6State.putArr (ks : K6State) (f : K6ArrField) (i : Nat) (v : BitVec 32) :
    K6State :=
  K6ArrField.casesOn (motive := fun _ => K6State) f
    { ks with lvlArr := ks.lvlArr.set i v }
    { ks with rsn := ks.rsn.set i v }
    { ks with qprev := ks.qprev.set i v }
    { ks with qnext := ks.qnext.set i v }
    { ks with qstampArr := ks.qstampArr.set i v }
    { ks with trl := ks.trl.set i v }
    { ks with flags := ks.flags.set i v }
    { ks with ana := ks.ana.set i v }
    { ks with kl := ks.kl.set i v }
    { ks with assump := ks.assump.set i v }
    { ks with whead := ks.whead.set i v }
    { ks with wnext := ks.wnext.set i v }
    { ks with wblit := ks.wblit.set i v }
    { ks with clOff := ks.clOff.set i v }
    { ks with clSz := ks.clSz.set i v }
    { ks with arena := ks.arena.set i v }

@[expose] def K6State.putVal (ks : K6State) (i : Nat) (v : BitVec 8) : K6State :=
  { ks with vals := ks.vals.set i v }

theorem K6State.ShapesOk.putHdr {E : K6Sub} {ks : K6State}
    (h : ks.ShapesOk E) (f : K6HdrField) (v : BitVec 32) :
    (ks.putHdr f v).ShapesOk E := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  cases f <;> exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

theorem K6State.ShapesOk.putArr {E : K6Sub} {ks : K6State}
    (h : ks.ShapesOk E) (f : K6ArrField) (i : Nat) (v : BitVec 32) :
    (ks.putArr f i v).ShapesOk E := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  cases f <;> refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simpa [K6State.putArr]

theorem K6State.ShapesOk.putVal {E : K6Sub} {ks : K6State}
    (h : ks.ShapesOk E) (i : Nat) (v : BitVec 8) :
    (ks.putVal i v).ShapesOk E :=
  { h with vals_len := by simp [K6State.putVal, h.vals_len] }

theorem k6State_ext {a b : K6State}
    (h1 : a.nv = b.nv) (h2 : a.nc = b.nc) (h3 : a.lvl = b.lvl) (h4 : a.prop = b.prop)
    (h5 : a.trl_end = b.trl_end) (h6 : a.unass = b.unass) (h7 : a.incons = b.incons)
    (h8 : a.qfirst = b.qfirst) (h9 : a.qlast = b.qlast) (h10 : a.qsearch = b.qsearch)
    (h11 : a.qstamp = b.qstamp) (h12 : a.ticks = b.ticks) (h13 : a.tick_lim = b.tick_lim)
    (h14 : a.alen = b.alen) (h15 : a.acap = b.acap) (h16 : a.nassump = b.nassump)
    (h17 : a.nkl = b.nkl) (h18 : a.nana = b.nana) (h19 : a.status = b.status)
    (h20 : a.phase = b.phase) (h21 : a.openCnt = b.openCnt) (h22 : a.max_v = b.max_v)
    (h23 : a.max_orig = b.max_orig) (h24 : a.max_cl = b.max_cl) (h25 : a.neq = b.neq)
    (h26 : a.hdrTail = b.hdrTail) (h27 : a.lvlArr = b.lvlArr) (h28 : a.rsn = b.rsn)
    (h29 : a.qprev = b.qprev) (h30 : a.qnext = b.qnext) (h31 : a.qstampArr = b.qstampArr)
    (h32 : a.trl = b.trl) (h33 : a.flags = b.flags) (h34 : a.ana = b.ana) (h35 : a.kl = b.kl)
    (h36 : a.assump = b.assump) (h37 : a.vals = b.vals) (h38 : a.whead = b.whead)
    (h39 : a.wnext = b.wnext) (h40 : a.wblit = b.wblit) (h41 : a.clOff = b.clOff)
    (h42 : a.clSz = b.clSz) (h43 : a.arena = b.arena) : a = b := by
  cases a; cases b; simp only [K6State.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
    h39, h40, h41, h42, h43⟩

@[expose] def K6MemA (E : K6Sub) (kPtr : BitVec 64) (ks : K6State) : Mem 64 → Prop :=
  fun m => K6Mem E kPtr ks m ∧ ks.ShapesOk E

theorem k6Mem_to_amem {E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop}
    {m : Mem 64} (hsh : ks.ShapesOk E) (hm : (K6Mem E kPtr ks ⋆ R) m) :
    (K6MemA E kPtr ks ⋆ R) m :=
  sep_mono (fun _ h => ⟨h, hsh⟩) hm

theorem k6MemA_to_mem {E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (K6MemA E kPtr ks ⋆ R) m) :
    ks.ShapesOk E ∧ (K6Mem E kPtr ks ⋆ R) m :=
  sep_pure_l.mp (sep_mono (fun _ ⟨h1, h2⟩ => ⟨h2, h1⟩) hm)

private theorem k6HdrGet {E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop}
    {m : Mem 64} (idx : Nat) (hlt : idx < 32) (v : BitVec 32)
    (heq : ∀ hsh : ks.ShapesOk E,
      (k6HdrWords ks)[idx]'(by rw [k6HdrWords_length hsh]; exact hlt) = v)
    (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 idx * 4) = some v := by
  obtain ⟨hsh, hm'⟩ := k6MemA_to_mem hm
  have hi : idx < (k6HdrWords ks).length := by rw [k6HdrWords_length hsh]; exact hlt
  rw [k6_ptr_nat_mul4 kPtr idx (by omega), ← heq hsh]
  exact sepTree_arr_get (t := K6Tree E kPtr ks) (p := k6Path 0) rfl (by decide) hi hm'

private theorem k6HdrPut {E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop}
    {m : Mem 64} (f : K6HdrField) (idx : Nat) (v : BitVec 32) (hlt : idx < 32)
    (hset : (k6HdrWords ks).set idx v = k6HdrWords (ks.putHdr f v))
    (heq : ((K6Tree E kPtr ks).set (k6Path 0)
      (array (t := i32) kPtr (k6HdrWords (ks.putHdr f v)))).eval = K6Mem E kPtr (ks.putHdr f v))
    (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 idx * 4) ∧
      (K6MemA E kPtr (ks.putHdr f v) ⋆ R)
        (storeMem m i32 (kPtr + BitVec.ofNat 64 idx * 4) v) := by
  obtain ⟨hsh, hm'⟩ := k6MemA_to_mem hm
  have hi : idx < (k6HdrWords ks).length := by rw [k6HdrWords_length hsh]; exact hlt
  rw [k6_ptr_nat_mul4 kPtr idx (by omega)]
  obtain ⟨hok, hst⟩ := sepTree_arr_put (t := K6Tree E kPtr ks) (p := k6Path 0) rfl (by decide) v hi
    (hset ▸ heq) hm'
  exact ⟨hok, k6Mem_to_amem (hsh.putHdr f v) hst⟩

private theorem k6ArrGetBase {E : K6Sub} {kPtr : BitVec 64} {ks : K6State} (p : List Bool)
    (kOff n : Nat) (xs : List (BitVec 32)) {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : ks.ShapesOk E → xs.length = n)
    (hget : (K6Tree E kPtr ks).get p = array (t := i32) (kPtr + BitVec.ofNat 64 (4 * kOff)) xs)
    {i : BitVec 32} (hlt : i.toNat < 2 ^ 28) (hi : i.toNat < n)
    (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32 ((kPtr + BitVec.ofNat 64 (4 * kOff)) + i.setWidth 64 * 4) =
      some (xs[i.toNat]?.getD 0#32) := by
  obtain ⟨hsh, hm'⟩ := k6MemA_to_mem hm
  have hi' : i.toNat < xs.length := by rw [hlen hsh]; exact hi
  rw [List.getElem?_eq_getElem hi', Option.getD_some,
    show i.setWidth 64 = BitVec.ofNat 64 i.toNat from by apply BitVec.eq_of_toNat_eq; simp,
    k6_ptr_nat_mul4 _ i.toNat hlt]
  exact sepTree_arr_get (t := K6Tree E kPtr ks) (p := p) hget (by decide) hi' hm'

private theorem k6ArrPutBase {E : K6Sub} {kPtr : BitVec 64} {ks : K6State} (p : List Bool)
    (f : K6ArrField) (kOff n : Nat) (xs : List (BitVec 32)) {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : ks.ShapesOk E → xs.length = n)
    (hget : (K6Tree E kPtr ks).get p = array (t := i32) (kPtr + BitVec.ofNat 64 (4 * kOff)) xs)
    (v : BitVec 32) {i : BitVec 32} (hlt : i.toNat < 2 ^ 28) (hi : i.toNat < n)
    (heq : ((K6Tree E kPtr ks).set p
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * kOff)) (xs.set i.toNat v))).eval =
      K6Mem E kPtr (ks.putArr f i.toNat v))
    (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32 ((kPtr + BitVec.ofNat 64 (4 * kOff)) + i.setWidth 64 * 4) ∧
      (K6MemA E kPtr (ks.putArr f i.toNat v) ⋆ R)
        (storeMem m i32 ((kPtr + BitVec.ofNat 64 (4 * kOff)) + i.setWidth 64 * 4) v) := by
  obtain ⟨hsh, hm'⟩ := k6MemA_to_mem hm
  have hi' : i.toNat < xs.length := by rw [hlen hsh]; exact hi
  rw [show i.setWidth 64 = BitVec.ofNat 64 i.toNat from by apply BitVec.eq_of_toNat_eq; simp,
    k6_ptr_nat_mul4 _ i.toNat hlt]
  obtain ⟨hok, hst⟩ := sepTree_arr_put (t := K6Tree E kPtr ks) (p := p) hget (by decide) v hi'
    heq hm'
  exact ⟨hok, k6Mem_to_amem (hsh.putArr f i.toNat v) hst⟩

theorem fullAddClause6_mem_to_ka {c : FullCfg} {E : K6Sub} {s : FullState}
    {scr xs : List (BitVec 32)} {litsPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {ks : K6State} (hlen : scr.length = E.cap.scrLen) (hsh : ks.ShapesOk E)
    (hof : K6State.ofSlabAt E (scr.drop E.cap.k6Base) = ks)
    (hm : (array64 (c.hdr + 32) (hdrTailWords c s) ⋆
      array (t := i32) c.pScratchBuf scr ⋆ array (t := i32) litsPtr xs ⋆ R) m) :
    (K6MemA E (E.cap.kPtr c.pScratchBuf) ks ⋆
      (array64 (c.hdr + 32) (hdrTailWords c s) ⋆
        (array (t := i32) litsPtr xs ⋆
          (array (t := i32) c.pScratchBuf (scr.take E.cap.k6Base) ⋆ R)))) m := by
  rw [array_scratch_eq_k6At hlen, hof] at hm
  exact k6Mem_to_amem hsh (sep_ac hm)

theorem fullAddClause6_ka_to_mem {c : FullCfg} {E : K6Sub} {s : FullState}
    {scr xs : List (BitVec 32)} {litsPtr : BitVec 64} {R : Mem 64 → Prop} {m' : Mem 64}
    {ks' : K6State} (hkbase : E.cap.k6Base ≤ scr.length) (hsh' : ks'.ShapesOk E)
    (hm' : (K6MemA E (E.cap.kPtr c.pScratchBuf) ks' ⋆
      (array64 (c.hdr + 32) (hdrTailWords c s) ⋆
        (array (t := i32) litsPtr xs ⋆
          (array (t := i32) c.pScratchBuf (scr.take E.cap.k6Base) ⋆ R)))) m') :
    let scr' := scr.take E.cap.k6Base ++ ks'.toSlab
    let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
    (array64 (c.hdr + 32) (hdrTailWords c s') ⋆
      array (t := i32) c.pScratchBuf scr' ⋆ array (t := i32) litsPtr xs ⋆ R) m' := by
  intro scr' s'
  obtain ⟨_, hm0⟩ := k6MemA_to_mem hm'
  have htk : (scr.take E.cap.k6Base).length = E.cap.k6Base := List.length_take_of_le hkbase
  have hm1 : (array64 (c.hdr + 32) (hdrTailWords c s') ⋆
      ((array (t := i32) c.pScratchBuf (scr.take E.cap.k6Base) ⋆
        K6Mem E (E.cap.kPtr c.pScratchBuf) ks') ⋆
      (array (t := i32) litsPtr xs ⋆ R))) m' := by
    have hhdr : hdrTailWords c s' = hdrTailWords c s := rfl
    rw [hhdr]; exact sep_ac hm0
  rw [k6_append_eq_array_scratch htk hsh'] at hm1; exact sep_ac hm1

namespace K6MemATactics

attribute [scoped bv_c0] bv32_lshr_1 bv32_and_1 bv32_xor_1 List.length_set Bool.false_eq_true

section FrameAccess
variable {c : FullCfg} {L : K6Layout} {s : FullState} {R : Mem 64 → Prop} {m : Mem 64}

@[scoped c0_load] theorem load_k6f_scratch_cap (hm : (FullMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 928) = some (BitVec.ofNat 64 c.scratch_cap) :=
  FullArenaTactics.load_full_scratch_cap hm

@[scoped c0_load] theorem load_k6fr_scratch_cap (hm : (FullK6Frame c L s ⋆ R) m) :
    loadVal m i64 (c.hdr + 928) = some (BitVec.ofNat 64 c.scratch_cap) := by
  have h := fullK6Frame_hdrGet 112 (by decide) hm
  have hg : (hdrTailWords c s)[112] = BitVec.ofNat 64 c.scratch_cap :=
    HdrWordField.hdrTailWords_get .scratch_cap (by decide) c s
  rwa [show 32 + 8 * 112 = 928 from rfl, hg] at h

@[scoped c0_load] theorem load_k6f_scratch_buf (hm : (FullMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 920) = some c.pScratchBuf :=
  FullArenaTactics.load_full_scratch_buf_ptr hm

@[scoped c0_load] theorem load_k6fr_scratch_buf (hm : (FullK6Frame c L s ⋆ R) m) :
    loadVal m i64 (c.hdr + 920) = some c.pScratchBuf := by
  have h := fullK6Frame_hdrGet 111 (by decide) hm
  have hg : (hdrTailWords c s)[111] = c.pScratchBuf :=
    HdrWordField.hdrTailWords_get .scratch_buf_ptr (by decide) c s
  rwa [show 32 + 8 * 111 = 920 from rfl, hg] at h

@[scoped c0_load] theorem load_k6fr_fuel (hm : (FullK6Frame c L s ⋆ R) m) :
    loadVal m i64 (c.hdr + 168) = some s.core.fuel := by
  have h := fullK6Frame_hdrGet 17 (by decide) hm
  have hg : (hdrTailWords c s)[17] = s.core.fuel :=
    HdrWordField.hdrTailWords_get .fuel (by decide) c s
  rwa [show 32 + 8 * 17 = 168 from rfl, hg] at h

@[scoped c0_store] theorem store_k6fr_fuel (v : BitVec 64) (hm : (FullK6Frame c L s ⋆ R) m) :
    storeOk m i64 (c.hdr + 168) ∧
      (FullK6Frame c L { s with core := { s.core with fuel := v } } ⋆ R)
        (storeMem m i64 (c.hdr + 168) v) := fullK6Frame_fuel_store v hm

@[scoped c0_load] theorem load_k6hdrTail_scratch_cap
    (hm : (array64 (c.hdr + 32) (hdrTailWords c s) ⋆ R) m) :
    loadVal m i64 (c.hdr + 928) = some (BitVec.ofNat 64 c.scratch_cap) := by
  have h := loadVal_array64 (i := 112) (by rw [hdrTailWords_length]; decide) hm
  have hg : (hdrTailWords c s)[112] = BitVec.ofNat 64 c.scratch_cap :=
    HdrWordField.hdrTailWords_get .scratch_cap (by decide) c s
  rwa [show c.hdr + (32 : BitVec 64) + BitVec.ofNat 64 (8 * 112) = c.hdr + 928 from
    ptr_add_ofNat c.hdr 32 896, hg] at h

@[scoped c0_load] theorem load_k6hdrTail_scratch_buf
    (hm : (array64 (c.hdr + 32) (hdrTailWords c s) ⋆ R) m) :
    loadVal m i64 (c.hdr + 920) = some c.pScratchBuf := by
  have h := loadVal_array64 (i := 111) (by rw [hdrTailWords_length]; decide) hm
  have hg : (hdrTailWords c s)[111] = c.pScratchBuf :=
    HdrWordField.hdrTailWords_get .scratch_buf_ptr (by decide) c s
  rwa [show c.hdr + (32 : BitVec 64) + BitVec.ofNat 64 (8 * 111) = c.hdr + 920 from
    ptr_add_ofNat c.hdr 32 888, hg] at h

@[scoped c0_load] theorem load_k6hdrTail_glue_used
    (hm : (array64 (c.hdr + 32) (hdrTailWords c s) ⋆ R) m) :
    loadVal m i64 (c.hdr + 432) = some c.pGlueUsed := by
  have h := loadVal_array64 (i := 50) (by rw [hdrTailWords_length]; decide) hm
  have hg : (hdrTailWords c s)[50] = c.pGlueUsed :=
    HdrWordField.hdrTailWords_get .glue_used_ptr (by decide) c s
  rwa [show c.hdr + (32 : BitVec 64) + BitVec.ofNat 64 (8 * 50) = c.hdr + 432 from
    ptr_add_ofNat c.hdr 32 400, hg] at h

@[scoped c0_load] theorem load_k6fr_glue_used (hm : (FullK6Frame c L s ⋆ R) m) :
    loadVal m i64 (c.hdr + 432) = some c.pGlueUsed := by
  have h := fullK6Frame_hdrGet 50 (by decide) hm
  have hg : (hdrTailWords c s)[50] = c.pGlueUsed :=
    HdrWordField.hdrTailWords_get .glue_used_ptr (by decide) c s
  rwa [show 32 + 8 * 50 = 432 from rfl, hg] at h

@[scoped c0_load] theorem load_k6arr32_z0 {a : BitVec 64} {xs : List (BitVec 32)}
    (hi : 0 < xs.length) (hm : (array (t := i32) a xs ⋆ R) m) :
    loadVal m i32 a = some xs[0] := by
  have h := loadVal_array (t := i32) (a := a) (xs := xs) (i := 0) (by decide) hi hm
  simpa [show (i32 : Ty).bytes * 0 = 0 from rfl] using h

@[scoped c0_load] theorem load_k6arr32_z1 {a : BitVec 64} {xs : List (BitVec 32)}
    (hi : 1 < xs.length) (hm : (array (t := i32) a xs ⋆ R) m) :
    loadVal m i32 (a + BitVec.ofNat 64 1 * 4) = some xs[1] := by
  have h := loadVal_array (t := i32) (a := a) (xs := xs) (i := 1) (by decide) hi hm
  rw [show BitVec.ofNat 64 ((i32 : Ty).bytes * 1) = BitVec.ofNat 64 1 * 4 from rfl] at h
  exact h

@[scoped c0_load] theorem load_k6arr32_u32 {a : BitVec 64} {i : BitVec 32} {xs : List (BitVec 32)}
    (hi : i.toNat < xs.length) (hm : (array (t := i32) a xs ⋆ R) m) :
    loadVal m i32 (a + i.setWidth 64 * 4) = some xs[i.toNat] := by
  have h := loadVal_array (t := i32) (a := a) (xs := xs) (i := i.toNat) (by decide) hi hm
  have hptr : a + i.setWidth 64 * 4 = a + BitVec.ofNat 64 (4 * i.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
  rw [hptr]; simpa [show (i32 : Ty).bytes = 4 from rfl] using h

@[scoped c0_load] theorem load_k6arr32_u64 {a i : BitVec 64} {xs : List (BitVec 32)}
    (hi : i.toNat < xs.length) (_hlt : i.toNat < 2 ^ 60)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    loadVal m i32 (a + i * 4) = some xs[i.toNat] := by
  have h := loadVal_array (t := i32) (a := a) (xs := xs) (i := i.toNat) (by decide) hi hm
  have hptr : a + i * 4 = a + BitVec.ofNat 64 (4 * i.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
  rw [hptr]; simpa [show (i32 : Ty).bytes = 4 from rfl] using h

@[scoped c0_store] theorem store_k6arr32_u64 {a i : BitVec 64} {xs : List (BitVec 32)}
    (v : BitVec 32) (hi : i.toNat < xs.length) (_hlt : i.toNat < 2 ^ 60)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    storeOk m i32 (a + i * 4) ∧
      (array (t := i32) a (xs.set i.toNat v) ⋆ R) (storeMem m i32 (a + i * 4) v) := by
  have h := store_array (t := i32) (a := a) (xs := xs) (i := i.toNat) v (by decide) hi hm
  have hptr : a + i * 4 = a + BitVec.ofNat 64 (4 * i.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
  rw [hptr]; simpa [show (i32 : Ty).bytes = 4 from rfl] using h

end FrameAccess

@[expose] def szV (E : K6Sub) : Nat := E.effV
@[expose] def sz2V (E : K6Sub) : Nat := 2 * E.effV
@[expose] def szCl (E : K6Sub) : Nat := E.maxCl
@[expose] def sz2Cl (E : K6Sub) : Nat := 2 * E.maxCl
@[expose] def szAr (E : K6Sub) : Nat := E.acap

private meta def elabK6Cmd (tag src : String) : Lean.Elab.Command.CommandElabM Unit := do
  match Lean.Parser.runParserCategory (← Lean.getEnv) `command src tag with
  | .ok stx => Lean.Elab.Command.elabCommand stx
  | .error err => throwError "{tag}: generated code failed to parse: {err}\n{src}"

local elab "gen_k6_mem_access!" : command => do
  let hdrFields : List (String × Nat) :=
    [ ("nv", 0), ("nc", 1), ("lvl", 2), ("prop", 3), ("trl_end", 4), ("unass", 5), ("incons", 6)
    , ("qfirst", 7), ("qlast", 8), ("qsearch", 9), ("qstamp", 10), ("ticks", 11)
    , ("tick_lim", 12), ("alen", 13), ("acap", 14), ("nassump", 15), ("nkl", 16), ("nana", 17)
    , ("status", 18), ("phase", 19), ("openCnt", 20), ("max_v", 21), ("max_orig", 22)
    , ("max_cl", 23), ("neq", 24) ]
  for (fld, idx) in hdrFields do
    let lsrc :=
      s!"@[scoped c0_load] theorem load_k6_{fld} " ++
      "{E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop} {m : Mem 64} " ++
      s!"(hm : (K6MemA E kPtr ks ⋆ R) m) :\n" ++
      s!"    loadVal m i32 (kPtr + BitVec.ofNat 64 {idx} * 4) = some ks.{fld} :=\n" ++
      s!"  k6HdrGet {idx} (by decide) ks.{fld} (fun _ => rfl) hm"
    let ssrc :=
      s!"@[scoped c0_store] theorem store_k6_{fld} (v : BitVec 32) " ++
      "{E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop} {m : Mem 64} " ++
      s!"(hm : (K6MemA E kPtr ks ⋆ R) m) :\n" ++
      s!"    storeOk m i32 (kPtr + BitVec.ofNat 64 {idx} * 4) ∧\n" ++
      s!"      (K6MemA E kPtr (ks.putHdr .{fld} v) ⋆ R)\n" ++
      s!"        (storeMem m i32 (kPtr + BitVec.ofNat 64 {idx} * 4) v) :=\n" ++
      s!"  k6HdrPut .{fld} {idx} v (by decide) rfl rfl hm"
    elabK6Cmd s!"load_k6_{fld}" lsrc
    elabK6Cmd s!"store_k6_{fld}" ssrc
  let arrFields : List (String × Nat × String × String × String) :=
    [ ("lvlArr",    1,  "K6Sub.oLvl",      "szV",   "lvlArr_len")
    , ("rsn",       2,  "K6Sub.oRsn",      "szV",   "rsn_len")
    , ("qprev",     3,  "K6Sub.oQPrev",    "szV",   "qprev_len")
    , ("qnext",     4,  "K6Sub.oQNext",    "szV",   "qnext_len")
    , ("qstampArr", 5,  "K6Sub.oQStamp",   "szV",   "qstampArr_len")
    , ("trl",       6,  "K6Sub.oTrl",      "szV",   "trl_len")
    , ("flags",     7,  "K6Sub.oFlags",    "szV",   "flags_len")
    , ("ana",       8,  "K6Sub.oAna",      "szV",   "ana_len")
    , ("kl",        9,  "K6Sub.oKl",       "szV",   "kl_len")
    , ("assump",    10, "K6Sub.oAssump",   "szV",   "assump_len")
    , ("whead",     12, "K6Sub.oWHead",    "sz2V",  "whead_len")
    , ("clOff",     14, "K6Sub.oClOff",    "szCl",  "clOff_len")
    , ("clSz",      15, "K6Sub.oClSz",     "szCl",  "clSz_len")
    , ("arena",     16, "K6Sub.oArena",    "szAr",  "arena_len") ]
  for (fld, leaf, oFn, szFn, lenFn) in arrFields do
    let bdPf :=
      if szFn == "szAr" then "have := E.hacap; unfold szAr dimacsBound at *; omega"
      else if szFn == "szCl" || szFn == "sz2Cl" then
        s!"have := E.maxCl_bounds; unfold {szFn} at *; omega"
      else s!"have := E.effV_bounds; unfold {szFn} at *; omega"
    let lsrc :=
      s!"@[scoped c0_load] theorem load_k6_{fld} " ++
      "{E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop} {m : Mem 64} " ++
      "{i : BitVec 32} " ++
      s!"(hi : i.toNat < {szFn} E) (hm : (K6MemA E kPtr ks ⋆ R) m) :\n" ++
      s!"    loadVal m i32 ((kPtr + BitVec.ofNat 64 (4 * {oFn} E)) + i.setWidth 64 * 4) =\n" ++
      s!"      some (ks.{fld}[i.toNat]?.getD 0#32) :=\n" ++
      s!"  k6ArrGetBase (k6Path {leaf}) ({oFn} E) ({szFn} E) ks.{fld} (fun h => h.{lenFn}) rfl " ++
      s!"(by {bdPf}) hi hm"
    let ssrc :=
      s!"@[scoped c0_store] theorem store_k6_{fld} " ++
      "{E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop} {m : Mem 64} " ++
      "(v : BitVec 32) {i : BitVec 32} " ++
      s!"(hi : i.toNat < {szFn} E) (hm : (K6MemA E kPtr ks ⋆ R) m) :\n" ++
      s!"    storeOk m i32 ((kPtr + BitVec.ofNat 64 (4 * {oFn} E)) + i.setWidth 64 * 4) ∧\n" ++
      s!"      (K6MemA E kPtr (ks.putArr .{fld} i.toNat v) ⋆ R)\n" ++
      s!"        (storeMem m i32 ((kPtr + BitVec.ofNat 64 (4 * {oFn} E)) + i.setWidth 64 * 4) " ++
      s!"v) :=\n" ++
      s!"  k6ArrPutBase (k6Path {leaf}) .{fld} ({oFn} E) ({szFn} E) ks.{fld} " ++
      s!"(fun h => h.{lenFn}) rfl v (by {bdPf}) hi rfl hm"
    elabK6Cmd s!"load_k6_{fld}" lsrc
    elabK6Cmd s!"store_k6_{fld}" ssrc

gen_k6_mem_access!

/-! ### `u8 vals` (leaf 11) and interleaved `wlink` (`wnext`/`wblit`, leaf 13) accessors -/

@[scoped c0_load] theorem load_k6_vals
    {E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop} {m : Mem 64}
    {i : BitVec 32} (hi : i.toNat < sz2V E) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i8 ((kPtr + BitVec.ofNat 64 (4 * E.oVals)) + i.setWidth 64) =
      some (ks.vals[i.toNat]?.getD 0#8) := by
  obtain ⟨hsh, hm'⟩ := k6MemA_to_mem hm
  have hi' : i.toNat < ks.vals.length := by rw [hsh.vals_len]; exact hi
  rw [List.getElem?_eq_getElem hi', Option.getD_some]
  exact sepTree_arr_get_byte_u32 (t := K6Tree E kPtr ks) (p := k6Path 11) rfl hi' hm'

@[scoped c0_store] theorem store_k6_vals (v : BitVec 8)
    {E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop} {m : Mem 64}
    {i : BitVec 32} (hi : i.toNat < sz2V E) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i8 ((kPtr + BitVec.ofNat 64 (4 * E.oVals)) + i.setWidth 64) ∧
      (K6MemA E kPtr (ks.putVal i.toNat v) ⋆ R)
        (storeMem m i8 ((kPtr + BitVec.ofNat 64 (4 * E.oVals)) + i.setWidth 64) v) := by
  obtain ⟨hsh, hm'⟩ := k6MemA_to_mem hm
  have hi' : i.toNat < ks.vals.length := by rw [hsh.vals_len]; exact hi
  obtain ⟨hok, hst⟩ :=
    sepTree_arr_put_byte_u32 (t := K6Tree E kPtr ks) (p := k6Path 11) rfl v hi' rfl hm'
  exact ⟨hok, k6Mem_to_amem (hsh.putVal i.toNat v) hst⟩

@[scoped c0_load] theorem load_k6_wlink_even
    {E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop} {m : Mem 64}
    {w : BitVec 32} (hw : w.toNat < sz2Cl E) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32 ((kPtr + BitVec.ofNat 64 (4 * E.oWLink)) + (w <<< (1 : Nat)).setWidth 64 * 4) =
      some (ks.wnext[w.toNat]?.getD 0#32) := by
  obtain ⟨hsh, hm'⟩ := k6MemA_to_mem hm
  have hmc := E.maxCl_bounds
  have hw_len : w.toNat < ks.wnext.length := by rw [hsh.wnext_len]; exact hw
  have hwl_eq : ks.wnext.length = ks.wblit.length := hsh.wnext_len.trans hsh.wblit_len.symm
  have h2w : (w <<< (1 : Nat)).toNat = 2 * w.toNat := by unfold sz2Cl at hw; bv_omega
  have hi' : 2 * w.toNat < (k6Interleave ks.wnext ks.wblit).length := by
    rw [k6Interleave_length hwl_eq]; omega
  rw [show (w <<< (1 : Nat)).setWidth 64 = BitVec.ofNat 64 (2 * w.toNat) from by
        apply BitVec.eq_of_toNat_eq; simp [h2w],
    k6_ptr_nat_mul4 _ (2 * w.toNat) (by unfold sz2Cl at hw; omega)]
  have hg := sepTree_arr_get (t := K6Tree E kPtr ks) (p := k6Path 13) rfl (by decide) hi' hm'
  rw [k6Interleave_getElem_even hwl_eq hw_len,
    ← Option.getD_some (a := ks.wnext[w.toNat]) (b := 0#32),
    ← List.getElem?_eq_getElem hw_len] at hg
  exact hg

@[scoped c0_load] theorem load_k6_wlink_odd
    {E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop} {m : Mem 64}
    {w : BitVec 32} (hw : w.toNat < sz2Cl E) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32
        ((kPtr + BitVec.ofNat 64 (4 * E.oWLink)) + ((w <<< (1 : Nat)) + 1#32).setWidth 64 * 4) =
      some (ks.wblit[w.toNat]?.getD 0#32) := by
  obtain ⟨hsh, hm'⟩ := k6MemA_to_mem hm
  have hmc := E.maxCl_bounds
  have hw_len : w.toNat < ks.wnext.length := by rw [hsh.wnext_len]; exact hw
  have hwb_len : w.toNat < ks.wblit.length := by rw [hsh.wblit_len]; exact hw
  have hwl_eq : ks.wnext.length = ks.wblit.length := hsh.wnext_len.trans hsh.wblit_len.symm
  have h2w1 : ((w <<< (1 : Nat)) + 1#32).toNat = 2 * w.toNat + 1 := by unfold sz2Cl at hw; bv_omega
  have hi' : 2 * w.toNat + 1 < (k6Interleave ks.wnext ks.wblit).length := by
    rw [k6Interleave_length hwl_eq]; omega
  rw [show ((w <<< (1 : Nat)) + 1#32).setWidth 64 = BitVec.ofNat 64 (2 * w.toNat + 1) from by
        apply BitVec.eq_of_toNat_eq; simp [h2w1],
    k6_ptr_nat_mul4 _ (2 * w.toNat + 1) (by unfold sz2Cl at hw; omega)]
  have hg := sepTree_arr_get (t := K6Tree E kPtr ks) (p := k6Path 13) rfl (by decide) hi' hm'
  rw [k6Interleave_getElem_odd hwl_eq hw_len,
    ← Option.getD_some (a := ks.wblit[w.toNat]) (b := 0#32),
    ← List.getElem?_eq_getElem hwb_len] at hg
  exact hg

@[scoped c0_store] theorem store_k6_wlink_even (v : BitVec 32)
    {E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop} {m : Mem 64}
    {w : BitVec 32} (hw : w.toNat < sz2Cl E) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32 ((kPtr + BitVec.ofNat 64 (4 * E.oWLink)) + (w <<< (1 : Nat)).setWidth 64 * 4) ∧
      (K6MemA E kPtr (ks.putArr .wnext w.toNat v) ⋆ R)
        (storeMem m i32
          ((kPtr + BitVec.ofNat 64 (4 * E.oWLink)) + (w <<< (1 : Nat)).setWidth 64 * 4) v) := by
  obtain ⟨hsh, hm'⟩ := k6MemA_to_mem hm
  have hmc := E.maxCl_bounds
  have hw_len : w.toNat < ks.wnext.length := by rw [hsh.wnext_len]; exact hw
  have hwl_eq : ks.wnext.length = ks.wblit.length := hsh.wnext_len.trans hsh.wblit_len.symm
  have h2w : (w <<< (1 : Nat)).toNat = 2 * w.toNat := by unfold sz2Cl at hw; bv_omega
  have hi' : 2 * w.toNat < (k6Interleave ks.wnext ks.wblit).length := by
    rw [k6Interleave_length hwl_eq]; omega
  rw [show (w <<< (1 : Nat)).setWidth 64 = BitVec.ofNat 64 (2 * w.toNat) from by
        apply BitVec.eq_of_toNat_eq; simp [h2w],
    k6_ptr_nat_mul4 _ (2 * w.toNat) (by unfold sz2Cl at hw; omega)]
  have heq : ((K6Tree E kPtr ks).set (k6Path 13)
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        ((k6Interleave ks.wnext ks.wblit).set (2 * w.toNat) v))).eval =
      K6Mem E kPtr (ks.putArr .wnext w.toNat v) := by
    rw [k6Interleave_set_even v hwl_eq hw_len]; rfl
  obtain ⟨hok, hst⟩ := sepTree_arr_put (t := K6Tree E kPtr ks) (p := k6Path 13) rfl (by decide) v
    hi' heq hm'
  exact ⟨hok, k6Mem_to_amem (hsh.putArr .wnext w.toNat v) hst⟩

@[scoped c0_store] theorem store_k6_wlink_odd (v : BitVec 32)
    {E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop} {m : Mem 64}
    {w : BitVec 32} (hw : w.toNat < sz2Cl E) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32
        ((kPtr + BitVec.ofNat 64 (4 * E.oWLink)) + ((w <<< (1 : Nat)) + 1#32).setWidth 64 * 4) ∧
      (K6MemA E kPtr (ks.putArr .wblit w.toNat v) ⋆ R)
        (storeMem m i32
          ((kPtr + BitVec.ofNat 64 (4 * E.oWLink)) +
            ((w <<< (1 : Nat)) + 1#32).setWidth 64 * 4) v) := by
  obtain ⟨hsh, hm'⟩ := k6MemA_to_mem hm
  have hmc := E.maxCl_bounds
  have hw_len : w.toNat < ks.wnext.length := by rw [hsh.wnext_len]; exact hw
  have hwl_eq : ks.wnext.length = ks.wblit.length := hsh.wnext_len.trans hsh.wblit_len.symm
  have h2w1 : ((w <<< (1 : Nat)) + 1#32).toNat = 2 * w.toNat + 1 := by unfold sz2Cl at hw; bv_omega
  have hi' : 2 * w.toNat + 1 < (k6Interleave ks.wnext ks.wblit).length := by
    rw [k6Interleave_length hwl_eq]; omega
  rw [show ((w <<< (1 : Nat)) + 1#32).setWidth 64 = BitVec.ofNat 64 (2 * w.toNat + 1) from by
        apply BitVec.eq_of_toNat_eq; simp [h2w1],
    k6_ptr_nat_mul4 _ (2 * w.toNat + 1) (by unfold sz2Cl at hw; omega)]
  have heq : ((K6Tree E kPtr ks).set (k6Path 13)
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        ((k6Interleave ks.wnext ks.wblit).set (2 * w.toNat + 1) v))).eval =
      K6Mem E kPtr (ks.putArr .wblit w.toNat v) := by
    rw [k6Interleave_set_odd v hwl_eq hw_len]; rfl
  obtain ⟨hok, hst⟩ := sepTree_arr_put (t := K6Tree E kPtr ks) (p := k6Path 13) rfl (by decide) v
    hi' heq hm'
  exact ⟨hok, k6Mem_to_amem (hsh.putArr .wblit w.toNat v) hst⟩

@[scoped c0_load] theorem load_k6_nv_base
    {E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (K6MemA E kPtr ks ⋆ R) m) : loadVal m i32 kPtr = some ks.nv := by
  simpa using load_k6_nv hm

@[scoped c0_store] theorem store_k6_nv_base (v : BitVec 32)
    {E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32 kPtr ∧ (K6MemA E kPtr (ks.putHdr .nv v) ⋆ R) (storeMem m i32 kPtr v) := by
  simpa using store_k6_nv v hm

section ExtraK6Access
variable {E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop} {m : Mem 64}

@[scoped c0_load] theorem load_k6_kl0 (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32 ((kPtr + BitVec.ofNat 64 (4 * E.oKl)) + (0#32).setWidth 64 * 4) =
      some (ks.kl[0]?.getD 0#32) :=
  load_k6_kl (i := 0#32) (by unfold szV; have := E.effV_bounds; bv_omega) hm

@[scoped c0_store] theorem store_k6_kl0 (v : BitVec 32) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32 ((kPtr + BitVec.ofNat 64 (4 * E.oKl)) + (0#32).setWidth 64 * 4) ∧
      (K6MemA E kPtr (ks.putArr .kl 0 v) ⋆ R)
        (storeMem m i32 ((kPtr + BitVec.ofNat 64 (4 * E.oKl)) + (0#32).setWidth 64 * 4) v) :=
  store_k6_kl v (i := 0#32) (by unfold szV; have := E.effV_bounds; bv_omega) hm

@[scoped c0_load] theorem load_k6_kl1 (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32 ((kPtr + BitVec.ofNat 64 (4 * E.oKl)) + (1#32).setWidth 64 * 4) =
      some (ks.kl[1]?.getD 0#32) :=
  load_k6_kl (i := 1#32) (by unfold szV; have := E.effV_bounds; bv_omega) hm

@[scoped c0_store] theorem store_k6_kl1 (v : BitVec 32) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32 ((kPtr + BitVec.ofNat 64 (4 * E.oKl)) + (1#32).setWidth 64 * 4) ∧
      (K6MemA E kPtr (ks.putArr .kl 1 v) ⋆ R)
        (storeMem m i32 ((kPtr + BitVec.ofNat 64 (4 * E.oKl)) + (1#32).setWidth 64 * 4) v) :=
  store_k6_kl v (i := 1#32) (by unfold szV; have := E.effV_bounds; bv_omega) hm

@[scoped c0_load] theorem load_k6_assump0 (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32 ((kPtr + BitVec.ofNat 64 (4 * E.oAssump)) + (0#32).setWidth 64 * 4) =
      some (ks.assump[0]?.getD 0#32) :=
  load_k6_assump (i := 0#32) (by unfold szV; have := E.effV_bounds; bv_omega) hm

@[scoped c0_store] theorem store_k6_assump0 (v : BitVec 32) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32 ((kPtr + BitVec.ofNat 64 (4 * E.oAssump)) + (0#32).setWidth 64 * 4) ∧
      (K6MemA E kPtr (ks.putArr .assump 0 v) ⋆ R)
        (storeMem m i32
          ((kPtr + BitVec.ofNat 64 (4 * E.oAssump)) + (0#32).setWidth 64 * 4) v) :=
  store_k6_assump v (i := 0#32) (by unfold szV; have := E.effV_bounds; bv_omega) hm

@[scoped c0_load] theorem load_k6_trl_sub1 {te : BitVec 32} (hpos : 0 < te.toNat)
    (hi : te.toNat - 1 < E.effV) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32 ((kPtr + BitVec.ofNat 64 (4 * E.oTrl)) + (te - 1#32).setWidth 64 * 4) =
      some (ks.trl[te.toNat - 1]?.getD 0#32) := by
  have hsub : (te - 1#32).toNat = te.toNat - 1 := by bv_omega
  simpa [hsub] using load_k6_trl (i := te - 1#32) (by unfold szV; rw [hsub]; exact hi) hm

@[scoped c0_store] theorem store_k6_qnext_sub1 (v : BitVec 32) {nv : BitVec 32}
    (hpos : 0 < nv.toNat) (hi : nv.toNat - 1 < E.effV) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32 ((kPtr + BitVec.ofNat 64 (4 * E.oQNext)) + (nv - 1#32).setWidth 64 * 4) ∧
      (K6MemA E kPtr (ks.putArr .qnext (nv.toNat - 1) v) ⋆ R)
        (storeMem m i32
          ((kPtr + BitVec.ofNat 64 (4 * E.oQNext)) + (nv - 1#32).setWidth 64 * 4) v) := by
  have hsub : (nv - 1#32).toNat = nv.toNat - 1 := by bv_omega
  simpa [hsub] using store_k6_qnext v (i := nv - 1#32) (by unfold szV; rw [hsub]; exact hi) hm

@[scoped c0_load] theorem load_k6_arena_off {off j : BitVec 32}
    (hwrap : off.toNat + j.toNat < 2 ^ 32) (hi : off.toNat + j.toNat < E.acap)
    (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32 ((kPtr + BitVec.ofNat 64 (4 * E.oArena)) + (off + j).setWidth 64 * 4) =
      some (ks.arena[off.toNat + j.toNat]?.getD 0#32) := by
  have hoj : (off + j).toNat = off.toNat + j.toNat := by bv_omega
  simpa [hoj] using load_k6_arena (i := off + j) (by unfold szAr; rw [hoj]; exact hi) hm

@[scoped c0_store] theorem store_k6_arena_off (v : BitVec 32) {off j : BitVec 32}
    (hwrap : off.toNat + j.toNat < 2 ^ 32) (hi : off.toNat + j.toNat < E.acap)
    (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32 ((kPtr + BitVec.ofNat 64 (4 * E.oArena)) + (off + j).setWidth 64 * 4) ∧
      (K6MemA E kPtr (ks.putArr .arena (off.toNat + j.toNat) v) ⋆ R)
        (storeMem m i32
          ((kPtr + BitVec.ofNat 64 (4 * E.oArena)) + (off + j).setWidth 64 * 4) v) := by
  have hoj : (off + j).toNat = off.toNat + j.toNat := by bv_omega
  simpa [hoj] using store_k6_arena v (i := off + j) (by unfold szAr; rw [hoj]; exact hi) hm

end ExtraK6Access

@[scoped bv_c0] theorem putHdr_nv (ks : K6State) (v : BitVec 32) : (ks.putHdr .nv v).nv = v := rfl
@[scoped bv_c0] theorem putHdr_nc (ks : K6State) (v : BitVec 32) : (ks.putHdr .nc v).nc = v := rfl
@[scoped bv_c0] theorem putHdr_lvl (ks : K6State) (v : BitVec 32) :
    (ks.putHdr .lvl v).lvl = v := rfl
@[scoped bv_c0] theorem putHdr_prop (ks : K6State) (v : BitVec 32) :
    (ks.putHdr .prop v).prop = v := rfl
@[scoped bv_c0] theorem putHdr_trl_end (ks : K6State) (v : BitVec 32) :
    (ks.putHdr .trl_end v).trl_end = v := rfl
@[scoped bv_c0] theorem putHdr_unass (ks : K6State) (v : BitVec 32) :
    (ks.putHdr .unass v).unass = v := rfl
@[scoped bv_c0] theorem putHdr_incons (ks : K6State) (v : BitVec 32) :
    (ks.putHdr .incons v).incons = v := rfl
@[scoped bv_c0] theorem putHdr_ticks (ks : K6State) (v : BitVec 32) :
    (ks.putHdr .ticks v).ticks = v := rfl
@[scoped bv_c0] theorem putHdr_tick_lim (ks : K6State) (v : BitVec 32) :
    (ks.putHdr .tick_lim v).tick_lim = v := rfl
@[scoped bv_c0] theorem putHdr_openCnt (ks : K6State) (v : BitVec 32) :
    (ks.putHdr .openCnt v).openCnt = v := rfl
@[scoped bv_c0] theorem putHdr_nkl (ks : K6State) (v : BitVec 32) :
    (ks.putHdr .nkl v).nkl = v := rfl
@[scoped bv_c0] theorem putHdr_nana (ks : K6State) (v : BitVec 32) :
    (ks.putHdr .nana v).nana = v := rfl

scoped macro "k6_field" : tactic => `(tactic|
  simp only [K6State.putHdr, K6State.putArr, K6State.putVal, reduceCtorEq, ite_true, ite_false])

scoped macro "k6_ext" : tactic => `(tactic|
  (apply k6State_ext <;> (k6_field; try rfl)))

end K6MemATactics

namespace K6PtrTactics

theorem k6_bv32_zero : (0 : BitVec 32) = 0#32 := rfl
theorem k6_bv32_one : (1 : BitVec 32) = 1#32 := rfl
theorem k6_bv32_two : (2 : BitVec 32) = 2#32 := rfl
theorem k6_bv8_zero : (0 : BitVec 8) = 0#8 := rfl
theorem k6_bv8_one : (1 : BitVec 8) = 1#8 := rfl
theorem k6_bv8_two : (2 : BitVec 8) = 2#8 := rfl

theorem k6_mv32_toNat (L : K6Layout) : L.mv32.toNat = L.maxV := by
  have hm := L.hmaxV; unfold K6Layout.mv32
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem k6_sub_mv32_toNat (E : K6Sub) : E.mv32.toNat = E.effV := by
  have he := E.effV_bounds; unfold K6Sub.mv32
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem k6_sub_mc32_toNat (E : K6Sub) : E.mc32.toNat = E.maxCl := by
  have hm := E.maxCl_bounds; unfold K6Sub.mc32
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end K6PtrTactics

end LeanQbe.T.Examples.Kissat.Proof.Kitten

end
