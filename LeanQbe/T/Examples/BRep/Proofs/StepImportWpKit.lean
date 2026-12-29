/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.StepImport
public import LeanQbe.T.Examples.BRep.Spec.StepImport
public import LeanQbe.T.Examples.BRep.Proofs.StepImportMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportGraphMath
public import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Shared FrameCalc V2.10 BitVec, Read-Only Buffer & Scene-Array Kit
  (`BRep/Proofs/StepImportWpKit.lean`)

Reusable 0-heartbeat proof primitives for all `35` functions of `BRep/Src/StepImport.lean`
(`<= std3`, `0 sorry`, `100% #assert_std3`):
* `BitVec 64` / `BitVec 32` / `BitVec 8` arithmetic, packing, and sign lemmas.
* Read-only `wp` load rules for `StepImpBufAt`, `StepImpEntsRoAt`, and `StepImpIdxRoAt`.
* `region` ↔ `cell64` / `stepImpCell32` / `StepImpVec3At` / `StepImpAx2At` / `StepImpSurfAt` /
  `StepImpEdgeAt` / `StepImpVertAt` / `StepImpFaceAt` / `StepImpShellAt` / `StepImpSolidAt` /
  `StepImpXformAt` conversions.
* `StepImpRecArray` slot allocation, append, and fail-closed rollback to `region`, plus
  `StepImpSceneOutAt` ↔ `StepImpSceneOutRaw` bridges.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs.StepImpKit

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. BitVec & Bounds Helpers -/

public theorem si_maxLen_lt : stepImpMaxLen + 1024 < 2 ^ 64 := by
  unfold stepImpMaxLen; decide

public theorem si_maxEnts_lt : stepImpMaxEnts + 1024 < 2 ^ 64 := by
  unfold stepImpMaxEnts; decide

public theorem si_maxOut_lt : stepImpMaxOut + 1024 < 2 ^ 64 := by
  unfold stepImpMaxOut; decide

public theorem si_bv64_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public theorem si_bv64_add1 {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by c0_grind

public theorem si_bv64_add2 {x : BitVec 64} (h : x.toNat + 2 < 2 ^ 64) :
    (x + 2).toNat = x.toNat + 2 := by c0_grind

public theorem si_bv64_add3 {x : BitVec 64} (h : x.toNat + 3 < 2 ^ 64) :
    (x + 3).toNat = x.toNat + 3 := by c0_grind

public theorem wp_peel_fwd1 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {J : Cont [i64]} {body : Tup Cont [[i64]] → Expr Val Cont rs}
    (hBody : ∀ (Js : Tup Cont [[i64]]),
      (∀ (v : BitVec 64) (m' : Mem 64), J (v, PUnit.unit) m' → Js.1 (v, PUnit.unit) m') →
      wp Γ Q X (body Js) m) :
    wp Γ Q X (Expr.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun (p : Tup Val [i64]) => Expr.jump J (Arg.var p.1, PUnit.unit))
        Blocks.nil) body) m :=
  fun Js ⟨hJs, _⟩ => hBody Js (fun v m' h => hJs (v, PUnit.unit) m' h)

public theorem wp_peel_fwd2 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {J : Cont [i64, i64]} {body : Tup Cont [[i64, i64]] → Expr Val Cont rs}
    (hBody : ∀ (Js : Tup Cont [[i64, i64]]),
      (∀ (v1 v2 : BitVec 64) (m' : Mem 64),
        J (v1, v2, PUnit.unit) m' → Js.1 (v1, v2, PUnit.unit) m') →
      wp Γ Q X (body Js) m) :
    wp Γ Q X (Expr.group (sig := [[i64, i64]])
      (fun _ => Blocks.cons
        (fun (p : Tup Val [i64, i64]) => Expr.jump J (Arg.var p.1, Arg.var p.2.1, PUnit.unit))
        Blocks.nil) body) m :=
  fun Js ⟨hJs, _⟩ => hBody Js (fun v1 v2 m' h => hJs (v1, v2, PUnit.unit) m' h)

public theorem si_bv8_zext64_toNat (b : BitVec 8) :
    (BitVec.setWidth 64 b).toNat = b.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))]

public theorem si_bv32_zext64_toNat (w : BitVec 32) :
    (BitVec.setWidth 64 w).toNat = w.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans w.isLt (by decide))]

public theorem si_bv64_to32_eq {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    BitVec.setWidth 32 x = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public theorem si_bv64_ne_err {p : BitVec 64} {n : Nat}
    (hp : p.toNat ≤ n) (hMax : n ≤ stepImpMaxLen) : p ≠ stepImpErr := by
  intro hE; subst hE
  have h1 : stepImpErr.toNat = 0xFFFFFFFFFFFFFFFF := rfl
  have h2 : stepImpMaxLen = 0x04000000 := rfl
  omega

public theorem si_bv64_ofNat_ne_err {p n : Nat}
    (hp : p ≤ n) (hMax : n ≤ stepImpMaxLen) : BitVec.ofNat 64 p ≠ stepImpErr := by
  apply si_bv64_ne_err (n := n) _ hMax
  rw [si_bv64_ofNat_toNat (by unfold stepImpMaxLen at hMax; omega)]; exact hp

public theorem si_bv64_pack_shr {s : Nat} (hs : s < 64) (x b : BitVec 64)
    (hx : x.toNat < 2 ^ (64 - s)) (hb : b.toNat < 2 ^ s) :
    ((x <<< s ||| b) >>> BitVec.ofNat 64 s).toNat = x.toNat := by
  have hMod : (BitVec.ofNat 64 s).toNat = s := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hEq : (x <<< s ||| b) >>> BitVec.ofNat 64 s = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((x <<< s ||| b) >>> (BitVec.ofNat 64 s).toNat).getLsbD i = x.getLsbD i
    rw [hMod, BitVec.getLsbD_ushiftRight]
    by_cases hlt : s + i < 64
    · rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      have hge : ¬ (s + i < s) := by omega
      have hb0 : b.getLsbD (s + i) = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hb0]; simp [hlt, hge]
    · have hx0 : x.getLsbD i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      have hL : (x <<< s ||| b).getLsbD (s + i) = false :=
        BitVec.getLsbD_of_ge (x <<< s ||| b) (s + i) (by omega)
      rw [hL, hx0]
  rw [hEq]

public theorem si_bv64_pack_lo {s : Nat} (_hs : s < 64) (x b : BitVec 64)
    (hb : b.toNat < 2 ^ s) :
    ((x <<< s ||| b) &&& BitVec.ofNat 64 (2 ^ s - 1)).toNat = b.toNat := by
  have hEq : (x <<< s ||| b) &&& BitVec.ofNat 64 (2 ^ s - 1) = b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have hMask : (BitVec.ofNat 64 (2 ^ s - 1)).getLsbD i = decide (i < s) := by
      rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp [hi]
    by_cases hlt : i < s
    · simp [hlt, hMask]
    · have hb0 : b.getLsbD i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlt)))
      simp [hlt, hMask, hb0]
  rw [hEq]

public theorem si_bv64_pack32_shr {en id : Nat} (hen : en < 2 ^ 32) (hid : id < 2 ^ 32) :
    (((BitVec.ofNat 64 en <<< (32 : Nat)) ||| BitVec.ofNat 64 id) >>> 32#64).toNat = en := by
  have h := si_bv64_pack_shr (s := 32) (by decide) (BitVec.ofNat 64 en) (BitVec.ofNat 64 id)
    (by rw [si_bv64_ofNat_toNat (by omega)]; exact hen)
    (by rw [si_bv64_ofNat_toNat (by omega)]; exact hid)
  simpa [si_bv64_ofNat_toNat (by omega : en < 2 ^ 64)] using h

public theorem si_bv64_pack32_lo {en id : Nat} (hid : id < 2 ^ 32) :
    (((BitVec.ofNat 64 en <<< (32 : Nat)) ||| BitVec.ofNat 64 id) &&& 0xFFFFFFFF#64).toNat =
      id := by
  have h := si_bv64_pack_lo (s := 32) (by decide) (BitVec.ofNat 64 en) (BitVec.ofNat 64 id)
    (by rw [si_bv64_ofNat_toNat (by omega)]; exact hid)
  simpa [si_bv64_ofNat_toNat (by omega : id < 2 ^ 64)] using h

public theorem si_bv64_pack2_shr {en b : Nat} (hen : en < 2 ^ 62) (hb : b < 4) :
    (((BitVec.ofNat 64 en <<< (2 : Nat)) ||| BitVec.ofNat 64 b) >>> 2#64).toNat = en := by
  have h := si_bv64_pack_shr (s := 2) (by decide) (BitVec.ofNat 64 en) (BitVec.ofNat 64 b)
    (by rw [si_bv64_ofNat_toNat (by omega)]; exact hen)
    (by rw [si_bv64_ofNat_toNat (by omega)]; exact hb)
  simpa [si_bv64_ofNat_toNat (by omega : en < 2 ^ 64)] using h

public theorem si_bv64_pack2_bit1 {en b : Nat} (_hen : en < 2 ^ 62) (hb : b ≤ 1) :
    ((((BitVec.ofNat 64 en <<< (2 : Nat)) |||
        (if b = 1 then 3#64 else 1#64)) >>> 1#64) &&& 1#64).toNat = b := by
  have hEq : (((BitVec.ofNat 64 en <<< (2 : Nat)) |||
      (if b = 1 then 3#64 else 1#64)) >>> 1#64) &&& 1#64 = BitVec.ofNat 64 b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and]
    cases i with
    | zero =>
      cases hb0 : b with
      | zero => simp
      | succ b' =>
        have hb1 : b' = 0 := by omega
        subst hb1; simp
    | succ i' =>
      have h1 : (1#64 : BitVec 64).getLsbD (i' + 1) = false := by
        rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_succ]
      have h2 : (BitVec.ofNat 64 b).getLsbD (i' + 1) = false := by
        rw [BitVec.getLsbD_ofNat]
        have hP : 2 ^ 1 ≤ 2 ^ (i' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hLt : b < 2 ^ (i' + 1) := by omega
        simp [Nat.testBit_lt_two_pow hLt]
      rw [h1, Bool.and_false, h2]
  rw [hEq, si_bv64_ofNat_toNat (by omega)]

public theorem si_bv64_byte_load {raw : List UInt8} {i : Nat} (hi : i < raw.length) :
    (BitVec.setWidth 64 (raw[i]'hi).toBitVec).toNat = stepImpByteAt raw i := by
  unfold stepImpByteAt
  rw [si_bv8_zext64_toNat, UInt8.toNat_toBitVec, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

public theorem si_bv64_neg_ofNat {mag : Nat} :
    0#64 - BitVec.ofNat 64 mag = BitVec.ofInt 64 (-(mag : Int)) := by
  rw [BitVec.zero_sub, BitVec.ofInt_neg, BitVec.ofInt_natCast]

public theorem si_bv64_ofInt_natCast (n : Nat) :
    BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n :=
  BitVec.ofInt_natCast 64 n

public theorem si_bv64_ofInt_sub_one (x : Int) :
    BitVec.ofInt 64 x - 1#64 = BitVec.ofInt 64 (x - 1) := by
  rw [BitVec.sub_eq_add_neg, show -(1#64 : BitVec 64) = BitVec.ofInt 64 (-1) from rfl,
    ← BitVec.ofInt_add]; rfl

public theorem si_bv64_ofInt_add_one (x : Int) :
    BitVec.ofInt 64 x + 1#64 = BitVec.ofInt 64 (x + 1) := by
  rw [show (1#64 : BitVec 64) = BitVec.ofInt 64 1 from rfl, ← BitVec.ofInt_add]

public theorem si_bv64_ofInt_toInt {x : Int} (hLo : -(2 ^ 63 : Int) ≤ x) (hHi : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-! ## 2. Read-Only `wp` Load Rules (`StepImpBufAt`, `StepImpEntsRoAt`, `StepImpIdxRoAt`) -/

private theorem loadVal_of_sep_right {t : Ty} {P R : Mem 64 → Prop} {p : BitVec 64} {v : Val t}
    {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → loadVal mR t p = some v) :
    loadVal m t p = some v := by
  rw [sep_comm] at hm
  obtain ⟨mR, hmR, hEq⟩ := sep_extract_eq2 hm
  exact loadVal_frame hEq (hR mR hmR)

public theorem wp_load_buf_byte {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {bufPtr idxBv : BitVec 64} {raw : List UInt8} {k : Val i8 → Expr Val Cont rs}
    (hBuf : StepImpBufAt bufPtr raw m) (hi : idxBv.toNat < raw.length)
    (hk : wp Γ Q X (k (raw[idxBv.toNat]'hi).toBitVec) m) :
    wp Γ Q X (Expr.load (t := i8) (Arg.var (bufPtr + idxBv)) k) m := by
  have hEq : bufPtr + idxBv = bufPtr + BitVec.ofNat 64 idxBv.toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hEq]
  exact ⟨(raw[idxBv.toNat]'hi).toBitVec, hBuf.2 idxBv.toNat hi, hk⟩

public theorem wp_load_buf_byte_ro {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {P R : Mem 64 → Prop} {bufPtr idxBv : BitVec 64} {raw : List UInt8}
    {k : Val i8 → Expr Val Cont rs}
    (hm : (P ⋆ R) m) (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR)
    (hi : idxBv.toNat < raw.length)
    (hk : wp Γ Q X (k (raw[idxBv.toNat]'hi).toBitVec) m) :
    wp Γ Q X (Expr.load (t := i8) (Arg.var (bufPtr + idxBv)) k) m := by
  have hEq : bufPtr + idxBv = bufPtr + BitVec.ofNat 64 idxBv.toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hEq]
  exact ⟨(raw[idxBv.toNat]'hi).toBitVec,
    loadVal_of_sep_right hm (fun mR hmR => (hRo mR hmR).2 idxBv.toNat hi), hk⟩

public theorem wp_load_ent_field_ro {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {entsPtr : BitVec 64} {i : Nat} {off : BitVec 64}
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hLoad : loadVal m i32 (entsPtr + BitVec.ofNat 64 (16 * i) + off) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load (t := i32) (Arg.var (entsPtr + BitVec.ofNat 64 (16 * i) + off)) k) m :=
  ⟨v, hLoad, hk⟩

public theorem wp_load_ro64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (hLoad : loadVal m i64 p = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load (t := i64) (Arg.var p) k) m :=
  ⟨v, hLoad, hk⟩

public theorem stepImpIdxRo_props {idxPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel} {P R : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ R) m) (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) :
    idxPtr ≠ 0#64 ∧ bufPtr ≠ 0#64 ∧ entsPtr ≠ 0#64 ∧
    raw.length ≤ stepImpMaxLen ∧ ents.length ≤ stepImpMaxEnts ∧
    loadVal m i64 idxPtr = some bufPtr ∧
    loadVal m i64 (idxPtr + 8#64) = some (BitVec.ofNat 64 raw.length) ∧
    loadVal m i64 (idxPtr + 16#64) = some entsPtr ∧
    loadVal m i64 (idxPtr + 24#64) = some (BitVec.ofNat 64 ents.length) ∧
    StepImpBufAt bufPtr raw m ∧ StepImpEntsRoAt entsPtr ents m ∧
    (∀ (i : Nat) (hi : i < ents.length),
      (ents[i]'hi).payloadOff + (ents[i]'hi).payloadLen ≤ raw.length) := by
  rw [sep_comm] at hm
  obtain ⟨mR, hmR, hEq⟩ := sep_extract_eq2 hm
  rcases hRo mR hmR with ⟨h1, h2, h3, h4, h5, hL0, hL8, hL16, hL24, hBuf, hEnts, hSl⟩
  refine ⟨h1, h2, h3, h4, h5,
    loadVal_frame hEq hL0, loadVal_frame hEq hL8,
    loadVal_frame hEq hL16, loadVal_frame hEq hL24,
    ⟨hBuf.1, fun i hi => loadVal_frame hEq (hBuf.2 i hi)⟩,
    ⟨hEnts.1, fun i hi =>
      let he := hEnts.2 i hi
      ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1,
       loadVal_frame hEq he.2.2.2.2.1,
       loadVal_frame hEq he.2.2.2.2.2.1,
       loadVal_frame hEq he.2.2.2.2.2.2.1,
       loadVal_frame hEq he.2.2.2.2.2.2.2⟩⟩, hSl⟩

/-! ## 3. `region` ↔ Cell & Struct Conversions -/

public theorem region_eq_cell64_slot (p : BitVec 64) :
    region p 8 = stepImpSlot64 p := by
  funext m
  apply propext
  constructor
  · intro h
    obtain ⟨v, hv⟩ := region_to_cell_bits (b := 8) h
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact cell_to_region (b := 8) hv

public theorem region_eq_cell32_slot (p : BitVec 64) :
    region p 4 = (fun m => ∃ v : BitVec 32, stepImpCell32 p v m) := by
  funext m
  apply propext
  constructor
  · intro h
    obtain ⟨v, hv⟩ := region_to_cell_bits (b := 4) h
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact cell_to_region (b := 4) hv

public theorem cell64_to_slot64 {p v : BitVec 64} {m : Mem 64} (h : cell64 p v m) :
    stepImpSlot64 p m := ⟨v, h⟩

public theorem region24_split (p : BitVec 64) :
    region p 24 = (stepImpSlot64 p ⋆ stepImpSlot64 (p + 8#64) ⋆ stepImpSlot64 (p + 16#64)) := by
  have h1 := region_split (a := p) (n1 := 8) (n2 := 16) (by decide)
  have h2 := region_split (a := p + 8#64) (n1 := 8) (n2 := 8) (by decide)
  have hA : p + 8#64 + 8#64 = p + 16#64 := by bv_omega
  rw [hA] at h2
  rw [h1, h2, ← sep_assoc, region_eq_cell64_slot, region_eq_cell64_slot, region_eq_cell64_slot]

public theorem vec3_to_region24 {p : BitVec 64} {v : StepImpVec3Model} {m : Mem 64}
    (h : StepImpVec3At p v m) : region p 24 m := by
  rw [region24_split]
  exact sep_mono (fun _ h1 => sep_mono (fun _ h2 => ⟨_, h2⟩) (sep_mono_r (fun _ h3 => ⟨_, h3⟩) h1))
    (sep_mono_r (fun _ h4 => ⟨_, h4⟩) h)

public theorem region72_split_ax2 (p : BitVec 64) :
    region p 72 = (region p 24 ⋆ region (p + 24#64) 24 ⋆ region (p + 48#64) 24) := by
  have h1 := region_split (a := p) (n1 := 24) (n2 := 48) (by decide)
  have h2 := region_split (a := p + 24#64) (n1 := 24) (n2 := 24) (by decide)
  have hA : p + 24#64 + 24#64 = p + 48#64 := by bv_omega
  rw [hA] at h2; rw [h1, h2, ← sep_assoc]

public theorem ax2_to_region72 {p : BitVec 64} {ax : StepImpAx2Model} {m : Mem 64}
    (h : StepImpAx2At p ax m) : region p 72 m := by
  rw [region72_split_ax2]
  exact sep_mono (fun _ h1 => sep_mono (fun _ h2 => vec3_to_region24 h2)
    (sep_mono_r (fun _ h3 => vec3_to_region24 h3) h1))
    (sep_mono_r (fun _ h4 => vec3_to_region24 h4) h)

public theorem region16_split_4u32 (p : BitVec 64) :
    region p 16 =
      (region p 4 ⋆ region (p + 4#64) 4 ⋆ region (p + 8#64) 4 ⋆ region (p + 12#64) 4) := by
  have h1 := region_split (a := p) (n1 := 4) (n2 := 12) (by decide)
  have h2 := region_split (a := p + 4#64) (n1 := 4) (n2 := 8) (by decide)
  have h3 := region_split (a := p + 8#64) (n1 := 4) (n2 := 4) (by decide)
  have hA1 : p + 4#64 + 4#64 = p + 8#64 := by bv_omega
  have hA2 : p + 8#64 + 4#64 = p + 12#64 := by bv_omega
  rw [hA1] at h2; rw [hA2] at h3
  rw [h1, h2, h3, ← sep_assoc, ← sep_assoc]

public theorem region104_split_surf (p : BitVec 64) :
    region p 104 =
      (region p 16 ⋆ region (p + 16#64) 72 ⋆
       stepImpSlot64 (p + 88#64) ⋆ stepImpSlot64 (p + 96#64)) := by
  have h1 := region_split (a := p) (n1 := 16) (n2 := 88) (by decide)
  have h2 := region_split (a := p + 16#64) (n1 := 72) (n2 := 16) (by decide)
  have h3 := region_split (a := p + 88#64) (n1 := 8) (n2 := 8) (by decide)
  have hA1 : p + 16#64 + 72#64 = p + 88#64 := by bv_omega
  have hA2 : p + 88#64 + 8#64 = p + 96#64 := by bv_omega
  rw [hA1] at h2; rw [hA2] at h3
  rw [h1, h2, h3, region_eq_cell64_slot, region_eq_cell64_slot, ← sep_assoc, ← sep_assoc]

public theorem surf_to_region104 {p : BitVec 64} {s : StepImpSurfModel} {m : Mem 64}
    (h : StepImpSurfAt p s m) : region p 104 m := by
  rw [region104_split_surf, region16_split_4u32]
  have h4 : ∀ a (v : BitVec 32) m', stepImpCell32 a v m' → region a 4 m' :=
    fun _ _ _ hc => cell_to_region (b := 4) hc
  unfold StepImpSurfAt at h
  obtain ⟨m1, m96, hu1, hd1, hm1, hm96⟩ := sep_iff.mp h
  obtain ⟨m2, m88, hu2, hd2, hm2, hm88⟩ := sep_iff.mp hm1
  obtain ⟨m3, mAx, hu3, hd3, hm3, hmAx⟩ := sep_iff.mp hm2
  obtain ⟨m4, m12, hu4, hd4, hm4, hm12⟩ := sep_iff.mp hm3
  obtain ⟨m5, m8, hu5, hd5, hm5, hm8⟩ := sep_iff.mp hm4
  obtain ⟨m0, m4b, hu6, hd6, hm0, hm4b⟩ := sep_iff.mp hm5
  have hHead : (region p 4 ⋆ region (p + 4#64) 4 ⋆ region (p + 8#64) 4 ⋆ region (p + 12#64) 4) m3 :=
    sep_iff.mpr ⟨m4, m12, hu4, hd4,
      sep_iff.mpr ⟨m5, m8, hu5, hd5,
        sep_iff.mpr ⟨m0, m4b, hu6, hd6, h4 _ _ _ hm0, h4 _ _ _ hm4b⟩,
        h4 _ _ _ hm8⟩,
      h4 _ _ _ hm12⟩
  exact sep_iff.mpr ⟨m1, m96, hu1, hd1,
    sep_iff.mpr ⟨m2, m88, hu2, hd2,
      sep_iff.mpr ⟨m3, mAx, hu3, hd3, hHead, ax2_to_region72 hmAx⟩,
      ⟨_, hm88⟩⟩,
    ⟨_, hm96⟩⟩

public theorem region160_split_edge (p : BitVec 64) :
    region p 160 =
      (region p 16 ⋆ region (p + 16#64) 24 ⋆ region (p + 40#64) 24 ⋆
       region (p + 64#64) 72 ⋆ stepImpSlot64 (p + 136#64) ⋆ stepImpSlot64 (p + 144#64) ⋆
       region (p + 152#64) 4 ⋆ region (p + 156#64) 4) := by
  have h1 := region_split (a := p) (n1 := 16) (n2 := 144) (by decide)
  have h2 := region_split (a := p + 16#64) (n1 := 24) (n2 := 120) (by decide)
  have h3 := region_split (a := p + 40#64) (n1 := 24) (n2 := 96) (by decide)
  have h4 := region_split (a := p + 64#64) (n1 := 72) (n2 := 24) (by decide)
  have h5 := region_split (a := p + 136#64) (n1 := 8) (n2 := 16) (by decide)
  have h6 := region_split (a := p + 144#64) (n1 := 8) (n2 := 8) (by decide)
  have h7 := region_split (a := p + 152#64) (n1 := 4) (n2 := 4) (by decide)
  have a1 : p + 16#64 + 24#64 = p + 40#64 := by bv_omega
  have a2 : p + 40#64 + 24#64 = p + 64#64 := by bv_omega
  have a3 : p + 64#64 + 72#64 = p + 136#64 := by bv_omega
  have a4 : p + 136#64 + 8#64 = p + 144#64 := by bv_omega
  have a5 : p + 144#64 + 8#64 = p + 152#64 := by bv_omega
  have a6 : p + 152#64 + 4#64 = p + 156#64 := by bv_omega
  rw [a1] at h2; rw [a2] at h3; rw [a3] at h4; rw [a4] at h5; rw [a5] at h6; rw [a6] at h7
  rw [h1, h2, h3, h4, h5, h6, h7, region_eq_cell64_slot, region_eq_cell64_slot,
    ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc]

public theorem edge_to_region160 {p : BitVec 64} {ed : StepImpEdgeModel} {m : Mem 64}
    (h : StepImpEdgeAt p ed m) : region p 160 m := by
  rw [region160_split_edge, region16_split_4u32]
  have h4 : ∀ a (v : BitVec 32) m', stepImpCell32 a v m' → region a 4 m' :=
    fun _ _ _ hc => cell_to_region (b := 4) hc
  unfold StepImpEdgeAt at h
  obtain ⟨m1, m156, hu1, hd1, hm1, hm156⟩ := sep_iff.mp h
  obtain ⟨m2, m152, hu2, hd2, hm2, hm152⟩ := sep_iff.mp hm1
  obtain ⟨m3, m144, hu3, hd3, hm3, hm144⟩ := sep_iff.mp hm2
  obtain ⟨m4, m136, hu4, hd4, hm4, hm136⟩ := sep_iff.mp hm3
  obtain ⟨m5, mAx, hu5, hd5, hm5, hmAx⟩ := sep_iff.mp hm4
  obtain ⟨m6, mV1, hu6, hd6, hm6, hmV1⟩ := sep_iff.mp hm5
  obtain ⟨m7, mV0, hu7, hd7, hm7, hmV0⟩ := sep_iff.mp hm6
  obtain ⟨m8, m12, hu8, hd8, hm8, hm12⟩ := sep_iff.mp hm7
  obtain ⟨m9, m8b, hu9, hd9, hm9, hm8b⟩ := sep_iff.mp hm8
  obtain ⟨m0, m4b, hu10, hd10, hm0, hm4b⟩ := sep_iff.mp hm9
  have hHead : (region p 4 ⋆ region (p + 4#64) 4 ⋆ region (p + 8#64) 4 ⋆ region (p + 12#64) 4) m7 :=
    sep_iff.mpr ⟨m8, m12, hu8, hd8,
      sep_iff.mpr ⟨m9, m8b, hu9, hd9,
        sep_iff.mpr ⟨m0, m4b, hu10, hd10, h4 _ _ _ hm0, h4 _ _ _ hm4b⟩,
        h4 _ _ _ hm8b⟩,
      h4 _ _ _ hm12⟩
  exact sep_iff.mpr ⟨m1, m156, hu1, hd1,
    sep_iff.mpr ⟨m2, m152, hu2, hd2,
      sep_iff.mpr ⟨m3, m144, hu3, hd3,
        sep_iff.mpr ⟨m4, m136, hu4, hd4,
          sep_iff.mpr ⟨m5, mAx, hu5, hd5,
            sep_iff.mpr ⟨m6, mV1, hu6, hd6,
              sep_iff.mpr ⟨m7, mV0, hu7, hd7, hHead, vec3_to_region24 hmV0⟩,
              vec3_to_region24 hmV1⟩,
            ax2_to_region72 hmAx⟩,
          ⟨_, hm136⟩⟩,
        ⟨_, hm144⟩⟩,
      h4 _ _ _ hm152⟩,
    h4 _ _ _ hm156⟩

public theorem vert_to_region32 {p : BitVec 64} {v : StepImpVertModel} {m : Mem 64}
    (h : StepImpVertAt p v m) : region p 32 m := by
  have h1 := region_split (a := p) (n1 := 4) (n2 := 28) (by decide)
  have h2 := region_split (a := p + 4#64) (n1 := 4) (n2 := 24) (by decide)
  have a1 : p + 4#64 + 4#64 = p + 8#64 := by bv_omega
  rw [a1] at h2; rw [h1, h2, ← sep_assoc]
  obtain ⟨m1, mPt, hu1, hd1, hm1, hmPt⟩ := sep_iff.mp h
  obtain ⟨m0, m4, hu2, hd2, hm0, hm4⟩ := sep_iff.mp hm1
  exact sep_iff.mpr ⟨m1, mPt, hu1, hd1,
    sep_iff.mpr ⟨m0, m4, hu2, hd2,
      cell_to_region (b := 4) hm0, cell_to_region (b := 4) hm4⟩,
    vec3_to_region24 hmPt⟩

public theorem face_to_region128 {p : BitVec 64} {f : StepImpFaceModel} {m : Mem 64}
    (h : StepImpFaceAt p f m) : region p 128 m := by
  have h1 := region_split (a := p) (n1 := 16) (n2 := 112) (by decide)
  have h2 := region_split (a := p + 16#64) (n1 := 4) (n2 := 108) (by decide)
  have h3 := region_split (a := p + 20#64) (n1 := 4) (n2 := 104) (by decide)
  have a1 : p + 16#64 + 4#64 = p + 20#64 := by bv_omega
  have a2 : p + 20#64 + 4#64 = p + 24#64 := by bv_omega
  rw [a1] at h2; rw [a2] at h3
  rw [h1, h2, h3, region16_split_4u32, ← sep_assoc, ← sep_assoc]
  have h4 : ∀ a (v : BitVec 32) m', stepImpCell32 a v m' → region a 4 m' :=
    fun _ _ _ hc => cell_to_region (b := 4) hc
  obtain ⟨m1, mS, hu1, hd1, hm1, hmS⟩ := sep_iff.mp h
  obtain ⟨m2, m20, hu2, hd2, hm2, hm20⟩ := sep_iff.mp hm1
  obtain ⟨m3, m16, hu3, hd3, hm3, hm16⟩ := sep_iff.mp hm2
  obtain ⟨m4, m12, hu4, hd4, hm4, hm12⟩ := sep_iff.mp hm3
  obtain ⟨m5, m8, hu5, hd5, hm5, hm8⟩ := sep_iff.mp hm4
  obtain ⟨m0, m4b, hu6, hd6, hm0, hm4b⟩ := sep_iff.mp hm5
  exact sep_iff.mpr ⟨m1, mS, hu1, hd1,
    sep_iff.mpr ⟨m2, m20, hu2, hd2,
      sep_iff.mpr ⟨m3, m16, hu3, hd3,
        sep_iff.mpr ⟨m4, m12, hu4, hd4,
          sep_iff.mpr ⟨m5, m8, hu5, hd5,
            sep_iff.mpr ⟨m0, m4b, hu6, hd6, h4 _ _ _ hm0, h4 _ _ _ hm4b⟩,
            h4 _ _ _ hm8⟩,
          h4 _ _ _ hm12⟩,
        h4 _ _ _ hm16⟩,
      h4 _ _ _ hm20⟩,
    surf_to_region104 hmS⟩

public theorem shell_to_region24 {p : BitVec 64} {sh : StepImpShellModel} {m : Mem 64}
    (h : StepImpShellAt p sh m) : region p 24 m := by
  have h1 := region_split (a := p) (n1 := 16) (n2 := 8) (by decide)
  have h2 := region_split (a := p + 16#64) (n1 := 4) (n2 := 4) (by decide)
  have a1 : p + 16#64 + 4#64 = p + 20#64 := by bv_omega
  rw [a1] at h2; rw [h1, h2, region16_split_4u32, ← sep_assoc]
  have h4 : ∀ a (v : BitVec 32) m', stepImpCell32 a v m' → region a 4 m' :=
    fun _ _ _ hc => cell_to_region (b := 4) hc
  obtain ⟨m1, m20, hu1, hd1, hm1, hm20⟩ := sep_iff.mp h
  obtain ⟨m2, m16, hu2, hd2, hm2, hm16⟩ := sep_iff.mp hm1
  obtain ⟨m3, m12, hu3, hd3, hm3, hm12⟩ := sep_iff.mp hm2
  obtain ⟨m4, m8, hu4, hd4, hm4, hm8⟩ := sep_iff.mp hm3
  obtain ⟨m0, m4b, hu5, hd5, hm0, hm4b⟩ := sep_iff.mp hm4
  exact sep_iff.mpr ⟨m1, m20, hu1, hd1,
    sep_iff.mpr ⟨m2, m16, hu2, hd2,
      sep_iff.mpr ⟨m3, m12, hu3, hd3,
        sep_iff.mpr ⟨m4, m8, hu4, hd4,
          sep_iff.mpr ⟨m0, m4b, hu5, hd5, h4 _ _ _ hm0, h4 _ _ _ hm4b⟩,
          h4 _ _ _ hm8⟩,
        h4 _ _ _ hm12⟩,
      h4 _ _ _ hm16⟩,
    h4 _ _ _ hm20⟩

public theorem solid_to_region16 {p : BitVec 64} {sol : StepImpSolidModel} {m : Mem 64}
    (h : StepImpSolidAt p sol m) : region p 16 m := by
  rw [region16_split_4u32]
  have h4 : ∀ a (v : BitVec 32) m', stepImpCell32 a v m' → region a 4 m' :=
    fun _ _ _ hc => cell_to_region (b := 4) hc
  obtain ⟨m1, m12, hu1, hd1, hm1, hm12⟩ := sep_iff.mp h
  obtain ⟨m2, m8, hu2, hd2, hm2, hm8⟩ := sep_iff.mp hm1
  obtain ⟨m0, m4b, hu3, hd3, hm0, hm4b⟩ := sep_iff.mp hm2
  exact sep_iff.mpr ⟨m1, m12, hu1, hd1,
    sep_iff.mpr ⟨m2, m8, hu2, hd2,
      sep_iff.mpr ⟨m0, m4b, hu3, hd3, h4 _ _ _ hm0, h4 _ _ _ hm4b⟩,
      h4 _ _ _ hm8⟩,
    h4 _ _ _ hm12⟩

public theorem xform_to_region160 {p : BitVec 64} {xf : StepImpXformModel} {m : Mem 64}
    (h : StepImpXformAt p xf m) : region p 160 m := by
  have h1 := region_split (a := p) (n1 := 16) (n2 := 144) (by decide)
  have h2 := region_split (a := p + 16#64) (n1 := 72) (n2 := 72) (by decide)
  have a1 : p + 16#64 + 72#64 = p + 88#64 := by bv_omega
  rw [a1] at h2; rw [h1, h2, region16_split_4u32, ← sep_assoc]
  have h4 : ∀ a (v : BitVec 32) m', stepImpCell32 a v m' → region a 4 m' :=
    fun _ _ _ hc => cell_to_region (b := 4) hc
  obtain ⟨m1, mTo, hu1, hd1, hm1, hmTo⟩ := sep_iff.mp h
  obtain ⟨m2, mFr, hu2, hd2, hm2, hmFr⟩ := sep_iff.mp hm1
  obtain ⟨m3, m12, hu3, hd3, hm3, hm12⟩ := sep_iff.mp hm2
  obtain ⟨m4, m8, hu4, hd4, hm4, hm8⟩ := sep_iff.mp hm3
  obtain ⟨m0, m4b, hu5, hd5, hm0, hm4b⟩ := sep_iff.mp hm4
  exact sep_iff.mpr ⟨m1, mTo, hu1, hd1,
    sep_iff.mpr ⟨m2, mFr, hu2, hd2,
      sep_iff.mpr ⟨m3, m12, hu3, hd3,
        sep_iff.mpr ⟨m4, m8, hu4, hd4,
          sep_iff.mpr ⟨m0, m4b, hu5, hd5, h4 _ _ _ hm0, h4 _ _ _ hm4b⟩,
          h4 _ _ _ hm8⟩,
        h4 _ _ _ hm12⟩,
      ax2_to_region72 hmFr⟩,
    ax2_to_region72 hmTo⟩

/-! ## 4. Generic `StepImpRecArray` Allocation, Append & Rollback Lemmas -/

public theorem recList_append_one {α : Type} {stride : Nat}
    {P : BitVec 64 → α → Mem 64 → Prop} {base : BitVec 64} {xs : List α} {x : α} :
    StepImpRecList stride P base (xs ++ [x]) =
      (StepImpRecList stride P base xs ⋆ P (base + BitVec.ofNat 64 (xs.length * stride)) x) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.zero_mul, BitVec.add_zero, StepImpRecList]
    change (P base x ⋆ emp) = (emp ⋆ P base x)
    rw [Std.ExtHashMap.sep_emp, Std.ExtHashMap.emp_sep]
  | cons y ys ih =>
    simp only [List.cons_append, List.length_cons, StepImpRecList]
    rw [ih, ← sep_assoc]
    have hOff : base + BitVec.ofNat 64 stride + BitVec.ofNat 64 (ys.length * stride) =
        base + BitVec.ofNat 64 ((ys.length + 1) * stride) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; congr 1
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hOff]

public theorem recList_to_region {α : Type} {stride : Nat}
    {P : BitVec 64 → α → Mem 64 → Prop}
    (hElem : ∀ a x m, P a x m → region a stride m)
    {base : BitVec 64} {xs : List α} {m : Mem 64}
    (hBound : xs.length * stride ≤ 2 ^ 64)
    (h : StepImpRecList stride P base xs m) :
    region base (xs.length * stride) m := by
  induction xs generalizing base m with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, StepImpRecList] at h ⊢
    exact region_zero_of_emp base 0 rfl m h
  | cons y ys ih =>
    simp only [List.length_cons, StepImpRecList] at h hBound ⊢
    have hMul : (ys.length + 1) * stride = stride + ys.length * stride := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hMul] at hBound ⊢
    rw [region_split (a := base) (n1 := stride) (n2 := ys.length * stride) hBound]
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, hu, hd, hElem base y m1 hm1, ih (by omega) hm2⟩

public theorem recArray_to_region {α : Type} {stride : Nat}
    {P : BitVec 64 → α → Mem 64 → Prop}
    (hElem : ∀ a x m, P a x m → region a stride m)
    {base : BitVec 64} {xs : List α} {cap : Nat} {m : Mem 64}
    (hStride : stride ≤ 256)
    (h : StepImpRecArray stride P base xs cap m) :
    region base (cap * stride) m := by
  rcases h with ⟨hLe, hCapMax, _, _, hSep⟩
  have hCapBnd : cap * stride ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.mul_le_mul hCapMax hStride) (by unfold stepImpMaxOut; decide)
  have hSplit : cap * stride = xs.length * stride + (cap - xs.length) * stride := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hLe]
  rw [hSplit, region_split (a := base) (n1 := xs.length * stride)
    (n2 := (cap - xs.length) * stride) (by omega)]
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hSep
  exact sep_iff.mpr ⟨m1, m2, hu, hd, recList_to_region hElem (by omega) hm1, hm2⟩

public theorem region_to_recArray_nil {α : Type} {stride : Nat}
    {P : BitVec 64 → α → Mem 64 → Prop}
    {base : BitVec 64} {cap : Nat} {m : Mem 64}
    (hCap : cap ≤ stepImpMaxOut) (hPtr : cap > 0 → base ≠ 0#64)
    (hWrap : base.toNat + cap * stride < 2 ^ 64)
    (h : region base (cap * stride) m) :
    StepImpRecArray stride P base [] cap m := by
  refine ⟨Nat.zero_le cap, hCap, hPtr, hWrap, ?_⟩
  simp only [StepImpRecList, List.length_nil, Nat.zero_mul, BitVec.add_zero, Nat.sub_zero]
  change (emp ⋆ region base (cap * stride)) m
  rw [Std.ExtHashMap.emp_sep]; exact h

public theorem recArray_pop_slot {α : Type} {stride : Nat}
    {P : BitVec 64 → α → Mem 64 → Prop}
    {base : BitVec 64} {xs : List α} {cap : Nat} {m : Mem 64}
    (hStride : stride ≤ 256) (hLt : xs.length < cap)
    (h : StepImpRecArray stride P base xs cap m) :
    (region (base + BitVec.ofNat 64 (xs.length * stride)) stride ⋆
      (StepImpRecList stride P base xs ⋆
       region (base + BitVec.ofNat 64 ((xs.length + 1) * stride))
         ((cap - (xs.length + 1)) * stride))) m := by
  rcases h with ⟨_, hCapMax, _, _, hSep⟩
  have hRem : (cap - xs.length) * stride = stride + (cap - (xs.length + 1)) * stride := by
    have h1 : cap - xs.length = 1 + (cap - (xs.length + 1)) := by omega
    rw [h1, Nat.add_mul, Nat.one_mul]
  have hBnd : stride + (cap - (xs.length + 1)) * stride ≤ 2 ^ 64 := by
    rw [← hRem]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (Nat.sub_le _ _) hCapMax) hStride)
      (by unfold stepImpMaxOut; decide)
  have hOff : base + BitVec.ofNat 64 (xs.length * stride) + BitVec.ofNat 64 stride =
      base + BitVec.ofNat 64 ((xs.length + 1) * stride) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; congr 1
    rw [Nat.add_mul, Nat.one_mul]
  rw [hRem, region_split (a := base + BitVec.ofNat 64 (xs.length * stride))
    (n1 := stride) (n2 := (cap - (xs.length + 1)) * stride) hBnd, hOff] at hSep
  have hSwap : (StepImpRecList stride P base xs ⋆
      (region (base + BitVec.ofNat 64 (xs.length * stride)) stride ⋆
       region (base + BitVec.ofNat 64 ((xs.length + 1) * stride))
         ((cap - (xs.length + 1)) * stride))) =
      (region (base + BitVec.ofNat 64 (xs.length * stride)) stride ⋆
      (StepImpRecList stride P base xs ⋆
       region (base + BitVec.ofNat 64 ((xs.length + 1) * stride))
         ((cap - (xs.length + 1)) * stride))) := by
    rw [← sep_assoc, sep_comm (StepImpRecList stride P base xs) (region _ stride), sep_assoc]
  exact sep_cast hSep hSwap

public theorem recArray_push_slot {α : Type} {stride : Nat}
    {P : BitVec 64 → α → Mem 64 → Prop}
    {base : BitVec 64} {xs : List α} {x : α} {cap : Nat} {m : Mem 64}
    (hLt : xs.length < cap) (hCap : cap ≤ stepImpMaxOut) (hPtr : cap > 0 → base ≠ 0#64)
    (hWrap : base.toNat + cap * stride < 2 ^ 64)
    (h : (P (base + BitVec.ofNat 64 (xs.length * stride)) x ⋆
      (StepImpRecList stride P base xs ⋆
       region (base + BitVec.ofNat 64 ((xs.length + 1) * stride))
         ((cap - (xs.length + 1)) * stride))) m) :
    StepImpRecArray stride P base (xs ++ [x]) cap m := by
  refine ⟨by simp; omega, hCap, hPtr, hWrap, ?_⟩
  simp only [List.length_append, List.length_singleton]
  rw [recList_append_one]
  rw [← sep_assoc, sep_comm (P _ x) (StepImpRecList stride P base xs)] at h
  exact h

public theorem sceneOutAt_to_raw {outPtr : BitVec 64} {ptrs : StepImpScenePtrs}
    {caps : StepImpSceneCaps} {st : StepImpSceneOutModel} {m : Mem 64}
    (h : StepImpSceneOutAt outPtr ptrs caps st m) :
    StepImpSceneOutRaw outPtr ptrs caps m := by
  rcases h with ⟨hOut, hSep⟩
  -- Unpack all 24 conjuncts and weaken counts to `stepImpSlot64` and arrays to `region`
  obtain ⟨m23, mXf, hu23, hd23, hm23, hmXf⟩ := sep_iff.mp hSep
  obtain ⟨m22, mSol, hu22, hd22, hm22, hmSol⟩ := sep_iff.mp hm23
  obtain ⟨m21, mSh, hu21, hd21, hm21, hmSh⟩ := sep_iff.mp hm22
  obtain ⟨m20, mFc, hu20, hd20, hm20, hmFc⟩ := sep_iff.mp hm21
  obtain ⟨m19, mEd, hu19, hd19, hm19, hmEd⟩ := sep_iff.mp hm20
  obtain ⟨m18, mVt, hu18, hd18, hm18, hmVt⟩ := sep_iff.mp hm19
  obtain ⟨m17, mNx, hu17, hd17, hm17, hmNx⟩ := sep_iff.mp hm18
  obtain ⟨m16, mCx, hu16, hd16, hm16, hmCx⟩ := sep_iff.mp hm17
  obtain ⟨m15, mPx, hu15, hd15, hm15, hmPx⟩ := sep_iff.mp hm16
  obtain ⟨m14, mNso, hu14, hd14, hm14, hmNso⟩ := sep_iff.mp hm15
  obtain ⟨m13, mCso, hu13, hd13, hm13, hmCso⟩ := sep_iff.mp hm14
  obtain ⟨m12, mPso, hu12, hd12, hm12, hmPso⟩ := sep_iff.mp hm13
  obtain ⟨m11, mNsh, hu11, hd11, hm11, hmNsh⟩ := sep_iff.mp hm12
  obtain ⟨m10, mCsh, hu10, hd10, hm10, hmCsh⟩ := sep_iff.mp hm11
  obtain ⟨m9, mPsh, hu9, hd9, hm9, hmPsh⟩ := sep_iff.mp hm10
  obtain ⟨m8, mNf, hu8, hd8, hm8, hmNf⟩ := sep_iff.mp hm9
  obtain ⟨m7, mCf, hu7, hd7, hm7, hmCf⟩ := sep_iff.mp hm8
  obtain ⟨m6, mPf, hu6, hd6, hm6, hmPf⟩ := sep_iff.mp hm7
  obtain ⟨m5, mNe, hu5, hd5, hm5, hmNe⟩ := sep_iff.mp hm6
  obtain ⟨m4, mCe, hu4, hd4, hm4, hmCe⟩ := sep_iff.mp hm5
  obtain ⟨m3, mPe, hu3, hd3, hm3, hmPe⟩ := sep_iff.mp hm4
  obtain ⟨m2, mNv, hu2, hd2, hm2, hmNv⟩ := sep_iff.mp hm3
  obtain ⟨m0, mCv, hu1, hd1, hm0, hmCv⟩ := sep_iff.mp hm2
  refine ⟨hOut, ⟨hmVt.2.1, hmEd.2.1, hmFc.2.1, hmSh.2.1, hmSol.2.1, hmXf.2.1⟩,
    hmVt.2.2.1, hmEd.2.2.1, hmFc.2.2.1, hmSh.2.2.1, hmSol.2.2.1, hmXf.2.2.1,
    hmVt.2.2.2.1, hmEd.2.2.2.1, hmFc.2.2.2.1, hmSh.2.2.2.1, hmSol.2.2.2.1, hmXf.2.2.2.1, ?_⟩
  exact sep_iff.mpr ⟨m23, mXf, hu23, hd23,
    sep_iff.mpr ⟨m22, mSol, hu22, hd22,
      sep_iff.mpr ⟨m21, mSh, hu21, hd21,
        sep_iff.mpr ⟨m20, mFc, hu20, hd20,
          sep_iff.mpr ⟨m19, mEd, hu19, hd19,
            sep_iff.mpr ⟨m18, mVt, hu18, hd18,
              sep_iff.mpr ⟨m17, mNx, hu17, hd17,
                sep_iff.mpr ⟨m16, mCx, hu16, hd16,
                  sep_iff.mpr ⟨m15, mPx, hu15, hd15,
                    sep_iff.mpr ⟨m14, mNso, hu14, hd14,
                      sep_iff.mpr ⟨m13, mCso, hu13, hd13,
                        sep_iff.mpr ⟨m12, mPso, hu12, hd12,
                          sep_iff.mpr ⟨m11, mNsh, hu11, hd11,
                            sep_iff.mpr ⟨m10, mCsh, hu10, hd10,
                              sep_iff.mpr ⟨m9, mPsh, hu9, hd9,
                                sep_iff.mpr ⟨m8, mNf, hu8, hd8,
                                  sep_iff.mpr ⟨m7, mCf, hu7, hd7,
                                    sep_iff.mpr ⟨m6, mPf, hu6, hd6,
                                      sep_iff.mpr ⟨m5, mNe, hu5, hd5,
                                        sep_iff.mpr ⟨m4, mCe, hu4, hd4,
                                          sep_iff.mpr ⟨m3, mPe, hu3, hd3,
                                            sep_iff.mpr ⟨m2, mNv, hu2, hd2,
                                              sep_iff.mpr ⟨m0, mCv, hu1, hd1, hm0, hmCv⟩,
                                              ⟨_, hmNv⟩⟩,
                                            hmPe⟩, hmCe⟩, ⟨_, hmNe⟩⟩,
                                      hmPf⟩, hmCf⟩, ⟨_, hmNf⟩⟩,
                                hmPsh⟩, hmCsh⟩, ⟨_, hmNsh⟩⟩,
                          hmPso⟩, hmCso⟩, ⟨_, hmNso⟩⟩,
                    hmPx⟩, hmCx⟩, ⟨_, hmNx⟩⟩,
              recArray_to_region (fun _ _ _ => vert_to_region32) (by decide) hmVt⟩,
            recArray_to_region (fun _ _ _ => edge_to_region160) (by decide) hmEd⟩,
          recArray_to_region (fun _ _ _ => face_to_region128) (by decide) hmFc⟩,
        recArray_to_region (fun _ _ _ => shell_to_region24) (by decide) hmSh⟩,
      recArray_to_region (fun _ _ _ => solid_to_region16) (by decide) hmSol⟩,
    recArray_to_region (fun _ _ _ => xform_to_region160) (by decide) hmXf⟩

#assert_std3 si_maxLen_lt
#assert_std3 si_maxEnts_lt
#assert_std3 si_maxOut_lt
#assert_std3 si_bv64_ofNat_toNat
#assert_std3 si_bv64_add1
#assert_std3 si_bv64_add2
#assert_std3 si_bv64_add3
#assert_std3 wp_peel_fwd1
#assert_std3 wp_peel_fwd2
#assert_std3 si_bv8_zext64_toNat
#assert_std3 si_bv32_zext64_toNat
#assert_std3 si_bv64_to32_eq
#assert_std3 si_bv64_ne_err
#assert_std3 si_bv64_ofNat_ne_err
#assert_std3 si_bv64_byte_load
#assert_std3 si_bv64_neg_ofNat
#assert_std3 si_bv64_ofInt_natCast
#assert_std3 si_bv64_ofInt_sub_one
#assert_std3 si_bv64_ofInt_add_one
#assert_std3 si_bv64_ofInt_toInt
#assert_std3 si_bv64_pack_shr
#assert_std3 si_bv64_pack_lo
#assert_std3 si_bv64_pack32_shr
#assert_std3 si_bv64_pack32_lo
#assert_std3 si_bv64_pack2_shr
#assert_std3 si_bv64_pack2_bit1
#assert_std3 wp_load_buf_byte
#assert_std3 wp_load_buf_byte_ro
#assert_std3 wp_load_ent_field_ro
#assert_std3 wp_load_ro64
#assert_std3 stepImpIdxRo_props
#assert_std3 region_eq_cell64_slot
#assert_std3 region_eq_cell32_slot
#assert_std3 cell64_to_slot64
#assert_std3 region24_split
#assert_std3 vec3_to_region24
#assert_std3 region72_split_ax2
#assert_std3 ax2_to_region72
#assert_std3 region16_split_4u32
#assert_std3 region104_split_surf
#assert_std3 surf_to_region104
#assert_std3 region160_split_edge
#assert_std3 edge_to_region160
#assert_std3 vert_to_region32
#assert_std3 face_to_region128
#assert_std3 shell_to_region24
#assert_std3 solid_to_region16
#assert_std3 xform_to_region160
#assert_std3 recList_append_one
#assert_std3 recList_to_region
#assert_std3 recArray_to_region
#assert_std3 recArray_pop_slot
#assert_std3 recArray_push_slot
#assert_std3 region_to_recArray_nil
#assert_std3 sceneOutAt_to_raw

end LeanQbe.T.Examples.BRep.Proofs.StepImpKit
