/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Vm.ProofsRom
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `Bare.Vm.ProofsRomVal`: FrameCalc WP Proofs for `"BAR1"` Node & Whole-ROM Validators (`<= std3`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) the two top-level
ROM validation functions of `barevm_module` directly against `Bare.Rom.decodeRom`:
* `bare_rom_validate_node_wp`
* `bare_rom_validate_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Frontend.Bare.Vm

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.Bare
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Per-Opcode `romNodeWfB`, Address, & Call Helpers -/

private theorem u8_eq_of_toNat {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u16_eq_of_toNat {a b : UInt16} (h : a.toNat = b.toNat) : a = b :=
  UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u8_beq_false_of_toNat {a b : UInt8} (h : a.toNat ≠ b.toNat) : (a == b) = false :=
  beq_false_of_ne (fun he => h (congrArg UInt8.toNat he))

private theorem u8_ne_of_bv64_ne {b : UInt8} {k : Nat} (hk : k < 256)
    (h : BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat) ≠ BitVec.ofNat 64 k) : b.toNat ≠ k :=
  fun he => h ((bv64_eq_iff_u8_toNat hk).mpr he)

private theorem u16_eq_of_bv64_eq {x : UInt16} {k : Nat} (hk : k < 2 ^ 64)
    (h : BitVec.ofNat 64 x.toNat = BitVec.ofNat 64 k) : x.toNat = k := by
  have hx : x.toNat < 2 ^ 64 := Nat.lt_trans x.toNat_lt (by decide)
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hk] at hn
  exact hn

private theorem u16_ne_of_bv64_ne {x : UInt16} {k : Nat}
    (h : BitVec.ofNat 64 x.toNat ≠ BitVec.ofNat 64 k) : x.toNat ≠ k :=
  fun he => h (by rw [he])

private theorem u32_eq_of_bv64_eq {x : UInt32} {k : Nat} (hk : k < 2 ^ 64)
    (h : BitVec.ofNat 64 x.toNat = BitVec.ofNat 64 k) : x.toNat = k := by
  have hx : x.toNat < 2 ^ 64 := Nat.lt_trans x.toNat_lt (by decide)
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hk] at hn
  exact hn

private theorem u32_ne_of_bv64_ne {x : UInt32} {k : Nat}
    (h : BitVec.ofNat 64 x.toNat ≠ BitVec.ofNat 64 k) : x.toNat ≠ k :=
  fun he => h (by rw [he])

private theorem u64_eq_of_bv64_eq {x : UInt64} {k : Nat} (hk : k < 2 ^ 64)
    (h : x.toBitVec = BitVec.ofNat 64 k) : x.toNat = k := by
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at hn
  exact hn

private theorem u64_ne_of_bv64_ne {x : UInt64} {k : Nat} (hk : k < 2 ^ 64)
    (h : x.toBitVec ≠ BitVec.ofNat 64 k) : x.toNat ≠ k :=
  fun he => h (BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; exact he))

private theorem u8_beq_zero (x : UInt8) : (x == 0) = decide (x.toNat = 0) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => u8_eq_of_toNat (b := 0) h⟩

private theorem u16_beq_nat (x : UInt16) (k : UInt16) : (x == k) = decide (x.toNat = k.toNat) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [h], u16_eq_of_toNat⟩

private theorem u32_beq_zero (x : UInt32) : (x == 0) = decide (x.toNat = 0) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => u32_eq_of_toNat (b := 0) h⟩

private theorem u64_beq_zero (x : UInt64) : (x == 0) = decide (x.toNat = 0) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => u64_eq_of_toNat (b := 0) h⟩

private theorem addr_node_opc (rom : BitVec 64) {idx : Nat} (h : idx < 2 ^ 32) :
    rom + (24 + (BitVec.ofNat 64 idx <<< (4 : Nat))) = rom + BitVec.ofNat 64 (24 + 16 * idx) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hi : (BitVec.ofNat 64 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsh : (BitVec.ofNat 64 idx <<< (4 : Nat)).toNat = 16 * idx := by
    rw [BitVec.toNat_shiftLeft, hi, Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 by decide,
      Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hsh, show (24 : BitVec 64).toNat = 24 by decide,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem addr_depths_ofNat (depths : BitVec 64) {idx : Nat} (h : idx < 2 ^ 32) :
    depths + BitVec.ofNat 64 idx * 8 = depths + BitVec.ofNat 64 (8 * idx) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hi : (BitVec.ofNat 64 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, hi, show (8 : BitVec 64).toNat = 8 by decide, BitVec.toNat_ofNat,
    Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

private theorem addr_field_u32 {fb : BitVec 64} {base idx : Nat}
    (hfb : fb.toNat = base) (hfit : base + 4 * idx < 2 ^ 60) (hi : idx < 2 ^ 32) :
    (fb + (BitVec.ofNat 64 idx <<< (2 : Nat))).toNat = base + 4 * idx := by
  have h1 : (BitVec.ofNat 64 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsh : (BitVec.ofNat 64 idx <<< (2 : Nat)).toNat = 4 * idx := by
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 by decide,
      Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hfb, hsh, Nat.mod_eq_of_lt (by omega)]

private theorem addr_field_u32_succ {fb : BitVec 64} {base idx : Nat}
    (hfb : fb.toNat = base) (hfit : base + 4 * (idx + 1) < 2 ^ 60) (hi : idx < 2 ^ 32) :
    (fb + ((BitVec.ofNat 64 idx + 1) <<< (2 : Nat))).toNat = base + 4 * (idx + 1) := by
  have h1 : (BitVec.ofNat 64 idx + 1).toNat = idx + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 by decide,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsh : ((BitVec.ofNat 64 idx + 1) <<< (2 : Nat)).toNat = 4 * (idx + 1) := by
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 by decide,
      Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hfb, hsh, Nat.mod_eq_of_lt (by omega)]

private theorem romNodeWfB_leaf5 {r : BareRom} {tid : Nat} {nd : RomNode}
    (hopc : nd.opc.toNat = 0 ∨ nd.opc.toNat = 1 ∨ nd.opc.toNat = 3 ∨
      nd.opc.toNat = 5 ∨ nd.opc.toNat = 6) :
    romNodeWfB r.nodes r.tags r.fields tid nd =
      (decide (nd.flags.toNat = 0) && decide (nd.minBytes.toNat = 1) &&
        decide (nd.a.toNat = 0) && decide (nd.b.toNat = 0)) := by
  have hB : (nd.opc == opUint || nd.opc == opInt || nd.opc == opBool ||
      nd.opc == opStr || nd.opc == opDataVar) = true := by
    rcases hopc with h | h | h | h | h
    · simp [u8_eq_of_toNat (b := opUint) h]
    · simp [u8_eq_of_toNat (b := opInt) h]
    · simp [u8_eq_of_toNat (b := opBool) h]
    · simp [u8_eq_of_toNat (b := opStr) h]
    · simp [u8_eq_of_toNat (b := opDataVar) h]
  unfold romNodeWfB; simp only [hB, ↓reduceIte, u8_beq_zero, u16_beq_nat nd.minBytes 1,
    u32_beq_zero, u64_beq_zero]; rfl

private theorem romNodeWfB_void {r : BareRom} {tid : Nat} {nd : RomNode} (hopc : nd.opc.toNat = 4) :
    romNodeWfB r.nodes r.tags r.fields tid nd =
      (decide (nd.flags.toNat = 0) && decide (nd.minBytes.toNat = 0) &&
        decide (nd.a.toNat = 0) && decide (nd.b.toNat = 0)) := by
  have hv : nd.opc = opVoid := u8_eq_of_toNat (b := opVoid) hopc
  unfold romNodeWfB; rw [hv]
  simp only [opVoid, opUint, opInt, opBool, opStr, opDataVar, u8_beq_zero,
    u16_beq_nat nd.minBytes 0, u32_beq_zero, u64_beq_zero]; rfl

private theorem romNodeWfB_fixed {r : BareRom} {tid : Nat} {nd : RomNode}
    (hopc : nd.opc.toNat = 2) :
    romNodeWfB r.nodes r.tags r.fields tid nd =
      (decide (nd.a.toNat = 0) && decide (1 ≤ nd.b.toNat) &&
        decide (nd.minBytes.toNat = (satU16 nd.b.toNat).toNat) &&
        (if nd.flags.toNat = 0 ∨ nd.flags.toNat = 1 then
          decide (nd.b.toNat = 1 ∨ nd.b.toNat = 2 ∨ nd.b.toNat = 4 ∨ nd.b.toNat = 8)
        else if nd.flags.toNat = 2 then
          decide (nd.b.toNat = 4 ∨ nd.b.toNat = 8)
        else decide (nd.flags.toNat = 3))) := by
  have hfx : nd.opc = opFixed := u8_eq_of_toNat (b := opFixed) hopc
  unfold romNodeWfB; rw [hfx]
  have h1 : (opFixed == opUint || opFixed == opInt || opFixed == opBool ||
      opFixed == opStr || opFixed == opDataVar) = false := by decide
  have h2 : (opFixed == opVoid) = false := by decide
  simp only [h1, h2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
    fixedFlagUint, fixedFlagSint, fixedFlagFloat, fixedFlagData]
  have ha : (nd.a == 0) = decide (nd.a.toNat = 0) := u32_beq_zero nd.a
  have hm : (nd.minBytes == satU16 nd.b.toNat) =
      decide (nd.minBytes.toNat = (satU16 nd.b.toNat).toNat) := u16_beq_nat nd.minBytes _
  have hf : ∀ k : UInt8, (nd.flags == k) = decide (nd.flags.toNat = k.toNat) := fun k => by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by rw [h], u8_eq_of_toNat⟩
  have hb : ∀ k : UInt64, (nd.b == k) = decide (nd.b.toNat = k.toNat) := fun k => by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by rw [h], u64_eq_of_toNat⟩
  rw [ha, hm]
  simp only [hf 0, hf 1, hf 2, hf 3, hb 1, hb 2, hb 4, hb 8]
  change (decide (nd.a.toNat = 0) && decide (1 ≤ nd.b.toNat) &&
      decide (nd.minBytes.toNat = (satU16 nd.b.toNat).toNat) &&
      (if (decide (nd.flags.toNat = 0) || decide (nd.flags.toNat = 1)) = true then
        decide (nd.b.toNat = 1) || decide (nd.b.toNat = 2) ||
          decide (nd.b.toNat = 4) || decide (nd.b.toNat = 8)
      else if decide (nd.flags.toNat = 2) = true then
        decide (nd.b.toNat = 4) || decide (nd.b.toNat = 8)
      else decide (nd.flags.toNat = 3))) = _
  congr 1
  apply Bool.eq_iff_iff.mpr
  by_cases h01 : nd.flags.toNat = 0 ∨ nd.flags.toNat = 1
  · simp [h01, or_assoc]
  · by_cases h2' : nd.flags.toNat = 2
    · simp [h2']
    · simp [h01, h2']

private theorem romNodeWfB_enum {r : BareRom} {tid : Nat} {nd : RomNode} (hopc : nd.opc.toNat = 7) :
    romNodeWfB r.nodes r.tags r.fields tid nd =
      (decide (nd.flags.toNat = 0) && decide (nd.minBytes.toNat = 1) &&
        strictlySortedU64SliceB r.tags nd.a.toNat nd.b.toNat) := by
  have hen : nd.opc = opEnum := u8_eq_of_toNat (b := opEnum) hopc
  unfold romNodeWfB; rw [hen]
  simp only [opEnum, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed,
    u8_beq_zero, u16_beq_nat nd.minBytes 1]; rfl

private theorem romNodeWfB_single_child {r : BareRom} {tid : Nat} {nd : RomNode}
    (hopc : nd.opc.toNat = 8 ∨ nd.opc.toNat = 9 ∨ nd.opc.toNat = 10) :
    romNodeWfB r.nodes r.tags r.fields tid nd =
      (decide (nd.flags.toNat = 0) &&
        (if nd.opc.toNat = 8 then decide (nd.minBytes.toNat = 1) && decide (nd.b.toNat = 0)
         else if nd.opc.toNat = 9 then decide (nd.minBytes.toNat = 1) && decide (1 ≤ nd.b.toNat)
         else decide (1 ≤ nd.b.toNat) && decide (1 ≤ nd.minBytes.toNat)) &&
        (if _h1 : nd.a.toNat < tid then
          if h2 : nd.a.toNat < r.nodes.size then (r.nodes[nd.a.toNat]'h2).opc != opVoid else false
        else false)) := by
  rcases hopc with h | h | h
  · have ho : nd.opc = opOpt := u8_eq_of_toNat (b := opOpt) h
    unfold romNodeWfB; rw [ho]
    simp [opOpt, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed, opEnum,
      u8_beq_zero, u16_beq_nat nd.minBytes 1, u64_beq_zero, Bool.and_assoc]
  · have ho : nd.opc = opListVar := u8_eq_of_toNat (b := opListVar) h
    unfold romNodeWfB; rw [ho]
    simp [opListVar, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed, opEnum, opOpt,
      u8_beq_zero, u16_beq_nat nd.minBytes 1, Bool.and_assoc]
  · have ho : nd.opc = opListFixed := u8_eq_of_toNat (b := opListFixed) h
    unfold romNodeWfB; rw [ho]
    simp [opListFixed, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed, opEnum, opOpt,
      opListVar, u8_beq_zero, Bool.and_assoc]

private theorem romNodeWfB_map {r : BareRom} {tid : Nat} {nd : RomNode} (hopc : nd.opc.toNat = 11) :
    romNodeWfB r.nodes r.tags r.fields tid nd =
      (decide (nd.flags.toNat = 0) && decide (nd.minBytes.toNat = 1) && decide (2 ≤ nd.b.toNat) &&
        if hbd : nd.a.toNat + 2 ≤ r.fields.size then
          let ktid := (r.fields[nd.a.toNat]'(by omega)).toNat
          let vtid := (r.fields[nd.a.toNat + 1]'(by omega)).toNat
          if _hk1 : ktid < tid then
            if _hv1 : vtid < tid then
              if hk2 : ktid < r.nodes.size then
                if hv2 : vtid < r.nodes.size then
                  nodeIsKeyB (r.nodes[ktid]'hk2) && ((r.nodes[vtid]'hv2).opc != opVoid)
                else false
              else false
            else false
          else false
        else false) := by
  have hm : nd.opc = opMap := u8_eq_of_toNat (b := opMap) hopc
  unfold romNodeWfB; rw [hm]
  simp only [opMap, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed, opEnum, opOpt,
    opListVar, opListFixed, u8_beq_zero, u16_beq_nat nd.minBytes 1]; rfl

private theorem romNodeWfB_union {r : BareRom} {tid : Nat} {nd : RomNode}
    (hopc : nd.opc.toNat = 12) :
    romNodeWfB r.nodes r.tags r.fields tid nd =
      (decide (nd.flags.toNat = 0) && decide (nd.minBytes.toNat = 1) &&
        unionArmsSliceB r.tags nd.a.toNat nd.b.toNat tid) := by
  have hu : nd.opc = opUnion := u8_eq_of_toNat (b := opUnion) hopc
  unfold romNodeWfB; rw [hu]
  simp only [opUnion, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed, opEnum, opOpt,
    opListVar, opListFixed, opMap, u8_beq_zero, u16_beq_nat nd.minBytes 1]; rfl

private theorem romNodeWfB_struct {r : BareRom} {tid : Nat} {nd : RomNode}
    (hopc : nd.opc.toNat = 13) :
    romNodeWfB r.nodes r.tags r.fields tid nd =
      (decide (nd.flags.toNat = 0) && decide (1 ≤ nd.minBytes.toNat) &&
        structFieldsSliceB r.fields r.nodes nd.a.toNat nd.b.toNat tid) := by
  have hs : nd.opc = opStruct := u8_eq_of_toNat (b := opStruct) hopc
  unfold romNodeWfB; rw [hs]
  simp only [opStruct, opUint, opInt, opBool, opStr, opDataVar, opVoid, opFixed, opEnum, opOpt,
    opListVar, opListFixed, opMap, opUnion, u8_beq_zero]; rfl

private theorem call_node_is_key {Γ : Env} {rs : List Ty}
    (hKey : Γ.Has "bare_node_is_key" nodeIsKeySpec)
    {rom ktid : Val i64} {r : BareRom} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hm : (bytes rom (encodeRom r).data.toList ⋆ R) m)
    (hfit : (encodeRom r).size < 2 ^ 60) (hkt : ktid.toNat < r.nodes.size)
    (hk : wp Γ Q X (k (if nodeIsKeyB (r.nodes[ktid.toNat]'hkt) then 1#64 else 0#64, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_node_is_key"
      (Arg.var rom, Arg.var ktid, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hKey (rom, ktid, ()) m _ _ ⟨r, R, hm, hfit, hkt, hk⟩

private theorem call_check_enum_tags {Γ : Env} {rs : List Ty}
    (hEnum : Γ.Has "bare_check_enum_tags" checkEnumTagsSpec)
    {rom tagsBoff off cnt : Val i64} {r : BareRom} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hm : (bytes rom (encodeRom r).data.toList ⋆ R) m)
    (hfit : (encodeRom r).size < 2 ^ 60)
    (htb : tagsBoff.toNat = 24 + 16 * r.nodes.size)
    (hbd : off.toNat + cnt.toNat ≤ r.tags.size)
    (hk : wp Γ Q X (k (if strictlySortedU64SliceB r.tags off.toNat cnt.toNat
      then 1#64 else 0#64, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_check_enum_tags"
      (Arg.var rom, Arg.var tagsBoff, Arg.var off, Arg.var cnt, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hEnum (rom, tagsBoff, off, cnt, ()) m _ _ ⟨r, R, hm, hfit, htb, hbd, hk⟩

private theorem call_check_union_arms {Γ : Env} {rs : List Ty}
    (hUnion : Γ.Has "bare_check_union_arms" checkUnionArmsSpec)
    {rom tagsBoff off cnt tid depths : Val i64} {r : BareRom} {ds : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    {Q : Post rs} {X : XPost}
    (hm : (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) depths ds ⋆ R) m)
    (hfit : (encodeRom r).size < 2 ^ 60)
    (htb : tagsBoff.toNat = 24 + 16 * r.nodes.size)
    (hbd : off.toNat + 2 * cnt.toNat ≤ r.tags.size)
    (htidDs : tid.toNat ≤ ds.length) (hdsLen : ds.length < 2 ^ 32)
    (hdsEq : ∀ j, j < tid.toNat → (ds.getD j 0#64).toNat = nodeDepth r j ∧ nodeDepth r j < 2 ^ 32)
    (hk : wp Γ Q X (k (if unionArmsSliceB r.tags off.toNat cnt.toNat tid.toNat then
      BitVec.ofNat 64 (1 + maxUnionDepth r.nodes r.tags r.fields tid.toNat off.toNat cnt.toNat)
      else 0xFFFFFFFFFFFFFFFF#64, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "bare_check_union_arms"
      (Arg.var rom, Arg.var tagsBoff, Arg.var off, Arg.var cnt, Arg.var tid, Arg.var depths, ()) k)
      m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hUnion (rom, tagsBoff, off, cnt, tid, depths, ()) m _ _
    ⟨r, ds, R, hm, hfit, htb, hbd, htidDs, hdsLen, hdsEq, hk⟩

private theorem call_check_struct_fields {Γ : Env} {rs : List Ty}
    (hStruct : Γ.Has "bare_check_struct_fields" checkStructFieldsSpec)
    {rom fieldsBoff off cnt tid depths : Val i64} {r : BareRom} {ds : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    {Q : Post rs} {X : XPost}
    (hm : (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) depths ds ⋆ R) m)
    (hfit : (encodeRom r).size < 2 ^ 60)
    (hfb : fieldsBoff.toNat = 24 + 16 * r.nodes.size + 8 * r.tags.size)
    (hbd : off.toNat + cnt.toNat ≤ r.fields.size)
    (htidN : tid.toNat ≤ r.nodes.size) (htidDs : tid.toNat ≤ ds.length)
    (hdsLen : ds.length < 2 ^ 32)
    (hdsEq : ∀ j, j < tid.toNat → (ds.getD j 0#64).toNat = nodeDepth r j ∧ nodeDepth r j < 2 ^ 32)
    (hk : wp Γ Q X (k (if structFieldsSliceB r.fields r.nodes off.toNat cnt.toNat tid.toNat then
      BitVec.ofNat 64 (1 + maxStructDepth r.nodes r.tags r.fields tid.toNat off.toNat cnt.toNat)
      else 0xFFFFFFFFFFFFFFFF#64, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "bare_check_struct_fields"
      (Arg.var rom, Arg.var fieldsBoff, Arg.var off, Arg.var cnt, Arg.var tid, Arg.var depths, ())
      k) m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hStruct (rom, fieldsBoff, off, cnt, tid, depths, ()) m _ _
    ⟨r, ds, R, hm, hfit, hfb, hbd, htidN, htidDs, hdsLen, hdsEq, hk⟩

private theorem call_rom_validate_node {Γ : Env} {rs : List Ty}
    (hNode : Γ.Has "bare_rom_validate_node" romValidateNodeSpec)
    {rom tid tagsBoff fieldsBoff depths : Val i64} {r : BareRom} {ds : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    {Q : Post rs} {X : XPost}
    (hm : (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) depths ds ⋆ R) m)
    (hsz32 : (encodeRom r).size < 2 ^ 32)
    (hN32 : r.nodes.size < 2 ^ 32) (hT32 : r.tags.size < 2 ^ 32) (hF32 : r.fields.size < 2 ^ 32)
    (htb : tagsBoff.toNat = 24 + 16 * r.nodes.size)
    (hfb : fieldsBoff.toNat = 24 + 16 * r.nodes.size + 8 * r.tags.size)
    (htid : tid.toNat < r.nodes.size) (htidDs : tid.toNat < ds.length) (hdsLen : ds.length < 2 ^ 32)
    (hdsEq : ∀ j, j < tid.toNat →
      (ds.getD j 0#64).toNat = nodeDepth r j ∧ nodeDepth r j ≤ r.maxDepth.toNat)
    (hk : if romNodeWfB r.nodes r.tags r.fields tid.toNat (r.nodes[tid.toNat]'htid) &&
        decide (nodeDepth r tid.toNat ≤ r.maxDepth.toNat) then
      ∀ ds' m', ds'.length = ds.length →
        (∀ j, j ≤ tid.toNat →
          (ds'.getD j 0#64).toNat = nodeDepth r j ∧ nodeDepth r j ≤ r.maxDepth.toNat) →
        (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) depths ds' ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m'
      else wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "bare_rom_validate_node"
      (Arg.var rom, Arg.var tid, Arg.var tagsBoff, Arg.var fieldsBoff, Arg.var depths, ()) k)
      m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hNode (rom, tid, tagsBoff, fieldsBoff, depths, ()) m _ _
    ⟨r, ds, R, hm, hsz32, hN32, hT32, hF32, htb, hfb, htid, htidDs, hdsLen, hdsEq, htid, hk⟩

private theorem strictlySorted_false_of_gt {tags : Array UInt64} {a b : Nat}
    (h : ¬ (a + b ≤ tags.size)) : strictlySortedU64SliceB tags a b = false := by
  cases b with
  | zero => rfl
  | succ k => unfold strictlySortedU64SliceB; simp [h]

private theorem unionArms_false_of_gt {tags : Array UInt64} {a b tid : Nat}
    (h : ¬ (a + 2 * b ≤ tags.size)) : unionArmsSliceB tags a b tid = false := by
  cases b with
  | zero => rfl
  | succ k => unfold unionArmsSliceB; simp [h]

private theorem bv64_add_u32_u64 {a : UInt32} {b : UInt64} {lim : Nat}
    (hb : b.toNat ≤ lim) (hlim : lim < 2 ^ 32) :
    (BitVec.ofNat 64 a.toNat + b.toBitVec).toNat = a.toNat + b.toNat := by
  have ha := a.toNat_lt
  have hbt : b.toBitVec.toNat = b.toNat := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hbt, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem bv64_add_u32_shl1 {a : UInt32} {b : UInt64} {lim : Nat}
    (hb : b.toNat ≤ lim) (hlim : lim < 2 ^ 32) :
    (BitVec.ofNat 64 a.toNat + (b.toBitVec <<< (1 : Nat))).toNat = a.toNat + 2 * b.toNat := by
  have ha := a.toNat_lt
  have hbt : b.toBitVec.toNat = b.toNat := rfl
  have hsh : (b.toBitVec <<< (1 : Nat)).toNat = 2 * b.toNat := by
    rw [BitVec.toNat_shiftLeft, hbt, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsh, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem bv64_depth_ne_max {d : Nat} (hd : d < 2 ^ 32) :
    (BitVec.ofNat 64 (1 + d)).toNat = 1 + d ∧
      BitVec.ofNat 64 (1 + d) ≠ 0xFFFFFFFFFFFFFFFF#64 := by
  have h1 : (BitVec.ofNat 64 (1 + d)).toNat = 1 + d := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨h1, fun h => ?_⟩
  have h2 := congrArg BitVec.toNat h; rw [h1] at h2
  have h3 : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  omega

private theorem nodeDepth_of_eq {r : BareRom} {tid : Nat} {nd : RomNode}
    (htid : tid < r.nodes.size) (hnd : r.nodes[tid]'htid = nd) :
    (nd.opc.toNat = 8 ∨ nd.opc.toNat = 9 ∨ nd.opc.toNat = 10 →
      nd.a.toNat < tid → nodeDepth r tid = 1 + nodeDepth r nd.a.toNat) ∧
    (nd.opc.toNat = 12 →
      nodeDepth r tid = 1 + maxUnionDepth r.nodes r.tags r.fields tid nd.a.toNat nd.b.toNat) ∧
    (nd.opc.toNat = 13 →
      nodeDepth r tid = 1 + maxStructDepth r.nodes r.tags r.fields tid nd.a.toNat nd.b.toNat) := by
  refine ⟨fun hopc haLt => ?_, fun h12 => ?_, fun h13 => ?_⟩
  · conv => lhs; unfold nodeDepth romNodeDepth
    simp only [htid, ↓reduceDIte, hnd, haLt]
    rcases hopc with h | h | h
    · simp only [u8_eq_of_toNat (b := opOpt) h, beq_self_eq_true, Bool.true_or, ↓reduceIte]; rfl
    · simp only [u8_eq_of_toNat (b := opListVar) h, beq_self_eq_true, Bool.or_true, Bool.true_or,
        ↓reduceIte]; rfl
    · simp only [u8_eq_of_toNat (b := opListFixed) h, beq_self_eq_true, Bool.or_true, ↓reduceIte]
      rfl
  · conv => lhs; unfold nodeDepth romNodeDepth
    simp only [htid, ↓reduceDIte, hnd, u8_eq_of_toNat (b := opUnion) h12,
      opUnion, opOpt, opListVar, opListFixed, opMap]
    rfl
  · conv => lhs; unfold nodeDepth romNodeDepth
    simp only [htid, ↓reduceDIte, hnd, u8_eq_of_toNat (b := opStruct) h13,
      opStruct, opOpt, opListVar, opListFixed, opMap, opUnion]
    rfl

private theorem single_child_body_ok {r : BareRom} {tid rom depths : Val i64}
    {nd : RomNode} {ds : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    {P : Prop} {J : Val i64 → Prop}
    (htid : tid.toNat < r.nodes.size) (hN32 : r.nodes.size < 2 ^ 32)
    (hndEq : r.nodes[tid.toNat]'htid = nd)
    (htidDs : tid.toNat < ds.length) (hfit : (encodeRom r).size < 2 ^ 60)
    (hmR : (bytes rom (encodeRom r).data.toList ⋆ (array64 depths ds ⋆ R)) mem)
    (hmD : (array64 depths ds ⋆ (bytes rom (encodeRom r).data.toList ⋆ R)) mem)
    (hdsLt32 : ∀ k, k < tid.toNat →
      (ds.getD k 0#64).toNat = nodeDepth r k ∧ nodeDepth r k < 2 ^ 32)
    (hopc : nd.opc.toNat = 8 ∨ nd.opc.toNat = 9 ∨ nd.opc.toNat = 10)
    (hmeta : nd.flags.toNat = 0 ∧
      (if nd.opc.toNat = 8 then nd.minBytes.toNat = 1 ∧ nd.b.toNat = 0
       else if nd.opc.toNat = 9 then nd.minBytes.toNat = 1 ∧ 1 ≤ nd.b.toNat
       else 1 ≤ nd.b.toNat ∧ 1 ≤ nd.minBytes.toNat))
    (haLt : nd.a.toNat < tid.toNat)
    (hret0 : romNodeWfB r.nodes r.tags r.fields tid.toNat nd = false → P)
    (hStep : ∀ dep : BitVec 64, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
      dep.toNat = nodeDepth r tid.toNat → J dep) :
    ∃ x, loadVal mem i8 (rom + (24 + (BitVec.ofNat 64 nd.a.toNat <<< (4 : Nat)))) = some x ∧
      ((BitVec.setWidth 64 x = 4 → P) ∧
       (BitVec.setWidth 64 x ≠ 4 →
         ∃ d, loadVal mem i64 (depths + BitVec.ofNat 64 nd.a.toNat * 8) = some d ∧
           J (1 + d))) := by
  have hlen := encodeRom_toList_length r
  have hfitL : (encodeRom r).data.toList.length < 2 ^ 60 := hfit
  have h64 : (encodeRom r).data.toList.length ≤ 2 ^ 64 := by omega
  have haN : nd.a.toNat < r.nodes.size := by omega
  have haDs : nd.a.toNat < ds.length := by omega
  have hwfEq := romNodeWfB_single_child (r := r) (tid := tid.toNat) hopc
  have hD := (nodeDepth_of_eq htid hndEq).1 hopc haLt
  refine load_bytes_step rom (24 + 16 * nd.a.toNat) (by omega) h64 hmR
    (addr_node_opc rom (by omega)) ?_
  rw [encodeRom_node_opc r haN]
  refine ⟨fun hv => hret0 (by
      have hv' := u8_eq_of_toNat (b := opVoid)
        ((bv64_eq_iff_u8_toNat (k := 4) (by decide)).mp hv)
      rw [hwfEq]; simp [haLt, haN, hv']),
    fun hnv => ?_⟩
  have hnvB : ((r.nodes[nd.a.toNat]'haN).opc != opVoid) = true := bne_iff_ne.mpr
    (fun h => hnv ((bv64_eq_iff_u8_toNat (k := 4) (by decide)).mpr (by rw [h]; rfl)))
  refine load_array64_step depths nd.a.toNat haDs hmD (addr_depths_ofNat depths (by omega)) ?_
  have hdA := hdsLt32 nd.a.toNat haLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem haDs, Option.getD_some] at hdA
  refine hStep (1 + ds[nd.a.toNat]'haDs) ?_ (by
    rw [hD, BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 by decide, hdA.1,
      Nat.mod_eq_of_lt (by omega)])
  rw [hwfEq]
  have hm2 := hmeta.2
  rcases hopc with h | h | h
  · simp only [h, ↓reduceIte] at hm2; simp [h, hmeta.1, hm2.1, hm2.2, haLt, haN, hnvB]
  · simp only [h, show (9 : Nat) ≠ 8 by decide, ↓reduceIte] at hm2
    simp [h, hmeta.1, hm2.1, hm2.2, haLt, haN, hnvB]
  · simp only [h, show (10 : Nat) ≠ 8 by decide, show (10 : Nat) ≠ 9 by decide, ↓reduceIte] at hm2
    simp [h, hmeta.1, hm2.1, hm2.2, haLt, haN, hnvB]

private theorem map_after_key_ok {r : BareRom} {tid rom depths : Val i64}
    {nd : RomNode} {ds : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    {P : Prop} {J : BitVec 64 → BitVec 64 → Prop}
    (htid : tid.toNat < r.nodes.size) (hN32 : r.nodes.size < 2 ^ 32)
    (hndEq : r.nodes[tid.toNat]'htid = nd)
    (htidDs : tid.toNat < ds.length) (hfit : (encodeRom r).size < 2 ^ 60)
    (hmR : (bytes rom (encodeRom r).data.toList ⋆ (array64 depths ds ⋆ R)) mem)
    (hmD : (array64 depths ds ⋆ (bytes rom (encodeRom r).data.toList ⋆ R)) mem)
    (hdsLt32 : ∀ k, k < tid.toNat →
      (ds.getD k 0#64).toNat = nodeDepth r k ∧ nodeDepth r k < 2 ^ 32)
    (h11 : nd.opc.toNat = 11) (hf : nd.flags.toNat = 0) (hm1 : nd.minBytes.toNat = 1)
    (hb2 : 2 ≤ nd.b.toNat) (ha2Bd : nd.a.toNat + 2 ≤ r.fields.size)
    (hktLt : (r.fields[nd.a.toNat]'(by omega)).toNat < tid.toNat)
    (hvtLt : (r.fields[nd.a.toNat + 1]'(by omega)).toNat < tid.toNat)
    (hnk : nodeIsKeyB (r.nodes[(r.fields[nd.a.toNat]'(by omega)).toNat]'(by omega)) = true)
    (hret0 : romNodeWfB r.nodes r.tags r.fields tid.toNat nd = false → P)
    (hCont : ∀ dk dv : BitVec 64,
      romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
      nodeDepth r tid.toNat = 1 + max dk.toNat dv.toNat →
      dk.toNat < 2 ^ 32 → dv.toNat < 2 ^ 32 → J dk dv) :
    ∃ x, loadVal mem i8
        (rom + (24 + (BitVec.ofNat 64
          (r.fields[nd.a.toNat + 1]'(by omega)).toNat <<< (4 : Nat)))) = some x ∧
      ((BitVec.setWidth 64 x = 4 → P) ∧
       (BitVec.setWidth 64 x ≠ 4 →
         ∃ dk, loadVal mem i64
           (depths + BitVec.ofNat 64 (r.fields[nd.a.toNat]'(by omega)).toNat * 8) = some dk ∧
         ∃ dv, loadVal mem i64
           (depths + BitVec.ofNat 64 (r.fields[nd.a.toNat + 1]'(by omega)).toNat * 8) = some dv ∧
         J dk dv)) := by
  have hlen := encodeRom_toList_length r
  have hfitL : (encodeRom r).data.toList.length < 2 ^ 60 := hfit
  have h64 : (encodeRom r).data.toList.length ≤ 2 ^ 64 := by omega
  have hktN : (r.fields[nd.a.toNat]'(by omega)).toNat < r.nodes.size := by omega
  have hvtN : (r.fields[nd.a.toNat + 1]'(by omega)).toNat < r.nodes.size := by omega
  have hktDs : (r.fields[nd.a.toNat]'(by omega)).toNat < ds.length := by omega
  have hvtDs : (r.fields[nd.a.toNat + 1]'(by omega)).toNat < ds.length := by omega
  have hwfEq := romNodeWfB_map (r := r) (tid := tid.toNat) h11
  refine load_bytes_step rom (24 + 16 * (r.fields[nd.a.toNat + 1]'(by omega)).toNat)
    (by omega) h64 hmR (addr_node_opc rom (by omega)) ?_
  rw [encodeRom_node_opc r hvtN]
  refine ⟨fun hv => hret0 (by
      have hv' := u8_eq_of_toNat (b := opVoid)
        ((bv64_eq_iff_u8_toNat (k := 4) (by decide)).mp hv)
      rw [hwfEq]; simp [ha2Bd, hktLt, hvtLt, hktN, hvtN, hv']),
    fun hnv => ?_⟩
  have hnvB : ((r.nodes[(r.fields[nd.a.toNat + 1]'(by omega)).toNat]'hvtN).opc != opVoid) = true :=
    bne_iff_ne.mpr (fun h =>
      hnv ((bv64_eq_iff_u8_toNat (k := 4) (by decide)).mpr (by rw [h]; rfl)))
  refine load_array64_step depths (r.fields[nd.a.toNat]'(by omega)).toNat hktDs
    hmD (addr_depths_ofNat depths (by omega)) ?_
  refine load_array64_step depths (r.fields[nd.a.toNat + 1]'(by omega)).toNat hvtDs
    hmD (addr_depths_ofNat depths (by omega)) ?_
  have hdk := hdsLt32 _ hktLt; have hdv := hdsLt32 _ hvtLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hktDs, Option.getD_some] at hdk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvtDs, Option.getD_some] at hdv
  have hndMap : nodeDepth r tid.toNat =
      1 + max (ds[(r.fields[nd.a.toNat]'(by omega)).toNat]'hktDs).toNat
        (ds[(r.fields[nd.a.toNat + 1]'(by omega)).toNat]'hvtDs).toNat := by
    conv => lhs; unfold nodeDepth romNodeDepth
    simp only [htid, ↓reduceDIte, hndEq, u8_eq_of_toNat (b := opMap) h11,
      opMap, opOpt, opListVar, opListFixed, show nd.a.toNat + 1 < r.fields.size by omega,
      hktLt, hvtLt]
    change 1 + max (nodeDepth r _) (nodeDepth r _) = _
    rw [hdk.1, hdv.1]
  have hwfMap : romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true := by
    rw [hwfEq]; simp [hf, hm1, hb2, ha2Bd, hktLt, hvtLt, hktN, hvtN, hnk, hnvB]
  exact hCont _ _ hwfMap hndMap (by rw [hdk.1]; exact hdk.2) (by rw [hdv.1]; exact hdv.2)

private theorem fixed_check_flags_ok {r : BareRom} {tid : Nat} {nd : RomNode}
    {P J01 J2 : Prop}
    (hfx : nd.opc.toNat = 2)
    (hret0 : romNodeWfB r.nodes r.tags r.fields tid nd = false → P)
    (hDoFl01 : (nd.flags.toNat = 0 ∨ nd.flags.toNat = 1) → J01)
    (hOk2 : (if nd.flags.toNat = 0 ∨ nd.flags.toNat = 1 then
        decide (nd.b.toNat = 1 ∨ nd.b.toNat = 2 ∨ nd.b.toNat = 4 ∨ nd.b.toNat = 8)
      else if nd.flags.toNat = 2 then decide (nd.b.toNat = 4 ∨ nd.b.toNat = 8)
      else decide (nd.flags.toNat = 3)) = true → J2) :
    (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) = 0 → J01) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) ≠ 0 →
      (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) = 1 → J01) ∧
      (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) ≠ 1 →
        (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) = 2 →
          (nd.b.toBitVec ≠ 4 → (nd.b.toBitVec ≠ 8 → P) ∧ (nd.b.toBitVec = 8 → J2)) ∧
          (nd.b.toBitVec = 4 → J2)) ∧
        (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) ≠ 2 →
          (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) ≠ 3 → P) ∧
          (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) = 3 → J2)))) := by
  have hwfEq := romNodeWfB_fixed (r := r) (tid := tid) hfx
  refine ⟨fun hf0 => hDoFl01 (Or.inl ((bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hf0)),
    fun hnf0 => ⟨fun hf1 =>
      hDoFl01 (Or.inr ((bv64_eq_iff_u8_toNat (k := 1) (by decide)).mp hf1)),
    fun hnf1 => ?_⟩⟩
  have hn01 : ¬ (nd.flags.toNat = 0 ∨ nd.flags.toNat = 1) := by
    have := u8_ne_of_bv64_ne (k := 0) (by decide) hnf0
    have := u8_ne_of_bv64_ne (k := 1) (by decide) hnf1; omega
  refine ⟨fun hf2 => ?_, fun hnf2 => ?_⟩
  · have h2 := (bv64_eq_iff_u8_toNat (k := 2) (by decide)).mp hf2
    refine ⟨fun h4' => ⟨fun h8' => hret0 (by
        rw [hwfEq]; simp [h2, u64_ne_of_bv64_ne (k := 4) (by decide) h4',
          u64_ne_of_bv64_ne (k := 8) (by decide) h8']),
      fun h8 => hOk2 (by simp [h2, u64_eq_of_bv64_eq (k := 8) (by decide) h8])⟩,
      fun h4 => hOk2 (by simp [h2, u64_eq_of_bv64_eq (k := 4) (by decide) h4])⟩
  · have hn2 := u8_ne_of_bv64_ne (k := 2) (by decide) hnf2
    refine ⟨fun hnf3 => hret0 (by
        rw [hwfEq]; simp [hn01, hn2, u8_ne_of_bv64_ne (k := 3) (by decide) hnf3]),
      fun hf3 => hOk2 (by simp [(bv64_eq_iff_u8_toNat (k := 3) (by decide)).mp hf3])⟩

private theorem fixed_fl01_ok {r : BareRom} {tid : Nat} {nd : RomNode} {P J : Prop}
    (hfx : nd.opc.toNat = 2) (hfl : nd.flags.toNat = 0 ∨ nd.flags.toNat = 1)
    (hret0 : romNodeWfB r.nodes r.tags r.fields tid nd = false → P)
    (hOk : (if nd.flags.toNat = 0 ∨ nd.flags.toNat = 1 then
        decide (nd.b.toNat = 1 ∨ nd.b.toNat = 2 ∨ nd.b.toNat = 4 ∨ nd.b.toNat = 8)
      else if nd.flags.toNat = 2 then decide (nd.b.toNat = 4 ∨ nd.b.toNat = 8)
      else decide (nd.flags.toNat = 3)) = true → J) :
    (nd.b.toBitVec ≠ 1 → (nd.b.toBitVec ≠ 2 → (nd.b.toBitVec ≠ 4 →
      (nd.b.toBitVec ≠ 8 → P) ∧ (nd.b.toBitVec = 8 → J)) ∧
      (nd.b.toBitVec = 4 → J)) ∧ (nd.b.toBitVec = 2 → J)) ∧
    (nd.b.toBitVec = 1 → J) := by
  have hwfEq := romNodeWfB_fixed (r := r) (tid := tid) hfx
  refine ⟨fun h1' => ⟨fun h2' => ⟨fun h4' => ⟨fun h8' => hret0 (by
      rw [hwfEq]; simp [hfl, u64_ne_of_bv64_ne (k := 1) (by decide) h1',
        u64_ne_of_bv64_ne (k := 2) (by decide) h2',
        u64_ne_of_bv64_ne (k := 4) (by decide) h4',
        u64_ne_of_bv64_ne (k := 8) (by decide) h8']),
    fun h8 => hOk (by simp [hfl, u64_eq_of_bv64_eq (k := 8) (by decide) h8])⟩,
    fun h4 => hOk (by simp [hfl, u64_eq_of_bv64_eq (k := 4) (by decide) h4])⟩,
    fun h2 => hOk (by simp [hfl, u64_eq_of_bv64_eq (k := 2) (by decide) h2])⟩,
    fun h1 => hOk (by simp [hfl, u64_eq_of_bv64_eq (k := 1) (by decide) h1])⟩

private theorem leaf5_or_void_ok {r : BareRom} {tid : Nat} {nd : RomNode}
    {P J : Prop} {minExp : Nat}
    (hwfEq : romNodeWfB r.nodes r.tags r.fields tid nd =
      (decide (nd.flags.toNat = 0) && decide (nd.minBytes.toNat = minExp) &&
        decide (nd.a.toNat = 0) && decide (nd.b.toNat = 0)))
    (hminLt : minExp < 2 ^ 64)
    (hret0 : romNodeWfB r.nodes r.tags r.fields tid nd = false → P)
    (hOk : romNodeWfB r.nodes r.tags r.fields tid nd = true → J) :
    (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) ≠ 0 → P) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) = 0 →
      (BitVec.ofNat 64 nd.minBytes.toNat ≠ BitVec.ofNat 64 minExp → P) ∧
      (BitVec.ofNat 64 nd.minBytes.toNat = BitVec.ofNat 64 minExp →
        (BitVec.ofNat 64 nd.a.toNat ≠ 0 → P) ∧
        (BitVec.ofNat 64 nd.a.toNat = 0 →
          (nd.b.toBitVec ≠ 0 → P) ∧ (nd.b.toBitVec = 0 → J)))) :=
  ⟨fun hf => hret0 (by rw [hwfEq]; simp [u8_ne_of_bv64_ne (k := 0) (by decide) hf]),
    fun hf => ⟨fun hm => hret0 (by rw [hwfEq]; simp [u16_ne_of_bv64_ne (k := minExp) hm]),
    fun hm => ⟨fun ha => hret0 (by rw [hwfEq]; simp [u32_ne_of_bv64_ne (k := 0) ha]),
    fun ha => ⟨fun hb => hret0 (by
      have : nd.b.toNat ≠ 0 := fun h => hb (BitVec.eq_of_toNat_eq h); rw [hwfEq]; simp [this]),
    fun hb => hOk (by rw [hwfEq]; simp [(bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hf,
      u16_eq_of_bv64_eq (k := minExp) hminLt hm, u32_eq_of_bv64_eq (k := 0) (by decide) ha,
      u64_eq_of_bv64_eq (k := 0) (by decide) hb])⟩⟩⟩⟩

private theorem enum_bounds_ok {r : BareRom} {tid : Nat} {nd : RomNode} {P J : Prop}
    (hT32 : r.tags.size < 2 ^ 32) (h7 : nd.opc.toNat = 7)
    (hret0 : romNodeWfB r.nodes r.tags r.fields tid nd = false → P)
    (hCont : nd.flags.toNat = 0 → nd.minBytes.toNat = 1 →
      nd.a.toNat + nd.b.toNat ≤ r.tags.size → J) :
    (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) ≠ 0 → P) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) = 0 →
      (BitVec.ofNat 64 nd.minBytes.toNat ≠ 1 → P) ∧
      (BitVec.ofNat 64 nd.minBytes.toNat = 1 →
        (nd.b.toBitVec = 0 → P) ∧
        (nd.b.toBitVec ≠ 0 →
          (BitVec.ult (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat) nd.b.toBitVec = true → P) ∧
          (BitVec.ult (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat) nd.b.toBitVec = false →
            (BitVec.ult (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat)
              (BitVec.ofNat 64 nd.a.toNat + nd.b.toBitVec) = true → P) ∧
            (BitVec.ult (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat)
              (BitVec.ofNat 64 nd.a.toNat + nd.b.toBitVec) = false → J))))) := by
  have hwfEq := romNodeWfB_enum (r := r) (tid := tid) h7
  have hnTBv : (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat).toNat = r.tags.size := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hT32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbBv : nd.b.toBitVec.toNat = nd.b.toNat := rfl
  refine ⟨fun hf => hret0 (by rw [hwfEq]; simp [u8_ne_of_bv64_ne (k := 0) (by decide) hf]),
    fun hf => ⟨fun hm1 => hret0 (by rw [hwfEq]; simp [u16_ne_of_bv64_ne (k := 1) hm1]),
    fun hm1 => ⟨fun hb0 => hret0 (by
      have : nd.b.toNat = 0 := congrArg BitVec.toNat hb0
      rw [hwfEq, this]; simp [strictlySortedU64SliceB]),
    fun _ => ⟨fun hbGt => hret0 (by
      simp only [BitVec.ult, hnTBv, hbBv] at hbGt; have := of_decide_eq_true hbGt
      rw [hwfEq, strictlySorted_false_of_gt (by omega)]; simp),
    fun hbLe => ?_⟩⟩⟩⟩
  have hble : nd.b.toNat ≤ r.tags.size := by
    simp only [BitVec.ult, hnTBv, hbBv] at hbLe; have := of_decide_eq_false hbLe; omega
  refine ⟨fun habGt => hret0 (by
      simp only [BitVec.ult, hnTBv, bv64_add_u32_u64 hble hT32] at habGt
      have := of_decide_eq_true habGt; rw [hwfEq, strictlySorted_false_of_gt (by omega)]; simp),
    fun habLe => hCont ((bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hf)
      (u16_eq_of_bv64_eq (k := 1) (by decide) hm1) (by
        simp only [BitVec.ult, hnTBv, bv64_add_u32_u64 hble hT32] at habLe
        have := of_decide_eq_false habLe; omega)⟩

private theorem union_bounds_ok {r : BareRom} {tid : Nat} {nd : RomNode} {P J : Prop}
    (hT32 : r.tags.size < 2 ^ 32) (h12 : nd.opc.toNat = 12)
    (hret0 : romNodeWfB r.nodes r.tags r.fields tid nd = false → P)
    (hCont : nd.flags.toNat = 0 → nd.minBytes.toNat = 1 →
      nd.a.toNat + 2 * nd.b.toNat ≤ r.tags.size → J) :
    (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) ≠ 0 → P) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) = 0 →
      (BitVec.ofNat 64 nd.minBytes.toNat ≠ 1 → P) ∧
      (BitVec.ofNat 64 nd.minBytes.toNat = 1 →
        (nd.b.toBitVec = 0 → P) ∧
        (nd.b.toBitVec ≠ 0 →
          (BitVec.ult (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat) nd.b.toBitVec = true → P) ∧
          (BitVec.ult (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat) nd.b.toBitVec = false →
            (BitVec.ult (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat)
              (BitVec.ofNat 64 nd.a.toNat + (nd.b.toBitVec <<< (1 : Nat))) = true → P) ∧
            (BitVec.ult (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat)
              (BitVec.ofNat 64 nd.a.toNat + (nd.b.toBitVec <<< (1 : Nat))) = false → J))))) := by
  have hwfEq := romNodeWfB_union (r := r) (tid := tid) h12
  have hnTBv : (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat).toNat = r.tags.size := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hT32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbBv : nd.b.toBitVec.toNat = nd.b.toNat := rfl
  refine ⟨fun hf => hret0 (by rw [hwfEq]; simp [u8_ne_of_bv64_ne (k := 0) (by decide) hf]),
    fun hf => ⟨fun hm1 => hret0 (by rw [hwfEq]; simp [u16_ne_of_bv64_ne (k := 1) hm1]),
    fun hm1 => ⟨fun hb0 => hret0 (by
      have : nd.b.toNat = 0 := congrArg BitVec.toNat hb0
      rw [hwfEq, this]; simp [unionArmsSliceB]),
    fun _ => ⟨fun hbGt => hret0 (by
      simp only [BitVec.ult, hnTBv, hbBv] at hbGt; have := of_decide_eq_true hbGt
      rw [hwfEq, unionArms_false_of_gt (by omega)]; simp),
    fun hbLe => ?_⟩⟩⟩⟩
  have hble : nd.b.toNat ≤ r.tags.size := by
    simp only [BitVec.ult, hnTBv, hbBv] at hbLe; have := of_decide_eq_false hbLe; omega
  refine ⟨fun habGt => hret0 (by
      simp only [BitVec.ult, hnTBv, bv64_add_u32_shl1 hble hT32] at habGt
      have := of_decide_eq_true habGt; rw [hwfEq, unionArms_false_of_gt (by omega)]; simp),
    fun habLe => hCont ((bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hf)
      (u16_eq_of_bv64_eq (k := 1) (by decide) hm1) (by
        simp only [BitVec.ult, hnTBv, bv64_add_u32_shl1 hble hT32] at habLe
        have := of_decide_eq_false habLe; omega)⟩

private theorem struct_bounds_ok {r : BareRom} {tid : Nat} {nd : RomNode} {P J : Prop}
    (hF32 : r.fields.size < 2 ^ 32) (h13 : nd.opc.toNat = 13)
    (hret0 : romNodeWfB r.nodes r.tags r.fields tid nd = false → P)
    (hCont : nd.flags.toNat = 0 → 1 ≤ nd.minBytes.toNat →
      nd.a.toNat + nd.b.toNat ≤ r.fields.size → J) :
    (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) ≠ 0 → P) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) = 0 →
      (BitVec.ofNat 64 nd.minBytes.toNat = 0 → P) ∧
      (BitVec.ofNat 64 nd.minBytes.toNat ≠ 0 →
        (nd.b.toBitVec = 0 → P) ∧
        (nd.b.toBitVec ≠ 0 →
          (BitVec.ult (BitVec.ofNat 64 (UInt32.ofNat r.fields.size).toNat)
            nd.b.toBitVec = true → P) ∧
          (BitVec.ult (BitVec.ofNat 64 (UInt32.ofNat r.fields.size).toNat)
            nd.b.toBitVec = false →
            (BitVec.ult (BitVec.ofNat 64 (UInt32.ofNat r.fields.size).toNat)
              (BitVec.ofNat 64 nd.a.toNat + nd.b.toBitVec) = true → P) ∧
            (BitVec.ult (BitVec.ofNat 64 (UInt32.ofNat r.fields.size).toNat)
              (BitVec.ofNat 64 nd.a.toNat + nd.b.toBitVec) = false → J))))) := by
  have hwfEq := romNodeWfB_struct (r := r) (tid := tid) h13
  have hnFBv : (BitVec.ofNat 64 (UInt32.ofNat r.fields.size).toNat).toNat = r.fields.size := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hF32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbBv : nd.b.toBitVec.toNat = nd.b.toNat := rfl
  refine ⟨fun hf => hret0 (by rw [hwfEq]; simp [u8_ne_of_bv64_ne (k := 0) (by decide) hf]),
    fun hf => ⟨fun hmb0 => hret0 (by
      rw [hwfEq]; simp [u16_eq_of_bv64_eq (k := 0) (by decide) hmb0]),
    fun hmbNe => ⟨fun hb0 => hret0 (by
      have : nd.b.toNat = 0 := congrArg BitVec.toNat hb0
      rw [hwfEq]; simp [structFieldsSliceB, this]),
    fun _ => ⟨fun hbGt => hret0 (by
      simp only [BitVec.ult, hnFBv, hbBv] at hbGt; have := of_decide_eq_true hbGt
      rw [hwfEq]; simp [structFieldsSliceB,
        show ¬ (nd.a.toNat + nd.b.toNat ≤ r.fields.size) by omega]),
    fun hbLe => ?_⟩⟩⟩⟩
  have hmbPos : 1 ≤ nd.minBytes.toNat := by have := u16_ne_of_bv64_ne (k := 0) hmbNe; omega
  have hble : nd.b.toNat ≤ r.fields.size := by
    simp only [BitVec.ult, hnFBv, hbBv] at hbLe; have := of_decide_eq_false hbLe; omega
  refine ⟨fun habGt => hret0 (by
      simp only [BitVec.ult, hnFBv, bv64_add_u32_u64 hble hF32] at habGt
      have := of_decide_eq_true habGt
      rw [hwfEq]; simp [structFieldsSliceB,
        show ¬ (nd.a.toNat + nd.b.toNat ≤ r.fields.size) by omega]),
    fun habLe => hCont ((bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hf) hmbPos (by
        simp only [BitVec.ult, hnFBv, bv64_add_u32_u64 hble hF32] at habLe
        have := of_decide_eq_false habLe; omega)⟩

private theorem addr_node_opc_var (rom tid : BitVec 64) (ht : tid.toNat < 2 ^ 32) :
    rom + (24 + (tid <<< (4 : Nat))) = rom + BitVec.ofNat 64 (24 + 16 * tid.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hsh : (tid <<< (4 : Nat)).toNat = 16 * tid.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 by decide,
      Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hsh, show (24 : BitVec 64).toNat = 24 by decide,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem addr_node_off_toNat (tid : BitVec 64) {k : Nat}
    (ht : tid.toNat < 2 ^ 32) (hk : k ≤ 16) :
    (24 + (tid <<< (4 : Nat)) + BitVec.ofNat 64 k).toNat = 24 + 16 * tid.toNat + k := by
  have hsh : (tid <<< (4 : Nat)).toNat = 16 * tid.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 by decide,
      Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have h1 : (24 + (tid <<< (4 : Nat))).toNat = 24 + 16 * tid.toNat := by
    rw [BitVec.toNat_add, hsh, show (24 : BitVec 64).toNat = 24 by decide,
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem addr_node_field (rom tid : BitVec 64) {k : Nat}
    (ht : tid.toNat < 2 ^ 32) (hk : k ≤ 16) :
    rom + (24 + (tid <<< (4 : Nat)) + BitVec.ofNat 64 k) =
      rom + BitVec.ofNat 64 (24 + 16 * tid.toNat + k) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [addr_node_off_toNat tid ht hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem map_bounds_ok {r : BareRom} {tid : Nat} {nd : RomNode} {P J : Prop}
    (hF32 : r.fields.size < 2 ^ 32) (h11 : nd.opc.toNat = 11)
    (hret0 : romNodeWfB r.nodes r.tags r.fields tid nd = false → P)
    (hCont : nd.flags.toNat = 0 → nd.minBytes.toNat = 1 →
      2 ≤ nd.b.toNat → nd.a.toNat + 2 ≤ r.fields.size → J) :
    (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) ≠ 0 → P) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 8 nd.flags.toNat) = 0 →
      (BitVec.ofNat 64 nd.minBytes.toNat ≠ 1 → P) ∧
      (BitVec.ofNat 64 nd.minBytes.toNat = 1 →
        (BitVec.ult nd.b.toBitVec 2 = true → P) ∧
        (BitVec.ult nd.b.toBitVec 2 = false →
          (BitVec.ult (BitVec.ofNat 64 (UInt32.ofNat r.fields.size).toNat)
            (BitVec.ofNat 64 nd.a.toNat + 2) = true → P) ∧
          (BitVec.ult (BitVec.ofNat 64 (UInt32.ofNat r.fields.size).toNat)
            (BitVec.ofNat 64 nd.a.toNat + 2) = false → J)))) := by
  have hwfEq := romNodeWfB_map (r := r) (tid := tid) h11
  have hnFBv : (BitVec.ofNat 64 (UInt32.ofNat r.fields.size).toNat).toNat = r.fields.size := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hF32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ha2Bv : (BitVec.ofNat 64 nd.a.toNat + 2).toNat = nd.a.toNat + 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans nd.a.toNat_lt (by decide)),
      show (2 : BitVec 64).toNat = 2 by decide,
      Nat.mod_eq_of_lt (by have := nd.a.toNat_lt; omega)]
  have hbBv : nd.b.toBitVec.toNat = nd.b.toNat := rfl
  refine ⟨fun hf => hret0 (by rw [hwfEq]; simp [u8_ne_of_bv64_ne (k := 0) (by decide) hf]),
    fun hf => ⟨fun hm1 => hret0 (by rw [hwfEq]; simp [u16_ne_of_bv64_ne (k := 1) hm1]),
    fun hm1 => ⟨fun hbLt2 => hret0 (by
      simp only [BitVec.ult, hbBv, show (2 : BitVec 64).toNat = 2 by decide] at hbLt2
      have hlt : nd.b.toNat < 2 := of_decide_eq_true hbLt2
      rw [hwfEq]; simp [show ¬ (2 ≤ nd.b.toNat) by omega]),
    fun hbGe2 => ⟨fun ha2Gt => hret0 (by
      simp only [BitVec.ult, hnFBv, ha2Bv] at ha2Gt; have := of_decide_eq_true ha2Gt
      rw [hwfEq]; simp [show ¬ (nd.a.toNat + 2 ≤ r.fields.size) by omega]),
    fun ha2Le => hCont ((bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hf)
      (u16_eq_of_bv64_eq (k := 1) (by decide) hm1)
      (by
        simp only [BitVec.ult, hbBv, show (2 : BitVec 64).toNat = 2 by decide] at hbGe2
        have := of_decide_eq_false hbGe2; omega)
      (by
        simp only [BitVec.ult, hnFBv, ha2Bv] at ha2Le
        have := of_decide_eq_false ha2Le; omega)⟩⟩⟩⟩

private theorem bad_opc_romNodeWfB_false {r : BareRom} {tid : Nat} {nd : RomNode}
    (h0 : nd.opc.toNat ≠ 0) (h1 : nd.opc.toNat ≠ 1) (h3 : nd.opc.toNat ≠ 3)
    (h5 : nd.opc.toNat ≠ 5) (h6 : nd.opc.toNat ≠ 6) (h4 : nd.opc.toNat ≠ 4)
    (h2 : nd.opc.toNat ≠ 2) (h7 : nd.opc.toNat ≠ 7) (h8 : nd.opc.toNat ≠ 8)
    (h9 : nd.opc.toNat ≠ 9) (h10 : nd.opc.toNat ≠ 10) (h11 : nd.opc.toNat ≠ 11)
    (h12 : nd.opc.toNat ≠ 12) (h13 : nd.opc.toNat ≠ 13) :
    romNodeWfB r.nodes r.tags r.fields tid nd = false := by
  unfold romNodeWfB
  simp [u8_beq_false_of_toNat (b := opUint) h0,
    u8_beq_false_of_toNat (b := opInt) h1,
    u8_beq_false_of_toNat (b := opBool) h3,
    u8_beq_false_of_toNat (b := opStr) h5,
    u8_beq_false_of_toNat (b := opDataVar) h6,
    u8_beq_false_of_toNat (b := opVoid) h4,
    u8_beq_false_of_toNat (b := opFixed) h2,
    u8_beq_false_of_toNat (b := opEnum) h7,
    u8_beq_false_of_toNat (b := opOpt) h8,
    u8_beq_false_of_toNat (b := opListVar) h9,
    u8_beq_false_of_toNat (b := opListFixed) h10,
    u8_beq_false_of_toNat (b := opMap) h11,
    u8_beq_false_of_toNat (b := opUnion) h12,
    u8_beq_false_of_toNat (b := opStruct) h13]

/-! ## 2. `bare_rom_validate_node_wp` (`<= 420` lines) -/

theorem bare_rom_validate_node_wp (Γ : Env)
    (hRD16 : Γ.Has "bare_rd_u16" rdU16Spec)
    (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec)
    (hKey : Γ.Has "bare_node_is_key" nodeIsKeySpec)
    (hEnum : Γ.Has "bare_check_enum_tags" checkEnumTagsSpec)
    (hUnion : Γ.Has "bare_check_union_arms" checkUnionArmsSpec)
    (hStruct : Γ.Has "bare_check_struct_fields" checkStructFieldsSpec) :
    ∀ xs m Q X, romValidateNodeSpec xs m Q X →
      Func.wp Γ bare_rom_validate_node_body xs m Q X := by
  rintro ⟨rom, tid, tagsBoff, fieldsBoff, depths, ⟨⟩⟩ mem Q X
    ⟨r, ds, R, hm, hsz32, hN32, hT32, hF32, htb, hfb, htid, htidDs, hdsLen, hdsEq, _, hQ⟩
  have hlen := encodeRom_toList_length r
  have hfit : (encodeRom r).size < 2 ^ 60 := by omega
  have hfitL : (encodeRom r).data.toList.length < 2 ^ 60 := hfit
  have h64 : (encodeRom r).data.toList.length ≤ 2 ^ 64 := by omega
  have hmR : (bytes rom (encodeRom r).data.toList ⋆ (array64 depths ds ⋆ R)) mem := by
    framecalc using hm
  have hmD : (array64 depths ds ⋆ (bytes rom (encodeRom r).data.toList ⋆ R)) mem := by
    framecalc using hm
  have hdsLt32 : ∀ k, k < tid.toNat →
      (ds.getD k 0#64).toNat = nodeDepth r k ∧ nodeDepth r k < 2 ^ 32 :=
    fun k hk => ⟨(hdsEq k hk).1, Nat.lt_of_le_of_lt (hdsEq k hk).2 r.maxDepth.toNat_lt⟩
  have htid32 : tid.toNat < 2 ^ 32 := by omega
  unfold Func.wp bare_rom_validate_node_body; wp_unfold
  refine call_rd_u32 hRD32 hmR (n := 8) rfl (by omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_header_maxDepth r) ?_; wp_unfold
  refine call_rd_u32 hRD32 hmR (n := 12) rfl (by omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_header_nFields r) ?_; wp_unfold
  refine call_rd_u32 hRD32 hmR (n := 16) rfl (by omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_header_nTags r) ?_; wp_unfold
  refine load_bytes_step rom (24 + 16 * tid.toNat) (by omega) h64 hmR
    (addr_node_opc_var rom tid htid32) ?_
  rw [encodeRom_node_opc r htid]
  refine load_bytes_step rom (24 + 16 * tid.toNat + 1) (by omega) h64 hmR
    (addr_node_field rom tid htid32 (k := 1) (by decide)) ?_
  rw [encodeRom_node_flags r htid]
  refine call_rd_u16 hRD16 hmR (n := 24 + 16 * tid.toNat + 2)
    (addr_node_off_toNat tid htid32 (k := 2) (by decide)) (by omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_node_minBytes r htid) ?_; wp_unfold
  refine call_rd_u32 hRD32 hmR (n := 24 + 16 * tid.toNat + 4)
    (addr_node_off_toNat tid htid32 (k := 4) (by decide)) (by omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_node_a r htid) ?_; wp_unfold
  refine call_rd_u64 hRD64 hmR (n := 24 + 16 * tid.toNat + 8)
    (addr_node_off_toNat tid htid32 (k := 8) (by decide)) (by omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_node_b r htid) ?_; wp_unfold
  generalize hndEq : r.nodes[tid.toNat]'htid = nd
  rw [hndEq] at hQ
  have hret0 : romNodeWfB r.nodes r.tags r.fields tid.toNat nd = false → Q (0#64, ()) mem :=
    fun h => by simpa [h] using hQ
  have hmdBv : (BitVec.ofNat 64 r.maxDepth.toNat).toNat = r.maxDepth.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans r.maxDepth.toNat_lt (by decide))]
  have hnFBv : (BitVec.ofNat 64 (UInt32.ofNat r.fields.size).toNat).toNat = r.fields.size := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hF32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnTBv : (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat).toNat = r.tags.size := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hT32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hminBv : (BitVec.ofNat 64 nd.minBytes.toNat).toNat = nd.minBytes.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans nd.minBytes.toNat_lt (by decide))]
  have haBv : (BitVec.ofNat 64 nd.a.toNat).toNat = nd.a.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans nd.a.toNat_lt (by decide))]
  have hbBv : nd.b.toBitVec.toNat = nd.b.toNat := rfl
  have hD := nodeDepth_of_eq htid hndEq
  rintro ⟨Jfin, ⟨⟩⟩ ⟨hJfin, ⟨⟩⟩
  have hFinish : ∀ dep : BitVec 64, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
      dep.toNat = nodeDepth r tid.toNat → Jfin (dep, ()) mem := fun dep hwf hdep => by
    refine hJfin (dep, ()) mem ?_; wp_unfold
    refine ⟨fun hgt => ?_, fun hle => ?_⟩
    · simp only [BitVec.ult, hmdBv, hdep] at hgt
      have hnotLe : ¬ (nodeDepth r tid.toNat ≤ r.maxDepth.toNat) := by
        have := of_decide_eq_true hgt; omega
      simpa [hwf, hnotLe] using hQ
    · simp only [BitVec.ult, hmdBv, hdep] at hle
      have hdepLe : nodeDepth r tid.toNat ≤ r.maxDepth.toNat := by
        have := of_decide_eq_false hle; omega
      have hQ' := hQ
      simp only [hwf, hdepLe, decide_true, Bool.and_self, ↓reduceIte] at hQ'
      refine store_array64_step depths tid.toNat dep htidDs hmD (by
        congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 by decide,
          Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]) ?_
      intro m' hm'
      refine hQ' (ds.set tid.toNat dep) m' List.length_set (fun k hk => ?_) (by framecalc using hm')
      by_cases hkeq : k = tid.toNat
      · subst hkeq; rw [getD0_set_self ds tid.toNat dep htidDs, hdep]; exact ⟨rfl, hdepLe⟩
      · rw [getD0_set_ne ds tid.toNat k dep hkeq]; exact hdsEq k (by omega)
  rintro ⟨Jleaf5, ⟨⟩⟩ ⟨hJleaf5, ⟨⟩⟩
  have hDoLeaf5 : (nd.opc.toNat = 0 ∨ nd.opc.toNat = 1 ∨ nd.opc.toNat = 3 ∨
      nd.opc.toNat = 5 ∨ nd.opc.toNat = 6) → Jleaf5 () mem := fun hopc => by
    refine hJleaf5 () mem ?_; wp_unfold
    have hdep0 : nodeDepth r tid.toNat = 0 := romNodeDepth_eq_zero_of_leaf htid (by
      rw [hndEq]; rcases hopc with h | h | h | h | h
      · exact Or.inl (u8_eq_of_toNat (b := opUint) h)
      · exact Or.inr (Or.inl (u8_eq_of_toNat (b := opInt) h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (u8_eq_of_toNat (b := opBool) h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (u8_eq_of_toNat (b := opStr) h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (u8_eq_of_toNat (b := opDataVar) h))))))))
    exact leaf5_or_void_ok (romNodeWfB_leaf5 (r := r) (tid := tid.toNat) hopc) (by decide)
      hret0 (fun hwf => hFinish 0#64 hwf hdep0.symm)
  wp_unfold
  refine ⟨fun h => hDoLeaf5 (Or.inl ((bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp h)),
    fun h0' => ⟨fun h =>
      hDoLeaf5 (Or.inr (Or.inl ((bv64_eq_iff_u8_toNat (k := 1) (by decide)).mp h))),
    fun h1' => ⟨fun h =>
      hDoLeaf5 (Or.inr (Or.inr (Or.inl ((bv64_eq_iff_u8_toNat (k := 3) (by decide)).mp h)))),
    fun h3' => ⟨fun h =>
      hDoLeaf5 (Or.inr (Or.inr (Or.inr (Or.inl
        ((bv64_eq_iff_u8_toNat (k := 5) (by decide)).mp h))))),
    fun h5' => ⟨fun h =>
      hDoLeaf5 (Or.inr (Or.inr (Or.inr (Or.inr
        ((bv64_eq_iff_u8_toNat (k := 6) (by decide)).mp h))))),
    fun h6' => ?_⟩⟩⟩⟩⟩
  have h0 := u8_ne_of_bv64_ne (k := 0) (by decide) h0'
  have h1 := u8_ne_of_bv64_ne (k := 1) (by decide) h1'
  have h3 := u8_ne_of_bv64_ne (k := 3) (by decide) h3'
  have h5 := u8_ne_of_bv64_ne (k := 5) (by decide) h5'
  have h6 := u8_ne_of_bv64_ne (k := 6) (by decide) h6'
  rintro ⟨J4, ⟨⟩⟩ ⟨hJ4, ⟨⟩⟩
  have hStepJ4 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
      dep.toNat = nodeDepth r tid.toNat → J4 (dep, ()) mem := fun dep hwf hd => by
    refine hJ4 (dep, ()) mem ?_; wp_unfold; exact hFinish dep hwf hd
  wp_unfold; refine ⟨fun hopc4 => ?_, fun hne4 => ?_⟩
  · have hv := (bv64_eq_iff_u8_toNat (k := 4) (by decide)).mp hopc4
    have hdep0 : nodeDepth r tid.toNat = 0 := romNodeDepth_eq_zero_of_leaf htid
      (by rw [hndEq]; exact Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (u8_eq_of_toNat (b := opVoid) hv))))))
    exact leaf5_or_void_ok (minExp := 0) (romNodeWfB_void (r := r) (tid := tid.toNat) hv)
      (by decide) hret0 (fun hwf => hStepJ4 0#64 hwf hdep0.symm)
  · have h4 := u8_ne_of_bv64_ne (k := 4) (by decide) hne4
    rintro ⟨J2, ⟨⟩⟩ ⟨hJ2, ⟨⟩⟩
    have hStepJ2 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
        dep.toNat = nodeDepth r tid.toNat → J2 (dep, ()) mem := fun dep hwf hd => by
      refine hJ2 (dep, ()) mem ?_; wp_unfold; exact hStepJ4 dep hwf hd
    wp_unfold; refine ⟨fun hopc2 => ?_, fun hne2 => ?_⟩
    · have hfx := (bv64_eq_iff_u8_toNat (k := 2) (by decide)).mp hopc2
      have hwfEq := romNodeWfB_fixed (r := r) (tid := tid.toNat) hfx
      have hdep0 : nodeDepth r tid.toNat = 0 := romNodeDepth_eq_zero_of_leaf htid
        (by rw [hndEq]; exact Or.inr (Or.inr (Or.inl (u8_eq_of_toNat (b := opFixed) hfx))))
      refine ⟨fun ha => hret0 (by rw [hwfEq]; simp [u32_ne_of_bv64_ne (k := 0) ha]),
        fun ha => ⟨fun hb0 => hret0 (by
          have : nd.b.toNat = 0 := congrArg BitVec.toNat hb0; rw [hwfEq]; simp [this]),
        fun hbNe0 => ?_⟩⟩
      have haZ := u32_eq_of_bv64_eq (k := 0) (by decide) ha
      have hbPos : 1 ≤ nd.b.toNat := by
        have : nd.b.toNat ≠ 0 := fun h => hbNe0 (BitVec.eq_of_toNat_eq h); omega
      rintro ⟨Jsat, ⟨⟩⟩ ⟨hJsat, ⟨⟩⟩
      have hAfterSat : ∀ sat : BitVec 64, sat.toNat = (satU16 nd.b.toNat).toNat →
          Jsat (sat, ()) mem := fun sat hsat => by
        refine hJsat (sat, ()) mem ?_; wp_unfold
        refine ⟨fun hmbNe => hret0 (by
            have : nd.minBytes.toNat ≠ (satU16 nd.b.toNat).toNat := fun h =>
              hmbNe (BitVec.eq_of_toNat_eq (by rw [hminBv, hsat, h]))
            rw [hwfEq]; simp [this]),
          fun hmbEq => ?_⟩
        have hmb : nd.minBytes.toNat = (satU16 nd.b.toNat).toNat := by
          have := congrArg BitVec.toNat hmbEq; rw [hminBv, hsat] at this; exact this
        rintro ⟨JflEnd, ⟨⟩⟩ ⟨hJflEnd, ⟨⟩⟩
        have hOkFixed : (if nd.flags.toNat = 0 ∨ nd.flags.toNat = 1 then
            decide (nd.b.toNat = 1 ∨ nd.b.toNat = 2 ∨ nd.b.toNat = 4 ∨ nd.b.toNat = 8)
          else if nd.flags.toNat = 2 then decide (nd.b.toNat = 4 ∨ nd.b.toNat = 8)
          else decide (nd.flags.toNat = 3)) = true → JflEnd () mem := fun hc => by
          refine hJflEnd () mem ?_; wp_unfold
          exact hStepJ2 0#64 (by rw [hwfEq, hc]; simp [haZ, hbPos, hmb]) hdep0.symm
        rintro ⟨Jfl01, ⟨⟩⟩ ⟨hJfl01, ⟨⟩⟩
        have hDoFl01 : (nd.flags.toNat = 0 ∨ nd.flags.toNat = 1) → Jfl01 () mem := fun hfl =>
          hJfl01 () mem (by wp_unfold; exact fixed_fl01_ok hfx hfl hret0 hOkFixed)
        wp_unfold
        refine ⟨fun hf0 => hDoFl01 (Or.inl ((bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hf0)),
          fun hnf0 => ⟨fun hf1 =>
            hDoFl01 (Or.inr ((bv64_eq_iff_u8_toNat (k := 1) (by decide)).mp hf1)),
          fun hnf1 => ?_⟩⟩
        rintro ⟨Jfl2, ⟨⟩⟩ ⟨hJfl2, ⟨⟩⟩
        have hOkFixed2 : (if nd.flags.toNat = 0 ∨ nd.flags.toNat = 1 then
            decide (nd.b.toNat = 1 ∨ nd.b.toNat = 2 ∨ nd.b.toNat = 4 ∨ nd.b.toNat = 8)
          else if nd.flags.toNat = 2 then decide (nd.b.toNat = 4 ∨ nd.b.toNat = 8)
          else decide (nd.flags.toNat = 3)) = true → Jfl2 () mem := fun hc => by
          refine hJfl2 () mem ?_; wp_unfold; exact hOkFixed hc
        wp_unfold
        exact ((fixed_check_flags_ok (r := r) (tid := tid.toNat) hfx hret0 hDoFl01
          hOkFixed2).2 hnf0).2 hnf1
      wp_unfold
      refine ⟨fun hlt65 => hAfterSat nd.b.toBitVec (by
          simp only [BitVec.ult, hbBv, show (65535 : BitVec 64).toNat = 65535 by decide] at hlt65
          have hlt : nd.b.toNat < 65535 := of_decide_eq_true hlt65
          unfold satU16; rw [hbBv, UInt16.toNat_ofNat']; omega),
        fun hge65 => hAfterSat 65535#64 (by
          simp only [BitVec.ult, hbBv, show (65535 : BitVec 64).toNat = 65535 by decide] at hge65
          have hge : 65535 ≤ nd.b.toNat := by have := of_decide_eq_false hge65; omega
          unfold satU16; rw [UInt16.toNat_ofNat']; change 65535 = _; omega)⟩
    · have h2 := u8_ne_of_bv64_ne (k := 2) (by decide) hne2
      rintro ⟨J7, ⟨⟩⟩ ⟨hJ7, ⟨⟩⟩
      have hStepJ7 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
          dep.toNat = nodeDepth r tid.toNat → J7 (dep, ()) mem := fun dep hwf hd => by
        refine hJ7 (dep, ()) mem ?_; wp_unfold; exact hStepJ2 dep hwf hd
      wp_unfold; refine ⟨fun hopc7 => ?_, fun hne7 => ?_⟩
      · have h7 := (bv64_eq_iff_u8_toNat (k := 7) (by decide)).mp hopc7
        have hwfEq := romNodeWfB_enum (r := r) (tid := tid.toNat) h7
        have hdep0 : nodeDepth r tid.toNat = 0 := romNodeDepth_eq_zero_of_leaf htid
          (by rw [hndEq]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (u8_eq_of_toNat (b := opEnum) h7))))))))
        refine enum_bounds_ok hT32 h7 hret0 fun hf hm1 habBd => ?_
        refine call_check_enum_tags hEnum hmR hfit htb (by rw [haBv]; exact habBd) ?_
        wp_unfold; rw [haBv, hbBv]
        cases hss : strictlySortedU64SliceB r.tags nd.a.toNat nd.b.toNat
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun _ => hret0 (by rw [hwfEq, hss]; simp), fun hne => absurd rfl hne⟩
        · simp only [↓reduceIte]
          refine ⟨fun h => absurd h (by decide), fun _ => hStepJ7 0#64 (by
            rw [hwfEq, hss]; simp [hf, hm1]) hdep0.symm⟩
      · have h7 := u8_ne_of_bv64_ne (k := 7) (by decide) hne7
        rintro ⟨J8, ⟨⟩⟩ ⟨hJ8, ⟨⟩⟩
        have hStepJ8 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
            dep.toNat = nodeDepth r tid.toNat → J8 (dep, ()) mem := fun dep hwf hd => by
          refine hJ8 (dep, ()) mem ?_; wp_unfold; exact hStepJ7 dep hwf hd
        wp_unfold; refine ⟨fun hopc8 => ?_, fun hne8 => ?_⟩
        · have h8 := (bv64_eq_iff_u8_toNat (k := 8) (by decide)).mp hopc8
          have hwfEq := romNodeWfB_single_child (r := r) (tid := tid.toNat) (Or.inl h8)
          refine ⟨fun hf => hret0 (by rw [hwfEq]; simp [u8_ne_of_bv64_ne (k := 0) (by decide) hf]),
            fun hf => ⟨fun hm1 => hret0 (by rw [hwfEq]; simp [h8, u16_ne_of_bv64_ne (k := 1) hm1]),
            fun hm1 => ⟨fun hb => hret0 (by
              have : nd.b.toNat ≠ 0 := fun h => hb (BitVec.eq_of_toNat_eq h)
              rw [hwfEq]; simp [h8, this]),
            fun hb => ⟨fun haGe => hret0 (by
              simp only [BitVec.ule, haBv] at haGe
              have : ¬ (nd.a.toNat < tid.toNat) := by have := of_decide_eq_true haGe; omega
              rw [hwfEq]; simp [this]),
            fun haLt' => ?_⟩⟩⟩⟩
          have haLt : nd.a.toNat < tid.toNat := by
            simp only [BitVec.ule, haBv] at haLt'; have := of_decide_eq_false haLt'; omega
          exact single_child_body_ok htid hN32 hndEq htidDs hfit hmR hmD hdsLt32 (Or.inl h8)
            ⟨(bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hf, by
              simp [h8, u16_eq_of_bv64_eq (k := 1) (by decide) hm1,
                u64_eq_of_bv64_eq (k := 0) (by decide) hb]⟩
            haLt hret0 (fun dep hwf hd => hStepJ8 dep hwf hd)
        · have h8 := u8_ne_of_bv64_ne (k := 8) (by decide) hne8
          rintro ⟨J9, ⟨⟩⟩ ⟨hJ9, ⟨⟩⟩
          have hStepJ9 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
              dep.toNat = nodeDepth r tid.toNat → J9 (dep, ()) mem := fun dep hwf hd => by
            refine hJ9 (dep, ()) mem ?_; wp_unfold; exact hStepJ8 dep hwf hd
          wp_unfold; refine ⟨fun hopc9 => ?_, fun hne9 => ?_⟩
          · have h9 := (bv64_eq_iff_u8_toNat (k := 9) (by decide)).mp hopc9
            have hwfEq := romNodeWfB_single_child (r := r) (tid := tid.toNat) (Or.inr (Or.inl h9))
            refine ⟨fun hf => hret0 (by
                rw [hwfEq]; simp [u8_ne_of_bv64_ne (k := 0) (by decide) hf]),
              fun hf => ⟨fun hm1 => hret0 (by
                rw [hwfEq]; simp [h9, u16_ne_of_bv64_ne (k := 1) hm1]),
              fun hm1 => ⟨fun hb0 => hret0 (by
                have : nd.b.toNat = 0 := congrArg BitVec.toNat hb0; rw [hwfEq]; simp [h9, this]),
              fun hbNe0 => ⟨fun haGe => hret0 (by
                simp only [BitVec.ule, haBv] at haGe
                have : ¬ (nd.a.toNat < tid.toNat) := by have := of_decide_eq_true haGe; omega
                rw [hwfEq]; simp [this]),
              fun haLt' => ?_⟩⟩⟩⟩
            have hbPos : 1 ≤ nd.b.toNat := by
              have : nd.b.toNat ≠ 0 := fun h => hbNe0 (BitVec.eq_of_toNat_eq h); omega
            have haLt : nd.a.toNat < tid.toNat := by
              simp only [BitVec.ule, haBv] at haLt'; have := of_decide_eq_false haLt'; omega
            exact single_child_body_ok htid hN32 hndEq htidDs hfit hmR hmD hdsLt32
              (Or.inr (Or.inl h9))
              ⟨(bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hf, by
                simp [h9, u16_eq_of_bv64_eq (k := 1) (by decide) hm1, hbPos]⟩
              haLt hret0 (fun dep hwf hd => hStepJ9 dep hwf hd)
          · have h9 := u8_ne_of_bv64_ne (k := 9) (by decide) hne9
            rintro ⟨J10, ⟨⟩⟩ ⟨hJ10, ⟨⟩⟩
            have hStepJ10 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
                dep.toNat = nodeDepth r tid.toNat → J10 (dep, ()) mem := fun dep hwf hd => by
              refine hJ10 (dep, ()) mem ?_; wp_unfold; exact hStepJ9 dep hwf hd
            wp_unfold; refine ⟨fun hopc10 => ?_, fun hne10 => ?_⟩
            · have h10 := (bv64_eq_iff_u8_toNat (k := 10) (by decide)).mp hopc10
              have hwfEq := romNodeWfB_single_child (r := r) (tid := tid.toNat)
                (Or.inr (Or.inr h10))
              refine ⟨fun hf => hret0 (by
                  rw [hwfEq]; simp [u8_ne_of_bv64_ne (k := 0) (by decide) hf]),
                fun hf => ⟨fun hb0 => hret0 (by
                  have : nd.b.toNat = 0 := congrArg BitVec.toNat hb0; rw [hwfEq]; simp [h10, this]),
                fun hbNe0 => ⟨fun hmb0 => hret0 (by
                  rw [hwfEq]; simp [h10, u16_eq_of_bv64_eq (k := 0) (by decide) hmb0]),
                fun hmbNe0 => ⟨fun haGe => hret0 (by
                  simp only [BitVec.ule, haBv] at haGe
                  have : ¬ (nd.a.toNat < tid.toNat) := by have := of_decide_eq_true haGe; omega
                  rw [hwfEq]; simp [this]),
                fun haLt' => ?_⟩⟩⟩⟩
              have hbPos : 1 ≤ nd.b.toNat := by
                have : nd.b.toNat ≠ 0 := fun h => hbNe0 (BitVec.eq_of_toNat_eq h); omega
              have hmbPos : 1 ≤ nd.minBytes.toNat := by
                have := u16_ne_of_bv64_ne (k := 0) hmbNe0; omega
              have haLt : nd.a.toNat < tid.toNat := by
                simp only [BitVec.ule, haBv] at haLt'; have := of_decide_eq_false haLt'; omega
              exact single_child_body_ok htid hN32 hndEq htidDs hfit hmR hmD hdsLt32
                (Or.inr (Or.inr h10))
                ⟨(bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hf, by simp [h10, hbPos, hmbPos]⟩
                haLt hret0 (fun dep hwf hd => hStepJ10 dep hwf hd)
            · have h10 := u8_ne_of_bv64_ne (k := 10) (by decide) hne10
              rintro ⟨J11, ⟨⟩⟩ ⟨hJ11, ⟨⟩⟩
              have hStepJ11 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
                  dep.toNat = nodeDepth r tid.toNat → J11 (dep, ()) mem := fun dep hwf hd => by
                refine hJ11 (dep, ()) mem ?_; wp_unfold; exact hStepJ10 dep hwf hd
              wp_unfold; refine ⟨fun hopc11 => ?_, fun hne11 => ?_⟩
              · have h11 := (bv64_eq_iff_u8_toNat (k := 11) (by decide)).mp hopc11
                have hwfEq := romNodeWfB_map (r := r) (tid := tid.toNat) h11
                refine map_bounds_ok hF32 h11 hret0 fun hf hm1 hb2 ha2Bd => ?_
                refine call_rd_u32 hRD32 hmR
                  (n := 24 + 16 * r.nodes.size + 8 * r.tags.size + 4 * nd.a.toNat)
                  (addr_field_u32 hfb (by omega) (by omega)) (by omega) hfitL
                  (by rw [toBA_encodeRom]; exact encodeRom_field_u32 r (by omega)) ?_; wp_unfold
                refine call_rd_u32 hRD32 hmR
                  (n := 24 + 16 * r.nodes.size + 8 * r.tags.size + 4 * (nd.a.toNat + 1))
                  (addr_field_u32_succ hfb (by omega) (by omega)) (by omega) hfitL
                  (by rw [toBA_encodeRom]; exact encodeRom_field_u32 r (by omega)) ?_; wp_unfold
                have hktBv : (BitVec.ofNat 64 (r.fields[nd.a.toNat]'(by omega)).toNat).toNat =
                    (r.fields[nd.a.toNat]'(by omega)).toNat := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                    (Nat.lt_trans (r.fields[nd.a.toNat]'(by omega)).toNat_lt (by decide))]
                have hvtBv : (BitVec.ofNat 64 (r.fields[nd.a.toNat + 1]'(by omega)).toNat).toNat =
                    (r.fields[nd.a.toNat + 1]'(by omega)).toNat := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                    (Nat.lt_trans (r.fields[nd.a.toNat + 1]'(by omega)).toNat_lt (by decide))]
                refine ⟨fun hktGe => hret0 (by
                    simp only [BitVec.ule, hktBv] at hktGe
                    have : ¬ ((r.fields[nd.a.toNat]'(by omega)).toNat < tid.toNat) := by
                      have := of_decide_eq_true hktGe; omega
                    rw [hwfEq]; simp [ha2Bd, this]),
                  fun hktLt' => ⟨fun hvtGe => hret0 (by
                    simp only [BitVec.ule, hvtBv] at hvtGe
                    have : ¬ ((r.fields[nd.a.toNat + 1]'(by omega)).toNat < tid.toNat) := by
                      have := of_decide_eq_true hvtGe; omega
                    rw [hwfEq]; simp [ha2Bd, this]),
                  fun hvtLt' => ?_⟩⟩
                have hktLt : (r.fields[nd.a.toNat]'(by omega)).toNat < tid.toNat := by
                  simp only [BitVec.ule, hktBv] at hktLt'; have := of_decide_eq_false hktLt'; omega
                have hvtLt : (r.fields[nd.a.toNat + 1]'(by omega)).toNat < tid.toNat := by
                  simp only [BitVec.ule, hvtBv] at hvtLt'; have := of_decide_eq_false hvtLt'; omega
                have hktN : (r.fields[nd.a.toNat]'(by omega)).toNat < r.nodes.size := by omega
                have hvtN : (r.fields[nd.a.toNat + 1]'(by omega)).toNat < r.nodes.size := by omega
                refine call_node_is_key hKey hmR hfit (by rw [hktBv]; exact hktN) ?_; wp_unfold
                have hKeyEq : r.nodes[(BitVec.ofNat 64
                    (r.fields[nd.a.toNat]'(by omega)).toNat).toNat]'(by rw [hktBv]; exact hktN) =
                    r.nodes[(r.fields[nd.a.toNat]'(by omega)).toNat]'hktN := by simp [hktBv]
                rw [hKeyEq]
                cases hnk : nodeIsKeyB (r.nodes[(r.fields[nd.a.toNat]'(by omega)).toNat]'hktN)
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  refine ⟨fun _ => hret0 (by
                      rw [hwfEq]; simp [ha2Bd, hktLt, hvtLt, hktN, hvtN, hnk]),
                    fun hne => absurd rfl hne⟩
                · simp only [↓reduceIte]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                  refine map_after_key_ok htid hN32 hndEq htidDs hfit hmR hmD hdsLt32 h11
                    hf hm1 hb2 ha2Bd hktLt hvtLt hnk hret0 ?_
                  intro dk dv hwfMap hndMap hdk32 hdv32
                  rintro ⟨Jmx, ⟨⟩⟩ ⟨hJmx, ⟨⟩⟩
                  have hDoMx : ∀ mx : BitVec 64, mx.toNat = max dk.toNat dv.toNat →
                      Jmx (mx, ()) mem := fun mx hmx => by
                    refine hJmx (mx, ()) mem ?_; wp_unfold
                    refine hStepJ11 (1 + mx) hwfMap ?_
                    rw [hndMap, BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 by decide, hmx,
                      Nat.mod_eq_of_lt (by omega)]
                  wp_unfold
                  refine ⟨fun hge => hDoMx dk (by
                      simp only [BitVec.ule] at hge; have := of_decide_eq_true hge; omega),
                    fun hlt => hDoMx dv (by
                      simp only [BitVec.ule] at hlt; have := of_decide_eq_false hlt; omega)⟩
              · have h11 := u8_ne_of_bv64_ne (k := 11) (by decide) hne11
                rintro ⟨J12, ⟨⟩⟩ ⟨hJ12, ⟨⟩⟩
                have hStepJ12 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
                    dep.toNat = nodeDepth r tid.toNat → J12 (dep, ()) mem := fun dep hwf hd => by
                  refine hJ12 (dep, ()) mem ?_; wp_unfold; exact hStepJ11 dep hwf hd
                wp_unfold; refine ⟨fun hopc12 => ?_, fun hne12 => ?_⟩
                · have h12 := (bv64_eq_iff_u8_toNat (k := 12) (by decide)).mp hopc12
                  have hwfEq := romNodeWfB_union (r := r) (tid := tid.toNat) h12
                  refine union_bounds_ok hT32 h12 hret0 fun hf hm1 habBd => ?_
                  refine call_check_union_arms hUnion hm hfit htb (by rw [haBv]; exact habBd)
                    (by omega) hdsLen hdsLt32 ?_; wp_unfold; rw [haBv, hbBv]
                  cases hua : unionArmsSliceB r.tags nd.a.toNat nd.b.toNat tid.toNat
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    refine ⟨fun _ => hret0 (by rw [hwfEq, hua]; simp), fun hne => absurd rfl hne⟩
                  · simp only [↓reduceIte]
                    have hmaxLt : maxUnionDepth r.nodes r.tags r.fields tid.toNat nd.a.toNat
                        nd.b.toNat < 2 ^ 32 := by
                      have := maxUnionDepth_le_of_lt (r := r) (tid := tid.toNat)
                        (off := nd.a.toNat) (cnt := nd.b.toNat) (lim := 2 ^ 32 - 1)
                        (fun k hk => by have := (hdsLt32 k hk).2; omega); omega
                    obtain ⟨hdepVal, hneMax⟩ := bv64_depth_ne_max hmaxLt
                    refine ⟨fun h => absurd h hneMax, fun _ => hStepJ12 _
                      (by rw [hwfEq, hua]; simp [hf, hm1]) (by rw [hdepVal, hD.2.1 h12])⟩
                · have h12 := u8_ne_of_bv64_ne (k := 12) (by decide) hne12
                  refine ⟨fun hopc13 => ?_, fun hne13 => ?_⟩
                  · have h13 := (bv64_eq_iff_u8_toNat (k := 13) (by decide)).mp hopc13
                    have hwfEq := romNodeWfB_struct (r := r) (tid := tid.toNat) h13
                    refine struct_bounds_ok hF32 h13 hret0 fun hf hmbPos habBd => ?_
                    refine call_check_struct_fields hStruct hm hfit hfb
                      (by rw [haBv]; exact habBd) (by omega) (by omega) hdsLen hdsLt32 ?_
                    wp_unfold; rw [haBv, hbBv]
                    cases hsf : structFieldsSliceB r.fields r.nodes nd.a.toNat nd.b.toNat tid.toNat
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      refine ⟨fun _ => hret0 (by rw [hwfEq, hsf]; simp), fun hne => absurd rfl hne⟩
                    · simp only [↓reduceIte]
                      have hmaxLt : maxStructDepth r.nodes r.tags r.fields tid.toNat nd.a.toNat
                          nd.b.toNat < 2 ^ 32 := by
                        have := maxStructDepth_le_of_lt (r := r) (tid := tid.toNat)
                          (off := nd.a.toNat) (cnt := nd.b.toNat) (lim := 2 ^ 32 - 1)
                          (fun k hk => by have := (hdsLt32 k hk).2; omega); omega
                      obtain ⟨hdepVal, hneMax⟩ := bv64_depth_ne_max hmaxLt
                      refine ⟨fun h => absurd h hneMax, fun _ => hStepJ12 _
                        (by rw [hwfEq, hsf]; simp [hf, hmbPos]) (by rw [hdepVal, hD.2.2 h13])⟩
                  · exact hret0 (bad_opc_romNodeWfB_false h0 h1 h3 h5 h6 h4 h2 h7 h8 h9 h10 h11
                      h12 (u8_ne_of_bv64_ne (k := 13) (by decide) hne13))

/-! ## 3. Whole-ROM Validator (`bare_rom_validate_wp`) -/

private theorem decodeU32At_exists {bs : List UInt8} {off : Nat} (h : off + 4 ≤ bs.length) :
    ∃ v : UInt32, decodeU32At (toBA bs) off = some (v, off + 4) :=
  ⟨_, decodeU32At_eq_of_le h⟩

private theorem allRomNodesWfB_le {nodes : Array RomNode} {tags : Array UInt64}
    {fields : Array UInt32} {n : Nat} (h : allRomNodesWfB nodes tags fields n = true) :
    ∀ k, k < n → ∀ hkn : k < nodes.size, romNodeWfB nodes tags fields k (nodes[k]'hkn) = true := by
  induction n with
  | zero => intro _ hk; omega
  | succ m ih =>
    unfold allRomNodesWfB at h; simp only [Bool.and_eq_true] at h
    intro k hk hkn
    by_cases hkm : k = m
    · subst hkm; simpa [hkn] using h.1
    · exact ih h.2 k (by omega) hkn

private theorem allRomNodesDepthLeB_le {nodes : Array RomNode} {tags : Array UInt64}
    {fields : Array UInt32} {lim n : Nat} (h : allRomNodesDepthLeB nodes tags fields lim n = true) :
    ∀ k, k < n → romNodeDepth nodes tags fields k ≤ lim := by
  induction n with
  | zero => intro _ hk; omega
  | succ m ih =>
    unfold allRomNodesDepthLeB at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro k hk
    by_cases hkm : k = m
    · subst hkm; exact h.1
    · exact ih h.2 k (by omega)

theorem bare_rom_validate_wp (Γ : Env)
    (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hNode : Γ.Has "bare_rom_validate_node" romValidateNodeSpec) :
    ∀ xs m Q X, romValidateSpec xs m Q X → Func.wp Γ bare_rom_validate_body xs m Q X := by
  rintro ⟨rom, romLen, depths, depthCap, ⟨⟩⟩ mem Q X
    ⟨romBs, ds, R, hm, hlen, hfit, hcapDs, hdsLen, hQ⟩
  have hmR : (bytes rom romBs ⋆ (array64 depths ds ⋆ R)) mem := by framecalc using hm
  have hRet0 : (∀ r : BareRom, decodeRom (toBA romBs) = some r →
      r.nodes.size ≤ depthCap.toNat → False) → Q (0#64, ()) mem := fun hno =>
    hQ 0#64 ds mem rfl hm (Or.inl rfl) (fun h => absurd h (by decide))
      (fun r hd hle => False.elim (hno r hd hle))
  unfold Func.wp bare_rom_validate_body
  wp_unfold
  refine ⟨fun hlt24 => ?_, fun hge24 => ?_⟩
  · have hlt : romBs.length < 24 := by
      simp only [BitVec.ult, hlen] at hlt24; have := of_decide_eq_true hlt24; bv_omega
    exact hRet0 (fun r hd _ => by
      obtain ⟨_, heq⟩ := encodeRom_of_decodeRom hd
      have hsz := congrArg ByteArray.size heq
      rw [encodeRom_size] at hsz; unfold romByteSize at hsz
      change _ = romBs.length at hsz; omega)
  · have hge : 24 ≤ romBs.length := by
      simp only [BitVec.ult, hlen] at hge24; have := of_decide_eq_false hge24; bv_omega
    obtain ⟨mg, h0⟩ := decodeU32At_exists (bs := romBs) (off := 0) (by omega)
    obtain ⟨nT, h4⟩ := decodeU32At_exists (bs := romBs) (off := 4) (by omega)
    obtain ⟨mD, h8⟩ := decodeU32At_exists (bs := romBs) (off := 8) (by omega)
    obtain ⟨nF, h12⟩ := decodeU32At_exists (bs := romBs) (off := 12) (by omega)
    obtain ⟨nG, h16⟩ := decodeU32At_exists (bs := romBs) (off := 16) (by omega)
    obtain ⟨rB, h20⟩ := decodeU32At_exists (bs := romBs) (off := 20) (by omega)
    have hHdrD : decodeRomHeaderAt (toBA romBs) 0 =
        some ({ magic := mg, nTypes := nT, maxDepth := mD,
                nFields := nF, nTags := nG, romBytes := rB }, 24) := by
      unfold decodeRomHeaderAt; simp only [h0, h4, h8, h12, h16, h20]
    refine call_rd_u32 hRD32 hmR (n := 0) rfl (by omega) hfit h0 ?_; wp_unfold
    have hmgBv : (BitVec.ofNat 64 mg.toNat).toNat = mg.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans mg.toNat_lt (by decide))]
    refine ⟨fun hmgNe => hRet0 (fun r hd _ => by
        unfold decodeRom at hd; rw [hHdrD] at hd
        have hne : mg ≠ bareRomMagic := fun h => hmgNe (BitVec.eq_of_toNat_eq (by
          rw [hmgBv, h]; rfl))
        simp [bne_iff_ne.mpr hne] at hd),
      fun hmgEq => ?_⟩
    have hmg : mg = bareRomMagic := u32_eq_of_toNat (by
      have := congrArg BitVec.toNat hmgEq; rw [hmgBv] at this; exact this)
    refine call_rd_u32 hRD32 hmR (n := 4) rfl (by omega) hfit h4 ?_; wp_unfold
    refine call_rd_u32 hRD32 hmR (n := 12) rfl (by omega) hfit h12 ?_; wp_unfold
    refine call_rd_u32 hRD32 hmR (n := 16) rfl (by omega) hfit h16 ?_; wp_unfold
    refine call_rd_u32 hRD32 hmR (n := 20) rfl (by omega) hfit h20 ?_; wp_unfold
    have hnTBv : (BitVec.ofNat 64 nT.toNat).toNat = nT.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans nT.toNat_lt (by decide))]
    have hnFBv : (BitVec.ofNat 64 nF.toNat).toNat = nF.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans nF.toNat_lt (by decide))]
    have hnGBv : (BitVec.ofNat 64 nG.toNat).toNat = nG.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans nG.toNat_lt (by decide))]
    have hrBBv : (BitVec.ofNat 64 rB.toNat).toNat = rB.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans rB.toNat_lt (by decide))]
    have hNtOfDec : ∀ r : BareRom, decodeRom (toBA romBs) = some r →
        r.nodes.size = nT.toNat := fun r hd => by
      obtain ⟨hwf, heq⟩ := encodeRom_of_decodeRom hd
      have h4r : decodeU32At (encodeRom r) 4 = some (UInt32.ofNat r.nodes.size, 8) := by
        unfold encodeRom encodeRomHeader romHeaderOf
        have h := decodeU32At_encodeU32_append (UInt32.ofNat r.nodes.size) (encodeU32 bareRomMagic)
          (encodeU32 r.maxDepth ++ encodeU32 (UInt32.ofNat r.fields.size) ++
            encodeU32 (UInt32.ofNat r.tags.size) ++
            encodeU32 (UInt32.ofNat (romByteSize r)) ++
            encodeSeq encodeRomNode r.nodes.toList ++ encodeSeq encodeU64 r.tags.toList ++
            encodeSeq encodeU32 r.fields.toList)
        simpa [encodeU32, encodeFixedLE_size, ByteArray.append_assoc] using h
      rw [← heq, h4r, Option.some.injEq, Prod.mk.injEq] at h4
      unfold BareRom.Wf romWfB u32Limit at hwf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      have hsz : nT.toNat = (UInt32.ofNat r.nodes.size).toNat := congrArg UInt32.toNat h4.1.symm
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hwf.1.1.1.1.1.2] at hsz; omega
    refine ⟨fun hnT0 => hRet0 (fun r hd _ => by
        have hz : nT.toNat = 0 := by
          have := congrArg BitVec.toNat hnT0; rw [hnTBv] at this; exact this
        have hwf := (encodeRom_of_decodeRom hd).1
        have hnsz := hNtOfDec r hd
        unfold BareRom.Wf romWfB at hwf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf; omega),
      fun hnTNe => ⟨fun hnTGt => hRet0 (fun r hd hle => by
        simp only [BitVec.ult, hnTBv] at hnTGt
        have hgt := of_decide_eq_true hnTGt; have hnsz := hNtOfDec r hd; omega),
      fun hnTLe => ?_⟩⟩
    have hnTPos : 1 ≤ nT.toNat := by
      have : nT.toNat ≠ 0 := fun h => hnTNe (BitVec.eq_of_toNat_eq (by rw [hnTBv, h]; rfl)); omega
    have hnTCap : nT.toNat ≤ depthCap.toNat := by
      simp only [BitVec.ult, hnTBv] at hnTLe; have := of_decide_eq_false hnTLe; omega
    have htBoffEq : (24 + (BitVec.ofNat 64 nT.toNat <<< (4 : Nat))).toNat = 24 + 16 * nT.toNat := by
      have hsh : (BitVec.ofNat 64 nT.toNat <<< (4 : Nat)).toNat = 16 * nT.toNat := by
        rw [BitVec.toNat_shiftLeft, hnTBv, Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 by decide,
          Nat.mul_comm, Nat.mod_eq_of_lt (by have := nT.toNat_lt; omega)]
      rw [BitVec.toNat_add, hsh, show (24 : BitVec 64).toNat = 24 by decide,
        Nat.mod_eq_of_lt (by have := nT.toNat_lt; omega)]
    have hfBoffEq : ((24 + (BitVec.ofNat 64 nT.toNat <<< (4 : Nat))) +
        BitVec.ofNat 64 (8 * (BitVec.ofNat 64 nG.toNat).toNat)).toNat =
        24 + 16 * nT.toNat + 8 * nG.toNat := by
      rw [BitVec.toNat_add, htBoffEq, BitVec.toNat_ofNat, hnGBv,
        Nat.mod_eq_of_lt (by have := nG.toNat_lt; omega),
        Nat.mod_eq_of_lt (by have := nT.toNat_lt; have := nG.toNat_lt; omega)]
    have hexpEq : (((24 + (BitVec.ofNat 64 nT.toNat <<< (4 : Nat))) +
        BitVec.ofNat 64 (8 * (BitVec.ofNat 64 nG.toNat).toNat)) +
        (BitVec.ofNat 64 nF.toNat <<< (2 : Nat))).toNat =
        24 + 16 * nT.toNat + 8 * nG.toNat + 4 * nF.toNat := by
      have hsh : (BitVec.ofNat 64 nF.toNat <<< (2 : Nat)).toNat = 4 * nF.toNat := by
        rw [BitVec.toNat_shiftLeft, hnFBv, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 by decide,
          Nat.mul_comm, Nat.mod_eq_of_lt (by have := nF.toNat_lt; omega)]
      rw [BitVec.toNat_add, hfBoffEq, hsh,
        Nat.mod_eq_of_lt (by have := nT.toNat_lt; have := nG.toNat_lt; have := nF.toNat_lt; omega)]
    refine ⟨fun hexpGe => hRet0 (fun r hd _ => by
        simp only [BitVec.ule, hexpEq] at hexpGe
        have hge32 : 2 ^ 32 ≤ 24 + 16 * nT.toNat + 8 * nG.toNat + 4 * nF.toNat := by
          have := of_decide_eq_true hexpGe; bv_omega
        unfold decodeRom at hd; rw [hHdrD] at hd
        have hne : rB.toNat ≠ 24 + 16 * nT.toNat + 8 * nG.toNat + 4 * nF.toNat := by
          have := rB.toNat_lt; omega
        simp [bne_iff_ne.mpr hne] at hd),
      fun hexpLt => ⟨fun hrbNe => hRet0 (fun r hd _ => by
        have hne : rB.toNat ≠ 24 + 16 * nT.toNat + 8 * nG.toNat + 4 * nF.toNat := fun h =>
          hrbNe (BitVec.eq_of_toNat_eq (by rw [hrBBv, hexpEq, h]))
        unfold decodeRom at hd; rw [hHdrD] at hd
        simp [bne_iff_ne.mpr hne] at hd),
      fun hrbEq => ⟨fun hrlNe => hRet0 (fun r hd _ => by
        have hne : (toBA romBs).size ≠ rB.toNat := fun h =>
          hrlNe (BitVec.eq_of_toNat_eq (by
            rw [hlen, ← congrArg BitVec.toNat hrbEq, hrBBv]; exact h))
        unfold decodeRom at hd; rw [hHdrD] at hd
        simp [bne_iff_ne.mpr hne] at hd),
      fun hrlEq => ?_⟩⟩⟩
    have hexp32 : 24 + 16 * nT.toNat + 8 * nG.toNat + 4 * nF.toNat < 2 ^ 32 := by
      simp only [BitVec.ule, hexpEq] at hexpLt; have := of_decide_eq_false hexpLt; bv_omega
    have hrbNat : 24 + 16 * nT.toNat + 8 * nG.toNat + 4 * nF.toNat = rB.toNat := by
      have := congrArg BitVec.toNat hrbEq; rw [hrBBv, hexpEq] at this; exact this.symm
    have hlenNat : romBs.length = rB.toNat := by
      have := congrArg BitVec.toNat hrlEq; rw [hlen, hexpEq, hrbNat] at this; exact this
    obtain ⟨r, hrBs, hrMD, hrN, hrT, hrF, hDecEq⟩ :=
      rawRom_of_header (hmg ▸ h0) h4 h8 h12 h16 h20 hrbNat hlenNat
    have hrSz32 : (encodeRom r).size < 2 ^ 32 := by
      rw [encodeRom_size]; unfold romByteSize; rw [hrN, hrT, hrF]; omega
    have hRomWfEq : romWfB r =
        (allRomNodesWfB r.nodes r.tags r.fields r.nodes.size &&
          allRomNodesDepthLeB r.nodes r.tags r.fields r.maxDepth.toNat r.nodes.size) := by
      unfold romWfB u32Limit romByteSize
      have h1 : 0 < r.nodes.size := by omega
      have h2 : r.nodes.size < 2 ^ 32 := by rw [hrN]; exact nT.toNat_lt
      have h3 : r.tags.size < 2 ^ 32 := by rw [hrT]; exact nG.toNat_lt
      have h4' : r.fields.size < 2 ^ 32 := by rw [hrF]; exact nF.toNat_lt
      have h5 : 24 + 16 * r.nodes.size + 8 * r.tags.size + 4 * r.fields.size < 2 ^ 32 := by
        rw [hrN, hrT, hrF]; omega
      simp [h1, h2, h3, h4', h5]
    refine wp_loop_inv (ts := [i64])
      (fun (tid, ()) ml => ∃ ds' : List (BitVec 64),
        ds'.length = ds.length ∧
        tid.toNat ≤ r.nodes.size ∧
        allRomNodesWfB r.nodes r.tags r.fields tid.toNat = true ∧
        allRomNodesDepthLeB r.nodes r.tags r.fields r.maxDepth.toNat tid.toNat = true ∧
        (∀ k, k < tid.toNat →
          (ds'.getD k 0#64).toNat = nodeDepth r k ∧ nodeDepth r k ≤ r.maxDepth.toNat) ∧
        (bytes rom romBs ⋆ array (t := i64) depths ds' ⋆ R) ml)
      (fun (tid, ()) _ => r.nodes.size - tid.toNat)
      (fun J hJ => ?_) (fun J (tid, ()) ml hinv ih => ?_)
    · exact hJ _ mem ⟨ds, rfl, Nat.zero_le _, rfl, rfl, fun _ hk => by simp at hk, hm⟩
    · rcases hinv with ⟨ds', hds'Len, htidLe, hwfPre, hdepPre, hds'Eq, hml⟩
      wp_unfold
      refine ⟨fun hlt' => ?_, fun hge' => ?_⟩
      · have htidLt : tid.toNat < r.nodes.size := by
          simp only [BitVec.ult, hnTBv] at hlt'; rw [hrN]; exact of_decide_eq_true hlt'
        refine call_rom_validate_node hNode (by rw [← hrBs]; exact hml) hrSz32
          (by rw [hrN]; exact nT.toNat_lt) (by rw [hrT]; exact nG.toNat_lt)
          (by rw [hrF]; exact nF.toNat_lt) (by rw [hrN]; exact htBoffEq)
          (by rw [hrN, hrT]; exact hfBoffEq) htidLt (by omega) (by omega) hds'Eq ?_
        cases hok : romNodeWfB r.nodes r.tags r.fields tid.toNat (r.nodes[tid.toNat]'htidLt) &&
            decide (nodeDepth r tid.toNat ≤ r.maxDepth.toNat)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          wp_unfold
          refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hwfFalse : romWfB r = false := by
            rw [hRomWfEq]
            by_cases hall : allRomNodesWfB r.nodes r.tags r.fields r.nodes.size &&
                allRomNodesDepthLeB r.nodes r.tags r.fields r.maxDepth.toNat r.nodes.size = true
            · simp only [Bool.and_eq_true] at hall
              have h1 := allRomNodesWfB_le hall.1 tid.toNat htidLt
              have h2 := allRomNodesDepthLeB_le hall.2 tid.toNat htidLt
              have hboth : (romNodeWfB r.nodes r.tags r.fields tid.toNat
                  (r.nodes[tid.toNat]'htidLt) &&
                  decide (nodeDepth r tid.toNat ≤ r.maxDepth.toNat)) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1 htidLt, h2⟩
              rw [hboth] at hok; cases hok
            · exact Bool.eq_false_iff.mpr hall
          have hnone : decodeRom (toBA romBs) = none := by rw [hDecEq, hwfFalse]; rfl
          exact hQ 0#64 ds' ml hds'Len hml (Or.inl rfl) (fun h => absurd h (by decide))
            (fun r' hd _ => by rw [hnone] at hd; cases hd)
        · simp only [↓reduceIte]
          intro ds'' m'' hds''Len hds''Eq hm''
          wp_unfold
          refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          have ht1 : (tid + 1).toNat = tid.toNat + 1 := by bv_omega
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          refine ih _ m'' (by dsimp only; rw [ht1]; omega)
            ⟨ds'', by rw [hds''Len, hds'Len], by rw [ht1]; omega, ?_, ?_, ?_,
              by rw [hrBs]; exact hm''⟩
          · rw [ht1]; unfold allRomNodesWfB; simp [htidLt, hok.1, hwfPre]
          · rw [ht1]; unfold allRomNodesDepthLeB
            have hdepTid : romNodeDepth r.nodes r.tags r.fields tid.toNat ≤
                r.maxDepth.toNat := hok.2
            simp [hdepTid, hdepPre]
          · intro k hk; rw [ht1] at hk; exact hds''Eq k (by omega)
      · have htidEq : tid.toNat = r.nodes.size := by
          simp only [BitVec.ult, hnTBv] at hge'; have := of_decide_eq_false hge'; omega
        have hwfTrue : romWfB r = true := by rw [hRomWfEq, ← htidEq, hwfPre, hdepPre]; rfl
        have hsome : decodeRom (toBA romBs) = some r := by rw [hDecEq, hwfTrue]; rfl
        exact hQ 1#64 ds' ml hds'Len hml (Or.inr rfl)
          (fun _ => ⟨r, hsome, by omega⟩) (fun _ _ _ => rfl)

end

end LeanQbe.T.Frontend.Bare.Vm
