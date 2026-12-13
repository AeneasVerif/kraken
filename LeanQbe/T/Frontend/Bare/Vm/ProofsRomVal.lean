/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Vm.ProofsRom
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BvBits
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

/-! ## 1. Pure Per-Opcode `romNodeWfB`, Address, & Call Helpers -/

private theorem u16_eq_of_toNat {a b : UInt16} (h : a.toNat = b.toNat) : a = b :=
  (BvBits.u16_eq_iff a b).mpr h
private theorem u32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  (BvBits.u32_eq_iff a b).mpr h
private theorem u64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  (BvBits.u64_eq_iff a b).mpr h

private theorem u8_beq_false_of_toNat {a b : UInt8} (h : a.toNat ≠ b.toNat) : (a == b) = false :=
  beq_false_of_ne (fun he => h (congrArg UInt8.toNat he))

meta section

macro "rom_off" : tactic => `(tactic| (
  try dsimp only [Arg.val]
  try (congr 1; apply BitVec.eq_of_toNat_eq)
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, show (2 : Nat) ^ 1 = 2 from rfl, show (2 : Nat) ^ 2 = 4 from rfl,
    show (2 : Nat) ^ 3 = 8 from rfl, show (2 : Nat) ^ 4 = 16 from rfl, Nat.reduceMod]
  wnf_omega))

end

private theorem u16_eq_of_bv64_eq {x : UInt16} {k : Nat} (hk : k < 2 ^ 64)
    (h : BitVec.ofNat 64 x.toNat = BitVec.ofNat 64 k) : x.toNat = k := by wnf_omega

private theorem u16_ne_of_bv64_ne {x : UInt16} {k : Nat}
    (h : BitVec.ofNat 64 x.toNat ≠ BitVec.ofNat 64 k) : x.toNat ≠ k :=
  fun he => h (by rw [he])

private theorem u32_eq_of_bv64_eq {x : UInt32} {k : Nat} (hk : k < 2 ^ 64)
    (h : BitVec.ofNat 64 x.toNat = BitVec.ofNat 64 k) : x.toNat = k := by wnf_omega

private theorem u32_ne_of_bv64_ne {x : UInt32} {k : Nat}
    (h : BitVec.ofNat 64 x.toNat ≠ BitVec.ofNat 64 k) : x.toNat ≠ k :=
  fun he => h (by rw [he])

private theorem u64_eq_of_bv64_eq {x : UInt64} {k : Nat} (hk : k < 2 ^ 64)
    (h : x.toBitVec = BitVec.ofNat 64 k) : x.toNat = k := by wnf_omega

private theorem u64_ne_of_bv64_ne {x : UInt64} {k : Nat} (hk : k < 2 ^ 64)
    (h : x.toBitVec ≠ BitVec.ofNat 64 k) : x.toNat ≠ k :=
  fun he => h (by wnf_omega)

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
          let ktid := (r.fields[nd.a.toNat]'(Nat.lt_of_lt_of_le
            (Nat.lt_add_of_pos_right (by decide)) hbd)).toNat
          let vtid := (r.fields[nd.a.toNat + 1]'(Nat.lt_of_lt_of_le
            (Nat.lt_succ_self _) hbd)).toNat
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

private theorem strictlySorted_false_of_gt {tags : Array UInt64} {a b : Nat}
    (h : ¬ (a + b ≤ tags.size)) : strictlySortedU64SliceB tags a b = false := by
  cases b with
  | zero => rfl
  | succ k => unfold strictlySortedU64SliceB; simp only [h, ↓reduceDIte]

private theorem unionArms_false_of_gt {tags : Array UInt64} {a b tid : Nat}
    (h : ¬ (a + 2 * b ≤ tags.size)) : unionArmsSliceB tags a b tid = false := by
  cases b with
  | zero => rfl
  | succ k => unfold unionArmsSliceB; simp only [h, ↓reduceDIte]

private theorem bv64_add_u32_u64 {a : UInt32} {b : UInt64} {lim : Nat}
    (hb : b.toNat ≤ lim) (hlim : lim < 2 ^ 32) :
    (BitVec.ofNat 64 a.toNat + b.toBitVec).toNat = a.toNat + b.toNat := by wnf_omega

private theorem bv64_add_u32_shl1 {a : UInt32} {b : UInt64} {lim : Nat}
    (hb : b.toNat ≤ lim) (hlim : lim < 2 ^ 32) :
    (BitVec.ofNat 64 a.toNat + (b.toBitVec <<< (1 : Nat))).toNat = a.toNat + 2 * b.toNat := by
  wnf_omega

private theorem bv64_depth_ne_max {d : Nat} (hd : d < 2 ^ 32) :
    (BitVec.ofNat 64 (1 + d)).toNat = 1 + d ∧
      BitVec.ofNat 64 (1 + d) ≠ 0xFFFFFFFFFFFFFFFF#64 := by
  refine ⟨by wnf_omega, fun h => ?_⟩
  have h1 := congrArg BitVec.toNat h
  have h2 : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  wnf_omega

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

private theorem bad_opc_romNodeWfB_false {r : BareRom} {tid : Nat} {nd : RomNode}
    (hGt7 : 7 < nd.opc.toNat) (h8 : nd.opc.toNat ≠ 8)
    (h9 : nd.opc.toNat ≠ 9) (h10 : nd.opc.toNat ≠ 10) (h11 : nd.opc.toNat ≠ 11)
    (h12 : nd.opc.toNat ≠ 12) (h13 : nd.opc.toNat ≠ 13) :
    romNodeWfB r.nodes r.tags r.fields tid nd = false := by
  unfold romNodeWfB
  simp [u8_beq_false_of_toNat (b := opUint) (by change nd.opc.toNat ≠ 0; wnf_omega),
    u8_beq_false_of_toNat (b := opInt) (by change nd.opc.toNat ≠ 1; wnf_omega),
    u8_beq_false_of_toNat (b := opBool) (by change nd.opc.toNat ≠ 3; wnf_omega),
    u8_beq_false_of_toNat (b := opStr) (by change nd.opc.toNat ≠ 5; wnf_omega),
    u8_beq_false_of_toNat (b := opDataVar) (by change nd.opc.toNat ≠ 6; wnf_omega),
    u8_beq_false_of_toNat (b := opVoid) (by change nd.opc.toNat ≠ 4; wnf_omega),
    u8_beq_false_of_toNat (b := opFixed) (by change nd.opc.toNat ≠ 2; wnf_omega),
    u8_beq_false_of_toNat (b := opEnum) (by change nd.opc.toNat ≠ 7; wnf_omega),
    u8_beq_false_of_toNat (b := opOpt) h8,
    u8_beq_false_of_toNat (b := opListVar) h9,
    u8_beq_false_of_toNat (b := opListFixed) h10,
    u8_beq_false_of_toNat (b := opMap) h11,
    u8_beq_false_of_toNat (b := opUnion) h12,
    u8_beq_false_of_toNat (b := opStruct) h13]

/-! ## 2. `bare_rom_validate_node_wp` (`<= 420` lines) -/

private theorem single_child_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {r : BareRom} {tid rom depths : Val i64} {nd : RomNode}
    {ds : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64} {J : Cont [i64]}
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
    (hret0 : romNodeWfB r.nodes r.tags r.fields tid.toNat nd = false → Q (0#64, ()) mem)
    (hStep : ∀ dep : BitVec 64, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
      dep.toNat = nodeDepth r tid.toNat → J (dep, ()) mem) :
    wp Γ Q X
      (.let_ (Op.mk (.shl i64) (Arg.var (BitVec.ofNat 64 nd.a.toNat), Arg.imm 4, ())) fun p =>
       .let_ (Op.mk (.add i64) (Arg.imm 24, Arg.var p.fst, ())) fun p =>
       .let_ (Op.mk (.add i64) (Arg.var rom, Arg.var p.fst, ())) fun p =>
       .load i8 (Arg.var p.fst) fun ld =>
       .let_ (Op.mk (.zext 8 64) (Arg.var ld, ())) fun p =>
       .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
       .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
         (.let_ (Op.mk (.mul i64) (Arg.var (BitVec.ofNat 64 nd.a.toNat), Arg.imm 8, ())) fun p =>
          .let_ (Op.mk (.add i64) (Arg.var depths, Arg.var p.fst, ())) fun p =>
          .load i64 (Arg.var p.fst) fun ld =>
          .let_ (Op.mk (.add i64) (Arg.imm 1, Arg.var ld, ())) fun p =>
          .jump J (Arg.var p.fst, ()))) mem := by
  have hlen := encodeRom_toList_length r
  have hfitL : (encodeRom r).data.toList.length < 2 ^ 60 := hfit
  have h64 : (encodeRom r).data.toList.length ≤ 2 ^ 64 := by wnf_omega
  have haN : nd.a.toNat < r.nodes.size := by wnf_omega
  have haDs : nd.a.toNat < ds.length := by wnf_omega
  have hwfEq := romNodeWfB_single_child (r := r) (tid := tid.toNat) hopc
  have hD := (nodeDepth_of_eq htid hndEq).1 hopc haLt
  c0_hstraight
  refine wp_load_u8 rom (24 + 16 * nd.a.toNat) (by wnf_omega) h64 hmR (by rom_off) ?_
  rw [encodeRom_node_opc r haN]
  c0_hsplit_nobound
  · have hv' := u8_eq_of_toNat (b := opVoid)
      ((bv64_eq_iff_u8_toNat (k := 4) (by decide)).mp hc)
    clear hc; c0_hstraight
    exact hret0 (by rw [hwfEq]; simp [haLt, haN, hv'])
  · have hnvB : ((r.nodes[nd.a.toNat]'haN).opc != opVoid) = true := bne_iff_ne.mpr
      (fun h => hc ((bv64_eq_iff_u8_toNat (k := 4) (by decide)).mpr (by rw [h]; rfl)))
    clear hc; c0_hstraight
    refine wp_load_u64 depths nd.a.toNat haDs hmD (by rom_off) ?_
    c0_hstraight
    have hdA := hdsLt32 nd.a.toNat haLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem haDs, Option.getD_some] at hdA
    refine hStep (1 + ds[nd.a.toNat]'haDs) ?_ (by
      rw [hD, BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 by decide, hdA.1,
        Nat.mod_eq_of_lt (by wnf_omega)])
    rw [hwfEq]
    have hm2 := hmeta.2
    rcases hopc with h | h | h
    · simp only [h, ↓reduceIte] at hm2; simp [h, hmeta.1, hm2.1, hm2.2, haLt, haN, hnvB]
    · simp only [h, show (9 : Nat) ≠ 8 by decide, ↓reduceIte] at hm2
      simp [h, hmeta.1, hm2.1, hm2.2, haLt, haN, hnvB]
    · simp only [h, show (10 : Nat) ≠ 8 by decide, show (10 : Nat) ≠ 9 by decide, ↓reduceIte] at hm2
      simp [h, hmeta.1, hm2.1, hm2.2, haLt, haN, hnvB]

private theorem validate_node_le7_wp (Γ : Env)
    (hRD16 : Γ.Has "bare_rd_u16" rdU16Spec)
    (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec)
    (hEnum : Γ.Has "bare_check_enum_tags" checkEnumTagsSpec)
    {rom tid tagsBoff fieldsBoff depths : Val i64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {r : BareRom} {ds : List (BitVec 64)} {R : Mem 64 → Prop}
    (hm : (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) depths ds ⋆ R) mem)
    (hsz32 : (encodeRom r).size < 2 ^ 32)
    (hN32 : r.nodes.size < 2 ^ 32) (hT32 : r.tags.size < 2 ^ 32)
    (htb : tagsBoff.toNat = 24 + 16 * r.nodes.size)
    (htid : tid.toNat < r.nodes.size) (htidDs : tid.toNat < ds.length)
    (hdsEq : ∀ k, k < tid.toNat →
      (ds.getD k 0#64).toNat = nodeDepth r k ∧ nodeDepth r k ≤ r.maxDepth.toNat)
    (hopc7 : (r.nodes[tid.toNat]'htid).opc.toNat ≤ 7)
    (hQ : if (romNodeWfB r.nodes r.tags r.fields tid.toNat (r.nodes[tid.toNat]'htid) &&
        decide (nodeDepth r tid.toNat ≤ r.maxDepth.toNat)) = true then
      ∀ ds' m', ds'.length = ds.length →
        (∀ k, k ≤ tid.toNat →
          (ds'.getD k 0#64).toNat = nodeDepth r k ∧ nodeDepth r k ≤ r.maxDepth.toNat) →
        (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) depths ds' ⋆ R) m' → Q (1, ()) m'
      else Q (0, ()) mem) :
    Func.wp Γ bare_rom_validate_node_body
      (rom, tid, tagsBoff, fieldsBoff, depths, ()) mem Q X := by
  have hlen := encodeRom_toList_length r
  have hfit : (encodeRom r).size < 2 ^ 60 := by wnf_omega
  have hfitL : (encodeRom r).data.toList.length < 2 ^ 60 := hfit
  have h64 : (encodeRom r).data.toList.length ≤ 2 ^ 64 := by wnf_omega
  have hmR : (bytes rom (encodeRom r).data.toList ⋆ (array64 depths ds ⋆ R)) mem := by
    sep_frame hm using [imp_array64]
  have hmD : (array64 depths ds ⋆ (bytes rom (encodeRom r).data.toList ⋆ R)) mem := by
    sep_frame hm using [imp_array64]
  have htid32 : tid.toNat < 2 ^ 32 := by wnf_omega
  unfold Func.wp bare_rom_validate_node_body
  c0_hstraight
  refine call_rd_u32 hRD32 hmR (n := 8) rfl (by wnf_omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_header_maxDepth r) ?_; c0_hstraight
  refine call_rd_u32 hRD32 hmR (n := 12) rfl (by wnf_omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_header_nFields r) ?_; c0_hstraight
  refine call_rd_u32 hRD32 hmR (n := 16) rfl (by wnf_omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_header_nTags r) ?_; c0_hstraight
  refine wp_load_u8 rom (24 + 16 * tid.toNat) (by wnf_omega) h64 hmR (by rom_off) ?_
  rw [encodeRom_node_opc r htid]; c0_hstraight
  refine wp_load_u8 rom (24 + 16 * tid.toNat + 1) (by wnf_omega) h64 hmR (by rom_off) ?_
  rw [encodeRom_node_flags r htid]; c0_hstraight
  refine call_rd_u16 hRD16 hmR (n := 24 + 16 * tid.toNat + 2)
    (by rom_off) (by wnf_omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_node_minBytes r htid) ?_; c0_hstraight
  refine call_rd_u32 hRD32 hmR (n := 24 + 16 * tid.toNat + 4)
    (by rom_off) (by wnf_omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_node_a r htid) ?_; c0_hstraight
  refine call_rd_u64 hRD64 hmR (n := 24 + 16 * tid.toNat + 8)
    (by rom_off) (by wnf_omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_node_b r htid) ?_; c0_hstraight
  generalize hndEq : r.nodes[tid.toNat]'htid = nd
  rw [hndEq] at hQ hopc7
  have hret0 : romNodeWfB r.nodes r.tags r.fields tid.toNat nd = false → Q (0#64, ()) mem :=
    fun h => by simp only [h, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
  have hmdBv : (BitVec.ofNat 64 r.maxDepth.toNat).toNat = r.maxDepth.toNat := by wnf_omega
  have hnTBv : (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat).toNat = r.tags.size := by
    wnf_omega
  have hminBv : (BitVec.ofNat 64 nd.minBytes.toNat).toNat = nd.minBytes.toNat := by wnf_omega
  have haBv : (BitVec.ofNat 64 nd.a.toNat).toNat = nd.a.toNat := by wnf_omega
  have hbBv : nd.b.toBitVec.toNat = nd.b.toNat := rfl
  refine wp_unroll_group fun Jfin hJfin => ?_
  have hFinish : ∀ dep : BitVec 64, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
      dep.toNat = nodeDepth r tid.toNat → Jfin (dep, ()) mem := fun dep hwf hdep => by
    refine hJfin (dep, ()) mem ?_
    c0_hsplit_nobound
    · have hnotLe : ¬ (nodeDepth r tid.toNat ≤ r.maxDepth.toNat) := by wnf_omega
      clear hc; c0_hstraight
      simp only [hwf, hnotLe, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hQ
      exact hQ
    · have hdepLe : nodeDepth r tid.toNat ≤ r.maxDepth.toNat := by wnf_omega
      clear hc; c0_hstraight
      simp only [hwf, hdepLe, decide_true, Bool.and_self, ↓reduceIte] at hQ
      refine wp_store_u64 depths tid.toNat htidDs hmD (by rom_off) ?_
      intro m' hm'; c0_hstraight
      refine hQ (ds.set tid.toNat dep) m' List.length_set (fun k hk => ?_)
        (by dsimp only [Arg.val] at hm'; sep_frame hm' using [imp_array_i64])
      by_cases hkeq : k = tid.toNat
      · subst hkeq; rw [getD0_set_self ds tid.toNat dep htidDs, hdep]; exact ⟨rfl, hdepLe⟩
      · rw [getD0_set_ne ds tid.toNat k dep hkeq]; exact hdsEq k (by wnf_omega)
  clear hJfin
  refine wp_unroll_group fun Jleaf5 hJleaf5 => ?_
  have hDoLeaf5 : (nd.opc.toNat = 0 ∨ nd.opc.toNat = 1 ∨ nd.opc.toNat = 3 ∨
      nd.opc.toNat = 5 ∨ nd.opc.toNat = 6) → Jleaf5 () mem := fun hopc => by
    refine hJleaf5 () mem ?_
    have hwfEq := romNodeWfB_leaf5 (r := r) (tid := tid.toNat) hopc
    have hdep0 : nodeDepth r tid.toNat = 0 := romNodeDepth_eq_zero_of_leaf htid (by
      rw [hndEq]; rcases hopc with h | h | h | h | h
      · exact Or.inl (u8_eq_of_toNat (b := opUint) h)
      · exact Or.inr (Or.inl (u8_eq_of_toNat (b := opInt) h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (u8_eq_of_toNat (b := opBool) h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (u8_eq_of_toNat (b := opStr) h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (u8_eq_of_toNat (b := opDataVar) h))))))))
    c0_hsplit_nobound
    · c0_hstraight; exact hret0 (by rw [hwfEq]; simp [u8_ne_of_bv64_ne (k := 0) (by decide) hc])
    · have hf := (bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hc; clear hc; c0_hsplit_nobound
      · c0_hstraight; exact hret0 (by rw [hwfEq]; simp [u16_ne_of_bv64_ne (k := 1) hc])
      · have hm1 := u16_eq_of_bv64_eq (k := 1) (by decide) hc; clear hc; c0_hsplit_nobound
        · c0_hstraight; exact hret0 (by rw [hwfEq]; simp [u32_ne_of_bv64_ne (k := 0) hc])
        · have ha := u32_eq_of_bv64_eq (k := 0) (by decide) hc; clear hc; c0_hsplit_nobound
          · c0_hstraight
            exact hret0 (by
              have : nd.b.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
              rw [hwfEq]; simp [this])
          · have hb := u64_eq_of_bv64_eq (k := 0) (by decide) hc; clear hc; c0_hstraight
            exact hFinish 0#64 (by rw [hwfEq]; simp [hf, hm1, ha, hb]) hdep0.symm
  clear hJleaf5
  c0_hsplit_nobound
  · c0_hstraight; exact hDoLeaf5 (Or.inl ((bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hc))
  · have h0 := u8_ne_of_bv64_ne (k := 0) (by decide) hc; clear hc; c0_hsplit_nobound
    · c0_hstraight
      exact hDoLeaf5 (Or.inr (Or.inl ((bv64_eq_iff_u8_toNat (k := 1) (by decide)).mp hc)))
    · have h1 := u8_ne_of_bv64_ne (k := 1) (by decide) hc; clear hc; c0_hsplit_nobound
      · c0_hstraight
        exact hDoLeaf5 (Or.inr (Or.inr (Or.inl
          ((bv64_eq_iff_u8_toNat (k := 3) (by decide)).mp hc))))
      · have h3 := u8_ne_of_bv64_ne (k := 3) (by decide) hc; clear hc; c0_hsplit_nobound
        · c0_hstraight
          exact hDoLeaf5 (Or.inr (Or.inr (Or.inr (Or.inl
            ((bv64_eq_iff_u8_toNat (k := 5) (by decide)).mp hc)))))
        · have h5 := u8_ne_of_bv64_ne (k := 5) (by decide) hc; clear hc; c0_hsplit_nobound
          · c0_hstraight
            exact hDoLeaf5 (Or.inr (Or.inr (Or.inr (Or.inr
              ((bv64_eq_iff_u8_toNat (k := 6) (by decide)).mp hc)))))
          · have h6 := u8_ne_of_bv64_ne (k := 6) (by decide) hc; clear hc hDoLeaf5
            refine wp_unroll_group fun J4 hJ4 => ?_
            have hStepJ4 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
                dep.toNat = nodeDepth r tid.toNat → J4 (dep, ()) mem := fun dep hwf hd =>
              hJ4 (dep, ()) mem (by c0_hstraight; exact hFinish dep hwf hd)
            clear hJ4 hFinish
            c0_hsplit_nobound
            · have hv := (bv64_eq_iff_u8_toNat (k := 4) (by decide)).mp hc; clear hc
              have hwfEq := romNodeWfB_void (r := r) (tid := tid.toNat) hv
              have hdep0 : nodeDepth r tid.toNat = 0 := romNodeDepth_eq_zero_of_leaf htid
                (by rw [hndEq]; exact Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl (u8_eq_of_toNat (b := opVoid) hv))))))
              c0_hsplit_nobound
              · c0_hstraight
                exact hret0 (by rw [hwfEq]; simp [u8_ne_of_bv64_ne (k := 0) (by decide) hc])
              · have hf := (bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hc; clear hc
                c0_hsplit_nobound
                · c0_hstraight; exact hret0 (by rw [hwfEq]; simp [u16_ne_of_bv64_ne (k := 0) hc])
                · have hm0 := u16_eq_of_bv64_eq (k := 0) (by decide) hc; clear hc
                  c0_hsplit_nobound
                  · c0_hstraight; exact hret0 (by rw [hwfEq]; simp [u32_ne_of_bv64_ne (k := 0) hc])
                  · have ha := u32_eq_of_bv64_eq (k := 0) (by decide) hc; clear hc
                    c0_hsplit_nobound
                    · c0_hstraight
                      exact hret0 (by
                        have : nd.b.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
                        rw [hwfEq]; simp [this])
                    · have hb := u64_eq_of_bv64_eq (k := 0) (by decide) hc; clear hc; c0_hstraight
                      exact hStepJ4 0#64 (by rw [hwfEq]; simp [hf, hm0, ha, hb]) hdep0.symm
            · have h4 := u8_ne_of_bv64_ne (k := 4) (by decide) hc; clear hc
              refine wp_unroll_group fun J2 hJ2 => ?_
              have hStepJ2 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
                  dep.toNat = nodeDepth r tid.toNat → J2 (dep, ()) mem := fun dep hwf hd =>
                hJ2 (dep, ()) mem (by c0_hstraight; exact hStepJ4 dep hwf hd)
              clear hJ2 hStepJ4
              c0_hsplit_nobound
              · have hfx := (bv64_eq_iff_u8_toNat (k := 2) (by decide)).mp hc; clear hc
                have hwfEq := romNodeWfB_fixed (r := r) (tid := tid.toNat) hfx
                have hdep0 : nodeDepth r tid.toNat = 0 := romNodeDepth_eq_zero_of_leaf htid
                  (by rw [hndEq]; exact Or.inr (Or.inr
                    (Or.inl (u8_eq_of_toNat (b := opFixed) hfx))))
                c0_hsplit_nobound
                · c0_hstraight; exact hret0 (by rw [hwfEq]; simp [u32_ne_of_bv64_ne (k := 0) hc])
                · have haZ := u32_eq_of_bv64_eq (k := 0) (by decide) hc; clear hc
                  c0_hsplit_nobound
                  · c0_hstraight
                    exact hret0 (by
                      have : nd.b.toNat = 0 := congrArg BitVec.toNat hc; rw [hwfEq]; simp [this])
                  · have hbPos : 1 ≤ nd.b.toNat := by
                      have : nd.b.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h); wnf_omega
                    clear hc
                    refine wp_unroll_group fun Jsat hJsat => ?_
                    have hAfterSat : ∀ sat : BitVec 64, sat.toNat = (satU16 nd.b.toNat).toNat →
                        Jsat (sat, ()) mem := fun sat hsat => by
                      refine hJsat (sat, ()) mem ?_; clear hJsat
                      c0_hsplit_nobound
                      · c0_hstraight
                        exact hret0 (by
                          have : nd.minBytes.toNat ≠ (satU16 nd.b.toNat).toNat := fun h =>
                            hc (BitVec.eq_of_toNat_eq (by rw [hminBv, hsat, h]))
                          rw [hwfEq]; simp [this])
                      · have hmb : nd.minBytes.toNat = (satU16 nd.b.toNat).toNat := by
                          have := congrArg BitVec.toNat hc; rw [hminBv, hsat] at this; exact this
                        clear hc
                        refine wp_unroll_group fun JflEnd hJflEnd => ?_
                        have hOkFixed : (if nd.flags.toNat = 0 ∨ nd.flags.toNat = 1 then
                            decide (nd.b.toNat = 1 ∨ nd.b.toNat = 2 ∨
                              nd.b.toNat = 4 ∨ nd.b.toNat = 8)
                          else if nd.flags.toNat = 2 then decide (nd.b.toNat = 4 ∨ nd.b.toNat = 8)
                          else decide (nd.flags.toNat = 3)) = true → JflEnd () mem := fun hc' =>
                          hJflEnd () mem (by
                            c0_hstraight
                            exact hStepJ2 0#64 (by rw [hwfEq, hc']; simp [haZ, hbPos, hmb])
                              hdep0.symm)
                        clear hJflEnd
                        refine wp_unroll_group fun Jfl01 hJfl01 => ?_
                        have hDoFl01 : (nd.flags.toNat = 0 ∨ nd.flags.toNat = 1) →
                            Jfl01 () mem := fun hfl => by
                          refine hJfl01 () mem ?_; clear hJfl01
                          c0_hsplit_nobound
                          · have h1' := u64_ne_of_bv64_ne (k := 1) (by decide) hc; clear hc
                            c0_hsplit_nobound
                            · have h2' := u64_ne_of_bv64_ne (k := 2) (by decide) hc; clear hc
                              c0_hsplit_nobound
                              · have h4' := u64_ne_of_bv64_ne (k := 4) (by decide) hc; clear hc
                                c0_hsplit_nobound
                                · have h8' := u64_ne_of_bv64_ne (k := 8) (by decide) hc; clear hc
                                  c0_hstraight
                                  exact hret0 (by rw [hwfEq]; simp [hfl, h1', h2', h4', h8'])
                                · c0_hstraight
                                  exact hOkFixed (by
                                    simp [hfl, u64_eq_of_bv64_eq (k := 8) (by decide) hc])
                              · c0_hstraight
                                exact hOkFixed (by
                                  simp [hfl, u64_eq_of_bv64_eq (k := 4) (by decide) hc])
                            · c0_hstraight
                              exact hOkFixed (by
                                simp [hfl, u64_eq_of_bv64_eq (k := 2) (by decide) hc])
                          · c0_hstraight
                            exact hOkFixed (by
                              simp [hfl, u64_eq_of_bv64_eq (k := 1) (by decide) hc])
                        clear hJfl01
                        c0_hsplit_nobound
                        · c0_hstraight
                          exact hDoFl01 (Or.inl
                            ((bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hc))
                        · have hnf0 := u8_ne_of_bv64_ne (k := 0) (by decide) hc; clear hc
                          c0_hsplit_nobound
                          · c0_hstraight
                            exact hDoFl01 (Or.inr
                              ((bv64_eq_iff_u8_toNat (k := 1) (by decide)).mp hc))
                          · have hnf1 := u8_ne_of_bv64_ne (k := 1) (by decide) hc; clear hc hDoFl01
                            have hn01 : ¬ (nd.flags.toNat = 0 ∨ nd.flags.toNat = 1) := by wnf_omega
                            refine wp_unroll_group fun Jfl2 hJfl2 => ?_
                            have hOkFixed2 : (if nd.flags.toNat = 0 ∨ nd.flags.toNat = 1 then
                                decide (nd.b.toNat = 1 ∨ nd.b.toNat = 2 ∨
                                  nd.b.toNat = 4 ∨ nd.b.toNat = 8)
                              else if nd.flags.toNat = 2 then
                                decide (nd.b.toNat = 4 ∨ nd.b.toNat = 8)
                              else decide (nd.flags.toNat = 3)) = true → Jfl2 () mem := fun hc' =>
                              hJfl2 () mem (by c0_hstraight; exact hOkFixed hc')
                            clear hJfl2 hOkFixed
                            c0_hsplit_nobound
                            · have h2f := (bv64_eq_iff_u8_toNat (k := 2) (by decide)).mp hc
                              clear hc; c0_hsplit_nobound
                              · have h4' := u64_ne_of_bv64_ne (k := 4) (by decide) hc; clear hc
                                c0_hsplit_nobound
                                · have h8' := u64_ne_of_bv64_ne (k := 8) (by decide) hc; clear hc
                                  c0_hstraight; exact hret0 (by rw [hwfEq]; simp [h2f, h4', h8'])
                                · c0_hstraight
                                  exact hOkFixed2 (by
                                    simp [h2f, u64_eq_of_bv64_eq (k := 8) (by decide) hc])
                              · c0_hstraight
                                exact hOkFixed2 (by
                                  simp [h2f, u64_eq_of_bv64_eq (k := 4) (by decide) hc])
                            · have hn2 := u8_ne_of_bv64_ne (k := 2) (by decide) hc; clear hc
                              c0_hsplit_nobound
                              · have hn3 := u8_ne_of_bv64_ne (k := 3) (by decide) hc; clear hc
                                c0_hstraight; exact hret0 (by rw [hwfEq]; simp [hn01, hn2, hn3])
                              · c0_hstraight
                                exact hOkFixed2 (by
                                  simp [(bv64_eq_iff_u8_toNat (k := 3) (by decide)).mp hc])
                    clear hJsat
                    c0_hsplit_nobound
                    · c0_hstraight
                      exact hAfterSat nd.b.toBitVec (by
                        unfold satU16; rw [hbBv, UInt16.toNat_ofNat']; wnf_omega)
                    · c0_hstraight
                      exact hAfterSat 65535#64 (by
                        unfold satU16; rw [UInt16.toNat_ofNat']; change 65535 = _; wnf_omega)
              · have h2 := u8_ne_of_bv64_ne (k := 2) (by decide) hc; clear hc
                refine wp_unroll_group fun J7 hJ7 => ?_
                have hStepJ7 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
                    dep.toNat = nodeDepth r tid.toNat → J7 (dep, ()) mem := fun dep hwf hd =>
                  hJ7 (dep, ()) mem (by c0_hstraight; exact hStepJ2 dep hwf hd)
                clear hJ7 hStepJ2
                c0_hsplit_nobound
                · have h7 := (bv64_eq_iff_u8_toNat (k := 7) (by decide)).mp hc; clear hc
                  have hwfEq := romNodeWfB_enum (r := r) (tid := tid.toNat) h7
                  have hdep0 : nodeDepth r tid.toNat = 0 := romNodeDepth_eq_zero_of_leaf htid
                    (by rw [hndEq]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (u8_eq_of_toNat (b := opEnum) h7))))))))
                  c0_hsplit_nobound
                  · c0_hstraight
                    exact hret0 (by rw [hwfEq]; simp [u8_ne_of_bv64_ne (k := 0) (by decide) hc])
                  · have hf := (bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hc; clear hc
                    c0_hsplit_nobound
                    · c0_hstraight
                      exact hret0 (by rw [hwfEq]; simp [u16_ne_of_bv64_ne (k := 1) hc])
                    · have hm1 := u16_eq_of_bv64_eq (k := 1) (by decide) hc; clear hc
                      c0_hsplit_nobound
                      · c0_hstraight
                        exact hret0 (by
                          have : nd.b.toNat = 0 := congrArg BitVec.toNat hc
                          rw [hwfEq, this]; simp [strictlySortedU64SliceB])
                      · clear hc; c0_hsplit_nobound
                        · c0_hstraight
                          exact hret0 (by
                            rw [hwfEq, strictlySorted_false_of_gt (by wnf_omega)]; simp)
                        · have hble : nd.b.toNat ≤ r.tags.size := by wnf_omega
                          clear hc; c0_hsplit_nobound
                          · have := bv64_add_u32_u64 (a := nd.a) hble hT32
                            c0_hstraight
                            exact hret0 (by
                              rw [hwfEq, strictlySorted_false_of_gt (by wnf_omega)]; simp)
                          · have := bv64_add_u32_u64 (a := nd.a) hble hT32
                            have habBd : nd.a.toNat + nd.b.toNat ≤ r.tags.size := by wnf_omega
                            clear hc; c0_hstraight
                            c0_hcall hEnum
                            refine ⟨r, _, hmR, hfit, htb, by rw [haBv]; exact habBd, ?_⟩
                            rw [haBv, hbBv]
                            cases hss : strictlySortedU64SliceB r.tags nd.a.toNat nd.b.toNat
                            · simp only [Bool.false_eq_true, ↓reduceIte]; c0_hsplit_nobound
                              · c0_hstraight; exact hret0 (by rw [hwfEq, hss]; simp)
                              · exact absurd rfl hc
                            · simp only [↓reduceIte]; c0_hsplit_nobound
                              · exact absurd hc (by decide)
                              · clear hc; c0_hstraight
                                exact hStepJ7 0#64 (by rw [hwfEq, hss]; simp [hf, hm1]) hdep0.symm
                · have h7 := u8_ne_of_bv64_ne (k := 7) (by decide) hc; exfalso; wnf_omega

private theorem validate_node_gt7_wp (Γ : Env)
    (hRD16 : Γ.Has "bare_rd_u16" rdU16Spec)
    (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec)
    (hKey : Γ.Has "bare_node_is_key" nodeIsKeySpec)
    (hUnion : Γ.Has "bare_check_union_arms" checkUnionArmsSpec)
    (hStruct : Γ.Has "bare_check_struct_fields" checkStructFieldsSpec)
    {rom tid tagsBoff fieldsBoff depths : Val i64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {r : BareRom} {ds : List (BitVec 64)} {R : Mem 64 → Prop}
    (hm : (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) depths ds ⋆ R) mem)
    (hsz32 : (encodeRom r).size < 2 ^ 32)
    (hN32 : r.nodes.size < 2 ^ 32) (hT32 : r.tags.size < 2 ^ 32) (hF32 : r.fields.size < 2 ^ 32)
    (htb : tagsBoff.toNat = 24 + 16 * r.nodes.size)
    (hfb : fieldsBoff.toNat = 24 + 16 * r.nodes.size + 8 * r.tags.size)
    (htid : tid.toNat < r.nodes.size) (htidDs : tid.toNat < ds.length)
    (hdsLen : ds.length < 2 ^ 32)
    (hdsEq : ∀ k, k < tid.toNat →
      (ds.getD k 0#64).toNat = nodeDepth r k ∧ nodeDepth r k ≤ r.maxDepth.toNat)
    (hopcGt : 7 < (r.nodes[tid.toNat]'htid).opc.toNat)
    (hQ : if (romNodeWfB r.nodes r.tags r.fields tid.toNat (r.nodes[tid.toNat]'htid) &&
        decide (nodeDepth r tid.toNat ≤ r.maxDepth.toNat)) = true then
      ∀ ds' m', ds'.length = ds.length →
        (∀ k, k ≤ tid.toNat →
          (ds'.getD k 0#64).toNat = nodeDepth r k ∧ nodeDepth r k ≤ r.maxDepth.toNat) →
        (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) depths ds' ⋆ R) m' → Q (1, ()) m'
      else Q (0, ()) mem) :
    Func.wp Γ bare_rom_validate_node_body
      (rom, tid, tagsBoff, fieldsBoff, depths, ()) mem Q X := by
  have hlen := encodeRom_toList_length r
  have hfit : (encodeRom r).size < 2 ^ 60 := by wnf_omega
  have hfitL : (encodeRom r).data.toList.length < 2 ^ 60 := hfit
  have h64 : (encodeRom r).data.toList.length ≤ 2 ^ 64 := by wnf_omega
  have hmR : (bytes rom (encodeRom r).data.toList ⋆ (array64 depths ds ⋆ R)) mem := by
    sep_frame hm using [imp_array64]
  have hmD : (array64 depths ds ⋆ (bytes rom (encodeRom r).data.toList ⋆ R)) mem := by
    sep_frame hm using [imp_array64]
  have hdsLt32 : ∀ k, k < tid.toNat →
      (ds.getD k 0#64).toNat = nodeDepth r k ∧ nodeDepth r k < 2 ^ 32 :=
    fun k hk => ⟨(hdsEq k hk).1, Nat.lt_of_le_of_lt (hdsEq k hk).2 r.maxDepth.toNat_lt⟩
  have htid32 : tid.toNat < 2 ^ 32 := by wnf_omega
  unfold Func.wp bare_rom_validate_node_body
  c0_hstraight
  refine call_rd_u32 hRD32 hmR (n := 8) rfl (by wnf_omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_header_maxDepth r) ?_; c0_hstraight
  refine call_rd_u32 hRD32 hmR (n := 12) rfl (by wnf_omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_header_nFields r) ?_; c0_hstraight
  refine call_rd_u32 hRD32 hmR (n := 16) rfl (by wnf_omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_header_nTags r) ?_; c0_hstraight
  refine wp_load_u8 rom (24 + 16 * tid.toNat) (by wnf_omega) h64 hmR (by rom_off) ?_
  rw [encodeRom_node_opc r htid]; c0_hstraight
  refine wp_load_u8 rom (24 + 16 * tid.toNat + 1) (by wnf_omega) h64 hmR (by rom_off) ?_
  rw [encodeRom_node_flags r htid]; c0_hstraight
  refine call_rd_u16 hRD16 hmR (n := 24 + 16 * tid.toNat + 2)
    (by rom_off) (by wnf_omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_node_minBytes r htid) ?_; c0_hstraight
  refine call_rd_u32 hRD32 hmR (n := 24 + 16 * tid.toNat + 4)
    (by rom_off) (by wnf_omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_node_a r htid) ?_; c0_hstraight
  refine call_rd_u64 hRD64 hmR (n := 24 + 16 * tid.toNat + 8)
    (by rom_off) (by wnf_omega) hfitL
    (by rw [toBA_encodeRom]; exact encodeRom_node_b r htid) ?_; c0_hstraight
  generalize hndEq : r.nodes[tid.toNat]'htid = nd
  rw [hndEq] at hQ hopcGt
  have hret0 : romNodeWfB r.nodes r.tags r.fields tid.toNat nd = false → Q (0#64, ()) mem :=
    fun h => by simp only [h, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
  have hmdBv : (BitVec.ofNat 64 r.maxDepth.toNat).toNat = r.maxDepth.toNat := by wnf_omega
  have hnFBv : (BitVec.ofNat 64 (UInt32.ofNat r.fields.size).toNat).toNat = r.fields.size := by
    wnf_omega
  have hnTBv : (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat).toNat = r.tags.size := by
    wnf_omega
  have hminBv : (BitVec.ofNat 64 nd.minBytes.toNat).toNat = nd.minBytes.toNat := by wnf_omega
  have haBv : (BitVec.ofNat 64 nd.a.toNat).toNat = nd.a.toNat := by wnf_omega
  have hbBv : nd.b.toBitVec.toNat = nd.b.toNat := rfl
  have hD := nodeDepth_of_eq htid hndEq
  refine wp_unroll_group fun Jfin hJfin => ?_
  have hFinish : ∀ dep : BitVec 64, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
      dep.toNat = nodeDepth r tid.toNat → Jfin (dep, ()) mem := fun dep hwf hdep => by
    refine hJfin (dep, ()) mem ?_
    c0_hsplit_nobound
    · have hnotLe : ¬ (nodeDepth r tid.toNat ≤ r.maxDepth.toNat) := by wnf_omega
      clear hc; c0_hstraight
      simp only [hwf, hnotLe, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hQ
      exact hQ
    · have hdepLe : nodeDepth r tid.toNat ≤ r.maxDepth.toNat := by wnf_omega
      clear hc; c0_hstraight
      simp only [hwf, hdepLe, decide_true, Bool.and_self, ↓reduceIte] at hQ
      refine wp_store_u64 depths tid.toNat htidDs hmD (by rom_off) ?_
      intro m' hm'; c0_hstraight
      refine hQ (ds.set tid.toNat dep) m' List.length_set (fun k hk => ?_)
        (by dsimp only [Arg.val] at hm'; sep_frame hm' using [imp_array_i64])
      by_cases hkeq : k = tid.toNat
      · subst hkeq; rw [getD0_set_self ds tid.toNat dep htidDs, hdep]; exact ⟨rfl, hdepLe⟩
      · rw [getD0_set_ne ds tid.toNat k dep hkeq]; exact hdsEq k (by wnf_omega)
  clear hJfin
  refine wp_unroll_group fun _ hJleaf5 => ?_; clear hJleaf5
  c0_hsplit_nobound
  next => have := (bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hc; exfalso; wnf_omega
  clear hc; c0_hsplit_nobound
  next => have := (bv64_eq_iff_u8_toNat (k := 1) (by decide)).mp hc; exfalso; wnf_omega
  clear hc; c0_hsplit_nobound
  next => have := (bv64_eq_iff_u8_toNat (k := 3) (by decide)).mp hc; exfalso; wnf_omega
  clear hc; c0_hsplit_nobound
  next => have := (bv64_eq_iff_u8_toNat (k := 5) (by decide)).mp hc; exfalso; wnf_omega
  clear hc; c0_hsplit_nobound
  next => have := (bv64_eq_iff_u8_toNat (k := 6) (by decide)).mp hc; exfalso; wnf_omega
  clear hc; refine wp_unroll_group fun J4 hJ4 => ?_
  have hStepJ4 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
      dep.toNat = nodeDepth r tid.toNat → J4 (dep, ()) mem := fun dep hwf hd =>
    hJ4 (dep, ()) mem (by c0_hstraight; exact hFinish dep hwf hd)
  clear hJ4 hFinish; c0_hsplit_nobound
  next => have := (bv64_eq_iff_u8_toNat (k := 4) (by decide)).mp hc; exfalso; wnf_omega
  clear hc; refine wp_unroll_group fun J2 hJ2 => ?_
  have hStepJ2 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
      dep.toNat = nodeDepth r tid.toNat → J2 (dep, ()) mem := fun dep hwf hd =>
    hJ2 (dep, ()) mem (by c0_hstraight; exact hStepJ4 dep hwf hd)
  clear hJ2 hStepJ4; c0_hsplit_nobound
  next => have := (bv64_eq_iff_u8_toNat (k := 2) (by decide)).mp hc; exfalso; wnf_omega
  clear hc; refine wp_unroll_group fun J7 hJ7 => ?_
  have hStepJ7 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
      dep.toNat = nodeDepth r tid.toNat → J7 (dep, ()) mem := fun dep hwf hd =>
    hJ7 (dep, ()) mem (by c0_hstraight; exact hStepJ2 dep hwf hd)
  clear hJ7 hStepJ2; c0_hsplit_nobound
  next => have := (bv64_eq_iff_u8_toNat (k := 7) (by decide)).mp hc; exfalso; wnf_omega
  clear hc; refine wp_unroll_group fun J8 hJ8 => ?_
  have hStepJ8 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
      dep.toNat = nodeDepth r tid.toNat → J8 (dep, ()) mem := fun dep hwf hd =>
    hJ8 (dep, ()) mem (by c0_hstraight; exact hStepJ7 dep hwf hd)
  clear hJ8 hStepJ7; c0_hsplit_nobound
  next =>
    have h8 := (bv64_eq_iff_u8_toNat (k := 8) (by decide)).mp hc; clear hc
    have hwfEq := romNodeWfB_single_child (r := r) (tid := tid.toNat) (Or.inl h8)
    c0_hsplit_nobound
    next =>
      c0_hstraight; exact hret0 (by rw [hwfEq]; simp [u8_ne_of_bv64_ne (k := 0) (by decide) hc])
    have hf := (bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hc; clear hc; c0_hsplit_nobound
    next => c0_hstraight; exact hret0 (by rw [hwfEq]; simp [h8, u16_ne_of_bv64_ne (k := 1) hc])
    have hm1 := u16_eq_of_bv64_eq (k := 1) (by decide) hc; clear hc; c0_hsplit_nobound
    next =>
      c0_hstraight; exact hret0 (by
        have : nd.b.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h); rw [hwfEq]; simp [h8, this])
    have hb := u64_eq_of_bv64_eq (k := 0) (by decide) hc; clear hc; c0_hsplit_nobound
    next =>
      c0_hstraight; exact hret0 (by rw [hwfEq]; simp [show ¬ (nd.a.toNat < tid.toNat) by wnf_omega])
    have haLt : nd.a.toNat < tid.toNat := by wnf_omega
    clear hc
    exact single_child_tail_wp htid hN32 hndEq htidDs hfit hmR hmD hdsLt32
      (Or.inl h8) ⟨hf, by simp [h8, hm1, hb]⟩ haLt hret0 hStepJ8
  have h8 := u8_ne_of_bv64_ne (k := 8) (by decide) hc; clear hc
  refine wp_unroll_group fun J9 hJ9 => ?_
  have hStepJ9 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
      dep.toNat = nodeDepth r tid.toNat → J9 (dep, ()) mem := fun dep hwf hd =>
    hJ9 (dep, ()) mem (by c0_hstraight; exact hStepJ8 dep hwf hd)
  clear hJ9 hStepJ8; c0_hsplit_nobound
  next =>
    have h9 := (bv64_eq_iff_u8_toNat (k := 9) (by decide)).mp hc; clear hc
    have hwfEq := romNodeWfB_single_child (r := r) (tid := tid.toNat) (Or.inr (Or.inl h9))
    c0_hsplit_nobound
    next =>
      c0_hstraight; exact hret0 (by rw [hwfEq]; simp [u8_ne_of_bv64_ne (k := 0) (by decide) hc])
    have hf := (bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hc; clear hc; c0_hsplit_nobound
    next => c0_hstraight; exact hret0 (by rw [hwfEq]; simp [h9, u16_ne_of_bv64_ne (k := 1) hc])
    have hm1 := u16_eq_of_bv64_eq (k := 1) (by decide) hc; clear hc; c0_hsplit_nobound
    next =>
      c0_hstraight
      exact hret0 (by
        have : nd.b.toNat = 0 := congrArg BitVec.toNat hc; rw [hwfEq]; simp [h9, this])
    have hbPos : 1 ≤ nd.b.toNat := by
      have : nd.b.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h); wnf_omega
    clear hc; c0_hsplit_nobound
    next =>
      c0_hstraight; exact hret0 (by rw [hwfEq]; simp [show ¬ (nd.a.toNat < tid.toNat) by wnf_omega])
    have haLt : nd.a.toNat < tid.toNat := by wnf_omega
    clear hc
    exact single_child_tail_wp htid hN32 hndEq htidDs hfit hmR hmD hdsLt32
      (Or.inr (Or.inl h9)) ⟨hf, by simp [h9, hm1, hbPos]⟩ haLt hret0 hStepJ9
  have h9 := u8_ne_of_bv64_ne (k := 9) (by decide) hc; clear hc
  refine wp_unroll_group fun J10 hJ10 => ?_
  have hStepJ10 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
      dep.toNat = nodeDepth r tid.toNat → J10 (dep, ()) mem := fun dep hwf hd =>
    hJ10 (dep, ()) mem (by c0_hstraight; exact hStepJ9 dep hwf hd)
  clear hJ10 hStepJ9; c0_hsplit_nobound
  next =>
    have h10 := (bv64_eq_iff_u8_toNat (k := 10) (by decide)).mp hc; clear hc
    have hwfEq := romNodeWfB_single_child (r := r) (tid := tid.toNat) (Or.inr (Or.inr h10))
    c0_hsplit_nobound
    next =>
      c0_hstraight; exact hret0 (by rw [hwfEq]; simp [u8_ne_of_bv64_ne (k := 0) (by decide) hc])
    have hf := (bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hc; clear hc; c0_hsplit_nobound
    next =>
      c0_hstraight
      exact hret0 (by
        have : nd.b.toNat = 0 := congrArg BitVec.toNat hc; rw [hwfEq]; simp [h10, this])
    have hbPos : 1 ≤ nd.b.toNat := by
      have : nd.b.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h); wnf_omega
    clear hc; c0_hsplit_nobound
    next =>
      c0_hstraight
      exact hret0 (by rw [hwfEq]; simp [h10, u16_eq_of_bv64_eq (k := 0) (by decide) hc])
    have hmbPos : 1 ≤ nd.minBytes.toNat := by have := u16_ne_of_bv64_ne (k := 0) hc; wnf_omega
    clear hc; c0_hsplit_nobound
    next =>
      c0_hstraight; exact hret0 (by rw [hwfEq]; simp [show ¬ (nd.a.toNat < tid.toNat) by wnf_omega])
    have haLt : nd.a.toNat < tid.toNat := by wnf_omega
    clear hc
    exact single_child_tail_wp htid hN32 hndEq htidDs hfit hmR hmD hdsLt32
      (Or.inr (Or.inr h10)) ⟨hf, by simp [h10, hbPos, hmbPos]⟩ haLt hret0 hStepJ10
  have h10 := u8_ne_of_bv64_ne (k := 10) (by decide) hc; clear hc
  refine wp_unroll_group fun J11 hJ11 => ?_
  have hStepJ11 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
      dep.toNat = nodeDepth r tid.toNat → J11 (dep, ()) mem := fun dep hwf hd =>
    hJ11 (dep, ()) mem (by c0_hstraight; exact hStepJ10 dep hwf hd)
  clear hJ11 hStepJ10; c0_hsplit_nobound
  next =>
    have h11 := (bv64_eq_iff_u8_toNat (k := 11) (by decide)).mp hc; clear hc
    have hwfEq := romNodeWfB_map (r := r) (tid := tid.toNat) h11
    c0_hsplit_nobound
    next =>
      c0_hstraight; exact hret0 (by rw [hwfEq]; simp [u8_ne_of_bv64_ne (k := 0) (by decide) hc])
    have hf := (bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hc; clear hc; c0_hsplit_nobound
    next => c0_hstraight; exact hret0 (by rw [hwfEq]; simp [u16_ne_of_bv64_ne (k := 1) hc])
    have hm1 := u16_eq_of_bv64_eq (k := 1) (by decide) hc; clear hc; c0_hsplit_nobound
    next => c0_hstraight; exact hret0 (by rw [hwfEq]; simp [show ¬ (2 ≤ nd.b.toNat) by wnf_omega])
    have hb2 : 2 ≤ nd.b.toNat := by wnf_omega
    clear hc
    have ha2Bv : (BitVec.ofNat 64 nd.a.toNat + 2).toNat = nd.a.toNat + 2 := by wnf_omega
    c0_hsplit_nobound
    next =>
      c0_hstraight
      exact hret0 (by rw [hwfEq]; simp [show ¬ (nd.a.toNat + 2 ≤ r.fields.size) by wnf_omega])
    have ha2Bd : nd.a.toNat + 2 ≤ r.fields.size := by wnf_omega
    have hfa0 : nd.a.toNat < r.fields.size :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) ha2Bd
    have hfa1 : nd.a.toNat + 1 < r.fields.size := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ha2Bd
    clear hc; c0_hstraight
    refine call_rd_u32 hRD32 hmR (n := 24 + 16 * r.nodes.size + 8 * r.tags.size + 4 * nd.a.toNat)
      (by rom_off) (by wnf_omega) hfitL
      (by rw [toBA_encodeRom]; exact encodeRom_field_u32 r hfa0) ?_
    c0_hstraight
    refine call_rd_u32 hRD32 hmR
      (n := 24 + 16 * r.nodes.size + 8 * r.tags.size + 4 * (nd.a.toNat + 1))
      (by rom_off) (by wnf_omega) hfitL
      (by rw [toBA_encodeRom]; exact encodeRom_field_u32 r hfa1) ?_
    generalize hktEq : r.fields[nd.a.toNat]'hfa0 = kt
    generalize hvtEq : r.fields[nd.a.toNat + 1]'hfa1 = vt
    have hktBv : (BitVec.ofNat 64 kt.toNat).toNat = kt.toNat := by wnf_omega
    have hvtBv : (BitVec.ofNat 64 vt.toNat).toNat = vt.toNat := by wnf_omega
    c0_hsplit_nobound
    next =>
      have hnKt : ¬ (kt.toNat < tid.toNat) := by wnf_omega
      clear hc; c0_hstraight
      exact hret0 (by rw [hwfEq]; simp only [ha2Bd, ↓reduceDIte, hktEq, hnKt, Bool.and_false])
    have hktLt : kt.toNat < tid.toNat := by wnf_omega
    clear hc; c0_hsplit_nobound
    next =>
      have hnVt : ¬ (vt.toNat < tid.toNat) := by wnf_omega
      clear hc; c0_hstraight
      exact hret0 (by
        rw [hwfEq]; simp only [ha2Bd, ↓reduceDIte, hktEq, hvtEq, hktLt, hnVt, Bool.and_false])
    have hvtLt : vt.toNat < tid.toNat := by wnf_omega
    clear hc
    have hktN : kt.toNat < r.nodes.size := by wnf_omega
    have hvtN : vt.toNat < r.nodes.size := by wnf_omega
    have hktDs : kt.toNat < ds.length := by wnf_omega
    have hvtDs : vt.toNat < ds.length := by wnf_omega
    c0_hstraight; c0_hcall hKey
    refine ⟨r, _, hmR, hfit, by rw [hktBv]; exact hktN, ?_⟩
    have hKeyEq : r.nodes[(BitVec.ofNat 64 kt.toNat).toNat]'(by rw [hktBv]; exact hktN) =
        r.nodes[kt.toNat]'hktN := by simp only [hktBv]
    rw [hKeyEq]
    cases hnk : nodeIsKeyB (r.nodes[kt.toNat]'hktN)
    · simp only [Bool.false_eq_true, ↓reduceIte]; c0_hsplit_nobound
      · c0_hstraight; exact hret0 (by
          rw [hwfEq]; simp only [ha2Bd, ↓reduceDIte, hktEq, hvtEq, hktLt, hvtLt, hktN, hvtN, hnk,
            Bool.false_and, Bool.and_false])
      · exact absurd rfl hc
    · simp only [↓reduceIte]; c0_hsplit_nobound
      · exact absurd hc (by decide)
      · clear hc; c0_hstraight
        refine wp_load_u8 rom (24 + 16 * vt.toNat) (by wnf_omega) h64 hmR (by rom_off) ?_
        rw [encodeRom_node_opc r hvtN]; c0_hsplit_nobound
        · have hv' := u8_eq_of_toNat (b := opVoid)
            ((bv64_eq_iff_u8_toNat (k := 4) (by decide)).mp hc)
          clear hc; c0_hstraight; exact hret0 (by
            rw [hwfEq]; simp only [ha2Bd, ↓reduceDIte, hktEq, hvtEq, hktLt, hvtLt, hktN, hvtN,
              hv', bne_self_eq_false, Bool.and_false])
        · have hnvB : ((r.nodes[vt.toNat]'hvtN).opc != opVoid) = true := bne_iff_ne.mpr
            (fun h => hc ((bv64_eq_iff_u8_toNat (k := 4) (by decide)).mpr (by rw [h]; rfl)))
          clear hc; c0_hstraight
          refine wp_load_u64 depths kt.toNat hktDs hmD (by rom_off) ?_; c0_hstraight
          refine wp_load_u64 depths vt.toNat hvtDs hmD (by rom_off) ?_
          have hdk := hdsLt32 _ hktLt
          have hdv := hdsLt32 _ hvtLt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hktDs, Option.getD_some] at hdk
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvtDs, Option.getD_some] at hdv
          have hndMap : nodeDepth r tid.toNat =
              1 + max (ds[kt.toNat]'hktDs).toNat (ds[vt.toNat]'hvtDs).toNat := by
            conv => lhs; unfold nodeDepth romNodeDepth
            simp only [htid, ↓reduceDIte, hndEq, u8_eq_of_toNat (b := opMap) h11, opMap, opOpt,
              opListVar, opListFixed, hfa1, hktEq, hvtEq, hktLt, hvtLt]
            change 1 + max (nodeDepth r _) (nodeDepth r _) = _; rw [hdk.1, hdv.1]
          have hwfMap : romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true := by
            rw [hwfEq]; simp only [hf, hm1, hb2, decide_true, ha2Bd, ↓reduceDIte, hktEq, hvtEq,
              hktLt, hvtLt, hktN, hvtN, hnk, hnvB, Bool.and_self]
          refine wp_unroll_group fun Jmx hJmx => ?_
          have hDoMx : ∀ mx : BitVec 64,
              mx.toNat = max (ds[kt.toNat]'hktDs).toNat (ds[vt.toNat]'hvtDs).toNat →
              Jmx (mx, ()) mem := fun mx hmx => by
            refine hJmx (mx, ()) mem ?_; c0_hstraight
            refine hStepJ11 (1 + mx) hwfMap ?_
            rw [hndMap, BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 by decide, hmx,
              Nat.mod_eq_of_lt (by wnf_omega)]
          clear hJmx; c0_hsplit_nobound
          · c0_hstraight; exact hDoMx _ (by wnf_omega)
          · c0_hstraight; exact hDoMx _ (by wnf_omega)
  have h11 := u8_ne_of_bv64_ne (k := 11) (by decide) hc; clear hc
  refine wp_unroll_group fun J12 hJ12 => ?_
  have hStepJ12 : ∀ dep, romNodeWfB r.nodes r.tags r.fields tid.toNat nd = true →
      dep.toNat = nodeDepth r tid.toNat → J12 (dep, ()) mem := fun dep hwf hd =>
    hJ12 (dep, ()) mem (by c0_hstraight; exact hStepJ11 dep hwf hd)
  clear hJ12 hStepJ11; c0_hsplit_nobound
  next =>
    have h12 := (bv64_eq_iff_u8_toNat (k := 12) (by decide)).mp hc; clear hc
    have hwfEq := romNodeWfB_union (r := r) (tid := tid.toNat) h12
    c0_hsplit_nobound
    next =>
      c0_hstraight; exact hret0 (by rw [hwfEq]; simp [u8_ne_of_bv64_ne (k := 0) (by decide) hc])
    have hf := (bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hc; clear hc; c0_hsplit_nobound
    next => c0_hstraight; exact hret0 (by rw [hwfEq]; simp [u16_ne_of_bv64_ne (k := 1) hc])
    have hm1 := u16_eq_of_bv64_eq (k := 1) (by decide) hc; clear hc; c0_hsplit_nobound
    next =>
      c0_hstraight
      exact hret0 (by
        have : nd.b.toNat = 0 := congrArg BitVec.toNat hc; rw [hwfEq, this]; simp [unionArmsSliceB])
    clear hc; c0_hsplit_nobound
    next => c0_hstraight; exact hret0 (by rw [hwfEq, unionArms_false_of_gt (by wnf_omega)]; simp)
    have hble : nd.b.toNat ≤ r.tags.size := by wnf_omega
    clear hc; c0_hsplit_nobound
    next =>
      have hsh := bv64_add_u32_shl1 (a := nd.a) hble hT32
      c0_hstraight
      exact hret0 (by
        simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 1 = 2 from rfl] at hc
        rw [hwfEq, unionArms_false_of_gt (by wnf_omega)]; simp)
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 1 = 2 from rfl] at hc
    have habBd : nd.a.toNat + 2 * nd.b.toNat ≤ r.tags.size := by wnf_omega
    clear hc; c0_hstraight; c0_hcall hUnion
    refine ⟨r, ds, R, hm, hfit, htb, by rw [haBv]; exact habBd, by wnf_omega, hdsLen, hdsLt32, ?_⟩
    rw [haBv, hbBv]
    cases hua : unionArmsSliceB r.tags nd.a.toNat nd.b.toNat tid.toNat
    · simp only [Bool.false_eq_true, ↓reduceIte]; c0_hsplit_nobound
      · c0_hstraight; exact hret0 (by rw [hwfEq, hua]; simp)
      · exact absurd rfl hc
    · simp only [↓reduceIte]
      have hmaxLt : maxUnionDepth r.nodes r.tags r.fields tid.toNat nd.a.toNat nd.b.toNat <
          2 ^ 32 := by
        have := maxUnionDepth_le_of_lt (r := r) (tid := tid.toNat) (off := nd.a.toNat)
          (cnt := nd.b.toNat) (lim := 2 ^ 32 - 1)
          (fun k hk => by have := (hdsLt32 k hk).2; wnf_omega)
        wnf_omega
      obtain ⟨hdepVal, hneMax⟩ := bv64_depth_ne_max hmaxLt
      c0_hsplit_nobound
      · exact absurd hc hneMax
      · clear hc; c0_hstraight
        exact hStepJ12 _ (by rw [hwfEq, hua]; simp [hf, hm1]) (by rw [hdepVal, hD.2.1 h12])
  have h12 := u8_ne_of_bv64_ne (k := 12) (by decide) hc; clear hc
  c0_hsplit_nobound
  next =>
    have h13 := (bv64_eq_iff_u8_toNat (k := 13) (by decide)).mp hc; clear hc
    have hwfEq := romNodeWfB_struct (r := r) (tid := tid.toNat) h13
    c0_hsplit_nobound
    next =>
      c0_hstraight; exact hret0 (by rw [hwfEq]; simp [u8_ne_of_bv64_ne (k := 0) (by decide) hc])
    have hf := (bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hc; clear hc; c0_hsplit_nobound
    next =>
      c0_hstraight; exact hret0 (by rw [hwfEq]; simp [u16_eq_of_bv64_eq (k := 0) (by decide) hc])
    have hmbPos : 1 ≤ nd.minBytes.toNat := by have := u16_ne_of_bv64_ne (k := 0) hc; wnf_omega
    clear hc; c0_hsplit_nobound
    next =>
      c0_hstraight
      exact hret0 (by
        have : nd.b.toNat = 0 := congrArg BitVec.toNat hc
        rw [hwfEq]; simp [structFieldsSliceB, this])
    clear hc; c0_hsplit_nobound
    next =>
      c0_hstraight
      exact hret0 (by
        rw [hwfEq]
        simp [structFieldsSliceB, show ¬ (nd.a.toNat + nd.b.toNat ≤ r.fields.size) by wnf_omega])
    have hble : nd.b.toNat ≤ r.fields.size := by wnf_omega
    clear hc; c0_hsplit_nobound
    next =>
      have := bv64_add_u32_u64 (a := nd.a) hble hF32; c0_hstraight
      exact hret0 (by
        rw [hwfEq]
        simp [structFieldsSliceB, show ¬ (nd.a.toNat + nd.b.toNat ≤ r.fields.size) by wnf_omega])
    have := bv64_add_u32_u64 (a := nd.a) hble hF32
    have habBd : nd.a.toNat + nd.b.toNat ≤ r.fields.size := by wnf_omega
    clear hc; c0_hstraight; c0_hcall hStruct
    refine ⟨r, ds, R, hm, hfit, hfb, by rw [haBv]; exact habBd, by wnf_omega, by wnf_omega, hdsLen,
      hdsLt32, ?_⟩
    rw [haBv, hbBv]
    cases hsf : structFieldsSliceB r.fields r.nodes nd.a.toNat nd.b.toNat tid.toNat
    · simp only [Bool.false_eq_true, ↓reduceIte]; c0_hsplit_nobound
      · c0_hstraight; exact hret0 (by rw [hwfEq, hsf]; simp)
      · exact absurd rfl hc
    · simp only [↓reduceIte]
      have hmaxLt : maxStructDepth r.nodes r.tags r.fields tid.toNat nd.a.toNat nd.b.toNat <
          2 ^ 32 := by
        have := maxStructDepth_le_of_lt (r := r) (tid := tid.toNat) (off := nd.a.toNat)
          (cnt := nd.b.toNat) (lim := 2 ^ 32 - 1)
          (fun k hk => by have := (hdsLt32 k hk).2; wnf_omega)
        wnf_omega
      obtain ⟨hdepVal, hneMax⟩ := bv64_depth_ne_max hmaxLt
      c0_hsplit_nobound
      · exact absurd hc hneMax
      · clear hc; c0_hstraight
        exact hStepJ12 _ (by rw [hwfEq, hsf]; simp [hf, hmbPos]) (by rw [hdepVal, hD.2.2 h13])
  have h13 := u8_ne_of_bv64_ne (k := 13) (by decide) hc; clear hc; c0_hstraight
  exact hret0 (bad_opc_romNodeWfB_false hopcGt h8 h9 h10 h11 h12 h13)

public theorem bare_rom_validate_node_wp (Γ : Env)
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
  by_cases hopc : (r.nodes[tid.toNat]'htid).opc.toNat ≤ 7
  · exact validate_node_le7_wp Γ hRD16 hRD32 hRD64 hEnum hm hsz32 hN32 hT32 htb htid htidDs
      hdsEq hopc hQ
  · exact validate_node_gt7_wp Γ hRD16 hRD32 hRD64 hKey hUnion hStruct hm hsz32 hN32 hT32 hF32
      htb hfb htid htidDs hdsLen hdsEq (Nat.lt_of_not_le hopc) hQ

/-! ## 3. Whole-ROM Validator (`bare_rom_validate_wp`) -/

private theorem decodeU32At_exists {bs : List UInt8} {off : Nat} (h : off + 4 ≤ bs.length) :
    ∃ v : UInt32, decodeU32At (toBA bs) off = some (v, off + 4) :=
  ⟨_, decodeU32At_eq_of_le h⟩

private theorem allRomNodesWfB_le {nodes : Array RomNode} {tags : Array UInt64}
    {fields : Array UInt32} {n : Nat} (h : allRomNodesWfB nodes tags fields n = true) :
    ∀ k, k < n → ∀ hkn : k < nodes.size, romNodeWfB nodes tags fields k (nodes[k]'hkn) = true := by
  induction n with
  | zero => intro _ hk; wnf_omega
  | succ m ih =>
    unfold allRomNodesWfB at h; simp only [Bool.and_eq_true] at h
    intro k hk hkn
    by_cases hkm : k = m
    · subst hkm; simpa [hkn] using h.1
    · exact ih h.2 k (by wnf_omega) hkn

private theorem allRomNodesDepthLeB_le {nodes : Array RomNode} {tags : Array UInt64}
    {fields : Array UInt32} {lim n : Nat} (h : allRomNodesDepthLeB nodes tags fields lim n = true) :
    ∀ k, k < n → romNodeDepth nodes tags fields k ≤ lim := by
  induction n with
  | zero => intro _ hk; wnf_omega
  | succ m ih =>
    unfold allRomNodesDepthLeB at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro k hk
    by_cases hkm : k = m
    · subst hkm; exact h.1
    · exact ih h.2 k (by wnf_omega)

public theorem bare_rom_validate_wp (Γ : Env)
    (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hNode : Γ.Has "bare_rom_validate_node" romValidateNodeSpec) :
    ∀ xs m Q X, romValidateSpec xs m Q X → Func.wp Γ bare_rom_validate_body xs m Q X := by
  rintro ⟨rom, romLen, depths, depthCap, ⟨⟩⟩ mem Q X
    ⟨romBs, ds, R, hm, hlen, hfit, hcapDs, hdsLen, hQ⟩
  have hmR : (bytes rom romBs ⋆ (array64 depths ds ⋆ R)) mem := by
    sep_frame hm using [imp_array64]
  have hRet0 : (∀ r : BareRom, decodeRom (toBA romBs) = some r →
      r.nodes.size ≤ depthCap.toNat → False) → Q (0#64, ()) mem := fun hno =>
    hQ 0#64 ds mem rfl hm (Or.inl rfl) (fun h => absurd h (by decide))
      (fun r hd hle => False.elim (hno r hd hle))
  unfold Func.wp bare_rom_validate_body
  c0_hsplit_nobound
  · have hlt : romBs.length < 24 := by wnf_omega
    clear hc; c0_hstraight
    exact hRet0 (fun r hd _ => by
      obtain ⟨_, heq⟩ := encodeRom_of_decodeRom hd
      have hsz := congrArg ByteArray.size heq
      rw [encodeRom_size] at hsz; unfold romByteSize at hsz
      change _ = romBs.length at hsz; wnf_omega)
  · have hge : 24 ≤ romBs.length := by wnf_omega
    clear hc
    obtain ⟨mg, h0⟩ := decodeU32At_exists (bs := romBs) (off := 0) (by wnf_omega)
    obtain ⟨nT, h4⟩ := decodeU32At_exists (bs := romBs) (off := 4) (by wnf_omega)
    obtain ⟨mD, h8⟩ := decodeU32At_exists (bs := romBs) (off := 8) (by wnf_omega)
    obtain ⟨nF, h12⟩ := decodeU32At_exists (bs := romBs) (off := 12) (by wnf_omega)
    obtain ⟨nG, h16⟩ := decodeU32At_exists (bs := romBs) (off := 16) (by wnf_omega)
    obtain ⟨rB, h20⟩ := decodeU32At_exists (bs := romBs) (off := 20) (by wnf_omega)
    have hHdrD : decodeRomHeaderAt (toBA romBs) 0 =
        some ({ magic := mg, nTypes := nT, maxDepth := mD,
                nFields := nF, nTags := nG, romBytes := rB }, 24) := by
      unfold decodeRomHeaderAt; simp only [h0, h4, h8, h12, h16, h20]
    c0_hstraight
    refine call_rd_u32 hRD32 hmR (n := 0) rfl (by wnf_omega) hfit h0 ?_
    have hmgBv : (BitVec.ofNat 64 mg.toNat).toNat = mg.toNat := by wnf_omega
    c0_hsplit_nobound
    · have hmgNe := hc; clear hc; c0_hstraight
      exact hRet0 (fun r hd _ => by
        unfold decodeRom at hd; rw [hHdrD] at hd
        have hne : mg ≠ bareRomMagic := fun h => hmgNe (BitVec.eq_of_toNat_eq (by
          rw [hmgBv, h]; rfl))
        simp [bne_iff_ne.mpr hne] at hd)
    · have hmg : mg = bareRomMagic := u32_eq_of_toNat (by
        have := congrArg BitVec.toNat hc; rw [hmgBv] at this; exact this)
      clear hc; c0_hstraight
      refine call_rd_u32 hRD32 hmR (n := 4) rfl (by wnf_omega) hfit h4 ?_; c0_hstraight
      refine call_rd_u32 hRD32 hmR (n := 12) rfl (by wnf_omega) hfit h12 ?_; c0_hstraight
      refine call_rd_u32 hRD32 hmR (n := 16) rfl (by wnf_omega) hfit h16 ?_; c0_hstraight
      refine call_rd_u32 hRD32 hmR (n := 20) rfl (by wnf_omega) hfit h20 ?_
      have hnTBv : (BitVec.ofNat 64 nT.toNat).toNat = nT.toNat := by wnf_omega
      have hnFBv : (BitVec.ofNat 64 nF.toNat).toNat = nF.toNat := by wnf_omega
      have hnGBv : (BitVec.ofNat 64 nG.toNat).toNat = nG.toNat := by wnf_omega
      have hrBBv : (BitVec.ofNat 64 rB.toNat).toNat = rB.toNat := by wnf_omega
      have hNtOfDec : ∀ r : BareRom, decodeRom (toBA romBs) = some r →
          r.nodes.size = nT.toNat := fun r hd => by
        obtain ⟨hwf, heq⟩ := encodeRom_of_decodeRom hd
        have h4r := encodeRom_header_nTypes r
        rw [← heq, h4r, Option.some.injEq, Prod.mk.injEq] at h4
        have hsz : nT.toNat = (UInt32.ofNat r.nodes.size).toNat := congrArg UInt32.toNat h4.1.symm
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (romWf_sizes_lt r hwf).2.1] at hsz; wnf_omega
      c0_hsplit_nobound
      · have hnT0 := hc; clear hc; c0_hstraight
        exact hRet0 (fun r hd _ => by
          have hz : nT.toNat = 0 := by
            have := congrArg BitVec.toNat hnT0; rw [hnTBv] at this; exact this
          have hpos := (romWf_sizes_lt r (encodeRom_of_decodeRom hd).1).1
          have hnsz := hNtOfDec r hd; wnf_omega)
      · have hnTPos : 1 ≤ nT.toNat := by
          have : nT.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [hnTBv, h]; rfl))
          wnf_omega
        clear hc; c0_hsplit_nobound
        · have hnTGt := hc; clear hc; c0_hstraight
          exact hRet0 (fun r hd hle => by have hnsz := hNtOfDec r hd; wnf_omega)
        · have hnTCap : nT.toNat ≤ depthCap.toNat := by wnf_omega
          clear hc
          have htBoffEq : (24 + (BitVec.ofNat 64 nT.toNat <<< (4 : Nat))).toNat =
              24 + 16 * nT.toNat := by wnf_omega
          have hfBoffEq : ((24 + (BitVec.ofNat 64 nT.toNat <<< (4 : Nat))) +
              (BitVec.ofNat 64 nG.toNat <<< (3 : Nat))).toNat =
              24 + 16 * nT.toNat + 8 * nG.toNat := by wnf_omega
          have hexpEq : (((24 + (BitVec.ofNat 64 nT.toNat <<< (4 : Nat))) +
              (BitVec.ofNat 64 nG.toNat <<< (3 : Nat))) +
              (BitVec.ofNat 64 nF.toNat <<< (2 : Nat))).toNat =
              24 + 16 * nT.toNat + 8 * nG.toNat + 4 * nF.toNat := by wnf_omega
          c0_hsplit_nobound
          · simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
              show (2 : Nat) ^ 2 = 4 from rfl, show (2 : Nat) ^ 3 = 8 from rfl,
              show (2 : Nat) ^ 4 = 16 from rfl] at hc
            have hge32 : 2 ^ 32 ≤ 24 + 16 * nT.toNat + 8 * nG.toNat + 4 * nF.toNat := by wnf_omega
            clear hc; c0_hstraight
            exact hRet0 (fun r hd _ => by
              unfold decodeRom at hd; rw [hHdrD] at hd
              have hne : rB.toNat ≠ 24 + 16 * nT.toNat + 8 * nG.toNat + 4 * nF.toNat := by
                have := rB.toNat_lt; wnf_omega
              simp [bne_iff_ne.mpr hne] at hd)
          · simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
              show (2 : Nat) ^ 2 = 4 from rfl, show (2 : Nat) ^ 3 = 8 from rfl,
              show (2 : Nat) ^ 4 = 16 from rfl] at hc
            have hexp32 : 24 + 16 * nT.toNat + 8 * nG.toNat + 4 * nF.toNat < 2 ^ 32 := by wnf_omega
            clear hc; c0_hsplit_nobound
            · have hrbNe := hc; clear hc; c0_hstraight
              exact hRet0 (fun r hd _ => by
                have hne : rB.toNat ≠ 24 + 16 * nT.toNat + 8 * nG.toNat + 4 * nF.toNat := fun h =>
                  hrbNe (BitVec.eq_of_toNat_eq (by
                    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
                      Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl,
                      show (2 : Nat) ^ 3 = 8 from rfl, show (2 : Nat) ^ 4 = 16 from rfl]
                    wnf_omega))
                unfold decodeRom at hd; rw [hHdrD] at hd
                simp [bne_iff_ne.mpr hne] at hd)
            · have hrbNat : 24 + 16 * nT.toNat + 8 * nG.toNat + 4 * nF.toNat = rB.toNat := by
                have h1 := congrArg BitVec.toNat hc
                simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
                  Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl,
                  show (2 : Nat) ^ 3 = 8 from rfl, show (2 : Nat) ^ 4 = 16 from rfl] at h1
                wnf_omega
              clear hc; c0_hsplit_nobound
              · have hrlNe := hc; clear hc; c0_hstraight
                exact hRet0 (fun r hd _ => by
                  have hne : (toBA romBs).size ≠ rB.toNat := fun h =>
                    hrlNe (BitVec.eq_of_toNat_eq (by
                      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
                        Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl,
                        show (2 : Nat) ^ 3 = 8 from rfl, show (2 : Nat) ^ 4 = 16 from rfl]
                      change romBs.length = rB.toNat at h; wnf_omega))
                  unfold decodeRom at hd; rw [hHdrD] at hd
                  simp [bne_iff_ne.mpr hne] at hd)
              · have hlenNat : romBs.length = rB.toNat := by
                  have h1 := congrArg BitVec.toNat hc
                  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
                    Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl,
                    show (2 : Nat) ^ 3 = 8 from rfl, show (2 : Nat) ^ 4 = 16 from rfl] at h1
                  wnf_omega
                clear hc
                obtain ⟨r, hrBs, hrMD, hrN, hrT, hrF, hDecEq⟩ :=
                  rawRom_of_header (hmg ▸ h0) h4 h8 h12 h16 h20 hrbNat hlenNat
                have hrSz32 : (encodeRom r).size < 2 ^ 32 := by
                  rw [encodeRom_size]; unfold romByteSize; rw [hrN, hrT, hrF]; wnf_omega
                have hRomWfEq : romWfB r =
                    (allRomNodesWfB r.nodes r.tags r.fields r.nodes.size &&
                      allRomNodesDepthLeB r.nodes r.tags r.fields
                        r.maxDepth.toNat r.nodes.size) := by
                  unfold romWfB u32Limit romByteSize
                  have h1 : 0 < r.nodes.size := by wnf_omega
                  have h2 : r.nodes.size < 2 ^ 32 := by rw [hrN]; exact nT.toNat_lt
                  have h3 : r.tags.size < 2 ^ 32 := by rw [hrT]; exact nG.toNat_lt
                  have h4' : r.fields.size < 2 ^ 32 := by rw [hrF]; exact nF.toNat_lt
                  have h5 : 24 + 16 * r.nodes.size + 8 * r.tags.size + 4 * r.fields.size <
                      2 ^ 32 := by rw [hrN, hrT, hrF]; wnf_omega
                  simp [h1, h2, h3, h4', h5]
                c0_hsteps_nogrp_nobound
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
                · c0_hstraight
                  exact hJ _ mem ⟨ds, rfl, Nat.zero_le _, rfl, rfl,
                    fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩
                · rcases hinv with ⟨ds', hds'Len, htidLe, hwfPre, hdepPre, hds'Eq, hml⟩
                  c0_hsplit_nobound
                  · have htidLt : tid.toNat < r.nodes.size := by wnf_omega
                    clear hc; c0_hstraight; c0_hcall hNode
                    refine ⟨r, ds', R, by rw [← hrBs]; exact hml, hrSz32,
                      by rw [hrN]; exact nT.toNat_lt, by rw [hrT]; exact nG.toNat_lt,
                      by rw [hrF]; exact nF.toNat_lt, by rw [hrN]; rom_off,
                      by rw [hrN, hrT]; rom_off, htidLt, by wnf_omega, by wnf_omega,
                      hds'Eq, htidLt, ?_⟩
                    cases hok : romNodeWfB r.nodes r.tags r.fields tid.toNat
                        (r.nodes[tid.toNat]'htidLt) &&
                        decide (nodeDepth r tid.toNat ≤ r.maxDepth.toNat)
                    · simp only [Bool.false_eq_true, ↓reduceIte]; c0_hsplit_nobound
                      · clear hc; c0_hstraight
                        have hwfFalse : romWfB r = false := by
                          rw [hRomWfEq]
                          by_cases hall : allRomNodesWfB r.nodes r.tags r.fields r.nodes.size &&
                              allRomNodesDepthLeB r.nodes r.tags r.fields r.maxDepth.toNat
                                r.nodes.size = true
                          · simp only [Bool.and_eq_true] at hall
                            have h1 := allRomNodesWfB_le hall.1 tid.toNat htidLt
                            have h2 := allRomNodesDepthLeB_le hall.2 tid.toNat htidLt
                            have hboth : (romNodeWfB r.nodes r.tags r.fields tid.toNat
                                (r.nodes[tid.toNat]'htidLt) &&
                                decide (nodeDepth r tid.toNat ≤ r.maxDepth.toNat)) = true := by
                              simp only [Bool.and_eq_true, decide_eq_true_eq]
                              exact ⟨h1 htidLt, h2⟩
                            rw [hboth] at hok; cases hok
                          · exact Bool.eq_false_iff.mpr hall
                        have hnone : decodeRom (toBA romBs) = none := by
                          rw [hDecEq, hwfFalse]; rfl
                        exact hQ 0#64 ds' ml hds'Len hml (Or.inl rfl)
                          (fun h => absurd h (by decide))
                          (fun r' hd _ => by rw [hnone] at hd; cases hd)
                      · exact absurd rfl hc
                    · simp only [↓reduceIte]
                      intro ds'' m'' hds''Len hds''Eq hm''; c0_hsplit_nobound
                      · exact absurd hc (by decide)
                      · clear hc; c0_hstraight
                        have ht1 : (tid + 1).toNat = tid.toNat + 1 := bv64_add1_toNat (by wnf_omega)
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
                        refine ih _ m'' (by dsimp only; rw [ht1]; wnf_omega)
                          ⟨ds'', by rw [hds''Len, hds'Len], by rw [ht1]; wnf_omega, ?_, ?_, ?_,
                            by rw [hrBs]; exact hm''⟩
                        · rw [ht1]; unfold allRomNodesWfB
                          simp only [htidLt, ↓reduceDIte, hok.1, hwfPre, Bool.and_self]
                        · rw [ht1]; unfold allRomNodesDepthLeB
                          have hdepTid : romNodeDepth r.nodes r.tags r.fields tid.toNat ≤
                              r.maxDepth.toNat := hok.2
                          simp only [hdepTid, decide_true, hdepPre, Bool.and_self]
                        · intro k hk; rw [ht1] at hk; exact hds''Eq k (by wnf_omega)
                  · have htidEq : tid.toNat = r.nodes.size := by wnf_omega
                    clear hc; c0_hstraight
                    have hwfTrue : romWfB r = true := by
                      rw [hRomWfEq, ← htidEq, hwfPre, hdepPre]; rfl
                    have hsome : decodeRom (toBA romBs) = some r := by
                      rw [hDecEq, hwfTrue]; rfl
                    exact hQ 1#64 ds' ml hds'Len hml (Or.inr rfl)
                      (fun _ => ⟨r, hsome, by wnf_omega⟩) (fun _ _ _ => rfl)

end LeanQbe.T.Frontend.Bare.Vm
