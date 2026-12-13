/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Hdr
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.Bvp1
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes

/-!
# Validator Bitvector Constants & `validNodeAt_*` Equations (`Proofs.Lib.Validate0`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Lib

open Std Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg

/-! ## 3. Shared Helpers & `validNodeAt` Equations for `ValidateNode` -/

public theorem bv_node_word0_ok {nodesW : BitVec 64} {nVars nCwords idx : BitVec 32}
    {progPtr : BitVec 64} {progBytes : List UInt8}
    (hfit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hnw : nodesW.toNat = nodesOff nVars.toNat nCwords.toNat)
    (hlen : 4 * (nodesOff nVars.toNat nCwords.toNat + 5 * (idx.toNat + 1)) ≤ progBytes.length) :
    (nodesW + idx.setWidth 64 * 5).toNat =
        nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat ∧
      4 * ((nodesW + idx.setWidth 64 * 5).toNat + 1) ≤ progBytes.length := by
  constructor <;> wnf_omega

public theorem bv_node_word_ok {nodesW : BitVec 64} {nVars nCwords idx : BitVec 32}
    {progPtr : BitVec 64} {progBytes : List UInt8}
    (kv : BitVec 64) (k : Nat) (hkv : kv.toNat = k) (hk : k < 5)
    (hfit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hnw : nodesW.toNat = nodesOff nVars.toNat nCwords.toNat)
    (hlen : 4 * (nodesOff nVars.toNat nCwords.toNat + 5 * (idx.toNat + 1)) ≤ progBytes.length) :
    (nodesW + idx.setWidth 64 * 5 + kv).toNat =
        nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat + k ∧
      4 * ((nodesW + idx.setWidth 64 * 5 + kv).toNat + 1) ≤ progBytes.length := by
  constructor <;> wnf_omega

public theorem bv_ite_t {P : Prop} [Decidable P] {α : Type} {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · contradiction

public theorem bv_ite_f {P : Prop} [Decidable P] {α : Type} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · contradiction
  · rfl

public theorem bv_child_word0_ok {nodesW : BitVec 64} {nVars nCwords idx : BitVec 32}
    {progPtr : BitVec 64} {progBytes : List UInt8} {a : Nat}
    (hfit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hnw : nodesW.toNat = nodesOff nVars.toNat nCwords.toNat)
    (hlen : 4 * (nodesOff nVars.toNat nCwords.toNat + 5 * (idx.toNat + 1)) ≤ progBytes.length)
    (ha : a < idx.toNat) :
    (nodesW + (BitVec.ofNat 32 a).setWidth 64 * 5).toNat =
        nodesOff nVars.toNat nCwords.toNat + 5 * a ∧
      4 * ((nodesW + (BitVec.ofNat 32 a).setWidth 64 * 5).toNat + 1) ≤ progBytes.length := by
  have h5a : (BitVec.ofNat 32 a).setWidth 64 * 5 = BitVec.ofNat 64 (5 * a) := by
    apply BitVec.eq_of_toNat_eq; wnf_omega
  rw [h5a]
  constructor <;> wnf_omega

public theorem bv_child_word1_ok {nodesW : BitVec 64} {nVars nCwords idx : BitVec 32}
    {progPtr : BitVec 64} {progBytes : List UInt8} {a : Nat}
    (hfit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hnw : nodesW.toNat = nodesOff nVars.toNat nCwords.toNat)
    (hlen : 4 * (nodesOff nVars.toNat nCwords.toNat + 5 * (idx.toNat + 1)) ≤ progBytes.length)
    (ha : a < idx.toNat) :
    (nodesW + (BitVec.ofNat 32 a).setWidth 64 * 5 + (1 : BitVec 64)).toNat =
        nodesOff nVars.toNat nCwords.toNat + 5 * a + 1 ∧
      4 * ((nodesW + (BitVec.ofNat 32 a).setWidth 64 * 5 + (1 : BitVec 64)).toNat + 1) ≤
        progBytes.length := by
  have h0 := (bv_child_word0_ok hfit hnw hlen ha).1
  have hfit0 : nodesW.toNat + 5 * a < 2 ^ 64 := by omega
  have hw0 : (nodesW + (BitVec.ofNat 32 a).setWidth 64 * 5).toNat + 1 ≤
      nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat := by omega
  rw [BitVec.toNat_add, h0]
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt (by omega : nodesOff nVars.toNat nCwords.toNat + 5 * a + 1 < 2 ^ 64)]
  omega

public theorem bv_var_width_idx_ok {nVars nCwords idx : BitVec 32}
    {progBytes : List UInt8} {a : Nat}
    (hlen : 4 * (nodesOff nVars.toNat nCwords.toNat + 5 * (idx.toNat + 1)) ≤ progBytes.length)
    (ha : a < nVars.toNat) :
    ((8 : BitVec 64) + ((BitVec.ofNat 32 a).setWidth 64 <<< (1 : Nat)) +
        (1 : BitVec 64)).toNat = 8 + 2 * a + 1 ∧
      4 * (((8 : BitVec 64) + ((BitVec.ofNat 32 a).setWidth 64 <<< (1 : Nat)) +
          (1 : BitVec 64)).toNat + 1) ≤ progBytes.length := by
  have hnoff : nodesOff nVars.toNat nCwords.toNat = 8 + 2 * nVars.toNat + nCwords.toNat := rfl
  constructor <;> wnf_omega

public theorem bv_node_bool_iff {p q : Bool} (h : p = true ↔ q = true) :
    p = q := Bool.eq_iff_iff.mpr h

public theorem bv_bool_q {Q : Post [Ty.bool]} {m : Mem 64} {a b : Bool}
    (h : a = b) (hb : Q (b, ()) m) : Q (a, ()) m := h ▸ hb

public theorem bv32_lit_2 : (2 : BitVec 32).toNat = 2 := rfl
public theorem bv32_lit_22 : (22 : BitVec 32).toNat = 22 := rfl

public theorem bv32_ult_22 (x : Nat) (hx : x < 2 ^ 32) :
    ((BitVec.ofNat 32 x).ult 22) = decide (x < 22) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, bv32_lit_22]

public theorem validNodeAt_ge32 {bs : List UInt8} {nVars nCwords idx : Nat}
    (hge : u32At bs (nodesOff nVars nCwords + 5 * idx) ≥ 32) :
    validNodeAt bs nVars nCwords idx = false := by
  unfold validNodeAt; dsimp only; exact bv_ite_t hge

public theorem validNodeAt_var {bs : List UInt8} {nVars nCwords idx : Nat}
    (h0 : u32At bs (nodesOff nVars nCwords + 5 * idx) = opVar) :
    validNodeAt bs nVars nCwords idx =
      let nw0 := nodesOff nVars nCwords
      let w := u32At bs (nw0 + 5 * idx + 1)
      let a := u32At bs (nw0 + 5 * idx + 2)
      if a ≥ nVars then false else u32At bs (8 + 2 * a + 1) == w := by
  unfold validNodeAt opVar at *; dsimp only
  rw [bv_ite_f (by omega), bv_ite_t (by simp [h0])]

public theorem validNodeAt_const {bs : List UInt8} {nVars nCwords idx : Nat}
    (h1 : u32At bs (nodesOff nVars nCwords + 5 * idx) = opConst) :
    validNodeAt bs nVars nCwords idx =
      let nw0 := nodesOff nVars nCwords
      let w := u32At bs (nw0 + 5 * idx + 1)
      let a := u32At bs (nw0 + 5 * idx + 2)
      let nw := (w + 31) / 32
      if nw > 0 then decide (a ≤ nCwords ∧ nw ≤ nCwords - a) else true := by
  unfold validNodeAt opVar opConst at *; dsimp only
  rw [bv_ite_f (by omega), bv_ite_f (by simp [h1]), bv_ite_t (by simp [h1])]

public theorem validNodeAt_extract {bs : List UInt8} {nVars nCwords idx : Nat}
    (h2 : u32At bs (nodesOff nVars nCwords + 5 * idx) = opExtract) :
    validNodeAt bs nVars nCwords idx =
      let nw0 := nodesOff nVars nCwords
      let b := u32At bs (nw0 + 5 * idx + 3)
      if b ≥ idx then false else decide (u32At bs (nw0 + 5 * b) < opEq) := by
  unfold validNodeAt opVar opConst opExtract at *; dsimp only
  rw [bv_ite_f (by omega), bv_ite_f (by simp [h2]), bv_ite_f (by simp [h2]),
    bv_ite_t (by simp [h2])]

public theorem validNodeAt_binop {bs : List UInt8} {nVars nCwords idx : Nat}
    (hgt : 2 < u32At bs (nodesOff nVars nCwords + 5 * idx))
    (hle : u32At bs (nodesOff nVars nCwords + 5 * idx) ≤ opUmod) :
    validNodeAt bs nVars nCwords idx =
      let nw0 := nodesOff nVars nCwords
      let w := u32At bs (nw0 + 5 * idx + 1)
      let a := u32At bs (nw0 + 5 * idx + 2)
      let b := u32At bs (nw0 + 5 * idx + 3)
      if a ≥ idx || b ≥ idx then false
      else
        let ab := nw0 + 5 * a
        let bb := nw0 + 5 * b
        decide (u32At bs ab < opEq ∧ u32At bs bb < opEq ∧
          u32At bs (ab + 1) = w ∧ u32At bs (bb + 1) = w) := by
  unfold validNodeAt opVar opConst opExtract opUmod at *; dsimp only
  rw [bv_ite_f (by omega), bv_ite_f (by simp; omega), bv_ite_f (by simp; omega),
    bv_ite_f (by simp; omega), bv_ite_t hle]

public theorem validNodeAt_unop {bs : List UInt8} {nVars nCwords idx : Nat}
    (hgt : opUmod < u32At bs (nodesOff nVars nCwords + 5 * idx))
    (hle : u32At bs (nodesOff nVars nCwords + 5 * idx) ≤ opCpop) :
    validNodeAt bs nVars nCwords idx =
      let nw0 := nodesOff nVars nCwords
      let w := u32At bs (nw0 + 5 * idx + 1)
      let a := u32At bs (nw0 + 5 * idx + 2)
      if a ≥ idx then false
      else
        let ab := nw0 + 5 * a
        decide (u32At bs ab < opEq ∧ u32At bs (ab + 1) = w) := by
  unfold validNodeAt opVar opConst opExtract opUmod opCpop at *; dsimp only
  rw [bv_ite_f (by omega), bv_ite_f (by simp; omega), bv_ite_f (by simp; omega),
    bv_ite_f (by simp; omega), bv_ite_f (by omega), bv_ite_t hle]

public theorem validNodeAt_append {bs : List UInt8} {nVars nCwords idx : Nat}
    (h17 : u32At bs (nodesOff nVars nCwords + 5 * idx) = opAppend) :
    validNodeAt bs nVars nCwords idx =
      let nw0 := nodesOff nVars nCwords
      let w := u32At bs (nw0 + 5 * idx + 1)
      let a := u32At bs (nw0 + 5 * idx + 2)
      let b := u32At bs (nw0 + 5 * idx + 3)
      if a ≥ idx || b ≥ idx then false
      else
        let ab := nw0 + 5 * a
        let bb := nw0 + 5 * b
        decide (u32At bs ab < opEq ∧ u32At bs bb < opEq ∧
          u32At bs (ab + 1) + u32At bs (bb + 1) = w) := by
  unfold validNodeAt opVar opConst opExtract opUmod opCpop opAppend at *; dsimp only
  rw [bv_ite_f (by omega), bv_ite_f (by simp [h17]), bv_ite_f (by simp [h17]),
    bv_ite_f (by simp [h17]), bv_ite_f (by omega), bv_ite_f (by omega),
    bv_ite_t (by simp [h17])]

public theorem validNodeAt_rep {bs : List UInt8} {nVars nCwords idx : Nat}
    (h18 : u32At bs (nodesOff nVars nCwords + 5 * idx) = opReplicate) :
    validNodeAt bs nVars nCwords idx =
      let nw0 := nodesOff nVars nCwords
      let w := u32At bs (nw0 + 5 * idx + 1)
      let a := u32At bs (nw0 + 5 * idx + 2)
      let b := u32At bs (nw0 + 5 * idx + 3)
      if a ≥ idx then false
      else
        let ab := nw0 + 5 * a
        decide (u32At bs ab < opEq ∧ u32At bs (ab + 1) * b = w) := by
  unfold validNodeAt opVar opConst opExtract opUmod opCpop opAppend opReplicate at *; dsimp only
  rw [bv_ite_f (by omega), bv_ite_f (by simp [h18]), bv_ite_f (by simp [h18]),
    bv_ite_f (by simp [h18]), bv_ite_f (by omega), bv_ite_f (by omega),
    bv_ite_f (by simp [h18]), bv_ite_t (by simp [h18])]

public theorem validNodeAt_shift {bs : List UInt8} {nVars nCwords idx : Nat}
    (hgt : opReplicate < u32At bs (nodesOff nVars nCwords + 5 * idx))
    (hle : u32At bs (nodesOff nVars nCwords + 5 * idx) ≤ opAshr) :
    validNodeAt bs nVars nCwords idx =
      let nw0 := nodesOff nVars nCwords
      let w := u32At bs (nw0 + 5 * idx + 1)
      let a := u32At bs (nw0 + 5 * idx + 2)
      let b := u32At bs (nw0 + 5 * idx + 3)
      if a ≥ idx || b ≥ idx then false
      else
        let ab := nw0 + 5 * a
        let bb := nw0 + 5 * b
        decide (u32At bs ab < opEq ∧ u32At bs bb < opEq ∧ u32At bs (ab + 1) = w) := by
  unfold validNodeAt opVar opConst opExtract opUmod opCpop opAppend opReplicate opAshr at *
  dsimp only
  rw [bv_ite_f (by omega), bv_ite_f (by simp; omega), bv_ite_f (by simp; omega),
    bv_ite_f (by simp; omega), bv_ite_f (by omega), bv_ite_f (by omega),
    bv_ite_f (by simp; omega), bv_ite_f (by simp; omega), bv_ite_t hle]

public theorem validNodeAt_w_ne1 {bs : List UInt8} {nVars nCwords idx : Nat}
    (hgt : opAshr < u32At bs (nodesOff nVars nCwords + 5 * idx))
    (hlt : u32At bs (nodesOff nVars nCwords + 5 * idx) < 32)
    (hne : u32At bs (nodesOff nVars nCwords + 5 * idx + 1) ≠ 1) :
    validNodeAt bs nVars nCwords idx = false := by
  unfold validNodeAt opVar opConst opExtract opUmod opCpop opAppend opReplicate opAshr at *
  dsimp only
  rw [bv_ite_f (by omega), bv_ite_f (by simp; omega), bv_ite_f (by simp; omega),
    bv_ite_f (by simp; omega), bv_ite_f (by omega), bv_ite_f (by omega),
    bv_ite_f (by simp; omega), bv_ite_f (by simp; omega), bv_ite_f (by omega), bv_ite_t hne]

public theorem validNodeAt_cmp {bs : List UInt8} {nVars nCwords idx : Nat}
    (hgt : opAshr < u32At bs (nodesOff nVars nCwords + 5 * idx))
    (hle : u32At bs (nodesOff nVars nCwords + 5 * idx) ≤ opUlt)
    (hw : u32At bs (nodesOff nVars nCwords + 5 * idx + 1) = 1) :
    validNodeAt bs nVars nCwords idx =
      let nw0 := nodesOff nVars nCwords
      let a := u32At bs (nw0 + 5 * idx + 2)
      let b := u32At bs (nw0 + 5 * idx + 3)
      if a ≥ idx || b ≥ idx then false
      else
        let ab := nw0 + 5 * a
        let bb := nw0 + 5 * b
        decide (u32At bs ab < opEq ∧ u32At bs bb < opEq ∧
          u32At bs (ab + 1) = u32At bs (bb + 1)) := by
  unfold validNodeAt opVar opConst opExtract opUmod opCpop opAppend opReplicate opAshr
    opUlt at *
  dsimp only
  rw [bv_ite_f (by omega), bv_ite_f (by simp; omega), bv_ite_f (by simp; omega),
    bv_ite_f (by simp; omega), bv_ite_f (by omega), bv_ite_f (by omega),
    bv_ite_f (by simp; omega), bv_ite_f (by simp; omega), bv_ite_f (by omega),
    bv_ite_f (by simp [hw]), bv_ite_t hle]

public theorem validNodeAt_getlsbd {bs : List UInt8} {nVars nCwords idx : Nat}
    (h24 : u32At bs (nodesOff nVars nCwords + 5 * idx) = opGetLsbD)
    (hw : u32At bs (nodesOff nVars nCwords + 5 * idx + 1) = 1) :
    validNodeAt bs nVars nCwords idx =
      let nw0 := nodesOff nVars nCwords
      let a := u32At bs (nw0 + 5 * idx + 2)
      if a ≥ idx then false
      else decide (u32At bs (nw0 + 5 * a) < opEq) := by
  unfold validNodeAt opVar opConst opExtract opUmod opCpop opAppend opReplicate opAshr
    opUlt opGetLsbD at *
  dsimp only
  rw [bv_ite_f (by omega), bv_ite_f (by simp [h24]), bv_ite_f (by simp [h24]),
    bv_ite_f (by simp [h24]), bv_ite_f (by omega), bv_ite_f (by omega),
    bv_ite_f (by simp [h24]), bv_ite_f (by simp [h24]), bv_ite_f (by omega),
    bv_ite_f (by simp [hw]), bv_ite_f (by omega), bv_ite_t (by simp [h24])]

public theorem validNodeAt_bconst {bs : List UInt8} {nVars nCwords idx : Nat}
    (h25 : u32At bs (nodesOff nVars nCwords + 5 * idx) = opBConst)
    (hw : u32At bs (nodesOff nVars nCwords + 5 * idx + 1) = 1) :
    validNodeAt bs nVars nCwords idx =
      let nw0 := nodesOff nVars nCwords
      let a := u32At bs (nw0 + 5 * idx + 2)
      decide (a < 2) := by
  unfold validNodeAt opVar opConst opExtract opUmod opCpop opAppend opReplicate opAshr
    opUlt opGetLsbD opBConst at *
  dsimp only
  rw [bv_ite_f (by omega), bv_ite_f (by simp [h25]), bv_ite_f (by simp [h25]),
    bv_ite_f (by simp [h25]), bv_ite_f (by omega), bv_ite_f (by omega),
    bv_ite_f (by simp [h25]), bv_ite_f (by simp [h25]), bv_ite_f (by omega),
    bv_ite_f (by simp [hw]), bv_ite_f (by omega), bv_ite_f (by simp [h25]),
    bv_ite_t (by simp [h25])]

public theorem validNodeAt_bnot {bs : List UInt8} {nVars nCwords idx : Nat}
    (h26 : u32At bs (nodesOff nVars nCwords + 5 * idx) = opBNot)
    (hw : u32At bs (nodesOff nVars nCwords + 5 * idx + 1) = 1) :
    validNodeAt bs nVars nCwords idx =
      let nw0 := nodesOff nVars nCwords
      let a := u32At bs (nw0 + 5 * idx + 2)
      if a ≥ idx then false
      else decide (u32At bs (nw0 + 5 * a) ≥ opEq) := by
  unfold validNodeAt opVar opConst opExtract opUmod opCpop opAppend opReplicate opAshr
    opUlt opGetLsbD opBConst opBNot at *
  dsimp only
  rw [bv_ite_f (by omega), bv_ite_f (by simp [h26]), bv_ite_f (by simp [h26]),
    bv_ite_f (by simp [h26]), bv_ite_f (by omega), bv_ite_f (by omega),
    bv_ite_f (by simp [h26]), bv_ite_f (by simp [h26]), bv_ite_f (by omega),
    bv_ite_f (by simp [hw]), bv_ite_f (by omega), bv_ite_f (by simp [h26]),
    bv_ite_f (by simp [h26]), bv_ite_t (by simp [h26])]

public theorem validNodeAt_gate {bs : List UInt8} {nVars nCwords idx : Nat}
    (hgt : opBNot < u32At bs (nodesOff nVars nCwords + 5 * idx))
    (hle : u32At bs (nodesOff nVars nCwords + 5 * idx) ≤ opGateOr)
    (hw : u32At bs (nodesOff nVars nCwords + 5 * idx + 1) = 1) :
    validNodeAt bs nVars nCwords idx =
      let nw0 := nodesOff nVars nCwords
      let a := u32At bs (nw0 + 5 * idx + 2)
      let b := u32At bs (nw0 + 5 * idx + 3)
      if a ≥ idx || b ≥ idx then false
      else decide (u32At bs (nw0 + 5 * a) ≥ opEq ∧ u32At bs (nw0 + 5 * b) ≥ opEq) := by
  unfold validNodeAt opVar opConst opExtract opUmod opCpop opAppend opReplicate opAshr
    opUlt opGetLsbD opBConst opBNot opGateOr at *
  dsimp only
  rw [bv_ite_f (by omega), bv_ite_f (by simp; omega), bv_ite_f (by simp; omega),
    bv_ite_f (by simp; omega), bv_ite_f (by omega), bv_ite_f (by omega),
    bv_ite_f (by simp; omega), bv_ite_f (by simp; omega), bv_ite_f (by omega),
    bv_ite_f (by simp [hw]), bv_ite_f (by omega), bv_ite_f (by simp; omega),
    bv_ite_f (by simp; omega), bv_ite_f (by simp; omega), bv_ite_t hle]

public theorem validNodeAt_ite {bs : List UInt8} {nVars nCwords idx : Nat}
    (hgt : opGateOr < u32At bs (nodesOff nVars nCwords + 5 * idx))
    (hlt : u32At bs (nodesOff nVars nCwords + 5 * idx) < 32)
    (hw : u32At bs (nodesOff nVars nCwords + 5 * idx + 1) = 1) :
    validNodeAt bs nVars nCwords idx =
      let nw0 := nodesOff nVars nCwords
      let a := u32At bs (nw0 + 5 * idx + 2)
      let b := u32At bs (nw0 + 5 * idx + 3)
      let c := u32At bs (nw0 + 5 * idx + 4)
      if a ≥ idx || b ≥ idx || c ≥ idx then false
      else decide (u32At bs (nw0 + 5 * a) ≥ opEq ∧ u32At bs (nw0 + 5 * b) ≥ opEq ∧
        u32At bs (nw0 + 5 * c) ≥ opEq) := by
  unfold validNodeAt opVar opConst opExtract opUmod opCpop opAppend opReplicate opAshr
    opUlt opGetLsbD opBConst opBNot opGateOr at *
  dsimp only
  rw [bv_ite_f (by omega), bv_ite_f (by simp; omega), bv_ite_f (by simp; omega),
    bv_ite_f (by simp; omega), bv_ite_f (by omega), bv_ite_f (by omega),
    bv_ite_f (by simp; omega), bv_ite_f (by simp; omega), bv_ite_f (by omega),
    bv_ite_f (by simp [hw]), bv_ite_f (by omega), bv_ite_f (by simp; omega),
    bv_ite_f (by simp; omega), bv_ite_f (by simp; omega), bv_ite_f (by omega)]

public theorem bv_nodesOff64_eq {nv nc : Nat} (hnv : nv < 2 ^ 32) (hnc : nc < 2 ^ 32) :
    ((8 : BitVec 64) + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)) +
      (BitVec.ofNat 32 nc).setWidth 64).toNat = nodesOff nv nc := by
  unfold nodesOff
  have hsh : ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)).toNat = 2 * nv := by
    rw [BitVec.toNat_shiftLeft, bv32_ofNat_zext64_toNat hnv, Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_add, BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl, hsh,
    bv32_ofNat_zext64_toNat hnc, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

public theorem bv_nodeWord64_eq {nv nc idx : Nat}
    (hnv : nv < 2 ^ 32) (hnc : nc < 2 ^ 32) (hidx : idx < 2 ^ 32) :
    (((8 : BitVec 64) + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)) +
        (BitVec.ofNat 32 nc).setWidth 64) +
      (BitVec.ofNat 32 idx).setWidth 64 * (5 : BitVec 64)).toNat = nodesOff nv nc + 5 * idx := by
  have hm : ((BitVec.ofNat 32 idx).setWidth 64 * (5 : BitVec 64)).toNat = 5 * idx := by
    rw [BitVec.toNat_mul, bv32_ofNat_zext64_toNat hidx, show (5 : BitVec 64).toNat = 5 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_add, bv_nodesOff64_eq hnv hnc, hm,
    Nat.mod_eq_of_lt (by unfold nodesOff; omega)]

public theorem bv_read_const_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRead : Γ.Has "bv_read_u32" Spec.Validate.bvReadU32Spec)
    {progPtr : BitVec 64} {progBytes : List UInt8}
    {R : Mem 64 → Prop} {args : Tup (Arg Val) [i64, i64]}
    (hfit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hm : (bytes progPtr progBytes ⋆ R) m) (k : Nat)
    (hp : (vals args).1 = progPtr) (hk : (vals args).2.1.toNat = k)
    (hlen : 4 * (k + 1) ≤ progBytes.length)
    {cont : Tup Val [i32] → Expr Val Cont rs}
    (hcont : wp Γ Q X (cont (BitVec.ofNat 32 (u32At progBytes k), ())) m) :
    wp Γ Q X (.call "bv_read_u32" args cont) m := by
  dsimp only [vals] at hp hk; subst hp
  refine wp_call_of_spec args cont (hRead _ _ _ _ ⟨progBytes, R, hfit, ?_, hm, ?_⟩)
  · rwa [hk]
  · rwa [hk]

end LeanQbe.T.Examples.Bitblast.Proofs.Lib
