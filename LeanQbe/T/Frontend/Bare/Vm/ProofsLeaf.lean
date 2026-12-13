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
# `Bare.Vm.ProofsLeaf`: WP Proofs for Leaf Evaluator, Tape Emitter, & Tape Encoder (`<= std3`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) 3 functions of
`barevm_module` and exports reusable `call_*` helpers for `ProofsExec.lean`:
* `bare_eval_leaf_wp`
* `bare_emit_tape_wp`
* `bare_encode_tape_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Frontend.Bare.Vm

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.Bare
open scoped LeanQbe.T.FC

/-! ## 1. Reusable Call Helpers & Byte/Array Bridge Lemmas (`<= std3`) -/

public theorem call_read_uint {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {buf pos len outVal : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {bs : List UInt8} {v0 : BitVec 64} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_read_uint" readUintSpec)
    (hm : (bytes buf bs ⋆ array (t := i64) outVal [v0] ⋆ R) m)
    (hlen : len.toNat = bs.length) (hfit : bs.length < 2 ^ 60)
    (hcont : match decodeUintAt (toBA bs) pos.toNat with
      | some (v, ep) =>
        ∀ m', (bytes buf bs ⋆ array (t := i64) outVal [v.toBitVec] ⋆ R) m' →
          wp Γ Q X (k (BitVec.ofNat 64 ep, ())) m'
      | none =>
        wp Γ Q X (k (0xFFFFFFFFFFFFFFFF#64, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_read_uint"
      (Arg.var buf, Arg.var pos, Arg.var len, Arg.var outVal, ()) k) m :=
  FC.Head.head_wp_call rfl
    (hFn (buf, pos, len, outVal, ()) m _ _ ⟨bs, v0, R, hm, hlen, hfit, hcont⟩)

private theorem bv64_add_nat_toNat (x : BitVec 64) (k : Nat) (h : x.toNat + k < 2 ^ 64) :
    (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by
  rw [bv64_add_nat_eq x k h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv64_add_bv_eq (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    a + b = BitVec.ofNat 64 (a.toNat + b.toNat) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h])

private theorem bv64_sub_toNat_of (a : BitVec 64) {na : Nat} (ha : a.toNat = na)
    (b : BitVec 64) (h : b.toNat ≤ na) : (a - b).toNat = na - b.toNat := by
  rw [bv64_sub_toNat (ha ▸ h), ha]

private theorem ptr_mul8_eq (p x : BitVec 64) (h : x.toNat < 2 ^ 60) :
    p + x * 8 = p + BitVec.ofNat 64 (8 * x.toNat) :=
  congrArg (p + ·) (BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mul_comm, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide))
        (by decide))]))

private theorem ptr_add_mul8_eq (p x : BitVec 64) (k : Nat) [OfNat (BitVec 64) k]
    (hk : (OfNat.ofNat k : BitVec 64) = BitVec.ofNat 64 k) (h : x.toNat + k < 2 ^ 60) :
    p + (x + OfNat.ofNat k) * 8 = p + BitVec.ofNat 64 (8 * (x.toNat + k)) :=
  congrArg (p + ·) (BitVec.eq_of_toNat_eq (by
    have h64 : x.toNat + k < 2 ^ 64 := Nat.lt_trans h (by decide)
    rw [hk, BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
      bv64_add_nat_toNat x k h64, BitVec.toNat_ofNat, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide))]))

private theorem u64_ofBitVec_id (u : UInt64) : UInt64.ofBitVec u.toBitVec = u := by cases u; rfl

private theorem array_triple_split (p : BitVec 64) (t0 t1 t2 : BitVec 64) :
    array (t := i64) p [t0, t1, t2] =
      (array (t := i64) p [t0, t1] ⋆ array (t := i64) (p + 16) [t2]) := by
  have h := array_append (t := i64) p [t0, t1] [t2]
  simp only [Ty.bytes, Ty.size, List.length_cons, List.length_nil] at h
  exact h

private theorem array64_triple_rejoin {rom wire outTn : Val i64} {rbs wbs : List UInt8}
    {t0 t1 v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes wire wbs ⋆ array (t := i64) (outTn + 16) [v] ⋆
      (bytes rom rbs ⋆ array (t := i64) outTn [t0, t1] ⋆ R)) m) :
    (array64 outTn [t0, t1, v] ⋆ (bytes rom rbs ⋆ bytes wire wbs ⋆ R)) m := by
  have hjoin : (array (t := i64) outTn [t0, t1, v] ⋆ (bytes rom rbs ⋆ bytes wire wbs ⋆ R)) m := by
    rw [array_triple_split]; fperm hm
  sep_frame hjoin using [imp_array64]

private theorem bv64_ofNat_ne_max {n : Nat} (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n ≠ 0xFFFFFFFFFFFFFFFF#64 := by
  intro h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))] at h1
  have h2 : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  wnf_omega

private theorem u64_ofNat_toBitVec {n : Nat} (hn : n < 2 ^ 64) :
    (UInt64.ofNat n).toBitVec = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  change (UInt64.ofNat n).toNat = (BitVec.ofNat 64 n).toNat
  rw [UInt64.toNat_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem ba_append_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  apply List.ext_getElem
  · rw [List.length_append]
    change (a ++ b).size = a.size + b.size
    exact ByteArray.size_append
  · intro i hi1 _
    have hlt : i < (a ++ b).size := hi1
    change (a ++ b)[i]'hlt = _
    by_cases h : i < a.size
    · rw [ByteArray.getElem_append_left h, List.getElem_append_left h]; rfl
    · have hge : a.size ≤ i := Nat.le_of_not_lt h
      rw [ByteArray.getElem_append_right hge, List.getElem_append_right hge]; rfl

private theorem u64_ofNat_of_toNat (x : BitVec 64) :
    (UInt64.ofNat x.toNat).toBitVec = x := by
  rw [u64_ofNat_toBitVec x.isLt]; exact bv64_ofNat_toNat x

/-! ## 2. WP Proof for `bare_emit_tape` (`<= std3`) -/

public theorem bare_emit_tape_wp (Γ : Env) :
    ∀ xs m Q X, emitTapeSpec xs m Q X → Func.wp Γ bare_emit_tape_body xs m Q X := by
  rintro ⟨work, twpos, twlim, k, a, b, ⟨⟩⟩ mem Q X ⟨ws, R, hm, hle, hlim, hlen, hQ⟩
  unfold Func.wp bare_emit_tape_body
  c0_hsplit_nobound
  · change (2 ^ 64 - twpos.toNat + twlim.toNat) % 2 ^ 64 < 3 at hc
    rw [← BitVec.toNat_sub, bv64_sub_toNat hle] at hc
    have hlt' : ¬ (twpos.toNat + 3 ≤ twlim.toNat) := fun h =>
      Nat.not_lt_of_ge (Nat.le_sub_of_add_le' h) hc
    clear hc; c0_hstraight; simp only [hlt', ↓reduceIte] at hQ; exact hQ
  · change ¬ ((2 ^ 64 - twpos.toNat + twlim.toNat) % 2 ^ 64 < 3) at hc
    rw [← BitVec.toNat_sub, bv64_sub_toNat hle] at hc
    have hge' : twpos.toNat + 3 ≤ twlim.toNat := by
      have := Nat.add_le_add_left (Nat.le_of_not_lt hc) twpos.toNat
      rwa [Nat.add_sub_of_le hle] at this
    clear hc; simp only [hge', ↓reduceIte] at hQ
    have hm64 : (array64 work ws ⋆ R) mem := by sep_frame hm using [imp_array64]
    have htwWs : twpos.toNat + 3 ≤ ws.length := Nat.le_trans hge' hlim
    have htw60 : twpos.toNat + 2 < 2 ^ 60 :=
      Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) htwWs)
        (Nat.lt_trans hlen (by decide))
    have hi0 : twpos.toNat < ws.length :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) htwWs
    have hi1 : twpos.toNat + 1 < ws.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) _) htwWs
    have hi2 : twpos.toNat + 2 < ws.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) htwWs
    have htw0_60 : twpos.toNat < 2 ^ 60 := Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) htw60
    have htw1_60 : twpos.toNat + 1 < 2 ^ 60 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) htw60
    c0_hstraight
    refine wp_store_u64 work twpos.toNat hi0 hm64
      (by dsimp only [Arg.val]; exact ptr_mul8_eq work twpos htw0_60) fun m1 hm1 => ?_
    dsimp only [Arg.val] at hm1; c0_hstraight
    refine wp_store_u64 work (twpos.toNat + 1) (by rw [List.length_set]; exact hi1) hm1
      (by dsimp only [Arg.val]; exact ptr_add_mul8_eq work twpos 1 rfl htw1_60) fun m2 hm2 => ?_
    dsimp only [Arg.val] at hm2; c0_hstraight
    refine wp_store_u64 work (twpos.toNat + 2)
      (by rw [List.length_set, List.length_set]; exact hi2) hm2
      (by dsimp only [Arg.val]; exact ptr_add_mul8_eq work twpos 2 rfl htw60) fun m3 hm3 => ?_
    dsimp only [Arg.val] at hm3; c0_hstraight
    have hret : twpos + 3 = BitVec.ofNat 64 (twpos.toNat + 3) :=
      bv64_add_nat_eq twpos 3
        (Nat.lt_of_le_of_lt htwWs (Nat.lt_trans hlen (by decide)))
    rw [hret]; exact hQ m3 (by sep_frame hm3 using [imp_array_i64])

/-! ## 3. WP Proof for `bare_eval_leaf` (`<= std3`) -/

private theorem decodeFixedLEAt_1_eq {wbs : List UInt8} {pos : Nat} (h : pos + 1 ≤ wbs.length) :
    decodeFixedLEAt 1 (toBA wbs) pos = some ((wbs[pos]'(by wnf_omega)).toNat, pos + 1) := by
  have h0 : pos < (toBA wbs).size := by rw [toBA_size]; wnf_omega
  have h1 : pos + 1 ≤ (toBA wbs).size := by rw [toBA_size]; wnf_omega
  simp only [decodeFixedLEAt, h0, h1, ↓reduceDIte, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
  rfl

private theorem decodeFixedLEAt_2_of_u16 {wbs : List UInt8} {pos : Nat} {v : UInt16}
    (h : decodeU16At (toBA wbs) pos = some (v, pos + 2)) :
    decodeFixedLEAt 2 (toBA wbs) pos = some (v.toNat, pos + 2) := by
  unfold decodeU16At at h
  cases hd : decodeFixedLEAt 2 (toBA wbs) pos with
  | none => simp only [hd] at h; cases h
  | some p =>
    rcases p with ⟨n, ep⟩
    simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨_, _, hnlt, _⟩ := encodeFixedLE_of_decodeFixedLEAt hd
    simp only [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ 16 by wnf_omega)]

private theorem decodeFixedLEAt_4_of_u32 {wbs : List UInt8} {pos : Nat} {v : UInt32}
    (h : decodeU32At (toBA wbs) pos = some (v, pos + 4)) :
    decodeFixedLEAt 4 (toBA wbs) pos = some (v.toNat, pos + 4) := by
  unfold decodeU32At at h
  cases hd : decodeFixedLEAt 4 (toBA wbs) pos with
  | none => simp only [hd] at h; cases h
  | some p =>
    rcases p with ⟨n, ep⟩
    simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨_, _, hnlt, _⟩ := encodeFixedLE_of_decodeFixedLEAt hd
    simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ 32 by wnf_omega)]

private theorem decodeFixedLEAt_8_of_u64 {wbs : List UInt8} {pos : Nat} {v : UInt64}
    (h : decodeU64At (toBA wbs) pos = some (v, pos + 8)) :
    decodeFixedLEAt 8 (toBA wbs) pos = some (v.toNat, pos + 8) := by
  unfold decodeU64At at h
  cases hd : decodeFixedLEAt 8 (toBA wbs) pos with
  | none => simp only [hd] at h; cases h
  | some p =>
    rcases p with ⟨n, ep⟩
    simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨_, _, hnlt, _⟩ := encodeFixedLE_of_decodeFixedLEAt hd
    simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ 64 by wnf_omega)]

private theorem romWf_fixed_scalar_blen {r : BareRom} {tid : Nat} {nd : RomNode}
    (hwf : r.Wf) (htid : tid < r.nodes.size) (hnd : r.nodes[tid]'htid = nd)
    (hopc : nd.opc = opFixed) (hnf3 : nd.flags ≠ fixedFlagData) :
    nd.b.toNat = 1 ∨ nd.b.toNat = 2 ∨ nd.b.toNat = 4 ∨ nd.b.toNat = 8 := by
  have hn := romWf_node hwf htid
  rw [hnd] at hn
  unfold romNodeWfB at hn
  simp only [hopc, show (opFixed == opUint) = false by decide,
    show (opFixed == opInt) = false by decide, show (opFixed == opBool) = false by decide,
    show (opFixed == opStr) = false by decide, show (opFixed == opDataVar) = false by decide,
    show (opFixed == opVoid) = false by decide, show (opFixed == opFixed) = true by decide,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hn
  rcases hn with ⟨_, hfl⟩
  by_cases h0 : nd.flags = fixedFlagUint
  · simp only [h0, beq_self_eq_true, Bool.true_or, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hfl
    rcases hfl with ((h | h) | h) | h <;> rw [h] <;> decide
  · by_cases h1 : nd.flags = fixedFlagSint
    · simp only [h1, beq_self_eq_true, Bool.or_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hfl
      rcases hfl with ((h | h) | h) | h <;> rw [h] <;> decide
    · by_cases h2 : nd.flags = fixedFlagFloat
      · simp only [h2, fixedFlagUint, fixedFlagSint, fixedFlagFloat, beq_iff_eq,
          Bool.or_eq_true, ↓reduceIte] at hfl
        have hfl' : nd.b = 4 ∨ nd.b = 8 := by
          simp only [show (2 : UInt8) ≠ 0 by decide, show (2 : UInt8) ≠ 1 by decide,
            or_self, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hfl
          exact hfl
        rcases hfl' with h | h <;> rw [h] <;> decide
      · simp only [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2,
          beq_false_of_ne hnf3, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hfl

private theorem romWf_enum_tags_bd {r : BareRom} {tid : Nat} {nd : RomNode}
    (hwf : r.Wf) (htid : tid < r.nodes.size) (hnd : r.nodes[tid]'htid = nd)
    (hopc : nd.opc = opEnum) : nd.a.toNat + nd.b.toNat ≤ r.tags.size := by
  have hn := romWf_node hwf htid
  rw [hnd] at hn; unfold romNodeWfB at hn; rw [hopc] at hn
  change ((nd.flags == 0 && nd.minBytes == 1) &&
    strictlySortedU64SliceB r.tags nd.a.toNat nd.b.toNat) = true at hn
  simp only [Bool.and_eq_true] at hn
  have hss := hn.2
  unfold strictlySortedU64SliceB at hss
  cases hbn : nd.b.toNat with
  | zero => rw [hbn] at hss; cases hss
  | succ k =>
    rw [hbn] at hss
    by_cases hbd : nd.a.toNat + (k + 1) ≤ r.tags.size
    · exact hbd
    · simp only [hbd] at hss; exact False.elim (Bool.false_ne_true hss)

private theorem vmEvalLeaf_uint (r : BareRom) (nd : RomNode) (wbs : List UInt8) (pos : Nat)
    (hopc : nd.opc = opUint) :
    vmEvalLeaf r nd (toBA wbs) pos = match decodeUintAt (toBA wbs) pos with
      | some (v, ep) => some (ep, ⟨tapeKindUint, 0, v⟩)
      | none => none := by
  unfold vmEvalLeaf; simp only [hopc, beq_self_eq_true, ↓reduceIte]; rfl

private theorem vmEvalLeaf_int (r : BareRom) (nd : RomNode) (wbs : List UInt8) (pos : Nat)
    (hopc : nd.opc = opInt) :
    vmEvalLeaf r nd (toBA wbs) pos = match decodeUintAt (toBA wbs) pos with
      | some (u, ep) => some (ep, ⟨tapeKindInt, 0, (zigzagDecode u).toUInt64⟩)
      | none => none := by
  unfold vmEvalLeaf
  simp only [hopc, show (opInt == opUint) = false by decide, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte]; rfl

private theorem vmEvalLeaf_fixed (r : BareRom) (nd : RomNode) (wbs : List UInt8) (pos : Nat)
    (hopc : nd.opc = opFixed) :
    vmEvalLeaf r nd (toBA wbs) pos =
      if pos + nd.b.toNat ≤ wbs.length then
        if nd.flags == fixedFlagData then
          some (pos + nd.b.toNat, ⟨tapeKindDataFixed, UInt64.ofNat pos, nd.b⟩)
        else match decodeFixedLEAt nd.b.toNat (toBA wbs) pos with
          | some (v, ep) => some (ep, ⟨tapeKindFixedScalar, nd.b, UInt64.ofNat v⟩)
          | none => none
      else none := by
  unfold vmEvalLeaf
  simp only [hopc, show (opFixed == opUint) = false by decide,
    show (opFixed == opInt) = false by decide, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, toBA_size]; rfl

private theorem vmEvalLeaf_bool (r : BareRom) (nd : RomNode) (wbs : List UInt8) (pos : Nat)
    (hopc : nd.opc = opBool) :
    vmEvalLeaf r nd (toBA wbs) pos =
      if h : pos < wbs.length then
        if wbs[pos]'h == 0 then some (pos + 1, ⟨tapeKindBool, 0, 0⟩)
        else if wbs[pos]'h == 1 then some (pos + 1, ⟨tapeKindBool, 0, 1⟩)
        else none
      else none := by
  unfold vmEvalLeaf
  simp only [hopc, show (opBool == opUint) = false by decide,
    show (opBool == opInt) = false by decide, show (opBool == opFixed) = false by decide,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, toBA_size]; rfl

private theorem vmEvalLeaf_void (r : BareRom) (nd : RomNode) (wbs : List UInt8) (pos : Nat)
    (hposLe : pos ≤ wbs.length) (hopc : nd.opc = opVoid) :
    vmEvalLeaf r nd (toBA wbs) pos = some (pos, ⟨tapeKindVoid, 0, 0⟩) := by
  unfold vmEvalLeaf
  simp only [hopc, show (opVoid == opUint) = false by decide,
    show (opVoid == opInt) = false by decide, show (opVoid == opFixed) = false by decide,
    show (opVoid == opBool) = false by decide, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, toBA_size, hposLe]

private theorem vmEvalLeaf_str (r : BareRom) (nd : RomNode) (wbs : List UInt8) (pos : Nat)
    (hopc : nd.opc = opStr) :
    vmEvalLeaf r nd (toBA wbs) pos = match decodeUintAt (toBA wbs) pos with
      | some (len, dp) =>
        if dp + len.toNat ≤ wbs.length then
          if utf8ValidSlice (toBA wbs) dp len.toNat then
            some (dp + len.toNat, ⟨tapeKindStr, UInt64.ofNat dp, len⟩)
          else none
        else none
      | none => none := by
  unfold vmEvalLeaf
  simp only [hopc, show (opStr == opUint) = false by decide,
    show (opStr == opInt) = false by decide, show (opStr == opFixed) = false by decide,
    show (opStr == opBool) = false by decide, show (opStr == opVoid) = false by decide,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, toBA_size]; rfl

private theorem vmEvalLeaf_datavar (r : BareRom) (nd : RomNode) (wbs : List UInt8) (pos : Nat)
    (hopc : nd.opc = opDataVar) :
    vmEvalLeaf r nd (toBA wbs) pos = match decodeUintAt (toBA wbs) pos with
      | some (len, dp) =>
        if dp + len.toNat ≤ wbs.length then
          some (dp + len.toNat, ⟨tapeKindDataVar, UInt64.ofNat dp, len⟩)
        else none
      | none => none := by
  unfold vmEvalLeaf
  simp only [hopc, show (opDataVar == opUint) = false by decide,
    show (opDataVar == opInt) = false by decide, show (opDataVar == opFixed) = false by decide,
    show (opDataVar == opBool) = false by decide, show (opDataVar == opVoid) = false by decide,
    show (opDataVar == opStr) = false by decide, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, toBA_size]; rfl

private theorem vmEvalLeaf_enum (r : BareRom) (nd : RomNode) (wbs : List UInt8) (pos : Nat)
    (hopc : nd.opc = opEnum) :
    vmEvalLeaf r nd (toBA wbs) pos = match decodeUintAt (toBA wbs) pos with
      | some (tag, ep) =>
        if romEnumSearch r.tags nd.a.toNat tag 0 nd.b.toNat then
          some (ep, ⟨tapeKindEnum, 0, tag⟩)
        else none
      | none => none := by
  unfold vmEvalLeaf romEnumHasTagB
  simp only [hopc, show (opEnum == opUint) = false by decide,
    show (opEnum == opInt) = false by decide, show (opEnum == opFixed) = false by decide,
    show (opEnum == opBool) = false by decide, show (opEnum == opVoid) = false by decide,
    show (opEnum == opStr) = false by decide, show (opEnum == opDataVar) = false by decide,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem eval_leaf_nonleaf_none {r : BareRom} {nd : RomNode} {wbs : List UInt8} {pos : Nat}
    (hn0 : BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ 0)
    (hn1 : BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ 1)
    (hn2 : BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ 2)
    (hn3 : BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ 3)
    (hn4 : BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ 4)
    (hn5 : BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ 5)
    (hn6 : BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ 6)
    (hn7 : BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ 7) :
    vmEvalLeaf r nd (toBA wbs) pos = none := by
  have hne : ∀ k : Nat, k < 8 →
      BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ BitVec.ofNat 64 k →
      nd.opc ≠ UInt8.ofNat k := fun k hk hne heq =>
    hne ((bv64_eq_iff_u8_toNat (k := k) (Nat.lt_trans hk (by decide))).mpr (by
      rw [heq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))]))
  unfold vmEvalLeaf
  have h0 := beq_false_of_ne (hne 0 (by decide) hn0)
  have h1 := beq_false_of_ne (hne 1 (by decide) hn1)
  have h2 := beq_false_of_ne (hne 2 (by decide) hn2)
  have h3 := beq_false_of_ne (hne 3 (by decide) hn3)
  have h4 := beq_false_of_ne (hne 4 (by decide) hn4)
  have h5 := beq_false_of_ne (hne 5 (by decide) hn5)
  have h6 := beq_false_of_ne (hne 6 (by decide) hn6)
  have h7 := beq_false_of_ne (hne 7 (by decide) hn7)
  simp only [opUint, opInt, opFixed, opBool, opVoid, opStr, opDataVar, opEnum]
  change (if (nd.opc == UInt8.ofNat 0) = true then _ else
    if (nd.opc == UInt8.ofNat 1) = true then _ else
    if (nd.opc == UInt8.ofNat 2) = true then _ else
    if (nd.opc == UInt8.ofNat 3) = true then _ else
    if (nd.opc == UInt8.ofNat 4) = true then _ else
    if (nd.opc == UInt8.ofNat 5) = true then _ else
    if (nd.opc == UInt8.ofNat 6) = true then _ else
    if (nd.opc == UInt8.ofNat 7) = true then _ else none) = none
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, Bool.false_eq_true, ↓reduceIte]

private theorem wp_store_triple_u64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {outTn : Val i64} {v0 v1 v2 : Arg Val i64} {t0 t1 t2 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hmT : (array64 outTn [t0, t1, t2] ⋆ R) m)
    (hk : ∀ m', (array64 outTn [v0.val, v1.val, v2.val] ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.imm 0, Arg.imm 8, ())) fun p_1 =>
      .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_1.fst, ())) fun p_2 =>
      .store (t := i64) v0 (Arg.var p_2.fst)
        (.let_ (Op.mk (.mul i64) (Arg.imm 1, Arg.imm 8, ())) fun p_3 =>
         .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_3.fst, ())) fun p_4 =>
         .store (t := i64) v1 (Arg.var p_4.fst)
           (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.imm 8, ())) fun p_5 =>
            .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_5.fst, ())) fun p_6 =>
            .store (t := i64) v2 (Arg.var p_6.fst) k))) m := by
  c0_hstraight
  refine wp_store_u64 outTn 0 (xs := [t0, t1, t2]) (Nat.zero_lt_succ 2) hmT rfl fun m1 hm1 => ?_
  c0_hstraight
  refine wp_store_u64 outTn 1 (xs := [v0.val, t1, t2])
    (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hm1 rfl fun m2 hm2 => ?_
  c0_hstraight
  exact wp_store_u64 outTn 2 (xs := [v0.val, v1.val, t2])
    (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))) hm2 rfl hk

private theorem eval_leaf_fixed_scalar_ok {Γ : Env} {Q : Post [i64]} {X : XPost}
    {r : BareRom} {wbs : List UInt8} {nd : RomNode}
    {rom wire pos outTn : Val i64} {t0 t1 t2 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (hRD16 : Γ.Has "bare_rd_u16" rdU16Spec) (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec)
    (hmW : (bytes wire wbs ⋆
      (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) outTn [t0, t1, t2] ⋆ R)) mem)
    (hmT : (array64 outTn [t0, t1, t2] ⋆
      (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆ R)) mem)
    (hfitW : wbs.length < 2 ^ 60) (hle' : pos.toNat + nd.b.toNat ≤ wbs.length)
    (hbValid : nd.b.toNat = 1 ∨ nd.b.toNat = 2 ∨ nd.b.toNat = 4 ∨ nd.b.toNat = 8)
    (hQ : match (match decodeFixedLEAt nd.b.toNat (toBA wbs) pos.toNat with
        | some (v, ep) => some (ep, (⟨tapeKindFixedScalar, nd.b, UInt64.ofNat v⟩ : TapeNode))
        | none => none) with
      | some (ep, tn) => ∀ m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [tn.kind.toBitVec, tn.a.toBitVec, tn.b.toBitVec] ⋆ R) m' →
          Q (BitVec.ofNat 64 ep, ()) m'
      | none => ∀ t0' t1' t2' m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [t0', t1', t2'] ⋆ R) m' → Q (0xFFFFFFFFFFFFFFFF#64, ()) m') :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons (fun p =>
      .let_ (Op.mk (.mul i64) (Arg.imm 0, Arg.imm 8, ())) fun p_1 =>
      .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_1.fst, ())) fun p_2 =>
      .store (t := i64) (Arg.imm 2) (Arg.var p_2.fst)
        (.let_ (Op.mk (.mul i64) (Arg.imm 1, Arg.imm 8, ())) fun p_3 =>
         .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_3.fst, ())) fun p_4 =>
         .store (t := i64) (Arg.var nd.b.toBitVec) (Arg.var p_4.fst)
           (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.imm 8, ())) fun p_5 =>
            .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_5.fst, ())) fun p_6 =>
            .store (t := i64) (Arg.var p.fst) (Arg.var p_6.fst)
              (.let_ (Op.mk (.add i64) (Arg.var pos, Arg.var nd.b.toBitVec, ())) fun p =>
               .ret (Arg.var p.fst, ()))))) .nil) fun Js =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var nd.b.toBitVec, Arg.imm 1, ())) fun p =>
      .jnz (Arg.var p.fst)
        (.let_ (Op.mk (.add i64) (Arg.var wire, Arg.var pos, ())) fun p =>
         .load i8 (Arg.var p.fst) fun ld =>
         .let_ (Op.mk (.zext 8 64) (Arg.var ld, ())) fun p => .jump Js.fst (Arg.var p.fst, ()))
        (.group (sig := [[i64]])
          (fun _ => .cons (fun p => .jump Js.fst (Arg.var p.fst, ())) .nil) fun Js =>
          .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var nd.b.toBitVec, Arg.imm 2, ())) fun p =>
          .jnz (Arg.var p.fst)
            (.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u16"
              (Arg.var wire, Arg.var pos, ()) fun p => .jump Js.fst (Arg.var p.fst, ()))
            (.group (sig := [[i64]])
              (fun _ => .cons (fun p => .jump Js.fst (Arg.var p.fst, ())) .nil) fun Js =>
              .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var nd.b.toBitVec, Arg.imm 4, ())) fun p =>
              .jnz (Arg.var p.fst)
                (.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u32"
                  (Arg.var wire, Arg.var pos, ()) fun p => .jump Js.fst (Arg.var p.fst, ()))
                (.let_ (Op.mk (.cmp .eq i64 .bool rfl)
                  (Arg.var nd.b.toBitVec, Arg.imm 8, ())) fun p =>
                 .jnz (Arg.var p.fst)
                   (.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u64"
                     (Arg.var wire, Arg.var pos, ()) fun p => .jump Js.fst (Arg.var p.fst, ()))
                   (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())))))) mem := by
  have h64W : wbs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hfitW (by decide))
  have hbNat : nd.b.toBitVec.toNat = nd.b.toNat := rfl
  refine wp_unroll_group fun Jv hJv => ?_
  have hDone : ∀ v : Val i64, decodeFixedLEAt nd.b.toNat (toBA wbs) pos.toNat =
      some (v.toNat, pos.toNat + nd.b.toNat) → Jv (v, ()) mem := fun v hdec => by
    refine hJv (v, ()) mem ?_; rw [hdec] at hQ
    refine wp_store_triple_u64 hmT fun m3 hm3 => ?_
    dsimp only [Arg.val] at hm3; c0_hstraight
    have htk2 : (tapeKindFixedScalar : UInt64).toBitVec = 2 := rfl
    dsimp only at hQ; rw [htk2, u64_ofNat_of_toNat v] at hQ
    rw [bv64_add_bv_eq pos nd.b.toBitVec (Nat.lt_of_le_of_lt hle' (Nat.lt_trans hfitW (by decide)))]
    exact hQ m3 (by sep_frame hm3 using [imp_array_i64])
  clear hJv; c0_hsplit_nobound
  · have hb1' : nd.b.toNat = 1 := congrArg BitVec.toNat hc; clear hc
    have hltW : pos.toNat < wbs.length := Nat.lt_of_lt_of_le (hb1' ▸ Nat.lt_succ_self _) hle'
    c0_hstraight
    refine wp_load_u8 wire pos.toNat hltW h64W hmW
      (by dsimp only [Arg.val]; congr 1; exact (bv64_ofNat_toNat pos).symm) ?_
    c0_hstraight; refine hDone _ ?_
    rw [hb1', zext8_ofNat_toNat]; exact decodeFixedLEAt_1_eq (hb1' ▸ hle')
  · have hnb1 := hc; clear hc
    refine wp_unroll_group fun Jv2 hJv2 => ?_
    have hDone2 : ∀ v : Val i64, decodeFixedLEAt nd.b.toNat (toBA wbs) pos.toNat =
        some (v.toNat, pos.toNat + nd.b.toNat) → Jv2 (v, ()) mem := fun v hdec =>
      hJv2 (v, ()) mem (by c0_hstraight; exact hDone v hdec)
    clear hJv2 hDone; c0_hsplit_nobound
    · have hb2' : nd.b.toNat = 2 := congrArg BitVec.toNat hc; clear hc
      have hd16 := decodeU16At_eq_of_le (bs := wbs) (off := pos.toNat) (hb2' ▸ hle')
      generalize hv16 : (UInt16.ofNat _ : UInt16) = v16 at hd16; clear hv16
      refine call_rd_u16 hRD16 hmW rfl (hb2' ▸ hle') hfitW hd16 ?_; c0_hstraight
      refine hDone2 _ ?_
      have hvNat : (BitVec.ofNat 64 v16.toNat).toNat = v16.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans v16.toNat_lt (by decide))]
      rw [hb2', hvNat]; exact decodeFixedLEAt_2_of_u16 hd16
    · have hnb2 := hc; clear hc
      refine wp_unroll_group fun Jv4 hJv4 => ?_
      have hDone4 : ∀ v : Val i64, decodeFixedLEAt nd.b.toNat (toBA wbs) pos.toNat =
          some (v.toNat, pos.toNat + nd.b.toNat) → Jv4 (v, ()) mem := fun v hdec =>
        hJv4 (v, ()) mem (by c0_hstraight; exact hDone2 v hdec)
      clear hJv4 hDone2; c0_hsplit_nobound
      · have hb4' : nd.b.toNat = 4 := congrArg BitVec.toNat hc; clear hc
        have hd32 := decodeU32At_eq_of_le (bs := wbs) (off := pos.toNat) (hb4' ▸ hle')
        generalize hv32 : (UInt32.ofNat _ : UInt32) = v32 at hd32; clear hv32
        refine call_rd_u32 hRD32 hmW rfl (hb4' ▸ hle') hfitW hd32 ?_; c0_hstraight
        refine hDone4 _ ?_
        have hvNat : (BitVec.ofNat 64 v32.toNat).toNat = v32.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans v32.toNat_lt (by decide))]
        rw [hb4', hvNat]; exact decodeFixedLEAt_4_of_u32 hd32
      · have hnb4 := hc; clear hc; c0_hsplit_nobound
        · have hb8' : nd.b.toNat = 8 := congrArg BitVec.toNat hc; clear hc
          obtain ⟨_, _, _, _, hd64⟩ := decodeU64At_eq_split (bs := wbs) (off := pos.toNat)
            (hb8' ▸ hle')
          refine call_rd_u64 hRD64 hmW rfl (hb8' ▸ hle') hfitW hd64 ?_; c0_hstraight
          exact hDone4 _ (by rw [hb8']; exact decodeFixedLEAt_8_of_u64 hd64)
        · exfalso
          rcases hbValid with h | h | h | h
          · exact hnb1 (BitVec.eq_of_toNat_eq (by rw [hbNat, h]; rfl))
          · exact hnb2 (BitVec.eq_of_toNat_eq (by rw [hbNat, h]; rfl))
          · exact hnb4 (BitVec.eq_of_toNat_eq (by rw [hbNat, h]; rfl))
          · exact hc (BitVec.eq_of_toNat_eq (by rw [hbNat, h]; rfl))

private theorem eval_leaf_str_ok {Γ : Env} {Q : Post [i64]} {X : XPost}
    {r : BareRom} {wbs : List UInt8} {nd : RomNode}
    {rom wire pos wireLen outTn : Val i64} {t0 t1 t2 : BitVec 64}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hRU : Γ.Has "bare_read_uint" readUintSpec) (hUTF : Γ.Has "bare_utf8_valid" utf8ValidSpec)
    (hm : (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
      array (t := i64) outTn [t0, t1, t2] ⋆ R) mem)
    (hmS : (bytes wire wbs ⋆ array (t := i64) (outTn + 16) [t2] ⋆
      (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) outTn [t0, t1] ⋆ R)) mem)
    (hwLen : wireLen.toNat = wbs.length) (hfitW : wbs.length < 2 ^ 60) (hopc : nd.opc = opStr)
    (hQ : match vmEvalLeaf r nd (toBA wbs) pos.toNat with
      | some (ep, tn) => ∀ m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [tn.kind.toBitVec, tn.a.toBitVec, tn.b.toBitVec] ⋆ R) m' →
          Q (BitVec.ofNat 64 ep, ()) m'
      | none => ∀ t0' t1' t2' m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [t0', t1', t2'] ⋆ R) m' → Q (0xFFFFFFFFFFFFFFFF#64, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_read_uint"
      (Arg.var wire, Arg.var pos, Arg.var wireLen, Arg.var (outTn + 16), ()) fun p =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p.fst, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
        fun p_1 =>
      .jnz (Arg.var p_1.fst) (.ret (Arg.var p.fst, ()))
        (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.imm 8, ())) fun p_2 =>
         .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_2.fst, ())) fun p_3 =>
         .load i64 (Arg.var p_3.fst) fun ld =>
         .let_ (Op.mk (.sub i64) (Arg.var wireLen, Arg.var p.fst, ())) fun p_4 =>
         .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ld, Arg.var p_4.fst, ())) fun p_5 =>
         .jnz (Arg.var p_5.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
           (.call (as := [i64, i64, i64]) (bs := [i64]) "bare_utf8_valid"
             (Arg.var wire, Arg.var p.fst, Arg.var ld, ()) fun p_6 =>
             .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p_6.fst, Arg.imm 0, ())) fun p_7 =>
             .jnz (Arg.var p_7.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
               (.let_ (Op.mk (.mul i64) (Arg.imm 0, Arg.imm 8, ())) fun p_8 =>
                .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_8.fst, ())) fun p_9 =>
                .store (t := i64) (Arg.imm 5) (Arg.var p_9.fst)
                  (.let_ (Op.mk (.mul i64) (Arg.imm 1, Arg.imm 8, ())) fun p_10 =>
                   .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_10.fst, ())) fun p_11 =>
                   .store (t := i64) (Arg.var p.fst) (Arg.var p_11.fst)
                     (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.imm 8, ())) fun p_12 =>
                      .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_12.fst, ())) fun p_13 =>
                      .store (t := i64) (Arg.var ld) (Arg.var p_13.fst)
                        (.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.var ld, ())) fun p =>
                         .ret (Arg.var p.fst, ())))))))) mem := by
  rw [vmEvalLeaf_str r nd wbs pos.toNat hopc] at hQ
  refine call_read_uint hRU hmS hwLen hfitW ?_
  cases hd : decodeUintAt (toBA wbs) pos.toNat with
  | none =>
    dsimp only; rw [hd] at hQ; c0_hsplit_nobound
    · clear hc; c0_hstraight; exact hQ t0 t1 t2 mem hm
    · exact (hc trivial).elim
  | some pr =>
    rcases pr with ⟨len, dp⟩; rw [hd] at hQ; intro m1 hm1
    obtain ⟨_, hdpLe, _⟩ := encodeUint_of_decodeUintAt hd; rw [toBA_size] at hdpLe
    have hdp60 : dp < 2 ^ 60 := Nat.lt_of_le_of_lt hdpLe hfitW
    have hne : BitVec.ofNat 64 dp ≠ 0xFFFFFFFFFFFFFFFF#64 := bv64_ofNat_ne_max hdp60
    c0_hsplit_nobound
    · exact absurd hc hne
    · clear hc
      have hm1T := array64_triple_rejoin hm1
      c0_hstraight
      refine wp_load_u64 outTn 2 (xs := [t0, t1, len.toBitVec])
        (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))) hm1T rfl ?_
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      have hdpBv : (BitVec.ofNat 64 dp).toNat = dp := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hdp60 (by decide))]
      have hdpBvLe : (BitVec.ofNat 64 dp).toNat ≤ wbs.length := by rw [hdpBv]; exact hdpLe
      have hlenBv : len.toBitVec.toNat = len.toNat := rfl
      c0_hsplit_nobound
      · change (2 ^ 64 - (BitVec.ofNat 64 dp).toNat + wireLen.toNat) % 2 ^ 64 < len.toNat at hc
        rw [← BitVec.toNat_sub, bv64_sub_toNat_of wireLen hwLen _ hdpBvLe, hdpBv] at hc
        have hgt' : ¬ (dp + len.toNat ≤ wbs.length) := fun h =>
          Nat.not_lt_of_ge (Nat.le_sub_of_add_le' h) hc
        clear hc; c0_hstraight
        simp only [hgt', ↓reduceIte] at hQ
        exact hQ t0 t1 len.toBitVec m1 (by sep_frame hm1T using [imp_array_i64])
      · change ¬ ((2 ^ 64 - (BitVec.ofNat 64 dp).toNat + wireLen.toNat) % 2 ^ 64 < len.toNat) at hc
        rw [← BitVec.toNat_sub, bv64_sub_toNat_of wireLen hwLen _ hdpBvLe, hdpBv] at hc
        have hle' : dp + len.toNat ≤ wbs.length := by
          have := Nat.add_le_add_left (Nat.le_of_not_lt hc) dp
          rwa [Nat.add_sub_of_le hdpLe] at this
        clear hc; simp only [hle', ↓reduceIte] at hQ
        c0_hstraight; c0_hcall hUTF
        refine ⟨wbs, bytes rom (encodeRom r).data.toList ⋆
          array64 outTn [t0, t1, len.toBitVec] ⋆ R, by fperm hm1T,
          by rw [hdpBv, hlenBv]; exact hle', hfitW, ?_⟩
        rw [hdpBv, hlenBv]
        cases hok : utf8ValidSlice (toBA wbs) dp len.toNat
        · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
          c0_hsplit_nobound
          · clear hc; c0_hstraight
            exact hQ t0 t1 len.toBitVec m1 (by sep_frame hm1T using [imp_array_i64])
          · exact absurd rfl hc
        · simp only [hok, ↓reduceIte] at hQ ⊢
          c0_hsplit_nobound
          · exact absurd hc (by decide)
          · clear hc
            refine wp_store_triple_u64 hm1T fun m3 hm3 => ?_
            dsimp only [Arg.val] at hm3; c0_hstraight
            have htk5 : (tapeKindStr : UInt64).toBitVec = 5 := rfl
            have hdpLen64 : (BitVec.ofNat 64 dp).toNat + len.toBitVec.toNat < 2 ^ 64 := by
              rw [hdpBv, hlenBv]
              exact Nat.lt_of_le_of_lt hle' (Nat.lt_trans hfitW (by decide))
            rw [htk5, u64_ofNat_toBitVec (Nat.lt_trans hdp60 (by decide))] at hQ
            rw [bv64_add_bv_eq (BitVec.ofNat 64 dp) len.toBitVec hdpLen64, hdpBv, hlenBv]
            exact hQ m3 (by sep_frame hm3 using [imp_array_i64])

private theorem eval_leaf_datavar_ok {Γ : Env} {Q : Post [i64]} {X : XPost}
    {r : BareRom} {wbs : List UInt8} {nd : RomNode}
    {rom wire pos wireLen outTn : Val i64} {t0 t1 t2 : BitVec 64}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hRU : Γ.Has "bare_read_uint" readUintSpec)
    (hm : (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
      array (t := i64) outTn [t0, t1, t2] ⋆ R) mem)
    (hmS : (bytes wire wbs ⋆ array (t := i64) (outTn + 16) [t2] ⋆
      (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) outTn [t0, t1] ⋆ R)) mem)
    (hwLen : wireLen.toNat = wbs.length) (hfitW : wbs.length < 2 ^ 60) (hopc : nd.opc = opDataVar)
    (hQ : match vmEvalLeaf r nd (toBA wbs) pos.toNat with
      | some (ep, tn) => ∀ m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [tn.kind.toBitVec, tn.a.toBitVec, tn.b.toBitVec] ⋆ R) m' →
          Q (BitVec.ofNat 64 ep, ()) m'
      | none => ∀ t0' t1' t2' m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [t0', t1', t2'] ⋆ R) m' → Q (0xFFFFFFFFFFFFFFFF#64, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_read_uint"
      (Arg.var wire, Arg.var pos, Arg.var wireLen, Arg.var (outTn + 16), ()) fun p =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p.fst, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
        fun p_1 =>
      .jnz (Arg.var p_1.fst) (.ret (Arg.var p.fst, ()))
        (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.imm 8, ())) fun p_2 =>
         .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_2.fst, ())) fun p_3 =>
         .load i64 (Arg.var p_3.fst) fun ld =>
         .let_ (Op.mk (.sub i64) (Arg.var wireLen, Arg.var p.fst, ())) fun p_4 =>
         .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ld, Arg.var p_4.fst, ())) fun p_5 =>
         .jnz (Arg.var p_5.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
           (.let_ (Op.mk (.mul i64) (Arg.imm 0, Arg.imm 8, ())) fun p_6 =>
            .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_6.fst, ())) fun p_7 =>
            .store (t := i64) (Arg.imm 6) (Arg.var p_7.fst)
              (.let_ (Op.mk (.mul i64) (Arg.imm 1, Arg.imm 8, ())) fun p_8 =>
               .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_8.fst, ())) fun p_9 =>
               .store (t := i64) (Arg.var p.fst) (Arg.var p_9.fst)
                 (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.imm 8, ())) fun p_10 =>
                  .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_10.fst, ())) fun p_11 =>
                  .store (t := i64) (Arg.var ld) (Arg.var p_11.fst)
                    (.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.var ld, ())) fun p =>
                     .ret (Arg.var p.fst, ()))))))) mem := by
  rw [vmEvalLeaf_datavar r nd wbs pos.toNat hopc] at hQ
  refine call_read_uint hRU hmS hwLen hfitW ?_
  cases hd : decodeUintAt (toBA wbs) pos.toNat with
  | none =>
    dsimp only; rw [hd] at hQ; c0_hsplit_nobound
    · clear hc; c0_hstraight; exact hQ t0 t1 t2 mem hm
    · exact (hc trivial).elim
  | some pr =>
    rcases pr with ⟨len, dp⟩; rw [hd] at hQ; intro m1 hm1
    obtain ⟨_, hdpLe, _⟩ := encodeUint_of_decodeUintAt hd; rw [toBA_size] at hdpLe
    have hdp60 : dp < 2 ^ 60 := Nat.lt_of_le_of_lt hdpLe hfitW
    have hne : BitVec.ofNat 64 dp ≠ 0xFFFFFFFFFFFFFFFF#64 := bv64_ofNat_ne_max hdp60
    c0_hsplit_nobound
    · exact absurd hc hne
    · clear hc
      have hm1T := array64_triple_rejoin hm1
      c0_hstraight
      refine wp_load_u64 outTn 2 (xs := [t0, t1, len.toBitVec])
        (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))) hm1T rfl ?_
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      have hdpBv : (BitVec.ofNat 64 dp).toNat = dp := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hdp60 (by decide))]
      have hdpBvLe : (BitVec.ofNat 64 dp).toNat ≤ wbs.length := by rw [hdpBv]; exact hdpLe
      have hlenBv : len.toBitVec.toNat = len.toNat := rfl
      c0_hsplit_nobound
      · change (2 ^ 64 - (BitVec.ofNat 64 dp).toNat + wireLen.toNat) % 2 ^ 64 < len.toNat at hc
        rw [← BitVec.toNat_sub, bv64_sub_toNat_of wireLen hwLen _ hdpBvLe, hdpBv] at hc
        have hgt' : ¬ (dp + len.toNat ≤ wbs.length) := fun h =>
          Nat.not_lt_of_ge (Nat.le_sub_of_add_le' h) hc
        clear hc; c0_hstraight
        simp only [hgt', ↓reduceIte] at hQ
        exact hQ t0 t1 len.toBitVec m1 (by sep_frame hm1T using [imp_array_i64])
      · change ¬ ((2 ^ 64 - (BitVec.ofNat 64 dp).toNat + wireLen.toNat) % 2 ^ 64 < len.toNat) at hc
        rw [← BitVec.toNat_sub, bv64_sub_toNat_of wireLen hwLen _ hdpBvLe, hdpBv] at hc
        have hle' : dp + len.toNat ≤ wbs.length := by
          have := Nat.add_le_add_left (Nat.le_of_not_lt hc) dp
          rwa [Nat.add_sub_of_le hdpLe] at this
        clear hc; simp only [hle', ↓reduceIte] at hQ
        refine wp_store_triple_u64 hm1T fun m3 hm3 => ?_
        dsimp only [Arg.val] at hm3; c0_hstraight
        have htk6 : (tapeKindDataVar : UInt64).toBitVec = 6 := rfl
        have hdpLen64 : (BitVec.ofNat 64 dp).toNat + len.toBitVec.toNat < 2 ^ 64 := by
          rw [hdpBv, hlenBv]
          exact Nat.lt_of_le_of_lt hle' (Nat.lt_trans hfitW (by decide))
        rw [htk6, u64_ofNat_toBitVec (Nat.lt_trans hdp60 (by decide))] at hQ
        rw [bv64_add_bv_eq (BitVec.ofNat 64 dp) len.toBitVec hdpLen64, hdpBv, hlenBv]
        exact hQ m3 (by sep_frame hm3 using [imp_array_i64])

private theorem eval_leaf_uint_ok {Γ : Env} {Q : Post [i64]} {X : XPost}
    {r : BareRom} {wbs : List UInt8} {nd : RomNode}
    {rom wire pos wireLen outTn : Val i64} {t0 t1 t2 : BitVec 64}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hRU : Γ.Has "bare_read_uint" readUintSpec)
    (hm : (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
      array (t := i64) outTn [t0, t1, t2] ⋆ R) mem)
    (hmS : (bytes wire wbs ⋆ array (t := i64) (outTn + 16) [t2] ⋆
      (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) outTn [t0, t1] ⋆ R)) mem)
    (hwLen : wireLen.toNat = wbs.length) (hfitW : wbs.length < 2 ^ 60) (hopc : nd.opc = opUint)
    (hQ : match vmEvalLeaf r nd (toBA wbs) pos.toNat with
      | some (ep, tn) => ∀ m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [tn.kind.toBitVec, tn.a.toBitVec, tn.b.toBitVec] ⋆ R) m' →
          Q (BitVec.ofNat 64 ep, ()) m'
      | none => ∀ t0' t1' t2' m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [t0', t1', t2'] ⋆ R) m' → Q (0xFFFFFFFFFFFFFFFF#64, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_read_uint"
      (Arg.var wire, Arg.var pos, Arg.var wireLen, Arg.var (outTn + 16), ()) fun p =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p.fst, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
        fun p_1 =>
      .jnz (Arg.var p_1.fst) (.ret (Arg.var p.fst, ()))
        (.let_ (Op.mk (.mul i64) (Arg.imm 0, Arg.imm 8, ())) fun p_2 =>
         .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_2.fst, ())) fun p_3 =>
         .store (t := i64) (Arg.imm 0) (Arg.var p_3.fst)
           (.let_ (Op.mk (.mul i64) (Arg.imm 1, Arg.imm 8, ())) fun p_4 =>
            .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_4.fst, ())) fun p_5 =>
            .store (t := i64) (Arg.imm 0) (Arg.var p_5.fst)
              (.ret (Arg.var p.fst, ()))))) mem := by
  rw [vmEvalLeaf_uint r nd wbs pos.toNat hopc] at hQ
  refine call_read_uint hRU hmS hwLen hfitW ?_
  cases hd : decodeUintAt (toBA wbs) pos.toNat with
  | none =>
    dsimp only; rw [hd] at hQ; c0_hsplit_nobound
    · clear hc; c0_hstraight; exact hQ t0 t1 t2 mem hm
    · exact (hc trivial).elim
  | some pr =>
    rcases pr with ⟨v, ep⟩; rw [hd] at hQ; intro m1 hm1
    obtain ⟨_, hepLe, _⟩ := encodeUint_of_decodeUintAt hd; rw [toBA_size] at hepLe
    have hne : BitVec.ofNat 64 ep ≠ 0xFFFFFFFFFFFFFFFF#64 :=
      bv64_ofNat_ne_max (Nat.lt_of_le_of_lt hepLe hfitW)
    c0_hsplit_nobound
    · exact absurd hc hne
    · clear hc
      have hm1T := array64_triple_rejoin hm1
      c0_hstraight
      refine wp_store_u64 outTn 0 (xs := [t0, t1, v.toBitVec]) (Nat.zero_lt_succ 2) hm1T rfl
        fun m2 hm2 => ?_
      dsimp only [Arg.val, List.set] at hm2; c0_hstraight
      refine wp_store_u64 outTn 1 (xs := [0, t1, v.toBitVec])
        (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hm2 rfl fun m3 hm3 => ?_
      dsimp only [Arg.val, List.set] at hm3; c0_hstraight
      have htk0 : (tapeKindUint : UInt64).toBitVec = 0 := rfl
      have ha0 : (0 : UInt64).toBitVec = 0 := rfl
      dsimp only at hQ; rw [htk0, ha0] at hQ
      exact hQ m3 (by sep_frame hm3 using [imp_array_i64])

private theorem eval_leaf_int_ok {Γ : Env} {Q : Post [i64]} {X : XPost}
    {r : BareRom} {wbs : List UInt8} {nd : RomNode}
    {rom wire pos wireLen outTn : Val i64} {t0 t1 t2 : BitVec 64}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hRU : Γ.Has "bare_read_uint" readUintSpec)
    (hZD : Γ.Has "bare_zigzag_dec" zigzagDecSpec)
    (hm : (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
      array (t := i64) outTn [t0, t1, t2] ⋆ R) mem)
    (hmS : (bytes wire wbs ⋆ array (t := i64) (outTn + 16) [t2] ⋆
      (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) outTn [t0, t1] ⋆ R)) mem)
    (hwLen : wireLen.toNat = wbs.length) (hfitW : wbs.length < 2 ^ 60) (hopc : nd.opc = opInt)
    (hQ : match vmEvalLeaf r nd (toBA wbs) pos.toNat with
      | some (ep, tn) => ∀ m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [tn.kind.toBitVec, tn.a.toBitVec, tn.b.toBitVec] ⋆ R) m' →
          Q (BitVec.ofNat 64 ep, ()) m'
      | none => ∀ t0' t1' t2' m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [t0', t1', t2'] ⋆ R) m' → Q (0xFFFFFFFFFFFFFFFF#64, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_read_uint"
      (Arg.var wire, Arg.var pos, Arg.var wireLen, Arg.var (outTn + 16), ()) fun p =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p.fst, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
        fun p_1 =>
      .jnz (Arg.var p_1.fst) (.ret (Arg.var p.fst, ()))
        (.let_ (Op.mk (.mul i64) (Arg.imm 0, Arg.imm 8, ())) fun p_2 =>
         .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_2.fst, ())) fun p_3 =>
         .store (t := i64) (Arg.imm 1) (Arg.var p_3.fst)
           (.let_ (Op.mk (.mul i64) (Arg.imm 1, Arg.imm 8, ())) fun p_4 =>
            .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_4.fst, ())) fun p_5 =>
            .store (t := i64) (Arg.imm 0) (Arg.var p_5.fst)
              (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.imm 8, ())) fun p_6 =>
               .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_6.fst, ())) fun p_7 =>
               .load i64 (Arg.var p_7.fst) fun ld =>
               .call (as := [i64]) (bs := [i64]) "bare_zigzag_dec" (Arg.var ld, ()) fun p_8 =>
               .let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.imm 8, ())) fun p_9 =>
               .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_9.fst, ())) fun p_10 =>
               .store (t := i64) (Arg.var p_8.fst) (Arg.var p_10.fst)
                 (.ret (Arg.var p.fst, ())))))) mem := by
  rw [vmEvalLeaf_int r nd wbs pos.toNat hopc] at hQ
  refine call_read_uint hRU hmS hwLen hfitW ?_
  cases hd : decodeUintAt (toBA wbs) pos.toNat with
  | none =>
    dsimp only; rw [hd] at hQ; c0_hsplit_nobound
    · clear hc; c0_hstraight; exact hQ t0 t1 t2 mem hm
    · exact (hc trivial).elim
  | some pr =>
    rcases pr with ⟨u, ep⟩; rw [hd] at hQ; intro m1 hm1
    obtain ⟨_, hepLe, _⟩ := encodeUint_of_decodeUintAt hd; rw [toBA_size] at hepLe
    have hne : BitVec.ofNat 64 ep ≠ 0xFFFFFFFFFFFFFFFF#64 :=
      bv64_ofNat_ne_max (Nat.lt_of_le_of_lt hepLe hfitW)
    c0_hsplit_nobound
    · exact absurd hc hne
    · clear hc
      have hm1T := array64_triple_rejoin hm1
      c0_hstraight
      refine wp_store_u64 outTn 0 (xs := [t0, t1, u.toBitVec]) (Nat.zero_lt_succ 2) hm1T rfl
        fun m2 hm2 => ?_
      dsimp only [Arg.val, List.set] at hm2; c0_hstraight
      refine wp_store_u64 outTn 1 (xs := [1, t1, u.toBitVec])
        (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hm2 rfl fun m3 hm3 => ?_
      dsimp only [Arg.val, List.set] at hm3; c0_hstraight
      refine wp_load_u64 outTn 2 (xs := [1, 0, u.toBitVec])
        (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))) hm3 rfl ?_
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      c0_hcall hZD; dsimp only [zigzagDecSpec]; rw [u64_ofBitVec_id u]; c0_hstraight
      refine wp_store_u64 outTn 2 (xs := [1, 0, u.toBitVec])
        (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))) hm3 rfl fun m4 hm4 => ?_
      dsimp only [Arg.val, List.set] at hm4; c0_hstraight
      have htk1 : (tapeKindInt : UInt64).toBitVec = 1 := rfl
      have ha0 : (0 : UInt64).toBitVec = 0 := rfl
      dsimp only at hQ; rw [htk1, ha0] at hQ
      exact hQ m4 (by sep_frame hm4 using [imp_array_i64])

private theorem eval_leaf_enum_ok {Γ : Env} {Q : Post [i64]} {X : XPost}
    {r : BareRom} {wbs : List UInt8} {nd : RomNode}
    {rom tid wire pos wireLen tb off outTn : Val i64} {t0 t1 t2 : BitVec 64}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec)
    (hRU : Γ.Has "bare_read_uint" readUintSpec)
    (hENUM : Γ.Has "bare_enum_has_tag" enumHasTagSpec)
    (hm : (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
      array (t := i64) outTn [t0, t1, t2] ⋆ R) mem)
    (hmS : (bytes wire wbs ⋆ array (t := i64) (outTn + 16) [t2] ⋆
      (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) outTn [t0, t1] ⋆ R)) mem)
    (hwf : r.Wf) (hfitR : (encodeRom r).size < 2 ^ 60)
    (hwLen : wireLen.toNat = wbs.length) (hfitW : wbs.length < 2 ^ 60)
    (htid : tid.toNat < r.nodes.size) (hndEq : r.nodes[tid.toNat]'htid = nd)
    (h16bd : 24 + 16 * tid.toNat + 16 ≤ (encodeRom r).data.toList.length)
    (hopc : nd.opc = opEnum) (htbEq : tb.toNat = 24 + 16 * r.nodes.size)
    (hoffNat : off.toNat = 24 + 16 * tid.toNat)
    (hQ : match vmEvalLeaf r nd (toBA wbs) pos.toNat with
      | some (ep, tn) => ∀ m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [tn.kind.toBitVec, tn.a.toBitVec, tn.b.toBitVec] ⋆ R) m' →
          Q (BitVec.ofNat 64 ep, ()) m'
      | none => ∀ t0' t1' t2' m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [t0', t1', t2'] ⋆ R) m' → Q (0xFFFFFFFFFFFFFFFF#64, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_read_uint"
      (Arg.var wire, Arg.var pos, Arg.var wireLen, Arg.var (outTn + 16), ()) fun p =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p.fst, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
        fun p_1 =>
      .jnz (Arg.var p_1.fst) (.ret (Arg.var p.fst, ()))
        (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.imm 8, ())) fun p_2 =>
         .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_2.fst, ())) fun p_3 =>
         .load i64 (Arg.var p_3.fst) fun ld =>
         .let_ (Op.mk (.add i64) (Arg.var off, Arg.imm 4, ())) fun p_4 =>
         .call (as := [i64, i64]) (bs := [i64]) "bare_rd_u32" (Arg.var rom, Arg.var p_4.fst, ())
           fun p_5 =>
         .let_ (Op.mk (.add i64) (Arg.var off, Arg.imm 8, ())) fun p_6 =>
         .call (as := [i64, i64]) (bs := [i64]) "bare_rd_u64" (Arg.var rom, Arg.var p_6.fst, ())
           fun p_7 =>
         .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bare_enum_has_tag"
           (Arg.var rom, Arg.var tb, Arg.var p_5.fst, Arg.var p_7.fst, Arg.var ld, ())
           fun p_8 =>
         .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p_8.fst, Arg.imm 0, ())) fun p_9 =>
         .jnz (Arg.var p_9.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
           (.let_ (Op.mk (.mul i64) (Arg.imm 0, Arg.imm 8, ())) fun p_10 =>
            .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_10.fst, ())) fun p_11 =>
            .store (t := i64) (Arg.imm 8) (Arg.var p_11.fst)
              (.let_ (Op.mk (.mul i64) (Arg.imm 1, Arg.imm 8, ())) fun p_12 =>
               .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_12.fst, ())) fun p_13 =>
               .store (t := i64) (Arg.imm 0) (Arg.var p_13.fst)
                 (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.imm 8, ())) fun p_14 =>
                  .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_14.fst, ())) fun p_15 =>
                  .store (t := i64) (Arg.var ld) (Arg.var p_15.fst)
                    (.ret (Arg.var p.fst, ()))))))) mem := by
  have hfitRL : (encodeRom r).data.toList.length < 2 ^ 60 := hfitR
  rw [vmEvalLeaf_enum r nd wbs pos.toNat hopc] at hQ
  have htagBd := romWf_enum_tags_bd hwf htid hndEq hopc
  refine call_read_uint hRU hmS hwLen hfitW ?_
  cases hd : decodeUintAt (toBA wbs) pos.toNat with
  | none =>
    dsimp only; rw [hd] at hQ; c0_hsplit_nobound
    · clear hc; c0_hstraight; exact hQ t0 t1 t2 mem hm
    · exact (hc trivial).elim
  | some pr =>
    rcases pr with ⟨tag, ep⟩; rw [hd] at hQ; intro m1 hm1
    obtain ⟨_, hepLe, _⟩ := encodeUint_of_decodeUintAt hd; rw [toBA_size] at hepLe
    have hne : BitVec.ofNat 64 ep ≠ 0xFFFFFFFFFFFFFFFF#64 :=
      bv64_ofNat_ne_max (Nat.lt_of_le_of_lt hepLe hfitW)
    c0_hsplit_nobound
    · exact absurd hc hne
    · clear hc
      have hm1T := array64_triple_rejoin hm1
      have hm1R : (bytes rom (encodeRom r).data.toList ⋆
          (bytes wire wbs ⋆ array64 outTn [t0, t1, tag.toBitVec] ⋆ R)) m1 := by fperm hm1T
      c0_hstraight
      refine wp_load_u64 outTn 2 (xs := [t0, t1, tag.toBitVec])
        (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))) hm1T rfl ?_
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      have hoff64 : off.toNat + 16 < 2 ^ 64 :=
        hoffNat ▸ Nat.lt_of_le_of_lt h16bd (Nat.lt_trans hfitRL (by decide))
      have ha4 : (off + 4).toNat = 24 + 16 * tid.toNat + 4 :=
        (bv64_add_nat_toNat off 4 (Nat.lt_trans (Nat.add_lt_add_left (by decide) _) hoff64)).trans
          (congrArg (· + 4) hoffNat)
      c0_hstraight
      refine call_rd_u32 hRD32 hm1R (n := 24 + 16 * tid.toNat + 4) ha4
        (Nat.le_trans (Nat.add_le_add_left (by decide : 4 + 4 ≤ 16) _) h16bd) hfitRL
        (by have h := encodeRom_node_a r htid; rw [← toBA_encodeRom, hndEq] at h; exact h) ?_
      have ha8 : (off + 8).toNat = 24 + 16 * tid.toNat + 8 :=
        (bv64_add_nat_toNat off 8 (Nat.lt_trans (Nat.add_lt_add_left (by decide) _) hoff64)).trans
          (congrArg (· + 8) hoffNat)
      c0_hstraight
      refine call_rd_u64 hRD64 hm1R (n := 24 + 16 * tid.toNat + 8) ha8 h16bd hfitRL
        (by have h := encodeRom_node_b r htid; rw [← toBA_encodeRom, hndEq] at h; exact h) ?_
      have haBv : (BitVec.ofNat 64 nd.a.toNat).toNat = nd.a.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans nd.a.toNat_lt (by decide))]
      have hbBv : nd.b.toBitVec.toNat = nd.b.toNat := rfl
      c0_hcall hENUM
      refine ⟨r, _, hm1R, hfitR, htbEq, by rw [haBv, hbBv]; exact htagBd, ?_⟩
      rw [haBv, hbBv, u64_ofBitVec_id tag]
      cases hok : romEnumSearch r.tags nd.a.toNat tag 0 nd.b.toNat
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
        c0_hsplit_nobound
        · clear hc; c0_hstraight
          exact hQ t0 t1 tag.toBitVec m1 (by sep_frame hm1T using [imp_array_i64])
        · exact absurd rfl hc
      · simp only [hok, ↓reduceIte] at hQ ⊢
        c0_hsplit_nobound
        · exact absurd hc (by decide)
        · clear hc
          refine wp_store_triple_u64 hm1T fun m3 hm3 => ?_
          dsimp only [Arg.val] at hm3; c0_hstraight
          have htk8 : (tapeKindEnum : UInt64).toBitVec = 8 := rfl
          have ha0 : (0 : UInt64).toBitVec = 0 := rfl
          rw [htk8, ha0] at hQ
          exact hQ m3 (by sep_frame hm3 using [imp_array_i64])

public theorem bare_eval_leaf_wp (Γ : Env)
    (hRD16 : Γ.Has "bare_rd_u16" rdU16Spec)
    (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec)
    (hRU : Γ.Has "bare_read_uint" readUintSpec)
    (hZD : Γ.Has "bare_zigzag_dec" zigzagDecSpec)
    (hUTF : Γ.Has "bare_utf8_valid" utf8ValidSpec)
    (hENUM : Γ.Has "bare_enum_has_tag" enumHasTagSpec) :
    ∀ xs m Q X, evalLeafSpec xs m Q X → Func.wp Γ bare_eval_leaf_body xs m Q X := by
  rintro ⟨rom, tid, wire, pos, wireLen, outTn, ⟨⟩⟩ mem Q X
    ⟨r, wbs, t0, t1, t2, R, hm, hwf, hfitR, hwLen, hposLe, hfitW, htid, hQ⟩
  have hlenR := encodeRom_toList_length r
  have h16bd : 24 + 16 * tid.toNat + 16 ≤ (encodeRom r).data.toList.length := by
    rw [hlenR]
    exact Nat.le_trans (Nat.le_trans
      (show 24 + 16 * tid.toNat + 16 ≤ 24 + 16 * r.nodes.size by
        rw [Nat.add_assoc, ← Nat.mul_succ]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 16 htid) 24)
      (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have h4bd : 4 + 4 ≤ (encodeRom r).data.toList.length := by
    rw [hlenR]
    exact Nat.le_trans (by decide : 8 ≤ 24)
      (Nat.le_trans (Nat.le_add_right 24 _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  clear hlenR
  have hfitRL : (encodeRom r).data.toList.length < 2 ^ 60 := hfitR
  have h64R : (encodeRom r).data.toList.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_trans hfitRL (by decide))
  have h64W : wbs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hfitW (by decide))
  have hN32 : r.nodes.size < 2 ^ 32 := (romWf_sizes_lt r hwf).2.1
  have hmR : (bytes rom (encodeRom r).data.toList ⋆
      (bytes wire wbs ⋆ array (t := i64) outTn [t0, t1, t2] ⋆ R)) mem := by fperm hm
  have hmW : (bytes wire wbs ⋆
      (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) outTn [t0, t1, t2] ⋆ R)) mem := by
    fperm hm
  have hmT : (array64 outTn [t0, t1, t2] ⋆
      (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆ R)) mem := by
    sep_frame hm using [imp_array64]
  have hmS : (bytes wire wbs ⋆ array (t := i64) (outTn + 16) [t2] ⋆
      (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) outTn [t0, t1] ⋆ R)) mem := by
    have hm' := hm; rw [array_triple_split] at hm'; fperm hm'
  unfold Func.wp bare_eval_leaf_body
  c0_hstraight
  refine call_rd_u32 hRD32 hmR (n := 4) rfl h4bd hfitRL
    (by rw [toBA_encodeRom]; exact encodeRom_header_nTypes r) ?_
  have hntBv : (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat).toNat = r.nodes.size := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hN32, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hN32 (by decide))]
  have htbEq : (24 + (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat))).toNat =
      24 + 16 * r.nodes.size := by
    have h16N : 16 * r.nodes.size < 2 ^ 36 := Nat.mul_lt_mul_of_pos_left hN32 (by decide)
    have hsh : (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat)).toNat =
        16 * r.nodes.size := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 from rfl, hntBv,
        Nat.mul_comm, Nat.mod_eq_of_lt (Nat.lt_trans h16N (by decide))]
    rw [BitVec.toNat_add, show (24 : BitVec 64).toNat = 24 from rfl, hsh,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left h16N 24) (by decide))]
  have htid32 : tid.toNat < 2 ^ 32 := Nat.lt_trans htid hN32
  have hnoEq : (24 + (tid <<< (4 : Nat))).toNat = 24 + 16 * tid.toNat :=
    rom_node_off_toNat htid32
  c0_hstraight
  refine wp_load_u8 rom (24 + 16 * tid.toNat) (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
      (by decide)) h16bd) h64R hmR
    (by dsimp only [Arg.val]; exact rom_node_addr rom tid htid32) ?_
  rw [encodeRom_node_opc r htid]
  generalize hndEq : r.nodes[tid.toNat]'htid = nd
  rw [hndEq] at hQ
  c0_hsplit_nobound
  next =>
    have hopc := u8_eq_of_toNat (b := opUint) ((bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp hc)
    clear hc; c0_hstraight; exact eval_leaf_uint_ok hRU hm hmS hwLen hfitW hopc hQ
  have hn0 := hc; clear hc; c0_hsplit_nobound
  next =>
    have hopc := u8_eq_of_toNat (b := opInt) ((bv64_eq_iff_u8_toNat (k := 1) (by decide)).mp hc)
    clear hc; c0_hstraight; exact eval_leaf_int_ok hRU hZD hm hmS hwLen hfitW hopc hQ
  have hn1 := hc; clear hc; c0_hsplit_nobound
  next =>
    have hopc := u8_eq_of_toNat (b := opFixed)
      ((bv64_eq_iff_u8_toNat (k := 2) (by decide)).mp hc)
    clear hc; rw [vmEvalLeaf_fixed r nd wbs pos.toNat hopc] at hQ
    c0_hstraight
    refine wp_load_u8 rom (24 + 16 * tid.toNat + 1)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 16) _) h16bd) h64R hmR
      (by dsimp only [Arg.val]; exact rom_node_field_addr rom tid htid32 (by decide)) ?_
    rw [encodeRom_node_flags r htid, hndEq]; c0_hstraight
    refine call_rd_u64 hRD64 hmR (n := 24 + 16 * tid.toNat + 8)
      (rom_node_off_add_toNat htid32 (by decide)) h16bd hfitRL
      (by have h := encodeRom_node_b r htid; rw [← toBA_encodeRom, hndEq] at h; exact h) ?_
    c0_hsplit_nobound
    · change (2 ^ 64 - pos.toNat + wireLen.toNat) % 2 ^ 64 < nd.b.toNat at hc
      rw [← BitVec.toNat_sub, bv64_sub_toNat_of wireLen hwLen pos hposLe] at hc
      have hgt' : ¬ (pos.toNat + nd.b.toNat ≤ wbs.length) := fun h =>
        Nat.not_lt_of_ge (Nat.le_sub_of_add_le' h) hc
      clear hc; c0_hstraight; simp only [hgt', ↓reduceIte] at hQ; exact hQ t0 t1 t2 mem hm
    · change ¬ ((2 ^ 64 - pos.toNat + wireLen.toNat) % 2 ^ 64 < nd.b.toNat) at hc
      rw [← BitVec.toNat_sub, bv64_sub_toNat_of wireLen hwLen pos hposLe] at hc
      have hle' : pos.toNat + nd.b.toNat ≤ wbs.length := by
        have := Nat.add_le_add_left (Nat.le_of_not_lt hc) pos.toNat
        rwa [Nat.add_sub_of_le hposLe] at this
      clear hc; simp only [hle', ↓reduceIte] at hQ; c0_hsplit_nobound
      · have hfl := u8_eq_of_toNat (b := fixedFlagData)
          ((bv64_eq_iff_u8_toNat (k := 3) (by decide)).mp hc)
        clear hc; simp only [hfl, beq_self_eq_true, ↓reduceIte] at hQ
        refine wp_store_triple_u64 hmT fun m3 hm3 => ?_
        dsimp only [Arg.val] at hm3; c0_hstraight
        rw [bv64_add_bv_eq pos nd.b.toBitVec
          (Nat.lt_of_le_of_lt hle' (Nat.lt_trans hfitW (by decide)))]
        have huPos : (UInt64.ofNat pos.toNat).toBitVec = pos := u64_ofNat_of_toNat pos
        have htk7 : (tapeKindDataFixed : UInt64).toBitVec = 7 := rfl
        rw [huPos, htk7] at hQ; exact hQ m3 (by sep_frame hm3 using [imp_array_i64])
      · have hflNe : nd.flags ≠ fixedFlagData := fun h =>
          hc ((bv64_eq_iff_u8_toNat (k := 3) (by decide)).mpr (by rw [h]; rfl))
        clear hc; simp only [beq_false_of_ne hflNe, Bool.false_eq_true, ↓reduceIte] at hQ
        c0_hstraight
        exact eval_leaf_fixed_scalar_ok hRD16 hRD32 hRD64 hmW hmT hfitW hle'
          (romWf_fixed_scalar_blen hwf htid hndEq hopc hflNe) hQ
  have hn2 := hc; clear hc; c0_hsplit_nobound
  next =>
    have hopc := u8_eq_of_toNat (b := opBool)
      ((bv64_eq_iff_u8_toNat (k := 3) (by decide)).mp hc)
    clear hc; rw [vmEvalLeaf_bool r nd wbs pos.toNat hopc] at hQ
    c0_hsplit_nobound
    · have hge' : ¬ (pos.toNat < wbs.length) := Nat.not_lt_of_ge (hwLen ▸ hc)
      clear hc; c0_hstraight; simp only [hge', ↓reduceDIte] at hQ; exact hQ t0 t1 t2 mem hm
    · have hlt' : pos.toNat < wbs.length := Nat.lt_of_not_le (hwLen ▸ hc)
      clear hc; simp only [hlt', ↓reduceDIte] at hQ; c0_hstraight
      refine wp_load_u8 wire pos.toNat hlt' h64W hmW
        (by dsimp only [Arg.val]; congr 1; exact (bv64_ofNat_toNat pos).symm) ?_
      have hbvNat := zext8_ofNat_toNat (wbs[pos.toNat]'hlt')
      c0_hsplit_nobound
      · rw [Nat.mod_eq_of_lt (wbs[pos.toNat]'hlt').toNat_lt,
          Nat.mod_eq_of_lt (Nat.lt_trans (wbs[pos.toNat]'hlt').toNat_lt (by decide))] at hc
        have hne0 : (wbs[pos.toNat]'hlt' == 0) = false := beq_false_of_ne fun h =>
          Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hc) (congrArg UInt8.toNat h)
        have hne1 : (wbs[pos.toNat]'hlt' == 1) = false := beq_false_of_ne fun h =>
          Nat.ne_of_gt hc (congrArg UInt8.toNat h)
        clear hc; c0_hstraight
        simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ t0 t1 t2 mem hm
      · rw [Nat.mod_eq_of_lt (wbs[pos.toNat]'hlt').toNat_lt,
          Nat.mod_eq_of_lt (Nat.lt_trans (wbs[pos.toNat]'hlt').toNat_lt (by decide))] at hc
        have hle1' : (wbs[pos.toNat]'hlt').toNat ≤ 1 := Nat.le_of_not_lt hc; clear hc
        refine wp_store_triple_u64 hmT fun m3 hm3 => ?_
        dsimp only [Arg.val] at hm3; c0_hstraight
        change Q (pos + BitVec.ofNat 64 1, ()) m3
        rw [bv64_add_nat_eq pos 1 (Nat.lt_of_le_of_lt hlt' (Nat.lt_trans hfitW (by decide)))]
        have htk3 : (tapeKindBool : UInt64).toBitVec = 3 := rfl
        have ha0 : (0 : UInt64).toBitVec = 0 := rfl
        have ha1 : (1 : UInt64).toBitVec = 1 := rfl
        by_cases hb0 : (wbs[pos.toNat]'hlt').toNat = 0
        · have he0 : wbs[pos.toNat]'hlt' = 0 := UInt8.toNat.inj hb0
          have hv0 : BitVec.setWidth 64 (BitVec.ofNat 8 (wbs[pos.toNat]'hlt').toNat) = 0 :=
            BitVec.eq_of_toNat_eq (by rw [hbvNat, hb0]; rfl)
          simp only [he0, beq_self_eq_true, ↓reduceIte] at hQ
          rw [htk3, ha0] at hQ; rw [hv0] at hm3
          exact hQ m3 (by sep_frame hm3 using [imp_array_i64])
        · have hb1 : (wbs[pos.toNat]'hlt').toNat = 1 :=
            Nat.le_antisymm hle1' (Nat.pos_of_ne_zero hb0)
          have he1 : wbs[pos.toNat]'hlt' = 1 := UInt8.toNat.inj hb1
          have hv1 : BitVec.setWidth 64 (BitVec.ofNat 8 (wbs[pos.toNat]'hlt').toNat) = 1 :=
            BitVec.eq_of_toNat_eq (by rw [hbvNat, hb1]; rfl)
          simp only [he1, show ((1 : UInt8) == 0) = false by decide, beq_self_eq_true,
            Bool.false_eq_true, ↓reduceIte] at hQ
          rw [htk3, ha0, ha1] at hQ; rw [hv1] at hm3
          exact hQ m3 (by sep_frame hm3 using [imp_array_i64])
  have hn3 := hc; clear hc; c0_hsplit_nobound
  next =>
    have hopc := u8_eq_of_toNat (b := opVoid)
      ((bv64_eq_iff_u8_toNat (k := 4) (by decide)).mp hc)
    clear hc; rw [vmEvalLeaf_void r nd wbs pos.toNat hposLe hopc] at hQ
    refine wp_store_triple_u64 hmT fun m3 hm3 => ?_
    dsimp only [Arg.val] at hm3; c0_hstraight
    have htk4 : (tapeKindVoid : UInt64).toBitVec = 4 := rfl
    have ha0 : (0 : UInt64).toBitVec = 0 := rfl
    dsimp only at hQ; rw [htk4, ha0, bv64_ofNat_toNat pos] at hQ
    exact hQ m3 (by sep_frame hm3 using [imp_array_i64])
  have hn4 := hc; clear hc; c0_hsplit_nobound
  next =>
    have hopc := u8_eq_of_toNat (b := opStr) ((bv64_eq_iff_u8_toNat (k := 5) (by decide)).mp hc)
    clear hc; c0_hstraight; exact eval_leaf_str_ok hRU hUTF hm hmS hwLen hfitW hopc hQ
  have hn5 := hc; clear hc; c0_hsplit_nobound
  next =>
    have hopc := u8_eq_of_toNat (b := opDataVar)
      ((bv64_eq_iff_u8_toNat (k := 6) (by decide)).mp hc)
    clear hc; c0_hstraight; exact eval_leaf_datavar_ok hRU hm hmS hwLen hfitW hopc hQ
  have hn6 := hc; clear hc; c0_hsplit_nobound
  next =>
    have hopc := u8_eq_of_toNat (b := opEnum) ((bv64_eq_iff_u8_toNat (k := 7) (by decide)).mp hc)
    clear hc; c0_hstraight
    exact eval_leaf_enum_ok hRD32 hRD64 hRU hENUM hm hmS hwf hfitR hwLen hfitW
      htid hndEq h16bd hopc htbEq hnoEq hQ
  have hn7 := hc; clear hc; c0_hstraight
  rw [eval_leaf_nonleaf_none hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7] at hQ
  exact hQ t0 t1 t2 mem hm

/-! ## 4. Tape Encoder Helper Lemmas & `bare_encode_tape_wp` (`<= std3`) -/

private theorem decodeTapeNodesAt_add (a b : Nat) (bs : ByteArray) (pos : Nat) :
    decodeTapeNodesAt (a + b) bs pos =
      match decodeTapeNodesAt a bs pos with
      | some (xs, mid) =>
        match decodeTapeNodesAt b bs mid with
        | some (ys, ep) => some (xs ++ ys, ep)
        | none => none
      | none => none := by
  induction a generalizing pos with
  | zero =>
    simp only [Nat.zero_add, decodeTapeNodesAt]
    by_cases hle : pos ≤ bs.size
    · simp only [hle, ↓reduceIte]
      cases decodeTapeNodesAt b bs pos with
      | none => rfl
      | some p => rcases p with ⟨ys, ep⟩; simp only [List.nil_append]
    · simp only [hle, ↓reduceIte]
      cases h : decodeTapeNodesAt b bs pos with
      | none => rfl
      | some p =>
        cases b with
        | zero => simp only [decodeTapeNodesAt, hle, ↓reduceIte] at h; cases h
        | succ b' =>
          simp only [decodeTapeNodesAt] at h
          cases h1 : decodeTapeNodeAt bs pos with
          | none => simp only [h1] at h; cases h
          | some q =>
            unfold decodeTapeNodeAt at h1
            cases h2 : decodeU64At bs pos with
            | none => simp only [h2] at h1; cases h1
            | some u =>
              rcases u with ⟨v, ep⟩
              obtain ⟨_, hle', _⟩ := encodeU64_of_decodeU64At h2
              wnf_omega
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [decodeTapeNodesAt]
    cases decodeTapeNodeAt bs pos with
    | none => rfl
    | some p =>
      rcases p with ⟨nd, mid⟩
      dsimp only
      rw [ih mid]
      cases decodeTapeNodesAt a bs mid with
      | none => rfl
      | some q =>
        rcases q with ⟨xs, mid2⟩
        dsimp only
        cases decodeTapeNodesAt b bs mid2 with
        | none => rfl
        | some r => rcases r with ⟨ys, ep⟩; rfl

private theorem decodeTapeNodeAt_of_u64s {tbs : List UInt8} {off : Nat} {k a b : UInt64}
    (hk : decodeU64At (toBA tbs) off = some (k, off + 8))
    (ha : decodeU64At (toBA tbs) (off + 8) = some (a, off + 16))
    (hb : decodeU64At (toBA tbs) (off + 16) = some (b, off + 24)) :
    decodeTapeNodeAt (toBA tbs) off = some (⟨k, a, b⟩, off + 24) := by
  unfold decodeTapeNodeAt; simp only [hk, ha, hb]

private theorem decodeTapeBytes_split {tbs : List UInt8} {nodes pref : List TapeNode}
    {nd : TapeNode} {idx : Nat}
    (hdec : decodeTapeBytes (toBA tbs) = some nodes)
    (hpref : decodeTapeNodesAt idx (toBA tbs) 0 = some (pref, 24 * idx))
    (hnd : decodeTapeNodeAt (toBA tbs) (24 * idx) = some (nd, 24 * idx + 24))
    (hle : 24 * idx + 24 ≤ tbs.length) :
    ∃ rest, nodes = pref ++ nd :: rest := by
  unfold decodeTapeBytes at hdec
  by_cases hmod : (toBA tbs).size % 24 == 0
  · simp only [hmod, ↓reduceIte, Option.map_eq_some_iff] at hdec
    rcases hdec with ⟨⟨allN, ep⟩, hall, rfl⟩
    have hdiv : (toBA tbs).size / 24 = idx + 1 + ((toBA tbs).size / 24 - (idx + 1)) := by
      rw [toBA_size]; wnf_omega
    rw [hdiv, decodeTapeNodesAt_add, decodeTapeNodesAt_add] at hall
    simp only [hpref, decodeTapeNodesAt, hnd] at hall
    have hbd1 : 24 * idx + 24 ≤ (toBA tbs).size := by rw [toBA_size]; wnf_omega
    simp only [hbd1, ↓reduceIte] at hall
    cases hr : decodeTapeNodesAt ((toBA tbs).size / 24 - (idx + 1)) (toBA tbs) (24 * idx + 24) with
    | none => simp only [hr] at hall; cases hall
    | some pr =>
      rcases pr with ⟨rest, ep'⟩
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at hall
      rcases hall with ⟨rfl, _⟩
      exact ⟨rest, List.append_assoc pref [nd] rest⟩
  · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at hdec; cases hdec

private theorem encodeTapeNodes_split_none {wbs : List UInt8} {pref rest : List TapeNode}
    {nd : TapeNode} (hnone : encodeTapeNode (toBA wbs) nd = none) :
    encodeTapeNodes (toBA wbs) (pref ++ nd :: rest) = none := by
  rw [encodeTapeNodes_append]
  cases encodeTapeNodes (toBA wbs) pref
  · rfl
  · simp only [encodeTapeNodes, hnone]

private theorem encodeTapeNodes_split_size {wbs : List UInt8} {pref rest : List TapeNode}
    {nd : TapeNode} {pEnc nEnc enc : ByteArray}
    (hp : encodeTapeNodes (toBA wbs) pref = some pEnc)
    (hn : encodeTapeNode (toBA wbs) nd = some nEnc)
    (hall : encodeTapeNodes (toBA wbs) (pref ++ nd :: rest) = some enc) :
    pEnc.size + nEnc.size ≤ enc.size := by
  rw [encodeTapeNodes_append, hp] at hall
  simp only [encodeTapeNodes, hn] at hall
  cases hr : encodeTapeNodes (toBA wbs) rest with
  | none => simp only [hr] at hall; cases hall
  | some rEnc =>
    simp only [hr, Option.some.injEq] at hall
    subst hall
    simp only [ByteArray.size_append]; wnf_omega

private theorem encode_tape_split_none_false {wbs tbs : List UInt8}
    {pref : List TapeNode} {nd : TapeNode} {toff cap : Nat}
    (hprefDec : decodeTapeNodesAt (toff / 24) (toBA tbs) 0 = some (pref, toff))
    (hndDec : decodeTapeNodeAt (toBA tbs) toff = some (nd, toff + 24))
    (h24mul : 24 * (toff / 24) = toff) (h24 : toff + 24 ≤ tbs.length)
    (hnone : encodeTapeNode (toBA wbs) nd = none) :
    ∀ nodes enc, decodeTapeBytes (toBA tbs) = some nodes →
      encodeTapeNodes (toBA wbs) nodes = some enc → enc.size ≤ cap → False :=
  fun _ _ hdec henc _ => by
    obtain ⟨_, rfl⟩ := decodeTapeBytes_split hdec
      (by rw [h24mul]; exact hprefDec) (by rw [h24mul]; exact hndDec) (by rw [h24mul]; exact h24)
    rw [encodeTapeNodes_split_none hnone] at henc; cases henc

private theorem encode_tape_split_size_le {wbs tbs : List UInt8}
    {pref : List TapeNode} {nd : TapeNode} {pEnc : ByteArray} {toff cap : Nat}
    (hprefDec : decodeTapeNodesAt (toff / 24) (toBA tbs) 0 = some (pref, toff))
    (hndDec : decodeTapeNodeAt (toBA tbs) toff = some (nd, toff + 24))
    (h24mul : 24 * (toff / 24) = toff) (h24 : toff + 24 ≤ tbs.length)
    (hprefEnc : encodeTapeNodes (toBA wbs) pref = some pEnc) :
    ∀ {nEnc}, encodeTapeNode (toBA wbs) nd = some nEnc →
      ∀ nodes enc, decodeTapeBytes (toBA tbs) = some nodes →
      encodeTapeNodes (toBA wbs) nodes = some enc → enc.size ≤ cap →
      pEnc.size + nEnc.size ≤ cap :=
  fun hndE _ _ hdec henc hcap =>
    have ⟨_, hrest⟩ := decodeTapeBytes_split hdec
      (by rw [h24mul]; exact hprefDec) (by rw [h24mul]; exact hndDec) (by rw [h24mul]; exact h24)
    Nat.le_trans (encodeTapeNodes_split_size hprefEnc hndE (hrest ▸ henc)) hcap

private theorem take_append_of_slice {obs obs' : List UInt8} {pos n : Nat} {pEnc sEnc : List UInt8}
    (hlen : obs'.length = obs.length) (hbd : pos + n ≤ obs.length)
    (hpre : obs'.take pos = obs.take pos) (hp : obs.take pos = pEnc)
    (hs : (obs'.drop pos).take n = sEnc) :
    obs'.take (pos + n) = pEnc ++ sEnc := by
  rw [← hp, ← hpre, ← hs]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_append, List.length_drop]; wnf_omega
  · intro i hi1 hi2
    simp only [List.length_take] at hi1
    by_cases h : i < pos
    · rw [List.getElem_append_left (by simp only [List.length_take]; wnf_omega)]
      simp only [List.getElem_take]
    · rw [List.getElem_append_right (by simp only [List.length_take]; wnf_omega)]
      simp only [List.getElem_take, List.getElem_drop, List.length_take,
        Nat.min_eq_left (by wnf_omega : pos ≤ obs'.length)]
      congr 1; wnf_omega

private theorem store_bytes_at {base : BitVec 64} {bs : List UInt8} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (v : BitVec 8)
    (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    storeOk m i8 (base + BitVec.ofNat 64 i) ∧
      (bytes base (bs.set i (UInt8.ofNat v.toNat)) ⋆ R)
        (storeMem m i8 (base + BitVec.ofNat 64 i) v) := by
  have hsp1 : bs = bs.take i ++ ([bs[i]'hi] ++ bs.drop (i + 1)) := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have htkL : (bs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have h1 : (bs.take i).length + ([bs[i]'hi] ++ bs.drop (i + 1)).length ≤ 2 ^ 64 := by
    rw [← List.length_append, ← hsp1]; exact hlen
  have h2 : ([bs[i]'hi] : List UInt8).length + (bs.drop (i + 1)).length ≤ 2 ^ 64 := by
    have h1' := h1; rw [List.length_append] at h1'; exact Nat.le_trans (Nat.le_add_left _ _) h1'
  have hm' : (Eq ((Int.toBytes 1 (bs[i]'hi).toNat).At (base + BitVec.ofNat 64 i)) ⋆
      ((Eq ((bs.take i).At base) ⋆
        Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1))) ⋆ R)) m := by
    have h0 := hm
    have hbsEq : bytes base bs = Eq ((bs.take i ++ ([bs[i]'hi] ++ bs.drop (i + 1))).At base) :=
      congrArg (fun l : List UInt8 => Eq (l.At base)) hsp1
    rw [hbsEq, eq_append_At base _ _ h1, htkL,
      eq_append_At (base + BitVec.ofNat 64 i) _ _ h2, ← toBytes_u8] at h0
    fperm h0
  obtain ⟨hok, hm1⟩ := store_toBytes_bits (n := 8) v rfl (by decide) hm'
  refine ⟨hok, ?_⟩
  have hvb : Int.toBytes 1 (v.toNat : Int) = [UInt8.ofNat v.toNat] := by
    rw [← Nat.mod_eq_of_lt v.isLt, ← UInt8.toNat_ofNat', toBytes_u8, UInt8.toNat_ofNat',
      Nat.mod_eq_of_lt v.isLt]
  change (Eq ((Int.toBytes 1 (v.toNat : Int)).At (base + BitVec.ofNat 64 i)) ⋆ _) _ at hm1
  rw [hvb] at hm1
  have hsetEq : bytes base (bs.set i (UInt8.ofNat v.toNat)) =
      Eq ((bs.take i ++ ([UInt8.ofNat v.toNat] ++ bs.drop (i + 1))).At base) :=
    congrArg (fun l : List UInt8 => Eq (l.At base))
      ((bytes_set_splice hi).symm.trans (List.append_assoc _ _ _))
  rw [hsetEq, eq_append_At base _ _ (by
        rw [← List.length_append, ← List.append_assoc, bytes_set_splice hi, List.length_set]
        exact hlen),
      htkL, eq_append_At (base + BitVec.ofNat 64 i) _ _
        (by dsimp only [List.length_cons, List.length_nil]; exact h2)]
  fperm hm1

private theorem wp_store_u8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v : Arg Val i8} {a : Arg Val i64} {k : Expr Val Cont rs}
    (base : BitVec 64) (i : Nat) {bs : List UInt8} {R : Mem 64 → Prop}
    (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) (heq : a.val = base + BitVec.ofNat 64 i)
    (hk : ∀ m', (bytes base (bs.set i (UInt8.ofNat v.val.toNat)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i8) v a k) m :=
  FC.Head.head_wp_store rfl heq (store_bytes_at v.val hi hlen hm) hk

private theorem encodeTapeNode_uint_group {wbs : List UInt8} {kv av bv : UInt64}
    (hk : kv = tapeKindUint ∨ kv = tapeKindEnum ∨ kv = tapeKindListVar ∨
      kv = tapeKindMap ∨ kv = tapeKindUnion) :
    encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = some (encodeUint bv) := by
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem encodeTapeNode_int {wbs : List UInt8} {kv av bv : UInt64}
    (hk : kv = tapeKindInt) :
    encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = some (encodeInt (Int64.ofUInt64 bv)) := by
  subst hk; rfl

private theorem encodeTapeNode_bool {wbs : List UInt8} {kv av bv : UInt64}
    (hk : kv = tapeKindBool) :
    encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ =
      if bv == 0 then some [0].toByteArray
      else if bv == 1 then some [1].toByteArray
      else none := by
  subst hk; rfl

private theorem encodeTapeNode_nop_group {wbs : List UInt8} {kv av bv : UInt64}
    (hk : kv = tapeKindVoid ∨ kv = tapeKindListFixed ∨ kv = tapeKindStruct) :
    encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = some ByteArray.empty := by
  rcases hk with rfl | rfl | rfl <;> rfl

private theorem encodeTapeNode_str_datavar {wbs : List UInt8} {kv av bv : UInt64}
    (hk : kv = tapeKindStr ∨ kv = tapeKindDataVar) :
    encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = if av.toNat + bv.toNat ≤ wbs.length then
      some (encodeUint bv ++ (toBA wbs).extract av.toNat (av.toNat + bv.toNat)) else none := by
  rw [← toBA_size wbs]; rcases hk with rfl | rfl <;> rfl

private theorem encodeTapeNode_data_fixed {wbs : List UInt8} {kv av bv : UInt64}
    (hk : kv = tapeKindDataFixed) :
    encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = if av.toNat + bv.toNat ≤ wbs.length then
      some ((toBA wbs).extract av.toNat (av.toNat + bv.toNat)) else none := by
  subst hk; rw [← toBA_size wbs]; rfl

private theorem encodeTapeNode_opt {wbs : List UInt8} {kv av bv : UInt64}
    (hk : kv = tapeKindOpt) :
    encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ =
      if av == 0 then some [0].toByteArray
      else if av == 1 then some [1].toByteArray
      else none := by
  subst hk; rfl

private theorem encode_tape_fixed_scalar_eq {wbs : List UInt8} {kv av bv : UInt64}
    (hkv : kv = tapeKindFixedScalar)
    (haV : av.toNat = 1 ∨ av.toNat = 2 ∨ av.toNat = 4 ∨ av.toNat = 8) :
    encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ =
      some (encodeFixedLE av.toNat (bv.toNat % 256 ^ av.toNat)) := by
  subst hkv
  have havNat : av.toBitVec.toNat = av.toNat := rfl
  rcases haV with h | h | h | h
  · have ha : av = 1 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by rw [havNat, h]; rfl))
    subst ha; rfl
  · have ha : av = 2 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by rw [havNat, h]; rfl))
    subst ha; rfl
  · have ha : av = 4 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by rw [havNat, h]; rfl))
    subst ha; rfl
  · have ha : av = 8 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by rw [havNat, h]; rfl))
    subst ha; change encodeTapeNode _ _ = some (encodeFixedLE 8 (bv.toNat % 256 ^ 8))
    rw [Nat.mod_eq_of_lt (show bv.toNat < 256 ^ 8 from bv.toNat_lt)]; rfl

private theorem encode_tape_fixed_scalar_none {wbs : List UInt8} {kv av bv : UInt64}
    (hkv : kv = tapeKindFixedScalar)
    (ha1 : av.toBitVec ≠ 1) (ha2 : av.toBitVec ≠ 2)
    (ha4 : av.toBitVec ≠ 4) (ha8 : av.toBitVec ≠ 8) :
    encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = none := by
  have hneA : ∀ n : Nat, av.toBitVec ≠ BitVec.ofNat 64 n → n < 10 →
      (av == UInt64.ofNat n) = false := fun n hne hn =>
    beq_false_of_ne (fun h => hne (by
      rw [h, u64_ofNat_toBitVec (Nat.lt_trans hn (by decide))]))
  have h1 := hneA 1 ha1 (by decide); have h2 := hneA 2 ha2 (by decide)
  have h4 := hneA 4 ha4 (by decide); have h8 := hneA 8 ha8 (by decide)
  unfold encodeTapeNode
  simp only [hkv, show (tapeKindFixedScalar == tapeKindUint) = false by decide,
    show (tapeKindFixedScalar == tapeKindInt) = false by decide, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte]
  change (if (av == UInt64.ofNat 1) = true then _ else
    if (av == UInt64.ofNat 2) = true then _ else
    if (av == UInt64.ofNat 4) = true then _ else
    if (av == UInt64.ofNat 8) = true then _ else none) = none
  simp only [h1, h2, h4, h8, Bool.false_eq_true, ↓reduceIte]

private theorem encode_tape_kind_data_fixed_ok {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wbs tbs obs obs' : List UInt8} {pref : List TapeNode} {pEnc : ByteArray}
    {kv av bv : UInt64} {wire wireLen tape out outCap opos toff : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {J7 : Cont [i64]}
    (hCB : Γ.Has "bare_copy_bytes" copyBytesSpec)
    (hml : (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs' ⋆ R) ml)
    (hwLen : wireLen.toNat = wbs.length) (hobsLen : obs'.length = obs.length)
    (hcap : outCap.toNat = obs.length) (hfitW : wbs.length < 2 ^ 60)
    (hfitO : obs.length < 2 ^ 60) (hoposEq : opos.toNat = pEnc.size)
    (hoposLe : opos.toNat ≤ obs.length) (htake : obs'.take opos.toNat = pEnc.data.toList)
    (hprefDec : decodeTapeNodesAt (toff.toNat / 24) (toBA tbs) 0 = some (pref, toff.toNat))
    (hndDec : decodeTapeNodeAt (toBA tbs) toff.toNat = some (⟨kv, av, bv⟩, toff.toNat + 24))
    (h24mul : 24 * (toff.toNat / 24) = toff.toNat) (h24 : toff.toNat + 24 ≤ tbs.length)
    (hprefEnc : encodeTapeNodes (toBA wbs) pref = some pEnc)
    (hkv7 : kv = tapeKindDataFixed)
    (hRetFail : ∀ obs1 m1, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      (∀ nodes enc, decodeTapeBytes (toBA tbs) = some nodes →
        encodeTapeNodes (toBA wbs) nodes = some enc → enc.size ≤ obs.length → False) →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m1)
    (hStep : ∀ opos1 obs1 m1 nEnc, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = some nEnc →
      opos1.toNat = (pEnc ++ nEnc).size → opos1.toNat ≤ obs.length →
      obs1.take opos1.toNat = (pEnc ++ nEnc).data.toList → J7 (opos1, ()) m1) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var av.toBitVec, Arg.var wireLen, ())) fun p =>
       .jnz (Arg.var p.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
         (.let_ (Op.mk (.sub i64) (Arg.var wireLen, Arg.var av.toBitVec, ())) fun p =>
          .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var bv.toBitVec, Arg.var p.fst, ())) fun p =>
          .jnz (Arg.var p.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
            (.let_ (Op.mk (.sub i64) (Arg.var outCap, Arg.var opos, ())) fun p =>
             .let_ (Op.mk (.cmp .ugt i64 .bool rfl)
               (Arg.var bv.toBitVec, Arg.var p.fst, ())) fun p =>
             .jnz (Arg.var p.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
               (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bare_copy_bytes"
                 (Arg.var wire, Arg.var av.toBitVec, Arg.var out, Arg.var opos,
                   Arg.var bv.toBitVec, ())
                 fun p => .jump J7 (Arg.var p.fst, ()))))) ml := by
  have havNat : av.toBitVec.toNat = av.toNat := rfl
  have hbvNat : bv.toBitVec.toNat = bv.toNat := rfl
  have hndSpec := encodeTapeNode_data_fixed (wbs := wbs) (av := av) (bv := bv) hkv7
  have hFailNone : encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = none →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) ml := fun hnone =>
    hRetFail obs' ml hobsLen hml (encode_tape_split_none_false hprefDec hndDec h24mul h24 hnone)
  c0_hsplit_nobound
  · have hnt : ¬ (av.toNat + bv.toNat ≤ wbs.length) := fun h =>
      Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) h) (hwLen ▸ hc)
    clear hc; c0_hstraight
    exact hFailNone (by rw [hndSpec]; simp only [hnt, ↓reduceIte])
  · have haLeW : av.toNat ≤ wbs.length := Nat.le_of_not_lt (hwLen ▸ hc)
    clear hc; c0_hsplit_nobound
    · change (2 ^ 64 - av.toBitVec.toNat + wireLen.toNat) % 2 ^ 64 < bv.toNat at hc
      rw [← BitVec.toNat_sub, bv64_sub_toNat_of wireLen hwLen av.toBitVec haLeW, havNat] at hc
      have hnt : ¬ (av.toNat + bv.toNat ≤ wbs.length) := fun h =>
        Nat.not_lt_of_ge (Nat.le_sub_of_add_le' h) hc
      clear hc; c0_hstraight
      exact hFailNone (by rw [hndSpec]; simp only [hnt, ↓reduceIte])
    · change ¬ ((2 ^ 64 - av.toBitVec.toNat + wireLen.toNat) % 2 ^ 64 < bv.toNat) at hc
      rw [← BitVec.toNat_sub, bv64_sub_toNat_of wireLen hwLen av.toBitVec haLeW, havNat] at hc
      have habLeW : av.toNat + bv.toNat ≤ wbs.length := by
        have := Nat.add_le_add_left (Nat.le_of_not_lt hc) av.toNat
        rwa [Nat.add_sub_of_le haLeW] at this
      clear hc
      have hndE : encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ =
          some ((toBA wbs).extract av.toNat (av.toNat + bv.toNat)) := by
        rw [hndSpec]; simp only [habLeW, ↓reduceIte]
      c0_hsplit_nobound
      · change (2 ^ 64 - opos.toNat + outCap.toNat) % 2 ^ 64 < bv.toNat at hc
        rw [← BitVec.toNat_sub, bv64_sub_toNat_of outCap hcap opos hoposLe] at hc
        have hgtO' := hc; clear hc; c0_hstraight
        refine hRetFail obs' ml hobsLen hml fun nodes enc hdec henc hsz => by
          have hge := encode_tape_split_size_le hprefDec hndDec h24mul h24 hprefEnc hndE
            nodes enc hdec henc hsz
          rw [ByteArray.size_extract, toBA_size, Nat.min_eq_left habLeW,
            Nat.add_sub_cancel_left, ← hoposEq] at hge
          exact Nat.not_lt_of_ge (Nat.le_sub_of_add_le' hge) hgtO'
      · change ¬ ((2 ^ 64 - opos.toNat + outCap.toNat) % 2 ^ 64 < bv.toNat) at hc
        rw [← BitVec.toNat_sub, bv64_sub_toNat_of outCap hcap opos hoposLe] at hc
        have hleO' : opos.toNat + bv.toNat ≤ obs.length := by
          have := Nat.add_le_add_left (Nat.le_of_not_lt hc) opos.toNat
          rwa [Nat.add_sub_of_le hoposLe] at this
        clear hc; c0_hcall hCB
        refine ⟨wbs, obs', bytes tape tbs ⋆ R, by fperm hml, habLeW,
          hobsLen.symm ▸ hleO', hfitW, hobsLen.symm ▸ hfitO, ?_⟩
        intro obs1 m1 hlen1 hpre1 hdrop1 hm1; c0_hstraight
        rw [havNat] at hdrop1; rw [hbvNat] at hdrop1 ⊢
        have htk1 : obs1.take (opos.toNat + bv.toNat) =
            (pEnc ++ (toBA wbs).extract av.toNat (av.toNat + bv.toNat)).data.toList := by
          have htk := take_append_of_slice hlen1 (hobsLen.symm ▸ hleO') hpre1 htake hdrop1
          have hex := toBA_extract_toList wbs av.toNat (av.toNat + bv.toNat)
            (Nat.le_add_right _ _) habLeW
          simp only [Nat.add_sub_cancel_left] at hex
          rw [htk, ← hex, ba_append_toList]
        have hopB64 : opos.toNat + bv.toNat < 2 ^ 64 :=
          Nat.lt_of_le_of_lt hleO' (Nat.lt_trans hfitO (by decide))
        refine hStep _ obs1 m1 _ (hlen1.trans hobsLen) (by fperm hm1) hndE ?_ ?_ ?_
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopB64, hoposEq,
            ByteArray.size_append, ByteArray.size_extract, toBA_size,
            Nat.min_eq_left habLeW, Nat.add_sub_cancel_left]
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopB64]; exact hleO'
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopB64]; exact htk1

private theorem encode_tape_invalid_none {wbs : List UInt8} {kv av bv : UInt64}
    (hk0 : kv.toBitVec ≠ 0) (hk1 : kv.toBitVec ≠ 1) (hk2 : kv.toBitVec ≠ 2)
    (hk3 : kv.toBitVec ≠ 3) (hk4 : kv.toBitVec ≠ 4) (hk5 : kv.toBitVec ≠ 5)
    (hk6 : kv.toBitVec ≠ 6) (hk7 : kv.toBitVec ≠ 7) (hk8 : kv.toBitVec ≠ 8)
    (hk9 : kv.toBitVec ≠ 9) (hk10 : kv.toBitVec ≠ 10) (hk11 : kv.toBitVec ≠ 11)
    (hk12 : kv.toBitVec ≠ 12) (hk13 : kv.toBitVec ≠ 13) (hk14 : kv.toBitVec ≠ 14) :
    encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = none := by
  have hneK : ∀ n : Nat, n < 20 → kv.toBitVec ≠ BitVec.ofNat 64 n →
      (kv == UInt64.ofNat n) = false := fun n hn hne =>
    beq_false_of_ne (fun h => hne (by
      rw [h, u64_ofNat_toBitVec (Nat.lt_trans hn (by decide))]))
  unfold encodeTapeNode
  have h0 := hneK 0 (by decide) hk0; have h1 := hneK 1 (by decide) hk1
  have h2 := hneK 2 (by decide) hk2; have h3 := hneK 3 (by decide) hk3
  have h4 := hneK 4 (by decide) hk4; have h5 := hneK 5 (by decide) hk5
  have h6 := hneK 6 (by decide) hk6; have h7 := hneK 7 (by decide) hk7
  have h8 := hneK 8 (by decide) hk8; have h9 := hneK 9 (by decide) hk9
  have h10 := hneK 10 (by decide) hk10; have h11 := hneK 11 (by decide) hk11
  have h12 := hneK 12 (by decide) hk12; have h13 := hneK 13 (by decide) hk13
  have h14 := hneK 14 (by decide) hk14
  simp only [tapeKindUint, tapeKindInt, tapeKindFixedScalar, tapeKindBool, tapeKindVoid,
    tapeKindStr, tapeKindDataVar, tapeKindDataFixed, tapeKindEnum, tapeKindOpt,
    tapeKindListVar, tapeKindListFixed, tapeKindMap, tapeKindUnion, tapeKindStruct]
  change (if (kv == UInt64.ofNat 0) = true then _ else
    if (kv == UInt64.ofNat 1) = true then _ else
    if (kv == UInt64.ofNat 2) = true then _ else
    if (kv == UInt64.ofNat 3) = true then _ else
    if (kv == UInt64.ofNat 4) = true then _ else
    if ((kv == UInt64.ofNat 5) || (kv == UInt64.ofNat 6)) = true then _ else
    if (kv == UInt64.ofNat 7) = true then _ else
    if (kv == UInt64.ofNat 8) = true then _ else
    if (kv == UInt64.ofNat 9) = true then _ else
    if (kv == UInt64.ofNat 10) = true then _ else
    if (kv == UInt64.ofNat 11) = true then _ else
    if (kv == UInt64.ofNat 12) = true then _ else
    if (kv == UInt64.ofNat 13) = true then _ else
    if (kv == UInt64.ofNat 14) = true then _ else none) = none
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]

private theorem encode_tape_flag_gt1_fail {Q : Post [i64]}
    {wbs tbs obs obs' : List UInt8} {pref : List TapeNode}
    {kv av bv flag : UInt64} {wire tape out toff : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hml : (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs' ⋆ R) ml)
    (hobsLen : obs'.length = obs.length)
    (hprefDec : decodeTapeNodesAt (toff.toNat / 24) (toBA tbs) 0 = some (pref, toff.toNat))
    (hndDec : decodeTapeNodeAt (toBA tbs) toff.toNat = some (⟨kv, av, bv⟩, toff.toNat + 24))
    (h24mul : 24 * (toff.toNat / 24) = toff.toNat) (h24 : toff.toNat + 24 ≤ tbs.length)
    (hSpec : encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ =
      if flag == 0 then some [0].toByteArray
      else if flag == 1 then some [1].toByteArray
      else none)
    (hgt : 1 < flag.toNat)
    (hRetFail : ∀ obs1 m1, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      (∀ nodes enc, decodeTapeBytes (toBA tbs) = some nodes →
        encodeTapeNodes (toBA wbs) nodes = some enc → enc.size ≤ obs.length → False) →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m1) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) ml := by
  refine hRetFail obs' ml hobsLen hml (encode_tape_split_none_false hprefDec hndDec h24mul h24 ?_)
  rw [hSpec]
  have hne0 : (flag == 0) = false := beq_false_of_ne fun h =>
    Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hgt) (congrArg UInt64.toNat h)
  have hne1 : (flag == 1) = false := beq_false_of_ne fun h =>
    Nat.ne_of_gt hgt (congrArg UInt64.toNat h)
  simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte]

private theorem encode_tape_flag_cap_fail {Q : Post [i64]}
    {wbs tbs obs obs' : List UInt8} {pref : List TapeNode} {pEnc : ByteArray}
    {kv av bv flag : UInt64} {wire tape out opos toff : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hml : (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs' ⋆ R) ml)
    (hobsLen : obs'.length = obs.length) (hoposEq : opos.toNat = pEnc.size)
    (hprefDec : decodeTapeNodesAt (toff.toNat / 24) (toBA tbs) 0 = some (pref, toff.toNat))
    (hndDec : decodeTapeNodeAt (toBA tbs) toff.toNat = some (⟨kv, av, bv⟩, toff.toNat + 24))
    (h24mul : 24 * (toff.toNat / 24) = toff.toNat) (h24 : toff.toNat + 24 ≤ tbs.length)
    (hprefEnc : encodeTapeNodes (toBA wbs) pref = some pEnc)
    (hSpec : encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ =
      if flag == 0 then some [0].toByteArray
      else if flag == 1 then some [1].toByteArray
      else none)
    (hcapB : obs.length ≤ opos.toNat)
    (hRetFail : ∀ obs1 m1, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      (∀ nodes enc, decodeTapeBytes (toBA tbs) = some nodes →
        encodeTapeNodes (toBA wbs) nodes = some enc → enc.size ≤ obs.length → False) →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m1) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) ml := by
  refine hRetFail obs' ml hobsLen hml fun nodes enc hdec henc hsz => ?_
  cases hne : encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ with
  | none =>
    exact encode_tape_split_none_false hprefDec hndDec h24mul h24 hne nodes enc hdec henc hsz
  | some nEnc =>
    have hge := encode_tape_split_size_le hprefDec hndDec h24mul h24 hprefEnc hne
      nodes enc hdec henc hsz
    have hsz1 : nEnc.size = 1 := by
      rw [hSpec] at hne
      by_cases hf0 : flag == 0
      · simp only [hf0, ↓reduceIte, Option.some.injEq] at hne; subst hne; rfl
      · simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hne
        by_cases hf1 : flag == 1
        · simp only [hf1, ↓reduceIte, Option.some.injEq] at hne; subst hne; rfl
        · simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hne; cases hne
    rw [hsz1, ← hoposEq] at hge
    exact Nat.not_lt_of_ge hge (Nat.lt_succ_of_le hcapB)

private theorem encode_tape_store_flag_ok {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wbs tbs obs obs' : List UInt8} {pEnc : ByteArray}
    {kv av bv flag : UInt64} {wire tape out opos : Val i64} {addr : Arg Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {Jk : Cont [i64]}
    (hml : (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs' ⋆ R) ml)
    (hobsLen : obs'.length = obs.length) (hfitO : obs.length < 2 ^ 60)
    (hoposEq : opos.toNat = pEnc.size) (htake : obs'.take opos.toNat = pEnc.data.toList)
    (hSpec : encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ =
      if flag == 0 then some [0].toByteArray
      else if flag == 1 then some [1].toByteArray
      else none)
    (hflLe1 : flag.toNat ≤ 1) (hopLt : opos.toNat < obs.length)
    (haddr : addr.val = out + BitVec.ofNat 64 opos.toNat)
    (hStep : ∀ opos1 obs1 m1 nEnc, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = some nEnc →
      opos1.toNat = (pEnc ++ nEnc).size → opos1.toNat ≤ obs.length →
      obs1.take opos1.toNat = (pEnc ++ nEnc).data.toList → Jk (opos1, ()) m1) :
    wp Γ Q X
      (.store (t := i8) (Arg.var (BitVec.setWidth 8 flag.toBitVec)) addr
        (.let_ (Op.mk (.add i64) (Arg.var opos, Arg.imm 1, ())) fun p =>
         .jump Jk (Arg.var p.fst, ()))) ml := by
  have hlt' : opos.toNat < obs'.length := hobsLen.symm ▸ hopLt
  have h64 : obs'.length ≤ 2 ^ 64 :=
    hobsLen.symm ▸ Nat.le_of_lt (Nat.lt_trans hfitO (by decide))
  have hmO : (bytes out obs' ⋆ (bytes wire wbs ⋆ bytes tape tbs ⋆ R)) ml := by fperm hml
  refine wp_store_u8 out opos.toNat hlt' h64 hmO haddr fun m1 hm1 => ?_
  dsimp only [Arg.val] at hm1; c0_hstraight
  have hfl8 : (BitVec.setWidth 8 flag.toBitVec).toNat = flag.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hflLe1 (by decide))
  rw [hfl8] at hm1
  have hop1 : (opos + 1).toNat = opos.toNat + 1 :=
    bv64_add1_toNat (Nat.lt_of_le_of_lt hopLt (Nat.lt_trans hfitO (by decide)))
  have hflNat : flag.toBitVec.toNat = flag.toNat := rfl
  have hndE : encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ =
      some [UInt8.ofNat flag.toNat].toByteArray := by
    rw [hSpec]
    by_cases hf0 : flag.toNat = 0
    · have h0 : flag = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
        (by rw [hflNat, hf0]; rfl))
      simp only [h0, beq_self_eq_true, ↓reduceIte]; rfl
    · have hf1 : flag.toNat = 1 := Nat.le_antisymm hflLe1 (Nat.pos_of_ne_zero hf0)
      have h1 : flag = 1 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
        (by rw [hflNat, hf1]; rfl))
      simp only [h1, show ((1 : UInt64) == 0) = false by decide, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte]; rfl
  refine hStep (opos + 1) _ m1 _ (List.length_set.trans hobsLen) (by fperm hm1) hndE ?_
    (hop1 ▸ hopLt) ?_
  · rw [hop1, hoposEq, ByteArray.size_append]; rfl
  · rw [hop1, ba_append_toList, ← bytes_set_splice hlt',
      List.take_left' (by rw [List.length_append, List.length_take_of_le (Nat.le_of_lt hlt'),
        List.length_singleton]), htake]; rfl

private theorem encode_tape_write_uint_ok {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wbs tbs obs obs' : List UInt8} {pref : List TapeNode} {pEnc : ByteArray}
    {nd : TapeNode} {wire tape out outCap opos toff val : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {Jk : Cont [i64]}
    (hWU : Γ.Has "bare_write_uint" writeUintSpec)
    (hml : (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs' ⋆ R) ml)
    (hobsLen : obs'.length = obs.length) (hcap : outCap.toNat = obs.length)
    (hoposLe : opos.toNat ≤ obs.length) (hfitO : obs.length < 2 ^ 60)
    (hoposEq : opos.toNat = pEnc.size) (htake : obs'.take opos.toNat = pEnc.data.toList)
    (hprefDec : decodeTapeNodesAt (toff.toNat / 24) (toBA tbs) 0 = some (pref, toff.toNat))
    (hndDec : decodeTapeNodeAt (toBA tbs) toff.toNat = some (nd, toff.toNat + 24))
    (h24mul : 24 * (toff.toNat / 24) = toff.toNat) (h24 : toff.toNat + 24 ≤ tbs.length)
    (hprefEnc : encodeTapeNodes (toBA wbs) pref = some pEnc)
    (hndE : encodeTapeNode (toBA wbs) nd = some (encodeUint (UInt64.ofBitVec val)))
    (hRetFail : ∀ obs1 m1, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      (∀ nodes enc, decodeTapeBytes (toBA tbs) = some nodes →
        encodeTapeNodes (toBA wbs) nodes = some enc → enc.size ≤ obs.length → False) →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m1)
    (hStep : ∀ opos1 obs1 m1 nEnc, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      encodeTapeNode (toBA wbs) nd = some nEnc →
      opos1.toNat = (pEnc ++ nEnc).size → opos1.toNat ≤ obs.length →
      obs1.take opos1.toNat = (pEnc ++ nEnc).data.toList → Jk (opos1, ()) m1) :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_write_uint"
        (Arg.var out, Arg.var opos, Arg.var outCap, Arg.var val, ()) fun p =>
        .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p.fst, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
          fun p_1 =>
        .jnz (Arg.var p_1.fst) (.ret (Arg.var p.fst, ())) (.jump Jk (Arg.var p.fst, ()))) ml := by
  c0_hcall hWU
  refine ⟨obs', bytes wire wbs ⋆ bytes tape tbs ⋆ R, by fperm hml,
    hcap.trans hobsLen.symm, hobsLen.symm ▸ hoposLe, hobsLen.symm ▸ hfitO, ?_⟩
  dsimp only
  by_cases hfit : opos.toNat + (encodeUint (UInt64.ofBitVec val)).data.toList.length ≤ obs'.length
  · simp only [hfit, ↓reduceIte]
    intro obs1 m1 hlen1 hpre1 hdrop1 hm1
    have hfit60 : opos.toNat + (encodeUint (UInt64.ofBitVec val)).data.toList.length < 2 ^ 60 :=
      Nat.lt_of_le_of_lt (hobsLen ▸ hfit) hfitO
    have hfit64 : opos.toNat + (encodeUint (UInt64.ofBitVec val)).data.toList.length < 2 ^ 64 :=
      Nat.lt_trans hfit60 (by decide)
    have hne : BitVec.ofNat 64 (opos.toNat +
        (encodeUint (UInt64.ofBitVec val)).data.toList.length) ≠
        0xFFFFFFFFFFFFFFFF#64 := bv64_ofNat_ne_max hfit60
    c0_hsplit_nobound
    · exact absurd hc hne
    · clear hc; c0_hstraight
      refine hStep _ obs1 m1 _ (hlen1.trans hobsLen) (by fperm hm1) hndE ?_ ?_ ?_
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit64, hoposEq, ByteArray.size_append]; rfl
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit64]; exact hobsLen ▸ hfit
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit64, ba_append_toList]
        exact take_append_of_slice hlen1 hfit hpre1 htake hdrop1
  · simp only [hfit, ↓reduceIte]
    intro obs1 m1 hlen1 hm1
    c0_hsplit_nobound
    · clear hc; c0_hstraight
      refine hRetFail obs1 m1 (hlen1.trans hobsLen) (by fperm hm1)
        fun nodes enc hdec henc hsz => by
        have hge := encode_tape_split_size_le hprefDec hndDec h24mul h24 hprefEnc hndE
          nodes enc hdec henc hsz
        exact hfit (hobsLen.symm ▸ hoposEq ▸ hge)
    · exact (hc trivial).elim

private theorem encode_tape_kind_str_datavar_ok {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wbs tbs obs obs' : List UInt8} {pref : List TapeNode} {pEnc : ByteArray}
    {kv av bv : UInt64} {wire wireLen tape out outCap opos toff : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {J5 : Cont [i64]}
    (hWU : Γ.Has "bare_write_uint" writeUintSpec)
    (hCB : Γ.Has "bare_copy_bytes" copyBytesSpec)
    (hml : (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs' ⋆ R) ml)
    (hwLen : wireLen.toNat = wbs.length) (hobsLen : obs'.length = obs.length)
    (hcap : outCap.toNat = obs.length) (hfitW : wbs.length < 2 ^ 60)
    (hfitO : obs.length < 2 ^ 60) (hoposEq : opos.toNat = pEnc.size)
    (hoposLe : opos.toNat ≤ obs.length) (htake : obs'.take opos.toNat = pEnc.data.toList)
    (hprefDec : decodeTapeNodesAt (toff.toNat / 24) (toBA tbs) 0 = some (pref, toff.toNat))
    (hndDec : decodeTapeNodeAt (toBA tbs) toff.toNat = some (⟨kv, av, bv⟩, toff.toNat + 24))
    (h24mul : 24 * (toff.toNat / 24) = toff.toNat) (h24 : toff.toNat + 24 ≤ tbs.length)
    (hprefEnc : encodeTapeNodes (toBA wbs) pref = some pEnc)
    (hk : kv = tapeKindStr ∨ kv = tapeKindDataVar)
    (hRetFail : ∀ obs1 m1, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      (∀ nodes enc, decodeTapeBytes (toBA tbs) = some nodes →
        encodeTapeNodes (toBA wbs) nodes = some enc → enc.size ≤ obs.length → False) →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m1)
    (hStep : ∀ opos1 obs1 m1 nEnc, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = some nEnc →
      opos1.toNat = (pEnc ++ nEnc).size → opos1.toNat ≤ obs.length →
      obs1.take opos1.toNat = (pEnc ++ nEnc).data.toList → J5 (opos1, ()) m1) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var av.toBitVec, Arg.var wireLen, ())) fun p =>
       .jnz (Arg.var p.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
         (.let_ (Op.mk (.sub i64) (Arg.var wireLen, Arg.var av.toBitVec, ())) fun p =>
          .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var bv.toBitVec, Arg.var p.fst, ())) fun p =>
          .jnz (Arg.var p.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
            (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_write_uint"
              (Arg.var out, Arg.var opos, Arg.var outCap, Arg.var bv.toBitVec, ()) fun p =>
              .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                (Arg.var p.fst, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun p_1 =>
              .jnz (Arg.var p_1.fst) (.ret (Arg.var p.fst, ()))
                (.let_ (Op.mk (.sub i64) (Arg.var outCap, Arg.var p.fst, ())) fun p_2 =>
                 .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var bv.toBitVec, Arg.var p_2.fst, ()))
                   fun p_3 =>
                 .jnz (Arg.var p_3.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
                   (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bare_copy_bytes"
                     (Arg.var wire, Arg.var av.toBitVec, Arg.var out, Arg.var p.fst,
                       Arg.var bv.toBitVec, ())
                     fun p => .jump J5 (Arg.var p.fst, ())))))) ml := by
  let nd : TapeNode := ⟨kv, av, bv⟩
  have havNat : av.toBitVec.toNat = av.toNat := rfl
  have hbvNat : bv.toBitVec.toNat = bv.toNat := rfl
  have hFailNone : encodeTapeNode (toBA wbs) nd = none → Q (0xFFFFFFFFFFFFFFFF#64, ()) ml :=
    fun hnone =>
      hRetFail obs' ml hobsLen hml (encode_tape_split_none_false hprefDec hndDec h24mul h24 hnone)
  have hndSpec : encodeTapeNode (toBA wbs) nd = if av.toNat + bv.toNat ≤ wbs.length then
      some (encodeUint bv ++ (toBA wbs).extract av.toNat (av.toNat + bv.toNat)) else none :=
    encodeTapeNode_str_datavar hk
  c0_hsplit_nobound
  · have hnt : ¬ (av.toNat + bv.toNat ≤ wbs.length) := fun h =>
      Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) h) (hwLen ▸ hc)
    clear hc; c0_hstraight
    exact hFailNone (by rw [hndSpec]; simp only [hnt, ↓reduceIte])
  · have haLeW : av.toNat ≤ wbs.length := Nat.le_of_not_lt (hwLen ▸ hc)
    clear hc; c0_hsplit_nobound
    · change (2 ^ 64 - av.toBitVec.toNat + wireLen.toNat) % 2 ^ 64 < bv.toNat at hc
      rw [← BitVec.toNat_sub, bv64_sub_toNat_of wireLen hwLen av.toBitVec haLeW, havNat] at hc
      have hnt : ¬ (av.toNat + bv.toNat ≤ wbs.length) := fun h =>
        Nat.not_lt_of_ge (Nat.le_sub_of_add_le' h) hc
      clear hc; c0_hstraight
      exact hFailNone (by rw [hndSpec]; simp only [hnt, ↓reduceIte])
    · change ¬ ((2 ^ 64 - av.toBitVec.toNat + wireLen.toNat) % 2 ^ 64 < bv.toNat) at hc
      rw [← BitVec.toNat_sub, bv64_sub_toNat_of wireLen hwLen av.toBitVec haLeW, havNat] at hc
      have habLeW : av.toNat + bv.toNat ≤ wbs.length := by
        have := Nat.add_le_add_left (Nat.le_of_not_lt hc) av.toNat
        rwa [Nat.add_sub_of_le haLeW] at this
      clear hc
      have hndE : encodeTapeNode (toBA wbs) nd =
          some (encodeUint bv ++ (toBA wbs).extract av.toNat (av.toNat + bv.toNat)) := by
        rw [hndSpec]; simp only [habLeW, ↓reduceIte]
      c0_hcall hWU
      refine ⟨obs', bytes wire wbs ⋆ bytes tape tbs ⋆ R, by fperm hml,
        hcap.trans hobsLen.symm, hobsLen.symm ▸ hoposLe, hobsLen.symm ▸ hfitO, ?_⟩
      dsimp only; rw [u64_ofBitVec_id bv]
      by_cases hfit1 : opos.toNat + (encodeUint bv).data.toList.length ≤ obs'.length
      · simp only [hfit1, ↓reduceIte]; intro obs1 m1 hlen1 hpre1 hdrop1 hm1
        have hop1Le : opos.toNat + (encodeUint bv).size ≤ obs.length := hobsLen ▸ hfit1
        have hop1_60 : opos.toNat + (encodeUint bv).data.toList.length < 2 ^ 60 :=
          Nat.lt_of_le_of_lt hop1Le hfitO
        have hne1 : BitVec.ofNat 64 (opos.toNat + (encodeUint bv).data.toList.length) ≠
            0xFFFFFFFFFFFFFFFF#64 := bv64_ofNat_ne_max hop1_60
        c0_hsplit_nobound
        · exact absurd hc hne1
        · clear hc
          have hop1Nat : (BitVec.ofNat 64 (opos.toNat + (encodeUint bv).data.toList.length)).toNat =
              opos.toNat + (encodeUint bv).size := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hop1_60 (by decide))]; rfl
          c0_hsplit_nobound
          · change (2 ^ 64 -
                (BitVec.ofNat 64 (opos.toNat + (encodeUint bv).data.toList.length)).toNat +
                outCap.toNat) % 2 ^ 64 < bv.toNat at hc
            rw [← BitVec.toNat_sub,
              bv64_sub_toNat_of outCap hcap _ (by rw [hop1Nat]; exact hop1Le), hop1Nat] at hc
            have hgtO' := hc; clear hc; c0_hstraight
            refine hRetFail obs1 m1 (hlen1.trans hobsLen) (by fperm hm1)
              fun nodes enc hdec henc hsz => by
              have hge := encode_tape_split_size_le hprefDec hndDec h24mul h24 hprefEnc hndE
                nodes enc hdec henc hsz
              rw [ByteArray.size_append, ByteArray.size_extract, toBA_size,
                Nat.min_eq_left habLeW, Nat.add_sub_cancel_left, ← hoposEq,
                ← Nat.add_assoc] at hge
              exact Nat.not_lt_of_ge (Nat.le_sub_of_add_le' hge) hgtO'
          · change ¬ ((2 ^ 64 -
                (BitVec.ofNat 64 (opos.toNat + (encodeUint bv).data.toList.length)).toNat +
                outCap.toNat) % 2 ^ 64 < bv.toNat) at hc
            rw [← BitVec.toNat_sub,
              bv64_sub_toNat_of outCap hcap _ (by rw [hop1Nat]; exact hop1Le), hop1Nat] at hc
            have hleO' : opos.toNat + (encodeUint bv).size + bv.toNat ≤ obs.length := by
              have := Nat.add_le_add_left (Nat.le_of_not_lt hc) (opos.toNat + (encodeUint bv).size)
              rwa [Nat.add_sub_of_le hop1Le] at this
            clear hc; c0_hcall hCB
            have hobs1Eq := hlen1.trans hobsLen
            refine ⟨wbs, obs1, bytes tape tbs ⋆ R, by fperm hm1, habLeW,
              by rw [hop1Nat, hobs1Eq]; exact hleO', hfitW, hobs1Eq.symm ▸ hfitO, ?_⟩
            intro obs2 m2 hlen2 hpre2 hdrop2 hm2; c0_hstraight
            have htk1 : obs1.take (opos.toNat + (encodeUint bv).size) =
                (pEnc ++ encodeUint bv).data.toList := by
              rw [ba_append_toList]
              exact take_append_of_slice hlen1 hfit1 hpre1 htake hdrop1
            rw [hop1Nat] at hpre2 hdrop2 ⊢; rw [havNat] at hdrop2; rw [hbvNat] at hdrop2 ⊢
            have htk2 : obs2.take (opos.toNat + (encodeUint bv).size + bv.toNat) =
                (pEnc ++ (encodeUint bv ++
                  (toBA wbs).extract av.toNat (av.toNat + bv.toNat))).data.toList := by
              have htk := take_append_of_slice hlen2 (hobs1Eq.symm ▸ hleO') hpre2 htk1 hdrop2
              have hex := toBA_extract_toList wbs av.toNat (av.toNat + bv.toNat)
                (Nat.le_add_right _ _) habLeW
              simp only [Nat.add_sub_cancel_left] at hex
              rw [htk, ← hex, ba_append_toList, ba_append_toList, ba_append_toList,
                List.append_assoc]
            have hop2_64 : opos.toNat + (encodeUint bv).size + bv.toNat < 2 ^ 64 :=
              Nat.lt_of_le_of_lt hleO' (Nat.lt_trans hfitO (by decide))
            refine hStep _ obs2 m2 _ (hlen2.trans hobs1Eq) (by fperm hm2) hndE ?_ ?_ ?_
            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hop2_64, hoposEq,
                  ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, toBA_size,
                  Nat.min_eq_left habLeW, Nat.add_sub_cancel_left, Nat.add_assoc]
            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hop2_64]; exact hleO'
            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hop2_64]; exact htk2
      · simp only [hfit1, ↓reduceIte]
        intro obs1 m1 hlen1 hm1
        c0_hsplit_nobound
        · clear hc; c0_hstraight
          refine hRetFail obs1 m1 (hlen1.trans hobsLen) (by fperm hm1)
            fun nodes enc hdec henc hsz => by
            have hge := encode_tape_split_size_le hprefDec hndDec h24mul h24 hprefEnc hndE
              nodes enc hdec henc hsz
            rw [ByteArray.size_append, ← Nat.add_assoc, ← hoposEq] at hge
            exact hfit1 (hobsLen.symm ▸ Nat.le_trans (Nat.le_add_right _ _) hge)
        · exact (hc trivial).elim

private theorem encode_tape_kind_fixed_ok {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wbs tbs obs obs' : List UInt8} {pref : List TapeNode} {pEnc : ByteArray}
    {kv av bv : UInt64} {wire tape out outCap opos toff : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {J2 : Cont [i64]}
    (hWF : Γ.Has "bare_write_fixed_le" writeFixedLeSpec)
    (hml : (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs' ⋆ R) ml)
    (hobsLen : obs'.length = obs.length) (hcap : outCap.toNat = obs.length)
    (hoposLe : opos.toNat ≤ obs.length) (hfitO : obs.length < 2 ^ 60)
    (hoposEq : opos.toNat = pEnc.size) (htake : obs'.take opos.toNat = pEnc.data.toList)
    (hprefDec : decodeTapeNodesAt (toff.toNat / 24) (toBA tbs) 0 = some (pref, toff.toNat))
    (hndDec : decodeTapeNodeAt (toBA tbs) toff.toNat = some (⟨kv, av, bv⟩, toff.toNat + 24))
    (h24mul : 24 * (toff.toNat / 24) = toff.toNat) (h24 : toff.toNat + 24 ≤ tbs.length)
    (hprefEnc : encodeTapeNodes (toBA wbs) pref = some pEnc) (hkv2 : kv = tapeKindFixedScalar)
    (hRetFail : ∀ obs1 m1, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      (∀ nodes enc, decodeTapeBytes (toBA tbs) = some nodes →
        encodeTapeNodes (toBA wbs) nodes = some enc → enc.size ≤ obs.length → False) →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m1)
    (hStep : ∀ opos1 obs1 m1 nEnc, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = some nEnc →
      opos1.toNat = (pEnc ++ nEnc).size → opos1.toNat ≤ obs.length →
      obs1.take opos1.toNat = (pEnc ++ nEnc).data.toList → J2 (opos1, ()) m1) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ =>
      .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bare_write_fixed_le"
        (Arg.var out, Arg.var opos, Arg.var outCap, Arg.var av.toBitVec, Arg.var bv.toBitVec, ())
        fun p => .let_ (Op.mk (.cmp .eq i64 .bool rfl)
          (Arg.var p.fst, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun p_1 =>
          .jnz (Arg.var p_1.fst) (.ret (Arg.var p.fst, ())) (.jump J2 (Arg.var p.fst, ()))) .nil)
      fun Js => .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var av.toBitVec, Arg.imm 1, ()))
        fun p => .jnz (Arg.var p.fst)
          (.let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var av.toBitVec, Arg.imm 2, ()))
            fun p => .jnz (Arg.var p.fst)
              (.let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var av.toBitVec, Arg.imm 4, ()))
                fun p => .jnz (Arg.var p.fst)
                  (.let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var av.toBitVec, Arg.imm 8, ()))
                    fun p => .jnz (Arg.var p.fst)
                      (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) (.jump Js.fst ()))
                  (.jump Js.fst ()))
              (.jump Js.fst ()))
          (.jump Js.fst ())) ml := by
  have havNat : av.toBitVec.toNat = av.toNat := rfl
  have hbvNat : bv.toBitVec.toNat = bv.toNat := rfl
  refine wp_unroll_group fun Jwf hJwf => ?_
  have hDoWF : (av.toNat = 1 ∨ av.toNat = 2 ∨ av.toNat = 4 ∨ av.toNat = 8) → Jwf () ml :=
    fun haV => by
      refine hJwf () ml ?_
      have hndE := encode_tape_fixed_scalar_eq (wbs := wbs) (bv := bv) hkv2 haV
      c0_hcall hWF
      refine ⟨obs', bytes wire wbs ⋆ bytes tape tbs ⋆ R, by fperm hml,
        hcap.trans hobsLen.symm, hobsLen.symm ▸ hoposLe, hobsLen.symm ▸ hfitO, haV, ?_⟩
      rw [havNat, hbvNat]
      by_cases hfit : opos.toNat + av.toNat ≤ obs'.length
      · simp only [hfit, ↓reduceIte]
        intro obs1 m1 hlen1 hpre1 hdrop1 hm1
        have hfit60 : opos.toNat + av.toNat < 2 ^ 60 := Nat.lt_of_le_of_lt (hobsLen ▸ hfit) hfitO
        have hfit64 : opos.toNat + av.toNat < 2 ^ 64 := Nat.lt_trans hfit60 (by decide)
        have hne : BitVec.ofNat 64 (opos.toNat + av.toNat) ≠ 0xFFFFFFFFFFFFFFFF#64 :=
          bv64_ofNat_ne_max hfit60
        c0_hsplit_nobound
        · exact absurd hc hne
        · clear hc; c0_hstraight
          have hszEnc : (encodeFixedLE av.toNat (bv.toNat % 256 ^ av.toNat)).size = av.toNat :=
            encodeFixedLE_size _ _
          refine hStep _ obs1 m1 _ (hlen1.trans hobsLen) (by fperm hm1) hndE ?_ ?_ ?_
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit64, hoposEq,
              ByteArray.size_append, hszEnc]
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit64]; exact hobsLen ▸ hfit
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit64, ba_append_toList]
            exact take_append_of_slice hlen1 hfit hpre1 htake hdrop1
      · simp only [hfit, ↓reduceIte]
        c0_hsplit_nobound
        · clear hc; c0_hstraight
          exact hRetFail obs' ml hobsLen hml fun nodes enc hdec henc hsz => by
            have hge := encode_tape_split_size_le hprefDec hndDec h24mul h24 hprefEnc hndE
              nodes enc hdec henc hsz
            rw [encodeFixedLE_size, ← hoposEq] at hge; exact hfit (hobsLen.symm ▸ hge)
        · exact (hc trivial).elim
  clear hJwf; c0_hsplit_nobound
  · have ha1 := hc; clear hc; c0_hsplit_nobound
    · have ha2 := hc; clear hc; c0_hsplit_nobound
      · have ha4 := hc; clear hc; c0_hsplit_nobound
        · have ha8 := hc; clear hc; c0_hstraight
          exact hRetFail obs' ml hobsLen hml (encode_tape_split_none_false hprefDec hndDec h24mul
            h24 (encode_tape_fixed_scalar_none hkv2 ha1 ha2 ha4 ha8))
        · have h := congrArg BitVec.toNat hc; clear hc; c0_hstraight
          exact hDoWF (Or.inr (Or.inr (Or.inr h)))
      · have h := congrArg BitVec.toNat hc; clear hc; c0_hstraight
        exact hDoWF (Or.inr (Or.inr (Or.inl h)))
    · have h := congrArg BitVec.toNat hc; clear hc; c0_hstraight
      exact hDoWF (Or.inr (Or.inl h))
  · have h := congrArg BitVec.toNat hc; clear hc; c0_hstraight
    exact hDoWF (Or.inl h)

public theorem bare_encode_tape_wp (Γ : Env)
    (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec)
    (hWU : Γ.Has "bare_write_uint" writeUintSpec)
    (hZE : Γ.Has "bare_zigzag_enc" zigzagEncSpec)
    (hWF : Γ.Has "bare_write_fixed_le" writeFixedLeSpec)
    (hCB : Γ.Has "bare_copy_bytes" copyBytesSpec) :
    ∀ xs m Q X, encodeTapeSpec xs m Q X → Func.wp Γ bare_encode_tape_body xs m Q X := by
  rintro ⟨wire, wireLen, tape, tapeBytes, out, outCap, ⟨⟩⟩ mem Q X
    ⟨wbs, tbs, obs, R, hm, hwLen, htLen, hcap, hfitW, hfitT, hfitO, hQ⟩
  have hRetFail : ∀ obs1 m1, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      (∀ nodes enc, decodeTapeBytes (toBA tbs) = some nodes →
        encodeTapeNodes (toBA wbs) nodes = some enc → enc.size ≤ obs.length → False) →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m1 := fun obs1 m1 hlen1 hm1 hno =>
    hQ 0xFFFFFFFFFFFFFFFF#64 obs1 m1 hlen1 hm1 (fun h => absurd rfl h)
      (fun nodes enc hd he hle => False.elim (hno nodes enc hd he hle))
  unfold Func.wp bare_encode_tape_body
  c0_hsteps_nogrp_nobound
  refine wp_loop_inv (ts := [i64, i64])
    (fun (toff, opos, ()) ml =>
      ∃ (obs' : List UInt8) (pref : List TapeNode) (pEnc : ByteArray),
        (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs' ⋆ R) ml ∧
        obs'.length = obs.length ∧
        toff.toNat ≤ tbs.length ∧ toff.toNat % 24 = 0 ∧
        opos.toNat ≤ obs.length ∧ opos.toNat = pEnc.size ∧
        obs'.take opos.toNat = pEnc.data.toList ∧
        decodeTapeNodesAt (toff.toNat / 24) (toBA tbs) 0 = some (pref, toff.toNat) ∧
        encodeTapeNodes (toBA wbs) pref = some pEnc)
    (fun (toff, _, ()) _ => tbs.length - toff.toNat)
    (fun J hJ => ?_) (fun J (toff, opos, ()) ml hinv ih => ?_)
  · c0_hstraight
    refine hJ _ mem ⟨obs, [], ByteArray.empty, hm, rfl, Nat.zero_le _, rfl,
      Nat.zero_le _, rfl, List.take_zero, ?_, rfl⟩
    show decodeTapeNodesAt 0 (toBA tbs) 0 = some ([], 0)
    simp only [decodeTapeNodesAt, toBA_size, Nat.zero_le, ↓reduceIte]
  · rcases hinv with ⟨obs', pref, pEnc, hml, hobsLen, htoffLe, htoffMod, hoposLe, hoposEq,
      htake, hprefDec, hprefEnc⟩
    c0_hsplit_nobound
    · change 24 ≤ (2 ^ 64 - toff.toNat + tapeBytes.toNat) % 2 ^ 64 at hc
      rw [← BitVec.toNat_sub, bv64_sub_toNat_of tapeBytes htLen toff htoffLe] at hc
      have h24 : toff.toNat + 24 ≤ tbs.length := by
        have := Nat.add_le_add_left hc toff.toNat
        rwa [Nat.add_sub_of_le htoffLe] at this
      clear hc
      have htoff24_64 : toff.toNat + 24 < 2 ^ 64 :=
        Nat.lt_of_le_of_lt h24 (Nat.lt_trans hfitT (by decide))
      have hmlT : (bytes tape tbs ⋆ (bytes wire wbs ⋆ bytes out obs' ⋆ R)) ml := by fperm hml
      have hbd8 : toff.toNat + 8 ≤ tbs.length :=
        Nat.le_trans (Nat.add_le_add_left (by decide) _) h24
      have hbd16 : (toff.toNat + 8) + 8 ≤ tbs.length :=
        Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _) h24
      have hbd24 : (toff.toNat + 16) + 8 ≤ tbs.length := by rw [Nat.add_assoc]; exact h24
      obtain ⟨_, _, _, _, hkDec⟩ := decodeU64At_eq_split (bs := tbs) (off := toff.toNat) hbd8
      obtain ⟨_, _, _, _, haDec⟩ := decodeU64At_eq_split (bs := tbs) (off := toff.toNat + 8) hbd16
      obtain ⟨_, _, _, _, hbDec⟩ := decodeU64At_eq_split (bs := tbs) (off := toff.toNat + 16) hbd24
      generalize hkEq : (UInt64.ofNat _ : UInt64) = kv at hkDec
      generalize haEq : (UInt64.ofNat _ : UInt64) = av at haDec
      generalize hbEq : (UInt64.ofNat _ : UInt64) = bv at hbDec
      clear hkEq haEq hbEq
      have hndDec := decodeTapeNodeAt_of_u64s hkDec haDec hbDec
      let nd : TapeNode := ⟨kv, av, bv⟩
      have h24mul : 24 * (toff.toNat / 24) = toff.toNat :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero htoffMod)
      have hFailNone : encodeTapeNode (toBA wbs) nd = none → Q (0xFFFFFFFFFFFFFFFF#64, ()) ml :=
        fun hnone => hRetFail obs' ml hobsLen hml
          (encode_tape_split_none_false hprefDec hndDec h24mul h24 hnone)
      refine call_rd_u64 hRD64 hmlT rfl hbd8 hfitT hkDec ?_; c0_hstraight
      refine call_rd_u64 hRD64 hmlT (n := toff.toNat + 8)
        (bv64_add_nat_toNat toff 8 (Nat.lt_trans (Nat.add_lt_add_left (by decide) _) htoff24_64))
        hbd16 hfitT haDec ?_; c0_hstraight
      refine call_rd_u64 hRD64 hmlT (n := toff.toNat + 16)
        (bv64_add_nat_toNat toff 16 (Nat.lt_trans (Nat.add_lt_add_left (by decide) _) htoff24_64))
        hbd24 hfitT hbDec ?_
      refine wp_unroll_group fun Jstep hJstep => ?_
      have hStepOk : ∀ (opos1 : Val i64) (obs1 : List UInt8) (m1 : Mem 64) (nEnc : ByteArray),
          obs1.length = obs.length →
          (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
          encodeTapeNode (toBA wbs) nd = some nEnc →
          opos1.toNat = (pEnc ++ nEnc).size →
          opos1.toNat ≤ obs.length →
          obs1.take opos1.toNat = (pEnc ++ nEnc).data.toList →
          Jstep (opos1, ()) m1 := fun opos1 obs1 m1 nEnc hlen1 hm1 hndE hop1 hop1Le htk1 => by
        refine hJstep (opos1, ()) m1 ?_; c0_hstraight
        have ht24 : (toff + 24).toNat = toff.toNat + 24 := bv64_add_nat_toNat toff 24 htoff24_64
        refine ih (toff + 24, opos1, ()) m1
          (by dsimp only; rw [ht24]; exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le
            (Nat.lt_add_of_pos_right (by decide)) h24) (Nat.lt_add_of_pos_right (by decide)))
          ⟨obs1, pref ++ [nd], pEnc ++ nEnc, hm1, hlen1, ht24 ▸ h24,
           by rw [ht24, Nat.add_mod_right]; exact htoffMod, hop1Le, hop1, htk1, ?_, ?_⟩
        · rw [ht24, Nat.add_div_right _ (by decide : 0 < 24),
              decodeTapeNodesAt_add, hprefDec]
          simp only [decodeTapeNodesAt, hndDec, toBA_size, h24, ↓reduceIte]; rfl
        · rw [encodeTapeNodes_append, hprefEnc]
          simp only [encodeTapeNodes, hndE, ByteArray.append_empty]
      clear hJstep
      have hU64Eq : ∀ n : Nat, n < 20 →
          (kv.toBitVec = BitVec.ofNat 64 n ↔ kv = UInt64.ofNat n) := fun n hn => by
        constructor
        · intro h; apply UInt64.eq_of_toBitVec_eq
          rw [h, u64_ofNat_toBitVec (Nat.lt_trans hn (by decide))]
        · intro h; rw [h, u64_ofNat_toBitVec (Nat.lt_trans hn (by decide))]
      refine wp_unroll_group fun Jwu hJwu => ?_
      have hDoWU : (kv = tapeKindUint ∨ kv = tapeKindEnum ∨ kv = tapeKindListVar ∨
          kv = tapeKindMap ∨ kv = tapeKindUnion) → Jwu () ml := fun hk => by
        refine hJwu () ml ?_
        have hndE : encodeTapeNode (toBA wbs) nd =
            some (encodeUint (UInt64.ofBitVec bv.toBitVec)) := by
          rw [u64_ofBitVec_id bv]; exact encodeTapeNode_uint_group hk
        exact encode_tape_write_uint_ok hWU hml hobsLen hcap hoposLe hfitO hoposEq htake
          hprefDec hndDec h24mul h24 hprefEnc hndE hRetFail hStepOk
      clear hJwu
      c0_hsplit_nobound
      next => c0_hstraight; exact hDoWU (Or.inl ((hU64Eq 0 (by decide)).mp hc))
      have hk0 := hc; clear hc; c0_hsplit_nobound
      next => c0_hstraight; exact hDoWU (Or.inr (Or.inl ((hU64Eq 8 (by decide)).mp hc)))
      have hk8 := hc; clear hc; c0_hsplit_nobound
      next => c0_hstraight; exact hDoWU (Or.inr (Or.inr (Or.inl ((hU64Eq 10 (by decide)).mp hc))))
      have hk10 := hc; clear hc; c0_hsplit_nobound
      next =>
        c0_hstraight
        exact hDoWU (Or.inr (Or.inr (Or.inr (Or.inl ((hU64Eq 12 (by decide)).mp hc)))))
      have hk12 := hc; clear hc; c0_hsplit_nobound
      next =>
        c0_hstraight
        exact hDoWU (Or.inr (Or.inr (Or.inr (Or.inr ((hU64Eq 13 (by decide)).mp hc)))))
      have hk13 := hc; clear hc hDoWU
      refine wp_unroll_group fun J1 hJ1 => ?_
      have hStep1 := fun opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1 =>
        hJ1 (opos1, ()) m1
          (by c0_hstraight; exact hStepOk opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1)
      clear hJ1 hStepOk; c0_hsplit_nobound
      next =>
        have hk1 := (hU64Eq 1 (by decide)).mp hc; clear hc
        c0_hcall hZE
        have hndE : encodeTapeNode (toBA wbs) nd =
            some (encodeUint (UInt64.ofBitVec (zigzagEncode (Int64.ofUInt64
              (UInt64.ofBitVec bv.toBitVec))).toBitVec)) := by
          rw [u64_ofBitVec_id bv, u64_ofBitVec_id (zigzagEncode (Int64.ofUInt64 bv))]
          exact encodeTapeNode_int hk1
        exact encode_tape_write_uint_ok hWU hml hobsLen hcap hoposLe hfitO hoposEq htake
          hprefDec hndDec h24mul h24 hprefEnc hndE hRetFail hStep1
      have hnk1 := hc; clear hc
      refine wp_unroll_group fun J2 hJ2 => ?_
      have hStep2 := fun opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1 =>
        hJ2 (opos1, ()) m1
          (by c0_hstraight; exact hStep1 opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1)
      clear hJ2 hStep1; c0_hsplit_nobound
      next =>
        have hk2 := (hU64Eq 2 (by decide)).mp hc; clear hc
        exact encode_tape_kind_fixed_ok hWF hml hobsLen hcap hoposLe hfitO hoposEq htake
          hprefDec hndDec h24mul h24 hprefEnc hk2 hRetFail hStep2
      have hnk2 := hc; clear hc
      refine wp_unroll_group fun J3 hJ3 => ?_
      have hStep3 := fun opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1 =>
        hJ3 (opos1, ()) m1
          (by c0_hstraight; exact hStep2 opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1)
      clear hJ3 hStep2; c0_hsplit_nobound
      next =>
        have hSpec := encodeTapeNode_bool (wbs := wbs) (av := av) (bv := bv)
          ((hU64Eq 3 (by decide)).mp hc)
        clear hc; c0_hsplit_nobound
        · have hgt : 1 < bv.toNat := hc; clear hc; c0_hstraight
          exact encode_tape_flag_gt1_fail hml hobsLen hprefDec hndDec h24mul h24 hSpec hgt hRetFail
        · have hflLe1 : bv.toNat ≤ 1 := Nat.le_of_not_lt hc; clear hc; c0_hsplit_nobound
          · have hcapB : obs.length ≤ opos.toNat := hcap ▸ hc; clear hc; c0_hstraight
            exact encode_tape_flag_cap_fail hml hobsLen hoposEq hprefDec hndDec h24mul h24
              hprefEnc hSpec hcapB hRetFail
          · have hopLt : opos.toNat < obs.length := Nat.lt_of_not_le (hcap ▸ hc); clear hc
            c0_hstraight
            exact encode_tape_store_flag_ok hml hobsLen hfitO hoposEq htake hSpec hflLe1 hopLt
              (by dsimp only [Arg.val]; try rw [BitVec.mul_one]
                  exact congrArg (out + ·) (bv64_ofNat_toNat opos).symm) hStep3
      have hnk3 := hc; clear hc
      refine wp_unroll_group fun J4 hJ4 => ?_
      have hStep4 := fun opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1 =>
        hJ4 (opos1, ()) m1
          (by c0_hstraight; exact hStep3 opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1)
      clear hJ4 hStep3
      have hDoNop : (kv = tapeKindVoid ∨ kv = tapeKindListFixed ∨ kv = tapeKindStruct) →
          J4 (opos, ()) ml := fun hk =>
        hStep4 opos obs' ml ByteArray.empty hobsLen hml (encodeTapeNode_nop_group hk)
          (by rw [hoposEq, ByteArray.append_empty]) hoposLe
          (by rw [ByteArray.append_empty]; exact htake)
      c0_hsplit_nobound
      next => c0_hstraight; exact hDoNop (Or.inl ((hU64Eq 4 (by decide)).mp hc))
      have hnk4 := hc; clear hc; c0_hsplit_nobound
      next => c0_hstraight; exact hDoNop (Or.inr (Or.inl ((hU64Eq 11 (by decide)).mp hc)))
      have hnk11 := hc; clear hc; c0_hsplit_nobound
      next => c0_hstraight; exact hDoNop (Or.inr (Or.inr ((hU64Eq 14 (by decide)).mp hc)))
      have hnk14 := hc; clear hc hDoNop
      refine wp_unroll_group fun J5 hJ5 => ?_
      have hStep5 := fun opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1 =>
        hJ5 (opos1, ()) m1
          (by c0_hstraight; exact hStep4 opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1)
      clear hJ5 hStep4
      refine wp_unroll_group fun Jsd hJsd => ?_
      have hDoSD : (kv = tapeKindStr ∨ kv = tapeKindDataVar) → Jsd () ml := fun hk => by
        refine hJsd () ml ?_
        exact encode_tape_kind_str_datavar_ok hWU hCB hml hwLen hobsLen hcap hfitW hfitO
          hoposEq hoposLe htake hprefDec hndDec h24mul h24 hprefEnc hk hRetFail hStep5
      clear hJsd; c0_hsplit_nobound
      next => c0_hstraight; exact hDoSD (Or.inl ((hU64Eq 5 (by decide)).mp hc))
      have hnk5 := hc; clear hc; c0_hsplit_nobound
      next => c0_hstraight; exact hDoSD (Or.inr ((hU64Eq 6 (by decide)).mp hc))
      have hnk6 := hc; clear hc hDoSD
      refine wp_unroll_group fun J7 hJ7 => ?_
      have hStep7 := fun opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1 =>
        hJ7 (opos1, ()) m1
          (by c0_hstraight; exact hStep5 opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1)
      clear hJ7 hStep5; c0_hsplit_nobound
      next =>
        have hk7 := (hU64Eq 7 (by decide)).mp hc; clear hc
        exact encode_tape_kind_data_fixed_ok hCB hml hwLen hobsLen hcap hfitW hfitO hoposEq
          hoposLe htake hprefDec hndDec h24mul h24 hprefEnc hk7 hRetFail hStep7
      have hnk7 := hc; clear hc; c0_hsplit_nobound
      next =>
        have hSpec := encodeTapeNode_opt (wbs := wbs) (av := av) (bv := bv)
          ((hU64Eq 9 (by decide)).mp hc)
        clear hc; c0_hsplit_nobound
        · have hgt : 1 < av.toNat := hc; clear hc; c0_hstraight
          exact encode_tape_flag_gt1_fail hml hobsLen hprefDec hndDec h24mul h24 hSpec hgt hRetFail
        · have hflLe1 : av.toNat ≤ 1 := Nat.le_of_not_lt hc; clear hc; c0_hsplit_nobound
          · have hcapB : obs.length ≤ opos.toNat := hcap ▸ hc; clear hc; c0_hstraight
            exact encode_tape_flag_cap_fail hml hobsLen hoposEq hprefDec hndDec h24mul h24
              hprefEnc hSpec hcapB hRetFail
          · have hopLt : opos.toNat < obs.length := Nat.lt_of_not_le (hcap ▸ hc); clear hc
            c0_hstraight
            exact encode_tape_store_flag_ok hml hobsLen hfitO hoposEq htake hSpec hflLe1 hopLt
              (by dsimp only [Arg.val]; try rw [BitVec.mul_one]
                  exact congrArg (out + ·) (bv64_ofNat_toNat opos).symm) hStep7
      have hnk9 := hc; clear hc; c0_hstraight
      exact hFailNone (encode_tape_invalid_none hk0 hnk1 hnk2 hnk3 hnk4 hnk5 hnk6 hnk7 hk8
        hnk9 hk10 hnk11 hk12 hk13 hnk14)
    · change ¬ (24 ≤ (2 ^ 64 - toff.toNat + tapeBytes.toNat) % 2 ^ 64) at hc
      rw [← BitVec.toNat_sub, bv64_sub_toNat_of tapeBytes htLen toff htoffLe] at hc
      have hlt24 : tbs.length - toff.toNat < 24 := Nat.lt_of_not_le hc; clear hc
      c0_hsplit_nobound
      · have hne' : toff.toNat ≠ tbs.length :=
          fun h => hc (BitVec.eq_of_toNat_eq (by rw [htLen, h]))
        clear hc; c0_hstraight
        have hmodNe : tbs.length % 24 ≠ 0 := fun hm0 => by
          have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero htoffMod)
          have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm0)
          have hpos : 0 < tbs.length - toff.toNat :=
            Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne htoffLe hne')
          have hdvd : 24 ∣ tbs.length - toff.toNat := by
            rw [← h2, ← h1, ← Nat.mul_sub]; exact Nat.dvd_mul_right 24 _
          exact Nat.not_lt_of_ge (Nat.le_of_dvd hpos hdvd) hlt24
        refine hRetFail obs' ml hobsLen hml fun nodes _ hdec _ _ => ?_
        unfold decodeTapeBytes at hdec
        simp only [toBA_size, beq_false_of_ne hmodNe, Bool.false_eq_true, ↓reduceIte] at hdec
        cases hdec
      · have heq' : toff.toNat = tbs.length := by rw [← htLen, hc]
        clear hc; c0_hstraight
        have hdecB : decodeTapeBytes (toBA tbs) = some pref := by
          unfold decodeTapeBytes
          simp only [toBA_size, ← heq', htoffMod, beq_self_eq_true, ↓reduceIte, hprefDec]; rfl
        refine hQ opos obs' ml hobsLen hml (fun _ => ⟨pref, pEnc, hdecB, hprefEnc, hoposEq,
            hobsLen.symm ▸ hoposEq ▸ hoposLe, hoposEq ▸ htake⟩) fun nodes enc hdec henc _ => ?_
        rw [hdecB, Option.some.injEq] at hdec; subst hdec
        rw [hprefEnc, Option.some.injEq] at henc; subst henc
        exact ⟨BitVec.eq_of_toNat_eq (by
          rw [hoposEq, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (hoposEq ▸ hoposLe)
                (Nat.lt_trans hfitO (by decide)))]),
          hoposEq ▸ htake⟩

end LeanQbe.T.Frontend.Bare.Vm
