/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.EmitLemmasBase
import LeanQbe.T.FastInterp.WordLemmas
import LeanQbe.T.FastInterp.WordDescrLemmas
import LeanQbe.T.FastInterp.OpSimLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas

/-!
# Wide-Arithmetic and Division Emission Soundness (`EmitLemmasWideDiv`)

Proves per-opcode emission soundness:
* `emitOp_{addc,subb,umulw,smulw}_sound` (`0 ≤ n ≤ 64`).
* `emitOp_{udiv,urem,sdiv,srem,udiv0,sdiv0}_sound` (1:1 onto RB64's FI-aligned
  division intrinsics).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## Pure-Kernel Arithmetic & Frame Micro-Kit -/

private theorem le_of_add {a k b : Nat} (h : a + k ≤ b) : a ≤ b :=
  Nat.le_trans (Nat.le_add_right a k) h

private theorem lt_of_add {a k b : Nat} (h : a + k ≤ b) (hk : 1 ≤ k := by decide) : a < b :=
  Nat.le_trans (Nat.add_le_add_left hk a) h

private theorem add_lt_of_add {a k m b : Nat} (h : a + m ≤ b) (hkm : k < m := by decide) :
    a + k < b :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkm a) h

private theorem add_le_of_add {a k m b : Nat} (h : a + m ≤ b) (hkm : k ≤ m := by decide) :
    a + k ≤ b :=
  Nat.le_trans (Nat.add_le_add_left hkm a) h

private theorem u16_eq_of_lt {k b : Nat} (hk : k < b) (h65 : b < 65536) :
    (UInt16.ofNat k).toNat = k :=
  u16_toNat_ofNat_lt (Nat.lt_trans hk h65)

private theorem fset_ne_lt {f : List UInt64} {s : Slot} {k a : Nat} (v : UInt64)
    (hs : a ≤ s.toNat) (hk : k < a) : (AVM.frameSet f s v)[k]? = f[k]? :=
  frameSet_getElem?_ne v (Nat.ne_of_gt (Nat.lt_of_lt_of_le hk hs))

private theorem fset_self_at {f : List UInt64} {s : Slot} {i n : Nat} (v : UInt64)
    (hsi : s.toNat = i) (hlen : f.length = n) (hi : i < n) :
    (AVM.frameSet f s v)[i]? = some v := by
  rw [← hsi]; exact frameSet_getElem?_self v (hlen.symm ▸ hsi.symm ▸ hi)

private theorem fg_self_eq {f : List UInt64} {s : Slot} {i n : Nat} (v : UInt64)
    (hsi : s.toNat = i) (hlen : f.length = n) (hi : i < n) :
    AVM.frameGet (AVM.frameSet f s v) s = v :=
  frameGet_frameSet_self v (hlen.symm ▸ hsi.symm ▸ hi)

private theorem fset_len {f : List UInt64} {s : Slot} {v : UInt64} {n : Nat}
    (h : f.length = n) : (AVM.frameSet f s v).length = n := by
  rw [frameSet_length, h]

private theorem ne_of_eq_lt {a b x y : Nat} (ha : a = x) (hb : b = y) (hxy : x < y) : a ≠ b :=
  ha ▸ hb ▸ Nat.ne_of_lt hxy

private theorem ne_of_eq_gt {a b x y : Nat} (ha : a = x) (hb : b = y) (hxy : y < x) : a ≠ b :=
  ha ▸ hb ▸ Nat.ne_of_gt hxy

private theorem add_imm1_le {a k m b c : Nat} (hc : c ≤ 1) (h : a + m ≤ b)
    (hkm : k + 1 ≤ m := by decide) : a + k + c ≤ b :=
  Nat.le_trans (Nat.add_le_add_left hc (a + k))
    (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hkm a) h)

private theorem add_imm2_le {a k m b c1 c2 : Nat} (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1) (h : a + m ≤ b)
    (hkm : k + 2 ≤ m := by decide) : a + k + c1 + c2 ≤ b :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hc1 (a + k)) hc2)
    (Nat.le_trans (by rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left hkm a) h)

private theorem add_imm3_le {a k m b c1 c2 c3 : Nat} (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 1)
    (h : a + m ≤ b) (hkm : k + 3 ≤ m := by decide) : a + k + c1 + c2 + c3 ≤ b :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hc1 (a + k)) hc2) hc3)
    (Nat.le_trans (by
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left hkm a) h)

private theorem mat_slot_ne_of_between {vs : List ((t : Ty) × Val t)} {f : List UInt64}
    {sc numSlots k : Nat} {d : Slot} {t : Ty} {a : Arg K t} {v : Val t}
    (hd : d.toNat = k) (hrel : EnvRel vs f) (h65 : numSlots < 65536) (hvs_ns : vs.length ≤ numSlots)
    (hsc_ns : sc < numSlots) (ha : evalArg vs a = some v) (hk_ge : vs.length ≤ k) (hk_lt : k < sc) :
    d.toNat ≠ (QbeToRB64.materializeArg vs.length sc a).2.1.toNat := by
  rw [hd]
  cases a with
  | var i =>
    have hilt := (envRel_evalArg hrel (Nat.lt_of_le_of_lt hvs_ns h65) ha).2
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hilt hk_ge)
  | imm _ =>
    dsimp only [QbeToRB64.materializeArg]
    rw [u16_toNat_ofNat_lt (Nat.lt_trans hsc_ns h65)]
    exact Nat.ne_of_lt hk_lt

private theorem u8_ne_64 {n : Nat} (hn : n < 64) : (UInt8.ofNat n == 64) = false := by
  apply beq_false_of_ne; intro h
  have h1 := congrArg UInt8.toNat h
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))] at h1
  exact Nat.ne_of_lt hn h1

/-! ## Word Identities for Wide Ops -/

private theorem bool_cmpi1_zero (c : Bool) :
    evalCmp 1 Width.w64.shift (encVal (t := .bool) c) 0 = encVal (t := .bool) c := by
  cases c <;> decide

private theorem addc_shr_eq_cout {n : Nat} (_hn0 : 0 < n) (hn : n < 64)
    (va vb : BitVec n) (vc : Bool) :
    ((encVal (t := .bits n) va + encVal (t := .bits n) vb + encVal (t := .bool) vc) >>>
      UInt64.ofNat n) =
      if (encVal (t := .bits n) va + encVal (t := .bits n) vb + encVal (t := .bool) vc) >
        widthMask n then 1 else 0 := by
  have hn64 : n ≤ 64 := Nat.le_of_lt hn
  have ha : (encVal (t := .bits n) va).toNat < 2 ^ n := by
    rw [encVal_bits_toNat hn64]; exact va.isLt
  have hb : (encVal (t := .bits n) vb).toNat < 2 ^ n := by
    rw [encVal_bits_toNat hn64]; exact vb.isLt
  have hc : (encVal (t := .bool) vc).toNat ≤ 1 := by cases vc <;> decide
  have h2n : 2 ^ n ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hn)
  have hp : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)
  have h2_64 : 2 ^ 63 + 2 ^ 63 = 2 ^ 64 := by decide
  have hab_lt : (encVal (t := .bits n) va).toNat + (encVal (t := .bits n) vb).toNat < 2 ^ 64 :=
    h2_64 ▸ Nat.add_lt_add (Nat.lt_of_lt_of_le ha h2n) (Nat.lt_of_lt_of_le hb h2n)
  have h2n_sum : (encVal (t := .bits n) va).toNat + (encVal (t := .bits n) vb).toNat +
      (encVal (t := .bool) vc).toNat < 2 * 2 ^ n := by
    have ha1 : (encVal (t := .bits n) va).toNat + 1 ≤ 2 ^ n := ha
    have hsum1 : (encVal (t := .bits n) va).toNat + (encVal (t := .bool) vc).toNat ≤ 2 ^ n :=
      Nat.le_trans (Nat.add_le_add_left hc _) ha1
    have hsum2 := Nat.add_lt_add_left hb
      ((encVal (t := .bits n) va).toNat + (encVal (t := .bool) vc).toNat)
    rw [Nat.two_mul]
    have hcomm : (encVal (t := .bits n) va).toNat + (encVal (t := .bits n) vb).toNat +
        (encVal (t := .bool) vc).toNat =
        (encVal (t := .bits n) va).toNat + (encVal (t := .bool) vc).toNat +
        (encVal (t := .bits n) vb).toNat := Nat.add_right_comm _ _ _
    rw [hcomm]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) (Nat.add_le_add_right hsum1 _)
  have habc_lt : (encVal (t := .bits n) va).toNat + (encVal (t := .bits n) vb).toNat +
      (encVal (t := .bool) vc).toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le h2n_sum
      (Nat.le_trans (Nat.mul_le_mul_left 2 h2n) (by decide : 2 * 2 ^ 63 ≤ 2 ^ 64))
  have hs : (encVal (t := .bits n) va + encVal (t := .bits n) vb + encVal (t := .bool) vc).toNat =
      (encVal (t := .bits n) va).toNat + (encVal (t := .bits n) vb).toNat +
        (encVal (t := .bool) vc).toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt hab_lt, Nat.mod_eq_of_lt habc_lt]
  have hm : (widthMask n).toNat = 2 ^ n - 1 := by
    rw [widthMask_eq_mask64 hn64, mask64_toNat hn64]
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide) : n < 2 ^ 64),
    Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]
  by_cases hgt : (encVal (t := .bits n) va + encVal (t := .bits n) vb + encVal (t := .bool) vc) >
      widthMask n
  · simp only [hgt, ↓reduceIte, UInt64.toNat_one]
    have hge : 2 ^ n ≤ (encVal (t := .bits n) va + encVal (t := .bits n) vb +
        encVal (t := .bool) vc).toNat := by
      have hlt' : (widthMask n).toNat < (encVal (t := .bits n) va + encVal (t := .bits n) vb +
          encVal (t := .bool) vc).toNat := UInt64.lt_iff_toNat_lt.mp hgt
      rw [hm] at hlt'
      have hsub : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel hp
      exact hsub ▸ hlt'
    have hlt2 : (encVal (t := .bits n) va + encVal (t := .bits n) vb +
        encVal (t := .bool) vc).toNat < 2 * 2 ^ n := hs.symm ▸ h2n_sum
    have hdiv1 : 1 ≤ (encVal (t := .bits n) va + encVal (t := .bits n) vb +
        encVal (t := .bool) vc).toNat / 2 ^ n := Nat.div_pos hge hp
    have hdiv2 : (encVal (t := .bits n) va + encVal (t := .bits n) vb +
        encVal (t := .bool) vc).toNat / 2 ^ n < 2 :=
      (Nat.div_lt_iff_lt_mul hp).mpr hlt2
    exact Nat.le_antisymm (Nat.le_of_lt_succ hdiv2) hdiv1
  · simp only [hgt, ↓reduceIte, UInt64.toNat_zero]
    have hlt : (encVal (t := .bits n) va + encVal (t := .bits n) vb +
        encVal (t := .bool) vc).toNat < 2 ^ n := by
      have hnge : ¬ ((widthMask n).toNat < (encVal (t := .bits n) va + encVal (t := .bits n) vb +
          encVal (t := .bool) vc).toNat) := fun h => hgt (UInt64.lt_iff_toNat_lt.mpr h)
      rw [hm] at hnge
      have hle : (encVal (t := .bits n) va + encVal (t := .bits n) vb +
          encVal (t := .bool) vc).toNat ≤ 2 ^ n - 1 := Nat.le_of_not_lt hnge
      exact Nat.lt_of_le_of_lt hle (Nat.sub_lt hp (by decide))
    exact Nat.div_eq_of_lt hlt

private theorem evalSrai64_63_eq (x : UInt64) :
    evalSrai64 63 x = if x.toInt64 < 0 then RB64.mask64 else 0 := by
  dsimp only [evalSrai64]
  rw [show ((63 : UInt8) &&& 63).toUInt64.toInt64 = (63 : Int64) by decide]
  have hneg : (x.toInt64 < 0) ↔ x.toBitVec.msb = true := by
    rw [Int64.lt_iff_toInt_lt, show (0 : Int64).toInt = 0 by decide,
      ← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, BitVec.msb_eq_toInt]
    exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Int64.toBitVec_toUInt64, Int64.toBitVec_shiftRight, UInt64.toBitVec_toInt64]
  have h63 : (63 : Int64).toBitVec.smod (64 : BitVec 64) = BitVec.ofNat 64 63 := by decide
  rw [h63]
  dsimp only [BitVec.sshiftRight']
  rw [show (BitVec.ofNat 64 63).toNat = 63 by decide, BitVec.getLsbD_eq_getElem hi,
    BitVec.getElem_sshiftRight]
  have hbit : (if h : 63 + i < 64 then x.toBitVec[63 + i] else x.toBitVec.msb) =
      x.toBitVec.msb := by
    by_cases hi0 : i = 0
    · subst hi0
      simp only [show 63 + 0 < 64 by decide, ↓reduceDIte]
      rw [BitVec.msb_eq_getLsbD_last, ← BitVec.getLsbD_eq_getElem (by decide : 63 < 64)]
    · have hge : ¬ (63 + i < 64) :=
        Nat.not_lt_of_ge (Nat.add_le_add_left (Nat.pos_of_ne_zero hi0) 63)
      simp only [hge, ↓reduceDIte]
  rw [hbit]
  by_cases hn : x.toInt64 < 0
  · simp only [hn, ↓reduceIte, hneg.mp hn]
    rw [show RB64.mask64.toBitVec = BitVec.allOnes 64 by decide, BitVec.getLsbD_allOnes]
    simp [hi]
  · have hmsb : x.toBitVec.msb = false := Bool.eq_false_iff.mpr (fun h => hn (hneg.mpr h))
    simp [hn, hmsb]

private theorem u64_and_mask_cond (y : UInt64) (p : Prop) [Decidable p] :
    y &&& (if p then RB64.mask64 else 0) = if p then y else 0 := by
  by_cases h : p
  · simp [h, u64_and_mask64]
  · simp [h]

/-! ## `addc` and `subb` Soundness -/

public theorem emitOp_addc_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (n : Nat) (a b : Arg K (.bits n)) (c : Arg K .bool) (r : Tup Val [.bits n, .bool])
    (hsup : opRB64Supported (.addc n) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitOp vs.length ⟨.addc n, (a, b, c, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.addc n, (a, b, c, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.addc n, (a, b, c, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.addc n, (a, b, c,
        ())⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.addc n, (a, b, c,
            ())⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 2 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.addc n) (a, b, c, ()) r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim (.addc n) (opRB64Supported_eq (.addc n) ▸ hsup) xs r hceval
  rcases xs with ⟨va, vb, vc, ⟨⟩⟩; rcases r with ⟨r0, r1, ⟨⟩⟩
  rcases evalArgs_three hxs with ⟨ha, hb, hc0⟩
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_addc] at hreq
  have hf : evalAddc (UInt8.ofNat n) (widthMask n) (encVal va) (encVal vb) (encVal vc) =
      (encVal r0, encVal r1) := by
    rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc,
      evalAddc_eq_addcWord hsup va vb vc]
    exact Prod.ext hsim.1 hsim.2.1
  let code : List RB64.Instr :=
    let d0 := UInt16.ofNat vs.length
    let d1 := UInt16.ofNat (vs.length + 1)
    if n == 64 then QbeToRB64.emitTern2 vs.length a b c .addc
    else if n == 0 then
      let (pre, sc, _) := QbeToRB64.materializeArg vs.length (vs.length + 2) c
      pre ++ [.movi d0 0, .opt (.cmpi 1 d1 sc 0 .w64)]
    else
      let (pre0, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 2) a
      let (pre1, sb, sc2) := QbeToRB64.materializeArg vs.length sc1 b
      let (pre2, sc, _) := QbeToRB64.materializeArg vs.length sc2 c
      pre0 ++ pre1 ++ pre2 ++ [.opt (.cmpi 1 d1 sc 0 .w64), .add d0 sa sb, .add d0 d0 d1,
        .srli d1 d0 (UInt8.ofNat n), .andi d0 d0 (widthMask n)]
  change RB64.CodeSliceAt R.code s.pc code at hcode
  change ∃ frame', RB64.ReachIn R code.length s
    { s with pc := s.pc + code.length, frame := frame' } ∧ _
  dsimp only [code] at hcode ⊢
  by_cases hn64 : n = 64
  · subst hn64
    simp only [beq_self_eq_true, ↓reduceIte] at hreq hcode ⊢
    rw [widthMask_64] at hf
    rcases reachIn_emitTern2_val h65 s vs a b c va vb vc (encVal r0) (encVal r1) .addc
        (fun st _ _ _ _ _ hg hg0 hg1 hg2 => by
          have hs := step_of_codeAt_addc hg
          rw [hg0, hg1, hg2, show (64 : UInt8) = UInt8.ofNat 64 from rfl, hf] at hs; exact hs)
        hcode hrel hreq hlen ha hb hc0 with ⟨f, hr, hflen, hpres, hv0, hv1⟩
    have hreq2 : vs.length + 2 ≤ info.numSlots.toNat := add_le_of_add hreq (by decide)
    exact ⟨f, hr, hflen, hreq2,
      envRel_push2 hrel (hflen.trans hlen.symm) (hlen.symm ▸ hreq2)
        (Nat.lt_trans (add_lt_of_add hreq (by decide : 1 < 3)) h65) hpres r0 r1 hv0 hv1, hpres⟩
  · have hne64 : (n == 64) = false := beq_false_of_ne hn64
    simp only [hne64, Bool.false_eq_true, ↓reduceIte] at hreq hcode ⊢
    have hvs_lt : vs.length < info.numSlots.toNat := lt_of_add hreq
    have hvs1_lt : vs.length + 1 < info.numSlots.toNat := add_lt_of_add hreq (by decide : 1 < 5)
    have hvs2_lt : vs.length + 2 < info.numSlots.toNat := add_lt_of_add hreq (by decide : 2 < 5)
    have hreq2 : vs.length + 2 ≤ info.numSlots.toNat := add_le_of_add hreq (by decide)
    let d0 := UInt16.ofNat vs.length
    let d1 := UInt16.ofNat (vs.length + 1)
    have hd0 : d0.toNat = vs.length := u16_eq_of_lt hvs_lt h65
    have hd1 : d1.toNat = vs.length + 1 := u16_eq_of_lt hvs1_lt h65
    have hd0_ge : vs.length ≤ d0.toNat := hd0 ▸ Nat.le_refl _
    have hd1_ge : vs.length ≤ d1.toNat := hd1 ▸ Nat.le_succ _
    have hd01 : d0.toNat ≠ d1.toNat := ne_of_eq_lt hd0 hd1 (Nat.lt_succ_self _)
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hcc := argImmCost_le_one c
      let m := QbeToRB64.materializeArg vs.length (vs.length + 2) c
      rcases reachIn_materializeArg (codeSliceAt_append_left hcode) hrel hc0
          (Nat.le_add_right _ 2) (add_imm1_le hcc hreq (by decide)) h65 hlen with
        ⟨f1, hr1, hflen1, _, hpres1, hgc, _, _⟩
      rcases codeSliceAt_cons.mp (codeSliceAt_append_right hcode) with ⟨hg0, hc1⟩
      have hg1 := codeSliceAt_singleton_get hc1
      have hr0 : encVal r0 = 0 := bv0_encVal_eq_zero r0
      have hr1_eq : encVal r1 = encVal vc := by
        dsimp only [evalAddc] at hf
        have h2 := congrArg Prod.snd hf
        dsimp only at h2
        rw [bv0_encVal_eq_zero va, bv0_encVal_eq_zero vb] at h2
        rw [← h2]; cases vc <;> decide
      let s1 : AVM.State := { s with pc := s.pc + m.1.length, frame := f1 }
      have hs0 := step_of_codeAt_movi (s := s1) hg0
      rw [← hr0] at hs0
      let f2 := AVM.frameSet f1 d0 (encVal r0)
      let s2 : AVM.State := { s1 with pc := s1.pc + 1, frame := f2 }
      have hne_d0_sc : d0.toNat ≠ m.2.1.toNat :=
        mat_slot_ne_of_between hd0 hrel h65 (Nat.le_of_lt hvs_lt) hvs2_lt hc0
          (Nat.le_refl _) (Nat.lt_add_of_pos_right (by decide))
      have hs1 := step_of_codeAt_cmpi (s := s2) (by simpa only [s2, s1, Nat.add_assoc] using hg1)
      have hgc2 : AVM.frameGet f2 m.2.1 = encVal vc := by rw [frameGet_frameSet_ne _ hne_d0_sc, hgc]
      rw [show s2.frame = f2 from rfl, hgc2, bool_cmpi1_zero, ← hr1_eq] at hs1
      let f3 := AVM.frameSet f2 d1 (encVal r1)
      have hflen2 : f2.length = info.numSlots.toNat := fset_len hflen1
      have hflen3 : f3.length = info.numSlots.toNat := fset_len hflen2
      have hrAll := reachIn_trans hr1 (reachIn_trans (reachIn_step hs0) (reachIn_step hs1))
      have hpres3 : ∀ k, k < vs.length → f3[k]? = s.frame[k]? := fun k hk =>
        (fset_ne_lt _ hd1_ge hk).trans ((fset_ne_lt _ hd0_ge hk).trans
          (hpres1 k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 2))))
      have hv0 : f3[vs.length]? = some (encVal r0) := by
        rw [frameSet_getElem?_ne _ (hd0 ▸ hd01.symm)]
        exact fset_self_at _ hd0 hflen1 hvs_lt
      have hv1 : f3[vs.length + 1]? = some (encVal r1) := fset_self_at _ hd1 hflen2 hvs1_lt
      simp only [List.length_append, List.length_cons, List.length_nil]
      exact ⟨f3, by simpa only [s2, s1, Nat.add_assoc] using hrAll, hflen3, hreq2,
        envRel_push2 hrel (hflen3.trans hlen.symm) (hlen.symm ▸ hreq2)
          (Nat.lt_trans hvs1_lt h65) hpres3 r0 r1 hv0 hv1,
        hpres3⟩
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hnlt64 : n < 64 := Nat.lt_of_le_of_ne hsup hn64
      have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      have hca := argImmCost_le_one a
      have hcb := argImmCost_le_one b
      have hcc := argImmCost_le_one c
      let m0 := QbeToRB64.materializeArg vs.length (vs.length + 2) a
      let m1 := QbeToRB64.materializeArg vs.length m0.2.2 b
      let m2 := QbeToRB64.materializeArg vs.length m1.2.2 c
      have hcode' : RB64.CodeSliceAt R.code s.pc ((m0.1 ++ m1.1 ++ m2.1) ++
          [.opt (.cmpi 1 d1 m2.2.1 0 .w64), .add d0 m0.2.1 m1.2.1, .add d0 d0 d1,
           .srli d1 d0 (UInt8.ofNat n), .andi d0 d0 (widthMask n)]) := by
        simpa only [List.append_assoc] using hcode
      rcases reachIn_mat3 a b c va vb vc (codeSliceAt_append_left hcode') hrel ha hb hc0
          (Nat.le_add_right _ 2) (add_imm3_le hca hcb hcc hreq (by decide)) h65 hlen with
        ⟨f3, hr3, hflen3, _, hpres3, hga, hgb, hgc, _, _, _, _⟩
      have hsc0 : m0.2.2 = vs.length + 2 + argImmCost a := materializeArg_nextScratch _ _ _
      have hsc0_lt : m0.2.2 < info.numSlots.toNat :=
        hsc0.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_left hca _)
          (by rw [Nat.add_assoc]; exact add_lt_of_add hreq (by decide : 3 < 5))
      have hne_d1_a : d1.toNat ≠ m0.2.1.toNat :=
        mat_slot_ne_of_between hd1 hrel h65 (Nat.le_of_lt hvs_lt) hvs2_lt ha
          (Nat.le_succ _) (Nat.lt_succ_self _)
      have hne_d1_b : d1.toNat ≠ m1.2.1.toNat :=
        mat_slot_ne_of_between hd1 hrel h65 (Nat.le_of_lt hvs_lt) hsc0_lt hb
          (Nat.le_succ _)
          (hsc0.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))
      have hcTail := codeSliceAt_append_right hcode'
      rw [List.length_append, List.length_append] at hcTail
      rcases codeSliceAt_cons.mp hcTail with ⟨hg0, hc1⟩
      rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
      rcases codeSliceAt_cons.mp hc2 with ⟨hg2, hc3⟩
      rcases codeSliceAt_cons.mp hc3 with ⟨hg3, hc4⟩
      have hg4 := codeSliceAt_singleton_get hc4
      let s3 : AVM.State := { s with pc :=
        s.pc + (m0.1.length + m1.1.length + m2.1.length), frame := f3 }
      have hs0 := step_of_codeAt_cmpi (s := s3) hg0
      rw [show s3.frame = f3 from rfl, hgc, bool_cmpi1_zero] at hs0
      let f5 := AVM.frameSet f3 d1 (encVal vc)
      let s5 : AVM.State := { s3 with pc := s3.pc + 1, frame := f5 }
      have hflen5 : f5.length = info.numSlots.toNat := fset_len hflen3
      have hs2 := step_of_codeAt_add (s := s5) (by simpa only [s5, s3, Nat.add_assoc] using hg1)
      have hga5 : AVM.frameGet f5 m0.2.1 = encVal va := by
        rw [frameGet_frameSet_ne _ hne_d1_a, hga]
      have hgb5 : AVM.frameGet f5 m1.2.1 = encVal vb := by
        rw [frameGet_frameSet_ne _ hne_d1_b, hgb]
      rw [show s5.frame = f5 from rfl, hga5, hgb5] at hs2
      let f6 := AVM.frameSet f5 d0 (encVal va + encVal vb)
      let s6 : AVM.State := { s5 with pc := s5.pc + 1, frame := f6 }
      have hflen6 : f6.length = info.numSlots.toNat := fset_len hflen5
      have hs3 := step_of_codeAt_add (s := s6) (by simpa only [s6, s5, s3, Nat.add_assoc] using hg2)
      have hd0_6 : AVM.frameGet f6 d0 = encVal va + encVal vb := fg_self_eq _ hd0 hflen5 hvs_lt
      have hd1_6 : AVM.frameGet f6 d1 = encVal vc := by
        rw [frameGet_frameSet_ne _ hd01]
        exact fg_self_eq _ hd1 hflen3 hvs1_lt
      rw [show s6.frame = f6 from rfl, hd0_6, hd1_6] at hs3
      let sum := encVal va + encVal vb + encVal vc
      let f7 := AVM.frameSet f6 d0 sum
      let s7 : AVM.State := { s6 with pc := s6.pc + 1, frame := f7 }
      have hflen7 : f7.length = info.numSlots.toNat := fset_len hflen6
      have hs4 := step_of_codeAt_srli (s := s7)
        (by simpa only [s7, s6, s5, s3, Nat.add_assoc] using hg3)
      have hd0_7 : AVM.frameGet f7 d0 = sum := fg_self_eq _ hd0 hflen6 hvs_lt
      have haddc_ne64 : (UInt8.ofNat n == 64) = false := u8_ne_64 hnlt64
      have hcin : (if encVal (t := .bool) vc != 0 then (1 : UInt64) else 0) = encVal vc := by
        cases vc <;> decide
      have hpair : (sum &&& widthMask n, sum >>> UInt64.ofNat n) = (encVal r0, encVal r1) := by
        rw [← hf]; dsimp only [evalAddc, sum]
        rw [hcin, haddc_ne64]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext rfl (addc_shr_eq_cout hpos hnlt64 va vb vc)
      have hr0_eq : sum &&& widthMask n = encVal r0 := congrArg Prod.fst hpair
      have hr1_eq : sum >>> UInt64.ofNat n = encVal r1 := congrArg Prod.snd hpair
      rw [show s7.frame = f7 from rfl, hd0_7, u8_and63_ofNat_toUInt64 hnlt64, hr1_eq] at hs4
      let f8 := AVM.frameSet f7 d1 (encVal r1)
      let s8 : AVM.State := { s7 with pc := s7.pc + 1, frame := f8 }
      have hflen8 : f8.length = info.numSlots.toNat := fset_len hflen7
      have hs5 := step_of_codeAt_andi (s := s8)
        (by simpa only [s8, s7, s6, s5, s3, Nat.add_assoc] using hg4)
      have hd0_8 : AVM.frameGet f8 d0 = sum := by
        rw [frameGet_frameSet_ne _ hd01.symm, hd0_7]
      rw [show s8.frame = f8 from rfl, hd0_8, hr0_eq] at hs5
      let f9 := AVM.frameSet f8 d0 (encVal r0)
      have hflen9 : f9.length = info.numSlots.toNat := fset_len hflen8
      have hrAll := reachIn_trans hr3 (reachIn_trans (reachIn_step hs0)
        (reachIn_trans (reachIn_step hs2)
          (reachIn_trans (reachIn_step hs3)
            (reachIn_trans (reachIn_step hs4) (reachIn_step hs5)))))
      have hpres9 : ∀ k, k < vs.length → f9[k]? = s.frame[k]? := fun k hk =>
        (fset_ne_lt _ hd0_ge hk).trans ((fset_ne_lt _ hd1_ge hk).trans
          ((fset_ne_lt _ hd0_ge hk).trans ((fset_ne_lt _ hd0_ge hk).trans
            ((fset_ne_lt _ hd1_ge hk).trans
              (hpres3 k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 2)))))))
      have hv0 : f9[vs.length]? = some (encVal r0) := fset_self_at _ hd0 hflen8 hvs_lt
      have hv1 : f9[vs.length + 1]? = some (encVal r1) := by
        rw [frameSet_getElem?_ne _ (hd1 ▸ hd01)]
        exact fset_self_at _ hd1 hflen7 hvs1_lt
      simp only [List.length_append, List.length_cons, List.length_nil, ← Nat.add_assoc]
      exact ⟨f9, by simpa only [s8, s7, s6, s5, s3, Nat.add_assoc] using hrAll, hflen9, hreq2,
        envRel_push2 hrel (hflen9.trans hlen.symm) (hlen.symm ▸ hreq2)
          (Nat.lt_trans hvs1_lt h65) hpres9 r0 r1 hv0 hv1,
        hpres9⟩

public theorem emitOp_subb_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (n : Nat) (a b : Arg K (.bits n)) (c : Arg K .bool) (r : Tup Val [.bits n, .bool])
    (hsup : opRB64Supported (.subb n) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitOp vs.length ⟨.subb n, (a, b, c, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.subb n, (a, b, c, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.subb n, (a, b, c, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.subb n, (a, b, c,
        ())⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.subb n, (a, b, c,
            ())⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 2 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.subb n) (a, b, c, ()) r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim (.subb n) (opRB64Supported_eq (.subb n) ▸ hsup) xs r hceval
  rcases xs with ⟨va, vb, vc, ⟨⟩⟩; rcases r with ⟨r0, r1, ⟨⟩⟩
  rcases evalArgs_three hxs with ⟨ha, hb, hc0⟩
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_subb] at hreq
  have hf : evalSubb (widthMask n) (encVal va) (encVal vb) (encVal vc) =
      (encVal r0, encVal r1) := by
    rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc,
      evalSubb_eq_subbWord hsup va vb vc]
    exact Prod.ext hsim.1 hsim.2.1
  let code : List RB64.Instr :=
    let d0 := UInt16.ofNat vs.length
    let d1 := UInt16.ofNat (vs.length + 1)
    if n == 64 then QbeToRB64.emitTern2 vs.length a b c .subb
    else if n == 0 then
      let (pre, sc, _) := QbeToRB64.materializeArg vs.length (vs.length + 2) c
      pre ++ [.movi d0 0, .opt (.cmpi 1 d1 sc 0 .w64)]
    else QbeToRB64.emitTern2 vs.length a b c .subb ++ [.andi d0 d0 (widthMask n)]
  change RB64.CodeSliceAt R.code s.pc code at hcode
  change ∃ frame', RB64.ReachIn R code.length s
    { s with pc := s.pc + code.length, frame := frame' } ∧ _
  dsimp only [code] at hcode ⊢
  have hvs_lt : vs.length < info.numSlots.toNat := lt_of_add hreq
  have hvs1_lt : vs.length + 1 < info.numSlots.toNat := add_lt_of_add hreq (by decide : 1 < 3)
  have hvs2_lt : vs.length + 2 < info.numSlots.toNat := hreq
  have hreq2 : vs.length + 2 ≤ info.numSlots.toNat := add_le_of_add hreq (by decide)
  let d0 := UInt16.ofNat vs.length
  let d1 := UInt16.ofNat (vs.length + 1)
  have hd0 : d0.toNat = vs.length := u16_eq_of_lt hvs_lt h65
  have hd1 : d1.toNat = vs.length + 1 := u16_eq_of_lt hvs1_lt h65
  have hd0_ge : vs.length ≤ d0.toNat := hd0 ▸ Nat.le_refl _
  have hd1_ge : vs.length ≤ d1.toNat := hd1 ▸ Nat.le_succ _
  have hd01 : d0.toNat ≠ d1.toNat := ne_of_eq_lt hd0 hd1 (Nat.lt_succ_self _)
  by_cases hn64 : n = 64
  · subst hn64
    simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
    rw [widthMask_64] at hf
    rcases reachIn_emitTern2_val h65 s vs a b c va vb vc (encVal r0) (encVal r1) .subb
        (fun st _ _ _ _ _ hg hg0 hg1 hg2 => by
          have hs := step_of_codeAt_subb hg; rw [hg0, hg1, hg2, hf] at hs; exact hs)
        hcode hrel hreq hlen ha hb hc0 with ⟨f, hr, hflen, hpres, hv0, hv1⟩
    exact ⟨f, hr, hflen, hreq2,
      envRel_push2 hrel (hflen.trans hlen.symm) (hlen.symm ▸ hreq2)
        (Nat.lt_trans hvs1_lt h65) hpres r0 r1 hv0 hv1, hpres⟩
  · have hne64 : (n == 64) = false := beq_false_of_ne hn64
    simp only [hne64, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hcc := argImmCost_le_one c
      let m := QbeToRB64.materializeArg vs.length (vs.length + 2) c
      rcases reachIn_materializeArg (codeSliceAt_append_left hcode) hrel hc0
          (Nat.le_add_right _ 2) (add_imm1_le hcc hreq (by decide)) h65 hlen with
        ⟨f1, hr1, hflen1, _, hpres1, hgc, _, _⟩
      rcases codeSliceAt_cons.mp (codeSliceAt_append_right hcode) with ⟨hg0, hc1⟩
      have hg1 := codeSliceAt_singleton_get hc1
      have hr0 : encVal r0 = 0 := bv0_encVal_eq_zero r0
      have hr1_eq : encVal r1 = encVal vc := by
        dsimp only [evalSubb] at hf
        have h2 := congrArg Prod.snd hf
        dsimp only at h2
        rw [bv0_encVal_eq_zero va, bv0_encVal_eq_zero vb] at h2
        rw [← h2]; cases vc <;> decide
      let s1 : AVM.State := { s with pc := s.pc + m.1.length, frame := f1 }
      have hs0 := step_of_codeAt_movi (s := s1) hg0
      rw [← hr0] at hs0
      let f2 := AVM.frameSet f1 d0 (encVal r0)
      let s2 : AVM.State := { s1 with pc := s1.pc + 1, frame := f2 }
      have hflen2 : f2.length = info.numSlots.toNat := fset_len hflen1
      have hne_d0_sc : d0.toNat ≠ m.2.1.toNat :=
        mat_slot_ne_of_between hd0 hrel h65 (Nat.le_of_lt hvs_lt) hvs2_lt hc0
          (Nat.le_refl _) (Nat.lt_add_of_pos_right (by decide))
      have hs1 := step_of_codeAt_cmpi (s := s2) (by simpa only [s2, s1, Nat.add_assoc] using hg1)
      have hgc2 : AVM.frameGet f2 m.2.1 = encVal vc := by rw [frameGet_frameSet_ne _ hne_d0_sc, hgc]
      rw [show s2.frame = f2 from rfl, hgc2, bool_cmpi1_zero, ← hr1_eq] at hs1
      let f3 := AVM.frameSet f2 d1 (encVal r1)
      have hflen3 : f3.length = info.numSlots.toNat := fset_len hflen2
      have hrAll := reachIn_trans hr1 (reachIn_trans (reachIn_step hs0) (reachIn_step hs1))
      have hpres3 : ∀ k, k < vs.length → f3[k]? = s.frame[k]? := fun k hk =>
        (fset_ne_lt _ hd1_ge hk).trans ((fset_ne_lt _ hd0_ge hk).trans
          (hpres1 k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 2))))
      have hv0 : f3[vs.length]? = some (encVal r0) := by
        rw [frameSet_getElem?_ne _ (hd0 ▸ hd01.symm)]
        exact fset_self_at _ hd0 hflen1 hvs_lt
      have hv1 : f3[vs.length + 1]? = some (encVal r1) := fset_self_at _ hd1 hflen2 hvs1_lt
      simp only [List.length_append, List.length_cons, List.length_nil]
      exact ⟨f3, by simpa only [s2, s1, Nat.add_assoc] using hrAll, hflen3, hreq2,
        envRel_push2 hrel (hflen3.trans hlen.symm) (hlen.symm ▸ hreq2)
          (Nat.lt_trans hvs1_lt h65) hpres3 r0 r1 hv0 hv1,
        hpres3⟩
    · have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      let raw := (evalSubb RB64.mask64 (encVal va) (encVal vb) (encVal vc)).1
      have hraw_eq : evalSubb RB64.mask64 (encVal va) (encVal vb) (encVal vc) =
          (raw, encVal r1) :=
        Prod.ext rfl (by have h := congrArg Prod.snd hf; exact h)
      have hraw_mask : raw &&& widthMask n = encVal r0 := by
        have h1 := congrArg Prod.fst hf
        dsimp only [raw, evalSubb] at h1 ⊢
        rw [u64_and_mask64]; exact h1
      rcases reachIn_emitTern2_val h65 s vs a b c va vb vc raw (encVal r1) .subb
          (fun st _ _ _ _ _ hg hg0 hg1 hg2 => by
            have hs := step_of_codeAt_subb hg; rw [hg0, hg1, hg2, hraw_eq] at hs; exact hs)
          (codeSliceAt_append_left hcode) hrel hreq hlen ha hb hc0 with
        ⟨f1, hr1, hflen1, hpres1, hv0, hv1⟩
      let s1 : AVM.State :=
        { s with pc := s.pc + (QbeToRB64.emitTern2 vs.length a b c .subb).length, frame := f1 }
      have hsAnd := step_of_codeAt_andi (s := s1)
        (codeSliceAt_singleton_get (codeSliceAt_append_right hcode))
      have hd0_1 : AVM.frameGet f1 d0 = raw := frameGet_of_getElem? (by rw [hd0]; exact hv0)
      rw [show s1.frame = f1 from rfl, hd0_1, hraw_mask] at hsAnd
      let f2 := AVM.frameSet f1 d0 (encVal r0)
      have hflen2 : f2.length = info.numSlots.toNat := fset_len hflen1
      have hpres2 : ∀ k, k < vs.length → f2[k]? = s.frame[k]? := fun k hk =>
        (fset_ne_lt _ hd0_ge hk).trans (hpres1 k hk)
      have hv0' : f2[vs.length]? = some (encVal r0) := fset_self_at _ hd0 hflen1 hvs_lt
      have hv1' : f2[vs.length + 1]? = some (encVal r1) := by
        rw [frameSet_getElem?_ne _ (hd1 ▸ hd01)]; exact hv1
      rw [List.length_append, List.length_singleton]
      exact ⟨f2, by simpa only [s1, Nat.add_assoc] using reachIn_trans hr1 (reachIn_step hsAnd),
        hflen2, hreq2,
        envRel_push2 hrel (hflen2.trans hlen.symm) (hlen.symm ▸ hreq2)
          (Nat.lt_trans hvs1_lt h65) hpres2 r0 r1 hv0' hv1',
        hpres2⟩

/-! ## `umulw` and `smulw` Soundness -/

public theorem emitOp_umulw_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (n : Nat) (a b : Arg K (.bits n)) (r : Tup Val [.bits n, .bits n])
    (hsup : opRB64Supported (.umulw n) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitOp vs.length ⟨.umulw n, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.umulw n, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.umulw n, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.umulw n, (a, b,
        ())⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.umulw n, (a, b,
            ())⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 2 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.umulw n) (a, b, ()) r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim (.umulw n) (opRB64Supported_eq (.umulw n) ▸ hsup) xs r hceval
  rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨r0, r1, ⟨⟩⟩
  rcases evalArgs_two hxs with ⟨ha, hb⟩
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_umulw] at hreq
  let code : List RB64.Instr :=
    let d0 := UInt16.ofNat vs.length
    let d1 := UInt16.ofNat (vs.length + 1)
    if n == 0 then [.movi d0 0, .movi d1 0]
    else if n == 64 then QbeToRB64.emitBin2 vs.length a b .umulw
    else if n == 32 then
      let (pre1, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 2) a
      let (pre2, sb, _) := QbeToRB64.materializeArg vs.length sc1 b
      pre1 ++ pre2 ++ [.mul d0 sa sb, .srli d1 d0 32, .zextw d0 d0]
    else if n < 32 then
      let (pre1, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 2) a
      let (pre2, sb, _) := QbeToRB64.materializeArg vs.length sc1 b
      pre1 ++ pre2 ++ [.mul d0 sa sb, .srli d1 d0 (UInt8.ofNat n), .andi d0 d0 (widthMask n)]
    else
      let (pre1, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 2) a
      let (pre2, sb, sc2) := QbeToRB64.materializeArg vs.length sc1 b
      let t := UInt16.ofNat sc2
      let m := widthMask n
      pre1 ++ pre2 ++ [.umulw d0 d1 sa sb, .slli d1 d1 (UInt8.ofNat (64 - n)),
        .srli t d0 (UInt8.ofNat n), .or d1 d1 t, .andi d1 d1 m, .andi d0 d0 m]
  change RB64.CodeSliceAt R.code s.pc code at hcode
  change ∃ frame', RB64.ReachIn R code.length s
    { s with pc := s.pc + code.length, frame := frame' } ∧ _
  dsimp only [code] at hcode ⊢
  by_cases hn0 : n = 0
  · subst hn0
    simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hreq hcode ⊢
    exact reachIn_emitMovi2 h65 s vs r0 r1 0 0 (bv0_encVal_eq_zero r0).symm
      (bv0_encVal_eq_zero r1).symm hcode hrel hreq hlen
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hne0 : (n == 0) = false := beq_false_of_ne hn0
    have hf : evalUmulw (UInt8.ofNat n) (widthMask n) (encVal va) (encVal vb) =
        (encVal r0, encVal r1) := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc,
        evalUmulw_eq_umulw hpos hsup va vb]
      exact Prod.ext hsim.1 hsim.2.1
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    by_cases hn64 : n = 64
    · subst hn64
      simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hreq hcode ⊢
      have h64 : umul64 (encVal va) (encVal vb) = (encVal r0, encVal r1) := by
        simpa [evalUmulw] using hf
      exact reachIn_emitBin2 h65 s vs a b va vb r0 r1 .umulw
        (fun st _ _ _ _ hg hga hgb => by
          have hs := step_of_codeAt_umulw hg; rw [hga, hgb, h64] at hs; exact hs)
        hcode hrel hreq hlen ha hb
    · have hne64 : (n == 64) = false := beq_false_of_ne hn64
      have hnlt64 : n < 64 := Nat.lt_of_le_of_ne hsup hn64
      simp only [hne0, hne64, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hreq hcode ⊢
      have hvs_lt : vs.length < info.numSlots.toNat := lt_of_add hreq
      have hvs1_lt : vs.length + 1 < info.numSlots.toNat := add_lt_of_add hreq (by decide : 1 < 5)
      have hreq2 : vs.length + 2 ≤ info.numSlots.toNat := add_le_of_add hreq (by decide)
      let d0 := UInt16.ofNat vs.length
      let d1 := UInt16.ofNat (vs.length + 1)
      have hd0 : d0.toNat = vs.length := u16_eq_of_lt hvs_lt h65
      have hd1 : d1.toNat = vs.length + 1 := u16_eq_of_lt hvs1_lt h65
      have hd0_ge : vs.length ≤ d0.toNat := hd0 ▸ Nat.le_refl _
      have hd1_ge : vs.length ≤ d1.toNat := hd1 ▸ Nat.le_succ _
      have hd01 : d0.toNat ≠ d1.toNat := ne_of_eq_lt hd0 hd1 (Nat.lt_succ_self _)
      have hca := argImmCost_le_one a
      have hcb := argImmCost_le_one b
      let m1 := QbeToRB64.materializeArg vs.length (vs.length + 2) a
      let m2 := QbeToRB64.materializeArg vs.length m1.2.2 b
      have hu8_ne64 : (UInt8.ofNat n == 64) = false := u8_ne_64 hnlt64
      by_cases hn32 : n = 32
      · subst hn32
        simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        have hcode' : RB64.CodeSliceAt R.code s.pc ((m1.1 ++ m2.1) ++
            [.mul d0 m1.2.1 m2.2.1, .srli d1 d0 32, .zextw d0 d0]) := by
          simpa only [List.append_assoc] using hcode
        rcases reachIn_mat2 a b va vb (codeSliceAt_append_left hcode') hrel ha hb
            (Nat.le_add_right _ 2) (add_imm2_le hca hcb hreq (by decide)) h65 hlen with
          ⟨f2, hr2, hflen2, _, hpres2, hga, hgb, _, _, _⟩
        have hcTail := codeSliceAt_append_right hcode'
        rw [List.length_append] at hcTail
        rcases codeSliceAt_cons.mp hcTail with ⟨hg0, hc1⟩
        rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
        have hg2 := codeSliceAt_singleton_get hc2
        have hpair : ((encVal va * encVal vb) &&& RB64.mask32, (encVal va * encVal vb) >>> 32) =
            (encVal r0, encVal r1) := by
          rw [← widthMask_32]; simpa [evalUmulw] using hf
        have hr0_eq : zext32 (encVal va * encVal vb) = encVal r0 := congrArg Prod.fst hpair
        have hr1_eq : (encVal va * encVal vb) >>> 32 = encVal r1 := congrArg Prod.snd hpair
        let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
        have hs0 := step_of_codeAt_mul (s := s2) hg0
        rw [show s2.frame = f2 from rfl, hga, hgb] at hs0
        let f3 := AVM.frameSet f2 d0 (encVal va * encVal vb)
        let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
        have hflen3 : f3.length = info.numSlots.toNat := fset_len hflen2
        have hs1 := step_of_codeAt_srli (s := s3) (by simpa only [s3, s2, Nat.add_assoc] using hg1)
        have hd0_3 : AVM.frameGet f3 d0 = encVal va * encVal vb := fg_self_eq _ hd0 hflen2 hvs_lt
        rw [show s3.frame = f3 from rfl, hd0_3, show ((32 : UInt8) &&& 63).toUInt64 = 32 by decide,
          hr1_eq] at hs1
        let f4 := AVM.frameSet f3 d1 (encVal r1)
        let s4 : AVM.State := { s3 with pc := s3.pc + 1, frame := f4 }
        have hflen4 : f4.length = info.numSlots.toNat := fset_len hflen3
        have hs2 := step_of_codeAt_zextw (s :=
          s4) (by simpa only [s4, s3, s2, Nat.add_assoc] using hg2)
        have hd0_4 : AVM.frameGet f4 d0 = encVal va * encVal vb := by
          rw [frameGet_frameSet_ne _ hd01.symm, hd0_3]
        rw [show s4.frame = f4 from rfl, hd0_4, hr0_eq] at hs2
        let f5 := AVM.frameSet f4 d0 (encVal r0)
        have hflen5 : f5.length = info.numSlots.toNat := fset_len hflen4
        have hrAll := reachIn_trans hr2 (reachIn_trans (reachIn_step hs0)
          (reachIn_trans (reachIn_step hs1) (reachIn_step hs2)))
        have hpres5 : ∀ k, k < vs.length → f5[k]? = s.frame[k]? := fun k hk =>
          (fset_ne_lt _ hd0_ge hk).trans ((fset_ne_lt _ hd1_ge hk).trans
            ((fset_ne_lt _ hd0_ge hk).trans
              (hpres2 k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 2)))))
        have hv0 : f5[vs.length]? = some (encVal r0) := fset_self_at _ hd0 hflen4 hvs_lt
        have hv1 : f5[vs.length + 1]? = some (encVal r1) := by
          rw [frameSet_getElem?_ne _ (hd1 ▸ hd01)]
          exact fset_self_at _ hd1 hflen3 hvs1_lt
        simp only [List.length_append, List.length_cons, List.length_nil, ← Nat.add_assoc]
        exact ⟨f5, by simpa only [s4, s3, s2, Nat.add_assoc] using hrAll, hflen5, hreq2,
          envRel_push2 hrel (hflen5.trans hlen.symm) (hlen.symm ▸ hreq2)
            (Nat.lt_trans hvs1_lt h65) hpres5 r0 r1 hv0 hv1,
          hpres5⟩
      · have hne32 : (n == 32) = false := beq_false_of_ne hn32
        simp only [hne32, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        by_cases hlt32 : n < 32
        · simp only [hlt32, ↓reduceIte] at hcode ⊢
          have hcode' : RB64.CodeSliceAt R.code s.pc ((m1.1 ++ m2.1) ++
              [.mul d0 m1.2.1 m2.2.1, .srli d1 d0 (UInt8.ofNat n), .andi d0 d0 (widthMask n)]) := by
            simpa only [List.append_assoc] using hcode
          rcases reachIn_mat2 a b va vb (codeSliceAt_append_left hcode') hrel ha hb
              (Nat.le_add_right _ 2) (add_imm2_le hca hcb hreq (by decide)) h65 hlen with
            ⟨f2, hr2, hflen2, _, hpres2, hga, hgb, _, _, _⟩
          have hcTail := codeSliceAt_append_right hcode'
          rw [List.length_append] at hcTail
          rcases codeSliceAt_cons.mp hcTail with ⟨hg0, hc1⟩
          rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
          have hg2 := codeSliceAt_singleton_get hc2
          have hle32 : UInt8.ofNat n ≤ 32 := by
            rw [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat',
              Nat.mod_eq_of_lt (Nat.lt_trans hnlt64 (by decide)),
              show (32 : UInt8).toNat = 32 by decide]
            exact Nat.le_of_lt hlt32
          have hpair : ((encVal va * encVal vb) &&& widthMask n,
              (encVal va * encVal vb) >>> UInt64.ofNat n) = (encVal r0, encVal r1) := by
            dsimp only [evalUmulw] at hf
            simp only [hu8_ne64, Bool.false_eq_true, ↓reduceIte, hle32,
              u8_ofNat_toUInt64 (Nat.lt_trans hnlt64 (by decide))] at hf
            exact hf
          have hr0_eq : (encVal va * encVal vb) &&& widthMask n = encVal r0 :=
            congrArg Prod.fst hpair
          have hr1_eq : (encVal va * encVal vb) >>> UInt64.ofNat n = encVal r1 :=
            congrArg Prod.snd hpair
          let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
          have hs0 := step_of_codeAt_mul (s := s2) hg0
          rw [show s2.frame = f2 from rfl, hga, hgb] at hs0
          let f3 := AVM.frameSet f2 d0 (encVal va * encVal vb)
          let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
          have hflen3 : f3.length = info.numSlots.toNat := fset_len hflen2
          have hs1 := step_of_codeAt_srli (s :=
            s3) (by simpa only [s3, s2, Nat.add_assoc] using hg1)
          have hd0_3 : AVM.frameGet f3 d0 = encVal va * encVal vb := fg_self_eq _ hd0 hflen2 hvs_lt
          rw [show s3.frame = f3 from rfl, hd0_3, u8_and63_ofNat_toUInt64 hnlt64,
            hr1_eq] at hs1
          let f4 := AVM.frameSet f3 d1 (encVal r1)
          let s4 : AVM.State := { s3 with pc := s3.pc + 1, frame := f4 }
          have hflen4 : f4.length = info.numSlots.toNat := fset_len hflen3
          have hs2 := step_of_codeAt_andi (s :=
            s4) (by simpa only [s4, s3, s2, Nat.add_assoc] using hg2)
          have hd0_4 : AVM.frameGet f4 d0 = encVal va * encVal vb := by
            rw [frameGet_frameSet_ne _ hd01.symm, hd0_3]
          rw [show s4.frame = f4 from rfl, hd0_4, hr0_eq] at hs2
          let f5 := AVM.frameSet f4 d0 (encVal r0)
          have hflen5 : f5.length = info.numSlots.toNat := fset_len hflen4
          have hrAll := reachIn_trans hr2 (reachIn_trans (reachIn_step hs0)
            (reachIn_trans (reachIn_step hs1) (reachIn_step hs2)))
          have hpres5 : ∀ k, k < vs.length → f5[k]? = s.frame[k]? := fun k hk =>
            (fset_ne_lt _ hd0_ge hk).trans ((fset_ne_lt _ hd1_ge hk).trans
              ((fset_ne_lt _ hd0_ge hk).trans
                (hpres2 k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 2)))))
          have hv0 : f5[vs.length]? = some (encVal r0) := fset_self_at _ hd0 hflen4 hvs_lt
          have hv1 : f5[vs.length + 1]? = some (encVal r1) := by
            rw [frameSet_getElem?_ne _ (hd1 ▸ hd01)]
            exact fset_self_at _ hd1 hflen3 hvs1_lt
          simp only [List.length_append, List.length_cons, List.length_nil, ← Nat.add_assoc]
          exact ⟨f5, by simpa only [s4, s3, s2, Nat.add_assoc] using hrAll, hflen5, hreq2,
            envRel_push2 hrel (hflen5.trans hlen.symm) (hlen.symm ▸ hreq2)
              (Nat.lt_trans hvs1_lt h65) hpres5 r0 r1 hv0 hv1,
            hpres5⟩
        · simp only [hlt32, ↓reduceIte] at hcode ⊢
          let t := UInt16.ofNat m2.2.2
          have hcode' : RB64.CodeSliceAt R.code s.pc ((m1.1 ++ m2.1) ++
              [.umulw d0 d1 m1.2.1 m2.2.1, .slli d1 d1 (UInt8.ofNat (64 - n)),
               .srli t d0 (UInt8.ofNat n), .or d1 d1 t,
               .andi d1 d1 (widthMask n), .andi d0 d0 (widthMask n)]) := by
            simpa only [List.append_assoc] using hcode
          rcases reachIn_mat2 a b va vb (codeSliceAt_append_left hcode') hrel ha hb
              (Nat.le_add_right _ 2) (add_imm2_le hca hcb hreq (by decide)) h65 hlen with
            ⟨f2, hr2, hflen2, _, hpres2, hga, hgb, _, _, hsc2⟩
          have hsc2_le4 : m2.2.2 ≤ vs.length + 4 :=
            hsc2 ▸ Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hca _) hcb)
              (by rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.le_refl _)
          have hsc2_lt : m2.2.2 < info.numSlots.toNat :=
            Nat.lt_of_le_of_lt hsc2_le4 hreq
          have hsc2_ge2 : vs.length + 2 ≤ m2.2.2 :=
            hsc2 ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          have ht : t.toNat = m2.2.2 := u16_eq_of_lt hsc2_lt h65
          have ht_ge : vs.length ≤ t.toNat := ht ▸ le_of_add hsc2_ge2
          have ht_ne_d0 : t.toNat ≠ d0.toNat :=
            ne_of_eq_gt ht hd0 (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hsc2_ge2)
          have ht_ne_d1 : t.toNat ≠ d1.toNat :=
            ne_of_eq_gt ht hd1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hsc2_ge2)
          have hgt32 : ¬ (UInt8.ofNat n ≤ 32) := by
            rw [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat',
              Nat.mod_eq_of_lt (Nat.lt_trans hnlt64 (by decide)),
              show (32 : UInt8).toNat = 32 by decide]
            exact Nat.not_le_of_gt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt32) (Ne.symm hn32))
          have h64mn_lt : 64 - n < 64 := Nat.sub_lt (by decide) hpos
          have hsub64 : (64 : UInt64) - UInt64.ofNat n = UInt64.ofNat (64 - n) := by
            apply UInt64.toNat.inj
            rw [UInt64.toNat_sub_of_le _ _ (by
              rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
                Nat.mod_eq_of_lt (Nat.lt_trans hnlt64 (by decide)),
                show (64 : UInt64).toNat = 64 by decide]
              exact hsup),
              show (64 : UInt64).toNat = 64 by decide, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
              Nat.mod_eq_of_lt (Nat.lt_trans hnlt64 (by decide)),
              Nat.mod_eq_of_lt (Nat.lt_trans h64mn_lt (by decide))]
          let lo64 := (umul64 (encVal va) (encVal vb)).1
          let hi64 := (umul64 (encVal va) (encVal vb)).2
          have hpair : (lo64 &&& widthMask n,
              ((hi64 <<< UInt64.ofNat (64 - n)) ||| (lo64 >>> UInt64.ofNat n)) &&& widthMask n) =
              (encVal r0, encVal r1) := by
            dsimp only [evalUmulw] at hf
            simp only [hu8_ne64, Bool.false_eq_true, ↓reduceIte, hgt32,
              u8_ofNat_toUInt64 (Nat.lt_trans hnlt64 (by decide)), hsub64] at hf
            exact hf
          have hr0_eq : lo64 &&& widthMask n = encVal r0 := congrArg Prod.fst hpair
          have hr1_eq : ((hi64 <<< UInt64.ofNat (64 - n)) ||| (lo64 >>> UInt64.ofNat n)) &&&
              widthMask n = encVal r1 := congrArg Prod.snd hpair
          have hcTail := codeSliceAt_append_right hcode'
          rw [List.length_append] at hcTail
          rcases codeSliceAt_cons.mp hcTail with ⟨hg0, hc1⟩
          rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
          rcases codeSliceAt_cons.mp hc2 with ⟨hg2, hc3⟩
          rcases codeSliceAt_cons.mp hc3 with ⟨hg3, hc4⟩
          rcases codeSliceAt_cons.mp hc4 with ⟨hg4, hc5⟩
          have hg5 := codeSliceAt_singleton_get hc5
          let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
          have hs0 := step_of_codeAt_umulw (s := s2) hg0
          rw [show s2.frame = f2 from rfl, hga, hgb] at hs0
          let f3a := AVM.frameSet f2 d0 lo64
          let f3 := AVM.frameSet f3a d1 hi64
          let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
          have hflen3a : f3a.length = info.numSlots.toNat := fset_len hflen2
          have hflen3 : f3.length = info.numSlots.toNat := fset_len hflen3a
          have hs1 := step_of_codeAt_slli (s :=
            s3) (by simpa only [s3, s2, Nat.add_assoc] using hg1)
          have hd1_3 : AVM.frameGet f3 d1 = hi64 := fg_self_eq _ hd1 hflen3a hvs1_lt
          rw [show s3.frame = f3 from rfl, hd1_3, u8_and63_ofNat_toUInt64 h64mn_lt] at hs1
          let f4 := AVM.frameSet f3 d1 (hi64 <<< UInt64.ofNat (64 - n))
          let s4 : AVM.State := { s3 with pc := s3.pc + 1, frame := f4 }
          have hflen4 : f4.length = info.numSlots.toNat := fset_len hflen3
          have hs2 := step_of_codeAt_srli (s :=
            s4) (by simpa only [s4, s3, s2, Nat.add_assoc] using hg2)
          have hd0_4 : AVM.frameGet f4 d0 = lo64 := by
            rw [frameGet_frameSet_ne _ hd01.symm, frameGet_frameSet_ne _ hd01.symm]
            exact fg_self_eq _ hd0 hflen2 hvs_lt
          rw [show s4.frame = f4 from rfl, hd0_4, u8_and63_ofNat_toUInt64 hnlt64] at hs2
          let f5 := AVM.frameSet f4 t (lo64 >>> UInt64.ofNat n)
          let s5 : AVM.State := { s4 with pc := s4.pc + 1, frame := f5 }
          have hflen5 : f5.length = info.numSlots.toNat := fset_len hflen4
          have hs3 := step_of_codeAt_or (s :=
            s5) (by simpa only [s5, s4, s3, s2, Nat.add_assoc] using hg3)
          have hd1_5 : AVM.frameGet f5 d1 = hi64 <<< UInt64.ofNat (64 - n) := by
            rw [frameGet_frameSet_ne _ ht_ne_d1]
            exact fg_self_eq _ hd1 hflen3 hvs1_lt
          have ht_5 : AVM.frameGet f5 t = lo64 >>> UInt64.ofNat n := fg_self_eq _ ht hflen4 hsc2_lt
          rw [show s5.frame = f5 from rfl, hd1_5, ht_5] at hs3
          let f6 :=
            AVM.frameSet f5 d1 ((hi64 <<< UInt64.ofNat (64 - n)) ||| (lo64 >>> UInt64.ofNat n))
          let s6 : AVM.State := { s5 with pc := s5.pc + 1, frame := f6 }
          have hflen6 : f6.length = info.numSlots.toNat := fset_len hflen5
          have hs4 := step_of_codeAt_andi (s := s6)
            (by simpa only [s6, s5, s4, s3, s2, Nat.add_assoc] using hg4)
          have hd1_6 : AVM.frameGet f6 d1 =
              (hi64 <<< UInt64.ofNat (64 - n)) ||| (lo64 >>> UInt64.ofNat n) :=
            fg_self_eq _ hd1 hflen5 hvs1_lt
          rw [show s6.frame = f6 from rfl, hd1_6, hr1_eq] at hs4
          let f7 := AVM.frameSet f6 d1 (encVal r1)
          let s7 : AVM.State := { s6 with pc := s6.pc + 1, frame := f7 }
          have hflen7 : f7.length = info.numSlots.toNat := fset_len hflen6
          have hs5 := step_of_codeAt_andi (s := s7)
            (by simpa only [s7, s6, s5, s4, s3, s2, Nat.add_assoc] using hg5)
          have hd0_7 : AVM.frameGet f7 d0 = lo64 := by
            rw [frameGet_frameSet_ne _ hd01.symm, frameGet_frameSet_ne _ hd01.symm,
              frameGet_frameSet_ne _ ht_ne_d0, hd0_4]
          rw [show s7.frame = f7 from rfl, hd0_7, hr0_eq] at hs5
          let f8 := AVM.frameSet f7 d0 (encVal r0)
          have hflen8 : f8.length = info.numSlots.toNat := fset_len hflen7
          have hrAll := reachIn_trans hr2 (reachIn_trans (reachIn_step hs0)
            (reachIn_trans (reachIn_step hs1) (reachIn_trans (reachIn_step hs2)
              (reachIn_trans (reachIn_step hs3)
                (reachIn_trans (reachIn_step hs4) (reachIn_step hs5))))))
          have hpres8 : ∀ k, k < vs.length → f8[k]? = s.frame[k]? := fun k hk =>
            (fset_ne_lt _ hd0_ge hk).trans ((fset_ne_lt _ hd1_ge hk).trans
              ((fset_ne_lt _ hd1_ge hk).trans ((fset_ne_lt _ ht_ge hk).trans
                ((fset_ne_lt _ hd1_ge hk).trans ((fset_ne_lt _ hd1_ge hk).trans
                  ((fset_ne_lt _ hd0_ge hk).trans
                    (hpres2 k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 2)))))))))
          have hv0 : f8[vs.length]? = some (encVal r0) := fset_self_at _ hd0 hflen7 hvs_lt
          have hv1 : f8[vs.length + 1]? = some (encVal r1) := by
            rw [frameSet_getElem?_ne _ (hd1 ▸ hd01)]
            exact fset_self_at _ hd1 hflen6 hvs1_lt
          simp only [List.length_append, List.length_cons, List.length_nil, ← Nat.add_assoc]
          exact ⟨f8, by simpa only [s7, s6, s5, s4, s3, s2, Nat.add_assoc] using hrAll, hflen8,
            hreq2, envRel_push2 hrel (hflen8.trans hlen.symm) (hlen.symm ▸ hreq2)
              (Nat.lt_trans hvs1_lt h65) hpres8 r0 r1 hv0 hv1,
            hpres8⟩

private theorem reachIn_smulw_core {R : RB64.Prog} {s : AVM.State}
    {d0 d1 sa sb tm : Slot} {sav sbv : UInt64}
    (hd0 : d0.toNat < s.frame.length) (hd1 : d1.toNat < s.frame.length)
    (htm : tm.toNat < s.frame.length)
    (h01 : d0.toNat ≠ d1.toNat) (h0a : d0.toNat ≠ sa.toNat) (h0b : d0.toNat ≠ sb.toNat)
    (h1a : d1.toNat ≠ sa.toNat) (h1b : d1.toNat ≠ sb.toNat)
    (hta : tm.toNat ≠ sa.toNat) (htb : tm.toNat ≠ sb.toNat)
    (ht0 : tm.toNat ≠ d0.toNat) (ht1 : tm.toNat ≠ d1.toNat)
    (hga : AVM.frameGet s.frame sa = sav) (hgb : AVM.frameGet s.frame sb = sbv)
    (hcode : RB64.CodeSliceAt R.code s.pc
      [.umulw d0 d1 sa sb, .srai tm sa 63, .and tm sb tm, .sub d1 d1 tm,
       .srai tm sb 63, .and tm sa tm, .sub d1 d1 tm]) :
    let lo64 := (umul64 sav sbv).1
    let hi64 := (umul64 sav sbv).2 - (if sav.toInt64 < 0 then sbv else 0) -
      (if sbv.toInt64 < 0 then sav else 0)
    ∃ frame',
      RB64.ReachIn R 7 s { s with pc := s.pc + 7, frame := frame' } ∧
      frame'.length = s.frame.length ∧
      (∀ k, k ≠ d0.toNat → k ≠ d1.toNat → k ≠ tm.toNat → frame'[k]? = s.frame[k]?) ∧
      frame'[d0.toNat]? = some lo64 ∧
      frame'[d1.toNat]? = some hi64 := by
  rcases codeSliceAt_cons.mp hcode with ⟨hg0, hc1⟩
  rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
  rcases codeSliceAt_cons.mp hc2 with ⟨hg2, hc3⟩
  rcases codeSliceAt_cons.mp hc3 with ⟨hg3, hc4⟩
  rcases codeSliceAt_cons.mp hc4 with ⟨hg4, hc5⟩
  rcases codeSliceAt_cons.mp hc5 with ⟨hg5, hc6⟩
  have hg6 := codeSliceAt_singleton_get hc6
  let lo64 := (umul64 sav sbv).1
  let hi0 := (umul64 sav sbv).2
  have hs0 := step_of_codeAt_umulw (s := s) hg0
  rw [hga, hgb] at hs0
  let f1 := AVM.frameSet (AVM.frameSet s.frame d0 lo64) d1 hi0
  let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
  have hs1 := step_of_codeAt_srai (s := s1) hg1
  have hga1 : AVM.frameGet f1 sa = sav := by
    rw [frameGet_frameSet_ne _ h1a, frameGet_frameSet_ne _ h0a, hga]
  rw [show s1.frame = f1 from rfl, hga1, evalSrai64_63_eq] at hs1
  let f2 := AVM.frameSet f1 tm (if sav.toInt64 < 0 then RB64.mask64 else 0)
  let s2 : AVM.State := { s1 with pc := s1.pc + 1, frame := f2 }
  have hs2 := step_of_codeAt_and (s := s2) (by simpa only [s2, s1, Nat.add_assoc] using hg2)
  have hgb2 : AVM.frameGet f2 sb = sbv := by
    rw [frameGet_frameSet_ne _ htb, frameGet_frameSet_ne _ h1b, frameGet_frameSet_ne _ h0b, hgb]
  have htm2 : AVM.frameGet f2 tm = if sav.toInt64 < 0 then RB64.mask64 else 0 :=
    frameGet_frameSet_self _ (by simp only [f1, frameSet_length]; exact htm)
  rw [show s2.frame = f2 from rfl, hgb2, htm2, u64_and_mask_cond] at hs2
  let f3 := AVM.frameSet f2 tm (if sav.toInt64 < 0 then sbv else 0)
  let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
  have hs3 := step_of_codeAt_sub (s := s3) (by simpa only [s3, s2, s1, Nat.add_assoc] using hg3)
  have hd1_3 : AVM.frameGet f3 d1 = hi0 := by
    rw [frameGet_frameSet_ne _ ht1, frameGet_frameSet_ne _ ht1]
    exact frameGet_frameSet_self _ (by rw [frameSet_length]; exact hd1)
  have htm3 : AVM.frameGet f3 tm = if sav.toInt64 < 0 then sbv else 0 :=
    frameGet_frameSet_self _ (by simp only [f2, f1, frameSet_length]; exact htm)
  rw [show s3.frame = f3 from rfl, hd1_3, htm3] at hs3
  let hi1 := hi0 - if sav.toInt64 < 0 then sbv else 0
  let f4 := AVM.frameSet f3 d1 hi1
  let s4 : AVM.State := { s3 with pc := s3.pc + 1, frame := f4 }
  have hs4 := step_of_codeAt_srai (s :=
    s4) (by simpa only [s4, s3, s2, s1, Nat.add_assoc] using hg4)
  have hgb4 : AVM.frameGet f4 sb = sbv := by
    rw [frameGet_frameSet_ne _ h1b, frameGet_frameSet_ne _ htb, hgb2]
  rw [show s4.frame = f4 from rfl, hgb4, evalSrai64_63_eq] at hs4
  let f5 := AVM.frameSet f4 tm (if sbv.toInt64 < 0 then RB64.mask64 else 0)
  let s5 : AVM.State := { s4 with pc := s4.pc + 1, frame := f5 }
  have hs5 := step_of_codeAt_and (s := s5)
    (by simpa only [s5, s4, s3, s2, s1, Nat.add_assoc] using hg5)
  have hga5 : AVM.frameGet f5 sa = sav := by
    rw [frameGet_frameSet_ne _ hta, frameGet_frameSet_ne _ h1a, frameGet_frameSet_ne _ hta,
      frameGet_frameSet_ne _ hta, hga1]
  have htm5 : AVM.frameGet f5 tm = if sbv.toInt64 < 0 then RB64.mask64 else 0 :=
    frameGet_frameSet_self _ (by simp only [f4, f3, f2, f1, frameSet_length]; exact htm)
  rw [show s5.frame = f5 from rfl, hga5, htm5, u64_and_mask_cond] at hs5
  let f6 := AVM.frameSet f5 tm (if sbv.toInt64 < 0 then sav else 0)
  let s6 : AVM.State := { s5 with pc := s5.pc + 1, frame := f6 }
  have hs6 := step_of_codeAt_sub (s := s6)
    (by simpa only [s6, s5, s4, s3, s2, s1, Nat.add_assoc] using hg6)
  have hd1_6 : AVM.frameGet f6 d1 = hi1 := by
    rw [frameGet_frameSet_ne _ ht1, frameGet_frameSet_ne _ ht1]
    exact frameGet_frameSet_self _ (by simp only [f3, f2, f1, frameSet_length]; exact hd1)
  have htm6 : AVM.frameGet f6 tm = if sbv.toInt64 < 0 then sav else 0 :=
    frameGet_frameSet_self _ (by simp only [f5, f4, f3, f2, f1, frameSet_length]; exact htm)
  rw [show s6.frame = f6 from rfl, hd1_6, htm6] at hs6
  let f7 := AVM.frameSet f6 d1 (hi1 - if sbv.toInt64 < 0 then sav else 0)
  have hrAll := reachIn_trans (reachIn_step hs0) (reachIn_trans (reachIn_step hs1)
    (reachIn_trans (reachIn_step hs2) (reachIn_trans (reachIn_step hs3)
      (reachIn_trans (reachIn_step hs4) (reachIn_trans (reachIn_step hs5) (reachIn_step hs6))))))
  refine ⟨f7, by simpa only [s6, s5, s4, s3, s2, s1, Nat.add_assoc] using hrAll,
    by simp only [f7, f6, f5, f4, f3, f2, f1, frameSet_length],
    fun k hk0 hk1 hkt => ?_, ?_, ?_⟩
  · simp only [f7, f6, f5, f4, f3, f2, f1,
      frameSet_getElem?_ne _ (Ne.symm hk0), frameSet_getElem?_ne _ (Ne.symm hk1),
      frameSet_getElem?_ne _ (Ne.symm hkt)]
  · simp only [f7, f6, f5, f4, f3, f2, f1,
      frameSet_getElem?_ne _ h01.symm, frameSet_getElem?_ne _ ht0]
    exact frameSet_getElem?_self _ hd0
  · exact frameSet_getElem?_self _
      (by simp only [f6, f5, f4, f3, f2, f1, frameSet_length]; exact hd1)

public theorem emitOp_smulw_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (n : Nat) (a b : Arg K (.bits n)) (r : Tup Val [.bits n, .bits n])
    (hsup : opRB64Supported (.smulw n) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitOp vs.length ⟨.smulw n, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.smulw n, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.smulw n, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.smulw n, (a, b,
        ())⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.smulw n, (a, b,
            ())⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 2 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.smulw n) (a, b, ()) r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim (.smulw n) (opRB64Supported_eq (.smulw n) ▸ hsup) xs r hceval
  rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨r0, r1, ⟨⟩⟩
  rcases evalArgs_two hxs with ⟨ha, hb⟩
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_smulw] at hreq
  let code : List RB64.Instr :=
    let d0 := UInt16.ofNat vs.length
    let d1 := UInt16.ofNat (vs.length + 1)
    if n == 0 then [.movi d0 0, .movi d1 0]
    else
      let (pre1, sa0, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 2) a
      let (pre2, sb0, sc2) := QbeToRB64.materializeArg vs.length sc1 b
      let tsa := UInt16.ofNat sc2
      let tsb := UInt16.ofNat (sc2 + 1)
      let tm := UInt16.ofNat (sc2 + 2)
      let (pA, sa) := QbeToRB64.emitSextFixed tsa sa0 n
      let (pB, sb) := QbeToRB64.emitSextFixed tsb sb0 n
      let core : List RB64.Instr := [.umulw d0 d1 sa sb, .srai tm sa 63, .and tm sb tm,
        .sub d1 d1 tm, .srai tm sb 63, .and tm sa tm, .sub d1 d1 tm]
      let tail : List RB64.Instr :=
        if n == 64 then []
        else let m := widthMask n
          [.slli d1 d1 (UInt8.ofNat (64 - n)), .srli tm d0 (UInt8.ofNat n), .or d1 d1 tm,
           .andi d1 d1 m, .andi d0 d0 m]
      pre1 ++ pre2 ++ pA ++ pB ++ core ++ tail
  change RB64.CodeSliceAt R.code s.pc code at hcode
  change ∃ frame', RB64.ReachIn R code.length s
    { s with pc := s.pc + code.length, frame := frame' } ∧ _
  dsimp only [code] at hcode ⊢
  by_cases hn0 : n = 0
  · subst hn0
    simp only [beq_self_eq_true, ↓reduceIte] at hreq hcode ⊢
    exact reachIn_emitMovi2 h65 s vs r0 r1 0 0 (bv0_encVal_eq_zero r0).symm
      (bv0_encVal_eq_zero r1).symm hcode hrel hreq hlen
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hne0 : (n == 0) = false := beq_false_of_ne hn0
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hreq hcode ⊢
    have hf : evalSmulw (UInt8.ofNat n) (UInt8.ofNat (64 - n)) (widthMask n)
        (encVal va) (encVal vb) = (encVal r0, encVal r1) := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc,
        evalSmulw_eq_smulw hpos hsup va vb]
      exact Prod.ext hsim.1 hsim.2.1
    have hca := argImmCost_le_one a
    have hcb := argImmCost_le_one b
    let d0 := UInt16.ofNat vs.length
    let d1 := UInt16.ofNat (vs.length + 1)
    let m1 := QbeToRB64.materializeArg vs.length (vs.length + 2) a
    let m2 := QbeToRB64.materializeArg vs.length m1.2.2 b
    let tsa := UInt16.ofNat m2.2.2
    let tsb := UInt16.ofNat (m2.2.2 + 1)
    let tm := UInt16.ofNat (m2.2.2 + 2)
    let pA := QbeToRB64.emitSextFixed tsa m1.2.1 n
    let pB := QbeToRB64.emitSextFixed tsb m2.2.1 n
    have hcPrefix := codeSliceAt_append_left hcode
    have hcTail := codeSliceAt_append_right hcode
    have hc4 := codeSliceAt_append_left hcPrefix
    have hcCore := codeSliceAt_append_right hcPrefix
    have hc3 := codeSliceAt_append_left hc4
    have hcB := codeSliceAt_append_right hc4
    have hc12 := codeSliceAt_append_left hc3
    have hcA := codeSliceAt_append_right hc3
    rcases reachIn_mat2 a b va vb hc12 hrel ha hb
        (Nat.le_add_right _ 2) (add_imm2_le hca hcb hreq (by decide)) h65 hlen with
      ⟨f2, hr2, hflen2, _, hpres2, hga, hgb, hlt1, hlt2, hsc2⟩
    have hsc1' : m1.2.2 = vs.length + 2 + argImmCost a := materializeArg_nextScratch _ _ _
    have hsc1_lt : m1.2.2 < info.numSlots.toNat :=
      hsc1'.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_left hca _)
        (by rw [Nat.add_assoc]; exact add_lt_of_add hreq (by decide : 3 < 7))
    have hsc2_le4 : m2.2.2 ≤ vs.length + 4 :=
      hsc2 ▸ Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hca _) hcb)
        (by rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.le_refl _)
    have hsc2_ge2 : vs.length + 2 ≤ m2.2.2 :=
      hsc2 ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hvs_lt : vs.length < info.numSlots.toNat := lt_of_add hreq
    have hvs1_lt : vs.length + 1 < info.numSlots.toNat := add_lt_of_add hreq (by decide : 1 < 7)
    have hvs2_lt : vs.length + 2 < info.numSlots.toNat := add_lt_of_add hreq (by decide : 2 < 7)
    have hreq2 : vs.length + 2 ≤ info.numSlots.toNat := add_le_of_add hreq (by decide)
    have hsc2_lt : m2.2.2 < info.numSlots.toNat :=
      Nat.lt_of_le_of_lt hsc2_le4 (add_lt_of_add hreq (by decide : 4 < 7))
    have hsc21_lt : m2.2.2 + 1 < info.numSlots.toNat :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right hsc2_le4 1)
        (by rw [Nat.add_assoc]; exact add_lt_of_add hreq (by decide : 5 < 7))
    have hsc22_lt : m2.2.2 + 2 < info.numSlots.toNat :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right hsc2_le4 2)
        (by rw [Nat.add_assoc]; exact add_lt_of_add hreq (by decide : 6 < 7))
    have hd0 : d0.toNat = vs.length := u16_eq_of_lt hvs_lt h65
    have hd1 : d1.toNat = vs.length + 1 := u16_eq_of_lt hvs1_lt h65
    have htsa : tsa.toNat = m2.2.2 := u16_eq_of_lt hsc2_lt h65
    have htsb : tsb.toNat = m2.2.2 + 1 := u16_eq_of_lt hsc21_lt h65
    have htm : tm.toNat = m2.2.2 + 2 := u16_eq_of_lt hsc22_lt h65
    have hd0_ge : vs.length ≤ d0.toNat := hd0 ▸ Nat.le_refl _
    have hd1_ge : vs.length ≤ d1.toNat := hd1 ▸ Nat.le_succ _
    have htsa_ge : vs.length ≤ tsa.toNat := htsa ▸ le_of_add hsc2_ge2
    have htsb_ge : vs.length ≤ tsb.toNat := Nat.le_trans htsa_ge (htsa ▸ htsb ▸ Nat.le_succ _)
    have htm_ge : vs.length ≤ tm.toNat := Nat.le_trans htsb_ge (htsb ▸ htm ▸ Nat.le_succ _)
    have hd01 : d0.toNat ≠ d1.toNat := ne_of_eq_lt hd0 hd1 (Nat.lt_succ_self _)
    have hsc1_le_sc2 : m1.2.2 ≤ m2.2.2 := by rw [hsc1', hsc2]; exact Nat.le_add_right _ _
    have hlt1' : m1.2.1.toNat < m2.2.2 := Nat.lt_of_lt_of_le hlt1 hsc1_le_sc2
    have hlt2' : m2.2.1.toNat < m2.2.2 := hlt2
    have hd0_lt_sc2 : vs.length < m2.2.2 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hsc2_ge2
    have hd1_lt_sc2 : vs.length + 1 < m2.2.2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hsc2_ge2
    let s2 : AVM.State := { s with pc := s.pc + (m1.1 ++ m2.1).length, frame := f2 }
    have hr2' : RB64.ReachIn R (m1.1 ++ m2.1).length s s2 := by
      simpa only [s2, List.length_append] using hr2
    rcases reachIn_emitSextFixed (s := s2) tsa m1.2.1 n hpos hsup
        (by rw [show s2.frame = f2 from rfl, hflen2, htsa]; exact hsc2_lt) hcA with
      ⟨f3, hr3, hflen3, hpres3, hga3, hta3⟩
    rw [show s2.frame = f2 from rfl, hga] at hga3
    let s3 : AVM.State := { s2 with pc := s2.pc + pA.1.length, frame := f3 }
    rcases reachIn_emitSextFixed (s := s3) tsb m2.2.1 n hpos hsup
        (by rw [show s3.frame = f3 from rfl, hflen3, hflen2, htsb]; exact hsc21_lt)
        (by simpa only [s3, s2, List.length_append, Nat.add_assoc] using hcB) with
      ⟨f4, hr4, hflen4, hpres4, hgb4, htb4⟩
    have hgb3 : AVM.frameGet f3 m2.2.1 = encVal vb := by
      have hne : m2.2.1.toNat ≠ tsa.toNat := htsa ▸ Nat.ne_of_lt hlt2'
      simp only [AVM.frameGet, List.getD_eq_getElem?_getD, hpres3 m2.2.1.toNat hne]
      simpa only [AVM.frameGet, List.getD_eq_getElem?_getD] using hgb
    rw [show s3.frame = f3 from rfl, hgb3] at hgb4
    have hsa_ne_tsb : pA.2.toNat ≠ tsb.toNat := by
      by_cases h64 : n = 64
      · subst h64; dsimp only [pA, QbeToRB64.emitSextFixed]; simp
        exact htsb ▸ Nat.ne_of_lt (Nat.lt_succ_of_lt hlt1')
      · rw [(hta3 h64).1]; exact ne_of_eq_lt htsa htsb (Nat.lt_succ_self _)
    have hsa_bounds : pA.2.toNat ≠ d0.toNat ∧ pA.2.toNat ≠ d1.toNat ∧ pA.2.toNat ≠ tm.toNat := by
      by_cases h64 : n = 64
      · subst h64; dsimp only [pA, QbeToRB64.emitSextFixed]; simp
        refine ⟨(mat_slot_ne_of_between hd0 hrel h65 (Nat.le_of_lt hvs_lt) hvs2_lt ha
            (Nat.le_refl _) (Nat.lt_add_of_pos_right (by decide))).symm,
          (mat_slot_ne_of_between hd1 hrel h65 (Nat.le_of_lt hvs_lt) hvs2_lt ha
            (Nat.le_succ _) (Nat.lt_succ_self _)).symm,
          htm ▸ Nat.ne_of_lt (Nat.lt_trans hlt1' (Nat.lt_add_of_pos_right (by decide)))⟩
      · rw [(hta3 h64).1]
        exact ⟨ne_of_eq_gt htsa hd0 hd0_lt_sc2, ne_of_eq_gt htsa hd1 hd1_lt_sc2,
          ne_of_eq_lt htsa htm (Nat.lt_add_of_pos_right (by decide))⟩
    have hsb_bounds : pB.2.toNat ≠ d0.toNat ∧ pB.2.toNat ≠ d1.toNat ∧ pB.2.toNat ≠ tm.toNat := by
      by_cases h64 : n = 64
      · subst h64; dsimp only [pB, QbeToRB64.emitSextFixed]; simp
        refine ⟨(mat_slot_ne_of_between hd0 hrel h65 (Nat.le_of_lt hvs_lt) hsc1_lt hb
            (Nat.le_refl _)
            (hsc1'.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide))
              (Nat.le_add_right _ _))).symm,
          (mat_slot_ne_of_between hd1 hrel h65 (Nat.le_of_lt hvs_lt) hsc1_lt hb
            (Nat.le_succ _)
            (hsc1'.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))).symm,
          htm ▸ Nat.ne_of_lt (Nat.lt_trans hlt2' (Nat.lt_add_of_pos_right (by decide)))⟩
      · rw [(htb4 h64).1]
        exact ⟨ne_of_eq_gt htsb hd0 (Nat.lt_succ_of_lt hd0_lt_sc2),
          ne_of_eq_gt htsb hd1 (Nat.lt_succ_of_lt hd1_lt_sc2),
          ne_of_eq_lt htsb htm (Nat.lt_succ_self _)⟩
    let sav := (sext64 (UInt8.ofNat (64 - n)) (encVal va)).toUInt64
    let sbv := (sext64 (UInt8.ofNat (64 - n)) (encVal vb)).toUInt64
    have hga4 : AVM.frameGet f4 pA.2 = sav := by
      simp only [AVM.frameGet, List.getD_eq_getElem?_getD, hpres4 _ hsa_ne_tsb]
      simpa only [AVM.frameGet, List.getD_eq_getElem?_getD] using hga3
    let s4 : AVM.State := { s3 with pc := s3.pc + pB.1.length, frame := f4 }
    have hflen4' : f4.length = info.numSlots.toNat := hflen4.trans (hflen3.trans hflen2)
    have htm_ne_d0 : tm.toNat ≠ d0.toNat :=
      ne_of_eq_gt htm hd0 (Nat.lt_trans hd0_lt_sc2 (Nat.lt_add_of_pos_right (by decide)))
    have htm_ne_d1 : tm.toNat ≠ d1.toNat :=
      ne_of_eq_gt htm hd1 (Nat.lt_trans hd1_lt_sc2 (Nat.lt_add_of_pos_right (by decide)))
    rcases reachIn_smulw_core (s := s4)
        (by rw [show s4.frame = f4 from rfl, hflen4', hd0]; exact hvs_lt)
        (by rw [show s4.frame = f4 from rfl, hflen4', hd1]; exact hvs1_lt)
        (by rw [show s4.frame = f4 from rfl, hflen4', htm]; exact hsc22_lt)
        hd01 hsa_bounds.1.symm hsb_bounds.1.symm hsa_bounds.2.1.symm hsb_bounds.2.1.symm
        hsa_bounds.2.2.symm hsb_bounds.2.2.symm htm_ne_d0 htm_ne_d1 hga4 hgb4
        (by simpa only [s4, s3, s2, List.length_append, Nat.add_assoc] using hcCore) with
      ⟨f5, hr5, hflen5, hpres5, hv0_5, hv1_5⟩
    have hr15 : RB64.ReachIn R ((m1.1 ++ m2.1 ++ pA.1 ++ pB.1).length + 7) s
        { s with pc := s.pc + ((m1.1 ++ m2.1 ++ pA.1 ++ pB.1).length + 7), frame := f5 } := by
      have h := reachIn_trans (reachIn_trans (reachIn_trans hr2' hr3) hr4) hr5
      simpa only [s4, s3, s2, List.length_append, Nat.add_assoc] using h
    have hflen5' : f5.length = info.numSlots.toNat := hflen5.trans hflen4'
    have hpres15 : ∀ k, k < vs.length → f5[k]? = s.frame[k]? := fun k hk =>
      (hpres5 k (Nat.ne_of_lt (Nat.lt_of_lt_of_le hk hd0_ge))
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le hk hd1_ge))
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le hk htm_ge))).trans
        ((hpres4 k (Nat.ne_of_lt (Nat.lt_of_lt_of_le hk htsb_ge))).trans
          ((hpres3 k (Nat.ne_of_lt (Nat.lt_of_lt_of_le hk htsa_ge))).trans
            (hpres2 k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 2)))))
    let lo64 := (umul64 sav sbv).1
    let hi64 := (umul64 sav sbv).2 - (if sav.toInt64 < 0 then sbv else 0) -
      (if sbv.toInt64 < 0 then sav else 0)
    by_cases hn64 : n = 64
    · subst hn64
      simp only [beq_self_eq_true, ↓reduceIte, List.append_nil] at hcode ⊢
      have hpair : (lo64, hi64) = (encVal r0, encVal r1) := by
        simpa [evalSmulw, lo64, hi64, sav, sbv] using hf
      have hr0_eq : lo64 = encVal r0 := congrArg Prod.fst hpair
      have hr1_eq : hi64 = encVal r1 := congrArg Prod.snd hpair
      have hv0_5' : f5[vs.length]? = some (encVal r0) := by
        rw [← hr0_eq]; simpa only [hd0, lo64] using hv0_5
      have hv1_5' : f5[vs.length + 1]? = some (encVal r1) := by
        rw [← hr1_eq]; simpa only [hd1, hi64] using hv1_5
      have hlenCore : ((m1.1 ++ m2.1 ++ pA.1 ++ pB.1 ++
          [.umulw d0 d1 pA.2 pB.2, .srai tm pA.2 63, .and tm pB.2 tm, .sub d1 d1 tm,
           .srai tm pB.2 63, .and tm pA.2 tm, .sub d1 d1 tm]) : List RB64.Instr).length =
          (m1.1 ++ m2.1 ++ pA.1 ++ pB.1).length + 7 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
      rw [hlenCore]
      exact ⟨f5, hr15, hflen5', hreq2,
        envRel_push2 hrel (hflen5'.trans hlen.symm) (hlen.symm ▸ hreq2)
          (Nat.lt_trans hvs1_lt h65) hpres15 r0 r1 hv0_5' hv1_5', hpres15⟩
    · have hne64 : (n == 64) = false := beq_false_of_ne hn64
      have hnlt64 : n < 64 := Nat.lt_of_le_of_ne hsup hn64
      have h64mn_lt : 64 - n < 64 := Nat.sub_lt (by decide) hpos
      simp only [hne64, Bool.false_eq_true, ↓reduceIte] at hcTail ⊢
      have hu8_ne64 : (UInt8.ofNat n == 64) = false := u8_ne_64 hnlt64
      have hpair : (lo64 &&& widthMask n,
          ((hi64 <<< UInt64.ofNat (64 - n)) ||| (lo64 >>> UInt64.ofNat n)) &&& widthMask n) =
          (encVal r0, encVal r1) := by
        dsimp only [evalSmulw] at hf
        simp only [hu8_ne64, Bool.false_eq_true, ↓reduceIte,
          u8_ofNat_toUInt64 (Nat.lt_trans h64mn_lt (by decide)),
          u8_ofNat_toUInt64 (Nat.lt_trans hnlt64 (by decide))] at hf
        exact hf
      have hr0_eq : lo64 &&& widthMask n = encVal r0 := congrArg Prod.fst hpair
      have hr1_eq : ((hi64 <<< UInt64.ofNat (64 - n)) ||| (lo64 >>> UInt64.ofNat n)) &&&
          widthMask n = encVal r1 := congrArg Prod.snd hpair
      have hlenPre : (m1.1 ++ m2.1 ++ pA.1 ++ pB.1 ++
          [.umulw d0 d1 pA.2 pB.2, .srai tm pA.2 63, .and tm pB.2 tm, .sub d1 d1 tm,
           .srai tm pB.2 63, .and tm pA.2 tm, .sub d1 d1 tm] : List RB64.Instr).length =
          (m1.1 ++ m2.1 ++ pA.1 ++ pB.1).length + 7 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
      rw [hlenPre] at hcTail
      rcases codeSliceAt_cons.mp hcTail with ⟨ht0, hcT1⟩
      rcases codeSliceAt_cons.mp hcT1 with ⟨ht1, hcT2⟩
      rcases codeSliceAt_cons.mp hcT2 with ⟨ht2, hcT3⟩
      rcases codeSliceAt_cons.mp hcT3 with ⟨ht3, hcT4⟩
      have ht4 := codeSliceAt_singleton_get hcT4
      let s5 : AVM.State :=
        { s with pc := s.pc + ((m1.1 ++ m2.1 ++ pA.1 ++ pB.1).length + 7), frame := f5 }
      have hst0 := step_of_codeAt_slli (s := s5) ht0
      have hd1_5 : AVM.frameGet f5 d1 = hi64 := frameGet_of_getElem? hv1_5
      rw [show s5.frame = f5 from rfl, hd1_5, u8_and63_ofNat_toUInt64 h64mn_lt] at hst0
      let f6 := AVM.frameSet f5 d1 (hi64 <<< UInt64.ofNat (64 - n))
      let s6 : AVM.State := { s5 with pc := s5.pc + 1, frame := f6 }
      have hflen6 : f6.length = info.numSlots.toNat := fset_len hflen5'
      have hst1 := step_of_codeAt_srli (s := s6) (by simpa only [s6, s5, Nat.add_assoc] using ht1)
      have hd0_6 : AVM.frameGet f6 d0 = lo64 := by
        rw [frameGet_frameSet_ne _ hd01.symm]; exact frameGet_of_getElem? hv0_5
      rw [show s6.frame = f6 from rfl, hd0_6, u8_and63_ofNat_toUInt64 hnlt64] at hst1
      let f7 := AVM.frameSet f6 tm (lo64 >>> UInt64.ofNat n)
      let s7 : AVM.State := { s6 with pc := s6.pc + 1, frame := f7 }
      have hflen7 : f7.length = info.numSlots.toNat := fset_len hflen6
      have hst2 := step_of_codeAt_or (s := s7) (by simpa only [s7, s6, s5, Nat.add_assoc] using ht2)
      have hd1_7 : AVM.frameGet f7 d1 = hi64 <<< UInt64.ofNat (64 - n) := by
        rw [frameGet_frameSet_ne _ htm_ne_d1]
        exact fg_self_eq _ hd1 hflen5' hvs1_lt
      have htm_7 : AVM.frameGet f7 tm = lo64 >>> UInt64.ofNat n := fg_self_eq _ htm hflen6 hsc22_lt
      rw [show s7.frame = f7 from rfl, hd1_7, htm_7] at hst2
      let f8 := AVM.frameSet f7 d1 ((hi64 <<< UInt64.ofNat (64 - n)) ||| (lo64 >>> UInt64.ofNat n))
      let s8 : AVM.State := { s7 with pc := s7.pc + 1, frame := f8 }
      have hflen8 : f8.length = info.numSlots.toNat := fset_len hflen7
      have hst3 := step_of_codeAt_andi (s := s8)
        (by simpa only [s8, s7, s6, s5, Nat.add_assoc] using ht3)
      have hd1_8 : AVM.frameGet f8 d1 =
          (hi64 <<< UInt64.ofNat (64 - n)) ||| (lo64 >>> UInt64.ofNat n) :=
        fg_self_eq _ hd1 hflen7 hvs1_lt
      rw [show s8.frame = f8 from rfl, hd1_8, hr1_eq] at hst3
      let f9 := AVM.frameSet f8 d1 (encVal r1)
      let s9 : AVM.State := { s8 with pc := s8.pc + 1, frame := f9 }
      have hflen9 : f9.length = info.numSlots.toNat := fset_len hflen8
      have hst4 := step_of_codeAt_andi (s := s9)
        (by simpa only [s9, s8, s7, s6, s5, Nat.add_assoc] using ht4)
      have hd0_9 : AVM.frameGet f9 d0 = lo64 := by
        rw [frameGet_frameSet_ne _ hd01.symm, frameGet_frameSet_ne _ hd01.symm,
          frameGet_frameSet_ne _ htm_ne_d0, hd0_6]
      rw [show s9.frame = f9 from rfl, hd0_9, hr0_eq] at hst4
      let f10 := AVM.frameSet f9 d0 (encVal r0)
      have hflen10 : f10.length = info.numSlots.toNat := fset_len hflen9
      have hrAll := reachIn_trans hr15 (reachIn_trans (reachIn_step hst0)
        (reachIn_trans (reachIn_step hst1) (reachIn_trans (reachIn_step hst2)
          (reachIn_trans (reachIn_step hst3) (reachIn_step hst4)))))
      have hpres10 : ∀ k, k < vs.length → f10[k]? = s.frame[k]? := fun k hk =>
        (fset_ne_lt _ hd0_ge hk).trans ((fset_ne_lt _ hd1_ge hk).trans
          ((fset_ne_lt _ hd1_ge hk).trans ((fset_ne_lt _ htm_ge hk).trans
            ((fset_ne_lt _ hd1_ge hk).trans (hpres15 k hk)))))
      have hv0 : f10[vs.length]? = some (encVal r0) := fset_self_at _ hd0 hflen9 hvs_lt
      have hv1 : f10[vs.length + 1]? = some (encVal r1) := by
        rw [frameSet_getElem?_ne _ (hd1 ▸ hd01)]
        exact fset_self_at _ hd1 hflen8 hvs1_lt
      rw [List.length_append, hlenPre]
      simp only [List.length_cons, List.length_nil]
      exact ⟨f10, by simpa only [s9, s8, s7, s6, s5, Nat.add_assoc] using hrAll, hflen10, hreq2,
        envRel_push2 hrel (hflen10.trans hlen.symm) (hlen.symm ▸ hreq2)
          (Nat.lt_trans hvs1_lt h65) hpres10 r0 r1 hv0 hv1,
        hpres10⟩

/-! ## Division Width & Exotic Helpers -/

private theorem widthOfNat?_spec {n : Nat} {w : RB64.Width}
    (h : QbeToRB64.widthOfNat? n = some w) :
    w.shift = UInt8.ofNat (64 - n) ∧ w.mask = widthMask n := by
  unfold QbeToRB64.widthOfNat? at h
  split at h <;> cases h <;> exact ⟨by decide, by decide⟩

private theorem sext64_zero_u64 (x : UInt64) : sext64 0 x = x.toInt64 := by
  dsimp only [sext64]
  apply Int64.toBitVec_inj.mp
  simp

private theorem sext64_getLsbD {n : Nat} (hn0 : 0 < n) (hn64 : n < 64) (a : UInt64) (i : Nat)
    (hi : i < 64) :
    (sext64 (UInt8.ofNat (64 - n)) a).toUInt64.toBitVec.getLsbD i =
      if i < n then a.toBitVec.getLsbD i else a.toBitVec.getLsbD (n - 1) := by
  have h64mn : 64 - n < 64 := Nat.sub_lt (by decide) hn0
  have h64mn_u8 : 64 - n < 2 ^ 8 := Nat.lt_trans h64mn (by decide)
  have h64mn_u64 : 64 - n < 2 ^ 64 := Nat.lt_trans h64mn (by decide)
  dsimp only [sext64]
  rw [Int64.toBitVec_toUInt64, Int64.toBitVec_shiftRight, UInt64.toBitVec_toInt64,
    UInt64.toBitVec_toInt64, UInt64.toBitVec_shiftLeft]
  have hbv_eq : (UInt8.ofNat (64 - n)).toUInt64.toBitVec = BitVec.ofNat 64 (64 - n) := by
    apply BitVec.eq_of_toNat_eq
    rw [UInt64.toNat_toBitVec, UInt8.toNat_toUInt64, UInt8.toNat_ofNat',
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64mn_u8, Nat.mod_eq_of_lt h64mn_u64]
  have hmodu64 : (BitVec.ofNat 64 (64 - n)) % (64 : BitVec 64) = BitVec.ofNat 64 (64 - n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, show (64 : BitVec 64).toNat = 64 by decide,
      Nat.mod_eq_of_lt h64mn_u64, Nat.mod_eq_of_lt h64mn]
  have hmod64 : (BitVec.ofNat 64 (64 - n)).smod (64 : BitVec 64) = BitVec.ofNat 64 (64 - n) := by
    apply BitVec.eq_of_toInt_eq
    have h2k : 2 * (64 - n) < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h64mn (by decide)) (by decide)
    rw [BitVec.toInt_smod, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h64mn_u64]
    simp only [h2k, ↓reduceIte, show (64 : BitVec 64).toInt = 64 by decide]
    rw [Int.fmod_eq_emod_of_nonneg _ (by decide : (0 : Int) ≤ 64),
      Int.emod_eq_of_lt (Int.natCast_nonneg _)
        (show ((64 - n : Nat) : Int) < 64 from Int.ofNat_lt.mpr h64mn)]
  rw [hbv_eq, hmodu64, hmod64]
  have hshl : a.toBitVec <<< BitVec.ofNat 64 (64 - n) = a.toBitVec <<< (64 - n) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt h64mn_u64]
  have hssh : (a.toBitVec <<< (64 - n)).sshiftRight' (BitVec.ofNat 64 (64 - n)) =
      (a.toBitVec <<< (64 - n)).sshiftRight (64 - n) := by
    change (a.toBitVec <<< (64 - n)).sshiftRight (BitVec.ofNat 64 (64 - n)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64mn_u64]
  rw [hshl, hssh, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_shiftLeft]
  by_cases hin : i < n
  · have hlt64 : 64 - n + i < 64 := by
      have := Nat.add_lt_add_left hin (64 - n)
      rwa [Nat.sub_add_cancel (Nat.le_of_lt hn64)] at this
    simp [hi, hin, hlt64, Nat.not_lt_of_ge (Nat.le_add_right (64 - n) i),
      Nat.add_sub_cancel_left (64 - n) i]
  · have hge64 : ¬ (64 - n + i < 64) := Nat.not_lt_of_ge (by
      have := Nat.add_le_add_left (Nat.le_of_not_lt hin) (64 - n)
      rwa [Nat.sub_add_cancel (Nat.le_of_lt hn64)] at this)
    have h63ge : ¬ (63 < 64 - n) := Nat.not_lt_of_ge (Nat.le_of_lt_succ h64mn)
    have h63sub : 63 - (64 - n) = n - 1 := Nat.sub_eq_of_eq_add (Nat.succ.inj (by
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.add_right_comm, Nat.sub_add_cancel hn0,
        Nat.add_sub_cancel' (Nat.le_of_lt hn64)]))
    simp [hi, hin, hge64, h63ge, h63sub]

private theorem sext64_ne_int64Min {n : Nat} (hn0 : 0 < n) (hn64 : n < 64) (a : UInt64) :
    (sext64 (UInt8.ofNat (64 - n)) a).toUInt64 ≠ 0x8000000000000000 := by
  intro heq
  have h63 := congrArg (fun x : UInt64 => x.toBitVec.getLsbD 63) heq
  have h62 := congrArg (fun x : UInt64 => x.toBitVec.getLsbD 62) heq
  rw [sext64_getLsbD hn0 hn64 a 63 (by decide)] at h63
  rw [sext64_getLsbD hn0 hn64 a 62 (by decide)] at h62
  have hn63 : ¬ (63 < n) := Nat.not_lt_of_ge (Nat.le_of_lt_succ hn64)
  simp only [hn63, ↓reduceIte] at h63
  by_cases h62n : 62 < n
  · have hn63eq : n = 63 := Nat.le_antisymm (Nat.le_of_lt_succ hn64) h62n
    subst hn63eq
    simp only [h62n, ↓reduceIte] at h62
    rw [h62] at h63
    exact absurd h63 (by decide)
  · simp only [h62n, ↓reduceIte] at h62
    rw [h62] at h63
    exact absurd h63 (by decide)

private theorem sext64_eq_zero_iff {n : Nat} (hn0 : 0 < n) (hn64 : n < 64) (b : BitVec n) :
    ((sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) b)).toUInt64 == 0) =
      (encVal (t := .bits n) b == 0) := by
  have hb_hi : ∀ i, n ≤ i → i < 64 → (encVal (t := .bits n) b).toBitVec.getLsbD i = false := by
    intro i hni hi
    change (encVal (t := .bits n) b).toBitVec.toNat.testBit i = false
    rw [UInt64.toNat_toBitVec, encVal_bits_toNat (Nat.le_of_lt hn64)]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hni))
  cases h0 : (encVal (t := .bits n) b == 0)
  · have hne : encVal (t := .bits n) b ≠ 0 := fun h => by rw [beq_iff_eq.mpr h] at h0; cases h0
    apply Bool.eq_false_iff.mpr
    intro hsext
    have hz : (sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) b)).toUInt64 = 0 :=
      beq_iff_eq.mp hsext
    apply hne
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hin : i < n
    · have := congrArg (fun x : UInt64 => x.toBitVec.getLsbD i) hz
      rw [sext64_getLsbD hn0 hn64 _ i hi] at this
      simpa [hin] using this
    · simp [hb_hi i (Nat.le_of_not_lt hin) hi]
  · have hz : encVal (t := .bits n) b = 0 := beq_iff_eq.mp h0
    rw [hz]
    apply beq_iff_eq.mpr
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [sext64_getLsbD hn0 hn64 0 i hi]
    split <;> simp

private theorem evalSdiv_w64_of_exotic {n : Nat} (hn0 : 0 < n) (hn64 : n < 64)
    (va vb : BitVec n) {vr : UInt64}
    (hf : evalSdiv (UInt8.ofNat (64 - n)) (widthMask n) (encVal (t := .bits n) va)
      (encVal (t := .bits n) vb) = some vr) :
    ∃ q, evalSdiv RB64.Width.w64.shift RB64.Width.w64.mask
      (sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) va)).toUInt64
      (sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) vb)).toUInt64 = some q ∧
      q &&& widthMask n = vr := by
  dsimp only [evalSdiv] at hf ⊢
  split at hf
  · cases hf
  · next hcond =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, not_or] at hcond
    have hbnz : (encVal (t := .bits n) vb == 0) = false := Bool.eq_false_iff.mpr hcond.1
    have hsb_nz : ((sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) vb)).toUInt64 == 0) =
        false := by rw [sext64_eq_zero_iff hn0 hn64 vb, hbnz]
    have hmin_eq : (RB64.Width.w64.mask >>> 1) + 1 = 0x8000000000000000 := by decide
    have hsa_nmin : ((sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) va)).toUInt64 ==
        (RB64.Width.w64.mask >>> 1) + 1) = false := by
      rw [hmin_eq]; exact beq_false_of_ne (sext64_ne_int64Min hn0 hn64 _)
    simp only [hsb_nz, hsa_nmin, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    simp only [Option.some.injEq] at hf
    refine ⟨_, rfl, ?_⟩
    change ((sext64 0 (sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) va)).toUInt64 /
      sext64 0 (sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) vb)).toUInt64).toUInt64 &&&
      RB64.mask64) &&& widthMask n = vr
    rw [sext64_zero_u64, sext64_zero_u64, Int64.toInt64_toUInt64, Int64.toInt64_toUInt64,
      u64_and_mask64, hf]

private theorem evalSrem_w64_of_exotic {n : Nat} (hn0 : 0 < n) (hn64 : n < 64)
    (va vb : BitVec n) {vr : UInt64}
    (hf : evalSrem (UInt8.ofNat (64 - n)) (widthMask n) (encVal (t := .bits n) va)
      (encVal (t := .bits n) vb) = some vr) :
    ∃ q, evalSrem RB64.Width.w64.shift RB64.Width.w64.mask
      (sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) va)).toUInt64
      (sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) vb)).toUInt64 = some q ∧
      q &&& widthMask n = vr := by
  dsimp only [evalSrem] at hf ⊢
  split at hf
  · cases hf
  · next hcond =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, not_or] at hcond
    have hbnz : (encVal (t := .bits n) vb == 0) = false := Bool.eq_false_iff.mpr hcond.1
    have hsb_nz : ((sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) vb)).toUInt64 == 0) =
        false := by rw [sext64_eq_zero_iff hn0 hn64 vb, hbnz]
    have hmin_eq : (RB64.Width.w64.mask >>> 1) + 1 = 0x8000000000000000 := by decide
    have hsa_nmin : ((sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) va)).toUInt64 ==
        (RB64.Width.w64.mask >>> 1) + 1) = false := by
      rw [hmin_eq]; exact beq_false_of_ne (sext64_ne_int64Min hn0 hn64 _)
    simp only [hsb_nz, hsa_nmin, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    simp only [Option.some.injEq] at hf
    refine ⟨_, rfl, ?_⟩
    change ((sext64 0 (sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) va)).toUInt64 %
      sext64 0 (sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) vb)).toUInt64).toUInt64 &&&
      RB64.mask64) &&& widthMask n = vr
    rw [sext64_zero_u64, sext64_zero_u64, Int64.toInt64_toUInt64, Int64.toInt64_toUInt64,
      u64_and_mask64, hf]

private theorem evalSdiv0_w64_of_exotic {n : Nat} (hn0 : 0 < n) (hn64 : n < 64)
    (va vb : BitVec n) :
    evalSdiv0 RB64.Width.w64.shift RB64.Width.w64.mask
      (sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) va)).toUInt64
      (sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) vb)).toUInt64 &&& widthMask n =
      evalSdiv0 (UInt8.ofNat (64 - n)) (widthMask n) (encVal (t := .bits n) va)
        (encVal (t := .bits n) vb) := by
  dsimp only [evalSdiv0]
  rw [sext64_eq_zero_iff hn0 hn64 vb]
  split
  · simp
  · change ((sext64 0 (sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) va)).toUInt64 /
      sext64 0 (sext64 (UInt8.ofNat (64 - n)) (encVal (t := .bits n) vb)).toUInt64).toUInt64 &&&
      RB64.mask64) &&& widthMask n = _
    rw [sext64_zero_u64, sext64_zero_u64, Int64.toInt64_toUInt64, Int64.toInt64_toUInt64,
      u64_and_mask64]

private theorem reachIn_emitSignedDiv_exotic {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {n : Nat} (hn0 : 0 < n) (_hn64 : n < 64)
    (a b : Arg K (.bits n)) (va vb vr : Val (.bits n)) (q : UInt64)
    (mk : Slot → Slot → Slot → RB64.Width → RB64.Instr)
    (hstep : ∀ (st : AVM.State) (d sa sb : Slot),
      R.code[st.pc]? = some (mk d sa sb .w64) →
      AVM.frameGet st.frame sa = (sext64 (UInt8.ofNat (64 - n)) (encVal va)).toUInt64 →
      AVM.frameGet st.frame sb = (sext64 (UInt8.ofNat (64 - n)) (encVal vb)).toUInt64 →
      RB64.step R st = .next { st with pc := st.pc + 1, frame := AVM.frameSet st.frame d q })
    (hq : q &&& widthMask n = encVal vr)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (let d := UInt16.ofNat vs.length
       let sh := UInt8.ofNat (64 - n)
       let (pre1, sa0, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
       let (pre2, sb0, sc2) := QbeToRB64.materializeArg vs.length sc1 b
       let tsa := UInt16.ofNat sc2
       let tsb := UInt16.ofNat (sc2 + 1)
       pre1 ++ pre2 ++ [
         RB64.Instr.slli tsa sa0 sh, RB64.Instr.srai tsa tsa sh,
         RB64.Instr.slli tsb sb0 sh, RB64.Instr.srai tsb tsb sh,
         mk d tsa tsb .w64,
         RB64.Instr.andi d d (widthMask n)
       ]))
    (hrel : EnvRel vs s.frame) (hreq : vs.length + 5 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) (hb : evalArg vs b = some vb) :
    ∃ frame',
      RB64.ReachIn R
        (let d := UInt16.ofNat vs.length
         let sh := UInt8.ofNat (64 - n)
         let (pre1, sa0, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
         let (pre2, sb0, sc2) := QbeToRB64.materializeArg vs.length sc1 b
         let tsa := UInt16.ofNat sc2
         let tsb := UInt16.ofNat (sc2 + 1)
         pre1 ++ pre2 ++ [
           RB64.Instr.slli tsa sa0 sh, RB64.Instr.srai tsa tsa sh,
           RB64.Instr.slli tsb sb0 sh, RB64.Instr.srai tsb tsb sh,
           mk d tsa tsb .w64,
           RB64.Instr.andi d d (widthMask n)
         ]).length s
        { s with
          pc := s.pc +
            (let d := UInt16.ofNat vs.length
             let sh := UInt8.ofNat (64 - n)
             let (pre1, sa0, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
             let (pre2, sb0, sc2) := QbeToRB64.materializeArg vs.length sc1 b
             let tsa := UInt16.ofNat sc2
             let tsb := UInt16.ofNat (sc2 + 1)
             pre1 ++ pre2 ++ [
               RB64.Instr.slli tsa sa0 sh, RB64.Instr.srai tsa tsa sh,
               RB64.Instr.slli tsb sb0 sh, RB64.Instr.srai tsb tsb sh,
               mk d tsa tsb .w64,
               RB64.Instr.andi d d (widthMask n)
             ]).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [.bits n]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  have hca := argImmCost_le_one a
  have hcb := argImmCost_le_one b
  let d := UInt16.ofNat vs.length
  let sh := UInt8.ofNat (64 - n)
  let m1 := QbeToRB64.materializeArg vs.length (vs.length + 1) a
  let m2 := QbeToRB64.materializeArg vs.length m1.2.2 b
  let tsa := UInt16.ofNat m2.2.2
  let tsb := UInt16.ofNat (m2.2.2 + 1)
  have hcode' : RB64.CodeSliceAt R.code s.pc
      ((m1.1 ++ m2.1) ++ [
        .slli tsa m1.2.1 sh, .srai tsa tsa sh,
        .slli tsb m2.2.1 sh, .srai tsb tsb sh,
        mk d tsa tsb .w64, .andi d d (widthMask n)]) := by
    simpa only [List.append_assoc] using hcode
  rcases reachIn_mat2 a b va vb (codeSliceAt_append_left hcode') hrel ha hb
      (Nat.le_succ _) (add_imm2_le hca hcb hreq (by decide)) h65 hlen with
    ⟨f2, hr2, hflen2, _, hpres2, hga2, hgb2, hlt1, hlt2, hsc2⟩
  have hvs_lt : vs.length < info.numSlots.toNat := lt_of_add hreq
  have hreq1 : vs.length + 1 ≤ info.numSlots.toNat := hvs_lt
  have hsc2_le3 : m2.2.2 ≤ vs.length + 3 :=
    hsc2 ▸ Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hca _) hcb)
      (by rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.le_refl _)
  have hsc2_ge1 : vs.length + 1 ≤ m2.2.2 :=
    hsc2 ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hsc2_lt : m2.2.2 < info.numSlots.toNat :=
    Nat.lt_of_le_of_lt hsc2_le3 (add_lt_of_add hreq (by decide : 3 < 5))
  have hsc21_lt : m2.2.2 + 1 < info.numSlots.toNat :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hsc2_le3 1) hreq
  have hdu : d.toNat = vs.length := u16_eq_of_lt hvs_lt h65
  have htsa : tsa.toNat = m2.2.2 := u16_eq_of_lt hsc2_lt h65
  have htsb : tsb.toNat = m2.2.2 + 1 := u16_eq_of_lt hsc21_lt h65
  have hdu_ge : vs.length ≤ d.toNat := hdu ▸ Nat.le_refl _
  have htsa_ge : vs.length ≤ tsa.toNat := htsa ▸ le_of_add hsc2_ge1
  have htsb_ge : vs.length ≤ tsb.toNat := Nat.le_trans htsa_ge (htsa ▸ htsb ▸ Nat.le_succ _)
  have h64mn_lt : 64 - n < 64 := Nat.sub_lt (by decide) hn0
  have hsh63 : (sh &&& 63).toUInt64 = sh.toUInt64 := by
    rw [u8_and63_ofNat_toUInt64 h64mn_lt, u8_ofNat_toUInt64 (Nat.lt_trans h64mn_lt (by decide))]
  rcases codeSliceAt_cons.mp (codeSliceAt_append_right hcode') with ⟨hg0, hc1⟩
  rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
  rcases codeSliceAt_cons.mp hc2 with ⟨hg2, hc3⟩
  rcases codeSliceAt_cons.mp hc3 with ⟨hg3, hc4⟩
  rcases codeSliceAt_cons.mp hc4 with ⟨hg4, hc5⟩
  have hg5 := codeSliceAt_singleton_get hc5
  let s2 : AVM.State := { s with pc := s.pc + (m1.1 ++ m2.1).length, frame := f2 }
  have hs0 := step_of_codeAt_slli (s := s2) hg0
  rw [show s2.frame = f2 from rfl, hga2, hsh63] at hs0
  let f3 := AVM.frameSet f2 tsa (encVal va <<< sh.toUInt64)
  let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
  have hflen3 : f3.length = info.numSlots.toNat := fset_len hflen2
  have hs1 := step_of_codeAt_srai (s := s3) (by simpa only [s3, s2, Nat.add_assoc] using hg1)
  have hgsa3 : AVM.frameGet f3 tsa = encVal va <<< sh.toUInt64 :=
    fg_self_eq _ htsa hflen2 hsc2_lt
  have hsextA : evalSrai64 sh (encVal va <<< sh.toUInt64) = (sext64 sh (encVal va)).toUInt64 := by
    dsimp only [evalSrai64, sext64]; rw [hsh63]
  rw [show s3.frame = f3 from rfl, hgsa3, hsextA] at hs1
  let saV := (sext64 sh (encVal va)).toUInt64
  let f4 := AVM.frameSet f3 tsa saV
  let s4 : AVM.State := { s3 with pc := s3.pc + 1, frame := f4 }
  have hflen4 : f4.length = info.numSlots.toNat := fset_len hflen3
  have hs2 := step_of_codeAt_slli (s := s4) (by simpa only [s4, s3, s2, Nat.add_assoc] using hg2)
  have htsa_ne_b : tsa.toNat ≠ m2.2.1.toNat := htsa ▸ Nat.ne_of_gt hlt2
  have hgb4 : AVM.frameGet f4 m2.2.1 = encVal vb := by
    dsimp only [f4, f3]
    rw [frameGet_frameSet_ne _ htsa_ne_b, frameGet_frameSet_ne _ htsa_ne_b, hgb2]
  rw [show s4.frame = f4 from rfl, hgb4, hsh63] at hs2
  let f5 := AVM.frameSet f4 tsb (encVal vb <<< sh.toUInt64)
  let s5 : AVM.State := { s4 with pc := s4.pc + 1, frame := f5 }
  have hflen5 : f5.length = info.numSlots.toNat := fset_len hflen4
  have hs3 := step_of_codeAt_srai (s := s5)
    (by simpa only [s5, s4, s3, s2, Nat.add_assoc] using hg3)
  have hgsb5 : AVM.frameGet f5 tsb = encVal vb <<< sh.toUInt64 :=
    fg_self_eq _ htsb hflen4 hsc21_lt
  have hsextB : evalSrai64 sh (encVal vb <<< sh.toUInt64) = (sext64 sh (encVal vb)).toUInt64 := by
    dsimp only [evalSrai64, sext64]; rw [hsh63]
  rw [show s5.frame = f5 from rfl, hgsb5, hsextB] at hs3
  let sbV := (sext64 sh (encVal vb)).toUInt64
  let f6 := AVM.frameSet f5 tsb sbV
  let s6 : AVM.State := { s5 with pc := s5.pc + 1, frame := f6 }
  have hflen6 : f6.length = info.numSlots.toNat := fset_len hflen5
  have htsb_ne_a : tsb.toNat ≠ tsa.toNat := ne_of_eq_gt htsb htsa (Nat.lt_succ_self _)
  have hgsa6 : AVM.frameGet f6 tsa = saV := by
    dsimp only [f6, f5, f4]
    rw [frameGet_frameSet_ne _ htsb_ne_a, frameGet_frameSet_ne _ htsb_ne_a,
      fg_self_eq _ htsa hflen3 hsc2_lt]
  have hgsb6 : AVM.frameGet f6 tsb = sbV := fg_self_eq _ htsb hflen5 hsc21_lt
  have hs4 := hstep s6 d tsa tsb (by simpa only [s6, s5, s4, s3, s2, Nat.add_assoc] using hg4)
    hgsa6 hgsb6
  let f7 := AVM.frameSet f6 d q
  let s7 : AVM.State := { s6 with pc := s6.pc + 1, frame := f7 }
  have hflen7 : f7.length = info.numSlots.toNat := fset_len hflen6
  have hs5 := step_of_codeAt_andi (s := s7)
    (by simpa only [s7, s6, s5, s4, s3, s2, Nat.add_assoc] using hg5)
  have hgd7 : AVM.frameGet f7 d = q := fg_self_eq _ hdu hflen6 hvs_lt
  rw [show s7.frame = f7 from rfl, hgd7, hq] at hs5
  let f8 := AVM.frameSet f7 d (encVal vr)
  have hr2' : RB64.ReachIn R (m1.1 ++ m2.1).length s s2 := by
    simpa only [s2, List.length_append] using hr2
  have hrAll := reachIn_trans hr2' (reachIn_trans (reachIn_step hs0)
    (reachIn_trans (reachIn_step hs1) (reachIn_trans (reachIn_step hs2)
      (reachIn_trans (reachIn_step hs3) (reachIn_trans (reachIn_step hs4) (reachIn_step hs5))))))
  have hflen8 : f8.length = info.numSlots.toNat := fset_len hflen7
  have hpres8 : ∀ k, k < vs.length → f8[k]? = s.frame[k]? := fun k hk =>
    (fset_ne_lt _ hdu_ge hk).trans ((fset_ne_lt _ hdu_ge hk).trans
      ((fset_ne_lt _ htsb_ge hk).trans ((fset_ne_lt _ htsb_ge hk).trans
        ((fset_ne_lt _ htsa_ge hk).trans ((fset_ne_lt _ htsa_ge hk).trans
          (hpres2 k (Nat.lt_succ_of_lt hk)))))))
  have hv8 : f8[vs.length]? = some (encVal vr) := fset_self_at _ hdu hflen7 hvs_lt
  refine ⟨f8, ?_, hflen8, hreq1,
    envRel_push1 hrel (hflen8.trans hlen.symm) (hlen.symm ▸ hvs_lt)
      (Nat.lt_trans hvs_lt h65) hpres8 vr hv8, hpres8⟩
  simpa only [s7, s6, s5, s4, s3, s2, f8, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.add_assoc] using hrAll

private theorem div_ite_some {c : Bool} {α : Type} {x y : α}
    (h : (if c then some x else none) = some y) : c = true ∧ x = y := by
  cases c with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩

private theorem reachIn_emitUnsignedDiv_trap {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (n : Nat) (a b : Arg K (.bits n)) (va vb vr : Val (.bits n))
    (mkOp : Slot → Slot → Slot → RB64.Instr)
    (hbnz : (enc (.bits n) vb != 0) = true)
    (hstep : ∀ (st : AVM.State) (d sa sb : Slot), R.code[st.pc]? = some (mkOp d sa sb) →
      AVM.frameGet st.frame sa = encVal va → AVM.frameGet st.frame sb = encVal vb →
      (encVal vb == 0) = false →
      RB64.step R st =
        .next { st with pc := st.pc + 1, frame := AVM.frameSet st.frame d (encVal vr) })
    (hcode : RB64.CodeSliceAt R.code s.pc
      (if n == 0 then [.trap] else QbeToRB64.emitBinNoImm vs.length a b mkOp))
    (hrel : EnvRel vs s.frame) (hreq : vs.length + 2 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) (hb : evalArg vs b = some vb) :
    let code := if n == 0 then [RB64.Instr.trap] else QbeToRB64.emitBinNoImm vs.length a b mkOp
    ∃ frame',
      RB64.ReachIn R code.length s { s with pc := s.pc + code.length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [.bits n]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  dsimp only
  by_cases hn0 : n = 0
  · subst hn0; exfalso; rw [← encVal_eq_enc vb, bv0_encVal_eq_zero vb] at hbnz; cases hbnz
  · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    have hbf : (encVal vb == 0) = false := by
      rw [encVal_eq_enc]; cases hq : enc (.bits n) vb == 0
      · rfl
      · exfalso; simp [bne, hq] at hbnz
    exact reachIn_emitBinNoImm h65 s vs a b va vb vr mkOp
      (fun st d sa sb hg hga hgb => hstep st d sa sb hg hga hgb hbf) hcode hrel hreq hlen ha hb

private theorem reachIn_emitSignedDiv_trap {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {n : Nat} (hsup : n ≤ 64) (a b : Arg K (.bits n)) (va vb vr : Val (.bits n))
    (hok : sdivWordOk n (enc (.bits n) va) (enc (.bits n) vb) = true)
    (mkOp : Slot → Slot → Slot → RB64.Width → RB64.Instr)
    (evalFn : UInt8 → UInt64 → UInt64 → UInt64 → Option UInt64)
    (hevalEq : 0 < n → evalFn (UInt8.ofNat (64 - n)) (widthMask n) (encVal va) (encVal vb) =
      some (encVal vr))
    (hexotic : 0 < n → n < 64 →
      evalFn (UInt8.ofNat (64 - n)) (widthMask n) (encVal va) (encVal vb) = some (encVal vr) →
      ∃ q, evalFn RB64.Width.w64.shift RB64.Width.w64.mask
        (sext64 (UInt8.ofNat (64 - n)) (encVal va)).toUInt64
        (sext64 (UInt8.ofNat (64 - n)) (encVal vb)).toUInt64 = some q ∧
        q &&& widthMask n = encVal vr)
    (hstep : ∀ (st : AVM.State) (d sa sb : Slot) (w : RB64.Width) (q : UInt64),
      R.code[st.pc]? = some (mkOp d sa sb w) →
      evalFn w.shift w.mask (AVM.frameGet st.frame sa) (AVM.frameGet st.frame sb) = some q →
      RB64.step R st = .next { st with pc := st.pc + 1, frame := AVM.frameSet st.frame d q })
    (hcode : RB64.CodeSliceAt R.code s.pc
      (if n == 0 then [.trap] else QbeToRB64.emitSignedDiv vs.length n a b mkOp))
    (hrel : EnvRel vs s.frame)
    (hreq : (if n == 0 || (QbeToRB64.widthOfNat? n).isSome then vs.length + 2
             else vs.length + 5) ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) (hb : evalArg vs b = some vb) :
    let code := if n == 0 then [RB64.Instr.trap] else QbeToRB64.emitSignedDiv vs.length n a b mkOp
    ∃ frame',
      RB64.ReachIn R code.length s { s with pc := s.pc + code.length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [.bits n]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  dsimp only
  have hn0 : n ≠ 0 := fun hz => by subst hz; dsimp only [sdivWordOk] at hok; cases hok
  have hpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hne0 : (n == 0) = false := beq_false_of_ne hn0
  simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
  have hf := hevalEq hpos
  dsimp only [QbeToRB64.emitSignedDiv] at hcode ⊢
  cases hw : QbeToRB64.widthOfNat? n with
  | some w =>
    simp only [hw, hne0, Bool.false_or, Option.isSome_some, ↓reduceIte] at hreq hcode ⊢
    obtain ⟨hsh, hm⟩ := widthOfNat?_spec hw
    exact reachIn_emitBinNoImm h65 s vs a b va vb vr (fun d sa sb => mkOp d sa sb w)
      (fun st d sa sb hg hga hgb => hstep st d sa sb w (encVal vr) hg (by rwa [hsh, hm, hga, hgb]))
      hcode hrel hreq hlen ha hb
  | none =>
    simp only [hw, hne0, Bool.false_or, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      at hreq hcode ⊢
    have hn64 : n < 64 := Nat.lt_of_le_of_ne hsup (fun h64 => by subst h64; cases hw)
    obtain ⟨q, hq, hq_mask⟩ := hexotic hpos hn64 hf
    exact reachIn_emitSignedDiv_exotic h65 s vs hpos hn64 a b va vb vr q mkOp
      (fun st d sa sb hg hga hgb => hstep st d sa sb .w64 q hg (by rwa [hga, hgb]))
      hq_mask hcode hrel hreq hlen ha hb

public section

theorem emitOp_udiv_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (n : Nat) (a b : Arg K (.bits n)) (r : Tup Val [.bits n])
    (hsup : opRB64Supported (.udiv n) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.udiv n, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.udiv n, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.udiv n, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.udiv n, (a, b, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.udiv n, (a, b, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.udiv n) (a, b, ()) r heval with ⟨⟨va, vb, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; rcases evalArgs_two hxs with ⟨ha, hb⟩
  have hsim := opSim (.udiv n) (opRB64Supported_eq _ ▸ hsup) (va, vb, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
  simp only [hsup] at hsim
  obtain ⟨hbnz, hsim⟩ := div_ite_some hsim
  rw [opReqSlots_udiv] at hreq
  have hdiv : encVal va / encVal vb = encVal vr := by
    rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, (Prod.mk.inj hsim).1]
  exact reachIn_emitUnsignedDiv_trap h65 s vs n a b va vb vr .udivt hbnz
    (fun st _ _ _ hg hga hgb hbf => by
      have hs := step_of_codeAt_udivt hg; rw [hga, hgb, hbf, hdiv] at hs; simpa using hs)
    hcode hrel hreq hlen ha hb

theorem emitOp_urem_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (n : Nat) (a b : Arg K (.bits n)) (r : Tup Val [.bits n])
    (hsup : opRB64Supported (.urem n) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.urem n, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.urem n, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.urem n, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.urem n, (a, b, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.urem n, (a, b, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.urem n) (a, b, ()) r heval with ⟨⟨va, vb, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; rcases evalArgs_two hxs with ⟨ha, hb⟩
  have hsim := opSim (.urem n) (opRB64Supported_eq _ ▸ hsup) (va, vb, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
  simp only [hsup] at hsim
  obtain ⟨hbnz, hsim⟩ := div_ite_some hsim
  rw [opReqSlots_urem] at hreq
  have hrem : encVal va % encVal vb = encVal vr := by
    rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, (Prod.mk.inj hsim).1]
  exact reachIn_emitUnsignedDiv_trap h65 s vs n a b va vb vr .uremt hbnz
    (fun st _ _ _ hg hga hgb hbf => by
      have hs := step_of_codeAt_uremt hg; rw [hga, hgb, hbf, hrem] at hs; simpa using hs)
    hcode hrel hreq hlen ha hb

theorem emitOp_sdiv_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (n : Nat) (a b : Arg K (.bits n)) (r : Tup Val [.bits n])
    (hsup : opRB64Supported (.sdiv n) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.sdiv n, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.sdiv n, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.sdiv n, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.sdiv n, (a, b, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.sdiv n, (a, b, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.sdiv n) (a, b, ()) r heval with ⟨⟨va, vb, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; rcases evalArgs_two hxs with ⟨ha, hb⟩
  have hsim := opSim (.sdiv n) (opRB64Supported_eq _ ▸ hsup) (va, vb, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
  simp only [hsup, decide_true, Bool.true_and] at hsim
  obtain ⟨hok, hsim⟩ := div_ite_some hsim
  rw [opReqSlots_sdiv] at hreq
  exact reachIn_emitSignedDiv_trap h65 s vs hsup a b va vb vr hok .sdivt evalSdiv
    (fun hpos => by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, evalSdiv_eq_sdivWord hpos hsup va vb, hok]
      simp [(Prod.mk.inj hsim).1])
    (fun hpos hn64 hf => evalSdiv_w64_of_exotic hpos hn64 va vb hf)
    (fun _ _ _ _ _ _ hg hf => by have hs := step_of_codeAt_sdivt hg; rwa [hf] at hs)
    hcode hrel hreq hlen ha hb

theorem emitOp_srem_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (n : Nat) (a b : Arg K (.bits n)) (r : Tup Val [.bits n])
    (hsup : opRB64Supported (.srem n) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.srem n, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.srem n, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.srem n, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.srem n, (a, b, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.srem n, (a, b, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.srem n) (a, b, ()) r heval with ⟨⟨va, vb, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; rcases evalArgs_two hxs with ⟨ha, hb⟩
  have hsim := opSim (.srem n) (opRB64Supported_eq _ ▸ hsup) (va, vb, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
  simp only [hsup, decide_true, Bool.true_and] at hsim
  obtain ⟨hok, hsim⟩ := div_ite_some hsim
  rw [opReqSlots_srem] at hreq
  exact reachIn_emitSignedDiv_trap h65 s vs hsup a b va vb vr hok .sremt evalSrem
    (fun hpos => by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, evalSrem_eq_sremWord hpos hsup va vb, hok]
      simp [(Prod.mk.inj hsim).1])
    (fun hpos hn64 hf => evalSrem_w64_of_exotic hpos hn64 va vb hf)
    (fun _ _ _ _ _ _ hg hf => by have hs := step_of_codeAt_sremt hg; rwa [hf] at hs)
    hcode hrel hreq hlen ha hb

theorem emitOp_udiv0_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (n : Nat) (a b : Arg K (.bits n)) (r : Tup Val [.bits n])
    (hsup : opRB64Supported (.udiv0 n) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.udiv0 n, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.udiv0 n, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.udiv0 n, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.udiv0 n, (a, b, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.udiv0 n, (a, b, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.udiv0 n) (a, b, ()) r heval with ⟨⟨va, vb, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; rcases evalArgs_two hxs with ⟨ha, hb⟩
  have hsim := opSim (.udiv0 n) (opRB64Supported_eq _ ▸ hsup) (va, vb, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_udiv0] at hreq
  let code : List RB64.Instr :=
    if n == 0 then [.movi (UInt16.ofNat vs.length) 0]
    else QbeToRB64.emitBinNoImm vs.length a b .udivz
  change RB64.CodeSliceAt R.code s.pc code at hcode
  change ∃ frame', RB64.ReachIn R code.length s
    { s with pc := s.pc + code.length, frame := frame' } ∧ _
  dsimp only [code] at hcode ⊢
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
    exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel
      (add_le_of_add hreq (by decide)) hlen
  · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    have hf : (if encVal vb == 0 then 0 else encVal va / encVal vb) = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
    exact reachIn_emitBinNoImm h65 s vs a b va vb vr .udivz
      (fun _ _ _ _ hg hga hgb => by
        have hs := step_of_codeAt_udivz hg; rw [hga, hgb, hf] at hs; exact hs)
      hcode hrel hreq hlen ha hb

theorem emitOp_sdiv0_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (n : Nat) (a b : Arg K (.bits n)) (r : Tup Val [.bits n])
    (hsup : opRB64Supported (.sdiv0 n) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.sdiv0 n, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.sdiv0 n, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.sdiv0 n, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.sdiv0 n, (a, b, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.sdiv0 n, (a, b, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.sdiv0 n) (a, b, ()) r heval with ⟨⟨va, vb, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; rcases evalArgs_two hxs with ⟨ha, hb⟩
  have hsim := opSim (.sdiv0 n) (opRB64Supported_eq _ ▸ hsup) (va, vb, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_sdiv0] at hreq
  let code : List RB64.Instr :=
    if n == 0 then [.movi (UInt16.ofNat vs.length) 0]
    else QbeToRB64.emitSignedDiv vs.length n a b .sdivz
  change RB64.CodeSliceAt R.code s.pc code at hcode
  change ∃ frame', RB64.ReachIn R code.length s
    { s with pc := s.pc + code.length, frame := frame' } ∧ _
  dsimp only [code] at hcode ⊢
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hreq hcode ⊢
    exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel
      (add_le_of_add hreq (by decide)) hlen
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hne0 : (n == 0) = false := beq_false_of_ne hn0
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    have hf : evalSdiv0 (UInt8.ofNat (64 - n)) (widthMask n) (encVal va) (encVal vb) =
        encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, evalSdiv0_eq_sdivWord hpos hsup va vb]
      exact hsim.1
    dsimp only [QbeToRB64.emitSignedDiv] at hcode ⊢
    cases hw : QbeToRB64.widthOfNat? n with
    | some w =>
      simp only [hw, hne0, Bool.false_or, Option.isSome_some, ↓reduceIte] at hreq hcode ⊢
      obtain ⟨hsh, hm⟩ := widthOfNat?_spec hw
      exact reachIn_emitBinNoImm h65 s vs a b va vb vr (fun d sa sb => .sdivz d sa sb w)
        (fun _ _ _ _ hg hga hgb => by
          have hs := step_of_codeAt_sdivz hg; rw [hsh, hm, hga, hgb, hf] at hs; exact hs)
        hcode hrel hreq hlen ha hb
    | none =>
      simp only [hw, hne0, Bool.false_or, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        at hreq hcode ⊢
      have hn64 : n < 64 := Nat.lt_of_le_of_ne hsup (fun h64 => by subst h64; cases hw)
      let q := evalSdiv0 RB64.Width.w64.shift RB64.Width.w64.mask
        (sext64 (UInt8.ofNat (64 - n)) (encVal va)).toUInt64
        (sext64 (UInt8.ofNat (64 - n)) (encVal vb)).toUInt64
      have hq_mask : q &&& widthMask n = encVal vr :=
        (evalSdiv0_w64_of_exotic hpos hn64 va vb).trans hf
      exact reachIn_emitSignedDiv_exotic h65 s vs hpos hn64 a b va vb vr q .sdivz
        (fun _ _ _ _ hg hga hgb => by
          have hs := step_of_codeAt_sdivz hg; rw [hga, hgb] at hs; exact hs)
        hq_mask hcode hrel hreq hlen ha hb

end

end LeanQbe.T.FastInterp.RB64
