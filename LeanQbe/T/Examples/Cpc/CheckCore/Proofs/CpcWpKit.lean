/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
import LeanQbe.T.Logic.BvBits
import LeanQbe.T.Logic.BytesWord
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Unified CheckCore FrameCalc WP Tactic & Combinator Kit (`Cpc.CheckCore.Proofs.CpcWpKit`)

Shared `<= std3` (`set_option framecalc.check true`) FrameCalc WP
proof foundation for `Cpc.CheckCore.Proofs.*` (`Validate`, `Replay`, `Rules`, and `Sub`):

1. **BitVec, Branch-Guard, & Record Bit-Field Decoders:** C0 branch condition inversions,
   32/64-bit shift/offset arithmetic, `CpcNodeRec.op_ar` and `CpcStepHdr.opc_flags` decoders.
2. **`BytesSlice`, Disjoint Byte-Span Splitting, & Word-Stream Sub-Slices:** reversible
   `sliceBytes` focusing, ordered/disjoint/optional two-span `bytes` splitting, and `bytesOf`
   `i32`/`i64` ↔ `auxRd32`/`auxRd64` sub-slice projections.
3. **`DagMem`, `CpcWork` Separation & Scratch Carving, & `RawDagCtx`/`RawStepRuleActiveCtx`
   Unpackers:** `CpcWork.At` unfolding, state/fact focusing, `i32` stack & mutable byte-buffer
   scratch carving/restoration, and `O(1)` active-step unpackers.
4. **`rawResolvePrems?` & Step-Argument Resolution:** list/indexed premise resolution inversions
   over `decodeRawFacts` and `u32AtBytes` step-argument list constructors.
5. **`O(1)` FrameCalc C0 Load/Store & Helper-Call WP Steppers:** `CpcNodeRec`/`CpcProbHdr`/
   `CpcCertHdr`/`CpcState` array/record steppers and `RawDagCtx`-aware call wrappers for
   `cpc_node_addr`, `cpc_node_spack`, `cpc_node_pool_base`, `cpc_rd_u32`, `cpc_aux_rd32/64`,
   `cpc_cert_aux_off`, `cpc_unwrap_not`, `cpc_match_not`, `cpc_bin_children`, `cpc_node_is_var_sym`.
6. **Shared Sub-Checker Combinators (`cpc_sub_aux_span_ok` & `cpc_validate_vmap_spack`):**
   single- and dual-span `CERT.AUX` guard/slice/memory combinators, the shared C0 `vmap`
   `cpc_node_spack` loop WP combinator, equality/disequality literal header unwrapping, and
   8-byte-aligned sub-workspace clamping.
7. **Unified Scoped Tactic & Term Macro Kit (isolated in `CpcWpKit` subnamespace):** opt-in via
   `open scoped CpcWpKit` so macros (including `"rlen"`) never leak into `Cpc.CheckCore.Proofs`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs

section CoreProofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.BvBits LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. BitVec, C0 Branch-Guard, & Record Bit-Field Decoding Lemmas -/

public theorem cpc_pack_u32_pair_props (c0 c1 : BitVec 32) :
    let pq : BitVec 64 := BitVec.setWidth 64 c0 ||| (BitVec.setWidth 64 c1 <<< (32 : Nat))
    BitVec.setWidth 32 pq = c0 ∧
    BitVec.setWidth 32 (pq >>> (32 : BitVec 64)) = c1 ∧
    BitVec.setWidth 32 (pq >>> (32 : Nat)) = c1 ∧
    (c0 ≠ 0xFFFFFFFF#32 → pq ≠ 0xFFFFFFFFFFFFFFFF#64) := by
  dsimp only
  have hlo : BitVec.setWidth 32
      (BitVec.setWidth 64 c0 ||| (BitVec.setWidth 64 c1 <<< (32 : Nat))) = c0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, Nat.lt_trans hi (by decide : 32 < 64), decide_true, Bool.true_and,
      Bool.not_true, Bool.false_and, Bool.or_false]
  have hhi : BitVec.setWidth 32
      ((BitVec.setWidth 64 c0 ||| (BitVec.setWidth 64 c1 <<< (32 : Nat))) >>> (32 : Nat)) =
      c1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h64 : 32 + i < 64 := Nat.add_lt_add_left hi 32
    have hge : ¬ 32 + i < 32 := Nat.not_lt.mpr (Nat.le_add_right 32 i)
    have hc0 : c0.getLsbD (32 + i) = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le c0.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 32 i)))
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, hi, h64, hge, Nat.lt_trans hi (by decide : 32 < 64), hc0,
      decide_true, decide_false, Bool.true_and, Bool.not_false, Bool.false_or,
      Nat.add_sub_cancel_left]
  refine ⟨hlo, by simpa [BitVec.ushiftRight_eq'] using hhi, hhi, fun hc0 hpq => hc0 ?_⟩
  rw [← hlo, hpq]; rfl

public theorem cpc_u16_eq_of_bv32 {u v : UInt16}
    (h : BitVec.ofNat 32 u.toNat = BitVec.ofNat 32 v.toNat) : u = v := by
  have htn := congrArg BitVec.toNat h
  rw [bv_toNat_ofNat_lt (Nat.lt_trans u.toNat_lt (by decide)),
      bv_toNat_ofNat_lt (Nat.lt_trans v.toNat_lt (by decide))] at htn
  exact (u16_eq_iff u v).mpr htn

private theorem arity_toNat_inj {a b : ArityCode}
    (h : a.toUInt16.toNat = b.toUInt16.toNat) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

public theorem cpc_arity_eq_of_bv32 {a b : ArityCode}
    (h : BitVec.ofNat 32 a.toUInt16.toNat = BitVec.ofNat 32 b.toUInt16.toNat) : a = b :=
  arity_toNat_inj (congrArg UInt16.toNat (cpc_u16_eq_of_bv32 h))

public theorem cpc_raw_op_ar_decode {raw : CpcNodeRec} {nr : NodeRec}
    (hop : (raw.op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat)
    (har : (raw.op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat) :
    (∀ (opC : UInt16) (arC : ArityCode),
      raw.op_ar = BitVec.ofNat 32 (opC.toNat + arC.toUInt16.toNat * 65536) ↔
        (nr.ar = arC ∧ nr.op = opC)) ∧
    (∀ (opC : UInt16),
      (raw.op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 opC.toNat ↔ nr.op = opC) ∧
    (∀ (arC : ArityCode),
      (raw.op_ar >>> 16) = BitVec.ofNat 32 arC.toUInt16.toNat ↔ nr.ar = arC) := by
  have hopLt0 : nr.op.toNat < 65536 := nr.op.toBitVec.isLt
  have harLt0 : nr.ar.toUInt16.toNat < 65536 := nr.ar.toUInt16.toBitVec.isLt
  have hloNat : raw.op_ar.toNat % 65536 = nr.op.toNat := by
    have h1 := congrArg BitVec.toNat hop
    rw [BitVec.toNat_and, show (0xFFFF#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hopLt0 (by decide))] at h1
    exact h1
  have hhiNat : raw.op_ar.toNat / 65536 = nr.ar.toUInt16.toNat := by
    have h1 := congrArg BitVec.toNat har
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans harLt0 (by decide))] at h1
    exact h1
  have hrawDecomp : raw.op_ar.toNat = nr.op.toNat + nr.ar.toUInt16.toNat * 65536 := by
    have hdm := Nat.div_add_mod raw.op_ar.toNat 65536
    rw [hhiNat, hloNat] at hdm; omega
  refine ⟨fun opC arC => ?_, fun opC => ?_, fun arC => ?_⟩
  · have hopCLt : opC.toNat < 65536 := opC.toBitVec.isLt
    have harCLt : arC.toUInt16.toNat < 65536 := arC.toUInt16.toBitVec.isLt
    have hsumLt : opC.toNat + arC.toUInt16.toNat * 65536 < 2 ^ 32 := by omega
    refine ⟨fun hEq => ?_, fun ⟨hA, hO⟩ => ?_⟩
    · have htn := congrArg BitVec.toNat hEq
      rw [hrawDecomp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsumLt] at htn
      exact ⟨arity_toNat_inj (by omega), UInt16.toNat_inj.mp (by omega)⟩
    · subst hA hO; apply BitVec.eq_of_toNat_eq
      rw [hrawDecomp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsumLt]
  · rw [hop]; exact ⟨cpc_u16_eq_of_bv32, fun h => by rw [h]⟩
  · rw [har]; exact ⟨cpc_arity_eq_of_bv32, fun h => by rw [h]⟩

public theorem cpc_stepHdr_opc_props {sh : CpcStepHdr} {hdr : StepHeader}
    (hm : sh.toWire = hdr) :
    let opcW : BitVec 32 := sh.opc_flags &&& 0xFFFF#32
    sh.concl = hdr.concl.toBitVec ∧
    sh.n_prem = hdr.nPrem.toBitVec ∧
    sh.n_arg = hdr.nArg.toBitVec ∧
    ((sh.opc_flags >>> 16) = 0#32 ↔ hdr.flags = stepFlagNone) ∧
    opcW.toNat < 2 ^ 16 ∧
    UInt16.ofNat opcW.toNat = hdr.opc ∧
    ∀ (c16 : UInt16), opcW = BitVec.ofNat 32 c16.toNat ↔ hdr.opc = c16 := by
  dsimp only
  have hf := stepHdr_fields_of_toWire (sh := sh) hm
  have hopcLt : (sh.opc_flags &&& 0xFFFF#32).toNat < 2 ^ 16 := by
    rw [← hf.2.1]; exact hdr.opc.toBitVec.isLt
  refine ⟨(congrArg UInt32.toBitVec hf.2.2.2.1).symm,
    (congrArg UInt32.toBitVec hf.2.2.2.2.1).symm,
    (congrArg UInt32.toBitVec hf.2.2.2.2.2).symm,
    hf.2.2.1, hopcLt, hf.1.symm, fun c16 => ?_⟩
  have hcLt : c16.toNat < 2 ^ 32 := Nat.lt_trans c16.toBitVec.isLt (by decide)
  have hoLt : hdr.opc.toNat < 2 ^ 32 := Nat.lt_trans hdr.opc.toBitVec.isLt (by decide)
  refine ⟨fun h => UInt16.toNat_inj.mp ?_, fun h => BitVec.eq_of_toNat_eq ?_⟩
  · rw [hf.2.1, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcLt]
  · rw [← h, ← hf.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoLt]

public theorem cpc_bool_ret_sound {b : Bool} {P : Prop} {Q : Post [i64]} {m : Mem 64}
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) → (r = 1#64 → P) → Q (r, ()) m)
    (hP : b = true → P) :
    Q (if b then 1#64 else 0#64, ()) m := by
  by_cases hb : b = true
  · rw [ite_eq_left hb]; exact hQ 1#64 (Or.inr rfl) fun _ => hP hb
  · rw [ite_eq_right hb]; exact hQ 0#64 (Or.inl rfl) fun h => absurd h (by decide)

public theorem bv64_bounds52_of_ugt_false {x : BitVec 64}
    (h : (0x1FFFFFFFFFFFFE#64 : BitVec 64).ult (x + 0xFFFFFFFFFFFFF#64) = false) :
    -0x10000000000000 < x.toInt ∧ x.toInt < 0x10000000000000 := by
  have hle : (x + 0xFFFFFFFFFFFFF#64).toNat ≤ 0x1FFFFFFFFFFFFE := by
    rw [BitVec.ult, decide_eq_false_iff_not] at h
    change ¬ 0x1FFFFFFFFFFFFE < (x + 0xFFFFFFFFFFFFF#64).toNat at h; omega
  have hadd : (x + 0xFFFFFFFFFFFFF#64).toNat = (x.toNat + 0xFFFFFFFFFFFFF) % 2 ^ 64 := by
    rw [BitVec.toNat_add]; rfl
  rw [hadd] at hle; have hxLt := x.isLt; have hcond := BitVec.toInt_eq_toNat_cond x
  split at hcond <;> omega

public theorem bv64_add_toInt_exact {a b : BitVec 64}
    (hlo : -(2 ^ 62 : Int) ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 62) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]; exact Int.bmod_eq_of_le (by omega) (by omega)

public theorem bv64_sub_toInt_exact {a b : BitVec 64}
    (hlo : -(2 ^ 62 : Int) ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt < 2 ^ 62) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]; exact Int.bmod_eq_of_le (by omega) (by omega)

public theorem bv64_mul_toInt_exact {a b : BitVec 64}
    (hlo : -(2 ^ 62 : Int) ≤ a.toInt * b.toInt) (hhi : a.toInt * b.toInt < 2 ^ 62) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [BitVec.toInt_mul]; exact Int.bmod_eq_of_le (by omega) (by omega)

public theorem bv64_neg_toInt_exact {a : BitVec 64}
    (hlo : -(2 ^ 62 : Int) < a.toInt) (hhi : a.toInt < 2 ^ 62) :
    (-a).toInt = -a.toInt := by
  rw [BitVec.toInt_neg]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv64_sle_false_lt {a b : BitVec 64} (h : BitVec.sle a b = false) :
    b.toInt < a.toInt := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not] at h; omega

public theorem bv64_gt_neg52 {x : BitVec 64}
    (h : BitVec.sle x (-4503599627370496#64) = false) : -0x10000000000000 < x.toInt :=
  bv64_sle_false_lt h

public theorem bv64_lt_pos52 {x : BitVec 64}
    (h : BitVec.sle 4503599627370496#64 x = false) : x.toInt < 0x10000000000000 :=
  bv64_sle_false_lt h

public theorem bv64_gt_neg53 {x : BitVec 64}
    (h : BitVec.sle x (-9007199254740992#64) = false) : -0x20000000000000 < x.toInt :=
  bv64_sle_false_lt h

public theorem bv64_lt_pos53 {x : BitVec 64}
    (h : BitVec.sle 9007199254740992#64 x = false) : x.toInt < 0x20000000000000 :=
  bv64_sle_false_lt h

public theorem bv64_gt_neg28 {x : BitVec 64}
    (h : BitVec.sle x (-268435456#64) = false) : -0x10000000 < x.toInt :=
  bv64_sle_false_lt h

public theorem bv64_lt_pos28 {x : BitVec 64}
    (h : BitVec.sle 268435456#64 x = false) : x.toInt < 0x10000000 :=
  bv64_sle_false_lt h

public theorem bv64_signed_shift_off {num : BitVec 64}
    (hlo : -0x10000000000000 < num.toInt) (hhi : num.toInt < 0x10000000000000) :
    (num + 0x10000000000000#64).toNat < 0x20000000000000 ∧
    ((num + 0x10000000000000#64).toNat : Int) - 0x10000000000000 = num.toInt := by
  rw [BitVec.toInt_eq_toNat_cond] at hlo hhi ⊢; rw [BitVec.toNat_add]
  change (num.toNat + 0x10000000000000) % 2 ^ 64 < 0x20000000000000 ∧
    (((num.toNat + 0x10000000000000) % 2 ^ 64 : Nat) : Int) - 0x10000000000000 = _
  by_cases h2 : 2 * num.toNat < 2 ^ 64 <;> simp only [h2, ↓reduceIte] at hlo hhi ⊢ <;> omega

public theorem bv64_sub_off52_toInt {r : BitVec 64} (hr : r.toNat < 0x20000000000000) :
    (r - 0x10000000000000#64).toInt = (r.toNat : Int) - 0x10000000000000 := by
  rw [BitVec.toInt_sub]
  have h1 : r.toInt = (r.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have h2 : (0x10000000000000#64 : BitVec 64).toInt = 0x10000000000000 := by decide
  rw [h1, h2]; exact Int.bmod_eq_of_le (by omega) (by omega)

public theorem bv64_toInt_of_toNat_lt52 {x : BitVec 64} (hx : x.toNat < 0x10000000000000) :
    x.toInt = (x.toNat : Int) ∧ (-x).toInt = -(x.toNat : Int) := by
  have h1 : x.toInt = (x.toNat : Int) := by
    have h2 := BitVec.toInt_eq_toNat_cond x; split at h2 <;> omega
  refine ⟨h1, ?_⟩
  rw [BitVec.toInt_neg_of_ne_intMin, h1]
  intro hm; have hi : (BitVec.intMin 64).toInt = -(2 ^ 63 : Int) := by decide
  rw [hm, hi] at h1; omega

public theorem cpc_bv64_shl2_toNat {x : BitVec 64} (hx : 4 * x.toNat < 2 ^ 64) :
    (x <<< (2 : BitVec 64)).toNat = 4 * x.toNat := by
  change (x <<< (2 : Nat)).toNat = 4 * x.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

public theorem cpc_bv64_shl3_toNat {x : BitVec 64} (hx : 8 * x.toNat < 2 ^ 64) :
    (x <<< (3 : BitVec 64)).toNat = 8 * x.toNat := by
  change (x <<< (3 : Nat)).toNat = 8 * x.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

public theorem cpc_bv64_shl3_nat_toNat {x : BitVec 64} (hx : 8 * x.toNat < 2 ^ 64) :
    (x <<< (3 : Nat)).toNat = 8 * x.toNat := cpc_bv64_shl3_toNat hx

public theorem cpc_bv64_align8_add_shl2 {off : Nat} (n : BitVec 32) (hoff : off < 2 ^ 44) :
    ((BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< (2 : BitVec 64))) + 7#64) &&& ~~~7#64 =
      BitVec.ofNat 64 (Wire.align8 (off + 4 * n.toNat)) := by
  have hn := n.isLt
  have hsh : BitVec.setWidth 64 n <<< (2 : BitVec 64) = BitVec.ofNat 64 (4 * n.toNat) :=
    bv32_sw64_shl2_eq n
  rw [hsh]
  have hsum : (BitVec.ofNat 64 off + BitVec.ofNat 64 (4 * n.toNat)).toNat = off + 4 * n.toNat := by
    rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega),
      bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [show (~~~7#64 : BitVec 64) = 0xFFFFFFFFFFFFFFF8#64 by decide,
    bv64_align8_eq (by rw [hsum]; omega), hsum]

public theorem cpc_bv64_align8_add_shl2_nat {off : Nat} (n : BitVec 32) (hoff : off < 2 ^ 44) :
    ((BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< (2 : Nat))) + 7#64) &&& ~~~7#64 =
      BitVec.ofNat 64 (Wire.align8 (off + 4 * n.toNat)) :=
  ((show BitVec.setWidth 64 n <<< (2 : BitVec 64) = BitVec.setWidth 64 n <<< (2 : Nat) from
    BitVec.shiftLeft_eq')) ▸ cpc_bv64_align8_add_shl2 n hoff

/-! ## 2. `BytesSlice`, Disjoint Byte-Span Splitting, & Word-Stream Sub-Slices -/

private theorem sliceBytes_len {bs : List UInt8} {off len : Nat} (h : off + len ≤ bs.length) :
    (sliceBytes bs off len).length = len := by
  unfold sliceBytes; simp [List.length_take, List.length_drop]; omega

/-- Reversible single-span byte focusing: splits `bytes base bs` at `(off, len)` into
`bytes ptr (sliceBytes bs off len)` with a restoration frame back to `(bytes base bs ⋆ R)`. -/
public theorem cpc_bytes_focus_slice {base ptr : BitVec 64} {bs : List UInt8}
    {off len : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hptr : ptr = base + BitVec.ofNat 64 off)
    (hbnd : off + len ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    sliceBytes bs off len = (bs.drop off).take len ∧
    (sliceBytes bs off len).length = len ∧
    ∃ F : Mem 64 → Prop,
      (bytes ptr (sliceBytes bs off len) ⋆ F) m ∧
      ∀ m', (bytes ptr (sliceBytes bs off len) ⋆ F) m' → (bytes base bs ⋆ R) m' := by
  have hsp := bytes_slice base bs off len hbnd hfit
  refine ⟨rfl, sliceBytes_len hbnd, bytes base (bs.take off) ⋆
    bytes (base + BitVec.ofNat 64 (off + len)) (bs.drop (off + len)) ⋆ R,
    ?_, fun m' hm' => ?_⟩
  · have h1 := hm; rw [hsp, ← hptr] at h1; unfold sliceBytes; framecalc using h1
  · have h1 : ((bytes (base + BitVec.ofNat 64 off) ((bs.drop off).take len) ⋆
        (bytes base (bs.take off) ⋆
         bytes (base + BitVec.ofNat 64 (off + len)) (bs.drop (off + len)))) ⋆ R) m' := by
      rw [← hptr]; unfold sliceBytes at hm'; framecalc using hm'
    rwa [← hsp] at h1

public theorem cpc_bytes_split_two_ordered (a : BitVec 64) (bs : List UInt8)
    (o1 l1 o2 l2 : Nat) (h12 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ bs.length)
    (hfit : bs.length ≤ 2 ^ 64) :
    ∃ F : Mem 64 → Prop,
      bytes a bs =
        (bytes (a + BitVec.ofNat 64 o1) ((bs.drop o1).take l1) ⋆
         bytes (a + BitVec.ofNat 64 o2) ((bs.drop o2).take l2) ⋆ F) := by
  have hs1 := bytes_slice a bs o1 l1 (by omega) hfit
  have hs2 := bytes_slice (a + BitVec.ofNat 64 (o1 + l1)) (bs.drop (o1 + l1))
    (o2 - (o1 + l1)) l2 (by simp only [List.length_drop]; omega)
    (by simp only [List.length_drop]; omega)
  have hp2 : a + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1)) =
      a + BitVec.ofNat 64 o2 := by rw [ptr_add_ofNat_assoc]; congr 2; omega
  have hd2 : ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1))).take l2 = (bs.drop o2).take l2 := by
    rw [List.drop_drop, show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega]
  rw [hp2, hd2] at hs2
  refine ⟨bytes a (bs.take o1) ⋆
    bytes (a + BitVec.ofNat 64 (o1 + l1)) ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ⋆
    bytes (a + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1) + l2))
      ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1) + l2)), by rw [hs1, hs2]; sep_perm⟩

public theorem cpc_bytes_split_two_disjoint (a : BitVec 64) (bs : List UInt8)
    (o1 l1 o2 l2 : Nat) (he1 : o1 + l1 ≤ bs.length) (he2 : o2 + l2 ≤ bs.length)
    (hdisj : o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1) (hfit : bs.length ≤ 2 ^ 64) :
    ∃ F : Mem 64 → Prop,
      bytes a bs =
        (bytes (a + BitVec.ofNat 64 o1) ((bs.drop o1).take l1) ⋆
         bytes (a + BitVec.ofNat 64 o2) ((bs.drop o2).take l2) ⋆ F) := by
  rcases hdisj with h12 | h21
  · exact cpc_bytes_split_two_ordered a bs o1 l1 o2 l2 h12 he2 hfit
  · rcases cpc_bytes_split_two_ordered a bs o2 l2 o1 l1 h21 he1 hfit with ⟨F, hF⟩
    exact ⟨F, by rw [hF]; sep_perm⟩

public theorem cpc_bytes_split_two_opt (a : BitVec 64) (bs : List UInt8)
    (o1 l1 o2 l2 : Nat) (he1 : o1 + l1 ≤ bs.length) (he2 : o2 + l2 ≤ bs.length)
    (hdisj : l2 = 0 ∨ o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1) (hfit : bs.length ≤ 2 ^ 64) :
    ∃ F : Mem 64 → Prop,
      bytes a bs =
        (bytes (a + BitVec.ofNat 64 o1) ((bs.drop o1).take l1) ⋆
         bytes (a + BitVec.ofNat 64 o2) ((bs.drop o2).take l2) ⋆ F) := by
  rcases hdisj with rfl | hdisj'
  · have hs1 := bytes_slice a bs o1 l1 he1 hfit
    refine ⟨bytes a (bs.take o1) ⋆ bytes (a + BitVec.ofNat 64 (o1 + l1)) (bs.drop (o1 + l1)), ?_⟩
    simp only [List.take_zero, bytes_nil]; rw [hs1]; sep_perm
  · exact cpc_bytes_split_two_disjoint a bs o1 l1 o2 l2 he1 he2 hdisj' hfit

private theorem nat_recombine4 {n : Nat} (hn : n < 2 ^ 32) :
    n / 2 ^ (8 * 0) % 256 % 2 ^ 8 + 256 * (n / 2 ^ (8 * 1) % 256 % 2 ^ 8) +
      65536 * (n / 2 ^ (8 * 2) % 256 % 2 ^ 8) +
      16777216 * (n / 2 ^ (8 * 3) % 256 % 2 ^ 8) = n := by
  have hm : ∀ k, k % 256 % 2 ^ 8 = k % 256 := fun k => Nat.mod_eq_of_lt (Nat.mod_lt k (by decide))
  have q0 := Nat.div_add_mod n 256; have q1 := Nat.div_add_mod (n / 256) 256
  have q2 := Nat.div_add_mod (n / 65536) 256
  have h2' : n / 256 / 256 = n / 65536 := Nat.div_div_eq_div_mul n 256 256
  have h3 : n / 2 ^ (8 * 3) = n / 65536 / 256 := (Nat.div_div_eq_div_mul n 65536 256).symm
  have htop : n / 65536 / 256 < 256 :=
    Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hn (by decide)))
  rw [hm, hm, hm, hm, Nat.div_one, show 2 ^ (8 * 1) = 256 from rfl,
    show 2 ^ (8 * 2) = 65536 from rfl, h3, Nat.mod_eq_of_lt htop]
  rw [h2'] at q1; omega

private theorem auxRd32_toBytes4 (w : BitVec 32) :
    auxRd32 (Int.toBytes 4 w.toInt) 0 = BitVec.setWidth 64 w := by
  have hw := w.isLt
  rw [BytesWord.int_toBytes4_eq_u32ToBytesLE]
  apply BitVec.eq_of_toNat_eq
  rw [bv_toNat_setWidth_of_le (w := 64) w (by decide)]
  simp only [auxRd32, BytesWord.u32ToBytesLE, List.getD_cons_zero, List.getD_cons_succ,
    BytesWord.byteOf_eq_ofNat, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']
  rw [nat_recombine4 hw, bv_toNat_ofNat_lt (Nat.lt_trans hw (by decide))]

private theorem auxRd32_bytesOf_i32_at :
    ∀ (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length),
      auxRd32 (bytesOf (t := i32) ws) (4 * i) = BitVec.setWidth 64 (ws[i]'hi)
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | w :: rest, 0, _ => by
    change auxRd32 (Int.toBytes 4 w.toInt ++ bytesOf (t := i32) rest) 0 = BitVec.setWidth 64 w
    rw [← auxRd32_take (n := 4) (by decide), List.take_left' (Int.toBytes_length 4 w.toInt)]
    exact auxRd32_toBytes4 w
  | w :: rest, i + 1, hi => by
    change auxRd32 (Int.toBytes 4 w.toInt ++ bytesOf (t := i32) rest) (4 * (i + 1)) = _
    rw [show 4 * (i + 1) = 4 + 4 * i by omega, ← auxRd32_drop,
      List.drop_left' (Int.toBytes_length 4 w.toInt)]
    exact auxRd32_bytesOf_i32_at rest i (Nat.lt_of_succ_lt_succ hi)

public theorem auxRd32_slice_i32 {bs : List UInt8} {off : Nat} {ws : List (BitVec 32)}
    (_hbnd : off + 4 * ws.length ≤ bs.length)
    (hbs : bytesOf (t := i32) ws = (bs.drop off).take (4 * ws.length))
    {i : Nat} (hi : i < ws.length) :
    auxRd32 bs (off + 4 * i) = BitVec.setWidth 64 (ws[i]'hi) := by
  rw [← auxRd32_drop, ← auxRd32_take (n := 4 * ws.length) (by omega), ← hbs]
  exact auxRd32_bytesOf_i32_at ws i hi

private theorem bytesOf32_length (ws : List (BitVec 32)) :
    (bytesOf (t := i32) ws).length = 4 * ws.length := bytesOf_length (t := i32) ws

public theorem bytesOf32_inj {w1 w2 : List (BitVec 32)}
    (h : bytesOf (t := i32) w1 = bytesOf (t := i32) w2) : w1 = w2 := by
  have hlen : w1.length = w2.length := by
    have h1 := congrArg List.length h; rw [bytesOf32_length, bytesOf32_length] at h1; omega
  apply List.ext_getElem hlen; intro k hk1 hk2
  have heq64 := (h ▸ auxRd32_bytesOf_i32_at w1 k hk1).symm.trans (auxRd32_bytesOf_i32_at w2 k hk2)
  rw [← bv32_setWidth64_setWidth32 (w1[k]'hk1), ← bv32_setWidth64_setWidth32 (w2[k]'hk2), heq64]

private theorem bytesOf_app_gen {t : Ty} (a b : List (Val t)) :
    bytesOf (t := t) (a ++ b) = bytesOf (t := t) a ++ bytesOf (t := t) b :=
  List.flatMap_append

private theorem bytesOf_subslice_gen {t : Ty} {w : Nat}
    (hboLen : ∀ xs : List (Val t), (bytesOf (t := t) xs).length = w * xs.length)
    {bs : List UInt8} {baseOff : Nat} {ps : List (Val t)}
    (hbs : bytesOf (t := t) ps = (bs.drop baseOff).take (w * ps.length))
    (lo cnt : Nat) (hle : lo + cnt ≤ ps.length) :
    let sub := (ps.drop lo).take cnt
    sub.length = cnt ∧
    bytesOf (t := t) sub = (bs.drop (baseOff + w * lo)).take (w * cnt) := by
  intro sub
  have hsubLen : sub.length = cnt := by simp [sub]; omega
  refine ⟨hsubLen, ?_⟩
  have hsplit1 : ps = ps.take lo ++ sub ++ ps.drop (lo + cnt) := by
    have h2 := (List.take_append_drop cnt (ps.drop lo)).symm
    rw [List.drop_drop] at h2
    rw [List.append_assoc]; exact (List.take_append_drop lo ps).symm.trans (congrArg _ h2)
  have h1 : ((bytesOf (t := t) ps).drop (w * lo)).take (w * cnt) = bytesOf (t := t) sub := by
    conv => lhs; rw [hsplit1, bytesOf_app_gen, bytesOf_app_gen]
    have hpreL : (bytesOf (t := t) (ps.take lo)).length = w * lo := by
      rw [hboLen]; simp [Nat.min_eq_left (by omega : lo ≤ ps.length)]
    rw [List.append_assoc, List.drop_left' hpreL, List.take_left' (by rw [hboLen, hsubLen])]
  rw [hbs] at h1; rw [← h1]
  have hmin : w * cnt ≤ w * ps.length - w * lo := by
    rw [← Nat.mul_sub]; exact Nat.mul_le_mul_left w (by omega)
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left hmin]

public theorem bytesOf32_subslice {bs : List UInt8} {baseOff : Nat} {ps : List (BitVec 32)}
    (_hbnd : baseOff + 4 * ps.length ≤ bs.length)
    (hbs : bytesOf (t := i32) ps = (bs.drop baseOff).take (4 * ps.length))
    (lo cnt : Nat) (hle : lo + cnt ≤ ps.length) :
    let sub := (ps.drop lo).take cnt
    sub.length = cnt ∧
    bytesOf (t := i32) sub = (bs.drop (baseOff + 4 * lo)).take (4 * cnt) :=
  bytesOf_subslice_gen (t := i32) (w := 4) bytesOf32_length hbs lo cnt hle

private theorem auxRd64_toBytes8 (w : BitVec 64) : auxRd64 (Int.toBytes 8 w.toInt) 0 = w := by
  have hw := w.isLt
  rw [BytesWord.int_toBytes8_eq_u64ToBytesLE]
  apply BitVec.eq_of_toNat_eq
  unfold auxRd64
  rw [cpc_bv64_or_shl32_toNat (auxRd32_lt _ _) (auxRd32_lt _ _)]
  simp only [auxRd32, BytesWord.u64ToBytesLE, Nat.zero_add, List.getD_cons_zero,
    List.getD_cons_succ, BytesWord.byteOf_eq_ofNat, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']
  have hdiv : ∀ a b : Nat, 0 < a → a * (256 * b) = 2 ^ 32 →
      w.toNat / a % 256 = (w.toNat % 2 ^ 32) / a % 256 := fun a b ha hab => by
    have hd : a * (256 * (b * (w.toNat / 2 ^ 32))) + w.toNat % 2 ^ 32 = w.toNat := by
      rw [← Nat.mul_assoc 256, ← Nat.mul_assoc a, hab]; exact Nat.div_add_mod w.toNat (2 ^ 32)
    conv => lhs; rw [← hd]
    rw [Nat.mul_add_div ha, Nat.mul_add_mod]
  have hlo : w.toNat / 2 ^ (8 * 0) % 256 % 2 ^ 8 +
      256 * (w.toNat / 2 ^ (8 * 1) % 256 % 2 ^ 8) +
      65536 * (w.toNat / 2 ^ (8 * 2) % 256 % 2 ^ 8) +
      16777216 * (w.toNat / 2 ^ (8 * 3) % 256 % 2 ^ 8) = w.toNat % 2 ^ 32 := by
    rw [hdiv (2 ^ (8 * 0)) (2 ^ 24) (by decide) rfl, hdiv (2 ^ (8 * 1)) (2 ^ 16) (by decide) rfl,
      hdiv (2 ^ (8 * 2)) (2 ^ 8) (by decide) rfl, hdiv (2 ^ (8 * 3)) 1 (by decide) rfl]
    exact nat_recombine4 (Nat.mod_lt _ (by decide))
  have hhiLt : w.toNat / 2 ^ 32 < 2 ^ 32 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hw (by decide))
  have hhi : w.toNat / 2 ^ (8 * 4) % 256 % 2 ^ 8 +
      256 * (w.toNat / 2 ^ (8 * 5) % 256 % 2 ^ 8) +
      65536 * (w.toNat / 2 ^ (8 * 6) % 256 % 2 ^ 8) +
      16777216 * (w.toNat / 2 ^ (8 * 7) % 256 % 2 ^ 8) = w.toNat / 2 ^ 32 := by
    have hs : ∀ k, w.toNat / (2 ^ 32 * 2 ^ (8 * k)) = w.toNat / 2 ^ 32 / 2 ^ (8 * k) :=
      fun k => (Nat.div_div_eq_div_mul w.toNat (2 ^ 32) (2 ^ (8 * k))).symm
    change w.toNat / (2 ^ 32 * 2 ^ (8 * 0)) % 256 % 2 ^ 8 +
      256 * (w.toNat / (2 ^ 32 * 2 ^ (8 * 1)) % 256 % 2 ^ 8) +
      65536 * (w.toNat / (2 ^ 32 * 2 ^ (8 * 2)) % 256 % 2 ^ 8) +
      16777216 * (w.toNat / (2 ^ 32 * 2 ^ (8 * 3)) % 256 % 2 ^ 8) = _
    rw [hs 0, hs 1, hs 2, hs 3]; exact (nat_recombine4 hhiLt).trans (Nat.div_one _).symm
  rw [hlo, hhi, bv_toNat_ofNat_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
    bv_toNat_ofNat_lt (Nat.lt_trans hhiLt (by decide))]
  have hdm := Nat.div_add_mod w.toNat (2 ^ 32); omega

public theorem auxRd64_bytesOf_i64_at :
    ∀ (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length),
      auxRd64 (bytesOf (t := i64) ws) (8 * i) = ws[i]'hi
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | w :: rest, 0, _ => by
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest) 0 = w
    rw [← auxRd64_take (n := 8) (by decide), List.take_left' (Int.toBytes_length 8 w.toInt)]
    exact auxRd64_toBytes8 w
  | w :: rest, i + 1, hi => by
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest) (8 * (i + 1)) = _
    rw [show 8 * (i + 1) = 8 + 8 * i by omega, ← auxRd64_drop,
      List.drop_left' (Int.toBytes_length 8 w.toInt)]
    exact auxRd64_bytesOf_i64_at rest i (Nat.lt_of_succ_lt_succ hi)

public theorem auxRd64_slice_i64 {bs : List UInt8} {off : Nat} {ws : List (BitVec 64)}
    (_hbnd : off + 8 * ws.length ≤ bs.length)
    (hbs : bytesOf (t := i64) ws = (bs.drop off).take (8 * ws.length))
    {i : Nat} (hi : i < ws.length) :
    auxRd64 bs (off + 8 * i) = ws[i]'hi := by
  rw [← auxRd64_drop, ← auxRd64_take (n := 8 * ws.length) (by omega), ← hbs]
  exact auxRd64_bytesOf_i64_at ws i hi

public theorem bytesOf64_length (ws : List (BitVec 64)) :
    (bytesOf (t := i64) ws).length = 8 * ws.length := bytesOf_length (t := i64) ws

public theorem bytesOf64_inj {w1 w2 : List (BitVec 64)}
    (h : bytesOf (t := i64) w1 = bytesOf (t := i64) w2) : w1 = w2 := by
  have hlen : w1.length = w2.length := by
    have h1 := congrArg List.length h; rw [bytesOf64_length, bytesOf64_length] at h1; omega
  apply List.ext_getElem hlen; intro k hk1 hk2
  exact (h ▸ auxRd64_bytesOf_i64_at w1 k hk1).symm.trans (auxRd64_bytesOf_i64_at w2 k hk2)

public theorem bytesOf64_subslice {bs : List UInt8} {baseOff : Nat} {ps : List (BitVec 64)}
    (_hbnd : baseOff + 8 * ps.length ≤ bs.length)
    (hbs : bytesOf (t := i64) ps = (bs.drop baseOff).take (8 * ps.length))
    (lo cnt : Nat) (hle : lo + cnt ≤ ps.length) :
    let sub := (ps.drop lo).take cnt
    sub.length = cnt ∧
    bytesOf (t := i64) sub = (bs.drop (baseOff + 8 * lo)).take (8 * cnt) :=
  bytesOf_subslice_gen (t := i64) (w := 8) bytesOf64_length hbs lo cnt hle

/-! ## 3. `DagMem`, `CpcWork` Separation & Scratch Carving, & Active-Step Unpackers -/

/-- Combined read-only `PROB ‖ CERT` byte-buffer memory assertion. -/
public abbrev DagMem (in0Ptr : BitVec 64) (in0 : List UInt8)
    (certPtr : BitVec 64) (cert : List UInt8) : Mem 64 → Prop :=
  bytes in0Ptr in0 ⋆ bytes certPtr cert

/-- Standard active-rule / sub-checker memory assertion (`PROB ‖ CERT ‖ CpcWork.At ‖ F`). -/
public abbrev DagWorkMem (in0Ptr certPtr workPtr : BitVec 64)
    (in0 cert : List UInt8) (wl : WorkLayout) (remScr : Nat)
    (ws : CpcWork) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F

private theorem dagMem_to_cpcBufs {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) :
    (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
  unfold cpcBufs; simp only [↓reduceIte]; fperm hm

public theorem cpcWork_at_eq (workPtr : BitVec 64) (wl : WorkLayout) (remScr : Nat)
    (ws : CpcWork) :
    CpcWork.At workPtr wl remScr ws =
      (bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr) := by
  funext m; apply propext
  dsimp only [CpcWork.At, Ws.Schema.At, Ws.At, Ws.Schema.toSetLens, SetLens.toStateLens,
    cpcWorkSchema, List.map, Ws.sepL, Ws.Store.get, CpcWork.state, CpcWork.fact,
    CpcWork.scope, CpcWork.mark]
  constructor <;> intro hm <;> framecalc using hm

public theorem cpcWork_focus_state {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {rem : Nat} {ws : CpcWork}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl rem ws ⋆ F) m) :
    ∃ R : Mem 64 → Prop, (bytes workPtr ws.state.toBytes ⋆ R) m := by
  rw [cpcWork_at_eq] at hm; exact ⟨_, by framecalc using hm⟩

public theorem cpcWork_focus_fact {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {rem : Nat} {ws : CpcWork}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl rem ws ⋆ F) m) :
    ∃ R : Mem 64 → Prop,
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ R) m := by
  rw [cpcWork_at_eq] at hm; exact ⟨_, by framecalc using hm⟩

@[expose] public def cpcWorkRestFrame (in0Ptr certPtr workPtr : BitVec 64)
    (in0 cert : List UInt8) (wl : WorkLayout) (remScr cnt : Nat)
    (ws : CpcWork) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
    region (workPtr + BitVec.ofNat 64 wl.scratchOff + BitVec.ofNat 64 (4 * cnt))
      (remScr - 4 * cnt) ⋆ F

public theorem cpcWork_carve_scratch32 {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {remScr cnt : Nat} {ws : CpcWork}
    {F : Mem 64 → Prop} {m : Mem 64} (hcnt : 4 * cnt ≤ remScr) (hrem : remScr ≤ 2 ^ 64)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m) :
    ∃ stk0 : List (BitVec 32), stk0.length = cnt ∧
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk0 ⋆
        cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr cnt ws F) m := by
  rw [cpcWork_at_eq] at hm
  obtain ⟨stk0, hlen, hmCarved⟩ := region_carve_array32_frame hcnt hrem
    (by fperm hm : (region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) m)
  exact ⟨stk0, hlen, by unfold cpcWorkRestFrame; fperm hmCarved⟩

public theorem cpcWork_restore_scratch32 {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {remScr cnt : Nat} {ws : CpcWork}
    {F : Mem 64 → Prop} {stk : List (BitVec 32)} {m : Mem 64}
    (hcnt : 4 * cnt ≤ remScr) (hrem : remScr ≤ 2 ^ 64) (hlen : stk.length = cnt)
    (hm : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk ⋆
      cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr cnt ws F) m) :
    (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m := by
  have hmM : ((region (workPtr + BitVec.ofNat 64 wl.scratchOff) (4 * cnt) ⋆
      region (workPtr + BitVec.ofNat 64 wl.scratchOff + BitVec.ofNat 64 (4 * cnt))
        (remScr - 4 * cnt)) ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) m := by
    have hreg : ∀ m', array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk m' →
        region (workPtr + BitVec.ofNat 64 wl.scratchOff) (4 * cnt) m' :=
      fun _ h => array_i32_to_region_len hlen (by omega) h
    sep_frame [cpcWorkRestFrame] hm using [hreg]
  rw [region_merge_of_sum rfl (by omega : 4 * cnt + (remScr - 4 * cnt) = remScr) hrem] at hmM
  rw [cpcWork_at_eq]; fperm hmM

public theorem cpcWorkRestFrame_state {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {remScr cnt : Nat} {ws : CpcWork}
    {F : Mem 64 → Prop} {stk : List (BitVec 32)} {m : Mem 64}
    (hm : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk ⋆
      cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr cnt ws F) m) :
    ∃ Rst, (bytes workPtr ws.state.toBytes ⋆ Rst) m := by
  unfold cpcWorkRestFrame at hm; exact ⟨_, by framecalc using hm⟩

public theorem cpcWorkRestFrame_dag {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {remScr cnt : Nat} {ws : CpcWork}
    {F : Mem 64 → Prop} {stk : List (BitVec 32)} {m : Mem 64}
    (hm : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk ⋆
      cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr cnt ws F) m) :
    ∃ Rdag, (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rdag) m := by
  unfold cpcWorkRestFrame at hm; exact ⟨_, by framecalc using hm⟩

/-- Carve `swLen ≤ remScr` bytes of `CpcWork.At` scratch into a mutable `bytes scrBase wb`
buffer (keeping caller frame `R` separate), restoring any same-length `wb'` to `CpcWork.At`. -/
public theorem cpcWork_carve_sub_work_bytes {workPtr : BitVec 64} {wl : WorkLayout}
    {remScr swLen : Nat} {ws : CpcWork} {R : Mem 64 → Prop} {m : Mem 64}
    (hscrFit : (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + remScr < 2 ^ 64)
    (hswLe : swLen ≤ remScr) (hm : (CpcWork.At workPtr wl remScr ws ⋆ R) m) :
    let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
    ∃ (wb : List UInt8) (Rws : Mem 64 → Prop),
      wb.length = swLen ∧ (bytes scrBase wb ⋆ Rws ⋆ R) m ∧
      ∀ {R' : Mem 64 → Prop} (wb' : List UInt8) (m' : Mem 64), wb'.length = swLen →
        (bytes scrBase wb' ⋆ Rws ⋆ R') m' → (CpcWork.At workPtr wl remScr ws ⋆ R') m' := by
  dsimp only
  let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  have hremFit : remScr ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hscrFit)
  have hswFit : swLen ≤ 2 ^ 64 := Nat.le_trans hswLe hremFit
  have hspSw := region_split_eq (a := scrBase) (n1 := swLen) (n2 := remScr - swLen)
    (n := remScr) (Nat.add_sub_of_le hswLe) hremFit
  let Rrest := region (scrBase + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆
    bytes workPtr ws.state.toBytes ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark
  have hmRegSw : (region scrBase swLen ⋆ (Rrest ⋆ R)) m := by
    have h1 := hm; rw [cpcWork_at_eq, hspSw] at h1; dsimp only [scrBase, Rrest]; framecalc using h1
  obtain ⟨wb, hwbL, hmWb0⟩ := region_to_byteArr_frame hswFit hmRegSw
  have hmWb := byteArr_to_bytes_frame (hwbL ▸ hswFit) hmWb0
  refine ⟨wb, Rrest, hwbL, (by fperm hmWb), fun {R'} wb' m' hwb'L hm' => ?_⟩
  have hwb'Fit : wb'.length ≤ 2 ^ 64 := hwb'L ▸ hswFit
  have hreg := byteArr_to_region_frame hwb'Fit
    (bytes_to_byteArr_frame hwb'Fit (by fperm hm' : (bytes scrBase wb' ⋆ (Rrest ⋆ R')) m'))
  rw [hwb'L] at hreg
  have h1 : ((region scrBase swLen ⋆ region (scrBase + BitVec.ofNat 64 swLen) (remScr - swLen)) ⋆
      (bytes workPtr ws.state.toBytes ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark) ⋆ R') m' := by fperm hreg
  rw [← hspSw] at h1; rw [cpcWork_at_eq]; fperm h1

public theorem cpc_workScratch_setup {wfMode : WfMode}
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat)
    (hstEq : ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
      p c ws.state.cur_depth) :
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    let remScr := workLen.toNat - wl.scratchOff
    p.nodes.size + c.nodesX.size < noneId.toNat ∧
    ws.state.in0_ptr = in0Ptr ∧ ws.state.cert_ptr = certPtr ∧ ws.state.work_len = workLen ∧
    ws.state.fact_off = BitVec.ofNat 64 wl.factOff ∧
    ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff ∧
    ws.state.total_nodes.toNat = p.nodes.size + c.nodesX.size ∧
    (workLen - BitVec.ofNat 64 wl.scratchOff).toNat = remScr ∧ remScr < 2 ^ 64 ∧
    (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (2 : Val i64)).toNat = remScr / 4) ∧
    (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Val i64)).toNat = remScr / 8) := by
  dsimp only
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _⟩
  have htotNodesEq : p.header.nNodes.toNat + c.header.nNodesX.toNat =
      p.nodes.size + c.nodesX.size := by rw [hnP, hnC]
  have hnNodesLtNone : p.nodes.size + c.nodesX.size < noneId.toNat := by
    have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
    rw [← htotNodesEq, hpHdr, hcHdr]; exact hdagC.2.2.2.2
  have hwp := workLayout_props p.header.nNodes.toNat c.header
    (by rw [htotNodesEq]; exact Nat.lt_trans hnNodesLtNone (by decide))
  dsimp only at hwp
  have hscrLeWork : wl.scratchOff ≤ workLen.toNat :=
    Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hscrLt64 : wl.scratchOff < 2 ^ 64 := Nat.lt_of_le_of_lt hscrLeWork workLen.isLt
  have hremVal : (workLen - BitVec.ofNat 64 wl.scratchOff).toNat =
      workLen.toNat - wl.scratchOff := by
    rw [bv64_sub_toNat (by rw [bv64_ofNat_toNat_of_lt hscrLt64]; exact hscrLeWork),
      bv64_ofNat_toNat_of_lt hscrLt64]
  have hshr : ∀ k : Nat, ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> BitVec.ofNat 64 k).toNat =
      (workLen.toNat - wl.scratchOff) / 2 ^ (k % 2 ^ 64) := fun k => by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, hremVal]
  refine ⟨hnNodesLtNone, by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl,
    by rw [hstEq]; rfl, by rw [hstEq]; rfl, ?_, hremVal,
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) workLen.isLt, hshr 2, hshr 3⟩
  rw [hstEq]; dsimp only [mkExpectedCpcState]
  rw [BitVec.toNat_ofNat, htotNodesEq, Nat.mod_eq_of_lt (Nat.lt_trans hnNodesLtNone (by decide))]

public theorem dagView_nodeRec?_of_lt {d : DagView} {nid : Nat} (h : nid < d.nNodes) :
    ∃ nr : NodeRec, d.nodeRec? nid = some nr := by
  cases d with
  | mk p c =>
    dsimp only [DagView.nNodes] at h; unfold DagView.nodeRec?; dsimp only
    by_cases h1 : nid < p.nodes.size
    · exact ⟨p.nodes[nid], by simp [h1]⟩
    · have h2 : nid - p.nodes.size < c.nodesX.size := by omega
      exact ⟨c.nodesX[nid - p.nodes.size], by simp [h1, h2]⟩

public theorem cpc_rawDagCtx_node_lookup {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} (hnid : nid < p.nodes.size + c.nodesX.size) :
    nid < rawNodeBound true in0 cert ∧ nid < (⟨p, c⟩ : DagView).nNodes ∧
    ∃ nr : NodeRec, (⟨p, c⟩ : DagView).nodeRec? nid = some nr := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _⟩
  exact ⟨by unfold rawNodeBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr, ← hnP, ← hnC]; exact hnid,
    hnid, dagView_nodeRec?_of_lt hnid⟩

public theorem cpcWorkRestFrame_node {wfMode : WfMode} {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {wl : WorkLayout} {remScr cnt : Nat}
    {ws : CpcWork} {F : Mem 64 → Prop} {stk : List (BitVec 32)} {nid : Nat} {m : Mem 64}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hnid : nid < p.nodes.size + c.nodesX.size)
    (hm : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk ⋆
      cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr cnt ws F) m) :
    ∃ (Rdag Rnode : Mem 64 → Prop),
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rdag) m ∧
      (bytes (rawNodeAddr in0Ptr certPtr in0 cert nid)
        (rawNodeRec in0 cert nid).toBytes ⋆ Rnode) m := by
  rcases cpcWorkRestFrame_dag hm with ⟨Rdag, hmDag⟩
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hctx.1
    (cpc_rawDagCtx_node_lookup hctx hnid).1 (dagMem_to_cpcBufs hmDag)
  exact ⟨Rdag, Rnode, hmDag, hmNode⟩

public theorem cpc_dagUnwrapNot?_bounds {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {tid : Nat} (htid : tid < (⟨p, c⟩ : DagView).nNodes)
    {inner : UInt32} (hun : dagUnwrapNot? ⟨p, c⟩ tid = some inner) :
    inner.toNat < tid ∧ inner.toNat < (⟨p, c⟩ : DagView).nNodes ∧ inner ≠ noneId := by
  unfold dagUnwrapNot? at hun
  cases hnr : (⟨p, c⟩ : DagView).nodeRec? tid with
  | none => simp [hnr] at hun
  | some nr =>
    rw [hnr] at hun; dsimp only at hun
    by_cases hcond : (nr.ar == .inline1 && nr.op == NodeOp.not.toUInt16) = true
    · rw [ite_eq_left hcond] at hun
      have haEq := (Option.some.inj hun).symm; subst haEq
      have har1 : nr.ar = .inline1 := by
        have h1 := (Bool.and_eq_true _ _ |>.mp hcond).1
        cases hca : nr.ar <;> first | rfl | (rw [hca] at h1; cases h1)
      have hnb := nodeRec_bounds_of_rawDagCtx hctx htid hnr; dsimp only at hnb
      have haLtTid : nr.a0.toNat < tid := (hnb.2.2.2.2.2.2.2.2.2.2.2.1 har1).1
      have haLtN : nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes := Nat.lt_trans haLtTid htid
      have hne : nr.a0 ≠ noneId := fun he => by
        rw [he] at haLtN; exact Nat.lt_irrefl _ (Nat.lt_trans haLtN hnb.2.2.1)
      exact ⟨haLtTid, haLtN, hne⟩
    · rw [ite_eq_right hcond] at hun; cases hun

private theorem pool_u32_branch {base : BitVec 64} {bs : List UInt8}
    {poolOff idx : Nat} {elem : UInt32} (hfit : base.toNat + bs.length < 2 ^ 64)
    (hmod4 : poolOff % 4 = 0) (hbnd : poolOff + 4 * idx + 4 ≤ bs.length)
    (helem : elem = UInt32.ofNat (u32AtBytes bs (poolOff / 4 + idx))) :
    base + BitVec.ofNat 64 poolOff = base + BitVec.ofNat 64 (4 * (poolOff / 4)) ∧
    base.toNat + bs.length < 2 ^ 64 ∧
    4 * (poolOff / 4 + idx) + 4 ≤ bs.length ∧
    BitVec.ofNat 32 (u32AtBytes bs (poolOff / 4 + idx)) = elem.toBitVec := by
  have hdiv : 4 * (poolOff / 4) = poolOff := by omega
  refine ⟨by rw [hdiv], hfit, by rw [Nat.mul_add, hdiv]; exact hbnd, ?_⟩
  rw [helem]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']

private theorem cpc_poolForNode_u32_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid idx : Nat} (hidx : idx < ((⟨p, c⟩ : DagView).poolForNode nid).size) :
    let isC := decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)
    let pbase := rawLocalPoolBase isC in0Ptr certPtr in0 cert
    let base := if isC then certPtr else in0Ptr
    let bs := if isC then cert else in0
    let poolOff := if isC then c.header.layout.poolXOff else p.header.layout.poolOff
    pbase = base + BitVec.ofNat 64 (4 * (poolOff / 4)) ∧
    base.toNat + bs.length < 2 ^ 64 ∧
    4 * (poolOff / 4 + idx) + 4 ≤ bs.length ∧
    BitVec.ofNat 32 (u32AtBytes bs (poolOff / 4 + idx)) =
      (((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _⟩
  rcases hctx with ⟨hdag, hsp, hdc, _, _, _⟩
  have hcertB := hdag.2.2; simp only [↓reduceIte] at hcertB
  have hnnEq : (probHdrAt in0).toWire.nNodes.toNat = p.nodes.size := by rw [← hpHdr, hnP]
  by_cases hlt : nid < p.nodes.size
  · have hdec : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = false :=
      decide_eq_false (by rw [hnnEq]; exact Nat.not_le.mpr hlt)
    have hidxP : idx < p.pool.size := by simpa [DagView.poolForNode, hlt] using hidx
    rcases prob_pool_eq_u32AtBytes hsp hidxP with ⟨hmod4, hbnd, helem⟩
    have hgetEq : ((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx = p.pool[idx]'hidxP := by
      simp [DagView.poolForNode, hlt]
    dsimp only; rw [hdec, hgetEq]
    simp only [Bool.false_eq_true, ↓reduceIte, rawLocalPoolBase, ← hpHdr]
    exact pool_u32_branch hdag.2.1 hmod4 hbnd helem
  · have hdec : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = true :=
      decide_eq_true (by rw [hnnEq]; exact Nat.le_of_not_lt hlt)
    have hidxC : idx < c.poolX.size := by simpa [DagView.poolForNode, hlt] using hidx
    rcases cert_poolX_eq_u32AtBytes hdc hidxC with ⟨hmod4, hbnd, helem⟩
    have hgetEq : ((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx = c.poolX[idx]'hidxC := by
      simp [DagView.poolForNode, hlt]
    dsimp only; rw [hdec, hgetEq]
    simp only [↓reduceIte, rawLocalPoolBase, ← hcHdr]
    exact pool_u32_branch hcertB.2.1 hmod4 hbnd helem

private theorem step_pos_arith {stepOff pos nPrem nArg sw clen : Nat}
    (hmod4 : stepOff % 4 = 0) (hstepBnd : stepOff + 4 * sw ≤ clen)
    (hnextLe : pos + 4 + nPrem + nArg ≤ sw) :
    stepOff + 4 * pos + 16 ≤ clen ∧
    4 * (stepOff / 4 + pos + 4 + nPrem + nArg) ≤ clen := ⟨by omega, by omega⟩

/-- One-shot unpacker for `RawStepRuleActiveCtx`: extracts framing bounds, `CERT.AUX` layout fit,
`CpcState` field projections, `stepHdrAt` wire equalities, and `u32AtBytes` premise/argument
projections without repeating 40-line header boilerplate in every rule/sub-checker WP proof. -/
public theorem rawStepRuleActiveCtx_unpack {wfMode : WfMode}
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx pos : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms) :
    let d : DagView := ⟨p, c⟩
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    let stepOff := c.header.layout.stepOff
    let sh := stepHdrAt cert (stepOff + 4 * pos)
    RawCertFramed cert ∧ certPtr.toNat + cert.length < 2 ^ 64 ∧
    d.nNodes < 2 ^ 32 ∧ rawNodeBound true in0 cert = d.nNodes ∧ allNodes.size = d.nNodes ∧
    c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length ∧
    (certHdrAt cert).aux_bytes.toNat = c.header.auxBytes.toNat ∧
    ws.state.in0_ptr = in0Ptr ∧ ws.state.cert_ptr = certPtr ∧ ws.state.work_len = workLen ∧
    ws.state.fact_off = BitVec.ofNat 64 wl.factOff ∧
    ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff ∧
    ws.state.total_nodes.toNat = d.nNodes ∧ stepIdx ≤ ws.fact.length ∧
    stepOff % 4 = 0 ∧ stepOff + 4 * pos + 16 ≤ cert.length ∧
    4 * (stepOff / 4 + pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat) ≤ cert.length ∧
    sh.toWire = s.header ∧ s.prems.size = s.header.nPrem.toNat ∧
    s.args.size = s.header.nArg.toNat ∧
    (∀ j (hj : j < s.prems.size),
      s.prems[j]'hj = UInt32.ofNat (u32AtBytes cert (stepOff / 4 + pos + 4 + j))) ∧
    (∀ j (hj : j < s.args.size),
      s.args[j]'hj = UInt32.ofNat
        (u32AtBytes cert (stepOff / 4 + pos + 4 + s.header.nPrem.toNat + j))) := by
  dsimp only
  rcases hact with ⟨hctx, _, hwlLe, hstEq, hfactLen, _, _, _, hstepLt, hsAt, hposEnc, _, _, _⟩
  rcases rawDagCtx_inv hctx with
    ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, hnSteps, _, _, _, _, haNodesSz, _⟩
  have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨hcf, hcertFit, _, _, htotNLt⟩
  have htotEq : p.header.nNodes.toNat + c.header.nNodesX.toNat = (⟨p, c⟩ : DagView).nNodes := by
    dsimp [DagView.nNodes]; rw [hnP, hnC]
  have htotN32 : (⟨p, c⟩ : DagView).nNodes < 2 ^ 32 := by
    rw [← hpHdr, ← hcHdr, htotEq] at htotNLt; exact Nat.lt_trans htotNLt (by decide)
  have hnbEq : rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes := by
    unfold rawNodeBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr]; exact htotEq
  have hauxFit := (cert_aux_eq_drop_take hctx.2.2.1).2.1
  have hchAux : (certHdrAt cert).aux_bytes.toNat = c.header.auxBytes.toNat := by
    have : (certHdrAt cert).toWire.auxBytes.toNat = (certHdrAt cert).aux_bytes.toNat := rfl
    rw [← this, ← hcHdr]
  have hws := cpc_workScratch_setup hctx hwlLe hstEq; dsimp only at hws
  have hwp := workLayout_props p.header.nNodes.toNat c.header (by rw [htotEq]; exact htotN32)
  have hstepLeFact : stepIdx ≤ ws.fact.length := by
    rw [hfactLen]; exact Nat.le_trans (Nat.le_of_lt hstepLt) hwp.2.2.2.2.1
  have hstepLtA : stepIdx < c.steps.size := by rw [hnSteps]; exact hstepLt
  have hsEq : c.steps[stepIdx]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEnc' := hposEnc; rw [hdrop] at hposEnc'
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEnc' with
    ⟨_, _, hsPremSz, hsArgSz, hstepMod4, hstepBnd, hnextLe, hhdrMatch, hpremAt, hargAt, _⟩
  have hpa := step_pos_arith hstepMod4 hstepBnd hnextLe
  exact ⟨hcf, hcertFit, htotN32, hnbEq, haNodesSz, hauxFit, hchAux,
    hws.2.1, hws.2.2.1, hws.2.2.2.1, hws.2.2.2.2.1, hws.2.2.2.2.2.1, hws.2.2.2.2.2.2.1,
    hstepLeFact, hstepMod4, hpa.1, hpa.2, hhdrMatch, hsPremSz, hsArgSz, hpremAt, hargAt⟩

public theorem dag_node_val {wfMode : WfMode} {p0 pC : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {aSr : Array SmtSort}
    {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) :
    let d : DagView := ⟨p, c⟩
    ∃ (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
      (syR : Array SymRec) (pref : Array ValidNodeInfo) (info : ValidNodeInfo),
      pref.size = nid ∧ (∀ cid (hc : cid < pref.size), pref[cid].sort = d.nodeSortExt cid) ∧
      info.sort = d.nodeSortExt nid ∧
      validateNodeRecMode? wfMode (d.poolForNode nid) (d.litsForNode nid)
        sorts syms syR pref nr = some info := by
  dsimp only
  rcases rawDagCtx_inv hctx with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, haSz, _, hnodeP⟩
  have hnidA : nid < aNd.size := haSz.symm ▸ hnid
  rcases validateDagTablesMode?_tables hctx.2.2.2.1 with
    ⟨pSorts, pSyms, pNodes, _, _, hnP, _, _, hnC⟩
  rcases validateNodeTableMode?_inv wfMode p.pool p.lits pSorts pSyms p.syms
    p.nodes.toList #[] pNodes hnP with ⟨_, hpNodesSz0, hpItems⟩
  rcases validateNodeTableMode?_inv wfMode c.poolX c.litsX aSr aSy (p.syms ++ c.symsX)
    c.nodesX.toList pNodes aNd hnC with ⟨hpfxPN, _, hcItems⟩
  have hpNodesSz : pNodes.size = p.nodes.size := by simpa using hpNodesSz0
  have hres : ∃ (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
      (syR : Array SymRec) (pref : Array ValidNodeInfo) (info : ValidNodeInfo),
      pref.size = nid ∧ ArrayPrefix pref aNd ∧ aNd[nid]'hnidA = info ∧
      validateNodeRecMode? wfMode ((⟨p, c⟩ : DagView).poolForNode nid)
        ((⟨p, c⟩ : DagView).litsForNode nid) sorts syms syR pref nr = some info := by
    by_cases hlt : nid < p.nodes.size
    · rcases hpItems nid (by simpa using hlt) with ⟨pref, info, hpsz, hpfxP, hgetP, hvn⟩
      simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hpsz hgetP hvn
      simp only [DagView.nodeRec?, hlt, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
      have hltPn : nid < pNodes.size := hpNodesSz.symm ▸ hlt
      have hgetAll : aNd[nid]'hnidA = info := by
        have h1 := hpfxPN.2 nid hltPn
        have h2 := Option.some.inj ((Array.getElem?_eq_getElem hltPn).symm.trans hgetP)
        rw [Array.getElem?_eq_getElem hnidA] at h1
        exact Option.some.inj (h1.trans (congrArg some h2))
      exact ⟨pSorts, pSyms, p.syms, pref, info, hpsz, arrayPrefix_trans hpfxP hpfxPN, hgetAll,
        by simpa [DagView.poolForNode, DagView.litsForNode, hlt] using hvn⟩
    · have hltX : nid - p.nodes.size < c.nodesX.size :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) hnid
      rcases hcItems (nid - p.nodes.size) (by simpa using hltX) with
        ⟨pref, info, hpsz, hpfxAll, hgetAll?, hvn⟩
      rw [hpNodesSz, Nat.add_sub_of_le (Nat.le_of_not_lt hlt)] at hpsz hgetAll?
      rw [Array.getElem_toList] at hvn
      simp only [DagView.nodeRec?, hlt, hltX, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
      exact ⟨aSr, aSy, p.syms ++ c.symsX, pref, info, hpsz, hpfxAll,
        Option.some.inj ((Array.getElem?_eq_getElem hnidA).symm.trans hgetAll?),
        by simpa [DagView.poolForNode, DagView.litsForNode, hlt] using hvn⟩
  rcases hres with ⟨sorts, syms, syR, pref, info, hpsz, hpfxAll, hgetAll, hvn⟩
  refine ⟨sorts, syms, syR, pref, info, hpsz, fun cid hc => ?_,
    by rw [← hgetAll, (hnodeP nid hnidA).2.1], hvn⟩
  rw [← arrayPrefix_getElem hpfxAll hc, (hnodeP cid (Nat.lt_trans (hpsz ▸ hc) hnidA)).2.1]

private theorem cmp_rhs_sort_of_check {pref : Array ValidNodeInfo} {op : NodeOp}
    {a0 a1 : Nat} {sr : SmtSort} (h0P : a0 < pref.size) (h1P : a1 < pref.size)
    (hcmp : op = .intLe ∨ op = .intLt ∨ op = .intGe ∨ op = .intGt ∨
      op = .realLe ∨ op = .realLt ∨ op = .realGe ∨ op = .realGt ∨ op = .eq)
    (hchk : checkOpTypingB pref op [a0, a1] sr = true) :
    pref[a1].sort = pref[a0].sort := by
  have hcs : ([a0, a1].map fun c => if h : c < pref.size then pref[c].sort else .bool) =
      [pref[a0].sort, pref[a1].sort] := by simp [h0P, h1P]
  have hpair : ∀ s : SmtSort, ([pref[a0].sort, pref[a1].sort] == [s, s]) = true →
      pref[a1].sort = pref[a0].sort := fun s h => by
    simp only [beq_iff_eq, List.cons.injEq, and_true] at h; exact h.2.trans h.1.symm
  rcases hcmp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
    dsimp only [checkOpTypingB, allEqSort] at hchk; rw [hcs] at hchk
    first
    | exact hpair .int (Bool.and_eq_true _ _ |>.mp hchk).1
    | exact hpair .real (Bool.and_eq_true _ _ |>.mp hchk).1
    | (simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1.1))

private theorem validateNodeRec?_inline2_typing {pool lits} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo} {nr : NodeRec}
    {info : ValidNodeInfo} {op : NodeOp} (ho : nr.op = op.toUInt16) (har : nr.ar = .inline2)
    (hnon : isNonOpNodeTag op = false)
    (hv : validateNodeRec? pool lits sorts syms pref nr = some info) :
    ∃ hS : nr.sortId.toNat < sorts.size,
      checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (sorts[nr.sortId.toNat]'hS) = true := by
  unfold validateNodeRec? at hv
  by_cases hS : nr.sortId.toNat < sorts.size
  · simp only [hS, ↓reduceDIte, Bind.bind, Option.bind, ho, NodeOp.ofUInt16?_toUInt16,
      har, hnon, Bool.false_or] at hv
    by_cases hchk : checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat]
        (sorts[nr.sortId.toNat]'hS) = true
    · exact ⟨hS, hchk⟩
    · simp [hchk] at hv
  · simp [hS] at hv

public theorem cmp_rhs_sort_of_rawDagCtx {wfMode : WfMode} {p0 pC : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) (har : nr.ar = .inline2)
    {op : NodeOp} (ho : nr.op = op.toUInt16)
    (hcmp : op = .intLe ∨ op = .intLt ∨ op = .intGe ∨ op = .intGt ∨
      op = .realLe ∨ op = .realLt ∨ op = .realGe ∨ op = .realGt ∨ op = .eq) :
    (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat := by
  have hneB : (op == .dtTester) = false := by
    rcases hcmp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hnonOp : isNonOpNodeTag op = false := by
    rcases hcmp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hneU : nr.op ≠ NodeOp.dtTester.toUInt16 := by
    rw [ho]; intro h; have h1 := congrArg NodeOp.ofUInt16? h
    rw [NodeOp.ofUInt16?_toUInt16, NodeOp.ofUInt16?_toUInt16] at h1
    rw [Option.some.inj h1] at hneB; cases hneB
  rcases dag_node_val hctx hnid hnr with ⟨sorts, syms, _syR, pref, info, hpsz, hpS, _, hvnM⟩
  have hv : validateNodeRec? ((⟨p, c⟩ : DagView).poolForNode nid)
      ((⟨p, c⟩ : DagView).litsForNode nid) sorts syms pref nr = some info := by
    cases wfMode with
    | qfBasic => exact hvnM
    | fullDtQuant =>
      unfold validateNodeRecMode? at hvnM
      by_cases hS : nr.sortId.toNat < sorts.size
      · simp only [hS, ↓reduceDIte, Bind.bind, Option.bind, ho, NodeOp.ofUInt16?_toUInt16, har,
          hneB, Bool.false_eq_true, ↓reduceIte] at hvnM
        exact hvnM
      · simp [hS] at hvnM
  rcases (nodeRec_bounds_of_rawDagCtx hctx hnid hnr).2.2.2.2.2.2.2.2.2.2.2.2.1 har with
    ⟨hbad, _⟩ | ⟨_, h0, h1⟩
  · exact absurd hbad hneU
  have h0P : nr.a0.toNat < pref.size := hpsz.symm ▸ h0
  have h1P : nr.a1.toNat < pref.size := hpsz.symm ▸ h1
  rcases validateNodeRec?_inline2_typing ho har hnonOp hv with ⟨_, hchk⟩
  rw [← hpS nr.a0.toNat h0P, ← hpS nr.a1.toNat h1P]
  exact cmp_rhs_sort_of_check h0P h1P hcmp hchk

/-! ## 4. `rawResolvePrems?` & Step-Argument Resolution Lemmas -/

/-- General membership inversion for `rawResolvePrems? stepIdx facts prems = some tids`. -/
public theorem rawResolvePrems?_forall_of_some {stepIdx : Nat} {facts : Array (Option TermId)} :
    ∀ {prems : List FactId} {tids : List TermId},
      rawResolvePrems? stepIdx facts prems = some tids →
      tids.length = prems.length ∧
      ∀ t ∈ tids, ∃ pf ∈ prems, pf.toNat < stepIdx ∧ facts[pf.toNat]? = some (some t)
  | [], tids, h => by
    simp only [rawResolvePrems?, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ h => nomatch h⟩
  | pf :: rest, tids, h => by
    unfold rawResolvePrems? at h
    by_cases hpf : pf.toNat < stepIdx
    · simp only [hpf, ↓reduceIte] at h
      cases hf : facts[pf.toNat]? with
      | none => rw [hf] at h; cases h
      | some o =>
        cases o with
        | none => rw [hf] at h; cases h
        | some tid =>
          rw [hf] at h
          cases hr : rawResolvePrems? stepIdx facts rest with
          | none => rw [hr] at h; cases h
          | some restTids =>
            rw [hr, Option.some.injEq] at h; subst h
            rcases rawResolvePrems?_forall_of_some hr with ⟨hlen, hall⟩
            refine ⟨by simp [hlen], fun t hmem => ?_⟩
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact ⟨pf, List.mem_cons_self .., hpf, hf⟩
            · rcases hall t htl with ⟨q, hqM, hqLt, hqF⟩
              exact ⟨q, List.mem_cons_of_mem _ hqM, hqLt, hqF⟩
    · simp [hpf] at h

public theorem rawResolvePrems?_zero_of_size {stepIdx : Nat} {facts : Array (Option TermId)}
    {prems : Array FactId} {premTerms : List TermId} (hsz : prems.size = 0)
    (hres : rawResolvePrems? stepIdx facts prems.toList = some premTerms) :
    premTerms = [] := by
  have hnil : prems.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz)
  rw [hnil] at hres; exact (Option.some.inj hres).symm

public theorem rawResolvePrems?_one_of_active {stepIdx totNodes : Nat} {fw : List (BitVec 32)}
    {prems : Array FactId} {premTerms : List TermId}
    (hsz : prems.size = 1) (hstepLe : stepIdx ≤ fw.length)
    (hfbnd : ∀ j < stepIdx, fw.getD j 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      (fw.getD j 0xFFFFFFFF#32).toNat < totNodes)
    (hres : rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) prems.toList = some premTerms) :
    let pf0 := prems[0]'(by omega)
    ∃ hpfLt : pf0.toNat < fw.length,
      pf0.toNat < stepIdx ∧ (fw[pf0.toNat]'hpfLt).toNat < totNodes ∧
      premTerms = [UInt32.ofBitVec (fw[pf0.toNat]'hpfLt)] := by
  dsimp only
  have h1 : prems.toList = [prems[0]'(by omega)] :=
    List.ext_getElem (by simp [hsz]) fun i _ hi2 => by
      cases (show i = 0 by simp at hi2; omega); simp [Array.getElem_toList]
  rw [h1] at hres; unfold rawResolvePrems? at hres
  by_cases hltS : (prems[0]'(by omega)).toNat < stepIdx
  · simp only [hltS, ↓reduceIte, decodeRawFacts_getElem? fw stepIdx _ hltS] at hres
    have hpfLt : (prems[0]'(by omega)).toNat < fw.length := Nat.lt_of_lt_of_le hltS hstepLe
    have hgdEq : fw.getD (prems[0]'(by omega)).toNat 0xFFFFFFFF#32 =
        fw[(prems[0]'(by omega)).toNat]'hpfLt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpfLt, Option.getD_some]
    by_cases hnone : fw.getD (prems[0]'(by omega)).toNat 0xFFFFFFFF#32 = 0xFFFFFFFF#32
    · rw [hnone] at hres; simp at hres
    · simp only [hnone, ↓reduceIte, rawResolvePrems?, Option.some.injEq] at hres
      exact ⟨hpfLt, hltS, hgdEq ▸ hfbnd _ hltS hnone, by rw [← hres, hgdEq]⟩
  · simp [hltS] at hres

public theorem rawResolvePrems?_mem_inv {stepIdx : Nat} {fw : List (BitVec 32)}
    (hstepLe : stepIdx ≤ fw.length) :
    ∀ {prems : List FactId} {premTerms : List TermId} {pf : FactId},
      rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) prems = some premTerms →
      pf ∈ prems →
      ∃ hpfLt : pf.toNat < fw.length, pf.toNat < stepIdx ∧
        fw[pf.toNat]'hpfLt ≠ 0xFFFFFFFF#32 ∧ UInt32.ofBitVec (fw[pf.toNat]'hpfLt) ∈ premTerms
  | [], _, _, _, hmem => nomatch hmem
  | q :: rest, premTerms, pf, hres, hmem => by
    unfold rawResolvePrems? at hres
    by_cases hqLt : q.toNat < stepIdx
    · have hqF : q.toNat < fw.length := Nat.lt_of_lt_of_le hqLt hstepLe
      have hgd : fw.getD q.toNat 0xFFFFFFFF#32 = fw[q.toNat]'hqF := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqF, Option.getD_some]
      simp only [hqLt, ↓reduceIte, decodeRawFacts_getElem? fw stepIdx q.toNat hqLt, hgd] at hres
      by_cases hnone : fw[q.toNat]'hqF = 0xFFFFFFFF#32
      · simp [hnone] at hres
      · simp only [hnone, ↓reduceIte] at hres
        cases htail : rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) rest with
        | none => simp [htail] at hres
        | some tids =>
          simp only [htail, Option.some.injEq] at hres; subst hres
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact ⟨hqF, hqLt, hnone, List.mem_cons_self ..⟩
          · rcases rawResolvePrems?_mem_inv hstepLe htail hrest with ⟨h1, h2, h3, h4⟩
            exact ⟨h1, h2, h3, List.mem_cons_of_mem _ h4⟩
    · simp [hqLt] at hres

public theorem rawResolvePrems?_at_idx {stepIdx : Nat} {fw : List (BitVec 32)}
    {prems : List FactId} {premTerms : List TermId}
    (hres : rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) prems = some premTerms)
    (hstepLe : stepIdx ≤ fw.length) {pIdx : Nat} (hp : pIdx < prems.length) :
    let pid := prems[pIdx]'hp
    ∃ hpidLt : pid.toNat < fw.length, pid.toNat < stepIdx ∧
      fw[pid.toNat]'hpidLt ≠ 0xFFFFFFFF#32 ∧ UInt32.ofBitVec (fw[pid.toNat]'hpidLt) ∈ premTerms :=
  rawResolvePrems?_mem_inv hstepLe hres (List.getElem_mem hp)

public theorem cpc_step_args_eq_map_u32 {cert : List UInt8} {args : Array UInt32}
    {baseWord nv : Nat} (hsz : args.size = nv)
    (hget : ∀ j (hj : j < args.size), args[j]'hj = UInt32.ofNat (u32AtBytes cert (baseWord + j))) :
    args.toList = (List.range nv).map fun k => UInt32.ofNat (u32AtBytes cert (baseWord + k)) := by
  apply List.ext_getElem (by simp [hsz]); intro k hk1 _
  rw [Array.getElem_toList, hget k (by simpa using hk1), List.getElem_map, List.getElem_range]

public theorem cpc_step_args_eq_cons_map_u32 {cert : List UInt8} {args : Array UInt32}
    {baseWord nv : Nat} (hsz : args.size = nv + 1)
    (hget : ∀ j (hj : j < args.size), args[j]'hj = UInt32.ofNat (u32AtBytes cert (baseWord + j))) :
    args.toList = (args[0]'(by omega)) ::
      ((List.range nv).map fun k => UInt32.ofNat (u32AtBytes cert (baseWord + 1 + k))) := by
  apply List.ext_getElem (by simp [hsz]); intro k hk1 _
  cases k with
  | zero => simp [Array.getElem_toList]
  | succ j =>
    rw [Array.getElem_toList, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
      hget (j + 1) (by simpa using hk1)]
    congr 1; congr 1; omega

/-! ## 5. `O(1)` FrameCalc C0 Record Load/Store & Helper-Call WP Steppers -/

public theorem cpc_wp_jnz_err {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {cond : Arg Val .bool} {rv : Arg Val i64} {eF : Expr Val Cont [i64]}
    (herr : Q (rv.val, ()) m) (hf : cond.val = false → wp Γ Q X eF m) :
    wp Γ Q X (.jnz cond (.ret (rv, ())) eF) m :=
  wp_jnz_split' (fun _ => by rw [wp_ret]; exact herr) hf

public theorem wp_load_hdr64_u32_0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (ha : a.val = base)
    (hlen : bs.length = 64) (hslice : bs.take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_zero rfl (by decide) hm ha (by rw [hlen]; decide)
    (by rw [hlen]; decide) hslice hk

public theorem wp_load_array32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {i : Nat}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (4 * i)) (hi : i < xs.length)
    (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load i32 a k) m :=
  FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi)
    (ha ▸ loadVal_array (t := i32) (by decide) hi hm) hk

public theorem wp_store_array32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {i : Nat}
    {v : Arg Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (4 * i)) (hi : i < xs.length)
    (hcont : ∀ m', (array (t := i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m :=
  let ⟨hok, hst⟩ := store_array (t := i32) v.val (by decide) hi hm
  ⟨ha ▸ hok, hcont _ (ha ▸ hst)⟩

public theorem wp_load_array64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {i : Nat}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array (t := i64) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load i64 a k) m :=
  FC.C0Stepper.wp_load_of Γ Q X i64 a k m (xs[i]'hi)
    (ha ▸ loadVal_array (t := i64) (by decide) hi hm) hk

public theorem wp_store_array64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {i : Nat}
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array (t := i64) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hcont : ∀ m', (array (t := i64) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m :=
  let ⟨hok, hst⟩ := store_array (t := i64) v.val (by decide) hi hm
  ⟨ha ▸ hok, hcont _ (ha ▸ hst)⟩

public theorem wp_ld_nr_a0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (ha : a.val = addr)
    (hk : wp Γ Q X (k nr.a0) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_zero rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_a0 hk

public theorem wp_ld_nr_a1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (ha : a.val = addr + 4#64)
    (hk : wp Γ Q X (k nr.a1) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 4 rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_a1 hk

public theorem wp_ld_nr_opar {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (ha : a.val = addr + 8#64)
    (hk : wp Γ Q X (k nr.op_ar) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 8 rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_op_ar hk

public theorem wp_call_rd_u32_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {base : BitVec 64} {bs : List UInt8} (wordOff : Nat) {R : Mem 64 → Prop}
    {aBase aIdx : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (hsub : aBase.val = base + BitVec.ofNat 64 (4 * wordOff))
    (hfit : base.toNat + bs.length < 2 ^ 64) (hbnd : 4 * (wordOff + aIdx.val.toNat) + 4 ≤ bs.length)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes bs (wordOff + aIdx.val.toNat)), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_rd_u32" (aBase, aIdx, ()) k) m :=
  wp_call_of_spec _ _ (hRd32 _ m _ X ⟨base, bs, wordOff, R, hsub, hfit, hbnd, hm, hk⟩)

public theorem wp_call_aux_rd32_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {base : BitVec 64} {bs : List UInt8} (baseByte : Nat) {R : Mem 64 → Prop}
    {aBase aOff : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (hsub : aBase.val = base + BitVec.ofNat 64 baseByte)
    (hfit : base.toNat + bs.length < 2 ^ 64) (hbnd : baseByte + aOff.val.toNat + 4 ≤ bs.length)
    (hk : wp Γ Q X (k (auxRd32 bs (baseByte + aOff.val.toNat), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_aux_rd32" (aBase, aOff, ()) k) m :=
  wp_call_of_spec _ _ (hAux32 _ m _ X ⟨base, bs, baseByte, R, hsub, hfit, hbnd, hm, hk⟩)

public theorem wp_call_aux_rd64_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    {base : BitVec 64} {bs : List UInt8} (baseByte : Nat) {R : Mem 64 → Prop}
    {aBase aOff : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (hsub : aBase.val = base + BitVec.ofNat 64 baseByte)
    (hfit : base.toNat + bs.length < 2 ^ 64) (hbnd : baseByte + aOff.val.toNat + 8 ≤ bs.length)
    (hk : wp Γ Q X (k (auxRd64 bs (baseByte + aOff.val.toNat), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_aux_rd64" (aBase, aOff, ()) k) m :=
  wp_call_of_spec _ _ (hAux64 _ m _ X ⟨base, bs, baseByte, R, hsub, hfit, hbnd, hm, hk⟩)

public theorem wp_join_grp {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ xs m', P xs m' → wp Γ Q X (body xs) m')
    (hentry : ∀ J : Cont ts, (∀ xs m', P xs m' → J xs m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons body .nil) entry) m := by
  dsimp only [wp]; intro ⟨J, ⟨⟩⟩ hc
  exact hentry J fun xs m' hp => hc.1 xs m' (hbody xs m' hp)

public theorem wp_join_grp_mem {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Prop)
    (hbody : ∀ xs, P xs → wp Γ Q X (body xs) m)
    (hentry : ∀ J : Cont ts, (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons body .nil) entry) m :=
  wp_join_grp (fun xs m' => m' = m ∧ P xs)
    (fun xs _ ⟨h, hp⟩ => h ▸ hbody xs hp)
    (fun J hJ => hentry J fun xs hp => hJ xs m ⟨rfl, hp⟩)

public theorem wp_call_rd_u32_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    {base : BitVec 64} {bs : List UInt8} {baseWord wN : Nat} {R : Mem 64 → Prop}
    (hsub : a0.val = base + BitVec.ofNat 64 (4 * baseWord)) (hoff : a1.val.toNat = wN)
    (hfit : base.toNat + bs.length < 2 ^ 64) (hlen : 4 * (baseWord + wN) + 4 ≤ bs.length)
    (hm : (bytes base bs ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes bs (baseWord + wN)), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (a0, a1, ()) k) m :=
  wp_call_rd_u32_at hRd baseWord hm hsub hfit (by rw [hoff]; exact hlen) (by rw [hoff]; exact hk)

public theorem wp_call_aux_rd32_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {base : BitVec 64} {bs : List UInt8} {baseByte offN : Nat} {R : Mem 64 → Prop}
    (hsub : a0.val = base + BitVec.ofNat 64 baseByte) (hoff : a1.val.toNat = offN)
    (hfit : base.toNat + bs.length < 2 ^ 64) (hlen : baseByte + offN + 4 ≤ bs.length)
    (hm : (bytes base bs ⋆ R) m) (hk : wp Γ Q X (k (auxRd32 bs (baseByte + offN), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (a0, a1, ()) k) m :=
  wp_call_aux_rd32_at hAux baseByte hm hsub hfit (hoff ▸ hlen) (hoff ▸ hk)

public theorem wp_call_aux_rd64_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {base : BitVec 64} {bs : List UInt8} {baseByte offN : Nat} {R : Mem 64 → Prop}
    (hsub : a0.val = base + BitVec.ofNat 64 baseByte) (hoff : a1.val.toNat = offN)
    (hfit : base.toNat + bs.length < 2 ^ 64) (hlen : baseByte + offN + 8 ≤ bs.length)
    (hm : (bytes base bs ⋆ R) m) (hk : wp Γ Q X (k (auxRd64 bs (baseByte + offN), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64" (a0, a1, ()) k) m :=
  wp_call_aux_rd64_at hAux baseByte hm hsub hfit (hoff ▸ hlen) (hoff ▸ hk)

public theorem wp_call_node_spack {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    {in0 cert : List UInt8} {R : Mem 64 → Prop}
    (hdag : RawDagFramed true aIn0.val in0 aCert.val cert)
    (hm : (bytes aIn0.val in0 ⋆ bytes aCert.val cert ⋆ R) m)
    (hnid : aNid.val.toNat < rawNodeBound true in0 cert)
    (hsid : (rawNodeRec in0 cert aNid.val.toNat).sort_id.toNat < rawSortBound true in0 cert)
    (hk : wp Γ Q X (k (rawNodeSpack in0 cert aNid.val.toNat, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i32]) "cpc_node_spack" (aIn0, aCert, aNid, ()) k) m :=
  wp_call_of_spec _ _
    (hSpack _ m _ X ⟨true, in0, cert, R, hdag, hnid, hsid, dagMem_to_cpcBufs hm, hk⟩)

public theorem wp_call_node_addr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    {p0 pC : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop}
    {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hdag : RawDagFramed true p0 in0 pC cert) (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m)
    (haIn0 : aIn0.val = p0) (haCert : aCert.val = pC)
    (hnid : aNid.val.toNat < rawNodeBound true in0 cert)
    (hk : wp Γ Q X (k (rawNodeAddr p0 pC in0 cert aNid.val.toNat, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i32]) "cpc_node_addr" (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]
  exact hAddr _ m _ X ⟨true, in0, cert, R, hdag, hnid, dagMem_to_cpcBufs hm, hk⟩

public theorem wp_load_nr_a0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p0 pC : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop} {nid : Nat}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hdag : RawDagFramed true p0 in0 pC cert) (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m)
    (hnid : nid < rawNodeBound true in0 cert) (ha : a.val = rawNodeAddr p0 pC in0 cert nid)
    (hk : wp Γ Q X (k (rawNodeRec in0 cert nid).a0) m) : wp Γ Q X (.load i32 a k) m :=
  let ⟨_, hmN⟩ := focus_rawNodeRec hdag hnid (dagMem_to_cpcBufs hm); wp_ld_nr_a0 hmN ha hk

public theorem wp_load_nr_a1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p0 pC : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop} {nid : Nat}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hdag : RawDagFramed true p0 in0 pC cert) (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m)
    (hnid : nid < rawNodeBound true in0 cert) (ha : a.val = rawNodeAddr p0 pC in0 cert nid + 4#64)
    (hk : wp Γ Q X (k (rawNodeRec in0 cert nid).a1) m) : wp Γ Q X (.load i32 a k) m :=
  let ⟨_, hmN⟩ := focus_rawNodeRec hdag hnid (dagMem_to_cpcBufs hm); wp_ld_nr_a1 hmN ha hk

public theorem wp_load_nr_op_ar {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p0 pC : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop} {nid : Nat}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hdag : RawDagFramed true p0 in0 pC cert) (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m)
    (hnid : nid < rawNodeBound true in0 cert) (ha : a.val = rawNodeAddr p0 pC in0 cert nid + 8#64)
    (hk : wp Γ Q X (k (rawNodeRec in0 cert nid).op_ar) m) : wp Γ Q X (.load i32 a k) m :=
  let ⟨_, hmN⟩ := focus_rawNodeRec hdag hnid (dagMem_to_cpcBufs hm); wp_ld_nr_opar hmN ha hk

public theorem wp_call_node_addr_focus {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} (nid : Nat) {R : Mem 64 → Prop}
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr) (haNid : aNid.val.toNat = nid)
    (hnid : nid < rawNodeBound true in0 cert)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hk : ∀ Rnode,
      (bytes (rawNodeAddr in0Ptr certPtr in0 cert nid)
        (rawNodeRec in0 cert nid).toBytes ⋆ Rnode) m →
      wp Γ Q X (k (rawNodeAddr in0Ptr certPtr in0 cert nid, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) "cpc_node_addr" (aIn0, aCert, aNid, ()) k) m := by
  have hmBufs := dagMem_to_cpcBufs hm
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag hnid hmBufs
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]
  refine hAddr _ m _ X ⟨true, in0, cert, R, hdag, by rw [haNid]; exact hnid, hmBufs, ?_⟩
  rw [haNid]; exact hk Rnode hmNode

public theorem wp_call_node_addr_ctx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (hk : ∀ (wnr : NodeRec) (Rnode : Mem 64 → Prop),
      (⟨p, c⟩ : DagView).nodeRec? nid = some wnr →
      (bytes (rawNodeAddr in0Ptr certPtr in0 cert nid)
        (rawNodeRec in0 cert nid).toBytes ⋆ Rnode) m →
      wp Γ Q X (k (rawNodeAddr in0Ptr certPtr in0 cert nid, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) "cpc_node_addr" (aIn0, aCert, aNid, ()) k) m := by
  rcases cpc_rawDagCtx_node_lookup hctx hnid with ⟨hnb, _, wnr, hwnr⟩
  exact wp_call_node_addr_focus hAddr nid hctx.1 haIn0 haCert haNid hnb hm
    fun Rnode hmNode => hk wnr Rnode hwnr hmNode

public theorem wp_call_pool_base_ctx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
    (nid : Nat) {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr) (haNid : aNid.val.toNat = nid)
    (hk : wp Γ Q X (k (rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
      in0Ptr certPtr in0 cert, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) "cpc_node_pool_base" (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hPoolBase
  refine ⟨in0, cert, R, hctx.1, hm, ?_⟩; rwa [haNid]

public theorem wp_call_rd_pool_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
    {nid idx : Nat} {aBase aWord : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hbase : aBase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
      in0Ptr certPtr in0 cert)
    (hword : aWord.val.toNat = idx) (hidx : idx < ((⟨p, c⟩ : DagView).poolForNode nid).size)
    (hk : wp Γ Q X (k ((((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_rd_u32" (aBase, aWord, ()) k) m := by
  rcases cpc_poolForNode_u32_props hctx (nid := nid) (idx := idx) hidx with
    ⟨hpbaseEq, hbaseFit, hpoolBnd, hpoolVal⟩
  have hmPool : ∃ Rp,
      (bytes (if decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) then certPtr else in0Ptr)
        (if decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) then cert else in0) ⋆ Rp) m := by
    cases decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)
    · exact ⟨bytes certPtr cert ⋆ R, by simp only [Bool.false_eq_true, ↓reduceIte]; fperm hm⟩
    · exact ⟨bytes in0Ptr in0 ⋆ R, by simp only [↓reduceIte]; fperm hm⟩
  rcases hmPool with ⟨Rp, hmPool⟩
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  refine ⟨_, _, _, Rp, hbase.trans hpbaseEq, hbaseFit, by rw [hword]; exact hpoolBnd, hmPool, ?_⟩
  rw [hword, hpoolVal]; exact hk

public theorem wp_pool_or_rd_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {cur k : BitVec 32} {P : Nat → Prop}
    {aPbase aIdx : Arg Val i64} {cont : Tup Val [i32] → Expr Val Cont rs} {R : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hcur : cur.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hop : ((rawNodeRec in0 cert cur.toNat).op_ar &&& 0xFFFF#32) = 10#32)
    (har : ((rawNodeRec in0 cert cur.toNat).op_ar >>> 16) = 3#32)
    (hk : k.toNat < (rawNodeRec in0 cert cur.toNat).a1.toNat)
    (hpbase : aPbase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤
      cur.toNat)) in0Ptr certPtr in0 cert)
    (haIdx : aIdx.val.toNat = (rawNodeRec in0 cert cur.toNat).a0.toNat + k.toNat)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hcont : ∀ lk : BitVec 32, lk.toNat < (⟨p, c⟩ : DagView).nNodes →
      (P lk.toNat → DagOrHasDisjunct ⟨p, c⟩ P cur.toNat) → wp Γ Q X (cont (lk, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_rd_u32" (aPbase, aIdx, ()) cont) m := by
  rcases cpc_rawDagCtx_node_lookup hctx hcur with ⟨_, _, wnr, hwnr⟩
  rcases nodeRec_bounds_of_rawDagCtx hctx hcur hwnr with
    ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, hPool, _⟩
  have hwnrOp : wnr.op = NodeOp.or.toUInt16 := cpc_u16_eq_of_bv32 (by rw [← hopEq, hop]; rfl)
  have hwnrAr : wnr.ar = .pooled := cpc_arity_eq_of_bv32 (by rw [← harEq, har]; rfl)
  rcases hPool hwnrAr with ⟨hpoolFit, ⟨hbad, _⟩ | ⟨_, _, hchildLt⟩⟩
  · rw [hwnrOp] at hbad; cases hbad
  rw [show (rawNodeRec in0 cert cur.toNat).a1.toNat = wnr.a1.toNat by
        rw [ha1Eq, UInt32.toNat_toBitVec]] at hk
  rw [show (rawNodeRec in0 cert cur.toNat).a0.toNat = wnr.a0.toNat by
        rw [ha0Eq, UInt32.toNat_toBitVec]] at haIdx
  have hidxLt : wnr.a0.toNat + k.toNat < ((⟨p, c⟩ : DagView).poolForNode cur.toNat).size := by
    omega
  have hlkLt :
      (((⟨p, c⟩ : DagView).poolForNode cur.toNat)[wnr.a0.toNat + k.toNat]'hidxLt).toNat <
      (⟨p, c⟩ : DagView).nNodes :=
    Nat.lt_trans (hchildLt k.toNat hk hidxLt) hcur
  refine wp_call_rd_pool_at hRd32 hctx hm hpbase haIdx hidxLt ?_
  refine hcont _ (by simpa using hlkLt) fun hPlk =>
    .pooled hcur hwnr hwnrOp hwnrAr hk (Array.getElem?_eq_getElem hidxLt) hlkLt
      (by simpa using hPlk)

public theorem wp_call_spack_ctx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (hk : SortPackMatches ((⟨p, c⟩ : DagView).nodeSortExt nid) (rawNodeSpack in0 cert nid) →
      wp Γ Q X (k (rawNodeSpack in0 cert nid, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) "cpc_node_spack" (aIn0, aCert, aNid, ()) k) m := by
  rcases rawDagCtx_inv hctx with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, haSz, _, hnodeP⟩
  rcases hnodeP nid (haSz.symm ▸ hnid) with ⟨hsidBnd, _, hspMatch⟩
  rcases cpc_rawDagCtx_node_lookup hctx hnid with ⟨hnb, _, _, _⟩
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hSpack
  refine ⟨true, in0, cert, R, hctx.1, by rwa [haNid], by rwa [haNid], dagMem_to_cpcBufs hm, ?_⟩
  rw [haNid]; exact hk hspMatch

public theorem wp_call_unwrap_not_ctx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (hk : ∀ r : BitVec 32,
      (r = 0xFFFFFFFF#32 → dagUnwrapNot? ⟨p, c⟩ nid = none) →
      (r ≠ 0xFFFFFFFF#32 → ∃ a : UInt32, dagUnwrapNot? ⟨p, c⟩ nid = some a ∧
        a ≠ noneId ∧ r = a.toBitVec ∧ a.toNat < p.nodes.size + c.nodesX.size) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) "cpc_unwrap_not" (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hUnwrap
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
    hctx, by rwa [haNid], hm, ?_⟩
  rw [haNid]
  cases hu : dagUnwrapNot? ⟨p, c⟩ nid with
  | none => exact hk 0xFFFFFFFF#32 (fun _ => hu) (fun h => absurd rfl h)
  | some a =>
    rcases cpc_dagUnwrapNot?_bounds hctx hnid hu with ⟨_, haLt, haNe⟩
    have haBvNe : a.toBitVec ≠ 0xFFFFFFFF#32 := fun he => haNe (UInt32.toBitVec_inj.mp he)
    exact hk a.toBitVec (fun he => absurd he haBvNe) (fun _ => ⟨a, hu, haNe, rfl, haLt⟩)

public theorem wp_call_match_not_ctx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid aInner : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (hk : wp Γ Q X
      (k (if dagMatchNotB ⟨p, c⟩ nid (UInt32.ofBitVec aInner.val) then 1#64 else 0#64, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32, i32]) "cpc_match_not"
      (aIn0, aCert, aNid, aInner, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hMatch
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
    hctx, by rwa [haNid], hm, ?_⟩
  rwa [haNid]

public theorem wp_call_bin_children_ctx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
    {nid : Nat} {wantOp : UInt16} {aIn0 aCert : Arg Val i64} {aNid aOp : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (haOp : aOp.val.toNat = wantOp.toNat) (hnotDtT : wantOp ≠ NodeOp.dtTester.toUInt16)
    (hk : ∀ pq : BitVec 64,
      (pq ≠ 0xFFFFFFFFFFFFFFFF#64 → ∃ l0 l1 : UInt32,
        dagBinChildren? ⟨p, c⟩ nid wantOp = some (l0, l1) ∧
        BitVec.setWidth 32 pq = l0.toBitVec ∧
        BitVec.setWidth 32 (pq >>> (32 : BitVec 64)) = l1.toBitVec ∧
        l0.toNat < p.nodes.size + c.nodesX.size ∧ l1.toNat < p.nodes.size + c.nodesX.size) →
      wp Γ Q X (k (pq, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32, i32]) "cpc_bin_children"
      (aIn0, aCert, aNid, aOp, ()) k) m := by
  have hwLt : aOp.val.toNat < 2 ^ 16 := by rw [haOp]; exact wantOp.toBitVec.isLt
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hBin
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
    hctx, by rwa [haNid], hwLt, hm, ?_⟩
  rw [haNid, haOp, UInt16.ofNat_toNat]
  cases hb : dagBinChildren? ⟨p, c⟩ nid wantOp with
  | none => exact hk 0xFFFFFFFFFFFFFFFF#64 (fun h => absurd rfl h)
  | some pair =>
    have hbOrig := hb; rcases pair with ⟨l0, l1⟩
    rcases cpc_pack_u32_pair_props l0.toBitVec l1.toBitVec with ⟨hlo, hhi, _, _⟩
    have hbBounds : l0.toNat < p.nodes.size + c.nodesX.size ∧
        l1.toNat < p.nodes.size + c.nodesX.size := by
      unfold dagBinChildren? at hb
      rcases cpc_rawDagCtx_node_lookup hctx hnid with ⟨_, hnidN, nr, hnr⟩
      rw [hnr] at hb; dsimp only at hb
      have hnb := nodeRec_bounds_of_rawDagCtx hctx hnidN hnr; dsimp only at hnb
      by_cases hopNe : (nr.op != wantOp) = true
      · simp [hopNe] at hb
      · simp only [hopNe, Bool.false_eq_true, ↓reduceIte] at hb
        have hopW : nr.op = wantOp :=
          bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hopNe)
        by_cases har2 : (nr.ar == .inline2) = true
        · simp only [har2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          have har2' : nr.ar = .inline2 := by
            cases hca : nr.ar <;> first | rfl | (rw [hca] at har2; cases har2)
          rcases hnb.2.2.2.2.2.2.2.2.2.2.2.2.1 har2' with ⟨hT, _⟩ | ⟨_, h0, h1⟩
          · exact (hnotDtT (hopW ▸ hT)).elim
          · exact ⟨Nat.lt_trans h0 hnid, Nat.lt_trans h1 hnid⟩
        · simp only [har2, Bool.false_eq_true, ↓reduceIte] at hb
          by_cases harP : (nr.ar == .pooled && nr.a1 == 2) = true
          · simp only [harP, ↓reduceIte] at hb
            rcases Bool.and_eq_true _ _ |>.mp harP with ⟨harPB, ha1B⟩
            have harP' : nr.ar = .pooled := by
              cases hca : nr.ar <;> first | rfl | (rw [hca] at harPB; cases harPB)
            have ha12 : nr.a1.toNat = 2 := by rw [beq_iff_eq.mp ha1B]; rfl
            rcases hnb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 harP' with
              ⟨hpoolLe, ⟨_, _, ha13, _⟩ | ⟨_, _, hchild⟩⟩
            · exact absurd (ha12.symm.trans ha13) (by decide)
            · have hp0 : nr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode nid).size :=
                Nat.lt_of_lt_of_le (ha12 ▸ Nat.lt_add_of_pos_right (by decide : 0 < 2)) hpoolLe
              have hp1 : nr.a0.toNat + 1 < ((⟨p, c⟩ : DagView).poolForNode nid).size :=
                Nat.lt_of_lt_of_le (ha12 ▸ Nat.add_lt_add_left (by decide : 1 < 2) _) hpoolLe
              rw [Array.getElem?_eq_getElem hp0, Array.getElem?_eq_getElem hp1] at hb
              simp only [Option.some.injEq, Prod.mk.injEq] at hb; rcases hb with ⟨rfl, rfl⟩
              exact ⟨Nat.lt_trans (hchild 0 (ha12 ▸ by decide) hp0) hnid,
                     Nat.lt_trans (hchild 1 (ha12 ▸ by decide) hp1) hnid⟩
          · simp [harP] at hb
    exact hk _ fun _ => ⟨l0, l1, hbOrig, hlo, hhi, hbBounds.1, hbBounds.2⟩

public theorem wp_call_bin_children_or_ctx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid aOp : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (haOp : aOp.val = 0x000A#32)
    (hk : ∀ pq : BitVec 64,
      (pq ≠ 0xFFFFFFFFFFFFFFFF#64 → ∃ l0 l1 : UInt32,
        dagBinChildren? ⟨p, c⟩ nid NodeOp.or.toUInt16 = some (l0, l1) ∧
        BitVec.setWidth 32 pq = l0.toBitVec ∧
        BitVec.setWidth 32 (pq >>> (32 : BitVec 64)) = l1.toBitVec ∧
        l0.toNat < p.nodes.size + c.nodesX.size ∧ l1.toNat < p.nodes.size + c.nodesX.size) →
      wp Γ Q X (k (pq, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32, i32]) "cpc_bin_children"
      (aIn0, aCert, aNid, aOp, ()) k) m :=
  wp_call_bin_children_ctx hBin hctx hm haIn0 haCert hnid haNid
    (by rw [haOp]; rfl) (by decide) hk

public theorem wp_call_is_var_sym_ctx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hVar : Γ.Has "cpc_node_is_var_sym" cpcNodeIsVarSymSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (hk : wp Γ Q X (k (if dagIsVarSymNodeB ⟨p, c⟩ nid then 1#64 else 0#64, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) "cpc_node_is_var_sym" (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hVar
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
    hctx, by rwa [haNid], hm, ?_⟩
  rwa [haNid]

/-! ## 6. Shared Sub-Checker Combinators (`cpc_sub_aux_span_ok` & `cpc_validate_vmap_spack`) -/

/-- **Shared `CERT.AUX` Single-Span Guard & Memory-Focus Combinator (`cpc_sub_aux_span_ok`):**
From a decoded `Cert` (`decodeCert cert = some c`) and C0 span guards
`auxBytesBv.ult offBv = false` (`off <= aux_bytes`) and
`(auxBytesBv - offBv).ult lenBv = false` (`len <= aux_bytes - off`), derives overflow-free bounds,
pointer normalization, `c.aux` ↔ `cert` sub-slice equality, and reversible `bytes` focusing. -/
public theorem cpc_sub_aux_span_ok {certPtr auxBytesBv offBv lenBv : BitVec 64}
    {cert : List UInt8} {c : Cert} (hdc : decodeCert cert = some c)
    (hauxEq : auxBytesBv.toNat = c.header.auxBytes.toNat)
    (hoffB : auxBytesBv.ult offBv = false) (hlenB : (auxBytesBv - offBv).ult lenBv = false) :
    let auxOff := c.header.layout.auxOff
    let auxBytes := c.header.auxBytes.toNat
    let ptr := (certPtr + BitVec.ofNat 64 auxOff) + offBv
    let subBs := sliceBytes cert (auxOff + offBv.toNat) lenBv.toNat
    offBv.toNat ≤ auxBytes ∧ lenBv.toNat ≤ auxBytes - offBv.toNat ∧
    offBv.toNat + lenBv.toNat ≤ auxBytes ∧ auxOff + offBv.toNat + lenBv.toNat ≤ cert.length ∧
    ptr = certPtr + BitVec.ofNat 64 (auxOff + offBv.toNat) ∧ subBs.length = lenBv.toNat ∧
    sliceBytes c.aux offBv.toNat lenBv.toNat = subBs ∧
    (cert.length ≤ 2 ^ 64 → ∀ {R : Mem 64 → Prop} {m : Mem 64},
      (bytes certPtr cert ⋆ R) m →
      ∃ Fslice : Mem 64 → Prop, (bytes ptr subBs ⋆ Fslice) m ∧
        ∀ m', (bytes ptr subBs ⋆ Fslice) m' → (bytes certPtr cert ⋆ R) m') := by
  dsimp only
  rcases cert_aux_eq_drop_take hdc with ⟨hauxLen, hauxFit, hauxSlice⟩
  have hoffLe : offBv.toNat ≤ c.header.auxBytes.toNat := by
    rw [← hauxEq]; exact cpc_bv_ult_false hoffB
  have hlenLe : lenBv.toNat ≤ c.header.auxBytes.toNat - offBv.toNat := by
    rw [← hauxEq]; exact cpc_bv64_sub_le_of_ult_false (by rw [hauxEq]; exact hoffLe) hlenB
  have hcertEnd : c.header.layout.auxOff + offBv.toNat + lenBv.toNat ≤ cert.length := by omega
  have hoffBvEq : offBv = BitVec.ofNat 64 offBv.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt offBv.isLt])
  have hptrEq : (certPtr + BitVec.ofNat 64 c.header.layout.auxOff) + offBv =
      certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + offBv.toNat) := by
    conv => lhs; rhs; rw [hoffBvEq]
    exact ptr_add_ofNat_assoc certPtr c.header.layout.auxOff offBv.toNat
  have hauxSubEq : sliceBytes c.aux offBv.toNat lenBv.toNat =
      sliceBytes cert (c.header.layout.auxOff + offBv.toNat) lenBv.toNat := by
    unfold sliceBytes
    rw [← hauxSlice, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left hlenLe]
  exact ⟨hoffLe, hlenLe, by omega, hcertEnd, hptrEq, sliceBytes_len hcertEnd, hauxSubEq,
    fun hfit _ _ hm => (cpc_bytes_focus_slice hptrEq hcertEnd hfit hm).2.2⟩

/-- **Shared `CERT.AUX` Dual-Span & Sub-Workspace Combinator (`cpc_sub_aux_two_spans_ok`):**
Packs two disjoint (or optional-second-empty) `CERT.AUX` sub-slices `(off1, len1)` and
`(off2, len2)` together with a carved `swLen ≤ remScr` mutable byte buffer `wb` out of
`DagWorkMem`, and restores `DagWorkMem` after any length-preserving scratch mutation `wb'`. -/
public theorem cpc_sub_aux_two_spans_ok {in0Ptr certPtr workPtr p1 p2 : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {ws : CpcWork}
    {auxOff o1 l1 o2 l2 swLen remScr : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hp1 : p1 = certPtr + BitVec.ofNat 64 (auxOff + o1))
    (hp2 : p2 = certPtr + BitVec.ofNat 64 (auxOff + o2))
    (he1 : auxOff + o1 + l1 ≤ cert.length) (he2 : auxOff + o2 + l2 ≤ cert.length)
    (hdisj : l2 = 0 ∨ o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hscrFit : (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + remScr < 2 ^ 64)
    (hswLe : swLen ≤ remScr) (hm : DagWorkMem in0Ptr certPtr workPtr in0 cert wl remScr ws F m) :
    let b1 := sliceBytes cert (auxOff + o1) l1
    let b2 := sliceBytes cert (auxOff + o2) l2
    let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
    b1.length = l1 ∧ b2.length = l2 ∧
    ∃ (wb : List UInt8) (Rsub : Mem 64 → Prop),
      wb.length = swLen ∧ (bytes p1 b1 ⋆ bytes p2 b2 ⋆ bytes scrBase wb ⋆ Rsub) m ∧
      ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = swLen →
        (bytes p1 b1 ⋆ bytes p2 b2 ⋆ bytes scrBase wb' ⋆ Rsub) m' →
        DagWorkMem in0Ptr certPtr workPtr in0 cert wl remScr ws F m' := by
  dsimp only [DagWorkMem] at hm ⊢
  have hdisjOff : l2 = 0 ∨ (auxOff + o1) + l1 ≤ auxOff + o2 ∨
      (auxOff + o2) + l2 ≤ auxOff + o1 := by
    rcases hdisj with h0 | h12 | h21
    · exact Or.inl h0
    · exact Or.inr (Or.inl (Nat.add_assoc auxOff o1 l1 ▸ Nat.add_le_add_left h12 auxOff))
    · exact Or.inr (Or.inr (Nat.add_assoc auxOff o2 l2 ▸ Nat.add_le_add_left h21 auxOff))
  have hcertLe : cert.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit)
  obtain ⟨Fcert, hsplitCert⟩ := cpc_bytes_split_two_opt certPtr cert
    (auxOff + o1) l1 (auxOff + o2) l2 he1 he2 hdisjOff hcertLe
  rw [← hp1, ← hp2] at hsplitCert
  have hmSplit : (CpcWork.At workPtr wl remScr ws ⋆
      (bytes p1 (sliceBytes cert (auxOff + o1) l1) ⋆
       bytes p2 (sliceBytes cert (auxOff + o2) l2) ⋆ Fcert ⋆ bytes in0Ptr in0 ⋆ F)) m := by
    have h1 := hm; rw [hsplitCert] at h1; fperm [sliceBytes] h1
  obtain ⟨wb, Rws, hwbL, hmWb, hrestWork⟩ := cpcWork_carve_sub_work_bytes hscrFit hswLe hmSplit
  refine ⟨sliceBytes_len he1, sliceBytes_len he2, wb, Rws ⋆ Fcert ⋆ bytes in0Ptr in0 ⋆ F, hwbL,
    (by fperm hmWb), fun wb' m' hwb'L hm' => ?_⟩
  have hrest := hrestWork wb' m' hwb'L (by fperm hm')
  have h1 : (bytes in0Ptr in0 ⋆ (bytes p1 ((cert.drop (auxOff + o1)).take l1) ⋆
      bytes p2 ((cert.drop (auxOff + o2)).take l2) ⋆ Fcert) ⋆
      CpcWork.At workPtr wl remScr ws ⋆ F) m' := by fperm [sliceBytes] hrest
  rwa [← hsplitCert] at h1

/-- Reducible C0 AST pattern for the shared `vmap` `cpc_node_spack` validation loop. -/
public abbrev cpcVmapSpackLoopExpr
    (startArg nVarsArg vmapPtrArg workPtrArg in0PtrArg certPtrArg wantSpArg : Arg Val i64)
    (exitExpr : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun Js => .cons (fun p =>
    .let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool (by decide), (Arg.var p.1, nVarsArg, ())⟩ fun p_1 =>
    .jnz (Arg.var p_1.1)
      (.let_ ⟨OpCode.add i64, (Arg.imm 1, Arg.var p.1, ())⟩ fun p_2 =>
       .let_ ⟨OpCode.shl i64, (Arg.var p_2.1, Arg.imm 2, ())⟩ fun p_3 =>
       .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (vmapPtrArg, Arg.var p_3.1, ())
         fun p_4 =>
       .let_ ⟨OpCode.add i64, (workPtrArg, Arg.imm 108, ())⟩ fun p_5 =>
       .load i32 (Arg.var p_5.1) fun ld =>
       .let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p_6 =>
       .let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool (by decide), (Arg.var p_4.1, Arg.var p_6.1, ())⟩
         fun p_7 =>
       .jnz (Arg.var p_7.1) (.ret (Arg.imm 0, ()))
         (.let_ ⟨OpCode.trunc 64 32, (Arg.var p_4.1, ())⟩ fun p_8 =>
          .call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_spack"
            (in0PtrArg, certPtrArg, Arg.var p_8.1, ()) fun p_9 =>
          .let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool (by decide), (Arg.var p_9.1, wantSpArg, ())⟩
            fun p_10 =>
          .jnz (Arg.var p_10.1) (.ret (Arg.imm 0, ()))
            (.let_ ⟨OpCode.add i64, (Arg.var p.1, Arg.imm 1, ())⟩ fun p =>
             .jump Js.1 (Arg.var p.1, ()))))
      exitExpr) .nil) fun Js => .jump Js.1 (startArg, ())

/-- **Shared `vmap` Sort-Pack Validation Loop Combinator (`cpc_validate_vmap_spack`):**
Verifies the C0 `while (v < n_vars)` loop checking `vtid < st->total_nodes` and
`cpc_node_spack(in0_ptr, cert_ptr, (u32)vtid) == wantSp` starting from `startArg`, establishing
both per-slot bounds/sort and `auxVmapTids` membership validity for `exitExpr`. -/
private theorem vmap_loop_arith {v n base len : Nat} (hvLt : v < n)
    (hnvFit : 4 * (1 + n) < 2 ^ 64) (hvmapBnd : base + 4 * (1 + n) ≤ len) :
    4 * (1 + v) < 2 ^ 64 ∧ base + 4 * (1 + v) + 4 ≤ len ∧
    v + 1 < 2 ^ 64 ∧ n - (v + 1) < n - v ∧ v + 1 ≤ n := by omega

public theorem cpc_validate_vmap_spack {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {wfMode : WfMode} {in0Ptr certPtr workPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    {st : CpcState} {Rdag Rst : Mem 64 → Prop}
    {vmapBaseOff : Nat} {startIdx nVarsBv wantSp : BitVec 64}
    {startArg nVarsArg vmapPtrArg workPtrArg in0PtrArg certPtrArg wantSpArg : Arg Val i64}
    {SortPred : SmtSort → Prop} {exitExpr : Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hstTotN : st.total_nodes.toNat = (⟨p, c⟩ : DagView).nNodes)
    (hstartVal : startArg.val = startIdx) (hnVarsVal : nVarsArg.val = nVarsBv)
    (hvmapVal : vmapPtrArg.val = certPtr + BitVec.ofNat 64 vmapBaseOff)
    (hworkVal : workPtrArg.val = workPtr) (hin0Val : in0PtrArg.val = in0Ptr)
    (hcertVal : certPtrArg.val = certPtr) (hwantSpVal : wantSpArg.val = wantSp)
    (hstLe : startIdx.toNat ≤ nVarsBv.toNat) (hnvFit : 4 * (1 + nVarsBv.toNat) < 2 ^ 64)
    (hvmapBnd : vmapBaseOff + 4 * (1 + nVarsBv.toNat) ≤ cert.length)
    (hsortPred : ∀ vt : Nat, vt < (⟨p, c⟩ : DagView).nNodes →
      SortPackMatches ((⟨p, c⟩ : DagView).nodeSortExt vt) wantSp →
      SortPred ((⟨p, c⟩ : DagView).nodeSortExt vt))
    (hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rdag) m)
    (hmSt : (bytes workPtr st.toBytes ⋆ Rst) m) (herr0 : Q (0#64, ()) m)
    (hkExit :
      (∀ k, startIdx.toNat ≤ k → k < nVarsBv.toNat →
        let vt := UInt32.ofNat (auxRd32 (cert.drop vmapBaseOff) (4 * (1 + k))).toNat
        vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
        SortPred ((⟨p, c⟩ : DagView).nodeSortExt vt.toNat)) →
      (∀ vt ∈ auxVmapTids (cert.drop vmapBaseOff) startIdx.toNat
          (nVarsBv.toNat - startIdx.toNat),
        vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
        SortPred ((⟨p, c⟩ : DagView).nodeSortExt vt.toNat)) →
      wp Γ Q X exitExpr m) :
    wp Γ Q X (cpcVmapSpackLoopExpr startArg nVarsArg vmapPtrArg workPtrArg
      in0PtrArg certPtrArg wantSpArg exitExpr) m := by
  let d : DagView := ⟨p, c⟩
  dsimp only [Arg.val] at hnVarsVal hworkVal
  have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ Rdag)) m := by fperm hmDag
  refine wp_loop_inv (ts := [i64])
    (fun (vBv, ()) ml => ml = m ∧ startIdx.toNat ≤ vBv.toNat ∧ vBv.toNat ≤ nVarsBv.toNat ∧
      ∀ k, startIdx.toNat ≤ k → k < vBv.toNat →
        let vt := UInt32.ofNat (auxRd32 (cert.drop vmapBaseOff) (4 * (1 + k))).toNat
        vt.toNat < d.nNodes ∧ SortPred (d.nodeSortExt vt.toNat))
    (fun (vBv, ()) _ => nVarsBv.toNat - vBv.toNat)
    (fun _ hJv0 => by
      fsteps_straight; rw [hstartVal]
      exact hJv0 (startIdx, ()) m
        ⟨rfl, Nat.le_refl _, hstLe, fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1)⟩)
    (fun _ ⟨vBv, ⟨⟩⟩ ml ⟨hmlEq, hvLo, hvLe, hvOk⟩ ihV => ?_)
  subst ml; dsimp only [Blocks.get_here]; fsteps_straight
  refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
  · have hvLt : vBv.toNat < nVarsBv.toNat := by
      dsimp only [Arg.val] at hvLtB; rw [hnVarsVal] at hvLtB; simpa [BitVec.ult] using hvLtB
    rcases vmap_loop_arith hvLt hnvFit hvmapBnd with
      ⟨h4Fit, h4Bnd, hv1Lt64, hmeas, hv1Le⟩
    have hvOff := cpc_bv64_shl2_one_add (v := vBv) h4Fit
    fsteps_straight
    refine wp_call_aux_rd32_at hAux32 vmapBaseOff hmCert hvmapVal hcertFit
      (by dsimp only [Arg.val]; rw [hvOff]; exact h4Bnd) ?_
    dsimp only [Arg.val]; rw [hvOff]; fsteps_straight
    refine wp_load_state_u32 108 hmSt (by dsimp only [Arg.val]; rw [hworkVal]; rfl)
      (by decide) st.slice_total_nodes ?_
    fguard_ok herr0 => hvtLtB
    let vtid64 := auxRd32 cert (vmapBaseOff + 4 * (1 + vBv.toNat))
    have hvtLt : vtid64.toNat < d.nNodes := by
      rwa [bv32_setWidth64_toNat, hstTotN] at hvtLtB
    have hvt32 : (BitVec.setWidth 32 vtid64).toNat = vtid64.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (auxRd32_lt _ _)]
    fsteps_straight
    refine wp_call_spack_ctx hSpack hctx hmDag hin0Val hcertVal hvtLt
      (by dsimp only [Arg.val]; exact hvt32) fun hspMatch => ?_
    fguard_ok herr0 => hvtSpB
    rw [hwantSpVal] at hvtSpB; rw [hvtSpB] at hspMatch
    have hvtSort : SortPred (d.nodeSortExt vtid64.toNat) := hsortPred vtid64.toNat hvtLt hspMatch
    fsteps_straight
    have hv1 : (vBv + 1#64).toNat = vBv.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hv1Lt64]
    refine ihV (vBv + 1#64, ()) m (by dsimp only; rw [hv1]; exact hmeas)
      ⟨rfl, by rw [hv1]; exact Nat.le_succ_of_le hvLo, by rw [hv1]; exact hv1Le,
        fun k hkLo hkHi => ?_⟩
    rw [hv1] at hkHi
    by_cases hlt : k < vBv.toNat
    · exact hvOk k hkLo hlt
    · have hkEq : k = vBv.toNat :=
        Nat.le_antisymm (Nat.le_of_lt_succ hkHi) (Nat.le_of_not_lt hlt)
      subst hkEq; dsimp only
      rw [auxRd32_drop, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _)]
      exact ⟨hvtLt, hvtSort⟩
  · have hvGe : nVarsBv.toNat ≤ vBv.toNat := by
      dsimp only [Arg.val] at hvGeB; rw [hnVarsVal] at hvGeB; exact cpc_bv_ult_false hvGeB
    have hvEq : vBv.toNat = nVarsBv.toNat := Nat.le_antisymm hvLe hvGe
    rw [hvEq] at hvOk
    refine hkExit hvOk fun vt hvt => ?_
    unfold auxVmapTids at hvt
    rcases List.mem_map.mp hvt with ⟨k, hk, hvtEq⟩
    rw [List.mem_range] at hk
    rw [← hvtEq, Nat.add_assoc]
    exact hvOk (startIdx.toNat + k) (Nat.le_add_right _ _)
      (Nat.add_comm k startIdx.toNat ▸ Nat.lt_sub_iff_add_lt.mp hk)

/-- Zero-based specialization (`startIdx = 0`) of `cpc_validate_vmap_spack` (`AC01`, `CRP1`,
`BVP1`). -/
public theorem cpc_validate_vmap_spack_zero {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {wfMode : WfMode} {in0Ptr certPtr workPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    {st : CpcState} {Rdag Rst : Mem 64 → Prop}
    {vmapBaseOff : Nat} {nVarsBv wantSp : BitVec 64}
    {nVarsArg vmapPtrArg workPtrArg in0PtrArg certPtrArg wantSpArg : Arg Val i64}
    {SortPred : SmtSort → Prop} {exitExpr : Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hstTotN : st.total_nodes.toNat = (⟨p, c⟩ : DagView).nNodes)
    (hnVarsVal : nVarsArg.val = nVarsBv)
    (hvmapVal : vmapPtrArg.val = certPtr + BitVec.ofNat 64 vmapBaseOff)
    (hworkVal : workPtrArg.val = workPtr) (hin0Val : in0PtrArg.val = in0Ptr)
    (hcertVal : certPtrArg.val = certPtr) (hwantSpVal : wantSpArg.val = wantSp)
    (hnvFit : 4 * (1 + nVarsBv.toNat) < 2 ^ 64)
    (hvmapBnd : vmapBaseOff + 4 * (1 + nVarsBv.toNat) ≤ cert.length)
    (hsortPred : ∀ vt : Nat, vt < (⟨p, c⟩ : DagView).nNodes →
      SortPackMatches ((⟨p, c⟩ : DagView).nodeSortExt vt) wantSp →
      SortPred ((⟨p, c⟩ : DagView).nodeSortExt vt))
    (hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rdag) m)
    (hmSt : (bytes workPtr st.toBytes ⋆ Rst) m) (herr0 : Q (0#64, ()) m)
    (hkExit :
      (∀ k < nVarsBv.toNat,
        let vt := UInt32.ofNat (auxRd32 (cert.drop vmapBaseOff) (4 * (1 + k))).toNat
        vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
        SortPred ((⟨p, c⟩ : DagView).nodeSortExt vt.toNat)) →
      (∀ vt ∈ auxVmapTids (cert.drop vmapBaseOff) 0 nVarsBv.toNat,
        vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
        SortPred ((⟨p, c⟩ : DagView).nodeSortExt vt.toNat)) →
      wp Γ Q X exitExpr m) :
    wp Γ Q X (cpcVmapSpackLoopExpr (Arg.imm 0) nVarsArg vmapPtrArg workPtrArg
      in0PtrArg certPtrArg wantSpArg exitExpr) m :=
  cpc_validate_vmap_spack hSpack hAux32 hctx hstTotN (startIdx := 0#64) rfl hnVarsVal hvmapVal
    hworkVal hin0Val hcertVal hwantSpVal (Nat.zero_le _) hnvFit hvmapBnd hsortPred hmDag hmSt herr0
    fun hk hall => hkExit (fun k hlt => hk k (Nat.zero_le _) hlt) (by simpa using hall)

/-- Shared equality/disequality literal header unwrapper WP combinator (`BVP1` & `CRP1`):
resolves `(eqTid, wantOp)` from `(litTid, flagArg == 1)` via `cpc_unwrap_not`. -/
public theorem wp_unwrap_eq_or_diseq_hdr {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {Rdag : Mem 64 → Prop}
    {litTid flagBv : BitVec 32} {in0Arg certArg : Arg Val i64} {tidArg flagArg : Arg Val i32}
    {body : Tup Val [i32, i32] → Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rdag) m)
    (hin0Val : in0Arg.val = in0Ptr) (hcertVal : certArg.val = certPtr)
    (htidVal : tidArg.val = litTid) (hflagVal : flagArg.val = flagBv)
    (hlitLt : litTid.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hBody : ∀ (eqBv wantBv : BitVec 32) (wantOp : UInt16),
      eqBv.toNat < (⟨p, c⟩ : DagView).nNodes → wantBv = BitVec.ofNat 32 wantOp.toNat →
      (wantOp = NodeOp.eq.toUInt16 ∨ wantOp = NodeOp.distinct.toUInt16) →
      (((flagBv == 1#32) = false ∧ eqBv.toNat = litTid.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨
       ((flagBv == 1#32) = true ∧
         ((∃ inner, subUnwrapNot? ⟨p, c⟩ litTid.toNat = some inner ∧ inner ≠ noneId ∧
             eqBv.toNat = inner.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨
          (subUnwrapNot? ⟨p, c⟩ litTid.toNat = none ∧
             eqBv.toNat = litTid.toNat ∧ wantOp = NodeOp.distinct.toUInt16)))) →
      wp Γ Q X (body (eqBv, wantBv, ())) m) :
    wp Γ Q X
      (.group (sig := [[i32, i32]])
        (fun _ => Blocks.cons body Blocks.nil)
        (fun Jhdr =>
          .let_ ⟨.cmp .eq i32 .bool (by decide), (flagArg, Arg.imm 1, ())⟩ fun c1 =>
          .jnz (Arg.var c1.1)
            (.call (as := [i64, i64, i32]) (bs := [i32]) "cpc_unwrap_not"
              (in0Arg, certArg, tidArg, ()) fun un =>
              .group (sig := [[i32, i32]])
                (fun _ => Blocks.cons (fun q => .jump Jhdr.1 (Arg.var q.1, Arg.var q.2.1, ()))
                  Blocks.nil)
                fun J2 =>
                  .let_ ⟨.cmp .ne i32 .bool (by decide), (Arg.var un.1, Arg.imm 4294967295, ())⟩
                    fun c2 =>
                  .jnz (Arg.var c2.1)
                    (.jump J2.1 (Arg.var un.1, Arg.imm 13, ()))
                    (.jump J2.1 (tidArg, Arg.imm 14, ())))
            (.jump Jhdr.1 (tidArg, Arg.imm 13, ())))) m := by
  let d : DagView := ⟨p, c⟩
  let Pjoin : Tup Val [i32, i32] → Prop := fun (eqBv, wantBv, ()) =>
    eqBv.toNat < d.nNodes ∧
    ∃ wantOp : UInt16, wantBv = BitVec.ofNat 32 wantOp.toNat ∧
      (wantOp = NodeOp.eq.toUInt16 ∨ wantOp = NodeOp.distinct.toUInt16) ∧
      (((flagBv == 1#32) = false ∧ eqBv.toNat = litTid.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨
       ((flagBv == 1#32) = true ∧
         ((∃ inner, subUnwrapNot? d litTid.toNat = some inner ∧ inner ≠ noneId ∧
             eqBv.toNat = inner.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨
          (subUnwrapNot? d litTid.toNat = none ∧
             eqBv.toNat = litTid.toNat ∧ wantOp = NodeOp.distinct.toUInt16))))
  refine wp_join_same (ts := [i32, i32]) Pjoin
    (fun _ ⟨eqBv, wantBv, ⟨⟩⟩ ⟨heqLt, wantOp, hwantBv, hcases, hhdr⟩ =>
      hBody eqBv wantBv wantOp heqLt hwantBv hcases hhdr)
    (fun _ hJhdr => ?_)
  fguard => his1B hisNe1B
  · rw [hflagVal] at his1B
    have his1 : (flagBv == 1#32) = true := beq_iff_eq.mpr his1B
    refine wp_call_unwrap_not_ctx hUnwrap hctx hmDag hin0Val hcertVal hlitLt
      (by rw [htidVal]) fun r hrNone hrSome => ?_
    refine wp_join_same (ts := [i32, i32]) Pjoin
      (fun _ ⟨q0, q1, ⟨⟩⟩ hP => by
        dsimp only [Blocks.get_here]; fsteps_straight; exact hJhdr (q0, q1, ()) hP)
      (fun _ hJ2 => ?_)
    fguard => hneB heqB
    · fsteps_straight
      rcases hrSome hneB with ⟨inner, hun, hinNe, hrEq, hinLt⟩; rw [hrEq]
      exact hJ2 (inner.toBitVec, 13#32, ())
        ⟨hinLt, NodeOp.eq.toUInt16, rfl, Or.inl rfl,
          Or.inr ⟨his1, Or.inl ⟨inner, hun, hinNe, rfl, rfl⟩⟩⟩
    · fsteps_straight; rw [htidVal]
      exact hJ2 (litTid, 14#32, ())
        ⟨hlitLt, NodeOp.distinct.toUInt16, rfl, Or.inr rfl,
          Or.inr ⟨his1, Or.inr ⟨hrNone heqB, rfl, rfl⟩⟩⟩
  · fsteps_straight; rw [htidVal]; rw [hflagVal] at hisNe1B
    exact hJhdr (litTid, 13#32, ())
      ⟨hlitLt, NodeOp.eq.toUInt16, rfl, Or.inl rfl,
        Or.inl ⟨beq_eq_false_iff_ne.mpr hisNe1B, rfl, rfl⟩⟩

/-- Shared 8-byte-aligned sub-workspace clamping WP combinator
(`if (sub_wlen > cap) sub_wlen = cap;` where `rawSw = ((rem >> 3) << 3)`). -/
public theorem wp_sub_clamp_work_len {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {rawSw capBv : BitVec 64} {rawArg capArg : Arg Val i64} {remScr : Nat}
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hrawVal : rawArg.val = rawSw) (hcapVal : capArg.val = capBv)
    (hrawLe : rawSw.toNat ≤ remScr) (hrawMod8 : rawSw.toNat % 8 = 0)
    (hcapMod8 : capBv.toNat % 8 = 0)
    (hBody : ∀ swBv : BitVec 64,
      swBv.toNat ≤ remScr ∧ swBv.toNat ≤ capBv.toNat ∧ swBv.toNat % 8 = 0 ∧
      swBv.toNat = Nat.min rawSw.toNat capBv.toNat →
      wp Γ Q X (body (swBv, ())) m) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun _ => Blocks.cons body Blocks.nil)
        (fun Jsw =>
          .let_ ⟨.cmp .ugt i64 .bool (by decide), (rawArg, capArg, ())⟩ fun cSw =>
          .jnz (Arg.var cSw.1)
            (.jump Jsw.1 (capArg, ()))
            (.jump Jsw.1 (rawArg, ())))) m := by
  refine wp_join_same (ts := [i64])
    (fun (swBv, ()) =>
      swBv.toNat ≤ remScr ∧ swBv.toNat ≤ capBv.toNat ∧ swBv.toNat % 8 = 0 ∧
      swBv.toNat = Nat.min rawSw.toNat capBv.toNat)
    (fun _ ⟨swBv, ⟨⟩⟩ hP => hBody swBv hP)
    (fun _ hJsw => ?_)
  fguard => hgtB hleB
  · fsteps_straight; rw [hcapVal]
    rw [hrawVal, hcapVal] at hgtB
    exact hJsw (capBv, ()) ⟨Nat.le_trans (Nat.le_of_lt hgtB) hrawLe, Nat.le_refl _,
      hcapMod8, (Nat.min_eq_right (Nat.le_of_lt hgtB)).symm⟩
  · fsteps_straight; rw [hrawVal]
    rw [hrawVal, hcapVal] at hleB
    exact hJsw (rawSw, ()) ⟨hrawLe, hleB, hrawMod8, (Nat.min_eq_left hleB).symm⟩

end CoreProofs

/-! ## 7. Unified Scoped Tactic & Term Kit (Isolated in `CpcWpKit`, Zero Quotations) -/

public section
namespace CpcWpKit
open LeanQbe.T LeanQbe.T.FC.Ext LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

/-- Short `CpcNodeRec` 16-byte length proof term (`Sub/Bvp1`, `Sub/BvpPoly`). -/
scoped fc_recipe! cpcRlenR := "rw [CpcNodeRec.toBytes_length]; decide"
scoped fc_recipe! cpcRefineR (t) := "fsteps_straight <;> refine $t"
scoped fc_recipe! cpcDoneR (t) := "c0_hfast_nogrp_nobound <;> exact $t"
scoped fc_recipe! cpcSapplyR (e) := "fsteps_straight; apply $e"
scoped fc_recipe! cpcCallR (h) :=
  "fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $h"
scoped fc_recipe! cpcJzrR (e h) :=
  "refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $e) fun $h => ?_"
scoped fc_recipe! cpcJzrAnonR (e) :=
  "refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $e) fun _ => ?_"
scoped fc_recipe! cpcWjz0R (e k) :=
  "refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $e) $k"
scoped fc_recipe! cpcWjz0fR (e k) :=
  "refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact $e) $k"
scoped fc_recipe! cpcGuardFR (ret h) := "
  fsteps_straight <;> refine wp_jnz_split'
    (fun _ => by c0_hfast_nogrp_nobound <;> exact $ret) (fun $h => ?_)"
scoped fc_recipe! cpcGuardTR (h ret) := "
  fsteps_straight <;> refine wp_jnz_split'
    (fun $h => ?_) (fun _ => by c0_hfast_nogrp_nobound <;> exact $ret)"
scoped fc_recipe! cpcJnzOrR (hJ hB body) := "
  fsteps_straight <;> refine wp_jnz_split'
    (fun $hB => by c0_hfast_nogrp_nobound <;> exact $hJ $body) (fun _ => ?_)"
scoped fc_recipe! cpcGuardErrR (herr h) :=
  "fsteps_straight; refine cpc_wp_jnz_err $herr fun $h => ?_"
scoped fc_recipe! cpcCmpValR (h) :=
  "have h_ := $h; dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at h_; exact h_"
scoped fc_recipe! cpcPeelGroupR (P hJo hJn) := "
  refine LeanQbe.T.wp_join_group $P
    (fun _ xs mN hP => by (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound <;>
      exact $hJo xs mN hP) (fun _ $hJn => ?_)"
scoped fc_recipe! cpcRec16ZeroR (hm len sl) := "
  refine wp_load_bytes_zero rfl (by decide) $hm rfl
    (by rw [$len]; decide) (by rw [$len]; decide) $sl ?_"
scoped fc_recipe! cpcRec16OffR (o hm len sl) := "
  refine wp_load_bytes_off $o rfl (by decide) $hm (by first | rfl | exact congrArg (_ + ·) rfl)
    (by rw [$len]; decide) (by rw [$len]; decide) $sl ?_"
scoped fc_recipe! cpcStepNodeLoadR (nr hmNode) := "
  fsteps_straight <;> first
  | frecipe cpcRec16ZeroR $hmNode (CpcNodeRec.toBytes_length $nr) (CpcNodeRec.slice_a0 $nr)
  | frecipe cpcRec16OffR 4 $hmNode (CpcNodeRec.toBytes_length $nr) (CpcNodeRec.slice_a1 $nr)
  | frecipe cpcRec16OffR 8 $hmNode (CpcNodeRec.toBytes_length $nr) (CpcNodeRec.slice_op_ar $nr)
  | frecipe cpcRec16OffR 12 $hmNode (CpcNodeRec.toBytes_length $nr) (CpcNodeRec.slice_sort_id $nr)"
scoped fc_recipe! cpcStepLoadRefineR (nr hm t) :=
  "frecipe cpcStepNodeLoadR $nr $hm <;> fsteps_straight <;> refine $t"
scoped fc_recipe! cpcStepLoadGuard0R (nr hm hret0 h) :=
  "frecipe cpcStepNodeLoadR $nr $hm <;> frecipe cpcGuardFR $hret0 $h"
scoped fc_recipe! cpcStepStepHdrR (sh hm) := "
  fsteps_straight <;> first
  | frecipe cpcRec16ZeroR $hm (CpcStepHdr.toBytes_length $sh) (CpcStepHdr.slice_opc_flags $sh)
  | frecipe cpcRec16OffR 4 $hm (CpcStepHdr.toBytes_length $sh) (CpcStepHdr.slice_concl $sh)
  | frecipe cpcRec16OffR 8 $hm (CpcStepHdr.toBytes_length $sh) (CpcStepHdr.slice_n_prem $sh)
  | frecipe cpcRec16OffR 12 $hm (CpcStepHdr.toBytes_length $sh) (CpcStepHdr.slice_n_arg $sh)"
scoped fc_recipe! cpcPhF (o ph hm sl) := "
  refine wp_load_hdr64_u32 $o $hm (congrArg (_ + ·) rfl)
    (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.$sl $ph) ?_"
scoped fc_recipe! cpcChF (o ch hm sl) := "
  refine wp_load_hdr64_u32 $o $hm (congrArg (_ + ·) rfl)
    (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.$sl $ch) ?_"
scoped fc_recipe! cpcSt64 (o hm sl) :=
  "refine wp_load_state_u64 $o $hm (congrArg (_ + ·) rfl) (by decide) (CpcState.$sl _) ?_"
scoped fc_recipe! cpcSt32 (o hm sl) :=
  "refine wp_load_state_u32 $o $hm (congrArg (_ + ·) rfl) (by decide) (CpcState.$sl _) ?_"
scoped fc_recipe! cpcStepProbHdrR (ph hm) := "
  fsteps_straight <;> first
  | refine wp_load_hdr64_u32_0 $hm rfl (CpcProbHdr.toBytes_length $ph)
      (CpcProbHdr.slice_magic $ph) ?_
  | frecipe cpcPhF 4 $ph $hm slice_version | frecipe cpcPhF 8 $ph $hm slice_n_sorts
  | frecipe cpcPhF 12 $ph $hm slice_n_syms | frecipe cpcPhF 16 $ph $hm slice_n_nodes
  | frecipe cpcPhF 20 $ph $hm slice_n_pool | frecipe cpcPhF 24 $ph $hm slice_n_lit
  | frecipe cpcPhF 28 $ph $hm slice_n_asserts | frecipe cpcPhF 32 $ph $hm slice_n_lemmas
  | frecipe cpcPhF 36 $ph $hm slice_n_dt | frecipe cpcPhF 40 $ph $hm slice_prob_bytes
  | frecipe cpcPhF 44 $ph $hm slice_rom_bytes | frecipe cpcPhF 48 $ph $hm slice_reserved0
  | frecipe cpcPhF 52 $ph $hm slice_reserved1 | frecipe cpcPhF 56 $ph $hm slice_reserved2
  | frecipe cpcPhF 60 $ph $hm slice_reserved3"
scoped fc_recipe! cpcStepCertHdrR (ch hm) := "
  fsteps_straight <;> first
  | refine wp_load_hdr64_u32_0 $hm rfl (CpcCertHdr.toBytes_length $ch)
      (CpcCertHdr.slice_magic $ch) ?_
  | frecipe cpcChF 4 $ch $hm slice_version | frecipe cpcChF 8 $ch $hm slice_n_sorts_x
  | frecipe cpcChF 12 $ch $hm slice_n_syms_x | frecipe cpcChF 16 $ch $hm slice_n_nodes_x
  | frecipe cpcChF 20 $ch $hm slice_n_pool_x | frecipe cpcChF 24 $ch $hm slice_n_lit_x
  | frecipe cpcChF 28 $ch $hm slice_n_steps | frecipe cpcChF 32 $ch $hm slice_step_words
  | frecipe cpcChF 36 $ch $hm slice_max_depth | frecipe cpcChF 40 $ch $hm slice_scratch_bytes
  | frecipe cpcChF 44 $ch $hm slice_aux_bytes | frecipe cpcChF 48 $ch $hm slice_reserved0
  | frecipe cpcChF 52 $ch $hm slice_reserved1 | frecipe cpcChF 56 $ch $hm slice_reserved2
  | frecipe cpcChF 60 $ch $hm slice_reserved3"
scoped fc_recipe! cpcStepStateLoadR (hm) := "
  fsteps_straight <;> first
  | refine wp_load_state_0 $hm rfl ?_ | frecipe cpcSt64 8 $hm slice_in0_len
  | frecipe cpcSt64 16 $hm slice_cert_ptr | frecipe cpcSt64 24 $hm slice_cert_len
  | frecipe cpcSt64 32 $hm slice_work_ptr | frecipe cpcSt64 40 $hm slice_work_len
  | frecipe cpcSt64 48 $hm slice_fact_off | frecipe cpcSt64 56 $hm slice_scope_off
  | frecipe cpcSt64 64 $hm slice_mark_off | frecipe cpcSt64 72 $hm slice_scratch_off
  | frecipe cpcSt64 80 $hm slice_scratch_top | frecipe cpcSt32 88 $hm slice_n_sorts
  | frecipe cpcSt32 92 $hm slice_n_syms | frecipe cpcSt32 96 $hm slice_n_nodes
  | frecipe cpcSt32 100 $hm slice_total_sorts | frecipe cpcSt32 104 $hm slice_total_syms
  | frecipe cpcSt32 108 $hm slice_total_nodes | frecipe cpcSt32 112 $hm slice_n_steps
  | frecipe cpcSt32 116 $hm slice_max_depth | frecipe cpcSt32 120 $hm slice_cur_depth
  | frecipe cpcSt32 124 $hm slice_mark_epoch"
scoped fc_recipe! cpcStepStateU64R (off hmSt sl) := "
  fsteps_straight <;> refine wp_load_state_u64 $off $hmSt (congrArg (_ + ·) rfl) (by decide) $sl ?_"
scoped fc_recipe! cpcStepStateU32R (off hmSt sl) := "
  fsteps_straight <;> refine wp_load_state_u32 $off $hmSt (congrArg (_ + ·) rfl) (by decide) $sl ?_"

scoped syntax (name := cpcRlenTerm) "rlen" : term
scoped syntax (name := cpcC0sTac) "c0s" : tactic
scoped syntax (name := cpcC0fTac) "c0f" : tactic
scoped syntax (name := cpcC0fgTac) "c0fg" : tactic
scoped syntax (name := cpcC0RefineTac) "c0_refine" term : tactic
scoped syntax (name := cpcC0DoneTac) "c0_done" term : tactic
scoped syntax (name := cpcSrefineTac) "srefine " term : tactic
scoped syntax (name := cpcSapplyTac) "sapply " term : tactic
scoped syntax (name := cpcC0callTac) "c0call " ident : tactic
scoped syntax (name := cpcJzrTac) "jzr " term:max "," ident : tactic
scoped syntax (name := cpcJzrAnonTac) "jzr_ " term:max : tactic
scoped syntax (name := cpcWjz0Tac) "wjz0 " term:max term:max : tactic
scoped syntax (name := cpcWjz0fTac) "wjz0f " term:max term:max : tactic
scoped syntax (name := cpcGuardFTac) "c0_guard_f" term "," ident : tactic
scoped syntax (name := cpcGuardTTac) "c0_guard_t" ident "," term : tactic
scoped syntax (name := cpcJnzOrTac) "c0_jnz_or" ident "," ident "," term : tactic
scoped syntax (name := cpcStepGuard0Tac) "step_guard0" term "," ident : tactic
scoped syntax (name := cpcGuardRet0Tac) "guard_ret0" term:max ident : tactic
scoped syntax (name := cpcGuardCrp0Tac) "guard_crp0" term "," ident : tactic
scoped syntax (name := cpcGuardCs0Tac) "guard_cs0" term "," ident : tactic
scoped syntax (name := cpcCmpValTac) "cmpVal " ident : tactic
scoped syntax (name := cpcPeelPGroupTac) "peel_p_group" term "," ident "," ident : tactic
scoped syntax (name := cpcStepNodeLoadTac) "step_node_load" term "," term : tactic
scoped syntax (name := cpcStepLoadRefineTac) "step_load_refine" term "," term "," term : tactic
scoped syntax (name := cpcStepLoadGuard0Tac)
  "step_load_guard0" term "," term "," term "," ident : tactic
scoped syntax (name := cpcStepShCcTac) "step_sh_cc" fcRecipeArg term : tactic
scoped syntax (name := cpcStepShBbTac) "step_sh_bb" fcRecipeArg term : tactic
scoped syntax (name := cpcStepPhCcTac) "step_ph_cc" fcRecipeArg term : tactic
scoped syntax (name := cpcStepPhBbTac) "step_ph_bb" fcRecipeArg term : tactic
scoped syntax (name := cpcStepProbHdr6ExtTac) "step_prob_hdr6_ext" fcRecipeArg term : tactic
scoped syntax (name := cpcStepChCcTac) "step_ch_cc" fcRecipeArg term : tactic
scoped syntax (name := cpcStepChBbTac) "step_ch_bb" fcRecipeArg term : tactic
scoped syntax (name := cpcStepCertHdr5ExtTac) "step_cert_hdr5_ext" fcRecipeArg term : tactic
scoped syntax (name := cpcStepStArrTac) "step_st_arr" term : tactic
scoped syntax (name := cpcStepStCcTac) "step_st_cc" term : tactic
scoped syntax (name := cpcStepStBbTac) "step_st_bb" term : tactic
scoped syntax (name := cpcStepStateU64Tac) "step_state_u64" num "," ident "," term : tactic
scoped syntax (name := cpcStepStateU32Tac) "step_state_u32" num "," ident "," term : tactic
end CpcWpKit
end

meta section
namespace CpcWpKit
open Lean Elab Tactic

private def runR (nm : Name) (args : Array Syntax := #[]) : TacticM Unit :=
  LeanQbe.T.FC.Ext.evalTacFrecipeImpl
    (mkIdent (`LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit ++ nm)) args

private def wa (s : Syntax) : Syntax :=
  if s.isIdent || s.isNatLit?.isSome || s.isStrLit?.isSome then s
  else match s.reprint with
    | some raw => mkAtom ("(" ++ raw.trimAscii.toString ++ ")") | none => s

@[term_elab cpcRlenTerm] public def elabCpcRlen : Term.TermElab := fun _ ty? => do
  let some ty := ty? | throwError "rlen: expected type required"
  let mv ← Meta.mkFreshExprSyntheticOpaqueMVar ty
  let _ ← Tactic.run mv.mvarId! (runR `cpcRlenR); instantiateMVars mv

@[tactic cpcC0sTac] public def evalC0s : Tactic :=
  fun _ => FC.HeadCore.runFstepsStraight false 10000
@[tactic cpcC0fTac] public def evalC0f : Tactic :=
  fun _ => FC.HeadCore.headSteps { pruneJnz := false, useBound := false } 10000
@[tactic cpcC0fgTac] public def evalC0fg : Tactic :=
  fun _ => FC.HeadCore.headSteps { unrollGroup := false, pruneJnz := false, useBound := false }
    10000
@[tactic cpcC0RefineTac, tactic cpcSrefineTac] public def evalC0Refine : Tactic :=
  fun s => runR `cpcRefineR #[wa s[1]]
@[tactic cpcC0DoneTac] public def evalC0Done : Tactic := fun s => runR `cpcDoneR #[wa s[1]]
@[tactic cpcSapplyTac] public def evalSapply : Tactic := fun s => runR `cpcSapplyR #[wa s[1]]
@[tactic cpcC0callTac] public def evalC0call : Tactic := fun s => runR `cpcCallR #[s[1]]
@[tactic cpcJzrTac] public def evalJzr : Tactic := fun s => runR `cpcJzrR #[wa s[1], s[3]]
@[tactic cpcJzrAnonTac] public def evalJzrAnon : Tactic := fun s => runR `cpcJzrAnonR #[wa s[1]]
@[tactic cpcWjz0Tac] public def evalWjz0 : Tactic := fun s => runR `cpcWjz0R #[wa s[1], wa s[2]]
@[tactic cpcWjz0fTac] public def evalWjz0f : Tactic := fun s => runR `cpcWjz0fR #[wa s[1], wa s[2]]
@[tactic cpcGuardFTac, tactic cpcStepGuard0Tac, tactic cpcGuardRet0Tac]
public def evalGuardF : Tactic := fun s => runR `cpcGuardFR #[wa s[1], s[s.getNumArgs - 1]]
@[tactic cpcGuardTTac] public def evalGuardT : Tactic := fun s => runR `cpcGuardTR #[s[1], wa s[3]]
@[tactic cpcJnzOrTac] public def evalJnzOr : Tactic :=
  fun s => runR `cpcJnzOrR #[s[1], s[3], wa s[5]]
@[tactic cpcGuardCrp0Tac, tactic cpcGuardCs0Tac] public def evalGuardErr : Tactic :=
  fun s => runR `cpcGuardErrR #[wa s[1], s[3]]
@[tactic cpcCmpValTac] public def evalCmpVal : Tactic := fun s => runR `cpcCmpValR #[s[1]]
@[tactic cpcPeelPGroupTac] public def evalPeelPGroup : Tactic :=
  fun s => runR `cpcPeelGroupR #[wa s[1], s[3], s[5]]
@[tactic cpcStepNodeLoadTac] public def evalStepNodeLoad : Tactic :=
  fun s => runR `cpcStepNodeLoadR #[wa s[1], wa s[3]]
@[tactic cpcStepLoadRefineTac] public def evalStepLoadRefine : Tactic :=
  fun s => runR `cpcStepLoadRefineR #[wa s[1], wa s[3], wa s[5]]
@[tactic cpcStepLoadGuard0Tac] public def evalStepLoadGuard0 : Tactic :=
  fun s => runR `cpcStepLoadGuard0R #[wa s[1], wa s[3], wa s[5], s[7]]
@[tactic cpcStepShCcTac, tactic cpcStepShBbTac] public def evalStepSh : Tactic :=
  fun s => runR `cpcStepStepHdrR #[s[1], wa s[2]]
@[tactic cpcStepPhCcTac, tactic cpcStepPhBbTac, tactic cpcStepProbHdr6ExtTac]
public def evalStepPh : Tactic := fun s => runR `cpcStepProbHdrR #[s[1], wa s[2]]
@[tactic cpcStepChCcTac, tactic cpcStepChBbTac, tactic cpcStepCertHdr5ExtTac]
public def evalStepCh : Tactic := fun s => runR `cpcStepCertHdrR #[s[1], wa s[2]]
@[tactic cpcStepStArrTac, tactic cpcStepStCcTac, tactic cpcStepStBbTac]
public def evalStepSt : Tactic := fun s => runR `cpcStepStateLoadR #[wa s[1]]
@[tactic cpcStepStateU64Tac] public def evalStepStateU64 : Tactic :=
  fun s => runR `cpcStepStateU64R #[s[1], s[3], wa s[5]]
@[tactic cpcStepStateU32Tac] public def evalStepStateU32 : Tactic :=
  fun s => runR `cpcStepStateU32R #[s[1], s[3], wa s[5]]
end CpcWpKit
end

/-! ## 8. Compile-Time `#assert_std3` Kernel Axiom Audits -/

#assert_std3 cpc_raw_op_ar_decode
#assert_std3 cpc_bytes_focus_slice
#assert_std3 cpc_bytes_split_two_disjoint
#assert_std3 cpc_bytes_split_two_opt
#assert_std3 bytesOf32_subslice
#assert_std3 bytesOf64_subslice
#assert_std3 cpcWork_at_eq
#assert_std3 cpcWork_carve_scratch32
#assert_std3 cpcWork_restore_scratch32
#assert_std3 cpcWork_carve_sub_work_bytes
#assert_std3 rawStepRuleActiveCtx_unpack
#assert_std3 rawResolvePrems?_forall_of_some
#assert_std3 rawResolvePrems?_mem_inv
#assert_std3 rawResolvePrems?_at_idx
#assert_std3 wp_call_node_addr_ctx
#assert_std3 wp_call_rd_pool_at
#assert_std3 wp_pool_or_rd_u32
#assert_std3 wp_call_spack_ctx
#assert_std3 wp_call_unwrap_not_ctx
#assert_std3 wp_call_bin_children_ctx
#assert_std3 cpc_sub_aux_span_ok
#assert_std3 cpc_sub_aux_two_spans_ok
#assert_std3 cpc_validate_vmap_spack
#assert_std3 cpc_validate_vmap_spack_zero
#assert_std3 wp_unwrap_eq_or_diseq_hdr
#assert_std3 wp_sub_clamp_work_len
#assert_std3 bv64_bounds52_of_ugt_false
#assert_std3 bv64_add_toInt_exact
#assert_std3 bv64_sub_toInt_exact
#assert_std3 bv64_mul_toInt_exact
#assert_std3 bv64_neg_toInt_exact
#assert_std3 cmp_rhs_sort_of_rawDagCtx
#assert_std3 wp_join_grp
#assert_std3 wp_join_grp_mem
#assert_std3 wp_call_node_spack
#assert_std3 wp_call_node_addr
#assert_std3 wp_load_nr_a0

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
