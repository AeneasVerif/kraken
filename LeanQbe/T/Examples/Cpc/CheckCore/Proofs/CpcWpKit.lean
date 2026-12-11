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
meta import Lean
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

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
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

public theorem cpc_bv_ult_false {n : Nat} {a b : BitVec n} (h : a.ult b = false) :
    b.toNat ≤ a.toNat := by
  have : ¬ a.toNat < b.toNat := by simpa [BitVec.ult] using h
  omega

public theorem cpc_bv_ule_false {n : Nat} {a b : BitVec n} (h : b.ule a = false) :
    a.toNat < b.toNat := by
  have : ¬ b.toNat ≤ a.toNat := by simpa [BitVec.ule] using h
  omega

public theorem cpc_arg_bne_false {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a != b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = false) : a = b :=
  bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at h; exact h)

public theorem cpc_arg_beq_true {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a == b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = true) : a = b :=
  of_decide_eq_true (by dsimp only [Arg.val] at h; exact h)

public theorem cpc_arg_beq_false {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a == b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = false) : a ≠ b :=
  of_decide_eq_false (by dsimp only [Arg.val] at h; exact h)

public theorem cpc_arg_ult_true {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a.ult b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = true) :
    a.toNat < b.toNat := by
  dsimp only [Arg.val] at h; simpa [BitVec.ult] using h

public theorem cpc_arg_ult_false {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((a.ult b : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = false) :
    b.toNat ≤ a.toNat :=
  cpc_bv_ult_false (by dsimp only [Arg.val] at h; exact h)

public theorem cpc_arg_ule_false {n : Nat} {a b : BitVec n}
    (h : (Arg.var ((b.ule a : Val Ty.bool), ()).fst : Arg Val Ty.bool).val = false) :
    a.toNat < b.toNat :=
  cpc_bv_ule_false (by dsimp only [Arg.val] at h; exact h)

public theorem cpc_bv64_sub_le_of_ult_false {a b c : BitVec 64}
    (hcb : c.toNat ≤ b.toNat) (h : (b - c).ult a = false) :
    a.toNat ≤ b.toNat - c.toNat := by
  have h1 := cpc_bv_ult_false h
  rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcb)] at h1

public theorem cpc_bv64_sub1_toNat {x : Val i64} (hx : 0 < x.toNat) :
    (x - (1 : Val i64)).toNat = x.toNat - 1 := by
  change (x - 1#64).toNat = x.toNat - 1
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
    rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega))]
  rfl

public theorem cpc_bv32_succ_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem cpc_bv32_succ_val_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + (1 : Val i32)).toNat = x.toNat + 1 :=
  cpc_bv32_succ_toNat h

public theorem cpc_bv64_sw_add_toNat (a b : BitVec 32) :
    (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
    bv32_setWidth64_toNat, bv32_setWidth64_toNat]

public theorem cpc_bv64_sw_add1_toNat (a : BitVec 32) :
    (BitVec.setWidth 64 a + (1 : Val i64)).toNat = a.toNat + 1 := by
  have ha := a.isLt
  rw [bv64_add1_val_toNat (by rw [bv32_setWidth64_toNat]; omega), bv32_setWidth64_toNat]

public theorem cpc_bv64_sw_add1_add_toNat (a b : BitVec 32) :
    ((BitVec.setWidth 64 a + (1 : Val i64)) + BitVec.setWidth 64 b).toNat =
      a.toNat + 1 + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [bv64_add_toNat (by rw [cpc_bv64_sw_add1_toNat, bv32_setWidth64_toNat]; omega),
    cpc_bv64_sw_add1_toNat, bv32_setWidth64_toNat]

public theorem cpc_bv64_shl1_toNat {s : BitVec 64} (hs : 2 * s.toNat < 2 ^ 64) :
    (s <<< (1 : Val i64)).toNat = 2 * s.toNat := by
  change (s <<< 1#64).toNat = _
  rw [BitVec.shiftLeft_eq', show (1#64 : BitVec 64).toNat = 1 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

public theorem cpc_bv64_shl2_one_add {v : Val i64} (hv : 4 * (1 + v.toNat) < 2 ^ 64) :
    (((1 : Val i64) + v) <<< (OfNat.ofNat 2 : Nat)).toNat = 4 * (1 + v.toNat) := by
  change ((1#64 + v) <<< (2 : Nat)).toNat = _
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

public theorem cpc_bv64_mul4_eq_ofNat {x : BitVec 64} (hx : 4 * x.toNat < 2 ^ 64) :
    x * (4 : Val i64) = BitVec.ofNat 64 (4 * x.toNat) := by
  change x * 4#64 = _; apply BitVec.eq_of_toNat_eq
  rw [bv64_mul4_toNat_of_lt hx, bv64_ofNat_toNat_of_lt hx]

public theorem cpc_bv64_mul8_eq_ofNat {x : BitVec 64} (hx : 8 * x.toNat < 2 ^ 64) :
    x * (8 : Val i64) = BitVec.ofNat 64 (8 * x.toNat) := by
  change x * 8#64 = _; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mul_comm, Nat.mod_eq_of_lt hx, bv64_ofNat_toNat_of_lt hx]

public theorem cpc_bv64_or_shl32_toNat {a b : BitVec 64}
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a ||| (b <<< 32)).toNat = a.toNat + 2 ^ 32 * b.toNat := by
  have hand : (a &&& (b <<< 32)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi : i < 32
    · rw [BitVec.getLsbD_shiftLeft]; simp [hi]
    · have haB : a.getLsbD i = false := by
        change a.toNat.testBit i = false
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
      rw [haB, Bool.false_and]
  have hor := (BitVec.add_eq_or_of_and_eq_zero _ _ hand).symm
  have hsh : (b <<< 32).toNat = 2 ^ 32 * b.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hor, BitVec.toNat_add, hsh, Nat.mod_eq_of_lt (by omega)]

public theorem cpc_pack_u32_pair_props (c0 c1 : BitVec 32) :
    let pq : BitVec 64 := BitVec.setWidth 64 c0 ||| (BitVec.setWidth 64 c1 <<< (32 : Nat))
    BitVec.setWidth 32 pq = c0 ∧
    BitVec.setWidth 32 (pq >>> (32 : BitVec 64)) = c1 ∧
    BitVec.setWidth 32 (pq >>> (32 : Nat)) = c1 ∧
    (c0 ≠ 0xFFFFFFFF#32 → pq ≠ 0xFFFFFFFFFFFFFFFF#64) := by
  dsimp only
  have hlo : BitVec.setWidth 32
      (BitVec.setWidth 64 c0 ||| (BitVec.setWidth 64 c1 <<< (32 : Nat))) = c0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hshr : ∀ x : BitVec 64, x >>> (32 : BitVec 64) = x >>> (32 : Nat) := fun x => by
    change x >>> 32#64 = x >>> (32 : Nat); rw [BitVec.ushiftRight_eq']; rfl
  have hhi : BitVec.setWidth 32
      ((BitVec.setWidth 64 c0 ||| (BitVec.setWidth 64 c1 <<< (32 : Nat))) >>> (32 : Nat)) =
      c1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi64 : 32 + i < 64 := by omega
    simp [hi, hi64]
  refine ⟨hlo, by rw [hshr]; exact hhi, hhi, fun hc0 hpq => hc0 ?_⟩
  rw [← hlo, hpq]; rfl

public theorem cpc_u16_eq_of_bv32 {u v : UInt16}
    (h : BitVec.ofNat 32 u.toNat = BitVec.ofNat 32 v.toNat) : u = v := by
  have hu : u.toNat < 2 ^ 32 := Nat.lt_trans u.toBitVec.isLt (by decide)
  have hv : v.toNat < 2 ^ 32 := Nat.lt_trans v.toBitVec.isLt (by decide)
  have htn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at htn
  exact UInt16.toNat_inj.mp htn

public theorem cpc_arity_eq_of_bv32 {a b : ArityCode}
    (h : BitVec.ofNat 32 a.toUInt16.toNat = BitVec.ofNat 32 b.toUInt16.toNat) : a = b := by
  have h1 := cpc_u16_eq_of_bv32 h
  cases a <;> cases b <;> first | rfl | cases h1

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
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat] at h1
    change raw.op_ar.toNat % 65536 = nr.op.toNat % 4294967296 at h1; omega
  have hhiNat : raw.op_ar.toNat / 65536 = nr.ar.toUInt16.toNat := by
    have h1 := congrArg BitVec.toNat har
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at h1
    change raw.op_ar.toNat / 65536 = nr.ar.toUInt16.toNat % 4294967296 at h1; omega
  have harInj : ∀ a b : ArityCode, a.toUInt16.toNat = b.toUInt16.toNat → a = b := by
    intro a b h; cases a <;> cases b <;> first | rfl | cases h
  refine ⟨fun opC arC => ?_, fun opC => ?_, fun arC => ?_⟩
  · have hopCLt : opC.toNat < 65536 := opC.toBitVec.isLt
    have harCLt : arC.toUInt16.toNat < 65536 := arC.toUInt16.toBitVec.isLt
    have hrawLt := raw.op_ar.isLt
    refine ⟨fun hEq => ?_, fun ⟨hA, hO⟩ => ?_⟩
    · have htn := congrArg BitVec.toNat hEq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
      exact ⟨harInj _ _ (by omega), UInt16.toNat_inj.mp (by omega)⟩
    · subst hA hO; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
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

public theorem cpc_list_getD_set_self {α : Type _} (xs : List α) {i : Nat} (v d : α)
    (hi : i < xs.length) : (xs.set i v).getD i d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

public theorem cpc_list_getD_set_ne {α : Type _} (xs : List α) {i j : Nat} (v d : α)
    (hne : i ≠ j) : (xs.set i v).getD j d = xs.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

/-! ## 2. `BytesSlice`, Disjoint Byte-Span Splitting, & Word-Stream Sub-Slices -/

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
  have hlen : (sliceBytes bs off len).length = len := by
    unfold sliceBytes; simp [List.length_take, List.length_drop]; omega
  refine ⟨rfl, hlen, bytes base (bs.take off) ⋆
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
      a + BitVec.ofNat 64 o2 := by
    rw [ptr_add_ofNat_assoc]; congr 1; congr 1; omega
  have hd2 : ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1))).take l2 = (bs.drop o2).take l2 := by
    rw [List.drop_drop, show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega]
  rw [hp2, hd2] at hs2
  refine ⟨bytes a (bs.take o1) ⋆
    bytes (a + BitVec.ofNat 64 (o1 + l1)) ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ⋆
    bytes (a + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1) + l2))
      ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1) + l2)), ?_⟩
  rw [hs1, hs2]; funext m; apply propext
  exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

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
    refine ⟨F, ?_⟩
    rw [hF]; funext m; apply propext
    exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

public theorem cpc_bytes_split_two_opt (a : BitVec 64) (bs : List UInt8)
    (o1 l1 o2 l2 : Nat) (he1 : o1 + l1 ≤ bs.length) (he2 : o2 + l2 ≤ bs.length)
    (hdisj : l2 = 0 ∨ o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1) (hfit : bs.length ≤ 2 ^ 64) :
    ∃ F : Mem 64 → Prop,
      bytes a bs =
        (bytes (a + BitVec.ofNat 64 o1) ((bs.drop o1).take l1) ⋆
         bytes (a + BitVec.ofNat 64 o2) ((bs.drop o2).take l2) ⋆ F) := by
  rcases hdisj with rfl | hdisj'
  · have hs1 := bytes_slice a bs o1 l1 he1 hfit
    refine ⟨bytes a (bs.take o1) ⋆
      bytes (a + BitVec.ofNat 64 (o1 + l1)) (bs.drop (o1 + l1)), ?_⟩
    simp only [List.take_zero, bytes_nil]
    rw [hs1]; funext m; apply propext
    exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩
  · exact cpc_bytes_split_two_disjoint a bs o1 l1 o2 l2 he1 he2 hdisj' hfit

public theorem auxRd32_toBytes4 (w : BitVec 32) :
    auxRd32 (Int.toBytes 4 w.toInt) 0 = BitVec.setWidth 64 w := by
  apply BitVec.eq_of_toNat_eq
  rw [show (0 : Nat) = 4 * 0 from rfl, auxRd32_eq_u32AtBytes, BitVec.toNat_setWidth,
    ← toNat_ofInt32_ofBytes_take4_zero_eq, List.take_of_length_le (by simp [Int.toBytes_length]),
    ofBytes_toBytes, show 8 * 4 = 32 from rfl]
  have hw := w.isLt
  have htake : w.toInt.take 32 = (w.toNat : Int) := by
    simp only [Int.take, BitVec.toInt_eq_msb_cond]; cases w.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Int.emod_eq_of_lt (by omega) (by omega)
    · simp only [↓reduceIte]
      change ((w.toNat : Int) - 4294967296) % 4294967296 = _
      rw [Int.sub_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [htake, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    Nat.mod_eq_of_lt (Nat.lt_trans hw (by decide))]

public theorem auxRd32_bytesOf_i32_at :
    ∀ (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length),
      auxRd32 (bytesOf (t := i32) ws) (4 * i) = BitVec.setWidth 64 (ws[i]'hi)
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | w :: rest, 0, _ => by
    change auxRd32 (Int.toBytes 4 w.toInt ++ bytesOf (t := i32) rest) 0 = BitVec.setWidth 64 w
    have htk : (Int.toBytes 4 w.toInt ++ bytesOf (t := i32) rest).take 4 =
        Int.toBytes 4 w.toInt := List.take_left' (Int.toBytes_length 4 w.toInt)
    rw [← auxRd32_take (n := 4) (by omega), htk]; exact auxRd32_toBytes4 w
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

public theorem bytesOf32_length :
    ∀ ws : List (BitVec 32), (bytesOf (t := i32) ws).length = 4 * ws.length
  | [] => rfl
  | w :: ws => by
    change (Int.toBytes 4 w.toInt ++ bytesOf (t := i32) ws).length = _
    rw [List.length_append, Int.toBytes_length, bytesOf32_length ws, List.length_cons]; omega

public theorem bytesOf32_inj {w1 w2 : List (BitVec 32)}
    (h : bytesOf (t := i32) w1 = bytesOf (t := i32) w2) : w1 = w2 := by
  have hlen : w1.length = w2.length := by
    have h1 := congrArg List.length h
    rw [bytesOf32_length, bytesOf32_length] at h1; omega
  apply List.ext_getElem hlen; intro k hk1 hk2
  have hr1 := auxRd32_bytesOf_i32_at w1 k hk1
  have hr2 := auxRd32_bytesOf_i32_at w2 k hk2
  rw [h] at hr1
  have heq64 := hr1.symm.trans hr2
  have hsw : ∀ x : BitVec 32, BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := fun x => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, bv32_setWidth64_toNat, Nat.mod_eq_of_lt x.isLt]
  rw [← hsw (w1[k]'hk1), ← hsw (w2[k]'hk2), heq64]

public theorem bytesOf32_subslice {bs : List UInt8} {baseOff : Nat} {ps : List (BitVec 32)}
    (_hbnd : baseOff + 4 * ps.length ≤ bs.length)
    (hbs : bytesOf (t := i32) ps = (bs.drop baseOff).take (4 * ps.length))
    (lo cnt : Nat) (hle : lo + cnt ≤ ps.length) :
    let sub := (ps.drop lo).take cnt
    sub.length = cnt ∧
    bytesOf (t := i32) sub = (bs.drop (baseOff + 4 * lo)).take (4 * cnt) := by
  intro sub
  have hsubLen : sub.length = cnt := by simp [sub]; omega
  refine ⟨hsubLen, ?_⟩
  have hsplit1 : ps = ps.take lo ++ sub ++ ps.drop (lo + cnt) := by
    have h1 := (List.take_append_drop lo ps).symm
    have h2 := (List.take_append_drop cnt (ps.drop lo)).symm
    rw [List.drop_drop] at h2
    rw [List.append_assoc]; exact h1.trans (congrArg (ps.take lo ++ ·) h2)
  have hboApp : ∀ a b : List (BitVec 32),
      bytesOf (t := i32) (a ++ b) = bytesOf (t := i32) a ++ bytesOf (t := i32) b := by
    intro a b; induction a with
    | nil => rfl
    | cons x xs ih =>
      change Int.toBytes 4 x.toInt ++ bytesOf (t := i32) (xs ++ b) =
        (Int.toBytes 4 x.toInt ++ bytesOf (t := i32) xs) ++ bytesOf (t := i32) b
      rw [ih, List.append_assoc]
  have h1 : ((bytesOf (t := i32) ps).drop (4 * lo)).take (4 * cnt) = bytesOf (t := i32) sub := by
    conv => lhs; rw [hsplit1, hboApp, hboApp]
    have hpreL : (bytesOf (t := i32) (ps.take lo)).length = 4 * lo := by
      rw [bytesOf32_length]; simp [Nat.min_eq_left (by omega : lo ≤ ps.length)]
    have hsubBL : (bytesOf (t := i32) sub).length = 4 * cnt := by
      rw [bytesOf32_length, hsubLen]
    rw [List.append_assoc, List.drop_left' hpreL, List.take_left' hsubBL]
  rw [hbs] at h1; rw [← h1]
  rw [List.drop_take, List.drop_drop, List.take_take,
    Nat.min_eq_left (by omega : 4 * cnt ≤ 4 * ps.length - 4 * lo)]

public theorem auxRd64_toBytes8 (w : BitVec 64) : auxRd64 (Int.toBytes 8 w.toInt) 0 = w := by
  have h8 : Int.toBytes 8 w.toInt =
      Int.toBytes 4 w.toInt ++ Int.toBytes 4 (w.toInt / 4294967296) := by
    dsimp only [Int.toBytes, List.cons_append, List.nil_append]
    rw [show w.toInt / 256 / 256 / 256 / 256 = w.toInt / 4294967296 by omega]
  have hw := w.isLt
  have hlo : (Int.toBytes 8 w.toInt).take 4 = Int.toBytes 4 (BitVec.setWidth 32 w).toInt := by
    rw [h8, List.take_left' (Int.toBytes_length 4 w.toInt), ← Int.toBytes_emod 4,
      ← Int.toBytes_emod 4 ((BitVec.setWidth 32 w).toInt)]; congr 1
    simp only [Int.take, BitVec.toInt_eq_msb_cond, BitVec.toNat_setWidth]
    cases (BitVec.setWidth 32 w).msb <;> cases w.msb <;>
      (simp only [Bool.false_eq_true, ↓reduceIte]
       rw [show (2 : Int) ^ (8 * 4) = 4294967296 from rfl]
       (try rw [show (↑(2 ^ 64 : Nat) : Int) = 18446744073709551616 from rfl])
       (try rw [show (↑(2 ^ 32 : Nat) : Int) = 4294967296 from rfl]); omega)
  have hhi : ((Int.toBytes 8 w.toInt).drop 4).take 4 =
      Int.toBytes 4 (BitVec.setWidth 32 (w >>> 32)).toInt := by
    rw [show (Int.toBytes 8 w.toInt).drop 4 = Int.toBytes 4 (w.toInt / 4294967296) by
          rw [h8, List.drop_left' (Int.toBytes_length 4 w.toInt)],
      List.take_of_length_le (by simp [Int.toBytes_length]), ← Int.toBytes_emod 4,
      ← Int.toBytes_emod 4 ((BitVec.setWidth 32 (w >>> 32)).toInt)]; congr 1
    have hsw : (BitVec.setWidth 32 (w >>> 32)).toNat = w.toNat / 4294967296 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega)]
    simp only [Int.take, BitVec.toInt_eq_msb_cond, hsw]
    cases (BitVec.setWidth 32 (w >>> 32)).msb <;> cases w.msb <;>
      (simp only [Bool.false_eq_true, ↓reduceIte]
       rw [show (2 : Int) ^ (8 * 4) = 4294967296 from rfl]
       (try rw [show (↑(2 ^ 64 : Nat) : Int) = 18446744073709551616 from rfl])
       (try rw [show (↑(2 ^ 32 : Nat) : Int) = 4294967296 from rfl]); omega)
  unfold auxRd64
  rw [← auxRd32_take (bs := Int.toBytes 8 w.toInt) (off := 0) (n := 4) (by decide), hlo,
    auxRd32_toBytes4, show 0 + 4 = 4 + 0 from rfl, ← auxRd32_drop,
    ← auxRd32_take (bs := (Int.toBytes 8 w.toInt).drop 4) (off := 0) (n := 4) (by decide),
    hhi, auxRd32_toBytes4]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
      show 32 + (i - 32) = i by omega]

public theorem auxRd64_bytesOf_i64_at :
    ∀ (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length),
      auxRd64 (bytesOf (t := i64) ws) (8 * i) = ws[i]'hi
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | w :: rest, 0, _ => by
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest) 0 = w
    have htk : (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest).take 8 =
        Int.toBytes 8 w.toInt := List.take_left' (Int.toBytes_length 8 w.toInt)
    rw [← auxRd64_take (n := 8) (by omega), htk]; exact auxRd64_toBytes8 w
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

public theorem bytesOf64_length :
    ∀ ws : List (BitVec 64), (bytesOf (t := i64) ws).length = 8 * ws.length
  | [] => rfl
  | w :: ws => by
    change (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) ws).length = _
    rw [List.length_append, Int.toBytes_length, bytesOf64_length ws, List.length_cons]; omega

public theorem bytesOf64_inj {w1 w2 : List (BitVec 64)}
    (h : bytesOf (t := i64) w1 = bytesOf (t := i64) w2) : w1 = w2 := by
  have hlen : w1.length = w2.length := by
    have h1 := congrArg List.length h
    rw [bytesOf64_length, bytesOf64_length] at h1; omega
  apply List.ext_getElem hlen; intro k hk1 hk2
  have hr1 := auxRd64_bytesOf_i64_at w1 k hk1
  have hr2 := auxRd64_bytesOf_i64_at w2 k hk2
  rw [h] at hr1; exact hr1.symm.trans hr2

public theorem bytesOf64_subslice {bs : List UInt8} {baseOff : Nat} {ps : List (BitVec 64)}
    (_hbnd : baseOff + 8 * ps.length ≤ bs.length)
    (hbs : bytesOf (t := i64) ps = (bs.drop baseOff).take (8 * ps.length))
    (lo cnt : Nat) (hle : lo + cnt ≤ ps.length) :
    let sub := (ps.drop lo).take cnt
    sub.length = cnt ∧
    bytesOf (t := i64) sub = (bs.drop (baseOff + 8 * lo)).take (8 * cnt) := by
  intro sub
  have hsubLen : sub.length = cnt := by simp [sub]; omega
  refine ⟨hsubLen, ?_⟩
  have hsplit1 : ps = ps.take lo ++ sub ++ ps.drop (lo + cnt) := by
    have h1 := (List.take_append_drop lo ps).symm
    have h2 := (List.take_append_drop cnt (ps.drop lo)).symm
    rw [List.drop_drop] at h2
    rw [List.append_assoc]; exact h1.trans (congrArg (ps.take lo ++ ·) h2)
  have hboApp : ∀ a b : List (BitVec 64),
      bytesOf (t := i64) (a ++ b) = bytesOf (t := i64) a ++ bytesOf (t := i64) b := by
    intro a b; induction a with
    | nil => rfl
    | cons x xs ih =>
      change Int.toBytes 8 x.toInt ++ bytesOf (t := i64) (xs ++ b) =
        (Int.toBytes 8 x.toInt ++ bytesOf (t := i64) xs) ++ bytesOf (t := i64) b
      rw [ih, List.append_assoc]
  have h1 : ((bytesOf (t := i64) ps).drop (8 * lo)).take (8 * cnt) = bytesOf (t := i64) sub := by
    conv => lhs; rw [hsplit1, hboApp, hboApp]
    have hpreL : (bytesOf (t := i64) (ps.take lo)).length = 8 * lo := by
      rw [bytesOf64_length]; simp [Nat.min_eq_left (by omega : lo ≤ ps.length)]
    have hsubBL : (bytesOf (t := i64) sub).length = 8 * cnt := by
      rw [bytesOf64_length, hsubLen]
    rw [List.append_assoc, List.drop_left' hpreL, List.take_left' hsubBL]
  rw [hbs] at h1; rw [← h1]
  rw [List.drop_take, List.drop_drop, List.take_take,
    Nat.min_eq_left (by omega : 8 * cnt ≤ 8 * ps.length - 8 * lo)]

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

public theorem dagMem_to_cpcBufs {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) :
    (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
  unfold cpcBufs; simp only [↓reduceIte]; exact sep_cast hm (by ac_rfl)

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
  have hmReg : (region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) m := by
    framecalc using hm
  obtain ⟨stk0, hlen, hmCarved⟩ := region_carve_array32_frame hcnt hrem hmReg
  refine ⟨stk0, hlen, ?_⟩; unfold cpcWorkRestFrame; framecalc using hmCarved

public theorem cpcWork_restore_scratch32 {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {remScr cnt : Nat} {ws : CpcWork}
    {F : Mem 64 → Prop} {stk : List (BitVec 32)} {m : Mem 64}
    (hcnt : 4 * cnt ≤ remScr) (hrem : remScr ≤ 2 ^ 64) (hlen : stk.length = cnt)
    (hm : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk ⋆
      cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr cnt ws F) m) :
    (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m := by
  have hm1 : (region (workPtr + BitVec.ofNat 64 wl.scratchOff) (4 * cnt) ⋆
      cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr cnt ws F) m :=
    sep_mono (fun _ h => array_i32_to_region_len hlen (by omega) h) hm
  unfold cpcWorkRestFrame at hm1
  have hmM : ((region (workPtr + BitVec.ofNat 64 wl.scratchOff) (4 * cnt) ⋆
      region (workPtr + BitVec.ofNat 64 wl.scratchOff + BitVec.ofNat 64 (4 * cnt))
        (remScr - 4 * cnt)) ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) m :=
    sep_cast hm1 (by ac_rfl)
  rw [region_merge_of_sum rfl (by omega : 4 * cnt + (remScr - 4 * cnt) = remScr) hrem] at hmM
  rw [cpcWork_at_eq]; exact sep_cast hmM (by ac_rfl)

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
  have hspSw := region_split_eq (a := scrBase) (n1 := swLen) (n2 := remScr - swLen)
    (n := remScr) (by omega) (by dsimp [scrBase] at *; omega)
  let Rrest := region (scrBase + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆
    bytes workPtr ws.state.toBytes ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark
  have hmRegSw : (region scrBase swLen ⋆ (Rrest ⋆ R)) m := by
    have h1 := hm; rw [cpcWork_at_eq, hspSw] at h1
    dsimp only [scrBase, Rrest]; framecalc using h1
  obtain ⟨wb, hwbL, hmWb0⟩ := region_to_byteArr_frame (by dsimp [scrBase] at *; omega) hmRegSw
  have hmWb := byteArr_to_bytes_frame (by dsimp [scrBase] at *; omega) hmWb0
  refine ⟨wb, Rrest, hwbL, sep_cast hmWb (by ac_rfl), fun {R'} wb' m' hwb'L hm' => ?_⟩
  have hm'' : (bytes scrBase wb' ⋆ (Rrest ⋆ R')) m' := sep_cast hm' (by ac_rfl)
  have hreg := byteArr_to_region_frame (by rw [hwb'L]; dsimp [scrBase] at *; omega)
    (bytes_to_byteArr_frame (by rw [hwb'L]; dsimp [scrBase] at *; omega) hm'')
  rw [hwb'L] at hreg
  have h1 : ((region scrBase swLen ⋆ region (scrBase + BitVec.ofNat 64 swLen) (remScr - swLen)) ⋆
      (bytes workPtr ws.state.toBytes ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark) ⋆ R') m' :=
    sep_cast hreg (by dsimp only [Rrest]; ac_rfl)
  rw [← hspSw] at h1
  rw [cpcWork_at_eq]; exact sep_cast h1 (by dsimp only [scrBase]; ac_rfl)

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
  have hinv := rawDagCtx_inv hctx
  have htotNodesEq : p.header.nNodes.toNat + c.header.nNodesX.toNat =
      p.nodes.size + c.nodesX.size := by
    rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hnNodesLtNone : p.nodes.size + c.nodesX.size < noneId.toNat := by
    have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
    rw [← htotNodesEq, hinv.2.2.1, hinv.2.2.2.1]; exact hdagC.2.2.2.2
  have hwp := workLayout_props p.header.nNodes.toNat c.header
    (by rw [htotNodesEq]; exact Nat.lt_trans hnNodesLtNone (by decide))
  dsimp only at hwp
  have hscrLeWork : wl.scratchOff ≤ workLen.toNat :=
    Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hwlLt := workLen.isLt
  have hscrLt64 : wl.scratchOff < 2 ^ 64 := by omega
  have hremVal : (workLen - BitVec.ofNat 64 wl.scratchOff).toNat =
      workLen.toNat - wl.scratchOff := by
    rw [bv64_sub_toNat (by rw [bv64_ofNat_toNat_of_lt hscrLt64]; exact hscrLeWork),
      bv64_ofNat_toNat_of_lt hscrLt64]
  refine ⟨hnNodesLtNone, by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl,
    by rw [hstEq]; rfl, by rw [hstEq]; rfl, ?_, hremVal, by omega, ?_, ?_⟩
  · rw [hstEq]; dsimp only [mkExpectedCpcState]
    rw [BitVec.toNat_ofNat, htotNodesEq, Nat.mod_eq_of_lt (Nat.lt_trans hnNodesLtNone (by decide))]
  · change ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> 2#64).toNat = _
    rw [BitVec.ushiftRight_eq', show (2#64 : BitVec 64).toNat = 2 from rfl,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hremVal]
  · change ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> 3#64).toNat = _
    rw [BitVec.ushiftRight_eq', show (3#64 : BitVec 64).toNat = 3 from rfl,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hremVal]

public theorem cpc_rawDagCtx_node_lookup {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} (hnid : nid < p.nodes.size + c.nodesX.size) :
    nid < rawNodeBound true in0 cert ∧ nid < (⟨p, c⟩ : DagView).nNodes ∧
    ∃ nr : NodeRec, (⟨p, c⟩ : DagView).nodeRec? nid = some nr := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _⟩
  refine ⟨by unfold rawNodeBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr, ← hnP, ← hnC]
             exact hnid, hnid, ?_⟩
  unfold DagView.nodeRec?
  by_cases hlt : nid < p.nodes.size
  · exact ⟨p.nodes[nid], by simp [hlt]⟩
  · have hltX : nid - p.nodes.size < c.nodesX.size := by omega
    exact ⟨c.nodesX[nid - p.nodes.size], by simp [hlt, hltX]⟩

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

public theorem cpc_poolForNode_u32_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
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
      decide_eq_false (by omega)
    have hidxP : idx < p.pool.size := by simpa [DagView.poolForNode, hlt] using hidx
    rcases prob_pool_eq_u32AtBytes hsp hidxP with ⟨hmod4, hbnd, helem⟩
    dsimp only; rw [hdec]
    simp only [Bool.false_eq_true, ↓reduceIte, rawLocalPoolBase, ← hpHdr]
    refine ⟨by congr 1; congr 1; omega, hdag.2.1, by omega, ?_⟩
    have hgetEq : ((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx = p.pool[idx]'hidxP := by
      simp [DagView.poolForNode, hlt]
    rw [hgetEq, helem]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']
  · have hdec : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = true :=
      decide_eq_true (by omega)
    have hidxC : idx < c.poolX.size := by simpa [DagView.poolForNode, hlt] using hidx
    rcases cert_poolX_eq_u32AtBytes hdc hidxC with ⟨hmod4, hbnd, helem⟩
    dsimp only; rw [hdec]
    simp only [↓reduceIte, rawLocalPoolBase, ← hcHdr]
    refine ⟨by congr 1; congr 1; omega, hcertB.2.1, by omega, ?_⟩
    have hgetEq : ((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx = c.poolX[idx]'hidxC := by
      simp [DagView.poolForNode, hlt]
    rw [hgetEq, helem]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']

public theorem cpc_litsForNode_u64_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid idx : Nat} (hidx : idx < ((⟨p, c⟩ : DagView).litsForNode nid).size) :
    let isC := decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)
    let base := if isC then certPtr else in0Ptr
    let bs := if isC then cert else in0
    let litOff := if isC then c.header.layout.litXOff else p.header.layout.litOff
    base.toNat + bs.length < 2 ^ 64 ∧
    litOff + 8 * (idx + 1) ≤ bs.length ∧
    (((⟨p, c⟩ : DagView).litsForNode nid)[idx]'hidx) =
      UInt64.ofBitVec (u64AtByteOff bs litOff idx) := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, _, _, _, hnP, _⟩
  rcases hctx with ⟨hdag, hsp, hdc, _, _, _⟩
  have hcertB := hdag.2.2; simp only [↓reduceIte] at hcertB
  have hnnEq : (probHdrAt in0).toWire.nNodes.toNat = p.nodes.size := by rw [← hpHdr, hnP]
  by_cases hlt : nid < p.nodes.size
  · have hdec : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = false :=
      decide_eq_false (by omega)
    have hidxP : idx < p.lits.size := by simpa [DagView.litsForNode, hlt] using hidx
    rcases prob_lit_eq_u64AtByteOff hsp hidxP with ⟨hbnd, helem⟩
    dsimp only; rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hdag.2.1, hbnd, ?_⟩
    have hgetEq : ((⟨p, c⟩ : DagView).litsForNode nid)[idx]'hidx = p.lits[idx]'hidxP := by
      simp [DagView.litsForNode, hlt]
    rw [hgetEq, helem]
  · have hdec : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = true :=
      decide_eq_true (by omega)
    have hidxC : idx < c.litsX.size := by simpa [DagView.litsForNode, hlt] using hidx
    rcases cert_litX_eq_u64AtByteOff hdc hidxC with ⟨hbnd, helem⟩
    dsimp only; rw [hdec]; simp only [↓reduceIte]
    refine ⟨hcertB.2.1, hbnd, ?_⟩
    have hgetEq : ((⟨p, c⟩ : DagView).litsForNode nid)[idx]'hidx = c.litsX[idx]'hidxC := by
      simp [DagView.litsForNode, hlt]
    rw [hgetEq, helem]

public theorem cpc_or_node_inline2_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {cur : BitVec 32} {P : Nat → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hcur : cur.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hop : ((rawNodeRec in0 cert cur.toNat).op_ar &&& 0xFFFF#32) = 10#32)
    (har : ((rawNodeRec in0 cert cur.toNat).op_ar >>> 16) = 2#32) :
    let d : DagView := ⟨p, c⟩
    let nr := rawNodeRec in0 cert cur.toNat
    nr.a0.toNat < d.nNodes ∧ nr.a1.toNat < d.nNodes ∧
    (P nr.a0.toNat → DagOrHasDisjunct d P cur.toNat) ∧
    (DagOrHasDisjunct d P nr.a1.toNat → DagOrHasDisjunct d P cur.toNat) := by
  dsimp only
  rcases cpc_rawDagCtx_node_lookup hctx hcur with ⟨_, _, wnr, hwnr⟩
  rcases nodeRec_bounds_of_rawDagCtx hctx hcur hwnr with
    ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, hIn2, _⟩
  have hwnrOp : wnr.op = NodeOp.or.toUInt16 := cpc_u16_eq_of_bv32 (by rw [← hopEq, hop]; rfl)
  have hwnrAr : wnr.ar = .inline2 := cpc_arity_eq_of_bv32 (by rw [← harEq, har]; rfl)
  rcases hIn2 hwnrAr with ⟨hbad, _⟩ | ⟨_, ha0Lt, ha1Lt⟩
  · rw [hwnrOp] at hbad; cases hbad
  rw [show (rawNodeRec in0 cert cur.toNat).a0.toNat = wnr.a0.toNat by
        rw [ha0Eq, UInt32.toNat_toBitVec],
      show (rawNodeRec in0 cert cur.toNat).a1.toNat = wnr.a1.toNat by
        rw [ha1Eq, UInt32.toNat_toBitVec]]
  exact ⟨Nat.lt_trans ha0Lt hcur, Nat.lt_trans ha1Lt hcur,
    fun hP => .inline2Left hcur hwnr hwnrOp hwnrAr (Nat.lt_trans ha0Lt hcur) hP,
    fun hT => .inline2Right hcur hwnr hwnrOp hwnrAr hT⟩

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
  have hinv := rawDagCtx_inv hctx
  have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨hcf, hcertFit, _, _, htotNLt⟩
  have htotEq : p.header.nNodes.toNat + c.header.nNodesX.toNat = (⟨p, c⟩ : DagView).nNodes := by
    dsimp [DagView.nNodes]; rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have htotN32 : (⟨p, c⟩ : DagView).nNodes < 2 ^ 32 := by
    rw [← hinv.2.2.1, ← hinv.2.2.2.1, htotEq] at htotNLt
    exact Nat.lt_trans htotNLt (by decide)
  have hnbEq : rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes := by
    unfold rawNodeBound; simp only [↓reduceIte, ← hinv.2.2.1, ← hinv.2.2.2.1]; exact htotEq
  have haNodesSz : allNodes.size = (⟨p, c⟩ : DagView).nNodes :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hauxFit := (cert_aux_eq_drop_take hctx.2.2.1).2.1
  have hchAux : (certHdrAt cert).aux_bytes.toNat = c.header.auxBytes.toNat := by
    have : (certHdrAt cert).toWire.auxBytes.toNat = (certHdrAt cert).aux_bytes.toNat := rfl
    rw [← this, ← hinv.2.2.2.1]
  have hws := cpc_workScratch_setup hctx hwlLe hstEq; dsimp only at hws
  have hwp := workLayout_props p.header.nNodes.toNat c.header (by rw [htotEq]; exact htotN32)
  have hstepLeFact : stepIdx ≤ ws.fact.length := by
    rw [hfactLen]; exact Nat.le_trans (Nat.le_of_lt hstepLt) hwp.2.2.2.2.1
  have hstepLtA : stepIdx < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLt
  have hsEq : c.steps[stepIdx]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEnc' := hposEnc; rw [hdrop] at hposEnc'
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEnc' with
    ⟨_, _, hsPremSz, hsArgSz, hstepMod4, hstepBnd, hnextLe, hhdrMatch, hpremAt, hargAt, _⟩
  exact ⟨hcf, hcertFit, htotN32, hnbEq, haNodesSz, hauxFit, hchAux,
    hws.2.1, hws.2.2.1, hws.2.2.2.1, hws.2.2.2.2.1, hws.2.2.2.2.2.1, hws.2.2.2.2.2.2.1,
    hstepLeFact, hstepMod4, by omega, by omega, hhdrMatch, hsPremSz, hsArgSz, hpremAt, hargAt⟩

/-! ## 4. `rawResolvePrems?` & Step-Argument Resolution Lemmas -/

/-- General membership inversion for `rawResolvePrems? stepIdx facts prems = some tids`. -/
public theorem rawResolvePrems?_forall_of_some {stepIdx : Nat} {facts : Array (Option TermId)} :
    ∀ {prems : List FactId} {tids : List TermId},
      rawResolvePrems? stepIdx facts prems = some tids →
      tids.length = prems.length ∧
      ∀ t ∈ tids, ∃ pf ∈ prems, pf.toNat < stepIdx ∧ facts[pf.toNat]? = some (some t)
  | [], tids, h => by
    simp only [rawResolvePrems?, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ hm => nomatch hm⟩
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
      refine ⟨hpfLt, hltS, ?_, by rw [← hres, hgdEq]⟩
      have hb := hfbnd _ hltS hnone; rwa [hgdEq] at hb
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
    · simp only [hqLt, ↓reduceIte] at hres
      have hqF : q.toNat < fw.length := Nat.lt_of_lt_of_le hqLt hstepLe
      rw [decodeRawFacts_getElem? fw stepIdx q.toNat hqLt] at hres
      have hgd : fw.getD q.toNat 0xFFFFFFFF#32 = fw[q.toNat]'hqF := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqF, Option.getD_some]
      rw [hgd] at hres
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
    (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load i32 a k) m := by
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi) ?_ hk
  rw [ha]; exact loadVal_array (t := i32) (by decide) hi hm

public theorem wp_store_array32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {i : Nat}
    {v : Arg Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (4 * i)) (hi : i < xs.length)
    (hcont : ∀ m', (array (t := i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := by
  rcases store_array (t := i32) v.val (by decide) hi hm with ⟨hok, hst⟩
  exact ⟨by rwa [ha], hcont _ (by rwa [ha])⟩

public theorem wp_load_array64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {i : Nat}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array (t := i64) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load i64 a k) m := by
  refine FC.C0Stepper.wp_load_of Γ Q X i64 a k m (xs[i]'hi) ?_ hk
  rw [ha]; exact loadVal_array (t := i64) (by decide) hi hm

public theorem wp_store_array64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {i : Nat}
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array (t := i64) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hcont : ∀ m', (array (t := i64) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := by
  rcases store_array (t := i64) v.val (by decide) hi hm with ⟨hok, hst⟩
  exact ⟨by rwa [ha], hcont _ (by rwa [ha])⟩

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

public theorem wp_ld_nr_sid {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (ha : a.val = addr + 12#64)
    (hk : wp Γ Q X (k nr.sort_id) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 12 rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_sort_id hk

public theorem wp_call_rd_u32_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {base : BitVec 64} {bs : List UInt8} (wordOff : Nat) {R : Mem 64 → Prop}
    {aBase aIdx : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (hsub : aBase.val = base + BitVec.ofNat 64 (4 * wordOff))
    (hfit : base.toNat + bs.length < 2 ^ 64) (hbnd : 4 * (wordOff + aIdx.val.toNat) + 4 ≤ bs.length)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes bs (wordOff + aIdx.val.toNat)), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_rd_u32" (aBase, aIdx, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]
  exact hRd32 _ m _ X ⟨base, bs, wordOff, R, hsub, hfit, hbnd, hm, hk⟩

public theorem wp_call_aux_rd32_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {base : BitVec 64} {bs : List UInt8} (baseByte : Nat) {R : Mem 64 → Prop}
    {aBase aOff : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (hsub : aBase.val = base + BitVec.ofNat 64 baseByte)
    (hfit : base.toNat + bs.length < 2 ^ 64) (hbnd : baseByte + aOff.val.toNat + 4 ≤ bs.length)
    (hk : wp Γ Q X (k (auxRd32 bs (baseByte + aOff.val.toNat), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_aux_rd32" (aBase, aOff, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]
  exact hAux32 _ m _ X ⟨base, bs, baseByte, R, hsub, hfit, hbnd, hm, hk⟩

public theorem wp_call_aux_rd64_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    {base : BitVec 64} {bs : List UInt8} (baseByte : Nat) {R : Mem 64 → Prop}
    {aBase aOff : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (hsub : aBase.val = base + BitVec.ofNat 64 baseByte)
    (hfit : base.toNat + bs.length < 2 ^ 64) (hbnd : baseByte + aOff.val.toNat + 8 ≤ bs.length)
    (hk : wp Γ Q X (k (auxRd64 bs (baseByte + aOff.val.toNat), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_aux_rd64" (aBase, aOff, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]
  exact hAux64 _ m _ X ⟨base, bs, baseByte, R, hsub, hfit, hbnd, hm, hk⟩

public theorem wp_call_cert_aux_off_ctx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
    {aCert : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes certPtr cert ⋆ R) m) (haCert : aCert.val = certPtr)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 c.header.layout.auxOff, ())) m) :
    wp Γ Q X (.call (as := [i64]) "cpc_cert_aux_off" (aCert, ()) k) m := by
  have hinv := rawDagCtx_inv hctx
  have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  apply wp_call_of_spec; dsimp only [vals]; rw [haCert]; apply hAuxOff
  refine ⟨cert, R, hdagC.1, hdagC.2.1, hm, ?_⟩; rwa [← hinv.2.2.2.1]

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
  have hpoolMem : ∃ Rp,
      (bytes (if decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) then certPtr else in0Ptr)
        (if decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) then cert else in0) ⋆ Rp) m := by
    cases decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)
    · exact ⟨bytes certPtr cert ⋆ R, by
        simp only [Bool.false_eq_true, ↓reduceIte]; exact sep_cast hm (by ac_rfl)⟩
    · exact ⟨bytes in0Ptr in0 ⋆ R, by simp only [↓reduceIte]; exact sep_cast hm (by ac_rfl)⟩
  rcases hpoolMem with ⟨Rp, hmPool⟩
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
  have hinv := rawDagCtx_inv hctx
  have hnidAll : nid < allNodes.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hnid
  rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 nid hnidAll with ⟨hsidBnd, _, hspMatch⟩
  rcases cpc_rawDagCtx_node_lookup hctx hnid with ⟨hnb, _, _, _⟩
  have hmBufs := dagMem_to_cpcBufs hm
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hSpack
  refine ⟨true, in0, cert, R, hctx.1, by rwa [haNid], by rwa [haNid], hmBufs, ?_⟩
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
          Classical.byContradiction fun hne => hopNe (bne_iff_ne.mpr hne)
        by_cases har2 : (nr.ar == .inline2) = true
        · simp only [har2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          have har2' : nr.ar = .inline2 := by
            cases hca : nr.ar <;> first | rfl | (rw [hca] at har2; cases har2)
          rcases hnb.2.2.2.2.2.2.2.2.2.2.2.2.1 har2' with ⟨hT, _⟩ | ⟨_, h0, h1⟩
          · exact False.elim (hnotDtT (hopW ▸ hT))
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
            · omega
            · have hp0 : nr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode nid).size := by omega
              have hp1 : nr.a0.toNat + 1 < ((⟨p, c⟩ : DagView).poolForNode nid).size := by omega
              rw [Array.getElem?_eq_getElem hp0, Array.getElem?_eq_getElem hp1] at hb
              simp only [Option.some.injEq, Prod.mk.injEq] at hb; rcases hb with ⟨rfl, rfl⟩
              exact ⟨Nat.lt_trans (hchild 0 (by omega) hp0) hnid,
                     Nat.lt_trans (hchild 1 (by omega) hp1) hnid⟩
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
  have hsubLen :
      (sliceBytes cert (c.header.layout.auxOff + offBv.toNat) lenBv.toNat).length =
      lenBv.toNat := by
    unfold sliceBytes; simp [List.length_take, List.length_drop]; omega
  have hauxSubEq : sliceBytes c.aux offBv.toNat lenBv.toNat =
      sliceBytes cert (c.header.layout.auxOff + offBv.toNat) lenBv.toNat := by
    unfold sliceBytes
    rw [← hauxSlice, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega : lenBv.toNat ≤ c.header.auxBytes.toNat - offBv.toNat)]
  exact ⟨hoffLe, hlenLe, by omega, hcertEnd, hptrEq, hsubLen, hauxSubEq,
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
  have hb1L : (sliceBytes cert (auxOff + o1) l1).length = l1 := by
    unfold sliceBytes; simp [List.length_take, List.length_drop]; omega
  have hb2L : (sliceBytes cert (auxOff + o2) l2).length = l2 := by
    unfold sliceBytes; simp [List.length_take, List.length_drop]; omega
  have hdisjOff : l2 = 0 ∨ (auxOff + o1) + l1 ≤ auxOff + o2 ∨
      (auxOff + o2) + l2 ≤ auxOff + o1 := by
    rcases hdisj with h0 | h12 | h21
    · exact Or.inl h0
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  obtain ⟨Fcert, hsplitCert⟩ := cpc_bytes_split_two_opt certPtr cert
    (auxOff + o1) l1 (auxOff + o2) l2 he1 he2 hdisjOff (by omega)
  rw [← hp1, ← hp2] at hsplitCert
  have hmSplit : (CpcWork.At workPtr wl remScr ws ⋆
      (bytes p1 (sliceBytes cert (auxOff + o1) l1) ⋆
       bytes p2 (sliceBytes cert (auxOff + o2) l2) ⋆ Fcert ⋆ bytes in0Ptr in0 ⋆ F)) m := by
    have h1 := hm; rw [hsplitCert] at h1; exact sep_cast h1 (by dsimp only [sliceBytes]; ac_rfl)
  obtain ⟨wb, Rws, hwbL, hmWb, hrestWork⟩ := cpcWork_carve_sub_work_bytes hscrFit hswLe hmSplit
  refine ⟨hb1L, hb2L, wb, Rws ⋆ Fcert ⋆ bytes in0Ptr in0 ⋆ F, hwbL,
    sep_cast hmWb (by ac_rfl), fun wb' m' hwb'L hm' => ?_⟩
  have hmWb' : (bytes (workPtr + BitVec.ofNat 64 wl.scratchOff) wb' ⋆ Rws ⋆
      (bytes p1 (sliceBytes cert (auxOff + o1) l1) ⋆
       bytes p2 (sliceBytes cert (auxOff + o2) l2) ⋆ Fcert ⋆ bytes in0Ptr in0 ⋆ F)) m' :=
    sep_cast hm' (by ac_rfl)
  have hrest := hrestWork wb' m' hwb'L hmWb'
  have h1 : (bytes in0Ptr in0 ⋆
      (bytes p1 ((cert.drop (auxOff + o1)).take l1) ⋆
       bytes p2 ((cert.drop (auxOff + o2)).take l2) ⋆ Fcert) ⋆
      CpcWork.At workPtr wl remScr ws ⋆ F) m' :=
    sep_cast hrest (by dsimp only [sliceBytes]; ac_rfl)
  rwa [← hsplitCert] at h1

/-- Reducible C0 AST pattern for the shared `vmap` `cpc_node_spack` validation loop. -/
public abbrev cpcVmapSpackLoopExpr
    (startArg nVarsArg vmapPtrArg workPtrArg in0PtrArg certPtrArg wantSpArg : Arg Val i64)
    (exitExpr : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]])
    (fun Js =>
      .cons
        (fun p =>
          .let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool (by decide), (Arg.var p.1, nVarsArg, ())⟩
            fun p_1 =>
          .jnz (Arg.var p_1.1)
            (.let_ ⟨OpCode.add i64, (Arg.imm 1, Arg.var p.1, ())⟩ fun p_2 =>
             .let_ ⟨OpCode.shl i64, (Arg.var p_2.1, Arg.imm 2, ())⟩ fun p_3 =>
             .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
               (vmapPtrArg, Arg.var p_3.1, ()) fun p_4 =>
             .let_ ⟨OpCode.add i64, (workPtrArg, Arg.imm 108, ())⟩ fun p_5 =>
             .load i32 (Arg.var p_5.1) fun ld =>
             .let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p_6 =>
             .let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool (by decide),
                 (Arg.var p_4.1, Arg.var p_6.1, ())⟩ fun p_7 =>
             .jnz (Arg.var p_7.1) (.ret (Arg.imm 0, ()))
               (.let_ ⟨OpCode.trunc 64 32, (Arg.var p_4.1, ())⟩ fun p_8 =>
                .call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_spack"
                  (in0PtrArg, certPtrArg, Arg.var p_8.1, ()) fun p_9 =>
                .let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                    (Arg.var p_9.1, wantSpArg, ())⟩ fun p_10 =>
                .jnz (Arg.var p_10.1) (.ret (Arg.imm 0, ()))
                  (.let_ ⟨OpCode.add i64, (Arg.var p.1, Arg.imm 1, ())⟩ fun p =>
                   .jump Js.1 (Arg.var p.1, ()))))
            exitExpr) .nil)
    fun Js => .jump Js.1 (startArg, ())

/-- **Shared `vmap` Sort-Pack Validation Loop Combinator (`cpc_validate_vmap_spack`):**
Verifies the C0 `while (v < n_vars)` loop checking `vtid < st->total_nodes` and
`cpc_node_spack(in0_ptr, cert_ptr, (u32)vtid) == wantSp` starting from `startArg`, establishing
both per-slot bounds/sort and `auxVmapTids` membership validity for `exitExpr`. -/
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
  dsimp only [Arg.val] at hnVarsVal hworkVal hwantSpVal
  have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ Rdag)) m := sep_cast hmDag (by ac_rfl)
  refine wp_loop_inv (ts := [i64])
    (fun (vBv, ()) ml => ml = m ∧ startIdx.toNat ≤ vBv.toNat ∧ vBv.toNat ≤ nVarsBv.toNat ∧
      ∀ k, startIdx.toNat ≤ k → k < vBv.toNat →
        let vt := UInt32.ofNat (auxRd32 (cert.drop vmapBaseOff) (4 * (1 + k))).toNat
        vt.toNat < d.nNodes ∧ SortPred (d.nodeSortExt vt.toNat))
    (fun (vBv, ()) _ => nVarsBv.toNat - vBv.toNat)
    (fun _ hJv0 => by
      c0_hfast_nogrp_nobound; rw [hstartVal]
      exact hJv0 (startIdx, ()) m ⟨rfl, Nat.le_refl _, hstLe, fun _ h1 h2 => by omega⟩)
    (fun _ ⟨vBv, ⟨⟩⟩ ml ⟨hmlEq, hvLo, hvLe, hvOk⟩ ihV => ?_)
  subst ml; dsimp only [Blocks.get_here]; c0_hstraight
  refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
  · have hvLt : vBv.toNat < nVarsBv.toNat := by
      dsimp only [Arg.val] at hvLtB; rw [hnVarsVal] at hvLtB; simpa [BitVec.ult] using hvLtB
    have hvOff := cpc_bv64_shl2_one_add (v := vBv) (by omega)
    c0_hstraight
    refine wp_call_aux_rd32_at hAux32 vmapBaseOff hmCert hvmapVal hcertFit
      (by dsimp only [Arg.val]; rw [hvOff]; omega) ?_
    dsimp only [Arg.val]; rw [hvOff]; c0_hstraight
    refine wp_load_state_u32 108 hmSt (by dsimp only [Arg.val]; rw [hworkVal]; rfl)
      (by decide) st.slice_total_nodes ?_
    c0_hstraight
    refine cpc_wp_jnz_err herr0 fun hvtLtB => ?_
    let vtid64 := auxRd32 cert (vmapBaseOff + 4 * (1 + vBv.toNat))
    have hvtLt : vtid64.toNat < d.nNodes := by
      have h1 := cpc_bv_ule_false (by dsimp only [Arg.val] at hvtLtB; exact hvtLtB)
      rwa [bv32_setWidth64_toNat, hstTotN] at h1
    have hvt32 : (BitVec.setWidth 32 vtid64).toNat = vtid64.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (auxRd32_lt _ _)]
    c0_hstraight
    refine wp_call_spack_ctx hSpack hctx hmDag hin0Val hcertVal hvtLt
      (by dsimp only [Arg.val]; exact hvt32) fun hspMatch => ?_
    c0_hstraight
    refine cpc_wp_jnz_err herr0 fun hvtSpB => ?_
    have hspEq : rawNodeSpack in0 cert vtid64.toNat = wantSp := by
      dsimp only [Arg.val] at hvtSpB; have h1 := bne_eq_false_iff_eq.mp hvtSpB
      rwa [hwantSpVal] at h1
    rw [hspEq] at hspMatch
    have hvtSort : SortPred (d.nodeSortExt vtid64.toNat) := hsortPred vtid64.toNat hvtLt hspMatch
    c0_hfast_nogrp_nobound
    have hv1 : (vBv + 1#64).toNat = vBv.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    refine ihV (vBv + 1#64, ()) m (by dsimp only; rw [hv1]; omega)
      ⟨rfl, by rw [hv1]; omega, by rw [hv1]; omega, fun k hkLo hkHi => ?_⟩
    rw [hv1] at hkHi
    by_cases hlt : k < vBv.toNat
    · exact hvOk k hkLo hlt
    · have hkEq : k = vBv.toNat := by omega
      subst hkEq; dsimp only
      rw [auxRd32_drop, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _)]
      exact ⟨hvtLt, hvtSort⟩
  · have hvGe : nVarsBv.toNat ≤ vBv.toNat := by
      dsimp only [Arg.val] at hvGeB; rw [hnVarsVal] at hvGeB; exact cpc_bv_ult_false hvGeB
    have hvEq : vBv.toNat = nVarsBv.toNat := by omega
    rw [hvEq] at hvOk
    refine hkExit hvOk fun vt hvt => ?_
    unfold auxVmapTids at hvt
    rcases List.mem_map.mp hvt with ⟨k, hk, hvtEq⟩
    rw [List.mem_range] at hk
    rw [← hvtEq, show 1 + startIdx.toNat + k = 1 + (startIdx.toNat + k) by omega]
    exact hvOk (startIdx.toNat + k) (by omega) (by omega)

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
  have hflagVal' := hflagVal; dsimp only [Arg.val] at hflagVal'
  c0_hstraight
  refine wp_jnz_split' (fun his1B => ?_) (fun hisNe1B => by
    c0_hfast_nogrp_nobound; rw [htidVal]
    dsimp [Arg.val] at hisNe1B; rw [hflagVal'] at hisNe1B
    have his0 : (flagBv == 1#32) = false := beq_eq_false_iff_ne.mpr (of_decide_eq_false hisNe1B)
    exact hJhdr (litTid, 13#32, ())
      ⟨hlitLt, NodeOp.eq.toUInt16, rfl, Or.inl rfl, Or.inl ⟨his0, rfl, rfl⟩⟩)
  dsimp [Arg.val] at his1B; rw [hflagVal'] at his1B
  have his1 : (flagBv == 1#32) = true := beq_iff_eq.mpr (of_decide_eq_true his1B)
  refine wp_call_unwrap_not_ctx hUnwrap hctx hmDag hin0Val hcertVal hlitLt
    (by rw [htidVal]) fun r hrNone hrSome => ?_
  refine wp_join_same (ts := [i32, i32]) Pjoin
    (fun _ ⟨q0, q1, ⟨⟩⟩ hP => by
      dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJhdr (q0, q1, ()) hP)
    (fun _ hJ2 => ?_)
  c0_hstraight
  refine wp_jnz_split'
    (fun hneB => by
      c0_hfast_nogrp_nobound
      rcases hrSome (bne_iff_ne.mp (by dsimp [Arg.val] at hneB; exact hneB)) with
        ⟨inner, hun, hinNe, hrEq, hinLt⟩
      rw [hrEq]
      exact hJ2 (inner.toBitVec, 13#32, ())
        ⟨hinLt, NodeOp.eq.toUInt16, rfl, Or.inl rfl,
          Or.inr ⟨his1, Or.inl ⟨inner, hun, hinNe, rfl, rfl⟩⟩⟩)
    (fun heqB => by
      c0_hfast_nogrp_nobound; rw [htidVal]
      have hun0 : subUnwrapNot? d litTid.toNat = none :=
        hrNone (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at heqB; exact heqB))
      exact hJ2 (litTid, 14#32, ())
        ⟨hlitLt, NodeOp.distinct.toUInt16, rfl, Or.inr rfl,
          Or.inr ⟨his1, Or.inr ⟨hun0, rfl, rfl⟩⟩⟩)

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
  have hrawVal' := hrawVal; have hcapVal' := hcapVal
  dsimp only [Arg.val] at hrawVal' hcapVal'
  c0_hstraight
  refine wp_jnz_split'
    (fun hgtB => by
      c0_hfast_nogrp_nobound; rw [hcapVal]
      have hlt : capBv.toNat < rawSw.toNat := by
        dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hgtB
        rw [hrawVal', hcapVal'] at hgtB; simpa [BitVec.ult] using hgtB
      exact hJsw (capBv, ())
        ⟨by omega, Nat.le_refl _, hcapMod8, (Nat.min_eq_right (Nat.le_of_lt hlt)).symm⟩)
    (fun hleB => by
      c0_hfast_nogrp_nobound; rw [hrawVal]
      have hle : rawSw.toNat ≤ capBv.toNat := by
        dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hleB
        rw [hrawVal', hcapVal'] at hleB; exact cpc_bv_ult_false hleB
      exact hJsw (rawSw, ()) ⟨hrawLe, hle, hrawMod8, (Nat.min_eq_left hle).symm⟩)

/-! ## 7. Unified Scoped Tactic & Term Macro Kit (Isolated in `CpcWpKit`) -/

public section

namespace CpcWpKit

/-- Short `CpcNodeRec` 16-byte length proof term (`Sub/Bvp1`, `Sub/BvpPoly`). -/
scoped macro "rlen" : term => `(by rw [CpcNodeRec.toBytes_length]; decide)

/-- Straight-line C0 stepper shorthand (`Sub/Art*`, `Sub/Bvp*`). -/
scoped macro "c0s" : tactic => `(tactic| (try c0_hstraight))
scoped macro "c0f" : tactic => `(tactic| c0_hfast_nobound)
scoped macro "c0fg" : tactic => `(tactic| c0_hfast_nogrp_nobound)

scoped macro "c0_refine" t:term : tactic => `(tactic| (try c0_hstraight) <;> refine $t)
scoped macro "c0_done" t:term : tactic => `(tactic| c0_hfast_nogrp_nobound <;> exact $t)
scoped macro "srefine " e:term : tactic => `(tactic| ((try c0_hstraight); refine $e))
scoped macro "sapply " e:term : tactic => `(tactic| ((try c0_hstraight); apply $e))

scoped macro "c0call " h:ident : tactic =>
  `(tactic| ((try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $h))

/-- Guard-branch splitters discharging the error branch via `c0_hfast_nogrp_nobound`. -/
scoped macro "jzr " e:term:max "," h:ident : tactic =>
  `(tactic| refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $e) fun $h => ?_)

scoped macro "jzr_ " e:term:max : tactic =>
  `(tactic| refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $e) fun _ => ?_)

scoped macro "wjz0 " e:term:max k:term:max : tactic =>
  `(tactic| refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $e) $k)

scoped macro "wjz0f " e:term:max k:term:max : tactic =>
  `(tactic| refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact $e) $k)

scoped macro "c0_guard_f" ret:term "," h:ident : tactic =>
  `(tactic| c0_refine wp_jnz_split' (fun _ => by c0_done $ret) (fun $h => ?_))

scoped macro "c0_guard_t" h:ident "," ret:term : tactic =>
  `(tactic| c0_refine wp_jnz_split' (fun $h => ?_) (fun _ => by c0_done $ret))

scoped macro "c0_jnz_or" hJ:ident "," hB:ident "," body:term : tactic =>
  `(tactic| c0_refine wp_jnz_split' (fun $hB => by c0_done $hJ $body) (fun _ => ?_))

scoped macro "step_guard0" hret0:term "," h:ident : tactic =>
  `(tactic| (try c0_hstraight) <;> refine wp_jnz_split'
    (fun _ => by c0_hfast_nogrp_nobound; exact $hret0) (fun $h => ?_))

scoped macro "guard_ret0" herr:term:max h:ident : tactic =>
  `(tactic| first
    | (c0_hstraight
       refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr) (fun $h => ?_))
    | refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr) (fun $h => ?_))

scoped macro "guard_crp0" herr:term "," h:ident : tactic =>
  `(tactic| (c0_hstraight; refine cpc_wp_jnz_err $herr fun $h => ?_))

scoped macro "guard_cs0" herr:term "," h:ident : tactic =>
  `(tactic| (c0_hstraight; refine cpc_wp_jnz_err $herr fun $h => ?_))

scoped macro "cmpVal " h:ident : tactic =>
  `(tactic| (have h_ := $h; dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at h_
             exact h_))

scoped macro "peel_p_group" P:term "," hJo:ident "," hJn:ident : tactic =>
  `(tactic| refine LeanQbe.T.wp_join_group $P
    (fun _ xs mN hP => by (try dsimp only [Blocks.get]); c0_done $hJo xs mN hP) (fun _ $hJn => ?_))

scoped macro "c0_eq_hyp" : tactic =>
  `(tactic| first | assumption | (symm; assumption))

scoped macro "c0_prune_op" : tactic =>
  `(tactic| all_goals try (exfalso; first | contradiction | bv_omega))

scoped macro "step_opc_range" opc:ident hV:ident lo:num hi:num hnot:ident : tactic =>
  `(tactic| (
      try c0_hstraight
      refine wp_join_same (ts := []) (fun () => ¬ ($lo ≤ ($opc).toNat ∧ ($opc).toNat ≤ $hi))
        (fun _ () $hnot => ?_) (fun _ hJ => by
          c0_hfast_nogrp_nobound
          all_goals first | (apply $hV; bv_omega) | (apply hJ (); bv_omega))))

scoped macro "cpc_chk_op_typing" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    dsimp only [checkOpTypingB]
    simp only [List.isEmpty_nil, List.map_cons, List.map_nil, ↓reduceDIte, ↓reduceIte,
      beq_self_eq_true, Bool.and_self, Bool.and_true, Bool.true_and, $hs,*]))

scoped macro "chk_op_typing" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| cpc_chk_op_typing [$hs,*])

scoped macro "chk_ext_op" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| cpc_chk_op_typing [$hs,*])

/-- Unified 16-byte `CpcNodeRec` field loader (`a0` @ 0, `a1` @ 4, `op_ar` @ 8, `sort_id` @ 12). -/
scoped macro "cpc_step_node_load" nr:term "," hmNode:term : tactic =>
  `(tactic| (try c0_hstraight) <;> first
    | refine wp_load_bytes_zero rfl (by decide) $hmNode rfl
        (by rw [CpcNodeRec.toBytes_length $nr]; decide)
        (by rw [CpcNodeRec.toBytes_length $nr]; decide) (CpcNodeRec.slice_a0 $nr) ?_
    | refine wp_load_bytes_off 4 rfl (by decide) $hmNode
        (by first | rfl | exact congrArg (_ + ·) rfl)
        (by rw [CpcNodeRec.toBytes_length $nr]; decide)
        (by rw [CpcNodeRec.toBytes_length $nr]; decide) (CpcNodeRec.slice_a1 $nr) ?_
    | refine wp_load_bytes_off 8 rfl (by decide) $hmNode
        (by first | rfl | exact congrArg (_ + ·) rfl)
        (by rw [CpcNodeRec.toBytes_length $nr]; decide)
        (by rw [CpcNodeRec.toBytes_length $nr]; decide) (CpcNodeRec.slice_op_ar $nr) ?_
    | refine wp_load_bytes_off 12 rfl (by decide) $hmNode
        (by first | rfl | exact congrArg (_ + ·) rfl)
        (by rw [CpcNodeRec.toBytes_length $nr]; decide)
        (by rw [CpcNodeRec.toBytes_length $nr]; decide) (CpcNodeRec.slice_sort_id $nr) ?_)

scoped macro "step_node_load" nr:term "," hmNode:term : tactic =>
  `(tactic| cpc_step_node_load $nr, $hmNode)
scoped macro "step_load_refine" nr:term "," hm:term "," t:term : tactic =>
  `(tactic| cpc_step_node_load $nr, $hm <;> c0_refine $t)
scoped macro "step_load_guard0" nr:term "," hm:term "," hret0:term "," h:ident : tactic =>
  `(tactic| cpc_step_node_load $nr, $hm <;> step_guard0 $hret0, $h)
scoped macro "cpc_ld16_off" off:num lenThm:ident slThm:ident r:ident hm:ident : tactic =>
  `(tactic| ((try c0_hstraight)
             refine wp_load_bytes_off $off rfl (by decide) $hm rfl
               (by rw [$lenThm $r]; decide) (by rw [$lenThm $r]; decide) ($slThm $r) ?_))
scoped macro "ld_nr_a0" nr:ident hm:ident : tactic =>
  `(tactic| ((try c0_hstraight)
             refine wp_load_bytes_zero rfl (by decide) $hm rfl
               (by rw [CpcNodeRec.toBytes_length $nr]; decide)
               (by rw [CpcNodeRec.toBytes_length $nr]; decide) (CpcNodeRec.slice_a0 $nr) ?_))
scoped macro "ld_nr_a1" nr:ident hm:ident : tactic =>
  `(tactic| cpc_ld16_off 4 CpcNodeRec.toBytes_length CpcNodeRec.slice_a1 $nr $hm)
scoped macro "ld_nr_opar" nr:ident hm:ident : tactic =>
  `(tactic| cpc_ld16_off 8 CpcNodeRec.toBytes_length CpcNodeRec.slice_op_ar $nr $hm)
scoped macro "ld_nr_sid" nr:ident hm:ident : tactic =>
  `(tactic| cpc_ld16_off 12 CpcNodeRec.toBytes_length CpcNodeRec.slice_sort_id $nr $hm)
scoped macro "ld_nr_a0_e" nr:ident hm:ident : tactic => `(tactic| ld_nr_a0 $nr $hm)
scoped macro "ld_nr_a1_e" nr:ident hm:ident : tactic => `(tactic| ld_nr_a1 $nr $hm)
scoped macro "ld_nr_opar_e" nr:ident hm:ident : tactic => `(tactic| ld_nr_opar $nr $hm)
scoped macro "ld_nr_sid_e" nr:ident hm:ident : tactic => `(tactic| ld_nr_sid $nr $hm)

/-- Unified 16-byte `CpcSortRec` & `CpcSymRec` & `CpcStepHdr` field loaders. -/
scoped macro "cpc_step_sort_load" sr:term "," hm:term : tactic =>
  `(tactic| (try c0_hstraight) <;> first
    | refine wp_load_bytes_zero rfl (by decide) $hm rfl
        (by rw [CpcSortRec.toBytes_length $sr]; decide)
        (by rw [CpcSortRec.toBytes_length $sr]; decide) (CpcSortRec.slice_self_id $sr) ?_
    | refine wp_load_bytes_off 4 rfl (by decide) $hm (by first | rfl | exact congrArg (_ + ·) rfl)
        (by rw [CpcSortRec.toBytes_length $sr]; decide)
        (by rw [CpcSortRec.toBytes_length $sr]; decide) (CpcSortRec.slice_kind $sr) ?_
    | refine wp_load_bytes_off 8 rfl (by decide) $hm (by first | rfl | exact congrArg (_ + ·) rfl)
        (by rw [CpcSortRec.toBytes_length $sr]; decide)
        (by rw [CpcSortRec.toBytes_length $sr]; decide) (CpcSortRec.slice_a $sr) ?_
    | refine wp_load_bytes_off 12 rfl (by decide) $hm (by first | rfl | exact congrArg (_ + ·) rfl)
        (by rw [CpcSortRec.toBytes_length $sr]; decide)
        (by rw [CpcSortRec.toBytes_length $sr]; decide) (CpcSortRec.slice_b $sr) ?_)

scoped macro "ld_sr_kind_e" sr:ident hm:ident : tactic =>
  `(tactic| cpc_ld16_off 4 CpcSortRec.toBytes_length CpcSortRec.slice_kind $sr $hm)
scoped macro "ld_sr_a_e" sr:ident hm:ident : tactic =>
  `(tactic| cpc_ld16_off 8 CpcSortRec.toBytes_length CpcSortRec.slice_a $sr $hm)
scoped macro "ld_sr_b_e" sr:ident hm:ident : tactic =>
  `(tactic| cpc_ld16_off 12 CpcSortRec.toBytes_length CpcSortRec.slice_b $sr $hm)

scoped macro "cpc_step_sym_load" yr:term "," hm:term : tactic =>
  `(tactic| (try c0_hstraight) <;> first
    | refine wp_load_bytes_zero rfl (by decide) $hm rfl
        (by rw [CpcSymRec.toBytes_length $yr]; decide)
        (by rw [CpcSymRec.toBytes_length $yr]; decide) (CpcSymRec.slice_self_id $yr) ?_
    | refine wp_load_bytes_off 4 rfl (by decide) $hm (by first | rfl | exact congrArg (_ + ·) rfl)
        (by rw [CpcSymRec.toBytes_length $yr]; decide)
        (by rw [CpcSymRec.toBytes_length $yr]; decide) (CpcSymRec.slice_kind_arity $yr) ?_
    | refine wp_load_bytes_off 8 rfl (by decide) $hm (by first | rfl | exact congrArg (_ + ·) rfl)
        (by rw [CpcSymRec.toBytes_length $yr]; decide)
        (by rw [CpcSymRec.toBytes_length $yr]; decide) (CpcSymRec.slice_ret_sort $yr) ?_
    | refine wp_load_bytes_off 12 rfl (by decide) $hm (by first | rfl | exact congrArg (_ + ·) rfl)
        (by rw [CpcSymRec.toBytes_length $yr]; decide)
        (by rw [CpcSymRec.toBytes_length $yr]; decide) (CpcSymRec.slice_arg_pool_off $yr) ?_)

scoped macro "ld_yr_ka" yr:ident hm:ident : tactic =>
  `(tactic| cpc_ld16_off 4 CpcSymRec.toBytes_length CpcSymRec.slice_kind_arity $yr $hm)
scoped macro "ld_yr_ret" yr:ident hm:ident : tactic =>
  `(tactic| cpc_ld16_off 8 CpcSymRec.toBytes_length CpcSymRec.slice_ret_sort $yr $hm)
scoped macro "ld_yr_off" yr:ident hm:ident : tactic =>
  `(tactic| cpc_ld16_off 12 CpcSymRec.toBytes_length CpcSymRec.slice_arg_pool_off $yr $hm)

scoped macro "cpc_step_step_hdr" sh:ident hm:term : tactic =>
  `(tactic| (try c0_hstraight) <;> first
    | refine wp_load_bytes_zero rfl (by decide) $hm rfl
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide) (CpcStepHdr.slice_opc_flags $sh) ?_
    | refine wp_load_bytes_off 4 rfl (by decide) $hm (by first | rfl | exact congrArg (_ + ·) rfl)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide) (CpcStepHdr.slice_concl $sh) ?_
    | refine wp_load_bytes_off 8 rfl (by decide) $hm (by first | rfl | exact congrArg (_ + ·) rfl)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide) (CpcStepHdr.slice_n_prem $sh) ?_
    | refine wp_load_bytes_off 12 rfl (by decide) $hm (by first | rfl | exact congrArg (_ + ·) rfl)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide) (CpcStepHdr.slice_n_arg $sh) ?_)

scoped macro "step_sh_cc" sh:ident hm:term : tactic => `(tactic| cpc_step_step_hdr $sh $hm)
scoped macro "step_sh_bb" sh:ident hm:term : tactic => `(tactic| cpc_step_step_hdr $sh $hm)

/-- Unified 64-byte `CpcProbHdr` loader covering all 16 `u32` fields (`0..60`). -/
scoped macro "cpc_step_prob_hdr" ph:ident hm:term : tactic =>
  `(tactic| (try c0_hstraight) <;> first
    | refine wp_load_hdr64_u32_0 $hm rfl (CpcProbHdr.toBytes_length $ph)
        (CpcProbHdr.slice_magic $ph) ?_
    | refine wp_load_hdr64_u32 4 $hm (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length $ph)
        (by decide) (CpcProbHdr.slice_version $ph) ?_
    | refine wp_load_hdr64_u32 8 $hm (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length $ph)
        (by decide) (CpcProbHdr.slice_n_sorts $ph) ?_
    | refine wp_load_hdr64_u32 12 $hm (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length $ph)
        (by decide) (CpcProbHdr.slice_n_syms $ph) ?_
    | refine wp_load_hdr64_u32 16 $hm (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length $ph)
        (by decide) (CpcProbHdr.slice_n_nodes $ph) ?_
    | refine wp_load_hdr64_u32 20 $hm (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length $ph)
        (by decide) (CpcProbHdr.slice_n_pool $ph) ?_
    | refine wp_load_hdr64_u32 24 $hm (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length $ph)
        (by decide) (CpcProbHdr.slice_n_lit $ph) ?_
    | refine wp_load_hdr64_u32 28 $hm (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length $ph)
        (by decide) (CpcProbHdr.slice_n_asserts $ph) ?_
    | refine wp_load_hdr64_u32 32 $hm (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length $ph)
        (by decide) (CpcProbHdr.slice_n_lemmas $ph) ?_
    | refine wp_load_hdr64_u32 36 $hm (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length $ph)
        (by decide) (CpcProbHdr.slice_n_dt $ph) ?_
    | refine wp_load_hdr64_u32 40 $hm (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length $ph)
        (by decide) (CpcProbHdr.slice_prob_bytes $ph) ?_
    | refine wp_load_hdr64_u32 44 $hm (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length $ph)
        (by decide) (CpcProbHdr.slice_rom_bytes $ph) ?_
    | refine wp_load_hdr64_u32 48 $hm (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length $ph)
        (by decide) (CpcProbHdr.slice_reserved0 $ph) ?_
    | refine wp_load_hdr64_u32 52 $hm (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length $ph)
        (by decide) (CpcProbHdr.slice_reserved1 $ph) ?_
    | refine wp_load_hdr64_u32 56 $hm (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length $ph)
        (by decide) (CpcProbHdr.slice_reserved2 $ph) ?_
    | refine wp_load_hdr64_u32 60 $hm (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length $ph)
        (by decide) (CpcProbHdr.slice_reserved3 $ph) ?_)

scoped macro "step_ph_cc" ph:ident hm:term : tactic => `(tactic| cpc_step_prob_hdr $ph $hm)
scoped macro "step_ph_bb" ph:ident hm:term : tactic => `(tactic| cpc_step_prob_hdr $ph $hm)
scoped macro "step_ph_ext" ph:ident hm:term : tactic => `(tactic| cpc_step_prob_hdr $ph $hm)
scoped macro "step_prob_hdr6" ph:ident hm:term : tactic => `(tactic| cpc_step_prob_hdr $ph $hm)
scoped macro "step_prob_hdr6_ext" ph:ident hm:term : tactic => `(tactic| cpc_step_prob_hdr $ph $hm)
scoped macro "step_prob_hdr_any" ph:ident hm:term : tactic => `(tactic| cpc_step_prob_hdr $ph $hm)
scoped macro "step_prob_hdr_load" ph:ident hm:term : tactic => `(tactic| cpc_step_prob_hdr $ph $hm)
scoped macro "step_prob_hdr_ext" ph:ident hm:term : tactic => `(tactic| cpc_step_prob_hdr $ph $hm)

scoped macro "ld_ph" off:num sl:ident hm:ident : tactic =>
  `(tactic| ((try c0_hstraight)
             refine wp_load_hdr64_u32 $off $hm (congrArg (_ + ·) rfl)
               (CpcProbHdr.toBytes_length _) (by decide) ($sl _) ?_))

scoped macro "ld_ph_e" off:num sl:ident hm:ident : tactic => `(tactic| ld_ph $off $sl $hm)
scoped macro "ld_ph_nsorts_e" hmPh:ident : tactic =>
  `(tactic| ld_ph 8 CpcProbHdr.slice_n_sorts $hmPh)

/-- Unified 64-byte `CpcCertHdr` loader covering all 16 `u32` fields (`0..60`). -/
scoped macro "cpc_step_cert_hdr" ch:ident hm:term : tactic =>
  `(tactic| (try c0_hstraight) <;> first
    | refine wp_load_hdr64_u32_0 $hm rfl (CpcCertHdr.toBytes_length $ch)
        (CpcCertHdr.slice_magic $ch) ?_
    | refine wp_load_hdr64_u32 4 $hm (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length $ch)
        (by decide) (CpcCertHdr.slice_version $ch) ?_
    | refine wp_load_hdr64_u32 8 $hm (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length $ch)
        (by decide) (CpcCertHdr.slice_n_sorts_x $ch) ?_
    | refine wp_load_hdr64_u32 12 $hm (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length $ch)
        (by decide) (CpcCertHdr.slice_n_syms_x $ch) ?_
    | refine wp_load_hdr64_u32 16 $hm (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length $ch)
        (by decide) (CpcCertHdr.slice_n_nodes_x $ch) ?_
    | refine wp_load_hdr64_u32 20 $hm (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length $ch)
        (by decide) (CpcCertHdr.slice_n_pool_x $ch) ?_
    | refine wp_load_hdr64_u32 24 $hm (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length $ch)
        (by decide) (CpcCertHdr.slice_n_lit_x $ch) ?_
    | refine wp_load_hdr64_u32 28 $hm (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length $ch)
        (by decide) (CpcCertHdr.slice_n_steps $ch) ?_
    | refine wp_load_hdr64_u32 32 $hm (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length $ch)
        (by decide) (CpcCertHdr.slice_step_words $ch) ?_
    | refine wp_load_hdr64_u32 36 $hm (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length $ch)
        (by decide) (CpcCertHdr.slice_max_depth $ch) ?_
    | refine wp_load_hdr64_u32 40 $hm (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length $ch)
        (by decide) (CpcCertHdr.slice_scratch_bytes $ch) ?_
    | refine wp_load_hdr64_u32 44 $hm (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length $ch)
        (by decide) (CpcCertHdr.slice_aux_bytes $ch) ?_
    | refine wp_load_hdr64_u32 48 $hm (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length $ch)
        (by decide) (CpcCertHdr.slice_reserved0 $ch) ?_
    | refine wp_load_hdr64_u32 52 $hm (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length $ch)
        (by decide) (CpcCertHdr.slice_reserved1 $ch) ?_
    | refine wp_load_hdr64_u32 56 $hm (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length $ch)
        (by decide) (CpcCertHdr.slice_reserved2 $ch) ?_
    | refine wp_load_hdr64_u32 60 $hm (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length $ch)
        (by decide) (CpcCertHdr.slice_reserved3 $ch) ?_)

scoped macro "step_ch_cc" ch:ident hm:term : tactic => `(tactic| cpc_step_cert_hdr $ch $hm)
scoped macro "step_ch_bb" ch:ident hm:term : tactic => `(tactic| cpc_step_cert_hdr $ch $hm)
scoped macro "step_ch_ext" ch:ident hm:term : tactic => `(tactic| cpc_step_cert_hdr $ch $hm)
scoped macro "step_cert_hdr5" ch:ident hm:term : tactic => `(tactic| cpc_step_cert_hdr $ch $hm)
scoped macro "step_cert_hdr5_ext" ch:ident hm:term : tactic => `(tactic| cpc_step_cert_hdr $ch $hm)
scoped macro "step_cert_hdr_any" ch:ident hm:term : tactic => `(tactic| cpc_step_cert_hdr $ch $hm)
scoped macro "step_cert_hdr_load" ch:ident hm:term : tactic => `(tactic| cpc_step_cert_hdr $ch $hm)

scoped macro "ld_ch" off:num sl:ident hm:ident : tactic =>
  `(tactic| ((try c0_hstraight)
             refine wp_load_hdr64_u32 $off $hm (congrArg (_ + ·) rfl)
               (CpcCertHdr.toBytes_length _) (by decide) ($sl _) ?_))
scoped macro "ld_ch_e" off:num sl:ident hm:ident : tactic => `(tactic| ld_ch $off $sl $hm)

/-- Unified 128-byte `CpcState` field loader & mutator covering all 21 fields (`0..124`). -/
scoped macro "cpc_step_state_load" hm:term : tactic =>
  `(tactic| (try c0_hstraight) <;> first
    | refine wp_load_state_0 $hm rfl ?_
    | refine wp_load_state_u64 8 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_in0_len _) ?_
    | refine wp_load_state_u64 16 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_cert_ptr _) ?_
    | refine wp_load_state_u64 24 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_cert_len _) ?_
    | refine wp_load_state_u64 32 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_work_ptr _) ?_
    | refine wp_load_state_u64 40 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_work_len _) ?_
    | refine wp_load_state_u64 48 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_fact_off _) ?_
    | refine wp_load_state_u64 56 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_scope_off _) ?_
    | refine wp_load_state_u64 64 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_mark_off _) ?_
    | refine wp_load_state_u64 72 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_scratch_off _) ?_
    | refine wp_load_state_u64 80 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_scratch_top _) ?_
    | refine wp_load_state_u32 88 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_n_sorts _) ?_
    | refine wp_load_state_u32 92 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_n_syms _) ?_
    | refine wp_load_state_u32 96 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_n_nodes _) ?_
    | refine wp_load_state_u32 100 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_total_sorts _) ?_
    | refine wp_load_state_u32 104 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_total_syms _) ?_
    | refine wp_load_state_u32 108 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_total_nodes _) ?_
    | refine wp_load_state_u32 112 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_n_steps _) ?_
    | refine wp_load_state_u32 116 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_max_depth _) ?_
    | refine wp_load_state_u32 120 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_cur_depth _) ?_
    | refine wp_load_state_u32 124 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_mark_epoch _) ?_)

scoped macro "step_st_arr" hm:term : tactic => `(tactic| cpc_step_state_load $hm)
scoped macro "step_st_cc" hm:term : tactic => `(tactic| cpc_step_state_load $hm)
scoped macro "step_st_bb" hm:term : tactic => `(tactic| cpc_step_state_load $hm)

scoped macro "step_state_u64" off:num "," hmSt:ident "," sl:term : tactic =>
  `(tactic| c0_refine wp_load_state_u64 $off $hmSt (congrArg (_ + ·) rfl) (by decide) $sl ?_)

scoped macro "step_state_u32" off:num "," hmSt:ident "," sl:term : tactic =>
  `(tactic| c0_refine wp_load_state_u32 $off $hmSt (congrArg (_ + ·) rfl) (by decide) $sl ?_)

scoped macro "cpc_step_state_store" m:ident hm:ident : tactic =>
  `(tactic| (
    (first
      | refine wp_store_state_0 $hm rfl ?_
      | refine wp_store_state_u64 8 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_in0_len_toBytes _ _) ?_
      | refine wp_store_state_u64 16 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_cert_ptr_toBytes _ _) ?_
      | refine wp_store_state_u64 24 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_cert_len_toBytes _ _) ?_
      | refine wp_store_state_u64 32 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_work_ptr_toBytes _ _) ?_
      | refine wp_store_state_u64 40 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_work_len_toBytes _ _) ?_
      | refine wp_store_state_u64 48 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_fact_off_toBytes _ _) ?_
      | refine wp_store_state_u64 56 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_scope_off_toBytes _ _) ?_
      | refine wp_store_state_u64 64 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_mark_off_toBytes _ _) ?_
      | refine wp_store_state_u64 72 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_scratch_off_toBytes _ _) ?_
      | refine wp_store_state_u64 80 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_scratch_top_toBytes _ _) ?_
      | refine wp_store_state_u32 88 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_n_sorts_toBytes _ _) ?_
      | refine wp_store_state_u32 92 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_n_syms_toBytes _ _) ?_
      | refine wp_store_state_u32 96 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_n_nodes_toBytes _ _) ?_
      | refine wp_store_state_u32 100 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_total_sorts_toBytes _ _) ?_
      | refine wp_store_state_u32 104 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_total_syms_toBytes _ _) ?_
      | refine wp_store_state_u32 108 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_total_nodes_toBytes _ _) ?_
      | refine wp_store_state_u32 112 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_n_steps_toBytes _ _) ?_
      | refine wp_store_state_u32 116 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_max_depth_toBytes _ _) ?_
      | refine wp_store_state_u32 120 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_cur_depth_toBytes _ _) ?_
      | refine wp_store_state_u32 124 $hm (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_mark_epoch_toBytes _ _) ?_)
    clear $hm $m
    intro $m $hm))

scoped macro "step_state_store_1" m:ident hm:ident : tactic =>
  `(tactic| cpc_step_state_store $m $hm)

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

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
