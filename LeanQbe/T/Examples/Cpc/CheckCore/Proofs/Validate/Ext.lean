/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Cert
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtBase
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtDt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtNode
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtBridge
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Mode-Parameterized Pass-1 Validator Entrypoints & 66-Fn `ModuleOk` (`Validate.Ext`)

Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` warnings, `0` `maxHeartbeats`
bumps) WP soundness for the 4 top-level mode-parameterized validator functions:
- `cpc_validate_prob_mode`
- `cpc_validate_cert_core_mode`
- `cpc_validate_cert_mode`
- `cpc_validate_dag_sundance` (`CPC_MODE_SUNDANCE = 7#64`)

and assembles the closed 66-function `ModuleOk cpcValidateExtEnv cpcValidateExtMod`,
`cpcValidateExtUnit : QbeUnit`, `@[interp_realization] cpcValidateExtInterpReal`, and
compile-time `#assert_std3` axiom audits.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32
open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. Compact Header-Load Macros & Offset Helpers -/

private theorem ld_ph_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {a : Arg Val i64} (off : Nat)
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ph.toBytes ⋆ R) m)
    (hs : (ph.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m)
    (ha : a.val = base + BitVec.ofNat 64 off := by rfl) (hb : off + 4 ≤ 64 := by decide) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 off hm ha ph.toBytes_length hb hs hk

private theorem ld_ch_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ch : CpcCertHdr} {R : Mem 64 → Prop} {a : Arg Val i64} (off : Nat)
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hs : (ch.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m)
    (ha : a.val = base + BitVec.ofNat 64 off := by rfl) (hb : off + 4 ≤ 64 := by decide) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 off hm ha ch.toBytes_length hb hs hk

private theorem r_eq_one_ext {r : BitVec 64}
    (hr01 : r = 0#64 ∨ r = 1#64)
    (hf : (Arg.var (t := .bool) ((r == 0#64 : Bool), ()).fst).val = false) : r = 1#64 := by
  rcases hr01 with rfl | rfl
  · dsimp only [Arg.val] at hf; simp at hf
  · rfl

private theorem prob_offs_mode_bv {in0 : List UInt8} (hpf : RawProbFramed in0) :
    let ph := probHdrAt in0
    let lay := ph.toWire.layout
    let poolE : BitVec 64 := 64#64 +
      ((BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 ph.n_syms +
        BitVec.setWidth 64 ph.n_nodes) <<< (4 : Nat))
    let litE : BitVec 64 :=
      ((poolE + (BitVec.setWidth 64 ph.n_pool <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    let assertE : BitVec 64 := litE + (BitVec.setWidth 64 ph.n_lit <<< (3 : Nat))
    let lemmaE : BitVec 64 :=
      ((assertE + (BitVec.setWidth 64 ph.n_asserts <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    64#64 = BitVec.ofNat 64 lay.sortOff ∧
    poolE = BitVec.ofNat 64 lay.poolOff ∧
    assertE = BitVec.ofNat 64 lay.assertOff ∧
    lemmaE = BitVec.ofNat 64 lay.lemmaOff := by
  dsimp only
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  rcases hpb with ⟨hsort, _, _, hpool, _, _, hlit, hass, _, _, hlem, _, _, _, _⟩
  have hS : (probHdrAt in0).toWire.nSorts.toNat < 2 ^ 32 := (probHdrAt in0).n_sorts.isLt
  have hSy : (probHdrAt in0).toWire.nSyms.toNat < 2 ^ 32 := (probHdrAt in0).n_syms.isLt
  have hN : (probHdrAt in0).toWire.nNodes.toNat < 2 ^ 32 := (probHdrAt in0).n_nodes.isLt
  have hP : (probHdrAt in0).toWire.nPool.toNat < 2 ^ 32 := (probHdrAt in0).n_pool.isLt
  have hL : (probHdrAt in0).toWire.nLit.toNat < 2 ^ 32 := (probHdrAt in0).n_lit.isLt
  have hnot7 : (~~~7#64 : BitVec 64) = 0xFFFFFFFFFFFFFFF8#64 := by decide
  have hpoolB : (64#64 : BitVec 64) +
      ((BitVec.setWidth 64 (probHdrAt in0).n_sorts +
        BitVec.setWidth 64 (probHdrAt in0).n_syms +
        BitVec.setWidth 64 (probHdrAt in0).n_nodes) <<< (4 : Nat)) =
      BitVec.ofNat 64 (probHdrAt in0).toWire.layout.poolOff := by
    have h1 := bv64_hdr_off3_eq (probHdrAt in0).n_sorts (probHdrAt in0).n_syms (probHdrAt
      in0).n_nodes
    rw [hpool]; exact h1
  have hpBnd : (probHdrAt in0).toWire.layout.poolOff < 2 ^ 38 := by omega
  have hlitB : (((BitVec.ofNat 64 (probHdrAt in0).toWire.layout.poolOff +
      (BitVec.setWidth 64 (probHdrAt in0).n_pool <<< (2 : Nat))) + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (probHdrAt in0).toWire.layout.litOff := by
    have h1 := bv64_align8_add_shl2 (off := (probHdrAt in0).toWire.layout.poolOff)
      (n := (probHdrAt in0).n_pool) (by omega)
    rw [hlit, hnot7]; exact h1
  have hlBnd : (probHdrAt in0).toWire.layout.litOff < 2 ^ 39 := by
    rw [hlit]; unfold Wire.align8; omega
  have haBnd : (probHdrAt in0).toWire.layout.assertOff < 2 ^ 39 + 2 ^ 36 := by omega
  have hassB : BitVec.ofNat 64 (probHdrAt in0).toWire.layout.litOff +
      (BitVec.setWidth 64 (probHdrAt in0).n_lit <<< (3 : Nat)) =
      BitVec.ofNat 64 (probHdrAt in0).toWire.layout.assertOff := by
    change BitVec.ofNat 64 _ + (BitVec.setWidth 64 (probHdrAt in0).n_lit <<< 3#64) = _
    rw [bv32_sw64_shl3_eq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega),
      hass, bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
  have hlemB : (((BitVec.ofNat 64 (probHdrAt in0).toWire.layout.assertOff +
      (BitVec.setWidth 64 (probHdrAt in0).n_asserts <<< (2 : Nat))) + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (probHdrAt in0).toWire.layout.lemmaOff := by
    have h1 := bv64_align8_add_shl2 (off := (probHdrAt in0).toWire.layout.assertOff)
      (n := (probHdrAt in0).n_asserts) (by omega)
    rw [hlem, hnot7]; exact h1
  rw [hpoolB, hlitB, hassB, hlemB, hsort]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. `cpc_validate_prob_mode` & `cpc_validate_cert_core_mode` WP Proofs -/

public theorem cpc_validate_prob_mode_wp (Γ : Env)
    (hBaseProb : Γ.Has "cpc_validate_prob" cpcValidateProbSpec)
    (hHdrM : Γ.Has "cpc_prob_hdr_ok_mode" cpcProbHdrOkModeSpec)
    (hSortM : Γ.Has "cpc_check_sort_table_mode" cpcCheckSortTableModeSpec)
    (hSymM : Γ.Has "cpc_check_sym_table_mode" cpcCheckSymTableModeSpec)
    (hDt : Γ.Has "cpc_validate_dt" cpcValidateDtSpec)
    (hNodeM : Γ.Has "cpc_check_node_table_mode" cpcCheckNodeTableModeSpec)
    (hBool : Γ.Has "cpc_check_bool_ids" cpcCheckBoolIdsSpec) :
    ∀ xs m Q X, cpcValidateProbModeSpec xs m Q X →
      Func.wp Γ cpc_validate_prob_mode_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, mode, ⟨⟩⟩ m Q X ⟨in0, R, hin0Len, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  unfold Func.wp cpc_validate_prob_mode_body
  c0_hstraight
  refine wp_jnz_split' (fun hm0B => ?_) (fun hmNe0B => ?_)
  · have hm0 : mode = 0#64 :=
      of_decide_eq_true (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hm0B; exact hm0B)
    subst hm0
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBaseProb
    refine ⟨in0, R, hin0Len, hm, fun r m' hr01 hm' h1 => ?_⟩
    c0_hfast_nogrp_nobound
    exact hQ r m' hr01 hm' fun hEq1 => by
      rcases h1 hEq1 with ⟨hin0Fit, hvProb, _⟩
      have hvm : RawProbValidMode 0#64 in0 := by unfold RawProbValidMode; simpa using hvProb
      rcases probValidMode_bridge hvm with ⟨p, rom, hsp, hnoRom, hdtWf, hvt⟩
      exact ⟨hin0Fit, hvm, p, rom, hsp, hnoRom, hdtWf, hvt⟩
  · have hmodeNe0 : mode ≠ 0#64 :=
      of_decide_eq_false (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hmNe0B; exact hmNe0B)
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hHdrM
    refine ⟨in0, R, hin0Len, hm, fun rH hrH01 hrHOk => ?_⟩; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrH1 => ?_)
    rcases hrHOk (r_eq_one_ext hrH01 hrH1) with ⟨hin0Fit, hpfm⟩
    clear hrH01 hrHOk hrH1
    have hpf := hpfm.1
    have hmPh := bytes_focus_probHdr hpf.1 (by omega) hm
    have hpb := probLayout_bounds hpf; dsimp only at hpb
    rcases prob_offs_mode_bv hpf with ⟨hsortB, hpoolB, hassB, hlemB⟩
    have hdagF : RawDagFramed false in0Ptr in0 in0Ptr [] :=
      ⟨hpf, hin0Fit, by simp only [Bool.false_eq_true, ↓reduceIte]; trivial⟩
    have hdagFm : RawDagFramedMode mode false in0Ptr in0 in0Ptr [] := ⟨hdagF, hpfm.2⟩
    have hpfCopy := hpf; unfold RawProbFramed at hpfCopy
    generalize hphEq : probHdrAt in0 = ph at hmPh hpb hsortB hpoolB hassB hlemB hpfCopy
    rcases hpb with ⟨hsort, _, _, hpool, _, _, _, hass, hass4, _, hlem, hlem4, _, _, htotLe⟩
    rcases hpfCopy with ⟨_, _, _, hnSMax, _, hnNMax, _, _, _, _, _⟩
    have hnSEq : ph.n_sorts.toNat = ph.toWire.nSorts.toNat := rfl
    have hnNEq : ph.n_nodes.toNat = ph.toWire.nNodes.toNat := rfl
    have hnAEq : ph.n_asserts.toNat = ph.toWire.nAsserts.toNat := rfl
    have hnLEq : ph.n_lemmas.toNat = ph.toWire.nLemmas.toNat := rfl
    -- 1. `cpc_check_sort_table_mode`
    repeat (
      (try c0_hstraight)
      (first
        | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_
        | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
        | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_
        | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_ | refine ld_ph_off 24 hmPh ph.slice_n_lit ?_
        | refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_
        | refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_))
    try c0_hstraight; dsimp only [Val, i64, i32]
    (try simp only [show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl])
    (try simp only [show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl])
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortM
    refine ⟨in0Ptr, in0, ph.toWire.layout.sortOff, R, by rw [hsortB], hin0Fit, by omega,
      by change 0 + ph.n_sorts.toNat < _; rw [Nat.zero_add, hnSEq]; exact hnSMax,
      hm, fun rS hrS01 hrSOk => ?_⟩; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrS1 => ?_)
    have hSortOk : RawSortTableOkMode mode in0 (probHdrAt in0).toWire.layout.sortOff
        (probHdrAt in0).toWire.nSorts.toNat 0 := by
      rw [hphEq, ← hnSEq]; exact hrSOk (r_eq_one_ext hrS01 hrS1)
    clear hrS01 hrSOk hrS1
    -- 2. `cpc_check_sym_table_mode`
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSymM
    refine ⟨in0, [], R, hdagFm, by simpa [cpcBufs] using hm, fun rSy hrSy01 hrSyOk => ?_⟩
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrSy1 => ?_)
    have hSymOk : RawSymTableOkMode mode in0 (probHdrAt in0).toWire.layout.symOff
        (probHdrAt in0).toWire.nSyms.toNat 0 (probHdrAt in0).toWire.nSorts.toNat
        ((probHdrAt in0).toWire.layout.poolOff / 4) (probHdrAt in0).toWire.nPool.toNat := by
      simpa using hrSyOk (r_eq_one_ext hrSy01 hrSy1)
    clear hrSy01 hrSyOk hrSy1
    -- 3. `if ((mode_flags & 2) != 0) cpc_validate_dt(in0_ptr)`
    c0_hstraight
    refine wp_join0_same (modeAllowDtQuant mode = true → RawDtTableOk in0)
      (fun _ hDtOk => ?_)
      (fun _ hJDt => by
        refine wp_jnz_split' (fun hdtB => ?_) (fun hnoDtB => by
          have h0 : (mode &&& 2#64) = 0#64 :=
            bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hnoDtB; exact hnoDtB)
          c0_hfast_nogrp_nobound
          exact hJDt (fun h => by
            unfold modeAllowDtQuant at h; rw [h0] at h; exact absurd h (by decide)))
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDt
        refine ⟨mode, in0, R, hpfm, hin0Fit, hSortOk, hSymOk, hm, fun rD hrD01 hrDOk => ?_⟩
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrD1 => by
          have hd := hrDOk (r_eq_one_ext hrD01 hrD1)
          c0_hfast_nogrp_nobound; exact hJDt (fun _ => hd)))
    -- 4. `cpc_check_node_table_mode`
    repeat (
      (try c0_hstraight)
      (first
        | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_
        | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
        | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_
        | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_ | refine ld_ph_off 24 hmPh ph.slice_n_lit ?_
        | refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_
        | refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_))
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeM
    refine ⟨in0, [], R, hmodeNe0, hdagFm, hSortOk, hSymOk, by simp [hphEq, hnNEq],
      by simpa [cpcBufs] using hm, fun rN hrN01 hrNOk => ?_⟩; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrN1 => ?_)
    have hNodeOk : RawNodePrefixOkMode mode false in0 [] (probHdrAt in0).toWire.nNodes.toNat := by
      rw [hphEq, ← hnNEq]; simpa using hrNOk (r_eq_one_ext hrN01 hrN1)
    clear hrN01 hrNOk hrN1
    have hNodesSortLt : ∀ i < (probHdrAt in0).toWire.nNodes.toNat,
        (rawNodeRec in0 [] i).sort_id.toNat < (probHdrAt in0).toWire.nSorts.toNat := by
      intro i hi
      have h1 := hNodeOk i hi
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h1
      unfold RawOneNodeOkMode at h1; simp only [hmodeNe0, ↓reduceIte] at h1
      simpa [rawSortBound] using h1.1
    -- 5. `cpc_check_bool_ids` on `asserts`
    repeat (
      (try c0_hstraight)
      (first
        | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_
        | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
        | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_
        | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_ | refine ld_ph_off 24 hmPh ph.slice_n_lit ?_
        | refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_
        | refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_))
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBool
    have hpbW32 : ph.toWire.probBytes.toNat < 2 ^ 32 := ph.toWire.probBytes.toBitVec.isLt
    have hnAMax : ph.n_asserts.toNat < noneId.toNat := by
      have := hpf.2.2.2.2.2.2.1; rw [hphEq] at this
      simpa [noneId] using show ph.n_asserts.toNat < 4294967295 by omega
    refine ⟨in0, ph.toWire.layout.assertOff / 4, R, hdagF, hNodesSortLt,
      by rw [hphEq, hnNEq], by rw [hassB]; congr 1; congr 1; omega,
      hnAMax, by omega, hm, fun rA hrA01 hrAOk => ?_⟩; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrA1 => ?_)
    have hAssOk : RawBoolIdsOk in0 ((probHdrAt in0).toWire.layout.assertOff / 4)
        (probHdrAt in0).toWire.nAsserts.toNat (probHdrAt in0).toWire.nNodes.toNat := by
      rw [hphEq, ← hnAEq, ← hnNEq]; exact hrAOk (r_eq_one_ext hrA01 hrA1)
    clear hrA01 hrAOk hrA1
    -- 6. `cpc_check_bool_ids` on `lemmas`
    repeat (
      (try c0_hstraight)
      (first
        | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_
        | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
        | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_
        | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_ | refine ld_ph_off 24 hmPh ph.slice_n_lit ?_
        | refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_
        | refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_))
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBool
    have hnLMax : ph.n_lemmas.toNat < noneId.toNat := by
      have := hpf.2.2.2.2.2.2.1; rw [hphEq] at this
      simpa [noneId] using show ph.n_lemmas.toNat < 4294967295 by omega
    refine ⟨in0, ph.toWire.layout.lemmaOff / 4, R, hdagF, hNodesSortLt,
      by rw [hphEq, hnNEq], by rw [hlemB]; congr 1; congr 1; omega,
      hnLMax, by omega, hm, fun rL hrL01 hrLOk => ?_⟩; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrL1 => ?_)
    have hLemOk : RawBoolIdsOk in0 ((probHdrAt in0).toWire.layout.lemmaOff / 4)
        (probHdrAt in0).toWire.nLemmas.toNat (probHdrAt in0).toWire.nNodes.toNat := by
      rw [hphEq, ← hnLEq, ← hnNEq]; exact hrLOk (r_eq_one_ext hrL01 hrL1)
    c0_hfast_nogrp_nobound
    have hvProbM : RawProbValidMode mode in0 := by
      unfold RawProbValidMode; simp only [hmodeNe0, ↓reduceIte]
      exact ⟨hpfm, hSortOk, hSymOk, hDtOk, hNodeOk, hAssOk, hLemOk⟩
    rcases probValidMode_bridge hvProbM with ⟨p, rom, hsp, hnoRom, hdtWf, hvt⟩
    exact hQ 1#64 m (Or.inr rfl) hm (fun _ => ⟨hin0Fit, hvProbM, p, rom, hsp, hnoRom, hdtWf, hvt⟩)

public theorem cpc_validate_cert_core_mode_wp (Γ : Env)
    (hBaseCore : Γ.Has "cpc_validate_cert_core" cpcValidateCertCoreSpec)
    (hHdr : Γ.Has "cpc_cert_hdr_ok" cpcCertHdrOkSpec)
    (hSortM : Γ.Has "cpc_check_sort_table_mode" cpcCheckSortTableModeSpec)
    (hSymM : Γ.Has "cpc_check_sym_table_mode" cpcCheckSymTableModeSpec)
    (hNodeM : Γ.Has "cpc_check_node_table_mode" cpcCheckNodeTableModeSpec) :
    ∀ xs m Q X, cpcValidateCertCoreModeSpec xs m Q X →
      Func.wp Γ cpc_validate_cert_core_mode_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, certPtr, certLen, mode, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hin0Len, hcertLen, hin0Fit, hvProbM, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  unfold Func.wp cpc_validate_cert_core_mode_body
  c0_hstraight
  refine wp_jnz_split' (fun hm0B => ?_) (fun hmNe0B => ?_)
  · have hm0 : mode = 0#64 :=
      of_decide_eq_true (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hm0B; exact hm0B)
    subst hm0
    unfold RawProbValidMode at hvProbM; simp only [↓reduceIte] at hvProbM
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBaseCore
    refine ⟨in0, cert, R, hin0Len, hcertLen, hin0Fit, hvProbM, hm, fun r m' hr01 hm' h1 => ?_⟩
    c0_hfast_nogrp_nobound
    exact hQ r m' hr01 hm' fun hEq1 => by
      rcases h1 hEq1 with ⟨hcertFit, hvCert, _⟩
      exact ⟨hcertFit, by unfold RawCertTablesValidMode; simpa using hvCert⟩
  · have hmodeNe0 : mode ≠ 0#64 :=
      of_decide_eq_false (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hmNe0B; exact hmNe0B)
    have hmCertFront : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m := sep_cast hm (by ac_rfl)
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hHdr
    refine ⟨cert, _, hcertLen, hmCertFront, fun rH hrH01 hrHOk => ?_⟩; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrH1 => ?_)
    rcases hrHOk (r_eq_one_ext hrH01 hrH1) with ⟨hcertFit, hcf⟩
    clear hrH01 hrHOk hrH1
    have hvProbU := hvProbM; unfold RawProbValidMode at hvProbU;
    simp only [hmodeNe0, ↓reduceIte] at hvProbU
    rcases hvProbU with ⟨hpfm, hPSort, hPSym, _, hPNode, _, _⟩
    have hpf := hpfm.1
    have hmPh : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ (bytes certPtr cert ⋆ R))) m :=
      bytes_focus_probHdr hpf.1 (by omega) (sep_cast hm (by ac_rfl))
    have hmCh : (bytes certPtr (certHdrAt cert).toBytes ⋆
        (bytes (certPtr + 64#64) (cert.drop 64) ⋆ (bytes in0Ptr in0 ⋆ R))) m :=
      bytes_focus_certHdr hcf.1 (by omega) hmCertFront
    have hcb := certLayout_bounds hcf; dsimp only at hcb
    generalize hphEq : probHdrAt in0 = ph at hmPh
    generalize hchEq : certHdrAt cert = ch at hmCh hcb
    rcases hcb with ⟨hsortX, _, _, _, _, _, _, _, _, _, _, _, _, htotC⟩
    have hcNS : ch.n_sorts_x.toNat = ch.toWire.nSortsX.toNat := rfl
    have hcNSy : ch.n_syms_x.toNat = ch.toWire.nSymsX.toNat := rfl
    have hcNN : ch.n_nodes_x.toNat = ch.toWire.nNodesX.toNat := rfl
    have hpNS : ph.n_sorts.toNat = (probHdrAt in0).toWire.nSorts.toNat := by rw [hphEq]; rfl
    have hpNSy : ph.n_syms.toNat = (probHdrAt in0).toWire.nSyms.toNat := by rw [hphEq]; rfl
    have hpNN : ph.n_nodes.toNat = (probHdrAt in0).toWire.nNodes.toNat := by rw [hphEq]; rfl
    try c0_hstraight
    refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_; try c0_hstraight
    refine ld_ch_off 8 hmCh ch.slice_n_sorts_x ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun htotSB => ?_)
    try c0_hstraight
    refine ld_ph_off 12 hmPh ph.slice_n_syms ?_; try c0_hstraight
    refine ld_ch_off 12 hmCh ch.slice_n_syms_x ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun htotSyB => ?_)
    try c0_hstraight
    refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_; try c0_hstraight
    refine ld_ch_off 16 hmCh ch.slice_n_nodes_x ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun htotNB => ?_)
    have hsumLt {a b : BitVec 32}
        (hf : (Arg.var (t := .bool)
          ((BitVec.ule 0xFFFFFFFF#64 (BitVec.setWidth 64 a + BitVec.setWidth 64 b) : Bool),
            ()).fst).val = false) :
        a.toNat + b.toNat < noneId.toNat := by
      dsimp only [Arg.val] at hf
      have ha := a.isLt; have hb := b.isLt
      have hadd : (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
        rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
          bv32_setWidth64_toNat, bv32_setWidth64_toNat]
      simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le, hadd] at hf
      simpa [noneId] using hf
    have htotSBnd : (probHdrAt in0).toWire.nSorts.toNat + (certHdrAt cert).toWire.nSortsX.toNat <
        noneId.toNat := by rw [hchEq, ← hpNS, ← hcNS]; exact hsumLt htotSB
    have htotSyBnd : (probHdrAt in0).toWire.nSyms.toNat + (certHdrAt cert).toWire.nSymsX.toNat <
        noneId.toNat := by rw [hchEq, ← hpNSy, ← hcNSy]; exact hsumLt htotSyB
    have htotNBnd : (probHdrAt in0).toWire.nNodes.toNat + (certHdrAt cert).toWire.nNodesX.toNat <
        noneId.toNat := by rw [hchEq, ← hpNN, ← hcNN]; exact hsumLt htotNB
    clear htotSB htotSyB htotNB
    have hdagT : RawDagFramed true in0Ptr in0 certPtr cert :=
      ⟨hpf, hin0Fit, by simp only [↓reduceIte]; exact ⟨hcf, hcertFit, htotSBnd, htotSyBnd,
        htotNBnd⟩⟩
    have hdagTm : RawDagFramedMode mode true in0Ptr in0 certPtr cert := ⟨hdagT, hpfm.2⟩
    -- 1. `cpc_check_sort_table_mode`
    repeat (
      (try c0_hstraight)
      (first
        | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_
        | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
        | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_
        | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_ | refine ld_ph_off 24 hmPh ph.slice_n_lit ?_
        | refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_
        | refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_
        | refine ld_ch_off 8 hmCh ch.slice_n_sorts_x ?_
        | refine ld_ch_off 12 hmCh ch.slice_n_syms_x ?_
        | refine ld_ch_off 16 hmCh ch.slice_n_nodes_x ?_
        | refine ld_ch_off 20 hmCh ch.slice_n_pool_x ?_))
    (try c0_hstraight); (try dsimp only [Val, i64, i32])
    (try simp only [show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl])
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortM
    refine ⟨certPtr, cert, ch.toWire.layout.sortXOff, _, by rw [hsortX], hcertFit, by omega,
      by rw [hpNS, hcNS, ← hchEq]; exact htotSBnd, hmCertFront, fun rS hrS01 hrSOk => ?_⟩
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrS1 => ?_)
    have hSortXOk : RawSortTableOkMode mode cert (certHdrAt cert).toWire.layout.sortXOff
        (certHdrAt cert).toWire.nSortsX.toNat (probHdrAt in0).toWire.nSorts.toNat := by
      rw [hchEq, ← hcNS, ← hpNS]; exact hrSOk (r_eq_one_ext hrS01 hrS1)
    clear hrS01 hrSOk hrS1
    -- 2. `cpc_check_sym_table_mode`
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSymM
    refine ⟨in0, cert, R, hdagTm, by simpa [cpcBufs] using hm, fun rSy hrSy01 hrSyOk => ?_⟩
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrSy1 => ?_)
    have hSymXOk : RawSymTableOkMode mode cert (certHdrAt cert).toWire.layout.symXOff
        (certHdrAt cert).toWire.nSymsX.toNat (probHdrAt in0).toWire.nSyms.toNat
        ((probHdrAt in0).toWire.nSorts.toNat + (certHdrAt cert).toWire.nSortsX.toNat)
        ((certHdrAt cert).toWire.layout.poolXOff / 4) (certHdrAt cert).toWire.nPoolX.toNat := by
      simpa using hrSyOk (r_eq_one_ext hrSy01 hrSy1)
    clear hrSy01 hrSyOk hrSy1
    -- 3. `cpc_check_node_table_mode`
    repeat (
      (try c0_hstraight)
      (first
        | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_
        | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
        | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_
        | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_ | refine ld_ph_off 24 hmPh ph.slice_n_lit ?_
        | refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_
        | refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_
        | refine ld_ch_off 8 hmCh ch.slice_n_sorts_x ?_
        | refine ld_ch_off 12 hmCh ch.slice_n_syms_x ?_
        | refine ld_ch_off 16 hmCh ch.slice_n_nodes_x ?_
        | refine ld_ch_off 20 hmCh ch.slice_n_pool_x ?_))
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeM
    refine ⟨in0, cert, R, hmodeNe0, hdagTm, hPSort, hPSym,
      ⟨by rw [hchEq]; exact hcNN, hPNode, hSortXOk, hSymXOk⟩,
      by simpa [cpcBufs] using hm, fun rN hrN01 hrNOk => ?_⟩
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrN1 => ?_)
    have hNodeXOk : RawNodePrefixOkMode mode true in0 cert (certHdrAt cert).toWire.nNodesX.toNat :=
      by
      rw [hchEq, ← hcNN]; simpa using hrNOk (r_eq_one_ext hrN01 hrN1)
    c0_hfast_nogrp_nobound
    exact hQ 1#64 m (Or.inr rfl) hm (fun _ => ⟨hcertFit, by
      unfold RawCertTablesValidMode; simp only [hmodeNe0, ↓reduceIte]
      exact ⟨hvProbM, hcf, htotSBnd, htotSyBnd, htotNBnd, hSortXOk, hSymXOk, hNodeXOk⟩⟩)

/-! ## 3. `cpc_validate_cert_mode` & `cpc_validate_dag_sundance` WP Proofs -/

public theorem cpc_validate_cert_mode_wp (Γ : Env)
    (hProbM : Γ.Has "cpc_validate_prob_mode" cpcValidateProbModeSpec)
    (hCoreM : Γ.Has "cpc_validate_cert_core_mode" cpcValidateCertCoreModeSpec) :
    ∀ xs m Q X, cpcValidateCertModeSpec xs m Q X →
      Func.wp Γ cpc_validate_cert_mode_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, certPtr, certLen, mode, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hin0Len, hcertLen, hm, hQ⟩
  unfold Func.wp cpc_validate_cert_mode_body
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hProbM
  refine ⟨in0, bytes certPtr cert ⋆ R, hin0Len, sep_cast hm (by ac_rfl),
    fun rP m1 hrP01 hm1 hrPOk => ?_⟩
  have hm1' : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m1 := sep_cast hm1 (by ac_rfl)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by
    c0_hfast_nogrp_nobound
    exact hQ 0#64 m1 (Or.inl rfl) hm1' (fun h => absurd h (by decide))) (fun hrP1 => ?_)
  rcases hrPOk (r_eq_one_ext hrP01 hrP1) with ⟨hin0Fit, hvProbM, p, rom, hsp, hnoRom, hdtWf, hvt⟩
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCoreM
  refine ⟨in0, cert, R, hin0Len, hcertLen, hin0Fit, hvProbM, hm1',
    fun rC m2 hrC01 hm2 hrCOk => ?_⟩
  c0_hfast_nogrp_nobound
  exact hQ rC m2 hrC01 hm2 fun h1 => by
    rcases hrCOk h1 with ⟨hcertFit, hvCertM⟩
    rcases decodeCert_of_rawCertTablesValidMode hvCertM with ⟨c, hdecC, _, _⟩
    exact ⟨hin0Fit, hcertFit, hvCertM, p, rom, c, hsp, hdecC, hnoRom, hdtWf, hvt⟩

public theorem cpc_validate_dag_sundance_wp (Γ : Env)
    (hCertM : Γ.Has "cpc_validate_cert_mode" cpcValidateCertModeSpec)
    (hCarve : Γ.Has "cpc_carve_work" cpcCarveWorkSpec) :
    ∀ xs m Q X, cpcValidateDagSundanceSpec xs m Q X →
      Func.wp Γ cpc_validate_dag_sundance_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hin0Len, hcertLen, hm, hQ⟩
  unfold Func.wp cpc_validate_dag_sundance_body
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCertM
  refine ⟨in0, cert, region workPtr workLen.toNat ⋆ R, hin0Len, hcertLen,
    sep_cast hm (by ac_rfl), fun rC m1 hrC01 hm1 hrCOk => ?_⟩
  have hm1' : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ R) m1 :=
    sep_cast hm1 (by ac_rfl)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by
    c0_hfast_nogrp_nobound
    exact hQ 0#64 m1 (Or.inl rfl) (fun _ => hm1') (fun h => absurd h (by decide))) (fun hrC1 => ?_)
  rcases hrCOk (r_eq_one_ext hrC01 hrC1) with
    ⟨hin0Fit, hcertFit, hvCertM, p, rom, c, hsp, hdecC, _, hdtWf, hvt⟩
  have hdagT : RawDagFramed true in0Ptr in0 certPtr cert := by
    have h7ne0 : (7#64 : BitVec 64) ≠ 0#64 := by decide
    have hvU : RawCertTablesValidMode 7#64 in0 cert := hvCertM
    unfold RawCertTablesValidMode at hvU
    simp only [h7ne0, ↓reduceIte] at hvU
    rcases hvU with ⟨hvP, hcf, htotS, htotSy, htotN, _, _, _⟩
    unfold RawProbValidMode at hvP
    simp only [h7ne0, ↓reduceIte] at hvP
    exact ⟨hvP.1.1, hin0Fit, by simp only [↓reduceIte]; exact ⟨hcf, hcertFit, htotS, htotSy, htotN⟩⟩
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCarve
  refine ⟨in0, cert, p, rom, c, R, hin0Len, hcertLen, hdagT, hsp, hdecC, hm1',
    fun rW m' hrW01 hm0 hm1W => ?_⟩
  c0_hfast_nogrp_nobound
  exact hQ rW m' hrW01 (fun h0 => by rw [hm0 h0]; exact hm1') fun h1 =>
    ⟨p, rom, c, hsp, hdecC, hdtWf (by decide), by simpa [ModeWf] using hvt, hvCertM, hm1W h1⟩

/-! ## 4. Closed 66-Function `ModuleOk`, `QbeUnit`, `@[interp_realization]`, & `#assert_std3` -/

/-- Canonical 66-entry specification environment for `cpcValidateExtMod`. -/
@[expose] public def cpcValidateExtEnv : Env :=
  Env.ofTable extSpecs

private theorem tableImpl_append {Γ : Env} :
    ∀ {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry},
      fs1.length = ss1.length →
      TableImpl Γ fs1 ss1 → TableImpl Γ fs2 ss2 →
      TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2)
  | [], _, [], _, _, _, h2 => h2
  | _ :: _, _, _ :: _, _, hlen, ⟨hf, h1⟩, h2 =>
    ⟨hf, tableImpl_append (Nat.succ.inj hlen) h1 h2⟩

private theorem allFns_of_forall_ext {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | f :: _fs, h =>
    ⟨h f List.mem_cons_self, allFns_of_forall_ext fun g hg => h g (List.mem_cons_of_mem f hg)⟩

/-- All 24 extended functions satisfy `extSuffixSpecs` under any `Γ.Sat extSpecs`. -/
public theorem cpcValidateExtSuffix_tableImpl (Γ : Env) (h : Γ.Sat extSpecs) :
    TableImpl Γ cpc_validate_ext_fns extSuffixSpecs :=
  let hb := sat_validate_of_ext h
  ⟨SpecEntry.Impl.of (cpc_gcd64_wp Γ),
   SpecEntry.Impl.of (cpc_prob_dt_off_wp Γ),
   SpecEntry.Impl.of (cpc_prob_hdr_ok_mode_wp Γ (has_cpc_rd_u32 hb)),
   SpecEntry.Impl.of (cpc_check_one_sort_mode_wp Γ),
   SpecEntry.Impl.of (cpc_check_sort_table_mode_wp Γ (has_cpc_check_one_sort_mode h)),
   SpecEntry.Impl.of (cpc_check_sym_kind_mode_wp Γ),
   SpecEntry.Impl.of (cpc_check_sym_table_mode_wp Γ (has_cpc_local_pool_base hb)
     (has_cpc_check_sym_kind_mode h) (has_cpc_check_pool_lt hb)),
   SpecEntry.Impl.of (cpc_dt_decl_count_wp Γ (has_cpc_rd_u32 hb)),
   SpecEntry.Impl.of (cpc_dt_find_decl_idx_wp Γ (has_cpc_rd_u32 hb) (has_cpc_sort_pack hb)),
   SpecEntry.Impl.of (cpc_dt_sym_uses_wp Γ (has_cpc_rd_u32 hb)),
   SpecEntry.Impl.of (cpc_dt_check_ctor_wp Γ (has_cpc_rd_u32 hb) (has_cpc_local_pool_base hb)
     (has_cpc_sort_pack hb) (has_cpc_dt_sym_uses h)),
   SpecEntry.Impl.of (cpc_dt_ctor_inhab_wp Γ (has_cpc_rd_u32 hb) (has_cpc_local_pool_base hb)
     (has_cpc_sort_pack hb) (has_cpc_dt_find_decl_idx h)),
   SpecEntry.Impl.of (cpc_validate_dt_wp Γ (has_cpc_rd_u32 hb) (has_cpc_sort_pack hb)
     (has_cpc_prob_dt_off h) (has_cpc_dt_decl_count h) (has_cpc_dt_find_decl_idx h)
     (has_cpc_dt_check_ctor h) (has_cpc_dt_ctor_inhab h)),
   SpecEntry.Impl.of (cpc_check_real_lit_wp Γ (has_cpc_rd_u64 hb) (has_cpc_gcd64 h)),
   SpecEntry.Impl.of (cpc_check_op_real_wp Γ (has_cpc_node_addr hb) (has_cpc_node_spack hb)
     (has_cpc_all_children_spack hb)),
   SpecEntry.Impl.of (cpc_is_var_sym_node_wp Γ (has_cpc_node_addr hb)),
   SpecEntry.Impl.of (cpc_check_node_dt_quant_wp Γ (has_cpc_node_addr hb) (has_cpc_sort_pack hb)
     (has_cpc_node_spack hb) (has_cpc_local_pool_base hb) (has_cpc_rd_u32 hb)
     (has_cpc_check_pool_lt hb) (has_cpc_is_var_sym_node h)),
   SpecEntry.Impl.of (cpc_check_node_sym_mode_wp Γ (has_cpc_node_addr hb) (has_cpc_sort_pack hb)
     (has_cpc_local_pool_base hb) (has_cpc_rd_u32 hb) (has_cpc_check_pool_lt hb)
     (has_cpc_check_sym_app_args hb)),
   SpecEntry.Impl.of (cpc_check_one_node_mode_wp Γ (has_cpc_check_one_node hb)
     (has_cpc_node_addr hb) (has_cpc_check_node_sym_mode h) (has_cpc_sort_pack hb)
     (has_cpc_local_pool_base hb) (has_cpc_check_real_lit h) (has_cpc_check_node_lit hb)
     (has_cpc_check_node_dt_quant h) (has_cpc_check_pool_lt hb) (has_cpc_rd_u32 hb)
     (has_cpc_op_child_at hb) (has_cpc_node_spack hb) (has_cpc_check_op_core hb)
     (has_cpc_check_op_int hb) (has_cpc_check_op_real h) (has_cpc_check_op_bv_idx hb)
     (has_cpc_check_op_bv_simple hb)),
   SpecEntry.Impl.of (cpc_check_node_table_mode_wp Γ (has_cpc_check_one_node_mode h)),
   SpecEntry.Impl.of (cpc_validate_prob_mode_wp Γ (has_cpc_validate_prob hb)
     (has_cpc_prob_hdr_ok_mode h) (has_cpc_check_sort_table_mode h)
     (has_cpc_check_sym_table_mode h) (has_cpc_validate_dt h) (has_cpc_check_node_table_mode h)
     (has_cpc_check_bool_ids hb)),
   SpecEntry.Impl.of (cpc_validate_cert_core_mode_wp Γ (has_cpc_validate_cert_core hb)
     (has_cpc_cert_hdr_ok hb) (has_cpc_check_sort_table_mode h)
     (has_cpc_check_sym_table_mode h) (has_cpc_check_node_table_mode h)),
   SpecEntry.Impl.of (cpc_validate_cert_mode_wp Γ (has_cpc_validate_prob_mode h)
     (has_cpc_validate_cert_core_mode h)),
   SpecEntry.Impl.of (cpc_validate_dag_sundance_wp Γ (has_cpc_validate_cert_mode h)
     (has_cpc_carve_work hb)),
   trivial⟩

/-- All 66 functions of `cpcValidateExtMod` satisfy `extSpecs`. -/
public theorem cpcValidateExt_tableImpl (Γ : Env) (h : Γ.Sat extSpecs) :
    TableImpl Γ cpcValidateExtMod.fns extSpecs :=
  tableImpl_append (by decide)
    (cpcValidate_tableImpl Γ (sat_validate_of_ext h))
    (cpcValidateExtSuffix_tableImpl Γ h)

/-- Whole-module FrameCalc soundness of the 66-function `cpcValidateExtMod` (`<= std3`). -/
public theorem cpcValidateExtModule_ok : ModuleOk cpcValidateExtEnv cpcValidateExtMod :=
  ModuleOk.ofCanonicalSigs cpcValidateExtMod_checkAcyclic
    (allFns_of_forall_ext cpcValidateExtMod_wf) extSpecs_sigs cpcValidateExt_tableImpl

/-- Closed verified `QbeUnit` for the 66-function mode-parameterized Pass-1 validator. -/
@[expose] public def cpcValidateExtUnit : QbeUnit :=
  ⟨cpcValidateExtMod, cpcValidateExtEnv, cpcValidateExtModule_ok⟩

/-- Certified interpreter realization of `cpcValidateExtUnit` (`@[interp_realization]`). -/
@[expose, interp_realization] public def cpcValidateExtInterpReal :
    InterpRealization cpcValidateExtUnit :=
  InterpRealization.ofUnit cpcValidateExtUnit cpcValidateExtMod_externs

#assert_std3 cpcValidateExtModule_ok
#assert_std3 cpc_validate_prob_mode_wp
#assert_std3 cpc_validate_cert_mode_wp
#assert_std3 cpc_validate_dag_sundance_wp
#assert_std3 dtDeclsWfWithTablesB_of_rawDtTableOk
#assert_std3 probValidMode_bridge

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
