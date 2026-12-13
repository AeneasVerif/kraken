/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.AC.Program
import LeanQbe.T.Examples.GrindCheckers.AC.Proofs2
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.BitVecBridge

/-!
# `GrindCheckers.AC.Proofs3`: WP proofs for `ac_check_mode1`, `ac_check_bytes`, & `ModuleOk`

Completes the WP verification (`<= std3`) of `ac_module`:
`ac_check_mode1`, `ac_check_bytes`, `acEnv`, and `acModule_ok : ModuleOk acEnv ac_module`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.GrindCheckers.AC

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Arithmetic, BitVec, & Memory Helpers -/

private theorem addr_mul4_imm (p : BitVec 64) (i : Nat) (hi : i < 2 ^ 60) :
    p + BitVec.ofNat 64 i * 4#64 = p + BitVec.ofNat 64 (i32.bytes * i) := by
  rw [Common.addr_mul4, Common.toNat_ofNat_lt64 (Nat.lt_trans hi (by decide))]; rfl

private theorem toNat_shr2 (x : BitVec 64) : (x >>> (2 : BitVec 64)).toNat = x.toNat / 4 := by
  change x.toNat >>> 2 = x.toNat / 4
  rw [Nat.shiftRight_eq_div_pow]

private theorem toNat_shr4 (x : BitVec 64) : (x >>> (4 : BitVec 64)).toNat = x.toNat / 16 := by
  change x.toNat >>> 4 = x.toNat / 16
  rw [Nat.shiftRight_eq_div_pow]

private theorem toNat_mod16_of_and15 (x : BitVec 64) (h : x &&& 15 = 0) : x.toNat % 16 = 0 := by
  have h1 := congrArg BitVec.toNat h
  change x.toNat &&& (2 ^ 4 - 1) = 0 at h1
  rwa [Nat.and_two_pow_sub_one_eq_mod] at h1

private theorem mode1_finish_valid {ps : List (BitVec 32)}
    {va vb cur0 curF nb offs1 : List (BitVec 32)} {posEnd : Nat}
    (hps5 : 5 ≤ ps.length) (hpsLt : ps.length < 2 ^ 32)
    (hp0 : ps[0]? = some (BitVec.ofNat 32 acMagic))
    (hp1 : ps[1]? = some 1#32)
    (hposR_lt : 5 + ps[4].toNat < ps.length)
    (hendB_le : 5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat ≤ ps.length)
    (hflA : rpnFlatRun (slice32 ps 5 ps[4].toNat) = some (1, va))
    (hflB : rpnFlatRun (slice32 ps (5 + ps[4].toNat + 1) ps[5 + ps[4].toNat].toNat) = some (1, vb))
    (hscanRel : ScanHypsRel ps (5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat)
      posEnd (offs1.take (ps.getD 3 0#32).toNat))
    (hnHypsOffs : (ps.getD 3 0#32).toNat ≤ offs1.length)
    (hnCur0 : NormRel ps[2] cur0 va)
    (hchain : ChainStepsRel ps (ps.getD 2 0#32) (offs1.take (ps.getD 3 0#32).toNat) cur0 curF)
    (hnB : NormRel ps[2] nb vb)
    (heqFinal : curF = nb) :
    AcMode1Valid ps := by
  have hps2Get : ps.getD 2 0#32 = ps[2] := getD_eq_getElem _ _ 0#32 (by omega)
  have hps3Get : ps.getD 3 0#32 = ps[3] := getD_eq_getElem _ _ 0#32 (by omega)
  rw [hps2Get, hps3Get] at hchain
  rw [hps3Get] at hscanRel hnHypsOffs
  have hp0g : ps[0]?.getD 0#32 = BitVec.ofNat 32 acMagic := by simp [hp0]
  have hp1g : ps[1]?.getD 0#32 = 1#32 := by simp [hp1]
  exact ⟨hpsLt, hps5, hp0g, hp1g, ps[2], ps[3], va, vb, cur0, curF, nb,
    offs1.take ps[3].toNat, posEnd,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    ⟨by omega, by omega, hflA⟩, ⟨by omega, ⟨hposR_lt, hendB_le, hflB⟩, hposR_lt, hscanRel⟩,
    List.length_take_of_le hnHypsOffs, hnCur0, hchain, hnB, heqFinal⟩

/-! ## 2. `ac_check_mode1` WP Proof -/

private theorem mode1_cpos_add_toNat (cpos preLen sufLen : BitVec 64)
    (hsum : cpos.toNat + 4 + preLen.toNat + sufLen.toNat ≤ 2 ^ 60) :
    (cpos + 4 + preLen + sufLen).toNat = cpos.toNat + 4 + preLen.toNat + sufLen.toNat := by
  have h4 : (4 : BitVec 64).toNat = 4 := rfl
  have h1 : (cpos + 4).toNat = cpos.toNat + 4 := by
    rw [BitVec.toNat_add, h4, Nat.mod_eq_of_lt (by omega)]
  have h2 : (cpos + 4 + preLen).toNat = cpos.toNat + 4 + preLen.toNat := by
    rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, h2, Nat.mod_eq_of_lt (by omega)]

private theorem ac_check_mode1_wp (Γ : Env)
    (hScan : Γ.Has "ac_scan_hyps" scanHypsSpec)
    (hFlat : Γ.Has "ac_flatten_rpn" flattenRpnSpec)
    (hNorm : Γ.Has "ac_norm_seq" normSeqSpec)
    (hStep : Γ.Has "ac_step_mode1" stepMode1Spec)
    (hSeqEq : Γ.Has "ac_seq_eq" seqEqSpec) :
    ∀ xs m Q X, mode1Spec xs m Q X → Func.wp Γ ac_check_mode1_body xs m Q X := by
  rintro ⟨prob, pwords, cert, cwords, work, cap, ⟨⟩⟩ mem Q X
    ⟨ps, cs, s0, s1, s2, s3, R, hm, hpwords, hcwords, hps5, hpsLt, hcsLt,
      hs0, hs1, hs2, hs3, hcapLt, hp0, hp1, hQ⟩
  change BitVec 64 at prob pwords cert cwords work cap
  rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt,
    ← ptr_offs_eq work cap hcapLt] at hm
  have herr : ∀ (a' b' t' o' : List (BitVec 32)) (m' : Mem 64),
      a'.length = cap.toNat → b'.length = cap.toNat →
      t'.length = cap.toNat → o'.length = cap.toNat →
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
        array (t := i32) work a' ⋆ array (t := i32) (work + cap * 4#64) b' ⋆
        array (t := i32) (work + 2#64 * cap * 4#64) t' ⋆
        array (t := i32) (work + 3#64 * cap * 4#64) o' ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro a' b' t' o' m' ha hb ht ho hm'
    rw [ptr_b_eq work cap hcapLt, ptr_tmp_eq work cap hcapLt, ptr_offs_eq work cap hcapLt] at hm'
    exact hQ 0#64 a' b' t' o' m' ha hb ht ho (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hpsLt60 : ps.length < 2 ^ 60 := Nat.lt_trans hpsLt (by decide)
  have hps2Get : ps.getD 2 0#32 = ps[2] := getD_eq_getElem _ _ 0#32 (by omega)
  have hps3Get : ps.getD 3 0#32 = ps[3] := getD_eq_getElem _ _ 0#32 (by omega)
  unfold Func.wp ac_check_mode1_body
  fbranch hcw0 hcw1
  · c0_hsteps; exact herr s0 s1 s2 s3 mem hs0 hs1 hs2 hs3 hm
  have hcsPos : 0 < cs.length := hcwords ▸ hcw1
  c0_hstraight
  refine wp_load_array (t := i32) (xs := ps) (i := 2) i32_bytes_le_pow64
    (addr_mul4_imm prob 2 (by decide)) (by omega) (by fperm hm) ?_
  c0_hstraight
  refine wp_load_array (t := i32) (xs := ps) (i := 3) i32_bytes_le_pow64
    (addr_mul4_imm prob 3 (by decide)) (by omega) (by fperm hm) ?_
  c0_hstraight
  refine wp_load_array (t := i32) (xs := ps) (i := 4) i32_bytes_le_pow64
    (addr_mul4_imm prob 4 (by decide)) (by omega) (by fperm hm) ?_
  fbranch _hlhs1 _hlhs_le
  · c0_hsteps; exact herr s0 s1 s2 s3 mem hs0 hs1 hs2 hs3 hm
  fbranch _hlhs2 hlhs_lt
  · c0_hsteps; exact herr s0 s1 s2 s3 mem hs0 hs1 hs2 hs3 hm
  have hrhsPos :
      ((5 : BitVec 64) + BitVec.setWidth 64 ps[4]).toNat = 5 + ps[4].toNat := by
    wnf_omega
  have hlhsLtP : 5 + ps[4].toNat < ps.length := by
    rw [← hrhsPos, ← hpwords]; exact hlhs_lt
  c0_hstraight
  refine wp_load_array (t := i32) (i := ((5 : BitVec 64) + BitVec.setWidth 64 ps[4]).toNat)
    i32_bytes_le_pow64 (Common.addr_mul4 prob _) (hrhsPos ▸ hlhsLtP) (by fperm hm) ?_
  fbranch _hrhs1 _hrhs_le
  · c0_hsteps; exact herr s0 s1 s2 s3 mem hs0 hs1 hs2 hs3 hm
  fbranch _hrhs2 hrhs_end_le
  · c0_hsteps; exact herr s0 s1 s2 s3 mem hs0 hs1 hs2 hs3 hm
  have hpeq5 :
      ps[((5 : BitVec 64) + BitVec.setWidth 64 ps[4]).toNat]'(hrhsPos ▸ hlhsLtP) =
        ps[5 + ps[4].toNat]'hlhsLtP := by
    congr 1
  have hhypsPos : ((5 : BitVec 64) + BitVec.setWidth 64 ps[4] + (1 : BitVec 64) +
      BitVec.setWidth 64 ps[5 + ps[4].toNat]).toNat =
      5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat := by
    wnf_omega
  have hhypsLeP :
      5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat ≤ ps.length := by
    rw [← hpwords, ← hhypsPos, ← hpeq5]; exact hrhs_end_le
  c0_hstraight
  apply wp_call_of_spec
  apply hScan
  dsimp only [scanHypsSpec, vals, Tup.map, Arg.val]
  refine ⟨ps, s3, array (t := i32) cert cs ⋆ array (t := i32) work s0 ⋆
      array (t := i32) (work + cap * 4#64) s1 ⋆
      array (t := i32) (work + 2#64 * cap * 4#64) s2 ⋆ R,
    by fperm hm, hpwords, hs3.symm, hpsLt, by omega,
    fun rScan offs1 ml1 hoffs1 hrScan01 hm1 hscanOk => ?_⟩
  have hoffs1Len : offs1.length = cap.toNat := hoffs1.trans hs3
  fbranch hT hscan0
  · c0_hsteps; exact herr s0 s1 s2 offs1 ml1 hs0 hs1 hs2 hoffs1Len (by fperm hm1)
  have hrScan1 : rScan = 1#64 := hrScan01.resolve_left hscan0
  obtain ⟨hnHypsCap, posEnd, hscanRel⟩ := by
    have h := hscanOk hrScan1; rwa [hpeq5, hhypsPos] at h
  rw [setWidth64_toNat_32, ← hps3Get] at hnHypsCap hscanRel
  have hnHypsOffs : (ps.getD 3 0#32).toNat ≤ offs1.length := by omega
  c0_hstraight
  apply wp_call_of_spec
  apply hFlat
  dsimp only [flattenRpnSpec, vals, Tup.map, Arg.val]
  refine ⟨ps, s0, array (t := i32) cert cs ⋆ array (t := i32) (work + cap * 4#64) s1 ⋆
      array (t := i32) (work + 2#64 * cap * 4#64) s2 ⋆
      array (t := i32) (work + 3#64 * cap * 4#64) offs1 ⋆ R,
    by fperm hm1,
    by rw [show (5 : BitVec 64).toNat = 5 from rfl, setWidth64_toNat_32]; omega,
    Nat.zero_le _, by omega, hpsLt60, by omega,
    fun curLen0 cur0 ml2 hcur0 hm2 hcur0Res => ?_⟩
  have hcur0Len : cur0.length = cap.toNat := hcur0.trans hs0
  fbranch hT hclFail
  · c0_hsteps; exact herr cur0 s1 s2 offs1 ml2 hcur0Len hs1 hs2 hoffs1Len (by fperm hm2)
  obtain ⟨va, hcur0Gt, hcur0Le, hflA, hcur0Tk⟩ := by
    simpa only [show (0 : BitVec 64).toNat = 0 from rfl,
      show (5 : BitVec 64).toNat = 5 from rfl, setWidth64_toNat_32,
      List.take_zero, List.nil_append] using hcur0Res hclFail
  c0_hstraight
  apply wp_call_of_spec
  apply hNorm
  dsimp only [normSeqSpec, vals, Tup.map, Arg.val]
  refine ⟨cur0, s2, array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
      array (t := i32) (work + cap * 4#64) s1 ⋆
      array (t := i32) (work + 3#64 * cap * 4#64) offs1 ⋆ R,
    by fperm hm2, hcur0Gt, by omega, by omega, by omega, by omega,
    fun curLen1 cur1 tmp1 ml3 hcur1 htmp1 hcur1Ge hcur1Le hnCur0 hm3 => ?_⟩
  rw [hcur0Tk] at hnCur0
  have hcur1Len : cur1.length = cap.toNat := hcur1.trans hcur0Len
  have htmp1Len : tmp1.length = cap.toNat := htmp1.trans hs2
  clear hm hm1 hm2
  c0_hstraight
  refine wp_load_array (t := i32) (i := 0) i32_bytes_le_pow64
    (addr_mul4_imm cert 0 (by decide)) hcsPos (by fperm hm3) ?_
  c0_hstraight
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (curLen, cpos, s, ()) mlL => ∃ (curL candL tmpL : List (BitVec 32)),
      curL.length = cap.toNat ∧ candL.length = cap.toNat ∧ tmpL.length = cap.toNat ∧
      1 ≤ curLen.toNat ∧ curLen.toNat ≤ cap.toNat ∧
      ChainStepsRel ps (ps.getD 2 0#32) (offs1.take (ps.getD 3 0#32).toNat)
        (cur1.take curLen1.toNat) (curL.take curLen.toNat) ∧
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
        array (t := i32) work curL ⋆
        array (t := i32) (work + cap * 4#64) candL ⋆
        array (t := i32) (work + 2#64 * cap * 4#64) tmpL ⋆
        array (t := i32) (work + 3#64 * cap * 4#64) offs1 ⋆ R) mlL)
    (fun (_, _, s, ()) _ => cs[0].toNat - s.toNat)
    (fun JL hJL => by
      c0_hsteps
      exact hJL (curLen1, 1#64, 0#64, ()) ml3
        ⟨cur1, s1, tmp1, hcur1Len, hs1, htmp1Len, hcur1Ge, by omega,
          ChainStepsRel.refl, by fperm hm3⟩)
    (fun JL (curLen, cpos, s, ()) mlL hiL ihL => ?_)
  change BitVec 64 at curLen cpos s
  rcases hiL with
    ⟨curL, candL, tmpL, hcurL, hcandL, htmpL, hcurGe, hcurLe, hchain, hmlL⟩
  clear hm3
  fbranch hsLtRaw _hsGeRaw
  · fbranch _hc1 hcpos_le
    · c0_hsteps; exact herr curL candL tmpL offs1 mlL hcurL hcandL htmpL hoffs1Len hmlL
    fbranch _hc2 hcpos_rem4
    · c0_hsteps; exact herr curL candL tmpL offs1 mlL hcurL hcandL htmpL hoffs1Len hmlL
    have hsLtNat : s.toNat < cs[0].toNat := by wnf_omega
    have hcpos3 : cpos.toNat + 3 < cs.length := by wnf_omega
    have hcpos60 : cpos.toNat + 3 < 2 ^ 60 :=
      Nat.lt_trans hcpos3 (Nat.lt_trans hcsLt (by decide : 2 ^ 58 < 2 ^ 60))
    c0_hstraight
    refine wp_load_array (t := i32) (xs := cs) (i := cpos.toNat + 2) i32_bytes_le_pow64
      (Common.addr_add_mul4 cert cpos 2#64 (by show cpos.toNat + 2 < 2 ^ 60; omega))
      (by omega) (by fperm hmlL) ?_
    c0_hstraight
    refine wp_load_array (t := i32) (xs := cs) (i := cpos.toNat + 3) i32_bytes_le_pow64
      (Common.addr_add_mul4 cert cpos 3#64 hcpos60) hcpos3 (by fperm hmlL) ?_
    fbranch _hc3 _hpre_le
    · c0_hsteps; exact herr curL candL tmpL offs1 mlL hcurL hcandL htmpL hoffs1Len hmlL
    fbranch _hc4 _hsuf_le
    · c0_hsteps; exact herr curL candL tmpL offs1 mlL hcurL hcandL htmpL hoffs1Len hmlL
    fbranch _hc5 _hcend_le
    · c0_hsteps; exact herr curL candL tmpL offs1 mlL hcurL hcandL htmpL hoffs1Len hmlL
    have hcEnd : cpos.toNat + 4 + (cs.getD (cpos.toNat + 2) 0#32).toNat +
        (cs.getD (cpos.toNat + 3) 0#32).toNat ≤ cs.length := by
      rw [getD_eq_getElem _ _ 0#32 (by omega), getD_eq_getElem _ _ 0#32 hcpos3]
      wnf_omega
    rw [ptr_b_eq work cap hcapLt, ptr_tmp_eq work cap hcapLt,
      ptr_offs_eq work cap hcapLt] at hmlL
    c0_hstraight
    apply wp_call_of_spec
    apply hStep
    dsimp only [stepMode1Spec, vals, Tup.map, Arg.val]
    refine ⟨ps, cs, curL, candL, tmpL, offs1, _, posEnd, R, hmlL,
      hps5, hpsLt, hcsLt, hcurL, hcandL, htmpL, hoffs1Len, hcapLt, hcurGe,
      hcurLe, hnHypsOffs, hscanRel, hcpos3, hcEnd,
      fun curNext cur2 cand2 tmp2 mlS hcur2 hcand2 htmp2 hmS hstepRes => ?_⟩
    rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt,
      ← ptr_offs_eq work cap hcapLt] at hmS
    fbranch hT hcn0
    · c0_hsteps
      exact herr cur2 cand2 tmp2 offs1 mlS hcur2 hcand2 htmp2 hoffs1Len hmS
    obtain ⟨hcn1, hcnCap, hchStep⟩ := hstepRes hcn0
    c0_hsteps
    exact ihL (curNext, cpos + (4 : BitVec 64) +
        BitVec.setWidth 64 cs[cpos.toNat + 2] +
        BitVec.setWidth 64 cs[cpos.toNat + 3], s + 1, ()) mlS
      (by dsimp only; wnf_omega)
      ⟨cur2, cand2, tmp2, hcur2, hcand2, htmp2, hcn1, hcnCap, hchStep _ hchain,
        hmS⟩
  · c0_hstraight
    apply wp_call_of_spec
    apply hFlat
    dsimp only [flattenRpnSpec, vals, Tup.map, Arg.val]
    refine ⟨ps, candL, array (t := i32) cert cs ⋆ array (t := i32) work curL ⋆
        array (t := i32) (work + 2#64 * cap * 4#64) tmpL ⋆
        array (t := i32) (work + 3#64 * cap * 4#64) offs1 ⋆ R,
      by fperm hmlL, by rw [hpeq5]; wnf_omega, Nat.zero_le _, by omega, hpsLt60, by omega,
      fun rlen0 candF1 mlF1 hcandF1 hmF1 hrlen0Res => ?_⟩
    have hcandF1Len : candF1.length = cap.toNat := hcandF1.trans hcandL
    fbranch hT hrlFail
    · c0_hsteps
      exact herr curL candF1 tmpL offs1 mlF1 hcurL hcandF1Len htmpL hoffs1Len
        (by fperm hmF1)
    obtain ⟨vb, hr0Gt, hr0Le, hflB', hcandF1Tk⟩ := by
      simpa only [show (0 : BitVec 64).toNat = 0 from rfl, BitVec.toNat_add,
        hrhsPos, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega : 5 + ps[4].toNat + 1 < 2 ^ 64),
        setWidth64_toNat_32, List.take_zero, List.nil_append] using
        hrlen0Res hrlFail
    c0_hstraight
    apply wp_call_of_spec
    apply hNorm
    dsimp only [normSeqSpec, vals, Tup.map, Arg.val]
    refine ⟨candF1, tmpL, array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
        array (t := i32) work curL ⋆
        array (t := i32) (work + 3#64 * cap * 4#64) offs1 ⋆ R,
      by fperm hmF1, hr0Gt, by omega, by omega, by omega, by omega,
      fun rlen1 candF2 tmpF mlF2 hcandF2 htmpF _ hr1Le hnB hmF2 => ?_⟩
    have hcandF2Len : candF2.length = cap.toNat := hcandF2.trans hcandF1Len
    have htmpFlen : tmpF.length = cap.toNat := htmpF.trans htmpL
    c0_hstraight
    apply wp_call_of_spec
    apply hSeqEq
    dsimp only [seqEqSpec, vals, Tup.map, Arg.val]
    refine ⟨curL, candF2, array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
        array (t := i32) (work + 2#64 * cap * 4#64) tmpF ⋆
        array (t := i32) (work + 3#64 * cap * 4#64) offs1 ⋆ R,
      by fperm hmF2, by omega, by omega, by omega, by omega,
      fun rFinal hrF01 hrFinalEq => ?_⟩
    c0_hsteps
    change (array (t := i32) (work + cap * 4#64) candF2 ⋆
      array (t := i32) (work + 2#64 * cap * 4#64) tmpF ⋆ _) mlF2 at hmF2
    rw [ptr_b_eq work cap hcapLt, ptr_tmp_eq work cap hcapLt,
      ptr_offs_eq work cap hcapLt] at hmF2
    refine hQ rFinal curL candF2 tmpF offs1 mlF2 hcurL hcandF2Len htmpFlen
      hoffs1Len hrF01 (by fperm hmF2) (fun hr1 => ?_)
    rw [hcandF1Tk] at hnB
    exact mode1_finish_valid hps5 hpsLt hp0 hp1 hlhsLtP hhypsLeP hflA hflB'
      hscanRel hnHypsOffs hnCur0 hchain hnB (hrFinalEq hr1)

/-! ## 3. `ac_check_bytes` WP Proof & `ModuleOk` -/

private theorem check_bytes_setup {prob cert work plen clen wlen : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb ⋆ R) mem)
    (hplen : plen.toNat = pb.length) (hclen : clen.toNat = cb.length)
    (hwlen : wlen.toNat = wb.length)
    (hpbLt : pb.length < 2 ^ 60) (hcbLt : cb.length < 2 ^ 60) (hwbLt : wb.length < 2 ^ 60)
    (hpAlign : plen &&& 3 = 0) (hcAlign : clen &&& 3 = 0) (hwAlign : wlen &&& 15 = 0) :
    ∃ (ps cs s0 s1 s2 s3 : List (BitVec 32)),
      ps.length = (plen >>> (2 : BitVec 64)).toNat ∧ bytesOf (t := i32) ps = pb ∧
      cs.length = (clen >>> (2 : BitVec 64)).toNat ∧ bytesOf (t := i32) cs = cb ∧
      s0.length = (wlen >>> (4 : BitVec 64)).toNat ∧
      s1.length = (wlen >>> (4 : BitVec 64)).toNat ∧
      s2.length = (wlen >>> (4 : BitVec 64)).toNat ∧
      s3.length = (wlen >>> (4 : BitVec 64)).toNat ∧
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
        array (t := i32) work s0 ⋆
        array (t := i32) (work + BitVec.ofNat 64 (4 * (wlen >>> (4 : BitVec 64)).toNat)) s1 ⋆
        array (t := i32) (work + BitVec.ofNat 64 (8 * (wlen >>> (4 : BitVec 64)).toNat)) s2 ⋆
        array (t := i32) (work + BitVec.ofNat 64 (12 * (wlen >>> (4 : BitVec 64)).toNat)) s3 ⋆
        R) mem := by
  have hpMod := toNat_mod4_of_and3 plen hpAlign
  have hcMod := toNat_mod4_of_and3 clen hcAlign
  have hwMod := toNat_mod16_of_and15 wlen hwAlign
  have hpShr := toNat_shr2 plen
  have hcShr := toNat_shr2 clen
  have hwShr := toNat_shr4 wlen
  have hpDiv : pb.length = 4 * (plen >>> (2 : BitVec 64)).toNat := by omega
  have hcDiv : cb.length = 4 * (clen >>> (2 : BitVec 64)).toNat := by omega
  have hwDiv : wb.length = 4 * (4 * (wlen >>> (4 : BitVec 64)).toNat) := by omega
  obtain ⟨ps, hpsLen, hpsBytes⟩ := exists_words32 _ pb hpDiv
  obtain ⟨cs, hcsLen, hcsBytes⟩ := exists_words32 _ cb hcDiv
  obtain ⟨ws, hwsLen, hwsBytes⟩ := exists_words32 _ wb hwDiv
  obtain ⟨s0, s1, s2, s3, hs0, hs1, hs2, hs3, hsplit⟩ :=
    array32_split4 work ws (wlen >>> (4 : BitVec 64)).toNat hwsLen (by omega)
  rw [← hpsBytes, ← array32_eq_bytes prob ps (by omega),
    ← hcsBytes, ← array32_eq_bytes cert cs (by omega),
    ← hwsBytes, ← array32_eq_bytes work ws (by omega), hsplit] at hm
  exact ⟨ps, cs, s0, s1, s2, s3, hpsLen, hpsBytes, hcsLen, hcsBytes, hs0, hs1, hs2, hs3,
    (by fperm hm)⟩

private theorem check_bytes_finish {prob cert work : BitVec 64} {capNat : Nat}
    {pb cb wb : List UInt8} {ps cs s0' s1' s2' s3' : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml : Mem 64} {r : BitVec 64}
    {Q : Post [i64]} {P : Prop}
    (hpsBytes : bytesOf (t := i32) ps = pb) (hcsBytes : bytesOf (t := i32) cs = cb)
    (hpbLt : pb.length < 2 ^ 60) (hcbLt : cb.length < 2 ^ 60)
    (hw16Eq : 16 * capNat = wb.length) (hcapLt58 : capNat < 2 ^ 58)
    (hs0' : s0'.length = capNat) (hs1' : s1'.length = capNat)
    (hs2' : s2'.length = capNat) (hs3' : s3'.length = capNat)
    (hr01 : r = 0#64 ∨ r = 1#64)
    (hmJoin : (array (t := i32) work s0' ⋆
      array (t := i32) (work + BitVec.ofNat 64 (4 * capNat)) s1' ⋆
      array (t := i32) (work + BitVec.ofNat 64 (8 * capNat)) s2' ⋆
      array (t := i32) (work + BitVec.ofNat 64 (12 * capNat)) s3' ⋆
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆ R)) ml)
    (hok : r = 1#64 → P)
    (hQ : ∀ (r : BitVec 64) (wb' : List UInt8) (mem' : Mem 64),
      wb'.length = wb.length → (r = 0#64 ∨ r = 1#64) →
      (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb' ⋆ R) mem' →
      (r = 1#64 → P) → Q (r, ()) mem') :
    Q (r, ()) ml := by
  have hp4 : 4 * ps.length ≤ 2 ^ 64 := by
    have h1 := congrArg List.length hpsBytes
    have h2 : (bytesOf (t := i32) ps).length = 4 * ps.length := by
      simpa [Ty.bytes, Ty.size, i32] using bytesOf_length (t := i32) ps
    omega
  have hc4 : 4 * cs.length ≤ 2 ^ 64 := by
    have h1 := congrArg List.length hcsBytes
    have h2 : (bytesOf (t := i32) cs).length = 4 * cs.length := by
      simpa [Ty.bytes, Ty.size, i32] using bytesOf_length (t := i32) cs
    omega
  rw [array32_eq_bytes prob ps hp4, hpsBytes, array32_eq_bytes cert cs hc4, hcsBytes] at hmJoin
  obtain ⟨wb', hwb'Len, hmBytes⟩ :=
    array32_join4_to_bytes work s0' s1' s2' s3' capNat hs0' hs1' hs2' hs3' (by omega) hmJoin
  exact hQ r wb' ml (hwb'Len.trans hw16Eq) hr01 ((by fperm hmBytes)) hok

/-- `ac_check_bytes` satisfies `checkBytesSpec`. -/
public theorem ac_check_bytes_wp (Γ : Env)
    (hMode0 : Γ.Has "ac_check_mode0" mode0Spec)
    (hMode1 : Γ.Has "ac_check_mode1" mode1Spec) :
    ∀ xs m Q X, checkBytesSpec xs m Q X → Func.wp Γ ac_check_bytes_body xs m Q X := by
  rintro ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hplen, hclen, hwlen, hpbLt, hcbLt, hwbLt, hQ⟩
  change BitVec 64 at prob plen cert clen work wlen
  have herr0 : Q (0#64, ()) mem :=
    hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => absurd h (by decide))
  unfold Func.wp ac_check_bytes_body
  fbranch hT1 hpA; · c0_hsteps; exact herr0
  fbranch hT2 hcA; · c0_hsteps; exact herr0
  fbranch hT3 hwA; · c0_hsteps; exact herr0
  have hpMod := toNat_mod4_of_and3 plen hpA
  have hpShr := toNat_shr2 plen
  have hcShr := toNat_shr2 clen
  have hwMod := toNat_mod16_of_and15 wlen hwA
  have hwShr := toNat_shr4 wlen
  obtain ⟨ps, cs, s0, s1, s2, s3, hpsLen, hpsBytes, hcsLen, hcsBytes,
    hs0, hs1, hs2, hs3, hmSplit⟩ :=
    check_bytes_setup hm hplen hclen hwlen hpbLt hcbLt hwbLt hpA hcA hwA
  let capNat := (wlen >>> (4 : BitVec 64)).toNat
  have hcapLt58 : capNat < 2 ^ 58 := by dsimp only [capNat]; omega
  have hcsLt58 : cs.length < 2 ^ 58 := by
    have h1 := congrArg List.length hcsBytes
    have h2 : (bytesOf (t := i32) cs).length = 4 * cs.length := by
      simpa [Ty.bytes, Ty.size, i32] using bytesOf_length (t := i32) cs
    omega
  have hw16Eq : 16 * capNat = wb.length := by dsimp only [capNat]; omega
  clear hm
  fbranch hT4 hpSmall; · c0_hsteps; exact herr0
  fbranch hT5 hpBig; · c0_hsteps; exact herr0
  fbranch hT6 hcapSmall; · c0_hsteps; exact herr0
  have hp5 : 5 ≤ ps.length := by
    have h0 : 5 ≤ (plen >>> (2 : BitVec 64)).toNat := hpSmall
    omega
  have hpLt32 : ps.length < 2 ^ 32 := by
    have h1 : (plen >>> (2 : BitVec 64)).toNat ≤ 1073741823 := hpBig
    omega
  have hpLt60 : ps.length < 2 ^ 60 := Nat.lt_trans hpLt32 (by decide)
  c0_hstraight
  refine wp_load_array (t := i32) (xs := ps) (i := 0) i32_bytes_le_pow64
    (addr_mul4_imm prob 0 (by decide)) (by omega) (by fperm hmSplit) ?_
  fbranch _hmagic_bad hp0_eq
  · c0_hsteps; exact herr0
  c0_hstraight
  refine wp_load_array (t := i32) (xs := ps) (i := 1) i32_bytes_le_pow64
    (addr_mul4_imm prob 1 (by decide)) (by omega) (by fperm hmSplit) ?_
  c0_hstraight
  refine wp_load_array (t := i32) (xs := ps) (i := 2) i32_bytes_le_pow64
    (addr_mul4_imm prob 2 (by decide)) (by omega) (by fperm hmSplit) ?_
  fbranch _hfl_bad hfl_ok
  · c0_hsteps; exact herr0
  have hp0Opt : ps[0]? = some (BitVec.ofNat 32 acMagic) := by
    rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hp0_eq
  fbranch hmode0 _hmode_ne0
  · fbranch _hcw_bad hcw0
    · c0_hsteps; exact herr0
    c0_hstraight
    refine wp_load_array (t := i32) (xs := ps) (i := 3) i32_bytes_le_pow64
      (addr_mul4_imm prob 3 (by decide)) (by omega) (by fperm hmSplit) ?_
    fbranch _hp3_bad hp3_eq0
    · c0_hsteps; exact herr0
    have hp1Opt0 : ps[1]? = some 0#32 := by
      rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hmode0
    have hp3Opt0 : ps[3]? = some 0#32 := by
      rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hp3_eq0
    c0_hstraight
    apply wp_call_of_spec
    apply hMode0
    dsimp only [mode0Spec, vals, Tup.map, Arg.val]
    refine ⟨ps, s0, s1, s2, s3, array (t := i32) cert cs ⋆ R, by fperm hmSplit,
      hpsLen.symm, hp5, hpLt32, hs0, hs1, hs2, hs3, hcapLt58, hp0Opt, hp1Opt0,
      List.getElem?_eq_getElem (by omega), hp3Opt0,
      fun r0 s0' s1' s2' s3' ml0 hs0' hs1' hs2' hs3' hr0_01 hm0 hvalid0 => ?_⟩
    c0_hsteps
    exact check_bytes_finish hpsBytes hcsBytes hpbLt hcbLt hw16Eq hcapLt58
      hs0' hs1' hs2' hs3' hr0_01 (by fperm hm0)
      (fun hr1 => ⟨ps, hpsBytes, Or.inl (hvalid0 hr1)⟩) hQ
  · fbranch hmode1 _hmode_other
    · have hp1Opt1 : ps[1]? = some 1#32 := by
        rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hmode1
      c0_hstraight
      apply wp_call_of_spec
      apply hMode1
      dsimp only [mode1Spec, vals, Tup.map, Arg.val]
      refine ⟨ps, cs, s0, s1, s2, s3, R, hmSplit, hpsLen.symm, hcsLen.symm, hp5, hpLt32,
        hcsLt58, hs0, hs1, hs2, hs3, hcapLt58, hp0Opt, hp1Opt1,
        fun r1 s0' s1' s2' s3' ml1 hs0' hs1' hs2' hs3' hr1_01 hm1 hvalid1 => ?_⟩
      c0_hsteps
      exact check_bytes_finish hpsBytes hcsBytes hpbLt hcbLt hw16Eq hcapLt58
        hs0' hs1' hs2' hs3' hr1_01 (by fperm hm1)
        (fun hr1 => ⟨ps, hpsBytes, Or.inr (hvalid1 hr1)⟩) hQ
    · c0_hsteps; exact herr0

/-- Contract environment binding all 15 functions of `ac_module`. -/
@[expose] public def acEnv : Env
  | "ac_copy_u32", [.bits 64, .bits 64, .bits 64], [.bits 64] => copySpec
  | "ac_flatten_rpn",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => flattenRpnSpec
  | "ac_erase0", [.bits 64, .bits 64], [.bits 64] => erase0Spec
  | "ac_merge_run",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mergeRunSpec
  | "ac_merge_pass", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mergePassSpec
  | "ac_sort_u32", [.bits 64, .bits 64, .bits 64], [.bits 64] => sortSpec
  | "ac_erase_dup", [.bits 64, .bits 64], [.bits 64] => eraseDupSpec
  | "ac_norm_seq", [.bits 64, .bits 64, .bits 64, .bits 32], [.bits 64] => normSeqSpec
  | "ac_seq_eq", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => seqEqSpec
  | "ac_scan_hyps",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => scanHypsSpec
  | "ac_build_framed",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => buildFramedSpec
  | "ac_check_mode0",
      [.bits 64, .bits 64, .bits 32, .bits 64, .bits 64], [.bits 64] => mode0Spec
  | "ac_step_mode1",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => stepMode1Spec
  | "ac_check_mode1",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mode1Spec
  | "ac_check_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkBytesSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem ac_module_acyclic : ac_module.checkAcyclic = true := by t_kernel_rfl

/-- Every function of `ac_module` is well formed and satisfies its contract. -/
public theorem acModule_ok : ModuleOk acEnv ac_module := by
  refine Module.moduleOk_of_checkAcyclic ac_module_acyclic (fun fn hfn => ?_)
    (fun fn hfn => ?_)
  · simp only [ac_module, ac_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact ac_copy_u32_wf
    · exact ac_flatten_rpn_wf
    · exact ac_erase0_wf
    · exact ac_merge_run_wf
    · exact ac_merge_pass_wf
    · exact ac_sort_u32_wf
    · exact ac_erase_dup_wf
    · exact ac_norm_seq_wf
    · exact ac_seq_eq_wf
    · exact ac_scan_hyps_wf
    · exact ac_build_framed_wf
    · exact ac_check_mode0_wf
    · exact ac_step_mode1_wf
    · exact ac_check_mode1_wf
    · exact ac_check_bytes_wf
  · simp only [ac_module, ac_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact ac_copy_u32_wp acEnv
    · exact ac_flatten_rpn_wp acEnv
    · exact ac_erase0_wp acEnv
    · exact ac_merge_run_wp acEnv
    · exact ac_merge_pass_wp acEnv (fun _ _ _ _ h => h)
    · exact ac_sort_u32_wp acEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact ac_erase_dup_wp acEnv
    · exact ac_norm_seq_wp acEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact ac_seq_eq_wp acEnv
    · exact ac_scan_hyps_wp acEnv
    · exact ac_build_framed_wp acEnv (fun _ _ _ _ h => h)
    · exact ac_check_mode0_wp acEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact ac_step_mode1_wp acEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact ac_check_mode1_wp acEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact ac_check_bytes_wp acEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)

end LeanQbe.T.Examples.GrindCheckers.AC
