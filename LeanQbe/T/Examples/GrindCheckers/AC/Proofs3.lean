/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.AC.Program
import LeanQbe.T.Examples.GrindCheckers.AC.Proofs2
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit

/-!
# `GrindCheckers.AC.Proofs3`: WP proofs for `ac_check_mode1`, `ac_check_bytes`, & `ModuleOk`

Completes the WP verification (`<= std3`) of `ac_module`:
`ac_check_mode1`, `ac_check_bytes`, `acEnv`, and `acModule_ok : ModuleOk acEnv ac_module`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.AC

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Arithmetic, BitVec, & Memory Helpers -/

private theorem toNat_shr2 (x : BitVec 64) : (x >>> (2 : BitVec 64)).toNat = x.toNat / 4 := by
  change x.toNat >>> 2 = x.toNat / 4
  rw [Nat.shiftRight_eq_div_pow]

private theorem toNat_shr4 (x : BitVec 64) : (x >>> (4 : BitVec 64)).toNat = x.toNat / 16 := by
  change x.toNat >>> 4 = x.toNat / 16
  rw [Nat.shiftRight_eq_div_pow]

private theorem toNat_mod4_of_and3 (x : BitVec 64) (h : x &&& 3 = 0) : x.toNat % 4 = 0 := by
  have h1 := congrArg BitVec.toNat h
  change x.toNat &&& (2 ^ 2 - 1) = 0 at h1
  rwa [Nat.and_two_pow_sub_one_eq_mod] at h1

private theorem toNat_mod16_of_and15 (x : BitVec 64) (h : x &&& 15 = 0) : x.toNat % 16 = 0 := by
  have h1 := congrArg BitVec.toNat h
  change x.toNat &&& (2 ^ 4 - 1) = 0 at h1
  rwa [Nat.and_two_pow_sub_one_eq_mod] at h1

private theorem lt_of_ult_true {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  unfold BitVec.ult at h; exact decide_eq_true_eq.mp h

private theorem le_of_ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  unfold BitVec.ult at h; exact Nat.not_lt.mp (decide_eq_false_iff_not.mp h)

private theorem lt_of_ule_false {a b : BitVec 64} (h : a.ule b = false) : b.toNat < a.toNat := by
  unfold BitVec.ule at h; exact Nat.not_le.mp (decide_eq_false_iff_not.mp h)

private theorem toNat_ofNat_lt64 {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem ac_i32_bytes : i32.bytes ≤ 2 ^ 64 := by decide

private theorem load32_step {m : Mem 64} {p a : BitVec 64} {i : Nat}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {P : BitVec 32 → Prop}
    (hi : i < xs.length) (hm : (array (t := i32) a xs ⋆ R) m)
    (heq : p = a + BitVec.ofNat 64 (4 * i)) (hk : P xs[i]) :
    ∃ v, loadVal m i32 p = some v ∧ P v := by
  have h := loadVal_array (t := i32) ac_i32_bytes hi hm
  change loadVal m i32 (a + BitVec.ofNat 64 (4 * i)) = some xs[i] at h
  exact ⟨xs[i], heq ▸ h, hk⟩

private theorem addr_add_mul4 (base : BitVec 64) (x : BitVec 64) {k : Nat}
    (hx : x.toNat = k) (hk : k < 2 ^ 60) :
    base + x * 4 = base + BitVec.ofNat 64 (4 * k) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have h4k64 : 4 * k < 2 ^ 64 := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hk (by decide))
    (by decide : 4 * 2 ^ 60 < 2 ^ 64)
  rw [BitVec.toNat_mul, hx, show (4 : BitVec 64).toNat = 4 from rfl,
    toNat_ofNat_lt64 h4k64, Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; exact h4k64), Nat.mul_comm]

private theorem ptr_b_eq' (work cap : BitVec 64) (h : cap.toNat < 2 ^ 58) :
    work + cap * 4 = work + BitVec.ofNat 64 (4 * cap.toNat) := ptr_b_eq work cap h

private theorem ptr_tmp_eq' (work cap : BitVec 64) (h : cap.toNat < 2 ^ 58) :
    work + 2 * cap * 4 = work + BitVec.ofNat 64 (8 * cap.toNat) := ptr_tmp_eq work cap h

private theorem ptr_offs_eq' (work cap : BitVec 64) (h : cap.toNat < 2 ^ 58) :
    work + 3 * cap * 4 = work + BitVec.ofNat 64 (12 * cap.toNat) := ptr_offs_eq work cap h

private theorem sep_prob_front {P C A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R) m) : (P ⋆ (C ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep_scan_in {P C A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R) m) : (P ⋆ O ⋆ (C ⋆ A ⋆ B ⋆ T ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep_scan_out {P C A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ O ⋆ (C ⋆ A ⋆ B ⋆ T ⋆ R)) m) : (P ⋆ C ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem sep_flatA_in {P C A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R) m) : (P ⋆ A ⋆ (C ⋆ B ⋆ T ⋆ O ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep_flatA_out {P C A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ (C ⋆ B ⋆ T ⋆ O ⋆ R)) m) : (P ⋆ C ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem sep_flatB_in {P C A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R) m) : (P ⋆ B ⋆ (C ⋆ A ⋆ T ⋆ O ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep_flatB_out {P C A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ B ⋆ (C ⋆ A ⋆ T ⋆ O ⋆ R)) m) : (P ⋆ C ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem sep_normA_in {P C A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R) m) : (A ⋆ T ⋆ (P ⋆ C ⋆ B ⋆ O ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep_normA_out {P C A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ T ⋆ (P ⋆ C ⋆ B ⋆ O ⋆ R)) m) : (P ⋆ C ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem sep_normB_in {P C A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R) m) : (B ⋆ T ⋆ (P ⋆ C ⋆ A ⋆ O ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep_normB_out {P C A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ T ⋆ (P ⋆ C ⋆ A ⋆ O ⋆ R)) m) : (P ⋆ C ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem sep_cert_front {P C A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R) m) : (C ⋆ (P ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep_seqeq_in {P C A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R) m) : (A ⋆ B ⋆ (P ⋆ C ⋆ T ⋆ O ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep_mode0_in {P C A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R) m) : (P ⋆ A ⋆ B ⋆ T ⋆ O ⋆ (C ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep_mode0_out {P C A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ B ⋆ T ⋆ O ⋆ (C ⋆ R)) m) : (A ⋆ B ⋆ T ⋆ O ⋆ (P ⋆ C ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep_mode1_out {P C A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R) m) : (A ⋆ B ⋆ T ⋆ O ⋆ (P ⋆ C ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem sep_bytes_to_arr4 {P C A B T O R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ (A ⋆ B ⋆ T ⋆ O) ⋆ R) m) : (P ⋆ C ⋆ A ⋆ B ⋆ T ⋆ O ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem sep_arr_bytes_back {P C W R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ (P ⋆ C ⋆ R)) m) : (P ⋆ C ⋆ W ⋆ R) m :=
  sep_cast h (by ac_rfl)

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
  rw [← ptr_b_eq' work cap hcapLt, ← ptr_tmp_eq' work cap hcapLt,
    ← ptr_offs_eq' work cap hcapLt] at hm
  have herr : ∀ (a' b' t' o' : List (BitVec 32)) (m' : Mem 64),
      a'.length = cap.toNat → b'.length = cap.toNat →
      t'.length = cap.toNat → o'.length = cap.toNat →
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
        array (t := i32) work a' ⋆ array (t := i32) (work + cap * 4) b' ⋆
        array (t := i32) (work + 2 * cap * 4) t' ⋆
        array (t := i32) (work + 3 * cap * 4) o' ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro a' b' t' o' m' ha hb ht ho hm'
    rw [ptr_b_eq' work cap hcapLt, ptr_tmp_eq' work cap hcapLt, ptr_offs_eq' work cap hcapLt] at hm'
    exact hQ 0#64 a' b' t' o' m' ha hb ht ho (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hpsLt60 : ps.length < 2 ^ 60 := Nat.lt_trans hpsLt (by decide)
  have hps2Get : ps.getD 2 0#32 = ps[2] := getD_eq_getElem _ _ 0#32 (by omega)
  have hps3Get : ps.getD 3 0#32 = ps[3] := getD_eq_getElem _ _ 0#32 (by omega)
  unfold Func.wp ac_check_mode1_body
  wp_unfold
  refine ⟨fun _ => herr s0 s1 s2 s3 mem hs0 hs1 hs2 hs3 hm, fun hcw => ?_⟩
  have hcsPos : 0 < cs.length := by
    have := le_of_ult_false hcw; change 1 ≤ cwords.toNat at this; omega
  refine load32_step (i := 2) (by omega) (sep_prob_front hm) (by congr 1) ?_
  refine load32_step (i := 3) (by omega) (sep_prob_front hm) (by congr 1) ?_
  refine load32_step (i := 4) (by omega) (sep_prob_front hm) (by congr 1) ?_
  have hlhs32 := (ps[4]).isLt
  have hrhsPos : ((5 : BitVec 64) + BitVec.setWidth 64 ps[4]).toNat = 5 + ps[4].toNat := by
    rw [BitVec.toNat_add, show (5 : BitVec 64).toNat = 5 from rfl, setWidth64_toNat_32,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun _ => herr s0 s1 s2 s3 mem hs0 hs1 hs2 hs3 hm, fun _ => ?_⟩
  refine ⟨fun _ => herr s0 s1 s2 s3 mem hs0 hs1 hs2 hs3 hm, fun hlhs2 => ?_⟩
  have hlhsLtP : 5 + ps[4].toNat < ps.length := by
    have h1 := lt_of_ule_false hlhs2; omega
  refine load32_step hlhsLtP (sep_prob_front hm)
    (addr_add_mul4 prob _ hrhsPos (by omega)) ?_
  have hrhs32 := (ps[5 + ps[4].toNat]).isLt
  have hhypsPos : ((5 : BitVec 64) + BitVec.setWidth 64 ps[4] + (1 : BitVec 64) +
      BitVec.setWidth 64 ps[5 + ps[4].toNat]).toNat =
      5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat := by
    have h1 : ((5 : BitVec 64) + BitVec.setWidth 64 ps[4] + (1 : BitVec 64)).toNat =
        5 + ps[4].toNat + 1 := by
      rw [BitVec.toNat_add, hrhsPos, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, h1, setWidth64_toNat_32, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun _ => herr s0 s1 s2 s3 mem hs0 hs1 hs2 hs3 hm, fun _ => ?_⟩
  refine ⟨fun _ => herr s0 s1 s2 s3 mem hs0 hs1 hs2 hs3 hm, fun hrhs2 => ?_⟩
  have hhypsLeP : 5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat ≤ ps.length := by
    have h1 := le_of_ult_false hrhs2; omega
  refine ⟨fun r ml1 => ∃ offs1 : List (BitVec 32), offs1.length = s3.length ∧
      (r.1 = 0#64 ∨ r.1 = 1#64) ∧
      (array (t := i32) prob ps ⋆ array (t := i32) (work + 3 * cap * 4) offs1 ⋆
        (array (t := i32) cert cs ⋆ array (t := i32) work s0 ⋆
          array (t := i32) (work + cap * 4) s1 ⋆
          array (t := i32) (work + 2 * cap * 4) s2 ⋆ R)) ml1 ∧
      (r.1 = 1#64 → (BitVec.setWidth 64 ps[3]).toNat ≤ s3.length ∧ ∃ posEnd,
        ScanHypsRel ps (5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat)
          posEnd (offs1.take (BitVec.setWidth 64 ps[3]).toNat)),
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hScan
    dsimp only [scanHypsSpec, vals, Tup.map, Arg.val]
    refine ⟨ps, s3, _, sep_scan_in hm, hpwords, hs3.symm, hpsLt, by omega,
      fun rScan offs1 ml1 hoffs1 hrScan01 hm1 hscanOk =>
        ⟨offs1, hoffs1, hrScan01, hm1, fun h1 => by rw [← hhypsPos]; exact hscanOk h1⟩⟩
  rintro ⟨rScan, ⟨⟩⟩ ml1 ⟨offs1, hoffs1, hrScan01, hml1, hscanOk⟩
  have hml1 := sep_scan_out hml1
  have hoffs1Len : offs1.length = cap.toNat := hoffs1.trans hs3
  wp_unfold
  refine ⟨fun _ => herr s0 s1 s2 offs1 ml1 hs0 hs1 hs2 hoffs1Len hml1, fun hscan0 => ?_⟩
  have hrScan1 : rScan = 1#64 := hrScan01.resolve_left hscan0
  obtain ⟨hnHypsCap, posEnd, hscanRel⟩ := hscanOk hrScan1
  rw [setWidth64_toNat_32, ← hps3Get] at hnHypsCap hscanRel
  have hnHypsOffs : (ps.getD 3 0#32).toNat ≤ offs1.length := by omega
  refine ⟨fun r ml2 => ∃ cur0 : List (BitVec 32), cur0.length = s0.length ∧
      (array (t := i32) prob ps ⋆ array (t := i32) work cur0 ⋆
        (array (t := i32) cert cs ⋆ array (t := i32) (work + cap * 4) s1 ⋆
          array (t := i32) (work + 2 * cap * 4) s2 ⋆
          array (t := i32) (work + 3 * cap * 4) offs1 ⋆ R)) ml2 ∧
      (r.1 ≠ 18446744073709551615#64 → ∃ vars : List (BitVec 32),
        0 < r.1.toNat ∧ r.1.toNat ≤ cap.toNat ∧
        rpnFlatRun (slice32 ps 5 ps[4].toNat) = some (1, vars) ∧
        cur0.take r.1.toNat = vars),
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hFlat
    dsimp only [flattenRpnSpec, vals, Tup.map, Arg.val]
    refine ⟨ps, s0, _, sep_flatA_in hml1, ?_, Nat.zero_le _, by omega, hpsLt60, by omega,
      fun r os' m' hos' hm' hok => ⟨os', hos', hm', fun h => by
        simpa only [show (0 : BitVec 64).toNat = 0 from rfl,
          show (5 : BitVec 64).toNat = 5 from rfl, setWidth64_toNat_32,
          List.take_zero, List.nil_append] using hok h⟩⟩
    rw [show (5 : BitVec 64).toNat = 5 from rfl, setWidth64_toNat_32]; omega
  rintro ⟨curLen0, ⟨⟩⟩ ml2 ⟨cur0, hcur0, hm2, hcur0Res⟩
  have hml2 := sep_flatA_out hm2
  have hcur0Len : cur0.length = cap.toNat := hcur0.trans hs0
  wp_unfold
  refine ⟨fun _ => herr cur0 s1 s2 offs1 ml2 hcur0Len hs1 hs2 hoffs1Len hml2, fun hclFail => ?_⟩
  obtain ⟨va, hcur0Gt, hcur0Le, hflA, hcur0Tk⟩ := hcur0Res hclFail
  dsimp only at hcur0Gt hcur0Le hcur0Tk
  refine ⟨fun r ml3 => ∃ cur1 tmp1 : List (BitVec 32),
      cur1.length = cur0.length ∧ tmp1.length = s2.length ∧
      1 ≤ r.1.toNat ∧ r.1.toNat ≤ curLen0.toNat ∧
      NormRel ps[2] (cur1.take r.1.toNat) (cur0.take curLen0.toNat) ∧
      (array (t := i32) work cur1 ⋆ array (t := i32) (work + 2 * cap * 4) tmp1 ⋆
        (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
          array (t := i32) (work + cap * 4) s1 ⋆
          array (t := i32) (work + 3 * cap * 4) offs1 ⋆ R)) ml3,
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hNorm
    dsimp only [normSeqSpec, vals, Tup.map, Arg.val]
    refine ⟨cur0, s2, _, sep_normA_in hml2, hcur0Gt, by omega, by omega, by omega, by omega,
      fun r as' ts' m' ha' ht' hge hle hn hm' => ⟨as', ts', ha', ht', hge, hle, hn, hm'⟩⟩
  rintro ⟨curLen1, ⟨⟩⟩ ml3 ⟨cur1, tmp1, hcur1, htmp1, hcur1Ge, hcur1Le, hnCur0, hm3⟩
  dsimp only at hcur1Ge hcur1Le hnCur0
  have hml3 := sep_normA_out hm3
  rw [hcur0Tk] at hnCur0
  have hcur1Len : cur1.length = cap.toNat := hcur1.trans hcur0Len
  have htmp1Len : tmp1.length = cap.toNat := htmp1.trans hs2
  wp_unfold
  refine load32_step (i := 0) (by omega) (sep_cert_front hml3) (by congr 1) ?_
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (curLen, cpos, s, ()) mlL => ∃ (curL candL tmpL : List (BitVec 32)),
      curL.length = cap.toNat ∧ candL.length = cap.toNat ∧ tmpL.length = cap.toNat ∧
      1 ≤ curLen.toNat ∧ curLen.toNat ≤ cap.toNat ∧
      ChainStepsRel ps (ps.getD 2 0#32) (offs1.take (ps.getD 3 0#32).toNat)
        (cur1.take curLen1.toNat) (curL.take curLen.toNat) ∧
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
        array (t := i32) work curL ⋆
        array (t := i32) (work + cap * 4) candL ⋆
        array (t := i32) (work + 2 * cap * 4) tmpL ⋆
        array (t := i32) (work + 3 * cap * 4) offs1 ⋆ R) mlL)
    (fun (_, _, s, ()) _ => cs[0].toNat - s.toNat)
    (fun JL hJL => ?_) (fun JL (curLen, cpos, s, ()) mlL hiL ihL => ?_)
  · wp_unfold
    exact hJL (curLen1, 1#64, 0#64, ()) ml3
      ⟨cur1, s1, tmp1, hcur1Len, hs1, htmp1Len, hcur1Ge, by omega, ChainStepsRel.refl, hml3⟩
  · rcases hiL with ⟨curL, candL, tmpL, hcurL, hcandL, htmpL, hcurGe, hcurLe, hchain, hmlL⟩
    wp_unfold
    refine ⟨fun hsLt => ?_, fun _ => ?_⟩
    · have hsLtNat : s.toNat < cs[0].toNat := by
        have := lt_of_ult_true hsLt; rwa [setWidth64_toNat_32] at this
      refine ⟨fun _ => herr curL candL tmpL offs1 mlL hcurL hcandL htmpL hoffs1Len hmlL,
        fun hcposOv => ?_⟩
      have hcposLe : cpos.toNat ≤ cwords.toNat := le_of_ult_false hcposOv
      refine ⟨fun _ => herr curL candL tmpL offs1 mlL hcurL hcandL htmpL hoffs1Len hmlL,
        fun hcposRem => ?_⟩
      have hcpos3 : cpos.toNat + 3 < cs.length := by
        have hrem := le_of_ult_false hcposRem
        rw [BitVec.toNat_sub] at hrem
        have h1 : (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 = cwords.toNat - cpos.toNat := by
          omega
        change 4 ≤ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 at hrem
        rw [h1] at hrem; omega
      have hcp2 : (cpos + (2 : BitVec 64)).toNat = cpos.toNat + 2 := by
        rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hcp3 : (cpos + (3 : BitVec 64)).toNat = cpos.toNat + 3 := by
        rw [BitVec.toNat_add, show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
      refine load32_step (i := cpos.toNat + 2) (by omega) (sep_cert_front hmlL)
        (addr_add_mul4 cert _ hcp2 (by omega)) ?_
      refine load32_step (i := cpos.toNat + 3) (by omega) (sep_cert_front hmlL)
        (addr_add_mul4 cert _ hcp3 (by omega)) ?_
      have hpre32 := (cs[cpos.toNat + 2]).isLt
      have hsuf32 := (cs[cpos.toNat + 3]).isLt
      refine ⟨fun _ => herr curL candL tmpL offs1 mlL hcurL hcandL htmpL hoffs1Len hmlL,
        fun hpreOv => ?_⟩
      refine ⟨fun _ => herr curL candL tmpL offs1 mlL hcurL hcandL htmpL hoffs1Len hmlL,
        fun hsufOv => ?_⟩
      have hcSum : cpos.toNat + 4 + cs[cpos.toNat + 2].toNat +
          cs[cpos.toNat + 3].toNat < 2 ^ 60 := by
        have h1 := le_of_ult_false hpreOv; rw [setWidth64_toNat_32] at h1
        have h2 := le_of_ult_false hsufOv; rw [setWidth64_toNat_32] at h2; omega
      have hcpEnd : (cpos + (4 : BitVec 64) + BitVec.setWidth 64 cs[cpos.toNat + 2] +
          BitVec.setWidth 64 cs[cpos.toNat + 3]).toNat =
          cpos.toNat + 4 + cs[cpos.toNat + 2].toNat + cs[cpos.toNat + 3].toNat := by
        simpa only [setWidth64_toNat_32] using
          mode1_cpos_add_toNat cpos (BitVec.setWidth 64 cs[cpos.toNat + 2])
            (BitVec.setWidth 64 cs[cpos.toNat + 3])
            (by rw [setWidth64_toNat_32, setWidth64_toNat_32]; omega)
      refine ⟨fun _ => herr curL candL tmpL offs1 mlL hcurL hcandL htmpL hoffs1Len hmlL,
        fun hcEndOv => ?_⟩
      have hcEnd : cpos.toNat + 4 + (cs.getD (cpos.toNat + 2) 0#32).toNat +
          (cs.getD (cpos.toNat + 3) 0#32).toNat ≤ cs.length := by
        have h1 := le_of_ult_false hcEndOv; rw [hcpEnd] at h1
        rw [getD_eq_getElem _ _ 0#32 (by omega), getD_eq_getElem _ _ 0#32 (by omega)]; omega
      rw [ptr_b_eq' work cap hcapLt, ptr_tmp_eq' work cap hcapLt,
        ptr_offs_eq' work cap hcapLt] at hmlL
      refine ⟨fun r mlS => ∃ cur2 cand2 tmp2 : List (BitVec 32),
          cur2.length = cap.toNat ∧ cand2.length = cap.toNat ∧ tmp2.length = cap.toNat ∧
          (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
            array (t := i32) work cur2 ⋆
            array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) cand2 ⋆
            array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) tmp2 ⋆
            array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) offs1 ⋆ R) mlS ∧
          (r.1 ≠ 0#64 → 1 ≤ r.1.toNat ∧ r.1.toNat ≤ cap.toNat ∧
            ∀ cur0 : List (BitVec 32),
              ChainStepsRel ps (ps.getD 2 0#32) (offs1.take (ps.getD 3 0#32).toNat)
                cur0 (curL.take curLen.toNat) →
              ChainStepsRel ps (ps.getD 2 0#32) (offs1.take (ps.getD 3 0#32).toNat)
                cur0 (cur2.take r.1.toNat)),
        X, ?_, ?_, fun _ _ _ _ h => h⟩
      · apply hStep
        dsimp only [stepMode1Spec, vals, Tup.map, Arg.val]
        exact ⟨ps, cs, curL, candL, tmpL, offs1, _, posEnd, R, hmlL,
          hps5, hpsLt, hcsLt, hcurL, hcandL, htmpL, hoffs1Len, hcapLt, hcurGe, hcurLe,
          hnHypsOffs, hscanRel, hcpos3, hcEnd,
          fun r c' b' t' m' hc' hb' ht' hm' hok => ⟨c', b', t', hc', hb', ht', hm', hok⟩⟩
      rintro ⟨curNext, ⟨⟩⟩ mlS ⟨cur2, cand2, tmp2, hcur2, hcand2, htmp2, hmS, hstepRes⟩
      rw [← ptr_b_eq' work cap hcapLt, ← ptr_tmp_eq' work cap hcapLt,
        ← ptr_offs_eq' work cap hcapLt] at hmS
      wp_unfold
      refine ⟨fun _ => herr cur2 cand2 tmp2 offs1 mlS hcur2 hcand2 htmp2 hoffs1Len hmS,
        fun hcn0 => ?_⟩
      obtain ⟨hcn1, hcnCap, hchStep⟩ := hstepRes hcn0
      dsimp only at hcn1 hcnCap hchStep
      have hs1Nat : (s + 1).toNat = s.toNat + 1 := by
        have := (cs[0]).isLt
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact ihL (curNext, cpos + (4 : BitVec 64) + BitVec.setWidth 64 cs[cpos.toNat + 2] +
          BitVec.setWidth 64 cs[cpos.toNat + 3], s + 1, ()) mlS
        (by dsimp only; rw [hs1Nat]; omega)
        ⟨cur2, cand2, tmp2, hcur2, hcand2, htmp2, hcn1, hcnCap, hchStep _ hchain, hmS⟩
    · refine ⟨fun r mlF1 => ∃ candF1 : List (BitVec 32), candF1.length = candL.length ∧
          (array (t := i32) prob ps ⋆ array (t := i32) (work + cap * 4) candF1 ⋆
            (array (t := i32) cert cs ⋆ array (t := i32) work curL ⋆
              array (t := i32) (work + 2 * cap * 4) tmpL ⋆
              array (t := i32) (work + 3 * cap * 4) offs1 ⋆ R)) mlF1 ∧
          (r.1 ≠ 18446744073709551615#64 → ∃ vars : List (BitVec 32),
            0 < r.1.toNat ∧ r.1.toNat ≤ cap.toNat ∧
            rpnFlatRun (slice32 ps (5 + ps[4].toNat + 1) ps[5 + ps[4].toNat].toNat) =
              some (1, vars) ∧
            candF1.take r.1.toNat = vars),
        X, ?_, ?_, fun _ _ _ _ h => h⟩
      · apply hFlat
        dsimp only [flattenRpnSpec, vals, Tup.map, Arg.val]
        refine ⟨ps, candL, _, sep_flatB_in hmlL, ?_, Nat.zero_le _, by omega, hpsLt60,
          by omega, fun r os' m' hos' hm' hok => ⟨os', hos', hm', fun h => by
            simpa only [show (0 : BitVec 64).toNat = 0 from rfl, BitVec.toNat_add, hrhsPos,
              show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega : 5 + ps[4].toNat + 1 < 2 ^ 64),
              setWidth64_toNat_32, List.take_zero, List.nil_append] using hok h⟩⟩
        have h51 : ((5 : BitVec 64) + BitVec.setWidth 64 ps[4] + (1 : BitVec 64)).toNat =
            5 + ps[4].toNat + 1 := by
          rw [BitVec.toNat_add, hrhsPos, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        rw [h51, setWidth64_toNat_32]; exact hhypsLeP
      rintro ⟨rlen0, ⟨⟩⟩ mlF1 ⟨candF1, hcandF1, hmF1, hrlen0Res⟩
      have hmlF1 := sep_flatB_out hmF1
      have hcandF1Len : candF1.length = cap.toNat := hcandF1.trans hcandL
      wp_unfold
      refine ⟨fun _ => herr curL candF1 tmpL offs1 mlF1 hcurL hcandF1Len htmpL hoffs1Len hmlF1,
        fun hrlFail => ?_⟩
      obtain ⟨vb, hr0Gt, hr0Le, hflB', hcandF1Tk⟩ := hrlen0Res hrlFail
      dsimp only at hr0Gt hr0Le hcandF1Tk
      refine ⟨fun r mlF2 => ∃ candF2 tmpF : List (BitVec 32),
          candF2.length = candF1.length ∧ tmpF.length = tmpL.length ∧
          1 ≤ r.1.toNat ∧ r.1.toNat ≤ rlen0.toNat ∧
          NormRel ps[2] (candF2.take r.1.toNat) (candF1.take rlen0.toNat) ∧
          (array (t := i32) (work + cap * 4) candF2 ⋆
            array (t := i32) (work + 2 * cap * 4) tmpF ⋆
            (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
              array (t := i32) work curL ⋆
              array (t := i32) (work + 3 * cap * 4) offs1 ⋆ R)) mlF2,
        X, ?_, ?_, fun _ _ _ _ h => h⟩
      · apply hNorm
        dsimp only [normSeqSpec, vals, Tup.map, Arg.val]
        refine ⟨candF1, tmpL, _, sep_normB_in hmlF1, hr0Gt, by omega, by omega, by omega,
          by omega, fun r as' ts' m' ha' ht' hge hle hn hm' =>
            ⟨as', ts', ha', ht', hge, hle, hn, hm'⟩⟩
      rintro ⟨rlen1, ⟨⟩⟩ mlF2 ⟨candF2, tmpF, hcandF2, htmpF, _, hr1Le, hnB, hmF2⟩
      dsimp only at hr1Le hnB
      have hmlF2 := sep_normB_out hmF2
      have hcandF2Len : candF2.length = cap.toNat := hcandF2.trans hcandF1Len
      have htmpFlen : tmpF.length = cap.toNat := htmpF.trans htmpL
      refine ⟨Q, X, ?_, fun ⟨rFinal, ⟨⟩⟩ m' h => by wp_unfold; exact h, fun _ _ _ _ h => h⟩
      apply hSeqEq
      dsimp only [seqEqSpec, vals, Tup.map, Arg.val]
      refine ⟨curL, candF2, _, sep_seqeq_in hmlF2, by omega, by omega, by omega, by omega,
        fun rFinal hrF01 hrFinalEq => ?_⟩
      rw [ptr_b_eq' work cap hcapLt, ptr_tmp_eq' work cap hcapLt,
        ptr_offs_eq' work cap hcapLt] at hmlF2
      refine hQ rFinal curL candF2 tmpF offs1 mlF2 hcurL hcandF2Len htmpFlen hoffs1Len
        hrF01 hmlF2 (fun hr1 => ?_)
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
    sep_bytes_to_arr4 hm⟩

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
  exact hQ r wb' ml (hwb'Len.trans hw16Eq) hr01 (sep_arr_bytes_back hmBytes) hok

/-- `ac_check_bytes` satisfies `checkBytesSpec`. -/
public theorem ac_check_bytes_wp (Γ : Env)
    (hMode0 : Γ.Has "ac_check_mode0" mode0Spec)
    (hMode1 : Γ.Has "ac_check_mode1" mode1Spec) :
    ∀ xs m Q X, checkBytesSpec xs m Q X → Func.wp Γ ac_check_bytes_body xs m Q X := by
  rintro ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hplen, hclen, hwlen, hpbLt, hcbLt, hwbLt, hQ⟩
  have herr0 : Q (0#64, ()) mem :=
    hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => absurd h (by decide))
  unfold Func.wp ac_check_bytes_body
  wp_unfold
  refine ⟨fun _ => herr0, fun hpA => ?_⟩
  refine ⟨fun _ => herr0, fun hcA => ?_⟩
  refine ⟨fun _ => herr0, fun hwA => ?_⟩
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
  refine ⟨fun _ => herr0, fun hpSmall => ?_⟩
  refine ⟨fun _ => herr0, fun hpBig => ?_⟩
  refine ⟨fun _ => herr0, fun hcapSmall => ?_⟩
  have hp5 : 5 ≤ ps.length := by
    have := le_of_ult_false hpSmall
    change 5 ≤ (plen >>> (2 : BitVec 64)).toNat at this; omega
  have hpLt32 : ps.length < 2 ^ 32 := by
    have := le_of_ult_false hpBig
    change (plen >>> (2 : BitVec 64)).toNat ≤ 1073741823 at this; omega
  refine load32_step (i := 0) (by omega) (sep_prob_front hmSplit) (by congr 1) ?_
  refine ⟨fun _ => herr0, fun hp0Eq => ?_⟩
  have hp0Opt : ps[0]? = some (BitVec.ofNat 32 acMagic) := by
    rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hp0Eq
  refine load32_step (i := 1) (by omega) (sep_prob_front hmSplit) (by congr 1) ?_
  refine load32_step (i := 2) (by omega) (sep_prob_front hmSplit) (by congr 1) ?_
  refine ⟨fun _ => herr0, fun _ => ?_⟩
  refine ⟨fun hmode0 => ?_, fun _ => ⟨fun hmode1 => ?_, fun _ => herr0⟩⟩
  · have hp1Opt0 : ps[1]? = some 0#32 := by
      rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hmode0
    refine ⟨fun _ => herr0, fun hcz => ?_⟩
    refine load32_step (i := 3) (by omega) (sep_prob_front hmSplit) (by congr 1) ?_
    refine ⟨fun _ => herr0, fun hp3z => ?_⟩
    have hp3Opt0 : ps[3]? = some 0#32 := by
      rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hp3z
    refine ⟨Q, X, ?_, fun ⟨r0, ⟨⟩⟩ m' h => by wp_unfold; exact h, fun _ _ _ _ h => h⟩
    apply hMode0
    dsimp only [mode0Spec, vals, Tup.map, Arg.val]
    refine ⟨ps, s0, s1, s2, s3, _, sep_mode0_in hmSplit, hpsLen.symm, hp5, hpLt32,
      hs0, hs1, hs2, hs3, hcapLt58, hp0Opt, hp1Opt0,
      List.getElem?_eq_getElem (by omega), hp3Opt0,
      fun r0 s0' s1' s2' s3' ml0 hs0' hs1' hs2' hs3' hr0_01 hm0 hvalid0 => ?_⟩
    exact check_bytes_finish hpsBytes hcsBytes hpbLt hcbLt hw16Eq hcapLt58
      hs0' hs1' hs2' hs3' hr0_01 (sep_mode0_out hm0)
      (fun hr1 => ⟨ps, hpsBytes, Or.inl (hvalid0 hr1)⟩) hQ
  · have hp1Opt1 : ps[1]? = some 1#32 := by
      rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hmode1
    refine ⟨Q, X, ?_, fun ⟨r1, ⟨⟩⟩ m' h => by wp_unfold; exact h, fun _ _ _ _ h => h⟩
    apply hMode1
    dsimp only [mode1Spec, vals, Tup.map, Arg.val]
    refine ⟨ps, cs, s0, s1, s2, s3, R, hmSplit, hpsLen.symm, hcsLen.symm, hp5, hpLt32, hcsLt58,
      hs0, hs1, hs2, hs3, hcapLt58, hp0Opt, hp1Opt1,
      fun r1 s0' s1' s2' s3' ml1 hs0' hs1' hs2' hs3' hr1_01 hm1 hvalid1 => ?_⟩
    exact check_bytes_finish hpsBytes hcsBytes hpbLt hcbLt hw16Eq hcapLt58
      hs0' hs1' hs2' hs3' hr1_01 (sep_mode1_out hm1)
      (fun hr1 => ⟨ps, hpsBytes, Or.inr (hvalid1 hr1)⟩) hQ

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
