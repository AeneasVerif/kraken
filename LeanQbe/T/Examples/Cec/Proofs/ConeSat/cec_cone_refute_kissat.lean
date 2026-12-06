/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_cone_refute_kissat
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_cone_dimacs_bytes
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_write_cone_dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_solve_bytes
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_init_kitten
public import LeanQbe.T.Examples.Cec.Src.ConeSat
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.CnfBridge
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `cec_cone_refute_kissat` (`Cec.Proofs.ConeSat.cec_cone_refute_kissat`)

Proves `cec_cone_refute_kissat_wp` (`Γ`-parametric `Func.wp` soundness for
`cec_cone_refute_kissat`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## Pure Byte-Bound Helpers -/

private theorem decLenNat_le_10 {n : Nat} (hn : n < 2 ^ 32) : decLenNat n ≤ 10 := by
  have h10 : ∀ d n : Nat, n < 10 ^ d → 1 ≤ d → decLenNat n ≤ d := by
    intro d
    induction d with
    | zero => intro _ _ hd; omega
    | succ d ih =>
      intro n hlt hd
      unfold decLenNat
      split
      · exact hd
      · have hd1 : 1 ≤ d := by
          cases d with
          | zero => simp at hlt; omega
          | succ _ => omega
        have hdiv : n / 10 < 10 ^ d :=
          Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ, Nat.mul_comm] at hlt)
        have := ih (n / 10) hdiv hd1
        omega
  exact h10 10 n (by omega) (by decide)

private theorem litBytesNat_le_12 {loc : Nat} (hloc : loc < 2 ^ 32) :
    litBytesNat loc ≤ 12 := by
  unfold litBytesNat
  have hd : decLenNat (loc / 2 + 1) ≤ 10 := decLenNat_le_10 (by omega)
  split <;> omega

private theorem coneDimacsLenNat_lt64 {s : CecCtxState} {newW : List (BitVec 64)}
    {n2l l2n cone : List (BitVec 32)} {lhs rhs : UInt32} {nCone nv : Nat}
    (hinv : ConeAssignedInv s newW n2l l2n cone lhs rhs nCone nv) :
    coneDimacsLenNat newW n2l cone lhs rhs nCone nv < 2 ^ 64 := by
  rcases hinv with ⟨hcap_bd, hncone_le, hlhs_ge2, hpm, hgates, hmap, hmap_lhs, hmap_rhs, hnv_pos⟩
  have hnv_le_cap : nv ≤ s.new_cap.toNat := Nat.le_trans hpm.2.2.1 hpm.2.2.2.1
  have hnew_len_le : s.new_len.toNat ≤ s.new_cap.toNat := hpm.2.2.2.1
  have hbound : cecMaxNodesNat + 4 * cecMaxOutNat < 100000000 := by decide
  have hnv_lt : nv < 2 ^ 32 := by omega
  have hhdr1 : decLenNat nv ≤ 10 := decLenNat_le_10 hnv_lt
  have hhdr2 : decLenNat (3 * nCone + (if rhs.toNat ≤ 1 then 1 else 2)) ≤ 10 :=
    decLenNat_le_10 (by split <;> omega)
  let stepFn : Nat → Nat → Nat := fun acc i =>
    let nd := (cone[i]?.getD 0#32).toNat
    let (l0, l1) := decodeGate64 (newW[nd]?.getD 0#64)
    let oLoc := ((n2l[nd]?.getD 0#32).toNat) * 2
    let aLoc := (mapLocalLit n2l l0).toNat
    let bLoc := (mapLocalLit n2l l1).toNat
    acc +
      litBytesNat (oLoc ^^^ 1) + litBytesNat aLoc + 2 +
      litBytesNat (oLoc ^^^ 1) + litBytesNat bLoc + 2 +
      litBytesNat oLoc + litBytesNat (aLoc ^^^ 1) + litBytesNat (bLoc ^^^ 1) + 2
  have hfold : ∀ k, k ≤ nCone → (List.range k).foldl stepFn 0 ≤ 120 * k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hih := ih (Nat.le_of_succ_le hk)
      obtain ⟨nd, l0, l1, hci, hwg, ⟨vo, hn2l_o, hvo⟩, _, _⟩ := hmap k hk
      have ho_lt : vo.toNat * 2 < 2 ^ 32 := by omega
      have ha_lt : (mapLocalLit n2l l0).toNat < 2 ^ 32 := UInt32.toNat_lt _
      have hb_lt : (mapLocalLit n2l l1).toNat < 2 ^ 32 := UInt32.toNat_lt _
      have hox_lt : vo.toNat * 2 ^^^ 1 < 2 ^ 32 := Nat.xor_lt_two_pow ho_lt (by decide)
      have hax_lt : (mapLocalLit n2l l0).toNat ^^^ 1 < 2 ^ 32 :=
        Nat.xor_lt_two_pow ha_lt (by decide)
      have hbx_lt : (mapLocalLit n2l l1).toNat ^^^ 1 < 2 ^ 32 :=
        Nat.xor_lt_two_pow hb_lt (by decide)
      have h1 := litBytesNat_le_12 hox_lt
      have h2 := litBytesNat_le_12 ha_lt
      have h3 := litBytesNat_le_12 hb_lt
      have h4 := litBytesNat_le_12 ho_lt
      have h5 := litBytesNat_le_12 hax_lt
      have h6 := litBytesNat_le_12 hbx_lt
      dsimp only [stepFn]
      rw [hci, Option.getD_some, hwg, Option.getD_some, decodeGate64_encodeGate64,
        hn2l_o, Option.getD_some]
      dsimp only
      have hstep_le :
          (List.range k).foldl stepFn 0 +
            litBytesNat (vo.toNat * 2 ^^^ 1) + litBytesNat (mapLocalLit n2l l0).toNat + 2 +
            litBytesNat (vo.toNat * 2 ^^^ 1) + litBytesNat (mapLocalLit n2l l1).toNat + 2 +
            litBytesNat (vo.toNat * 2) +
            litBytesNat ((mapLocalLit n2l l0).toNat ^^^ 1) +
            litBytesNat ((mapLocalLit n2l l1).toNat ^^^ 1) + 2 ≤
          120 * (k + 1) := by
        have hstep1 :
            litBytesNat (vo.toNat * 2 ^^^ 1) + litBytesNat (mapLocalLit n2l l0).toNat + 2 +
            litBytesNat (vo.toNat * 2 ^^^ 1) + litBytesNat (mapLocalLit n2l l1).toNat + 2 +
            litBytesNat (vo.toNat * 2) +
            litBytesNat ((mapLocalLit n2l l0).toNat ^^^ 1) +
            litBytesNat ((mapLocalLit n2l l1).toNat ^^^ 1) + 2 ≤ 120 := by omega
        omega
      exact hstep_le
  have hfold_n := hfold nCone (Nat.le_refl _)
  have htl : (mapLocalLit n2l lhs).toNat < 2 ^ 32 := UInt32.toNat_lt _
  have hrl : (mapLocalLit n2l rhs).toNat < 2 ^ 32 := UInt32.toNat_lt _
  have htl1 : (mapLocalLit n2l lhs).toNat ^^^ 1 < 2 ^ 32 := Nat.xor_lt_two_pow htl (by decide)
  have hrl1 : (mapLocalLit n2l rhs).toNat ^^^ 1 < 2 ^ 32 := Nat.xor_lt_two_pow hrl (by decide)
  have htlr : (mapLocalLit n2l lhs).toNat ^^^ rhs.toNat % 2 < 2 ^ 32 :=
    Nat.xor_lt_two_pow htl (by omega)
  have hbt1 := litBytesNat_le_12 htl
  have hbr1 := litBytesNat_le_12 hrl
  have hbt1x := litBytesNat_le_12 htl1
  have hbr1x := litBytesNat_le_12 hrl1
  have hbtr := litBytesNat_le_12 htlr
  by_cases hr1 : rhs.toNat ≤ 1
  · have hhdr_le : 8 + decLenNat nv + decLenNat (3 * nCone + 1) ≤ 28 := by
      have := decLenNat_le_10 (by omega : 3 * nCone + 1 < 2 ^ 32); omega
    simp only [coneDimacsLenNat, hr1, ↓reduceIte]
    change 8 + decLenNat nv + decLenNat (3 * nCone + 1) + (List.range nCone).foldl stepFn 0 +
      (litBytesNat ((mapLocalLit n2l lhs).toNat ^^^ rhs.toNat % 2) + 2) < 2 ^ 64
    omega
  · have hhdr_le : 8 + decLenNat nv + decLenNat (3 * nCone + 2) ≤ 28 := by
      have := decLenNat_le_10 (by omega : 3 * nCone + 2 < 2 ^ 32); omega
    simp only [coneDimacsLenNat, hr1, ↓reduceIte]
    change 8 + decLenNat nv + decLenNat (3 * nCone + 2) + (List.range nCone).foldl stepFn 0 +
      (litBytesNat (mapLocalLit n2l lhs).toNat + litBytesNat (mapLocalLit n2l rhs).toNat + 2 +
        litBytesNat ((mapLocalLit n2l lhs).toNat ^^^ 1) +
        litBytesNat ((mapLocalLit n2l rhs).toNat ^^^ 1) + 2) < 2 ^ 64
    omega

/-! ## `cec_cone_refute_kissat_wp` -/

/-- WP soundness proof for `cec_cone_refute_kissat` against `cecConeRefuteKissatSpec`. -/
public theorem cec_cone_refute_kissat_wp (Γ : Env)
    (hDimacsBytes : Γ.Has "cec_cone_dimacs_bytes" cecConeDimacsBytesSpec)
    (hWriteDimacs : Γ.Has "cec_write_cone_dimacs" cecWriteConeDimacsSpec)
    (hSolve : Γ.Has "kissat_solve_bytes" solveBytesSpec)
    (hInitKitten : Γ.Has "cec_init_kitten" cecInitKittenSpec) :
    ∀ xs m Q X, cecConeRefuteKissatSpec xs m Q X →
      Func.wp Γ cec_cone_refute_kissat_body xs m Q X := by
  rintro ⟨cxPtr, lhs, rhs, nCone, nv, ⟨⟩⟩ m Q X
    ⟨s, newW, n2l, l2n, cone, lits, dimBs, R,
      hcx, hdim_cap, hdim_fit, hdim_len, hsubw_le, hinv, hm, hQ⟩
  subst hcx
  let need := coneDimacsLenNat newW n2l cone
    (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat
  have hneed_lt64 : need < 2 ^ 64 := coneDimacsLenNat_lt64 hinv
  have hneed_bv : (BitVec.ofNat 64 need).toNat = need := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hneed_lt64]
  have hm_map : (coneMapMem s.work_base s newW n2l l2n cone ⋆
      (array (t := i32) s.lits_buf lits ⋆ bytesMem s.dimacs_buf dimBs ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R)) m := by
    rw [coneSatMem_eq_coneMapMem] at hm; framecalc using hm
  unfold Func.wp cec_cone_refute_kissat_body
  sym =>
    fsteps
    tactic =>
      refine LeanQbe.T.wp_call_of_spec _ _ (hDimacsBytes _ _ _ _ ?_)
      dsimp only [vals, Arg.val]
      refine ⟨s, newW, n2l, l2n, cone,
        (array (t := i32) s.lits_buf lits ⋆ bytesMem s.dimacs_buf dimBs ⋆
          cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
            (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R), hinv,
        hm_map, ?_⟩
      have hm_ctx : (Eq ((toCecCtx s).toBytes.At s.work_base) ⋆ array64 s.new_aig newW ⋆
          array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
          array (t := i32) s.cone_buf cone ⋆ array (t := i32) s.lits_buf lits ⋆
          bytesMem s.dimacs_buf dimBs ⋆
          cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
            (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m := by
        unfold coneSatMem at hm; rw [cecCtxMem_eq_At] at hm; framecalc using hm
      clear hm hm_map
      sym =>
        fsteps
        · tactic =>
            have hgt : s.dimacs_cap.toNat < need := by
              have hc : (BitVec.setWidth 64 s.dimacs_cap).toNat = s.dimacs_cap.toNat := by
                rw [BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (Nat.lt_trans s.dimacs_cap.isLt (by decide))]
              bv_omega
            have hm_orig : (coneSatMem s newW n2l l2n cone lits dimBs ⋆ R) m := by
              unfold coneSatMem; rw [cecCtxMem_eq_At]; framecalc using hm_ctx
            exact hQ false s dimBs m rfl hdim_len hm_orig (fun h => by cases h)
        · tactic =>
            have hneed_le : need ≤ s.dimacs_cap.toNat := by
              have hc : (BitVec.setWidth 64 s.dimacs_cap).toNat = s.dimacs_cap.toNat := by
                rw [BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (Nat.lt_trans s.dimacs_cap.isLt (by decide))]
              bv_omega
            have hm_wr : (coneMapMem s.work_base s newW n2l l2n cone ⋆
                bytesMem s.dimacs_buf dimBs ⋆
                (array (t := i32) s.lits_buf lits ⋆
                  cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                    (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R)) m := by
              rw [coneMapMem, cecCtxMem_eq_At]; framecalc using hm_ctx
            clear hm_ctx
            refine LeanQbe.T.wp_call_of_spec _ _ (hWriteDimacs _ _ _ _ ?_)
            dsimp only [vals, Arg.val]
            refine ⟨s, newW, n2l, l2n, cone, dimBs, need,
              (array (t := i32) s.lits_buf lits ⋆
                cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                  (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R),
              rfl, hneed_le, hdim_fit, hdim_len,
              hinv, hm_wr, ?_⟩
            intro written dimBs' m1 hwr hdim'_len hparse hm1
            subst hwr
            sym =>
              fsteps
              tactic =>
                have hm1' : (Eq ((toCecCtx s).toBytes.At s.work_base) ⋆ array64 s.new_aig newW ⋆
                    array (t := i32) s.node_to_local n2l ⋆
                    array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
                    array (t := i32) s.lits_buf lits ⋆ bytesMem s.dimacs_buf dimBs' ⋆
                    cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                      (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m1 := by
                  rw [coneMapMem, cecCtxMem_eq_At] at hm1
                  framecalc using hm1
                clear hm1
                sym =>
                  fsteps
                  tactic =>
                    let s0 : CecCtxState := { s with kitten_ok := 0#32, kitten_max_v := 0#32 }
                    let m_st := Mem.storeInt (Mem.storeInt m1 (s.work_base + 224#64) 4 (0#32).toInt)
                      (s.work_base + 228#64) 4 (0#32).toInt
                    have hsub_fit : s.work_end.toNat - s.sub_work.toNat ≤ 2 ^ 64 := by
                      have := s.work_end.isLt; omega
                    have hm1_st : (Eq ((((toCecCtx s).set_kitten_ok 0#32).set_kitten_max_v
                        0#32).toBytes.At s.work_base) ⋆
                        (array64 s.new_aig newW ⋆
                          (array (t := i32) s.node_to_local n2l ⋆
                            (array (t := i32) s.local_to_node l2n ⋆
                              (array (t := i32) s.cone_buf cone ⋆
                                (array (t := i32) s.lits_buf lits ⋆
                                  (bytesMem s.dimacs_buf dimBs' ⋆
                                    (cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                                      (s.kitten_ok != 0#32) s.kissat_hdr
                                      s.kitten_max_v.toNat ⋆ R)))))))) m_st := by
                      assumption
                    rw [toCecCtx_set_kitten_ok, toCecCtx_set_kitten_max_v,
                      ← cecCtxMem_eq_At] at hm1_st
                    have hm1_raw : (cecCtxMem s0.work_base s0 ⋆ array64 s.new_aig newW ⋆
                        array (t := i32) s.node_to_local n2l ⋆
                        array (t := i32) s.local_to_node l2n ⋆
                        array (t := i32) s.cone_buf cone ⋆
                        array (t := i32) s.lits_buf lits ⋆
                        bytesMem s.dimacs_buf dimBs' ⋆
                        region s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R) m_st := by
                      have hsub_front : (cecSubWorkMem s.sub_work
                          (s.work_end.toNat - s.sub_work.toNat)
                          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
                          (cecCtxMem s0.work_base s0 ⋆ array64 s.new_aig newW ⋆
                            array (t := i32) s.node_to_local n2l ⋆
                            array (t := i32) s.local_to_node l2n ⋆
                            array (t := i32) s.cone_buf cone ⋆
                            array (t := i32) s.lits_buf lits ⋆
                            bytesMem s.dimacs_buf dimBs' ⋆ R)) m_st := by
                        framecalc using hm1_st
                      have hreg_front := cecSubWorkMem_to_region_frame hsub_fit hsub_front
                      framecalc using hreg_front
                    let cnfBs := dimBs'.take need
                    have hc_len : cnfBs.length = need := by
                      simp only [cnfBs, List.length_take,
                        Nat.min_eq_left (by omega : need ≤ dimBs'.length)]
                    have hm1_solve : (solveBytesMem s.dimacs_buf s.sub_work cnfBs
                        (s.work_end.toNat - s.sub_work.toNat) ⋆
                        (cecCtxMem s0.work_base s0 ⋆ array64 s.new_aig newW ⋆
                          array (t := i32) s.node_to_local n2l ⋆
                          array (t := i32) s.local_to_node l2n ⋆
                          array (t := i32) s.cone_buf cone ⋆
                          array (t := i32) s.lits_buf lits ⋆
                          bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs'.drop need) ⋆ R))
                        m_st := by
                      have hsplit := bytesMem_split s.dimacs_buf dimBs'
                        (by omega : need ≤ dimBs'.length)
                      rw [hsplit] at hm1_raw
                      have hc_fit : cnfBs.length ≤ 2 ^ 64 := by omega
                      have hm1_front : (bytesMem s.dimacs_buf cnfBs ⋆
                          (cecCtxMem s0.work_base s0 ⋆ array64 s.new_aig newW ⋆
                            array (t := i32) s.node_to_local n2l ⋆
                            array (t := i32) s.local_to_node l2n ⋆
                            array (t := i32) s.cone_buf cone ⋆
                            array (t := i32) s.lits_buf lits ⋆
                            bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs'.drop need) ⋆
                            region s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R)) m_st := by
                        framecalc using hm1_raw
                      have hm1_bytes : (bytes s.dimacs_buf cnfBs ⋆
                          (cecCtxMem s0.work_base s0 ⋆ array64 s.new_aig newW ⋆
                            array (t := i32) s.node_to_local n2l ⋆
                            array (t := i32) s.local_to_node l2n ⋆
                            array (t := i32) s.cone_buf cone ⋆
                            array (t := i32) s.lits_buf lits ⋆
                            bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs'.drop need) ⋆
                            region s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R)) m_st :=
                        sep_mono (fun _ => bytesMem_to_bytes hc_fit) hm1_front
                      unfold solveBytesMem
                      framecalc using hm1_bytes
                    clear hm1' hm1_raw
                    refine LeanQbe.T.wp_call_of_spec _ _ (hSolve _ _ _ _ ?_)
                    dsimp only [vals, Arg.val]
                    refine ⟨(cnfBs, s.work_end.toNat - s.sub_work.toNat), _, ?_, hm1_solve, ?_⟩
                    · refine ⟨congrArg (BitVec.ofNat 64) hc_len.symm, ?_, ?_, ?_⟩
                      · change s.work_end - s.sub_work =
                          BitVec.ofNat 64 (s.work_end.toNat - s.sub_work.toNat)
                        apply BitVec.eq_of_toNat_eq
                        bv_omega
                      · omega
                      · have := s.work_end.isLt; omega
                    · rintro ⟨res, ⟨⟩⟩ ⟨⟩ m2 ⟨_, hres_unsat, _⟩ hm2
                      dsimp only
                      have hm2_init : (cecCtxMem s0.work_base s0 ⋆ bytesMem s0.dimacs_buf dimBs' ⋆
                          cecSubWorkRaw s0.sub_work (s0.work_end.toNat - s0.sub_work.toNat) ⋆
                          (array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
                            array (t := i32) s.local_to_node l2n ⋆
                            array (t := i32) s.cone_buf cone ⋆
                            array (t := i32) s.lits_buf lits ⋆ R)) m2 := by
                        unfold solveBytesMem at hm2
                        have h1 : ((bytesMem s.dimacs_buf cnfBs ⋆
                            cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat)) ⋆
                            (cecCtxMem s0.work_base s0 ⋆ array64 s.new_aig newW ⋆
                              array (t := i32) s.node_to_local n2l ⋆
                              array (t := i32) s.local_to_node l2n ⋆
                              array (t := i32) s.cone_buf cone ⋆
                              array (t := i32) s.lits_buf lits ⋆
                              bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs'.drop need) ⋆
                              R)) m2 :=
                          sep_mono
                            (fun _ hm =>
                              sep_mono (fun _ => bytes_to_bytesMem (by omega))
                                (sep_mono_r (fun _ => region_to_cecSubWorkRaw hsub_fit) hm))
                            hm2
                        have hback : (bytesMem s.dimacs_buf cnfBs ⋆
                            bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs'.drop need)) =
                            bytesMem s.dimacs_buf dimBs' := by
                          simpa [cnfBs] using
                            (bytesMem_split s.dimacs_buf dimBs'
                              (by omega : need ≤ dimBs'.length)).symm
                        have hm2' : (bytesMem s.dimacs_buf dimBs' ⋆
                            cecSubWorkRaw s.sub_work (s.work_end.toNat - s0.sub_work.toNat) ⋆
                            (cecCtxMem s0.work_base s0 ⋆ array64 s.new_aig newW ⋆
                              array (t := i32) s.node_to_local n2l ⋆
                              array (t := i32) s.local_to_node l2n ⋆
                              array (t := i32) s.cone_buf cone ⋆
                              array (t := i32) s.lits_buf lits ⋆ R)) m2 := by
                          have h1' : ((bytesMem s.dimacs_buf cnfBs ⋆
                              bytesMem (s.dimacs_buf + BitVec.ofNat 64 need) (dimBs'.drop need)) ⋆
                              cecSubWorkRaw s.sub_work (s.work_end.toNat - s0.sub_work.toNat) ⋆
                              (cecCtxMem s0.work_base s0 ⋆ array64 s.new_aig newW ⋆
                                array (t := i32) s.node_to_local n2l ⋆
                                array (t := i32) s.local_to_node l2n ⋆
                                array (t := i32) s.cone_buf cone ⋆
                                array (t := i32) s.lits_buf lits ⋆ R)) m2 := by
                            framecalc using h1
                          rwa [hback] at h1'
                        change (cecCtxMem s.work_base s0 ⋆ bytesMem s.dimacs_buf dimBs' ⋆
                            cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆
                            (array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
                              array (t := i32) s.local_to_node l2n ⋆
                              array (t := i32) s.cone_buf cone ⋆
                              array (t := i32) s.lits_buf lits ⋆ R)) m2
                        framecalc using hm2'
                      clear hm2 hm1_solve
                      refine LeanQbe.T.wp_call_of_spec _ _ (hInitKitten _ _ _ _ ?_)
                      dsimp only [vals, Arg.val]
                      refine ⟨s0, dimBs', _, hdim_cap, hdim_fit, hdim'_len, hsubw_le, rfl,
                        hm2_init, ?_⟩
                      intro initOk s' dimBs'' m3 hs' hdim''_len hm3 _ _
                      have hs'_eq : s' =
                          { s with
                            kissat_hdr := s'.kissat_hdr,
                            kitten_ok := s'.kitten_ok,
                            kitten_max_v := s'.kitten_max_v } := by
                        rw [hs']
                      have hm3_sat : (coneSatMem s' newW n2l l2n cone lits dimBs'' ⋆ R) m3 := by
                        have hsub_w : s0.work_end.toNat - s0.sub_work.toNat =
                            s'.work_end.toNat - s'.sub_work.toNat := by
                          rw [hs']
                        have hbuf_s : s0.dimacs_buf = s'.dimacs_buf := by rw [hs']
                        have hsubp_s : s0.sub_work = s'.sub_work := by rw [hs']
                        have hbase_s : s0.work_base = s'.work_base := by rw [hs']
                        rw [hsub_w, hbuf_s, hsubp_s] at hm3
                        rw [coneSatMem_eq_initKitten, ← hbase_s]
                        framecalc using hm3
                      sym =>
                        fsteps
                        tactic =>
                          refine hQ (res == 20#64) s' dimBs'' m3 hs'_eq hdim''_len hm3_sat ?_
                          intro hacc
                          have hres20 : res = 20#64 := by simpa using hacc
                          obtain ⟨cnf, hc_parse, hc_unsat⟩ := hres_unsat hres20
                          rw [hparse] at hc_parse
                          injection hc_parse with hcnf_eq
                          rw [← hcnf_eq] at hc_unsat
                          exact hc_unsat

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
