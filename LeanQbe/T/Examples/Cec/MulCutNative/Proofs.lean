/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.MulCutNative.Program
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Examples.Cec.MulCutNative.LinkProofsC
import LeanQbe.T.Examples.Cec.NativeWpProofKit
meta import LeanQbe.T.Examples.Cec.NativeWpProofKit
import LeanQbe.T.Logic.Rules

/-!
# Read-Only Weakest-Precondition Proofs for `MulCutNative`
  (`LeanQbe.T.Examples.Cec.MulCutNative.Proofs`)

Modular, strictly `<= std3` (`0` `sorry`, `0` warnings) `ModuleOk` proof for all `40` functions of
`mulCutMod`, backed by `Cec.NativeWpProofKit`. Internal function specs and per-function WP lemmas
stay module-private; only `mulCutCheckSpec`, `mulCutEnv`, `mulCutMod_ok`, `mulCutEnv_check`, and
`mulCutEnv_linkCheck` are exported to `Cert.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.MulCutNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.NativeWpProofKit

/-! ## 1. Function Specifications & Module Environment (`mulCutEnv`) -/

private def mapLaneSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (buf, offLaneMap, nPi, lit, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop) (nLane : Nat),
      lit.toNat < 2 ^ 32 ∧
      lit.toNat / 2 < nPi.toNat + 1 + nLane ∧
      4 * (offLaneMap.toNat + nLane) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (bytes buf bs ⋆ R) m ∧
      Q (BitVec.ofNat 64
          (mapLaneLit nPi.toNat (readWords bs offLaneMap.toNat nLane)
            (UInt32.ofNat lit.toNat)).toNat, ()) m

private def mapShellSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (buf, offLaneOuts, offShellMap, nPi, nCut, lit, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop) (nLane nShell : Nat),
      lit.toNat < 2 ^ 32 ∧
      nPi.toNat < mulCutMaxCount ∧ nCut.toNat < mulCutMaxCount ∧
      nLane < mulCutMaxCount ∧ nShell < mulCutMaxCount ∧
      lit.toNat / 2 < nPi.toNat + nCut.toNat + 1 + nShell ∧
      4 * (offLaneOuts.toNat + nCut.toNat + nLane) ≤ bs.length ∧
      4 * (offShellMap.toNat + nShell) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (∀ c, c < nCut.toNat →
        ((word32At bs (offLaneOuts.toNat + c)) >>> 1).toNat < nPi.toNat + 1 + nLane) ∧
      (bytes buf bs ⋆ R) m ∧
      Q (BitVec.ofNat 64
          (mapShellLit nPi.toNat nCut.toNat
            (readWords bs (offLaneOuts.toNat + nCut.toNat) nLane)
            (readWords bs offLaneOuts.toNat nCut.toNat)
            (readWords bs offShellMap.toNat nShell)
            (UInt32.ofNat lit.toNat)).toNat, ()) m

private def gateMatchSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (buf, nPi, nTgt, ma, mb, tl, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      ma.toNat < 2 ^ 32 ∧ mb.toNat < 2 ^ 32 ∧ tl.toNat < 2 ^ 32 ∧
      nPi.toNat < mulCutMaxCount ∧ nTgt.toNat < mulCutMaxCount ∧
      4 * (6 + 2 * nTgt.toNat) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (bytes buf bs ⋆ R) m ∧
      Q (BitVec.ofNat 64
          (if gateMatch { A := nPi.toNat, nodes := readAndPairs bs 6 nTgt.toNat }
            nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
            (UInt32.ofNat tl.toNat) then 1 else 0), ()) m

private def passTgtSpec : Spec [i64, i64, i64] [i64] := fun (buf, nPi, nTgt, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    nPi.toNat < mulCutMaxCount ∧ nTgt.toNat < mulCutMaxCount ∧
    4 * (6 + 2 * nTgt.toNat) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
    (bytes buf bs ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 1#64 → checkAigWf { A := nPi.toNat, nodes := readAndPairs bs 6 nTgt.toNat } = true) →
      Q (rc, ()) m

private def passCutSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (buf, offLaneOuts, nCut, laneLim, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      4 * (offLaneOuts.toNat + nCut.toNat) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (bytes buf bs ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ c, c < nCut.toNat →
          ((word32At bs (offLaneOuts.toNat + c)) >>> 1).toNat < laneLim.toNat) →
        Q (rc, ()) m

private def passLaneSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (buf, offLane, offLaneMap, nPi, nTgt, nLane, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      nPi.toNat < mulCutMaxCount ∧ nTgt.toNat < mulCutMaxCount ∧
      nLane.toNat < mulCutMaxCount ∧
      4 * (6 + 2 * nTgt.toNat) ≤ bs.length ∧
      4 * (offLane.toNat + 2 * nLane.toNat) ≤ bs.length ∧
      4 * (offLaneMap.toNat + nLane.toNat) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (bytes buf bs ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ i, i < nLane.toNat →
          let (la, lb) := (readAndPairs bs offLane.toNat nLane.toNat).getD i (0, 0)
          let lMap := readWords bs offLaneMap.toNat nLane.toNat
          (la >>> 1).toNat < nPi.toNat + 1 + i ∧
          (lb >>> 1).toNat < nPi.toNat + 1 + i ∧
          gateMatch { A := nPi.toNat, nodes := readAndPairs bs 6 nTgt.toNat } nPi.toNat
            (mapLaneLit nPi.toNat lMap la) (mapLaneLit nPi.toNat lMap lb)
            (lMap.getD i 0) = true) →
        Q (rc, ()) m

private def passShellSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (buf, offLaneOuts, offShell, offShellMap, nPi, nCut, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop) (nLane : Nat),
      let nTgt   := (word32At bs 3).toNat
      let nShell := (word32At bs 5).toNat
      24 ≤ bs.length ∧
      nPi.toNat < mulCutMaxCount ∧ nCut.toNat < mulCutMaxCount ∧
      nTgt < mulCutMaxCount ∧ nLane < mulCutMaxCount ∧ nShell < mulCutMaxCount ∧
      4 * (6 + 2 * nTgt) ≤ bs.length ∧
      4 * (offLaneOuts.toNat + nCut.toNat + nLane) ≤ bs.length ∧
      4 * (offShell.toNat + 2 * nShell) ≤ bs.length ∧
      4 * (offShellMap.toNat + nShell) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (∀ c, c < nCut.toNat →
        ((word32At bs (offLaneOuts.toNat + c)) >>> 1).toNat < nPi.toNat + 1 + nLane) ∧
      (bytes buf bs ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ j, j < nShell →
          let (la, lb) := (readAndPairs bs offShell.toNat nShell).getD j (0, 0)
          let lMap := readWords bs (offLaneOuts.toNat + nCut.toNat) nLane
          let lOuts := readWords bs offLaneOuts.toNat nCut.toNat
          let sMap := readWords bs offShellMap.toNat nShell
          (la >>> 1).toNat < nPi.toNat + nCut.toNat + 1 + j ∧
          (lb >>> 1).toNat < nPi.toNat + nCut.toNat + 1 + j ∧
          gateMatch { A := nPi.toNat, nodes := readAndPairs bs 6 nTgt } nPi.toNat
            (mapShellLit nPi.toNat nCut.toNat lMap lOuts sMap la)
            (mapShellLit nPi.toNat nCut.toNat lMap lOuts sMap lb)
            (sMap.getD j 0) = true) →
        Q (rc, ()) m

private def passOutSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (buf, offTgtOuts, offLaneOuts, offShellOuts, offShellMap, nPi, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop) (nLane : Nat),
      let nCut   := (word32At bs 1).toNat
      let nOut   := (word32At bs 2).toNat
      let nShell := (word32At bs 5).toNat
      24 ≤ bs.length ∧
      nPi.toNat < mulCutMaxCount ∧ nCut < mulCutMaxCount ∧ nOut < mulCutMaxCount ∧
      nLane < mulCutMaxCount ∧ nShell < mulCutMaxCount ∧
      4 * (offTgtOuts.toNat + nOut) ≤ bs.length ∧
      4 * (offLaneOuts.toNat + nCut + nLane) ≤ bs.length ∧
      4 * (offShellOuts.toNat + nOut) ≤ bs.length ∧
      4 * (offShellMap.toNat + nShell) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (∀ c, c < nCut →
        ((word32At bs (offLaneOuts.toNat + c)) >>> 1).toNat < nPi.toNat + 1 + nLane) ∧
      (bytes buf bs ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ o, o < nOut →
          let sl := (readWords bs offShellOuts.toNat nOut).getD o 0
          let lMap := readWords bs (offLaneOuts.toNat + nCut) nLane
          let lOuts := readWords bs offLaneOuts.toNat nCut
          let sMap := readWords bs offShellMap.toNat nShell
          (sl >>> 1).toNat < nPi.toNat + nCut + 1 + nShell ∧
          mapShellLit nPi.toNat nCut lMap lOuts sMap sl =
            (readWords bs offTgtOuts.toNat nOut).getD o 0) →
        Q (rc, ()) m

/-- Top-level spec for `mul_cut_check(%buf, %len) -> l`. -/
@[expose] public def mulCutCheckSpec : Spec [i64, i64] [i64] := fun (buf, len, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    len.toNat = bs.length ∧ bs.length ≤ 2 ^ 64 ∧
    (bytes buf bs ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 1#64 → ∃ p : MulCutProblem,
        parseMulCutProblem bs = some p ∧ checkAigCutSubst p = true) →
      Q (rc, ()) m

/-- Complete environment assigning verified specs to all `40` functions of `mulCutMod`. -/
public def mulCutEnv : Env
  | "mul_cut_read_u32",   [.bits 64, .bits 64], [.bits 64] => readU32Spec
  | "mul_cut_map_lane",   [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mapLaneSpec
  | "mul_cut_map_shell",  [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => mapShellSpec
  | "mul_cut_gate_match", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => gateMatchSpec
  | "mul_cut_pass_tgt",   [.bits 64, .bits 64, .bits 64], [.bits 64] => passTgtSpec
  | "mul_cut_pass_cut",   [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => passCutSpec
  | "mul_cut_pass_lane",  [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => passLaneSpec
  | "mul_cut_pass_shell", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => passShellSpec
  | "mul_cut_pass_out",   [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => passOutSpec
  | "mul_cut_check",      [.bits 64, .bits 64], [.bits 64] => mulCutCheckSpec
  | "mul_cut_link_check_cec2_gates", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      checkCec2GatesSpec
  | "mul_cut_link_check_cec2_outs", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      checkCec2OutsSpec
  | "mul_cut_link_check_cec2", [.bits 64, .bits 64], [.bits 64] => checkCec2Spec
  | "mul_cut_link_check_cut_hdr", [.bits 64, .bits 64], [.bits 64] => checkCutHdrSpec
  | "mul_cut_link_check_tgt_gates", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      checkTgtGatesSpec
  | "mul_cut_link_check_tgt_outs",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkTgtOutsSpec
  | "mul_cut_link_check_shell_pimap",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkShellPiMapSpec
  | "mul_cut_link_cec_gate_match",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => cecGateMatchSpec
  | "mul_cut_link_map_shell_lit",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mapShellLitLinkSpec
  | "mul_cut_link_check_shell_gates",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkShellGatesSpec
  | "mul_cut_link_check_shell_outs",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      checkShellOutsSpec
  | "mul_cut_link_check_bvp_vars", [.bits 64, .bits 64], [.bits 64] => checkBvpVarsSpec
  | "mul_cut_link_check_bvp_core",
      [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkBvpCoreSpec
  | "mul_cut_link_check_bvp_chains",
      [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkBvpChainsSpec
  | "mul_cut_link_check_bvp_tail",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkBvpTailSpec
  | "mul_cut_link_check_bvp_wf", [.bits 64, .bits 64, .bits 64], [.bits 64] => checkBvpWfSpec
  | "mul_cut_link_bvp_gate_match",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => bvpGateMatchSpec
  | "mul_cut_link_check_bvp_var_bounds",
      [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkBvpVarBoundsSpec
  | "mul_cut_link_check_bvp_pimap",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkBvpPiMapSpec
  | "mul_cut_link_map_bvp_lit",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mapBvpLitSpec
  | "mul_cut_link_check_lane_gates",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkLaneGatesSpec
  | "mul_cut_link_check_lane_outs",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkLaneOutsSpec
  | "mul_cut_link_check_one_lane",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkOneLaneSpec
  | "mul_cut_link_check_slices",
      [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkSlicesSpec
  | "mul_cut_link_check_cut_cover",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkCutCoverSpec
  | "mul_cut_link_check_all_lanes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkAllLanesSpec
  | "mul_cut_link_check_dims",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkDimsSpec
  | "mul_cut_link_check_tgt_part",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkTgtPartSpec
  | "mul_cut_link_check_shell_part",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      checkShellPartSpec
  | "mul_cut_link_check",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      mulCutLinkCheckSpec
  | _, _, _ => fun _ _ _ _ => False

public theorem mulCutEnv_check {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : mulCutCheckSpec xs m Q X) :
    mulCutEnv "mul_cut_check" [i64, i64] [i64] xs m Q X := h

public theorem mulCutEnv_linkCheck {buf0 len0 buf1 len1 buf2 len2 : BitVec 64}
    {bs0 bs1 bs2 : List UInt8} {R0 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h0 : len0.toNat = bs0.length) (h0b : bs0.length < 2 ^ 48)
    (h1 : len1.toNat = bs1.length) (h1b : bs1.length < 2 ^ 48)
    (h2 : len2.toNat = bs2.length) (h2b : bs2.length < 2 ^ 48)
    (hm0 : (bytes buf0 bs0 ⋆ R0) m) (hm1 : (bytes buf1 bs1 ⋆ R1) m)
    (hm2 : (bytes buf2 bs2 ⋆ R2) m)
    (hQ : ∀ rc : BitVec 64, (rc = 1#64 → MulCutLinkOk bs0 bs1 bs2) → Q (rc, ()) m) :
    mulCutEnv "mul_cut_link_check" [i64, i64, i64, i64, i64, i64] [i64]
      (buf0, len0, buf1, len1, buf2, len2, ()) m Q X :=
  ⟨bs0, bs1, bs2, R0, R1, R2, h0, h0b, h1, h1b, h2, h2b, hm0, hm1, hm2, hQ⟩

/-! ## 2. Helper Function WP Proofs (`read_u32`, `map_lane`, `map_shell`, `gate_match`) -/

private theorem bv64_ofNat_toNat_symm (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by simp)

private theorem q_sel_bool {Q : Post [i64]} {m : Mem 64} {b1 b2 : Bool} (heq : b1 = b2)
    (hQ : Q (BitVec.ofNat 64 (if b1 then 1 else 0), ()) m) :
    Q (if b2 then 1#64 else 0#64, ()) m := by
  subst heq; cases b1 <;> exact hQ

private theorem mulCutReadU32_wp (Γ : Env) :
    ∀ xs m Q X, readU32Spec xs m Q X → Func.wp Γ mulCutReadU32Fn.body xs m Q X := by
  rintro ⟨buf, idx, ⟨⟩⟩ m Q X ⟨bs, R, hoff, hlen, hm, hQ⟩
  dsimp only [Func.wp, mulCutReadU32Fn]; qbe_dsimp
  have hld : loadVal m i32 (buf + (idx <<< (2 : Nat))) = some (word32At bs idx.toNat).toBitVec := by
    rw [bv64_shl2_eq (by omega)]
    exact loadVal_u32_getD_at (base := buf) (bs := bs) (off := 4 * idx.toNat) hoff hlen hm
  refine wp_load_val hld ?_; qbe_dsimp
  simpa only [extuw_toBitVec] using hQ

private theorem mulCutMapLane_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mapLaneSpec xs m Q X → Func.wp Γ mulCutMapLaneFn.body xs m Q X := by
  rintro ⟨buf, offLaneMap, nPi, lit, ⟨⟩⟩ m Q X
    ⟨bs, R, nLane, hLit32, hLitBnd, hLenBnd, hLen64, hm, hQ⟩
  have hRd := rd32Bound_mulCut hRead hm hLen64
  dsimp only [Func.wp, mulCutMapLaneFn]; qbe_dsimp
  have hvEq : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := bv64_lshr_toNat lit 1
  have huV : (UInt32.ofNat lit.toNat >>> 1).toNat = lit.toNat / 2 := by
    rw [u32_lsr1_toNat, u32_ofNat_toNat_lt hLit32]
  refine ⟨fun hLe => ?_, fun hGt => ?_⟩
  · have hPi : lit.toNat / 2 ≤ nPi.toNat := by
      have := bv64_ule_true_iff.mp hLe; rwa [hvEq] at this
    have hMap : BitVec.ofNat 64 (mapLaneLit nPi.toNat (readWords bs offLaneMap.toNat nLane)
        (UInt32.ofNat lit.toNat)).toNat = lit := by
      unfold mapLaneLit; rw [huV]
      simp only [hPi, ↓reduceIte, u32_ofNat_toNat_lt hLit32, ← bv64_ofNat_toNat_symm]
    simpa only [hMap] using hQ
  · have hNotPi : ¬(lit.toNat / 2 ≤ nPi.toNat) := by
      have := bv64_ule_false_iff.mp hGt; rw [hvEq] at this; omega
    have hgi : ((lit >>> (1 : Nat)) - nPi - 1).toNat = lit.toNat / 2 - nPi.toNat - 1 := by
      have h1 : ((lit >>> (1 : Nat)) - nPi).toNat = lit.toNat / 2 - nPi.toNat := by
        rw [bv64_sub_toNat (by rw [hvEq]; omega), hvEq]
      rw [bv64_sub_c1 _ (by rw [h1]; omega), h1]
    have hgiLt : lit.toNat / 2 - nPi.toNat - 1 < nLane := by omega
    have hwidx : (offLaneMap + ((lit >>> (1 : Nat)) - nPi - 1)).toNat =
        offLaneMap.toNat + (lit.toNat / 2 - nPi.toNat - 1) := by
      rw [bv64_add_toNat _ _ (by rw [hgi]; omega), hgi]
    refine hRd.step (idx := .var _) hwidx (by omega) ?_; qbe_dsimp
    let wMapped := word32At bs (offLaneMap.toNat + (lit.toNat / 2 - nPi.toNat - 1))
    have hRes : (BitVec.ofNat 64 wMapped.toNat ^^^ (lit &&& 1)) =
        BitVec.ofNat 64 (mapLaneLit nPi.toNat (readWords bs offLaneMap.toNat nLane)
          (UInt32.ofNat lit.toNat)).toNat := by
      conv => lhs; arg 2; rw [bv64_ofNat_toNat_symm lit]
      rw [u32_ofNat_xor_and1_bv64 wMapped.toNat_lt hLit32]
      unfold mapLaneLit; rw [huV]
      simp only [hNotPi, ↓reduceIte, link_readWords_getD hgiLt, u32_ofNat_eq_self]; rfl
    dsimp only [wMapped] at hRes; rwa [← hRes] at hQ

private theorem mulCutMapShell_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hMapL : ∀ xs m Q X, mapLaneSpec xs m Q X →
      Γ "mul_cut_map_lane" [i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mapShellSpec xs m Q X → Func.wp Γ mulCutMapShellFn.body xs m Q X := by
  rintro ⟨buf, offLaneOuts, offShellMap, nPi, nCut, lit, ⟨⟩⟩ m Q X
    ⟨bs, R, nLane, nShell, hLit32, hPiM, hCutM, hLaneM, hShellM, hLitBnd,
     hLenL, hLenS, hLen64, hLaneOutsBnd, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRd := rd32Bound_mulCut hRead hm hLen64
  dsimp only [Func.wp, mulCutMapShellFn]; qbe_dsimp
  have hvEq : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := bv64_lshr_toNat lit 1
  have huV : (UInt32.ofNat lit.toNat >>> 1).toNat = lit.toNat / 2 := by
    rw [u32_lsr1_toNat, u32_ofNat_toNat_lt hLit32]
  refine ⟨fun hLe1 => ?_, fun hGt1 => ?_⟩
  · have hPi : lit.toNat / 2 ≤ nPi.toNat := by
      have := bv64_ule_true_iff.mp hLe1; rwa [hvEq] at this
    have hMap : BitVec.ofNat 64
        (mapShellLit nPi.toNat nCut.toNat
          (readWords bs (offLaneOuts.toNat + nCut.toNat) nLane)
          (readWords bs offLaneOuts.toNat nCut.toNat)
          (readWords bs offShellMap.toNat nShell)
          (UInt32.ofNat lit.toNat)).toNat = lit := by
      unfold mapShellLit; rw [huV]
      simp only [hPi, ↓reduceIte, u32_ofNat_toNat_lt hLit32, ← bv64_ofNat_toNat_symm]
    simpa only [hMap] using hQ
  · have hNotPi : ¬(lit.toNat / 2 ≤ nPi.toNat) := by
      have := bv64_ule_false_iff.mp hGt1; rw [hvEq] at this; omega
    have hPiCut : (nPi + nCut).toNat = nPi.toNat + nCut.toNat := bv64_add_toNat _ _ (by omega)
    refine ⟨fun hLe2 => ?_, fun hGt2 => ?_⟩
    · have hCut : lit.toNat / 2 ≤ nPi.toNat + nCut.toNat := by
        have := bv64_ule_true_iff.mp hLe2; rwa [hvEq, hPiCut] at this
      have hci : ((lit >>> (1 : Nat)) - nPi - 1).toNat = lit.toNat / 2 - nPi.toNat - 1 := by
        have h1 : ((lit >>> (1 : Nat)) - nPi).toNat = lit.toNat / 2 - nPi.toNat := by
          rw [bv64_sub_toNat (by rw [hvEq]; omega), hvEq]
        rw [bv64_sub_c1 _ (by rw [h1]; omega), h1]
      have hciLt : lit.toNat / 2 - nPi.toNat - 1 < nCut.toNat := by omega
      have hloIdx : (offLaneOuts + ((lit >>> (1 : Nat)) - nPi - 1)).toNat =
          offLaneOuts.toNat + (lit.toNat / 2 - nPi.toNat - 1) := by
        rw [bv64_add_toNat _ _ (by rw [hci]; omega), hci]
      refine hRd.step (idx := .var _) hloIdx (by omega) ?_; qbe_dsimp
      let laneLit := word32At bs (offLaneOuts.toNat + (lit.toNat / 2 - nPi.toNat - 1))
      have hOffLM : (offLaneOuts + nCut).toNat = offLaneOuts.toNat + nCut.toNat :=
        bv64_add_toNat _ _ (by omega)
      let mappedL :=
        mapLaneLit nPi.toNat (readWords bs (offLaneOuts.toNat + nCut.toNat) nLane) laneLit
      refine stepCall (fun (mv, ()) m2 => m = m2 ∧ mv = BitVec.ofNat 64 mappedL.toNat)
        (hMapL _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val]
        exact ⟨bs, R, nLane,
          by rw [bv64_u32_toNat]; exact laneLit.toNat_lt,
          by rw [bv64_u32_toNat, ← u32_lsr1_toNat]; exact hLaneOutsBnd _ hciLt,
          by rw [hOffLM]; exact hLenL, hLen64, hm,
          ⟨rfl, by rw [hOffLM, bv64_u32_toNat, u32_ofNat_eq_self]⟩⟩
      · rintro ⟨mv, ⟨⟩⟩ m2 ⟨rfl, rfl⟩; qbe_dsimp
        have hRes : (BitVec.ofNat 64 mappedL.toNat ^^^ (lit &&& 1)) =
            BitVec.ofNat 64 (mapShellLit nPi.toNat nCut.toNat
              (readWords bs (offLaneOuts.toNat + nCut.toNat) nLane)
              (readWords bs offLaneOuts.toNat nCut.toNat)
              (readWords bs offShellMap.toNat nShell)
              (UInt32.ofNat lit.toNat)).toNat := by
          conv => lhs; arg 2; rw [bv64_ofNat_toNat_symm lit]
          rw [u32_ofNat_xor_and1_bv64 (a := mappedL.toNat) mappedL.toNat_lt hLit32]
          unfold mapShellLit; rw [huV]
          simp only [hNotPi, hCut, ↓reduceIte, link_readWords_getD hciLt, u32_ofNat_eq_self]; rfl
        simpa only [hRes] using hQ
    · have hNotCut : ¬(lit.toNat / 2 ≤ nPi.toNat + nCut.toNat) := by
        have := bv64_ule_false_iff.mp hGt2; rw [hvEq, hPiCut] at this; omega
      have hgi : ((lit >>> (1 : Nat)) - (nPi + nCut) - 1).toNat =
          lit.toNat / 2 - (nPi.toNat + nCut.toNat) - 1 := by
        have hSub : ((lit >>> (1 : Nat)) - (nPi + nCut)).toNat =
            lit.toNat / 2 - (nPi.toNat + nCut.toNat) := by
          rw [bv64_sub_toNat (by rw [hvEq, hPiCut]; omega), hvEq, hPiCut]
        rw [bv64_sub_c1 _ (by rw [hSub]; omega), hSub]
      have hgiLt : lit.toNat / 2 - (nPi.toNat + nCut.toNat) - 1 < nShell := by omega
      have hsmIdx : (offShellMap + ((lit >>> (1 : Nat)) - (nPi + nCut) - 1)).toNat =
          offShellMap.toNat + (lit.toNat / 2 - (nPi.toNat + nCut.toNat) - 1) := by
        rw [bv64_add_toNat _ _ (by rw [hgi]; omega), hgi]
      refine hRd.step (idx := .var _) hsmIdx (by omega) ?_; qbe_dsimp
      let mappedS :=
        word32At bs (offShellMap.toNat + (lit.toNat / 2 - (nPi.toNat + nCut.toNat) - 1))
      have hRes : (BitVec.ofNat 64 mappedS.toNat ^^^ (lit &&& 1)) =
          BitVec.ofNat 64 (mapShellLit nPi.toNat nCut.toNat
            (readWords bs (offLaneOuts.toNat + nCut.toNat) nLane)
            (readWords bs offLaneOuts.toNat nCut.toNat)
            (readWords bs offShellMap.toNat nShell)
            (UInt32.ofNat lit.toNat)).toNat := by
        conv => lhs; arg 2; rw [bv64_ofNat_toNat_symm lit]
        rw [u32_ofNat_xor_and1_bv64 mappedS.toNat_lt hLit32]
        unfold mapShellLit; rw [huV]
        simp only [hNotPi, hNotCut, ↓reduceIte,
          show lit.toNat / 2 - nPi.toNat - nCut.toNat - 1 =
            lit.toNat / 2 - (nPi.toNat + nCut.toNat) - 1 by omega,
          link_readWords_getD hgiLt, u32_ofNat_eq_self]; rfl
      dsimp only [mappedS] at hRes; rwa [← hRes] at hQ

private theorem mulCutGateMatch_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, gateMatchSpec xs m Q X → Func.wp Γ mulCutGateMatchFn.body xs m Q X := by
  rintro ⟨buf, nPi, nTgt, ma, mb, tl, ⟨⟩⟩ m Q X
    ⟨bs, R, hma32, hmb32, htl32, hPiM, hTgtM, hLenT, hLen64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRd := rd32Bound_mulCut hRead hm hLen64
  dsimp only [Func.wp, mulCutGateMatchFn]; qbe_dsimp
  have hma0 := u32_beq_zero_eq_bv64_decide hma32
  have hmb0 := u32_beq_zero_eq_bv64_decide hmb32
  have hma1 := u32_beq_one_eq_bv64_decide hma32
  have hmb1 := u32_beq_one_eq_bv64_decide hmb32
  have hmab := u32_beq_eq_bv64_decide hma32 hmb32
  have htl0 := u32_beq_zero_eq_bv64_decide htl32
  have htlb := u32_beq_eq_bv64_decide htl32 hmb32
  have htla := u32_beq_eq_bv64_decide htl32 hma32
  refine ⟨fun hShT => ?_, fun hShF => ?_⟩
  · have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 6 nTgt.toNat }
        nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat) =
        true := by
      unfold gateMatch; rw [hma0, hmb0, htl0, hma1, htlb, hmb1, htla, hmab, hShT]; rfl
    rwa [hG] at hQ
  · have hOddEq : (UInt32.ofNat tl.toNat &&& 1 == 0) = decide ((tl &&& 1) = 0) := by
      have h1 : (UInt32.ofNat tl.toNat &&& 1).toNat = (tl &&& 1).toNat := by
        rw [u32_and1_toNat, u32_ofNat_toNat_lt htl32, bv64_and1_toNat]
      have h2 := u32_beq_zero_eq_bv64_decide (a := tl &&& 1) (by rw [bv64_and1_toNat]; omega)
      have h3 : UInt32.ofNat (tl &&& 1).toNat = UInt32.ofNat tl.toNat &&& 1 := by
        rw [← h1]; exact u32_ofNat_eq_self _
      rwa [h3] at h2
    refine ⟨fun hNeg => ?_, fun hEven => ?_⟩
    · have hEvF : decide ((tl &&& 1) = 0) = false := decide_eq_false (of_decide_eq_true hNeg)
      have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 6 nTgt.toNat }
          nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
          (UInt32.ofNat tl.toNat) = false := by
        unfold gateMatch
        rw [hma0, hmb0, htl0, hma1, htlb, hmb1, htla, hmab, hShF, hOddEq, hEvF]; rfl
      rwa [hG] at hQ
    · have hEvenT : decide ((tl &&& 1) = 0) = true := decide_eq_true (eq_of_ne_false hEven)
      have htv : (tl >>> (1 : Nat)).toNat = tl.toNat / 2 := bv64_lshr_toNat tl 1
      have htlLsr : (UInt32.ofNat tl.toNat >>> 1).toNat = tl.toNat / 2 := by
        rw [u32_lsr1_toNat, u32_ofNat_toNat_lt htl32]
      refine ⟨fun hGtB => ?_, fun hLeB => ?_⟩
      · have hGt : nPi.toNat < tl.toNat / 2 := by
          have := bv64_ult_true_iff.mp hGtB; rwa [htv] at this
        have hti : ((tl >>> (1 : Nat)) - nPi - 1).toNat = tl.toNat / 2 - nPi.toNat - 1 := by
          have h1 : ((tl >>> (1 : Nat)) - nPi).toNat = tl.toNat / 2 - nPi.toNat := by
            rw [bv64_sub_toNat (by rw [htv]; omega), htv]
          rw [bv64_sub_c1 _ (by rw [h1]; omega), h1]
        refine ⟨fun hInB => ?_, fun hOutB => ?_⟩
        · have hIn : tl.toNat / 2 - nPi.toNat - 1 < nTgt.toNat := by
            have := bv64_ult_true_iff.mp hInB; rwa [hti] at this
          let ti := tl.toNat / 2 - nPi.toNat - 1
          have hIdxA : ((6 : BitVec 64) + (((tl >>> (1 : Nat)) - nPi - 1) <<< (1 : Nat))).toNat =
              6 + 2 * ti := by
            have h2 : (((tl >>> (1 : Nat)) - nPi - 1) <<< (1 : Nat)).toNat = 2 * ti := by
              rw [bv64_shl1 _ (by rw [hti]; omega), hti]
            rw [bv64_add_toNat _ _ (by rw [h2]; change 6 + _ < _; omega), h2]; rfl
          refine hRd.pair hLen64 hIdxA (by omega) ?_; qbe_dsimp
          let taW := word32At bs (6 + 2 * ti)
          let tbW := word32At bs (6 + 2 * ti + 1)
          have heq1 : (UInt32.ofNat ma.toNat == taW) = decide (ma = BitVec.ofNat 64 taW.toNat) := by
            have h := u32_beq_eq_bv64_decide hma32 (by rw [bv64_u32_toNat]; exact taW.toNat_lt)
            rwa [bv64_u32_toNat, u32_ofNat_eq_self] at h
          have heq2 : (UInt32.ofNat mb.toNat == tbW) = decide (mb = BitVec.ofNat 64 tbW.toNat) := by
            have h := u32_beq_eq_bv64_decide hmb32 (by rw [bv64_u32_toNat]; exact tbW.toNat_lt)
            rwa [bv64_u32_toNat, u32_ofNat_eq_self] at h
          have heq3 : (UInt32.ofNat ma.toNat == tbW) = decide (ma = BitVec.ofNat 64 tbW.toNat) := by
            have h := u32_beq_eq_bv64_decide hma32 (by rw [bv64_u32_toNat]; exact tbW.toNat_lt)
            rwa [bv64_u32_toNat, u32_ofNat_eq_self] at h
          have heq4 : (UInt32.ofNat mb.toNat == taW) = decide (mb = BitVec.ofNat 64 taW.toNat) := by
            have h := u32_beq_eq_bv64_decide hmb32 (by rw [bv64_u32_toNat]; exact taW.toNat_lt)
            rwa [bv64_u32_toNat, u32_ofNat_eq_self] at h
          have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 6 nTgt.toNat }
              nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
              (UInt32.ofNat tl.toNat) =
              ((decide (ma = BitVec.ofNat 64 taW.toNat) &&
                decide (mb = BitVec.ofNat 64 tbW.toNat)) ||
               (decide (ma = BitVec.ofNat 64 tbW.toNat) &&
                decide (mb = BitVec.ofNat 64 taW.toNat))) := by
            unfold gateMatch
            rw [hma0, hmb0, htl0, hma1, htlb, hmb1, htla, hmab, hShF, hOddEq, hEvenT]
            dsimp only [↓reduceIte]; rw [htlLsr]
            have hB : (decide (nPi.toNat < tl.toNat / 2) &&
                decide (tl.toNat / 2 - nPi.toNat - 1 <
                  (readAndPairs bs 6 nTgt.toNat).size)) = true := by
              simp [readAndPairs, hGt, hIn]
            simp only [Bool.false_eq_true, ↓reduceIte, hB, link_readAndPairs_getD hIn]
            dsimp only [taW, tbW, ti] at heq1 heq2 heq3 heq4
            rw [heq1, heq2, heq3, heq4]
          exact q_sel_bool hG hQ
        · have hOut : ¬(tl.toNat / 2 - nPi.toNat - 1 < nTgt.toNat) := by
            rw [BitVec.ult, hti] at hOutB; exact of_decide_eq_false hOutB
          have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 6 nTgt.toNat }
              nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
              (UInt32.ofNat tl.toNat) = false := by
            unfold gateMatch
            rw [hma0, hmb0, htl0, hma1, htlb, hmb1, htla, hmab, hShF, hOddEq, hEvenT]
            dsimp only [↓reduceIte]; rw [htlLsr]; simp [readAndPairs, hGt, hOut]
          rwa [hG] at hQ
      · have hNotGt : ¬(nPi.toNat < tl.toNat / 2) := by
          rw [BitVec.ult, htv] at hLeB; exact of_decide_eq_false hLeB
        have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 6 nTgt.toNat }
            nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
            (UInt32.ofNat tl.toNat) = false := by
          unfold gateMatch
          rw [hma0, hmb0, htl0, hma1, htlb, hmb1, htla, hmab, hShF, hOddEq, hEvenT]
          dsimp only [↓reduceIte]; rw [htlLsr]; simp [hNotGt]
        rwa [hG] at hQ

/-! ## 3. Pass 0–4 WP Proofs (`pass_tgt`, `pass_cut`, `pass_lane`, `pass_shell`, `pass_out`) -/

private theorem mulCutPassTgt_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, passTgtSpec xs m Q X → Func.wp Γ mulCutPassTgtFn.body xs m Q X := by
  rintro ⟨buf, nPi, nTgt, ⟨⟩⟩ m Q X ⟨bs, R, hPiM, hTgtM, hLenT, hLen64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRd := rd32Bound_mulCut hRead hm hLen64
  dsimp only [Func.wp, mulCutPassTgtFn]; qbe_dsimp
  have hLim0 : (nPi + 1).toNat = nPi.toNat + 1 := bv64_add1 _ (by omega)
  refine wp_loop_group
    (fun rem (tiV, ()) mL => m = mL ∧ ∃ ti : Nat, ti ≤ nTgt.toNat ∧ rem = nTgt.toNat - ti ∧
      tiV = BitVec.ofNat 64 ti ∧
      ∀ k < ti,
        ((word32At bs (6 + 2 * k)) >>> 1).toNat < nPi.toNat + 1 + k ∧
        ((word32At bs (6 + 2 * k + 1)) >>> 1).toNat < nPi.toNat + 1 + k)
    ?_ (fun J hJ => by
      qbe_dsimp; exact hJ nTgt.toNat (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨tiV, ⟨⟩⟩ mL hlt ⟨rfl, ti, htiLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : ti < 2 ^ 64 ∧ ti + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
  have hTiN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hTiN] at hGe
    refine hQ 1#64 fun _ => ?_
    unfold checkAigWf
    have hSz : (readAndPairs bs 6 nTgt.toNat).size = nTgt.toNat := by simp [readAndPairs]
    rw [hSz, List.all_eq_true]
    intro k hk
    have hkLt : k < nTgt.toNat := List.mem_range.mp hk
    rw [link_readAndPairs_getD hkLt]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact hPrev k (Nat.lt_of_lt_of_le hkLt hGe)
  · have htiLt := bv64_ule_false_iff.mp hCont; rw [hTiN] at htiLt
    have hia : ((6 : BitVec 64) + (BitVec.ofNat 64 ti <<< (1 : Nat))).toNat = 6 + 2 * ti := by
      have h2 : (BitVec.ofNat 64 ti <<< (1 : Nat)).toNat = 2 * ti := by
        rw [bv64_shl1 _ (by rw [hTiN]; clear hPrev hlt hQ; omega), hTiN]
      rw [bv64_add_toNat _ _ (by rw [h2]; change 6 + _ < _; clear hPrev hlt hQ; omega), h2]; rfl
    refine hRd.pair hLen64 hia (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    have hLim : (nPi + 1 + BitVec.ofNat 64 ti).toNat = nPi.toNat + 1 + ti := by
      rw [bv64_add_toNat _ _ (by rw [hLim0, hTiN]; clear hPrev hlt hQ; omega), hLim0, hTiN]
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hOk; rw [hLim] at hOk
    exact hlt (nTgt.toNat - (ti + 1)) _ m (by clear hPrev hlt hQ; omega)
      ⟨rfl, ti + 1, htiLt, rfl, bv64_ofNat_add_lit ti 1 hB.2, extend_lt_succ hPrev hOk⟩

private theorem mulCutPassCut_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, passCutSpec xs m Q X → Func.wp Γ mulCutPassCutFn.body xs m Q X := by
  rintro ⟨buf, offLaneOuts, nCut, laneLim, ⟨⟩⟩ m Q X ⟨bs, R, hLenC, hLen64, hm, hQ⟩
  have hRd := rd32Bound_mulCut hRead hm hLen64
  dsimp only [Func.wp, mulCutPassCutFn]
  refine wp_loop_group
    (fun rem (cV, ()) mL => m = mL ∧ ∃ c : Nat, c ≤ nCut.toNat ∧ rem = nCut.toNat - c ∧
      cV = BitVec.ofNat 64 c ∧
      ∀ k < c, ((word32At bs (offLaneOuts.toNat + k)) >>> 1).toNat < laneLim.toNat)
    ?_ (fun J hJ => by
      qbe_dsimp; exact hJ nCut.toNat (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨cV, ⟨⟩⟩ mL hlt ⟨rfl, c, hcLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : c < 2 ^ 64 ∧ c + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
  have hCN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hCN] at hGe
    exact hQ 1#64 fun _ k hk => hPrev k (Nat.lt_of_lt_of_le hk hGe)
  · have hcLt := bv64_ule_false_iff.mp hCont; rw [hCN] at hcLt
    have hci : (offLaneOuts + BitVec.ofNat 64 c).toNat = offLaneOuts.toNat + c := by
      rw [bv64_add_toNat _ _ (by rw [hCN]; clear hPrev hlt hQ; omega), hCN]
    refine hRd.step (idx := .var _) hci (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hOk
    exact hlt (nCut.toNat - (c + 1)) _ m (by clear hPrev hlt hQ; omega)
      ⟨rfl, c + 1, hcLt, rfl, bv64_ofNat_add_lit c 1 hB.2, extend_lt_succ hPrev hOk⟩

private theorem mulCutPassLane_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hMapL : ∀ xs m Q X, mapLaneSpec xs m Q X →
      Γ "mul_cut_map_lane" [i64, i64, i64, i64] [i64] xs m Q X)
    (hGate : ∀ xs m Q X, gateMatchSpec xs m Q X →
      Γ "mul_cut_gate_match" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, passLaneSpec xs m Q X → Func.wp Γ mulCutPassLaneFn.body xs m Q X := by
  rintro ⟨buf, offLane, offLaneMap, nPi, nTgt, nLane, ⟨⟩⟩ m Q X
    ⟨bs, R, hPiM, hTgtM, hLaneM, hLenT, hLenL, hLenLM, hLen64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRd := rd32Bound_mulCut hRead hm hLen64
  dsimp only [Func.wp, mulCutPassLaneFn]; qbe_dsimp
  have hLim0 : (nPi + 1).toNat = nPi.toNat + 1 := bv64_add1 _ (by omega)
  let tgtAig : Aig := { A := nPi.toNat, nodes := readAndPairs bs 6 nTgt.toNat }
  let lMap := readWords bs offLaneMap.toNat nLane.toNat
  refine wp_loop_group
    (fun rem (iV, ()) mL => m = mL ∧ ∃ i : Nat, i ≤ nLane.toNat ∧ rem = nLane.toNat - i ∧
      iV = BitVec.ofNat 64 i ∧
      ∀ k < i,
        let (la, lb) := (readAndPairs bs offLane.toNat nLane.toNat).getD k (0, 0)
        (la >>> 1).toNat < nPi.toNat + 1 + k ∧ (lb >>> 1).toNat < nPi.toNat + 1 + k ∧
        gateMatch tgtAig nPi.toNat (mapLaneLit nPi.toNat lMap la)
          (mapLaneLit nPi.toNat lMap lb) (lMap.getD k 0) = true)
    ?_ (fun J hJ => by
      qbe_dsimp; exact hJ nLane.toNat (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨iV, ⟨⟩⟩ mL hlt ⟨rfl, i, hiLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : i < 2 ^ 64 ∧ i + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
  have hIN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hIN] at hGe
    exact hQ 1#64 fun _ k hk => hPrev k (Nat.lt_of_lt_of_le hk hGe)
  · have hiLt := bv64_ule_false_iff.mp hCont; rw [hIN] at hiLt
    have hia : (offLane + (BitVec.ofNat 64 i <<< (1 : Nat))).toNat = offLane.toNat + 2 * i := by
      have h2 : (BitVec.ofNat 64 i <<< (1 : Nat)).toNat = 2 * i := by
        rw [bv64_shl1 _ (by rw [hIN]; clear hPrev hlt hQ; omega), hIN]
      rw [bv64_add_toNat _ _ (by rw [h2]; clear hPrev hlt hQ; omega), h2]
    refine hRd.pair hLen64 hia (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    let laW := word32At bs (offLane.toNat + 2 * i)
    let lbW := word32At bs (offLane.toNat + 2 * i + 1)
    have hLim : (nPi + 1 + BitVec.ofNat 64 i).toNat = nPi.toNat + 1 + i := by
      rw [bv64_add_toNat _ _ (by rw [hLim0, hIN]; clear hPrev hlt hQ; omega), hLim0, hIN]
    refine ⟨fun hOkAB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hOkAB; rw [hLim] at hOkAB
    obtain ⟨hOkA, hOkB⟩ := hOkAB
    let maW := mapLaneLit nPi.toNat lMap laW
    let mbW := mapLaneLit nPi.toNat lMap lbW
    refine stepCall (fun (ma, ()) m3 => m = m3 ∧ ma = BitVec.ofNat 64 maW.toNat)
      (hMapL _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val]
      exact ⟨bs, R, nLane.toNat,
        by rw [bv64_u32_toNat]; exact laW.toNat_lt,
        by rw [bv64_u32_toNat, ← u32_lsr1_toNat]; clear hPrev hlt hQ; omega,
        hLenLM, hLen64, hm, ⟨rfl, by rw [bv64_u32_toNat, u32_ofNat_eq_self]⟩⟩
    · rintro ⟨ma, ⟨⟩⟩ m3 ⟨rfl, rfl⟩
      refine stepCall (fun (mb, ()) m4 => m = m4 ∧ mb = BitVec.ofNat 64 mbW.toNat)
        (hMapL _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val]
        exact ⟨bs, R, nLane.toNat,
          by rw [bv64_u32_toNat]; exact lbW.toNat_lt,
          by rw [bv64_u32_toNat, ← u32_lsr1_toNat]; clear hPrev hlt hQ; omega,
          hLenLM, hLen64, hm, ⟨rfl, by rw [bv64_u32_toNat, u32_ofNat_eq_self]⟩⟩
      · rintro ⟨mb, ⟨⟩⟩ m4 ⟨rfl, rfl⟩; qbe_dsimp
        have hmi : (offLaneMap + BitVec.ofNat 64 i).toNat = offLaneMap.toNat + i := by
          rw [bv64_add_toNat _ _ (by rw [hIN]; clear hPrev hlt hQ; omega), hIN]
        refine hRd.step (idx := .var _) hmi (by clear hPrev hlt hQ; omega) ?_
        let tlW := word32At bs (offLaneMap.toNat + i)
        let gmB := gateMatch tgtAig nPi.toNat maW mbW tlW
        refine stepCall (fun (gm, ()) m6 => m = m6 ∧ gm = BitVec.ofNat 64 (if gmB then 1 else 0))
          (hGate _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val]
          exact ⟨bs, R,
            by rw [bv64_u32_toNat]; exact maW.toNat_lt,
            by rw [bv64_u32_toNat]; exact mbW.toNat_lt,
            by rw [bv64_u32_toNat]; exact tlW.toNat_lt,
            hPiM, hTgtM, hLenT, hLen64, hm,
            ⟨rfl, by simp only [bv64_u32_toNat, u32_ofNat_eq_self]; rfl⟩⟩
        · rintro ⟨gm, ⟨⟩⟩ m6 ⟨rfl, rfl⟩; qbe_dsimp
          refine ⟨fun hGmEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
          have hGm : gmB = true := by
            have h1 := of_decide_eq_true hGmEq
            cases h : gmB <;> simp [h] at h1; rfl
          refine hlt (nLane.toNat - (i + 1)) _ m (by clear hPrev hlt hQ; omega)
            ⟨rfl, i + 1, hiLt, rfl, bv64_ofNat_add_lit i 1 hB.2, extend_lt_succ hPrev ?_⟩
          rw [link_readAndPairs_getD hiLt]
          dsimp only [lMap]; rw [link_readWords_getD hiLt]
          exact ⟨hOkA, hOkB, hGm⟩

private theorem mulCutPassShell_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hMapS : ∀ xs m Q X, mapShellSpec xs m Q X →
      Γ "mul_cut_map_shell" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hGate : ∀ xs m Q X, gateMatchSpec xs m Q X →
      Γ "mul_cut_gate_match" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, passShellSpec xs m Q X → Func.wp Γ mulCutPassShellFn.body xs m Q X := by
  rintro ⟨buf, offLaneOuts, offShell, offShellMap, nPi, nCut, ⟨⟩⟩ m Q X
    ⟨bs, R, nLane, hGe24, hPiM, hCutM, hTgtM, hLaneM, hShellM, hLenT, hLenL, hLenS, hLenSM,
     hLen64, hLaneOutsBnd, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRd := rd32Bound_mulCut hRead hm hLen64
  let nTgtW := word32At bs 3
  let nShellW := word32At bs 5
  change nTgtW.toNat < mulCutMaxCount at hTgtM
  change nShellW.toNat < mulCutMaxCount at hShellM
  dsimp only [Func.wp, mulCutPassShellFn]
  refine hRd.imm 3 (by decide) (by omega) <|
    hRd.imm 5 (by decide) (by omega) ?_
  qbe_dsimp
  have hPiCut : (nPi + nCut).toNat = nPi.toNat + nCut.toNat := bv64_add_toNat _ _ (by omega)
  have hLim0 : (nPi + nCut + 1).toNat = nPi.toNat + nCut.toNat + 1 := by
    rw [bv64_add1 _ (by rw [hPiCut]; omega), hPiCut]
  let tgtAig : Aig := { A := nPi.toNat, nodes := readAndPairs bs 6 nTgtW.toNat }
  let lMap := readWords bs (offLaneOuts.toNat + nCut.toNat) nLane
  let lOuts := readWords bs offLaneOuts.toNat nCut.toNat
  let sMap := readWords bs offShellMap.toNat nShellW.toNat
  refine wp_loop_group
    (fun rem (jV, ()) mL => m = mL ∧ ∃ j : Nat, j ≤ nShellW.toNat ∧ rem = nShellW.toNat - j ∧
      jV = BitVec.ofNat 64 j ∧
      ∀ k < j,
        let (la, lb) := (readAndPairs bs offShell.toNat nShellW.toNat).getD k (0, 0)
        (la >>> 1).toNat < nPi.toNat + nCut.toNat + 1 + k ∧
        (lb >>> 1).toNat < nPi.toNat + nCut.toNat + 1 + k ∧
        gateMatch tgtAig nPi.toNat (mapShellLit nPi.toNat nCut.toNat lMap lOuts sMap la)
          (mapShellLit nPi.toNat nCut.toNat lMap lOuts sMap lb) (sMap.getD k 0) = true)
    ?_ (fun J hJ => by
      qbe_dsimp; exact hJ nShellW.toNat (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨jV, ⟨⟩⟩ mL hlt ⟨rfl, j, hjLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : j < 2 ^ 64 ∧ j + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
  have hJN := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hJN, bv64_u32_toNat] at hGe
    exact hQ 1#64 fun _ k hk => hPrev k (Nat.lt_of_lt_of_le hk hGe)
  · have hjLt := bv64_ule_false_iff.mp hCont; rw [hJN, bv64_u32_toNat] at hjLt
    have hia : (offShell + (BitVec.ofNat 64 j <<< (1 : Nat))).toNat = offShell.toNat + 2 * j := by
      have h2 : (BitVec.ofNat 64 j <<< (1 : Nat)).toNat = 2 * j := by
        rw [bv64_shl1 _ (by rw [hJN]; clear hPrev hlt hQ; omega), hJN]
      rw [bv64_add_toNat _ _ (by rw [h2]; clear hPrev hlt hQ; omega), h2]
    refine hRd.pair hLen64 hia (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    let laW := word32At bs (offShell.toNat + 2 * j)
    let lbW := word32At bs (offShell.toNat + 2 * j + 1)
    have hLim : (nPi + nCut + 1 + BitVec.ofNat 64 j).toNat =
        nPi.toNat + nCut.toNat + 1 + j := by
      rw [bv64_add_toNat _ _ (by rw [hLim0, hJN]; clear hPrev hlt hQ; omega), hLim0, hJN]
    refine ⟨fun hOkAB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    qbe_bool_hyp hOkAB; rw [hLim] at hOkAB
    obtain ⟨hOkA, hOkB⟩ := hOkAB
    let maW := mapShellLit nPi.toNat nCut.toNat lMap lOuts sMap laW
    let mbW := mapShellLit nPi.toNat nCut.toNat lMap lOuts sMap lbW
    refine stepCall (fun (ma, ()) m5 => m = m5 ∧ ma = BitVec.ofNat 64 maW.toNat)
      (hMapS _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val]
      exact ⟨bs, R, nLane, nShellW.toNat,
        by rw [bv64_u32_toNat]; exact laW.toNat_lt,
        hPiM, hCutM, hLaneM, hShellM,
        by rw [bv64_u32_toNat, ← u32_lsr1_toNat]; clear hPrev hlt hQ; omega,
        hLenL, hLenSM, hLen64, hLaneOutsBnd, hm,
        ⟨rfl, by rw [bv64_u32_toNat, u32_ofNat_eq_self]⟩⟩
    · rintro ⟨ma, ⟨⟩⟩ m5 ⟨rfl, rfl⟩
      refine stepCall (fun (mb, ()) m6 => m = m6 ∧ mb = BitVec.ofNat 64 mbW.toNat)
        (hMapS _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val]
        exact ⟨bs, R, nLane, nShellW.toNat,
          by rw [bv64_u32_toNat]; exact lbW.toNat_lt,
          hPiM, hCutM, hLaneM, hShellM,
          by rw [bv64_u32_toNat, ← u32_lsr1_toNat]; clear hPrev hlt hQ; omega,
          hLenL, hLenSM, hLen64, hLaneOutsBnd, hm,
          ⟨rfl, by rw [bv64_u32_toNat, u32_ofNat_eq_self]⟩⟩
      · rintro ⟨mb, ⟨⟩⟩ m6 ⟨rfl, rfl⟩; qbe_dsimp
        have hmi : (offShellMap + BitVec.ofNat 64 j).toNat = offShellMap.toNat + j := by
          rw [bv64_add_toNat _ _ (by rw [hJN]; clear hPrev hlt hQ; omega), hJN]
        refine hRd.step (idx := .var _) hmi (by clear hPrev hlt hQ; omega) ?_
        let tlW := word32At bs (offShellMap.toNat + j)
        let gmB := gateMatch tgtAig nPi.toNat maW mbW tlW
        refine stepCall (fun (gm, ()) m8 => m = m8 ∧ gm = BitVec.ofNat 64 (if gmB then 1 else 0))
          (hGate _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val]
          exact ⟨bs, R,
            by rw [bv64_u32_toNat]; exact maW.toNat_lt,
            by rw [bv64_u32_toNat]; exact mbW.toNat_lt,
            by rw [bv64_u32_toNat]; exact tlW.toNat_lt,
            hPiM, by rw [bv64_u32_toNat]; exact hTgtM,
            by rw [bv64_u32_toNat]; exact hLenT, hLen64, hm,
            ⟨rfl, by simp only [bv64_u32_toNat, u32_ofNat_eq_self]; rfl⟩⟩
        · rintro ⟨gm, ⟨⟩⟩ m8 ⟨rfl, rfl⟩; qbe_dsimp
          refine ⟨fun hGmEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
          have hGm : gmB = true := by
            have h1 := of_decide_eq_true hGmEq
            cases h : gmB <;> simp [h] at h1; rfl
          refine hlt (nShellW.toNat - (j + 1)) _ m
              (by dsimp only [nShellW]; clear hPrev hlt hQ; omega)
            ⟨rfl, j + 1, hjLt, rfl, bv64_ofNat_add_lit j 1 hB.2, extend_lt_succ hPrev ?_⟩
          rw [link_readAndPairs_getD hjLt]
          dsimp only [sMap]; rw [link_readWords_getD hjLt]
          exact ⟨hOkA, hOkB, hGm⟩

private theorem mulCutPassOut_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hMapS : ∀ xs m Q X, mapShellSpec xs m Q X →
      Γ "mul_cut_map_shell" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, passOutSpec xs m Q X → Func.wp Γ mulCutPassOutFn.body xs m Q X := by
  rintro ⟨buf, offTgtOuts, offLaneOuts, offShellOuts, offShellMap, nPi, ⟨⟩⟩ m Q X
    ⟨bs, R, nLane, hGe24, hPiM, hCutM, hOutM, hLaneM, hShellM, hLenTO, hLenL, hLenSO, hLenSM,
     hLen64, hLaneOutsBnd, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRd := rd32Bound_mulCut hRead hm hLen64
  let nCutW := word32At bs 1
  let nOutW := word32At bs 2
  let nShellW := word32At bs 5
  change nCutW.toNat < mulCutMaxCount at hCutM
  change nOutW.toNat < mulCutMaxCount at hOutM
  change nShellW.toNat < mulCutMaxCount at hShellM
  dsimp only [Func.wp, mulCutPassOutFn]
  refine hRd.imm 1 (by decide) (by omega) <|
    hRd.imm 2 (by decide) (by omega) <|
    hRd.imm 5 (by decide) (by omega) ?_
  qbe_dsimp
  have hPiCut : (nPi + BitVec.ofNat 64 nCutW.toNat).toNat = nPi.toNat + nCutW.toNat := by
    rw [bv64_add_toNat _ _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
  have hLim0 : (nPi + BitVec.ofNat 64 nCutW.toNat + 1).toNat = nPi.toNat + nCutW.toNat + 1 := by
    rw [bv64_add1 _ (by rw [hPiCut]; omega), hPiCut]
  have hSLim : (nPi + BitVec.ofNat 64 nCutW.toNat + 1 + BitVec.ofNat 64 nShellW.toNat).toNat =
      nPi.toNat + nCutW.toNat + 1 + nShellW.toNat := by
    rw [bv64_add_toNat _ _ (by rw [hLim0, bv64_u32_toNat]; omega), hLim0, bv64_u32_toNat]
  let lMap := readWords bs (offLaneOuts.toNat + nCutW.toNat) nLane
  let lOuts := readWords bs offLaneOuts.toNat nCutW.toNat
  let sMap := readWords bs offShellMap.toNat nShellW.toNat
  refine wp_loop_group
    (fun rem (oV, ()) mL => m = mL ∧ ∃ o : Nat, o ≤ nOutW.toNat ∧ rem = nOutW.toNat - o ∧
      oV = BitVec.ofNat 64 o ∧
      ∀ k < o,
        let sl := (readWords bs offShellOuts.toNat nOutW.toNat).getD k 0
        (sl >>> 1).toNat < nPi.toNat + nCutW.toNat + 1 + nShellW.toNat ∧
        mapShellLit nPi.toNat nCutW.toNat lMap lOuts sMap sl =
          (readWords bs offTgtOuts.toNat nOutW.toNat).getD k 0)
    ?_ (fun J hJ => by
      qbe_dsimp; exact hJ nOutW.toNat (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro J rem ⟨oV, ⟨⟩⟩ mL hlt ⟨rfl, o, hoLe, hrem, rfl, hPrev⟩
  subst hrem; qbe_dsimp
  have hB : o < 2 ^ 64 ∧ o + 1 < 2 ^ 64 := by clear hPrev hlt hQ; omega
  have hON := bv64_ofNat_toNat_lt hB.1
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe := bv64_ule_true_iff.mp hDone; rw [hON, bv64_u32_toNat] at hGe
    exact hQ 1#64 fun _ k hk => hPrev k (Nat.lt_of_lt_of_le hk hGe)
  · have hoLt := bv64_ule_false_iff.mp hCont; rw [hON, bv64_u32_toNat] at hoLt
    have hsi : (offShellOuts + BitVec.ofNat 64 o).toNat = offShellOuts.toNat + o := by
      rw [bv64_add_toNat _ _ (by rw [hON]; clear hPrev hlt hQ; omega), hON]
    refine hRd.step (idx := .var _) hsi (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
    let slW := word32At bs (offShellOuts.toNat + o)
    refine ⟨fun hOkS => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    dsimp only [nCutW, nShellW] at hSLim
    qbe_bool_hyp hOkS; rw [hSLim] at hOkS
    let msW := mapShellLit nPi.toNat nCutW.toNat lMap lOuts sMap slW
    refine stepCall (fun (ms, ()) m5 => m = m5 ∧ ms = BitVec.ofNat 64 msW.toNat)
      (hMapS _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val]
      exact ⟨bs, R, nLane, nShellW.toNat,
        by rw [bv64_u32_toNat]; exact slW.toNat_lt,
        hPiM, by rw [bv64_u32_toNat]; exact hCutM, hLaneM, hShellM,
        by rw [bv64_u32_toNat, bv64_u32_toNat, ← u32_lsr1_toNat]; exact hOkS,
        by rw [bv64_u32_toNat]; exact hLenL, hLenSM, hLen64,
        by intro c hc; rw [bv64_u32_toNat] at hc; exact hLaneOutsBnd c hc,
        hm, ⟨rfl, by simp only [bv64_u32_toNat, u32_ofNat_eq_self]; rfl⟩⟩
    · rintro ⟨ms, ⟨⟩⟩ m5 ⟨rfl, rfl⟩; qbe_dsimp
      have hti : (offTgtOuts + BitVec.ofNat 64 o).toNat = offTgtOuts.toNat + o := by
        rw [bv64_add_toNat _ _ (by rw [hON]; clear hPrev hlt hQ; omega), hON]
      refine hRd.step (idx := .var _) hti (by clear hPrev hlt hQ; omega) ?_; qbe_dsimp
      let tlW := word32At bs (offTgtOuts.toNat + o)
      refine ⟨fun hEqO => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hEqU : msW = tlW := u32_eq_of_bv64_eq (of_decide_eq_true hEqO)
      refine hlt (nOutW.toNat - (o + 1)) _ m
          (by dsimp only [nOutW]; clear hPrev hlt hQ; omega)
        ⟨rfl, o + 1, hoLt, rfl, bv64_ofNat_add_lit o 1 hB.2, extend_lt_succ hPrev ?_⟩
      rw [link_readWords_getD hoLt, link_readWords_getD hoLt]
      exact ⟨hOkS, hEqU⟩

/-! ## 4. Top-Level `mul_cut_check` WP Proof & `mulCutMod_ok` -/

private theorem mulCutCheck_wp (Γ : Env)
    (hRead  : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hPTgt  : ∀ xs m Q X, passTgtSpec xs m Q X →
      Γ "mul_cut_pass_tgt" [i64, i64, i64] [i64] xs m Q X)
    (hPCut  : ∀ xs m Q X, passCutSpec xs m Q X →
      Γ "mul_cut_pass_cut" [i64, i64, i64, i64] [i64] xs m Q X)
    (hPLane : ∀ xs m Q X, passLaneSpec xs m Q X →
      Γ "mul_cut_pass_lane" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hPSh   : ∀ xs m Q X, passShellSpec xs m Q X →
      Γ "mul_cut_pass_shell" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hPOut  : ∀ xs m Q X, passOutSpec xs m Q X →
      Γ "mul_cut_pass_out" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mulCutCheckSpec xs m Q X → Func.wp Γ mulCutCheckFn.body xs m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨bs, R, hLenEq, hLen64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  have hRd := rd32Bound_mulCut hRead hm hLen64
  dsimp only [Func.wp, mulCutCheckFn]; qbe_dsimp
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hNotShort => ?_⟩
  have hGe24 : 24 ≤ bs.length := by
    have := bv64_ult_false_iff.mp hNotShort; rw [hLenEq] at this; exact this
  let nPi    := (word32At bs 0).toNat
  let nCut   := (word32At bs 1).toNat
  let nOut   := (word32At bs 2).toNat
  let nTgt   := (word32At bs 3).toNat
  let nLane  := (word32At bs 4).toNat
  let nShell := (word32At bs 5).toNat
  refine hRd.hdr6 hGe24 ?_; qbe_dsimp
  refine ⟨fun hBAll => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  qbe_bool_hyp hBAll
  obtain ⟨⟨⟨hPiM, hCutM⟩, ⟨hOutM, hTgtM⟩⟩, ⟨hLaneM, hShellM⟩⟩ := hBAll
  change nPi < mulCutMaxCount at hPiM; change nCut < mulCutMaxCount at hCutM
  change nOut < mulCutMaxCount at hOutM; change nTgt < mulCutMaxCount at hTgtM
  change nLane < mulCutMaxCount at hLaneM; change nShell < mulCutMaxCount at hShellM
  have ⟨hOffLA, hOffLO, hOffSA, hOffSO, hWantN⟩ :=
    mulCutHeaderOffsets_eq bs hCutM hOutM hTgtM hLaneM hShellM
  refine ⟨fun hLenOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hLenMatch : bs.length = 4 * mulCutTotalWords nCut nOut nTgt nLane nShell := by
    have ht := congrArg BitVec.toNat (of_decide_eq_true hLenOk)
    rwa [hLenEq, hWantN] at ht
  have hOffTO : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< (1 : Nat))).toNat =
      offTgtOuts nTgt := by
    have h2 : (BitVec.ofNat 64 nTgt <<< (1 : Nat)).toNat = 2 * nTgt := by
      rw [bv64_shl1 _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
    rw [bv64_add_toNat _ _ (by rw [h2]; change 6 + _ < _; omega), h2]; rfl
  have hOffLM : (((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< (1 : Nat)) +
      BitVec.ofNat 64 nOut + (BitVec.ofNat 64 nLane <<< (1 : Nat))) +
      BitVec.ofNat 64 nCut).toNat = offLaneMap nTgt nOut nLane nCut := by
    dsimp only [nTgt, nOut, nLane, nCut]
    rw [bv64_add_toNat _ _ (by rw [hOffLO, bv64_u32_toNat]; omega), hOffLO, bv64_u32_toNat]; rfl
  have hOffSM : ((((((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< (1 : Nat)) +
      BitVec.ofNat 64 nOut + (BitVec.ofNat 64 nLane <<< (1 : Nat))) +
      BitVec.ofNat 64 nCut) + BitVec.ofNat 64 nLane) +
      (BitVec.ofNat 64 nShell <<< (1 : Nat))) + BitVec.ofNat 64 nOut).toNat =
      offShellMap nTgt nOut nLane nCut nShell := by
    dsimp only [nTgt, nOut, nLane, nCut, nShell]
    rw [bv64_add_toNat _ _ (by rw [hOffSO, bv64_u32_toNat]; omega), hOffSO, bv64_u32_toNat]; rfl
  have hLaneLim : (BitVec.ofNat 64 nPi + 1 + BitVec.ofNat 64 nLane).toNat = nPi + 1 + nLane := by
    have h1 : (BitVec.ofNat 64 nPi + 1).toNat = nPi + 1 := by
      rw [bv64_add1 _ (by rw [bv64_u32_toNat]; omega), bv64_u32_toNat]
    rw [bv64_add_toNat _ _ (by rw [h1, bv64_u32_toNat]; omega), h1, bv64_u32_toNat]
  change _ = offLaneAnds nTgt nOut at hOffLA
  change _ = offLaneOuts nTgt nOut nLane at hOffLO
  change _ = offShellAnds nTgt nOut nLane nCut at hOffSA
  change _ = offShellOuts nTgt nOut nLane nCut nShell at hOffSO
  let p : MulCutProblem :=
    { nPi        := nPi
    , nCut       := nCut
    , nOut       := nOut
    , tgt        := { A := nPi, nodes := readAndPairs bs offTgtAnds nTgt }
    , tgtOuts    := readWords bs (offTgtOuts nTgt) nOut
    , lanes      := { A := nPi, nodes := readAndPairs bs (offLaneAnds nTgt nOut) nLane }
    , laneOuts   := readWords bs (offLaneOuts nTgt nOut nLane) nCut
    , laneToTgt  := readWords bs (offLaneMap nTgt nOut nLane nCut) nLane
    , shell      := { A := nPi + nCut
                    , nodes := readAndPairs bs (offShellAnds nTgt nOut nLane nCut) nShell }
    , shellOuts  := readWords bs (offShellOuts nTgt nOut nLane nCut nShell) nOut
    , shellToTgt := readWords bs (offShellMap nTgt nOut nLane nCut nShell) nShell }
  have hParse : parseMulCutProblem bs = some p := by
    unfold parseMulCutProblem
    have hNS : ¬ bs.length < 24 := by omega
    simp only [hNS, ↓reduceIte]
    change (if (nPi < mulCutMaxCount && nCut < mulCutMaxCount &&
        nOut < mulCutMaxCount && nTgt < mulCutMaxCount && nLane < mulCutMaxCount &&
        nShell < mulCutMaxCount &&
        (bs.length == 4 * mulCutTotalWords nCut nOut nTgt nLane nShell)) = true
      then some p else none) = some p
    simp [hPiM, hCutM, hOutM, hTgtM, hLaneM, hShellM, hLenMatch]
  refine stepCall (fun (r0, ()) mA => m = mA ∧ (r0 = 1#64 → checkAigWf p.tgt = true))
    (hPTgt _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val]
    exact ⟨bs, R, by rw [bv64_u32_toNat]; exact hPiM, by rw [bv64_u32_toNat]; exact hTgtM,
      by rw [bv64_u32_toNat, hLenMatch]; unfold mulCutTotalWords; omega, hLen64, hm,
      fun rc hrc => ⟨rfl, by rw [bv64_u32_toNat, bv64_u32_toNat] at hrc; exact hrc⟩⟩
  · rintro ⟨r0, ⟨⟩⟩ mA ⟨rfl, hR0⟩; qbe_dsimp
    refine ⟨fun hOk0 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hTgtWfB := hR0 (of_decide_eq_true hOk0)
    refine stepCall (fun (r1, ()) mB => m = mB ∧
        (r1 = 1#64 → ∀ c, c < nCut →
          ((word32At bs (offLaneOuts nTgt nOut nLane + c)) >>> 1).toNat < nPi + 1 + nLane))
      (hPCut _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val]
      exact ⟨bs, R,
        by rw [hOffLO, bv64_u32_toNat, hLenMatch]; unfold offLaneOuts mulCutTotalWords; omega,
        hLen64, hm, fun rc hrc => ⟨rfl, by
          dsimp only [nTgt, nOut, nLane, nPi] at hOffLO hLaneLim
          rw [hOffLO, bv64_u32_toNat, hLaneLim] at hrc; exact hrc⟩⟩
    · rintro ⟨r1, ⟨⟩⟩ mB ⟨rfl, hR1⟩; qbe_dsimp
      refine ⟨fun hOk1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hLaneOutsBnd := hR1 (of_decide_eq_true hOk1)
      refine stepCall (fun (r2, ()) mC => m = mC ∧
          (r2 = 1#64 → ∀ i, i < nLane →
            let (la, lb) := p.lanes.nodes.getD i (0, 0)
            (la >>> 1).toNat < nPi + 1 + i ∧ (lb >>> 1).toNat < nPi + 1 + i ∧
            gateMatch p.tgt nPi (mapLaneLit nPi p.laneToTgt la)
              (mapLaneLit nPi p.laneToTgt lb) (p.laneToTgt.getD i 0) = true))
        (hPLane _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val]
        exact ⟨bs, R, by rw [bv64_u32_toNat]; exact hPiM, by rw [bv64_u32_toNat]; exact hTgtM,
          by rw [bv64_u32_toNat]; exact hLaneM,
          by rw [bv64_u32_toNat, hLenMatch]; unfold mulCutTotalWords; omega,
          by rw [hOffLA, bv64_u32_toNat, hLenMatch]; unfold offLaneAnds mulCutTotalWords; omega,
          by rw [hOffLM, bv64_u32_toNat, hLenMatch]; unfold offLaneMap mulCutTotalWords; omega,
          hLen64, hm, fun rc hrc => ⟨rfl, by
            dsimp only [nTgt, nOut, nLane, nCut] at hOffLA hOffLM
            rw [hOffLA, hOffLM, bv64_u32_toNat, bv64_u32_toNat, bv64_u32_toNat] at hrc
            exact hrc⟩⟩
      · rintro ⟨r2, ⟨⟩⟩ mC ⟨rfl, hR2⟩; qbe_dsimp
        refine ⟨fun hOk2 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        have hLanePass := hR2 (of_decide_eq_true hOk2)
        refine stepCall (fun (r3, ()) mD => m = mD ∧
            (r3 = 1#64 → ∀ j, j < nShell →
              let (la, lb) := p.shell.nodes.getD j (0, 0)
              (la >>> 1).toNat < nPi + nCut + 1 + j ∧
              (lb >>> 1).toNat < nPi + nCut + 1 + j ∧
              gateMatch p.tgt nPi
                (mapShellLit nPi nCut p.laneToTgt p.laneOuts p.shellToTgt la)
                (mapShellLit nPi nCut p.laneToTgt p.laneOuts p.shellToTgt lb)
                (p.shellToTgt.getD j 0) = true))
          (hPSh _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val]
          exact ⟨bs, R, nLane, hGe24,
            by rw [bv64_u32_toNat]; exact hPiM, by rw [bv64_u32_toNat]; exact hCutM,
            hTgtM, hLaneM, hShellM,
            by rw [hLenMatch]; unfold mulCutTotalWords; omega,
            by rw [hOffLO, bv64_u32_toNat, hLenMatch]; unfold offLaneOuts mulCutTotalWords; omega,
            by rw [hOffSA, hLenMatch]; unfold offShellAnds mulCutTotalWords; omega,
            by rw [hOffSM, hLenMatch]; unfold offShellMap mulCutTotalWords; omega,
            hLen64,
            by intro c hc; rw [hOffLO, bv64_u32_toNat]
               exact hLaneOutsBnd c (by rw [bv64_u32_toNat] at hc; exact hc),
            hm, fun rc hrc => ⟨rfl, by
              dsimp only [nTgt, nOut, nLane, nCut, nShell] at hOffLO hOffSA hOffSM
              rw [hOffLO, hOffSA, hOffSM, bv64_u32_toNat, bv64_u32_toNat] at hrc
              exact hrc⟩⟩
        · rintro ⟨r3, ⟨⟩⟩ mD ⟨rfl, hR3⟩; qbe_dsimp
          refine ⟨fun hOk3 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
          have hShellPass := hR3 (of_decide_eq_true hOk3)
          refine stepCall (fun (r4, ()) mE => m = mE ∧
              (r4 = 1#64 → ∀ o, o < nOut →
                let sl := p.shellOuts.getD o 0
                (sl >>> 1).toNat < nPi + nCut + 1 + nShell ∧
                mapShellLit nPi nCut p.laneToTgt p.laneOuts p.shellToTgt sl =
                  p.tgtOuts.getD o 0))
            (hPOut _ m _ X ?_) ?_
          · dsimp only [vals, Arg.val]
            exact ⟨bs, R, nLane, hGe24,
              by rw [bv64_u32_toNat]; exact hPiM, hCutM, hOutM, hLaneM, hShellM,
              by rw [hOffTO, hLenMatch]; unfold offTgtOuts mulCutTotalWords; omega,
              by rw [hOffLO, hLenMatch]; unfold offLaneOuts mulCutTotalWords; omega,
              by rw [hOffSO, hLenMatch]; unfold offShellOuts mulCutTotalWords; omega,
              by rw [hOffSM, hLenMatch]; unfold offShellMap mulCutTotalWords; omega,
              hLen64,
              by intro c hc; rw [hOffLO, bv64_u32_toNat]; exact hLaneOutsBnd c hc,
              hm, fun rc hrc => ⟨rfl, by
                dsimp only [nTgt, nOut, nLane, nCut, nShell] at hOffTO hOffLO hOffSO hOffSM
                rw [hOffTO, hOffLO, hOffSO, hOffSM, bv64_u32_toNat] at hrc
                exact hrc⟩⟩
          · rintro ⟨r4, ⟨⟩⟩ mE ⟨rfl, hR4⟩; qbe_dsimp
            refine hQ r4 fun h1 => ⟨p, hParse, ?_⟩
            have hOutPass := hR4 h1
            unfold checkAigCutSubst
            have hSz1 : p.lanes.nodes.size = nLane := by simp [p, readAndPairs]
            have hSz2 : p.shell.nodes.size = nShell := by simp [p, readAndPairs]
            have hSz3 : p.tgtOuts.size = nOut := by simp [p, readWords]
            have hSz4 : p.laneOuts.size = nCut := by simp [p, readWords]
            have hSz5 : p.laneToTgt.size = nLane := by simp [p, readWords]
            have hSz6 : p.shellOuts.size = nOut := by simp [p, readWords]
            have hSz7 : p.shellToTgt.size = nShell := by simp [p, readWords]
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
              List.mem_range, beq_iff_eq]
            refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hSz3⟩, hSz4⟩,
              by rw [hSz5, hSz1]⟩, hSz6⟩, by rw [hSz7, hSz2]⟩,
              hTgtWfB⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
            · intro c hc
              rw [hSz1]
              change ((readWords bs (offLaneOuts nTgt nOut nLane) nCut).getD c 0 >>> 1).toNat < _
              rw [link_readWords_getD hc]; exact hLaneOutsBnd c hc
            · intro i hi
              have hi' : i < nLane := hSz1 ▸ hi
              have hLP := hLanePass i hi'
              exact ⟨⟨hLP.1, hLP.2.1⟩, hLP.2.2⟩
            · intro j hj
              have hj' : j < nShell := hSz2 ▸ hj
              have hSP := hShellPass j hj'
              exact ⟨⟨hSP.1, hSP.2.1⟩, hSP.2.2⟩
            · intro o ho
              rw [hSz2]; exact hOutPass o ho

/-- Complete `ModuleOk` soundness certificate for all `40` functions of `mulCutMod` (`<= std3`). -/
public theorem mulCutMod_ok : ModuleOk mulCutEnv mulCutMod :=
  Module.moduleOk_of_checkAcyclic mulCutMod_acyclic
    (fun f hf => by
      simp only [mulCutMod, mulCutLinkFns, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hf
      rcases hf with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mulCutReadU32_wf
      · exact mulCutMapLane_wf
      · exact mulCutMapShell_wf
      · exact mulCutGateMatch_wf
      · exact mulCutPassTgt_wf
      · exact mulCutPassCut_wf
      · exact mulCutPassLane_wf
      · exact mulCutPassShell_wf
      · exact mulCutPassOut_wf
      · exact mulCutCheck_wf
      · exact mulCutLinkCheckCec2Gates_wf
      · exact mulCutLinkCheckCec2Outs_wf
      · exact mulCutLinkCheckCec2_wf
      · exact mulCutLinkCheckCutHdr_wf
      · exact mulCutLinkCheckTgtGates_wf
      · exact mulCutLinkCheckTgtOuts_wf
      · exact mulCutLinkCheckShellPiMap_wf
      · exact mulCutLinkCecGateMatch_wf
      · exact mulCutLinkMapShellLit_wf
      · exact mulCutLinkCheckShellGates_wf
      · exact mulCutLinkCheckShellOuts_wf
      · exact mulCutLinkCheckBvpVars_wf
      · exact mulCutLinkCheckBvpCore_wf
      · exact mulCutLinkCheckBvpChains_wf
      · exact mulCutLinkCheckBvpTail_wf
      · exact mulCutLinkCheckBvpWf_wf
      · exact mulCutLinkBvpGateMatch_wf
      · exact mulCutLinkCheckBvpVarBounds_wf
      · exact mulCutLinkCheckBvpPiMap_wf
      · exact mulCutLinkMapBvpLit_wf
      · exact mulCutLinkCheckLaneGates_wf
      · exact mulCutLinkCheckLaneOuts_wf
      · exact mulCutLinkCheckOneLane_wf
      · exact mulCutLinkCheckSlices_wf
      · exact mulCutLinkCheckCutCover_wf
      · exact mulCutLinkCheckAllLanes_wf
      · exact mulCutLinkCheckDims_wf
      · exact mulCutLinkCheckTgtPart_wf
      · exact mulCutLinkCheckShellPart_wf
      · exact mulCutLinkCheck_wf)
    (fun f hf xs m Q X hc => by
      simp only [mulCutMod, mulCutLinkFns, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hf
      rcases hf with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mulCutReadU32_wp mulCutEnv xs m Q X hc
      · exact mulCutMapLane_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutMapShell_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutGateMatch_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutPassTgt_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutPassCut_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutPassLane_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutPassShell_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutPassOut_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutCheck_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckCec2Gates_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckCec2Outs_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckCec2_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckCutHdr_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckTgtGates_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckTgtOuts_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckShellPiMap_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCecGateMatch_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkMapShellLit_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckShellGates_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckShellOuts_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          xs m Q X hc
      · exact mulCutLinkCheckBvpVars_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckBvpCore_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckBvpChains_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckBvpTail_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          xs m Q X hc
      · exact mulCutLinkCheckBvpWf_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkBvpGateMatch_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckBvpVarBounds_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckBvpPiMap_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          xs m Q X hc
      · exact mulCutLinkMapBvpLit_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckLaneGates_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckLaneOuts_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          xs m Q X hc
      · exact mulCutLinkCheckOneLane_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckSlices_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckCutCover_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          xs m Q X hc
      · exact mulCutLinkCheckAllLanes_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckDims_wp mulCutEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheckTgtPart_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          xs m Q X hc
      · exact mulCutLinkCheckShellPart_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact mulCutLinkCheck_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc)

end LeanQbe.T.Examples.Cec.MulCutNative
