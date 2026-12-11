/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.MulCutNative.Program
public import LeanQbe.T.Examples.Cec.MulCutNative.LinkProofsC
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.OpsLemmas

public section

/-!
# Read-Only Weakest-Precondition Proofs for `MulCutNative`
  (`LeanQbe.T.Examples.Cec.MulCutNative.Proofs`)

Modular, strictly `<= std3` (`0` `sorry`, `0` warnings) `ModuleOk` proof for all `10` functions of
`mulCutMod`. Because every function is strictly read-only, the memory state `m` is preserved
verbatim across all calls and loops.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.MulCutNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bitblast.Ref

/-! ## 1. Function Specifications & Module Environment (`mulCutEnv`) -/

/-- Spec for `mul_cut_map_lane(%buf, %offLaneMap, %nPi, %lit) -> l`. -/
def mapLaneSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (buf, offLaneMap, nPi, lit, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop) (nLane : Nat),
      lit.toNat < 2 ^ 32 ∧
      lit.toNat / 2 < nPi.toNat + 1 + nLane ∧
      4 * (offLaneMap.toNat + nLane) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (bytes buf bs ⋆ R) m ∧
      Q (BitVec.ofNat 64
          (mapLaneLit nPi.toNat (readWords bs offLaneMap.toNat nLane)
            (UInt32.ofNat lit.toNat)).toNat, ()) m

/-- Spec for `mul_cut_map_shell(%buf, %offLaneOuts, %offShellMap, %nPi, %nCut, %lit) -> l`. -/
def mapShellSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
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

/-- Spec for `mul_cut_gate_match(%buf, %nPi, %nTgt, %ma, %mb, %tl) -> l`. -/
def gateMatchSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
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

/-- Spec for Pass 0 (`mul_cut_pass_tgt`). -/
def passTgtSpec : Spec [i64, i64, i64] [i64] := fun (buf, nPi, nTgt, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    nPi.toNat < mulCutMaxCount ∧ nTgt.toNat < mulCutMaxCount ∧
    4 * (6 + 2 * nTgt.toNat) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
    (bytes buf bs ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 1#64 → checkAigWf { A := nPi.toNat, nodes := readAndPairs bs 6 nTgt.toNat } = true) →
      Q (rc, ()) m

/-- Spec for Pass 1 (`mul_cut_pass_cut`). -/
def passCutSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (buf, offLaneOuts, nCut, laneLim, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      4 * (offLaneOuts.toNat + nCut.toNat) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (bytes buf bs ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ c, c < nCut.toNat →
          ((word32At bs (offLaneOuts.toNat + c)) >>> 1).toNat < laneLim.toNat) →
        Q (rc, ()) m

/-- Spec for Pass 2 (`mul_cut_pass_lane`). -/
def passLaneSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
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

/-- Spec for Pass 3 (`mul_cut_pass_shell`). -/
def passShellSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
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

/-- Spec for Pass 4 (`mul_cut_pass_out`). -/
def passOutSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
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
@[expose] def mulCutCheckSpec : Spec [i64, i64] [i64] := fun (buf, len, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    len.toNat = bs.length ∧ bs.length ≤ 2 ^ 64 ∧
    (bytes buf bs ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 1#64 → ∃ p : MulCutProblem,
        parseMulCutProblem bs = some p ∧ checkAigCutSubst p = true) →
      Q (rc, ()) m

/-- Complete environment assigning verified specs to all `40` functions of `mulCutMod`. -/
def mulCutEnv : Env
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

/-! ## 2. Small `BitVec 64` / `UInt32` Arithmetic Bridge Lemmas -/

private theorem stepCall {Γ : Env} {as bs rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} (P : Post bs)
    (hcall : Γ f as bs (vals args) m P X) (hk : ∀ r m', P r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (as := as) (bs := bs) args k) m :=
  ⟨P, X, hcall, hk, fun _ _ _ _ hx => hx⟩

private theorem bv64_shl2_eq {x : BitVec 64} (hx : 4 * x.toNat < 2 ^ 64) :
    (x <<< 2) = BitVec.ofNat 64 (4 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm 4,
    Nat.mod_eq_of_lt (by omega : x.toNat * 4 < 2 ^ 64)]

private theorem bv64_shl1_eq {x : BitVec 64} (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< 1) = BitVec.ofNat 64 (2 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm 2,
    Nat.mod_eq_of_lt (by omega : x.toNat * 2 < 2 ^ 64)]

private theorem bv64_lshr1_toNat (x : BitVec 64) :
    (x >>> 1).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_and1_toNat (x : BitVec 64) :
    (x &&& 1).toNat = x.toNat % 2 := by
  simp [BitVec.toNat_and, Nat.and_one_is_mod]

private theorem u32_lsr1_toNat (w : UInt32) : (w >>> 1).toNat = w.toNat / 2 := by
  rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by decide : 1 < 32), Nat.shiftRight_eq_div_pow]

private theorem u32_ofNat_toNat_lt {n : Nat} (hn : n < 2 ^ 32) :
    (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn]

private theorem u32_ofNat_eq_self (w : UInt32) : UInt32.ofNat w.toNat = w := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp

private theorem u32_ofNat_lsr1_toNat {n : Nat} (hn : n < 2 ^ 32) :
    ((UInt32.ofNat n) >>> 1).toNat = n / 2 := by
  rw [u32_lsr1_toNat, u32_ofNat_toNat_lt hn]

private theorem u32_ofNat_and1_toNat {n : Nat} (hn : n < 2 ^ 32) :
    ((UInt32.ofNat n) &&& 1).toNat = n % 2 := by
  rw [UInt32.toNat_and, u32_ofNat_toNat_lt hn,
      show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]

private theorem u32_ofNat_xor_and1_bv64 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 64 a ^^^ (BitVec.ofNat 64 b &&& 1)) =
      BitVec.ofNat 64 ((UInt32.ofNat a ^^^ (UInt32.ofNat b &&& 1)).toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hb2 : b % 2 < 2 ^ 32 := by omega
  have hlt : a ^^^ (b % 2) < 2 ^ 32 := Nat.xor_lt_two_pow ha hb2
  rw [BitVec.toNat_xor, bv64_and1_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), UInt32.toNat_xor, u32_ofNat_toNat_lt ha,
      u32_ofNat_and1_toNat hb, Nat.mod_eq_of_lt (by omega : a ^^^ (b % 2) < 2 ^ 64)]

private theorem readWords_getD {bs : List UInt8} {off count k : Nat} (hk : k < count) :
    (readWords bs off count).getD k 0 = word32At bs (off + k) := by
  unfold readWords; simp [Array.getD, hk]

private theorem readAndPairs_getD {bs : List UInt8} {off count k : Nat} (hk : k < count) :
    (readAndPairs bs off count).getD k (0, 0) =
      (word32At bs (off + 2 * k), word32At bs (off + 2 * k + 1)) := by
  unfold readAndPairs; simp [Array.getD, hk]

private theorem u32_beq_eq_bv64_beq {a b : BitVec 64} (ha : a.toNat < 2 ^ 32)
    (hb : b.toNat < 2 ^ 32) :
    (UInt32.ofNat a.toNat == UInt32.ofNat b.toNat) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a.toNat ≠ b.toNat := fun he => h (BitVec.eq_of_toNat_eq he)
    have hu : UInt32.ofNat a.toNat ≠ UInt32.ofNat b.toNat := fun he => by
      have ht := congrArg UInt32.toNat he
      rw [u32_ofNat_toNat_lt ha, u32_ofNat_toNat_lt hb] at ht
      exact hne ht
    have h1 : (UInt32.ofNat a.toNat == UInt32.ofNat b.toNat) = false := beq_eq_false_iff_ne.mpr hu
    have h2 : (a == b) = false := beq_eq_false_iff_ne.mpr h
    rw [h1, h2]

private theorem bv64_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1).toNat = a.toNat + 1 :=
  bv64_add_toNat (by simpa using h)

private theorem bv64_add6_toNat {a : BitVec 64} (h : 6 + a.toNat < 2 ^ 64) :
    (6 + a).toNat = 6 + a.toNat :=
  bv64_add_toNat (by simpa using h)

private theorem bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le h

private theorem bv64_sub1_toNat {a : BitVec 64} (h : 1 ≤ a.toNat) :
    (a - 1).toNat = a.toNat - 1 :=
  bv64_sub_toNat (by simpa using h)

private theorem bv64_ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv64_ofNat_add {a b : Nat} (h : a + b < 2 ^ 64) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 a).toNat = a := bv64_ofNat_toNat_lt (by omega)
  have h2 : (BitVec.ofNat 64 b).toNat = b := bv64_ofNat_toNat_lt (by omega)
  rw [bv64_add_toNat (by rw [h1, h2]; exact h), h1, h2, bv64_ofNat_toNat_lt h]

private theorem bv64_ofNat_add1 {a : Nat} (h : a + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 a + 1) = BitVec.ofNat 64 (a + 1) :=
  bv64_ofNat_add (b := 1) h

private theorem bv64_ofNat_add6 {a : Nat} (h : 6 + a < 2 ^ 64) :
    (6 + BitVec.ofNat 64 a) = BitVec.ofNat 64 (6 + a) :=
  bv64_ofNat_add (a := 6) h

private theorem bv64_ofNat_lt64_word (w : UInt32) : (BitVec.ofNat 64 w.toNat).toNat = w.toNat :=
  bv64_ofNat_toNat_lt (Nat.lt_trans w.toBitVec.isLt (by decide))

private theorem word32At_toNat_lt (bs : List UInt8) (idx : Nat) :
    (word32At bs idx).toNat < 2 ^ 32 :=
  (word32At bs idx).toBitVec.isLt

private theorem bv64_lshr1_ule_true {a b : BitVec 64} (h : (a >>> 1).ule b = true) :
    a.toNat / 2 ≤ b.toNat := by
  rw [BitVec.ule, bv64_lshr1_toNat] at h; exact of_decide_eq_true h

private theorem bv64_lshr1_ule_false {a b : BitVec 64} (h : (a >>> 1).ule b = false) :
    ¬(a.toNat / 2 ≤ b.toNat) := by
  rw [BitVec.ule, bv64_lshr1_toNat] at h; exact of_decide_eq_false h

private theorem bv64_ofNat_toNat_symm (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by simp)

/-! ## 3. Helper Function WP Proofs (`read_u32`, `map_lane`, `map_shell`, `gate_match`) -/

theorem mulCutReadU32_wp (Γ : Env) :
    ∀ xs m Q X, readU32Spec xs m Q X → Func.wp Γ mulCutReadU32Fn.body xs m Q X := by
  rintro ⟨buf, idx, ⟨⟩⟩ m Q X ⟨bs, R, hoff, hlen, hm, hQ⟩
  dsimp only [Func.wp, mulCutReadU32Fn]
  t_wp_unfold
  have hshl : (idx <<< 2) = BitVec.ofNat 64 (4 * idx.toNat) := bv64_shl2_eq (by omega)
  have hld := loadVal_bytes_u32 (base := buf) (bs := bs) (off := 4 * idx.toNat) hoff hlen hm
  rw [hshl, hld]
  refine ⟨_, rfl, ?_⟩
  have hw : BitVec.setWidth 64
      (BitVec.ofNat 32 (bs[4 * idx.toNat]'(by omega)).toNat |||
       (BitVec.ofNat 32 (bs[4 * idx.toNat + 1]'(by omega)).toNat <<< 8) |||
       (BitVec.ofNat 32 (bs[4 * idx.toNat + 2]'(by omega)).toNat <<< 16) |||
       (BitVec.ofNat 32 (bs[4 * idx.toNat + 3]'(by omega)).toNat <<< 24)) =
      BitVec.ofNat 64 (word32At bs idx.toNat).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, bv64_ofNat_lt64_word]
    have hbv : word32AtBv bs idx.toNat =
        BitVec.ofNat 32 (bs[4 * idx.toNat]'(by omega)).toNat |||
        (BitVec.ofNat 32 (bs[4 * idx.toNat + 1]'(by omega)).toNat <<< 8) |||
        (BitVec.ofNat 32 (bs[4 * idx.toNat + 2]'(by omega)).toNat <<< 16) |||
        (BitVec.ofNat 32 (bs[4 * idx.toNat + 3]'(by omega)).toNat <<< 24) := by
      unfold word32AtBv
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 4 * idx.toNat < bs.length),
        List.getElem?_eq_getElem (by omega : 4 * idx.toNat + 1 < bs.length),
        List.getElem?_eq_getElem (by omega : 4 * idx.toNat + 2 < bs.length),
        List.getElem?_eq_getElem (by omega : 4 * idx.toNat + 3 < bs.length),
        Option.getD_some]
    rw [← hbv, Nat.mod_eq_of_lt (Nat.lt_trans (word32AtBv bs idx.toNat).isLt (by decide))]
    rfl
  simpa only [hw] using hQ

theorem mulCutMapLane_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mapLaneSpec xs m Q X → Func.wp Γ mulCutMapLaneFn.body xs m Q X := by
  rintro ⟨buf, offLaneMap, nPi, lit, ⟨⟩⟩ m Q X
    ⟨bs, R, nLane, hLit32, hLitBnd, hLenBnd, hLen64, hm, hQ⟩
  dsimp only [Func.wp, mulCutMapLaneFn]
  t_wp_unfold
  have hvEq : (lit >>> 1).toNat = lit.toNat / 2 := bv64_lshr1_toNat lit
  refine ⟨fun hLe => ?_, fun hGt => ?_⟩
  · have hPi : lit.toNat / 2 ≤ nPi.toNat := bv64_lshr1_ule_true hLe
    have hMap : BitVec.ofNat 64 (mapLaneLit nPi.toNat (readWords bs offLaneMap.toNat nLane)
        (UInt32.ofNat lit.toNat)).toNat = lit := by
      unfold mapLaneLit
      rw [u32_ofNat_lsr1_toNat hLit32]
      simp only [hPi, ↓reduceIte, u32_ofNat_toNat_lt hLit32, ← bv64_ofNat_toNat_symm]
    simpa only [hMap] using hQ
  · have hNotPi : ¬(lit.toNat / 2 ≤ nPi.toNat) := bv64_lshr1_ule_false hGt
    have hgi : ((lit >>> 1) - nPi - 1).toNat = lit.toNat / 2 - nPi.toNat - 1 := by
      rw [bv64_sub1_toNat (by rw [bv64_sub_toNat (by rw [hvEq]; omega), hvEq]; omega),
          bv64_sub_toNat (by rw [hvEq]; omega), hvEq]
    have hgiLt : lit.toNat / 2 - nPi.toNat - 1 < nLane := by omega
    have hwidx : (offLaneMap + ((lit >>> 1) - nPi - 1)).toNat =
        offLaneMap.toNat + (lit.toNat / 2 - nPi.toNat - 1) := by
      rw [bv64_add_toNat (by rw [hgi]; omega), hgi]
    let wMapped := word32At bs (offLaneMap.toNat + (lit.toNat / 2 - nPi.toNat - 1))
    refine stepCall (fun (v, ()) m' => m = m' ∧ v = BitVec.ofNat 64 wMapped.toNat)
      (hRead _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val]
      exact ⟨bs, R, by rw [hwidx]; omega, hLen64, hm, ⟨rfl, by rw [hwidx]⟩⟩
    · rintro ⟨v, ⟨⟩⟩ m' ⟨rfl, rfl⟩
      t_wp_unfold
      have hRes : (BitVec.ofNat 64 wMapped.toNat ^^^ (lit &&& 1)) =
          BitVec.ofNat 64 (mapLaneLit nPi.toNat (readWords bs offLaneMap.toNat nLane)
            (UInt32.ofNat lit.toNat)).toNat := by
        conv => lhs; arg 2; rw [bv64_ofNat_toNat_symm lit]
        rw [u32_ofNat_xor_and1_bv64 (word32At_toNat_lt _ _) hLit32]
        unfold mapLaneLit
        rw [u32_ofNat_lsr1_toNat hLit32]
        simp only [hNotPi, ↓reduceIte, readWords_getD hgiLt, u32_ofNat_eq_self]
      simpa only [hRes] using hQ

theorem mulCutMapShell_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hMapL : ∀ xs m Q X, mapLaneSpec xs m Q X →
      Γ "mul_cut_map_lane" [i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mapShellSpec xs m Q X → Func.wp Γ mulCutMapShellFn.body xs m Q X := by
  rintro ⟨buf, offLaneOuts, offShellMap, nPi, nCut, lit, ⟨⟩⟩ m Q X
    ⟨bs, R, nLane, nShell, hLit32, hPiM, hCutM, hLaneM, hShellM, hLitBnd,
     hLenL, hLenS, hLen64, hLaneOutsBnd, hm, hQ⟩
  dsimp only [Func.wp, mulCutMapShellFn]
  t_wp_unfold
  have hvEq : (lit >>> 1).toNat = lit.toNat / 2 := bv64_lshr1_toNat lit
  refine ⟨fun hLe1 => ?_, fun hGt1 => ?_⟩
  · have hPi : lit.toNat / 2 ≤ nPi.toNat := bv64_lshr1_ule_true hLe1
    have hMap : BitVec.ofNat 64
        (mapShellLit nPi.toNat nCut.toNat
          (readWords bs (offLaneOuts.toNat + nCut.toNat) nLane)
          (readWords bs offLaneOuts.toNat nCut.toNat)
          (readWords bs offShellMap.toNat nShell)
          (UInt32.ofNat lit.toNat)).toNat = lit := by
      unfold mapShellLit
      rw [u32_ofNat_lsr1_toNat hLit32]
      simp only [hPi, ↓reduceIte, u32_ofNat_toNat_lt hLit32, ← bv64_ofNat_toNat_symm]
    simpa only [hMap] using hQ
  · have hNotPi : ¬(lit.toNat / 2 ≤ nPi.toNat) := bv64_lshr1_ule_false hGt1
    have hPiCut : (nPi + nCut).toNat = nPi.toNat + nCut.toNat :=
      bv64_add_toNat (by dsimp [mulCutMaxCount] at hPiM hCutM; omega)
    refine ⟨fun hLe2 => ?_, fun hGt2 => ?_⟩
    · have hCut : lit.toNat / 2 ≤ nPi.toNat + nCut.toNat := by
        have h := bv64_lshr1_ule_true hLe2; rwa [hPiCut] at h
      have hci : ((lit >>> 1) - nPi - 1).toNat = lit.toNat / 2 - nPi.toNat - 1 := by
        rw [bv64_sub1_toNat (by rw [bv64_sub_toNat (by rw [hvEq]; omega), hvEq]; omega),
            bv64_sub_toNat (by rw [hvEq]; omega), hvEq]
      have hciLt : lit.toNat / 2 - nPi.toNat - 1 < nCut.toNat := by omega
      have hloIdx : (offLaneOuts + ((lit >>> 1) - nPi - 1)).toNat =
          offLaneOuts.toNat + (lit.toNat / 2 - nPi.toNat - 1) := by
        rw [bv64_add_toNat (by rw [hci]; omega), hci]
      let laneLit := word32At bs (offLaneOuts.toNat + (lit.toNat / 2 - nPi.toNat - 1))
      refine stepCall (fun (ll, ()) m1 => m = m1 ∧ ll = BitVec.ofNat 64 laneLit.toNat)
        (hRead _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val]
        exact ⟨bs, R, by rw [hloIdx]; omega, hLen64, hm, ⟨rfl, by rw [hloIdx]⟩⟩
      · rintro ⟨ll, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        t_wp_unfold
        have hOffLM : (offLaneOuts + nCut).toNat = offLaneOuts.toNat + nCut.toNat :=
          bv64_add_toNat (by omega)
        have hLLN := bv64_ofNat_lt64_word laneLit
        let mappedL :=
          mapLaneLit nPi.toNat (readWords bs (offLaneOuts.toNat + nCut.toNat) nLane) laneLit
        refine stepCall (fun (mv, ()) m2 => m = m2 ∧ mv = BitVec.ofNat 64 mappedL.toNat)
          (hMapL _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val]
          exact ⟨bs, R, nLane,
            by rw [hLLN]; exact laneLit.toBitVec.isLt,
            by rw [hLLN, ← u32_lsr1_toNat]; exact hLaneOutsBnd _ hciLt,
            by rw [hOffLM]; exact hLenL, hLen64, hm,
            ⟨rfl, by rw [hOffLM, hLLN, u32_ofNat_eq_self]⟩⟩
        · rintro ⟨mv, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
          t_wp_unfold
          have hRes : (BitVec.ofNat 64 mappedL.toNat ^^^ (lit &&& 1)) =
              BitVec.ofNat 64 (mapShellLit nPi.toNat nCut.toNat
                (readWords bs (offLaneOuts.toNat + nCut.toNat) nLane)
                (readWords bs offLaneOuts.toNat nCut.toNat)
                (readWords bs offShellMap.toNat nShell)
                (UInt32.ofNat lit.toNat)).toNat := by
            conv => lhs; arg 2; rw [bv64_ofNat_toNat_symm lit]
            rw [u32_ofNat_xor_and1_bv64 (a := mappedL.toNat) mappedL.toBitVec.isLt hLit32]
            unfold mapShellLit
            rw [u32_ofNat_lsr1_toNat hLit32]
            simp only [hNotPi, hCut, ↓reduceIte, readWords_getD hciLt, u32_ofNat_eq_self]
            rfl
          simpa only [hRes] using hQ
    · have hNotCut : ¬(lit.toNat / 2 ≤ nPi.toNat + nCut.toNat) := by
        have h := bv64_lshr1_ule_false hGt2; rwa [hPiCut] at h
      have hgi : ((lit >>> 1) - (nPi + nCut) - 1).toNat =
          lit.toNat / 2 - (nPi.toNat + nCut.toNat) - 1 := by
        have hSub : ((lit >>> 1) - (nPi + nCut)).toNat =
            lit.toNat / 2 - (nPi.toNat + nCut.toNat) := by
          rw [bv64_sub_toNat (by rw [hvEq, hPiCut]; omega), hvEq, hPiCut]
        rw [bv64_sub1_toNat (by rw [hSub]; omega), hSub]
      have hgiLt : lit.toNat / 2 - (nPi.toNat + nCut.toNat) - 1 < nShell := by omega
      have hsmIdx : (offShellMap + ((lit >>> 1) - (nPi + nCut) - 1)).toNat =
          offShellMap.toNat + (lit.toNat / 2 - (nPi.toNat + nCut.toNat) - 1) := by
        rw [bv64_add_toNat (by rw [hgi]; omega), hgi]
      let mappedS :=
        word32At bs (offShellMap.toNat + (lit.toNat / 2 - (nPi.toNat + nCut.toNat) - 1))
      refine stepCall (fun (mv, ()) m1 => m = m1 ∧ mv = BitVec.ofNat 64 mappedS.toNat)
        (hRead _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val]
        exact ⟨bs, R, by rw [hsmIdx]; omega, hLen64, hm, ⟨rfl, by rw [hsmIdx]⟩⟩
      · rintro ⟨mv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        t_wp_unfold
        have hRes : (BitVec.ofNat 64 mappedS.toNat ^^^ (lit &&& 1)) =
            BitVec.ofNat 64 (mapShellLit nPi.toNat nCut.toNat
              (readWords bs (offLaneOuts.toNat + nCut.toNat) nLane)
              (readWords bs offLaneOuts.toNat nCut.toNat)
              (readWords bs offShellMap.toNat nShell)
              (UInt32.ofNat lit.toNat)).toNat := by
          conv => lhs; arg 2; rw [bv64_ofNat_toNat_symm lit]
          rw [u32_ofNat_xor_and1_bv64 (word32At_toNat_lt _ _) hLit32]
          unfold mapShellLit
          rw [u32_ofNat_lsr1_toNat hLit32]
          simp only [hNotPi, hNotCut, ↓reduceIte,
            show lit.toNat / 2 - nPi.toNat - nCut.toNat - 1 =
              lit.toNat / 2 - (nPi.toNat + nCut.toNat) - 1 by omega,
            readWords_getD hgiLt, u32_ofNat_eq_self]
        simpa only [hRes] using hQ

theorem mulCutGateMatch_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, gateMatchSpec xs m Q X → Func.wp Γ mulCutGateMatchFn.body xs m Q X := by
  rintro ⟨buf, nPi, nTgt, ma, mb, tl, ⟨⟩⟩ m Q X
    ⟨bs, R, hma32, hmb32, htl32, hPiM, hTgtM, hLenT, hLen64, hm, hQ⟩
  dsimp only [Func.wp, mulCutGateMatchFn]
  t_wp_unfold
  have hma0 : (UInt32.ofNat ma.toNat == 0) = (ma == 0) :=
    u32_beq_eq_bv64_beq (b := 0) hma32 (by decide)
  have hmb0 : (UInt32.ofNat mb.toNat == 0) = (mb == 0) :=
    u32_beq_eq_bv64_beq (b := 0) hmb32 (by decide)
  have htl0 : (UInt32.ofNat tl.toNat == 0) = (tl == 0) :=
    u32_beq_eq_bv64_beq (b := 0) htl32 (by decide)
  have hma1 : (UInt32.ofNat ma.toNat == 1) = (ma == 1) :=
    u32_beq_eq_bv64_beq (b := 1) hma32 (by decide)
  have hmb1 : (UInt32.ofNat mb.toNat == 1) = (mb == 1) :=
    u32_beq_eq_bv64_beq (b := 1) hmb32 (by decide)
  have hmab : (UInt32.ofNat ma.toNat == UInt32.ofNat mb.toNat) = (ma == mb) :=
    u32_beq_eq_bv64_beq hma32 hmb32
  have htla : (UInt32.ofNat tl.toNat == UInt32.ofNat ma.toNat) = (tl == ma) :=
    u32_beq_eq_bv64_beq htl32 hma32
  have htlb : (UInt32.ofNat tl.toNat == UInt32.ofNat mb.toNat) = (tl == mb) :=
    u32_beq_eq_bv64_beq htl32 hmb32
  refine ⟨fun hShT => ?_, fun hShF => ?_⟩
  · have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 6 nTgt.toNat }
        nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat) =
        true := by
      unfold gateMatch; rw [hma0, hmb0, htl0, hma1, htlb, hmb1, htla, hmab, hShT]; rfl
    rw [hG] at hQ; exact hQ
  · have hOddEq : (UInt32.ofNat tl.toNat &&& 1 == 0) = ((tl &&& 1) == 0#64) := by
      have h1 : (UInt32.ofNat tl.toNat &&& 1).toNat = (tl &&& 1).toNat := by
        rw [u32_ofNat_and1_toNat htl32, bv64_and1_toNat]
      by_cases hz : (tl &&& 1) = 0#64
      · rw [hz] at h1 ⊢
        have hu : (UInt32.ofNat tl.toNat &&& 1) = 0 :=
          congrArg UInt32.ofBitVec (BitVec.eq_of_toNat_eq (by simpa using h1))
        simp [hu]
      · have hne : (tl &&& 1).toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
        have hu : (UInt32.ofNat tl.toNat &&& 1) ≠ 0 := fun h => hne (by rw [← h1, h]; rfl)
        rw [beq_eq_false_iff_ne.mpr hu, beq_eq_false_iff_ne.mpr hz]
    refine ⟨fun hNeg => ?_, fun hEven => ?_⟩
    · have hEvenF : ((tl &&& 1) == 0#64) = false := beq_eq_false_iff_ne.mpr hNeg
      have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 6 nTgt.toNat }
          nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
          (UInt32.ofNat tl.toNat) = false := by
        unfold gateMatch
        rw [hma0, hmb0, htl0, hma1, htlb, hmb1, htla, hmab, hShF, hOddEq, hEvenF]; rfl
      rw [hG] at hQ; exact hQ
    · have hEvenT : ((tl &&& 1) == 0#64) = true := beq_iff_eq.mpr hEven
      have htv : (tl >>> 1).toNat = tl.toNat / 2 := bv64_lshr1_toNat tl
      refine ⟨fun hGtB => ?_, fun hLeB => ?_⟩
      · have hGt : nPi.toNat < tl.toNat / 2 := by
          rw [BitVec.ult, htv] at hGtB; exact of_decide_eq_true hGtB
        have hti : ((tl >>> 1) - nPi - 1).toNat = tl.toNat / 2 - nPi.toNat - 1 := by
          rw [bv64_sub1_toNat (by rw [bv64_sub_toNat (by rw [htv]; omega), htv]; omega),
              bv64_sub_toNat (by rw [htv]; omega), htv]
        refine ⟨fun hInB => ?_, fun hOutB => ?_⟩
        · have hIn : tl.toNat / 2 - nPi.toNat - 1 < nTgt.toNat := by
            rw [BitVec.ult, hti] at hInB; exact of_decide_eq_true hInB
          let ti := tl.toNat / 2 - nPi.toNat - 1
          have hMax : mulCutMaxCount = 268435456 := rfl
          have hti2 : (((tl >>> 1) - nPi - 1) <<< 1) = BitVec.ofNat 64 (2 * ti) := by
            rw [bv64_shl1_eq (by rw [hti]; omega), hti]
          have hIdxA :
              ((6 : BitVec 64) + (((tl >>> 1) - nPi - 1) <<< 1)).toNat = 6 + 2 * ti := by
            rw [hti2, bv64_add_toNat (by rw [bv64_ofNat_toNat_lt (by omega)]; simp; omega),
                bv64_ofNat_toNat_lt (by omega)]; rfl
          have hIdxB : ((6 : BitVec 64) + (((tl >>> 1) - nPi - 1) <<< 1) + 1).toNat =
              6 + 2 * ti + 1 := by
            rw [bv64_add1_toNat (by rw [hIdxA]; omega), hIdxA]
          let taW := word32At bs (6 + 2 * ti)
          let tbW := word32At bs (6 + 2 * ti + 1)
          refine stepCall (fun (ta, ()) m1 => m = m1 ∧ ta = BitVec.ofNat 64 taW.toNat)
            (hRead _ m _ X ?_) ?_
          · dsimp only [vals, Arg.val]
            exact ⟨bs, R, by rw [hIdxA]; omega, hLen64, hm, ⟨rfl, by rw [hIdxA]⟩⟩
          · rintro ⟨ta, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
            t_wp_unfold
            refine stepCall (fun (tb, ()) m2 => m = m2 ∧ tb = BitVec.ofNat 64 tbW.toNat)
              (hRead _ m _ X ?_) ?_
            · dsimp only [vals, Arg.val]
              exact ⟨bs, R, by rw [hIdxB]; omega, hLen64, hm, ⟨rfl, by rw [hIdxB]⟩⟩
            · rintro ⟨tb, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
              t_wp_unfold
              have hTaN := bv64_ofNat_lt64_word taW
              have hTbN := bv64_ofNat_lt64_word tbW
              have heq1 : (UInt32.ofNat ma.toNat == taW) =
                  (ma == BitVec.ofNat 64 taW.toNat) := by
                have h := u32_beq_eq_bv64_beq (a := ma) (b := BitVec.ofNat 64 taW.toNat)
                  hma32 (by rw [hTaN]; exact taW.toBitVec.isLt)
                rwa [hTaN, u32_ofNat_eq_self] at h
              have heq2 : (UInt32.ofNat mb.toNat == tbW) =
                  (mb == BitVec.ofNat 64 tbW.toNat) := by
                have h := u32_beq_eq_bv64_beq (a := mb) (b := BitVec.ofNat 64 tbW.toNat)
                  hmb32 (by rw [hTbN]; exact tbW.toBitVec.isLt)
                rwa [hTbN, u32_ofNat_eq_self] at h
              have heq3 : (UInt32.ofNat ma.toNat == tbW) =
                  (ma == BitVec.ofNat 64 tbW.toNat) := by
                have h := u32_beq_eq_bv64_beq (a := ma) (b := BitVec.ofNat 64 tbW.toNat)
                  hma32 (by rw [hTbN]; exact tbW.toBitVec.isLt)
                rwa [hTbN, u32_ofNat_eq_self] at h
              have heq4 : (UInt32.ofNat mb.toNat == taW) =
                  (mb == BitVec.ofNat 64 taW.toNat) := by
                have h := u32_beq_eq_bv64_beq (a := mb) (b := BitVec.ofNat 64 taW.toNat)
                  hmb32 (by rw [hTaN]; exact taW.toBitVec.isLt)
                rwa [hTaN, u32_ofNat_eq_self] at h
              have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 6 nTgt.toNat }
                  nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
                  (UInt32.ofNat tl.toNat) =
                  (((ma == BitVec.ofNat 64 taW.toNat) &&
                    (mb == BitVec.ofNat 64 tbW.toNat)) ||
                   ((ma == BitVec.ofNat 64 tbW.toNat) &&
                    (mb == BitVec.ofNat 64 taW.toNat))) := by
                unfold gateMatch
                rw [hma0, hmb0, htl0, hma1, htlb, hmb1, htla, hmab, hShF, hOddEq, hEvenT]
                dsimp only [↓reduceIte]
                rw [u32_ofNat_lsr1_toNat htl32]
                have hSz : (readAndPairs bs 6 nTgt.toNat).size = nTgt.toNat := by
                  simp [readAndPairs]
                have hB : (decide (nPi.toNat < tl.toNat / 2) &&
                    decide (tl.toNat / 2 - nPi.toNat - 1 <
                      (readAndPairs bs 6 nTgt.toNat).size)) = true := by
                  rw [hSz]; simp [hGt, hIn]
                simp only [Bool.false_eq_true, ↓reduceIte, hB, readAndPairs_getD hIn]
                dsimp only [taW, tbW, ti] at heq1 heq2 heq3 heq4
                rw [heq1, heq2, heq3, heq4]
              rw [hG] at hQ
              cases h : (((ma == BitVec.ofNat 64 taW.toNat) &&
                  (mb == BitVec.ofNat 64 tbW.toNat)) ||
                ((ma == BitVec.ofNat 64 tbW.toNat) &&
                  (mb == BitVec.ofNat 64 taW.toNat))) <;>
                simpa [h] using hQ
        · have hOut : ¬(tl.toNat / 2 - nPi.toNat - 1 < nTgt.toNat) := by
            rw [BitVec.ult, hti] at hOutB; exact of_decide_eq_false hOutB
          have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 6 nTgt.toNat }
              nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
              (UInt32.ofNat tl.toNat) = false := by
            unfold gateMatch
            rw [hma0, hmb0, htl0, hma1, htlb, hmb1, htla, hmab, hShF, hOddEq, hEvenT]
            dsimp only [↓reduceIte]
            rw [u32_ofNat_lsr1_toNat htl32]
            simp [readAndPairs, hGt, hOut]
          rw [hG] at hQ; exact hQ
      · have hNotGt : ¬(nPi.toNat < tl.toNat / 2) := by
          rw [BitVec.ult, htv] at hLeB; exact of_decide_eq_false hLeB
        have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 6 nTgt.toNat }
            nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
            (UInt32.ofNat tl.toNat) = false := by
          unfold gateMatch
          rw [hma0, hmb0, htl0, hma1, htlb, hmb1, htla, hmab, hShF, hOddEq, hEvenT]
          dsimp only [↓reduceIte]
          rw [u32_ofNat_lsr1_toNat htl32]; simp [hNotGt]
        rw [hG] at hQ; exact hQ

/-! ## 4. Pass 0–4 WP Proofs (`pass_tgt`, `pass_cut`, `pass_lane`, `pass_shell`, `pass_out`) -/

theorem mulCutPassTgt_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, passTgtSpec xs m Q X → Func.wp Γ mulCutPassTgtFn.body xs m Q X := by
  rintro ⟨buf, nPi, nTgt, ⟨⟩⟩ m Q X ⟨bs, R, hPiM, hTgtM, hLenT, hLen64, hm, hQ⟩
  have hMax : mulCutMaxCount = 268435456 := rfl
  dsimp only [Func.wp, mulCutPassTgtFn]; t_wp_unfold
  have hLim0 : (nPi + 1).toNat = nPi.toNat + 1 := bv64_add1_toNat (by omega)
  refine wp_loop_group
    (fun rem (tiV, ()) mL => m = mL ∧ ∃ ti : Nat, ti ≤ nTgt.toNat ∧ rem = nTgt.toNat - ti ∧
      tiV = BitVec.ofNat 64 ti ∧
      ∀ k, k < ti →
        ((word32At bs (6 + 2 * k)) >>> 1).toNat < nPi.toNat + 1 + k ∧
        ((word32At bs (6 + 2 * k + 1)) >>> 1).toNat < nPi.toNat + 1 + k)
    ?_ (fun J hJ => by
      t_wp_unfold
      exact hJ nTgt.toNat (0#64, ()) m ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
  rintro J rem ⟨tiV, ⟨⟩⟩ mL hlt ⟨rfl, ti, htiLe, hrem, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hTiN : (BitVec.ofNat 64 ti).toNat = ti := bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : nTgt.toNat ≤ ti := by simp [BitVec.ule, hTiN] at hDone; exact hDone
    refine hQ 1#64 fun _ => ?_
    unfold checkAigWf
    have hSz : (readAndPairs bs 6 nTgt.toNat).size = nTgt.toNat := by simp [readAndPairs]
    rw [hSz, List.all_eq_true]
    intro k hk
    have hkLt : k < nTgt.toNat := List.mem_range.mp hk
    rw [readAndPairs_getD hkLt]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact hPrev k (by omega)
  · have htiLt : ti < nTgt.toNat := by simp [BitVec.ule, hTiN] at hCont; exact hCont
    have hti2 : (BitVec.ofNat 64 ti <<< 1) = BitVec.ofNat 64 (2 * ti) := by
      rw [bv64_shl1_eq (by rw [hTiN]; omega), hTiN]
    have hia : ((6 : BitVec 64) + (BitVec.ofNat 64 ti <<< 1)).toNat = 6 + 2 * ti := by
      rw [hti2, bv64_add_toNat (by rw [bv64_ofNat_toNat_lt (by omega)]; simp; omega),
          bv64_ofNat_toNat_lt (by omega)]; rfl
    have hib : ((6 : BitVec 64) + (BitVec.ofNat 64 ti <<< 1) + 1).toNat = 6 + 2 * ti + 1 := by
      rw [bv64_add1_toNat (by rw [hia]; omega), hia]
    let taW := word32At bs (6 + 2 * ti)
    let tbW := word32At bs (6 + 2 * ti + 1)
    refine stepCall (fun (ta, ()) m1 => m = m1 ∧ ta = BitVec.ofNat 64 taW.toNat)
      (hRead _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val]
      exact ⟨bs, R, by rw [hia]; omega, hLen64, hm, ⟨rfl, by rw [hia]⟩⟩
    · rintro ⟨ta, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
      t_wp_unfold
      refine stepCall (fun (tb, ()) m2 => m = m2 ∧ tb = BitVec.ofNat 64 tbW.toNat)
        (hRead _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val]
        exact ⟨bs, R, by rw [hib]; omega, hLen64, hm, ⟨rfl, by rw [hib]⟩⟩
      · rintro ⟨tb, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
        t_wp_unfold
        have hLim : (nPi + 1 + BitVec.ofNat 64 ti).toNat = nPi.toNat + 1 + ti := by
          rw [bv64_add_toNat (by rw [hLim0, hTiN]; omega), hLim0, hTiN]
        refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        simp only [Bool.and_eq_true, BitVec.ult, bv64_lshr1_toNat, bv64_ofNat_lt64_word, hLim,
          decide_eq_true_eq] at hOk
        rw [bv64_ofNat_add1 (by omega)]
        refine hlt (nTgt.toNat - (ti + 1)) _ _ (by omega)
          ⟨rfl, ti + 1, by omega, rfl, rfl, fun k hk => ?_⟩
        by_cases hkt : k < ti
        · exact hPrev k hkt
        · have hke : k = ti := by omega
          subst hke; rw [u32_lsr1_toNat, u32_lsr1_toNat]; exact hOk

theorem mulCutPassCut_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, passCutSpec xs m Q X → Func.wp Γ mulCutPassCutFn.body xs m Q X := by
  rintro ⟨buf, offLaneOuts, nCut, laneLim, ⟨⟩⟩ m Q X ⟨bs, R, hLenC, hLen64, hm, hQ⟩
  dsimp only [Func.wp, mulCutPassCutFn]
  refine wp_loop_group
    (fun rem (cV, ()) mL => m = mL ∧ ∃ c : Nat, c ≤ nCut.toNat ∧ rem = nCut.toNat - c ∧
      cV = BitVec.ofNat 64 c ∧
      ∀ k, k < c → ((word32At bs (offLaneOuts.toNat + k)) >>> 1).toNat < laneLim.toNat)
    ?_ (fun J hJ => by
      t_wp_unfold
      exact hJ nCut.toNat (0#64, ()) m ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
  rintro J rem ⟨cV, ⟨⟩⟩ mL hlt ⟨rfl, c, hcLe, hrem, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hCN : (BitVec.ofNat 64 c).toNat = c := bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : nCut.toNat ≤ c := by simp [BitVec.ule, hCN] at hDone; exact hDone
    exact hQ 1#64 fun _ k hk => hPrev k (by omega)
  · have hcLt : c < nCut.toNat := by simp [BitVec.ule, hCN] at hCont; exact hCont
    have hci : (offLaneOuts + BitVec.ofNat 64 c).toNat = offLaneOuts.toNat + c := by
      rw [bv64_add_toNat (by rw [hCN]; omega), hCN]
    let clW := word32At bs (offLaneOuts.toNat + c)
    refine stepCall (fun (cl, ()) m1 => m = m1 ∧ cl = BitVec.ofNat 64 clW.toNat)
      (hRead _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val]
      exact ⟨bs, R, by rw [hci]; omega, hLen64, hm, ⟨rfl, by rw [hci]⟩⟩
    · rintro ⟨cl, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
      t_wp_unfold
      refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      simp only [BitVec.ult, bv64_lshr1_toNat, bv64_ofNat_lt64_word, decide_eq_true_eq] at hOk
      rw [bv64_ofNat_add1 (by omega)]
      refine hlt (nCut.toNat - (c + 1)) _ _ (by omega)
        ⟨rfl, c + 1, by omega, rfl, rfl, fun k hk => ?_⟩
      by_cases hkc : k < c
      · exact hPrev k hkc
      · have hke : k = c := by omega
        subst hke; rw [u32_lsr1_toNat]; exact hOk

theorem mulCutPassLane_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hMapL : ∀ xs m Q X, mapLaneSpec xs m Q X →
      Γ "mul_cut_map_lane" [i64, i64, i64, i64] [i64] xs m Q X)
    (hGate : ∀ xs m Q X, gateMatchSpec xs m Q X →
      Γ "mul_cut_gate_match" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, passLaneSpec xs m Q X → Func.wp Γ mulCutPassLaneFn.body xs m Q X := by
  rintro ⟨buf, offLane, offLaneMap, nPi, nTgt, nLane, ⟨⟩⟩ m Q X
    ⟨bs, R, hPiM, hTgtM, hLaneM, hLenT, hLenL, hLenLM, hLen64, hm, hQ⟩
  have hMax : mulCutMaxCount = 268435456 := rfl
  dsimp only [Func.wp, mulCutPassLaneFn]; t_wp_unfold
  have hLim0 : (nPi + 1).toNat = nPi.toNat + 1 := bv64_add1_toNat (by omega)
  let tgtAig : Aig := { A := nPi.toNat, nodes := readAndPairs bs 6 nTgt.toNat }
  let lMap := readWords bs offLaneMap.toNat nLane.toNat
  refine wp_loop_group
    (fun rem (iV, ()) mL => m = mL ∧ ∃ i : Nat, i ≤ nLane.toNat ∧ rem = nLane.toNat - i ∧
      iV = BitVec.ofNat 64 i ∧
      ∀ k, k < i →
        let (la, lb) := (readAndPairs bs offLane.toNat nLane.toNat).getD k (0, 0)
        (la >>> 1).toNat < nPi.toNat + 1 + k ∧ (lb >>> 1).toNat < nPi.toNat + 1 + k ∧
        gateMatch tgtAig nPi.toNat (mapLaneLit nPi.toNat lMap la)
          (mapLaneLit nPi.toNat lMap lb) (lMap.getD k 0) = true)
    ?_ (fun J hJ => by
      t_wp_unfold
      exact hJ nLane.toNat (0#64, ()) m ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
  rintro J rem ⟨iV, ⟨⟩⟩ mL hlt ⟨rfl, i, hiLe, hrem, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hIN : (BitVec.ofNat 64 i).toNat = i := bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : nLane.toNat ≤ i := by simp [BitVec.ule, hIN] at hDone; exact hDone
    exact hQ 1#64 fun _ k hk => hPrev k (by omega)
  · have hiLt : i < nLane.toNat := by simp [BitVec.ule, hIN] at hCont; exact hCont
    have hi2 : (BitVec.ofNat 64 i <<< 1) = BitVec.ofNat 64 (2 * i) := by
      rw [bv64_shl1_eq (by rw [hIN]; omega), hIN]
    have hia : (offLane + (BitVec.ofNat 64 i <<< 1)).toNat = offLane.toNat + 2 * i := by
      rw [hi2, bv64_add_toNat (by rw [bv64_ofNat_toNat_lt (by omega)]; omega),
          bv64_ofNat_toNat_lt (by omega)]
    have hib : (offLane + (BitVec.ofNat 64 i <<< 1) + 1).toNat = offLane.toNat + 2 * i + 1 := by
      rw [bv64_add1_toNat (by rw [hia]; omega), hia]
    let laW := word32At bs (offLane.toNat + 2 * i)
    let lbW := word32At bs (offLane.toNat + 2 * i + 1)
    refine stepCall (fun (la, ()) m1 => m = m1 ∧ la = BitVec.ofNat 64 laW.toNat)
      (hRead _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val]
      exact ⟨bs, R, by rw [hia]; omega, hLen64, hm, ⟨rfl, by rw [hia]⟩⟩
    · rintro ⟨la, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
      t_wp_unfold
      refine stepCall (fun (lb, ()) m2 => m = m2 ∧ lb = BitVec.ofNat 64 lbW.toNat)
        (hRead _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val]
        exact ⟨bs, R, by rw [hib]; omega, hLen64, hm, ⟨rfl, by rw [hib]⟩⟩
      · rintro ⟨lb, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
        t_wp_unfold
        have hLim : (nPi + 1 + BitVec.ofNat 64 i).toNat = nPi.toNat + 1 + i := by
          rw [bv64_add_toNat (by rw [hLim0, hIN]; omega), hLim0, hIN]
        refine ⟨fun hOkAB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        simp only [Bool.and_eq_true, BitVec.ult, bv64_lshr1_toNat, bv64_ofNat_lt64_word, hLim,
          decide_eq_true_eq] at hOkAB
        obtain ⟨hOkA, hOkB⟩ := hOkAB
        let maW := mapLaneLit nPi.toNat lMap laW
        let mbW := mapLaneLit nPi.toNat lMap lbW
        refine stepCall (fun (ma, ()) m3 => m = m3 ∧ ma = BitVec.ofNat 64 maW.toNat)
          (hMapL _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val]
          exact ⟨bs, R, nLane.toNat,
            by rw [bv64_ofNat_lt64_word]; exact laW.toBitVec.isLt,
            by rw [bv64_ofNat_lt64_word]; omega, hLenLM, hLen64, hm,
            ⟨rfl, by rw [bv64_ofNat_lt64_word, u32_ofNat_eq_self]⟩⟩
        · rintro ⟨ma, ⟨⟩⟩ m3 ⟨rfl, rfl⟩
          t_wp_unfold
          refine stepCall (fun (mb, ()) m4 => m = m4 ∧ mb = BitVec.ofNat 64 mbW.toNat)
            (hMapL _ m _ X ?_) ?_
          · dsimp only [vals, Arg.val]
            exact ⟨bs, R, nLane.toNat,
              by rw [bv64_ofNat_lt64_word]; exact lbW.toBitVec.isLt,
              by rw [bv64_ofNat_lt64_word]; omega, hLenLM, hLen64, hm,
              ⟨rfl, by rw [bv64_ofNat_lt64_word, u32_ofNat_eq_self]⟩⟩
          · rintro ⟨mb, ⟨⟩⟩ m4 ⟨rfl, rfl⟩
            t_wp_unfold
            have hmi : (offLaneMap + BitVec.ofNat 64 i).toNat = offLaneMap.toNat + i := by
              rw [bv64_add_toNat (by rw [hIN]; omega), hIN]
            let tlW := word32At bs (offLaneMap.toNat + i)
            refine stepCall (fun (tl, ()) m5 => m = m5 ∧ tl = BitVec.ofNat 64 tlW.toNat)
              (hRead _ m _ X ?_) ?_
            · dsimp only [vals, Arg.val]
              exact ⟨bs, R, by rw [hmi]; omega, hLen64, hm, ⟨rfl, by rw [hmi]⟩⟩
            · rintro ⟨tl, ⟨⟩⟩ m5 ⟨rfl, rfl⟩
              t_wp_unfold
              let gmB := gateMatch tgtAig nPi.toNat maW mbW tlW
              refine stepCall (fun (gm, ()) m6 =>
                  m = m6 ∧ gm = BitVec.ofNat 64 (if gmB then 1 else 0))
                (hGate _ m _ X ?_) ?_
              · dsimp only [vals, Arg.val]
                exact ⟨bs, R,
                  by rw [bv64_ofNat_lt64_word]; exact maW.toBitVec.isLt,
                  by rw [bv64_ofNat_lt64_word]; exact mbW.toBitVec.isLt,
                  by rw [bv64_ofNat_lt64_word]; exact tlW.toBitVec.isLt,
                  hPiM, hTgtM, hLenT, hLen64, hm,
                  ⟨rfl, by rw [bv64_ofNat_lt64_word, bv64_ofNat_lt64_word, bv64_ofNat_lt64_word,
                    u32_ofNat_eq_self, u32_ofNat_eq_self, u32_ofNat_eq_self]⟩⟩
              · rintro ⟨gm, ⟨⟩⟩ m6 ⟨rfl, rfl⟩
                t_wp_unfold
                refine ⟨fun hGmEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
                have hGm : gmB = true := by cases h : gmB <;> simp [h] at hGmEq; rfl
                rw [bv64_ofNat_add1 (by omega)]
                refine hlt (nLane.toNat - (i + 1)) _ _ (by omega)
                  ⟨rfl, i + 1, by omega, rfl, rfl, fun k hk => ?_⟩
                by_cases hki : k < i
                · exact hPrev k hki
                · have hke : k = i := by omega
                  subst hke
                  rw [readAndPairs_getD hiLt, readWords_getD hiLt]
                  dsimp only
                  rw [u32_lsr1_toNat, u32_lsr1_toNat]
                  exact ⟨hOkA, hOkB, hGm⟩

theorem mulCutPassShell_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hMapS : ∀ xs m Q X, mapShellSpec xs m Q X →
      Γ "mul_cut_map_shell" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hGate : ∀ xs m Q X, gateMatchSpec xs m Q X →
      Γ "mul_cut_gate_match" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, passShellSpec xs m Q X → Func.wp Γ mulCutPassShellFn.body xs m Q X := by
  rintro ⟨buf, offLaneOuts, offShell, offShellMap, nPi, nCut, ⟨⟩⟩ m Q X
    ⟨bs, R, nLane, hGe24, hPiM, hCutM, hTgtM, hLaneM, hShellM, hLenT, hLenL, hLenS, hLenSM,
     hLen64, hLaneOutsBnd, hm, hQ⟩
  have hMax : mulCutMaxCount = 268435456 := rfl
  let nTgtW := word32At bs 3
  let nShellW := word32At bs 5
  have hTgtM' : nTgtW.toNat < mulCutMaxCount := hTgtM
  have hShellM' : nShellW.toNat < mulCutMaxCount := hShellM
  have hLenT' : 4 * (6 + 2 * nTgtW.toNat) ≤ bs.length := hLenT
  have hLenS' : 4 * (offShell.toNat + 2 * nShellW.toNat) ≤ bs.length := hLenS
  have hLenSM' : 4 * (offShellMap.toNat + nShellW.toNat) ≤ bs.length := hLenSM
  dsimp only [Func.wp, mulCutPassShellFn]
  refine stepCall (fun (nt, ()) m1 => m = m1 ∧ nt = BitVec.ofNat 64 nTgtW.toNat)
    (hRead _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val]
    exact ⟨bs, R, by simp; omega, hLen64, hm, ⟨rfl, rfl⟩⟩
  · rintro ⟨nt, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
    t_wp_unfold
    refine stepCall (fun (ns, ()) m2 => m = m2 ∧ ns = BitVec.ofNat 64 nShellW.toNat)
      (hRead _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val]
      exact ⟨bs, R, by simp; omega, hLen64, hm, ⟨rfl, rfl⟩⟩
    · rintro ⟨ns, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
      t_wp_unfold
      have hNtN := bv64_ofNat_lt64_word nTgtW
      have hNsN := bv64_ofNat_lt64_word nShellW
      have hPiCut : (nPi + nCut).toNat = nPi.toNat + nCut.toNat := bv64_add_toNat (by omega)
      have hLim0 : (nPi + nCut + 1).toNat = nPi.toNat + nCut.toNat + 1 := by
        rw [bv64_add1_toNat (by rw [hPiCut]; omega), hPiCut]
      let tgtAig : Aig := { A := nPi.toNat, nodes := readAndPairs bs 6 nTgtW.toNat }
      let lMap := readWords bs (offLaneOuts.toNat + nCut.toNat) nLane
      let lOuts := readWords bs offLaneOuts.toNat nCut.toNat
      let sMap := readWords bs offShellMap.toNat nShellW.toNat
      refine wp_loop_group
        (fun rem (jV, ()) mL => m = mL ∧ ∃ j : Nat, j ≤ nShellW.toNat ∧ rem = nShellW.toNat - j ∧
          jV = BitVec.ofNat 64 j ∧
          ∀ k, k < j →
            let (la, lb) := (readAndPairs bs offShell.toNat nShellW.toNat).getD k (0, 0)
            (la >>> 1).toNat < nPi.toNat + nCut.toNat + 1 + k ∧
            (lb >>> 1).toNat < nPi.toNat + nCut.toNat + 1 + k ∧
            gateMatch tgtAig nPi.toNat (mapShellLit nPi.toNat nCut.toNat lMap lOuts sMap la)
              (mapShellLit nPi.toNat nCut.toNat lMap lOuts sMap lb) (sMap.getD k 0) = true)
        ?_ (fun J hJ => by
          t_wp_unfold
          exact hJ nShellW.toNat (0#64, ()) m
            ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
      rintro J rem ⟨jV, ⟨⟩⟩ mL hlt ⟨rfl, j, hjLe, hrem, rfl, hPrev⟩
      dsimp only [Blocks.get_here]; t_wp_unfold
      have hJN : (BitVec.ofNat 64 j).toNat = j := bv64_ofNat_toNat_lt (by omega)
      refine ⟨fun hDone => ?_, fun hCont => ?_⟩
      · have hGe : nShellW.toNat ≤ j := by simp [BitVec.ule, hJN, hNsN] at hDone; exact hDone
        exact hQ 1#64 fun _ k hk => hPrev k (Nat.lt_of_lt_of_le hk hGe)
      · have hjLt : j < nShellW.toNat := by simp [BitVec.ule, hJN, hNsN] at hCont; exact hCont
        have hj2 : (BitVec.ofNat 64 j <<< 1) = BitVec.ofNat 64 (2 * j) := by
          rw [bv64_shl1_eq (by rw [hJN]; omega), hJN]
        have hia : (offShell + (BitVec.ofNat 64 j <<< 1)).toNat = offShell.toNat + 2 * j := by
          rw [hj2, bv64_add_toNat (by rw [bv64_ofNat_toNat_lt (by omega)]; omega),
              bv64_ofNat_toNat_lt (by omega)]
        have hib : (offShell + (BitVec.ofNat 64 j <<< 1) + 1).toNat =
            offShell.toNat + 2 * j + 1 := by
          rw [bv64_add1_toNat (by rw [hia]; omega), hia]
        let laW := word32At bs (offShell.toNat + 2 * j)
        let lbW := word32At bs (offShell.toNat + 2 * j + 1)
        refine stepCall (fun (la, ()) m3 => m = m3 ∧ la = BitVec.ofNat 64 laW.toNat)
          (hRead _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val]
          exact ⟨bs, R, by rw [hia]; omega, hLen64, hm, ⟨rfl, by rw [hia]⟩⟩
        · rintro ⟨la, ⟨⟩⟩ m3 ⟨rfl, rfl⟩
          t_wp_unfold
          refine stepCall (fun (lb, ()) m4 => m = m4 ∧ lb = BitVec.ofNat 64 lbW.toNat)
            (hRead _ m _ X ?_) ?_
          · dsimp only [vals, Arg.val]
            exact ⟨bs, R, by rw [hib]; omega, hLen64, hm, ⟨rfl, by rw [hib]⟩⟩
          · rintro ⟨lb, ⟨⟩⟩ m4 ⟨rfl, rfl⟩
            t_wp_unfold
            have hLim : (nPi + nCut + 1 + BitVec.ofNat 64 j).toNat =
                nPi.toNat + nCut.toNat + 1 + j := by
              rw [bv64_add_toNat (by rw [hLim0, hJN]; omega), hLim0, hJN]
            refine ⟨fun hOkAB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
            simp only [Bool.and_eq_true, BitVec.ult, bv64_lshr1_toNat, bv64_ofNat_lt64_word, hLim,
              decide_eq_true_eq] at hOkAB
            obtain ⟨hOkA, hOkB⟩ := hOkAB
            let maW := mapShellLit nPi.toNat nCut.toNat lMap lOuts sMap laW
            let mbW := mapShellLit nPi.toNat nCut.toNat lMap lOuts sMap lbW
            refine stepCall (fun (ma, ()) m5 => m = m5 ∧ ma = BitVec.ofNat 64 maW.toNat)
              (hMapS _ m _ X ?_) ?_
            · dsimp only [vals, Arg.val]
              exact ⟨bs, R, nLane, nShellW.toNat,
                by rw [bv64_ofNat_lt64_word]; exact laW.toBitVec.isLt,
                hPiM, hCutM, hLaneM, hShellM, by rw [bv64_ofNat_lt64_word]; omega,
                hLenL, hLenSM, hLen64, hLaneOutsBnd, hm,
                ⟨rfl, by rw [bv64_ofNat_lt64_word, u32_ofNat_eq_self]⟩⟩
            · rintro ⟨ma, ⟨⟩⟩ m5 ⟨rfl, rfl⟩
              t_wp_unfold
              refine stepCall (fun (mb, ()) m6 => m = m6 ∧ mb = BitVec.ofNat 64 mbW.toNat)
                (hMapS _ m _ X ?_) ?_
              · dsimp only [vals, Arg.val]
                exact ⟨bs, R, nLane, nShellW.toNat,
                  by rw [bv64_ofNat_lt64_word]; exact lbW.toBitVec.isLt,
                  hPiM, hCutM, hLaneM, hShellM, by rw [bv64_ofNat_lt64_word]; omega,
                  hLenL, hLenSM, hLen64, hLaneOutsBnd, hm,
                  ⟨rfl, by rw [bv64_ofNat_lt64_word, u32_ofNat_eq_self]⟩⟩
              · rintro ⟨mb, ⟨⟩⟩ m6 ⟨rfl, rfl⟩
                t_wp_unfold
                have hmi : (offShellMap + BitVec.ofNat 64 j).toNat = offShellMap.toNat + j := by
                  rw [bv64_add_toNat (by rw [hJN]; omega), hJN]
                let tlW := word32At bs (offShellMap.toNat + j)
                refine stepCall (fun (tl, ()) m7 => m = m7 ∧ tl = BitVec.ofNat 64 tlW.toNat)
                  (hRead _ m _ X ?_) ?_
                · dsimp only [vals, Arg.val]
                  exact ⟨bs, R, by rw [hmi]; omega, hLen64, hm, ⟨rfl, by rw [hmi]⟩⟩
                · rintro ⟨tl, ⟨⟩⟩ m7 ⟨rfl, rfl⟩
                  t_wp_unfold
                  let gmB := gateMatch tgtAig nPi.toNat maW mbW tlW
                  refine stepCall (fun (gm, ()) m8 =>
                      m = m8 ∧ gm = BitVec.ofNat 64 (if gmB then 1 else 0))
                    (hGate _ m _ X ?_) ?_
                  · dsimp only [vals, Arg.val]
                    exact ⟨bs, R,
                      by rw [bv64_ofNat_lt64_word]; exact maW.toBitVec.isLt,
                      by rw [bv64_ofNat_lt64_word]; exact mbW.toBitVec.isLt,
                      by rw [bv64_ofNat_lt64_word]; exact tlW.toBitVec.isLt,
                      hPiM, by rw [hNtN]; exact hTgtM, by rw [hNtN]; exact hLenT, hLen64, hm,
                      ⟨rfl, by rw [hNtN, bv64_ofNat_lt64_word, bv64_ofNat_lt64_word,
                        bv64_ofNat_lt64_word, u32_ofNat_eq_self, u32_ofNat_eq_self,
                        u32_ofNat_eq_self]⟩⟩
                  · rintro ⟨gm, ⟨⟩⟩ m8 ⟨rfl, rfl⟩
                    t_wp_unfold
                    refine ⟨fun hGmEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
                    have hGm : gmB = true := by cases h : gmB <;> simp [h] at hGmEq; rfl
                    rw [bv64_ofNat_add1 (by omega)]
                    refine hlt (nShellW.toNat - (j + 1)) _ _ (by omega)
                      ⟨rfl, j + 1, by omega, rfl, rfl, fun k hk => ?_⟩
                    by_cases hkj : k < j
                    · exact hPrev k hkj
                    · have hke : k = j := by omega
                      subst hke
                      rw [readAndPairs_getD hjLt, readWords_getD hjLt]
                      dsimp only
                      rw [u32_lsr1_toNat, u32_lsr1_toNat]
                      exact ⟨hOkA, hOkB, hGm⟩

theorem mulCutPassOut_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hMapS : ∀ xs m Q X, mapShellSpec xs m Q X →
      Γ "mul_cut_map_shell" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, passOutSpec xs m Q X → Func.wp Γ mulCutPassOutFn.body xs m Q X := by
  rintro ⟨buf, offTgtOuts, offLaneOuts, offShellOuts, offShellMap, nPi, ⟨⟩⟩ m Q X
    ⟨bs, R, nLane, hGe24, hPiM, hCutM, hOutM, hLaneM, hShellM, hLenTO, hLenL, hLenSO, hLenSM,
     hLen64, hLaneOutsBnd, hm, hQ⟩
  have hMax : mulCutMaxCount = 268435456 := rfl
  let nCutW := word32At bs 1
  let nOutW := word32At bs 2
  let nShellW := word32At bs 5
  have hCutM' : nCutW.toNat < mulCutMaxCount := hCutM
  have hOutM' : nOutW.toNat < mulCutMaxCount := hOutM
  have hShellM' : nShellW.toNat < mulCutMaxCount := hShellM
  have hLenTO' : 4 * (offTgtOuts.toNat + nOutW.toNat) ≤ bs.length := hLenTO
  have hLenL' : 4 * (offLaneOuts.toNat + nCutW.toNat + nLane) ≤ bs.length := hLenL
  have hLenSO' : 4 * (offShellOuts.toNat + nOutW.toNat) ≤ bs.length := hLenSO
  have hLenSM' : 4 * (offShellMap.toNat + nShellW.toNat) ≤ bs.length := hLenSM
  dsimp only [Func.wp, mulCutPassOutFn]
  refine stepCall (fun (nc, ()) m1 => m = m1 ∧ nc = BitVec.ofNat 64 nCutW.toNat)
    (hRead _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val]
    exact ⟨bs, R, by simp; omega, hLen64, hm, ⟨rfl, rfl⟩⟩
  · rintro ⟨nc, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
    t_wp_unfold
    refine stepCall (fun (no, ()) m2 => m = m2 ∧ no = BitVec.ofNat 64 nOutW.toNat)
      (hRead _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val]
      exact ⟨bs, R, by simp; omega, hLen64, hm, ⟨rfl, rfl⟩⟩
    · rintro ⟨no, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
      t_wp_unfold
      refine stepCall (fun (ns, ()) m3 => m = m3 ∧ ns = BitVec.ofNat 64 nShellW.toNat)
        (hRead _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val]
        exact ⟨bs, R, by simp; omega, hLen64, hm, ⟨rfl, rfl⟩⟩
      · rintro ⟨ns, ⟨⟩⟩ m3 ⟨rfl, rfl⟩
        t_wp_unfold
        have hNcN := bv64_ofNat_lt64_word nCutW
        have hNoN := bv64_ofNat_lt64_word nOutW
        have hNsN := bv64_ofNat_lt64_word nShellW
        have hPiCut : (nPi + BitVec.ofNat 64 nCutW.toNat).toNat = nPi.toNat + nCutW.toNat := by
          rw [bv64_add_toNat (by rw [hNcN]; omega), hNcN]
        have hLim0 : (nPi + BitVec.ofNat 64 nCutW.toNat + 1).toNat =
            nPi.toNat + nCutW.toNat + 1 := by
          rw [bv64_add1_toNat (by rw [hPiCut]; omega), hPiCut]
        have hSLim : (nPi + BitVec.ofNat 64 nCutW.toNat + 1 +
            BitVec.ofNat 64 nShellW.toNat).toNat = nPi.toNat + nCutW.toNat + 1 + nShellW.toNat := by
          rw [bv64_add_toNat (by rw [hLim0, hNsN]; omega), hLim0, hNsN]
        let lMap := readWords bs (offLaneOuts.toNat + nCutW.toNat) nLane
        let lOuts := readWords bs offLaneOuts.toNat nCutW.toNat
        let sMap := readWords bs offShellMap.toNat nShellW.toNat
        refine wp_loop_group
          (fun rem (oV, ()) mL => m = mL ∧ ∃ o : Nat, o ≤ nOutW.toNat ∧ rem = nOutW.toNat - o ∧
            oV = BitVec.ofNat 64 o ∧
            ∀ k, k < o →
              let sl := (readWords bs offShellOuts.toNat nOutW.toNat).getD k 0
              (sl >>> 1).toNat < nPi.toNat + nCutW.toNat + 1 + nShellW.toNat ∧
              mapShellLit nPi.toNat nCutW.toNat lMap lOuts sMap sl =
                (readWords bs offTgtOuts.toNat nOutW.toNat).getD k 0)
          ?_ (fun J hJ => by
            t_wp_unfold
            exact hJ nOutW.toNat (0#64, ()) m
              ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
        rintro J rem ⟨oV, ⟨⟩⟩ mL hlt ⟨rfl, o, hoLe, hrem, rfl, hPrev⟩
        dsimp only [Blocks.get_here]; t_wp_unfold
        have hON : (BitVec.ofNat 64 o).toNat = o := bv64_ofNat_toNat_lt (by omega)
        refine ⟨fun hDone => ?_, fun hCont => ?_⟩
        · have hGe : nOutW.toNat ≤ o := by simp [BitVec.ule, hON, hNoN] at hDone; exact hDone
          exact hQ 1#64 fun _ k hk => hPrev k (Nat.lt_of_lt_of_le hk hGe)
        · have hoLt : o < nOutW.toNat := by simp [BitVec.ule, hON, hNoN] at hCont; exact hCont
          have hsi : (offShellOuts + BitVec.ofNat 64 o).toNat = offShellOuts.toNat + o := by
            rw [bv64_add_toNat (by rw [hON]; omega), hON]
          let slW := word32At bs (offShellOuts.toNat + o)
          refine stepCall (fun (sl, ()) m4 => m = m4 ∧ sl = BitVec.ofNat 64 slW.toNat)
            (hRead _ m _ X ?_) ?_
          · dsimp only [vals, Arg.val]
            exact ⟨bs, R, by rw [hsi]; omega, hLen64, hm, ⟨rfl, by rw [hsi]⟩⟩
          · rintro ⟨sl, ⟨⟩⟩ m4 ⟨rfl, rfl⟩
            t_wp_unfold
            refine ⟨fun hOkS => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
            simp only [BitVec.ult, bv64_lshr1_toNat, bv64_ofNat_lt64_word, hSLim,
              decide_eq_true_eq] at hOkS
            let msW := mapShellLit nPi.toNat nCutW.toNat lMap lOuts sMap slW
            refine stepCall (fun (ms, ()) m5 => m = m5 ∧ ms = BitVec.ofNat 64 msW.toNat)
              (hMapS _ m _ X ?_) ?_
            · dsimp only [vals, Arg.val]
              exact ⟨bs, R, nLane, nShellW.toNat,
                by rw [bv64_ofNat_lt64_word]; exact slW.toBitVec.isLt,
                hPiM, by rw [hNcN]; exact hCutM, hLaneM, hShellM,
                by rw [bv64_ofNat_lt64_word, hNcN]; exact hOkS,
                by rw [hNcN]; exact hLenL, hLenSM, hLen64,
                by intro c hc; rw [hNcN] at hc; exact hLaneOutsBnd c hc,
                hm, ⟨rfl, by rw [hNcN, bv64_ofNat_lt64_word, u32_ofNat_eq_self]⟩⟩
            · rintro ⟨ms, ⟨⟩⟩ m5 ⟨rfl, rfl⟩
              t_wp_unfold
              have hti : (offTgtOuts + BitVec.ofNat 64 o).toNat = offTgtOuts.toNat + o := by
                rw [bv64_add_toNat (by rw [hON]; omega), hON]
              let tlW := word32At bs (offTgtOuts.toNat + o)
              refine stepCall (fun (tl, ()) m6 => m = m6 ∧ tl = BitVec.ofNat 64 tlW.toNat)
                (hRead _ m _ X ?_) ?_
              · dsimp only [vals, Arg.val]
                exact ⟨bs, R, by rw [hti]; omega, hLen64, hm, ⟨rfl, by rw [hti]⟩⟩
              · rintro ⟨tl, ⟨⟩⟩ m6 ⟨rfl, rfl⟩
                t_wp_unfold
                refine ⟨fun hEqO => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
                have hEqU : msW = tlW := by
                  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                  have ht := congrArg BitVec.toNat hEqO
                  rwa [bv64_ofNat_lt64_word, bv64_ofNat_lt64_word] at ht
                rw [bv64_ofNat_add1 (by omega)]
                refine hlt (nOutW.toNat - (o + 1)) _ _ (by omega)
                  ⟨rfl, o + 1, by omega, rfl, rfl, fun k hk => ?_⟩
                by_cases hko : k < o
                · exact hPrev k hko
                · have hke : k = o := by omega
                  subst hke; rw [readWords_getD hoLt, readWords_getD hoLt]
                  dsimp only
                  rw [u32_lsr1_toNat]
                  exact ⟨hOkS, hEqU⟩

/-! ## 5. Top-Level `mul_cut_check` WP Proof & `mulCutMod_ok` -/

theorem mulCutCheck_wp (Γ : Env)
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
  dsimp only [Func.wp, mulCutCheckFn]; t_wp_unfold
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hNotShort => ?_⟩
  have hGe24 : 24 ≤ bs.length := by simp [BitVec.ult, hLenEq] at hNotShort; exact hNotShort
  let nPi    := (word32At bs 0).toNat
  let nCut   := (word32At bs 1).toNat
  let nOut   := (word32At bs 2).toNat
  let nTgt   := (word32At bs 3).toNat
  let nLane  := (word32At bs 4).toNat
  let nShell := (word32At bs 5).toNat
  refine stepCall (fun (v0, ()) m0 => m = m0 ∧ v0 = BitVec.ofNat 64 nPi)
    (hRead _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val]
    exact ⟨bs, R, by simp; omega, hLen64, hm, ⟨rfl, rfl⟩⟩
  · rintro ⟨v0, ⟨⟩⟩ m0 ⟨rfl, rfl⟩; t_wp_unfold
    refine stepCall (fun (v1, ()) m1 => m = m1 ∧ v1 = BitVec.ofNat 64 nCut)
      (hRead _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val]
      exact ⟨bs, R, by simp; omega, hLen64, hm, ⟨rfl, rfl⟩⟩
    · rintro ⟨v1, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; t_wp_unfold
      refine stepCall (fun (v2, ()) m2 => m = m2 ∧ v2 = BitVec.ofNat 64 nOut)
        (hRead _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val]
        exact ⟨bs, R, by simp; omega, hLen64, hm, ⟨rfl, rfl⟩⟩
      · rintro ⟨v2, ⟨⟩⟩ m2 ⟨rfl, rfl⟩; t_wp_unfold
        refine stepCall (fun (v3, ()) m3 => m = m3 ∧ v3 = BitVec.ofNat 64 nTgt)
          (hRead _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val]
          exact ⟨bs, R, by simp; omega, hLen64, hm, ⟨rfl, rfl⟩⟩
        · rintro ⟨v3, ⟨⟩⟩ m3 ⟨rfl, rfl⟩; t_wp_unfold
          refine stepCall (fun (v4, ()) m4 => m = m4 ∧ v4 = BitVec.ofNat 64 nLane)
            (hRead _ m _ X ?_) ?_
          · dsimp only [vals, Arg.val]
            exact ⟨bs, R, by simp; omega, hLen64, hm, ⟨rfl, rfl⟩⟩
          · rintro ⟨v4, ⟨⟩⟩ m4 ⟨rfl, rfl⟩; t_wp_unfold
            refine stepCall (fun (v5, ()) m5 => m = m5 ∧ v5 = BitVec.ofNat 64 nShell)
              (hRead _ m _ X ?_) ?_
            · dsimp only [vals, Arg.val]
              exact ⟨bs, R, by simp; omega, hLen64, hm, ⟨rfl, rfl⟩⟩
            · rintro ⟨v5, ⟨⟩⟩ m5 ⟨rfl, rfl⟩; t_wp_unfold
              have hN0 : (BitVec.ofNat 64 nPi).toNat = nPi := bv64_ofNat_lt64_word _
              have hN1 : (BitVec.ofNat 64 nCut).toNat = nCut := bv64_ofNat_lt64_word _
              have hN2 : (BitVec.ofNat 64 nOut).toNat = nOut := bv64_ofNat_lt64_word _
              have hN3 : (BitVec.ofNat 64 nTgt).toNat = nTgt := bv64_ofNat_lt64_word _
              have hN4 : (BitVec.ofNat 64 nLane).toNat = nLane := bv64_ofNat_lt64_word _
              have hN5 : (BitVec.ofNat 64 nShell).toNat = nShell := bv64_ofNat_lt64_word _
              refine ⟨fun hBAll => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
              simp only [Bool.and_eq_true, BitVec.ult, hN0, hN1, hN2, hN3, hN4, hN5,
                show (268435456 : BitVec 64).toNat = mulCutMaxCount from rfl,
                decide_eq_true_eq] at hBAll
              obtain ⟨⟨⟨hPiM, hCutM⟩, ⟨hOutM, hTgtM⟩⟩, ⟨hLaneM, hShellM⟩⟩ := hBAll
              have hMax : mulCutMaxCount = 268435456 := rfl
              have hOff1 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1)) =
                  BitVec.ofNat 64 (offTgtOuts nTgt) := by
                rw [bv64_shl1_eq (by rw [hN3]; omega), hN3]
                apply BitVec.eq_of_toNat_eq
                rw [bv64_add_toNat (by rw [bv64_ofNat_toNat_lt (by omega)]; simp; omega),
                    bv64_ofNat_toNat_lt (by omega),
                    bv64_ofNat_toNat_lt (by unfold offTgtOuts; omega)]
                rfl
              have hOff2 : (BitVec.ofNat 64 (offTgtOuts nTgt) + BitVec.ofNat 64 nOut) =
                  BitVec.ofNat 64 (offLaneAnds nTgt nOut) :=
                bv64_ofNat_add (by unfold offTgtOuts; omega)
              have hOff3 : (BitVec.ofNat 64 (offLaneAnds nTgt nOut) +
                  (BitVec.ofNat 64 nLane <<< 1)) =
                  BitVec.ofNat 64 (offLaneOuts nTgt nOut nLane) := by
                rw [bv64_shl1_eq (by rw [hN4]; omega), hN4]
                exact bv64_ofNat_add (by unfold offLaneAnds; omega)
              have hOff4 : (BitVec.ofNat 64 (offLaneOuts nTgt nOut nLane) + BitVec.ofNat 64 nCut) =
                  BitVec.ofNat 64 (offLaneMap nTgt nOut nLane nCut) :=
                bv64_ofNat_add (by unfold offLaneOuts; omega)
              have hOff5 : (BitVec.ofNat 64 (offLaneMap nTgt nOut nLane nCut) +
                  BitVec.ofNat 64 nLane) =
                  BitVec.ofNat 64 (offShellAnds nTgt nOut nLane nCut) :=
                bv64_ofNat_add (by unfold offLaneMap; omega)
              have hOff6 : (BitVec.ofNat 64 (offShellAnds nTgt nOut nLane nCut) +
                  (BitVec.ofNat 64 nShell <<< 1)) =
                  BitVec.ofNat 64 (offShellOuts nTgt nOut nLane nCut nShell) := by
                rw [bv64_shl1_eq (by rw [hN5]; omega), hN5]
                exact bv64_ofNat_add (by unfold offShellAnds; omega)
              have hOff7 : (BitVec.ofNat 64 (offShellOuts nTgt nOut nLane nCut nShell) +
                  BitVec.ofNat 64 nOut) =
                  BitVec.ofNat 64 (offShellMap nTgt nOut nLane nCut nShell) :=
                bv64_ofNat_add (by unfold offShellOuts; omega)
              have hTot : (BitVec.ofNat 64 (offShellMap nTgt nOut nLane nCut nShell) +
                  BitVec.ofNat 64 nShell) =
                  BitVec.ofNat 64 (mulCutTotalWords nCut nOut nTgt nLane nShell) :=
                bv64_ofNat_add (by unfold offShellMap; omega)
              have hWant : (BitVec.ofNat 64 (mulCutTotalWords nCut nOut nTgt nLane nShell) <<< 2) =
                  BitVec.ofNat 64 (4 * mulCutTotalWords nCut nOut nTgt nLane nShell) := by
                have hTW : mulCutTotalWords nCut nOut nTgt nLane nShell < 2 ^ 64 := by
                  unfold mulCutTotalWords; omega
                rw [bv64_shl2_eq (by rw [bv64_ofNat_toNat_lt hTW]; unfold mulCutTotalWords; omega),
                    bv64_ofNat_toNat_lt hTW]
              rw [hOff1, hOff2, hOff3, hOff4, hOff5, hOff6, hOff7, hTot, hWant]
              refine ⟨fun hLenOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
              have hLenMatch : bs.length = 4 * mulCutTotalWords nCut nOut nTgt nLane nShell := by
                have ht := congrArg BitVec.toNat hLenOk
                rwa [hLenEq, bv64_ofNat_toNat_lt (by unfold mulCutTotalWords; omega)] at ht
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
                                , nodes := readAndPairs bs (offShellAnds nTgt nOut nLane nCut)
                                    nShell }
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
              -- Pass 0
              refine stepCall (fun (r0, ()) mA => m = mA ∧ (r0 = 1#64 → checkAigWf p.tgt = true))
                (hPTgt _ m _ X ?_) ?_
              · dsimp only [vals, Arg.val]
                exact ⟨bs, R, by rw [hN0]; exact hPiM, by rw [hN3]; exact hTgtM,
                  by rw [hN3, hLenMatch]; unfold mulCutTotalWords; omega, hLen64, hm,
                  fun rc hrc => ⟨rfl, by rw [hN0, hN3] at hrc; exact hrc⟩⟩
              · rintro ⟨r0, ⟨⟩⟩ mA ⟨rfl, hR0⟩; t_wp_unfold
                refine ⟨fun hOk0 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
                have hTgtWfB : checkAigWf p.tgt = true := hR0 hOk0
                -- Pass 1
                have hLim0 : (BitVec.ofNat 64 nPi + 1) = BitVec.ofNat 64 (nPi + 1) :=
                  bv64_ofNat_add1 (by omega)
                have hLim : (BitVec.ofNat 64 (nPi + 1) + BitVec.ofNat 64 nLane) =
                    BitVec.ofNat 64 (nPi + 1 + nLane) := bv64_ofNat_add (by omega)
                rw [hLim0, hLim]
                refine stepCall (fun (r1, ()) mB => m = mB ∧
                    (r1 = 1#64 → ∀ c, c < nCut →
                      ((word32At bs (offLaneOuts nTgt nOut nLane + c)) >>> 1).toNat <
                        nPi + 1 + nLane))
                  (hPCut _ m _ X ?_) ?_
                · dsimp only [vals, Arg.val]
                  have hLO : offLaneOuts nTgt nOut nLane < 2 ^ 64 := by unfold offLaneOuts; omega
                  exact ⟨bs, R,
                    by rw [bv64_ofNat_toNat_lt hLO, hN1, hLenMatch]
                       unfold offLaneOuts mulCutTotalWords; omega,
                    hLen64, hm, fun rc hrc => ⟨rfl, by
                      rw [bv64_ofNat_toNat_lt hLO, hN1, bv64_ofNat_toNat_lt (by omega)] at hrc
                      exact hrc⟩⟩
                · rintro ⟨r1, ⟨⟩⟩ mB ⟨rfl, hR1⟩; t_wp_unfold
                  refine ⟨fun hOk1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
                  have hLaneOutsBnd := hR1 hOk1
                  -- Pass 2
                  refine stepCall (fun (r2, ()) mC => m = mC ∧
                      (r2 = 1#64 → ∀ i, i < nLane →
                        let (la, lb) := p.lanes.nodes.getD i (0, 0)
                        (la >>> 1).toNat < nPi + 1 + i ∧ (lb >>> 1).toNat < nPi + 1 + i ∧
                        gateMatch p.tgt nPi (mapLaneLit nPi p.laneToTgt la)
                          (mapLaneLit nPi p.laneToTgt lb) (p.laneToTgt.getD i 0) = true))
                    (hPLane _ m _ X ?_) ?_
                  · dsimp only [vals, Arg.val]
                    have hLA : offLaneAnds nTgt nOut < 2 ^ 64 := by unfold offLaneAnds; omega
                    have hLM : offLaneMap nTgt nOut nLane nCut < 2 ^ 64 := by
                      unfold offLaneMap; omega
                    exact ⟨bs, R, by rw [hN0]; exact hPiM, by rw [hN3]; exact hTgtM,
                      by rw [hN4]; exact hLaneM,
                      by rw [hN3, hLenMatch]; unfold mulCutTotalWords; omega,
                      by rw [bv64_ofNat_toNat_lt hLA, hN4, hLenMatch]
                         unfold offLaneAnds mulCutTotalWords; omega,
                      by rw [bv64_ofNat_toNat_lt hLM, hN4, hLenMatch]
                         unfold offLaneMap mulCutTotalWords; omega,
                      hLen64, hm, fun rc hrc => ⟨rfl, by
                        rw [bv64_ofNat_toNat_lt hLA, bv64_ofNat_toNat_lt hLM, hN0, hN3, hN4] at hrc
                        exact hrc⟩⟩
                  · rintro ⟨r2, ⟨⟩⟩ mC ⟨rfl, hR2⟩; t_wp_unfold
                    refine ⟨fun hOk2 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
                    have hLanePass := hR2 hOk2
                    -- Pass 3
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
                      have hLO : offLaneOuts nTgt nOut nLane < 2 ^ 64 := by
                        unfold offLaneOuts; omega
                      have hSA : offShellAnds nTgt nOut nLane nCut < 2 ^ 64 := by
                        unfold offShellAnds; omega
                      have hSM : offShellMap nTgt nOut nLane nCut nShell < 2 ^ 64 := by
                        unfold offShellMap; omega
                      exact ⟨bs, R, nLane, hGe24,
                        by rw [hN0]; exact hPiM, by rw [hN1]; exact hCutM, hTgtM, hLaneM, hShellM,
                        by rw [hLenMatch]; unfold mulCutTotalWords; omega,
                        by rw [bv64_ofNat_toNat_lt hLO, hN1, hLenMatch]
                           unfold offLaneOuts mulCutTotalWords; omega,
                        by rw [bv64_ofNat_toNat_lt hSA, hLenMatch]
                           unfold offShellAnds mulCutTotalWords; omega,
                        by rw [bv64_ofNat_toNat_lt hSM, hLenMatch]
                           unfold offShellMap mulCutTotalWords; omega,
                        hLen64,
                        by intro c hc; rw [bv64_ofNat_toNat_lt hLO, hN0]
                           exact hLaneOutsBnd c (by rw [hN1] at hc; exact hc),
                        hm, fun rc hrc => ⟨rfl, by
                          rw [bv64_ofNat_toNat_lt hLO, bv64_ofNat_toNat_lt hSA,
                              bv64_ofNat_toNat_lt hSM, hN0, hN1] at hrc
                          exact hrc⟩⟩
                    · rintro ⟨r3, ⟨⟩⟩ mD ⟨rfl, hR3⟩; t_wp_unfold
                      refine ⟨fun hOk3 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
                      have hShellPass := hR3 hOk3
                      -- Pass 4
                      refine stepCall (fun (r4, ()) mE => m = mE ∧
                          (r4 = 1#64 → ∀ o, o < nOut →
                            let sl := p.shellOuts.getD o 0
                            (sl >>> 1).toNat < nPi + nCut + 1 + nShell ∧
                            mapShellLit nPi nCut p.laneToTgt p.laneOuts p.shellToTgt sl =
                              p.tgtOuts.getD o 0))
                        (hPOut _ m _ X ?_) ?_
                      · dsimp only [vals, Arg.val]
                        have hTO : offTgtOuts nTgt < 2 ^ 64 := by unfold offTgtOuts; omega
                        have hLO : offLaneOuts nTgt nOut nLane < 2 ^ 64 := by
                          unfold offLaneOuts; omega
                        have hSO : offShellOuts nTgt nOut nLane nCut nShell < 2 ^ 64 := by
                          unfold offShellOuts; omega
                        have hSM : offShellMap nTgt nOut nLane nCut nShell < 2 ^ 64 := by
                          unfold offShellMap; omega
                        exact ⟨bs, R, nLane, hGe24,
                          by rw [hN0]; exact hPiM, hCutM, hOutM, hLaneM, hShellM,
                          by rw [bv64_ofNat_toNat_lt hTO, hLenMatch]
                             unfold offTgtOuts mulCutTotalWords; omega,
                          by rw [bv64_ofNat_toNat_lt hLO, hLenMatch]
                             unfold offLaneOuts mulCutTotalWords; omega,
                          by rw [bv64_ofNat_toNat_lt hSO, hLenMatch]
                             unfold offShellOuts mulCutTotalWords; omega,
                          by rw [bv64_ofNat_toNat_lt hSM, hLenMatch]
                             unfold offShellMap mulCutTotalWords; omega,
                          hLen64,
                          by intro c hc; rw [bv64_ofNat_toNat_lt hLO, hN0]; exact hLaneOutsBnd c hc,
                          hm, fun rc hrc => ⟨rfl, by
                            rw [bv64_ofNat_toNat_lt hTO, bv64_ofNat_toNat_lt hLO,
                                bv64_ofNat_toNat_lt hSO, bv64_ofNat_toNat_lt hSM, hN0] at hrc
                            exact hrc⟩⟩
                      · rintro ⟨r4, ⟨⟩⟩ mE ⟨rfl, hR4⟩; t_wp_unfold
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
                          change ((readWords bs (offLaneOuts nTgt nOut nLane) nCut).getD c 0 >>>
                            1).toNat < _
                          rw [readWords_getD hc]; exact hLaneOutsBnd c hc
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
theorem mulCutMod_ok : ModuleOk mulCutEnv mulCutMod :=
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

/-- Top-level WP for `mul_cut_check` specialized to `mulCutEnv` (avoids exposing `mulCutEnv`). -/
theorem mulCutCheck_wp_env :
    ∀ xs m Q X, mulCutCheckSpec xs m Q X → Func.wp mulCutEnv mulCutCheckFn.body xs m Q X :=
  mulCutCheck_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h)

/-- Top-level WP for `mul_cut_link_check` specialized to `mulCutEnv`
(avoids exposing `mulCutEnv`). -/
theorem mulCutLinkCheck_wp_env :
    ∀ xs m Q X, mulCutLinkCheckSpec xs m Q X →
      Func.wp mulCutEnv mulCutLinkCheckFn.body xs m Q X :=
  mulCutLinkCheck_wp mulCutEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)

end LeanQbe.T.Examples.Cec.MulCutNative

end
