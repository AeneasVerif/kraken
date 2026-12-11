/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.MulCutNative.LinkProgram
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.OpsLemmas
import Kraken.SeparationMem

public section

/-!
# Read-Only WP Proofs for `MulCutNative` v2 — Part A (`CEC2`, `CutHdr`, `TgtEq`, `Shell`)
  (`LeanQbe.T.Examples.Cec.MulCutNative.LinkProofsA`)

Strictly `<= std3` (`0` `sorry`, `0` warnings) WP specifications and proofs for the first `11`
helper functions of `mulCutLinkFns` (`mul_cut_link_check_cec2_*`, `mul_cut_link_check_cut_hdr`,
`mul_cut_link_check_tgt_*`, `mul_cut_link_check_shell_*`, `mul_cut_link_cec_gate_match`,
`mul_cut_link_map_shell_lit`), plus shared `BitVec 64` / `bytes`-slicing / `stepRead` utilities.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.MulCutNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref

/-! ## 1. Shared `readU32Spec`, `stepCall`, `stepRead`, `bytes_slice`, & Arithmetic Helpers -/

/-- Spec for `mul_cut_read_u32(%buf, %idx) -> l`. -/
@[expose] def readU32Spec : Spec [i64, i64] [i64] := fun (buf, idx, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    4 * idx.toNat + 4 ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
    (bytes buf bs ⋆ R) m ∧
    Q (BitVec.ofNat 64 (word32At bs idx.toNat).toNat, ()) m

theorem linkStepCall {Γ : Env} {as bs rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} (P : Post bs)
    (hcall : Γ f as bs (vals args) m P X) (hk : ∀ r m', P r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (as := as) (bs := bs) args k) m :=
  ⟨P, X, hcall, hk, fun _ _ _ _ hx => hx⟩

theorem linkStepRead {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bufArg idxArg : Arg Val i64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hMem : (bytes bufArg.val bs ⋆ R) m) (hLen64 : bs.length ≤ 2 ^ 64)
    {n : Nat} (hIdx : idxArg.val.toNat = n) (hBnd : 4 * n + 4 ≤ bs.length)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (word32At bs n).toNat, ())) m) :
    wp Γ Q X (.call "mul_cut_read_u32" (as := [i64, i64]) (bs := [i64])
      (bufArg, idxArg, ()) k) m := by
  refine linkStepCall (fun (v, ()) m1 => m = m1 ∧ v = BitVec.ofNat 64 (word32At bs n).toNat)
    (hRead _ m _ X ?_) (by rintro ⟨v, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; exact hk)
  dsimp only [vals, readU32Spec]
  exact ⟨bs, R, by rw [hIdx]; exact hBnd, hLen64, hMem, ⟨rfl, by rw [hIdx]⟩⟩

theorem link_bv64_ofNat_toNat_lt {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem link_bv64_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem link_bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)]

theorem link_bv64_shl_toNat {a : BitVec 64} {k : Nat}
    (h : a.toNat * 2 ^ k < 2 ^ 64) :
    (a <<< k).toNat = a.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem link_bv64_lshr_toNat (a : BitVec 64) (k : Nat) :
    (a >>> k).toNat = a.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem link_bv64_and1_toNat (a : BitVec 64) : (a &&& 1).toNat = a.toNat % 2 := by
  simp [BitVec.toNat_and, Nat.and_one_is_mod]

theorem link_bv64_and3_toNat (a : BitVec 64) : (a &&& 3).toNat = a.toNat % 4 := by
  rw [BitVec.toNat_and, show (3 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]

theorem link_bv64_and32767_toNat (a : BitVec 64) : (a &&& 32767).toNat = a.toNat % 32768 := by
  rw [BitVec.toNat_and, show (32767 : BitVec 64).toNat = 2 ^ 15 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]

theorem link_bv64_and65535_toNat (a : BitVec 64) : (a &&& 65535).toNat = a.toNat % 65536 := by
  rw [BitVec.toNat_and, show (65535 : BitVec 64).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]

theorem link_u32_lsr1_toNat (w : UInt32) : (w >>> 1).toNat = w.toNat / 2 := by
  rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by decide : 1 < 32), Nat.shiftRight_eq_div_pow]

theorem link_u32_and1_toNat (w : UInt32) : (w &&& 1).toNat = w.toNat % 2 := by
  rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]

theorem link_u32_ofNat_toNat_lt {n : Nat} (hn : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn]

theorem link_u32_ofNat_eq_self (w : UInt32) : UInt32.ofNat w.toNat = w := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp

theorem link_u32_ofNat_xor_and1_bv64 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 64 a ^^^ (BitVec.ofNat 64 b &&& 1)) =
      BitVec.ofNat 64 ((UInt32.ofNat a ^^^ (UInt32.ofNat b &&& 1)).toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hb2 : b % 2 < 2 ^ 32 := by omega
  have hlt : a ^^^ (b % 2) < 2 ^ 32 := Nat.xor_lt_two_pow ha hb2
  rw [BitVec.toNat_xor, link_bv64_and1_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), UInt32.toNat_xor, link_u32_ofNat_toNat_lt ha,
      link_u32_and1_toNat, link_u32_ofNat_toNat_lt hb,
      Nat.mod_eq_of_lt (by omega : a ^^^ (b % 2) < 2 ^ 64)]

theorem link_u32_beq_eq_bv64_beq {a b : BitVec 64} (ha : a.toNat < 2 ^ 32)
    (hb : b.toNat < 2 ^ 32) :
    (UInt32.ofNat a.toNat == UInt32.ofNat b.toNat) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a.toNat ≠ b.toNat := fun he => h (BitVec.eq_of_toNat_eq he)
    have hu : UInt32.ofNat a.toNat ≠ UInt32.ofNat b.toNat := fun he => by
      have ht := congrArg UInt32.toNat he
      rw [link_u32_ofNat_toNat_lt ha, link_u32_ofNat_toNat_lt hb] at ht
      exact hne ht
    rw [beq_eq_false_iff_ne.mpr hu, beq_eq_false_iff_ne.mpr h]

theorem link_readWords_getD {bs : List UInt8} {off count k : Nat} {d : UInt32}
    (hk : k < count) :
    (readWords bs off count).getD k d = word32At bs (off + k) := by
  unfold readWords; simp [Array.getD, hk]

theorem link_readAndPairs_getD {bs : List UInt8} {off count k : Nat} (hk : k < count) :
    (readAndPairs bs off count).getD k (0, 0) =
      (word32At bs (off + 2 * k), word32At bs (off + 2 * k + 1)) := by
  unfold readAndPairs; simp [Array.getD, hk]

theorem link_bytes_append {a : BitVec 64} {b1 b2 : List UInt8}
    (h : b1.length + b2.length ≤ 2 ^ 64) :
    bytes a (b1 ++ b2) = (bytes a b1 ⋆ bytes (a + BitVec.ofNat 64 b1.length) b2) := by
  simp only [bytes]
  exact Mem.At_append_sep b1 b2 a h

/-- Slice a contiguous sub-buffer `(bs.drop off).take len` out of `(bytes base bs ⋆ R) m`. -/
theorem link_bytes_slice {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes base bs ⋆ R) m) (h64 : bs.length ≤ 2 ^ 64) {off len : Nat}
    (hle : off + len ≤ bs.length) :
    ∃ R' : Mem 64 → Prop,
      (bytes (base + BitVec.ofNat 64 off) ((bs.drop off).take len) ⋆ R') m := by
  have hSplit1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
  have hSplit2 : bs.drop off = (bs.drop off).take len ++ (bs.drop off).drop len :=
    (List.take_append_drop len (bs.drop off)).symm
  have hTakeLen : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hL1 : (bs.take off).length + (bs.drop off).length ≤ 2 ^ 64 := by simp; omega
  have hL2 : ((bs.drop off).take len).length + ((bs.drop off).drop len).length ≤ 2 ^ 64 := by
    simp; omega
  rw [hSplit1, link_bytes_append hL1, hTakeLen, hSplit2, link_bytes_append hL2] at hm
  refine ⟨bytes base (bs.take off) ⋆
    bytes (base + BitVec.ofNat 64 off + BitVec.ofNat 64 ((bs.drop off).take len).length)
      ((bs.drop off).drop len) ⋆ R, ?_⟩
  have hPerm :
      ((bytes base (bs.take off) ⋆
        (bytes (base + BitVec.ofNat 64 off) ((bs.drop off).take len) ⋆
          bytes (base + BitVec.ofNat 64 off + BitVec.ofNat 64 ((bs.drop off).take len).length)
            ((bs.drop off).drop len))) ⋆ R) =
      (bytes (base + BitVec.ofNat 64 off) ((bs.drop off).take len) ⋆
        (bytes base (bs.take off) ⋆
          bytes (base + BitVec.ofNat 64 off + BitVec.ofNat 64 ((bs.drop off).take len).length)
            ((bs.drop off).drop len) ⋆ R)) := by ac_rfl
  exact sep_cast hm hPerm

theorem link_bv64_eq_ofNat_u32 (w : UInt32) :
    (BitVec.ofNat 64 w.toNat).toNat = w.toNat :=
  link_bv64_ofNat_toNat_lt (by have := w.toNat_lt; omega)

theorem link_bv64_ne_unmapped {w : UInt32}
    (h : BitVec.ofNat 64 w.toNat ≠ 4294967295) :
    w ≠ mulCutLinkUnmapped := by
  intro heq; subst heq; exact h rfl

theorem link_bv64_eq_unmapped {w : UInt32}
    (h : BitVec.ofNat 64 w.toNat = 4294967295) :
    w = mulCutLinkUnmapped := by
  have h2 := congrArg BitVec.toNat h
  rw [link_bv64_eq_ofNat_u32] at h2
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  exact h2

/-! ## 2. Function Specifications (Part A: 11 Functions) -/

def checkCec2GatesSpec : Spec [i64, i64, i64] [i64] := fun (buf, nPi, nGates, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    nPi.toNat < cecMaxNodes ∧ nGates.toNat < cecMaxNodes ∧
    4 * (5 + 2 * nGates.toNat) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
    (bytes buf bs ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 1#64 → ∀ g < nGates.toNat,
        ((word32At bs (5 + 2 * g)) >>> 1).toNat < nPi.toNat + 1 + g ∧
        ((word32At bs (5 + 2 * g + 1)) >>> 1).toNat < nPi.toNat + 1 + g) →
      Q (rc, ()) m

def checkCec2OutsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (buf, offOuts, nOut, origLen, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      nOut.toNat ≤ cecMaxOut ∧
      4 * (offOuts.toNat + 2 * nOut.toNat) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (bytes buf bs ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ o < nOut.toNat,
          ((word32At bs (offOuts.toNat + 2 * o)) >>> 1).toNat < origLen.toNat ∧
          ((word32At bs (offOuts.toNat + 2 * o + 1)) >>> 1).toNat < origLen.toNat) →
        Q (rc, ()) m

@[expose] def checkCec2Spec : Spec [i64, i64] [i64] := fun (buf, len, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    len.toNat = bs.length ∧ bs.length ≤ 2 ^ 64 ∧
    (bytes buf bs ⋆ R) m ∧
    ∀ rc : BitVec 64, (rc = 1#64 → cec2ValidBs bs) → Q (rc, ()) m

@[expose] def checkCutHdrSpec : Spec [i64, i64] [i64] := fun (buf, len, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    len.toNat = bs.length ∧ bs.length ≤ 2 ^ 64 ∧
    (bytes buf bs ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 1#64 → ∃ p : MulCutProblem,
        parseMulCutProblem bs = some p ∧
        p.nPi = (word32At bs 0).toNat ∧ p.nCut = (word32At bs 1).toNat ∧
        p.nOut = (word32At bs 2).toNat ∧ p.tgt.nodes.size = (word32At bs 3).toNat ∧
        p.lanes.nodes.size = (word32At bs 4).toNat ∧ p.shell.nodes.size = (word32At bs 5).toNat ∧
        p.nPi < mulCutMaxCount ∧ p.nCut < mulCutMaxCount ∧ p.nOut < mulCutMaxCount ∧
        p.tgt.nodes.size < mulCutMaxCount ∧ p.lanes.nodes.size < mulCutMaxCount ∧
        p.shell.nodes.size < mulCutMaxCount ∧
        bs.length = 4 * mulCutTotalWords p.nCut p.nOut p.tgt.nodes.size
          p.lanes.nodes.size p.shell.nodes.size ∧
        p.tgt = Aig.mk p.nPi (readAndPairs bs 6 p.tgt.nodes.size) ∧
        p.tgtOuts = readWords bs (6 + 2 * p.tgt.nodes.size) p.nOut ∧
        p.lanes = Aig.mk p.nPi
          (readAndPairs bs (6 + 2 * p.tgt.nodes.size + p.nOut) p.lanes.nodes.size) ∧
        p.laneOuts = readWords bs (6 + 2 * p.tgt.nodes.size + p.nOut + 2 * p.lanes.nodes.size)
          p.nCut ∧
        p.shell = Aig.mk (p.nPi + p.nCut)
          (readAndPairs bs
            (6 + 2 * p.tgt.nodes.size + p.nOut + 2 * p.lanes.nodes.size + p.nCut +
              p.lanes.nodes.size) p.shell.nodes.size) ∧
        p.shellOuts = readWords bs
          (6 + 2 * p.tgt.nodes.size + p.nOut + 2 * p.lanes.nodes.size + p.nCut +
            p.lanes.nodes.size + 2 * p.shell.nodes.size) p.nOut) →
      Q (rc, ()) m

@[expose] def checkTgtGatesSpec : Spec [i64, i64, i64] [i64] :=
  fun (subBuf, cutBuf, nGates, ()) m Q _ =>
  ∃ (subBs cutBs : List UInt8) (Rs Rc : Mem 64 → Prop),
    nGates.toNat < mulCutMaxCount ∧
    4 * (5 + 2 * nGates.toNat) ≤ subBs.length ∧ subBs.length ≤ 2 ^ 64 ∧
    4 * (6 + 2 * nGates.toNat) ≤ cutBs.length ∧ cutBs.length ≤ 2 ^ 64 ∧
    (bytes subBuf subBs ⋆ Rs) m ∧ (bytes cutBuf cutBs ⋆ Rc) m ∧
    ∀ rc : BitVec 64,
      (rc = 1#64 → readAndPairs cutBs 6 nGates.toNat = readAndPairs subBs 5 nGates.toNat) →
      Q (rc, ()) m

@[expose] def checkTgtOutsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (subBuf, cutBuf, nGates, nOut, side, ()) m Q _ =>
    ∃ (subBs cutBs : List UInt8) (Rs Rc : Mem 64 → Prop),
      nGates.toNat < mulCutMaxCount ∧ nOut.toNat < mulCutMaxCount ∧ side.toNat ≤ 1 ∧
      4 * (5 + 2 * nGates.toNat + 2 * nOut.toNat) ≤ subBs.length ∧ subBs.length ≤ 2 ^ 64 ∧
      4 * (6 + 2 * nGates.toNat + nOut.toNat) ≤ cutBs.length ∧ cutBs.length ≤ 2 ^ 64 ∧
      (bytes subBuf subBs ⋆ Rs) m ∧ (bytes cutBuf cutBs ⋆ Rc) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ o < nOut.toNat,
          word32At subBs (5 + 2 * nGates.toNat + 2 * o + side.toNat) =
            word32At cutBs (6 + 2 * nGates.toNat + o)) →
        Q (rc, ()) m

@[expose] def checkShellPiMapSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (witBuf, offPiToCec, offCecToPi, nShellPi, cecNPi, ()) m Q _ =>
    ∃ (witBs : List UInt8) (R : Mem 64 → Prop),
      nShellPi.toNat < mulCutMaxCount ∧ cecNPi.toNat < mulCutMaxCount ∧
      4 * (offPiToCec.toNat + nShellPi.toNat) ≤ witBs.length ∧
      4 * (offCecToPi.toNat + cecNPi.toNat) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
      (bytes witBuf witBs ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ShellPiMapOk nShellPi.toNat cecNPi.toNat
          (readWords witBs offPiToCec.toNat nShellPi.toNat)
          (readWords witBs offCecToPi.toNat cecNPi.toNat)) →
        Q (rc, ()) m

def cecGateMatchSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (cecBuf, nPi, nGates, ma, mb, tl, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      ma.toNat < 2 ^ 32 ∧ mb.toNat < 2 ^ 32 ∧ tl.toNat < 2 ^ 32 ∧
      nPi.toNat < mulCutMaxCount ∧ nGates.toNat < mulCutMaxCount ∧
      4 * (5 + 2 * nGates.toNat) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      (bytes cecBuf bs ⋆ R) m ∧
      Q (BitVec.ofNat 64
          (if gateMatch { A := nPi.toNat, nodes := readAndPairs bs 5 nGates.toNat }
            nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
            (UInt32.ofNat tl.toNat) then 1 else 0), ()) m

def mapShellLitLinkSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (witBuf, offPiToCec, offGateMap, nShellPi, lit, ()) m Q _ =>
    ∃ (witBs : List UInt8) (R : Mem 64 → Prop) (nShell : Nat),
      lit.toNat < 2 ^ 32 ∧
      nShellPi.toNat < mulCutMaxCount ∧ nShell < mulCutMaxCount ∧
      lit.toNat / 2 < nShellPi.toNat + 1 + nShell ∧
      4 * (offPiToCec.toNat + nShellPi.toNat) ≤ witBs.length ∧
      4 * (offGateMap.toNat + nShell) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
      (bytes witBuf witBs ⋆ R) m ∧
      Q (BitVec.ofNat 64
          (mapShellToCecLit nShellPi.toNat
            (readWords witBs offPiToCec.toNat nShellPi.toNat)
            (readWords witBs offGateMap.toNat nShell)
            (UInt32.ofNat lit.toNat)).toNat, ()) m

@[expose] def checkShellGatesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (shellCecBuf, cutBuf, witBuf, offPiToCec, offGateMap, ()) m Q _ =>
    ∃ (cecBs cutBs witBs : List UInt8) (Rcec Rcut Rwit : Mem 64 → Prop),
      let nPi := (word32At cutBs 0).toNat
      let nCut := (word32At cutBs 1).toNat
      let nOut := (word32At cutBs 2).toNat
      let nTgt := (word32At cutBs 3).toNat
      let nLane := (word32At cutBs 4).toNat
      let nShell := (word32At cutBs 5).toNat
      let nShellPi := nPi + nCut
      let offShell := 6 + 2 * nTgt + nOut + 2 * nLane + nCut + nLane
      let cecNPi := (word32At cecBs 2).toNat
      let cecNG := (word32At cecBs 3).toNat
      20 ≤ cecBs.length ∧ 24 ≤ cutBs.length ∧
      nPi < mulCutMaxCount ∧ nCut < mulCutMaxCount ∧ nOut < mulCutMaxCount ∧
      nTgt < mulCutMaxCount ∧ nLane < mulCutMaxCount ∧ nShell < mulCutMaxCount ∧
      nShellPi < mulCutMaxCount ∧ cecNPi < mulCutMaxCount ∧ cecNG < mulCutMaxCount ∧
      4 * (5 + 2 * cecNG) ≤ cecBs.length ∧ cecBs.length ≤ 2 ^ 64 ∧
      4 * (offShell + 2 * nShell) ≤ cutBs.length ∧ cutBs.length ≤ 2 ^ 64 ∧
      4 * (offPiToCec.toNat + nShellPi) ≤ witBs.length ∧
      4 * (offGateMap.toNat + nShell) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
      (bytes shellCecBuf cecBs ⋆ Rcec) m ∧ (bytes cutBuf cutBs ⋆ Rcut) m ∧
      (bytes witBuf witBs ⋆ Rwit) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ j < nShell,
          let (la, lb) := (readAndPairs cutBs offShell nShell).getD j (0, 0)
          let piToCec := readWords witBs offPiToCec.toNat nShellPi
          let gateMap := readWords witBs offGateMap.toNat nShell
          let ma := mapShellToCecLit nShellPi piToCec gateMap la
          let mb := mapShellToCecLit nShellPi piToCec gateMap lb
          (la >>> 1).toNat < nShellPi + 1 + j ∧ (lb >>> 1).toNat < nShellPi + 1 + j ∧
          ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
          gateMatch { A := cecNPi, nodes := readAndPairs cecBs 5 cecNG } cecNPi ma mb
            (gateMap.getD j 0) = true) →
        Q (rc, ()) m

@[expose] def checkShellOutsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (shellCecBuf, cutBuf, witBuf, offPiToCec, offGateMap, side, ()) m Q _ =>
    ∃ (cecBs cutBs witBs : List UInt8) (Rcec Rcut Rwit : Mem 64 → Prop),
      let nPi := (word32At cutBs 0).toNat
      let nCut := (word32At cutBs 1).toNat
      let nOut := (word32At cutBs 2).toNat
      let nTgt := (word32At cutBs 3).toNat
      let nLane := (word32At cutBs 4).toNat
      let nShell := (word32At cutBs 5).toNat
      let nShellPi := nPi + nCut
      let offShellOuts := 6 + 2 * nTgt + nOut + 2 * nLane + nCut + nLane + 2 * nShell
      let cecNG := (word32At cecBs 3).toNat
      20 ≤ cecBs.length ∧ 24 ≤ cutBs.length ∧ side.toNat ≤ 1 ∧
      nPi < mulCutMaxCount ∧ nCut < mulCutMaxCount ∧ nOut < mulCutMaxCount ∧
      nTgt < mulCutMaxCount ∧ nLane < mulCutMaxCount ∧ nShell < mulCutMaxCount ∧
      nShellPi < mulCutMaxCount ∧ cecNG < mulCutMaxCount ∧
      4 * (5 + 2 * cecNG + 2 * nOut) ≤ cecBs.length ∧ cecBs.length ≤ 2 ^ 64 ∧
      4 * (offShellOuts + nOut) ≤ cutBs.length ∧ cutBs.length ≤ 2 ^ 64 ∧
      4 * (offPiToCec.toNat + nShellPi) ≤ witBs.length ∧
      4 * (offGateMap.toNat + nShell) ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
      (bytes shellCecBuf cecBs ⋆ Rcec) m ∧ (bytes cutBuf cutBs ⋆ Rcut) m ∧
      (bytes witBuf witBs ⋆ Rwit) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → ∀ o < nOut,
          let sl := (readWords cutBs offShellOuts nOut).getD o 0
          let piToCec := readWords witBs offPiToCec.toNat nShellPi
          let gateMap := readWords witBs offGateMap.toNat nShell
          let ms := mapShellToCecLit nShellPi piToCec gateMap sl
          (sl >>> 1).toNat < nShellPi + 1 + nShell ∧
          ms ≠ mulCutLinkUnmapped ∧
          ms = word32At cecBs (5 + 2 * cecNG + 2 * o + side.toNat)) →
        Q (rc, ()) m

/-! ## 3. WP Proofs for Part A (11 Functions) -/

theorem mulCutLinkCheckCec2Gates_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkCec2GatesSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckCec2GatesFn.body xs m Q X := by
  rintro ⟨buf, nPi, nGates, ⟨⟩⟩ m Q X ⟨bs, R, hPiM, hGM, hLen, hLen64, hm, hQ⟩
  have hCM : cecMaxNodes = 67108864 := rfl
  dsimp only [Func.wp, mulCutLinkCheckCec2GatesFn]; t_wp_unfold
  have hLim0 : (nPi + 1).toNat = nPi.toNat + 1 := link_bv64_add_toNat (by simp; omega)
  refine wp_loop_group
    (fun rem (gV, ()) mL => m = mL ∧ ∃ g : Nat, g ≤ nGates.toNat ∧ rem = nGates.toNat - g ∧
      gV = BitVec.ofNat 64 g ∧
      ∀ k < g,
        ((word32At bs (5 + 2 * k)) >>> 1).toNat < nPi.toNat + 1 + k ∧
        ((word32At bs (5 + 2 * k + 1)) >>> 1).toNat < nPi.toNat + 1 + k)
    ?_ (fun J hJ => by
      t_wp_unfold
      exact hJ nGates.toNat (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
  rintro J rem ⟨gV, ⟨⟩⟩ mL hlt ⟨rfl, g, hgLe, hrem, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hgN : (BitVec.ofNat 64 g).toNat = g := link_bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : nGates.toNat ≤ g := by simp [BitVec.ule, hgN] at hDone; exact hDone
    exact hQ 1#64 fun _ k hk => hPrev k (by omega)
  · have hgLt : g < nGates.toNat := by simp [BitVec.ule, hgN] at hCont; exact hCont
    have hia : ((5#64 : BitVec 64) + (BitVec.ofNat 64 g <<< 1)).toNat = 5 + 2 * g := by
      rw [link_bv64_add_toNat (by rw [link_bv64_shl_toNat (by rw [hgN]; omega), hgN]
                                  simp; omega),
          link_bv64_shl_toNat (by rw [hgN]; omega), hgN]; simp; omega
    have hib : ((5#64 : BitVec 64) + (BitVec.ofNat 64 g <<< 1) + 1).toNat = 5 + 2 * g + 1 := by
      rw [link_bv64_add_toNat (by rw [hia]; simp; omega), hia]; rfl
    refine linkStepRead hRead hm hLen64 hia (by omega) ?_; t_wp_unfold
    refine linkStepRead hRead hm hLen64 hib (by omega) ?_; t_wp_unfold
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hLim : (nPi + 1 + BitVec.ofNat 64 g).toNat = nPi.toNat + 1 + g := by
      rw [link_bv64_add_toNat (by rw [hLim0, hgN]; omega), hLim0, hgN]
    have hVa : (BitVec.ofNat 64 (word32At bs (5 + 2 * g)).toNat >>> 1).toNat =
        ((word32At bs (5 + 2 * g)) >>> 1).toNat := by
      rw [link_bv64_lshr_toNat, link_bv64_eq_ofNat_u32, link_u32_lsr1_toNat]
    have hVb : (BitVec.ofNat 64 (word32At bs (5 + 2 * g + 1)).toNat >>> 1).toNat =
        ((word32At bs (5 + 2 * g + 1)) >>> 1).toNat := by
      rw [link_bv64_lshr_toNat, link_bv64_eq_ofNat_u32, link_u32_lsr1_toNat]
    simp only [Bool.and_eq_true, BitVec.ult, decide_eq_true_eq, hLim, hVa, hVb] at hOk
    have hNext : BitVec.ofNat 64 g + 1 = BitVec.ofNat 64 (g + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [link_bv64_add_toNat (by rw [hgN]; simp; omega), hgN,
          link_bv64_ofNat_toNat_lt (by omega)]; rfl
    refine hlt (nGates.toNat - (g + 1)) _ m (by omega)
      ⟨rfl, g + 1, by omega, rfl, hNext, fun k hk => ?_⟩
    by_cases hkg : k < g
    · exact hPrev k hkg
    · have : k = g := by omega
      subst this; exact hOk

theorem mulCutLinkCheckCec2Outs_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkCec2OutsSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckCec2OutsFn.body xs m Q X := by
  rintro ⟨buf, offOuts, nOut, origLen, ⟨⟩⟩ m Q X ⟨bs, R, hOM, hLen, hLen64, hm, hQ⟩
  have hCM : cecMaxOut = 1048576 := rfl
  dsimp only [Func.wp, mulCutLinkCheckCec2OutsFn]
  refine wp_loop_group
    (fun rem (oV, ()) mL => m = mL ∧ ∃ o : Nat, o ≤ nOut.toNat ∧ rem = nOut.toNat - o ∧
      oV = BitVec.ofNat 64 o ∧
      ∀ k < o,
        ((word32At bs (offOuts.toNat + 2 * k)) >>> 1).toNat < origLen.toNat ∧
        ((word32At bs (offOuts.toNat + 2 * k + 1)) >>> 1).toNat < origLen.toNat)
    ?_ (fun J hJ => by
      t_wp_unfold
      exact hJ nOut.toNat (0#64, ()) m ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
  rintro J rem ⟨oV, ⟨⟩⟩ mL hlt ⟨rfl, o, hoLe, hrem, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hoN : (BitVec.ofNat 64 o).toNat = o := link_bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : nOut.toNat ≤ o := by simp [BitVec.ule, hoN] at hDone; exact hDone
    exact hQ 1#64 fun _ k hk => hPrev k (by omega)
  · have hoLt : o < nOut.toNat := by simp [BitVec.ule, hoN] at hCont; exact hCont
    have hi1 : (offOuts + (BitVec.ofNat 64 o <<< 1)).toNat = offOuts.toNat + 2 * o := by
      rw [link_bv64_add_toNat (by rw [link_bv64_shl_toNat (by rw [hoN]; omega), hoN]
                                  omega),
          link_bv64_shl_toNat (by rw [hoN]; omega), hoN]; omega
    have hi2 : (offOuts + (BitVec.ofNat 64 o <<< 1) + 1).toNat = offOuts.toNat + 2 * o + 1 := by
      rw [link_bv64_add_toNat (by rw [hi1, show (1 : BitVec 64).toNat = 1 from rfl]; omega), hi1]
      rfl
    refine linkStepRead hRead hm hLen64 hi1 (by omega) ?_; t_wp_unfold
    refine linkStepRead hRead hm hLen64 hi2 (by omega) ?_; t_wp_unfold
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hV1 : (BitVec.ofNat 64 (word32At bs (offOuts.toNat + 2 * o)).toNat >>> 1).toNat =
        ((word32At bs (offOuts.toNat + 2 * o)) >>> 1).toNat := by
      rw [link_bv64_lshr_toNat, link_bv64_eq_ofNat_u32, link_u32_lsr1_toNat]
    have hV2 : (BitVec.ofNat 64 (word32At bs (offOuts.toNat + 2 * o + 1)).toNat >>> 1).toNat =
        ((word32At bs (offOuts.toNat + 2 * o + 1)) >>> 1).toNat := by
      rw [link_bv64_lshr_toNat, link_bv64_eq_ofNat_u32, link_u32_lsr1_toNat]
    simp only [Bool.and_eq_true, BitVec.ult, decide_eq_true_eq, hV1, hV2] at hOk
    have hNext : BitVec.ofNat 64 o + 1 = BitVec.ofNat 64 (o + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [link_bv64_add_toNat (by rw [hoN]; simp; omega), hoN,
          link_bv64_ofNat_toNat_lt (by omega)]; rfl
    refine hlt (nOut.toNat - (o + 1)) _ m (by omega)
      ⟨rfl, o + 1, by omega, rfl, hNext, fun k hk => ?_⟩
    by_cases hko : k < o
    · exact hPrev k hko
    · have : k = o := by omega
      subst this; exact hOk

theorem mulCutLinkCheckCec2_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hGates : ∀ xs m Q X, checkCec2GatesSpec xs m Q X →
      Γ "mul_cut_link_check_cec2_gates" [i64, i64, i64] [i64] xs m Q X)
    (hOuts : ∀ xs m Q X, checkCec2OutsSpec xs m Q X →
      Γ "mul_cut_link_check_cec2_outs" [i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkCec2Spec xs m Q X → Func.wp Γ mulCutLinkCheckCec2Fn.body xs m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨bs, R, hLenEq, hLen64, hm, hQ⟩
  dsimp only [Func.wp, mulCutLinkCheckCec2Fn]; t_wp_unfold
  refine ⟨fun h0 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, beq_iff_eq] at h0
  have hGe20 : 20 ≤ bs.length := by rw [← hLenEq]; exact h0.1
  have hAl4 : bs.length % 4 = 0 := by
    have := congrArg BitVec.toNat h0.2
    rw [link_bv64_and3_toNat, hLenEq] at this; exact this
  refine linkStepRead hRead hm hLen64 (n := 0) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hLen64 (n := 1) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hLen64 (n := 2) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hLen64 (n := 3) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hLen64 (n := 4) rfl (by omega) ?_; t_wp_unfold
  refine ⟨fun hAll => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  simp only [Bool.and_eq_true, beq_iff_eq, BitVec.ult, BitVec.ule, decide_eq_true_eq] at hAll
  rcases hAll with ⟨⟨⟨hMag, hVer⟩, ⟨hOrigLt, hO1⟩⟩, ⟨hOLe, hLenW⟩⟩
  have hMagEq : word32At bs 0 = cec2Magic := by
    have ht := congrArg BitVec.toNat hMag; rw [link_bv64_eq_ofNat_u32] at ht
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ht)
  have hVerEq : word32At bs 1 = cec2Version := by
    have ht := congrArg BitVec.toNat hVer; rw [link_bv64_eq_ofNat_u32] at ht
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ht)
  let nPi := (word32At bs 2).toNat
  let nG := (word32At bs 3).toNat
  let nO := (word32At bs 4).toNat
  have hPiLt32 : nPi < 2 ^ 32 := (word32At bs 2).toNat_lt
  have hGLt32 : nG < 2 ^ 32 := (word32At bs 3).toNat_lt
  have hOLt32 : nO < 2 ^ 32 := (word32At bs 4).toNat_lt
  have hOrigToNat : (BitVec.ofNat 64 nPi + 1 + BitVec.ofNat 64 nG).toNat = nPi + 1 + nG := by
    have h1 : (BitVec.ofNat 64 nPi + 1).toNat = nPi + 1 := by
      rw [link_bv64_add_toNat (by rw [link_bv64_ofNat_toNat_lt (by omega)]; simp; omega),
          link_bv64_ofNat_toNat_lt (by omega)]; rfl
    rw [link_bv64_add_toNat (by rw [h1, link_bv64_ofNat_toNat_lt (by omega)]; omega),
        h1, link_bv64_ofNat_toNat_lt (by omega)]
  have hOrigBd : nPi + 1 + nG < cecMaxNodes := by
    rw [hOrigToNat] at hOrigLt; exact hOrigLt
  have hO1' : 1 ≤ nO := by rw [link_bv64_ofNat_toNat_lt (by omega)] at hO1; exact hO1
  have hOLe' : nO ≤ cecMaxOut := by rw [link_bv64_ofNat_toNat_lt (by omega)] at hOLe; exact hOLe
  have hLenExact : bs.length = 20 + 8 * nG + 8 * nO := by
    have ht := congrArg BitVec.toNat hLenW
    have hnG : (BitVec.ofNat 64 nG).toNat = nG := link_bv64_ofNat_toNat_lt (by omega)
    have hnO : (BitVec.ofNat 64 nO).toNat = nO := link_bv64_ofNat_toNat_lt (by omega)
    have hg8 : (BitVec.ofNat 64 (8 * (BitVec.ofNat 64 nG).toNat)).toNat = 8 * nG := by
      rw [hnG, link_bv64_ofNat_toNat_lt (by omega)]
    have ho8 : (BitVec.ofNat 64 (8 * (BitVec.ofNat 64 nO).toNat)).toNat = 8 * nO := by
      rw [hnO, link_bv64_ofNat_toNat_lt (by omega)]
    have h1 : ((20 : BitVec 64) +
        BitVec.ofNat 64 (8 * (BitVec.ofNat 64 nG).toNat)).toNat = 20 + 8 * nG := by
      rw [link_bv64_add_toNat (by rw [hg8]; simp; omega), hg8]; rfl
    have h2 : ((20 : BitVec 64) + BitVec.ofNat 64 (8 * (BitVec.ofNat 64 nG).toNat) +
        BitVec.ofNat 64 (8 * (BitVec.ofNat 64 nO).toNat)).toNat = 20 + 8 * nG + 8 * nO := by
      rw [link_bv64_add_toNat (by rw [h1, ho8]; omega), h1, ho8]
    rw [hLenEq] at ht
    simpa only [nG, nO] using (ht.trans h2)
  refine linkStepCall (fun (rg, ()) m1 => m = m1 ∧
      (rg = 1#64 → ∀ g < nG,
        ((word32At bs (5 + 2 * g)) >>> 1).toNat < nPi + 1 + g ∧
        ((word32At bs (5 + 2 * g + 1)) >>> 1).toNat < nPi + 1 + g))
    (hGates _ m _ X ?_) ?_
  · dsimp only [vals, Arg.val, checkCec2GatesSpec]
    exact ⟨bs, R,
      by rw [link_bv64_ofNat_toNat_lt (by omega)]; unfold cecMaxNodes at *; omega,
      by rw [link_bv64_ofNat_toNat_lt (by omega)]; unfold cecMaxNodes at *; omega,
      by rw [link_bv64_ofNat_toNat_lt (by omega)]; omega,
      hLen64, hm, fun rc hrc => ⟨rfl, by
        rw [link_bv64_ofNat_toNat_lt (by omega), link_bv64_ofNat_toNat_lt (by omega)] at hrc
        exact hrc⟩⟩
  · rintro ⟨rg, ⟨⟩⟩ m1 ⟨rfl, hRg⟩; t_wp_unfold
    refine ⟨fun hg1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hGatesOk := hRg hg1
    have hOffOuts : ((5 : BitVec 64) + (BitVec.ofNat 64 nG <<< 1)).toNat = 5 + 2 * nG := by
      have hg2 : (BitVec.ofNat 64 nG <<< 1).toNat = 2 * nG := by
        rw [link_bv64_shl_toNat (by rw [link_bv64_ofNat_toNat_lt (by omega)]; omega),
            link_bv64_ofNat_toNat_lt (by omega)]; omega
      rw [link_bv64_add_toNat (by rw [hg2]; simp; omega), hg2]; rfl
    refine linkStepCall (fun (ro, ()) m2 => m = m2 ∧
        (ro = 1#64 → ∀ o < nO,
          ((word32At bs (5 + 2 * nG + 2 * o)) >>> 1).toNat < nPi + 1 + nG ∧
          ((word32At bs (5 + 2 * nG + 2 * o + 1)) >>> 1).toNat < nPi + 1 + nG))
      (hOuts _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val, checkCec2OutsSpec]
      exact ⟨bs, R,
        by rw [link_bv64_ofNat_toNat_lt (by omega)]; exact hOLe',
        by rw [hOffOuts, link_bv64_ofNat_toNat_lt (by omega)]; omega,
        hLen64, hm, fun rc hrc => ⟨rfl, by
          rw [hOffOuts, link_bv64_ofNat_toNat_lt (by omega), hOrigToNat] at hrc
          exact hrc⟩⟩
    · rintro ⟨ro, ⟨⟩⟩ m2 ⟨rfl, hRo⟩; t_wp_unfold
      refine hQ ro fun h1 => ?_
      exact ⟨hGe20, hAl4, hMagEq, hVerEq, hOrigBd, hO1', hOLe', hLenExact, hGatesOk, hRo h1⟩

theorem mulCutLinkCheckCutHdr_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkCutHdrSpec xs m Q X → Func.wp Γ mulCutLinkCheckCutHdrFn.body xs m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨bs, R, hLenEq, hLen64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  dsimp only [Func.wp, mulCutLinkCheckCutHdrFn]; t_wp_unfold
  refine ⟨fun h0 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, beq_iff_eq] at h0
  have hGe24 : 24 ≤ bs.length := by rw [← hLenEq]; exact h0.1
  refine linkStepRead hRead hm hLen64 (n := 0) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hLen64 (n := 1) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hLen64 (n := 2) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hLen64 (n := 3) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hLen64 (n := 4) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hm hLen64 (n := 5) rfl (by omega) ?_; t_wp_unfold
  refine ⟨fun hBnd => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  let nPi := (word32At bs 0).toNat
  let nCut := (word32At bs 1).toNat
  let nOut := (word32At bs 2).toNat
  let nTgt := (word32At bs 3).toNat
  let nLane := (word32At bs 4).toNat
  let nShell := (word32At bs 5).toNat
  have hN0 : (BitVec.ofNat 64 nPi).toNat = nPi := link_bv64_eq_ofNat_u32 _
  have hN1 : (BitVec.ofNat 64 nCut).toNat = nCut := link_bv64_eq_ofNat_u32 _
  have hN2 : (BitVec.ofNat 64 nOut).toNat = nOut := link_bv64_eq_ofNat_u32 _
  have hN3 : (BitVec.ofNat 64 nTgt).toNat = nTgt := link_bv64_eq_ofNat_u32 _
  have hN4 : (BitVec.ofNat 64 nLane).toNat = nLane := link_bv64_eq_ofNat_u32 _
  have hN5 : (BitVec.ofNat 64 nShell).toNat = nShell := link_bv64_eq_ofNat_u32 _
  simp only [Bool.and_eq_true, BitVec.ult, decide_eq_true_eq, link_bv64_eq_ofNat_u32,
    show (268435456 : BitVec 64).toNat = 268435456 from rfl] at hBnd
  rcases hBnd with ⟨⟨⟨hPiM, hCutM⟩, ⟨hOutM, hTgtM⟩⟩, ⟨hLaneM, hShellM⟩⟩
  have hPiM' : nPi < mulCutMaxCount := hPiM
  have hCutM' : nCut < mulCutMaxCount := hCutM
  have hOutM' : nOut < mulCutMaxCount := hOutM
  have hTgtM' : nTgt < mulCutMaxCount := hTgtM
  have hLaneM' : nLane < mulCutMaxCount := hLaneM
  have hShellM' : nShell < mulCutMaxCount := hShellM
  have hWant :
      ((((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut +
        (BitVec.ofNat 64 nLane <<< 1) + BitVec.ofNat 64 nCut + BitVec.ofNat 64 nLane +
        (BitVec.ofNat 64 nShell <<< 1) + BitVec.ofNat 64 nOut +
          BitVec.ofNat 64 nShell) <<< 2).toNat)
      = 4 * mulCutTotalWords nCut nOut nTgt nLane nShell := by
    have ht2 : (BitVec.ofNat 64 nTgt <<< 1).toNat = 2 * nTgt := by
      rw [link_bv64_shl_toNat (by rw [hN3]; omega), hN3]; omega
    have hl2 : (BitVec.ofNat 64 nLane <<< 1).toNat = 2 * nLane := by
      rw [link_bv64_shl_toNat (by rw [hN4]; omega), hN4]; omega
    have hs2 : (BitVec.ofNat 64 nShell <<< 1).toNat = 2 * nShell := by
      rw [link_bv64_shl_toNat (by rw [hN5]; omega), hN5]; omega
    have hw0 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1)).toNat = 6 + 2 * nTgt := by
      rw [link_bv64_add_toNat (by rw [ht2]; simp; omega), ht2]; rfl
    have hw1 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut).toNat =
        6 + 2 * nTgt + nOut := by
      rw [link_bv64_add_toNat (by rw [hw0, hN2]; omega), hw0, hN2]
    have hw2 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut +
        (BitVec.ofNat 64 nLane <<< 1)).toNat = 6 + 2 * nTgt + nOut + 2 * nLane := by
      rw [link_bv64_add_toNat (by rw [hw1, hl2]; omega), hw1, hl2]
    have hw3 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut +
        (BitVec.ofNat 64 nLane <<< 1) + BitVec.ofNat 64 nCut).toNat =
        6 + 2 * nTgt + nOut + 2 * nLane + nCut := by
      rw [link_bv64_add_toNat (by rw [hw2, hN1]; omega), hw2, hN1]
    have hw4 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut +
        (BitVec.ofNat 64 nLane <<< 1) + BitVec.ofNat 64 nCut + BitVec.ofNat 64 nLane).toNat =
        6 + 2 * nTgt + nOut + 2 * nLane + nCut + nLane := by
      rw [link_bv64_add_toNat (by rw [hw3, hN4]; omega), hw3, hN4]
    have hw5 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut +
        (BitVec.ofNat 64 nLane <<< 1) + BitVec.ofNat 64 nCut + BitVec.ofNat 64 nLane +
        (BitVec.ofNat 64 nShell <<< 1)).toNat =
        6 + 2 * nTgt + nOut + 2 * nLane + nCut + nLane + 2 * nShell := by
      rw [link_bv64_add_toNat (by rw [hw4, hs2]; omega), hw4, hs2]
    have hw6 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut +
        (BitVec.ofNat 64 nLane <<< 1) + BitVec.ofNat 64 nCut + BitVec.ofNat 64 nLane +
        (BitVec.ofNat 64 nShell <<< 1) + BitVec.ofNat 64 nOut).toNat =
        6 + 2 * nTgt + nOut + 2 * nLane + nCut + nLane + 2 * nShell + nOut := by
      rw [link_bv64_add_toNat (by rw [hw5, hN2]; omega), hw5, hN2]
    have hw7 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut +
        (BitVec.ofNat 64 nLane <<< 1) + BitVec.ofNat 64 nCut + BitVec.ofNat 64 nLane +
        (BitVec.ofNat 64 nShell <<< 1) + BitVec.ofNat 64 nOut + BitVec.ofNat 64 nShell).toNat =
        mulCutTotalWords nCut nOut nTgt nLane nShell := by
      rw [link_bv64_add_toNat (by rw [hw6, hN5]; omega), hw6, hN5]; rfl
    rw [link_bv64_shl_toNat (by rw [hw7]; unfold mulCutTotalWords; omega), hw7]
    omega
  refine hQ _ fun hSel => ?_
  split at hSel
  · rename_i hlOk
    have hLenMatch : bs.length = 4 * mulCutTotalWords nCut nOut nTgt nLane nShell := by
      have ht := congrArg BitVec.toNat hlOk
      rw [hLenEq] at ht
      exact ht.trans hWant
    let offTgtOuts := 6 + 2 * nTgt
    let offLane := offTgtOuts + nOut
    let offLaneOuts := offLane + 2 * nLane
    let offLaneMap := offLaneOuts + nCut
    let offShell := offLaneMap + nLane
    let offShellOuts := offShell + 2 * nShell
    let offShellMap := offShellOuts + nOut
    let p : MulCutProblem :=
      { nPi := nPi, nCut := nCut, nOut := nOut
      , tgt := { A := nPi, nodes := readAndPairs bs 6 nTgt }
      , tgtOuts := readWords bs offTgtOuts nOut
      , lanes := { A := nPi, nodes := readAndPairs bs offLane nLane }
      , laneOuts := readWords bs offLaneOuts nCut
      , laneToTgt := readWords bs offLaneMap nLane
      , shell := { A := nPi + nCut, nodes := readAndPairs bs offShell nShell }
      , shellOuts := readWords bs offShellOuts nOut
      , shellToTgt := readWords bs offShellMap nShell }
    have hParse : parseMulCutProblem bs = some p := by
      unfold parseMulCutProblem
      simp [hPiM', hCutM', hOutM', hTgtM', hLaneM', hShellM', hLenMatch,
        nPi, nCut, nOut, nTgt, nLane, nShell, p,
        offTgtAnds, MulCutNative.offTgtOuts, MulCutNative.offLaneAnds,
        MulCutNative.offLaneOuts, MulCutNative.offLaneMap, MulCutNative.offShellAnds,
        MulCutNative.offShellOuts, MulCutNative.offShellMap,
        offTgtOuts, offLane, offLaneOuts, offLaneMap, offShell, offShellOuts, offShellMap]
      unfold mulCutTotalWords; omega
    have hSzT : p.tgt.nodes.size = nTgt := by simp [p, readAndPairs]
    have hSzL : p.lanes.nodes.size = nLane := by simp [p, readAndPairs]
    have hSzS : p.shell.nodes.size = nShell := by simp [p, readAndPairs]
    refine ⟨p, hParse, rfl, rfl, rfl, hSzT, hSzL, hSzS, hPiM', hCutM', hOutM',
      hSzT ▸ hTgtM', hSzL ▸ hLaneM', hSzS ▸ hShellM', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hSzT, hSzL, hSzS]; exact hLenMatch
    · rw [hSzT]
    · rw [hSzT]
    · rw [hSzT, hSzL]
    · rw [hSzT, hSzL]
    · rw [hSzT, hSzL, hSzS]
    · rw [hSzT, hSzL, hSzS]
  · cases hSel

theorem mulCutLinkCheckTgtGates_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkTgtGatesSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckTgtGatesFn.body xs m Q X := by
  rintro ⟨subBuf, cutBuf, nGates, ⟨⟩⟩ m Q X ⟨subBs, cutBs, Rs, Rc, hGM, hSL, hS64, hCL, hC64,
    hmS, hmC, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  dsimp only [Func.wp, mulCutLinkCheckTgtGatesFn]; t_wp_unfold
  have hNW : (nGates <<< 1).toNat = 2 * nGates.toNat := by
    rw [link_bv64_shl_toNat (by omega)]; omega
  refine wp_loop_group
    (fun rem (kV, ()) mL => m = mL ∧ ∃ k : Nat, k ≤ 2 * nGates.toNat ∧
      rem = 2 * nGates.toNat - k ∧ kV = BitVec.ofNat 64 k ∧
      ∀ j < k, word32At subBs (5 + j) = word32At cutBs (6 + j))
    ?_ (fun J hJ => by
      t_wp_unfold
      exact hJ (2 * nGates.toNat) (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
  rintro J rem ⟨kV, ⟨⟩⟩ mL hlt ⟨rfl, k, hkLe, hrem, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hkN : (BitVec.ofNat 64 k).toNat = k := link_bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : 2 * nGates.toNat ≤ k := by simp [BitVec.ule, hkN, hNW] at hDone; exact hDone
    refine hQ 1#64 fun _ => ?_
    apply Array.ext
    · simp [readAndPairs]
    · intro i hi1 hi2
      have hi : i < nGates.toNat := by simpa [readAndPairs] using hi1
      simp only [readAndPairs, Array.getElem_ofFn, Prod.mk.injEq]
      exact ⟨(hPrev (2 * i) (by omega)).symm,
        by have := (hPrev (2 * i + 1) (by omega)).symm
           simpa [Nat.add_assoc] using this⟩
  · have hkLt : k < 2 * nGates.toNat := by simp [BitVec.ule, hkN, hNW] at hCont; exact hCont
    have hIs : (5#64 + BitVec.ofNat 64 k).toNat = 5 + k := by
      rw [link_bv64_add_toNat (by rw [hkN]; simp; omega), hkN]; rfl
    have hIc : (6#64 + BitVec.ofNat 64 k).toNat = 6 + k := by
      rw [link_bv64_add_toNat (by rw [hkN]; simp; omega), hkN]; rfl
    refine linkStepRead hRead hmS hS64 hIs (by omega) ?_; t_wp_unfold
    refine linkStepRead hRead hmC hC64 hIc (by omega) ?_; t_wp_unfold
    refine ⟨fun hEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hWeq : word32At subBs (5 + k) = word32At cutBs (6 + k) := by
      have ht := congrArg BitVec.toNat hEq
      rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32] at ht
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ht)
    have hNext : BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [link_bv64_add_toNat (by rw [hkN]; simp; omega), hkN,
          link_bv64_ofNat_toNat_lt (by omega)]; rfl
    refine hlt (2 * nGates.toNat - (k + 1)) _ m (by omega)
      ⟨rfl, k + 1, by omega, rfl, hNext, fun j hj => ?_⟩
    by_cases hjk : j < k
    · exact hPrev j hjk
    · have : j = k := by omega
      subst this; exact hWeq

theorem mulCutLinkCheckTgtOuts_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkTgtOutsSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckTgtOutsFn.body xs m Q X := by
  rintro ⟨subBuf, cutBuf, nGates, nOut, side, ⟨⟩⟩ m Q X
    ⟨subBs, cutBs, Rs, Rc, hGM, hOM, hSide, hSL, hS64, hCL, hC64, hmS, hmC, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  dsimp only [Func.wp, mulCutLinkCheckTgtOutsFn]; t_wp_unfold
  have hNG2 : (nGates <<< 1).toNat = 2 * nGates.toNat := by
    rw [link_bv64_shl_toNat (by omega)]; omega
  have hSubOff : (5#64 + (nGates <<< 1)).toNat = 5 + 2 * nGates.toNat := by
    rw [link_bv64_add_toNat (by rw [hNG2]; simp; omega), hNG2]; rfl
  have hCutOff : (6#64 + (nGates <<< 1)).toNat = 6 + 2 * nGates.toNat := by
    rw [link_bv64_add_toNat (by rw [hNG2]; simp; omega), hNG2]; rfl
  refine wp_loop_group
    (fun rem (oV, ()) mL => m = mL ∧ ∃ o : Nat, o ≤ nOut.toNat ∧ rem = nOut.toNat - o ∧
      oV = BitVec.ofNat 64 o ∧
      ∀ k < o, word32At subBs (5 + 2 * nGates.toNat + 2 * k + side.toNat) =
        word32At cutBs (6 + 2 * nGates.toNat + k))
    ?_ (fun J hJ => by
      t_wp_unfold
      exact hJ nOut.toNat (0#64, ()) m ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
  rintro J rem ⟨oV, ⟨⟩⟩ mL hlt ⟨rfl, o, hoLe, hrem, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hoN : (BitVec.ofNat 64 o).toNat = o := link_bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : nOut.toNat ≤ o := by simp [BitVec.ule, hoN] at hDone; exact hDone
    exact hQ 1#64 fun _ k hk => hPrev k (by omega)
  · have hoLt : o < nOut.toNat := by simp [BitVec.ule, hoN] at hCont; exact hCont
    have hIs0 : (5#64 + (nGates <<< 1) + (BitVec.ofNat 64 o <<< 1)).toNat =
        5 + 2 * nGates.toNat + 2 * o := by
      rw [link_bv64_add_toNat (by rw [hSubOff, link_bv64_shl_toNat (by rw [hoN]; omega),
                                      hoN]; omega),
          hSubOff, link_bv64_shl_toNat (by rw [hoN]; omega), hoN]; omega
    have hIs : (5#64 + (nGates <<< 1) + (BitVec.ofNat 64 o <<< 1) + side).toNat =
        5 + 2 * nGates.toNat + 2 * o + side.toNat := by
      rw [link_bv64_add_toNat (by rw [hIs0]; omega), hIs0]
    have hIc : (6#64 + (nGates <<< 1) + BitVec.ofNat 64 o).toNat = 6 + 2 * nGates.toNat + o := by
      rw [link_bv64_add_toNat (by rw [hCutOff, hoN]; omega), hCutOff, hoN]
    refine linkStepRead hRead hmS hS64 hIs (by omega) ?_; t_wp_unfold
    refine linkStepRead hRead hmC hC64 hIc (by omega) ?_; t_wp_unfold
    refine ⟨fun hEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hWeq : word32At subBs (5 + 2 * nGates.toNat + 2 * o + side.toNat) =
        word32At cutBs (6 + 2 * nGates.toNat + o) := by
      have ht := congrArg BitVec.toNat hEq
      rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32] at ht
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ht)
    have hNext : BitVec.ofNat 64 o + 1 = BitVec.ofNat 64 (o + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [link_bv64_add_toNat (by rw [hoN]; simp; omega), hoN,
          link_bv64_ofNat_toNat_lt (by omega)]; rfl
    refine hlt (nOut.toNat - (o + 1)) _ m (by omega)
      ⟨rfl, o + 1, by omega, rfl, hNext, fun k hk => ?_⟩
    by_cases hko : k < o
    · exact hPrev k hko
    · have : k = o := by omega
      subst this; exact hWeq

theorem mulCutLinkCheckShellPiMap_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkShellPiMapSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckShellPiMapFn.body xs m Q X := by
  rintro ⟨witBuf, offP, offC, nShellPi, cecNPi, ⟨⟩⟩ m Q X
    ⟨witBs, R, hSP, hCP, hLP, hLC, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  dsimp only [Func.wp, mulCutLinkCheckShellPiMapFn]
  refine wp_loop_group
    (fun rem (iV, ()) mL => m = mL ∧ ∃ i : Nat, i ≤ nShellPi.toNat ∧ rem = nShellPi.toNat - i ∧
      iV = BitVec.ofNat 64 i ∧
      ∀ k < i,
        let cl := word32At witBs (offP.toNat + k)
        cl ≠ mulCutLinkUnmapped →
          (cl &&& 1) = 0 ∧ 1 ≤ (cl >>> 1).toNat ∧ (cl >>> 1).toNat ≤ cecNPi.toNat ∧
          (word32At witBs (offC.toNat + ((cl >>> 1).toNat - 1))).toNat = k + 1)
    ?_ (fun J hJ => by
      t_wp_unfold
      exact hJ nShellPi.toNat (0#64, ()) m
        ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
  rintro J rem ⟨iV, ⟨⟩⟩ mL hlt ⟨rfl, i, hiLe, hrem, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hiN : (BitVec.ofNat 64 i).toNat = i := link_bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : nShellPi.toNat ≤ i := by simp [BitVec.ule, hiN] at hDone; exact hDone
    refine hQ 1#64 fun _ => ⟨by simp [readWords], by simp [readWords], fun k hk => ?_⟩
    dsimp only
    rw [link_readWords_getD hk]
    intro hNe
    have hP := hPrev k (by omega) hNe
    refine ⟨hP.1, hP.2.1, hP.2.2.1, ?_⟩
    rw [link_readWords_getD (by omega)]; exact hP.2.2.2
  · have hiLt : i < nShellPi.toNat := by simp [BitVec.ule, hiN] at hCont; exact hCont
    have hIdx : (offP + BitVec.ofNat 64 i).toNat = offP.toNat + i := by
      rw [link_bv64_add_toNat (by rw [hiN]; omega), hiN]
    refine linkStepRead hRead hm hL64 hIdx (by omega) ?_; t_wp_unfold
    let cl := word32At witBs (offP.toNat + i)
    have hNext : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [link_bv64_add_toNat (by rw [hiN, show (1 : BitVec 64).toNat = 1 from rfl]; omega), hiN,
          link_bv64_ofNat_toNat_lt (by omega)]; rfl
    refine ⟨fun hUn => ?_, fun hMap => ?_⟩
    · have hEqUn := link_bv64_eq_unmapped hUn
      refine hlt (nShellPi.toNat - (i + 1)) _ m (by omega)
        ⟨rfl, i + 1, by omega, rfl, hNext, fun k hk => ?_⟩
      by_cases hki : k < i
      · exact hPrev k hki
      · have : k = i := by omega
        subst this; dsimp only; intro hNe; exact absurd hEqUn hNe
    · refine ⟨fun hC1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      simp only [Bool.and_eq_true, beq_iff_eq, BitVec.ule, decide_eq_true_eq,
        show (1 : BitVec 64).toNat = 1 from rfl] at hC1
      rcases hC1 with ⟨⟨hEv, hK1⟩, hK2⟩
      have hClEv : (cl &&& 1) = 0 := by
        have ht := congrArg BitVec.toNat hEv
        rw [link_bv64_and1_toNat, link_bv64_eq_ofNat_u32] at ht
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        rw [UInt32.toNat_toBitVec, link_u32_and1_toNat]; exact ht
      have hKVal : (BitVec.ofNat 64 cl.toNat >>> 1).toNat = (cl >>> 1).toNat := by
        rw [link_bv64_lshr_toNat, link_bv64_eq_ofNat_u32, link_u32_lsr1_toNat]
      rw [hKVal] at hK1 hK2
      have hCidx : (offC + ((BitVec.ofNat 64 cl.toNat >>> 1) - 1)).toNat =
          offC.toNat + ((cl >>> 1).toNat - 1) := by
        have hSub : ((BitVec.ofNat 64 cl.toNat >>> 1) - 1).toNat = (cl >>> 1).toNat - 1 := by
          rw [link_bv64_sub_toNat (by rw [hKVal, show (1 : BitVec 64).toNat = 1 from rfl]; omega),
              hKVal]; rfl
        rw [link_bv64_add_toNat (by rw [hSub]; omega), hSub]
      refine linkStepRead hRead hm hL64 hCidx (by omega) ?_; t_wp_unfold
      refine ⟨fun hBack => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hBackEq : (word32At witBs (offC.toNat + ((cl >>> 1).toNat - 1))).toNat = i + 1 := by
        have ht := congrArg BitVec.toNat hBack
        rw [link_bv64_eq_ofNat_u32,
            link_bv64_add_toNat (by rw [hiN, show (1 : BitVec 64).toNat = 1 from rfl]; omega),
            hiN] at ht
        exact ht
      refine hlt (nShellPi.toNat - (i + 1)) _ m (by omega)
        ⟨rfl, i + 1, by omega, rfl, hNext, fun k hk => ?_⟩
      by_cases hki : k < i
      · exact hPrev k hki
      · have : k = i := by omega
        subst this; dsimp only; intro _; exact ⟨hClEv, hK1, hK2, hBackEq⟩

theorem mulCutLinkCecGateMatch_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, cecGateMatchSpec xs m Q X →
      Func.wp Γ mulCutLinkCecGateMatchFn.body xs m Q X := by
  rintro ⟨cecBuf, nPi, nGates, ma, mb, tl, ⟨⟩⟩ m Q X
    ⟨bs, R, hma32, hmb32, htl32, hPiM, hGM, hLen, hL64, hm, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  dsimp only [Func.wp, mulCutLinkCecGateMatchFn]; t_wp_unfold
  have hma0 : (UInt32.ofNat ma.toNat == 0) = (ma == 0) :=
    link_u32_beq_eq_bv64_beq (b := 0) hma32 (by decide)
  have hmb0 : (UInt32.ofNat mb.toNat == 0) = (mb == 0) :=
    link_u32_beq_eq_bv64_beq (b := 0) hmb32 (by decide)
  have hma1 : (UInt32.ofNat ma.toNat == 1) = (ma == 1) :=
    link_u32_beq_eq_bv64_beq (b := 1) hma32 (by decide)
  have hmb1 : (UInt32.ofNat mb.toNat == 1) = (mb == 1) :=
    link_u32_beq_eq_bv64_beq (b := 1) hmb32 (by decide)
  have hmab : (UInt32.ofNat ma.toNat == UInt32.ofNat mb.toNat) = (ma == mb) :=
    link_u32_beq_eq_bv64_beq hma32 hmb32
  have htl0 : (UInt32.ofNat tl.toNat == 0) = (tl == 0) :=
    link_u32_beq_eq_bv64_beq (b := 0) htl32 (by decide)
  have htlMb : (UInt32.ofNat tl.toNat == UInt32.ofNat mb.toNat) = (tl == mb) :=
    link_u32_beq_eq_bv64_beq htl32 hmb32
  have htlMa : (UInt32.ofNat tl.toNat == UInt32.ofNat ma.toNat) = (tl == ma) :=
    link_u32_beq_eq_bv64_beq htl32 hma32
  refine ⟨fun hShT => ?_, fun hShF => ?_⟩
  · have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 5 nGates.toNat } nPi.toNat
        (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat) (UInt32.ofNat tl.toNat) = true := by
      unfold gateMatch; rw [hma0, hmb0, htl0, hma1, htlMb, hmb1, htlMa, hmab, hShT]; rfl
    rw [hG] at hQ; exact hQ
  · have hOddEq : (UInt32.ofNat tl.toNat &&& 1 == 0) = (tl &&& 1 == 0) := by
      have h1 : (UInt32.ofNat tl.toNat &&& 1).toNat = (tl &&& 1).toNat := by
        rw [link_u32_and1_toNat, link_u32_ofNat_toNat_lt htl32, link_bv64_and1_toNat]
      have h2 := link_u32_beq_eq_bv64_beq (a := tl &&& 1) (b := 0)
        (by rw [link_bv64_and1_toNat]; omega) (by decide)
      have h3 : UInt32.ofNat (tl &&& 1).toNat = UInt32.ofNat tl.toNat &&& 1 := by
        rw [← h1]; exact link_u32_ofNat_eq_self _
      rwa [h3] at h2
    refine ⟨fun hNeg => ?_, fun hEven => ?_⟩
    · have hEvF : (tl &&& 1 == 0) = false := beq_eq_false_iff_ne.mpr hNeg
      have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 5 nGates.toNat }
          nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
          (UInt32.ofNat tl.toNat) = false := by
        unfold gateMatch
        rw [hma0, hmb0, htl0, hma1, htlMb, hmb1, htlMa, hmab, hShF, hOddEq, hEvF]; rfl
      rw [hG] at hQ; exact hQ
    · have hEvenT : (tl &&& 1 == 0) = true := beq_iff_eq.mpr hEven
      have htv : (tl >>> 1).toNat = tl.toNat / 2 := link_bv64_lshr_toNat tl 1
      have htlLsr : (UInt32.ofNat tl.toNat >>> 1).toNat = tl.toNat / 2 := by
        rw [link_u32_lsr1_toNat, link_u32_ofNat_toNat_lt htl32]
      refine ⟨fun hGtB => ?_, fun hLeB => ?_⟩
      · have hGt : nPi.toNat < tl.toNat / 2 := by
          rw [BitVec.ult, htv] at hGtB; exact of_decide_eq_true hGtB
        have hti : ((tl >>> 1) - nPi - 1).toNat = tl.toNat / 2 - nPi.toNat - 1 := by
          have h1 : ((tl >>> 1) - nPi).toNat = tl.toNat / 2 - nPi.toNat := by
            rw [link_bv64_sub_toNat (by rw [htv]; omega), htv]
          rw [link_bv64_sub_toNat (by rw [h1]; simp; omega), h1]; rfl
        refine ⟨fun hInB => ?_, fun hOutB => ?_⟩
        · have hIn : tl.toNat / 2 - nPi.toNat - 1 < nGates.toNat := by
            rw [BitVec.ult, hti] at hInB; exact of_decide_eq_true hInB
          let ti := tl.toNat / 2 - nPi.toNat - 1
          have hIdxA : (5#64 + (((tl >>> 1) - nPi - 1) <<< 1)).toNat = 5 + 2 * ti := by
            rw [link_bv64_add_toNat (by rw [link_bv64_shl_toNat (by rw [hti]; omega),
                                            hti]; simp; omega),
                link_bv64_shl_toNat (by rw [hti]; omega), hti]; simp; omega
          have hIdxB : (5#64 + (((tl >>> 1) - nPi - 1) <<< 1) + 1).toNat =
              5 + 2 * ti + 1 := by
            rw [link_bv64_add_toNat (by rw [hIdxA]; simp; omega), hIdxA]; rfl
          refine linkStepRead hRead hm hL64 hIdxA (by omega) ?_; t_wp_unfold
          refine linkStepRead hRead hm hL64 hIdxB (by omega) ?_; t_wp_unfold
          let taW := word32At bs (5 + 2 * ti)
          let tbW := word32At bs (5 + 2 * ti + 1)
          have heq1 : (UInt32.ofNat ma.toNat == taW) = (ma == BitVec.ofNat 64 taW.toNat) := by
            have h := link_u32_beq_eq_bv64_beq hma32
              (by rw [link_bv64_eq_ofNat_u32]; exact taW.toNat_lt)
            rwa [link_bv64_eq_ofNat_u32, link_u32_ofNat_eq_self] at h
          have heq2 : (UInt32.ofNat mb.toNat == tbW) = (mb == BitVec.ofNat 64 tbW.toNat) := by
            have h := link_u32_beq_eq_bv64_beq hmb32
              (by rw [link_bv64_eq_ofNat_u32]; exact tbW.toNat_lt)
            rwa [link_bv64_eq_ofNat_u32, link_u32_ofNat_eq_self] at h
          have heq3 : (UInt32.ofNat ma.toNat == tbW) = (ma == BitVec.ofNat 64 tbW.toNat) := by
            have h := link_u32_beq_eq_bv64_beq hma32
              (by rw [link_bv64_eq_ofNat_u32]; exact tbW.toNat_lt)
            rwa [link_bv64_eq_ofNat_u32, link_u32_ofNat_eq_self] at h
          have heq4 : (UInt32.ofNat mb.toNat == taW) = (mb == BitVec.ofNat 64 taW.toNat) := by
            have h := link_u32_beq_eq_bv64_beq hmb32
              (by rw [link_bv64_eq_ofNat_u32]; exact taW.toNat_lt)
            rwa [link_bv64_eq_ofNat_u32, link_u32_ofNat_eq_self] at h
          have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 5 nGates.toNat }
              nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
              (UInt32.ofNat tl.toNat) =
              (((ma == BitVec.ofNat 64 taW.toNat) && (mb == BitVec.ofNat 64 tbW.toNat)) ||
               ((ma == BitVec.ofNat 64 tbW.toNat) && (mb == BitVec.ofNat 64 taW.toNat))) := by
            unfold gateMatch
            rw [hma0, hmb0, htl0, hma1, htlMb, hmb1, htlMa, hmab, hShF, hOddEq, hEvenT]
            dsimp only [↓reduceIte]
            rw [htlLsr]
            have hSz : (readAndPairs bs 5 nGates.toNat).size = nGates.toNat := by
              simp [readAndPairs]
            have hB : (decide (nPi.toNat < tl.toNat / 2) &&
                decide (tl.toNat / 2 - nPi.toNat - 1 <
                  (readAndPairs bs 5 nGates.toNat).size)) = true := by
              rw [hSz]; simp [hGt, hIn]
            simp only [Bool.false_eq_true, ↓reduceIte, hB, link_readAndPairs_getD hIn]
            dsimp only [taW, tbW, ti] at heq1 heq2 heq3 heq4
            rw [heq1, heq2, heq3, heq4]
          rw [hG] at hQ
          cases h : (((ma == BitVec.ofNat 64 taW.toNat) &&
              (mb == BitVec.ofNat 64 tbW.toNat)) ||
            ((ma == BitVec.ofNat 64 tbW.toNat) &&
              (mb == BitVec.ofNat 64 taW.toNat))) <;> simpa [h] using hQ
        · have hOut : ¬ (tl.toNat / 2 - nPi.toNat - 1 < nGates.toNat) := by
            rw [BitVec.ult, hti] at hOutB; exact of_decide_eq_false hOutB
          have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 5 nGates.toNat }
              nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
              (UInt32.ofNat tl.toNat) = false := by
            unfold gateMatch
            rw [hma0, hmb0, htl0, hma1, htlMb, hmb1, htlMa, hmab, hShF, hOddEq, hEvenT]
            dsimp only [↓reduceIte]
            rw [htlLsr]; simp [readAndPairs, hGt, hOut]
          rw [hG] at hQ; exact hQ
      · have hNotGt : ¬ (nPi.toNat < tl.toNat / 2) := by
          rw [BitVec.ult, htv] at hLeB; exact of_decide_eq_false hLeB
        have hG : gateMatch { A := nPi.toNat, nodes := readAndPairs bs 5 nGates.toNat }
            nPi.toNat (UInt32.ofNat ma.toNat) (UInt32.ofNat mb.toNat)
            (UInt32.ofNat tl.toNat) = false := by
          unfold gateMatch
          rw [hma0, hmb0, htl0, hma1, htlMb, hmb1, htlMa, hmab, hShF, hOddEq, hEvenT]
          dsimp only [↓reduceIte]
          rw [htlLsr]; simp [hNotGt]
        rw [hG] at hQ; exact hQ

theorem mulCutLinkMapShellLit_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mapShellLitLinkSpec xs m Q X →
      Func.wp Γ mulCutLinkMapShellLitFn.body xs m Q X := by
  rintro ⟨witBuf, offP, offG, nShellPi, lit, ⟨⟩⟩ m Q X
    ⟨witBs, R, nShell, hLit32, hSP, hSh, hBnd, hLP, hLG, hL64, hm, hQ⟩
  dsimp only [Func.wp, mulCutLinkMapShellLitFn]; t_wp_unfold
  have hv : (lit >>> 1).toNat = lit.toNat / 2 := link_bv64_lshr_toNat lit 1
  have huV : (UInt32.ofNat lit.toNat >>> 1).toNat = lit.toNat / 2 := by
    rw [link_u32_lsr1_toNat, link_u32_ofNat_toNat_lt hLit32]
  refine ⟨fun hIs0 => ?_, fun hNe0 => ?_⟩
  · have hv0 : lit.toNat / 2 = 0 := by
      have ht := congrArg BitVec.toNat hIs0; rw [hv] at ht; exact ht
    have hM : mapShellToCecLit nShellPi.toNat (readWords witBs offP.toNat nShellPi.toNat)
        (readWords witBs offG.toNat nShell) (UInt32.ofNat lit.toNat) = UInt32.ofNat lit.toNat := by
      unfold mapShellToCecLit; rw [huV]; simp [hv0]
    rw [hM, link_u32_ofNat_toNat_lt hLit32, BitVec.ofNat_toNat] at hQ; exact hQ
  · have hvPos : lit.toNat / 2 ≠ 0 := by
      intro h0
      have : (lit >>> 1) = 0#64 := BitVec.eq_of_toNat_eq (by rw [hv]; exact h0)
      simp [this] at hNe0
    refine ⟨fun hIsPi => ?_, fun hGtPi => ?_⟩
    · have hvLe : lit.toNat / 2 ≤ nShellPi.toNat := by
        rw [BitVec.ule, hv] at hIsPi; exact of_decide_eq_true hIsPi
      have hIdx : (offP + ((lit >>> 1) - 1)).toNat = offP.toNat + (lit.toNat / 2 - 1) := by
        have h1 : ((lit >>> 1) - 1).toNat = lit.toNat / 2 - 1 := by
          rw [link_bv64_sub_toNat (by rw [hv]; simp; omega), hv]; rfl
        rw [link_bv64_add_toNat (by rw [h1]; omega), h1]
      refine linkStepRead hRead hm hL64 hIdx (by omega) ?_; t_wp_unfold
      let cl := word32At witBs (offP.toNat + (lit.toNat / 2 - 1))
      refine ⟨fun hUn => ?_, fun hNotUn => ?_⟩
      · have hEqUn := link_bv64_eq_unmapped hUn
        have hM : mapShellToCecLit nShellPi.toNat (readWords witBs offP.toNat nShellPi.toNat)
            (readWords witBs offG.toNat nShell) (UInt32.ofNat lit.toNat) = mulCutLinkUnmapped := by
          unfold mapShellToCecLit; rw [huV]
          simp [hvPos, hvLe,
            link_readWords_getD (by omega : lit.toNat / 2 - 1 < nShellPi.toNat),
            hEqUn]
        rw [hM] at hQ; exact hQ
      · have hNeUn := link_bv64_ne_unmapped hNotUn
        have hM : mapShellToCecLit nShellPi.toNat (readWords witBs offP.toNat nShellPi.toNat)
            (readWords witBs offG.toNat nShell) (UInt32.ofNat lit.toNat) =
            cl ^^^ (UInt32.ofNat lit.toNat &&& 1) := by
          unfold mapShellToCecLit; rw [huV]
          simp [hvPos, hvLe,
            link_readWords_getD (by omega : lit.toNat / 2 - 1 < nShellPi.toNat),
            hNeUn, cl]
        rw [hM] at hQ
        have hXor := link_u32_ofNat_xor_and1_bv64 cl.toNat_lt hLit32
        rw [link_u32_ofNat_eq_self, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hXor
        rw [hXor]; exact hQ
    · have hvGt : nShellPi.toNat < lit.toNat / 2 := by
        rw [BitVec.ule, hv] at hGtPi; exact Nat.lt_of_not_ge (of_decide_eq_false hGtPi)
      have hIdx : (offG + ((lit >>> 1) - nShellPi - 1)).toNat =
          offG.toNat + (lit.toNat / 2 - nShellPi.toNat - 1) := by
        have h1 : ((lit >>> 1) - nShellPi).toNat = lit.toNat / 2 - nShellPi.toNat := by
          rw [link_bv64_sub_toNat (by rw [hv]; omega), hv]
        have h2 : ((lit >>> 1) - nShellPi - 1).toNat = lit.toNat / 2 - nShellPi.toNat - 1 := by
          rw [link_bv64_sub_toNat (by rw [h1]; simp; omega), h1]; rfl
        rw [link_bv64_add_toNat (by rw [h2]; omega), h2]
      refine linkStepRead hRead hm hL64 hIdx (by omega) ?_; t_wp_unfold
      let gl := word32At witBs (offG.toNat + (lit.toNat / 2 - nShellPi.toNat - 1))
      have hM : mapShellToCecLit nShellPi.toNat (readWords witBs offP.toNat nShellPi.toNat)
          (readWords witBs offG.toNat nShell) (UInt32.ofNat lit.toNat) =
          gl ^^^ (UInt32.ofNat lit.toNat &&& 1) := by
        unfold mapShellToCecLit; rw [huV]
        simp [hvPos, show ¬ (lit.toNat / 2 ≤ nShellPi.toNat) by omega,
          link_readWords_getD (by omega : lit.toNat / 2 - nShellPi.toNat - 1 < nShell), gl]
      rw [hM] at hQ
      have hXor := link_u32_ofNat_xor_and1_bv64 gl.toNat_lt hLit32
      rw [link_u32_ofNat_eq_self, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hXor
      rw [hXor]; exact hQ

theorem mulCutLinkCheckShellGates_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hMap : ∀ xs m Q X, mapShellLitLinkSpec xs m Q X →
      Γ "mul_cut_link_map_shell_lit" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hGm : ∀ xs m Q X, cecGateMatchSpec xs m Q X →
      Γ "mul_cut_link_cec_gate_match" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkShellGatesSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckShellGatesFn.body xs m Q X := by
  rintro ⟨shellCecBuf, cutBuf, witBuf, offP, offG, ⟨⟩⟩ m Q X
    ⟨cecBs, cutBs, witBs, Rcec, Rcut, Rwit, h20, h24,
     hPiM, hCutM, hOutM, hTgtM, hLaneM, hShM, hSP, hCP, hCG,
     hCecL, hCec64, hCutL, hCut64, hWP, hWG, hW64, hmCec, hmCut, hmWit, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  let nPi := (word32At cutBs 0).toNat
  let nCut := (word32At cutBs 1).toNat
  let nOut := (word32At cutBs 2).toNat
  let nTgt := (word32At cutBs 3).toNat
  let nLane := (word32At cutBs 4).toNat
  let nShell := (word32At cutBs 5).toNat
  let nShellPi := nPi + nCut
  let offShell := 6 + 2 * nTgt + nOut + 2 * nLane + nCut + nLane
  let cecNPi := (word32At cecBs 2).toNat
  let cecNG := (word32At cecBs 3).toNat
  dsimp only [Func.wp, mulCutLinkCheckShellGatesFn]
  refine linkStepRead hRead hmCut hCut64 (n := 0) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmCut hCut64 (n := 1) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmCut hCut64 (n := 2) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmCut hCut64 (n := 3) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmCut hCut64 (n := 4) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmCut hCut64 (n := 5) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmCec hCec64 (n := 2) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmCec hCec64 (n := 3) rfl (by omega) ?_; t_wp_unfold
  have hSPbv : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut).toNat = nShellPi := by
    rw [link_bv64_add_toNat (by rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32]; omega),
        link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32]
  have hOffShBv : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut +
      (BitVec.ofNat 64 nLane <<< 1) + BitVec.ofNat 64 nCut + BitVec.ofNat 64 nLane).toNat =
      offShell := by
    have ht2 : (BitVec.ofNat 64 nTgt <<< 1).toNat = 2 * nTgt := by
      rw [link_bv64_shl_toNat (by rw [link_bv64_eq_ofNat_u32]; omega),
          link_bv64_eq_ofNat_u32]; omega
    have hl2 : (BitVec.ofNat 64 nLane <<< 1).toNat = 2 * nLane := by
      rw [link_bv64_shl_toNat (by rw [link_bv64_eq_ofNat_u32]; omega),
          link_bv64_eq_ofNat_u32]; omega
    have h0 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1)).toNat = 6 + 2 * nTgt := by
      rw [link_bv64_add_toNat (by rw [ht2, show (6 : BitVec 64).toNat = 6 from rfl]; omega), ht2]
      rfl
    have h1 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut).toNat =
        6 + 2 * nTgt + nOut := by
      rw [link_bv64_add_toNat (by rw [h0, link_bv64_eq_ofNat_u32]; omega), h0,
          link_bv64_eq_ofNat_u32]
    have h2 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut +
        (BitVec.ofNat 64 nLane <<< 1)).toNat = 6 + 2 * nTgt + nOut + 2 * nLane := by
      rw [link_bv64_add_toNat (by rw [h1, hl2]; omega), h1, hl2]
    have h3 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut +
        (BitVec.ofNat 64 nLane <<< 1) + BitVec.ofNat 64 nCut).toNat =
        6 + 2 * nTgt + nOut + 2 * nLane + nCut := by
      rw [link_bv64_add_toNat (by rw [h2, link_bv64_eq_ofNat_u32]; omega), h2,
          link_bv64_eq_ofNat_u32]
    rw [link_bv64_add_toNat (by rw [h3, link_bv64_eq_ofNat_u32]; omega), h3,
        link_bv64_eq_ofNat_u32]
  have hLim0 : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut + 1).toNat = nShellPi + 1 := by
    rw [link_bv64_add_toNat (by rw [hSPbv, show (1 : BitVec 64).toNat = 1 from rfl]; omega),
        hSPbv]; rfl
  let piToCec := readWords witBs offP.toNat nShellPi
  let gateMap := readWords witBs offG.toNat nShell
  refine wp_loop_group
    (fun rem (jV, ()) mL => m = mL ∧ ∃ j : Nat, j ≤ nShell ∧ rem = nShell - j ∧
      jV = BitVec.ofNat 64 j ∧
      ∀ k < j,
        let (la, lb) := (readAndPairs cutBs offShell nShell).getD k (0, 0)
        let ma := mapShellToCecLit nShellPi piToCec gateMap la
        let mb := mapShellToCecLit nShellPi piToCec gateMap lb
        (la >>> 1).toNat < nShellPi + 1 + k ∧ (lb >>> 1).toNat < nShellPi + 1 + k ∧
        ma ≠ mulCutLinkUnmapped ∧ mb ≠ mulCutLinkUnmapped ∧
        gateMatch { A := cecNPi, nodes := readAndPairs cecBs 5 cecNG } cecNPi ma mb
          (gateMap.getD k 0) = true)
    ?_ (fun J hJ => by
      t_wp_unfold
      exact hJ nShell (0#64, ()) m ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
  rintro J rem ⟨jV, ⟨⟩⟩ mL hlt ⟨rfl, j, hjLe, hrem, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hjN : (BitVec.ofNat 64 j).toNat = j := link_bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : nShell ≤ j := by simp [BitVec.ule, hjN] at hDone; exact hDone
    exact hQ 1#64 fun _ k hk => hPrev k (by omega)
  · have hjLt : j < nShell := by simp [BitVec.ule, hjN] at hCont; exact hCont
    have hIa : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut +
        (BitVec.ofNat 64 nLane <<< 1) + BitVec.ofNat 64 nCut + BitVec.ofNat 64 nLane +
        (BitVec.ofNat 64 j <<< 1)).toNat = offShell + 2 * j := by
      have hj2 : (BitVec.ofNat 64 j <<< 1).toNat = 2 * j := by
        rw [link_bv64_shl_toNat (by rw [hjN]; omega), hjN]; omega
      rw [link_bv64_add_toNat (by rw [hOffShBv, hj2]; omega), hOffShBv, hj2]
    have hIb : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut +
        (BitVec.ofNat 64 nLane <<< 1) + BitVec.ofNat 64 nCut + BitVec.ofNat 64 nLane +
        (BitVec.ofNat 64 j <<< 1) + 1).toNat = offShell + 2 * j + 1 := by
      rw [link_bv64_add_toNat (by rw [hIa, show (1 : BitVec 64).toNat = 1 from rfl]; omega),
          hIa]; rfl
    refine linkStepRead hRead hmCut hCut64 hIa (by omega) ?_; t_wp_unfold
    refine linkStepRead hRead hmCut hCut64 hIb (by omega) ?_; t_wp_unfold
    let la := word32At cutBs (offShell + 2 * j)
    let lb := word32At cutBs (offShell + 2 * j + 1)
    refine ⟨fun hOkAB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hLim : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut + 1 + BitVec.ofNat 64 j).toNat =
        nShellPi + 1 + j := by
      rw [link_bv64_add_toNat (by rw [hLim0, hjN]; omega), hLim0, hjN]
    have hVa : (BitVec.ofNat 64 la.toNat >>> 1).toNat = (la >>> 1).toNat := by
      rw [link_bv64_lshr_toNat, link_bv64_eq_ofNat_u32, link_u32_lsr1_toNat]
    have hVb : (BitVec.ofNat 64 lb.toNat >>> 1).toNat = (lb >>> 1).toNat := by
      rw [link_bv64_lshr_toNat, link_bv64_eq_ofNat_u32, link_u32_lsr1_toNat]
    dsimp only [la, lb, nPi, nCut, nShellPi] at hVa hVb hLim
    simp only [Bool.and_eq_true, BitVec.ult, decide_eq_true_eq, hLim, hVa, hVb] at hOkAB
    rcases hOkAB with ⟨hLaBnd, hLbBnd⟩
    let ma := mapShellToCecLit nShellPi piToCec gateMap la
    let mb := mapShellToCecLit nShellPi piToCec gateMap lb
    refine linkStepCall (fun (r, ()) m1 => m = m1 ∧ r = BitVec.ofNat 64 ma.toNat)
      (hMap _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val, mapShellLitLinkSpec]
      refine ⟨witBs, Rwit, nShell, by rw [link_bv64_eq_ofNat_u32]; exact la.toNat_lt,
        by rw [hSPbv]; exact hSP, hShM,
        by rw [link_bv64_eq_ofNat_u32, hSPbv]
           have h1 : (la >>> 1).toNat < nShellPi + 1 + j := hLaBnd
           rw [link_u32_lsr1_toNat] at h1; dsimp only [la] at h1; omega,
        by rw [hSPbv]; exact hWP, hWG, hW64, hmWit, ⟨rfl, ?_⟩⟩
      rw [hSPbv, link_bv64_eq_ofNat_u32, link_u32_ofNat_eq_self]
    · rintro ⟨rA, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; t_wp_unfold
      refine linkStepCall (fun (r, ()) m2 => m = m2 ∧ r = BitVec.ofNat 64 mb.toNat)
        (hMap _ m _ X ?_) ?_
      · dsimp only [vals, Arg.val, mapShellLitLinkSpec]
        refine ⟨witBs, Rwit, nShell, by rw [link_bv64_eq_ofNat_u32]; exact lb.toNat_lt,
          by rw [hSPbv]; exact hSP, hShM,
          by rw [link_bv64_eq_ofNat_u32, hSPbv]
             have h1 : (lb >>> 1).toNat < nShellPi + 1 + j := hLbBnd
             rw [link_u32_lsr1_toNat] at h1; dsimp only [lb] at h1; omega,
          by rw [hSPbv]; exact hWP, hWG, hW64, hmWit, ⟨rfl, ?_⟩⟩
        rw [hSPbv, link_bv64_eq_ofNat_u32, link_u32_ofNat_eq_self]
      · rintro ⟨rB, ⟨⟩⟩ m2 ⟨rfl, rfl⟩; t_wp_unfold
        refine ⟨fun hMOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
        simp only [Bool.and_eq_true, bne_iff_ne] at hMOk
        have hMaNe : ma ≠ mulCutLinkUnmapped := link_bv64_ne_unmapped hMOk.1
        have hMbNe : mb ≠ mulCutLinkUnmapped := link_bv64_ne_unmapped hMOk.2
        have hGIdx : (offG + BitVec.ofNat 64 j).toNat = offG.toNat + j := by
          rw [link_bv64_add_toNat (by rw [hjN]; omega), hjN]
        refine linkStepRead hRead hmWit hW64 hGIdx (by omega) ?_; t_wp_unfold
        let tl := word32At witBs (offG.toNat + j)
        refine linkStepCall (fun (rgm, ()) m3 => m = m3 ∧
            rgm = BitVec.ofNat 64 (if gateMatch { A := cecNPi, nodes := readAndPairs cecBs 5 cecNG }
              cecNPi ma mb tl then 1 else 0))
          (hGm _ m _ X ?_) ?_
        · dsimp only [vals, Arg.val, cecGateMatchSpec]
          refine ⟨cecBs, Rcec,
            by rw [link_bv64_eq_ofNat_u32]; exact ma.toNat_lt,
            by rw [link_bv64_eq_ofNat_u32]; exact mb.toNat_lt,
            by rw [link_bv64_eq_ofNat_u32]; exact tl.toNat_lt,
            by rw [link_bv64_eq_ofNat_u32]; exact hCP,
            by rw [link_bv64_eq_ofNat_u32]; exact hCG,
            by rw [link_bv64_eq_ofNat_u32]; exact hCecL,
            hCec64, hmCec, ⟨rfl, ?_⟩⟩
          simp only [link_bv64_eq_ofNat_u32, link_u32_ofNat_eq_self]
          rfl
        · rintro ⟨rgm, ⟨⟩⟩ m3 ⟨rfl, rfl⟩; t_wp_unfold
          refine ⟨fun hGmOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
          have hGmTrue : gateMatch { A := cecNPi, nodes := readAndPairs cecBs 5 cecNG }
              cecNPi ma mb tl = true := by
            cases hg : gateMatch { A := cecNPi, nodes := readAndPairs cecBs 5 cecNG }
                cecNPi ma mb tl
            · simp [hg] at hGmOk
            · rfl
          have hNext : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) := by
            apply BitVec.eq_of_toNat_eq
            rw [link_bv64_add_toNat (by rw [hjN, show (1 : BitVec 64).toNat = 1 from rfl]; omega),
                hjN, link_bv64_ofNat_toNat_lt (by omega)]; rfl
          refine hlt (nShell - (j + 1)) _ m (by omega)
            ⟨rfl, j + 1, by omega, rfl, hNext, fun k hk => ?_⟩
          by_cases hkj : k < j
          · exact hPrev k hkj
          · have : k = j := by omega
            subst this
            rw [link_readAndPairs_getD hjLt]
            dsimp only [gateMap]
            rw [link_readWords_getD hjLt]
            exact ⟨hLaBnd, hLbBnd, hMaNe, hMbNe, hGmTrue⟩

theorem mulCutLinkCheckShellOuts_wp (Γ : Env)
    (hRead : ∀ xs m Q X, readU32Spec xs m Q X → Γ "mul_cut_read_u32" [i64, i64] [i64] xs m Q X)
    (hMap : ∀ xs m Q X, mapShellLitLinkSpec xs m Q X →
      Γ "mul_cut_link_map_shell_lit" [i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkShellOutsSpec xs m Q X →
      Func.wp Γ mulCutLinkCheckShellOutsFn.body xs m Q X := by
  rintro ⟨shellCecBuf, cutBuf, witBuf, offP, offG, side, ⟨⟩⟩ m Q X
    ⟨cecBs, cutBs, witBs, Rcec, Rcut, Rwit, h20, h24, hSide,
     hPiM, hCutM, hOutM, hTgtM, hLaneM, hShM, hSP, hCG,
     hCecL, hCec64, hCutL, hCut64, hWP, hWG, hW64, hmCec, hmCut, hmWit, hQ⟩
  have hMC : mulCutMaxCount = 268435456 := rfl
  let nPi := (word32At cutBs 0).toNat
  let nCut := (word32At cutBs 1).toNat
  let nOut := (word32At cutBs 2).toNat
  let nTgt := (word32At cutBs 3).toNat
  let nLane := (word32At cutBs 4).toNat
  let nShell := (word32At cutBs 5).toNat
  let nShellPi := nPi + nCut
  let offShellOuts := 6 + 2 * nTgt + nOut + 2 * nLane + nCut + nLane + 2 * nShell
  let cecNG := (word32At cecBs 3).toNat
  dsimp only [Func.wp, mulCutLinkCheckShellOutsFn]
  refine linkStepRead hRead hmCut hCut64 (n := 0) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmCut hCut64 (n := 1) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmCut hCut64 (n := 2) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmCut hCut64 (n := 3) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmCut hCut64 (n := 4) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmCut hCut64 (n := 5) rfl (by omega) ?_; t_wp_unfold
  refine linkStepRead hRead hmCec hCec64 (n := 3) rfl (by omega) ?_; t_wp_unfold
  have hSPbv : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut).toNat = nShellPi := by
    rw [link_bv64_add_toNat (by rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32]; omega),
        link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32]
  have hOffSoBv : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut +
      (BitVec.ofNat 64 nLane <<< 1) + BitVec.ofNat 64 nCut + BitVec.ofNat 64 nLane +
      (BitVec.ofNat 64 nShell <<< 1)).toNat = offShellOuts := by
    have ht2 : (BitVec.ofNat 64 nTgt <<< 1).toNat = 2 * nTgt := by
      rw [link_bv64_shl_toNat (by rw [link_bv64_eq_ofNat_u32]; omega),
          link_bv64_eq_ofNat_u32]; omega
    have hl2 : (BitVec.ofNat 64 nLane <<< 1).toNat = 2 * nLane := by
      rw [link_bv64_shl_toNat (by rw [link_bv64_eq_ofNat_u32]; omega),
          link_bv64_eq_ofNat_u32]; omega
    have hs2 : (BitVec.ofNat 64 nShell <<< 1).toNat = 2 * nShell := by
      rw [link_bv64_shl_toNat (by rw [link_bv64_eq_ofNat_u32]; omega),
          link_bv64_eq_ofNat_u32]; omega
    have h0 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1)).toNat = 6 + 2 * nTgt := by
      rw [link_bv64_add_toNat (by rw [ht2, show (6 : BitVec 64).toNat = 6 from rfl]; omega), ht2]
      rfl
    have h1 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut).toNat =
        6 + 2 * nTgt + nOut := by
      rw [link_bv64_add_toNat (by rw [h0, link_bv64_eq_ofNat_u32]; omega), h0,
          link_bv64_eq_ofNat_u32]
    have h2 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut +
        (BitVec.ofNat 64 nLane <<< 1)).toNat = 6 + 2 * nTgt + nOut + 2 * nLane := by
      rw [link_bv64_add_toNat (by rw [h1, hl2]; omega), h1, hl2]
    have h3 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut +
        (BitVec.ofNat 64 nLane <<< 1) + BitVec.ofNat 64 nCut).toNat =
        6 + 2 * nTgt + nOut + 2 * nLane + nCut := by
      rw [link_bv64_add_toNat (by rw [h2, link_bv64_eq_ofNat_u32]; omega), h2,
          link_bv64_eq_ofNat_u32]
    have h4 : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut +
        (BitVec.ofNat 64 nLane <<< 1) + BitVec.ofNat 64 nCut + BitVec.ofNat 64 nLane).toNat =
        6 + 2 * nTgt + nOut + 2 * nLane + nCut + nLane := by
      rw [link_bv64_add_toNat (by rw [h3, link_bv64_eq_ofNat_u32]; omega), h3,
          link_bv64_eq_ofNat_u32]
    rw [link_bv64_add_toNat (by rw [h4, hs2]; omega), h4, hs2]
  have hCecOff : ((5 : BitVec 64) + (BitVec.ofNat 64 cecNG <<< 1)).toNat = 5 + 2 * cecNG := by
    have hcg2 : (BitVec.ofNat 64 cecNG <<< 1).toNat = 2 * cecNG := by
      rw [link_bv64_shl_toNat (by rw [link_bv64_eq_ofNat_u32]; omega),
          link_bv64_eq_ofNat_u32]; omega
    rw [link_bv64_add_toNat (by rw [hcg2, show (5 : BitVec 64).toNat = 5 from rfl]; omega),
        hcg2]; rfl
  have hLim : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut + 1 + BitVec.ofNat 64 nShell).toNat =
      nShellPi + 1 + nShell := by
    have h1 : (BitVec.ofNat 64 nPi + BitVec.ofNat 64 nCut + 1).toNat = nShellPi + 1 := by
      rw [link_bv64_add_toNat (by rw [hSPbv]; simp; omega), hSPbv]; rfl
    rw [link_bv64_add_toNat (by rw [h1, link_bv64_eq_ofNat_u32]; omega), h1,
        link_bv64_eq_ofNat_u32]
  let piToCec := readWords witBs offP.toNat nShellPi
  let gateMap := readWords witBs offG.toNat nShell
  refine wp_loop_group
    (fun rem (oV, ()) mL => m = mL ∧ ∃ o : Nat, o ≤ nOut ∧ rem = nOut - o ∧
      oV = BitVec.ofNat 64 o ∧
      ∀ k < o,
        let sl := (readWords cutBs offShellOuts nOut).getD k 0
        let ms := mapShellToCecLit nShellPi piToCec gateMap sl
        (sl >>> 1).toNat < nShellPi + 1 + nShell ∧ ms ≠ mulCutLinkUnmapped ∧
        ms = word32At cecBs (5 + 2 * cecNG + 2 * k + side.toNat))
    ?_ (fun J hJ => by
      t_wp_unfold
      exact hJ nOut (0#64, ()) m ⟨rfl, 0, Nat.zero_le _, by omega, rfl, fun _ h => by omega⟩)
  rintro J rem ⟨oV, ⟨⟩⟩ mL hlt ⟨rfl, o, hoLe, hrem, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have hoN : (BitVec.ofNat 64 o).toNat = o := link_bv64_ofNat_toNat_lt (by omega)
  refine ⟨fun hDone => ?_, fun hCont => ?_⟩
  · have hGe : nOut ≤ o := by simp [BitVec.ule, hoN] at hDone; exact hDone
    exact hQ 1#64 fun _ k hk => hPrev k (by omega)
  · have hoLt : o < nOut := by simp [BitVec.ule, hoN] at hCont; exact hCont
    have hOi : ((6 : BitVec 64) + (BitVec.ofNat 64 nTgt <<< 1) + BitVec.ofNat 64 nOut +
        (BitVec.ofNat 64 nLane <<< 1) + BitVec.ofNat 64 nCut + BitVec.ofNat 64 nLane +
        (BitVec.ofNat 64 nShell <<< 1) + BitVec.ofNat 64 o).toNat = offShellOuts + o := by
      rw [link_bv64_add_toNat (by rw [hOffSoBv, hoN]; omega), hOffSoBv, hoN]
    refine linkStepRead hRead hmCut hCut64 hOi (by omega) ?_; t_wp_unfold
    let sl := word32At cutBs (offShellOuts + o)
    refine ⟨fun hInB => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
    have hSlBnd : (sl >>> 1).toNat < nShellPi + 1 + nShell := by
      rw [BitVec.ult, link_bv64_lshr_toNat, link_bv64_eq_ofNat_u32, hLim] at hInB
      rw [link_u32_lsr1_toNat]; exact of_decide_eq_true hInB
    let ms := mapShellToCecLit nShellPi piToCec gateMap sl
    refine linkStepCall (fun (r, ()) m1 => m = m1 ∧ r = BitVec.ofNat 64 ms.toNat)
      (hMap _ m _ X ?_) ?_
    · dsimp only [vals, Arg.val, mapShellLitLinkSpec]
      refine ⟨witBs, Rwit, nShell, by rw [link_bv64_eq_ofNat_u32]; exact sl.toNat_lt,
        by rw [hSPbv]; exact hSP, hShM,
        by rw [link_bv64_eq_ofNat_u32, hSPbv]; rw [link_u32_lsr1_toNat] at hSlBnd; exact hSlBnd,
        by rw [hSPbv]; exact hWP, hWG, hW64, hmWit, ⟨rfl, ?_⟩⟩
      rw [hSPbv, link_bv64_eq_ofNat_u32, link_u32_ofNat_eq_self]
    · rintro ⟨rM, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; t_wp_unfold
      refine ⟨fun hMOk => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hMsNe : ms ≠ mulCutLinkUnmapped := link_bv64_ne_unmapped hMOk
      have hCo : ((5 : BitVec 64) + (BitVec.ofNat 64 cecNG <<< 1) +
          (BitVec.ofNat 64 o <<< 1) + side).toNat = 5 + 2 * cecNG + 2 * o + side.toNat := by
        have h1 : ((5 : BitVec 64) + (BitVec.ofNat 64 cecNG <<< 1) +
            (BitVec.ofNat 64 o <<< 1)).toNat = 5 + 2 * cecNG + 2 * o := by
          have ho2 : (BitVec.ofNat 64 o <<< 1).toNat = 2 * o := by
            rw [link_bv64_shl_toNat (by rw [hoN]; omega), hoN]; omega
          rw [link_bv64_add_toNat (by rw [hCecOff, ho2]; omega), hCecOff, ho2]
        rw [link_bv64_add_toNat (by rw [h1]; omega), h1]
      refine linkStepRead hRead hmCec hCec64 hCo (by omega) ?_; t_wp_unfold
      refine ⟨fun hEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
      have hMsEq : ms = word32At cecBs (5 + 2 * cecNG + 2 * o + side.toNat) := by
        have ht := congrArg BitVec.toNat hEq
        rw [link_bv64_eq_ofNat_u32, link_bv64_eq_ofNat_u32] at ht
        exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ht)
      have hNext : BitVec.ofNat 64 o + 1 = BitVec.ofNat 64 (o + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [link_bv64_add_toNat (by rw [hoN]; simp; omega), hoN,
            link_bv64_ofNat_toNat_lt (by omega)]; rfl
      refine hlt (nOut - (o + 1)) _ m (by omega)
        ⟨rfl, o + 1, by omega, rfl, hNext, fun k hk => ?_⟩
      by_cases hko : k < o
      · exact hPrev k hko
      · have : k = o := by omega
        subst this
        rw [link_readWords_getD hoLt]
        exact ⟨hSlBnd, hMsNe, hMsEq⟩

end LeanQbe.T.Examples.Cec.MulCutNative

end
