/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.ElabAigNative.Spec
public import LeanQbe.T.Examples.Cec.ElabAigNative.MiterLinkSpec
public import LeanQbe.T.Examples.Cec.ElabAigNative.Program
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Examples.Cec.NativeWpProofKit
meta import LeanQbe.T.Examples.Cec.NativeWpProofKit
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.FlatLemmas

/-!
# Soundness Proofs for the QBE-IR `ELAG` v1 Checker (`Cec.ElabAigNative.Proofs`)

Proves WP soundness for the `9` base `ELAG` v1 functions of `elabAigMod` (`<= std3`, `0` `sorry`,
`0` warnings): whenever `elab_aig_check_bytes(buf, len)` returns `1#64` on a read-only byte buffer
`bs`, `Spec.checkElabAigWire bs = true` holds.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.ElabAigNative

open LeanQbe.T
open LeanQbe.T.Examples.Cec.NativeWpProofKit

/-! ## 1. Function Contracts & `elabAigEnv` -/

public section

@[expose] def elabAigRd32Spec : Spec [i64, i64] [i64] :=
  fun (buf, idx, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      buf.toNat + bs.length < 2 ^ 64 ∧
      4 * idx.toNat + 4 ≤ bs.length ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      Q (BitVec.ofNat 64 (rdWord bs idx.toNat), ()) m

def elabAigCheckAndSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (buf, baseLits, nAnd, outLit, la, lb, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      buf.toNat + bs.length < 2 ^ 64 ∧
      4 * (offAnds + 2 * nAnd.toNat) ≤ bs.length ∧
      baseLits.toNat + 2 * nAnd.toNat < 2 ^ 64 ∧
      outLit.toNat < 2 ^ 32 ∧ la.toNat < 2 ^ 32 ∧ lb.toNat < 2 ^ 32 ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 →
          checkAndEqWords bs baseLits.toNat nAnd.toNat outLit.toNat la.toNat lb.toNat = true) →
        Q (rc, ()) m

def elabAigCheckAndsSpec : Spec [i64, i64, i64] [i64] :=
  fun (buf, baseLits, nAnd, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      buf.toNat + bs.length < 2 ^ 64 ∧
      4 * (offAnds + 2 * nAnd.toNat) ≤ bs.length ∧
      baseLits.toNat + 2 * nAnd.toNat < 2 ^ 64 ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 → checkAndsSection bs baseLits.toNat nAnd.toNat = true) →
        Q (rc, ()) m

@[expose] def elabAigCheckNetsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (buf, oN, numNets, maxLit, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      buf.toNat + bs.length < 2 ^ 64 ∧
      4 * (oN.toNat + numNets.toNat) ≤ bs.length ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 → checkNetsSection bs oN.toNat numNets.toNat maxLit.toNat = true) →
        Q (rc, ()) m

def elabAigCheckPisSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (buf, oN, oP, numNets, nPi, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      buf.toNat + bs.length < 2 ^ 64 ∧
      4 * (oN.toNat + numNets.toNat) ≤ bs.length ∧
      4 * (oP.toNat + nPi.toNat) ≤ bs.length ∧
      2 * (nPi.toNat + 1) < 2 ^ 64 ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 → checkPisSection bs oN.toNat oP.toNat numNets.toNat nPi.toNat = true) →
        Q (rc, ()) m

def elabAigCheckFlopsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (buf, oN, oF, numNets, nPi, nFlop, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      buf.toNat + bs.length < 2 ^ 64 ∧
      4 * (oN.toNat + numNets.toNat) ≤ bs.length ∧
      4 * (oF.toNat + 3 * nFlop.toNat) ≤ bs.length ∧
      2 * (nPi.toNat + nFlop.toNat + 1) < 2 ^ 64 ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 →
          checkFlopsSection bs oN.toNat oF.toNat numNets.toNat nPi.toNat nFlop.toNat = true) →
        Q (rc, ()) m

def elabAigCheckPosSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (buf, oN, oO, numNets, nPo, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      buf.toNat + bs.length < 2 ^ 64 ∧
      4 * (oN.toNat + numNets.toNat) ≤ bs.length ∧
      4 * (oO.toNat + 2 * nPo.toNat) ≤ bs.length ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 → checkPosSection bs oN.toNat oO.toNat numNets.toNat nPo.toNat = true) →
        Q (rc, ()) m

def elabAigCheckOpsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (buf, baseLits, nAnd, oOp, numNets, nOp, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      buf.toNat + bs.length < 2 ^ 64 ∧
      4 * (offNet nAnd.toNat + numNets.toNat) ≤ bs.length ∧
      4 * (oOp.toNat + 4 * nOp.toNat) ≤ bs.length ∧
      baseLits.toNat + 2 * nAnd.toNat < 2 ^ 64 ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 →
          checkOpsSection bs baseLits.toNat nAnd.toNat (offNet nAnd.toNat)
            oOp.toNat numNets.toNat nOp.toNat = true) →
        Q (rc, ()) m

@[expose] def elabAigCheckBytesSpec : Spec [i64, i64] [i64] :=
  fun (buf, len, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      len.toNat = bs.length ∧
      buf.toNat + bs.length < 2 ^ 64 ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → checkElabAigWire bs = true) →
        Q (rc, ()) m

@[expose] def cec2CheckAndFoldSpec : Spec [i64, i64, i64] [i64] :=
  fun (outLit, la, lb, ()) m Q _ =>
    ∀ rc : BitVec 64,
      (rc ≠ 0#64 →
        (if la.toNat == 0 || lb.toNat == 0 || la.toNat == (lb.toNat ^^^ 1) then outLit.toNat == 0
         else if la.toNat == 1 then outLit.toNat == lb.toNat
         else if lb.toNat == 1 || la.toNat == lb.toNat then outLit.toNat == la.toNat
         else false) = true) →
      Q (rc, ()) m

@[expose] def cec2CheckAndSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (origBuf, origBase, origNGates, outLit, la, lb, ()) m Q _ =>
    ∃ (origBs : List UInt8) (R : Mem 64 → Prop),
      origBuf.toNat + origBs.length < 2 ^ 64 ∧
      4 * (offCec2Gates + 2 * origNGates.toNat) ≤ origBs.length ∧
      (Eq (origBs.At origBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 →
          checkCec2AndEqWords origBs origBase.toNat origNGates.toNat
            outLit.toNat la.toNat lb.toNat = true) →
        Q (rc, ()) m

@[expose] def emapRemapLitSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (mapBuf, nPi, nFlop, oGate, nAnd, lit, ()) m Q _ =>
    ∃ (mapBs : List UInt8) (R : Mem 64 → Prop),
      mapBuf.toNat + mapBs.length < 2 ^ 64 ∧
      4 * (offEmapFlop nPi.toNat + nFlop.toNat) ≤ mapBs.length ∧
      4 * (oGate.toNat + nAnd.toNat) ≤ mapBs.length ∧
      (Eq (mapBs.At mapBuf) ⋆ R) m ∧
      Q (BitVec.ofNat 64
          (remapElabLitWords mapBs nPi.toNat nFlop.toNat oGate.toNat nAnd.toNat lit.toNat), ()) m

@[expose] def emapCheckPisSpec : Spec [i64, i64, i64] [i64] :=
  fun (mapBuf, nPi, maxOrigLit, ()) m Q _ =>
    ∃ (mapBs : List UInt8) (R : Mem 64 → Prop),
      mapBuf.toNat + mapBs.length < 2 ^ 64 ∧
      4 * (offEmapPi + nPi.toNat) ≤ mapBs.length ∧
      (Eq (mapBs.At mapBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 →
          allRange nPi.toNat (fun i =>
            let e := rdWord mapBs (offEmapPi + i)
            e < maxOrigLit.toNat || e == emapDead) = true) →
        Q (rc, ()) m

@[expose] def emapCheckGatesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (elabBuf, origBuf, mapBuf, origBase, origNGates, maxOrigLit, ()) m Q _ =>
    ∃ (elabBs origBs mapBs : List UInt8) (R : Mem 64 → Prop),
      elabBuf.toNat + elabBs.length < 2 ^ 64 ∧
      origBuf.toNat + origBs.length < 2 ^ 64 ∧
      mapBuf.toNat + mapBs.length < 2 ^ 64 ∧
      24 ≤ mapBs.length ∧
      4 * emapTotalWords (rdWord mapBs 2) (rdWord mapBs 3)
        (rdWord mapBs 4) (rdWord mapBs 5) ≤ mapBs.length ∧
      4 * (offAnds + 2 * rdWord mapBs 5) ≤ elabBs.length ∧
      4 * (offCec2Gates + 2 * origNGates.toNat) ≤ origBs.length ∧
      (Eq (elabBs.At elabBuf) ⋆ Eq (origBs.At origBuf) ⋆ Eq (mapBs.At mapBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 →
          checkEmapGatesSection elabBs origBs mapBs
            (rdWord mapBs 2) (rdWord mapBs 3)
            (offEmapGate (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4))
            (rdWord mapBs 5) origBase.toNat origNGates.toNat maxOrigLit.toNat = true) →
        Q (rc, ()) m

@[expose] def emapCheckPosSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (elabBuf, origBuf, mapBuf, offElabPo, offOrigOuts, maxOrigLit, ()) m Q _ =>
    ∃ (elabBs origBs mapBs : List UInt8) (wNPo : Nat) (R : Mem 64 → Prop),
      elabBuf.toNat + elabBs.length < 2 ^ 64 ∧
      origBuf.toNat + origBs.length < 2 ^ 64 ∧
      mapBuf.toNat + mapBs.length < 2 ^ 64 ∧
      24 ≤ mapBs.length ∧
      4 * emapTotalWords (rdWord mapBs 2) (rdWord mapBs 3)
        (rdWord mapBs 4) (rdWord mapBs 5) ≤ mapBs.length ∧
      4 * (offElabPo.toNat + 2 * wNPo) ≤ elabBs.length ∧
      4 * (offOrigOuts.toNat + 2 * rdWord mapBs 4) ≤ origBs.length ∧
      allRange (rdWord mapBs 4)
        (fun j => rdWord mapBs (offEmapPo (rdWord mapBs 2) (rdWord mapBs 3) + j) < wNPo) = true ∧
      (Eq (elabBs.At elabBuf) ⋆ Eq (origBs.At origBuf) ⋆ Eq (mapBs.At mapBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 →
          checkEmapPosSection elabBs origBs mapBs
            (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4) (rdWord mapBs 5)
            offElabPo.toNat offOrigOuts.toNat maxOrigLit.toNat = true) →
        Q (rc, ()) m

@[expose] def emapCheckNextsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (elabBuf, origBuf, mapBuf, offElabFlop, offOrigLatchOuts, maxOrigLit, ()) m Q _ =>
    ∃ (elabBs origBs mapBs : List UInt8) (R : Mem 64 → Prop),
      elabBuf.toNat + elabBs.length < 2 ^ 64 ∧
      origBuf.toNat + origBs.length < 2 ^ 64 ∧
      mapBuf.toNat + mapBs.length < 2 ^ 64 ∧
      24 ≤ mapBs.length ∧
      4 * emapTotalWords (rdWord mapBs 2) (rdWord mapBs 3)
        (rdWord mapBs 4) (rdWord mapBs 5) ≤ mapBs.length ∧
      4 * (offElabFlop.toNat + 3 * rdWord mapBs 3) ≤ elabBs.length ∧
      4 * (offOrigLatchOuts.toNat + 2 * rdWord mapBs 3) ≤ origBs.length ∧
      (Eq (elabBs.At elabBuf) ⋆ Eq (origBs.At origBuf) ⋆ Eq (mapBs.At mapBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc ≠ 0#64 →
          checkEmapNextsSection elabBs origBs mapBs
            (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4) (rdWord mapBs 5)
            offElabFlop.toNat offOrigLatchOuts.toNat maxOrigLit.toNat = true) →
        Q (rc, ()) m

@[expose] def elabToMiterCheckSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (elabBuf, elabLen, origBuf, origLen, mapBuf, mapLen, ()) m Q _ =>
    ∃ (elabBs origBs mapBs : List UInt8) (R : Mem 64 → Prop),
      elabLen.toNat = elabBs.length ∧
      origLen.toNat = origBs.length ∧
      mapLen.toNat = mapBs.length ∧
      elabBuf.toNat + elabBs.length < 2 ^ 64 ∧
      origBuf.toNat + origBs.length < 2 ^ 64 ∧
      mapBuf.toNat + mapBs.length < 2 ^ 64 ∧
      (Eq (elabBs.At elabBuf) ⋆ Eq (origBs.At origBuf) ⋆ Eq (mapBs.At mapBuf) ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 → checkElabToMiterWire elabBs origBs mapBs = true) →
        Q (rc, ()) m

/-- Contract environment for all `17` functions of `elabAigMod` (unexposed to avoid leaking an
18-arm string matcher into `Proofs.olean`). -/
def elabAigEnv : Env
  | "elab_aig_rd32", [.bits 64, .bits 64], [.bits 64] => elabAigRd32Spec
  | "elab_aig_check_and", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => elabAigCheckAndSpec
  | "elab_aig_check_ands", [.bits 64, .bits 64, .bits 64], [.bits 64] => elabAigCheckAndsSpec
  | "elab_aig_check_nets", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      elabAigCheckNetsSpec
  | "elab_aig_check_pis", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      elabAigCheckPisSpec
  | "elab_aig_check_flops", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => elabAigCheckFlopsSpec
  | "elab_aig_check_pos", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      elabAigCheckPosSpec
  | "elab_aig_check_ops", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => elabAigCheckOpsSpec
  | "elab_aig_check_bytes", [.bits 64, .bits 64], [.bits 64] => elabAigCheckBytesSpec
  | "cec2_check_and_fold", [.bits 64, .bits 64, .bits 64], [.bits 64] => cec2CheckAndFoldSpec
  | "cec2_check_and", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => cec2CheckAndSpec
  | "emap_remap_lit", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => emapRemapLitSpec
  | "emap_check_pis", [.bits 64, .bits 64, .bits 64], [.bits 64] => emapCheckPisSpec
  | "emap_check_gates", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => emapCheckGatesSpec
  | "emap_check_pos", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => emapCheckPosSpec
  | "emap_check_nexts", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => emapCheckNextsSpec
  | "elab_to_miter_check", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => elabToMiterCheckSpec
  | _, _, _ => fun _ _ _ _ => False

theorem elabAigEnv_rd32 :
    elabAigEnv "elab_aig_rd32" [i64, i64] [i64] = elabAigRd32Spec := by
  unfold elabAigEnv; rfl

theorem elabAigEnv_checkNets :
    elabAigEnv "elab_aig_check_nets" [i64, i64, i64, i64] [i64] = elabAigCheckNetsSpec := by
  unfold elabAigEnv; rfl

theorem elabAigEnv_checkBytes :
    elabAigEnv "elab_aig_check_bytes" [i64, i64] [i64] = elabAigCheckBytesSpec := by
  unfold elabAigEnv; rfl

theorem elabAigEnv_fold :
    elabAigEnv "cec2_check_and_fold" [i64, i64, i64] [i64] = cec2CheckAndFoldSpec := by
  unfold elabAigEnv; rfl

theorem elabAigEnv_cec2And :
    elabAigEnv "cec2_check_and" [i64, i64, i64, i64, i64, i64] [i64] = cec2CheckAndSpec := by
  unfold elabAigEnv; rfl

theorem elabAigEnv_remap :
    elabAigEnv "emap_remap_lit" [i64, i64, i64, i64, i64, i64] [i64] = emapRemapLitSpec := by
  unfold elabAigEnv; rfl

theorem elabAigEnv_emapPis :
    elabAigEnv "emap_check_pis" [i64, i64, i64] [i64] = emapCheckPisSpec := by
  unfold elabAigEnv; rfl

theorem elabAigEnv_emapGates :
    elabAigEnv "emap_check_gates" [i64, i64, i64, i64, i64, i64] [i64] = emapCheckGatesSpec := by
  unfold elabAigEnv; rfl

theorem elabAigEnv_emapPos :
    elabAigEnv "emap_check_pos" [i64, i64, i64, i64, i64, i64] [i64] = emapCheckPosSpec := by
  unfold elabAigEnv; rfl

theorem elabAigEnv_emapNexts :
    elabAigEnv "emap_check_nexts" [i64, i64, i64, i64, i64, i64] [i64] = emapCheckNextsSpec := by
  unfold elabAigEnv; rfl

theorem elabAigEnv_toMiter :
    elabAigEnv "elab_to_miter_check" [i64, i64, i64, i64, i64, i64] [i64] =
      elabToMiterCheckSpec := by
  unfold elabAigEnv; rfl

/-! ## 2. Shared `rdWord`, `Rd32Bound`, & `ELAG` Header-Offset Helpers -/

theorem rdWord_lt_pow32 (bs : List UInt8) (idx : Nat) :
    rdWord bs idx < 2 ^ 32 :=
  (rd32At bs (4 * idx)).toNat_lt

theorem bv64_ofNat_rdWord_toNat (bs : List UInt8) (idx : Nat) :
    (BitVec.ofNat 64 (rdWord bs idx)).toNat = rdWord bs idx :=
  bv64_word_toNat (rdWord_lt_pow32 bs idx)

theorem ult_true_iff {a b : BitVec 64} : (a.ult b = true) ↔ a.toNat < b.toNat :=
  bv64_ult_true_iff
theorem ult_false_iff {a b : BitVec 64} : (a.ult b = false) ↔ b.toNat ≤ a.toNat :=
  bv64_ult_false_iff
theorem ule_true_iff {a b : BitVec 64} : (a.ule b = true) ↔ a.toNat ≤ b.toNat :=
  bv64_ule_true_iff
theorem ule_false_iff {a b : BitVec 64} : (a.ule b = false) ↔ b.toNat < a.toNat :=
  bv64_ule_false_iff

theorem wp_call_elab {f : Sym} {as rs : List Ty} {Q : Post [i64]} {X : XPost}
    {args : Tup (Arg Val) as} {k : Tup Val rs → Expr Val Cont [i64]} {m : Mem 64}
    (h : elabAigEnv f as rs (vals args) m (fun r m' => wp elabAigEnv Q X (k r) m') X) :
    wp elabAigEnv Q X (.call f args k) m :=
  wp_call_env h

/-- Build a unified `Rd32Bound` cursor for any `elabAigRd32Spec`-compatible `rd32` function. -/
theorem rd32Bound_of_spec {env : Env} {fn : Sym} {buf : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hspec : env fn [i64, i64] [i64] = elabAigRd32Spec)
    (hnw : buf.toNat + bs.length < 2 ^ 64)
    (hm : (Eq (bs.At buf) ⋆ R) m) :
    Rd32Bound env fn rdWord buf bs m :=
  ⟨fun {idx n} hIdx hBnd {_ Q X k} hk => by
    refine ⟨fun r m' => wp env Q X (k r) m', X, ?_, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
    rw [hspec]; exact ⟨bs, R, hnw, hIdx ▸ hBnd, hm, by dsimp [vals]; rwa [hIdx]⟩⟩

theorem rd32Bound_elab {buf : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hnw : buf.toNat + bs.length < 2 ^ 64) (hm : (Eq (bs.At buf) ⋆ R) m) :
    Rd32Bound elabAigEnv "elab_aig_rd32" rdWord buf bs m :=
  rd32Bound_of_spec elabAigEnv_rd32 hnw hm

theorem loadVal_rd32At {buf idx : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hNoWrap : buf.toNat + bs.length < 2 ^ 64)
    (hIn : 4 * idx.toNat + 4 ≤ bs.length)
    (hm : (Eq (bs.At buf) ⋆ R) m) :
    loadVal m (.bits 32) (buf + (idx <<< 2#64)) = some (rd32At bs (4 * idx.toNat)).toBitVec := by
  rw [bv64_shl2_bv_eq (by omega), loadVal_u32_getD_at hIn (by omega) hm]
  congr 1; exact (u32LE_toBitVec_eq _ _ _ _).symm

/-- Shared `ELAG` v1 header offset & bound evaluation (reused across `elab_aig_check_bytes`,
`elab_to_miter_check`, and `verilog_span_check`). -/
theorem elabHeaderOffsets_eq (bs : List UInt8) :
    let numNets := BitVec.ofNat 64 (rdWord bs 2)
    let nPi     := BitVec.ofNat 64 (rdWord bs 3)
    let nFlop   := BitVec.ofNat 64 (rdWord bs 4)
    let nPo     := BitVec.ofNat 64 (rdWord bs 5)
    let nAnd    := BitVec.ofNat 64 (rdWord bs 6)
    let nOp     := BitVec.ofNat 64 (rdWord bs 7)
    let oN      := (nAnd <<< (1 : Nat)) + 8
    let oP      := oN + numNets
    let oF      := oP + nPi
    let oO      := oF + nFlop * 3
    let oOp     := oO + (nPo <<< (1 : Nat))
    let totW    := oOp + (nOp <<< (2 : Nat))
    (nPi + nFlop + 1 + nAnd).toNat = rdWord bs 3 + rdWord bs 4 + 1 + rdWord bs 6 ∧
    ((nPi + nFlop + 1) <<< (1 : Nat)).toNat = 2 * (rdWord bs 3 + rdWord bs 4 + 1) ∧
    (((nPi + nFlop + 1) <<< (1 : Nat)) + (nAnd <<< (1 : Nat))).toNat =
      2 * (rdWord bs 3 + rdWord bs 4 + 1) + 2 * rdWord bs 6 ∧
    oN.toNat = offNet (rdWord bs 6) ∧
    oP.toNat = offPi (rdWord bs 6) (rdWord bs 2) ∧
    oF.toNat = offFlop (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) ∧
    oO.toNat = offPo (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) ∧
    oOp.toNat = offOp (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) (rdWord bs 5) ∧
    (totW <<< (2 : Nat)).toNat = 4 * elabAigTotalWords (rdWord bs 2) (rdWord bs 3)
      (rdWord bs 4) (rdWord bs 5) (rdWord bs 6) (rdWord bs 7) := by
  have h2 := rdWord_lt_pow32 bs 2; have h3 := rdWord_lt_pow32 bs 3
  have h4 := rdWord_lt_pow32 bs 4; have h5 := rdWord_lt_pow32 bs 5
  have h6 := rdWord_lt_pow32 bs 6; have h7 := rdWord_lt_pow32 bs 7
  have t2 := bv64_ofNat_rdWord_toNat bs 2; have t3 := bv64_ofNat_rdWord_toNat bs 3
  have t4 := bv64_ofNat_rdWord_toNat bs 4; have t5 := bv64_ofNat_rdWord_toNat bs 5
  have t6 := bv64_ofNat_rdWord_toNat bs 6; have t7 := bv64_ofNat_rdWord_toNat bs 7
  dsimp only
  have hv0 : (BitVec.ofNat 64 (rdWord bs 3) + BitVec.ofNat 64 (rdWord bs 4)).toNat =
      rdWord bs 3 + rdWord bs 4 := by rw [bv64_add_toNat _ _ (by omega), t3, t4]
  have hv1 : (BitVec.ofNat 64 (rdWord bs 3) + BitVec.ofNat 64 (rdWord bs 4) + 1).toNat =
      rdWord bs 3 + rdWord bs 4 + 1 := by rw [bv64_add1 _ (by omega), hv0]
  have hvTot : (BitVec.ofNat 64 (rdWord bs 3) + BitVec.ofNat 64 (rdWord bs 4) + 1 +
      BitVec.ofNat 64 (rdWord bs 6)).toNat = rdWord bs 3 + rdWord bs 4 + 1 + rdWord bs 6 := by
    rw [bv64_add_toNat _ _ (by omega), hv1, t6]
  have hBase : ((BitVec.ofNat 64 (rdWord bs 3) + BitVec.ofNat 64 (rdWord bs 4) + 1) <<<
      (1 : Nat)).toNat = 2 * (rdWord bs 3 + rdWord bs 4 + 1) := by
    rw [bv64_shl1 _ (by omega), hv1]
  have hAnd2 : (BitVec.ofNat 64 (rdWord bs 6) <<< (1 : Nat)).toNat = 2 * rdWord bs 6 := by
    rw [bv64_shl1 _ (by omega), t6]
  have hMax : (((BitVec.ofNat 64 (rdWord bs 3) + BitVec.ofNat 64 (rdWord bs 4) + 1) <<<
      (1 : Nat)) + (BitVec.ofNat 64 (rdWord bs 6) <<< (1 : Nat))).toNat =
      2 * (rdWord bs 3 + rdWord bs 4 + 1) + 2 * rdWord bs 6 := by
    rw [bv64_add_toNat _ _ (by omega), hBase, hAnd2]
  have hON : ((BitVec.ofNat 64 (rdWord bs 6) <<< (1 : Nat)) + 8).toNat =
      offNet (rdWord bs 6) := by
    rw [bv64_add8 _ (by omega), hAnd2]; unfold offNet; omega
  have hOP : (((BitVec.ofNat 64 (rdWord bs 6) <<< (1 : Nat)) + 8) +
      BitVec.ofNat 64 (rdWord bs 2)).toNat = offPi (rdWord bs 6) (rdWord bs 2) := by
    rw [bv64_add_toNat _ _ (by unfold offNet at hON; omega), hON, t2]; rfl
  have hOF : ((((BitVec.ofNat 64 (rdWord bs 6) <<< (1 : Nat)) + 8) +
      BitVec.ofNat 64 (rdWord bs 2)) + BitVec.ofNat 64 (rdWord bs 3)).toNat =
      offFlop (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) := by
    rw [bv64_add_toNat _ _ (by unfold offPi offNet at hOP; omega), hOP, t3]; rfl
  have hFl3 : (BitVec.ofNat 64 (rdWord bs 4) * 3).toNat = 3 * rdWord bs 4 := by
    rw [bv64_mul3 _ (by omega), t4]
  have hOO : (((((BitVec.ofNat 64 (rdWord bs 6) <<< (1 : Nat)) + 8) +
      BitVec.ofNat 64 (rdWord bs 2)) + BitVec.ofNat 64 (rdWord bs 3)) +
      BitVec.ofNat 64 (rdWord bs 4) * 3).toNat =
      offPo (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) := by
    rw [bv64_add_toNat _ _ (by unfold offFlop offPi offNet at hOF; omega), hOF, hFl3]; rfl
  have hPo2 : (BitVec.ofNat 64 (rdWord bs 5) <<< (1 : Nat)).toNat = 2 * rdWord bs 5 := by
    rw [bv64_shl1 _ (by omega), t5]
  have hOOp : ((((((BitVec.ofNat 64 (rdWord bs 6) <<< (1 : Nat)) + 8) +
      BitVec.ofNat 64 (rdWord bs 2)) + BitVec.ofNat 64 (rdWord bs 3)) +
      BitVec.ofNat 64 (rdWord bs 4) * 3) +
      (BitVec.ofNat 64 (rdWord bs 5) <<< (1 : Nat))).toNat =
      offOp (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) (rdWord bs 5) := by
    rw [bv64_add_toNat _ _ (by unfold offPo offFlop offPi offNet at hOO; omega), hOO, hPo2]; rfl
  have hOp4 : (BitVec.ofNat 64 (rdWord bs 7) <<< (2 : Nat)).toNat = 4 * rdWord bs 7 := by
    rw [bv64_shl2 _ (by omega), t7]
  have hTW : (((((((BitVec.ofNat 64 (rdWord bs 6) <<< (1 : Nat)) + 8) +
      BitVec.ofNat 64 (rdWord bs 2)) + BitVec.ofNat 64 (rdWord bs 3)) +
      BitVec.ofNat 64 (rdWord bs 4) * 3) +
      (BitVec.ofNat 64 (rdWord bs 5) <<< (1 : Nat))) +
      (BitVec.ofNat 64 (rdWord bs 7) <<< (2 : Nat))).toNat =
      elabAigTotalWords (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) (rdWord bs 5)
        (rdWord bs 6) (rdWord bs 7) := by
    rw [bv64_add_toNat _ _ (by unfold offOp offPo offFlop offPi offNet at hOOp; omega),
        hOOp, hOp4]
    unfold elabAigTotalWords offOp offPo offFlop offPi offNet; omega
  have hTB : ((((((((BitVec.ofNat 64 (rdWord bs 6) <<< (1 : Nat)) + 8) +
      BitVec.ofNat 64 (rdWord bs 2)) + BitVec.ofNat 64 (rdWord bs 3)) +
      BitVec.ofNat 64 (rdWord bs 4) * 3) +
      (BitVec.ofNat 64 (rdWord bs 5) <<< (1 : Nat))) +
      (BitVec.ofNat 64 (rdWord bs 7) <<< (2 : Nat))) <<< (2 : Nat)).toNat =
      4 * elabAigTotalWords (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) (rdWord bs 5)
        (rdWord bs 6) (rdWord bs 7) := by
    rw [bv64_shl2 _ (by unfold elabAigTotalWords at hTW; omega), hTW]
  exact ⟨hvTot, hBase, hMax, hON, hOP, hOF, hOO, hOOp, hTB⟩

end

/-! ## 3. Well-Formedness & Per-Function WP Proofs (`<= std3`) -/

private theorem elabAigRd32_wf : Fn.Wf elabAigRd32Fn := by t_wf_reify
private theorem elabAigCheckAnd_wf : Fn.Wf elabAigCheckAndFn := by t_wf_reify
private theorem elabAigCheckAnds_wf : Fn.Wf elabAigCheckAndsFn := by t_wf_reify
private theorem elabAigCheckNets_wf : Fn.Wf elabAigCheckNetsFn := by t_wf_reify
private theorem elabAigCheckPis_wf : Fn.Wf elabAigCheckPisFn := by t_wf_reify
private theorem elabAigCheckFlops_wf : Fn.Wf elabAigCheckFlopsFn := by t_wf_reify
private theorem elabAigCheckPos_wf : Fn.Wf elabAigCheckPosFn := by t_wf_reify
private theorem elabAigCheckOps_wf : Fn.Wf elabAigCheckOpsFn := by t_wf_reify
private theorem elabAigCheckBytes_wf : Fn.Wf elabAigCheckBytesFn := by t_wf_reify

private theorem elabAigRd32_wp (Γ : Env) (buf idx : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : elabAigRd32Spec (buf, idx, ()) m Q X) :
    Func.wp Γ elabAigRd32Fn.body (buf, idx, ()) m Q X := by
  obtain ⟨bs, R, hnw, hin, hm, hQ⟩ := h
  dsimp only [Func.wp, elabAigRd32Fn]; qbe_dsimp
  refine wp_load_val (loadVal_rd32At hnw hin hm) ?_; qbe_dsimp
  simpa [extuw_toBitVec, rdWord] using hQ

private theorem elabAigCheckAnd_wp (buf baseLits nAnd outLit la lb : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : elabAigCheckAndSpec (buf, baseLits, nAnd, outLit, la, lb, ()) m Q X) :
    Func.wp elabAigEnv elabAigCheckAndFn.body (buf, baseLits, nAnd, outLit, la, lb, ()) m Q X := by
  obtain ⟨bs, R, hnw, hAndLen, hBaseBd, _, _, _, hm, hQ⟩ := h
  have hRd := rd32Bound_elab hnw hm
  dsimp only [Func.wp, elabAigCheckAndFn]; qbe_dsimp
  refine ⟨fun hla0 => hQ _ fun hrc => ?_, fun hla0 => ?_⟩
  · have h0 : la.toNat = 0 := congrArg BitVec.toNat (of_decide_eq_true hla0)
    have ho : outLit.toNat = 0 := congrArg BitVec.toNat (of_decide_eq_true (sel_ne0 hrc))
    simp [checkAndEqWords, h0, ho]
  refine ⟨fun hlb0 => hQ _ fun hrc => ?_, fun hlb0 => ?_⟩
  · have h0 : lb.toNat = 0 := congrArg BitVec.toNat (of_decide_eq_true hlb0)
    have ho : outLit.toNat = 0 := congrArg BitVec.toNat (of_decide_eq_true (sel_ne0 hrc))
    simp [checkAndEqWords, h0, ho]
  refine ⟨fun hcomp => hQ _ fun hrc => ?_, fun hcomp => ?_⟩
  · have hc : la.toNat = lb.toNat ^^^ 1 := by
      have := congrArg BitVec.toNat (of_decide_eq_true hcomp); rwa [bv64_xor_toNat] at this
    have ho : outLit.toNat = 0 := congrArg BitVec.toNat (of_decide_eq_true (sel_ne0 hrc))
    simp [checkAndEqWords, hc, ho]
  have hNotZero : (la.toNat == 0 || lb.toNat == 0 || la.toNat == (lb.toNat ^^^ 1)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨fun h => of_decide_eq_false hla0 (BitVec.eq_of_toNat_eq h),
            fun h => of_decide_eq_false hlb0 (BitVec.eq_of_toNat_eq h)⟩,
           fun h => of_decide_eq_false hcomp
             (BitVec.eq_of_toNat_eq (by rw [bv64_xor_toNat]; exact h))⟩
  refine ⟨fun hla1 => hQ _ fun hrc => ?_, fun hla1 => ?_⟩
  · have h1 : la.toNat = 1 := congrArg BitVec.toNat (of_decide_eq_true hla1)
    have ho : outLit.toNat = lb.toNat := congrArg BitVec.toNat (of_decide_eq_true (sel_ne0 hrc))
    unfold checkAndEqWords; rw [hNotZero]; simp [h1, ho]
  have hNotLa1 : (la.toNat == 1) = false :=
    beq_eq_false_iff_ne.mpr fun h => of_decide_eq_false hla1 (BitVec.eq_of_toNat_eq h)
  refine ⟨fun hlb1 => hQ _ fun hrc => ?_, fun hlb1 => ?_⟩
  · have h1 : lb.toNat = 1 := congrArg BitVec.toNat (of_decide_eq_true hlb1)
    have ho : outLit.toNat = la.toNat := congrArg BitVec.toNat (of_decide_eq_true (sel_ne0 hrc))
    unfold checkAndEqWords; rw [hNotZero, hNotLa1]; simp [h1, ho]
  refine ⟨fun hsame => hQ _ fun hrc => ?_, fun hsame => ?_⟩
  · have hs : la.toNat = lb.toNat := congrArg BitVec.toNat (of_decide_eq_true hsame)
    have ho : outLit.toNat = la.toNat := congrArg BitVec.toNat (of_decide_eq_true (sel_ne0 hrc))
    unfold checkAndEqWords; rw [hNotZero, hNotLa1]; simp [hs, ho]
  have hNotLb1 : (lb.toNat == 1 || la.toNat == lb.toNat) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨fun h => of_decide_eq_false hlb1 (BitVec.eq_of_toNat_eq h),
           fun h => of_decide_eq_false hsame (BitVec.eq_of_toNat_eq h)⟩
  refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hGeBase => ?_⟩
  have hGeB : baseLits.toNat ≤ outLit.toNat := ult_false_iff.mp hGeBase
  refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hEven => ?_⟩
  have hEvenNat : (outLit.toNat &&& 1) = 0 := by
    have := congrArg BitVec.toNat (eq_of_ne_false hEven)
    simpa [BitVec.toNat_and] using this
  have hGIdx : ((outLit - baseLits) >>> (1 : Nat)).toNat =
      (outLit.toNat - baseLits.toNat) >>> 1 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le hGeB]
  refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hInAnd => ?_⟩
  have hGIdxLt : (outLit.toNat - baseLits.toNat) >>> 1 < nAnd.toNat := by
    have hlt := ule_false_iff.mp hInAnd; rwa [← hGIdx]
  have hBnd : 4 * (offAnds + 2 * ((outLit.toNat - baseLits.toNat) >>> 1) + 2) ≤ bs.length ∧
      bs.length ≤ 2 ^ 64 := by unfold offAnds at hAndLen ⊢; omega
  have hI0 : ((((outLit - baseLits) >>> (1 : Nat)) <<< (1 : Nat)) + 8).toNat =
      offAnds + 2 * ((outLit.toNat - baseLits.toNat) >>> 1) := by
    have hSh : (((outLit - baseLits) >>> (1 : Nat)) <<< (1 : Nat)).toNat =
        2 * ((outLit.toNat - baseLits.toNat) >>> 1) := by
      rw [bv64_shl1 _ (by rw [hGIdx]; omega), hGIdx]
    rw [bv64_add8 _ (by rw [hSh]; omega), hSh]; unfold offAnds; omega
  refine hRd.pair hBnd.2 hI0 hBnd.1 ?_; qbe_dsimp
  have hChkTail : ∀ (g0 g1 : Nat),
      g0 = rdWord bs (offAnds + 2 * ((outLit.toNat - baseLits.toNat) >>> 1)) →
      g1 = rdWord bs (offAnds + 2 * ((outLit.toNat - baseLits.toNat) >>> 1) + 1) →
      ((g0 == la.toNat && g1 == lb.toNat) || (g0 == lb.toNat && g1 == la.toNat)) = true →
      checkAndEqWords bs baseLits.toNat nAnd.toNat outLit.toNat la.toNat lb.toNat = true := by
    intro g0 g1 hg0 hg1 hM
    unfold checkAndEqWords; rw [hNotZero, hNotLa1, hNotLb1]
    have hNL : (decide (outLit.toNat < baseLits.toNat) || (outLit.toNat &&& 1) != 0) = false := by
      simp [Nat.not_lt.mpr hGeB, hEvenNat]
    simp only [Bool.false_eq_true, ↓reduceIte, hNL, Nat.not_le.mpr hGIdxLt, ← hg0, ← hg1]
    exact hM
  refine ⟨fun hm00 => ⟨fun hm01 => hQ 1#64 fun _ => ?_, fun _ =>
      ⟨fun hm10a => hQ _ fun hrc => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩⟩,
    fun _ => ⟨fun hm10 => hQ _ fun hrc => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩⟩
  · have h0 := congrArg BitVec.toNat (of_decide_eq_true hm00)
    have h1 := congrArg BitVec.toNat (of_decide_eq_true hm01)
    rw [bv64_ofNat_rdWord_toNat] at h0 h1
    exact hChkTail _ _ rfl rfl (by simp [h0, h1])
  · have h0 := congrArg BitVec.toNat (of_decide_eq_true hm10a)
    have h1 := congrArg BitVec.toNat (of_decide_eq_true (sel_ne0 hrc))
    rw [bv64_ofNat_rdWord_toNat] at h0 h1
    exact hChkTail _ _ rfl rfl (by simp [h0, h1])
  · have h0 := congrArg BitVec.toNat (of_decide_eq_true hm10)
    have h1 := congrArg BitVec.toNat (of_decide_eq_true (sel_ne0 hrc))
    rw [bv64_ofNat_rdWord_toNat] at h0 h1
    exact hChkTail _ _ rfl rfl (by simp [h0, h1])

private theorem elabAigCheckAnds_wp (buf baseLits nAnd : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : elabAigCheckAndsSpec (buf, baseLits, nAnd, ()) m Q X) :
    Func.wp elabAigEnv elabAigCheckAndsFn.body (buf, baseLits, nAnd, ()) m Q X := by
  obtain ⟨bs, R, hnw, hAndLen, hBaseBd, hm, hQ⟩ := h
  have hRd := rd32Bound_elab hnw hm
  let P := fun k =>
    decide (rdWord bs (offAnds + 2 * k) < baseLits.toNat + 2 * k) &&
    decide (rdWord bs (offAnds + 2 * k + 1) < baseLits.toNat + 2 * k)
  dsimp only [Func.wp, elabAigCheckAndsFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nAnd.toNat ∧
      rem = nAnd.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by qbe_dsimp; exact hJ nAnd.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨k, ⟨⟩⟩ m' hlt ⟨hm', hkLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hkEq : k.toNat = nAnd.toNat := Nat.le_antisymm hkLe (ule_true_iff.mp hDone)
    rwa [hkEq] at hPref
  · have hkLt : k.toNat < nAnd.toNat := ule_false_iff.mp hMore
    have hKB : 4 * (offAnds + 2 * k.toNat + 2) ≤ bs.length ∧ k.toNat + 1 < 2 ^ 64 ∧
        nAnd.toNat - (k.toNat + 1) < nAnd.toNat - k.toNat := by
      clear hPref hlt hQ; unfold offAnds at hAndLen ⊢; omega
    have hK2 : (k <<< (1 : Nat)).toNat = 2 * k.toNat := bv64_shl1 k (by omega)
    have hLhs : (baseLits + (k <<< (1 : Nat))).toNat = baseLits.toNat + 2 * k.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hK2]; omega), hK2]
    have hI0 : ((k <<< (1 : Nat)) + 8).toNat = offAnds + 2 * k.toNat := by
      rw [bv64_add8 _ (by rw [hK2]; omega), hK2]; unfold offAnds; omega
    have hI1 : (((k <<< (1 : Nat)) + 8) + 1).toNat = offAnds + 2 * k.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hI0]; omega), hI0]
    refine hRd.step (idx := .var _) hI0 (by omega) ?_; qbe_dsimp
    refine ⟨fun hOkA => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hA : rdWord bs (offAnds + 2 * k.toNat) < baseLits.toNat + 2 * k.toNat := by
      have := ult_true_iff.mp hOkA; rwa [bv64_ofNat_rdWord_toNat, hLhs] at this
    refine hRd.step (idx := .var _) hI1 (by omega) ?_; qbe_dsimp
    refine ⟨fun hOkB => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hB : rdWord bs (offAnds + 2 * k.toNat + 1) < baseLits.toNat + 2 * k.toNat := by
      have := ult_true_iff.mp hOkB; rwa [bv64_ofNat_rdWord_toNat, hLhs] at this
    have hK1 : (k + 1).toNat = k.toNat + 1 := bv64_add1 _ hKB.2.1
    refine hlt (nAnd.toNat - (k.toNat + 1)) (k + 1, ()) m hKB.2.2
      ⟨rfl, by dsimp only; rw [hK1]; exact hkLt, by dsimp only; rw [hK1], ?_⟩
    dsimp only; rw [hK1, allRange, hPref, Bool.true_and]; simp [P, hA, hB]

private theorem elabAigCheckNets_wp (buf oN numNets maxLit : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : elabAigCheckNetsSpec (buf, oN, numNets, maxLit, ()) m Q X) :
    Func.wp elabAigEnv elabAigCheckNetsFn.body (buf, oN, numNets, maxLit, ()) m Q X := by
  obtain ⟨bs, R, hnw, hNetLen, hm, hQ⟩ := h
  have hRd := rd32Bound_elab hnw hm
  let P := fun id => decide (rdWord bs (oN.toNat + id) < maxLit.toNat)
  dsimp only [Func.wp, elabAigCheckNetsFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ numNets.toNat ∧
      rem = numNets.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      qbe_dsimp; exact hJ numNets.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨id, ⟨⟩⟩ m' hlt ⟨hm', hidLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hidEq : id.toNat = numNets.toNat := Nat.le_antisymm hidLe (ule_true_iff.mp hDone)
    rwa [hidEq] at hPref
  · have hidLt : id.toNat < numNets.toNat := ule_false_iff.mp hMore
    have hB : 4 * (oN.toNat + id.toNat) + 4 ≤ bs.length ∧ id.toNat + 1 < 2 ^ 64 ∧
        numNets.toNat - (id.toNat + 1) < numNets.toNat - id.toNat := by
      clear hPref hlt hQ; omega
    have hIdx : (oN + id).toNat = oN.toNat + id.toNat := bv64_add_toNat _ _ (by omega)
    refine hRd.step (idx := .var _) hIdx hB.1 ?_; qbe_dsimp
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hLt : rdWord bs (oN.toNat + id.toNat) < maxLit.toNat := by
      have := ult_true_iff.mp hOk; rwa [bv64_ofNat_rdWord_toNat] at this
    have hId1 : (id + 1).toNat = id.toNat + 1 := bv64_add1 _ hB.2.1
    refine hlt (numNets.toNat - (id.toNat + 1)) (id + 1, ()) m hB.2.2
      ⟨rfl, by dsimp only; rw [hId1]; exact hidLt, by dsimp only; rw [hId1], ?_⟩
    dsimp only; rw [hId1, allRange, hPref, Bool.true_and]; simp [P, hLt]

private theorem elabAigCheckPis_wp (buf oN oP numNets nPi : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : elabAigCheckPisSpec (buf, oN, oP, numNets, nPi, ()) m Q X) :
    Func.wp elabAigEnv elabAigCheckPisFn.body (buf, oN, oP, numNets, nPi, ()) m Q X := by
  obtain ⟨bs, R, hnw, hNetLen, hPiLen, hPiBd, hm, hQ⟩ := h
  have hRd := rd32Bound_elab hnw hm
  let P := fun i =>
    decide (rdWord bs (oP.toNat + i) < numNets.toNat) &&
    (rdWord bs (oN.toNat + rdWord bs (oP.toNat + i)) == 2 * (i + 1))
  dsimp only [Func.wp, elabAigCheckPisFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nPi.toNat ∧
      rem = nPi.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by qbe_dsimp; exact hJ nPi.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨i, ⟨⟩⟩ m' hlt ⟨hm', hiLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hiEq : i.toNat = nPi.toNat := Nat.le_antisymm hiLe (ule_true_iff.mp hDone)
    rwa [hiEq] at hPref
  · have hiLt : i.toNat < nPi.toNat := ule_false_iff.mp hMore
    have hB : 4 * (oP.toNat + i.toNat) + 4 ≤ bs.length ∧ i.toNat + 1 < 2 ^ 64 ∧
        nPi.toNat - (i.toNat + 1) < nPi.toNat - i.toNat := by
      clear hPref hlt hQ; omega
    have hPIdx : (oP + i).toNat = oP.toNat + i.toNat := bv64_add_toNat _ _ (by omega)
    refine hRd.step (idx := .var _) hPIdx hB.1 ?_; qbe_dsimp
    refine ⟨fun hInB => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hPidLt : rdWord bs (oP.toNat + i.toNat) < numNets.toNat := by
      have := ult_true_iff.mp hInB; rwa [bv64_ofNat_rdWord_toNat] at this
    have hNIdx : (oN + BitVec.ofNat 64 (rdWord bs (oP.toNat + i.toNat))).toNat =
        oN.toNat + rdWord bs (oP.toNat + i.toNat) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
    refine hRd.step (idx := .var _) hNIdx (by omega) ?_; qbe_dsimp
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hI1 : (i + 1).toNat = i.toNat + 1 := bv64_add1 _ hB.2.1
    have hExp : ((i + 1) <<< (1 : Nat)).toNat = 2 * (i.toNat + 1) := by
      rw [bv64_shl1 _ (by rw [hI1]; omega), hI1]
    have hLitEq : rdWord bs (oN.toNat + rdWord bs (oP.toNat + i.toNat)) = 2 * (i.toNat + 1) := by
      have := congrArg BitVec.toNat (of_decide_eq_true hOk)
      rwa [bv64_ofNat_rdWord_toNat, hExp] at this
    refine hlt (nPi.toNat - (i.toNat + 1)) (i + 1, ()) m hB.2.2
      ⟨rfl, by dsimp only; rw [hI1]; exact hiLt, by dsimp only; rw [hI1], ?_⟩
    dsimp only; rw [hI1, allRange, hPref, Bool.true_and]; simp [P, hPidLt, hLitEq]

private theorem elabAigCheckFlops_wp (buf oN oF numNets nPi nFlop : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : elabAigCheckFlopsSpec (buf, oN, oF, numNets, nPi, nFlop, ()) m Q X) :
    Func.wp elabAigEnv elabAigCheckFlopsFn.body (buf, oN, oF, numNets, nPi, nFlop, ()) m Q X := by
  obtain ⟨bs, R, hnw, hNetLen, hFlLen, hFlBd, hm, hQ⟩ := h
  have hRd := rd32Bound_elab hnw hm
  let P := fun j =>
    decide (rdWord bs (oF.toNat + 3 * j) < numNets.toNat) &&
    (rdWord bs (oN.toNat + rdWord bs (oF.toNat + 3 * j)) == 2 * (nPi.toNat + j + 1)) &&
    decide (rdWord bs (oF.toNat + 3 * j + 1) < numNets.toNat) &&
    (rdWord bs (oN.toNat + rdWord bs (oF.toNat + 3 * j + 1)) ==
      rdWord bs (oF.toNat + 3 * j + 2))
  dsimp only [Func.wp, elabAigCheckFlopsFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nFlop.toNat ∧
      rem = nFlop.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by qbe_dsimp; exact hJ nFlop.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨j, ⟨⟩⟩ m' hlt ⟨hm', hjLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hjEq : j.toNat = nFlop.toNat := Nat.le_antisymm hjLe (ule_true_iff.mp hDone)
    rwa [hjEq] at hPref
  · have hjLt : j.toNat < nFlop.toNat := ule_false_iff.mp hMore
    have hB : 4 * (oF.toNat + 3 * j.toNat + 3) ≤ bs.length ∧ j.toNat + 1 < 2 ^ 64 ∧
        nFlop.toNat - (j.toNat + 1) < nFlop.toNat - j.toNat := by
      clear hPref hlt hQ; omega
    have hJ3 : (j * 3).toNat = 3 * j.toNat := bv64_mul3 j (by omega)
    have hFi0 : (oF + j * 3).toNat = oF.toNat + 3 * j.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hJ3]; omega), hJ3]
    have hFi1 : (oF + j * 3 + 1).toNat = oF.toNat + 3 * j.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hFi0]; omega), hFi0]
    have hFi2 : (oF + j * 3 + 2).toNat = oF.toNat + 3 * j.toNat + 2 := by
      rw [bv64_add2 _ (by rw [hFi0]; omega), hFi0]
    refine hRd.step (idx := .var _) hFi0 (by omega) ?_; qbe_dsimp
    refine ⟨fun hQOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hQLt : rdWord bs (oF.toNat + 3 * j.toNat) < numNets.toNat := by
      have := ult_true_iff.mp hQOk; rwa [bv64_ofNat_rdWord_toNat] at this
    have hQnIdx : (oN + BitVec.ofNat 64 (rdWord bs (oF.toNat + 3 * j.toNat))).toNat =
        oN.toNat + rdWord bs (oF.toNat + 3 * j.toNat) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
    refine hRd.step (idx := .var _) hQnIdx (by omega) ?_; qbe_dsimp
    refine ⟨fun hQlOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hExpQ : ((nPi + j + 1) <<< (1 : Nat)).toNat = 2 * (nPi.toNat + j.toNat + 1) := by
      have h1 : (nPi + j).toNat = nPi.toNat + j.toNat := bv64_add_toNat _ _ (by omega)
      have h2 : (nPi + j + 1).toNat = nPi.toNat + j.toNat + 1 :=
        bv64_add1 _ (by rw [h1]; omega) |>.trans (by rw [h1])
      rw [bv64_shl1 _ (by rw [h2]; omega), h2]
    have hQLitEq : rdWord bs (oN.toNat + rdWord bs (oF.toNat + 3 * j.toNat)) =
        2 * (nPi.toNat + j.toNat + 1) := by
      have := congrArg BitVec.toNat (of_decide_eq_true hQlOk)
      rwa [bv64_ofNat_rdWord_toNat, hExpQ] at this
    refine hRd.step (idx := .var _) hFi1 (by omega) ?_; qbe_dsimp
    refine ⟨fun hNOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hNLt : rdWord bs (oF.toNat + 3 * j.toNat + 1) < numNets.toNat := by
      have := ult_true_iff.mp hNOk; rwa [bv64_ofNat_rdWord_toNat] at this
    have hNnIdx : (oN + BitVec.ofNat 64 (rdWord bs (oF.toNat + 3 * j.toNat + 1))).toNat =
        oN.toNat + rdWord bs (oF.toNat + 3 * j.toNat + 1) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
    refine hRd.step (idx := .var _) hNnIdx (by omega) ?_
    refine hRd.step (idx := .var _) hFi2 (by omega) ?_; qbe_dsimp
    refine ⟨fun hNlOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hNLitEq : rdWord bs (oN.toNat + rdWord bs (oF.toNat + 3 * j.toNat + 1)) =
        rdWord bs (oF.toNat + 3 * j.toNat + 2) := by
      have := congrArg BitVec.toNat (of_decide_eq_true hNlOk)
      rwa [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat] at this
    have hJ1 : (j + 1).toNat = j.toNat + 1 := bv64_add1 _ hB.2.1
    refine hlt (nFlop.toNat - (j.toNat + 1)) (j + 1, ()) m hB.2.2
      ⟨rfl, by dsimp only; rw [hJ1]; exact hjLt, by dsimp only; rw [hJ1], ?_⟩
    dsimp only; rw [hJ1, allRange, hPref, Bool.true_and]
    simp [P, hQLt, hQLitEq, hNLt, hNLitEq]

private theorem elabAigCheckPos_wp (buf oN oO numNets nPo : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : elabAigCheckPosSpec (buf, oN, oO, numNets, nPo, ()) m Q X) :
    Func.wp elabAigEnv elabAigCheckPosFn.body (buf, oN, oO, numNets, nPo, ()) m Q X := by
  obtain ⟨bs, R, hnw, hNetLen, hPoLen, hm, hQ⟩ := h
  have hRd := rd32Bound_elab hnw hm
  let P := fun k =>
    decide (rdWord bs (oO.toNat + 2 * k) < numNets.toNat) &&
    (rdWord bs (oN.toNat + rdWord bs (oO.toNat + 2 * k)) == rdWord bs (oO.toNat + 2 * k + 1))
  dsimp only [Func.wp, elabAigCheckPosFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nPo.toNat ∧
      rem = nPo.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by qbe_dsimp; exact hJ nPo.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨k, ⟨⟩⟩ m' hlt ⟨hm', hkLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hkEq : k.toNat = nPo.toNat := Nat.le_antisymm hkLe (ule_true_iff.mp hDone)
    rwa [hkEq] at hPref
  · have hkLt : k.toNat < nPo.toNat := ule_false_iff.mp hMore
    have hB : 4 * (oO.toNat + 2 * k.toNat + 2) ≤ bs.length ∧ k.toNat + 1 < 2 ^ 64 ∧
        nPo.toNat - (k.toNat + 1) < nPo.toNat - k.toNat := by
      clear hPref hlt hQ; omega
    have hK2 : (k <<< (1 : Nat)).toNat = 2 * k.toNat := bv64_shl1 _ (by omega)
    have hOi0 : (oO + (k <<< (1 : Nat))).toNat = oO.toNat + 2 * k.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hK2]; omega), hK2]
    have hOi1 : (oO + (k <<< (1 : Nat)) + 1).toNat = oO.toNat + 2 * k.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hOi0]; omega), hOi0]
    refine hRd.step (idx := .var _) hOi0 (by omega) ?_; qbe_dsimp
    refine ⟨fun hInB => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hPoLt : rdWord bs (oO.toNat + 2 * k.toNat) < numNets.toNat := by
      have := ult_true_iff.mp hInB; rwa [bv64_ofNat_rdWord_toNat] at this
    have hNIdx : (oN + BitVec.ofNat 64 (rdWord bs (oO.toNat + 2 * k.toNat))).toNat =
        oN.toNat + rdWord bs (oO.toNat + 2 * k.toNat) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat]; omega), bv64_ofNat_rdWord_toNat]
    refine hRd.step (idx := .var _) hNIdx (by omega) ?_
    refine hRd.step (idx := .var _) hOi1 (by omega) ?_; qbe_dsimp
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hLitEq : rdWord bs (oN.toNat + rdWord bs (oO.toNat + 2 * k.toNat)) =
        rdWord bs (oO.toNat + 2 * k.toNat + 1) := by
      have := congrArg BitVec.toNat (of_decide_eq_true hOk)
      rwa [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat] at this
    have hK1 : (k + 1).toNat = k.toNat + 1 := bv64_add1 _ hB.2.1
    refine hlt (nPo.toNat - (k.toNat + 1)) (k + 1, ()) m hB.2.2
      ⟨rfl, by dsimp only; rw [hK1]; exact hkLt, by dsimp only; rw [hK1], ?_⟩
    dsimp only; rw [hK1, allRange, hPref, Bool.true_and]; simp [P, hPoLt, hLitEq]

private theorem elabAigCheckOps_wp (buf baseLits nAnd oOp numNets nOp : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : elabAigCheckOpsSpec (buf, baseLits, nAnd, oOp, numNets, nOp, ()) m Q X) :
    Func.wp elabAigEnv elabAigCheckOpsFn.body
      (buf, baseLits, nAnd, oOp, numNets, nOp, ()) m Q X := by
  obtain ⟨bs, R, hnw, hNetLen, hOpLen, hBaseBd, hm, hQ⟩ := h
  have hRd := rd32Bound_elab hnw hm
  have hAndLen : 4 * (offAnds + 2 * nAnd.toNat) ≤ bs.length := by
    unfold offAnds; unfold offNet at hNetLen; omega
  have hON : ((nAnd <<< (1 : Nat)) + 8).toNat = offNet nAnd.toNat := by
    have hSh : (nAnd <<< (1 : Nat)).toNat = 2 * nAnd.toNat := by
      rw [bv64_shl1 _ (by unfold offNet at hNetLen; omega)]
    rw [bv64_add8 _ (by rw [hSh]; unfold offNet at hNetLen; omega), hSh]
    unfold offNet; omega
  let oN := offNet nAnd.toNat
  let P := fun k =>
    let outId := rdWord bs (oOp.toNat + 4 * k)
    let tag   := rdWord bs (oOp.toNat + 4 * k + 1)
    let aId   := rdWord bs (oOp.toNat + 4 * k + 2)
    let bId   := rdWord bs (oOp.toNat + 4 * k + 3)
    if outId >= numNets.toNat then false
    else
      let outLit := rdWord bs (oN + outId)
      if tag == 0 then aId ≤ 1 && outLit == aId
      else if tag == 1 then aId < numNets.toNat && bId ≤ 1 &&
        outLit == (rdWord bs (oN + aId) ^^^ bId)
      else if tag == 2 then aId < numNets.toNat && bId < numNets.toNat &&
        checkAndEqWords bs baseLits.toNat nAnd.toNat outLit
          (rdWord bs (oN + aId)) (rdWord bs (oN + bId))
      else if tag == 3 then aId < numNets.toNat && bId < numNets.toNat &&
        checkAndEqWords bs baseLits.toNat nAnd.toNat (outLit ^^^ 1)
          (rdWord bs (oN + aId) ^^^ 1) (rdWord bs (oN + bId) ^^^ 1)
      else false
  dsimp only [Func.wp, elabAigCheckOpsFn]; qbe_dsimp
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nOp.toNat ∧
      rem = nOp.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by qbe_dsimp; exact hJ nOp.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨k, ⟨⟩⟩ m' hlt ⟨hm', hkLe, hrem, hPref⟩
  subst m'; subst hrem; qbe_dsimp
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hkEq : k.toNat = nOp.toNat := Nat.le_antisymm hkLe (ule_true_iff.mp hDone)
    rwa [hkEq] at hPref
  · have hkLt : k.toNat < nOp.toNat := ule_false_iff.mp hMore
    have hB : 4 * (oOp.toNat + 4 * k.toNat + 4) ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
        k.toNat + 1 < 2 ^ 64 ∧ nOp.toNat - (k.toNat + 1) < nOp.toNat - k.toNat := by
      clear hPref hlt hQ; omega
    have hK4 : (k <<< (2 : Nat)).toNat = 4 * k.toNat := bv64_shl2 _ (by omega)
    have hBi0 : (oOp + (k <<< (2 : Nat))).toNat = oOp.toNat + 4 * k.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hK4]; omega), hK4]
    have hBi1 : (oOp + (k <<< (2 : Nat)) + 1).toNat = oOp.toNat + 4 * k.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hBi0]; omega), hBi0]
    have hOff2 : oOp.toNat + 4 * k.toNat + 1 + 1 = oOp.toNat + 4 * k.toNat + 2 := by omega
    have hOff3 : oOp.toNat + 4 * k.toNat + 1 + 2 = oOp.toNat + 4 * k.toNat + 3 := by omega
    have hK1 : (k + 1).toNat = k.toNat + 1 := bv64_add1 _ hB.2.2.1
    refine hRd.step (idx := .var _) hBi0 (by omega) ?_; qbe_dsimp
    refine ⟨fun hOutOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hOutLt : rdWord bs (oOp.toNat + 4 * k.toNat) < numNets.toNat := by
      have := ult_true_iff.mp hOutOk; rwa [bv64_ofNat_rdWord_toNat] at this
    have hOnIdx : (((nAnd <<< (1 : Nat)) + 8) +
        BitVec.ofNat 64 (rdWord bs (oOp.toNat + 4 * k.toNat))).toNat =
        oN + rdWord bs (oOp.toNat + 4 * k.toNat) := by
      rw [bv64_add_toNat _ _ (by rw [hON, bv64_ofNat_rdWord_toNat]; omega),
          hON, bv64_ofNat_rdWord_toNat]
    refine hRd.step (idx := .var _) hOnIdx (by omega) ?_
    have hBi1_2 : (oOp + (k <<< (2 : Nat)) + 2) = (oOp + (k <<< (2 : Nat)) + 1) + 1 :=
      bv64_add_lit (oOp + (k <<< (2 : Nat))) 1 1 (by decide) |>.symm
    have hBi1_3 : (oOp + (k <<< (2 : Nat)) + 3) = (oOp + (k <<< (2 : Nat)) + 1) + 2 :=
      bv64_add_lit (oOp + (k <<< (2 : Nat))) 1 2 (by decide) |>.symm
    rw [hBi1_2, hBi1_3]
    refine hRd.triple hB.2.1 hBi1 (by rw [Nat.add_assoc]; exact hB.1) ?_; qbe_dsimp
    have hCont : P k.toNat = true → J (k + 1, ()) m := fun hPk =>
      hlt (nOp.toNat - (k.toNat + 1)) (k + 1, ()) m hB.2.2.2
        ⟨rfl, by dsimp only; rw [hK1]; exact hkLt, by dsimp only; rw [hK1],
          by dsimp only; rw [hK1, allRange, hPref, Bool.true_and]; exact hPk⟩
    refine ⟨fun hT0 => ?_, fun _ => ?_⟩
    · have hTag0 := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hT0)
      refine ⟨fun hALe => ⟨fun hCOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hA1 : rdWord bs (oOp.toNat + 4 * k.toNat + 2) ≤ 1 := by
        have := ule_true_iff.mp hALe; rwa [bv64_ofNat_rdWord_toNat, hOff2] at this
      have hEq := bv64_word_eq_word (rdWord_lt_pow32 _ _) (rdWord_lt_pow32 _ _)
        (of_decide_eq_true hCOk)
      rw [hOff2] at hEq
      exact hCont (by simp [P, Nat.not_le.mpr hOutLt, hTag0, hA1, hEq])
    refine ⟨fun hT1 => ?_, fun _ => ?_⟩
    · have hTag1 := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hT1)
      refine ⟨fun hAIn => ⟨fun hBLe => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hALt : rdWord bs (oOp.toNat + 4 * k.toNat + 2) < numNets.toNat := by
        have := ult_true_iff.mp hAIn; rwa [bv64_ofNat_rdWord_toNat, hOff2] at this
      have hB1 : rdWord bs (oOp.toNat + 4 * k.toNat + 3) ≤ 1 := by
        have := ule_true_iff.mp hBLe; rwa [bv64_ofNat_rdWord_toNat, hOff3] at this
      have hAnIdx : (((nAnd <<< (1 : Nat)) + 8) +
          BitVec.ofNat 64 (rdWord bs (oOp.toNat + 4 * k.toNat + 1 + 1))).toNat =
          oN + rdWord bs (oOp.toNat + 4 * k.toNat + 2) := by
        rw [bv64_add_toNat _ _ (by rw [hON, bv64_ofNat_rdWord_toNat, hOff2]; omega),
            hON, bv64_ofNat_rdWord_toNat, hOff2]
      refine hRd.step (idx := .var _) hAnIdx (by omega) ?_; qbe_dsimp
      refine ⟨fun hEq => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hEqNat : rdWord bs (oN + rdWord bs (oOp.toNat + 4 * k.toNat)) =
          rdWord bs (oN + rdWord bs (oOp.toNat + 4 * k.toNat + 2)) ^^^
          rdWord bs (oOp.toNat + 4 * k.toNat + 3) := by
        have := congrArg BitVec.toNat (of_decide_eq_true hEq)
        rwa [bv64_xor_toNat, bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat,
             bv64_ofNat_rdWord_toNat, hOff3] at this
      exact hCont (by simp [P, Nat.not_le.mpr hOutLt, hTag1, hALt, hB1, hEqNat])
    refine ⟨fun hT2 => ?_, fun _ => ?_⟩
    · have hTag2 := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hT2)
      refine ⟨fun hAIn => ⟨fun hBIn => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hALt : rdWord bs (oOp.toNat + 4 * k.toNat + 2) < numNets.toNat := by
        have := ult_true_iff.mp hAIn; rwa [bv64_ofNat_rdWord_toNat, hOff2] at this
      have hBLt : rdWord bs (oOp.toNat + 4 * k.toNat + 3) < numNets.toNat := by
        have := ult_true_iff.mp hBIn; rwa [bv64_ofNat_rdWord_toNat, hOff3] at this
      have hAnIdx : (((nAnd <<< (1 : Nat)) + 8) +
          BitVec.ofNat 64 (rdWord bs (oOp.toNat + 4 * k.toNat + 1 + 1))).toNat =
          oN + rdWord bs (oOp.toNat + 4 * k.toNat + 2) := by
        rw [bv64_add_toNat _ _ (by rw [hON, bv64_ofNat_rdWord_toNat, hOff2]; omega),
            hON, bv64_ofNat_rdWord_toNat, hOff2]
      have hBnIdx : (((nAnd <<< (1 : Nat)) + 8) +
          BitVec.ofNat 64 (rdWord bs (oOp.toNat + 4 * k.toNat + 1 + 2))).toNat =
          oN + rdWord bs (oOp.toNat + 4 * k.toNat + 3) := by
        rw [bv64_add_toNat _ _ (by rw [hON, bv64_ofNat_rdWord_toNat, hOff3]; omega),
            hON, bv64_ofNat_rdWord_toNat, hOff3]
      refine hRd.step (idx := .var _) hAnIdx (by omega) ?_
      refine hRd.step (idx := .var _) hBnIdx (by omega) ?_
      apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
      refine ⟨bs, R, hnw, hAndLen, hBaseBd,
        by rw [bv64_ofNat_rdWord_toNat]; exact rdWord_lt_pow32 _ _,
        by rw [bv64_ofNat_rdWord_toNat]; exact rdWord_lt_pow32 _ _,
        by rw [bv64_ofNat_rdWord_toNat]; exact rdWord_lt_pow32 _ _, hm, fun rc hrc => ?_⟩
      qbe_dsimp
      refine ⟨fun hNz => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hAndOk := hrc (of_decide_eq_true hNz)
      rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat] at hAndOk
      exact hCont (by simp [P, Nat.not_le.mpr hOutLt, hTag2, hALt, hBLt, hAndOk])
    refine ⟨fun hT3 => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hTag3 := bv64_word_eq_lit (rdWord_lt_pow32 _ _) (by decide) (of_decide_eq_true hT3)
    refine ⟨fun hAIn => ⟨fun hBIn => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
      fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hALt : rdWord bs (oOp.toNat + 4 * k.toNat + 2) < numNets.toNat := by
      have := ult_true_iff.mp hAIn; rwa [bv64_ofNat_rdWord_toNat, hOff2] at this
    have hBLt : rdWord bs (oOp.toNat + 4 * k.toNat + 3) < numNets.toNat := by
      have := ult_true_iff.mp hBIn; rwa [bv64_ofNat_rdWord_toNat, hOff3] at this
    have hAnIdx : (((nAnd <<< (1 : Nat)) + 8) +
        BitVec.ofNat 64 (rdWord bs (oOp.toNat + 4 * k.toNat + 1 + 1))).toNat =
        oN + rdWord bs (oOp.toNat + 4 * k.toNat + 2) := by
      rw [bv64_add_toNat _ _ (by rw [hON, bv64_ofNat_rdWord_toNat, hOff2]; omega),
          hON, bv64_ofNat_rdWord_toNat, hOff2]
    have hBnIdx : (((nAnd <<< (1 : Nat)) + 8) +
        BitVec.ofNat 64 (rdWord bs (oOp.toNat + 4 * k.toNat + 1 + 2))).toNat =
        oN + rdWord bs (oOp.toNat + 4 * k.toNat + 3) := by
      rw [bv64_add_toNat _ _ (by rw [hON, bv64_ofNat_rdWord_toNat, hOff3]; omega),
          hON, bv64_ofNat_rdWord_toNat, hOff3]
    have hXorLt : ∀ x, x < 2 ^ 32 → x ^^^ 1 < 2 ^ 32 := fun x hx =>
      Nat.xor_lt_two_pow hx (by decide)
    refine hRd.step (idx := .var _) hAnIdx (by omega) ?_
    refine hRd.step (idx := .var _) hBnIdx (by omega) ?_; qbe_dsimp
    apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
    refine ⟨bs, R, hnw, hAndLen, hBaseBd,
      by rw [bv64_xor_toNat, bv64_ofNat_rdWord_toNat]; exact hXorLt _ (rdWord_lt_pow32 _ _),
      by rw [bv64_xor_toNat, bv64_ofNat_rdWord_toNat]; exact hXorLt _ (rdWord_lt_pow32 _ _),
      by rw [bv64_xor_toNat, bv64_ofNat_rdWord_toNat]; exact hXorLt _ (rdWord_lt_pow32 _ _),
      hm, fun rc hrc => ?_⟩
    qbe_dsimp
    refine ⟨fun hNz => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hOrOk := hrc (of_decide_eq_true hNz)
    rw [bv64_xor_toNat, bv64_xor_toNat, bv64_xor_toNat,
        bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat,
        show (1 : BitVec 64).toNat = 1 from rfl] at hOrOk
    exact hCont (by simp [P, Nat.not_le.mpr hOutLt, hTag3, hALt, hBLt, hOrOk])

private theorem elabAigCheckBytes_wp (buf len : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : elabAigCheckBytesSpec (buf, len, ()) m Q X) :
    Func.wp elabAigEnv elabAigCheckBytesFn.body (buf, len, ()) m Q X := by
  obtain ⟨bs, R, hLen, hnw, hm, hQ⟩ := h
  have hRd := rd32Bound_elab hnw hm
  dsimp only [Func.wp, elabAigCheckBytesFn]; qbe_dsimp
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hGe32 => ?_⟩
  have hLen32 : 32 ≤ bs.length := by have := ult_false_iff.mp hGe32; rwa [hLen] at this
  refine hRd.imm 0 (by decide) (by omega) ?_; qbe_dsimp
  refine ⟨fun hMag => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hMagEq := bv64_word_eq_lit (rdWord_lt_pow32 bs 0) (by decide) (of_decide_eq_true hMag)
  refine hRd.imm 1 (by decide) (by omega) ?_; qbe_dsimp
  refine ⟨fun hVer => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hVerEq := bv64_word_eq_lit (rdWord_lt_pow32 bs 1) (by decide) (of_decide_eq_true hVer)
  refine hRd.hdr6_from2 hLen32 ?_; qbe_dsimp
  obtain ⟨hVTot, hBaseLits, hMaxLit, hON, hOP, hOF, hOO, hOOp, hTotB⟩ := elabHeaderOffsets_eq bs
  have t2 := bv64_ofNat_rdWord_toNat bs 2; have t3 := bv64_ofNat_rdWord_toNat bs 3
  have t4 := bv64_ofNat_rdWord_toNat bs 4; have t5 := bv64_ofNat_rdWord_toNat bs 5
  have t6 := bv64_ofNat_rdWord_toNat bs 6; have t7 := bv64_ofNat_rdWord_toNat bs 7
  have b3 := rdWord_lt_pow32 bs 3; have b4 := rdWord_lt_pow32 bs 4
  have b6 := rdWord_lt_pow32 bs 6
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hVSmall => ?_⟩
  have hMaxVar : rdWord bs 3 + rdWord bs 4 + 1 + rdWord bs 6 ≤ elabAigMaxVar := by
    have := ult_false_iff.mp hVSmall; rwa [hVTot] at this
  refine ⟨fun hLenEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hBsLen : bs.length = 4 * elabAigTotalWords (rdWord bs 2) (rdWord bs 3) (rdWord bs 4)
      (rdWord bs 5) (rdWord bs 6) (rdWord bs 7) := by
    have := congrArg BitVec.toNat (of_decide_eq_true hLenEq); rwa [hLen, hTotB] at this
  have hSecBnds :
      4 * (offAnds + 2 * rdWord bs 6) ≤ bs.length ∧
      4 * (offNet (rdWord bs 6) + rdWord bs 2) ≤ bs.length ∧
      4 * (offPi (rdWord bs 6) (rdWord bs 2) + rdWord bs 3) ≤ bs.length ∧
      4 * (offFlop (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) + 3 * rdWord bs 4) ≤ bs.length ∧
      4 * (offPo (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) + 2 * rdWord bs 5) ≤
        bs.length ∧
      4 * (offOp (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) (rdWord bs 5) +
        4 * rdWord bs 7) ≤ bs.length := by
    rw [hBsLen]; unfold offOp offPo offFlop offPi offNet offAnds elabAigTotalWords; omega
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨bs, R, hnw, by rw [t6]; exact hSecBnds.1,
    by rw [hBaseLits, t6]; omega, hm, fun r1 hr1 => ?_⟩
  qbe_dsimp; refine ⟨fun hb1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS1 : checkAndsSection bs (2 * (rdWord bs 3 + rdWord bs 4 + 1)) (rdWord bs 6) = true := by
    have := hr1 (of_decide_eq_true hb1)
    rwa [hBaseLits, t6] at this
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨bs, R, hnw, by rw [hON, t2]; exact hSecBnds.2.1, hm, fun r2 hr2 => ?_⟩
  qbe_dsimp; refine ⟨fun hb2 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS2 : checkNetsSection bs (offNet (rdWord bs 6)) (rdWord bs 2)
      (2 * (rdWord bs 3 + rdWord bs 4 + 1) + 2 * rdWord bs 6) = true := by
    have := hr2 (of_decide_eq_true hb2)
    rwa [hON, t2, hMaxLit] at this
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨bs, R, hnw, by rw [hON, t2]; exact hSecBnds.2.1,
    by rw [hOP, t3]; exact hSecBnds.2.2.1, by rw [t3]; omega, hm, fun r3 hr3 => ?_⟩
  qbe_dsimp; refine ⟨fun hb3 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS3 : checkPisSection bs (offNet (rdWord bs 6))
      (offPi (rdWord bs 6) (rdWord bs 2)) (rdWord bs 2) (rdWord bs 3) = true := by
    have := hr3 (of_decide_eq_true hb3)
    rwa [hON, hOP, t2, t3] at this
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨bs, R, hnw, by rw [hON, t2]; exact hSecBnds.2.1,
    by rw [hOF, t4]; exact hSecBnds.2.2.2.1, by rw [t3, t4]; omega, hm, fun r4 hr4 => ?_⟩
  qbe_dsimp; refine ⟨fun hb4 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS4 : checkFlopsSection bs (offNet (rdWord bs 6))
      (offFlop (rdWord bs 6) (rdWord bs 2) (rdWord bs 3))
      (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) = true := by
    have := hr4 (of_decide_eq_true hb4)
    rwa [hON, hOF, t2, t3, t4] at this
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨bs, R, hnw, by rw [hON, t2]; exact hSecBnds.2.1,
    by rw [hOO, t5]; exact hSecBnds.2.2.2.2.1, hm, fun r5 hr5 => ?_⟩
  qbe_dsimp; refine ⟨fun hb5 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS5 : checkPosSection bs (offNet (rdWord bs 6))
      (offPo (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4))
      (rdWord bs 2) (rdWord bs 5) = true := by
    have := hr5 (of_decide_eq_true hb5)
    rwa [hON, hOO, t2, t5] at this
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨bs, R, hnw, by rw [t6, t2]; exact hSecBnds.2.1,
    by rw [hOOp, t7]; exact hSecBnds.2.2.2.2.2,
    by rw [hBaseLits, t6]; omega, hm, fun r6 hr6 => ?_⟩
  qbe_dsimp; refine hQ r6 fun h1 => ?_
  have hS6 : checkOpsSection bs (2 * (rdWord bs 3 + rdWord bs 4 + 1)) (rdWord bs 6)
      (offNet (rdWord bs 6))
      (offOp (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) (rdWord bs 5))
      (rdWord bs 2) (rdWord bs 7) = true := by
    have := hr6 (by rw [h1]; decide); rwa [hBaseLits, t6, hOOp, t2, t7] at this
  unfold checkElabAigWire elabAigMagic elabAigVersion
  rw [ite_eq_right (by simp [Nat.not_lt.mpr hLen32])]
  simp [hMagEq, hVerEq, hBsLen, Nat.not_lt.mpr hMaxVar, hS1, hS2, hS3, hS4, hS5, hS6]

/-! ## 4. Base `9`-Function `Wf` & WP Bundles (Composed into `elabAigMod_ok`) -/

public theorem elabAigBase_wf : ∀ f ∈ elabAigBaseFns, f.Wf := by
  intro f hf
  simp only [elabAigBaseFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elabAigRd32_wf
  · exact elabAigCheckAnd_wf
  · exact elabAigCheckAnds_wf
  · exact elabAigCheckNets_wf
  · exact elabAigCheckPis_wf
  · exact elabAigCheckFlops_wf
  · exact elabAigCheckPos_wf
  · exact elabAigCheckOps_wf
  · exact elabAigCheckBytes_wf

public theorem elabAigBase_wp : ∀ f ∈ elabAigBaseFns, ∀ xs m Q X,
    elabAigEnv f.name f.as f.rs xs m Q X → Func.wp elabAigEnv f.body xs m Q X := by
  intro f hf xs m Q X hc
  simp only [elabAigBaseFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [elabAigRd32Fn] at hc ⊢
    rcases xs with ⟨a, b, ⟨⟩⟩; unfold elabAigEnv at hc; exact elabAigRd32_wp _ a b m Q X hc
  · dsimp only [elabAigCheckAndFn] at hc ⊢
    rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; unfold elabAigEnv at hc
    exact elabAigCheckAnd_wp a b c d e g m Q X hc
  · dsimp only [elabAigCheckAndsFn] at hc ⊢
    rcases xs with ⟨a, b, c, ⟨⟩⟩; unfold elabAigEnv at hc
    exact elabAigCheckAnds_wp a b c m Q X hc
  · dsimp only [elabAigCheckNetsFn] at hc ⊢
    rcases xs with ⟨a, b, c, d, ⟨⟩⟩; unfold elabAigEnv at hc
    exact elabAigCheckNets_wp a b c d m Q X hc
  · dsimp only [elabAigCheckPisFn] at hc ⊢
    rcases xs with ⟨a, b, c, d, e, ⟨⟩⟩; unfold elabAigEnv at hc
    exact elabAigCheckPis_wp a b c d e m Q X hc
  · dsimp only [elabAigCheckFlopsFn] at hc ⊢
    rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; unfold elabAigEnv at hc
    exact elabAigCheckFlops_wp a b c d e g m Q X hc
  · dsimp only [elabAigCheckPosFn] at hc ⊢
    rcases xs with ⟨a, b, c, d, e, ⟨⟩⟩; unfold elabAigEnv at hc
    exact elabAigCheckPos_wp a b c d e m Q X hc
  · dsimp only [elabAigCheckOpsFn] at hc ⊢
    rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; unfold elabAigEnv at hc
    exact elabAigCheckOps_wp a b c d e g m Q X hc
  · dsimp only [elabAigCheckBytesFn] at hc ⊢
    rcases xs with ⟨a, b, ⟨⟩⟩; unfold elabAigEnv at hc
    exact elabAigCheckBytes_wp a b m Q X hc

end LeanQbe.T.Examples.Cec.ElabAigNative
