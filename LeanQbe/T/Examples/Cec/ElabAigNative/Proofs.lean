/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.ElabAigNative.Spec
public import LeanQbe.T.Examples.Cec.ElabAigNative.MiterLinkSpec
public import LeanQbe.T.Examples.Cec.ElabAigNative.Program
public import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.FlatLemmas

/-!
# Soundness Proofs for the QBE-IR `ELAG` v1 Checker (`Cec.ElabAigNative.Proofs`)

Proves `ModuleOk elabAigEnv elabAigMod` (`<= std3`, `0` `sorry`, `0` warnings):
whenever `elab_aig_check_bytes(buf, len)` returns `1#64` on a read-only byte buffer `bs`,
`Spec.checkElabAigWire bs = true` holds (and hence `Spec.checkElabAigWire_sound` and
`Spec.checkElabAigWire_elabNetlist_sound` apply directly).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.ElabAigNative

open LeanQbe.T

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

/-- Contract environment for all `17` functions of `elabAigMod`. -/
@[expose] def elabAigEnv : Env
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

end

/-! ## 2. Memory, Bit-Vector & Call-Frame Helpers -/

public section

private theorem bv64_shl_toNat (x : BitVec 64) {k : Nat} (hk : k < 64)
    (hBound : x.toNat * 2 ^ k < 2 ^ 64) :
    (x <<< BitVec.ofNat 64 k).toNat = x.toNat * 2 ^ k := by
  have hk64 : k < 2 ^ 64 := Nat.lt_trans hk (by decide)
  change (x <<< (BitVec.ofNat 64 k).toNat).toNat = x.toNat * 2 ^ k
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt hBound]

private theorem bv64_add_toNat (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_add_c (a : BitVec 64) (c : Nat) (h : a.toNat + c < 2 ^ 64) :
    (a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  have hc : c < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt h]

private theorem bv64_mul_c (a : BitVec 64) (c : Nat) (h : a.toNat * c < 2 ^ 64) (hc : c < 2 ^ 64) :
    (a * BitVec.ofNat 64 c).toNat = a.toNat * c := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt h]


private theorem bv64_shl1 (x : BitVec 64) (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_shl2 (x : BitVec 64) (h : 4 * x.toNat < 2 ^ 64) :
    (x <<< (2 : Nat)).toNat = 4 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_add1 (a : BitVec 64) (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1).toNat = a.toNat + 1 := bv64_add_c a 1 h

private theorem bv64_add2 (a : BitVec 64) (h : a.toNat + 2 < 2 ^ 64) :
    (a + 2).toNat = a.toNat + 2 := bv64_add_c a 2 h

private theorem bv64_add3 (a : BitVec 64) (h : a.toNat + 3 < 2 ^ 64) :
    (a + 3).toNat = a.toNat + 3 := bv64_add_c a 3 h

private theorem bv64_add8 (a : BitVec 64) (h : a.toNat + 8 < 2 ^ 64) :
    (a + 8).toNat = a.toNat + 8 := bv64_add_c a 8 h

private theorem bv64_mul3 (a : BitVec 64) (h : 3 * a.toNat < 2 ^ 64) :
    (a * 3).toNat = 3 * a.toNat := by
  have hm := bv64_mul_c a 3 (by omega) (by decide)
  change (a * 3).toNat = a.toNat * 3 at hm; omega

private theorem bv64_xor_toNat (a b : BitVec 64) :
    (a ^^^ b).toNat = a.toNat ^^^ b.toNat :=
  BitVec.toNat_xor a b

private theorem rdWord_lt_pow32 (bs : List UInt8) (idx : Nat) :
    rdWord bs idx < 2 ^ 32 :=
  (rd32At bs (4 * idx)).toNat_lt

private theorem bv64_ofNat_rdWord_toNat (bs : List UInt8) (idx : Nat) :
    (BitVec.ofNat 64 (rdWord bs idx)).toNat = rdWord bs idx := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (rdWord_lt_pow32 bs idx) (by decide))]

private theorem sel_ne0 {P : Prop} [Decidable P] (h : (if P then 1#64 else 0#64) ≠ 0#64) : P := by
  by_cases hP : P
  · exact hP
  · simp [hP] at h

theorem ult_true_iff {a b : BitVec 64} :
    (a.ult b = true) ↔ a.toNat < b.toNat := by
  simp [BitVec.ult]

theorem ult_false_iff {a b : BitVec 64} :
    (a.ult b = false) ↔ b.toNat ≤ a.toNat := by
  simp [BitVec.ult]

theorem ule_true_iff {a b : BitVec 64} :
    (a.ule b = true) ↔ a.toNat ≤ b.toNat := by
  simp [BitVec.ule]

theorem ule_false_iff {a b : BitVec 64} :
    (a.ule b = false) ↔ b.toNat < a.toNat := by
  simp [BitVec.ule]

/-- Unfold `wp` of any call inside `elabAigEnv` directly to its contract spec. -/
theorem wp_call_elab {f : Sym} {as rs : List Ty} {Q : Post [i64]} {X : XPost}
    {args : Tup (Arg Val) as} {k : Tup Val rs → Expr Val Cont [i64]} {m : Mem 64}
    (h : elabAigEnv f as rs (vals args) m (fun r m' => wp elabAigEnv Q X (k r) m') X) :
    wp elabAigEnv Q X (.call f args k) m := by
  simp only [wp]
  exact ⟨_, X, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

/-- Call-framing combinator for any `elabAigRd32Spec`-compatible `rd32` helper on variable
arguments. -/
theorem wp_call_rd32 {env : Env} {fn : Sym} {Q : Post [i64]} {X : XPost} {buf idx : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnw : buf.toNat + bs.length < 2 ^ 64)
    (hin : 4 * idx.toNat + 4 ≤ bs.length)
    (hm : (Eq (bs.At buf) ⋆ R) m)
    (hk : wp env Q X (k (BitVec.ofNat 64 (rdWord bs idx.toNat), ())) m)
    (hspec : env fn [i64, i64] [i64] = elabAigRd32Spec := by rfl) :
    wp env Q X
      (.call (as := [i64, i64]) (bs := [i64]) fn (.var buf, .var idx, ()) k) m := by
  simp only [wp]
  refine ⟨_, X, ?_, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
  rw [hspec]; exact ⟨bs, R, hnw, hin, hm, hk⟩

/-- Call-framing combinator for any `elabAigRd32Spec`-compatible `rd32` helper on an immediate
word index. -/
theorem wp_call_rd32_imm {env : Env} {fn : Sym} {Q : Post [i64]} {X : XPost} {buf idx : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnw : buf.toNat + bs.length < 2 ^ 64)
    (hin : 4 * idx.toNat + 4 ≤ bs.length)
    (hm : (Eq (bs.At buf) ⋆ R) m)
    (hk : wp env Q X (k (BitVec.ofNat 64 (rdWord bs idx.toNat), ())) m)
    (hspec : env fn [i64, i64] [i64] = elabAigRd32Spec := by rfl) :
    wp env Q X
      (.call (as := [i64, i64]) (bs := [i64]) fn (.var buf, .imm idx, ()) k) m := by
  simp only [wp]
  refine ⟨_, X, ?_, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
  rw [hspec]; exact ⟨bs, R, hnw, hin, hm, hk⟩

theorem u32LE_toBitVec_eq (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)).toBitVec =
    BitVec.ofNat 32 b0.toNat |||
      (BitVec.ofNat 32 b1.toNat <<< 8) |||
      (BitVec.ofNat 32 b2.toNat <<< 16) |||
      (BitVec.ofNat 32 b3.toNat <<< 24) := by
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft]
  have hu : ∀ x : UInt8, x.toUInt32.toBitVec = BitVec.ofNat 32 x.toNat := fun x => by
    apply BitVec.eq_of_toNat_eq
    have hx := x.toNat_lt
    simp [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)]
  simp only [hu]
  rfl

private theorem take4_drop_eq (bs : List UInt8) {off : Nat} (h : off + 4 ≤ bs.length) :
    (bs.drop off).take 4 = [bs[off], bs[off + 1], bs[off + 2], bs[off + 3]] := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  have h3 : off + 3 < bs.length := by omega
  have hlen4 : 4 ≤ (bs.drop off).length := by simp; omega
  rcases hd0 : bs.drop off with _ | ⟨x0, tl0⟩
  · simp [hd0] at hlen4
  rcases hd1 : tl0 with _ | ⟨x1, tl1⟩
  · simp [hd0, hd1] at hlen4
  rcases hd2 : tl1 with _ | ⟨x2, tl2⟩
  · simp [hd0, hd1, hd2] at hlen4
  rcases hd3 : tl2 with _ | ⟨x3, tl3⟩
  · simp [hd0, hd1, hd2, hd3] at hlen4
  have hx0 : x0 = bs[off] := by
    have := congrArg (·[0]?) hd0; simpa [List.getElem?_drop, h0] using this.symm
  have hx1 : x1 = bs[off + 1] := by
    have := congrArg (·[1]?) hd0; simpa [hd1, List.getElem?_drop, h1] using this.symm
  have hx2 : x2 = bs[off + 2] := by
    have := congrArg (·[2]?) hd0; simpa [hd1, hd2, List.getElem?_drop, h2] using this.symm
  have hx3 : x3 = bs[off + 3] := by
    have := congrArg (·[3]?) hd0; simpa [hd1, hd2, hd3, List.getElem?_drop, h3] using this.symm
  simp [hx0, hx1, hx2, hx3]

private theorem rd32At_toBitVec_eq_ofInt_ofBytes (bs : List UInt8) {off : Nat}
    (h : off + 4 ≤ bs.length) :
    (rd32At bs off).toBitVec = BitVec.ofInt 32 (Int.ofBytes ((bs.drop off).take 4)) := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  have h3 : off + 3 < bs.length := by omega
  have hget : ∀ k, (hk : k < bs.length) → bs.getD k 0 = bs[k] := by
    intro k hk; simp [List.getD_eq_getElem?_getD, hk]
  rw [take4_drop_eq bs h, bv32_ofInt_ofBytes]
  simp only [rd32At, hget off h0, hget (off + 1) h1, hget (off + 2) h2, hget (off + 3) h3]
  exact u32LE_toBitVec_eq _ _ _ _

/-- Reading a 32-bit little-endian word at `buf + (idx <<< 2)` from `(Eq (bs.At buf) ⋆ R) m`
returns `(rd32At bs (4 * idx)).toBitVec`. -/
private theorem loadVal_rd32At {buf idx : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hNoWrap : buf.toNat + bs.length < 2 ^ 64)
    (hIn : 4 * idx.toNat + 4 ≤ bs.length)
    (hm : (Eq (bs.At buf) ⋆ R) m) :
    loadVal m (.bits 32) (buf + (idx <<< 2#64)) = some (rd32At bs (4 * idx.toNat)).toBitVec := by
  let off := 4 * idx.toNat
  have hShift : idx <<< 2#64 = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_shl_toNat idx (by decide) (by omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hShift]
  let pfx := bs.take off
  let mid := (bs.drop off).take 4
  let sfx := bs.drop (off + 4)
  have hPfxLen : pfx.length = off := by simp [pfx, Nat.min_eq_left (by omega : off ≤ bs.length)]
  have hMidLen : mid.length = 4 := by
    simp [mid, Nat.min_eq_left (by omega : 4 ≤ bs.length - off)]
  have hSplit1 : bs = pfx ++ bs.drop off := (List.take_append_drop off bs).symm
  have hSplit2 : bs.drop off = mid ++ sfx := by
    have h := (List.take_append_drop 4 (bs.drop off)).symm
    simpa [mid, sfx, List.drop_drop, Nat.add_comm] using h
  have hSep1 : Eq (bs.At buf) =
      (Eq (pfx.At buf) ⋆ Eq ((bs.drop off).At (buf + BitVec.ofNat 64 off))) := by
    conv => lhs; rw [hSplit1]
    have ha := Mem.At_append_sep pfx (bs.drop off) buf (by simp [pfx]; omega)
    simpa [hPfxLen] using ha
  have hSep2 : Eq ((bs.drop off).At (buf + BitVec.ofNat 64 off)) =
      (Eq (mid.At (buf + BitVec.ofNat 64 off)) ⋆
        Eq (sfx.At (buf + BitVec.ofNat 64 off + BitVec.ofNat 64 4))) := by
    conv => lhs; rw [hSplit2]
    have ha := Mem.At_append_sep mid sfx (buf + BitVec.ofNat 64 off)
      (by simp [mid, sfx]; omega)
    simpa [hMidLen] using ha
  have hmMid : (Eq (mid.At (buf + BitVec.ofNat 64 off)) ⋆
      (Eq (pfx.At buf) ⋆ Eq (sfx.At (buf + BitVec.ofNat 64 off + BitVec.ofNat 64 4)) ⋆ R)) m := by
    rw [hSep1, hSep2] at hm
    exact sep_cast hm (by ac_rfl)
  have hLoadInt : m.loadInt (buf + BitVec.ofNat 64 off) 4 = some (Int.ofBytes mid) :=
    Mem.loadInt_sep mid (buf + BitVec.ofNat 64 off) 4 _ m hmMid hMidLen (by decide)
  simp only [loadVal, Ty.bytes, Ty.size, hLoadInt, Option.bind_some, ofBits, Option.some.injEq]
  exact (rd32At_toBitVec_eq_ofInt_ofBytes bs hIn).symm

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
  dsimp only [Func.wp, elabAigRd32Fn]
  t_wp_unfold
  refine ⟨(rd32At bs (4 * idx.toNat)).toBitVec, loadVal_rd32At hnw hin hm, ?_⟩
  have hZext : (rd32At bs (4 * idx.toNat)).toBitVec.setWidth 64 =
      BitVec.ofNat 64 (rdWord bs idx.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, rdWord]
  simpa [hZext] using hQ

private theorem elabAigCheckAnd_wp (buf baseLits nAnd outLit la lb : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : elabAigCheckAndSpec (buf, baseLits, nAnd, outLit, la, lb, ()) m Q X) :
    Func.wp elabAigEnv elabAigCheckAndFn.body (buf, baseLits, nAnd, outLit, la, lb, ()) m Q X := by
  obtain ⟨bs, R, hnw, hAndLen, hBaseBd, _hOut32, _hLa32, _hLb32, hm, hQ⟩ := h
  dsimp only [Func.wp, elabAigCheckAndFn]
  t_wp_unfold
  refine ⟨fun hla0 => hQ _ fun hrc => ?_, fun hla0 => ?_⟩
  · have h0 : la.toNat = 0 := congrArg BitVec.toNat hla0
    have ho : outLit.toNat = 0 := congrArg BitVec.toNat (sel_ne0 hrc)
    simp [checkAndEqWords, h0, ho]
  refine ⟨fun hlb0 => hQ _ fun hrc => ?_, fun hlb0 => ?_⟩
  · have h0 : lb.toNat = 0 := congrArg BitVec.toNat hlb0
    have ho : outLit.toNat = 0 := congrArg BitVec.toNat (sel_ne0 hrc)
    simp [checkAndEqWords, h0, ho]
  refine ⟨fun hcomp => hQ _ fun hrc => ?_, fun hcomp => ?_⟩
  · have hc : la.toNat = lb.toNat ^^^ 1 := by
      have := congrArg BitVec.toNat hcomp
      rwa [bv64_xor_toNat] at this
    have ho : outLit.toNat = 0 := congrArg BitVec.toNat (sel_ne0 hrc)
    simp [checkAndEqWords, hc, ho]
  have hNotZero : (la.toNat == 0 || lb.toNat == 0 || la.toNat == (lb.toNat ^^^ 1)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨fun h => hla0 (BitVec.eq_of_toNat_eq h),
             fun h => hlb0 (BitVec.eq_of_toNat_eq h)⟩,
            fun h => hcomp (BitVec.eq_of_toNat_eq (by rw [bv64_xor_toNat]; exact h))⟩
  refine ⟨fun hla1 => hQ _ fun hrc => ?_, fun hla1 => ?_⟩
  · have h1 : la.toNat = 1 := congrArg BitVec.toNat hla1
    have ho : outLit.toNat = lb.toNat := congrArg BitVec.toNat (sel_ne0 hrc)
    unfold checkAndEqWords; rw [hNotZero]; simp [h1, ho]
  have hNotLa1 : (la.toNat == 1) = false :=
    beq_eq_false_iff_ne.mpr (fun h => hla1 (BitVec.eq_of_toNat_eq h))
  refine ⟨fun hlb1 => hQ _ fun hrc => ?_, fun hlb1 => ?_⟩
  · have h1 : lb.toNat = 1 := congrArg BitVec.toNat hlb1
    have ho : outLit.toNat = la.toNat := congrArg BitVec.toNat (sel_ne0 hrc)
    unfold checkAndEqWords; rw [hNotZero, hNotLa1]; simp [h1, ho]
  refine ⟨fun hsame => hQ _ fun hrc => ?_, fun hsame => ?_⟩
  · have hs : la.toNat = lb.toNat := congrArg BitVec.toNat hsame
    have ho : outLit.toNat = la.toNat := congrArg BitVec.toNat (sel_ne0 hrc)
    unfold checkAndEqWords; rw [hNotZero, hNotLa1]; simp [hs, ho]
  have hNotLb1 : (lb.toNat == 1 || la.toNat == lb.toNat) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨fun h => hlb1 (BitVec.eq_of_toNat_eq h), fun h => hsame (BitVec.eq_of_toNat_eq h)⟩
  refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hGeBase => ?_⟩
  have hGeB : baseLits.toNat ≤ outLit.toNat := ult_false_iff.mp hGeBase
  refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hEven => ?_⟩
  have hEvenNat : (outLit.toNat &&& 1) = 0 := by
    have := congrArg BitVec.toNat hEven
    simpa [BitVec.toNat_and] using this
  have hDiff : (outLit - baseLits).toNat = outLit.toNat - baseLits.toNat :=
    BitVec.toNat_sub_of_le hGeB
  have hGIdx : ((outLit - baseLits) >>> (1 : Nat)).toNat =
      (outLit.toNat - baseLits.toNat) >>> 1 := by
    rw [BitVec.toNat_ushiftRight, hDiff]
  refine ⟨fun _ => hQ 0#64 (fun h => absurd rfl h), fun hInAnd => ?_⟩
  have hGIdxLt : (outLit.toNat - baseLits.toNat) >>> 1 < nAnd.toNat := by
    have hlt := ule_false_iff.mp hInAnd
    rwa [← hGIdx]
  have hI0 : ((((outLit - baseLits) >>> (1 : Nat)) <<< (1 : Nat)) + 8).toNat =
      offAnds + 2 * ((outLit.toNat - baseLits.toNat) >>> 1) := by
    have hSh : (((outLit - baseLits) >>> (1 : Nat)) <<< (1 : Nat)).toNat =
        2 * ((outLit.toNat - baseLits.toNat) >>> 1) := by
      rw [bv64_shl1 _ (by rw [hGIdx]; unfold offAnds at hAndLen; omega), hGIdx]
    rw [bv64_add8 _ (by rw [hSh]; unfold offAnds at hAndLen; omega), hSh]
    unfold offAnds; omega
  have hI1 : (((((outLit - baseLits) >>> (1 : Nat)) <<< (1 : Nat)) + 8) + 1).toNat =
      offAnds + 2 * ((outLit.toNat - baseLits.toNat) >>> 1) + 1 := by
    rw [bv64_add1 _ (by rw [hI0]; unfold offAnds at hAndLen ⊢; omega), hI0]
  refine wp_call_rd32 hnw (by rw [hI0]; omega) hm ?_
  refine wp_call_rd32 hnw (by rw [hI1]; omega) hm ?_
  t_wp_unfold
  have hChkTail : ∀ (g0 g1 : Nat),
      g0 = rdWord bs (offAnds + 2 * ((outLit.toNat - baseLits.toNat) >>> 1)) →
      g1 = rdWord bs (offAnds + 2 * ((outLit.toNat - baseLits.toNat) >>> 1) + 1) →
      ((g0 == la.toNat && g1 == lb.toNat) || (g0 == lb.toNat && g1 == la.toNat)) = true →
      checkAndEqWords bs baseLits.toNat nAnd.toNat outLit.toNat la.toNat lb.toNat = true := by
    intro g0 g1 hg0 hg1 hM
    unfold checkAndEqWords
    rw [hNotZero, hNotLa1, hNotLb1]
    have hNL : (decide (outLit.toNat < baseLits.toNat) || (outLit.toNat &&& 1) != 0) = false := by
      simp [Nat.not_lt.mpr hGeB, hEvenNat]
    simp only [Bool.false_eq_true, ↓reduceIte, hNL, Nat.not_le.mpr hGIdxLt, ← hg0, ← hg1]
    exact hM
  refine ⟨fun hm00 => ⟨fun hm01 => hQ 1#64 fun _ => ?_, fun _ =>
      ⟨fun hm10a => hQ _ fun hrc => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩⟩,
    fun _ => ⟨fun hm10 => hQ _ fun hrc => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩⟩
  · have h0 := congrArg BitVec.toNat hm00
    have h1 := congrArg BitVec.toNat hm01
    rw [bv64_ofNat_rdWord_toNat, hI0] at h0
    rw [bv64_ofNat_rdWord_toNat, hI1] at h1
    exact hChkTail _ _ rfl rfl (by simp [h0, h1])
  · have h0 := congrArg BitVec.toNat hm10a
    have h1 := congrArg BitVec.toNat (sel_ne0 hrc)
    rw [bv64_ofNat_rdWord_toNat, hI0] at h0
    rw [bv64_ofNat_rdWord_toNat, hI1] at h1
    exact hChkTail _ _ rfl rfl (by simp [h0, h1])
  · have h0 := congrArg BitVec.toNat hm10
    have h1 := congrArg BitVec.toNat (sel_ne0 hrc)
    rw [bv64_ofNat_rdWord_toNat, hI0] at h0
    rw [bv64_ofNat_rdWord_toNat, hI1] at h1
    exact hChkTail _ _ rfl rfl (by simp [h0, h1])

private theorem elabAigCheckAnds_wp (buf baseLits nAnd : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : elabAigCheckAndsSpec (buf, baseLits, nAnd, ()) m Q X) :
    Func.wp elabAigEnv elabAigCheckAndsFn.body (buf, baseLits, nAnd, ()) m Q X := by
  obtain ⟨bs, R, hnw, hAndLen, hBaseBd, hm, hQ⟩ := h
  let P := fun k =>
    decide (rdWord bs (offAnds + 2 * k) < baseLits.toNat + 2 * k) &&
    decide (rdWord bs (offAnds + 2 * k + 1) < baseLits.toNat + 2 * k)
  dsimp only [Func.wp, elabAigCheckAndsFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nAnd.toNat ∧
      rem = nAnd.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ nAnd.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨k, ⟨⟩⟩ m' hlt ⟨hm', hkLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hkEq : k.toNat = nAnd.toNat := by have := ule_true_iff.mp hDone; omega
    rw [hkEq] at hPref; exact hPref
  · have hkLt : k.toNat < nAnd.toNat := ule_false_iff.mp hMore
    have hK2 : (k <<< (1 : Nat)).toNat = 2 * k.toNat := by
      rw [bv64_shl1 k (by omega)]
    have hLhs : (baseLits + (k <<< (1 : Nat))).toNat = baseLits.toNat + 2 * k.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hK2]; omega), hK2]
    have hI0 : ((k <<< (1 : Nat)) + 8).toNat = offAnds + 2 * k.toNat := by
      rw [bv64_add8 _ (by rw [hK2]; unfold offAnds at hAndLen; omega), hK2]
      unfold offAnds; omega
    have hI1 : (((k <<< (1 : Nat)) + 8) + 1).toNat = offAnds + 2 * k.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hI0]; unfold offAnds at hAndLen ⊢; omega), hI0]
    refine wp_call_rd32 hnw (by rw [hI0]; omega) hm ?_
    t_wp_unfold
    refine ⟨fun hOkA => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hA : rdWord bs (offAnds + 2 * k.toNat) < baseLits.toNat + 2 * k.toNat := by
      have := ult_true_iff.mp hOkA
      rwa [bv64_ofNat_rdWord_toNat, hI0, hLhs] at this
    refine wp_call_rd32 hnw (by rw [hI1]; omega) hm ?_
    t_wp_unfold
    refine ⟨fun hOkB => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hB : rdWord bs (offAnds + 2 * k.toNat + 1) < baseLits.toNat + 2 * k.toNat := by
      have := ult_true_iff.mp hOkB
      rwa [bv64_ofNat_rdWord_toNat, hI1, hLhs] at this
    have hK1 : (k + 1).toNat = k.toNat + 1 := bv64_add1 _ (by omega)
    refine hlt (nAnd.toNat - (k.toNat + 1)) (k + 1, ()) m (by omega)
      ⟨rfl, by dsimp only; rw [hK1]; omega, by dsimp only; rw [hK1], ?_⟩
    dsimp only; rw [hK1, allRange, hPref, Bool.true_and]; simp [P, hA, hB]

private theorem elabAigCheckNets_wp (buf oN numNets maxLit : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : elabAigCheckNetsSpec (buf, oN, numNets, maxLit, ()) m Q X) :
    Func.wp elabAigEnv elabAigCheckNetsFn.body (buf, oN, numNets, maxLit, ()) m Q X := by
  obtain ⟨bs, R, hnw, hNetLen, hm, hQ⟩ := h
  let P := fun id => decide (rdWord bs (oN.toNat + id) < maxLit.toNat)
  dsimp only [Func.wp, elabAigCheckNetsFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ numNets.toNat ∧
      rem = numNets.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ numNets.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨id, ⟨⟩⟩ m' hlt ⟨hm', hidLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hidEq : id.toNat = numNets.toNat := by have := ule_true_iff.mp hDone; omega
    rw [hidEq] at hPref; exact hPref
  · have hidLt : id.toNat < numNets.toNat := ule_false_iff.mp hMore
    have hIdx : (oN + id).toNat = oN.toNat + id.toNat := bv64_add_toNat _ _ (by omega)
    refine wp_call_rd32 hnw (by rw [hIdx]; omega) hm ?_
    t_wp_unfold
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hLt : rdWord bs (oN.toNat + id.toNat) < maxLit.toNat := by
      have := ult_true_iff.mp hOk
      rwa [bv64_ofNat_rdWord_toNat, hIdx] at this
    have hId1 : (id + 1).toNat = id.toNat + 1 := bv64_add1 _ (by omega)
    refine hlt (numNets.toNat - (id.toNat + 1)) (id + 1, ()) m (by omega)
      ⟨rfl, by dsimp only; rw [hId1]; omega, by dsimp only; rw [hId1], ?_⟩
    dsimp only; rw [hId1, allRange, hPref, Bool.true_and]; simp [P, hLt]

private theorem elabAigCheckPis_wp (buf oN oP numNets nPi : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : elabAigCheckPisSpec (buf, oN, oP, numNets, nPi, ()) m Q X) :
    Func.wp elabAigEnv elabAigCheckPisFn.body (buf, oN, oP, numNets, nPi, ()) m Q X := by
  obtain ⟨bs, R, hnw, hNetLen, hPiLen, hPiBd, hm, hQ⟩ := h
  let P := fun i =>
    decide (rdWord bs (oP.toNat + i) < numNets.toNat) &&
    (rdWord bs (oN.toNat + rdWord bs (oP.toNat + i)) == 2 * (i + 1))
  dsimp only [Func.wp, elabAigCheckPisFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nPi.toNat ∧
      rem = nPi.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ nPi.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨i, ⟨⟩⟩ m' hlt ⟨hm', hiLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hiEq : i.toNat = nPi.toNat := by have := ule_true_iff.mp hDone; omega
    rw [hiEq] at hPref; exact hPref
  · have hiLt : i.toNat < nPi.toNat := ule_false_iff.mp hMore
    have hPIdx : (oP + i).toNat = oP.toNat + i.toNat := bv64_add_toNat _ _ (by omega)
    refine wp_call_rd32 hnw (by rw [hPIdx]; omega) hm ?_
    t_wp_unfold
    refine ⟨fun hInB => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hPidLt : rdWord bs (oP.toNat + i.toNat) < numNets.toNat := by
      have := ult_true_iff.mp hInB
      rwa [bv64_ofNat_rdWord_toNat, hPIdx] at this
    have hNIdx : (oN + BitVec.ofNat 64 (rdWord bs (oP + i).toNat)).toNat =
        oN.toNat + rdWord bs (oP.toNat + i.toNat) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, hPIdx]; omega),
          bv64_ofNat_rdWord_toNat, hPIdx]
    refine wp_call_rd32 hnw (by rw [hNIdx]; omega) hm ?_
    t_wp_unfold
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hI1 : (i + 1).toNat = i.toNat + 1 := bv64_add1 _ (by omega)
    have hExp : ((i + 1) <<< (1 : Nat)).toNat = 2 * (i.toNat + 1) := by
      rw [bv64_shl1 _ (by rw [hI1]; omega), hI1]
    have hLitEq : rdWord bs (oN.toNat + rdWord bs (oP.toNat + i.toNat)) = 2 * (i.toNat + 1) := by
      have := congrArg BitVec.toNat hOk
      rwa [bv64_ofNat_rdWord_toNat, hNIdx, hExp] at this
    refine hlt (nPi.toNat - (i.toNat + 1)) (i + 1, ()) m (by omega)
      ⟨rfl, by dsimp only; rw [hI1]; omega, by dsimp only; rw [hI1], ?_⟩
    dsimp only; rw [hI1, allRange, hPref, Bool.true_and]; simp [P, hPidLt, hLitEq]

private theorem elabAigCheckFlops_wp (buf oN oF numNets nPi nFlop : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : elabAigCheckFlopsSpec (buf, oN, oF, numNets, nPi, nFlop, ()) m Q X) :
    Func.wp elabAigEnv elabAigCheckFlopsFn.body (buf, oN, oF, numNets, nPi, nFlop, ()) m Q X := by
  obtain ⟨bs, R, hnw, hNetLen, hFlLen, hFlBd, hm, hQ⟩ := h
  let P := fun j =>
    decide (rdWord bs (oF.toNat + 3 * j) < numNets.toNat) &&
    (rdWord bs (oN.toNat + rdWord bs (oF.toNat + 3 * j)) == 2 * (nPi.toNat + j + 1)) &&
    decide (rdWord bs (oF.toNat + 3 * j + 1) < numNets.toNat) &&
    (rdWord bs (oN.toNat + rdWord bs (oF.toNat + 3 * j + 1)) ==
      rdWord bs (oF.toNat + 3 * j + 2))
  dsimp only [Func.wp, elabAigCheckFlopsFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nFlop.toNat ∧
      rem = nFlop.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ nFlop.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨j, ⟨⟩⟩ m' hlt ⟨hm', hjLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hjEq : j.toNat = nFlop.toNat := by have := ule_true_iff.mp hDone; omega
    rw [hjEq] at hPref; exact hPref
  · have hjLt : j.toNat < nFlop.toNat := ule_false_iff.mp hMore
    have hJ3 : (j * 3).toNat = 3 * j.toNat := by
      exact bv64_mul3 j (by omega)
    have hFi0 : (oF + j * 3).toNat = oF.toNat + 3 * j.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hJ3]; omega), hJ3]
    have hFi1 : (oF + j * 3 + 1).toNat = oF.toNat + 3 * j.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hFi0]; omega), hFi0]
    have hFi2 : (oF + j * 3 + 2).toNat = oF.toNat + 3 * j.toNat + 2 := by
      rw [bv64_add2 _ (by rw [hFi0]; omega), hFi0]
    refine wp_call_rd32 hnw (by rw [hFi0]; omega) hm ?_
    t_wp_unfold
    refine ⟨fun hQOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hQLt : rdWord bs (oF.toNat + 3 * j.toNat) < numNets.toNat := by
      have := ult_true_iff.mp hQOk
      rwa [bv64_ofNat_rdWord_toNat, hFi0] at this
    have hQnIdx : (oN + BitVec.ofNat 64 (rdWord bs (oF + j * 3).toNat)).toNat =
        oN.toNat + rdWord bs (oF.toNat + 3 * j.toNat) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, hFi0]; omega),
          bv64_ofNat_rdWord_toNat, hFi0]
    refine wp_call_rd32 hnw (by rw [hQnIdx]; omega) hm ?_
    t_wp_unfold
    refine ⟨fun hQlOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hExpQ : ((nPi + j + 1) <<< (1 : Nat)).toNat = 2 * (nPi.toNat + j.toNat + 1) := by
      have h1 : (nPi + j).toNat = nPi.toNat + j.toNat := bv64_add_toNat _ _ (by omega)
      have h2 : (nPi + j + 1).toNat = nPi.toNat + j.toNat + 1 :=
        bv64_add1 _ (by rw [h1]; omega) |>.trans (by rw [h1])
      rw [bv64_shl1 _ (by rw [h2]; omega), h2]
    have hQLitEq : rdWord bs (oN.toNat + rdWord bs (oF.toNat + 3 * j.toNat)) =
        2 * (nPi.toNat + j.toNat + 1) := by
      have := congrArg BitVec.toNat hQlOk
      rwa [bv64_ofNat_rdWord_toNat, hQnIdx, hExpQ] at this
    refine wp_call_rd32 hnw (by rw [hFi1]; omega) hm ?_
    t_wp_unfold
    refine ⟨fun hNOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hNLt : rdWord bs (oF.toNat + 3 * j.toNat + 1) < numNets.toNat := by
      have := ult_true_iff.mp hNOk
      rwa [bv64_ofNat_rdWord_toNat, hFi1] at this
    have hNnIdx : (oN + BitVec.ofNat 64 (rdWord bs (oF + j * 3 + 1).toNat)).toNat =
        oN.toNat + rdWord bs (oF.toNat + 3 * j.toNat + 1) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, hFi1]; omega),
          bv64_ofNat_rdWord_toNat, hFi1]
    refine wp_call_rd32 hnw (by rw [hNnIdx]; omega) hm ?_
    refine wp_call_rd32 hnw (by rw [hFi2]; omega) hm ?_
    t_wp_unfold
    refine ⟨fun hNlOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hNLitEq : rdWord bs (oN.toNat + rdWord bs (oF.toNat + 3 * j.toNat + 1)) =
        rdWord bs (oF.toNat + 3 * j.toNat + 2) := by
      have := congrArg BitVec.toNat hNlOk
      rwa [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hNnIdx, hFi2] at this
    have hJ1 : (j + 1).toNat = j.toNat + 1 := bv64_add1 _ (by omega)
    refine hlt (nFlop.toNat - (j.toNat + 1)) (j + 1, ()) m (by omega)
      ⟨rfl, by dsimp only; rw [hJ1]; omega, by dsimp only; rw [hJ1], ?_⟩
    dsimp only; rw [hJ1, allRange, hPref, Bool.true_and]
    simp [P, hQLt, hQLitEq, hNLt, hNLitEq]

private theorem elabAigCheckPos_wp (buf oN oO numNets nPo : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : elabAigCheckPosSpec (buf, oN, oO, numNets, nPo, ()) m Q X) :
    Func.wp elabAigEnv elabAigCheckPosFn.body (buf, oN, oO, numNets, nPo, ()) m Q X := by
  obtain ⟨bs, R, hnw, hNetLen, hPoLen, hm, hQ⟩ := h
  let P := fun k =>
    decide (rdWord bs (oO.toNat + 2 * k) < numNets.toNat) &&
    (rdWord bs (oN.toNat + rdWord bs (oO.toNat + 2 * k)) == rdWord bs (oO.toNat + 2 * k + 1))
  dsimp only [Func.wp, elabAigCheckPosFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nPo.toNat ∧
      rem = nPo.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ nPo.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨k, ⟨⟩⟩ m' hlt ⟨hm', hkLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hkEq : k.toNat = nPo.toNat := by have := ule_true_iff.mp hDone; omega
    rw [hkEq] at hPref; exact hPref
  · have hkLt : k.toNat < nPo.toNat := ule_false_iff.mp hMore
    have hK2 : (k <<< (1 : Nat)).toNat = 2 * k.toNat := by
      rw [bv64_shl1 _ (by omega)]
    have hOi0 : (oO + (k <<< (1 : Nat))).toNat = oO.toNat + 2 * k.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hK2]; omega), hK2]
    have hOi1 : (oO + (k <<< (1 : Nat)) + 1).toNat = oO.toNat + 2 * k.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hOi0]; omega), hOi0]
    refine wp_call_rd32 hnw (by rw [hOi0]; omega) hm ?_
    t_wp_unfold
    refine ⟨fun hInB => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hPoLt : rdWord bs (oO.toNat + 2 * k.toNat) < numNets.toNat := by
      have := ult_true_iff.mp hInB
      rwa [bv64_ofNat_rdWord_toNat, hOi0] at this
    have hNIdx : (oN + BitVec.ofNat 64 (rdWord bs (oO + (k <<< (1 : Nat))).toNat)).toNat =
        oN.toNat + rdWord bs (oO.toNat + 2 * k.toNat) := by
      rw [bv64_add_toNat _ _ (by rw [bv64_ofNat_rdWord_toNat, hOi0]; omega),
          bv64_ofNat_rdWord_toNat, hOi0]
    refine wp_call_rd32 hnw (by rw [hNIdx]; omega) hm ?_
    refine wp_call_rd32 hnw (by rw [hOi1]; omega) hm ?_
    t_wp_unfold
    refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hLitEq : rdWord bs (oN.toNat + rdWord bs (oO.toNat + 2 * k.toNat)) =
        rdWord bs (oO.toNat + 2 * k.toNat + 1) := by
      have := congrArg BitVec.toNat hOk
      rwa [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hNIdx, hOi1] at this
    have hK1 : (k + 1).toNat = k.toNat + 1 := bv64_add1 _ (by omega)
    refine hlt (nPo.toNat - (k.toNat + 1)) (k + 1, ()) m (by omega)
      ⟨rfl, by dsimp only; rw [hK1]; omega, by dsimp only; rw [hK1], ?_⟩
    dsimp only; rw [hK1, allRange, hPref, Bool.true_and]; simp [P, hPoLt, hLitEq]

private theorem elabAigCheckOps_wp (buf baseLits nAnd oOp numNets nOp : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : elabAigCheckOpsSpec (buf, baseLits, nAnd, oOp, numNets, nOp, ()) m Q X) :
    Func.wp elabAigEnv elabAigCheckOpsFn.body
      (buf, baseLits, nAnd, oOp, numNets, nOp, ()) m Q X := by
  obtain ⟨bs, R, hnw, hNetLen, hOpLen, hBaseBd, hm, hQ⟩ := h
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
  dsimp only [Func.wp, elabAigCheckOpsFn]
  t_wp_unfold
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nOp.toNat ∧
      rem = nOp.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ nOp.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨k, ⟨⟩⟩ m' hlt ⟨hm', hkLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hkEq : k.toNat = nOp.toNat := by have := ule_true_iff.mp hDone; omega
    rw [hkEq] at hPref; exact hPref
  · have hkLt : k.toNat < nOp.toNat := ule_false_iff.mp hMore
    have hK4 : (k <<< (2 : Nat)).toNat = 4 * k.toNat := by
      rw [bv64_shl2 _ (by omega)]
    have hBi0 : (oOp + (k <<< (2 : Nat))).toNat = oOp.toNat + 4 * k.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hK4]; omega), hK4]
    have hBi1 : (oOp + (k <<< (2 : Nat)) + 1).toNat = oOp.toNat + 4 * k.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hBi0]; omega), hBi0]
    have hBi2 : (oOp + (k <<< (2 : Nat)) + 2).toNat = oOp.toNat + 4 * k.toNat + 2 := by
      rw [bv64_add2 _ (by rw [hBi0]; omega), hBi0]
    have hBi3 : (oOp + (k <<< (2 : Nat)) + 3).toNat = oOp.toNat + 4 * k.toNat + 3 := by
      rw [bv64_add3 _ (by rw [hBi0]; omega), hBi0]
    have hK1 : (k + 1).toNat = k.toNat + 1 := bv64_add1 _ (by omega)
    refine wp_call_rd32 hnw (by rw [hBi0]; omega) hm ?_
    t_wp_unfold
    refine ⟨fun hOutOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hOutLt : rdWord bs (oOp.toNat + 4 * k.toNat) < numNets.toNat := by
      have := ult_true_iff.mp hOutOk
      rwa [bv64_ofNat_rdWord_toNat, hBi0] at this
    have hOnIdx : (((nAnd <<< (1 : Nat)) + 8) +
        BitVec.ofNat 64 (rdWord bs (oOp + (k <<< (2 : Nat))).toNat)).toNat =
        oN + rdWord bs (oOp.toNat + 4 * k.toNat) := by
      rw [bv64_add_toNat _ _ (by rw [hON, bv64_ofNat_rdWord_toNat, hBi0]; omega),
          hON, bv64_ofNat_rdWord_toNat, hBi0]
    refine wp_call_rd32 hnw (by rw [hOnIdx]; omega) hm ?_
    refine wp_call_rd32 hnw (by rw [hBi1]; omega) hm ?_
    refine wp_call_rd32 hnw (by rw [hBi2]; omega) hm ?_
    refine wp_call_rd32 hnw (by rw [hBi3]; omega) hm ?_
    t_wp_unfold
    -- Tag 0 (CONST)
    refine ⟨fun hT0 => ?_, fun hT0 => ?_⟩
    · have hTag0 : rdWord bs (oOp.toNat + 4 * k.toNat + 1) = 0 := by
        have := congrArg BitVec.toNat hT0; rwa [bv64_ofNat_rdWord_toNat, hBi1] at this
      refine ⟨fun hALe => ⟨fun hCOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hA1 : rdWord bs (oOp.toNat + 4 * k.toNat + 2) ≤ 1 := by
        have := ule_true_iff.mp hALe; rwa [bv64_ofNat_rdWord_toNat, hBi2] at this
      have hEq : rdWord bs (oN + rdWord bs (oOp.toNat + 4 * k.toNat)) =
          rdWord bs (oOp.toNat + 4 * k.toNat + 2) := by
        have := congrArg BitVec.toNat hCOk
        rwa [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, hOnIdx, hBi2] at this
      refine hlt (nOp.toNat - (k.toNat + 1)) (k + 1, ()) m (by omega)
        ⟨rfl, by dsimp only; rw [hK1]; omega, by dsimp only; rw [hK1], ?_⟩
      dsimp only; rw [hK1, allRange, hPref, Bool.true_and]
      simp [P, Nat.not_le.mpr hOutLt, hTag0, hA1, hEq]
    -- Tag 1 (COPY/NOT)
    refine ⟨fun hT1 => ?_, fun hT1 => ?_⟩
    · have hTag1 : rdWord bs (oOp.toNat + 4 * k.toNat + 1) = 1 := by
        have := congrArg BitVec.toNat hT1; rwa [bv64_ofNat_rdWord_toNat, hBi1] at this
      refine ⟨fun hAIn => ⟨fun hBLe => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hALt : rdWord bs (oOp.toNat + 4 * k.toNat + 2) < numNets.toNat := by
        have := ult_true_iff.mp hAIn; rwa [bv64_ofNat_rdWord_toNat, hBi2] at this
      have hB1 : rdWord bs (oOp.toNat + 4 * k.toNat + 3) ≤ 1 := by
        have := ule_true_iff.mp hBLe; rwa [bv64_ofNat_rdWord_toNat, hBi3] at this
      have hAnIdx : (((nAnd <<< (1 : Nat)) + 8) +
          BitVec.ofNat 64 (rdWord bs (oOp + (k <<< (2 : Nat)) + 2).toNat)).toNat =
          oN + rdWord bs (oOp.toNat + 4 * k.toNat + 2) := by
        rw [bv64_add_toNat _ _ (by rw [hON, bv64_ofNat_rdWord_toNat, hBi2]; omega),
            hON, bv64_ofNat_rdWord_toNat, hBi2]
      refine wp_call_rd32 hnw (by rw [hAnIdx]; omega) hm ?_
      t_wp_unfold
      refine ⟨fun hEq => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hEqNat : rdWord bs (oN + rdWord bs (oOp.toNat + 4 * k.toNat)) =
          rdWord bs (oN + rdWord bs (oOp.toNat + 4 * k.toNat + 2)) ^^^
          rdWord bs (oOp.toNat + 4 * k.toNat + 3) := by
        have := congrArg BitVec.toNat hEq
        rwa [bv64_xor_toNat, bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat,
             bv64_ofNat_rdWord_toNat, hOnIdx, hAnIdx, hBi3] at this
      refine hlt (nOp.toNat - (k.toNat + 1)) (k + 1, ()) m (by omega)
        ⟨rfl, by dsimp only; rw [hK1]; omega, by dsimp only; rw [hK1], ?_⟩
      dsimp only; rw [hK1, allRange, hPref, Bool.true_and]
      simp [P, Nat.not_le.mpr hOutLt, hTag1, hALt, hB1, hEqNat]
    -- Tag 2 (AND)
    refine ⟨fun hT2 => ?_, fun hT2 => ?_⟩
    · have hTag2 : rdWord bs (oOp.toNat + 4 * k.toNat + 1) = 2 := by
        have := congrArg BitVec.toNat hT2; rwa [bv64_ofNat_rdWord_toNat, hBi1] at this
      refine ⟨fun hAIn => ⟨fun hBIn => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
        fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hALt : rdWord bs (oOp.toNat + 4 * k.toNat + 2) < numNets.toNat := by
        have := ult_true_iff.mp hAIn; rwa [bv64_ofNat_rdWord_toNat, hBi2] at this
      have hBLt : rdWord bs (oOp.toNat + 4 * k.toNat + 3) < numNets.toNat := by
        have := ult_true_iff.mp hBIn; rwa [bv64_ofNat_rdWord_toNat, hBi3] at this
      have hAnIdx : (((nAnd <<< (1 : Nat)) + 8) +
          BitVec.ofNat 64 (rdWord bs (oOp + (k <<< (2 : Nat)) + 2).toNat)).toNat =
          oN + rdWord bs (oOp.toNat + 4 * k.toNat + 2) := by
        rw [bv64_add_toNat _ _ (by rw [hON, bv64_ofNat_rdWord_toNat, hBi2]; omega),
            hON, bv64_ofNat_rdWord_toNat, hBi2]
      have hBnIdx : (((nAnd <<< (1 : Nat)) + 8) +
          BitVec.ofNat 64 (rdWord bs (oOp + (k <<< (2 : Nat)) + 3).toNat)).toNat =
          oN + rdWord bs (oOp.toNat + 4 * k.toNat + 3) := by
        rw [bv64_add_toNat _ _ (by rw [hON, bv64_ofNat_rdWord_toNat, hBi3]; omega),
            hON, bv64_ofNat_rdWord_toNat, hBi3]
      refine wp_call_rd32 hnw (by rw [hAnIdx]; omega) hm ?_
      refine wp_call_rd32 hnw (by rw [hBnIdx]; omega) hm ?_
      apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
      refine ⟨bs, R, hnw, hAndLen, hBaseBd,
        by rw [bv64_ofNat_rdWord_toNat]; exact rdWord_lt_pow32 _ _,
        by rw [bv64_ofNat_rdWord_toNat]; exact rdWord_lt_pow32 _ _,
        by rw [bv64_ofNat_rdWord_toNat]; exact rdWord_lt_pow32 _ _, hm, fun rc hrc => ?_⟩
      t_wp_unfold
      refine ⟨fun hNz => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hAndOk := hrc hNz
      rw [bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat,
          hOnIdx, hAnIdx, hBnIdx] at hAndOk
      refine hlt (nOp.toNat - (k.toNat + 1)) (k + 1, ()) m (by omega)
        ⟨rfl, by dsimp only; rw [hK1]; omega, by dsimp only; rw [hK1], ?_⟩
      dsimp only; rw [hK1, allRange, hPref, Bool.true_and]
      simp [P, Nat.not_le.mpr hOutLt, hTag2, hALt, hBLt, hAndOk]
    -- Tag 3 (OR)
    refine ⟨fun hT3 => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hTag3 : rdWord bs (oOp.toNat + 4 * k.toNat + 1) = 3 := by
      have := congrArg BitVec.toNat hT3; rwa [bv64_ofNat_rdWord_toNat, hBi1] at this
    refine ⟨fun hAIn => ⟨fun hBIn => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩,
      fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hALt : rdWord bs (oOp.toNat + 4 * k.toNat + 2) < numNets.toNat := by
      have := ult_true_iff.mp hAIn; rwa [bv64_ofNat_rdWord_toNat, hBi2] at this
    have hBLt : rdWord bs (oOp.toNat + 4 * k.toNat + 3) < numNets.toNat := by
      have := ult_true_iff.mp hBIn; rwa [bv64_ofNat_rdWord_toNat, hBi3] at this
    have hAnIdx : (((nAnd <<< (1 : Nat)) + 8) +
        BitVec.ofNat 64 (rdWord bs (oOp + (k <<< (2 : Nat)) + 2).toNat)).toNat =
        oN + rdWord bs (oOp.toNat + 4 * k.toNat + 2) := by
      rw [bv64_add_toNat _ _ (by rw [hON, bv64_ofNat_rdWord_toNat, hBi2]; omega),
          hON, bv64_ofNat_rdWord_toNat, hBi2]
    have hBnIdx : (((nAnd <<< (1 : Nat)) + 8) +
        BitVec.ofNat 64 (rdWord bs (oOp + (k <<< (2 : Nat)) + 3).toNat)).toNat =
        oN + rdWord bs (oOp.toNat + 4 * k.toNat + 3) := by
      rw [bv64_add_toNat _ _ (by rw [hON, bv64_ofNat_rdWord_toNat, hBi3]; omega),
          hON, bv64_ofNat_rdWord_toNat, hBi3]
    have hXorLt : ∀ x, x < 2 ^ 32 → x ^^^ 1 < 2 ^ 32 := by
      intro x hx
      have hbv : (BitVec.ofNat 32 x ^^^ 1#32).toNat = x ^^^ 1 := by
        rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]; rfl
      rw [← hbv]; exact (BitVec.ofNat 32 x ^^^ 1#32).isLt
    refine wp_call_rd32 hnw (by rw [hAnIdx]; omega) hm ?_
    refine wp_call_rd32 hnw (by rw [hBnIdx]; omega) hm ?_
    t_wp_unfold
    apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
    refine ⟨bs, R, hnw, hAndLen, hBaseBd,
      by rw [bv64_xor_toNat, bv64_ofNat_rdWord_toNat]; exact hXorLt _ (rdWord_lt_pow32 _ _),
      by rw [bv64_xor_toNat, bv64_ofNat_rdWord_toNat]; exact hXorLt _ (rdWord_lt_pow32 _ _),
      by rw [bv64_xor_toNat, bv64_ofNat_rdWord_toNat]; exact hXorLt _ (rdWord_lt_pow32 _ _),
      hm, fun rc hrc => ?_⟩
    t_wp_unfold
    refine ⟨fun hNz => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hOrOk := hrc hNz
    rw [bv64_xor_toNat, bv64_xor_toNat, bv64_xor_toNat,
        bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat, bv64_ofNat_rdWord_toNat,
        hOnIdx, hAnIdx, hBnIdx, show (1 : BitVec 64).toNat = 1 from rfl] at hOrOk
    refine hlt (nOp.toNat - (k.toNat + 1)) (k + 1, ()) m (by omega)
      ⟨rfl, by dsimp only; rw [hK1]; omega, by dsimp only; rw [hK1], ?_⟩
    dsimp only; rw [hK1, allRange, hPref, Bool.true_and]
    simp [P, Nat.not_le.mpr hOutLt, hTag3, hALt, hBLt, hOrOk]

private theorem elabAigCheckBytes_wp (buf len : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : elabAigCheckBytesSpec (buf, len, ()) m Q X) :
    Func.wp elabAigEnv elabAigCheckBytesFn.body (buf, len, ()) m Q X := by
  obtain ⟨bs, R, hLen, hnw, hm, hQ⟩ := h
  dsimp only [Func.wp, elabAigCheckBytesFn]
  t_wp_unfold
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hGe32 => ?_⟩
  have hLen32 : 32 ≤ bs.length := by
    have := ult_false_iff.mp hGe32; rw [hLen] at this; exact this
  refine wp_call_rd32_imm hnw (by change 4 * 0 + 4 ≤ bs.length; omega) hm ?_
  t_wp_unfold
  refine ⟨fun hMag => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hMagEq : rdWord bs 0 = elabAigMagic := by
    have h0 := congrArg BitVec.toNat hMag
    rw [bv64_ofNat_rdWord_toNat] at h0; exact h0
  refine wp_call_rd32_imm hnw (by change 4 * 1 + 4 ≤ bs.length; omega) hm ?_
  t_wp_unfold
  refine ⟨fun hVer => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hVerEq : rdWord bs 1 = elabAigVersion := by
    have h0 := congrArg BitVec.toNat hVer
    rw [bv64_ofNat_rdWord_toNat] at h0; exact h0
  refine wp_call_rd32_imm hnw (by change 4 * 2 + 4 ≤ bs.length; omega) hm ?_
  refine wp_call_rd32_imm hnw (by change 4 * 3 + 4 ≤ bs.length; omega) hm ?_
  refine wp_call_rd32_imm hnw (by change 4 * 4 + 4 ≤ bs.length; omega) hm ?_
  refine wp_call_rd32_imm hnw (by change 4 * 5 + 4 ≤ bs.length; omega) hm ?_
  refine wp_call_rd32_imm hnw (by change 4 * 6 + 4 ≤ bs.length; omega) hm ?_
  refine wp_call_rd32_imm hnw (by change 4 * 7 + 4 ≤ bs.length; omega) hm ?_
  t_wp_unfold
  have hB2 := rdWord_lt_pow32 bs 2
  have hB3 := rdWord_lt_pow32 bs 3
  have hB4 := rdWord_lt_pow32 bs 4
  have hB5 := rdWord_lt_pow32 bs 5
  have hB6 := rdWord_lt_pow32 bs 6
  have hB7 := rdWord_lt_pow32 bs 7
  generalize hN2 : BitVec.ofNat 64 (rdWord bs 2) = numNets
  generalize hN3 : BitVec.ofNat 64 (rdWord bs 3) = nPi
  generalize hN4 : BitVec.ofNat 64 (rdWord bs 4) = nFlop
  generalize hN5 : BitVec.ofNat 64 (rdWord bs 5) = nPo
  generalize hN6 : BitVec.ofNat 64 (rdWord bs 6) = nAnd
  generalize hN7 : BitVec.ofNat 64 (rdWord bs 7) = nOp
  have hT2 : numNets.toNat = rdWord bs 2 := by rw [← hN2]; exact bv64_ofNat_rdWord_toNat bs 2
  have hT3 : nPi.toNat = rdWord bs 3 := by rw [← hN3]; exact bv64_ofNat_rdWord_toNat bs 3
  have hT4 : nFlop.toNat = rdWord bs 4 := by rw [← hN4]; exact bv64_ofNat_rdWord_toNat bs 4
  have hT5 : nPo.toNat = rdWord bs 5 := by rw [← hN5]; exact bv64_ofNat_rdWord_toNat bs 5
  have hT6 : nAnd.toNat = rdWord bs 6 := by rw [← hN6]; exact bv64_ofNat_rdWord_toNat bs 6
  have hT7 : nOp.toNat = rdWord bs 7 := by rw [← hN7]; exact bv64_ofNat_rdWord_toNat bs 7
  have hV0 : (nPi + nFlop).toNat = rdWord bs 3 + rdWord bs 4 :=
    bv64_add_toNat _ _ (by omega) |>.trans (by rw [hT3, hT4])
  have hV1 : (nPi + nFlop + 1).toNat = rdWord bs 3 + rdWord bs 4 + 1 :=
    bv64_add1 _ (by rw [hV0]; omega) |>.trans (by rw [hV0])
  have hVTot : (nPi + nFlop + 1 + nAnd).toNat = rdWord bs 3 + rdWord bs 4 + 1 + rdWord bs 6 :=
    bv64_add_toNat _ _ (by rw [hV1, hT6]; omega) |>.trans (by rw [hV1, hT6])
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hVSmall => ?_⟩
  have hMaxVar : rdWord bs 3 + rdWord bs 4 + 1 + rdWord bs 6 ≤ elabAigMaxVar := by
    have := ult_false_iff.mp hVSmall
    rw [hVTot] at this; exact this
  have hNAnd2 : (nAnd <<< (1 : Nat)).toNat = 2 * rdWord bs 6 := by
    rw [bv64_shl1 _ (by omega), hT6]
  have hON : ((nAnd <<< (1 : Nat)) + 8).toNat = offNet (rdWord bs 6) := by
    rw [bv64_add8 _ (by rw [hNAnd2]; omega), hNAnd2]; unfold offNet; omega
  have hOP : (((nAnd <<< (1 : Nat)) + 8) + numNets).toNat =
      offPi (rdWord bs 6) (rdWord bs 2) := by
    rw [bv64_add_toNat _ _ (by rw [hON, hT2]; unfold offNet; omega), hON, hT2]; rfl
  have hOF : ((((nAnd <<< (1 : Nat)) + 8) + numNets) + nPi).toNat =
      offFlop (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) := by
    rw [bv64_add_toNat _ _ (by rw [hOP, hT3]; unfold offPi offNet; omega), hOP, hT3]; rfl
  have hFl3 : (nFlop * 3).toNat = 3 * rdWord bs 4 := by
    rw [bv64_mul3 nFlop (by omega), hT4]
  have hOO : (((((nAnd <<< (1 : Nat)) + 8) + numNets) + nPi) + nFlop * 3).toNat =
      offPo (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) := by
    rw [bv64_add_toNat _ _ (by rw [hOF, hFl3]; unfold offFlop offPi offNet; omega), hOF, hFl3]; rfl
  have hPo2 : (nPo <<< (1 : Nat)).toNat = 2 * rdWord bs 5 := by
    rw [bv64_shl1 _ (by omega), hT5]
  have hOOp : ((((((nAnd <<< (1 : Nat)) + 8) + numNets) + nPi) + nFlop * 3) +
      (nPo <<< (1 : Nat))).toNat =
      offOp (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) (rdWord bs 5) := by
    rw [bv64_add_toNat _ _ (by rw [hOO, hPo2]; unfold offPo offFlop offPi offNet; omega),
        hOO, hPo2]; rfl
  have hOp4 : (nOp <<< (2 : Nat)).toNat = 4 * rdWord bs 7 := by
    rw [bv64_shl2 _ (by omega), hT7]
  have hTotW : (((((((nAnd <<< (1 : Nat)) + 8) + numNets) + nPi) + nFlop * 3) +
      (nPo <<< (1 : Nat))) + (nOp <<< (2 : Nat))).toNat =
      elabAigTotalWords (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) (rdWord bs 5)
        (rdWord bs 6) (rdWord bs 7) := by
    rw [bv64_add_toNat _ _ (by rw [hOOp, hOp4]; unfold offOp offPo offFlop offPi offNet; omega),
        hOOp, hOp4]
    unfold elabAigTotalWords offOp offPo offFlop offPi offNet; omega
  have hTotB : ((((((((nAnd <<< (1 : Nat)) + 8) + numNets) + nPi) + nFlop * 3) +
      (nPo <<< (1 : Nat))) + (nOp <<< (2 : Nat))) <<< (2 : Nat)).toNat =
      4 * elabAigTotalWords (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) (rdWord bs 5)
        (rdWord bs 6) (rdWord bs 7) := by
    rw [bv64_shl2 _ (by rw [hTotW]; unfold elabAigTotalWords; omega), hTotW]
  refine ⟨fun hLenEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hBsLen : bs.length = 4 * elabAigTotalWords (rdWord bs 2) (rdWord bs 3) (rdWord bs 4)
      (rdWord bs 5) (rdWord bs 6) (rdWord bs 7) := by
    have := congrArg BitVec.toNat hLenEq
    rw [hLen, hTotB] at this; exact this
  have hBaseLits : ((nPi + nFlop + 1) <<< (1 : Nat)).toNat =
      2 * (rdWord bs 3 + rdWord bs 4 + 1) := by
    rw [bv64_shl1 _ (by rw [hV1]; omega), hV1]
  have hMaxLit : (((nPi + nFlop + 1) <<< (1 : Nat)) + (nAnd <<< (1 : Nat))).toNat =
      2 * (rdWord bs 3 + rdWord bs 4 + 1) + 2 * rdWord bs 6 := by
    rw [bv64_add_toNat _ _ (by rw [hBaseLits, hNAnd2]; omega), hBaseLits, hNAnd2]
  -- Call section 1: ands
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨bs, R, hnw,
    by rw [hT6, hBsLen]; unfold offAnds elabAigTotalWords; omega,
    by rw [hBaseLits, hT6]; omega, hm, fun r1 hr1 => ?_⟩
  t_wp_unfold
  refine ⟨fun hb1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS1 : checkAndsSection bs (2 * (rdWord bs 3 + rdWord bs 4 + 1)) (rdWord bs 6) = true := by
    have := hr1 hb1; rwa [hBaseLits, hT6] at this
  -- Call section 2: nets
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨bs, R, hnw,
    by rw [hON, hT2, hBsLen]; unfold offNet elabAigTotalWords; omega,
    hm, fun r2 hr2 => ?_⟩
  t_wp_unfold
  refine ⟨fun hb2 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS2 : checkNetsSection bs (offNet (rdWord bs 6)) (rdWord bs 2)
      (2 * (rdWord bs 3 + rdWord bs 4 + 1) + 2 * rdWord bs 6) = true := by
    have := hr2 hb2; rwa [hON, hT2, hMaxLit] at this
  -- Call section 3: pis
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨bs, R, hnw,
    by rw [hON, hT2, hBsLen]; unfold offNet elabAigTotalWords; omega,
    by rw [hOP, hT3, hBsLen]; unfold offPi offNet elabAigTotalWords; omega,
    by rw [hT3]; omega, hm, fun r3 hr3 => ?_⟩
  t_wp_unfold
  refine ⟨fun hb3 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS3 : checkPisSection bs (offNet (rdWord bs 6))
      (offPi (rdWord bs 6) (rdWord bs 2)) (rdWord bs 2) (rdWord bs 3) = true := by
    have := hr3 hb3; rwa [hON, hOP, hT2, hT3] at this
  -- Call section 4: flops
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨bs, R, hnw,
    by rw [hON, hT2, hBsLen]; unfold offNet elabAigTotalWords; omega,
    by rw [hOF, hT4, hBsLen]; unfold offFlop offPi offNet elabAigTotalWords; omega,
    by rw [hT3, hT4]; omega, hm, fun r4 hr4 => ?_⟩
  t_wp_unfold
  refine ⟨fun hb4 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS4 : checkFlopsSection bs (offNet (rdWord bs 6))
      (offFlop (rdWord bs 6) (rdWord bs 2) (rdWord bs 3))
      (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) = true := by
    have := hr4 hb4; rwa [hON, hOF, hT2, hT3, hT4] at this
  -- Call section 5: pos
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨bs, R, hnw,
    by rw [hON, hT2, hBsLen]; unfold offNet elabAigTotalWords; omega,
    by rw [hOO, hT5, hBsLen]; unfold offPo offFlop offPi offNet elabAigTotalWords; omega,
    hm, fun r5 hr5 => ?_⟩
  t_wp_unfold
  refine ⟨fun hb5 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS5 : checkPosSection bs (offNet (rdWord bs 6))
      (offPo (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4))
      (rdWord bs 2) (rdWord bs 5) = true := by
    have := hr5 hb5; rwa [hON, hOO, hT2, hT5] at this
  -- Call section 6: ops
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨bs, R, hnw,
    by rw [hT6, hT2, hBsLen]; unfold offNet elabAigTotalWords; omega,
    by rw [hOOp, hT7, hBsLen]; unfold offOp offPo offFlop offPi offNet elabAigTotalWords; omega,
    by rw [hBaseLits, hT6]; omega, hm, fun r6 hr6 => ?_⟩
  t_wp_unfold
  refine hQ r6 fun h1 => ?_
  have hS6 : checkOpsSection bs (2 * (rdWord bs 3 + rdWord bs 4 + 1)) (rdWord bs 6)
      (offNet (rdWord bs 6))
      (offOp (rdWord bs 6) (rdWord bs 2) (rdWord bs 3) (rdWord bs 4) (rdWord bs 5))
      (rdWord bs 2) (rdWord bs 7) = true := by
    have := hr6 (by rw [h1]; decide)
    rwa [hBaseLits, hT6, hOOp, hT2, hT7] at this
  unfold checkElabAigWire
  simp [hMagEq, hVerEq, hBsLen, Nat.not_lt.mpr hMaxVar,
        hS1, hS2, hS3, hS4, hS5, hS6]
  unfold elabAigTotalWords; omega

/-! ## 4. Base `9`-Function `Wf` & WP Bundles (Composed into `elabAigMod_ok`) -/

/-- Well-formedness of all `9` base `ELAG` v1 functions (`<= std3`). -/
theorem elabAigBase_wf : ∀ f ∈ elabAigBaseFns, f.Wf := by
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

/-- WP soundness of all `9` base `ELAG` v1 functions under `elabAigEnv` (`<= std3`). -/
theorem elabAigBase_wp : ∀ f ∈ elabAigBaseFns, ∀ xs m Q X,
    elabAigEnv f.name f.as f.rs xs m Q X → Func.wp elabAigEnv f.body xs m Q X := by
  intro f hf xs m Q X hc
  simp only [elabAigBaseFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases xs with ⟨a, b, ⟨⟩⟩; exact elabAigRd32_wp _ a b m Q X hc
  · rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; exact elabAigCheckAnd_wp a b c d e g m Q X hc
  · rcases xs with ⟨a, b, c, ⟨⟩⟩; exact elabAigCheckAnds_wp a b c m Q X hc
  · rcases xs with ⟨a, b, c, d, ⟨⟩⟩; exact elabAigCheckNets_wp a b c d m Q X hc
  · rcases xs with ⟨a, b, c, d, e, ⟨⟩⟩; exact elabAigCheckPis_wp a b c d e m Q X hc
  · rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; exact elabAigCheckFlops_wp a b c d e g m Q X hc
  · rcases xs with ⟨a, b, c, d, e, ⟨⟩⟩; exact elabAigCheckPos_wp a b c d e m Q X hc
  · rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; exact elabAigCheckOps_wp a b c d e g m Q X hc
  · rcases xs with ⟨a, b, ⟨⟩⟩; exact elabAigCheckBytes_wp a b m Q X hc

end

end LeanQbe.T.Examples.Cec.ElabAigNative
