/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Dag.Typing
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Solver
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeBridge
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.TypingTables
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.TypingBridge
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtBridge
import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import Init.Omega

/-!
# Mode-Parameterized Byte-to-`DagView` Projections & Table Inversions
  (`Cpc.CheckCore.Proofs.DagProj`)

Pure `<= std3` byte-projection and `RawDagCtx` table-inversion lemmas shared across all `Rules` and
`SubDispatch` FrameCalc WP proof modules (`0` `Model`/`Eval` imports for fast LSP startup):

1. Inverse section projections from `splitIn0` and `decodeCert` for `SORT ‖ SORTX`, `SYM ‖ SYMX`,
   `POOL ‖ POOLX` (`poolForNode`), `LIT ‖ LITX` (`litsForNode`), `PROB.DT`, and `CERT.AUX`.
2. `auxRd32` / `auxRd64` byte-offset algebra (`auxRd32_drop`, `auxRd64_drop`,
   `auxRd32_eq_u32AtBytes`, `auxRd64_eq_u64AtByteOff`).
3. Mode-parameterized `validateDagTablesMode?_inv`, `extSortPack` ↔ `rawNodeSpack` correspondence,
   per-node child/pool/lit/sym bounds under `RawDagCtx`, and `RawDagCtx` constructors from both
   Phase-1 `RawCertTablesValid` and Sundance `RawCertTablesValidMode 7#64`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs

open LeanQbe.T.FC
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

/-! ## 1. `auxRd32` / `auxRd64` Byte-Offset Lemmas -/

public theorem auxRd32_lt (bs : List UInt8) (off : Nat) : (auxRd32 bs off).toNat < 2 ^ 32 := by
  unfold auxRd32
  have h0 : (bs.getD off 0).toNat < 256 := (bs.getD off 0).toBitVec.isLt
  have h1 : (bs.getD (off + 1) 0).toNat < 256 := (bs.getD (off + 1) 0).toBitVec.isLt
  have h2 : (bs.getD (off + 2) 0).toNat < 256 := (bs.getD (off + 2) 0).toBitVec.isLt
  have h3 : (bs.getD (off + 3) 0).toNat < 256 := (bs.getD (off + 3) 0).toBitVec.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

public theorem auxRd32_drop (bs : List UInt8) (a b : Nat) :
    auxRd32 (bs.drop a) b = auxRd32 bs (a + b) := by
  have hgd : ∀ k, (bs.drop a).getD k 0 = bs.getD (a + k) 0 := by
    intro k
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  unfold auxRd32
  rw [hgd b, hgd (b + 1), hgd (b + 2), hgd (b + 3)]
  simp only [Nat.add_assoc]

public theorem auxRd64_drop (bs : List UInt8) (a b : Nat) :
    auxRd64 (bs.drop a) b = auxRd64 bs (a + b) := by
  unfold auxRd64
  rw [auxRd32_drop, auxRd32_drop, Nat.add_assoc]

public theorem auxRd32_take {bs : List UInt8} {off n : Nat} (h : off + 4 ≤ n) :
    auxRd32 (bs.take n) off = auxRd32 bs off := by
  have hgd : ∀ k < n, (bs.take n).getD k 0 = bs.getD k 0 := by
    intro k hk
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
  unfold auxRd32
  rw [hgd off (by omega), hgd (off + 1) (by omega),
      hgd (off + 2) (by omega), hgd (off + 3) (by omega)]

public theorem auxRd64_take {bs : List UInt8} {off n : Nat} (h : off + 8 ≤ n) :
    auxRd64 (bs.take n) off = auxRd64 bs off := by
  unfold auxRd64
  rw [auxRd32_take (by omega), auxRd32_take (by omega)]

public theorem auxRd32_eq_u32AtBytes (bs : List UInt8) (w : Nat) :
    (auxRd32 bs (4 * w)).toNat = u32AtBytes bs w := by
  unfold auxRd32 u32AtBytes BytesU32.u32OfBytesLE
  have h0 := (bs.getD (4 * w) 0).toNat_lt
  have h1 := (bs.getD (4 * w + 1) 0).toNat_lt
  have h2 := (bs.getD (4 * w + 2) 0).toNat_lt
  have h3 := (bs.getD (4 * w + 3) 0).toNat_lt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## 2. Inverse Section Projections (`SYM`, `POOL`, `LIT`, `DT`, `AUX`) -/

private theorem encodeChunksSpec_len_loc {α : Type} (k : Nat) (enc : α → List UInt8) :
    ∀ (xs : List α), (∀ x ∈ xs, (enc x).length = k) →
      (encodeChunksSpec enc xs).length = xs.length * k
  | [], _ => by simp [encodeChunksSpec]
  | x :: xs, h => by
    simp only [encodeChunksSpec, List.length_append, h x (List.mem_cons_self ..),
      encodeChunksSpec_len_loc k enc xs (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem encodeAlignedChunks_len_loc {α : Type} (k : Nat) (enc : α → List UInt8)
    (xs : List α) (h : ∀ x ∈ xs, (enc x).length = k) :
    (encodeAlignedChunks k enc xs).length = Wire.align8 (xs.length * k) := by
  unfold encodeAlignedChunks zeroPadBytes pad8Count
  rw [List.length_append, encodeChunks_eq_spec, encodeChunksSpec_len_loc k enc xs h,
    List.length_replicate]
  have := le_align8_self (xs.length * k)
  omega

private theorem encodeChunksSpec_slice_loc {α : Type} (k : Nat) (enc : α → List UInt8) :
    ∀ (xs : List α) (rest : List UInt8) (i : Nat) (hi : i < xs.length),
      (∀ x ∈ xs, (enc x).length = k) →
      (((encodeChunksSpec enc xs ++ rest).drop (i * k)).take k) = enc (xs[i]'hi)
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, rest, 0, _, h => by
    simp only [encodeChunksSpec, Nat.zero_mul, List.drop_zero, List.append_assoc,
      List.getElem_cons_zero]
    exact List.take_left' (h x (List.mem_cons_self ..))
  | x :: xs, rest, i + 1, hi, h => by
    simp only [encodeChunksSpec, List.append_assoc, List.getElem_cons_succ]
    have hxLen : (enc x).length = k := h x (List.mem_cons_self ..)
    have hmul : (i + 1) * k = k + i * k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul, ← List.drop_drop, List.drop_left' hxLen]
    exact encodeChunksSpec_slice_loc k enc xs rest i (Nat.lt_of_succ_lt_succ hi)
      (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem encodeAlignedChunks_slice_loc {α : Type} (k : Nat) (enc : α → List UInt8)
    (xs : List α) (rest : List UInt8) {i : Nat} (hi : i < xs.length)
    (h : ∀ x ∈ xs, (enc x).length = k) :
    (((encodeAlignedChunks k enc xs ++ rest).drop (i * k)).take k) = enc (xs[i]'hi) := by
  unfold encodeAlignedChunks
  rw [List.append_assoc, encodeChunks_eq_spec]
  exact encodeChunksSpec_slice_loc k enc xs _ i hi h

private theorem drop_add_left_loc {α : Type} {a b : List α} {k m : Nat} (ha : a.length = k) :
    (a ++ b).drop (k + m) = b.drop m := by
  rw [← List.drop_drop, List.drop_left' ha]

private theorem u32ToBytesLE_len_loc (x : UInt32) : (u32ToBytesLE x).length = 4 := rfl
private theorem u64ToBytesLE_len_loc (x : UInt64) : (u64ToBytesLE x).length = 8 := rfl

private theorem probHdr_words_len (h : ProbHeader) :
    (encodeChunks u32ToBytesLE h.toWords.toList).length = 64 := by
  have heq : h.toWords.toList.length = 16 := by cases h; rfl
  rw [encodeChunks_eq_spec,
    encodeChunksSpec_len_loc 4 u32ToBytesLE _ (fun x _ => u32ToBytesLE_len_loc x),
    heq]

private theorem certHdr_words_len (h : CertHeader) :
    (encodeChunks u32ToBytesLE h.toWords.toList).length = 64 := by
  have heq : h.toWords.toList.length = 16 := by cases h; rfl
  rw [encodeChunks_eq_spec,
    encodeChunksSpec_len_loc 4 u32ToBytesLE _ (fun x _ => u32ToBytesLE_len_loc x),
    heq]

/-- Full section-drop equations for `PROB` from `splitIn0 in0 = some (p, rom)`. -/
public theorem prob_all_section_drops {in0 : List UInt8} {p : Prob} {rom : List UInt8}
    (hd : splitIn0 in0 = some (p, rom)) :
    let lay := p.header.layout
    p.WellFramed ∧
    in0.drop lay.symOff =
      encodeAlignedChunks recordBytes SymRec.toBytesLE p.syms.toList ++
      (encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++
       encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom) ∧
    in0.drop lay.poolOff =
      encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++
      (encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom) ∧
    in0.drop lay.litOff =
      encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
      (encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom) ∧
    in0.drop lay.dtOff =
      encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom := by
  dsimp only
  rcases eq_append_of_splitIn0 hd with ⟨hwf, _, hcat⟩
  have hwf' := hwf
  unfold Prob.WellFramed Prob.wellFramedB at hwf'
  simp only [Bool.and_eq_true, beq_iff_eq] at hwf'
  rcases hwf' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hsorts⟩, hsyms⟩, hnodes⟩, hpool⟩, hlits⟩,
    hasserts⟩, hlemmas⟩, _⟩, _⟩, _⟩
  have hhdrLen : (encodeChunks u32ToBytesLE p.header.toWords.toList).length = 64 :=
    probHdr_words_len p.header
  have hsLen : (encodeAlignedChunks recordBytes SortRec.toBytesLE p.sorts.toList).length =
      Wire.align8 (p.header.nSorts.toNat * recordBytes) := by
    rw [encodeAlignedChunks_len_loc _ _ _ (fun r _ => SortRec.toBytesLE_length r),
      Array.length_toList, hsorts]
  have hyLen : (encodeAlignedChunks recordBytes SymRec.toBytesLE p.syms.toList).length =
      Wire.align8 (p.header.nSyms.toNat * recordBytes) := by
    rw [encodeAlignedChunks_len_loc _ _ _ (fun r _ => SymRec.toBytesLE_length r),
      Array.length_toList, hsyms]
  have hnLen : (encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList).length =
      Wire.align8 (p.header.nNodes.toNat * recordBytes) := by
    rw [encodeAlignedChunks_len_loc _ _ _ (fun r _ => NodeRec.toBytesLE_length r),
      Array.length_toList, hnodes]
  have hpLen : (encodeAlignedChunks 4 u32ToBytesLE p.pool.toList).length =
      Wire.align8 (p.header.nPool.toNat * 4) := by
    rw [encodeAlignedChunks_len_loc _ _ _ (fun x _ => u32ToBytesLE_len_loc x),
      Array.length_toList, hpool]
  have hlLen : (encodeAlignedChunks 8 u64ToBytesLE p.lits.toList).length =
      Wire.align8 (p.header.nLit.toNat * 8) := by
    rw [encodeAlignedChunks_len_loc _ _ _ (fun x _ => u64ToBytesLE_len_loc x),
      Array.length_toList, hlits]
  have haLen : (encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList).length =
      Wire.align8 (p.header.nAsserts.toNat * 4) := by
    rw [encodeAlignedChunks_len_loc _ _ _ (fun x _ => u32ToBytesLE_len_loc x),
      Array.length_toList, hasserts]
  have hlmLen : (encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList).length =
      Wire.align8 (p.header.nLemmas.toNat * 4) := by
    rw [encodeAlignedChunks_len_loc _ _ _ (fun x _ => u32ToBytesLE_len_loc x),
      Array.length_toList, hlemmas]
  have hsymOff : p.header.layout.symOff = 64 + Wire.align8 (p.header.nSorts.toNat * recordBytes) :=
    align8_add_of_mod8 (by decide) _
  have hnodeOff : p.header.layout.nodeOff =
      p.header.layout.symOff + Wire.align8 (p.header.nSyms.toNat * recordBytes) :=
    align8_add_of_mod8 (Wire.align8_mod _) _
  have hpoolOff : p.header.layout.poolOff =
      p.header.layout.nodeOff + Wire.align8 (p.header.nNodes.toNat * recordBytes) :=
    align8_add_of_mod8 (Wire.align8_mod _) _
  have hlitOff : p.header.layout.litOff =
      p.header.layout.poolOff + Wire.align8 (p.header.nPool.toNat * 4) :=
    align8_add_of_mod8 (Wire.align8_mod _) _
  have hassOff : p.header.layout.assertOff =
      p.header.layout.litOff + Wire.align8 (p.header.nLit.toNat * 8) :=
    align8_add_of_mod8 (Wire.align8_mod _) _
  have hlemOff : p.header.layout.lemmaOff =
      p.header.layout.assertOff + Wire.align8 (p.header.nAsserts.toNat * 4) :=
    align8_add_of_mod8 (Wire.align8_mod _) _
  have hdtOff : p.header.layout.dtOff =
      p.header.layout.lemmaOff + Wire.align8 (p.header.nLemmas.toNat * 4) :=
    align8_add_of_mod8 (Wire.align8_mod _) _
  have hsymDrop : in0.drop p.header.layout.symOff =
      encodeAlignedChunks recordBytes SymRec.toBytesLE p.syms.toList ++
      (encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++
       encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom) := by
    rw [← hcat, hsymOff]
    unfold Prob.toBytes
    simp only [List.append_assoc]
    rw [drop_add_left_loc hhdrLen, List.drop_left' hsLen]
  have hpoolDrop : in0.drop p.header.layout.poolOff =
      encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++
      (encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom) := by
    have hoff : p.header.layout.poolOff =
        p.header.layout.symOff +
          (Wire.align8 (p.header.nSyms.toNat * recordBytes) +
           Wire.align8 (p.header.nNodes.toNat * recordBytes)) := by
      rw [hpoolOff, hnodeOff]; omega
    rw [hoff, ← List.drop_drop, hsymDrop]
    simp only [List.append_assoc]
    rw [drop_add_left_loc hyLen, List.drop_left' hnLen]
  have hlitDrop : in0.drop p.header.layout.litOff =
      encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
      (encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom) := by
    rw [hlitOff, ← List.drop_drop, hpoolDrop]
    simp only [List.append_assoc, List.drop_left' hpLen]
  have hdtDrop : in0.drop p.header.layout.dtOff =
      encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom := by
    have hoff : p.header.layout.dtOff =
        p.header.layout.litOff +
          (Wire.align8 (p.header.nLit.toNat * 8) +
           (Wire.align8 (p.header.nAsserts.toNat * 4) +
            Wire.align8 (p.header.nLemmas.toNat * 4))) := by
      rw [hdtOff, hlemOff, hassOff]; omega
    rw [hoff, ← List.drop_drop, hlitDrop]
    simp only [List.append_assoc]
    rw [drop_add_left_loc hlLen, drop_add_left_loc haLen, List.drop_left' hlmLen]
  exact ⟨hwf, hsymDrop, hpoolDrop, hlitDrop, hdtDrop⟩

/-- Full section-drop equations for `CERT` from `decodeCert cert = some c`. -/
public theorem cert_all_section_drops {cert : List UInt8} {c : Cert}
    (hc : decodeCert cert = some c) :
    let lay := c.header.layout
    c.WellFramed ∧
    cert.drop lay.symXOff =
      encodeAlignedChunks recordBytes SymRec.toBytesLE c.symsX.toList ++
      (encodeAlignedChunks recordBytes NodeRec.toBytesLE c.nodesX.toList ++
       encodeAlignedChunks 4 u32ToBytesLE c.poolX.toList ++
       encodeAlignedChunks 8 u64ToBytesLE c.litsX.toList ++
       encodeAlignedChunks 4 u32ToBytesLE (encodeSteps c.steps.toList) ++
       (c.aux ++ zeroPadBytes c.aux.length)) ∧
    cert.drop lay.poolXOff =
      encodeAlignedChunks 4 u32ToBytesLE c.poolX.toList ++
      (encodeAlignedChunks 8 u64ToBytesLE c.litsX.toList ++
       encodeAlignedChunks 4 u32ToBytesLE (encodeSteps c.steps.toList) ++
       (c.aux ++ zeroPadBytes c.aux.length)) ∧
    cert.drop lay.litXOff =
      encodeAlignedChunks 8 u64ToBytesLE c.litsX.toList ++
      (encodeAlignedChunks 4 u32ToBytesLE (encodeSteps c.steps.toList) ++
       (c.aux ++ zeroPadBytes c.aux.length)) ∧
    cert.drop lay.auxOff = c.aux ++ zeroPadBytes c.aux.length := by
  dsimp only
  rcases toBytes_of_decodeCert hc with ⟨hcat, hwf⟩
  have hwf' := hwf
  unfold Cert.WellFramed Cert.wellFramedB at hwf'
  simp only [Bool.and_eq_true, beq_iff_eq] at hwf'
  rcases hwf' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hsortsC⟩, hsymsC⟩, hnodesC⟩, hpoolC⟩,
    hlitsC⟩, _⟩, hstepWs⟩, _⟩, _⟩, _⟩
  have hhdrLen : (encodeChunks u32ToBytesLE c.header.toWords.toList).length = 64 :=
    certHdr_words_len c.header
  have hsLen : (encodeAlignedChunks recordBytes SortRec.toBytesLE c.sortsX.toList).length =
      Wire.align8 (c.header.nSortsX.toNat * recordBytes) := by
    rw [encodeAlignedChunks_len_loc _ _ _ (fun r _ => SortRec.toBytesLE_length r),
      Array.length_toList, hsortsC]
  have hyLen : (encodeAlignedChunks recordBytes SymRec.toBytesLE c.symsX.toList).length =
      Wire.align8 (c.header.nSymsX.toNat * recordBytes) := by
    rw [encodeAlignedChunks_len_loc _ _ _ (fun r _ => SymRec.toBytesLE_length r),
      Array.length_toList, hsymsC]
  have hnLen : (encodeAlignedChunks recordBytes NodeRec.toBytesLE c.nodesX.toList).length =
      Wire.align8 (c.header.nNodesX.toNat * recordBytes) := by
    rw [encodeAlignedChunks_len_loc _ _ _ (fun r _ => NodeRec.toBytesLE_length r),
      Array.length_toList, hnodesC]
  have hpLen : (encodeAlignedChunks 4 u32ToBytesLE c.poolX.toList).length =
      Wire.align8 (c.header.nPoolX.toNat * 4) := by
    rw [encodeAlignedChunks_len_loc _ _ _ (fun x _ => u32ToBytesLE_len_loc x),
      Array.length_toList, hpoolC]
  have hlLen : (encodeAlignedChunks 8 u64ToBytesLE c.litsX.toList).length =
      Wire.align8 (c.header.nLitX.toNat * 8) := by
    rw [encodeAlignedChunks_len_loc _ _ _ (fun x _ => u64ToBytesLE_len_loc x),
      Array.length_toList, hlitsC]
  have hstLen : (encodeAlignedChunks 4 u32ToBytesLE (encodeSteps c.steps.toList)).length =
      Wire.align8 (c.header.stepWords.toNat * 4) := by
    rw [encodeAlignedChunks_len_loc _ _ _ (fun x _ => u32ToBytesLE_len_loc x), hstepWs]
  have hsymOff : c.header.layout.symXOff =
      64 + Wire.align8 (c.header.nSortsX.toNat * recordBytes) :=
    align8_add_of_mod8 (by decide) _
  have hnodeOff : c.header.layout.nodeXOff =
      c.header.layout.symXOff + Wire.align8 (c.header.nSymsX.toNat * recordBytes) :=
    align8_add_of_mod8 (Wire.align8_mod _) _
  have hpoolOff : c.header.layout.poolXOff =
      c.header.layout.nodeXOff + Wire.align8 (c.header.nNodesX.toNat * recordBytes) :=
    align8_add_of_mod8 (Wire.align8_mod _) _
  have hlitOff : c.header.layout.litXOff =
      c.header.layout.poolXOff + Wire.align8 (c.header.nPoolX.toNat * 4) :=
    align8_add_of_mod8 (Wire.align8_mod _) _
  have hstepOff : c.header.layout.stepOff =
      c.header.layout.litXOff + Wire.align8 (c.header.nLitX.toNat * 8) :=
    align8_add_of_mod8 (Wire.align8_mod _) _
  have hauxOff : c.header.layout.auxOff =
      c.header.layout.stepOff + Wire.align8 (c.header.stepWords.toNat * 4) :=
    align8_add_of_mod8 (Wire.align8_mod _) _
  have hsymDrop : cert.drop c.header.layout.symXOff =
      encodeAlignedChunks recordBytes SymRec.toBytesLE c.symsX.toList ++
      (encodeAlignedChunks recordBytes NodeRec.toBytesLE c.nodesX.toList ++
       encodeAlignedChunks 4 u32ToBytesLE c.poolX.toList ++
       encodeAlignedChunks 8 u64ToBytesLE c.litsX.toList ++
       encodeAlignedChunks 4 u32ToBytesLE (encodeSteps c.steps.toList) ++
       (c.aux ++ zeroPadBytes c.aux.length)) := by
    rw [← hcat, hsymOff]
    unfold Cert.toBytes
    simp only [List.append_assoc]
    rw [drop_add_left_loc hhdrLen, List.drop_left' hsLen]
  have hpoolDrop : cert.drop c.header.layout.poolXOff =
      encodeAlignedChunks 4 u32ToBytesLE c.poolX.toList ++
      (encodeAlignedChunks 8 u64ToBytesLE c.litsX.toList ++
       encodeAlignedChunks 4 u32ToBytesLE (encodeSteps c.steps.toList) ++
       (c.aux ++ zeroPadBytes c.aux.length)) := by
    have hoff : c.header.layout.poolXOff =
        c.header.layout.symXOff +
          (Wire.align8 (c.header.nSymsX.toNat * recordBytes) +
           Wire.align8 (c.header.nNodesX.toNat * recordBytes)) := by
      rw [hpoolOff, hnodeOff]; omega
    rw [hoff, ← List.drop_drop, hsymDrop]
    simp only [List.append_assoc]
    rw [drop_add_left_loc hyLen, List.drop_left' hnLen]
  have hlitDrop : cert.drop c.header.layout.litXOff =
      encodeAlignedChunks 8 u64ToBytesLE c.litsX.toList ++
      (encodeAlignedChunks 4 u32ToBytesLE (encodeSteps c.steps.toList) ++
       (c.aux ++ zeroPadBytes c.aux.length)) := by
    rw [hlitOff, ← List.drop_drop, hpoolDrop]
    simp only [List.append_assoc, List.drop_left' hpLen]
  have hauxDrop : cert.drop c.header.layout.auxOff = c.aux ++ zeroPadBytes c.aux.length := by
    have hoff : c.header.layout.auxOff =
        c.header.layout.litXOff +
          (Wire.align8 (c.header.nLitX.toNat * 8) +
           Wire.align8 (c.header.stepWords.toNat * 4)) := by
      rw [hauxOff, hstepOff]; omega
    rw [hoff, ← List.drop_drop, hlitDrop, drop_add_left_loc hlLen, List.drop_left' hstLen]
  exact ⟨hwf, hsymDrop, hpoolDrop, hlitDrop, hauxDrop⟩

public theorem rawSymRec_toWire?_of_decode {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert}
    (hp : splitIn0 in0 = some (p, rom))
    (hc : decodeCert cert = some c)
    {sid : Nat} (hsid : sid < p.syms.size + c.symsX.size) :
    (rawSymRec in0 cert sid).toWire? = ({ prob := p, cert := c } : DagView).symRec? sid := by
  have hpHdr := (probHeader_of_splitIn0 hp).1
  have hcHdr := (certHeader_of_decodeCert hc).1
  rcases prob_all_section_drops hp with ⟨hpWf, hpSymDrop, _, _, _⟩
  rcases cert_all_section_drops hc with ⟨hcWf, hcSymDrop, _, _, _⟩
  unfold Prob.WellFramed Prob.wellFramedB at hpWf
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpWf
  rcases hpWf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hsymsP⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, harP⟩
  unfold Cert.WellFramed Cert.wellFramedB at hcWf
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcWf
  rcases hcWf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, harC⟩, _⟩
  unfold rawSymRec DagView.symRec?
  dsimp only
  rw [← hpHdr, ← hcHdr, ← hsymsP]
  by_cases hlt : sid < p.syms.size
  · simp only [hlt, ↓reduceIte, ↓reduceDIte]
    have hsoff : p.header.layout.symOff = 64 + 16 * p.header.nSorts.toNat := by
      dsimp only [ProbHeader.layout, probHeaderBytes, recordBytes]
      unfold Wire.align8; omega
    have hoffEq : 64 + 16 * (p.header.nSorts.toNat + sid) =
        p.header.layout.symOff + sid * 16 := by omega
    rw [hoffEq]
    have hslice : ((in0.drop (p.header.layout.symOff + sid * 16)).take 16) =
        p.syms[sid].toBytesLE := by
      rw [← List.drop_drop, hpSymDrop]
      have hltL : sid < p.syms.toList.length := by simpa using hlt
      rw [show recordBytes = 16 from rfl, List.append_assoc,
        encodeAlignedChunks_slice_loc 16 SymRec.toBytesLE p.syms.toList _ hltL
          (fun r _ => SymRec.toBytesLE_length r), Array.getElem_toList]
    have hbnd : p.header.layout.symOff + sid * 16 + 16 ≤ in0.length := by
      have h16 : p.syms[sid].toBytesLE.length = 16 := SymRec.toBytesLE_length _
      rw [← hslice, List.length_take] at h16
      have : 16 ≤ (in0.drop (p.header.layout.symOff + sid * 16)).length := by omega
      simp only [List.length_drop] at this; omega
    have harOk : SymRec.arityValid p.syms[sid].arity = true :=
      harP p.syms[sid] (Array.mem_toList_iff.mpr (Array.getElem_mem hlt))
    rw [← CpcSymRec.ofBytesLE?_toBytes, symRecAt_toBytes hbnd, hslice,
      SymRec.ofBytesLE?_toBytesLE _ harOk]
  · have hltX : sid - p.syms.size < c.symsX.size := by omega
    simp only [hlt, hltX, ↓reduceIte, ↓reduceDIte]
    let idx := sid - p.syms.size
    have hsoff : c.header.layout.symXOff = 64 + 16 * c.header.nSortsX.toNat := by
      dsimp only [CertHeader.layout, certHeaderBytes, recordBytes]
      unfold Wire.align8; omega
    have hoffEq : 64 + 16 * (c.header.nSortsX.toNat + idx) =
        c.header.layout.symXOff + idx * 16 := by omega
    change (symRecAt cert (64 + 16 * (c.header.nSortsX.toNat + idx))).toWire? = some c.symsX[idx]
    rw [hoffEq]
    have hslice : ((cert.drop (c.header.layout.symXOff + idx * 16)).take 16) =
        c.symsX[idx].toBytesLE := by
      rw [← List.drop_drop, hcSymDrop]
      have hltL : idx < c.symsX.toList.length := by simpa using hltX
      rw [show recordBytes = 16 from rfl, List.append_assoc,
        encodeAlignedChunks_slice_loc 16 SymRec.toBytesLE c.symsX.toList _ hltL
          (fun r _ => SymRec.toBytesLE_length r), Array.getElem_toList]
    have hbnd : c.header.layout.symXOff + idx * 16 + 16 ≤ cert.length := by
      have h16 : c.symsX[idx].toBytesLE.length = 16 := SymRec.toBytesLE_length _
      rw [← hslice, List.length_take] at h16
      have : 16 ≤ (cert.drop (c.header.layout.symXOff + idx * 16)).length := by omega
      simp only [List.length_drop] at this; omega
    have harOk : SymRec.arityValid c.symsX[idx].arity = true :=
      harC c.symsX[idx] (Array.mem_toList_iff.mpr (Array.getElem_mem hltX))
    rw [← CpcSymRec.ofBytesLE?_toBytes, symRecAt_toBytes hbnd, hslice,
      SymRec.ofBytesLE?_toBytesLE _ harOk]

public theorem prob_pool_eq_u32AtBytes {in0 : List UInt8} {p : Prob} {rom : List UInt8}
    (hp : splitIn0 in0 = some (p, rom)) {i : Nat} (hi : i < p.pool.size) :
    p.header.layout.poolOff % 4 = 0 ∧
    p.header.layout.poolOff + 4 * (i + 1) ≤ in0.length ∧
    p.pool[i] = UInt32.ofNat (u32AtBytes in0 (p.header.layout.poolOff / 4 + i)) := by
  rcases prob_all_section_drops hp with ⟨_, _, hdrop, _, _⟩
  have hmod8 : p.header.layout.poolOff % 8 = 0 := Wire.align8_mod _
  have hmod4 : p.header.layout.poolOff % 4 = 0 := by omega
  have hslice : ((in0.drop (p.header.layout.poolOff + i * 4)).take 4) =
      u32ToBytesLE p.pool[i] := by
    rw [← List.drop_drop, hdrop]
    have hiL : i < p.pool.toList.length := by simpa using hi
    rw [encodeAlignedChunks_slice_loc 4 u32ToBytesLE p.pool.toList _ hiL
      (fun x _ => u32ToBytesLE_len_loc x), Array.getElem_toList]
  have hbnd : p.header.layout.poolOff + 4 * (i + 1) ≤ in0.length := by
    have h4 : (u32ToBytesLE p.pool[i]).length = 4 := rfl
    rw [← hslice, List.length_take] at h4
    have : 4 ≤ (in0.drop (p.header.layout.poolOff + i * 4)).length := by omega
    simp only [List.length_drop] at this; omega
  have hu := u32OfBytesLE?_drop_word (bs := in0)
    (w := p.header.layout.poolOff / 4 + i) (by omega)
  have hidx : 4 * (p.header.layout.poolOff / 4 + i) = p.header.layout.poolOff + i * 4 := by omega
  rw [hidx, hslice, u32OfBytesLE?_toBytesLE] at hu
  exact ⟨hmod4, hbnd, Option.some.inj hu⟩

public theorem cert_poolX_eq_u32AtBytes {cert : List UInt8} {c : Cert}
    (hc : decodeCert cert = some c) {i : Nat} (hi : i < c.poolX.size) :
    c.header.layout.poolXOff % 4 = 0 ∧
    c.header.layout.poolXOff + 4 * (i + 1) ≤ cert.length ∧
    c.poolX[i] = UInt32.ofNat (u32AtBytes cert (c.header.layout.poolXOff / 4 + i)) := by
  rcases cert_all_section_drops hc with ⟨_, _, hdrop, _, _⟩
  have hmod8 : c.header.layout.poolXOff % 8 = 0 := Wire.align8_mod _
  have hmod4 : c.header.layout.poolXOff % 4 = 0 := by omega
  have hslice : ((cert.drop (c.header.layout.poolXOff + i * 4)).take 4) =
      u32ToBytesLE c.poolX[i] := by
    rw [← List.drop_drop, hdrop]
    have hiL : i < c.poolX.toList.length := by simpa using hi
    rw [encodeAlignedChunks_slice_loc 4 u32ToBytesLE c.poolX.toList _ hiL
      (fun x _ => u32ToBytesLE_len_loc x), Array.getElem_toList]
  have hbnd : c.header.layout.poolXOff + 4 * (i + 1) ≤ cert.length := by
    have h4 : (u32ToBytesLE c.poolX[i]).length = 4 := rfl
    rw [← hslice, List.length_take] at h4
    have : 4 ≤ (cert.drop (c.header.layout.poolXOff + i * 4)).length := by omega
    simp only [List.length_drop] at this; omega
  have hu := u32OfBytesLE?_drop_word (bs := cert)
    (w := c.header.layout.poolXOff / 4 + i) (by omega)
  have hidx : 4 * (c.header.layout.poolXOff / 4 + i) = c.header.layout.poolXOff + i * 4 := by omega
  rw [hidx, hslice, u32OfBytesLE?_toBytesLE] at hu
  exact ⟨hmod4, hbnd, Option.some.inj hu⟩

public theorem prob_lit_eq_u64AtByteOff {in0 : List UInt8} {p : Prob} {rom : List UInt8}
    (hp : splitIn0 in0 = some (p, rom)) {i : Nat} (hi : i < p.lits.size) :
    p.header.layout.litOff + 8 * (i + 1) ≤ in0.length ∧
    p.lits[i] = UInt64.ofBitVec (u64AtByteOff in0 p.header.layout.litOff i) := by
  rcases prob_all_section_drops hp with ⟨_, _, _, hdrop, _⟩
  have hslice : ((in0.drop (p.header.layout.litOff + i * 8)).take 8) =
      u64ToBytesLE p.lits[i] := by
    rw [← List.drop_drop, hdrop]
    have hiL : i < p.lits.toList.length := by simpa using hi
    rw [encodeAlignedChunks_slice_loc 8 u64ToBytesLE p.lits.toList _ hiL
      (fun x _ => u64ToBytesLE_len_loc x), Array.getElem_toList]
  have hbnd : p.header.layout.litOff + 8 * (i + 1) ≤ in0.length := by
    have h8 : (u64ToBytesLE p.lits[i]).length = 8 := rfl
    rw [← hslice, List.length_take] at h8
    have : 8 ≤ (in0.drop (p.header.layout.litOff + i * 8)).length := by omega
    simp only [List.length_drop] at this; omega
  have hu := u64OfBytesLE?_drop_qword (bs := in0)
    (byteOff := p.header.layout.litOff) (i := i) (by omega)
  have hidx : p.header.layout.litOff + 8 * i = p.header.layout.litOff + i * 8 := by omega
  rw [hidx, hslice, u64OfBytesLE?_toBytesLE] at hu
  exact ⟨hbnd, Option.some.inj hu⟩

public theorem cert_litX_eq_u64AtByteOff {cert : List UInt8} {c : Cert}
    (hc : decodeCert cert = some c) {i : Nat} (hi : i < c.litsX.size) :
    c.header.layout.litXOff + 8 * (i + 1) ≤ cert.length ∧
    c.litsX[i] = UInt64.ofBitVec (u64AtByteOff cert c.header.layout.litXOff i) := by
  rcases cert_all_section_drops hc with ⟨_, _, _, hdrop, _⟩
  have hslice : ((cert.drop (c.header.layout.litXOff + i * 8)).take 8) =
      u64ToBytesLE c.litsX[i] := by
    rw [← List.drop_drop, hdrop]
    have hiL : i < c.litsX.toList.length := by simpa using hi
    rw [encodeAlignedChunks_slice_loc 8 u64ToBytesLE c.litsX.toList _ hiL
      (fun x _ => u64ToBytesLE_len_loc x), Array.getElem_toList]
  have hbnd : c.header.layout.litXOff + 8 * (i + 1) ≤ cert.length := by
    have h8 : (u64ToBytesLE c.litsX[i]).length = 8 := rfl
    rw [← hslice, List.length_take] at h8
    have : 8 ≤ (cert.drop (c.header.layout.litXOff + i * 8)).length := by omega
    simp only [List.length_drop] at this; omega
  have hu := u64OfBytesLE?_drop_qword (bs := cert)
    (byteOff := c.header.layout.litXOff) (i := i) (by omega)
  have hidx : c.header.layout.litXOff + 8 * i = c.header.layout.litXOff + i * 8 := by omega
  rw [hidx, hslice, u64OfBytesLE?_toBytesLE] at hu
  exact ⟨hbnd, Option.some.inj hu⟩

public theorem prob_dt_eq_u32AtBytes {in0 : List UInt8} {p : Prob} {rom : List UInt8}
    (hp : splitIn0 in0 = some (p, rom)) :
    p.header.layout.dtOff % 4 = 0 ∧
    p.header.layout.dtOff + 4 * p.dt.size ≤ in0.length ∧
    ∀ i (hi : i < p.dt.size),
      p.dt[i] = UInt32.ofNat (u32AtBytes in0 (p.header.layout.dtOff / 4 + i)) := by
  rcases eq_append_of_splitIn0 hp with ⟨hpWf, _, hcat⟩
  rcases prob_all_section_drops hp with ⟨_, _, _, _, hdrop⟩
  unfold Prob.WellFramed Prob.wellFramedB at hpWf
  simp only [Bool.and_eq_true, beq_iff_eq] at hpWf
  rcases hpWf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hsP⟩, hsyP⟩, hnP⟩, hpoP⟩, hliP⟩, haP⟩, hlmP⟩, hdtSz⟩, _⟩, _⟩
  have hpLen : p.toBytes.length = p.header.layout.totalBytes := by
    unfold Prob.toBytes
    simp only [List.length_append, probHdr_words_len]
    rw [encodeAlignedChunks_len_loc _ _ _ (fun r _ => SortRec.toBytesLE_length r),
        encodeAlignedChunks_len_loc _ _ _ (fun r _ => SymRec.toBytesLE_length r),
        encodeAlignedChunks_len_loc _ _ _ (fun r _ => NodeRec.toBytesLE_length r),
        encodeAlignedChunks_len_loc _ _ _ (fun x _ => u32ToBytesLE_len_loc x),
        encodeAlignedChunks_len_loc _ _ _ (fun x _ => u64ToBytesLE_len_loc x),
        encodeAlignedChunks_len_loc _ _ _ (fun x _ => u32ToBytesLE_len_loc x),
        encodeAlignedChunks_len_loc _ _ _ (fun x _ => u32ToBytesLE_len_loc x),
        encodeAlignedChunks_len_loc _ _ _ (fun x _ => u32ToBytesLE_len_loc x)]
    simp only [Array.length_toList, hsP, hsyP, hnP, hpoP, hliP, haP, hlmP, hdtSz]
    have h1 : p.header.layout.symOff = 64 + Wire.align8 (p.header.nSorts.toNat * recordBytes) :=
      align8_add_of_mod8 (by decide) _
    have h2 : p.header.layout.nodeOff =
        p.header.layout.symOff + Wire.align8 (p.header.nSyms.toNat * recordBytes) :=
      align8_add_of_mod8 (Wire.align8_mod _) _
    have h3 : p.header.layout.poolOff =
        p.header.layout.nodeOff + Wire.align8 (p.header.nNodes.toNat * recordBytes) :=
      align8_add_of_mod8 (Wire.align8_mod _) _
    have h4 : p.header.layout.litOff =
        p.header.layout.poolOff + Wire.align8 (p.header.nPool.toNat * 4) :=
      align8_add_of_mod8 (Wire.align8_mod _) _
    have h5 : p.header.layout.assertOff =
        p.header.layout.litOff + Wire.align8 (p.header.nLit.toNat * 8) :=
      align8_add_of_mod8 (Wire.align8_mod _) _
    have h6 : p.header.layout.lemmaOff =
        p.header.layout.assertOff + Wire.align8 (p.header.nAsserts.toNat * 4) :=
      align8_add_of_mod8 (Wire.align8_mod _) _
    have h7 : p.header.layout.dtOff =
        p.header.layout.lemmaOff + Wire.align8 (p.header.nLemmas.toNat * 4) :=
      align8_add_of_mod8 (Wire.align8_mod _) _
    have h8 : p.header.layout.totalBytes =
        p.header.layout.dtOff + Wire.align8 (p.header.nDt.toNat * 4) :=
      align8_add_of_mod8 (Wire.align8_mod _) _
    omega
  have hin0Len : p.header.layout.totalBytes ≤ in0.length := by
    have := congrArg List.length hcat
    rw [List.length_append, hpLen] at this
    omega
  have hdtOffLe : p.header.layout.dtOff + Wire.align8 (p.dt.size * 4) ≤ in0.length := by
    have h1 : p.header.layout.totalBytes =
        p.header.layout.dtOff + Wire.align8 (p.header.nDt.toNat * 4) :=
      align8_add_of_mod8 (Wire.align8_mod _) _
    rw [← hdtSz] at h1
    omega
  have hmod8 : p.header.layout.dtOff % 8 = 0 := Wire.align8_mod _
  have hmod4 : p.header.layout.dtOff % 4 = 0 := by omega
  have hbndAll : p.header.layout.dtOff + 4 * p.dt.size ≤ in0.length := by
    have := le_align8_self (p.dt.size * 4)
    omega
  refine ⟨hmod4, hbndAll, fun i hi => ?_⟩
  have hslice : ((in0.drop (p.header.layout.dtOff + i * 4)).take 4) =
      u32ToBytesLE p.dt[i] := by
    rw [← List.drop_drop, hdrop]
    have hiL : i < p.dt.toList.length := by simpa using hi
    rw [encodeAlignedChunks_slice_loc 4 u32ToBytesLE p.dt.toList rom hiL
      (fun x _ => u32ToBytesLE_len_loc x), Array.getElem_toList]
  have hu := u32OfBytesLE?_drop_word (bs := in0)
    (w := p.header.layout.dtOff / 4 + i) (by omega)
  have hidx : 4 * (p.header.layout.dtOff / 4 + i) = p.header.layout.dtOff + i * 4 := by omega
  rw [hidx, hslice, u32OfBytesLE?_toBytesLE] at hu
  exact Option.some.inj hu

public theorem cert_aux_eq_drop_take {cert : List UInt8} {c : Cert}
    (hc : decodeCert cert = some c) :
    c.aux.length = c.header.auxBytes.toNat ∧
    c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length ∧
    (cert.drop c.header.layout.auxOff).take c.header.auxBytes.toNat = c.aux := by
  have hcTot := (certHeader_of_decodeCert hc).2.2
  rcases cert_all_section_drops hc with ⟨hcWf, _, _, _, hauxDrop⟩
  unfold Cert.WellFramed Cert.wellFramedB at hcWf
  simp only [Bool.and_eq_true, beq_iff_eq] at hcWf
  rcases hcWf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hauxLen⟩, _⟩, _⟩
  have hbnd : c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length := by
    have h1 : c.header.layout.totalBytes =
        c.header.layout.auxOff + Wire.align8 c.header.auxBytes.toNat :=
      align8_add_of_mod8 (Wire.align8_mod _) _
    have := le_align8_self c.header.auxBytes.toNat
    omega
  refine ⟨hauxLen, hbnd, ?_⟩
  rw [hauxDrop, ← hauxLen, List.take_left]

/-! ## 3. Mode-Parameterized `validateDagTablesMode?` & `RawDagCtx` Inversions -/

/-- Exact correspondence between a resolved `SmtSort` `s` and its C0 64-bit packed code `sp`
(covering all `SortRec` kinds accepted by `resolveSortRecMode?`, including `.array`/`.seq`/`.char`).
-/
@[expose] public def SortPackMatches (s : SmtSort) (sp : BitVec 64) : Prop :=
  (sp = 0#64 ↔ s = .bool) ∧
  (sp = 0x0000000100000000#64 ↔ s = .int) ∧
  (sp = 0x0000000200000000#64 ↔ s = .real) ∧
  (∀ w, w < 2 ^ 32 → (sp = ((3#64 <<< 32) ||| BitVec.ofNat 64 w) ↔
    (1 ≤ w ∧ w < maxBvWidth ∧ s = .bv w))) ∧
  ((sp >>> 32) = 3#64 ↔
    ∃ w, 1 ≤ w ∧ w < maxBvWidth ∧ s = .bv w ∧ (BitVec.setWidth 32 sp).toNat = w) ∧
  ((sp >>> 32) = 5#64 ↔
    ∃ u, u < 2 ^ 32 ∧ s = .usort u ∧ (BitVec.setWidth 32 sp).toNat = u) ∧
  ((sp >>> 32) = 9#64 ↔
    ∃ d, d < 2 ^ 32 ∧ s = .dt d ∧ (BitVec.setWidth 32 sp).toNat = d)

private theorem pack64_tag_lo (k : Nat) (a : BitVec 32) (hk : k < 16) :
    let sp : BitVec 64 := (BitVec.ofNat 64 k <<< 32) ||| BitVec.setWidth 64 a
    (sp >>> 32) = BitVec.ofNat 64 k ∧ (BitVec.setWidth 32 sp).toNat = a.toNat ∧
    BitVec.ofNat 64 a.toNat = BitVec.setWidth 64 a := by
  dsimp only
  have ha := a.isLt
  have hshl : (BitVec.ofNat 64 k <<< 32).toNat = k * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hand : ((BitVec.ofNat 64 k <<< 32) &&& BitVec.setWidth 64 a) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj64
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hj : j < 32
    · rw [BitVec.getLsbD_shiftLeft]; simp [hj]
    · have htb : (BitVec.setWidth 64 a).getLsbD j = false := by
        rw [BitVec.getLsbD_setWidth]; simp [hj64, BitVec.getLsbD_of_ge a j (by omega)]
      rw [htb, Bool.and_false]
  have hor : (BitVec.ofNat 64 k <<< 32) ||| BitVec.setWidth 64 a =
      (BitVec.ofNat 64 k <<< 32) + BitVec.setWidth 64 a :=
    (BitVec.add_eq_or_of_and_eq_zero _ _ hand).symm
  have htot : ((BitVec.ofNat 64 k <<< 32) ||| BitVec.setWidth 64 a).toNat =
      k * 2 ^ 32 + a.toNat := by
    rw [hor, BitVec.toNat_add, hshl, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans ha (by decide)), Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, htot, Nat.shiftRight_eq_div_pow,
      Nat.mul_comm k, Nat.mul_add_div (by decide), Nat.div_eq_of_lt ha, Nat.add_zero,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.toNat_setWidth, htot, Nat.mul_comm k, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]

private theorem pack64_bv3 (w : Nat) (hw : w < 2 ^ 32) :
    (((3#64 <<< 32) ||| BitVec.ofNat 64 w) >>> 32) = 3#64 ∧
    (BitVec.setWidth 32 ((3#64 <<< 32) ||| BitVec.ofNat 64 w)).toNat = w := by
  have hwEq : BitVec.setWidth 64 (BitVec.ofNat 32 w) = BitVec.ofNat 64 w := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (Nat.lt_trans hw (by decide))]
  rcases pack64_tag_lo 3 (BitVec.ofNat 32 w) (by decide) with ⟨h1, h2, _⟩
  rw [hwEq] at h1 h2
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at h2
  exact ⟨h1, h2⟩

private theorem sortPackMatches_nonBv {s : SmtSort} {sp : BitVec 64} {k : Nat} {a : BitVec 32}
    (hk3 : BitVec.ofNat 64 k ≠ 3#64)
    (htag : (sp >>> 32) = BitVec.ofNat 64 k)
    (hlo : (BitVec.setWidth 32 sp).toNat = a.toNat)
    (hnoBv : ∀ w, s ≠ .bv w)
    (h0 : sp = 0#64 ↔ s = .bool)
    (h1 : sp = 0x0000000100000000#64 ↔ s = .int)
    (h2 : sp = 0x0000000200000000#64 ↔ s = .real)
    (h5 : (sp >>> 32) = 5#64 ↔ ∃ u, u < 2 ^ 32 ∧ s = .usort u ∧ a.toNat = u)
    (h9 : (sp >>> 32) = 9#64 ↔ ∃ d, d < 2 ^ 32 ∧ s = .dt d ∧ a.toNat = d) :
    SortPackMatches s sp := by
  refine ⟨h0, h1, h2, fun w hw => ⟨fun hsp => ?_, fun ⟨_, _, hs⟩ => (hnoBv w hs).elim⟩,
    ⟨fun ht => (hk3 (htag.symm.trans ht)).elim, fun ⟨w, _, _, hs, _⟩ => (hnoBv w hs).elim⟩,
    ?_, ?_⟩
  · have ht : (sp >>> 32) = 3#64 := by rw [hsp]; exact (pack64_bv3 w hw).1
    exact (hk3 (htag.symm.trans ht)).elim
  · simpa only [hlo] using h5
  · simpa only [hlo] using h9

public theorem sortPackMatches_of_resolveSortRecMode? {mode : WfMode}
    {in0 cert : List UInt8} {nProbSorts sid : Nat}
    {acc : Array SmtSort} {r : SortRec} {s : SmtSort}
    (hw : (rawSortRec in0 cert nProbSorts sid).toWire? = some r)
    (hres : resolveSortRecMode? mode acc r = some s) :
    SortPackMatches s (rawSortPack in0 cert nProbSorts sid) := by
  let sr := rawSortRec in0 cert nProbSorts sid
  have hw' : sr.toWire? = some r := hw
  unfold CpcSortRec.toWire? SortRec.ofRaw? at hw'
  cases hk : SortKind.ofUInt32? (UInt32.ofBitVec sr.kind) with
  | none => simp [hk] at hw'
  | some k =>
    simp only [hk, Bind.bind, Option.bind, Option.some.injEq] at hw'
    subst hw'
    have hkCode : sr.kind = (k.toUInt32).toBitVec :=
      congrArg UInt32.toBitVec (toUInt32_of_sortKindOfUInt32? hk).symm
    have hspEq : rawSortPack in0 cert nProbSorts sid =
        (BitVec.ofNat 64 k.toUInt32.toNat <<< 32) ||| BitVec.setWidth 64 sr.a := by
      unfold rawSortPack; change (BitVec.setWidth 64 sr.kind <<< 32) ||| _ = _
      rw [hkCode]; congr 2; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rfl
    have hkl : k.toUInt32.toNat < 16 := by cases k <;> decide
    rcases pack64_tag_lo k.toUInt32.toNat sr.a hkl with ⟨htag, hlo, hsetW⟩
    rw [← hspEq] at htag hlo
    have hbase : resolveSortRec? acc ⟨UInt32.ofBitVec sr.self_id, k,
        UInt32.ofBitVec sr.a, UInt32.ofBitVec sr.b⟩ = some s ∨
        (mode = .fullDtQuant ∧ k = .dt ∧ UInt32.ofBitVec sr.b = 0 ∧ s = .dt sr.a.toNat) := by
      cases mode
      · exact Or.inl hres
      · dsimp only [resolveSortRecMode?] at hres
        let r0 : SortRec := ⟨UInt32.ofBitVec sr.self_id, k, UInt32.ofBitVec sr.a,
          UInt32.ofBitVec sr.b⟩
        change (if (r0.self.toNat != acc.size) = true then none else
          match r0.kind with
          | .dt => if (r0.b == 0) = true then some (.dt r0.a.toNat) else none
          | _ => resolveSortRec? acc r0) = some s at hres
        cases hself : (r0.self.toNat != acc.size)
        · simp only [hself, Bool.false_eq_true, ↓reduceIte] at hres
          cases k <;> try exact Or.inl hres
          dsimp only [r0] at hres
          cases hb : (UInt32.ofBitVec sr.b == 0)
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hres; contradiction
          · simp only [hb, ↓reduceIte, Option.some.injEq] at hres
            simp only [beq_iff_eq] at hb
            exact Or.inr ⟨rfl, rfl, hb, hres.symm⟩
        · simp only [hself, ↓reduceIte] at hres; contradiction
    have mkMatch :
        ((k = .bool ∧ sr.a = 0#32 ∧ s = .bool) ∨
         (k = .int ∧ sr.a = 0#32 ∧ s = .int) ∨
         (k = .real ∧ sr.a = 0#32 ∧ s = .real) ∨
         (k = .bv ∧ 1 ≤ sr.a.toNat ∧ sr.a.toNat < maxBvWidth ∧ s = .bv sr.a.toNat) ∨
         (k = .usort ∧ s = .usort sr.a.toNat) ∨
         (k = .dt ∧ s = .dt sr.a.toNat) ∨
         (k = .array ∧ ∃ a b, s = .array a b) ∨
         (k = .seq ∧ ∃ a, s = .seq a) ∨
         (k = .char ∧ s = .char)) := by
      rcases hbase with hr0 | ⟨_, rfl, _, rfl⟩
      · dsimp only [resolveSortRec?] at hr0
        split at hr0 <;> first | contradiction |
          (cases k <;> dsimp only at hr0
           · split at hr0 <;> first | contradiction |
               (rename_i hc; cases Option.some.inj hr0;
                simp only [Bool.and_eq_true, beq_iff_eq] at hc;
                exact Or.inl ⟨rfl, congrArg UInt32.toBitVec hc.1, rfl⟩)
           · split at hr0 <;> first | contradiction |
               (rename_i hc; cases Option.some.inj hr0;
                simp only [Bool.and_eq_true, beq_iff_eq] at hc;
                exact Or.inr (Or.inl ⟨rfl, congrArg UInt32.toBitVec hc.1, rfl⟩))
           · split at hr0 <;> first | contradiction |
               (rename_i hc; cases Option.some.inj hr0;
                simp only [Bool.and_eq_true, beq_iff_eq] at hc;
                exact Or.inr (Or.inr (Or.inl ⟨rfl, congrArg UInt32.toBitVec hc.1, rfl⟩)))
           · split at hr0 <;> first | contradiction |
               (rename_i hc; cases Option.some.inj hr0;
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc;
                exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hc.1.1, hc.1.2, rfl⟩))))
           · split at hr0 <;> first | contradiction |
               (split at hr0 <;> first | contradiction |
                 (cases Option.some.inj hr0;
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨rfl, _, _, rfl⟩))))))))
           · split at hr0 <;> first | contradiction |
               (cases Option.some.inj hr0;
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
           · split at hr0 <;> first | contradiction |
               (split at hr0 <;> first | contradiction |
                 (cases Option.some.inj hr0;
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inl ⟨rfl, _, rfl⟩)))))))))
           · split at hr0 <;> first | contradiction |
               (cases Option.some.inj hr0;
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr ⟨rfl, rfl⟩))))))))
           · contradiction
           · contradiction)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    have haLt := sr.a.isLt
    have hneTag : ∀ (x : BitVec 64), (rawSortPack in0 cert nProbSorts sid >>> 32) ≠ (x >>> 32) →
        rawSortPack in0 cert nProbSorts sid ≠ x :=
      fun _ hne h => hne (congrArg (fun z : BitVec 64 => z >>> 32) h)
    rcases mkMatch with ⟨rfl, ha0, rfl⟩ | ⟨rfl, ha0, rfl⟩ | ⟨rfl, ha0, rfl⟩ |
      ⟨rfl, hw1, hwM, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, a, b, rfl⟩ | ⟨rfl, a, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp [SortKind.toUInt32] at htag
      have hsp0 : rawSortPack in0 cert nProbSorts sid = 0#64 := by rw [hspEq, ha0]; rfl
      exact sortPackMatches_nonBv (by decide) htag hlo (fun _ h => by cases h)
        (by simp [hsp0]) (by simp [hsp0]) (by simp [hsp0])
        ⟨fun h => by rw [htag] at h; exact absurd h (by decide), fun ⟨_, _, h, _⟩ => by cases h⟩
        ⟨fun h => by rw [htag] at h; exact absurd h (by decide), fun ⟨_, _, h, _⟩ => by cases h⟩
    · dsimp [SortKind.toUInt32] at htag
      have hsp1 : rawSortPack in0 cert nProbSorts sid = 0x0000000100000000#64 := by
        rw [hspEq, ha0]; rfl
      exact sortPackMatches_nonBv (by decide) htag hlo (fun _ h => by cases h)
        (by simp [hsp1]) (by simp [hsp1]) (by simp [hsp1])
        ⟨fun h => by rw [htag] at h; exact absurd h (by decide), fun ⟨_, _, h, _⟩ => by cases h⟩
        ⟨fun h => by rw [htag] at h; exact absurd h (by decide), fun ⟨_, _, h, _⟩ => by cases h⟩
    · dsimp [SortKind.toUInt32] at htag
      have hsp2 : rawSortPack in0 cert nProbSorts sid = 0x0000000200000000#64 := by
        rw [hspEq, ha0]; rfl
      exact sortPackMatches_nonBv (by decide) htag hlo (fun _ h => by cases h)
        (by simp [hsp2]) (by simp [hsp2]) (by simp [hsp2])
        ⟨fun h => by rw [htag] at h; exact absurd h (by decide), fun ⟨_, _, h, _⟩ => by cases h⟩
        ⟨fun h => by rw [htag] at h; exact absurd h (by decide), fun ⟨_, _, h, _⟩ => by cases h⟩
    · dsimp [SortKind.toUInt32] at htag hspEq
      refine ⟨⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩,
              ⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩,
              ⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩,
              fun w hw => ⟨fun h => ?_, fun ⟨_, _, hbv⟩ => ?_⟩,
              ⟨fun _ => ⟨sr.a.toNat, hw1, hwM, rfl, hlo⟩, fun _ => htag⟩,
              ⟨fun h => by rw [htag] at h; exact absurd h (by decide),
               fun ⟨_, _, h, _⟩ => by cases h⟩,
              ⟨fun h => by rw [htag] at h; exact absurd h (by decide),
               fun ⟨_, _, h, _⟩ => by cases h⟩⟩
      · have hloW := (pack64_bv3 w hw).2
        have heqW : sr.a.toNat = w := by rw [← hlo, h, hloW]
        subst heqW; exact ⟨hw1, hwM, rfl⟩
      · cases hbv; rw [hspEq, ← hsetW]; rfl
    · dsimp [SortKind.toUInt32] at htag
      exact sortPackMatches_nonBv (by decide) htag hlo (fun _ h => by cases h)
        ⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩
        ⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩
        ⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩
        ⟨fun _ => ⟨sr.a.toNat, haLt, rfl, rfl⟩, fun _ => htag⟩
        ⟨fun h => by rw [htag] at h; exact absurd h (by decide), fun ⟨_, _, h, _⟩ => by cases h⟩
    · dsimp [SortKind.toUInt32] at htag
      exact sortPackMatches_nonBv (by decide) htag hlo (fun _ h => by cases h)
        ⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩
        ⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩
        ⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩
        ⟨fun h => by rw [htag] at h; exact absurd h (by decide), fun ⟨_, _, h, _⟩ => by cases h⟩
        ⟨fun _ => ⟨sr.a.toNat, haLt, rfl, rfl⟩, fun _ => htag⟩
    · dsimp [SortKind.toUInt32] at htag
      exact sortPackMatches_nonBv (by decide) htag hlo (fun _ h => by cases h)
        ⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩
        ⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩
        ⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩
        ⟨fun h => by rw [htag] at h; exact absurd h (by decide), fun ⟨_, _, h, _⟩ => by cases h⟩
        ⟨fun h => by rw [htag] at h; exact absurd h (by decide), fun ⟨_, _, h, _⟩ => by cases h⟩
    · dsimp [SortKind.toUInt32] at htag
      exact sortPackMatches_nonBv (by decide) htag hlo (fun _ h => by cases h)
        ⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩
        ⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩
        ⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩
        ⟨fun h => by rw [htag] at h; exact absurd h (by decide), fun ⟨_, _, h, _⟩ => by cases h⟩
        ⟨fun h => by rw [htag] at h; exact absurd h (by decide), fun ⟨_, _, h, _⟩ => by cases h⟩
    · dsimp [SortKind.toUInt32] at htag
      exact sortPackMatches_nonBv (by decide) htag hlo (fun _ h => by cases h)
        ⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩
        ⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩
        ⟨fun h => False.elim ((hneTag _ (by rw [htag]; decide)) h), fun h => by cases h⟩
        ⟨fun h => by rw [htag] at h; exact absurd h (by decide), fun ⟨_, _, h, _⟩ => by cases h⟩
        ⟨fun h => by rw [htag] at h; exact absurd h (by decide), fun ⟨_, _, h, _⟩ => by cases h⟩

public theorem sortPackMatches_sort_inj {s₁ s₂ : SmtSort} {sp : BitVec 64}
    (hm₁ : SortPackMatches s₁ sp) (hm₂ : SortPackMatches s₂ sp)
    (htag : sp = 0#64 ∨ sp = 0x0000000100000000#64 ∨ sp = 0x0000000200000000#64 ∨
      (sp >>> 32) = 3#64 ∨ (sp >>> 32) = 5#64 ∨ (sp >>> 32) = 9#64) :
    s₁ = s₂ := by
  rcases htag with h0 | h1 | h2 | h3 | h5 | h9
  · exact (hm₁.1.mp h0).trans (hm₂.1.mp h0).symm
  · exact (hm₁.2.1.mp h1).trans (hm₂.2.1.mp h1).symm
  · exact (hm₁.2.2.1.mp h2).trans (hm₂.2.2.1.mp h2).symm
  · rcases hm₁.2.2.2.2.1.mp h3 with ⟨w₁, _, _, hs₁, hw₁⟩
    rcases hm₂.2.2.2.2.1.mp h3 with ⟨w₂, _, _, hs₂, hw₂⟩
    rw [hs₁, hs₂, ← hw₁, ← hw₂]
  · rcases hm₁.2.2.2.2.2.1.mp h5 with ⟨u₁, _, hs₁, hu₁⟩
    rcases hm₂.2.2.2.2.2.1.mp h5 with ⟨u₂, _, hs₂, hu₂⟩
    rw [hs₁, hs₂, ← hu₁, ← hu₂]
  · rcases hm₁.2.2.2.2.2.2.mp h9 with ⟨d₁, _, hs₁, hd₁⟩
    rcases hm₂.2.2.2.2.2.2.mp h9 with ⟨d₂, _, hs₂, hd₂⟩
    rw [hs₁, hs₂, ← hd₁, ← hd₂]

private theorem arrayPrefix_push {α : Type} (acc : Array α) (x : α) :
    ArrayPrefix acc (acc.push x) :=
  ⟨by rw [Array.size_push]; omega, fun i hi => by
    have hi' : i < (acc.push x).size := by rw [Array.size_push]; omega
    rw [Array.getElem?_eq_getElem hi', Array.getElem_push_lt hi]⟩

public theorem resolveSortTableMode?_nil (mode : WfMode) (acc : Array SmtSort) :
    resolveSortTableMode? mode [] acc = some acc := by
  cases mode <;> rfl

public theorem resolveSortTableMode?_cons (mode : WfMode) (r : SortRec) (rs : List SortRec)
    (acc : Array SmtSort) :
    resolveSortTableMode? mode (r :: rs) acc =
      match resolveSortRecMode? mode acc r with
      | none => none
      | some s => resolveSortTableMode? mode rs (acc.push s) := by
  cases mode
  · simp only [resolveSortTableMode?, resolveSortTable?, resolveSortRecMode?]; rfl
  · rfl

public theorem resolveSortTableMode?_inv (mode : WfMode) :
    ∀ (rs : List SortRec) (acc out : Array SmtSort),
      resolveSortTableMode? mode rs acc = some out →
      out = resolveSortsTotalMode .fullDtQuant rs acc ∧
      (mode = .qfBasic → out = resolveSortsTotal rs acc) ∧
      ArrayPrefix acc out ∧
      out.size = acc.size + rs.length ∧
      (∀ k (hk : k < rs.length),
        ∃ pref s,
          pref.size = acc.size + k ∧
          ArrayPrefix pref out ∧
          out[acc.size + k]? = some s ∧
          resolveSortRecMode? mode pref (rs[k]'hk) = some s)
  | [], acc, out, h => by
    rw [resolveSortTableMode?_nil] at h
    cases Option.some.inj h
    exact ⟨rfl, fun _ => rfl, ⟨Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩, by simp,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | r :: rs, acc, out, h => by
    rw [resolveSortTableMode?_cons] at h
    cases hr : resolveSortRecMode? mode acc r with
    | none => simp [hr] at h
    | some s =>
      simp only [hr] at h
      rcases resolveSortTableMode?_inv mode rs (acc.push s) out h with
        ⟨hfoldExt, hfoldQf, hpfx1, hsz1, hitems⟩
      have hsExt : (resolveSortRecMode? .fullDtQuant acc r).getD .bool = s := by
        cases mode with
        | fullDtQuant => rw [hr]; rfl
        | qfBasic =>
          change resolveSortRec? acc r = some s at hr
          have hself : (r.self.toNat != acc.size) = false := by
            dsimp only [resolveSortRec?] at hr
            by_cases hne : r.self.toNat != acc.size
            · simp only [hne, ↓reduceIte] at hr; cases hr
            · exact Bool.eq_false_iff.mpr hne
          have hnotDt : r.kind ≠ .dt := by
            intro hdt; dsimp only [resolveSortRec?] at hr
            simp only [hself, Bool.false_eq_true, ↓reduceIte, hdt] at hr; cases hr
          dsimp only [resolveSortRecMode?]
          simp only [hself, Bool.false_eq_true, ↓reduceIte]
          cases hk : r.kind <;> try (rw [hk] at hnotDt; exact (hnotDt rfl).elim)
          all_goals (rw [hr]; rfl)
      have hpfx0 : ArrayPrefix acc (acc.push s) := arrayPrefix_push acc s
      have hpfx : ArrayPrefix acc out := arrayPrefix_trans hpfx0 hpfx1
      refine ⟨by dsimp only [resolveSortsTotalMode]; rw [hsExt]; exact hfoldExt,
        fun hm => by
          subst hm
          dsimp only [resolveSortsTotal, resolveSortRecTotal]
          change resolveSortRec? acc r = some s at hr
          rw [hr]; exact hfoldQf rfl,
        hpfx, by rw [hsz1, Array.size_push, List.length_cons]; omega, fun k hk => ?_⟩
      cases k with
      | zero =>
        have hget : out[acc.size]? = some s := by
          have h1 := hpfx1.2 acc.size (by rw [Array.size_push]; omega)
          rwa [Array.getElem_push_eq] at h1
        exact ⟨acc, s, by omega, hpfx, by simpa using hget, hr⟩
      | succ k' =>
        have hk' : k' < rs.length := Nat.lt_of_succ_lt_succ hk
        rcases hitems k' hk' with ⟨pref, s', hpsz, hppfx, hget', hres'⟩
        rw [Array.size_push] at hpsz hget'
        exact ⟨pref, s', by omega, hppfx,
          by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hget', hres'⟩

public theorem resolveSymTableMode?_nil (mode : WfMode) (pool : Array UInt32)
    (sorts : Array SmtSort) (acc : Array (SymKind × FunSig)) :
    resolveSymTableMode? mode pool sorts [] acc = some acc := by
  cases mode <;> rfl

public theorem resolveSymTableMode?_cons (mode : WfMode) (pool : Array UInt32)
    (sorts : Array SmtSort) (r : SymRec) (rs : List SymRec)
    (acc : Array (SymKind × FunSig)) :
    resolveSymTableMode? mode pool sorts (r :: rs) acc =
      match resolveSymRecMode? mode pool sorts acc r with
      | none => none
      | some v => resolveSymTableMode? mode pool sorts rs (acc.push v) := by
  cases mode
  · simp only [resolveSymTableMode?, resolveSymTable?, resolveSymRecMode?]; rfl
  · rfl

public theorem resolveSymTableMode?_size (mode : WfMode) (pool : Array UInt32)
    (sorts : Array SmtSort) :
    ∀ (rs : List SymRec) (acc out : Array (SymKind × FunSig)),
      resolveSymTableMode? mode pool sorts rs acc = some out →
      ArrayPrefix acc out ∧ out.size = acc.size + rs.length
  | [], acc, out, h => by
    rw [resolveSymTableMode?_nil] at h; cases Option.some.inj h
    exact ⟨⟨Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩, by simp⟩
  | r :: rs, acc, out, h => by
    rw [resolveSymTableMode?_cons] at h
    cases hr : resolveSymRecMode? mode pool sorts acc r with
    | none => simp [hr] at h
    | some v =>
      simp only [hr] at h
      rcases resolveSymTableMode?_size mode pool sorts rs (acc.push v) out h with ⟨hp1, hsz1⟩
      exact ⟨arrayPrefix_trans (arrayPrefix_push acc v) hp1,
        by rw [hsz1, Array.size_push, List.length_cons]; omega⟩

private theorem resolveSymRecMode?_kind_eq {mode : WfMode} {pool : Array UInt32}
    {sorts : Array SmtSort} {acc : Array (SymKind × FunSig)} {r : SymRec}
    {v : SymKind × FunSig} (h : resolveSymRecMode? mode pool sorts acc r = some v) :
    v.1 = r.kind := by
  cases mode with
  | qfBasic =>
    dsimp only [resolveSymRecMode?, resolveSymRec?] at h
    by_cases h1 : (r.self.toNat != acc.size || !SymRec.arityValid r.arity) = true
    · simp only [h1, ↓reduceIte] at h; cases h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (!((r.kind == .funSym) || (r.kind == .varSym && r.arity == 0))) = true
      · simp only [h2, ↓reduceIte] at h; cases h
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : r.retSort.toNat < sorts.size
        · simp only [h3, ↓reduceDIte] at h
          by_cases h4 : r.argPoolOff.toNat + r.arity.toNat ≤ pool.size
          · simp only [h4, ↓reduceIte] at h
            cases hp : resolvePoolSorts? pool sorts r.argPoolOff.toNat r.arity.toNat with
            | none => rw [hp] at h; cases h
            | some as => rw [hp] at h; cases Option.some.inj h; rfl
          · simp only [h4, ↓reduceIte] at h; cases h
        · simp only [h3, ↓reduceDIte] at h; cases h
  | fullDtQuant =>
    dsimp only [resolveSymRecMode?] at h
    by_cases h1 : (r.self.toNat != acc.size || !SymRec.arityValid r.arity) = true
    · simp only [h1, ↓reduceIte] at h; cases h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (r.kind == .varSym && r.arity != 0) = true
      · simp only [h2, ↓reduceIte] at h; cases h
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : r.retSort.toNat < sorts.size
        · simp only [h3, ↓reduceDIte] at h
          by_cases h4 : r.argPoolOff.toNat + r.arity.toNat ≤ pool.size
          · simp only [h4, ↓reduceIte] at h
            cases hp : resolvePoolSorts? pool sorts r.argPoolOff.toNat r.arity.toNat with
            | none => rw [hp] at h; cases h
            | some as => rw [hp] at h; cases Option.some.inj h; rfl
          · simp only [h4, ↓reduceIte] at h; cases h
        · simp only [h3, ↓reduceDIte] at h; cases h

public theorem resolveSymTableMode?_inv (mode : WfMode) (pool : Array UInt32)
    (sorts : Array SmtSort) :
    ∀ (rs : List SymRec) (acc out : Array (SymKind × FunSig)),
      resolveSymTableMode? mode pool sorts rs acc = some out →
      ArrayPrefix acc out ∧
      out.size = acc.size + rs.length ∧
      (∀ k (hk : k < rs.length),
        ∃ pref v,
          pref.size = acc.size + k ∧
          ArrayPrefix pref out ∧
          out[acc.size + k]? = some v ∧
          resolveSymRecMode? mode pool sorts pref (rs[k]'hk) = some v ∧
          v.1 = (rs[k]'hk).kind)
  | [], acc, out, h => by
    rw [resolveSymTableMode?_nil] at h; cases Option.some.inj h
    exact ⟨⟨Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩, by simp,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | r :: rs, acc, out, h => by
    rw [resolveSymTableMode?_cons] at h
    cases hr : resolveSymRecMode? mode pool sorts acc r with
    | none => simp [hr] at h
    | some v =>
      simp only [hr] at h
      rcases resolveSymTableMode?_inv mode pool sorts rs (acc.push v) out h with
        ⟨hp1, hsz1, hitems⟩
      have hpfx := arrayPrefix_trans (arrayPrefix_push acc v) hp1
      refine ⟨hpfx, by rw [hsz1, Array.size_push, List.length_cons]; omega, fun k hk => ?_⟩
      cases k with
      | zero =>
        have hget : out[acc.size]? = some v := by
          have h1 := hp1.2 acc.size (by rw [Array.size_push]; omega)
          rwa [Array.getElem_push_eq] at h1
        exact ⟨acc, v, by omega, hpfx, by simpa using hget, hr, resolveSymRecMode?_kind_eq hr⟩
      | succ k' =>
        have hk' : k' < rs.length := Nat.lt_of_succ_lt_succ hk
        rcases hitems k' hk' with ⟨pref, v', hpsz, hppfx, hget', hres', hkind'⟩
        rw [Array.size_push] at hpsz hget'
        exact ⟨pref, v', by omega, hppfx,
          by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hget', hres', hkind'⟩

public theorem validateNodeTableMode?_nil (mode : WfMode) (pool : Array UInt32)
    (lits : Array UInt64) (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
    (symRecs : Array SymRec) (acc : Array ValidNodeInfo) :
    validateNodeTableMode? mode pool lits sorts syms symRecs [] acc = some acc := by
  cases mode <;> rfl

public theorem validateNodeTableMode?_cons (mode : WfMode) (pool : Array UInt32)
    (lits : Array UInt64) (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
    (symRecs : Array SymRec) (r : NodeRec) (rs : List NodeRec) (acc : Array ValidNodeInfo) :
    validateNodeTableMode? mode pool lits sorts syms symRecs (r :: rs) acc =
      match validateNodeRecMode? mode pool lits sorts syms symRecs acc r with
      | none => none
      | some info =>
        validateNodeTableMode? mode pool lits sorts syms symRecs rs (acc.push info) := by
  cases mode
  · simp only [validateNodeTableMode?, validateNodeTable?, validateNodeRecMode?]; rfl
  · rfl

public theorem validateNodeTableMode?_inv (mode : WfMode)
    (pool : Array UInt32) (lits : Array UInt64)
    (sorts : Array SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec) :
    ∀ (rs : List NodeRec) (acc out : Array ValidNodeInfo),
      validateNodeTableMode? mode pool lits sorts syms symRecs rs acc = some out →
      ArrayPrefix acc out ∧
      out.size = acc.size + rs.length ∧
      (∀ k (hk : k < rs.length),
        ∃ pref info,
          pref.size = acc.size + k ∧
          ArrayPrefix pref out ∧
          out[acc.size + k]? = some info ∧
          validateNodeRecMode? mode pool lits sorts syms symRecs pref (rs[k]'hk) = some info)
  | [], acc, out, h => by
    rw [validateNodeTableMode?_nil] at h; cases Option.some.inj h
    exact ⟨⟨Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩, by simp,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | r :: rs, acc, out, h => by
    rw [validateNodeTableMode?_cons] at h
    cases hr : validateNodeRecMode? mode pool lits sorts syms symRecs acc r with
    | none => simp [hr] at h
    | some info =>
      simp only [hr] at h
      rcases validateNodeTableMode?_inv mode pool lits sorts syms symRecs rs
          (acc.push info) out h with ⟨hp1, hsz1, hitems⟩
      have hpfx := arrayPrefix_trans (arrayPrefix_push acc info) hp1
      refine ⟨hpfx, by rw [hsz1, Array.size_push, List.length_cons]; omega, fun k hk => ?_⟩
      cases k with
      | zero =>
        have hget : out[acc.size]? = some info := by
          have h1 := hp1.2 acc.size (by rw [Array.size_push]; omega)
          rwa [Array.getElem_push_eq] at h1
        exact ⟨acc, info, by omega, hpfx, by simpa using hget, hr⟩
      | succ k' =>
        have hk' : k' < rs.length := Nat.lt_of_succ_lt_succ hk
        rcases hitems k' hk' with ⟨pref, info', hpsz, hppfx, hget', hres'⟩
        rw [Array.size_push] at hpsz hget'
        exact ⟨pref, info', by omega, hppfx,
          by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hget', hres'⟩

public theorem rawSortRec_toWire?_of_decode {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert}
    (hp : splitIn0 in0 = some (p, rom))
    (hc : decodeCert cert = some c)
    {sid : Nat} (hsid : sid < p.sorts.size + c.sortsX.size) :
    (rawSortRec in0 cert p.sorts.size sid).toWire? =
      ({ prob := p, cert := c } : DagView).sortRec? sid := by
  rcases eq_append_of_splitIn0 hp with ⟨_, _, hpCat⟩
  rcases toBytes_of_decodeCert hc with ⟨hcCat, _⟩
  have hhdrP := probHdr_words_len p.header
  have hhdrC := certHdr_words_len c.header
  unfold rawSortRec DagView.sortRec?
  dsimp only
  by_cases hlt : sid < p.sorts.size
  · simp only [hlt, ↓reduceIte, ↓reduceDIte]
    have hpDrop : in0.drop 64 =
        encodeAlignedChunks recordBytes SortRec.toBytesLE p.sorts.toList ++
        (encodeAlignedChunks recordBytes SymRec.toBytesLE p.syms.toList ++
         encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList ++
         encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++
         encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
         encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
         encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
         encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom) := by
      rw [← hpCat]; unfold Prob.toBytes; simp only [List.append_assoc, List.drop_left' hhdrP]
    have hslice : ((in0.drop (64 + 16 * sid)).take 16) = p.sorts[sid].toBytesLE := by
      rw [show 16 * sid = sid * 16 by omega, ← List.drop_drop, hpDrop]
      have hltL : sid < p.sorts.toList.length := by simpa using hlt
      rw [show recordBytes = 16 from rfl, List.append_assoc,
        encodeAlignedChunks_slice_loc 16 SortRec.toBytesLE p.sorts.toList _ hltL
          (fun r _ => SortRec.toBytesLE_length r), Array.getElem_toList]
    have hbnd : 64 + 16 * sid + 16 ≤ in0.length := by
      have h16 : p.sorts[sid].toBytesLE.length = 16 := SortRec.toBytesLE_length _
      rw [← hslice, List.length_take] at h16
      have : 16 ≤ (in0.drop (64 + 16 * sid)).length := by omega
      simp only [List.length_drop] at this; omega
    rw [← CpcSortRec.ofBytesLE?_toBytes, sortRecAt_toBytes hbnd, hslice,
      SortRec.ofBytesLE?_toBytesLE]
  · have hltX : sid - p.sorts.size < c.sortsX.size := by omega
    simp only [hlt, hltX, ↓reduceIte, ↓reduceDIte]
    let idx := sid - p.sorts.size
    have hcDrop : cert.drop 64 =
        encodeAlignedChunks recordBytes SortRec.toBytesLE c.sortsX.toList ++
        (encodeAlignedChunks recordBytes SymRec.toBytesLE c.symsX.toList ++
         encodeAlignedChunks recordBytes NodeRec.toBytesLE c.nodesX.toList ++
         encodeAlignedChunks 4 u32ToBytesLE c.poolX.toList ++
         encodeAlignedChunks 8 u64ToBytesLE c.litsX.toList ++
         encodeAlignedChunks 4 u32ToBytesLE (encodeSteps c.steps.toList) ++
         (c.aux ++ zeroPadBytes c.aux.length)) := by
      rw [← hcCat]; unfold Cert.toBytes; simp only [List.append_assoc, List.drop_left' hhdrC]
    change (sortRecAt cert (64 + 16 * idx)).toWire? = some c.sortsX[idx]
    have hslice : ((cert.drop (64 + 16 * idx)).take 16) = c.sortsX[idx].toBytesLE := by
      rw [show 16 * idx = idx * 16 by omega, ← List.drop_drop, hcDrop]
      have hltL : idx < c.sortsX.toList.length := by simpa using hltX
      rw [show recordBytes = 16 from rfl, List.append_assoc,
        encodeAlignedChunks_slice_loc 16 SortRec.toBytesLE c.sortsX.toList _ hltL
          (fun r _ => SortRec.toBytesLE_length r), Array.getElem_toList]
    have hbnd : 64 + 16 * idx + 16 ≤ cert.length := by
      have h16 : c.sortsX[idx].toBytesLE.length = 16 := SortRec.toBytesLE_length _
      rw [← hslice, List.length_take] at h16
      have : 16 ≤ (cert.drop (64 + 16 * idx)).length := by omega
      simp only [List.length_drop] at this; omega
    rw [← CpcSortRec.ofBytesLE?_toBytes, sortRecAt_toBytes hbnd, hslice,
      SortRec.ofBytesLE?_toBytesLE]

private theorem ite_none_opt_eq {c : Prop} [Decidable c] {α : Type} {x : Option α} {y : α}
    (h : (if c then none else x) = some y) : ¬c ∧ x = some y := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem ite_some_none_eq {c : Prop} [Decidable c] {α : Type} {x y : α}
    (h : (if c then some x else none) = some y) : c ∧ x = y := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact ⟨hc, Option.some.inj h⟩
  · rw [ite_eq_right hc] at h; cases h

private theorem dite_opt_none_eq {c : Prop} [Decidable c] {α : Type} {f : c → Option α} {y : α}
    (h : (if hc : c then f hc else none) = some y) : ∃ hc : c, f hc = some y := by
  by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ⟨hc, h⟩
  · rw [dite_eq_right hc] at h; cases h

private theorem vnr_head {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo} {r : NodeRec}
    {info : ValidNodeInfo} (hv : validateNodeRec? pool lits sorts syms pref r = some info) :
    ∃ (_ : r.sortId.toNat < sorts.size) (op : NodeOp), NodeOp.ofUInt16? r.op = some op := by
  dsimp only [validateNodeRec?] at hv
  rcases dite_opt_none_eq hv with ⟨hlt, hv⟩
  change Option.bind (NodeOp.ofUInt16? r.op) _ = some info at hv
  cases hop : NodeOp.ofUInt16? r.op with
  | none => rw [hop, Option.bind_none] at hv; cases hv
  | some op => exact ⟨hlt, op, rfl⟩

private theorem vnr_inline0 {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo} {r : NodeRec}
    {info : ValidNodeInfo} (hlt : r.sortId.toNat < sorts.size) {op : NodeOp}
    (hop : NodeOp.ofUInt16? r.op = some op) (har : r.ar = .inline0)
    (hv : validateNodeRec? pool lits sorts syms pref r = some info) :
    r.a0 = 0 ∧ r.a1 = 0 ∧ info.sort = sorts[r.sortId.toNat] := by
  dsimp only [validateNodeRec?] at hv
  rw [dite_eq_left hlt] at hv
  change Option.bind (NodeOp.ofUInt16? r.op) _ = some info at hv
  rw [hop, Option.bind_some, har] at hv
  change (if _ = true then none else _) = some info at hv
  rcases ite_none_opt_eq hv with ⟨hc, hv⟩
  rcases ite_some_none_eq hv with ⟨_, rfl⟩
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at hc
  exact ⟨hc.1.2, hc.2, rfl⟩

private theorem vnr_inline1 {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo} {r : NodeRec}
    {info : ValidNodeInfo} (hlt : r.sortId.toNat < sorts.size) {op : NodeOp}
    (hop : NodeOp.ofUInt16? r.op = some op) (har : r.ar = .inline1)
    (hv : validateNodeRec? pool lits sorts syms pref r = some info) :
    r.a0.toNat < pref.size ∧ r.a1 = 0 ∧ info.sort = sorts[r.sortId.toNat] := by
  dsimp only [validateNodeRec?] at hv
  rw [dite_eq_left hlt] at hv
  change Option.bind (NodeOp.ofUInt16? r.op) _ = some info at hv
  rw [hop, Option.bind_some, har] at hv
  change (if _ = true then none else _) = some info at hv
  rcases ite_none_opt_eq hv with ⟨hc, hv⟩
  rcases ite_some_none_eq hv with ⟨_, rfl⟩
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, Classical.not_not] at hc
  exact ⟨by omega, hc.2, rfl⟩

private theorem vnr_inline2 {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo} {r : NodeRec}
    {info : ValidNodeInfo} (hlt : r.sortId.toNat < sorts.size) {op : NodeOp}
    (hop : NodeOp.ofUInt16? r.op = some op) (har : r.ar = .inline2)
    (hv : validateNodeRec? pool lits sorts syms pref r = some info) :
    r.op ≠ NodeOp.dtTester.toUInt16 ∧ r.a0.toNat < pref.size ∧ r.a1.toNat < pref.size ∧
      info.sort = sorts[r.sortId.toNat] := by
  dsimp only [validateNodeRec?] at hv
  rw [dite_eq_left hlt] at hv
  change Option.bind (NodeOp.ofUInt16? r.op) _ = some info at hv
  rw [hop, Option.bind_some, har] at hv
  change (if _ = true then none else _) = some info at hv
  rcases ite_none_opt_eq hv with ⟨hc, hv⟩
  rcases ite_some_none_eq hv with ⟨hchk, rfl⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
  have hnotDtT : r.op ≠ NodeOp.dtTester.toUInt16 := by
    intro hdtT
    have hopT : op = .dtTester := by
      have h1 : NodeOp.ofUInt16? r.op = some .dtTester := by rw [hdtT]; rfl
      rw [hop] at h1; exact Option.some.inj h1
    subst hopT
    have hchkF : checkOpTypingB pref .dtTester [r.a0.toNat, r.a1.toNat]
        sorts[r.sortId.toNat] = false := rfl
    rw [hchkF] at hchk; cases hchk
  exact ⟨hnotDtT, by omega, by omega, rfl⟩

private theorem vnr_pooled {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo} {r : NodeRec}
    {info : ValidNodeInfo} (hlt : r.sortId.toNat < sorts.size) {op : NodeOp}
    (hop : NodeOp.ofUInt16? r.op = some op) (har : r.ar = .pooled)
    (hv : validateNodeRec? pool lits sorts syms pref r = some info) :
    r.op ≠ NodeOp.dtUpdater.toUInt16 ∧ 2 ≤ r.a1.toNat ∧ r.a0.toNat + r.a1.toNat ≤ pool.size ∧
      (∃ cs, extractPoolChildren? pool pref.size r.a0.toNat r.a1.toNat = some cs) ∧
      info.sort = sorts[r.sortId.toNat] := by
  dsimp only [validateNodeRec?] at hv
  rw [dite_eq_left hlt] at hv
  change Option.bind (NodeOp.ofUInt16? r.op) _ = some info at hv
  rw [hop, Option.bind_some, har] at hv
  change (if _ = true then none else _) = some info at hv
  rcases ite_none_opt_eq hv with ⟨hc, hv⟩
  change Option.bind (extractPoolChildren? pool pref.size r.a0.toNat r.a1.toNat) _ =
    some info at hv
  cases hex : extractPoolChildren? pool pref.size r.a0.toNat r.a1.toNat with
  | none => rw [hex, Option.bind_none] at hv; cases hv
  | some cs =>
    rw [hex, Option.bind_some] at hv
    rcases ite_some_none_eq hv with ⟨hchk, rfl⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hc
    have hcntOk := hc.1.2
    have hge2 : 2 ≤ r.a1.toNat := by
      by_cases hb : isBinderNodeOp op = true
      · simp [hb] at hcntOk; omega
      · simp [hb] at hcntOk; omega
    have hnotDtU : r.op ≠ NodeOp.dtUpdater.toUInt16 := by
      intro hdtU
      have hopU : op = .dtUpdater := by
        have h1 : NodeOp.ofUInt16? r.op = some .dtUpdater := by rw [hdtU]; rfl
        rw [hop] at h1; exact Option.some.inj h1
      subst hopU
      have hchkF : checkOpTypingB pref .dtUpdater cs sorts[r.sortId.toNat] = false := by
        dsimp only [checkOpTypingB]
      rw [hchkF] at hchk; cases hchk
    exact ⟨hnotDtU, hge2, by omega, ⟨cs, rfl⟩, rfl⟩

private theorem vnr_literal {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo} {r : NodeRec}
    {info : ValidNodeInfo} (hlt : r.sortId.toNat < sorts.size) {op : NodeOp}
    (hop : NodeOp.ofUInt16? r.op = some op) (har : r.ar = .literal)
    (hv : validateNodeRec? pool lits sorts syms pref r = some info) :
    r.a0.toNat + r.a1.toNat ≤ lits.size ∧ info.sort = sorts[r.sortId.toNat] := by
  dsimp only [validateNodeRec?] at hv
  rw [dite_eq_left hlt] at hv
  change Option.bind (NodeOp.ofUInt16? r.op) _ = some info at hv
  rw [hop, Option.bind_some, har] at hv
  change (if r.a0.toNat + r.a1.toNat > lits.size then none else _) = some info at hv
  by_cases hsz : r.a0.toNat + r.a1.toNat > lits.size
  · rw [ite_eq_left hsz] at hv; cases hv
  · rw [ite_eq_right hsz] at hv
    refine ⟨Nat.le_of_not_lt hsz, ?_⟩
    change Option.bind (extractLitLimbs? lits r.a0.toNat r.a1.toNat) _ = some info at hv
    cases hex : extractLitLimbs? lits r.a0.toNat r.a1.toNat with
    | none => rw [hex, Option.bind_none] at hv; cases hv
    | some limbs =>
      rw [hex, Option.bind_some] at hv
      have hbad : ∀ (h : (none : Option ValidNodeInfo) = some info), False := fun h => by cases h
      cases op with
      | intPos =>
        rcases ite_some_none_eq hv with ⟨hc, rfl⟩
        exact (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hc).1).symm
      | intNeg =>
        rcases ite_some_none_eq hv with ⟨hc, rfl⟩
        exact (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hc).1).1).symm
      | realLit =>
        rcases ite_some_none_eq hv with ⟨hc, rfl⟩
        exact (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hc).1).symm
      | bvLit =>
        cases hsr : sorts[r.sortId.toNat] <;> rw [hsr] at hv
        all_goals
          first | exact False.elim (hbad hv) | (rcases ite_some_none_eq hv with ⟨_, rfl⟩; rfl)
      | strLit =>
        rcases ite_some_none_eq hv with ⟨hc, rfl⟩
        exact (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hc).1).symm
      | _ => exact False.elim (hbad hv)

private theorem vnr_symRef {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo} {r : NodeRec}
    {info : ValidNodeInfo} (hlt : r.sortId.toNat < sorts.size) {op : NodeOp}
    (hop : NodeOp.ofUInt16? r.op = some op) (har : r.ar = .symRef)
    (hv : validateNodeRec? pool lits sorts syms pref r = some info) :
    op = .symRef ∧ r.a1 = 0 ∧ r.a0.toNat < syms.size ∧ info.sort = sorts[r.sortId.toNat] := by
  dsimp only [validateNodeRec?] at hv
  rw [dite_eq_left hlt] at hv
  change Option.bind (NodeOp.ofUInt16? r.op) _ = some info at hv
  rw [hop, Option.bind_some, har] at hv
  change (if _ = true then none else _) = some info at hv
  rcases ite_none_opt_eq hv with ⟨hc, hv⟩
  rcases dite_opt_none_eq hv with ⟨hsym, hv⟩
  rcases ite_some_none_eq hv with ⟨_, rfl⟩
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at hc
  have hopS : op = .symRef := by cases op <;> first | rfl | exact False.elim (hc.1 rfl)
  exact ⟨hopS, hc.2, hsym, rfl⟩

private theorem vnr_symApp {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo} {r : NodeRec}
    {info : ValidNodeInfo} (hlt : r.sortId.toNat < sorts.size) {op : NodeOp}
    (hop : NodeOp.ofUInt16? r.op = some op) (har : r.ar = .symApp)
    (hv : validateNodeRec? pool lits sorts syms pref r = some info) :
    op = .symApp ∧ 2 ≤ r.a1.toNat ∧ r.a0.toNat + r.a1.toNat ≤ pool.size ∧
      (∃ (h0 : r.a0.toNat < pool.size), (pool[r.a0.toNat]'h0).toNat < syms.size) ∧
      (∃ cs, extractPoolChildren? pool pref.size (r.a0.toNat + 1) (r.a1.toNat - 1) = some cs) ∧
      info.sort = sorts[r.sortId.toNat] := by
  dsimp only [validateNodeRec?] at hv
  rw [dite_eq_left hlt] at hv
  change Option.bind (NodeOp.ofUInt16? r.op) _ = some info at hv
  rw [hop, Option.bind_some, har] at hv
  change (if _ = true then none else _) = some info at hv
  rcases ite_none_opt_eq hv with ⟨hc, hv⟩
  rcases dite_opt_none_eq hv with ⟨hOff, hv⟩
  rcases dite_opt_none_eq hv with ⟨hSym, hv⟩
  rcases ite_none_opt_eq hv with ⟨_, hv⟩
  change Option.bind (extractPoolChildren? pool pref.size (r.a0.toNat + 1) (r.a1.toNat - 1)) _ =
    some info at hv
  cases hex : extractPoolChildren? pool pref.size (r.a0.toNat + 1) (r.a1.toNat - 1) with
  | none => rw [hex, Option.bind_none] at hv; cases hv
  | some cs =>
    rw [hex, Option.bind_some] at hv
    rcases ite_some_none_eq hv with ⟨_, rfl⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    have hopA : op = .symApp := by cases op <;> first | rfl | exact False.elim (hc.1.1 rfl)
    exact ⟨hopA, by omega, by omega, ⟨hOff, hSym⟩, ⟨cs, rfl⟩, rfl⟩

private theorem vnrm_head {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec} {pref : Array ValidNodeInfo}
    {r : NodeRec} {info : ValidNodeInfo}
    (hv : validateNodeRecMode? .fullDtQuant pool lits sorts syms symRecs pref r = some info) :
    ∃ (_ : r.sortId.toNat < sorts.size) (op : NodeOp), NodeOp.ofUInt16? r.op = some op := by
  dsimp only [validateNodeRecMode?] at hv
  rcases dite_opt_none_eq hv with ⟨hlt, hv⟩
  change Option.bind (NodeOp.ofUInt16? r.op) _ = some info at hv
  cases hop : NodeOp.ofUInt16? r.op with
  | none => rw [hop, Option.bind_none] at hv; cases hv
  | some op => exact ⟨hlt, op, rfl⟩

private theorem vnrm_symRef {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec} {pref : Array ValidNodeInfo}
    {r : NodeRec} {info : ValidNodeInfo} (hlt : r.sortId.toNat < sorts.size) {op : NodeOp}
    (hop : NodeOp.ofUInt16? r.op = some op) (har : r.ar = .symRef)
    (hv : validateNodeRecMode? .fullDtQuant pool lits sorts syms symRecs pref r = some info) :
    op = .symRef ∧ r.a1 = 0 ∧ r.a0.toNat < syms.size ∧ info.sort = sorts[r.sortId.toNat] := by
  dsimp only [validateNodeRecMode?] at hv
  rw [dite_eq_left hlt] at hv
  change Option.bind (NodeOp.ofUInt16? r.op) _ = some info at hv
  rw [hop, Option.bind_some, har] at hv
  change (if _ = true then none else _) = some info at hv
  rcases ite_none_opt_eq hv with ⟨hc, hv⟩
  rcases dite_opt_none_eq hv with ⟨hsym, hv⟩
  rcases ite_some_none_eq hv with ⟨_, rfl⟩
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at hc
  have hopS : op = .symRef := by cases op <;> first | rfl | exact False.elim (hc.1 rfl)
  exact ⟨hopS, hc.2, hsym, rfl⟩

private theorem vnrm_symApp {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec} {pref : Array ValidNodeInfo}
    {r : NodeRec} {info : ValidNodeInfo} (hlt : r.sortId.toNat < sorts.size) {op : NodeOp}
    (hop : NodeOp.ofUInt16? r.op = some op) (har : r.ar = .symApp)
    (hv : validateNodeRecMode? .fullDtQuant pool lits sorts syms symRecs pref r = some info) :
    op = .symApp ∧ 2 ≤ r.a1.toNat ∧ r.a0.toNat + r.a1.toNat ≤ pool.size ∧
      (∃ (h0 : r.a0.toNat < pool.size), (pool[r.a0.toNat]'h0).toNat < syms.size) ∧
      (∃ cs, extractPoolChildren? pool pref.size (r.a0.toNat + 1) (r.a1.toNat - 1) = some cs) ∧
      info.sort = sorts[r.sortId.toNat] := by
  dsimp only [validateNodeRecMode?] at hv
  rw [dite_eq_left hlt] at hv
  change Option.bind (NodeOp.ofUInt16? r.op) _ = some info at hv
  rw [hop, Option.bind_some, har] at hv
  change (if _ = true then none else _) = some info at hv
  rcases ite_none_opt_eq hv with ⟨hc, hv⟩
  rcases dite_opt_none_eq hv with ⟨hOff, hv⟩
  rcases dite_opt_none_eq hv with ⟨hSym, hv⟩
  rcases ite_none_opt_eq hv with ⟨_, hv⟩
  change Option.bind (extractPoolChildren? pool pref.size (r.a0.toNat + 1) (r.a1.toNat - 1)) _ =
    some info at hv
  cases hex : extractPoolChildren? pool pref.size (r.a0.toNat + 1) (r.a1.toNat - 1) with
  | none => rw [hex, Option.bind_none] at hv; cases hv
  | some cs =>
    rw [hex, Option.bind_some] at hv
    rcases ite_some_none_eq hv with ⟨_, rfl⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    have hopA : op = .symApp := by cases op <;> first | rfl | exact False.elim (hc.1.1 rfl)
    exact ⟨hopA, by omega, by omega, ⟨hOff, hSym⟩, ⟨cs, rfl⟩, rfl⟩

private theorem vnrm_dtTester {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec} {pref : Array ValidNodeInfo}
    {r : NodeRec} {info : ValidNodeInfo} (hlt : r.sortId.toNat < sorts.size)
    (hop : NodeOp.ofUInt16? r.op = some .dtTester) (har : r.ar = .inline2)
    (hv : validateNodeRecMode? .fullDtQuant pool lits sorts syms symRecs pref r = some info) :
    r.a0.toNat < syms.size ∧ r.a1.toNat < pref.size ∧ info.sort = sorts[r.sortId.toNat] := by
  dsimp only [validateNodeRecMode?] at hv
  rw [dite_eq_left hlt] at hv
  change Option.bind (NodeOp.ofUInt16? r.op) _ = some info at hv
  rw [hop, Option.bind_some, har] at hv
  change (if (NodeOp.dtTester == NodeOp.dtTester) = true then _ else _) = some info at hv
  have ht : (NodeOp.dtTester == NodeOp.dtTester) = true := rfl
  rw [ite_eq_left ht] at hv
  rcases dite_opt_none_eq hv with ⟨hScrut, hv⟩
  cases hsy : syms[r.a0.toNat]? with
  | none => rw [hsy] at hv; cases hv
  | some ctor =>
    rcases ctor with ⟨sk, ctorSig⟩
    have ha0Lt : r.a0.toNat < syms.size := Classical.byContradiction fun hge => by
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsy; cases hsy
    have hbad : ∀ (h : (none : Option ValidNodeInfo) = some info), False := fun h => by cases h
    cases sk
    all_goals
      try (rw [hsy] at hv; exact False.elim (hbad hv))
    cases hsS : pref[r.a1.toNat].sort
    all_goals
      try (rw [hsy, hsS] at hv; exact False.elim (hbad hv))
    rw [hsy, hsS] at hv
    rcases ite_some_none_eq hv with ⟨hc, rfl⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨ha0Lt, hScrut, hc.2.symm⟩

private theorem vnrm_dtUpdater {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec} {pref : Array ValidNodeInfo}
    {r : NodeRec} {info : ValidNodeInfo} (hlt : r.sortId.toNat < sorts.size)
    (hop : NodeOp.ofUInt16? r.op = some .dtUpdater) (har : r.ar = .pooled)
    (hv : validateNodeRecMode? .fullDtQuant pool lits sorts syms symRecs pref r = some info) :
    r.a1.toNat = 3 ∧ r.a0.toNat + 3 ≤ pool.size ∧
      (∃ (h0 : r.a0.toNat < pool.size) (h1 : r.a0.toNat + 1 < pool.size)
         (h2 : r.a0.toNat + 2 < pool.size),
         (pool[r.a0.toNat]'h0).toNat < syms.size ∧
         (pool[r.a0.toNat + 1]'h1).toNat < pref.size ∧
         (pool[r.a0.toNat + 2]'h2).toNat < pref.size) ∧
      info.sort = sorts[r.sortId.toNat] := by
  dsimp only [validateNodeRecMode?] at hv
  rw [dite_eq_left hlt] at hv
  change Option.bind (NodeOp.ofUInt16? r.op) _ = some info at hv
  rw [hop, Option.bind_some, har] at hv
  change (if (NodeOp.dtUpdater == NodeOp.dtUpdater) = true then _ else _) = some info at hv
  have ht : (NodeOp.dtUpdater == NodeOp.dtUpdater) = true := rfl
  rw [ite_eq_left ht] at hv
  rcases ite_none_opt_eq hv with ⟨hc, hv⟩
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, Classical.not_not] at hc
  rcases dite_opt_none_eq hv with ⟨h0, hv⟩
  rcases dite_opt_none_eq hv with ⟨hS, hv⟩
  rcases dite_opt_none_eq hv with ⟨hV, hv⟩
  cases hsy : syms[(pool[r.a0.toNat]'(by omega)).toNat]? with
  | none => rw [hsy] at hv; cases hv
  | some sel =>
    rcases sel with ⟨sk, selSig⟩
    have hselLt : (pool[r.a0.toNat]'(by omega)).toNat < syms.size :=
      Classical.byContradiction fun hge => by
        rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsy; cases hsy
    have hbad : ∀ (h : (none : Option ValidNodeInfo) = some info), False := fun h => by cases h
    cases sk
    all_goals
      try (rw [hsy] at hv; exact False.elim (hbad hv))
    cases hsS : pref[(pool[r.a0.toNat + 1]'(by omega)).toNat].sort
    all_goals
      try (rw [hsy, hsS] at hv; exact False.elim (hbad hv))
    rw [hsy, hsS] at hv
    rcases ite_some_none_eq hv with ⟨_, rfl⟩
    exact ⟨hc.1, by omega, ⟨by omega, by omega, h0, hselLt, hS, hV⟩, rfl⟩

public theorem vnrm_fallback {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec} {pref : Array ValidNodeInfo}
    {r : NodeRec} {info : ValidNodeInfo} (hlt : r.sortId.toNat < sorts.size) {op : NodeOp}
    (hop : NodeOp.ofUInt16? r.op = some op)
    (hfb : r.ar = .inline0 ∨ r.ar = .inline1 ∨ r.ar = .literal ∨
      (r.ar = .inline2 ∧ op ≠ .dtTester) ∨ (r.ar = .pooled ∧ op ≠ .dtUpdater))
    (hv : validateNodeRecMode? .fullDtQuant pool lits sorts syms symRecs pref r = some info) :
    validateNodeRec? pool lits sorts syms pref r = some info := by
  dsimp only [validateNodeRecMode?] at hv
  rw [dite_eq_left hlt] at hv
  change Option.bind (NodeOp.ofUInt16? r.op) _ = some info at hv
  rw [hop, Option.bind_some] at hv
  rcases hfb with har | har | har | ⟨har, hne⟩ | ⟨har, hne⟩
  · rw [har] at hv; exact hv
  · rw [har] at hv; exact hv
  · rw [har] at hv; exact hv
  · rw [har] at hv
    have hneB : ¬ (op == .dtTester) = true := fun hb =>
      hne (by cases op <;> first | rfl | cases hb)
    change (if (op == NodeOp.dtTester) = true then _ else _) = some info at hv
    rw [ite_eq_right hneB] at hv; exact hv
  · rw [har] at hv
    have hneB : ¬ (op == .dtUpdater) = true := fun hb =>
      hne (by cases op <;> first | rfl | cases hb)
    change (if (op == NodeOp.dtUpdater) = true then _ else _) = some info at hv
    rw [ite_eq_right hneB] at hv; exact hv

public theorem validateNodeRec?_of_mode_nonDt {wfMode : WfMode}
    {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec} {pref : Array ValidNodeInfo}
    {r : NodeRec} {info : ValidNodeInfo}
    (hvn : validateNodeRecMode? wfMode pool lits sorts syms symRecs pref r = some info)
    (hfb : r.ar = .inline0 ∨ r.ar = .inline1 ∨ r.ar = .literal ∨
      (r.ar = .inline2 ∧ r.op ≠ NodeOp.dtTester.toUInt16) ∨
      (r.ar = .pooled ∧ r.op ≠ NodeOp.dtUpdater.toUInt16)) :
    validateNodeRec? pool lits sorts syms pref r = some info := by
  cases wfMode with
  | qfBasic => exact hvn
  | fullDtQuant =>
    rcases vnrm_head hvn with ⟨hlt, op, hop⟩
    have hopEq := NodeOp.toUInt16_of_ofUInt16? hop
    apply vnrm_fallback hlt hop _ hvn
    rcases hfb with h0 | h1 | hL | ⟨h2, hneT⟩ | ⟨hP, hneU⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl hL))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, fun he => hneT (hopEq ▸ he ▸ rfl)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hP, fun he => hneU (hopEq ▸ he ▸ rfl)⟩)))

public theorem validateNodeRecMode?_sort_eq {wfMode : WfMode}
    {allSorts : Array SmtSort} (r : NodeRec) (info : ValidNodeInfo)
    (pool : Array UInt32) (lits : Array UInt64) (sorts : Array SmtSort)
    (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec) (pref : Array ValidNodeInfo)
    (hpfxSr : ArrayPrefix sorts allSorts)
    (hvn : validateNodeRecMode? wfMode pool lits sorts syms symRecs pref r = some info) :
    ∃ hlt : r.sortId.toNat < sorts.size,
      info.sort = allSorts[r.sortId.toNat]'(Nat.lt_of_lt_of_le hlt hpfxSr.1) := by
  have hbase : ∀ (hv0 : validateNodeRec? pool lits sorts syms pref r = some info),
      ∃ hlt : r.sortId.toNat < sorts.size, info.sort = sorts[r.sortId.toNat] := by
    intro hv0
    rcases vnr_head hv0 with ⟨hlt, op, hop⟩
    refine ⟨hlt, ?_⟩
    cases har : r.ar with
    | symRef => exact (vnr_symRef hlt hop har hv0).2.2.2
    | symApp => exact (vnr_symApp hlt hop har hv0).2.2.2.2.2
    | literal => exact (vnr_literal hlt hop har hv0).2
    | inline0 => exact (vnr_inline0 hlt hop har hv0).2.2
    | inline1 => exact (vnr_inline1 hlt hop har hv0).2.2
    | inline2 => exact (vnr_inline2 hlt hop har hv0).2.2.2
    | pooled => exact (vnr_pooled hlt hop har hv0).2.2.2.2
  have hres : ∃ hlt : r.sortId.toNat < sorts.size, info.sort = sorts[r.sortId.toNat] := by
    cases wfMode with
    | qfBasic => exact hbase hvn
    | fullDtQuant =>
      rcases vnrm_head hvn with ⟨hlt, op, hop⟩
      refine ⟨hlt, ?_⟩
      cases har : r.ar with
      | symRef => exact (vnrm_symRef hlt hop har hvn).2.2.2
      | symApp => exact (vnrm_symApp hlt hop har hvn).2.2.2.2.2
      | literal => exact (hbase (vnrm_fallback hlt hop (Or.inr <| Or.inr <| Or.inl har) hvn)).2
      | inline0 => exact (hbase (vnrm_fallback hlt hop (Or.inl har) hvn)).2
      | inline1 => exact (hbase (vnrm_fallback hlt hop (Or.inr <| Or.inl har) hvn)).2
      | inline2 =>
        by_cases hdt : op == .dtTester
        · have hopT : op = .dtTester := by cases op <;> first | rfl | cases hdt
          subst hopT
          exact (vnrm_dtTester hlt hop har hvn).2.2
        · have hne : op ≠ .dtTester := fun heq => by subst heq; exact hdt rfl
          have hf := vnrm_fallback hlt hop (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨har, hne⟩) hvn
          exact (hbase hf).2
      | pooled =>
        by_cases hdt : op == .dtUpdater
        · have hopU : op = .dtUpdater := by cases op <;> first | rfl | cases hdt
          subst hopU
          exact (vnrm_dtUpdater hlt hop har hvn).2.2.2
        · have hne : op ≠ .dtUpdater := fun heq => by subst heq; exact hdt rfl
          have hf := vnrm_fallback hlt hop (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨har, hne⟩) hvn
          exact (hbase hf).2
  rcases hres with ⟨hlt, hsortEq⟩
  have h1 := hpfxSr.2 r.sortId.toNat hlt
  rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hlt hpfxSr.1)] at h1
  exact ⟨hlt, by rw [hsortEq, Option.some.inj h1]⟩

public theorem extractPoolChildren?_bounds (pool : Array UInt32) (bound : Nat) :
    ∀ (cnt off : Nat) {cs : List Nat},
      extractPoolChildren? pool bound off cnt = some cs →
      cs.length = cnt ∧
      ∀ j (_hj : j < cnt),
        ∃ hlt : off + j < pool.size,
          (pool[off + j]'hlt).toNat < bound ∧ cs[j]? = some (pool[off + j]'hlt).toNat
  | 0, _, cs, h => by
    simp only [extractPoolChildren?, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, off, cs, h => by
    dsimp only [extractPoolChildren?] at h
    by_cases hOff : off < pool.size
    · simp only [hOff, ↓reduceDIte] at h
      cases hrec : extractPoolChildren? pool bound (off + 1) k with
      | none =>
        rw [hrec] at h; dsimp only at h
        by_cases hBnd : pool[off].toNat < bound
        · simp only [hBnd, ↓reduceIte] at h; cases h
        · simp only [hBnd, ↓reduceIte] at h; cases h
      | some rest =>
        rw [hrec] at h; dsimp only at h
        by_cases hBnd : pool[off].toNat < bound
        · simp only [hBnd, ↓reduceIte, Option.some.injEq] at h
          subst h
          rcases extractPoolChildren?_bounds pool bound k (off + 1) hrec with ⟨hlen, hitems⟩
          refine ⟨by simp only [List.length_cons, hlen], fun j hj => ?_⟩
          cases j with
          | zero =>
            exact ⟨by simpa using hOff, by simpa using hBnd, rfl⟩
          | succ j' =>
            rcases hitems j' (Nat.lt_of_succ_lt_succ hj) with ⟨hltJ, hbndJ, hgetJ⟩
            have hidx : off + 1 + j' = off + (j' + 1) := by omega
            have hltJ' : off + (j' + 1) < pool.size := by omega
            have hEq : (pool[off + 1 + j']'hltJ) = (pool[off + (j' + 1)]'hltJ') :=
              Option.some.inj (by
                rw [← Array.getElem?_eq_getElem hltJ, ← Array.getElem?_eq_getElem hltJ', hidx])
            refine ⟨hltJ', by rwa [← hEq], ?_⟩
            rw [List.getElem?_cons_succ, hgetJ, hEq]
        · simp only [hBnd, ↓reduceIte] at h; cases h
    · rw [dite_eq_right hOff] at h; cases h

public theorem extractLitLimbs?_bounds (lits : Array UInt64) :
    ∀ (cnt off : Nat), off + cnt ≤ lits.size →
      ∃ limbs, extractLitLimbs? lits off cnt = some limbs ∧
        limbs.length = cnt ∧
        ∀ j (_hj : j < cnt) (hlt : off + j < lits.size), limbs[j]? = some (lits[off + j]'hlt)
  | 0, _, _ => ⟨[], rfl, rfl, fun _ hj _ => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, off, hle => by
    have hOff : off < lits.size := by omega
    rcases extractLitLimbs?_bounds lits k (off + 1) (by omega) with ⟨rest, hrec, hlen, hitems⟩
    refine ⟨lits[off]'hOff :: rest, ?_, by simp [hlen], fun j hj hlt => ?_⟩
    · dsimp only [extractLitLimbs?]; simp only [hOff, ↓reduceDIte, hrec]
    · cases j with
      | zero => simp
      | succ j' =>
        have hlt' : off + 1 + j' < lits.size := by omega
        have heqIdx : off + 1 + j' = off + (j' + 1) := by omega
        rw [List.getElem?_cons_succ, hitems j' (Nat.lt_of_succ_lt_succ hj) hlt']
        exact Option.some.injEq _ _ |>.mpr (Option.some.inj (by
          rw [← Array.getElem?_eq_getElem hlt', ← Array.getElem?_eq_getElem hlt, heqIdx]))

public theorem validateDagTablesMode?_tables {wfMode : WfMode} {p : Prob} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hvt : validateDagTablesMode? wfMode ⟨p, c⟩ = some (allSorts, allSyms, allNodes)) :
    ∃ pSorts pSyms pNodes,
      resolveSortTableMode? wfMode p.sorts.toList #[] = some pSorts ∧
      resolveSymTableMode? wfMode p.pool pSorts p.syms.toList #[] = some pSyms ∧
      validateNodeTableMode? wfMode p.pool p.lits pSorts pSyms p.syms
        p.nodes.toList #[] = some pNodes ∧
      resolveSortTableMode? wfMode c.sortsX.toList pSorts = some allSorts ∧
      resolveSymTableMode? wfMode c.poolX allSorts c.symsX.toList pSyms = some allSyms ∧
      validateNodeTableMode? wfMode c.poolX c.litsX allSorts allSyms (p.syms ++ c.symsX)
        c.nodesX.toList pNodes = some allNodes := by
  cases wfMode with
  | qfBasic =>
    rcases (⟨p, c⟩ : DagView).validateTables?_inv hvt with
      ⟨_, pSorts, pSyms, pNodes, hvp, hsC', hsyC', hnC', _, _, _, _, _, _, _⟩
    rcases validateProbTables?_inv hvp with ⟨_, _, _, _, _, _, hsP', hsyP', hnP', _, _⟩
    exact ⟨pSorts, pSyms, pNodes,
      by simp only [resolveSortTableMode?]; exact hsP',
      by simp only [resolveSymTableMode?]; exact hsyP',
      by simp only [validateNodeTableMode?]; exact hnP',
      by simp only [resolveSortTableMode?]; exact hsC',
      by simp only [resolveSymTableMode?]; exact hsyC',
      by simp only [validateNodeTableMode?]; exact hnC'⟩
  | fullDtQuant =>
    dsimp only [validateDagTablesMode?] at hvt
    by_cases hcWfB : c.wellFramedB = true
    · simp only [hcWfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind]
        at hvt
      cases hvp : validateProbTablesMode? .fullDtQuant p with
      | none => rw [hvp] at hvt; cases hvt
      | some pt =>
        rcases pt with ⟨pSorts, pSyms, pNodes⟩; simp only [hvp] at hvt
        cases hsC' : resolveSortTableMode? .fullDtQuant c.sortsX.toList pSorts with
        | none => rw [hsC'] at hvt; cases hvt
        | some aSorts =>
          simp only [hsC'] at hvt
          cases hsyC' : resolveSymTableMode? .fullDtQuant c.poolX aSorts c.symsX.toList pSyms with
          | none => rw [hsyC'] at hvt; cases hvt
          | some aSyms =>
            simp only [hsyC'] at hvt
            cases hnC' : validateNodeTableMode? .fullDtQuant c.poolX c.litsX aSorts aSyms
                (p.syms ++ c.symsX) c.nodesX.toList pNodes with
            | none => rw [hnC'] at hvt; cases hvt
            | some aNodes =>
              simp only [hnC', Option.some.injEq, Prod.mk.injEq] at hvt
              rcases hvt with ⟨rfl, rfl, rfl⟩
              dsimp only [validateProbTablesMode?] at hvp
              by_cases hpWfB : p.wellFramedB = true
              · simp only [hpWfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  Bind.bind, Option.bind] at hvp
                cases hsP' : resolveSortTableMode? .fullDtQuant p.sorts.toList #[] with
                | none => rw [hsP'] at hvp; cases hvp
                | some pS =>
                  simp only [hsP'] at hvp
                  cases hsyP' : resolveSymTableMode? .fullDtQuant p.pool pS p.syms.toList #[] with
                  | none => rw [hsyP'] at hvp; cases hvp
                  | some pSy =>
                    simp only [hsyP'] at hvp
                    by_cases hdtB : dtDeclsWfWithTablesB pS pSy p.dt = true
                    · simp only [hdtB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvp
                      cases hnP' : validateNodeTableMode? .fullDtQuant p.pool p.lits pS pSy p.syms
                          p.nodes.toList #[] with
                      | none => rw [hnP'] at hvp; cases hvp
                      | some pN =>
                        simp only [hnP'] at hvp
                        by_cases habB : (allBoolNodeIdsB pN p.asserts.toList &&
                            allBoolNodeIdsB pN p.lemmas.toList) = true
                        · simp only [habB, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hvp
                          rcases hvp with ⟨rfl, rfl, rfl⟩
                          exact ⟨pS, pSy, pN, rfl, by rw [hsyP'], by rw [hnP'],
                            by rw [hsC'], by rw [hsyC'], by rw [hnC']⟩
                        · simp only [habB, Bool.false_eq_true, ↓reduceIte] at hvp; cases hvp
                    · simp only [hdtB, Bool.not_false, ↓reduceIte] at hvp; cases hvp
              · simp only [hpWfB, Bool.not_false, ↓reduceIte] at hvp; cases hvp
    · simp only [hcWfB, Bool.not_false, ↓reduceIte] at hvt; cases hvt

/-- Master structural & sort-packing inversion of `RawDagCtx` (`qfBasic` and `fullDtQuant`). -/
public theorem rawDagCtx_inv {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) :
    let d : DagView := ⟨p, c⟩
    p.WellFramed ∧ c.WellFramed ∧
    p.header = (probHdrAt in0).toWire ∧
    c.header = (certHdrAt cert).toWire ∧
    p.sorts.size = p.header.nSorts.toNat ∧
    p.syms.size = p.header.nSyms.toNat ∧
    p.nodes.size = p.header.nNodes.toNat ∧
    p.pool.size = p.header.nPool.toNat ∧
    p.lits.size = p.header.nLit.toNat ∧
    p.dt.size = p.header.nDt.toNat ∧
    c.sortsX.size = c.header.nSortsX.toNat ∧
    c.symsX.size = c.header.nSymsX.toNat ∧
    c.nodesX.size = c.header.nNodesX.toNat ∧
    c.poolX.size = c.header.nPoolX.toNat ∧
    c.litsX.size = c.header.nLitX.toNat ∧
    c.steps.size = c.header.nSteps.toNat ∧
    allSorts = d.resolvedSortsExt ∧
    (wfMode = .qfBasic →
      allSorts = d.resolvedSorts ∧ ∀ nid, d.nodeSortExt nid = d.nodeSort nid) ∧
    allSorts.size = d.nSorts ∧
    allSyms.size = d.nSyms ∧
    allNodes.size = d.nNodes ∧
    (∀ sid (hs : sid < allSorts.size),
      SortPackMatches allSorts[sid] (rawSortPack in0 cert p.sorts.size sid)) ∧
    (∀ nid (hn : nid < allNodes.size),
      (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
      allNodes[nid].sort = d.nodeSortExt nid ∧
      SortPackMatches (d.nodeSortExt nid) (rawNodeSpack in0 cert nid)) := by
  dsimp only
  rcases hctx with ⟨hdag, hsp, hdc, hvt, _, _⟩
  have hpHdr := (probHeader_of_splitIn0 hsp).1
  have hcHdr := (certHeader_of_decodeCert hdc).1
  rcases eq_append_of_splitIn0 hsp with ⟨hpWf, _, _⟩
  rcases toBytes_of_decodeCert hdc with ⟨_, hcWf⟩
  have hpWf' := hpWf; unfold Prob.WellFramed Prob.wellFramedB at hpWf'
  simp only [Bool.and_eq_true, beq_iff_eq] at hpWf'
  rcases hpWf' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hsP⟩, hsyP⟩, hnP⟩, hpoP⟩, hliP⟩, _⟩, _⟩, hdtP⟩, _⟩, _⟩
  have hcWf' := hcWf; unfold Cert.WellFramed Cert.wellFramedB at hcWf'
  simp only [Bool.and_eq_true, beq_iff_eq] at hcWf'
  rcases hcWf' with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hsC⟩, hsyC⟩, hnC⟩, hpoC⟩, hliC⟩, hstC⟩, _⟩, _⟩, _⟩, _⟩
  rcases validateDagTablesMode?_tables hvt with
    ⟨pSorts, pSyms, pNodes, hsP', hsyP', hnP', hsC', hsyC', hnC'⟩
  rcases resolveSortTableMode?_inv wfMode p.sorts.toList #[] pSorts hsP' with
    ⟨hpSortsExt, hpSortsQf, _, hpSortsSz, hpSortsItems⟩
  rcases resolveSortTableMode?_inv wfMode c.sortsX.toList pSorts allSorts hsC' with
    ⟨haSortsExt, haSortsQf, hpfxS, haSortsSz, hcSortsItems⟩
  rcases resolveSymTableMode?_size wfMode p.pool pSorts p.syms.toList #[] pSyms hsyP' with
    ⟨_, hpSymsSz⟩
  rcases resolveSymTableMode?_size wfMode c.poolX allSorts c.symsX.toList pSyms allSyms hsyC' with
    ⟨_, haSymsSz⟩
  rcases validateNodeTableMode?_inv wfMode p.pool p.lits pSorts pSyms p.syms
    p.nodes.toList #[] pNodes hnP' with ⟨_, hpNodesSz, hpNodesItems⟩
  rcases validateNodeTableMode?_inv wfMode c.poolX c.litsX allSorts allSyms (p.syms ++ c.symsX)
    c.nodesX.toList pNodes allNodes hnC' with ⟨hpfxN, haNodesSz, hcNodesItems⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList]
    at hpSortsSz hpSymsSz hpNodesSz haSortsSz haSymsSz haNodesSz
  rw [hpSortsSz] at haSortsSz
  rw [hpSymsSz] at haSymsSz
  rw [hpNodesSz] at haNodesSz
  have haSortsEq : allSorts = (⟨p, c⟩ : DagView).resolvedSortsExt := by
    rw [haSortsExt, hpSortsExt]; rfl
  have hqfSorts : wfMode = .qfBasic →
      allSorts = (⟨p, c⟩ : DagView).resolvedSorts ∧
      ∀ nid, (⟨p, c⟩ : DagView).nodeSortExt nid = (⟨p, c⟩ : DagView).nodeSort nid := by
    intro hqf
    have haQf : allSorts = (⟨p, c⟩ : DagView).resolvedSorts := by
      rw [haSortsQf hqf, hpSortsQf hqf]; rfl
    refine ⟨haQf, fun nid => ?_⟩
    unfold DagView.nodeSortExt DagView.nodeSort DagView.sortOfExt DagView.sortOf
    cases ({ prob := p, cert := c } : DagView).nodeRec? nid
    · rfl
    · dsimp only; rw [← haSortsEq, ← haQf]
  have hsortPack : ∀ sid (hs : sid < allSorts.size),
      SortPackMatches allSorts[sid] (rawSortPack in0 cert p.sorts.size sid) := by
    intro sid hs
    by_cases hlt : sid < p.sorts.size
    · rcases hpSortsItems sid (by simpa using hlt) with ⟨pref, s, _, _, hgetP, hres⟩
      simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hgetP hres
      have hgetAll : allSorts[sid] = s := by
        have h1 := hpfxS.2 sid (by omega)
        have h2 : pSorts[sid]'(by omega) = s :=
          Option.some.inj ((Array.getElem?_eq_getElem (by omega)).symm.trans hgetP)
        rw [Array.getElem?_eq_getElem hs] at h1
        exact Option.some.inj (h1.trans (congrArg some h2))
      rw [hgetAll]
      have hw := rawSortRec_toWire?_of_decode hsp hdc (sid := sid) (by omega)
      simp only [DagView.sortRec?, hlt, ↓reduceDIte] at hw
      exact sortPackMatches_of_resolveSortRecMode? hw hres
    · have hltX : sid - p.sorts.size < c.sortsX.size := by omega
      rcases hcSortsItems (sid - p.sorts.size) (by simpa using hltX) with
        ⟨pref, s, _, _, hgetAll?, hres⟩
      rw [hpSortsSz, show p.sorts.size + (sid - p.sorts.size) = sid by omega] at hgetAll?
      have hgetAll : allSorts[sid] = s :=
        Option.some.inj ((Array.getElem?_eq_getElem hs).symm.trans hgetAll?)
      rw [hgetAll]; rw [Array.getElem_toList] at hres
      have hw := rawSortRec_toWire?_of_decode hsp hdc (sid := sid) (by omega)
      simp only [DagView.sortRec?, hlt, hltX, ↓reduceDIte] at hw
      exact sortPackMatches_of_resolveSortRecMode? hw hres
  have hnodePack : ∀ nid (hn : nid < allNodes.size),
      (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
      allNodes[nid].sort = (⟨p, c⟩ : DagView).nodeSortExt nid ∧
      SortPackMatches ((⟨p, c⟩ : DagView).nodeSortExt nid) (rawNodeSpack in0 cert nid) := by
    intro nid hn
    have hsortBoundEq : rawSortBound true in0 cert = allSorts.size := by
      unfold rawSortBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr, ← hsP, ← hsC, haSortsSz]
    have hwNode := rawNodeRec_toWire?_of_decode hsp hdc (tid := nid) (by omega)
    have hsidMatch : ∀ r : NodeRec, (rawNodeRec in0 cert nid).toWire? = some r →
        (rawNodeRec in0 cert nid).sort_id.toNat = r.sortId.toNat := by
      intro r hr
      unfold CpcNodeRec.toWire? NodeRec.ofRaw? at hr
      dsimp only at hr
      cases hopt : ArityCode.ofUInt16?
          ((UInt32.ofBitVec (rawNodeRec in0 cert nid).op_ar) >>> 16).toUInt16 with
      | none => simp [hopt] at hr
      | some ar =>
        simp only [hopt, Bind.bind, Option.bind, Option.some.injEq] at hr
        rw [← hr]; rfl
    by_cases hlt : nid < p.nodes.size
    · rcases hpNodesItems nid (by simpa using hlt) with ⟨pref, info, _, _, hgetP, hvn⟩
      simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hgetP hvn
      have hgetAll : allNodes[nid] = info := by
        have h1 := hpfxN.2 nid (by omega)
        have h2 : pNodes[nid]'(by omega) = info :=
          Option.some.inj ((Array.getElem?_eq_getElem (by omega)).symm.trans hgetP)
        rw [Array.getElem?_eq_getElem hn] at h1
        exact Option.some.inj (h1.trans (congrArg some h2))
      rcases validateNodeRecMode?_sort_eq p.nodes[nid] info p.pool p.lits pSorts pSyms
        p.syms pref hpfxS hvn with ⟨hsidLtP, hinfoSort⟩
      simp only [DagView.nodeRec?, hlt, ↓reduceDIte] at hwNode
      have hsidEq := hsidMatch p.nodes[nid] hwNode
      have hsidLtAll : p.nodes[nid].sortId.toNat < allSorts.size :=
        Nat.lt_of_lt_of_le hsidLtP hpfxS.1
      have hnsEq : (⟨p, c⟩ : DagView).nodeSortExt nid = allSorts[p.nodes[nid].sortId.toNat] := by
        unfold DagView.nodeSortExt DagView.sortOfExt
        simp only [DagView.nodeRec?, hlt, ↓reduceDIte, ← haSortsEq,
          Array.getElem?_eq_getElem hsidLtAll, Option.getD_some]
      refine ⟨by rw [hsortBoundEq, hsidEq]; exact hsidLtAll, by rw [hgetAll, hinfoSort, hnsEq], ?_⟩
      rw [hnsEq]
      unfold rawNodeSpack; dsimp only
      rw [← hpHdr, ← hsP, hsidEq]
      exact hsortPack _ hsidLtAll
    · have hltX : nid - p.nodes.size < c.nodesX.size := by omega
      rcases hcNodesItems (nid - p.nodes.size) (by simpa using hltX) with
        ⟨pref, info, _, _, hgetAll?, hvn⟩
      rw [hpNodesSz, show p.nodes.size + (nid - p.nodes.size) = nid by omega] at hgetAll?
      have hgetAll : allNodes[nid] = info :=
        Option.some.inj ((Array.getElem?_eq_getElem hn).symm.trans hgetAll?)
      rw [Array.getElem_toList] at hvn
      have hpfxSelf : ArrayPrefix allSorts allSorts :=
        ⟨Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩
      rcases validateNodeRecMode?_sort_eq c.nodesX[nid - p.nodes.size] info c.poolX c.litsX
        allSorts allSyms (p.syms ++ c.symsX) pref hpfxSelf hvn with ⟨hsidLtAll, hinfoSort⟩
      simp only [DagView.nodeRec?, hlt, hltX, ↓reduceDIte] at hwNode
      have hsidEq := hsidMatch c.nodesX[nid - p.nodes.size] hwNode
      have hnsEq : (⟨p, c⟩ : DagView).nodeSortExt nid =
          allSorts[c.nodesX[nid - p.nodes.size].sortId.toNat] := by
        unfold DagView.nodeSortExt DagView.sortOfExt
        simp only [DagView.nodeRec?, hlt, hltX, ↓reduceDIte, ← haSortsEq,
          Array.getElem?_eq_getElem hsidLtAll, Option.getD_some]
      refine ⟨by rw [hsortBoundEq, hsidEq]; exact hsidLtAll, by rw [hgetAll, hinfoSort, hnsEq], ?_⟩
      rw [hnsEq]
      unfold rawNodeSpack; dsimp only
      rw [← hpHdr, ← hsP, hsidEq]
      exact hsortPack _ hsidLtAll
  exact ⟨hpWf, hcWf, hpHdr, hcHdr, hsP, hsyP, hnP, hpoP, hliP, hdtP,
    hsC, hsyC, hnC, hpoC, hliC, hstC, haSortsEq, hqfSorts,
    by unfold DagView.nSorts; omega,
    by unfold DagView.nSyms; omega,
    by unfold DagView.nNodes; omega,
    hsortPack, hnodePack⟩

public theorem validateNodeRec?_bounds (wfM : WfMode)
    {r : NodeRec} {info : ValidNodeInfo}
    {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {pref : Array ValidNodeInfo}
    {totSyms : Nat} (hsymsLe : syms.size ≤ totSyms)
    (hv0 : validateNodeRec? pool lits sorts syms pref r = some info) :
    (∃ op, NodeOp.ofUInt16? r.op = some op) ∧
    (r.ar = .inline0 → r.a0 = 0 ∧ r.a1 = 0) ∧
    (r.ar = .inline1 → r.a0.toNat < pref.size ∧ r.a1 = 0) ∧
    (r.ar = .inline2 →
      (r.op = NodeOp.dtTester.toUInt16 ∧ wfM = .fullDtQuant ∧
        r.a0.toNat < totSyms ∧ r.a1.toNat < pref.size) ∨
      (r.op ≠ NodeOp.dtTester.toUInt16 ∧ r.a0.toNat < pref.size ∧ r.a1.toNat < pref.size)) ∧
    (r.ar = .pooled →
      r.a0.toNat + r.a1.toNat ≤ pool.size ∧
      ((r.op = NodeOp.dtUpdater.toUInt16 ∧ wfM = .fullDtQuant ∧ r.a1.toNat = 3 ∧
        ∀ (h0 : r.a0.toNat < pool.size) (h1 : r.a0.toNat + 1 < pool.size)
          (h2 : r.a0.toNat + 2 < pool.size),
          (pool[r.a0.toNat]'h0).toNat < totSyms ∧
          (pool[r.a0.toNat + 1]'h1).toNat < pref.size ∧
          (pool[r.a0.toNat + 2]'h2).toNat < pref.size) ∨
       (r.op ≠ NodeOp.dtUpdater.toUInt16 ∧ 2 ≤ r.a1.toNat ∧
        ∀ j (_hj : j < r.a1.toNat) (h : r.a0.toNat + j < pool.size),
          (pool[r.a0.toNat + j]'h).toNat < pref.size))) ∧
    (r.ar = .literal → r.a0.toNat + r.a1.toNat ≤ lits.size) ∧
    (r.ar = .symRef → r.op = NodeOp.symRef.toUInt16 ∧ r.a1 = 0 ∧ r.a0.toNat < totSyms) ∧
    (r.ar = .symApp →
      r.op = NodeOp.symApp.toUInt16 ∧ 2 ≤ r.a1.toNat ∧ r.a0.toNat + r.a1.toNat ≤ pool.size ∧
      ∀ (h0 : r.a0.toNat < pool.size),
        (pool[r.a0.toNat]'h0).toNat < totSyms ∧
        ∀ j (_hj : j < r.a1.toNat - 1) (h : r.a0.toNat + 1 + j < pool.size),
          (pool[r.a0.toNat + 1 + j]'h).toNat < pref.size) := by
  rcases vnr_head hv0 with ⟨hlt, op, hop⟩
  have hopEq := NodeOp.toUInt16_of_ofUInt16? hop
  refine ⟨⟨op, hop⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro har
    rcases vnr_inline0 hlt hop har hv0 with ⟨ha0, ha1, _⟩
    exact ⟨ha0, ha1⟩
  · intro har
    rcases vnr_inline1 hlt hop har hv0 with ⟨ha0, ha1, _⟩
    exact ⟨ha0, ha1⟩
  · intro har
    rcases vnr_inline2 hlt hop har hv0 with ⟨hne, ha0, ha1, _⟩
    exact Or.inr ⟨hne, ha0, ha1⟩
  · intro har
    rcases vnr_pooled hlt hop har hv0 with ⟨hne, hge2, hsum, ⟨cs, hex⟩, _⟩
    rcases extractPoolChildren?_bounds pool pref.size r.a1.toNat r.a0.toNat hex with ⟨_, hitems⟩
    exact ⟨hsum, Or.inr ⟨hne, hge2, fun j hj _ => (hitems j hj).2.1⟩⟩
  · intro har
    exact (vnr_literal hlt hop har hv0).1
  · intro har
    rcases vnr_symRef hlt hop har hv0 with ⟨hopS, ha1, hsym, _⟩
    exact ⟨by rw [← hopEq, hopS], ha1, Nat.lt_of_lt_of_le hsym hsymsLe⟩
  · intro har
    rcases vnr_symApp hlt hop har hv0 with ⟨hopA, hge2, hsum, ⟨_, hsym⟩, ⟨cs, hex⟩, _⟩
    rcases extractPoolChildren?_bounds pool pref.size (r.a1.toNat - 1) (r.a0.toNat + 1) hex with
      ⟨_, hitems⟩
    exact ⟨by rw [← hopEq, hopA], hge2, hsum, fun _ =>
      ⟨Nat.lt_of_lt_of_le hsym hsymsLe, fun j hj _ => (hitems j hj).2.1⟩⟩

public theorem validateNodeRecMode?_bounds {wfMode : WfMode}
    {r : NodeRec} {info : ValidNodeInfo}
    {pool : Array UInt32} {lits : Array UInt64} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec} {pref : Array ValidNodeInfo}
    {totSyms : Nat} (hsymsLe : syms.size ≤ totSyms)
    (hvn : validateNodeRecMode? wfMode pool lits sorts syms symRecs pref r = some info) :
    (∃ op, NodeOp.ofUInt16? r.op = some op) ∧
    (r.ar = .inline0 → r.a0 = 0 ∧ r.a1 = 0) ∧
    (r.ar = .inline1 → r.a0.toNat < pref.size ∧ r.a1 = 0) ∧
    (r.ar = .inline2 →
      (r.op = NodeOp.dtTester.toUInt16 ∧ wfMode = .fullDtQuant ∧
        r.a0.toNat < totSyms ∧ r.a1.toNat < pref.size) ∨
      (r.op ≠ NodeOp.dtTester.toUInt16 ∧ r.a0.toNat < pref.size ∧ r.a1.toNat < pref.size)) ∧
    (r.ar = .pooled →
      r.a0.toNat + r.a1.toNat ≤ pool.size ∧
      ((r.op = NodeOp.dtUpdater.toUInt16 ∧ wfMode = .fullDtQuant ∧ r.a1.toNat = 3 ∧
        ∀ (h0 : r.a0.toNat < pool.size) (h1 : r.a0.toNat + 1 < pool.size)
          (h2 : r.a0.toNat + 2 < pool.size),
          (pool[r.a0.toNat]'h0).toNat < totSyms ∧
          (pool[r.a0.toNat + 1]'h1).toNat < pref.size ∧
          (pool[r.a0.toNat + 2]'h2).toNat < pref.size) ∨
       (r.op ≠ NodeOp.dtUpdater.toUInt16 ∧ 2 ≤ r.a1.toNat ∧
        ∀ j (_hj : j < r.a1.toNat) (h : r.a0.toNat + j < pool.size),
          (pool[r.a0.toNat + j]'h).toNat < pref.size))) ∧
    (r.ar = .literal → r.a0.toNat + r.a1.toNat ≤ lits.size) ∧
    (r.ar = .symRef → r.op = NodeOp.symRef.toUInt16 ∧ r.a1 = 0 ∧ r.a0.toNat < totSyms) ∧
    (r.ar = .symApp →
      r.op = NodeOp.symApp.toUInt16 ∧ 2 ≤ r.a1.toNat ∧ r.a0.toNat + r.a1.toNat ≤ pool.size ∧
      ∀ (h0 : r.a0.toNat < pool.size),
        (pool[r.a0.toNat]'h0).toNat < totSyms ∧
        ∀ j (_hj : j < r.a1.toNat - 1) (h : r.a0.toNat + 1 + j < pool.size),
          (pool[r.a0.toNat + 1 + j]'h).toNat < pref.size) := by
  cases wfMode with
  | qfBasic => exact validateNodeRec?_bounds .qfBasic hsymsLe hvn
  | fullDtQuant =>
    rcases vnrm_head hvn with ⟨hlt, op, hop⟩
    have hopEq := NodeOp.toUInt16_of_ofUInt16? hop
    refine ⟨⟨op, hop⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro har
      have hf := vnrm_fallback hlt hop (Or.inl har) hvn
      exact (validateNodeRec?_bounds .fullDtQuant hsymsLe hf).2.1 har
    · intro har
      have hf := vnrm_fallback hlt hop (Or.inr <| Or.inl har) hvn
      exact (validateNodeRec?_bounds .fullDtQuant hsymsLe hf).2.2.1 har
    · intro har
      by_cases hdtT : op == .dtTester
      · have hopT : op = .dtTester := by cases op <;> first | rfl | cases hdtT
        subst hopT
        rcases vnrm_dtTester hlt hop har hvn with ⟨ha0, ha1, _⟩
        exact Or.inl ⟨hopEq.symm, rfl, Nat.lt_of_lt_of_le ha0 hsymsLe, ha1⟩
      · have hne : op ≠ .dtTester := fun heq => by subst heq; exact hdtT rfl
        have hf := vnrm_fallback hlt hop (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨har, hne⟩) hvn
        exact (validateNodeRec?_bounds .fullDtQuant hsymsLe hf).2.2.2.1 har
    · intro har
      by_cases hdtU : op == .dtUpdater
      · have hopU : op = .dtUpdater := by cases op <;> first | rfl | cases hdtU
        subst hopU
        rcases vnrm_dtUpdater hlt hop har hvn with ⟨ha1, hsum, ⟨_, _, _, hs0, hs1, hs2⟩, _⟩
        exact ⟨by omega, Or.inl ⟨hopEq.symm, rfl, ha1, fun _ _ _ =>
          ⟨Nat.lt_of_lt_of_le hs0 hsymsLe, hs1, hs2⟩⟩⟩
      · have hne : op ≠ .dtUpdater := fun heq => by subst heq; exact hdtU rfl
        have hf := vnrm_fallback hlt hop (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨har, hne⟩) hvn
        exact (validateNodeRec?_bounds .fullDtQuant hsymsLe hf).2.2.2.2.1 har
    · intro har
      have hf := vnrm_fallback hlt hop (Or.inr <| Or.inr <| Or.inl har) hvn
      exact (validateNodeRec?_bounds .fullDtQuant hsymsLe hf).2.2.2.2.2.1 har
    · intro har
      rcases vnrm_symRef hlt hop har hvn with ⟨hopS, ha1, hsym, _⟩
      exact ⟨by rw [← hopEq, hopS], ha1, Nat.lt_of_lt_of_le hsym hsymsLe⟩
    · intro har
      rcases vnrm_symApp hlt hop har hvn with ⟨hopA, hge2, hsum, ⟨_, hsym⟩, ⟨cs, hex⟩, _⟩
      rcases extractPoolChildren?_bounds pool pref.size (r.a1.toNat - 1) (r.a0.toNat + 1) hex with
        ⟨_, hitems⟩
      exact ⟨by rw [← hopEq, hopA], hge2, hsum, fun _ =>
        ⟨Nat.lt_of_lt_of_le hsym hsymsLe, fun j hj _ => (hitems j hj).2.1⟩⟩

/-- Per-node bounds & wire-field projection under `RawDagCtx`: extracts `< noneId` global bounds,
exact `rawNodeRec` bit-fields, child `< nid` bounds, and `poolForNode`/`litsForNode` slice bounds
so WP proofs never need to re-unpack `validateNodeTableMode?`. -/
public theorem nodeRec_bounds_of_rawDagCtx {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} {nr : NodeRec}
    (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) :
    let d : DagView := ⟨p, c⟩
    let raw := rawNodeRec in0 cert nid
    d.nSorts < noneId.toNat ∧
    d.nSyms < noneId.toNat ∧
    d.nNodes < noneId.toNat ∧
    raw.toWire? = some nr ∧
    raw.a0 = nr.a0.toBitVec ∧
    raw.a1 = nr.a1.toBitVec ∧
    raw.sort_id = nr.sortId.toBitVec ∧
    (raw.op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat ∧
    (raw.op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat ∧
    (∃ op, NodeOp.ofUInt16? nr.op = some op) ∧
    (nr.ar = .inline0 → nr.a0 = 0 ∧ nr.a1 = 0) ∧
    (nr.ar = .inline1 → nr.a0.toNat < nid ∧ nr.a1 = 0) ∧
    (nr.ar = .inline2 →
      (nr.op = NodeOp.dtTester.toUInt16 ∧ wfMode = .fullDtQuant ∧
        nr.a0.toNat < d.nSyms ∧ nr.a1.toNat < nid) ∨
      (nr.op ≠ NodeOp.dtTester.toUInt16 ∧ nr.a0.toNat < nid ∧ nr.a1.toNat < nid)) ∧
    (nr.ar = .pooled →
      nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode nid).size ∧
      ((nr.op = NodeOp.dtUpdater.toUInt16 ∧ wfMode = .fullDtQuant ∧ nr.a1.toNat = 3 ∧
        ∀ (h0 : nr.a0.toNat < (d.poolForNode nid).size)
          (h1 : nr.a0.toNat + 1 < (d.poolForNode nid).size)
          (h2 : nr.a0.toNat + 2 < (d.poolForNode nid).size),
          ((d.poolForNode nid)[nr.a0.toNat]'h0).toNat < d.nSyms ∧
          ((d.poolForNode nid)[nr.a0.toNat + 1]'h1).toNat < nid ∧
          ((d.poolForNode nid)[nr.a0.toNat + 2]'h2).toNat < nid) ∨
       (nr.op ≠ NodeOp.dtUpdater.toUInt16 ∧ 2 ≤ nr.a1.toNat ∧
        ∀ j (_hj : j < nr.a1.toNat) (h : nr.a0.toNat + j < (d.poolForNode nid).size),
          ((d.poolForNode nid)[nr.a0.toNat + j]'h).toNat < nid))) ∧
    (nr.ar = .literal → nr.a0.toNat + nr.a1.toNat ≤ (d.litsForNode nid).size) ∧
    (nr.ar = .symRef → nr.op = NodeOp.symRef.toUInt16 ∧ nr.a1 = 0 ∧ nr.a0.toNat < d.nSyms) ∧
    (nr.ar = .symApp →
      nr.op = NodeOp.symApp.toUInt16 ∧ 2 ≤ nr.a1.toNat ∧
      nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode nid).size ∧
      ∀ (h0 : nr.a0.toNat < (d.poolForNode nid).size),
        ((d.poolForNode nid)[nr.a0.toNat]'h0).toNat < d.nSyms ∧
        ∀ j (_hj : j < nr.a1.toNat - 1) (h : nr.a0.toNat + 1 + j < (d.poolForNode nid).size),
          ((d.poolForNode nid)[nr.a0.toNat + 1 + j]'h).toNat < nid) := by
  dsimp only
  have hinv := rawDagCtx_inv hctx
  rcases hinv with ⟨_, _, hpHdr, hcHdr, hsP, hsyP, hnP, _, _, _, hsC, hsyC, hnC, _, _, _,
    _, _, _, _, _, _, _⟩
  rcases hctx with ⟨hdag, hsp, hdc, hvt, _, _⟩
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨_, _, htotS, htotSy, htotN⟩
  have hnSortsLt : (⟨p, c⟩ : DagView).nSorts < noneId.toNat := by
    unfold DagView.nSorts; rw [hsP, hsC, hpHdr, hcHdr]; exact htotS
  have hnSymsLt : (⟨p, c⟩ : DagView).nSyms < noneId.toNat := by
    unfold DagView.nSyms; rw [hsyP, hsyC, hpHdr, hcHdr]; exact htotSy
  have hnNodesLt : (⟨p, c⟩ : DagView).nNodes < noneId.toNat := by
    unfold DagView.nNodes; rw [hnP, hnC, hpHdr, hcHdr]; exact htotN
  have hw := rawNodeRec_toWire?_of_decode hsp hdc hnid
  rw [hnr] at hw
  have hfields :
      (rawNodeRec in0 cert nid).a0 = nr.a0.toBitVec ∧
      (rawNodeRec in0 cert nid).a1 = nr.a1.toBitVec ∧
      (rawNodeRec in0 cert nid).sort_id = nr.sortId.toBitVec ∧
      ((rawNodeRec in0 cert nid).op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat ∧
      ((rawNodeRec in0 cert nid).op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat := by
    have hw' := hw
    unfold CpcNodeRec.toWire? NodeRec.ofRaw? at hw'
    dsimp only at hw'
    cases har : ArityCode.ofUInt16?
        ((UInt32.ofBitVec (rawNodeRec in0 cert nid).op_ar) >>> 16).toUInt16 with
    | none => simp [har] at hw'
    | some ar =>
      simp only [har, Bind.bind, Option.bind] at hw'
      have hwEq := Option.some.inj hw'
      have harBack : ar.toUInt16 =
          ((UInt32.ofBitVec (rawNodeRec in0 cert nid).op_ar) >>> 16).toUInt16 :=
        toUInt16_of_arityCodeOfUInt16? har
      rw [← hwEq]
      refine ⟨rfl, rfl, rfl, ?_, ?_⟩
      · apply BitVec.eq_of_toNat_eq
        change ((rawNodeRec in0 cert nid).op_ar &&& 0xFFFF#32).toNat =
          ((UInt32.ofBitVec (rawNodeRec in0 cert nid).op_ar).toUInt16.toNat) % 2 ^ 32
        have hlt16 : (UInt32.ofBitVec (rawNodeRec in0 cert nid).op_ar).toUInt16.toNat < 2 ^ 16 :=
          (UInt32.ofBitVec (rawNodeRec in0 cert nid).op_ar).toUInt16.toBitVec.isLt
        rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt16 (by decide)), BitVec.toNat_and]
        change (rawNodeRec in0 cert nid).op_ar.toNat &&& (2 ^ 16 - 1) =
          (rawNodeRec in0 cert nid).op_ar.toNat % 2 ^ 16
        exact Nat.and_two_pow_sub_one_eq_mod _ 16
      · rw [harBack]
        apply BitVec.eq_of_toNat_eq
        have hsh : ((rawNodeRec in0 cert nid).op_ar >>> 16).toNat < 2 ^ 16 := by
          rw [BitVec.toNat_ushiftRight]
          have := (rawNodeRec in0 cert nid).op_ar.isLt
          omega
        rw [BitVec.toNat_ofNat]
        change ((rawNodeRec in0 cert nid).op_ar >>> 16).toNat =
          (((rawNodeRec in0 cert nid).op_ar >>> 16).toNat % 2 ^ 16) % 2 ^ 32
        rw [Nat.mod_eq_of_lt hsh, Nat.mod_eq_of_lt (Nat.lt_trans hsh (by decide))]
  rcases validateDagTablesMode?_tables hvt with
    ⟨pSorts, pSyms, pNodes, _, hsyP', hnP', _, hsyC', hnC'⟩
  rcases resolveSymTableMode?_size wfMode p.pool pSorts p.syms.toList #[] pSyms hsyP' with
    ⟨_, hpSymsSz⟩
  rcases resolveSymTableMode?_size wfMode c.poolX allSorts c.symsX.toList pSyms allSyms hsyC' with
    ⟨_, haSymsSz⟩
  rcases validateNodeTableMode?_inv wfMode p.pool p.lits pSorts pSyms p.syms
    p.nodes.toList #[] pNodes hnP' with ⟨_, hpNodesSz, hpNodesItems⟩
  rcases validateNodeTableMode?_inv wfMode c.poolX c.litsX allSorts allSyms (p.syms ++ c.symsX)
    c.nodesX.toList pNodes allNodes hnC' with ⟨_, _, hcNodesItems⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList]
    at hpSymsSz haSymsSz hpNodesSz
  refine ⟨hnSortsLt, hnSymsLt, hnNodesLt, hw, hfields.1, hfields.2.1, hfields.2.2.1,
    hfields.2.2.2.1, hfields.2.2.2.2, ?_⟩
  by_cases hlt : nid < p.nodes.size
  · rcases hpNodesItems nid (by simpa using hlt) with ⟨pref, info, hpsz, _, _, hvn⟩
    simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hpsz hvn
    simp only [DagView.nodeRec?, hlt, ↓reduceDIte, Option.some.injEq] at hnr
    subst hnr
    have hpoolEq : (⟨p, c⟩ : DagView).poolForNode nid = p.pool := by
      simp [DagView.poolForNode, hlt]
    have hlitsEq : (⟨p, c⟩ : DagView).litsForNode nid = p.lits := by
      simp [DagView.litsForNode, hlt]
    have hsyLe : pSyms.size ≤ (⟨p, c⟩ : DagView).nSyms := by
      dsimp only [DagView.nSyms]; omega
    have hvB := validateNodeRecMode?_bounds hsyLe hvn
    rwa [hpsz, ← hpoolEq, ← hlitsEq] at hvB
  · have hltX : nid - p.nodes.size < c.nodesX.size := by
      dsimp only [DagView.nNodes] at hnid; omega
    rcases hcNodesItems (nid - p.nodes.size) (by simpa using hltX) with
      ⟨pref, info, hpsz, _, _, hvn⟩
    rw [hpNodesSz, show p.nodes.size + (nid - p.nodes.size) = nid by omega] at hpsz
    rw [Array.getElem_toList] at hvn
    simp only [DagView.nodeRec?, hlt, hltX, ↓reduceDIte, Option.some.injEq] at hnr
    subst hnr
    have hpoolEq : (⟨p, c⟩ : DagView).poolForNode nid = c.poolX := by
      simp [DagView.poolForNode, hlt]
    have hlitsEq : (⟨p, c⟩ : DagView).litsForNode nid = c.litsX := by
      simp [DagView.litsForNode, hlt]
    have hsyLe : allSyms.size ≤ (⟨p, c⟩ : DagView).nSyms := by
      dsimp only [DagView.nSyms]; omega
    have hvB := validateNodeRecMode?_bounds hsyLe hvn
    rwa [hpsz, ← hpoolEq, ← hlitsEq] at hvB

/-- Construct `RawDagCtx .qfBasic` directly from Phase-1 `RawCertTablesValid`. -/
public theorem rawDagCtx_qfBasic_of_rawCertTablesValid {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hv : RawCertTablesValid in0 cert)
    (hsp : splitIn0 in0 = some (p, rom))
    (hdc : decodeCert cert = some c)
    (hvt : ({ prob := p, cert := c } : DagView).validateTables? =
      some (allSorts, allSyms, allNodes)) :
    RawDagCtx .qfBasic in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
    ({ prob := p, cert := c } : DagView).QuantifierFree ∧
    p.header.nDt = 0 := by
  rcases certTablesValid_bridge hv with
    ⟨p', rom', c', _, _, _, hsp', hdc', _, _, hsb', hqf', _, _⟩
  rw [hsp] at hsp'; cases Option.some.inj hsp'
  rw [hdc] at hdc'; cases Option.some.inj hdc'
  have hpHdr := (probHeader_of_splitIn0 hsp).1
  have hndt0 : p.header.nDt = 0 := by rw [hpHdr]; exact hv.1.2.2.2.2.2.2
  exact ⟨⟨hdag, hsp, hdc, hvt, hsb', fun h => by cases h⟩, hqf', hndt0⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
