/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeBridge

/-!
# Inverse Byte-Offset Projections from `Wire.splitIn0` & `Wire.decodeCert` (`DecodeProj`)

Pure `<= std3` inverse projections recovering byte-slice and `u32AtBytes` equalities from
`splitIn0 in0 = some (p, rom)` and `decodeCert cert = some c` (used by `cpc_carve_work`,
`cpc_is_implies_node`, `cpc_validate_one_step`, and `cpc_validate_steps`, whose specifications
assume decoded `Prob` / `Cert` values without `RawCertTablesValid`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open LeanQbe.T.FC
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs

/-! ## 1. Arithmetic, Header Round-Trip & `encodeAlignedChunks` Slice Helpers -/

private theorem align8_of_mod8 {m : Nat} (hm : m % 8 = 0) : Wire.align8 m = m :=
  align8_add_of_mod8 hm 0

private theorem align8_mul16 (n : Nat) : Wire.align8 (n * 16) = 16 * n := by
  have h8 : (n * 16) % 8 = 0 := by
    rw [show (16 : Nat) = 2 * 8 from rfl, ← Nat.mul_assoc, Nat.mul_mod_left]
  rw [align8_of_mod8 h8, Nat.mul_comm]

private theorem align8_add_mul16 {off : Nat} (h : off % 8 = 0) (n : Nat) :
    Wire.align8 (off + n * 16) = off + 16 * n := by
  rw [align8_add_of_mod8 h, align8_mul16]

private theorem mod4_of_mod8 {n : Nat} (h : n % 8 = 0) : n % 4 = 0 := by
  have hd := Nat.div_add_mod n 8
  rw [h, Nat.add_zero] at hd
  rw [← hd, show (8 : Nat) = 4 * 2 from rfl, Nat.mul_assoc, Nat.mul_mod_right]

private theorem mul4_div4_add_of_mod8 {off : Nat} (h : off % 8 = 0) (i : Nat) :
    4 * (off / 4 + i) = off + i * 4 := by
  have hd := Nat.div_add_mod off 4
  rw [mod4_of_mod8 h, Nat.add_zero] at hd
  rw [Nat.mul_add, hd, Nat.mul_comm 4 i]

private theorem add_le_of_le_sub_pos {a b c : Nat} (ha : 0 < a) (h : a ≤ b - c) :
    c + a ≤ b := by
  have hcb : c ≤ b := Nat.le_of_lt (Nat.lt_of_sub_pos (Nat.lt_of_lt_of_le ha h))
  exact Nat.add_sub_of_le hcb ▸ Nat.add_le_add_left h c

private theorem add_le_of_take_length {α : Type} {xs ys : List α} {off k : Nat}
    (hk : 0 < k) (heq : (xs.drop off).take k = ys) (hyl : ys.length = k) :
    off + k ≤ xs.length := by
  have hmin : min k (xs.length - off) = k := by
    rw [← List.length_drop, ← List.length_take, heq, hyl]
  exact add_le_of_le_sub_pos hk (hmin ▸ Nat.min_le_right k _)

private theorem off_mul_add_le {off k i n len : Nat}
    (hi : i < n) (hbnd : off + k * n ≤ len) : off + k * i + k ≤ len := by
  rw [Nat.add_assoc, ← Nat.mul_succ]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left k hi) off) hbnd

private def probHeaderToCpc (h : ProbHeader) : CpcProbHdr :=
  ⟨h.magic.toBitVec, h.version.toBitVec, h.nSorts.toBitVec, h.nSyms.toBitVec,
   h.nNodes.toBitVec, h.nPool.toBitVec, h.nLit.toBitVec, h.nAsserts.toBitVec,
   h.nLemmas.toBitVec, h.nDt.toBitVec, h.probBytes.toBitVec, h.romBytes.toBitVec,
   h.reserved0.toBitVec, h.reserved1.toBitVec, h.reserved2.toBitVec, h.reserved3.toBitVec⟩

private theorem probHeaderToCpc_toWire (h : ProbHeader) :
    (probHeaderToCpc h).toWire = h := by
  cases h; rfl

private def certHeaderToCpc (h : CertHeader) : CpcCertHdr :=
  ⟨h.magic.toBitVec, h.version.toBitVec, h.nSortsX.toBitVec, h.nSymsX.toBitVec,
   h.nNodesX.toBitVec, h.nPoolX.toBitVec, h.nLitX.toBitVec, h.nSteps.toBitVec,
   h.stepWords.toBitVec, h.maxDepth.toBitVec, h.scratchBytes.toBitVec, h.auxBytes.toBitVec,
   h.reserved0.toBitVec, h.reserved1.toBitVec, h.reserved2.toBitVec, h.reserved3.toBitVec⟩

private theorem certHeaderToCpc_toWire (h : CertHeader) :
    (certHeaderToCpc h).toWire = h := by
  cases h; rfl

public theorem encodeChunksSpec_length {α : Type} (k : Nat) (enc : α → List UInt8) :
    ∀ (xs : List α), (∀ x ∈ xs, (enc x).length = k) →
      (encodeChunksSpec enc xs).length = xs.length * k
  | [], _ => (Nat.zero_mul k).symm
  | x :: xs, h => by
    simp only [encodeChunksSpec, List.length_append,
      h x (List.mem_cons_self ..),
      encodeChunksSpec_length k enc xs (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

public theorem encodeAlignedChunks_length {α : Type} (k : Nat) (enc : α → List UInt8)
    (xs : List α) (h : ∀ x ∈ xs, (enc x).length = k) :
    (encodeAlignedChunks k enc xs).length = Wire.align8 (xs.length * k) := by
  unfold encodeAlignedChunks zeroPadBytes pad8Count
  rw [List.length_append, encodeChunks_eq_spec, encodeChunksSpec_length k enc xs h,
    List.length_replicate, Nat.add_sub_of_le (le_align8_self _)]

private theorem encodeAligned_array_len {α : Type} {k n : Nat} (enc : α → List UInt8)
    (xs : Array α) (hlen : ∀ x, (enc x).length = k) (hsz : xs.size = n) :
    (encodeAlignedChunks k enc xs.toList).length = Wire.align8 (n * k) := by
  rw [encodeAlignedChunks_length k enc xs.toList (fun x _ => hlen x), Array.length_toList, hsz]

private theorem encodeChunksSpec_item_slice {α : Type} (k : Nat) (enc : α → List UInt8) :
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
    exact encodeChunksSpec_item_slice k enc xs rest i (Nat.lt_of_succ_lt_succ hi)
      (fun y hy => h y (List.mem_cons_of_mem _ hy))

public theorem encodeAlignedChunks_item_slice {α : Type} (k : Nat) (enc : α → List UInt8)
    (xs : List α) (rest : List UInt8) {i : Nat} (hi : i < xs.length)
    (h : ∀ x ∈ xs, (enc x).length = k) :
    (((encodeAlignedChunks k enc xs ++ rest).drop (i * k)).take k) = enc (xs[i]'hi) := by
  unfold encodeAlignedChunks
  rw [List.append_assoc, encodeChunks_eq_spec]
  exact encodeChunksSpec_item_slice k enc xs _ i hi h

private theorem u32ToBytesLE_len (x : UInt32) : (u32ToBytesLE x).length = 4 := rfl
private theorem u64ToBytesLE_len (x : UInt64) : (u64ToBytesLE x).length = 8 := rfl

private theorem certHeader_layout_stepOff (ch : CertHeader) :
    ch.layout.stepOff =
      64 + (Wire.align8 (ch.nSortsX.toNat * recordBytes) +
        (Wire.align8 (ch.nSymsX.toNat * recordBytes) +
          (Wire.align8 (ch.nNodesX.toNat * recordBytes) +
            (Wire.align8 (ch.nPoolX.toNat * 4) +
              Wire.align8 (ch.nLitX.toNat * 8))))) := by
  have h1 : ch.layout.symXOff = 64 + Wire.align8 (ch.nSortsX.toNat * recordBytes) :=
    align8_add_of_mod8 (by decide) _
  have h2 : ch.layout.nodeXOff = ch.layout.symXOff + Wire.align8 (ch.nSymsX.toNat * recordBytes) :=
    align8_add_of_mod8 (Wire.align8_mod _) _
  have h3 : ch.layout.poolXOff =
      ch.layout.nodeXOff + Wire.align8 (ch.nNodesX.toNat * recordBytes) :=
    align8_add_of_mod8 (Wire.align8_mod _) _
  have h4 : ch.layout.litXOff = ch.layout.poolXOff + Wire.align8 (ch.nPoolX.toNat * 4) :=
    align8_add_of_mod8 (Wire.align8_mod _) _
  have h5 : ch.layout.stepOff = ch.layout.litXOff + Wire.align8 (ch.nLitX.toNat * 8) :=
    align8_add_of_mod8 (Wire.align8_mod _) _
  rw [h5, h4, h3, h2, h1, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

/-! ## 2. Header & `PROB` / `CERT` Table Projections -/

public theorem probHeader_of_splitIn0 {in0 : List UInt8} {p : Prob} {rom : List UInt8}
    (hd : splitIn0 in0 = some (p, rom)) :
    p.header = (probHdrAt in0).toWire ∧ 64 ≤ in0.length := by
  rcases eq_append_of_splitIn0 hd with ⟨_, _, hcat⟩
  let ph0 := probHeaderToCpc p.header
  have hhdrBytes : encodeChunks u32ToBytesLE p.header.toWords.toList = ph0.toBytes := by
    rw [← probHeaderToCpc_toWire p.header]
    exact CpcProbHdr.toWire_toBytes ph0
  have hin0Eq : in0 = ph0.toBytes ++
      (encodeAlignedChunks recordBytes SortRec.toBytesLE p.sorts.toList ++
       encodeAlignedChunks recordBytes SymRec.toBytesLE p.syms.toList ++
       encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++
       encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom) := by
    rw [← hcat]; unfold Prob.toBytes; simp only [hhdrBytes, List.append_assoc]
  have hlen64 : 64 ≤ in0.length := by
    rw [hin0Eq, List.length_append, ph0.toBytes_length]; exact Nat.le_add_right 64 _
  have htake64 : in0.take 64 = ph0.toBytes := by
    rw [hin0Eq]; exact List.take_left' ph0.toBytes_length
  have hphAt : probHdrAt in0 = ph0 :=
    CpcProbHdr.toBytes_inj (by rw [probHdrAt_toBytes hlen64, htake64])
  exact ⟨by rw [hphAt, probHeaderToCpc_toWire], hlen64⟩

public theorem certHeader_of_decodeCert {cert : List UInt8} {c : Cert}
    (hd : decodeCert cert = some c) :
    c.header = (certHdrAt cert).toWire ∧
    64 ≤ cert.length ∧
    c.header.layout.totalBytes = cert.length := by
  rcases toBytes_of_decodeCert hd with ⟨hcat, hwf⟩
  unfold Cert.WellFramed Cert.wellFramedB at hwf
  simp only [Bool.and_eq_true, beq_iff_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hsorts⟩, hsyms⟩, hnodes⟩, hpool⟩,
    hlits⟩, _⟩, hstepWs⟩, haux⟩, _⟩, _⟩
  let ch0 := certHeaderToCpc c.header
  have hhdrBytes : encodeChunks u32ToBytesLE c.header.toWords.toList = ch0.toBytes := by
    rw [← certHeaderToCpc_toWire c.header]
    exact CpcCertHdr.toWire_toBytes ch0
  have hcertEq : cert = ch0.toBytes ++
      (encodeAlignedChunks recordBytes SortRec.toBytesLE c.sortsX.toList ++
       (encodeAlignedChunks recordBytes SymRec.toBytesLE c.symsX.toList ++
        (encodeAlignedChunks recordBytes NodeRec.toBytesLE c.nodesX.toList ++
         (encodeAlignedChunks 4 u32ToBytesLE c.poolX.toList ++
          (encodeAlignedChunks 8 u64ToBytesLE c.litsX.toList ++
           (encodeAlignedChunks 4 u32ToBytesLE (encodeSteps c.steps.toList) ++
            (c.aux ++ zeroPadBytes c.aux.length))))))) := by
    rw [← hcat]; unfold Cert.toBytes; simp only [hhdrBytes, List.append_assoc]
  have hlen64 : 64 ≤ cert.length := by
    rw [hcertEq, List.length_append, ch0.toBytes_length]; exact Nat.le_add_right 64 _
  have htake64 : cert.take 64 = ch0.toBytes := by
    rw [hcertEq]; exact List.take_left' ch0.toBytes_length
  have hchAt : certHdrAt cert = ch0 :=
    CpcCertHdr.toBytes_inj (by rw [certHdrAt_toBytes hlen64, htake64])
  have htot : c.header.layout.totalBytes = cert.length := by
    have h6 : c.header.layout.auxOff =
        c.header.layout.stepOff + Wire.align8 (c.header.stepWords.toNat * 4) :=
      align8_add_of_mod8 (Wire.align8_mod _) _
    have h7 : c.header.layout.totalBytes =
        c.header.layout.auxOff + Wire.align8 c.header.auxBytes.toNat :=
      align8_add_of_mod8 (Wire.align8_mod _) _
    rw [hcertEq]
    simp only [List.length_append]
    rw [ch0.toBytes_length,
      encodeAligned_array_len SortRec.toBytesLE c.sortsX SortRec.toBytesLE_length hsorts,
      encodeAligned_array_len SymRec.toBytesLE c.symsX SymRec.toBytesLE_length hsyms,
      encodeAligned_array_len NodeRec.toBytesLE c.nodesX NodeRec.toBytesLE_length hnodes,
      encodeAligned_array_len u32ToBytesLE c.poolX u32ToBytesLE_len hpool,
      encodeAligned_array_len u64ToBytesLE c.litsX u64ToBytesLE_len hlits,
      encodeAlignedChunks_length 4 u32ToBytesLE _ (fun x _ => u32ToBytesLE_len x),
      hstepWs, haux]
    unfold zeroPadBytes pad8Count
    rw [List.length_replicate, Nat.add_sub_of_le (le_align8_self _),
      h7, h6, certHeader_layout_stepOff]
    simp only [Nat.add_assoc]
  exact ⟨by rw [hchAt, certHeaderToCpc_toWire], hlen64, htot⟩

private theorem prob_drop_sections {in0 : List UInt8} {p : Prob} {rom : List UInt8}
    (hd : splitIn0 in0 = some (p, rom)) :
    let lay := p.header.layout
    p.WellFramed ∧
    in0.drop lay.nodeOff =
      encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList ++
      encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++
      encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
      encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
      encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
      encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom ∧
    in0.drop lay.assertOff =
      encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
      encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
      encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom ∧
    in0.drop lay.lemmaOff =
      encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
      encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom := by
  dsimp only
  rcases eq_append_of_splitIn0 hd with ⟨hwf, _, hcat⟩
  have hwf' := hwf
  unfold Prob.WellFramed Prob.wellFramedB at hwf'
  simp only [Bool.and_eq_true, beq_iff_eq] at hwf'
  rcases hwf' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hsorts⟩, hsyms⟩, hnodes⟩, hpool⟩, hlits⟩,
    hasserts⟩, _⟩, _⟩, _⟩, _⟩
  let ph0 := probHeaderToCpc p.header
  have hhdrLen : (encodeChunks u32ToBytesLE p.header.toWords.toList).length = 64 := by
    rw [← probHeaderToCpc_toWire p.header, CpcProbHdr.toWire_toBytes ph0]
    exact ph0.toBytes_length
  have hsLen := encodeAligned_array_len SortRec.toBytesLE p.sorts SortRec.toBytesLE_length hsorts
  have hyLen := encodeAligned_array_len SymRec.toBytesLE p.syms SymRec.toBytesLE_length hsyms
  have hnLen := encodeAligned_array_len NodeRec.toBytesLE p.nodes NodeRec.toBytesLE_length hnodes
  have hpLen := encodeAligned_array_len u32ToBytesLE p.pool u32ToBytesLE_len hpool
  have hlLen := encodeAligned_array_len u64ToBytesLE p.lits u64ToBytesLE_len hlits
  have haLen := encodeAligned_array_len u32ToBytesLE p.asserts u32ToBytesLE_len hasserts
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
  have hassertOff : p.header.layout.assertOff =
      p.header.layout.litOff + Wire.align8 (p.header.nLit.toNat * 8) :=
    align8_add_of_mod8 (Wire.align8_mod _) _
  have hlemmaOff : p.header.layout.lemmaOff =
      p.header.layout.assertOff + Wire.align8 (p.header.nAsserts.toNat * 4) :=
    align8_add_of_mod8 (Wire.align8_mod _) _
  have hnodeDrop : in0.drop p.header.layout.nodeOff =
      encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList ++
      (encodeAlignedChunks 4 u32ToBytesLE p.pool.toList ++
       encodeAlignedChunks 8 u64ToBytesLE p.lits.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom) := by
    rw [← hcat, hnodeOff, hsymOff, Nat.add_assoc]
    unfold Prob.toBytes
    simp only [List.append_assoc]
    rw [cpc_list_drop_add_left hhdrLen, cpc_list_drop_add_left hsLen, List.drop_left' hyLen]
  have hassertDrop : in0.drop p.header.layout.assertOff =
      encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList ++
      (encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
       encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom) := by
    have hoff : p.header.layout.assertOff =
        p.header.layout.nodeOff +
          (Wire.align8 (p.header.nNodes.toNat * recordBytes) +
            (Wire.align8 (p.header.nPool.toNat * 4) +
              Wire.align8 (p.header.nLit.toNat * 8))) := by
      rw [hassertOff, hlitOff, hpoolOff, Nat.add_assoc, Nat.add_assoc]
    rw [hoff, ← List.drop_drop, hnodeDrop]
    simp only [List.append_assoc]
    rw [cpc_list_drop_add_left hnLen, cpc_list_drop_add_left hpLen, List.drop_left' hlLen]
  have hlemmaDrop : in0.drop p.header.layout.lemmaOff =
      encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList ++
      (encodeAlignedChunks 4 u32ToBytesLE p.dt.toList ++ rom) := by
    rw [hlemmaOff, ← List.drop_drop, hassertDrop]
    simp only [List.append_assoc, List.drop_left' haLen]
  refine ⟨hwf, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using hnodeDrop
  · simpa only [List.append_assoc] using hassertDrop
  · simpa only [List.append_assoc] using hlemmaDrop

private theorem u32_table_eq_u32AtBytes {bs : List UInt8} {off : Nat} {xs : Array UInt32}
    {tail : List UInt8} (hoff8 : off % 8 = 0)
    (hdrop : bs.drop off = encodeAlignedChunks 4 u32ToBytesLE xs.toList ++ tail)
    {i : Nat} (hi : i < xs.size) :
    xs[i] = UInt32.ofNat (u32AtBytes bs (off / 4 + i)) := by
  have hslice : ((bs.drop (off + i * 4)).take 4) = u32ToBytesLE xs[i] := by
    rw [← List.drop_drop, hdrop]
    have h1 := encodeAlignedChunks_item_slice 4 u32ToBytesLE xs.toList tail
      (i := i) (Array.length_toList.symm ▸ hi) (fun x _ => u32ToBytesLE_len x)
    rwa [Array.getElem_toList] at h1
  have hidx := mul4_div4_add_of_mod8 hoff8 i
  have hbnd : 4 * (off / 4 + i) + 4 ≤ bs.length := by
    rw [hidx]
    exact add_le_of_take_length (by decide) hslice rfl
  have hu32 := u32OfBytesLE?_drop_word (bs := bs) (w := off / 4 + i) hbnd
  rw [hidx, hslice, u32OfBytesLE?_toBytesLE] at hu32
  exact Option.some.inj hu32

public theorem prob_assert_eq_u32AtBytes {in0 : List UInt8} {p : Prob} {rom : List UInt8}
    (hd : splitIn0 in0 = some (p, rom)) {i : Nat} (hi : i < p.asserts.size) :
    p.asserts[i] = UInt32.ofNat (u32AtBytes in0 (p.header.layout.assertOff / 4 + i)) := by
  rcases prob_drop_sections hd with ⟨_, _, hassertDrop, _⟩
  rw [List.append_assoc, List.append_assoc] at hassertDrop
  exact u32_table_eq_u32AtBytes (Wire.align8_mod _) hassertDrop hi

public theorem prob_lemma_eq_u32AtBytes {in0 : List UInt8} {p : Prob} {rom : List UInt8}
    (hd : splitIn0 in0 = some (p, rom)) {i : Nat} (hi : i < p.lemmas.size) :
    p.lemmas[i] = UInt32.ofNat (u32AtBytes in0 (p.header.layout.lemmaOff / 4 + i)) := by
  rcases prob_drop_sections hd with ⟨_, _, _, hlemmaDrop⟩
  rw [List.append_assoc] at hlemmaDrop
  exact u32_table_eq_u32AtBytes (Wire.align8_mod _) hlemmaDrop hi

private theorem nodeRecAt_toWire?_of_drop {bs : List UInt8} {off : Nat} {ns : Array NodeRec}
    {tail : List UInt8}
    (hdrop : bs.drop off = encodeAlignedChunks recordBytes NodeRec.toBytesLE ns.toList ++ tail)
    {idx : Nat} (hidx : idx < ns.size) :
    (nodeRecAt bs (off + idx * 16)).toWire? = some ns[idx] := by
  have hslice : ((bs.drop (off + idx * 16)).take 16) = ns[idx].toBytesLE := by
    rw [← List.drop_drop, hdrop]
    have h1 := encodeAlignedChunks_item_slice 16 NodeRec.toBytesLE ns.toList tail
      (i := idx) (Array.length_toList.symm ▸ hidx) (fun r _ => NodeRec.toBytesLE_length r)
    rwa [Array.getElem_toList] at h1
  have hbnd : off + idx * 16 + 16 ≤ bs.length := add_le_of_take_length (by decide) hslice rfl
  rw [← CpcNodeRec.ofBytesLE?_toBytes, nodeRecAt_toBytes hbnd, hslice, NodeRec.ofBytesLE?_toBytesLE]

public theorem rawNodeRec_toWire?_of_decode {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert}
    (hp : splitIn0 in0 = some (p, rom))
    (hc : decodeCert cert = some c)
    {tid : Nat} (htid : tid < p.nodes.size + c.nodesX.size) :
    (rawNodeRec in0 cert tid).toWire? = ({ prob := p, cert := c } : DagView).nodeRec? tid := by
  have hpHdr := (probHeader_of_splitIn0 hp).1
  have hcHdr := (certHeader_of_decodeCert hc).1
  rcases prob_drop_sections hp with ⟨hpWf, hpNodeDrop, _, _⟩
  unfold Prob.WellFramed Prob.wellFramedB at hpWf
  simp only [Bool.and_eq_true, beq_iff_eq] at hpWf
  rcases hpWf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hnodesP⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  rcases toBytes_of_decodeCert hc with ⟨hcCat, hcWf⟩
  unfold Cert.WellFramed Cert.wellFramedB at hcWf
  simp only [Bool.and_eq_true, beq_iff_eq] at hcWf
  rcases hcWf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hsortsC⟩, hsymsC⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  unfold rawNodeRec DagView.nodeRec?
  dsimp only
  rw [← hpHdr, ← hcHdr, ← hnodesP]
  by_cases hlt : tid < p.nodes.size
  · rw [ite_eq_left hlt, dite_eq_left hlt]
    have hnoff : p.header.layout.nodeOff =
        64 + 16 * (p.header.nSorts.toNat + p.header.nSyms.toNat) := by
      dsimp only [ProbHeader.layout, probHeaderBytes, recordBytes]
      rw [align8_add_mul16 (Wire.align8_mod _), align8_add_mul16 (by decide),
        Nat.add_assoc, ← Nat.mul_add]
    have hoffEq : 64 + 16 * (p.header.nSorts.toNat + p.header.nSyms.toNat + tid) =
        p.header.layout.nodeOff + tid * 16 := by
      rw [hnoff, Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm 16 tid]
    rw [hoffEq]
    simp only [List.append_assoc] at hpNodeDrop
    exact nodeRecAt_toWire?_of_drop hpNodeDrop hlt
  · have hltX : tid - p.nodes.size < c.nodesX.size :=
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) htid
    rw [ite_eq_right hlt, dite_eq_right hlt, dite_eq_left hltX]
    let idx := tid - p.nodes.size
    let ch0 := certHeaderToCpc c.header
    have hhdrLen : (encodeChunks u32ToBytesLE c.header.toWords.toList).length = 64 := by
      rw [← certHeaderToCpc_toWire c.header, CpcCertHdr.toWire_toBytes ch0]
      exact ch0.toBytes_length
    have hsXLen : (encodeAlignedChunks recordBytes SortRec.toBytesLE c.sortsX.toList).length =
        16 * c.header.nSortsX.toNat := by
      rw [encodeAligned_array_len SortRec.toBytesLE c.sortsX SortRec.toBytesLE_length hsortsC]
      exact align8_mul16 _
    have hyXLen : (encodeAlignedChunks recordBytes SymRec.toBytesLE c.symsX.toList).length =
        16 * c.header.nSymsX.toNat := by
      rw [encodeAligned_array_len SymRec.toBytesLE c.symsX SymRec.toBytesLE_length hsymsC]
      exact align8_mul16 _
    have hcNodeDrop : cert.drop (64 + 16 * (c.header.nSortsX.toNat + c.header.nSymsX.toNat)) =
        encodeAlignedChunks recordBytes NodeRec.toBytesLE c.nodesX.toList ++
        (encodeAlignedChunks 4 u32ToBytesLE c.poolX.toList ++
         encodeAlignedChunks 8 u64ToBytesLE c.litsX.toList ++
         encodeAlignedChunks 4 u32ToBytesLE (encodeSteps c.steps.toList) ++
         (c.aux ++ zeroPadBytes c.aux.length)) := by
      rw [← hcCat, Nat.mul_add]
      unfold Cert.toBytes
      simp only [List.append_assoc]
      rw [cpc_list_drop_add_left hhdrLen, cpc_list_drop_add_left hsXLen, List.drop_left' hyXLen]
    have hoffEq : 64 + 16 * (c.header.nSortsX.toNat + c.header.nSymsX.toNat + idx) =
        (64 + 16 * (c.header.nSortsX.toNat + c.header.nSymsX.toNat)) + idx * 16 := by
      rw [Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm 16 idx]
    change (nodeRecAt cert
      (64 + 16 * (c.header.nSortsX.toNat + c.header.nSymsX.toNat + idx))).toWire? =
      some c.nodesX[idx]
    rw [hoffEq]
    exact nodeRecAt_toWire?_of_drop hcNodeDrop hltX

/-! ## 3. `CERT.STEP` Stream Offset & Word Projection -/

private theorem encodeStepsSpec_append (a b : List StepRec) :
    encodeStepsSpec (a ++ b) = encodeStepsSpec a ++ encodeStepsSpec b := by
  induction a with
  | nil => rfl
  | cons s a ih => simp only [encodeStepsSpec, List.cons_append, ih, List.append_assoc]

public theorem cert_step_at_pos_of_decodeCert {cert : List UInt8} {c : Cert}
    (hc : decodeCert cert = some c)
    {stepIdx pos : Nat} {s : StepRec} {restSteps : List StepRec}
    (hdrop : c.steps.toList.drop stepIdx = s :: restSteps)
    (hpos : pos + (encodeSteps (s :: restSteps)).length = c.header.stepWords.toNat) :
    let stepOff := c.header.layout.stepOff
    s.frameValidB = true ∧
    s.header.opc ≠ 0 ∧
    s.prems.size = s.header.nPrem.toNat ∧
    s.args.size = s.header.nArg.toNat ∧
    stepOff % 4 = 0 ∧
    stepOff + 4 * c.header.stepWords.toNat ≤ cert.length ∧
    pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat ≤ c.header.stepWords.toNat ∧
    (stepHdrAt cert (stepOff + 4 * pos)).toWire = s.header ∧
    (∀ j (hj : j < s.prems.size),
      s.prems[j] = UInt32.ofNat (u32AtBytes cert (stepOff / 4 + pos + 4 + j))) ∧
    (∀ j (hj : j < s.args.size),
      s.args[j] = UInt32.ofNat (u32AtBytes cert
        (stepOff / 4 + pos + 4 + s.header.nPrem.toNat + j))) ∧
    pos + (4 + s.header.nPrem.toNat + s.header.nArg.toNat) +
      (encodeSteps restSteps).length = c.header.stepWords.toNat := by
  dsimp only
  rcases toBytes_of_decodeCert hc with ⟨hcCat, hcWf⟩
  unfold Cert.WellFramed Cert.wellFramedB at hcWf
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcWf
  rcases hcWf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hsortsC⟩, hsymsC⟩, hnodesC⟩, hpoolC⟩,
    hlitsC⟩, _⟩, hstepWsLen⟩, _⟩, _⟩, hstepsV⟩
  have hsMem : s ∈ c.steps.toList :=
    List.mem_of_mem_drop (hdrop ▸ List.mem_cons_self ..)
  have hsValid : s.frameValidB = true := hstepsV s hsMem
  have hsV' := hsValid
  unfold StepRec.frameValidB at hsV'
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hsV'
  rcases hsV' with ⟨⟨hopcNe, hpremSz⟩, hargSz⟩
  let stepWs := encodeSteps c.steps.toList
  have hstepsSplit : c.steps.toList = c.steps.toList.take stepIdx ++ (s :: restSteps) := by
    rw [← hdrop, List.take_append_drop]
  have hwsSplit : stepWs =
      encodeStepsSpec (c.steps.toList.take stepIdx) ++
        (s.toWords ++ encodeSteps restSteps) := by
    conv => lhs; dsimp [stepWs]; rw [encodeSteps_eq_spec, hstepsSplit]
    rw [encodeStepsSpec_append, encodeStepsSpec, ← encodeSteps_eq_spec restSteps]
  have hsWordsLen : s.toWords.length = 4 + s.header.nPrem.toNat + s.header.nArg.toNat := by
    unfold StepRec.toWords StepHeader.toWordsList
    simp only [List.length_append, List.length_cons, List.length_nil, Array.length_toList,
      hpremSz, hargSz]
  have hconsLen : (encodeSteps (s :: restSteps)).length =
      (4 + s.header.nPrem.toNat + s.header.nArg.toNat) + (encodeSteps restSteps).length := by
    rw [encodeSteps_eq_spec (s :: restSteps), encodeStepsSpec, List.length_append, hsWordsLen,
      ← encodeSteps_eq_spec restSteps]
  have htakeWsLen : (encodeStepsSpec (c.steps.toList.take stepIdx)).length = pos := by
    have htot := hstepWsLen
    change stepWs.length = c.header.stepWords.toNat at htot
    rw [hwsSplit, List.length_append, List.length_append, hsWordsLen] at htot
    rw [hconsLen] at hpos
    exact Nat.add_right_cancel (htot.trans hpos.symm)
  have hwsDrop : stepWs.drop pos = s.toWords ++ encodeSteps restSteps := by
    rw [hwsSplit, List.drop_left' htakeWsLen]
  let ch0 := certHeaderToCpc c.header
  have hhdrLen : (encodeChunks u32ToBytesLE c.header.toWords.toList).length = 64 := by
    rw [← certHeaderToCpc_toWire c.header, CpcCertHdr.toWire_toBytes ch0]
    exact ch0.toBytes_length
  have hsXLen := encodeAligned_array_len SortRec.toBytesLE c.sortsX SortRec.toBytesLE_length hsortsC
  have hyXLen := encodeAligned_array_len SymRec.toBytesLE c.symsX SymRec.toBytesLE_length hsymsC
  have hnXLen := encodeAligned_array_len NodeRec.toBytesLE c.nodesX NodeRec.toBytesLE_length hnodesC
  have hpXLen := encodeAligned_array_len u32ToBytesLE c.poolX u32ToBytesLE_len hpoolC
  have hlXLen := encodeAligned_array_len u64ToBytesLE c.litsX u64ToBytesLE_len hlitsC
  have hstepDrop : cert.drop c.header.layout.stepOff =
      encodeAlignedChunks 4 u32ToBytesLE stepWs ++
      (c.aux ++ zeroPadBytes c.aux.length) := by
    rw [← hcCat, certHeader_layout_stepOff]
    unfold Cert.toBytes
    simp only [List.append_assoc]
    rw [cpc_list_drop_add_left hhdrLen, cpc_list_drop_add_left hsXLen,
      cpc_list_drop_add_left hyXLen, cpc_list_drop_add_left hnXLen,
      cpc_list_drop_add_left hpXLen, List.drop_left' hlXLen]
  have hstep8 : c.header.layout.stepOff % 8 = 0 := Wire.align8_mod _
  have hstep4 : c.header.layout.stepOff % 4 = 0 := mod4_of_mod8 hstep8
  have hposRest : pos + (4 + s.header.nPrem.toNat + s.header.nArg.toNat) +
      (encodeSteps restSteps).length = c.header.stepWords.toNat := by
    rw [Nat.add_assoc, ← hconsLen]; exact hpos
  have hnextLe : pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat ≤
      c.header.stepWords.toNat := by
    have h1 := hposRest ▸ Nat.le_add_right
      (pos + (4 + s.header.nPrem.toNat + s.header.nArg.toNat)) (encodeSteps restSteps).length
    rwa [← Nat.add_assoc, ← Nat.add_assoc] at h1
  have hpos4Le : pos + 4 ≤ c.header.stepWords.toNat :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hnextLe)
  have hstepBnd : c.header.layout.stepOff + 4 * c.header.stepWords.toNat ≤ cert.length := by
    have h1 : (encodeAlignedChunks 4 u32ToBytesLE stepWs).length ≤
        (cert.drop c.header.layout.stepOff).length := by
      rw [hstepDrop, List.length_append]; exact Nat.le_add_right _ _
    rw [encodeAlignedChunks_length 4 u32ToBytesLE stepWs (fun x _ => u32ToBytesLE_len x),
      hstepWsLen, List.length_drop] at h1
    have h4le : 4 * c.header.stepWords.toNat ≤ cert.length - c.header.layout.stepOff :=
      Nat.le_trans (Nat.mul_comm _ 4 ▸ le_align8_self (c.header.stepWords.toNat * 4)) h1
    have hswPos : 0 < 4 * c.header.stepWords.toNat :=
      Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le (by decide)
        (Nat.le_trans (Nat.le_add_left 4 pos) hpos4Le))
    exact add_le_of_le_sub_pos hswPos h4le
  have hwordAt : ∀ w (hw : w < stepWs.length),
      stepWs[w]? = some (UInt32.ofNat (u32AtBytes cert (c.header.layout.stepOff / 4 + w))) := by
    intro w hw
    have hslice : ((cert.drop (c.header.layout.stepOff + w * 4)).take 4) =
        u32ToBytesLE stepWs[w] := by
      rw [← List.drop_drop, hstepDrop]
      exact encodeAlignedChunks_item_slice 4 u32ToBytesLE stepWs _ hw
        (fun x _ => u32ToBytesLE_len x)
    have hidx := mul4_div4_add_of_mod8 hstep8 w
    have hw' : w < c.header.stepWords.toNat := hstepWsLen ▸ hw
    have hbndW : 4 * (c.header.layout.stepOff / 4 + w) + 4 ≤ cert.length := by
      rw [hidx, Nat.mul_comm w 4]; exact off_mul_add_le hw' hstepBnd
    have hu32 := u32OfBytesLE?_drop_word (bs := cert) (w := c.header.layout.stepOff / 4 + w) hbndW
    rw [hidx, hslice, u32OfBytesLE?_toBytesLE] at hu32
    rw [List.getElem?_eq_getElem hw, ← Option.some.inj hu32]
  have hwsElemAt : ∀ k, k < s.toWords.length →
      s.toWords[k]? =
        some (UInt32.ofNat (u32AtBytes cert (c.header.layout.stepOff / 4 + pos + k))) := by
    intro k hk
    have hpkLt : pos + k < stepWs.length := by
      change pos + k < (encodeSteps c.steps.toList).length
      rw [hstepWsLen]
      rw [hsWordsLen] at hk
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk pos)
        (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hnextLe)
    have h1 : (stepWs.drop pos)[k]? = stepWs[pos + k]? := List.getElem?_drop
    have h2 : (stepWs.drop pos)[k]? = s.toWords[k]? := by
      rw [hwsDrop, List.getElem?_append_left hk]
    rw [← h2, h1, hwordAt (pos + k) hpkLt, Nat.add_assoc]
  have hhdrMatch : (stepHdrAt cert (c.header.layout.stepOff + 4 * pos)).toWire = s.header := by
    have hbnd16 : c.header.layout.stepOff + 4 * pos + 16 ≤ cert.length := by
      rw [Nat.add_assoc, show (16 : Nat) = 4 * 4 from rfl, ← Nat.mul_add]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hpos4Le) _) hstepBnd
    have hraw := stepHeader_ofRaw_eq_stepHdrAt (bs := cert)
      (stepOff := c.header.layout.stepOff) (pos := pos) hstep4 hbnd16
    dsimp only at hraw
    have h4leW : 4 ≤ s.toWords.length := by
      rw [hsWordsLen]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have w0 := hwsElemAt 0 (Nat.lt_of_lt_of_le (by decide) h4leW)
    have w1 := hwsElemAt 1 (Nat.lt_of_lt_of_le (by decide) h4leW)
    have w2 := hwsElemAt 2 (Nat.lt_of_lt_of_le (by decide) h4leW)
    have w3 := hwsElemAt 3 (Nat.lt_of_lt_of_le (by decide) h4leW)
    unfold StepRec.toWords StepHeader.toWordsList at w0 w1 w2 w3
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq] at w0 w1 w2 w3
    rw [← w0, ← w1, ← w2, ← w3, StepHeader.ofRaw_toRaw] at hraw
    exact hraw.symm
  refine ⟨hsValid, hopcNe, hpremSz, hargSz, hstep4, hstepBnd, hnextLe,
    hhdrMatch, ?_, ?_, hposRest⟩
  · intro j hj
    have hjN : j < s.header.nPrem.toNat := hpremSz ▸ hj
    have hltW : 4 + j < s.toWords.length := by
      rw [hsWordsLen]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjN 4) (Nat.le_add_right _ _)
    have hw := hwsElemAt (4 + j) hltW
    have h4Len : s.header.toWordsList.length = 4 := rfl
    have hget : s.toWords[4 + j]? = some s.prems[j] := by
      unfold StepRec.toWords
      rw [List.append_assoc, List.getElem?_append_right (h4Len ▸ Nat.le_add_right 4 j),
        h4Len, Nat.add_sub_cancel_left,
        List.getElem?_append_left (Array.length_toList.symm ▸ hj),
        Array.getElem?_toList, Array.getElem?_eq_getElem hj]
    rw [hget] at hw
    rw [Option.some.inj hw, ← Nat.add_assoc]
  · intro j hj
    have hjN : j < s.header.nArg.toNat := hargSz ▸ hj
    have hltW : 4 + s.header.nPrem.toNat + j < s.toWords.length := by
      rw [hsWordsLen]; exact Nat.add_lt_add_left hjN _
    have hw := hwsElemAt (4 + s.header.nPrem.toNat + j) hltW
    have hpreLen : (s.header.toWordsList ++ s.prems.toList).length =
        4 + s.header.nPrem.toNat := by
      simp only [StepHeader.toWordsList, List.length_append, List.length_cons,
        List.length_nil, Array.length_toList, hpremSz]
    have hget : s.toWords[4 + s.header.nPrem.toNat + j]? = some s.args[j] := by
      unfold StepRec.toWords
      rw [List.getElem?_append_right (hpreLen ▸ Nat.le_add_right _ j),
        hpreLen, Nat.add_sub_cancel_left,
        Array.getElem?_toList, Array.getElem?_eq_getElem hj]
    rw [hget] at hw
    rw [Option.some.inj hw, ← Nat.add_assoc, ← Nat.add_assoc]

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
