/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.Check.Base
import LeanQbe.T.Examples.Sundance.Proofs.Lib.WireLemmas
import Init.Omega
import Init.Data.BitVec.Lemmas

/-!
# Core Byte-Reader & Structural Wire Decode Bridges (`Sundance.Proofs.Lib.WireDecodeBase`)

Pure `<= std3` base library bridging C0 alignment-safe byte reads (`sc_rd32`, `sc_rd64`) and
structural decoders (`sliceBytes`, `decodeU32Array?`, `decodeU64Array?`, `decodeRec16ListAux`,
`decodeSortRecs?`, `decodeSymRecs?`, `decodeNodeRecs?`, `decodeDtTableAux`, `decodeStepsAux`).
Re-exported publicly by `Sundance.Proofs.Lib.WireDecode`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.Lib

open LeanQbe.T
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check

@[expose] public section

/-! ## 1. Pure Little-Endian Readers Matching `sc_rd32` / `sc_rd64` -/

/-- Little-endian 32-bit unsigned read at byte offset `off` in `bs` (exact match to `sc_rd32`). -/
def rd32Bs (bs : List UInt8) (off : Nat) : UInt32 :=
  let b0 := bs.getD off 0
  let b1 := bs.getD (off + 1) 0
  let b2 := bs.getD (off + 2) 0
  let b3 := bs.getD (off + 3) 0
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

/-- Little-endian 64-bit unsigned read at byte offset `off` in `bs` (exact match to `sc_rd64`). -/
def rd64Bs (bs : List UInt8) (off : Nat) : UInt64 :=
  (rd32Bs bs off).toUInt64 ||| ((rd32Bs bs (off + 4)).toUInt64 <<< 32)

/-- Exact 64-bit `BitVec` value returned by `sc_rd32`. -/
def rd32Bv64 (bs : List UInt8) (off : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (rd32Bs bs off).toNat

/-- Exact 64-bit `BitVec` value returned by `sc_rd64`. -/
def rd64Bv64 (bs : List UInt8) (off : Nat) : BitVec 64 :=
  (rd64Bs bs off).toBitVec

/-- Pure 8-byte alignment expression matching `sc_align8`. -/
def scAlign8Bv (n : BitVec 64) : BitVec 64 :=
  ((n + 7#64) >>> (3 : BitVec 64)) <<< (3 : BitVec 64)

/-- Word offset of step `k` inside `CERT.STEP` (`stepWords` array). -/
def stepWordOffAux (bs : List UInt8) (stepOff : Nat) : Nat → Nat → Nat
  | 0, pos => pos
  | k + 1, pos =>
    let np := (rd32Bs bs (stepOff + (pos + 2) * 4)).toNat
    let na := (rd32Bs bs (stepOff + (pos + 3) * 4)).toNat
    stepWordOffAux bs stepOff k (pos + 4 + np + na)

/-- Exact word offset of step `k` in `CERT.STEP`. -/
def stepWordOff (bs : List UInt8) (stepOff k : Nat) : Nat :=
  stepWordOffAux bs stepOff k 0

/-- Section byte offset selector matching `sc_prob_section_off`. -/
def probSecOff (lay : ProbSectionLayout) : Nat → Nat
  | 0 => lay.sortOff
  | 1 => lay.symOff
  | 2 => lay.nodeOff
  | 3 => lay.poolOff
  | 4 => lay.litOff
  | 5 => lay.assertOff
  | 6 => lay.lemmaOff
  | 7 => lay.dtOff
  | _ => lay.totalBytes

/-- Section byte offset selector matching `sc_cert_section_off`. -/
def certSecOff (lay : CertSectionLayout) : Nat → Nat
  | 0 => lay.sortXOff
  | 1 => lay.symXOff
  | 2 => lay.nodeXOff
  | 3 => lay.poolXOff
  | 4 => lay.litXOff
  | 5 => lay.stepOff
  | 6 => lay.auxOff
  | _ => lay.totalBytes

/-- Predicate characterizing a well-framed `PROB.DT` `u32` stream starting at word `pos`. -/
def DtValidFrom (ws : Array UInt32) : Nat → Nat → Prop
  | 0, pos => pos = ws.size
  | fuel + 1, pos =>
    pos = ws.size ∨
    (pos + 2 ≤ ws.size ∧
      ∃ pos', pos < pos' ∧ pos' ≤ ws.size ∧
        (∃ ctors, decodeDtCtorsAux ws (ws.getD (pos + 1) 0).toNat (pos + 2) [] =
          some (ctors, pos')) ∧
        DtValidFrom ws fuel pos')

/-- Step framing relation matching `sc_validate_steps` and `decodeStepsAux`. -/
def StepsValidFrom (stepWs : Array UInt32) (totalNodes : Nat) : Nat → Nat → Nat → Prop
  | 0, pos, _ => pos = stepWs.size
  | k + 1, pos, s =>
    pos + 4 ≤ stepWs.size ∧
    let w0 := stepWs.getD pos 0
    let concl := stepWs.getD (pos + 1) 0
    let np := (stepWs.getD (pos + 2) 0).toNat
    let na := (stepWs.getD (pos + 3) 0).toNat
    (StepOp.ofUInt16? w0.toUInt16).isSome = true ∧
    (concl = noneId ∨ concl.toNat < totalNodes) ∧
    pos + 4 + np + na ≤ stepWs.size ∧
    (∀ p < np, (stepWs.getD (pos + 4 + p) 0).toNat < s) ∧
    StepsValidFrom stepWs totalNodes k (pos + 4 + np + na) (s + 1)


/-- Closure of `prob`'s symbols and nodes within `prob`'s own tables so appending `CERT.*X`
preserves `resolveSort`, `decodeSymFunSig`, `dagNodeChildIds`, and `evalDagNode`. -/
def ProbExtClosed (prob : SundanceProb) : Prop :=
  (∀ sr ∈ prob.syms.toList,
    sr.retSort.toNat < prob.sorts.size ∧
    sr.argPoolOff.toNat + sr.arity.toNat ≤ prob.pool.size ∧
    ∀ k < sr.arity.toNat, ∃ sid, prob.pool[sr.argPoolOff.toNat + k]? = some sid ∧
      sid.toNat < prob.sorts.size) ∧
  (∀ n ∈ prob.nodes.toList,
    (n.ar = .inline1 → n.op = NodeOp.dtTester.toUInt16 → n.a1.toNat < prob.syms.size) ∧
    (n.ar = .symRef → n.a0.toNat < prob.syms.size) ∧
    (n.ar = .literal → n.a0.toNat + n.a1.toNat ≤ prob.lits.size) ∧
    (n.ar = .pooled → n.a0.toNat + n.a1.toNat ≤ prob.pool.size) ∧
    (n.ar = .symApp → n.a0.toNat + n.a1.toNat ≤ prob.pool.size ∧
      (1 ≤ n.a1.toNat → ∃ sid, prob.pool[n.a0.toNat]? = some sid ∧
        sid.toNat < prob.syms.size)))

/-- Restrict an extended-DAG model `M : Model (dagToSig (extendDag prob cert))` back to
`Model (probToSig prob)`, preserving every `prob.syms` interpretation whose `FunSig` agrees. -/
noncomputable def restrictCertModel (prob : SundanceProb) (cert : SundanceCert)
    (M : Model (dagToSig (extendDag prob cert))) : Model (probToSig prob) where
  R := M.R
  realField := M.realField
  U := M.U
  uNonempty := M.uNonempty
  D := M.D
  dNonempty := M.dNonempty
  sym := fun i =>
    let sigOrig := probToSig prob
    let sigExt := dagToSig (extendDag prob cert)
    let fOrig := sigOrig.funs.get i
    have hi : i.val < sigExt.funs.length := by
      have hi0 := i.isLt
      simp only [sigExt, probToSig, dagToSig, probToDag, extendDag,
        List.length_map, Array.length_toList, Array.size_append] at hi0 ⊢
      omega
    let fExt := sigExt.funs.get ⟨i.val, hi⟩
    if heq : fExt = fOrig then
      castFunVal heq (M.sym ⟨i.val, hi⟩)
    else
      defaultFunVal M fOrig.args fOrig.ret
  divZ := M.divZ
  modZ := M.modZ
  divR := M.divR


end -- @[expose] public section

public section

/-! ## 2. Arithmetic & Bitwise Bridges for `sc_align8`, `sc_rd32`, `sc_rd64` -/

theorem scAlign8Bv_toNat {n : BitVec 64} (hn : n.toNat + 7 < 2 ^ 64) :
    (scAlign8Bv n).toNat = align8 n.toNat := by
  unfold scAlign8Bv align8
  have h1 : (n + 7#64).toNat = n.toNat + 7 := by
    rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt hn]
  have h2 : ((n + 7#64) >>> (3 : BitVec 64)).toNat = (n.toNat + 7) / 8 := by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, h1]
    simp [Nat.shiftRight_eq_div_pow]
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, h2]
  rw [show (3 : BitVec 64).toNat = 3 from rfl]
  have h3 : ((n.toNat + 7) / 8) <<< 3 = ((n.toNat + 7) / 8) * 8 := by
    rw [Nat.shiftLeft_eq]
  have hlt : ((n.toNat + 7) / 8) * 8 < 2 ^ 64 := by omega
  simpa [h3] using Nat.mod_eq_of_lt hlt

theorem rd32Bs_toNat_lt (bs : List UInt8) (off : Nat) :
    (rd32Bs bs off).toNat < 2 ^ 32 := (rd32Bs bs off).toBitVec.isLt

theorem rd32Bv64_toNat (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off).toNat = (rd32Bs bs off).toNat := by
  unfold rd32Bv64
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (rd32Bs_toNat_lt bs off) (by decide))

theorem rd64Bv64_toNat (bs : List UInt8) (off : Nat) :
    (rd64Bv64 bs off).toNat = (rd64Bs bs off).toNat := rfl

theorem bv64_pack_u8_4_eq_rd32Bv64 (b0 b1 b2 b3 : UInt8) :
    ((b0.toBitVec.setWidth 64) |||
      ((b1.toBitVec.setWidth 64) <<< (8 : BitVec 64)) |||
      ((b2.toBitVec.setWidth 64) <<< (16 : BitVec 64)) |||
      ((b3.toBitVec.setWidth 64) <<< (24 : BitVec 64))) =
    BitVec.ofNat 64
      (b0.toUInt32 ||| (b1.toUInt32 <<< 8) |||
       (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.shiftLeft_eq',
    show (8 : BitVec 64).toNat = 8 from rfl,
    show (16 : BitVec 64).toNat = 16 from rfl,
    show (24 : BitVec 64).toNat = 24 from rfl,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have hval : (b0.toUInt32 ||| (b1.toUInt32 <<< 8) |||
      (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toNat =
      ((b0.toBitVec.setWidth 32) ||| ((b1.toBitVec.setWidth 32) <<< 8) |||
       ((b2.toBitVec.setWidth 32) <<< 16) ||| ((b3.toBitVec.setWidth 32) <<< 24)).toNat := rfl
  rw [hval, BitVec.testBit_toNat]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · have h8 : i - 8 < 32 := by omega
    have h16 : i - 16 < 32 := by omega
    have h24 : i - 24 < 32 := by omega
    have h8' : i - 8 < 64 := by omega
    have h16' : i - 16 < 64 := by omega
    have h24' : i - 24 < 64 := by omega
    simp [h32, h8, h16, h24, h8', h16', h24']
  · have hge8 : ∀ (x : BitVec 8) (j : Nat), 8 ≤ j → x.getLsbD j = false := by
      intro x j hj
      rw [← BitVec.testBit_toNat]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hj))
    simp [h32, hge8 b0.toBitVec i (by omega), hge8 b1.toBitVec (i - 8) (by omega),
      hge8 b2.toBitVec (i - 16) (by omega), hge8 b3.toBitVec (i - 24) (by omega)]

theorem bv64_pack_u32_2_eq_rd64Bv64 (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off ||| (rd32Bv64 bs (off + 4) <<< (32 : BitVec 64))) = rd64Bv64 bs off := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold rd32Bv64 rd64Bv64 rd64Bs
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    BitVec.shiftLeft_eq', show (32 : BitVec 64).toNat = 32 from rfl,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have h1 : ∀ (x : UInt32) (j : Nat), x.toNat.testBit j = x.toBitVec.getLsbD j :=
    fun x j => BitVec.testBit_toNat x.toBitVec
  simp only [h1]
  by_cases h32 : i < 32 <;> simp [h32]

theorem rd32Bs_sliceBytes (bs : List UInt8) (base len off : Nat)
    (h : off + 4 ≤ len) :
    rd32Bs (sliceBytes bs base len) off = rd32Bs bs (base + off) := by
  unfold rd32Bs sliceBytes
  have hget : ∀ d, d < 4 → ((bs.drop base).take len).getD (off + d) 0 =
      bs.getD (base + (off + d)) 0 := by
    intro d hd
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : off + d < len),
      List.getElem?_drop]
  have h0 := hget 0 (by omega)
  have h1 := hget 1 (by omega)
  have h2 := hget 2 (by omega)
  have h3 := hget 3 (by omega)
  simp only [Nat.add_zero, ← Nat.add_assoc] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]

theorem rd64Bs_sliceBytes (bs : List UInt8) (base len off : Nat)
    (h : off + 8 ≤ len) :
    rd64Bs (sliceBytes bs base len) off = rd64Bs bs (base + off) := by
  unfold rd64Bs
  rw [rd32Bs_sliceBytes bs base len off (by omega),
      rd32Bs_sliceBytes bs base len (off + 4) (by omega), Nat.add_assoc]

/-! ## 3. Exact `sliceBytes` & `u32`/`u64` List Decoding Bridges -/

theorem sliceBytes_length (bs : List UInt8) (off len : Nat) (h : off + len ≤ bs.length) :
    (sliceBytes bs off len).length = len := by
  unfold sliceBytes
  rw [List.length_take, List.length_drop]
  omega

theorem sliceBytes_cons4 (bs : List UInt8) (off rem : Nat) (h : off + (rem + 4) ≤ bs.length) :
    sliceBytes bs off (rem + 4) =
      bs.getD off 0 :: bs.getD (off + 1) 0 :: bs.getD (off + 2) 0 :: bs.getD (off + 3) 0 ::
      sliceBytes bs (off + 4) rem := by
  apply List.ext_getElem
  · rw [sliceBytes_length bs off (rem + 4) h]
    simp [sliceBytes_length bs (off + 4) rem (by omega)]
  · intro i h1 h2
    have hlt : i < rem + 4 := by
      rw [sliceBytes_length bs off (rem + 4) h] at h1; exact h1
    simp only [sliceBytes, List.getElem_take, List.getElem_drop]
    match i with
    | 0 => simp [List.getD_eq_getElem?_getD, show off < bs.length by omega]
    | 1 => simp [List.getD_eq_getElem?_getD, show off + 1 < bs.length by omega]
    | 2 => simp [List.getD_eq_getElem?_getD, show off + 2 < bs.length by omega]
    | 3 => simp [List.getD_eq_getElem?_getD, show off + 3 < bs.length by omega]
    | j + 4 =>
      simp only [List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
      congr 1; omega

theorem sliceBytes_4 (bs : List UInt8) (off : Nat) (h : off + 4 ≤ bs.length) :
    sliceBytes bs off 4 =
      [bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0, bs.getD (off + 3) 0] := by
  simpa [sliceBytes] using sliceBytes_cons4 bs off 0 (by omega)

theorem u32OfBytesLE?_slice4 (bs : List UInt8) (off : Nat) (h : off + 4 ≤ bs.length) :
    u32OfBytesLE? (sliceBytes bs off 4) = some (rd32Bs bs off) := by
  rw [sliceBytes_4 bs off h]; rfl

theorem u64OfBytesLE?_slice8 (bs : List UInt8) (off : Nat) (h : off + 8 ≤ bs.length) :
    u64OfBytesLE? (sliceBytes bs off 8) = some (rd64Bs bs off) := by
  have h1 := sliceBytes_cons4 bs off 4 (by omega)
  have h2 := sliceBytes_4 bs (off + 4) (by omega)
  rw [h2] at h1
  rw [show (4 + 4 : Nat) = 8 from rfl] at h1
  rw [h1]
  simp only [u64OfBytesLE?, u32OfBytesLE?, Option.bind_eq_bind, Option.bind_some, rd64Bs, rd32Bs,
    Nat.add_assoc]

theorem decodeU32ListAux_sliceBytes (bs : List UInt8) :
    ∀ (count off : Nat) (acc : List UInt32),
      off + 4 * count ≤ bs.length →
      decodeU32ListAux count (sliceBytes bs off (4 * count)) acc =
        some (acc.reverse ++ (List.range count).map (fun i => rd32Bs bs (off + 4 * i)))
  | 0, off, acc, _ => by
    rw [Nat.mul_zero, List.range_zero, List.map_nil, List.append_nil]
    dsimp only [sliceBytes]
    rw [List.take_zero]
    rfl
  | k + 1, off, acc, hle => by
    have h4 : 4 * (k + 1) = 4 * k + 4 := by omega
    rw [h4, sliceBytes_cons4 bs off (4 * k) (by omega)]
    dsimp only [decodeU32ListAux]
    have hu : u32OfBytesLE? [bs.getD off 0, bs.getD (off + 1) 0,
        bs.getD (off + 2) 0, bs.getD (off + 3) 0] = some (rd32Bs bs off) := rfl
    simp only [hu]
    rw [decodeU32ListAux_sliceBytes bs k (off + 4) (rd32Bs bs off :: acc) (by omega)]
    congr 1
    rw [List.reverse_cons, List.append_assoc, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp only [List.cons_append, List.nil_append, Nat.mul_zero, Nat.add_zero]
    congr 2
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    congr 1; omega

/-- Exact formula for `decodeU32Array? bs off count` whenever in bounds. -/
theorem decodeU32Array?_of_le (bs : List UInt8) (off count : Nat)
    (h : off + 4 * count ≤ bs.length) :
    decodeU32Array? bs off count =
      some (((List.range count).map (fun i => rd32Bs bs (off + 4 * i))).toArray) := by
  unfold decodeU32Array?
  simp only [h, ↓reduceIte, decodeU32ListAux_sliceBytes bs count off [] h,
    List.reverse_nil, List.nil_append, Option.map_some]

theorem decodeU32Array?_elim {bs : List UInt8} {off count : Nat} {arr : Array UInt32}
    (h : decodeU32Array? bs off count = some arr) :
    off + 4 * count ≤ bs.length ∧ arr.size = count ∧
    ∀ i < count, arr[i]? = some (rd32Bs bs (off + 4 * i)) := by
  unfold decodeU32Array? at h
  by_cases hle : off + 4 * count ≤ bs.length
  · simp only [hle, ↓reduceIte, decodeU32ListAux_sliceBytes bs count off [] hle,
      List.reverse_nil, List.nil_append, Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨hle, by simp, fun i hi => by simp [hi]⟩
  · simp only [hle, ↓reduceIte] at h; cases h

theorem decodeU64ListAux_sliceBytes (bs : List UInt8) :
    ∀ (count off : Nat) (acc : List UInt64),
      off + 8 * count ≤ bs.length →
      decodeU64ListAux count (sliceBytes bs off (8 * count)) acc =
        some (acc.reverse ++ (List.range count).map (fun i => rd64Bs bs (off + 8 * i)))
  | 0, off, acc, _ => by
    rw [Nat.mul_zero, List.range_zero, List.map_nil, List.append_nil]
    dsimp only [sliceBytes]
    rw [List.take_zero]
    rfl
  | k + 1, off, acc, hle => by
    have h8 : 8 * (k + 1) = (8 * k + 4) + 4 := by omega
    rw [h8, sliceBytes_cons4 bs off (8 * k + 4) (by omega),
        sliceBytes_cons4 bs (off + 4) (8 * k) (by omega)]
    dsimp only [decodeU64ListAux]
    have hu : u64OfBytesLE? [bs.getD off 0, bs.getD (off + 1) 0, bs.getD (off + 2) 0,
        bs.getD (off + 3) 0, bs.getD (off + 4) 0, bs.getD (off + 4 + 1) 0,
        bs.getD (off + 4 + 2) 0, bs.getD (off + 4 + 3) 0] = some (rd64Bs bs off) := by
      simp only [u64OfBytesLE?, u32OfBytesLE?, Option.bind_eq_bind, Option.bind_some,
        rd64Bs, rd32Bs, Nat.add_assoc]
    simp only [hu, show off + 4 + 4 = off + 8 by omega]
    rw [decodeU64ListAux_sliceBytes bs k (off + 8) (rd64Bs bs off :: acc) (by omega)]
    congr 1
    rw [List.reverse_cons, List.append_assoc, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp only [List.cons_append, List.nil_append, Nat.mul_zero, Nat.add_zero]
    congr 2
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    congr 1; omega

/-- Exact formula for `decodeU64Array? bs off count` whenever in bounds. -/
theorem decodeU64Array?_of_le (bs : List UInt8) (off count : Nat)
    (h : off + 8 * count ≤ bs.length) :
    decodeU64Array? bs off count =
      some (((List.range count).map (fun i => rd64Bs bs (off + 8 * i))).toArray) := by
  unfold decodeU64Array?
  simp only [h, ↓reduceIte, decodeU64ListAux_sliceBytes bs count off [] h,
    List.reverse_nil, List.nil_append, Option.map_some]

theorem decodeU64Array?_elim {bs : List UInt8} {off count : Nat} {arr : Array UInt64}
    (h : decodeU64Array? bs off count = some arr) :
    off + 8 * count ≤ bs.length ∧ arr.size = count ∧
    ∀ i < count, arr[i]? = some (rd64Bs bs (off + 8 * i)) := by
  unfold decodeU64Array? at h
  by_cases hle : off + 8 * count ≤ bs.length
  · simp only [hle, ↓reduceIte, decodeU64ListAux_sliceBytes bs count off [] hle,
      List.reverse_nil, List.nil_append, Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨hle, by simp, fun i hi => by simp [hi]⟩
  · simp only [hle, ↓reduceIte] at h; cases h

/-! ## 4. 16-Byte Record (`RawRecord`, `SortRec`, `SymRec`, `NodeRec`) Decoding Bridges -/

theorem rawRecord_ofBytesLE?_slice16 (bs : List UInt8) (off : Nat) (h : off + 16 ≤ bs.length) :
    RawRecord.ofBytesLE? (sliceBytes bs off 16) =
      some ⟨rd32Bs bs off, rd32Bs bs (off + 4), rd32Bs bs (off + 8), rd32Bs bs (off + 12)⟩ := by
  have h16 : (16 : Nat) = 12 + 4 := rfl
  have h12 : (12 : Nat) = 8 + 4 := rfl
  have h8 : (8 : Nat) = 4 + 4 := rfl
  rw [h16, sliceBytes_cons4 bs off 12 (by omega),
      h12, sliceBytes_cons4 bs (off + 4) 8 (by omega),
      h8, sliceBytes_cons4 bs (off + 4 + 4) 4 (by omega),
      sliceBytes_4 bs (off + 4 + 4 + 4) (by omega)]
  simp only [RawRecord.ofBytesLE?, u32OfBytesLE?, Option.bind_eq_bind, Option.bind_some, rd32Bs,
    Nat.add_assoc]

theorem decodeRec16ListAux_sliceBytes {α : Type} (f : List UInt8 → Option α)
    (g : Nat → α) (bs : List UInt8) :
    ∀ (count off : Nat) (acc : List α),
      off + 16 * count ≤ bs.length →
      (∀ i < count, f (sliceBytes bs (off + 16 * i) 16) = some (g (off + 16 * i))) →
      decodeRec16ListAux f count (sliceBytes bs off (16 * count)) acc =
        some (acc.reverse ++ (List.range count).map (fun i => g (off + 16 * i)))
  | 0, off, acc, _, _ => by
    rw [Nat.mul_zero, List.range_zero, List.map_nil, List.append_nil]
    dsimp only [sliceBytes]
    rw [List.take_zero]
    rfl
  | k + 1, off, acc, hle, hok => by
    have hlen : (sliceBytes bs off (16 * (k + 1))).length = 16 * (k + 1) :=
      sliceBytes_length bs off (16 * (k + 1)) hle
    have hnotlt : ¬ (sliceBytes bs off (16 * (k + 1))).length < 16 := by omega
    have htake : (sliceBytes bs off (16 * (k + 1))).take 16 = sliceBytes bs off 16 := by
      unfold sliceBytes; rw [List.take_take, Nat.min_eq_left (by omega)]
    have hdrop : (sliceBytes bs off (16 * (k + 1))).drop 16 =
        sliceBytes bs (off + 16) (16 * k) := by
      unfold sliceBytes
      rw [List.drop_take, List.drop_drop, show 16 * (k + 1) - 16 = 16 * k by omega]
    have h0 := hok 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    dsimp only [decodeRec16ListAux]
    rw [ite_eq_right hnotlt, htake, h0, hdrop]
    dsimp only
    have ih := decodeRec16ListAux_sliceBytes f g bs k (off + 16) (g off :: acc) (by omega)
      (fun j hj => by
        have h' := hok (j + 1) (by omega)
        rwa [show off + 16 * (j + 1) = off + 16 + 16 * j by omega] at h')
    rw [ih]
    congr 1
    rw [List.reverse_cons, List.append_assoc, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp only [List.cons_append, List.nil_append, Nat.mul_zero, Nat.add_zero]
    congr 2
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    congr 1; omega

theorem decodeRec16ListAux_elim {α : Type} (f : List UInt8 → Option α) (bs : List UInt8) :
    ∀ (count off : Nat) (acc xs : List α),
      off + 16 * count ≤ bs.length →
      decodeRec16ListAux f count (sliceBytes bs off (16 * count)) acc = some xs →
      xs.length = acc.length + count ∧
      (∀ i < count, ∃ v, f (sliceBytes bs (off + 16 * i) 16) = some v ∧
        xs[acc.length + i]? = some v)
  | 0, off, acc, xs, _, h => by
    rw [Nat.mul_zero] at h
    dsimp only [sliceBytes] at h
    rw [List.take_zero] at h
    dsimp only [decodeRec16ListAux] at h
    rw [Option.some.injEq] at h
    subst h
    exact ⟨by simp, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, off, acc, xs, hle, h => by
    have hlen : (sliceBytes bs off (16 * (k + 1))).length = 16 * (k + 1) :=
      sliceBytes_length bs off (16 * (k + 1)) hle
    have hnotlt : ¬ (sliceBytes bs off (16 * (k + 1))).length < 16 := by omega
    have htake : (sliceBytes bs off (16 * (k + 1))).take 16 = sliceBytes bs off 16 := by
      unfold sliceBytes; rw [List.take_take, Nat.min_eq_left (by omega)]
    have hdrop : (sliceBytes bs off (16 * (k + 1))).drop 16 =
        sliceBytes bs (off + 16) (16 * k) := by
      unfold sliceBytes
      rw [List.drop_take, List.drop_drop, show 16 * (k + 1) - 16 = 16 * k by omega]
    dsimp only [decodeRec16ListAux] at h
    rw [ite_eq_right hnotlt, htake, hdrop] at h
    cases hf : f (sliceBytes bs off 16) with
    | none => rw [hf] at h; cases h
    | some v0 =>
      rw [hf] at h
      obtain ⟨hxlen, hrest⟩ := decodeRec16ListAux_elim f bs k (off + 16) (v0 :: acc) xs (by omega) h
      refine ⟨by simp at hxlen; omega, ?_⟩
      intro i hi
      cases i with
      | zero =>
        have hpref : ∃ suf, xs = (v0 :: acc).reverse ++ suf := by
          clear hrest
          have hgen : ∀ m b a r, decodeRec16ListAux f m b a = some r →
              ∃ s, r = a.reverse ++ s := by
            intro m
            induction m with
            | zero =>
              intro b a r hr
              cases b with
              | nil =>
                dsimp only [decodeRec16ListAux] at hr
                rw [Option.some.injEq] at hr
                exact ⟨[], by simp [hr]⟩
              | cons => dsimp only [decodeRec16ListAux] at hr; cases hr
            | succ m ih =>
              intro b a r hr
              dsimp only [decodeRec16ListAux] at hr
              by_cases hlen : b.length < 16
              · rw [ite_eq_left hlen] at hr; cases hr
              · rw [ite_eq_right hlen] at hr
                cases hm : f (b.take 16) with
                | none => rw [hm] at hr; cases hr
                | some vm =>
                  rw [hm] at hr
                  obtain ⟨s, rfl⟩ := ih (b.drop 16) (vm :: a) r hr
                  exact ⟨vm :: s, by simp [List.reverse_cons, List.append_assoc]⟩
          exact hgen k _ (v0 :: acc) xs h
        rcases hpref with ⟨suf, rfl⟩
        refine ⟨v0, by simpa using hf, ?_⟩
        rw [List.reverse_cons, List.append_assoc, List.getElem?_append_right (by simp)]
        simp
      | succ j =>
        obtain ⟨vj, hfj, hxj⟩ := hrest j (by omega)
        refine ⟨vj, ?_, ?_⟩
        · rwa [show off + 16 + 16 * j = off + 16 * (j + 1) by omega] at hfj
        · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 j] using hxj

theorem sortKind_ofUInt32?_eq_some {w : UInt32} {k : SortKind}
    (h : SortKind.ofUInt32? w = some k) : k.toUInt32 = w := by
  by_cases hlt : w.toNat ≤ 9
  · have hw : w.toNat = 0 ∨ w.toNat = 1 ∨ w.toNat = 2 ∨ w.toNat = 3 ∨ w.toNat = 4 ∨
        w.toNat = 5 ∨ w.toNat = 6 ∨ w.toNat = 7 ∨ w.toNat = 8 ∨ w.toNat = 9 := by omega
    rw [← @UInt32.ofNat_toNat w] at h ⊢
    rcases hw with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
      · rw [h0] at h ⊢; cases h; rfl
  · have hne : ∀ {m : UInt32}, m.toNat ≤ 9 → ¬ (w = m) := fun hm heq => hlt (heq ▸ hm)
    unfold SortKind.ofUInt32? SortKind.ofUInt32?.match_1 at h; dsimp only at h
    repeat rw [dite_eq_right (hne (by decide))] at h
    cases h

theorem symKind_ofUInt8?_eq_some {b : UInt8} {k : SymKind}
    (h : SymKind.ofUInt8? b = some k) : k.toUInt8 = b := by
  by_cases hlt : b.toNat ≤ 3
  · have hb : b.toNat = 0 ∨ b.toNat = 1 ∨ b.toNat = 2 ∨ b.toNat = 3 := by omega
    rw [← @UInt8.ofNat_toNat b] at h ⊢
    rcases hb with h0 | h0 | h0 | h0 <;>
      · rw [h0] at h ⊢; cases h; rfl
  · have hne : ∀ {m : UInt8}, m.toNat ≤ 3 → ¬ (b = m) := fun hm heq => hlt (heq ▸ hm)
    unfold SymKind.ofUInt8? SymKind.ofUInt8?.match_1 at h; dsimp only at h
    repeat rw [dite_eq_right (hne (by decide))] at h
    cases h

theorem arityCode_ofUInt16?_eq_some {a : UInt16} {k : ArityCode}
    (h : ArityCode.ofUInt16? a = some k) : k.toUInt16 = a := by
  by_cases hlt : a.toNat ≤ 6
  · have ha : a.toNat = 0 ∨ a.toNat = 1 ∨ a.toNat = 2 ∨ a.toNat = 3 ∨ a.toNat = 4 ∨
        a.toNat = 5 ∨ a.toNat = 6 := by omega
    rw [← @UInt16.ofNat_toNat a] at h ⊢
    rcases ha with h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
      · rw [h0] at h ⊢; cases h; rfl
  · have hne : ∀ {m : UInt16}, m.toNat ≤ 6 → ¬ (a = m) := fun hm heq => hlt (heq ▸ hm)
    unfold ArityCode.ofUInt16? ArityCode.ofUInt16?.match_1 at h; dsimp only at h
    repeat rw [dite_eq_right (hne (by decide))] at h
    cases h

theorem sortKind_ofUInt32?_isSome_iff (w : UInt32) :
    (SortKind.ofUInt32? w).isSome = true ↔ w.toNat ≤ 9 := by
  constructor
  · intro h
    cases hk : SortKind.ofUInt32? w with
    | none => rw [hk] at h; cases h
    | some k =>
      have := sortKind_ofUInt32?_eq_some hk
      rw [← this]; cases k <;> decide
  · intro h
    rw [← @UInt32.ofNat_toNat w]
    have : w.toNat = 0 ∨ w.toNat = 1 ∨ w.toNat = 2 ∨ w.toNat = 3 ∨ w.toNat = 4 ∨
        w.toNat = 5 ∨ w.toNat = 6 ∨ w.toNat = 7 ∨ w.toNat = 8 ∨ w.toNat = 9 := by omega
    rcases this with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> rfl

theorem symKind_ofUInt8?_isSome_iff (b : UInt8) :
    (SymKind.ofUInt8? b).isSome = true ↔ b.toNat ≤ 3 := by
  constructor
  · intro h
    cases hk : SymKind.ofUInt8? b with
    | none => rw [hk] at h; cases h
    | some k =>
      have := symKind_ofUInt8?_eq_some hk
      rw [← this]; cases k <;> decide
  · intro h
    rw [← @UInt8.ofNat_toNat b]
    have : b.toNat = 0 ∨ b.toNat = 1 ∨ b.toNat = 2 ∨ b.toNat = 3 := by omega
    rcases this with h0 | h0 | h0 | h0 <;> rw [h0] <;> rfl

theorem arityCode_ofUInt16?_isSome_iff (a : UInt16) :
    (ArityCode.ofUInt16? a).isSome = true ↔ a.toNat ≤ 6 := by
  constructor
  · intro h
    cases hk : ArityCode.ofUInt16? a with
    | none => rw [hk] at h; cases h
    | some k =>
      have := arityCode_ofUInt16?_eq_some hk
      rw [← this]; cases k <;> decide
  · intro h
    rw [← @UInt16.ofNat_toNat a]
    have : a.toNat = 0 ∨ a.toNat = 1 ∨ a.toNat = 2 ∨ a.toNat = 3 ∨ a.toNat = 4 ∨
        a.toNat = 5 ∨ a.toNat = 6 := by omega
    rcases this with h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> rfl

theorem decodeSortRecs?_of_valid (bs : List UInt8) (off count : Nat)
    (hle : off + 16 * count ≤ bs.length)
    (hk : ∀ i < count, (rd32Bs bs (off + 16 * i + 4)).toNat ≤ 9) :
    ∃ arr : Array SortRec,
      decodeSortRecs? bs off count = some arr ∧ arr.size = count ∧
      ∀ i < count, ∃ r : SortRec, arr[i]? = some r ∧
        r.self = rd32Bs bs (off + 16 * i) ∧
        r.kind.toUInt32 = rd32Bs bs (off + 16 * i + 4) ∧
        r.a = rd32Bs bs (off + 16 * i + 8) ∧
        r.b = rd32Bs bs (off + 16 * i + 12) := by
  have hf : ∀ i < count, ∃ r : SortRec,
      SortRec.ofBytesLE? (sliceBytes bs (off + 16 * i) 16) = some r ∧
      r.self = rd32Bs bs (off + 16 * i) ∧
      r.kind.toUInt32 = rd32Bs bs (off + 16 * i + 4) ∧
      r.a = rd32Bs bs (off + 16 * i + 8) ∧
      r.b = rd32Bs bs (off + 16 * i + 12) := by
    intro i hi
    have hraw := rawRecord_ofBytesLE?_slice16 bs (off + 16 * i) (by omega)
    have hks := (sortKind_ofUInt32?_isSome_iff _).mpr (hk i hi)
    cases hopt : SortKind.ofUInt32? (rd32Bs bs (off + 16 * i + 4)) with
    | none => rw [hopt] at hks; cases hks
    | some k =>
      refine ⟨⟨rd32Bs bs (off + 16 * i), k, rd32Bs bs (off + 16 * i + 8),
        rd32Bs bs (off + 16 * i + 12)⟩, ?_, rfl, sortKind_ofUInt32?_eq_some hopt, rfl, rfl⟩
      simp [SortRec.ofBytesLE?, hraw, SortRec.ofRaw?, hopt]
  let g : Nat → SortRec := fun pos =>
    ⟨rd32Bs bs pos, (SortKind.ofUInt32? (rd32Bs bs (pos + 4))).getD .bool,
     rd32Bs bs (pos + 8), rd32Bs bs (pos + 12)⟩
  have hdec := decodeRec16ListAux_sliceBytes SortRec.ofBytesLE? g bs count off [] hle (by
    intro i hi
    obtain ⟨r, hr, hs, hk', ha, hb⟩ := hf i hi
    rw [hr]; congr 1
    rcases r with ⟨rs, rk, ra, rb⟩
    simp only at hs hk' ha hb
    subst hs; subst ha; subst hb
    simp [g, ← hk', SortKind.ofUInt32?_toUInt32])
  refine ⟨((List.range count).map (fun i => g (off + 16 * i))).toArray, ?_, by simp, ?_⟩
  · unfold decodeSortRecs? recordBytes
    simp only [hle, ↓reduceIte, hdec, List.reverse_nil, List.nil_append, Option.map_some]
  · intro i hi
    obtain ⟨r, hr, hs, hk', ha, hb⟩ := hf i hi
    refine ⟨g (off + 16 * i), by simp [hi], rfl, ?_, rfl, rfl⟩
    simp [g, ← hk', SortKind.ofUInt32?_toUInt32]

theorem decodeSortRecs?_elim {bs : List UInt8} {off count : Nat} {arr : Array SortRec}
    (h : decodeSortRecs? bs off count = some arr) :
    off + 16 * count ≤ bs.length ∧ arr.size = count ∧
    ∀ i < count, ∃ r : SortRec, arr[i]? = some r ∧
      r.self = rd32Bs bs (off + 16 * i) ∧
      r.kind.toUInt32 = rd32Bs bs (off + 16 * i + 4) ∧
      r.a = rd32Bs bs (off + 16 * i + 8) ∧
      r.b = rd32Bs bs (off + 16 * i + 12) := by
  unfold decodeSortRecs? recordBytes at h
  by_cases hle : off + 16 * count ≤ bs.length
  · simp only [hle, ↓reduceIte] at h
    cases hxs : decodeRec16ListAux SortRec.ofBytesLE? count (sliceBytes bs off (16 * count)) [] with
    | none => rw [hxs] at h; cases h
    | some xs =>
      rw [hxs, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨hlen, hall⟩ := decodeRec16ListAux_elim SortRec.ofBytesLE? bs count off [] xs hle hxs
      refine ⟨hle, by simpa using hlen, fun i hi => ?_⟩
      obtain ⟨r, hr, hget⟩ := hall i hi
      have hraw := rawRecord_ofBytesLE?_slice16 bs (off + 16 * i) (by omega)
      simp only [SortRec.ofBytesLE?, hraw, Option.bind_eq_bind, Option.bind_some,
        SortRec.ofRaw?] at hr
      cases hk : SortKind.ofUInt32? (rd32Bs bs (off + 16 * i + 4)) with
      | none => rw [hk] at hr; cases hr
      | some k =>
        rw [hk] at hr
        simp only [Option.bind_some, Option.some.injEq] at hr
        subst hr
        exact ⟨_, by simpa using hget, rfl, sortKind_ofUInt32?_eq_some hk, rfl, rfl⟩
  · simp only [hle, ↓reduceIte] at h; cases h

theorem decodeSymRecs?_of_valid (bs : List UInt8) (off count : Nat)
    (hle : off + 16 * count ≤ bs.length)
    (hk : ∀ i < count, ((rd32Bs bs (off + 16 * i + 4)).toUInt8).toNat ≤ 3) :
    ∃ arr : Array SymRec,
      decodeSymRecs? bs off count = some arr ∧ arr.size = count ∧
      ∀ i < count, ∃ r : SymRec, arr[i]? = some r ∧
        r.self = rd32Bs bs (off + 16 * i) ∧
        r.kind.toUInt8 = (rd32Bs bs (off + 16 * i + 4)).toUInt8 ∧
        r.arity = rd32Bs bs (off + 16 * i + 4) >>> 8 ∧
        r.retSort = rd32Bs bs (off + 16 * i + 8) ∧
        r.argPoolOff = rd32Bs bs (off + 16 * i + 12) := by
  let g : Nat → SymRec := fun pos =>
    let w1 := rd32Bs bs (pos + 4)
    ⟨rd32Bs bs pos, (SymKind.ofUInt8? w1.toUInt8).getD .funSym, w1 >>> 8,
     rd32Bs bs (pos + 8), rd32Bs bs (pos + 12)⟩
  have hf : ∀ i < count, SymRec.ofBytesLE? (sliceBytes bs (off + 16 * i) 16) =
      some (g (off + 16 * i)) := by
    intro i hi
    have hraw := rawRecord_ofBytesLE?_slice16 bs (off + 16 * i) (by omega)
    have hks := (symKind_ofUInt8?_isSome_iff _).mpr (hk i hi)
    cases hopt : SymKind.ofUInt8? (rd32Bs bs (off + 16 * i + 4)).toUInt8 with
    | none => rw [hopt] at hks; cases hks
    | some k => simp [SymRec.ofBytesLE?, hraw, SymRec.ofRaw?, hopt, g]
  have hdec := decodeRec16ListAux_sliceBytes SymRec.ofBytesLE? g bs count off [] hle hf
  refine ⟨((List.range count).map (fun i => g (off + 16 * i))).toArray, ?_, by simp, ?_⟩
  · unfold decodeSymRecs? recordBytes
    simp only [hle, ↓reduceIte, hdec, List.reverse_nil, List.nil_append, Option.map_some]
  · intro i hi
    refine ⟨g (off + 16 * i), by simp [hi], rfl, ?_, rfl, rfl, rfl⟩
    have hks := (symKind_ofUInt8?_isSome_iff _).mpr (hk i hi)
    cases hopt : SymKind.ofUInt8? (rd32Bs bs (off + 16 * i + 4)).toUInt8 with
    | none => rw [hopt] at hks; cases hks
    | some k => simpa [g, hopt] using symKind_ofUInt8?_eq_some hopt

theorem decodeSymRecs?_elim {bs : List UInt8} {off count : Nat} {arr : Array SymRec}
    (h : decodeSymRecs? bs off count = some arr) :
    off + 16 * count ≤ bs.length ∧ arr.size = count ∧
    ∀ i < count, ∃ r : SymRec, arr[i]? = some r ∧
      r.self = rd32Bs bs (off + 16 * i) ∧
      r.kind.toUInt8 = (rd32Bs bs (off + 16 * i + 4)).toUInt8 ∧
      r.arity = rd32Bs bs (off + 16 * i + 4) >>> 8 ∧
      r.retSort = rd32Bs bs (off + 16 * i + 8) ∧
      r.argPoolOff = rd32Bs bs (off + 16 * i + 12) := by
  unfold decodeSymRecs? recordBytes at h
  by_cases hle : off + 16 * count ≤ bs.length
  · simp only [hle, ↓reduceIte] at h
    cases hxs : decodeRec16ListAux SymRec.ofBytesLE? count (sliceBytes bs off (16 * count)) [] with
    | none => rw [hxs] at h; cases h
    | some xs =>
      rw [hxs, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨hlen, hall⟩ := decodeRec16ListAux_elim SymRec.ofBytesLE? bs count off [] xs hle hxs
      refine ⟨hle, by simpa using hlen, fun i hi => ?_⟩
      obtain ⟨r, hr, hget⟩ := hall i hi
      have hraw := rawRecord_ofBytesLE?_slice16 bs (off + 16 * i) (by omega)
      simp only [SymRec.ofBytesLE?, hraw, Option.bind_eq_bind, Option.bind_some,
        SymRec.ofRaw?] at hr
      cases hk : SymKind.ofUInt8? (rd32Bs bs (off + 16 * i + 4)).toUInt8 with
      | none => rw [hk] at hr; cases hr
      | some k =>
        rw [hk] at hr
        simp only [Option.bind_some, Option.some.injEq] at hr
        subst hr
        exact ⟨_, by simpa using hget, rfl, symKind_ofUInt8?_eq_some hk, rfl, rfl, rfl⟩
  · simp only [hle, ↓reduceIte] at h; cases h

theorem decodeNodeRecs?_of_valid (bs : List UInt8) (off count : Nat)
    (hle : off + 16 * count ≤ bs.length)
    (har : ∀ i < count, ((rd32Bs bs (off + 16 * i + 8) >>> 16).toUInt16).toNat ≤ 6) :
    ∃ arr : Array NodeRec,
      decodeNodeRecs? bs off count = some arr ∧ arr.size = count ∧
      ∀ i < count, ∃ r : NodeRec, arr[i]? = some r ∧
        r.a0 = rd32Bs bs (off + 16 * i) ∧
        r.a1 = rd32Bs bs (off + 16 * i + 4) ∧
        r.op = (rd32Bs bs (off + 16 * i + 8)).toUInt16 ∧
        r.ar.toUInt16 = (rd32Bs bs (off + 16 * i + 8) >>> 16).toUInt16 ∧
        r.sortId = rd32Bs bs (off + 16 * i + 12) := by
  let g : Nat → NodeRec := fun pos =>
    let w2 := rd32Bs bs (pos + 8)
    ⟨rd32Bs bs pos, rd32Bs bs (pos + 4), w2.toUInt16,
     (ArityCode.ofUInt16? (w2 >>> 16).toUInt16).getD .inline0, rd32Bs bs (pos + 12)⟩
  have hf : ∀ i < count, NodeRec.ofBytesLE? (sliceBytes bs (off + 16 * i) 16) =
      some (g (off + 16 * i)) := by
    intro i hi
    have hraw := rawRecord_ofBytesLE?_slice16 bs (off + 16 * i) (by omega)
    have hks := (arityCode_ofUInt16?_isSome_iff _).mpr (har i hi)
    cases hopt : ArityCode.ofUInt16? (rd32Bs bs (off + 16 * i + 8) >>> 16).toUInt16 with
    | none => rw [hopt] at hks; cases hks
    | some k => simp [NodeRec.ofBytesLE?, hraw, NodeRec.ofRaw?, hopt, g]
  have hdec := decodeRec16ListAux_sliceBytes NodeRec.ofBytesLE? g bs count off [] hle hf
  refine ⟨((List.range count).map (fun i => g (off + 16 * i))).toArray, ?_, by simp, ?_⟩
  · unfold decodeNodeRecs? recordBytes
    simp only [hle, ↓reduceIte, hdec, List.reverse_nil, List.nil_append, Option.map_some]
  · intro i hi
    refine ⟨g (off + 16 * i), by simp [hi], rfl, rfl, rfl, ?_, rfl⟩
    have hks := (arityCode_ofUInt16?_isSome_iff _).mpr (har i hi)
    cases hopt : ArityCode.ofUInt16? (rd32Bs bs (off + 16 * i + 8) >>> 16).toUInt16 with
    | none => rw [hopt] at hks; cases hks
    | some k => simpa [g, hopt] using arityCode_ofUInt16?_eq_some hopt

theorem decodeNodeRecs?_elim {bs : List UInt8} {off count : Nat} {arr : Array NodeRec}
    (h : decodeNodeRecs? bs off count = some arr) :
    off + 16 * count ≤ bs.length ∧ arr.size = count ∧
    ∀ i < count, ∃ r : NodeRec, arr[i]? = some r ∧
      r.a0 = rd32Bs bs (off + 16 * i) ∧
      r.a1 = rd32Bs bs (off + 16 * i + 4) ∧
      r.op = (rd32Bs bs (off + 16 * i + 8)).toUInt16 ∧
      r.ar.toUInt16 = (rd32Bs bs (off + 16 * i + 8) >>> 16).toUInt16 ∧
      r.sortId = rd32Bs bs (off + 16 * i + 12) := by
  unfold decodeNodeRecs? recordBytes at h
  by_cases hle : off + 16 * count ≤ bs.length
  · simp only [hle, ↓reduceIte] at h
    cases hxs : decodeRec16ListAux NodeRec.ofBytesLE? count (sliceBytes bs off (16 * count)) [] with
    | none => rw [hxs] at h; cases h
    | some xs =>
      rw [hxs, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨hlen, hall⟩ := decodeRec16ListAux_elim NodeRec.ofBytesLE? bs count off [] xs hle hxs
      refine ⟨hle, by simpa using hlen, fun i hi => ?_⟩
      obtain ⟨r, hr, hget⟩ := hall i hi
      have hraw := rawRecord_ofBytesLE?_slice16 bs (off + 16 * i) (by omega)
      simp only [NodeRec.ofBytesLE?, hraw, Option.bind_eq_bind, Option.bind_some,
        NodeRec.ofRaw?] at hr
      cases hk : ArityCode.ofUInt16? (rd32Bs bs (off + 16 * i + 8) >>> 16).toUInt16 with
      | none => rw [hk] at hr; cases hr
      | some k =>
        rw [hk] at hr
        simp only [Option.bind_some, Option.some.injEq] at hr
        subst hr
        exact ⟨_, by simpa using hget, rfl, rfl, rfl, arityCode_ofUInt16?_eq_some hk, rfl⟩
  · simp only [hle, ↓reduceIte] at h; cases h

/-! ## 5. `PROB.DT` & `CERT.STEP` Structural Decoding Bridges -/

theorem decodeDtTableAux_of_dtValidFrom (ws : Array UInt32) :
    ∀ fuel pos acc, DtValidFrom ws fuel pos →
      ∃ dts, decodeDtTableAux ws fuel pos acc = some dts
  | 0, pos, acc, h => by
    dsimp only [DtValidFrom] at h
    refine ⟨acc.reverse.toArray, ?_⟩
    dsimp only [decodeDtTableAux]
    rw [beq_iff_eq.mpr h]
    rfl
  | fuel + 1, pos, acc, h => by
    rcases h with rfl | ⟨h2, pos', hlt, _, ⟨ctors, hct⟩, hrest⟩
    · refine ⟨acc.reverse.toArray, ?_⟩
      dsimp only [decodeDtTableAux]
      rw [beq_self_eq_true]
      rfl
    · have hne : (pos == ws.size) = false := by simp; omega
      have h1 : pos + 1 < ws.size := by omega
      have hg : ws.getD (pos + 1) 0 = ws[pos + 1] := by simp [h1]
      rw [hg] at hct
      obtain ⟨dts, hdts⟩ :=
        decodeDtTableAux_of_dtValidFrom ws fuel pos' (⟨ws[pos], ctors⟩ :: acc) hrest
      refine ⟨dts, ?_⟩
      dsimp only [decodeDtTableAux]
      rw [hne, ite_eq_right Bool.false_ne_true, dite_eq_left h1, hct]
      dsimp only
      rw [ite_eq_left hlt, hdts]

theorem decodeStepsAux_of_valid (stepWs : Array UInt32) (totalNodes : Nat) :
    ∀ k pos s acc,
      (∀ st ∈ acc,
        (StepOp.ofUInt16? st.hdr.opc).isSome = true ∧
        (st.hdr.concl = noneId ∨ st.hdr.concl.toNat < totalNodes)) →
      (∀ i (hi : i < acc.length),
        ∀ pid ∈ (acc.reverse[i]'(by simpa using hi)).prems.toList, pid.toNat < i) →
      acc.length = s →
      StepsValidFrom stepWs totalNodes k pos s →
      ∃ steps : Array DecodedStep,
        decodeStepsAux stepWs k pos acc = some steps ∧
        steps.size = s + k ∧
        ∀ i < steps.size, ∀ st, steps[i]? = some st →
          (StepOp.ofUInt16? st.hdr.opc).isSome = true ∧
          (st.hdr.concl = noneId ∨ st.hdr.concl.toNat < totalNodes) ∧
          (∀ pid ∈ st.prems.toList, pid.toNat < i)
  | 0, pos, s, acc, haccOk, haccPrem, haccLen, hval => by
    dsimp only [StepsValidFrom] at hval
    refine ⟨acc.reverse.toArray, ?_, by simp [haccLen], ?_⟩
    · dsimp only [decodeStepsAux]
      rw [beq_iff_eq.mpr hval]
      rfl
    intro i hi st hst
    simp only [List.getElem?_toArray] at hst
    have hi' : i < acc.reverse.length := by simpa using hi
    have hmem : st ∈ acc := by
      have : st ∈ acc.reverse := by
        rw [List.getElem?_eq_getElem hi', Option.some.injEq] at hst
        subst hst; exact List.getElem_mem hi'
      exact List.mem_reverse.mp this
    have ⟨hop, hco⟩ := haccOk st hmem
    refine ⟨hop, hco, ?_⟩
    rw [List.getElem?_eq_getElem hi', Option.some.injEq] at hst
    subst hst
    exact haccPrem i (by simpa using hi')
  | k + 1, pos, s, acc, haccOk, haccPrem, haccLen, hval => by
    rcases hval with ⟨h4, hop, hconcl, hnext, hprems, hrest⟩
    have h3 : pos + 3 < stepWs.size := by omega
    have hg0 : stepWs.getD pos 0 = stepWs[pos] := by simp [show pos < stepWs.size by omega]
    have hg1 : stepWs.getD (pos + 1) 0 = stepWs[pos + 1] := by
      simp [show pos + 1 < stepWs.size by omega]
    have hg2 : stepWs.getD (pos + 2) 0 = stepWs[pos + 2] := by
      simp [show pos + 2 < stepWs.size by omega]
    have hg3 : stepWs.getD (pos + 3) 0 = stepWs[pos + 3] := by
      simp [show pos + 3 < stepWs.size by omega]
    let hdr := StepHeader.ofRaw ⟨stepWs[pos], stepWs[pos + 1], stepWs[pos + 2], stepWs[pos + 3]⟩
    let prems := stepWs.extract (pos + 4) (pos + 4 + hdr.nPrem.toNat)
    let args :=
      stepWs.extract (pos + 4 + hdr.nPrem.toNat) (pos + 4 + hdr.nPrem.toNat + hdr.nArg.toNat)
    let stNew : DecodedStep := ⟨hdr, prems, args⟩
    have hstNewOk : (StepOp.ofUInt16? stNew.hdr.opc).isSome = true ∧
        (stNew.hdr.concl = noneId ∨ stNew.hdr.concl.toNat < totalNodes) := by
      simpa [stNew, hdr, StepHeader.ofRaw, hg0, hg1] using And.intro hop hconcl
    have hstNewPrem : ∀ pid ∈ stNew.prems.toList, pid.toNat < s := by
      intro pid hpid
      rw [Array.mem_toList_iff] at hpid
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hpid
      have hjLt : j < hdr.nPrem.toNat := by
        simp only [stNew, prems, Array.size_extract] at hj; omega
      have heq : (stepWs.extract (pos + 4) (pos + 4 + hdr.nPrem.toNat))[j] =
          stepWs[pos + 4 + j]'(by simp only [hdr, StepHeader.ofRaw, ← hg2] at hjLt ⊢; omega) := by
        simp [Array.getElem_extract]
      rw [heq]
      have hp := hprems j (by simpa [hdr, StepHeader.ofRaw, hg2] using hjLt)
      simpa [show pos + 4 + j < stepWs.size by
        simp only [hdr, StepHeader.ofRaw, ← hg2] at hjLt ⊢; omega] using hp
    have haccOk' : ∀ st ∈ stNew :: acc,
        (StepOp.ofUInt16? st.hdr.opc).isSome = true ∧
        (st.hdr.concl = noneId ∨ st.hdr.concl.toNat < totalNodes) := by
      intro st hmem
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hstNewOk
      · exact haccOk st htail
    have haccPrem' : ∀ i (hi : i < (stNew :: acc).length),
        ∀ pid ∈ ((stNew :: acc).reverse[i]'(by simpa using hi)).prems.toList, pid.toNat < i := by
      intro i hi pid hpid
      simp only [List.reverse_cons] at hpid
      by_cases hilt : i < acc.length
      · have hget : (acc.reverse ++ [stNew])[i]'(by simp at hi ⊢; omega) =
            acc.reverse[i]'(by simpa using hilt) :=
          List.getElem_append_left (by simpa using hilt)
        rw [hget] at hpid
        exact haccPrem i hilt pid hpid
      · have his : i = acc.length := by simp at hi; omega
        have hget : (acc.reverse ++ [stNew])[i]'(by simp at hi ⊢; omega) = stNew := by
          rw [List.getElem_append_right (by simp; omega)]
          simp [his]
        rw [hget] at hpid
        rw [his, haccLen]
        exact hstNewPrem pid hpid
    have hrest' : StepsValidFrom stepWs totalNodes k
        (pos + 4 + hdr.nPrem.toNat + hdr.nArg.toNat) (s + 1) := by
      simpa [hdr, StepHeader.ofRaw, hg2, hg3] using hrest
    obtain ⟨steps, hdec, hsz, hall⟩ := decodeStepsAux_of_valid stepWs totalNodes k
      (pos + 4 + hdr.nPrem.toNat + hdr.nArg.toNat) (s + 1) (stNew :: acc)
      haccOk' haccPrem' (by simp [haccLen]) hrest'
    refine ⟨steps, ?_, by omega, hall⟩
    dsimp only [decodeStepsAux]
    simp only [h3, ↓reduceDIte]
    have hnext' : pos + 4 + hdr.nPrem.toNat + hdr.nArg.toNat ≤ stepWs.size := by
      simpa [hdr, StepHeader.ofRaw, hg2, hg3] using hnext
    change (if pos + 4 + hdr.nPrem.toNat + hdr.nArg.toNat ≤ stepWs.size then
      decodeStepsAux stepWs k (pos + 4 + hdr.nPrem.toNat + hdr.nArg.toNat) (stNew :: acc)
      else none) = some steps
    simp only [hnext', ↓reduceIte]
    exact hdec

end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
