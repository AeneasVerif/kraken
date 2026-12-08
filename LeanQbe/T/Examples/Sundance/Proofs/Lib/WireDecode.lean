/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.Check.Base
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Examples.Sundance.Proofs.Lib.WireLemmas
import Init.Omega
import Init.Data.BitVec.Lemmas

/-!
# Little-Endian Byte-Reader & `PROB`/`CERT` Wire Decode Bridges (`Sundance.Proofs.Lib.WireDecode`)

Pure `<= std3` library bridging C0 alignment-safe byte reads (`sc_rd32`, `sc_rd64`) directly to
`Sundance.Ref.Wire` decoders (`decodeProbBytes?`, `decodeCertBytes?`, `decodeSortRecs?`,
`decodeSymRecs?`, `decodeNodeRecs?`, `decodeDtTable?`, `decodeSteps?`, `decodeLitMap?`,
`decodeBbTree?`) and to `bytesOf (t := i32)` / `bytesOf (t := i64)` for sub-checker dispatch.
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
  | 0, off, acc, _ => by simp [decodeU32ListAux, sliceBytes]
  | k + 1, off, acc, hle => by
    have h4 : 4 * (k + 1) = 4 * k + 4 := by omega
    rw [h4, sliceBytes_cons4 bs off (4 * k) (by omega)]
    simp only [decodeU32ListAux]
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
  | 0, off, acc, _ => by simp [decodeU64ListAux, sliceBytes]
  | k + 1, off, acc, hle => by
    have h8 : 8 * (k + 1) = (8 * k + 4) + 4 := by omega
    rw [h8, sliceBytes_cons4 bs off (8 * k + 4) (by omega),
        sliceBytes_cons4 bs (off + 4) (8 * k) (by omega)]
    simp only [decodeU64ListAux]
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
  | 0, off, acc, _, _ => by simp [decodeRec16ListAux, sliceBytes]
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
    unfold decodeRec16ListAux
    simp only [hnotlt, ↓reduceIte, htake, h0, hdrop]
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
    simp only [Nat.mul_zero, sliceBytes, List.take_zero, decodeRec16ListAux,
      Option.some.injEq] at h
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
    unfold decodeRec16ListAux at h
    simp only [hnotlt, ↓reduceIte, htake, hdrop] at h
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
              | nil => simp [decodeRec16ListAux] at hr; exact ⟨[], by simp [hr]⟩
              | cons => simp [decodeRec16ListAux] at hr
            | succ m ih =>
              intro b a r hr
              unfold decodeRec16ListAux at hr
              split at hr
              · cases hr
              · cases hm : f (b.take 16) with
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
  unfold SortKind.ofUInt32? at h
  split at h <;> cases h <;> simp_all [SortKind.toUInt32]

theorem symKind_ofUInt8?_eq_some {b : UInt8} {k : SymKind}
    (h : SymKind.ofUInt8? b = some k) : k.toUInt8 = b := by
  unfold SymKind.ofUInt8? at h
  split at h <;> cases h <;> simp_all [SymKind.toUInt8]

theorem arityCode_ofUInt16?_eq_some {a : UInt16} {k : ArityCode}
    (h : ArityCode.ofUInt16? a = some k) : k.toUInt16 = a := by
  unfold ArityCode.ofUInt16? at h
  split at h <;> cases h <;> simp_all [ArityCode.toUInt16]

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
    simp only [DtValidFrom] at h
    exact ⟨acc.reverse.toArray, by simp [decodeDtTableAux, h]⟩
  | fuel + 1, pos, acc, h => by
    rcases h with rfl | ⟨h2, pos', hlt, _, ⟨ctors, hct⟩, hrest⟩
    · exact ⟨acc.reverse.toArray, by simp [decodeDtTableAux]⟩
    · have hne : (pos == ws.size) = false := by simp; omega
      have h1 : pos + 1 < ws.size := by omega
      have hg : ws.getD (pos + 1) 0 = ws[pos + 1] := by simp [h1]
      rw [hg] at hct
      obtain ⟨dts, hdts⟩ :=
        decodeDtTableAux_of_dtValidFrom ws fuel pos' (⟨ws[pos], ctors⟩ :: acc) hrest
      exact ⟨dts, by simp [decodeDtTableAux, hne, h1, hct, hlt, hdts]⟩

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
    simp only [StepsValidFrom] at hval
    refine ⟨acc.reverse.toArray, by simp [decodeStepsAux, hval], by simp [haccLen], ?_⟩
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
    unfold decodeStepsAux
    simp only [h3, ↓reduceDIte]
    have hnext' : pos + 4 + hdr.nPrem.toNat + hdr.nArg.toNat ≤ stepWs.size := by
      simpa [hdr, StepHeader.ofRaw, hg2, hg3] using hnext
    change (if pos + 4 + hdr.nPrem.toNat + hdr.nArg.toNat ≤ stepWs.size then
      decodeStepsAux stepWs k (pos + 4 + hdr.nPrem.toNat + hdr.nArg.toNat) (stNew :: acc)
      else none) = some steps
    simp only [hnext', ↓reduceIte]
    exact hdec

/-! ## 6. `ProbDagWf` Sort-Resolution & Reverse Byte-Read Bridges -/

theorem resolveSort_of_valid (sorts : Array SortRec)
    (hself : ∀ i < sorts.size, ∃ r, sorts[i]? = some r ∧
      r.self.toNat = i ∧
      (r.kind = .bv → 0 < r.a.toNat) ∧
      (r.kind = .array → r.a.toNat < i ∧ r.b.toNat < i) ∧
      (r.kind = .seq → r.a.toNat < i)) :
    ∀ i < sorts.size, ∃ s, resolveSort sorts i = some s ∧ s.wf := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    obtain ⟨r, hr, _, hbv, harr, hseq⟩ := hself i hi
    unfold resolveSort
    rw [hr]
    cases hk : r.kind with
    | bool => exact ⟨.bool, by simp [hk], trivial⟩
    | int => exact ⟨.int, by simp [hk], trivial⟩
    | real => exact ⟨.real, by simp [hk], trivial⟩
    | bv =>
      have hpos := hbv hk
      exact ⟨.bv r.a.toNat, by simp [hk, hpos], hpos⟩
    | array =>
      obtain ⟨ha, hb⟩ := harr hk
      obtain ⟨sa, hsa, hwa⟩ := ih r.a.toNat ha (by omega)
      obtain ⟨sb, hsb, hwb⟩ := ih r.b.toNat hb (by omega)
      exact ⟨.array sa sb, by simp [hk, ha, hb, hsa, hsb], ⟨hwa, hwb⟩⟩
    | usort => exact ⟨.usort r.a.toNat, by simp [hk], trivial⟩
    | seq =>
      have ha := hseq hk
      obtain ⟨sa, hsa, hwa⟩ := ih r.a.toNat ha (by omega)
      exact ⟨.seq sa, by simp [hk, ha, hsa], hwa⟩
    | char => exact ⟨.char, by simp [hk], trivial⟩
    | reglan => exact ⟨.regLan, by simp [hk], trivial⟩
    | dt => exact ⟨.dt r.a.toNat, by simp [hk], trivial⟩

/-- Reverse elimination of `decodeProbBytes?`: header words and section arrays match `rd32Bs`. -/
theorem decodeProbBytes?_elim {bs : List UInt8} {prob : SundanceProb}
    (h : decodeProbBytes? bs = some prob) :
    prob.hdr.headerValid = true ∧
    prob.hdr.probBytes.toNat = prob.hdr.layout.totalBytes ∧
    bs.length = prob.hdr.layout.totalBytes ∧
    64 ≤ bs.length ∧
    rd32Bs bs 8 = prob.hdr.nSorts ∧
    rd32Bs bs 12 = prob.hdr.nSyms ∧
    rd32Bs bs 16 = prob.hdr.nNodes ∧
    rd32Bs bs 20 = prob.hdr.nPool ∧
    rd32Bs bs 24 = prob.hdr.nLit ∧
    rd32Bs bs 28 = prob.hdr.nAsserts ∧
    rd32Bs bs 32 = prob.hdr.nLemmas ∧
    rd32Bs bs 36 = prob.hdr.nDt ∧
    prob.sorts.size = prob.hdr.nSorts.toNat ∧
    prob.syms.size = prob.hdr.nSyms.toNat ∧
    prob.nodes.size = prob.hdr.nNodes.toNat ∧
    prob.pool.size = prob.hdr.nPool.toNat ∧
    prob.lits.size = prob.hdr.nLit.toNat ∧
    prob.asserts.size = prob.hdr.nAsserts.toNat ∧
    prob.lemmas.size = prob.hdr.nLemmas.toNat ∧
    prob.dtRaw.size = prob.hdr.nDt.toNat ∧
    decodeSortRecs? bs prob.hdr.layout.sortOff prob.hdr.nSorts.toNat = some prob.sorts ∧
    decodeSymRecs? bs prob.hdr.layout.symOff prob.hdr.nSyms.toNat = some prob.syms ∧
    decodeNodeRecs? bs prob.hdr.layout.nodeOff prob.hdr.nNodes.toNat = some prob.nodes ∧
    decodeU32Array? bs prob.hdr.layout.poolOff prob.hdr.nPool.toNat = some prob.pool ∧
    decodeU64Array? bs prob.hdr.layout.litOff prob.hdr.nLit.toNat = some prob.lits ∧
    decodeU32Array? bs prob.hdr.layout.assertOff prob.hdr.nAsserts.toNat = some prob.asserts ∧
    decodeU32Array? bs prob.hdr.layout.lemmaOff prob.hdr.nLemmas.toNat = some prob.lemmas ∧
    decodeU32Array? bs prob.hdr.layout.dtOff prob.hdr.nDt.toNat = some prob.dtRaw ∧
    decodeDtTable? prob.dtRaw = some prob.dts := by
  unfold decodeProbBytes? at h
  simp only [Option.bind_eq_bind] at h
  cases hhw : decodeU32Array? bs 0 probHeaderWords with
  | none => rw [hhw] at h; cases h
  | some hdrWs =>
    rw [hhw, Option.bind_some] at h
    cases hhd : ProbHeader.ofWords? hdrWs with
    | none => rw [hhd] at h; cases h
    | some hdr =>
      rw [hhd, Option.bind_some] at h
      by_cases hval : hdr.headerValid = true
      · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hpb : (hdr.probBytes.toNat != hdr.layout.totalBytes) = true
        · simp only [hpb, ↓reduceIte] at h; cases h
        · simp only [Bool.not_eq_true] at hpb
          simp only [hpb, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hlen : (bs.length != hdr.layout.totalBytes) = true
          · simp only [hlen, ↓reduceIte] at h; cases h
          · simp only [Bool.not_eq_true] at hlen
            simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
            cases hso : decodeSortRecs? bs hdr.layout.sortOff hdr.nSorts.toNat with
            | none => rw [hso] at h; cases h
            | some sorts =>
              rw [hso, Option.bind_some] at h
              cases hsy : decodeSymRecs? bs hdr.layout.symOff hdr.nSyms.toNat with
              | none => rw [hsy] at h; cases h
              | some syms =>
                rw [hsy, Option.bind_some] at h
                cases hno : decodeNodeRecs? bs hdr.layout.nodeOff hdr.nNodes.toNat with
                | none => rw [hno] at h; cases h
                | some nodes =>
                  rw [hno, Option.bind_some] at h
                  cases hpo : decodeU32Array? bs hdr.layout.poolOff hdr.nPool.toNat with
                  | none => rw [hpo] at h; cases h
                  | some pool =>
                    rw [hpo, Option.bind_some] at h
                    cases hli : decodeU64Array? bs hdr.layout.litOff hdr.nLit.toNat with
                    | none => rw [hli] at h; cases h
                    | some lits =>
                      rw [hli, Option.bind_some] at h
                      cases has : decodeU32Array? bs hdr.layout.assertOff hdr.nAsserts.toNat with
                      | none => rw [has] at h; cases h
                      | some asserts =>
                        rw [has, Option.bind_some] at h
                        cases hle : decodeU32Array? bs hdr.layout.lemmaOff hdr.nLemmas.toNat with
                        | none => rw [hle] at h; cases h
                        | some lemmas =>
                          rw [hle, Option.bind_some] at h
                          cases hdt : decodeU32Array? bs hdr.layout.dtOff hdr.nDt.toNat with
                          | none => rw [hdt] at h; cases h
                          | some dtRaw =>
                            rw [hdt, Option.bind_some] at h
                            cases hdts : decodeDtTable? dtRaw with
                            | none => rw [hdts] at h; cases h
                            | some dts =>
                              rw [hdts, Option.bind_some, Option.some.injEq] at h
                              subst h
                              obtain ⟨h64, hwSz, hwGet⟩ := decodeU32Array?_elim hhw
                              unfold ProbHeader.ofWords? at hhd
                              simp only [hwSz, ↓reduceDIte, Option.some.injEq] at hhd
                              simp only [probHeaderWords] at h64 hwSz hwGet
                              have hge : ∀ k (hk : k < 16),
                                  hdrWs[k]'(by omega) = rd32Bs bs (4 * k) := by
                                intro k hk
                                have := hwGet k hk
                                rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at this
                                simpa using this
                              have hpbeq : hdr.probBytes.toNat = hdr.layout.totalBytes := by
                                simpa using hpb
                              have hleneq : bs.length = hdr.layout.totalBytes := by
                                simpa using hlen
                              refine ⟨hval, hpbeq, hleneq, by omega,
                                ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                                (decodeSortRecs?_elim hso).2.1,
                                (decodeSymRecs?_elim hsy).2.1,
                                (decodeNodeRecs?_elim hno).2.1,
                                (decodeU32Array?_elim hpo).2.1,
                                (decodeU64Array?_elim hli).2.1,
                                (decodeU32Array?_elim has).2.1,
                                (decodeU32Array?_elim hle).2.1,
                                (decodeU32Array?_elim hdt).2.1,
                                hso, hsy, hno, hpo, hli, has, hle, hdt, hdts⟩
                              · rw [← hhd]; simpa using (hge 2 (by omega)).symm
                              · rw [← hhd]; simpa using (hge 3 (by omega)).symm
                              · rw [← hhd]; simpa using (hge 4 (by omega)).symm
                              · rw [← hhd]; simpa using (hge 5 (by omega)).symm
                              · rw [← hhd]; simpa using (hge 6 (by omega)).symm
                              · rw [← hhd]; simpa using (hge 7 (by omega)).symm
                              · rw [← hhd]; simpa using (hge 8 (by omega)).symm
                              · rw [← hhd]; simpa using (hge 9 (by omega)).symm
      · simp only [hval, Bool.not_false, ↓reduceIte] at h; cases h

/-- Reverse elimination of `decodeCertBytes?`: header words and section arrays match `rd32Bs`. -/
theorem decodeCertBytes?_elim {bs : List UInt8} {cert : SundanceCert}
    (h : decodeCertBytes? bs = some cert) :
    cert.hdr.headerValid = true ∧
    bs.length = cert.hdr.layout.totalBytes ∧
    64 ≤ bs.length ∧
    rd32Bs bs 8 = cert.hdr.nSortsX ∧
    rd32Bs bs 12 = cert.hdr.nSymsX ∧
    rd32Bs bs 16 = cert.hdr.nNodesX ∧
    rd32Bs bs 20 = cert.hdr.nPoolX ∧
    rd32Bs bs 24 = cert.hdr.nLitX ∧
    rd32Bs bs 28 = cert.hdr.nSteps ∧
    rd32Bs bs 32 = cert.hdr.stepWords ∧
    rd32Bs bs 36 = cert.hdr.maxDepth ∧
    rd32Bs bs 44 = cert.hdr.auxBytes ∧
    cert.sortsX.size = cert.hdr.nSortsX.toNat ∧
    cert.symsX.size = cert.hdr.nSymsX.toNat ∧
    cert.nodesX.size = cert.hdr.nNodesX.toNat ∧
    cert.poolX.size = cert.hdr.nPoolX.toNat ∧
    cert.litX.size = cert.hdr.nLitX.toNat ∧
    cert.aux = sliceBytes bs cert.hdr.layout.auxOff cert.hdr.auxBytes.toNat ∧
    cert.hdr.layout.auxOff + cert.hdr.auxBytes.toNat ≤ bs.length ∧
    ∃ stepWs : Array UInt32,
      decodeU32Array? bs cert.hdr.layout.stepOff cert.hdr.stepWords.toNat = some stepWs ∧
      decodeSteps? stepWs cert.hdr.nSteps.toNat = some cert.steps := by
  unfold decodeCertBytes? at h
  simp only [Option.bind_eq_bind] at h
  cases hhw : decodeU32Array? bs 0 certHeaderWords with
  | none => rw [hhw] at h; cases h
  | some hdrWs =>
    rw [hhw, Option.bind_some] at h
    cases hhd : CertHeader.ofWords? hdrWs with
    | none => rw [hhd] at h; cases h
    | some hdr =>
      rw [hhd, Option.bind_some] at h
      by_cases hval : hdr.headerValid = true
      · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlen : (bs.length != hdr.layout.totalBytes) = true
        · simp only [hlen, ↓reduceIte] at h; cases h
        · simp only [Bool.not_eq_true] at hlen
          simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
          cases hso : decodeSortRecs? bs hdr.layout.sortXOff hdr.nSortsX.toNat with
          | none => rw [hso] at h; cases h
          | some sortsX =>
            rw [hso, Option.bind_some] at h
            cases hsy : decodeSymRecs? bs hdr.layout.symXOff hdr.nSymsX.toNat with
            | none => rw [hsy] at h; cases h
            | some symsX =>
              rw [hsy, Option.bind_some] at h
              cases hno : decodeNodeRecs? bs hdr.layout.nodeXOff hdr.nNodesX.toNat with
              | none => rw [hno] at h; cases h
              | some nodesX =>
                rw [hno, Option.bind_some] at h
                cases hpo : decodeU32Array? bs hdr.layout.poolXOff hdr.nPoolX.toNat with
                | none => rw [hpo] at h; cases h
                | some poolX =>
                  rw [hpo, Option.bind_some] at h
                  cases hli : decodeU64Array? bs hdr.layout.litXOff hdr.nLitX.toNat with
                  | none => rw [hli] at h; cases h
                  | some litX =>
                    rw [hli, Option.bind_some] at h
                    cases hsw : decodeU32Array? bs hdr.layout.stepOff hdr.stepWords.toNat with
                    | none => rw [hsw] at h; cases h
                    | some stepWs =>
                      rw [hsw, Option.bind_some] at h
                      cases hst : decodeSteps? stepWs hdr.nSteps.toNat with
                      | none => rw [hst] at h; cases h
                      | some steps =>
                        rw [hst, Option.bind_some, Option.some.injEq] at h
                        subst h
                        obtain ⟨h64, hwSz, hwGet⟩ := decodeU32Array?_elim hhw
                        unfold CertHeader.ofWords? at hhd
                        simp only [hwSz, ↓reduceDIte, Option.some.injEq] at hhd
                        simp only [certHeaderWords] at h64 hwSz hwGet
                        have hge : ∀ k (hk : k < 16), hdrWs[k]'(by omega) = rd32Bs bs (4 * k) := by
                          intro k hk
                          have := hwGet k hk
                          rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at this
                          simpa using this
                        have hleneq : bs.length = hdr.layout.totalBytes := by simpa using hlen
                        have hauxLe : hdr.layout.auxOff + hdr.auxBytes.toNat ≤ bs.length := by
                          rw [hleneq]
                          exact align8_ge _
                        refine ⟨hval, hleneq, by omega,
                          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                          (decodeSortRecs?_elim hso).2.1,
                          (decodeSymRecs?_elim hsy).2.1,
                          (decodeNodeRecs?_elim hno).2.1,
                          (decodeU32Array?_elim hpo).2.1,
                          (decodeU64Array?_elim hli).2.1,
                          rfl, hauxLe, stepWs, hsw, hst⟩
                        · rw [← hhd]; simpa using (hge 2 (by omega)).symm
                        · rw [← hhd]; simpa using (hge 3 (by omega)).symm
                        · rw [← hhd]; simpa using (hge 4 (by omega)).symm
                        · rw [← hhd]; simpa using (hge 5 (by omega)).symm
                        · rw [← hhd]; simpa using (hge 6 (by omega)).symm
                        · rw [← hhd]; simpa using (hge 7 (by omega)).symm
                        · rw [← hhd]; simpa using (hge 8 (by omega)).symm
                        · rw [← hhd]; simpa using (hge 9 (by omega)).symm
                        · rw [← hhd]; simpa using (hge 11 (by omega)).symm
      · simp only [hval, Bool.not_false, ↓reduceIte] at h; cases h

/-! ## 7. `bytesOf (t := i32)` & `bytesOf (t := i64)` ↔ `rd32Bs` / `rd64Bs` Bridges -/

private theorem toBytes4_u32 (w : BitVec 32) :
    Int.toBytes 4 w.toInt = u32ToBytesLE (UInt32.ofBitVec w) := by
  have hlen : (Int.toBytes 4 w.toInt).length = 4 := Int.toBytes_length 4 w.toInt
  have h1 := ofBytes_toBytes 4 w.toInt
  cases hb : Int.toBytes 4 w.toInt with
  | nil => simp [hb] at hlen
  | cons b0 r1 =>
    cases r1 with
    | nil => simp [hb] at hlen
    | cons b1 r2 =>
      cases r2 with
      | nil => simp [hb] at hlen
      | cons b2 r3 =>
        cases r3 with
        | nil => simp [hb] at hlen
        | cons b3 r4 =>
          cases r4 with
          | cons _ _ => simp [hb] at hlen
          | nil =>
            rw [hb] at h1
            have hof : Int.ofBytes [b0, b1, b2, b3] =
                ((b0.toNat + 256 * (b1.toNat +
                  256 * (b2.toNat + 256 * b3.toNat)) : Nat) : Int) := by
              simp [Int.ofBytes]; omega
            rw [hof] at h1
            have hw : (w.toInt).take 32 = (w.toNat : Int) := by
              simp only [Int.take, BitVec.toInt_eq_msb_cond]
              have hlt := w.isLt
              cases w.msb
              · simp; exact Int.emod_eq_of_lt (by omega) (by omega)
              · simp only [↓reduceIte]
                have : ((w.toNat : Int) - 4294967296) % 4294967296 =
                    (w.toNat : Int) % 4294967296 := Int.sub_emod_right _ _
                change ((w.toNat : Int) - 4294967296) % 4294967296 = _
                rw [this]; exact Int.emod_eq_of_lt (by omega) (by omega)
            rw [show 8 * 4 = 32 from rfl, hw] at h1
            have hnat : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) =
                w.toNat := Int.ofNat.inj h1
            have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
            have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
            unfold u32ToBytesLE
            simp only [List.cons.injEq, and_true]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.eq_of_toBitVec_eq <;>
              apply BitVec.eq_of_toNat_eq <;>
              simp [Nat.shiftRight_eq_div_pow] <;> omega

/-- Every `BitVec 32` word in `bytesOf (t := i32) ws` equals `rd32Bs` at byte offset `4 * k`. -/
theorem bytesOf_i32_rd32Bs (ws : List (BitVec 32)) (k : Nat) (hk : k < ws.length) :
    (rd32Bs (bytesOf (t := i32) ws) (4 * k)).toBitVec = ws[k] := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w rest ih =>
    have hcons : bytesOf (t := i32) (w :: rest) =
        u32ToBytesLE (UInt32.ofBitVec w) ++ bytesOf (t := i32) rest := by
      change Int.toBytes 4 w.toInt ++ bytesOf (t := i32) rest = _
      rw [toBytes4_u32]
    rw [hcons]
    cases k with
    | zero =>
      have h4 : sliceBytes (u32ToBytesLE (UInt32.ofBitVec w) ++ bytesOf (t := i32) rest) 0 4 =
          u32ToBytesLE (UInt32.ofBitVec w) := by
        unfold sliceBytes
        rw [List.drop_zero, List.take_append_of_le_length (by simp [u32ToBytesLE]),
            ← u32ToBytesLE_length (UInt32.ofBitVec w), List.take_length]
      have hu := u32OfBytesLE?_slice4
        (u32ToBytesLE (UInt32.ofBitVec w) ++ bytesOf (t := i32) rest) 0 (by simp [u32ToBytesLE])
      rw [h4, u32OfBytesLE?_toBytesLE, Option.some.injEq] at hu
      rw [← hu]; rfl
    | succ j =>
      have hlen : (u32ToBytesLE (UInt32.ofBitVec w)).length = 4 := rfl
      have hdrop : ∀ d, (u32ToBytesLE (UInt32.ofBitVec w) ++ bytesOf (t := i32) rest).getD
          (4 * (j + 1) + d) 0 = (bytesOf (t := i32) rest).getD (4 * j + d) 0 := by
        intro d
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
        congr 2; omega
      have hrd :
          rd32Bs (u32ToBytesLE (UInt32.ofBitVec w) ++ bytesOf (t := i32) rest) (4 * (j + 1)) =
          rd32Bs (bytesOf (t := i32) rest) (4 * j) := by
        unfold rd32Bs
        have h0 := hdrop 0; simp only [Nat.add_zero] at h0
        rw [h0, hdrop 1, hdrop 2, hdrop 3]
      rw [hrd]
      exact ih j (by simpa using hk)

private theorem toBytes8_u64 (w : BitVec 64) :
    Int.toBytes 8 w.toInt = u64ToBytesLE (UInt64.ofBitVec w) := by
  have hlen : (Int.toBytes 8 w.toInt).length = 8 := Int.toBytes_length 8 w.toInt
  have h1 := ofBytes_toBytes 8 w.toInt
  cases hb : Int.toBytes 8 w.toInt with
  | nil => simp [hb] at hlen
  | cons b0 r1 =>
    cases r1 with
    | nil => simp [hb] at hlen
    | cons b1 r2 =>
      cases r2 with
      | nil => simp [hb] at hlen
      | cons b2 r3 =>
        cases r3 with
        | nil => simp [hb] at hlen
        | cons b3 r4 =>
          cases r4 with
          | nil => simp [hb] at hlen
          | cons b4 r5 =>
            cases r5 with
            | nil => simp [hb] at hlen
            | cons b5 r6 =>
              cases r6 with
              | nil => simp [hb] at hlen
              | cons b6 r7 =>
                cases r7 with
                | nil => simp [hb] at hlen
                | cons b7 r8 =>
                  cases r8 with
                  | cons _ _ => simp [hb] at hlen
                  | nil =>
                    rw [hb] at h1
                    have hof : Int.ofBytes [b0, b1, b2, b3, b4, b5, b6, b7] =
                        ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat +
                          256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat +
                          256 * b7.toNat)))))) : Nat) : Int) := by
                      simp [Int.ofBytes]; omega
                    rw [hof] at h1
                    have hw : (w.toInt).take 64 = (w.toNat : Int) := by
                      simp only [Int.take, BitVec.toInt_eq_msb_cond]
                      have hlt := w.isLt
                      cases w.msb
                      · simp; exact Int.emod_eq_of_lt (by omega) (by omega)
                      · simp only [↓reduceIte]
                        have : ((w.toNat : Int) - 18446744073709551616) % 18446744073709551616 =
                            (w.toNat : Int) % 18446744073709551616 := Int.sub_emod_right _ _
                        change ((w.toNat : Int) - 18446744073709551616) % 18446744073709551616 = _
                        rw [this]; exact Int.emod_eq_of_lt (by omega) (by omega)
                    rw [show 8 * 8 = 64 from rfl, hw] at h1
                    have hnat := Int.ofNat.inj h1
                    have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
                    have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
                    have hb4 := b4.toNat_lt; have hb5 := b5.toNat_lt
                    have hb6 := b6.toNat_lt; have hb7 := b7.toNat_lt
                    unfold u64ToBytesLE u32ToBytesLE
                    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
                    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                      apply UInt8.eq_of_toBitVec_eq <;> apply BitVec.eq_of_toNat_eq <;>
                      simp [Nat.shiftRight_eq_div_pow] <;> omega

/-- Every `BitVec 64` word in `bytesOf (t := i64) ws` equals `rd64Bs` at byte offset `8 * k`. -/
theorem bytesOf_i64_rd64Bs (ws : List (BitVec 64)) (k : Nat) (hk : k < ws.length) :
    (rd64Bs (bytesOf (t := i64) ws) (8 * k)).toBitVec = ws[k] := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w rest ih =>
    have hcons : bytesOf (t := i64) (w :: rest) =
        u64ToBytesLE (UInt64.ofBitVec w) ++ bytesOf (t := i64) rest := by
      change Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest = _
      rw [toBytes8_u64]
    rw [hcons]
    cases k with
    | zero =>
      have h8 : sliceBytes (u64ToBytesLE (UInt64.ofBitVec w) ++ bytesOf (t := i64) rest) 0 8 =
          u64ToBytesLE (UInt64.ofBitVec w) := by
        unfold sliceBytes
        rw [List.drop_zero, List.take_append_of_le_length (by simp [u64ToBytesLE, u32ToBytesLE]),
            ← u64ToBytesLE_length (UInt64.ofBitVec w), List.take_length]
      have hu := u64OfBytesLE?_slice8
        (u64ToBytesLE (UInt64.ofBitVec w) ++ bytesOf (t := i64) rest) 0
        (by simp [u64ToBytesLE, u32ToBytesLE])
      rw [h8, u64OfBytesLE?_toBytesLE, Option.some.injEq] at hu
      rw [← hu]; rfl
    | succ j =>
      have hlen : (u64ToBytesLE (UInt64.ofBitVec w)).length = 8 := rfl
      have hdrop : ∀ d, (u64ToBytesLE (UInt64.ofBitVec w) ++ bytesOf (t := i64) rest).getD
          (8 * (j + 1) + d) 0 = (bytesOf (t := i64) rest).getD (8 * j + d) 0 := by
        intro d
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
        congr 2; omega
      have hrd :
          rd64Bs (u64ToBytesLE (UInt64.ofBitVec w) ++ bytesOf (t := i64) rest) (8 * (j + 1)) =
          rd64Bs (bytesOf (t := i64) rest) (8 * j) := by
        unfold rd64Bs rd32Bs
        have h0 := hdrop 0; simp only [Nat.add_zero] at h0
        have h4 := hdrop 4
        have h5 := hdrop 5
        have h6 := hdrop 6
        have h7 := hdrop 7
        simp only [Nat.add_assoc] at h4 h5 h6 h7 ⊢
        rw [h0, hdrop 1, hdrop 2, hdrop 3, h4, h5, h6, h7]
      rw [hrd]
      exact ih j (by simpa using hk)

/-! ## 8. `DtDeclsWf` (`checkDtDeclsWf`) & `ScopeStateInv` Pure Bridges -/

theorem natListNodupB_of_nodup : ∀ xs : List Nat, xs.Nodup → natListNodupB xs = true
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    unfold natListNodupB
    have hnc : xs.contains x = false := by
      cases hc : xs.contains x with
      | false => rfl
      | true => exact (h.1 (List.contains_iff_mem.mp hc)).elim
    simp only [hnc, Bool.not_false, Bool.true_and]
    exact natListNodupB_of_nodup xs h.2

theorem nodup_of_getElem_ne {xs : List Nat}
    (h : ∀ k (hk : k < xs.length), ∀ j (hj : j < k), xs[j]'(by omega) ≠ xs[k]'hk) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, ih fun k hk j hj => ?_⟩
    · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      exact h (i + 1) (by simp; omega) 0 (by omega) (by simpa using heq.symm)
    · exact h (k + 1) (by simp; omega) (j + 1) (by omega)

theorem nodup_of_count_le_one {xs : List Nat} (h : ∀ x ∈ xs, xs.count x ≤ 1) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons]
    constructor
    · intro hmem
      have hc := h a List.mem_cons_self
      rw [List.count_cons_self] at hc
      have hpos : 0 < rest.count a := List.count_pos_iff.mpr hmem
      omega
    · apply ih
      intro x hx
      have hc := h x (List.mem_cons_of_mem _ hx)
      rw [List.count_cons] at hc
      split at hc <;> omega

theorem sortInhabitedWith_mono {declaredDts inhab₁ inhab₂ : List Nat}
    (hsub : ∀ d, d ∈ inhab₁ → d ∈ inhab₂) :
    ∀ σ : SmtSort, sortInhabitedWith declaredDts inhab₁ σ = true →
      sortInhabitedWith declaredDts inhab₂ σ = true
  | .bool, _ | .int, _ | .real, _ | .bv _, _ | .usort _, _ | .seq _, _ | .char, _ | .regLan, _ =>
      rfl
  | .array _ elem, h => sortInhabitedWith_mono hsub elem h
  | .dt d, h => by
    simp only [sortInhabitedWith, Bool.and_eq_true, List.contains_iff_mem] at h ⊢
    exact ⟨h.1, hsub d h.2⟩

theorem computeInhabitedDts_step (declaredDts : List Nat)
    (specs : List (Nat × List (List SmtSort))) :
    ∀ (fuel : Nat) (init : List Nat),
      (∀ d, d ∈ computeInhabitedDts declaredDts specs fuel init →
        d ∈ computeInhabitedDts declaredDts specs (fuel + 1) init) ∧
      (∀ d ctorArgLists, (d, ctorArgLists) ∈ specs →
        (∃ args ∈ ctorArgLists, ∀ σ ∈ args,
          sortInhabitedWith declaredDts
            (computeInhabitedDts declaredDts specs fuel init) σ = true) →
        d ∈ computeInhabitedDts declaredDts specs (fuel + 1) init)
  | 0, init => by
    simp only [computeInhabitedDts]
    let newly := specs.filterMap fun (dtId, ctorArgLists) =>
      if init.contains dtId then none
      else if ctorArgLists.any (fun args => args.all (sortInhabitedWith declaredDts init)) then
        some dtId
      else none
    constructor
    · intro d hd
      change d ∈ (if newly.isEmpty then init
        else computeInhabitedDts declaredDts specs 0 (init ++ newly))
      by_cases hemp : newly.isEmpty = true
      · simp [hemp, hd]
      · simp [hemp, computeInhabitedDts, hd]
    · intro d ctorArgLists hmem ⟨args, hargs, hall⟩
      change d ∈ (if newly.isEmpty then init
        else computeInhabitedDts declaredDts specs 0 (init ++ newly))
      by_cases hin : d ∈ init
      · by_cases hemp : newly.isEmpty = true
        · simp [hemp, hin]
        · simp [hemp, computeInhabitedDts, hin]
      · have hnotc : init.contains d = false := by
          cases hc : init.contains d with
          | false => rfl
          | true => exact (hin (List.contains_iff_mem.mp hc)).elim
        have hany :
            ctorArgLists.any (fun a => a.all (sortInhabitedWith declaredDts init)) = true := by
          rw [List.any_eq_true]
          exact ⟨args, hargs, List.all_eq_true.mpr hall⟩
        have hdn : d ∈ newly := by
          rw [List.mem_filterMap]
          exact ⟨(d, ctorArgLists), hmem, by dsimp only; rw [hnotc, hany]; rfl⟩
        have hne : newly.isEmpty = false := by
          cases hn : newly with
          | nil => rw [hn] at hdn; cases hdn
          | cons _ _ => rfl
        simp [hne, computeInhabitedDts, hdn]
  | fuel + 1, init => by
    let newly := specs.filterMap fun (dtId, ctorArgLists) =>
      if init.contains dtId then none
      else if ctorArgLists.any (fun args => args.all (sortInhabitedWith declaredDts init)) then
        some dtId
      else none
    have hL : computeInhabitedDts declaredDts specs (fuel + 1) init =
        if newly.isEmpty then init
        else computeInhabitedDts declaredDts specs fuel (init ++ newly) := rfl
    have hR : computeInhabitedDts declaredDts specs (fuel + 2) init =
        if newly.isEmpty then init
        else computeInhabitedDts declaredDts specs (fuel + 1) (init ++ newly) := rfl
    rw [hL, hR]
    by_cases hemp : newly.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      refine ⟨fun _ h => h, fun d ctorArgLists hmem ⟨args, hargs, hall⟩ => ?_⟩
      by_cases hin : d ∈ init
      · exact hin
      · have hnotc : init.contains d = false := by
          cases hc : init.contains d with
          | false => rfl
          | true => exact (hin (List.contains_iff_mem.mp hc)).elim
        have hany :
            ctorArgLists.any (fun a => a.all (sortInhabitedWith declaredDts init)) = true := by
          rw [List.any_eq_true]
          exact ⟨args, hargs, List.all_eq_true.mpr hall⟩
        have hdn : d ∈ newly := by
          rw [List.mem_filterMap]
          exact ⟨(d, ctorArgLists), hmem, by dsimp only; rw [hnotc, hany]; rfl⟩
        cases hn : newly with
        | nil => rw [hn] at hdn; cases hdn
        | cons _ _ => rw [hn] at hemp; cases hemp
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      exact computeInhabitedDts_step declaredDts specs fuel (init ++ newly)

theorem computeInhabitedDts_mono (declaredDts : List Nat)
    (specs : List (Nat × List (List SmtSort))) :
    ∀ {f1 f2 : Nat}, f1 ≤ f2 → ∀ d,
      d ∈ computeInhabitedDts declaredDts specs f1 [] →
      d ∈ computeInhabitedDts declaredDts specs f2 [] := by
  intro f1 f2 hle
  induction hle with
  | refl => intro _ h; exact h
  | step _ ih =>
    intro d hd
    exact (computeInhabitedDts_step declaredDts specs _ []).1 d (ih d hd)

theorem replayScopesAux_append_step (steps : Array DecodedStep) (maxDepth : Nat) :
    ∀ s i st st',
      replayScopesAux steps maxDepth s i st = some st' →
      i ≤ s →
      ∀ step, steps[s]? = some step →
      ∀ st'', stepScopeState maxDepth st' s step = some st'' →
      replayScopesAux steps maxDepth (s + 1) i st = some st'' := by
  intro s i
  induction hlen : s - i generalizing i with
  | zero =>
    intro st st' hrep hle step hstep st'' htr
    have hiEq : i = s := by omega
    subst hiEq
    unfold replayScopesAux at hrep
    simp only [Nat.lt_irrefl, ↓reduceDIte, Option.some.injEq] at hrep
    subst hrep
    conv => lhs; unfold replayScopesAux
    simp only [Nat.lt_succ_self, ↓reduceDIte, hstep, htr]
    unfold replayScopesAux
    simp only [Nat.lt_irrefl, ↓reduceDIte]
  | succ d ih =>
    intro st st' hrep hle step hstep st'' htr
    have hlt : i < s := by omega
    have hlt1 : i < s + 1 := by omega
    unfold replayScopesAux at hrep
    simp only [hlt, ↓reduceDIte] at hrep
    cases hsi : steps[i]? with
    | none => simp [hsi] at hrep
    | some si =>
      simp only [hsi] at hrep
      cases hst1 : stepScopeState maxDepth st i si with
      | none => simp [hst1] at hrep
      | some st1 =>
        simp only [hst1] at hrep
        conv => lhs; unfold replayScopesAux
        simp only [hlt1, ↓reduceDIte, hsi, hst1]
        exact ih (i + 1) (by omega) st1 st' hrep (by omega) step hstep st'' htr

theorem replayScopesTo?_zero (cert : SundanceCert) :
    replayScopesTo? cert 0 = some ([], []) := by
  unfold replayScopesTo? replayScopesAux
  simp

theorem replayScopesTo?_step_nonScope {cert : SundanceCert} {s : Nat} {step : DecodedStep}
    (hprev : replayScopesTo? cert s = some ([], []))
    (hstep : cert.steps[s]? = some step)
    (hnPush : step.hdr.opc ≠ StepOp.push.toUInt16)
    (hnPop : step.hdr.opc ≠ StepOp.pop.toUInt16) :
    replayScopesTo? cert (s + 1) = some ([], []) := by
  apply replayScopesAux_append_step cert.steps cert.hdr.maxDepth.toNat s 0 ([], []) ([], [])
    hprev (Nat.zero_le _) step hstep ([], [])
  unfold stepScopeState
  have hp1 : (step.hdr.opc == StepOp.push.toUInt16) = false := beq_false_of_ne hnPush
  have hp2 : (step.hdr.opc == StepOp.pop.toUInt16) = false := beq_false_of_ne hnPop
  simp [hp1, hp2]

theorem scopeStateInv_of_empty {cert : SundanceCert} {s : Nat}
    {factTerms scopeWs : List (BitVec 32)}
    (hrep : replayScopesTo? cert s = some ([], [])) :
    ScopeStateInv cert s factTerms scopeWs :=
  ⟨[], [], hrep, ⟨by simp, fun _ h => by simp at h⟩, fun _ hr => by cases hr⟩

theorem activeScopesAt_of_empty {cert : SundanceCert} {s : Nat}
    (hrep : replayScopesTo? cert s = some ([], [])) :
    activeScopesAt cert s = [] := by
  simp [activeScopesAt, hrep]


theorem resolveSort_append_left (sorts sortsX : Array SortRec) :
    ∀ i < sorts.size, resolveSort (sorts ++ sortsX) i = resolveSort sorts i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    unfold resolveSort
    have hget : (sorts ++ sortsX)[i]? = sorts[i]? := by
      rw [Array.getElem?_append_left hi]
    rw [hget]
    cases hs : sorts[i]? with
    | none => rfl
    | some r =>
      cases hk : r.kind with
      | bool | int | real | bv | usort | char | reglan | dt => simp [hk]
      | array =>
        simp only [hk]
        by_cases ha : r.a.toNat < i
        · simp only [ha, ↓reduceDIte]
          by_cases hb : r.b.toNat < i
          · simp only [hb, ↓reduceDIte, ih r.a.toNat ha (by omega), ih r.b.toNat hb (by omega)]
          · simp only [hb, ↓reduceDIte]
        · simp only [ha, ↓reduceDIte]
      | seq =>
        simp only [hk]
        by_cases ha : r.a.toNat < i
        · simp only [ha, ↓reduceDIte, ih r.a.toNat ha (by omega)]
        · simp only [ha, ↓reduceDIte]

theorem array_extract_append_left {α : Type} (a b : Array α) (s e : Nat)
    (hle : e ≤ a.size) :
    (a ++ b).extract s e = a.extract s e := by
  apply Array.ext
  · simp only [Array.size_extract, Array.size_append]; omega
  · intro i h1 h2
    simp only [Array.getElem_extract]
    have hlt : s + i < a.size := by simp only [Array.size_extract] at h2; omega
    exact Array.getElem_append_left hlt

theorem resolveSortList_append_left {sorts sortsX : Array SortRec} {pool poolX : Array UInt32}
    (off : Nat) :
    ∀ k, off + k ≤ pool.size →
      (∀ j < k, ∃ sid, pool[off + j]? = some sid ∧ sid.toNat < sorts.size) →
      resolveSortList (sorts ++ sortsX) (pool ++ poolX) off k =
        resolveSortList sorts pool off k
  | 0, _, _ => rfl
  | k + 1, hle, hall => by
    obtain ⟨sid, hsid, hlt⟩ := hall 0 (by omega)
    simp only [Nat.add_zero] at hsid
    have hgetP : (pool ++ poolX)[off]? = some sid := by
      rw [Array.getElem?_append_left (by omega), hsid]
    have hres : resolveSort (sorts ++ sortsX) sid.toNat = resolveSort sorts sid.toNat :=
      resolveSort_append_left sorts sortsX sid.toNat hlt
    have hrest := resolveSortList_append_left (sorts := sorts) (sortsX := sortsX)
      (pool := pool) (poolX := poolX) (off + 1) k
      (by omega) (fun j hj => by
        have := hall (j + 1) (by omega)
        rwa [show off + (j + 1) = off + 1 + j by omega] at this)
    unfold resolveSortList
    simp only [Option.bind_eq_bind, hgetP, hsid, Option.bind_some, hres, hrest]

theorem decodeSymFunSig_extendDag {prob : SundanceProb} {cert : SundanceCert} {sr : SymRec}
    (hret : sr.retSort.toNat < prob.sorts.size)
    (hpool : sr.argPoolOff.toNat + sr.arity.toNat ≤ prob.pool.size)
    (hargs : ∀ k < sr.arity.toNat, ∃ sid, prob.pool[sr.argPoolOff.toNat + k]? = some sid ∧
      sid.toNat < prob.sorts.size) :
    decodeSymFunSig (extendDag prob cert).sorts (extendDag prob cert).pool sr =
      decodeSymFunSig prob.sorts prob.pool sr := by
  unfold decodeSymFunSig extendDag
  dsimp only
  rw [resolveSort_append_left prob.sorts cert.sortsX sr.retSort.toNat hret,
    resolveSortList_append_left sr.argPoolOff.toNat sr.arity.toNat hpool hargs]

theorem sig_funs_get_extendDag_eq {prob : SundanceProb} {cert : SundanceCert}
    {symId : Nat} (hlt : symId < prob.syms.size) {sr : SymRec}
    (hsr : prob.syms[symId]? = some sr)
    (hret : sr.retSort.toNat < prob.sorts.size)
    (hpool : sr.argPoolOff.toNat + sr.arity.toNat ≤ prob.pool.size)
    (hargs : ∀ k < sr.arity.toNat, ∃ sid, prob.pool[sr.argPoolOff.toNat + k]? = some sid ∧
      sid.toNat < prob.sorts.size) :
    have h1 : symId < (probToSig prob).funs.length := by
      simp [probToSig, dagToSig, probToDag]; exact hlt
    have h2 : symId < (dagToSig (extendDag prob cert)).funs.length := by
      simp [dagToSig, extendDag]; omega
    (probToSig prob).funs.get ⟨symId, h1⟩ =
      (dagToSig (extendDag prob cert)).funs.get ⟨symId, h2⟩ := by
  intro h1 h2
  simp only [probToSig, dagToSig, probToDag, extendDag, List.get_eq_getElem, List.getElem_map]
  have hget1 : prob.syms.toList[symId]'(by simpa using hlt) = sr := by
    rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hsr
    simpa using hsr
  have hget2 : (prob.syms ++ cert.symsX.map (rebaseCertSym prob.pool.size)).toList[symId]'(by
      simp; omega) = sr := by
    rw [Array.getElem_toList, Array.getElem_append_left hlt]
    rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hsr
    exact hsr
  rw [hget1, hget2]
  exact (decodeSymFunSig_extendDag hret hpool hargs).symm

private theorem castFunVal_apply' {R : Type} {U D : Nat → Type} {f₁ f₂ : FunSig}
    (h : f₁ = f₂) (fn : FunVal R U D f₁.args f₁.ret) (args : ArgsVal R U D f₁.args) :
    FunVal.apply (castFunVal h fn) (h ▸ args) =
      (congrArg FunSig.ret h) ▸ FunVal.apply fn args := by
  cases h; rfl

theorem liftCertModel_symApply_eq {prob : SundanceProb} {cert : SundanceCert}
    (M₀ : Model (probToSig prob)) {symId : Nat}
    (h1 : symId < (probToSig prob).funs.length)
    (h2 : symId < (dagToSig (extendDag prob cert)).funs.length)
    (heq : (probToSig prob).funs.get ⟨symId, h1⟩ =
      (dagToSig (extendDag prob cert)).funs.get ⟨symId, h2⟩)
    (args : M₀.Args ((probToSig prob).funs.get ⟨symId, h1⟩).args) :
    (liftCertModel prob cert M₀).symApply ⟨symId, h2⟩ (heq ▸ args) =
      castSortVal (congrArg FunSig.ret heq) (M₀.symApply ⟨symId, h1⟩ args) := by
  unfold Model.symApply liftCertModel castSortVal
  dsimp only
  simp only [h1, ↓reduceDIte, heq]
  exact castFunVal_apply' heq (M₀.sym ⟨symId, h1⟩) args

theorem restrictCertModel_symApply_eq {prob : SundanceProb} {cert : SundanceCert}
    (M : Model (dagToSig (extendDag prob cert))) {symId : Nat}
    (h1 : symId < (probToSig prob).funs.length)
    (h2 : symId < (dagToSig (extendDag prob cert)).funs.length)
    (heq : (dagToSig (extendDag prob cert)).funs.get ⟨symId, h2⟩ =
      (probToSig prob).funs.get ⟨symId, h1⟩)
    (args : M.Args ((dagToSig (extendDag prob cert)).funs.get ⟨symId, h2⟩).args) :
    (restrictCertModel prob cert M).symApply ⟨symId, h1⟩ (heq ▸ args) =
      castSortVal (congrArg FunSig.ret heq) (M.symApply ⟨symId, h2⟩ args) := by
  unfold Model.symApply restrictCertModel castSortVal
  dsimp only
  simp only [heq, ↓reduceDIte]
  exact castFunVal_apply' heq (M.sym ⟨symId, h2⟩) args

private theorem buildArgsVal?_liftCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M₀ : Model (probToSig prob)) :
    ∀ (dom : List SmtSort) (vals : List (Option (Σ σ : SmtSort, M₀.Val σ))),
      @buildArgsVal? _ (liftCertModel prob cert M₀) dom vals = @buildArgsVal? _ M₀ dom vals
  | [], [] => rfl
  | σ :: σs, v :: vs => by
    simp only [buildArgsVal?]
    have hc : @castVal? _ (liftCertModel prob cert M₀) σ v = @castVal? _ M₀ σ v := by
      cases v <;> rfl
    rw [hc, buildArgsVal?_liftCertModel M₀ σs vs]
    rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

private theorem buildArgsVal?_restrictCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M : Model (dagToSig (extendDag prob cert))) :
    ∀ (dom : List SmtSort) (vals : List (Option (Σ σ : SmtSort, M.Val σ))),
      @buildArgsVal? _ (restrictCertModel prob cert M) dom vals = @buildArgsVal? _ M dom vals
  | [], [] => rfl
  | σ :: σs, v :: vs => by
    simp only [buildArgsVal?]
    have hc : @castVal? _ (restrictCertModel prob cert M) σ v = @castVal? _ M σ v := by
      cases v <;> rfl
    rw [hc, buildArgsVal?_restrictCertModel M σs vs]
    rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

theorem evalSymApply_liftCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M₀ : Model (probToSig prob)) {symId : Nat}
    (h1 : symId < (probToSig prob).funs.length)
    (h2 : symId < (dagToSig (extendDag prob cert)).funs.length)
    (heq : (probToSig prob).funs.get ⟨symId, h1⟩ =
      (dagToSig (extendDag prob cert)).funs.get ⟨symId, h2⟩)
    (argVals : List (Option (Σ σ : SmtSort, M₀.Val σ))) :
    evalSymApply (liftCertModel prob cert M₀) symId argVals =
      evalSymApply M₀ symId argVals := by
  unfold evalSymApply Model.symApply
  simp only [h1, h2, ↓reduceDIte]
  have hba := buildArgsVal?_liftCertModel (cert := cert) M₀
    ((dagToSig (extendDag prob cert)).funs.get ⟨symId, h2⟩).args argVals
  rw [hba]
  cases hb : @buildArgsVal? _ M₀
      ((dagToSig (extendDag prob cert)).funs.get ⟨symId, h2⟩).args argVals with
  | none =>
    have hb' : @buildArgsVal? _ M₀ ((probToSig prob).funs.get ⟨symId, h1⟩).args argVals = none := by
      rw [heq]; exact hb
    rw [hb']
    rfl
  | some a =>
    have hb' : @buildArgsVal? _ M₀ ((probToSig prob).funs.get ⟨symId, h1⟩).args argVals =
        some (heq.symm ▸ a) := by
      have hsub : ∀ (f₁ f₂ : FunSig) (h : f₁ = f₂) (b : M₀.Args f₂.args),
          @buildArgsVal? _ M₀ f₂.args argVals = some b →
          @buildArgsVal? _ M₀ f₁.args argVals = some (h.symm ▸ b) := by
        rintro f₁ _ rfl b h0; exact h0
      exact hsub _ _ heq a hb
    rw [hb']
    dsimp only
    have hgen : ∀ (f₁ f₂ : FunSig) (h : f₁ = f₂)
        (fn₁ : FunVal M₀.R M₀.U M₀.D f₁.args f₁.ret)
        (fn₂ : FunVal M₀.R M₀.U M₀.D f₂.args f₂.ret),
        (∀ b, FunVal.apply fn₂ (h ▸ b) = (congrArg FunSig.ret h) ▸ FunVal.apply fn₁ b) →
        ∀ a' : M₀.Args f₂.args,
          some (⟨f₂.ret, FunVal.apply fn₂ a'⟩ : Σ σ, (liftCertModel prob cert M₀).Val σ) =
            some (⟨f₁.ret, FunVal.apply fn₁ (h.symm ▸ a')⟩ : Σ σ, M₀.Val σ) := by
      rintro f₁ _ rfl fn₁ fn₂ hfn a'
      have hres : FunVal.apply fn₂ a' = FunVal.apply fn₁ a' := hfn a'
      exact congrArg (fun v => some (⟨f₁.ret, v⟩ : Σ σ, (liftCertModel prob cert M₀).Val σ)) hres
    exact hgen _ _ heq (M₀.sym ⟨symId, h1⟩) ((liftCertModel prob cert M₀).sym ⟨symId, h2⟩)
      (fun b => by
        have h := liftCertModel_symApply_eq M₀ h1 h2 heq b
        simp only [Model.symApply, castSortVal] at h
        exact h) a

theorem evalSymApply_restrictCertModel {prob : SundanceProb} {cert : SundanceCert}
    (M : Model (dagToSig (extendDag prob cert))) {symId : Nat}
    (h1 : symId < (probToSig prob).funs.length)
    (h2 : symId < (dagToSig (extendDag prob cert)).funs.length)
    (heq : (dagToSig (extendDag prob cert)).funs.get ⟨symId, h2⟩ =
      (probToSig prob).funs.get ⟨symId, h1⟩)
    (argVals : List (Option (Σ σ : SmtSort, M.Val σ))) :
    evalSymApply (restrictCertModel prob cert M) symId argVals =
      evalSymApply M symId argVals := by
  unfold evalSymApply Model.symApply
  simp only [h1, h2, ↓reduceDIte]
  have hba := buildArgsVal?_restrictCertModel (cert := cert) M
    ((probToSig prob).funs.get ⟨symId, h1⟩).args argVals
  rw [hba]
  cases hb : @buildArgsVal? _ M ((probToSig prob).funs.get ⟨symId, h1⟩).args argVals with
  | none =>
    have hb' : @buildArgsVal? _ M
        ((dagToSig (extendDag prob cert)).funs.get ⟨symId, h2⟩).args argVals = none := by
      rw [heq]; exact hb
    rw [hb']
    rfl
  | some a =>
    have hb' : @buildArgsVal? _ M
        ((dagToSig (extendDag prob cert)).funs.get ⟨symId, h2⟩).args argVals =
        some (heq.symm ▸ a) := by
      have hsub : ∀ (f₁ f₂ : FunSig) (h : f₁ = f₂) (b : M.Args f₂.args),
          @buildArgsVal? _ M f₂.args argVals = some b →
          @buildArgsVal? _ M f₁.args argVals = some (h.symm ▸ b) := by
        rintro f₁ _ rfl b h0; exact h0
      exact hsub _ _ heq a hb
    rw [hb']
    dsimp only
    have hgen : ∀ (f₁ f₂ : FunSig) (h : f₁ = f₂)
        (fn₁ : FunVal M.R M.U M.D f₁.args f₁.ret)
        (fn₂ : FunVal M.R M.U M.D f₂.args f₂.ret),
        (∀ b, FunVal.apply fn₂ (h ▸ b) = (congrArg FunSig.ret h) ▸ FunVal.apply fn₁ b) →
        ∀ a' : M.Args f₂.args,
          some (⟨f₂.ret, FunVal.apply fn₂ a'⟩ : Σ σ, (restrictCertModel prob cert M).Val σ) =
            some (⟨f₁.ret, FunVal.apply fn₁ (h.symm ▸ a')⟩ : Σ σ, M.Val σ) := by
      rintro f₁ _ rfl fn₁ fn₂ hfn a'
      have hres : FunVal.apply fn₂ a' = FunVal.apply fn₁ a' := hfn a'
      exact congrArg (fun v => some (⟨f₁.ret, v⟩ : Σ σ, (restrictCertModel prob cert M).Val σ)) hres
    exact hgen _ _ heq (M.sym ⟨symId, h2⟩) ((restrictCertModel prob cert M).sym ⟨symId, h1⟩)
      (fun b => by
        have h := restrictCertModel_symApply_eq M h1 h2 heq b
        simp only [Model.symApply, castSortVal] at h
        exact h) a

private theorem castSortVal_sameCarriers {R : Type} {rf : RealField R} {U D : Nat → Type}
    {uNe : ∀ i, Nonempty (U i)} {dNe : ∀ i, Nonempty (D i)}
    {dz mz : Int → Int} {dr : R → R} {sig₁ sig₂ : Sig}
    {sym₁ : (i : Fin sig₁.funs.length) → FunVal R U D (sig₁.funs.get i).args (sig₁.funs.get i).ret}
    {sym₂ : (i : Fin sig₂.funs.length) → FunVal R U D (sig₂.funs.get i).args (sig₂.funs.get i).ret}
    {σ₁ σ₂ : SmtSort} (h : σ₁ = σ₂) (x : Value R U D σ₁) :
    castSortVal (M := (⟨R, rf, U, uNe, D, dNe, sym₁, dz, mz, dr⟩ : Model sig₁)) h x =
      castSortVal (M := (⟨R, rf, U, uNe, D, dNe, sym₂, dz, mz, dr⟩ : Model sig₂)) h x := by
  cases h; rfl

theorem isCtorVal_iff_of_sameCarriers {R : Type} {rf : RealField R} {U D : Nat → Type}
    {uNe : ∀ i, Nonempty (U i)} {dNe : ∀ i, Nonempty (D i)}
    {dz mz : Int → Int} {dr : R → R} {sig₁ sig₂ : Sig}
    {sym₁ : (i : Fin sig₁.funs.length) → FunVal R U D (sig₁.funs.get i).args (sig₁.funs.get i).ret}
    {sym₂ : (i : Fin sig₂.funs.length) → FunVal R U D (sig₂.funs.get i).args (sig₂.funs.get i).ret}
    {dtId ctorSym : Nat}
    (h1 : ctorSym < sig₁.funs.length) (h2 : ctorSym < sig₂.funs.length)
    (heq : sig₁.funs.get ⟨ctorSym, h1⟩ = sig₂.funs.get ⟨ctorSym, h2⟩)
    (happly : ∀ a : ArgsVal R U D (sig₁.funs.get ⟨ctorSym, h1⟩).args,
      FunVal.apply (sym₂ ⟨ctorSym, h2⟩) (heq ▸ a) =
        (congrArg FunSig.ret heq) ▸ FunVal.apply (sym₁ ⟨ctorSym, h1⟩) a)
    (x : D dtId) :
    isCtorVal (⟨R, rf, U, uNe, D, dNe, sym₁, dz, mz, dr⟩ : Model sig₁) dtId ctorSym x ↔
      isCtorVal (⟨R, rf, U, uNe, D, dNe, sym₂, dz, mz, dr⟩ : Model sig₂) dtId ctorSym x := by
  let M₁ : Model sig₁ := ⟨R, rf, U, uNe, D, dNe, sym₁, dz, mz, dr⟩
  let M₂ : Model sig₂ := ⟨R, rf, U, uNe, D, dNe, sym₂, dz, mz, dr⟩
  dsimp only [isCtorVal, Model.symApply]
  have hgen : ∀ (f₁ f₂ : FunSig) (h : f₁ = f₂)
      (fn₁ : FunVal R U D f₁.args f₁.ret) (fn₂ : FunVal R U D f₂.args f₂.ret),
      (∀ a, FunVal.apply fn₂ (h ▸ a) = (congrArg FunSig.ret h) ▸ FunVal.apply fn₁ a) →
      ((∃ (hret : f₁.ret = .dt dtId) (args : ArgsVal R U D f₁.args),
          castSortVal (M := M₁) hret (FunVal.apply fn₁ args) = x) ↔
       (∃ (hret : f₂.ret = .dt dtId) (args : ArgsVal R U D f₂.args),
          castSortVal (M := M₂) hret (FunVal.apply fn₂ args) = x)) := by
    rintro f₁ _ rfl fn₁ fn₂ hfn
    constructor
    · rintro ⟨hret, args, hx⟩
      refine ⟨hret, args, ?_⟩
      rw [← castSortVal_sameCarriers (sym₁ := sym₁) (sym₂ := sym₂)]
      simpa [hfn args] using hx
    · rintro ⟨hret, args, hx⟩
      refine ⟨hret, args, ?_⟩
      rw [castSortVal_sameCarriers (sym₁ := sym₁) (sym₂ := sym₂)]
      simpa [hfn args] using hx
  have hiff := hgen _ _ heq (sym₁ ⟨ctorSym, h1⟩) (sym₂ ⟨ctorSym, h2⟩) happly
  constructor
  · rintro ⟨_, hret, args, hx⟩; obtain ⟨hret2, args2, hx2⟩ := hiff.mp ⟨hret, args, hx⟩
    exact ⟨h2, hret2, args2, hx2⟩
  · rintro ⟨_, hret, args, hx⟩; obtain ⟨hret1, args1, hx1⟩ := hiff.mpr ⟨hret, args, hx⟩
    exact ⟨h1, hret1, args1, hx1⟩

private theorem dtModelAxioms_of_sameCarriers {R : Type} {rf : RealField R} {U D : Nat → Type}
    {uNe : ∀ i, Nonempty (U i)} {dNe : ∀ i, Nonempty (D i)}
    {dz mz : Int → Int} {dr : R → R} {sig₁ sig₂ : Sig} {dts : List DtDecl}
    {sym₁ : (i : Fin sig₁.funs.length) → FunVal R U D (sig₁.funs.get i).args (sig₁.funs.get i).ret}
    {sym₂ : (i : Fin sig₂.funs.length) → FunVal R U D (sig₂.funs.get i).args (sig₂.funs.get i).ret}
    (hctors : ∀ d ∈ dts, ∀ c ∈ d.ctors,
      ∃ (h1 : c.ctorSym < sig₁.funs.length) (h2 : c.ctorSym < sig₂.funs.length)
        (heq : sig₁.funs.get ⟨c.ctorSym, h1⟩ = sig₂.funs.get ⟨c.ctorSym, h2⟩),
        ∀ a : ArgsVal R U D (sig₁.funs.get ⟨c.ctorSym, h1⟩).args,
          FunVal.apply (sym₂ ⟨c.ctorSym, h2⟩) (heq ▸ a) =
            (congrArg FunSig.ret heq) ▸ FunVal.apply (sym₁ ⟨c.ctorSym, h1⟩) a)
    (hsels : ∀ d ∈ dts, ∀ c ∈ d.ctors, ∀ s ∈ c.selSyms,
      ∃ (h1 : s < sig₁.funs.length) (h2 : s < sig₂.funs.length)
        (heq : sig₁.funs.get ⟨s, h1⟩ = sig₂.funs.get ⟨s, h2⟩),
        ∀ a : ArgsVal R U D (sig₁.funs.get ⟨s, h1⟩).args,
          FunVal.apply (sym₂ ⟨s, h2⟩) (heq ▸ a) =
            (congrArg FunSig.ret heq) ▸ FunVal.apply (sym₁ ⟨s, h1⟩) a)
    (hax : DtModelAxioms sig₁ dts ⟨R, rf, U, uNe, D, dNe, sym₁, dz, mz, dr⟩) :
    DtModelAxioms sig₂ dts ⟨R, rf, U, uNe, D, dNe, sym₂, dz, mz, dr⟩ := by
  let M₁ : Model sig₁ := ⟨R, rf, U, uNe, D, dNe, sym₁, dz, mz, dr⟩
  let M₂ : Model sig₂ := ⟨R, rf, U, uNe, D, dNe, sym₂, dz, mz, dr⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd x
    obtain ⟨c, hc, his⟩ := hax.exhaustive d hd x
    obtain ⟨h1, h2, heq, happly⟩ := hctors d hd c hc
    exact ⟨c, hc, (isCtorVal_iff_of_sameCarriers h1 h2 heq happly x).mp his⟩
  · intro d hd c hc h2 hret a₁ a₂ hEq
    obtain ⟨h1, _, heq, happly⟩ := hctors d hd c hc
    have hgen : ∀ (f₁ f₂ : FunSig) (h : f₁ = f₂)
        (fn₁ : FunVal R U D f₁.args f₁.ret) (fn₂ : FunVal R U D f₂.args f₂.ret),
        (∀ a, FunVal.apply fn₂ (h ▸ a) = (congrArg FunSig.ret h) ▸ FunVal.apply fn₁ a) →
        (∀ (hr : f₁.ret = .dt d.dtId) (b₁ b₂ : ArgsVal R U D f₁.args),
          castSortVal (M := M₁) hr (FunVal.apply fn₁ b₁) =
            castSortVal (M := M₁) hr (FunVal.apply fn₁ b₂) → b₁ = b₂) →
        ∀ (hr : f₂.ret = .dt d.dtId) (b₁ b₂ : ArgsVal R U D f₂.args),
          castSortVal (M := M₂) hr (FunVal.apply fn₂ b₁) =
            castSortVal (M := M₂) hr (FunVal.apply fn₂ b₂) → b₁ = b₂ := by
      rintro f₁ _ rfl fn₁ fn₂ hfn hinj hr b₁ b₂ hE
      apply hinj hr b₁ b₂
      rw [castSortVal_sameCarriers (sym₁ := sym₁) (sym₂ := sym₂),
          castSortVal_sameCarriers (sym₁ := sym₁) (sym₂ := sym₂)]
      simpa [hfn b₁, hfn b₂] using hE
    exact hgen _ _ heq (sym₁ ⟨c.ctorSym, h1⟩) (sym₂ ⟨c.ctorSym, h2⟩) happly
      (fun hr b₁ b₂ hE => hax.injective d hd c hc h1 hr b₁ b₂ hE) hret a₁ a₂ hEq
  · intro d hd c₁ hc₁ c₂ hc₂ hne h2₁ hr₁ a₁ h2₂ hr₂ a₂ hEq
    obtain ⟨h1₁, _, heq₁, hap₁⟩ := hctors d hd c₁ hc₁
    obtain ⟨h1₂, _, heq₂, hap₂⟩ := hctors d hd c₂ hc₂
    have hgen : ∀ (f₁ g₁ f₂ g₂ : FunSig) (h₁ : f₁ = g₁) (h₂ : f₂ = g₂)
        (fn₁ : FunVal R U D f₁.args f₁.ret) (gn₁ : FunVal R U D g₁.args g₁.ret)
        (fn₂ : FunVal R U D f₂.args f₂.ret) (gn₂ : FunVal R U D g₂.args g₂.ret),
        (∀ a, FunVal.apply gn₁ (h₁ ▸ a) = (congrArg FunSig.ret h₁) ▸ FunVal.apply fn₁ a) →
        (∀ a, FunVal.apply gn₂ (h₂ ▸ a) = (congrArg FunSig.ret h₂) ▸ FunVal.apply fn₂ a) →
        (∀ (r1 : f₁.ret = .dt d.dtId) (b1 : ArgsVal R U D f₁.args)
           (r2 : f₂.ret = .dt d.dtId) (b2 : ArgsVal R U D f₂.args),
          castSortVal (M := M₁) r1 (FunVal.apply fn₁ b1) ≠
            castSortVal (M := M₁) r2 (FunVal.apply fn₂ b2)) →
        ∀ (r1 : g₁.ret = .dt d.dtId) (b1 : ArgsVal R U D g₁.args)
          (r2 : g₂.ret = .dt d.dtId) (b2 : ArgsVal R U D g₂.args),
          castSortVal (M := M₂) r1 (FunVal.apply gn₁ b1) ≠
            castSortVal (M := M₂) r2 (FunVal.apply gn₂ b2) := by
      rintro f₁ _ f₂ _ rfl rfl fn₁ gn₁ fn₂ gn₂ hf1 hf2 hdisj r1 b1 r2 b2 hE
      apply hdisj r1 b1 r2 b2
      rw [castSortVal_sameCarriers (sym₁ := sym₁) (sym₂ := sym₂),
          castSortVal_sameCarriers (sym₁ := sym₁) (sym₂ := sym₂)]
      simpa [hf1 b1, hf2 b2] using hE
    exact hgen _ _ _ _ heq₁ heq₂ (sym₁ ⟨c₁.ctorSym, h1₁⟩) (sym₂ ⟨c₁.ctorSym, h2₁⟩)
      (sym₁ ⟨c₂.ctorSym, h1₂⟩) (sym₂ ⟨c₂.ctorSym, h2₂⟩) hap₁ hap₂
      (fun r1 b1 r2 b2 => hax.disjoint d hd c₁ hc₁ c₂ hc₂ hne h1₁ r1 b1 h1₂ r2 b2)
      hr₁ a₁ hr₂ a₂ hEq
  · intro d hd c hc h2 hret j selSym hselMem h2s hdom hcod args
    obtain ⟨h1c, _, heqc, hapc⟩ := hctors d hd c hc
    obtain ⟨h1s, _, heqs, haps⟩ := hsels d hd c hc selSym (List.mem_of_getElem? hselMem)
    have hgen : ∀ (fc gc fs gs : FunSig) (hcE : fc = gc) (hsE : fs = gs)
        (fnc : FunVal R U D fc.args fc.ret) (gnc : FunVal R U D gc.args gc.ret)
        (fns : FunVal R U D fs.args fs.ret) (gns : FunVal R U D gs.args gs.ret),
        (∀ a, FunVal.apply gnc (hcE ▸ a) = (congrArg FunSig.ret hcE) ▸ FunVal.apply fnc a) →
        (∀ a, FunVal.apply gns (hsE ▸ a) = (congrArg FunSig.ret hsE) ▸ FunVal.apply fns a) →
        (∀ (hr : fc.ret = .dt d.dtId) (jj : Fin fc.args.length),
          c.selSyms[jj.val]? = some selSym →
          ∀ (hd' : fs.args = [.dt d.dtId]) (hcd' : fs.ret = fc.args.get jj)
            (as : ArgsVal R U D fc.args),
            castSortVal (M := M₁) hcd' (FunVal.apply fns
              (hd' ▸ ArgsVal.cons (castSortVal (M := M₁) hr (FunVal.apply fnc as)) ArgsVal.nil)) =
              argsValGet as jj) →
        ∀ (hr : gc.ret = .dt d.dtId) (jj : Fin gc.args.length),
          c.selSyms[jj.val]? = some selSym →
          ∀ (hd' : gs.args = [.dt d.dtId]) (hcd' : gs.ret = gc.args.get jj)
            (as : ArgsVal R U D gc.args),
            castSortVal (M := M₂) hcd' (FunVal.apply gns
              (hd' ▸ ArgsVal.cons (castSortVal (M := M₂) hr (FunVal.apply gnc as)) ArgsVal.nil)) =
              argsValGet as jj := by
      rintro fc _ fs _ rfl rfl fnc gnc fns gns hfc hfs hsel hr jj hm hd' hcd' as
      rw [← castSortVal_sameCarriers (sym₁ := sym₁) (sym₂ := sym₂),
          ← castSortVal_sameCarriers (sym₁ := sym₁) (sym₂ := sym₂)]
      simpa [hfc as, hfs] using hsel hr jj hm hd' hcd' as
    exact hgen _ _ _ _ heqc heqs (sym₁ ⟨c.ctorSym, h1c⟩) (sym₂ ⟨c.ctorSym, h2⟩)
      (sym₁ ⟨selSym, h1s⟩) (sym₂ ⟨selSym, h2s⟩) hapc haps
      (fun hr jj hm hd' hcd' as => hax.selector d hd c hc h1c hr jj selSym hm h1s hd' hcd' as)
      hret j hselMem hdom hcod args
  · obtain ⟨rank, hrank⟩ := hax.acyclic
    refine ⟨rank, fun sub par hsub => hrank sub par ?_⟩
    rcases hsub with ⟨d, hd, hdt, c, hc, h2, hret, args, j, harg, hpar, hsubEq⟩
    obtain ⟨h1, _, heq, hap⟩ := hctors d hd c hc
    have hgen : ∀ (f₁ f₂ : FunSig) (h : f₁ = f₂)
        (fn₁ : FunVal R U D f₁.args f₁.ret) (fn₂ : FunVal R U D f₂.args f₂.ret),
        (∀ a, FunVal.apply fn₂ (h ▸ a) = (congrArg FunSig.ret h) ▸ FunVal.apply fn₁ a) →
        ∀ (hr : f₂.ret = .dt par.1) (as : ArgsVal R U D f₂.args) (jj : Fin f₂.args.length)
          (ha : f₂.args.get jj = .dt sub.1),
          castSortVal (M := M₂) hr (FunVal.apply fn₂ as) = par.2 →
          castSortVal (M := M₂) ha (argsValGet as jj) = sub.2 →
          ∃ (hr1 : f₁.ret = .dt par.1) (as1 : ArgsVal R U D f₁.args) (jj1 : Fin f₁.args.length)
            (ha1 : f₁.args.get jj1 = .dt sub.1),
            castSortVal (M := M₁) hr1 (FunVal.apply fn₁ as1) = par.2 ∧
            castSortVal (M := M₁) ha1 (argsValGet as1 jj1) = sub.2 := by
      rintro f₁ _ rfl fn₁ fn₂ hfn hr as jj ha hp hs
      refine ⟨hr, as, jj, ha, ?_, ?_⟩
      · rw [castSortVal_sameCarriers (sym₁ := sym₁) (sym₂ := sym₂)]; simpa [hfn as] using hp
      · rw [castSortVal_sameCarriers (sym₁ := sym₁) (sym₂ := sym₂)]; exact hs
    obtain ⟨hr1, as1, jj1, ha1, hp1, hs1⟩ :=
      hgen _ _ heq (sym₁ ⟨c.ctorSym, h1⟩) (sym₂ ⟨c.ctorSym, h2⟩) hap hret args j harg hpar hsubEq
    exact ⟨d, hd, hdt, c, hc, h1, hr1, as1, jj1, ha1, hp1, hs1⟩

private theorem resolveSort_lt_of_some {sorts : Array SortRec} {sid : Nat} {σ : SmtSort}
    (h : resolveSort sorts sid = some σ) : sid < sorts.size := by
  unfold resolveSort at h
  cases hs : sorts[sid]? with
  | none => rw [hs] at h; cases h
  | some _ =>
    cases Nat.lt_or_ge sid sorts.size with
    | inl hlt => exact hlt
    | inr hge => rw [Array.getElem?_eq_none hge] at hs; cases hs

private theorem resolveSortList_elem_bounds {sorts : Array SortRec} {pool : Array UInt32}
    (off : Nat) :
    ∀ k ss, resolveSortList sorts pool off k = some ss →
      ∀ j < k, ∃ sid, pool[off + j]? = some sid ∧ sid.toNat < sorts.size
  | 0, _, _, _, hj => by omega
  | k + 1, ss, h, j, hj => by
    unfold resolveSortList at h
    simp only [Option.bind_eq_bind] at h
    cases hp : pool[off]? with
    | none => rw [hp] at h; cases h
    | some sid =>
      simp only [hp, Option.bind_some] at h
      cases hs : resolveSort sorts sid.toNat with
      | none => rw [hs] at h; cases h
      | some s =>
        simp only [hs, Option.bind_some] at h
        cases hr : resolveSortList sorts pool (off + 1) k with
        | none => rw [hr] at h; cases h
        | some rest =>
          cases j with
          | zero => exact ⟨sid, by simpa using hp, resolveSort_lt_of_some hs⟩
          | succ j' =>
            obtain ⟨sid', h1, h2⟩ := resolveSortList_elem_bounds (off + 1) k rest hr j' (by omega)
            exact ⟨sid', by rwa [show off + 1 + j' = off + (j' + 1) by omega] at h1, h2⟩

private theorem dtDeclsWf_sym_bounds {prob : SundanceProb} (hdt : DtDeclsWf prob) :
    ∀ d ∈ probToDtDecls prob, ∀ c ∈ d.ctors,
      (∃ sr, prob.syms[c.ctorSym]? = some sr ∧
        sr.retSort.toNat < prob.sorts.size ∧
        sr.argPoolOff.toNat + sr.arity.toNat ≤ prob.pool.size ∧
        ∀ k < sr.arity.toNat, ∃ sid, prob.pool[sr.argPoolOff.toNat + k]? = some sid ∧
          sid.toNat < prob.sorts.size) ∧
      (∀ s ∈ c.selSyms, ∃ sr, prob.syms[s]? = some sr ∧
        sr.retSort.toNat < prob.sorts.size ∧
        sr.argPoolOff.toNat + sr.arity.toNat ≤ prob.pool.size ∧
        ∀ k < sr.arity.toNat, ∃ sid, prob.pool[sr.argPoolOff.toNat + k]? = some sid ∧
          sid.toNat < prob.sorts.size) := by
  have hwf : checkDtDeclsWf prob = true := hdt
  unfold DtDeclsWf checkDtDeclsWf at hdt
  cases hex : extractValidatedDts? prob prob.dts.toList with
  | none => rw [hex] at hdt; cases hdt
  | some specs =>
    intro d hd c hc
    unfold probToDtDecls at hd
    simp only [hwf, ↓reduceIte] at hd
    unfold probToDtDeclsRaw at hd
    rw [List.mem_filterMap] at hd
    obtain ⟨dw, hdwMem, hdwEq⟩ := hd
    cases hrs : resolveSort prob.sorts dw.sortId.toNat with
    | none => rw [hrs] at hdwEq; cases hdwEq
    | some σ =>
      cases σ with
      | dt dtId =>
        simp only [hrs, Option.some.injEq] at hdwEq
        subst hdwEq
        simp only [List.mem_map] at hc
        obtain ⟨cw, hcwMem, rfl⟩ := hc
        have hvalidDw : ∀ dws specs', extractValidatedDts? prob dws = some specs' →
            ∀ dw' ∈ dws, ∃ dtId', resolveSort prob.sorts dw'.sortId.toNat = some (.dt dtId') ∧
              ∀ cw' ∈ dw'.ctors.toList, ∃ argSorts,
                validateDtCtorSorts? prob dw'.sortId dtId' cw' = some argSorts := by
          intro dws
          induction dws with
          | nil => intro _ _ _ h; cases h
          | cons dw0 rest ih =>
            intro specs' h0 dw' hmem
            unfold extractValidatedDts? at h0
            split at h0
            · cases h0
            · cases hres0 : resolveSort prob.sorts dw0.sortId.toNat with
              | none => rw [hres0] at h0; cases h0
              | some σ0 =>
                cases σ0 with
                | dt dtId0 =>
                  simp only [hres0, Option.bind_eq_bind] at h0
                  cases hmap : dw0.ctors.toList.mapM
                      (validateDtCtorSorts? prob dw0.sortId dtId0) with
                  | none => rw [hmap] at h0; cases h0
                  | some cal =>
                    simp only [hmap, Option.bind_some] at h0
                    cases htl : extractValidatedDts? prob rest with
                    | none => rw [htl] at h0; cases h0
                    | some tl =>
                      rcases List.mem_cons.mp hmem with rfl | hmem'
                      · refine ⟨dtId0, hres0, fun cw' hcw' => ?_⟩
                        have hmapAll : ∀ (l : List DtCtorWire) ys,
                            l.mapM (validateDtCtorSorts? prob dw'.sortId dtId0) = some ys →
                            ∀ x ∈ l,
                              ∃ a, validateDtCtorSorts? prob dw'.sortId dtId0 x = some a := by
                          intro l
                          induction l with
                          | nil => intro _ _ _ hx; cases hx
                          | cons a as iha =>
                            intro ys hma x hx
                            simp only [List.mapM_cons, Option.bind_eq_bind] at hma
                            cases h1 : validateDtCtorSorts? prob dw'.sortId dtId0 a with
                            | none => rw [h1] at hma; cases hma
                            | some v =>
                              simp only [h1, Option.bind_some] at hma
                              cases h2 : as.mapM (validateDtCtorSorts? prob dw'.sortId dtId0) with
                              | none => rw [h2] at hma; cases hma
                              | some vs =>
                                rcases List.mem_cons.mp hx with rfl | hx'
                                · exact ⟨v, h1⟩
                                · exact iha vs h2 x hx'
                        exact hmapAll _ _ hmap cw' hcw'
                      · exact ih tl htl dw' hmem'
                | _ => simp [hres0] at h0
        obtain ⟨dtId', hrs', hctorsValid⟩ := hvalidDw _ _ hex dw hdwMem
        obtain ⟨argSorts, hvalCw⟩ := hctorsValid cw hcwMem
        unfold validateDtCtorSorts? at hvalCw
        simp only [Option.bind_eq_bind] at hvalCw
        cases hsr : prob.syms[cw.ctorSym.toNat]? with
        | none => rw [hsr] at hvalCw; cases hvalCw
        | some sr =>
          simp only [hsr, Option.bind_some] at hvalCw
          split at hvalCw
          · cases hvalCw
          · rename_i hcond
            simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or,
              Nat.not_lt] at hcond
            rcases hcond with ⟨⟨⟨_, hretNe⟩, _⟩, hpoolLe⟩
            have hretEq : sr.retSort = dw.sortId := Classical.byContradiction hretNe
            cases hrsl : resolveSortList prob.sorts prob.pool
                sr.argPoolOff.toNat sr.arity.toNat with
            | none => rw [hrsl] at hvalCw; cases hvalCw
            | some asorts =>
              simp only [hrsl, Option.bind_some] at hvalCw
              split at hvalCw
              · rename_i hchkSels
                constructor
                · refine ⟨sr, rfl, ?_, hpoolLe, resolveSortList_elem_bounds _ _ _ hrsl⟩
                  rw [hretEq]; exact resolveSort_lt_of_some hrs
                · intro s hsMem
                  simp only [List.mem_map] at hsMem
                  obtain ⟨selId, hselMem, rfl⟩ := hsMem
                  have hselAll : ∀ j sids as',
                      validateDtCtorSorts?.checkSels prob dtId' j sids as' = true →
                      ∀ sel ∈ sids, ∃ selSr, prob.syms[sel.toNat]? = some selSr ∧
                        selSr.retSort.toNat < prob.sorts.size ∧
                        selSr.argPoolOff.toNat + selSr.arity.toNat ≤ prob.pool.size ∧
                        ∀ k < selSr.arity.toNat, ∃ sid,
                          prob.pool[selSr.argPoolOff.toNat + k]? = some sid ∧
                          sid.toNat < prob.sorts.size := by
                    intro j sids
                    induction sids generalizing j with
                    | nil => intro _ _ _ h; cases h
                    | cons s0 srest ihs =>
                      intro as' hch sel hsm
                      cases as' with
                      | nil => unfold validateDtCtorSorts?.checkSels at hch; cases hch
                      | cons a0 arest =>
                        unfold validateDtCtorSorts?.checkSels at hch
                        cases hss : prob.syms[s0.toNat]? with
                        | none => rw [hss] at hch; cases hch
                        | some selSr =>
                          rw [hss] at hch
                          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hch
                          rcases hch with ⟨⟨⟨⟨⟨_, har1⟩, hpl1⟩, hrsl1⟩, hret1⟩, hrest⟩
                          rcases List.mem_cons.mp hsm with rfl | hsm'
                          · refine ⟨selSr, hss, resolveSort_lt_of_some hret1,
                              by rw [har1]; exact hpl1, ?_⟩
                            rw [har1]
                            exact resolveSortList_elem_bounds _ 1 _ hrsl1
                          · exact ihs (j + 1) arest hrest sel hsm'
                  exact hselAll 0 cw.selSyms.toList asorts hchkSels selId hselMem
              · cases hvalCw
      | _ => simp [hrs] at hdwEq

theorem liftCertModel_dtModelAxioms {prob : SundanceProb} {cert : SundanceCert}
    (hdt : DtDeclsWf prob) (M₀ : Model (probToSig prob))
    (hax : DtModelAxioms (probToSig prob) (probToDtDecls prob) M₀) :
    DtModelAxioms (dagToSig (extendDag prob cert)) (probToDtDecls prob)
      (liftCertModel prob cert M₀) := by
  have hb := dtDeclsWf_sym_bounds hdt
  cases M₀ with
  | mk R rf U uNe D dNe sym dz mz dr =>
    refine dtModelAxioms_of_sameCarriers ?_ ?_ hax
    · intro d hd c hc
      obtain ⟨sr, hsr, hret, hpool, hargs⟩ := (hb d hd c hc).1
      have hlt : c.ctorSym < prob.syms.size := by
        cases Nat.lt_or_ge c.ctorSym prob.syms.size with
        | inl h => exact h
        | inr h => rw [Array.getElem?_eq_none h] at hsr; cases hsr
      have h1 : c.ctorSym < (probToSig prob).funs.length := by
        simp [probToSig, dagToSig, probToDag]; exact hlt
      have h2 : c.ctorSym < (dagToSig (extendDag prob cert)).funs.length := by
        simp [dagToSig, extendDag]; omega
      have heq := sig_funs_get_extendDag_eq (cert := cert) hlt hsr hret hpool hargs
      exact ⟨h1, h2, heq, fun a =>
        liftCertModel_symApply_eq ⟨R, rf, U, uNe, D, dNe, sym, dz, mz, dr⟩ h1 h2 heq a⟩
    · intro d hd c hc s hs
      obtain ⟨sr, hsr, hret, hpool, hargs⟩ := (hb d hd c hc).2 s hs
      have hlt : s < prob.syms.size := by
        cases Nat.lt_or_ge s prob.syms.size with
        | inl h => exact h
        | inr h => rw [Array.getElem?_eq_none h] at hsr; cases hsr
      have h1 : s < (probToSig prob).funs.length := by
        simp [probToSig, dagToSig, probToDag]; exact hlt
      have h2 : s < (dagToSig (extendDag prob cert)).funs.length := by
        simp [dagToSig, extendDag]; omega
      have heq := sig_funs_get_extendDag_eq (cert := cert) hlt hsr hret hpool hargs
      exact ⟨h1, h2, heq, fun a =>
        liftCertModel_symApply_eq ⟨R, rf, U, uNe, D, dNe, sym, dz, mz, dr⟩ h1 h2 heq a⟩

theorem restrictCertModel_dtModelAxioms {prob : SundanceProb} {cert : SundanceCert}
    (hdt : DtDeclsWf prob) (M : Model (dagToSig (extendDag prob cert)))
    (hax : DtModelAxioms (dagToSig (extendDag prob cert)) (probToDtDecls prob) M) :
    DtModelAxioms (probToSig prob) (probToDtDecls prob)
      (restrictCertModel prob cert M) := by
  have hb := dtDeclsWf_sym_bounds hdt
  cases M with
  | mk R rf U uNe D dNe sym dz mz dr =>
    refine dtModelAxioms_of_sameCarriers ?_ ?_ hax
    · intro d hd c hc
      obtain ⟨sr, hsr, hret, hpool, hargs⟩ := (hb d hd c hc).1
      have hlt : c.ctorSym < prob.syms.size := by
        cases Nat.lt_or_ge c.ctorSym prob.syms.size with
        | inl h => exact h
        | inr h => rw [Array.getElem?_eq_none h] at hsr; cases hsr
      have h1 : c.ctorSym < (probToSig prob).funs.length := by
        simp [probToSig, dagToSig, probToDag]; exact hlt
      have h2 : c.ctorSym < (dagToSig (extendDag prob cert)).funs.length := by
        simp [dagToSig, extendDag]; omega
      have heq := (sig_funs_get_extendDag_eq (cert := cert) hlt hsr hret hpool hargs).symm
      exact ⟨h2, h1, heq, fun a =>
        restrictCertModel_symApply_eq ⟨R, rf, U, uNe, D, dNe, sym, dz, mz, dr⟩ h1 h2 heq a⟩
    · intro d hd c hc s hs
      obtain ⟨sr, hsr, hret, hpool, hargs⟩ := (hb d hd c hc).2 s hs
      have hlt : s < prob.syms.size := by
        cases Nat.lt_or_ge s prob.syms.size with
        | inl h => exact h
        | inr h => rw [Array.getElem?_eq_none h] at hsr; cases hsr
      have h1 : s < (probToSig prob).funs.length := by
        simp [probToSig, dagToSig, probToDag]; exact hlt
      have h2 : s < (dagToSig (extendDag prob cert)).funs.length := by
        simp [dagToSig, extendDag]; omega
      have heq := (sig_funs_get_extendDag_eq (cert := cert) hlt hsr hret hpool hargs).symm
      exact ⟨h2, h1, heq, fun a =>
        restrictCertModel_symApply_eq ⟨R, rf, U, uNe, D, dNe, sym, dz, mz, dr⟩ h1 h2 heq a⟩


end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
