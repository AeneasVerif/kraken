/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Seq.Aiger19Arisca
import LeanQbe.T.Examples.Cec.Seq.AigGrind

/-!
# Canonical Binary AIGER 1.0/1.9 & `RMAP1` Encoders + Round-Trips (`Cec.Seq.AigerEncode`)

Re-exports the canonical ASCII decimal, 7-bit LEB128 varint, and binary AIGER encoders + round-trips
(`encodeDec`, `encodeVarint`, `encodeAigerSeq`, `parseAigerSeq_encodeAigerSeq`,
`parseAiger19_encodeAigerSeq`) from `CircuitLib.Aiger19`, and provides:
- `arisca_parseAig_encodeAigerSeq`: combinational `Arisca.parseAig` round-trip on `encodeAigerSeq`.
- `encodeRMapFull` & `parseRMap_encodeRMapFull`: canonical `RMAP1` binary encoder and exact
  `parseRMap` round-trip on every well-formed `RMap`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Cec.Seq.AigGrind

export LeanQbe.T.Examples.CircuitLib.Aiger19
  (toDigitsRev valOfDigits encodeDec encodeVarintAux encodeVarint
   encodeLatchesGo encodeLitLines encodeAndsAux encodeAigerHdr encodeAigerSeq
   parseAigerSeq_encodeAigerSeq parseAiger19_encodeAigerSeq)

/-- ARiSCA binary AIGER parser round-trip on `encodeAigerSeq g` when `g.L = 0`
(directly powering `T2a` `arisca_check_bytes` miter certification). -/
public theorem arisca_parseAig_encodeAigerSeq {g : AigerSeq} (hwf : g.Wf) (hL : g.L = 0)
    (hO : g.O < 2 ^ 32) :
    Arisca.parseAig ((encodeAigerSeq g).map UInt8.toNat) = some g.toArisca :=
  parseAig_of_parseAigerSeq (parseAigerSeq_encodeAigerSeq hwf hO) hL

/-! ## Canonical `RMAP1` Binary Encoder (`encodeRMapFull`) & Round-Trip -/

/-- Encode one `RMapEntry` into its 32-bit `RMAP1` word (`Nat`). -/
@[expose] public def encodeRMapEntryWord : RMapEntry → Nat
  | .free => 0xFFFFFFFF
  | .constVal false => 0xFFFFFFFE
  | .constVal true => 0xFFFFFFFD
  | .goldBit idx false => 2 * idx
  | .goldBit idx true => 2 * idx + 1

/-- Canonical `RMAP1` binary encoder emitting `[magic, ver, L1, nPiConst]` + entries + PI consts. -/
@[expose] public def encodeRMapFull (rm : RMap) : List UInt8 :=
  u32sLE [rmapMagic.toNat, rmapVersion.toNat, rm.entries.size, rm.piConsts.length] ++
  u32sLE (rm.entries.toList.map encodeRMapEntryWord) ++
  u32sLE (rm.piConsts.flatMap fun (pi, b) => [pi, if b then 1 else 0])

private theorem parseRMapEntriesAux_u32sLE (L0 : Nat) (hL0 : L0 ≤ 0x7FFFFFFE) (post : List UInt8) :
    ∀ (es : List RMapEntry) (pre : List UInt8) (acc : Array RMapEntry),
      (∀ e ∈ es, match e with | .goldBit idx _ => idx < L0 | _ => True) →
      parseRMapEntriesAux (pre ++ u32sLE (es.map encodeRMapEntryWord) ++ post)
        L0 es.length pre.length acc =
        some (acc ++ es.toArray, pre.length + 4 * es.length)
  | [], pre, acc, _ => by simp [u32sLE, parseRMapEntriesAux]
  | e :: es, pre, acc, hbd => by
    have he_bd := hbd e (by simp)
    have hes_bd : ∀ x ∈ es, match x with | .goldBit idx _ => idx < L0 | _ => True :=
      fun x hx => hbd x (by simp [hx])
    have hw32 : encodeRMapEntryWord e < 2 ^ 32 := by
      cases e with
      | free => decide
      | constVal b => cases b <;> decide
      | goldBit idx inv =>
        have : idx < L0 := he_bd; cases inv <;> dsimp [encodeRMapEntryWord] <;> omega
    let tailBs := u32sLE (es.map encodeRMapEntryWord)
    have hrew1 : pre ++ u32sLE ((e :: es).map encodeRMapEntryWord) ++ post =
        pre ++ u32LE (encodeRMapEntryWord e) ++ (tailBs ++ post) := by
      simp [tailBs, u32sLE, List.flatMap_cons, List.append_assoc]
    rw [hrew1, List.length_cons]; unfold parseRMapEntriesAux
    rw [rd32LE_u32LE (encodeRMapEntryWord e) hw32 pre (tailBs ++ post)]
    dsimp (config := { zeta := false }) only []
    let pre1 := pre ++ u32LE (encodeRMapEntryWord e)
    have hlen1 : pre1.length = pre.length + 4 := by simp [pre1, u32LE_len]
    have hstep (e' : RMapEntry) (he' : e' = e) :
        parseRMapEntriesAux (pre ++ u32LE (encodeRMapEntryWord e) ++ (tailBs ++ post)) L0
          es.length (pre.length + 4) (acc.push e') =
        some (acc ++ (e :: es).toArray, pre.length + 4 * (es.length + 1)) := by
      subst he'
      have hrew2 : pre ++ u32LE (encodeRMapEntryWord e') ++ (tailBs ++ post) =
          pre1 ++ tailBs ++ post := by simp [pre1, List.append_assoc]
      rw [hrew2, ← hlen1, parseRMapEntriesAux_u32sLE L0 hL0 post es pre1 (acc.push e') hes_bd,
        show acc.push e' ++ es.toArray = acc ++ (e' :: es).toArray from
          Array.toList_inj.mp (by simp [Array.toList_append]), hlen1]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega
    cases e with
    | free =>
      simp only [show (UInt32.ofNat (encodeRMapEntryWord .free) == rmapFree) = true from rfl,
        ↓reduceIte]
      exact hstep .free rfl
    | constVal b =>
      cases b <;> exact hstep _ rfl
    | goldBit idx inv =>
      have hidx_lt : idx < L0 := he_bd
      have hw_nat : (UInt32.ofNat (encodeRMapEntryWord (.goldBit idx inv))).toNat =
          2 * idx + if inv then 1 else 0 := by
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hw32]; cases inv <;> rfl
      have hne (t : UInt32) (ht : 0xFFFFFFFD ≤ t.toNat) :
          (UInt32.ofNat (encodeRMapEntryWord (.goldBit idx inv)) == t) = false :=
        beq_false_of_ne fun hc => by
          have := congrArg UInt32.toNat hc; rw [hw_nat] at this
          cases inv <;> simp at this <;> omega
      simp only [hne rmapFree (by decide), hne rmapConst0 (by decide), hne rmapConst1 (by decide),
        Bool.false_eq_true, ↓reduceIte]
      have hidx_eq : (UInt32.ofNat (encodeRMapEntryWord (.goldBit idx inv)) >>> 1).toNat = idx := by
        rw [AigGrind.u32_lsr1_toNat, hw_nat]; cases inv <;> simp <;> omega
      have hinv_eq :
          ((UInt32.ofNat (encodeRMapEntryWord (.goldBit idx inv)) &&& 1) != 0) = inv := by
        rw [u32_and1_bne0, hw_nat]; cases inv <;> simp <;> omega
      rw [hidx_eq]; simp only [show ¬ (L0 ≤ idx) by omega, ↓reduceIte, hinv_eq]
      exact hstep (.goldBit idx inv) rfl

private theorem parseRMapPiConstsAux_u32sLE (I0 : Nat) (hI0 : I0 ≤ 2 ^ 32) :
    ∀ (pcs : List (Nat × Bool)) (pre : List UInt8) (prev : Option Nat) (acc : List (Nat × Bool)),
      (∀ c ∈ pcs, c.1 < I0) →
      (pcs.map Prod.fst).Pairwise (· < ·) →
      (match prev with | none => True | some p => ∀ c ∈ pcs, p < c.1) →
      parseRMapPiConstsAux (pre ++ u32sLE (pcs.flatMap fun (pi, b) => [pi, if b then 1 else 0]))
        I0 pcs.length pre.length prev acc =
        some (acc.reverse ++ pcs, pre.length + 8 * pcs.length)
  | [], pre, prev, acc, _, _, _ => by simp [u32sLE, parseRMapPiConstsAux]
  | (pi, b) :: pcs, pre, prev, acc, hbd, hpw, hprev => by
    rw [List.map_cons, List.pairwise_cons] at hpw
    have hpi_bd : pi < I0 := hbd (pi, b) (by simp)
    have hpi_32 : pi < 2 ^ 32 := by omega
    let bv : Nat := if b then 1 else 0
    have hbv_32 : bv < 2 ^ 32 := by dsimp [bv]; cases b <;> decide
    let tailBs := u32sLE (pcs.flatMap fun (p, v) => [p, if v then 1 else 0])
    have hrew1 : pre ++ u32sLE (((pi, b) :: pcs).flatMap fun (p, v) => [p, if v then 1 else 0]) =
        pre ++ u32LE pi ++ (u32LE bv ++ tailBs) := by
      change pre ++ u32sLE ([pi, bv] ++ pcs.flatMap fun (p, v) => [p, if v then 1 else 0]) = _
      simp [tailBs, u32sLE, List.flatMap_cons, List.append_assoc]
    rw [hrew1, List.length_cons]; unfold parseRMapPiConstsAux
    rw [rd32LE_u32LE pi hpi_32 pre (u32LE bv ++ tailBs)]
    dsimp (config := { zeta := false }) only []
    let pre1 := pre ++ u32LE pi
    have hlen1 : pre1.length = pre.length + 4 := by simp [pre1, u32LE_len]
    have hrew2 : pre ++ u32LE pi ++ (u32LE bv ++ tailBs) = pre1 ++ u32LE bv ++ tailBs := by
      simp [pre1, List.append_assoc]
    rw [hrew2, ← hlen1, rd32LE_u32LE bv hbv_32 pre1 tailBs]
    dsimp (config := { zeta := false }) only []
    rw [show (UInt32.ofNat pi).toNat = pi by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hpi_32]]
    have hbv01 : ((UInt32.ofNat bv != 0) && (UInt32.ofNat bv != 1)) = false := by
      dsimp [bv]; cases b <;> decide
    have hbv1 : (UInt32.ofNat bv == 1) = b := by dsimp [bv]; cases b <;> decide
    simp only [show ¬ (I0 ≤ pi) by omega, hbv01, hbv1, Bool.false_eq_true, ↓reduceIte]
    suffices hnext :
        parseRMapPiConstsAux (pre1 ++ u32LE bv ++ tailBs) I0 pcs.length (pre1.length + 4)
          (some pi) ((pi, b) :: acc) =
        some (acc.reverse ++ (pi, b) :: pcs, pre.length + 8 * (pcs.length + 1)) by
      rcases prev with _ | p
      · exact hnext
      · simp only [decide_eq_true (hprev (pi, b) (by simp)), Bool.not_true, Bool.false_eq_true,
          ↓reduceIte]
        exact hnext
    let pre2 := pre1 ++ u32LE bv
    have hlen2 : pre2.length = pre1.length + 4 := by simp [pre2, u32LE_len]
    rw [show pre1 ++ u32LE bv ++ tailBs = pre2 ++ tailBs from rfl, ← hlen2,
      parseRMapPiConstsAux_u32sLE I0 hI0 pcs pre2 (some pi) ((pi, b) :: acc)
        (fun c hc => hbd c (by simp [hc])) hpw.2
        (fun c hc => hpw.1 c.1 (List.mem_map_of_mem hc)),
      hlen2, hlen1]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, Option.some.injEq,
      Prod.mk.injEq, true_and]
    omega

private theorem flatMap_pi_len (pcs : List (Nat × Bool)) :
    (pcs.flatMap fun (pi, b) => [pi, if b then 1 else 0]).length = 2 * pcs.length := by
  induction pcs with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨_, _⟩; simp [List.flatMap_cons, ih]; omega

/-- Exact round-trip for `encodeRMapFull` on every well-formed `RMap`. -/
public theorem parseRMap_encodeRMapFull {rm : RMap} {I0 L0 L1 : Nat}
    (hwf : rm.Wf I0 L0 L1) (hI0 : I0 ≤ 2 ^ 32) (hL0 : L0 ≤ 0x7FFFFFFE)
    (hL1 : L1 < 2 ^ 32) (hNP : rm.piConsts.length < 2 ^ 32) :
    parseRMap (encodeRMapFull rm) I0 L0 L1 = some rm := by
  let hdrW := [rmapMagic.toNat, rmapVersion.toNat, rm.entries.size, rm.piConsts.length]
  let entBs := u32sLE (rm.entries.toList.map encodeRMapEntryWord)
  let piBs := u32sLE (rm.piConsts.flatMap fun (pi, b) => [pi, if b then 1 else 0])
  have hbs_len : (encodeRMapFull rm).length = 16 + 4 * L1 + 8 * rm.piConsts.length := by
    dsimp only [encodeRMapFull]
    simp only [List.length_append, u32sLE_len, List.length_map, Array.length_toList,
      hwf.entries_sz, flatMap_pi_len, List.length_cons, List.length_nil]
    omega
  unfold parseRMap
  have hne : (encodeRMapFull rm).isEmpty = false := by
    cases h : encodeRMapFull rm with
    | nil => rw [h] at hbs_len; simp at hbs_len; omega
    | cons _ _ => rfl
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hhdr_32 : ∀ w ∈ hdrW, w < 2 ^ 32 := by
    intro w hw; simp only [hdrW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact rmapMagic.toNat_lt
    · exact rmapVersion.toNat_lt
    · rw [hwf.entries_sz]; exact hL1
    · exact hNP
  have hrd := rd32List_u32sLE hdrW hhdr_32 [] (entBs ++ piBs) #[]
  simp only [List.length_nil, List.nil_append, Array.empty_append,
    show hdrW.length = 4 from rfl] at hrd
  have hrew0 : encodeRMapFull rm = u32sLE hdrW ++ (entBs ++ piBs) := by
    dsimp only [encodeRMapFull, hdrW, entBs, piBs]; simp only [List.append_assoc]
  rw [hrew0, hrd]; dsimp (config := { zeta := false }) only []
  have harr_eq : hdrW.toArray.map UInt32.ofNat =
      #[rmapMagic, rmapVersion, UInt32.ofNat rm.entries.size, UInt32.ofNat rm.piConsts.length] :=
    Array.toList_inj.mp (by simp [hdrW])
  rw [harr_eq]
  have hg2 : ((#[rmapMagic, rmapVersion, UInt32.ofNat rm.entries.size,
      UInt32.ofNat rm.piConsts.length] : Array UInt32).getD 2 0).toNat = L1 := by
    change (UInt32.ofNat rm.entries.size).toNat = L1
    rw [hwf.entries_sz, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hL1]
  have hg3 : ((#[rmapMagic, rmapVersion, UInt32.ofNat rm.entries.size,
      UInt32.ofNat rm.piConsts.length] : Array UInt32).getD 3 0).toNat = rm.piConsts.length := by
    change (UInt32.ofNat rm.piConsts.length).toNat = rm.piConsts.length
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hNP]
  simp only [show (#[rmapMagic, rmapVersion, UInt32.ofNat rm.entries.size,
      UInt32.ofNat rm.piConsts.length] : Array UInt32).getD 0 0 = rmapMagic from rfl,
    show (#[rmapMagic, rmapVersion, UInt32.ofNat rm.entries.size,
      UInt32.ofNat rm.piConsts.length] : Array UInt32).getD 1 0 = rmapVersion from rfl,
    hg2, hg3, ← hrew0, hbs_len, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  let hdrBs := u32sLE hdrW
  have hent_len : rm.entries.toList.length = L1 := by simp [hwf.entries_sz]
  have hent_bd : ∀ e ∈ rm.entries.toList,
      match e with | .goldBit idx _ => idx < L0 | _ => True := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp he)
    exact hwf.entries_bd i hi
  rw [show (0 + 4 * 4 : Nat) = hdrBs.length from rfl,
    show encodeRMapFull rm = hdrBs ++ entBs ++ piBs from rfl, ← hent_len,
    parseRMapEntriesAux_u32sLE L0 hL0 piBs rm.entries.toList hdrBs #[] hent_bd]
  dsimp (config := { zeta := false }) only []
  let pre2 := hdrBs ++ entBs
  have hlen2 : pre2.length = hdrBs.length + 4 * rm.entries.toList.length := by
    simp only [pre2, entBs, List.length_append, u32sLE_len, List.length_map]
  rw [show hdrBs ++ entBs ++ piBs = pre2 ++ piBs from rfl, ← hlen2,
    parseRMapPiConstsAux_u32sLE I0 hI0 rm.piConsts pre2 none [] hwf.pi_bd hwf.pi_sorted trivial]
  dsimp (config := { zeta := false }) only []
  rw [show pre2.length + 8 * rm.piConsts.length =
      16 + 4 * rm.entries.toList.length + 8 * rm.piConsts.length by
    rw [hlen2]; rfl]
  simp only [Array.empty_append, Array.toArray_toList, List.reverse_nil, List.nil_append,
    beq_self_eq_true, ↓reduceIte]

end LeanQbe.T.Examples.Cec.Seq
