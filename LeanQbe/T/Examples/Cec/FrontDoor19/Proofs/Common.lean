/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
import LeanQbe.T.Logic.Arith

/-!
# Shared AIGER 1.9 Parser & Layout Lemmas (`Cec/FrontDoor19/Proofs/Common.lean`)

Pure helper lemmas bridging `Aiger19` specifications and `Fd19InitOk` invariants
(`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Proofs

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec

/-! ## 1. BitVec & Scalar Helpers -/

public theorem fd19_u32_ofBV_toNat (x : BitVec 32) : (UInt32.ofBitVec x).toNat = x.toNat := rfl

public theorem fd19_u32_ofNat_bv_eq (x : BitVec 32) (n : Nat) (hn : n < 2 ^ 32)
    (h : x.toNat = n) : x = (UInt32.ofNat n).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simpa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn] using h

public theorem fd19_u8_eq_of_zext_nat {b : UInt8} {k : Nat} (hk : k < 256)
    (h : BitVec.setWidth 32 b.toBitVec = BitVec.ofNat 32 k) : b = UInt8.ofNat k := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have h32 := congrArg BitVec.toNat h
  have hbt := b.toNat_lt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)] at h32
  simpa [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk] using h32

public theorem fd19_aig_hdr_check_iff (M I L A : BitVec 32) :
    (¬ 0x03FFFFFE#32 < M ∧
      BitVec.setWidth 64 M =
        BitVec.setWidth 64 I + BitVec.setWidth 64 L + BitVec.setWidth 64 A) ↔
      (M.toNat ≤ aigerMaxM ∧ M.toNat = I.toNat + L.toNat + A.toNat) := by
  have hM : M.toNat < 2 ^ 32 := M.isLt
  have hI : I.toNat < 2 ^ 32 := I.isLt
  have hL : L.toNat < 2 ^ 32 := L.isLt
  have hA : A.toNat < 2 ^ 32 := A.isLt
  have hMax : (0x03FFFFFE#32 : BitVec 32).toNat = aigerMaxM := rfl
  constructor
  · rintro ⟨h1, h2⟩
    have hle : M.toNat ≤ aigerMaxM := by
      rw [← hMax]; exact Nat.le_of_not_lt (by simpa [BitVec.lt_def] using h1)
    have h2n := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : M.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : I.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : L.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : A.toNat < 2 ^ 64)] at h2n
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2n
    exact ⟨hle, h2n⟩
  · rintro ⟨hle, heq⟩
    refine ⟨?_, ?_⟩
    · intro hlt; rw [BitVec.lt_def, hMax] at hlt; omega
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : M.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : I.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : L.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : A.toNat < 2 ^ 64)]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact heq

/-! ## 2. `parseDec` & `parseAigerHdr19` Decomposition & Bounds -/

private theorem parseDecAux_pos_bounds (bs : List UInt8) :
    ∀ pos v nd res posEnd,
      (nd = 0 ∨ pos ≤ bs.length) →
      parseDecAux bs pos v nd = some (res, posEnd) →
      pos ≤ posEnd ∧ posEnd ≤ bs.length := by
  intro pos v nd res posEnd hInv h
  unfold parseDecAux at h
  split at h
  · rename_i hLt
    dsimp +zetaDelta only at h
    split at h
    · split at h
      · cases h
      · have ih := parseDecAux_pos_bounds bs (pos + 1) _ _ res posEnd (Or.inr hLt) h
        exact ⟨by omega, ih.2⟩
    · split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        exact ⟨Nat.le_refl _, Nat.le_of_lt hLt⟩
  · split at h
    · cases h
    · rename_i hN0 _
      have hNdNe : nd ≠ 0 := by intro hz; subst hz; contradiction
      have hLe : pos ≤ bs.length := by rcases hInv with rfl | hl; exact absurd rfl hNdNe; exact hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      omega
termination_by pos => bs.length - pos

private theorem parseDec_pos_le (bs : List UInt8) (pos : Nat) (v : UInt32) (posEnd : Nat)
    (h : parseDec bs pos = some (v, posEnd)) : pos ≤ posEnd ∧ posEnd ≤ bs.length :=
  parseDecAux_pos_bounds bs pos 0 0 v posEnd (Or.inl rfl) h

private theorem parseHdr19Tail_acc_props {bs : List UInt8} :
    ∀ rem pos (acc : List Nat) fields pEnd,
      (∀ x ∈ acc, x < 2 ^ 32) →
      parseHdr19Tail bs pos rem acc = some (fields, pEnd) →
      pos < pEnd ∧ pEnd ≤ bs.length ∧ fields.length ≤ acc.length + rem ∧
      (∀ x ∈ fields, x < 2 ^ 32) := by
  intro rem
  induction rem with
  | zero =>
    intro pos acc fields pEnd hAcc h
    unfold parseHdr19Tail at h
    rcases hc : parseCh bs pos 10 with _ | p10
    · simp [hc] at h
    · simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      unfold parseCh at hc
      split at hc
      · split at hc
        · simp only [Option.some.injEq] at hc; subst hc
          refine ⟨by omega, by omega, by simp, fun x hx => hAcc x (List.mem_reverse.mp hx)⟩
        · cases hc
      · cases hc
  | succ rem ih =>
    intro pos acc fields pEnd hAcc h
    unfold parseHdr19Tail at h
    rcases hc : parseCh bs pos 10 with _ | p10
    · simp only [hc] at h
      rcases hs : parseCh bs pos 32 with _ | pSp
      · simp [hs] at h
      simp only [hs] at h
      rcases hd : parseDec bs pSp with _ | ⟨v, pNext⟩
      · simp [hd] at h
      simp only [hd] at h
      have hpSp : pSp = pos + 1 := by
        unfold parseCh at hs
        split at hs
        · split at hs
          · simp only [Option.some.injEq] at hs; exact hs.symm
          · cases hs
        · cases hs
      have hpNext := (parseDec_pos_le bs pSp v pNext hd).1
      have hAcc' : ∀ x ∈ (v.toNat :: acc), x < 2 ^ 32 := by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact v.toNat_lt
        · exact hAcc x hx
      obtain ⟨h1, h2, h3, h4⟩ := ih pNext (v.toNat :: acc) fields pEnd hAcc' h
      simp only [List.length_cons] at h3
      exact ⟨by omega, h2, by omega, h4⟩
    · simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      unfold parseCh at hc
      split at hc
      · split at hc
        · simp only [Option.some.injEq] at hc; subst hc
          refine ⟨by omega, by omega, by simp, fun x hx => hAcc x (List.mem_reverse.mp hx)⟩
        · cases hc
      · cases hc

private theorem parseAigerHdrPrefix_o_lt {bs : List UInt8} {M I L O A p13 : Nat}
    (hp : parseAigerHdrPrefix bs = some (M, I, L, O, A, p13)) : O < 2 ^ 32 := by
  unfold parseAigerHdrPrefix at hp
  simp only [bind, Option.bind] at hp
  rcases hc0 : parseCh bs 0 97 with _ | p1; · simp [hc0] at hp
  simp only [hc0] at hp
  rcases hc1 : parseCh bs p1 105 with _ | p2; · simp [hc1] at hp
  simp only [hc1] at hp
  rcases hc2 : parseCh bs p2 103 with _ | p3; · simp [hc2] at hp
  simp only [hc2] at hp
  rcases hc3 : parseCh bs p3 32 with _ | p4; · simp [hc3] at hp
  simp only [hc3] at hp
  rcases hdM : parseDec bs p4 with _ | ⟨m32, p5⟩; · simp [hdM] at hp
  simp only [hdM] at hp
  rcases hc4 : parseCh bs p5 32 with _ | p6; · simp [hc4] at hp
  simp only [hc4] at hp
  rcases hdI : parseDec bs p6 with _ | ⟨i32, p7⟩; · simp [hdI] at hp
  simp only [hdI] at hp
  rcases hc5 : parseCh bs p7 32 with _ | p8; · simp [hc5] at hp
  simp only [hc5] at hp
  rcases hdL : parseDec bs p8 with _ | ⟨l32, p9⟩; · simp [hdL] at hp
  simp only [hdL] at hp
  rcases hc6 : parseCh bs p9 32 with _ | p10; · simp [hc6] at hp
  simp only [hc6] at hp
  rcases hdO : parseDec bs p10 with _ | ⟨o32, p11⟩; · simp [hdO] at hp
  simp only [hdO] at hp
  rcases hc7 : parseCh bs p11 32 with _ | p12; · simp [hc7] at hp
  simp only [hc7] at hp
  rcases hdA : parseDec bs p12 with _ | ⟨a32, p13'⟩; · simp [hdA] at hp
  simp only [hdA, Option.some.injEq, Prod.mk.injEq] at hp
  rcases hp with ⟨_, _, _, rfl, _, _⟩
  exact o32.toNat_lt

/-- Extract bounds and prefix/tail pieces from `parseAigerHdr19`. -/
public theorem parseAigerHdr19_props {bs : List UInt8} {hdr : AigerHdr19} {pos : Nat}
    (h : parseAigerHdr19 bs = some (hdr, pos)) :
    hdr.M ≤ aigerMaxM ∧ hdr.M = hdr.I + hdr.L + hdr.A ∧
    hdr.O < 2 ^ 32 ∧ hdr.B < 2 ^ 32 ∧ hdr.C < 2 ^ 32 ∧ hdr.J < 2 ^ 32 ∧ hdr.F < 2 ^ 32 ∧
    pos ≤ bs.length ∧
    ∃ p13 fields,
      p13 < pos ∧
      parseAigerHdrPrefix bs = some (hdr.M, hdr.I, hdr.L, hdr.O, hdr.A, p13) ∧
      parseHdr19Tail bs p13 4 [] = some (fields, pos) ∧
      hdr.B = fields.getD 0 0 ∧ hdr.C = fields.getD 1 0 ∧
      hdr.J = fields.getD 2 0 ∧ hdr.F = fields.getD 3 0 := by
  unfold parseAigerHdr19 at h
  simp only [bind, Option.bind] at h
  rcases hp : parseAigerHdrPrefix bs with _ | ⟨M, I, L, O, A, p13⟩
  · simp [hp] at h
  simp only [hp] at h
  rcases ht : parseHdr19Tail bs p13 4 [] with _ | ⟨fields, p14⟩
  · simp [ht] at h
  simp only [ht] at h
  split at h
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hp13Lt, hP14Le, _, hFBd⟩ := parseHdr19Tail_acc_props 4 p13 [] fields p14
      (fun _ hx => by cases hx) ht
    rcases hCond with ⟨hMax, hSum⟩
    rcases h with ⟨rfl, rfl⟩
    have hO := parseAigerHdrPrefix_o_lt hp
    have hGet : ∀ idx, fields.getD idx 0 < 2 ^ 32 := by
      intro idx
      rw [List.getD_eq_getElem?_getD]
      cases hg : fields[idx]? with
      | none => simp
      | some x =>
        simp only [Option.getD_some]
        exact hFBd x (List.mem_of_getElem? hg)
    refine ⟨hMax, hSum, hO, hGet 0, hGet 1, hGet 2, hGet 3, hP14Le,
      p13, fields, hp13Lt, rfl, ht, rfl, rfl, rfl, rfl⟩
  · cases h

/-! ## 3. Synthetic 5-Field Header Projection for Reused Stage Proofs -/

private theorem parseDecAux_prefix {bs bs' : List UInt8} {k : Nat}
    (hAgree : ∀ i < k, ∃ (_h1 : i < bs.length) (_h2 : i < bs'.length), bs'[i] = bs[i])
    (hkLt : k < bs'.length)
    (hkNonDig : ¬ (48 ≤ bs'[k].toNat ∧ bs'[k].toNat ≤ 57)) :
    ∀ d pos v nd res posEnd, d = k - pos → pos ≤ k → posEnd ≤ k →
      (nd = 0 ∨ pos ≤ bs.length) →
      parseDecAux bs pos v nd = some (res, posEnd) →
      parseDecAux bs' pos v nd = some (res, posEnd) := by
  intro d
  induction d with
  | zero =>
    intro pos v nd res posEnd hd hpos hEnd _ h
    have hEq : pos = k := by omega
    subst hEq
    unfold parseDecAux at h ⊢
    have hC' : (48 ≤ bs'[pos].toNat && bs'[pos].toNat ≤ 57) = false :=
      Bool.and_eq_false_iff.mpr (by
        by_cases h1 : 48 ≤ bs'[pos].toNat
        · exact Or.inr (decide_eq_false (fun h2 => hkNonDig ⟨h1, h2⟩))
        · exact Or.inl (decide_eq_false h1))
    simp only [hkLt, ↓reduceDIte]
    simp only [hC', Bool.false_eq_true, ↓reduceIte]
    split at h
    · rename_i hLen
      dsimp +zetaDelta only at h
      split at h
      · split at h
        · cases h
        · have hB := (parseDecAux_pos_bounds bs (pos + 1) _ _ res posEnd (Or.inr hLen) h).1
          omega
      · exact h
    · exact h
  | succ d ih =>
    intro pos v nd res posEnd hd hpos hEnd _ h
    have hLtK : pos < k := by omega
    obtain ⟨hL1, hL2, hEqB⟩ := hAgree pos hLtK
    unfold parseDecAux at h ⊢
    simp only [hL1, ↓reduceDIte] at h
    simp only [hL2, ↓reduceDIte]
    rw [hEqB]
    split at h <;> rename_i hc
    · simp only [hc, ↓reduceIte] at h ⊢
      split at h
      · cases h
      · rename_i hNoOv
        simp only [hNoOv, Bool.false_eq_true, ↓reduceIte]
        exact ih (pos + 1) _ _ res posEnd (by omega) (by omega) hEnd (Or.inr hL1) h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h

private theorem parseCh_prefix {bs bs' : List UInt8} {k pos pos' : Nat} {c : UInt8}
    (hAgree : ∀ i < k, ∃ (_h1 : i < bs.length) (_h2 : i < bs'.length), bs'[i] = bs[i])
    (hLt : pos < k) (h : parseCh bs pos c = some pos') :
    parseCh bs' pos c = some pos' := by
  obtain ⟨hL1, hL2, hEqB⟩ := hAgree pos hLt
  unfold parseCh at h ⊢
  simpa [hL1, hL2, hEqB] using h

private theorem parseAigerHdrPrefix_bounds {bs : List UInt8} {M I L O A p13 : Nat}
    (hp : parseAigerHdrPrefix bs = some (M, I, L, O, A, p13)) :
    p13 ≤ bs.length ∧
    parseAigerHdrPrefix
      (bs.take p13 ++ [10] ++ List.replicate (bs.length - (p13 + 1)) 0) =
      some (M, I, L, O, A, p13) := by
  unfold parseAigerHdrPrefix at hp
  simp only [bind, Option.bind] at hp
  rcases hc0 : parseCh bs 0 97 with _ | p1; · simp [hc0] at hp
  simp only [hc0] at hp
  rcases hc1 : parseCh bs p1 105 with _ | p2; · simp [hc1] at hp
  simp only [hc1] at hp
  rcases hc2 : parseCh bs p2 103 with _ | p3; · simp [hc2] at hp
  simp only [hc2] at hp
  rcases hc3 : parseCh bs p3 32 with _ | p4; · simp [hc3] at hp
  simp only [hc3] at hp
  rcases hdM : parseDec bs p4 with _ | ⟨m32, p5⟩; · simp [hdM] at hp
  simp only [hdM] at hp
  rcases hc4 : parseCh bs p5 32 with _ | p6; · simp [hc4] at hp
  simp only [hc4] at hp
  rcases hdI : parseDec bs p6 with _ | ⟨i32, p7⟩; · simp [hdI] at hp
  simp only [hdI] at hp
  rcases hc5 : parseCh bs p7 32 with _ | p8; · simp [hc5] at hp
  simp only [hc5] at hp
  rcases hdL : parseDec bs p8 with _ | ⟨l32, p9⟩; · simp [hdL] at hp
  simp only [hdL] at hp
  rcases hc6 : parseCh bs p9 32 with _ | p10; · simp [hc6] at hp
  simp only [hc6] at hp
  rcases hdO : parseDec bs p10 with _ | ⟨o32, p11⟩; · simp [hdO] at hp
  simp only [hdO] at hp
  rcases hc7 : parseCh bs p11 32 with _ | p12; · simp [hc7] at hp
  simp only [hc7] at hp
  rcases hdA : parseDec bs p12 with _ | ⟨a32, p13'⟩; · simp [hdA] at hp
  simp only [hdA, Option.some.injEq, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpLen : p13' ≤ bs.length := (parseDec_pos_le bs p12 a32 p13' hdA).2
  refine ⟨hpLen, ?_⟩
  let bs' := bs.take p13' ++ [10] ++ List.replicate (bs.length - (p13' + 1)) 0
  have hTakeLen : (bs.take p13').length = p13' := by rw [List.length_take]; omega
  have hBs'Len : p13' < bs'.length := by simp [bs', List.length_append, hTakeLen]
  have hAgree : ∀ i < p13', ∃ (_h1 : i < bs.length) (_h2 : i < bs'.length), bs'[i] = bs[i] := by
    intro i hi
    refine ⟨by omega, by omega, ?_⟩
    simp only [bs', List.append_assoc, List.getElem_append, hTakeLen, hi, ↓reduceDIte,
      List.getElem_take]
  have hAt : bs'[p13'] = 10 := by
    simp [bs', List.append_assoc, hTakeLen]
  have hkNonDig : ¬ (48 ≤ bs'[p13'].toNat ∧ bs'[p13'].toNat ≤ 57) := by
    rw [hAt]; decide
  have hp1 : p1 = 1 := by unfold parseCh at hc0; split at hc0 <;> simp_all
  have hp2 : p2 = 2 := by unfold parseCh at hc1; split at hc1 <;> simp_all
  have hp3 : p3 = 3 := by unfold parseCh at hc2; split at hc2 <;> simp_all
  have hp4 : p4 = 4 := by unfold parseCh at hc3; split at hc3 <;> simp_all
  have hp6 : p6 = p5 + 1 := by unfold parseCh at hc4; split at hc4 <;> simp_all
  have hp8 : p8 = p7 + 1 := by unfold parseCh at hc5; split at hc5 <;> simp_all
  have hp10 : p10 = p9 + 1 := by unfold parseCh at hc6; split at hc6 <;> simp_all
  have hp12 : p12 = p11 + 1 := by unfold parseCh at hc7; split at hc7 <;> simp_all
  have h5l := (parseDec_pos_le bs p4 m32 p5 hdM).1
  have h7l := (parseDec_pos_le bs p6 i32 p7 hdI).1
  have h9l := (parseDec_pos_le bs p8 l32 p9 hdL).1
  have h11l := (parseDec_pos_le bs p10 o32 p11 hdO).1
  have h13l := (parseDec_pos_le bs p12 a32 p13' hdA).1
  have hc0' : parseCh bs' 0 97 = some p1 := parseCh_prefix hAgree (by omega) hc0
  have hc1' : parseCh bs' p1 105 = some p2 := parseCh_prefix hAgree (by omega) hc1
  have hc2' : parseCh bs' p2 103 = some p3 := parseCh_prefix hAgree (by omega) hc2
  have hc3' : parseCh bs' p3 32 = some p4 := parseCh_prefix hAgree (by omega) hc3
  have hdM' : parseDec bs' p4 = some (m32, p5) :=
    parseDecAux_prefix hAgree hBs'Len hkNonDig (p13' - p4) p4 0 0 m32 p5 rfl
      (by omega) (by omega) (Or.inl rfl) hdM
  have hc4' : parseCh bs' p5 32 = some p6 := parseCh_prefix hAgree (by omega) hc4
  have hdI' : parseDec bs' p6 = some (i32, p7) :=
    parseDecAux_prefix hAgree hBs'Len hkNonDig (p13' - p6) p6 0 0 i32 p7 rfl
      (by omega) (by omega) (Or.inl rfl) hdI
  have hc5' : parseCh bs' p7 32 = some p8 := parseCh_prefix hAgree (by omega) hc5
  have hdL' : parseDec bs' p8 = some (l32, p9) :=
    parseDecAux_prefix hAgree hBs'Len hkNonDig (p13' - p8) p8 0 0 l32 p9 rfl
      (by omega) (by omega) (Or.inl rfl) hdL
  have hc6' : parseCh bs' p9 32 = some p10 := parseCh_prefix hAgree (by omega) hc6
  have hdO' : parseDec bs' p10 = some (o32, p11) :=
    parseDecAux_prefix hAgree hBs'Len hkNonDig (p13' - p10) p10 0 0 o32 p11 rfl
      (by omega) (by omega) (Or.inl rfl) hdO
  have hc7' : parseCh bs' p11 32 = some p12 := parseCh_prefix hAgree (by omega) hc7
  have hdA' : parseDec bs' p12 = some (a32, p13') :=
    parseDecAux_prefix hAgree hBs'Len hkNonDig (p13' - p12) p12 0 0 a32 p13' rfl
      (by omega) (by omega) (Or.inl rfl) hdA
  change parseAigerHdrPrefix bs' =
      some (m32.toNat, i32.toNat, l32.toNat, o32.toNat, a32.toNat, p13')
  unfold parseAigerHdrPrefix
  simp only [bind, Option.bind]
  rw [hc0']; dsimp only
  rw [hc1']; dsimp only
  rw [hc2']; dsimp only
  rw [hc3']; dsimp only
  rw [hdM']; dsimp only
  rw [hc4']; dsimp only
  rw [hdI']; dsimp only
  rw [hc5']; dsimp only
  rw [hdL']; dsimp only
  rw [hc6']; dsimp only
  rw [hdO']; dsimp only
  rw [hc7']; dsimp only
  rw [hdA']

/-- Given a valid 1.9 header on `bs`, build an equal-length synthetic 5-field buffer for reusing
pure `FdInitOk` lemmas (`fd_fill_tables_wp`, `fd_emit_po_pairs_wp`, `fd_emit_latch_pairs_wp`). -/
public theorem parseAigerHdr_fake_of_19 {bs : List UInt8} {hdr : AigerHdr19} {pos : Nat}
    (h : parseAigerHdr19 bs = some (hdr, pos)) :
    ∃ (bsFake : List UInt8) (posFake : Nat),
      bsFake.length = bs.length ∧
      parseAigerHdr bsFake = some (hdr.toAigerHdr, posFake) := by
  obtain ⟨hMax, hSum, _, _, _, _, _, hPosLe, p13, _, hp13Lt, hPfx, _, _, _, _, _⟩ :=
    parseAigerHdr19_props h
  let bsFake := bs.take p13 ++ [10] ++ List.replicate (bs.length - (p13 + 1)) 0
  have hTakeLen : (bs.take p13).length = p13 := by rw [List.length_take]; omega
  have hLen : bsFake.length = bs.length := by
    simp only [bsFake, List.length_append, hTakeLen, List.length_cons, List.length_nil,
      List.length_replicate]
    omega
  obtain ⟨_, hPfx'⟩ := parseAigerHdrPrefix_bounds hPfx
  change parseAigerHdrPrefix bsFake =
    some (hdr.M, hdr.I, hdr.L, hdr.O, hdr.A, p13) at hPfx'
  have hLt : p13 < bsFake.length := by omega
  have hAt : bsFake[p13] = 10 := by
    simp [bsFake, List.append_assoc, hTakeLen]
  have hCh10 : parseCh bsFake p13 10 = some (p13 + 1) := by
    unfold parseCh
    simp [hLt, hAt]
  have hHdrEq : parseAigerHdr bsFake = some (hdr.toAigerHdr, p13 + 1) := by
    unfold parseAigerHdr
    unfold parseAigerHdrPrefix at hPfx'
    simp only [bind, Option.bind] at hPfx' ⊢
    rcases hc0 : parseCh bsFake 0 97 with _ | p1; · simp [hc0] at hPfx'
    simp only [hc0] at hPfx' ⊢
    rcases hc1 : parseCh bsFake p1 105 with _ | p2; · simp [hc1] at hPfx'
    simp only [hc1] at hPfx' ⊢
    rcases hc2 : parseCh bsFake p2 103 with _ | p3; · simp [hc2] at hPfx'
    simp only [hc2] at hPfx' ⊢
    rcases hc3 : parseCh bsFake p3 32 with _ | p4; · simp [hc3] at hPfx'
    simp only [hc3] at hPfx' ⊢
    rcases hdM : parseDec bsFake p4 with _ | ⟨m32, p5⟩; · simp [hdM] at hPfx'
    simp only [hdM] at hPfx' ⊢
    rcases hc4 : parseCh bsFake p5 32 with _ | p6; · simp [hc4] at hPfx'
    simp only [hc4] at hPfx' ⊢
    rcases hdI : parseDec bsFake p6 with _ | ⟨i32, p7⟩; · simp [hdI] at hPfx'
    simp only [hdI] at hPfx' ⊢
    rcases hc5 : parseCh bsFake p7 32 with _ | p8; · simp [hc5] at hPfx'
    simp only [hc5] at hPfx' ⊢
    rcases hdL : parseDec bsFake p8 with _ | ⟨l32, p9⟩; · simp [hdL] at hPfx'
    simp only [hdL] at hPfx' ⊢
    rcases hc6 : parseCh bsFake p9 32 with _ | p10; · simp [hc6] at hPfx'
    simp only [hc6] at hPfx' ⊢
    rcases hdO : parseDec bsFake p10 with _ | ⟨o32, p11⟩; · simp [hdO] at hPfx'
    simp only [hdO] at hPfx' ⊢
    rcases hc7 : parseCh bsFake p11 32 with _ | p12; · simp [hc7] at hPfx'
    simp only [hc7] at hPfx' ⊢
    rcases hdA : parseDec bsFake p12 with _ | ⟨a32, p13'⟩; · simp [hdA] at hPfx'
    simp only [hdA, Option.some.injEq, Prod.mk.injEq] at hPfx'
    rcases hPfx' with ⟨hmE, hiE, hlE, hoE, haE, hpE⟩
    subst hpE
    dsimp only
    rw [hCh10]
    dsimp only
    rw [hmE, hiE, hlE, hoE, haE]
    have hCond' : (decide (hdr.M ≤ aigerMaxM) && hdr.M == hdr.I + hdr.L + hdr.A) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨hMax, hSum⟩
    simp only [hCond', ↓reduceIte]
  exact ⟨bsFake, p13 + 1, hLen, hHdrEq⟩

/-- Project `Fd19InitOk` to `FdInitOk` on equal-length fake 5-field headers. -/
public theorem fd19InitOk_to_fdInitOk_fake {s : FdCtxState} {ctxPtr : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr19} {rm : RMap}
    (h : Fd19InitOk s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm) :
    ∃ aig0Fake aig1Fake,
      FdInitOk s ctxPtr aig0Fake aig1Fake rmapBs cec2Bs
        piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0.toAigerHdr hdr1.toAigerHdr rm := by
  rcases h with
    ⟨⟨p0, hH0⟩, ⟨p1, hH1⟩, _, _, hRm, hI, hO, hOBd, hM0, hI0, hL0, hO0, hA0,
     hM1, hI1, hL1, hO1, hA1, hNF, hNM, hNP, hNPiM, hNGM, hNOM, hNOBd, hMaxN,
     hCLen, hCBs, hPiL, hR1L, hL0L, hO0L, hL1L, hO1L, hLay⟩
  obtain ⟨f0, pf0, hf0Len, hf0Hdr⟩ := parseAigerHdr_fake_of_19 hH0
  obtain ⟨f1, pf1, hf1Len, hf1Hdr⟩ := parseAigerHdr_fake_of_19 hH1
  rcases hLay with ⟨hA0L, hA1L, hRmL, hA0Nz, hA1Nz, hA0Nw, hA1Nw, hRmNz, hRmNw,
    hWNz, hWAl, hNw, hPtrs⟩
  refine ⟨f0, f1, ⟨pf0, hf0Hdr⟩, ⟨pf1, hf1Hdr⟩, hRm, hI, hO, hOBd, hM0, hI0, hL0, hO0, hA0,
    hM1, hI1, hL1, hO1, hA1, hNF, hNM, hNP, hNPiM, hNGM, hNOM, hNOBd, hMaxN, hCLen, hCBs,
    hPiL, hR1L, hL0L, hO0L, hL1L, hO1L, ⟨?_, ?_, hRmL, hA0Nz, hA1Nz, hA0Nw, hA1Nw, hRmNz,
      hRmNw, hWNz, hWAl, hNw, hPtrs⟩⟩
  · rw [hf0Len]; exact hA0L
  · rw [hf1Len]; exact hA1L

public theorem fd19InitOk_with_pos0 {s : FdCtxState} {ctxPtr p : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr19} {rm : RMap}
    (h : Fd19InitOk s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
      hdr0 hdr1 rm) :
    Fd19InitOk { s with pos0 := p } ctxPtr aig0Bs aig1Bs rmapBs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm := h

public theorem fd19InitOk_with_pos1 {s : FdCtxState} {ctxPtr p : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr19} {rm : RMap}
    (h : Fd19InitOk s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
      hdr0 hdr1 rm) :
    Fd19InitOk { s with pos1 := p } ctxPtr aig0Bs aig1Bs rmapBs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm := h

public theorem fd19_arena_collapse {s : FdCtxState} {ctxPtr : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr19} {rm : RMap}
    {d : CecPairDescState} {R : Mem 64 → Prop} {m : Mem 64}
    (hInit : Fd19InitOk s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm)
    (hWp : s.work_ptr = d.work_ptr) (hWc : s.work_cap = d.work_cap)
    (hm : (fdArenaMem s ctxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m) :
    ∃ workBs' : List UInt8,
      workBs'.length = d.work_cap.toNat ∧
      workBs'.take cec2Bs.length = cec2Bs ∧
      (bytesMem d.work_ptr workBs' ⋆ R) m := by
  rcases hInit with
    ⟨_, _, _, _, _, _, hOEq, _, _, hI0, hL0, hO0, _, _, _, hL1, hO1, _, _, _, _, _, _, _, _,
     _, _, hCecBs, hPiLen, hR1Len, hL0Len, hO0Len, hL1Len, hO1Len, hLay⟩
  rcases hLay with ⟨_, _, _, _, _, _, _, _, _, _, hNoWrap, _, ⟨hCtxLe,
    hPtrPi, hPtrR1, hPtrL0, hPtrO0, hPtrL1, hPtrO1, hScrLe⟩⟩
  have hSOEq : s.O0 = s.O1 := BitVec.eq_of_toNat_eq (by omega)
  obtain ⟨wb, hLen, hTake, hm'⟩ := fdArenaMem_to_bytesMem
    hCecBs (by rw [hPiLen, hI0]) (by rw [hR1Len, hL1]) (by rw [hL0Len, hL0])
    (by rw [hO0Len, hO0]) (by rw [hL1Len, hL1]) (by rw [hO1Len, hO1])
    hPtrPi hPtrR1 hPtrL0 hPtrO0 hPtrL1 hPtrO1 hScrLe hCtxLe hNoWrap hSOEq hm
  rw [hWc] at hLen; rw [hWp] at hm'
  exact ⟨wb, hLen, hTake, hm'⟩

/-! ## 4. Justice Sum, Latch-Step & Full `parseAiger19` Assembly -/

private theorem parseAigOutsAux_acc_shift {bs : List UInt8} {M : Nat} :
    ∀ cnt pos (acc : Array UInt32),
      parseAigOutsAux bs M cnt pos acc =
        (parseAigOutsAux bs M cnt pos #[]).map fun (xs, p) => (acc ++ xs, p) := by
  intro cnt
  induction cnt with
  | zero => intro pos acc; simp [parseAigOutsAux]
  | succ cnt ih =>
    intro pos acc
    unfold parseAigOutsAux
    cases hd : parseDec bs pos with
    | none => simp
    | some p =>
      rcases p with ⟨lit, pos1⟩
      dsimp only
      split
      · simp
      · cases hc : parseCh bs pos1 10 with
        | none => simp
        | some pos2 =>
          simp only
          rw [ih pos2 (acc.push lit), ih pos2 (#[].push lit)]
          simp only [Option.map_map]
          congr 1
          funext x
          rcases x with ⟨xs, pEnd⟩
          apply Prod.ext
          · apply Array.ext_iff.mpr
            simp
          · rfl

public theorem parseLitSecAux_split {bs : List UInt8} {M k1 k2 pos pMid pEnd : Nat}
    {a1 a2 : Array UInt32}
    (h1 : parseLitSecAux bs M k1 pos #[] = some (a1, pMid))
    (h2 : parseLitSecAux bs M k2 pMid #[] = some (a2, pEnd)) :
    parseLitSecAux bs M (k1 + k2) pos #[] = some (a1 ++ a2, pEnd) := by
  induction k1 generalizing pos a1 with
  | zero =>
    unfold parseLitSecAux parseAigOutsAux at h1
    cases h1
    simpa [parseLitSecAux] using h2
  | succ k1 ih =>
    unfold parseLitSecAux parseAigOutsAux at h1
    rcases hd : parseDec bs pos with _ | ⟨lit, pos1⟩; · simp [hd] at h1
    simp only [hd] at h1
    split at h1
    · cases h1
    · rename_i hLe
      rcases hc : parseCh bs pos1 10 with _ | pos2; · simp [hc] at h1
      simp only [hc] at h1
      rw [parseAigOutsAux_acc_shift k1 pos2 (#[].push lit)] at h1
      cases hh : parseAigOutsAux bs M k1 pos2 #[] with
      | none => simp [hh] at h1
      | some res =>
        rcases res with ⟨tail, pM⟩
        simp only [hh, Option.map_some, Option.some.injEq] at h1
        have hEq1 := congrArg Prod.fst h1
        have hEq2 := congrArg Prod.snd h1
        dsimp only at hEq1 hEq2
        subst hEq1 hEq2
        have hSub := ih hh
        simp only [parseLitSecAux] at hSub
        unfold parseLitSecAux
        rw [Nat.succ_add]
        conv => lhs; unfold parseAigOutsAux
        simp only [hd, hLe, ↓reduceIte, hc]
        rw [parseAigOutsAux_acc_shift (k1 + k2) pos2 (#[].push lit), hSub]
        simp only [Option.map_some, Option.some.injEq]
        exact Prod.ext (Array.ext_iff.mpr (by simp)) rfl

public theorem parseLitSecAux_unsplit {bs : List UInt8} {M k1 k2 pos pEnd : Nat}
    {all : Array UInt32}
    (h : parseLitSecAux bs M (k1 + k2) pos #[] = some (all, pEnd)) :
    ∃ (a1 a2 : Array UInt32) (pMid : Nat),
      parseLitSecAux bs M k1 pos #[] = some (a1, pMid) ∧
      parseLitSecAux bs M k2 pMid #[] = some (a2, pEnd) ∧
      all = a1 ++ a2 := by
  induction k1 generalizing pos all with
  | zero =>
    rw [Nat.zero_add] at h
    exact ⟨#[], all, pos, rfl, h, by simp⟩
  | succ k1 ih =>
    unfold parseLitSecAux at h
    rw [Nat.succ_add] at h
    unfold parseAigOutsAux at h
    rcases hd : parseDec bs pos with _ | ⟨lit, pos1⟩; · simp [hd] at h
    simp only [hd] at h
    split at h
    · cases h
    · rename_i hLe
      rcases hc : parseCh bs pos1 10 with _ | pos2; · simp [hc] at h
      simp only [hc] at h
      rw [parseAigOutsAux_acc_shift (k1 + k2) pos2 (#[].push lit)] at h
      rcases hh : parseAigOutsAux bs M (k1 + k2) pos2 #[] with _ | ⟨tail, pE⟩
      · simp [hh] at h
      simp only [hh, Option.map_some, Option.some.injEq] at h
      have hEq1 := congrArg Prod.fst h
      have hEq2 := congrArg Prod.snd h
      dsimp only at hEq1 hEq2
      subst hEq1 hEq2
      obtain ⟨a1, a2, pMid, h1, h2, hApp⟩ := ih hh
      refine ⟨#[lit] ++ a1, a2, pMid, ?_, h2, ?_⟩
      · unfold parseLitSecAux parseAigOutsAux
        simp only [hd, hLe, ↓reduceIte, hc]
        rw [parseAigOutsAux_acc_shift k1 pos2 (#[].push lit)]
        simp only [parseLitSecAux] at h1
        rw [h1]
        simp only [Option.map_some, Option.some.injEq]
        exact Prod.ext (Array.ext_iff.mpr (by simp)) rfl
      · exact Array.ext_iff.mpr (by simp [hApp])

private theorem list_foldl_add_shift (ys : List Nat) (init : Nat) :
    ys.foldl (· + ·) init = init + ys.foldl (· + ·) 0 := by
  induction ys generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + y), ih y]
    omega

private theorem list_sum_drop_step {xs : List Nat} {idx : Nat} (h : idx < xs.length) :
    (xs.drop idx).foldl (· + ·) 0 = xs[idx] + (xs.drop (idx + 1)).foldl (· + ·) 0 := by
  rw [List.drop_eq_getElem_cons h, List.foldl_cons, Nat.zero_add]
  exact list_foldl_add_shift (xs.drop (idx + 1)) xs[idx]

private theorem parseJusticeLitsAux_of_sum_go {bs : List UInt8} {M : Nat}
    {sizes : Array Nat} :
    ∀ k idx pos pEnd (acc : Array (Array UInt32)) (allLits : Array UInt32),
      k = sizes.size - idx → idx ≤ sizes.size →
      parseLitSecAux bs M ((sizes.toList.drop idx).foldl (· + ·) 0) pos #[] =
        some (allLits, pEnd) →
      ∃ justice,
        parseJusticeLitsAux bs M sizes idx pos acc = some (justice, pEnd) := by
  intro k
  induction k with
  | zero =>
    intro idx pos pEnd acc allLits hk hi hSum
    have hEq : idx = sizes.size := by omega
    subst hEq
    have hDrop : sizes.toList.drop sizes.size = [] := List.drop_of_length_le (by simp)
    rw [hDrop, List.foldl_nil] at hSum
    unfold parseLitSecAux parseAigOutsAux at hSum
    simp only [Option.some.injEq, Prod.mk.injEq] at hSum
    rcases hSum with ⟨rfl, rfl⟩
    unfold parseJusticeLitsAux
    have hn : ¬ sizes.size < sizes.size := Nat.lt_irrefl _
    exact ⟨acc, by simp [hn]⟩
  | succ k ih =>
    intro idx pos pEnd acc allLits hk hi hSum
    have hLt : idx < sizes.size := by omega
    rw [list_sum_drop_step (by simpa using hLt)] at hSum
    obtain ⟨a1, a2, pMid, h1, h2, _⟩ := parseLitSecAux_unsplit hSum
    obtain ⟨justice, hJ⟩ := ih (idx + 1) pMid pEnd (acc.push a1) a2 (by omega) (by omega) h2
    refine ⟨justice, ?_⟩
    unfold parseJusticeLitsAux
    simp only [hLt, ↓reduceDIte]
    simpa [Array.getElem_toList] using h1 ▸ hJ

/-- Equivalence of total justice literal count vs per-justice-section parsing ending offset. -/
public theorem parseJusticeLitsAux_of_sum {bs : List UInt8} {M : Nat}
    {sizes : Array Nat} {p6 p7 : Nat} {allLits : Array UInt32}
    (h : parseLitSecAux bs M (sizes.foldl (· + ·) 0) p6 #[] = some (allLits, p7)) :
    ∃ justice, parseJusticeLitsAux bs M sizes 0 p6 #[] = some (justice, p7) := by
  rw [← Array.foldl_toList] at h
  exact parseJusticeLitsAux_of_sum_go sizes.size 0 p6 p7 #[] allLits rfl (Nat.zero_le _)
    (by simpa using h)

/-- One-step unfolding of `parseLatchesAux` into `parseOneLatch` when `idx < total`. -/
public theorem parseLatchesAux_one_step {bs : List UInt8} {I M total idx pos : Nat}
    {accNxt : Array UInt32} {accRst : Array LatchReset} (hLt : idx < total) :
    parseLatchesAux bs I M total idx pos accNxt accRst =
      match parseOneLatch bs I M idx pos with
      | none => none
      | some (nxt, r, pos') =>
        parseLatchesAux bs I M total (idx + 1) pos' (accNxt.push nxt) (accRst.push r) := by
  conv => lhs; unfold parseLatchesAux
  conv => rhs; unfold parseOneLatch
  simp only [hLt, ↓reduceIte]
  cases hd : parseDec bs pos with
  | none => rfl
  | some p =>
    rcases p with ⟨nxt, pos1⟩
    dsimp only
    by_cases hMax : 2 * M + 1 < nxt.toNat
    · simp [hMax]
    · simp only [hMax, ↓reduceIte]
      by_cases hLen : pos1 < bs.length
      · simp only [hLen, ↓reduceDIte]
        by_cases h10 : bs[pos1] = 10
        · simp [h10]
        · have h10b : (bs[pos1] == 10) = false := beq_false_of_ne h10
          simp only [h10b, Bool.false_eq_true, ↓reduceIte]
          by_cases h32 : bs[pos1] = 32
          · simp only [h32, beq_self_eq_true, ↓reduceIte]
            cases hd2 : parseDec bs (pos1 + 1) with
            | none => simp
            | some p2 =>
              rcases p2 with ⟨rst, pos2⟩
              dsimp only
              cases hc2 : parseCh bs pos2 10 with
              | none => simp
              | some pos3 =>
                dsimp only
                by_cases hr0 : rst = 0
                · simp [hr0]
                · have hr0b : (rst == 0) = false := beq_false_of_ne hr0
                  simp only [hr0b, Bool.false_eq_true, ↓reduceIte]
                  by_cases hr1 : rst = 1
                  · simp [hr1]
                  · have hr1b : (rst == 1) = false := beq_false_of_ne hr1
                    simp only [hr1b, Bool.false_eq_true, ↓reduceIte]
                    by_cases hru : rst.toNat = 2 * (I + 1 + idx)
                    · simp [hru]
                    · have hrub : (rst.toNat == 2 * (I + 1 + idx)) = false :=
                        beq_false_of_ne hru
                      simp [hrub]
          · have h32b : (bs[pos1] == 32) = false := beq_false_of_ne h32
            simp [h32b]
      · simp [hLen]

/-- `parseLatchesAux` result sizes and prefix preservation. -/
public theorem parseLatchesAux_size_prefix {bs : List UInt8} {I M total : Nat} :
    ∀ k idx pos (accNxt : Array UInt32) (accRst : Array LatchReset)
      (ln : Array UInt32) (lr : Array LatchReset) (pEnd : Nat),
      k = total - idx → idx ≤ total →
      accNxt.size = idx → accRst.size = idx →
      parseLatchesAux bs I M total idx pos accNxt accRst = some (ln, lr, pEnd) →
      ln.size = total ∧ lr.size = total ∧
      (∀ t (_ht : t < idx),
        ln.getD t 0 = accNxt.getD t 0 ∧ lr.getD t .undef = accRst.getD t .undef) := by
  intro k
  induction k with
  | zero =>
    intro idx pos accNxt accRst ln lr pEnd hk hi hN hR h
    have hEq : idx = total := by omega
    subst hEq
    unfold parseLatchesAux at h
    have hn : ¬ idx < idx := Nat.lt_irrefl _
    simp only [hn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨hN, hR, fun _ _ => ⟨rfl, rfl⟩⟩
  | succ k ih =>
    intro idx pos accNxt accRst ln lr pEnd hk hi hN hR h
    have hLt : idx < total := by omega
    rw [parseLatchesAux_one_step hLt] at h
    cases ho : parseOneLatch bs I M idx pos with
    | none => simp [ho] at h
    | some p =>
      rcases p with ⟨nxt, r, pos'⟩
      simp only [ho] at h
      obtain ⟨hL1, hL2, hPfx⟩ := ih (idx + 1) pos' (accNxt.push nxt) (accRst.push r) ln lr pEnd
        (by omega) (by omega) (by simp [hN]) (by simp [hR]) h
      refine ⟨hL1, hL2, fun t ht => ?_⟩
      obtain ⟨h1, h2⟩ := hPfx t (by omega)
      have ht1 : t < accNxt.size := by omega
      have ht2 : t < accRst.size := by omega
      have ha1 : accNxt.getD t 0 = accNxt[t] := by simp [Array.getD, ht1]
      have ha2 : accRst.getD t .undef = accRst[t] := by simp [Array.getD, ht2]
      have hp1 : (accNxt.push nxt).getD t 0 = accNxt[t] := by
        simp [Array.getD, Array.size_push, show t < accNxt.size + 1 from by omega,
          Array.getElem_push_lt ht1]
      have hp2 : (accRst.push r).getD t .undef = accRst[t] := by
        simp [Array.getD, Array.size_push, show t < accRst.size + 1 from by omega,
          Array.getElem_push_lt ht2]
      rw [hp1, ← ha1] at h1
      rw [hp2, ← ha2] at h2
      exact ⟨h1, h2⟩

public theorem fd19RstClass_eq_zero_iff (r : LatchReset) :
    fd19RstClass r = 0#32 ↔ r = .zero := by
  cases r <;> decide

public theorem fd19RstClass_eq_one_iff (r : LatchReset) :
    fd19RstClass r = 1#32 ↔ r = .one := by
  cases r <;> decide

public theorem fd19RstClass_le_one_iff (r : LatchReset) :
    fd19RstClass r ≤ 1#32 ↔ ∃ b : Bool, r = LatchReset.ofBool b := by
  cases r with
  | zero =>
    constructor
    · intro _; exact ⟨false, rfl⟩
    · intro _; decide
  | one =>
    constructor
    · intro _; exact ⟨true, rfl⟩
    · intro _; decide
  | undef =>
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨⟨⟩, h⟩ <;> cases h

/-- Equivalence of array-level `Fd19ResetCompatArrays` and `Seq.ResetCompat`. -/
public theorem fd19ResetCompatArrays_iff_resetCompat (g0 g1 : AigerSeq) (rm : RMap) :
    Fd19ResetCompatArrays g0.latchReset g1.latchReset rm g1.L ↔ ResetCompat g0 g1 rm :=
  Iff.rfl

/-- Assemble stage parser results into a complete `parseAiger19` witness with `cons = #[]`. -/
public theorem parseAiger19_of_stages {bs : List UInt8} {hdr : AigerHdr19}
    {p1 p2 p3 p4 p6 p7 p8 p9 : Nat}
    {lnxt outs bad fair : Array UInt32} {lrst : Array LatchReset}
    {jSizes : Array Nat} {justice : Array (Array UInt32)}
    {ands : Array (UInt32 × UInt32)}
    (hHdr : parseAigerHdr19 bs = some (hdr, p1))
    (hC0 : hdr.C = 0)
    (hLat : parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[] = some (lnxt, lrst, p2))
    (hOut : parseAigOutsAux bs hdr.M hdr.O p2 #[] = some (outs, p3))
    (hBad : parseLitSecAux bs hdr.M hdr.B p3 #[] = some (bad, p4))
    (hJSz : parseJusticeSizesAux bs hdr.J p4 #[] = some (jSizes, p6))
    (hJLits : parseJusticeLitsAux bs hdr.M jSizes 0 p6 #[] = some (justice, p7))
    (hFair : parseLitSecAux bs hdr.M hdr.F p7 #[] = some (fair, p8))
    (hAnds : parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p8 #[] = some (ands, p9)) :
    ∃ h : Aiger19,
      parseAiger19 bs = some h ∧
      h.cons.size = 0 ∧
      h.base = {
        I := hdr.I, L := hdr.L, O := hdr.O, A := hdr.A,
        latchNext := lnxt, latchReset := lrst, outs := outs, ands := ands
      } := by
  have hCons : parseLitSecAux bs hdr.M hdr.C p4 #[] = some (#[], p4) := by
    rw [hC0]; rfl
  let g : AigerSeq := {
    I := hdr.I, L := hdr.L, O := hdr.O, A := hdr.A,
    latchNext := lnxt, latchReset := lrst, outs := outs, ands := ands
  }
  let h19 : Aiger19 := {
    base := g, bad := bad, cons := #[], justice := justice, fair := fair, nFields := hdr.nFields
  }
  refine ⟨h19, ?_, rfl, rfl⟩
  unfold parseAiger19
  simp only [bind, Option.bind]
  rw [hHdr]; dsimp only
  rw [hLat]; dsimp only
  rw [hOut]; dsimp only
  rw [hBad]; dsimp only
  rw [hCons]; dsimp only
  rw [hJSz]; dsimp only
  rw [hJLits]; dsimp only
  rw [hFair]; dsimp only
  rw [hAnds]

end LeanQbe.T.Examples.Cec.FrontDoor19.Proofs
