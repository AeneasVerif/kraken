/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.BioPureLift
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.BioIoRules
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Straight-Line Symbolic `CtReach` Block Executor (`XyzzKg1Bio.BlockStep`)

Provides:
1. Fast O(k) halfword-stream decoder `checkHalfSpecs` + `fetchDecode_of_halfSpecs_head`
   (zero ByteArray kernel overhead!).
2. Fast `bioDecode_of_textHalf` and `checkPcsValidPureFast` / `checkLeakValidPure_of_fetch_mem`.
3. Straight-line symbolic executor **`execPureOp`** / **`execPureBlock`** over
   `(RegFile 32 × (Fin 65 → BitVec 32))` and its single soundness theorem
   **`ctReach_of_execPureBlock`**, stepping arbitrary straight-line RV32IMC + Zmmul +
   stack/rodata load/store blocks directly into `StepKit.CtReach`
     (`byteStepCT` / `CtProfile.bao1x`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Fast O(k) Halfword-Stream Fetch & Pure-Leak Certificates -/

/-- Check a contiguous list of `(sz, ins)` against a halfword stream `hs` (O(k), zero ByteArray). -/
noncomputable def checkHalfStream : List (BitVec 16) → List (Nat × Instr) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | lo :: rest, (2, ins) :: more =>
    !(lo.extractLsb' 0 2 == 3#2) &&
    decide (decode16 .RV32 lo = some ins) &&
    checkHalfStream rest more
  | lo :: hi :: rest, (4, ins) :: more =>
    (lo.extractLsb' 0 2 == 3#2) &&
    decide (decode32 .RV32 ((hi ++ lo).cast (by decide)) = some ins) &&
    checkHalfStream rest more
  | _, _ => false

/-- Check `(sz, ins)` list starting at byte offset `pc = 2 * i` in `textHalfwords`. -/
noncomputable def checkHalfSpecs (pc : Nat) (specs : List (Nat × Instr)) : Bool :=
  checkHalfStream (p256_1core_xyzz_kg.textHalfwords.drop (pc / 2)) specs

private theorem checkHalfStream_cons_sz :
    ∀ {hs : List (BitVec 16)} {sz : Nat} {ins : Instr} {rest : List (Nat × Instr)},
      checkHalfStream hs ((sz, ins) :: rest) = true → hs ≠ [] ∧ (sz = 2 ∨ sz = 4)
  | [], _, _, _, h => by simp [checkHalfStream] at h
  | _ :: _, 2, _, _, _ => ⟨List.cons_ne_nil _ _, Or.inl rfl⟩
  | _ :: _ :: _, 4, _, _, _ => ⟨List.cons_ne_nil _ _, Or.inr rfl⟩
  | [_], 4, _, _, h => by simp [checkHalfStream] at h
  | _ :: _, 0, _, _, h => by cases ‹List (BitVec 16)› <;> simp [checkHalfStream] at h
  | _ :: _, 1, _, _, h => by cases ‹List (BitVec 16)› <;> simp [checkHalfStream] at h
  | _ :: _, 3, _, _, h => by cases ‹List (BitVec 16)› <;> simp [checkHalfStream] at h
  | _ :: _, _ + 5, _, _, h => by cases ‹List (BitVec 16)› <;> simp [checkHalfStream] at h

theorem fetchDecode_of_halfSpecs_head {pc sz : Nat} {ins : Instr} {rest : List (Nat × Instr)}
    (hev : pc % 2 = 0) (hfit : pc + sz ≤ 2780)
    (h : checkHalfSpecs pc ((sz, ins) :: rest) = true) :
    fetchDecode Config.rv32imc xyzzKgTextImg 0#32 (Int64.ofNat pc) = some (sz, ins) ∧
      checkHalfSpecs (pc + sz) rest = true := by
  have hlen := textHalfs_length
  have hszImg := xyzzKgTextImg_size
  obtain ⟨hne, hsz24⟩ := checkHalfStream_cons_sz h
  have hi : pc / 2 < 1390 := by
    by_cases hlt : pc / 2 < p256_1core_xyzz_kg.textHalfwords.length
    · omega
    · exact absurd (List.drop_eq_nil_of_le (by omega)) hne
  have hpcEq : 2 * (pc / 2) = pc := by omega
  have hdrop : p256_1core_xyzz_kg.textHalfwords.drop (pc / 2) =
      textHalfAt (pc / 2) :: p256_1core_xyzz_kg.textHalfwords.drop (pc / 2 + 1) := by
    rw [List.drop_eq_getElem_cons (by rw [hlen]; exact hi)]
    simp [textHalfAt, hlen, hi]
  unfold checkHalfSpecs at h ⊢
  rw [hdrop] at h
  have h64 : (Int64.ofNat pc).toUInt64.toNat = pc := by
    simp [Nat.mod_eq_of_lt (by omega : pc < 2 ^ 64)]
  have hin : pcInImage 0#32 xyzzKgTextImg.size (Int64.ofNat pc) := by
    refine ⟨by rw [hszImg]; decide, by rw [h64]; simp, by rw [hszImg, h64]; simp; omega⟩
  have hru16 : readU16LE xyzzKgTextImg pc = textHalfAt (pc / 2) := by
    have h1 := textHalfAt_eq_readU16 hi; rwa [hpcEq] at h1
  rcases hsz24 with rfl | rfl
  · simp only [checkHalfStream, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    have hdrop2 : (pc + 2) / 2 = pc / 2 + 1 := by omega
    rw [hdrop2]
    refine ⟨?_, h.2⟩
    unfold fetchDecode
    rw [ite_eq_left hin]
    have hal : (Int64.ofNat pc).toUInt64.toNat % Config.rv32imc.ialign = 0 := by
      rw [h64]; exact hev
    rw [ite_eq_left hal]
    have hsub : (Int64.ofNat pc).toUInt64.toNat - (0#32 : BitVec 32).toNat = pc := by
      rw [h64]; simp
    rw [hsub, ite_eq_left (by omega : pc + 2 ≤ xyzzKgTextImg.size), hru16,
      ite_eq_right (by simp [h.1.1])]
    dsimp only [Config.rv32imc]
    rw [h.1.2]; rfl
  · have hi1 : pc / 2 + 1 < 1390 := by omega
    have hdrop1 : p256_1core_xyzz_kg.textHalfwords.drop (pc / 2 + 1) =
        textHalfAt (pc / 2 + 1) :: p256_1core_xyzz_kg.textHalfwords.drop (pc / 2 + 2) := by
      rw [List.drop_eq_getElem_cons (by rw [hlen]; exact hi1)]
      simp [textHalfAt, hlen, hi1]
    rw [hdrop1] at h
    simp only [checkHalfStream, Bool.and_eq_true, decide_eq_true_eq] at h
    have hdrop4 : (pc + 4) / 2 = pc / 2 + 2 := by omega
    rw [hdrop4]
    refine ⟨?_, h.2⟩
    have hru32 : readU32LE xyzzKgTextImg pc =
        (textHalfAt (pc / 2 + 1) ++ textHalfAt (pc / 2)).cast (by decide) := by
      have h1 := textWordAt_eq_readU32 hi1; rwa [hpcEq] at h1
    unfold fetchDecode
    rw [ite_eq_left hin]
    have hal : (Int64.ofNat pc).toUInt64.toNat % Config.rv32imc.ialign = 0 := by
      rw [h64]; exact hev
    rw [ite_eq_left hal]
    have hsub : (Int64.ofNat pc).toUInt64.toNat - (0#32 : BitVec 32).toNat = pc := by
      rw [h64]; simp
    rw [hsub, ite_eq_left (by omega : pc + 2 ≤ xyzzKgTextImg.size), hru16,
      ite_eq_left h.1.1, ite_eq_left (by omega : pc + 4 ≤ xyzzKgTextImg.size), hru32]
    dsimp only [Config.rv32imc, Config.hasExt32]
    rw [h.1.2]; rfl

/-- Fast 1-step `bioDecode` certificate via `textHalfAt` (zero ByteArray reduction!). -/
theorem bioDecode_of_textHalf {pc : Nat} {d : DecodedBioInstr}
    (hlt : pc + 4 ≤ 2780) (hev : pc % 2 = 0)
    (hdec : bioDecode (textHalfAt (pc / 2))
      ((textHalfAt (pc / 2 + 1) ++ textHalfAt (pc / 2)).cast (by decide)) = some d) :
    bioDecode (readU16LE xyzzKgTextImg pc)
      (if pc + 4 ≤ xyzzKgTextImg.size then readU32LE xyzzKgTextImg pc
       else 0#16 ++ readU16LE xyzzKgTextImg pc) = some d := by
  have hsz := xyzzKgTextImg_size
  have hi : pc / 2 < 1390 := by omega
  have hi1 : pc / 2 + 1 < 1390 := by omega
  have hpcEq : 2 * (pc / 2) = pc := by omega
  have h16 : readU16LE xyzzKgTextImg pc = textHalfAt (pc / 2) := by
    have h := textHalfAt_eq_readU16 hi; rwa [hpcEq] at h
  have h32 : readU32LE xyzzKgTextImg pc =
      (textHalfAt (pc / 2 + 1) ++ textHalfAt (pc / 2)).cast (by decide) := by
    have h := textWordAt_eq_readU32 hi1; rwa [hpcEq] at h
  rw [ite_eq_left (by omega : pc + 4 ≤ xyzzKgTextImg.size), h16, h32]
  exact hdec

/-- Fast `checkPcPure` via `textHalfAt` (zero ByteArray reduction!). -/
theorem checkPcPure_of_textHalf {pc : Nat} (hlt : pc + 4 ≤ 2780) (hev : pc % 2 = 0)
    (hp : (match bioDecode (textHalfAt (pc / 2))
        ((textHalfAt (pc / 2 + 1) ++ textHalfAt (pc / 2)).cast (by decide)) with
      | some d => isPureRv32eScratchBioInstr d
      | none => false) = true) :
    checkPcPure pc = true := by
  have hsz := xyzzKgTextImg_size
  have hi : pc / 2 < 1390 := by omega
  have hi1 : pc / 2 + 1 < 1390 := by omega
  have hpcEq : 2 * (pc / 2) = pc := by omega
  have h16 : readU16LE xyzzKgTextImg pc = textHalfAt (pc / 2) := by
    have h := textHalfAt_eq_readU16 hi; rwa [hpcEq] at h
  have h32 : readU32LE xyzzKgTextImg pc =
      (textHalfAt (pc / 2 + 1) ++ textHalfAt (pc / 2)).cast (by decide) := by
    have h := textWordAt_eq_readU32 hi1; rwa [hpcEq] at h
  have hcond : (pc % 2 != 0 || pc + 2 > 2780) = false := by
    simp [hev, show ¬ (pc + 2 > 2780) by omega]
  unfold checkPcPure
  rw [hsz, hcond, ite_eq_right Bool.false_ne_true]
  dsimp only
  rw [ite_eq_left (by omega : pc + 4 ≤ 2780), h16, h32]
  cases hd : bioDecode (textHalfAt (pc / 2))
      ((textHalfAt (pc / 2 + 1) ++ textHalfAt (pc / 2)).cast (by decide)) <;>
    (rw [hd] at hp; exact hp)

/-- Sorted list of all 322 upper-halfword indices of 32-bit instructions in `.text`. -/
noncomputable def xyzzKgInvalidHalfs : List Nat :=
  [1, 7, 13, 21, 23, 25, 30, 32, 34, 38, 40, 108, 193, 197, 199, 201, 203, 205, 207, 209,
   211, 213, 215, 217, 219, 221, 225, 227, 229, 231, 235, 237, 241, 245, 247, 249, 251,
   253, 255, 257, 259, 261, 263, 265, 267, 271, 273, 275, 277, 281, 303, 305, 307, 309,
   311, 313, 315, 319, 321, 323, 325, 327, 329, 333, 335, 337, 341, 345, 347, 349, 351,
   353, 357, 361, 363, 367, 369, 373, 375, 379, 381, 385, 387, 391, 393, 395, 399, 401,
   403, 405, 409, 413, 415, 419, 421, 425, 427, 431, 433, 437, 439, 443, 445, 447, 451,
   453, 455, 457, 461, 465, 467, 471, 473, 477, 479, 483, 485, 489, 491, 495, 497, 505,
   507, 509, 511, 515, 519, 521, 525, 527, 531, 533, 537, 539, 543, 545, 549, 551, 553,
   557, 559, 563, 565, 567, 569, 571, 575, 577, 579, 581, 585, 587, 589, 591, 593, 595,
   599, 603, 605, 607, 609, 611, 613, 617, 619, 625, 627, 629, 633, 637, 639, 643, 647,
   651, 655, 657, 661, 665, 669, 673, 677, 679, 685, 687, 707, 709, 711, 713, 721, 723,
   737, 739, 743, 745, 747, 749, 751, 755, 757, 759, 761, 763, 767, 769, 771, 773, 775,
   779, 781, 783, 785, 787, 791, 793, 795, 797, 799, 803, 805, 807, 809, 811, 815, 817,
   819, 821, 823, 825, 831, 847, 853, 859, 865, 875, 877, 879, 881, 883, 887, 889, 891,
   900, 917, 921, 923, 925, 927, 936, 938, 940, 956, 973, 977, 1069, 1071, 1075, 1078,
   1082, 1086, 1089, 1107, 1111, 1177, 1179, 1185, 1191, 1197, 1199, 1205, 1207, 1209,
   1211, 1213, 1225, 1229, 1235, 1237, 1239, 1241, 1243, 1247, 1249, 1251, 1253, 1262,
   1264, 1266, 1268, 1272, 1276, 1278, 1288, 1292, 1294, 1299, 1301, 1303, 1305, 1307,
   1310, 1313, 1319, 1321, 1324, 1334, 1336, 1340, 1343, 1345, 1347, 1350, 1352, 1356,
   1358, 1360, 1363, 1365, 1368, 1371, 1374, 1376, 1379]

/-- Sorted list of all 108 non-pure (BIO IO / halt) instruction halfword indices in `.text`. -/
noncomputable def xyzzKgNonPureHalfs : List Nat :=
  [42, 103, 109, 110, 111, 112, 121, 122, 154, 172, 184, 286, 287, 288, 289, 291, 292,
   293, 294, 295, 296, 297, 298, 312, 316, 350, 355, 402, 407, 454, 459, 508, 513, 560,
   561, 562, 564, 568, 573, 578, 583, 588, 600, 602, 622, 644, 662, 674, 682, 683, 691,
   692, 693, 694, 695, 696, 697, 698, 699, 700, 714, 725, 726, 727, 728, 729, 730, 731,
   732, 893, 904, 918, 919, 932, 967, 970, 974, 975, 978, 979, 980, 984, 985, 989, 1000,
   1023, 1095, 1101, 1102, 1103, 1105, 1114, 1117, 1120, 1121, 1122, 1123, 1124, 1126,
   1127, 1134, 1141, 1145, 1151, 1161, 1162, 1168, 1170]

/-- Single-pass O(N) checker certifying both `isValidHalf` (for all `t ∉ inv`) and pure RV32IMC +
`{x26, x27}` decoding (for all `t ∉ inv` and `t ∉ bad`) across all 1,390 halfwords of `.text`. -/
noncomputable def checkAllBoundsPure (i : Nat) : List (BitVec 16) → List Nat → List Nat → Bool
  | [], _, _ => true
  | [lo], _, bad =>
    let skip := match bad with | b :: _ => i == b | [] => false
    if skip then true
    else
      match bioDecode lo (0#16 ++ lo) with
      | some d => isPureRv32eScratchBioInstr d
      | none => false
  | lo :: hi :: rest, inv, bad =>
    let is32 := lo.extractLsb' 0 2 == 3#2
    let (skip, bad') := match bad with
      | b :: bs => if i == b then (true, bs) else (false, bad)
      | [] => (false, [])
    let ok := if skip then true else
      match bioDecode lo ((hi ++ lo).cast (by decide)) with
      | some d => isPureRv32eScratchBioInstr d
      | none => false
    if is32 then
      match inv with
      | u :: inv' => (u == i + 1) && ok && checkAllBoundsPure (i + 2) rest inv' bad'
      | [] => false
    else
      ok && checkAllBoundsPure (i + 1) (hi :: rest) inv bad'

theorem xyzzKg_allBoundsPure_ok :
    checkAllBoundsPure 0 p256_1core_xyzz_kg.textHalfwords xyzzKgInvalidHalfs xyzzKgNonPureHalfs =
      true := by decide +kernel

private theorem checkAllBoundsPure_sound (i : Nat) (hs : List (BitVec 16)) (inv bad : List Nat)
    (h : checkAllBoundsPure i hs inv bad = true) :
    ∀ (t : Nat), i ≤ t → t < i + hs.length → t ∉ inv →
      isValidHalfAux i hs t = true ∧
      (t ∉ bad →
        match hs.drop (t - i) with
        | lo :: hi :: _ =>
          (match bioDecode lo ((hi ++ lo).cast (by decide)) with
           | some d => isPureRv32eScratchBioInstr d
           | none => false) = true
        | [lo] =>
          (match bioDecode lo (0#16 ++ lo) with
           | some d => isPureRv32eScratchBioInstr d
           | none => false) = true
        | [] => True) := by
  induction hn : hs.length using Nat.strongRecOn generalizing hs i inv bad with
  | ind n ih =>
    cases hs with
    | nil => intro t _ hlt; simp only [List.length_nil] at hn; omega
    | cons lo tl =>
      cases tl with
      | nil =>
        intro t hle hlt _
        have ht : t = i := by simp only [List.length_cons, List.length_nil] at hn; omega
        subst ht
        refine ⟨by simp [isValidHalfAux], fun hnb => ?_⟩
        simp only [Nat.sub_self, List.drop_zero]
        unfold checkAllBoundsPure at h; dsimp only at h
        cases bad with
        | nil => exact h
        | cons b bs =>
          dsimp only at h
          have hne : (t == b) = false :=
            beq_false_of_ne (fun heq => hnb (heq ▸ List.mem_cons_self ..))
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at h; exact h
      | cons hi rest =>
        intro t hle hlt hni
        unfold checkAllBoundsPure at h
        dsimp only at h
        have hstep : ∀ (inv0 : List Nat) (skip : Bool) (bad' : List Nat),
            (skip = true → i ∈ bad) →
            (∀ x, x ≠ i → x ∉ bad → x ∉ bad') →
            (if (lo.extractLsb' 0 2 == 3#2) = true then
              match inv0 with
              | u :: inv' =>
                (u == i + 1) && (if skip = true then true else
                  match bioDecode lo ((hi ++ lo).cast (by decide)) with
                  | some d => isPureRv32eScratchBioInstr d | none => false) &&
                checkAllBoundsPure (i + 2) rest inv' bad'
              | [] => false
            else
              (if skip = true then true else
                match bioDecode lo ((hi ++ lo).cast (by decide)) with
                | some d => isPureRv32eScratchBioInstr d | none => false) &&
              checkAllBoundsPure (i + 1) (hi :: rest) inv0 bad') = true →
            t ∉ inv0 →
            isValidHalfAux i (lo :: hi :: rest) t = true ∧
            (t ∉ bad →
              match (lo :: hi :: rest).drop (t - i) with
              | lo' :: hi' :: _ =>
                (match bioDecode lo' ((hi' ++ lo').cast (by decide)) with
                 | some d => isPureRv32eScratchBioInstr d | none => false) = true
              | [lo'] =>
                (match bioDecode lo' (0#16 ++ lo') with
                 | some d => isPureRv32eScratchBioInstr d | none => false) = true
              | [] => True) := by
          intro inv0 skip bad' hsk hnb' h' hni0
          by_cases h32 : (lo.extractLsb' 0 2 == 3#2) = true
          · rw [ite_eq_left h32] at h'
            cases inv0 with
            | nil => cases h'
            | cons u inv' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h'
              rcases h' with ⟨⟨hu, hok⟩, hrest⟩
              by_cases hti : t = i
              · subst hti
                refine ⟨by simp [isValidHalfAux], fun hnb => ?_⟩
                simp only [Nat.sub_self, List.drop_zero]
                cases skip
                · exact hok
                · exact absurd (hsk rfl) hnb
              · have hti1 : t ≠ i + 1 := fun heq => hni0 (heq ▸ hu ▸ List.mem_cons_self ..)
                have hni' : t ∉ inv' := fun hmem => hni0 (List.mem_cons_of_mem _ hmem)
                have hlt' : t < i + 2 + rest.length := by
                  simp only [List.length_cons] at hn; omega
                have hsub := ih rest.length (by simp only [List.length_cons] at hn; omega)
                  (i + 2) rest inv' bad' hrest rfl t (by omega) hlt' hni'
                refine ⟨?_, fun hnb => ?_⟩
                · unfold isValidHalfAux
                  rw [ite_eq_right (by simp [Ne.symm hti]), ite_eq_left h32]
                  exact hsub.1
                · have hdrop : (lo :: hi :: rest).drop (t - i) = rest.drop (t - (i + 2)) := by
                    have hk : t - i = (t - (i + 2)) + 2 := by omega
                    rw [hk]; rfl
                  rw [hdrop]; exact hsub.2 (hnb' t hti hnb)
          · rw [ite_eq_right h32] at h'
            simp only [Bool.and_eq_true] at h'
            rcases h' with ⟨hok, hrest⟩
            by_cases hti : t = i
            · subst hti
              refine ⟨by simp [isValidHalfAux], fun hnb => ?_⟩
              simp only [Nat.sub_self, List.drop_zero]
              cases skip
              · exact hok
              · exact absurd (hsk rfl) hnb
            · have hlt' : t < i + 1 + (hi :: rest).length := by
                simp only [List.length_cons] at hn ⊢; omega
              have hsub := ih (hi :: rest).length (by simp only [List.length_cons] at hn ⊢; omega)
                (i + 1) (hi :: rest) inv0 bad' hrest rfl t (by omega) hlt' hni0
              refine ⟨?_, fun hnb => ?_⟩
              · unfold isValidHalfAux
                rw [ite_eq_right (by simp [Ne.symm hti]), ite_eq_right h32]
                exact hsub.1
              · have hdrop : (lo :: hi :: rest).drop (t - i) = (hi :: rest).drop (t - (i + 1)) := by
                  have hk : t - i = (t - (i + 1)) + 1 := by omega
                  rw [hk]; rfl
                rw [hdrop]; exact hsub.2 (hnb' t hti hnb)
        cases bad with
        | nil => exact hstep inv false [] (by intro h0; cases h0) (fun _ _ hx => hx) h hni
        | cons b bs =>
          dsimp only at h
          by_cases hib : i = b
          · subst hib; simp only [beq_self_eq_true, ↓reduceIte] at h
            exact hstep inv true bs (fun _ => List.mem_cons_self ..)
              (fun x _ hx hm => hx (List.mem_cons_of_mem _ hm)) h hni
          · simp only [beq_false_of_ne hib, Bool.false_eq_true, ↓reduceIte] at h
            exact hstep inv false (b :: bs) (by intro h0; cases h0) (fun _ _ hx => hx) h hni

/-- O(1) proof of `isValidHalf t = true` from `t < 1390` and `t ∉ xyzzKgInvalidHalfs`! -/
theorem isValidHalf_of_not_invalid {t : Nat} (hlt : t < 1390)
    (hni : xyzzKgInvalidHalfs.contains t = false) : isValidHalf t = true := by
  have hmem : t ∉ xyzzKgInvalidHalfs := by
    intro hm; have := List.contains_iff_mem.mpr hm; rw [hni] at this; cases this
  exact (checkAllBoundsPure_sound 0 p256_1core_xyzz_kg.textHalfwords
    xyzzKgInvalidHalfs xyzzKgNonPureHalfs xyzzKg_allBoundsPure_ok t (Nat.zero_le _)
    (by rw [textHalfs_length]; omega) hmem).1

/-- O(1) proof of `checkPcPure pc = true ∧ isValidHalf (pc / 2) = true` from pure `Nat` list
membership (ZERO `textHalfwords` traversal at call sites!). -/
theorem checkPcPure_and_valid_of_fast {pc : Nat} (hlt : pc < 2780) (hev : pc % 2 = 0)
    (hni : xyzzKgInvalidHalfs.contains (pc / 2) = false)
    (hnp : xyzzKgNonPureHalfs.contains (pc / 2) = false) :
    checkPcPure pc = true ∧ isValidHalf (pc / 2) = true := by
  have hmemI : pc / 2 ∉ xyzzKgInvalidHalfs := by
    intro hm; have := List.contains_iff_mem.mpr hm; rw [hni] at this; cases this
  have hmemB : pc / 2 ∉ xyzzKgNonPureHalfs := by
    intro hm; have := List.contains_iff_mem.mpr hm; rw [hnp] at this; cases this
  have hlen := textHalfs_length
  have hres := checkAllBoundsPure_sound 0 p256_1core_xyzz_kg.textHalfwords
    xyzzKgInvalidHalfs xyzzKgNonPureHalfs xyzzKg_allBoundsPure_ok (pc / 2) (Nat.zero_le _)
    (by rw [hlen]; omega) hmemI
  refine ⟨?_, hres.1⟩
  have hp := hres.2 hmemB
  simp only [Nat.sub_zero] at hp
  have hi : pc / 2 < 1390 := by omega
  have hdrop : p256_1core_xyzz_kg.textHalfwords.drop (pc / 2) =
      textHalfAt (pc / 2) :: p256_1core_xyzz_kg.textHalfwords.drop (pc / 2 + 1) := by
    rw [List.drop_eq_getElem_cons (by rw [hlen]; exact hi)]
    simp [textHalfAt, hlen, hi]
  by_cases h4 : pc + 4 ≤ 2780
  · have hi1 : pc / 2 + 1 < 1390 := by omega
    have hdrop1 : p256_1core_xyzz_kg.textHalfwords.drop (pc / 2 + 1) =
        textHalfAt (pc / 2 + 1) :: p256_1core_xyzz_kg.textHalfwords.drop (pc / 2 + 2) := by
      rw [List.drop_eq_getElem_cons (by rw [hlen]; exact hi1)]
      simp [textHalfAt, hlen, hi1]
    rw [hdrop, hdrop1] at hp; dsimp only at hp
    cases hd : bioDecode (textHalfAt (pc / 2))
        ((textHalfAt (pc / 2 + 1) ++ textHalfAt (pc / 2)).cast (by decide)) with
    | none => rw [hd] at hp; cases hp
    | some d =>
      rw [hd] at hp
      exact checkPcPure_of_textHalf h4 hev (by rw [hd]; exact hp)
  · have hpcEnd : pc = 2778 := by omega
    subst hpcEnd
    have hdropNil : p256_1core_xyzz_kg.textHalfwords.drop (2778 / 2 + 1) = [] :=
      List.drop_eq_nil_of_le (by rw [hlen]; decide)
    rw [hdrop, hdropNil] at hp; dsimp only at hp
    have hsz := xyzzKgTextImg_size
    have h16 : readU16LE xyzzKgTextImg 2778 = textHalfAt 1389 := by
      have h := textHalfAt_eq_readU16 (i := 1389) (by decide); exact h
    unfold checkPcPure
    rw [hsz, show (2778 % 2 != 0 || 2778 + 2 > 2780) = false by decide,
      ite_eq_right Bool.false_ne_true]
    dsimp only
    rw [ite_eq_right (by decide : ¬ (2778 + 4 ≤ 2780)), h16]
    cases hd : bioDecode (textHalfAt 1389) (0#16 ++ textHalfAt 1389) <;>
      (rw [hd] at hp; exact hp)

/-- Instant O(1)-per-PC check that every PC in `pcs` is a valid-boundary pure RV32IMC + `{x26, x27}`
instruction (pure `Nat` list check, ZERO `textHalfwords` traversal!). -/
noncomputable def checkPcsValidPureFast (pcs : List Nat) : Bool :=
  pcs.all fun pc =>
    decide (pc % 2 = 0 ∧ pc < 2780) &&
    !xyzzKgInvalidHalfs.contains (pc / 2) &&
    !xyzzKgNonPureHalfs.contains (pc / 2)

theorem checkLeakValidPure_of_fetch_mem {L : LeakTrace 32} {pcs : List Nat}
    (hpcs : checkPcsValidPureFast pcs = true)
    (hL : ∀ e ∈ L, match e with
      | .fetch pc _ => pc.toNat ∈ pcs
      | .store a _ => 0x0efc ≤ a.toNat ∧ a.toNat < 0x1000
      | _ => True) :
    checkLeakValidPure L = true := by
  induction L with
  | nil => rfl
  | cons e rest ih =>
    have h1 := hL e (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    cases e with
    | fetch pc sz =>
      have hchk := List.all_eq_true.mp hpcs pc.toNat h1
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
      have hboth := checkPcPure_and_valid_of_fast hchk.1.1.2 hchk.1.1.1 hchk.1.2 hchk.2
      unfold checkLeakValidPure
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨hboth, hrest⟩
    | store a mw =>
      unfold checkLeakValidPure
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h1, hrest⟩
    | load _ _ | branch _ | jump | execPc _ | jalr _ | varOp _ | varShift _
    | fence | fenceI | atomic _ | sc _ | csr _ | mret | wfi | cflush => exact hrest

/-- Fast 1-line kernel check for any BIO IO instruction at `pc` with expected `(sz, op)`. -/
noncomputable def checkBioIoOp (pc sz : Nat) (op : Operation) : Bool :=
  decide (pc % 2 = 0 ∧ pc + 4 ≤ 2780) && !xyzzKgInvalidHalfs.contains (pc / 2) &&
  match p256_1core_xyzz_kg.textHalfwords.drop (pc / 2) with
  | lo :: hi :: _ =>
    match bioDecode lo ((hi ++ lo).cast (by decide)) with
    | some d => decide (d.size = sz ∧ d.instr.op = op) && bioWellFormedInstr d
    | none => false
  | _ => false

theorem bioIoOp_of_check {pc sz : Nat} {op : Operation} (h : checkBioIoOp pc sz op = true) :
    isValidHalf (pc / 2) = true ∧
    ∃ d : DecodedBioInstr,
      bioDecode (readU16LE xyzzKgTextImg pc)
        (if pc + 4 ≤ xyzzKgTextImg.size then readU32LE xyzzKgTextImg pc
         else 0#16 ++ readU16LE xyzzKgTextImg pc) = some d ∧
      d.size = sz ∧ d.instr.op = op ∧ bioWellFormedInstr d = true := by
  unfold checkBioIoOp at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨hev, hlt⟩, hni⟩, hdec⟩ := h
  have hlen := textHalfs_length
  have hi : pc / 2 < 1390 := by omega
  have hi1 : pc / 2 + 1 < 1390 := by omega
  have hdrop : p256_1core_xyzz_kg.textHalfwords.drop (pc / 2) =
      textHalfAt (pc / 2) :: textHalfAt (pc / 2 + 1) ::
        p256_1core_xyzz_kg.textHalfwords.drop (pc / 2 + 2) := by
    rw [List.drop_eq_getElem_cons (by rw [hlen]; exact hi),
      List.drop_eq_getElem_cons (by rw [hlen]; exact hi1)]
    simp [textHalfAt, hlen, hi, hi1]
  rw [hdrop] at hdec; dsimp only at hdec
  cases hd : bioDecode (textHalfAt (pc / 2))
      ((textHalfAt (pc / 2 + 1) ++ textHalfAt (pc / 2)).cast (by decide)) with
  | none => rw [hd] at hdec; simp at hdec
  | some d =>
    rw [hd] at hdec
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdec
    exact ⟨isValidHalf_of_not_invalid hi hni, d, bioDecode_of_textHalf hlt hev hd,
      hdec.1.1, hdec.1.2, hdec.2⟩

/-! ## 2. Straight-Line Symbolic `CtReach` Block Executor -/

/-- Symbolic 1-step evaluator for straight-line pure RV32IMC + Zmmul + aligned word `LW`/`SW`
over `(RegFile 32 × (Fin 65 → BitVec 32))`. -/
noncomputable def execPureOp (regs : RegFile 32) (st : Fin 65 → BitVec 32)
    (pc sz : Nat) (op : Operation) :
    Option (RegFile 32 × (Fin 65 → BitVec 32) × LeakTrace 32) :=
  let f := [LeakEvent.fetch (BitVec.ofNat 32 pc) sz]
  match op with
  | .ADD rd r1 r2 => some (regs.set rd (regs.get r1 + regs.get r2), st, f)
  | .SUB rd r1 r2 => some (regs.set rd (regs.get r1 - regs.get r2), st, f)
  | .XOR rd r1 r2 => some (regs.set rd (regs.get r1 ^^^ regs.get r2), st, f)
  | .OR rd r1 r2 => some (regs.set rd (regs.get r1 ||| regs.get r2), st, f)
  | .AND rd r1 r2 => some (regs.set rd (regs.get r1 &&& regs.get r2), st, f)
  | .SLTU rd r1 r2 =>
    some (regs.set rd (if BitVec.ult (regs.get r1) (regs.get r2) then 1#32 else 0#32), st, f)
  | .SLL rd r1 r2 =>
    some (regs.set rd (regs.get r1 <<< ((regs.get r2).toNat % 32)), st, f)
  | .SRL rd r1 r2 =>
    some (regs.set rd ((regs.get r1).ushiftRight ((regs.get r2).toNat % 32)), st, f)
  | .SRA rd r1 r2 =>
    some (regs.set rd (BitVec.sshiftRight (regs.get r1) ((regs.get r2).toNat % 32)), st, f)
  | .MUL rd r1 r2 => some (regs.set rd (regs.get r1 * regs.get r2), st, f)
  | .MULH rd r1 r2 =>
    some (regs.set rd (BitVec.extractLsb' 32 32
      ((regs.get r1).signExtend 64 * (regs.get r2).signExtend 64)), st, f)
  | .MULHSU rd r1 r2 =>
    some (regs.set rd (BitVec.extractLsb' 32 32
      ((regs.get r1).signExtend 64 * (regs.get r2).zeroExtend 64)), st, f)
  | .MULHU rd r1 r2 =>
    some (regs.set rd (BitVec.extractLsb' 32 32
      ((regs.get r1).zeroExtend 64 * (regs.get r2).zeroExtend 64)), st, f)
  | .ADDI rd r1 (.int64 imm) =>
    some (regs.set rd (regs.get r1 + imm.toBitVec.setWidth 32), st, f)
  | .LUI rd (.int64 imm) =>
    some (regs.set rd (imm.toBitVec.setWidth 32 <<< 12), st, f)
  | .ANDI rd r1 (.int64 imm) =>
    some (regs.set rd (regs.get r1 &&& imm.toBitVec.setWidth 32), st, f)
  | .ORI rd r1 (.int64 imm) =>
    some (regs.set rd (regs.get r1 ||| imm.toBitVec.setWidth 32), st, f)
  | .XORI rd r1 (.int64 imm) =>
    some (regs.set rd (regs.get r1 ^^^ imm.toBitVec.setWidth 32), st, f)
  | .SLTIU rd r1 (.int64 imm) =>
    some (regs.set rd (if BitVec.ult (regs.get r1) (imm.toBitVec.setWidth 32) then 1#32 else 0#32),
      st, f)
  | .SLLI rd r1 sh =>
    if sh < 32 then some (regs.set rd (regs.get r1 <<< sh), st, f) else none
  | .SRLI rd r1 sh =>
    if sh < 32 then some (regs.set rd ((regs.get r1).ushiftRight sh), st, f) else none
  | .SRAI rd r1 sh =>
    if sh < 32 then some (regs.set rd (BitVec.sshiftRight (regs.get r1) sh), st, f) else none
  | .LW rd { base := base, offset := .int64 off } =>
    let a := regs.get base + off.toBitVec.setWidth 32
    if hst : 0x0efc ≤ a.toNat ∧ a.toNat < 0x1000 ∧ a.toNat % 4 = 0 then
      let idx : Fin 65 := ⟨(a.toNat - 0x0efc) / 4, by omega⟩
      some (regs.set rd (st idx), st, f ++ [.load a .W32])
    else if hro : 0x0adc ≤ a.toNat ∧ a.toNat < 0x0efc ∧ a.toNat % 4 = 0 then
      let idx : Fin 264 := ⟨(a.toNat - 0x0adc) / 4, by omega⟩
      some (regs.set rd (xyzzKgRodataWords[idx.val]'(by
        rw [xyzzKgRodataWords_length]; exact idx.isLt)), st, f ++ [.load a .W32])
    else none
  | .SW rs2 { base := base, offset := .int64 off } =>
    let a := regs.get base + off.toBitVec.setWidth 32
    if hst : 0x0efc ≤ a.toNat ∧ a.toNat < 0x1000 ∧ a.toNat % 4 = 0 then
      let idx : Fin 65 := ⟨(a.toNat - 0x0efc) / 4, by omega⟩
      some (regs, stackSet st idx (regs.get rs2), f ++ [.store a .W32])
    else none
  | _ => none

/-- Multi-step straight-line symbolic executor over a list of `(sz, Instr)`. -/
noncomputable def execPureBlock (regs : RegFile 32) (st : Fin 65 → BitVec 32)
    (pc : Nat) : List (Nat × Instr) →
    Option (RegFile 32 × (Fin 65 → BitVec 32) × LeakTrace 32)
  | [] => some (regs, st, [])
  | (sz, ins) :: rest =>
    match execPureOp regs st pc sz ins.op with
    | none => none
    | some (regs₁, st₁, L₁) =>
      match execPureBlock regs₁ st₁ (pc + sz) rest with
      | none => none
      | some (regs₂, st₂, L₂) => some (regs₂, st₂, L₁ ++ L₂)

theorem ctReach_of_execPureOp {regs regs' : RegFile 32} {st st' : Fin 65 → BitVec 32}
    {csrs : CsrFile 32} {pc sz : Nat} {op : Operation} {L : LeakTrace 32}
    (hfit : pc + sz < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc xyzzKgTextImg 0#32 (Int64.ofNat pc) = some (sz, ⟨op⟩))
    (hex : execPureOp regs st pc sz op = some (regs', st', L)) :
    CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs', mkXyzzKgMem st', csrs⟩, Int64.ofNat (pc + sz)⟩ L := by
  cases op with
  | ADD rd r1 r2 =>
    cases hex; exact ct_step_alu hfit hfd (Or.inl ⟨r1, r2, rfl, rfl⟩)
  | SUB rd r1 r2 =>
    cases hex; exact ct_step_alu hfit hfd (Or.inr (Or.inl ⟨r1, r2, rfl, rfl⟩))
  | XOR rd r1 r2 =>
    cases hex; exact ct_step_alu hfit hfd (Or.inr (Or.inr (Or.inl ⟨r1, r2, rfl, rfl⟩)))
  | OR rd r1 r2 =>
    cases hex; exact ct_step_alu hfit hfd (Or.inr (Or.inr (Or.inr (Or.inl ⟨r1, r2, rfl, rfl⟩))))
  | AND rd r1 r2 =>
    cases hex
    exact ct_step_alu hfit hfd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r1, r2, rfl, rfl⟩)))))
  | SLTU rd r1 r2 =>
    cases hex
    exact ct_step_alu hfit hfd
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r1, r2, rfl, rfl⟩))))))
  | SLL rd r1 r2 =>
    cases hex
    exact ct_step_alu hfit hfd
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r1, r2, rfl, rfl⟩)))))))
  | SRL rd r1 r2 =>
    cases hex
    exact ct_step_alu hfit hfd
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r1, r2, rfl, rfl⟩))))))))
  | SRA rd r1 r2 =>
    cases hex
    exact ct_step_alu hfit hfd
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r1, r2, rfl,
        rfl⟩)))))))))
  | MUL rd r1 r2 =>
    cases hex
    exact ct_step_alu hfit hfd
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨r1, r2, rfl, rfl⟩))))))))))
  | MULH rd r1 r2 =>
    cases hex
    exact ct_step_alu hfit hfd
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨r1, r2, rfl, rfl⟩)))))))))))
  | MULHSU rd r1 r2 =>
    cases hex
    exact ct_step_alu hfit hfd
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨r1, r2, rfl, rfl⟩))))))))))))
  | MULHU rd r1 r2 =>
    cases hex
    exact ct_step_alu hfit hfd
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨r1, r2, rfl, rfl⟩))))))))))))
  | ADDI rd r1 c =>
    cases c with
    | int64 imm => cases hex; exact ct_step_imm hfit hfd (Or.inl ⟨r1, imm, rfl, rfl⟩)
    | _ => simp [execPureOp] at hex
  | LUI rd c =>
    cases c with
    | int64 imm => cases hex; exact ct_step_imm hfit hfd (Or.inr (Or.inl ⟨imm, rfl, rfl⟩))
    | _ => simp [execPureOp] at hex
  | ANDI rd r1 c =>
    cases c with
    | int64 imm => cases hex; exact ct_step_imm hfit hfd (Or.inr (Or.inr (Or.inl ⟨r1, imm, rfl,
      rfl⟩)))
    | _ => simp [execPureOp] at hex
  | ORI rd r1 c =>
    cases c with
    | int64 imm =>
      cases hex; exact ct_step_imm hfit hfd (Or.inr (Or.inr (Or.inr (Or.inl ⟨r1, imm, rfl, rfl⟩))))
    | _ => simp [execPureOp] at hex
  | XORI rd r1 c =>
    cases c with
    | int64 imm =>
      cases hex
      exact ct_step_imm hfit hfd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r1, imm, rfl, rfl⟩)))))
    | _ => simp [execPureOp] at hex
  | SLTIU rd r1 c =>
    cases c with
    | int64 imm =>
      cases hex
      exact ct_step_imm hfit hfd
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r1, imm, rfl, rfl⟩))))))
    | _ => simp [execPureOp] at hex
  | SLLI rd r1 sh =>
    unfold execPureOp at hex; dsimp only at hex
    split at hex
    · rename_i hsh; cases hex
      exact ct_step_imm hfit hfd
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r1, sh, rfl, hsh, rfl⟩)))))))
    · cases hex
  | SRLI rd r1 sh =>
    unfold execPureOp at hex; dsimp only at hex
    split at hex
    · rename_i hsh; cases hex
      exact ct_step_imm hfit hfd
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r1, sh, rfl, hsh,
          rfl⟩))))))))
    · cases hex
  | SRAI rd r1 sh =>
    unfold execPureOp at hex; dsimp only at hex
    split at hex
    · rename_i hsh; cases hex
      exact ct_step_imm hfit hfd
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r1, sh, rfl, hsh,
          rfl⟩))))))))
    · cases hex
  | LW rd src =>
    rcases src with ⟨base, c⟩
    cases c with
    | int64 off =>
      unfold execPureOp at hex; dsimp only at hex
      split at hex
      · rename_i hst
        cases hex
        let idx : Fin 65 := ⟨((regs.get base + off.toBitVec.setWidth 32).toNat - 0x0efc) / 4,
          by have h1 := hst.1; have h2 := hst.2.1; omega⟩
        have haddr : regs.get base + off.toBitVec.setWidth 32 =
            0x0efc#32 + BitVec.ofNat 32 (4 * idx.val) := by
          apply BitVec.eq_of_toNat_eq
          have h1 := hst.1; have h2 := hst.2.1; have h3 := hst.2.2
          have hR : (0x0efc#32 + BitVec.ofNat 32 (4 * idx.val)).toNat = 0x0efc + 4 * idx.val := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; have := idx.isLt; omega
          rw [hR]; dsimp only [idx]; omega
        have h := ct_step_lw_stack (regs := regs) (st := st) (csrs := csrs) (idx :=
          idx) hfit hfd haddr
        rwa [← haddr] at h
      · split at hex
        · rename_i hro
          cases hex
          let idx : Fin 264 := ⟨((regs.get base + off.toBitVec.setWidth 32).toNat - 0x0adc) / 4,
            by have h1 := hro.1; have h2 := hro.2.1; omega⟩
          have haddr : regs.get base + off.toBitVec.setWidth 32 =
              0x0adc#32 + BitVec.ofNat 32 (4 * idx.val) := by
            apply BitVec.eq_of_toNat_eq
            have h1 := hro.1; have h2 := hro.2.1; have h3 := hro.2.2
            have hR : (0x0adc#32 + BitVec.ofNat 32 (4 * idx.val)).toNat = 0x0adc + 4 * idx.val := by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; have := idx.isLt; omega
            rw [hR]; dsimp only [idx]; omega
          have h := ct_step_lw_rodata (regs := regs) (st := st) (csrs := csrs) (idx :=
            idx) hfit hfd haddr
          rwa [← haddr] at h
        · cases hex
    | _ => simp [execPureOp] at hex
  | SW rs2 dst =>
    rcases dst with ⟨base, c⟩
    cases c with
    | int64 off =>
      unfold execPureOp at hex; dsimp only at hex
      split at hex
      · rename_i hst
        cases hex
        let idx : Fin 65 := ⟨((regs.get base + off.toBitVec.setWidth 32).toNat - 0x0efc) / 4,
          by have h1 := hst.1; have h2 := hst.2.1; omega⟩
        have haddr : regs.get base + off.toBitVec.setWidth 32 =
            0x0efc#32 + BitVec.ofNat 32 (4 * idx.val) := by
          apply BitVec.eq_of_toNat_eq
          have h1 := hst.1; have h2 := hst.2.1; have h3 := hst.2.2
          have hR : (0x0efc#32 + BitVec.ofNat 32 (4 * idx.val)).toNat = 0x0efc + 4 * idx.val := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; have := idx.isLt; omega
          rw [hR]; dsimp only [idx]; omega
        have h := ct_step_sw_stack (regs := regs) (st := st) (csrs := csrs) (idx :=
          idx) hfit hfd haddr
        rwa [← haddr] at h
      · cases hex
    | _ => simp [execPureOp] at hex
  | _ => simp [execPureOp] at hex

/-- **Multi-Step Straight-Line `CtReach` Soundness (`ctReach_of_execPureBlock`):**
Turns any verified `checkHalfSpecs pc block = true` + symbolic `execPureBlock` evaluation directly
into `CtReach` (`Eventually (byteStepCT Config.rv32imc CtProfile.bao1x xyzzKgTextImg 0#32)`). -/
theorem ctReach_of_execPureBlock {regs regs' : RegFile 32} {st st' : Fin 65 → BitVec 32}
    {csrs : CsrFile 32} {pc : Nat} {block : List (Nat × Instr)} {L : LeakTrace 32}
    (hev : pc % 2 = 0) (hfit : pc + instrsBytes block ≤ 2780)
    (hchk : checkHalfSpecs pc block = true)
    (hex : execPureBlock regs st pc block = some (regs', st', L)) :
    CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs', mkXyzzKgMem st', csrs⟩, Int64.ofNat (pc + instrsBytes block)⟩ L := by
  induction block generalizing regs st pc L with
  | nil =>
    cases hex; exact CtReach.refl _
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    have hszEv : sz = 2 ∨ sz = 4 := (checkHalfStream_cons_sz hchk).2
    simp only [instrsBytes] at hfit ⊢
    obtain ⟨hfd, hrestChk⟩ := fetchDecode_of_halfSpecs_head hev (by omega) hchk
    unfold execPureBlock at hex
    cases h1 : execPureOp regs st pc sz ins.op with
    | none => rw [h1] at hex; cases hex
    | some p1 =>
      rcases p1 with ⟨r1, st1, L1⟩
      rw [h1] at hex; dsimp only at hex
      cases h2 : execPureBlock r1 st1 (pc + sz) rest with
      | none => rw [h2] at hex; cases hex
      | some p2 =>
        rcases p2 with ⟨r2, st2, L2⟩
        rw [h2] at hex; cases hex
        have hstep1 := ctReach_of_execPureOp (csrs := csrs) (by omega) hfd h1
        have hstep2 := ih (by rcases hszEv with rfl | rfl <;> omega) (by omega) hrestChk h2
        rw [← Nat.add_assoc]; exact hstep1.trans hstep2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
