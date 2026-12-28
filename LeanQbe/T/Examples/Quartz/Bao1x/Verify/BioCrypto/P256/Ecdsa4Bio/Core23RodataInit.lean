/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23Comb
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core2ModNBase
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 & 3 Boot-Memory Bridge (`ImemMatchesImage` → `BioKrakenRelScratch` + `.rodata` + Stack)

Bridges a pure `BioIsa` initial state (`ImemMatchesImage (shared₀.imems.get cid) (c23Img cid)`,
`core₀.pc = 0#32`, `core₀.trapped = false`, `core₀.pendingWb = none`) to an initial Kraken
`MachineState 32` satisfying `BioKrakenRelScratch`, `BioLocalSramDom`, and exact separation
decompositions of `.rodata` (all curve bytecodes, `const_N`, `tbl_lo`, `tbl_hi`) plus the
84-word stack `[0x0eb0, 0x1000)` — leaving ZERO Kraken hypotheses in top-level driver APIs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `.rodata` Separation Predicates for Core 2 & Core 3 -/

/-- Exact read-only `.rodata` memory footprint of `p256_4core_c2` (`0x0a00 .. 0x0eaf`). -/
noncomputable def Core2Rodata : Mem 32 → Prop :=
  HalfwordsAt 0x0a00#32 (encodeBc bcDblProg) ⋆
  HalfwordsAt 0x0a26#32 (encodeBc bcMmaddProg) ⋆
  HalfwordsAt 0x0a42#32 (encodeBc bcE8C2RProg) ⋆
  HalfwordsAt 0x0a4a#32 (encodeBc bcDblXzzProg) ⋆
  HalfwordsAt 0x0a64#32 (encodeBc bcXyzzAddProg) ⋆
  WordsAt 0x0a90#32 constNWords ⋆
  CombTableAt 0x0ab0#32 (c23TblLo 2) ⋆
  CombTableAt 0x0cb0#32 (c23TblHi 2)

/-- Padding halfword at `0x0a8e` between `bc_mmadd` and `const_N` in `p256_4core_c3`. -/
noncomputable def c3RodataPadHalfwords : List (BitVec 16) :=
  ((wordsToHalfwords (c23ImemWords 3)).drop 1351).take 1

/-- Exact read-only `.rodata` memory footprint of `p256_4core_c3` (`0x0a4c .. 0x0eaf`). -/
noncomputable def Core3Rodata : Mem 32 → Prop :=
  HalfwordsAt 0x0a4c#32 (encodeBc bcDblProg) ⋆
  HalfwordsAt 0x0a72#32 (encodeBc bcMmaddProg) ⋆
  HalfwordsAt 0x0a8e#32 c3RodataPadHalfwords ⋆
  WordsAt 0x0a90#32 constNWords ⋆
  CombTableAt 0x0ab0#32 (c23TblLo 3) ⋆
  CombTableAt 0x0cb0#32 (c23TblHi 3)

/-! ## 2. `WordsAt` & `HalfwordsAt` Slice-Splitting Helpers -/

private theorem list_drop_take_add {α : Type} (l : List α) (k m n : Nat) :
    (l.drop k).take (m + n) = (l.drop k).take m ++ (l.drop (k + m)).take n := by
  rw [List.take_add, List.drop_drop, Nat.add_comm k m]

private theorem wordsAt_slice_split (addr : BitVec 32) (l : List (BitVec 32))
    (k m n : Nat) (hkm : k + m ≤ l.length) (hfit : 4 * (m + n) ≤ 2 ^ 32) :
    WordsAt addr ((l.drop k).take (m + n)) =
      WordsAt addr ((l.drop k).take m) ⋆
      WordsAt (addr + BitVec.ofNat 32 (4 * m)) ((l.drop (k + m)).take n) := by
  have hlen : ((l.drop k).take m).length = m := by simp; omega
  have hlen2 : ((l.drop (k + m)).take n).length ≤ n := List.length_take_le _ _
  rw [list_drop_take_add, wordsAt_append addr _ _ (by omega), hlen]

private theorem halfwordsAt_slice_split (addr : BitVec 32) (l : List (BitVec 16))
    (k m n : Nat) (hkm : k + m ≤ l.length) :
    HalfwordsAt addr ((l.drop k).take (m + n)) =
      HalfwordsAt addr ((l.drop k).take m) ⋆
      HalfwordsAt (addr + BitVec.ofNat 32 (2 * m)) ((l.drop (k + m)).take n) := by
  have hlen : ((l.drop k).take m).length = m := by simp; omega
  rw [list_drop_take_add, halfwordsAt_append, hlen]

private theorem wordsToHalfwords_drop_take (ws : List (BitVec 32)) (k n : Nat) :
    wordsToHalfwords ((ws.drop k).take n) = ((wordsToHalfwords ws).drop (2 * k)).take (2 * n) := by
  have hdrop : ∀ (l : List (BitVec 32)) (j : Nat),
      wordsToHalfwords (l.drop j) = (wordsToHalfwords l).drop (2 * j) := by
    intro l j
    induction j generalizing l with
    | zero => simp
    | succ j' ih =>
      cases l with
      | nil => simp [wordsToHalfwords]
      | cons w rest =>
        simp only [List.drop_succ_cons, wordsToHalfwords, List.flatMap_cons, word32ToHalfwords,
          List.cons_append, List.nil_append, show 2 * (j' + 1) = 2 * j' + 2 by omega]
        exact ih rest
  have htake : ∀ (l : List (BitVec 32)) (m : Nat),
      wordsToHalfwords (l.take m) = (wordsToHalfwords l).take (2 * m) := by
    intro l m
    induction m generalizing l with
    | zero => simp [wordsToHalfwords]
    | succ m' ih =>
      cases l with
      | nil => simp [wordsToHalfwords]
      | cons w rest =>
        simp only [List.take_succ_cons, wordsToHalfwords, List.flatMap_cons, word32ToHalfwords,
          List.cons_append, List.nil_append, show 2 * (m' + 1) = 2 * m' + 2 by omega]
        exact congrArg (fun l => w.extractLsb' 0 16 :: w.extractLsb' 16 16 :: l) (ih rest)
  rw [htake, hdrop]

private theorem wordsToHalfwords_length_eq (ws : List (BitVec 32)) :
    (wordsToHalfwords ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [wordsToHalfwords, List.flatMap_cons, word32ToHalfwords, List.cons_append,
      List.nil_append, List.length_cons] at ih ⊢
    omega

private theorem wordsAt_combTable (cid : CoreId) (hcid : cid = 2 ∨ cid = 3)
    (off : Nat) (hoff : off = 684 ∨ off = 812) (addr : BitVec 32) :
    WordsAt addr (((c23ImemWords cid).drop off).take 128) =
      CombTableAt addr (c23CombEntry cid off) := by
  have hL : (c23ImemWords cid).length = 940 := by
    rw [c23ImemWords_length]; rcases hcid with rfl | rfl <;> decide
  have hfit : off + 128 ≤ (c23ImemWords cid).length := by
    rw [hL]; rcases hoff with rfl | rfl <;> omega
  have hpair : ∀ (i : Fin 8),
      WordsAt (addr + BitVec.ofNat 32 (64 * i.val))
        (((c23ImemWords cid).drop (off + 16 * i.val)).take 16) =
      WordsAt (addr + BitVec.ofNat 32 (64 * i.val)) (c23CombEntry cid off i).1 ⋆
      WordsAt (addr + BitVec.ofNat 32 (64 * i.val) + 32#32) (c23CombEntry cid off i).2 := by
    intro i
    have hi := i.isLt
    simpa only [c23CombEntry] using
      wordsAt_slice_split (addr + BitVec.ofNat 32 (64 * i.val)) (c23ImemWords cid)
        (off + 16 * i.val) 8 8 (by omega) (by decide)
  have h0 := wordsAt_slice_split addr (c23ImemWords cid) off 16 112 (by omega) (by decide)
  have h1 := wordsAt_slice_split (addr + 64#32) (c23ImemWords cid) (off + 16) 16 96 (by omega)
    (by decide)
  have h2 := wordsAt_slice_split (addr + 128#32) (c23ImemWords cid) (off + 32) 16 80 (by omega)
    (by decide)
  have h3 := wordsAt_slice_split (addr + 192#32) (c23ImemWords cid) (off + 48) 16 64 (by omega)
    (by decide)
  have h4 := wordsAt_slice_split (addr + 256#32) (c23ImemWords cid) (off + 64) 16 48 (by omega)
    (by decide)
  have h5 := wordsAt_slice_split (addr + 320#32) (c23ImemWords cid) (off + 80) 16 32 (by omega)
    (by decide)
  have h6 := wordsAt_slice_split (addr + 384#32) (c23ImemWords cid) (off + 96) 16 16 (by omega)
    (by decide)
  have ha1 : addr + 64#32 + 64#32 = addr + 128#32 := by rw [BitVec.add_assoc]; rfl
  have ha2 : addr + 128#32 + 64#32 = addr + 192#32 := by rw [BitVec.add_assoc]; rfl
  have ha3 : addr + 192#32 + 64#32 = addr + 256#32 := by rw [BitVec.add_assoc]; rfl
  have ha4 : addr + 256#32 + 64#32 = addr + 320#32 := by rw [BitVec.add_assoc]; rfl
  have ha5 : addr + 320#32 + 64#32 = addr + 384#32 := by rw [BitVec.add_assoc]; rfl
  have ha6 : addr + 384#32 + 64#32 = addr + 448#32 := by rw [BitVec.add_assoc]; rfl
  rw [show (128 : Nat) = 16 + 112 from rfl, h0]
  rw [show (112 : Nat) = 16 + 96 from rfl, h1, ha1, show off + 16 + 16 = off + 32 by omega]
  rw [show (96 : Nat) = 16 + 80 from rfl, h2, ha2, show off + 32 + 16 = off + 48 by omega]
  rw [show (80 : Nat) = 16 + 64 from rfl, h3, ha3, show off + 48 + 16 = off + 64 by omega]
  rw [show (64 : Nat) = 16 + 48 from rfl, h4, ha4, show off + 64 + 16 = off + 80 by omega]
  rw [show (48 : Nat) = 16 + 32 from rfl, h5, ha5, show off + 80 + 16 = off + 96 by omega]
  rw [show ((c23ImemWords cid).drop (off + 96)).take 32 =
      ((c23ImemWords cid).drop (off + 96)).take (16 + 16) from rfl,
      h6, ha6, show off + 96 + 16 = off + 112 by omega]
  have hp0 : WordsAt addr (((c23ImemWords cid).drop off).take 16) =
      WordsAt addr (c23CombEntry cid off 0).1 ⋆
        WordsAt (addr + 32#32) (c23CombEntry cid off 0).2 := by
    simpa only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero, Nat.add_zero] using hpair 0
  have hp1 : WordsAt (addr + 64#32) (((c23ImemWords cid).drop (off + 16)).take 16) =
      WordsAt (addr + 64#32) (c23CombEntry cid off 1).1 ⋆
        WordsAt (addr + 64#32 + 32#32) (c23CombEntry cid off 1).2 := by
    simpa only [Fin.val_one, Nat.mul_one] using hpair 1
  have hp2 : WordsAt (addr + 128#32) (((c23ImemWords cid).drop (off + 32)).take 16) =
      WordsAt (addr + 128#32) (c23CombEntry cid off 2).1 ⋆
        WordsAt (addr + 128#32 + 32#32) (c23CombEntry cid off 2).2 :=
    hpair ⟨2, by decide⟩
  have hp3 : WordsAt (addr + 192#32) (((c23ImemWords cid).drop (off + 48)).take 16) =
      WordsAt (addr + 192#32) (c23CombEntry cid off 3).1 ⋆
        WordsAt (addr + 192#32 + 32#32) (c23CombEntry cid off 3).2 :=
    hpair ⟨3, by decide⟩
  have hp4 : WordsAt (addr + 256#32) (((c23ImemWords cid).drop (off + 64)).take 16) =
      WordsAt (addr + 256#32) (c23CombEntry cid off 4).1 ⋆
        WordsAt (addr + 256#32 + 32#32) (c23CombEntry cid off 4).2 :=
    hpair ⟨4, by decide⟩
  have hp5 : WordsAt (addr + 320#32) (((c23ImemWords cid).drop (off + 80)).take 16) =
      WordsAt (addr + 320#32) (c23CombEntry cid off 5).1 ⋆
        WordsAt (addr + 320#32 + 32#32) (c23CombEntry cid off 5).2 :=
    hpair ⟨5, by decide⟩
  have hp6 : WordsAt (addr + 384#32) (((c23ImemWords cid).drop (off + 96)).take 16) =
      WordsAt (addr + 384#32) (c23CombEntry cid off 6).1 ⋆
        WordsAt (addr + 384#32 + 32#32) (c23CombEntry cid off 6).2 :=
    hpair ⟨6, by decide⟩
  have hp7 : WordsAt (addr + 448#32) (((c23ImemWords cid).drop (off + 112)).take 16) =
      WordsAt (addr + 448#32) (c23CombEntry cid off 7).1 ⋆
        WordsAt (addr + 448#32 + 32#32) (c23CombEntry cid off 7).2 :=
    hpair ⟨7, by decide⟩
  rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
  have hfr : List.finRange 8 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
      ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩] := by decide
  rw [CombTableAt, hfr]
  simp only [List.foldr_cons, List.foldr_nil, Std.ExtHashMap.sep_emp]
  ac_rfl

private theorem core2Rodata_eq_wordsAt :
    WordsAt 0x0a00#32 (c23RodataWords 2) = Core2Rodata := by
  have hL : (c23ImemWords 2).length = 940 := by rw [c23ImemWords_length]; decide
  have hR : c23RodataWords 2 = ((c23ImemWords 2).drop 640).take 300 := by
    have htw2 : c23TextWordCount 2 = 640 := rfl
    unfold c23RodataWords; rw [htw2, List.take_of_length_le (by rw [List.length_drop, hL]; omega)]
  rw [hR]
  have h1 := wordsAt_slice_split 0x0a00#32 (c23ImemWords 2) 640 36 264 (by rw [hL]; omega)
    (by decide)
  have h2 := wordsAt_slice_split 0x0a90#32 (c23ImemWords 2) 676 8 256 (by rw [hL]; omega)
    (by decide)
  have h3 := wordsAt_slice_split 0x0ab0#32 (c23ImemWords 2) 684 128 128 (by rw [hL]; omega)
    (by decide)
  rw [show (300 : Nat) = 36 + 264 from rfl, h1]
  rw [show (0x0a00#32 : BitVec 32) + BitVec.ofNat 32 (4 * 36) = 0x0a90#32 from rfl,
      show 640 + 36 = 676 from rfl, show (264 : Nat) = 8 + 256 from rfl, h2]
  rw [show (0x0a90#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 0x0ab0#32 from rfl,
      show 676 + 8 = 684 from rfl, show (256 : Nat) = 128 + 128 from rfl, h3]
  rw [show (0x0ab0#32 : BitVec 32) + BitVec.ofNat 32 (4 * 128) = 0x0cb0#32 from rfl,
      show 684 + 128 = 812 from rfl, c2_constN_matches,
      wordsAt_combTable 2 (Or.inl rfl) 684 (Or.inl rfl),
      wordsAt_combTable 2 (Or.inl rfl) 812 (Or.inr rfl)]
  rw [wordsAt_eq_halfwordsAt, wordsToHalfwords_drop_take]
  have hLH : (wordsToHalfwords (c23ImemWords 2)).length = 1880 := by
    rw [wordsToHalfwords_length_eq, hL]
  have hb1 := halfwordsAt_slice_split 0x0a00#32 (wordsToHalfwords (c23ImemWords 2)) 1280 19 53
    (by rw [hLH]; omega)
  have hb2 := halfwordsAt_slice_split 0x0a26#32 (wordsToHalfwords (c23ImemWords 2)) 1299 14 39
    (by rw [hLH]; omega)
  have hb3 := halfwordsAt_slice_split 0x0a42#32 (wordsToHalfwords (c23ImemWords 2)) 1313 4 35
    (by rw [hLH]; omega)
  have hb4 := halfwordsAt_slice_split 0x0a4a#32 (wordsToHalfwords (c23ImemWords 2)) 1317 13 22
    (by rw [hLH]; omega)
  rw [show 2 * 640 = 1280 from rfl, show 2 * 36 = 19 + 53 from rfl, hb1, c2_bcDbl_matches]
  rw [show (0x0a00#32 : BitVec 32) + BitVec.ofNat 32 (2 * 19) = 0x0a26#32 from rfl,
      show 1280 + 19 = 1299 from rfl, show (53 : Nat) = 14 + 39 from rfl, hb2, c2_bcMmadd_matches]
  rw [show (0x0a26#32 : BitVec 32) + BitVec.ofNat 32 (2 * 14) = 0x0a42#32 from rfl,
      show 1299 + 14 = 1313 from rfl, show (39 : Nat) = 4 + 35 from rfl, hb3, c2_bcE8C2R_matches]
  rw [show (0x0a42#32 : BitVec 32) + BitVec.ofNat 32 (2 * 4) = 0x0a4a#32 from rfl,
      show 1313 + 4 = 1317 from rfl, show (35 : Nat) = 13 + 22 from rfl, hb4, c2_bcDblXzz_matches]
  rw [show (0x0a4a#32 : BitVec 32) + BitVec.ofNat 32 (2 * 13) = 0x0a64#32 from rfl,
      show 1317 + 13 = 1330 from rfl, c2_bcXyzzAdd_matches]
  unfold Core2Rodata c23TblLo c23TblHi; ac_rfl

private theorem core3Rodata_eq_wordsAt :
    WordsAt 0x0a4c#32 (c23RodataWords 3) = Core3Rodata := by
  have hL : (c23ImemWords 3).length = 940 := by rw [c23ImemWords_length]; decide
  have hR : c23RodataWords 3 = ((c23ImemWords 3).drop 659).take 281 := by
    have htw3 : c23TextWordCount 3 = 659 := rfl
    unfold c23RodataWords; rw [htw3, List.take_of_length_le (by rw [List.length_drop, hL]; omega)]
  rw [hR]
  have h1 := wordsAt_slice_split 0x0a4c#32 (c23ImemWords 3) 659 17 264 (by rw [hL]; omega)
    (by decide)
  have h2 := wordsAt_slice_split 0x0a90#32 (c23ImemWords 3) 676 8 256 (by rw [hL]; omega)
    (by decide)
  have h3 := wordsAt_slice_split 0x0ab0#32 (c23ImemWords 3) 684 128 128 (by rw [hL]; omega)
    (by decide)
  rw [show (281 : Nat) = 17 + 264 from rfl, h1]
  rw [show (0x0a4c#32 : BitVec 32) + BitVec.ofNat 32 (4 * 17) = 0x0a90#32 from rfl,
      show 659 + 17 = 676 from rfl, show (264 : Nat) = 8 + 256 from rfl, h2]
  rw [show (0x0a90#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 0x0ab0#32 from rfl,
      show 676 + 8 = 684 from rfl, show (256 : Nat) = 128 + 128 from rfl, h3]
  rw [show (0x0ab0#32 : BitVec 32) + BitVec.ofNat 32 (4 * 128) = 0x0cb0#32 from rfl,
      show 684 + 128 = 812 from rfl, c3_constN_matches,
      wordsAt_combTable 3 (Or.inr rfl) 684 (Or.inl rfl),
      wordsAt_combTable 3 (Or.inr rfl) 812 (Or.inr rfl)]
  rw [wordsAt_eq_halfwordsAt, wordsToHalfwords_drop_take]
  have hLH : (wordsToHalfwords (c23ImemWords 3)).length = 1880 := by
    rw [wordsToHalfwords_length_eq, hL]
  have hb1 := halfwordsAt_slice_split 0x0a4c#32 (wordsToHalfwords (c23ImemWords 3)) 1318 19 15
    (by rw [hLH]; omega)
  have hb2 := halfwordsAt_slice_split 0x0a72#32 (wordsToHalfwords (c23ImemWords 3)) 1337 14 1
    (by rw [hLH]; omega)
  rw [show 2 * 659 = 1318 from rfl, show 2 * 17 = 19 + 15 from rfl, hb1, c3_bcDbl_matches]
  rw [show (0x0a4c#32 : BitVec 32) + BitVec.ofNat 32 (2 * 19) = 0x0a72#32 from rfl,
      show 1318 + 19 = 1337 from rfl, show (15 : Nat) = 14 + 1 from rfl, hb2, c3_bcMmadd_matches]
  rw [show (0x0a72#32 : BitVec 32) + BitVec.ofNat 32 (2 * 14) = 0x0a8e#32 from rfl,
      show 1337 + 14 = 1351 from rfl,
      show ((wordsToHalfwords (c23ImemWords 3)).drop 1351).take 1 = c3RodataPadHalfwords from rfl]
  unfold Core3Rodata c23TblLo c23TblHi
  simp only [Std.ExtHashMap.sep_assoc]

/-! ## 3. Boot-Memory Bridge: Pure `BioIsa` Reset State → `BioKrakenRelScratch` -/

private theorem readBioWords_add (cid : CoreId) (sh : BioSharedState)
    (base : BitVec 32) (m n : Nat) :
    readBioWords cid sh base (m + n) =
      readBioWords cid sh base m ++ readBioWords cid sh (base + BitVec.ofNat 32 (4 * m)) n := by
  apply List.ext_getElem
  · rw [readBioWords_length, List.length_append, readBioWords_length, readBioWords_length]
  intro i hi1 hi2
  have hiLt : i < m + n := by rwa [readBioWords_length] at hi1
  rw [readBioWords_getElem cid sh base hiLt]
  by_cases hlt : i < m
  · rw [List.getElem_append_left (by rw [readBioWords_length]; exact hlt),
      readBioWords_getElem cid sh base hlt]
  · rw [List.getElem_append_right (by rw [readBioWords_length]; omega)]
    have hm : (readBioWords cid sh base m).length = m := readBioWords_length cid sh base m
    have hidx : i - (readBioWords cid sh base m).length = i - m := by rw [hm]
    rw [readBioWords_getElem cid sh _ (by rw [hm]; omega), hidx]
    congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega

private theorem readBioWords_rodata_eq {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {sh : BioSharedState} (him : ImemMatchesImage (sh.imems.get cid) (c23Img cid)) :
    readBioWords cid sh (BitVec.ofNat 32 (4 * c23TextWordCount cid)) (940 - c23TextWordCount cid) =
      c23RodataWords cid := by
  have hL : (c23ImemWords cid).length = 940 := by
    rw [c23ImemWords_length]; rcases hcid with rfl | rfl <;> decide
  have hRL : (c23RodataWords cid).length = 940 - c23TextWordCount cid := by
    simp [c23RodataWords, hL]
  apply List.ext_getElem (by rw [readBioWords_length, hRL])
  intro i hi1 hi2
  have hiLt : i < 940 - c23TextWordCount cid := by rwa [readBioWords_length] at hi1
  rw [readBioWords_getElem cid sh _ hiLt]
  have haddr : BitVec.ofNat 32 (4 * c23TextWordCount cid) + BitVec.ofNat 32 (4 * i) =
      BitVec.ofNat 32 (4 * (c23TextWordCount cid + i)) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [haddr, c23_readWord_eq him
    (by rw [hL]; rcases hcid with rfl | rfl <;> simp [c23TextWordCount] at hiLt ⊢ <;> omega)]
  simp [c23RodataWords]

/-- Boot bridge from pure `BioIsa` reset state (`ImemMatchesImage`, `pc = 0`) to initial
`BioKrakenRelScratch`, `BioLocalSramDom`, `.rodata` (`Core2Rodata`/`Core3Rodata`), and
the 84-word stack `[0x0eb0, 0x1000)` (`WordsAt 0x0eb0#32 stk`). -/
theorem c23_boot_init {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0#32)
    (him : ImemMatchesImage (shared₀.imems.get cid) (c23Img cid)) :
    let stk := readBioWords cid shared₀ 0x0eb0#32 84
    ∃ ks₀ : MachineState 32,
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀ ∧
      BioLocalSramDom ks₀.data.dmem ∧
      ks₀.pc = pcAt 0#32 0 ∧
      stk.length = 84 ∧
      ks₀.data.dmem =⋆ (if cid = 2 then Core2Rodata else Core3Rodata) ⋆ WordsAt 0x0eb0#32 stk := by
  intro stk
  let tw := c23TextWordCount cid
  let base : BitVec 32 := BitVec.ofNat 32 (4 * tw)
  let nTot := 1024 - tw
  let allWs := readBioWords cid shared₀ base nTot
  let dmem₀ : Mem 32 := (words32ToBytes allWs).At base
  let ks₀ : MachineState 32 := ⟨⟨core₀.toScratchRegFile, dmem₀, {}⟩, pcAt 0#32 0⟩
  have htwLt : tw ≤ 940 := by rcases hcid with rfl | rfl <;> decide
  have hbaseAl : base.toNat % 4 = 0 := by rcases hcid with rfl | rfl <;> decide
  have hfit : base.toNat + 4 * nTot ≤ 0x1000 := by rcases hcid with rfl | rfl <;> decide
  have hallLen : allWs.length = nTot := readBioWords_length cid shared₀ base nTot
  have hloc : BioLocalSramDom dmem₀ :=
    bioLocalSramDom_words allWs base (by rw [hallLen]; exact hfit)
  have hag : bioMemAgrees cid shared₀ dmem₀ :=
    bioMemAgrees_of_readBioWords cid shared₀ base nTot hbaseAl hfit
  have hcode : bioCodeMatchesImage cid shared₀ (c23TextBytes cid) 0#32 :=
    c23_bioCodeMatchesText him
  have hszText : (c23TextBytes cid).size = 4 * tw := by
    rw [c23TextBytes, wordsToByteArray_size, c23TextWords_length]
  have hdisj : ∀ a, a ∈ dmem₀ → ¬((0#32).toNat ≤ a.toNat ∧
    a.toNat < (0#32).toNat + (c23TextBytes cid).size) := by
    intro a ha hlt
    rw [_root_.mem_At_iff, words32ToBytes_length, hallLen] at ha
    rcases ha with ⟨off, hoff, rfl⟩
    have hbaseNat : base.toNat = 4 * tw := by rcases hcid with rfl | rfl <;> decide
    have hsum : (base + BitVec.ofNat 32 off).toNat = base.toNat + off := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hsum, hbaseNat, hszText] at hlt
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add] at hlt
    omega
  have hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀ :=
    ⟨⟨hnt, hnp, by rw [hpc]; rfl, by rw [hpc]; rfl,
      fun r hr => core₀.toScratchRegFile_get_lt16 hr,
      hag, bioLocalSramDom_implies_noAliasDom hloc, hcode, hdisj⟩,
     core₀.toScratchRegFile_get_x26, core₀.toScratchRegFile_get_x27⟩
  have hmemAll : dmem₀ =⋆ WordsAt base allWs := by
    rw [wordsAt_eq_words32ToBytes base allWs (by rw [hallLen]; omega)]
  have hsplit : allWs = c23RodataWords cid ++ stk := by
    have hn : nTot = (940 - tw) + 84 := by omega
    dsimp only [allWs, stk]
    rw [hn, readBioWords_add, readBioWords_rodata_eq hcid him]
    have h0eb0 : base + BitVec.ofNat 32 (4 * (940 - tw)) = 0x0eb0#32 := by
      rcases hcid with rfl | rfl <;> decide
    rw [h0eb0]
  have hRLen : (c23RodataWords cid).length = 940 - tw := by
    simp only [c23RodataWords, List.length_drop, c23ImemWords_length, tw, c23TextWordCount]
    rcases hcid with rfl | rfl <;> decide
  have hStkLen : stk.length = 84 := readBioWords_length cid shared₀ 0x0eb0#32 84
  rw [hsplit, wordsAt_append base _ _ (by rw [hRLen, hStkLen]; omega), hRLen] at hmemAll
  have h0eb0 : base + BitVec.ofNat 32 (4 * (940 - tw)) = 0x0eb0#32 := by
    rcases hcid with rfl | rfl <;> decide
  rw [h0eb0] at hmemAll
  have hRo : WordsAt base (c23RodataWords cid) = (if cid = 2 then Core2Rodata else Core3Rodata) :=
    by
    rcases hcid with rfl | rfl
    · simpa [base, tw, c23TextWordCount] using core2Rodata_eq_wordsAt
    · simpa [base, tw, c23TextWordCount] using core3Rodata_eq_wordsAt
  rw [hRo] at hmemAll
  exact ⟨ks₀, hrel, hloc, rfl, hStkLen, hmemAll⟩

/-- Reconstruct full `ImemMatchesImage (sh.imems.get cid) (c23Img cid)` at ANY execution point
from `BioKrakenRelScratch` (`.text` via `codeEq`) + `Core2Rodata`/`Core3Rodata` (`.rodata` via
`bioMemAgrees_readBioWords_sep`). -/
theorem imemMatchesImage_of_rel_rodata {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32} {R : Mem 32 → Prop}
    (hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core sh ks)
    (hmem : ks.data.dmem =⋆ (if cid = 2 then Core2Rodata else Core3Rodata) ⋆ R) :
    ImemMatchesImage (sh.imems.get cid) (c23Img cid) := by
  have hL : (imemWordsOfImage (c23Img cid)).length = 940 := by
    have h := c23ImemWords_length cid
    rcases hcid with rfl | rfl <;> simpa [c23ImemWords] using h
  let tw := c23TextWordCount cid
  let base : BitVec 32 := BitVec.ofNat 32 (4 * tw)
  have hRo : WordsAt base (c23RodataWords cid) = (if cid = 2 then Core2Rodata else Core3Rodata) :=
    by
    rcases hcid with rfl | rfl
    · simpa [base, tw, c23TextWordCount] using core2Rodata_eq_wordsAt
    · simpa [base, tw, c23TextWordCount] using core3Rodata_eq_wordsAt
  have hRLen : (c23RodataWords cid).length = 940 - tw := by
    simp only [c23RodataWords, List.length_drop, c23ImemWords_length, tw, c23TextWordCount]
    rcases hcid with rfl | rfl <;> decide
  rw [← hRo, wordsAt_eq_words32ToBytes base _
    (by rw [hRLen]; rcases hcid with rfl | rfl <;> decide)] at hmem
  have hReadRo : readBioWords cid sh base (c23RodataWords cid).length = c23RodataWords cid :=
    bioMemAgrees_readBioWords_sep
      (by rcases hcid with rfl | rfl <;> decide)
      (by rw [hRLen]; rcases hcid with rfl | rfl <;> decide) hrel.memEq hmem
  intro idx hidx
  have hidx940 : idx < 940 := by omega
  have hWordEq : bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx)) =
      WordMem.readWord (sh.imems.get cid) (BitVec.ofNat 10 idx) := by
    unfold bioReadWord32 routeAddr
    have htop : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
    have h1 : ((BitVec.ofNat 32 (4 * idx)) &&& ~~~3#32).toNat = 4 * idx := by wnf_omega
    have ha : (BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 2 10 = BitVec.ofNat 10 idx := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]; omega
    dsimp only; rw [htop, ha]; rfl
  rw [← hWordEq]
  by_cases hlt : idx < tw
  · have hbyte : ∀ k : Nat, k < 4 →
        (bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx))).extractLsb' (8 * k) 8 =
        ((imemWordsOfImage (c23Img cid))[idx]'hidx).extractLsb' (8 * k) 8 := by
      intro k hk
      have hoff : 4 * idx + k < (c23TextBytes cid).size := by
        rw [c23TextBytes, wordsToByteArray_size, c23TextWords_length]; omega
      have hcb := hrel.codeEq.2.2 (4 * idx + k) hoff
      rw [BitVec.zero_add] at hcb
      have hrb : bioReadByte cid sh (BitVec.ofNat 32 (4 * idx + k)) =
          (bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx))).extractLsb' (8 * k) 8 := by
        unfold bioReadByte
        have hwa : bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx + k)) =
            bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx)) := by
          unfold bioReadWord32 routeAddr
          rw [show BitVec.ofNat 32 (4 * idx + k) &&& ~~~3#32 =
            BitVec.ofNat 32 (4 * idx) &&& ~~~3#32 by wnf_omega]
        have hl : ((BitVec.ofNat 32 (4 * idx + k)).extractLsb' 0 2).toNat = k := by wnf_omega
        rw [hwa, hl]
        have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk4 with rfl | rfl | rfl | rfl <;> rfl
      rw [← hrb, hcb, c23TextBytes, byteAt_wordsToByteArray _ _
        (by rw [c23TextWords_length]; omega),
          UInt8.toBitVec_ofBitVec]
      have hdiv : (4 * idx + k) / 4 = idx := by omega
      have hmod : (4 * idx + k) % 4 = k := by omega
      simp only [hdiv, hmod, c23TextWords, c23ImemWords, List.getElem_take]
    have h0 := hbyte 0 (by decide); have h1 := hbyte 1 (by decide)
    have h2 := hbyte 2 (by decide); have h3 := hbyte 3 (by decide)
    wnf_bv
  · have hge : tw ≤ idx := by omega
    have hi : idx - tw < (c23RodataWords cid).length := by rw [hRLen]; omega
    have hget := congrArg (fun l => l[idx - tw]?) hReadRo
    rw [List.getElem?_eq_getElem (by rw [readBioWords_length]; exact hi),
        List.getElem?_eq_getElem hi, Option.some.injEq,
        readBioWords_getElem cid sh base hi] at hget
    have haddr : base + BitVec.ofNat 32 (4 * (idx - tw)) = BitVec.ofNat 32 (4 * idx) := by
      dsimp only [base]; rw [← BitVec.ofNat_add]; congr 1; omega
    rw [haddr] at hget
    rw [hget]
    simp only [c23RodataWords, c23ImemWords, List.getElem_drop]
    congr 1; dsimp only [tw]; omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
