/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `cw_validate_nst` (`Proofs.Ssl.Tls13Both`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem validateNstExtsAux_fuel_irrel (b : List UInt8) (endPos : Nat) :
    ∀ n pos seen f1 f2, endPos - pos = n → n ≤ f1 → n ≤ f2 →
      validateNstExtsAux f1 b pos endPos seen = validateNstExtsAux f2 b pos endPos seen := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pos seen f1 f2 hn hf1 hf2
    by_cases hge : pos ≥ endPos
    · cases f1 <;> cases f2 <;> simp [validateNstExtsAux, hge]
    · rcases f1 with _ | f1'; · omega
      rcases f2 with _ | f2'; · omega
      simp only [validateNstExtsAux, hge, ↓reduceIte]
      split; · rfl
      split; · rfl
      split; · rfl
      exact ih (endPos - (pos + 4 + cwReadU16Nat b (pos + 2))) (by omega) _ _ f1' f2' rfl
        (by omega) (by omega)

private theorem bv64_zext16_cwU16_lt (bs : List UInt8) (off : Nat) :
    (BitVec.setWidth 64 (cwReadU16Bv (bs.getD off 0) (bs.getD (off + 1) 0))).toNat =
      cwReadU16Nat bs off ∧ cwReadU16Nat bs off < 2 ^ 16 := by
  have h1 : (BitVec.setWidth 64 (cwReadU16Bv (bs.getD off 0) (bs.getD (off + 1) 0))).toNat =
      cwReadU16Nat bs off := by
    rw [bv_zext_toNat (by decide : 16 ≤ 64), cwReadU16Bv_toNat]; rfl
  have h2 : cwReadU16Nat bs off < 2 ^ 16 := by
    dsimp only [cwReadU16Nat]
    have ha := (bs.getD off 0).toBitVec.isLt
    have hb := (bs.getD (off + 1) 0).toBitVec.isLt
    dsimp only [UInt8.toNat] at ha hb ⊢; omega
  exact ⟨h1, h2⟩

private theorem bytesReadable_of_sep_eq_l {ro : RoState} {m mL : Mem 64} {p sPtr : BitVec 64}
    {bs bsS : List UInt8} (hbr : BytesReadable ro m p bs)
    (hro : (bsS.At sPtr).inter ro.mem = ∅) (hm : (Eq m ⋆ Eq (bsS.At sPtr)) mL) :
    BytesReadable ro mL p bs := by
  rcases hbr with ⟨R, hR⟩ | ⟨hd, R_ro, hroM⟩
  · left; exact ⟨R ⋆ Eq (bsS.At sPtr), by have := sep_eq_m_elim hR hm; fperm this⟩
  · right; exact ⟨inter_ro_empty_of_sep_bytes hd hm hro, R_ro, hroM⟩

private def SeenInv (seenBytes : List UInt8) (seen : List Nat) : Prop :=
  seenBytes.length = 32 ∧ seen.length ≤ 16 ∧
  ∀ j (hj : j < seen.length),
    seen[j] < 2 ^ 16 ∧
    (seenBytes.drop (j * 2)).take 2 = Int.toBytes 2 (BitVec.ofNat 16 seen[j]).toInt

private theorem seenInv_load {ro : RoState} {m mL : Mem 64} {seenPtr : BitVec 64}
    {seenBytes : List UInt8} {seen : List Nat} {j : Nat}
    (hinv : SeenInv seenBytes seen) (hj : j < seen.length)
    (hmL : (Eq m ⋆ Eq (seenBytes.At seenPtr)) mL) :
    loadVal (roLoadMem ro.mem mL) i16 (seenPtr + BitVec.ofNat 64 (j * 2)) =
      some (BitVec.ofNat 16 seen[j]) := by
  have hlen16 := hinv.2.1
  have hj16 : j < 16 := Nat.lt_of_lt_of_le hj hlen16
  have hb16 : (Ty.bits 16).bytes = 2 := rfl
  have h1 : (Eq (seenBytes.At seenPtr) ⋆ Eq m) mL := by fperm hmL
  have hslice := (hinv.2.2 j hj).2
  have hload := loadVal_bits_mem_off ro seenPtr seenBytes 32 (j * 2) 16
    (BitVec.ofNat 16 seen[j]) (Eq m) mL hinv.1 (by omega) (by decide) hslice h1
  have hoi : BitVec.ofInt 64 ↑(j * 2) = BitVec.ofNat 64 (j * 2) := bv64_ofInt_eq_ofNat (by omega)
  rw [hoi] at hload; exact hload

private theorem seenInv_store {m mL : Mem 64} {seenPtr : BitVec 64}
    {seenBytes : List UInt8} {seen : List Nat} {et : BitVec 16}
    (hinv : SeenInv seenBytes seen) (hlt : seen.length < 16)
    (hmL : (Eq m ⋆ Eq (seenBytes.At seenPtr)) mL) :
    storeOk mL i16 (seenPtr + BitVec.ofNat 64 (seen.length * 2)) ∧
    ∃ seenBytes' : List UInt8,
      SeenInv seenBytes' (seen ++ [et.toNat]) ∧
      (Eq m ⋆ Eq (seenBytes'.At seenPtr))
        (storeMem mL i16 (seenPtr + BitVec.ofNat 64 (seen.length * 2)) et) := by
  have h1 : (Eq (seenBytes.At seenPtr) ⋆ Eq m) mL := by fperm hmL
  have hf := sep_slice_focus seenPtr seenBytes 32 (seen.length * 2) 2 (Eq m) mL
    hinv.1 (by omega) (by decide) h1
  let oldSlice := (seenBytes.drop (seen.length * 2)).take 2
  have holdL : oldSlice.length = 2 :=
    List.length_take_of_le (by rw [List.length_drop, hinv.1]; omega)
  let oldV : BitVec 16 := BitVec.ofInt 16 (Int.ofBytes oldSlice)
  have hcell : (cell (t := i16) (seenPtr + BitVec.ofNat 64 (seen.length * 2)) oldV ⋆
      (Eq ((seenBytes.drop (seen.length * 2 + 2)).At
          (seenPtr + BitVec.ofNat 64 (seen.length * 2) + 2#64)) ⋆
        Eq ((seenBytes.take (seen.length * 2)).At seenPtr) ⋆ Eq m)) mL := by
    have hb : Int.toBytes 2 oldV.toInt = oldSlice := FC.toBytes_ofInt_ofBytes 16 2 rfl holdL
    change (Eq ((Int.toBytes 2 oldV.toInt).At _) ⋆ _) mL
    rw [hb]; fperm hf
  obtain ⟨hok, hst⟩ := store_cell (t := i16) et (by decide) hcell
  let seenBytes' := seenBytes.take (seen.length * 2) ++ Int.toBytes 2 et.toInt ++
    seenBytes.drop (seen.length * 2 + 2)
  have hlen' : seenBytes'.length = 32 := by
    simp only [seenBytes', List.length_append, List.length_take, List.length_drop,
      Int.toBytes_length, hinv.1]; omega
  have hrep := sep_slice_repack seenPtr seenBytes (Int.toBytes 2 et.toInt) seenBytes' 32
    (seen.length * 2) 2 (Eq m) (storeMem mL i16 (seenPtr + BitVec.ofNat 64 (seen.length * 2)) et)
    hinv.1 (Int.toBytes_length 2 _) (by omega) (by decide) rfl
    (by dsimp only [cell] at hst; fperm hst)
  refine ⟨hok, seenBytes', ⟨hlen', by simp; omega, fun j hj => ?_⟩, by fperm hrep⟩
  rw [List.length_append, List.length_singleton] at hj
  by_cases hltj : j < seen.length
  · rw [List.getElem_append_left hltj]
    refine ⟨(hinv.2.2 j hltj).1, ?_⟩
    have hpre : (seenBytes'.drop (j * 2)).take 2 = (seenBytes.drop (j * 2)).take 2 := by
      simp only [seenBytes', List.append_assoc]
      rw [List.drop_append_of_le_length (by rw [List.length_take, hinv.1]; omega),
        List.take_append_of_le_length (by rw [List.length_drop, List.length_take, hinv.1]; omega)]
      have : ((seenBytes.take (seen.length * 2)).drop (j * 2)).take 2 =
          (seenBytes.drop (j * 2)).take 2 := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      exact this
    rw [hpre]; exact (hinv.2.2 j hltj).2
  · have hjeq : j = seen.length := by omega
    subst hjeq
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    refine ⟨et.isLt, ?_⟩
    have hmid : (seenBytes'.drop (seen.length * 2)).take 2 = Int.toBytes 2 et.toInt := by
      simp only [seenBytes', List.append_assoc]
      have hsbL := hinv.1
      have htkL : (seenBytes.take (seen.length * 2)).length = seen.length * 2 :=
        List.length_take_of_le (by omega)
      rw [List.drop_append, htkL, Nat.sub_self,
        show (seenBytes.take (seen.length * 2)).drop (seen.length * 2) = [] from by
          rw [List.drop_eq_nil_iff]; omega,
        List.nil_append, List.drop_zero,
        List.take_append_of_le_length (by simp [Int.toBytes_length]),
        List.take_of_length_le (by simp [Int.toBytes_length])]
    rw [hmid, BitVec.ofNat_toNat, BitVec.setWidth_eq]

set_option maxHeartbeats 600000 in
/-- Unified WP soundness proof of `cw_validate_nst` against `cwValidateNstSpec ro`. -/
public theorem cw_validate_nst_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "cw_read_u16" (cwReadU16Spec ro)) :
    ∀ a m Q X, cwValidateNstSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ cw_validate_nst_body a m Q X := by
  rintro ⟨bPtr, ml, ⟨⟩⟩ m Q X hpre
  dsimp only [cwValidateNstSpec] at hpre
  unfold Func.wpRoInd cw_validate_nst_body
  by_cases hlt13 : ml.toNat < 13
  · rw [ite_eq_left hlt13] at hpre
    have : ml < 13#64 := by rw [BitVec.lt_def]; simp; exact hlt13
    sym => fsteps_nogrp
  · rw [ite_eq_right hlt13] at hpre
    rcases hpre with ⟨bs, hbsL, hbr, hQ⟩
    have hmax : bs.length < 2 ^ 64 := hbsL ▸ ml.isLt
    have hge13 : ¬ (ml < 13#64) := by rw [BitVec.lt_def]; simp; omega
    unfold validateNstPure at hQ
    rw [ite_eq_right (by omega : ¬ bs.length < 13)] at hQ
    dsimp only at hQ
    have hl8 : loadVal (roLoadMem ro.mem m) i8 (bPtr + 8#64) = some (bs.getD 8 0).toBitVec := by
      have h8 : 8 < bs.length := by omega
      have h := load_byte_of_bytesReadable hbr h8 hmax
      simpa [List.getD, List.getElem?_eq_getElem h8] using h
    let nlen := (bs.getD 8 0).toNat
    have hnlenLt : nlen < 256 := (bs.getD 8 0).toBitVec.isLt
    have hpos1Nat : ((8 : BitVec 64) + (1 : BitVec 64) +
        BitVec.setWidth 64 (bs.getD 8 0).toBitVec).toNat = 9 + nlen := by
      rw [BitVec.toNat_add, show ((8 : BitVec 64) + (1 : BitVec 64)).toNat = 9 from rfl,
        bv_zext_toNat (by decide : 8 ≤ 64), Nat.mod_eq_of_lt (by omega)]; rfl
    sym => fsteps_nogrp; ftactic =>
      refine ⟨(bs.getD 8 0).toBitVec, by simpa using hl8, ?_⟩
      by_cases hp1 : 9 + nlen + 2 > bs.length
      · rw [ite_eq_left hp1] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
        sym => fsteps_nogrp; all_goals tactic => first | exact hQ | omega
      · rw [ite_eq_right hp1] at hQ
        have hp1Bv : (8 : BitVec 64) + (1 : BitVec 64) +
            BitVec.setWidth 64 (bs.getD 8 0).toBitVec = BitVec.ofNat 64 (9 + nlen) :=
          BitVec.eq_of_toNat_eq (by
            rw [hpos1Nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        sym => fsteps_nogrp; ftactic =>
          refine call_cw_read_u16 hU16 hbr (off := 9 + nlen) (by omega) hmax
            (by dsimp only [Arg.val]; rw [hp1Bv]) ?_
          obtain ⟨htlenNat, htlenLt⟩ := bv64_zext16_cwU16_lt bs (9 + nlen)
          let tlen := cwReadU16Nat bs (9 + nlen)
          let pos2 := 9 + nlen + 2
          have hp2Eq : ((8 : BitVec 64) + (1 : BitVec 64) +
              BitVec.setWidth 64 (bs.getD 8 0).toBitVec) + (2 : BitVec 64) =
              BitVec.ofNat 64 pos2 := by
            rw [hp1Bv]; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (2 : BitVec 64).toNat = 2 from rfl,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
          by_cases htBad : tlen = 0 ∨ pos2 + tlen + 2 > bs.length
          · rw [ite_eq_left htBad] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
            have hbadBv : BitVec.setWidth 64 (cwReadU16Bv (bs.getD (9 + nlen) 0)
                (bs.getD (9 + nlen + 1) 0)) = 0#64 ∨
                ml.toNat < (BitVec.ofNat 64 pos2 + BitVec.setWidth 64
                  (cwReadU16Bv (bs.getD (9 + nlen) 0) (bs.getD (9 + nlen + 1) 0)) + 2#64).toNat
                := by
              rcases htBad with ht0 | hgt
              · left; apply BitVec.eq_of_toNat_eq
                dsimp only [tlen] at ht0; rw [htlenNat, ht0]; rfl
              · right
                rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, htlenNat,
                  show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                omega
            sym => fsteps_nogrp; all_goals tactic =>
              first | exact hQ | (rw [hp2Eq] at *; omega) | exact absurd ‹_› ‹_›
          · rw [ite_eq_right htBad] at hQ
            simp only [not_or] at htBad; obtain ⟨htNe0, htFit⟩ := htBad
            let pos3 := pos2 + tlen
            have hp3Eq : BitVec.ofNat 64 pos2 + BitVec.setWidth 64
                (cwReadU16Bv (bs.getD (9 + nlen) 0) (bs.getD (9 + nlen + 1) 0)) =
                BitVec.ofNat 64 pos3 := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, htlenNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
            sym => fsteps_nogrp; ftactic =>
              refine call_cw_read_u16 hU16 hbr (off := pos3) (by omega) hmax
                (by dsimp only [Arg.val]; rw [hp2Eq, hp3Eq]) ?_
              obtain ⟨helenNat, helenLt⟩ := bv64_zext16_cwU16_lt bs pos3
              let elen := cwReadU16Nat bs pos3
              let pos4 := pos3 + 2
              have hp4Eq : BitVec.ofNat 64 pos3 + (2 : BitVec 64) = BitVec.ofNat 64 pos4 := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                  show (2 : BitVec 64).toNat = 2 from rfl, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              by_cases heNe : pos4 + elen ≠ bs.length
              · rw [ite_eq_left (bne_iff_ne.mpr heNe)] at hQ
                simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                have hneBv : BitVec.ofNat 64 pos4 + BitVec.setWidth 64
                    (cwReadU16Bv (bs.getD pos3 0) (bs.getD (pos3 + 1) 0)) ≠ ml := by
                  intro h; apply heNe
                  have := congrArg BitVec.toNat h
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, helenNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
                  omega
                sym => fsteps_nogrp; all_goals tactic =>
                  first | exact hQ | (rw [hp2Eq, hp3Eq, hp4Eq] at *; exact absurd ‹_› hneBv)
              · have heEq : pos4 + elen = bs.length := Classical.not_not.mp heNe
                rw [ite_eq_right (by simp [heEq] : ¬ (pos4 + elen != bs.length) = true)] at hQ
                have hendEq : BitVec.ofNat 64 pos4 + BitVec.setWidth 64
                    (cwReadU16Bv (bs.getD pos3 0) (bs.getD (pos3 + 1) 0)) = ml := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, helenNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                sym => fsteps_nogrp; ftactic =>
                  rename_i seenPtr seenBs _ hseenL hseenRo _ hmSeenAll _ _
                    _ _ _ hpk1 _ _ _ _ hpk2 _ _ _ _ hpk3 _ mS0 pkS0 _ hpk4 hmS0
                  have hseenRo32 : ∀ sb : List UInt8, sb.length = 32 →
                      (sb.At seenPtr).inter ro.mem = ∅ := fun sb hsb =>
                    mem_inter_empty_iff.mpr fun k hk =>
                      mem_inter_empty_iff.mp hseenRo k (by simpa [mem_At_iff, hseenL, hsb] using hk)
                  let InvExt : Tup Val [i64, i64] → Mem 64 → Prop := fun (pBv, nsBv, ()) mL =>
                    ∃ (seenBytes : List UInt8) (seen : List Nat),
                      pBv.toNat ≤ bs.length ∧ nsBv.toNat = seen.length ∧
                      SeenInv seenBytes seen ∧
                      (Eq m ⋆ Eq (seenBytes.At seenPtr)) mL ∧
                      validateNstExtsAux (bs.length - pBv.toNat) bs pBv.toNat bs.length seen =
                        validateNstExtsAux elen bs pos4 (pos4 + elen) []
                  refine wpRoInd_loop_inv InvExt (fun (pBv, _, ()) _ => bs.length - pBv.toNat)
                    (fun J hJ => ?_) (fun J (pBv, nsBv, ()) mL hInv hIH => ?_)
                  · sym => fsteps_nogrp; tactic =>
                      have hp4Nat : (BitVec.ofNat 64 pos4).toNat = pos4 := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      refine ⟨pkS0, [], by rw [hp2Eq, hp3Eq, hp4Eq, hp4Nat]; omega, rfl,
                        ⟨by rw [hpk4, hpk3, hpk2, hpk1, hseenL], by simp,
                          fun j hj => by simp at hj⟩, hmS0, ?_⟩
                      rw [hp2Eq, hp3Eq, hp4Eq, hp4Nat, show bs.length - pos4 = elen by omega, heEq]
                  · rcases hInv with ⟨seenBytes, seen, hpLe, hnsEq, hSInv, hmL, hvalEq⟩
                    dsimp only [Blocks.get_here]
                    have hpopL : (Eq m ⋆ region seenPtr 32) mL :=
                      sep_mono_r (fun _ h => ⟨seenBytes, hSInv.1, h.symm⟩) hmL
                    have hbrL : BytesReadable ro mL bPtr bs :=
                      bytesReadable_of_sep_eq_l hbr (hseenRo32 seenBytes hSInv.1) hmL
                    by_cases hplt : pBv.toNat < bs.length
                    · have hfuel : bs.length - pBv.toNat = (bs.length - pBv.toNat - 1) + 1 := by
                        omega
                      rw [hfuel] at hvalEq
                      simp only [validateNstExtsAux, show ¬ (pBv.toNat ≥ bs.length) by omega,
                        ↓reduceIte] at hvalEq
                      by_cases h4 : pBv.toNat + 4 > bs.length
                      · rw [ite_eq_left h4] at hvalEq
                        have hresF : validateNstExtsAux elen bs pos4 (pos4 + elen) [] = false :=
                          hvalEq.symm
                        rw [hresF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                        sym => fsteps_nogrp; ftactic =>
                          refine ⟨m, hpopL, ?_⟩; sym => fsteps_nogrp
                      · rw [ite_eq_right h4] at hvalEq
                        have hpBvEq : pBv = BitVec.ofNat 64 pBv.toNat := by
                          apply BitVec.eq_of_toNat_eq; simp
                        sym => fsteps_nogrp; ftactic =>
                          refine call_cw_read_u16 hU16 hbrL (off := pBv.toNat) (by omega) hmax
                            (by dsimp only [Arg.val]; congr 1) ?_
                          have hp2Bv : bPtr + pBv + (2 : BitVec 64) =
                              bPtr + BitVec.ofNat 64 (pBv.toNat + 2) := by
                            rw [BitVec.add_assoc]; rfl
                          sym => fsteps_nogrp; ftactic =>
                            refine call_cw_read_u16 hU16 hbrL (off := pBv.toNat + 2) (by omega) hmax
                              (by dsimp only [Arg.val]; exact hp2Bv) ?_
                            obtain ⟨helNat, helLt⟩ := bv64_zext16_cwU16_lt bs (pBv.toNat + 2)
                            let etBv := cwReadU16Bv (bs.getD pBv.toNat 0)
                              (bs.getD (pBv.toNat + 1) 0)
                            have hetNat : etBv.toNat = cwReadU16Nat bs pBv.toNat :=
                              cwReadU16Bv_toNat _ _
                            have hpNextNat : (pBv + (4 : BitVec 64) +
                                BitVec.setWidth 64 (cwReadU16Bv (bs.getD (pBv.toNat + 2) 0)
                                  (bs.getD (pBv.toNat + 2 + 1) 0))).toNat =
                                pBv.toNat + 4 + cwReadU16Nat bs (pBv.toNat + 2) := by
                              rw [BitVec.toNat_add, BitVec.toNat_add,
                                show (4 : BitVec 64).toNat = 4 from rfl, helNat,
                                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                            by_cases helOob : pBv.toNat + 4 + cwReadU16Nat bs (pBv.toNat + 2) >
                                bs.length
                            · rw [ite_eq_left helOob] at hvalEq
                              have hresF : validateNstExtsAux elen bs pos4 (pos4 + elen) [] =
                                  false := hvalEq.symm
                              rw [hresF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                              sym => fsteps_nogrp; all_goals ftactic =>
                                first
                                | (refine ⟨m, hpopL, ?_⟩; sym => fsteps_nogrp)
                                | (have h4' : (4 : BitVec 64).toNat = 4 := rfl
                                   have h16' : (cwReadU16Bv (bs.getD (pBv.toNat + 2) 0)
                                     (bs.getD (pBv.toNat + 2 + 1) 0)).toNat =
                                     cwReadU16Nat bs (pBv.toNat + 2) := cwReadU16Bv_toNat _ _
                                   simp only [h4', h16'] at *; omega)
                            · rw [ite_eq_right helOob] at hvalEq
                              sym => fsteps_nogrp; ftactic =>
                                let InvDup : Tup Val [i64] → Mem 64 → Prop := fun (jBv, ()) mD =>
                                  jBv.toNat ≤ seen.length ∧ mD = mL ∧
                                  (seen.take jBv.toNat).contains etBv.toNat = false
                                refine wpRoInd_loop_inv InvDup
                                  (fun (jBv, ()) _ => seen.length - jBv.toNat)
                                  (fun Jd hJd => ?_) (fun Jd (jBv, ()) mD hInvD hIHD => ?_)
                                · sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, rfl, rfl⟩
                                · rcases hInvD with ⟨hjLe, rfl, hnoDup⟩
                                  dsimp only [Blocks.get_here]
                                  by_cases hjlt : jBv.toNat < seen.length
                                  · have hloadJ := seenInv_load (ro := ro) hSInv hjlt hmL
                                    have hidx : seenPtr + jBv * 2#64 =
                                        seenPtr + BitVec.ofNat 64 (jBv.toNat * 2) := by
                                      congr 1
                                    sym => fsteps_nogrp; ftactic =>
                                      refine ⟨BitVec.ofNat 16 seen[jBv.toNat],
                                        by simpa [hidx] using hloadJ, ?_⟩
                                      by_cases hdup : seen[jBv.toNat] = etBv.toNat
                                      · have hcontT : seen.contains (cwReadU16Nat bs pBv.toNat) =
                                            true := by
                                          rw [← hetNat, ← hdup, List.contains_eq_mem]
                                          exact decide_eq_true (List.getElem_mem hjlt)
                                        rw [ite_eq_left hcontT] at hvalEq
                                        have hresF : validateNstExtsAux elen bs pos4
                                            (pos4 + elen) [] = false := hvalEq.symm
                                        rw [hresF] at hQ
                                        simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                                        have heq16 : BitVec.ofNat 16 seen[jBv.toNat] = etBv := by
                                          apply BitVec.eq_of_toNat_eq
                                          rw [BitVec.toNat_ofNat, hdup, Nat.mod_eq_of_lt etBv.isLt]
                                        sym => fsteps_nogrp; ftactic =>
                                          refine ⟨m, hpopL, ?_⟩; sym => fsteps_nogrp
                                      · have hne16 : BitVec.ofNat 16 seen[jBv.toNat] ≠ etBv := by
                                          intro h; apply hdup
                                          have := congrArg BitVec.toNat h
                                          rw [BitVec.toNat_ofNat,
                                            Nat.mod_eq_of_lt (hSInv.2.2 jBv.toNat hjlt).1] at this
                                          exact this
                                        have hne32 : BitVec.setWidth 32
                                            (BitVec.ofNat 16 seen[jBv.toNat]) ≠
                                            BitVec.setWidth 32 etBv := by
                                          intro h; apply hne16; apply BitVec.eq_of_toNat_eq
                                          have := congrArg BitVec.toNat h
                                          rwa [bv_zext_toNat (by decide : 16 ≤ 32),
                                            bv_zext_toNat (by decide : 16 ≤ 32)] at this
                                        have hjInc : (jBv + (1 : BitVec 64)).toNat =
                                            jBv.toNat + 1 := by
                                          rw [BitVec.toNat_add,
                                            show (1 : BitVec 64).toNat = 1 from rfl,
                                            Nat.mod_eq_of_lt (by omega)]
                                        sym =>
                                          fsteps_nogrp
                                          · tactic => omega
                                          · tactic =>
                                              refine ⟨by omega, rfl, ?_⟩
                                              rw [hjInc, List.take_succ_eq_append_getElem hjlt]
                                              simp only [List.contains_eq_mem,
                                                decide_eq_false_iff_not, List.mem_append,
                                                List.mem_singleton, not_or] at hnoDup ⊢
                                              exact ⟨hnoDup, fun h => hdup h.symm⟩
                                  · have hjEq : jBv.toNat = seen.length := by omega
                                    have hnotCont : seen.contains (cwReadU16Nat bs pBv.toNat) =
                                        false := by
                                      rw [← hetNat]; rwa [hjEq, List.take_length] at hnoDup
                                    rw [ite_eq_right (by
                                      intro h; change seen.contains _ = true at h
                                      rw [hnotCont] at h; contradiction)] at hvalEq
                                    by_cases hns16 : seen.length < 16
                                    · rw [ite_eq_left hns16] at hvalEq
                                      obtain ⟨hstOk, seenBytes', hSInv', hmL'⟩ :=
                                        seenInv_store (et := etBv) hSInv hns16 hmL
                                      have hidx : seenPtr + nsBv * 2#64 =
                                          seenPtr + BitVec.ofNat 64 (seen.length * 2) := by
                                        congr 1; apply BitVec.eq_of_toNat_eq
                                        rw [BitVec.toNat_mul, hnsEq,
                                          show (2#64 : BitVec 64).toNat = 2 from rfl,
                                          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                      have hnsInc : (nsBv + (1 : BitVec 64)).toNat =
                                          (seen ++ [etBv.toNat]).length := by
                                        rw [BitVec.toNat_add, hnsEq,
                                          show (1 : BitVec 64).toNat = 1 from rfl,
                                          Nat.mod_eq_of_lt (by omega), List.length_append,
                                          List.length_singleton]
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => omega
                                        · tactic =>
                                            have hmL'' : (Eq m ⋆ Eq (seenBytes'.At seenPtr))
                                                (Mem.storeInt mD (seenPtr + nsBv * 2#64) 2
                                                  etBv.toInt) := by
                                              change (Eq m ⋆ Eq (seenBytes'.At seenPtr))
                                                (Mem.storeInt mD _ 2 etBv.toInt) at hmL'
                                              rwa [← hidx] at hmL'
                                            refine ⟨seenBytes', seen ++ [etBv.toNat], by omega,
                                              hnsInc, hSInv', hmL'', ?_⟩
                                            rw [hpNextNat,
                                              validateNstExtsAux_fuel_irrel bs bs.length
                                                (bs.length - (pBv.toNat + 4 +
                                                  cwReadU16Nat bs (pBv.toNat + 2))) _ _ _
                                                (bs.length - pBv.toNat - 1) rfl (Nat.le_refl _)
                                                (by omega)]
                                            simpa [hetNat] using hvalEq
                                    · rw [ite_eq_right hns16] at hvalEq
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => omega
                                        · tactic =>
                                            refine ⟨seenBytes, seen, by omega, hnsEq, hSInv, hmL,
                                              ?_⟩
                                            rw [hpNextNat,
                                              validateNstExtsAux_fuel_irrel bs bs.length
                                                (bs.length - (pBv.toNat + 4 +
                                                  cwReadU16Nat bs (pBv.toNat + 2))) _ _ _
                                                (bs.length - pBv.toNat - 1) rfl (Nat.le_refl _)
                                                (by omega)]
                                            exact hvalEq
                    · have hpEq : pBv.toNat = bs.length := by omega
                      rw [hpEq, Nat.sub_self] at hvalEq
                      simp only [validateNstExtsAux, beq_self_eq_true] at hvalEq
                      rw [← hvalEq] at hQ; simp only [↓reduceIte] at hQ
                      sym => fsteps_nogrp; ftactic =>
                        refine ⟨m, hpopL, ?_⟩; sym => fsteps_nogrp

#assert_std3 cw_validate_nst_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
