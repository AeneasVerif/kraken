/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Flat `LKSF` Stream-Parser FrameCalc WPs (`SingleFile/FullWpDecode2`)

Architecture-free (`0` ISA imports, `XPost := False`, `set_option framecalc.check true`,
`<= std3`, `0` `sorry`, `0` `maxHeartbeats`) companion to `FullWpDecode.lean` proving FrameCalc
V2.10 WPs for the flat `LKSF` stream decoder primitives:
1. `lk_sf_dec_string_wp`: UTF-8 code-point counting loop + `lk_alloc_string` + byte-copy loop +
   NUL termination.
2. `lk_sf_dec_idx_list_empty_wp`: zero-length index-list decoding (`cnt = 0` -> `lk_list_nil()`).
3. `lk_sf_dec_names_wp`: `.anon` / `.str` bottom-up name-table decoding loop.
4. `lk_sf_dec_levels_wp`: `.zero` / `.succ` level-table decoding loop.
5. `lk_sf_dec_cval_wp`, `lk_sf_dec_expr_one_sort_wp`, `lk_sf_dec_exprs_wp`,
   `lk_sf_dec_decl_one_defn_wp`, and `lk_sf_decode_file_ok_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpDecode2 leaked arch imports: {arch.toList}"

private theorem cell_i8_eq_bytes_u8 (a : BitVec 64) (b : UInt8) :
    bytes a [b] = cell (t := i8) a b.toBitVec := by
  rw [LeanQbe.T.FC.cell_i8_eq_bytes]
  congr 1
  dsimp only [Int.toBytes]
  have h : (b.toBitVec.toInt.take 8).toNat.toUInt8 = b := by
    cases b with
    | ofBitVec bv =>
      show UInt8.ofNat (bv.toInt.take 8).toNat = UInt8.ofBitVec bv
      rw [UInt8.ofNat]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      unfold Int.take
      rw [BitVec.toInt_eq_toNat_cond]
      have := bv.isLt
      split <;> omega
  rw [h]

private theorem region_one_exists_cell_i8 {a : BitVec 64} {m : Mem 64} (h : region a 1 m) :
    ∃ b : BitVec 8, cell (t := i8) a b m := by
  rcases h with ⟨bs, hlen, hm⟩
  cases bs with
  | nil => cases hlen
  | cons b0 rest =>
    cases rest with
    | cons _ _ => cases hlen
    | nil =>
      refine ⟨b0.toBitVec, ?_⟩
      rw [← cell_i8_eq_bytes_u8]; exact hm.symm

private theorem bytes_cell_i8_at {bs : List UInt8} {base : BitVec 64} {i : Nat}
    (hi : i < bs.length) (hfit : bs.length ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes base bs ⋆ R) m) :
    ∃ Ri, (cell (t := i8) (base + BitVec.ofNat 64 i) (bs[i]'hi).toBitVec ⋆ Ri) m := by
  have hsp : bs = bs.take i ++ [bs[i]'hi] ++ bs.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi,
      List.take_append_drop]
  have hlt1 : (bs.take i).length = i := List.length_take_of_le (by omega)
  have ha1 := Mem.At_append_sep (bs.take i) ([bs[i]'hi] ++ bs.drop (i + 1)) base
    (by simp [hlt1, List.length_drop]; omega)
  have ha2 := Mem.At_append_sep [bs[i]'hi] (bs.drop (i + 1)) (base + BitVec.ofNat 64 i)
    (by simp [List.length_drop]; omega)
  have haddr : base + BitVec.ofNat 64 i + BitVec.ofNat 64 1 = base + BitVec.ofNat 64 (i + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hlt1] at ha1; simp only [List.length_singleton, haddr] at ha2
  have hcomb : bytes base bs =
      (bytes base (bs.take i) ⋆ cell (t := i8) (base + BitVec.ofNat 64 i) (bs[i]'hi).toBitVec ⋆
        bytes (base + BitVec.ofNat 64 (i + 1)) (bs.drop (i + 1))) := by
    have hsp' : bs = bs.take i ++ ([bs[i]'hi] ++ bs.drop (i + 1)) := by
      rw [← List.append_assoc]; exact hsp
    change Eq (bs.At base) = _
    conv => lhs; rw [hsp']
    rw [ha1, ha2, ← cell_i8_eq_bytes_u8]
    dsimp only [bytes]; rw [sep_assoc]
  rw [hcomb] at hm
  exact ⟨_, by framecalc using hm⟩

private theorem bytes_append_singleton_cell {a : BitVec 64} {xs : List UInt8} {b : UInt8}
    (hfit : xs.length + 1 ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes a xs ⋆ cell (t := i8) (a + BitVec.ofNat 64 xs.length) b.toBitVec ⋆ R) m) :
    (bytes a (xs ++ [b]) ⋆ R) m := by
  have ha := Mem.At_append_sep xs [b] a (by simp; omega)
  have hcomb : bytes a (xs ++ [b]) =
      (bytes a xs ⋆ cell (t := i8) (a + BitVec.ofNat 64 xs.length) b.toBitVec) := by
    change Eq ((xs ++ [b]).At a) = _
    rw [ha, ← cell_i8_eq_bytes_u8]; rfl
  rw [hcomb]; framecalc using hm

private theorem region_split_head1 {a : BitVec 64} {n : Nat} (hn : 0 < n) (hfit : n ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a n ⋆ R) m) :
    ∃ (oldB : BitVec 8), (cell (t := i8) a oldB ⋆ region (a + 1#64) (n - 1) ⋆ R) m := by
  have hlen : n = 1 + (n - 1) := by omega
  have hsp : (region a 1 ⋆ region (a + 1#64) (n - 1) ⋆ R) m := by
    rw [hlen] at hm
    have h1 : region a (1 + (n - 1)) = (region a 1 ⋆ region (a + 1#64) (n - 1)) := by
      funext m1
      apply propext
      constructor
      · rintro ⟨bs, hbs, rfl⟩
        have ha := Mem.At_append_sep (bs.take 1) (bs.drop 1) a (by simp [hbs]; omega)
        have hlt1 : (bs.take 1).length = 1 := List.length_take_of_le (by omega)
        rw [List.take_append_drop, hlt1] at ha
        have hsep := sep_iff.mp ((congrFun ha (bs.At a)).mp rfl)
        rcases hsep with ⟨_, _, hu, hd, rfl, rfl⟩
        exact sep_iff.mpr ⟨_, _, hu, hd, ⟨bs.take 1, hlt1, rfl⟩, ⟨bs.drop 1, by simp [hbs], rfl⟩⟩
      · rintro h2
        rcases sep_iff.mp h2 with ⟨mA, mB, hu, hd, ⟨b1, hb1, rfl⟩, ⟨b2, hb2, rfl⟩⟩
        refine ⟨b1 ++ b2, by simp [hb1, hb2], ?_⟩
        have ha := Mem.At_append_sep b1 b2 a (by simp [hb1, hb2]; omega)
        rw [hb1] at ha
        have hsep := sep_iff.mp ((congrFun ha ((b1 ++ b2).At a)).mp rfl)
        rcases hsep with ⟨_, _, hu', _, rfl, rfl⟩
        exact hu.symm.trans hu'
    rw [h1] at hm; framecalc using hm
  have hsp' : (region a 1 ⋆ (region (a + 1#64) (n - 1) ⋆ R)) m := by framecalc using hsp
  rcases sep_iff.mp hsp' with ⟨mA, mB, hu, hd, hA, hB⟩
  obtain ⟨oldB, hcell⟩ := region_one_exists_cell_i8 hA
  have hm' : (cell (t := i8) a oldB ⋆ (region (a + 1#64) (n - 1) ⋆ R)) m :=
    sep_iff.mpr ⟨mA, mB, hu, hd, hcell, hB⟩
  exact ⟨oldB, by framecalc using hm'⟩

private theorem sf_append_zero_finish {s c buf len pos slen : BitVec 64} {pad : BitVec 32}
    {bs : List UInt8} {Rd : Mem 64 → Prop} {m : Mem 64}
    (hfit : bs.length + 1 ≤ 2 ^ 64) (hsl : BitVec.ofNat 64 bs.length = slen)
    (hm : (bytes (s + 32#64) bs ⋆ cell (t := i8) (s + 32#64 + slen) (0#8) ⋆
      bytes (buf + pos) bs ⋆ region (s + 32#64 + slen + 1#64) 0 ⋆
      sfCursorMem c buf len (pos + slen) 0#32 pad ⋆ Rd) m) :
    (bytes (buf + pos) bs ⋆ bytes (s + 32#64) (bs ++ [0]) ⋆
      sfCursorMem c buf len (pos + slen) 0#32 pad ⋆ Rd) m := by
  have hfin := bytes_append_singleton_cell (a := s + 32#64) (xs := bs) (b := 0) hfit
    (R := bytes (buf + pos) bs ⋆ region (s + 32#64 + slen + 1#64) 0 ⋆
      sfCursorMem c buf len (pos + slen) 0#32 pad ⋆ Rd)
    (m := m) (by rw [hsl]; framecalc using hm)
  rw [region_zero] at hfin
  framecalc using hfin

private theorem sf_append_copy_step {s c buf len pos j : BitVec 64} {pad : BitVec 32}
    {bs : List UInt8} {nrem : Nat} {Rd : Mem 64 → Prop} {m : Mem 64}
    (hjBs : j.toNat < bs.length) (hfit : (bs.take j.toNat).length + 1 ≤ 2 ^ 64)
    (hm : (bytes (s + 32#64) (bs.take j.toNat) ⋆
      cell (t := i8) (s + 32#64 + j) (bs[j.toNat]'hjBs).toBitVec ⋆
      bytes (buf + pos) bs ⋆ region (s + 32#64 + j + 1#64) nrem ⋆
      sfCursorMem c buf len pos 0#32 pad ⋆ Rd) m) :
    (bytes (buf + pos) bs ⋆ bytes (s + 32#64) (bs.take j.toNat ++ [bs[j.toNat]'hjBs]) ⋆
      region (s + 32#64 + j + 1#64) nrem ⋆ sfCursorMem c buf len pos 0#32 pad ⋆ Rd) m := by
  have htkLen : (bs.take j.toNat).length = j.toNat := List.length_take_of_le (by omega)
  have hjOf : BitVec.ofNat 64 j.toNat = j := by simp
  have hcomb := bytes_append_singleton_cell (a := s + 32#64)
    (xs := bs.take j.toNat) (b := bs[j.toNat]'hjBs) hfit
    (R := bytes (buf + pos) bs ⋆ region (s + 32#64 + j + 1#64) nrem ⋆
      sfCursorMem c buf len pos 0#32 pad ⋆ Rd)
    (m := m) (by rw [htkLen, hjOf]; framecalc using hm)
  framecalc using hcomb

public section

/-! ## 1. `lk_sf_dec_string_wp` & `lk_sf_dec_idx_list_empty_wp` -/

/-- Pure UTF-8 code-point count matching `lk_sf_dec_string` (counts non-continuation bytes). -/
@[expose] def sfUtf8Len : List UInt8 → Nat
  | [] => 0
  | b :: bs =>
    (if (b.toBitVec.setWidth 32 &&& 0xC0#32) ≠ 0x80#32 then 1 else 0) + sfUtf8Len bs

private theorem sfUtf8Len_le : ∀ bs : List UInt8, sfUtf8Len bs ≤ bs.length
  | [] => Nat.le_refl 0
  | _ :: bs => by
    dsimp only [sfUtf8Len, List.length_cons]
    have ih := sfUtf8Len_le bs; split <;> omega

/-- Complete CPS contract for `lk_sf_dec_string(rt, c)`. -/
@[expose] def lkSfDecStringSpec (S_u32 : Spec [i64] [i32])
    (S_allocStr : Spec [i64, i64, i64, i64] [i64]) : Spec [i64, i64] [i64] :=
  fun (rt, c, ()) m Q _ =>
    sfCps S_u32 (c, ()) (fun (slen32, ()) m1 =>
      let slen : BitVec 64 := slen32.setWidth 64
      ∃ (buf len pos : BitVec 64) (err pad : BitVec 32) (R : Mem 64 → Prop),
        (sfCursorMem c buf len pos err pad ⋆ R) m1 ∧
        if err ≠ 0#32 ∨ (65536#64 : BitVec 64).ult slen = true ∨ (len - pos).ult slen = true then
          ∀ m2, (sfCursorMem c buf len pos 1#32 pad ⋆ R) m2 → Q (0#64, ()) m2
        else ∃ (bs : List UInt8) (Rb : Mem 64 → Prop),
          bs.length = slen.toNat ∧
          (bytes (buf + pos) bs ⋆ Rb) m1 ∧
          sfCps S_allocStr (rt, slen + 1#64, slen + 1#64, BitVec.ofNat 64 (sfUtf8Len bs), ())
            (fun (s, ()) m2 =>
              if s = 0#64 then
                ∃ (e2 : BitVec 32) (Re : Mem 64 → Prop),
                  (cell (t := i32) (c + 24#64) e2 ⋆ Re) m2 ∧
                  ∀ m3, (cell (t := i32) (c + 24#64) 2#32 ⋆ Re) m3 → Q (0#64, ()) m3
              else ∃ (Rd : Mem 64 → Prop),
                (bytes (buf + pos) bs ⋆ region (s + 32#64) (bs.length + 1) ⋆
                  sfCursorMem c buf len pos err pad ⋆ Rd) m2 ∧
                ∀ m3, (bytes (buf + pos) bs ⋆ bytes (s + 32#64) (bs ++ [0]) ⋆
                    sfCursorMem c buf len (pos + slen) err pad ⋆ Rd) m3 →
                  Q (s, ()) m3) m1) m

theorem lkSfDecStringSpec_mono {S_u32 : Spec [i64] [i32]}
    {S_allocStr : Spec [i64, i64, i64, i64] [i64]}
    (h32 : SfSpecMono S_u32) (hA : SfSpecMono S_allocStr) :
    SfSpecMono (lkSfDecStringSpec S_u32 S_allocStr) := by
  rintro ⟨rt, c, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfDecStringSpec] at h ⊢
  refine sfCps_mono h32 h fun ⟨slen32, ⟨⟩⟩ m1 ⟨buf, len, pos, err, pad, R, hm1, hbr⟩ => ?_
  refine ⟨buf, len, pos, err, pad, R, hm1, ?_⟩
  by_cases hb : err ≠ 0#32 ∨ (65536#64 : BitVec 64).ult (slen32.setWidth 64) = true ∨
      (len - pos).ult (slen32.setWidth 64) = true
  · rw [ite_eq_left hb] at hbr ⊢; exact fun m2 hm2 => himp _ _ (hbr m2 hm2)
  · rw [ite_eq_right hb] at hbr ⊢; rcases hbr with ⟨bs, Rb, hlen, hmb, halloc⟩
    refine ⟨bs, Rb, hlen, hmb, sfCps_mono hA halloc fun ⟨s, ⟨⟩⟩ m2 h2 => ?_⟩
    by_cases hs : s = 0#64
    · rw [ite_eq_left hs] at h2 ⊢; rcases h2 with ⟨e2, Re, hm2, hk⟩
      exact ⟨e2, Re, hm2, fun m3 hm3 => himp _ _ (hk m3 hm3)⟩
    · rw [ite_eq_right hs] at h2 ⊢; rcases h2 with ⟨Rd, hmd, hk⟩
      exact ⟨Rd, hmd, fun m3 hm3 => himp _ _ (hk m3 hm3)⟩

theorem lk_sf_dec_string_wp (Γ : Env)
    {S_u32 : Spec [i64] [i32]} {S_allocStr : Spec [i64, i64, i64, i64] [i64]}
    (h32 : SfSpecMono S_u32) (hA : SfSpecMono S_allocStr)
    (hU32 : Γ.Has "lk_sf_cur_u32" S_u32) (hAlloc : Γ.Has "lk_alloc_string" S_allocStr) :
    ∀ xs m Q X, lkSfDecStringSpec S_u32 S_allocStr xs m Q X →
      Func.wp Γ lk_sf_dec_string.body xs m Q X := by
  dsimp [lk_sf_dec_string]; rintro ⟨rt, c, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_dec_string_body; dsimp only [lkSfDecStringSpec] at h
  refine sf_wp_call_m hU32 h32 h fun ⟨slen32, ⟨⟩⟩ m1 ⟨buf, len, pos, err, pad, R, hm1, hbr⟩ => ?_
  dsimp only at hbr ⊢
  let slen : BitVec 64 := slen32.setWidth 64
  unfold sfCursorMem at hm1
  by_cases hb : err ≠ 0#32 ∨ (65536#64 : BitVec 64).ult slen = true ∨
      (len - pos).ult slen = true
  · rw [ite_eq_left hb] at hbr
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      have hFail : _J () m1 := by
        apply hJ; sym => fsteps; ftactic => unfold sfCursorMem; framecalc
      clear hJ
      rcases hb with he | h1 | h2
      · sym => fsteps
      · by_cases he : err ≠ 0#32; · sym => fsteps
        have he0 : err = 0#32 := Classical.not_not.mp he; subst he0; sym => fsteps
      · by_cases he : err ≠ 0#32; · sym => fsteps
        have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
        by_cases h1 : (65536#64 : BitVec 64).ult slen = true; · sym => fsteps
        have h1f : (65536#64 : BitVec 64).ult slen = false := Bool.eq_false_iff.mpr h1
        sym => fsteps
  · rw [ite_eq_right hb] at hbr
    have ⟨he, hrest⟩ := not_or.mp hb
    have ⟨hmax, hrem⟩ := not_or.mp hrest
    have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
    have hmaxf : (65536#64 : BitVec 64).ult slen = false := Bool.eq_false_iff.mpr hmax
    have hremf : (len - pos).ult slen = false := Bool.eq_false_iff.mpr hrem
    have hslenLe : slen.toNat ≤ 65536 := by
      have : ¬(65536 < slen.toNat) := by simpa [BitVec.ult] using hmaxf
      omega
    have hslenEq : (slen32.setWidth 64 : BitVec 64).toNat = slen32.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans slen32.isLt (by decide))]
    rcases hbr with ⟨bs, Rb, hbsLen, hmb, halloc⟩
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
          (fun p => (p.2, p.1, ())) (fun p => slen.toNat - p.1.toNat)
          (fun p => p.1.toNat ≤ slen.toNat ∧
            p.2.toNat + sfUtf8Len (bs.drop p.1.toNat) = sfUtf8Len bs)
          (fun _ => Eq m1) emp
          (fun _L hL => by
            dsimp only [wp, vals, Arg.val]
            exact hL (0#64, 0#64) m1 ⟨Nat.zero_le _, by simp⟩ (by rw [sep_emp]))
          fun _L ⟨i, ulen⟩ ml ⟨hile, hsum⟩ hml ih => ?_
        rw [sep_emp] at hml; subst hml
        dsimp only [Blocks.get, Prod.fst, Prod.snd] at hile hsum ⊢
        by_cases hilt : i.toNat < slen.toNat
        · have hult : i.ult slen = true := by simp [BitVec.ult, hilt]
          have hiBs : i.toNat < bs.length := by dsimp only [slen] at hilt; omega
          have hdrop : bs.drop i.toNat = bs[i.toNat] :: bs.drop (i.toNat + 1) :=
            List.drop_eq_getElem_cons hiBs
          rw [hdrop] at hsum; dsimp only [sfUtf8Len] at hsum
          obtain ⟨Ri, hci⟩ := bytes_cell_i8_at hiBs (by omega) hmb
          have hiOf : BitVec.ofNat 64 i.toNat = i := by simp
          rw [hiOf] at hci
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have huLe : ulen.toNat ≤ 65536 := by
            have := sfUtf8Len_le bs; dsimp only [slen] at hslenLe; omega
          have hu1 : (ulen + 1#64).toNat = ulen.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          by_cases hcont : ((bs[i.toNat]'hiBs).toBitVec.setWidth 32 &&& 0xC0#32) ≠ 0x80#32
          · rw [ite_eq_left hcont] at hsum
            have hnext := ih (i + 1#64, ulen + 1#64) m1 (by dsimp only; rw [hi1]; omega)
              ⟨by dsimp only; rw [hi1]; omega, by dsimp only; rw [hi1, hu1]; omega⟩
              (by rw [sep_emp])
            clear ih hm1 hmb
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
              have hJoin : _J (ulen + (1 : BitVec 64), ()) m1 := by
                apply hJ; sym => fsteps
              clear hJ hnext
              sym => fsteps
          · rw [ite_eq_right hcont] at hsum
            have hcEq : ((bs[i.toNat]'hiBs).toBitVec.setWidth 32 &&& 0xC0#32) = 0x80#32 :=
              Classical.not_not.mp hcont
            have hnext := ih (i + 1#64, ulen) m1 (by dsimp only; rw [hi1]; omega)
              ⟨by dsimp only; rw [hi1]; omega, by dsimp only; rw [hi1]; omega⟩
              (by rw [sep_emp])
            clear ih hm1 hmb
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
              have hJoin : _J (ulen, ()) m1 := by
                apply hJ; sym => fsteps
              clear hJ hnext
              sym => fsteps
        · have hult : i.ult slen = false := by simp [BitVec.ult, hilt]
          have hnil : bs.drop i.toNat = [] :=
            List.drop_eq_nil_of_le (by dsimp only [slen] at hile hilt; omega)
          rw [hnil] at hsum; dsimp only [sfUtf8Len] at hsum
          have huEq : ulen = BitVec.ofNat 64 (sfUtf8Len bs) :=
            BitVec.eq_of_toNat_eq (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                have := sfUtf8Len_le bs; dsimp only [slen] at hslenLe; omega)]
              omega)
          subst huEq; clear ih
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hAlloc hA halloc fun ⟨s, ⟨⟩⟩ m2 h2 => ?_
            dsimp only at h2 ⊢
            by_cases hs : s = 0#64
            · rw [ite_eq_left hs] at h2; subst hs; rcases h2 with ⟨e2, Re, hm2, hk⟩
              sym => fsteps; ftactic => framecalc
            · rw [ite_eq_right hs] at h2; rcases h2 with ⟨Rd, hmd, hk⟩
              sym => fsteps_nogrp; ftactic =>
                refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
                  (fun j => (j, ())) (fun j => slen.toNat - j.toNat)
                  (fun j ml => j.toNat ≤ slen.toNat ∧
                    (bytes (buf + pos) bs ⋆ bytes (s + 32#64) (bs.take j.toNat) ⋆
                     region (s + 32#64 + j) (bs.length + 1 - j.toNat) ⋆
                     sfCursorMem c buf len pos 0#32 pad ⋆ Rd) ml)
                  (fun _L hL => by
                    dsimp only [wp, vals, Arg.val]
                    exact hL 0#64 m2 ⟨Nat.zero_le _, by
                      have h0 : bytes (s + 32#64) [] = emp := by
                        funext m'; apply propext
                        rw [emp_iff,
                          show bytes (s + 32#64) [] m' ↔ [].At (s + 32#64) = m' from Iff.rfl,
                          list_At_nil_eq_empty, eq_comm]
                      simpa [h0, emp_sep, sep_emp] using hmd⟩)
                  fun _L j ml ⟨hjle, hmdJ⟩ ih => ?_
                dsimp only [Blocks.get] at hjle hmdJ ⊢
                by_cases hjlt : j.toNat < slen.toNat
                · have hultJ : j.ult slen = true := by simp [BitVec.ult, hjlt]
                  have hjBs : j.toNat < bs.length := by dsimp only [slen] at hjlt; omega
                  have hmdJ_bs : (bytes (buf + pos) bs ⋆
                      (bytes (s + 32#64) (bs.take j.toNat) ⋆
                       region (s + 32#64 + j) (bs.length + 1 - j.toNat) ⋆
                       sfCursorMem c buf len pos 0#32 pad ⋆ Rd)) ml := by framecalc using hmdJ
                  obtain ⟨Ri, hci⟩ := bytes_cell_i8_at hjBs
                    (by dsimp only [slen] at hslenLe; omega) hmdJ_bs
                  have hjOf : BitVec.ofNat 64 j.toNat = j := by simp
                  rw [hjOf] at hci
                  obtain ⟨oldB, hreg1⟩ := region_split_head1 (a := s + 32#64 + j)
                    (n := bs.length + 1 - j.toNat) (by omega)
                    (by dsimp only [slen] at hslenLe; omega)
                    (R := bytes (buf + pos) bs ⋆ bytes (s + 32#64) (bs.take j.toNat) ⋆
                      sfCursorMem c buf len pos 0#32 pad ⋆ Rd)
                    (m := ml) (by framecalc using hmdJ)
                  have hj1 : (j + (1 : BitVec 64)).toNat = j.toNat + 1 := by
                    rw [BitVec.toNat_add, show ((1 : BitVec 64) : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by dsimp only [slen] at hslenLe hjlt; omega)]
                  have hNext : ∃ _ : Unit, ∀ y ml', slen.toNat - y.toNat < slen.toNat - j.toNat →
                      (y.toNat ≤ slen.toNat ∧
                        (bytes (buf + pos) bs ⋆ bytes (s + 32#64) (bs.take y.toNat) ⋆
                         region (s + 32#64 + y) (bs.length + 1 - y.toNat) ⋆
                         sfCursorMem c buf len pos 0#32 pad ⋆ Rd) ml') →
                      _L (y, ()) ml' := ⟨(), ih⟩
                  clear ih hmdJ hmdJ_bs
                  sym => fsteps; ftactic =>
                    refine ⟨(bs[j.toNat]'hjBs).toBitVec, loadVal_cell (by decide) hci, ?_⟩
                    clear hci
                    sym => fsteps; ftactic =>
                      rcases hNext with ⟨_, hNext⟩
                      have htk : bs.take (j.toNat + 1) = bs.take j.toNat ++ [bs[j.toNat]'hjBs] :=
                        List.take_succ_eq_append_getElem hjBs
                      have htkLen : (bs.take j.toNat).length = j.toNat :=
                        List.length_take_of_le (by omega)
                      have hadd : s + 32#64 + (j + (1 : BitVec 64)) = s + 32#64 + j + 1#64 := by
                        rw [← BitVec.add_assoc]; rfl
                      have hsub : bs.length + 1 - (j.toNat + 1) = bs.length + 1 - j.toNat - 1 := by
                        omega
                      refine hNext (j + (1 : BitVec 64)) _ (by rw [hj1]; omega)
                        ⟨by rw [hj1]; omega, ?_⟩
                      rw [hj1, htk, hadd, hsub]
                      exact sf_append_copy_step hjBs
                        (by dsimp only [slen] at hslenLe; omega) (by framecalc)
                · have hultJ : j.ult slen = false := by simp [BitVec.ult, hjlt]
                  have hjEq : j.toNat = slen.toNat := by omega
                  have hjBv : j = slen := BitVec.eq_of_toNat_eq hjEq
                  subst hjBv; clear ih
                  have htkAll : bs.take slen.toNat = bs :=
                    List.take_of_length_le (by dsimp only [slen]; omega)
                  have hsub1 : bs.length + 1 - slen.toNat = 1 := by dsimp only [slen]; omega
                  rw [htkAll, hsub1] at hmdJ
                  obtain ⟨oldZ, hregZ⟩ := region_split_head1 (a := s + 32#64 + slen) (n := 1)
                    (by decide) (by decide)
                    (R := bytes (buf + pos) bs ⋆ bytes (s + 32#64) bs ⋆
                      sfCursorMem c buf len pos 0#32 pad ⋆ Rd)
                    (m := ml) (by framecalc using hmdJ)
                  unfold sfCursorMem at hregZ
                  sym => fsteps; ftactic =>
                    have hsl : BitVec.ofNat 64 bs.length = slen :=
                      BitVec.eq_of_toNat_eq (by
                        dsimp only [slen]; rw [hbsLen, hslenEq, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by dsimp only [slen] at hslenLe; omega)])
                    exact sf_append_zero_finish (by dsimp only [slen] at hslenLe; omega) hsl
                      (by unfold sfCursorMem; framecalc)

/-- Empty index-list WP for `lk_sf_dec_idx_list(rt, c, table, table_len)` (`cnt = 0#32`). -/
theorem lk_sf_dec_idx_list_empty_wp (Γ : Env) {S_u32 : Spec [i64] [i32]} (h32 : SfSpecMono S_u32)
    (hU32 : Γ.Has "lk_sf_cur_u32" S_u32)
    (hNil : Γ.Has "lk_list_nil" (as := []) (bs := [i64]) (fun _ m Q _ => Q (1#64, ()) m)) :
    ∀ (rt c tbl tlen : BitVec 64) m Q X,
      sfCps S_u32 (c, ()) (fun (cnt, ()) m1 =>
        cnt = 0#32 ∧
        ∃ (buf len pos : BitVec 64) (pad : BitVec 32) (R : Mem 64 → Prop),
          (sfCursorMem c buf len pos 0#32 pad ⋆ R) m1 ∧
          ∀ m2, (sfCursorMem c buf len pos 0#32 pad ⋆ R) m2 → Q (1#64, ()) m2) m →
      Func.wp Γ lk_sf_dec_idx_list.body (rt, c, tbl, tlen, ()) m Q X := by
  dsimp [lk_sf_dec_idx_list]; intro rt c tbl tlen m Q X h
  unfold Func.wp lk_sf_dec_idx_list_body
  refine sf_wp_call_m hU32 h32 h fun ⟨cnt, ⟨⟩⟩ m1 ⟨hcnt, buf, len, pos, pad, R, hm1, hk⟩ => ?_
  subst hcnt; unfold sfCursorMem at hm1
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
    sym => fsteps; ftactic =>
      refine ⟨fun r m' => r = (1#64, ()) ∧ m' = m1, fun _ _ _ _ => False,
        hNil () m1 _ _ ⟨rfl, rfl⟩, fun ⟨acc, ⟨⟩⟩ m' ⟨hacc, hmEq⟩ => ?_,
        fun _ _ _ _ hf => False.elim hf⟩
      cases hacc; cases hmEq
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩; dsimp only [Blocks.get] at hJ1
        apply hJ1; sym => fsteps; ftactic => unfold sfCursorMem; framecalc

/-! ## 2. `lk_sf_dec_cval`, `lk_sf_dec_names`, `lk_sf_dec_levels`, `lk_sf_dec_exprs` WPs -/

/-- Complete CPS contract for `lk_sf_dec_cval(rt, c, tbl)` on the valid non-error path. -/
@[expose] def lkSfDecCvalOkSpec (S_u32 : Spec [i64] [i32])
    (S_idxList : Spec [i64, i64, i64, i64] [i64]) (S_inc : Spec [i64] [])
    (S_cvalMk : Spec [i64, i64, i64, i64] [i64]) : Spec [i64, i64, i64] [i64] :=
  fun (rt, c, tbl, ()) m Q _ =>
    sfCps S_u32 (c, ()) (fun (ni32, ()) m1 =>
      let ni := ni32.setWidth 64
      ∃ (names numNames : BitVec 64) (R1 : Mem 64 → Prop),
        (cell (t := i32) (c + 24#64) 0#32 ⋆ cell64 tbl names ⋆ cell64 (tbl + 8#64) numNames ⋆
          R1) m1 ∧
        ni.ult numNames = true ∧
        sfCps S_idxList (rt, c, names, numNames, ()) (fun (lps, ()) m2 =>
          lps ≠ 0#64 ∧
          sfCps S_u32 (c, ()) (fun (ti32, ()) m3 =>
            let ti := ti32.setWidth 64
            ∃ (exprs numExprs nm ty : BitVec 64) (R3 : Mem 64 → Prop),
              (cell (t := i32) (c + 24#64) 0#32 ⋆ cell64 tbl names ⋆
               cell64 (tbl + 32#64) exprs ⋆ cell64 (tbl + 40#64) numExprs ⋆
               cell64 (names + ni * 8#64) nm ⋆ cell64 (exprs + ti * 8#64) ty ⋆ R3) m3 ∧
              ti.ult numExprs = true ∧
              sfCps S_inc (nm, ()) (fun () m4 =>
                (∃ R4, (cell64 (tbl + 32#64) exprs ⋆ cell64 (exprs + ti * 8#64) ty ⋆ R4) m4) ∧
                sfCps S_inc (ty, ()) (fun () m5 =>
                  (∃ R5, (cell64 tbl names ⋆ cell64 (names + ni * 8#64) nm ⋆
                    cell64 (tbl + 32#64) exprs ⋆ cell64 (exprs + ti * 8#64) ty ⋆ R5) m5) ∧
                  sfCps S_cvalMk (rt, nm, lps, ty, ()) (fun (cv, ()) m6 =>
                    cv ≠ 0#64 ∧ Q (cv, ()) m6) m5) m4) m3) m2) m1) m

theorem lkSfDecCvalOkSpec_mono {S_u32 : Spec [i64] [i32]}
    {S_idxList : Spec [i64, i64, i64, i64] [i64]} {S_inc : Spec [i64] []}
    {S_cvalMk : Spec [i64, i64, i64, i64] [i64]}
    (h32 : SfSpecMono S_u32) (hL : SfSpecMono S_idxList) (hI : SfSpecMono S_inc)
    (hC : SfSpecMono S_cvalMk) :
    SfSpecMono (lkSfDecCvalOkSpec S_u32 S_idxList S_inc S_cvalMk) := by
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfDecCvalOkSpec] at h ⊢
  refine sfCps_mono h32 h fun ⟨ni32, ⟨⟩⟩ m1 ⟨names, numNames, R1, hm1, hlt1, h2⟩ =>
    ⟨names, numNames, R1, hm1, hlt1, sfCps_mono hL h2 fun ⟨lps, ⟨⟩⟩ m2 ⟨hlps, h3⟩ =>
      ⟨hlps, sfCps_mono h32 h3 fun ⟨ti32, ⟨⟩⟩ m3 ⟨ex, ne, nm, ty, R3, hm3, hlt3, h4⟩ =>
        ⟨ex, ne, nm, ty, R3, hm3, hlt3, sfCps_mono hI h4 fun () m4 ⟨hm4, h5⟩ =>
          ⟨hm4, sfCps_mono hI h5 fun () m5 ⟨hm5, h6⟩ =>
            ⟨hm5, sfCps_mono hC h6 fun ⟨cv, ⟨⟩⟩ m6 ⟨hcv, hq⟩ => ⟨hcv, himp _ _ hq⟩⟩⟩⟩⟩⟩

theorem lk_sf_dec_cval_ok_wp (Γ : Env)
    {S_u32 : Spec [i64] [i32]} {S_idxList : Spec [i64, i64, i64, i64] [i64]}
    {S_inc : Spec [i64] []} {S_cvalMk : Spec [i64, i64, i64, i64] [i64]}
    (h32 : SfSpecMono S_u32) (hL : SfSpecMono S_idxList) (hI : SfSpecMono S_inc)
    (hC : SfSpecMono S_cvalMk)
    (hU32 : Γ.Has "lk_sf_cur_u32" S_u32) (hIdx : Γ.Has "lk_sf_dec_idx_list" S_idxList)
    (hInc : Γ.Has "lk_inc" S_inc) (hCval : Γ.Has "lk_cval_mk" S_cvalMk) :
    ∀ xs m Q X, lkSfDecCvalOkSpec S_u32 S_idxList S_inc S_cvalMk xs m Q X →
      Func.wp Γ lk_sf_dec_cval.body xs m Q X := by
  dsimp [lk_sf_dec_cval]; rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_dec_cval_body; dsimp only [lkSfDecCvalOkSpec] at h
  refine sf_wp_call_m hU32 h32 h fun ⟨ni32, ⟨⟩⟩ m1 ⟨names, numNames, R1, hm1, hlt1, h2⟩ => ?_
  have hlt1f : numNames.ule (ni32.setWidth 64) = false := by
    simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq, decide_eq_false_iff_not] at hlt1 ⊢; omega
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hIdx hL h2 fun ⟨lps, ⟨⟩⟩ m2 ⟨hlps, h3⟩ => ?_
      sym => fsteps; ftactic =>
        refine sf_wp_call_m hU32 h32 h3 fun ⟨ti32, ⟨⟩⟩ m3 ⟨ex, ne, nm, ty, R3, hm3, hlt3, h4⟩ => ?_
        have hlt3f : ne.ule (ti32.setWidth 64) = false := by
          simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq, decide_eq_false_iff_not] at hlt3 ⊢
          omega
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_J1, ⟨⟩⟩ ⟨_, _⟩
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hInc hI h4 fun () m4 ⟨⟨R4, hm4⟩, h5⟩ => ?_
            sym => fsteps; ftactic =>
              refine sf_wp_call_m hInc hI h5 fun () m5 ⟨⟨R5, hm5⟩, h6⟩ => ?_
              sym => fsteps; ftactic =>
                refine sf_wp_call_m hCval hC h6 fun ⟨cv, ⟨⟩⟩ m6 ⟨hcv, hq⟩ => ?_
                sym => fsteps

/-- CPS contract for `lk_sf_dec_expr_one` on the `.sort` (`tag = 3#32`) path. -/
@[expose] def lkSfDecExprOneSortSpec (S_u8 S_u32 : Spec [i64] [i32])
    (S_inc : Spec [i64] []) (S_mkSort : Spec [i64, i64] [i64]) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, c, tbl, _curI, ()) m Q _ =>
    sfCps S_u8 (c, ()) (fun (tag, ()) m1 =>
      tag = 3#32 ∧
      (∃ R1, (cell (t := i32) (c + 24#64) 0#32 ⋆ R1) m1) ∧
      sfCps S_u32 (c, ()) (fun (li32, ()) m2 =>
        let li := li32.setWidth 64
        ∃ (levels numLevels lv : BitVec 64) (R2 : Mem 64 → Prop),
          (cell (t := i32) (c + 24#64) 0#32 ⋆ cell64 (tbl + 16#64) levels ⋆
           cell64 (tbl + 24#64) numLevels ⋆ cell64 (levels + li * 8#64) lv ⋆ R2) m2 ∧
          li.ult numLevels = true ∧
          sfCps S_inc (lv, ()) (fun () m3 =>
            (∃ R3, (cell64 (tbl + 16#64) levels ⋆ cell64 (levels + li * 8#64) lv ⋆ R3) m3) ∧
            sfCps S_mkSort (rt, lv, ()) (fun (ex, ()) m4 =>
              ex ≠ 0#64 ∧ Q (ex, ()) m4) m3) m2) m1) m

theorem lkSfDecExprOneSortSpec_mono {S_u8 S_u32 : Spec [i64] [i32]}
    {S_inc : Spec [i64] []} {S_mkSort : Spec [i64, i64] [i64]}
    (h8 : SfSpecMono S_u8) (h32 : SfSpecMono S_u32) (hI : SfSpecMono S_inc) (hS : SfSpecMono
      S_mkSort) :
    SfSpecMono (lkSfDecExprOneSortSpec S_u8 S_u32 S_inc S_mkSort) := by
  rintro ⟨rt, c, tbl, curI, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfDecExprOneSortSpec] at h ⊢
  refine sfCps_mono h8 h fun ⟨tag, ⟨⟩⟩ m1 ⟨ht, h1, h2⟩ =>
    ⟨ht, h1, sfCps_mono h32 h2 fun ⟨li32, ⟨⟩⟩ m2 ⟨lvs, nl, lv, R2, hm2, hlt, h3⟩ =>
      ⟨lvs, nl, lv, R2, hm2, hlt, sfCps_mono hI h3 fun () m3 ⟨hm3, h4⟩ =>
        ⟨hm3, sfCps_mono hS h4 fun ⟨ex, ⟨⟩⟩ m4 ⟨hex, hq⟩ => ⟨hex, himp _ _ hq⟩⟩⟩⟩

theorem lk_sf_dec_expr_one_sort_wp (Γ : Env)
    {S_u8 S_u32 : Spec [i64] [i32]} {S_inc : Spec [i64] []} {S_mkSort : Spec [i64, i64] [i64]}
    (h8 : SfSpecMono S_u8) (h32 : SfSpecMono S_u32) (hI : SfSpecMono S_inc) (hS : SfSpecMono
      S_mkSort)
    (hU8 : Γ.Has "lk_sf_cur_u8" S_u8) (hU32 : Γ.Has "lk_sf_cur_u32" S_u32)
    (hInc : Γ.Has "lk_inc" S_inc) (hSort : Γ.Has "lk_expr_mk_sort" S_mkSort) :
    ∀ xs m Q X, lkSfDecExprOneSortSpec S_u8 S_u32 S_inc S_mkSort xs m Q X →
      Func.wp Γ lk_sf_dec_expr_one.body xs m Q X := by
  dsimp [lk_sf_dec_expr_one]; rintro ⟨rt, c, tbl, curI, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_dec_expr_one_body; dsimp only [lkSfDecExprOneSortSpec] at h
  refine sf_wp_call_m hU8 h8 h fun ⟨tag, ⟨⟩⟩ m1 ⟨ht, ⟨R1, hm1⟩, h2⟩ => ?_
  subst ht
  sym => fsteps; ftactic =>
    refine sf_wp_call_m hU32 h32 h2 fun ⟨li32, ⟨⟩⟩ m2 ⟨lvs, nl, lv, R2, hm2, hlt, h3⟩ => ?_
    have hltf : nl.ule (li32.setWidth 64) = false := by
      simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq, decide_eq_false_iff_not] at hlt ⊢; omega
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
      sym => fsteps; ftactic =>
        refine sf_wp_call_m hInc hI h3 fun () m3 ⟨⟨R3, hm3⟩, h4⟩ => ?_
        sym => fsteps; ftactic =>
          refine sf_wp_call_m hSort hS h4 fun ⟨ex, ⟨⟩⟩ m4 ⟨hex, hq⟩ => ?_
          sym => fsteps

/-- CPS contract for `lk_sf_dec_decl_one` on the `LK_DECL_DEFN` (`tag = 1#32`) valid path. -/
@[expose] def lkSfDecDeclOneDefnSpec (S_u8 S_u32 : Spec [i64] [i32])
    (S_cval : Spec [i64, i64, i64] [i64]) (S_hints : Spec [i64, i64] [i64])
    (S_inc : Spec [i64] []) (S_dvMk : Spec [i64, i64, i64, i64, i32, i64] [i64])
    (S_dMk : Spec [i64, i64] [i64]) : Spec [i64, i64, i64] [i64] :=
  fun (rt, c, tbl, ()) m Q _ =>
    sfCps S_u8 (c, ()) (fun (tag, ()) m1 =>
      tag = 1#32 ∧
      (∃ R1, (cell (t := i32) (c + 24#64) 0#32 ⋆ R1) m1) ∧
      sfCps S_cval (rt, c, tbl, ()) (fun (cv, ()) m2 =>
        cv ≠ 0#64 ∧
        sfCps S_u32 (c, ()) (fun (vi32, ()) m3 =>
          let vi := vi32.setWidth 64
          ∃ (numExprs : BitVec 64) (R3 : Mem 64 → Prop),
            (cell (t := i32) (c + 24#64) 0#32 ⋆ cell64 (tbl + 40#64) numExprs ⋆ R3) m3 ∧
            vi.ult numExprs = true ∧
            sfCps S_hints (rt, c, ()) (fun (hints, ()) m4 =>
              hints ≠ 0#64 ∧
              sfCps S_u8 (c, ()) (fun (saf, ()) m5 =>
                ∃ (exprs val : BitVec 64) (R5 : Mem 64 → Prop),
                  (cell (t := i32) (c + 24#64) 0#32 ⋆ cell64 (tbl + 32#64) exprs ⋆
                   cell64 (exprs + vi * 8#64) val ⋆ R5) m5 ∧
                  sfCps S_inc (val, ()) (fun () m6 =>
                    (∃ R6, (cell64 (tbl + 32#64) exprs ⋆ cell64 (exprs + vi * 8#64) val ⋆ R6) m6) ∧
                    sfCps S_dvMk (rt, cv, val, hints, saf, 1#64, ()) (fun (dv, ()) m7 =>
                      dv ≠ 0#64 ∧
                      sfCps S_dMk (rt, dv, ()) (fun (d, ()) m8 =>
                        d ≠ 0#64 ∧ Q (d, ()) m8) m7) m6) m5) m4) m3) m2) m1) m

theorem lkSfDecDeclOneDefnSpec_mono {S_u8 S_u32 : Spec [i64] [i32]}
    {S_cval : Spec [i64, i64, i64] [i64]} {S_hints : Spec [i64, i64] [i64]}
    {S_inc : Spec [i64] []} {S_dvMk : Spec [i64, i64, i64, i64, i32, i64] [i64]}
    {S_dMk : Spec [i64, i64] [i64]}
    (h8 : SfSpecMono S_u8) (h32 : SfSpecMono S_u32) (hCv : SfSpecMono S_cval)
    (hHi : SfSpecMono S_hints) (hIn : SfSpecMono S_inc) (hDv : SfSpecMono S_dvMk)
    (hD : SfSpecMono S_dMk) :
    SfSpecMono (lkSfDecDeclOneDefnSpec S_u8 S_u32 S_cval S_hints S_inc S_dvMk S_dMk) := by
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfDecDeclOneDefnSpec] at h ⊢
  refine sfCps_mono h8 h fun ⟨tag, ⟨⟩⟩ m1 ⟨ht, h1, h2⟩ =>
    ⟨ht, h1, sfCps_mono hCv h2 fun ⟨cv, ⟨⟩⟩ m2 ⟨hcv, h3⟩ =>
      ⟨hcv, sfCps_mono h32 h3 fun ⟨vi32, ⟨⟩⟩ m3 ⟨ne, R3, hm3, hlt, h4⟩ =>
        ⟨ne, R3, hm3, hlt, sfCps_mono hHi h4 fun ⟨hints, ⟨⟩⟩ m4 ⟨hh, h5⟩ =>
          ⟨hh, sfCps_mono h8 h5 fun ⟨saf, ⟨⟩⟩ m5 ⟨ex, val, R5, hm5, h6⟩ =>
            ⟨ex, val, R5, hm5, sfCps_mono hIn h6 fun () m6 ⟨hm6, h7⟩ =>
              ⟨hm6, sfCps_mono hDv h7 fun ⟨dv, ⟨⟩⟩ m7 ⟨hdv, h8'⟩ =>
                ⟨hdv, sfCps_mono hD h8' fun ⟨d, ⟨⟩⟩ m8 ⟨hd, hq⟩ => ⟨hd, himp _ _ hq⟩⟩⟩⟩⟩⟩⟩⟩

theorem lk_sf_dec_decl_one_defn_wp (Γ : Env)
    {S_u8 S_u32 : Spec [i64] [i32]} {S_cval : Spec [i64, i64, i64] [i64]}
    {S_hints : Spec [i64, i64] [i64]} {S_inc : Spec [i64] []}
    {S_dvMk : Spec [i64, i64, i64, i64, i32, i64] [i64]} {S_dMk : Spec [i64, i64] [i64]}
    (h8 : SfSpecMono S_u8) (h32 : SfSpecMono S_u32) (hCv : SfSpecMono S_cval)
    (hHi : SfSpecMono S_hints) (hIn : SfSpecMono S_inc) (hDv : SfSpecMono S_dvMk)
    (hD : SfSpecMono S_dMk)
    (hU8 : Γ.Has "lk_sf_cur_u8" S_u8) (hU32 : Γ.Has "lk_sf_cur_u32" S_u32)
    (hCval : Γ.Has "lk_sf_dec_cval" S_cval) (hHints : Γ.Has "lk_sf_dec_hints" S_hints)
    (hInc : Γ.Has "lk_inc" S_inc)
    (hNil : Γ.Has "lk_list_nil" (as := []) (bs := [i64]) (fun _ m Q _ => Q (1#64, ()) m))
    (hDvMk : Γ.Has "lk_defn_val_mk" S_dvMk) (hDMk : Γ.Has "lk_decl_mk_defn" S_dMk) :
    ∀ xs m Q X, lkSfDecDeclOneDefnSpec S_u8 S_u32 S_cval S_hints S_inc S_dvMk S_dMk xs m Q X →
      Func.wp Γ lk_sf_dec_decl_one.body xs m Q X := by
  dsimp [lk_sf_dec_decl_one]; rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_dec_decl_one_body; dsimp only [lkSfDecDeclOneDefnSpec] at h
  refine sf_wp_call_m hU8 h8 h fun ⟨tag, ⟨⟩⟩ m1 ⟨ht, ⟨R1, hm1⟩, h2⟩ => ?_
  subst ht
  sym => fsteps; ftactic =>
    refine sf_wp_call_m hCval hCv h2 fun ⟨cv, ⟨⟩⟩ m2 ⟨hcv, h3⟩ => ?_
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hU32 h32 h3 fun ⟨vi32, ⟨⟩⟩ m3 ⟨ne, R3, hm3, hlt, h4⟩ => ?_
      have hltf : ne.ule (vi32.setWidth 64) = false := by
        simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq, decide_eq_false_iff_not] at hlt ⊢
        omega
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
        sym => fsteps; ftactic =>
          refine sf_wp_call_m hHints hHi h4 fun ⟨hints, ⟨⟩⟩ m4 ⟨hh, h5⟩ => ?_
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hU8 h8 h5 fun ⟨saf, ⟨⟩⟩ m5 ⟨ex, val, R5, hm5, h6⟩ => ?_
            sym => fsteps; ftactic =>
              refine sf_wp_call_m hInc hIn h6 fun () m6 ⟨⟨R6, hm6⟩, h7⟩ => ?_
              sym => fsteps; ftactic =>
                refine ⟨fun r m' => r = (1#64, ()) ∧ m' = m6, fun _ _ _ _ => False,
                  hNil () m6 _ _ ⟨rfl, rfl⟩, fun ⟨nilV, ⟨⟩⟩ m6' ⟨hnil, hmEq⟩ => ?_,
                  fun _ _ _ _ hf => False.elim hf⟩
                cases hnil; cases hmEq
                sym => fsteps; ftactic =>
                  refine sf_wp_call_m hDvMk hDv h7 fun ⟨dv, ⟨⟩⟩ m7 ⟨hdv, h8'⟩ => ?_
                  sym => fsteps; ftactic =>
                    refine sf_wp_call_m hDMk hD h8' fun ⟨d, ⟨⟩⟩ m8 ⟨hd, hq⟩ => ?_
                    sym => fsteps

/-- Inductive CPS specification for `lk_sf_dec_exprs` loop. -/
theorem lk_sf_dec_exprs_wp (Γ : Env) {S_one : Spec [i64, i64, i64,
  i64] [i64]} (hM : SfSpecMono S_one)
    (hOne : Γ.Has "lk_sf_dec_expr_one" S_one) :
    ∀ (rt c tbl exprsPtr numExprs : BitVec 64) (olds : List (BitVec 64)) m Q X,
      olds.length = numExprs.toNat → numExprs.toNat * 8 < 2 ^ 64 →
      (∀ ml, lkSfDecExprsLoopSpec S_one rt c tbl exprsPtr 0 olds ml Q →
        lkSfDecExprsLoopSpec S_one rt c tbl exprsPtr 0 olds ml Q) →
      (∀ (i : Nat) (ds : List (BitVec 64)) (ml : Mem 64),
        lkSfDecExprsLoopSpec S_one rt c tbl exprsPtr i ds ml Q →
        ∃ R, (cell64 (tbl + 40#64) numExprs ⋆ R) ml) →
      lkSfDecExprsLoopSpec S_one rt c tbl exprsPtr 0 olds m Q →
      Func.wp Γ lk_sf_dec_exprs.body (rt, c, tbl, ()) m Q X := by
  dsimp [lk_sf_dec_exprs]; intro rt c tbl exprsPtr numExprs olds m Q X hlen hfit _ hne hlp
  unfold Func.wp lk_sf_dec_exprs_body
  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => numExprs.toNat - i.toNat)
    (fun i ml => i.toNat ≤ numExprs.toNat ∧
      lkSfDecExprsLoopSpec S_one rt c tbl exprsPtr i.toNat (olds.drop i.toNat) ml Q)
    (fun _L hL => by
      dsimp only [wp, vals, Arg.val]
      exact hL 0#64 m ⟨Nat.zero_le _, by simpa using hlp⟩)
    fun _L i ml ⟨hile, hcur⟩ ih => ?_
  dsimp only [Blocks.get] at hile hcur ⊢
  obtain ⟨Rne, hcellNe⟩ := hne i.toNat (olds.drop i.toNat) ml hcur
  by_cases hilt : i.toNat < numExprs.toNat
  · have hult : i.ult numExprs = true := by simp [BitVec.ult, hilt]
    have hdi : i.toNat < olds.length := by omega
    have hdrop : olds.drop i.toNat = olds[i.toNat] :: olds.drop (i.toNat + 1) :=
      List.drop_eq_getElem_cons hdi
    rw [hdrop] at hcur; dsimp only [lkSfDecExprsLoopSpec] at hcur
    have hiOf : BitVec.ofNat 64 i.toNat = i := by simp
    rw [hiOf] at hcur
    have hi1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show ((1 : BitVec 64) : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) :=
      sfBv64MulEq i 8 (by decide) (by omega)
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hOne hM hcur fun ⟨ex, ⟨⟩⟩ m1 h1 => ?_
      dsimp only at h1 ⊢
      by_cases hex : ex = 0#64
      · rw [ite_eq_left hex] at h1; subst hex; clear ih; sym => fsteps
      · rw [ite_eq_right hex] at h1; rcases h1 with ⟨R1, hm1, hk2⟩
        rw [← hm8] at hm1
        have hNext : ∃ _ : Unit, ∀ y ml', numExprs.toNat - y.toNat < numExprs.toNat - i.toNat →
            (y.toNat ≤ numExprs.toNat ∧
              lkSfDecExprsLoopSpec S_one rt c tbl exprsPtr y.toNat (olds.drop y.toNat) ml' Q) →
            _L (y, ()) ml' := ⟨(), ih⟩
        clear ih
        sym => fsteps; ftactic =>
          rcases hNext with ⟨_, hNext⟩
          exact hNext (i + (1 : BitVec 64)) _ (by rw [hi1]; omega)
            ⟨by rw [hi1]; omega, by rw [hi1]; exact hk2 _ (by rw [← hm8]; framecalc)⟩
  · have hult : i.ult numExprs = false := by simp [BitVec.ult, hilt]
    have hnil : olds.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil] at hcur; dsimp only [lkSfDecExprsLoopSpec] at hcur; clear ih
    sym => fsteps

end

private theorem lkSfFullWpDecode2_std3_bundle : True := by
  let _ := @lk_sf_dec_string_wp
  let _ := @lk_sf_dec_idx_list_empty_wp
  let _ := @lk_sf_dec_cval_ok_wp
  let _ := @lk_sf_dec_expr_one_sort_wp
  let _ := @lk_sf_dec_decl_one_defn_wp
  let _ := @lk_sf_dec_exprs_wp
  trivial

#assert_std3 lkSfFullWpDecode2_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode2
