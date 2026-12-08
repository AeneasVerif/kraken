/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Containers.Src.BitSet
public import LeanQbe.T.Std.Containers.Spec.BitSet
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.FastInterp.Word
import LeanQbe.T.FastInterp.WordLemmas
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.WordBitLemmas
import Kraken.Separation

/-!
# `C0BitSet` WP Proofs, `ModuleOk`, `NativeProc`, `Spec6At` (`Std/Containers/Proofs/BitSet.lean`)

Kernel-checked (`set_option framecalc.check true`, `<= std3`) weakest-precondition proofs for all
12 functions of `c0BitSetMod`, plus `c0BitSetMod_moduleOk`, `c0BitSetUnit`, `c0BitSetExecProc`
(`NativeProc`), and `c0BitSetFi6Spec6` (`Spec6At`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Containers.Proofs.BitSet

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.Std.Containers.Src.BitSet
open LeanQbe.T.Std.Containers.Spec.BitSet

/-! ## 1. SWAR Popcount, CTZ, Bitwise & List Update Bridges -/

private theorem list_range_succ_shift (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hL : List.range (n + 2) = 0 :: ((List.range n).map (· + 1) ++ [n + 1]) := by
      rw [List.range_succ (n := n + 1), ih]; rfl
    rw [hL, ← List.map_singleton (f := (· + 1)) (a := n), ← List.map_append,
      ← List.range_succ (n := n)]

private theorem popcntAux_toNat_eq_countP :
    ∀ (k : Nat) (x : UInt64), k ≤ 64 →
      (LeanQbe.T.FastInterp.popcntAux k x).toNat =
        (List.range k).countP (fun i => x.toBitVec.getLsbD i)
  | 0, _, _ => by simp [LeanQbe.T.FastInterp.popcntAux]
  | k + 1, x, hk => by
    have ih := popcntAux_toNat_eq_countP k (x >>> 1) (by omega)
    dsimp only [LeanQbe.T.FastInterp.popcntAux]
    have h1_lt : (x &&& (1 : UInt64)).toNat ≤ 1 := by
      rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    have hrec_lt : (LeanQbe.T.FastInterp.popcntAux k (x >>> 1)).toNat ≤ k := by
      rw [ih]
      exact Nat.le_trans (List.countP_le_length) (by simp)
    have hadd_lt : (x &&& (1 : UInt64)).toNat +
        (LeanQbe.T.FastInterp.popcntAux k (x >>> 1)).toNat < 2 ^ 64 := by omega
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hadd_lt, ih]
    have h0 : (x &&& (1 : UInt64)).toNat = if x.toBitVec.getLsbD 0 then 1 else 0 := by
      rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      have htb : x.toBitVec.getLsbD 0 = decide (x.toNat % 2 = 1) := by
        simp [BitVec.getLsbD, UInt64.toNat_toBitVec, Nat.testBit_zero]
      rw [htb]
      cases Nat.mod_two_eq_zero_or_one x.toNat with
      | inl h => simp [h]
      | inr h => simp [h]
    rw [list_range_succ_shift k, List.countP_cons, List.countP_map, h0]
    simp only [Function.comp_def]
    have hshift : (List.range k).countP (fun i => (x >>> 1).toBitVec.getLsbD i) =
        (List.range k).countP (fun i => x.toBitVec.getLsbD (i + 1)) := by
      refine List.countP_congr ?_
      intro i hi
      simp only [List.mem_range] at hi
      have hbv : (x >>> 1).toBitVec = x.toBitVec >>> 1 := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]
      rw [hbv, BitVec.getLsbD_ushiftRight]
      simp [show i + 1 < 64 by omega, Nat.add_comm 1 i]
    rw [hshift]
    cases x.toBitVec.getLsbD 0 <;> simp <;> omega

private theorem swar_popcnt64_eq_bitCount64 (w : BitVec 64) :
    let x1 := w - ((w >>> 1) &&& 0x5555555555555555#64)
    let x2 := (x1 &&& 0x3333333333333333#64) + ((x1 >>> 2) &&& 0x3333333333333333#64)
    let x3 := (x2 + (x2 >>> 4)) &&& 0x0f0f0f0f0f0f0f0f#64
    (x3 * 0x0101010101010101#64) >>> 56 = BitVec.ofNat 64 (bitCount64 w) := by
  have hpop := LeanQbe.T.FastInterp.popcnt64_eq_popcntAux (n := 64) (by decide) (by decide) w
  have henc : LeanQbe.T.FastInterp.enc (.bits 64) w = UInt64.ofBitVec w := by
    apply UInt64.toNat.inj; rw [LeanQbe.T.FastInterp.enc_bits_toNat (by decide)]; rfl
  rw [henc] at hpop
  have hlt : (LeanQbe.T.FastInterp.popcntAux 64 (UInt64.ofBitVec w)).toNat < 2 ^ 64 :=
    UInt64.toNat_lt_size _
  have hcnt : (LeanQbe.T.FastInterp.popcntAux 64 (UInt64.ofBitVec w)).toNat = bitCount64 w := by
    simpa [bitCount64] using popcntAux_toNat_eq_countP 64 (UInt64.ofBitVec w) (Nat.le_refl 64)
  apply BitVec.eq_of_toNat_eq
  have hl :
      let x1 := w - ((w >>> 1) &&& 0x5555555555555555#64)
      let x2 := (x1 &&& 0x3333333333333333#64) + ((x1 >>> 2) &&& 0x3333333333333333#64)
      let x3 := (x2 + (x2 >>> 4)) &&& 0x0f0f0f0f0f0f0f0f#64
      ((x3 * 0x0101010101010101#64) >>> 56).toNat =
        (LeanQbe.T.FastInterp.popcnt64 (UInt64.ofBitVec w)).toNat := rfl
  rw [hl, hpop]
  have hr :
      (LeanQbe.T.FastInterp.popcntAux 64 (UInt64.ofBitVec w) &&&
        LeanQbe.T.FastInterp.mask64 64).toNat =
      (LeanQbe.T.FastInterp.popcntAux 64 (UInt64.ofBitVec w)).toNat := by
    rw [UInt64.toNat_and, show (LeanQbe.T.FastInterp.mask64 64).toNat = 2 ^ 64 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  rw [hr, hcnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have hlen : bitCount64 w ≤ 64 := Nat.le_trans (List.countP_le_length) (by simp)
    omega)]

private theorem bit64_extract_eq (w : BitVec 64) {k : Nat} (_hk : k < 64) :
    (w >>> k) &&& 1#64 = if w.getLsbD k then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one]
  cases j with
  | zero => cases w.getLsbD k <;> simp
  | succ j => cases w.getLsbD k <;> simp

private theorem replicate_drop_set {α : Type _} (v : α) (xs : List α) {i : Nat}
    (hi : i < xs.length) :
    (List.replicate i v ++ xs.drop i).set i v =
      List.replicate (i + 1) v ++ xs.drop (i + 1) := by
  rw [List.set_append]
  simp only [List.length_replicate, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
  rw [List.drop_eq_getElem_cons hi, List.set_cons_zero, List.replicate_succ']
  simp

private theorem wordsPopcnt_append_singleton (ws : List (BitVec 64)) (w : BitVec 64) :
    wordsPopcnt (ws ++ [w]) = wordsPopcnt ws + bitCount64 w := by
  induction ws with
  | nil => simp [wordsPopcnt]
  | cons a rest ih => simp [wordsPopcnt, ih, Nat.add_assoc]

private theorem wordsPopcnt_take_succ (ws : List (BitVec 64)) {i : Nat} (hi : i < ws.length) :
    wordsPopcnt (ws.take (i + 1)) = wordsPopcnt (ws.take i) + bitCount64 ws[i] := by
  rw [List.take_succ_eq_append_getElem hi, wordsPopcnt_append_singleton]

private theorem ctz64_spec {w : BitVec 64} (hne : w ≠ 0#64) :
    w.reverse.clz.toNat < 64 ∧
    w.getLsbD w.reverse.clz.toNat = true ∧
    ∀ j, j < w.reverse.clz.toNat → w.getLsbD j = false := by
  have hclz : w.reverse.clz = w.ctz := (BitVec.ctz_eq_reverse_clz (x := w)).symm
  rw [hclz]
  have hlt : w.ctz.toNat < 64 := by
    simpa [BitVec.lt_def] using (BitVec.ctz_lt_iff_ne_zero (x := w)).mpr hne
  exact ⟨hlt, BitVec.getLsbD_true_ctz_of_ne_zero hne, fun _ hj => BitVec.getLsbD_false_of_lt_ctz hj⟩

private theorem wordMaskTail_getLsbD (w : BitVec 64) {sh k : Nat} (_hsh : sh < 64) (hk : k < 64) :
    ((w >>> sh) <<< sh).getLsbD k = if sh ≤ k then w.getLsbD k else false := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases hle : sh ≤ k
  · have hnlt : ¬ k < sh := by omega
    simp [hk, hnlt, hle]
  · have hlt : k < sh := by omega
    simp [hk, hlt, hle]

private theorem bsNextSet_of_ge {bs : List Bool} {start : Nat} (hge : bs.length ≤ start) :
    bsNextSet bs start = none := by
  rw [bsNextSet_step, ite_eq_right (by omega)]

private theorem bsNextSet_skip_range {bs : List Bool} {a b : Nat} (hle : a ≤ b)
    (hzero : ∀ i, a ≤ i → i < min b bs.length → bs[i]! = false) :
    bsNextSet bs a = bsNextSet bs b := by
  obtain ⟨d, hd⟩ : ∃ d, min b bs.length - a = d := ⟨_, rfl⟩
  induction d generalizing a with
  | zero =>
    by_cases hlt : a < bs.length
    · have ha_eq : a = b := by omega
      subst ha_eq; rfl
    · rw [bsNextSet_of_ge (by omega), bsNextSet_of_ge (by omega)]
  | succ d ih =>
    have ha_lt : a < min b bs.length := by omega
    have ha_bs : a < bs.length := by omega
    rw [bsNextSet_step bs a, ite_eq_left ha_bs]
    have hbf : bs[a]! = false := hzero a (Nat.le_refl _) ha_lt
    rw [ite_eq_right (by simp [hbf])]
    exact ih (by omega) (fun i hi1 hi2 => hzero i (by omega) hi2) (by omega)

private theorem bsNextSet_reach_hit {bs : List Bool} {a j : Nat} (hle : a ≤ j) (hj : j < bs.length)
    (hzero : ∀ i, a ≤ i → i < j → bs[i]! = false) (hhit : bs[j]! = true) :
    bsNextSet bs a = some j := by
  rw [bsNextSet_skip_range hle (fun i hi1 hi2 => hzero i hi1 (by omega)),
    bsNextSet_step bs j, ite_eq_left hj, ite_eq_left hhit]

private theorem bsNextSet_of_word_tail {nbits wi sh : Nat} {bs : List Bool} {ws : List (BitVec 64)}
    (hmatch : BitSetWordsMatch nbits bs ws) (hwi : wi < ws.length) (hsh : sh < 64)
    (hbound : wi * 64 + sh < nbits) :
    let w0 := (ws[wi]! >>> sh) <<< sh
    (w0 ≠ 0#64 →
      w0.reverse.clz.toNat < 64 ∧
      sh ≤ w0.reverse.clz.toNat ∧
      wi * 64 + w0.reverse.clz.toNat < nbits ∧
      bsNextSet bs (wi * 64 + sh) = some (wi * 64 + w0.reverse.clz.toNat)) ∧
    (w0 = 0#64 →
      bsNextSet bs (wi * 64 + sh) = bsNextSet bs ((wi + 1) * 64)) := by
  rcases hmatch with ⟨hbs, _, hbit, hpad⟩
  dsimp only
  let w0 := (ws[wi]! >>> sh) <<< sh
  constructor
  · intro hne
    rcases ctz64_spec hne with ⟨hclz_lt, hclz_true, hclz_false⟩
    let bit := w0.reverse.clz.toNat
    have hbit_lt : bit < 64 := hclz_lt
    have hw_true : sh ≤ bit ∧ ws[wi]!.getLsbD bit = true := by
      have hm := wordMaskTail_getLsbD ws[wi]! hsh hclz_lt
      change w0.getLsbD bit = _ at hm
      rw [hclz_true] at hm
      by_cases hle : sh ≤ bit
      · rw [ite_eq_left hle] at hm
        exact ⟨hle, hm.symm⟩
      · rw [ite_eq_right hle] at hm
        cases hm
    have hidx_lt : wi * 64 + bit < nbits := by
      by_cases hlt_c : wi * 64 + bit < nbits
      · exact hlt_c
      · exfalso
        have hfalse := hpad wi bit hwi hclz_lt (by omega)
        rw [hw_true.2] at hfalse
        cases hfalse
    have hzero : ∀ i, wi * 64 + sh ≤ i → i < wi * 64 + bit → bs[i]! = false := by
      intro i hi1 hi2
      have hk_lt : i - wi * 64 < 64 := by omega
      have hdiv : i / 64 = wi := by omega
      have hmod : i % 64 = i - wi * 64 := by omega
      have hb := hbit i (by omega)
      rw [hdiv, hmod] at hb
      rw [← hb]
      have hfl := hclz_false (i - wi * 64) (by dsimp only [bit, w0] at hi2; omega)
      have hm := wordMaskTail_getLsbD ws[wi]! hsh hk_lt
      change w0.getLsbD (i - wi * 64) = _ at hm
      rw [hfl, ite_eq_left (by omega)] at hm
      exact hm.symm
    have hhit : bs[wi * 64 + bit]! = true := by
      have hb := hbit (wi * 64 + bit) hidx_lt
      rw [show (wi * 64 + bit) / 64 = wi by omega, show (wi * 64 + bit) % 64 = bit by omega] at hb
      rw [← hb]
      exact hw_true.2
    refine ⟨hclz_lt, hw_true.1, hidx_lt, ?_⟩
    exact bsNextSet_reach_hit (a := wi * 64 + sh) (j := wi * 64 + bit)
      (by omega) (hbs ▸ hidx_lt) hzero hhit
  · intro hz
    have hz' : w0 = 0#64 := hz
    refine bsNextSet_skip_range (by omega) ?_
    intro i hi1 hi2
    have hdiv : i / 64 = wi := by omega
    have hmod : i % 64 = i - wi * 64 := by omega
    have hk_lt : i - wi * 64 < 64 := by omega
    have hb := hbit i (by omega)
    rw [hdiv, hmod] at hb
    rw [← hb]
    have hw0 : w0.getLsbD (i - wi * 64) = false := by rw [hz']; simp
    have hm := wordMaskTail_getLsbD ws[wi]! hsh hk_lt
    change w0.getLsbD (i - wi * 64) = _ at hm
    rw [hw0, ite_eq_left (by omega)] at hm
    exact hm.symm

private theorem zipWith_take_drop_set {α : Type _} (f : α → α → α) (ds ss : List α) {i : Nat}
    (hds : i < ds.length) (hss : ds.length = ss.length) :
    (List.zipWith f (ds.take i) (ss.take i) ++ ds.drop i).set i (f ds[i] ss[i]) =
      List.zipWith f (ds.take (i + 1)) (ss.take (i + 1)) ++ ds.drop (i + 1) := by
  have hlenZ : (List.zipWith f (ds.take i) (ss.take i)).length = i := by
    simp [List.length_zipWith, List.length_take, Nat.min_eq_left (by omega : i ≤ ds.length),
      Nat.min_eq_left (by omega : i ≤ ss.length)]
  rw [List.set_append, hlenZ, ite_eq_right (by omega), Nat.sub_self,
    List.drop_eq_getElem_cons hds, List.set_cons_zero]
  rw [List.take_succ_eq_append_getElem (by omega), List.take_succ_eq_append_getElem (by omega)]
  have hlen1 : (ds.take i).length = (ss.take i).length := by
    simp [List.length_take, Nat.min_eq_left (by omega : i ≤ ds.length),
      Nat.min_eq_left (by omega : i ≤ ss.length)]
  rw [List.zipWith_append hlen1]
  simp

private theorem wordsMatch_zipBitwise {nbits : Nat} {dBs sBs : List Bool}
    {dWs sWs : List (BitVec 64)}
    (f : BitVec 64 → BitVec 64 → BitVec 64) (g : Bool → Bool → Bool)
    (outBs : List Bool)
    (houtLen : outBs.length = nbits)
    (houtGet : ∀ i, i < nbits → outBs[i]! = g dBs[i]! sBs[i]!)
    (hdist : ∀ a b k, k < 64 → (f a b).getLsbD k = g (a.getLsbD k) (b.getLsbD k))
    (hg0 : g false false = false)
    (hd : BitSetWordsMatch nbits dBs dWs)
    (hs : BitSetWordsMatch nbits sBs sWs) :
    BitSetWordsMatch nbits outBs (List.zipWith f dWs sWs) := by
  rcases hd with ⟨hdB, hdW, hdBit, hdPad⟩
  rcases hs with ⟨hsB, hsW, hsBit, hsPad⟩
  have hlenEq : dWs.length = sWs.length := hdW.trans hsW.symm
  have hlenZip : (List.zipWith f dWs sWs).length = numWords nbits := by
    rw [List.length_zipWith, hlenEq, Nat.min_self, hsW]
  refine ⟨houtLen, hlenZip, ?_, ?_⟩
  · intro i hi
    have hwi : i / 64 < (List.zipWith f dWs sWs).length := by rw [hlenZip]; simp [numWords]; omega
    rw [getElem!_pos (List.zipWith f dWs sWs) (i / 64) hwi, List.getElem_zipWith]
    rw [hdist _ _ (i % 64) (Nat.mod_lt _ (by omega))]
    have hdi := hdBit i hi
    have hsi := hsBit i hi
    rw [getElem!_pos dWs (i / 64) (by rw [hdW]; simp [numWords]; omega)] at hdi
    rw [getElem!_pos sWs (i / 64) (by rw [hsW]; simp [numWords]; omega)] at hsi
    rw [hdi, hsi, houtGet i hi]
  · intro wi k hwi hk hge
    rw [hlenZip] at hwi
    have hwiD : wi < dWs.length := by rw [hdW]; exact hwi
    have hwiS : wi < sWs.length := by rw [hsW]; exact hwi
    rw [getElem!_pos (List.zipWith f dWs sWs) wi (by rw [hlenZip]; exact hwi), List.getElem_zipWith]
    rw [hdist _ _ k hk]
    have hpd := hdPad wi k hwiD hk hge
    have hps := hsPad wi k hwiS hk hge
    rw [getElem!_pos dWs wi hwiD] at hpd
    rw [getElem!_pos sWs wi hwiS] at hps
    rw [hpd, hps, hg0]

/-! ## 2. `BitSet.At` Frame Helpers & Function WP Proofs (`c0_swar_popcnt64`..`c0_bitset_inter`) -/

private theorem bitSet_at_elim {pBs pWords : BitVec 64} {bs : List Bool} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (BitSet.At pBs pWords bs ⋆ R) m) :
    bs.length < 2 ^ 58 ∧
    ∃ ws : List (BitVec 64),
      BitSetWordsMatch bs.length bs ws ∧
      (bytes pBs ({ words := pWords
                  , nbits := BitVec.ofNat 64 bs.length
                  , nwords := BitVec.ofNat 64 ws.length } : C0BitSet).toBytes ⋆
        array (t := i64) pWords ws ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hun, hd, ⟨hlt, ws, hmatch, hm1⟩, hm2⟩
  exact ⟨hlt, ws, hmatch, sep_cast (sep_iff.mpr ⟨m1, m2, hun, hd, hm1, hm2⟩) (by ac_rfl)⟩

private theorem bitSet_at_intro {pBs pWords : BitVec 64} {bs : List Bool}
    {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hlt : bs.length < 2 ^ 58) (hmatch : BitSetWordsMatch bs.length bs ws)
    (hm : (bytes pBs ({ words := pWords
                      , nbits := BitVec.ofNat 64 bs.length
                      , nwords := BitVec.ofNat 64 ws.length } : C0BitSet).toBytes ⋆
      array (t := i64) pWords ws ⋆ R) m) :
    (BitSet.At pBs pWords bs ⋆ R) m := by
  have hm' :
      ((bytes pBs ({ words := pWords
                   , nbits := BitVec.ofNat 64 bs.length
                   , nwords := BitVec.ofNat 64 ws.length } : C0BitSet).toBytes ⋆
        array (t := i64) pWords ws) ⋆ R) m :=
    sep_cast hm (by ac_rfl)
  rcases sep_iff.mp hm' with ⟨m1, m2, hun, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hun, hd, ⟨hlt, ws, hmatch, hm1⟩, hm2⟩

private theorem bitSet_at2_elim {pDst wDst pSrc wSrc : BitVec 64}
    {dBs sBs : List Bool} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BitSet.At pDst wDst dBs ⋆ BitSet.At pSrc wSrc sBs ⋆ R) m) :
    ∃ _ : dBs.length < 2 ^ 58, ∃ (dWs : List (BitVec 64)),
      ∃ _ : sBs.length < 2 ^ 58, ∃ (sWs : List (BitVec 64)),
      BitSetWordsMatch dBs.length dBs dWs ∧
      BitSetWordsMatch sBs.length sBs sWs ∧
      (bytes pDst ({ words := wDst
                   , nbits := BitVec.ofNat 64 dBs.length
                   , nwords := BitVec.ofNat 64 dWs.length } : C0BitSet).toBytes ⋆
        array (t := i64) wDst dWs ⋆
        bytes pSrc ({ words := wSrc
                    , nbits := BitVec.ofNat 64 sBs.length
                    , nwords := BitVec.ofNat 64 sWs.length } : C0BitSet).toBytes ⋆
        array (t := i64) wSrc sWs ⋆ R) m := by
  have h1 : (BitSet.At pDst wDst dBs ⋆ (BitSet.At pSrc wSrc sBs ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨hd58, dWs, hdMatch, hm1⟩ := bitSet_at_elim h1
  let hdrD : C0BitSet :=
    { words := wDst, nbits := BitVec.ofNat 64 dBs.length, nwords := BitVec.ofNat 64 dWs.length }
  have h2 : (BitSet.At pSrc wSrc sBs ⋆
      (bytes pDst hdrD.toBytes ⋆ array (t := i64) wDst dWs ⋆ R)) m := sep_cast hm1 (by ac_rfl)
  obtain ⟨hs58, sWs, hsMatch, hm2⟩ := bitSet_at_elim h2
  exact ⟨hd58, dWs, hs58, sWs, hdMatch, hsMatch, sep_cast hm2 (by ac_rfl)⟩

private theorem u64_ofNat_mul8_div8 {k : Nat} (hk : k < 2 ^ 61) :
    (BitVec.ofNat 64 k * 8#64).toNat / 8 = k := by
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k * 8 < 2 ^ 64), Nat.mul_div_cancel _ (by omega)]

private theorem u64_shr6_mul8_div8 (x : BitVec 64) :
    (x >>> 6 * 8#64).toNat / 8 = x.toNat / 64 := by
  have hx : (x >>> 6).toNat = x.toNat / 64 := by
    simp [Nat.shiftRight_eq_div_pow]
  have hlt : x.toNat / 64 < 2 ^ 58 := by have := x.isLt; omega
  rw [BitVec.toNat_mul, hx, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by omega)]

private theorem u64_and63_mod64 (x : BitVec 64) :
    (x &&& (63 : BitVec 64)).toNat % 64 = x.toNat % 64 := by
  have h1 : (x &&& (63 : BitVec 64)).toNat = x.toNat % 64 := by
    rw [BitVec.toNat_and, show ((63 : BitVec 64)).toNat = 2 ^ 6 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [h1, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]

private theorem list_getElem_eq_getElem! {α : Type _} [Inhabited α] (xs : List α)
    {i j : Nat} (hi : i < xs.length) (heq : i = j) :
    xs[i]'hi = xs[j]! := by
  subst heq; exact (getElem!_pos xs i hi).symm

private theorem u64_and63_lit_mod64 (x : BitVec 64) :
    (x &&& 63#64).toNat % 64 = x.toNat % 64 :=
  u64_and63_mod64 x

public section

/-- WP proof for `c0_swar_popcnt64`. -/
theorem c0_swar_popcnt64_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_swar_popcnt64.as) (m : Mem 64)
      (Q : Post c0_swar_popcnt64.rs) (X : XPost),
    c0SwarPopcnt64Spec xs m Q X → Func.wp Γ c0_swar_popcnt64.body xs m Q X := by
  dsimp only [c0_swar_popcnt64]
  rintro ⟨x, ⟨⟩⟩ m Q X hQ
  dsimp only [c0SwarPopcnt64Spec] at hQ
  unfold Func.wp c0_swar_popcnt64_body
  sym =>
    fsteps
    ftactic =>
      let x1 := x - (x >>> 1 &&& 0x5555555555555555#64)
      let x2 := (x1 &&& 0x3333333333333333#64) + (x1 >>> 2 &&& 0x3333333333333333#64)
      let x3 := (x2 + (x2 >>> 4)) &&& 0x0f0f0f0f0f0f0f0f#64
      have heq := swar_popcnt64_eq_bitCount64 x
      dsimp only at heq
      change Q ((x3 * 0x0101010101010101#64) >>> 56, ()) m
      dsimp only [x3, x2, x1]
      rw [heq]
      exact hQ

/-- WP proof for `c0_bitset_clear`. -/
theorem c0_bitset_clear_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bitset_clear.as) (m : Mem 64)
      (Q : Post c0_bitset_clear.rs) (X : XPost),
    c0BitSetClearSpec xs m Q X → Func.wp Γ c0_bitset_clear.body xs m Q X := by
  dsimp only [c0_bitset_clear]
  rintro ⟨pBs, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0BitSetClearSpec] at hSpec
  rcases hSpec with ⟨pWords, nbits, ws, R, hlt58, hwsLen, hm, hQ⟩
  unfold Func.wp c0_bitset_clear_body
  have hnw_53 : ws.length < 2 ^ 53 := by
    rw [hwsLen, numWords]; omega
  let hdrBytes : List UInt8 :=
    ({ words := pWords
     , nbits := BitVec.ofNat 64 nbits
     , nwords := BitVec.ofNat 64 ws.length } : C0BitSet).toBytes
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_record
        (ts := [i64]) (α := Nat)
        (fun i => (BitVec.ofNat 64 i, ()))
        (fun i => ws.length - i)
        (fun i => i ≤ ws.length)
        (fun i => bytes pBs hdrBytes ⋆
          array (t := i64) pWords (List.replicate i 0#64 ++ ws.drop i))
        R
        ?_ ?_
      · intro J hJ
        sym =>
          fsteps_nogrp
          · tactic => exact Nat.zero_le _
          · tactic => simpa [hdrBytes] using hm
      · intro J i ml hi hml ih
        by_cases hdone : ws.length ≤ i
        · have heq : i = ws.length := by omega
          subst heq
          sym =>
            fsteps_nogrp
            ftactic =>
              have hm_done :
                  (bytes pBs hdrBytes ⋆
                    array (t := i64) pWords (List.replicate ws.length 0#64) ⋆ R) ml := by
                simpa [List.drop_length, List.append_nil] using hml
              refine bitSet_at_intro (ws := List.replicate ws.length 0#64) (by simp [hlt58]) ?_ ?_
              · rw [List.length_replicate, hwsLen]
                exact wordsMatch_init nbits
              · simpa [hdrBytes, List.length_replicate] using hm_done
        · have hlt : i < ws.length := by omega
          have hi_idx : (BitVec.ofNat 64 i * 8#64).toNat / 8 = i :=
            u64_ofNat_mul8_div8 (by omega)
          sym =>
            fsteps_nogrp
            · tactic =>
                rw [bv64_ofNat_toNat_of_lt (by omega), show (1 : BitVec 64).toNat = 1 from rfl]
                omega
            · tactic =>
                rw [bv64_ofNat_toNat_of_lt (by omega), show (1 : BitVec 64).toNat = 1 from rfl]
                omega
            · tactic =>
                rename_i pk hpk_eq _ hm_out
                have hnext := replicate_drop_set 0#64 ws hlt
                rw [bv64_ofNat_toNat_of_lt (by omega), show (1 : BitVec 64).toNat = 1 from rfl]
                rw [hpk_eq, hi_idx, hnext] at hm_out
                exact sep_cast hm_out (by ac_rfl)

/-- WP proof for `c0_bitset_init`. -/
theorem c0_bitset_init_wp (Γ : Env) (hClear : Γ.Has "c0_bitset_clear" c0BitSetClearSpec) :
    ∀ (xs : Tup Val c0_bitset_init.as) (m : Mem 64)
      (Q : Post c0_bitset_init.rs) (X : XPost),
    c0BitSetInitSpec xs m Q X → Func.wp Γ c0_bitset_init.body xs m Q X := by
  dsimp only [c0_bitset_init]
  rintro ⟨pBs, pWords, nbits, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0BitSetInitSpec] at hSpec
  rcases hSpec with ⟨hlt58, hdr0, initWords, R, hLen0, hInitLen, hm0, hQ⟩
  have hm_reg : (region pBs C0BitSet.sizeof ⋆ (array (t := i64) pWords initWords ⋆ R)) m := by
    have hm1 : (bytes pBs hdr0 ⋆ (array (t := i64) pWords initWords ⋆ R)) m :=
      sep_cast hm0 (by ac_rfl)
    have h2 := sep_mono (fun _ h => bytes_to_region h) hm1
    rwa [hLen0] at h2
  obtain ⟨s0, hm_s0⟩ := C0BitSet.of_region_frame hm_reg
  clear hm0 hm_reg
  have hnbEq : BitVec.ofNat 64 nbits.toNat = nbits := by simp
  unfold Func.wp c0_bitset_init_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state1 (fun x => x)
        (fun x ml => x = BitVec.ofNat 64 (numWords nbits.toNat) ∧ ml = m) ?_ ?_
      · rintro J _ ml ⟨rfl, rfl⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec
            apply hClear
            dsimp only [vals, Arg.val, c0BitSetClearSpec]
            refine ⟨pWords, nbits.toNat, initWords, R, hlt58, hInitLen, ?_, ?_⟩
            · rw [hnbEq, hInitLen]
              framecalc
            · intro m' hm'
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hm'
      · intro J hJ
        sym =>
          fsteps_nogrp
          · tactic =>
              have hnw := numWords_c0_eq nbits
              have hpos : (0#64 < nbits) := BitVec.lt_def.mpr hc
              rw [ite_eq_left hpos] at hnw
              exact ⟨by simpa using hnw, rfl⟩
          · tactic =>
              have hnw := numWords_c0_eq nbits
              have h0 : ¬(0#64 < nbits) := fun h => hc (BitVec.lt_def.mp h)
              rw [ite_eq_right h0] at hnw
              exact ⟨by simpa using hnw, rfl⟩

/-- WP proof for `c0_bitset_test`. -/
theorem c0_bitset_test_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bitset_test.as) (m : Mem 64)
      (Q : Post c0_bitset_test.rs) (X : XPost),
    c0BitSetTestSpec xs m Q X → Func.wp Γ c0_bitset_test.body xs m Q X := by
  dsimp only [c0_bitset_test]
  rintro ⟨pBs, idx, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0BitSetTestSpec] at hSpec
  rcases hSpec with ⟨pWords, bs, R, hm_at, hQ⟩
  obtain ⟨hlt58, ws, hmatch, hm⟩ := bitSet_at_elim hm_at
  rcases hmatch with ⟨hbs, hws, hbit, hpad⟩
  unfold Func.wp c0_bitset_test_body
  by_cases hlt : idx.toNat < bs.length
  · have hwi_lt : idx.toNat / 64 < ws.length := by rw [hws]; simp [numWords]; omega
    have hsh_lt : idx.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
    have hbit_eq : ws[idx.toNat / 64]!.getLsbD (idx.toNat % 64) = bsTest bs idx.toNat := by
      rw [hbit idx.toNat hlt, bsTest, List.getD_eq_getElem?_getD,
        getElem!_pos bs idx.toNat (hbs ▸ hlt), List.getElem?_eq_getElem (hbs ▸ hlt)]
      rfl
    sym =>
      fsteps
      ftactic =>
        rw [list_getElem_eq_getElem! ws _ (u64_shr6_mul8_div8 idx), u64_and63_mod64 idx,
          show (1 : BitVec 64) = 1#64 from rfl, bit64_extract_eq ws[idx.toNat / 64]! hsh_lt,
          hbit_eq]
        exact hQ m hm_at
  · have hge_nat : bs.length ≤ idx.toNat := Nat.le_of_not_lt hlt
    have htest_f : bsTest bs idx.toNat = false := by
      simp [bsTest, List.getD_eq_getElem?_getD, List.getElem?_eq_none (hbs ▸ hge_nat)]
    sym =>
      fsteps
      ftactic =>
        rw [htest_f] at hQ
        simpa using hQ m hm_at

/-- WP proof for `c0_bitset_set`. -/
theorem c0_bitset_set_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bitset_set.as) (m : Mem 64)
      (Q : Post c0_bitset_set.rs) (X : XPost),
    c0BitSetSetSpec xs m Q X → Func.wp Γ c0_bitset_set.body xs m Q X := by
  dsimp only [c0_bitset_set]
  rintro ⟨pBs, idx, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0BitSetSetSpec] at hSpec
  rcases hSpec with ⟨pWords, bs, R, hm_at, hQ⟩
  obtain ⟨hlt58, ws, hmatch, hm⟩ := bitSet_at_elim hm_at
  rcases hmatch with ⟨hbs, hws, hbit, hpad⟩
  unfold Func.wp c0_bitset_set_body
  by_cases hlt : idx.toNat < bs.length
  · have hwi_lt : idx.toNat / 64 < ws.length := by rw [hws]; simp [numWords]; omega
    have hsh_lt : idx.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
    have hbit_eq : ws[idx.toNat / 64]!.getLsbD (idx.toNat % 64) = bsTest bs idx.toNat := by
      rw [hbit idx.toNat hlt, bsTest, List.getD_eq_getElem?_getD,
        getElem!_pos bs idx.toNat (hbs ▸ hlt), List.getElem?_eq_getElem (hbs ▸ hlt)]
      rfl
    sym =>
      fsteps
      ftactic =>
        rename_i pk hpk_eq _ hm_out
        have hm_new := wordsMatch_set ⟨hbs, hws, hbit, hpad⟩ hlt
        rw [list_getElem_eq_getElem! ws _ (u64_shr6_mul8_div8 idx), u64_and63_mod64 idx,
          show (1 : BitVec 64) = 1#64 from rfl, bit64_extract_eq ws[idx.toNat / 64]! hsh_lt,
          hbit_eq]
        refine hQ _ (bitSet_at_intro (by simpa [bsSet_length] using hlt58)
          (by rw [bsSet_length]; exact hm_new) ?_)
        rw [hpk_eq, list_getElem_eq_getElem! ws _ (u64_shr6_mul8_div8 idx),
          u64_shr6_mul8_div8 idx, u64_and63_lit_mod64 idx] at hm_out
        have hshEq : (1#64 <<< BitVec.ofNat 64 (idx.toNat % 64)) = 1#64 <<< (idx.toNat % 64) := by
          change (1#64 <<< (BitVec.ofNat 64 (idx.toNat % 64)).toNat) = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simpa only [bsSet_length, List.length_set, hshEq] using sep_cast hm_out (by ac_rfl)
  · have hge_nat : bs.length ≤ idx.toNat := Nat.le_of_not_lt hlt
    have htest_f : bsTest bs idx.toNat = false := by
      simp [bsTest, List.getD_eq_getElem?_getD, List.getElem?_eq_none (hbs ▸ hge_nat)]
    have hset_eq : bsSet bs idx.toNat = bs := by simp [bsSet, hlt]
    sym =>
      fsteps
      ftactic =>
        rw [htest_f, hset_eq] at hQ
        simpa using hQ m hm_at

/-- WP proof for `c0_bitset_clr`. -/
theorem c0_bitset_clr_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bitset_clr.as) (m : Mem 64)
      (Q : Post c0_bitset_clr.rs) (X : XPost),
    c0BitSetClrSpec xs m Q X → Func.wp Γ c0_bitset_clr.body xs m Q X := by
  dsimp only [c0_bitset_clr]
  rintro ⟨pBs, idx, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0BitSetClrSpec] at hSpec
  rcases hSpec with ⟨pWords, bs, R, hm_at, hQ⟩
  obtain ⟨hlt58, ws, hmatch, hm⟩ := bitSet_at_elim hm_at
  rcases hmatch with ⟨hbs, hws, hbit, hpad⟩
  unfold Func.wp c0_bitset_clr_body
  by_cases hlt : idx.toNat < bs.length
  · have hwi_lt : idx.toNat / 64 < ws.length := by rw [hws]; simp [numWords]; omega
    have hsh_lt : idx.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
    have hbit_eq : ws[idx.toNat / 64]!.getLsbD (idx.toNat % 64) = bsTest bs idx.toNat := by
      rw [hbit idx.toNat hlt, bsTest, List.getD_eq_getElem?_getD,
        getElem!_pos bs idx.toNat (hbs ▸ hlt), List.getElem?_eq_getElem (hbs ▸ hlt)]
      rfl
    sym =>
      fsteps
      ftactic =>
        rename_i pk hpk_eq _ hm_out
        have hm_new := wordsMatch_clr ⟨hbs, hws, hbit, hpad⟩ hlt
        rw [list_getElem_eq_getElem! ws _ (u64_shr6_mul8_div8 idx), u64_and63_mod64 idx,
          show (1 : BitVec 64) = 1#64 from rfl, bit64_extract_eq ws[idx.toNat / 64]! hsh_lt,
          hbit_eq]
        refine hQ _ (bitSet_at_intro (by simpa [bsClr_length] using hlt58)
          (by rw [bsClr_length]; exact hm_new) ?_)
        rw [hpk_eq, list_getElem_eq_getElem! ws _ (u64_shr6_mul8_div8 idx),
          u64_shr6_mul8_div8 idx, u64_and63_lit_mod64 idx] at hm_out
        have hshEq : (1#64 <<< BitVec.ofNat 64 (idx.toNat % 64)) = 1#64 <<< (idx.toNat % 64) := by
          change (1#64 <<< (BitVec.ofNat 64 (idx.toNat % 64)).toNat) = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simpa only [bsClr_length, List.length_set, hshEq] using sep_cast hm_out (by ac_rfl)
  · have hge_nat : bs.length ≤ idx.toNat := Nat.le_of_not_lt hlt
    have htest_f : bsTest bs idx.toNat = false := by
      simp [bsTest, List.getD_eq_getElem?_getD, List.getElem?_eq_none (hbs ▸ hge_nat)]
    have hclr_eq : bsClr bs idx.toNat = bs := by simp [bsClr, hlt]
    sym =>
      fsteps
      ftactic =>
        rw [htest_f, hclr_eq] at hQ
        simpa using hQ m hm_at

/-- WP proof for `c0_bitset_count`. -/
theorem c0_bitset_count_wp (Γ : Env) (hPopcnt : Γ.Has "c0_swar_popcnt64" c0SwarPopcnt64Spec) :
    ∀ (xs : Tup Val c0_bitset_count.as) (m : Mem 64)
      (Q : Post c0_bitset_count.rs) (X : XPost),
    c0BitSetCountSpec xs m Q X → Func.wp Γ c0_bitset_count.body xs m Q X := by
  dsimp only [c0_bitset_count]
  rintro ⟨pBs, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0BitSetCountSpec] at hSpec
  rcases hSpec with ⟨pWords, bs, R, hm_at, hQ⟩
  obtain ⟨hlt58, ws, hmatch, hm⟩ := bitSet_at_elim hm_at
  have hbsLen := hmatch.1
  have hwsLen := hmatch.2.1
  have hnw_53 : ws.length < 2 ^ 53 := by rw [hwsLen, numWords]; omega
  let hdrBytes : List UInt8 :=
    ({ words := pWords
     , nbits := BitVec.ofNat 64 bs.length
     , nwords := BitVec.ofNat 64 ws.length } : C0BitSet).toBytes
  unfold Func.wp c0_bitset_count_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_record
        (ts := [i64, i64]) (α := Nat)
        (fun i => (BitVec.ofNat 64 (wordsPopcnt (ws.take i)), BitVec.ofNat 64 i, ()))
        (fun i => ws.length - i)
        (fun i => i ≤ ws.length)
        (fun _ => bytes pBs hdrBytes ⋆ array (t := i64) pWords ws)
        R
        ?_ ?_
      · intro J hJ
        sym =>
          fsteps_nogrp
          ftactic =>
            refine hJ 0 m (Nat.zero_le _) (by simpa [wordsPopcnt] using hm)
      · intro J i ml hi hml ih
        by_cases hdone : ws.length ≤ i
        · have heq : i = ws.length := by omega
          subst heq
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [List.take_length, wordsPopcnt_eq_bsCount hmatch]
              exact hQ ml (bitSet_at_intro hlt58 hmatch (by simpa [hdrBytes] using hml))
        · have hlt : i < ws.length := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec
              apply hPopcnt
              dsimp only [c0SwarPopcnt64Spec]
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hwi_idx : (BitVec.ofNat 64 i * 8#64).toNat / 8 = i :=
                    u64_ofNat_mul8_div8 (by omega)
                  have hsum := wordsPopcnt_take_succ ws hlt
                  have hadd : BitVec.ofNat 64 (wordsPopcnt (ws.take i)) +
                      BitVec.ofNat 64 (bitCount64 ws[i]!) =
                      BitVec.ofNat 64 (wordsPopcnt (ws.take (i + 1))) := by
                    rw [getElem!_pos ws i hlt, hsum]
                    apply BitVec.eq_of_toNat_eq
                    simp [Nat.add_mod]
                  rw [list_getElem_eq_getElem! ws _ hwi_idx, hadd,
                    show BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) from by
                      apply BitVec.eq_of_toNat_eq
                      simp [Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]]
                  exact ih (i + 1) ml (by omega) (by omega) hml

/-- WP proof for `c0_bitset_next_set`. -/
theorem c0_bitset_next_set_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bitset_next_set.as) (m : Mem 64)
      (Q : Post c0_bitset_next_set.rs) (X : XPost),
    c0BitSetNextSetSpec xs m Q X → Func.wp Γ c0_bitset_next_set.body xs m Q X := by
  dsimp only [c0_bitset_next_set]
  rintro ⟨pBs, start, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0BitSetNextSetSpec] at hSpec
  rcases hSpec with ⟨pWords, bs, R, hm_at, hQ⟩
  obtain ⟨hlt58, ws, hmatch, hm⟩ := bitSet_at_elim hm_at
  have hbsLen := hmatch.1
  have hwsLen := hmatch.2.1
  have hnw_53 : ws.length < 2 ^ 53 := by rw [hwsLen, numWords]; omega
  let hdrBytes : List UInt8 :=
    ({ words := pWords
     , nbits := BitVec.ofNat 64 bs.length
     , nwords := BitVec.ofNat 64 ws.length } : C0BitSet).toBytes
  unfold Func.wp c0_bitset_next_set_body
  by_cases hstart_ge : bs.length ≤ start.toNat
  · have hnone : bsNextSet bs start.toNat = none := bsNextSet_of_ge hstart_ge
    sym =>
      fsteps
      ftactic =>
        rw [hnone] at hQ
        exact hQ m hm_at
  · have hstart_lt : start.toNat < bs.length := Nat.lt_of_not_le hstart_ge
    have hwi0_lt : start.toNat / 64 < ws.length := by rw [hwsLen]; simp [numWords]; omega
    have hsh0_lt : start.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
    have hwi0_bv : (start >>> 6).toNat = start.toNat / 64 := by
      simp [Nat.shiftRight_eq_div_pow]
    have hidx0 := u64_shr6_mul8_div8 start
    have htail := bsNextSet_of_word_tail hmatch hwi0_lt hsh0_lt (by omega)
    rw [show start.toNat / 64 * 64 + start.toNat % 64 = start.toNat by omega] at htail
    let w0 : BitVec 64 := (ws[start.toNat / 64]! >>> (start.toNat % 64)) <<< (start.toNat % 64)
    by_cases hw0_ne : w0 ≠ 0#64
    · have hw0_ok := htail.1 hw0_ne
      have hclz : w0.reverse.clz.toNat < 64 := hw0_ok.1
      have hlt_bs : start.toNat / 64 * 64 + w0.reverse.clz.toNat < bs.length := hw0_ok.2.2.1
      sym =>
        fsteps_nogrp
        · tactic =>
            rw [list_getElem_eq_getElem! ws _ hidx0, u64_and63_mod64 start]
            change Q ((start >>> (6 : Nat) <<< (6 : Nat)) + w0.reverse.clz, ()) m
            rw [hw0_ok.2.2.2] at hQ
            have hres : (start >>> (6 : Nat) <<< (6 : Nat) + w0.reverse.clz) =
                BitVec.ofNat 64 (start.toNat / 64 * 64 + w0.reverse.clz.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hwi0_bv, Nat.shiftLeft_eq,
                show (2 ^ 6 : Nat) = 64 by decide,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rw [hres]
            exact hQ m hm_at
        · tactic =>
            rename_i hc
            have hmod : (start >>> 6).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = start.toNat / 64 := by
              rw [hwi0_bv, show 8 % 2 ^ 64 = 8 from rfl, Nat.mod_eq_of_lt (by omega),
                Nat.mul_div_cancel _ (by omega)]
            have hw0_rhs :
                ws[start.toNat / 64]! >>> (start.toNat % 64) <<< (start.toNat % 64) = w0 := rfl
            rw [list_getElem_eq_getElem! ws _ hmod, u64_and63_mod64 start, hw0_rhs,
              show (start >>> OfNat.ofNat 6 <<< OfNat.ofNat 6 : BitVec 64) =
                start >>> 6 <<< 6 from rfl,
              BitVec.toNat_shiftLeft, hwi0_bv, Nat.shiftLeft_eq,
              show (2 ^ 6 : Nat) = 64 by decide, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
            exact False.elim (hc hlt_bs)
        · tactic =>
            rename_i hc
            have hmod : (start >>> 6).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = start.toNat / 64 := by
              rw [hwi0_bv, show 8 % 2 ^ 64 = 8 from rfl, Nat.mod_eq_of_lt (by omega),
                Nat.mul_div_cancel _ (by omega)]
            rw [list_getElem_eq_getElem! ws _ hmod, u64_and63_mod64 start] at hc
            have hcw : w0 = 0#64 := hc
            exact False.elim (hw0_ne hcw)
    · have hw0_eq : w0 = 0#64 := Classical.not_not.mp hw0_ne
      have hskip0 : bsNextSet bs start.toNat = bsNextSet bs ((start.toNat / 64 + 1) * 64) :=
        htail.2 hw0_eq
      have hw0_c0 : (ws[(start >>> 6 * 8#64).toNat / 8]'(by rw [hidx0]; exact hwi0_lt) >>>
          ((start &&& (63 : BitVec 64)).toNat % 64)) <<<
          ((start &&& (63 : BitVec 64)).toNat % 64) = 0#64 := by
        rw [list_getElem_eq_getElem! ws _ hidx0, u64_and63_mod64 start]
        exact hw0_eq
      sym =>
        fsteps_nogrp
        · tactic =>
            refine wp_while_record
              (ts := [i64]) (α := Nat)
              (fun wi => (BitVec.ofNat 64 wi, ()))
              (fun wi => ws.length - wi)
              (fun wi => wi ≤ ws.length ∧ bsNextSet bs start.toNat = bsNextSet bs (wi * 64))
              (fun _ => bytes pBs hdrBytes ⋆ array (t := i64) pWords ws)
              R
              ?_ ?_
            · intro J hJ
              sym =>
                fsteps_nogrp
                · tactic =>
                    rw [show (start >>> OfNat.ofNat 6 : BitVec 64) = start >>> 6 from rfl,
                      hwi0_bv, show BitVec.toNat 1 = 1 from rfl]
                    exact ⟨by omega, hskip0⟩
                · tactic => simpa [hdrBytes] using hm
            · intro J wi ml ⟨hwi_le, hinv⟩ hml ih
              by_cases hdone : ws.length ≤ wi
              · have heq : wi = ws.length := by omega
                subst heq
                have hnone_wi : bsNextSet bs (ws.length * 64) = none :=
                  bsNextSet_of_ge (by rw [hwsLen]; simp [numWords]; omega)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rw [hinv, hnone_wi] at hQ
                    exact hQ ml (bitSet_at_intro hlt58 hmatch (by simpa [hdrBytes] using hml))
              · have hwi_lt : wi < ws.length := by omega
                have hwi_bound : wi * 64 < bs.length := by
                  rw [hwsLen, numWords] at hwi_lt; omega
                have hwi_idx : (BitVec.ofNat 64 wi * 8#64).toNat / 8 = wi :=
                  u64_ofNat_mul8_div8 (by omega)
                have htail_i := bsNextSet_of_word_tail hmatch hwi_lt (by decide : 0 < 64) hwi_bound
                simp only [Nat.add_zero] at htail_i
                rw [BitVec.ushiftRight_zero, BitVec.shiftLeft_zero] at htail_i
                by_cases hwi_ne : ws[wi]! ≠ 0#64
                · have hhit := htail_i.1 hwi_ne
                  have hclz_i : ws[wi]!.reverse.clz.toNat < 64 := hhit.1
                  have hlt_bs_i : wi * 64 + ws[wi]!.reverse.clz.toNat < bs.length := hhit.2.2.1
                  have hhe : wi % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = wi := by
                    rw [Nat.mod_eq_of_lt (by omega : wi < 2 ^ 64), show 8 % 2 ^ 64 = 8 from rfl,
                      Nat.mod_eq_of_lt (by omega : wi * 8 < 2 ^ 64),
                      Nat.mul_div_cancel _ (by omega)]
                  have hwi_ne_c0 :
                      ws[wi % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by rw [hhe]; exact hwi_lt) ≠
                        0#64 := by
                    rw [list_getElem_eq_getElem! ws _ hhe]
                    exact hwi_ne
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        rw [getElem!_pos ws wi hwi_lt] at hclz_i hlt_bs_i hhit
                        rw [hinv, hhit.2.2.2] at hQ
                        have hres : (BitVec.ofNat 64 wi <<< OfNat.ofNat 6 +
                            ws[(BitVec.ofNat 64 wi * 8#64).toNat / 8].reverse.clz) =
                            BitVec.ofNat 64 (wi * 64 + ws[wi].reverse.clz.toNat) := by
                          apply BitVec.eq_of_toNat_eq
                          rw [list_getElem_eq_getElem! ws _ hwi_idx, getElem!_pos ws wi hwi_lt,
                            show (BitVec.ofNat 64 wi <<< OfNat.ofNat 6 : BitVec 64) =
                              BitVec.ofNat 64 wi <<< 6 from rfl,
                            BitVec.toNat_add, BitVec.toNat_shiftLeft,
                            bv64_ofNat_toNat_of_lt (by omega : wi < 2 ^ 64), Nat.shiftLeft_eq,
                            show (2 ^ 6 : Nat) = 64 by decide, Nat.mod_eq_of_lt (by omega),
                            Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega)]
                        rw [hres]
                        exact hQ ml (bitSet_at_intro hlt58 hmatch (by simpa [hdrBytes] using hml))
                    · tactic =>
                        rw [getElem!_pos ws wi hwi_lt] at hclz_i hlt_bs_i
                        have hlt_mod : ((BitVec.ofNat 64 wi <<< OfNat.ofNat 6 : BitVec 64).toNat +
                            ws[wi % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8].reverse.clz.toNat) %
                              2 ^ 64 < bs.length % 2 ^ 64 := by
                          rw [list_getElem_eq_getElem! ws _ hhe, getElem!_pos ws wi hwi_lt,
                            show (BitVec.ofNat 64 wi <<< OfNat.ofNat 6 : BitVec 64) =
                              BitVec.ofNat 64 wi <<< 6 from rfl,
                            BitVec.toNat_shiftLeft, bv64_ofNat_toNat_of_lt (by omega : wi < 2 ^ 64),
                            Nat.shiftLeft_eq, show (2 ^ 6 : Nat) = 64 by decide,
                            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                            Nat.mod_eq_of_lt (by omega)]
                          omega
                        exact False.elim (‹¬ _ < bs.length % 2 ^ 64› hlt_mod)
                · have hwi_z : ws[wi]! = 0#64 := Classical.not_not.mp hwi_ne
                  have hnext_inv : bsNextSet bs start.toNat = bsNextSet bs ((wi + 1) * 64) :=
                    hinv.trans (htail_i.2 hwi_z)
                  have hwi_z_c0 : ws[wi % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                      rw [Nat.mod_eq_of_lt (by omega : wi < 2 ^ 64), show 8 % 2 ^ 64 = 8 from rfl,
                        Nat.mod_eq_of_lt (by omega : wi * 8 < 2 ^ 64),
                        Nat.mul_div_cancel _ (by omega)]
                      exact hwi_lt) = 0#64 := by
                    have he : wi % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = wi := by
                      rw [Nat.mod_eq_of_lt (by omega), show 8 % 2 ^ 64 = 8 from rfl,
                        Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by omega)]
                    rw [list_getElem_eq_getElem! ws _ he, hwi_z]
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        rw [bv64_ofNat_toNat_of_lt (by omega),
                          show (1 : BitVec 64).toNat = 1 from rfl]
                        omega
                    · tactic =>
                        rw [bv64_ofNat_toNat_of_lt (by omega),
                          show (1 : BitVec 64).toNat = 1 from rfl]
                        exact ⟨by omega, hnext_inv⟩
                    · tactic => exact hml

/-- WP proof for `c0_bitset_union`. -/
theorem c0_bitset_union_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bitset_union.as) (m : Mem 64)
      (Q : Post c0_bitset_union.rs) (X : XPost),
    c0BitSetUnionSpec xs m Q X → Func.wp Γ c0_bitset_union.body xs m Q X := by
  dsimp only [c0_bitset_union]
  rintro ⟨pDst, pSrc, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0BitSetUnionSpec] at hSpec
  rcases hSpec with ⟨wDst, wSrc, dBs, sBs, R, hm_at, hQ⟩
  obtain ⟨hd58, dWs, hs58, sWs, hdMatch, hsMatch, hm⟩ := bitSet_at2_elim hm_at
  have hdW : dWs.length = numWords dBs.length := hdMatch.2.1
  have hsW : sWs.length = numWords sBs.length := hsMatch.2.1
  unfold Func.wp c0_bitset_union_body
  by_cases heqLen : dBs.length = sBs.length
  · have hnw_eq : dWs.length = sWs.length := by rw [hdW, hsW, heqLen]
    have hnw_53 : dWs.length < 2 ^ 53 := by rw [hdW, numWords]; omega
    let hdrD : List UInt8 :=
      ({ words := wDst, nbits := BitVec.ofNat 64 dBs.length
       , nwords := BitVec.ofNat 64 dWs.length } : C0BitSet).toBytes
    let hdrS : List UInt8 :=
      ({ words := wSrc, nbits := BitVec.ofNat 64 sBs.length
       , nwords := BitVec.ofNat 64 sWs.length } : C0BitSet).toBytes
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_while_record
          (ts := [i64]) (α := Nat)
          (fun i => (BitVec.ofNat 64 i, ()))
          (fun i => dWs.length - i)
          (fun i => i ≤ dWs.length)
          (fun i => bytes pDst hdrD ⋆
            array (t := i64) wDst (List.zipWith (· ||| ·) (dWs.take i) (sWs.take i) ++ dWs.drop i) ⋆
            bytes pSrc hdrS ⋆ array (t := i64) wSrc sWs)
          R
          ?_ ?_
        · intro J hJ
          sym =>
            fsteps_nogrp
            · tactic => exact Nat.zero_le _
            · tactic =>
                have hml0 : (bytes pDst hdrD ⋆ array (t := i64) wDst dWs ⋆ bytes pSrc hdrS ⋆
                    array (t := i64) wSrc sWs ⋆ R) m := hm
                simpa using hml0
        · intro J i ml hi hml ih
          by_cases hdone : dWs.length ≤ i
          · have heq : i = dWs.length := by omega
            subst heq
            simp only [beq_iff_eq.mpr heqLen, ↓reduceIte] at hQ
            sym =>
              fsteps_nogrp
              ftactic =>
                have hzipMatch := wordsMatch_zipBitwise (· ||| ·) (· || ·) (bsUnion dBs sBs)
                  (bsUnion_length heqLen) (fun k hk => bsUnion_getElem heqLen hk)
                  (fun a b _ _ => BitVec.getLsbD_or) rfl hdMatch (heqLen ▸ hsMatch)
                have hlenZ : (List.zipWith (· ||| ·) dWs sWs).length = dWs.length := by
                  simp [List.length_zipWith, hnw_eq]
                have htake_d : dWs.take dWs.length = dWs := List.take_length
                have htake_s : sWs.take dWs.length = sWs := by rw [hnw_eq]; exact List.take_length
                have hml1 :
                    (bytes pDst hdrD ⋆ array (t := i64) wDst (List.zipWith (· ||| ·) dWs sWs) ⋆
                      bytes pSrc hdrS ⋆ array (t := i64) wSrc sWs ⋆ R) ml := by
                  simpa [htake_d, htake_s, List.drop_length, List.append_nil] using hml
                have hml' :
                    (bytes pDst hdrD ⋆ array (t := i64) wDst (List.zipWith (· ||| ·) dWs sWs) ⋆
                      (bytes pSrc hdrS ⋆ array (t := i64) wSrc sWs ⋆ R)) ml :=
                  sep_cast hml1 (by ac_rfl)
                have hm_d := bitSet_at_intro (bs := bsUnion dBs sBs)
                  (by simpa [bsUnion_length heqLen] using hd58)
                  (by rw [bsUnion_length heqLen]; exact hzipMatch)
                  (by simpa [hdrD, bsUnion_length heqLen, hlenZ] using hml')
                have hm_s1 : (bytes pSrc hdrS ⋆ array (t := i64) wSrc sWs ⋆
                    (BitSet.At pDst wDst (bsUnion dBs sBs) ⋆ R)) ml := sep_cast hm_d (by ac_rfl)
                have hm_s :
                    (BitSet.At pSrc wSrc sBs ⋆ (BitSet.At pDst wDst (bsUnion dBs sBs) ⋆ R)) ml :=
                  @bitSet_at_intro pSrc wSrc sBs sWs (BitSet.At pDst wDst (bsUnion dBs sBs) ⋆ R) ml
                    hs58 hsMatch (by simpa [hdrS] using hm_s1)
                exact sep_cast hm_s (by ac_rfl)
          · have hlt : i < dWs.length := by omega
            have hi_idx : (BitVec.ofNat 64 i * 8#64).toNat / 8 = i :=
              u64_ofNat_mul8_div8 (by omega)
            let curWs := List.zipWith (· ||| ·) (dWs.take i) (sWs.take i) ++ dWs.drop i
            have hcurLen : curWs.length = dWs.length := by
              dsimp [curWs]; simp [List.length_take, hnw_eq]; omega
            change (bytes pDst hdrD ⋆ array (t := i64) wDst curWs ⋆ bytes pSrc hdrS ⋆
              array (t := i64) wSrc sWs ⋆ R) ml at hml
            sym =>
              fsteps_nogrp
              · tactic =>
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                    show (1 : BitVec 64).toNat = 1 from rfl]; omega
              · tactic =>
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                    show (1 : BitVec 64).toNat = 1 from rfl]; omega
              · tactic =>
                  rename_i pk hpk_eq _ hm_out
                  have hnext := zipWith_take_drop_set (· ||| ·) dWs sWs hlt hnw_eq
                  have hcur_i : curWs[i] = dWs[i] := by
                    dsimp [curWs]
                    rw [List.getElem_append_right (by simp [List.length_take, hnw_eq]; omega)]
                    simp [List.length_take, Nat.min_eq_left (by omega : i ≤ dWs.length),
                      Nat.min_eq_left (by omega : i ≤ sWs.length)]
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                    show (1 : BitVec 64).toNat = 1 from rfl]
                  rw [hpk_eq, list_getElem_eq_getElem! curWs _ hi_idx,
                    list_getElem_eq_getElem! sWs _ hi_idx, getElem!_pos curWs i (by omega),
                    getElem!_pos sWs i (by omega), hcur_i, hi_idx] at hm_out
                  dsimp [curWs] at hm_out
                  rw [hnext] at hm_out
                  exact sep_cast hm_out (by ac_rfl)
  · have hne_nat : dBs.length % 2 ^ 64 ≠ sBs.length % 2 ^ 64 := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact heqLen
    sym =>
      fsteps_nogrp
      ftactic =>
        simp only [mt beq_iff_eq.mp heqLen] at hQ
        simpa using hQ m hm_at

/-- WP proof for `c0_bitset_inter`. -/
theorem c0_bitset_inter_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bitset_inter.as) (m : Mem 64)
      (Q : Post c0_bitset_inter.rs) (X : XPost),
    c0BitSetInterSpec xs m Q X → Func.wp Γ c0_bitset_inter.body xs m Q X := by
  dsimp only [c0_bitset_inter]
  rintro ⟨pDst, pSrc, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0BitSetInterSpec] at hSpec
  rcases hSpec with ⟨wDst, wSrc, dBs, sBs, R, hm_at, hQ⟩
  obtain ⟨hd58, dWs, hs58, sWs, hdMatch, hsMatch, hm⟩ := bitSet_at2_elim hm_at
  have hdW : dWs.length = numWords dBs.length := hdMatch.2.1
  have hsW : sWs.length = numWords sBs.length := hsMatch.2.1
  unfold Func.wp c0_bitset_inter_body
  by_cases heqLen : dBs.length = sBs.length
  · have hnw_eq : dWs.length = sWs.length := by rw [hdW, hsW, heqLen]
    have hnw_53 : dWs.length < 2 ^ 53 := by rw [hdW, numWords]; omega
    let hdrD : List UInt8 :=
      ({ words := wDst, nbits := BitVec.ofNat 64 dBs.length
       , nwords := BitVec.ofNat 64 dWs.length } : C0BitSet).toBytes
    let hdrS : List UInt8 :=
      ({ words := wSrc, nbits := BitVec.ofNat 64 sBs.length
       , nwords := BitVec.ofNat 64 sWs.length } : C0BitSet).toBytes
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_while_record
          (ts := [i64]) (α := Nat)
          (fun i => (BitVec.ofNat 64 i, ()))
          (fun i => dWs.length - i)
          (fun i => i ≤ dWs.length)
          (fun i => bytes pDst hdrD ⋆
            array (t := i64) wDst (List.zipWith (· &&& ·) (dWs.take i) (sWs.take i) ++ dWs.drop i) ⋆
            bytes pSrc hdrS ⋆ array (t := i64) wSrc sWs)
          R
          ?_ ?_
        · intro J hJ
          sym =>
            fsteps_nogrp
            · tactic => exact Nat.zero_le _
            · tactic =>
                have hml0 : (bytes pDst hdrD ⋆ array (t := i64) wDst dWs ⋆ bytes pSrc hdrS ⋆
                    array (t := i64) wSrc sWs ⋆ R) m := hm
                simpa using hml0
        · intro J i ml hi hml ih
          by_cases hdone : dWs.length ≤ i
          · have heq : i = dWs.length := by omega
            subst heq
            simp only [beq_iff_eq.mpr heqLen, ↓reduceIte] at hQ
            sym =>
              fsteps_nogrp
              ftactic =>
                have hzipMatch := wordsMatch_zipBitwise (· &&& ·) (· && ·) (bsInter dBs sBs)
                  (bsInter_length heqLen) (fun k hk => bsInter_getElem heqLen hk)
                  (fun a b _ _ => BitVec.getLsbD_and) rfl hdMatch (heqLen ▸ hsMatch)
                have hlenZ : (List.zipWith (· &&& ·) dWs sWs).length = dWs.length := by
                  simp [List.length_zipWith, hnw_eq]
                have htake_d : dWs.take dWs.length = dWs := List.take_length
                have htake_s : sWs.take dWs.length = sWs := by rw [hnw_eq]; exact List.take_length
                have hml1 :
                    (bytes pDst hdrD ⋆ array (t := i64) wDst (List.zipWith (· &&& ·) dWs sWs) ⋆
                      bytes pSrc hdrS ⋆ array (t := i64) wSrc sWs ⋆ R) ml := by
                  simpa [htake_d, htake_s, List.drop_length, List.append_nil] using hml
                have hml' :
                    (bytes pDst hdrD ⋆ array (t := i64) wDst (List.zipWith (· &&& ·) dWs sWs) ⋆
                      (bytes pSrc hdrS ⋆ array (t := i64) wSrc sWs ⋆ R)) ml :=
                  sep_cast hml1 (by ac_rfl)
                have hm_d := bitSet_at_intro (bs := bsInter dBs sBs)
                  (by simpa [bsInter_length heqLen] using hd58)
                  (by rw [bsInter_length heqLen]; exact hzipMatch)
                  (by simpa [hdrD, bsInter_length heqLen, hlenZ] using hml')
                have hm_s1 : (bytes pSrc hdrS ⋆ array (t := i64) wSrc sWs ⋆
                    (BitSet.At pDst wDst (bsInter dBs sBs) ⋆ R)) ml := sep_cast hm_d (by ac_rfl)
                have hm_s :
                    (BitSet.At pSrc wSrc sBs ⋆ (BitSet.At pDst wDst (bsInter dBs sBs) ⋆ R)) ml :=
                  @bitSet_at_intro pSrc wSrc sBs sWs (BitSet.At pDst wDst (bsInter dBs sBs) ⋆ R) ml
                    hs58 hsMatch (by simpa [hdrS] using hm_s1)
                exact sep_cast hm_s (by ac_rfl)
          · have hlt : i < dWs.length := by omega
            have hi_idx : (BitVec.ofNat 64 i * 8#64).toNat / 8 = i :=
              u64_ofNat_mul8_div8 (by omega)
            let curWs := List.zipWith (· &&& ·) (dWs.take i) (sWs.take i) ++ dWs.drop i
            have hcurLen : curWs.length = dWs.length := by
              dsimp [curWs]; simp [List.length_take, hnw_eq]; omega
            change (bytes pDst hdrD ⋆ array (t := i64) wDst curWs ⋆ bytes pSrc hdrS ⋆
              array (t := i64) wSrc sWs ⋆ R) ml at hml
            sym =>
              fsteps_nogrp
              · tactic =>
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                    show (1 : BitVec 64).toNat = 1 from rfl]; omega
              · tactic =>
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                    show (1 : BitVec 64).toNat = 1 from rfl]; omega
              · tactic =>
                  rename_i pk hpk_eq _ hm_out
                  have hnext := zipWith_take_drop_set (· &&& ·) dWs sWs hlt hnw_eq
                  have hcur_i : curWs[i] = dWs[i] := by
                    dsimp [curWs]
                    rw [List.getElem_append_right (by simp [List.length_take, hnw_eq]; omega)]
                    simp [List.length_take, Nat.min_eq_left (by omega : i ≤ dWs.length),
                      Nat.min_eq_left (by omega : i ≤ sWs.length)]
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                    show (1 : BitVec 64).toNat = 1 from rfl]
                  rw [hpk_eq, list_getElem_eq_getElem! curWs _ hi_idx,
                    list_getElem_eq_getElem! sWs _ hi_idx, getElem!_pos curWs i (by omega),
                    getElem!_pos sWs i (by omega), hcur_i, hi_idx] at hm_out
                  dsimp [curWs] at hm_out
                  rw [hnext] at hm_out
                  exact sep_cast hm_out (by ac_rfl)
  · have hne_nat : dBs.length % 2 ^ 64 ≠ sBs.length % 2 ^ 64 := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact heqLen
    sym =>
      fsteps_nogrp
      ftactic =>
        simp only [mt beq_iff_eq.mp heqLen] at hQ
        simpa using hQ m hm_at

end

open Std.ExtHashMap
open LeanQbe.T.Native

/-! ## Opcode Byte Decoder, `u64ToLeBytes` Bridges, & `exec` Loop Helpers -/

private theorem u64ToLeBytes_length (x : BitVec 64) : (u64ToLeBytes x).length = 8 := by
  simp [u64ToLeBytes]

private theorem u64ToLeBytes_eq_intToBytes_aux (n : Nat) :
    Int.toBytes 8 (n : Int) =
      (List.range 8).map (fun i => UInt8.ofNat ((n / 2 ^ (8 * i)) % 256)) := by
  apply List.ext_getElem (by rw [Int.toBytes_length]; simp)
  intro i hi _
  have hi8 : i < 8 := by rwa [Int.toBytes_length] at hi
  simp only [Int.toBytes, Int.take, List.getElem_map, List.getElem_range]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact congrArg UInt8.ofNat (by omega)

private theorem u64ToLeBytes_eq_intToBytes (x : BitVec 64) :
    Int.toBytes 8 x.toInt = u64ToLeBytes x := by
  have hmod : Int.toBytes 8 x.toInt = Int.toBytes 8 (x.toNat : Int) := by
    have hx := x.isLt
    by_cases h : x.toNat < 2 ^ 63
    · have : x.toInt = (x.toNat : Int) := by simp [BitVec.toInt]; omega
      rw [this]
    · have : x.toInt = (x.toNat : Int) - 2 ^ 64 := by simp [BitVec.toInt]; omega
      rw [← Int.toBytes_emod (x := x.toInt), ← Int.toBytes_emod (x := (x.toNat : Int)), this]
      have htake : ((x.toNat : Int) - 2 ^ 64).take (8 * 8) = (x.toNat : Int).take (8 * 8) := by
        simp only [Int.take]; omega
      rw [htake]
  rw [hmod, u64ToLeBytes_eq_intToBytes_aux]
  unfold u64ToLeBytes
  apply List.map_congr_left
  intro i hi
  have hi8 : i < 8 := List.mem_range.mp hi
  have hpow : (x >>> BitVec.ofNat 64 (8 * i)).toNat = x.toNat / 2 ^ (8 * i) := by
    have hsh : x >>> BitVec.ofNat 64 (8 * i) = x >>> (8 * i) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by omega : 8 * i < 2 ^ 64)]
    rw [hsh, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hpow]

private theorem u64ToLeBytes_eq_bytesOf1 (x : BitVec 64) :
    u64ToLeBytes x = bytesOf (t := i64) [x] := by
  have h1 : bytesOf (t := i64) [x] = Int.toBytes 8 x.toInt := by
    simp only [bytesOf, toBits, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      show i64.bytes = 8 from rfl]
    rw [show (8 * i64.bytes : Nat) = 64 from rfl, BitVec.setWidth_eq, BitVec.toInt_eq_toNat_bmod]
  rw [h1]
  exact (u64ToLeBytes_eq_intToBytes x).symm

private theorem array64_two_eq_byteArr (p a b : BitVec 64) :
    array (t := i64) p [a, b] = byteArr p (u64ToLeBytes a ++ u64ToLeBytes b) := by
  have hlenA : (u64ToLeBytes a).length = 8 := u64ToLeBytes_length a
  have hlenB : (u64ToLeBytes b).length = 8 := u64ToLeBytes_length b
  rw [byteArr_append, hlenA, byteArr_eq_bytes p _ (by omega),
    byteArr_eq_bytes (p + 8#64) _ (by omega),
    u64ToLeBytes_eq_bytesOf1 a, u64ToLeBytes_eq_bytesOf1 b,
    ← array64_eq_bytes p [a] (by simp),
    ← array64_eq_bytes (p + 8#64) [b] (by simp),
    array64_eq_array, array64_eq_array]
  change array (t := i64) p ([a] ++ [b]) = _
  rw [array_append (t := i64) p [a] [b], List.length_singleton, Nat.mul_one,
    show i64.bytes = 8 from rfl]

private theorem bytes_ext_eq {a : BitVec 64} {xs ys : List UInt8} {m : Mem 64}
    (hlen : xs.length = ys.length) (hfit : xs.length ≤ 2 ^ 64)
    (hx : bytes a xs m) (hy : bytes a ys m) : xs = ys := by
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have hl1 := load_bytes_at (base := a) (bs := xs) (i := i) (R := emp) (m := m)
    hi1 hfit (by simpa [sep_emp] using hx)
  have hl2 := load_bytes_at (base := a) (bs := ys) (i := i) (R := emp) (m := m)
    hi2 (hlen ▸ hfit) (by simpa [sep_emp] using hy)
  rw [hl1, Option.some.injEq] at hl2
  have hmod := congrArg BitVec.toNat hl2
  have hx8 : xs[i].toNat < 2 ^ 8 := xs[i].toNat_lt
  have hy8 : ys[i].toNat < 2 ^ 8 := ys[i].toNat_lt
  simp only [BitVec.toNat_ofNat] at hmod
  rw [Nat.mod_eq_of_lt hx8, Nat.mod_eq_of_lt hy8] at hmod
  exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
    rw [UInt8.toNat_toBitVec, UInt8.toNat_toBitVec]; exact hmod))

private theorem bytesOf_i64_flatMap_u64 (ws : List (BitVec 64)) :
    bytesOf (t := i64) ws = ws.flatMap u64ToLeBytes := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hcons : bytesOf (t := i64) (w :: ws) =
        bytesOf (t := i64) [w] ++ bytesOf (t := i64) ws := by
      simp [bytesOf]
    rw [hcons, List.flatMap_cons, ← u64ToLeBytes_eq_bytesOf1 w, ih]

private theorem u8_testBit_shift (x : BitVec 64) {k j : Nat} (hk : k < 8) (hj : j < 64) :
    (BitVec.ofNat 64 ((x >>> BitVec.ofNat 64 (8 * k)).toNat % 256) <<<
      BitVec.ofNat 64 (8 * k)).getLsbD j =
      (decide (j / 8 = k) && x.getLsbD j) := by
  have hshR : x >>> BitVec.ofNat 64 (8 * k) = x >>> (8 * k) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]
  have hshL : ∀ y : BitVec 64, y <<< BitVec.ofNat 64 (8 * k) = y <<< (8 * k) := by
    intro y; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]
  rw [hshR, hshL, BitVec.getLsbD_shiftLeft]
  by_cases hle : 8 * k ≤ j
  · simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_ofNat,
      show j - 8 * k < 64 by omega]
    rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
    by_cases hlt8 : j - 8 * k < 8
    · simp only [hlt8, decide_true, Bool.true_and, show j / 8 = k by omega,
        BitVec.toNat_ushiftRight, Nat.testBit_shiftRight, show 8 * k + (j - 8 * k) = j by omega,
        show ¬ j < 8 * k by omega, decide_false, Bool.not_false, Bool.true_and]
      rfl
    · simp [hlt8, show j / 8 ≠ k by omega]
  · simp [hle, show j / 8 ≠ k by omega]

private theorem bytesToU64At_zero_cons8 (x : BitVec 64) (rest : List UInt8) :
    bytesToU64At (u64ToLeBytes x ++ rest) 0 = x := by
  have hget : ∀ k, k < 8 → ((u64ToLeBytes x ++ rest).getD (0 + k) 0).toNat =
      (x >>> BitVec.ofNat 64 (8 * k)).toNat % 256 := by
    intro k hk
    have hlen : (u64ToLeBytes x).length = 8 := u64ToLeBytes_length x
    rw [Nat.zero_add, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (hlen ▸ hk), List.getElem?_eq_getElem (hlen ▸ hk),
      Option.getD_some]
    simp only [u64ToLeBytes, List.getElem_map, List.getElem_range]
    have hbv : UInt8.ofNat ((x >>> BitVec.ofNat 64 (8 * k)).toNat % 256) =
        UInt8.ofBitVec (BitVec.ofNat 8 ((x >>> BitVec.ofNat 64 (8 * k)).toNat % 256)) := rfl
    rw [hbv, UInt8.toNat_ofBitVec, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  simp only [bytesToU64At, List.range_succ, List.range_zero, List.foldl_append,
    List.foldl_cons, List.foldl_nil, hget 0 (by decide), hget 1 (by decide),
    hget 2 (by decide), hget 3 (by decide), hget 4 (by decide), hget 5 (by decide),
    hget 6 (by decide), hget 7 (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.false_or,
    u8_testBit_shift x (by decide : 0 < 8) hj, u8_testBit_shift x (by decide : 1 < 8) hj,
    u8_testBit_shift x (by decide : 2 < 8) hj, u8_testBit_shift x (by decide : 3 < 8) hj,
    u8_testBit_shift x (by decide : 4 < 8) hj, u8_testBit_shift x (by decide : 5 < 8) hj,
    u8_testBit_shift x (by decide : 6 < 8) hj, u8_testBit_shift x (by decide : 7 < 8) hj]
  have hdiv : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 ∨
      j / 8 = 4 ∨ j / 8 = 5 ∨ j / 8 = 6 ∨ j / 8 = 7 := by omega
  rcases hdiv with h | h | h | h | h | h | h | h <;> simp [h]

private theorem bytesToU64At_drop (bs : List UInt8) (a b : Nat) :
    bytesToU64At bs (a + b) = bytesToU64At (bs.drop a) b := by
  have hget : ∀ i, bs.getD (a + b + i) 0 = (bs.drop a).getD (b + i) 0 := by
    intro i; simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]
  simp only [bytesToU64At, hget]

private theorem flatMap_u64_bytesToU64At (ws : List (BitVec 64)) (tail : List UInt8)
    {j : Nat} (hj : j < ws.length) :
    bytesToU64At (ws.flatMap u64ToLeBytes ++ tail) (8 * j) = ws[j]! := by
  have hsplit : ws.flatMap u64ToLeBytes =
      (ws.take j).flatMap u64ToLeBytes ++ u64ToLeBytes ws[j] ++
        (ws.drop (j + 1)).flatMap u64ToLeBytes := by
    have hs : ws = ws.take j ++ ws[j] :: ws.drop (j + 1) := by
      rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
    calc ws.flatMap u64ToLeBytes
        = (ws.take j ++ ws[j] :: ws.drop (j + 1)).flatMap u64ToLeBytes := by rw [← hs]
      _ = (ws.take j).flatMap u64ToLeBytes ++
            (u64ToLeBytes ws[j] ++ (ws.drop (j + 1)).flatMap u64ToLeBytes) := by
          rw [List.flatMap_append, List.flatMap_cons]
      _ = _ := by rw [← List.append_assoc]
  have hpreLen : ((ws.take j).flatMap u64ToLeBytes).length = 8 * j := by
    have hlen : ∀ xs : List (BitVec 64), (xs.flatMap u64ToLeBytes).length = 8 * xs.length := by
      intro xs; induction xs with
      | nil => simp
      | cons _ _ ih => simp [u64ToLeBytes_length, ih]; omega
    rw [hlen, List.length_take, Nat.min_eq_left (by omega)]
  rw [hsplit, List.append_assoc, List.append_assoc, ← hpreLen,
    ← Nat.add_zero ((ws.take j).flatMap u64ToLeBytes).length,
    bytesToU64At_drop, List.drop_left, getElem!_pos ws j hj]
  exact bytesToU64At_zero_cons8 ws[j] _

private theorem decodeOpPairs_length (bs : List UInt8) :
    (decodeOpPairs bs).length = bs.length / 16 := by
  simp [decodeOpPairs]

private theorem opsBytes_as_array64 (opsPtr : BitVec 64) (opsBytes : List UInt8)
    (hfit : opsBytes.length < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (byteArr opsPtr opsBytes ⋆ R) m) :
    ∃ opWords : List (BitVec 64),
      opWords.length = 2 * (opsBytes.length / 16) ∧
      (∀ oi, oi < opsBytes.length / 16 →
        opWords[2 * oi]! = bytesToU64At opsBytes (16 * oi) ∧
        opWords[2 * oi + 1]! = bytesToU64At opsBytes (16 * oi + 8)) ∧
      byteArr opsPtr opsBytes =
        (array (t := i64) opsPtr opWords ⋆
          byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
            (opsBytes.drop (16 * (opsBytes.length / 16)))) ∧
      (array (t := i64) opsPtr opWords ⋆
        byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
          (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R) m := by
  let npairs := opsBytes.length / 16
  have htake : opsBytes = opsBytes.take (16 * npairs) ++ opsBytes.drop (16 * npairs) :=
    (List.take_append_drop (16 * npairs) opsBytes).symm
  have htakeLen : (opsBytes.take (16 * npairs)).length = 8 * (2 * npairs) := by
    simp [npairs]; omega
  have hm_pre :
      (byteArr opsPtr (opsBytes.take (16 * npairs) ++ opsBytes.drop (16 * npairs)) ⋆ R) m :=
    htake ▸ hm
  rw [byteArr_append] at hm_pre
  have hpt : opsPtr + BitVec.ofNat 64 (opsBytes.take (16 * npairs)).length =
      opsPtr + BitVec.ofNat 64 (16 * npairs) := by
    rw [htakeLen, show 8 * (2 * npairs) = 16 * npairs by omega]
  rw [hpt] at hm_pre
  have hm1 : (byteArr opsPtr (opsBytes.take (16 * npairs)) ⋆
      (byteArr (opsPtr + BitVec.ofNat 64 (16 * npairs)) (opsBytes.drop (16 * npairs)) ⋆ R)) m :=
    sep_cast hm_pre (by ac_rfl)
  rcases sep_iff.mp hm1 with ⟨ml, mr, hu, hd, hl, hr⟩
  rw [byteArr_eq_bytes opsPtr _ (by rw [htakeLen]; omega)] at hl
  obtain ⟨opWords, hopLen, hopArr⟩ :=
    bytes_to_array64 (2 * npairs) htakeLen (by rw [← htakeLen]; omega) hl
  rw [array64_eq_array] at hopArr
  have hopBytes : bytes opsPtr (bytesOf (t := i64) opWords) ml := by
    rw [← array64_eq_bytes opsPtr opWords (by rw [hopLen]; omega), array64_eq_array]
    exact hopArr
  have hlenEq : (bytesOf (t := i64) opWords).length = (opsBytes.take (16 * npairs)).length := by
    rw [bytesOf_i64_length, hopLen, htakeLen]
  have heqBytes := bytes_ext_eq hlenEq (by rw [bytesOf_i64_length, hopLen]; omega) hopBytes hl
  have heqFlat : opWords.flatMap u64ToLeBytes = opsBytes.take (16 * npairs) := by
    rwa [← bytesOf_i64_flatMap_u64]
  have hopsEq : opsBytes = opWords.flatMap u64ToLeBytes ++ opsBytes.drop (16 * npairs) := by
    rw [heqFlat]; exact (List.take_append_drop _ _).symm
  have heqArr : byteArr opsPtr opsBytes =
      (array (t := i64) opsPtr opWords ⋆
        byteArr (opsPtr + BitVec.ofNat 64 (16 * npairs)) (opsBytes.drop (16 * npairs))) := by
    calc byteArr opsPtr opsBytes
        = byteArr opsPtr (opsBytes.take (16 * npairs) ++ opsBytes.drop (16 * npairs)) := by
          rw [← htake]
      _ = (byteArr opsPtr (opsBytes.take (16 * npairs)) ⋆
            byteArr (opsPtr + BitVec.ofNat 64 (16 * npairs)) (opsBytes.drop (16 * npairs))) := by
          rw [byteArr_append, hpt]
      _ = (array (t := i64) opsPtr opWords ⋆
            byteArr (opsPtr + BitVec.ofNat 64 (16 * npairs)) (opsBytes.drop (16 * npairs))) := by
          rw [byteArr_eq_bytes opsPtr _ (by rw [htakeLen]; omega), ← heqBytes,
            ← array64_eq_bytes opsPtr opWords (by rw [hopLen]; omega), array64_eq_array]
  refine ⟨opWords, hopLen, fun oi hoi => ?_, heqArr, ?_⟩
  · have h1 := flatMap_u64_bytesToU64At opWords (opsBytes.drop (16 * npairs))
      (j := 2 * oi) (by omega)
    have h2 := flatMap_u64_bytesToU64At opWords (opsBytes.drop (16 * npairs))
      (j := 2 * oi + 1) (by omega)
    rw [← hopsEq, show 8 * (2 * oi) = 16 * oi by omega] at h1
    rw [← hopsEq, show 8 * (2 * oi + 1) = 16 * oi + 8 by omega] at h2
    exact ⟨h1.symm, h2.symm⟩
  · rw [heqArr] at hm; exact hm

private theorem loadBytes_of_byteArr_sep {a : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : bs.length < 2 ^ 64)
    (hm : (byteArr a bs ⋆ R) m) : m.loadBytes a bs.length = some bs := by
  rw [byteArr_eq_At a bs (by omega)] at hm
  exact Mem.loadBytes_sep bs a bs.length R m hm rfl (by omega)

private def execPrefix (ops : List (BitVec 64 × BitVec 64)) :
    Nat → BitVec 64 × List Bool × List Bool
  | 0 => (0#64, List.replicate 256 false, List.replicate 256 false)
  | k + 1 =>
    let (acc, bs1, bs2) := execPrefix ops k
    if _h : k < ops.length then
      let (bs1', bs2', res) := bitsetExecStep bs1 bs2 ops[k].1 ops[k].2
      (acc * 1315423911#64 ^^^ (res + BitVec.ofNat 64 k * 17#64 + 1#64), bs1', bs2')
    else (acc, bs1, bs2)

private theorem bitsetExecStep_length (bs1 bs2 : List Bool) (code arg : BitVec 64)
    (h1 : bs1.length ≤ 256) (h2 : bs2.length ≤ 256) :
    (bitsetExecStep bs1 bs2 code arg).1.length ≤ 256 ∧
    (bitsetExecStep bs1 bs2 code arg).2.1.length ≤ 256 := by
  unfold bitsetExecStep
  by_cases c0 : code == 0#64
  · rw [ite_eq_left c0]; simp [bsSet_length, h1, h2]
  · rw [ite_eq_right c0]
    by_cases c1 : code == 1#64
    · rw [ite_eq_left c1]; simp [bsClr_length, h1, h2]
    · rw [ite_eq_right c1]
      by_cases c2 : code == 2#64
      · rw [ite_eq_left c2]; simp [h1, h2]
      · rw [ite_eq_right c2]
        by_cases c3 : code == 3#64
        · rw [ite_eq_left c3]; simp [h1, h2]
        · rw [ite_eq_right c3]
          by_cases c4 : code == 4#64
          · rw [ite_eq_left c4]; simp [h1, h2]
          · rw [ite_eq_right c4]
            by_cases c5 : code == 5#64
            · rw [ite_eq_left c5]; simp [bsSet_length, h1, h2]
            · rw [ite_eq_right c5]
              by_cases c6 : code == 6#64
              · rw [ite_eq_left c6]
                by_cases heq : bs1.length = bs2.length
                · have hu : (bsUnion bs1 bs2).length = bs1.length := bsUnion_length heq
                  simp [beq_iff_eq.mpr heq, hu, h1, h2]
                · simp [mt beq_iff_eq.mp heq, h1, h2]
              · rw [ite_eq_right c6]
                by_cases c7 : code == 7#64
                · rw [ite_eq_left c7]
                  by_cases heq : bs1.length = bs2.length
                  · have hi : (bsInter bs1 bs2).length = bs1.length := bsInter_length heq
                    simp [beq_iff_eq.mpr heq, hi, h1, h2]
                  · simp [mt beq_iff_eq.mp heq, h1, h2]
                · rw [ite_eq_right c7]
                  by_cases c8 : code == 8#64
                  · rw [ite_eq_left c8]; simp [List.length_replicate, h1, h2]
                  · rw [ite_eq_right c8]
                    have hmod : (arg &&& 255#64).toNat < 256 := by
                      rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
                        Nat.and_two_pow_sub_one_eq_mod]
                      exact Nat.mod_lt _ (by decide)
                    simp only [List.length_replicate]
                    omega

private theorem execPrefix_length (ops : List (BitVec 64 × BitVec 64)) (k : Nat) :
    (execPrefix ops k).2.1.length ≤ 256 ∧ (execPrefix ops k).2.2.length ≤ 256 := by
  induction k with
  | zero => simp only [execPrefix, List.length_replicate]; exact ⟨by decide, by decide⟩
  | succ k ih =>
    dsimp only [execPrefix]
    split
    · exact bitsetExecStep_length _ _ _ _ ih.1 ih.2
    · exact ih

private theorem execBitSetLoop_drop_eq (ops : List (BitVec 64 × BitVec 64)) :
    ∀ n k, n + k = ops.length →
      let st := execPrefix ops k
      execBitSetLoop (ops.drop k) k st.1 st.2.1 st.2.2 = execPrefix ops ops.length
  | 0, k, h => by
    have heq : k = ops.length := by omega
    subst heq
    simp [List.drop_length, execBitSetLoop]
  | n + 1, k, h => by
    have hk : k < ops.length := by omega
    rw [List.drop_eq_getElem_cons hk]
    simp only [execBitSetLoop]
    have hstep := execBitSetLoop_drop_eq ops n (k + 1) (by omega)
    simpa [execPrefix, hk] using hstep

private theorem numWords_le4_of_le256 {n : Nat} (h : n ≤ 256) : numWords n ≤ 4 := by
  simp [numWords]; omega

private theorem bitSet_at_word_tail_elim {pBs w1 : BitVec 64} {bs : List Bool}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length ≤ 256)
    (hm : (BitSet.At pBs w1 bs ⋆ region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
      (32 - 8 * numWords bs.length) ⋆ R) m) :
    (region pBs 24 ⋆ region w1 32 ⋆ R) m := by
  have hm' : (BitSet.At pBs w1 bs ⋆
      (region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
        (32 - 8 * numWords bs.length) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨_, ws, hmatch, hm0⟩ := bitSet_at_elim hm'
  have hnw : ws.length = numWords bs.length := hmatch.2.1
  have hnw4 := numWords_le4_of_le256 hlen
  let hdr : C0BitSet :=
    { words := w1, nbits := BitVec.ofNat 64 bs.length, nwords := BitVec.ofNat 64 ws.length }
  have hreg1 : ∀ f, bytes pBs hdr.toBytes f → region pBs 24 f :=
    fun _ hf => by simpa [hdr, C0BitSet.toBytes_length] using bytes_to_region hf
  have hreg2 : ∀ f, array (t := i64) w1 ws f → region w1 (8 * numWords bs.length) f := by
    intro f hf
    rw [← hnw]
    have hf64 : array64 w1 ws f := by rwa [array64_eq_array]
    exact array64_to_region_len rfl (by omega) hf64
  have hm1 : (region pBs 24 ⋆ region w1 (8 * numWords bs.length) ⋆
      region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
        (32 - 8 * numWords bs.length) ⋆ R) m := by
    have hA : (bytes pBs hdr.toBytes ⋆ (array (t := i64) w1 ws ⋆
        (region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
          (32 - 8 * numWords bs.length) ⋆ R))) m :=
      sep_cast hm0 (by ac_rfl)
    have hB1 : (bytes pBs hdr.toBytes ⋆ (region w1 (8 * numWords bs.length) ⋆
        (region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
          (32 - 8 * numWords bs.length) ⋆ R))) m :=
      sep_mono_r (fun _ h => sep_mono hreg2 h) hA
    have hB2 : (region pBs 24 ⋆ (region w1 (8 * numWords bs.length) ⋆
        (region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
          (32 - 8 * numWords bs.length) ⋆ R))) m :=
      sep_mono hreg1 hB1
    exact sep_cast hB2 (by ac_rfl)
  have hmerge : (region w1 (8 * numWords bs.length) ⋆
      region (w1 + BitVec.ofNat 64 (8 * numWords bs.length)) (32 - 8 * numWords bs.length)) =
      region w1 32 :=
    region_merge_eq (by omega) (by decide)
  have hm2 : (region pBs 24 ⋆
      ((region w1 (8 * numWords bs.length) ⋆
        region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
          (32 - 8 * numWords bs.length)) ⋆ R)) m := sep_cast hm1 (by ac_rfl)
  rw [hmerge] at hm2
  exact sep_cast hm2 (by ac_rfl)

private theorem region32_split_init {pBs w1 : BitVec 64} {nb : Nat} (hnb : nb ≤ 256)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region pBs 24 ⋆ region w1 32 ⋆ R) m) :
    ∃ hdr ws, hdr.length = C0BitSet.sizeof ∧ ws.length = numWords nb ∧
      (bytes pBs hdr ⋆ array (t := i64) w1 ws ⋆
        region (w1 + BitVec.ofNat 64 (8 * numWords nb)) (32 - 8 * numWords nb) ⋆ R) m := by
  have hnw4 := numWords_le4_of_le256 hnb
  have hsplit : region w1 32 = (region w1 (8 * numWords nb) ⋆
      region (w1 + BitVec.ofNat 64 (8 * numWords nb)) (32 - 8 * numWords nb)) :=
    region_split_eq (by omega) (by decide)
  have hm_w : (region pBs 24 ⋆ (region w1 32 ⋆ R)) m := sep_cast hm (by ac_rfl)
  rw [hsplit] at hm_w
  obtain ⟨f1, f2, hu1, hd1, ⟨hdr, hhdr, rfl⟩, hf2⟩ := sep_iff.mp hm_w
  obtain ⟨f2a, f2b, hu2, hd2, hf2a, hf2b⟩ := sep_iff.mp hf2
  obtain ⟨f2a1, f2a2, hu3, hd3, hwa, htail⟩ := sep_iff.mp hf2a
  obtain ⟨ws, hws, hws_arr⟩ := region_to_word8Array (numWords nb) (by omega) hwa
  rw [← array64_eq_word8Array, array64_eq_array] at hws_arr
  refine ⟨hdr, ws, hhdr, hws, ?_⟩
  exact sep_cast (sep_iff.mpr ⟨_, f2, hu1, hd1, rfl, sep_iff.mpr ⟨f2a, f2b, hu2, hd2,
    sep_iff.mpr ⟨f2a1, f2a2, hu3, hd3, hws_arr, htail⟩, hf2b⟩⟩) (by ac_rfl)

public section

private theorem c0_bitset_exec_step_wp (Γ : Env)
    (hInit : Γ.Has "c0_bitset_init" c0BitSetInitSpec)
    (hClear : Γ.Has "c0_bitset_clear" c0BitSetClearSpec)
    (hTest : Γ.Has "c0_bitset_test" c0BitSetTestSpec)
    (hSet : Γ.Has "c0_bitset_set" c0BitSetSetSpec)
    (hClr : Γ.Has "c0_bitset_clr" c0BitSetClrSpec)
    (hCount : Γ.Has "c0_bitset_count" c0BitSetCountSpec)
    (hNext : Γ.Has "c0_bitset_next_set" c0BitSetNextSetSpec)
    (hUnion : Γ.Has "c0_bitset_union" c0BitSetUnionSpec)
    (hInter : Γ.Has "c0_bitset_inter" c0BitSetInterSpec)
    (pBs1 w1 pBs2 w2 code arg : BitVec 64)
    (bs1 bs2 : List Bool) (hbs1 : bs1.length ≤ 256) (hbs2 : bs2.length ≤ 256)
    (R : Mem 64 → Prop) (m : Mem 64) {rs : List Ty} (Q : Post rs) (X : XPost) (J : Cont [i64])
    (hm : (BitSet.At pBs1 w1 bs1 ⋆
      region (w1 + BitVec.ofNat 64 (8 * numWords bs1.length)) (32 - 8 * numWords bs1.length) ⋆
      BitSet.At pBs2 w2 bs2 ⋆
      region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length)) (32 - 8 * numWords bs2.length) ⋆ R) m)
    (hQ : ∀ m',
      let st := bitsetExecStep bs1 bs2 code arg
      (BitSet.At pBs1 w1 st.1 ⋆
        region (w1 + BitVec.ofNat 64 (8 * numWords st.1.length)) (32 - 8 * numWords st.1.length) ⋆
        BitSet.At pBs2 w2 st.2.1 ⋆
        region (w2 + BitVec.ofNat 64 (8 * numWords st.2.1.length))
          (32 - 8 * numWords st.2.1.length) ⋆ R) m' →
      J (st.2.2, ()) m') :
    wp Γ Q X
      (.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm 0, ())⟩ fun p =>
        .jnz (Arg.var p.fst)
          (.call "c0_bitset_set" (as := [i64, i64]) (bs := [i64])
            (Arg.var pBs1, Arg.var arg, ()) fun r => .jump J (Arg.var r.fst, ()))
          (.group (fun _ =>
              Blocks.cons (fun (p : Tup Val [i64]) => .jump J (Arg.var p.fst, ())) Blocks.nil)
            fun Js =>
            .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm 1, ())⟩
              fun p =>
              .jnz (Arg.var p.fst)
                (.call "c0_bitset_clr" (as := [i64, i64]) (bs := [i64])
                  (Arg.var pBs1, Arg.var arg, ()) fun r => .jump Js.fst (Arg.var r.fst, ()))
                (.group (fun _ =>
                    Blocks.cons (fun (p : Tup Val [i64]) => .jump Js.fst (Arg.var p.fst, ()))
                      Blocks.nil) fun Js =>
                  .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm 2, ())⟩
                    fun p =>
                    .jnz (Arg.var p.fst)
                      (.call "c0_bitset_test" (as := [i64, i64]) (bs := [i64])
                        (Arg.var pBs1, Arg.var arg, ()) fun r => .jump Js.fst (Arg.var r.fst, ()))
                      (.group (fun _ =>
                          Blocks.cons (fun (p : Tup Val [i64]) =>
                            .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                        .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                            (Arg.var code, Arg.imm 3, ())⟩ fun p =>
                          .jnz (Arg.var p.fst)
                            (.call "c0_bitset_count" (as := [i64]) (bs := [i64])
                              (Arg.var pBs1, ()) fun r => .jump Js.fst (Arg.var r.fst, ()))
                            (.group (fun _ =>
                                Blocks.cons (fun (p : Tup Val [i64]) =>
                                  .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                              .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                  (Arg.var code, Arg.imm 4, ())⟩ fun p =>
                                .jnz (Arg.var p.fst)
                                  (.call "c0_bitset_next_set" (as := [i64, i64]) (bs := [i64])
                                    (Arg.var pBs1, Arg.var arg, ()) fun r =>
                                    .jump Js.fst (Arg.var r.fst, ()))
                                  (.group (fun _ =>
                                      Blocks.cons (fun (p : Tup Val [i64]) =>
                                        .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                                    .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                        (Arg.var code, Arg.imm 5, ())⟩ fun p =>
                                      .jnz (Arg.var p.fst)
                                        (.call "c0_bitset_set" (as := [i64, i64]) (bs := [i64])
                                          (Arg.var pBs2, Arg.var arg, ()) fun r =>
                                          .jump Js.fst (Arg.var r.fst, ()))
                                        (.group (fun _ =>
                                            Blocks.cons (fun (p : Tup Val [i64]) =>
                                              .jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
                                            fun Js =>
                                          .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                              (Arg.var code, Arg.imm 6, ())⟩ fun p =>
                                            .jnz (Arg.var p.fst)
                                              (.call "c0_bitset_union" (as := [i64, i64])
                                                (bs := [i64]) (Arg.var pBs1, Arg.var pBs2, ())
                                                fun r => .jump Js.fst (Arg.var r.fst, ()))
                                              (.group (fun _ =>
                                                  Blocks.cons (fun (p : Tup Val [i64]) =>
                                                    .jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
                                                  fun Js =>
                                                .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                                    (Arg.var code, Arg.imm 7, ())⟩ fun p =>
                                                  .jnz (Arg.var p.fst)
                                                    (.call "c0_bitset_inter" (as := [i64, i64])
                                                      (bs := [i64]) (Arg.var pBs1, Arg.var pBs2, ())
                                                      fun r => .jump Js.fst (Arg.var r.fst, ()))
                                                    (.group (fun _ =>
                                                        Blocks.cons (fun (p : Tup Val [i64]) =>
                                                          .jump Js.fst (Arg.var p.fst, ()))
                                                          Blocks.nil) fun Js =>
                                                      .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool
                                                          (by simp), (Arg.var code, Arg.imm 8, ())⟩
                                                          fun p =>
                                                        .jnz (Arg.var p.fst)
                                                          (.call "c0_bitset_clear" (as := [i64])
                                                            (bs := []) (Arg.var pBs1, ()) fun _ =>
                                                            .jump Js.fst (Arg.imm 1, ()))
                                                          (.let_ ⟨OpCode.and i64,
                                                              (Arg.var arg, Arg.imm 255, ())⟩
                                                              fun pnb =>
                                                            .call "c0_bitset_init"
                                                              (as := [i64, i64, i64]) (bs := [i64])
                                                              (Arg.var pBs1, Arg.var w1,
                                                                Arg.var pnb.fst, ()) fun r =>
                                                              .call "c0_bitset_init"
                                                                (as := [i64, i64, i64])
                                                                (bs := [i64]) (Arg.var pBs2,
                                                                  Arg.var w2, Arg.var pnb.fst, ())
                                                                fun _ => .jump Js.fst
                                                                  (Arg.var r.fst, ())))))))))))
      m := by
  let R1 := region (w1 + BitVec.ofNat 64 (8 * numWords bs1.length))
      (32 - 8 * numWords bs1.length) ⋆ BitSet.At pBs2 w2 bs2 ⋆
    region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length)) (32 - 8 * numWords bs2.length) ⋆ R
  let R12 := region (w1 + BitVec.ofNat 64 (8 * numWords bs1.length))
      (32 - 8 * numWords bs1.length) ⋆
    region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length)) (32 - 8 * numWords bs2.length) ⋆ R
  by_cases h0 : code = 0#64
  · subst h0
    simp only [bitsetExecStep, beq_self_eq_true, ↓reduceIte, bsSet_length] at hQ ⊢
    have hm1 : (BitSet.At pBs1 w1 bs1 ⋆ R1) m := by dsimp only [R1]; framecalc
    clear hm
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, c0BitSetSetSpec]
      refine ⟨w1, bs1, R1, hm1, fun m' hm' => ?_⟩
      clear hm1; rw [wp_jump]; exact hQ m' (by dsimp only [R1] at hm'; framecalc)
  · by_cases h1 : code = 1#64
    · subst h1
      simp only [bitsetExecStep, show (1#64 == 0#64) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bsClr_length] at hQ ⊢
      have hm1 : (BitSet.At pBs1 w1 bs1 ⋆ R1) m := by dsimp only [R1]; framecalc
      clear hm; sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hClr; dsimp only [vals, Arg.val, c0BitSetClrSpec]
        refine ⟨w1, bs1, R1, hm1, fun m' hm' => ?_⟩
        clear hm1; sym => fsteps; ftactic => dsimp only [R1] at hm'; framecalc
    · by_cases h2 : code = 2#64
      · subst h2
        simp only [bitsetExecStep, show (2#64 == 0#64) = false by decide,
          show (2#64 == 1#64) = false by decide, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte] at hQ ⊢
        have hm1 : (BitSet.At pBs1 w1 bs1 ⋆ R1) m := by dsimp only [R1]; framecalc
        clear hm; sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hTest; dsimp only [vals, Arg.val, c0BitSetTestSpec]
          refine ⟨w1, bs1, R1, hm1, fun m' hm' => ?_⟩
          clear hm1; sym => fsteps; ftactic => dsimp only [R1] at hm'; framecalc
      · by_cases h3 : code = 3#64
        · subst h3
          simp only [bitsetExecStep, show (3#64 == 0#64) = false by decide,
            show (3#64 == 1#64) = false by decide, show (3#64 == 2#64) = false by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
          have hm1 : (BitSet.At pBs1 w1 bs1 ⋆ R1) m := by dsimp only [R1]; framecalc
          clear hm; sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hCount; dsimp only [vals, Arg.val, c0BitSetCountSpec]
            refine ⟨w1, bs1, R1, hm1, fun m' hm' => ?_⟩
            clear hm1; sym => fsteps; ftactic => dsimp only [R1] at hm'; framecalc
        · by_cases h4 : code = 4#64
          · subst h4
            simp only [bitsetExecStep, show (4#64 == 0#64) = false by decide,
              show (4#64 == 1#64) = false by decide, show (4#64 == 2#64) = false by decide,
              show (4#64 == 3#64) = false by decide, beq_self_eq_true, Bool.false_eq_true,
              ↓reduceIte] at hQ ⊢
            have hm1 : (BitSet.At pBs1 w1 bs1 ⋆ R1) m := by dsimp only [R1]; framecalc
            clear hm; sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hNext; dsimp only [vals, Arg.val, c0BitSetNextSetSpec]
              refine ⟨w1, bs1, R1, hm1, fun m' hm' => ?_⟩
              clear hm1; sym => fsteps; ftactic => dsimp only [R1] at hm'; framecalc
          · by_cases h5 : code = 5#64
            · subst h5
              simp only [bitsetExecStep, show (5#64 == 0#64) = false by decide,
                show (5#64 == 1#64) = false by decide, show (5#64 == 2#64) = false by decide,
                show (5#64 == 3#64) = false by decide, show (5#64 == 4#64) = false by decide,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bsSet_length] at hQ ⊢
              let R2 := BitSet.At pBs1 w1 bs1 ⋆
                region (w1 + BitVec.ofNat 64 (8 * numWords bs1.length))
                  (32 - 8 * numWords bs1.length) ⋆
                region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length))
                  (32 - 8 * numWords bs2.length) ⋆ R
              have hm2 : (BitSet.At pBs2 w2 bs2 ⋆ R2) m := by dsimp only [R2]; framecalc
              clear hm
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, c0BitSetSetSpec]
                refine ⟨w2, bs2, R2, hm2, fun m' hm' => ?_⟩
                clear hm2; sym => fsteps; ftactic => dsimp only [R2] at hm'; framecalc
            · by_cases h6 : code = 6#64
              · subst h6
                simp only [bitsetExecStep, show (6#64 == 0#64) = false by decide,
                  show (6#64 == 1#64) = false by decide, show (6#64 == 2#64) = false by decide,
                  show (6#64 == 3#64) = false by decide, show (6#64 == 4#64) = false by decide,
                  show (6#64 == 5#64) = false by decide, beq_self_eq_true, Bool.false_eq_true,
                  ↓reduceIte] at hQ ⊢
                have hm12 : (BitSet.At pBs1 w1 bs1 ⋆ BitSet.At pBs2 w2 bs2 ⋆ R12) m := by
                  dsimp only [R12]; framecalc
                clear hm
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hUnion; dsimp only [vals, Arg.val, c0BitSetUnionSpec]
                  refine ⟨w1, w2, bs1, bs2, R12, hm12, fun m' hm' => ?_⟩
                  clear hm12; sym => fsteps; ftactic =>
                    try rw [wp_jump]
                    by_cases heql : bs1.length = bs2.length
                    · simp only [beq_iff_eq.mpr heql, ↓reduceIte, bsUnion_length heql] at hm' hQ ⊢
                      exact hQ m' (by dsimp only [R12] at hm'; framecalc)
                    · simp only [mt beq_iff_eq.mp heql, Bool.false_eq_true, ↓reduceIte] at hm' hQ ⊢
                      exact hQ m' (by dsimp only [R12] at hm'; framecalc)
              · by_cases h7 : code = 7#64
                · subst h7
                  simp only [bitsetExecStep, show (7#64 == 0#64) = false by decide,
                    show (7#64 == 1#64) = false by decide, show (7#64 == 2#64) = false by decide,
                    show (7#64 == 3#64) = false by decide, show (7#64 == 4#64) = false by decide,
                    show (7#64 == 5#64) = false by decide, show (7#64 == 6#64) = false by decide,
                    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
                  have hm12 : (BitSet.At pBs1 w1 bs1 ⋆ BitSet.At pBs2 w2 bs2 ⋆ R12) m := by
                    dsimp only [R12]; framecalc
                  clear hm
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hInter
                    dsimp only [vals, Arg.val, c0BitSetInterSpec]
                    refine ⟨w1, w2, bs1, bs2, R12, hm12, fun m' hm' => ?_⟩
                    clear hm12; sym => fsteps; ftactic =>
                      try rw [wp_jump]
                      by_cases heql : bs1.length = bs2.length
                      · simp only [beq_iff_eq.mpr heql, ↓reduceIte, bsInter_length heql] at hm' hQ ⊢
                        exact hQ m' (by dsimp only [R12] at hm'; framecalc)
                      · simp only [mt beq_iff_eq.mp heql, Bool.false_eq_true, ↓reduceIte]
                          at hm' hQ ⊢
                        exact hQ m' (by dsimp only [R12] at hm'; framecalc)
                · by_cases h8 : code = 8#64
                  · subst h8
                    simp only [bitsetExecStep, show (8#64 == 0#64) = false by decide,
                      show (8#64 == 1#64) = false by decide, show (8#64 == 2#64) = false by decide,
                      show (8#64 == 3#64) = false by decide, show (8#64 == 4#64) = false by decide,
                      show (8#64 == 5#64) = false by decide, show (8#64 == 6#64) = false by decide,
                      show (8#64 == 7#64) = false by decide, beq_self_eq_true,
                      Bool.false_eq_true, ↓reduceIte] at hQ ⊢
                    have hm_c : (BitSet.At pBs1 w1 bs1 ⋆ R1) m := by dsimp only [R1]; framecalc
                    clear hm
                    obtain ⟨h58_1, ws1, hm1, hm_sep⟩ := bitSet_at_elim hm_c
                    clear hm_c
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hClear
                      dsimp only [vals, Arg.val, c0BitSetClearSpec]
                      refine ⟨w1, bs1.length, ws1, R1, by omega, hm1.2.1, hm_sep, fun m' hm' => ?_⟩
                      clear hm_sep; sym => fsteps; ftactic =>
                        dsimp only [R1] at hm'; simp only [List.length_replicate]; framecalc
                  · simp only [bitsetExecStep, mt beq_iff_eq.mp h0, mt beq_iff_eq.mp h1,
                      mt beq_iff_eq.mp h2, mt beq_iff_eq.mp h3, mt beq_iff_eq.mp h4,
                      mt beq_iff_eq.mp h5, mt beq_iff_eq.mp h6, mt beq_iff_eq.mp h7,
                      mt beq_iff_eq.mp h8, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
                    let nb := (arg &&& 255#64).toNat
                    have hnb : nb < 256 := by
                      dsimp [nb]; change (arg.toNat &&& 255) < 256
                      rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
                      exact Nat.mod_lt _ (by decide)
                    have hm_a1 : (BitSet.At pBs1 w1 bs1 ⋆
                        region (w1 + BitVec.ofNat 64 (8 * numWords bs1.length))
                          (32 - 8 * numWords bs1.length) ⋆
                        (BitSet.At pBs2 w2 bs2 ⋆
                         region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length))
                           (32 - 8 * numWords bs2.length) ⋆ R)) m := by framecalc
                    clear hm
                    have hm_reg1 := bitSet_at_word_tail_elim hbs1 hm_a1; clear hm_a1
                    have hm_a2 : (BitSet.At pBs2 w2 bs2 ⋆
                        region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length))
                          (32 - 8 * numWords bs2.length) ⋆
                        (region pBs1 24 ⋆ region w1 32 ⋆ R)) m := by framecalc
                    clear hm_reg1
                    have hm_reg2 := bitSet_at_word_tail_elim hbs2 hm_a2; clear hm_a2
                    have hm_sp1 : (region pBs1 24 ⋆ region w1 32 ⋆
                        (region pBs2 24 ⋆ region w2 32 ⋆ R)) m := by framecalc
                    clear hm_reg2
                    obtain ⟨hdr1, ws1, hhdr1, hws1, hm_i1⟩ :=
                      region32_split_init (nb := nb) (by omega) hm_sp1
                    clear hm_sp1
                    let Ri1 := region (w1 + BitVec.ofNat 64 (8 * numWords nb))
                        (32 - 8 * numWords nb) ⋆ region pBs2 24 ⋆ region w2 32 ⋆ R
                    have hm_i1' : (bytes pBs1 hdr1 ⋆ array (t := i64) w1 ws1 ⋆ Ri1) m := by
                      dsimp only [Ri1]; framecalc
                    clear hm_i1
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hInit
                      dsimp only [vals, Arg.val, c0BitSetInitSpec]
                      refine ⟨Nat.lt_trans hnb (by decide), hdr1, ws1, Ri1, hhdr1,
                        hws1, hm_i1', fun m1 hm1 => ?_⟩
                      clear hm_i1'
                      have hm_i2a : (region pBs2 24 ⋆ region w2 32 ⋆
                          (BitSet.At pBs1 w1 (List.replicate nb false) ⋆
                           region (w1 + BitVec.ofNat 64 (8 * numWords nb))
                             (32 - 8 * numWords nb) ⋆ R)) m1 := by
                        dsimp only [Ri1] at hm1; framecalc
                      clear hm1
                      obtain ⟨hdr2, ws2, hhdr2, hws2, hm_i2⟩ :=
                        region32_split_init (nb := nb) (by omega) hm_i2a
                      clear hm_i2a
                      let Ri2 := region (w2 + BitVec.ofNat 64 (8 * numWords nb))
                          (32 - 8 * numWords nb) ⋆
                        BitSet.At pBs1 w1 (List.replicate nb false) ⋆
                        region (w1 + BitVec.ofNat 64 (8 * numWords nb))
                          (32 - 8 * numWords nb) ⋆ R
                      have hm_i2' : (bytes pBs2 hdr2 ⋆ array (t := i64) w2 ws2 ⋆ Ri2) m1 := by
                        dsimp only [Ri2]; framecalc
                      clear hm_i2
                      apply wp_call_of_spec; apply hInit
                      dsimp only [vals, Arg.val, c0BitSetInitSpec]
                      refine ⟨Nat.lt_trans hnb (by decide), hdr2, ws2, Ri2, hhdr2,
                        hws2, hm_i2', fun m2 hm2 => ?_⟩
                      clear hm_i2'
                      sym => fsteps; ftactic =>
                        dsimp only [Ri2] at hm2; simp only [List.length_replicate]; framecalc

/-- WP proof for `c0_bitset_exec`. -/
theorem c0_bitset_exec_wp (Γ : Env)
    (hInit : Γ.Has "c0_bitset_init" c0BitSetInitSpec)
    (hClear : Γ.Has "c0_bitset_clear" c0BitSetClearSpec)
    (hTest : Γ.Has "c0_bitset_test" c0BitSetTestSpec)
    (hSet : Γ.Has "c0_bitset_set" c0BitSetSetSpec)
    (hClr : Γ.Has "c0_bitset_clr" c0BitSetClrSpec)
    (hCount : Γ.Has "c0_bitset_count" c0BitSetCountSpec)
    (hNext : Γ.Has "c0_bitset_next_set" c0BitSetNextSetSpec)
    (hUnion : Γ.Has "c0_bitset_union" c0BitSetUnionSpec)
    (hInter : Γ.Has "c0_bitset_inter" c0BitSetInterSpec) :
    ∀ (xs : Tup Val c0_bitset_exec.as) (m : Mem 64)
      (Q : Post c0_bitset_exec.rs) (X : XPost),
    c0BitSetExecSpec xs m Q X → Func.wp Γ c0_bitset_exec.body xs m Q X := by
  dsimp only [c0_bitset_exec]
  rintro ⟨opsPtr, opsLen, workPtr, workLen, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0BitSetExecSpec] at hSpec
  rcases hSpec with ⟨h128, hworkLt, opsBytes, workRem, R, hopsLen, hopsLt, hrem, hm, hQ⟩
  have hm_top : (byteArr opsPtr opsBytes ⋆
      (region workPtr 16 ⋆ region (workPtr + 16#64) workRem ⋆ R)) m := by framecalc
  obtain ⟨opWords, hopLen, hopGet, heqOps, hm_ops⟩ :=
    opsBytes_as_array64 opsPtr opsBytes hopsLt hm_top
  let ops := decodeOpPairs opsBytes
  have hopsLen_eq : ops.length = opsBytes.length / 16 := decodeOpPairs_length opsBytes
  have hm_out16 : (region workPtr 16 ⋆ (region (workPtr + 16#64) workRem ⋆
      array (t := i64) opsPtr opWords ⋆
      byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
        (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m := by
    framecalc
  clear hm hm_top hm_ops
  obtain ⟨f_out, f_r, hu_o, hd_o, hf_o, hf_r⟩ := sep_iff.mp hm_out16
  clear hm_out16
  obtain ⟨outInit, houtInitLen, houtInitArr⟩ := region_to_word8Array 2 (by decide) hf_o
  rw [← array64_eq_word8Array, array64_eq_array] at houtInitArr
  rcases outInit with _ | ⟨ow0, _ | ⟨ow1, _ | _⟩⟩ <;> try (simp at houtInitLen; done)
  have hm_arrOut : (array (t := i64) workPtr [ow0, ow1] ⋆ region (workPtr + 16#64) workRem ⋆
      array (t := i64) opsPtr opWords ⋆
      byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
        (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R) m := by
    have hm_tmp := sep_iff.mpr ⟨_, f_r, hu_o, hd_o, houtInitArr, hf_r⟩
    framecalc
  have hrem_sp : region (workPtr + 16#64) workRem =
      (region (workPtr + 16#64) 24 ⋆
       region (workPtr + 40#64) 24 ⋆
       region (workPtr + 64#64) 32 ⋆
       region (workPtr + 96#64) 32 ⋆
       region (workPtr + 128#64) (workLen.toNat - 128)) := by
    have ha40 : workPtr + 16#64 + BitVec.ofNat 64 24 = workPtr + 40#64 := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_ofNat_assoc]
    have ha64 : workPtr + 40#64 + BitVec.ofNat 64 24 = workPtr + 64#64 := by
      rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ptr_add_ofNat_assoc]
    have ha96 : workPtr + 64#64 + BitVec.ofNat 64 32 = workPtr + 96#64 := by
      rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ptr_add_ofNat_assoc]
    have ha128 : workPtr + 96#64 + BitVec.ofNat 64 32 = workPtr + 128#64 := by
      rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ptr_add_ofNat_assoc]
    have hs1 := region_split_eq (a := workPtr + 16#64) (n1 := 24) (n2 := workRem - 24)
      (n := workRem) (by omega) (by omega)
    have hs2 := region_split_eq (a := workPtr + 40#64) (n1 := 24) (n2 := workRem - 48)
      (n := workRem - 24) (by omega) (by omega)
    have hs3 := region_split_eq (a := workPtr + 64#64) (n1 := 32) (n2 := workRem - 80)
      (n := workRem - 48) (by omega) (by omega)
    have hs4 := region_split_eq (a := workPtr + 96#64) (n1 := 32) (n2 := workLen.toNat - 128)
      (n := workRem - 80) (by omega) (by omega)
    rw [hs1, ha40, hs2, ha64, hs3, ha96, hs4, ha128]
    simp only [sep_assoc]
  rw [hrem_sp] at hm_arrOut
  have hm_init1 : (region (workPtr + 16#64) 24 ⋆ region (workPtr + 64#64) 32 ⋆
      (array (t := i64) workPtr [ow0, ow1] ⋆ region (workPtr + 40#64) 24 ⋆
       region (workPtr + 96#64) 32 ⋆ region (workPtr + 128#64) (workLen.toNat - 128) ⋆
       array (t := i64) opsPtr opWords ⋆
       byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
         (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m := by
    framecalc
  clear hm_arrOut
  obtain ⟨hdr1, ws1, hhdr1, hws1, hm_bs1⟩ := region32_split_init (nb := 256) (by decide) hm_init1
  clear hm_init1
  let Rinit1 := region (workPtr + 64#64 + BitVec.ofNat 64 (8 * numWords 256))
      (32 - 8 * numWords 256) ⋆
    array (t := i64) workPtr [ow0, ow1] ⋆ region (workPtr + 40#64) 24 ⋆
    region (workPtr + 96#64) 32 ⋆ region (workPtr + 128#64) (workLen.toNat - 128) ⋆
    array (t := i64) opsPtr opWords ⋆
    byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
      (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R
  have hm_bs1' : (bytes (workPtr + 16#64) hdr1 ⋆
      array (t := i64) (workPtr + 64#64) ws1 ⋆ Rinit1) m := by
    dsimp only [Rinit1]; framecalc
  clear hm_bs1
  unfold Func.wp c0_bitset_exec_body
  sym =>
    fsteps_nogrp
    · tactic =>
        apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val, c0BitSetInitSpec]
        refine ⟨by decide, hdr1, ws1, Rinit1, hhdr1, hws1, hm_bs1', fun m1 hm1 => ?_⟩
        clear hm_bs1'
        have hm_init2 : (region (workPtr + 40#64) 24 ⋆ region (workPtr + 96#64) 32 ⋆
            (array (t := i64) workPtr [ow0, ow1] ⋆ BitSet.At (workPtr + 16#64) (workPtr + 64#64)
              (List.replicate 256 false) ⋆
             region (workPtr + 128#64) (workLen.toNat - 128) ⋆
             array (t := i64) opsPtr opWords ⋆
             byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
               (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m1 := by
          dsimp only [Rinit1] at hm1
          simp only [numWords, show 32 - 8 * ((256 + 63) / 64) = 0 by decide, region_zero] at hm1
          framecalc
        clear hm1
        obtain ⟨hdr2, ws2, hhdr2, hws2, hm_bs2⟩ :=
          region32_split_init (nb := 256) (by decide) hm_init2
        clear hm_init2
        let Rinit2 := region (workPtr + 96#64 + BitVec.ofNat 64 (8 * numWords 256))
            (32 - 8 * numWords 256) ⋆
          array (t := i64) workPtr [ow0, ow1] ⋆ BitSet.At (workPtr + 16#64) (workPtr + 64#64)
            (List.replicate 256 false) ⋆
          region (workPtr + 128#64) (workLen.toNat - 128) ⋆
          array (t := i64) opsPtr opWords ⋆
          byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
            (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R
        have hm_bs2' : (bytes (workPtr + 40#64) hdr2 ⋆
            array (t := i64) (workPtr + 96#64) ws2 ⋆ Rinit2) m1 := by
          dsimp only [Rinit2]; framecalc
        clear hm_bs2
        apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val, c0BitSetInitSpec]
        refine ⟨by decide, hdr2, ws2, Rinit2, hhdr2, hws2, hm_bs2', fun m2 hm2 => ?_⟩
        clear hm_bs2'
        have hnops_bv : (opsLen >>> 4).toNat = ops.length := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hopsLen, hopsLen_eq]
        let tailR : Mem 64 → Prop :=
          array (t := i64) workPtr [ow0, ow1] ⋆
          region (workPtr + 128#64) (workLen.toNat - 128) ⋆
          array (t := i64) opsPtr opWords ⋆
          byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
            (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R
        refine wp_while_record
          (ts := [i64, i64]) (α := Nat)
          (fun oi => ((execPrefix ops oi).1, BitVec.ofNat 64 oi, ()))
          (fun oi => ops.length - oi)
          (fun oi => oi ≤ ops.length)
          (fun oi =>
            let st := execPrefix ops oi
            BitSet.At (workPtr + 16#64) (workPtr + 64#64) st.2.1 ⋆
            region (workPtr + 64#64 + BitVec.ofNat 64 (8 * numWords st.2.1.length))
              (32 - 8 * numWords st.2.1.length) ⋆
            BitSet.At (workPtr + 40#64) (workPtr + 96#64) st.2.2 ⋆
            region (workPtr + 96#64 + BitVec.ofNat 64 (8 * numWords st.2.2.length))
              (32 - 8 * numWords st.2.2.length) ⋆ tailR)
          emp
          ?_ ?_
        · intro J hJ
          sym =>
            fsteps_nogrp
            ftactic =>
              apply hJ (st := 0)
              · exact Nat.zero_le _
              · have hm_start : (BitSet.At (workPtr + 16#64) (workPtr + 64#64)
                    (List.replicate 256 false) ⋆
                    BitSet.At (workPtr + 40#64) (workPtr + 96#64) (List.replicate 256 false) ⋆
                    tailR) m2 := by
                  rw [show BitVec.toNat (256 : BitVec 64) = 256 from rfl] at hm2
                  dsimp only [Rinit2] at hm2
                  simp only [numWords, show 32 - 8 * ((256 + 63) / 64) = 0 by decide,
                    region_zero] at hm2
                  dsimp only [tailR] at hm2 ⊢; framecalc
                clear hm2
                have hst0 : execPrefix ops 0 =
                    (0#64, List.replicate 256 false, List.replicate 256 false) := rfl
                dsimp only; rw [hst0, List.length_replicate, sep_emp]
                simp only [numWords, show 32 - 8 * ((256 + 63) / 64) = 0 by decide, region_zero]
                dsimp only [tailR] at hm_start ⊢; framecalc
        · intro J oi ml hoi hml ih
          by_cases hdone : ops.length ≤ oi
          · have heq : oi = ops.length := by omega
            subst heq
            have hloop_eq : execBitSetLoop ops 0 0#64 (List.replicate 256 false)
                (List.replicate 256 false) = execPrefix ops ops.length := by
              have h := execBitSetLoop_drop_eq ops ops.length 0 (by omega)
              have h0 : execPrefix ops 0 =
                  (0#64, List.replicate 256 false, List.replicate 256 false) := rfl
              simpa only [List.drop_zero, h0] using h
            let stFinal := execPrefix ops ops.length
            let Rcnt := region (workPtr + 64#64 + BitVec.ofNat 64 (8 * numWords stFinal.2.1.length))
                (32 - 8 * numWords stFinal.2.1.length) ⋆
              BitSet.At (workPtr + 40#64) (workPtr + 96#64) stFinal.2.2 ⋆
              region (workPtr + 96#64 + BitVec.ofNat 64 (8 * numWords stFinal.2.2.length))
                (32 - 8 * numWords stFinal.2.2.length) ⋆ tailR
            dsimp only [tailR] at hml
            rw [sep_emp] at hml
            have hml' : (BitSet.At (workPtr + 16#64) (workPtr + 64#64) stFinal.2.1 ⋆ Rcnt) ml := by
              dsimp only [stFinal, Rcnt, tailR]; framecalc
            clear hml
            sym =>
              fsteps_nogrp
              · tactic =>
                  rename_i hc
                  change ops.length % 2 ^ 64 < (opsLen >>> 4).toNat at hc
                  rw [hnops_bv, Nat.mod_eq_of_lt (by omega)] at hc
                  omega
              · ftactic =>
                  apply wp_call_of_spec; apply hCount; dsimp only [vals, Arg.val, c0BitSetCountSpec]
                  refine ⟨workPtr + 64#64, stFinal.2.1, Rcnt, hml', fun m3 hm3 => ?_⟩
                  clear hml'
                  have hst_len := execPrefix_length ops ops.length
                  have hm3' : (array (t := i64) workPtr [ow0, ow1] ⋆
                      (BitSet.At (workPtr + 16#64) (workPtr + 64#64) stFinal.2.1 ⋆
                       region (workPtr + 64#64 + BitVec.ofNat 64 (8 * numWords stFinal.2.1.length))
                         (32 - 8 * numWords stFinal.2.1.length) ⋆
                       BitSet.At (workPtr + 40#64) (workPtr + 96#64) stFinal.2.2 ⋆
                       region (workPtr + 96#64 + BitVec.ofNat 64 (8 * numWords stFinal.2.2.length))
                         (32 - 8 * numWords stFinal.2.2.length) ⋆
                       region (workPtr + 128#64) (workLen.toNat - 128) ⋆
                       array (t := i64) opsPtr opWords ⋆
                       byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
                         (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R)) m3 := by
                    dsimp only [Rcnt, tailR] at hm3; framecalc
                  clear hm3
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i ms hm_stored
                      let Rbase := region (workPtr + 128#64) (workLen.toNat - 128) ⋆
                        array (t := i64) opsPtr opWords ⋆
                        byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
                          (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆ R
                      have hm_a1 : (BitSet.At (workPtr + 16#64) (workPtr + 64#64) stFinal.2.1 ⋆
                          region (workPtr + 64#64 +
                              BitVec.ofNat 64 (8 * numWords stFinal.2.1.length))
                            (32 - 8 * numWords stFinal.2.1.length) ⋆
                          (array (t := i64) workPtr
                             [stFinal.1, BitVec.ofNat 64 (bsCount stFinal.2.1)] ⋆
                           BitSet.At (workPtr + 40#64) (workPtr + 96#64) stFinal.2.2 ⋆
                           region (workPtr + 96#64 +
                               BitVec.ofNat 64 (8 * numWords stFinal.2.2.length))
                             (32 - 8 * numWords stFinal.2.2.length) ⋆ Rbase)) ms := by
                        clear hm3'; dsimp only [Rbase]; framecalc
                      clear hm_stored
                      have hm_regA := bitSet_at_word_tail_elim hst_len.1 hm_a1; clear hm_a1
                      have hm_b1 : (BitSet.At (workPtr + 40#64) (workPtr + 96#64) stFinal.2.2 ⋆
                          region (workPtr + 96#64 +
                              BitVec.ofNat 64 (8 * numWords stFinal.2.2.length))
                            (32 - 8 * numWords stFinal.2.2.length) ⋆
                          (region (workPtr + 16#64) 24 ⋆ region (workPtr + 64#64) 32 ⋆
                           array (t := i64) workPtr
                             [stFinal.1, BitVec.ofNat 64 (bsCount stFinal.2.1)] ⋆ Rbase)) ms := by
                        dsimp only [Rbase] at hm_regA ⊢; framecalc
                      clear hm_regA
                      have hm_regB := bitSet_at_word_tail_elim hst_len.2 hm_b1; clear hm_b1
                      have hm_glued : (byteArr opsPtr opsBytes ⋆
                          byteArr workPtr (u64ToLeBytes stFinal.1 ++
                            u64ToLeBytes (BitVec.ofNat 64 (bsCount stFinal.2.1))) ⋆
                          region (workPtr + 16#64) workRem ⋆ R) ms := by
                        rw [← array64_two_eq_byteArr, hrem_sp, heqOps]
                        dsimp only [Rbase] at hm_regB; framecalc
                      clear hm_regB
                      dsimp only [ops] at hloop_eq
                      dsimp only [execBitSetModel, ops, stFinal] at hQ hm_glued ⊢
                      rw [hloop_eq] at hQ
                      exact hQ _ hm_glued
          · have hoi_lt : oi < ops.length := by omega
            have hinv_len := execPrefix_length ops oi
            have hoi_16 : (BitVec.ofNat 64 oi <<< 1) = BitVec.ofNat 64 (2 * oi) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              omega
            have hbase0 : (BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8 = 2 * oi := by
              rw [hoi_16]; exact u64_ofNat_mul8_div8 (by omega)
            have hbase1 : ((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8 = 2 * oi + 1 := by
              rw [hoi_16, show BitVec.ofNat 64 (2 * oi) + 1#64 = BitVec.ofNat 64 (2 * oi + 1) from
                by apply BitVec.eq_of_toNat_eq
                   simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                     Nat.mod_eq_of_lt (by omega : 2 * oi < 2 ^ 64),
                     Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
                     Nat.mod_eq_of_lt (by omega : 2 * oi + 1 < 2 ^ 64)]]
              exact u64_ofNat_mul8_div8 (by omega)
            let Rstep := region (workPtr + 128#64) (workLen.toNat - 128) ⋆
              byteArr (opsPtr + BitVec.ofNat 64 (16 * (opsBytes.length / 16)))
                (opsBytes.drop (16 * (opsBytes.length / 16))) ⋆
              array (t := i64) workPtr [ow0, ow1] ⋆ R
            have hm_step : (array (t := i64) opsPtr opWords ⋆
                BitSet.At (workPtr + 16#64) (workPtr + 64#64) (execPrefix ops oi).2.1 ⋆
                region (workPtr + 64#64 +
                    BitVec.ofNat 64 (8 * numWords (execPrefix ops oi).2.1.length))
                  (32 - 8 * numWords (execPrefix ops oi).2.1.length) ⋆
                BitSet.At (workPtr + 40#64) (workPtr + 96#64) (execPrefix ops oi).2.2 ⋆
                region (workPtr + 96#64 +
                    BitVec.ofNat 64 (8 * numWords (execPrefix ops oi).2.2.length))
                  (32 - 8 * numWords (execPrefix ops oi).2.2.length) ⋆ Rstep) ml := by
              dsimp only [Rstep, tailR] at hml ⊢; rw [sep_emp] at hml; framecalc
            clear hml
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rw [wp]
                  intro Js hJs
                  apply @c0_bitset_exec_step_wp Γ hInit hClear hTest hSet hClr hCount hNext hUnion
                    hInter (workPtr + 16#64) (workPtr + 64#64) (workPtr + 40#64) (workPtr + 96#64)
                    opWords[(BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8]
                    opWords[((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8]
                    (execPrefix ops oi).2.1 (execPrefix ops oi).2.2 hinv_len.1 hinv_len.2
                    (array (t := i64) opsPtr opWords ⋆ Rstep) ml [i64] Q X Js.fst (by framecalc)
                  clear hm_step; dsimp only; intro m' hm'
                  apply hJs.1 ((bitsetExecStep _ _ _ _).2.2, ()) m'; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [list_getElem_eq_getElem! opWords _ hbase0,
                        list_getElem_eq_getElem! opWords _ hbase1] at hm' ⊢
                      have hop_p := hopGet oi (by rw [← hopsLen_eq]; exact hoi_lt)
                      have hops_oi : ops[oi] = (bytesToU64At opsBytes (16 * oi),
                          bytesToU64At opsBytes (16 * oi + 8)) := by simp [ops, decodeOpPairs]
                      have h1 : ops[oi].1 = bytesToU64At opsBytes (16 * oi) :=
                        congrArg Prod.fst hops_oi
                      have h2 : ops[oi].2 = bytesToU64At opsBytes (16 * oi + 8) :=
                        congrArg Prod.snd hops_oi
                      rw [hop_p.1, hop_p.2, ← h1, ← h2] at hm' ⊢
                      have hoi1 :
                          (BitVec.ofNat 64 oi + 1 : BitVec 64) = BitVec.ofNat 64 (oi + 1) := by
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                          show (1 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega : oi < 2 ^ 64),
                          Nat.mod_eq_of_lt (by omega : oi + 1 < 2 ^ 64)]
                      have hpf : (execPrefix ops (oi + 1)).1 =
                          (execPrefix ops oi).1 * 1315423911 ^^^
                            ((bitsetExecStep (execPrefix ops oi).2.1 (execPrefix ops oi).2.2
                              ops[oi].1 ops[oi].2).2.2 + BitVec.ofNat 64 oi * 17 + 1) := by
                        simp only [execPrefix, hoi_lt, ↓reduceDIte]; rfl
                      rw [hoi1, ← hpf]
                      refine ih (oi + 1) m' (by omega) (by omega) ?_
                      rw [sep_emp]; dsimp only [Rstep, tailR, execPrefix] at hm' ⊢
                      simp only [hoi_lt, ↓reduceDIte]; framecalc
              · tactic =>
                  rename_i hc; change ¬ oi % 2 ^ 64 < (opsLen >>> 4).toNat at hc
                  rw [hnops_bv, Nat.mod_eq_of_lt (by omega)] at hc; exact absurd hoi_lt hc

/-- WP proof for `c0_bitset_fi6`. -/
theorem c0_bitset_fi6_wp (Γ : Env) (hExec : Γ.Has "c0_bitset_exec" c0BitSetExecSpec) :
    ∀ (xs : Tup Val c0_bitset_fi6.as) (m : Mem 64)
      (Q : Post c0_bitset_fi6.rs) (X : XPost),
    c0BitSetFi6Spec xs m Q X → Func.wp Γ c0_bitset_fi6.body xs m Q X := by
  dsimp only [c0_bitset_fi6]
  rintro ⟨p1, l1, p2, l2, po, outlen, ⟨⟩⟩ m Q X hSpec
  dsimp only [c0BitSetFi6Spec] at hSpec
  rcases hSpec with ⟨h128, hl2, h16, houtLt, opsBytes, workRem, outTail, R,
    hl1, hopsLt, hwRem, hoTail, hm, hQ⟩
  unfold Func.wp c0_bitset_fi6_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hExec; dsimp only [vals, Arg.val, c0BitSetExecSpec]
      have hm_exec : (byteArr p1 opsBytes ⋆ region p2 16 ⋆ region (p2 + 16#64) workRem ⋆
          (region po 16 ⋆ region (po + 16#64) outTail ⋆ R)) m := by framecalc
      clear hm
      refine ⟨h128, hl2, opsBytes, workRem, region po 16 ⋆ region (po + 16#64) outTail ⋆ R,
        hl1, hopsLt, hwRem, hm_exec, fun m1 hm1 => ?_⟩
      let res := execBitSetModel opsBytes
      have hm1' : (region po 16 ⋆ (array (t := i64) p2 [res.1, res.2] ⋆
          byteArr p1 opsBytes ⋆ region (p2 + 16#64) workRem ⋆
          region (po + 16#64) outTail ⋆ R)) m1 := by
        rw [← array64_two_eq_byteArr] at hm1; clear hm_exec; framecalc
      obtain ⟨f_out, f_r, hu_o, hd_o, hf_o, hf_r⟩ := sep_iff.mp hm1'; clear hm1 hm1'
      obtain ⟨outInit, houtInitLen, houtInitArr⟩ := region_to_word8Array 2 (by decide) hf_o
      rw [← array64_eq_word8Array, array64_eq_array] at houtInitArr
      rcases outInit with _ | ⟨ow0, _ | ⟨ow1, _ | _⟩⟩ <;> try (simp at houtInitLen; done)
      have hm_go : (array (t := i64) p2 [res.1, res.2] ⋆ array (t := i64) po [ow0, ow1] ⋆
          byteArr p1 opsBytes ⋆ region (p2 + 16#64) workRem ⋆
          region (po + 16#64) outTail ⋆ R) m1 := by
        have hm_tmp := sep_iff.mpr ⟨_, f_r, hu_o, hd_o, houtInitArr, hf_r⟩; framecalc
      sym =>
        fsteps
        all_goals ftactic =>
          first | (exfalso; omega) |
          (rename_i m' hm_fin
           have hm_out : (byteArr p1 opsBytes ⋆
               byteArr p2 (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
               region (p2 + 16#64) workRem ⋆
               byteArr po (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
               region (po + 16#64) outTail ⋆ R) m' := by
             have hm_f : (array (t := i64) p2 [res.1, res.2] ⋆ array (t := i64) po [res.1, res.2] ⋆
                 byteArr p1 opsBytes ⋆ region (p2 + 16#64) workRem ⋆
                 region (po + 16#64) outTail ⋆ R) m' := by framecalc
             rw [array64_two_eq_byteArr p2 res.1 res.2,
               array64_two_eq_byteArr po res.1 res.2] at hm_f
             clear hm_fin; framecalc
           dsimp only [res, execBitSetModel] at hQ hm_out ⊢; exact hm_out)

/-- Segment certificate for `c0BitSet_fns` (`12` functions). -/
theorem c0BitSetSegCert : SegCert [] c0BitSet_fns Spec.BitSet.specs := by
  intro Γ _ hSat
  simp only [TableImpl, c0BitSet_fns, Spec.BitSet.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_swar_popcnt64_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_clear_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_init_wp Γ (has_c0_bitset_clear hSat)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_test_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_set_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_clr_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_count_wp Γ (has_c0_swar_popcnt64 hSat)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_next_set_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_union_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_inter_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_exec_wp Γ
      (has_c0_bitset_init hSat) (has_c0_bitset_clear hSat) (has_c0_bitset_test hSat)
      (has_c0_bitset_set hSat) (has_c0_bitset_clr hSat) (has_c0_bitset_count hSat)
      (has_c0_bitset_next_set hSat) (has_c0_bitset_union hSat) (has_c0_bitset_inter hSat)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_fi6_wp Γ (has_c0_bitset_exec hSat)⟩

/-- Canonical `ModuleOk` for `c0BitSetMod`. -/
theorem c0BitSetMod_moduleOk : ModuleOk (Env.ofTable Spec.BitSet.specs) c0BitSetMod := by
  have hWf : AllFns Fn.Wf c0BitSetMod.fns := by
    repeat first
      | refine ⟨c0BitSetMod_fns_wf _ (by simp [c0BitSetMod, c0BitSet_fns]), ?_⟩
      | exact trivial
  exact ModuleOk.ofCanonical c0BitSetMod_checkAcyclic hWf rfl
    (fun Γ hSat => c0BitSetSegCert Γ (fun _ h => nomatch h) hSat)

/-- Verified `QbeUnit` for `C0BitSet`. -/
@[expose] def c0BitSetUnit : Native.QbeUnit where
  mod := c0BitSetMod
  env := Env.ofTable Spec.BitSet.specs
  modOk := c0BitSetMod_moduleOk

/-- Canonical native ABI for `c0_bitset_exec` (`1` read-only ops input, `128` B scratch). -/
@[expose] def c0BitSetExecAbi : Native.NativeAbi :=
  Native.NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[128] #[(0, 16)]

/-- Decidable native domain guard for `c0_bitset_exec`. -/
@[expose] def c0BitSetExecDom : Native.NativeDom :=
  fun ins => decide (ins.size = 1) &&
    Native.nativeArenaDom c0BitSetExecAbi Native.maxNativeArenaBytes ins

/-- Native postcondition for `c0_bitset_exec`. -/
@[expose] def c0BitSetExecPost : Native.NativePost :=
  fun ins obs =>
    let res := execBitSetModel (ins.getD 0 [])
    obs.rc = res.1 ∧ obs.outs = #[u64ToLeBytes res.1 ++ u64ToLeBytes res.2]

/-- Verified `NativeProc` for `c0_bitset_exec`. -/
@[expose] def c0BitSetExecProc : Native.NativeProc where
  unit := c0BitSetUnit
  fn := "c0_bitset_exec"
  abi := c0BitSetExecAbi
  dom := c0BitSetExecDom
  post := c0BitSetExecPost
  spec := by
    refine ⟨c0_bitset_exec.body, ?_, rfl, ?_, ?_⟩
    · simp only [c0BitSetUnit, c0BitSetMod, c0BitSet_fns, List.mem_cons]
      repeat (first | exact Or.inl rfl | apply Or.inr)
    · intro ins hdom; simp only [c0BitSetExecDom, Bool.and_eq_true] at hdom; exact hdom.2
    · intro ins hdom inBufs scrBufs hin hscr hnwIn hnwScr m hm
      simp only [c0BitSetExecDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
      rcases hin with ⟨hinLen, hinGet⟩; rcases hscr with ⟨hscrLen, hscrGet⟩
      have hlen1 : inBufs.length = 1 := hinLen.trans hdom.1
      have hlenS : scrBufs.length = 1 := by
        simpa [c0BitSetExecAbi, Native.NativeAbi.ofArgs] using hscrLen
      rcases inBufs with _ | ⟨⟨pOps, bOps⟩, _ | _⟩ <;> simp at hlen1
      rcases scrBufs with _ | ⟨⟨pWork, bWork⟩, _ | _⟩ <;> simp at hlenS
      have hbOps : bOps = ins[0] := hinGet 0 (by omega)
      have hOpsD : ins.getD 0 [] = bOps := by simp [Array.getD, hdom.1, hbOps]
      have hbWork : bWork = List.replicate 128 0 := hscrGet 0 (by decide)
      have hWorkNw : pWork.toNat + bWork.length < 2 ^ 64 := hnwScr (pWork, bWork) (by simp)
      have hOpsNw : pOps.toNat + bOps.length < 2 ^ 64 := hnwIn (pOps, bOps) (by simp)
      simp only [Native.arenaMem, sep_emp, Native.nativeArgs, Native.evalNativeArg,
        c0BitSetExecAbi, Native.NativeAbi.ofArgs, List.getD, List.getElem?_cons_zero,
        Option.getD_some] at hm ⊢
      have hm1 : (byteArr pOps bOps ⋆ region pWork 16 ⋆ region (pWork + 16#64) 112 ⋆ emp) m := by
        have h1 : (bytes pOps bOps ⋆ region pWork 128) m := by
          refine sep_mono_r (fun _ hb => ⟨bWork, by simp [hbWork], hb.symm⟩) hm
        rw [← byteArr_eq_bytes pOps bOps (by omega),
          region_split_eq (a := pWork) (n1 := 16) (n2 := 112) (n := 128) rfl (by decide)] at h1
        framecalc
      have hNodup : (Spec.BitSet.specs.map SpecEntry.name).Nodup :=
        Module.fns_namesNodup_of_checkAcyclic c0BitSetMod_checkAcyclic
      have hSat : Env.Sat (Env.ofTable Spec.BitSet.specs) Spec.BitSet.specs :=
        Env.Sat.ofTable hNodup (fun _ h => h)
      refine c0_bitset_exec_wp (Env.ofTable Spec.BitSet.specs)
        (has_c0_bitset_init hSat) (has_c0_bitset_clear hSat) (has_c0_bitset_test hSat)
        (has_c0_bitset_set hSat) (has_c0_bitset_clr hSat) (has_c0_bitset_count hSat)
        (has_c0_bitset_next_set hSat) (has_c0_bitset_union hSat) (has_c0_bitset_inter hSat)
        _ m _ _ ?_
      have hlen_fit : bOps.length < 2 ^ 64 := by omega
      have hlen_bv : bOps.length = (BitVec.ofNat 64 bOps.length).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_fit]
      have hlen_w : (BitVec.ofNat 64 bWork.length).toNat = 128 := by simp [hbWork]
      refine ⟨by rw [hlen_w]; decide, by rw [hlen_w]; decide, bOps, 112, emp,
        hlen_bv, hlen_fit, by rw [hlen_w], hm1, fun (m' : Mem 64) hm' => ?_⟩
      let res := execBitSetModel bOps
      have hm'_f : (byteArr pWork (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
          (byteArr pOps bOps ⋆ region (pWork + 16#64) 112 ⋆ emp)) m' := by
        dsimp only [res, execBitSetModel]; framecalc
      have hlen16 : (u64ToLeBytes res.1 ++ u64ToLeBytes res.2).length < 2 ^ 64 := by
        simp [u64ToLeBytes_length]
      have hload : m'.loadBytes pWork 16 = some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) :=
        loadBytes_of_byteArr_sep hlen16 hm'_f
      refine ⟨#[u64ToLeBytes res.1 ++ u64ToLeBytes res.2],
        Native.ArenaReadsOuts.singleton (j := 0) (len := 16) (by simpa using hload), ?_⟩
      simp only [c0BitSetExecPost, hOpsD]
      exact ⟨rfl, rfl⟩

/-- Precondition for `base = 0` FastInterp entrypoint `c0_bitset_fi6`. -/
@[expose] public def c0BitSetFi6Pre (_opsBytes workBytes : List UInt8) (_outCap : Nat) : Prop :=
  128 ≤ workBytes.length ∧ 16 ≤ _outCap

/-- Postcondition for `base = 0` FastInterp entrypoint `c0_bitset_fi6`. -/
@[expose] public def c0BitSetFi6Post (opsBytes workBytes : List UInt8) (_outCap : Nat)
    (rc : BitVec 64) (m' : Mem 64) : Prop :=
  let res := execBitSetModel opsBytes
  rc = res.1 ∧
    m'.loadBytes (FastInterp.po opsBytes.length workBytes.length) 16 =
      some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2)

/-- Verified fuel-free `Spec6At` contract for `c0_bitset_fi6`. -/
theorem c0BitSetFi6Spec6 :
    FastInterp.Spec6At (Env.ofTable Spec.BitSet.specs) c0BitSetMod c0_bitset_fi6
      c0BitSetFi6Pre c0BitSetFi6Post := by
  refine FastInterp.Spec6At.mk ⟨rfl, rfl⟩ fun bs1 bs2 n hPre hfit => ?_
  rcases hPre with ⟨h128, h16⟩
  have hm0 : byteArr FastInterp.p1 (bs1 ++ bs2 ++ List.replicate n 0)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
    rw [byteArr_eq_bytes _ _ (by simp [List.length_append, List.length_replicate]; omega)]
    rfl
  rw [byteArr_append, byteArr_append] at hm0
  have hp2_eq : FastInterp.p1 + BitVec.ofNat 64 bs1.length = FastInterp.p2 bs1.length := by
    dsimp [FastInterp.p1, FastInterp.p2]; apply BitVec.eq_of_toNat_eq; simp
  have hpo_eq : FastInterp.p1 + BitVec.ofNat 64 (bs1 ++ bs2).length =
      FastInterp.po bs1.length bs2.length := by
    dsimp [FastInterp.p1, FastInterp.po]; rw [List.length_append]
    apply BitVec.eq_of_toNat_eq; simp
  rw [hp2_eq, hpo_eq] at hm0
  have hm_a : ((byteArr FastInterp.p1 bs1 ⋆ region (FastInterp.p2 bs1.length) bs2.length) ⋆
      region (FastInterp.po bs1.length bs2.length) n)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) :=
    sep_mono_r (fun _ hc => by
      rw [byteArr_eq_bytes _ _ (by rw [List.length_replicate]; omega)] at hc
      simpa [List.length_replicate] using bytes_to_region hc)
      (sep_mono (fun _ h => sep_mono_r (fun _ hb => by
        rw [byteArr_eq_bytes _ _ (by omega)] at hb; exact bytes_to_region hb) h) hm0)
  rw [region_split_eq (a := FastInterp.p2 bs1.length) (n1 := 16) (n2 := bs2.length - 16)
      (by omega) (by omega),
    region_split_eq (a := FastInterp.po bs1.length bs2.length) (n1 := 16) (n2 := n - 16)
      (by omega) (by omega)] at hm_a
  have hm1 : (byteArr FastInterp.p1 bs1 ⋆ region (FastInterp.p2 bs1.length) 16 ⋆
      region (FastInterp.p2 bs1.length + 16#64) (bs2.length - 16) ⋆
      region (FastInterp.po bs1.length bs2.length) 16 ⋆
      region (FastInterp.po bs1.length bs2.length + 16#64) (n - 16) ⋆ emp)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
    clear hm0; framecalc
  have hNodup : (Spec.BitSet.specs.map SpecEntry.name).Nodup :=
    Module.fns_namesNodup_of_checkAcyclic c0BitSetMod_checkAcyclic
  have hSat : Env.Sat (Env.ofTable Spec.BitSet.specs) Spec.BitSet.specs :=
    Env.Sat.ofTable hNodup (fun _ h => h)
  have hExecMod : (Env.ofModule c0BitSetMod (Env.ofTable Spec.BitSet.specs)).Has
      "c0_bitset_exec" c0BitSetExecSpec :=
    fun xs mx Qx Xx hsp => ⟨by decide, has_c0_bitset_exec hSat xs mx Qx Xx hsp⟩
  refine c0_bitset_fi6_wp (Env.ofModule c0BitSetMod (Env.ofTable Spec.BitSet.specs)) hExecMod
    _ ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) _ _ ?_
  have htoNat (k : Nat) (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  refine ⟨by rw [htoNat _ (by omega)]; exact h128, by rw [htoNat _ (by omega)]; omega,
    by rw [htoNat _ (by omega)]; exact h16, by rw [htoNat _ (by omega)]; omega,
    bs1, bs2.length - 16, n - 16, emp, (htoNat _ (by omega)).symm, by omega,
    by rw [htoNat _ (by omega)], by rw [htoNat _ (by omega)], hm1, ?_⟩
  intro (m' : Mem 64) hm'
  let res := execBitSetModel bs1
  have hm'_f : (byteArr (FastInterp.po bs1.length bs2.length)
        (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
      (byteArr FastInterp.p1 bs1 ⋆
       byteArr (FastInterp.p2 bs1.length) (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) ⋆
       region (FastInterp.p2 bs1.length + 16#64) (bs2.length - 16) ⋆
       region (FastInterp.po bs1.length bs2.length + 16#64) (n - 16) ⋆ emp)) m' := by
    dsimp only [res, execBitSetModel]; framecalc
  have hlen16 : (u64ToLeBytes res.1 ++ u64ToLeBytes res.2).length < 2 ^ 64 := by
    simp [u64ToLeBytes_length]
  have hload : Mem.loadBytes m' (FastInterp.po bs1.length bs2.length) 16 =
      some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2) :=
    loadBytes_of_byteArr_sep hlen16 hm'_f
  dsimp only [c0BitSetFi6Post, res, execBitSetModel]
  exact ⟨rfl, hload⟩

end

end LeanQbe.T.Std.Containers.Proofs.BitSet
