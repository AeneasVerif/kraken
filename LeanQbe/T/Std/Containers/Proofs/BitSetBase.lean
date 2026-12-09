/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Containers.Src.BitSet
public import LeanQbe.T.Std.Containers.Spec.BitSet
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
# `C0BitSet` Core Function WP Proofs (`Std/Containers/Proofs/BitSetBase.lean`)

Kernel-checked (`set_option framecalc.check true`, `<= std3`) SWAR/CTZ/bitwise bridges,
`BitSet.At` frame helpers, and WP proofs for the 10 core `C0BitSet` operations
(`c0_swar_popcnt64` through `c0_bitset_inter`).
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

public section

theorem bitSet_at_elim {pBs pWords : BitVec 64} {bs : List Bool} {R : Mem 64 → Prop}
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

theorem bs_u64_mul8_div8 {k : Nat} (hk : k < 2 ^ 61) :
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

theorem bs_getElem_eq_bang {α : Type _} [Inhabited α] (xs : List α)
    {i j : Nat} (hi : i < xs.length) (heq : i = j) :
    xs[i]'hi = xs[j]! := by
  subst heq; exact (getElem!_pos xs i hi).symm

private theorem u64_and63_lit_mod64 (x : BitVec 64) :
    (x &&& 63#64).toNat % 64 = x.toNat % 64 :=
  u64_and63_mod64 x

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
            bs_u64_mul8_div8 (by omega)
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
        rw [bs_getElem_eq_bang ws _ (u64_shr6_mul8_div8 idx), u64_and63_mod64 idx,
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
        rw [bs_getElem_eq_bang ws _ (u64_shr6_mul8_div8 idx), u64_and63_mod64 idx,
          show (1 : BitVec 64) = 1#64 from rfl, bit64_extract_eq ws[idx.toNat / 64]! hsh_lt,
          hbit_eq]
        refine hQ _ (bitSet_at_intro (by simpa [bsSet_length] using hlt58)
          (by rw [bsSet_length]; exact hm_new) ?_)
        rw [hpk_eq, bs_getElem_eq_bang ws _ (u64_shr6_mul8_div8 idx),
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
        rw [bs_getElem_eq_bang ws _ (u64_shr6_mul8_div8 idx), u64_and63_mod64 idx,
          show (1 : BitVec 64) = 1#64 from rfl, bit64_extract_eq ws[idx.toNat / 64]! hsh_lt,
          hbit_eq]
        refine hQ _ (bitSet_at_intro (by simpa [bsClr_length] using hlt58)
          (by rw [bsClr_length]; exact hm_new) ?_)
        rw [hpk_eq, bs_getElem_eq_bang ws _ (u64_shr6_mul8_div8 idx),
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
                    bs_u64_mul8_div8 (by omega)
                  have hsum := wordsPopcnt_take_succ ws hlt
                  have hadd : BitVec.ofNat 64 (wordsPopcnt (ws.take i)) +
                      BitVec.ofNat 64 (bitCount64 ws[i]!) =
                      BitVec.ofNat 64 (wordsPopcnt (ws.take (i + 1))) := by
                    rw [getElem!_pos ws i hlt, hsum]
                    apply BitVec.eq_of_toNat_eq
                    simp [Nat.add_mod]
                  rw [bs_getElem_eq_bang ws _ hwi_idx, hadd,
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
            rw [bs_getElem_eq_bang ws _ hidx0, u64_and63_mod64 start]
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
            rw [bs_getElem_eq_bang ws _ hmod, u64_and63_mod64 start, hw0_rhs,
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
            rw [bs_getElem_eq_bang ws _ hmod, u64_and63_mod64 start] at hc
            have hcw : w0 = 0#64 := hc
            exact False.elim (hw0_ne hcw)
    · have hw0_eq : w0 = 0#64 := Classical.not_not.mp hw0_ne
      have hskip0 : bsNextSet bs start.toNat = bsNextSet bs ((start.toNat / 64 + 1) * 64) :=
        htail.2 hw0_eq
      have hw0_c0 : (ws[(start >>> 6 * 8#64).toNat / 8]'(by rw [hidx0]; exact hwi0_lt) >>>
          ((start &&& (63 : BitVec 64)).toNat % 64)) <<<
          ((start &&& (63 : BitVec 64)).toNat % 64) = 0#64 := by
        rw [bs_getElem_eq_bang ws _ hidx0, u64_and63_mod64 start]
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
                  bs_u64_mul8_div8 (by omega)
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
                    rw [bs_getElem_eq_bang ws _ hhe]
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
                          rw [bs_getElem_eq_bang ws _ hwi_idx, getElem!_pos ws wi hwi_lt,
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
                          rw [bs_getElem_eq_bang ws _ hhe, getElem!_pos ws wi hwi_lt,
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
                    rw [bs_getElem_eq_bang ws _ he, hwi_z]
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
              bs_u64_mul8_div8 (by omega)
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
                  rw [hpk_eq, bs_getElem_eq_bang curWs _ hi_idx,
                    bs_getElem_eq_bang sWs _ hi_idx, getElem!_pos curWs i (by omega),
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
              bs_u64_mul8_div8 (by omega)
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
                  rw [hpk_eq, bs_getElem_eq_bang curWs _ hi_idx,
                    bs_getElem_eq_bang sWs _ hi_idx, getElem!_pos curWs i (by omega),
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

end LeanQbe.T.Std.Containers.Proofs.BitSet
