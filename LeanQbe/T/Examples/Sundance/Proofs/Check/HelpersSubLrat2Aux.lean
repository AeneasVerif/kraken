/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLrat1
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_parse_dimacs_header
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lrat_check_bytes
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import Init.Omega

/-!
# Sundance LRAT Sub-Checker Support Helpers (`HelpersSubLrat2Aux`)

Internal helper lemmas supporting `HelpersSubLrat2` (`sc_check_sub_lrat_wp`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check.SubBvpLrat
open LeanQbe.T.Examples.Sundance.Proofs.Lib

public section

private theorem litMapEntry_ofBytesLE?_eq {bs : List UInt8} (h8 : bs.length = 8) :
    LitMapEntry.ofBytesLE? bs = some ⟨rd32Bs bs 0, rd32Bs bs 4⟩ := by
  unfold LitMapEntry.ofBytesLE? rd32Bs
  cases bs with
  | nil => simp at h8
  | cons b0 r0 =>
    cases r0 with
    | nil => simp at h8
    | cons b1 r1 =>
      cases r1 with
      | nil => simp at h8
      | cons b2 r2 =>
        cases r2 with
        | nil => simp at h8
        | cons b3 r3 =>
          cases r3 with
          | nil => simp at h8
          | cons b4 r4 =>
            cases r4 with
            | nil => simp at h8
            | cons b5 r5 =>
              cases r5 with
              | nil => simp at h8
              | cons b6 r6 =>
                cases r6 with
                | nil => simp at h8
                | cons b7 r7 =>
                  cases r7 with
                  | nil => rfl
                  | cons _ _ => simp at h8

private theorem decodeLitMapAux_of_len :
    ∀ (k : Nat) (bs : List UInt8) (acc : List LitMapEntry),
      bs.length = 8 * k →
      ∃ xs, decodeLitMapAux k bs acc = some xs ∧
        xs = acc.reverse ++ (List.range k).map fun j => ⟨rd32Bs bs (8 * j), rd32Bs bs (8 * j + 4)⟩
  | 0, bs, acc, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; exact ⟨acc.reverse, rfl, by simp⟩
  | k + 1, bs, acc, hlen => by
    have h8 : ¬ bs.length < litMapEntryBytes := by unfold litMapEntryBytes; omega
    have ht8 : (bs.take litMapEntryBytes).length = 8 := by
      rw [List.length_take]; unfold litMapEntryBytes; omega
    have he := litMapEntry_ofBytesLE?_eq ht8
    have hdLen : (bs.drop litMapEntryBytes).length = 8 * k := by
      rw [List.length_drop]; unfold litMapEntryBytes; omega
    obtain ⟨xs, hdec, hxs⟩ := decodeLitMapAux_of_len k (bs.drop litMapEntryBytes)
      (⟨rd32Bs (bs.take 8) 0, rd32Bs (bs.take 8) 4⟩ :: acc) hdLen
    refine ⟨xs, ?_, ?_⟩
    · unfold decodeLitMapAux
      simp only [h8, ↓reduceIte]
      change (match LitMapEntry.ofBytesLE? (bs.take 8) with
        | some e => decodeLitMapAux k (bs.drop 8) (e :: acc) | none => none) = some xs
      have he' : LitMapEntry.ofBytesLE? (bs.take 8) =
          some ⟨rd32Bs (bs.take 8) 0, rd32Bs (bs.take 8) 4⟩ := he
      rw [he']; exact hdec
    · rw [hxs, List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      have hrd0 : rd32Bs (bs.take 8) 0 = rd32Bs bs 0 := by
        unfold rd32Bs
        have hg : ∀ r < 4, (bs.take 8).getD r 0 = bs.getD r 0 := fun r hr => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : r < 8)]
        rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]
      have hrd4 : rd32Bs (bs.take 8) 4 = rd32Bs bs 4 := by
        unfold rd32Bs
        have hg : ∀ r < 4, (bs.take 8).getD (4 + r) 0 = bs.getD (4 + r) 0 := fun r hr => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : 4 + r < 8)]
        have h0 := hg 0 (by decide); simp only [Nat.add_zero] at h0
        rw [h0, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]
      rw [hrd0, hrd4]; congr 1
      apply List.map_congr_left; intro j _
      have hdr : ∀ off, rd32Bs (bs.drop litMapEntryBytes) off = rd32Bs bs (8 + off) := fun off => by
        unfold rd32Bs litMapEntryBytes
        have hg : ∀ r, (bs.drop 8).getD (off + r) 0 = bs.getD (8 + off + r) 0 := fun r => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]
        have h0 := hg 0; simp only [Nat.add_zero] at h0
        rw [h0, hg 1, hg 2, hg 3]
      change (⟨rd32Bs (bs.drop litMapEntryBytes) (8 * j),
        rd32Bs (bs.drop litMapEntryBytes) (8 * j + 4)⟩ : LitMapEntry) =
        ⟨rd32Bs bs (8 * (j + 1)), rd32Bs bs (8 * (j + 1) + 4)⟩
      rw [hdr, hdr, show 8 + 8 * j = 8 * (j + 1) by omega,
        show 8 + (8 * j + 4) = 8 * (j + 1) + 4 by omega]

theorem decodeLitMap?_of_len_aux {lmBytes : List UInt8} {n : Nat} (h : lmBytes.length = 8 * n) :
    ∃ litMap, decodeLitMap? lmBytes 0 n = some litMap ∧
      litMap.size = n ∧
      ∀ j < n, litMap[j]? = some ⟨rd32Bs lmBytes (8 * j), rd32Bs lmBytes (8 * j + 4)⟩ := by
  have hfit : 0 + litMapEntryBytes * n ≤ lmBytes.length := by unfold litMapEntryBytes; omega
  have hsl : sliceBytes lmBytes 0 (litMapEntryBytes * n) = lmBytes := by
    unfold sliceBytes litMapEntryBytes; rw [List.drop_zero, List.take_of_length_le (by omega)]
  obtain ⟨xs, hdec, hxs⟩ := decodeLitMapAux_of_len n lmBytes [] h
  refine ⟨xs.toArray, ?_, ?_, ?_⟩
  · unfold decodeLitMap?; simp only [hfit, ↓reduceIte, hsl, hdec]; rfl
  · simp [hxs]
  · intro j hj
    rw [Array.getElem?_eq_getElem (by simp [hxs]; exact hj)]
    simp only [hxs, List.reverse_nil, List.nil_append, List.getElem_toArray, List.getElem_map,
      List.getElem_range]

theorem decodeLitMap?_getElem {lmBytes : List UInt8} {n : Nat}
    {litMap : Array LitMapEntry}
    (hlen : lmBytes.length = 8 * n) (hdec : decodeLitMap? lmBytes 0 n = some litMap) :
    litMap.size = n ∧
    ∀ j < n, litMap[j]? = some ⟨rd32Bs lmBytes (8 * j), rd32Bs lmBytes (8 * j + 4)⟩ := by
  obtain ⟨lm', hdec', hsz, hget⟩ := decodeLitMap?_of_len_aux hlen
  have hEq : litMap = lm' := Option.some.inj (hdec.symm.trans hdec')
  subst hEq; exact ⟨hsz, hget⟩

private theorem array64_eq_array :
    ∀ (a : BitVec 64) (xs : List (BitVec 64)), array64 a xs = array (t := i64) a xs
  | _, [] => rfl
  | a, v :: xs => by
    simp only [array64, array64_eq_array _ xs]
    rfl

private theorem region_to_array64_sep {a : BitVec 64} {k : Nat} (hk : 8 * k < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a (8 * k) ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ (array (t := i64) a xs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hun, hd, h1, h2⟩
  obtain ⟨xs, hlen, h1'⟩ := region_to_array64_len k (by omega) h1
  rw [array64_eq_array] at h1'
  exact ⟨xs, hlen, sep_iff.mpr ⟨m1, m2, hun, hd, h1', h2⟩⟩

private theorem array64_to_region_sep {a : BitVec 64} {xs : List (BitVec 64)}
    (h : 8 * xs.length < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) a xs ⋆ R) m) :
    (region a (8 * xs.length) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hun, hd, h1, h2⟩
  rw [← array64_eq_array] at h1
  exact sep_iff.mpr ⟨m1, m2, hun, hd, array64_to_region (by omega) h1, h2⟩

private theorem lrat_subwork_carve {scr : BitVec 64} {swLen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hge : 256 ≤ swLen) (h64 : swLen < 2 ^ 64) (hm : (region scr swLen ⋆ R) m) :
    let clCap := (swLen - 128) / 8
    ∃ (o0 o1 i0 i1 i2 : BitVec 64) (clWs : List (BitVec 64)) (Rem : Mem 64 → Prop),
      clWs.length = clCap ∧
      (region scr 80 ⋆ array (t := i64) (scr + 80#64) [o0, o1] ⋆
        array (t := i64) (scr + 96#64) [i0, i1, i2] ⋆
        array (t := i64) (scr + 128#64) clWs ⋆ Rem ⋆ R) m ∧
      (∀ (o0' o1' i0' i1' i2' : BitVec 64) (clWs' : List (BitVec 64)) (m' : Mem 64),
        clWs'.length = clCap →
        (region scr 80 ⋆ array (t := i64) (scr + 80#64) [o0', o1'] ⋆
          array (t := i64) (scr + 96#64) [i0', i1', i2'] ⋆
          array (t := i64) (scr + 128#64) clWs' ⋆ Rem ⋆ R) m' →
        (region scr swLen ⋆ R) m') := by
  dsimp only
  let clCap := (swLen - 128) / 8
  have hsp1 : (region scr 80 ⋆ region (scr + 80#64) (swLen - 80) ⋆ R) m := by
    have h := region_split (a := scr) (n1 := 80) (n2 := swLen - 80) (by omega)
    rw [show (80 : Nat) + (swLen - 80) = swLen by omega] at h
    rw [h] at hm; framecalc using hm
  have hsp2 : (region (scr + 80#64) 16 ⋆ region (scr + 96#64) (swLen - 96) ⋆
      region scr 80 ⋆ R) m := by
    have h := region_split (a := scr + 80#64) (n1 := 16) (n2 := swLen - 96) (by omega)
    rw [show (16 : Nat) + (swLen - 96) = swLen - 80 by omega,
        show scr + 80#64 + BitVec.ofNat 64 16 = scr + 96#64 by bv_omega] at h
    rw [h] at hsp1; framecalc using hsp1
  have hsp3 : (region (scr + 80#64) (8 * 2) ⋆
      (region (scr + 96#64) (8 * 3) ⋆ region (scr + 120#64) 8 ⋆
       region (scr + 128#64) (8 * clCap) ⋆
       region (scr + 128#64 + BitVec.ofNat 64 (8 * clCap)) (swLen - 128 - 8 * clCap) ⋆
       region scr 80 ⋆ R)) m := by
    have ha := region_split (a := scr + 96#64) (n1 := 24) (n2 := swLen - 120) (by omega)
    rw [show (24 : Nat) + (swLen - 120) = swLen - 96 by omega,
        show scr + 96#64 + BitVec.ofNat 64 24 = scr + 120#64 by bv_omega] at ha
    have hb := region_split (a := scr + 120#64) (n1 := 8) (n2 := swLen - 128) (by omega)
    rw [show (8 : Nat) + (swLen - 128) = swLen - 120 by omega,
        show scr + 120#64 + BitVec.ofNat 64 8 = scr + 128#64 by bv_omega] at hb
    have hc := region_split (a := scr + 128#64) (n1 := 8 * clCap) (n2 := swLen - 128 - 8 * clCap)
      (by omega)
    rw [show 8 * clCap + (swLen - 128 - 8 * clCap) = swLen - 128 by omega] at hc
    rw [ha, hb, hc] at hsp2; framecalc using hsp2
  obtain ⟨outWs, houtL, hmOut⟩ := region_to_array64_sep (m := m) (by omega) hsp3
  obtain ⟨infoWs, hinfoL, hmInfo⟩ := region_to_array64_sep (m := m) (k := 3) (by omega)
    (R := array (t := i64) (scr + 80#64) outWs ⋆ region (scr + 120#64) 8 ⋆
      region (scr + 128#64) (8 * clCap) ⋆
      region (scr + 128#64 + BitVec.ofNat 64 (8 * clCap)) (swLen - 128 - 8 * clCap) ⋆
      region scr 80 ⋆ R) (by framecalc using hmOut)
  obtain ⟨clWs, hclL, hmCl⟩ := region_to_array64_sep (m := m) (k := clCap) (by omega)
    (R := array (t := i64) (scr + 80#64) outWs ⋆ array (t := i64) (scr + 96#64) infoWs ⋆
      region (scr + 120#64) 8 ⋆
      region (scr + 128#64 + BitVec.ofNat 64 (8 * clCap)) (swLen - 128 - 8 * clCap) ⋆
      region scr 80 ⋆ R) (by framecalc using hmInfo)
  rcases outWs with _ | ⟨o0, _ | ⟨o1, _ | _⟩⟩ <;> simp at houtL
  rcases infoWs with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | _⟩⟩⟩ <;> simp at hinfoL
  refine ⟨o0, o1, i0, i1, i2, clWs,
    region (scr + 120#64) 8 ⋆
      region (scr + 128#64 + BitVec.ofNat 64 (8 * clCap)) (swLen - 128 - 8 * clCap),
    hclL, by framecalc using hmCl, fun o0' o1' i0' i1' i2' clWs' m' hcl'L hm' => ?_⟩
  have h1 := array64_to_region_sep (m := m') (a := scr + 80#64) (xs := [o0', o1']) (by simp)
    (R := region scr 80 ⋆ array (t := i64) (scr + 96#64) [i0', i1', i2'] ⋆
      array (t := i64) (scr + 128#64) clWs' ⋆ region (scr + 120#64) 8 ⋆
      region (scr + 128#64 + BitVec.ofNat 64 (8 * clCap)) (swLen - 128 - 8 * clCap) ⋆ R)
    (by framecalc using hm')
  have h2 := array64_to_region_sep (m := m') (a := scr + 96#64) (xs := [i0', i1', i2']) (by simp)
    (R := region scr 80 ⋆ region (scr + 80#64) 16 ⋆
      array (t := i64) (scr + 128#64) clWs' ⋆ region (scr + 120#64) 8 ⋆
      region (scr + 128#64 + BitVec.ofNat 64 (8 * clCap)) (swLen - 128 - 8 * clCap) ⋆ R)
    (by framecalc using h1)
  have h3 := array64_to_region_sep (m := m') (a := scr + 128#64) (xs := clWs')
    (by rw [hcl'L]; omega)
    (R := region scr 80 ⋆ region (scr + 80#64) 16 ⋆ region (scr + 96#64) 24 ⋆
      region (scr + 120#64) 8 ⋆
      region (scr + 128#64 + BitVec.ofNat 64 (8 * clCap)) (swLen - 128 - 8 * clCap) ⋆ R)
    (by framecalc using h2)
  rw [hcl'L] at h3
  have hc := region_split (a := scr + 128#64) (n1 := 8 * clCap) (n2 := swLen - 128 - 8 * clCap)
    (by omega)
  rw [show 8 * clCap + (swLen - 128 - 8 * clCap) = swLen - 128 by omega] at hc
  have hb := region_split (a := scr + 120#64) (n1 := 8) (n2 := swLen - 128) (by omega)
  rw [show (8 : Nat) + (swLen - 128) = swLen - 120 by omega,
      show scr + 120#64 + BitVec.ofNat 64 8 = scr + 128#64 by bv_omega] at hb
  have ha := region_split (a := scr + 96#64) (n1 := 24) (n2 := swLen - 120) (by omega)
  rw [show (24 : Nat) + (swLen - 120) = swLen - 96 by omega,
      show scr + 96#64 + BitVec.ofNat 64 24 = scr + 120#64 by bv_omega] at ha
  have hd := region_split (a := scr + 80#64) (n1 := 16) (n2 := swLen - 96) (by omega)
  rw [show (16 : Nat) + (swLen - 96) = swLen - 80 by omega,
      show scr + 80#64 + BitVec.ofNat 64 16 = scr + 96#64 by bv_omega] at hd
  have he := region_split (a := scr) (n1 := 80) (n2 := swLen - 80) (by omega)
  rw [show (80 : Nat) + (swLen - 80) = swLen by omega] at he
  rw [he, hd, ha, hb, hc]; framecalc using h3


theorem wp_lrat_mul8 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {j : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (j * 8#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var j, Arg.imm 8, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk


private theorem wp_lrat_entails_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hEnt : Γ.Has "sc_lrat_formula_entails_cl" scLratFormulaEntailsClSpec)
    {prob : SundanceProb} {probBytes lmBytes : List UInt8} {litMap : Array LitMapEntry}
    {probPtr nodeOff poolOff lmPtr infoPtr tid clBuf nCl nLits : BitVec 64}
    {clWs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ bytes lmPtr lmBytes ⋆
      array (t := i64) infoPtr [clBuf, nCl, nLits] ⋆ array (t := i64) clBuf clWs ⋆ R) m)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hno : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpo : poolOff.toNat = prob.hdr.layout.poolOff)
    (htid : tid.toNat < prob.nodes.size)
    (hlmLen : lmBytes.length = 8 * nLits.toNat) (hnlMax : nLits.toNat ≤ 0x4000000)
    (hdecLm : decodeLitMap? lmBytes 0 nLits.toNat = some litMap) (huniq : LitMapVarsUnique litMap)
    (hnClLe : nCl.toNat ≤ clWs.length) (hcl61 : clWs.length < 2 ^ 61)
    (hk : ∀ rc, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 →
        ∀ (cert : SundanceCert), CertDagWf prob cert →
          ∀ (M : Model (dagToSig (extendDag prob cert))) (ρ : VarEnv M) (cl : CNF.Clause Nat),
            cl.literals = (clWs.take nCl.toNat).map decodeClCode →
            evalBoolNode (extendDag prob cert) M ρ (UInt32.ofNat tid.toNat) →
            ∃ l ∈ cl.literals, dimacsLitHolds (extendDag prob cert) M ρ litMap l) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "sc_lrat_formula_entails_cl"
      (Arg.var probPtr, Arg.var nodeOff, Arg.var poolOff, Arg.var lmPtr, Arg.var infoPtr,
       Arg.var tid, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hEnt (probPtr, nodeOff, poolOff, lmPtr, infoPtr, tid, ()) m _ X
      ⟨prob, probBytes, lmBytes, litMap, clBuf, nCl, nLits, clWs, R,
       hm, hprob, hwf, hno, hpo, htid, hlmLen, hnlMax, hdecLm, huniq, hnClLe, hcl61, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem bytesN8_eq_bytesOf :
    ∀ xs : List (BitVec 64), bytesN 8 xs = bytesOf (t := i64) xs
  | [] => rfl
  | x :: xs => by
    have h1 : Int.toBytes 8 x.toNat = Int.toBytes 8 x.toInt := by
      rw [← Int.toBytes_emod 8 (x.toNat : Int), ← Int.toBytes_emod 8 x.toInt]
      congr 1
      simp only [Int.take, BitVec.toInt_eq_msb_cond]
      cases x.msb
      · simp
      · simp only [↓reduceIte]
        rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right]
    change Int.toBytes 8 x.toNat ++ bytesN 8 xs = Int.toBytes 8 x.toInt ++ bytesOf (t := i64) xs
    rw [h1, bytesN8_eq_bytesOf xs]

private theorem word8Array_eq_array64 (a : BitVec 64) (xs : List (BitVec 64))
    (h : xs.length < 2 ^ 60) :
    Kraken.Bedrock2.Test.word8Array a xs = array (t := i64) a xs := by
  rw [word8Array_eq a xs (by omega), bytesN8_eq_bytesOf, bv_array64_eq_bytes a xs h]; rfl

private theorem wp_lb_parse_hdr_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hHdr : Γ.Has "lb_parse_dimacs_header" lbParseDimacsHeaderSpec)
    {dimPtr dimEnd scr : BitVec 64} {dimBytes : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes dimPtr dimBytes ⋆ region scr 80 ⋆ R) m)
    (hend : dimEnd = dimPtr + BitVec.ofNat 64 dimBytes.length)
    (hfitD : dimPtr.toNat + dimBytes.length < 2 ^ 64) (hfitH : scr.toNat + 80 < 2 ^ 64)
    (hk : ∀ r m',
      (match parseHeader dimBytes with
       | none => r = 0#64 ∧ (bytes dimPtr dimBytes ⋆ region scr 80 ⋆ R) m'
       | some (mv, nc, rest) =>
         r = 1#64 ∧ mv < dimacsBound ∧ nc < dimacsBound ∧
         rest = dimBytes.drop (dimBytes.length - rest.length) ∧
         rest.length ≤ dimBytes.length ∧
         ∃ w2 w3 w4 w5 w6 w7 w8 : BitVec 64,
           (bytes dimPtr dimBytes ⋆
            array (t := i64) scr
              [BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, w2, w3, w4, w5, w6, w7, w8,
               dimPtr + BitVec.ofNat 64 (dimBytes.length - rest.length)] ⋆ R) m') →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lb_parse_dimacs_header"
      (Arg.var dimPtr, Arg.var dimEnd, Arg.var scr, ()) k) m := by
  simp only [wp]
  have hAt : (Eq (dimBytes.At dimPtr) ⋆ region scr 80 ⋆ R) m := hm
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hHdr (dimPtr, dimEnd, scr, ()) m _ X
      ⟨dimPtr, scr, dimBytes, R, by rw [hend], hfitD, hfitH, hAt, fun r m' h =>
        hk r m' (by
          cases hp : parseHeader dimBytes with
          | none => rw [hp] at h; exact h
          | some t =>
            rcases t with ⟨mv, nc, rest⟩; rw [hp] at h
            rcases h with ⟨h1, h2, h3, h4, h5, w2, w3, w4, w5, w6, w7, w8, hm'⟩
            rw [word8Array_eq_array64 _ _ (by simp)] at hm'
            exact ⟨h1, h2, h3, h4, h5, w2, w3, w4, w5, w6, w7, w8, hm'⟩)⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_lrat_check_bytes_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hLrat : Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec)
    {dimPtr dimLen lratPtr lratLen scr swLen : BitVec 64}
    {dimBytes lratBytes : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes dimPtr dimBytes ⋆ bytes lratPtr lratBytes ⋆ region scr swLen.toNat ⋆ R) m)
    (hdl : dimLen = BitVec.ofNat 64 dimBytes.length)
    (hll : lratLen = BitVec.ofNat 64 lratBytes.length)
    (hfitD : dimPtr.toNat + dimBytes.length < 2 ^ 64)
    (hfitL : lratPtr.toNat + lratBytes.length < 2 ^ 64)
    (hfitW : scr.toNat + swLen.toNat < 2 ^ 64)
    (hk : ∀ r m', r = (if runLratCheckBytes dimBytes lratBytes swLen.toNat then 1#64 else 0#64) →
      (bytes dimPtr dimBytes ⋆ bytes lratPtr lratBytes ⋆ region scr swLen.toNat ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lrat_check_bytes"
      (Arg.var dimPtr, Arg.var dimLen, Arg.var lratPtr, Arg.var lratLen,
       Arg.var scr, Arg.var swLen, ()) k) m := by
  simp only [wp]
  have hm' : ((Eq (dimBytes.At dimPtr) ⋆ Eq (lratBytes.At lratPtr) ⋆
      region scr swLen.toNat) ⋆ R) m := by framecalc using hm
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hLrat (dimPtr, dimLen, lratPtr, lratLen, scr, swLen, ()) m _ X
      ⟨dimPtr, lratPtr, scr, dimBytes, lratBytes, swLen.toNat, R,
       by rw [hdl, hll, BitVec.ofNat_toNat, BitVec.setWidth_eq], hfitD, hfitL, hfitW, hm',
       fun r m' hr hmOut => hk r m' hr (by framecalc using hmOut)⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_lrat_load_hdr_019 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {scr w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hm : (array (t := i64) scr [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9] ⋆ R) m)
    (hk : wp Γ Q X (k w0 w1 w9) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun i0 =>
      .let_ (Op.mk (.mul i64) (Arg.var i0.fst, Arg.imm 8, ())) fun o0 =>
      .let_ (Op.mk (.add i64) (Arg.var scr, Arg.var o0.fst, ())) fun p0 =>
      .load i64 (Arg.var p0.fst) fun a =>
      .let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun i1 =>
      .let_ (Op.mk (.mul i64) (Arg.var i1.fst, Arg.imm 8, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (Arg.var scr, Arg.var o1.fst, ())) fun p1 =>
      .load i64 (Arg.var p1.fst) fun b =>
      .let_ (Op.mk (.sext 32 64) (Arg.imm 9, ())) fun i9 =>
      .let_ (Op.mk (.mul i64) (Arg.var i9.fst, Arg.imm 8, ())) fun o9 =>
      .let_ (Op.mk (.add i64) (Arg.var scr, Arg.var o9.fst, ())) fun p9 =>
      .load i64 (Arg.var p9.fst) fun c => k a b c) m := by
  rw [array_cons, array_cons, array_cons, array_cons, array_cons,
      array_cons, array_cons, array_cons, array_cons, array_cons, array_nil] at hm
  have hc : (cell64 scr w0 ⋆ cell64 (scr + 8#64) w1 ⋆ cell64 (scr + 72#64) w9 ⋆
      (cell64 (scr + 8#64 + 8#64) w2 ⋆ cell64 (scr + 8#64 + 8#64 + 8#64) w3 ⋆
       cell64 (scr + 8#64 + 8#64 + 8#64 + 8#64) w4 ⋆
       cell64 (scr + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) w5 ⋆
       cell64 (scr + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) w6 ⋆
       cell64 (scr + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) w7 ⋆
       cell64 (scr + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) w8 ⋆ R)) m := by
    rw [show scr + 72#64 = scr + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64
      by bv_omega]
    framecalc using hm
  clear hm
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_lrat_store_info3 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {infoPtr i0 i1 i2 v0 v1 v2 : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hm : (array (t := i64) infoPtr [i0, i1, i2] ⋆ R) m)
    (hk : ∀ m', (array (t := i64) infoPtr [v0, v1, v2] ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun idx0 =>
      .let_ (Op.mk (.mul i64) (Arg.var idx0.fst, Arg.imm 8, ())) fun o0 =>
      .let_ (Op.mk (.add i64) (Arg.var infoPtr, Arg.var o0.fst, ())) fun p0 =>
      .store (t := i64) (Arg.var v0) (Arg.var p0.fst)
        (.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun idx1 =>
         .let_ (Op.mk (.mul i64) (Arg.var idx1.fst, Arg.imm 8, ())) fun o1 =>
         .let_ (Op.mk (.add i64) (Arg.var infoPtr, Arg.var o1.fst, ())) fun p1 =>
         .store (t := i64) (Arg.var v1) (Arg.var p1.fst)
           (.let_ (Op.mk (.sext 32 64) (Arg.imm 2, ())) fun idx2 =>
            .let_ (Op.mk (.mul i64) (Arg.var idx2.fst, Arg.imm 8, ())) fun o2 =>
            .let_ (Op.mk (.add i64) (Arg.var infoPtr, Arg.var o2.fst, ())) fun p2 =>
            .store (t := i64) (Arg.var v2) (Arg.var p2.fst) k))) m := by
  rw [array_cons, array_cons, array_cons, array_nil] at hm
  have hc : (cell64 infoPtr i0 ⋆ cell64 (infoPtr + 8#64) i1 ⋆
      cell64 (infoPtr + 16#64) i2 ⋆ R) m := by
    rw [show infoPtr + 16#64 = infoPtr + 8#64 + 8#64 by bv_omega]; framecalc using hm
  clear hm
  sym =>
    fsteps_nogrp
    tactic =>
      refine hk _ ?_
      rw [array_cons, array_cons, array_cons, array_nil,
        show infoPtr + BitVec.ofNat 64 i64.bytes + BitVec.ofNat 64 i64.bytes =
          infoPtr + 16#64 from by change infoPtr + 8#64 + 8#64 = infoPtr + 16#64; bv_omega]
      framecalc

private theorem wp_lrat_load_fact_u32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {factPtr pidBv : BitVec 64} {factTerms : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hpid : pidBv.toNat < factTerms.length) (hft32 : factTerms.length < 2 ^ 30)
    (hm : (array (t := i32) factPtr factTerms ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.zeroExtend 64 (factTerms.getD pidBv.toNat 0xFFFFFFFF#32), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var pidBv, Arg.imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var factPtr, Arg.var o.fst, ())) fun p =>
      .load i32 (Arg.var p.fst) fun raw =>
      .let_ (Op.mk (.zext 32 64) (Arg.var raw, ())) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      have heq : (pidBv * 4#64).toNat / 4 = pidBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      have hcongr : ∀ a b (ha : a < factTerms.length) (hb : b < factTerms.length),
          a = b → factTerms[a]'ha = factTerms[b]'hb := by rintro a _ _ _ rfl; rfl
      have hget : factTerms[(pidBv * 4#64).toNat / 4]'(by omega) =
          factTerms.getD pidBv.toNat 0xFFFFFFFF#32 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hcongr _ _ _ _ heq
      simpa only [hget] using hk

theorem wp_lrat_disj_check {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {aOff aLen bOff bLen : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (ha : aOff.toNat + aLen.toNat < 2 ^ 64)
    (hb : bOff.toNat + bLen.toNat < 2 ^ 64)
    (hk : (aOff.toNat + aLen.toNat ≤ bOff.toNat ∨ bOff.toNat + bLen.toNat ≤ aOff.toNat) →
      wp Γ Q X e m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => e) .nil) fun Js =>
      .let_ (Op.mk (.add i64) (Arg.var aOff, Arg.var aLen, ())) fun s1 =>
      .let_ (Op.mk (.cmp .ule i64 .bool (by decide)) (Arg.var s1.fst, Arg.var bOff, ())) fun c1 =>
      .jnz (Arg.var c1.fst) (.jump Js.fst ())
        (.let_ (Op.mk (.add i64) (Arg.var bOff, Arg.var bLen, ())) fun s2 =>
         .let_ (Op.mk (.cmp .ule i64 .bool (by decide)) (Arg.var s2.fst, Arg.var aOff, ()))
           fun c2 =>
         .jnz (Arg.var c2.fst) (.jump Js.fst ()) (.ret (Arg.imm 0, ())))) m := by
  refine wp_join_grp0_bv (P := fun m' => m' = m ∧
    (aOff.toNat + aLen.toNat ≤ bOff.toNat ∨ bOff.toNat + bLen.toNat ≤ aOff.toNat))
    (fun m' ⟨hm', hd⟩ => by subst m'; exact hk hd) fun Js hJs => ?_
  sym =>
    fsteps_nogrp
    · tactic => exact hJs m ⟨rfl, Or.inl (by bv_omega)⟩
    · tactic => exact hJs m ⟨rfl, Or.inr (by bv_omega)⟩

private theorem wp_let_cmp_eq_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hne : a ≠ b → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hne (by assumption)

theorem lrat_ptr_add2 (p a b : BitVec 64) {na : Nat} (ha : a.toNat = na) :
    p + BitVec.ofNat 64 (na + b.toNat) = p + a + b := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← ha, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.setWidth_eq]

theorem wp_lrat_add3_ptr {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b c : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + b + c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.var b, ())) fun s =>
      .let_ (Op.mk (.add i64) (Arg.var s.fst, Arg.var c, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_lrat_prem_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {soff pBv : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (soff + (4#64 + pBv) * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.imm 4, Arg.var pBv, ())) fun s =>
      .let_ (Op.mk (.mul i64) (Arg.var s.fst, Arg.imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var soff, Arg.var o.fst, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_lrat_load_out01 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {outPtr o0 o1 : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hm : (array (t := i64) outPtr [o0, o1] ⋆ R) m)
    (hk : wp Γ Q X (k o0 o1) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun i0 =>
      .let_ (Op.mk (.mul i64) (Arg.var i0.fst, Arg.imm 8, ())) fun o0p =>
      .let_ (Op.mk (.add i64) (Arg.var outPtr, Arg.var o0p.fst, ())) fun p0 =>
      .load i64 (Arg.var p0.fst) fun v0 =>
      .let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun i1 =>
      .let_ (Op.mk (.mul i64) (Arg.var i1.fst, Arg.imm 8, ())) fun o1p =>
      .let_ (Op.mk (.add i64) (Arg.var outPtr, Arg.var o1p.fst, ())) fun p1 =>
      .load i64 (Arg.var p1.fst) fun v1 => k v0 v1) m := by
  rw [array_cons, array_cons, array_nil] at hm
  sym => fsteps_nogrp; tactic => exact hk

private theorem sundanceStateAt_cell80 {st : SundanceStateView} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SundanceStateAt st.workPtr st ⋆ R) m) :
    ∃ Rf, (cell64 (st.workPtr + 80#64) st.factOff ⋆ Rf) m := by
  unfold SundanceStateAt SundanceStateView.toWords64 at hm
  rw [array_cons, array_cons, array_cons, array_cons, array_cons, array_cons, array_cons,
    array_cons, array_cons, array_cons, array_cons] at hm
  exact ⟨_, by rw [show st.workPtr + 80#64 = st.workPtr + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 +
    8#64 + 8#64 + 8#64 + 8#64 + 8#64 by bv_omega]; framecalc using hm⟩

abbrev lratFinalCheckExpr
    (workPtr curPtr dimPtr dimEnd dimLen lratPtr lratLen scr : BitVec 64) :
    Expr Val Cont [i64] :=
  .call (as := [i64, i64]) (bs := [i64]) "sc_lrat_skip_ws_comments"
    (Arg.var curPtr, Arg.var dimEnd, ()) fun rS =>
  .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var rS.fst, Arg.var dimEnd, ())) fun cS =>
  .jnz (Arg.var cS.fst) (.ret (Arg.imm 0, ()))
    (.let_ (Op.mk (.add i64) (Arg.var workPtr, Arg.imm 112, ())) fun p112 =>
     .load i64 (Arg.var p112.fst) fun swl =>
     .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lrat_check_bytes"
       (Arg.var dimPtr, Arg.var dimLen, Arg.var lratPtr, Arg.var lratLen,
        Arg.var scr, Arg.var swl, ()) fun rL => .ret (Arg.var rL.fst, ()))

private theorem wp_lrat_final_check {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hSkip : Γ.Has "sc_lrat_skip_ws_comments" scLratSkipWsCommentsSpec)
    (hLrat : Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes dimBytes lratBytes : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)}
    {litMap : Array LitMapEntry} {step : DecodedStep} {cnfAcc : CNF Nat}
    {mv nc curIdx stepIdx : Nat} {rest0 : List UInt8}
    {auxBase lmOff nLits dimOff dimLen lratOff lratLen dimPtr dimEnd lratPtr scr : BitVec 64}
    {R : Mem 64 → Prop}
    (hcert : decodeCertBytes? certBytes = some cert) (hstepAt : cert.steps[stepIdx]? = some step)
    (hopcEq : step.hdr.opc = StepOp.subLrat.toUInt16)
    (hscopes0 : activeScopesAt cert stepIdx = [])
    (hroute : routeAuxSubKind step.hdr.opc step.hdr.flags = some .lrat)
    (hargsEq : step.subLratArgs? =
      some ⟨lmOff.toNat, nLits.toNat, dimOff.toNat, dimLen.toNat, lratOff.toNat, lratLen.toNat⟩)
    (habEq : auxBase.toNat = cert.hdr.layout.auxOff)
    (hdimAuxLe : dimOff.toNat + dimLen.toNat ≤ cert.hdr.auxBytes.toNat)
    (hdimEnd : cert.hdr.layout.auxOff + dimOff.toNat + dimLen.toNat ≤ certBytes.length)
    (hlratEnd : cert.hdr.layout.auxOff + lratOff.toNat + lratLen.toNat ≤ certBytes.length)
    (hdisjDL : dimOff.toNat + dimLen.toNat ≤ lratOff.toNat ∨
      lratOff.toNat + lratLen.toNat ≤ dimOff.toNat)
    (hclen60 : certBytes.length < 2 ^ 60)
    (hdimDef : dimBytes = sliceBytes certBytes (cert.hdr.layout.auxOff + dimOff.toNat) dimLen.toNat)
    (hlratDef : lratBytes =
      sliceBytes certBytes (cert.hdr.layout.auxOff + lratOff.toNat) lratLen.toNat)
    (hdimPtrDef : dimPtr = st.certPtr + auxBase + dimOff)
    (hdimEndEq : dimEnd = dimPtr + BitVec.ofNat 64 dimBytes.length)
    (hlratPtrDef : lratPtr = st.certPtr + auxBase + lratOff)
    (hscrDef : scr = st.workPtr + st.subWorkOff)
    (hdimBLen : dimBytes.length = dimLen.toNat) (hlratBLen : lratBytes.length = lratLen.toNat)
    (hdimFit : dimPtr.toNat + dimBytes.length < 2 ^ 64)
    (hlratFit : lratPtr.toNat + lratBytes.length < 2 ^ 64)
    (hscrFit : scr.toNat + st.subWorkLen.toNat < 2 ^ 64)
    (hcurLe : curIdx ≤ dimBytes.length) (hphDim : parseHeader dimBytes = some (mv, nc, rest0))
    (hpc0 : parseClauses mv nc CNF.empty rest0 = parseClauses mv 0 cnfAcc (dimBytes.drop curIdx))
    (hcnfOk : ∀ (M : Model (dagToSig (extendDag prob cert))), EvalProbInExt prob cert M →
      (∀ k < stepIdx,
        let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 →
        evalBoolNode (extendDag prob cert) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ∀ cl ∈ cnfAcc.clauses.toList,
        ∃ l ∈ cl.literals, dimacsLitHolds (extendDag prob cert) M (defaultVarEnv M) litMap l)
    (hmCBack : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) ml)
    (hQ : ∀ (rc : BitVec 64) (litMapWs' : List (BitVec 32)) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → litMapWs'.length = litMapWs.length →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs' ⋆ R) m' →
      (rc = 1#64 →
        (∃ (step : DecodedStep) (args : SubLratArgs) (cnf : CNF Nat),
          cert.steps[stepIdx]? = some step ∧
          routeAuxSubKind step.hdr.opc step.hdr.flags = some .lrat ∧
          step.subLratArgs? = some args ∧
          parseDimacs (sliceBytes cert.aux args.dimacsOff args.dimacsLen) = some cnf ∧
          cnf.Unsat) ∧
        StepRefutesProb prob cert factTerms stepIdx) → Q (rc, ()) m') :
    wp Γ Q X (lratFinalCheckExpr st.workPtr (dimPtr + BitVec.ofNat 64 curIdx)
      dimPtr dimEnd dimLen lratPtr lratLen scr) ml := by
  have hret0 : Q (0#64, ()) ml :=
    hQ 0#64 litMapWs ml (Or.inl rfl) rfl hmCBack (fun hc => absurd hc (by decide))
  have hdimSlice := bytes_split_sliceBytes st.certPtr certBytes
    (cert.hdr.layout.auxOff + dimOff.toNat) dimLen.toNat hdimEnd (by omega)
  have hdimPtrEq := lrat_ptr_add2 st.certPtr auxBase dimOff habEq
  have hdimC : ∃ Rd, (bytes dimPtr dimBytes ⋆ Rd) ml := by
    have h1 : (bytes st.certPtr certBytes ⋆ (SundanceStateAt st.workPtr st ⋆
        bytes st.probPtr probBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
        array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) ml := by
      unfold CheckMem at hmCBack; framecalc using hmCBack
    rw [hdimSlice, hdimPtrEq, ← hdimPtrDef, ← hdimDef] at h1
    exact ⟨_, by framecalc using h1⟩
  obtain ⟨_, hdimCM⟩ := hdimC
  refine wp_lrat_skip_ws_at hSkip hdimCM hdimFit hcurLe rfl hdimEndEq
    fun endIdx _ hendLe hskipEnd => ?_
  refine wp_let_cmp_ne_ret0 hret0 fun hendEq => ?_
  have hendIdx : endIdx = dimBytes.length := by
    have h := congrArg BitVec.toNat hendEq
    rw [hdimEndEq,
        bv64_add_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        bv64_add_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  subst hendIdx
  have hparseDim : parseDimacs dimBytes = some cnfAcc := by
    unfold parseDimacs
    simp only [hphDim, Option.bind_eq_bind, Option.bind_some]
    rw [hpc0, parseClauses_done (by rw [← hskipEnd, List.drop_length])]
  obtain ⟨_, _, _, _, _, ⟨_, hc112C⟩⟩ :=
    sundanceStateAt_fields (m := ml) (by unfold CheckMem at hmCBack; framecalc using hmCBack)
  refine wp_load_cell64_off hc112C ?_
  obtain ⟨Fdl, hsplitDL⟩ := bytes_split_two_disjoint st.certPtr certBytes
    (cert.hdr.layout.auxOff + dimOff.toNat) dimLen.toNat
    (cert.hdr.layout.auxOff + lratOff.toNat) lratLen.toNat
    hdimEnd hlratEnd
    (by rcases hdisjDL with h | h <;> first | (left; omega) | (right; omega)) (by omega)
  have hlratPtrEq := lrat_ptr_add2 st.certPtr auxBase lratOff habEq
  rw [hdimPtrEq, hlratPtrEq, ← hdimPtrDef, ← hlratPtrDef, ← hdimDef, ← hlratDef] at hsplitDL
  let Rfix : Mem 64 → Prop := SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
    array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
    array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R
  have hmLratCall : (bytes dimPtr dimBytes ⋆ bytes lratPtr lratBytes ⋆
      region scr st.subWorkLen.toNat ⋆ (Fdl ⋆ Rfix)) ml := by
    unfold CheckMem at hmCBack; rw [hsplitDL] at hmCBack; rw [hscrDef]; dsimp only [Rfix]
    framecalc using hmCBack
  refine wp_lrat_check_bytes_at hLrat hmLratCall
    (by rw [hdimBLen, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    (by rw [hlratBLen, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    hdimFit hlratFit hscrFit fun rc mF hrcDef hmF => ?_
  dsimp only; simp only [wp]
  have hmFinal : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mF := by
    unfold CheckMem; rw [hsplitDL]; rw [hscrDef] at hmF; dsimp only [Rfix] at hmF
    framecalc using hmF
  have h01 : rc = 0#64 ∨ rc = 1#64 := by
    rw [hrcDef]; cases runLratCheckBytes dimBytes lratBytes st.subWorkLen.toNat <;> simp
  refine hQ rc litMapWs mF h01 rfl hmFinal fun hrc1 => ?_
  have hrunTrue : runLratCheckBytes dimBytes lratBytes st.subWorkLen.toNat = true := by
    rw [hrcDef] at hrc1
    cases h : runLratCheckBytes dimBytes lratBytes st.subWorkLen.toNat
    · rw [h] at hrc1; simp at hrc1
    · rfl
  obtain ⟨cnf', hparse', hunsat'⟩ := runLratCheckBytes_sound hrunTrue
  have hcnfEq : cnfAcc = cnf' := Option.some.inj (hparseDim.symm.trans hparse')
  subst hcnfEq
  have hdimAux : sliceBytes cert.aux dimOff.toNat dimLen.toNat = dimBytes := by
    have hauxEq : cert.aux = sliceBytes certBytes cert.hdr.layout.auxOff cert.hdr.auxBytes.toNat :=
      (decodeCertBytes?_elim hcert).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hauxEq, hdimDef]
    simp only [sliceBytes, List.drop_take, List.drop_drop, List.take_take]
    rw [Nat.min_eq_left (by omega)]
  refine ⟨⟨step, ⟨lmOff.toNat, nLits.toNat, dimOff.toNat, dimLen.toNat,
    lratOff.toNat, lratLen.toNat⟩, cnfAcc, hstepAt, hroute, hargsEq,
    by rw [hdimAux]; exact hparseDim, hunsat'⟩,
    ⟨step, hstepAt, hopcEq, hscopes0, fun M hM hF => ?_⟩⟩
  exact (subLrat_of_check M (defaultVarEnv M) hparseDim hrunTrue (hcnfOk M hM hF)).2

private theorem wp_lrat_prem_step {Γ : Env} {Q : Post [i64]} {X : XPost} {mS : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hEntails : Γ.Has "sc_lrat_formula_entails_cl" scLratFormulaEntailsClSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes lmBytes : List UInt8}
    {factTerms : List (BitVec 32)} {clWsP : List (BitVec 64)}
    {litMap : Array LitMapEntry} {step : DecodedStep} {cl : CNF.Clause Nat}
    {stepIdx nClNat : Nat}
    {soff nodeOff poolOff lmPtr scr o0p nLits pBv entBv : BitVec 64}
    {Rrest : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hcdag : CertDagWf prob cert) (hnpn : st.nProbNodes.toNat = prob.nodes.size)
    (hstepLt : stepIdx < cert.steps.size) (hstepAt : cert.steps[stepIdx]? = some step)
    (hftLen : factTerms.length = cert.steps.size) (hsteps30 : cert.steps.size < 2 ^ 30)
    (hclen60 : certBytes.length < 2 ^ 60)
    (hsoffEq : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hswEnd : cert.hdr.layout.stepOff + 4 * (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx +
      4 + step.hdr.nPrem.toNat + step.hdr.nArg.toNat) ≤ certBytes.length)
    (hpremW : ∀ j < step.hdr.nPrem.toNat,
      step.prems[j]? = some (rd32Bs certBytes (cert.hdr.layout.stepOff +
        (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 4 + j) * 4)))
    (hpLt : pBv.toNat < step.hdr.nPrem.toNat)
    (hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpoEq : poolOff.toNat = prob.hdr.layout.poolOff)
    (hlmBLen : lmBytes.length = 8 * nLits.toNat) (hnlMax : nLits.toNat ≤ 0x4000000)
    (hdecLm : decodeLitMap? lmBytes 0 nLits.toNat = some litMap)
    (huniqLm : LitMapVarsUnique litMap)
    (hnClBvNat : o0p.toNat = nClNat) (hnClLe : nClNat ≤ clWsP.length)
    (hclWsP61 : clWsP.length < 2 ^ 61)
    (hclLits : cl.literals = (clWsP.take nClNat).map fun (code : BitVec 64) =>
      ((code >>> (1 : Nat)).toNat, (code &&& 1#64) == 0#64))
    (hcbS : ∃ R1, (bytes st.certPtr certBytes ⋆ R1) mS)
    (hfactS : ∃ R2, (array (t := i32) (st.workPtr + st.factOff) factTerms ⋆ R2) mS)
    (hc48S : ∃ R3, (cell64 (st.workPtr + 48#64) st.nProbNodes ⋆ R3) mS)
    (hmEnt : (bytes st.probPtr probBytes ⋆ bytes lmPtr lmBytes ⋆
      array (t := i64) (scr + 96#64) [scr + 128#64, o0p, nLits] ⋆
      array (t := i64) (scr + 128#64) clWsP ⋆ Rrest) mS)
    (hent01 : entBv = 0#64 ∨ entBv = 1#64)
    (hentOk : entBv = 1#64 →
      ∀ (M : Model (dagToSig (extendDag prob cert))), EvalProbInExt prob cert M →
        (∀ j < stepIdx,
          let raw := factTerms.getD j 0xFFFFFFFF#32
          raw ≠ 0xFFFFFFFF#32 →
          evalBoolNode (extendDag prob cert) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
        ∃ l ∈ cl.literals, dimacsLitHolds (extendDag prob cert) M (defaultVarEnv M) litMap l)
    (hk : ∀ entN, (entN = 0#64 ∨ entN = 1#64) →
      (entN = 1#64 →
        ∀ (M : Model (dagToSig (extendDag prob cert))), EvalProbInExt prob cert M →
          (∀ j < stepIdx,
            let raw := factTerms.getD j 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 →
            evalBoolNode (extendDag prob cert) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ∃ l ∈ cl.literals, dimacsLitHolds (extendDag prob cert) M (defaultVarEnv M) litMap l) →
      wp Γ Q X (k (entN, ())) mS) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.imm 4, Arg.var pBv, ())) fun s =>
      .let_ (Op.mk (.mul i64) (Arg.var s.fst, Arg.imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var soff, Arg.var o.fst, ())) fun off =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
        (Arg.var st.certPtr, Arg.var off.fst, ()) fun pid =>
      .let_ (Op.mk (.mul i64) (Arg.var pid.fst, Arg.imm 4, ())) fun fo =>
      .let_ (Op.mk (.add i64) (Arg.var (st.workPtr + st.factOff), Arg.var fo.fst, ())) fun fp =>
      .load i32 (Arg.var fp.fst) fun raw =>
      .let_ (Op.mk (.zext 32 64) (Arg.var raw, ())) fun ftid =>
      .group (sig := [[i64]]) (fun _ => .cons k .nil) fun J =>
        .let_ (Op.mk (.cmp .ne i64 .bool (by decide))
          (Arg.var ftid.fst, Arg.imm 0xFFFFFFFF, ())) fun c1 =>
        .jnz (Arg.var c1.fst)
          (.let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 48, ())) fun p48 =>
           .load i64 (Arg.var p48.fst) fun npn =>
           .let_ (Op.mk (.cmp .ult i64 .bool (by decide))
             (Arg.var ftid.fst, Arg.var npn, ())) fun c2 =>
           .jnz (Arg.var c2.fst)
             (.group (sig := [[i64]])
               (fun _ => .cons (fun x => .jump J.fst (Arg.var x.fst, ())) .nil) fun J2 =>
               .let_ (Op.mk (.add i64) (Arg.var scr, Arg.imm 96, ())) fun p96 =>
               .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                 "sc_lrat_formula_entails_cl"
                 (Arg.var st.probPtr, Arg.var nodeOff, Arg.var poolOff,
                  Arg.var lmPtr, Arg.var p96.fst, Arg.var ftid.fst, ()) fun rE =>
               .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                 (Arg.var rE.fst, Arg.imm 1, ())) fun c3 =>
               .jnz (Arg.var c3.fst) (.jump J2.fst (Arg.imm 1, ()))
                 (.jump J2.fst (Arg.var entBv, ())))
             (.jump J.fst (Arg.var entBv, ())))
          (.jump J.fst (Arg.var entBv, ()))) mS := by
  obtain ⟨_, hcbM⟩ := hcbS
  obtain ⟨_, hfactM⟩ := hfactS
  obtain ⟨_, hc48M⟩ := hc48S
  have hpo : (soff + (4#64 + pBv) * 4#64).toNat = soff.toNat + 4 * (4 + pBv.toNat) := by
    have h4p : (4#64 + pBv).toNat = 4 + pBv.toNat := by
      rw [bv64_add_toNat_eq (by change 4 + pBv.toNat < _; omega)]; rfl
    have hm4 : ((4#64 + pBv) * 4#64).toNat = 4 * (4 + pBv.toNat) := by
      rw [bv64_mul_toNat_eq (by rw [h4p]; change _ * 4 < _; omega), h4p]
      change _ * 4 = _; omega
    rw [bv64_add_toNat_eq (by rw [hm4]; omega), hm4]
  refine wp_lrat_prem_off ?_; dsimp only
  refine wp_rd32_at hRd32 hcbM hclen60
    (by change (soff + (4#64 + pBv) * 4#64).toNat + 4 ≤ _; rw [hpo]; omega) ?_; dsimp only
  let pidBv := rd32Bv64 certBytes (soff + (4#64 + pBv) * 4#64).toNat
  have hpidAt : step.prems[pBv.toNat]? = some (UInt32.ofNat pidBv.toNat) := by
    have hpw := hpremW pBv.toNat hpLt
    have hpidE : pidBv.toNat = (rd32Bs certBytes (cert.hdr.layout.stepOff +
        (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 4 + pBv.toNat) * 4)).toNat := by
      dsimp only [pidBv]; rw [rd32Bv64_toNat, hpo, hsoffEq]; congr 2; omega
    rw [hpw]; congr 1; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change _ = pidBv.toNat % 2 ^ 32
    rw [Nat.mod_eq_of_lt (by rw [hpidE]; exact UInt32.toNat_lt_size _), hpidE]; rfl
  have hpidLt : pidBv.toNat < stepIdx := by
    have hmem : UInt32.ofNat pidBv.toNat ∈ step.prems.toList :=
      Array.mem_toList_iff.mpr (Array.mem_of_getElem? hpidAt)
    have hwfP := (hcdag.2.2.1 stepIdx hstepLt step hstepAt).2.2 (UInt32.ofNat pidBv.toNat) hmem
    have h32 : (UInt32.ofNat pidBv.toNat).toNat = pidBv.toNat := by
      change pidBv.toNat % 2 ^ 32 = pidBv.toNat
      exact Nat.mod_eq_of_lt (by
        dsimp only [pidBv]; rw [rd32Bv64_toNat]; exact UInt32.toNat_lt_size _)
    omega
  refine wp_lrat_load_fact_u32 (by change pidBv.toNat < factTerms.length; omega)
    (by omega) hfactM ?_; dsimp only
  let raw32 := factTerms.getD pidBv.toNat 0xFFFFFFFF#32
  let ftidBv := BitVec.zeroExtend 64 raw32
  have hftidNat : ftidBv.toNat = raw32.toNat := by
    dsimp only [ftidBv]
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_trans raw32.isLt (by decide))]
  refine wp_join_grp1_bv
    (P := fun entN m' => m' = mS ∧ (entN = 0#64 ∨ entN = 1#64) ∧
      (entN = 1#64 →
        ∀ (M : Model (dagToSig (extendDag prob cert))), EvalProbInExt prob cert M →
          (∀ j < stepIdx,
            let raw := factTerms.getD j 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 →
            evalBoolNode (extendDag prob cert) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ∃ l ∈ cl.literals, dimacsLitHolds (extendDag prob cert) M (defaultVarEnv M) litMap l))
    (fun entN m' ⟨hm', h01N, hokN⟩ => by subst m'; exact hk entN h01N hokN) ?_
  rintro Jent hJent
  refine wp_let_cmp_ne_imm_split (fun hneNone => ?_) (fun _ => by
    simp only [wp]; exact hJent entBv mS ⟨rfl, hent01, hentOk⟩)
  refine wp_load_cell64_off hc48M ?_
  refine wp_let_cmp_ult_split (fun hftLt => ?_) (fun _ => by
    simp only [wp]; exact hJent entBv mS ⟨rfl, hent01, hentOk⟩)
  have hftLtN : ftidBv.toNat < prob.nodes.size := by rw [← hnpn]; exact hftLt
  refine wp_join_grp1_bv
    (P := fun entN m' => m' = mS ∧ (entN = 0#64 ∨ entN = 1#64) ∧
      (entN = 1#64 →
        ∀ (M : Model (dagToSig (extendDag prob cert))), EvalProbInExt prob cert M →
          (∀ j < stepIdx,
            let raw := factTerms.getD j 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 →
            evalBoolNode (extendDag prob cert) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ∃ l ∈ cl.literals, dimacsLitHolds (extendDag prob cert) M (defaultVarEnv M) litMap l))
    (fun entN m' h => by simp only [wp]; exact hJent entN m' h) ?_
  rintro Jent2 hJent2
  refine wp_let_add_imm_bv ?_; dsimp only
  refine wp_lrat_entails_at hEntails hmEnt hprob hwf hnoEq hpoEq hftLtN hlmBLen hnlMax
    hdecLm huniqLm (by omega) (by omega) fun rcE _ hokE => ?_
  refine wp_let_cmp_eq_imm_split (fun hrcE1 => ?_) (fun _ => by
    simp only [wp]; exact hJent2 entBv mS ⟨rfl, hent01, hentOk⟩)
  simp only [wp]
  refine hJent2 1#64 mS ⟨rfl, Or.inr rfl, fun _ M _ hF => ?_⟩
  have hrawNe : raw32 ≠ 0xFFFFFFFF#32 := fun h => hneNone (by
    have h' : factTerms.getD pidBv.toNat 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := h
    rw [h']; decide)
  have hfactH := hF pidBv.toNat hpidLt hrawNe
  have hEqId : UInt32.ofNat ftidBv.toNat = UInt32.ofBitVec raw32 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ftidBv.toNat % 2 ^ 32 = raw32.toNat
    rw [hftidNat, Nat.mod_eq_of_lt raw32.isLt]
  exact hokE hrcE1 cert hcdag M (defaultVarEnv M) cl (by rw [hnClBvNat]; exact hclLits)
    (by rw [hEqId]; exact hfactH)

theorem wp_lrat_lm_uniq_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {mem : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {st : SundanceStateView} {lmPtr nLits : BitVec 64} {lmBytes : List UInt8}
    {Rlm Rc48 : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hlmBLen : lmBytes.length = 8 * nLits.toNat) (hnlMax : nLits.toNat ≤ 0x4000000)
    (hlmBMem : (bytes lmPtr lmBytes ⋆ Rlm) mem)
    (hcell48 : (cell64 (st.workPtr + 48#64) st.nProbNodes ⋆ Rc48) mem)
    (hret0M : Q (0#64, ()) mem)
    (hk : (∀ a b, a < b → b < nLits.toNat → rd32Bs lmBytes (8 * a) ≠ rd32Bs lmBytes (8 * b)) →
      wp Γ Q X k mem) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun Ji => .cons (fun ⟨iBv, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var iBv, Arg.var nLits, ())) fun cI =>
        .jnz (Arg.var cI.fst)
          (.let_ (Op.mk (.mul i64) (Arg.var iBv, Arg.imm 8, ())) fun o1 =>
           .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
             (Arg.var lmPtr, Arg.var o1.fst, ()) fun v =>
           .let_ (Op.mk (.mul i64) (Arg.var iBv, Arg.imm 8, ())) fun o2 =>
           .let_ (Op.mk (.add i64) (Arg.var o2.fst, Arg.imm 4, ())) fun o24 =>
           .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
             (Arg.var lmPtr, Arg.var o24.fst, ()) fun tid =>
           .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var v.fst, Arg.imm 0, ())) fun cv0 =>
           .jnz (Arg.var cv0.fst) (.ret (Arg.imm 0, ()))
             (.let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 48, ())) fun p48 =>
              .load i64 (Arg.var p48.fst) fun npn =>
              .let_ (Op.mk (.cmp .uge i64 .bool (by decide))
                (Arg.var tid.fst, Arg.var npn, ())) fun ct =>
              .jnz (Arg.var ct.fst) (.ret (Arg.imm 0, ()))
                (.group (sig := [[i64]])
                  (fun Jj => .cons (fun ⟨jBv, ⟨⟩⟩ =>
                    .let_ (Op.mk (.cmp .ult i64 .bool (by decide))
                      (Arg.var jBv, Arg.var iBv, ())) fun cJ =>
                    .jnz (Arg.var cJ.fst)
                      (.let_ (Op.mk (.mul i64) (Arg.var jBv, Arg.imm 8, ())) fun oj =>
                       .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                         (Arg.var lmPtr, Arg.var oj.fst, ()) fun vj =>
                       .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                         (Arg.var vj.fst, Arg.var v.fst, ())) fun ceq =>
                       .jnz (Arg.var ceq.fst) (.ret (Arg.imm 0, ()))
                         (.let_ (Op.mk (.add i64) (Arg.var jBv, Arg.imm 1, ())) fun j1 =>
                          .jump Jj.fst (Arg.var j1.fst, ())))
                      (.let_ (Op.mk (.add i64) (Arg.var iBv, Arg.imm 1, ())) fun i1 =>
                       .jump Ji.fst (Arg.var i1.fst, ()))) .nil)
                  fun Jj => .jump Jj.fst (Arg.imm 0, ()))))
          k) .nil)
      fun Ji => .jump Ji.fst (Arg.imm 0, ())) mem := by
  refine wp_loop_inv (ts := [i64])
    (fun (iBv, ()) ml => ml = mem ∧ iBv.toNat ≤ nLits.toNat ∧
      ∀ a b, a < b → b < iBv.toNat → rd32Bs lmBytes (8 * a) ≠ rd32Bs lmBytes (8 * b))
    (fun (iBv, ()) _ => nLits.toNat - iBv.toNat)
    (by rintro Ji hJi; simp only [wp]
        exact hJi (0#64, ()) mem
          ⟨rfl, Nat.zero_le _, fun _ _ _ hb => absurd hb (Nat.not_lt_zero _)⟩)
    ?_
  rintro Ji ⟨iBv, ⟨⟩⟩ ml ⟨hmlI, hiLe, huniqI⟩ ihI
  subst ml; try dsimp only [Blocks.get]
  refine wp_let_cmp_ult_split (fun hiLt => ?_) (fun hiGe => ?_)
  · dsimp only at hiLt; change iBv.toNat < nLits.toNat at hiLt
    have hi8 : (iBv * 8#64).toNat = 8 * iBv.toNat := by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hi8_4 : (iBv * 8#64 + 4#64).toNat = 8 * iBv.toNat + 4 := by
      rw [bv64_add_toNat_eq (by rw [hi8]; change _ + 4 < _; omega), hi8]; rfl
    refine wp_lrat_mul8 ?_; dsimp only
    refine wp_rd32_at hRd32 hlmBMem (by omega)
      (by change (iBv * 8#64).toNat + 4 ≤ _; rw [hi8, hlmBLen]; omega) ?_; dsimp only
    refine wp_lrat_mul8 ?_; dsimp only
    refine wp_let_add_imm_rd32 hRd32 hlmBMem (by omega)
      (by change (iBv * 8#64 + 4#64).toNat + 4 ≤ _; rw [hi8_4, hlmBLen]; omega) ?_; dsimp only
    let vBv := rd32Bv64 lmBytes (iBv * 8#64).toNat
    refine wp_let_cmp_eq_imm_ret0 hret0M fun _ => ?_
    refine wp_load_cell64_off hcell48 ?_; refine wp_let_cmp_uge_ret0 hret0M fun _ => ?_
    refine wp_loop_inv (ts := [i64])
      (fun (jBv, ()) ml => ml = mem ∧ jBv.toNat ≤ iBv.toNat ∧
        ∀ a < jBv.toNat, rd32Bs lmBytes (8 * a) ≠ rd32Bs lmBytes (8 * iBv.toNat))
      (fun (jBv, ()) _ => iBv.toNat - jBv.toNat)
      (by rintro Jj hJj; simp only [wp]
          exact hJj (0#64, ()) mem ⟨rfl, Nat.zero_le _, fun _ ha => absurd ha (Nat.not_lt_zero _)⟩)
      ?_
    rintro Jj ⟨jBv, ⟨⟩⟩ ml ⟨hmlJ, hjLe, hneJ⟩ ihJ
    subst ml; try dsimp only [Blocks.get]
    refine wp_let_cmp_ult_split (fun hjLt => ?_) (fun hjGe => ?_)
    · dsimp only at hjLt; change jBv.toNat < iBv.toNat at hjLt
      have hj8 : (jBv * 8#64).toNat = 8 * jBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      refine wp_lrat_mul8 ?_; dsimp only
      refine wp_rd32_at hRd32 hlmBMem (by omega)
        (by change (jBv * 8#64).toNat + 4 ≤ _; rw [hj8, hlmBLen]; omega) ?_; dsimp only
      refine wp_let_cmp_eq_ret0 hret0M fun hneBv => ?_
      refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
      have hneU32 : rd32Bs lmBytes (8 * jBv.toNat) ≠ rd32Bs lmBytes (8 * iBv.toNat) := fun h =>
        hneBv (BitVec.eq_of_toNat_eq (by
          change (rd32Bv64 lmBytes (jBv * 8#64).toNat).toNat = vBv.toNat
          dsimp only [vBv]; rw [rd32Bv64_toNat, rd32Bv64_toNat, hj8, hi8, h]))
      have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 := bv64_toNat_add_one (by omega)
      refine ihJ (jBv + 1#64, ()) mem (by dsimp only; rw [hj1]; omega)
        ⟨rfl, by omega, fun a ha => ?_⟩
      rw [hj1] at ha
      by_cases hlt : a < jBv.toNat
      · exact hneJ a hlt
      · have : a = jBv.toNat := by omega
        subst this; exact hneU32
    · dsimp only at hjGe; change iBv.toNat ≤ jBv.toNat at hjGe
      refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
      have hi1 : (iBv + 1#64).toNat = iBv.toNat + 1 := bv64_toNat_add_one (by omega)
      refine ihI (iBv + 1#64, ()) mem (by dsimp only; rw [hi1]; omega)
        ⟨rfl, by omega, fun a b hab hb => ?_⟩
      rw [hi1] at hb
      by_cases hlt : b < iBv.toNat
      · exact huniqI a b hab hlt
      · have : b = iBv.toNat := by omega
        subst this; exact hneJ a (by omega)
  · dsimp only at hiGe; change nLits.toNat ≤ iBv.toNat at hiGe
    exact hk (fun a b hab hb => huniqI a b hab (by omega))

abbrev lratPremLoopExpr (st : SundanceStateView)
    (soff npBv nodeOff poolOff lmPtr scr factsP : BitVec 64) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .group (sig := [[i64, i64]])
    (fun Jp => .cons (fun ⟨entBv, pBv, ⟨⟩⟩ =>
      .group (sig := [[]])
        (fun _ => .cons (fun _ =>
          .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var entBv, Arg.imm 0, ())) fun ce =>
          .jnz (Arg.var ce.fst) (.ret (Arg.imm 0, ())) k) .nil)
        fun Jexit =>
          .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var pBv, Arg.var npBv, ())) fun cp =>
          .jnz (Arg.var cp.fst)
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide))
              (Arg.var entBv, Arg.imm 0, ())) fun ce0 =>
             .jnz (Arg.var ce0.fst)
               (.let_ (Op.mk (.add i64) (Arg.imm 4, Arg.var pBv, ())) fun s =>
                .let_ (Op.mk (.mul i64) (Arg.var s.fst, Arg.imm 4, ())) fun o =>
                .let_ (Op.mk (.add i64) (Arg.var soff, Arg.var o.fst, ())) fun off =>
                .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                  (Arg.var st.certPtr, Arg.var off.fst, ()) fun pid =>
                .let_ (Op.mk (.mul i64) (Arg.var pid.fst, Arg.imm 4, ())) fun fo =>
                .let_ (Op.mk (.add i64)
                  (Arg.var factsP, Arg.var fo.fst, ())) fun fp =>
                .load i32 (Arg.var fp.fst) fun raw =>
                .let_ (Op.mk (.zext 32 64) (Arg.var raw, ())) fun ftid =>
                .group (sig := [[i64]])
                  (fun _ => .cons (fun entN =>
                    .let_ (Op.mk (.add i64) (Arg.var pBv, Arg.imm 1, ())) fun p1 =>
                    .jump Jp.fst (Arg.var entN.fst, Arg.var p1.fst, ())) .nil)
                  fun J =>
                    .let_ (Op.mk (.cmp .ne i64 .bool (by decide))
                      (Arg.var ftid.fst, Arg.imm 0xFFFFFFFF, ())) fun c1 =>
                    .jnz (Arg.var c1.fst)
                      (.let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 48, ())) fun p48 =>
                       .load i64 (Arg.var p48.fst) fun npn =>
                       .let_ (Op.mk (.cmp .ult i64 .bool (by decide))
                         (Arg.var ftid.fst, Arg.var npn, ())) fun c2 =>
                       .jnz (Arg.var c2.fst)
                         (.group (sig := [[i64]])
                           (fun _ => .cons (fun x => .jump J.fst (Arg.var x.fst, ())) .nil)
                           fun J2 =>
                           .let_ (Op.mk (.add i64) (Arg.var scr, Arg.imm 96, ())) fun p96 =>
                           .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                             "sc_lrat_formula_entails_cl"
                             (Arg.var st.probPtr, Arg.var nodeOff, Arg.var poolOff,
                              Arg.var lmPtr, Arg.var p96.fst, Arg.var ftid.fst, ()) fun rE =>
                           .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                             (Arg.var rE.fst, Arg.imm 1, ())) fun c3 =>
                           .jnz (Arg.var c3.fst) (.jump J2.fst (Arg.imm 1, ()))
                             (.jump J2.fst (Arg.var entBv, ())))
                         (.jump J.fst (Arg.var entBv, ())))
                      (.jump J.fst (Arg.var entBv, ())))
               (.jump Jexit.fst ()))
            (.jump Jexit.fst ())) .nil)
    fun Jp => .jump Jp.fst (Arg.imm 0, Arg.imm 0, ())

private theorem wp_lrat_prem_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {mS : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hEntails : Γ.Has "sc_lrat_formula_entails_cl" scLratFormulaEntailsClSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes lmBytes : List UInt8}
    {factTerms : List (BitVec 32)} {clWsP : List (BitVec 64)}
    {litMap : Array LitMapEntry} {step : DecodedStep} {cl : CNF.Clause Nat}
    {stepIdx nClNat : Nat}
    {soff npBv nodeOff poolOff lmPtr scr o0p nLits : BitVec 64}
    {Rrest : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hcdag : CertDagWf prob cert) (hnpn : st.nProbNodes.toNat = prob.nodes.size)
    (hstepLt : stepIdx < cert.steps.size) (hstepAt : cert.steps[stepIdx]? = some step)
    (hftLen : factTerms.length = cert.steps.size) (hsteps30 : cert.steps.size < 2 ^ 30)
    (hclen60 : certBytes.length < 2 ^ 60)
    (hsoffEq : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hswEnd : cert.hdr.layout.stepOff + 4 * (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx +
      4 + step.hdr.nPrem.toNat + step.hdr.nArg.toNat) ≤ certBytes.length)
    (hnpE : npBv.toNat = step.hdr.nPrem.toNat)
    (hpremW : ∀ j < step.hdr.nPrem.toNat,
      step.prems[j]? = some (rd32Bs certBytes (cert.hdr.layout.stepOff +
        (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 4 + j) * 4)))
    (hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpoEq : poolOff.toNat = prob.hdr.layout.poolOff)
    (hlmBLen : lmBytes.length = 8 * nLits.toNat) (hnlMax : nLits.toNat ≤ 0x4000000)
    (hdecLm : decodeLitMap? lmBytes 0 nLits.toNat = some litMap)
    (huniqLm : LitMapVarsUnique litMap)
    (hnClBvNat : o0p.toNat = nClNat) (hnClLe : nClNat ≤ clWsP.length)
    (hclWsP61 : clWsP.length < 2 ^ 61)
    (hclLits : cl.literals = (clWsP.take nClNat).map fun (code : BitVec 64) =>
      ((code >>> (1 : Nat)).toNat, (code &&& 1#64) == 0#64))
    (hcbS : ∃ R1, (bytes st.certPtr certBytes ⋆ R1) mS)
    (hfactS : ∃ R2, (array (t := i32) (st.workPtr + st.factOff) factTerms ⋆ R2) mS)
    (hc48S : ∃ R3, (cell64 (st.workPtr + 48#64) st.nProbNodes ⋆ R3) mS)
    (hmEnt : (bytes st.probPtr probBytes ⋆ bytes lmPtr lmBytes ⋆
      array (t := i64) (scr + 96#64) [scr + 128#64, o0p, nLits] ⋆
      array (t := i64) (scr + 128#64) clWsP ⋆ Rrest) mS)
    (hret0S : Q (0#64, ()) mS)
    (hk : (∀ (M : Model (dagToSig (extendDag prob cert))), EvalProbInExt prob cert M →
        (∀ j < stepIdx,
          let raw := factTerms.getD j 0xFFFFFFFF#32
          raw ≠ 0xFFFFFFFF#32 →
          evalBoolNode (extendDag prob cert) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
        ∃ l ∈ cl.literals, dimacsLitHolds (extendDag prob cert) M (defaultVarEnv M) litMap l) →
      wp Γ Q X k mS) :
    wp Γ Q X (lratPremLoopExpr st soff npBv nodeOff poolOff lmPtr scr
      (st.workPtr + st.factOff) k) mS := by
  refine wp_loop_inv (ts := [i64, i64])
    (fun (entBv, pBv, ()) mlP =>
      mlP = mS ∧ pBv.toNat ≤ npBv.toNat ∧ (entBv = 0#64 ∨ entBv = 1#64) ∧
      (entBv = 1#64 →
        ∀ (M : Model (dagToSig (extendDag prob cert))), EvalProbInExt prob cert M →
          (∀ j < stepIdx,
            let raw := factTerms.getD j 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 →
            evalBoolNode (extendDag prob cert) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ∃ l ∈ cl.literals, dimacsLitHolds (extendDag prob cert) M (defaultVarEnv M) litMap l))
    (fun (_, pBv, ()) _ => npBv.toNat - pBv.toNat)
    (by rintro Jp hJp; simp only [wp]
        exact hJp (0#64, 0#64, ()) mS ⟨rfl, Nat.zero_le _, Or.inl rfl,
          fun h => absurd h (by decide)⟩) ?_
  rintro Jp ⟨entBv, pBv, ⟨⟩⟩ mlP ⟨hmlP, hpLe, hent01, hentOk⟩ ihP
  subst mlP; try dsimp only [Blocks.get]
  refine wp_join_grp0_bv (P := fun m' => m' = mS)
    (fun m' hm' => by
      subst m'
      refine wp_let_cmp_eq_imm_ret0 hret0S fun hentNe0 => ?_
      exact hk (hentOk (hent01.resolve_left hentNe0))) ?_
  rintro Jexit hJexit
  refine wp_let_cmp_ult_split (fun hpLt => ?_) (fun _ => by simp only [wp]; exact hJexit mS rfl)
  refine wp_let_cmp_eq_imm_split (fun _ => ?_) (fun _ => by simp only [wp]; exact hJexit mS rfl)
  dsimp only at hpLt; change pBv.toNat < npBv.toNat at hpLt
  refine wp_lrat_prem_step hRd32 hEntails hprob hwf hcdag hnpn hstepLt hstepAt hftLen hsteps30
    hclen60 hsoffEq hswEnd hpremW (by rw [← hnpE]; exact hpLt) hnoEq hpoEq hlmBLen hnlMax hdecLm
    huniqLm hnClBvNat hnClLe hclWsP61 hclLits hcbS hfactS hc48S hmEnt hent01 hentOk
    fun entN h01N hokN => ?_
  refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
  have hp1 : (pBv + 1#64).toNat = pBv.toNat + 1 := bv64_toNat_add_one (by omega)
  exact ihP (entN, pBv + 1#64, ()) mS (by dsimp only; rw [hp1]; omega) ⟨rfl, by omega, h01N, hokN⟩

abbrev lratClauseLoopExpr (st : SundanceStateView)
    (soff npBv nLits lmPtr dimPtr dimEnd dimLen lratPtr lratLen scr outP infoP clBufP factsP
      mvBv ncBv cur0Bv clCapBv nodeOff poolOff : BitVec 64) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i64]])
    (fun Jcl => .cons (fun ⟨curBv, ciBv, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var ciBv, Arg.var ncBv, ())) fun cCi =>
      .jnz (Arg.var cCi.fst)
        (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_lrat_parse_clause"
           (Arg.var curBv, Arg.var dimEnd, Arg.var mvBv, Arg.var clBufP,
            Arg.var clCapBv, Arg.var outP, ()) fun rP =>
         .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rP.fst, Arg.imm 0, ())) fun cP =>
         .jnz (Arg.var cP.fst) (.ret (Arg.imm 0, ()))
           (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun i0p =>
            .let_ (Op.mk (.mul i64) (Arg.var i0p.fst, Arg.imm 8, ())) fun o0p =>
            .let_ (Op.mk (.add i64) (Arg.var outP, Arg.var o0p.fst, ())) fun p0p =>
            .load i64 (Arg.var p0p.fst) fun nClBv =>
            .let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun i1p =>
            .let_ (Op.mk (.mul i64) (Arg.var i1p.fst, Arg.imm 8, ())) fun o1p =>
            .let_ (Op.mk (.add i64) (Arg.var outP, Arg.var o1p.fst, ())) fun p1p =>
            .load i64 (Arg.var p1p.fst) fun nxtCurBv =>
            .let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun j0 =>
            .let_ (Op.mk (.mul i64) (Arg.var j0.fst, Arg.imm 8, ())) fun jo0 =>
            .let_ (Op.mk (.add i64) (Arg.var infoP, Arg.var jo0.fst, ())) fun jp0 =>
            .store (t := i64) (Arg.var clBufP) (Arg.var jp0.fst)
              (.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun j1 =>
               .let_ (Op.mk (.mul i64) (Arg.var j1.fst, Arg.imm 8, ())) fun jo1 =>
               .let_ (Op.mk (.add i64) (Arg.var infoP, Arg.var jo1.fst, ())) fun jp1 =>
               .store (t := i64) (Arg.var nClBv) (Arg.var jp1.fst)
                 (.let_ (Op.mk (.sext 32 64) (Arg.imm 2, ())) fun j2 =>
                  .let_ (Op.mk (.mul i64) (Arg.var j2.fst, Arg.imm 8, ())) fun jo2 =>
                  .let_ (Op.mk (.add i64) (Arg.var infoP, Arg.var jo2.fst, ())) fun jp2 =>
                  .store (t := i64) (Arg.var nLits) (Arg.var jp2.fst)
                    (lratPremLoopExpr st soff npBv nodeOff poolOff lmPtr scr factsP
                      (.let_ (Op.mk (.add i64) (Arg.var ciBv, Arg.imm 1, ())) fun ci1 =>
                       .jump Jcl.fst (Arg.var nxtCurBv, Arg.var ci1.fst, ())))))))
        (lratFinalCheckExpr st.workPtr curBv dimPtr dimEnd dimLen lratPtr lratLen scr)) .nil)
    fun Jcl => .jump Jcl.fst (Arg.var cur0Bv, Arg.imm 0, ())

private theorem wp_lrat_clause_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {mH : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hSkip : Γ.Has "sc_lrat_skip_ws_comments" scLratSkipWsCommentsSpec)
    (hParseCl : Γ.Has "sc_lrat_parse_clause" scLratParseClauseSpec)
    (hEntails : Γ.Has "sc_lrat_formula_entails_cl" scLratFormulaEntailsClSpec)
    (hLrat : Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes lmBytes dimBytes lratBytes rest0 : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)}
    {hdrWs clWs0 : List (BitVec 64)} {litMap : Array LitMapEntry} {step : DecodedStep}
    {stepIdx mv nc : Nat}
    {auxBase soff npBv lmOff nLits dimOff dimLen lratOff lratLen lmPtr dimPtr dimEnd lratPtr
      scr mvBv ncBv cur0Bv clCapBv nodeOff poolOff o0 o1 i0 i1 i2 : BitVec 64}
    {R RemScr Rfix RdimRest : Mem 64 → Prop}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hcert : decodeCertBytes? certBytes = some cert) (hcdag : CertDagWf prob cert)
    (hnpn : st.nProbNodes.toNat = prob.nodes.size)
    (hstepLt : stepIdx < cert.steps.size) (hstepAt : cert.steps[stepIdx]? = some step)
    (hopcEq : step.hdr.opc = StepOp.subLrat.toUInt16)
    (hscopes0 : activeScopesAt cert stepIdx = [])
    (hroute : routeAuxSubKind step.hdr.opc step.hdr.flags = some .lrat)
    (hargsEq : step.subLratArgs? =
      some ⟨lmOff.toNat, nLits.toNat, dimOff.toNat, dimLen.toNat, lratOff.toNat, lratLen.toNat⟩)
    (hftLen : factTerms.length = cert.steps.size) (hsteps30 : cert.steps.size < 2 ^ 30)
    (hclen60 : certBytes.length < 2 ^ 60)
    (habEq : auxBase.toNat = cert.hdr.layout.auxOff)
    (hsoffEq : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hswEnd : cert.hdr.layout.stepOff + 4 * (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx +
      4 + step.hdr.nPrem.toNat + step.hdr.nArg.toNat) ≤ certBytes.length)
    (hnpE : npBv.toNat = step.hdr.nPrem.toNat)
    (hpremW : ∀ j < step.hdr.nPrem.toNat,
      step.prems[j]? = some (rd32Bs certBytes (cert.hdr.layout.stepOff +
        (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 4 + j) * 4)))
    (hdimAuxLe : dimOff.toNat + dimLen.toNat ≤ cert.hdr.auxBytes.toNat)
    (hdimEndB : cert.hdr.layout.auxOff + dimOff.toNat + dimLen.toNat ≤ certBytes.length)
    (hlratEndB : cert.hdr.layout.auxOff + lratOff.toNat + lratLen.toNat ≤ certBytes.length)
    (hdisjDL : dimOff.toNat + dimLen.toNat ≤ lratOff.toNat ∨
      lratOff.toNat + lratLen.toNat ≤ dimOff.toNat)
    (hdimDef : dimBytes = sliceBytes certBytes (cert.hdr.layout.auxOff + dimOff.toNat) dimLen.toNat)
    (hlratDef : lratBytes =
      sliceBytes certBytes (cert.hdr.layout.auxOff + lratOff.toNat) lratLen.toNat)
    (hdimPtrDef : dimPtr = st.certPtr + auxBase + dimOff)
    (hdimEndEq : dimEnd = dimPtr + BitVec.ofNat 64 dimBytes.length)
    (hlratPtrDef : lratPtr = st.certPtr + auxBase + lratOff)
    (hscrDef : scr = st.workPtr + st.subWorkOff)
    (hdimBLen : dimBytes.length = dimLen.toNat) (hlratBLen : lratBytes.length = lratLen.toNat)
    (hdimFit : dimPtr.toNat + dimBytes.length < 2 ^ 64)
    (hlratFit : lratPtr.toNat + lratBytes.length < 2 ^ 64)
    (hscrFit : scr.toNat + st.subWorkLen.toNat < 2 ^ 64)
    (hswGe256 : 256 ≤ st.subWorkLen.toNat)
    (hlmBLen : lmBytes.length = 8 * nLits.toNat) (hnlMax : nLits.toNat ≤ 0x4000000)
    (hdecLm : decodeLitMap? lmBytes 0 nLits.toNat = some litMap)
    (huniqLm : LitMapVarsUnique litMap)
    (hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpoEq : poolOff.toNat = prob.hdr.layout.poolOff)
    (hphDim : parseHeader dimBytes = some (mv, nc, rest0))
    (hmvB : mv < dimacsBound)
    (hrest0Eq : rest0 = dimBytes.drop (dimBytes.length - rest0.length))
    (hrest0Le : rest0.length ≤ dimBytes.length)
    (hmvNat : mvBv.toNat = mv) (hncNat : ncBv.toNat = nc)
    (hcur0Def : cur0Bv = dimPtr + BitVec.ofNat 64 (dimBytes.length - rest0.length))
    (hcapE : clCapBv.toNat = (st.subWorkLen.toNat - 128) / 8)
    (hcl0L : clWs0.length = (st.subWorkLen.toNat - 128) / 8)
    (hcertDimEq : bytes st.certPtr certBytes = (bytes dimPtr dimBytes ⋆ RdimRest))
    (hcertLmSplit : ∃ RlmR, bytes st.certPtr certBytes = (bytes lmPtr lmBytes ⋆ RlmR))
    (hRfixEq : Rfix = (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
      array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R))
    (hmH1Full : (bytes st.certPtr certBytes ⋆ array (t := i64) scr hdrWs ⋆
      array (t := i64) (scr + 80#64) [o0, o1] ⋆
      array (t := i64) (scr + 96#64) [i0, i1, i2] ⋆
      array (t := i64) (scr + 128#64) clWs0 ⋆ RemScr ⋆ Rfix) mH)
    (hmHdrBack : ∀ o0' o1' i0' i1' i2' clWs' m',
      clWs'.length = (st.subWorkLen.toNat - 128) / 8 →
      (bytes st.certPtr certBytes ⋆ array (t := i64) scr hdrWs ⋆
       array (t := i64) (scr + 80#64) [o0', o1'] ⋆
       array (t := i64) (scr + 96#64) [i0', i1', i2'] ⋆
       array (t := i64) (scr + 128#64) clWs' ⋆ RemScr ⋆ Rfix) m' →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (litMapWs' : List (BitVec 32)) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → litMapWs'.length = litMapWs.length →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs' ⋆ R) m' →
      (rc = 1#64 →
        (∃ (step : DecodedStep) (args : SubLratArgs) (cnf : CNF Nat),
          cert.steps[stepIdx]? = some step ∧
          routeAuxSubKind step.hdr.opc step.hdr.flags = some .lrat ∧
          step.subLratArgs? = some args ∧
          parseDimacs (sliceBytes cert.aux args.dimacsOff args.dimacsLen) = some cnf ∧
          cnf.Unsat) ∧
        StepRefutesProb prob cert factTerms stepIdx) → Q (rc, ()) m') :
    wp Γ Q X (lratClauseLoopExpr st soff npBv nLits lmPtr dimPtr dimEnd dimLen lratPtr lratLen
      scr (scr + 80) (scr + 96) (scr + 128) (st.workPtr + st.factOff)
      mvBv ncBv cur0Bv clCapBv nodeOff poolOff) mH := by
  have hret0 : ∀ m', (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      Q (0#64, ()) m' := fun m' hm' =>
    hQ 0#64 litMapWs m' (Or.inl rfl) rfl hm' (fun hc => absurd hc (by decide))
  refine wp_loop_inv (ts := [i64, i64])
    (fun (curBv, ciBv, ()) ml =>
      ciBv.toNat ≤ nc ∧
      ∃ (curIdx : Nat) (cnfAcc : CNF Nat) (o0c o1c i0c i1c i2c : BitVec 64)
        (clWsC : List (BitVec 64)),
        curIdx ≤ dimBytes.length ∧ curBv = dimPtr + BitVec.ofNat 64 curIdx ∧
        clWsC.length = (st.subWorkLen.toNat - 128) / 8 ∧
        (bytes st.certPtr certBytes ⋆ array (t := i64) scr hdrWs ⋆
         array (t := i64) (scr + 80#64) [o0c, o1c] ⋆
         array (t := i64) (scr + 96#64) [i0c, i1c, i2c] ⋆
         array (t := i64) (scr + 128#64) clWsC ⋆ RemScr ⋆ Rfix) ml ∧
        parseClauses mv nc CNF.empty rest0 =
          parseClauses mv (nc - ciBv.toNat) cnfAcc (dimBytes.drop curIdx) ∧
        ∀ (M : Model (dagToSig (extendDag prob cert))), EvalProbInExt prob cert M →
          (∀ k < stepIdx,
            let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 →
            evalBoolNode (extendDag prob cert) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ∀ cl ∈ cnfAcc.clauses.toList,
            ∃ l ∈ cl.literals, dimacsLitHolds (extendDag prob cert) M (defaultVarEnv M) litMap l)
    (fun (_, ciBv, ()) _ => nc - ciBv.toNat)
    (by rintro Jcl hJcl; simp only [wp]
        exact hJcl (cur0Bv, 0#64, ()) mH ⟨Nat.zero_le _, dimBytes.length - rest0.length,
          CNF.empty, o0, o1, i0, i1, i2, clWs0, by omega, hcur0Def, hcl0L, hmH1Full,
          by rw [show (0#64).toNat = 0 from rfl, Nat.sub_zero, ← hrest0Eq],
          fun _ _ _ _ hmem => by simp [CNF.empty] at hmem⟩) ?_
  rintro Jcl ⟨curBv, ciBv, ⟨⟩⟩ ml ⟨hciLe, curIdx, cnfAcc, o0c, o1c, i0c, i1c, i2c, clWsC,
    hcurLe, hcurEq, hclCL, hmC, hpcEq, hcnfOk⟩ ihCl
  subst hcurEq; try dsimp only [Blocks.get]
  refine wp_let_cmp_ult_split (fun hciLt => ?_) (fun hciGe => ?_)
  · dsimp only at hciLt; rw [hncNat] at hciLt
    have hmParseCl : (bytes dimPtr dimBytes ⋆ array (t := i64) (scr + 128#64) clWsC ⋆
        array (t := i64) (scr + 80#64) [o0c, o1c] ⋆
        (RdimRest ⋆ array (t := i64) scr hdrWs ⋆
         array (t := i64) (scr + 96#64) [i0c, i1c, i2c] ⋆ RemScr ⋆ Rfix)) ml := by
      rw [hcertDimEq] at hmC; framecalc using hmC
    refine wp_lrat_parse_clause_at hParseCl hmParseCl hdimFit hcurLe rfl hdimEndEq
      (by rw [hcapE, hclCL]) (by omega) (by rw [hmvNat]; exact hmvB)
      fun rcP o0p o1p clWsP mP h01P hclPL hmP hparsePOk => ?_
    have hmPFull : (bytes st.certPtr certBytes ⋆ array (t := i64) scr hdrWs ⋆
        array (t := i64) (scr + 80#64) [o0p, o1p] ⋆
        array (t := i64) (scr + 96#64) [i0c, i1c, i2c] ⋆
        array (t := i64) (scr + 128#64) clWsP ⋆ RemScr ⋆ Rfix) mP := by
      rw [hcertDimEq]; framecalc using hmP
    have hret0P : Q (0#64, ()) mP :=
      hret0 mP (hmHdrBack o0p o1p i0c i1c i2c clWsP mP (by omega) hmPFull)
    refine wp_let_cmp_eq_imm_ret0 hret0P fun hrcPNe => ?_
    obtain ⟨nClNat, nextIdx, cl, hnxtGt, hnxtLe, hnClLe, ho0p, ho1p, hparseCl, hclLits⟩ :=
      hparsePOk (h01P.resolve_left hrcPNe)
    refine wp_lrat_load_out01 (m := mP) (by framecalc using hmPFull) ?_
    refine wp_lrat_store_info3 (m := mP) (by framecalc using hmPFull) fun mS hmS => ?_
    have hnClBvNat : o0p.toNat = nClNat := by
      rw [ho0p, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hret0S : Q (0#64, ()) mS :=
      hret0 mS (hmHdrBack o0p o1p (scr + 128#64) o0p nLits clWsP mS (by omega)
        (by framecalc using hmS))
    obtain ⟨RlmR, hcertLm⟩ := hcertLmSplit
    have hmEnt : ∃ Rrest, (bytes st.probPtr probBytes ⋆ bytes lmPtr lmBytes ⋆
        array (t := i64) (scr + 96#64) [scr + 128#64, o0p, nLits] ⋆
        array (t := i64) (scr + 128#64) clWsP ⋆ Rrest) mS := by
      have hmS' := hmS; rw [hRfixEq, hcertLm] at hmS'; exact ⟨_, by framecalc using hmS'⟩
    obtain ⟨_, hmEntM⟩ := hmEnt
    have hfactS : ∃ R2, (array (t := i32) (st.workPtr + st.factOff) factTerms ⋆ R2) mS := by
      have hmS' := hmS; rw [hRfixEq] at hmS'; exact ⟨_, by framecalc using hmS'⟩
    have hc48S : ∃ R3, (cell64 (st.workPtr + 48#64) st.nProbNodes ⋆ R3) mS :=
      (sundanceStateAt_fields (m := mS) (by
        have hmS' := hmS; rw [hRfixEq] at hmS'; framecalc using hmS')).2.2.2.1
    refine wp_lrat_prem_loop hRd32 hEntails hprob hwf hcdag hnpn hstepLt hstepAt hftLen
      hsteps30 hclen60 hsoffEq hswEnd hnpE hpremW hnoEq hpoEq hlmBLen hnlMax hdecLm huniqLm
      hnClBvNat (by omega) (by omega) hclLits ⟨_, by framecalc using hmS⟩ hfactS hc48S
      hmEntM hret0S fun hentOk => ?_
    refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
    have hci1 : (ciBv + 1#64).toNat = ciBv.toNat + 1 := bv64_toNat_add_one (by omega)
    refine ihCl (o1p, ciBv + 1#64, ()) mS (by dsimp only; rw [hci1]; omega)
      ⟨by omega, nextIdx, cnfAcc.add cl, o0p, o1p, scr + 128#64, o0p, nLits, clWsP,
       hnxtLe, ho1p, by omega, by framecalc using hmS, ?_, ?_⟩
    · rw [hpcEq, show nc - ciBv.toNat = (nc - (ciBv.toNat + 1)) + 1 by omega,
        parseClauses_step (by rw [← hmvNat]; exact hparseCl), hci1]
    · intro M hM hF cl' hmem
      simp only [CNF.add, Array.toList_push, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | rfl
      · exact hcnfOk M hM hF cl' h1
      · exact hentOk M hM hF
  · dsimp only at hciGe; rw [hncNat] at hciGe
    have hciEq : nc - ciBv.toNat = 0 := by omega
    rw [hciEq] at hpcEq
    exact wp_lrat_final_check hSkip hLrat hcert hstepAt hopcEq hscopes0 hroute hargsEq habEq
      hdimAuxLe hdimEndB hlratEndB hdisjDL hclen60 hdimDef hlratDef hdimPtrDef hdimEndEq
      hlratPtrDef hscrDef hdimBLen hlratBLen hdimFit hlratFit hscrFit hcurLe hphDim hpcEq
      hcnfOk (hmHdrBack o0c o1c i0c i1c i2c clWsC ml hclCL hmC) hQ

theorem wp_lrat_after_lm_uniq {Γ : Env} {Q : Post [i64]} {X : XPost} {mem : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hHdr : Γ.Has "lb_parse_dimacs_header" lbParseDimacsHeaderSpec)
    (hSkip : Γ.Has "sc_lrat_skip_ws_comments" scLratSkipWsCommentsSpec)
    (hParseCl : Γ.Has "sc_lrat_parse_clause" scLratParseClauseSpec)
    (hEntails : Γ.Has "sc_lrat_formula_entails_cl" scLratFormulaEntailsClSpec)
    (hLrat : Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes lmBytes : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)}
    {litMap : Array LitMapEntry} {step : DecodedStep} {stepIdx : Nat}
    {auxBase soff npBv lmOff nLits dimOff dimLen lratOff lratLen lmPtr : BitVec 64}
    {R : Mem 64 → Prop}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hcert : decodeCertBytes? certBytes = some cert) (hcdag : CertDagWf prob cert)
    (hcertFit : st.certPtr.toNat + certBytes.length < 2 ^ 64)
    (hworkFit : st.workPtr.toNat + st.workLen.toNat < 2 ^ 64)
    (hnpn : st.nProbNodes.toNat = prob.nodes.size)
    (hftLen : factTerms.length = cert.steps.size)
    (hswOff : st.subWorkOff.toNat =
      (computeSundanceWorkLayout cert.steps.size cert.hdr.maxDepth.toNat
        (litMapWs.length / 2) st.subWorkLen.toNat).subWorkOff)
    (hlayTot : (computeSundanceWorkLayout cert.steps.size cert.hdr.maxDepth.toNat
      (litMapWs.length / 2) st.subWorkLen.toNat).totalBytes ≤ st.workLen.toNat)
    (hstepLt : stepIdx < cert.steps.size) (hstepAt : cert.steps[stepIdx]? = some step)
    (hopcEq : step.hdr.opc = StepOp.subLrat.toUInt16)
    (hscopes0 : activeScopesAt cert stepIdx = [])
    (hroute : routeAuxSubKind step.hdr.opc step.hdr.flags = some .lrat)
    (hargsEq : step.subLratArgs? =
      some ⟨lmOff.toNat, nLits.toNat, dimOff.toNat, dimLen.toNat, lratOff.toNat, lratLen.toNat⟩)
    (habEq : auxBase.toNat = cert.hdr.layout.auxOff)
    (hsoffEq : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hswEnd : cert.hdr.layout.stepOff + 4 * (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx +
      4 + step.hdr.nPrem.toNat + step.hdr.nArg.toNat) ≤ certBytes.length)
    (hnpE : npBv.toNat = step.hdr.nPrem.toNat)
    (hpremW : ∀ j < step.hdr.nPrem.toNat,
      step.prems[j]? = some (rd32Bs certBytes (cert.hdr.layout.stepOff +
        (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 4 + j) * 4)))
    (hdimAuxLe : dimOff.toNat + dimLen.toNat ≤ cert.hdr.auxBytes.toNat)
    (hlratAuxLe : lratOff.toNat + lratLen.toNat ≤ cert.hdr.auxBytes.toNat)
    (hdisjDL : dimOff.toNat + dimLen.toNat ≤ lratOff.toNat ∨
      lratOff.toNat + lratLen.toNat ≤ dimOff.toNat)
    (hswGe256 : 256 ≤ st.subWorkLen.toNat)
    (hlmBLen : lmBytes.length = 8 * nLits.toNat) (hnlMax : nLits.toNat ≤ 0x4000000)
    (hdecLm : decodeLitMap? lmBytes 0 nLits.toNat = some litMap)
    (huniqLm : LitMapVarsUnique litMap)
    (hcertLmSplit : ∃ RlmR, bytes st.certPtr certBytes = (bytes lmPtr lmBytes ⋆ RlmR))
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem)
    (hQ : ∀ (rc : BitVec 64) (litMapWs' : List (BitVec 32)) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → litMapWs'.length = litMapWs.length →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs' ⋆ R) m' →
      (rc = 1#64 →
        (∃ (step : DecodedStep) (args : SubLratArgs) (cnf : CNF Nat),
          cert.steps[stepIdx]? = some step ∧
          routeAuxSubKind step.hdr.opc step.hdr.flags = some .lrat ∧
          step.subLratArgs? = some args ∧
          parseDimacs (sliceBytes cert.aux args.dimacsOff args.dimacsLen) = some cnf ∧
          cnf.Unsat) ∧
        StepRefutesProb prob cert factTerms stepIdx) → Q (rc, ()) m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var st.certPtr, Arg.var auxBase, ())) fun s1 =>
      .let_ (Op.mk (.add i64) (Arg.var s1.fst, Arg.var dimOff, ())) fun dimP =>
      .let_ (Op.mk (.add i64) (Arg.var dimP.fst, Arg.var dimLen, ())) fun dimE =>
      .let_ (Op.mk (.add i64) (Arg.var st.certPtr, Arg.var auxBase, ())) fun s2 =>
      .let_ (Op.mk (.add i64) (Arg.var s2.fst, Arg.var lratOff, ())) fun lratP =>
      .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 32, ())) fun p32 =>
      .load i64 (Arg.var p32.fst) fun wp1 =>
      .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 104, ())) fun p104 =>
      .load i64 (Arg.var p104.fst) fun swo =>
      .let_ (Op.mk (.add i64) (Arg.var wp1, Arg.var swo, ())) fun scrP =>
      .call (as := [i64, i64, i64]) (bs := [i64]) "lb_parse_dimacs_header"
        (Arg.var dimP.fst, Arg.var dimE.fst, Arg.var scrP.fst, ()) fun rH =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rH.fst, Arg.imm 0, ())) fun cH =>
      .jnz (Arg.var cH.fst) (.ret (Arg.imm 0, ()))
        (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun h0i =>
         .let_ (Op.mk (.mul i64) (Arg.var h0i.fst, Arg.imm 8, ())) fun h0o =>
         .let_ (Op.mk (.add i64) (Arg.var scrP.fst, Arg.var h0o.fst, ())) fun h0p =>
         .load i64 (Arg.var h0p.fst) fun mvV =>
         .let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun h1i =>
         .let_ (Op.mk (.mul i64) (Arg.var h1i.fst, Arg.imm 8, ())) fun h1o =>
         .let_ (Op.mk (.add i64) (Arg.var scrP.fst, Arg.var h1o.fst, ())) fun h1p =>
         .load i64 (Arg.var h1p.fst) fun ncV =>
         .let_ (Op.mk (.sext 32 64) (Arg.imm 9, ())) fun h9i =>
         .let_ (Op.mk (.mul i64) (Arg.var h9i.fst, Arg.imm 8, ())) fun h9o =>
         .let_ (Op.mk (.add i64) (Arg.var scrP.fst, Arg.var h9o.fst, ())) fun h9p =>
         .load i64 (Arg.var h9p.fst) fun cur0V =>
         .let_ (Op.mk (.add i64) (Arg.var scrP.fst, Arg.imm 80, ())) fun outP =>
         .let_ (Op.mk (.add i64) (Arg.var scrP.fst, Arg.imm 96, ())) fun infoP =>
         .let_ (Op.mk (.add i64) (Arg.var scrP.fst, Arg.imm 128, ())) fun clBufP =>
         .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 112, ())) fun p112 =>
         .load i64 (Arg.var p112.fst) fun swlV =>
         .let_ (Op.mk (.sub i64) (Arg.var swlV, Arg.imm 128, ())) fun remV =>
         .let_ (Op.mk (.lshr i64) (Arg.var remV.fst, Arg.imm 3, ())) fun capV =>
         .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var capV.fst, Arg.imm 0, ()))
           fun cCap =>
         .jnz (Arg.var cCap.fst) (.ret (Arg.imm 0, ()))
           (.call (as := [i64, i64]) (bs := [i64]) "sc_prob_section_off"
              (Arg.var st.probPtr, Arg.imm 2, ()) fun noV =>
            .call (as := [i64, i64]) (bs := [i64]) "sc_prob_section_off"
              (Arg.var st.probPtr, Arg.imm 3, ()) fun poV =>
            .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 32, ())) fun p32b =>
            .load i64 (Arg.var p32b.fst) fun wp2 =>
            .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 80, ())) fun p80 =>
            .load i64 (Arg.var p80.fst) fun foV =>
            .let_ (Op.mk (.add i64) (Arg.var wp2, Arg.var foV, ())) fun factsP =>
            lratClauseLoopExpr st soff npBv nLits lmPtr dimP.fst dimE.fst dimLen
              lratP.fst lratLen scrP.fst outP.fst infoP.fst clBufP.fst factsP.fst
              mvV ncV cur0V capV.fst noV.fst poV.fst))) mem := by
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hnoB := hpv.node_bound; have hpoB := hpv.pool_bound
  have hclen60 := hcv.len_lt; have hauxB := hcv.aux_bound; have hsteps30 := hcv.steps_size_lt
  have hret0 : ∀ m', (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      Q (0#64, ()) m' := fun m' hm' =>
    hQ 0#64 litMapWs m' (Or.inl rfl) rfl hm' (fun hc => absurd hc (by decide))
  obtain ⟨_, _, ⟨_, hcell32⟩, _, ⟨_, hcell104⟩, _⟩ :=
    sundanceStateAt_fields (m := mem) (by unfold CheckMem at hm; framecalc using hm)
  refine wp_lrat_add3_ptr ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
  refine wp_lrat_add3_ptr ?_; dsimp only
  refine wp_load_cell64_off hcell32 ?_; refine wp_load_cell64_off hcell104 ?_
  refine wp_let_add_var ?_; dsimp only
  let dimPtr := st.certPtr + auxBase + dimOff
  let dimEnd := dimPtr + dimLen
  let lratPtr := st.certPtr + auxBase + lratOff
  let scr := st.workPtr + st.subWorkOff
  let dimBytes := sliceBytes certBytes (cert.hdr.layout.auxOff + dimOff.toNat) dimLen.toNat
  let lratBytes := sliceBytes certBytes (cert.hdr.layout.auxOff + lratOff.toNat) lratLen.toNat
  have hdimBLen : dimBytes.length = dimLen.toNat := by
    simp only [dimBytes, sliceBytes, List.length_take, List.length_drop]; omega
  have hlratBLen : lratBytes.length = lratLen.toNat := by
    simp only [lratBytes, sliceBytes, List.length_take, List.length_drop]; omega
  have hdimFit : dimPtr.toNat + dimBytes.length < 2 ^ 64 := by
    have h1 : dimPtr.toNat = st.certPtr.toNat + cert.hdr.layout.auxOff + dimOff.toNat := by
      dsimp only [dimPtr]
      rw [bv64_add_toNat_eq (by rw [bv64_add_toNat_eq (by omega), habEq]; omega),
          bv64_add_toNat_eq (by omega), habEq]
    omega
  have hlratFit : lratPtr.toNat + lratBytes.length < 2 ^ 64 := by
    have h1 : lratPtr.toNat = st.certPtr.toNat + cert.hdr.layout.auxOff + lratOff.toNat := by
      dsimp only [lratPtr]
      rw [bv64_add_toNat_eq (by rw [bv64_add_toNat_eq (by omega), habEq]; omega),
          bv64_add_toNat_eq (by omega), habEq]
    omega
  have hscrFit : scr.toNat + st.subWorkLen.toNat < 2 ^ 64 := by
    have hsubLe : st.subWorkOff.toNat + st.subWorkLen.toNat ≤ st.workLen.toNat := by
      have htot : (computeSundanceWorkLayout cert.steps.size cert.hdr.maxDepth.toNat
          (litMapWs.length / 2) st.subWorkLen.toNat).totalBytes =
          align8 ((computeSundanceWorkLayout cert.steps.size cert.hdr.maxDepth.toNat
            (litMapWs.length / 2) st.subWorkLen.toNat).subWorkOff + st.subWorkLen.toNat) := rfl
      rw [htot, ← hswOff] at hlayTot; unfold align8 at hlayTot; omega
    have h1 : scr.toNat = st.workPtr.toNat + st.subWorkOff.toNat := by
      dsimp only [scr]; exact bv64_add_toNat_eq (by omega)
    omega
  have hswLen64 : st.subWorkLen.toNat < 2 ^ 64 := st.subWorkLen.isLt
  let Rfix : Mem 64 → Prop :=
    SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
    array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
    array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R
  obtain ⟨o0, o1, i0, i1, i2, clWs0, RemScr, hcl0L, hmCarv, hUnCarv⟩ :=
    lrat_subwork_carve hswGe256 hswLen64 (m := mem)
      (R := bytes st.certPtr certBytes ⋆ Rfix)
      (by unfold CheckMem at hm; dsimp only [Rfix]; framecalc using hm)
  have hdimSlice := bytes_split_sliceBytes st.certPtr certBytes
    (cert.hdr.layout.auxOff + dimOff.toNat) dimLen.toNat (by omega) (by omega)
  have hdimPtrEq := lrat_ptr_add2 st.certPtr auxBase dimOff habEq
  have hdimEndEq : dimEnd = dimPtr + BitVec.ofNat 64 dimBytes.length := by
    dsimp only [dimEnd]; rw [hdimBLen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  let RdimRest : Mem 64 → Prop :=
    bytes st.certPtr (certBytes.take (cert.hdr.layout.auxOff + dimOff.toNat)) ⋆
    bytes (st.certPtr + BitVec.ofNat 64 (cert.hdr.layout.auxOff + dimOff.toNat + dimLen.toNat))
      (certBytes.drop (cert.hdr.layout.auxOff + dimOff.toNat + dimLen.toNat))
  have hcertDimEq : bytes st.certPtr certBytes = (bytes dimPtr dimBytes ⋆ RdimRest) := by
    rw [hdimSlice, hdimPtrEq]
  have hmHdr : (bytes dimPtr dimBytes ⋆ region scr 80 ⋆
      (RdimRest ⋆ array (t := i64) (scr + 80#64) [o0, o1] ⋆
       array (t := i64) (scr + 96#64) [i0, i1, i2] ⋆
       array (t := i64) (scr + 128#64) clWs0 ⋆ RemScr ⋆ Rfix)) mem := by
    rw [hcertDimEq] at hmCarv; framecalc using hmCarv
  refine wp_lb_parse_hdr_at hHdr hmHdr hdimEndEq hdimFit
    (by change scr.toNat + 80 < _; omega) fun rH mH hHdrRes => ?_
  cases hphDim : parseHeader dimBytes with
  | none =>
    rw [hphDim] at hHdrRes; obtain ⟨rfl, hmH0⟩ := hHdrRes
    have hmBack : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mH := by
      have h1 := hUnCarv o0 o1 i0 i1 i2 clWs0 mH hcl0L (by rw [hcertDimEq]; framecalc using hmH0)
      unfold CheckMem; dsimp only [Rfix] at h1; framecalc using h1
    refine wp_let_cmp_eq_imm_ret0 (hret0 mH hmBack) fun hne => absurd rfl hne
  | some hdrT =>
    rcases hdrT with ⟨mv, nc, rest0⟩
    rw [hphDim] at hHdrRes
    obtain ⟨rfl, hmvB, hncB, hrest0Eq, hrest0Le, w2, w3, w4, w5, w6, w7, w8, hmH1⟩ := hHdrRes
    let hdrWs := [BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, w2, w3, w4, w5, w6, w7, w8,
      dimPtr + BitVec.ofNat 64 (dimBytes.length - rest0.length)]
    have hmHdrBack : ∀ o0' o1' i0' i1' i2' clWs' m',
        clWs'.length = (st.subWorkLen.toNat - 128) / 8 →
        (bytes st.certPtr certBytes ⋆ array (t := i64) scr hdrWs ⋆
         array (t := i64) (scr + 80#64) [o0', o1'] ⋆
         array (t := i64) (scr + 96#64) [i0', i1', i2'] ⋆
         array (t := i64) (scr + 128#64) clWs' ⋆ RemScr ⋆ Rfix) m' →
        (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' := by
      intro o0' o1' i0' i1' i2' clWs' m' hL hm'
      have hr80 := array64_to_region_sep (m := m') (a := scr) (xs := hdrWs) (by simp [hdrWs])
        (R := bytes st.certPtr certBytes ⋆ array (t := i64) (scr + 80#64) [o0', o1'] ⋆
          array (t := i64) (scr + 96#64) [i0', i1', i2'] ⋆
          array (t := i64) (scr + 128#64) clWs' ⋆ RemScr ⋆ Rfix) (by framecalc using hm')
      have h1 := hUnCarv o0' o1' i0' i1' i2' clWs' m' hL (by
        change (region scr 80 ⋆ _) m' at hr80; framecalc using hr80)
      unfold CheckMem; dsimp only [Rfix] at h1; framecalc using h1
    have hmH1Full : (bytes st.certPtr certBytes ⋆ array (t := i64) scr hdrWs ⋆
        array (t := i64) (scr + 80#64) [o0, o1] ⋆
        array (t := i64) (scr + 96#64) [i0, i1, i2] ⋆
        array (t := i64) (scr + 128#64) clWs0 ⋆ RemScr ⋆ Rfix) mH := by
      rw [hcertDimEq]; framecalc using hmH1
    have hret0H : Q (0#64, ()) mH := hret0 mH (hmHdrBack o0 o1 i0 i1 i2 clWs0 mH hcl0L hmH1Full)
    refine wp_let_cmp_eq_imm_ret0 hret0H fun _ => ?_
    refine wp_lrat_load_hdr_019 (m := mH) (by framecalc using hmH1Full) ?_
    let mvBv := BitVec.ofNat 64 mv; let ncBv := BitVec.ofNat 64 nc
    let cur0Bv := dimPtr + BitVec.ofNat 64 (dimBytes.length - rest0.length)
    have hmvNat : mvBv.toNat = mv := by
      dsimp only [mvBv]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by unfold dimacsBound at hmvB; omega)
    have hncNat : ncBv.toNat = nc := by
      dsimp only [ncBv]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by unfold dimacsBound at hncB; omega)
    refine wp_let_add_imm_bv ?_; dsimp only
    refine wp_let_add_imm_bv ?_; dsimp only
    refine wp_let_add_imm_bv ?_; dsimp only
    obtain ⟨_, _, ⟨_, hc32H⟩, _, _, ⟨_, hc112H⟩⟩ :=
      sundanceStateAt_fields (m := mH) (by dsimp only [Rfix] at hmH1Full; framecalc using hmH1Full)
    refine wp_load_cell64_off hc112H ?_; refine wp_let_sub_imm_bv ?_; dsimp only
    refine wp_let_lshr_imm (n := 3) rfl (by decide) ?_; dsimp only
    let clCapBv := (st.subWorkLen - 128) >>> (3 : Nat)
    have hcapE : clCapBv.toNat = (st.subWorkLen.toNat - 128) / 8 := by
      dsimp only [clCapBv]
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        bv64_sub_toNat_eq (by change 128 ≤ st.subWorkLen.toNat; omega)]; rfl
    refine wp_let_cmp_eq_imm_ret0 hret0H fun _ => ?_
    have hpbH : ∃ Rpb, (bytes st.probPtr probBytes ⋆ Rpb) mH :=
      ⟨_, by dsimp only [Rfix] at hmH1Full; framecalc using hmH1Full⟩
    obtain ⟨_, hpbHM⟩ := hpbH
    refine wp_probSec_imm hProbSec hpbHM hplen64 hplen60 ?_
    refine wp_probSec_imm hProbSec hpbHM hplen64 hplen60 ?_
    let nodeOff := BitVec.ofNat 64
      (probSecOff (probHdrFromBs probBytes).layout (2 : BitVec 64).toNat)
    let poolOff := BitVec.ofNat 64
      (probSecOff (probHdrFromBs probBytes).layout (3 : BitVec 64).toNat)
    have hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff :=
      probSecOff_bv64_toNat hph 2#64 (by change prob.hdr.layout.nodeOff < _; omega)
    have hpoEq : poolOff.toNat = prob.hdr.layout.poolOff :=
      probSecOff_bv64_toNat hph 3#64 (by change prob.hdr.layout.poolOff < _; omega)
    obtain ⟨_, hcell80H⟩ := sundanceStateAt_cell80
      (m := mH) (by dsimp only [Rfix] at hmH1Full; framecalc using hmH1Full)
    refine wp_load_cell64_off hc32H ?_; refine wp_load_cell64_off hcell80H ?_
    refine wp_let_add_var ?_; dsimp only
    exact wp_lrat_clause_loop hRd32 hSkip hParseCl hEntails hLrat hprob hwf hcert hcdag hnpn
      hstepLt hstepAt hopcEq hscopes0 hroute hargsEq hftLen hsteps30 hclen60 habEq
      hsoffEq hswEnd hnpE
      hpremW hdimAuxLe (by omega) (by omega) hdisjDL rfl rfl rfl hdimEndEq rfl rfl
      hdimBLen hlratBLen hdimFit hlratFit hscrFit hswGe256 hlmBLen hnlMax hdecLm
      huniqLm hnoEq hpoEq hphDim hmvB hrest0Eq hrest0Le hmvNat hncNat rfl hcapE hcl0L
      hcertDimEq hcertLmSplit rfl hmH1Full hmHdrBack hQ

theorem wp_certSec_imm_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    {certPtr : BitVec 64} {certBytes : List UInt8} {R : Mem 64 → Prop} {secId : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes certPtr certBytes ⋆ R) m) (h64 : 64 ≤ certBytes.length)
    (h60 : certBytes.length < 2 ^ 60)
    (hk : ∀ v : BitVec 64, v = BitVec.ofNat 64 (certSecOff (certHdrFromBs certBytes).layout
      secId.toNat) → wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_cert_section_off"
      (Arg.var certPtr, Arg.imm secId, ()) k) m :=
  wp_certSec_imm hCertSec hm h64 h60 (hk _ rfl)

theorem wp_rd32_imm_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {bufPtr off : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes bufPtr bs ⋆ R) m) (hlen : bs.length < 2 ^ 60) (hoff : off.toNat + 4 ≤ bs.length)
    (hk : ∀ v : BitVec 64, v = rd32Bv64 bs off.toNat → wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var bufPtr, Arg.imm off, ()) k) m :=
  wp_rd32_imm hRd32 hm hlen hoff (hk _ rfl)

theorem wp_rd32_at_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {bufPtr off : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes bufPtr bs ⋆ R) m) (hlen : bs.length < 2 ^ 60) (hoff : off.toNat + 4 ≤ bs.length)
    (hk : ∀ v : BitVec 64, v = rd32Bv64 bs off.toNat → wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var bufPtr, Arg.var off, ()) k) m :=
  wp_rd32_at hRd32 hm hlen hoff (hk _ rfl)

theorem wp_let_add_imm_rd32_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {bufPtr base d : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes bufPtr bs ⋆ R) m) (hlen : bs.length < 2 ^ 60)
    (hoff : (base + d).toNat + 4 ≤ bs.length)
    (hk : ∀ v : BitVec 64, v = rd32Bv64 bs (base + d).toNat → wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var base, Arg.imm d, ())) fun p =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
        (Arg.var bufPtr, Arg.var p.fst, ()) k) m :=
  wp_let_add_imm_rd32 hRd32 hm hlen hoff (hk _ rfl)

theorem wp_let_aoff_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {soff np : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ v : BitVec 64, v = soff + (4#64 + np) * 4#64 → wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.imm 4, Arg.var np, ())) fun s =>
      .let_ (Op.mk (.mul i64) (Arg.var s.fst, Arg.imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var soff, Arg.var o.fst, ())) k) m :=
  wp_let_aoff (hk _ rfl)


end

end LeanQbe.T.Examples.Sundance.Proofs.Check
