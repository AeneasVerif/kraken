/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.ElabAigNative.Proofs
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas

/-!
# Soundness Proofs for `elab_to_miter_check` & Full `17`-Function `elabAigMod_ok`
(`Cec.ElabAigNative.MiterLinkProofs`)

Proves WP soundness for the `8` `EMAP` v1 / `CEC2` miter-linkage functions (`cec2_check_and_fold`,
`cec2_check_and`, `emap_remap_lit`, `emap_check_pis`, `emap_check_gates`, `emap_check_pos`,
`emap_check_nexts`, `elab_to_miter_check`) and assembles the closed `17`-function module soundness
certificate **`elabAigMod_ok : ModuleOk elabAigEnv elabAigMod`** (`<= std3`, `0` `sorry`,
`0` warnings).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.ElabAigNative

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref

public section

/-! ## 1. Bit-Vector & Call-Frame Helpers -/

private theorem bv64_add_toNat (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_add_c (a : BitVec 64) (c : Nat) (h : a.toNat + c < 2 ^ 64) :
    (a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  have hc : c < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt h]

private theorem bv64_shl1 (x : BitVec 64) (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_shl2 (x : BitVec 64) (h : 4 * x.toNat < 2 ^ 64) :
    (x <<< (2 : Nat)).toNat = 4 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_add1 (a : BitVec 64) (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1).toNat = a.toNat + 1 := bv64_add_c a 1 h

private theorem bv64_add2 (a : BitVec 64) (h : a.toNat + 2 < 2 ^ 64) :
    (a + 2).toNat = a.toNat + 2 := bv64_add_c a 2 h

private theorem bv64_add5 (a : BitVec 64) (h : a.toNat + 5 < 2 ^ 64) :
    (a + 5).toNat = a.toNat + 5 := bv64_add_c a 5 h

private theorem bv64_add6 (a : BitVec 64) (h : a.toNat + 6 < 2 ^ 64) :
    (a + 6).toNat = a.toNat + 6 := bv64_add_c a 6 h

private theorem bv64_add8 (a : BitVec 64) (h : a.toNat + 8 < 2 ^ 64) :
    (a + 8).toNat = a.toNat + 8 := bv64_add_c a 8 h

private theorem bv64_mul3 (a : BitVec 64) (h : 3 * a.toNat < 2 ^ 64) :
    (a * 3).toNat = 3 * a.toNat := by
  rw [BitVec.toNat_mul, show (3 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_sub_c1 (a : BitVec 64) (h : 1 ≤ a.toNat) :
    (a - 1).toNat = a.toNat - 1 :=
  BitVec.toNat_sub_of_le (show (1 : BitVec 64).toNat ≤ a.toNat from h)

private theorem bv64_xor_toNat (a b : BitVec 64) :
    (a ^^^ b).toNat = a.toNat ^^^ b.toNat := BitVec.toNat_xor a b

private theorem rdWord_lt_pow32 (bs : List UInt8) (idx : Nat) :
    rdWord bs idx < 2 ^ 32 := (rd32At bs (4 * idx)).toNat_lt

private theorem bv64_ofNat_rdWord_toNat (bs : List UInt8) (idx : Nat) :
    (BitVec.ofNat 64 (rdWord bs idx)).toNat = rdWord bs idx := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (rdWord_lt_pow32 bs idx) (by decide))]

private theorem remapElabLitWords_lt_pow64 (mapBs : List UInt8)
    (nPi nFlop oGate nAnd l : Nat) :
    remapElabLitWords mapBs nPi nFlop oGate nAnd l < 2 ^ 64 := by
  unfold remapElabLitWords
  by_cases h2 : l < 2
  · rw [ite_eq_left h2]; omega
  · rw [ite_eq_right h2]
    let base :=
      if l >>> 1 ≤ nPi then rdWord mapBs (offEmapPi + (l >>> 1 - 1))
      else if l >>> 1 ≤ nPi + nFlop then rdWord mapBs (offEmapFlop nPi + (l >>> 1 - nPi - 1))
      else if l >>> 1 - (nPi + nFlop + 1) < nAnd then
        rdWord mapBs (oGate + (l >>> 1 - (nPi + nFlop + 1)))
      else emapDead
    change (if base == emapDead then emapDead else base ^^^ (l &&& 1)) < 2 ^ 64
    by_cases hD : (base == emapDead) = true
    · rw [ite_eq_left hD]; unfold emapDead; decide
    · rw [ite_eq_right hD]
      have hBase32 : base < 2 ^ 32 := by
        dsimp only [base]
        by_cases h1 : l >>> 1 ≤ nPi
        · rw [ite_eq_left h1]; exact rdWord_lt_pow32 _ _
        · rw [ite_eq_right h1]
          by_cases h3 : l >>> 1 ≤ nPi + nFlop
          · rw [ite_eq_left h3]; exact rdWord_lt_pow32 _ _
          · rw [ite_eq_right h3]
            by_cases h4 : l >>> 1 - (nPi + nFlop + 1) < nAnd
            · rw [ite_eq_left h4]; exact rdWord_lt_pow32 _ _
            · rw [ite_eq_right h4]; unfold emapDead; decide
      have hbv : (BitVec.ofNat 32 base ^^^ BitVec.ofNat 32 (l &&& 1)).toNat =
          base ^^^ (l &&& 1) := by
        rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hBase32,
            Nat.mod_eq_of_lt (by have := Nat.and_one_is_mod l; omega)]
      have h32 := (BitVec.ofNat 32 base ^^^ BitVec.ofNat 32 (l &&& 1)).isLt
      omega

private theorem sel_ne0 {P : Prop} [Decidable P] (h : (if P then 1#64 else 0#64) ≠ 0#64) : P := by
  by_cases hP : P
  · exact hP
  · simp [hP] at h

private theorem ult_true_iff {a b : BitVec 64} : (a.ult b = true) ↔ a.toNat < b.toNat := by
  simp [BitVec.ult]

private theorem ult_false_iff {a b : BitVec 64} : (a.ult b = false) ↔ b.toNat ≤ a.toNat := by
  simp [BitVec.ult]

private theorem ule_true_iff {a b : BitVec 64} : (a.ule b = true) ↔ a.toNat ≤ b.toNat := by
  simp [BitVec.ule]

private theorem ule_false_iff {a b : BitVec 64} : (a.ule b = false) ↔ b.toNat < a.toNat := by
  simp [BitVec.ule]

private theorem wp_call_elab {f : Sym} {as rs : List Ty} {Q : Post [i64]} {X : XPost}
    {args : Tup (Arg Val) as} {k : Tup Val rs → Expr Val Cont [i64]} {m : Mem 64}
    (h : elabAigEnv f as rs (vals args) m (fun r m' => wp elabAigEnv Q X (k r) m') X) :
    wp elabAigEnv Q X (.call f args k) m := by
  simp only [wp]
  exact ⟨_, X, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

private theorem wp_call_rd32 {Q : Post [i64]} {X : XPost} {buf idx : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnw : buf.toNat + bs.length < 2 ^ 64)
    (hin : 4 * idx.toNat + 4 ≤ bs.length)
    (hm : (Eq (bs.At buf) ⋆ R) m)
    (hk : wp elabAigEnv Q X (k (BitVec.ofNat 64 (rdWord bs idx.toNat), ())) m) :
    wp elabAigEnv Q X
      (.call (as := [i64, i64]) (bs := [i64]) "elab_aig_rd32" (.var buf, .var idx, ()) k) m :=
  wp_call_elab ⟨bs, R, hnw, hin, hm, hk⟩

private theorem wp_call_rd32_imm {Q : Post [i64]} {X : XPost} {buf idx : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnw : buf.toNat + bs.length < 2 ^ 64)
    (hin : 4 * idx.toNat + 4 ≤ bs.length)
    (hm : (Eq (bs.At buf) ⋆ R) m)
    (hk : wp elabAigEnv Q X (k (BitVec.ofNat 64 (rdWord bs idx.toNat), ())) m) :
    wp elabAigEnv Q X
      (.call (as := [i64, i64]) (bs := [i64]) "elab_aig_rd32" (.var buf, .imm idx, ()) k) m :=
  wp_call_elab ⟨bs, R, hnw, hin, hm, hk⟩

/-! ## 2. Well-Formedness & Acyclicity (`<= std3`) -/

private theorem cec2CheckAndFold_wf : Fn.Wf cec2CheckAndFoldFn := by t_wf_reify
private theorem cec2CheckAnd_wf : Fn.Wf cec2CheckAndFn := by t_wf_reify
private theorem emapRemapLit_wf : Fn.Wf emapRemapLitFn := by t_wf_reify
private theorem emapCheckPis_wf : Fn.Wf emapCheckPisFn := by t_wf_reify
private theorem emapCheckGates_wf : Fn.Wf emapCheckGatesFn := by t_wf_reify
private theorem emapCheckPos_wf : Fn.Wf emapCheckPosFn := by t_wf_reify
private theorem emapCheckNexts_wf : Fn.Wf emapCheckNextsFn := by t_wf_reify
private theorem elabToMiterCheck_wf : Fn.Wf elabToMiterCheckFn := by t_wf_reify
private theorem elabAigMod_acyclic : elabAigMod.checkAcyclic = true := by t_kernel_rfl

/-! ## 3. Per-Function WP Proofs (`<= std3`) -/

private theorem cec2CheckAndFold_wp (outLit la lb : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (hQ : cec2CheckAndFoldSpec (outLit, la, lb, ()) m Q X) :
    Func.wp elabAigEnv cec2CheckAndFoldFn.body (outLit, la, lb, ()) m Q X := by
  dsimp only [Func.wp, cec2CheckAndFoldFn]
  t_wp_unfold
  refine ⟨fun hla0 => hQ _ fun hrc => ?_, fun hla0 => ?_⟩
  · have h0 : la.toNat = 0 := congrArg BitVec.toNat hla0
    have ho : outLit.toNat = 0 := congrArg BitVec.toNat (sel_ne0 hrc)
    simp [h0, ho]
  refine ⟨fun hlb0 => hQ _ fun hrc => ?_, fun hlb0 => ?_⟩
  · have h0 : lb.toNat = 0 := congrArg BitVec.toNat hlb0
    have ho : outLit.toNat = 0 := congrArg BitVec.toNat (sel_ne0 hrc)
    simp [h0, ho]
  refine ⟨fun hcomp => hQ _ fun hrc => ?_, fun hcomp => ?_⟩
  · have hc : la.toNat = lb.toNat ^^^ 1 := by
      have := congrArg BitVec.toNat hcomp; simpa [BitVec.toNat_xor] using this
    have ho : outLit.toNat = 0 := congrArg BitVec.toNat (sel_ne0 hrc)
    simp [hc, ho]
  have hNotZero : (la.toNat == 0 || lb.toNat == 0 || la.toNat == (lb.toNat ^^^ 1)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨fun h => hla0 (BitVec.eq_of_toNat_eq h), fun h => hlb0 (BitVec.eq_of_toNat_eq h)⟩,
      fun h => hcomp (BitVec.eq_of_toNat_eq (by simpa [BitVec.toNat_xor] using h))⟩
  refine ⟨fun hla1 => hQ _ fun hrc => ?_, fun hla1 => ?_⟩
  · have h1 : la.toNat = 1 := congrArg BitVec.toNat hla1
    have ho : outLit.toNat = lb.toNat := congrArg BitVec.toNat (sel_ne0 hrc)
    rw [hNotZero]; simp [h1, ho]
  have hNotLa1 : (la.toNat == 1) = false :=
    beq_eq_false_iff_ne.mpr fun h => hla1 (BitVec.eq_of_toNat_eq h)
  refine ⟨fun hlb1 => hQ _ fun hrc => ?_, fun hlb1 => ?_⟩
  · have h1 : lb.toNat = 1 := congrArg BitVec.toNat hlb1
    have ho : outLit.toNat = la.toNat := congrArg BitVec.toNat (sel_ne0 hrc)
    rw [hNotZero, hNotLa1]; simp [h1, ho]
  refine ⟨fun hsame => hQ _ fun hrc => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
  · have hs : la.toNat = lb.toNat := congrArg BitVec.toNat hsame
    have ho : outLit.toNat = la.toNat := congrArg BitVec.toNat (sel_ne0 hrc)
    rw [hNotZero, hNotLa1]; simp [hs, ho]

private theorem cec2CheckAnd_wp (origBuf origBase origNGates outLit la lb : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : cec2CheckAndSpec (origBuf, origBase, origNGates, outLit, la, lb, ()) m Q X) :
    Func.wp elabAigEnv cec2CheckAndFn.body
      (origBuf, origBase, origNGates, outLit, la, lb, ()) m Q X := by
  obtain ⟨origBs, R, hnw, hGLen, hm, hQ⟩ := h
  have hFoldRet :
      wp elabAigEnv Q X
        (.call (as := [i64, i64, i64]) (bs := [i64]) "cec2_check_and_fold"
          (.var outLit, .var la, .var lb, ()) (fun r => .ret (.var r.1, ()))) m := by
    apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
    intro rc hrc
    t_wp_unfold
    refine hQ rc fun hnz => ?_
    have hf := hrc hnz
    unfold checkCec2AndEqWords; dsimp only
    by_cases hD :
        (if outLit.toNat < origBase.toNat || (outLit.toNat &&& 1) != 0 then false
         else
           let gIdx := (outLit.toNat - origBase.toNat) >>> 1
           if gIdx ≥ origNGates.toNat then false
           else
             let g0 := rdWord origBs (offCec2Gates + 2 * gIdx)
             let g1 := rdWord origBs (offCec2Gates + 2 * gIdx + 1)
             (g0 == la.toNat && g1 == lb.toNat) || (g0 == lb.toNat && g1 == la.toNat)) = true
    · rw [ite_eq_left hD]
    · rw [ite_eq_right hD]; exact hf
  dsimp only [Func.wp, cec2CheckAndFn]
  t_wp_unfold
  refine ⟨fun _ => hFoldRet, fun hGeBase => ?_⟩
  have hGeB : origBase.toNat ≤ outLit.toNat := ult_false_iff.mp hGeBase
  refine ⟨fun _ => hFoldRet, fun hEven => ?_⟩
  have hEvenNat : (outLit.toNat &&& 1) = 0 := by
    have := congrArg BitVec.toNat hEven; simpa [BitVec.toNat_and] using this
  have hDiff : (outLit - origBase).toNat = outLit.toNat - origBase.toNat :=
    BitVec.toNat_sub_of_le hGeB
  have hGIdx : ((outLit - origBase) >>> (1 : Nat)).toNat =
      (outLit.toNat - origBase.toNat) >>> 1 := by
    rw [BitVec.toNat_ushiftRight, hDiff]
  refine ⟨fun hInB => ?_, fun _ => hFoldRet⟩
  have hGIdxLt : (outLit.toNat - origBase.toNat) >>> 1 < origNGates.toNat := by
    have := ult_true_iff.mp hInB; rwa [hGIdx] at this
  have hI0 : ((((outLit - origBase) >>> (1 : Nat)) <<< (1 : Nat)) + 5).toNat =
      offCec2Gates + 2 * ((outLit.toNat - origBase.toNat) >>> 1) := by
    have hSh : (((outLit - origBase) >>> (1 : Nat)) <<< (1 : Nat)).toNat =
        2 * ((outLit.toNat - origBase.toNat) >>> 1) := by
      rw [bv64_shl1 _ (by rw [hGIdx]; unfold offCec2Gates at hGLen; omega), hGIdx]
    rw [bv64_add5 _ (by rw [hSh]; unfold offCec2Gates at hGLen; omega), hSh]
    unfold offCec2Gates; omega
  have hI1 : (((((outLit - origBase) >>> (1 : Nat)) <<< (1 : Nat)) + 5) + 1).toNat =
      offCec2Gates + 2 * ((outLit.toNat - origBase.toNat) >>> 1) + 1 := by
    rw [bv64_add1 _ (by rw [hI0]; unfold offCec2Gates at hGLen ⊢; omega), hI0]
  refine wp_call_rd32 hnw (by rw [hI0]; omega) hm ?_
  refine wp_call_rd32 hnw (by rw [hI1]; omega) hm ?_
  t_wp_unfold
  have hDirOk :
      ((rdWord origBs (offCec2Gates + 2 * ((outLit.toNat - origBase.toNat) >>> 1)) == la.toNat &&
        rdWord origBs (offCec2Gates + 2 * ((outLit.toNat - origBase.toNat) >>> 1) + 1)
          == lb.toNat) ||
       (rdWord origBs (offCec2Gates + 2 * ((outLit.toNat - origBase.toNat) >>> 1)) == lb.toNat &&
        rdWord origBs (offCec2Gates + 2 * ((outLit.toNat - origBase.toNat) >>> 1) + 1)
          == la.toNat)) =
      true →
      checkCec2AndEqWords origBs origBase.toNat origNGates.toNat
        outLit.toNat la.toNat lb.toNat = true := by
    intro hM
    unfold checkCec2AndEqWords; dsimp only
    have hNL : (decide (outLit.toNat < origBase.toNat) || (outLit.toNat &&& 1) != 0) = false := by
      simp [Nat.not_lt.mpr hGeB, hEvenNat]
    have hNotGe : ¬ ((outLit.toNat - origBase.toNat) >>> 1 ≥ origNGates.toNat) := by omega
    rw [hNL]; simp only [Bool.false_eq_true, ↓reduceIte, hNotGe, hM]
  refine ⟨fun hm00 => ⟨fun hm01 => hQ 1#64 (fun _ => ?_), fun _ =>
      ⟨fun hm10a => ⟨fun hm11a => hQ 1#64 (fun _ => ?_), fun _ => hFoldRet⟩, fun _ => hFoldRet⟩⟩,
    fun _ => ⟨fun hm10 => ⟨fun hm11 => hQ 1#64 (fun _ => ?_), fun _ => hFoldRet⟩,
      fun _ => hFoldRet⟩⟩
  · have h0 := congrArg BitVec.toNat hm00; rw [bv64_ofNat_rdWord_toNat, hI0] at h0
    have h1 := congrArg BitVec.toNat hm01; rw [bv64_ofNat_rdWord_toNat, hI1] at h1
    exact hDirOk (by simp [h0, h1])
  · have h0 := congrArg BitVec.toNat hm10a; rw [bv64_ofNat_rdWord_toNat, hI0] at h0
    have h1 := congrArg BitVec.toNat hm11a; rw [bv64_ofNat_rdWord_toNat, hI1] at h1
    exact hDirOk (by simp [h0, h1])
  · have h0 := congrArg BitVec.toNat hm10; rw [bv64_ofNat_rdWord_toNat, hI0] at h0
    have h1 := congrArg BitVec.toNat hm11; rw [bv64_ofNat_rdWord_toNat, hI1] at h1
    exact hDirOk (by simp [h0, h1])

private theorem emapRemapLit_wp (mapBuf nPi nFlop oGate nAnd lit : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : emapRemapLitSpec (mapBuf, nPi, nFlop, oGate, nAnd, lit, ()) m Q X) :
    Func.wp elabAigEnv emapRemapLitFn.body (mapBuf, nPi, nFlop, oGate, nAnd, lit, ()) m Q X := by
  obtain ⟨mapBs, R, hnw, hFlLen, hGLen, hm, hQ⟩ := h
  dsimp only [Func.wp, emapRemapLitFn]
  t_wp_unfold
  refine ⟨fun hLt2 => ?_, fun hGe2 => ?_⟩
  · have h2 : lit.toNat < 2 := ult_true_iff.mp hLt2
    have hEq : lit = BitVec.ofNat 64
        (remapElabLitWords mapBs nPi.toNat nFlop.toNat oGate.toNat nAnd.toNat lit.toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp [remapElabLitWords, h2]
    rw [hEq]; exact hQ
  · have hNotLt2 : ¬ (lit.toNat < 2) := by
      have := ult_false_iff.mp hGe2; change 2 ≤ lit.toNat at this; omega
    have hV : (lit >>> (1 : Nat)).toNat = lit.toNat >>> 1 := BitVec.toNat_ushiftRight lit 1
    have hPol : (lit &&& 1).toNat = lit.toNat &&& 1 := by
      rw [BitVec.toNat_and]; rfl
    have hVPos : 1 ≤ lit.toNat >>> 1 := by
      have : lit.toNat >>> 1 = lit.toNat / 2 := Nat.shiftRight_eq_div_pow _ 1
      omega
    refine ⟨fun hInPi => ?_, fun hNotPi => ?_⟩
    · have hVLePi : lit.toNat >>> 1 ≤ nPi.toNat := by
        have := ule_true_iff.mp hInPi; rwa [hV] at this
      have hIdxP : ((lit >>> (1 : Nat)) - 1 + 6).toNat = offEmapPi + (lit.toNat >>> 1 - 1) := by
        have hs : ((lit >>> (1 : Nat)) - 1).toNat = lit.toNat >>> 1 - 1 := by
          rw [bv64_sub_c1 _ (by rw [hV]; omega), hV]
        rw [bv64_add6 _ (by rw [hs]; unfold offEmapFlop at hFlLen; omega), hs]
        unfold offEmapPi; omega
      refine wp_call_rd32 hnw (by rw [hIdxP]; unfold offEmapPi; unfold offEmapFlop at hFlLen; omega)
        hm ?_
      t_wp_unfold
      refine ⟨fun hDead => ?_, fun hAlive => ?_⟩
      · have hD : rdWord mapBs (offEmapPi + (lit.toNat >>> 1 - 1)) = emapDead := by
          have := congrArg BitVec.toNat hDead
          rw [bv64_ofNat_rdWord_toNat, hIdxP] at this; exact this
        have hEq : (4294967295 : BitVec 64) = BitVec.ofNat 64
            (remapElabLitWords mapBs nPi.toNat nFlop.toNat oGate.toNat nAnd.toNat lit.toNat) := by
          apply BitVec.eq_of_toNat_eq
          simp [remapElabLitWords, hNotLt2, hVLePi, hD, emapDead]
        rw [hEq]; exact hQ
      · have hND : rdWord mapBs (offEmapPi + (lit.toNat >>> 1 - 1)) ≠ emapDead := by
          intro hD; apply hAlive; apply BitVec.eq_of_toNat_eq
          rw [bv64_ofNat_rdWord_toNat, hIdxP, hD]; rfl
        have hEq : (BitVec.ofNat 64 (rdWord mapBs ((lit >>> (1 : Nat)) - 1 + 6).toNat) ^^^
              (lit &&& 1)) = BitVec.ofNat 64
            (remapElabLitWords mapBs nPi.toNat nFlop.toNat oGate.toNat nAnd.toNat lit.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_xor_toNat, bv64_ofNat_rdWord_toNat, hIdxP, hPol, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (remapElabLitWords_lt_pow64 _ _ _ _ _ _)]
          simp [remapElabLitWords, hNotLt2, hVLePi, beq_false_of_ne hND]
        rw [hEq]; exact hQ
    · have hVGtPi : ¬ (lit.toNat >>> 1 ≤ nPi.toNat) := by
        have := ule_false_iff.mp hNotPi; rw [hV] at this; omega
      have hPiFl : (nPi + nFlop).toNat = nPi.toNat + nFlop.toNat :=
        bv64_add_toNat _ _ (by unfold offEmapFlop at hFlLen; omega)
      refine ⟨fun hInFl => ?_, fun hNotFl => ?_⟩
      · have hVLeFl : lit.toNat >>> 1 ≤ nPi.toNat + nFlop.toNat := by
          have := ule_true_iff.mp hInFl; rwa [hV, hPiFl] at this
        have hIdxF : ((nPi + 6) + ((lit >>> (1 : Nat)) - nPi - 1)).toNat =
            offEmapFlop nPi.toNat + (lit.toNat >>> 1 - nPi.toNat - 1) := by
          have h1 : ((lit >>> (1 : Nat)) - nPi).toNat = lit.toNat >>> 1 - nPi.toNat :=
            BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hV]; omega)) |>.trans (by rw [hV])
          have h2 : ((lit >>> (1 : Nat)) - nPi - 1).toNat = lit.toNat >>> 1 - nPi.toNat - 1 :=
            bv64_sub_c1 _ (by rw [h1]; omega) |>.trans (by rw [h1])
          have h3 : (nPi + 6).toNat = offEmapFlop nPi.toNat := by
            rw [bv64_add6 _ (by unfold offEmapFlop at hFlLen; omega)]; unfold offEmapFlop; omega
          rw [bv64_add_toNat _ _ (by rw [h3, h2]; omega), h3, h2]
        refine wp_call_rd32 hnw (by rw [hIdxF]; omega) hm ?_
        t_wp_unfold
        refine ⟨fun hDead => ?_, fun hAlive => ?_⟩
        · have hD : rdWord mapBs (offEmapFlop nPi.toNat + (lit.toNat >>> 1 - nPi.toNat - 1)) =
              emapDead := by
            have := congrArg BitVec.toNat hDead
            rw [bv64_ofNat_rdWord_toNat, hIdxF] at this; exact this
          have hEq : (4294967295 : BitVec 64) = BitVec.ofNat 64
              (remapElabLitWords mapBs nPi.toNat nFlop.toNat oGate.toNat nAnd.toNat lit.toNat) := by
            apply BitVec.eq_of_toNat_eq
            simp [remapElabLitWords, hNotLt2, hVGtPi, hVLeFl, hD, emapDead]
          rw [hEq]; exact hQ
        · have hND : rdWord mapBs (offEmapFlop nPi.toNat + (lit.toNat >>> 1 - nPi.toNat - 1)) ≠
              emapDead := by
            intro hD; apply hAlive; apply BitVec.eq_of_toNat_eq
            rw [bv64_ofNat_rdWord_toNat, hIdxF, hD]; rfl
          have hEq : (BitVec.ofNat 64
                (rdWord mapBs ((nPi + 6) + ((lit >>> (1 : Nat)) - nPi - 1)).toNat) ^^^
                (lit &&& 1)) = BitVec.ofNat 64
              (remapElabLitWords mapBs nPi.toNat nFlop.toNat oGate.toNat nAnd.toNat lit.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [bv64_xor_toNat, bv64_ofNat_rdWord_toNat, hIdxF, hPol, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (remapElabLitWords_lt_pow64 _ _ _ _ _ _)]
            simp [remapElabLitWords, hNotLt2, hVGtPi, hVLeFl, beq_false_of_ne hND]
          rw [hEq]; exact hQ
      · have hVGtFl : ¬ (lit.toNat >>> 1 ≤ nPi.toNat + nFlop.toNat) := by
          have := ule_false_iff.mp hNotFl; rw [hV, hPiFl] at this; omega
        have hBaseV : (nPi + nFlop + 1).toNat = nPi.toNat + nFlop.toNat + 1 :=
          bv64_add1 _ (by rw [hPiFl]; unfold offEmapFlop at hFlLen; omega) |>.trans (by rw [hPiFl])
        have hGIdx : ((lit >>> (1 : Nat)) - (nPi + nFlop + 1)).toNat =
            lit.toNat >>> 1 - (nPi.toNat + nFlop.toNat + 1) :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hV, hBaseV]; omega))
            |>.trans (by rw [hV, hBaseV])
        refine ⟨fun hInG => ?_, fun hOutG => ?_⟩
        · have hGLt : lit.toNat >>> 1 - (nPi.toNat + nFlop.toNat + 1) < nAnd.toNat := by
            have := ult_true_iff.mp hInG; rwa [hGIdx] at this
          have hIdxG : (oGate + ((lit >>> (1 : Nat)) - (nPi + nFlop + 1))).toNat =
              oGate.toNat + (lit.toNat >>> 1 - (nPi.toNat + nFlop.toNat + 1)) := by
            rw [bv64_add_toNat _ _ (by rw [hGIdx]; omega), hGIdx]
          refine wp_call_rd32 hnw (by rw [hIdxG]; omega) hm ?_
          t_wp_unfold
          refine ⟨fun hDead => ?_, fun hAlive => ?_⟩
          · have hD : rdWord mapBs
                (oGate.toNat + (lit.toNat >>> 1 - (nPi.toNat + nFlop.toNat + 1))) = emapDead := by
              have := congrArg BitVec.toNat hDead
              rw [bv64_ofNat_rdWord_toNat, hIdxG] at this; exact this
            have hEq : (4294967295 : BitVec 64) = BitVec.ofNat 64
                (remapElabLitWords mapBs nPi.toNat nFlop.toNat oGate.toNat
                  nAnd.toNat lit.toNat) := by
              apply BitVec.eq_of_toNat_eq
              simp [remapElabLitWords, hNotLt2, hVGtPi, hVGtFl, hGLt, hD, emapDead]
            rw [hEq]; exact hQ
          · have hND : rdWord mapBs
                (oGate.toNat + (lit.toNat >>> 1 - (nPi.toNat + nFlop.toNat + 1))) ≠ emapDead := by
              intro hD; apply hAlive; apply BitVec.eq_of_toNat_eq
              rw [bv64_ofNat_rdWord_toNat, hIdxG, hD]; rfl
            have hEq : (BitVec.ofNat 64
                  (rdWord mapBs (oGate + ((lit >>> (1 : Nat)) - (nPi + nFlop + 1))).toNat) ^^^
                  (lit &&& 1)) = BitVec.ofNat 64
                (remapElabLitWords mapBs nPi.toNat nFlop.toNat oGate.toNat
                  nAnd.toNat lit.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [bv64_xor_toNat, bv64_ofNat_rdWord_toNat, hIdxG, hPol, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (remapElabLitWords_lt_pow64 _ _ _ _ _ _)]
              simp [remapElabLitWords, hNotLt2, hVGtPi, hVGtFl, hGLt, beq_false_of_ne hND]
            rw [hEq]; exact hQ
        · have hGGe : ¬ (lit.toNat >>> 1 - (nPi.toNat + nFlop.toNat + 1) < nAnd.toNat) := by
            have := ult_false_iff.mp hOutG; rw [hGIdx] at this; omega
          have hEq : (4294967295 : BitVec 64) = BitVec.ofNat 64
              (remapElabLitWords mapBs nPi.toNat nFlop.toNat oGate.toNat nAnd.toNat lit.toNat) := by
            apply BitVec.eq_of_toNat_eq
            simp [remapElabLitWords, hNotLt2, hVGtPi, hVGtFl, hGGe, emapDead]
          rw [hEq]; exact hQ

private theorem emapCheckPis_wp (mapBuf nPi maxOrigLit : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : emapCheckPisSpec (mapBuf, nPi, maxOrigLit, ()) m Q X) :
    Func.wp elabAigEnv emapCheckPisFn.body (mapBuf, nPi, maxOrigLit, ()) m Q X := by
  obtain ⟨mapBs, R, hnw, hPiLen, hm, hQ⟩ := h
  let P := fun i =>
    decide (rdWord mapBs (offEmapPi + i) < maxOrigLit.toNat) ||
    (rdWord mapBs (offEmapPi + i) == emapDead)
  dsimp only [Func.wp, emapCheckPisFn]
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nPi.toNat ∧
      rem = nPi.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ nPi.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨i, ⟨⟩⟩ m' hlt ⟨hm', hiLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hiEq : i.toNat = nPi.toNat := by have := ule_true_iff.mp hDone; omega
    rw [hiEq] at hPref; exact hPref
  · have hiLt : i.toNat < nPi.toNat := ule_false_iff.mp hMore
    have hIdx : (i + 6).toNat = offEmapPi + i.toNat := by
      rw [bv64_add6 _ (by unfold offEmapPi at hPiLen; omega)]; unfold offEmapPi; omega
    have hI1 : (i + 1).toNat = i.toNat + 1 := bv64_add1 _ (by omega)
    refine wp_call_rd32 hnw (by rw [hIdx]; omega) hm ?_
    t_wp_unfold
    refine ⟨fun hInB => ?_, fun _ => ⟨fun hIsD => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩⟩
    · have hLt : rdWord mapBs (offEmapPi + i.toNat) < maxOrigLit.toNat := by
        have := ult_true_iff.mp hInB; rwa [bv64_ofNat_rdWord_toNat, hIdx] at this
      refine hlt (nPi.toNat - (i.toNat + 1)) (i + 1, ()) m (by omega)
        ⟨rfl, by dsimp only; rw [hI1]; omega, by dsimp only; rw [hI1], ?_⟩
      dsimp only; rw [hI1, allRange, hPref, Bool.true_and]; simp [P, hLt]
    · have hD : rdWord mapBs (offEmapPi + i.toNat) = emapDead := by
        have := congrArg BitVec.toNat hIsD; rw [bv64_ofNat_rdWord_toNat, hIdx] at this; exact this
      refine hlt (nPi.toNat - (i.toNat + 1)) (i + 1, ()) m (by omega)
        ⟨rfl, by dsimp only; rw [hI1]; omega, by dsimp only; rw [hI1], ?_⟩
      dsimp only; rw [hI1, allRange, hPref, Bool.true_and]; simp [P, hD]

private theorem emapCheckGates_wp
    (elabBuf origBuf mapBuf origBase origNGates maxOrigLit : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : emapCheckGatesSpec (elabBuf, origBuf, mapBuf, origBase, origNGates, maxOrigLit, ())
      m Q X) :
    Func.wp elabAigEnv emapCheckGatesFn.body
      (elabBuf, origBuf, mapBuf, origBase, origNGates, maxOrigLit, ()) m Q X := by
  obtain ⟨elabBs, origBs, mapBs, R, hnwE, hnwO, hnwM, hM24, hMLen, hELen, hOLen, hm, hQ⟩ := h
  have hmE : (Eq (elabBs.At elabBuf) ⋆ (Eq (origBs.At origBuf) ⋆ Eq (mapBs.At mapBuf) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hmO : (Eq (origBs.At origBuf) ⋆ (Eq (elabBs.At elabBuf) ⋆ Eq (mapBs.At mapBuf) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hmM : (Eq (mapBs.At mapBuf) ⋆ (Eq (elabBs.At elabBuf) ⋆ Eq (origBs.At origBuf) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  dsimp only [Func.wp, emapCheckGatesFn]
  refine wp_call_rd32_imm hnwM (by change 4 * 2 + 4 ≤ mapBs.length; omega) hmM ?_
  refine wp_call_rd32_imm hnwM (by change 4 * 3 + 4 ≤ mapBs.length; omega) hmM ?_
  refine wp_call_rd32_imm hnwM (by change 4 * 4 + 4 ≤ mapBs.length; omega) hmM ?_
  refine wp_call_rd32_imm hnwM (by change 4 * 5 + 4 ≤ mapBs.length; omega) hmM ?_
  t_wp_unfold
  generalize hN2 : BitVec.ofNat 64 (rdWord mapBs 2) = nPi
  generalize hN3 : BitVec.ofNat 64 (rdWord mapBs 3) = nFlop
  generalize hN4 : BitVec.ofNat 64 (rdWord mapBs 4) = nConnPo
  generalize hN5 : BitVec.ofNat 64 (rdWord mapBs 5) = nAnd
  have hT2 : nPi.toNat = rdWord mapBs 2 := by rw [← hN2]; exact bv64_ofNat_rdWord_toNat mapBs 2
  have hT3 : nFlop.toNat = rdWord mapBs 3 := by rw [← hN3]; exact bv64_ofNat_rdWord_toNat mapBs 3
  have hT4 : nConnPo.toNat = rdWord mapBs 4 := by rw [← hN4]; exact bv64_ofNat_rdWord_toNat mapBs 4
  have hT5 : nAnd.toNat = rdWord mapBs 5 := by rw [← hN5]; exact bv64_ofNat_rdWord_toNat mapBs 5
  have hO1 : (nPi + 6).toNat = 6 + rdWord mapBs 2 := by
    rw [bv64_add6 _ (by rw [hT2]; unfold emapTotalWords at hMLen; omega), hT2]; omega
  have hO2 : (nPi + 6 + nFlop).toNat = 6 + rdWord mapBs 2 + rdWord mapBs 3 := by
    rw [bv64_add_toNat _ _ (by rw [hO1, hT3]; unfold emapTotalWords at hMLen; omega), hO1, hT3]
  have hOG : (nPi + 6 + nFlop + nConnPo).toNat =
      offEmapGate (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4) := by
    rw [bv64_add_toNat _ _ (by rw [hO2, hT4]; unfold emapTotalWords at hMLen; omega), hO2, hT4]
    unfold offEmapGate; omega
  let oG := offEmapGate (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4)
  let P := fun k =>
    let mLit := rdWord mapBs (oG + k)
    if mLit == emapDead then true
    else if mLit >= maxOrigLit.toNat then false
    else
      let a  := rdWord elabBs (offAnds + 2 * k)
      let b  := rdWord elabBs (offAnds + 2 * k + 1)
      let la := remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5) a
      let lb := remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5) b
      decide (la < maxOrigLit.toNat) && decide (lb < maxOrigLit.toNat) &&
      checkCec2AndEqWords origBs origBase.toNat origNGates.toNat mLit la lb
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nAnd.toNat ∧
      rem = nAnd.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ nAnd.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨k, ⟨⟩⟩ m' hlt ⟨hm', hkLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hkEq : k.toNat = rdWord mapBs 5 := by have := ule_true_iff.mp hDone; omega
    rw [hkEq] at hPref; exact hPref
  · have hkLt : k.toNat < rdWord mapBs 5 := by have := ule_false_iff.mp hMore; omega
    have hK1 : (k + 1).toNat = k.toNat + 1 := bv64_add1 _ (by omega)
    have hGIdx : (nPi + 6 + nFlop + nConnPo + k).toNat = oG + k.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hOG]; unfold offEmapGate emapTotalWords at *; omega), hOG]
    refine wp_call_rd32 hnwM (by rw [hGIdx]; unfold oG offEmapGate emapTotalWords at *; omega)
      hmM ?_
    t_wp_unfold
    refine ⟨fun hDead => ?_, fun hNotDead => ?_⟩
    · have hD : rdWord mapBs (oG + k.toNat) = emapDead := by
        have := congrArg BitVec.toNat hDead; rw [bv64_ofNat_rdWord_toNat, hGIdx] at this; exact this
      refine hlt (nAnd.toNat - (k.toNat + 1)) (k + 1, ()) m (by omega)
        ⟨rfl, by dsimp only; rw [hK1]; omega, by dsimp only; rw [hK1], ?_⟩
      dsimp only; rw [hK1, allRange, hPref, Bool.true_and]; simp [P, hD]
    · have hND : rdWord mapBs (oG + k.toNat) ≠ emapDead := by
        intro hD; apply hNotDead; apply BitVec.eq_of_toNat_eq
        rw [bv64_ofNat_rdWord_toNat, hGIdx, hD]; rfl
      refine ⟨fun hMOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hMLt : rdWord mapBs (oG + k.toNat) < maxOrigLit.toNat := by
        have := ult_true_iff.mp hMOk; rwa [bv64_ofNat_rdWord_toNat, hGIdx] at this
      have hK2 : (k <<< (1 : Nat)).toNat = 2 * k.toNat := bv64_shl1 _ (by omega)
      have hI0 : ((k <<< (1 : Nat)) + 8).toNat = offAnds + 2 * k.toNat := by
        rw [bv64_add8 _ (by rw [hK2]; unfold offAnds at hELen; omega), hK2]; unfold offAnds; omega
      have hI1 : (((k <<< (1 : Nat)) + 8) + 1).toNat = offAnds + 2 * k.toNat + 1 := by
        rw [bv64_add1 _ (by rw [hI0]; unfold offAnds at hELen ⊢; omega), hI0]
      refine wp_call_rd32 hnwE (by rw [hI0]; omega) hmE ?_
      refine wp_call_rd32 hnwE (by rw [hI1]; omega) hmE ?_
      -- Call emap_remap_lit for `a`
      apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
      refine ⟨mapBs, _, hnwM,
        by rw [hT2, hT3]; unfold offEmapFlop emapTotalWords at *; omega,
        by rw [hOG, hT5]; unfold offEmapGate emapTotalWords at *; omega, hmM, ?_⟩
      t_wp_unfold
      refine ⟨fun hLaOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      -- Call emap_remap_lit for `b`
      apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
      refine ⟨mapBs, _, hnwM,
        by rw [hT2, hT3]; unfold offEmapFlop emapTotalWords at *; omega,
        by rw [hOG, hT5]; unfold offEmapGate emapTotalWords at *; omega, hmM, ?_⟩
      t_wp_unfold
      refine ⟨fun hLbOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hLaToNat : (BitVec.ofNat 64 (remapElabLitWords mapBs nPi.toNat nFlop.toNat
          (nPi + 6 + nFlop + nConnPo).toNat nAnd.toNat
          (BitVec.ofNat 64 (rdWord elabBs ((k <<< (1 : Nat)) + 8).toNat)).toNat)).toNat =
          remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
            (rdWord elabBs (offAnds + 2 * k.toNat)) := by
        rw [hT2, hT3, hOG, hT5, bv64_ofNat_rdWord_toNat, hI0, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (remapElabLitWords_lt_pow64 _ _ _ _ _ _)]
      have hLbToNat : (BitVec.ofNat 64 (remapElabLitWords mapBs nPi.toNat nFlop.toNat
          (nPi + 6 + nFlop + nConnPo).toNat nAnd.toNat
          (BitVec.ofNat 64 (rdWord elabBs (((k <<< (1 : Nat)) + 8) + 1).toNat)).toNat)).toNat =
          remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
            (rdWord elabBs (offAnds + 2 * k.toNat + 1)) := by
        rw [hT2, hT3, hOG, hT5, bv64_ofNat_rdWord_toNat, hI1, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (remapElabLitWords_lt_pow64 _ _ _ _ _ _)]
      have hLaLt : remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
          (rdWord elabBs (offAnds + 2 * k.toNat)) < maxOrigLit.toNat := by
        have := ult_true_iff.mp hLaOk; rwa [hLaToNat] at this
      have hLbLt : remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
          (rdWord elabBs (offAnds + 2 * k.toNat + 1)) < maxOrigLit.toNat := by
        have := ult_true_iff.mp hLbOk; rwa [hLbToNat] at this
      -- Call cec2_check_and
      apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
      refine ⟨origBs, _, hnwO, hOLen, hmO, fun rc hrc => ?_⟩
      t_wp_unfold
      refine ⟨fun hOk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
      have hAndOk := hrc hOk
      rw [bv64_ofNat_rdWord_toNat, hGIdx, hLaToNat, hLbToNat] at hAndOk
      refine hlt (nAnd.toNat - (k.toNat + 1)) (k + 1, ()) m (by omega)
        ⟨rfl, by dsimp only; rw [hK1]; omega, by dsimp only; rw [hK1], ?_⟩
      dsimp only; rw [hK1, allRange, hPref, Bool.true_and]
      simp [P, Nat.not_le.mpr hMLt, hLaLt, hLbLt, hAndOk]

private theorem emapCheckPos_wp
    (elabBuf origBuf mapBuf offElabPo offOrigOuts maxOrigLit : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : emapCheckPosSpec (elabBuf, origBuf, mapBuf, offElabPo, offOrigOuts, maxOrigLit, ())
      m Q X) :
    Func.wp elabAigEnv emapCheckPosFn.body
      (elabBuf, origBuf, mapBuf, offElabPo, offOrigOuts, maxOrigLit, ()) m Q X := by
  obtain ⟨elabBs, origBs, mapBs, wNPo, R, hnwE, hnwO, hnwM, hM24, hMLen, hELen, hOLen, hPoB,
          hm, hQ⟩ := h
  have hmE : (Eq (elabBs.At elabBuf) ⋆ (Eq (origBs.At origBuf) ⋆ Eq (mapBs.At mapBuf) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hmO : (Eq (origBs.At origBuf) ⋆ (Eq (elabBs.At elabBuf) ⋆ Eq (mapBs.At mapBuf) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hmM : (Eq (mapBs.At mapBuf) ⋆ (Eq (elabBs.At elabBuf) ⋆ Eq (origBs.At origBuf) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  dsimp only [Func.wp, emapCheckPosFn]
  refine wp_call_rd32_imm hnwM (by change 4 * 2 + 4 ≤ mapBs.length; omega) hmM ?_
  refine wp_call_rd32_imm hnwM (by change 4 * 3 + 4 ≤ mapBs.length; omega) hmM ?_
  refine wp_call_rd32_imm hnwM (by change 4 * 4 + 4 ≤ mapBs.length; omega) hmM ?_
  refine wp_call_rd32_imm hnwM (by change 4 * 5 + 4 ≤ mapBs.length; omega) hmM ?_
  t_wp_unfold
  generalize hN2 : BitVec.ofNat 64 (rdWord mapBs 2) = nPi
  generalize hN3 : BitVec.ofNat 64 (rdWord mapBs 3) = nFlop
  generalize hN4 : BitVec.ofNat 64 (rdWord mapBs 4) = nConnPo
  generalize hN5 : BitVec.ofNat 64 (rdWord mapBs 5) = nAnd
  have hT2 : nPi.toNat = rdWord mapBs 2 := by rw [← hN2]; exact bv64_ofNat_rdWord_toNat mapBs 2
  have hT3 : nFlop.toNat = rdWord mapBs 3 := by rw [← hN3]; exact bv64_ofNat_rdWord_toNat mapBs 3
  have hT4 : nConnPo.toNat = rdWord mapBs 4 := by rw [← hN4]; exact bv64_ofNat_rdWord_toNat mapBs 4
  have hT5 : nAnd.toNat = rdWord mapBs 5 := by rw [← hN5]; exact bv64_ofNat_rdWord_toNat mapBs 5
  have hO1 : (nPi + 6).toNat = 6 + rdWord mapBs 2 := by
    rw [bv64_add6 _ (by rw [hT2]; unfold emapTotalWords at hMLen; omega), hT2]; omega
  have hOPo : (nPi + 6 + nFlop).toNat = offEmapPo (rdWord mapBs 2) (rdWord mapBs 3) := by
    rw [bv64_add_toNat _ _ (by rw [hO1, hT3]; unfold emapTotalWords at hMLen; omega), hO1, hT3]
    unfold offEmapPo; omega
  have hOG : (nPi + 6 + nFlop + nConnPo).toNat =
      offEmapGate (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4) := by
    rw [bv64_add_toNat _ _ (by rw [hOPo, hT4]; unfold offEmapPo emapTotalWords at *; omega),
        hOPo, hT4]
    unfold offEmapPo offEmapGate; omega
  let oPo := offEmapPo (rdWord mapBs 2) (rdWord mapBs 3)
  let oG  := offEmapGate (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4)
  let P := fun j =>
    let poIdx := rdWord mapBs (oPo + j)
    let wLit  := rdWord elabBs (offElabPo.toNat + 2 * poIdx + 1)
    let rLit  := remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5) wLit
    let oLit  := rdWord origBs (offOrigOuts.toNat + 2 * j + 1)
    decide (rLit < maxOrigLit.toNat) && (rLit == oLit)
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nConnPo.toNat ∧
      rem = nConnPo.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ nConnPo.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨j, ⟨⟩⟩ m' hlt ⟨hm', hjLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have hjEq : j.toNat = rdWord mapBs 4 := by have := ule_true_iff.mp hDone; omega
    rw [hjEq] at hPref; exact hPref
  · have hjLt : j.toNat < rdWord mapBs 4 := by have := ule_false_iff.mp hMore; omega
    have hJ1 : (j + 1).toNat = j.toNat + 1 := bv64_add1 _ (by omega)
    have hPPos : (nPi + 6 + nFlop + j).toNat = oPo + j.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hOPo]; unfold offEmapPo emapTotalWords at *; omega), hOPo]
    refine wp_call_rd32 hnwM (by rw [hPPos]; unfold oPo offEmapPo emapTotalWords at *; omega)
      hmM ?_
    t_wp_unfold
    have hPoIdxLt : rdWord mapBs (oPo + j.toNat) < wNPo := by
      have := allRange_iff.mp hPoB j.toNat hjLt; simpa [oPo] using this
    have hPoIdx2 :
        (BitVec.ofNat 64 (rdWord mapBs (nPi + 6 + nFlop + j).toNat) <<< (1 : Nat)).toNat =
        2 * rdWord mapBs (oPo + j.toNat) := by
      rw [bv64_shl1 _ (by rw [bv64_ofNat_rdWord_toNat, hPPos]; omega),
          bv64_ofNat_rdWord_toNat, hPPos]
    have hEp0 : (offElabPo + (BitVec.ofNat 64
        (rdWord mapBs (nPi + 6 + nFlop + j).toNat) <<< (1 : Nat))).toNat =
        offElabPo.toNat + 2 * rdWord mapBs (oPo + j.toNat) := by
      rw [bv64_add_toNat _ _ (by rw [hPoIdx2]; omega), hPoIdx2]
    have hEp1 : (offElabPo + (BitVec.ofNat 64
        (rdWord mapBs (nPi + 6 + nFlop + j).toNat) <<< (1 : Nat)) + 1).toNat =
        offElabPo.toNat + 2 * rdWord mapBs (oPo + j.toNat) + 1 := by
      rw [bv64_add1 _ (by rw [hEp0]; omega), hEp0]
    refine wp_call_rd32 hnwE (by rw [hEp1]; omega) hmE ?_
    apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
    refine ⟨mapBs, _, hnwM,
      by rw [hT2, hT3]; unfold offEmapFlop emapTotalWords at *; omega,
      by rw [hOG, hT5]; unfold offEmapGate emapTotalWords at *; omega, hmM, ?_⟩
    t_wp_unfold
    refine ⟨fun hROk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hJ2 : (j <<< (1 : Nat)).toNat = 2 * j.toNat := bv64_shl1 _ (by omega)
    have hOo0 : (offOrigOuts + (j <<< (1 : Nat))).toNat = offOrigOuts.toNat + 2 * j.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hJ2]; omega), hJ2]
    have hOo1 : (offOrigOuts + (j <<< (1 : Nat)) + 1).toNat =
        offOrigOuts.toNat + 2 * j.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hOo0]; omega), hOo0]
    refine wp_call_rd32 hnwO (by rw [hOo1]; omega) hmO ?_
    t_wp_unfold
    refine ⟨fun hEq => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hRToNat : (BitVec.ofNat 64 (remapElabLitWords mapBs nPi.toNat nFlop.toNat
        (nPi + 6 + nFlop + nConnPo).toNat nAnd.toNat
        (BitVec.ofNat 64 (rdWord elabBs (offElabPo + (BitVec.ofNat 64
          (rdWord mapBs (nPi + 6 + nFlop + j).toNat) <<< (1 : Nat)) + 1).toNat)).toNat)).toNat =
        remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
          (rdWord elabBs (offElabPo.toNat + 2 * rdWord mapBs (oPo + j.toNat) + 1)) := by
      rw [hT2, hT3, hOG, hT5, bv64_ofNat_rdWord_toNat, hEp1, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (remapElabLitWords_lt_pow64 _ _ _ _ _ _)]
    have hRLt : remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
        (rdWord elabBs (offElabPo.toNat + 2 * rdWord mapBs (oPo + j.toNat) + 1)) <
        maxOrigLit.toNat := by
      have := ult_true_iff.mp hROk; rwa [hRToNat] at this
    have hREq : remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
        (rdWord elabBs (offElabPo.toNat + 2 * rdWord mapBs (oPo + j.toNat) + 1)) =
        rdWord origBs (offOrigOuts.toNat + 2 * j.toNat + 1) := by
      have := congrArg BitVec.toNat hEq
      rwa [hRToNat, bv64_ofNat_rdWord_toNat, hOo1] at this
    refine hlt (nConnPo.toNat - (j.toNat + 1)) (j + 1, ()) m (by omega)
      ⟨rfl, by dsimp only; rw [hJ1]; omega, by dsimp only; rw [hJ1], ?_⟩
    dsimp only; rw [hJ1, allRange, hPref, Bool.true_and]
    dsimp only [P]; rw [hREq] at hRLt ⊢; simp [hRLt]

private theorem emapCheckNexts_wp
    (elabBuf origBuf mapBuf offElabFlop offOrigLatchOuts maxOrigLit : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : emapCheckNextsSpec
      (elabBuf, origBuf, mapBuf, offElabFlop, offOrigLatchOuts, maxOrigLit, ()) m Q X) :
    Func.wp elabAigEnv emapCheckNextsFn.body
      (elabBuf, origBuf, mapBuf, offElabFlop, offOrigLatchOuts, maxOrigLit, ()) m Q X := by
  obtain ⟨elabBs, origBs, mapBs, R, hnwE, hnwO, hnwM, hM24, hMLen, hELen, hOLen, hm, hQ⟩ := h
  have hmE : (Eq (elabBs.At elabBuf) ⋆ (Eq (origBs.At origBuf) ⋆ Eq (mapBs.At mapBuf) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hmO : (Eq (origBs.At origBuf) ⋆ (Eq (elabBs.At elabBuf) ⋆ Eq (mapBs.At mapBuf) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hmM : (Eq (mapBs.At mapBuf) ⋆ (Eq (elabBs.At elabBuf) ⋆ Eq (origBs.At origBuf) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  dsimp only [Func.wp, emapCheckNextsFn]
  refine wp_call_rd32_imm hnwM (by change 4 * 2 + 4 ≤ mapBs.length; omega) hmM ?_
  refine wp_call_rd32_imm hnwM (by change 4 * 3 + 4 ≤ mapBs.length; omega) hmM ?_
  refine wp_call_rd32_imm hnwM (by change 4 * 4 + 4 ≤ mapBs.length; omega) hmM ?_
  refine wp_call_rd32_imm hnwM (by change 4 * 5 + 4 ≤ mapBs.length; omega) hmM ?_
  t_wp_unfold
  generalize hN2 : BitVec.ofNat 64 (rdWord mapBs 2) = nPi
  generalize hN3 : BitVec.ofNat 64 (rdWord mapBs 3) = nFlop
  generalize hN4 : BitVec.ofNat 64 (rdWord mapBs 4) = nConnPo
  generalize hN5 : BitVec.ofNat 64 (rdWord mapBs 5) = nAnd
  have hT2 : nPi.toNat = rdWord mapBs 2 := by rw [← hN2]; exact bv64_ofNat_rdWord_toNat mapBs 2
  have hT3 : nFlop.toNat = rdWord mapBs 3 := by rw [← hN3]; exact bv64_ofNat_rdWord_toNat mapBs 3
  have hT4 : nConnPo.toNat = rdWord mapBs 4 := by rw [← hN4]; exact bv64_ofNat_rdWord_toNat mapBs 4
  have hT5 : nAnd.toNat = rdWord mapBs 5 := by rw [← hN5]; exact bv64_ofNat_rdWord_toNat mapBs 5
  have hO1 : (nPi + 6).toNat = 6 + rdWord mapBs 2 := by
    rw [bv64_add6 _ (by rw [hT2]; unfold emapTotalWords at hMLen; omega), hT2]; omega
  have hO2 : (nPi + 6 + nFlop).toNat = 6 + rdWord mapBs 2 + rdWord mapBs 3 := by
    rw [bv64_add_toNat _ _ (by rw [hO1, hT3]; unfold emapTotalWords at hMLen; omega), hO1, hT3]
  have hOG : (nPi + 6 + nFlop + nConnPo).toNat =
      offEmapGate (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4) := by
    rw [bv64_add_toNat _ _ (by rw [hO2, hT4]; unfold emapTotalWords at hMLen; omega), hO2, hT4]
    unfold offEmapGate; omega
  let oG := offEmapGate (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4)
  let P := fun u =>
    let wLit := rdWord elabBs (offElabFlop.toNat + 3 * u + 2)
    let rLit := remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5) wLit
    let oLit := rdWord origBs (offOrigLatchOuts.toNat + 2 * u + 1)
    decide (rLit < maxOrigLit.toNat) && (rLit == oLit)
  refine wp_loop_group (fun rem xs m' => m' = m ∧ xs.1.toNat ≤ nFlop.toNat ∧
      rem = nFlop.toNat - xs.1.toNat ∧ allRange xs.1.toNat P = true) ?_
    (fun J hJ => by
      t_wp_unfold
      exact hJ nFlop.toNat (0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, rfl⟩)
  intro J rem ⟨u, ⟨⟩⟩ m' hlt ⟨hm', huLe, hrem, hPref⟩
  subst m'; dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hDone => hQ 1#64 fun _ => ?_, fun hMore => ?_⟩
  · have huEq : u.toNat = rdWord mapBs 3 := by have := ule_true_iff.mp hDone; omega
    rw [huEq] at hPref; exact hPref
  · have huLt : u.toNat < rdWord mapBs 3 := by have := ule_false_iff.mp hMore; omega
    have hU1 : (u + 1).toNat = u.toNat + 1 := bv64_add1 _ (by omega)
    have hU3 : (u * 3).toNat = 3 * u.toNat := bv64_mul3 _ (by omega)
    have hEf0 : (offElabFlop + u * 3).toNat = offElabFlop.toNat + 3 * u.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hU3]; omega), hU3]
    have hEf2 : (offElabFlop + u * 3 + 2).toNat = offElabFlop.toNat + 3 * u.toNat + 2 := by
      rw [bv64_add2 _ (by rw [hEf0]; omega), hEf0]
    refine wp_call_rd32 hnwE (by rw [hEf2]; omega) hmE ?_
    apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
    refine ⟨mapBs, _, hnwM,
      by rw [hT2, hT3]; unfold offEmapFlop emapTotalWords at *; omega,
      by rw [hOG, hT5]; unfold offEmapGate emapTotalWords at *; omega, hmM, ?_⟩
    t_wp_unfold
    refine ⟨fun hROk => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hU2 : (u <<< (1 : Nat)).toNat = 2 * u.toNat := bv64_shl1 _ (by omega)
    have hOl0 : (offOrigLatchOuts + (u <<< (1 : Nat))).toNat =
        offOrigLatchOuts.toNat + 2 * u.toNat := by
      rw [bv64_add_toNat _ _ (by rw [hU2]; omega), hU2]
    have hOl1 : (offOrigLatchOuts + (u <<< (1 : Nat)) + 1).toNat =
        offOrigLatchOuts.toNat + 2 * u.toNat + 1 := by
      rw [bv64_add1 _ (by rw [hOl0]; omega), hOl0]
    refine wp_call_rd32 hnwO (by rw [hOl1]; omega) hmO ?_
    t_wp_unfold
    refine ⟨fun hEq => ?_, fun _ => hQ 0#64 (fun h => absurd rfl h)⟩
    have hRToNat : (BitVec.ofNat 64 (remapElabLitWords mapBs nPi.toNat nFlop.toNat
        (nPi + 6 + nFlop + nConnPo).toNat nAnd.toNat
        (BitVec.ofNat 64 (rdWord elabBs (offElabFlop + u * 3 + 2).toNat)).toNat)).toNat =
        remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
          (rdWord elabBs (offElabFlop.toNat + 3 * u.toNat + 2)) := by
      rw [hT2, hT3, hOG, hT5, bv64_ofNat_rdWord_toNat, hEf2, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (remapElabLitWords_lt_pow64 _ _ _ _ _ _)]
    have hRLt : remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
        (rdWord elabBs (offElabFlop.toNat + 3 * u.toNat + 2)) < maxOrigLit.toNat := by
      have := ult_true_iff.mp hROk; rwa [hRToNat] at this
    have hREq : remapElabLitWords mapBs (rdWord mapBs 2) (rdWord mapBs 3) oG (rdWord mapBs 5)
        (rdWord elabBs (offElabFlop.toNat + 3 * u.toNat + 2)) =
        rdWord origBs (offOrigLatchOuts.toNat + 2 * u.toNat + 1) := by
      have := congrArg BitVec.toNat hEq
      rwa [hRToNat, bv64_ofNat_rdWord_toNat, hOl1] at this
    refine hlt (nFlop.toNat - (u.toNat + 1)) (u + 1, ()) m (by omega)
      ⟨rfl, by dsimp only; rw [hU1]; omega, by dsimp only; rw [hU1], ?_⟩
    dsimp only; rw [hU1, allRange, hPref, Bool.true_and]
    dsimp only [P]; rw [hREq] at hRLt ⊢; simp [hRLt]

private theorem elabToMiterCheck_wp
    (elabBuf elabLen origBuf origLen mapBuf mapLen : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : elabToMiterCheckSpec (elabBuf, elabLen, origBuf, origLen, mapBuf, mapLen, ()) m Q X) :
    Func.wp elabAigEnv elabToMiterCheckFn.body
      (elabBuf, elabLen, origBuf, origLen, mapBuf, mapLen, ()) m Q X := by
  obtain ⟨elabBs, origBs, mapBs, R, hELen, hOLen, hMLen, hnwE, hnwO, hnwM, hm, hQ⟩ := h
  have hmE : (Eq (elabBs.At elabBuf) ⋆ (Eq (origBs.At origBuf) ⋆ Eq (mapBs.At mapBuf) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hmO : (Eq (origBs.At origBuf) ⋆ (Eq (elabBs.At elabBuf) ⋆ Eq (mapBs.At mapBuf) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hmM : (Eq (mapBs.At mapBuf) ⋆ (Eq (elabBs.At elabBuf) ⋆ Eq (origBs.At origBuf) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  dsimp only [Func.wp, elabToMiterCheckFn]
  t_wp_unfold
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hE32 => ?_⟩
  have hELen32 : 32 ≤ elabBs.length := by have := ult_false_iff.mp hE32; rwa [hELen] at this
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hO20 => ?_⟩
  have hOLen20 : 20 ≤ origBs.length := by have := ult_false_iff.mp hO20; rwa [hOLen] at this
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hM24 => ?_⟩
  have hMLen24 : 24 ≤ mapBs.length := by have := ult_false_iff.mp hM24; rwa [hMLen] at this
  -- Check magics and versions
  refine wp_call_rd32_imm hnwE (by change 4 * 0 + 4 ≤ elabBs.length; omega) hmE ?_
  t_wp_unfold
  refine ⟨fun hEMag => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hEMagEq : rdWord elabBs 0 = elabAigMagic := by
    have h0 := congrArg BitVec.toNat hEMag; rw [bv64_ofNat_rdWord_toNat] at h0; exact h0
  refine wp_call_rd32_imm hnwE (by change 4 * 1 + 4 ≤ elabBs.length; omega) hmE ?_
  t_wp_unfold
  refine ⟨fun hEVer => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hEVerEq : rdWord elabBs 1 = elabAigVersion := by
    have h0 := congrArg BitVec.toNat hEVer; rw [bv64_ofNat_rdWord_toNat] at h0; exact h0
  refine wp_call_rd32_imm hnwO (by change 4 * 0 + 4 ≤ origBs.length; omega) hmO ?_
  t_wp_unfold
  refine ⟨fun hOMag => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hOMagEq : rdWord origBs 0 = cec2Magic.toNat := by
    have h0 := congrArg BitVec.toNat hOMag; rw [bv64_ofNat_rdWord_toNat] at h0; exact h0
  refine wp_call_rd32_imm hnwO (by change 4 * 1 + 4 ≤ origBs.length; omega) hmO ?_
  t_wp_unfold
  refine ⟨fun hOVer => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hOVerEq : rdWord origBs 1 = cec2Version.toNat := by
    have h0 := congrArg BitVec.toNat hOVer; rw [bv64_ofNat_rdWord_toNat] at h0; exact h0
  refine wp_call_rd32_imm hnwM (by change 4 * 0 + 4 ≤ mapBs.length; omega) hmM ?_
  t_wp_unfold
  refine ⟨fun hMMag => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hMMagEq : rdWord mapBs 0 = emapMagic := by
    have h0 := congrArg BitVec.toNat hMMag; rw [bv64_ofNat_rdWord_toNat] at h0; exact h0
  refine wp_call_rd32_imm hnwM (by change 4 * 1 + 4 ≤ mapBs.length; omega) hmM ?_
  t_wp_unfold
  refine ⟨fun hMVer => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hMVerEq : rdWord mapBs 1 = emapVersion := by
    have h0 := congrArg BitVec.toNat hMVer; rw [bv64_ofNat_rdWord_toNat] at h0; exact h0
  -- Read all 13 header dimension words
  refine wp_call_rd32_imm hnwE (by change 4 * 2 + 4 ≤ elabBs.length; omega) hmE ?_
  refine wp_call_rd32_imm hnwE (by change 4 * 3 + 4 ≤ elabBs.length; omega) hmE ?_
  refine wp_call_rd32_imm hnwE (by change 4 * 4 + 4 ≤ elabBs.length; omega) hmE ?_
  refine wp_call_rd32_imm hnwE (by change 4 * 5 + 4 ≤ elabBs.length; omega) hmE ?_
  refine wp_call_rd32_imm hnwE (by change 4 * 6 + 4 ≤ elabBs.length; omega) hmE ?_
  refine wp_call_rd32_imm hnwE (by change 4 * 7 + 4 ≤ elabBs.length; omega) hmE ?_
  refine wp_call_rd32_imm hnwO (by change 4 * 2 + 4 ≤ origBs.length; omega) hmO ?_
  refine wp_call_rd32_imm hnwO (by change 4 * 3 + 4 ≤ origBs.length; omega) hmO ?_
  refine wp_call_rd32_imm hnwO (by change 4 * 4 + 4 ≤ origBs.length; omega) hmO ?_
  refine wp_call_rd32_imm hnwM (by change 4 * 2 + 4 ≤ mapBs.length; omega) hmM ?_
  refine wp_call_rd32_imm hnwM (by change 4 * 3 + 4 ≤ mapBs.length; omega) hmM ?_
  refine wp_call_rd32_imm hnwM (by change 4 * 4 + 4 ≤ mapBs.length; omega) hmM ?_
  refine wp_call_rd32_imm hnwM (by change 4 * 5 + 4 ≤ mapBs.length; omega) hmM ?_
  t_wp_unfold
  have hEB2 := rdWord_lt_pow32 elabBs 2; have hEB3 := rdWord_lt_pow32 elabBs 3
  have hEB4 := rdWord_lt_pow32 elabBs 4; have hEB5 := rdWord_lt_pow32 elabBs 5
  have hEB6 := rdWord_lt_pow32 elabBs 6; have hEB7 := rdWord_lt_pow32 elabBs 7
  have hOB2 := rdWord_lt_pow32 origBs 2; have hOB3 := rdWord_lt_pow32 origBs 3
  have hOB4 := rdWord_lt_pow32 origBs 4
  have hMB2 := rdWord_lt_pow32 mapBs 2;  have hMB3 := rdWord_lt_pow32 mapBs 3
  have hMB4 := rdWord_lt_pow32 mapBs 4;  have hMB5 := rdWord_lt_pow32 mapBs 5
  generalize hEN2 : BitVec.ofNat 64 (rdWord elabBs 2) = numNets
  generalize hEN3 : BitVec.ofNat 64 (rdWord elabBs 3) = nPi
  generalize hEN4 : BitVec.ofNat 64 (rdWord elabBs 4) = nFlop
  generalize hEN5 : BitVec.ofNat 64 (rdWord elabBs 5) = nPo
  generalize hEN6 : BitVec.ofNat 64 (rdWord elabBs 6) = nAnd
  generalize hEN7 : BitVec.ofNat 64 (rdWord elabBs 7) = nOp
  generalize hON2 : BitVec.ofNat 64 (rdWord origBs 2) = origNPi
  generalize hON3 : BitVec.ofNat 64 (rdWord origBs 3) = origNGates
  generalize hON4 : BitVec.ofNat 64 (rdWord origBs 4) = origNOut
  generalize hMN2 : BitVec.ofNat 64 (rdWord mapBs 2) = mNPi
  generalize hMN3 : BitVec.ofNat 64 (rdWord mapBs 3) = mNFlop
  generalize hMN4 : BitVec.ofNat 64 (rdWord mapBs 4) = nConnPo
  generalize hMN5 : BitVec.ofNat 64 (rdWord mapBs 5) = mNAnd
  have hET2 : numNets.toNat = rdWord elabBs 2 := by rw [← hEN2]; exact bv64_ofNat_rdWord_toNat _ _
  have hET3 : nPi.toNat = rdWord elabBs 3 := by rw [← hEN3]; exact bv64_ofNat_rdWord_toNat _ _
  have hET4 : nFlop.toNat = rdWord elabBs 4 := by rw [← hEN4]; exact bv64_ofNat_rdWord_toNat _ _
  have hET5 : nPo.toNat = rdWord elabBs 5 := by rw [← hEN5]; exact bv64_ofNat_rdWord_toNat _ _
  have hET6 : nAnd.toNat = rdWord elabBs 6 := by rw [← hEN6]; exact bv64_ofNat_rdWord_toNat _ _
  have hET7 : nOp.toNat = rdWord elabBs 7 := by rw [← hEN7]; exact bv64_ofNat_rdWord_toNat _ _
  have hOT2 : origNPi.toNat = rdWord origBs 2 := by rw [← hON2]; exact bv64_ofNat_rdWord_toNat _ _
  have hOT3 : origNGates.toNat = rdWord origBs 3 := by
    rw [← hON3]; exact bv64_ofNat_rdWord_toNat _ _
  have hOT4 : origNOut.toNat = rdWord origBs 4 := by rw [← hON4]; exact bv64_ofNat_rdWord_toNat _ _
  have hMT2 : mNPi.toNat = rdWord mapBs 2 := by rw [← hMN2]; exact bv64_ofNat_rdWord_toNat _ _
  have hMT3 : mNFlop.toNat = rdWord mapBs 3 := by rw [← hMN3]; exact bv64_ofNat_rdWord_toNat _ _
  have hMT4 : nConnPo.toNat = rdWord mapBs 4 := by rw [← hMN4]; exact bv64_ofNat_rdWord_toNat _ _
  have hMT5 : mNAnd.toNat = rdWord mapBs 5 := by rw [← hMN5]; exact bv64_ofNat_rdWord_toNat _ _
  -- Check ELAG bounds & exact length
  have hV0 : (nPi + nFlop).toNat = rdWord elabBs 3 + rdWord elabBs 4 :=
    bv64_add_toNat _ _ (by omega) |>.trans (by rw [hET3, hET4])
  have hV1 : (nPi + nFlop + 1).toNat = rdWord elabBs 3 + rdWord elabBs 4 + 1 :=
    bv64_add1 _ (by rw [hV0]; omega) |>.trans (by rw [hV0])
  have hVTot : (nPi + nFlop + 1 + nAnd).toNat =
      rdWord elabBs 3 + rdWord elabBs 4 + 1 + rdWord elabBs 6 :=
    bv64_add_toNat _ _ (by rw [hV1, hET6]; omega) |>.trans (by rw [hV1, hET6])
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hVOk => ?_⟩
  have hMaxVar : rdWord elabBs 3 + rdWord elabBs 4 + 1 + rdWord elabBs 6 ≤ elabAigMaxVar := by
    have := ult_false_iff.mp hVOk; rwa [hVTot] at this
  have hNAnd2 : (nAnd <<< (1 : Nat)).toNat = 2 * rdWord elabBs 6 := by
    rw [bv64_shl1 _ (by omega), hET6]
  have hON : ((nAnd <<< (1 : Nat)) + 8).toNat = offNet (rdWord elabBs 6) := by
    rw [bv64_add8 _ (by rw [hNAnd2]; omega), hNAnd2]; unfold offNet; omega
  have hOP : (((nAnd <<< (1 : Nat)) + 8) + numNets).toNat =
      offPi (rdWord elabBs 6) (rdWord elabBs 2) := by
    rw [bv64_add_toNat _ _ (by rw [hON, hET2]; unfold offNet; omega), hON, hET2]; rfl
  have hOF : ((((nAnd <<< (1 : Nat)) + 8) + numNets) + nPi).toNat =
      offFlop (rdWord elabBs 6) (rdWord elabBs 2) (rdWord elabBs 3) := by
    rw [bv64_add_toNat _ _ (by rw [hOP, hET3]; unfold offPi offNet; omega), hOP, hET3]; rfl
  have hFl3 : (nFlop * 3).toNat = 3 * rdWord elabBs 4 := by
    rw [bv64_mul3 nFlop (by omega), hET4]
  have hOO : (((((nAnd <<< (1 : Nat)) + 8) + numNets) + nPi) + nFlop * 3).toNat =
      offPo (rdWord elabBs 6) (rdWord elabBs 2) (rdWord elabBs 3) (rdWord elabBs 4) := by
    rw [bv64_add_toNat _ _ (by rw [hOF, hFl3]; unfold offFlop offPi offNet; omega), hOF, hFl3]; rfl
  have hPo2 : (nPo <<< (1 : Nat)).toNat = 2 * rdWord elabBs 5 := by
    rw [bv64_shl1 _ (by omega), hET5]
  have hOOp : ((((((nAnd <<< (1 : Nat)) + 8) + numNets) + nPi) + nFlop * 3) +
      (nPo <<< (1 : Nat))).toNat =
      offOp (rdWord elabBs 6) (rdWord elabBs 2) (rdWord elabBs 3)
        (rdWord elabBs 4) (rdWord elabBs 5) := by
    rw [bv64_add_toNat _ _ (by rw [hOO, hPo2]; unfold offPo offFlop offPi offNet; omega),
        hOO, hPo2]; rfl
  have hOp4 : (nOp <<< (2 : Nat)).toNat = 4 * rdWord elabBs 7 := by
    rw [bv64_shl2 _ (by omega), hET7]
  have hETotW : (((((((nAnd <<< (1 : Nat)) + 8) + numNets) + nPi) + nFlop * 3) +
      (nPo <<< (1 : Nat))) + (nOp <<< (2 : Nat))).toNat =
      elabAigTotalWords (rdWord elabBs 2) (rdWord elabBs 3) (rdWord elabBs 4) (rdWord elabBs 5)
        (rdWord elabBs 6) (rdWord elabBs 7) := by
    rw [bv64_add_toNat _ _ (by rw [hOOp, hOp4]; unfold offOp offPo offFlop offPi offNet; omega),
        hOOp, hOp4]
    unfold elabAigTotalWords offOp offPo offFlop offPi offNet; omega
  have hETotB : ((((((((nAnd <<< (1 : Nat)) + 8) + numNets) + nPi) + nFlop * 3) +
      (nPo <<< (1 : Nat))) + (nOp <<< (2 : Nat))) <<< (2 : Nat)).toNat =
      4 * elabAigTotalWords (rdWord elabBs 2) (rdWord elabBs 3) (rdWord elabBs 4) (rdWord elabBs 5)
        (rdWord elabBs 6) (rdWord elabBs 7) := by
    rw [bv64_shl2 _ (by rw [hETotW]; unfold elabAigTotalWords; omega), hETotW]
  refine ⟨fun hELenEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hElabBsLen : elabBs.length = 4 * elabAigTotalWords (rdWord elabBs 2) (rdWord elabBs 3)
      (rdWord elabBs 4) (rdWord elabBs 5) (rdWord elabBs 6) (rdWord elabBs 7) := by
    have := congrArg BitVec.toNat hELenEq; rw [hELen, hETotB] at this; exact this
  -- Check CEC2 bounds & exact length
  have hONd0 : (origNPi + 1).toNat = rdWord origBs 2 + 1 :=
    bv64_add1 _ (by omega) |>.trans (by rw [hOT2])
  have hONdTot : (origNPi + 1 + origNGates).toNat = rdWord origBs 2 + 1 + rdWord origBs 3 :=
    bv64_add_toNat _ _ (by rw [hONd0, hOT3]; omega) |>.trans (by rw [hONd0, hOT3])
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hONdOk => ?_⟩
  have hONdLt : rdWord origBs 2 + 1 + rdWord origBs 3 < cecMaxNodes := by
    have := ule_false_iff.mp hONdOk; rwa [hONdTot] at this
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hOOutGe1 => ?_⟩
  have hOOut1 : 1 ≤ rdWord origBs 4 := by have := ult_false_iff.mp hOOutGe1; rwa [hOT4] at this
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hOOutLe => ?_⟩
  have hOOutMax : rdWord origBs 4 ≤ cecMaxOut := by
    have := ult_false_iff.mp hOOutLe; rwa [hOT4] at this
  have hOG2 : (origNGates <<< (1 : Nat)).toNat = 2 * rdWord origBs 3 := by
    rw [bv64_shl1 _ (by omega), hOT3]
  have hOffOrigOuts : ((origNGates <<< (1 : Nat)) + 5).toNat = offCec2Outs (rdWord origBs 3) := by
    rw [bv64_add5 _ (by rw [hOG2]; omega), hOG2]; unfold offCec2Outs; omega
  have hOOut2 : (origNOut <<< (1 : Nat)).toNat = 2 * rdWord origBs 4 := by
    rw [bv64_shl1 _ (by omega), hOT4]
  have hOTotW : (((origNGates <<< (1 : Nat)) + 5) + (origNOut <<< (1 : Nat))).toNat =
      offCec2Outs (rdWord origBs 3) + 2 * rdWord origBs 4 := by
    rw [bv64_add_toNat _ _ (by rw [hOffOrigOuts, hOOut2]; unfold offCec2Outs; omega),
        hOffOrigOuts, hOOut2]
  have hOTotB :
      ((((origNGates <<< (1 : Nat)) + 5) + (origNOut <<< (1 : Nat))) <<< (2 : Nat)).toNat =
      4 * (offCec2Outs (rdWord origBs 3) + 2 * rdWord origBs 4) := by
    rw [bv64_shl2 _ (by rw [hOTotW]; unfold offCec2Outs; omega), hOTotW]
  refine ⟨fun hOLenEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hOrigBsLen : origBs.length = 4 * (offCec2Outs (rdWord origBs 3) + 2 * rdWord origBs 4) := by
    have := congrArg BitVec.toNat hOLenEq; rw [hOLen, hOTotB] at this; exact this
  -- Check EMAP dimension matches & exact length
  refine ⟨fun hPiEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hMPiEq : rdWord mapBs 2 = rdWord elabBs 3 := by
    have := congrArg BitVec.toNat hPiEq; rwa [hMT2, hET3] at this
  refine ⟨fun hFlEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hMFlEq : rdWord mapBs 3 = rdWord elabBs 4 := by
    have := congrArg BitVec.toNat hFlEq; rwa [hMT3, hET4] at this
  refine ⟨fun hAndEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hMAndEq : rdWord mapBs 5 = rdWord elabBs 6 := by
    have := congrArg BitVec.toNat hAndEq; rwa [hMT5, hET6] at this
  have hOutSum : (nConnPo + nFlop).toNat = rdWord mapBs 4 + rdWord elabBs 4 :=
    bv64_add_toNat _ _ (by omega) |>.trans (by rw [hMT4, hET4])
  refine ⟨fun hOutEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hMOutEq : rdWord mapBs 4 + rdWord elabBs 4 = rdWord origBs 4 := by
    have := congrArg BitVec.toNat hOutEq; rwa [hOutSum, hOT4] at this
  have hMFlOff : (nPi + 6).toNat = offEmapFlop (rdWord elabBs 3) := by
    rw [bv64_add6 _ (by omega), hET3]; unfold offEmapFlop; omega
  have hMPoOff : (nPi + 6 + nFlop).toNat = offEmapPo (rdWord elabBs 3) (rdWord elabBs 4) := by
    rw [bv64_add_toNat _ _ (by rw [hMFlOff, hET4]; unfold offEmapFlop; omega), hMFlOff, hET4]
    unfold offEmapFlop offEmapPo; omega
  have hMGateOff : (nPi + 6 + nFlop + nConnPo).toNat =
      offEmapGate (rdWord elabBs 3) (rdWord elabBs 4) (rdWord mapBs 4) := by
    rw [bv64_add_toNat _ _ (by rw [hMPoOff, hMT4]; unfold offEmapPo; omega), hMPoOff, hMT4]
    unfold offEmapPo offEmapGate; omega
  have hMTotW : (nPi + 6 + nFlop + nConnPo + nAnd).toNat =
      emapTotalWords (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4) (rdWord mapBs 5) := by
    rw [bv64_add_toNat _ _ (by rw [hMGateOff, hET6]; unfold offEmapGate; omega), hMGateOff, hET6]
    unfold emapTotalWords offEmapGate; omega
  have hMTotB : ((nPi + 6 + nFlop + nConnPo + nAnd) <<< (2 : Nat)).toNat =
      4 * emapTotalWords (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4) (rdWord mapBs 5) := by
    rw [bv64_shl2 _ (by rw [hMTotW]; unfold emapTotalWords; omega), hMTotW]
  refine ⟨fun hMLenEq => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hMapBsLen : mapBs.length =
      4 * emapTotalWords (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4) (rdWord mapBs 5) := by
    have := congrArg BitVec.toNat hMLenEq; rw [hMLen, hMTotB] at this; exact this
  -- Derived offsets
  have hOrigBase : ((origNPi + 1) <<< (1 : Nat)).toNat = 2 * (rdWord origBs 2 + 1) := by
    rw [bv64_shl1 _ (by rw [hONd0]; omega), hONd0]
  have hMaxOrigLit : (((origNPi + 1) <<< (1 : Nat)) + (origNGates <<< (1 : Nat))).toNat =
      2 * (rdWord origBs 2 + 1) + 2 * rdWord origBs 3 := by
    rw [bv64_add_toNat _ _ (by rw [hOrigBase, hOG2]; omega), hOrigBase, hOG2]
  have hCPo2 : (nConnPo <<< (1 : Nat)).toNat = 2 * rdWord mapBs 4 := by
    rw [bv64_shl1 _ (by omega), hMT4]
  have hOffOrigLatch :
      (((origNGates <<< (1 : Nat)) + 5) + (nConnPo <<< (1 : Nat))).toNat =
      offCec2Outs (rdWord origBs 3) + 2 * rdWord mapBs 4 := by
    rw [bv64_add_toNat _ _ (by rw [hOffOrigOuts, hCPo2]; unfold offCec2Outs; omega),
        hOffOrigOuts, hCPo2]
  -- Call 1: emap_check_pis
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨mapBs, _, hnwM,
    by rw [hET3, hMapBsLen]; unfold offEmapPi emapTotalWords; omega, hmM, fun r1 hr1 => ?_⟩
  t_wp_unfold
  refine ⟨fun hb1 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS1 : allRange (rdWord elabBs 3) (fun i =>
      let e := rdWord mapBs (offEmapPi + i)
      e < 2 * (rdWord origBs 2 + 1) + 2 * rdWord origBs 3 || e == emapDead) = true := by
    have := hr1 hb1; rwa [hET3, hMaxOrigLit] at this
  -- Call 2: elab_aig_check_nets for flopMap
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨mapBs, _, hnwM,
    by rw [hMFlOff, hET4, hMapBsLen]; unfold offEmapFlop emapTotalWords; omega, hmM,
    fun r2 hr2 => ?_⟩
  t_wp_unfold
  refine ⟨fun hb2 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS2 : allRange (rdWord elabBs 4) (fun u =>
      rdWord mapBs (offEmapFlop (rdWord elabBs 3) + u) <
        2 * (rdWord origBs 2 + 1) + 2 * rdWord origBs 3) = true := by
    have := hr2 hb2; rwa [hMFlOff, hET4, hMaxOrigLit] at this
  -- Call 3: elab_aig_check_nets for poMap
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨mapBs, _, hnwM,
    by rw [hMPoOff, hMT4, hMapBsLen]; unfold offEmapPo emapTotalWords; omega, hmM,
    fun r3 hr3 => ?_⟩
  t_wp_unfold
  refine ⟨fun hb3 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS3 : allRange (rdWord mapBs 4) (fun j =>
      rdWord mapBs (offEmapPo (rdWord elabBs 3) (rdWord elabBs 4) + j) <
        rdWord elabBs 5) = true := by
    have := hr3 hb3; rwa [hMPoOff, hMT4, hET5] at this
  -- Call 4: emap_check_gates
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨elabBs, origBs, mapBs, R, hnwE, hnwO, hnwM, hMLen24, by omega,
    by rw [hElabBsLen]; unfold offAnds elabAigTotalWords; omega,
    by rw [hOT3, hOrigBsLen]; unfold offCec2Gates offCec2Outs; omega, hm, fun r4 hr4 => ?_⟩
  t_wp_unfold
  refine ⟨fun hb4 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS4 : checkEmapGatesSection elabBs origBs mapBs
      (rdWord elabBs 3) (rdWord elabBs 4)
      (offEmapGate (rdWord elabBs 3) (rdWord elabBs 4) (rdWord mapBs 4))
      (rdWord elabBs 6) (2 * (rdWord origBs 2 + 1)) (rdWord origBs 3)
      (2 * (rdWord origBs 2 + 1) + 2 * rdWord origBs 3) = true := by
    have := hr4 hb4; rwa [hMPiEq, hMFlEq, hMAndEq, hOrigBase, hOT3, hMaxOrigLit] at this
  -- Call 5: emap_check_pos
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨elabBs, origBs, mapBs, rdWord elabBs 5, R, hnwE, hnwO, hnwM, hMLen24, by omega,
    by rw [hOO, hElabBsLen]; unfold offPo offFlop offPi offNet elabAigTotalWords; omega,
    by rw [hOffOrigOuts, hOrigBsLen]; unfold offCec2Outs; omega,
    by rwa [hMPiEq, hMFlEq], hm, fun r5 hr5 => ?_⟩
  t_wp_unfold
  refine ⟨fun hb5 => ?_, fun _ => hQ 0#64 (fun h => by cases h)⟩
  have hS5 : checkEmapPosSection elabBs origBs mapBs
      (rdWord elabBs 3) (rdWord elabBs 4) (rdWord mapBs 4) (rdWord elabBs 6)
      (offPo (rdWord elabBs 6) (rdWord elabBs 2) (rdWord elabBs 3) (rdWord elabBs 4))
      (offCec2Outs (rdWord origBs 3))
      (2 * (rdWord origBs 2 + 1) + 2 * rdWord origBs 3) = true := by
    have := hr5 hb5; rwa [hMPiEq, hMFlEq, hMAndEq, hOO, hOffOrigOuts, hMaxOrigLit] at this
  -- Call 6: emap_check_nexts
  apply wp_call_elab; dsimp only [vals, Arg.val, elabAigEnv]
  refine ⟨elabBs, origBs, mapBs, R, hnwE, hnwO, hnwM, hMLen24, by omega,
    by rw [hOF, hElabBsLen]; unfold offFlop offPi offNet elabAigTotalWords; omega,
    by rw [hOffOrigLatch, hOrigBsLen]; unfold offCec2Outs; omega, hm, fun r6 hr6 => ?_⟩
  t_wp_unfold
  refine hQ r6 fun h1 => ?_
  have hS6 : checkEmapNextsSection elabBs origBs mapBs
      (rdWord elabBs 3) (rdWord elabBs 4) (rdWord mapBs 4) (rdWord elabBs 6)
      (offFlop (rdWord elabBs 6) (rdWord elabBs 2) (rdWord elabBs 3))
      (offCec2Outs (rdWord origBs 3) + 2 * rdWord mapBs 4)
      (2 * (rdWord origBs 2 + 1) + 2 * rdWord origBs 3) = true := by
    have := hr6 (by rw [h1]; decide)
    rwa [hMPiEq, hMFlEq, hMAndEq, hOF, hOffOrigLatch, hMaxOrigLit] at this
  unfold checkElabToMiterWire checkEmapBoundsSection
  simp [hEMagEq, hEVerEq, hOMagEq, hOVerEq, hMMagEq, hMVerEq,
        hElabBsLen, Nat.not_lt.mpr hMaxVar, hOrigBsLen, hONdLt, hOOutMax,
        hMapBsLen, hMPiEq, hMFlEq, hMAndEq, hMOutEq, hS1, hS2, hS3, hS4, hS5, hS6]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · unfold elabAigTotalWords; omega
  · unfold offCec2Outs; omega
  · unfold emapTotalWords; omega
  · omega

/-! ## 4. Closed `17`-Function Module Soundness (`ModuleOk elabAigEnv elabAigMod`) -/

/-- Closed QBE-IR module soundness certificate for all `17` functions of `elabAigMod` (`<= std3`).
-/
theorem elabAigMod_ok : ModuleOk elabAigEnv elabAigMod :=
  Module.moduleOk_of_checkAcyclic elabAigMod_acyclic
    (fun f hf => by
      simp only [elabAigMod, List.mem_append] at hf
      rcases hf with hBase | hExt
      · exact elabAigBase_wf f hBase
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hExt
        rcases hExt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact cec2CheckAndFold_wf
        · exact cec2CheckAnd_wf
        · exact emapRemapLit_wf
        · exact emapCheckPis_wf
        · exact emapCheckGates_wf
        · exact emapCheckPos_wf
        · exact emapCheckNexts_wf
        · exact elabToMiterCheck_wf)
    (fun f hf xs m Q X hc => by
      simp only [elabAigMod, List.mem_append] at hf
      rcases hf with hBase | hExt
      · exact elabAigBase_wp f hBase xs m Q X hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hExt
        rcases hExt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases xs with ⟨a, b, c, ⟨⟩⟩; exact cec2CheckAndFold_wp a b c m Q X hc
        · rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; exact cec2CheckAnd_wp a b c d e g m Q X hc
        · rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; exact emapRemapLit_wp a b c d e g m Q X hc
        · rcases xs with ⟨a, b, c, ⟨⟩⟩; exact emapCheckPis_wp a b c m Q X hc
        · rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; exact emapCheckGates_wp a b c d e g m Q X hc
        · rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; exact emapCheckPos_wp a b c d e g m Q X hc
        · rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; exact emapCheckNexts_wp a b c d e g m Q X hc
        · rcases xs with ⟨a, b, c, d, e, g, ⟨⟩⟩; exact elabToMiterCheck_wp a b c d e g m Q X hc)

end

end LeanQbe.T.Examples.Cec.ElabAigNative
