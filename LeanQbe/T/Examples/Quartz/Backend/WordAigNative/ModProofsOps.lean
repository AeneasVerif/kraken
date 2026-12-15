/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModProgram
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ProofsOps
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Modular Statement & Table WP Proofs (`Quartz.Backend.WordAigNative.ModProofsOps`)

Proves the separation-logic WP specifications for the first 7 functions of `modWordFns`:
- `mwCheckCecWf_wp` (`mw_check_cec_wf`)
- `mwCheckFnSpan_wp` (`mw_check_fn_span`)
- `mwCheckPkgTable_wp` (`mw_check_pkg_table`)
- `mwCheckWireLo_wp` (`mw_check_wire_lo`: `const`, `not`)
- `mwCheckWireHi_wp` (`mw_check_wire_hi`: `extract`, `concat`, `zext`, `sext`, `rep`)
- `mwCheckGateLo_wp` (`mw_check_gate_lo`: `and`, `or`, `xor`, `add`, `sub`, `mul`)
- `mwCheckGateHi_wp` (`mw_check_gate_hi`: `shl`, `lshr`, `ashr`, `eq`, `ult`, `slt`, `ite`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.ShardCoverNative

public section

/-! ## 1. Common Arithmetic, `CEC2` Gate-Lifting, & Layout Helpers -/

/-- Lift `CecBufWf` to `AigGatesWf` so all `wa_check_*` specs apply directly to `CEC2`. -/
theorem CecBufWf.toAigGatesWf {cecBs : List UInt8} (h : CecBufWf cecBs) :
    AigGatesWf cecBs := by
  rcases h with ⟨h20, h64, hMag, _, hTot, _, _, hLen⟩
  refine ⟨h20, h64, ?_, ?_⟩
  · rw [aigHdrAtoms_cec2 hMag, aigHdrGates_cec2 hMag]; exact hTot
  · rw [aigHdrGates_cec2 hMag, hLen]; exact Nat.le_add_right _ _

/-- Lift `CheckAndRaw` on a `CEC2` buffer to `CheckAndLit g` for any matching `Aig`. -/
theorem checkAndRaw_to_cec_aig {cecBs : List UInt8} {g : Aig}
    (hMag : rdU32At cecBs 0 = cec2Magic) (hA : g.A = (rdU32At cecBs 8).toNat)
    (hSz : g.nodes.size = (rdU32At cecBs 12).toNat)
    (hNd : ∀ i (hi : i < (rdU32At cecBs 12).toNat),
      g.nodes[i]'(by omega) = (rdU32At cecBs (20 + 8 * i), rdU32At cecBs (20 + 8 * i + 4)))
    {res a b : UInt32} (h : CheckAndRaw cecBs res a b) : CheckAndLit g res a b :=
  checkAndRaw_to_aig (by rw [aigHdrAtoms_cec2 hMag, hA]) (by rw [aigHdrGates_cec2 hMag, hSz])
    (fun i hi => hNd i (hSz ▸ hi)) h
theorem checkOrRaw_to_cec_aig {cecBs : List UInt8} {g : Aig}
    (hMag : rdU32At cecBs 0 = cec2Magic) (hA : g.A = (rdU32At cecBs 8).toNat)
    (hSz : g.nodes.size = (rdU32At cecBs 12).toNat)
    (hNd : ∀ i (hi : i < (rdU32At cecBs 12).toNat),
      g.nodes[i]'(by omega) = (rdU32At cecBs (20 + 8 * i), rdU32At cecBs (20 + 8 * i + 4)))
    {res a b : UInt32} (h : CheckOrRaw cecBs res a b) : CheckOrLit g res a b :=
  checkAndRaw_to_cec_aig hMag hA hSz hNd h
theorem checkXorRaw_to_cec_aig {cecBs : List UInt8} {g : Aig}
    (hMag : rdU32At cecBs 0 = cec2Magic) (hA : g.A = (rdU32At cecBs 8).toNat)
    (hSz : g.nodes.size = (rdU32At cecBs 12).toNat)
    (hNd : ∀ i (hi : i < (rdU32At cecBs 12).toNat),
      g.nodes[i]'(by omega) = (rdU32At cecBs (20 + 8 * i), rdU32At cecBs (20 + 8 * i + 4)))
    {res a b w1 w2 : UInt32} (h : CheckXorRaw cecBs res a b w1 w2) : CheckXorLit g res a b w1 w2 :=
  ⟨checkAndRaw_to_cec_aig hMag hA hSz hNd h.1, checkAndRaw_to_cec_aig hMag hA hSz hNd h.2.1,
   checkAndRaw_to_cec_aig hMag hA hSz hNd h.2.2⟩
theorem checkIteRaw_to_cec_aig {cecBs : List UInt8} {g : Aig}
    (hMag : rdU32At cecBs 0 = cec2Magic) (hA : g.A = (rdU32At cecBs 8).toNat)
    (hSz : g.nodes.size = (rdU32At cecBs 12).toNat)
    (hNd : ∀ i (hi : i < (rdU32At cecBs 12).toNat),
      g.nodes[i]'(by omega) = (rdU32At cecBs (20 + 8 * i), rdU32At cecBs (20 + 8 * i + 4)))
    {res c t f w1 w2 : UInt32} (h : CheckIteRaw cecBs res c t f w1 w2) :
    CheckIteLit g res c t f w1 w2 := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; rw [aigHdrAtoms_cec2 hMag, aigHdrGates_cec2 hMag] at h3
    exact ⟨h1, h2, by rw [hA, hSz]; exact h3⟩
  · right; exact ⟨checkAndRaw_to_cec_aig hMag hA hSz hNd h1,
      checkAndRaw_to_cec_aig hMag hA hSz hNd h2, checkOrRaw_to_cec_aig hMag hA hSz hNd h3⟩
theorem checkFaRaw_to_cec_aig {cecBs : List UInt8} {g : Aig}
    (hMag : rdU32At cecBs 0 = cec2Magic) (hA : g.A = (rdU32At cecBs 8).toNat)
    (hSz : g.nodes.size = (rdU32At cecBs 12).toNat)
    (hNd : ∀ i (hi : i < (rdU32At cecBs 12).toNat),
      g.nodes[i]'(by omega) = (rdU32At cecBs (20 + 8 * i), rdU32At cecBs (20 + 8 * i + 4)))
    {sum cout a b cin w1 w2 axb w3 w4 ab cAxb : UInt32}
    (h : CheckFaRaw cecBs sum cout a b cin w1 w2 axb w3 w4 ab cAxb) :
    CheckFaLit g sum cout a b cin w1 w2 axb w3 w4 ab cAxb :=
  ⟨checkXorRaw_to_cec_aig hMag hA hSz hNd h.1, checkXorRaw_to_cec_aig hMag hA hSz hNd h.2.1,
   checkAndRaw_to_cec_aig hMag hA hSz hNd h.2.2.1, checkAndRaw_to_cec_aig hMag hA hSz hNd h.2.2.2.1,
   checkOrRaw_to_cec_aig hMag hA hSz hNd h.2.2.2.2⟩
theorem bv64_ushr_5 (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> (5 : Nat)) = BitVec.ofNat 64 (n / 32) := by
  simpa [show (2 : Nat) ^ 5 = 32 by decide] using bv64_shr_nat (n := n) (s := 5) hn
theorem bv64_and_31 (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& (31 : BitVec 64)) = BitVec.ofNat 64 (n % 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, show (31 : BitVec 64).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (2 : Nat) ^ 5 = 32 by decide,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt n (by decide)) (by decide))]
theorem bv32_trunc_and31 (n : Nat) :
    BitVec.setWidth 32 (BitVec.ofNat 64 (n % 32)) = (UInt32.ofNat (n % 32)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt n (by decide)) (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt n (by decide)) (by decide))]

theorem bv32_ushr_and1_eq_ite (w : UInt32) (sh : Nat) (_hsh : sh < 32) :
    ((w.toBitVec >>> ((UInt32.ofNat sh).toBitVec.toNat % 32)) &&& (1 : BitVec 32)) =
      (if ((w >>> UInt32.ofNat sh) &&& 1) != 0 then (1 : UInt32) else 0).toBitVec := by
  have hL : ((w.toBitVec >>> ((UInt32.ofNat sh).toBitVec.toNat % 32)) &&& (1 : BitVec 32)) =
      ((w >>> UInt32.ofNat sh) &&& 1).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, UInt32.toNat_toBitVec,
      UInt32.toNat_and, UInt32.toNat_shiftRight]; rfl
  rw [hL]
  have hlt : ((w >>> UInt32.ofNat sh) &&& 1).toNat < 2 := by
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
    exact Nat.mod_lt _ (by decide)
  by_cases hz : ((w >>> UInt32.ofNat sh) &&& 1) = 0
  · simp [hz]
  · have h1 : ((w >>> UInt32.ofNat sh) &&& 1) = 1 := by
      apply UInt32.toNat_inj.mp
      have hne : ((w >>> UInt32.ofNat sh) &&& 1).toNat ≠ 0 := fun h => hz (UInt32.toNat_inj.mp h)
      exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.pos_of_ne_zero hne)
    simp [h1]

/-- Helper unpacking all `witBs` section bounds from `MwwBufWf`. -/
theorem mww_layout_bounds {pkgBs cecBs witBs : List UInt8} (hMww : MwwBufWf pkgBs cecBs witBs) :
    let nFns := (rdU32At witBs 4).toNat
    let nFrames := (rdU32At witBs 8).toNat
    let nSl := (rdU32At witBs 12).toNat
    let nSL := (rdU32At witBs 16).toNat
    let nAux := (rdU32At witBs 20).toNat
    let nPo := (rdU32At witBs 24).toNat
    let nFl := (rdU32At witBs 28).toNat
    mwwTotalBytes nFns nFrames nSl nSL nAux nPo nFl = witBs.length ∧
    mwwSlotMetaOff nFns nFrames = 40 + 8 * (nFns + nFrames) ∧
    mwwSlotLitsOff nFns nFrames nSl = 40 + 8 * (nFns + nFrames) + 12 * nSl ∧
    mwwAuxOff nFns nFrames nSl nSL = 40 + 8 * (nFns + nFrames) + 12 * nSl + 4 * nSL ∧
    40 + 8 * (nFns + nFrames) + 12 * nSl + 4 * nSL + 4 * nAux + 4 * (nPo + nFl) = witBs.length := by
  rcases hMww with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLen⟩
  simp only [mwwTotalBytes, mwwRmapOff, mwwPoIdxOff, mwwAuxOff, mwwSlotLitsOff,
    mwwSlotMetaOff, mwwFrameMetaOff] at hLen ⊢
  have h8 : 40 + 8 * (rdU32At witBs 4).toNat + 8 * (rdU32At witBs 8).toNat =
      40 + 8 * ((rdU32At witBs 4).toNat + (rdU32At witBs 8).toNat) := by
    rw [Nat.mul_add, Nat.add_assoc]
  refine ⟨hLen.symm, h8, congrArg (· + _) h8, congrArg (· + _) (congrArg (· + _) h8), ?_⟩
  rw [← h8, Nat.mul_add, ← Nat.add_assoc, hLen]

/-- Clean `select` WP rule whose `Decidable` instance is `instDecidableEqBool c true` directly
(avoiding `Arg.var` residue inside the `ite` instance). -/
theorem wp_let_select_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {c : Val .bool} {a b : Arg Val t} {k : Tup Val [t] → Expr Val Cont rs} :
    wp Γ Q X (.let_ (Op.mk (.select t) (.var c, a, b, ())) k) m =
      wp Γ Q X (k (if c then a.val else b.val, ())) m :=
  wp_let_select_eq t (.var c, a, b, ()) k

/-- `w2agOpBytes 0 p0` unfolds without triggering `w2agOpBytes` matcher equations. -/
theorem w2agOpBytes_0 (p0 : Nat) : w2agOpBytes 0 p0 = 12 + 4 * ((p0 + 31) / 32) := rfl

/-- `w2agOpBytes tag p0 ≤ 20` for any `1 ≤ tag ≤ 20`. -/
theorem w2agOpBytes_nonzero_le20 {tag p0 : Nat} (hpos : 1 ≤ tag) (hle : tag ≤ 20) :
    w2agOpBytes tag p0 ≤ 20 := by
  unfold w2agOpBytes; simp only [Nat.ne_of_gt hpos, ↓reduceIte]
  by_cases h1 : tag = 1
  · simp only [h1, ↓reduceIte]; decide
  · simp only [h1, ↓reduceIte]
    by_cases h16 : (2 ≤ tag ∧ tag ≤ 7) ∨ (11 ≤ tag ∧ tag ≤ 13) ∨ (16 ≤ tag ∧ tag ≤ 18)
    · simp only [h16, ↓reduceIte]; decide
    · simp only [h16, hle, ↓reduceIte]; exact Nat.le_refl 20

/-- `16 ≤ w2agOpBytes tag p0` for any `2 ≤ tag ≤ 20`. -/
theorem w2agOpBytes_ge16 {tag p0 : Nat} (hpos : 2 ≤ tag) (hle : tag ≤ 20) :
    16 ≤ w2agOpBytes tag p0 := by
  unfold w2agOpBytes
  simp only [Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hpos), Nat.ne_of_gt hpos, ↓reduceIte]
  by_cases h16 : (2 ≤ tag ∧ tag ≤ 7) ∨ (11 ≤ tag ∧ tag ≤ 13) ∨ (16 ≤ tag ∧ tag ≤ 18)
  · simp only [h16, ↓reduceIte]; exact Nat.le_refl 16
  · simp only [h16, hle, ↓reduceIte]; decide

/-- Direct arithmetic match of the branchless 64-bit `w2agOpBytes` selector for `1 ≤ tag ≤ 20`. -/
theorem bv64_w2agOpBytes_nonzero {tag p0 : Nat} (hpos : 1 ≤ tag) (hle : tag ≤ 20) :
    (if (BitVec.ofNat 64 tag == 1) = true then (12 : BitVec 64)
     else if ((BitVec.ofNat 64 tag).ule 7 ||
           BitVec.ule 11 (BitVec.ofNat 64 tag) && (BitVec.ofNat 64 tag).ule 13 ||
         BitVec.ule 16 (BitVec.ofNat 64 tag) && (BitVec.ofNat 64 tag).ule 18) = true
       then 16 else 20) = BitVec.ofNat 64 (w2agOpBytes tag p0) := by
  have hlt : tag < 2 ^ 64 := Nat.lt_of_le_of_lt hle (by decide)
  by_cases h1 : tag = 1
  · subst h1; rfl
  · have h2 : 1 < tag := Nat.lt_of_le_of_ne hpos (Ne.symm h1)
    have hneq : (BitVec.ofNat 64 tag == 1) = false :=
      beq_eq_false_iff_ne.mpr fun h => h1 ((bv64_ofNat_eq_iff hlt (by decide)).mp h)
    rw [hneq, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
    have hule : ∀ (a : Nat), (BitVec.ofNat 64 tag).ule (BitVec.ofNat 64 a) =
        decide (tag ≤ a % 2 ^ 64) := fun a => by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have huleL : ∀ (a : Nat), BitVec.ule (BitVec.ofNat 64 a) (BitVec.ofNat 64 tag) =
        decide (a % 2 ^ 64 ≤ tag) := fun a => by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rw [show (BitVec.ofNat 64 tag).ule 7 = decide (tag ≤ 7) from hule 7,
      show BitVec.ule 11 (BitVec.ofNat 64 tag) = decide (11 ≤ tag) from huleL 11,
      show (BitVec.ofNat 64 tag).ule 13 = decide (tag ≤ 13) from hule 13,
      show BitVec.ule 16 (BitVec.ofNat 64 tag) = decide (16 ≤ tag) from huleL 16,
      show (BitVec.ofNat 64 tag).ule 18 = decide (tag ≤ 18) from hule 18]
    by_cases h16 : (2 ≤ tag ∧ tag ≤ 7) ∨ (11 ≤ tag ∧ tag ≤ 13) ∨ (16 ≤ tag ∧ tag ≤ 18)
    · rw [w2agOpBytes_eq_16 h16]
      have hc : (decide (tag ≤ 7) || decide (11 ≤ tag) && decide (tag ≤ 13) ||
          decide (16 ≤ tag) && decide (tag ≤ 18)) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact h16.elim (fun h => Or.inl (Or.inl h.2))
          (fun h => h.elim (fun h => Or.inl (Or.inr h)) Or.inr)
      rw [hc, ite_eq_left rfl]; rfl
    · rw [w2agOpBytes_eq_20 h2 hle h16]
      have hc : (decide (tag ≤ 7) || decide (11 ≤ tag) && decide (tag ≤ 13) ||
          decide (16 ≤ tag) && decide (tag ≤ 18)) = false := by
        rw [Bool.eq_false_iff]; intro h
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h16 (h.elim (fun h => h.elim (fun h => Or.inl ⟨h2, h⟩) (fun h => Or.inr (Or.inl h)))
          (fun h => Or.inr (Or.inr h)))
      rw [hc, ite_eq_right (fun h => absurd h Bool.false_ne_true)]; rfl

/-- Exact byte-size lower bound on `opOff` from `W2agOpsSpan`. -/
theorem w2agOpsSpan_step_le {pkgBs : List UInt8} {k pos endOff : Nat}
    (h : W2agOpsSpan pkgBs (k + 1) pos endOff) :
    pos + w2agOpBytes (rdU32At pkgBs pos).toNat (rdU32At pkgBs (pos + 4)).toNat ≤ pkgBs.length :=
  h.2.2.2.1
/-- Every `W2agOpsSpan` step has `tag ≤ 20`. -/
theorem w2agOpsSpan_tag_le {pkgBs : List UInt8} {k pos endOff : Nat}
    (h : W2agOpsSpan pkgBs (k + 1) pos endOff) : (rdU32At pkgBs pos).toNat ≤ 20 := h.2.1
theorem u32_toNat_eq_of_setWidth64 {a b : UInt32}
    (h : a.toBitVec.setWidth 64 = b.toBitVec.setWidth 64) : a.toNat = b.toNat := by
  have := congrArg BitVec.toNat h
  simpa only [BitVec.toNat_setWidth, UInt32.toNat_toBitVec,
    Nat.mod_eq_of_lt (Nat.lt_trans a.toNat_lt (by decide) : a.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (Nat.lt_trans b.toNat_lt (by decide) : b.toNat < 2 ^ 64)] using this
theorem u32_toNat_eq_of_setWidth64_ofNat {a : UInt32} {n : Nat} (hn : n < 2 ^ 64)
    (h : a.toBitVec.setWidth 64 = BitVec.ofNat 64 n) : a.toNat = n := by
  have := congrArg BitVec.toNat h
  simpa only [BitVec.toNat_setWidth, UInt32.toNat_toBitVec, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans a.toNat_lt (by decide) : a.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt hn] using this
theorem u32_toNat_eq_of_setWidth64_lit {a : UInt32} (n : Nat) (hn : n < 2 ^ 64)
    (h : a.toBitVec.setWidth 64 = OfNat.ofNat n) : a.toNat = n :=
  u32_toNat_eq_of_setWidth64_ofNat hn h
theorem bv64_shl3 {n : Nat} (hn : 8 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< 3) = BitVec.ofNat 64 (8 * n) := by
  simpa [Nat.mul_comm] using bv64_shl_nat (n := n) (s := 3) (Nat.mul_comm n 8 ▸ hn)
theorem mwwSlotLit_eq (witBs : List UInt8) (nFns nFr nSl slot j : Nat) :
    mwwSlotLit witBs nFns nFr nSl slot j =
      rdU32At witBs (mwwSlotLitsOff nFns nFr nSl + 4 * mwwSlotLitOff witBs nFns nFr slot + 4 * j) :=
  rdU32At_congr (by rw [Nat.mul_add, Nat.add_assoc])
theorem mwwAuxLit_eq (witBs : List UInt8) (nFns nFr nSl nSL ax0 d : Nat) :
    mwwAuxLit witBs nFns nFr nSl nSL (ax0 + d) =
      rdU32At witBs (mwwAuxOff nFns nFr nSl nSL + 4 * ax0 + 4 * d) :=
  rdU32At_congr (by rw [Nat.mul_add, Nat.add_assoc])

theorem u32_toNat_pos_of_setWidth64_ne0 {a : UInt32} (h : ¬ a.toBitVec.setWidth 64 = 0) :
    0 < a.toNat := Nat.pos_of_ne_zero fun h0 => h (by rw [extuw_toBitVec, h0]; rfl)
theorem u32_toNat_mod64 (a : UInt32) : a.toNat % 2 ^ 64 = a.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_trans a.toNat_lt (by decide))
theorem u32_lt_1add_of_mod {a : UInt32} {s : Nat} (hs : 1 + s < 2 ^ 64)
    (h : a.toBitVec.toNat % 2 ^ 64 < ((1 : BitVec 64).toNat + s) % 2 ^ 64) : a.toNat < 1 + s := by
  rwa [UInt32.toNat_toBitVec, u32_toNat_mod64, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt hs] at h
theorem u32_le_lit_of_mod {a : UInt32} {n : Nat} (hn : n < 2 ^ 64)
    (h : a.toBitVec.toNat % 2 ^ 64 ≤ (OfNat.ofNat n : BitVec 64).toNat) : a.toNat ≤ n := by
  rwa [UInt32.toNat_toBitVec, u32_toNat_mod64, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn] at h
theorem mww_metaBase_ptr (wit : BitVec 64) {a b : UInt32}
    (h : 40 + 8 * (a.toNat + b.toNat) < 2 ^ 64) :
    wit + (40 : BitVec 64) + ((a.toBitVec.setWidth 64 + b.toBitVec.setWidth 64) <<< 3) =
      wit + BitVec.ofNat 64 (mwwSlotMetaOff a.toNat b.toNat) := by
  have h8 : 8 * (a.toNat + b.toNat) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
  rw [extuw_toBitVec, extuw_toBitVec,
    bv64_ofNat_add (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h8),
    bv64_shl3 h8, bv64_lit_add wit 40 _ h]
  unfold mwwSlotMetaOff mwwFrameMetaOff; rw [Nat.mul_add, Nat.add_assoc]
theorem mww_slBase_ptr (wit : BitVec 64) {metaOff : Nat} {nSl : UInt32}
    (h : metaOff + 12 * nSl.toNat < 2 ^ 64) :
    wit + BitVec.ofNat 64 metaOff + nSl.toBitVec.setWidth 64 * (12 : BitVec 64) =
      wit + BitVec.ofNat 64 (metaOff + 12 * nSl.toNat) := by
  have h12 : 12 * nSl.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
  rw [extuw_toBitVec,
    bv64_mul_lit _ 12 (Nat.mul_comm _ 12 ▸ h12) (Nat.lt_trans nSl.toNat_lt (by decide)) (by decide),
    Nat.mul_comm _ 12, bv64_add_ofNat wit h]
theorem mww_u32_ptr (wit : BitVec 64) {baseOff : Nat} {w : UInt32}
    (h : baseOff + 4 * w.toNat < 2 ^ 64) :
    wit + BitVec.ofNat 64 baseOff + (w.toBitVec.setWidth 64 <<< 2) =
      wit + BitVec.ofNat 64 (baseOff + 4 * w.toNat) := by
  rw [extuw_toBitVec, bv64_shl2 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h), bv64_add_ofNat wit h]
theorem mww_slotMeta_ptr (wit : BitVec 64) {metaOff slot : Nat}
    (h : metaOff + 12 * slot < 2 ^ 64) :
    wit + BitVec.ofNat 64 metaOff + BitVec.ofNat 64 slot * (12 : BitVec 64) =
      wit + BitVec.ofNat 64 (metaOff + 12 * slot) := by
  have h12 : 12 * slot < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
  rw [bv64_mul_lit slot 12 (Nat.mul_comm slot 12 ▸ h12)
      (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left slot (by decide)) h12) (by decide),
    Nat.mul_comm slot 12, bv64_add_ofNat wit h]

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem lt_d {a b c : Nat} (h : a < b) (hd : decide (b ≤ c) = true) : a < c :=
  Nat.lt_of_lt_of_le h (d_true hd)
private theorem le_d {a b c : Nat} (hd : decide (a ≤ b) = true) (h : b ≤ c) : a ≤ c :=
  Nat.le_trans (d_true hd) h
private theorem u32_lt64 (a : UInt32) : a.toNat < 2 ^ 64 := Nat.lt_trans a.toNat_lt (by decide)
private theorem fit0 {off m len : Nat} (h : off + m ≤ len) (hd : decide (4 ≤ m) = true) :
    off + 4 ≤ len := Nat.le_trans (Nat.add_le_add_left (d_true hd) off) h
private theorem step_fit {off s j w len : Nat} (hj : j < w) (h : off + s * w ≤ len) :
    off + s * j + s ≤ len :=
  Nat.add_assoc off (s * j) s ▸
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_succ s j ▸ Nat.mul_le_mul_left s hj) off) h
private theorem step_lt64 {off s j w len : Nat} (hs : 0 < s) (hj : j < w)
    (h : off + s * w ≤ len) (hl : len ≤ 2 ^ 64) : off + s * j < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hs) (Nat.le_trans (step_fit hj h) hl)
private theorem wp_load_u32_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a baseV : BitVec 64} {bs : List UInt8} {base lim : Nat} (off : Nat) {R : Mem 64 → Prop}
    {k : BitVec 32 → Expr Val Cont rs} (ha : a = baseV + BitVec.ofNat 64 base)
    (hfit : base + lim ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hd : decide (off + 4 ≤ lim) = true)
    (hm : (Eq (bs.At baseV) ⋆ R) m) (hk : wp Γ Q X (k (rdU32At bs (base + off)).toBitVec) m) :
    wp Γ Q X (.load i32 (.var (a + OfNat.ofNat off)) k) m :=
  wp_load_u32_eq (by
    rw [ha, bv64_add_lit baseV base off (Nat.lt_of_lt_of_le (Nat.add_lt_add_left
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) (d_true hd)) base)
      (Nat.le_trans hfit hlen))])
    (Nat.add_assoc base off 4 ▸ Nat.le_trans (Nat.add_le_add_left (d_true hd) base) hfit) hlen hm hk
private theorem sl_step_fit {slBase off j w nSL len : Nat}
    (hj : j < w) (ho : off + w ≤ nSL) (hsl : slBase + 4 * nSL ≤ len) :
    slBase + 4 * off + 4 * j + 4 ≤ len := by
  have h1 := Nat.mul_le_mul_left 4 (Nat.le_trans (Nat.add_le_add_left hj off) ho)
  rw [Nat.mul_add, Nat.mul_succ] at h1
  rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left h1 slBase) hsl
private theorem wp_load_u32_sl {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a wit : BitVec 64} {bs : List UInt8} {slBase off j w nSL : Nat} {R : Mem 64 → Prop}
    {k : BitVec 32 → Expr Val Cont rs} (ha : a = wit + BitVec.ofNat 64 (slBase + 4 * off))
    (hj : j < w) (ho : off + w ≤ nSL) (hsl : slBase + 4 * nSL ≤ bs.length)
    (hlen : bs.length ≤ 2 ^ 64) (hm : (Eq (bs.At wit) ⋆ R) m)
    (hk : wp Γ Q X (k (rdU32At bs (slBase + 4 * off + 4 * j)).toBitVec) m) :
    wp Γ Q X (.load i32 (.var (a + (BitVec.ofNat 64 j <<< 2))) k) m := by
  have hfit := sl_step_fit hj ho hsl
  have h64 : slBase + 4 * off + 4 * j < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) (Nat.le_trans hfit hlen)
  exact wp_load_u32_eq (by
    rw [ha, bv64_shl2 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h64), bv64_add_ofNat wit h64])
    hfit hlen hm hk
private theorem wp_load_u32_sl_idx {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a idxV wit : BitVec 64} {bs : List UInt8} {slBase off j w nSL : Nat} {R : Mem 64 → Prop}
    {k : BitVec 32 → Expr Val Cont rs} (ha : a = wit + BitVec.ofNat 64 (slBase + 4 * off))
    (hi : idxV = BitVec.ofNat 64 j) (hj : j < w) (ho : off + w ≤ nSL)
    (hsl : slBase + 4 * nSL ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At wit) ⋆ R) m)
    (hk : wp Γ Q X (k (rdU32At bs (slBase + 4 * off + 4 * j)).toBitVec) m) :
    wp Γ Q X (.load i32 (.var (a + (idxV <<< 2))) k) m :=
  hi ▸ wp_load_u32_sl ha hj ho hsl hlen hm hk
private theorem mww_sec_fits {pkgBs cecBs witBs : List UInt8} (hMww : MwwBufWf pkgBs cecBs witBs) :
    let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
    let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
    40 + 8 * nFns ≤ witBs.length ∧
    mwwSlotMetaOff nFns nFr + 12 * nSl ≤ witBs.length ∧
    mwwSlotLitsOff nFns nFr nSl + 4 * nSL ≤ witBs.length := by
  have hL := mww_layout_bounds hMww
  have hSL : mwwSlotLitsOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat
      (rdU32At witBs 12).toNat + 4 * (rdU32At witBs 16).toNat ≤ witBs.length := by
    rw [hL.2.2.1, ← hL.2.2.2.2]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hMeta : mwwSlotMetaOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat +
      12 * (rdU32At witBs 12).toNat ≤ witBs.length := by
    have h1 := Nat.le_trans (Nat.le_add_right _ (4 * (rdU32At witBs 16).toNat)) hSL
    rwa [hL.2.2.1, ← hL.2.1] at h1
  refine ⟨?_, hMeta, hSL⟩
  have h2 := Nat.le_trans (Nat.le_add_right _ (12 * (rdU32At witBs 12).toNat)) hMeta
  exact Nat.le_trans (Nat.le_add_right _ (8 * (rdU32At witBs 8).toNat)) h2
private theorem slot_lt_nSl {a b c d : Nat} (h1 : a < 1 + b) (h2 : c + 1 + b < d) : c + a < d :=
  Nat.lt_of_lt_of_le (Nat.add_assoc c 1 b ▸ Nat.add_lt_add_left h1 c) (Nat.le_of_lt h2)
private theorem add_lt64_of_le {a b len : Nat} (h : a + b ≤ len) (hl : len ≤ 2 ^ 64)
    (hb : 0 < b) : a < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hb) (Nat.le_trans h hl)
private theorem mww_ptrs_lt64 {nFns nFr nSl nSL : Nat}
    (hF : nFns < 0x1000000) (hFr : nFr < 0x1000000) (hSl : nSl < 0x10000000)
    (hSL : nSL < 0x20000000) :
    40 + 8 * (nFns + nFr) < 2 ^ 64 ∧
    mwwSlotMetaOff nFns nFr + 12 * nSl < 2 ^ 64 ∧
    mwwSlotLitsOff nFns nFr nSl + 4 * nSL < 2 ^ 64 := by
  have h1 : 40 + 8 * (nFns + nFr) < 0x100000000 := Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add hF hFr) (by decide)) 40)
    (by decide)
  have hM : mwwSlotMetaOff nFns nFr < 0x100000000 := by
    unfold mwwSlotMetaOff mwwFrameMetaOff; rwa [Nat.add_assoc, ← Nat.mul_add]
  have h2 : mwwSlotMetaOff nFns nFr + 12 * nSl < 0x200000000 := Nat.lt_of_lt_of_le
    (Nat.add_lt_add hM (Nat.mul_lt_mul_of_pos_left hSl (by decide))) (by decide)
  have h3 : mwwSlotLitsOff nFns nFr nSl + 4 * nSL < 2 ^ 64 := Nat.lt_of_lt_of_le
    (Nat.add_lt_add h2 (Nat.mul_lt_mul_of_pos_left hSL (by decide))) (by decide)
  exact ⟨lt_d h1 rfl, lt_d h2 rfl, h3⟩

local fc_recipe! split_ret0 := "
  c0_hsplit_nobound
  rotate_left
  · c0_hfast_nogrp_nobound; exact hRet0"

local fc_recipe! split_ret0_l := "
  c0_hsplit_nobound
  · c0_hfast_nogrp_nobound; exact hRet0"

/-! ## 2. `mw_check_cec_wf` WP Proof -/

@[expose] def mwCheckCecWfSpec : Spec [i64] [i64] :=
  fun (cec, ()) m Q _ =>
    ∃ (cecBs : List UInt8) (R : Mem 64 → Prop),
      CecBufWf cecBs ∧
      (Eq (cecBs.At cec) ⋆ R) m ∧
      (∀ rc : BitVec 64, (rc = 0#64 ∨ (rc = 1#64 ∧ CecTopoWfRaw cecBs)) → Q (rc, ()) m)

private theorem mwCheckCecWf_outLoop {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {cecBs : List UInt8} {cec oBase : BitVec 64} {nPi nG nO : Nat} {R : Mem 64 → Prop}
    (h64 : cecBs.length ≤ 2 ^ 64) (hOPos : 1 ≤ nO) (hOBd : nO ≤ 1048576)
    (hTot : nPi + 1 + nG < 0x04000000) (hLen : 20 + 8 * nG + 8 * nO = cecBs.length)
    (hoBase : oBase = cec + BitVec.ofNat 64 (20 + 8 * nG))
    (hm : (Eq (cecBs.At cec) ⋆ R) m) (hRet0 : Q (0#64, ()) m)
    (hOk : (∀ j < nO,
      (rdU32At cecBs (20 + 8 * nG + 8 * j) >>> 1).toNat < nPi + 1 + nG ∧
      (rdU32At cecBs (20 + 8 * nG + 8 * j + 4) >>> 1).toNat < nPi + 1 + nG) → Q (1#64, ()) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => .ret (.imm 1, ())) .nil) fun B =>
      .group (sig := [[i64]]) (fun L => .cons (fun jv =>
        .let_ (Op.mk (.shl i64) (.var jv.1, .imm 3, ())) fun j8 =>
        .let_ (Op.mk (.add i64) (.var oBase, .var j8.1, ())) fun po =>
        .load i32 (.var po.1) fun ol32 =>
        .let_ (Op.mk (.lshr i32) (.var ol32, .imm 1, ())) fun vl32 =>
        .let_ (Op.mk (.zext 32 64) (.var vl32.1, ())) fun vl =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl)
            (.var vl.1, .var (BitVec.ofNat 64 (nPi + 1 + nG)), ()))
          fun lOk => .jnz (.var lOk.1)
          (.let_ (Op.mk (.add i64) (.var po.1, .imm 4, ())) fun po4 =>
           .load i32 (.var po4.1) fun or32 =>
           .let_ (Op.mk (.lshr i32) (.var or32, .imm 1, ())) fun vr32 =>
           .let_ (Op.mk (.zext 32 64) (.var vr32.1, ())) fun vr =>
           .let_ (Op.mk (.cmp .ult i64 .bool rfl)
             (.var vr.1, .var (BitVec.ofNat 64 (nPi + 1 + nG)), ())) fun rOk =>
           .jnz (.var rOk.1)
             (.let_ (Op.mk (.add i64) (.var jv.1, .imm 1, ())) fun j1 =>
              .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var j1.1, .var (BitVec.ofNat 64 nO), ()))
                fun more => .jnz (.var more.1) (.jump L.1 (.var j1.1, ())) (.jump B.1 ()))
             (.ret (.imm 0, ())))
          (.ret (.imm 0, ()))) .nil)
      fun L => .jump L.1 (.imm 0, ())) m := by
  subst hoBase
  have hTot64 : nPi + 1 + nG < 2 ^ 64 := lt_d hTot rfl
  have hO64 : nO < 2 ^ 64 := Nat.lt_of_le_of_lt hOBd (by decide)
  have hOutFit : 20 + 8 * nG + 8 * nO ≤ cecBs.length := Nat.le_of_eq hLen
  refine wp_loop_break_group
    (fun _ mEnd => m = mEnd ∧ ∀ k < nO,
      (rdU32At cecBs (20 + 8 * nG + 8 * k) >>> 1).toNat < nPi + 1 + nG ∧
      (rdU32At cecBs (20 + 8 * nG + 8 * k + 4) >>> 1).toNat < nPi + 1 + nG)
    (fun rem xs mL =>
      ∃ j : Nat, j < nO ∧ rem = nO - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧
      ∀ k < j, (rdU32At cecBs (20 + 8 * nG + 8 * k) >>> 1).toNat < nPi + 1 + nG ∧
               (rdU32At cecBs (20 + 8 * nG + 8 * k + 4) >>> 1).toNat < nPi + 1 + nG)
    (fun _ _ mEnd h => by rcases h with ⟨rfl, hAll⟩; exact hOk hAll)
    ?_ (fun _ L _ hL => hL nO (0, ()) m
      ⟨0, hOPos, (Nat.sub_zero nO).symm, rfl, rfl, fun _ hk => nomatch hk⟩)
  rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
  subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
  have hFitJ : 20 + 8 * nG + 8 * j + 8 ≤ cecBs.length := step_fit hjLt hOutFit
  have hPo64 : 20 + 8 * nG + 8 * j < 2 ^ 64 := step_lt64 (by decide : 0 < 8) hjLt hOutFit h64
  have hPo : cec + BitVec.ofNat 64 (20 + 8 * nG) + (BitVec.ofNat 64 j <<< 3) =
      cec + BitVec.ofNat 64 (20 + 8 * nG + 8 * j) := by
    rw [bv64_shl3 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hPo64), bv64_add_ofNat cec hPo64]
  refine wp_load_u32_eq hPo (fit0 hFitJ rfl) h64 hm ?_
  frecipe split_ret0
  have hL0 : (rdU32At cecBs (20 + 8 * nG + 8 * j) >>> 1).toNat < nPi + 1 + nG := by
    rwa [bv32_ushr1_eq, UInt32.toNat_toBitVec, u32_toNat_mod64, Nat.mod_eq_of_lt hTot64] at hc
  clear hc; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 4 hPo hFitJ h64 rfl hm ?_
  frecipe split_ret0
  have hR0 : (rdU32At cecBs (20 + 8 * nG + 8 * j + 4) >>> 1).toNat < nPi + 1 + nG := by
    rwa [bv32_ushr1_eq, UInt32.toNat_toBitVec, u32_toNat_mod64, Nat.mod_eq_of_lt hTot64] at hc
  exact wp_loop_inc1
    (P := fun lim => ∀ k < lim,
      (rdU32At cecBs (20 + 8 * nG + 8 * k) >>> 1).toNat < nPi + 1 + nG ∧
      (rdU32At cecBs (20 + 8 * nG + 8 * k + 4) >>> 1).toNat < nPi + 1 + nG)
    hjLt hO64 hL hB (forall_lt_succ hPrev ⟨hL0, hR0⟩)

theorem mwCheckCecWf_wp (Γ : Env) :
    ∀ xs m Q X, mwCheckCecWfSpec xs m Q X → Func.wp Γ mwCheckCecWfBody xs m Q X := by
  rintro ⟨cec, ⟨⟩⟩ m Q X ⟨cecBs, R, hWf, hm, hQ⟩
  rcases hWf with ⟨h20, h64, _, _, hTot, hOPos, hOBd, hLen⟩
  let nPi := (rdU32At cecBs 8).toNat; let nG := (rdU32At cecBs 12).toNat
  let nO := (rdU32At cecBs 16).toNat
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hTot64 : nPi + 1 + nG < 2 ^ 64 := lt_d hTot rfl
  have hG64 : nG < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hTot64
  have hAtomsEq : (rdU32At cecBs 8).toBitVec.setWidth 64 + (1 : BitVec 64) =
      BitVec.ofNat 64 (nPi + 1) := by
    rw [extuw_toBitVec, bv64_ofNat_add_lit nPi 1 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hTot64)]
  have hTotEq : (rdU32At cecBs 8).toBitVec.setWidth 64 + (1 : BitVec 64) +
      (rdU32At cecBs 12).toBitVec.setWidth 64 = BitVec.ofNat 64 (nPi + 1 + nG) := by
    rw [hAtomsEq, extuw_toBitVec, bv64_ofNat_add hTot64]
  dsimp only [Func.wp, mwCheckCecWfBody]; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 8) rfl (le_d rfl h20) h64 hm ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 12) rfl (le_d rfl h20) h64 hm ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 16) rfl (le_d rfl h20) h64 hm ?_
  c0_hsplit_nobound
  · have hnG0 : nG = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
    clear hc; c0_hsplit_nobound
    · exact absurd hOPos (by rw [u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc]; decide)
    · rw [hTotEq, extuw_toBitVec]
      exact mwCheckCecWf_outLoop h64 hOPos hOBd hTot hLen.symm (by rw [hnG0]; rfl) hm hRet0
        fun hOut => hQ 1#64 (Or.inr ⟨rfl,
          fun i hi => absurd (hnG0 ▸ hi) (Nat.not_lt_zero i), hOut⟩)
  · have hnGPos : 0 < nG := u32_toNat_pos_of_setWidth64_ne0 hc
    have hGFit : 20 + 8 * nG ≤ cecBs.length := hLen ▸ Nat.le_add_right _ _
    clear hc
    refine wp_loop_break_group
      (fun _ mEnd => m = mEnd ∧
        ∀ k < nG, (rdU32At cecBs (20 + 8 * k) >>> 1).toNat < nPi + 1 + k ∧
                  (rdU32At cecBs (20 + 8 * k + 4) >>> 1).toNat < nPi + 1 + k)
      (fun rem xs mL =>
        ∃ i : Nat, i < nG ∧ rem = nG - i ∧ xs.1 = BitVec.ofNat 64 i ∧ m = mL ∧
        ∀ k < i, (rdU32At cecBs (20 + 8 * k) >>> 1).toNat < nPi + 1 + k ∧
                 (rdU32At cecBs (20 + 8 * k + 4) >>> 1).toNat < nPi + 1 + k)
      (fun _ _ mEnd h => by
        rcases h with ⟨rfl, hGAll⟩; dsimp only [Blocks.get_here]; c0_hsplit_nobound
        · exact absurd hOPos (by rw [u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc]; decide)
        · rw [hTotEq, extuw_toBitVec, extuw_toBitVec]
          refine mwCheckCecWf_outLoop h64 hOPos hOBd hTot hLen.symm ?_ hm hRet0
            fun hOut => hQ 1#64 (Or.inr ⟨rfl, hGAll, hOut⟩)
          have h20G : 20 + 8 * nG < 2 ^ 64 := add_lt64_of_le (Nat.le_of_eq hLen.symm) h64
            (Nat.mul_pos (by decide) hOPos)
          rw [bv64_shl3 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h20G),
            bv64_lit_add cec 20 (8 * nG) h20G])
      ?_ (fun _ L _ hL => hL nG (0, ()) m
        ⟨0, hnGPos, (Nat.sub_zero nG).symm, rfl, rfl, fun _ hk => nomatch hk⟩)
    rintro B L rem ⟨iv, ⟨⟩⟩ mL hB hL ⟨i, hiLt, hrem, rfl, rfl, hPrev⟩
    subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
    have hFitI : 20 + 8 * i + 8 ≤ cecBs.length := step_fit hiLt hGFit
    have hPg64 : 20 + 8 * i < 2 ^ 64 := step_lt64 (by decide : 0 < 8) hiLt hGFit h64
    have hPg : cec + (20 : BitVec 64) + (BitVec.ofNat 64 i <<< 3) =
        cec + BitVec.ofNat 64 (20 + 8 * i) := by
      rw [bv64_shl3 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hPg64),
        bv64_lit_add cec 20 (8 * i) hPg64]
    refine wp_load_u32_eq hPg (fit0 hFitI rfl) h64 hm ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 4 hPg hFitI h64 rfl hm ?_
    have hLimNat : ((rdU32At cecBs 8).toBitVec.toNat + (1 : BitVec 64).toNat + i) % 2 ^ 64 =
        nPi + 1 + i := by
      rw [UInt32.toNat_toBitVec, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left hiLt (nPi + 1)) hTot64)]
    frecipe split_ret0
    have hL0 : (rdU32At cecBs (20 + 8 * i) >>> 1).toNat < nPi + 1 + i := by
      rwa [bv32_ushr1_eq, UInt32.toNat_toBitVec, hLimNat, u32_toNat_mod64] at hc
    clear hc; frecipe split_ret0
    have hR0 : (rdU32At cecBs (20 + 8 * i + 4) >>> 1).toNat < nPi + 1 + i := by
      rwa [bv32_ushr1_eq, UInt32.toNat_toBitVec, hLimNat, u32_toNat_mod64] at hc
    rw [extuw_toBitVec]
    exact wp_loop_inc1
      (P := fun lim => ∀ k < lim,
        (rdU32At cecBs (20 + 8 * k) >>> 1).toNat < nPi + 1 + k ∧
        (rdU32At cecBs (20 + 8 * k + 4) >>> 1).toNat < nPi + 1 + k)
      hiLt hG64 hL hB (forall_lt_succ hPrev ⟨hL0, hR0⟩)

/-! ## 3. `mw_check_fn_span` & `mw_check_pkg_table` WP Proofs -/

@[expose] def mwCheckFnSpanSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (pkg, pkgLenV, fOffV, fEndV, ()) m Q _ =>
    ∃ (pkgBs : List UInt8) (fOff fEnd : Nat) (R : Mem 64 → Prop),
      pkgBs.length < 2 ^ 32 ∧
      pkgLenV = BitVec.ofNat 64 pkgBs.length ∧
      fOffV = BitVec.ofNat 64 fOff ∧
      fEndV = BitVec.ofNat 64 fEnd ∧
      fOff + 16 ≤ fEnd ∧ fEnd ≤ pkgBs.length ∧
      (Eq (pkgBs.At pkg) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          (rdU32At pkgBs fOff).toNat ≤ waMaxWidth ∧
          (rdU32At pkgBs (fOff + 4)).toNat ≤ waMaxWidth ∧
          (rdU32At pkgBs (fOff + 8)).toNat < 1 + (rdU32At pkgBs (fOff + 12)).toNat ∧
          W2agOpsSpan pkgBs (rdU32At pkgBs (fOff + 12)).toNat (fOff + 16) fEnd)) →
        Q (rc, ()) m)

/-- Inductive extension of a `W2agOpsSpan` prefix by one step at the end. -/
theorem w2agOpsSpan_snoc {pkgBs : List UInt8} {k p0 p1 p2 : Nat}
    (hPref : W2agOpsSpan pkgBs k p0 p1)
    (h12 : p1 + 12 ≤ pkgBs.length)
    (hTag : (rdU32At pkgBs p1).toNat ≤ 20)
    (hTag0 : (rdU32At pkgBs p1).toNat = 0 →
      (rdU32At pkgBs (p1 + 8)).toNat = ((rdU32At pkgBs (p1 + 4)).toNat + 31) / 32 ∧
      (rdU32At pkgBs (p1 + 4)).toNat ≤ waMaxWidth)
    (hStepLe : p1 + w2agOpBytes (rdU32At pkgBs p1).toNat (rdU32At pkgBs
      (p1 + 4)).toNat ≤ pkgBs.length)
    (hEq : p2 = p1 + w2agOpBytes (rdU32At pkgBs p1).toNat (rdU32At pkgBs (p1 + 4)).toNat) :
    W2agOpsSpan pkgBs (k + 1) p0 p2 := by
  induction k generalizing p0 with
  | zero =>
      simp only [W2agOpsSpan] at hPref; subst hPref
      exact ⟨h12, hTag, hTag0, hStepLe, hEq.symm⟩
  | succ k ih =>
      rcases hPref with ⟨hA, hB, hC, hD, hTail⟩
      exact ⟨hA, hB, hC, hD, ih hTail⟩

theorem mwCheckFnSpan_wp (Γ : Env) :
    ∀ xs m Q X, mwCheckFnSpanSpec xs m Q X → Func.wp Γ mwCheckFnSpanBody xs m Q X := by
  rintro ⟨pkg, pkgLenV, fOffV, fEndV, ⟨⟩⟩ m Q X
    ⟨pkgBs, fOff, fEnd, R, hP64Lt, hPLen, hfOff, hfEnd, h16, hEndLe, hm, hQ⟩
  subst hPLen hfOff hfEnd
  have hP64Lt64 : pkgBs.length < 2 ^ 64 := lt_d hP64Lt rfl
  have hP64 : pkgBs.length ≤ 2 ^ 64 := Nat.le_of_lt hP64Lt64
  have hF16Fit : fOff + 16 ≤ pkgBs.length := Nat.le_trans h16 hEndLe
  have hFEnd64 : fEnd < 2 ^ 64 := Nat.lt_of_le_of_lt hEndLe hP64Lt64
  have hF16_64 : fOff + 16 < 2 ^ 64 := Nat.lt_of_le_of_lt hF16Fit hP64Lt64
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  dsimp only [Func.wp, mwCheckFnSpanBody]; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq rfl (fit0 hF16Fit rfl) hP64 hm ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 4 rfl hF16Fit hP64 rfl hm ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 8 rfl hF16Fit hP64 rfl hm ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 12 rfl hF16Fit hP64 rfl hm ?_
  let inW := (rdU32At pkgBs fOff).toNat; let outW := (rdU32At pkgBs (fOff + 4)).toNat
  let outS := (rdU32At pkgBs (fOff + 8)).toNat; let nSt := (rdU32At pkgBs (fOff + 12)).toNat
  have hstLt := (rdU32At pkgBs (fOff + 12)).toNat_lt
  frecipe split_ret0; have hInBd : inW ≤ waMaxWidth := u32_le_lit_of_mod (by decide) hc; clear hc
  frecipe split_ret0; have hOutBd : outW ≤ waMaxWidth := u32_le_lit_of_mod (by decide) hc; clear hc
  frecipe split_ret0
  have hOsBd : outS < 1 + nSt := by
    rw [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, u32_toNat_mod64,
      show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hstLt 1) (by decide))] at hc
    exact Nat.add_comm nSt 1 ▸ hc
  clear hc; c0_hsplit_nobound
  · have hnSt0 : nSt = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
    c0_hfast_nogrp_nobound; rw [bv64_ofNat_add_lit fOff 16 hF16_64]
    by_cases hEq : BitVec.ofNat 64 (fOff + 16) = BitVec.ofNat 64 fEnd
    · have hE : fOff + 16 = fEnd := (bv64_ofNat_eq_iff hF16_64 hFEnd64).mp hEq
      simp only [hEq, beq_self_eq_true, ↓reduceIte]
      exact hQ 1#64 (Or.inr ⟨rfl, hInBd, hOutBd, hOsBd,
        by dsimp only [nSt] at hnSt0; rw [hnSt0]; exact hE⟩)
    · simp only [beq_eq_false_iff_ne.mpr hEq, Bool.false_eq_true, ↓reduceIte]; exact hRet0
  · have hnStPos : 0 < nSt := u32_toNat_pos_of_setWidth64_ne0 hc
    clear hc
    refine wp_loop_break_group
      (fun xs mEnd =>
        m = mEnd ∧ ∃ finPos : Nat, xs.1 = BitVec.ofNat 64 finPos ∧
          finPos ≤ pkgBs.length ∧ W2agOpsSpan pkgBs nSt (fOff + 16) finPos)
      (fun rem xs mL =>
        ∃ k pos : Nat, k < nSt ∧ rem = nSt - k ∧ xs.1 = BitVec.ofNat 64 k ∧
          xs.2.1 = BitVec.ofNat 64 pos ∧ pos ≤ pkgBs.length ∧ m = mL ∧
          W2agOpsSpan pkgBs k (fOff + 16) pos)
      (fun _ xs mEnd h => by
        rcases h with ⟨rfl, finPos, hfv, hFinLe, hSpanAll⟩; rcases xs with ⟨finPosV, ⟨⟩⟩
        dsimp only at hfv; subst hfv; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
        by_cases hEq : BitVec.ofNat 64 finPos = BitVec.ofNat 64 fEnd
        · have hE : finPos = fEnd :=
            (bv64_ofNat_eq_iff (Nat.lt_of_le_of_lt hFinLe hP64Lt64) hFEnd64).mp hEq
          subst hE; simp only [beq_self_eq_true, ↓reduceIte]
          exact hQ 1#64 (Or.inr ⟨rfl, hInBd, hOutBd, hOsBd, hSpanAll⟩)
        · simp only [beq_eq_false_iff_ne.mpr hEq, Bool.false_eq_true, ↓reduceIte]; exact hRet0)
      ?_ (fun _ L _ hL => hL nSt (0, _, ()) m
        ⟨0, fOff + 16, hnStPos, (Nat.sub_zero nSt).symm, rfl, bv64_ofNat_add_lit fOff 16 hF16_64,
          hF16Fit, rfl, rfl⟩)
    rintro B L rem ⟨kV, posV, ⟨⟩⟩ mL hB hL ⟨k, pos, hkLt, hrem, rfl, rfl, hPosLe, rfl, hSpan⟩
    subst hrem; dsimp only [Blocks.get_here]
    have hPos32 : pos < 2 ^ 32 := Nat.lt_of_le_of_lt hPosLe hP64Lt
    frecipe split_ret0
    have hPos12 : pos + 12 ≤ pkgBs.length := by
      rwa [show (12 : BitVec 64).toNat = 12 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hPos32 12) (by decide)),
        Nat.mod_eq_of_lt hP64Lt64] at hc
    clear hc; c0_hfast_nogrp_nobound
    refine wp_load_u32_eq rfl (fit0 hPos12 rfl) hP64 hm ?_
    let tag := (rdU32At pkgBs pos).toNat
    frecipe split_ret0; have hTagBd : tag ≤ 20 := u32_le_lit_of_mod (by decide) hc
    clear hc; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 4 rfl hPos12 hP64 rfl hm ?_
    let p0 := (rdU32At pkgBs (pos + 4)).toNat; have hp0Lt := (rdU32At pkgBs (pos + 4)).toNat_lt
    have hAdvance : ∀ (nxPosV : BitVec 64),
        nxPosV = BitVec.ofNat 64 (pos + w2agOpBytes tag p0) →
        (tag = 0 → (rdU32At pkgBs (pos + 8)).toNat = (p0 + 31) / 32 ∧ p0 ≤ waMaxWidth) →
        pos + w2agOpBytes tag p0 ≤ pkgBs.length →
        wp Γ Q X (.let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 k), .imm 1, ())) fun k1 =>
          .let_ (Op.mk (.cmp .ult i64 .bool rfl)
            (.var k1.1, .var ((rdU32At pkgBs (fOff + 12)).toBitVec.setWidth 64), ())) fun moreK =>
          .jnz (.var moreK.1) (.jump L (.var k1.1, .var nxPosV, ()))
            (.jump B (.var nxPosV, ()))) m := by
      intro nxPosV hNx hTag0 hStepLe
      have hSpan' := w2agOpsSpan_snoc hSpan hPos12 hTagBd hTag0 hStepLe rfl
      have hk1_64 : k + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hkLt (u32_lt64 _)
      c0_hsplit_nobound
      · c0_hfast_nogrp_nobound
        rw [UInt32.toNat_toBitVec, u32_toNat_mod64, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt hk1_64] at hc
        exact hL (nSt - (k + 1)) _ m (Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self k))
          ⟨k + 1, pos + w2agOpBytes tag p0, hc, rfl, bv64_ofNat_add_lit k 1 hk1_64,
            hNx, hStepLe, rfl, hSpan'⟩
      · c0_hfast_nogrp_nobound
        rw [UInt32.toNat_toBitVec, u32_toNat_mod64, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt hk1_64] at hc
        have hkEnd : k + 1 = nSt := Nat.le_antisymm hkLt (Nat.le_of_not_lt hc)
        exact hB _ m ⟨rfl, pos + w2agOpBytes tag p0, hNx, hStepLe, hkEnd ▸ hSpan'⟩
    c0_hsplit_nobound
    · have hTag0 : tag = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
      clear hc; frecipe split_ret0
      have hP0Bd : p0 ≤ waMaxWidth := u32_le_lit_of_mod (by decide) hc
      have hp031 : p0 + 31 < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right hP0Bd 31) (by decide)
      have hDivBd : (p0 + 31) / 32 ≤ 32768 :=
        Nat.le_trans (Nat.div_le_div_right (Nat.add_le_add_right hP0Bd 31)) (by decide)
      have h4Div : 4 * ((p0 + 31) / 32) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hDivBd) (by decide)
      have hSt64 : 12 + 4 * ((p0 + 31) / 32) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hDivBd) 12) (by decide)
      have hPosSt64 : pos + (12 + 4 * ((p0 + 31) / 32)) < 2 ^ 64 := Nat.lt_of_lt_of_le
        (Nat.add_lt_add_of_lt_of_le hPos32 (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hDivBd) 12))
        (by decide)
      clear hc; c0_hfast_nogrp_nobound
      refine wp_load_u32_off 8 rfl hPos12 hP64 rfl hm ?_
      frecipe split_ret0
      have hNL : (rdU32At pkgBs (pos + 8)).toNat = (p0 + 31) / 32 := by
        rw [extuw_toBitVec, extuw_toBitVec, bv64_ofNat_add_lit p0 31 hp031,
          bv64_ushr_5 (p0 + 31) hp031] at hc
        exact (bv64_ofNat_eq_iff (u32_lt64 _) (Nat.lt_of_le_of_lt hDivBd (by decide))).mp hc
      clear hc
      have hStepEq : 12 + 4 * ((p0 + 31) / 32) = w2agOpBytes tag p0 := by rw [hTag0, w2agOpBytes_0]
      have hShEq : (((rdU32At pkgBs (pos + 4)).toBitVec.setWidth 64 + 31) >>> 5 <<< 2) =
          BitVec.ofNat 64 (4 * ((p0 + 31) / 32)) := by
        rw [extuw_toBitVec, bv64_ofNat_add_lit p0 31 hp031, bv64_ushr_5 (p0 + 31) hp031,
          bv64_shl2 h4Div]
      have hNxEq : BitVec.ofNat 64 pos + ((12 : BitVec 64) +
            (((rdU32At pkgBs (pos + 4)).toBitVec.setWidth 64 + (31 : BitVec 64)) >>> 5 <<< 2)) =
          BitVec.ofNat 64 (pos + w2agOpBytes tag p0) := by
        rw [hShEq, bv64_lit_add_ofNat 12 _ hSt64, bv64_ofNat_add hPosSt64, hStepEq]
      frecipe split_ret0
      have hStepLe : pos + w2agOpBytes tag p0 ≤ pkgBs.length := by
        rwa [hShEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4Div,
          show (12 : BitVec 64).toNat = 12 from rfl, Nat.mod_eq_of_lt hPosSt64,
          Nat.mod_eq_of_lt hP64Lt64, hStepEq] at hc
      exact hAdvance _ hNxEq (fun _ => ⟨hNL, hP0Bd⟩) hStepLe
    · have hTagPos : 1 ≤ tag := u32_toNat_pos_of_setWidth64_ne0 hc
      clear hc; have hStep20 := w2agOpBytes_nonzero_le20 (p0 := p0) hTagPos hTagBd
      have hPosSt64 : pos + w2agOpBytes tag p0 < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hPos32 hStep20) (by decide)
      let t64 := (rdU32At pkgBs pos).toBitVec.setWidth 64
      let stV : BitVec 64 := if (t64 == 1) = true then 12
        else if (t64.ule 7 || BitVec.ule 11 t64 && t64.ule 13 ||
          BitVec.ule 16 t64 && t64.ule 18) = true then 16 else 20
      have hStepEq : stV = BitVec.ofNat 64 (w2agOpBytes tag p0) := by
        dsimp only [stV, t64]; simp only [extuw_toBitVec]
        exact bv64_w2agOpBytes_nonzero hTagPos hTagBd
      have hNxEq : BitVec.ofNat 64 pos + stV = BitVec.ofNat 64 (pos + w2agOpBytes tag p0) := by
        rw [hStepEq, bv64_ofNat_add hPosSt64]
      frecipe split_ret0
      have hStepLe : pos + w2agOpBytes tag p0 ≤ pkgBs.length := by
        have hStepEq' : (if t64 = 1 then (12 : BitVec 64)
            else if (t64.ule 7 || BitVec.ule 11 t64 && t64.ule 13 ||
              BitVec.ule 16 t64 && t64.ule 18) = true then 16 else 20) =
            BitVec.ofNat 64 (w2agOpBytes tag p0) := by simpa only [stV, beq_iff_eq] using hStepEq
        rwa [hStepEq', BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hStep20 (by decide)),
          Nat.mod_eq_of_lt hPosSt64, Nat.mod_eq_of_lt hP64Lt64] at hc
      exact hAdvance _ hNxEq (fun h0 => absurd h0 (Nat.ne_of_gt hTagPos)) hStepLe

@[expose] def mwCheckPkgTableSpec : Spec [i64, i64, i64] [i64] :=
  fun (pkg, pkgLenV, wit, ()) m Q _ =>
    ∃ (pkgBs cecBs witBs : List UInt8) (R : Mem 64 → Prop),
      MwwBufWf pkgBs cecBs witBs ∧
      pkgBs.length < 2 ^ 64 ∧
      pkgLenV = BitVec.ofNat 64 pkgBs.length ∧
      (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ rc : BitVec 64, (rc = 0#64 ∨ (rc = 1#64 ∧ PkgTableOkRaw pkgBs witBs)) → Q (rc, ()) m)

theorem mwCheckPkgTable_wp (Γ : Env)
    (hSpan : ∀ xs m Q X, mwCheckFnSpanSpec xs m Q X →
      Γ "mw_check_fn_span" [i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mwCheckPkgTableSpec xs m Q X → Func.wp Γ mwCheckPkgTableBody xs m Q X := by
  rintro ⟨pkg, pkgLenV, wit, ⟨⟩⟩ m Q X ⟨pkgBs, cecBs, witBs, R, hMww, hP64Lt, hPLen, hm, hQ⟩
  subst hPLen
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (witBs.At wit) ⋆ R)) m := by fperm hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ R)) m := by fperm hm
  have hFnMetaFit : 40 + 8 * (rdU32At witBs 4).toNat ≤ witBs.length := (mww_sec_fits hMww).1
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  dsimp only [Func.wp, mwCheckPkgTableBody]; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 4) rfl (le_d rfl hW40) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 40) rfl (Nat.le_trans
    (Nat.add_le_add_left (Nat.le_trans (by decide) (Nat.le_mul_of_pos_right 8 hFnsPos)) 40)
    hFnMetaFit) hW64 hmW ?_
  frecipe split_ret0
  have hOff0 : (rdU32At witBs mwwFnMetaOff).toNat = 12 :=
    u32_toNat_eq_of_setWidth64_lit 12 (by decide) hc
  clear hc; c0_hfast_nogrp_nobound
  have hLastLt : nFns - 1 < nFns := Nat.sub_lt hFnsPos Nat.zero_lt_one
  have hLastFit : 40 + 8 * (nFns - 1) + 8 ≤ witBs.length := step_fit hLastLt hFnMetaFit
  have hLast64 : 40 + 8 * (nFns - 1) < 2 ^ 64 :=
    step_lt64 (by decide : 0 < 8) hLastLt hFnMetaFit hW64
  have hPLast0 : wit + (40 : BitVec 64) +
      (((rdU32At witBs 4).toBitVec.setWidth 64 - (1 : BitVec 64)) <<< 3) =
      wit + BitVec.ofNat 64 (40 + 8 * (nFns - 1)) := by
    rw [extuw_toBitVec, bv64_sub_lit nFns 1 hFnsPos (lt_d hFnsBd rfl),
      bv64_shl3 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hLast64),
      bv64_lit_add wit 40 (8 * (nFns - 1)) hLast64]
  refine wp_load_u32_off 4 hPLast0 hLastFit hW64 rfl hmW ?_
  frecipe split_ret0
  have hEndL : (rdU32At witBs (mwwFnMetaOff + 8 * (nFns - 1) + 4)).toNat = pkgBs.length :=
    u32_toNat_eq_of_setWidth64_ofNat hP64Lt hc
  have hP32Lt : pkgBs.length < 2 ^ 32 := by rw [← hEndL]; exact (rdU32At witBs _).toNat_lt
  clear hc
  refine wp_loop_break_group
    (fun _ mEnd => m = mEnd ∧ PkgTableOkRaw pkgBs witBs)
    (fun rem xs mL =>
      ∃ f : Nat, f < nFns ∧ rem = nFns - f ∧ xs.1 = BitVec.ofNat 64 f ∧ m = mL ∧
      ∀ k < f,
        let fOff := (rdU32At witBs (mwwFnMetaOff + 8 * k)).toNat
        let fEnd := (rdU32At witBs (mwwFnMetaOff + 8 * k + 4)).toNat
        fOff + 16 ≤ fEnd ∧ fEnd ≤ pkgBs.length ∧
        (k + 1 < nFns → (rdU32At witBs (mwwFnMetaOff + 8 * (k + 1))).toNat = fEnd) ∧
        (rdU32At pkgBs fOff).toNat ≤ waMaxWidth ∧
        (rdU32At pkgBs (fOff + 4)).toNat ≤ waMaxWidth ∧
        (rdU32At pkgBs (fOff + 8)).toNat < 1 + (rdU32At pkgBs (fOff + 12)).toNat ∧
        W2agOpsSpan pkgBs (rdU32At pkgBs (fOff + 12)).toNat (fOff + 16) fEnd)
    (fun _ _ mEnd h => by rcases h with ⟨rfl, hTab⟩; exact hQ 1#64 (Or.inr ⟨rfl, hTab⟩))
    ?_ (fun _ L _ hL => hL nFns (0, ()) m
      ⟨0, hFnsPos, (Nat.sub_zero nFns).symm, rfl, rfl, fun _ hk => nomatch hk⟩)
  rintro B L rem ⟨fv, ⟨⟩⟩ mL hB hL ⟨f, hfLt, hrem, rfl, rfl, hPrev⟩
  subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
  have hFmFit : 40 + 8 * f + 8 ≤ witBs.length := step_fit hfLt hFnMetaFit
  have hFm64 : 40 + 8 * f < 2 ^ 64 := step_lt64 (by decide : 0 < 8) hfLt hFnMetaFit hW64
  have hPfm : wit + (40 : BitVec 64) + (BitVec.ofNat 64 f <<< 3) =
      wit + BitVec.ofNat 64 (40 + 8 * f) := by
    rw [bv64_shl3 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hFm64),
      bv64_lit_add wit 40 (8 * f) hFm64]
  refine wp_load_u32_eq hPfm (fit0 hFmFit rfl) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 4 hPfm hFmFit hW64 rfl hmW ?_
  let fOff := (rdU32At witBs (40 + 8 * f)).toNat; let fEnd := (rdU32At witBs (40 + 8 * f + 4)).toNat
  frecipe split_ret0
  have hF16 : fOff + 16 ≤ fEnd := by
    rwa [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, u32_toNat_mod64,
      show (16 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (rdU32At witBs _).toNat_lt 16)
        (by decide))] at hc
  clear hc; frecipe split_ret0
  have hFEnd : fEnd ≤ pkgBs.length := by
    rwa [UInt32.toNat_toBitVec, u32_toNat_mod64, Nat.mod_eq_of_lt hP64Lt] at hc
  clear hc
  refine stepCall_nz (P :=
      (rdU32At pkgBs fOff).toNat ≤ waMaxWidth ∧
      (rdU32At pkgBs (fOff + 4)).toNat ≤ waMaxWidth ∧
      (rdU32At pkgBs (fOff + 8)).toNat < 1 + (rdU32At pkgBs (fOff + 12)).toNat ∧
      W2agOpsSpan pkgBs (rdU32At pkgBs (fOff + 12)).toNat (fOff + 16) fEnd) hRet0 (by
      dsimp only [vals, Arg.val]
      exact hSpan _ m _ X ⟨pkgBs, fOff, fEnd, _, hP32Lt, rfl, extuw_toBitVec _, extuw_toBitVec _,
        hF16, hFEnd, hmP, fun rc h => ⟨rfl, h⟩⟩)
    fun ⟨hInB, hOutB, hOsB, hSpB⟩ => ?_
  have hf1_64 : f + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hfLt (lt_d hFnsBd rfl)
  c0_hsplit_nobound
  · rw [UInt32.toNat_toBitVec, u32_toNat_mod64, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hf1_64] at hc
    have hf1Lt : f + 1 < nFns := hc
    have hNxFit : 40 + 8 * f + 16 ≤ witBs.length := by
      have h1 := step_fit hf1Lt hFnMetaFit
      rwa [Nat.mul_succ, ← Nat.add_assoc, Nat.add_assoc (40 + 8 * f) 8 8] at h1
    clear hc; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 8 hPfm hNxFit hW64 rfl hmW ?_
    frecipe split_ret0
    have hNx : (rdU32At witBs (mwwFnMetaOff + 8 * (f + 1))).toNat = fEnd := by
      have := u32_toNat_eq_of_setWidth64 hc
      rwa [mwwFnMetaOff, Nat.mul_succ, ← Nat.add_assoc]
    c0_hfast_nogrp_nobound
    exact hL (nFns - (f + 1)) _ m (Nat.sub_lt_sub_left hfLt (Nat.lt_succ_self f))
      ⟨f + 1, hf1Lt, rfl, bv64_ofNat_add_lit f 1 hf1_64, rfl,
        forall_lt_succ hPrev ⟨hF16, hFEnd, fun _ => hNx, hInB, hOutB, hOsB, hSpB⟩⟩
  · rw [UInt32.toNat_toBitVec, u32_toNat_mod64, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hf1_64] at hc
    have hfEnd : f + 1 = nFns := Nat.le_antisymm hfLt (Nat.le_of_not_lt hc)
    c0_hfast_nogrp_nobound
    exact hB () m ⟨rfl, hOff0, hEndL, fun k hk =>
      forall_lt_succ hPrev ⟨hF16, hFEnd, fun hlt => absurd (hfEnd ▸ hlt) (Nat.lt_irrefl _),
        hInB, hOutB, hOsB, hSpB⟩ k (hfEnd ▸ hk)⟩

/-! ## 4. Shared Modular Statement-Checker Postcondition & Wire-Op WP Proofs -/

/-- `ModOpWitOk` universally quantified over all `Aig`s matching the `CEC2` buffer `cecBs`. -/
@[expose] def ModOpPost (pkgBs cecBs witBs : List UInt8)
    (fnIdx fr slotBase s opOff : Nat) : Prop :=
  ∀ (g : Aig),
    g.A = (rdU32At cecBs 8).toNat →
    ∀ (hSz : g.nodes.size = (rdU32At cecBs 12).toNat),
    (∀ i (hi : i < (rdU32At cecBs 12).toNat),
      g.nodes[i]'(by omega) = (rdU32At cecBs (20 + 8 * i), rdU32At cecBs (20 + 8 * i + 4))) →
    ModOpWitOk g pkgBs witBs
      (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat (rdU32At witBs 12).toNat
      (rdU32At witBs 16).toNat (rdU32At witBs 20).toNat fnIdx fr slotBase s opOff

@[expose] def mwCheckWireSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pkg, wit, opOffV, slotBaseV, sV, outPtr, ()) m Q _ =>
    ∃ (pkgBs cecBs witBs : List UInt8) (fnIdx fr slotBase s opOff : Nat) (R : Mem 64 → Prop),
      MwwBufWf pkgBs cecBs witBs ∧
      let nFns := (rdU32At witBs 4).toNat
      let nFrames := (rdU32At witBs 8).toNat
      let nSl := (rdU32At witBs 12).toNat
      let nSL := (rdU32At witBs 16).toNat
      slotBase + 1 + s < nSl ∧
      opOff + 12 ≤ pkgBs.length ∧
      opOff + w2agOpBytes (rdU32At pkgBs opOff).toNat (rdU32At pkgBs (opOff + 4)).toNat ≤
        pkgBs.length ∧
      mwwSlotLitOff witBs nFns nFrames (slotBase + 1 + s) +
        mwwSlotWidth witBs nFns nFrames (slotBase + 1 + s) ≤ nSL ∧
      mwwSlotWidth witBs nFns nFrames (slotBase + 1 + s) ≤ waMaxWidth ∧
      (∀ u < 1 + s,
        mwwSlotLitOff witBs nFns nFrames (slotBase + u) +
          mwwSlotWidth witBs nFns nFrames (slotBase + u) ≤ nSL) ∧
      opOffV = BitVec.ofNat 64 opOff ∧
      slotBaseV = BitVec.ofNat 64 slotBase ∧
      sV = BitVec.ofNat 64 s ∧
      outPtr = wit + BitVec.ofNat 64
        (mwwSlotLitsOff nFns nFrames nSl +
          4 * mwwSlotLitOff witBs nFns nFrames (slotBase + 1 + s)) ∧
      (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧ ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)) →
        Q (rc, ()) m)

theorem wp_loop_inc_bv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {B : Cont []} {L : Cont [i64]} {limV : BitVec 64} {j w : Nat} {P : Nat → Prop}
    (hLim : limV = BitVec.ofNat 64 w) (hj : j < w) (hw : w < 2 ^ 64)
    (hL : ∀ rem xs m', rem < w - j →
      (match xs with
       | (jv, ()) => ∃ j', j' < w ∧ rem = w - j' ∧ jv = BitVec.ofNat 64 j' ∧ m = m' ∧ P j') →
      L xs m')
    (hB : ∀ xs m', (match xs with | () => m = m' ∧ P w) → B xs m')
    (hP : P (j + 1)) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 j), .imm 1, ())) fun j1 =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var j1.1, .var limV, ())) fun more =>
        .jnz (.var more.1) (.jump L (.var j1.1, ())) (.jump B ())) m :=
  hLim ▸ wp_loop_inc1 hj hw hL hB hP

theorem wp_jnz_eq32_inc_bv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {B : Cont []} {L : Cont [i64]} {a b : Arg Val i32} {limV : BitVec 64} {j w : Nat}
    {P : Nat → Prop}
    (hLim : limV = BitVec.ofNat 64 w) (hj : j < w) (hw : w < 2 ^ 64)
    (h0 : Q (0#64, ()) m)
    (hL : ∀ rem xs m', rem < w - j →
      (match xs with
       | (jv, ()) => ∃ j', j' < w ∧ rem = w - j' ∧ jv = BitVec.ofNat 64 j' ∧ m = m' ∧ P j') →
      L xs m')
    (hB : ∀ xs m', (match xs with | () => m = m' ∧ P w) → B xs m')
    (hP : a.val = b.val → P (j + 1)) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (a, b, ())) fun eq =>
      .jnz (.var eq.1)
        (.let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 j), .imm 1, ())) fun j1 =>
          .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var j1.1, .var limV, ())) fun more =>
            .jnz (.var more.1) (.jump L (.var j1.1, ())) (.jump B ()))
        (.ret (.imm 0, ()))) m := by
  c0_hsplit_nobound; rotate_left; · c0_hfast_nogrp_nobound; exact h0
  exact wp_loop_inc_bv hLim hj hw hL hB (hP hc)

theorem wp_jnz_eq32_u32_inc_bv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {B : Cont []} {L : Cont [i64]} {a b : UInt32} {limV : BitVec 64} {j w : Nat}
    {P : Nat → Prop}
    (hLim : limV = BitVec.ofNat 64 w) (hj : j < w) (hw : w < 2 ^ 64)
    (h0 : Q (0#64, ()) m)
    (hL : ∀ rem xs m', rem < w - j →
      (match xs with
       | (jv, ()) => ∃ j', j' < w ∧ rem = w - j' ∧ jv = BitVec.ofNat 64 j' ∧ m = m' ∧ P j') →
      L xs m')
    (hB : ∀ xs m', (match xs with | () => m = m' ∧ P w) → B xs m')
    (hP : a = b → P (j + 1)) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i32 .bool rfl)
        (.var a.toBitVec, .var b.toBitVec, ())) fun eq =>
      .jnz (.var eq.1)
        (.let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 j), .imm 1, ())) fun j1 =>
          .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var j1.1, .var limV, ())) fun more =>
            .jnz (.var more.1) (.jump L (.var j1.1, ())) (.jump B ()))
        (.ret (.imm 0, ()))) m :=
  wp_jnz_eq32_inc_bv hLim hj hw h0 hL hB fun h => hP (UInt32.toBitVec_inj.mp h)

theorem wp_jnz_eq32_zero_inc_bv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {B : Cont []} {L : Cont [i64]} {a : UInt32} {limV : BitVec 64} {j w : Nat}
    {P : Nat → Prop}
    (hLim : limV = BitVec.ofNat 64 w) (hj : j < w) (hw : w < 2 ^ 64)
    (h0 : Q (0#64, ()) m)
    (hL : ∀ rem xs m', rem < w - j →
      (match xs with
       | (jv, ()) => ∃ j', j' < w ∧ rem = w - j' ∧ jv = BitVec.ofNat 64 j' ∧ m = m' ∧ P j') →
      L xs m')
    (hB : ∀ xs m', (match xs with | () => m = m' ∧ P w) → B xs m')
    (hP : a = 0 → P (j + 1)) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var a.toBitVec, .imm 0, ())) fun eq =>
      .jnz (.var eq.1)
        (.let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 j), .imm 1, ())) fun j1 =>
          .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var j1.1, .var limV, ())) fun more =>
            .jnz (.var more.1) (.jump L (.var j1.1, ())) (.jump B ()))
        (.ret (.imm 0, ()))) m :=
  wp_jnz_eq32_inc_bv hLim hj hw h0 hL hB fun h => hP (UInt32.toBitVec_inj.mp h)

theorem mwCheckWireLo_wp (Γ : Env) :
    ∀ xs m Q X, mwCheckWireSpec xs m Q X → Func.wp Γ mwCheckWireLoBody xs m Q X := by
  rintro ⟨pkg, wit, opOffV, slotBaseV, sV, outPtr, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hMww, hSlLt, hOp12, hOpEnd,
      hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hOutPtrEq, hm, hQ⟩
  subst hOpEq hSbEq hSEq hOutPtrEq
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (witBs.At wit) ⋆ R)) m := by fperm hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ R)) m := by fperm hm
  have hSec := mww_sec_fits hMww
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let metaBase := mwwSlotMetaOff nFns nFr; let slBase := mwwSlotLitsOff nFns nFr nSl
  let gSlot := slotBase + 1 + s; let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hMetaBd : metaBase + 12 * nSl ≤ witBs.length := hSec.2.1
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := hSec.2.2
  have hPtrs := mww_ptrs_lt64 hFnsBd hFrBd hSlBd hSLBd
  have hOutFit' : outOff + outW ≤ nSL := hOutFit
  have hGSlotEq : slotBase + (1 + s) = gSlot := (Nat.add_assoc slotBase 1 s).symm
  have hGSlot64 : gSlot < 2 ^ 64 := Nat.lt_trans hSlLt (lt_d hSlBd rfl)
  have h1s64 : 1 + s < 2 ^ 64 := Nat.lt_of_le_of_lt (hGSlotEq ▸ Nat.le_add_left _ _) hGSlot64
  let mP := wit + (40 : BitVec 64) +
    (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3)
  have hMetaPtr : mP = wit + BitVec.ofNat 64 metaBase := mww_metaBase_ptr wit hPtrs.1
  have hSlPtr : mP + (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) =
      wit + BitVec.ofNat 64 slBase := by rw [hMetaPtr, mww_slBase_ptr wit hPtrs.2.1]; rfl
  have hGSlotFit : metaBase + 12 * gSlot + 12 ≤ witBs.length := step_fit hSlLt hMetaBd
  have hGSlotPtr : mP + (BitVec.ofNat 64 slotBase + ((1 : BitVec 64) + BitVec.ofNat 64 s)) * 12 =
      wit + BitVec.ofNat 64 (metaBase + 12 * gSlot) := by
    rw [hMetaPtr, bv64_lit_add_ofNat 1 s h1s64, bv64_ofNat_add (hGSlotEq.symm ▸ hGSlot64),
      hGSlotEq, mww_slotMeta_ptr wit (step_lt64 (by decide : 0 < 12) hSlLt hMetaBd hW64)]
  dsimp only [Func.wp, mwCheckWireLoBody]; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 4) rfl (le_d rfl hW40) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 8) rfl (le_d rfl hW40) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 12) rfl (le_d rfl hW40) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 4 hGSlotPtr hGSlotFit hW64 rfl hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq rfl (fit0 hOp12 rfl) hP64 hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 4 rfl hOp12 hP64 rfl hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 8 rfl hOp12 hP64 rfl hmP ?_
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat; let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  have hp0Lt := (rdU32At pkgBs (opOff + 4)).toNat_lt
  c0_hsplit_nobound
  · have hTag0 : (rdU32At pkgBs opOff).toNat = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
    clear hc; frecipe split_ret0
    have hOutWEq : outW = p0 := u32_toNat_eq_of_setWidth64 hc
    clear hc; frecipe split_ret0
    have hp031 : p0 + 31 < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_right hp0Lt 31) (by decide)
    have hP1Eq : p1 = (p0 + 31) / 32 := by
      rw [extuw_toBitVec, extuw_toBitVec, bv64_ofNat_add_lit p0 31 hp031,
        bv64_ushr_5 (p0 + 31) hp031] at hc
      exact (bv64_ofNat_eq_iff (u32_lt64 _) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hp031)).mp hc
    have hLimbsEnd : opOff + 12 + 4 * ((p0 + 31) / 32) ≤ pkgBs.length := by
      rwa [hTag0, w2agOpBytes_0, ← Nat.add_assoc] at hOpEnd
    clear hc; c0_hsplit_nobound
    · have hp00 : p0 = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
      c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
      dsimp only [ModOpWitOk]; rw [hTag0]
      exact ⟨hOutFit, hOutBd, hOutWEq, hP1Eq, fun j hj => absurd (hp00 ▸ hj) (Nat.not_lt_zero j)⟩
    · have hp0Pos : 0 < p0 := u32_toNat_pos_of_setWidth64_ne0 hc
      clear hc; c0_hfast_nogrp_nobound
      let inv0 (lim : Nat) : Prop :=
        ∀ k < lim, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k =
          if (((rdU32At pkgBs (opOff + 12 + 4 * (k / 32)) >>> UInt32.ofNat (k % 32)) &&& 1) != 0)
          then 1 else 0
      refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ inv0 p0)
        (fun rem xs mL =>
          ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧ inv0 j)
        (fun _ _ mEnd h => by
          rcases h with ⟨rfl, hAll⟩; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
          dsimp only [ModOpWitOk]; rw [hTag0]; exact ⟨hOutFit, hOutBd, hOutWEq, hP1Eq, hAll⟩)
        ?_ (fun _ L _ hL => hL p0 (0, ()) m
          ⟨0, hp0Pos, (Nat.sub_zero p0).symm, rfl, rfl, fun _ hk => nomatch hk⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
      subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
      have hj64 : j < 2 ^ 64 := Nat.lt_trans hjLt (u32_lt64 _)
      have hjDivLt : j / 32 < (p0 + 31) / 32 := by
        have h1 : (j + 32) / 32 ≤ (p0 + 31) / 32 :=
          Nat.div_le_div_right (Nat.succ_add j 31 ▸ Nat.add_le_add_right hjLt 31)
        rwa [Nat.add_div_right j (by decide)] at h1
      have hLimb64 : opOff + 12 + 4 * (j / 32) < 2 ^ 64 :=
        step_lt64 (by decide : 0 < 4) hjDivLt hLimbsEnd hP64
      refine wp_load_u32_eq (by
          rw [bv64_add_lit pkg opOff 12 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hLimb64),
            bv64_ushr_5 j hj64,
            bv64_shl2 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hLimb64),
            bv64_add_ofNat pkg hLimb64])
        (step_fit hjDivLt hLimbsEnd) hP64 hmP ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_sl rfl hjLt (hOutWEq ▸ hOutFit') hSlBaseLt hW64 hmW ?_
      exact wp_jnz_eq32_inc_bv (P := inv0) (extuw_toBitVec _) hjLt (u32_lt64 _) hRet0 hL
        hB fun hEq => forall_lt_succ hPrev (by
          dsimp only [Arg.val] at hEq
          rw [bv64_and_31 j hj64, bv32_trunc_and31 j,
            bv32_ushr_and1_eq_ite _ (j % 32) (Nat.mod_lt j (by decide))] at hEq
          rw [hGSlotEq, mwwSlotLit_eq]; exact UInt32.toBitVec_inj.mp hEq)
  · clear hc; frecipe split_ret0
    have hTag1 : (rdU32At pkgBs opOff).toNat = 1 := u32_toNat_eq_of_setWidth64_lit 1 (by decide) hc
    clear hc; frecipe split_ret0; have hOutWEq : outW = p0 := u32_toNat_eq_of_setWidth64 hc
    clear hc; frecipe split_ret0; have haLt : p1 < 1 + s := u32_lt_1add_of_mod h1s64 hc
    clear hc; c0_hfast_nogrp_nobound
    have hSlA : slotBase + p1 < nSl := slot_lt_nSl haLt hSlLt
    have hPamFit : metaBase + 12 * (slotBase + p1) + 12 ≤ witBs.length := step_fit hSlA hMetaBd
    have hPam : mP + (BitVec.ofNat 64 slotBase + (rdU32At pkgBs (opOff + 8)).toBitVec.setWidth 64) *
        (12 : BitVec 64) = wit + BitVec.ofNat 64 (metaBase + 12 * (slotBase + p1)) := by
      rw [hMetaPtr, extuw_toBitVec, bv64_ofNat_add (Nat.lt_trans hSlA (lt_d hSlBd rfl)),
        mww_slotMeta_ptr wit (step_lt64 (by decide : 0 < 12) hSlA hMetaBd hW64)]
    refine wp_load_u32_eq hPam (fit0 hPamFit rfl) hW64 hmW ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 4 hPam hPamFit hW64 rfl hmW ?_
    let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
    let aW := mwwSlotWidth witBs nFns nFr (slotBase + p1)
    have haFit : aOff + aW ≤ nSL := hPrior p1 haLt
    frecipe split_ret0; have haW : aW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
    c0_hsplit_nobound
    · have hp00 : p0 = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
      c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
      dsimp only [ModOpWitOk]; rw [hTag1]
      exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW,
        fun j hj => absurd (hp00 ▸ hj) (Nat.not_lt_zero j)⟩
    · have hp0Pos : 0 < p0 := u32_toNat_pos_of_setWidth64_ne0 hc
      clear hc; c0_hfast_nogrp_nobound
      have hAPtr : mP + (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) +
          ((rdU32At witBs (metaBase + 12 * (slotBase + p1))).toBitVec.setWidth 64 <<< 2) =
          wit + BitVec.ofNat 64 (slBase + 4 * aOff) := by
        rw [hSlPtr, mww_u32_ptr wit (Nat.lt_of_le_of_lt (Nat.add_le_add_left
          (Nat.mul_le_mul_left 4 (Nat.le_trans (Nat.le_add_right _ _) haFit)) _) hPtrs.2.2)]; rfl
      let inv1 (lim : Nat) : Prop :=
        ∀ k < lim, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k =
          mwwSlotLit witBs nFns nFr nSl (slotBase + p1) k ^^^ 1
      refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ inv1 p0)
        (fun rem xs mL =>
          ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧ inv1 j)
        (fun _ _ mEnd h => by
          rcases h with ⟨rfl, hAll⟩; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
          dsimp only [ModOpWitOk]; rw [hTag1]; exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, hAll⟩)
        ?_ (fun _ L _ hL => hL p0 (0, ()) m
          ⟨0, hp0Pos, (Nat.sub_zero p0).symm, rfl, rfl, fun _ hk => nomatch hk⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
      subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
      refine wp_load_u32_sl hAPtr hjLt (haW ▸ haFit) hSlBaseLt hW64 hmW ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_sl rfl hjLt (hOutWEq ▸ hOutFit') hSlBaseLt hW64 hmW ?_
      exact wp_jnz_eq32_inc_bv (P := inv1) (extuw_toBitVec _) hjLt (u32_lt64 _) hRet0 hL
        hB fun hEq => forall_lt_succ hPrev (by
          dsimp only [Arg.val] at hEq; rw [bv32_xor1_eq] at hEq
          rw [hGSlotEq, mwwSlotLit_eq, mwwSlotLit_eq]; exact UInt32.toBitVec_inj.mp hEq)

@[expose] def mwCheckWireHiSpecRange (tagLo tagHi : Nat) : Spec [i64, i64, i64, i64, i64,
  i64] [i64] :=
  fun (pkg, wit, opOffV, slotBaseV, sV, outPtr, ()) m Q _ =>
    ∃ (pkgBs cecBs witBs : List UInt8) (fnIdx fr slotBase s opOff : Nat) (R : Mem 64 → Prop),
      MwwBufWf pkgBs cecBs witBs ∧
      let nFns := (rdU32At witBs 4).toNat
      let nFrames := (rdU32At witBs 8).toNat
      let nSl := (rdU32At witBs 12).toNat
      let nSL := (rdU32At witBs 16).toNat
      slotBase + 1 + s < nSl ∧
      tagLo ≤ (rdU32At pkgBs opOff).toNat ∧ (rdU32At pkgBs opOff).toNat ≤ tagHi ∧
      opOff + w2agOpBytes (rdU32At pkgBs opOff).toNat (rdU32At pkgBs (opOff + 4)).toNat ≤
        pkgBs.length ∧
      mwwSlotLitOff witBs nFns nFrames (slotBase + 1 + s) +
        mwwSlotWidth witBs nFns nFrames (slotBase + 1 + s) ≤ nSL ∧
      mwwSlotWidth witBs nFns nFrames (slotBase + 1 + s) ≤ waMaxWidth ∧
      (∀ u < 1 + s,
        mwwSlotLitOff witBs nFns nFrames (slotBase + u) +
          mwwSlotWidth witBs nFns nFrames (slotBase + u) ≤ nSL) ∧
      opOffV = BitVec.ofNat 64 opOff ∧
      slotBaseV = BitVec.ofNat 64 slotBase ∧
      sV = BitVec.ofNat 64 s ∧
      outPtr = wit + BitVec.ofNat 64
        (mwwSlotLitsOff nFns nFrames nSl +
          4 * mwwSlotLitOff witBs nFns nFrames (slotBase + 1 + s)) ∧
      (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧ ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)) →
        Q (rc, ()) m)

@[expose] def mwCheckWireHiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  mwCheckWireHiSpecRange 14 18

theorem mwCheckWireHi_wp (Γ : Env) :
    ∀ xs m Q X, mwCheckWireHiSpec xs m Q X → Func.wp Γ mwCheckWireHiBody xs m Q X := by
  rintro ⟨pkg, wit, opOffV, slotBaseV, sV, outPtr, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hMww, hSlLt, hTagLo, hTagHi, hOpEnd,
      hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hOutPtrEq, hm, hQ⟩
  subst hOpEq hSbEq hSEq hOutPtrEq
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (witBs.At wit) ⋆ R)) m := by fperm hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ R)) m := by fperm hm
  have hSec := mww_sec_fits hMww
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let metaBase := mwwSlotMetaOff nFns nFr; let slBase := mwwSlotLitsOff nFns nFr nSl
  let gSlot := slotBase + 1 + s; let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hMetaBd : metaBase + 12 * nSl ≤ witBs.length := hSec.2.1
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := hSec.2.2
  have hPtrs := mww_ptrs_lt64 hFnsBd hFrBd hSlBd hSLBd
  have hOutFit' : outOff + outW ≤ nSL := hOutFit
  have hGSlotEq : slotBase + (1 + s) = gSlot := (Nat.add_assoc slotBase 1 s).symm
  have hGSlot64 : gSlot < 2 ^ 64 := Nat.lt_trans hSlLt (lt_d hSlBd rfl)
  have h1s64 : 1 + s < 2 ^ 64 := Nat.lt_of_le_of_lt (hGSlotEq ▸ Nat.le_add_left _ _) hGSlot64
  have hOp16 : opOff + 16 ≤ pkgBs.length := Nat.le_trans (Nat.add_le_add_left
    (w2agOpBytes_ge16 (Nat.le_trans (by decide) hTagLo) (Nat.le_trans hTagHi (by decide))) opOff)
    hOpEnd
  let mP := wit + (40 : BitVec 64) +
    (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3)
  have hMetaPtr : mP = wit + BitVec.ofNat 64 metaBase := mww_metaBase_ptr wit hPtrs.1
  have hSlPtr : mP + (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) =
      wit + BitVec.ofNat 64 slBase := by rw [hMetaPtr, mww_slBase_ptr wit hPtrs.2.1]; rfl
  have hSlotMetaPtr : ∀ (u : UInt32), u.toNat < 1 + s →
      mP + (BitVec.ofNat 64 slotBase + u.toBitVec.setWidth 64) * (12 : BitVec 64) =
        wit + BitVec.ofNat 64 (metaBase + 12 * (slotBase + u.toNat)) := fun u hu => by
    have hSlU : slotBase + u.toNat < nSl := slot_lt_nSl hu hSlLt
    rw [hMetaPtr, extuw_toBitVec, bv64_ofNat_add (Nat.lt_trans hSlU (lt_d hSlBd rfl)),
      mww_slotMeta_ptr wit (step_lt64 (by decide : 0 < 12) hSlU hMetaBd hW64)]
  have hSlotLitPtr : ∀ (k : Nat), k < 1 + s →
      mP + (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64) +
        ((rdU32At witBs (metaBase + 12 * (slotBase + k))).toBitVec.setWidth 64 <<< 2) =
        wit + BitVec.ofNat 64 (slBase + 4 * mwwSlotLitOff witBs nFns nFr (slotBase + k)) :=
    fun k hk => by
      have hpk := hPrior k hk; dsimp only [mwwSlotLitOff] at hpk
      rw [hSlPtr, mww_u32_ptr wit (Nat.lt_of_le_of_lt (Nat.add_le_add_left
        (Nat.mul_le_mul_left 4 (Nat.le_trans (Nat.le_add_right _ _) hpk)) _) hPtrs.2.2)]; rfl
  have hGSlotFit : metaBase + 12 * gSlot + 12 ≤ witBs.length := step_fit hSlLt hMetaBd
  have hGSlotPtr : mP + (BitVec.ofNat 64 slotBase + ((1 : BitVec 64) + BitVec.ofNat 64 s)) * 12 =
      wit + BitVec.ofNat 64 (metaBase + 12 * gSlot) := by
    rw [hMetaPtr, bv64_lit_add_ofNat 1 s h1s64, bv64_ofNat_add (hGSlotEq.symm ▸ hGSlot64),
      hGSlotEq, mww_slotMeta_ptr wit (step_lt64 (by decide : 0 < 12) hSlLt hMetaBd hW64)]
  dsimp only [Func.wp, mwCheckWireHiBody]; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 4) rfl (le_d rfl hW40) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 8) rfl (le_d rfl hW40) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 12) rfl (le_d rfl hW40) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 4 hGSlotPtr hGSlotFit hW64 rfl hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq rfl (fit0 hOp16 rfl) hP64 hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 4 rfl hOp16 hP64 rfl hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 8 rfl hOp16 hP64 rfl hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 12 rfl hOp16 hP64 rfl hmP ?_
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat; let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat
  have hp0Lt := (rdU32At pkgBs (opOff + 4)).toNat_lt
  have hp1Lt := (rdU32At pkgBs (opOff + 8)).toNat_lt
  c0_hsplit_nobound
  · -- Case 14: extract(aw=p0, lo=p1, len=p2, a=p3)
    have hTag14 : (rdU32At pkgBs opOff).toNat = 14 :=
      u32_toNat_eq_of_setWidth64_lit 14 (by decide) hc
    have hOp20 : opOff + 20 ≤ pkgBs.length := by
      rwa [hTag14, show w2agOpBytes 14 _ = 20 from rfl] at hOpEnd
    clear hc; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 16 rfl hOp20 hP64 rfl hmP ?_
    let p3 := (rdU32At pkgBs (opOff + 16)).toNat
    frecipe split_ret0; have hOutWEq : outW = p2 := u32_toNat_eq_of_setWidth64 hc; clear hc
    frecipe split_ret0; have haLt : p3 < 1 + s := u32_lt_1add_of_mod h1s64 hc; clear hc
    c0_hfast_nogrp_nobound
    have hPam := hSlotMetaPtr (rdU32At pkgBs (opOff + 16)) haLt
    have hPamFit := step_fit (slot_lt_nSl haLt hSlLt) hMetaBd
    refine wp_load_u32_eq hPam (fit0 hPamFit rfl) hW64 hmW ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 4 hPam hPamFit hW64 rfl hmW ?_
    let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p3)
    let aW := mwwSlotWidth witBs nFns nFr (slotBase + p3)
    have haFit : aOff + aW ≤ nSL := hPrior p3 haLt
    frecipe split_ret0; have haW : aW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
    c0_hsplit_nobound
    · have hp20 : p2 = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
      c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
      dsimp only [ModOpWitOk]; rw [hTag14]
      exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW,
        fun j hj => absurd (hp20 ▸ hj) (Nat.not_lt_zero j)⟩
    · have hp2Pos : 0 < p2 := u32_toNat_pos_of_setWidth64_ne0 hc
      clear hc; c0_hfast_nogrp_nobound; have hAPtr := hSlotLitPtr p3 haLt
      let inv14 (lim : Nat) : Prop :=
        ∀ k < lim, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k =
          if p1 + k < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p3) (p1 + k) else 0
      refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ inv14 p2)
        (fun rem xs mL =>
          ∃ j : Nat, j < p2 ∧ rem = p2 - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧ inv14 j)
        (fun _ _ mEnd h => by
          rcases h with ⟨rfl, hAll⟩; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
          dsimp only [ModOpWitOk]; rw [hTag14]; exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, hAll⟩)
        ?_ (fun _ L _ hL => hL p2 (0, ()) m
          ⟨0, hp2Pos, (Nat.sub_zero p2).symm, rfl, rfl, fun _ hk => nomatch hk⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
      subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
      have hp1j64 : p1 + j < 2 ^ 64 := Nat.lt_of_lt_of_le
        (Nat.add_lt_add hp1Lt (Nat.lt_trans hjLt (rdU32At pkgBs (opOff + 12)).toNat_lt)) (by decide)
      refine wp_load_u32_sl rfl hjLt (hOutWEq ▸ hOutFit') hSlBaseLt hW64 hmW ?_
      c0_hsplit_nobound
      · rw [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, u32_toNat_mod64,
          Nat.mod_eq_of_lt hp1j64] at hc; c0_hfast_nogrp_nobound
        refine wp_load_u32_sl_idx hAPtr (by rw [extuw_toBitVec, bv64_ofNat_add hp1j64])
          hc (haW ▸ haFit : aOff + p0 ≤ nSL) hSlBaseLt hW64 hmW ?_
        exact wp_jnz_eq32_u32_inc_bv (P := inv14) (extuw_toBitVec _) hjLt (u32_lt64 _) hRet0 hL hB
          fun hEq => forall_lt_succ hPrev (by
            rw [ite_eq_left hc, hGSlotEq, mwwSlotLit_eq, mwwSlotLit_eq]; exact hEq)
      · rw [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, u32_toNat_mod64,
          Nat.mod_eq_of_lt hp1j64] at hc
        exact wp_jnz_eq32_zero_inc_bv (P := inv14) (extuw_toBitVec _) hjLt (u32_lt64 _) hRet0 hL hB
          fun hEq => forall_lt_succ hPrev (by
            rw [ite_eq_right hc, hGSlotEq, mwwSlotLit_eq]; exact hEq)
  · clear hc; c0_hsplit_nobound
    · -- Case 15: concat(w1=p0, w2=p1, hi=p2, lo=p3)
      have hTag15 : (rdU32At pkgBs opOff).toNat = 15 :=
        u32_toNat_eq_of_setWidth64_lit 15 (by decide) hc
      have hOp20 : opOff + 20 ≤ pkgBs.length := by
        rwa [hTag15, show w2agOpBytes 15 _ = 20 from rfl] at hOpEnd
      clear hc; c0_hfast_nogrp_nobound
      refine wp_load_u32_off 16 rfl hOp20 hP64 rfl hmP ?_
      let p3 := (rdU32At pkgBs (opOff + 16)).toNat
      have hSum64 : p0 + p1 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.add_lt_add hp0Lt hp1Lt) (by decide)
      have hSumEq : (rdU32At pkgBs (opOff + 4)).toBitVec.setWidth 64 +
          (rdU32At pkgBs (opOff + 8)).toBitVec.setWidth 64 = BitVec.ofNat 64 (p0 + p1) := by
        rw [extuw_toBitVec, extuw_toBitVec, bv64_ofNat_add hSum64]
      frecipe split_ret0
      have hOutWEq : outW = p0 + p1 := by
        rw [hSumEq] at hc; exact u32_toNat_eq_of_setWidth64_ofNat hSum64 hc
      clear hc; frecipe split_ret0; have hhiLt : p2 < 1 + s := u32_lt_1add_of_mod h1s64 hc
      clear hc; frecipe split_ret0; have hloLt : p3 < 1 + s := u32_lt_1add_of_mod h1s64 hc
      clear hc; c0_hfast_nogrp_nobound
      have hPhm := hSlotMetaPtr (rdU32At pkgBs (opOff + 12)) hhiLt
      have hPhmFit := step_fit (slot_lt_nSl hhiLt hSlLt) hMetaBd
      have hPlm := hSlotMetaPtr (rdU32At pkgBs (opOff + 16)) hloLt
      have hPlmFit := step_fit (slot_lt_nSl hloLt hSlLt) hMetaBd
      refine wp_load_u32_eq hPhm (fit0 hPhmFit rfl) hW64 hmW ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_off 4 hPhm hPhmFit hW64 rfl hmW ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_eq hPlm (fit0 hPlmFit rfl) hW64 hmW ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_off 4 hPlm hPlmFit hW64 rfl hmW ?_
      let hiOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
      let hiW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
      let loOff := mwwSlotLitOff witBs nFns nFr (slotBase + p3)
      let loW := mwwSlotWidth witBs nFns nFr (slotBase + p3)
      have hhiFit : hiOff + hiW ≤ nSL := hPrior p2 hhiLt
      have hloFit : loOff + loW ≤ nSL := hPrior p3 hloLt
      frecipe split_ret0; have hhiW : hiW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
      frecipe split_ret0; have hloW : loW = p1 := u32_toNat_eq_of_setWidth64 hc; clear hc
      c0_hsplit_nobound
      · rw [hSumEq] at hc
        have hSum0 : p0 + p1 = 0 := (bv64_ofNat_eq_iff hSum64 (by decide)).mp hc
        c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
        dsimp only [ModOpWitOk]; rw [hTag15]
        exact ⟨hOutFit, hOutBd, hOutWEq, hhiLt, hloLt, hhiW, hloW,
          fun j hj => absurd (hSum0 ▸ hj) (Nat.not_lt_zero j)⟩
      · rw [hSumEq] at hc
        have hSumPos : 0 < p0 + p1 := Nat.pos_of_ne_zero fun h => hc (by rw [h]; rfl)
        clear hc; c0_hfast_nogrp_nobound
        have hHiPtr := hSlotLitPtr p2 hhiLt; have hLoPtr := hSlotLitPtr p3 hloLt
        let inv15 (lim : Nat) : Prop :=
          ∀ k < lim, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k =
            if k < p1 then mwwSlotLit witBs nFns nFr nSl (slotBase + p3) k
            else mwwSlotLit witBs nFns nFr nSl (slotBase + p2) (k - p1)
        refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ inv15 (p0 + p1))
          (fun rem xs mL => ∃ j : Nat, j < p0 + p1 ∧ rem = p0 + p1 - j ∧
            xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧ inv15 j)
          (fun _ _ mEnd h => by
            rcases h with ⟨rfl, hAll⟩; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
            dsimp only [ModOpWitOk]; rw [hTag15]
            exact ⟨hOutFit, hOutBd, hOutWEq, hhiLt, hloLt, hhiW, hloW, hAll⟩)
          ?_ (fun _ L _ hL => hL (p0 + p1) (0, ()) m
            ⟨0, hSumPos, (Nat.sub_zero _).symm, rfl, rfl, fun _ hk => nomatch hk⟩)
        rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
        subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
        have hj64 : j < 2 ^ 64 := Nat.lt_trans hjLt hSum64
        refine wp_load_u32_sl rfl hjLt (hOutWEq ▸ hOutFit') hSlBaseLt hW64 hmW ?_
        c0_hsplit_nobound
        · rw [UInt32.toNat_toBitVec, u32_toNat_mod64, Nat.mod_eq_of_lt hj64] at hc
          c0_hfast_nogrp_nobound
          refine wp_load_u32_sl hLoPtr hc (hloW ▸ hloFit : loOff + p1 ≤ nSL) hSlBaseLt hW64 hmW ?_
          exact wp_jnz_eq32_u32_inc_bv (P := inv15) hSumEq hjLt hSum64 hRet0 hL hB fun hEq =>
            forall_lt_succ hPrev (by
              rw [ite_eq_left hc, hGSlotEq, mwwSlotLit_eq, mwwSlotLit_eq]; exact hEq)
        · rw [UInt32.toNat_toBitVec, u32_toNat_mod64, Nat.mod_eq_of_lt hj64] at hc
          c0_hfast_nogrp_nobound; have hge : p1 ≤ j := Nat.le_of_not_lt hc
          refine wp_load_u32_sl_idx hHiPtr (by rw [extuw_toBitVec, bv64_sub_ofNat hge hj64])
            (Nat.sub_lt_left_of_lt_add hge (Nat.add_comm p0 p1 ▸ hjLt))
            (hhiW ▸ hhiFit : hiOff + p0 ≤ nSL) hSlBaseLt hW64 hmW ?_
          exact wp_jnz_eq32_u32_inc_bv (P := inv15) hSumEq hjLt hSum64 hRet0 hL hB fun hEq =>
            forall_lt_succ hPrev (by
              rw [ite_eq_right hc, hGSlotEq, mwwSlotLit_eq, mwwSlotLit_eq]; exact hEq)
    · clear hc; c0_hsplit_nobound
      · -- Case 16: zext(aw=p0, w'=p1, a=p2)
        have hTag16 : (rdU32At pkgBs opOff).toNat = 16 :=
          u32_toNat_eq_of_setWidth64_lit 16 (by decide) hc
        clear hc; frecipe split_ret0; have hOutWEq : outW = p1 := u32_toNat_eq_of_setWidth64 hc
        clear hc; frecipe split_ret0; have haLt : p2 < 1 + s := u32_lt_1add_of_mod h1s64 hc
        clear hc; c0_hfast_nogrp_nobound
        have hPam := hSlotMetaPtr (rdU32At pkgBs (opOff + 12)) haLt
        have hPamFit := step_fit (slot_lt_nSl haLt hSlLt) hMetaBd
        refine wp_load_u32_eq hPam (fit0 hPamFit rfl) hW64 hmW ?_; c0_hfast_nogrp_nobound
        refine wp_load_u32_off 4 hPam hPamFit hW64 rfl hmW ?_
        let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
        let aW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
        have haFit : aOff + aW ≤ nSL := hPrior p2 haLt
        frecipe split_ret0; have haW : aW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
        c0_hsplit_nobound
        · have hp10 : p1 = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
          c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
          dsimp only [ModOpWitOk]; rw [hTag16]
          exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW,
            fun j hj => absurd (hp10 ▸ hj) (Nat.not_lt_zero j)⟩
        · have hp1Pos : 0 < p1 := u32_toNat_pos_of_setWidth64_ne0 hc
          clear hc; c0_hfast_nogrp_nobound; have hAPtr := hSlotLitPtr p2 haLt
          let inv16 (lim : Nat) : Prop :=
            ∀ k < lim, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k =
              if k < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) k else 0
          refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ inv16 p1)
            (fun rem xs mL =>
              ∃ j : Nat, j < p1 ∧ rem = p1 - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧ inv16 j)
            (fun _ _ mEnd h => by
              rcases h with ⟨rfl, hAll⟩; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
              dsimp only [ModOpWitOk]; rw [hTag16]
              exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, hAll⟩)
            ?_ (fun _ L _ hL => hL p1 (0, ()) m
              ⟨0, hp1Pos, (Nat.sub_zero p1).symm, rfl, rfl, fun _ hk => nomatch hk⟩)
          rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
          subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
          have hj64 : j < 2 ^ 64 := Nat.lt_trans hjLt (u32_lt64 _)
          refine wp_load_u32_sl rfl hjLt (hOutWEq ▸ hOutFit') hSlBaseLt hW64 hmW ?_
          c0_hsplit_nobound
          · rw [UInt32.toNat_toBitVec, u32_toNat_mod64, Nat.mod_eq_of_lt hj64] at hc
            c0_hfast_nogrp_nobound
            refine wp_load_u32_sl hAPtr hc (haW ▸ haFit : aOff + p0 ≤ nSL) hSlBaseLt hW64 hmW ?_
            exact wp_jnz_eq32_u32_inc_bv (P := inv16) (extuw_toBitVec _) hjLt (u32_lt64 _) hRet0
              hL hB fun hEq => forall_lt_succ hPrev (by
                rw [ite_eq_left hc, hGSlotEq, mwwSlotLit_eq, mwwSlotLit_eq]; exact hEq)
          · rw [UInt32.toNat_toBitVec, u32_toNat_mod64, Nat.mod_eq_of_lt hj64] at hc
            exact wp_jnz_eq32_zero_inc_bv (P := inv16) (extuw_toBitVec _) hjLt (u32_lt64 _) hRet0
              hL hB fun hEq => forall_lt_succ hPrev (by
                rw [ite_eq_right hc, hGSlotEq, mwwSlotLit_eq]; exact hEq)
      · clear hc; c0_hsplit_nobound
        · -- Case 17: sext(aw=p0, w'=p1, a=p2)
          have hTag17 : (rdU32At pkgBs opOff).toNat = 17 :=
            u32_toNat_eq_of_setWidth64_lit 17 (by decide) hc
          clear hc; frecipe split_ret0; have hOutWEq : outW = p1 := u32_toNat_eq_of_setWidth64 hc
          clear hc; frecipe split_ret0; have haLt : p2 < 1 + s := u32_lt_1add_of_mod h1s64 hc
          clear hc; c0_hfast_nogrp_nobound
          have hPam := hSlotMetaPtr (rdU32At pkgBs (opOff + 12)) haLt
          have hPamFit := step_fit (slot_lt_nSl haLt hSlLt) hMetaBd
          refine wp_load_u32_eq hPam (fit0 hPamFit rfl) hW64 hmW ?_; c0_hfast_nogrp_nobound
          refine wp_load_u32_off 4 hPam hPamFit hW64 rfl hmW ?_
          let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
          let aW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
          have haFit : aOff + aW ≤ nSL := hPrior p2 haLt
          frecipe split_ret0; have haW : aW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
          c0_hsplit_nobound
          · have hp10 : p1 = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
            c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
            dsimp only [ModOpWitOk]; rw [hTag17]
            exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW,
              fun j hj => absurd (hp10 ▸ hj) (Nat.not_lt_zero j)⟩
          · have hp1Pos : 0 < p1 := u32_toNat_pos_of_setWidth64_ne0 hc
            clear hc; have hAPtr := hSlotLitPtr p2 haLt
            let inv17 (lim : Nat) : Prop :=
              ∀ k < lim, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k =
                if k < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) k
                else if 0 < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) (p0 - 1) else 0
            have hOk17 : ∀ mEnd, m = mEnd ∧ inv17 p1 → Q (1#64, ()) mEnd := fun _ h =>
              h.1 ▸ hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => by
                dsimp only [ModOpWitOk]; rw [hTag17]
                exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, h.2⟩⟩)
            c0_hsplit_nobound
            · have hp00 : p0 = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
              refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ inv17 p1)
                (fun rem xs mL =>
                  ∃ j : Nat, j < p1 ∧ rem = p1 - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧ inv17 j)
                (fun _ _ => hOk17) ?_ (fun _ L _ hL => hL p1 (0, ()) m
                  ⟨0, hp1Pos, (Nat.sub_zero p1).symm, rfl, rfl, fun _ hk => nomatch hk⟩)
              rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
              subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
              refine wp_load_u32_sl rfl hjLt (hOutWEq ▸ hOutFit') hSlBaseLt hW64 hmW ?_
              exact wp_jnz_eq32_zero_inc_bv (P := inv17) (extuw_toBitVec _) hjLt (u32_lt64 _) hRet0
                hL hB fun hEq => forall_lt_succ hPrev (by
                  simp only [hp00, Nat.not_lt_zero, ↓reduceIte, hGSlotEq, mwwSlotLit_eq]; exact hEq)
            · have hp0Pos : 0 < p0 := u32_toNat_pos_of_setWidth64_ne0 hc
              clear hc; c0_hfast_nogrp_nobound
              refine wp_load_u32_sl_idx hAPtr
                (by rw [extuw_toBitVec, bv64_sub_lit p0 1 hp0Pos (u32_lt64 _)])
                (Nat.sub_lt hp0Pos Nat.zero_lt_one) (by rwa [← haW]) hSlBaseLt hW64 hmW ?_
              refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ inv17 p1)
                (fun rem xs mL =>
                  ∃ j : Nat, j < p1 ∧ rem = p1 - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧ inv17 j)
                (fun _ _ => hOk17) ?_ (fun _ L _ hL => hL p1 (0, ()) m
                  ⟨0, hp1Pos, (Nat.sub_zero p1).symm, rfl, rfl, fun _ hk => nomatch hk⟩)
              rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
              subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
              have hj64 : j < 2 ^ 64 := Nat.lt_trans hjLt (u32_lt64 _)
              refine wp_load_u32_sl rfl hjLt (hOutWEq ▸ hOutFit') hSlBaseLt hW64 hmW ?_
              c0_hsplit_nobound
              · rw [UInt32.toNat_toBitVec, u32_toNat_mod64, Nat.mod_eq_of_lt hj64] at hc
                c0_hfast_nogrp_nobound
                refine wp_load_u32_sl hAPtr hc (haW ▸ haFit : aOff + p0 ≤ nSL) hSlBaseLt hW64 hmW ?_
                exact wp_jnz_eq32_u32_inc_bv (P := inv17) (extuw_toBitVec _) hjLt (u32_lt64 _)
                  hRet0 hL hB fun hEq => forall_lt_succ hPrev (by
                    rw [ite_eq_left hc, hGSlotEq, mwwSlotLit_eq, mwwSlotLit_eq]; exact hEq)
              · rw [UInt32.toNat_toBitVec, u32_toNat_mod64, Nat.mod_eq_of_lt hj64] at hc
                exact wp_jnz_eq32_u32_inc_bv (P := inv17) (extuw_toBitVec _) hjLt (u32_lt64 _)
                  hRet0 hL hB fun hEq => forall_lt_succ hPrev (by
                    rw [ite_eq_right hc, ite_eq_left hp0Pos, hGSlotEq, mwwSlotLit_eq, mwwSlotLit_eq]
                    exact hEq)
        · -- Case 18: rep(ew=p0, n=p1, a=p2)
          clear hc; frecipe split_ret0
          have hTag18 : (rdU32At pkgBs opOff).toNat = 18 :=
            u32_toNat_eq_of_setWidth64_lit 18 (by decide) hc
          have hProdLt : p0 * p1 < 2 ^ 64 :=
            Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hp0Lt hp1Lt) (by decide)
          have hProdEq : (rdU32At pkgBs (opOff + 4)).toBitVec.setWidth 64 *
              (rdU32At pkgBs (opOff + 8)).toBitVec.setWidth 64 = BitVec.ofNat 64 (p0 * p1) := by
            rw [extuw_toBitVec, extuw_toBitVec, bv64_mul_ofNat hProdLt (u32_lt64 _) (u32_lt64 _)]
          clear hc; frecipe split_ret0
          have hOutWEq : outW = p0 * p1 := by
            rw [hProdEq] at hc; exact u32_toNat_eq_of_setWidth64_ofNat hProdLt hc
          clear hc; frecipe split_ret0; have haLt : p2 < 1 + s := u32_lt_1add_of_mod h1s64 hc
          clear hc; c0_hfast_nogrp_nobound
          have hPam := hSlotMetaPtr (rdU32At pkgBs (opOff + 12)) haLt
          have hPamFit := step_fit (slot_lt_nSl haLt hSlLt) hMetaBd
          refine wp_load_u32_eq hPam (fit0 hPamFit rfl) hW64 hmW ?_; c0_hfast_nogrp_nobound
          refine wp_load_u32_off 4 hPam hPamFit hW64 rfl hmW ?_
          let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
          let aW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
          have haFit : aOff + aW ≤ nSL := hPrior p2 haLt
          frecipe split_ret0; have haW : aW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
          c0_hsplit_nobound
          · rw [hProdEq] at hc
            have hP0 : p0 * p1 = 0 := (bv64_ofNat_eq_iff hProdLt (by decide)).mp hc
            c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
            dsimp only [ModOpWitOk]; rw [hTag18]
            exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW,
              fun j hj => absurd (hP0 ▸ hj) (Nat.not_lt_zero j)⟩
          · rw [hProdEq] at hc
            have hProdPos : 0 < p0 * p1 := Nat.pos_of_ne_zero fun h => hc (by rw [h]; rfl)
            have hp0Pos : 0 < p0 := Nat.pos_of_mul_pos_right hProdPos
            have hp1Pos : 0 < p1 := Nat.pos_of_mul_pos_left hProdPos
            clear hc; c0_hfast_nogrp_nobound; have hAPtr := hSlotLitPtr p2 haLt
            let inv18 (lim : Nat) : Prop :=
              ∀ j < lim, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j =
                if 0 < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) (j % p0) else 0
            refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ inv18 (p1 * p0))
              (fun rem xs mL => ∃ r : Nat, r < p1 ∧ rem = p1 - r ∧
                xs.1 = BitVec.ofNat 64 r ∧ m = mL ∧ inv18 (r * p0))
              (fun _ _ mEnd h => by
                rcases h with ⟨rfl, hAll⟩; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
                dsimp only [ModOpWitOk]; rw [hTag18]
                exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW,
                  fun j hj => hAll j (by rw [Nat.mul_comm]; exact hj)⟩)
              ?_ (fun _ L _ hL => hL p1 (0, ()) m
                ⟨0, hp1Pos, (Nat.sub_zero p1).symm, rfl, rfl, fun _ hj => by simp at hj⟩)
            rintro B L rem ⟨rv, ⟨⟩⟩ mL hB hL ⟨r, hrLt, hrem, rfl, rfl, hPrevR⟩
            subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
            have hrp0Lt : r * p0 < p0 * p1 := by
              rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left hrLt hp0Pos
            have hrp0Lt64 : r * p0 < 2 ^ 64 := Nat.lt_trans hrp0Lt hProdLt
            refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ inv18 ((r + 1) * p0))
              (fun remK xs mK => ∃ k : Nat, k < p0 ∧ remK = p0 - k ∧
                xs.1 = BitVec.ofNat 64 k ∧ m = mK ∧ inv18 (r * p0 + k))
              (fun _ _ mEnd h => by
                rcases h with ⟨rfl, hAllR1⟩; dsimp only [Blocks.get_here]
                exact wp_loop_inc_bv (P := fun r' => inv18 (r' * p0))
                  (extuw_toBitVec _) hrLt (u32_lt64 _) hL hB hAllR1)
              ?_ (fun _ LK _ hLK => hLK p0 (0, ()) m
                ⟨0, hp0Pos, (Nat.sub_zero p0).symm, rfl, rfl, by simpa using hPrevR⟩)
            rintro BK LK remK ⟨kv, ⟨⟩⟩ mK hBK hLK ⟨k, hkLt, hremK, rfl, rfl, hPrevK⟩
            subst hremK; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
            have hrkLt : r * p0 + k < p0 * p1 :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt (r * p0))
                (by rw [← Nat.succ_mul, Nat.mul_comm p0 p1]; exact Nat.mul_le_mul_right p0 hrLt)
            refine wp_load_u32_sl hAPtr hkLt (by rwa [← haW]) hSlBaseLt hW64 hmW ?_
            c0_hfast_nogrp_nobound
            refine wp_load_u32_sl_idx rfl (by
                rw [extuw_toBitVec, bv64_mul_ofNat hrp0Lt64 (Nat.lt_trans hrLt (u32_lt64 _))
                  (u32_lt64 _), bv64_ofNat_add (Nat.lt_trans hrkLt hProdLt)])
              hrkLt (hOutWEq ▸ hOutFit') hSlBaseLt hW64 hmW ?_
            exact wp_jnz_eq32_u32_inc_bv (P := fun k' => inv18 (r * p0 + k'))
              (extuw_toBitVec _) hkLt (u32_lt64 _) hRet0 hLK
              (fun xs m' h => hBK xs m' (by
                rcases xs with ⟨⟩; simpa only [Nat.add_mul, Nat.one_mul] using h))
              fun hEq => by
                rw [← Nat.add_assoc]; exact forall_lt_succ hPrevK (by
                  simp only [hp0Pos, ↓reduceIte, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hkLt,
                    hGSlotEq, mwwSlotLit_eq]; exact hEq)

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
