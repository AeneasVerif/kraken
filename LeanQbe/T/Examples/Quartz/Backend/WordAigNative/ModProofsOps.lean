/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModProgram
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ProofsOps
import LeanQbe.T.Logic.BytesUnaligned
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
  · rw [aigHdrGates_cec2 hMag]; omega

/-- Lift `CheckAndRaw` on a `CEC2` buffer to `CheckAndLit g` for any matching `Aig`. -/
theorem checkAndRaw_to_cec_aig {cecBs : List UInt8} {g : Aig}
    (hMag : rdU32At cecBs 0 = cec2Magic)
    (hA : g.A = (rdU32At cecBs 8).toNat)
    (hSz : g.nodes.size = (rdU32At cecBs 12).toNat)
    (hNd : ∀ i (hi : i < (rdU32At cecBs 12).toNat),
      g.nodes[i]'(by omega) = (rdU32At cecBs (20 + 8 * i), rdU32At cecBs (20 + 8 * i + 4)))
    {res a b : UInt32} (h : CheckAndRaw cecBs res a b) :
    CheckAndLit g res a b := by
  dsimp only [CheckAndRaw] at h
  rw [aigHdrAtoms_cec2 hMag, aigHdrGates_cec2 hMag] at h
  dsimp only [CheckAndLit]
  refine ⟨by rw [hA, hSz]; exact h.1, by rw [hA, hSz]; exact h.2.1, ?_⟩
  have hb := h.2.2
  by_cases h0 : a = 0 ∨ b = 0
  · simp only [h0, ↓reduceIte] at hb ⊢; exact hb
  · simp only [h0, ↓reduceIte] at hb ⊢
    by_cases ha1 : a = 1
    · simp only [ha1, ↓reduceIte] at hb ⊢; exact hb
    · simp only [ha1, ↓reduceIte] at hb ⊢
      by_cases hb1 : b = 1
      · simp only [hb1, ↓reduceIte] at hb ⊢; exact hb
      · simp only [hb1, ↓reduceIte] at hb ⊢
        by_cases hab : a = b
        · simp only [hab, ↓reduceIte] at hb ⊢; exact hb
        · simp only [hab, ↓reduceIte] at hb ⊢
          by_cases hinv : a = b ^^^ 1
          · simp only [hinv, ↓reduceIte] at hb ⊢; exact hb
          · simp only [hinv, ↓reduceIte] at hb ⊢
            rcases hb with ⟨hEv, hGe, hLt, hPair⟩
            have hIdx : (res >>> 1).toNat - (g.A + 1) < (rdU32At cecBs 12).toNat := by
              rw [hA]; omega
            refine ⟨hEv, by rw [hA]; exact hGe, by rw [hA, hSz]; omega, ?_⟩
            rw [hNd _ hIdx, hA]; exact hPair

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
    {res a b w1 w2 : UInt32} (h : CheckXorRaw cecBs res a b w1 w2) :
    CheckXorLit g res a b w1 w2 :=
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
  · left
    rw [aigHdrAtoms_cec2 hMag, aigHdrGates_cec2 hMag] at h3
    exact ⟨h1, h2, by rw [hA, hSz]; exact h3⟩
  · right
    exact ⟨checkAndRaw_to_cec_aig hMag hA hSz hNd h1,
      checkAndRaw_to_cec_aig hMag hA hSz hNd h2,
      checkOrRaw_to_cec_aig hMag hA hSz hNd h3⟩

theorem checkFaRaw_to_cec_aig {cecBs : List UInt8} {g : Aig}
    (hMag : rdU32At cecBs 0 = cec2Magic) (hA : g.A = (rdU32At cecBs 8).toNat)
    (hSz : g.nodes.size = (rdU32At cecBs 12).toNat)
    (hNd : ∀ i (hi : i < (rdU32At cecBs 12).toNat),
      g.nodes[i]'(by omega) = (rdU32At cecBs (20 + 8 * i), rdU32At cecBs (20 + 8 * i + 4)))
    {sum cout a b cin w1 w2 axb w3 w4 ab cAxb : UInt32}
    (h : CheckFaRaw cecBs sum cout a b cin w1 w2 axb w3 w4 ab cAxb) :
    CheckFaLit g sum cout a b cin w1 w2 axb w3 w4 ab cAxb :=
  ⟨checkXorRaw_to_cec_aig hMag hA hSz hNd h.1, checkXorRaw_to_cec_aig hMag hA hSz hNd h.2.1,
   checkAndRaw_to_cec_aig hMag hA hSz hNd h.2.2.1,
   checkAndRaw_to_cec_aig hMag hA hSz hNd h.2.2.2.1,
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
    Nat.mod_eq_of_lt (by omega : n % 32 < 2 ^ 64)]

theorem bv32_trunc_and31 (n : Nat) :
    BitVec.setWidth 32 (BitVec.ofNat 64 (n % 32)) = (UInt32.ofNat (n % 32)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt32.toNat_toBitVec,
    UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n % 32 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n % 32 < 2 ^ 32)]

theorem bv32_ushr_and1_eq_ite (w : UInt32) (sh : Nat) (_hsh : sh < 32) :
    ((w.toBitVec >>> ((UInt32.ofNat sh).toBitVec.toNat % 32)) &&& (1 : BitVec 32)) =
      (if ((w >>> UInt32.ofNat sh) &&& 1) != 0 then (1 : UInt32) else 0).toBitVec := by
  have hL : ((w.toBitVec >>> ((UInt32.ofNat sh).toBitVec.toNat % 32)) &&& (1 : BitVec 32)) =
      ((w >>> UInt32.ofNat sh) &&& 1).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, UInt32.toNat_toBitVec,
      UInt32.toNat_and, UInt32.toNat_shiftRight]
    rfl
  rw [hL]
  have hlt : ((w >>> UInt32.ofNat sh) &&& 1).toNat < 2 := by
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
    exact Nat.mod_lt _ (by decide)
  by_cases hz : ((w >>> UInt32.ofNat sh) &&& 1) = 0
  · simp [hz]
  · have h1 : ((w >>> UInt32.ofNat sh) &&& 1) = 1 := by
      apply UInt32.toNat_inj.mp
      have : ((w >>> UInt32.ofNat sh) &&& 1).toNat ≠ 0 := fun h => hz (UInt32.toNat_inj.mp h)
      rw [show (1 : UInt32).toNat = 1 from rfl]; omega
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
  omega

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
  unfold w2agOpBytes
  have h0 : tag ≠ 0 := by omega
  simp only [h0, ↓reduceIte]
  by_cases h1 : tag = 1
  · simp only [h1, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]
    by_cases h16 : (2 ≤ tag ∧ tag ≤ 7) ∨ (11 ≤ tag ∧ tag ≤ 13) ∨ (16 ≤ tag ∧ tag ≤ 18)
    · simp only [h16, ↓reduceIte]; omega
    · simp only [h16, hle, ↓reduceIte]; omega

/-- `16 ≤ w2agOpBytes tag p0` for any `2 ≤ tag ≤ 20`. -/
theorem w2agOpBytes_ge16 {tag p0 : Nat} (hpos : 2 ≤ tag) (hle : tag ≤ 20) :
    16 ≤ w2agOpBytes tag p0 := by
  unfold w2agOpBytes
  have h0 : tag ≠ 0 := by omega
  have h1 : tag ≠ 1 := by omega
  simp only [h0, h1, ↓reduceIte]
  by_cases h16 : (2 ≤ tag ∧ tag ≤ 7) ∨ (11 ≤ tag ∧ tag ≤ 13) ∨ (16 ≤ tag ∧ tag ≤ 18)
  · simp only [h16, ↓reduceIte]; omega
  · simp only [h16, hle, ↓reduceIte]; omega

/-- Direct arithmetic match of the branchless 64-bit `w2agOpBytes` selector for `1 ≤ tag ≤ 20`. -/
theorem bv64_w2agOpBytes_nonzero {tag p0 : Nat} (hpos : 1 ≤ tag) (hle : tag ≤ 20) :
    (if (BitVec.ofNat 64 tag == 1) = true then (12 : BitVec 64)
     else if ((BitVec.ofNat 64 tag).ule 7 ||
           BitVec.ule 11 (BitVec.ofNat 64 tag) && (BitVec.ofNat 64 tag).ule 13 ||
         BitVec.ule 16 (BitVec.ofNat 64 tag) && (BitVec.ofNat 64 tag).ule 18) = true
       then 16 else 20) = BitVec.ofNat 64 (w2agOpBytes tag p0) := by
  have hlt : tag < 2 ^ 64 := by omega
  by_cases h1 : tag = 1
  · subst h1; rfl
  · have hneq : (BitVec.ofNat 64 tag == 1) = false := by
      cases h : (BitVec.ofNat 64 tag == 1)
      · rfl
      · exfalso; exact h1 ((bv64_ofNat_eq_iff hlt (by decide)).mp (beq_iff_eq.mp h))
    rw [hneq, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
    have hule : ∀ (a : Nat), (BitVec.ofNat 64 tag).ule (BitVec.ofNat 64 a) =
        decide (tag ≤ a % 2 ^ 64) := fun a => by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have huleL : ∀ (a : Nat), BitVec.ule (BitVec.ofNat 64 a) (BitVec.ofNat 64 tag) =
        decide (a % 2 ^ 64 ≤ tag) := fun a => by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hu7 : (BitVec.ofNat 64 tag).ule 7 = decide (tag ≤ 7) := hule 7
    have hu11 : BitVec.ule 11 (BitVec.ofNat 64 tag) = decide (11 ≤ tag) := huleL 11
    have hu13 : (BitVec.ofNat 64 tag).ule 13 = decide (tag ≤ 13) := hule 13
    have hu16 : BitVec.ule 16 (BitVec.ofNat 64 tag) = decide (16 ≤ tag) := huleL 16
    have hu18 : (BitVec.ofNat 64 tag).ule 18 = decide (tag ≤ 18) := hule 18
    rw [hu7, hu11, hu13, hu16, hu18]
    by_cases h16 : (2 ≤ tag ∧ tag ≤ 7) ∨ (11 ≤ tag ∧ tag ≤ 13) ∨ (16 ≤ tag ∧ tag ≤ 18)
    · rw [w2agOpBytes_eq_16 h16]
      have hc : (decide (tag ≤ 7) || decide (11 ≤ tag) && decide (tag ≤ 13) ||
          decide (16 ≤ tag) && decide (tag ≤ 18)) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [hc, ite_eq_left rfl]; rfl
    · rw [w2agOpBytes_eq_20 (by omega) hle h16]
      have hc : (decide (tag ≤ 7) || decide (11 ≤ tag) && decide (tag ≤ 13) ||
          decide (16 ≤ tag) && decide (tag ≤ 18)) = false := by
        rw [Bool.eq_false_iff]; intro h
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; omega
      rw [hc, ite_eq_right (fun h => absurd h Bool.false_ne_true)]; rfl

/-- Exact byte-size lower bound on `opOff` from `W2agOpsSpan`. -/
theorem w2agOpsSpan_step_le {pkgBs : List UInt8} {k pos endOff : Nat}
    (h : W2agOpsSpan pkgBs (k + 1) pos endOff) :
    pos + w2agOpBytes (rdU32At pkgBs pos).toNat (rdU32At pkgBs (pos + 4)).toNat ≤ pkgBs.length :=
  h.2.2.2.1

/-- Every `W2agOpsSpan` step has `tag ≤ 20`. -/
theorem w2agOpsSpan_tag_le {pkgBs : List UInt8} {k pos endOff : Nat}
    (h : W2agOpsSpan pkgBs (k + 1) pos endOff) :
    (rdU32At pkgBs pos).toNat ≤ 20 :=
  h.2.1

/-! ## 2. `mw_check_cec_wf` WP Proof -/

@[expose] def mwCheckCecWfSpec : Spec [i64] [i64] :=
  fun (cec, ()) m Q _ =>
    ∃ (cecBs : List UInt8) (R : Mem 64 → Prop),
      CecBufWf cecBs ∧
      (Eq (cecBs.At cec) ⋆ R) m ∧
      (∀ rc : BitVec 64, (rc = 0#64 ∨ (rc = 1#64 ∧ CecTopoWfRaw cecBs)) → Q (rc, ()) m)

theorem mwCheckCecWf_wp (Γ : Env) :
    ∀ xs m Q X, mwCheckCecWfSpec xs m Q X → Func.wp Γ mwCheckCecWfBody xs m Q X := by
  rintro ⟨cec, ⟨⟩⟩ m Q X ⟨cecBs, R, hWf, hm, hQ⟩
  rcases hWf with ⟨h20, h64, _, _, hTot, hOPos, hOBd, hLen⟩
  let nPi := (rdU32At cecBs 8).toNat
  let nG := (rdU32At cecBs 12).toNat
  let nO := (rdU32At cecBs 16).toNat
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hMaxN : cecMaxNodes = 0x04000000 := rfl
  have hMaxO : cecMaxOut = 1048576 := rfl
  have hLen64 : 20 + 8 * nG + 8 * nO < 2 ^ 64 := by omega
  dsimp only [Func.wp, mwCheckCecWfBody]; wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) h64 hm, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) h64 hm, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) h64 hm, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_ofNat_add_lit nPi 1 (by omega),
    bv64_ofNat_add (by omega : nPi + 1 + nG < 2 ^ 64)]
  refine wp_jnz_eq_split (fun hG0 => ?_) (fun hGNe => ?_)
  · have hnG0 : nG = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hG0
    wa_step_straight
    refine wp_jnz_eq_split (fun hO0 => ?_) (fun _ => ?_)
    · have : nO = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hO0; omega
    · refine wp_loop_break_group
        (fun () mEnd => m = mEnd ∧ CecTopoWfRaw cecBs)
        (fun rem (jv, ()) mL =>
          ∃ j : Nat, j < nO ∧ rem = nO - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
          ∀ k < j, (rdU32At cecBs (20 + 8 * nG + 8 * k) >>> 1).toNat < nPi + 1 + nG ∧
                   (rdU32At cecBs (20 + 8 * nG + 8 * k + 4) >>> 1).toNat < nPi + 1 + nG)
        (fun _ () mEnd ⟨hmEnd, hTopo⟩ => by
          rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
          exact hQ 1#64 (Or.inr ⟨rfl, hTopo⟩))
        ?_
        (fun _ L _ hL => by
          t_wp_unfold;
            exact hL nO (0, ()) m ⟨0, by omega, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
      dsimp only [Blocks.get_here]; wa_step_straight
      rw [bv64_8mul_toNat (by omega : j < 2 ^ 64), bv64_lit_add cec 20 (8 * j) (by omega)]
      refine ⟨_, loadVal_u32_At (off := 20 + 8 * j) (by omega) h64 hm, ?_⟩
      have hLvLt := (rdU32At cecBs (20 + 8 * j) >>> 1).toNat_lt
      rw [bv32_ushr1_eq, extuw_toBitVec, bv64_ult_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hLOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hL0 : (rdU32At cecBs (20 + 8 * j) >>> 1).toNat < nPi + 1 + nG := of_decide_eq_true hLOk
      wa_step_straight; rw [bv64_add_lit cec (20 + 8 * j) 4 (by omega)]
      refine ⟨_, loadVal_u32_At (off := 20 + 8 * j + 4) (by omega) h64 hm, ?_⟩
      have hRvLt := (rdU32At cecBs (20 + 8 * j + 4) >>> 1).toNat_lt
      rw [bv32_ushr1_eq, extuw_toBitVec, bv64_ult_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hROk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hR0 : (rdU32At cecBs (20 + 8 * j + 4) >>> 1).toNat < nPi + 1 + nG :=
        of_decide_eq_true hROk
      wa_step_straight
      rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
      · have hj1 : j + 1 < nO := of_decide_eq_true hMore
        exact hL (nO - (j + 1)) _ m (by omega) ⟨j + 1, hj1, rfl, rfl, rfl, fun k hk => by
          by_cases hkj : k < j
          · exact hPrev k hkj
          · have hkj' : k = j := by omega
            subst hkj'; simpa [hnG0] using And.intro hL0 hR0⟩
      · have hjEnd : j + 1 = nO := by have := of_decide_eq_false hDone; omega
        exact hB () m ⟨rfl, fun i hi => by dsimp only [nG] at hnG0; omega, fun k hk => by
          by_cases hkj : k < j
          · exact hPrev k hkj
          · have hkj' : k = j := by omega
            subst hkj'; dsimp only [nG] at hnG0 hL0 hR0 ⊢; rw [hnG0] at hL0 hR0 ⊢
            simpa using And.intro hL0 hR0⟩
  · have hnGPos : 0 < nG := by
      have : nG ≠ 0 := fun h => hGNe (by dsimp only [nG] at h; rw [h]; rfl); omega
    refine wp_loop_break_group
      (fun () mEnd => m = mEnd ∧
        ∀ k < nG, (rdU32At cecBs (20 + 8 * k) >>> 1).toNat < nPi + 1 + k ∧
                  (rdU32At cecBs (20 + 8 * k + 4) >>> 1).toNat < nPi + 1 + k)
      (fun rem (iv, ()) mL =>
        ∃ i : Nat, i < nG ∧ rem = nG - i ∧ iv = BitVec.ofNat 64 i ∧ m = mL ∧
        ∀ k < i, (rdU32At cecBs (20 + 8 * k) >>> 1).toNat < nPi + 1 + k ∧
                 (rdU32At cecBs (20 + 8 * k + 4) >>> 1).toNat < nPi + 1 + k)
      (fun _ () mEnd ⟨hmEnd, hGAll⟩ => ?_)
      ?_
      (fun _ L _ hL => by
        t_wp_unfold; exact hL nG (0, ()) m ⟨0, hnGPos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
    · rcases hmEnd with rfl; dsimp only [Blocks.get_here]; wa_step_straight
      rw [bv64_8mul_toNat (by omega : nG < 2 ^ 64), bv64_lit_add cec 20 (8 * nG) (by omega)]
      refine wp_jnz_eq_split (fun hO0 => ?_) (fun _ => ?_)
      · have : nO = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hO0; omega
      · refine wp_loop_break_group
          (fun () mEnd => m = mEnd ∧ CecTopoWfRaw cecBs)
          (fun rem (jv, ()) mL =>
            ∃ j : Nat, j < nO ∧ rem = nO - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
            ∀ k < j, (rdU32At cecBs (20 + 8 * nG + 8 * k) >>> 1).toNat < nPi + 1 + nG ∧
                     (rdU32At cecBs (20 + 8 * nG + 8 * k + 4) >>> 1).toNat < nPi + 1 + nG)
          (fun _ () mEnd ⟨hmEnd, hTopo⟩ => by
            rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
            exact hQ 1#64 (Or.inr ⟨rfl, hTopo⟩))
          ?_
          (fun _ L _ hL => by
            t_wp_unfold;
              exact hL nO (0, ()) m ⟨0, by omega, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
        rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
        dsimp only [Blocks.get_here]; wa_step_straight
        rw [bv64_8mul_toNat (by omega : j < 2 ^ 64),
          bv64_add_ofNat cec (by omega : 20 + 8 * nG + 8 * j < 2 ^ 64)]
        refine ⟨_, loadVal_u32_At (off := 20 + 8 * nG + 8 * j) (by omega) h64 hm, ?_⟩
        have hLvLt := (rdU32At cecBs (20 + 8 * nG + 8 * j) >>> 1).toNat_lt
        rw [bv32_ushr1_eq, extuw_toBitVec, bv64_ult_ofNat (by omega) (by omega)]
        refine wp_jnz_split (fun hLOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
        have hL0 : (rdU32At cecBs (20 + 8 * nG + 8 * j) >>> 1).toNat < nPi + 1 + nG :=
          of_decide_eq_true hLOk
        wa_step_straight; rw [bv64_add_lit cec (20 + 8 * nG + 8 * j) 4 (by omega)]
        refine ⟨_, loadVal_u32_At (off := 20 + 8 * nG + 8 * j + 4) (by omega) h64 hm, ?_⟩
        have hRvLt := (rdU32At cecBs (20 + 8 * nG + 8 * j + 4) >>> 1).toNat_lt
        rw [bv32_ushr1_eq, extuw_toBitVec, bv64_ult_ofNat (by omega) (by omega)]
        refine wp_jnz_split (fun hROk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
        have hR0 : (rdU32At cecBs (20 + 8 * nG + 8 * j + 4) >>> 1).toNat < nPi + 1 + nG :=
          of_decide_eq_true hROk
        wa_step_straight
        rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
        refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
        · have hj1 : j + 1 < nO := of_decide_eq_true hMore
          exact hL (nO - (j + 1)) _ m (by omega) ⟨j + 1, hj1, rfl, rfl, rfl, fun k hk => by
            by_cases hkj : k < j
            · exact hPrev k hkj
            · have hkj' : k = j := by omega
              subst hkj'; exact ⟨hL0, hR0⟩⟩
        · have hjEnd : j + 1 = nO := by have := of_decide_eq_false hDone; omega
          exact hB () m ⟨rfl, hGAll, fun k hk => by
            by_cases hkj : k < j
            · exact hPrev k hkj
            · have hkj' : k = j := by omega
              subst hkj'; exact ⟨hL0, hR0⟩⟩
    · rintro B L rem ⟨iv, ⟨⟩⟩ mL hB hL ⟨i, hiLt, hrem, rfl, rfl, hPrev⟩
      dsimp only [Blocks.get_here]; wa_step_straight
      rw [bv64_8mul_toNat (by omega : i < 2 ^ 64), bv64_lit_add cec 20 (8 * i) (by omega)]
      refine ⟨_, loadVal_u32_At (off := 20 + 8 * i) (by omega) h64 hm, ?_⟩
      rw [bv64_add_lit cec (20 + 8 * i) 4 (by omega)]
      refine ⟨_, loadVal_u32_At (off := 20 + 8 * i + 4) (by omega) h64 hm, ?_⟩
      have hLvLt := (rdU32At cecBs (20 + 8 * i) >>> 1).toNat_lt
      have hRvLt := (rdU32At cecBs (20 + 8 * i + 4) >>> 1).toNat_lt
      rw [bv32_ushr1_eq, extuw_toBitVec, bv64_ofNat_add (by omega : nPi + 1 + i < 2 ^ 64),
        bv64_ult_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hLOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hL0 : (rdU32At cecBs (20 + 8 * i) >>> 1).toNat < nPi + 1 + i := of_decide_eq_true hLOk
      wa_step_straight; rw [bv32_ushr1_eq, extuw_toBitVec, bv64_ult_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hROk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hR0 : (rdU32At cecBs (20 + 8 * i + 4) >>> 1).toNat < nPi + 1 + i :=
        of_decide_eq_true hROk
      wa_step_straight
      rw [bv64_ofNat_add_lit i 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
      · have hi1 : i + 1 < nG := of_decide_eq_true hMore
        exact hL (nG - (i + 1)) _ m (by omega) ⟨i + 1, hi1, rfl, rfl, rfl, fun k hk => by
          by_cases hki : k < i
          · exact hPrev k hki
          · have hki' : k = i := by omega
            subst hki'; exact ⟨hL0, hR0⟩⟩
      · have hiEnd : i + 1 = nG := by have := of_decide_eq_false hDone; omega
        exact hB () m ⟨rfl, fun k hk => by
          by_cases hki : k < i
          · exact hPrev k hki
          · have hki' : k = i := by omega
            subst hki'; exact ⟨hL0, hR0⟩⟩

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
private theorem w2agOpsSpan_snoc {pkgBs : List UInt8} {k p0 p1 p2 : Nat}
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
  have hP64 : pkgBs.length ≤ 2 ^ 64 := by omega
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  dsimp only [Func.wp, mwCheckFnSpanBody]; wa_step_straight
  rw [bv64_ofNat_add_lit fOff 16 (by omega)]
  refine ⟨_, loadVal_u32_At (off := fOff) (by omega) hP64 hm, ?_⟩
  rw [bv64_add_lit pkg fOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := fOff + 4) (by omega) hP64 hm, ?_⟩
  rw [bv64_add_lit pkg fOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := fOff + 8) (by omega) hP64 hm, ?_⟩
  rw [bv64_add_lit pkg fOff 12 (by omega)]
  refine ⟨_, loadVal_u32_At (off := fOff + 12) (by omega) hP64 hm, ?_⟩
  simp only [extuw_toBitVec]
  let inW := (rdU32At pkgBs fOff).toNat
  let outW := (rdU32At pkgBs (fOff + 4)).toNat
  let outS := (rdU32At pkgBs (fOff + 8)).toNat
  let nSt := (rdU32At pkgBs (fOff + 12)).toNat
  have hinLt : inW < 2 ^ 32 := (rdU32At pkgBs fOff).toNat_lt
  have houtLt : outW < 2 ^ 32 := (rdU32At pkgBs (fOff + 4)).toNat_lt
  have hosLt : outS < 2 ^ 32 := (rdU32At pkgBs (fOff + 8)).toNat_lt
  have hstLt : nSt < 2 ^ 32 := (rdU32At pkgBs (fOff + 12)).toNat_lt
  rw [bv64_ule_lit (by omega) (by decide)]
  refine wp_jnz_split (fun hInOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hInBd : inW ≤ waMaxWidth := of_decide_eq_true hInOk
  wa_step_straight; rw [bv64_ule_lit (by omega) (by decide)]
  refine wp_jnz_split (fun hOutOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hOutBd : outW ≤ waMaxWidth := of_decide_eq_true hOutOk
  wa_step_straight
  rw [bv64_ofNat_add_lit nSt 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
  refine wp_jnz_split (fun hOsOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hOsBd : outS < 1 + nSt := by have := of_decide_eq_true hOsOk; omega
  wa_step_straight
  refine wp_jnz_eq_split (fun hSt0 => ?_) (fun hStNe => ?_)
  · have hnSt0 : nSt = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hSt0
    dsimp only [nSt] at hnSt0
    t_wp_unfold
    by_cases hEq : BitVec.ofNat 64 (fOff + 16) = BitVec.ofNat 64 fEnd
    · have hE : fOff + 16 = fEnd := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hEq
      simp only [hEq, ↓reduceIte]
      exact hQ 1#64 (Or.inr ⟨rfl, hInBd, hOutBd, hOsBd, by rw [hnSt0]; exact hE⟩)
    · simp only [hEq, ↓reduceIte]; exact hRet0
  · have hnStPos : 0 < nSt := by
      have : nSt ≠ 0 := fun h => hStNe (by dsimp only [nSt] at h; rw [h]; rfl); omega
    refine wp_loop_break_group
      (fun (finPosV, ()) mEnd =>
        m = mEnd ∧ ∃ finPos : Nat, finPosV = BitVec.ofNat 64 finPos ∧
          finPos ≤ pkgBs.length ∧ W2agOpsSpan pkgBs nSt (fOff + 16) finPos)
      (fun rem (kV, posV, ()) mL =>
        ∃ k pos : Nat, k < nSt ∧ rem = nSt - k ∧ kV = BitVec.ofNat 64 k ∧
          posV = BitVec.ofNat 64 pos ∧ pos ≤ pkgBs.length ∧ m = mL ∧
          W2agOpsSpan pkgBs k (fOff + 16) pos)
      (fun _ (finPosV, ()) mEnd ⟨hmEnd, finPos, hfv, hFinLe, hSpanAll⟩ => by
        rcases hmEnd with rfl; subst hfv; dsimp only [Blocks.get_here]; t_wp_unfold
        by_cases hEq : BitVec.ofNat 64 finPos = BitVec.ofNat 64 fEnd
        · have hE : finPos = fEnd := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hEq
          subst hE; simp only [↓reduceIte]
          exact hQ 1#64 (Or.inr ⟨rfl, hInBd, hOutBd, hOsBd, hSpanAll⟩)
        · simp only [hEq, ↓reduceIte]; exact hRet0)
      ?_
      (fun _ L _ hL => by
        t_wp_unfold
        exact hL nSt (0, BitVec.ofNat 64 (fOff + 16), ()) m
          ⟨0, fOff + 16, hnStPos, by omega, rfl, rfl, by omega, rfl, rfl⟩)
    rintro B L rem ⟨kV, posV, ⟨⟩⟩ mL hB hL ⟨k, pos, hkLt, hrem, rfl, rfl, hPosLe, rfl, hSpan⟩
    dsimp only [Blocks.get_here]; wa_step_straight
    rw [bv64_ofNat_add_lit pos 12 (by omega), bv64_ule_ofNat (by omega) (by omega)]
    refine wp_jnz_split (fun hP12 => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hPos12 : pos + 12 ≤ pkgBs.length := of_decide_eq_true hP12
    wa_step_straight
    refine ⟨_, loadVal_u32_At (off := pos) (by omega) hP64 hm, ?_⟩
    simp only [extuw_toBitVec]
    let tag := (rdU32At pkgBs pos).toNat
    have htagLt : tag < 2 ^ 32 := (rdU32At pkgBs pos).toNat_lt
    rw [bv64_ule_lit (by omega) (by decide)]
    refine wp_jnz_split (fun hTagOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hTagBd : tag ≤ 20 := of_decide_eq_true hTagOk
    wa_step_straight; rw [bv64_add_lit pkg pos 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := pos + 4) (by omega) hP64 hm, ?_⟩
    simp only [extuw_toBitVec]
    let p0 := (rdU32At pkgBs (pos + 4)).toNat
    have hp0Lt : p0 < 2 ^ 32 := (rdU32At pkgBs (pos + 4)).toNat_lt
    refine wp_jnz_eq_split (fun hT0 => ?_) (fun hTNe => ?_)
    · have hTag0 : tag = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hT0
      wa_step_straight; rw [bv64_ule_lit (by omega) (by decide)]
      refine wp_jnz_split (fun hWOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hP0Bd : p0 ≤ waMaxWidth := of_decide_eq_true hWOk
      wa_step_straight; rw [bv64_add_lit pkg pos 8 (by omega)]
      refine ⟨_, loadVal_u32_At (off := pos + 8) (by omega) hP64 hm, ?_⟩
      simp only [extuw_toBitVec]
      let nL := (rdU32At pkgBs (pos + 8)).toNat
      have hnLLt : nL < 2 ^ 32 := (rdU32At pkgBs (pos + 8)).toNat_lt
      rw [bv64_ofNat_add_lit p0 31 (by omega), bv64_ushr_5 (p0 + 31) (by omega)]
      refine wp_jnz_eq_split (fun hNLEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hNL : nL = (p0 + 31) / 32 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hNLEq
      wa_step_straight
      have hStepEq : 12 + 4 * ((p0 + 31) / 32) = w2agOpBytes tag p0 := by
        rw [hTag0, w2agOpBytes_0]
      have hStepLe64 : pos + w2agOpBytes tag p0 < 2 ^ 64 := by rw [← hStepEq]; omega
      rw [show (BitVec.ofNat 64 ((p0 + 31) / 32) <<< 2) =
            BitVec.ofNat 64 (4 * ((p0 + 31) / 32)) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := (p0 + 31) / 32) (s := 2) (by omega),
        bv64_lit_add_ofNat 12 (4 * ((p0 + 31) / 32)) (by omega), hStepEq,
        bv64_ofNat_add hStepLe64, bv64_ule_ofNat hStepLe64 (by omega)]
      refine wp_jnz_split (fun hSFit => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hStepLe : pos + w2agOpBytes tag p0 ≤ pkgBs.length := of_decide_eq_true hSFit
      have hSpan' := w2agOpsSpan_snoc hSpan hPos12 hTagBd
        (fun _ => ⟨hNL, hP0Bd⟩) hStepLe rfl
      wa_step_straight
      rw [bv64_ofNat_add_lit k 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
      · have hk1 : k + 1 < nSt := of_decide_eq_true hMore
        exact hL (nSt - (k + 1)) _ m (by omega)
          ⟨k + 1, pos + w2agOpBytes tag p0, hk1, rfl, rfl, rfl, hStepLe, rfl, hSpan'⟩
      · have hkEnd : k + 1 = nSt := by have := of_decide_eq_false hDone; omega
        exact hB _ m ⟨rfl, pos + w2agOpBytes tag p0, rfl, hStepLe, hkEnd ▸ hSpan'⟩
    · have hTagPos : 1 ≤ tag := by
        have : tag ≠ 0 := fun h => hTNe (by dsimp only [tag] at h; rw [h]; rfl); omega
      simp only [wp_let_cmp_eq, wp_let_and_eq, wp_let_or_eq,
        Arg.val_var, Arg.val_imm, lift2, liftCmp, cast_eq,
        evalBits_eq_beq, evalBits_ule_eq]
      rw [wp_let_select_var]; dsimp only [Arg.val_var, Arg.val_imm]
      rw [wp_let_select_var]; dsimp only [Arg.val_var, Arg.val_imm]
      wa_step_straight
      have hStep20 := w2agOpBytes_nonzero_le20 (p0 := p0) hTagPos hTagBd
      have hSel :
          (if (BitVec.ofNat 64 (rdU32At pkgBs pos).toNat == 1) = true then (12 : BitVec 64)
           else if ((BitVec.ofNat 64 (rdU32At pkgBs pos).toNat).ule 7 ||
                 BitVec.ule 11 (BitVec.ofNat 64 (rdU32At pkgBs pos).toNat) &&
                   (BitVec.ofNat 64 (rdU32At pkgBs pos).toNat).ule 13 ||
               BitVec.ule 16 (BitVec.ofNat 64 (rdU32At pkgBs pos).toNat) &&
                 (BitVec.ofNat 64 (rdU32At pkgBs pos).toNat).ule 18) = true
             then 16 else 20) = BitVec.ofNat 64 (w2agOpBytes tag p0) :=
        bv64_w2agOpBytes_nonzero hTagPos hTagBd
      rw [hSel, bv64_ofNat_add (by omega : pos + w2agOpBytes tag p0 < 2 ^ 64),
        bv64_ule_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hSFit => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hStepLe : pos + w2agOpBytes tag p0 ≤ pkgBs.length := of_decide_eq_true hSFit
      have hSpan' := w2agOpsSpan_snoc hSpan hPos12 hTagBd
        (fun h0 => by omega) hStepLe rfl
      wa_step_straight
      rw [bv64_ofNat_add_lit k 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
      · have hk1 : k + 1 < nSt := of_decide_eq_true hMore
        exact hL (nSt - (k + 1)) _ m (by omega)
          ⟨k + 1, pos + w2agOpBytes tag p0, hk1, rfl, rfl, rfl, hStepLe, rfl, hSpan'⟩
      · have hkEnd : k + 1 = nSt := by have := of_decide_eq_false hDone; omega
        exact hB _ m ⟨rfl, pos + w2agOpBytes tag p0, rfl, hStepLe, hkEnd ▸ hSpan'⟩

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
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ R)) m := sep_ac hm
  have hLay := mww_layout_bounds hMww
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hFnMetaFit : 40 + 8 * nFns ≤ witBs.length := by omega
  dsimp only [Func.wp, mwCheckPkgTableBody]; wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  refine ⟨_, loadVal_u32_At (off := 40) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  have hoff0Lt : (rdU32At witBs 40).toNat < 2 ^ 32 := (rdU32At witBs 40).toNat_lt
  refine wp_jnz_eq_split (fun hOff0Eq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hOff0 : (rdU32At witBs mwwFnMetaOff).toNat = 12 := by
    have := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hOff0Eq
    simpa only [mwwFnMetaOff] using this
  wa_step_straight
  rw [bv64_sub_lit nFns 1 (by omega) (by omega),
    bv64_8mul_toNat (by omega : nFns - 1 < 2 ^ 64),
    bv64_lit_add wit 40 (8 * (nFns - 1)) (by omega),
    bv64_add_lit wit (40 + 8 * (nFns - 1)) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := 40 + 8 * (nFns - 1) + 4) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  have hendLLt : (rdU32At witBs (40 + 8 * (nFns - 1) + 4)).toNat < 2 ^ 32 :=
    (rdU32At witBs (40 + 8 * (nFns - 1) + 4)).toNat_lt
  refine wp_jnz_eq_split (fun hEndLEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hEndL : (rdU32At witBs (mwwFnMetaOff + 8 * (nFns - 1) + 4)).toNat = pkgBs.length := by
    have := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hEndLEq
    simpa only [mwwFnMetaOff] using this
  have hP32Lt : pkgBs.length < 2 ^ 32 := by rw [← hEndL]; exact hendLLt
  refine wp_loop_break_group
    (fun () mEnd => m = mEnd ∧ PkgTableOkRaw pkgBs witBs)
    (fun rem (fv, ()) mL =>
      ∃ f : Nat, f < nFns ∧ rem = nFns - f ∧ fv = BitVec.ofNat 64 f ∧ m = mL ∧
      ∀ k < f,
        let fOff := (rdU32At witBs (mwwFnMetaOff + 8 * k)).toNat
        let fEnd := (rdU32At witBs (mwwFnMetaOff + 8 * k + 4)).toNat
        fOff + 16 ≤ fEnd ∧ fEnd ≤ pkgBs.length ∧
        (k + 1 < nFns → (rdU32At witBs (mwwFnMetaOff + 8 * (k + 1))).toNat = fEnd) ∧
        (rdU32At pkgBs fOff).toNat ≤ waMaxWidth ∧
        (rdU32At pkgBs (fOff + 4)).toNat ≤ waMaxWidth ∧
        (rdU32At pkgBs (fOff + 8)).toNat < 1 + (rdU32At pkgBs (fOff + 12)).toNat ∧
        W2agOpsSpan pkgBs (rdU32At pkgBs (fOff + 12)).toNat (fOff + 16) fEnd)
    (fun _ () mEnd ⟨hmEnd, hTab⟩ => by
      rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
      exact hQ 1#64 (Or.inr ⟨rfl, hTab⟩))
    ?_
    (fun _ L _ hL => by
      t_wp_unfold; exact hL nFns (0, ()) m ⟨0, hFnsPos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
  rintro B L rem ⟨fv, ⟨⟩⟩ mL hB hL ⟨f, hfLt, hrem, rfl, rfl, hPrev⟩
  dsimp only [Blocks.get_here]; wa_step_straight
  rw [bv64_8mul_toNat (by omega : f < 2 ^ 64), bv64_lit_add wit 40 (8 * f) (by omega)]
  refine ⟨_, loadVal_u32_At (off := 40 + 8 * f) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit wit (40 + 8 * f) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := 40 + 8 * f + 4) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let fOff := (rdU32At witBs (40 + 8 * f)).toNat
  let fEnd := (rdU32At witBs (40 + 8 * f + 4)).toNat
  have hfOffLt : fOff < 2 ^ 32 := (rdU32At witBs (40 + 8 * f)).toNat_lt
  have hfEndLt : fEnd < 2 ^ 32 := (rdU32At witBs (40 + 8 * f + 4)).toNat_lt
  rw [bv64_ofNat_add_lit fOff 16 (by omega), bv64_ule_ofNat (by omega) (by omega)]
  refine wp_jnz_split (fun hLe1 => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hF16 : fOff + 16 ≤ fEnd := of_decide_eq_true hLe1
  wa_step_straight; rw [bv64_ule_ofNat (by omega) (by omega)]
  refine wp_jnz_split (fun hLe2 => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hFEnd : fEnd ≤ pkgBs.length := of_decide_eq_true hLe2
  refine stepCall (fun (rc, ()) m1 => m = m1 ∧
      (rc = 0#64 ∨ (rc = 1#64 ∧
        (rdU32At pkgBs fOff).toNat ≤ waMaxWidth ∧
        (rdU32At pkgBs (fOff + 4)).toNat ≤ waMaxWidth ∧
        (rdU32At pkgBs (fOff + 8)).toNat < 1 + (rdU32At pkgBs (fOff + 12)).toNat ∧
        W2agOpsSpan pkgBs (rdU32At pkgBs (fOff + 12)).toNat (fOff + 16) fEnd)))
    (hSpan (pkg, BitVec.ofNat 64 pkgBs.length, BitVec.ofNat 64 fOff, BitVec.ofNat 64 fEnd, ())
      m _ X ⟨pkgBs, fOff, fEnd, _, hP32Lt, rfl, rfl, rfl, hF16, hFEnd, hmP, fun rc h => ⟨rfl, h⟩⟩)
    fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => ?_
  rcases hm1 with rfl; wa_step_straight
  rcases hrc1 with rfl | ⟨rfl, hInB, hOutB, hOsB, hSpB⟩
  · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
  · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => ?_)
    wa_step_straight
    rw [bv64_ofNat_add_lit f 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
    refine wp_jnz_split (fun hHasN => ?_) (fun hLast => ?_)
    · have hf1Lt : f + 1 < nFns := of_decide_eq_true hHasN
      wa_step_straight; rw [bv64_add_lit wit (40 + 8 * f) 8 (by omega)]
      refine ⟨_, loadVal_u32_At (off := 40 + 8 * f + 8) (by omega) hW64 hmW, ?_⟩
      simp only [extuw_toBitVec]
      have hnxLt : (rdU32At witBs (40 + 8 * f + 8)).toNat < 2 ^ 32 :=
        (rdU32At witBs (40 + 8 * f + 8)).toNat_lt
      refine wp_jnz_eq_split (fun hNxEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hNx : (rdU32At witBs (mwwFnMetaOff + 8 * (f + 1))).toNat = fEnd := by
        have := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hNxEq
        simpa only [mwwFnMetaOff, show 40 + 8 * (f + 1) = 40 + 8 * f + 8 by omega] using this
      exact hL (nFns - (f + 1)) _ m (by omega) ⟨f + 1, hf1Lt, rfl, rfl, rfl, fun k hk => by
        by_cases hkf : k < f
        · exact hPrev k hkf
        · have hkf' : k = f := by omega
          subst hkf'; exact ⟨hF16, hFEnd, fun _ => hNx, hInB, hOutB, hOsB, hSpB⟩⟩
    · have hfEnd : f + 1 = nFns := by have := of_decide_eq_false hLast; omega
      exact hB () m ⟨rfl, hOff0, hEndL, fun k hk => by
        by_cases hkf : k < f
        · exact hPrev k hkf
        · have hkf' : k = f := by omega
          subst hkf'; exact ⟨hF16, hFEnd, fun hlt => by omega, hInB, hOutB, hOsB, hSpB⟩⟩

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

theorem mwCheckWireLo_wp (Γ : Env) :
    ∀ xs m Q X, mwCheckWireSpec xs m Q X → Func.wp Γ mwCheckWireLoBody xs m Q X := by
  rintro ⟨pkg, wit, opOffV, slotBaseV, sV, outPtr, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hMww, hSlLt, hOp12, hOpEnd,
      hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hOutPtrEq, hm, hQ⟩
  subst hOpEq hSbEq hSEq hOutPtrEq
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ R)) m := sep_ac hm
  have hLay := mww_layout_bounds hMww
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl
  let gSlot := slotBase + 1 + s
  let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hMetaEq : 40 + 8 * (nFns + nFr) = metaBase := hLay.2.1.symm
  have hSlEq : metaBase + 12 * nSl = slBase := by
    dsimp only [metaBase, slBase]; rw [hLay.2.1, hLay.2.2.1]
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := by
    dsimp only [slBase]; rw [hLay.2.2.1]; omega
  have hOutFit' : outOff + outW ≤ nSL := hOutFit
  have hGSlotEq : slotBase + (1 + s) = gSlot := by omega
  dsimp only [Func.wp, mwCheckWireLoBody]; wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_ofNat_add (by omega : nFns + nFr < 2 ^ 64),
    bv64_8mul_toNat (by omega : nFns + nFr < 2 ^ 64),
    bv64_lit_add wit 40 (8 * (nFns + nFr)) (by omega), hMetaEq,
    bv64_lit_add_ofNat 1 s (by omega), bv64_ofNat_add (by omega : slotBase + (1 + s) < 2 ^ 64),
    hGSlotEq, bv64_mul_lit gSlot 12 (by omega) (by omega) (by decide),
    show gSlot * 12 = 12 * gSlot by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * gSlot < 2 ^ 64),
    bv64_add_lit wit (metaBase + 12 * gSlot) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot + 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := opOff) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 4) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 8) (by omega) hP64 hmP, ?_⟩
  simp only [extuw_toBitVec]
  let tag := (rdU32At pkgBs opOff).toNat
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat
  let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  have htagLt : tag < 2 ^ 32 := (rdU32At pkgBs opOff).toNat_lt
  have hp0Lt : p0 < 2 ^ 32 := (rdU32At pkgBs (opOff + 4)).toNat_lt
  have hp1Lt : p1 < 2 ^ 32 := (rdU32At pkgBs (opOff + 8)).toNat_lt
  have houtWLt : outW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot + 4)).toNat_lt
  refine wp_jnz_eq_split (fun hT0 => ?_) (fun hTNe0 => ?_)
  · have hTag0 : (rdU32At pkgBs opOff).toNat = 0 :=
    (bv64_ofNat_eq_iff (by omega) (by decide)).mp hT0
    wa_step_straight
    refine wp_jnz_eq_split (fun hWEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hOutWEq : outW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hWEq
    wa_step_straight
    rw [bv64_ofNat_add_lit p0 31 (by omega), bv64_ushr_5 (p0 + 31) (by omega)]
    refine wp_jnz_eq_split (fun hNLEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hP1Eq : p1 = (p0 + 31) / 32 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hNLEq
    have hLimbsEnd : opOff + 12 + 4 * ((p0 + 31) / 32) ≤ pkgBs.length := by
      rw [hTag0, w2agOpBytes_0] at hOpEnd; omega
    wa_step_straight
    refine wp_jnz_eq_split (fun hW0 => ?_) (fun hWNe => ?_)
    · have hp00 : p0 = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hW0
      t_wp_unfold
      refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
      dsimp only [ModOpWitOk]; rw [hTag0]
      exact ⟨hOutFit, hOutBd, hOutWEq, hP1Eq, fun j hj => by omega⟩
    · have hp0Pos : 0 < p0 := by
        have : p0 ≠ 0 := fun h => hWNe (by dsimp only [p0] at h; rw [h]; rfl); omega
      wa_step_straight; rw [bv64_add_lit pkg opOff 12 (by omega)]
      refine wp_loop_break_group
        (fun () mEnd => m = mEnd ∧ ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)
        (fun rem (jv, ()) mL =>
          ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
          ∀ k < j, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k =
            if (((rdU32At pkgBs (opOff + 12 + 4 * (k / 32)) >>> UInt32.ofNat (k % 32)) &&& 1) != 0)
            then 1 else 0)
        (fun _ () mEnd ⟨hmEnd, hPost⟩ => by
          rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
          exact hQ 1#64 (Or.inr ⟨rfl, hPost⟩))
        ?_
        (fun _ L _ hL => by
          t_wp_unfold;
            exact hL p0 (0, ()) m ⟨0, hp0Pos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
      dsimp only [Blocks.get_here]; wa_step_straight
      rw [bv64_ushr_5 j (by omega),
        show (BitVec.ofNat 64 (j / 32) <<< 2) = BitVec.ofNat 64 (4 * (j / 32)) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := j / 32) (s := 2) (by omega),
        bv64_add_ofNat pkg (by omega : opOff + 12 + 4 * (j / 32) < 2 ^ 64)]
      have hjDivLt : j / 32 < (p0 + 31) / 32 := by omega
      refine ⟨_, loadVal_u32_At (off := opOff + 12 + 4 * (j / 32)) (by omega) hP64 hmP, ?_⟩
      rw [bv64_and_31 j (by omega), bv32_trunc_and31 j,
        bv32_ushr_and1_eq_ite _ (j % 32) (Nat.mod_lt j (by decide)),
        show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega)]
      have hOutOffEq : mwwSlotLitsOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat
            (rdU32At witBs 12).toNat + 4 * mwwSlotLitOff witBs (rdU32At witBs 4).toNat
            (rdU32At witBs 8).toNat (slotBase + 1 + s) = slBase + 4 * outOff := rfl
      rw [hOutOffEq, bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j) (by omega) hW64 hmW, ?_⟩
      refine wp_jnz_split (fun hEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hBitEq : mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j =
          if (((rdU32At pkgBs (opOff + 12 + 4 * (j / 32)) >>> UInt32.ofNat (j % 32)) &&& 1) != 0)
          then 1 else 0 := by
        have hb := UInt32.toBitVec_inj.mp (beq_iff_eq.mp hEq)
        rw [hGSlotEq]
        change rdU32At witBs (slBase + 4 * (outOff + j)) = _
        rw [show slBase + 4 * (outOff + j) = slBase + 4 * outOff + 4 * j by omega]
        exact hb
      wa_step_straight
      rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
      · have hj1 : j + 1 < p0 := of_decide_eq_true hMore
        exact hL (p0 - (j + 1)) _ m (by omega) ⟨j + 1, hj1, rfl, rfl, rfl, fun k hk => by
          by_cases hkj : k < j
          · exact hPrev k hkj
          · have hkj' : k = j := by omega
            subst hkj'; exact hBitEq⟩
      · have hjEnd : j + 1 = p0 := by have := of_decide_eq_false hDone; omega
        refine hB () m ⟨rfl, fun g _ _ _ => ?_⟩
        dsimp only [ModOpWitOk]; rw [hTag0]
        exact ⟨hOutFit, hOutBd, hOutWEq, hP1Eq, fun k hk => by
          by_cases hkj : k < j
          · exact hPrev k hkj
          · have hkj' : k = j := by omega
            subst hkj'; exact hBitEq⟩
  · wa_step_straight
    refine wp_jnz_eq_split (fun hT1 => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hTag1 : (rdU32At pkgBs opOff).toNat = 1 :=
      (bv64_ofNat_eq_iff (by omega) (by decide)).mp hT1
    wa_step_straight
    refine wp_jnz_eq_split (fun hWEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hOutWEq : outW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hWEq
    wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
    refine wp_jnz_split (fun hALt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have haLt : p1 < 1 + s := of_decide_eq_true hALt
    wa_step_straight
    rw [bv64_ofNat_add (by omega : slotBase + p1 < 2 ^ 64),
      bv64_mul_lit (slotBase + p1) 12 (by omega) (by omega) (by decide),
      show (slotBase + p1) * 12 = 12 * (slotBase + p1) by omega,
      bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p1) < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p1)) (by omega) hW64 hmW, ?_⟩
    rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p1)) 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p1) + 4) (by omega) hW64 hmW, ?_⟩
    simp only [extuw_toBitVec]
    let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
    let aW := mwwSlotWidth witBs nFns nFr (slotBase + p1)
    have haFit : aOff + aW ≤ nSL := hPrior p1 haLt
    have haWLt : aW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p1) + 4)).toNat_lt
    refine wp_jnz_eq_split (fun hAWEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have haW : aW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hAWEq
    wa_step_straight
    refine wp_jnz_eq_split (fun hW0 => ?_) (fun hWNe => ?_)
    · have hp00 : p0 = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hW0
      t_wp_unfold
      refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
      dsimp only [ModOpWitOk]; rw [hTag1]
      exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, fun j hj => by omega⟩
    · have hp0Pos : 0 < p0 := by
        have : p0 ≠ 0 := fun h => hWNe (by dsimp only [p0] at h; rw [h]; rfl); omega
      wa_step_straight
      have haOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p1))).toNat = aOff := rfl
      rw [bv64_mul_lit nSl 12 (by omega) (by omega) (by decide), show nSl * 12 = 12 * nSl by omega,
        bv64_add_ofNat wit (by omega : metaBase + 12 * nSl < 2 ^ 64), hSlEq, haOffEq,
        show (BitVec.ofNat 64 aOff <<< 2) = BitVec.ofNat 64 (4 * aOff) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := aOff) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : slBase + 4 * aOff < 2 ^ 64)]
      refine wp_loop_break_group
        (fun () mEnd => m = mEnd ∧ ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)
        (fun rem (jv, ()) mL =>
          ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
          ∀ k < j, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k =
            mwwSlotLit witBs nFns nFr nSl (slotBase + p1) k ^^^ 1)
        (fun _ () mEnd ⟨hmEnd, hPost⟩ => by
          rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
          exact hQ 1#64 (Or.inr ⟨rfl, hPost⟩))
        ?_
        (fun _ L _ hL => by
          t_wp_unfold;
            exact hL p0 (0, ()) m ⟨0, hp0Pos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
      dsimp only [Blocks.get_here]; wa_step_straight
      rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * aOff + 4 * j) (by omega) hW64 hmW, ?_⟩
      have hOutOffEq : mwwSlotLitsOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat
            (rdU32At witBs 12).toNat + 4 * mwwSlotLitOff witBs (rdU32At witBs 4).toNat
            (rdU32At witBs 8).toNat (slotBase + 1 + s) = slBase + 4 * outOff := rfl
      rw [hOutOffEq, bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j) (by omega) hW64 hmW, ?_⟩
      refine wp_jnz_split (fun hEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hBitEq : mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j =
          mwwSlotLit witBs nFns nFr nSl (slotBase + p1) j ^^^ 1 := by
        have hb : (rdU32At witBs (slBase + 4 * outOff + 4 * j)).toBitVec =
            (rdU32At witBs (slBase + 4 * aOff + 4 * j) ^^^ 1).toBitVec := by
          rw [UInt32.toBitVec_xor]; exact beq_iff_eq.mp hEq
        have h := UInt32.toBitVec_inj.mp hb
        rw [hGSlotEq]
        change rdU32At witBs (slBase + 4 * (outOff + j)) =
          rdU32At witBs (slBase + 4 * (aOff + j)) ^^^ 1
        rw [show slBase + 4 * (outOff + j) = slBase + 4 * outOff + 4 * j by omega,
          show slBase + 4 * (aOff + j) = slBase + 4 * aOff + 4 * j by omega]
        exact h
      wa_step_straight
      rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
      · have hj1 : j + 1 < p0 := of_decide_eq_true hMore
        exact hL (p0 - (j + 1)) _ m (by omega) ⟨j + 1, hj1, rfl, rfl, rfl, fun k hk => by
          by_cases hkj : k < j
          · exact hPrev k hkj
          · have hkj' : k = j := by omega
            subst hkj'; exact hBitEq⟩
      · have hjEnd : j + 1 = p0 := by have := of_decide_eq_false hDone; omega
        refine hB () m ⟨rfl, fun g _ _ _ => ?_⟩
        dsimp only [ModOpWitOk]; rw [hTag1]
        exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, fun k hk => by
          by_cases hkj : k < j
          · exact hPrev k hkj
          · have hkj' : k = j := by omega
            subst hkj'; exact hBitEq⟩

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

private theorem mwCheckWireHi_wp_14_15 (Γ : Env) :
    ∀ xs m Q X, mwCheckWireHiSpecRange 14 15 xs m Q X →
      Func.wp Γ mwCheckWireHiBody xs m Q X := by
  rintro ⟨pkg, wit, opOffV, slotBaseV, sV, outPtr, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hMww, hSlLt, hTagLo, hTagHi, hOpEnd,
      hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hOutPtrEq, hm, hQ⟩
  subst hOpEq hSbEq hSEq hOutPtrEq
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ R)) m := sep_ac hm
  have hLay := mww_layout_bounds hMww
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl
  let gSlot := slotBase + 1 + s
  let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hMetaEq : 40 + 8 * (nFns + nFr) = metaBase := hLay.2.1.symm
  have hSlEq : metaBase + 12 * nSl = slBase := by
    dsimp only [metaBase, slBase]; rw [hLay.2.1, hLay.2.2.1]
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := by
    dsimp only [slBase]; rw [hLay.2.2.1]; omega
  have hOutFit' : outOff + outW ≤ nSL := hOutFit
  have hGSlotEq : slotBase + (1 + s) = gSlot := by omega
  have hOp16 : opOff + 16 ≤ pkgBs.length := by
    have := w2agOpBytes_ge16 (tag := (rdU32At pkgBs opOff).toNat)
      (p0 := (rdU32At pkgBs (opOff + 4)).toNat) (by omega) (by omega)
    omega
  have hOutOffEq : mwwSlotLitsOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat
        (rdU32At witBs 12).toNat + 4 * mwwSlotLitOff witBs (rdU32At witBs 4).toNat
        (rdU32At witBs 8).toNat (slotBase + 1 + s) = slBase + 4 * outOff := rfl
  dsimp only [Func.wp, mwCheckWireHiBody]; wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_ofNat_add (by omega : nFns + nFr < 2 ^ 64),
    bv64_8mul_toNat (by omega : nFns + nFr < 2 ^ 64),
    bv64_lit_add wit 40 (8 * (nFns + nFr)) (by omega), hMetaEq,
    bv64_lit_add_ofNat 1 s (by omega), bv64_ofNat_add (by omega : slotBase + (1 + s) < 2 ^ 64),
    hGSlotEq, bv64_mul_lit gSlot 12 (by omega) (by omega) (by decide),
    show gSlot * 12 = 12 * gSlot by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * gSlot < 2 ^ 64),
    bv64_add_lit wit (metaBase + 12 * gSlot) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot + 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := opOff) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 4) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 8) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 12 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 12) (by omega) hP64 hmP, ?_⟩
  simp only [extuw_toBitVec]
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat
  let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat
  have hp0Lt : p0 < 2 ^ 32 := (rdU32At pkgBs (opOff + 4)).toNat_lt
  have hp1Lt : p1 < 2 ^ 32 := (rdU32At pkgBs (opOff + 8)).toNat_lt
  have hp2Lt : p2 < 2 ^ 32 := (rdU32At pkgBs (opOff + 12)).toNat_lt
  have houtWLt : outW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot + 4)).toNat_lt
  refine wp_jnz_eq_split (fun hT14 => ?_) (fun hNe14 => ?_)
  · -- Case 14: extract(aw=p0, lo=p1, len=p2, a=p3)
    have hTag14 : (rdU32At pkgBs opOff).toNat = 14 :=
      (bv64_ofNat_eq_iff (by omega) (by decide)).mp hT14
    have hOp20 : opOff + 20 ≤ pkgBs.length := by
      rw [hTag14, show w2agOpBytes 14 _ = 20 from rfl] at hOpEnd; omega
    wa_step_straight; rw [bv64_add_lit pkg opOff 16 (by omega)]
    refine ⟨_, loadVal_u32_At (off := opOff + 16) (by omega) hP64 hmP, ?_⟩
    simp only [extuw_toBitVec]
    let p3 := (rdU32At pkgBs (opOff + 16)).toNat
    have hp3Lt : p3 < 2 ^ 32 := (rdU32At pkgBs (opOff + 16)).toNat_lt
    refine wp_jnz_eq_split (fun hWEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have hOutWEq : outW = p2 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hWEq
    wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
    refine wp_jnz_split (fun hALt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have haLt : p3 < 1 + s := of_decide_eq_true hALt
    wa_step_straight
    rw [bv64_ofNat_add (by omega : slotBase + p3 < 2 ^ 64),
      bv64_mul_lit (slotBase + p3) 12 (by omega) (by omega) (by decide),
      show (slotBase + p3) * 12 = 12 * (slotBase + p3) by omega,
      bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p3) < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p3)) (by omega) hW64 hmW, ?_⟩
    rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p3)) 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p3) + 4) (by omega) hW64 hmW, ?_⟩
    simp only [extuw_toBitVec]
    let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p3)
    let aW := mwwSlotWidth witBs nFns nFr (slotBase + p3)
    have haFit : aOff + aW ≤ nSL := hPrior p3 haLt
    have haWLt : aW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p3) + 4)).toNat_lt
    refine wp_jnz_eq_split (fun hAWEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
    have haW : aW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hAWEq
    wa_step_straight
    refine wp_jnz_eq_split (fun hW0 => ?_) (fun hWNe => ?_)
    · have hp20 : p2 = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hW0
      t_wp_unfold; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
      dsimp only [ModOpWitOk]; rw [hTag14]
      exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, fun j hj => by omega⟩
    · have hp2Pos : 0 < p2 := by
        have : p2 ≠ 0 := fun h => hWNe (by dsimp only [p2] at h; rw [h]; rfl); omega
      wa_step_straight
      have haOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p3))).toNat = aOff := rfl
      rw [bv64_mul_lit nSl 12 (by omega) (by omega) (by decide), show nSl * 12 = 12 * nSl by omega,
        bv64_add_ofNat wit (by omega : metaBase + 12 * nSl < 2 ^ 64), hSlEq, haOffEq,
        show (BitVec.ofNat 64 aOff <<< 2) = BitVec.ofNat 64 (4 * aOff) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := aOff) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : slBase + 4 * aOff < 2 ^ 64)]
      refine wp_loop_break_group
        (fun () mEnd => m = mEnd ∧ ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)
        (fun rem (jv, ()) mL =>
          ∃ j : Nat, j < p2 ∧ rem = p2 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
          ∀ k < j, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k =
            if p1 + k < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p3) (p1 + k) else 0)
        (fun _ () mEnd ⟨hmEnd, hPost⟩ => by
          rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
          exact hQ 1#64 (Or.inr ⟨rfl, hPost⟩))
        ?_
        (fun _ L _ hL => by
          t_wp_unfold;
            exact hL p2 (0, ()) m ⟨0, hp2Pos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
      dsimp only [Blocks.get_here]; wa_step_straight
      rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
        hOutOffEq, bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j) (by omega) hW64 hmW, ?_⟩
      rw [bv64_ofNat_add (by omega : p1 + j < 2 ^ 64), bv64_ult_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hInA => ?_) (fun hOutA => ?_)
      · have hIdxLt : p1 + j < p0 := of_decide_eq_true hInA
        wa_step_straight
        rw [show (BitVec.ofNat 64 (p1 + j) <<< 2) = BitVec.ofNat 64 (4 * (p1 + j)) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := p1 + j) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * (p1 + j) < 2 ^ 64)]
        refine ⟨_, loadVal_u32_At (off := slBase + 4 * aOff + 4 * (p1 + j)) (by omega) hW64 hmW, ?_⟩
        refine wp_jnz_split (fun hEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
        have hBitEq : mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j =
            if p1 + j < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p3) (p1 + j) else 0 := by
          simp only [hIdxLt, ↓reduceIte]
          have h := UInt32.toBitVec_inj.mp (beq_iff_eq.mp hEq)
          rw [hGSlotEq]
          change rdU32At witBs (slBase + 4 * (outOff + j)) =
            rdU32At witBs (slBase + 4 * (aOff + (p1 + j)))
          rw [show slBase + 4 * (outOff + j) = slBase + 4 * outOff + 4 * j by omega,
            show slBase + 4 * (aOff + (p1 + j)) = slBase + 4 * aOff + 4 * (p1 + j) by omega]
          exact h
        wa_step_straight
        rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
        refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
        · exact hL (p2 - (j + 1)) _ m (by omega)
            ⟨j + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun k hk => by
              by_cases hkj : k < j
              · exact hPrev k hkj
              · have hkj' : k = j := by omega
                subst hkj'; exact hBitEq⟩
        · have hjEnd : j + 1 = p2 := by have := of_decide_eq_false hDone; omega
          refine hB () m ⟨rfl, fun g _ _ _ => ?_⟩
          dsimp only [ModOpWitOk]; rw [hTag14]
          exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, fun k hk => by
            by_cases hkj : k < j
            · exact hPrev k hkj
            · have hkj' : k = j := by omega
              subst hkj'; exact hBitEq⟩
      · have hIdxGe : ¬ p1 + j < p0 := of_decide_eq_false hOutA
        wa_step_straight
        refine wp_jnz_split (fun hEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
        have hBitEq : mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j =
            if p1 + j < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p3) (p1 + j) else 0 := by
          simp only [hIdxGe, ↓reduceIte]
          have h := UInt32.toBitVec_inj.mp (beq_iff_eq.mp hEq)
          rw [hGSlotEq]
          change rdU32At witBs (slBase + 4 * (outOff + j)) = 0
          rw [show slBase + 4 * (outOff + j) = slBase + 4 * outOff + 4 * j by omega]
          exact h
        wa_step_straight
        rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
        refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
        · exact hL (p2 - (j + 1)) _ m (by omega)
            ⟨j + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun k hk => by
              by_cases hkj : k < j
              · exact hPrev k hkj
              · have hkj' : k = j := by omega
                subst hkj'; exact hBitEq⟩
        · have hjEnd : j + 1 = p2 := by have := of_decide_eq_false hDone; omega
          refine hB () m ⟨rfl, fun g _ _ _ => ?_⟩
          dsimp only [ModOpWitOk]; rw [hTag14]
          exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, fun k hk => by
            by_cases hkj : k < j
            · exact hPrev k hkj
            · have hkj' : k = j := by omega
              subst hkj'; exact hBitEq⟩
  · wa_step_straight
    refine wp_jnz_eq_split (fun hT15 => ?_) (fun hNe15 => ?_)
    · -- Case 15: concat(w1=p0, w2=p1, hi=p2, lo=p3)
      have hTag15 : (rdU32At pkgBs opOff).toNat = 15 :=
        (bv64_ofNat_eq_iff (by omega) (by decide)).mp hT15
      have hOp20 : opOff + 20 ≤ pkgBs.length := by
        rw [hTag15, show w2agOpBytes 15 _ = 20 from rfl] at hOpEnd; omega
      wa_step_straight; rw [bv64_add_lit pkg opOff 16 (by omega)]
      refine ⟨_, loadVal_u32_At (off := opOff + 16) (by omega) hP64 hmP, ?_⟩
      simp only [extuw_toBitVec]
      let p3 := (rdU32At pkgBs (opOff + 16)).toNat
      have hp3Lt : p3 < 2 ^ 32 := (rdU32At pkgBs (opOff + 16)).toNat_lt
      rw [bv64_ofNat_add (by omega : p0 + p1 < 2 ^ 64)]
      refine wp_jnz_eq_split (fun hWEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hOutWEq : outW = p0 + p1 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hWEq
      wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hHiLt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hhiLt : p2 < 1 + s := of_decide_eq_true hHiLt
      wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
      refine wp_jnz_split (fun hLoLt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hloLt : p3 < 1 + s := of_decide_eq_true hLoLt
      wa_step_straight
      rw [bv64_ofNat_add (by omega : slotBase + p2 < 2 ^ 64),
        bv64_mul_lit (slotBase + p2) 12 (by omega) (by omega) (by decide),
        show (slotBase + p2) * 12 = 12 * (slotBase + p2) by omega,
        bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p2) < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p2)) (by omega) hW64 hmW, ?_⟩
      rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p2)) 4 (by omega)]
      refine ⟨_, loadVal_u32_At (off :=
        metaBase + 12 * (slotBase + p2) + 4) (by omega) hW64 hmW, ?_⟩
      rw [bv64_ofNat_add (by omega : slotBase + p3 < 2 ^ 64),
        bv64_mul_lit (slotBase + p3) 12 (by omega) (by omega) (by decide),
        show (slotBase + p3) * 12 = 12 * (slotBase + p3) by omega,
        bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p3) < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p3)) (by omega) hW64 hmW, ?_⟩
      rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p3)) 4 (by omega)]
      refine ⟨_, loadVal_u32_At (off :=
        metaBase + 12 * (slotBase + p3) + 4) (by omega) hW64 hmW, ?_⟩
      simp only [extuw_toBitVec]
      let hiOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
      let hiW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
      let loOff := mwwSlotLitOff witBs nFns nFr (slotBase + p3)
      let loW := mwwSlotWidth witBs nFns nFr (slotBase + p3)
      have hhiFit : hiOff + hiW ≤ nSL := hPrior p2 hhiLt
      have hloFit : loOff + loW ≤ nSL := hPrior p3 hloLt
      have hhiWLt : hiW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p2) + 4)).toNat_lt
      have hloWLt : loW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p3) + 4)).toNat_lt
      refine wp_jnz_eq_split (fun hHiW => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hhiW : hiW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hHiW
      wa_step_straight
      refine wp_jnz_eq_split (fun hLoW => ?_) (fun _ => by t_wp_unfold; exact hRet0)
      have hloW : loW = p1 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hLoW
      wa_step_straight
      refine wp_jnz_eq_split (fun hW0 => ?_) (fun hWNe => ?_)
      · have hSum0 : p0 + p1 = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hW0
        t_wp_unfold; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
        dsimp only [ModOpWitOk]; rw [hTag15]
        exact ⟨hOutFit, hOutBd, hOutWEq, hhiLt, hloLt, hhiW, hloW, fun j hj => by omega⟩
      · have hSumPos : 0 < p0 + p1 := by
          have : p0 + p1 ≠ 0 := fun h => hWNe (by rw [h]; rfl); omega
        wa_step_straight
        have hhiOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p2))).toNat = hiOff := rfl
        have hloOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p3))).toNat = loOff := rfl
        rw [bv64_mul_lit nSl 12 (by omega) (by omega) (by decide),
          show nSl * 12 = 12 * nSl by omega,
          bv64_add_ofNat wit (by omega : metaBase + 12 * nSl < 2 ^ 64), hSlEq, hhiOffEq, hloOffEq,
          show (BitVec.ofNat 64 hiOff <<< 2) = BitVec.ofNat 64 (4 * hiOff) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := hiOff) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * hiOff < 2 ^ 64),
          show (BitVec.ofNat 64 loOff <<< 2) = BitVec.ofNat 64 (4 * loOff) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := loOff) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * loOff < 2 ^ 64)]
        refine wp_loop_break_group
          (fun () mEnd => m = mEnd ∧ ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)
          (fun rem (jv, ()) mL =>
            ∃ j : Nat, j < p0 + p1 ∧ rem = p0 + p1 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
            ∀ k < j, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k =
              if k < p1 then mwwSlotLit witBs nFns nFr nSl (slotBase + p3) k
              else mwwSlotLit witBs nFns nFr nSl (slotBase + p2) (k - p1))
          (fun _ () mEnd ⟨hmEnd, hPost⟩ => by
            rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
            exact hQ 1#64 (Or.inr ⟨rfl, hPost⟩))
          ?_
          (fun _ L _ hL => by
            t_wp_unfold
            exact hL (p0 + p1) (0, ()) m ⟨0, hSumPos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
        rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
        dsimp only [Blocks.get_here]; wa_step_straight
        rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
          hOutOffEq, bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
        refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j) (by omega) hW64 hmW, ?_⟩
        rw [bv64_ult_ofNat (by omega) (by omega)]
        refine wp_jnz_split (fun hInLo => ?_) (fun hInHi => ?_)
        · have hjLo : j < p1 := of_decide_eq_true hInLo
          wa_step_straight
          rw [bv64_add_ofNat wit (by omega : slBase + 4 * loOff + 4 * j < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := slBase + 4 * loOff + 4 * j) (by omega) hW64 hmW, ?_⟩
          refine wp_jnz_split (fun hEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
          have hBitEq : mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j =
              if j < p1 then mwwSlotLit witBs nFns nFr nSl (slotBase + p3) j
              else mwwSlotLit witBs nFns nFr nSl (slotBase + p2) (j - p1) := by
            simp only [hjLo, ↓reduceIte]
            have h := UInt32.toBitVec_inj.mp (beq_iff_eq.mp hEq)
            rw [hGSlotEq]
            change rdU32At witBs (slBase + 4 * (outOff + j)) =
              rdU32At witBs (slBase + 4 * (loOff + j))
            rw [show slBase + 4 * (outOff + j) = slBase + 4 * outOff + 4 * j by omega,
              show slBase + 4 * (loOff + j) = slBase + 4 * loOff + 4 * j by omega]
            exact h
          wa_step_straight
          rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
          refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
          · exact hL (p0 + p1 - (j + 1)) _ m (by omega)
              ⟨j + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun k hk => by
                by_cases hkj : k < j
                · exact hPrev k hkj
                · have hkj' : k = j := by omega
                  subst hkj'; exact hBitEq⟩
          · have hjEnd : j + 1 = p0 + p1 := by have := of_decide_eq_false hDone; omega
            refine hB () m ⟨rfl, fun g _ _ _ => ?_⟩
            dsimp only [ModOpWitOk]; rw [hTag15]
            exact ⟨hOutFit, hOutBd, hOutWEq, hhiLt, hloLt, hhiW, hloW, fun k hk => by
              by_cases hkj : k < j
              · exact hPrev k hkj
              · have hkj' : k = j := by omega
                subst hkj'; exact hBitEq⟩
        · have hjGe : ¬ j < p1 := of_decide_eq_false hInHi
          wa_step_straight
          rw [bv64_sub_ofNat (by omega : p1 ≤ j) (by omega),
            show (BitVec.ofNat 64 (j - p1) <<< 2) = BitVec.ofNat 64 (4 * (j - p1)) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := j - p1) (s := 2) (by omega),
            bv64_add_ofNat wit (by omega : slBase + 4 * hiOff + 4 * (j - p1) < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off :=
            slBase + 4 * hiOff + 4 * (j - p1)) (by omega) hW64 hmW, ?_⟩
          refine wp_jnz_split (fun hEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
          have hBitEq : mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j =
              if j < p1 then mwwSlotLit witBs nFns nFr nSl (slotBase + p3) j
              else mwwSlotLit witBs nFns nFr nSl (slotBase + p2) (j - p1) := by
            simp only [hjGe, ↓reduceIte]
            have h := UInt32.toBitVec_inj.mp (beq_iff_eq.mp hEq)
            rw [hGSlotEq]
            change rdU32At witBs (slBase + 4 * (outOff + j)) =
              rdU32At witBs (slBase + 4 * (hiOff + (j - p1)))
            rw [show slBase + 4 * (outOff + j) = slBase + 4 * outOff + 4 * j by omega,
              show slBase + 4 * (hiOff + (j - p1)) = slBase + 4 * hiOff + 4 * (j - p1) by omega]
            exact h
          wa_step_straight
          rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
          refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
          · exact hL (p0 + p1 - (j + 1)) _ m (by omega)
              ⟨j + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun k hk => by
                by_cases hkj : k < j
                · exact hPrev k hkj
                · have hkj' : k = j := by omega
                  subst hkj'; exact hBitEq⟩
          · have hjEnd : j + 1 = p0 + p1 := by have := of_decide_eq_false hDone; omega
            refine hB () m ⟨rfl, fun g _ _ _ => ?_⟩
            dsimp only [ModOpWitOk]; rw [hTag15]
            exact ⟨hOutFit, hOutBd, hOutWEq, hhiLt, hloLt, hhiW, hloW, fun k hk => by
              by_cases hkj : k < j
              · exact hPrev k hkj
              · have hkj' : k = j := by omega
                subst hkj'; exact hBitEq⟩
    · exfalso
      have h14 : (rdU32At pkgBs opOff).toNat ≠ 14 := fun h => hNe14 (by rw [h]; rfl)
      have h15 : (rdU32At pkgBs opOff).toNat ≠ 15 := fun h => hNe15 (by rw [h]; rfl)
      omega

private theorem mwCheckWireHi_wp_16_17 (Γ : Env) :
    ∀ xs m Q X, mwCheckWireHiSpecRange 16 17 xs m Q X →
      Func.wp Γ mwCheckWireHiBody xs m Q X := by
  rintro ⟨pkg, wit, opOffV, slotBaseV, sV, outPtr, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hMww, hSlLt, hTagLo, hTagHi, hOpEnd,
      hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hOutPtrEq, hm, hQ⟩
  subst hOpEq hSbEq hSEq hOutPtrEq
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ R)) m := sep_ac hm
  have hLay := mww_layout_bounds hMww
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl
  let gSlot := slotBase + 1 + s
  let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hMetaEq : 40 + 8 * (nFns + nFr) = metaBase := hLay.2.1.symm
  have hSlEq : metaBase + 12 * nSl = slBase := by
    dsimp only [metaBase, slBase]; rw [hLay.2.1, hLay.2.2.1]
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := by
    dsimp only [slBase]; rw [hLay.2.2.1]; omega
  have hOutFit' : outOff + outW ≤ nSL := hOutFit
  have hGSlotEq : slotBase + (1 + s) = gSlot := by omega
  have hOp16 : opOff + 16 ≤ pkgBs.length := by
    have := w2agOpBytes_ge16 (tag := (rdU32At pkgBs opOff).toNat)
      (p0 := (rdU32At pkgBs (opOff + 4)).toNat) (by omega) (by omega)
    omega
  have hOutOffEq : mwwSlotLitsOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat
        (rdU32At witBs 12).toNat + 4 * mwwSlotLitOff witBs (rdU32At witBs 4).toNat
        (rdU32At witBs 8).toNat (slotBase + 1 + s) = slBase + 4 * outOff := rfl
  dsimp only [Func.wp, mwCheckWireHiBody]; wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_ofNat_add (by omega : nFns + nFr < 2 ^ 64),
    bv64_8mul_toNat (by omega : nFns + nFr < 2 ^ 64),
    bv64_lit_add wit 40 (8 * (nFns + nFr)) (by omega), hMetaEq,
    bv64_lit_add_ofNat 1 s (by omega), bv64_ofNat_add (by omega : slotBase + (1 + s) < 2 ^ 64),
    hGSlotEq, bv64_mul_lit gSlot 12 (by omega) (by omega) (by decide),
    show gSlot * 12 = 12 * gSlot by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * gSlot < 2 ^ 64),
    bv64_add_lit wit (metaBase + 12 * gSlot) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot + 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := opOff) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 4) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 8) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 12 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 12) (by omega) hP64 hmP, ?_⟩
  simp only [extuw_toBitVec]
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat
  let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat
  have hp0Lt : p0 < 2 ^ 32 := (rdU32At pkgBs (opOff + 4)).toNat_lt
  have hp1Lt : p1 < 2 ^ 32 := (rdU32At pkgBs (opOff + 8)).toNat_lt
  have hp2Lt : p2 < 2 ^ 32 := (rdU32At pkgBs (opOff + 12)).toNat_lt
  have houtWLt : outW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot + 4)).toNat_lt
  refine wp_jnz_eq_split (fun hT14 => ?_) (fun _ => ?_)
  · exfalso; have := (bv64_ofNat_eq_iff (y := 14) (by omega) (by decide)).mp hT14; omega
  · wa_step_straight
    refine wp_jnz_eq_split (fun hT15 => ?_) (fun _ => ?_)
    · exfalso; have := (bv64_ofNat_eq_iff (y := 15) (by omega) (by decide)).mp hT15; omega
    · wa_step_straight
      refine wp_jnz_eq_split (fun hT16 => ?_) (fun hNe16 => ?_)
      · -- Case 16: zext(aw=p0, w'=p1, a=p2)
        have hTag16 : (rdU32At pkgBs opOff).toNat = 16 :=
          (bv64_ofNat_eq_iff (by omega) (by decide)).mp hT16
        wa_step_straight
        refine wp_jnz_eq_split (fun hWEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
        have hOutWEq : outW = p1 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hWEq
        wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
        refine wp_jnz_split (fun hALt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
        have haLt : p2 < 1 + s := of_decide_eq_true hALt
        wa_step_straight
        rw [bv64_ofNat_add (by omega : slotBase + p2 < 2 ^ 64),
          bv64_mul_lit (slotBase + p2) 12 (by omega) (by omega) (by decide),
          show (slotBase + p2) * 12 = 12 * (slotBase + p2) by omega,
          bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p2) < 2 ^ 64)]
        refine ⟨_, loadVal_u32_At (off := metaBase + 12 * (slotBase + p2)) (by omega) hW64 hmW, ?_⟩
        rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p2)) 4 (by omega)]
        refine ⟨_, loadVal_u32_At (off :=
          metaBase + 12 * (slotBase + p2) + 4) (by omega) hW64 hmW, ?_⟩
        simp only [extuw_toBitVec]
        let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
        let aW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
        have haFit : aOff + aW ≤ nSL := hPrior p2 haLt
        have haWLt : aW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p2) + 4)).toNat_lt
        refine wp_jnz_eq_split (fun hAWEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
        have haW : aW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hAWEq
        wa_step_straight
        refine wp_jnz_eq_split (fun hW0 => ?_) (fun hWNe => ?_)
        · have hp10 : p1 = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hW0
          t_wp_unfold; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
          dsimp only [ModOpWitOk]; rw [hTag16]
          exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, fun j hj => by omega⟩
        · have hp1Pos : 0 < p1 := by
            have : p1 ≠ 0 := fun h => hWNe (by dsimp only [p1] at h; rw [h]; rfl); omega
          wa_step_straight
          have haOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p2))).toNat = aOff := rfl
          rw [bv64_mul_lit nSl 12 (by omega) (by omega) (by decide),
            show nSl * 12 = 12 * nSl by omega,
            bv64_add_ofNat wit (by omega : metaBase + 12 * nSl < 2 ^ 64), hSlEq, haOffEq,
            show (BitVec.ofNat 64 aOff <<< 2) = BitVec.ofNat 64 (4 * aOff) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := aOff) (s := 2) (by omega),
            bv64_add_ofNat wit (by omega : slBase + 4 * aOff < 2 ^ 64)]
          refine wp_loop_break_group
            (fun () mEnd => m = mEnd ∧ ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)
            (fun rem (jv, ()) mL =>
              ∃ j : Nat, j < p1 ∧ rem = p1 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
              ∀ k < j, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k =
                if k < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) k else 0)
            (fun _ () mEnd ⟨hmEnd, hPost⟩ => by
              rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
              exact hQ 1#64 (Or.inr ⟨rfl, hPost⟩))
            ?_
            (fun _ L _ hL => by
              t_wp_unfold;
                exact hL p1 (0, ()) m ⟨0, hp1Pos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
          rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
          dsimp only [Blocks.get_here]; wa_step_straight
          rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
            hOutOffEq, bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j) (by omega) hW64 hmW, ?_⟩
          rw [bv64_ult_ofNat (by omega) (by omega)]
          refine wp_jnz_split (fun hInA => ?_) (fun hOutA => ?_)
          · have hjA : j < p0 := of_decide_eq_true hInA
            wa_step_straight
            rw [bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * j < 2 ^ 64)]
            refine ⟨_, loadVal_u32_At (off := slBase + 4 * aOff + 4 * j) (by omega) hW64 hmW, ?_⟩
            refine wp_jnz_split (fun hEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
            have hBitEq : mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j =
                if j < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j else 0 := by
              simp only [hjA, ↓reduceIte]
              have h := UInt32.toBitVec_inj.mp (beq_iff_eq.mp hEq)
              rw [hGSlotEq]
              change rdU32At witBs (slBase + 4 * (outOff + j)) =
                rdU32At witBs (slBase + 4 * (aOff + j))
              rw [show slBase + 4 * (outOff + j) = slBase + 4 * outOff + 4 * j by omega,
                show slBase + 4 * (aOff + j) = slBase + 4 * aOff + 4 * j by omega]
              exact h
            wa_step_straight
            rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
            refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
            · exact hL (p1 - (j + 1)) _ m (by omega)
                ⟨j + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun k hk => by
                  by_cases hkj : k < j
                  · exact hPrev k hkj
                  · have hkj' : k = j := by omega
                    subst hkj'; exact hBitEq⟩
            · have hjEnd : j + 1 = p1 := by have := of_decide_eq_false hDone; omega
              refine hB () m ⟨rfl, fun g _ _ _ => ?_⟩
              dsimp only [ModOpWitOk]; rw [hTag16]
              exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, fun k hk => by
                by_cases hkj : k < j
                · exact hPrev k hkj
                · have hkj' : k = j := by omega
                  subst hkj'; exact hBitEq⟩
          · have hjGe : ¬ j < p0 := of_decide_eq_false hOutA
            wa_step_straight
            refine wp_jnz_split (fun hEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
            have hBitEq : mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j =
                if j < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j else 0 := by
              simp only [hjGe, ↓reduceIte]
              have h := UInt32.toBitVec_inj.mp (beq_iff_eq.mp hEq)
              rw [hGSlotEq]
              change rdU32At witBs (slBase + 4 * (outOff + j)) = 0
              rw [show slBase + 4 * (outOff + j) = slBase + 4 * outOff + 4 * j by omega]
              exact h
            wa_step_straight
            rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
            refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
            · exact hL (p1 - (j + 1)) _ m (by omega)
                ⟨j + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun k hk => by
                  by_cases hkj : k < j
                  · exact hPrev k hkj
                  · have hkj' : k = j := by omega
                    subst hkj'; exact hBitEq⟩
            · have hjEnd : j + 1 = p1 := by have := of_decide_eq_false hDone; omega
              refine hB () m ⟨rfl, fun g _ _ _ => ?_⟩
              dsimp only [ModOpWitOk]; rw [hTag16]
              exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, fun k hk => by
                by_cases hkj : k < j
                · exact hPrev k hkj
                · have hkj' : k = j := by omega
                  subst hkj'; exact hBitEq⟩
      · wa_step_straight
        refine wp_jnz_eq_split (fun hT17 => ?_) (fun hNe17 => ?_)
        · -- Case 17: sext(aw=p0, w'=p1, a=p2)
          have hTag17 : (rdU32At pkgBs opOff).toNat = 17 :=
            (bv64_ofNat_eq_iff (by omega) (by decide)).mp hT17
          wa_step_straight
          refine wp_jnz_eq_split (fun hWEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
          have hOutWEq : outW = p1 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hWEq
          wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
          refine wp_jnz_split (fun hALt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
          have haLt : p2 < 1 + s := of_decide_eq_true hALt
          wa_step_straight
          rw [bv64_ofNat_add (by omega : slotBase + p2 < 2 ^ 64),
            bv64_mul_lit (slotBase + p2) 12 (by omega) (by omega) (by decide),
            show (slotBase + p2) * 12 = 12 * (slotBase + p2) by omega,
            bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p2) < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off :=
            metaBase + 12 * (slotBase + p2)) (by omega) hW64 hmW, ?_⟩
          rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p2)) 4 (by omega)]
          refine ⟨_, loadVal_u32_At (off :=
            metaBase + 12 * (slotBase + p2) + 4) (by omega) hW64 hmW, ?_⟩
          simp only [extuw_toBitVec]
          let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
          let aW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
          have haFit : aOff + aW ≤ nSL := hPrior p2 haLt
          have haWLt : aW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p2) + 4)).toNat_lt
          refine wp_jnz_eq_split (fun hAWEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
          have haW : aW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hAWEq
          wa_step_straight
          refine wp_jnz_eq_split (fun hW0 => ?_) (fun hWNe => ?_)
          · have hp10 : p1 = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hW0
            t_wp_unfold; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
            dsimp only [ModOpWitOk]; rw [hTag17]
            exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, fun j hj => by omega⟩
          · have hp1Pos : 0 < p1 := by
              have : p1 ≠ 0 := fun h => hWNe (by dsimp only [p1] at h; rw [h]; rfl); omega
            wa_step_straight
            have haOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p2))).toNat = aOff := rfl
            rw [bv64_mul_lit nSl 12 (by omega) (by omega) (by decide),
              show nSl * 12 = 12 * nSl by omega,
              bv64_add_ofNat wit (by omega : metaBase + 12 * nSl < 2 ^ 64), hSlEq, haOffEq,
              show (BitVec.ofNat 64 aOff <<< 2) = BitVec.ofNat 64 (4 * aOff) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := aOff) (s := 2) (by omega),
              bv64_add_ofNat wit (by omega : slBase + 4 * aOff < 2 ^ 64)]
            refine wp_jnz_eq_split (fun hAw0 => ?_) (fun hAwNe => ?_)
            · have hp00 : p0 = 0 := (bv64_ofNat_eq_iff (by omega) (by decide)).mp hAw0
              refine wp_loop_break_group
                (fun () mEnd => m = mEnd ∧ ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)
                (fun rem (jv, ()) mL =>
                  ∃ j : Nat, j < p1 ∧ rem = p1 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
                  ∀ k < j, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k =
                    if k < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) k
                    else if 0 < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) (p0 - 1)
                      else 0)
                (fun _ () mEnd ⟨hmEnd, hPost⟩ => by
                  rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
                  exact hQ 1#64 (Or.inr ⟨rfl, hPost⟩))
                ?_
                (fun _ L _ hL => by
                  t_wp_unfold;
                    exact hL p1 (0, ()) m ⟨0, hp1Pos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
              rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
              dsimp only [Blocks.get_here]; wa_step_straight
              rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
                  simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
                hOutOffEq, bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
              refine ⟨_, loadVal_u32_At (off :=
                slBase + 4 * outOff + 4 * j) (by omega) hW64 hmW, ?_⟩
              refine wp_jnz_split (fun hEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
              have hBitEq : mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j =
                  if j < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j
                  else if 0 < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) (p0 - 1)
                    else 0 := by
                simp only [hp00, Nat.not_lt_zero, ↓reduceIte]
                have h := UInt32.toBitVec_inj.mp (beq_iff_eq.mp hEq)
                rw [hGSlotEq]
                change rdU32At witBs (slBase + 4 * (outOff + j)) = 0
                rw [show slBase + 4 * (outOff + j) = slBase + 4 * outOff + 4 * j by omega]
                exact h
              wa_step_straight
              rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
              refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
              · exact hL (p1 - (j + 1)) _ m (by omega)
                  ⟨j + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun k hk => by
                    by_cases hkj : k < j
                    · exact hPrev k hkj
                    · have hkj' : k = j := by omega
                      subst hkj'; exact hBitEq⟩
              · have hjEnd : j + 1 = p1 := by have := of_decide_eq_false hDone; omega
                refine hB () m ⟨rfl, fun g _ _ _ => ?_⟩
                dsimp only [ModOpWitOk]; rw [hTag17]
                exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, fun k hk => by
                  by_cases hkj : k < j
                  · exact hPrev k hkj
                  · have hkj' : k = j := by omega
                    subst hkj'; exact hBitEq⟩
            · have hp0Pos : 0 < p0 := by
                have : p0 ≠ 0 := fun h => hAwNe (by dsimp only [p0] at h; rw [h]; rfl); omega
              wa_step_straight
              rw [bv64_sub_lit p0 1 (by omega) (by omega),
                show (BitVec.ofNat 64 (p0 - 1) <<< 2) = BitVec.ofNat 64 (4 * (p0 - 1)) by
                  simpa [Nat.mul_comm] using bv64_shl_nat (n := p0 - 1) (s := 2) (by omega),
                bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * (p0 - 1) < 2 ^ 64)]
              refine ⟨_, loadVal_u32_At (off :=
                slBase + 4 * aOff + 4 * (p0 - 1)) (by omega) hW64 hmW, ?_⟩
              refine wp_loop_break_group
                (fun () mEnd => m = mEnd ∧ ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)
                (fun rem (jv, ()) mL =>
                  ∃ j : Nat, j < p1 ∧ rem = p1 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
                  ∀ k < j, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k =
                    if k < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) k
                    else if 0 < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) (p0 - 1)
                      else 0)
                (fun _ () mEnd ⟨hmEnd, hPost⟩ => by
                  rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
                  exact hQ 1#64 (Or.inr ⟨rfl, hPost⟩))
                ?_
                (fun _ L _ hL => by
                  t_wp_unfold;
                    exact hL p1 (0, ()) m ⟨0, hp1Pos, by omega, rfl, rfl, fun _ hk => nomatch hk⟩)
              rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
              dsimp only [Blocks.get_here]; wa_step_straight
              rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
                  simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
                hOutOffEq, bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
              refine ⟨_, loadVal_u32_At (off :=
                slBase + 4 * outOff + 4 * j) (by omega) hW64 hmW, ?_⟩
              rw [bv64_ult_ofNat (by omega) (by omega)]
              refine wp_jnz_split (fun hInA => ?_) (fun hOutA => ?_)
              · have hjA : j < p0 := of_decide_eq_true hInA
                wa_step_straight
                rw [bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * j < 2 ^ 64)]
                refine ⟨_, loadVal_u32_At (off :=
                  slBase + 4 * aOff + 4 * j) (by omega) hW64 hmW, ?_⟩
                refine wp_jnz_split (fun hEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
                have hBitEq : mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j =
                    if j < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j
                    else if 0 < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) (p0 - 1)
                      else 0 := by
                  simp only [hjA, ↓reduceIte]
                  have h := UInt32.toBitVec_inj.mp (beq_iff_eq.mp hEq)
                  rw [hGSlotEq]
                  change rdU32At witBs (slBase + 4 * (outOff + j)) =
                    rdU32At witBs (slBase + 4 * (aOff + j))
                  rw [show slBase + 4 * (outOff + j) = slBase + 4 * outOff + 4 * j by omega,
                    show slBase + 4 * (aOff + j) = slBase + 4 * aOff + 4 * j by omega]
                  exact h
                wa_step_straight
                rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
                refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
                · exact hL (p1 - (j + 1)) _ m (by omega)
                    ⟨j + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun k hk => by
                      by_cases hkj : k < j
                      · exact hPrev k hkj
                      · have hkj' : k = j := by omega
                        subst hkj'; exact hBitEq⟩
                · have hjEnd : j + 1 = p1 := by have := of_decide_eq_false hDone; omega
                  refine hB () m ⟨rfl, fun g _ _ _ => ?_⟩
                  dsimp only [ModOpWitOk]; rw [hTag17]
                  exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, fun k hk => by
                    by_cases hkj : k < j
                    · exact hPrev k hkj
                    · have hkj' : k = j := by omega
                      subst hkj'; exact hBitEq⟩
              · have hjGe : ¬ j < p0 := of_decide_eq_false hOutA
                wa_step_straight
                refine wp_jnz_split (fun hEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
                have hBitEq : mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j =
                    if j < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j
                    else if 0 < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) (p0 - 1)
                      else 0 := by
                  simp only [hjGe, hp0Pos, ↓reduceIte]
                  have h := UInt32.toBitVec_inj.mp (beq_iff_eq.mp hEq)
                  rw [hGSlotEq]
                  change rdU32At witBs (slBase + 4 * (outOff + j)) =
                    rdU32At witBs (slBase + 4 * (aOff + (p0 - 1)))
                  rw [show slBase + 4 * (outOff + j) = slBase + 4 * outOff + 4 * j by omega,
                    show slBase + 4 * (aOff + (p0 - 1)) = slBase + 4 * aOff + 4 * (p0 - 1) by omega]
                  exact h
                wa_step_straight
                rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
                refine wp_jnz_split (fun hMore => ?_) (fun hDone => ?_)
                · exact hL (p1 - (j + 1)) _ m (by omega)
                    ⟨j + 1, of_decide_eq_true hMore, rfl, rfl, rfl, fun k hk => by
                      by_cases hkj : k < j
                      · exact hPrev k hkj
                      · have hkj' : k = j := by omega
                        subst hkj'; exact hBitEq⟩
                · have hjEnd : j + 1 = p1 := by have := of_decide_eq_false hDone; omega
                  refine hB () m ⟨rfl, fun g _ _ _ => ?_⟩
                  dsimp only [ModOpWitOk]; rw [hTag17]
                  exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, fun k hk => by
                    by_cases hkj : k < j
                    · exact hPrev k hkj
                    · have hkj' : k = j := by omega
                      subst hkj'; exact hBitEq⟩
        · exfalso
          have h16 : (rdU32At pkgBs opOff).toNat ≠ 16 := fun h => hNe16 (by rw [h]; rfl)
          have h17 : (rdU32At pkgBs opOff).toNat ≠ 17 := fun h => hNe17 (by rw [h]; rfl)
          omega

private theorem mwCheckWireHi_wp_18 (Γ : Env) :
    ∀ xs m Q X, mwCheckWireHiSpecRange 18 18 xs m Q X →
      Func.wp Γ mwCheckWireHiBody xs m Q X := by
  rintro ⟨pkg, wit, opOffV, slotBaseV, sV, outPtr, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hMww, hSlLt, hTagLo, hTagHi, hOpEnd,
      hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hOutPtrEq, hm, hQ⟩
  subst hOpEq hSbEq hSEq hOutPtrEq
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ R)) m := sep_ac hm
  have hLay := mww_layout_bounds hMww
  rcases hMww with ⟨hP12, hP64, _, _, hW40, hW64, _, _, hFnsPos, hFnsBd, hFrPos, hFrBd,
    hSlBd, hSLBd, hAxBd, _, hWLen⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl
  let gSlot := slotBase + 1 + s
  let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hMetaEq : 40 + 8 * (nFns + nFr) = metaBase := hLay.2.1.symm
  have hSlEq : metaBase + 12 * nSl = slBase := by
    dsimp only [metaBase, slBase]; rw [hLay.2.1, hLay.2.2.1]
  have hSlBaseLt : slBase + 4 * nSL ≤ witBs.length := by
    dsimp only [slBase]; rw [hLay.2.2.1]; omega
  have hOutFit' : outOff + outW ≤ nSL := hOutFit
  have hGSlotEq : slotBase + (1 + s) = gSlot := by omega
  have hOp16 : opOff + 16 ≤ pkgBs.length := by
    have := w2agOpBytes_ge16 (tag := (rdU32At pkgBs opOff).toNat)
      (p0 := (rdU32At pkgBs (opOff + 4)).toNat) (by omega) (by omega)
    omega
  have hOutOffEq : mwwSlotLitsOff (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat
        (rdU32At witBs 12).toNat + 4 * mwwSlotLitOff witBs (rdU32At witBs 4).toNat
        (rdU32At witBs 8).toNat (slotBase + 1 + s) = slBase + 4 * outOff := rfl
  dsimp only [Func.wp, mwCheckWireHiBody]; wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_ofNat_add (by omega : nFns + nFr < 2 ^ 64),
    bv64_8mul_toNat (by omega : nFns + nFr < 2 ^ 64),
    bv64_lit_add wit 40 (8 * (nFns + nFr)) (by omega), hMetaEq,
    bv64_lit_add_ofNat 1 s (by omega), bv64_ofNat_add (by omega : slotBase + (1 + s) < 2 ^ 64),
    hGSlotEq, bv64_mul_lit gSlot 12 (by omega) (by omega) (by decide),
    show gSlot * 12 = 12 * gSlot by omega,
    bv64_add_ofNat wit (by omega : metaBase + 12 * gSlot < 2 ^ 64),
    bv64_add_lit wit (metaBase + 12 * gSlot) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := metaBase + 12 * gSlot + 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := opOff) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 4) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 8) (by omega) hP64 hmP, ?_⟩
  rw [bv64_add_lit pkg opOff 12 (by omega)]
  refine ⟨_, loadVal_u32_At (off := opOff + 12) (by omega) hP64 hmP, ?_⟩
  simp only [extuw_toBitVec]
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat
  let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat
  have hp0Lt : p0 < 2 ^ 32 := (rdU32At pkgBs (opOff + 4)).toNat_lt
  have hp1Lt : p1 < 2 ^ 32 := (rdU32At pkgBs (opOff + 8)).toNat_lt
  have hp2Lt : p2 < 2 ^ 32 := (rdU32At pkgBs (opOff + 12)).toNat_lt
  have houtWLt : outW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * gSlot + 4)).toNat_lt
  refine wp_jnz_eq_split (fun hT14 => ?_) (fun _ => ?_)
  · exfalso; have := (bv64_ofNat_eq_iff (y := 14) (by omega) (by decide)).mp hT14; omega
  · wa_step_straight
    refine wp_jnz_eq_split (fun hT15 => ?_) (fun _ => ?_)
    · exfalso; have := (bv64_ofNat_eq_iff (y := 15) (by omega) (by decide)).mp hT15; omega
    · wa_step_straight
      refine wp_jnz_eq_split (fun hT16 => ?_) (fun _ => ?_)
      · exfalso; have := (bv64_ofNat_eq_iff (y := 16) (by omega) (by decide)).mp hT16; omega
      · wa_step_straight
        refine wp_jnz_eq_split (fun hT17 => ?_) (fun _ => ?_)
        · exfalso; have := (bv64_ofNat_eq_iff (y := 17) (by omega) (by decide)).mp hT17; omega
        · wa_step_straight
          refine wp_jnz_eq_split (fun hT18 => ?_) (fun _ => by t_wp_unfold; exact hRet0)
          -- Case 18: rep(ew=p0, n=p1, a=p2)
          have hTag18 : (rdU32At pkgBs opOff).toNat = 18 :=
            (bv64_ofNat_eq_iff (by omega) (by decide)).mp hT18
          wa_step_straight
          have hProdLt : p0 * p1 < 2 ^ 64 := by
            have := Nat.mul_lt_mul_of_lt_of_lt hp0Lt hp1Lt; omega
          rw [bv64_mul_ofNat hProdLt (by omega) (by omega)]
          refine wp_jnz_eq_split (fun hWEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
          have hOutWEq : outW = p0 * p1 := (bv64_ofNat_eq_iff (by omega) hProdLt).mp hWEq
          wa_step_straight; rw [bv64_ult_ofNat (by omega) (by omega)]
          refine wp_jnz_split (fun hALt => ?_) (fun _ => by t_wp_unfold; exact hRet0)
          have haLt : p2 < 1 + s := of_decide_eq_true hALt
          wa_step_straight
          rw [bv64_ofNat_add (by omega : slotBase + p2 < 2 ^ 64),
            bv64_mul_lit (slotBase + p2) 12 (by omega) (by omega) (by decide),
            show (slotBase + p2) * 12 = 12 * (slotBase + p2) by omega,
            bv64_add_ofNat wit (by omega : metaBase + 12 * (slotBase + p2) < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off :=
            metaBase + 12 * (slotBase + p2)) (by omega) hW64 hmW, ?_⟩
          rw [bv64_add_lit wit (metaBase + 12 * (slotBase + p2)) 4 (by omega)]
          refine ⟨_, loadVal_u32_At (off :=
            metaBase + 12 * (slotBase + p2) + 4) (by omega) hW64 hmW, ?_⟩
          simp only [extuw_toBitVec]
          let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
          let aW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
          have haFit : aOff + aW ≤ nSL := hPrior p2 haLt
          have haWLt : aW < 2 ^ 32 := (rdU32At witBs (metaBase + 12 * (slotBase + p2) + 4)).toNat_lt
          refine wp_jnz_eq_split (fun hAWEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
          have haW : aW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hAWEq
          wa_step_straight
          refine wp_jnz_eq_split (fun hW0 => ?_) (fun hWNe => ?_)
          · have hP0 : p0 * p1 = 0 := (bv64_ofNat_eq_iff hProdLt (by decide)).mp hW0
            t_wp_unfold; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
            dsimp only [ModOpWitOk]; rw [hTag18]
            exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, fun j hj => by
              dsimp only [p0, p1] at hP0; omega⟩
          · have hProdPos : 0 < p0 * p1 := by
              have : p0 * p1 ≠ 0 := fun h => hWNe (by rw [h]; rfl); omega
            have hp0Pos : 0 < p0 := Nat.pos_of_mul_pos_right hProdPos
            have hp1Pos : 0 < p1 := Nat.pos_of_mul_pos_left hProdPos
            wa_step_straight
            have haOffEq : (rdU32At witBs (metaBase + 12 * (slotBase + p2))).toNat = aOff := rfl
            rw [bv64_mul_lit nSl 12 (by omega) (by omega) (by decide),
              show nSl * 12 = 12 * nSl by omega,
              bv64_add_ofNat wit (by omega : metaBase + 12 * nSl < 2 ^ 64), hSlEq, haOffEq,
              show (BitVec.ofNat 64 aOff <<< 2) = BitVec.ofNat 64 (4 * aOff) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := aOff) (s := 2) (by omega),
              bv64_add_ofNat wit (by omega : slBase + 4 * aOff < 2 ^ 64)]
            refine wp_loop_break_group
              (fun () mEnd => m = mEnd ∧ ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)
              (fun rem (rv, ()) mL =>
                ∃ r : Nat, r < p1 ∧ rem = p1 - r ∧ rv = BitVec.ofNat 64 r ∧ m = mL ∧
                ∀ j < r * p0, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j =
                  if 0 < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) (j % p0) else 0)
              (fun _ () mEnd ⟨hmEnd, hPost⟩ => by
                rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
                exact hQ 1#64 (Or.inr ⟨rfl, hPost⟩))
              ?_
              (fun _ L _ hL => by
                t_wp_unfold;
                  exact hL p1 (0, ()) m ⟨0, hp1Pos, by omega, rfl, rfl, fun _ hj => by simp at hj⟩)
            rintro B L rem ⟨rv, ⟨⟩⟩ mL hB hL ⟨r, hrLt, hrem, rfl, rfl, hPrevR⟩
            dsimp only [Blocks.get_here]; wa_step_straight
            have hrp0Lt : r * p0 < p0 * p1 := by
              rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left hrLt hp0Pos
            have hrp0Lt64 : r * p0 < 2 ^ 64 := Nat.lt_trans hrp0Lt hProdLt
            rw [bv64_mul_ofNat hrp0Lt64 (by omega) (by omega)]
            refine wp_loop_break_group
              (fun () mEnd => m = mEnd ∧
                ∀ j < (r + 1) * p0, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j =
                  if 0 < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) (j % p0) else 0)
              (fun remK (kv, ()) mK =>
                ∃ k : Nat, k < p0 ∧ remK = p0 - k ∧ kv = BitVec.ofNat 64 k ∧ m = mK ∧
                ∀ j < r * p0 + k, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j =
                  if 0 < p0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) (j % p0) else 0)
              (fun _ () mEnd ⟨hmEnd, hAllR1⟩ => by
                rcases hmEnd with rfl; dsimp only [Blocks.get_here]; wa_step_straight
                rw [bv64_ofNat_add_lit r 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
                refine wp_jnz_split (fun hMoreR => ?_) (fun hDoneR => ?_)
                · exact hL (p1 - (r + 1)) _ m (by omega)
                    ⟨r + 1, of_decide_eq_true hMoreR, rfl, rfl, rfl, hAllR1⟩
                · have hrEnd : r + 1 = p1 := by have := of_decide_eq_false hDoneR; omega
                  refine hB () m ⟨rfl, fun g _ _ _ => ?_⟩
                  dsimp only [ModOpWitOk]; rw [hTag18]
                  exact ⟨hOutFit, hOutBd, hOutWEq, haLt, haW, fun j hj =>
                    hAllR1 j (by rw [hrEnd, Nat.mul_comm]; exact hj)⟩)
              ?_
              (fun _ LK _ hLK => by
                t_wp_unfold;
                  exact hLK p0 (0, ()) m ⟨0, hp0Pos, by omega, rfl, rfl, by simpa using hPrevR⟩)
            rintro BK LK remK ⟨kv, ⟨⟩⟩ mK hBK hLK ⟨k, hkLt, hremK, rfl, rfl, hPrevK⟩
            dsimp only [Blocks.get_here]; wa_step_straight
            have hrkLt : r * p0 + k < p0 * p1 := by
              have h1 : (r + 1) * p0 ≤ p1 * p0 := Nat.mul_le_mul_right p0 hrLt
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p1 p0] at h1; omega
            rw [show (BitVec.ofNat 64 k <<< 2) = BitVec.ofNat 64 (4 * k) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := k) (s := 2) (by omega),
              bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * k < 2 ^ 64)]
            refine ⟨_, loadVal_u32_At (off := slBase + 4 * aOff + 4 * k) (by omega) hW64 hmW, ?_⟩
            rw [bv64_ofNat_add (by omega : r * p0 + k < 2 ^ 64),
              show (BitVec.ofNat 64 (r * p0 + k) <<< 2) = BitVec.ofNat 64 (4 * (r * p0 + k)) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := r * p0 + k) (s := 2) (by omega),
              hOutOffEq,
                bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * (r * p0 + k) < 2 ^ 64)]
            refine ⟨_, loadVal_u32_At (off :=
              slBase + 4 * outOff + 4 * (r * p0 + k)) (by omega) hW64 hmW, ?_⟩
            refine wp_jnz_split (fun hEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
            have hBitEq : mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) (r * p0 + k) =
                if 0 < p0
                  then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) ((r * p0 + k) % p0)
                  else 0 := by
              simp only [hp0Pos, ↓reduceIte, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hkLt]
              have h := UInt32.toBitVec_inj.mp (beq_iff_eq.mp hEq)
              rw [hGSlotEq]
              change rdU32At witBs (slBase + 4 * (outOff + (r * p0 + k))) =
                rdU32At witBs (slBase + 4 * (aOff + k))
              rw [show slBase + 4 * (outOff + (r * p0 + k)) =
                slBase + 4 * outOff + 4 * (r * p0 + k) by omega,
                show slBase + 4 * (aOff + k) = slBase + 4 * aOff + 4 * k by omega]
              exact h
            wa_step_straight
            rw [bv64_ofNat_add_lit k 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
            refine wp_jnz_split (fun hMoreK => ?_) (fun hDoneK => ?_)
            · exact hLK (p0 - (k + 1)) _ m (by omega)
                ⟨k + 1, of_decide_eq_true hMoreK, rfl, rfl, rfl, fun j hj => by
                  by_cases hjk : j < r * p0 + k
                  · exact hPrevK j hjk
                  · have hjk' : j = r * p0 + k := by omega
                    subst hjk'; exact hBitEq⟩
            · have hkEnd : k + 1 = p0 := by have := of_decide_eq_false hDoneK; omega
              exact hBK () m ⟨rfl, fun j hj => by
                have hj' : j < r * p0 + (k + 1) := by
                  rw [hkEnd]; rw [Nat.add_mul, Nat.one_mul] at hj; exact hj
                by_cases hjk : j < r * p0 + k
                · exact hPrevK j hjk
                · have hjk' : j = r * p0 + k := by omega
                  subst hjk'; exact hBitEq⟩

theorem mwCheckWireHi_wp (Γ : Env) :
    ∀ xs m Q X, mwCheckWireHiSpec xs m Q X → Func.wp Γ mwCheckWireHiBody xs m Q X := by
  rintro ⟨pkg, wit, opOffV, slotBaseV, sV, outPtr, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hMww, hSlLt, hTagLo, hTagHi,
      hOpEnd, hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hOutPtrEq, hm, hQ⟩
  by_cases h15 : (rdU32At pkgBs opOff).toNat ≤ 15
  · exact mwCheckWireHi_wp_14_15 Γ _ m Q X ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s,
      opOff, R, hMww, hSlLt, hTagLo, h15, hOpEnd, hOutFit, hOutBd, hPrior, hOpEq, hSbEq,
      hSEq, hOutPtrEq, hm, hQ⟩
  · by_cases h17 : (rdU32At pkgBs opOff).toNat ≤ 17
    · exact mwCheckWireHi_wp_16_17 Γ _ m Q X ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s,
        opOff, R, hMww, hSlLt, by omega, h17, hOpEnd, hOutFit, hOutBd, hPrior, hOpEq,
        hSbEq, hSEq, hOutPtrEq, hm, hQ⟩
    · exact mwCheckWireHi_wp_18 Γ _ m Q X ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s,
        opOff, R, hMww, hSlLt, by omega, hTagHi, hOpEnd, hOutFit, hOutBd, hPrior, hOpEq,
        hSbEq, hSEq, hOutPtrEq, hm, hQ⟩

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
