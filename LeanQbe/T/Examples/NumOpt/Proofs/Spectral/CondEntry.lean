/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyEntryTail
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderEntryBranches
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.CondEntry`: WP Proof for EXPORT 2 (`<= std3`)

Verifies `bwen_spectral_cond_apply_bytes_wp`: full memory safety, termination, and
certified `BwenSpectralCondWitness` output (binding `lenWord`, `spc1Bs`, and
`BwenSpectralApplyWitness` into `wb'`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.CondEntry

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Src.Spectral LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyEntryTail
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderEntryBranches
open LeanQbe.T.Examples.NumOpt.Proofs.Tactics LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

public section

private theorem wp_js {Γ : Env} {t : Ty} {bs : List Ty} {Q : Post bs} {X : XPost} {m : Mem 64}
    {B : Tup Val [t] → Expr Val Cont bs} {body : Tup Cont [[t]] → Expr Val Cont bs}
    (P : Val t → Prop)
    (hBody : ∀ J : Cont [t], (∀ v : Val t, P v → J (v, ()) m) → wp Γ Q X (body (J, ())) m)
    (hCont : ∀ v : Val t, P v → wp Γ Q X (B (v, ())) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons B Blocks.nil) body) m :=
  wp_join_group (fun v m' => m' = m ∧ P v.fst) (fun _ ⟨v, ()⟩ _ ⟨h, hp⟩ => h ▸ hCont v hp)
    (fun J hJ => hBody J fun v hp => hJ (v, ()) m ⟨rfl, hp⟩)

private theorem wp_js0 {Γ : Env} {bs : List Ty} {Q : Post bs} {X : XPost} {m : Mem 64}
    {B : Tup Val [] → Expr Val Cont bs} {body : Tup Cont [[]] → Expr Val Cont bs}
    (hErr : wp Γ Q X (B ()) m)
    (hBody : ∀ J : Cont [], J () m → wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons B Blocks.nil) body) m :=
  wp_join_group (fun _ m' => m' = m) (fun _ _ _ h => h ▸ hErr) (fun J hJ => hBody J (hJ () m rfl))

private theorem bytes64_ofBytes_take8 (ws : List (BitVec 64)) (k : Nat) (hk : k < ws.length) :
    BitVec.ofInt 64 (Int.ofBytes (((bytes64 ws).drop (8 * k)).take 8)) = ws.getD k 0#64 := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w rest ih =>
    have hcons : bytes64 (w :: rest) = Int.toBytes 8 w.toInt ++ bytes64 rest := rfl
    have hlen8 : (Int.toBytes 8 w.toInt).length = 8 := Int.toBytes_length 8 w.toInt
    cases k with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, Option.getD_some]
      rw [hcons, List.take_left' hlen8, BitVec.ofInt_ofBytes_toBytes 64 8 rfl w]
    | succ k' =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      rw [hcons, show 8 * (k' + 1) = 8 + 8 * k' by omega, ← List.drop_drop, List.drop_left' hlen8]
      exact ih k' (by simp at hk; omega)

private c0_subexpr! condErr6 from bwen_spectral_cond_apply_bytes_body at [to_group 1, body 0]
private c0_subexpr! condAfterProbSz from bwen_spectral_cond_apply_bytes_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   after_call "bwen_sc_prob_bytes_size"]
private c0_subexpr! condErr1 from condAfterProbSz at [to_group 1, body 0]
private c0_subexpr! condAfterProb from condAfterProbSz at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]
private c0_subexpr! condErr2 from condAfterProb at [to_group 1, body 0]
private c0_subexpr! condAfterCfgHdr from condAfterProb at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]
private c0_subexpr! condAfterCfgCheck from condAfterCfgHdr at
  [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF]
private c0_subexpr! condAfterMcap from condAfterCfgCheck at [to_group 1, body 0, to_group 1, body 0]
private c0_subexpr! condAfterWlen from condAfterMcap at
  [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF]
private c0_subexpr! condAfterBuild from condAfterWlen at
  [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   after_call "bwen_spectral_build_banded_L"]
private c0_subexpr_slice! condHeadSlice from bwen_spectral_cond_apply_bytes_body at []
  cut [k at [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
             to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
             after_call "bwen_sc_prob_bytes_size"]]
private c0_subexpr_slice! condProbSzSlice from condAfterProbSz at []
  cut [k at [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
             to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
             to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]]
private c0_subexpr_slice! condCfgHdrSlice from condAfterCfgHdr at []
  cut [k at [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
             to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF]]
private c0_subexpr_slice! condCfgCheckSlice from condAfterCfgCheck at []
  cut [k at [to_group 1, body 0, to_group 1, body 0]]
private c0_subexpr_slice! condMcapSlice from condAfterMcap at []
  cut [k at [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
             to_jnz 1, jnzF]]

private def CondPost (probPtr cfgPtr workPtr : BitVec 64) (pb cb : List UInt8) (wbLen : Nat)
    (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
    wb'.length = wbLen → (rc = 0#64 ∨ rc = 1#64) →
    (bytes probPtr pb ⋆ bytes cfgPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
    (rc = 1#64 → BwenSpectralCondWitness pb wb') → Q (rc, ()) m'

private structure CondCtx where
  probPtr : BitVec 64
  plen : BitVec 64
  cfgPtr : BitVec 64
  clen : BitVec 64
  workPtr : BitVec 64
  wlen : BitVec 64
  nBV : BitVec 64
  pBV : BitVec 64
  pb : List UInt8
  cb : List UInt8
  wb : List UInt8
  pws : List (BitVec 64)
  cws : List (BitVec 64)
  R : Mem 64 → Prop
  hLens : plen.toNat = pb.length ∧ clen.toNat = cb.length ∧ wlen.toNat = wb.length ∧
    pb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧ cws.length * 8 = cb.length ∧
    8 ≤ pws.length ∧ 8 ≤ cws.length
  hpwsA : array64 probPtr pws = bytes probPtr pb
  hcwsA : array64 cfgPtr cws = bytes cfgPtr cb
  hDims : pws.getD 2 0#64 = nBV ∧ pws.getD 3 0#64 = pBV ∧ 1 ≤ nBV.toNat ∧
    nBV.toNat ≤ bwenMaxDim ∧ 1 ≤ pBV.toNat ∧ pBV.toNat ≤ bwenMaxDim ∧
    8 + nBV.toNat * pBV.toNat + nBV.toNat ≤ pws.length

private def CondCtx.cLenOk (K : CondCtx) : Prop :=
  let mflags := K.cws.getD 2 0#64; let mdq := K.cws.getD 3 0#64
  8 + (if (mflags &&& 16#64) != 0#64 then K.nBV.toNat else 0) +
    (if (mflags &&& 32#64) != 0#64 then ((mdq >>> 40#64) &&& 65535#64).toNat else 0) +
    (if (mflags &&& 64#64) != 0#64 then
      K.nBV.toNat * ((mdq >>> 24#64) &&& 65535#64).toNat else 0) +
    (if (mflags &&& 1024#64) != 0#64 then K.nBV.toNat else 0) ≤ K.cws.length

private theorem wp_cond_err {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr cfgPtr workPtr wlen : BitVec 64} {pb cb wb0 : List UInt8} {wbLen : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {e : Expr Val Cont [i64]}
    (he : e = condErr6 workPtr wlen ∨ e = condErr1 workPtr wlen ∨ e = condErr2 workPtr wlen)
    (hLen : wb0.length = wbLen) (hwl : wlen.toNat = wbLen) (hwb60 : wbLen < 2 ^ 60)
    (hm : (bytes probPtr pb ⋆ bytes cfgPtr cb ⋆ bytes workPtr wb0 ⋆ R) m)
    (hQ : CondPost probPtr cfgPtr workPtr pb cb wbLen R Q) : wp Γ Q X e m := by
  have finish : ∀ code : BitVec 64, ∀ (hfit : 64 ≤ wb0.length) (m' : Mem 64),
      (cell64 workPtr 0#64 ⋆ cell64 (workPtr + 8#64) 0x7FF0000000000000#64 ⋆
       cell64 (workPtr + 16#64) 0x7FF0000000000000#64 ⋆
       cell64 (workPtr + 24#64) 0x7FF0000000000000#64 ⋆ cell64 (workPtr + 32#64) code ⋆
       cell64 (workPtr + 40#64) 0#64 ⋆ cell64 (workPtr + 48#64) 0#64 ⋆
       cell64 (workPtr + 56#64) 0x7FF0000000000000#64 ⋆
       bytes (workPtr + 64#64) (wb0.drop 64) ⋆ bytes probPtr pb ⋆ bytes cfgPtr cb ⋆ R) m' →
      Q (0#64, ()) m' := fun code hfit m' hm' => by
    let hdr' : List (BitVec 64) := [0#64, 0x7FF0000000000000#64, 0x7FF0000000000000#64,
      0x7FF0000000000000#64, code, 0#64, 0#64, 0x7FF0000000000000#64]
    obtain ⟨hlen', hjoin⟩ := work_rejoin_hdr_only hfit (hdrWs' := hdr') rfl (by omega)
      (workPtr := workPtr)
    refine hQ 0#64 (bytes64 hdr' ++ wb0.drop 64) m' (by omega) (Or.inl rfl) ?_
      (fun h => absurd h (by decide))
    rw [← hjoin]; dsimp only [hdr']; rw [← array64_hdr8_join]; exact sep_cast hm' (by fperm)
  by_cases hok : workPtr ≠ 0#64 ∧ 64 ≤ wb0.length ∧ (workPtr &&& 7#64) = 0#64
  · obtain ⟨hwNe, hw64, hwAl⟩ := hok
    obtain ⟨hdrWs, hhdrL, _, hsp⟩ := work_split_hdr_only hw64 (by omega) (workPtr := workPtr)
    rw [hsp, array64_hdr8_split hhdrL] at hm
    rcases he with rfl | rfl | rfl <;>
    · (try unfold condErr6); (try unfold condErr1); (try unfold condErr2)
      sym => fsteps; all_goals tactic =>
        first | exact absurd (by assumption : workPtr = 0#64) hwNe
              | (have hlt : wlen.toNat < 64 := by assumption; omega)
              | exact absurd hwAl (by assumption)
              | (rename_i m' hm'; exact finish _ hw64 m' (sep_cast hm' (by fperm)))
  · rcases he with rfl | rfl | rfl <;>
    · (try unfold condErr6); (try unfold condErr1); (try unfold condErr2)
      sym => fsteps; all_goals tactic =>
        first | (have h1 : workPtr ≠ 0#64 := by assumption
                 have h2 : ¬ wlen.toNat < 64 := by assumption
                 have h3 : (workPtr &&& 7#64) = 0#64 := by assumption
                 exact absurd ⟨h1, by omega, h3⟩ hok)
              | exact hQ 0#64 wb0 m hLen (Or.inl rfl) (by assumption)
                  (fun h => absurd h (by decide))

private theorem bv64_cneed_step {cPrev dBV f mask : BitVec 64} {prev d : Nat}
    (hc : cPrev.toNat = 8 * prev) (hd : dBV.toNat = d) (hlt : 8 * prev + d * 8 < 2 ^ 64)
    (hne : (f &&& mask) ≠ 0#64) :
    (cPrev + dBV * (8 : BitVec 64)).toNat = 8 * (prev + if (f &&& mask) != 0#64 then d else 0) := by
  have hb : (f &&& mask) != 0#64 := bne_iff_ne.mpr hne; have h8 : (8 : BitVec 64).toNat = 8 := rfl
  have hd8 : (dBV * (8 : BitVec 64)).toNat = d * 8 := by
    rw [bv64_mul_small (by rw [hd, h8]; omega), hd, h8]
  rw [hb, ite_eq_left rfl, bv64_add_small (by rw [hc, hd8]; omega), hc, hd8]; omega

private theorem bv64_cneed_skip {cPrev f mask : BitVec 64} {prev d : Nat}
    (hc : cPrev.toNat = 8 * prev) (heq : (f &&& mask) = 0#64) :
    cPrev.toNat = 8 * (prev + if (f &&& mask) != 0#64 then d else 0) := by
  rw [bne_eq_false_iff_eq.mpr heq]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  exact hc

private theorem cond_after_wlen_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hBuild : Γ.Has "bwen_spectral_build_banded_L" bwenSpectralBuildBandedLSpec)
    (hApply : Γ.Has "bwen_spectral_apply_banded_bytes" bwenSpectralApplyBandedBytesSpec)
    (K : CondCtx) {mCapBV outBytes : BitVec 64} {m : Mem 64}
    (hmCapLe : mCapBV.toNat ≤ 32)
    (hmCapEq : mCapBV.toNat = (let mv := (K.cws.getD 3 0#64 &&& 255#64).toNat
      if mv = 0 then min (if K.nBV.toNat > 1 then K.nBV.toNat - 1 else 0) 8
      else min (if K.nBV.toNat > 1 then K.nBV.toNat - 1 else 0) mv))
    (hcLen : K.cLenOk) (houtEq : outBytes.toNat = 64 + K.pb.length)
    (hworkFit : scCondWorkBytes K.pb.length K.nBV.toNat K.pBV.toNat mCapBV.toNat ≤ K.wb.length)
    (hm : (array64 K.probPtr K.pws ⋆ array64 K.cfgPtr K.cws ⋆ bytes K.workPtr K.wb ⋆ K.R) m)
    (hQ : CondPost K.probPtr K.cfgPtr K.workPtr K.pb K.cb K.wb.length K.R Q) :
    wp Γ Q X (condAfterWlen K.probPtr K.plen K.cfgPtr K.workPtr K.wlen K.nBV K.pBV
      mCapBV outBytes) m := by
  rcases K.hLens with ⟨hpl, _, hwl, _, hwb60, _, hp8, hc8⟩
  rcases K.hDims with ⟨hnEq, hpEq, hn1, hnM, hp1, hpM, hpLen⟩
  have h2 : (2 : BitVec 64).toNat = 2 := rfl; have h8 : (8 : BitVec 64).toNat = 8 := rfl
  have h16 : (16 : BitVec 64).toNat = 16 := rfl; have h32 : (32 : BitVec 64).toNat = 32 := rfl
  have h64 : (64 : BitVec 64).toNat = 64 := rfl
  have h2m16 : ((2 : BitVec 64) * mCapBV + (16 : BitVec 64)).toNat = 2 * mCapBV.toNat + 16 := by
    have hm2 := bv64_mul_small (a := (2 : BitVec 64)) (b := mCapBV) (by rw [h2]; omega)
    rw [bv64_add_small (by rw [hm2, h2, h16]; omega), hm2, h2, h16]
  unfold condAfterWlen
  sym => fsteps_nogrp; ftactic =>
  refine wp_js (fun (bMax : BitVec 64) => bMax.toNat = min spcMaxBw (2 * mCapBV.toNat + 16))
    (fun _ _ => by sym => fsteps; all_goals tactic => unfold spcMaxBw; omega)
    fun bMax hbMax => ?_
  refine wp_js (fun (bc : BitVec 64) => bc.toNat = min spcMaxBw bMax.toNat)
    (fun _ _ => by sym => fsteps; all_goals tactic => unfold spcMaxBw at *; omega)
    fun bc hbc => ?_
  have hbc64 : bc.toNat ≤ 64 := by unfold spcMaxBw at hbc; omega
  have hspcMaxEq : ((64 : BitVec 64) + 2 * (bc + 1) * K.nBV * 8 + K.nBV * 8).toNat =
      scSpc1MaxBytes K.nBV.toNat (min spcMaxBw (2 * mCapBV.toNat + 16)) := by
    unfold scSpc1MaxBytes spc1HdrBytes; dsimp only
    rw [show min spcMaxBw (min spcMaxBw (2 * mCapBV.toNat + 16)) = bc.toNat by
      unfold spcMaxBw at *; omega]
    exact bv64_spc1_max_toNat hnM hbc64
  sym => fsteps_nogrp; ftactic =>
  refine wp_js (fun (mc : BitVec 64) => mc.toNat = min 32 (mCapBV.toNat + 8)) (fun _ _ => by
    sym => fsteps; all_goals tactic =>
      have ha : (mCapBV + (8 : BitVec 64)).toNat = mCapBV.toNat + 8 := by
        have h := bv64_add_small (a := mCapBV) (b := (8 : BitVec 64)) (by omega); rwa [h8] at h
      simp only [ha] at *; omega) fun mc hmc => ?_
  have hscrCapEq : ((4096 : BitVec 64) + 3 * K.nBV * (2 * mc + 1) + 8 * K.nBV + 2 * K.pBV +
      256).toNat = scBuildScrF64s K.nBV.toNat K.pBV.toNat mCapBV.toNat := by
    unfold scBuildScrF64s; dsimp only; rw [← hmc]; exact bv64_scr_cap_toNat hnM hpM (by omega)
  have hfit5 : (64 + K.pb.length) + 8 +
      scSpc1MaxBytes K.nBV.toNat (min spcMaxBw (2 * mCapBV.toNat + 16)) +
      scBuildScrF64s K.nBV.toNat K.pBV.toNat mCapBV.toNat * 8 ≤ K.wb.length := by
    unfold scCondWorkBytes spcOutHdrBytes at hworkFit; dsimp only at hworkFit
    rw [show min 32 mCapBV.toNat = mCapBV.toNat by omega] at hworkFit; omega
  have hspcMod8 : scSpc1MaxBytes K.nBV.toNat (min spcMaxBw (2 * mCapBV.toNat + 16)) % 8 = 0 := by
    unfold scSpc1MaxBytes spc1HdrBytes; dsimp only; omega
  let spc1MaxBV := (64 : BitVec 64) + 2 * (bc + 1) * K.nBV * 8 + K.nBV * 8
  obtain ⟨outBs, len0, spc1Ws, scrWs, Fw, houtBsL, hspcWL, hscrWL, hWsp, hWjoin⟩ :=
    cond_work_focus5 (workPtr := K.workPtr) (outBV := outBytes) (spcMaxBV := spc1MaxBV)
      (wb := K.wb) houtEq hspcMaxEq hspcMod8 hfit5 hwb60
  have hmSp : (cell64 (K.workPtr + outBytes) len0 ⋆
      array64 (K.workPtr + outBytes + (8 : BitVec 64)) spc1Ws ⋆
      array64 (K.workPtr + outBytes + (8 : BitVec 64) + spc1MaxBV) scrWs ⋆
      array64 K.probPtr K.pws ⋆ array64 K.cfgPtr K.cws ⋆ bytes K.workPtr outBs ⋆ Fw ⋆ K.R) m := by
    rw [hWsp] at hm; exact sep_cast hm (by fperm)
  clear hm
  sym => fsteps_nogrp; ftactic =>
  rename_i m1 hm1
  have hAfter : ∀ (ok : Bool) (len' : BitVec 64) (spc1Ws' scrWs' : List (BitVec 64)) (m2 : Mem 64),
      spc1Ws'.length = spc1Ws.length → scrWs'.length = scrWs.length →
      (array64 K.probPtr K.pws ⋆ array64 K.cfgPtr K.cws ⋆ cell64 (K.workPtr + outBytes) len' ⋆
        array64 (K.workPtr + outBytes + (8 : BitVec 64)) spc1Ws' ⋆
        array64 (K.workPtr + outBytes + (8 : BitVec 64) + spc1MaxBV) scrWs' ⋆
        (bytes K.workPtr outBs ⋆ Fw ⋆ K.R)) m2 →
      wp Γ Q X (condAfterBuild K.probPtr K.plen K.workPtr K.wlen outBytes spc1MaxBV
        (K.workPtr + outBytes) (K.workPtr + outBytes + (8 : BitVec 64)) ok) m2 := by
    intro ok len' spc1Ws' scrWs' m2 hspc' hscr' hm2
    have hErr2 : wp Γ Q X (condErr2 K.workPtr K.wlen) m2 := by
      have hsb : (bytes64 spc1Ws').length =
          scSpc1MaxBytes K.nBV.toNat (min spcMaxBw (2 * mCapBV.toNat + 16)) := by
        rw [bytes64_length, hspc', Nat.mul_comm, hspcWL]
      obtain ⟨wb2, hwb2L, _, _, _, hJ2⟩ := hWjoin outBs len' (bytes64 spc1Ws') scrWs' houtBsL hsb
        (by omega)
      refine wp_cond_err (Or.inr (Or.inr rfl)) hwb2L hwl hwb60 ?_ hQ
      rw [← K.hpwsA, ← K.hcwsA, ← hJ2,
        ← array64_eq_bytes (K.workPtr + outBytes + (8 : BitVec 64)) spc1Ws' (by omega)]
      exact sep_cast hm2 (by fperm)
    unfold condAfterBuild; cases ok
    · sym => fstep; tactic => exact hErr2
    · sym => fsteps_nogrp; ftactic =>
      refine wp_js0 hErr2 fun _ _ => ?_
      sym => fsteps_nogrp; ftactic =>
      have hlenLe : len'.toNat ≤ spc1MaxBV.toNat := by omega
      let spc1Full := bytes64 spc1Ws'
      have hfullL : spc1Full.length = spc1MaxBV.toNat := by
        dsimp only [spc1Full]; rw [bytes64_length, hspc', Nat.mul_comm, hspcWL, hspcMaxEq]
      have hspcLt60 : spc1MaxBV.toNat < 2 ^ 60 := by rw [hspcMaxEq]; omega
      let spc1Bs := spc1Full.take len'.toNat; let spc1Tail := spc1Full.drop len'.toNat
      have hlenBV : BitVec.ofNat 64 len'.toNat = len' :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      have hSpcSp := BuilderEntryBranches.bytes_split_at (K.workPtr + outBytes + (8 : BitVec 64))
        spc1Full len'.toNat (by omega) (by omega)
      rw [hlenBV] at hSpcSp
      refine head_wp_call (vs := (K.probPtr, K.plen, K.workPtr + outBytes + (8 : BitVec 64),
        len', K.workPtr, outBytes, ())) rfl (hApply _ m2 _ X ?_)
      refine ⟨K.pb, spc1Bs, outBs, bytes K.cfgPtr K.cb ⋆ cell64 (K.workPtr + outBytes) len' ⋆
          bytes (K.workPtr + outBytes + (8 : BitVec 64) + len') spc1Tail ⋆
          array64 (K.workPtr + outBytes + (8 : BitVec 64) + spc1MaxBV) scrWs' ⋆ Fw ⋆ K.R,
        ?_, hpl, by simp only [spc1Bs, List.length_take]; omega, by omega, K.hLens.2.2.2.1,
        by simp only [spc1Bs, List.length_take]; omega, by omega,
        fun rc outBs' m3 hout' hrc hm3 hWit => ?_⟩
      · rw [K.hpwsA, K.hcwsA, array64_eq_bytes (K.workPtr + outBytes + (8 : BitVec 64)) spc1Ws'
          (by omega)] at hm2
        change (bytes K.probPtr K.pb ⋆ bytes K.cfgPtr K.cb ⋆ cell64 (K.workPtr + outBytes)
          len' ⋆ bytes (K.workPtr + outBytes + (8 : BitVec 64)) spc1Full ⋆
          array64 (K.workPtr + outBytes + (8 : BitVec 64) + spc1MaxBV) scrWs' ⋆
          (bytes K.workPtr outBs ⋆ Fw ⋆ K.R)) m2 at hm2
        rw [hSpcSp] at hm2; exact sep_cast hm2 (by dsimp only [spc1Bs, spc1Tail]; fperm)
      · obtain ⟨wb', hwb'L, hTake, hDropLen, hDropSpc, hJ3⟩ := hWjoin outBs' len' spc1Full
          scrWs' (by omega) (by rw [hfullL, hspcMaxEq]) (by omega)
        refine hQ rc wb' m3 hwb'L hrc ?_ fun h1 => ?_
        · rw [← hJ3, hSpcSp]; exact sep_cast hm3 (by dsimp only [spc1Bs, spc1Tail]; fperm)
        · have hlenLeMax : len'.toNat ≤ scSpc1MaxBytes K.nBV.toNat
              (min spcMaxBw (2 * mCapBV.toNat + 16)) := by rw [← hspcMaxEq]; exact hlenLe
          refine ⟨len', spc1Bs, by unfold spcOutHdrBytes; omega,
            by rw [show spcOutHdrBytes = 64 from rfl, hDropLen],
            by rw [show spcOutHdrBytes = 64 from rfl]; dsimp only [spc1Bs]
               rw [← hDropSpc, List.take_take, Nat.min_eq_left hlenLeMax],
            by rw [show spcOutHdrBytes = 64 from rfl, hTake]; exact hWit h1⟩
  refine head_wp_call (vs := (K.probPtr, K.cfgPtr, K.workPtr + outBytes + (8 : BitVec 64),
    K.workPtr + outBytes, K.workPtr + outBytes + (8 : BitVec 64) + spc1MaxBV,
    4096 + 3 * K.nBV * (2 * mc + 1) + 8 * K.nBV + 2 * K.pBV + 256, ())) rfl
    (hBuild _ m1 _ X ⟨fun _ => hAfter false 0#64 spc1Ws scrWs m1 rfl rfl (sep_cast hm1 (by fperm)),
      fun _ _ _ _ _ => ?_⟩)
  refine ⟨K.pws, K.cws, spc1Ws, scrWs, 0#64, bytes K.workPtr outBs ⋆ Fw ⋆ K.R,
    sep_cast hm1 (by fperm), hp8, hc8, by rw [hscrWL, hscrCapEq], ?_, hAfter⟩
  dsimp only; rw [hnEq, hpEq, ← hmCapEq]
  exact ⟨hn1, hnM, hp1, hpM, hpLen, hcLen, by rw [hspcWL]; exact Nat.le_refl _⟩

private theorem cond_mcap_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (K : CondCtx) {mCapBV : BitVec 64} {m : Mem 64} {k : Val i64 → Expr Val Cont [i64]}
    (hmCapLe : mCapBV.toNat ≤ 32)
    (hm : (array64 K.probPtr K.pws ⋆ array64 K.cfgPtr K.cws ⋆ bytes K.workPtr K.wb ⋆ K.R) m)
    (hQ : CondPost K.probPtr K.cfgPtr K.workPtr K.pb K.cb K.wb.length K.R Q)
    (hk : ∀ outBytes : BitVec 64, outBytes.toNat = 64 + K.pb.length →
      scCondWorkBytes K.pb.length K.nBV.toNat K.pBV.toNat mCapBV.toNat ≤ K.wb.length →
      wp Γ Q X (k outBytes) m) :
    wp Γ Q X (condMcapSlice K.plen K.workPtr K.wlen K.nBV K.pBV mCapBV k) m := by
  rcases K.hLens with ⟨hpl, _, hwl, hpb60, hwb60, _, _, _⟩
  rcases K.hDims with ⟨_, _, _, hnM, _, hpM, _⟩
  have hErr6 : wp Γ Q X (condErr6 K.workPtr K.wlen) m :=
    wp_cond_err (Or.inl rfl) rfl hwl hwb60 (by rw [← K.hpwsA, ← K.hcwsA]; exact hm) hQ
  unfold bwenMaxDim at hnM hpM
  have h2 : (2 : BitVec 64).toNat = 2 := rfl; have h8 : (8 : BitVec 64).toNat = 8 := rfl
  have h16 : (16 : BitVec 64).toNat = 16 := rfl; have h32 : (32 : BitVec 64).toNat = 32 := rfl
  have h64 : (64 : BitVec 64).toNat = 64 := rfl
  have houtEq : ((64 : BitVec 64) + K.plen).toNat = 64 + K.pb.length := by
    rw [bv64_add_small (by rw [h64, hpl]; omega), h64, hpl]
  unfold condMcapSlice
  sym => fsteps_nogrp; ftactic =>
  refine wp_js (fun (mc1 : BitVec 64) => mc1.toNat = min 32 mCapBV.toNat)
    (fun _ _ => by sym => fsteps_nogrp; all_goals tactic => omega) fun mc1 hmc1 => ?_
  have h2m16 : ((2 : BitVec 64) * mc1 + (16 : BitVec 64)).toNat = 2 * mCapBV.toNat + 16 := by
    have hm2 := bv64_mul_small (a := (2 : BitVec 64)) (b := mc1) (by rw [h2]; omega)
    rw [bv64_add_small (by rw [hm2, h2, h16]; omega), hm2, h2, h16]; omega
  sym => fsteps_nogrp; ftactic =>
  refine wp_js (fun (bm : BitVec 64) => bm.toNat = min spcMaxBw (2 * mCapBV.toNat + 16))
    (fun _ _ => by sym => fsteps_nogrp; all_goals tactic => unfold spcMaxBw; omega)
    fun bm hbm => ?_
  sym => fsteps_nogrp; ftactic =>
  refine wp_js (fun (bc : BitVec 64) => bc.toNat = min spcMaxBw bm.toNat)
    (fun _ _ => by sym => fsteps_nogrp; all_goals tactic => unfold spcMaxBw at *; omega)
    fun bc hbc => ?_
  sym => fsteps_nogrp; ftactic =>
  refine wp_js (fun (mc2 : BitVec 64) => mc2.toNat = min 32 (mc1.toNat + 8)) (fun _ _ => by
    sym => fsteps_nogrp; all_goals tactic =>
      have ha : (mc1 + (8 : BitVec 64)).toNat = mc1.toNat + 8 := by
        have h := bv64_add_small (a := mc1) (b := (8 : BitVec 64)) (by rw [h8]; omega)
        rwa [h8] at h
      simp only [ha] at *; omega) fun mc2 hmc2 => ?_
  sym =>
    fsteps_nogrp
    · tactic => exact hErr6
    · ftactic =>
      refine hk _ houtEq ?_
      unfold scCondWorkBytes spcOutHdrBytes scSpc1MaxBytes spc1HdrBytes scBuildScrF64s; dsimp only
      have hbc64 : bc.toNat ≤ 64 := by unfold spcMaxBw at hbc hbm; omega
      rw [show min 32 mCapBV.toNat = mCapBV.toNat by omega,
        show min spcMaxBw (min spcMaxBw (2 * mCapBV.toNat + 16)) = bc.toNat by
          unfold spcMaxBw at *; omega,
        show min 32 (mCapBV.toNat + 8) = mc2.toNat by omega]
      have hnw1 := Nat.mul_le_mul (by omega : 2 * (bc.toNat + 1) ≤ 130) hnM
      have hnw2 := Nat.mul_le_mul (by omega : 3 * K.nBV.toNat ≤ 3 * 1048576)
        (by omega : 2 * mc2.toNat + 1 ≤ 65)
      have hc : (64 + K.plen.toNat + 8 +
          (64 + 2 * (bc.toNat + 1) * K.nBV.toNat % 2 ^ 64 * 8 + K.nBV.toNat * 8) +
          (4096 + 3 * K.nBV.toNat * ((2 * mc2.toNat + 1) % 2 ^ 64) +
            8 * K.nBV.toNat + 2 * K.pBV.toNat + 256) % 2 ^ 64 * 8) % 2 ^ 64 ≤
          K.wlen.toNat := by assumption
      rw [Nat.mod_eq_of_lt (by omega : 2 * (bc.toNat + 1) * K.nBV.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2 * mc2.toNat + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 4096 + 3 * K.nBV.toNat * (2 * mc2.toNat + 1) +
          8 * K.nBV.toNat + 2 * K.pBV.toNat + 256 < 2 ^ 64),
        hpl, hwl, Nat.mod_eq_of_lt (by omega)] at hc
      omega

private theorem cond_cfg_check_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {nBV mBV : BitVec 64} {mv : Nat} {m : Mem 64} {k : Val i64 → Expr Val Cont [i64]}
    (hn1 : 1 ≤ nBV.toNat) (hm32 : mBV.toNat ≤ 32) (hmvEq : mBV.toNat = mv)
    (hk : ∀ mCapBV : BitVec 64, mCapBV.toNat ≤ 32 →
      mCapBV.toNat = (if mv = 0 then min (if nBV.toNat > 1 then nBV.toNat - 1 else 0) 8
        else min (if nBV.toNat > 1 then nBV.toNat - 1 else 0) mv) →
      wp Γ Q X (k mCapBV) m) :
    wp Γ Q X (condCfgCheckSlice nBV mBV k) m := by
  have h0 : (0 : BitVec 64).toNat = 0 := rfl; have h1 : (1 : BitVec 64).toNat = 1 := rfl
  unfold condCfgCheckSlice
  refine wp_js (fun (mc0 : BitVec 64) => mc0.toNat = if mv = 0 then 8 else mv) (fun _ _ => by
    sym => fsteps_nogrp; all_goals tactic =>
      have h00 : mBV = 0#64 ↔ mv = 0 :=
        ⟨fun h => by rw [← hmvEq, h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [hmvEq, h]; rfl)⟩
      by_cases hm0 : mv = 0
      · rw [ite_eq_left hm0]; first | rfl | exact absurd (h00.mpr hm0) (by assumption)
      · rw [ite_eq_right hm0]; first | exact hmvEq | exact absurd (h00.mp (by assumption)) hm0)
    fun mc0 hmc0 => ?_
  refine wp_js (fun (mCap : BitVec 64) => mCap.toNat ≤ 32 ∧ mCap.toNat =
      if mv = 0 then min (if nBV.toNat > 1 then nBV.toNat - 1 else 0) 8
      else min (if nBV.toNat > 1 then nBV.toNat - 1 else 0) mv) (fun _ _ => by
    sym => fsteps; all_goals tactic =>
      have hsub := bv64_sub_small (a := nBV) (b := (1 : BitVec 64)) (by omega); rw [h1] at hsub
      by_cases hn1' : 1 < nBV.toNat
      · rw [ite_eq_left hn1']; split at hmc0 <;> split <;> omega
      · rw [ite_eq_right hn1']; split at hmc0 <;> split <;> omega)
    fun mCap ⟨hle, heq⟩ => hk mCap hle heq

private theorem cond_cfg_hdr_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (K : CondCtx) {mfl nDarkBV rLenBV : BitVec 64} {m : Mem 64} {k : Expr Val Cont [i64]}
    (hmfl : mfl = K.cws.getD 2 0#64)
    (hndEq : nDarkBV = (K.cws.getD 3 0#64 >>> 24#64) &&& 65535#64)
    (hrlEq : rLenBV = (K.cws.getD 3 0#64 >>> 40#64) &&& 65535#64)
    (hndLe : nDarkBV.toNat ≤ 65535) (hrlLe : rLenBV.toNat ≤ 65535)
    (hm : (array64 K.probPtr K.pws ⋆ array64 K.cfgPtr K.cws ⋆ bytes K.workPtr K.wb ⋆ K.R) m)
    (hQ : CondPost K.probPtr K.cfgPtr K.workPtr K.pb K.cb K.wb.length K.R Q)
    (hk : K.cLenOk → wp Γ Q X k m) :
    wp Γ Q X (condCfgHdrSlice K.cfgPtr K.clen K.workPtr K.wlen K.nBV mfl nDarkBV rLenBV k) m := by
  rcases K.hLens with ⟨_, hcl, hwl, _, hwb60, hcwsL8, _, _⟩
  have hnM := K.hDims.2.2.2.1; unfold bwenMaxDim at hnM
  have hErr2 : wp Γ Q X (condErr2 K.workPtr K.wlen) m :=
    wp_cond_err (Or.inr (Or.inr rfl)) rfl hwl hwb60 (by rw [← K.hpwsA, ← K.hcwsA]; exact hm) hQ
  have hndnBd := Nat.mul_le_mul hnM hndLe
  let cn1 := 8 + if (mfl &&& 16#64) != 0#64 then K.nBV.toNat else 0
  let cn2 := cn1 + if (mfl &&& 32#64) != 0#64 then rLenBV.toNat else 0
  let cn3 := cn2 + if (mfl &&& 64#64) != 0#64 then K.nBV.toNat * nDarkBV.toNat else 0
  let cn4 := cn3 + if (mfl &&& 1024#64) != 0#64 then K.nBV.toNat else 0
  have h64 : (64 : BitVec 64).toNat = 8 * 8 := rfl
  unfold condCfgHdrSlice
  refine wp_js (fun (c1 : BitVec 64) => c1.toNat = 8 * cn1)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · tactic => exact bv64_cneed_step h64 rfl (by omega) (by assumption)
        · tactic => exact bv64_cneed_skip h64 (by assumption))
    fun c1 hc1 => ?_
  refine wp_js (fun (c2 : BitVec 64) => c2.toNat = 8 * cn2)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · tactic => exact hErr2
        · tactic =>
          exact bv64_cneed_step hc1 rfl (by dsimp only [cn1]; split <;> omega) (by assumption)
        · tactic => exact bv64_cneed_skip hc1 (by assumption))
    fun c2 hc2 => ?_
  refine wp_js (fun (c3 : BitVec 64) => c3.toNat = 8 * cn3)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · tactic => exact hErr2
        · tactic =>
          have hndn : (K.nBV * nDarkBV).toNat = K.nBV.toNat * nDarkBV.toNat :=
            bv64_mul_small (by omega)
          exact bv64_cneed_step hc2 hndn (by dsimp only [cn2, cn1]; split <;> split <;> omega)
            (by assumption)
        · tactic => exact bv64_cneed_skip hc2 (by assumption))
    fun c3 hc3 => ?_
  refine wp_js (fun (c4 : BitVec 64) => c4.toNat = 8 * cn4)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · tactic =>
          exact bv64_cneed_step hc3 rfl
            (by dsimp only [cn3, cn2, cn1]; split <;> split <;> split <;> omega) (by assumption)
        · tactic => exact bv64_cneed_skip hc3 (by assumption))
    fun c4 hc4 => ?_
  refine wp_js0 hErr2 fun _ _ => ?_
  sym => fsteps_nogrp; ftactic =>
  have hclEq : K.clen = c4 := by assumption
  refine hk ?_
  have : K.cws.length * 8 = 8 * cn4 := by rw [hcwsL8, ← hcl, hclEq, hc4]
  unfold CondCtx.cLenOk; dsimp only [cn4, cn3, cn2, cn1] at this ⊢
  rw [← hmfl, ← hndEq, ← hrlEq]; omega

private theorem cond_prob_sz_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr wlen nBV pBV ngBV pex : BitVec 64}
    {pb cb wb : List UInt8} {pws cws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hpl : plen.toNat = pb.length) (hcl : clen.toNat = cb.length) (hwl : wlen.toNat = wb.length)
    (hpb60 : pb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hpwsL8 : pws.length * 8 = pb.length) (hcwsL8 : cws.length * 8 = cb.length)
    (hp8 : 8 ≤ pws.length) (hc8 : 8 ≤ cws.length)
    (hpwsA : array64 probPtr pws = bytes probPtr pb) (hcwsA : array64 cfgPtr cws = bytes cfgPtr cb)
    (hnEq : pws.getD 2 0#64 = nBV) (hpEq : pws.getD 3 0#64 = pBV)
    (hpexEq : pex = BitVec.ofNat 64 (bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat))
    (hm : (array64 probPtr pws ⋆ array64 cfgPtr cws ⋆ bytes workPtr wb ⋆ R) m)
    (hQ : CondPost probPtr cfgPtr workPtr pb cb wb.length R Q)
    (hk : ∀ (K : CondCtx) (mfl mBV nDarkBV rLenBV : BitVec 64),
      K.probPtr = probPtr → K.plen = plen → K.cfgPtr = cfgPtr → K.clen = clen →
      K.workPtr = workPtr → K.wlen = wlen → K.nBV = nBV → K.pBV = pBV →
      K.pb = pb → K.cb = cb → K.wb = wb → K.pws = pws → K.cws = cws → K.R = R →
      mfl = cws.getD 2 0#64 → mBV.toNat ≤ 32 → mBV.toNat = (cws.getD 3 0#64 &&& 255#64).toNat →
      nDarkBV = (cws.getD 3 0#64 >>> 24#64) &&& 65535#64 →
      rLenBV = (cws.getD 3 0#64 >>> 40#64) &&& 65535#64 →
      nDarkBV.toNat ≤ 65535 → rLenBV.toNat ≤ 65535 → wp Γ Q X (k mfl mBV nDarkBV rLenBV) m) :
    wp Γ Q X (condProbSzSlice probPtr plen cfgPtr workPtr wlen pex k) m := by
  have hErr1 : wp Γ Q X (condErr1 workPtr wlen) m :=
    wp_cond_err (Or.inr (Or.inl rfl)) rfl hwl hwb60 (by rw [← hpwsA, ← hcwsA]; exact hm) hQ
  have hErr2 : wp Γ Q X (condErr2 workPtr wlen) m :=
    wp_cond_err (Or.inr (Or.inr rfl)) rfl hwl hwb60 (by rw [← hpwsA, ← hcwsA]; exact hm) hQ
  unfold condProbSzSlice
  refine wp_js0 hErr1 fun _ _ => ?_
  sym => fsteps_nogrp; ftactic =>
  have hpexNe0 : pex ≠ 0#64 := by assumption
  have hplenEq : plen = pex := by assumption
  have hszNe : bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat ≠ 0 :=
    fun h0 => hpexNe0 (by rw [hpexEq, h0])
  obtain ⟨hn1, hnM, hp1, hpM, hng⟩ := bwenProb_valid_dims_of_ne_zero hszNe
  have hszLt := bwenProbBytesSize_lt_2_60 nBV.toNat pBV.toNat ngBV.toNat
  have hpbLenEq : pb.length = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat := by
    rw [← hpl, hplenEq, hpexEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpLen : 8 + nBV.toNat * pBV.toNat + nBV.toNat ≤ pws.length := by
    have hsz := bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hng
    rw [hsz] at hpbLenEq; unfold bwenWireHdrBytes at hpbLenEq; split at hpbLenEq <;> omega
  have hgetC2 : cws[2]'(by omega) = cws.getD 2 0#64 := getElem_eq_getD cws 0#64 (by omega) rfl
  have hgetC3 : cws[3]'(by omega) = cws.getD 3 0#64 := getElem_eq_getD cws 0#64 (by omega) rfl
  have h16 : (65535#64 : BitVec 64).toNat = 2 ^ 16 - 1 := rfl
  have hMask16 : ∀ x : BitVec 64, (x &&& 65535#64).toNat ≤ 65535 := fun x => by
    rw [BitVec.toNat_and, h16, Nat.and_two_pow_sub_one_eq_mod]; omega
  refine wp_js0 hErr2 fun _ _ => ?_
  sym => fsteps_nogrp; ftactic =>
  have h255 : (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 := rfl
  have hm32 : (cws[3]'(by omega) &&& 255#64).toNat ≤ 32 := by
    rw [BitVec.toNat_and, h255, Nat.and_two_pow_sub_one_eq_mod]; omega
  exact hk ⟨probPtr, plen, cfgPtr, clen, workPtr, wlen, nBV, pBV, pb, cb, wb, pws, cws, R,
      ⟨hpl, hcl, hwl, hpb60, hwb60, hcwsL8, hp8, hc8⟩, hpwsA, hcwsA,
      ⟨hnEq, hpEq, hn1, hnM, hp1, hpM, hpLen⟩⟩ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hgetC2 hm32
    (by rw [← hgetC3]; rfl) (by rw [← hgetC3]; rfl) (by rw [← hgetC3]; rfl)
    (hMask16 _) (hMask16 _)

private theorem cond_head_eq (a0 a1 a2 a3 a4 a5 : Val i64) :
    bwen_spectral_cond_apply_bytes_body Val Cont (a0, a1, a2, a3, a4, a5, ()) =
      condHeadSlice a0 a1 a2 a3 a4 a5 (condAfterProbSz a0 a1 a2 a3 a4 a5) :=
  (condHeadSlice_eq a0 a1 a2 a3 a4 a5).trans (congrArg (condHeadSlice a0 a1 a2 a3 a4 a5)
    (by funext _ _ _; unfold condAfterProbSz; c0_ast_rfl))
private theorem cond_prob_sz_eq (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Val i64) :
    condAfterProbSz a0 a1 a2 a3 a4 a5 a6 a7 a8 =
      condProbSzSlice a0 a1 a2 a4 a5 a8 (condAfterCfgHdr a0 a1 a2 a3 a4 a5 a6 a7) :=
  (condProbSzSlice_eq a0 a1 a2 a3 a4 a5 a6 a7 a8).trans
    (congrArg (condProbSzSlice a0 a1 a2 a4 a5 a8)
      (by funext _ _ _ _; unfold condAfterCfgHdr; c0_ast_rfl))
private theorem cond_cfg_hdr_eq (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Val i64) :
    condAfterCfgHdr a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =
      condCfgHdrSlice a2 a3 a4 a5 a6 a8 a10 a11 (condAfterCfgCheck a0 a1 a2 a4 a5 a6 a7 a9) :=
  (condCfgHdrSlice_eq a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11).trans
    (congrArg (condCfgHdrSlice a2 a3 a4 a5 a6 a8 a10 a11) (by unfold condAfterCfgCheck; c0_ast_rfl))
private theorem cond_cfg_check_eq (a0 a1 a2 a3 a4 a5 a6 a7 : Val i64) :
    condAfterCfgCheck a0 a1 a2 a3 a4 a5 a6 a7 =
      condCfgCheckSlice a5 a7 (condAfterMcap a0 a1 a2 a3 a4 a5 a6) :=
  (condCfgCheckSlice_eq a0 a1 a2 a3 a4 a5 a6 a7).trans (congrArg (condCfgCheckSlice a5 a7)
    (by funext _; unfold condAfterMcap; c0_ast_rfl))
private theorem cond_mcap_eq (a0 a1 a2 a3 a4 a5 a6 a7 : Val i64) :
    condAfterMcap a0 a1 a2 a3 a4 a5 a6 a7 =
      condMcapSlice a1 a3 a4 a5 a6 a7 (condAfterWlen a0 a1 a2 a3 a4 a5 a6 a7) :=
  (condMcapSlice_eq a0 a1 a2 a3 a4 a5 a6 a7).trans (congrArg (condMcapSlice a1 a3 a4 a5 a6 a7)
    (by funext _; unfold condAfterWlen; c0_ast_rfl))

private theorem cond_head_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hProbSz : Γ.Has "bwen_sc_prob_bytes_size" bwenScProbBytesSizeSpec)
    {probPtr plen cfgPtr clen workPtr wlen : BitVec 64} {m : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hspec : bwenSpectralCondApplyBytesSpec (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) m Q X)
    (hk : ∀ (pb cb wb : List UInt8) (pws cws : List (BitVec 64)) (R : Mem 64 → Prop)
      (nLd pLd ngLd : BitVec 64),
      plen.toNat = pb.length → clen.toNat = cb.length → wlen.toNat = wb.length →
      pb.length < 2 ^ 60 → wb.length < 2 ^ 60 →
      pws.length * 8 = pb.length → cws.length * 8 = cb.length →
      8 ≤ pws.length → 8 ≤ cws.length →
      array64 probPtr pws = bytes probPtr pb → array64 cfgPtr cws = bytes cfgPtr cb →
      pws.getD 2 0#64 = nLd → pws.getD 3 0#64 = pLd →
      (array64 probPtr pws ⋆ array64 cfgPtr cws ⋆ bytes workPtr wb ⋆ R) m →
      CondPost probPtr cfgPtr workPtr pb cb wb.length R Q →
      wp Γ Q X (k nLd pLd (BitVec.ofNat 64 (bwenProbBytesSize nLd.toNat pLd.toNat ngLd.toNat)))
        m) :
    wp Γ Q X (condHeadSlice probPtr plen cfgPtr clen workPtr wlen k) m := by
  obtain ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hpb60, hcb60, hwb60, hQ⟩ := hspec
  unfold condHeadSlice
  refine wp_js0 (wp_cond_err (Or.inl rfl) rfl hwl hwb60 hm hQ) fun _ _ => ?_
  sym => fsteps_nogrp; ftactic =>
  rename_i nLd pLd ngLd
  have hplenMod : pb.length % 8 = 0 := by rw [← hpl]; exact mod8_of_and7_eq_zero (by assumption)
  have hclenMod : cb.length % 8 = 0 := by rw [← hcl]; exact mod8_of_and7_eq_zero (by assumption)
  have h64 : (64 : BitVec 64).toNat = 64 := rfl
  have hpb64 : 64 ≤ pb.length := by
    have h : ¬ plen.toNat < (64 : BitVec 64).toNat := by assumption
    rw [h64, hpl] at h; omega
  have hcb64 : 64 ≤ cb.length := by
    have h : ¬ clen.toNat < (64 : BitVec 64).toNat := by assumption
    rw [h64, hcl] at h; omega
  obtain ⟨pws, hpwsB, hpwsL8, hpwsA⟩ := bytes_mod8_to_array64 (p := probPtr) hplenMod hpb60
  obtain ⟨cws, hcwsB, hcwsL8, hcwsA⟩ := bytes_mod8_to_array64 (p := cfgPtr) hclenMod hcb60
  have hld : ∀ k, k < 8 →
      BitVec.ofInt 64 (Int.ofBytes ((pb.drop (8 * k)).take 8)) = pws.getD k 0#64 :=
    fun k hk => by rw [← hpwsB]; exact bytes64_ofBytes_take8 pws k (by omega)
  have hnEq : nLd = pws.getD 2 0#64 := hld 2 (by omega)
  have hpEq : pLd = pws.getD 3 0#64 := hld 3 (by omega)
  clear_value nLd pLd ngLd
  have hmArr : (array64 probPtr pws ⋆ array64 cfgPtr cws ⋆ bytes workPtr wb ⋆ R) m := by
    rw [hpwsA, hcwsA]; exact hm
  refine head_wp_call (vs := (nLd, pLd, ngLd, ())) rfl (hProbSz _ m _ X ?_)
  exact hk pb cb wb pws cws R nLd pLd ngLd hpl hcl hwl hpb60 hwb60 hpwsL8 hcwsL8
    (by omega) (by omega) hpwsA hcwsA hnEq.symm hpEq.symm hmArr hQ

public theorem bwen_spectral_cond_apply_bytes_wp (Γ : Env)
    (hProbSz : Γ.Has "bwen_sc_prob_bytes_size" bwenScProbBytesSizeSpec)
    (hBuild : Γ.Has "bwen_spectral_build_banded_L" bwenSpectralBuildBandedLSpec)
    (hApply : Γ.Has "bwen_spectral_apply_banded_bytes" bwenSpectralApplyBandedBytesSpec) :
    ∀ xs m Q X, bwenSpectralCondApplyBytesSpec xs m Q X →
      Func.wp Γ bwen_spectral_cond_apply_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, cfgPtr, clen, workPtr, wlen, ⟨⟩⟩ m Q X hspec
  change wp Γ Q X (bwen_spectral_cond_apply_bytes_body Val Cont
    (probPtr, plen, cfgPtr, clen, workPtr, wlen, ())) m
  rw [cond_head_eq]
  refine cond_head_slice_wp hProbSz hspec
    fun pb cb wb pws cws R nLd pLd ngLd hpl hcl hwl hpb60 hwb60 hpwsL8 hcwsL8 hp8 hc8 hpwsA hcwsA
      hnEq hpEq hmArr hQ => ?_
  rw [cond_prob_sz_eq]
  refine cond_prob_sz_slice_wp hpl hcl hwl hpb60 hwb60 hpwsL8 hcwsL8 hp8 hc8 hpwsA hcwsA hnEq hpEq
    rfl hmArr hQ
    fun K mfl mBV nDarkBV rLenBV h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      hmfl hm32 hmvEq hndEq hrlEq hndLe hrlLe => ?_
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  rw [cond_cfg_hdr_eq]
  refine cond_cfg_hdr_slice_wp K hmfl hndEq hrlEq hndLe hrlLe hmArr hQ fun hcLen => ?_
  rw [cond_cfg_check_eq]
  refine cond_cfg_check_slice_wp K.hDims.2.2.1 hm32 hmvEq fun mCapBV hmCapLe hmCapEq => ?_
  rw [cond_mcap_eq]
  exact cond_mcap_slice_wp K hmCapLe hmArr hQ fun outBytes houtEq hworkFit =>
    cond_after_wlen_wp hBuild hApply K hmCapLe hmCapEq hcLen houtEq hworkFit hmArr hQ

#assert_std3 bwen_spectral_cond_apply_bytes_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.CondEntry
