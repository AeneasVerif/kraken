/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import Init.Data.Rat.Lemmas
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.Compositional`: End-to-End Compositional Transfer (`[ArchimedeanField R]`)

Provides the self-contained arch-free byte-witness chaining theorems (`<= std3`, `0` sorry)
combining our verified spectral conditioner (`BwenSpectralApplyWitness` /
`BwenSpectralCondWitness`) with our unchanged verified downstream checkers:

1. **`spectral_cond_dual_shard_e2e_archimedean`**: Chains `bwen_spectral_apply_banded_bytes`
   (`rc = 1`, emitting conditioned `BWN1` problem `Ptilde` with certified `iv64.h` error bounds
   `εChol, εX, εY` for `S.normalMat`) into `bwen_dual_shard_check_single_bytes` (`rc = 1`,
   certifying `βHat` within `tol` on `Ptilde`) → certifies `(ofRat tol + ofRat 2 * δHalf)`-global
   optimality on the ORIGINAL multi-derivative spectral objective `unifiedMultiSpectralObjR P S`
   over EVERY `[ArchimedeanField R]`!
2. **`spectral_cond_l0c1_rashomon_e2e_archimedean`**: Chains `bwen_spectral_apply_banded_bytes`
   into `bwen_l0_card_check_bytes` (`rc = 1`, certifying a Top-`M` Rashomon pool on `Ptilde`) →
   certifies `(ofRat tol + ofRat 2 * δHalf)`-Top-`M` Rashomon global & per-support optimality on
   `unifiedL0MultiObjR P lam0 S` over EVERY `[ArchimedeanField R]`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Compositional

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open ArchimedeanField

universe u

/-! ## 1. Private Archimedean Lifting & Byte-Injection Helpers -/

private theorem sc_bytes64_inj {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) :
    xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

private theorem sc_lt_of_le_lt {R : Type u} [ArchimedeanField R] {a b c : R}
    (h1 : a ≤ b) (h2 : b < c) : a < c :=
  lt_iff_le_not_le.mpr ⟨le_trans h1 (le_of_lt h2), fun hca =>
    (lt_iff_le_not_le.mp h2).2 (le_trans hca h1)⟩

private theorem sc_add_lt_add_right {R : Type u} [ArchimedeanField R] {a b : R}
    (h : a < b) (c : R) : a + c < b + c :=
  lt_iff_le_not_le.mpr ⟨add_le_add_right (le_of_lt h) c, fun hba =>
    (lt_iff_le_not_le.mp h).2 (le_of_add_le_add_right hba)⟩

private theorem sc_lift_unified_opt_R {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    {βOut : RVec P.p} {sOut : Fin P.effNg → Rat} {tol : Rat}
    (hβ : P.BoxFeas βOut) (hs : P.NormBounds βOut sOut)
    (hgap : ∀ (γ : RVec P.p) (sγ : Fin P.effNg → Rat),
      P.BoxFeas γ → P.NormBounds γ sγ → P.unifiedObj βOut sOut - P.unifiedObj γ sγ ≤ tol) :
    let βR : Fin P.p → R := fun j => ofRat (βOut j)
    let sR : Fin P.effNg → R := fun g => ofRat (sOut g)
    P.BoxFeasR βR ∧ P.NormBoundsR βR sR ∧
    (∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R), P.BoxFeasR β' → P.NormBoundsR β' s' →
      P.objR βR sR - P.objR β' s' ≤ ofRat tol) := by
  refine ⟨(P.boxFeasR_ofRat_iff βOut).mpr hβ, (P.normBoundsR_ofRat_iff βOut sOut).mpr hs,
    fun β' s' hβ' hs' => ?_⟩
  have hlift := P.lift_rat_opt_to_archimedean (R := R)
    (bound := P.unifiedObj βOut sOut - tol)
    (fun γ sγ hγ hsγ => by have := hgap γ sγ hγ hsγ; grind) β' s' hβ' hs'
  rw [ofRat_sub, ← P.objR_ofRat] at hlift
  have h1 := add_le_add_right hlift (ofRat (R := R) tol)
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  have h2 := add_le_add_right h1 (-P.objR β' s')
  rw [← sub_eq_add_neg, add_comm (P.objR β' s'), add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

/-- Convert an `L0C1ValidProb` finite-box `UnifiedProb` into an exact `L0BwenProb`. -/
@[expose] public def scL0c1ToL0BwenProb (P : UnifiedProb) (lam0 : RVec P.p)
    {flags : BitVec 64} {nComps : Nat} {compId : Fin P.p → Nat}
    (hl0 : L0C1ValidProb P lam0 flags nComps compId)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j) :
    L0BwenProb P.n P.p where
  toBwenProblem := P.toBwenProblem loVal hiVal hlo hhi hcurv
  lam0 := lam0
  hlam0 := fun j => (hl0.2.2.2.1 j).2.2
  hzero := fun j => by
    have ⟨h1, h2, _⟩ := hl0.2.2.2.1 j
    rw [hlo j] at h1; rw [hhi j] at h2
    exact ⟨h1, h2⟩

/-- `[ArchimedeanField R]` `L0C1` feasibility predicate directly on `UnifiedProb` (combining box,
cardinality `.atMost K`/`.exact K`, optional `MinEffectFeasR`, and optional `COMP_DISTINCT`). -/
@[expose] public def ScL0C1FeasR {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (flags : BitVec 64) (K : Nat) (dmin : Rat)
    (compId : Fin P.p → Nat) (β : Fin P.p → R) : Prop :=
  P.BoxFeasR β ∧
  CardFeasR (l0c1CardMode flags K) β ∧
  (l0c1HasMinEff flags = true → MinEffectFeasR dmin β) ∧
  (l0c1HasCompDist flags = true →
    ∀ j₁ j₂ : Fin P.p, j₁ ≠ j₂ → compId j₁ = compId j₂ → β j₁ = 0 ∨ β j₂ = 0)

private theorem sc_cardFeas_of_eq {R : Type u} [ArchimedeanField R]
    {p : Nat} {mode : CardMode} {q : RVec p} {β : Fin p → R}
    (hcard : CardFeasR mode β) (heq : supportCount q = supportSizeR β) :
    CardFeas mode q := by
  cases mode with
  | atMost _ => unfold CardFeas; unfold CardFeasR at hcard; omega
  | exact _ => unfold CardFeas; unfold CardFeasR at hcard; omega

private theorem sc_unifiedL0ObjR_eq_l0Bwen {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (lam0 : RVec P.p) {flags : BitVec 64} {nComps : Nat}
    {compId : Fin P.p → Nat} (hl0 : L0C1ValidProb P lam0 flags nComps compId)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (β : Fin P.p → R) :
    Spectral.unifiedL0ObjR P lam0 β =
      (scL0c1ToL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv).objR β := by
  rw [L0BwenProb.objR_eq_bwen_add_l0]
  unfold Spectral.unifiedL0ObjR BwenProblem.objR scL0c1ToL0BwenProb UnifiedProb.toBwenProblem
  dsimp only
  rw [add_assoc]
  congr 1
  · rw [← finSumR_add]
    refine finSumR_congr fun j => ?_
    unfold UnifiedProb.penCoordR BwenProblem.penCoordR
    rw [add_comm]

private theorem sc_boxFeasR_toBwen {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (β : Fin P.p → R) :
    (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeasR β ↔ P.BoxFeasR β := by
  constructor
  · intro h j
    have hj := h j
    unfold UnifiedProb.toBwenProblem at hj
    dsimp only at hj
    rw [hlo j, hhi j]; exact hj
  · intro h j
    have hj := h j
    rw [hlo j, hhi j] at hj
    exact hj

private theorem sc_sameRegAndBox_boxFeasR {R : Type u} [ArchimedeanField R]
    {P Ptilde : UnifiedProb} (h : SameRegAndBox P Ptilde) (β : Fin P.p → R) :
    Ptilde.BoxFeasR (fun j => β ⟨j.val, by have := h.hp; omega⟩) ↔ P.BoxFeasR β := by
  have hp := h.hp
  constructor
  · intro hF j
    have hj := hF ⟨j.val, by omega⟩
    rw [h.hlo j, h.hhi j] at hj; exact hj
  · intro hF j
    have hj := hF ⟨j.val, by omega⟩
    rw [h.hlo ⟨j.val, by omega⟩, h.hhi ⟨j.val, by omega⟩]; exact hj

private theorem sc_sameRegAndBox_normBoundsR {R : Type u} [ArchimedeanField R]
    {P Ptilde : UnifiedProb} (h : SameRegAndBox P Ptilde)
    (β : Fin P.p → R) (s : Fin P.effNg → R) :
    Ptilde.NormBoundsR (fun j => β ⟨j.val, by have := h.hp; omega⟩)
        (fun g => s ⟨g.val, by
          dsimp only [UnifiedProb.effNg] at g ⊢; rw [← h.hng]; exact g.isLt⟩) ↔
      P.NormBoundsR β s := by
  have hp := h.hp; have hng := h.hng
  have hcastSum : ∀ (a b : Nat),
      rangeSumR a b (fun j : Fin Ptilde.p => sqR (β ⟨j.val, by omega⟩)) =
      rangeSumR a b (fun j : Fin P.p => sqR (β j)) := fun a b => by
    unfold rangeSumR
    have h1 : ∀ (n1 n2 : Nat) (hn : n1 = n2) (f : Fin n1 → R) (g : Fin n2 → R),
        (∀ i (hi : i < n1), f ⟨i, hi⟩ = g ⟨i, hn ▸ hi⟩) →
        finSumR (fun j : Fin n1 => if a ≤ j.val ∧ j.val < b then f j else 0) =
          finSumR (fun j : Fin n2 => if a ≤ j.val ∧ j.val < b then g j else 0) := by
      intro n1 n2 hn f g hfg; subst hn; exact finSumR_congr fun j => by rw [hfg j.val j.isLt]
    exact h1 Ptilde.p P.p hp _ _ fun i hi => rfl
  constructor
  · intro hN g
    have hge : g.val < Ptilde.effNg := by
      dsimp only [UnifiedProb.effNg] at g ⊢; rw [hng]; exact g.isLt
    have hg := hN ⟨g.val, hge⟩
    dsimp only at hg ⊢
    unfold UnifiedProb.g0 UnifiedProb.g1 at hg ⊢
    have hp0 : Ptilde.gPtr (⟨g.val, hge⟩ : Fin Ptilde.effNg).castSucc = P.gPtr g.castSucc :=
      h.hgPtr g.castSucc
    have hp1 : Ptilde.gPtr (⟨g.val, hge⟩ : Fin Ptilde.effNg).succ = P.gPtr g.succ :=
      h.hgPtr g.succ
    rw [hp0, hp1, hcastSum] at hg
    exact hg
  · intro hN g
    have hge : g.val < P.effNg := by
      dsimp only [UnifiedProb.effNg] at g ⊢; rw [← hng]; exact g.isLt
    have hg := hN ⟨g.val, hge⟩
    dsimp only at hg ⊢
    unfold UnifiedProb.g0 UnifiedProb.g1 at hg ⊢
    have hp0 : Ptilde.gPtr g.castSucc = P.gPtr (⟨g.val, hge⟩ : Fin P.effNg).castSucc :=
      h.hgPtr (⟨g.val, hge⟩ : Fin P.effNg).castSucc
    have hp1 : Ptilde.gPtr g.succ = P.gPtr (⟨g.val, hge⟩ : Fin P.effNg).succ :=
      h.hgPtr (⟨g.val, hge⟩ : Fin P.effNg).succ
    rw [hp0, hp1, hcastSum]
    exact hg

private theorem sc_sameRegAndBox_l0FeasR {R : Type u} [ArchimedeanField R]
    {P Ptilde : UnifiedProb} (hsame : SameRegAndBox P Ptilde)
    (flags : BitVec 64) (K : Nat) (dmin : Rat) (compId : Fin P.p → Nat) (β : Fin P.p → R) :
    ScL0C1FeasR Ptilde flags K dmin (fun j => compId ⟨j.val, by have := hsame.hp; omega⟩)
        (fun j => β ⟨j.val, by have := hsame.hp; omega⟩) ↔
      ScL0C1FeasR P flags K dmin compId β := by
  have hp := hsame.hp
  have hSuppEq : supportSizeR (fun j : Fin Ptilde.p => β ⟨j.val, by omega⟩) = supportSizeR β := by
    unfold supportSizeR
    have hcard : ∀ (n1 n2 : Nat) (h : n1 = n2) (f : Fin n1 → R) (g : Fin n2 → R),
        (∀ i (hi : i < n1), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) →
        finCount (fun j : Fin n1 => open Classical in if f j = 0 then false else true) =
          finCount (fun j : Fin n2 => open Classical in if g j = 0 then false else true) := by
      intro n1 n2 h f g hfg; subst h
      congr 1; funext j; rw [hfg j.val j.isLt]
    exact hcard Ptilde.p P.p hp (fun j => β ⟨j.val, by omega⟩) β (fun i hi => rfl)
  constructor
  · intro ⟨hB, hC, hM, hCD⟩
    refine ⟨(sc_sameRegAndBox_boxFeasR hsame β).mp hB, ?_, ?_, ?_⟩
    · cases hm : l0c1CardMode flags K <;> rw [hm] at hC <;>
        unfold CardFeasR at hC ⊢ <;> omega
    · intro hmf j; exact hM hmf ⟨j.val, by omega⟩
    · intro hcd j₁ j₂ hne hcid
      exact hCD hcd ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩
        (fun heq => hne (Fin.ext (show j₁.val = j₂.val from by
          have := congrArg Fin.val heq; simpa using this))) hcid
  · intro ⟨hB, hC, hM, hCD⟩
    refine ⟨(sc_sameRegAndBox_boxFeasR hsame β).mpr hB, ?_, ?_, ?_⟩
    · cases hm : l0c1CardMode flags K <;> rw [hm] at hC <;>
        unfold CardFeasR at hC ⊢ <;> omega
    · intro hmf j; exact hM hmf ⟨j.val, by omega⟩
    · intro hcd j₁ j₂ hne hcid
      exact hCD hcd ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩
        (fun heq => hne (Fin.ext (show j₁.val = j₂.val from by
          have := congrArg Fin.val heq; simpa using this))) hcid

private theorem sc_fit_err_of_apply {R : Type u} [ArchimedeanField R]
    {P Ptilde : UnifiedProb} (hN : Ptilde.n = P.n) (hsame : SameRegAndBox P Ptilde)
    {b : Nat} {lws wws mws : List (BitVec 64)} {cflags cholHiBit axHiBit ayHiBit : BitVec 64}
    (S : SpectralStack P.n)
    (hM : decodeSymBandMat P.n b mws = S.normalMat)
    (hNoW : spcHasWeights cflags = false)
    (hCholNN : 0 ≤ f64ValRat cholHiBit) (hAxNN : 0 ≤ f64ValRat axHiBit)
    (hAyNN : 0 ≤ f64ValRat ayHiBit)
    (hChol : frobSq (matSub (decodeLowerBand P.n b lws).gram (decodeSymBandMat P.n b mws)) ≤
      ratSq (f64ValRat cholHiBit))
    (hErrX : frobSq (matSub
      (fun i j => Ptilde.X ⟨i.val, by omega⟩ ⟨j.val, by have := hsame.hp; omega⟩)
      (matMul (matTranspose (decodeLowerBand P.n b lws).toMat)
        (matMul (diagMat (decodeDiagWeights P.n (spcHasWeights cflags) wws)) P.X))) ≤
      ratSq (f64ValRat axHiBit))
    (hErrY : normSq (vecSub (fun i => Ptilde.y ⟨i.val, by omega⟩)
      ((decodeLowerBand P.n b lws).applyLTDiag
        (decodeDiagWeights P.n (spcHasWeights cflags) wws) P.y)) ≤
      ratSq (f64ValRat ayHiBit))
    {Rr RL Rβ : R} (hRr : 0 ≤ Rr) (hRL : 0 ≤ RL) (hRβ : 0 ≤ Rβ)
    (β : Fin P.p → R)
    (hNormβ : normSqR β ≤ sqR Rβ)
    (hNormR : normSqR (P.resR β) ≤ sqR Rr)
    (hNormLr : normSqR ((decodeLowerBand P.n b lws).applyLTR (P.resR β)) ≤ sqR RL) :
    let δApp : R := ofRat (f64ValRat ayHiBit) + ofRat (f64ValRat axHiBit) * Rβ
    let δHalf : R := δApp * RL + ofRat (1 / 2) * sqR δApp +
      ofRat (1 / 2) * (ofRat (f64ValRat cholHiBit) * sqR Rr)
    absR (ofRat (1 / 2) * normSqR (Ptilde.resR (fun j => β ⟨j.val, by have := hsame.hp; omega⟩)) -
      S.multiFitR (P.resR β)) ≤ δHalf := by
  let L := decodeLowerBand P.n b lws
  let w := decodeDiagWeights P.n (spcHasWeights cflags) wws
  have hw1 : ∀ i : Fin P.n, w i = 1 := fun i => by
    dsimp only [w]; unfold decodeDiagWeights; rw [hNoW]; rfl
  have hwrEq : (fun i : Fin P.n => ofRat (R := R) (w i) * P.resR β i) = P.resR β := by
    funext i; rw [hw1 i]; exact one_mul (P.resR β i)
  have hLwrEq : L.applyLTDiagR w (P.resR β) = L.applyLTR (P.resR β) := by
    unfold LowerBand.applyLTDiagR; rw [hwrEq]
  have hResPt : normSqR (Ptilde.resR (fun j => β ⟨j.val, by have := hsame.hp; omega⟩)) =
      normSqR (fun i : Fin P.n =>
        ofRat (Ptilde.y ⟨i.val, by omega⟩) -
          finSumR (fun j : Fin P.p =>
            ofRat (Ptilde.X ⟨i.val, by omega⟩ ⟨j.val, by have := hsame.hp; omega⟩) * β j)) := by
    unfold normSqR UnifiedProb.resR
    have hCast : ∀ (n1 n2 : Nat) (hn : n1 = n2) (f : Fin n1 → R) (g : Fin n2 → R),
        (∀ i (hi : i < n1), f ⟨i, hi⟩ = g ⟨i, hn ▸ hi⟩) → finSumR f = finSumR g := by
      intro n1 n2 hn f g hfg; subst hn; exact finSumR_congr fun i => hfg i.val i.isLt
    refine hCast Ptilde.n P.n hN _ _ fun i hi => ?_
    congr 1; congr 1
    exact hCast Ptilde.p P.p hsame.hp _ _ fun j hj => rfl
  have hResEq : (fun i : Fin P.n =>
      ofRat (R := R) (P.y i) - finSumR (fun j : Fin P.p => ofRat (P.X i j) * β j)) = P.resR β :=
    funext fun _ => rfl
  have hWrRaw : (fun i : Fin P.n => ofRat (R := R) (w i) *
      (ofRat (P.y i) - finSumR (fun j : Fin P.p => ofRat (P.X i j) * β j))) = P.resR β := by
    funext i; rw [hw1 i]; exact one_mul (P.resR β i)
  have hbr := spectral_cond_frob_err_to_deltaR (R := R) L S.normalMat w P.X
    (fun i j => Ptilde.X ⟨i.val, by omega⟩ ⟨j.val, by have := hsame.hp; omega⟩)
    P.y (fun i => Ptilde.y ⟨i.val, by omega⟩)
    hCholNN hAxNN hAyNN hRr hRL hRβ (hM ▸ hChol) hErrX hErrY β hNormβ
    (by dsimp only; rw [hWrRaw]; exact hNormR)
    (by dsimp only; rw [hResEq, hLwrEq]; exact hNormLr)
  rw [hResPt, S.multiFitR_eq_half_quadFormR]
  dsimp only at hbr
  rw [hWrRaw] at hbr; exact hbr

/-! ## 2. End-to-End Compositional `SpectralCond` → `DualShard` (`[ArchimedeanField R]`) -/

/-- **End-to-End Compositional `SpectralCond` → `DualShard` Theorem (`<= std3`,
`[ArchimedeanField R]`):**
Chaining a certified `bwen_spectral_apply_banded_bytes` output (`BwenSpectralApplyWitness pb cb
wbSc`, with `HAS_NORMAL` verifying `L L^T ≈ S.normalMat` and `HAS_WEIGHTS = false`, i.e. any
diagonal noise weighting folded into `S`) into a certified `bwen_dual_shard_check_single_bytes`
output (`BwenDsSingleWitness`) on the emitted `BWN1` payload `(wbSc.drop 64).take pb.length`
directly certifies `(ofRat tol + ofRat 2 * δHalf)`-global optimality on the ORIGINAL
multi-derivative spectral objective `unifiedMultiSpectralObjR P S` over EVERY
`[ArchimedeanField R]`! -/
public theorem spectral_cond_dual_shard_e2e_archimedean {R : Type u} [ArchimedeanField R]
    {pb cb wbSc certBs wbDs : List UInt8}
    {pws cws dsCws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = pb) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = cb) (hdsBytes : bytes64 dsCws = certBs)
    (hSc : BwenSpectralApplyWitness pb cb wbSc)
    (hDs : BwenDsSingleWitness ((wbSc.drop spcOutHdrBytes).take pb.length) certBs wbDs)
    (S : SpectralStack P.n)
    (hHasM : spcHasNormalM (cws.getD 4 0#64) = true)
    (hNoW : spcHasWeights (cws.getD 4 0#64) = false)
    (hM :
      let b := (cws.getD 3 0#64).toNat
      let offM := 8 + (b + 1) * P.n
      decodeSymBandMat P.n b ((cws.drop offM).take ((b + 1) * P.n)) = S.normalMat)
    {Rr RL Rβ : R} (hRr : 0 ≤ Rr) (hRL : 0 ≤ RL) (hRβ : 0 ≤ Rβ)
    (hBounds :
      let b := (cws.getD 3 0#64).toNat
      let L := decodeLowerBand P.n b ((cws.drop 8).take ((b + 1) * P.n))
      ∀ β : Fin P.p → R, P.BoxFeasR β →
        normSqR β ≤ sqR Rβ ∧ normSqR (P.resR β) ≤ sqR Rr ∧
        normSqR (L.applyLTR (P.resR β)) ≤ sqR RL) :
    ∃ (ows : List (BitVec 64)) (sHatR : Fin P.effNg → R),
      bytes64 ows = wbSc.take spcOutHdrBytes ∧ ows.length = 8 ∧
      let εChol : Rat := f64ValRat (ows.getD 1 0#64)
      let εX : Rat := f64ValRat (ows.getD 2 0#64)
      let εY : Rat := f64ValRat (ows.getD 3 0#64)
      let tol : Rat := f64ValRat (dsCws.getD 0 0#64)
      let βHatR : Fin P.p → R :=
        fun j => ofRat (f64ValRat (((dsCws.drop 2).take P.p).getD j.val 0#64))
      let δApp : R := ofRat εY + ofRat εX * Rβ
      let δHalf : R :=
        δApp * RL + ofRat (1 / 2) * sqR δApp + ofRat (1 / 2) * (ofRat εChol * sqR Rr)
      P.BoxFeasR βHatR ∧ P.NormBoundsR βHatR sHatR ∧
      ∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R), P.BoxFeasR β' → P.NormBoundsR β' s' →
        unifiedMultiSpectralObjR P S βHatR sHatR - unifiedMultiSpectralObjR P S β' s' ≤
          ofRat tol + ofRat 2 * δHalf := by
  obtain ⟨pws', cws', ows, outPws, P', Ptilde, hN, hsame, b, cflags, capBit, tolBit,
    cholHiBit, axHiBit, ayHiBit, maxRowBit, lws, wws, mws,
    hpB', hcB', howsB, houtB, _, hdecP', hdecPt, _, _, _, _, hbW, _, _, hflW, _, _, _, _,
    hlwsEq, _, _, _, _, hmwsInfo, howL, _, how1, how2, how3, _, _, _, _,
    _, hCholNN, _, hAxNN, _, hAyNN, _, _, _, hCholOk, hErrX, hErrY, _, _⟩ := hSc
  have hpEq : pws' = pws := sc_bytes64_inj (hpB'.trans hpBytes.symm)
  subst hpEq
  rw [hdecP, Option.some.injEq] at hdecP'; subst hdecP'
  have hcEq : cws' = cws := sc_bytes64_inj (hcB'.trans hcBytes.symm)
  subst hcEq
  have hflEq : cflags = cws'.getD 4 0#64 := hflW.symm
  have hbEq : b = (cws'.getD 3 0#64).toNat := hbW.symm
  subst hflEq; subst hbEq
  obtain ⟨dsPws, dsCws', _, Pds, _, hdsPB, hdecPds, hdsCB, _, _, _, _, _, _, _, _, hCertW⟩ := hDs
  have hOutEq : dsPws = outPws := sc_bytes64_inj (hdsPB.trans houtB.symm)
  subst hOutEq
  rw [hdecPt, Option.some.injEq] at hdecPds; subst hdecPds
  have hdsCEq : dsCws' = dsCws := sc_bytes64_inj (hdsCB.trans hdsBytes.symm)
  subst hdsCEq
  obtain ⟨sβ, hβ, hsβ, hgap⟩ := hCertW.unified_opt_gap
  have hLift := sc_lift_unified_opt_R (R := R) (tol := f64ValRat (dsCws'.getD 0 0#64))
    Ptilde hβ hsβ (fun γ sγ hγ hsγ => let ⟨h1, h2⟩ := hgap γ sγ hγ hsγ; Rat.le_trans h1 h2)
  have hmwsEq : mws = (cws'.drop (8 + ((cws'.getD 3 0#64).toNat + 1) * P.n)).take
      (((cws'.getD 3 0#64).toNat + 1) * P.n) := by
    have h1 := (hmwsInfo hHasM).1
    rw [hNoW] at h1; simpa using h1
  have hMEq : decodeSymBandMat P.n (cws'.getD 3 0#64).toNat mws = S.normalMat := by
    rw [hmwsEq]; exact hM
  obtain ⟨_, _, _, hChol, _⟩ := hCholOk hHasM
  let βHatR : Fin P.p → R :=
    fun j => ofRat (f64ValRat (((dsCws'.drop 2).take P.p).getD j.val 0#64))
  let sHatR : Fin P.effNg → R :=
    fun g => ofRat (sβ ⟨g.val, by
      dsimp only [UnifiedProb.effNg] at g ⊢; rw [hsame.hng]; exact g.isLt⟩)
  have hβCast : (fun j : Fin Ptilde.p => βHatR ⟨j.val, by have := hsame.hp; omega⟩) =
      (fun j : Fin Ptilde.p =>
        ofRat (f64ValRat (((dsCws'.drop 2).take Ptilde.p).getD j.val 0#64))) := by
    funext j; dsimp only [βHatR]
    have ht : (dsCws'.drop 2).take P.p = (dsCws'.drop 2).take Ptilde.p := by rw [hsame.hp]
    rw [ht]
  have hsCast : (fun g : Fin Ptilde.effNg =>
      sHatR ⟨g.val, by dsimp only [UnifiedProb.effNg] at g ⊢; rw [← hsame.hng]; exact g.isLt⟩) =
      (fun g : Fin Ptilde.effNg => ofRat (sβ g)) := by
    funext g; rfl
  have hβFeasP : P.BoxFeasR βHatR :=
    (sc_sameRegAndBox_boxFeasR hsame βHatR).mp (by rw [hβCast]; exact hLift.1)
  have hsNormP : P.NormBoundsR βHatR sHatR :=
    (sc_sameRegAndBox_normBoundsR hsame βHatR sHatR).mp (by rw [hβCast, hsCast]; exact hLift.2.1)
  refine ⟨ows, sHatR, howsB, howL, hβFeasP, hsNormP, ?_⟩
  rw [how1, how2, how3]
  refine spectral_cond_unified_opt_transferR (R := R) P Ptilde S hsame
    (fun β' s' hβ' hs' => by rw [hβCast, hsCast]; exact hLift.2.2 β' s' hβ' hs')
    (fun β hβ => ?_) hβFeasP
  obtain ⟨hNβ, hNR, hNLr⟩ := hBounds β hβ
  have hNLr' : normSqR ((decodeLowerBand P.n (cws'.getD 3 0#64).toNat lws).applyLTR (P.resR β)) ≤
      sqR RL := by rw [hlwsEq]; exact hNLr
  exact sc_fit_err_of_apply hN hsame S hMEq hNoW hCholNN hAxNN hAyNN hChol hErrX hErrY
    hRr hRL hRβ β hNβ hNR hNLr'

/-! ## 3. End-to-End Compositional `SpectralCond` → `L0C1` Rashomon (`[ArchimedeanField R]`) -/

/-- **End-to-End Compositional `SpectralCond` → `L0C1` Top-`M` Rashomon Theorem (`<= std3`,
`[ArchimedeanField R]`):**
Chaining a certified `bwen_spectral_apply_banded_bytes` output (`BwenSpectralApplyWitness`) into
a certified `bwen_l0_card_check_bytes` output (`BwenL0CardCheckerBytesWitness`) on the emitted
`BWN1` payload directly certifies `(ofRat tol + ofRat 2 * δHalf)`-Top-`M` Rashomon global &
per-support optimality on `unifiedL0MultiObjR P lam0 S` over EVERY `[ArchimedeanField R]`! -/
public theorem spectral_cond_l0c1_rashomon_e2e_archimedean {R : Type u} [ArchimedeanField R]
    {pb cb wbSc l0CertBs wbL0 : List UInt8}
    {pws cws l0Cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = pb) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = cb) (hl0Bytes : bytes64 l0Cws = l0CertBs)
    (hpoolM : poolM = l0c1PoolM (l0Cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (l0Cws.getD 3 0#64) = false)
    (hSc : BwenSpectralApplyWitness pb cb wbSc)
    (hL0 : BwenL0CardCheckerBytesWitness ((wbSc.drop spcOutHdrBytes).take pb.length) l0CertBs wbL0)
    (S : SpectralStack P.n)
    (hHasM : spcHasNormalM (cws.getD 4 0#64) = true)
    (hNoW : spcHasWeights (cws.getD 4 0#64) = false)
    (hM :
      let b := (cws.getD 3 0#64).toNat
      let offM := 8 + (b + 1) * P.n
      decodeSymBandMat P.n b ((cws.drop offM).take ((b + 1) * P.n)) = S.normalMat)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurvPt : ∀ (outPws : List (BitVec 64)) (Ptilde : UnifiedProb),
      bytes64 outPws = (wbSc.drop spcOutHdrBytes).take pb.length →
      decodeProbWords outPws = some Ptilde →
      ∀ j : Fin Ptilde.p, 0 < finSum (fun i => ratSq (Ptilde.X i j)) + Ptilde.rho j)
    {Rr RL Rβ : R} (hRr : 0 ≤ Rr) (hRL : 0 ≤ RL) (hRβ : 0 ≤ Rβ)
    (hBounds :
      let b := (cws.getD 3 0#64).toNat
      let L := decodeLowerBand P.n b ((cws.drop 8).take ((b + 1) * P.n))
      let flagsBit := l0Cws.getD 3 0#64
      let kBit := l0Cws.getD 4 0#64
      let dminBit := l0Cws.getD 5 0#64
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (l0Cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
        else 0
      ∀ β : Fin P.p → R, ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
        normSqR β ≤ sqR Rβ ∧ normSqR (P.resR β) ≤ sqR Rr ∧
        normSqR (L.applyLTR (P.resR β)) ≤ sqR RL) :
    ∃ (ows pHiWs pBetaWs : List (BitVec 64)) (poolLen : Nat),
      bytes64 ows = wbSc.take spcOutHdrBytes ∧ ows.length = 8 ∧
      bytes64 pHiWs = (wbL0.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (wbL0.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧
      let εChol : Rat := f64ValRat (ows.getD 1 0#64)
      let εX : Rat := f64ValRat (ows.getD 2 0#64)
      let εY : Rat := f64ValRat (ows.getD 3 0#64)
      let tol : Rat := f64ValRat (l0Cws.getD 2 0#64)
      let flagsBit := l0Cws.getD 3 0#64
      let kBit := l0Cws.getD 4 0#64
      let dminBit := l0Cws.getD 5 0#64
      let lam0 : RVec P.p := fun j => f64ValRat (l0Cws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (l0Cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
        else 0
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      let poolBetaR : Nat → Fin P.p → R := fun a j => ofRat (pool.beta a j)
      let δApp : R := ofRat εY + ofRat εX * Rβ
      let δHalf : R :=
        δApp * RL + ofRat (1 / 2) * sqR δApp + ofRat (1 / 2) * (ofRat εChol * sqR Rr)
      (∀ a : Nat, a < poolLen →
        ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId (poolBetaR a)) ∧
      (∀ β' : Fin P.p → R,
        ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
        (∀ a : Nat, a < poolLen → ¬ suppEqR β' (poolBetaR a)) →
        poolLen = poolM ∧ 0 < poolM ∧
          unifiedL0MultiObjR P lam0 S (poolBetaR (poolM - 1)) -
            unifiedL0MultiObjR P lam0 S β' ≤ ofRat tol + ofRat 2 * δHalf) ∧
      (∀ a : Nat, a < poolLen →
        ∀ β' : Fin P.p → R,
          ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
          suppEqR β' (poolBetaR a) →
          unifiedL0MultiObjR P lam0 S (poolBetaR a) -
            unifiedL0MultiObjR P lam0 S β' ≤ ofRat tol + ofRat 2 * δHalf) := by
  obtain ⟨pws', cws', ows, outPws, P', Ptilde, hN, hsame, b, cflags, capBit, tolBit,
    cholHiBit, axHiBit, ayHiBit, maxRowBit, lws, wws, mws,
    hpB', hcB', howsB, houtB, _, hdecP', hdecPt, _, _, _, _, hbW, _, _, hflW, _, _, _, _,
    hlwsEq, _, _, _, _, hmwsInfo, howL, _, how1, how2, how3, _, _, _, _,
    _, hCholNN, _, hAxNN, _, hAyNN, _, _, _, hCholOk, hErrX, hErrY, _, _⟩ := hSc
  have hpEq : pws' = pws := sc_bytes64_inj (hpB'.trans hpBytes.symm)
  subst hpEq
  rw [hdecP, Option.some.injEq] at hdecP'; subst hdecP'
  have hcEq : cws' = cws := sc_bytes64_inj (hcB'.trans hcBytes.symm)
  subst hcEq
  have hflEq : cflags = cws'.getD 4 0#64 := hflW.symm
  have hbEq : b = (cws'.getD 3 0#64).toNat := hbW.symm
  subst hflEq; subst hbEq
  obtain ⟨l0Pws, l0Cws', _, pHiWs, pBetaWs, l0TolBit, flagsBit, kBit, dminBit, nCompsBit, _,
    poolLen, poolM', _, hl0PB, hl0CB, _, _, _, _, hTolW, hFlagsW, hKW, hDmW, _, _,
    _, _, _, hM', _, _, _, _, hDmOk, _, _, _, _, _, _, _, _, _, hpl1, hplM, hForP⟩ := hL0
  have hOutEq : l0Pws = outPws := sc_bytes64_inj (hl0PB.trans houtB.symm)
  subst hOutEq
  have hl0CEq : l0Cws' = l0Cws := sc_bytes64_inj (hl0CB.trans hl0Bytes.symm)
  subst hl0CEq
  have hMEq : poolM' = poolM := by rw [hM', ← hFlagsW, ← hpoolM]
  subst hMEq
  have hNoShF : l0c1IsSharded flagsBit = false := by rwa [← hFlagsW]
  obtain ⟨hpHiB, hpBetaB, _, _, _, _, _, hValidPt, _, hInv⟩ := hForP Ptilde hdecPt
  have hr := l0c1_empty_to_rashomon_opt (l0c1_poolInv_unsharded hFlagsW hNoShF hInv)
  have hTolEq : l0TolBit = l0Cws'.getD 2 0#64 := hTolW.symm
  have hFlagsEq : flagsBit = l0Cws'.getD 3 0#64 := hFlagsW.symm
  have hKEq : kBit = l0Cws'.getD 4 0#64 := hKW.symm
  have hDmEq : dminBit = l0Cws'.getD 5 0#64 := hDmW.symm
  subst hTolEq; subst hFlagsEq; subst hKEq; subst hDmEq
  let lam0P : RVec P.p := fun j => f64ValRat (l0Cws'.getD (l0c1HdrWords + j.val) 0#64)
  let lam0Pt : RVec Ptilde.p := fun j => lam0P ⟨j.val, by have := hsame.hp; omega⟩
  let compIdP : Fin P.p → Nat := fun j =>
    if l0c1HasCompDist (l0Cws'.getD 3 0#64) then
      (l0Cws'.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
    else 0
  let compIdPt : Fin Ptilde.p → Nat := fun j => compIdP ⟨j.val, by have := hsame.hp; omega⟩
  have hcompPtEq : (fun j : Fin Ptilde.p =>
      if l0c1HasCompDist (l0Cws'.getD 3 0#64) then
        (l0Cws'.getD (l0c1HdrWords + Ptilde.p + j.val) 0#64).toNat
      else 0) = compIdPt := by
    funext j; dsimp only [compIdPt, compIdP]
    have hp := hsame.hp
    have hi : l0c1HdrWords + Ptilde.p + j.val = l0c1HdrWords + P.p + j.val := by omega
    rw [hi]
  have hloPt : ∀ j : Fin Ptilde.p, Ptilde.lo j = some (loVal ⟨j.val, by have := hsame.hp; omega⟩) :=
    fun j => by
      have h1 := hsame.hlo ⟨j.val, by have := hsame.hp; omega⟩
      rw [hlo ⟨j.val, by have := hsame.hp; omega⟩] at h1
      simpa using h1
  have hhiPt : ∀ j : Fin Ptilde.p, Ptilde.hi j = some (hiVal ⟨j.val, by have := hsame.hp; omega⟩) :=
    fun j => by
      have h1 := hsame.hhi ⟨j.val, by have := hsame.hp; omega⟩
      rw [hhi ⟨j.val, by have := hsame.hp; omega⟩] at h1
      simpa using h1
  have hcurv : ∀ j : Fin Ptilde.p, 0 < finSum (fun i => ratSq (Ptilde.X i j)) + Ptilde.rho j :=
    hcurvPt l0Pws Ptilde houtB hdecPt
  have hValidPt' : L0C1ValidProb Ptilde lam0Pt (l0Cws'.getD 3 0#64) nCompsBit.toNat compIdPt := by
    rw [← hcompPtEq]; exact hValidPt
  let LPt := scL0c1ToL0BwenProb Ptilde lam0Pt hValidPt'
    (fun j => loVal ⟨j.val, by have := hsame.hp; omega⟩)
    (fun j => hiVal ⟨j.val, by have := hsame.hp; omega⟩) hloPt hhiPt hcurv
  let poolPt := decodePool Ptilde.p pHiWs pBetaWs poolLen
  let poolP := decodePool P.p pHiWs pBetaWs poolLen
  have hPoolLen : poolPt.len = poolLen := by
    simp [poolPt, decodePool, TopMPool.len]
  have hPoolBetaCast : ∀ a (j : Fin Ptilde.p),
      poolP.beta a ⟨j.val, by have := hsame.hp; omega⟩ = poolPt.beta a j := by
    have hCast : ∀ (p1 p2 : Nat) (hp : p1 = p2) (a : Nat) (j : Fin p2),
        (decodePool p1 pHiWs pBetaWs poolLen).beta a ⟨j.val, hp ▸ j.isLt⟩ =
        (decodePool p2 pHiWs pBetaWs poolLen).beta a j := by
      intro p1 p2 hp; subst hp; intro a j; rfl
    exact hCast P.p Ptilde.p hsame.hp.symm
  have hPoolFeasR : ∀ a : Nat, a < poolLen →
      ScL0C1FeasR P (l0Cws'.getD 3 0#64) (l0Cws'.getD 4 0#64).toNat
        (f64ValRat (l0Cws'.getD 5 0#64)) compIdP (fun j => ofRat (R := R) (poolP.beta a j)) := by
    intro a ha
    have hfa := (hr.1.2.1 a (by rw [hPoolLen]; exact ha)).1
    rw [hcompPtEq] at hfa
    rw [← sc_sameRegAndBox_l0FeasR hsame]
    have hEqVec : (fun j : Fin Ptilde.p =>
        ofRat (R := R) (poolP.beta a ⟨j.val, by have := hsame.hp; omega⟩)) =
        (fun j : Fin Ptilde.p => ofRat (R := R) (poolPt.beta a j)) :=
      funext fun j => congrArg ofRat (hPoolBetaCast a j)
    rw [hEqVec]
    refine ⟨(Ptilde.boxFeasR_ofRat_iff _).mpr hfa.1, ?_, ?_, ?_⟩
    · have hsc : supportSizeR (fun j : Fin Ptilde.p => ofRat (R := R) (poolPt.beta a j)) =
          supportCount (poolPt.beta a) := by
        unfold supportSizeR supportCount
        congr 1; funext j; simp [ofRat_eq_zero_iff]
      cases hm : l0c1CardMode (l0Cws'.getD 3 0#64) (l0Cws'.getD 4 0#64).toNat
      · have hc := hfa.2.1; rw [hm] at hc; unfold CardFeas at hc; unfold CardFeasR
        rw [hsc]; exact hc
      · have hc := hfa.2.1; rw [hm] at hc; unfold CardFeas at hc; unfold CardFeasR
        rw [hsc]; exact hc
    · intro hmf j
      rcases hfa.2.2.1 hmf j with h0 | hge
      · exact Or.inl (by dsimp only; rw [h0, ofRat_zero])
      · exact Or.inr (by dsimp only; rw [← ofRat_abs]; exact ofRat_le hge)
    · intro hcd j₁ j₂ hne hcid
      rcases hfa.2.2.2 hcd j₁ j₂ hne hcid with h1 | h2
      · exact Or.inl (by dsimp only; rw [h1, ofRat_zero])
      · exact Or.inr (by dsimp only; rw [h2, ofRat_zero])
  let dEff : Rat :=
    if l0c1HasMinEff (l0Cws'.getD 3 0#64) then f64ValRat (l0Cws'.getD 5 0#64) else 0
  have hdEffNN : 0 ≤ dEff := by
    dsimp only [dEff]
    by_cases hmf : l0c1HasMinEff (l0Cws'.getD 3 0#64) = true
    · simp only [hmf, ↓reduceIte] at hDmOk ⊢; exact Rat.le_of_lt hDmOk.2
    · simp only [hmf, Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
  have hmeOfFeas : ∀ β' : Fin Ptilde.p → R,
      ScL0C1FeasR Ptilde (l0Cws'.getD 3 0#64) (l0Cws'.getD 4 0#64).toNat
        (f64ValRat (l0Cws'.getD 5 0#64)) compIdPt β' →
      MinEffectFeasR dEff β' := fun β' hF => by
    dsimp only [dEff]
    by_cases hmf : l0c1HasMinEff (l0Cws'.getD 3 0#64) = true
    · simp only [hmf, ↓reduceIte]; exact hF.2.2.1 hmf
    · simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      exact fun j => Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β' j))
  have hqFeas : ∀ (β' : Fin Ptilde.p → R) (q : RVec Ptilde.p),
      ScL0C1FeasR Ptilde (l0Cws'.getD 3 0#64) (l0Cws'.getD 4 0#64).toNat
        (f64ValRat (l0Cws'.getD 5 0#64)) compIdPt β' →
      LPt.BoxFeas q → (∀ j : Fin Ptilde.p, q j = 0 ↔ β' j = 0) →
      supportCount q = supportSizeR β' → MinEffectFeas dEff q →
      L0C1Feas Ptilde (l0Cws'.getD 3 0#64) (l0Cws'.getD 4 0#64).toNat
        (f64ValRat (l0Cws'.getD 5 0#64)) compIdPt q :=
    fun β' q hF hqB hqS hqC hqM => by
      refine ⟨(Ptilde.toBwenProblem_boxFeas_iff _ _ hloPt hhiPt hcurv q).mp hqB,
        sc_cardFeas_of_eq hF.2.1 hqC,
        fun hmf => by dsimp only [dEff] at hqM; simp only [hmf, ↓reduceIte] at hqM; exact hqM,
        fun hcd j₁ j₂ hne hcid => ?_⟩
      rcases hF.2.2.2 hcd j₁ j₂ hne hcid with h1 | h2
      · exact Or.inl ((hqS j₁).mpr h1)
      · exact Or.inr ((hqS j₂).mpr h2)
  have hl0ObjEq : ∀ q : RVec Ptilde.p, LPt.primalL0Obj q = unifiedL0Obj Ptilde lam0Pt q :=
    fun _ => rfl
  have hDomPt : ∀ β : Fin P.p → R,
      ScL0C1FeasR P (l0Cws'.getD 3 0#64) (l0Cws'.getD 4 0#64).toNat
        (f64ValRat (l0Cws'.getD 5 0#64)) compIdP β →
      (∀ a : Nat, a < poolLen → ¬ suppEqR β (fun j => ofRat (poolP.beta a j))) →
      poolLen = poolM' ∧ 0 < poolM' ∧
        Spectral.unifiedL0ObjR Ptilde lam0Pt
          (fun j => ofRat (poolP.beta (poolM' - 1) ⟨j.val, by have := hsame.hp; omega⟩)) -
        Spectral.unifiedL0ObjR Ptilde lam0Pt (fun j => β ⟨j.val, by have := hsame.hp; omega⟩) ≤
          ofRat (f64ValRat (l0Cws'.getD 2 0#64)) := by
    intro β hF hnot
    let βPt : Fin Ptilde.p → R := fun j => β ⟨j.val, by have := hsame.hp; omega⟩
    have hFPt : ScL0C1FeasR Ptilde (l0Cws'.getD 3 0#64) (l0Cws'.getD 4 0#64).toNat
        (f64ValRat (l0Cws'.getD 5 0#64)) compIdPt βPt :=
      (sc_sameRegAndBox_l0FeasR hsame _ _ _ _ β).mpr hF
    have hNotPt : ∀ a : Nat, a < poolPt.len →
        ¬ suppEqR βPt (fun j => ofRat (poolPt.beta a j)) := fun a ha hsq =>
      hnot a (by rw [← hPoolLen]; exact ha) fun j => by
        have hs := hsq ⟨j.val, by have := hsame.hp; omega⟩
        dsimp only [βPt] at hs; rwa [← hPoolBetaCast a] at hs
    rcases LPt.exists_rat_approx_same_supp hdEffNN βPt
      ((sc_boxFeasR_toBwen Ptilde _ _ hloPt hhiPt hcurv βPt).mpr hFPt.1)
      (hmeOfFeas βPt hFPt) (zero_lt_one (R := R)) with ⟨q0, hq0B, hq0S, hq0C, hq0M, _⟩
    have hq0Not : ∀ a : Nat, a < poolPt.len → ¬ suppEq q0 (poolPt.beta a) := fun a ha hsq =>
      hNotPt a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hq0S j).symm.trans (hsq j)
    have hq0Feas := hqFeas βPt q0 hFPt hq0B hq0S hq0C hq0M
    rw [← hcompPtEq] at hq0Feas
    have hfull0 := hr.2.1 q0 hq0Feas hq0Not
    have hfull : poolLen = poolM' := by rw [← hPoolLen]; exact hfull0.1
    have hMpos : 0 < poolM' := hfull0.2.1
    have hbound : ofRat (R := R) (poolPt.pHi (poolM' - 1) - f64ValRat (l0Cws'.getD 2 0#64)) ≤
        LPt.objR βPt := by
      apply le_of_forall_pos_lt; intro ε hε
      rcases LPt.exists_rat_approx_same_supp hdEffNN βPt
        ((sc_boxFeasR_toBwen Ptilde _ _ hloPt hhiPt hcurv βPt).mpr hFPt.1)
        (hmeOfFeas βPt hFPt) hε with ⟨q, hqB, hqS, hqC, hqM, hnear⟩
      have hqNot : ∀ a : Nat, a < poolPt.len → ¬ suppEq q (poolPt.beta a) := fun a ha hsq =>
        hNotPt a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hqS j).symm.trans (hsq j)
      have hqF := hqFeas βPt q hFPt hqB hqS hqC hqM
      rw [← hcompPtEq] at hqF
      have hqOpt := (hr.2.1 q hqF hqNot).2.2.1
      have hbd : ofRat (R := R) (poolPt.pHi (poolM' - 1) - f64ValRat (l0Cws'.getD 2 0#64)) ≤
          LPt.objR (fun j => ofRat (q j)) := by
        rw [LPt.objR_ofRat, hl0ObjEq]; exact ofRat_le (by grind)
      have hsub := le_absR (LPt.objR (fun j => ofRat (q j)) - LPt.objR βPt)
      have hlt1 := sc_lt_of_le_lt hsub hnear
      have h1 := add_le_add_right hbd (-LPt.objR βPt)
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      have h2 := sc_lt_of_le_lt h1 hlt1
      have h3 := sc_add_lt_add_right h2 (LPt.objR βPt)
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm ε (LPt.objR βPt)] at h3
      exact h3
    rw [ofRat_sub] at hbound
    have hobjM : LPt.objR (fun j => ofRat (R := R) (poolPt.beta (poolM' - 1) j)) ≤
        ofRat (poolPt.pHi (poolM' - 1)) := by
      rw [LPt.objR_ofRat, hl0ObjEq]; exact ofRat_le (hr.1.2.1 (poolM' - 1) (by omega)).2
    have hgap1 : ofRat (R := R) (poolPt.pHi (poolM' - 1)) - LPt.objR βPt ≤
        ofRat (f64ValRat (l0Cws'.getD 2 0#64)) := by
      have h1 := add_le_add_right hbound (ofRat (R := R) (f64ValRat (l0Cws'.getD 2 0#64)))
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
      have h2 := add_le_add_right h1 (-LPt.objR βPt)
      rw [← sub_eq_add_neg, add_comm (LPt.objR βPt), add_assoc, add_neg_cancel, add_zero] at h2
      exact h2
    have hgap2 : LPt.objR (fun j => ofRat (R := R) (poolPt.beta (poolM' - 1) j)) - LPt.objR βPt ≤
        ofRat (f64ValRat (l0Cws'.getD 2 0#64)) := by
      have h1 := add_le_add_right hobjM (-LPt.objR βPt)
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      exact le_trans h1 hgap1
    have hCastBeta : (fun j : Fin Ptilde.p =>
        ofRat (R := R) (poolP.beta (poolM' - 1) ⟨j.val, by have := hsame.hp; omega⟩)) =
        (fun j : Fin Ptilde.p => ofRat (R := R) (poolPt.beta (poolM' - 1) j)) :=
      funext fun j => congrArg ofRat (hPoolBetaCast (poolM' - 1) j)
    refine ⟨hfull, hMpos, ?_⟩
    rw [hCastBeta, sc_unifiedL0ObjR_eq_l0Bwen Ptilde lam0Pt _ _ _ hloPt hhiPt hcurv,
      sc_unifiedL0ObjR_eq_l0Bwen Ptilde lam0Pt _ _ _ hloPt hhiPt hcurv]
    exact hgap2
  have hPerSuppPt : ∀ a : Nat, a < poolLen → ∀ β : Fin P.p → R,
      ScL0C1FeasR P (l0Cws'.getD 3 0#64) (l0Cws'.getD 4 0#64).toNat
        (f64ValRat (l0Cws'.getD 5 0#64)) compIdP β →
      suppEqR β (fun j => ofRat (poolP.beta a j)) →
      Spectral.unifiedL0ObjR Ptilde lam0Pt
        (fun j => ofRat (poolP.beta a ⟨j.val, by have := hsame.hp; omega⟩)) -
      Spectral.unifiedL0ObjR Ptilde lam0Pt (fun j => β ⟨j.val, by have := hsame.hp; omega⟩) ≤
        ofRat (f64ValRat (l0Cws'.getD 2 0#64)) := by
    intro a ha β hF hsupp
    let βPt : Fin Ptilde.p → R := fun j => β ⟨j.val, by have := hsame.hp; omega⟩
    have hFPt : ScL0C1FeasR Ptilde (l0Cws'.getD 3 0#64) (l0Cws'.getD 4 0#64).toNat
        (f64ValRat (l0Cws'.getD 5 0#64)) compIdPt βPt :=
      (sc_sameRegAndBox_l0FeasR hsame _ _ _ _ β).mpr hF
    have hSuppPt : suppEqR βPt (fun j => ofRat (poolPt.beta a j)) := fun j => by
      have hs := hsupp ⟨j.val, by have := hsame.hp; omega⟩
      dsimp only at hs ⊢
      rwa [hPoolBetaCast a j] at hs
    have hbound : ofRat (R := R) (poolPt.pHi a - f64ValRat (l0Cws'.getD 2 0#64)) ≤
        LPt.objR βPt := by
      apply le_of_forall_pos_lt; intro ε hε
      rcases LPt.exists_rat_approx_same_supp hdEffNN βPt
        ((sc_boxFeasR_toBwen Ptilde _ _ hloPt hhiPt hcurv βPt).mpr hFPt.1)
        (hmeOfFeas βPt hFPt) hε with ⟨q, hqB, hqS, hqC, hqM, hnear⟩
      have hqSupp : suppEq q (poolPt.beta a) := fun j => by
        have hs := hSuppPt j; rw [ofRat_eq_zero_iff] at hs; exact (hqS j).trans hs
      have hqF := hqFeas βPt q hFPt hqB hqS hqC hqM
      rw [← hcompPtEq] at hqF
      have hqOpt := (hr.2.2.1 a (by rw [hPoolLen]; exact ha) q hqF hqSupp).1
      have hbd : ofRat (R := R) (poolPt.pHi a - f64ValRat (l0Cws'.getD 2 0#64)) ≤
          LPt.objR (fun j => ofRat (q j)) := by
        rw [LPt.objR_ofRat, hl0ObjEq]; exact ofRat_le (by grind)
      have hsub := le_absR (LPt.objR (fun j => ofRat (q j)) - LPt.objR βPt)
      have hlt1 := sc_lt_of_le_lt hsub hnear
      have h1 := add_le_add_right hbd (-LPt.objR βPt)
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      have h2 := sc_lt_of_le_lt h1 hlt1
      have h3 := sc_add_lt_add_right h2 (LPt.objR βPt)
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm ε (LPt.objR βPt)] at h3
      exact h3
    rw [ofRat_sub] at hbound
    have hobjA : LPt.objR (fun j => ofRat (R := R) (poolPt.beta a j)) ≤ ofRat (poolPt.pHi a) := by
      rw [LPt.objR_ofRat, hl0ObjEq]; exact ofRat_le (hr.1.2.1 a (by rw [hPoolLen]; exact ha)).2
    have hgap1 : ofRat (R := R) (poolPt.pHi a) - LPt.objR βPt ≤
        ofRat (f64ValRat (l0Cws'.getD 2 0#64)) := by
      have h1 := add_le_add_right hbound (ofRat (R := R) (f64ValRat (l0Cws'.getD 2 0#64)))
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
      have h2 := add_le_add_right h1 (-LPt.objR βPt)
      rw [← sub_eq_add_neg, add_comm (LPt.objR βPt), add_assoc, add_neg_cancel, add_zero] at h2
      exact h2
    have hgap2 : LPt.objR (fun j => ofRat (R := R) (poolPt.beta a j)) - LPt.objR βPt ≤
        ofRat (f64ValRat (l0Cws'.getD 2 0#64)) := by
      have h1 := add_le_add_right hobjA (-LPt.objR βPt)
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      exact le_trans h1 hgap1
    have hCastBeta : (fun j : Fin Ptilde.p =>
        ofRat (R := R) (poolP.beta a ⟨j.val, by have := hsame.hp; omega⟩)) =
        (fun j : Fin Ptilde.p => ofRat (R := R) (poolPt.beta a j)) :=
      funext fun j => congrArg ofRat (hPoolBetaCast a j)
    rw [hCastBeta, sc_unifiedL0ObjR_eq_l0Bwen Ptilde lam0Pt _ _ _ hloPt hhiPt hcurv,
      sc_unifiedL0ObjR_eq_l0Bwen Ptilde lam0Pt _ _ _ hloPt hhiPt hcurv]
    exact hgap2
  have hmwsEq : mws = (cws'.drop (8 + ((cws'.getD 3 0#64).toNat + 1) * P.n)).take
      (((cws'.getD 3 0#64).toNat + 1) * P.n) := by
    have h1 := (hmwsInfo hHasM).1
    simp only [hNoW, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
    exact h1
  have hMEq : decodeSymBandMat P.n (cws'.getD 3 0#64).toNat mws = S.normalMat := by
    rw [hmwsEq]; exact hM
  obtain ⟨_, _, _, hChol, _⟩ := hCholOk hHasM
  have hTrans := spectral_cond_topm_rashomon_transferR (R := R) P Ptilde lam0P S hsame
    (ScL0C1FeasR P (l0Cws'.getD 3 0#64) (l0Cws'.getD 4 0#64).toNat
      (f64ValRat (l0Cws'.getD 5 0#64)) compIdP)
    poolLen poolM' (fun a j => ofRat (poolP.beta a j))
    (tol := ofRat (f64ValRat (l0Cws'.getD 2 0#64)))
    (δHalf :=
      (ofRat (f64ValRat ayHiBit) + ofRat (f64ValRat axHiBit) * Rβ) * RL +
      ofRat (1 / 2) * sqR (ofRat (f64ValRat ayHiBit) + ofRat (f64ValRat axHiBit) * Rβ) +
      ofRat (1 / 2) * (ofRat (f64ValRat cholHiBit) * sqR Rr))
    hPoolFeasR hDomPt hPerSuppPt (fun β hF => by
      obtain ⟨hNβ, hNR, hNLr⟩ := hBounds β hF
      have hNLr' : normSqR ((decodeLowerBand P.n (cws'.getD 3 0#64).toNat lws).applyLTR
          (P.resR β)) ≤ sqR RL := by rw [hlwsEq]; exact hNLr
      exact sc_fit_err_of_apply hN hsame S hMEq hNoW hCholNN hAxNN hAyNN hChol hErrX hErrY
        hRr hRL hRβ β hNβ hNR hNLr')
  refine ⟨ows, pHiWs, pBetaWs, poolLen, howsB, howL, hpHiB, by rw [← hsame.hp]; exact hpBetaB,
    hpl1, hplM, hPoolFeasR, ?_, ?_⟩
  · rw [how1, how2, how3]; exact hTrans.1
  · rw [how1, how2, how3]; exact hTrans.2

#assert_std3 spectral_cond_dual_shard_e2e_archimedean
#assert_std3 spectral_cond_l0c1_rashomon_e2e_archimedean

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Compositional
