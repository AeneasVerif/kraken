/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnSkelBase

/-!
# Soundness & Universal Deadlock-Freedom of `PeriodicSkel` (`Ed25519_3Bio.KahnSkelSound`)

Proves from `checkSkMatches3` + `checkPeriodicSkel3With` (and `checkWaitEcPinned`):
- `PeriodicSkel.sound`: for ALL `N ≥ 3`, arbitrary-interleaving FIFO/event safety (`IoStepOk`),
  initial invariant, unblocked compressed schedule `P.fullSched N`, schedule completion, and
  Core-0-halt endpoint forcing.
- `PeriodicSkel.progress`: universal arbitrary-interleaving deadlock-freedom for ALL `N ≥ 3`
  (at any reachable `IoInv` state not yet at all-end, some core's next IO op is unblocked).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-- Concrete single-op unblockedness predicate on `BioSharedState`. -/
def IoOpUnblocked (op : BioIoOp) (sh : BioSharedState) : Prop :=
  match op with
  | .pure | .readClk | .evSet _ | .evClr _ | .halt => True
  | .fifoPush fid _ | .fifoPushAny fid => (sh.fifos.get fid).writable = true
  | .fifoPop fid _ => (sh.fifos.get fid).readable = true
  | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32

/-- Check that at every `.evWait b` step in `P.fullSk 3`, no other core `d ≠ c` clears `b`
inside the causal window `[lo[d] .. up[d]]`. Enables universal deadlock-freedom (`progress`). -/
def checkWaitEcPinned (P : PeriodicSkel) (sk0 sk1 sk2 : BTree SkelOp) (C : SkelCert3) : Bool :=
  fin3All fun c =>
    let skT := match c.val with | 0 => sk0 | 1 => sk1 | _ => sk2
    natAll (P.lenN 3 c) fun k =>
      match skT.get .halt k with
      | .evWait b =>
        let lo := (C.need c).get (0, 0, 0) k
        let up := (C.hi c).get (0, 0, 0) k
        fin3All fun d => d == c ||
          ((C.cnt d).get .zero (progGet lo d)).ec b == ((C.cnt d).get .zero (progGet up d)).ec b
      | _ => true

end

section SoundProof

private theorem progGet_0 (q : Nat × Nat × Nat) : progGet q 0 = q.1 := rfl
private theorem progGet_1 (q : Nat × Nat × Nat) : progGet q 1 = q.2.1 := rfl
private theorem progGet_2 (q : Nat × Nat × Nat) : progGet q 2 = q.2.2 := rfl

private theorem fin3_disj (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr rfl)

private theorem sharedSliceMatch_congr {S} {nPo₁ nPo₂ nPu₁ nPu₂ : FifoId → Nat}
    {fl₁ fl₂ : Fin 5 → Bool} {sh : BioSharedState}
    (hPo : ∀ f, nPo₁ f = nPo₂ f) (hPu : ∀ f, nPu₁ f = nPu₂ f) (hFl : ∀ b, fl₁ b = fl₂ b)
    (h : SharedSliceMatch S nPo₁ nPu₁ fl₁ sh) :
    SharedSliceMatch S nPo₂ nPu₂ fl₂ sh := by
  have e1 : nPo₁ = nPo₂ := funext hPo
  have e2 : nPu₁ = nPu₂ := funext hPu
  have e3 : fl₁ = fl₂ := funext hFl
  subst e1
  subst e2
  subst e3
  exact h

private theorem inZoneWin_le_len3 (P : PeriodicSkel) {z : Nat} (hz : z = 0 ∨ z = 1 ∨ z = 2)
    (d : Fin 3) {j : Nat} (hw : inZoneWin P z d j = true) : j ≤ P.lenN 3 d := by
  dsimp only [inZoneWin, PeriodicSkel.lenN] at hw ⊢
  rcases hz with rfl | rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hw
    omega
  · simp only [show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at hw
    omega
  · simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact of_decide_eq_true hw.2

/-- Bundled per-step context at `(q, sh, c)` inside `skel_ioStepOk`. -/
private structure StepCtx (P : PeriodicSkel) {sk0 sk1 sk2 C} (F : CertFacts P sk0 sk1 sk2 C)
    (N : Nat) (S : FifoId → List (Option (BitVec 32))) (io : Fin 3 → List BioIoOp)
    (q : Nat × Nat × Nat) (sh : BioSharedState) (c : Fin 3) where
  hN : 3 ≤ N
  hq : progGet q c < (io c).length
  hk : progGet q c < P.lenN N c
  hLe : ∀ d : Fin 3, progGet q d ≤ P.lenN N d
  hCau : P.CausalAt C N q
  hEvBnd : ∀ b : Fin 5, P.totEc N q b ≤ P.totEs N q b ∧ P.totEs N q b ≤ P.totEc N q b + 1
  hSlice : SharedSliceMatch S (P.totPo N q) (P.totPu N q)
    (fun b => decide (P.totEs N q b = P.totEc N q b + 1)) sh
  k3 : Nat
  s : Nat
  z : Nat
  hzo : P.zoneOf N c (progGet q c) = (k3, s)
  hk3Lt : k3 < P.lenN 3 c
  hEqK : progGet q c = k3 + s * (P.repSk c).length
  hsLe : s ≤ N - 3
  hzEq : z = zoneIdxOf P c k3
  hzDisj : z = 0 ∨ z = 1 ∨ z = 2
  hz0s : z = 0 → s = 0
  hz2s : z = 2 → s = N - 3
  hSkEq : (P.fullSk N c)[progGet q c]'(by rw [P.fullSk_length]; exact hk) =
    shiftSkelOp (scaleVec4 s P.repDeltaF)
      ((P.fullSk 3 c)[k3]'(by rw [P.fullSk_length]; exact hk3Lt))
  hOpMatch : opMatchesSkel S ((io c)[progGet q c]'hq)
    ((P.fullSk N c)[progGet q c]'(by rw [P.fullSk_length]; exact hk))
  hQBounds : ∀ d : Fin 3,
    progGet (P.shiftTriple s ((C.need c).get (0, 0, 0) k3)) d ≤ progGet q d ∧
    progGet q d ≤ progGet (P.shiftTriple s ((C.hi c).get (0, 0, 0) k3)) d
  hWin3 : ∀ d : Fin 3,
    inZoneWin P z d (progGet ((C.need c).get (0, 0, 0) k3) d) = true ∧
    inZoneWin P z d (progGet ((C.need c).get (0, 0, 0) (k3 + 1)) d) = true ∧
    inZoneWin P z d (progGet ((C.hi c).get (0, 0, 0) k3) d) = true
  hNeedNext : P.needN C N c (progGet q c + 1) =
    P.shiftTriple s ((C.need c).get (0, 0, 0) (k3 + 1))
  hLe' : ∀ d : Fin 3, progGet (progInc q c) d ≤ P.lenN N d

private theorem mkStepCtx (P : PeriodicSkel) {sk0 sk1 sk2 C} (F : CertFacts P sk0 sk1 sk2 C)
    {N : Nat} (hN : 3 ≤ N) (S : FifoId → List (Option (BitVec 32))) (io : Fin 3 → List BioIoOp)
    (hMatch : ∀ d : Fin 3, SkelMatchList S (io d) (P.fullSk N d))
    {q : Nat × Nat × Nat} {sh : BioSharedState} {c : Fin 3} (hq : progGet q c < (io c).length)
    (hInv : P.IoInvWith C S N q sh) :
    ∃ ctx : StepCtx P F N S io q sh c,
      checkStep3 P C c ctx.k3
        ((P.fullSk 3 c)[ctx.k3]'(by rw [P.fullSk_length]; exact ctx.hk3Lt)) = true := by
  rcases hInv with ⟨hLe, hCau, hEvBnd, hSlice⟩
  have hLenEq : ∀ d : Fin 3, (io d).length = P.lenN N d := fun d =>
    (hMatch d).1.trans (P.fullSk_length N d)
  have hk : progGet q c < P.lenN N c := by rwa [← hLenEq c]
  have hOpMatch := (hMatch c).2 (progGet q c) hq (by rw [P.fullSk_length]; exact hk)
  have hSkZ := fullSk_getElem_zone P hN c (F.lrep_pos c) hk
  have hzSpec := zoneOf_spec P hN c (F.lrep_pos c) (Nat.le_of_lt hk)
  rcases hzo : P.zoneOf N c (progGet q c) with ⟨k3, s⟩
  rw [hzo] at hSkZ hzSpec
  obtain ⟨hk3Lt, hSkEq⟩ := hSkZ
  obtain ⟨hEqK, hsLe, _, hz0, hz1, hz2⟩ := hzSpec
  have hzCases : (zoneIdxOf P c k3 = 0 ∨ zoneIdxOf P c k3 = 1 ∨ zoneIdxOf P c k3 = 2) ∧
      (zoneIdxOf P c k3 = 0 → s = 0) ∧ (zoneIdxOf P c k3 = 2 → s = N - 3) ∧
      ((zoneIdxOf P c k3 = 0 → k3 < (P.preSk c).length + (P.repSk c).length) ∧
       (zoneIdxOf P c k3 = 1 → (P.preSk c).length + (P.repSk c).length ≤ k3 ∧
          k3 < (P.preSk c).length + 2 * (P.repSk c).length) ∧
       (zoneIdxOf P c k3 = 2 → (P.preSk c).length + 2 * (P.repSk c).length ≤ k3)) := by
    by_cases h0 : progGet q c < (P.preSk c).length + (P.repSk c).length
    · obtain ⟨hs0, _, hzE⟩ := hz0 h0
      exact ⟨.inl hzE, fun _ => hs0, fun h => by omega,
        ⟨fun _ => by omega, fun h => by omega, fun h => by omega⟩⟩
    · by_cases h1 : progGet q c < (P.preSk c).length + (N - 1) * (P.repSk c).length
      · obtain ⟨ha, hb, _, hzE⟩ := hz1 (by omega) h1
        exact ⟨.inr (.inl hzE), fun h => by omega, fun h => by omega,
          ⟨fun h => by omega, fun _ => ⟨ha, hb⟩, fun h => by omega⟩⟩
      · obtain ⟨hs2, ha, hb⟩ := hz2 (by omega)
        have hzE := (hb hk).2
        exact ⟨.inr (.inr hzE), fun h => by omega, fun _ => hs2,
          ⟨fun h => by omega, fun h => by omega, fun _ => ha⟩⟩
  have hStep3 := F.step3_ok c k3 hk3Lt
  have hWinAll : fin3All (fun d =>
      inZoneWin P (zoneIdxOf P c k3) d (progGet ((C.need c).get (0, 0, 0) k3) d) &&
      inZoneWin P (zoneIdxOf P c k3) d (progGet ((C.need c).get (0, 0, 0) (k3 + 1)) d) &&
      inZoneWin P (zoneIdxOf P c k3) d (progGet ((C.hi c).get (0, 0, 0) k3) d)) = true := by
    dsimp only [checkStep3] at hStep3
    simp only [Bool.and_eq_true] at hStep3
    exact hStep3.1
  have hNeedLo : P.needN C N c (progGet q c) =
      P.shiftTriple s ((C.need c).get (0, 0, 0) k3) := by
    unfold PeriodicSkel.needN
    rw [hzo]
  have hHiUp : P.hiN C N c (progGet q c) =
      P.shiftTriple s ((C.hi c).get (0, 0, 0) k3) := by
    unfold PeriodicSkel.hiN
    rw [hzo]
  have hNeedNext : P.needN C N c (progGet q c + 1) =
      P.shiftTriple s ((C.need c).get (0, 0, 0) (k3 + 1)) := by
    have hNextK : progGet q c + 1 = (k3 + 1) + s * (P.repSk c).length := by omega
    rw [hNextK]
    exact needN_at_shift P F hN c (zoneIdxOf P c k3) s (k3 + 1) hzCases.1 hsLe
      ⟨hzCases.2.1, hzCases.2.2.1⟩
      ⟨fun h => by have := hzCases.2.2.2.1 h; omega,
       fun h => by have := hzCases.2.2.2.2.1 h; omega,
       fun h => by have := hzCases.2.2.2.2.2 h; omega⟩
  refine ⟨⟨hN, hq, hk, hLe, hCau, hEvBnd, hSlice, k3, s, zoneIdxOf P c k3, hzo, hk3Lt, hEqK, hsLe,
    rfl, hzCases.1, hzCases.2.1, hzCases.2.2.1, hSkEq, hOpMatch,
    fun d => ⟨by rw [← hNeedLo]; exact hCau c d,
      by rw [← hHiUp]; exact hiN_sound P F hN c d (Nat.le_of_lt hk) (hLe d) (hCau d c)⟩,
    fun d => by
      have h := fin3All_true hWinAll d
      simp only [Bool.and_eq_true] at h
      exact ⟨h.1.1, h.1.2, h.2⟩,
    hNeedNext,
    fun d => by
      by_cases hd : d = c
      · subst hd; rw [progGet_inc_same_ks]; omega
      · rw [progGet_inc_ne_ks _ hd]; exact hLe d⟩, hStep3⟩

private theorem ctx_pinned_count {P sk0 sk1 sk2 C} {F : CertFacts P sk0 sk1 sk2 C} {N S io q sh c}
    (ctx : StepCtx P F N S io q sh c) (proj : CoreCounts → Nat)
    (hMono : ∀ (d : Fin 3) {a b}, a ≤ b →
      proj (prefixCounts (P.fullSk N d) a) ≤ proj (prefixCounts (P.fullSk N d) b))
    (hAdd : ∀ x y : CoreCounts, proj (x.add y) = proj x + proj y)
    (hPin : ∀ d : Fin 3, d ≠ c →
      proj ((C.cnt d).get .zero (progGet ((C.need c).get (0, 0, 0) ctx.k3) d)) =
      proj ((C.cnt d).get .zero (progGet ((C.hi c).get (0, 0, 0) ctx.k3) d))) :
    ∀ d : Fin 3,
      proj (prefixCounts (P.fullSk N d) (progGet q d)) =
      proj (prefixCounts (P.fullSk N d)
        (progGet (P.shiftTriple ctx.s ((C.need c).get (0, 0, 0) ctx.k3)) d)) := by
  intro d
  by_cases hdc : d = c
  · subst hdc
    have hSelf :
        progGet (P.shiftTriple ctx.s ((C.need d).get (0, 0, 0) ctx.k3)) d = progGet q d := by
      rw [P.progGet_shiftTriple, F.need3_self d ctx.k3 (Nat.le_of_lt ctx.hk3Lt), ← ctx.hEqK]
    rw [hSelf]
  · have hLo := prefixCounts_shift_in_win P ctx.hN d (F.lrep_pos d) ctx.z ctx.s
      (progGet ((C.need c).get (0, 0, 0) ctx.k3) d) ctx.hzDisj ctx.hsLe ⟨ctx.hz0s, ctx.hz2s⟩
      (ctx.hWin3 d).1
    have hUp := prefixCounts_shift_in_win P ctx.hN d (F.lrep_pos d) ctx.z ctx.s
      (progGet ((C.hi c).get (0, 0, 0) ctx.k3) d) ctx.hzDisj ctx.hsLe ⟨ctx.hz0s, ctx.hz2s⟩
      (ctx.hWin3 d).2.2
    have hM1 := hMono d (ctx.hQBounds d).1
    have hM2 := hMono d (ctx.hQBounds d).2
    have hEqLU :
        proj (prefixCounts (P.fullSk N d)
          (progGet (P.shiftTriple ctx.s ((C.need c).get (0, 0, 0) ctx.k3)) d)) =
        proj (prefixCounts (P.fullSk N d)
          (progGet (P.shiftTriple ctx.s ((C.hi c).get (0, 0, 0) ctx.k3)) d)) := by
      rw [P.progGet_shiftTriple, P.progGet_shiftTriple, hLo.2, hUp.2, hAdd, hAdd,
        ← F.cnt_eq d _ (inZoneWin_le_len3 P ctx.hzDisj d (ctx.hWin3 d).1),
        ← F.cnt_eq d _ (inZoneWin_le_len3 P ctx.hzDisj d (ctx.hWin3 d).2.2), hPin d hdc]
    omega

private theorem witWin_unpack {P : PeriodicSkel} {z : Nat} {wc : Fin 3} {wk : Nat}
    (h : decide (if (z == 0) = true then wk < (P.preSk wc).length + 2 * (P.repSk wc).length
      else (if (z == 1) = true then
        decide ((P.preSk wc).length ≤ wk) &&
        decide (wk < (P.preSk wc).length + 2 * (P.repSk wc).length)
      else decide ((P.preSk wc).length + (P.repSk wc).length ≤ wk) &&
        decide (wk < P.lenN 3 wc)) = true) = true) :
    (z = 0 → wk < (P.preSk wc).length + 2 * (P.repSk wc).length) ∧
    (z = 1 → (P.preSk wc).length ≤ wk ∧ wk < (P.preSk wc).length + 2 * (P.repSk wc).length) ∧
    (z = 2 → (P.preSk wc).length + (P.repSk wc).length ≤ wk ∧ wk < P.lenN 3 wc) := by
  have hp := of_decide_eq_true h
  refine ⟨fun h0 => by subst h0; simpa using hp,
    fun h1 => by subst h1; simpa [Bool.and_eq_true] using hp,
    fun h2 => by subst h2; simpa [Bool.and_eq_true] using hp⟩

private theorem ctx_causal_of_wit {P sk0 sk1 sk2 C} {F : CertFacts P sk0 sk1 sk2 C}
    {N S io q sh c} (ctx : StepCtx P F N S io q sh c) (wc : Fin 3) (wk : Nat)
    (hwkWin : (ctx.z = 0 → wk < (P.preSk wc).length + 2 * (P.repSk wc).length) ∧
      (ctx.z = 1 → (P.preSk wc).length ≤ wk ∧ wk < (P.preSk wc).length + 2 * (P.repSk wc).length) ∧
      (ctx.z = 2 → (P.preSk wc).length + (P.repSk wc).length ≤ wk ∧ wk < P.lenN 3 wc))
    (hMax : ∀ d : Fin 3, d ≠ c →
      progGet ((C.need c).get (0, 0, 0) (ctx.k3 + 1)) d ≤
        max (progGet ((C.need c).get (0, 0, 0) ctx.k3) d)
            (progGet ((C.need wc).get (0, 0, 0) (wk + 1)) d))
    (hGe : wk + 1 + ctx.s * (P.repSk wc).length ≤ progGet q wc) :
    P.CausalAt C N (progInc q c) := by
  refine causal_step_of_bound P F ctx.hN ctx.hLe ctx.hCau c ctx.hk fun d hdc => ?_
  rw [ctx.hNeedNext, P.progGet_shiftTriple]
  have h1 := hMax d hdc
  by_cases hm : progGet ((C.need c).get (0, 0, 0) (ctx.k3 + 1)) d ≤
      progGet ((C.need c).get (0, 0, 0) ctx.k3) d
  · have := (ctx.hQBounds d).1
    rw [P.progGet_shiftTriple] at this
    omega
  · have h2 : progGet ((C.need c).get (0, 0, 0) (ctx.k3 + 1)) d ≤
        progGet ((C.need wc).get (0, 0, 0) (wk + 1)) d := by omega
    have hNW := needN_at_shift P F ctx.hN wc ctx.z ctx.s (wk + 1) ctx.hzDisj ctx.hsLe
      ⟨ctx.hz0s, ctx.hz2s⟩
      ⟨fun h => by have := hwkWin.1 h; omega,
       fun h => by have := hwkWin.2.1 h; omega,
       fun h => by have := hwkWin.2.2 h; omega⟩
    have hMonoQ := needN_mono P F ctx.hN wc d hGe (ctx.hLe wc)
    have h3 := Nat.le_trans hMonoQ (ctx.hCau wc d)
    rw [hNW, P.progGet_shiftTriple] at h3
    omega

private theorem ctx_contra_bound {P sk0 sk1 sk2 C} {F : CertFacts P sk0 sk1 sk2 C}
    {N S io q sh c} (ctx : StepCtx P F N S io q sh c) (wc : Fin 3) (wk : Nat)
    (hwkWin : (ctx.z = 0 → wk < (P.preSk wc).length + 2 * (P.repSk wc).length) ∧
      (ctx.z = 1 → (P.preSk wc).length ≤ wk ∧ wk < (P.preSk wc).length + 2 * (P.repSk wc).length) ∧
      (ctx.z = 2 → (P.preSk wc).length + (P.repSk wc).length ≤ wk ∧ wk < P.lenN 3 wc))
    (hwkW1 : inZoneWin P ctx.z wc wk = true)
    (hqLe : progGet q wc ≤ wk + ctx.s * (P.repSk wc).length) :
    ∀ d : Fin 3, progGet q d ≤
      (if d == wc then wk
       else min (progGet ((C.hi c).get (0, 0, 0) ctx.k3) d)
         (progGet ((C.hi wc).get (0, 0, 0) wk) d)) + ctx.s * (P.repSk d).length := by
  intro d
  by_cases hdc : d = wc
  · subst hdc
    simp only [beq_self_eq_true, ↓reduceIte]
    exact hqLe
  · simp only [beq_false_of_ne hdc, Bool.false_eq_true, ↓reduceIte]
    have h1 := (ctx.hQBounds d).2
    rw [P.progGet_shiftTriple] at h1
    have hWHi := hiN_at_shift P F ctx.hN wc ctx.z ctx.s wk ctx.hzDisj ctx.hsLe
      ⟨ctx.hz0s, ctx.hz2s⟩
      ⟨hwkWin.1, hwkWin.2.1, fun h => ⟨(hwkWin.2.2 h).1, Nat.le_of_lt (hwkWin.2.2 h).2⟩⟩
    have hWkLeN := (prefixCounts_shift_in_win P ctx.hN wc (F.lrep_pos wc) ctx.z ctx.s wk
      ctx.hzDisj ctx.hsLe ⟨ctx.hz0s, ctx.hz2s⟩ hwkW1).1
    have h2 := hiN_sound P F ctx.hN wc d hWkLeN (ctx.hLe d)
      (Nat.le_trans (ctx.hCau d wc) hqLe)
    rw [hWHi, P.progGet_shiftTriple] at h2
    by_cases hMin : progGet ((C.hi c).get (0, 0, 0) ctx.k3) d ≤
        progGet ((C.hi wc).get (0, 0, 0) wk) d
    · rw [Nat.min_eq_left hMin]; omega
    · rw [Nat.min_eq_right (Nat.le_of_not_ge hMin)]; omega

private theorem skel_step_push {P sk0 sk1 sk2 C} {F : CertFacts P sk0 sk1 sk2 C}
    {N S io q sh c} (ctx : StepCtx P F N S io q sh c)
    (fid : FifoId) (idx3 : Nat) (any : Bool)
    (hOp3 : (P.fullSk 3 c)[ctx.k3]'(by rw [P.fullSk_length]; exact ctx.hk3Lt) =
      .push fid idx3 any)
    (hChk : checkStep3 P C c ctx.k3 (.push fid idx3 any) = true)
    (val : BitVec 32) (hw : (sh.fifos.get fid).writable = true)
    (ow : Option (BitVec 32))
    (hAt : (S fid)[idx3 + ctx.s * P.repDeltaF.get fid]? = some ow)
    (hMatchVal : OptWordMatch val ow) :
    P.IoInvWith C S N (progInc q c)
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) } := by
  have hEff := step_counts_effect P N q c ctx.hk
  rw [ctx.hSkEq, hOp3] at hEff
  dsimp only [checkStep3] at hChk
  simp only [Bool.and_eq_true] at hChk
  rcases hChk with ⟨_, ⟨⟨hPin, hTot3⟩, hCauChk⟩⟩
  simp only [beq_iff_eq] at hTot3
  have hTotLo := tot_shift_in_win P F ctx.hN ctx.z ctx.s ctx.hzDisj ctx.hsLe
    ⟨ctx.hz0s, ctx.hz2s⟩ ((C.need c).get (0, 0, 0) ctx.k3).1
    ((C.need c).get (0, 0, 0) ctx.k3).2.1 ((C.need c).get (0, 0, 0) ctx.k3).2.2
    (by simpa [progGet_0] using (ctx.hWin3 0).1)
    (by simpa [progGet_1] using (ctx.hWin3 1).1)
    (by simpa [progGet_2] using (ctx.hWin3 2).1)
  have hPinCore := ctx_pinned_count ctx (fun x => x.pu fid)
    (fun d {_ _} h => (prefixCounts_mono (P.fullSk N d) h).1 fid)
    (fun _ _ => CoreCounts.add_pu _ _ fid) (fun d hdc => by
      have hp := fin3All_true hPin d
      simp only [beq_false_of_ne hdc, Bool.false_or, beq_iff_eq] at hp
      exact hp)
  have hPuEq : P.totPu N q fid = idx3 + ctx.s * P.repDeltaF.get fid := by
    have h0 := hPinCore 0; have h1 := hPinCore 1; have h2 := hPinCore 2
    rw [progGet_0, progGet_0] at h0
    rw [progGet_1, progGet_1] at h1
    rw [progGet_2, progGet_2] at h2
    dsimp only [PeriodicSkel.totPu]
    rw [h0, h1, h2]
    dsimp only [PeriodicSkel.shiftTriple]
    have hL := hTotLo.1 fid
    dsimp only [PeriodicSkel.totPu, PeriodicSkel.shiftTriple] at hL
    omega
  have hCau' : P.CausalAt C N (progInc q c) := by
    split at hCauChk
    · next hSame =>
      refine causal_step_of_bound P F ctx.hN ctx.hLe ctx.hCau c ctx.hk fun d hdc => ?_
      have h1 := fin3All_true hSame d
      simp only [beq_false_of_ne hdc, Bool.false_or, decide_eq_true_eq] at h1
      rw [ctx.hNeedNext, P.progGet_shiftTriple]
      have := (ctx.hQBounds d).1
      rw [P.progGet_shiftTriple] at this
      omega
    · cases hW : (C.wit c).get none ctx.k3 with
      | none => rw [hW] at hCauChk; cases hCauChk
      | some w =>
        rcases w with ⟨wc, wk⟩
        rw [hW] at hCauChk
        simp only [Bool.and_eq_true] at hCauChk
        rcases hCauChk with ⟨⟨hIdx8, ⟨⟨⟨⟨_, hwkWin⟩, hwkW1⟩, _⟩, ⟨hWMax, hWMin⟩⟩⟩, hMaxPop⟩
        simp only [decide_eq_true_eq] at hIdx8 hMaxPop
        rw [← ctx.hzEq] at hwkWin hwkW1 hWMin
        have hWinU := witWin_unpack hwkWin
        refine ctx_causal_of_wit ctx wc wk hWinU (fun d hdc => ?_) ?_
        · have hm := fin3All_true hWMax d
          simp only [beq_false_of_ne hdc, Bool.false_or, decide_eq_true_eq] at hm
          exact hm
        · exact Classical.byContradiction fun hNotGe => by
            let bnd : Fin 3 → Nat := fun d =>
              if d == wc then wk
              else min (progGet ((C.hi c).get (0, 0, 0) ctx.k3) d)
                (progGet ((C.hi wc).get (0, 0, 0) wk) d)
            have hB := ctx_contra_bound ctx wc wk hWinU hwkW1 (by omega)
            have hB0 := hB 0; have hB1 := hB 1; have hB2 := hB 2
            rw [progGet_0] at hB0; rw [progGet_1] at hB1; rw [progGet_2] at hB2
            have hInW : ∀ d : Fin 3, inZoneWin P ctx.z d (bnd d) = true := fun d => by
              dsimp only [bnd]
              by_cases hd : d = wc
              · subst hd; simp only [beq_self_eq_true, ↓reduceIte]; exact hwkW1
              · simp only [beq_false_of_ne hd, Bool.false_eq_true, ↓reduceIte]
                exact fin3All_true hWMin d
            have hTotB := tot_shift_in_win P F ctx.hN ctx.z ctx.s ctx.hzDisj ctx.hsLe
              ⟨ctx.hz0s, ctx.hz2s⟩ (bnd 0) (bnd 1) (bnd 2) (hInW 0) (hInW 1) (hInW 2)
            have hPoLe : P.totPo N q fid ≤
                ((C.cnt 0).get .zero (bnd 0)).po fid + ((C.cnt 1).get .zero (bnd 1)).po fid +
                  ((C.cnt 2).get .zero (bnd 2)).po fid + ctx.s * P.repDeltaF.get fid := by
              rw [← hTotB.2.1 fid]
              dsimp only [PeriodicSkel.totPo, PeriodicSkel.shiftTriple]
              exact sum3_le
                ((prefixCounts_mono (P.fullSk N 0) hB0).2.1 fid)
                ((prefixCounts_mono (P.fullSk N 1) hB1).2.1 fid)
                ((prefixCounts_mono (P.fullSk N 2) hB2).2.1 fid)
            have hFifoLen := sharedSliceMatch_fifo_len ctx.hSlice fid
            simp only [BioFifo.writable, decide_eq_true_eq] at hw
            dsimp only [bnd] at hPoLe
            omega
  have hSlice' := sharedSliceMatch_push ctx.hSlice fid val hw (by rw [hPuEq]; exact hAt) hMatchVal
  refine ⟨ctx.hLe', hCau', fun b => ?_, sharedSliceMatch_congr (fun f => ?_) (fun f => ?_)
    (fun b => ?_) hSlice'⟩
  · have h1 := hEff.2.2.1 b
    have h2 := hEff.2.2.2 b
    simp only [shiftSkelOp] at h1 h2
    rw [h1, h2]
    exact ctx.hEvBnd b
  · have h := hEff.2.1 f; simp only [shiftSkelOp] at h; exact h.symm
  · have h := hEff.1 f; simp only [shiftSkelOp] at h; exact h.symm
  · have h1 := hEff.2.2.1 b; have h2 := hEff.2.2.2 b
    simp only [shiftSkelOp] at h1 h2; rw [h1, h2]

private theorem skel_step_pop {P sk0 sk1 sk2 C} {F : CertFacts P sk0 sk1 sk2 C}
    {N S io q sh c} (ctx : StepCtx P F N S io q sh c)
    (fid : FifoId) (idx3 : Nat) (val : BitVec 32)
    (hOp3 : (P.fullSk 3 c)[ctx.k3]'(by rw [P.fullSk_length]; exact ctx.hk3Lt) = .pop fid idx3)
    (hChk : checkStep3 P C c ctx.k3 (.pop fid idx3) = true)
    (hr : (sh.fifos.get fid).readable = true)
    (hAt : (S fid)[idx3 + ctx.s * P.repDeltaF.get fid]? = some (some val)) :
    (∃ rest, (sh.fifos.get fid).entries = val :: rest) ∧
    P.IoInvWith C S N (progInc q c)
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } := by
  have hEff := step_counts_effect P N q c ctx.hk
  rw [ctx.hSkEq, hOp3] at hEff
  dsimp only [checkStep3] at hChk
  simp only [Bool.and_eq_true] at hChk
  rcases hChk with ⟨_, ⟨⟨hPin, hTot3⟩, hCauChk⟩⟩
  simp only [beq_iff_eq] at hTot3
  have hTotLo := tot_shift_in_win P F ctx.hN ctx.z ctx.s ctx.hzDisj ctx.hsLe
    ⟨ctx.hz0s, ctx.hz2s⟩ ((C.need c).get (0, 0, 0) ctx.k3).1
    ((C.need c).get (0, 0, 0) ctx.k3).2.1 ((C.need c).get (0, 0, 0) ctx.k3).2.2
    (by simpa [progGet_0] using (ctx.hWin3 0).1)
    (by simpa [progGet_1] using (ctx.hWin3 1).1)
    (by simpa [progGet_2] using (ctx.hWin3 2).1)
  have hPinCore := ctx_pinned_count ctx (fun x => x.po fid)
    (fun d {_ _} h => (prefixCounts_mono (P.fullSk N d) h).2.1 fid)
    (fun _ _ => CoreCounts.add_po _ _ fid) (fun d hdc => by
      have hp := fin3All_true hPin d
      simp only [beq_false_of_ne hdc, Bool.false_or, beq_iff_eq] at hp
      exact hp)
  have hPoEq : P.totPo N q fid = idx3 + ctx.s * P.repDeltaF.get fid := by
    have h0 := hPinCore 0; have h1 := hPinCore 1; have h2 := hPinCore 2
    rw [progGet_0, progGet_0] at h0
    rw [progGet_1, progGet_1] at h1
    rw [progGet_2, progGet_2] at h2
    dsimp only [PeriodicSkel.totPo]
    rw [h0, h1, h2]
    dsimp only [PeriodicSkel.shiftTriple]
    have hL := hTotLo.2.1 fid
    dsimp only [PeriodicSkel.totPo, PeriodicSkel.shiftTriple] at hL
    omega
  have ⟨hEnt, hSlice'⟩ := sharedSliceMatch_pop ctx.hSlice fid val hr (by rw [hPoEq]; exact hAt)
  have hCau' : P.CausalAt C N (progInc q c) := by
    split at hCauChk
    · next hSame =>
      refine causal_step_of_bound P F ctx.hN ctx.hLe ctx.hCau c ctx.hk fun d hdc => ?_
      have h1 := fin3All_true hSame d
      simp only [beq_false_of_ne hdc, Bool.false_or, decide_eq_true_eq] at h1
      rw [ctx.hNeedNext, P.progGet_shiftTriple]
      have := (ctx.hQBounds d).1
      rw [P.progGet_shiftTriple] at this
      omega
    · cases hW : (C.wit c).get none ctx.k3 with
      | none => rw [hW] at hCauChk; cases hCauChk
      | some w =>
        rcases w with ⟨wc, wk⟩
        rw [hW] at hCauChk
        simp only [Bool.and_eq_true] at hCauChk
        rcases hCauChk with ⟨⟨⟨⟨⟨_, hwkWin⟩, hwkW1⟩, _⟩, ⟨hWMax, hWMin⟩⟩, hMaxPu⟩
        simp only [decide_eq_true_eq] at hMaxPu
        rw [← ctx.hzEq] at hwkWin hwkW1 hWMin
        have hWinU := witWin_unpack hwkWin
        refine ctx_causal_of_wit ctx wc wk hWinU (fun d hdc => ?_) ?_
        · have hm := fin3All_true hWMax d
          simp only [beq_false_of_ne hdc, Bool.false_or, decide_eq_true_eq] at hm
          exact hm
        · exact Classical.byContradiction fun hNotGe => by
            let bnd : Fin 3 → Nat := fun d =>
              if d == wc then wk
              else min (progGet ((C.hi c).get (0, 0, 0) ctx.k3) d)
                (progGet ((C.hi wc).get (0, 0, 0) wk) d)
            have hB := ctx_contra_bound ctx wc wk hWinU hwkW1 (by omega)
            have hB0 := hB 0; have hB1 := hB 1; have hB2 := hB 2
            rw [progGet_0] at hB0; rw [progGet_1] at hB1; rw [progGet_2] at hB2
            have hInW : ∀ d : Fin 3, inZoneWin P ctx.z d (bnd d) = true := fun d => by
              dsimp only [bnd]
              by_cases hd : d = wc
              · subst hd; simp only [beq_self_eq_true, ↓reduceIte]; exact hwkW1
              · simp only [beq_false_of_ne hd, Bool.false_eq_true, ↓reduceIte]
                exact fin3All_true hWMin d
            have hTotB := tot_shift_in_win P F ctx.hN ctx.z ctx.s ctx.hzDisj ctx.hsLe
              ⟨ctx.hz0s, ctx.hz2s⟩ (bnd 0) (bnd 1) (bnd 2) (hInW 0) (hInW 1) (hInW 2)
            have hPuLe : P.totPu N q fid ≤
                P.initPush.get fid + ((C.cnt 0).get .zero (bnd 0)).pu fid +
                  ((C.cnt 1).get .zero (bnd 1)).pu fid + ((C.cnt 2).get .zero (bnd 2)).pu fid +
                  ctx.s * P.repDeltaF.get fid := by
              rw [← hTotB.1 fid]
              dsimp only [PeriodicSkel.totPu, PeriodicSkel.shiftTriple]
              dsimp only [bnd] at hB0 hB1 hB2 ⊢
              have := sum3_le
                ((prefixCounts_mono (P.fullSk N 0) hB0).1 fid)
                ((prefixCounts_mono (P.fullSk N 1) hB1).1 fid)
                ((prefixCounts_mono (P.fullSk N 2) hB2).1 fid)
              omega
            have hFifoLen := sharedSliceMatch_fifo_len ctx.hSlice fid
            rcases hEnt with ⟨_, hEntEq⟩
            rw [hEntEq] at hFifoLen
            simp only [List.length_cons] at hFifoLen
            dsimp only [bnd] at hPuLe
            omega
  refine ⟨hEnt, ctx.hLe', hCau', fun b => ?_, sharedSliceMatch_congr (fun f => ?_) (fun f => ?_)
    (fun b => ?_) hSlice'⟩
  · have h1 := hEff.2.2.1 b; have h2 := hEff.2.2.2 b
    simp only [shiftSkelOp] at h1 h2; rw [h1, h2]; exact ctx.hEvBnd b
  · have h := hEff.2.1 f; simp only [shiftSkelOp] at h; exact h.symm
  · have h := hEff.1 f; simp only [shiftSkelOp] at h; exact h.symm
  · have h1 := hEff.2.2.1 b; have h2 := hEff.2.2.2 b
    simp only [shiftSkelOp] at h1 h2; rw [h1, h2]

private theorem skel_step_evPin {P sk0 sk1 sk2 C} {F : CertFacts P sk0 sk1 sk2 C}
    {N S io q sh c} (ctx : StepCtx P F N S io q sh c) (b : Fin 5) (isSet : Bool)
    (hOp3 : (P.fullSk 3 c)[ctx.k3]'(by rw [P.fullSk_length]; exact ctx.hk3Lt) =
      if isSet then .evSet b else .evClr b)
    (hChk : checkStep3 P C c ctx.k3 (if isSet then .evSet b else .evClr b) = true) :
    P.IoInvWith C S N (progInc q c)
      (if isSet then { sh with eventBits := sh.eventBits ||| evMask24 b }
       else { sh with eventBits := sh.eventBits &&& ~~~evMask24 b }) := by
  have hEff := step_counts_effect P N q c ctx.hk
  rw [ctx.hSkEq, hOp3] at hEff
  have hTotLo := tot_shift_in_win P F ctx.hN ctx.z ctx.s ctx.hzDisj ctx.hsLe
    ⟨ctx.hz0s, ctx.hz2s⟩ ((C.need c).get (0, 0, 0) ctx.k3).1
    ((C.need c).get (0, 0, 0) ctx.k3).2.1 ((C.need c).get (0, 0, 0) ctx.k3).2.2
    (by simpa [progGet_0] using (ctx.hWin3 0).1)
    (by simpa [progGet_1] using (ctx.hWin3 1).1)
    (by simpa [progGet_2] using (ctx.hWin3 2).1)
  cases isSet with
  | true =>
    simp only [↓reduceIte] at hChk hEff ⊢
    dsimp only [checkStep3] at hChk
    simp only [Bool.and_eq_true] at hChk
    rcases hChk with ⟨_, ⟨⟨hSame, hPin⟩, hEqEsEc⟩⟩
    simp only [beq_iff_eq] at hEqEsEc
    have hEsPin := ctx_pinned_count ctx (fun x => x.es b)
      (fun d {_ _} h => (prefixCounts_mono (P.fullSk N d) h).2.2.1 b)
      (fun _ _ => CoreCounts.add_es _ _ b) (fun d hdc => by
        have hp := fin3All_true hPin d
        simp only [beq_false_of_ne hdc, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hp
        exact hp.1)
    have hEcPin := ctx_pinned_count ctx (fun x => x.ec b)
      (fun d {_ _} h => (prefixCounts_mono (P.fullSk N d) h).2.2.2 b)
      (fun _ _ => CoreCounts.add_ec _ _ b) (fun d hdc => by
        have hp := fin3All_true hPin d
        simp only [beq_false_of_ne hdc, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hp
        exact hp.2)
    have hEsEc : P.totEs N q b = P.totEc N q b := by
      have hs0 := hEsPin 0; have hs1 := hEsPin 1; have hs2 := hEsPin 2
      have hc0 := hEcPin 0; have hc1 := hEcPin 1; have hc2 := hEcPin 2
      rw [progGet_0, progGet_0] at hs0 hc0
      rw [progGet_1, progGet_1] at hs1 hc1
      rw [progGet_2, progGet_2] at hs2 hc2
      dsimp only [PeriodicSkel.totEs, PeriodicSkel.totEc]
      rw [hs0, hs1, hs2, hc0, hc1, hc2]
      dsimp only [PeriodicSkel.shiftTriple]
      have hA := hTotLo.2.2.1 b; have hB := hTotLo.2.2.2 b
      dsimp only [PeriodicSkel.totEs, PeriodicSkel.totEc, PeriodicSkel.shiftTriple] at hA hB
      omega
    have hCau' := causal_step_of_bound P F ctx.hN ctx.hLe ctx.hCau c ctx.hk fun d hdc => by
      have h1 := fin3All_true hSame d
      simp only [beq_false_of_ne hdc, Bool.false_or, decide_eq_true_eq] at h1
      rw [ctx.hNeedNext, P.progGet_shiftTriple]
      have := (ctx.hQBounds d).1; rw [P.progGet_shiftTriple] at this; omega
    have hSlice' := sharedSliceMatch_evSet ctx.hSlice b
    refine ⟨ctx.hLe', hCau', fun b' => ?_, sharedSliceMatch_congr (fun f => ?_) (fun f => ?_)
      (fun b' => ?_) hSlice'⟩
    · have h1 := hEff.2.2.1 b'; have h2 := hEff.2.2.2 b'
      simp only [shiftSkelOp] at h1 h2; rw [h1, h2]
      by_cases hbb : b' = b
      · subst hbb; simp only [↓reduceIte]; omega
      · simp only [hbb, ↓reduceIte]; exact ctx.hEvBnd b'
    · have h := hEff.2.1 f; simp only [shiftSkelOp] at h; exact h.symm
    · have h := hEff.1 f; simp only [shiftSkelOp] at h; exact h.symm
    · have h1 := hEff.2.2.1 b'; have h2 := hEff.2.2.2 b'
      simp only [shiftSkelOp, flagSet] at h1 h2 ⊢; rw [h1, h2]
      by_cases hbb : b' = b
      · subst hbb; simp only [↓reduceIte, hEsEc, decide_true]
      · simp only [hbb, ↓reduceIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hChk hEff ⊢
    dsimp only [checkStep3] at hChk
    simp only [Bool.and_eq_true] at hChk
    rcases hChk with ⟨_, ⟨⟨hSame, hPin⟩, hEqEsEc⟩⟩
    simp only [beq_iff_eq] at hEqEsEc
    have hEsPin := ctx_pinned_count ctx (fun x => x.es b)
      (fun d {_ _} h => (prefixCounts_mono (P.fullSk N d) h).2.2.1 b)
      (fun _ _ => CoreCounts.add_es _ _ b) (fun d hdc => by
        have hp := fin3All_true hPin d
        simp only [beq_false_of_ne hdc, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hp
        exact hp.1)
    have hEcPin := ctx_pinned_count ctx (fun x => x.ec b)
      (fun d {_ _} h => (prefixCounts_mono (P.fullSk N d) h).2.2.2 b)
      (fun _ _ => CoreCounts.add_ec _ _ b) (fun d hdc => by
        have hp := fin3All_true hPin d
        simp only [beq_false_of_ne hdc, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hp
        exact hp.2)
    have hEsEc : P.totEs N q b = P.totEc N q b + 1 := by
      have hs0 := hEsPin 0; have hs1 := hEsPin 1; have hs2 := hEsPin 2
      have hc0 := hEcPin 0; have hc1 := hEcPin 1; have hc2 := hEcPin 2
      rw [progGet_0, progGet_0] at hs0 hc0
      rw [progGet_1, progGet_1] at hs1 hc1
      rw [progGet_2, progGet_2] at hs2 hc2
      dsimp only [PeriodicSkel.totEs, PeriodicSkel.totEc]
      rw [hs0, hs1, hs2, hc0, hc1, hc2]
      dsimp only [PeriodicSkel.shiftTriple]
      have hA := hTotLo.2.2.1 b; have hB := hTotLo.2.2.2 b
      dsimp only [PeriodicSkel.totEs, PeriodicSkel.totEc, PeriodicSkel.shiftTriple] at hA hB
      omega
    have hCau' := causal_step_of_bound P F ctx.hN ctx.hLe ctx.hCau c ctx.hk fun d hdc => by
      have h1 := fin3All_true hSame d
      simp only [beq_false_of_ne hdc, Bool.false_or, decide_eq_true_eq] at h1
      rw [ctx.hNeedNext, P.progGet_shiftTriple]
      have := (ctx.hQBounds d).1; rw [P.progGet_shiftTriple] at this; omega
    have hSlice' := sharedSliceMatch_evClr ctx.hSlice b
    refine ⟨ctx.hLe', hCau', fun b' => ?_, sharedSliceMatch_congr (fun f => ?_) (fun f => ?_)
      (fun b' => ?_) hSlice'⟩
    · have h1 := hEff.2.2.1 b'; have h2 := hEff.2.2.2 b'
      simp only [shiftSkelOp] at h1 h2; rw [h1, h2]
      by_cases hbb : b' = b
      · subst hbb; simp only [↓reduceIte]; omega
      · simp only [hbb, ↓reduceIte]; exact ctx.hEvBnd b'
    · have h := hEff.2.1 f; simp only [shiftSkelOp] at h; exact h.symm
    · have h := hEff.1 f; simp only [shiftSkelOp] at h; exact h.symm
    · have h1 := hEff.2.2.1 b'; have h2 := hEff.2.2.2 b'
      simp only [shiftSkelOp, flagSet] at h1 h2 ⊢; rw [h1, h2]
      by_cases hbb : b' = b
      · subst hbb
        simp only [↓reduceIte, hEsEc]
        exact (decide_eq_false_iff_not.mpr (by omega)).symm
      · simp only [hbb, ↓reduceIte]

private theorem skel_step_evWait {P sk0 sk1 sk2 C} {F : CertFacts P sk0 sk1 sk2 C}
    {N S io q sh c} (ctx : StepCtx P F N S io q sh c) (b : Fin 5)
    (hOp3 : (P.fullSk 3 c)[ctx.k3]'(by rw [P.fullSk_length]; exact ctx.hk3Lt) = .evWait b)
    (hChk : checkStep3 P C c ctx.k3 (.evWait b) = true)
    (hNz : (evMask32 b &&& sh.aggregatedEvents) ≠ 0#32) :
    P.IoInvWith C S N (progInc q c) sh := by
  have hEff := step_counts_effect P N q c ctx.hk
  rw [ctx.hSkEq, hOp3] at hEff
  dsimp only [checkStep3] at hChk
  simp only [Bool.and_eq_true] at hChk
  have hOpChk := hChk.2
  have hTotLo := tot_shift_in_win P F ctx.hN ctx.z ctx.s ctx.hzDisj ctx.hsLe
    ⟨ctx.hz0s, ctx.hz2s⟩ ((C.need c).get (0, 0, 0) ctx.k3).1
    ((C.need c).get (0, 0, 0) ctx.k3).2.1 ((C.need c).get (0, 0, 0) ctx.k3).2.2
    (by simpa [progGet_0] using (ctx.hWin3 0).1)
    (by simpa [progGet_1] using (ctx.hWin3 1).1)
    (by simpa [progGet_2] using (ctx.hWin3 2).1)
  have hFlagTrue : P.totEs N q b = P.totEc N q b + 1 :=
    of_decide_eq_true ((evWait_ne_zero_iff sh _ b ctx.hSlice.2.1).mp hNz)
  have hCau' : P.CausalAt C N (progInc q c) := by
    split at hOpChk
    · next hSame =>
      refine causal_step_of_bound P F ctx.hN ctx.hLe ctx.hCau c ctx.hk fun d hdc => ?_
      have h1 := fin3All_true hSame d
      simp only [beq_false_of_ne hdc, Bool.false_or, decide_eq_true_eq] at h1
      rw [ctx.hNeedNext, P.progGet_shiftTriple]
      have := (ctx.hQBounds d).1; rw [P.progGet_shiftTriple] at this; omega
    · cases hW : (C.wit c).get none ctx.k3 with
      | none => rw [hW] at hOpChk; cases hOpChk
      | some w =>
        rcases w with ⟨wc, wk⟩
        rw [hW] at hOpChk
        simp only [Bool.and_eq_true] at hOpChk
        rcases hOpChk with ⟨⟨⟨⟨⟨_, hwkWin⟩, hwkW1⟩, _⟩, ⟨hWMax, hWMin⟩⟩, hMaxSet⟩
        simp only [decide_eq_true_eq] at hMaxSet
        rw [← ctx.hzEq] at hwkWin hwkW1 hWMin
        have hWinU := witWin_unpack hwkWin
        refine ctx_causal_of_wit ctx wc wk hWinU (fun d hdc => ?_) ?_
        · have hm := fin3All_true hWMax d
          simp only [beq_false_of_ne hdc, Bool.false_or, decide_eq_true_eq] at hm
          exact hm
        · exact Classical.byContradiction fun hNotGe => by
            let bnd : Fin 3 → Nat := fun d =>
              if d == wc then wk
              else min (progGet ((C.hi c).get (0, 0, 0) ctx.k3) d)
                (progGet ((C.hi wc).get (0, 0, 0) wk) d)
            have hB := ctx_contra_bound ctx wc wk hWinU hwkW1 (by omega)
            have hB0 := hB 0; have hB1 := hB 1; have hB2 := hB 2
            rw [progGet_0] at hB0; rw [progGet_1] at hB1; rw [progGet_2] at hB2
            have hQ0 := (ctx.hQBounds 0).1; have hQ1 := (ctx.hQBounds 1).1
            have hQ2 := (ctx.hQBounds 2).1
            rw [progGet_0, progGet_0] at hQ0
            rw [progGet_1, progGet_1] at hQ1
            rw [progGet_2, progGet_2] at hQ2
            have hInW : ∀ d : Fin 3, inZoneWin P ctx.z d (bnd d) = true := fun d => by
              dsimp only [bnd]
              by_cases hd : d = wc
              · subst hd; simp only [beq_self_eq_true, ↓reduceIte]; exact hwkW1
              · simp only [beq_false_of_ne hd, Bool.false_eq_true, ↓reduceIte]
                exact fin3All_true hWMin d
            have hTotB := tot_shift_in_win P F ctx.hN ctx.z ctx.s ctx.hzDisj ctx.hsLe
              ⟨ctx.hz0s, ctx.hz2s⟩ (bnd 0) (bnd 1) (bnd 2) (hInW 0) (hInW 1) (hInW 2)
            have hEsLe : P.totEs N q b ≤
                ((C.cnt 0).get .zero (bnd 0)).es b + ((C.cnt 1).get .zero (bnd 1)).es b +
                  ((C.cnt 2).get .zero (bnd 2)).es b +
                  ctx.s * ((listCounts (P.repSk 0)).es b + (listCounts (P.repSk 1)).es b +
                    (listCounts (P.repSk 2)).es b) := by
              rw [← hTotB.2.2.1 b]
              dsimp only [PeriodicSkel.totEs, PeriodicSkel.shiftTriple]
              exact sum3_le
                ((prefixCounts_mono (P.fullSk N 0) hB0).2.2.1 b)
                ((prefixCounts_mono (P.fullSk N 1) hB1).2.2.1 b)
                ((prefixCounts_mono (P.fullSk N 2) hB2).2.2.1 b)
            have hEcGe : ((C.cnt 0).get .zero ((C.need c).get (0, 0, 0) ctx.k3).1).ec b +
                ((C.cnt 1).get .zero ((C.need c).get (0, 0, 0) ctx.k3).2.1).ec b +
                ((C.cnt 2).get .zero ((C.need c).get (0, 0, 0) ctx.k3).2.2).ec b +
                ctx.s * ((listCounts (P.repSk 0)).es b + (listCounts (P.repSk 1)).es b +
                  (listCounts (P.repSk 2)).es b) ≤ P.totEc N q b := by
              rw [← hTotLo.2.2.2 b]
              dsimp only [PeriodicSkel.totEc, PeriodicSkel.shiftTriple]
              exact sum3_le
                ((prefixCounts_mono (P.fullSk N 0) hQ0).2.2.2 b)
                ((prefixCounts_mono (P.fullSk N 1) hQ1).2.2.2 b)
                ((prefixCounts_mono (P.fullSk N 2) hQ2).2.2.2 b)
            dsimp only [bnd] at hEsLe
            omega
  refine ⟨ctx.hLe', hCau', fun b' => ?_, sharedSliceMatch_congr (fun f => ?_) (fun f => ?_)
    (fun b' => ?_) ctx.hSlice⟩
  · have h1 := hEff.2.2.1 b'; have h2 := hEff.2.2.2 b'
    simp only [shiftSkelOp] at h1 h2; rw [h1, h2]; exact ctx.hEvBnd b'
  · have h := hEff.2.1 f; simp only [shiftSkelOp] at h; exact h.symm
  · have h := hEff.1 f; simp only [shiftSkelOp] at h; exact h.symm
  · have h1 := hEff.2.2.1 b'; have h2 := hEff.2.2.2 b'
    simp only [shiftSkelOp] at h1 h2; rw [h1, h2]

private theorem skel_ioStepOk (P : PeriodicSkel) {sk0 sk1 sk2 C}
    (F : CertFacts P sk0 sk1 sk2 C) {N : Nat} (hN : 3 ≤ N)
    (S : FifoId → List (Option (BitVec 32))) (io : Fin 3 → List BioIoOp)
    (hMatch : ∀ c : Fin 3, SkelMatchList S (io c) (P.fullSk N c)) :
    IoStepOk io (P.IoInvWith C S N) := by
  intro q sh c hq hInv
  dsimp only
  obtain ⟨ctx, hStep3⟩ := mkStepCtx P F hN S io hMatch hq hInv
  have hM := ctx.hOpMatch
  rw [ctx.hSkEq] at hM
  cases hOp3 : (P.fullSk 3 c)[ctx.k3]'(by rw [P.fullSk_length]; exact ctx.hk3Lt) with
  | push fid idx3 any =>
    rw [hOp3] at hM hStep3
    cases hOpIo : (io c)[progGet q c]'hq with
    | fifoPush fid' val =>
      rw [hOpIo] at hM
      cases any with
      | true => cases hM
      | false =>
        simp only [shiftSkelOp, opMatchesSkel, scaleVec4_get] at hM
        rcases hM with ⟨rfl, hAtS⟩
        intro hw
        exact skel_step_push ctx fid' idx3 false hOp3 hStep3 val hw (some val) hAtS rfl
    | fifoPushAny fid' =>
      rw [hOpIo] at hM
      cases any with
      | false => cases hM
      | true =>
        simp only [shiftSkelOp, opMatchesSkel, scaleVec4_get] at hM
        rcases hM with ⟨rfl, hAtS⟩
        intro hw val
        exact skel_step_push ctx fid' idx3 true hOp3 hStep3 val hw none hAtS trivial
    | pure | readClk | fifoPop _ _ | evSet _ | evClr _ | evWait _ | halt =>
      rw [hOpIo] at hM; cases any <;> cases hM
  | pop fid idx3 =>
    rw [hOp3] at hM hStep3
    cases hOpIo : (io c)[progGet q c]'hq with
    | fifoPop fid' val =>
      rw [hOpIo] at hM
      simp only [shiftSkelOp, opMatchesSkel, scaleVec4_get] at hM
      rcases hM with ⟨rfl, hAtS⟩
      intro hr
      exact skel_step_pop ctx fid' idx3 val hOp3 hStep3 hr hAtS
    | pure | readClk | fifoPush _ _ | fifoPushAny _ | evSet _ | evClr _ | evWait _ | halt =>
      rw [hOpIo] at hM; cases hM
  | evSet b =>
    rw [hOp3] at hM hStep3
    cases hOpIo : (io c)[progGet q c]'hq with
    | evSet mask =>
      rw [hOpIo] at hM
      simp only [shiftSkelOp, opMatchesSkel] at hM
      subst hM
      exact skel_step_evPin ctx b true hOp3 hStep3
    | pure | readClk | fifoPush _ _ | fifoPushAny _ | fifoPop _ _ | evClr _ | evWait _ | halt =>
      rw [hOpIo] at hM; cases hM
  | evClr b =>
    rw [hOp3] at hM hStep3
    cases hOpIo : (io c)[progGet q c]'hq with
    | evClr mask =>
      rw [hOpIo] at hM
      simp only [shiftSkelOp, opMatchesSkel] at hM
      subst hM
      exact skel_step_evPin ctx b false hOp3 hStep3
    | pure | readClk | fifoPush _ _ | fifoPushAny _ | fifoPop _ _ | evSet _ | evWait _ | halt =>
      rw [hOpIo] at hM; cases hM
  | evWait b =>
    rw [hOp3] at hM hStep3
    cases hOpIo : (io c)[progGet q c]'hq with
    | evWait mask =>
      rw [hOpIo] at hM
      simp only [shiftSkelOp, opMatchesSkel] at hM
      subst hM
      intro hNz
      exact skel_step_evWait ctx b hOp3 hStep3 hNz
    | pure | readClk | fifoPush _ _ | fifoPushAny _ | fifoPop _ _ | evSet _ | evClr _ | halt =>
      rw [hOpIo] at hM; cases hM
  | halt =>
    rw [hOp3] at hM hStep3
    cases hOpIo : (io c)[progGet q c]'hq with
    | halt =>
      have hEff := step_counts_effect P N q c ctx.hk
      rw [ctx.hSkEq, hOp3] at hEff
      dsimp only [checkStep3] at hStep3
      simp only [Bool.and_eq_true, beq_iff_eq] at hStep3
      rcases hStep3 with ⟨_, ⟨⟨hc0, _⟩, hSame⟩⟩
      have hCau' := causal_step_of_bound P F ctx.hN ctx.hLe ctx.hCau c ctx.hk fun d hdc => by
        have h1 := fin3All_true hSame d
        simp only [beq_false_of_ne hdc, Bool.false_or, decide_eq_true_eq] at h1
        rw [ctx.hNeedNext, P.progGet_shiftTriple]
        have := (ctx.hQBounds d).1; rw [P.progGet_shiftTriple] at this; omega
      refine ⟨hc0, ctx.hLe', hCau', fun b' => ?_, sharedSliceMatch_congr (fun f => ?_)
        (fun f => ?_) (fun b' => ?_) ctx.hSlice⟩
      · have h1 := hEff.2.2.1 b'; have h2 := hEff.2.2.2 b'
        simp only [shiftSkelOp] at h1 h2; rw [h1, h2]; exact ctx.hEvBnd b'
      · have h := hEff.2.1 f; simp only [shiftSkelOp] at h; exact h.symm
      · have h := hEff.1 f; simp only [shiftSkelOp] at h; exact h.symm
      · have h1 := hEff.2.2.1 b'; have h2 := hEff.2.2.2 b'
        simp only [shiftSkelOp] at h1 h2; rw [h1, h2]
    | pure | readClk | fifoPush _ _ | fifoPushAny _ | fifoPop _ _ | evSet _ | evClr _ | evWait _ =>
      rw [hOpIo] at hM; cases hM

private theorem ioSchedUnblocked_append {io : Fin 3 → List BioIoOp}
    {IoInv : Nat × Nat × Nat → BioSharedState → Prop}
    {s₁ s₂ : List (Fin 3)} {q : Nat × Nat × Nat}
    (h₁ : IoSchedUnblocked io IoInv s₁ q)
    (h₂ : IoSchedUnblocked io IoInv s₂ (schedProgress s₁ q)) :
    IoSchedUnblocked io IoInv (s₁ ++ s₂) q := by
  induction s₁ generalizing q with
  | nil => exact h₂
  | cons c rest ih =>
    rcases h₁ with ⟨hq, hG, hRest⟩
    have hP : schedProgress (c :: rest) q = schedProgress rest (progInc q c) := by
      rcases c with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ => rfl
    rw [hP] at h₂
    exact ⟨hq, hG, ih hRest h₂⟩

private def schedStepOk (P : PeriodicSkel) (skT : Fin 3 → BTree SkelOp) (C : SkelCert3)
    (q : Nat × Nat × Nat) (c : Fin 3) : Bool :=
  match (skT c).get .halt (progGet q c) with
  | .push f _ _ => decide (
      (P.initPush.get f + ((C.cnt 0).get .zero q.1).pu f +
        ((C.cnt 1).get .zero q.2.1).pu f + ((C.cnt 2).get .zero q.2.2).pu f) -
      (((C.cnt 0).get .zero q.1).po f + ((C.cnt 1).get .zero q.2.1).po f +
        ((C.cnt 2).get .zero q.2.2).po f) < bioFifoDepth)
  | .pop f _ => decide (
      (((C.cnt 0).get .zero q.1).po f + ((C.cnt 1).get .zero q.2.1).po f +
        ((C.cnt 2).get .zero q.2.2).po f) <
      (P.initPush.get f + ((C.cnt 0).get .zero q.1).pu f +
        ((C.cnt 1).get .zero q.2.1).pu f + ((C.cnt 2).get .zero q.2.2).pu f))
  | .evWait b =>
      (((C.cnt 0).get .zero q.1).es b + ((C.cnt 1).get .zero q.2.1).es b +
        ((C.cnt 2).get .zero q.2.2).es b) ==
      (((C.cnt 0).get .zero q.1).ec b + ((C.cnt 1).get .zero q.2.1).ec b +
        ((C.cnt 2).get .zero q.2.2).ec b) + 1
  | _ => true

private theorem checkSchedFrag_nil_iff (P : PeriodicSkel) (skT : Fin 3 → BTree SkelOp)
    (C : SkelCert3) (a b : Nat × Nat × Nat) :
    checkSchedFrag P skT C [] a = some b ↔ a = b := by
  simp [checkSchedFrag]

private theorem checkSchedFrag_cons_iff (P : PeriodicSkel) (skT : Fin 3 → BTree SkelOp)
    (C : SkelCert3) (c : Fin 3) (rest : List (Fin 3)) (a b : Nat × Nat × Nat) :
    checkSchedFrag P skT C (c :: rest) a = some b ↔
      progGet a c < P.lenN 3 c ∧ schedStepOk P skT C a c = true ∧
      checkSchedFrag P skT C rest (progInc a c) = some b := by
  unfold checkSchedFrag
  rw [List.foldlM_cons]
  by_cases hlt : progGet a c < P.lenN 3 c
  · have hEq : (if progGet a c < P.lenN 3 c then
        if schedStepOk P skT C a c then some (progInc a c) else none else none) =
        if schedStepOk P skT C a c then some (progInc a c) else none := by
      simp only [hlt, ↓reduceIte]
    change (if progGet a c < P.lenN 3 c then
        if schedStepOk P skT C a c then some (progInc a c) else none else none) >>=
        (fun x => List.foldlM _ x rest) = some b ↔ _
    rw [hEq]
    cases hok : schedStepOk P skT C a c
    · simp [hlt]
    · simp [hlt]
  · change (if progGet a c < P.lenN 3 c then
        if schedStepOk P skT C a c then some (progInc a c) else none else none) >>=
        (fun x => List.foldlM _ x rest) = some b ↔ _
    simp [hlt]

private theorem checkSchedFrag_mono (P : PeriodicSkel) (skT : Fin 3 → BTree SkelOp)
    (C : SkelCert3) (l : List (Fin 3)) (a b : Nat × Nat × Nat)
    (h : checkSchedFrag P skT C l a = some b) :
    ∀ d : Fin 3, progGet a d ≤ progGet b d := by
  induction l generalizing a with
  | nil =>
    intro d
    rw [(checkSchedFrag_nil_iff P skT C a b).mp h]
    exact Nat.le_refl _
  | cons c' r' ih =>
    intro d
    obtain ⟨_, _, hRest⟩ := (checkSchedFrag_cons_iff P skT C c' r' a b).mp h
    have hm := ih _ hRest d
    by_cases hd : d = c'
    · subst hd; rw [progGet_inc_same_ks] at hm; omega
    · rw [progGet_inc_ne_ks _ hd] at hm; exact hm

private theorem schedFrag_shift (P : PeriodicSkel) {sk0 sk1 sk2 C}
    (F : CertFacts P sk0 sk1 sk2 C) (r : Nat) (hr : r ≤ 2) :
    let skT : Fin 3 → BTree SkelOp := fun c => match c.val with | 0 => sk0 | 1 => sk1 | _ => sk2
    ∀ (l : List (Fin 3)) (a b : Nat × Nat × Nat),
      (∀ d, (P.preSk d).length ≤ progGet a d) →
      (∀ d, progGet b d ≤ (P.preSk d).length + (P.repSk d).length) →
      checkSchedFrag P skT C l a = some b →
      checkSchedFrag P skT C l (P.shiftTriple r a) = some (P.shiftTriple r b) := by
  intro skT l
  induction l with
  | nil =>
    intro a b _ _ h
    rw [(checkSchedFrag_nil_iff P skT C a b).mp h]
    exact (checkSchedFrag_nil_iff P skT C _ _).mpr rfl
  | cons c' rest' ihr =>
    intro a b ha hb h
    obtain ⟨hlt, hok, hRest⟩ := (checkSchedFrag_cons_iff P skT C c' rest' a b).mp h
    have hM := checkSchedFrag_mono P skT C rest' (progInc a c') b hRest
    have haLt : progGet a c' < (P.preSk c').length + (P.repSk c').length := by
      have hm := hM c'; have hbc := hb c'; rw [progGet_inc_same_ks] at hm; omega
    have haShLt : progGet (P.shiftTriple r a) c' < P.lenN 3 c' := by
      rw [P.progGet_shiftTriple]
      simp only [PeriodicSkel.lenN]
      have := Nat.mul_le_mul_right (P.repSk c').length hr
      omega
    have hSkEqAt : ∀ k (hk : k < P.lenN 3 c'),
        (skT c').get .halt k = (P.fullSk 3 c')[k]'(by rw [P.fullSk_length]; exact hk) := by
      intro k hk
      rcases c' with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact F.skT_eq 0 k hk
      | 1, _ => exact F.skT_eq 1 k hk
      | 2, _ => exact F.skT_eq 2 k hk
    have hSkShift : (skT c').get .halt (progGet (P.shiftTriple r a) c') =
        shiftSkelOp (scaleVec4 r P.repDeltaF) ((skT c').get .halt (progGet a c')) := by
      rw [hSkEqAt _ haShLt, hSkEqAt _ hlt]
      have hS1 := fullSk_getElem_split P 3 c' (F.lrep_pos c') (progGet a c') hlt
      have hS2 := fullSk_getElem_split P 3 c' (F.lrep_pos c')
        (progGet (P.shiftTriple r a) c') haShLt
      have hP := P.progGet_shiftTriple r a c'
      have hMul := Nat.mul_le_mul_right (P.repSk c').length hr
      obtain ⟨_, _, e1⟩ := hS1.2.1 (ha c') (by omega)
      obtain ⟨_, _, e2⟩ := hS2.2.1 (by have := ha c'; omega) (by omega)
      have hDiv : (progGet (P.shiftTriple r a) c' - (P.preSk c').length) / (P.repSk c').length =
          (progGet a c' - (P.preSk c').length) / (P.repSk c').length + r := by
        rw [hP, show progGet a c' + r * (P.repSk c').length - (P.preSk c').length =
          (progGet a c' - (P.preSk c').length) + r * (P.repSk c').length by
            have := ha c'; omega,
          Nat.add_mul_div_right _ _ (F.lrep_pos c')]
      have hMod : (progGet (P.shiftTriple r a) c' - (P.preSk c').length) % (P.repSk c').length =
          (progGet a c' - (P.preSk c').length) % (P.repSk c').length := by
        rw [hP, show progGet a c' + r * (P.repSk c').length - (P.preSk c').length =
          (progGet a c' - (P.preSk c').length) + r * (P.repSk c').length by
            have := ha c'; omega,
          Nat.add_mul_mod_self_right]
      rw [e1, e2, shiftSkelOp_add, hDiv]
      simp only [hMod]
    have hCntShift : ∀ d : Fin 3,
        (C.cnt d).get .zero (progGet (P.shiftTriple r a) d) =
          ((C.cnt d).get .zero (progGet a d)).add ((listCounts (P.repSk d)).scale r) := by
      intro d
      have had : progGet a d ≤ (P.preSk d).length + (P.repSk d).length := by
        have hm := hM d; have hbd := hb d
        by_cases hd : d = c'
        · subst hd; rw [progGet_inc_same_ks] at hm; omega
        · rw [progGet_inc_ne_ks _ hd] at hm; exact Nat.le_trans hm hbd
      have hMul := Nat.mul_le_mul_right (P.repSk d).length hr
      have hShLe : progGet (P.shiftTriple r a) d ≤ P.lenN 3 d := by
        rw [P.progGet_shiftTriple]; simp only [PeriodicSkel.lenN]; omega
      rw [F.cnt_eq d _ hShLe, F.cnt_eq d _ (by simp only [PeriodicSkel.lenN]; omega)]
      have hP1 := prefixCounts_fullSk P 3 d (F.lrep_pos d) (k := progGet a d)
        (by simp only [PeriodicSkel.lenN]; omega)
      have hP2 := prefixCounts_fullSk P 3 d (F.lrep_pos d) hShLe
      rw [hP1.2.1 (ha d) (by omega),
        hP2.2.1 (by rw [P.progGet_shiftTriple]; have := ha d; omega)
          (by rw [P.progGet_shiftTriple]; have := hMul; have := had; omega)]
      have hDiv : (progGet (P.shiftTriple r a) d - (P.preSk d).length) / (P.repSk d).length =
          (progGet a d - (P.preSk d).length) / (P.repSk d).length + r := by
        rw [P.progGet_shiftTriple,
          show progGet a d + r * (P.repSk d).length - (P.preSk d).length =
            (progGet a d - (P.preSk d).length) + r * (P.repSk d).length by
            have := ha d; omega,
          Nat.add_mul_div_right _ _ (F.lrep_pos d)]
      have hMod : (progGet (P.shiftTriple r a) d - (P.preSk d).length) % (P.repSk d).length =
          (progGet a d - (P.preSk d).length) % (P.repSk d).length := by
        rw [P.progGet_shiftTriple,
          show progGet a d + r * (P.repSk d).length - (P.preSk d).length =
            (progGet a d - (P.preSk d).length) + r * (P.repSk d).length by
            have := ha d; omega,
          Nat.add_mul_mod_self_right]
      rw [hDiv, hMod]
      have hScaleAdd : ∀ (x : CoreCounts) (u v : Nat),
          x.scale (u + v) = (x.scale u).add (x.scale v) := fun x u v => by
        cases x; simp [CoreCounts.scale, CoreCounts.add, Nat.add_mul]
      have hAddComm : ∀ x y : CoreCounts, x.add y = y.add x := fun x y => by
        cases x; cases y; simp [CoreCounts.add, Nat.add_comm]
      rw [hScaleAdd, CoreCounts.add_assoc, CoreCounts.add_assoc]
      congr 1
      rw [CoreCounts.add_assoc,
        hAddComm ((listCounts (P.repSk d)).scale r), ← CoreCounts.add_assoc]
    have hOkSh : schedStepOk P skT C (P.shiftTriple r a) c' = true := by
      dsimp only [schedStepOk] at hok ⊢
      rw [hSkShift]
      have h0 := hCntShift 0; have h1 := hCntShift 1; have h2 := hCntShift 2
      rw [progGet_0, progGet_0] at h0
      rw [progGet_1, progGet_1] at h1
      rw [progGet_2, progGet_2] at h2
      rw [h0, h1, h2]
      cases hOpA : (skT c').get .halt (progGet a c') with
      | push f _ _ | pop f _ =>
        rw [hOpA] at hok
        simp only [shiftSkelOp, decide_eq_true_eq, CoreCounts.add_pu, CoreCounts.add_po,
          CoreCounts.scale_pu, CoreCounts.scale_po] at hok ⊢
        have hpu := F.rep_pu f; have hpo := F.rep_po f
        have : r * (listCounts (P.repSk 0)).pu f + r * (listCounts (P.repSk 1)).pu f +
            r * (listCounts (P.repSk 2)).pu f =
            r * (listCounts (P.repSk 0)).po f + r * (listCounts (P.repSk 1)).po f +
            r * (listCounts (P.repSk 2)).po f := by
          rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, hpu, hpo]
        omega
      | evWait b =>
        rw [hOpA] at hok
        simp only [shiftSkelOp, beq_iff_eq, CoreCounts.add_es, CoreCounts.add_ec,
          CoreCounts.scale_es, CoreCounts.scale_ec] at hok ⊢
        have hev := F.rep_ev b
        have : r * (listCounts (P.repSk 0)).es b + r * (listCounts (P.repSk 1)).es b +
            r * (listCounts (P.repSk 2)).es b =
            r * (listCounts (P.repSk 0)).ec b + r * (listCounts (P.repSk 1)).ec b +
            r * (listCounts (P.repSk 2)).ec b := by
          rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, hev]
        omega
      | evSet _ | evClr _ | halt => rfl
    have hIncSh : progInc (P.shiftTriple r a) c' = P.shiftTriple r (progInc a c') := by
      rcases c' with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ => simp only [PeriodicSkel.shiftTriple, progInc]; grind
    refine (checkSchedFrag_cons_iff P skT C c' rest' _ _).mpr ⟨haShLt, hOkSh, ?_⟩
    rw [hIncSh]
    exact ihr (progInc a c') b (fun d => by
      by_cases hd : d = c'
      · subst hd; rw [progGet_inc_same_ks]; have := ha d; omega
      · rw [progGet_inc_ne_ks _ hd]; exact ha d) hb hRest

private theorem schedFrag_sound (P : PeriodicSkel) {sk0 sk1 sk2 C}
    (F : CertFacts P sk0 sk1 sk2 C) {N : Nat} (hN : 3 ≤ N)
    (S : FifoId → List (Option (BitVec 32))) (io : Fin 3 → List BioIoOp)
    (hMatch : ∀ c : Fin 3, SkelMatchList S (io c) (P.fullSk N c))
    (z s : Nat) (hz : z = 0 ∨ z = 1 ∨ z = 2) (hs : s ≤ N - 3)
    (hzs : (z = 0 → s = 0) ∧ (z = 2 → s = N - 3)) :
    ∀ (sched : List (Fin 3)) (q3 qEnd3 : Nat × Nat × Nat),
      checkSchedFrag P (fun c => match c.val with | 0 => sk0 | 1 => sk1 | _ => sk2) C
        sched q3 = some qEnd3 →
      (∀ d : Fin 3, inZoneWin P z d (progGet q3 d) = true) →
      (∀ d : Fin 3, inZoneWin P z d (progGet qEnd3 d) = true) →
      (∀ d : Fin 3, progGet q3 d ≤ progGet qEnd3 d →
        ∀ j, progGet q3 d ≤ j → j < progGet qEnd3 d →
          (z = 0 → j < (P.preSk d).length + (P.repSk d).length) ∧
          (z = 1 → (P.preSk d).length ≤ j ∧ j < (P.preSk d).length + 2 * (P.repSk d).length) ∧
          (z = 2 → (P.preSk d).length + 2 * (P.repSk d).length ≤ j)) →
      schedProgress sched (P.shiftTriple s q3) = P.shiftTriple s qEnd3 ∧
      IoSchedUnblocked io (P.IoInvWith C S N) sched (P.shiftTriple s q3) := by
  intro sched
  induction sched with
  | nil =>
    intro q3 qEnd3 hChk _ _ _
    rw [(checkSchedFrag_nil_iff P _ C q3 qEnd3).mp hChk]
    exact ⟨rfl, trivial⟩
  | cons c rest ih =>
    intro q3 qEnd3 hChk hW3 hWEnd hRng
    obtain ⟨hk3, hOk, hRest⟩ := (checkSchedFrag_cons_iff P _ C c rest q3 qEnd3).mp hChk
    have hMonoQ := checkSchedFrag_mono P _ C rest (progInc q3 c) qEnd3 hRest
    have hWNext : ∀ d, inZoneWin P z d (progGet (progInc q3 c) d) = true := by
      intro d
      by_cases hd : d = c
      · subst hd
        have h1 := hW3 d; have h2 := hWEnd d; have hm := hMonoQ d
        dsimp only [inZoneWin] at h1 h2 ⊢
        rcases hz with rfl | rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 h2 ⊢
          rw [progGet_inc_same_ks] at hm ⊢; omega
        · simp only [show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
            ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
          rw [progGet_inc_same_ks] at hm ⊢; omega
        · simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
          rw [progGet_inc_same_ks] at hm ⊢
          exact ⟨by omega, by omega⟩
      · rw [progGet_inc_ne_ks _ hd]; exact hW3 d
    have hRngNext : ∀ d, progGet (progInc q3 c) d ≤ progGet qEnd3 d →
        ∀ j, progGet (progInc q3 c) d ≤ j → j < progGet qEnd3 d →
          (z = 0 → j < (P.preSk d).length + (P.repSk d).length) ∧
          (z = 1 → (P.preSk d).length ≤ j ∧
            j < (P.preSk d).length + 2 * (P.repSk d).length) ∧
          (z = 2 → (P.preSk d).length + 2 * (P.repSk d).length ≤ j) := fun d _ j hj1 hj2 =>
      hRng d (by
        have := hMonoQ d
        by_cases hd : d = c
        · subst hd; rw [progGet_inc_same_ks] at this; omega
        · rw [progGet_inc_ne_ks _ hd] at this; exact this) j (by
        by_cases hd : d = c
        · subst hd; rw [progGet_inc_same_ks] at hj1; omega
        · rw [progGet_inc_ne_ks _ hd] at hj1; exact hj1) hj2
    have hRec := ih (progInc q3 c) qEnd3 hRest hWNext hWEnd hRngNext
    have hShiftInc : P.shiftTriple s (progInc q3 c) = progInc (P.shiftTriple s q3) c := by
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ => simp only [PeriodicSkel.shiftTriple, progInc]; grind
    have hProgC : schedProgress (c :: rest) (P.shiftTriple s q3) =
        schedProgress rest (progInc (P.shiftTriple s q3) c) := by
      rcases c with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ => rfl
    have hkN : progGet (P.shiftTriple s q3) c < (io c).length := by
      rw [(hMatch c).1, P.fullSk_length, P.progGet_shiftTriple]
      have hLeN := (prefixCounts_shift_in_win P hN c (F.lrep_pos c) z s
        (progGet (progInc q3 c) c) hz hs hzs (hWNext c)).1
      rw [progGet_inc_same_ks] at hLeN
      omega
    refine ⟨by rw [hProgC, ← hShiftInc]; exact hRec.1, hkN, fun sh hInv => ?_,
      by rw [← hShiftInc]; exact hRec.2⟩
    have hOpM := (hMatch c).2 _ hkN (by rw [← (hMatch c).1]; exact hkN)
    have hCurIn : progGet q3 c < progGet qEnd3 c := by
      have := hMonoQ c; rw [progGet_inc_same_ks] at this; omega
    have hCurRng := hRng c (Nat.le_of_lt hCurIn) (progGet q3 c) (Nat.le_refl _) hCurIn
    have hSkEq : (P.fullSk N c)[progGet (P.shiftTriple s q3) c]'(by
        rw [← (hMatch c).1]; exact hkN) =
        shiftSkelOp (scaleVec4 s P.repDeltaF)
          ((P.fullSk 3 c)[progGet q3 c]'(by rw [P.fullSk_length]; exact hk3)) := by
      have hS3 := fullSk_getElem_split P 3 c (F.lrep_pos c) (progGet q3 c) hk3
      have hSN := fullSk_getElem_split P N c (F.lrep_pos c)
        (progGet (P.shiftTriple s q3) c)
        (by rw [← P.fullSk_length, ← (hMatch c).1]; exact hkN)
      have hP := P.progGet_shiftTriple s q3 c
      rcases hz with rfl | rfl | rfl
      · have hs0 : s = 0 := hzs.1 rfl
        subst hs0
        have hSh0 : ∀ op, shiftSkelOp (scaleVec4 0 P.repDeltaF) op = op := fun op => by
          cases op <;> simp [shiftSkelOp, scaleVec4_get]
        rw [hSh0]
        have hLt0 := hCurRng.1 rfl
        simp only [hP, Nat.zero_mul, Nat.add_zero] at hSN ⊢
        by_cases hp : progGet q3 c < (P.preSk c).length
        · obtain ⟨_, h1⟩ := hSN.1 hp; obtain ⟨_, h2⟩ := hS3.1 hp; rw [h1, h2]
        · obtain ⟨_, _, h1⟩ := hSN.2.1 (by omega)
            (by have := Nat.mul_le_mul_right (P.repSk c).length (show 1 ≤ N by omega); omega)
          obtain ⟨_, _, h2⟩ := hS3.2.1 (by omega) (by omega)
          rw [h1, h2]
      · obtain ⟨hlo1, hhi1⟩ := hCurRng.2.1 rfl
        have hmul : s * (P.repSk c).length + 2 * (P.repSk c).length ≤
            N * (P.repSk c).length := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right (P.repSk c).length (by omega)
        obtain ⟨_, _, h1⟩ := hSN.2.1 (by omega) (by omega)
        obtain ⟨_, _, h2⟩ := hS3.2.1 hlo1 (by omega)
        have hDiv : (progGet (P.shiftTriple s q3) c - (P.preSk c).length) /
            (P.repSk c).length =
            (progGet q3 c - (P.preSk c).length) / (P.repSk c).length + s := by
          rw [hP, show progGet q3 c + s * (P.repSk c).length - (P.preSk c).length =
            (progGet q3 c - (P.preSk c).length) + s * (P.repSk c).length by omega,
            Nat.add_mul_div_right _ _ (F.lrep_pos c)]
        have hMod : (progGet (P.shiftTriple s q3) c - (P.preSk c).length) %
            (P.repSk c).length = (progGet q3 c - (P.preSk c).length) % (P.repSk c).length := by
          rw [hP, show progGet q3 c + s * (P.repSk c).length - (P.preSk c).length =
            (progGet q3 c - (P.preSk c).length) + s * (P.repSk c).length by omega,
            Nat.add_mul_mod_self_right]
        rw [h1, h2, shiftSkelOp_add, hDiv]; simp only [hMod]
      · have hs2 : s = N - 3 := hzs.2 rfl
        subst hs2
        have hlo2 := hCurRng.2.2 rfl
        have hmul3 : (N - 3) * (P.repSk c).length + 3 * (P.repSk c).length =
            N * (P.repSk c).length := by
          rw [← Nat.add_mul, show N - 3 + 3 = N by omega]
        by_cases hlt3 : progGet q3 c < (P.preSk c).length + 3 * (P.repSk c).length
        · obtain ⟨_, _, h1⟩ := hSN.2.1 (by omega) (by omega)
          obtain ⟨_, _, h2⟩ := hS3.2.1 (by omega) hlt3
          have hDiv : (progGet (P.shiftTriple (N - 3) q3) c - (P.preSk c).length) /
              (P.repSk c).length =
              (progGet q3 c - (P.preSk c).length) / (P.repSk c).length + (N - 3) := by
            rw [hP, show progGet q3 c + (N - 3) * (P.repSk c).length - (P.preSk c).length =
              (progGet q3 c - (P.preSk c).length) + (N - 3) * (P.repSk c).length by omega,
              Nat.add_mul_div_right _ _ (F.lrep_pos c)]
          have hMod : (progGet (P.shiftTriple (N - 3) q3) c - (P.preSk c).length) %
              (P.repSk c).length =
              (progGet q3 c - (P.preSk c).length) % (P.repSk c).length := by
            rw [hP, show progGet q3 c + (N - 3) * (P.repSk c).length - (P.preSk c).length =
              (progGet q3 c - (P.preSk c).length) + (N - 3) * (P.repSk c).length by omega,
              Nat.add_mul_mod_self_right]
          rw [h1, h2, shiftSkelOp_add, hDiv]; simp only [hMod]
        · obtain ⟨_, h1⟩ := hSN.2.2 (by omega)
          obtain ⟨_, h2⟩ := hS3.2.2 (by omega)
          have hSub : progGet (P.shiftTriple (N - 3) q3) c -
              ((P.preSk c).length + N * (P.repSk c).length) =
              progGet q3 c - ((P.preSk c).length + 3 * (P.repSk c).length) := by omega
          rw [h1, h2, shiftSkelOp_add, Nat.sub_self, Nat.zero_add]; simp only [hSub]
    dsimp only [schedStepOk] at hOk
    have hSkTAt : (match c.val with | 0 => sk0 | 1 => sk1 | _ => sk2).get .halt (progGet q3 c) =
        (P.fullSk 3 c)[progGet q3 c]'(by rw [P.fullSk_length]; exact hk3) := by
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact F.skT_eq 0 (progGet q3 0) hk3
      | 1, _ => exact F.skT_eq 1 (progGet q3 1) hk3
      | 2, _ => exact F.skT_eq 2 (progGet q3 2) hk3
    have hOk3 : (match (P.fullSk 3 c)[progGet q3 c]'(by rw [P.fullSk_length]; exact hk3) with
        | .push f _ _ => decide (
            (P.initPush.get f + ((C.cnt 0).get .zero q3.1).pu f +
              ((C.cnt 1).get .zero q3.2.1).pu f + ((C.cnt 2).get .zero q3.2.2).pu f) -
            (((C.cnt 0).get .zero q3.1).po f + ((C.cnt 1).get .zero q3.2.1).po f +
              ((C.cnt 2).get .zero q3.2.2).po f) < bioFifoDepth)
        | .pop f _ => decide (
            (((C.cnt 0).get .zero q3.1).po f + ((C.cnt 1).get .zero q3.2.1).po f +
              ((C.cnt 2).get .zero q3.2.2).po f) <
            (P.initPush.get f + ((C.cnt 0).get .zero q3.1).pu f +
              ((C.cnt 1).get .zero q3.2.1).pu f + ((C.cnt 2).get .zero q3.2.2).pu f))
        | .evWait b =>
            (((C.cnt 0).get .zero q3.1).es b + ((C.cnt 1).get .zero q3.2.1).es b +
              ((C.cnt 2).get .zero q3.2.2).es b) ==
            (((C.cnt 0).get .zero q3.1).ec b + ((C.cnt 1).get .zero q3.2.1).ec b +
              ((C.cnt 2).get .zero q3.2.2).ec b) + 1
        | _ => true) = true := by
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ =>
        dsimp only at hOk hSkTAt
        rwa [← hSkTAt]
    rw [hSkEq] at hOpM
    have hTot := tot_shift_in_win P F hN z s hz hs hzs q3.1 q3.2.1 q3.2.2
      (hW3 0) (hW3 1) (hW3 2)
    have hSl := hInv.2.2.2
    revert hOpM hOk3
    generalize (P.fullSk 3 c)[progGet q3 c]'(by rw [P.fullSk_length]; exact hk3) = op3
    intro hOpM hOk3
    cases hOpIo : (io c)[progGet (P.shiftTriple s q3) c]'hkN with
    | pure | readClk | evSet _ | evClr _ | halt => trivial
    | fifoPush fid _ =>
      rw [hOpIo] at hOpM
      cases op3 with
      | push fid' _ any =>
        cases any with
        | true => cases hOpM
        | false =>
          simp only [shiftSkelOp, opMatchesSkel] at hOpM
          rcases hOpM with ⟨rfl, _⟩
          simp only [decide_eq_true_eq] at hOk3
          exact sharedSliceMatch_writable hSl fid (by rw [hTot.1 fid, hTot.2.1 fid]; omega)
      | pop _ _ | evSet _ | evClr _ | evWait _ | halt => cases hOpM
    | fifoPushAny fid =>
      rw [hOpIo] at hOpM
      cases op3 with
      | push fid' _ any =>
        cases any with
        | false => cases hOpM
        | true =>
          simp only [shiftSkelOp, opMatchesSkel] at hOpM
          rcases hOpM with ⟨rfl, _⟩
          simp only [decide_eq_true_eq] at hOk3
          exact sharedSliceMatch_writable hSl fid (by rw [hTot.1 fid, hTot.2.1 fid]; omega)
      | pop _ _ | evSet _ | evClr _ | evWait _ | halt => cases hOpM
    | fifoPop fid _ =>
      rw [hOpIo] at hOpM
      cases op3 with
      | pop fid' _ =>
        simp only [shiftSkelOp, opMatchesSkel] at hOpM
        rcases hOpM with ⟨rfl, _⟩
        simp only [decide_eq_true_eq] at hOk3
        exact sharedSliceMatch_readable hSl fid (by rw [hTot.1 fid, hTot.2.1 fid]; omega)
      | push _ _ _ | evSet _ | evClr _ | evWait _ | halt => cases hOpM
    | evWait mask =>
      rw [hOpIo] at hOpM
      cases op3 with
      | evWait b =>
        simp only [shiftSkelOp, opMatchesSkel] at hOpM
        subst hOpM
        simp only [beq_iff_eq] at hOk3
        dsimp only
        rw [evWait_ne_zero_iff sh _ b hSl.2.1]
        simp only [decide_eq_true_eq, hTot.2.2.1 b, hTot.2.2.2 b]
        omega
      | push _ _ _ | pop _ _ | evSet _ | evClr _ | halt => cases hOpM

private def stepSharedOfIo (sh : BioSharedState) (op : BioIoOp) : BioSharedState :=
  match op with
  | .pure | .readClk | .evWait _ | .halt => sh
  | .fifoPush fid val => { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
  | .fifoPushAny fid => { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push 0#32) }
  | .fifoPop fid _ => { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
  | .evSet mask => { sh with eventBits := sh.eventBits ||| mask }
  | .evClr mask => { sh with eventBits := sh.eventBits &&& ~~~mask }

private theorem find_first_meet {io : Fin 3 → List BioIoOp}
    {IoInv : Nat × Nat × Nat → BioSharedState → Prop}
    (hStep : IoStepOk io IoInv) (q : Nat × Nat × Nat) :
    ∀ (sched : List (Fin 3)) (q0 : Nat × Nat × Nat) (sh0 : BioSharedState),
      IoInv q0 sh0 →
      IoSchedUnblocked io IoInv sched q0 →
      (∀ d : Fin 3, progGet q0 d ≤ progGet q d) →
      (∃ d : Fin 3, progGet q d < progGet (schedProgress sched q0) d) →
      ∃ (c : Fin 3) (qMeet : Nat × Nat × Nat) (shMeet : BioSharedState)
        (hk : progGet q c < (io c).length),
        IoInv qMeet shMeet ∧
        (∀ d : Fin 3, progGet qMeet d ≤ progGet q d) ∧
        progGet qMeet c = progGet q c ∧
        IoOpUnblocked ((io c)[progGet q c]'hk) shMeet := by
  intro sched
  induction sched with
  | nil =>
    intro q0 _ _ _ hLe ⟨d, hLt⟩
    have := hLe d
    simp only [schedProgress] at hLt
    omega
  | cons c rest ih =>
    intro q0 sh0 hInv0 hUnb hLe hEx
    rcases hUnb with ⟨hk0, hG, hRest⟩
    have hProgC : schedProgress (c :: rest) q0 = schedProgress rest (progInc q0 c) := by
      rcases c with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ => rfl
    by_cases hEq : progGet q0 c = progGet q c
    · have hkQ : progGet q c < (io c).length := by rwa [← hEq]
      refine ⟨c, q0, sh0, hkQ, hInv0, hLe, hEq, ?_⟩
      have hG0 := hG sh0 hInv0
      have hOpEq : (io c)[progGet q0 c]'hk0 = (io c)[progGet q c]'hkQ := by
        have hCongr : ∀ {i j : Nat} {hi : i < (io c).length} {hj : j < (io c).length},
            i = j → (io c)[i]'hi = (io c)[j]'hj := fun h => by subst h; rfl
        exact hCongr hEq
      rw [← hOpEq]
      cases hOp : (io c)[progGet q0 c]'hk0 <;> simp only [hOp, IoOpUnblocked] at hG0 ⊢ <;> exact hG0
    · have hLe' : ∀ d : Fin 3, progGet (progInc q0 c) d ≤ progGet q d := fun d => by
        by_cases hd : d = c
        · subst hd; rw [progGet_inc_same_ks]; have := hLe d; omega
        · rw [progGet_inc_ne_ks _ hd]; exact hLe d
      have hG0 := hG sh0 hInv0
      have hSt := hStep q0 sh0 c hk0 hInv0
      dsimp only at hSt
      have hInv1 : IoInv (progInc q0 c) (stepSharedOfIo sh0 ((io c)[progGet q0 c]'hk0)) := by
        cases hOp : (io c)[progGet q0 c]'hk0 with
        | pure => simp only [hOp, stepSharedOfIo] at hSt ⊢; exact hSt
        | readClk => simp only [hOp, stepSharedOfIo] at hSt ⊢; exact hSt
        | fifoPush _ _ => simp only [hOp, stepSharedOfIo] at hG0 hSt ⊢; exact hSt hG0
        | fifoPushAny _ => simp only [hOp, stepSharedOfIo] at hG0 hSt ⊢; exact hSt hG0 0#32
        | fifoPop _ _ => simp only [hOp, stepSharedOfIo] at hG0 hSt ⊢; exact (hSt hG0).2
        | evSet _ => simp only [hOp, stepSharedOfIo] at hSt ⊢; exact hSt
        | evClr _ => simp only [hOp, stepSharedOfIo] at hSt ⊢; exact hSt
        | evWait _ => simp only [hOp, stepSharedOfIo] at hG0 hSt ⊢; exact hSt hG0
        | halt => simp only [hOp, stepSharedOfIo] at hSt ⊢; exact hSt.2
      rw [hProgC] at hEx
      exact ih (progInc q0 c) _ hInv1 hRest hLe' hEx

end SoundProof

@[expose] public section

/-- **Master Generic Soundness Theorem for `PeriodicSkel` (`PeriodicSkel.sound`):**
From a single kernel-verified `M = 3` certificate (`checkSkMatches3` + `checkPeriodicSkel3With`),
certifies ALL arbitrary-interleaving FIFO/event safety, initial state, unblocked full schedule,
schedule completion, and Core-0-halt endpoint forcing for EVERY `N ≥ 3`. -/
theorem PeriodicSkel.sound (P : PeriodicSkel) (sk0 sk1 sk2 : BTree SkelOp) (C : SkelCert3)
    (hSk : checkSkMatches3 P sk0 sk1 sk2 = true)
    (hCert : checkPeriodicSkel3With P sk0 sk1 sk2 C = true)
    (N : Nat) (hN : 3 ≤ N)
    (S : FifoId → List (Option (BitVec 32))) (io : Fin 3 → List BioIoOp)
    (hMatch : ∀ c : Fin 3, SkelMatchList S (io c) (P.fullSk N c)) :
    let IoInv := P.IoInvWith C S N
    (∀ q sh₁ sh₂, SharedCommStateEq sh₁ sh₂ → IoInv q sh₁ → IoInv q sh₂) ∧
    (∀ sh₀, SharedSliceMatch S (fun _ => 0) (fun f => P.initPush.get f) (fun _ => false) sh₀ →
      IoInv (0, 0, 0) sh₀) ∧
    IoStepOk io IoInv ∧
    IoSchedUnblocked io IoInv (P.fullSched N) (0, 0, 0) ∧
    (∀ c : Fin 3, progGet (schedProgress (P.fullSched N) (0, 0, 0)) c = (io c).length) ∧
    (∀ q sh, IoInv q sh → q.1 = (io 0).length →
      ∀ c : Fin 3, progGet q c = P.lenN N c) := by
  have F := unpackCertFacts P sk0 sk1 sk2 C hSk hCert
  have hLenEq : ∀ c : Fin 3, (io c).length = P.lenN N c := fun c =>
    (hMatch c).1.trans (P.fullSk_length N c)
  have hPre := schedFrag_sound P F hN S io hMatch 0 0 (.inl rfl) (Nat.zero_le _)
    ⟨fun _ => rfl, fun h => absurd h (by decide)⟩ P.preSched (0, 0, 0)
    ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length) F.sched_pre
    (fun d => by
      rcases d with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ => simp [inZoneWin, progGet])
    (fun d => by
      rcases d with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ => simp [inZoneWin, progGet])
    (fun d _ j _ hj2 =>
      ⟨(fun _ => by
        have := F.lrep_pos d
        rcases fin3_disj d with rfl | rfl | rfl <;>
          (simp only [progGet_0, progGet_1, progGet_2] at hj2; omega)),
       fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)
  have hRepShift : ∀ r : Nat, r ≤ 2 →
      checkSchedFrag P (fun c => match c.val with | 0 => sk0 | 1 => sk1 | _ => sk2) C
        P.repSched (P.shiftTriple r ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length)) =
      some (P.shiftTriple (r + 1)
        ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length)) := by
    intro r hr
    have hRes := schedFrag_shift P F r hr P.repSched
      ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length)
      (P.shiftTriple 1 ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length))
      (fun d => by
        rcases d with ⟨n, hn⟩
        match n, hn with | 0, _ | 1, _ | 2, _ => exact Nat.le_refl _)
      (fun d => by
        rcases d with ⟨n, hn⟩
        match n, hn with | 0, _ | 1, _ | 2, _ => simp [PeriodicSkel.shiftTriple, progGet])
      F.sched_rep
    have hSh : ∀ t, P.shiftTriple r (P.shiftTriple 1 t) = P.shiftTriple (r + 1) t := by
      intro ⟨a, b, c⟩; simp only [PeriodicSkel.shiftTriple, Nat.add_mul, Nat.one_mul]; grind
    rwa [hSh] at hRes
  have hRepLoop : ∀ (m : Nat), m ≤ N →
      let qPre := ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length)
      schedProgress ((List.replicate m P.repSched).flatten) qPre = P.shiftTriple m qPre ∧
      IoSchedUnblocked io (P.IoInvWith C S N) ((List.replicate m P.repSched).flatten) qPre := by
    intro m
    induction m with
    | zero => intro _; exact ⟨by simp [PeriodicSkel.shiftTriple, schedProgress], trivial⟩
    | succ k ih =>
      intro hle
      dsimp only
      have hRec := ih (by omega)
      have hRepEq : (List.replicate (k + 1) P.repSched).flatten =
          (List.replicate k P.repSched).flatten ++ P.repSched := by
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
      rw [hRepEq, schedProgress_append, hRec.1]
      have hStep :
          let qPre := ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length)
          schedProgress P.repSched (P.shiftTriple k qPre) = P.shiftTriple (k + 1) qPre ∧
          IoSchedUnblocked io (P.IoInvWith C S N) P.repSched (P.shiftTriple k qPre) := by
        by_cases hk0 : k = 0
        · subst hk0
          have h0 := schedFrag_sound P F hN S io hMatch 0 0 (.inl rfl) (Nat.zero_le _)
            ⟨fun _ => rfl, fun h => absurd h (by decide)⟩ P.repSched
            ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length)
            (P.shiftTriple 1 ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length))
            F.sched_rep
            (fun d => by
              rcases d with ⟨n, hn⟩
              match n, hn with | 0, _ | 1, _ | 2, _ => simp [inZoneWin, progGet])
            (fun d => by
              rcases d with ⟨n, hn⟩
              match n, hn with
              | 0, _ | 1, _ | 2, _ =>
                simp [inZoneWin, PeriodicSkel.shiftTriple, progGet]
                omega)
            (fun d _ j _ hj2 =>
              ⟨(fun _ => by
                rcases fin3_disj d with rfl | rfl | rfl <;> (
                  simp only [PeriodicSkel.shiftTriple, progGet_0, progGet_1, progGet_2] at hj2
                  omega)),
               fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)
          simpa only [PeriodicSkel.shiftTriple, Nat.zero_mul, Nat.add_zero] using h0
        · by_cases hkHi : k ≤ N - 3
          · have h1 := schedFrag_sound P F hN S io hMatch 1 k (.inr (.inl rfl)) hkHi
              ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ P.repSched
              ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length)
              (P.shiftTriple 1 ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length))
              F.sched_rep
              (fun d => by
                rcases d with ⟨n, hn⟩
                match n, hn with | 0, _ | 1, _ | 2, _ => simp [inZoneWin, progGet])
              (fun d => by
                rcases d with ⟨n, hn⟩
                match n, hn with
                | 0, _ | 1, _ | 2, _ =>
                  simp [inZoneWin, PeriodicSkel.shiftTriple, progGet]
                  omega)
              (fun d _ j hj1 hj2 =>
                ⟨fun h => absurd h (by decide),
                 (fun _ => by
                  rcases fin3_disj d with rfl | rfl | rfl <;> (
                    simp only [PeriodicSkel.shiftTriple, progGet_0, progGet_1, progGet_2]
                      at hj1 hj2
                    omega)),
                 fun h => absurd h (by decide)⟩)
            have hAdd : ∀ t, P.shiftTriple k (P.shiftTriple 1 t) = P.shiftTriple (k + 1) t := by
              intro ⟨a, b, c⟩; simp only [PeriodicSkel.shiftTriple, Nat.add_mul, Nat.one_mul]; grind
            rw [hAdd] at h1
            exact h1
          · have hKOff : k - (N - 3) = 1 ∨ k - (N - 3) = 2 := by omega
            have hS1 : ∀ a b t, P.shiftTriple a (P.shiftTriple b t) =
                P.shiftTriple (a + b) t := by
              intro a b ⟨x, y, z⟩; simp only [PeriodicSkel.shiftTriple, Nat.add_mul]; grind
            rcases hKOff with h1 | h2
            · have hkEq : k = (N - 3) + 1 := by omega
              have hRes := schedFrag_sound P F hN S io hMatch 1 (N - 3) (.inr (.inl rfl))
                (Nat.le_refl _)
                ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ P.repSched
                (P.shiftTriple 1 ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length))
                (P.shiftTriple 2 ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length))
                (hRepShift 1 (by decide))
                (fun d => by
                  rcases d with ⟨n, hn⟩
                  match n, hn with
                  | 0, _ | 1, _ | 2, _ =>
                    simp [inZoneWin, PeriodicSkel.shiftTriple, progGet]
                    omega)
                (fun d => by
                  rcases d with ⟨n, hn⟩
                  match n, hn with
                  | 0, _ | 1, _ | 2, _ =>
                    simp [inZoneWin, PeriodicSkel.shiftTriple, progGet]
                    omega)
                (fun d _ j hj1 hj2 =>
                  ⟨fun h => absurd h (by decide),
                   (fun _ => by
                    rcases fin3_disj d with rfl | rfl | rfl <;> (
                      simp only [PeriodicSkel.shiftTriple, progGet_0, progGet_1, progGet_2]
                        at hj1 hj2
                      omega)),
                   fun h => absurd h (by decide)⟩)
              rw [hS1, hS1, ← hkEq, show N - 3 + 2 = k + 1 by omega] at hRes
              exact hRes
            · have hkEq : k = (N - 3) + 2 := by omega
              have hRes := schedFrag_sound P F hN S io hMatch 2 (N - 3) (.inr (.inr rfl))
                (Nat.le_refl _) ⟨fun h => absurd h (by decide), fun _ => rfl⟩ P.repSched
                (P.shiftTriple 2 ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length))
                (P.shiftTriple 3 ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length))
                (hRepShift 2 (by decide))
                (fun d => by
                  rcases d with ⟨n, hn⟩
                  match n, hn with
                  | 0, _ | 1, _ | 2, _ =>
                    simp [inZoneWin, PeriodicSkel.shiftTriple, PeriodicSkel.lenN, progGet]
                    omega)
                (fun d => by
                  rcases d with ⟨n, hn⟩
                  match n, hn with
                  | 0, _ | 1, _ | 2, _ =>
                    simp [inZoneWin, PeriodicSkel.shiftTriple, PeriodicSkel.lenN, progGet]
                    omega)
                (fun d _ j hj1 _ =>
                  ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
                   (fun _ => by
                    rcases fin3_disj d with rfl | rfl | rfl <;> (
                      simp only [PeriodicSkel.shiftTriple, progGet_0, progGet_1, progGet_2] at hj1
                      omega))⟩)
              rw [hS1, hS1, ← hkEq, show N - 3 + 3 = k + 1 by omega] at hRes
              exact hRes
      exact ⟨hStep.1, ioSchedUnblocked_append hRec.2 (hRec.1.symm ▸ hStep.2)⟩
  have hPost := schedFrag_sound P F hN S io hMatch 2 (N - 3) (.inr (.inr rfl)) (Nat.le_refl _)
    ⟨fun h => absurd h (by decide), fun _ => rfl⟩ P.postSched
    (P.shiftTriple 3 ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length))
    (P.lenN 3 0, P.lenN 3 1, P.lenN 3 2) F.sched_post
    (fun d => by
      rcases d with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ =>
        simp [inZoneWin, PeriodicSkel.shiftTriple, PeriodicSkel.lenN, progGet]
        omega)
    (fun d => by
      rcases d with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ =>
        simp [inZoneWin, PeriodicSkel.lenN, progGet]
        omega)
    (fun d _ j hj1 _ =>
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
       (fun _ => by
        rcases fin3_disj d with rfl | rfl | rfl <;>
          (simp only [PeriodicSkel.shiftTriple, progGet_0, progGet_1, progGet_2] at hj1; omega))⟩)
  have hPostShift : P.shiftTriple (N - 3)
      (P.shiftTriple 3 ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length)) =
      P.shiftTriple N ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length) := by
    simp only [PeriodicSkel.shiftTriple]
    have hmul : ∀ x, 3 * x + (N - 3) * x = N * x := fun x => by
      rw [← Nat.add_mul, show 3 + (N - 3) = N by omega]
    grind
  have hEndShift : P.shiftTriple (N - 3) (P.lenN 3 0, P.lenN 3 1, P.lenN 3 2) =
      (P.lenN N 0, P.lenN N 1, P.lenN N 2) := by
    simp only [PeriodicSkel.shiftTriple, PeriodicSkel.lenN]
    have hmul : ∀ x, 3 * x + (N - 3) * x = N * x := fun x => by
      rw [← Nat.add_mul, show 3 + (N - 3) = N by omega]
    grind
  rw [hPostShift, hEndShift] at hPost
  have hRepN := hRepLoop N (Nat.le_refl N)
  have hPre0 : P.shiftTriple 0 (0, 0, 0) = (0, 0, 0) := by simp [PeriodicSkel.shiftTriple]
  have hPre1 : P.shiftTriple 0 ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length) =
      ((P.preSk 0).length, (P.preSk 1).length, (P.preSk 2).length) := by
    simp [PeriodicSkel.shiftTriple]
  rw [hPre0, hPre1] at hPre
  refine ⟨fun _ _ _ hEq hI => ⟨hI.1, hI.2.1, hI.2.2.1, sharedSliceMatch_eq hEq hI.2.2.2⟩,
    fun sh₀ hSl => ?_,
    skel_ioStepOk P F hN S io hMatch,
    ?_,
    fun c => ?_,
    fun q _ hI hq0 c => ?_⟩
  · refine ⟨fun d => by
        rcases d with ⟨n, hn⟩
        match n, hn with | 0, _ | 1, _ | 2, _ => exact Nat.zero_le _,
      fun c d => ?_, fun b => ?_,
      sharedSliceMatch_congr (fun f => ?_) (fun f => ?_) (fun b => ?_) hSl⟩
    · have h0 : progGet (0, 0, 0) c = 0 := by
        rcases c with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ => rfl
      have hz0 : P.zoneOf N c 0 = (0, 0) := by
        have := F.lrep_pos c
        simp only [PeriodicSkel.zoneOf, show 0 < (P.preSk c).length + (P.repSk c).length by omega,
          ↓reduceIte]
      unfold PeriodicSkel.needN
      rw [h0, hz0]
      dsimp only
      rw [F.need3_zero c]
      simp only [PeriodicSkel.shiftTriple, Nat.zero_mul, Nat.add_zero]
      rcases d with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ => exact Nat.le_refl _
    · simp only [PeriodicSkel.totEs, PeriodicSkel.totEc, prefixCounts, List.take_zero, listCounts,
        List.foldl_nil, CoreCounts.zero, CoreCounts.es, CoreCounts.ec]
      omega
    · rcases f with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    · rcases f with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp [PeriodicSkel.totPu, prefixCounts, listCounts, CoreCounts.zero, CoreCounts.pu]
    · rcases b with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  · unfold PeriodicSkel.fullSched
    refine ioSchedUnblocked_append (ioSchedUnblocked_append hPre.2 (by rw [hPre.1]; exact hRepN.2))
      (by rw [schedProgress_append, hPre.1, hRepN.1]; exact hPost.2)
  · unfold PeriodicSkel.fullSched
    rw [schedProgress_append, schedProgress_append, hPre.1, hRepN.1, hPost.1, hLenEq c]
    rcases fin3_disj c with rfl | rfl | rfl <;> rfl
  · have hq0' : progGet q 0 = P.lenN N 0 := hq0.trans (hLenEq 0)
    have h1 := hI.2.1 0 c
    rw [hq0'] at h1
    have hEnd0 : P.needN C N 0 (P.lenN N 0) = (P.lenN N 0, P.lenN N 1, P.lenN N 2) := by
      have hEqN : P.lenN N 0 = P.lenN 3 0 + (N - 3) * (P.repSk 0).length := by
        simp only [PeriodicSkel.lenN]
        have : 3 * (P.repSk 0).length + (N - 3) * (P.repSk 0).length = N * (P.repSk 0).length := by
          rw [← Nat.add_mul, show 3 + (N - 3) = N by omega]
        omega
      have hSh := needN_at_shift P F hN 0 2 (N - 3) (P.lenN 3 0) (.inr (.inr rfl)) (Nat.le_refl _)
        ⟨fun h => absurd h (by decide), fun _ => rfl⟩
        ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
         fun _ => ⟨by simp only [PeriodicSkel.lenN]; omega, Nat.le_refl _⟩⟩
      rw [← hEqN, F.need3_end0, hEndShift] at hSh
      exact hSh
    rw [hEnd0] at h1
    have h2 := hI.1 c
    rcases fin3_disj c with rfl | rfl | rfl <;>
      (simp only [progGet_0, progGet_1, progGet_2] at h1 h2 ⊢; omega)

/-- **Universal Arbitrary-Interleaving Deadlock-Freedom (`PeriodicSkel.progress`):**
At ANY reachable `IoInvWith` state `(q, sh)` where not all cores have completed their IO trace,
at least one core `c : Fin 3` has `progGet q c < (io c).length` and its next IO op is UNBLOCKED
in `sh`. Combined with per-core scheduler fairness (`CoreFair`), this proves genuine liveness
without assuming deadlock-freedom! -/
theorem PeriodicSkel.progress (P : PeriodicSkel) (sk0 sk1 sk2 : BTree SkelOp) (C : SkelCert3)
    (hSk : checkSkMatches3 P sk0 sk1 sk2 = true)
    (hCert : checkPeriodicSkel3With P sk0 sk1 sk2 C = true)
    (hWaitPin : checkWaitEcPinned P sk0 sk1 sk2 C = true)
    (N : Nat) (hN : 3 ≤ N)
    (S : FifoId → List (Option (BitVec 32))) (io : Fin 3 → List BioIoOp)
    (hMatch : ∀ c : Fin 3, SkelMatchList S (io c) (P.fullSk N c))
    (sh₀ : BioSharedState)
    (hSh₀ : SharedSliceMatch S (fun _ => 0) (fun f => P.initPush.get f) (fun _ => false) sh₀)
    {q : Nat × Nat × Nat} {sh : BioSharedState}
    (hInv : P.IoInvWith C S N q sh)
    (hNotEnd : ∃ c : Fin 3, progGet q c < (io c).length) :
    ∃ (c : Fin 3) (hk : progGet q c < (io c).length),
      IoOpUnblocked ((io c)[progGet q c]'hk) sh := by
  have F := unpackCertFacts P sk0 sk1 sk2 C hSk hCert
  obtain ⟨_, hInit, hStep, hUnb, hEnd, _⟩ := P.sound sk0 sk1 sk2 C hSk hCert N hN S io hMatch
  have hEx : ∃ d : Fin 3, progGet q d < progGet (schedProgress (P.fullSched N) (0, 0, 0)) d := by
    rcases hNotEnd with ⟨d, hd⟩
    exact ⟨d, by rw [hEnd d]; exact hd⟩
  obtain ⟨c, qM, shM, hkQ, hInvM, hLeM, hEqC, hUnbM⟩ :=
    find_first_meet hStep q (P.fullSched N) (0, 0, 0) sh₀ (hInit sh₀ hSh₀) hUnb
      (fun d => by
        rcases d with ⟨n, hn⟩
        match n, hn with | 0, _ | 1, _ | 2, _ => exact Nat.zero_le _)
      hEx
  refine ⟨c, hkQ, ?_⟩
  obtain ⟨ctxQ, hStep3Q⟩ := mkStepCtx P F hN S io hMatch hkQ hInv
  have hkqM : progGet qM c < (io c).length := by rwa [hEqC]
  obtain ⟨ctxM, _⟩ := mkStepCtx P F hN S io hMatch hkqM hInvM
  have hSameZ : ctxM.k3 = ctxQ.k3 ∧ ctxM.s = ctxQ.s ∧ ctxM.z = ctxQ.z := by
    have hZ := ctxM.hzo
    rw [hEqC, ctxQ.hzo] at hZ
    injection hZ with e1 e2
    exact ⟨e1.symm, e2.symm, by rw [ctxM.hzEq, ctxQ.hzEq, e1]⟩
  have hLe0 := hLeM 0
  have hLe1 := hLeM 1
  have hLe2 := hLeM 2
  rw [progGet_0, progGet_0] at hLe0
  rw [progGet_1, progGet_1] at hLe1
  rw [progGet_2, progGet_2] at hLe2
  have hOpM := ctxQ.hOpMatch
  rw [ctxQ.hSkEq] at hOpM
  cases hOp3 : (P.fullSk 3 c)[ctxQ.k3]'(by rw [P.fullSk_length]; exact ctxQ.hk3Lt) with
  | push fid idx3 any =>
    rw [hOp3] at hOpM hStep3Q
    dsimp only [checkStep3] at hStep3Q
    simp only [Bool.and_eq_true] at hStep3Q
    have hPin := hStep3Q.2.1.1
    have hPinQ := ctx_pinned_count ctxQ (fun x => x.pu fid)
      (fun d {_ _} h => (prefixCounts_mono (P.fullSk N d) h).1 fid)
      (fun _ _ => CoreCounts.add_pu _ _ fid) (fun d hdc => by
        have hp := fin3All_true hPin d
        simp only [beq_false_of_ne hdc, Bool.false_or, beq_iff_eq] at hp; exact hp)
    have hPinM := ctx_pinned_count ctxM (fun x => x.pu fid)
      (fun d {_ _} h => (prefixCounts_mono (P.fullSk N d) h).1 fid)
      (fun _ _ => CoreCounts.add_pu _ _ fid) (fun d hdc => by
        have hp := fin3All_true hPin d
        simp only [beq_false_of_ne hdc, Bool.false_or, beq_iff_eq] at hp
        rw [hSameZ.1]; exact hp)
    have hPuEq : P.totPu N q fid = P.totPu N qM fid := by
      have q0 := hPinQ 0; have q1 := hPinQ 1; have q2 := hPinQ 2
      have m0 := hPinM 0; have m1 := hPinM 1; have m2 := hPinM 2
      rw [progGet_0, progGet_0] at q0 m0
      rw [progGet_1, progGet_1] at q1 m1
      rw [progGet_2, progGet_2] at q2 m2
      dsimp only [PeriodicSkel.totPu]
      rw [q0, q1, q2, m0, m1, m2, hSameZ.1, hSameZ.2.1]
    have hPoLe : P.totPo N qM fid ≤ P.totPo N q fid := by
      dsimp only [PeriodicSkel.totPo]
      exact sum3_le
        ((prefixCounts_mono (P.fullSk N 0) hLe0).2.1 fid)
        ((prefixCounts_mono (P.fullSk N 1) hLe1).2.1 fid)
        ((prefixCounts_mono (P.fullSk N 2) hLe2).2.1 fid)
    have hLenM := sharedSliceMatch_fifo_len hInvM.2.2.2 fid
    cases hOpIo : (io c)[progGet q c]'hkQ with
    | fifoPush fid' _ =>
      rw [hOpIo] at hOpM hUnbM
      cases any with
      | true => cases hOpM
      | false =>
        simp only [shiftSkelOp, opMatchesSkel] at hOpM
        rcases hOpM with ⟨rfl, _⟩
        dsimp only [IoOpUnblocked] at hUnbM ⊢
        simp only [BioFifo.writable] at hUnbM
        have hLtM : (shM.fifos.get fid').entries.length < bioFifoDepth := of_decide_eq_true hUnbM
        exact sharedSliceMatch_writable ctxQ.hSlice fid' (by omega)
    | fifoPushAny fid' =>
      rw [hOpIo] at hOpM hUnbM
      cases any with
      | false => cases hOpM
      | true =>
        simp only [shiftSkelOp, opMatchesSkel] at hOpM
        rcases hOpM with ⟨rfl, _⟩
        dsimp only [IoOpUnblocked] at hUnbM ⊢
        simp only [BioFifo.writable] at hUnbM
        have hLtM : (shM.fifos.get fid').entries.length < bioFifoDepth := of_decide_eq_true hUnbM
        exact sharedSliceMatch_writable ctxQ.hSlice fid' (by omega)
    | pure | readClk | fifoPop _ _ | evSet _ | evClr _ | evWait _ | halt =>
      rw [hOpIo] at hOpM; cases any <;> cases hOpM
  | pop fid idx3 =>
    rw [hOp3] at hOpM hStep3Q
    dsimp only [checkStep3] at hStep3Q
    simp only [Bool.and_eq_true] at hStep3Q
    have hPin := hStep3Q.2.1.1
    have hPinQ := ctx_pinned_count ctxQ (fun x => x.po fid)
      (fun d {_ _} h => (prefixCounts_mono (P.fullSk N d) h).2.1 fid)
      (fun _ _ => CoreCounts.add_po _ _ fid) (fun d hdc => by
        have hp := fin3All_true hPin d
        simp only [beq_false_of_ne hdc, Bool.false_or, beq_iff_eq] at hp; exact hp)
    have hPinM := ctx_pinned_count ctxM (fun x => x.po fid)
      (fun d {_ _} h => (prefixCounts_mono (P.fullSk N d) h).2.1 fid)
      (fun _ _ => CoreCounts.add_po _ _ fid) (fun d hdc => by
        have hp := fin3All_true hPin d
        simp only [beq_false_of_ne hdc, Bool.false_or, beq_iff_eq] at hp
        rw [hSameZ.1]; exact hp)
    have hPoEq : P.totPo N q fid = P.totPo N qM fid := by
      have q0 := hPinQ 0; have q1 := hPinQ 1; have q2 := hPinQ 2
      have m0 := hPinM 0; have m1 := hPinM 1; have m2 := hPinM 2
      rw [progGet_0, progGet_0] at q0 m0
      rw [progGet_1, progGet_1] at q1 m1
      rw [progGet_2, progGet_2] at q2 m2
      dsimp only [PeriodicSkel.totPo]
      rw [q0, q1, q2, m0, m1, m2, hSameZ.1, hSameZ.2.1]
    have hPuLe : P.totPu N qM fid ≤ P.totPu N q fid := by
      dsimp only [PeriodicSkel.totPu]
      have := sum3_le
        ((prefixCounts_mono (P.fullSk N 0) hLe0).1 fid)
        ((prefixCounts_mono (P.fullSk N 1) hLe1).1 fid)
        ((prefixCounts_mono (P.fullSk N 2) hLe2).1 fid)
      omega
    have hLenM := sharedSliceMatch_fifo_len hInvM.2.2.2 fid
    cases hOpIo : (io c)[progGet q c]'hkQ with
    | fifoPop fid' _ =>
      rw [hOpIo] at hOpM hUnbM
      simp only [shiftSkelOp, opMatchesSkel] at hOpM
      rcases hOpM with ⟨rfl, _⟩
      dsimp only [IoOpUnblocked] at hUnbM ⊢
      simp only [BioFifo.readable] at hUnbM
      have hGtM : 0 < (shM.fifos.get fid').entries.length := by
        cases hE : (shM.fifos.get fid').entries with
        | nil => simp [hE] at hUnbM
        | cons _ _ => simp
      exact sharedSliceMatch_readable ctxQ.hSlice fid' (by omega)
    | pure | readClk | fifoPush _ _ | fifoPushAny _ | evSet _ | evClr _ | evWait _ | halt =>
      rw [hOpIo] at hOpM; cases hOpM
  | evWait b =>
    rw [hOp3] at hOpM
    dsimp only [checkWaitEcPinned] at hWaitPin
    have hWp := natAll_true (by have := F.l3_bound c; omega) (fin3All_true hWaitPin c)
      ctxQ.k3 ctxQ.hk3Lt
    have hSkT : (match c.val with | 0 => sk0 | 1 => sk1 | _ => sk2).get SkelOp.halt ctxQ.k3 =
        .evWait b := by
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact (F.skT_eq 0 ctxQ.k3 ctxQ.hk3Lt).trans hOp3
      | 1, _ => exact (F.skT_eq 1 ctxQ.k3 ctxQ.hk3Lt).trans hOp3
      | 2, _ => exact (F.skT_eq 2 ctxQ.k3 ctxQ.hk3Lt).trans hOp3
    have hPin : fin3All (fun d => d == c ||
        ((C.cnt d).get .zero (progGet ((C.need c).get (0, 0, 0) ctxQ.k3) d)).ec b ==
        ((C.cnt d).get .zero (progGet ((C.hi c).get (0, 0, 0) ctxQ.k3) d)).ec b) = true := by
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ =>
        dsimp only at hWp hSkT
        rw [hSkT] at hWp
        exact hWp
    have hEcPinQ := ctx_pinned_count ctxQ (fun x => x.ec b)
      (fun d {_ _} h => (prefixCounts_mono (P.fullSk N d) h).2.2.2 b)
      (fun _ _ => CoreCounts.add_ec _ _ b) (fun d hdc => by
        have hp := fin3All_true hPin d
        simp only [beq_false_of_ne hdc, Bool.false_or, beq_iff_eq] at hp; exact hp)
    have hEcPinM := ctx_pinned_count ctxM (fun x => x.ec b)
      (fun d {_ _} h => (prefixCounts_mono (P.fullSk N d) h).2.2.2 b)
      (fun _ _ => CoreCounts.add_ec _ _ b) (fun d hdc => by
        have hp := fin3All_true hPin d
        simp only [beq_false_of_ne hdc, Bool.false_or, beq_iff_eq] at hp
        rw [hSameZ.1]; exact hp)
    have hEcEq : P.totEc N q b = P.totEc N qM b := by
      have q0 := hEcPinQ 0; have q1 := hEcPinQ 1; have q2 := hEcPinQ 2
      have m0 := hEcPinM 0; have m1 := hEcPinM 1; have m2 := hEcPinM 2
      rw [progGet_0, progGet_0] at q0 m0
      rw [progGet_1, progGet_1] at q1 m1
      rw [progGet_2, progGet_2] at q2 m2
      dsimp only [PeriodicSkel.totEc]
      rw [q0, q1, q2, m0, m1, m2, hSameZ.1, hSameZ.2.1]
    have hEsLe : P.totEs N qM b ≤ P.totEs N q b := by
      dsimp only [PeriodicSkel.totEs]
      exact sum3_le
        ((prefixCounts_mono (P.fullSk N 0) hLe0).2.2.1 b)
        ((prefixCounts_mono (P.fullSk N 1) hLe1).2.2.1 b)
        ((prefixCounts_mono (P.fullSk N 2) hLe2).2.2.1 b)
    cases hOpIo : (io c)[progGet q c]'hkQ with
    | evWait mask =>
      rw [hOpIo] at hOpM hUnbM
      simp only [shiftSkelOp, opMatchesSkel] at hOpM
      subst hOpM
      dsimp only [IoOpUnblocked] at hUnbM ⊢
      have hSetM : P.totEs N qM b = P.totEc N qM b + 1 :=
        of_decide_eq_true ((evWait_ne_zero_iff shM _ b hInvM.2.2.2.2.1).mp hUnbM)
      have hBndQ := ctxQ.hEvBnd b
      rw [evWait_ne_zero_iff sh _ b ctxQ.hSlice.2.1]
      exact decide_eq_true (by omega)
    | pure | readClk | fifoPush _ _ | fifoPushAny _ | fifoPop _ _ | evSet _ | evClr _ | halt =>
      rw [hOpIo] at hOpM; cases hOpM
  | evSet _ | evClr _ | halt =>
    rw [hOp3] at hOpM
    cases hOpIo : (io c)[progGet q c]'hkQ <;> simp only [IoOpUnblocked]
    · rw [hOpIo] at hOpM; simp only [shiftSkelOp, opMatchesSkel] at hOpM
    · rw [hOpIo] at hOpM; simp only [shiftSkelOp, opMatchesSkel] at hOpM
    · rw [hOpIo] at hOpM; simp only [shiftSkelOp, opMatchesSkel] at hOpM
    · rw [hOpIo] at hOpM; simp only [shiftSkelOp, opMatchesSkel] at hOpM

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
