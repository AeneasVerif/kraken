/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.OptFlatLoadGatherCore
public import LeanQbe.T.Wf
public import LeanQbe.T.WP
public import LeanQbe.T.Module
import LeanQbe.T.OptFlatLoadGatherLemmas0
import LeanQbe.T.PassFlatKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.DceLemmas

/-!
# Core Soundness Proofs for `OptFlatLoadGather` (`OptFlatLoadGatherLemmas1`)

Proves well-formedness, `callsOk` (core pass), and `Func.wp` semantic preservation (`<= std3`)
for `OptFlatLoadGather.loadGatherCoreFlat`, `OptFlatLoadGather.loadGatherFlat`, and
`Func.loadGather` without importing `MainLinkReuseCalls` or `FastInterp.IrPrepassLemmas` (allowing
`OptLemmas`, `MainLinkReuseCalls`, `MainFlatLemmas`, and `FastInterp.IrPrepassLemmas` to wire
`loadGatherFlat` with an acyclic import graph).
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace OptFlatLoadGather

open OptFlatPlanKit
/-! ## 3. `wfCheck`, `callsOk`, and `wp` Preservation for `loadGatherSweepFlat` -/

private theorem GatherMapWf.upd_mono {Γ : List Ty} {inD : Nat} {gm : Trie GatherEntry}
    (hgm : GatherMapWf Γ inD gm) (t : Ty) :
    GatherMapWf (t :: Γ) (inD + 1) gm := by
  intro lvl ge hfind
  obtain ⟨hlt, hget, hts⟩ := hgm lvl ge hfind
  refine ⟨by omega, ?_, fun tr ht => ⟨(hts tr ht).1, ?_⟩⟩
  · rw [show inD + 1 - 1 - lvl = (inD - 1 - lvl) + 1 by omega]
    exact hget
  · cases hptr : tr.ptrArg with
    | imm _ => trivial
    | var pv =>
      have hp := (hts tr ht).2
      rw [hptr] at hp
      dsimp only [FKeyTy] at hp ⊢
      let pvN : Nat := pv
      change pvN < inD ∧ listGet? Γ (inD - 1 - pvN) = some i64 at hp
      change pvN < inD + 1 ∧ listGet? (t :: Γ) (inD + 1 - 1 - pvN) = some i64
      refine ⟨by omega, ?_⟩
      rw [show inD + 1 - 1 - pvN = (inD - 1 - pvN) + 1 by omega]
      exact hp.2

private theorem GatherMapWf.insert_next {Γ : List Ty} {inD : Nat} {gm : Trie GatherEntry}
    (hgm : GatherMapWf Γ inD gm) {ge : GatherEntry}
    (hts : ∀ t ∈ ge.terms, 8 * (t.pos + 1) ≤ ge.bits ∧ FKeyTy Γ inD t.ptrArg) :
    GatherMapWf (.bits ge.bits :: Γ) (inD + 1) (gm.insert inD ge) := by
  intro lvl ge' hfind
  by_cases heql : lvl = inD
  · subst lvl
    rw [Trie.find?_insert_self] at hfind
    cases hfind
    refine ⟨by omega, ?_, fun tr ht => ?_⟩
    · rw [show inD + 1 - 1 - inD = 0 by omega]; rfl
    · refine ⟨(hts tr ht).1, ?_⟩
      cases hptr : tr.ptrArg with
      | imm _ => trivial
      | var pv =>
        have hp := (hts tr ht).2
        rw [hptr] at hp
        dsimp only [FKeyTy] at hp ⊢
        let pvN : Nat := pv
        change pvN < inD ∧ listGet? Γ (inD - 1 - pvN) = some i64 at hp
        change pvN < inD + 1 ∧ listGet? (.bits ge.bits :: Γ) (inD + 1 - 1 - pvN) = some i64
        refine ⟨by omega, ?_⟩
        rw [show inD + 1 - 1 - pvN = (inD - 1 - pvN) + 1 by omega]
        exact hp.2
  · rw [Trie.find?_insert_ne _ _ heql] at hfind
    exact (hgm.upd_mono (.bits ge.bits)) lvl ge' hfind

private theorem GatherMapWf.insert_next_eq {Γ : List Ty} {inD : Nat} {gm : Trie GatherEntry}
    (hgm : GatherMapWf Γ inD gm) {t : Ty} {ge : GatherEntry} (heq : t = .bits ge.bits)
    (hts : ∀ tr ∈ ge.terms, 8 * (tr.pos + 1) ≤ ge.bits ∧ FKeyTy Γ inD tr.ptrArg) :
    GatherMapWf (t :: Γ) (inD + 1) (gm.insert inD ge) := by
  subst heq
  exact hgm.insert_next hts

private theorem GatherMapWf.upd_pushTypes {Γ : List Ty} {inD : Nat} {gm : Trie GatherEntry}
    (hgm : GatherMapWf Γ inD gm) (ts : List Ty) :
    GatherMapWf (LeanQbe.T.pushTypes ts Γ) (inD + ts.length) gm :=
  hgm.pushTypes ts

private theorem stepGatherMap_none (inD : Nat) (gm : Trie GatherEntry) (ts : List Ty) :
    stepGatherMap inD gm ts none = gm := by
  dsimp only [stepGatherMap]
  cases ts with
  | nil => rfl
  | cons _ tl => cases tl <;> rfl

private theorem stepGatherMap_some (inD : Nat) (gm : Trie GatherEntry) (ts : List Ty)
    (ge : GatherEntry) (hts : ts = [.bits ge.bits]) :
    stepGatherMap inD gm ts (some ge) = gm.insert inD ge := by
  subst hts; rfl

private theorem matchGatherRW_none (ts : List Ty) :
    matchGatherRW ts none = none := by
  dsimp only [matchGatherRW]
  cases ts with
  | nil => rfl
  | cons t tl => cases t <;> cases tl <;> rfl

private theorem matchGatherRW_some (ts : List Ty) {n k : Nat} {p : FKey i64}
    (hts : ts = [.bits n]) :
    matchGatherRW ts (some (k, p)) = some (n, k, p) := by
  subst hts; rfl

private theorem stepGatherLoadMap_ne (inD : Nat) (bo : BaseOffMap) (gm : Trie GatherEntry)
    {n : Nat} (hn : n ≠ 8) (a : Arg K i64) :
    stepGatherLoadMap inD bo gm (.bits n) a = gm := by
  dsimp only [stepGatherLoadMap]
  split
  · rename_i heq; injection heq with h; exact absurd h hn
  · rfl

private theorem gatherMapWf_let {Γ : List Ty} {inD : Nat} {gm : Trie GatherEntry}
    (hgm : GatherMapWf Γ inD gm) {as ts : List Ty} (code : OpCode as ts) (args : Tup (Arg K) as) :
    GatherMapWf (LeanQbe.T.pushTypes ts Γ) (inD + ts.length)
      (stepGatherMap inD gm ts (computeLetGather gm inD code args)) := by
  cases hc : computeLetGather gm inD code args with
  | none =>
    rw [stepGatherMap_none]
    exact hgm.upd_pushTypes ts
  | some ge =>
    obtain ⟨htsEq, hgeWf⟩ := computeLetGather_wf hgm code args hc
    rw [stepGatherMap_some inD gm ts ge htsEq]
    subst htsEq
    simpa [LeanQbe.T.pushTypes] using hgm.insert_next hgeWf

private theorem gatherMapWf_load {Γ : List Ty} {inD : Nat} {bo : BaseOffMap}
    {gm : Trie GatherEntry} (hgm : GatherMapWf Γ inD gm) (hlen : Γ.length = inD)
    (t : Ty) (a : Arg K i64) (hc : checkArg Γ i64 a = true) :
    GatherMapWf (t :: Γ) (inD + 1) (stepGatherLoadMap inD bo gm t a) := by
  cases t with
  | bool | float _ | pair _ _ => exact hgm.upd_mono _
  | bits n =>
    by_cases hn : n = 8
    · subst hn
      exact hgm.insert_next (ge := ⟨8, [⟨0, resolveKey bo (levelArg inD a), levelArg inD a⟩]⟩)
        (fun tr ht => by
          simp only [List.mem_singleton] at ht
          subst ht
          refine ⟨by dsimp only; omega, fKeyTy_levelArg_len hlen hc⟩)
    · rw [stepGatherLoadMap_ne inD bo gm hn a]
      exact hgm.upd_mono _

private theorem checkArg_var0 (t : Ty) (Γ : List Ty) :
    checkArg (t :: Γ) t (.var 0) = true := by
  dsimp only [checkArg, listGet?]
  cases tyDecEq t t with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

private theorem EnvVal.cons_fresh_bits {Γ Γ' : List Ty} {inD outD n m : Nat}
    {inEnv : Trie ((t : Ty) × K t)} {inVs outVs : List ((t : Ty) × Val t)}
    (he : EnvVal Γ Γ' inD outD inEnv inVs outVs) (hmn : m = n)
    (res : BitVec n) (w : BitVec m) (hw : hmn ▸ w = res) :
    EnvVal (.bits n :: Γ) (.bits m :: Γ') (inD + 1) (outD + 1)
      (inEnv.insert inD ⟨.bits n, outD⟩) (⟨.bits n, res⟩ :: inVs) (⟨.bits m, w⟩ :: outVs) := by
  subst hmn; subst hw; exact he.cons_fresh (.bits _) w

mutual
private theorem loadGatherSweepFlat_wfCheck {rs : List Ty} :
    (tf : TFlat rs) → {Γ Γ' : List Ty} → {Δ : List (List Ty)} →
    {inD outD : Nat} → {bo : BaseOffMap} → {gm : Trie GatherEntry} →
    {plan : GatherPlan} → {inEnv : Trie ((t : Ty) × K t)} →
    EnvWf Γ Γ' inD outD inEnv → GatherMapWf Γ inD gm →
    tf.wfCheck Γ Δ = true →
    (loadGatherSweepFlat inD outD bo gm plan tf inEnv).wfCheck Γ' Δ = true
  | .let_ (ts := ts) op k, Γ, Γ', Δ, inD, outD, bo, gm, plan, inEnv, he, hgm, hwf => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    have fallback : ∀ kp : GatherPlan,
        (TFlat.let_ ⟨op.code, remapArgs inD outD inEnv op.args⟩
          (loadGatherSweepFlat (inD + ts.length) (outD + ts.length)
            (stepBaseOff inD bo op.code (levelArgs inD op.args))
            (stepGatherMap inD gm ts (computeLetGather gm inD op.code op.args))
            kp k (insertFreshWith (fun _ _ o => o) inD outD ts inEnv))).wfCheck Γ' Δ = true := by
      intro kp
      simp only [TFlat.wfCheck, Bool.and_eq_true]
      exact ⟨checkArgs_remapArgs he op.args hwf.1,
        loadGatherSweepFlat_wfCheck k (he.pushTypes ts)
          (gatherMapWf_let hgm op.code op.args) hwf.2⟩
    cases plan with
    | letNode doRw kPlan =>
      cases doRw with
      | false =>
        dsimp only [loadGatherSweepFlat]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact fallback kPlan
      | true =>
        cases hc : computeLetGather gm inD op.code op.args with
        | none =>
          dsimp only [loadGatherSweepFlat]
          simp only [↓reduceIte, hc, Option.bind_none, matchGatherRW_none]
          simpa [hc] using fallback kPlan
        | some ge =>
          obtain ⟨htsEq, hgeWf⟩ := computeLetGather_wf hgm op.code op.args hc
          cases hmg : matchGather? ge with
          | none =>
            dsimp only [loadGatherSweepFlat]
            simp only [↓reduceIte, hc, Option.bind_some, hmg, matchGatherRW_none]
            simpa [hc] using fallback kPlan
          | some p =>
            obtain ⟨kBytes, ptrKey⟩ := p
            have hkBytes := matchGather_wf hgeWf hmg
            have hptr : checkArg Γ' i64 (remapFKey outD inEnv ptrKey) = true :=
              checkArg_remapFKey he hkBytes.2
            have hgm' : GatherMapWf (.bits ge.bits :: Γ) (inD + 1) (gm.insert inD ge) :=
              hgm.insert_next hgeWf
            have hwf' : k.wfCheck (.bits ge.bits :: Γ) Δ = true := by
              have h := hwf.2
              rw [htsEq] at h
              exact h
            dsimp only [loadGatherSweepFlat]
            simp only [↓reduceIte, hc, Option.bind_some, hmg,
              stepGatherMap_some inD gm ts ge htsEq,
              matchGatherRW_some ts htsEq]
            by_cases hwn : (8 * kBytes == ge.bits) = true
            · simp only [hwn, ↓reduceIte, TFlat.wfCheck, Bool.and_eq_true]
              refine ⟨hptr, ?_⟩
              have hweq : 8 * kBytes = ge.bits := beq_iff_eq.1 hwn
              have he' : EnvWf (.bits ge.bits :: Γ) (.bits (8 * kBytes) :: Γ') (inD + 1) (outD + 1)
                  (inEnv.insert inD ⟨.bits ge.bits, outD⟩) := by
                rw [hweq]; exact he.cons_fresh (.bits ge.bits)
              exact loadGatherSweepFlat_wfCheck k he' hgm' hwf'
            · have hwnf : (8 * kBytes == ge.bits) = false := Bool.eq_false_iff.2 hwn
              simp only [hwnf, Bool.false_eq_true, ↓reduceIte, TFlat.wfCheck, checkArgs,
                Bool.and_eq_true]
              refine ⟨hptr, ⟨⟨checkArg_var0 _ _, trivial⟩, ?_⟩⟩
              exact loadGatherSweepFlat_wfCheck k (he.cons_load_zext (8 * kBytes) ge.bits) hgm' hwf'
    | leaf | node1 _ | node2 _ _ | groupNode _ _ =>
      dsimp only [loadGatherSweepFlat]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact fallback .leaf
  | .roAddr _ k, Γ, _, _, inD, _, _, _, _, _, he, _, hwf =>
    loadGatherSweepFlat_wfCheck k (he.cons_fresh i64)
      (GatherMapWf.empty (i64 :: Γ) (inD + 1)) hwf
  | .fnAddr _ k, Γ, _, _, inD, _, _, _, _, _, he, _, hwf =>
    loadGatherSweepFlat_wfCheck k (he.cons_fresh i64)
      (GatherMapWf.empty (i64 :: Γ) (inD + 1)) hwf
  | .load t a k, Γ, Γ', Δ, inD, outD, bo, gm, plan, inEnv, he, hgm, hwf => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    dsimp only [loadGatherSweepFlat]
    simp only [TFlat.wfCheck, Bool.and_eq_true]
    exact ⟨checkArg_remapArg he a hwf.1,
      loadGatherSweepFlat_wfCheck k (he.cons_fresh t) (gatherMapWf_load hgm he.1 t a hwf.1) hwf.2⟩
  | .store v a k, Γ, Γ', Δ, inD, outD, bo, gm, plan, inEnv, he, _, hwf => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    dsimp only [loadGatherSweepFlat]
    simp only [TFlat.wfCheck, Bool.and_eq_true]
    exact ⟨⟨checkArg_remapArg he v hwf.1.1, checkArg_remapArg he a hwf.1.2⟩,
      loadGatherSweepFlat_wfCheck k he (GatherMapWf.empty Γ inD) hwf.2⟩
  | .call f bs args k _, Γ, Γ', Δ, inD, outD, bo, gm, plan, inEnv, he, _, hwf => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    dsimp only [loadGatherSweepFlat]
    simp only [TFlat.wfCheck, Bool.and_eq_true]
    exact ⟨checkArgs_remapArgs he args hwf.1,
      loadGatherSweepFlat_wfCheck k (he.pushTypes bs)
        (GatherMapWf.empty (LeanQbe.T.pushTypes bs Γ) (inD + bs.length)) hwf.2⟩
  | .callTable tbl bs idx args k, Γ, Γ', Δ, inD, outD, bo, gm, plan, inEnv, he, _, hwf => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    dsimp only [loadGatherSweepFlat]
    simp only [TFlat.wfCheck, Bool.and_eq_true]
    exact ⟨⟨checkArg_remapArg he idx hwf.1.1, checkArgs_remapArgs he args hwf.1.2⟩,
      loadGatherSweepFlat_wfCheck k (he.pushTypes bs)
        (GatherMapWf.empty (LeanQbe.T.pushTypes bs Γ) (inD + bs.length)) hwf.2⟩
  | .callInd fn bs args k, Γ, Γ', Δ, inD, outD, bo, gm, plan, inEnv, he, _, hwf => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    dsimp only [loadGatherSweepFlat]
    simp only [TFlat.wfCheck, Bool.and_eq_true]
    exact ⟨⟨checkArg_remapArg he fn hwf.1.1, checkArgs_remapArgs he args hwf.1.2⟩,
      loadGatherSweepFlat_wfCheck k (he.pushTypes bs)
        (GatherMapWf.empty (LeanQbe.T.pushTypes bs Γ) (inD + bs.length)) hwf.2⟩
  | .jnz c t e, Γ, Γ', Δ, inD, outD, bo, gm, plan, inEnv, he, _, hwf => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    dsimp only [loadGatherSweepFlat]
    simp only [TFlat.wfCheck, Bool.and_eq_true]
    exact ⟨⟨checkArg_remapArg he c hwf.1.1,
        loadGatherSweepFlat_wfCheck t he (GatherMapWf.empty Γ inD) hwf.1.2⟩,
      loadGatherSweepFlat_wfCheck e he (GatherMapWf.empty Γ inD) hwf.2⟩
  | .jump (ts := ts) j args, Γ, Γ', Δ, inD, outD, _, _, _, inEnv, he, _, hwf => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    dsimp only [loadGatherSweepFlat]
    simp only [TFlat.wfCheck, Bool.and_eq_true]
    exact ⟨hwf.1, checkArgs_remapArgs he args hwf.2⟩
  | .ret vs, Γ, Γ', Δ, inD, outD, _, _, _, inEnv, he, _, hwf => by
    dsimp only [TFlat.wfCheck, loadGatherSweepFlat] at hwf ⊢
    exact checkArgs_remapArgs he vs hwf
  | .exit f args, Γ, Γ', Δ, inD, outD, _, _, _, inEnv, he, _, hwf => by
    dsimp only [TFlat.wfCheck, loadGatherSweepFlat] at hwf ⊢
    exact checkArgs_remapArgs he args hwf
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .group (sig := sig) bodies k, Γ, Γ', Δ, inD, outD, bo, gm, plan, inEnv, he, _, hwf => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    dsimp only [loadGatherSweepFlat]
    simp only [TFlat.wfCheck, Bool.and_eq_true]
    exact ⟨loadGatherSweepBFlat_wfCheck bodies he hwf.1,
      loadGatherSweepFlat_wfCheck k he (GatherMapWf.empty Γ inD) hwf.2⟩
  | .stackalloc _ _ ts body k, Γ, Γ', Δ, inD, outD, bo, _, plan, inEnv, he, _, hwf => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    dsimp only [loadGatherSweepFlat]
    simp only [TFlat.wfCheck, Bool.and_eq_true]
    exact ⟨loadGatherSweepFlat_wfCheck body (he.cons_fresh i64)
        (GatherMapWf.empty (i64 :: Γ) (inD + 1)) hwf.1,
      loadGatherSweepFlat_wfCheck k (he.pushTypes ts)
        (GatherMapWf.empty (LeanQbe.T.pushTypes ts Γ) (inD + ts.length)) hwf.2⟩

private theorem loadGatherSweepBFlat_wfCheck {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    {Γ Γ' : List Ty} → {Δ : List (List Ty)} →
    {inD outD : Nat} → {bo : BaseOffMap} → {planB : GatherPlanBlocks} →
    {inEnv : Trie ((t : Ty) × K t)} →
    EnvWf Γ Γ' inD outD inEnv → bs.wfCheck Γ Δ = true →
    (loadGatherSweepBFlat inD outD bo planB bs inEnv).wfCheck Γ' Δ = true
  | _, .nil, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, .cons (ts := ts) b bs, Γ, Γ', Δ, inD, outD, bo, planB, inEnv, he, hwf => by
    simp only [TBlocks.wfCheck, Bool.and_eq_true] at hwf
    dsimp only [loadGatherSweepBFlat]
    simp only [TBlocks.wfCheck, Bool.and_eq_true]
    exact ⟨loadGatherSweepFlat_wfCheck b (he.pushTypes ts)
        (GatherMapWf.empty (LeanQbe.T.pushTypes ts Γ) (inD + ts.length)) hwf.1,
      loadGatherSweepBFlat_wfCheck bs he hwf.2⟩
end

mutual
private theorem loadGatherSweepFlat_callsOkTF {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} :
    (tf : TFlat rs) → {inD outD : Nat} → {bo : BaseOffMap} → {gm : Trie GatherEntry} →
    {plan : GatherPlan} → {inEnv : Trie ((t : Ty) × K t)} →
    PassFlatKit.callsOkTF allowed exits tf →
    PassFlatKit.callsOkTF allowed exits (loadGatherSweepFlat inD outD bo gm plan tf inEnv)
  | .let_ (ts := ts) op k, inD, _, _, gm, plan, _, hc => by
    dsimp only [PassFlatKit.callsOkTF] at hc
    cases plan with
    | letNode doRw _ =>
      cases doRw with
      | false =>
        dsimp only [loadGatherSweepFlat]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact loadGatherSweepFlat_callsOkTF k hc
      | true =>
        dsimp only [loadGatherSweepFlat]; simp only [↓reduceIte]
        cases matchGatherRW ts
            (Option.bind (computeLetGather gm inD op.code op.args) matchGather?) with
        | none => exact loadGatherSweepFlat_callsOkTF k hc
        | some p =>
          rcases p with ⟨n, kBytes, ptrKey⟩
          dsimp only
          split <;> exact loadGatherSweepFlat_callsOkTF k hc
    | leaf | node1 _ | node2 _ _ | groupNode _ _ =>
      dsimp only [loadGatherSweepFlat]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact loadGatherSweepFlat_callsOkTF k hc
  | .roAddr _ k, _, _, _, _, _, _, hc => loadGatherSweepFlat_callsOkTF k hc
  | .fnAddr _ k, _, _, _, _, _, _, hc => loadGatherSweepFlat_callsOkTF k hc
  | .load _ _ k, _, _, _, _, _, _, hc => loadGatherSweepFlat_callsOkTF k hc
  | .store _ _ k, _, _, _, _, _, _, hc => loadGatherSweepFlat_callsOkTF k hc
  | .call _ _ _ k _, _, _, _, _, _, _, hc =>
    ⟨hc.1, loadGatherSweepFlat_callsOkTF k hc.2⟩
  | .callTable _ _ _ _ k, _, _, _, _, _, _, hc =>
    ⟨hc.1, loadGatherSweepFlat_callsOkTF k hc.2⟩
  | .callInd _ _ _ k, _, _, _, _, _, _, hc =>
    loadGatherSweepFlat_callsOkTF k hc
  | .jnz _ t e, _, _, _, _, _, _, hc =>
    ⟨loadGatherSweepFlat_callsOkTF t hc.1, loadGatherSweepFlat_callsOkTF e hc.2⟩
  | .jump _ _, _, _, _, _, _, _, _ => trivial
  | .ret _, _, _, _, _, _, _, _ => trivial
  | .exit _ _, _, _, _, _, _, _, hc => hc
  | .hlt, _, _, _, _, _, _, _ => trivial
  | .group bodies k, _, _, _, _, _, _, hc =>
    ⟨loadGatherSweepBFlat_callsOkBs bodies hc.1, loadGatherSweepFlat_callsOkTF k hc.2⟩
  | .stackalloc _ _ _ body k, _, _, _, _, _, _, hc =>
    ⟨loadGatherSweepFlat_callsOkTF body hc.1, loadGatherSweepFlat_callsOkTF k hc.2⟩

private theorem loadGatherSweepBFlat_callsOkBs {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    {inD outD : Nat} → {bo : BaseOffMap} → {planB : GatherPlanBlocks} →
    {inEnv : Trie ((t : Ty) × K t)} →
    PassFlatKit.callsOkBs allowed exits bs →
    PassFlatKit.callsOkBs allowed exits (loadGatherSweepBFlat inD outD bo planB bs inEnv)
  | _, .nil, _, _, _, _, _, _ => trivial
  | _, .cons b bs, _, _, _, _, _, hc =>
    ⟨loadGatherSweepFlat_callsOkTF b hc.1, loadGatherSweepBFlat_callsOkBs bs hc.2⟩
end

private theorem wp_let_nonrw {Γ_env : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ Γ' : List Ty}
    {inVs outVs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {ρ : FEnv} {inD outD : Nat} {bo : BaseOffMap} {gm : Trie GatherEntry}
    {kPlan : GatherPlan} {inEnv : Trie ((t : Ty) × K t)} {m : Mem 64}
    {ts : List Ty} (op : Op K ts) (k : TFlat rs)
    (he : EnvVal Γ Γ' inD outD inEnv inVs outVs)
    (hρ : EnvFEnv ρ inD inVs) (hm : BaseOffOk ρ inD bo) (hgm : GatherMapOk ρ m inD gm)
    (hwf1 : checkArgs Γ op.args = true)
    (ih : ∀ (xs : Tup Val ts),
      GatherMapOk (fupdTup ρ inD xs) m (inD + ts.length)
        (stepGatherMap inD gm ts (computeLetGather gm inD op.code op.args)) →
      BaseOffOk (fupdTup ρ inD xs) (inD + ts.length)
        (stepBaseOff inD bo op.code (levelArgs inD op.args)) →
      (wp Γ_env Q X
        (denote Val Cont (loadGatherSweepFlat (inD + ts.length) (outD + ts.length)
          (stepBaseOff inD bo op.code (levelArgs inD op.args))
          (stepGatherMap inD gm ts (computeLetGather gm inD op.code op.args))
          kPlan k (insertFreshWith (fun _ _ o => o) inD outD ts inEnv))
          (LeanQbe.T.pushTup xs outVs) ls) m ↔
       wp Γ_env Q X (denote Val Cont k (LeanQbe.T.pushTup xs inVs) ls) m)) :
    wp Γ_env Q X
      (denote Val Cont
        (.let_ ⟨op.code, remapArgs inD outD inEnv op.args⟩
          (loadGatherSweepFlat (inD + ts.length) (outD + ts.length)
            (stepBaseOff inD bo op.code (levelArgs inD op.args))
            (stepGatherMap inD gm ts (computeLetGather gm inD op.code op.args))
            kPlan k (insertFreshWith (fun _ _ o => o) inD outD ts inEnv)))
        outVs ls) m ↔
    wp Γ_env Q X (denote Val Cont (.let_ op k) inVs ls) m := by
  obtain ⟨avs, hda1, hda2⟩ := denoteArgs_remapArgs he op.args hwf1
  obtain ⟨hklt, hvals⟩ := levelArgs_fev he.1 hρ hwf1 hda1
  dsimp only [denote]
  rw [hda1, hda2]
  dsimp only [wp, Op.wp]
  cases hc : computeLetGather gm inD op.code op.args with
  | none =>
    simp only [hc, stepGatherMap_none] at ih ⊢
    constructor
    · intro h
      have h2 := stepBaseOff_good ρ inD bo hm op.code (levelArgs inD op.args) hklt avs hvals _ h
      exact OpCode.wp_mono op.code (vals avs)
        (fun xs ⟨hwp, hbo⟩ => (ih xs (hgm.upd_fupdTup xs) hbo).1 hwp) h2
    · intro h
      have h2 := stepBaseOff_good ρ inD bo hm op.code (levelArgs inD op.args) hklt avs hvals _ h
      exact OpCode.wp_mono op.code (vals avs)
        (fun xs ⟨hwp, hbo⟩ => (ih xs (hgm.upd_fupdTup xs) hbo).2 hwp) h2
  | some ge =>
    obtain ⟨htsEq, res, hcomp, htv⟩ :=
      computeLetGather_sound he.1 hρ hgm op.code op.args avs hwf1 hda1 hc
    simp only [hc, stepGatherMap_some inD gm ts ge htsEq] at ih ⊢
    have htriv : OpCode.wp op.code (vals avs) (fun _ => True) :=
      (hcomp (fun _ => True)).2 trivial
    have hstep := stepBaseOff_good ρ inD bo hm op.code (levelArgs inD op.args) hklt avs hvals
      (fun _ => True) htriv
    have hstep' := (hcomp _).1 hstep
    rw [hcomp, hcomp]
    refine ih _ ?_ hstep'.2
    subst htsEq
    simpa [fupdTup] using hgm.insert_next res htv

private theorem gatherMapOk_load {Γ : List Ty} {inVs : List ((t : Ty) × Val t)}
    {ρ : FEnv} {mem : Mem 64} {inD : Nat} {bo : BaseOffMap} {gm : Trie GatherEntry}
    (hΓ : CtxTypes Γ inVs) (hρ : EnvFEnv ρ inD inVs) (hm : BaseOffOk ρ inD bo)
    (hgm : GatherMapOk ρ mem inD gm) {t : Ty} {a : Arg K i64} {av : Arg Val i64}
    (hc : checkArg Γ i64 a = true) (hda : denoteArg inVs a = some av)
    (v : Val t) (hload : loadVal mem t av.val = some v) :
    GatherMapOk (fupd ρ inD v) mem (inD + 1) (stepGatherLoadMap inD bo gm t a) := by
  cases t with
  | bool | float _ | pair _ _ => exact hgm.upd_fupd v
  | bits n =>
    by_cases hn : n = 8
    · subst hn
      obtain ⟨hflt, hev⟩ := levelArg_fev hΓ hρ hc hda
      obtain ⟨hakFlt, hakEv⟩ := resolveKey_good hm hflt
      have hbm : ByteTermMem ρ mem ⟨0, resolveKey bo (levelArg inD a), levelArg inD a⟩ v :=
        ⟨hakEv, by rw [hakEv, hev]; exact hload⟩
      have htv : TermsVal ρ mem inD 8 [⟨0, resolveKey bo (levelArg inD a), levelArg inD a⟩] v := by
        refine ⟨fun tr' htmem => ?_, fun i hi => ?_⟩
        · simp only [List.mem_singleton] at htmem
          subst htmem
          exact ⟨by dsimp only; omega, hakFlt, hflt, v, hbm⟩
        · have hidiv : i / 8 = 0 := by omega
          have himod : i % 8 = i := by omega
          simp only [List.find?]
          let tr : ByteTerm := ⟨0, resolveKey bo (levelArg inD a), levelArg inD a⟩
          have hbeq : (tr.pos == i / 8) = true := by
            simp only [beq_iff_eq, hidiv]; rfl
          rw [hbeq]
          exact ⟨v, hbm, by rw [himod]⟩
      exact hgm.insert_next (ge := ⟨8, [⟨0, resolveKey bo (levelArg inD a), levelArg inD a⟩]⟩) v htv
    · rw [stepGatherLoadMap_ne inD bo gm hn a]
      exact hgm.upd_fupd v

mutual
private theorem loadGatherSweepFlat_wp {Γ_env : Env} {rs : List Ty} :
    (tf : TFlat rs) → {Γ Γ' : List Ty} → {Δ : List (List Ty)} →
    {inVs outVs : List ((t : Ty) × Val t)} → {ls : List ((ts : List Ty) × Cont ts)} →
    {ρ : FEnv} → {inD outD : Nat} → {bo : BaseOffMap} → {gm : Trie GatherEntry} →
    {plan : GatherPlan} → {inEnv : Trie ((t : Ty) × K t)} →
    EnvVal Γ Γ' inD outD inEnv inVs outVs → CtxTypes Δ ls →
    EnvFEnv ρ inD inVs → BaseOffOk ρ inD bo → GatherMapWf Γ inD gm →
    tf.wfCheck Γ Δ = true → ∀ m, GatherMapOk ρ m inD gm → ∀ {Q : Post rs} {X : XPost},
    (wp Γ_env Q X (denote Val Cont (loadGatherSweepFlat inD outD bo gm plan tf inEnv) outVs ls) m ↔
      wp Γ_env Q X (denote Val Cont tf inVs ls) m)
  | .let_ (ts := ts) op k, Γ, Γ', Δ, inVs, outVs, ls, ρ, inD, outD, bo, gm, plan, inEnv,
      he, hΔ, hρ, hm, hgmWf, hwf, m, hgm => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    cases plan with
    | letNode doRw kPlan =>
      cases doRw with
      | false =>
        dsimp only [loadGatherSweepFlat]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact wp_let_nonrw (kPlan := kPlan) op k he hρ hm hgm hwf.1
          (fun xs hgm' hbo' =>
            loadGatherSweepFlat_wp k (he.pushTup xs) hΔ (hρ.pushTup xs) hbo'
              (gatherMapWf_let hgmWf op.code op.args) hwf.2 m hgm')
      | true =>
        cases hc : computeLetGather gm inD op.code op.args with
        | none =>
          dsimp only [loadGatherSweepFlat]
          simp only [↓reduceIte, hc, Option.bind_none, matchGatherRW_none]
          simpa [hc] using wp_let_nonrw (kPlan := kPlan) op k he hρ hm hgm hwf.1
            (fun xs hgm' hbo' =>
              loadGatherSweepFlat_wp k (he.pushTup xs) hΔ (hρ.pushTup xs) hbo'
                (gatherMapWf_let hgmWf op.code op.args) hwf.2 m hgm')
        | some ge =>
          obtain ⟨avs, hda1, _⟩ := denoteArgs_remapArgs he op.args hwf.1
          obtain ⟨hklt, hvals⟩ := levelArgs_fev he.1 hρ hwf.1 hda1
          obtain ⟨htsEq, res, hcomp, htv⟩ :=
            computeLetGather_sound he.1 hρ hgm op.code op.args avs hwf.1 hda1 hc
          have hgeWf := (computeLetGather_wf hgmWf op.code op.args hc).2
          cases hmg : matchGather? ge with
          | none =>
            dsimp only [loadGatherSweepFlat]
            simp only [↓reduceIte, hc, Option.bind_some, hmg, matchGatherRW_none]
            simpa [hc] using wp_let_nonrw (kPlan := kPlan) op k he hρ hm hgm hwf.1
              (fun xs hgm' hbo' =>
                loadGatherSweepFlat_wp k (he.pushTup xs) hΔ (hρ.pushTup xs) hbo'
                  (gatherMapWf_let hgmWf op.code op.args) hwf.2 m hgm')
          | some p =>
            obtain ⟨kBytes, ptrKey⟩ := p
            have hkBytesWf := matchGather_wf hgeWf hmg
            have hmatchS := matchGather_sound rfl (v := res) htv hmg
            obtain ⟨hkLe, w, hwLoad, hwEq, hwSet⟩ := hmatchS
            obtain ⟨avPtr, hdaPtr, havPtr⟩ := denoteArg_remapFKey he hρ hkBytesWf.2
            have hwLoad' : loadVal m (.bits (8 * kBytes)) avPtr.val = some w := havPtr ▸ hwLoad
            have htriv : OpCode.wp op.code (vals avs) (fun _ => True) :=
              (hcomp (fun _ => True)).2 trivial
            have hstep := stepBaseOff_good ρ inD bo hm op.code (levelArgs inD op.args)
              hklt avs hvals (fun _ => True) htriv
            have hstep' := (hcomp _).1 hstep
            have hbo'0 : BaseOffOk (fupd (t := .bits ge.bits) ρ inD res) (inD + 1)
                (stepBaseOff inD bo op.code (levelArgs inD op.args)) := by
              have hb := hstep'.2
              subst htsEq
              simpa [fupdTup] using hb
            have hgm'0 : GatherMapOk (fupd (t := .bits ge.bits) ρ inD res) m (inD + 1)
                (gm.insert inD ge) :=
              hgm.insert_next res htv
            have hgmWf' : GatherMapWf (.bits ge.bits :: Γ) (inD + 1) (gm.insert inD ge) :=
              hgmWf.insert_next hgeWf
            have hwf2 : k.wfCheck (.bits ge.bits :: Γ) Δ = true := by
              have h := hwf.2; rw [htsEq] at h; exact h
            dsimp only [loadGatherSweepFlat]
            simp only [↓reduceIte, hc, Option.bind_some, hmg,
              stepGatherMap_some inD gm ts ge htsEq,
              matchGatherRW_some ts htsEq]
            by_cases hwn : (8 * kBytes == ge.bits) = true
            · simp only [hwn, ↓reduceIte]
              have hweq : 8 * kBytes = ge.bits := beq_iff_eq.1 hwn
              have he' : EnvVal (.bits ge.bits :: Γ) (.bits (8 * kBytes) :: Γ') (inD + 1) (outD + 1)
                  (inEnv.insert inD ⟨.bits ge.bits, outD⟩)
                  (⟨.bits ge.bits, res⟩ :: inVs) (⟨.bits (8 * kBytes), w⟩ :: outVs) :=
                he.cons_fresh_bits hweq res w (hwEq hweq)
              dsimp only [denote]
              rw [hdaPtr, hda1]
              dsimp only [wp, Op.wp]
              rw [hcomp]
              subst htsEq
              dsimp only [pushTup]
              constructor
              · rintro ⟨v', hv', hwp'⟩
                rw [hwLoad'] at hv'; cases hv'
                exact (loadGatherSweepFlat_wp (Γ_env := Γ_env) (plan := kPlan)
                  k he' hΔ (hρ.cons (.bits ge.bits) res) hbo'0 hgmWf' hwf2 m hgm'0).1 hwp'
              · intro hwp
                exact ⟨w, hwLoad', (loadGatherSweepFlat_wp (Γ_env := Γ_env) (plan := kPlan)
                  k he' hΔ (hρ.cons (.bits ge.bits) res) hbo'0 hgmWf' hwf2 m hgm'0).2 hwp⟩
            · have hwnf : (8 * kBytes == ge.bits) = false := Bool.eq_false_iff.2 hwn
              simp only [hwnf, Bool.false_eq_true, ↓reduceIte]
              have he' := he.cons_load_zext (8 * kBytes) ge.bits w res
              dsimp only [denote]
              rw [hdaPtr, hda1]
              dsimp only [wp, Op.wp]
              rw [hcomp]
              subst htsEq
              dsimp only [denote, wp, Op.wp, lookupV, listGet?, denoteArg, denoteArgs]
              simp only [PassFlatKit.castTy_self]
              dsimp only [wp, Op.wp, vals, Arg.val, pushTup]
              simp only [OpCode.wp_zext]
              have hwLoad'' := hwLoad'
              dsimp only [Arg.val] at hwLoad''
              constructor
              · rintro ⟨v', hv', hwp'⟩
                rw [hwLoad''] at hv'; cases hv'
                rw [hwSet] at hwp'
                exact (loadGatherSweepFlat_wp (Γ_env := Γ_env) (plan := kPlan)
                  k he' hΔ (hρ.cons (.bits ge.bits) res) hbo'0 hgmWf' hwf2 m hgm'0).1 hwp'
              · intro hwp
                refine ⟨w, hwLoad'', ?_⟩
                rw [hwSet]
                exact (loadGatherSweepFlat_wp (Γ_env := Γ_env) (plan := kPlan)
                  k he' hΔ (hρ.cons (.bits ge.bits) res) hbo'0 hgmWf' hwf2 m hgm'0).2 hwp
    | leaf | node1 _ | node2 _ _ | groupNode _ _ =>
      dsimp only [loadGatherSweepFlat]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact wp_let_nonrw (kPlan := .leaf) op k he hρ hm hgm hwf.1
        (fun xs hgm' hbo' =>
          loadGatherSweepFlat_wp k (he.pushTup xs) hΔ (hρ.pushTup xs) hbo'
            (gatherMapWf_let hgmWf op.code op.args) hwf.2 m hgm')
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    dsimp only [loadGatherSweepFlat, denote, wp]; rfl
  | .fnAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    dsimp only [loadGatherSweepFlat, denote, wp]; rfl
  | .load t a k, Γ, Γ', Δ, inVs, outVs, ls, ρ, inD, outD, bo, gm, plan, inEnv,
      he, hΔ, hρ, hm, hgmWf, hwf, m, hgm => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    obtain ⟨av, hda1, hda2⟩ := denoteArg_remapArg he a hwf.1
    dsimp only [loadGatherSweepFlat, denote]
    rw [hda1, hda2]
    dsimp only [wp]
    exact exists_congr fun v =>
      and_congr_right fun hload =>
        loadGatherSweepFlat_wp k (he.cons_fresh t v) hΔ (hρ.cons t v) (hm.upd_fupd v)
          (gatherMapWf_load hgmWf he.toEnvWf.1 t a hwf.1) hwf.2 m
          (gatherMapOk_load he.1 hρ hm hgm hwf.1 hda1 v hload)
  | .store v a k, Γ, Γ', Δ, inVs, outVs, ls, ρ, inD, outD, bo, gm, plan, inEnv,
      he, hΔ, hρ, hm, _, hwf, m, _ => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    obtain ⟨vv, hdv1, hdv2⟩ := denoteArg_remapArg he v hwf.1.1
    obtain ⟨av, hda1, hda2⟩ := denoteArg_remapArg he a hwf.1.2
    dsimp only [loadGatherSweepFlat, denote]
    rw [hdv1, hdv2, hda1, hda2]
    dsimp only [wp]
    exact and_congr_right fun m' =>
      loadGatherSweepFlat_wp k he hΔ hρ hm (GatherMapWf.empty Γ inD) hwf.2 _
        (GatherMapOk.empty ρ _ inD)
  | .call f bs args k _, Γ, Γ', Δ, inVs, outVs, ls, ρ, inD, outD, bo, gm, plan, inEnv,
      he, hΔ, hρ, hm, _, hwf, m, _ => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    obtain ⟨avs, hda1, hda2⟩ := denoteArgs_remapArgs he args hwf.1
    dsimp only [loadGatherSweepFlat, denote]
    rw [hda1, hda2]
    dsimp only [wp]
    exact exists_congr fun P => exists_congr fun E =>
      and_congr_right fun _ => and_congr_left fun _ =>
        forall_congr' fun r => forall_congr' fun m' => imp_congr_right fun _ =>
          loadGatherSweepFlat_wp k (he.pushTup r) hΔ (hρ.pushTup r) (hm.upd_fupdTup r)
            (GatherMapWf.empty (LeanQbe.T.pushTypes bs Γ) (inD + bs.length)) hwf.2 m'
            (GatherMapOk.empty (fupdTup ρ inD r) m' (inD + bs.length))
  | .callTable tbl bs idx args k, Γ, Γ', Δ, inVs, outVs, ls, ρ, inD, outD, bo, gm, plan, inEnv,
      he, hΔ, hρ, hm, _, hwf, m, _ => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    obtain ⟨iv, hdi1, hdi2⟩ := denoteArg_remapArg he idx hwf.1.1
    obtain ⟨avs, hda1, hda2⟩ := denoteArgs_remapArgs he args hwf.1.2
    dsimp only [loadGatherSweepFlat, denote]
    rw [hdi1, hdi2, hda1, hda2]
    dsimp only [wp]
    exact exists_congr fun f => and_congr_right fun _ =>
      exists_congr fun P => exists_congr fun E =>
        and_congr_right fun _ => and_congr_left fun _ =>
          forall_congr' fun r => forall_congr' fun m' => imp_congr_right fun _ =>
            loadGatherSweepFlat_wp k (he.pushTup r) hΔ (hρ.pushTup r) (hm.upd_fupdTup r)
              (GatherMapWf.empty (LeanQbe.T.pushTypes bs Γ) (inD + bs.length)) hwf.2 m'
              (GatherMapOk.empty (fupdTup ρ inD r) m' (inD + bs.length))
  | .callInd fn _ args _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      he, _, _, _, _, hwf, _, _ => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    obtain ⟨_, hdf1, hdf2⟩ := denoteArg_remapArg he fn hwf.1.1
    obtain ⟨_, hda1, hda2⟩ := denoteArgs_remapArgs he args hwf.1.2
    dsimp only [loadGatherSweepFlat, denote]
    rw [hdf1, hdf2, hda1, hda2]
    dsimp only [wp]; rfl
  | .jnz c t e, Γ, Γ', Δ, inVs, outVs, ls, ρ, inD, outD, bo, gm, plan, inEnv,
      he, hΔ, hρ, hm, _, hwf, m, _ => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    obtain ⟨cv, hdc1, hdc2⟩ := denoteArg_remapArg he c hwf.1.1
    dsimp only [loadGatherSweepFlat, denote]
    rw [hdc1, hdc2]
    dsimp only [wp]
    exact and_congr
      (imp_congr_right fun _ =>
        loadGatherSweepFlat_wp t he hΔ hρ hm (GatherMapWf.empty Γ inD) hwf.1.2 m
          (GatherMapOk.empty ρ m inD))
      (imp_congr_right fun _ =>
        loadGatherSweepFlat_wp e he hΔ hρ hm (GatherMapWf.empty Γ inD) hwf.2 m
          (GatherMapOk.empty ρ m inD))
  | .jump (ts := ts) j args, Γ, Γ', Δ, inVs, outVs, ls, ρ, inD, outD, _, _, _, inEnv,
      he, hΔ, _, _, _, hwf, m, _ => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    obtain ⟨hjb, hargs⟩ := hwf
    obtain ⟨avs, hda1, hda2⟩ := denoteArgs_remapArgs he args hargs
    cases hgj : listGet? Δ j with
    | none => rw [hgj] at hjb; cases hjb
    | some ts' =>
      rw [hgj] at hjb
      dsimp only at hjb
      cases hdec : listTyDecEq ts' ts with
      | isFalse => rw [hdec] at hjb; cases hjb
      | isTrue hts =>
        subst hts
        obtain ⟨J, hgetL, _⟩ := ctxTypes_listGet? hΔ hgj
        have hlk : lookupL ls ts' j = some J := by
          simp [lookupL, hgetL, PassFlatKit.castListTy_self]
        dsimp only [loadGatherSweepFlat, denote]
        rw [hlk, hda1, hda2]
  | .ret vs, Γ, Γ', Δ, inVs, outVs, ls, ρ, inD, outD, _, _, _, inEnv,
      he, _, _, _, _, hwf, m, _ => by
    obtain ⟨avs, hda1, hda2⟩ := denoteArgs_remapArgs he vs hwf
    dsimp only [loadGatherSweepFlat, denote]
    rw [hda1, hda2]
  | .exit f args, Γ, Γ', Δ, inVs, outVs, ls, ρ, inD, outD, _, _, _, inEnv,
      he, _, _, _, _, hwf, m, _ => by
    obtain ⟨avs, hda1, hda2⟩ := denoteArgs_remapArgs he args hwf
    dsimp only [loadGatherSweepFlat, denote]
    rw [hda1, hda2]
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | .group (sig := sig) bodies k, Γ, Γ', Δ, inVs, outVs, ls, ρ, inD, outD, bo, gm, plan, inEnv,
      he, hΔ, hρ, hm, _, hwf, m, _ => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    dsimp only [loadGatherSweepFlat, denote, wp]
    exact forall_congr' fun Js =>
      imp_congr
        (loadGatherSweepBFlat_closed bodies he (CtxTypes.push Js hΔ) hρ hm hwf.1 Js)
        (loadGatherSweepFlat_wp k he (CtxTypes.push Js hΔ) hρ hm
          (GatherMapWf.empty Γ inD) hwf.2 m (GatherMapOk.empty ρ m inD))
  | .stackalloc size align ts body k, Γ, Γ', Δ, inVs, outVs, ls, ρ, inD, outD, bo, _, plan, inEnv,
      he, hΔ, hρ, hm, _, hwf, m, _ => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    dsimp only [loadGatherSweepFlat, denote, wp]
    refine and_congr_right fun _ =>
      forall_congr' fun p => forall_congr' fun bs =>
        imp_congr_right fun _ => imp_congr_right fun _ =>
          forall_congr' fun m_all => imp_congr_right fun _ =>
            forall_congr' fun done => ?_
    refine imp_congr (forall_congr' fun res => forall_congr' fun m_out =>
      imp_congr_left (exists_congr fun m' => and_congr_right fun _ =>
        loadGatherSweepFlat_wp k (he.pushTup res) hΔ (hρ.pushTup res)
          (hm.upd_fupdTup res)
          (GatherMapWf.empty (LeanQbe.T.pushTypes ts Γ) (inD + ts.length)) hwf.2 m'
          (GatherMapOk.empty (fupdTup ρ inD res) m' (inD + ts.length)))) ?_
    exact loadGatherSweepFlat_wp body (he.cons_fresh i64 p) (.cons .nil)
      (hρ.cons i64 p) (hm.upd_fupd (u := i64) p)
      (GatherMapWf.empty (i64 :: Γ) (inD + 1)) hwf.1 m_all
      (GatherMapOk.empty (fupd ρ inD (t := i64) p) m_all (inD + 1))

private theorem loadGatherSweepBFlat_closed {Γ_env : Env} {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    {Γ Γ' : List Ty} → {Δ : List (List Ty)} →
    {inVs outVs : List ((t : Ty) × Val t)} → {ls : List ((ts : List Ty) × Cont ts)} →
    {ρ : FEnv} → {inD outD : Nat} → {bo : BaseOffMap} → {planB : GatherPlanBlocks} →
    {inEnv : Trie ((t : Ty) × K t)} →
    EnvVal Γ Γ' inD outD inEnv inVs outVs → CtxTypes Δ ls →
    EnvFEnv ρ inD inVs → BaseOffOk ρ inD bo →
    bs.wfCheck Γ Δ = true → (Js : Tup Cont sig) → ∀ {Q : Post rs} {X : XPost},
    Closed Γ_env Q X
      (denoteB Val Cont (loadGatherSweepBFlat inD outD bo planB bs inEnv) outVs ls) Js ↔
    Closed Γ_env Q X (denoteB Val Cont bs inVs ls) Js
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, () => Iff.rfl
  | _, .cons (ts := ts) b bs, Γ, Γ', Δ, inVs, outVs, ls, ρ, inD, outD, bo, planB, inEnv,
      he, hΔ, hρ, hm, hwf, Js => by
    simp only [TBlocks.wfCheck, Bool.and_eq_true] at hwf
    dsimp only [loadGatherSweepBFlat, denoteB, Closed]
    exact and_congr
      (forall_congr' fun xs => forall_congr' fun m =>
        imp_congr_left
          (loadGatherSweepFlat_wp b (he.pushTup xs) hΔ (hρ.pushTup xs) (hm.upd_fupdTup xs)
            (GatherMapWf.empty (LeanQbe.T.pushTypes ts Γ) (inD + ts.length)) hwf.1 m
            (GatherMapOk.empty (fupdTup ρ inD xs) m (inD + ts.length))))
      (loadGatherSweepBFlat_closed bs he hΔ hρ hm hwf.2 Js.2)
end

/-! ## 4. Public `TFlatPass` & `TFlatFn` Preservation Theorems -/

private def baseFEnv : FEnv :=
  fun t _ => (Val.inhabited t).default

private theorem EnvVal.init {as : List Ty} (xs : Tup Val as) :
    EnvVal (LeanQbe.T.pushTypes as []) (LeanQbe.T.pushTypes as []) as.length as.length
      (insertFreshWith (fun _ _ o => o) 0 0 as .empty)
      (LeanQbe.T.pushTup xs []) (LeanQbe.T.pushTup xs []) := by
  have he0 : EnvVal [] [] 0 0 .empty [] [] :=
    ⟨.nil, .nil, rfl, rfl, fun _ idx _ h => by simp [lookupV, listGet?] at h⟩
  simpa using he0.pushTup xs

private theorem EnvFEnv.init {as : List Ty} (xs : Tup Val as) :
    EnvFEnv (fupdTup baseFEnv 0 xs) as.length (LeanQbe.T.pushTup xs []) := by
  have h0 : EnvFEnv baseFEnv 0 [] :=
    ⟨rfl, fun _ idx _ h => by simp [lookupV, listGet?] at h⟩
  simpa using h0.pushTup xs


/-- `loadGatherCoreFlat` preserves `TFlat.wfCheck`. -/
public theorem loadGatherCoreFlat_wfCheck {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (loadGatherCoreFlat as tf).wfCheck (pushTypes as []) [] = true := by
  dsimp only [loadGatherCoreFlat]
  rcases hpl : planLoadGather as.length .empty .empty tf with ⟨_, plan, anyRw⟩
  cases anyRw with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hwf
  | true =>
    simp only [↓reduceIte]
    exact loadGatherSweepFlat_wfCheck tf (bo := .empty) (gm := .empty) (plan := plan)
      (EnvWf.init _) (GatherMapWf.empty (LeanQbe.T.pushTypes _ []) _) hwf

/-- `loadGatherCoreFlat` preserves `Expr.callsOk` on `denoteFunc`. -/
public theorem loadGatherCoreFlat_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    (hc : (denoteFunc (as := as) tf (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits) :
    (denoteFunc (as := as) (loadGatherCoreFlat as tf) (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
  dsimp only [loadGatherCoreFlat]
  rcases hpl : planLoadGather as.length .empty .empty tf with ⟨_, plan, anyRw⟩
  cases anyRw with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hc
  | true =>
    simp only [↓reduceIte]
    have hwf' := loadGatherSweepFlat_wfCheck tf (bo := .empty) (gm := .empty) (plan := plan)
      (EnvWf.init _) (GatherMapWf.empty (LeanQbe.T.pushTypes _ []) _) hwf
    rw [PassFlatKit.denoteFunc_callsOk_iff hwf] at hc
    rw [PassFlatKit.denoteFunc_callsOk_iff hwf']
    exact loadGatherSweepFlat_callsOkTF tf hc

/-- `loadGatherCoreFlat` preserves `Func.wp`. -/
public theorem loadGatherCoreFlat_spec {Γ : Env} {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost)
    (hwp : Func.wp Γ (denoteFunc (as := as) tf) xs m Q X) :
    Func.wp Γ (denoteFunc (as := as) (loadGatherCoreFlat as tf)) xs m Q X := by
  dsimp only [loadGatherCoreFlat]
  rcases hpl : planLoadGather as.length .empty .empty tf with ⟨_, plan, anyRw⟩
  cases anyRw with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hwp
  | true =>
    simp only [↓reduceIte]
    dsimp only [Func.wp, denoteFunc] at hwp ⊢
    exact (loadGatherSweepFlat_wp tf (bo := .empty) (gm := .empty) (plan := plan)
      (EnvVal.init xs) .nil (EnvFEnv.init xs)
      (BaseOffOk.empty (fupdTup baseFEnv 0 xs) _)
      (GatherMapWf.empty (LeanQbe.T.pushTypes _ []) _) hwf m
      (GatherMapOk.empty (fupdTup baseFEnv 0 xs) m _)).2 hwp

end OptFlatLoadGather

/-- `Func.loadGather` produces a well-formed PHOAS function. -/
public theorem Func.loadGather_wf {as rs : List Ty} (f : Func as rs) :
    (Func.loadGather f).Wf := by
  dsimp only [Func.loadGather]
  cases (OptFlatLoadGather.planLoadGather as.length .empty .empty (reifyFunc f)).2.2 with
  | false => exact Func.wf_of_denote _ rfl
  | true => exact Func.dceWith_wf true true (Func.wf_of_denote _ rfl)

/-- `Func.loadGather` refines `Func.spec` for any well-formed function. -/
public theorem Func.loadGather_spec {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.loadGather f) xs m Q X := by
  dsimp only [Func.loadGather]
  have hwf0 := PassFlatKit.reifyFunc_wfCheck hf
  have hren : Func.spec Γ (denoteFunc (as := as) (reifyFunc f)) xs m Q X :=
    Func.renorm_spec hf h
  cases (OptFlatLoadGather.planLoadGather as.length .empty .empty (reifyFunc f)).2.2 with
  | false => exact hren
  | true =>
    exact Func.dceWith_spec true true (Func.wf_of_denote _ rfl)
      (OptFlatLoadGather.loadGatherCoreFlat_spec (reifyFunc f) hwf0 xs m Q X hren)

end LeanQbe.T
